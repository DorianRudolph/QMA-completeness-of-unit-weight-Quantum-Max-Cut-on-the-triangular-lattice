import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import QMC.QMA.PolyRAM
import QMC.QMA.GateCompilers
import QMC.QMA.QMCProblem
import QMC.Preconditions.PiddockFull
import QMC.Preconditions.PiddockGadgets
import QMC.Reduction.MainTheorem

import QMC.QMA.ComputablePiddock_Stage01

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


/-! ## Section 4: Stages 2–5 — Integer Mediator Locality Reduction (`6 → 4 → 3 → 2 → RealXZInt`) -/

section Stage2to5

/-! ### 4A. Reusable `encZ` Integer Arithmetic Helpers & Generalized Parallel Mediator BDL Lemma -/

/-- Negate an `encZ`-encoded integer in `ℕ`. -/
def encZNegNat (e : ℕ) : ℕ :=
  if e / 2 = 0 then 0 else if e % 2 = 0 then e + 1 else e - 1

/-- Multiply an `encZ`-encoded integer by a nonnegative integer `k : ℕ`. -/
def encZScaleNat (k e : ℕ) : ℕ :=
  if k * (e / 2) = 0 then 0 else 2 * (k * (e / 2)) + e % 2

/-- Add two `encZ`-encoded integers in `ℕ`. -/
def encZAddNat (a b : ℕ) : ℕ :=
  let am := a / 2; let asgn := a % 2
  let bm := b / 2; let bsgn := b % 2
  if asgn = bsgn then
    if am + bm = 0 then 0 else 2 * (am + bm) + asgn
  else if bm ≤ am then
    if am - bm = 0 then 0 else 2 * (am - bm) + asgn
  else
    2 * (bm - am) + bsgn

lemma decZ_encZNegNat (e : ℕ) : decZ (encZNegNat e) = -(decZ e) := by
  unfold encZNegNat decZ
  split_ifs <;> omega

lemma encZNegNat_encZ (z : ℤ) : encZNegNat (encZ z) = encZ (-z) := by
  unfold encZNegNat encZ
  split_ifs <;> omega

lemma decZ_encZScaleNat (k e : ℕ) : decZ (encZScaleNat k e) = (k : ℤ) * decZ e := by
  unfold encZScaleNat decZ
  by_cases h0 : k * (e / 2) = 0
  · simp only [h0, ↓reduceIte, Nat.zero_mod, Nat.zero_div, Nat.cast_zero]
    rcases Nat.mul_eq_zero.mp h0 with rfl | hdiv
    · simp
    · rw [hdiv]; split_ifs <;> simp
  · simp only [h0, ↓reduceIte]
    have hpar : (2 * (k * (e / 2)) + e % 2) % 2 = e % 2 := by omega
    have hdiv : (2 * (k * (e / 2)) + e % 2) / 2 = k * (e / 2) := by omega
    rw [hpar, hdiv]; split_ifs <;> (push_cast; ring)

lemma encZScaleNat_encZ (k : ℕ) (z : ℤ) : encZScaleNat k (encZ z) = encZ ((k : ℤ) * z) := by
  unfold encZScaleNat encZ
  by_cases hz : z < 0
  · simp only [hz, ↓reduceIte]
    have hdiv : (2 * z.natAbs + 1) / 2 = z.natAbs := by omega
    have hmod : (2 * z.natAbs + 1) % 2 = 1 := by omega
    rw [hdiv, hmod]
    by_cases hk : k = 0
    · subst hk; simp
    · have hneg : (k : ℤ) * z < 0 := mul_neg_of_pos_of_neg (by omega) hz
      have hnz : k * z.natAbs ≠ 0 := Nat.mul_ne_zero hk (by omega)
      have habs : ((k : ℤ) * z).natAbs = k * z.natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      simp [hneg, hnz, habs]
  · simp only [hz, ↓reduceIte]
    have hdiv : (2 * z.natAbs) / 2 = z.natAbs := by omega
    have hmod : (2 * z.natAbs) % 2 = 0 := by omega
    rw [hdiv, hmod]
    have hnn : ¬((k : ℤ) * z < 0) := not_lt.mpr (mul_nonneg (Nat.cast_nonneg k) (not_lt.mp hz))
    have habs : ((k : ℤ) * z).natAbs = k * z.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    simp only [hnn, ↓reduceIte, habs, add_zero]
    split_ifs with h0
    · rw [h0]
    · rfl

lemma decZ_encZAddNat (a b : ℕ) : decZ (encZAddNat a b) = decZ a + decZ b := by
  unfold encZAddNat decZ
  by_cases hp : a % 2 = b % 2
  · simp only [hp, ↓reduceIte]
    by_cases h0 : a / 2 + b / 2 = 0
    · have ha0 : a / 2 = 0 := by omega
      have hb0 : b / 2 = 0 := by omega
      simp [ha0, hb0]
    · simp only [h0, ↓reduceIte]
      have hpar : (2 * (a / 2 + b / 2) + b % 2) % 2 = b % 2 := by omega
      have hdiv : (2 * (a / 2 + b / 2) + b % 2) / 2 = a / 2 + b / 2 := by omega
      rw [hpar, hdiv]; split_ifs <;> omega
  · simp only [hp, ↓reduceIte]
    have hpar_cases : (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 2 = 1 ∧ b % 2 = 0) := by omega
    by_cases hle : b / 2 ≤ a / 2
    · simp only [hle, ↓reduceIte]
      by_cases h0 : a / 2 - b / 2 = 0
      · simp only [h0, ↓reduceIte]
        rcases hpar_cases with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (simp [ha, hb]; omega)
      · simp only [h0, ↓reduceIte]
        have hpar : (2 * (a / 2 - b / 2) + a % 2) % 2 = a % 2 := by omega
        have hdiv : (2 * (a / 2 - b / 2) + a % 2) / 2 = a / 2 - b / 2 := by omega
        rw [hpar, hdiv]
        rcases hpar_cases with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (simp [ha, hb]; omega)
    · simp only [hle, ↓reduceIte]
      have hpar : (2 * (b / 2 - a / 2) + b % 2) % 2 = b % 2 := by omega
      have hdiv : (2 * (b / 2 - a / 2) + b % 2) / 2 = b / 2 - a / 2 := by omega
      rw [hpar, hdiv]
      rcases hpar_cases with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (simp [ha, hb]; omega)

lemma encZAddNat_encZ (x y : ℤ) : encZAddNat (encZ x) (encZ y) = encZ (x + y) := by
  have hdec := decZ_encZAddNat (encZ x) (encZ y)
  rw [decZ_encZ, decZ_encZ] at hdec
  have hcan : ∀ n : ℕ, (n % 2 = 1 → n / 2 ≠ 0) → encZ (decZ n) = n := fun n hn => by
    unfold decZ encZ
    by_cases h1 : n % 2 = 1
    · simp only [h1, ↓reduceIte]
      have hnz := hn h1
      have hlt : -((n / 2 : ℕ) : ℤ) < 0 := by omega
      simp only [hlt, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]; omega
    · simp only [h1, ↓reduceIte]
      have hnn : ¬(((n / 2 : ℕ) : ℤ) < 0) := by omega
      simp only [hnn, ↓reduceIte, Int.natAbs_natCast]; omega
  rw [← hdec]
  refine (hcan _ ?_).symm
  have hx : encZ x % 2 = 1 → encZ x / 2 ≠ 0 := by unfold encZ; split_ifs <;> omega
  have hy : encZ y % 2 = 1 → encZ y / 2 ≠ 0 := by unfold encZ; split_ifs <;> omega
  unfold encZAddNat
  dsimp only
  intro h
  split_ifs at h ⊢ <;> omega

lemma embedOp_origEmb_singleEmb {N M : ℕ} (q : Fin N) (p : PauliXZ) :
    embedOp (origEmb N M) (embedOp (singleEmb N q) (pauliXZMat p)) =
      embedOp (singleEmb (N + M) (origEmb N M q)) (pauliXZMat p) := by
  simpa [pauliOpsMat] using embedOp_origEmb_pauliOps (N := N) (M := M) [(q, p)]

lemma sublist_countP_le {α : Type*} {l1 l2 : List α} (h : l1.Sublist l2) (p : α → Bool) :
    l1.countP p ≤ l2.countP p := by
  induction h with
  | slnil => simp
  | cons _ _ ih => simp only [List.countP_cons]; split_ifs <;> omega
  | cons_cons _ _ ih => simp only [List.countP_cons]; omega

lemma sublist_sum_natAbs_le {l1 l2 : List PauliXZTermInt} (h : l1.Sublist l2) :
    (l1.map fun t => t.coeff.natAbs).sum ≤ (l2.map fun t => t.coeff.natAbs).sum := by
  induction h with
  | slnil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega

/-- Generalized parallel 2nd-order mediator BDL theorem accepting ANY penalty scale `S`
    at least the BDL threshold (`Δ = S^2`), enabling exact integer penalties! -/
theorem parallel_mediator_groundEnergy_of_le {N M : ℕ}
    {H_keep : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ} (hHk : H_keep.IsHermitian)
    {K_keep : ℝ} (hHk_norm : opNormBound H_keep K_keep)
    (gs : Fin M → MediatorTarget N) {ε S : ℝ} (hε : 0 < ε)
    (hS : 16 * (K_keep + ∑ t : Fin M, (5 * |(gs t).coeff| + |medAlpha (gs t)| + |medBeta (gs t)|) + 1) +
      (75 * (K_keep + ∑ t : Fin M, (5 * |(gs t).coeff| + |medAlpha (gs t)| + |medBeta (gs t)|) + 1) ^ 2 +
       624 * (K_keep + ∑ t : Fin M, (5 * |(gs t).coeff| + |medAlpha (gs t)| + |medBeta (gs t)|) + 1) ^ 3) / ε +
      4 * (K_keep + ∑ t : Fin M, (5 * |(gs t).coeff| + |medAlpha (gs t)| + |medBeta (gs t)|) + 1) + 2 ≤ S) :
    let Δ : ℝ := S ^ 2
    let H_sim := (Δ : ℂ) • parallelMedH0 gs + ((Real.sqrt Δ : ℝ) : ℂ) • parallelMedVm gs +
      parallelMedVe H_keep gs
    let H_tgt := H_keep + ∑ t : Fin M, (gs t).targetOp
    |QMC.Reduction.groundEnergy H_sim - QMC.Reduction.groundEnergy H_tgt| ≤ ε := by
  intro Δ H_sim H_tgt
  set Λ : ℝ := K_keep + ∑ t : Fin M, (5 * |(gs t).coeff| + |medAlpha (gs t)| + |medBeta (gs t)|) + 1
  have hΛ_ge1 : 1 ≤ Λ := by
    have hsum_nn : 0 ≤ ∑ t : Fin M, (5 * |(gs t).coeff| + |medAlpha (gs t)| + |medBeta (gs t)|) :=
      Finset.sum_nonneg fun t _ => by positivity
    dsimp only [Λ]; linarith [hHk_norm.1]
  have hΛ_nn : 0 ≤ Λ := by linarith
  have hS_ge2 : 2 ≤ S := by
    have h1 : 0 ≤ (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε := by positivity
    linarith
  have hS_pos : 0 < S := by linarith
  have hsqrtΔ : Real.sqrt Δ = S := Real.sqrt_sq hS_pos.le
  have hΔ1 : 1 ≤ Δ := by
    have : (1 : ℝ) ^ 2 ≤ S ^ 2 := by nlinarith
    simpa [Δ] using this
  have hgap : 16 * Λ < Real.sqrt Δ := by
    rw [hsqrtΔ]; have h1 : 0 < (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε := by positivity
    linarith
  have hVm_norm : opNormBound (parallelMedVm gs) Λ := by
    have h0 := parallelMedVm_opNormBound gs
    refine ⟨hΛ_nn, fun v => le_trans (h0.2 v) (mul_le_mul_of_nonneg_right ?_ (vNormSq_nonneg v))⟩
    have hle : ∑ t : Fin M, (|medAlpha (gs t)| + |medBeta (gs t)|) ≤ Λ := by
      have h1 : ∑ t : Fin M, (|medAlpha (gs t)| + |medBeta (gs t)|) ≤
          ∑ t : Fin M, (5 * |(gs t).coeff| + |medAlpha (gs t)| + |medBeta (gs t)|) :=
        Finset.sum_le_sum fun t _ => by linarith [abs_nonneg (gs t).coeff]
      dsimp only [Λ]; linarith [hHk_norm.1]
    exact pow_le_pow_left₀ h0.1 hle 2
  have hVe_norm : opNormBound (parallelMedVe H_keep gs) Λ := by
    have h0 := parallelMedVe_opNormBound hHk_norm gs
    refine ⟨hΛ_nn, fun v => le_trans (h0.2 v) (mul_le_mul_of_nonneg_right ?_ (vNormSq_nonneg v))⟩
    have hle : K_keep + ∑ t : Fin M, (5 * |(gs t).coeff|) ≤ Λ := by
      have h1 : ∑ t : Fin M, (5 * |(gs t).coeff|) ≤
          ∑ t : Fin M, (5 * |(gs t).coeff| + |medAlpha (gs t)| + |medBeta (gs t)|) :=
        Finset.sum_le_sum fun t _ => by linarith [abs_nonneg (medAlpha (gs t)), abs_nonneg (medBeta (gs t))]
      dsimp only [Λ]; linarith
    exact pow_le_pow_left₀ h0.1 hle 2
  have hH_tgt_norm : opNormBound H_tgt Λ := by
    have hsum : opNormBound (∑ t : Fin M, (gs t).targetOp) (∑ t : Fin M, |(gs t).coeff|) := by
      refine QMC.Preconditions.Mediator.opNormBound_finset_sum Finset.univ _ _ fun t _ => ?_
      unfold MediatorTarget.targetOp
      split_ifs
      · have hABC := opNormBound_mul
          (opNormBound_mul (opNormBound_invol (gs t).hA_herm (gs t).hA_sq)
            (opNormBound_invol (gs t).hB_herm (gs t).hB_sq))
          (opNormBound_invol (gs t).hC_herm (gs t).hC_sq)
        simpa only [mul_one] using opNormBound_csmul_real (gs t).coeff hABC
      · have hAB := opNormBound_mul (opNormBound_invol (gs t).hA_herm (gs t).hA_sq)
          (opNormBound_invol (gs t).hB_herm (gs t).hB_sq)
        simpa only [mul_one] using opNormBound_csmul_real (gs t).coeff hAB
    have h0 := opNormBound_add hHk_norm hsum
    refine ⟨hΛ_nn, fun v => le_trans (h0.2 v) (mul_le_mul_of_nonneg_right ?_ (vNormSq_nonneg v))⟩
    have hle : K_keep + ∑ t : Fin M, |(gs t).coeff| ≤ Λ := by
      have h1 : ∑ t : Fin M, |(gs t).coeff| ≤
          ∑ t : Fin M, (5 * |(gs t).coeff| + |medAlpha (gs t)| + |medBeta (gs t)|) :=
        Finset.sum_le_sum fun t _ => by
          linarith [abs_nonneg (gs t).coeff, abs_nonneg (medAlpha (gs t)), abs_nonneg (medBeta (gs t))]
      dsimp only [Λ]; linarith
    exact pow_le_pow_left₀ h0.1 hle 2
  have hE_le : QMC.Reduction.groundEnergy H_tgt ≤ Λ := by
    obtain ⟨v0, hv0⟩ := QMC.Reduction.exists_unit_vec (Nat.two_pow_pos N)
    have hray := (rayleighBound_of_opNormBound hH_tgt_norm).2
    have hle1 := QMC.Reduction.groundEnergy_le_rayleigh H_tgt hv0
    have hle2 := (abs_le.mp (hray v0)).2
    have hv0' : vNormSq v0 = 1 := hv0
    rw [hv0', mul_one] at hle2
    exact le_trans hle1 hle2
  have herr_le : (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt Δ ≤ ε := by
    rw [hsqrtΔ, div_le_iff₀ hS_pos]
    have hS_ge : (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε ≤ S := by linarith
    have hmul := mul_le_mul_of_nonneg_left hS_ge hε.le
    rw [mul_div_cancel₀ _ (ne_of_gt hε)] at hmul
    linarith
  have hexc_le : QMC.Reduction.groundEnergy H_tgt + (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt Δ ≤ Δ / 2 := by
    have h16 : 16 * Λ ≤ S := by
      have hpos : 0 ≤ (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε := by positivity
      linarith
    have hnum : (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt Δ ≤ 50 * Λ ^ 2 := by
      rw [hsqrtΔ, div_le_iff₀ hS_pos]
      have : 75 * Λ ^ 2 + 624 * Λ ^ 3 ≤ 50 * Λ ^ 2 * (16 * Λ) := by nlinarith
      exact le_trans this (mul_le_mul_of_nonneg_left h16 (by positivity))
    have hΔ_ge : 128 * Λ ^ 2 ≤ Δ / 2 := by dsimp only [Δ]; nlinarith
    nlinarith
  have hbdl := bdl_second_order_groundEnergy
    (Nat.two_pow_pos (N + M)) (Nat.two_pow_pos N)
    (parallelMedH0_isHermitian gs) (parallelMedVm_isHermitian gs) (parallelMedVe_isHermitian hHk gs)
    (medEnc N M) (medEnc_isometry N M) hΔ1 hΛ_nn hgap
    (parallelMedH0_annihilates_ground gs) (parallelMedH0_gap gs)
    (parallelMedVm_diag_zero gs) hVm_norm hVe_norm
    (by rw [parallelMed_effective_eq H_keep gs]; exact hexc_le)
  rw [parallelMed_effective_eq H_keep gs] at hbdl
  exact le_trans hbdl herr_le

/-! ### 4B. Stages 2–4: Unified Integer Mediator Splitting Round (`6→4`, `4→3`, `3→2`) -/

/-- Exact integer mediator splitting round on a `GridPauliInt`:
    reduces locality `6→4` (`thresh=4, split3to2=false`), `4→3` (`thresh=3, split3to2=false`),
    or `3→2` (`thresh=2, split3to2=true`) with ZERO mediator rounding error! -/
def splitPauliRoundStruct (thresh D : ℕ) (split3to2 : Bool) (G : GridPauliInt) : GridPauliInt :=
  let threshEff := if split3to2 then 2 else thresh
  let keep := G.terms.filter fun t => decide (t.ops.length ≤ threshEff)
  let toSplit := G.terms.filter fun t => decide (threshEff < t.ops.length)
  let M := toSplit.length
  let sumAbs := (G.terms.map fun t => t.coeff.natAbs).sum
  let B := sumAbs + G.terms.length + 1
  let P := 4 * B
  let s := 2000000 * B ^ 3
  let K_sc : ℕ := if split3to2 then 6 * P * P else P * P
  let K_pos : ℤ := (D : ℤ) + 1
  let origSites := G.sites.map fun p => (K_pos * p.1, K_pos * p.2)
  let anchors : List ℕ := toSplit.map fun t => (t.ops[0]?.map Prod.fst).getD 0
  let medSites := (List.range M).map fun i =>
    let q := anchors[i]?.getD 0
    let r := ((List.range i).filter fun j => decide (anchors[j]?.getD 0 = q)).length
    let p := G.sites[q]?.getD (0, 0)
    (K_pos * p.1 + (r : ℤ) + 1, K_pos * p.2)
  let keepTerms := keep.map fun t => ⟨(K_sc : ℤ) * t.coeff, t.ops⟩
  let splitTerms := (List.range M).flatMap fun i =>
    let t := toSplit[i]?.getD ⟨0, []⟩
    let cAbs := t.coeff.natAbs
    let sgn : ℤ := if 0 ≤ t.coeff then 1 else -1
    let qMed := G.N + i
    if split3to2 then
      let a := Nat.sqrt (6 * cAbs * P * P)
      let opA := t.ops.take 1
      let opB := (t.ops.drop 1).take 1
      let opC := t.ops.drop 2
      let h0C : ℤ := (24 * P * P * s * s : ℕ)
      let h0Ch : ℤ := (12 * P * P * s * s : ℕ)
      let vmC : ℤ := (6 * s * P * a : ℕ)
      let aSq : ℤ := (a * a : ℕ)
      [ ⟨h0C, []⟩, ⟨-h0C, [(qMed, false)]⟩, ⟨h0Ch, opC⟩, ⟨-h0Ch, (qMed, false) :: opC⟩,
        ⟨vmC, (qMed, true) :: opA⟩, ⟨sgn * vmC, (qMed, true) :: opB⟩,
        ⟨2 * aSq, []⟩, ⟨-aSq, opC⟩, ⟨sgn * (2 * aSq), opA ++ opB⟩ ]
    else
      let a := Nat.sqrt (cAbs * P * P)
      let opA := t.ops.take (thresh - 1)
      let opB := t.ops.drop (thresh - 1)
      let h0C : ℤ := (P * P * s * s : ℕ)
      let vmC : ℤ := (s * P * a : ℕ)
      let aSq : ℤ := (a * a : ℕ)
      [ ⟨h0C, []⟩, ⟨-h0C, [(qMed, false)]⟩,
        ⟨vmC, (qMed, true) :: opA⟩, ⟨-(sgn * vmC), (qMed, true) :: opB⟩,
        ⟨aSq, []⟩ ]
  { N := G.N + M
    sites := origSites ++ medSites
    terms := keepTerms ++ splitTerms
    alpha := (K_sc : ℤ) * G.alpha + (K_sc : ℤ)
    beta := (K_sc : ℤ) * G.beta - (K_sc : ℤ) }

/-- Decode a flat `List ℕ` into `Option GridPauliInt` (checking length, locality `≤ 6`, and qubit bounds `< N`). -/
def natListToGridPauliInt? (xs : List ℕ) : Option GridPauliInt :=
  if h4 : 4 ≤ xs.length then
    let N := xs[0]'(by omega)
    let T := xs[1]'(by omega)
    let alpha := decZ (xs[2]'(by omega))
    let beta := decZ (xs[3]'(by omega))
    if xs.length = 4 + 2 * N + 14 * T then
      let termsOk := (List.range T).all fun t =>
        let base := 4 + 2 * N + 14 * t
        let k := xs[base + 1]?.getD 0
        decide (k ≤ 6) && (List.range k).all fun j => decide (xs[base + 2 + 2 * j]?.getD 0 < N)
      if termsOk then
        let sites := (List.range N).map fun q =>
          (decZ (xs[4 + 2 * q]?.getD 0), decZ (xs[4 + 2 * q + 1]?.getD 0))
        let terms := (List.range T).map fun t =>
          let base := 4 + 2 * N + 14 * t
          let c := decZ (xs[base]?.getD 0)
          let k := xs[base + 1]?.getD 0
          let ops := (List.range k).map fun j =>
            (xs[base + 2 + 2 * j]?.getD 0, xs[base + 2 + 2 * j + 1]?.getD 0 != 0)
          ⟨c, ops⟩
        some { N, sites, terms, alpha, beta }
      else none
    else none
  else none

/-- Flat `List ℕ → List ℕ` mediator splitting round. -/
def splitPauliRoundFlat (thresh D : ℕ) (split3to2 : Bool) (xs : List ℕ) : List ℕ :=
  match natListToGridPauliInt? xs with
  | some G => gridPauliIntToNatList (splitPauliRoundStruct thresh D split3to2 G)
  | none => []

lemma natListToGridPauliInt?_enc (G : GridPauliInt) (hwf : G.WellFormed) :
    natListToGridPauliInt? (gridPauliIntToNatList G) = some G := by
  set xs := gridPauliIntToNatList G
  have hsites_len : (G.sites.flatMap fun p => [encZ p.1, encZ p.2]).length = 2 * G.N := by
    have hgen : ∀ l : List Point, (l.flatMap fun p => [encZ p.1, encZ p.2]).length = 2 * l.length := by
      intro l; induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    rw [hgen, hwf.1]
  have hterms_len : (G.terms.flatMap pauliTermIntToNats).length = 14 * G.terms.length := by
    have hgen : ∀ l : List PauliXZTermInt, (l.flatMap pauliTermIntToNats).length = 14 * l.length := by
      intro l; induction l with | nil => simp | cons _ tl ih => rw [List.flatMap_cons, List.length_append, ih]; simp [pauliTermIntToNats]; omega
    exact hgen G.terms
  have hxs_len : xs.length = 4 + 2 * G.N + 14 * G.terms.length := by
    simp only [xs, gridPauliIntToNatList, List.length_append, List.length_cons, List.length_nil, hsites_len, hterms_len]
  have h4 : 4 ≤ xs.length := by omega
  have hxs0 : xs[0] = G.N := rfl
  have hxs1 : xs[1] = G.terms.length := rfl
  have hxs2 : xs[2] = encZ G.alpha := rfl
  have hxs3 : xs[3] = encZ G.beta := rfl
  have hsite_get : ∀ q (hq : q < G.N),
      xs[4 + 2 * q]? = some (encZ (G.sites[q]'(by rw [hwf.1]; exact hq)).1) ∧
      xs[4 + 2 * q + 1]? = some (encZ (G.sites[q]'(by rw [hwf.1]; exact hq)).2) := by
    intro q hq
    have hgen : ∀ (l : List Point) (k : ℕ) (hk : k < l.length),
        (l.flatMap fun p => [encZ p.1, encZ p.2])[2 * k]? = some (encZ (l[k]'hk).1) ∧
        (l.flatMap fun p => [encZ p.1, encZ p.2])[2 * k + 1]? = some (encZ (l[k]'hk).2) := by
      intro l; induction l with
      | nil => intro _ hk; simp at hk
      | cons hd tl ih =>
        intro k hk; cases k with
        | zero => simp [List.flatMap_cons]
        | succ k' =>
          have hk' : k' < tl.length := by simp at hk; omega
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem?_cons_succ,
            show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega, show 2 * (k' + 1) + 1 = (2 * k' + 2) + 1 by omega,
            List.getElem_cons_succ]
          exact ih k' hk'
    have hq' : q < G.sites.length := by rw [hwf.1]; exact hq
    have ⟨h1, h2⟩ := hgen G.sites q hq'
    have hmid : ∀ idx (hidx : idx < (G.sites.flatMap fun p => [encZ p.1, encZ p.2]).length),
        xs[4 + idx]? = (G.sites.flatMap fun p => [encZ p.1, encZ p.2])[idx]? := fun idx hidx => by
      dsimp only [xs, gridPauliIntToNatList]
      rw [List.append_assoc, List.getElem?_append_right (by simp),
          show 4 + idx - ([G.N, G.terms.length, encZ G.alpha, encZ G.beta] : List ℕ).length = idx by simp,
          List.getElem?_append_left hidx]
    exact ⟨(hmid (2 * q) (by omega)).trans h1, (hmid (2 * q + 1) (by omega)).trans h2⟩
  have hterm_get : ∀ t (ht : t < G.terms.length) (d : ℕ) (hd : d < 14),
      xs[4 + 2 * G.N + 14 * t + d]? = (pauliTermIntToNats (G.terms[t]'ht))[d]? := by
    intro t ht d hd
    have hgen : ∀ (l : List PauliXZTermInt) (k : ℕ) (hk : k < l.length),
        (l.flatMap pauliTermIntToNats)[14 * k + d]? = (pauliTermIntToNats (l[k]'hk))[d]? := by
      intro l; induction l with
      | nil => intro _ hk; simp at hk
      | cons hd0 tl ih =>
        intro k hk; cases k with
        | zero =>
          rw [List.flatMap_cons, List.getElem?_append_left (by simp [pauliTermIntToNats]; omega)]
          simp
        | succ k' =>
          have hk' : k' < tl.length := by simp at hk; omega
          rw [List.flatMap_cons, List.getElem?_append_right (by simp [pauliTermIntToNats]; omega)]
          have hlen14 : (pauliTermIntToNats hd0).length = 14 := rfl
          rw [hlen14, show 14 * (k' + 1) + d - 14 = 14 * k' + d by omega]
          exact ih k' hk'
    dsimp only [xs, gridPauliIntToNatList]
    rw [List.getElem?_append_right (by simp [hsites_len]; omega)]
    have hpref : ([G.N, G.terms.length, encZ G.alpha, encZ G.beta] ++
        G.sites.flatMap fun p => [encZ p.1, encZ p.2]).length = 4 + 2 * G.N := by
      simp [hsites_len]; omega
    rw [hpref, show 4 + 2 * G.N + 14 * t + d - (4 + 2 * G.N) = 14 * t + d by omega]
    exact hgen G.terms t ht
  have htok : ((List.range G.terms.length).all fun t =>
      let base := 4 + 2 * G.N + 14 * t
      let k := xs[base + 1]?.getD 0
      decide (k ≤ 6) && (List.range k).all fun j => decide (xs[base + 2 + 2 * j]?.getD 0 < G.N)) = true := by
    rw [List.all_eq_true]
    intro t ht; simp only [List.mem_range] at ht
    have hwf_t := hwf.2.2 (G.terms[t]'ht) (List.getElem_mem ht)
    have hk_eq : xs[4 + 2 * G.N + 14 * t + 1]?.getD 0 = (G.terms[t]'ht).ops.length := by
      rw [hterm_get t ht 1 (by decide)]; rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, hk_eq]
    refine ⟨hwf_t.1, fun j hj => ?_⟩
    have hqj : xs[4 + 2 * G.N + 14 * t + 2 + 2 * j]?.getD 0 = ((G.terms[t]'ht).ops[j]'hj).1 := by
      have hidx : 4 + 2 * G.N + 14 * t + 2 + 2 * j = 4 + 2 * G.N + 14 * t + (2 + 2 * j) := by omega
      rw [hidx, hterm_get t ht (2 + 2 * j) (by omega)]
      have h6 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [pauliTermIntToNats, List.getElem?_eq_getElem hj]
    rw [hqj]; exact hwf_t.2.2 _ (List.getElem_mem hj)
  unfold natListToGridPauliInt?
  rw [dif_pos h4]
  simp only [hxs0, hxs1, hxs2, hxs3, decZ_encZ, hxs_len, ↓reduceIte, htok, Option.some.injEq]
  cases G with | mk N sites terms alpha beta =>
  simp only [GridPauliInt.mk.injEq, true_and, and_true]
  constructor
  · apply List.ext_getElem (by simp [hwf.1])
    intro q hq1 hq2
    simp only [List.getElem_map, List.getElem_range]
    have hqN : q < N := by simpa using hq1
    have ⟨h1, h2⟩ := hsite_get q hqN
    simp only [h1, h2, Option.getD_some, decZ_encZ, Prod.mk.eta]
  · apply List.ext_getElem (by simp)
    intro t ht1 ht2
    simp only [List.getElem_map, List.getElem_range]
    have hwf_t := hwf.2.2 (terms[t]'ht2) (List.getElem_mem ht2)
    have hc_eq : xs[4 + 2 * N + 14 * t]?.getD 0 = encZ (terms[t]'ht2).coeff := by
      have := hterm_get t ht2 0 (by decide); simp only [Nat.add_zero] at this; rw [this]; rfl
    have hk_eq : xs[4 + 2 * N + 14 * t + 1]?.getD 0 = (terms[t]'ht2).ops.length := by
      rw [hterm_get t ht2 1 (by decide)]; rfl
    cases ht_def : terms[t]'ht2 with | mk c ops =>
    simp only [hc_eq, decZ_encZ, hk_eq, ht_def, PauliXZTermInt.mk.injEq, true_and]
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_range]
    have hlen6 : ops.length ≤ 6 := by simpa [ht_def] using hwf_t.1
    have h6 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    have hq_eq : xs[4 + 2 * N + 14 * t + 2 + 2 * j]?.getD 0 = (ops[j]'hj2).1 := by
      have hidx : 4 + 2 * N + 14 * t + 2 + 2 * j = 4 + 2 * N + 14 * t + (2 + 2 * j) := by omega
      rw [hidx, hterm_get t ht2 (2 + 2 * j) (by omega), ht_def]
      rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [pauliTermIntToNats, List.getElem?_eq_getElem hj2]
    have hb_eq : (xs[4 + 2 * N + 14 * t + 2 + 2 * j + 1]?.getD 0 != 0) = (ops[j]'hj2).2 := by
      have hidx : 4 + 2 * N + 14 * t + 2 + 2 * j + 1 = 4 + 2 * N + 14 * t + (3 + 2 * j) := by omega
      rw [hidx, hterm_get t ht2 (3 + 2 * j) (by omega), ht_def]
      rcases hpair : ops[j]'hj2 with ⟨q0, b0⟩
      cases b0 <;> (rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [pauliTermIntToNats, List.getElem?_eq_getElem hj2, hpair])
    rw [hq_eq, hb_eq]

/-- Helper: `pauliHamNorm` of a `GridPauliInt.toPauliXZHam` equals the sum of `natAbs` of integer coefficients. -/
lemma pauliHamNorm_toPauliXZHam (G : GridPauliInt) (hwf : G.WellFormed) :
    pauliHamNorm (G.toPauliXZHam hwf) = (((G.terms.map fun t => t.coeff.natAbs).sum : ℕ) : ℝ) := by
  unfold pauliHamNorm GridPauliInt.toPauliXZHam
  rw [List.map_map]
  have hmap : G.terms.attach.map (fun x : { t // t ∈ G.terms } => |(x.1.coeff : ℝ)|) =
      G.terms.map fun t => ((t.coeff.natAbs : ℕ) : ℝ) := by
    have h1 : G.terms.attach.map (fun x : { t // t ∈ G.terms } => |(x.1.coeff : ℝ)|) =
        G.terms.attach.map (fun x : { t // t ∈ G.terms } => ((x.1.coeff.natAbs : ℕ) : ℝ)) :=
      List.map_congr_left fun x _ => by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [h1]; simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
  change (G.terms.attach.map (fun x : { t // t ∈ G.terms } => |(x.1.coeff : ℝ)|)).sum = _
  rw [hmap]
  have hsum : ∀ l : List PauliXZTermInt, (l.map fun t => ((t.coeff.natAbs : ℕ) : ℝ)).sum =
      (((l.map fun t => t.coeff.natAbs).sum : ℕ) : ℝ) := by
    intro l; induction l with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
  exact hsum G.terms

lemma med_scalar_3to2_vmA (p s' a : ℂ) (hp : p ≠ 0) :
    6 * s' * p * a = 6 * p * p * (2 * s' * (a / (2 * p))) := by
  field_simp [hp]

lemma med_scalar_3to2_vmB_pos (p s' a : ℂ) (hp : p ≠ 0) :
    1 * (6 * s' * p * a) = -(6 * p * p * (2 * s' * (-(1 : ℂ) * (a / (2 * p))))) := by
  field_simp [hp]

lemma med_scalar_3to2_vmB_neg (p s' a : ℂ) (hp : p ≠ 0) :
    (-1) * (6 * s' * p * a) = -(6 * p * p * (2 * s' * (-(-1 : ℂ) * (a / (2 * p))))) := by
  field_simp [hp]

lemma med_scalar_3to2_c1 (k a : ℂ) (hk : k ≠ 0) :
    2 * (a * a) = k * (2 * (a ^ 2 / k)) := by
  field_simp [hk]

lemma med_scalar_3to2_cC (k a : ℂ) (hk : k ≠ 0) :
    -(a * a) = k * (-(a ^ 2 / k)) := by
  field_simp [hk]

lemma med_scalar_3to2_cAB_pos (p a : ℂ) (hp : p ≠ 0) :
    1 * (2 * (a * a)) = 6 * p * p * (-(4 / 3) * (a / (2 * p) * (-(1 : ℂ) * (a / (2 * p))))) := by
  field_simp [hp]; ring

lemma med_scalar_3to2_cAB_neg (p a : ℂ) (hp : p ≠ 0) :
    (-1) * (2 * (a * a)) = 6 * p * p * (-(4 / 3) * (a / (2 * p) * (-(-1 : ℂ) * (a / (2 * p))))) := by
  field_simp [hp]; ring

lemma med_scalar_2_vmA (p s' a : ℂ) (hp : p ≠ 0) :
    s' * p * a = p * p * (s' * (a / p)) := by
  field_simp [hp]

lemma med_scalar_2_vmB_pos (p s' a : ℂ) (hp : p ≠ 0) :
    1 * (s' * p * a) = p * p * (s' * (1 * (a / p))) := by
  field_simp [hp]

lemma med_scalar_2_vmB_neg (p s' a : ℂ) (hp : p ≠ 0) :
    (-1) * (s' * p * a) = p * p * (s' * ((-1) * (a / p))) := by
  field_simp [hp]

lemma med_scalar_2_c1 (k a : ℂ) (hk : k ≠ 0) :
    k * (a ^ 2 / k) = a * a := by
  field_simp [hk]

lemma nat_le_of_mul_self_le {a b : ℕ} (h : a * a ≤ b * b) : a ≤ b := by
  by_contra hlt
  have h1 : b + 1 ≤ a := Nat.lt_of_not_ge hlt
  have h2 : (b + 1) * (b + 1) ≤ a * a := Nat.mul_le_mul h1 h1
  have h3 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by ring
  omega

lemma splitBody3_natAbs_sum (h0C h0Ch vmC aSq : ℕ) (sgn : ℤ) (hsgn : sgn.natAbs = 1)
    (qMed : ℕ) (opA opB opC : List (ℕ × Bool)) :
    (([ ⟨(h0C : ℤ), []⟩, ⟨-(h0C : ℤ), [(qMed, false)]⟩, ⟨(h0Ch : ℤ), opC⟩, ⟨-(h0Ch : ℤ), (qMed, false) :: opC⟩,
        ⟨(vmC : ℤ), (qMed, true) :: opA⟩, ⟨sgn * (vmC : ℤ), (qMed, true) :: opB⟩,
        ⟨2 * (aSq : ℤ), []⟩, ⟨-(aSq : ℤ), opC⟩, ⟨sgn * (2 * (aSq : ℤ)), opA ++ opB⟩ ] : List PauliXZTermInt).map
      fun t => t.coeff.natAbs).sum =
    h0C + (h0C + (h0Ch + (h0Ch + (vmC + (vmC + (2 * aSq + (aSq + 2 * aSq))))))) := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast, hsgn, one_mul, show (2 : ℤ).natAbs = 2 by decide]

lemma splitBody2_natAbs_sum (h0C vmC aSq : ℕ) (sgn : ℤ) (hsgn : sgn.natAbs = 1)
    (qMed : ℕ) (opA opB : List (ℕ × Bool)) :
    (([ ⟨(h0C : ℤ), []⟩, ⟨-(h0C : ℤ), [(qMed, false)]⟩,
        ⟨(vmC : ℤ), (qMed, true) :: opA⟩, ⟨-(sgn * (vmC : ℤ)), (qMed, true) :: opB⟩,
        ⟨(aSq : ℤ), []⟩ ] : List PauliXZTermInt).map
      fun t => t.coeff.natAbs).sum =
    h0C + (h0C + (vmC + (vmC + aSq))) := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast, hsgn, one_mul]

lemma med_norm_split3 (B P s cAbs a : ℕ) (hB : 1 ≤ B) (hcB : cAbs ≤ B)
    (hP : P = 4 * B) (hs : s = 2000000 * B ^ 3) (ha_sq : a * a ≤ 6 * cAbs * P * P) :
    24 * P * P * s * s + (24 * P * P * s * s + (12 * P * P * s * s + (12 * P * P * s * s +
      (6 * s * P * a + (6 * s * P * a + (2 * (a * a) + (a * a + 2 * (a * a)))))))) ≤
    10000000000000000 * B ^ 8 := by
  have ha2 : a * a ≤ 96 * B ^ 3 :=
    le_trans ha_sq (by
      rw [hP]
      have h1 : 6 * cAbs * (4 * B) * (4 * B) ≤ 6 * B * (4 * B) * (4 * B) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hcB))
      have h2 : 6 * B * (4 * B) * (4 * B) = 96 * B ^ 3 := by ring
      omega)
  have h34 : B ^ 3 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by decide)
  have ha : a ≤ 10 * B ^ 2 := nat_le_of_mul_self_le (by
    have h1 : 96 * B ^ 3 ≤ 100 * B ^ 4 := le_trans (Nat.mul_le_mul_left 96 h34) (Nat.mul_le_mul_right _ (by decide))
    have h2 : (10 * B ^ 2) * (10 * B ^ 2) = 100 * B ^ 4 := by ring
    omega)
  have hP2s2 : P * P * s * s = 64000000000000 * B ^ 8 := by rw [hP, hs]; ring
  have hsPa : 6 * s * P * a ≤ 480000000 * B ^ 6 :=
    le_trans (Nat.mul_le_mul_left _ ha) (by rw [hP, hs]; exact le_of_eq (by ring))
  have hB38 : B ^ 3 ≤ B ^ 8 := Nat.pow_le_pow_right hB (by decide)
  have hB68 : B ^ 6 ≤ B ^ 8 := Nat.pow_le_pow_right hB (by decide)
  have hB8 : 0 ≤ B ^ 8 := Nat.zero_le _
  have h24 : 24 * P * P * s * s = 24 * (P * P * s * s) := by ring
  have h12 : 12 * P * P * s * s = 12 * (P * P * s * s) := by ring
  linarith only [h24, h12, hP2s2, hsPa, ha2, hB38, hB68, hB8]

lemma med_norm_split2 (B P s cAbs a : ℕ) (hB : 1 ≤ B) (hcB : cAbs ≤ B)
    (hP : P = 4 * B) (hs : s = 2000000 * B ^ 3) (ha_sq : a * a ≤ cAbs * P * P) :
    P * P * s * s + (P * P * s * s + (s * P * a + (s * P * a + a * a))) ≤
    10000000000000000 * B ^ 8 := by
  have ha2 : a * a ≤ 16 * B ^ 3 :=
    le_trans ha_sq (by
      rw [hP]
      have h1 : cAbs * (4 * B) * (4 * B) ≤ B * (4 * B) * (4 * B) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcB)
      have h2 : B * (4 * B) * (4 * B) = 16 * B ^ 3 := by ring
      omega)
  have h34 : B ^ 3 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by decide)
  have ha : a ≤ 4 * B ^ 2 := nat_le_of_mul_self_le (by
    have h1 : 16 * B ^ 3 ≤ 16 * B ^ 4 := Nat.mul_le_mul_left 16 h34
    have h2 : (4 * B ^ 2) * (4 * B ^ 2) = 16 * B ^ 4 := by ring
    omega)
  have hP2s2 : P * P * s * s = 64000000000000 * B ^ 8 := by rw [hP, hs]; ring
  have hsPa : s * P * a ≤ 32000000 * B ^ 6 :=
    le_trans (Nat.mul_le_mul_left _ ha) (by rw [hP, hs]; exact le_of_eq (by ring))
  have hB38 : B ^ 3 ≤ B ^ 8 := Nat.pow_le_pow_right hB (by decide)
  have hB68 : B ^ 6 ≤ B ^ 8 := Nat.pow_le_pow_right hB (by decide)
  have hB8 : 0 ≤ B ^ 8 := Nat.zero_le _
  linarith only [hP2s2, hsPa, ha2, hB38, hB68, hB8]

lemma replicate_neg_natCast_natAbs_sum (n x : ℕ) :
    ((List.replicate n (-((x : ℕ) : ℤ))).map Int.natAbs).sum = n * x := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.map_cons, List.sum_cons, Int.natAbs_neg, Int.natAbs_natCast, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

lemma twoBody_natAbs_sum (u0 u1 m : ℕ) (b0 b1 : Bool) (vmC : ℕ) (sgn : ℤ) (hsgn : sgn.natAbs = 1) :
    (([ (u0, m, b0, true, (vmC : ℤ)), (u1, m, b1, true, -(sgn * (vmC : ℤ))) ] : List (ℕ × ℕ × Bool × Bool × ℤ)).map
      fun e => e.2.2.2.2.natAbs).sum = vmC + vmC := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast, hsgn, one_mul]

lemma med_norm_stage5_a (B P s cAbs a : ℕ) (hB : 1 ≤ B) (hcB : cAbs ≤ B)
    (hP : P = 4 * B) (hs : s = 2000000 * B ^ 3) (ha_sq : a * a ≤ cAbs * P * P) :
    a * a ≤ 16 * B ^ 3 ∧ s * P * a ≤ 32000000 * B ^ 6 := by
  have ha2 : a * a ≤ 16 * B ^ 3 :=
    le_trans ha_sq (by
      rw [hP]
      have h1 : cAbs * (4 * B) * (4 * B) ≤ B * (4 * B) * (4 * B) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcB)
      have h2 : B * (4 * B) * (4 * B) = 16 * B ^ 3 := by ring
      omega)
  have h34 : B ^ 3 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by decide)
  have ha : a ≤ 4 * B ^ 2 := nat_le_of_mul_self_le (by
    have h1 : 16 * B ^ 3 ≤ 16 * B ^ 4 := Nat.mul_le_mul_left 16 h34
    have h2 : (4 * B ^ 2) * (4 * B ^ 2) = 16 * B ^ 4 := by ring
    omega)
  exact ⟨ha2, le_trans (Nat.mul_le_mul_left _ ha) (by rw [hP, hs]; exact le_of_eq (by ring))⟩

set_option maxHeartbeats 1200000 in
theorem splitPauliRoundStruct_geom (thresh D R : ℕ) (split3to2 : Bool)
    (G : GridPauliInt) (hwf : G.WellFormed)
    (hth : if split3to2 then True else 2 ≤ thresh ∧ thresh ≤ 6)
    (hbound : ∀ t ∈ G.toPauliXZHam hwf, if split3to2 then t.ops.length ≤ 3 else t.ops.length ≤ 2 * thresh - 2)
    (hrad : HasTermRadius (G.toPauliXZHam hwf) (G.posFn hwf) R)
    (hdeg : ∀ q : Fin G.N, pauliTermDeg (G.toPauliXZHam hwf) q ≤ D) :
    let G' := splitPauliRoundStruct thresh D split3to2 G
    ∃ hwf' : G'.WellFormed,
      G'.N ≤ G.N + G.terms.length ∧
      G'.terms.length ≤ 10 * G.terms.length ∧
      (∀ t ∈ G'.toPauliXZHam hwf', t.ops.length ≤ if split3to2 then 2 else thresh) ∧
      HasTermRadius (G'.toPauliXZHam hwf') (G'.posFn hwf') ((D + 1) * R + D) ∧
      (∀ q' : Fin G'.N, pauliTermDeg (G'.toPauliXZHam hwf') q' ≤ max (6 * D) 6) ∧
      pauliHamNorm (G'.toPauliXZHam hwf') ≤ (10 ^ 17 : ℝ) * (pauliHamNorm (G.toPauliXZHam hwf) + (G.terms.length : ℝ) + 1) ^ 9 := by
  intro G'
  let H := G.toPauliXZHam hwf
  let threshEff := if split3to2 then 2 else thresh
  let keepI := G.terms.filter fun t => decide (t.ops.length ≤ threshEff)
  let toSplitI := G.terms.filter fun t => decide (threshEff < t.ops.length)
  let M := toSplitI.length
  let sumAbs := (G.terms.map fun t => t.coeff.natAbs).sum
  let B := sumAbs + G.terms.length + 1
  let P := 4 * B
  let s := 2000000 * B ^ 3
  let K_sc : ℕ := if split3to2 then 6 * P * P else P * P
  have hB_ge1 : 1 ≤ B := by dsimp only [B]; omega
  have hP_ge4 : 4 ≤ P := by dsimp only [P]; omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hKsc_pos : 0 < K_sc := by dsimp only [K_sc]; split_ifs <;> positivity
  have hKsc_posR : (0 : ℝ) < (K_sc : ℝ) := by exact_mod_cast hKsc_pos
  -- Auxiliary conversions from `PauliXZTermInt` to `PauliXZTerm G.N`
  let convOps : ∀ (ops : List (ℕ × Bool)), (∀ qp ∈ ops, qp.1 < G.N) → List (Fin G.N × PauliXZ) :=
    fun ops hlt => ops.attach.map fun ⟨qp, hqp⟩ => (⟨qp.1, hlt qp hqp⟩, if qp.2 then PauliXZ.X else PauliXZ.Z)
  have hconvOps_len : ∀ ops hlt, (convOps ops hlt).length = ops.length := fun ops hlt => by
    simp [convOps]
  have hconvOps_fst : ∀ ops hlt, ((convOps ops hlt).map Prod.fst).map Fin.val = ops.map Prod.fst := fun ops hlt => by
    dsimp only [convOps]; rw [List.map_map, List.map_map]
    change (ops.attach.map fun x => x.1.1) = ops.map Prod.fst
    rw [List.map_attach_eq_pmap]; simp [List.pmap_eq_map]
  have hconvOps_nd : ∀ ops hlt, (ops.map Prod.fst).Nodup → ((convOps ops hlt).map Prod.fst).Nodup := fun ops hlt hnd =>
    List.Nodup.of_map Fin.val (by rwa [hconvOps_fst])
  have hH_len : H.length = G.terms.length := by simp [H, GridPauliInt.toPauliXZHam]
  have hH_get : ∀ (k : ℕ) (hk : k < G.terms.length),
      (H[k]'(by rw [hH_len]; exact hk)).ops.length = (G.terms[k]'hk).ops.length ∧
      ((H[k]'(by rw [hH_len]; exact hk)).ops.map Prod.fst).map Fin.val = (G.terms[k]'hk).ops.map Prod.fst := by
    intro k hk
    constructor
    · simp only [H, GridPauliInt.toPauliXZHam, List.getElem_map, List.getElem_attach, List.length_map, List.length_attach]
    · have h1 : (H[k]'(by rw [hH_len]; exact hk)).ops =
          convOps (G.terms[k]'hk).ops (hwf.2.2 _ (List.getElem_mem hk)).2.2 := by
        dsimp only [H, GridPauliInt.toPauliXZHam]; rw [List.getElem_map, List.getElem_attach]
      rw [h1]; exact hconvOps_fst _ _
  have hboundI : ∀ t ∈ G.terms, if split3to2 then t.ops.length ≤ 3 else t.ops.length ≤ 2 * thresh - 2 := by
    intro t ht
    rcases List.mem_iff_getElem.mp ht with ⟨k, hk, rfl⟩
    have hb := hbound (H[k]'(by rw [hH_len]; exact hk)) (List.getElem_mem _)
    rwa [(hH_get k hk).1] at hb
  have hsplit_len_pos : ∀ i : Fin M, 0 < (toSplitI[i.val]'i.isLt).ops.length := fun i => by
    have hgt : threshEff < (toSplitI[i.val]'i.isLt).ops.length := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2
    omega
  have hsplit_mem : ∀ i : Fin M, (toSplitI[i.val]'i.isLt) ∈ G.terms := fun i =>
    (List.mem_filter.mp (List.getElem_mem i.isLt)).1
  have hsplit_wf : ∀ i : Fin M, (toSplitI[i.val]'i.isLt).ops.length ≤ 6 ∧
      ((toSplitI[i.val]'i.isLt).ops.map Prod.fst).Nodup ∧ ∀ qp ∈ (toSplitI[i.val]'i.isLt).ops, qp.1 < G.N :=
    fun i => hwf.2.2 _ (hsplit_mem i)
  -- `medAnchor : Fin M → Fin G.N`
  let medAnchor : Fin M → Fin G.N := fun i =>
    ⟨((toSplitI[i.val]'i.isLt).ops[0]'(hsplit_len_pos i)).1,
      (hsplit_wf i).2.2 _ (List.getElem_mem (hsplit_len_pos i))⟩
  let anchors : List ℕ := toSplitI.map fun t => (t.ops[0]?.map Prod.fst).getD 0
  have hanch_get : ∀ i : Fin M, anchors[i.val]?.getD 0 = (medAnchor i).val := fun i => by
    have hlt : i.val < anchors.length := by simp [anchors, M]
    rw [List.getElem?_eq_getElem hlt]; simp [anchors, medAnchor, List.getElem?_eq_getElem (hsplit_len_pos i)]
  have hrank_eq : ∀ i : Fin M,
      ((List.range i.val).filter fun j => decide (anchors[j]?.getD 0 = (medAnchor i).val)).length =
      medRank medAnchor i := fun i => by
    unfold medRank
    have hmap : ((List.finRange M).filter fun j => decide (j.val < i.val ∧ medAnchor j = medAnchor i)).map Fin.val =
        (List.range i.val).filter fun j => decide (anchors[j]?.getD 0 = (medAnchor i).val) := by
      have hsub : ∀ k (hk : k ≤ M),
          (((List.finRange M).take k).filter fun j => decide (j.val < i.val ∧ medAnchor j = medAnchor i)).map Fin.val =
          (List.range (min k i.val)).filter fun j => decide (anchors[j]?.getD 0 = (medAnchor i).val) := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have htake : (List.finRange M).take (k + 1) = (List.finRange M).take k ++ [⟨k, by omega⟩] := by
            rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
          rw [htake, List.filter_append, List.map_append, ih (by omega)]
          by_cases hki : k < i.val
          · have hmin1 : min (k + 1) i.val = k + 1 := by omega
            have hmin2 : min k i.val = k := by omega
            rw [hmin1, hmin2, List.range_succ, List.filter_append]
            congr 1
            have hanch_k := hanch_get ⟨k, by omega⟩
            simp only [List.filter_cons, List.filter_nil, hki, true_and, hanch_k]
            by_cases hm : medAnchor ⟨k, by omega⟩ = medAnchor i
            · simp [hm]
            · have hne : (medAnchor ⟨k, by omega⟩).val ≠ (medAnchor i).val := fun h => hm (Fin.ext h)
              simp [hm, hne]
          · have hmin1 : min (k + 1) i.val = i.val := by omega
            have hmin2 : min k i.val = i.val := by omega
            rw [hmin1, hmin2]
            simp only [List.filter_cons, List.filter_nil, hki, false_and, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.map_nil, List.append_nil]
      have hfin := hsub M (le_refl M)
      rw [List.take_of_length_le (by simp), Nat.min_eq_right (le_of_lt i.isLt)] at hfin
      exact hfin
    rw [← hmap, List.length_map]
  -- Count bound on `medAnchor` from `hdeg`:
  have hanch_deg : ∀ q : Fin G.N, (List.finRange M).countP (fun i => decide (medAnchor i = q)) ≤ D := fun q => by
    have hcount_toSplit : (List.finRange M).countP (fun i => decide (medAnchor i = q)) ≤
        toSplitI.countP (fun t => decide (q.val ∈ t.ops.map Prod.fst)) := by
      have h1 : (List.finRange M).countP (fun i => decide (medAnchor i = q)) ≤
          (List.finRange M).countP (fun i => decide (q.val ∈ (toSplitI[i.val]'i.isLt).ops.map Prod.fst)) := by
        have hmono : ∀ (l : List (Fin M)) (p1 p2 : Fin M → Bool), (∀ x ∈ l, p1 x = true → p2 x = true) →
            l.countP p1 ≤ l.countP p2 := by
          intro l p1 p2 hp; induction l with
          | nil => simp
          | cons hd tl ih =>
            simp only [List.countP_cons]
            have htl := ih fun x hx => hp x (List.mem_cons_of_mem _ hx)
            have hhd := hp hd (List.mem_cons_self ..)
            cases hp1 : p1 hd <;> cases hp2 : p2 hd <;> simp [List.countP_cons, hp1, hp2] at hhd ⊢ <;> omega
        refine hmono _ _ _ fun i _ hi => ?_
        rw [decide_eq_true_eq] at hi ⊢; rw [← hi]
        exact List.mem_map.mpr ⟨(toSplitI[i.val]'i.isLt).ops[0]'(hsplit_len_pos i), List.getElem_mem _, rfl⟩
      have hmap : (List.finRange M).map (fun i => toSplitI[i.val]'i.isLt) = toSplitI := by
        apply List.ext_getElem (by simp [M]); intro i hi _; simp
      have h2 := List.countP_map (l := List.finRange M) (f := fun i : Fin M => toSplitI[i.val]'i.isLt)
        (p := fun t => decide (q.val ∈ t.ops.map Prod.fst))
      rw [hmap] at h2; rw [h2]; exact h1
    have hsub_deg : toSplitI.countP (fun t => decide (q.val ∈ t.ops.map Prod.fst)) ≤
        G.terms.countP (fun t => decide (q.val ∈ t.ops.map Prod.fst)) :=
      sublist_countP_le (List.filter_sublist (l := G.terms) (p := fun t => decide (threshEff < t.ops.length))) _
    have hdeg_eq : G.terms.countP (fun t => decide (q.val ∈ t.ops.map Prod.fst)) = pauliTermDeg H q := by
      unfold pauliTermDeg
      have hmap_H : H.countP (fun t => decide (q ∈ t.ops.map Prod.fst)) =
          G.terms.attach.countP (fun x => decide (q.val ∈ x.1.ops.map Prod.fst)) := by
        dsimp only [H, GridPauliInt.toPauliXZHam]
        rw [List.countP_map]
        refine List.countP_congr fun x _ => ?_
        simp only [Function.comp_apply, decide_eq_true_eq, List.map_map]
        constructor
        · intro h; rcases List.mem_map.mp h with ⟨⟨qp, hqp⟩, _, hq⟩
          exact List.mem_map.mpr ⟨qp, hqp, congrArg Fin.val hq⟩
        · intro h; rcases List.mem_map.mp h with ⟨qp, hqp, hval⟩
          exact List.mem_map.mpr ⟨⟨qp, hqp⟩, List.mem_attach _ _, Fin.ext hval⟩
      rw [hmap_H]
      have hat : G.terms.attach.map Subtype.val = G.terms := by
        rw [List.map_attach_eq_pmap]; simp [List.pmap_eq_map]
      conv_lhs => rw [← hat]
      rw [List.countP_map]; rfl
    exact le_trans hcount_toSplit (le_trans hsub_deg (by rw [hdeg_eq]; exact hdeg q))
  -- Sites match `liftGridPos (G.posFn hwf) medAnchor D`!
  have hsites_len' : G'.sites.length = G.N + M := by
    simp [G', splitPauliRoundStruct, hwf.1, M, toSplitI, threshEff]
  have hsites_get' : ∀ u : Fin (G.N + M),
      G'.sites[u.val]'(by rw [hsites_len']; exact u.isLt) = liftGridPos (G.posFn hwf) medAnchor D u := fun u => by
    dsimp only [G', splitPauliRoundStruct]
    by_cases hu : u.val < G.N
    · rw [List.getElem_append_left (by simp [hwf.1]; exact hu)]
      simp only [List.getElem_map, liftGridPos, hu, ↓reduceDIte, GridPauliInt.posFn]
    · have hu_ge : (G.sites.map fun p => (((D : ℤ) + 1) * p.1, ((D : ℤ) + 1) * p.2)).length ≤ u.val := by
        simp [hwf.1]; omega
      rw [List.getElem_append_right hu_ge]
      simp only [List.length_map, hwf.1, List.getElem_map, List.getElem_range]
      let i : Fin M := ⟨u.val - G.N, by omega⟩
      have hanch_i : anchors[i.val]?.getD 0 = (medAnchor i).val := hanch_get i
      have hsite_i : G.sites[(medAnchor i).val]?.getD (0, 0) = G.posFn hwf (medAnchor i) := by
        rw [List.getElem?_eq_getElem (by rw [hwf.1]; exact (medAnchor i).isLt)]; rfl
      have hr_i := hrank_eq i
      simp only [liftGridPos, hu, ↓reduceDIte]
      change (((D : ℤ) + 1) * (G.sites[anchors[i.val]?.getD 0]?.getD (0, 0)).1 +
          (((List.range i.val).filter fun j => decide (anchors[j]?.getD 0 = anchors[i.val]?.getD 0)).length : ℤ) + 1,
          ((D : ℤ) + 1) * (G.sites[anchors[i.val]?.getD 0]?.getD (0, 0)).2) = _
      rw [hanch_i, hsite_i, hr_i]
  have hsites_nd' : G'.sites.Nodup := by
    have hinj := liftGridPos_inj (G.posFn_inj hwf) hanch_deg
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have ha' : a < G.N + M := by rwa [← hsites_len']
    have hb' : b < G.N + M := by rwa [← hsites_len']
    have h1 := hsites_get' ⟨a, ha'⟩
    have h2 := hsites_get' ⟨b, hb'⟩
    have heq : liftGridPos (G.posFn hwf) medAnchor D ⟨a, ha'⟩ = liftGridPos (G.posFn hwf) medAnchor D ⟨b, hb'⟩ := by
      rw [← h1, ← h2]; exact hab
    exact Fin.ext (by simpa using congrArg Fin.val (hinj heq))
  -- Define `splitBody` matching `splitPauliRoundStruct`'s per-mediator emission!
  let splitBody : ℕ → List PauliXZTermInt := fun i =>
    let t := toSplitI[i]?.getD ⟨0, []⟩
    let cAbs := t.coeff.natAbs
    let sgn : ℤ := if 0 ≤ t.coeff then 1 else -1
    let qMed := G.N + i
    if split3to2 then
      let a := Nat.sqrt (6 * cAbs * P * P)
      let opA := t.ops.take 1
      let opB := (t.ops.drop 1).take 1
      let opC := t.ops.drop 2
      let h0C : ℤ := (24 * P * P * s * s : ℕ)
      let h0Ch : ℤ := (12 * P * P * s * s : ℕ)
      let vmC : ℤ := (6 * s * P * a : ℕ)
      let aSq : ℤ := (a * a : ℕ)
      [ ⟨h0C, []⟩, ⟨-h0C, [(qMed, false)]⟩, ⟨h0Ch, opC⟩, ⟨-h0Ch, (qMed, false) :: opC⟩,
        ⟨vmC, (qMed, true) :: opA⟩, ⟨sgn * vmC, (qMed, true) :: opB⟩,
        ⟨2 * aSq, []⟩, ⟨-aSq, opC⟩, ⟨sgn * (2 * aSq), opA ++ opB⟩ ]
    else
      let a := Nat.sqrt (cAbs * P * P)
      let opA := t.ops.take (thresh - 1)
      let opB := t.ops.drop (thresh - 1)
      let h0C : ℤ := (P * P * s * s : ℕ)
      let vmC : ℤ := (s * P * a : ℕ)
      let aSq : ℤ := (a * a : ℕ)
      [ ⟨h0C, []⟩, ⟨-h0C, [(qMed, false)]⟩,
        ⟨vmC, (qMed, true) :: opA⟩, ⟨-(sgn * vmC), (qMed, true) :: opB⟩,
        ⟨aSq, []⟩ ]
  have hG'_terms_eq : G'.terms = (keepI.map fun t => ⟨(K_sc : ℤ) * t.coeff, t.ops⟩) ++ (List.range M).flatMap splitBody := rfl
  -- Well-formedness + locality `≤ threshEff` for `G'.terms`!
  have hterms_wf : ∀ t ∈ G'.terms, t.ops.length ≤ threshEff ∧ t.ops.length ≤ 6 ∧
      (t.ops.map Prod.fst).Nodup ∧ ∀ qp ∈ t.ops, qp.1 < G.N + M := by
    intro t ht
    rw [hG'_terms_eq] at ht
    rcases List.mem_append.mp ht with hk | hs
    · rcases List.mem_map.mp hk with ⟨t0, ht0, rfl⟩
      have hmem := List.mem_filter.mp ht0
      have hwf0 := hwf.2.2 t0 hmem.1
      exact ⟨of_decide_eq_true hmem.2, hwf0.1, hwf0.2.1, fun qp hqp => by have := hwf0.2.2 qp hqp; omega⟩
    · rcases List.mem_flatMap.mp hs with ⟨i, hi, hti⟩
      simp only [List.mem_range] at hi
      let fi : Fin M := ⟨i, hi⟩
      have hget : toSplitI[i]?.getD ⟨0, []⟩ = (toSplitI[fi.val]'fi.isLt) := by
        rw [List.getElem?_eq_getElem hi]; rfl
      have hwf_i := hsplit_wf fi
      have hb_i := hboundI _ (hsplit_mem fi)
      have hgt_i : threshEff < (toSplitI[fi.val]'fi.isLt).ops.length :=
        of_decide_eq_true (List.mem_filter.mp (List.getElem_mem fi.isLt)).2
      have hqmed_not : ∀ l : List (ℕ × Bool), (∀ qp ∈ l, qp.1 < G.N) → G.N + i ∉ l.map Prod.fst := fun l hl h => by
        rcases List.mem_map.mp h with ⟨qp, hqp, heq⟩; have := hl qp hqp; omega
      have hnd_sub : ∀ (l1 l2 : List (ℕ × Bool)), ((l1 ++ l2).map Prod.fst).Nodup →
          (l1.map Prod.fst).Nodup ∧ (l2.map Prod.fst).Nodup := fun l1 l2 h => by
        rw [List.map_append, List.nodup_append] at h; exact ⟨h.1, h.2.1⟩
      dsimp only [splitBody] at hti
      rw [hget] at hti
      by_cases h3 : split3to2 = true
      · simp only [h3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hti
        have hlen3 : (toSplitI[fi.val]'fi.isLt).ops.length = 3 := by simp [h3, threshEff] at hb_i hgt_i; omega
        have hsplit3 : (toSplitI[fi.val]'fi.isLt).ops =
            (toSplitI[fi.val]'fi.isLt).ops.take 1 ++ (((toSplitI[fi.val]'fi.isLt).ops.drop 1).take 1 ++ (toSplitI[fi.val]'fi.isLt).ops.drop 2) := by
          match hm : (toSplitI[fi.val]'fi.isLt).ops with
          | [a, b, c] => rfl
          | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [hm] at hlen3
        have hndA : (((toSplitI[fi.val]'fi.isLt).ops.take 1).map Prod.fst).Nodup :=
          (hnd_sub _ _ (by rw [← hsplit3]; exact hwf_i.2.1)).1
        have hndBC := (hnd_sub _ _ (by rw [← hsplit3]; exact hwf_i.2.1)).2
        have hndB : ((((toSplitI[fi.val]'fi.isLt).ops.drop 1).take 1).map Prod.fst).Nodup := (hnd_sub _ _ hndBC).1
        have hndC : (((toSplitI[fi.val]'fi.isLt).ops.drop 2).map Prod.fst).Nodup := (hnd_sub _ _ hndBC).2
        have hndAB : (((toSplitI[fi.val]'fi.isLt).ops.take 1 ++ ((toSplitI[fi.val]'fi.isLt).ops.drop 1).take 1).map Prod.fst).Nodup := by
          have h2 : (toSplitI[fi.val]'fi.isLt).ops =
              ((toSplitI[fi.val]'fi.isLt).ops.take 1 ++ ((toSplitI[fi.val]'fi.isLt).ops.drop 1).take 1) ++ (toSplitI[fi.val]'fi.isLt).ops.drop 2 :=
            hsplit3.trans (List.append_assoc _ _ _).symm
          exact (hnd_sub _ _ (by rw [← h2]; exact hwf_i.2.1)).1
        have hlt_take : ∀ qp ∈ (toSplitI[fi.val]'fi.isLt).ops.take 1, qp.1 < G.N := fun qp hqp =>
          hwf_i.2.2 qp (List.mem_of_mem_take hqp)
        have hlt_mid : ∀ qp ∈ ((toSplitI[fi.val]'fi.isLt).ops.drop 1).take 1, qp.1 < G.N := fun qp hqp =>
          hwf_i.2.2 qp (List.mem_of_mem_drop (List.mem_of_mem_take hqp))
        have hlt_drop : ∀ qp ∈ (toSplitI[fi.val]'fi.isLt).ops.drop 2, qp.1 < G.N := fun qp hqp =>
          hwf_i.2.2 qp (List.mem_of_mem_drop hqp)
        rcases hti with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by simp [threshEff, h3], by simp, by simp, by simp⟩
        · exact ⟨by simp [threshEff, h3], by simp, by simp, fun qp hqp => by simp at hqp; rw [hqp]; omega⟩
        · exact ⟨by simp [threshEff, h3, hlen3], by simp [hlen3], hndC, fun qp hqp => by have := hlt_drop qp hqp; omega⟩
        · exact ⟨by simp [threshEff, h3, hlen3], by simp [hlen3],
            List.nodup_cons.mpr ⟨hqmed_not _ hlt_drop, hndC⟩,
            fun qp hqp => by rcases List.mem_cons.mp hqp with rfl | hm; omega; have := hlt_drop qp hm; omega⟩
        · exact ⟨by simp [threshEff, h3], by simp,
            List.nodup_cons.mpr ⟨hqmed_not _ hlt_take, hndA⟩,
            fun qp hqp => by rcases List.mem_cons.mp hqp with rfl | hm; omega; have := hlt_take qp hm; omega⟩
        · exact ⟨by simp [threshEff, h3], by simp,
            List.nodup_cons.mpr ⟨hqmed_not _ hlt_mid, hndB⟩,
            fun qp hqp => by rcases List.mem_cons.mp hqp with rfl | hm; omega; have := hlt_mid qp hm; omega⟩
        · exact ⟨by simp [threshEff, h3], by simp, by simp, by simp⟩
        · exact ⟨by simp [threshEff, h3, hlen3], by simp [hlen3], hndC, fun qp hqp => by have := hlt_drop qp hqp; omega⟩
        · exact ⟨by simp [threshEff, h3]; omega, by simp; omega, hndAB,
            fun qp hqp => by rcases List.mem_append.mp hqp with h1 | h2; have := hlt_take qp h1; omega; have := hlt_mid qp h2; omega⟩
      · simp only [h3, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hti
        have hth2 : 2 ≤ thresh ∧ thresh ≤ 6 := by simpa [h3] using hth
        have hb_f : (toSplitI[fi.val]'fi.isLt).ops.length ≤ 2 * thresh - 2 := by simpa [h3] using hb_i
        have hndAB := hnd_sub ((toSplitI[fi.val]'fi.isLt).ops.take (thresh - 1)) ((toSplitI[fi.val]'fi.isLt).ops.drop (thresh - 1))
          (by rw [List.take_append_drop]; exact hwf_i.2.1)
        have hltA : ∀ qp ∈ (toSplitI[fi.val]'fi.isLt).ops.take (thresh - 1), qp.1 < G.N := fun qp hqp =>
          hwf_i.2.2 qp (List.mem_of_mem_take hqp)
        have hltB : ∀ qp ∈ (toSplitI[fi.val]'fi.isLt).ops.drop (thresh - 1), qp.1 < G.N := fun qp hqp =>
          hwf_i.2.2 qp (List.mem_of_mem_drop hqp)
        rcases hti with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by simp [threshEff, h3], by simp, by simp, by simp⟩
        · exact ⟨by simp [threshEff, h3]; omega, by simp, by simp, fun qp hqp => by simp at hqp; rw [hqp]; omega⟩
        · exact ⟨by simp [threshEff, h3]; omega, by simp; omega,
            List.nodup_cons.mpr ⟨hqmed_not _ hltA, hndAB.1⟩,
            fun qp hqp => by rcases List.mem_cons.mp hqp with rfl | hm; omega; have := hltA qp hm; omega⟩
        · exact ⟨by simp [threshEff, h3]; omega, by simp; omega,
            List.nodup_cons.mpr ⟨hqmed_not _ hltB, hndAB.2⟩,
            fun qp hqp => by rcases List.mem_cons.mp hqp with rfl | hm; omega; have := hltB qp hm; omega⟩
        · exact ⟨by simp [threshEff, h3], by simp, by simp, by simp⟩
  have hwf' : G'.WellFormed :=
    ⟨hsites_len', hsites_nd', fun t ht => let h := hterms_wf t ht; ⟨h.2.1, h.2.2.1, h.2.2.2⟩⟩
  have hM_le : M ≤ G.terms.length := List.length_filter_le _ _
  have hterms_len' : G'.terms.length ≤ 10 * G.terms.length := by
    rw [hG'_terms_eq, List.length_append, List.length_map]
    have hk_le : keepI.length ≤ G.terms.length := List.length_filter_le _ _
    have hs_le : ∀ n, ((List.range n).flatMap splitBody).length ≤ 9 * n := fun n => by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
        have hsb : (splitBody k).length ≤ 9 := by dsimp only [splitBody]; split_ifs <;> simp
        omega
    have hsp := hs_le M; omega
  have hloc' : ∀ t ∈ G'.toPauliXZHam hwf', t.ops.length ≤ threshEff := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨⟨ti, hti⟩, _, rfl⟩
    simpa [List.length_map, List.length_attach] using (hterms_wf ti hti).1
  -- Term-radius bound `(D + 1) * R + D` on `G'.posFn hwf'`:
  have hrad' : HasTermRadius (G'.toPauliXZHam hwf') (G'.posFn hwf') ((D + 1) * R + D) := by
    intro t' ht' u hu v hv
    rcases List.mem_map.mp ht' with ⟨⟨ti, hti⟩, _, rfl⟩
    have hu_in : u.val ∈ ti.ops.map Prod.fst := by
      rcases List.mem_map.mp hu with ⟨⟨u0, _⟩, hmem, rfl⟩
      rcases List.mem_map.mp hmem with ⟨⟨qp, hqp⟩, _, heq⟩
      cases heq; exact List.mem_map.mpr ⟨qp, hqp, rfl⟩
    have hv_in : v.val ∈ ti.ops.map Prod.fst := by
      rcases List.mem_map.mp hv with ⟨⟨v0, _⟩, hmem, rfl⟩
      rcases List.mem_map.mp hmem with ⟨⟨qp, hqp⟩, _, heq⟩
      cases heq; exact List.mem_map.mpr ⟨qp, hqp, rfl⟩
    have hpos_eq' : G'.posFn hwf' = liftGridPos (G.posFn hwf) medAnchor D := funext hsites_get'
    rw [hpos_eq']
    set K : ℤ := (D : ℤ) + 1
    have hK_nn : 0 ≤ K := by dsimp only [K]; omega
    have hrad_int : ∀ (t0 : PauliXZTermInt) (ht0 : t0 ∈ G.terms) (q1 q2 : Fin G.N),
        q1.val ∈ t0.ops.map Prod.fst → q2.val ∈ t0.ops.map Prod.fst →
        |(G.posFn hwf q1).1 - (G.posFn hwf q2).1| ≤ (R : ℤ) ∧
        |(G.posFn hwf q1).2 - (G.posFn hwf q2).2| ≤ (R : ℤ) := by
      intro t0 ht0 q1 q2 hq1 hq2
      rcases List.mem_iff_getElem.mp ht0 with ⟨k, hk, rfl⟩
      have hmemH : H[k]'(by rw [hH_len]; exact hk) ∈ H := List.getElem_mem _
      have hq_in : ∀ q : Fin G.N, q.val ∈ (G.terms[k]'hk).ops.map Prod.fst →
          q ∈ (H[k]'(by rw [hH_len]; exact hk)).ops.map Prod.fst := fun q hq => by
        rw [← (hH_get k hk).2] at hq
        rcases List.mem_map.mp hq with ⟨q', hq', hval⟩
        exact Fin.ext hval ▸ hq'
      exact hrad _ hmemH q1 (hq_in q1 hq1) q2 (hq_in q2 hq2)
    rw [hG'_terms_eq] at hti
    rcases List.mem_append.mp hti with hkp | hsp
    · rcases List.mem_map.mp hkp with ⟨t0, ht0, rfl⟩
      have ht0_mem : t0 ∈ G.terms := (List.mem_filter.mp ht0).1
      have hwf0 := hwf.2.2 t0 ht0_mem
      have huN : u.val < G.N := by
        rcases List.mem_map.mp hu_in with ⟨qp, hqp, hval⟩; rw [← hval]; exact hwf0.2.2 qp hqp
      have hvN : v.val < G.N := by
        rcases List.mem_map.mp hv_in with ⟨qp, hqp, hval⟩; rw [← hval]; exact hwf0.2.2 qp hqp
      have huo : u = origEmb G.N M ⟨u.val, huN⟩ := Fin.ext rfl
      have hvo : v = origEmb G.N M ⟨v.val, hvN⟩ := Fin.ext rfl
      rw [huo, hvo, liftGridPos_orig, liftGridPos_orig]
      have ⟨hx, hy⟩ := hrad_int t0 ht0_mem ⟨u.val, huN⟩ ⟨v.val, hvN⟩ hu_in hv_in
      have hdx : K * (G.posFn hwf ⟨u.val, huN⟩).1 - K * (G.posFn hwf ⟨v.val, hvN⟩).1 =
          K * ((G.posFn hwf ⟨u.val, huN⟩).1 - (G.posFn hwf ⟨v.val, hvN⟩).1) := by ring
      have hdy : K * (G.posFn hwf ⟨u.val, huN⟩).2 - K * (G.posFn hwf ⟨v.val, hvN⟩).2 =
          K * ((G.posFn hwf ⟨u.val, huN⟩).2 - (G.posFn hwf ⟨v.val, hvN⟩).2) := by ring
      rw [hdx, hdy, abs_mul, abs_mul, abs_of_nonneg hK_nn]
      have hcastR : (((D + 1) * R + D : ℕ) : ℤ) = K * (R : ℤ) + (D : ℤ) := by dsimp only [K]; push_cast; ring
      rw [hcastR]
      have hD_nn : (0 : ℤ) ≤ (D : ℤ) := Nat.cast_nonneg D
      exact ⟨by have hmul := mul_le_mul_of_nonneg_left hx hK_nn; linarith only [hmul, hD_nn],
             by have hmul := mul_le_mul_of_nonneg_left hy hK_nn; linarith only [hmul, hD_nn]⟩
    · rcases List.mem_flatMap.mp hsp with ⟨i, hi, hti'⟩
      simp only [List.mem_range] at hi
      let fi : Fin M := ⟨i, hi⟩
      have hget : toSplitI[i]?.getD ⟨0, []⟩ = (toSplitI[fi.val]'fi.isLt) := by rw [List.getElem?_eq_getElem hi]; rfl
      have hwf_i := hsplit_wf fi
      have hsub_i : ∀ w ∈ ti.ops.map Prod.fst, w = G.N + i ∨ w ∈ (toSplitI[fi.val]'fi.isLt).ops.map Prod.fst := by
        intro w hw
        have hmem_take : ∀ k, w ∈ ((toSplitI[fi.val]'fi.isLt).ops.take k).map Prod.fst → w ∈ (toSplitI[fi.val]'fi.isLt).ops.map Prod.fst := fun k h => by
          rcases List.mem_map.mp h with ⟨qp, hqp, rfl⟩; exact List.mem_map.mpr ⟨qp, List.mem_of_mem_take hqp, rfl⟩
        have hmem_drop : ∀ k, w ∈ ((toSplitI[fi.val]'fi.isLt).ops.drop k).map Prod.fst → w ∈ (toSplitI[fi.val]'fi.isLt).ops.map Prod.fst := fun k h => by
          rcases List.mem_map.mp h with ⟨qp, hqp, rfl⟩; exact List.mem_map.mpr ⟨qp, List.mem_of_mem_drop hqp, rfl⟩
        have hmem_mid : w ∈ (((toSplitI[fi.val]'fi.isLt).ops.drop 1).take 1).map Prod.fst → w ∈ (toSplitI[fi.val]'fi.isLt).ops.map Prod.fst := fun h => by
          rcases List.mem_map.mp h with ⟨qp, hqp, rfl⟩
          exact List.mem_map.mpr ⟨qp, List.mem_of_mem_drop (List.mem_of_mem_take hqp), rfl⟩
        dsimp only [splitBody] at hti'
        rw [hget] at hti'
        by_cases h3 : split3to2 = true
        · simp only [h3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hti'
          rcases hti' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp at hw
          · simp at hw; exact Or.inl hw
          · exact Or.inr (hmem_drop 2 hw)
          · simp only [List.map_cons, List.mem_cons] at hw; rcases hw with rfl | h; exact Or.inl rfl; exact Or.inr (hmem_drop 2 h)
          · simp only [List.map_cons, List.mem_cons] at hw; rcases hw with rfl | h; exact Or.inl rfl; exact Or.inr (hmem_take 1 h)
          · simp only [List.map_cons, List.mem_cons] at hw; rcases hw with rfl | h; exact Or.inl rfl; exact Or.inr (hmem_mid h)
          · simp at hw
          · exact Or.inr (hmem_drop 2 hw)
          · rw [List.map_append, List.mem_append] at hw; rcases hw with h | h; exact Or.inr (hmem_take 1 h); exact Or.inr (hmem_mid h)
        · simp only [h3, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hti'
          rcases hti' with rfl | rfl | rfl | rfl | rfl
          · simp at hw
          · simp at hw; exact Or.inl hw
          · simp only [List.map_cons, List.mem_cons] at hw; rcases hw with rfl | h; exact Or.inl rfl; exact Or.inr (hmem_take _ h)
          · simp only [List.map_cons, List.mem_cons] at hw; rcases hw with rfl | h; exact Or.inl rfl; exact Or.inr (hmem_drop _ h)
          · simp at hw
      have hanch_mem : (medAnchor fi).val ∈ (toSplitI[fi.val]'fi.isLt).ops.map Prod.fst :=
        List.mem_map.mpr ⟨(toSplitI[fi.val]'fi.isLt).ops[0]'(hsplit_len_pos fi), List.getElem_mem _, rfl⟩
      have hri : (medRank medAnchor fi : ℤ) + 1 ≤ (D : ℤ) := by
        have hlt := lt_of_lt_of_le (medRank_lt_countP medAnchor fi) (hanch_deg (medAnchor fi)); omega
      have hrep : ∀ w : Fin (G.N + M), w.val ∈ ti.ops.map Prod.fst →
          ∃ q : Fin G.N, q.val ∈ (toSplitI[fi.val]'fi.isLt).ops.map Prod.fst ∧ ∃ dx : ℤ, 0 ≤ dx ∧ dx ≤ (D : ℤ) ∧
            liftGridPos (G.posFn hwf) medAnchor D w = (K * (G.posFn hwf q).1 + dx, K * (G.posFn hwf q).2) := fun w hw => by
        rcases hsub_i w.val hw with hmed | horig
        · have hw' : w = medIdx G.N M fi := Fin.ext (by simp [medIdx_val, fi, hmed])
          rw [hw', liftGridPos_med]
          exact ⟨medAnchor fi, hanch_mem, (medRank medAnchor fi : ℤ) + 1, by omega, hri, by ext <;> dsimp only [K] <;> ring⟩
        · have hwN : w.val < G.N := by
            rcases List.mem_map.mp horig with ⟨qp, hqp, hval⟩; rw [← hval]; exact hwf_i.2.2 qp hqp
          have hw' : w = origEmb G.N M ⟨w.val, hwN⟩ := Fin.ext rfl
          rw [hw', liftGridPos_orig]
          exact ⟨⟨w.val, hwN⟩, horig, 0, le_refl 0, by omega, by ext <;> dsimp only [K] <;> ring⟩
      obtain ⟨q1, hq1, dx1, hdx1_0, hdx1_D, hpu⟩ := hrep u hu_in
      obtain ⟨q2, hq2, dx2, hdx2_0, hdx2_D, hpv⟩ := hrep v hv_in
      have ⟨hx, hy⟩ := hrad_int _ (hsplit_mem fi) q1 q2 hq1 hq2
      rw [hpu, hpv]
      have hdx : (K * (G.posFn hwf q1).1 + dx1) - (K * (G.posFn hwf q2).1 + dx2) =
          K * ((G.posFn hwf q1).1 - (G.posFn hwf q2).1) + (dx1 - dx2) := by ring
      have hdy : K * (G.posFn hwf q1).2 - K * (G.posFn hwf q2).2 =
          K * ((G.posFn hwf q1).2 - (G.posFn hwf q2).2) := by ring
      rw [hdx, hdy]
      have hx1 : |K * ((G.posFn hwf q1).1 - (G.posFn hwf q2).1)| ≤ K * (R : ℤ) := by
        rw [abs_mul, abs_of_nonneg hK_nn]; exact mul_le_mul_of_nonneg_left hx hK_nn
      have hx2 : |dx1 - dx2| ≤ (D : ℤ) := by rw [abs_le]; constructor <;> omega
      have htri := abs_add_le (K * ((G.posFn hwf q1).1 - (G.posFn hwf q2).1)) (dx1 - dx2)
      have hy1 : |K * ((G.posFn hwf q1).2 - (G.posFn hwf q2).2)| ≤ K * (R : ℤ) := by
        rw [abs_mul, abs_of_nonneg hK_nn]; exact mul_le_mul_of_nonneg_left hy hK_nn
      have hcastR : (((D + 1) * R + D : ℕ) : ℤ) = K * (R : ℤ) + (D : ℤ) := by dsimp only [K]; push_cast; ring
      have hD_nn : (0 : ℤ) ≤ (D : ℤ) := Nat.cast_nonneg D
      rw [hcastR]
      exact ⟨by linarith only [htri, hx1, hx2], by linarith only [hy1, hD_nn]⟩
  -- Degree bound `≤ max (6 * D) 6`:
  have hdeg' : ∀ q' : Fin G'.N, pauliTermDeg (G'.toPauliXZHam hwf') q' ≤ max (6 * D) 6 := by
    intro q'
    have hdeg_int : ∀ (G0 : GridPauliInt) (hwf0 : G0.WellFormed) (q0 : Fin G0.N),
        pauliTermDeg (G0.toPauliXZHam hwf0) q0 = G0.terms.countP (fun t => decide (q0.val ∈ t.ops.map Prod.fst)) := by
      intro G0 hwf0 q0
      unfold pauliTermDeg GridPauliInt.toPauliXZHam
      rw [List.countP_map]
      have h1 : G0.terms.attach.countP ((fun t : PauliXZTerm G0.N => decide (q0 ∈ t.ops.map Prod.fst)) ∘
          fun x : { t // t ∈ G0.terms } =>
            ({ coeff := (x.1.coeff : ℝ)
               ops := x.1.ops.attach.map fun ⟨qp, hqp⟩ =>
                 (⟨qp.1, (hwf0.2.2 x.1 x.2).2.2 qp hqp⟩, if qp.2 then PauliXZ.X else PauliXZ.Z)
               nodup := by
                 have hnd := (hwf0.2.2 x.1 x.2).2.1
                 have hmap : ((x.1.ops.attach.map fun ⟨qp, hqp⟩ =>
                     ((⟨qp.1, (hwf0.2.2 x.1 x.2).2.2 qp hqp⟩ : Fin G0.N), if qp.2 then PauliXZ.X else PauliXZ.Z)).map Prod.fst).map Fin.val =
                     x.1.ops.map Prod.fst := by
                   rw [List.map_map, List.map_map]
                   change (x.1.ops.attach.map fun y => y.1.1) = x.1.ops.map Prod.fst
                   rw [List.map_attach_eq_pmap]; simp [List.pmap_eq_map]
                 exact List.Nodup.of_map Fin.val (by rwa [hmap]) } : PauliXZTerm G0.N)) =
          G0.terms.attach.countP (fun x => decide (q0.val ∈ x.1.ops.map Prod.fst)) := by
        refine List.countP_congr fun x _ => ?_
        simp only [Function.comp_apply, decide_eq_true_eq]
        constructor
        · intro h; rcases List.mem_map.mp h with ⟨⟨q1, _⟩, hmem, rfl⟩
          rcases List.mem_map.mp hmem with ⟨⟨qp, hqp⟩, _, heq⟩
          cases heq; exact List.mem_map.mpr ⟨qp, hqp, rfl⟩
        · intro h; rcases List.mem_map.mp h with ⟨qp, hqp, hval⟩
          refine List.mem_map.mpr ⟨(⟨qp.1, (hwf0.2.2 x.1 x.2).2.2 qp hqp⟩, if qp.2 then PauliXZ.X else PauliXZ.Z), ?_, Fin.ext hval⟩
          exact List.mem_map.mpr ⟨⟨qp, hqp⟩, List.mem_attach _ _, rfl⟩
      rw [h1]
      have hat : G0.terms.attach.map Subtype.val = G0.terms := by
        rw [List.map_attach_eq_pmap]; simp [List.pmap_eq_map]
      conv_rhs => rw [← hat]
      rw [List.countP_map]; rfl
    rw [hdeg_int G' hwf' q', hG'_terms_eq, List.countP_append, List.countP_map]
    -- Helper: countP over flatMap
    have hcf : ∀ (l : List ℕ) (f : ℕ → List PauliXZTermInt) (p : PauliXZTermInt → Bool) (g : ℕ → Bool) (c : ℕ),
        (∀ x ∈ l, (f x).countP p ≤ if g x then c else 0) →
        (l.flatMap f).countP p ≤ c * l.countP g := by
      intro l f p g c hf; induction l with
      | nil => simp
      | cons hd tl ih =>
        rw [List.flatMap_cons, List.countP_append, List.countP_cons]
        have h1 := hf hd (List.mem_cons_self ..)
        have h2 := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
        cases hgd : g hd <;> simp only [hgd, ↓reduceIte, Bool.false_eq_true] at h1 ⊢
        · rw [Nat.add_zero]; omega
        · rw [Nat.mul_add, Nat.mul_one]; omega
    by_cases hqN : q'.val < G.N
    · -- Original qubit `q'.val < G.N`:
      have hdeg_q : G.terms.countP (fun t => decide (q'.val ∈ t.ops.map Prod.fst)) ≤ D := by
        rw [← hdeg_int G hwf ⟨q'.val, hqN⟩]; exact hdeg ⟨q'.val, hqN⟩
      have hpart : G.terms.countP (fun t => decide (q'.val ∈ t.ops.map Prod.fst)) =
          keepI.countP (fun t => decide (q'.val ∈ t.ops.map Prod.fst)) +
          toSplitI.countP (fun t => decide (q'.val ∈ t.ops.map Prod.fst)) := by
        have hgen : ∀ l : List PauliXZTermInt,
            l.countP (fun t => decide (q'.val ∈ t.ops.map Prod.fst)) =
            (l.filter fun t => decide (t.ops.length ≤ threshEff)).countP (fun t => decide (q'.val ∈ t.ops.map Prod.fst)) +
            (l.filter fun t => decide (threshEff < t.ops.length)).countP (fun t => decide (q'.val ∈ t.ops.map Prod.fst)) := by
          intro l; induction l with
          | nil => simp
          | cons hd tl ih =>
            by_cases hle : hd.ops.length ≤ threshEff
            · have hnot : ¬(threshEff < hd.ops.length) := by omega
              simp only [List.filter_cons, decide_eq_true hle, decide_eq_false hnot, ↓reduceIte, Bool.false_eq_true, List.countP_cons, ih]
              omega
            · have hgt : threshEff < hd.ops.length := by omega
              simp only [List.filter_cons, decide_eq_false hle, decide_eq_true hgt, ↓reduceIte, Bool.false_eq_true, List.countP_cons, ih]
              omega
        exact hgen G.terms
      have hsp_le : ((List.range M).flatMap splitBody).countP (fun t => decide (q'.val ∈ t.ops.map Prod.fst)) ≤
          6 * ((List.range M).countP fun i => decide (q'.val ∈ (toSplitI[i]?.getD ⟨0, []⟩).ops.map Prod.fst)) := by
        refine hcf (List.range M) splitBody _ _ 6 fun i hi => ?_
        simp only [List.mem_range] at hi
        let fi : Fin M := ⟨i, hi⟩
        have hget : toSplitI[i]?.getD ⟨0, []⟩ = (toSplitI[fi.val]'fi.isLt) := by rw [List.getElem?_eq_getElem hi]; rfl
        have hne : q'.val ≠ G.N + i := by omega
        dsimp only [splitBody]; rw [hget]
        by_cases hm : q'.val ∈ (toSplitI[fi.val]'fi.isLt).ops.map Prod.fst
        · simp only [hm, decide_true, ↓reduceIte]
          have hite1 : ∀ b : Bool, (if b = true then 1 else 0) ≤ 1 := fun b => by cases b <;> decide
          by_cases h3 : split3to2 = true
          · simp only [h3, ↓reduceIte, List.countP_cons, List.countP_nil, List.map_nil, List.map_cons,
              List.mem_cons, List.not_mem_nil, hne, or_false, false_or, decide_false, Bool.false_eq_true, ↓reduceIte]
            have h1 := hite1 (decide (q'.val ∈ ((toSplitI[fi.val]'fi.isLt).ops.drop 2).map Prod.fst))
            have h2 := hite1 (decide (q'.val ∈ ((toSplitI[fi.val]'fi.isLt).ops.take 1).map Prod.fst))
            have h3' := hite1 (decide (q'.val ∈ (((toSplitI[fi.val]'fi.isLt).ops.drop 1).take 1).map Prod.fst))
            have h4 := hite1 (decide (q'.val ∈ (((toSplitI[fi.val]'fi.isLt).ops.take 1 ++ ((toSplitI[fi.val]'fi.isLt).ops.drop 1).take 1).map Prod.fst)))
            omega
          · simp only [h3, Bool.false_eq_true, ↓reduceIte, List.countP_cons, List.countP_nil, List.map_nil, List.map_cons,
              List.mem_cons, List.not_mem_nil, hne, or_false, false_or, decide_false, Bool.false_eq_true, ↓reduceIte]
            have h1 := hite1 (decide (q'.val ∈ ((toSplitI[fi.val]'fi.isLt).ops.take (thresh - 1)).map Prod.fst))
            have h2 := hite1 (decide (q'.val ∈ ((toSplitI[fi.val]'fi.isLt).ops.drop (thresh - 1)).map Prod.fst))
            omega
        · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hnot_take : ∀ k, q'.val ∉ ((toSplitI[fi.val]'fi.isLt).ops.take k).map Prod.fst := fun k h =>
            hm (by rcases List.mem_map.mp h with ⟨qp, hqp, hval⟩; exact List.mem_map.mpr ⟨qp, List.mem_of_mem_take hqp, hval⟩)
          have hnot_drop : ∀ k, q'.val ∉ ((toSplitI[fi.val]'fi.isLt).ops.drop k).map Prod.fst := fun k h =>
            hm (by rcases List.mem_map.mp h with ⟨qp, hqp, hval⟩; exact List.mem_map.mpr ⟨qp, List.mem_of_mem_drop hqp, hval⟩)
          have hnot_mid : q'.val ∉ (((toSplitI[fi.val]'fi.isLt).ops.drop 1).take 1).map Prod.fst := fun h =>
            hm (by rcases List.mem_map.mp h with ⟨qp, hqp, hval⟩; exact List.mem_map.mpr ⟨qp, List.mem_of_mem_drop (List.mem_of_mem_take hqp), hval⟩)
          have hnot_ab : q'.val ∉ (((toSplitI[fi.val]'fi.isLt).ops.take 1 ++ ((toSplitI[fi.val]'fi.isLt).ops.drop 1).take 1).map Prod.fst) := fun h => by
            rw [List.map_append, List.mem_append] at h; rcases h with h1 | h2; exact hnot_take 1 h1; exact hnot_mid h2
          by_cases h3 : split3to2 = true
          · simp only [h3, ↓reduceIte, List.countP_cons, List.countP_nil, List.map_nil, List.map_cons,
              List.mem_cons, List.not_mem_nil, hne, or_false, false_or, decide_false, Bool.false_eq_true, ↓reduceIte,
              decide_eq_false (hnot_take 1), decide_eq_false hnot_mid, decide_eq_false (hnot_drop 2),
              decide_eq_false hnot_ab]; omega
          · simp only [h3, Bool.false_eq_true, ↓reduceIte, List.countP_cons, List.countP_nil, List.map_nil, List.map_cons,
              List.mem_cons, List.not_mem_nil, hne, or_false, false_or, decide_false, Bool.false_eq_true, ↓reduceIte,
              decide_eq_false (hnot_take (thresh - 1)), decide_eq_false (hnot_drop (thresh - 1))]; omega
      have hcnt_eq : ((List.range M).countP fun i => decide (q'.val ∈ (toSplitI[i]?.getD ⟨0, []⟩).ops.map Prod.fst)) =
          toSplitI.countP (fun t => decide (q'.val ∈ t.ops.map Prod.fst)) := by
        have hmap : (List.range M).map (fun i => toSplitI[i]?.getD ⟨0, []⟩) = toSplitI := by
          apply List.ext_getElem (by simp [M]); intro i hi _; simp [List.getElem?_eq_getElem (by simpa [M] using hi)]
        conv_rhs => rw [← hmap]
        rw [List.countP_map]; rfl
      rw [hcnt_eq] at hsp_le
      have hkp_eq : keepI.countP ((fun t : PauliXZTermInt => decide (q'.val ∈ t.ops.map Prod.fst)) ∘ fun t => ⟨(K_sc : ℤ) * t.coeff, t.ops⟩) =
          keepI.countP (fun t => decide (q'.val ∈ t.ops.map Prod.fst)) := rfl
      rw [hkp_eq]
      exact le_trans (by omega : _ ≤ 6 * D) (le_max_left _ _)
    · -- Mediator qubit `q'.val = G.N + i0`:
      have hkp0 : keepI.countP ((fun t : PauliXZTermInt => decide (q'.val ∈ t.ops.map Prod.fst)) ∘ fun t => ⟨(K_sc : ℤ) * t.coeff, t.ops⟩) = 0 := by
        refine List.countP_eq_zero.mpr fun t ht => ?_
        simp only [Function.comp_apply, decide_eq_true_eq]
        intro hmem; rcases List.mem_map.mp hmem with ⟨qp, hqp, hval⟩
        have := (hwf.2.2 t (List.mem_filter.mp ht).1).2.2 qp hqp; omega
      rw [hkp0, zero_add]
      let i0 := q'.val - G.N
      have hi0_lt : i0 < M := by have hN' : G'.N = G.N + M := rfl; have := q'.isLt; omega
      have hsp_le : ((List.range M).flatMap splitBody).countP (fun t => decide (q'.val ∈ t.ops.map Prod.fst)) ≤
          6 * ((List.range M).countP fun i => decide (i = i0)) := by
        refine hcf (List.range M) splitBody _ _ 6 fun i hi => ?_
        simp only [List.mem_range] at hi
        let fi : Fin M := ⟨i, hi⟩
        have hget : toSplitI[i]?.getD ⟨0, []⟩ = (toSplitI[fi.val]'fi.isLt) := by rw [List.getElem?_eq_getElem hi]; rfl
        have hnot_orig : ∀ l : List (ℕ × Bool), (∀ qp ∈ l, qp.1 < G.N) → q'.val ∉ l.map Prod.fst := fun l hl h => by
          rcases List.mem_map.mp h with ⟨qp, hqp, hval⟩; have := hl qp hqp; omega
        have hlt_all := (hsplit_wf fi).2.2
        have hnot_take : ∀ k, q'.val ∉ ((toSplitI[fi.val]'fi.isLt).ops.take k).map Prod.fst := fun k =>
          hnot_orig _ fun qp hqp => hlt_all qp (List.mem_of_mem_take hqp)
        have hnot_drop : ∀ k, q'.val ∉ ((toSplitI[fi.val]'fi.isLt).ops.drop k).map Prod.fst := fun k =>
          hnot_orig _ fun qp hqp => hlt_all qp (List.mem_of_mem_drop hqp)
        have hnot_mid : q'.val ∉ (((toSplitI[fi.val]'fi.isLt).ops.drop 1).take 1).map Prod.fst :=
          hnot_orig _ fun qp hqp => hlt_all qp (List.mem_of_mem_drop (List.mem_of_mem_take hqp))
        have hnot_ab : q'.val ∉ (((toSplitI[fi.val]'fi.isLt).ops.take 1 ++ ((toSplitI[fi.val]'fi.isLt).ops.drop 1).take 1).map Prod.fst) :=
          hnot_orig _ fun qp hqp => by rcases List.mem_append.mp hqp with h | h; exact hlt_all qp (List.mem_of_mem_take h); exact hlt_all qp (List.mem_of_mem_drop (List.mem_of_mem_take h))
        dsimp only [splitBody]; rw [hget]
        by_cases heq : i = i0
        · simp only [heq, decide_true, ↓reduceIte]
          by_cases h3 : split3to2 = true
          · simp only [h3, ↓reduceIte, List.countP_cons, List.countP_nil, List.map_nil, List.map_cons,
              List.mem_cons, List.not_mem_nil, decide_false, Bool.false_eq_true,
              decide_eq_false (hnot_take 1), decide_eq_false hnot_mid, decide_eq_false (hnot_drop 2),
              decide_eq_false hnot_ab]; split_ifs <;> omega
          · simp only [h3, Bool.false_eq_true, ↓reduceIte, List.countP_cons, List.countP_nil, List.map_nil, List.map_cons,
              List.mem_cons, List.not_mem_nil, decide_false, Bool.false_eq_true,
              decide_eq_false (hnot_take (thresh - 1)), decide_eq_false (hnot_drop (thresh - 1))]; split_ifs <;> omega
        · have hne : q'.val ≠ G.N + i := by omega
          simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : split3to2 = true
          · simp only [h3, ↓reduceIte, List.countP_cons, List.countP_nil, List.map_nil, List.map_cons,
              List.mem_cons, List.not_mem_nil, hne, false_or, decide_false, Bool.false_eq_true,
              decide_eq_false (hnot_take 1), decide_eq_false hnot_mid, decide_eq_false (hnot_drop 2),
              decide_eq_false hnot_ab]; omega
          · simp only [h3, Bool.false_eq_true, ↓reduceIte, List.countP_cons, List.countP_nil, List.map_nil, List.map_cons,
              List.mem_cons, List.not_mem_nil, hne, false_or, decide_false, Bool.false_eq_true,
              decide_eq_false (hnot_take (thresh - 1)), decide_eq_false (hnot_drop (thresh - 1))]; omega
      have hcnt1 : ((List.range M).countP fun i => decide (i = i0)) = 1 := by
        have hgen : ∀ n, i0 < n → ((List.range n).countP fun i => decide (i = i0)) = 1 := by
          intro n; induction n with
          | zero => intro h; omega
          | succ k ih =>
            intro h; rw [List.range_succ, List.countP_append, List.countP_singleton]
            by_cases hk : k = i0
            · have h0 : ((List.range k).countP fun i => decide (i = i0)) = 0 :=
                List.countP_eq_zero.mpr fun j hj => by simp only [List.mem_range, decide_eq_true_eq] at hj ⊢; omega
              rw [h0, hk]; simp
            · simp [hk, ih (by omega)]
        exact hgen M hi0_lt
      rw [hcnt1, mul_one] at hsp_le
      exact le_trans hsp_le (le_max_right _ _)
  -- Norm bound `≤ 10^17 * (pauliHamNorm H + T + 1)^9`:
  have hnorm' : pauliHamNorm (G'.toPauliXZHam hwf') ≤
      (10 ^ 17 : ℝ) * (pauliHamNorm H + (G.terms.length : ℝ) + 1) ^ 9 := by
    rw [pauliHamNorm_toPauliXZHam G' hwf', pauliHamNorm_toPauliXZHam G hwf]
    have hBR : ((B : ℕ) : ℝ) = ((sumAbs : ℕ) : ℝ) + (G.terms.length : ℝ) + 1 := by
      dsimp only [B]; push_cast; ring
    have hsum_nat : (G'.terms.map fun t => t.coeff.natAbs).sum ≤ 10 ^ 17 * B ^ 9 := by
      rw [hG'_terms_eq, List.map_append, List.sum_append, List.map_map]
      have hkp_sum : (keepI.map fun x => ((K_sc : ℤ) * x.coeff).natAbs).sum ≤ K_sc * sumAbs := by
        have h1 : ∀ l : List PauliXZTermInt, (l.map fun x => ((K_sc : ℤ) * x.coeff).natAbs).sum =
            K_sc * (l.map fun x => x.coeff.natAbs).sum := by
          intro l; induction l with
          | nil => simp
          | cons hd tl ih =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_add]
        have hsub : (keepI.map fun x => x.coeff.natAbs).sum ≤ sumAbs :=
          sublist_sum_natAbs_le (List.filter_sublist (l := G.terms) (p := fun t => decide (t.ops.length ≤ threshEff)))
        rw [h1 keepI]; exact Nat.mul_le_mul_left K_sc hsub
      have hKsc_le : K_sc ≤ 96 * B ^ 2 := by
        dsimp only [K_sc, P]; split_ifs <;> nlinarith only [hB_ge1]
      have hsum_le_B : sumAbs ≤ B := by dsimp only [B]; omega
      have hM_le_B : M ≤ B := by dsimp only [B]; omega
      have hB_pow : ∀ a b, a ≤ b → B ^ a ≤ B ^ b := fun a b hab => Nat.pow_le_pow_right hB_ge1 hab
      have hkp_bd : (keepI.map fun x => ((K_sc : ℤ) * x.coeff).natAbs).sum ≤ 96 * B ^ 3 := by
        calc _ ≤ K_sc * sumAbs := hkp_sum
          _ ≤ (96 * B ^ 2) * B := Nat.mul_le_mul hKsc_le hsum_le_B
          _ = 96 * B ^ 3 := by ring
      have hsp_sum : ∀ n, n ≤ M → (((List.range n).flatMap splitBody).map fun t => t.coeff.natAbs).sum ≤ n * (10000000000000000 * B ^ 8) := by
        intro n; induction n with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append, List.sum_append]
          have hih := ih (by omega)
          have hcAbs_le : (toSplitI[k]?.getD ⟨0, []⟩).coeff.natAbs ≤ sumAbs := by
            have hmem : toSplitI[k]?.getD ⟨0, []⟩ ∈ G.terms := by
              rw [List.getElem?_eq_getElem (by omega : k < M)]; exact hsplit_mem ⟨k, by omega⟩
            exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, hmem, rfl⟩)
          have hP_eq : P = 4 * B := rfl
          have hs_eq : s = 2000000 * B ^ 3 := rfl
          have hB1 : 1 ≤ B := hB_ge1
          have hterm_le : ((splitBody k).map fun t => t.coeff.natAbs).sum ≤ 10000000000000000 * B ^ 8 := by
            dsimp only [splitBody]
            set cAbs := (toSplitI[k]?.getD ⟨0, []⟩).coeff.natAbs
            have hcB : cAbs ≤ B := le_trans hcAbs_le hsum_le_B
            have hsgn1 : (if 0 ≤ (toSplitI[k]?.getD ⟨0, []⟩).coeff then (1 : ℤ) else -1).natAbs = 1 := by split_ifs <;> decide
            by_cases h3 : split3to2 = true
            · simp only [h3, ↓reduceIte]
              rw [splitBody3_natAbs_sum _ _ _ _ _ hsgn1]
              exact med_norm_split3 B P s cAbs (Nat.sqrt (6 * cAbs * P * P)) hB1 hcB hP_eq hs_eq (Nat.sqrt_le _)
            · simp only [h3, Bool.false_eq_true, ↓reduceIte]
              rw [splitBody2_natAbs_sum _ _ _ _ hsgn1]
              exact med_norm_split2 B P s cAbs (Nat.sqrt (cAbs * P * P)) hB1 hcB hP_eq hs_eq (Nat.sqrt_le _)
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add hih hterm_le
      have hsp_M := hsp_sum M (le_refl M)
      have hMB : M * (10000000000000000 * B ^ 8) ≤ 10000000000000000 * B ^ 9 := by
        calc M * (10000000000000000 * B ^ 8) ≤ B * (10000000000000000 * B ^ 8) := Nat.mul_le_mul_right _ hM_le_B
          _ = 10000000000000000 * B ^ 9 := by ring
      have hB39 : B ^ 3 ≤ B ^ 9 := hB_pow 3 9 (by decide)
      have hB9_nn : 0 ≤ B ^ 9 := Nat.zero_le _
      have h1017 : 10 ^ 17 * B ^ 9 = 100000000000000000 * B ^ 9 := by norm_num
      change (keepI.map fun x => ((K_sc : ℤ) * x.coeff).natAbs).sum + _ ≤ 10 ^ 17 * B ^ 9
      rw [h1017]
      linarith only [hkp_bd, hsp_M, hMB, hB39, hB9_nn]
    have hR : (((G'.terms.map fun t => t.coeff.natAbs).sum : ℕ) : ℝ) ≤ (10 ^ 17 : ℝ) * (B : ℝ) ^ 9 := by
      have h1 : (((G'.terms.map fun t => t.coeff.natAbs).sum : ℕ) : ℝ) ≤ ((10 ^ 17 * B ^ 9 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hsum_nat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h1
    simpa only [hBR] using hR
  exact ⟨hwf', by change G.N + M ≤ G.N + G.terms.length; omega, hterms_len', hloc', hrad', hdeg', hnorm'⟩

set_option maxHeartbeats 1200000 in
theorem splitPauliRoundStruct_spectral (thresh D : ℕ) (split3to2 : Bool)
    (G : GridPauliInt) (hwf : G.WellFormed)
    (hth : if split3to2 then True else 2 ≤ thresh ∧ thresh ≤ 6)
    (hbound : ∀ t ∈ G.toPauliXZHam hwf, if split3to2 then t.ops.length ≤ 3 else t.ops.length ≤ 2 * thresh - 2)
    (hwf' : (splitPauliRoundStruct thresh D split3to2 G).WellFormed) :
    let G' := splitPauliRoundStruct thresh D split3to2 G
    let K_sc : ℤ := if split3to2 then 6 * (4 * (((G.terms.map fun t => t.coeff.natAbs).sum + G.terms.length + 1 : ℕ) : ℤ)) ^ 2
                    else (4 * (((G.terms.map fun t => t.coeff.natAbs).sum + G.terms.length + 1 : ℕ) : ℤ)) ^ 2
    G'.beta - G'.alpha = K_sc * (G.beta - G.alpha - 2) ∧
    1 ≤ K_sc ∧
    G'.alpha.natAbs ≤ K_sc.natAbs * (G.alpha.natAbs + 1) ∧
    G'.beta.natAbs ≤ K_sc.natAbs * (G.beta.natAbs + 1) ∧
    (QMC.Reduction.groundEnergy (pauliXZHamMat (G.toPauliXZHam hwf)) ≤ (G.alpha : ℝ) →
      QMC.Reduction.groundEnergy (pauliXZHamMat (G'.toPauliXZHam hwf')) ≤ (G'.alpha : ℝ)) ∧
    ((G.beta : ℝ) ≤ QMC.Reduction.groundEnergy (pauliXZHamMat (G.toPauliXZHam hwf)) →
      (G'.beta : ℝ) ≤ QMC.Reduction.groundEnergy (pauliXZHamMat (G'.toPauliXZHam hwf'))) := by
  intro G'
  let H := G.toPauliXZHam hwf
  let threshEff := if split3to2 then 2 else thresh
  let keepI := G.terms.filter fun t => decide (t.ops.length ≤ threshEff)
  let toSplitI := G.terms.filter fun t => decide (threshEff < t.ops.length)
  let M := toSplitI.length
  let sumAbs := (G.terms.map fun t => t.coeff.natAbs).sum
  let B := sumAbs + G.terms.length + 1
  let P := 4 * B
  let s := 2000000 * B ^ 3
  let K_sc : ℕ := if split3to2 then 6 * P * P else P * P
  have hB_ge1 : 1 ≤ B := by dsimp only [B]; omega
  have hP_ge4 : 4 ≤ P := by dsimp only [P]; omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hKsc_pos : 0 < K_sc := by dsimp only [K_sc]; split_ifs <;> positivity
  have hKsc_posR : (0 : ℝ) < (K_sc : ℝ) := by exact_mod_cast hKsc_pos
  have hM_le : M ≤ G.terms.length := List.length_filter_le _ _
  let convOps : ∀ (ops : List (ℕ × Bool)), (∀ qp ∈ ops, qp.1 < G.N) → List (Fin G.N × PauliXZ) :=
    fun ops hlt => ops.attach.map fun ⟨qp, hqp⟩ => (⟨qp.1, hlt qp hqp⟩, if qp.2 then PauliXZ.X else PauliXZ.Z)
  have hconvOps_len : ∀ ops hlt, (convOps ops hlt).length = ops.length := fun ops hlt => by simp [convOps]
  have hconvOps_fst : ∀ ops hlt, ((convOps ops hlt).map Prod.fst).map Fin.val = ops.map Prod.fst := fun ops hlt => by
    dsimp only [convOps]; rw [List.map_map, List.map_map]
    change (ops.attach.map fun x => x.1.1) = ops.map Prod.fst
    rw [List.map_attach_eq_pmap]; simp [List.pmap_eq_map]
  have hconvOps_nd : ∀ ops hlt, (ops.map Prod.fst).Nodup → ((convOps ops hlt).map Prod.fst).Nodup := fun ops hlt hnd =>
    List.Nodup.of_map Fin.val (by rwa [hconvOps_fst])
  have hH_len : H.length = G.terms.length := by simp [H, GridPauliInt.toPauliXZHam]
  have hH_get : ∀ (k : ℕ) (hk : k < G.terms.length),
      (H[k]'(by rw [hH_len]; exact hk)).ops.length = (G.terms[k]'hk).ops.length ∧
      ((H[k]'(by rw [hH_len]; exact hk)).ops.map Prod.fst).map Fin.val = (G.terms[k]'hk).ops.map Prod.fst := by
    intro k hk
    constructor
    · simp only [H, GridPauliInt.toPauliXZHam, List.getElem_map, List.getElem_attach, List.length_map, List.length_attach]
    · have h1 : (H[k]'(by rw [hH_len]; exact hk)).ops =
          convOps (G.terms[k]'hk).ops (hwf.2.2 _ (List.getElem_mem hk)).2.2 := by
        dsimp only [H, GridPauliInt.toPauliXZHam]; rw [List.getElem_map, List.getElem_attach]
      rw [h1]; exact hconvOps_fst _ _
  have hboundI : ∀ t ∈ G.terms, if split3to2 then t.ops.length ≤ 3 else t.ops.length ≤ 2 * thresh - 2 := by
    intro t ht; rcases List.mem_iff_getElem.mp ht with ⟨k, hk, rfl⟩
    have hb := hbound (H[k]'(by rw [hH_len]; exact hk)) (List.getElem_mem _); rwa [(hH_get k hk).1] at hb
  have hsplit_len_pos : ∀ i : Fin M, 0 < (toSplitI[i.val]'i.isLt).ops.length := fun i => by
    have hgt : threshEff < (toSplitI[i.val]'i.isLt).ops.length := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2
    omega
  have hsplit_mem : ∀ i : Fin M, (toSplitI[i.val]'i.isLt) ∈ G.terms := fun i =>
    (List.mem_filter.mp (List.getElem_mem i.isLt)).1
  have hsplit_wf : ∀ i : Fin M, (toSplitI[i.val]'i.isLt).ops.length ≤ 6 ∧
      ((toSplitI[i.val]'i.isLt).ops.map Prod.fst).Nodup ∧ ∀ qp ∈ (toSplitI[i.val]'i.isLt).ops, qp.1 < G.N :=
    fun i => hwf.2.2 _ (hsplit_mem i)
  let splitBody : ℕ → List PauliXZTermInt := fun i =>
    let t := toSplitI[i]?.getD ⟨0, []⟩
    let cAbs := t.coeff.natAbs
    let sgn : ℤ := if 0 ≤ t.coeff then 1 else -1
    let qMed := G.N + i
    if split3to2 then
      let a := Nat.sqrt (6 * cAbs * P * P)
      let opA := t.ops.take 1
      let opB := (t.ops.drop 1).take 1
      let opC := t.ops.drop 2
      let h0C : ℤ := (24 * P * P * s * s : ℕ)
      let h0Ch : ℤ := (12 * P * P * s * s : ℕ)
      let vmC : ℤ := (6 * s * P * a : ℕ)
      let aSq : ℤ := (a * a : ℕ)
      [ ⟨h0C, []⟩, ⟨-h0C, [(qMed, false)]⟩, ⟨h0Ch, opC⟩, ⟨-h0Ch, (qMed, false) :: opC⟩,
        ⟨vmC, (qMed, true) :: opA⟩, ⟨sgn * vmC, (qMed, true) :: opB⟩,
        ⟨2 * aSq, []⟩, ⟨-aSq, opC⟩, ⟨sgn * (2 * aSq), opA ++ opB⟩ ]
    else
      let a := Nat.sqrt (cAbs * P * P)
      let opA := t.ops.take (thresh - 1)
      let opB := t.ops.drop (thresh - 1)
      let h0C : ℤ := (P * P * s * s : ℕ)
      let vmC : ℤ := (s * P * a : ℕ)
      let aSq : ℤ := (a * a : ℕ)
      [ ⟨h0C, []⟩, ⟨-h0C, [(qMed, false)]⟩,
        ⟨vmC, (qMed, true) :: opA⟩, ⟨-(sgn * vmC), (qMed, true) :: opB⟩,
        ⟨aSq, []⟩ ]
  have hG'_terms_eq : G'.terms = (keepI.map fun t => ⟨(K_sc : ℤ) * t.coeff, t.ops⟩) ++ (List.range M).flatMap splitBody := rfl
  have hKsc_eq : ((K_sc : ℕ) : ℤ) =
      if split3to2 then 6 * (4 * (((G.terms.map fun t => t.coeff.natAbs).sum + G.terms.length + 1 : ℕ) : ℤ)) ^ 2
      else (4 * (((G.terms.map fun t => t.coeff.natAbs).sum + G.terms.length + 1 : ℕ) : ℤ)) ^ 2 := by
    dsimp only [K_sc, P, B, sumAbs]; split_ifs <;> push_cast <;> ring
  rw [← hKsc_eq]
  have hab_diff : G'.beta - G'.alpha = (K_sc : ℤ) * (G.beta - G.alpha - 2) := by
    dsimp only [G', splitPauliRoundStruct]; ring
  have ha_abs : G'.alpha.natAbs ≤ ((K_sc : ℤ).natAbs) * (G.alpha.natAbs + 1) := by
    change (((K_sc : ℤ) * G.alpha + (K_sc : ℤ)).natAbs) ≤ _
    have h1 := Int.natAbs_add_le ((K_sc : ℤ) * G.alpha) (K_sc : ℤ)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    rw [Int.natAbs_natCast]
    nlinarith only [h1]
  have hb_abs : G'.beta.natAbs ≤ ((K_sc : ℤ).natAbs) * (G.beta.natAbs + 1) := by
    change (((K_sc : ℤ) * G.beta - (K_sc : ℤ)).natAbs) ≤ _
    have h1 := Int.natAbs_sub_le ((K_sc : ℤ) * G.beta) (K_sc : ℤ)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    rw [Int.natAbs_natCast]
    nlinarith only [h1]
  -- Construct exact mediator targets `gs : Fin M → MediatorTarget G.N` with exact-square coefficients `c_approx`!
  let keepH : PauliXZHam G.N := keepI.attach.map fun ⟨t, ht⟩ =>
    { coeff := (t.coeff : ℝ)
      ops := convOps t.ops (hwf.2.2 t (List.mem_filter.mp ht).1).2.2
      nodup := hconvOps_nd _ _ (hwf.2.2 t (List.mem_filter.mp ht).1).2.1 }
  let toSplitH : Fin M → PauliXZTerm G.N := fun i =>
    { coeff := ((toSplitI[i.val]'i.isLt).coeff : ℝ)
      ops := convOps (toSplitI[i.val]'i.isLt).ops (hsplit_wf i).2.2
      nodup := hconvOps_nd _ _ (hsplit_wf i).2.1 }
  let opsA : Fin M → List (Fin G.N × PauliXZ) := fun i =>
    if split3to2 then (toSplitH i).ops.take 1 else (toSplitH i).ops.take (thresh - 1)
  let opsB : Fin M → List (Fin G.N × PauliXZ) := fun i =>
    if split3to2 then ((toSplitH i).ops.drop 1).take 1 else (toSplitH i).ops.drop (thresh - 1)
  let opsC : Fin M → List (Fin G.N × PauliXZ) := fun i =>
    if split3to2 then (toSplitH i).ops.drop 2 else []
  have hsplit_eq : ∀ i : Fin M, (toSplitH i).ops = opsA i ++ opsB i ++ opsC i := fun i => by
    dsimp only [opsA, opsB, opsC]
    split_ifs with h3
    · have hlen3 : (toSplitH i).ops.length = 3 := by
        have hb := hboundI _ (hsplit_mem i); have hgt := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2
        simp only [h3, ↓reduceIte, threshEff] at hb hgt
        have hlen_eq : (toSplitH i).ops.length = (toSplitI[i.val]'i.isLt).ops.length := hconvOps_len _ _
        omega
      match hm : (toSplitH i).ops with
      | [a, b, c] => rfl
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [hm] at hlen3
    · simp only [List.append_nil, List.take_append_drop]
  have hnd_all : ∀ i : Fin M,
      ((opsA i).map Prod.fst).Nodup ∧ ((opsB i).map Prod.fst).Nodup ∧ ((opsC i).map Prod.fst).Nodup ∧
      (∀ q ∈ (opsA i).map Prod.fst, q ∉ (opsB i).map Prod.fst) ∧
      (∀ q ∈ (opsA i).map Prod.fst, q ∉ (opsC i).map Prod.fst) ∧
      (∀ q ∈ (opsB i).map Prod.fst, q ∉ (opsC i).map Prod.fst) := fun i => by
    have hnd := (toSplitH i).nodup
    rw [hsplit_eq i, List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hnd
    rcases hnd with ⟨⟨hndA, hndB, hAB⟩, hndC, hABC⟩
    exact ⟨hndA, hndB, hndC, fun q hA hB => hAB q hA q hB rfl,
      fun q hA hC => hABC q (List.mem_append_left _ hA) q hC rfl,
      fun q hB hC => hABC q (List.mem_append_right _ hB) q hC rfl⟩
  let aNat : Fin M → ℕ := fun i =>
    let cAbs := (toSplitI[i.val]'i.isLt).coeff.natAbs
    if split3to2 then Nat.sqrt (6 * cAbs * P * P) else Nat.sqrt (cAbs * P * P)
  let cApprox : Fin M → ℝ := fun i =>
    let sgn : ℝ := if 0 ≤ (toSplitI[i.val]'i.isLt).coeff then 1 else -1
    sgn * (((aNat i : ℝ) ^ 2) / (K_sc : ℝ))
  let gs : Fin M → MediatorTarget G.N := fun i =>
    { coeff := cApprox i
      hasC := split3to2
      A := pauliOpsMat (opsA i)
      B := pauliOpsMat (opsB i)
      C := pauliOpsMat (opsC i)
      hA_herm := pauliOpsMat_isHermitian _ (hnd_all i).1
      hB_herm := pauliOpsMat_isHermitian _ (hnd_all i).2.1
      hC_herm := pauliOpsMat_isHermitian _ (hnd_all i).2.2.1
      hA_sq := pauliOpsMat_sq _ (hnd_all i).1
      hB_sq := pauliOpsMat_sq _ (hnd_all i).2.1
      hC_sq := pauliOpsMat_sq _ (hnd_all i).2.2.1
      hAB := pauliOpsMat_comm_disjoint _ _ (hnd_all i).2.2.2.1
      hAC := pauliOpsMat_comm_disjoint _ _ (hnd_all i).2.2.2.2.1
      hBC := pauliOpsMat_comm_disjoint _ _ (hnd_all i).2.2.2.2.2 }
  -- Step 1: Exact sign & rational formulas for `medAlpha (gs i)`, `medBeta (gs i)`, `|(gs i).coeff|`!
  have hsgn_match : ∀ i : Fin M, (0 ≤ cApprox i ↔ 0 ≤ (toSplitI[i.val]'i.isLt).coeff) := fun i => by
    dsimp only [cApprox]
    by_cases hc : 0 ≤ (toSplitI[i.val]'i.isLt).coeff
    · simp only [hc, ↓reduceIte, one_mul, iff_true]; positivity
    · simp only [hc, ↓reduceIte, neg_mul, one_mul, iff_false, not_le]
      have hcAbs_pos : 1 ≤ (toSplitI[i.val]'i.isLt).coeff.natAbs := by omega
      have ha_pos : 0 < aNat i := by
        dsimp only [aNat]
        have h1 : 0 < (toSplitI[i.val]'i.isLt).coeff.natAbs * P * P := Nat.mul_pos (Nat.mul_pos hcAbs_pos (by omega)) (by omega)
        split_ifs
        · exact Nat.sqrt_pos.mpr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hcAbs_pos) (by omega)) (by omega))
        · exact Nat.sqrt_pos.mpr h1
      have haR : (0 : ℝ) < (aNat i : ℝ) := by exact_mod_cast ha_pos
      have hpos_c : (0 : ℝ) < (aNat i : ℝ) ^ 2 / (K_sc : ℝ) := by positivity
      linarith only [hpos_c]
  have habs_cApprox : ∀ i : Fin M, |(gs i).coeff| = (aNat i : ℝ) ^ 2 / (K_sc : ℝ) := fun i => by
    dsimp only [gs, cApprox]; rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hKsc_posR.le)]
    by_cases hc : 0 ≤ (toSplitI[i.val]'i.isLt).coeff <;> simp only [hc, ↓reduceIte, abs_neg, abs_one, one_mul]
  have hmedAlpha_eq : ∀ i : Fin M, medAlpha (gs i) =
      if split3to2 then (aNat i : ℝ) / (2 * (P : ℝ)) else (aNat i : ℝ) / (P : ℝ) := fun i => by
    unfold medAlpha; dsimp only [gs]
    rw [show |(cApprox i)| = (aNat i : ℝ) ^ 2 / (K_sc : ℝ) from habs_cApprox i]
    by_cases h3 : split3to2 = true
    · simp only [h3, ↓reduceIte, K_sc, Nat.cast_mul, Nat.cast_ofNat]
      have heq : 3 * ((aNat i : ℝ) ^ 2 / (6 * (P : ℝ) * (P : ℝ))) / 2 = ((aNat i : ℝ) / (2 * (P : ℝ))) ^ 2 := by
        field_simp [hP_pos.ne']; ring
      rw [heq, Real.sqrt_sq (by positivity)]
    · simp only [h3, Bool.false_eq_true, ↓reduceIte, K_sc, Nat.cast_mul]
      have heq : (aNat i : ℝ) ^ 2 / ((P : ℝ) * (P : ℝ)) = ((aNat i : ℝ) / (P : ℝ)) ^ 2 := by
        field_simp [hP_pos.ne']
      rw [heq, Real.sqrt_sq (by positivity)]
  have hmedBeta_eq : ∀ i : Fin M, medBeta (gs i) =
      let sgn : ℝ := if 0 ≤ (toSplitI[i.val]'i.isLt).coeff then 1 else -1
      if split3to2 then (-sgn) * ((aNat i : ℝ) / (2 * (P : ℝ))) else sgn * ((aNat i : ℝ) / (P : ℝ)) := fun i => by
    unfold medBeta; rw [hmedAlpha_eq i]
    have hiff : (0 ≤ (gs i).coeff) ↔ (0 ≤ (toSplitI[i.val]'i.isLt).coeff) := hsgn_match i
    dsimp only [gs] at hiff ⊢
    by_cases hc : 0 ≤ (toSplitI[i.val]'i.isLt).coeff
    · have hc' : 0 ≤ cApprox i := hiff.mpr hc
      by_cases h3 : split3to2 = true <;> simp [hc, hc', h3]
    · have hc' : ¬(0 ≤ cApprox i) := fun h => hc (hiff.mp h)
      by_cases h3 : split3to2 = true <;> simp [hc, hc', h3]
  -- Step 2: Exact matrix equality `pauliXZHamMat (G'.toPauliXZHam hwf') = (K_sc : ℂ) • H_sim`!
  let S_real : ℝ := if split3to2 then 2 * (s : ℝ) else (s : ℝ)
  let Δ_real : ℝ := S_real ^ 2
  have hS_posR : 0 < S_real := by dsimp only [S_real, s]; split_ifs <;> positivity
  have hsqrtΔ : Real.sqrt Δ_real = S_real := Real.sqrt_sq hS_posR.le
  let H_sim : Matrix (Fin (2 ^ (G.N + M))) (Fin (2 ^ (G.N + M))) ℂ :=
    (Δ_real : ℂ) • parallelMedH0 gs + ((Real.sqrt Δ_real : ℝ) : ℂ) • parallelMedVm gs +
    parallelMedVe (pauliXZHamMat keepH) gs
  have hmat_eq : pauliXZHamMat (G'.toPauliXZHam hwf') = (K_sc : ℂ) • H_sim := by
    have htoMat_conv : ∀ (G0 : GridPauliInt) (hwf0 : G0.WellFormed) (L : List PauliXZTermInt) (hL : ∀ t ∈ L, t ∈ G0.terms),
        (L.attach.map fun ⟨t, ht⟩ =>
          ({ coeff := (t.coeff : ℝ)
             ops := t.ops.attach.map fun ⟨qp, hqp⟩ => (⟨qp.1, (hwf0.2.2 t (hL t ht)).2.2 qp hqp⟩, if qp.2 then PauliXZ.X else PauliXZ.Z)
             nodup := by
               have hnd := (hwf0.2.2 t (hL t ht)).2.1
               have hmv : ((t.ops.attach.map fun x : { qp // qp ∈ t.ops } =>
                   ((⟨x.1.1, (hwf0.2.2 t (hL t ht)).2.2 x.1 x.2⟩ : Fin G0.N), if x.1.2 then PauliXZ.X else PauliXZ.Z)).map Prod.fst).map Fin.val =
                   t.ops.map Prod.fst := by
                 rw [List.map_map, List.map_map]; change (t.ops.attach.map fun x => x.1.1) = _; rw [List.map_attach_eq_pmap]; simp [List.pmap_eq_map]
               exact List.Nodup.of_map Fin.val (by rwa [hmv]) } : PauliXZTerm G0.N).toMatrix).sum =
        (L.map fun t => (t.coeff : ℂ) • (t.ops.map fun qp =>
          if hq : qp.1 < G0.N then embedOp (singleEmb G0.N ⟨qp.1, hq⟩) (pauliXZMat (if qp.2 then PauliXZ.X else PauliXZ.Z)) else 1).prod).sum := by
      intro G0 hwf0 L hL
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.attach_cons, List.map_cons, List.sum_cons, Function.comp_apply]
        congr 1
        · unfold PauliXZTerm.toMatrix
          congr 1
          have hops_prod : ∀ (os : List (ℕ × Bool)) (hos : ∀ qp ∈ os, qp.1 < G0.N),
              pauliOpsMat (os.attach.map fun ⟨qp, hqp⟩ => (⟨qp.1, hos qp hqp⟩, if qp.2 then PauliXZ.X else PauliXZ.Z)) =
              (os.map fun qp => if hq : qp.1 < G0.N then embedOp (singleEmb G0.N ⟨qp.1, hq⟩) (pauliXZMat (if qp.2 then PauliXZ.X else PauliXZ.Z)) else 1).prod := by
            intro os; induction os with
            | nil => intro _; simp [pauliOpsMat]
            | cons a rest ihr =>
              intro hos
              simp only [List.attach_cons, List.map_cons, pauliOpsMat, List.prod_cons, hos a (List.mem_cons_self ..), ↓reduceDIte]
              congr 1
              rw [List.map_map]
              exact ihr (fun qp hqp => hos qp (List.mem_cons_of_mem _ hqp))
          exact hops_prod hd.ops (hwf0.2.2 hd (hL hd (List.mem_cons_self ..))).2.2
        · rw [List.map_map]
          exact ih (fun t ht => hL t (List.mem_cons_of_mem _ ht))
    -- Express `pauliXZHamMat (G'.toPauliXZHam hwf')` via `hL`!
    let opsMat' : List (ℕ × Bool) → Matrix (Fin (2 ^ (G.N + M))) (Fin (2 ^ (G.N + M))) ℂ :=
      fun os => (os.map fun qp => if hq : qp.1 < G.N + M then
        embedOp (singleEmb (G.N + M) ⟨qp.1, hq⟩) (pauliXZMat (if qp.2 then PauliXZ.X else PauliXZ.Z)) else 1).prod
    have hG'_sum : pauliXZHamMat (G'.toPauliXZHam hwf') =
        (G'.terms.map fun t => (t.coeff : ℂ) • opsMat' t.ops).sum := by
      unfold pauliXZHamMat GridPauliInt.toPauliXZHam
      rw [List.map_map]
      exact htoMat_conv G' hwf' G'.terms (fun _ h => h)
    have hopsMat'_orig : ∀ (os : List (ℕ × Bool)) (hos : ∀ qp ∈ os, qp.1 < G.N),
        opsMat' os = embedOp (origEmb G.N M) (pauliOpsMat (convOps os hos)) := by
      intro os; induction os with
      | nil => intro _; simp [opsMat', convOps, pauliOpsMat, embedOp_one]
      | cons a rest ih =>
        intro hos
        have ha : a.1 < G.N := hos a (List.mem_cons_self ..)
        have ha' : a.1 < G.N + M := by omega
        simp only [opsMat', List.map_cons, List.prod_cons, ha', ↓reduceDIte, convOps, List.attach_cons, pauliOpsMat,
          embedOp_mul]
        congr 1
        · rw [embedOp_origEmb_singleEmb]; rfl
        · rw [List.map_map]; exact ih (fun qp hqp => hos qp (List.mem_cons_of_mem _ hqp))
    have hkeep_eq : ((keepI.map fun t : PauliXZTermInt => (⟨(K_sc : ℤ) * t.coeff, t.ops⟩ : PauliXZTermInt)).map fun t => (t.coeff : ℂ) • opsMat' t.ops).sum =
        (K_sc : ℂ) • embedOp (origEmb G.N M) (pauliXZHamMat keepH) := by
      have hgen : ∀ (l : List PauliXZTermInt) (hl : ∀ t ∈ l, t ∈ keepI),
          (l.map fun t => (((K_sc : ℤ) * t.coeff : ℤ) : ℂ) • opsMat' t.ops).sum =
          (K_sc : ℂ) • embedOp (origEmb G.N M)
            ((l.attach.map fun ⟨t, ht⟩ =>
              ({ coeff := (t.coeff : ℝ), ops := convOps t.ops (hwf.2.2 t (List.mem_filter.mp (hl t ht)).1).2.2,
                 nodup := hconvOps_nd _ _ (hwf.2.2 t (List.mem_filter.mp (hl t ht)).1).2.1 } : PauliXZTerm G.N).toMatrix).sum) := by
        intro l; induction l with
        | nil => intro _; simp [embedOp_zero]
        | cons hd tl ih =>
          intro hl
          have hhd := hwf.2.2 hd (List.mem_filter.mp (hl hd (List.mem_cons_self ..))).1
          simp only [List.map_cons, List.sum_cons, List.attach_cons, embedOp_add, smul_add]
          congr 1
          · rw [hopsMat'_orig hd.ops hhd.2.2]
            simp only [PauliXZTerm.toMatrix, embedOp_smul, smul_smul, Int.cast_mul, Int.cast_natCast,
              Complex.ofReal_intCast]
          · rw [List.map_map]; exact ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
      rw [List.map_map]
      unfold pauliXZHamMat keepH
      rw [List.map_map]
      exact hgen keepI (fun _ h => h)
    -- Split-term sum over `i : Fin M`!
    have hsplit_eq_sum : (((List.range M).flatMap splitBody).map fun t => (t.coeff : ℂ) • opsMat' t.ops).sum =
        (K_sc : ℂ) • ((Δ_real : ℂ) • parallelMedH0 gs + ((Real.sqrt Δ_real : ℝ) : ℂ) • parallelMedVm gs +
          embedOp (origEmb G.N M) (parallelMedCancel gs)) := by
      have hsum_range : ∀ (f : ℕ → List PauliXZTermInt),
          (((List.range M).flatMap f).map fun t => (t.coeff : ℂ) • opsMat' t.ops).sum =
          ∑ i : Fin M, ((f i.val).map fun t => (t.coeff : ℂ) • opsMat' t.ops).sum := by
        intro f
        have h1 : ∀ n, (((List.range n).flatMap f).map fun t => (t.coeff : ℂ) • opsMat' t.ops).sum =
            ((List.range n).map fun i => ((f i).map fun t => (t.coeff : ℂ) • opsMat' t.ops).sum).sum := by
          intro n; induction n with
          | zero => simp
          | succ k ih => simp [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih]
        rw [h1 M, ← List.sum_ofFn]
        congr 1; apply List.ext_getElem (by simp); intro i hi _; simp [List.getElem_ofFn]
      rw [hsum_range splitBody]
      unfold parallelMedH0 parallelMedVm parallelMedCancel
      have hemb_sum : ∀ (ss : Finset (Fin M)) (f : Fin M → Matrix (Fin (2 ^ G.N)) (Fin (2 ^ G.N)) ℂ),
          embedOp (origEmb G.N M) (∑ i ∈ ss, f i) = ∑ i ∈ ss, embedOp (origEmb G.N M) (f i) := by
        intro ss f; classical
        induction ss using Finset.induction_on with
        | empty => simp [embedOp_zero]
        | insert a ss ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, embedOp_add, ih]
      rw [hemb_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hget : toSplitI[i.val]?.getD ⟨0, []⟩ = (toSplitI[i.val]'i.isLt) := by rw [List.getElem?_eq_getElem i.isLt]; rfl
      have hP1 : embedOp (singleEmb (G.N + M) (medIdx G.N M i)) matP1 =
          ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin (2 ^ (G.N + M))) (Fin (2 ^ (G.N + M))) ℂ) -
            embedOp (singleEmb (G.N + M) (medIdx G.N M i)) matZ2) := by
        rw [matP1_eq_half_sub, embedOp_smul, embedOp_sub, embedOp_one]
      have hqMed_lt : G.N + i.val < G.N + M := by omega
      have hmed_eq : (⟨G.N + i.val, hqMed_lt⟩ : Fin (G.N + M)) = medIdx G.N M i := Fin.ext rfl
      have hops_conv_take : ∀ k, opsMat' ((toSplitI[i.val]'i.isLt).ops.take k) =
          embedOp (origEmb G.N M) (pauliOpsMat ((toSplitH i).ops.take k)) := fun k => by
        rw [hopsMat'_orig _ (fun qp hqp => (hsplit_wf i).2.2 qp (List.mem_of_mem_take hqp))]
        congr 2; dsimp only [toSplitH, convOps]
        apply List.ext_getElem (by simp)
        intro j hj1 hj2; simp
      have hops_conv_drop : ∀ k, opsMat' ((toSplitI[i.val]'i.isLt).ops.drop k) =
          embedOp (origEmb G.N M) (pauliOpsMat ((toSplitH i).ops.drop k)) := fun k => by
        rw [hopsMat'_orig _ (fun qp hqp => (hsplit_wf i).2.2 qp (List.mem_of_mem_drop hqp))]
        congr 2; dsimp only [toSplitH, convOps]
        apply List.ext_getElem (by simp)
        intro j hj1 hj2; simp
      have hops_conv_mid : opsMat' (((toSplitI[i.val]'i.isLt).ops.drop 1).take 1) =
          embedOp (origEmb G.N M) (pauliOpsMat (((toSplitH i).ops.drop 1).take 1)) := by
        rw [hopsMat'_orig _ (fun qp hqp => (hsplit_wf i).2.2 qp (List.mem_of_mem_drop (List.mem_of_mem_take hqp)))]
        congr 2; dsimp only [toSplitH, convOps]
        apply List.ext_getElem (by simp)
        intro j hj1 hj2; simp
      have hops_conv_ab : opsMat' ((toSplitI[i.val]'i.isLt).ops.take 1 ++ ((toSplitI[i.val]'i.isLt).ops.drop 1).take 1) =
          embedOp (origEmb G.N M) (pauliOpsMat ((toSplitH i).ops.take 1) * pauliOpsMat (((toSplitH i).ops.drop 1).take 1)) := by
        have h1 : opsMat' ((toSplitI[i.val]'i.isLt).ops.take 1 ++ ((toSplitI[i.val]'i.isLt).ops.drop 1).take 1) =
            opsMat' ((toSplitI[i.val]'i.isLt).ops.take 1) * opsMat' (((toSplitI[i.val]'i.isLt).ops.drop 1).take 1) := by
          simp [opsMat', List.map_append, List.prod_append]
        rw [h1, hops_conv_take 1, hops_conv_mid, embedOp_mul]
      have hcons_ops : ∀ (isX : Bool) (os : List (ℕ × Bool)),
          opsMat' ((G.N + i.val, isX) :: os) =
          embedOp (singleEmb (G.N + M) (medIdx G.N M i)) (pauliXZMat (if isX then PauliXZ.X else PauliXZ.Z)) * opsMat' os := fun isX os => by
        simp [opsMat', hqMed_lt, hmed_eq]
      have hma := hmedAlpha_eq i
      have hmb := hmedBeta_eq i
      have habs := habs_cApprox i
      dsimp only [splitBody]
      rw [hget, hsqrtΔ, hma, hmb, habs]
      by_cases h3 : split3to2 = true
      · simp only [h3, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hcons_ops, pauliXZMat, hops_conv_take, hops_conv_drop, hops_conv_mid, hops_conv_ab]
        simp only [gs, h3, ↓reduceIte, hP1, S_real, Δ_real, opsA, opsB, opsC]
        have hKsc_eqC : (K_sc : ℂ) = 6 * (P : ℂ) * (P : ℂ) := by simp [K_sc, h3]
        have hP_neC : (P : ℂ) ≠ 0 := by exact_mod_cast hP_pos.ne'
        have ha_eq : Nat.sqrt (6 * (toSplitI[i.val]'i.isLt).coeff.natAbs * P * P) = aNat i := by simp [aNat, h3]
        rw [ha_eq]
        simp only [opsMat', List.map_nil, List.prod_nil, pauliXZMat, Matrix.mul_one,
          embedOp_add, embedOp_smul, embedOp_one,
          Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
          smul_add, smul_sub, smul_smul]
        have hK_neC : (K_sc : ℂ) ≠ 0 := by exact_mod_cast hKsc_pos.ne'
        have hc_h0C : (((24 * P * P * s * s : ℕ) : ℤ) : ℂ) = (K_sc : ℂ) * ((((2 * (s : ℝ)) ^ 2 : ℝ) : ℂ) * (2 * (2 : ℂ)⁻¹)) := by
          rw [hKsc_eqC]; push_cast
          exact (fun (p s' : ℂ) => by ring : ∀ p s' : ℂ, 24 * p * p * s' * s' = 6 * p * p * ((2 * s') ^ 2 * (2 * 2⁻¹))) (P : ℂ) (s : ℂ)
        have hc_h0Ch : (((12 * P * P * s * s : ℕ) : ℤ) : ℂ) = (K_sc : ℂ) * ((((2 * (s : ℝ)) ^ 2 : ℝ) : ℂ) * (2 : ℂ)⁻¹) := by
          rw [hKsc_eqC]; push_cast
          exact (fun (p s' : ℂ) => by ring : ∀ p s' : ℂ, 12 * p * p * s' * s' = 6 * p * p * ((2 * s') ^ 2 * 2⁻¹)) (P : ℂ) (s : ℂ)
        have hc_vmA : (((6 * s * P * aNat i : ℕ) : ℤ) : ℂ) =
            (K_sc : ℂ) * (((2 * (s : ℝ) : ℝ) : ℂ) * (((aNat i : ℝ) / (2 * (P : ℝ)) : ℝ) : ℂ)) := by
          rw [hKsc_eqC]; push_cast; exact med_scalar_3to2_vmA (P : ℂ) (s : ℂ) (aNat i : ℂ) hP_neC
        have hc_vmB : (((if 0 ≤ (toSplitI[i.val]'i.isLt).coeff then (1 : ℤ) else -1) * ((6 * s * P * aNat i : ℕ) : ℤ) : ℤ) : ℂ) =
            -((K_sc : ℂ) * (((2 * (s : ℝ) : ℝ) : ℂ) *
              ((((-(if 0 ≤ (toSplitI[i.val]'i.isLt).coeff then (1 : ℝ) else -1)) * ((aNat i : ℝ) / (2 * (P : ℝ))) : ℝ)) : ℂ))) := by
          rw [hKsc_eqC]
          by_cases hcs : 0 ≤ (toSplitI[i.val]'i.isLt).coeff <;> (simp only [hcs, ↓reduceIte]; push_cast)
          · exact med_scalar_3to2_vmB_pos (P : ℂ) (s : ℂ) (aNat i : ℂ) hP_neC
          · exact med_scalar_3to2_vmB_neg (P : ℂ) (s : ℂ) (aNat i : ℂ) hP_neC
        have hc_c1 : ((2 * ((aNat i * aNat i : ℕ) : ℤ) : ℤ) : ℂ) =
            (K_sc : ℂ) * ((2 * ((aNat i : ℝ) ^ 2 / (K_sc : ℝ)) : ℝ) : ℂ) := by
          push_cast; exact med_scalar_3to2_c1 (K_sc : ℂ) (aNat i : ℂ) hK_neC
        have hc_cC : (-(((aNat i * aNat i : ℕ) : ℤ) : ℂ)) =
            (K_sc : ℂ) * ((-((aNat i : ℝ) ^ 2 / (K_sc : ℝ)) : ℝ) : ℂ) := by
          push_cast; exact med_scalar_3to2_cC (K_sc : ℂ) (aNat i : ℂ) hK_neC
        have hc_cAB : (((if 0 ≤ (toSplitI[i.val]'i.isLt).coeff then (1 : ℤ) else -1) * (2 * ((aNat i * aNat i : ℕ) : ℤ)) : ℤ) : ℂ) =
            (K_sc : ℂ) * ((-((4 : ℝ) / 3) * (((aNat i : ℝ) / (2 * (P : ℝ))) *
              ((-(if 0 ≤ (toSplitI[i.val]'i.isLt).coeff then (1 : ℝ) else -1)) * ((aNat i : ℝ) / (2 * (P : ℝ))))) : ℝ) : ℂ) := by
          rw [hKsc_eqC]
          by_cases hcs : 0 ≤ (toSplitI[i.val]'i.isLt).coeff <;> (simp only [hcs, ↓reduceIte]; push_cast)
          · exact med_scalar_3to2_cAB_pos (P : ℂ) (aNat i : ℂ) hP_neC
          · exact med_scalar_3to2_cAB_neg (P : ℂ) (aNat i : ℂ) hP_neC
        simp only [Int.cast_neg, neg_smul, hc_h0C, hc_h0Ch, hc_vmA, hc_vmB, hc_c1, hc_cC, hc_cAB,
          neg_neg, sub_eq_add_neg]
        exact (fun (a b c d e f g h k : Matrix (Fin (2 ^ (G.N + M))) (Fin (2 ^ (G.N + M))) ℂ) => by abel :
          ∀ a b c d e f g h k : Matrix (Fin (2 ^ (G.N + M))) (Fin (2 ^ (G.N + M))) ℂ,
            a + (-b + (c + (-d + (e + (-f + (g + (h + k))))))) =
            (a + -b + (c + -d)) + (e + -f) + (g + h + k)) _ _ _ _ _ _ _ _ _
      · simp only [h3, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hcons_ops, pauliXZMat, hops_conv_take, hops_conv_drop]
        simp only [gs, h3, Bool.false_eq_true, ↓reduceIte, add_zero, hP1, S_real, Δ_real, opsA, opsB]
        have hKsc_eqC : (K_sc : ℂ) = (P : ℂ) * (P : ℂ) := by simp [K_sc, h3]
        have hP_neC : (P : ℂ) ≠ 0 := by exact_mod_cast hP_pos.ne'
        have ha_eq : Nat.sqrt ((toSplitI[i.val]'i.isLt).coeff.natAbs * P * P) = aNat i := by simp [aNat, h3]
        rw [ha_eq]
        simp only [opsMat', List.map_nil, List.prod_nil, pauliXZMat, Matrix.mul_one,
          embedOp_smul, embedOp_one,
          Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          smul_add, smul_sub, smul_smul]
        have hc_h0 : (((P * P * s * s : ℕ) : ℤ) : ℂ) = (K_sc : ℂ) * ((((s : ℝ) ^ 2 : ℝ) : ℂ) * (2 * (2 : ℂ)⁻¹)) := by
          rw [hKsc_eqC]; push_cast
          exact (fun (p s' : ℂ) => by ring : ∀ p s' : ℂ, p * p * s' * s' = p * p * (s' ^ 2 * (2 * 2⁻¹))) (P : ℂ) (s : ℂ)
        have hc_vmA : (((s * P * aNat i : ℕ) : ℤ) : ℂ) =
            (K_sc : ℂ) * (((s : ℝ) : ℂ) * (((aNat i : ℝ) / (P : ℝ) : ℝ) : ℂ)) := by
          rw [hKsc_eqC]; push_cast; exact med_scalar_2_vmA (P : ℂ) (s : ℂ) (aNat i : ℂ) hP_neC
        have hc_vmB : (((if 0 ≤ (toSplitI[i.val]'i.isLt).coeff then (1 : ℤ) else -1) * ((s * P * aNat i : ℕ) : ℤ) : ℤ) : ℂ) =
            (K_sc : ℂ) * (((s : ℝ) : ℂ) *
              ((((if 0 ≤ (toSplitI[i.val]'i.isLt).coeff then (1 : ℝ) else -1) * ((aNat i : ℝ) / (P : ℝ)) : ℝ)) : ℂ)) := by
          rw [hKsc_eqC]
          by_cases hcs : 0 ≤ (toSplitI[i.val]'i.isLt).coeff <;> (simp only [hcs, ↓reduceIte]; push_cast)
          · exact med_scalar_2_vmB_pos (P : ℂ) (s : ℂ) (aNat i : ℂ) hP_neC
          · exact med_scalar_2_vmB_neg (P : ℂ) (s : ℂ) (aNat i : ℂ) hP_neC
        have hc_c1 : (((aNat i * aNat i : ℕ) : ℤ) : ℂ) =
            (K_sc : ℂ) * (((aNat i : ℝ) ^ 2 / (K_sc : ℝ) : ℝ) : ℂ) := by
          have hK_ne : (K_sc : ℂ) ≠ 0 := by exact_mod_cast hKsc_pos.ne'
          push_cast; exact (med_scalar_2_c1 (K_sc : ℂ) (aNat i : ℂ) hK_ne).symm
        simp only [Int.cast_neg, neg_smul, hc_h0, hc_vmA, hc_vmB, hc_c1, sub_eq_add_neg]
        exact (fun (a b c d e : Matrix (Fin (2 ^ (G.N + M))) (Fin (2 ^ (G.N + M))) ℂ) => by abel :
          ∀ a b c d e : Matrix (Fin (2 ^ (G.N + M))) (Fin (2 ^ (G.N + M))) ℂ,
            a + (-b + (c + (-d + e))) = (a + -b) + (c + -d) + e) _ _ _ _ _
    rw [hG'_sum, hG'_terms_eq, List.map_append, List.sum_append, hkeep_eq, hsplit_eq_sum]
    dsimp only [H_sim, parallelMedVe]
    rw [smul_add, smul_add, smul_add, smul_add, embedOp_add, smul_add]
    exact (fun (a b c d : Matrix (Fin (2 ^ (G.N + M))) (Fin (2 ^ (G.N + M))) ℂ) => by abel :
      ∀ a b c d : Matrix (Fin (2 ^ (G.N + M))) (Fin (2 ^ (G.N + M))) ℂ,
        a + (b + c + d) = b + c + (a + d)) _ _ _ _
  -- Step 3: BDL error `|E_0(H_sim) - E_0(H_approx)| ≤ 1/2`!
  let H_approx : Matrix (Fin (2 ^ G.N)) (Fin (2 ^ G.N)) ℂ := pauliXZHamMat keepH + ∑ i : Fin M, (gs i).targetOp
  have hbdl_half : |QMC.Reduction.groundEnergy H_sim - QMC.Reduction.groundEnergy H_approx| ≤ 1 / 2 := by
    have hK_keep_le : (keepH.map fun t => |t.coeff|).sum ≤ (sumAbs : ℝ) := by
      have h1 : ∀ l : List PauliXZTermInt, (hl : ∀ t ∈ l, t ∈ keepI) →
          ((l.attach.map fun ⟨t, ht⟩ =>
            ({ coeff := (t.coeff : ℝ)
               ops := convOps t.ops (hwf.2.2 t (List.mem_filter.mp (hl t ht)).1).2.2
               nodup := hconvOps_nd _ _ (hwf.2.2 t (List.mem_filter.mp (hl t ht)).1).2.1 } : PauliXZTerm G.N)).map fun t => |t.coeff|).sum =
          (((l.map fun t => t.coeff.natAbs).sum : ℕ) : ℝ) := by
        intro l; induction l with
        | nil => intro _; simp
        | cons hd tl ih =>
          intro hl; simp only [List.attach_cons, List.map_cons, List.sum_cons]
          have habs_hd : |(hd.coeff : ℝ)| = ((hd.coeff.natAbs : ℕ) : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          have htl := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
          simp only [List.map_map] at htl ⊢
          have htl_eq : tl.attach.map ((fun t : PauliXZTerm G.N => |t.coeff|) ∘
              (fun x : { t // t ∈ hd :: tl } =>
                ({ coeff := (x.1.coeff : ℝ)
                   ops := convOps x.1.ops (hwf.2.2 x.1 (List.mem_filter.mp (hl x.1 x.2)).1).2.2
                   nodup := hconvOps_nd _ _ (hwf.2.2 x.1 (List.mem_filter.mp (hl x.1 x.2)).1).2.1 } : PauliXZTerm G.N)) ∘
              fun x : { t // t ∈ tl } => ⟨x.1, List.mem_cons_of_mem hd x.2⟩) =
              tl.attach.map ((fun t : PauliXZTerm G.N => |t.coeff|) ∘ fun x : { t // t ∈ tl } =>
                ({ coeff := (x.1.coeff : ℝ)
                   ops := convOps x.1.ops (hwf.2.2 x.1 (List.mem_filter.mp (hl x.1 (List.mem_cons_of_mem hd x.2))).1).2.2
                   nodup := hconvOps_nd _ _ (hwf.2.2 x.1 (List.mem_filter.mp (hl x.1 (List.mem_cons_of_mem hd x.2))).1).2.1 } : PauliXZTerm G.N)) :=
            List.map_congr_left fun _ _ => rfl
          rw [habs_hd, htl_eq, htl]; push_cast; ring
      rw [h1 keepI (fun _ h => h)]
      have hsub : (keepI.map fun t => t.coeff.natAbs).sum ≤ sumAbs :=
        sublist_sum_natAbs_le (List.filter_sublist (l := G.terms) (p := fun t => decide (t.ops.length ≤ threshEff)))
      exact Nat.cast_le.mpr hsub
    have htoSplit_sum : ∑ i : Fin M, ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) ≤ (sumAbs : ℝ) := by
      have hsum : ∑ i : Fin M, ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) = (((toSplitI.map fun t => t.coeff.natAbs).sum : ℕ) : ℝ) := by
        rw [← List.sum_ofFn]; norm_cast; congr 1
        apply List.ext_getElem (by simp [M]); intro i hi _; simp [List.getElem_ofFn]
      rw [hsum]
      have hsub : (toSplitI.map fun t => t.coeff.natAbs).sum ≤ sumAbs :=
        sublist_sum_natAbs_le (List.filter_sublist (l := G.terms) (p := fun t => decide (threshEff < t.ops.length)))
      exact Nat.cast_le.mpr hsub
    have hΛ_le : (keepH.map fun t => |t.coeff|).sum +
        ∑ i : Fin M, (5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)|) + 1 ≤ 10 * (B : ℝ) := by
      have hterm_le : ∀ i : Fin M,
          5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)| ≤ 9 * ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) + 2 := fun i => by
        have hc_le : |(gs i).coeff| ≤ ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) := by
          rw [habs_cApprox i, div_le_iff₀ hKsc_posR]
          have hsq : aNat i * aNat i ≤ K_sc * (toSplitI[i.val]'i.isLt).coeff.natAbs := by
            dsimp only [aNat, K_sc]; split_ifs
            · calc Nat.sqrt (6 * (toSplitI[i.val]'i.isLt).coeff.natAbs * P * P) * Nat.sqrt (6 * (toSplitI[i.val]'i.isLt).coeff.natAbs * P * P)
                  ≤ 6 * (toSplitI[i.val]'i.isLt).coeff.natAbs * P * P := Nat.sqrt_le _
                _ = 6 * P * P * (toSplitI[i.val]'i.isLt).coeff.natAbs := by ring
            · calc Nat.sqrt ((toSplitI[i.val]'i.isLt).coeff.natAbs * P * P) * Nat.sqrt ((toSplitI[i.val]'i.isLt).coeff.natAbs * P * P)
                  ≤ (toSplitI[i.val]'i.isLt).coeff.natAbs * P * P := Nat.sqrt_le _
                _ = P * P * (toSplitI[i.val]'i.isLt).coeff.natAbs := by ring
          have hsqR : (aNat i : ℝ) ^ 2 ≤ ((K_sc : ℝ)) * ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) := by
            have h1 : ((aNat i * aNat i : ℕ) : ℝ) ≤ ((K_sc * (toSplitI[i.val]'i.isLt).coeff.natAbs : ℕ) : ℝ) := by exact_mod_cast hsq
            push_cast at h1; linarith only [h1]
          linarith only [hsqR]
        have hα_le : |medAlpha (gs i)| ≤ 2 * |(gs i).coeff| + 1 := by
          unfold medAlpha
          have hnn : 0 ≤ |(gs i).coeff| := abs_nonneg _
          split_ifs
          · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
            have hsq : (Real.sqrt (3 * |(gs i).coeff| / 2)) ^ 2 ≤ (2 * |(gs i).coeff| + 1) ^ 2 := by
              rw [Real.sq_sqrt (by positivity)]; nlinarith only [hnn]
            nlinarith only [hsq, Real.sqrt_nonneg (3 * |(gs i).coeff| / 2), hnn]
          · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
            have hsq : (Real.sqrt |(gs i).coeff|) ^ 2 ≤ (2 * |(gs i).coeff| + 1) ^ 2 := by
              rw [Real.sq_sqrt hnn]; nlinarith only [hnn]
            nlinarith only [hsq, Real.sqrt_nonneg |(gs i).coeff|, hnn]
        have hβ_eq : |medBeta (gs i)| = |medAlpha (gs i)| := by
          unfold medBeta; split_ifs <;> simp [abs_mul]
        linarith only [hc_le, hα_le, hβ_eq]
      have hsum_bd : ∑ i : Fin M, (5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)|) ≤
          9 * (sumAbs : ℝ) + 2 * (M : ℝ) := by
        calc _ ≤ ∑ i : Fin M, (9 * ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) + 2) := Finset.sum_le_sum fun i _ => hterm_le i
          _ = 9 * (∑ i : Fin M, ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ)) + 2 * (M : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
          _ ≤ 9 * (sumAbs : ℝ) + 2 * (M : ℝ) := by linarith only [htoSplit_sum]
      have hM_le_T : (M : ℝ) ≤ (G.terms.length : ℝ) := by exact_mod_cast hM_le
      have hBR : (B : ℝ) = (sumAbs : ℝ) + (G.terms.length : ℝ) + 1 := by dsimp only [B]; push_cast; ring
      linarith only [hK_keep_le, hsum_bd, hM_le_T, hBR]
    have hS_ge : 16 * ((keepH.map fun t => |t.coeff|).sum +
        ∑ i : Fin M, (5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)|) + 1) +
      (75 * ((keepH.map fun t => |t.coeff|).sum +
        ∑ i : Fin M, (5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)|) + 1) ^ 2 +
       624 * ((keepH.map fun t => |t.coeff|).sum +
        ∑ i : Fin M, (5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)|) + 1) ^ 3) / (1 / 2) +
      4 * ((keepH.map fun t => |t.coeff|).sum +
        ∑ i : Fin M, (5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)|) + 1) + 2 ≤ S_real := by
      set Λ0 := (keepH.map fun t => |t.coeff|).sum +
        ∑ i : Fin M, (5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)|) + 1
      have hΛ0_nn : 0 ≤ Λ0 := by
        have h1 : 0 ≤ (keepH.map fun t => |t.coeff|).sum := pauliHamNorm_nonneg keepH
        have h2 : 0 ≤ ∑ i : Fin M, (5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)|) :=
          Finset.sum_nonneg fun i _ => by positivity
        dsimp only [Λ0]; linarith only [h1, h2]
      have hB1R : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge1
      have hs_le_S : (s : ℝ) ≤ S_real := by
        dsimp only [S_real]; split_ifs
        · have h0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s; linarith only [h0]
        · exact le_refl _
      have hΛ2 : Λ0 ^ 2 ≤ (10 * (B : ℝ)) ^ 2 := by nlinarith only [hΛ_le, hΛ0_nn]
      have hΛ3 : Λ0 ^ 3 ≤ (10 * (B : ℝ)) ^ 3 := by nlinarith only [hΛ_le, hΛ0_nn, hΛ2, hB1R]
      have hs_val : (s : ℝ) = 2000000 * (B : ℝ) ^ 3 := by dsimp only [s]; push_cast; ring
      have hB_le2 : (B : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith only [hB1R]
      have hB2_le3 : (B : ℝ) ^ 2 ≤ (B : ℝ) ^ 3 := by nlinarith only [hB1R, hB_le2]
      have hB_le3 : (B : ℝ) ≤ (B : ℝ) ^ 3 := le_trans hB_le2 hB2_le3
      linarith only [hΛ_le, hΛ2, hΛ3, hs_val, hs_le_S, hB_le3, hB2_le3, hB1R]
    exact parallel_mediator_groundEnergy_of_le (pauliXZHamMat_isHermitian keepH) (pauliXZHamMat_opNormBound keepH) gs (by norm_num) hS_ge
  -- Step 4: Weyl error `|E_0(H_approx) - E_0(pauliXZHamMat H)| ≤ 1/2`!
  have hweyl_half : |QMC.Reduction.groundEnergy H_approx - QMC.Reduction.groundEnergy (pauliXZHamMat H)| ≤ 1 / 2 := by
    have hH_decomp : pauliXZHamMat H = pauliXZHamMat keepH + ∑ i : Fin M, (toSplitH i).toMatrix := by
      let termMatG : PauliXZTermInt → Matrix (Fin (2 ^ G.N)) (Fin (2 ^ G.N)) ℂ := fun t =>
        (t.coeff : ℂ) • (t.ops.map fun qp =>
          if hq : qp.1 < G.N then embedOp (singleEmb G.N ⟨qp.1, hq⟩) (pauliXZMat (if qp.2 then PauliXZ.X else PauliXZ.Z)) else 1).prod
      have hconv_list : ∀ (l : List PauliXZTermInt) (hl : ∀ t ∈ l, t ∈ G.terms),
          pauliXZHamMat (l.attach.map fun ⟨t, ht⟩ =>
            { coeff := (t.coeff : ℝ), ops := convOps t.ops (hwf.2.2 t (hl t ht)).2.2,
              nodup := hconvOps_nd _ _ (hwf.2.2 t (hl t ht)).2.1 }) =
          (l.map termMatG).sum := by
        intro l hl
        unfold pauliXZHamMat; rw [List.map_map]
        have heq : l.attach.map (PauliXZTerm.toMatrix ∘ fun x : { t // t ∈ l } =>
              ({ coeff := (x.1.coeff : ℝ), ops := convOps x.1.ops (hwf.2.2 x.1 (hl x.1 x.2)).2.2,
                 nodup := hconvOps_nd _ _ (hwf.2.2 x.1 (hl x.1 x.2)).2.1 } : PauliXZTerm G.N)) =
            l.attach.map (fun x : { t // t ∈ l } => termMatG x.1) := by
          refine List.map_congr_left fun x _ => ?_
          simp only [Function.comp_apply, PauliXZTerm.toMatrix, termMatG, Complex.ofReal_intCast]
          congr 1
          have hops : ∀ (os : List (ℕ × Bool)) (hos : ∀ qp ∈ os, qp.1 < G.N),
              pauliOpsMat (convOps os hos) =
              (os.map fun qp => if hq : qp.1 < G.N then embedOp (singleEmb G.N ⟨qp.1, hq⟩) (pauliXZMat (if qp.2 then PauliXZ.X else PauliXZ.Z)) else 1).prod := by
            intro os; induction os with
            | nil => intro _; simp [convOps, pauliOpsMat]
            | cons a rest ih =>
              intro hos
              have ha := hos a (List.mem_cons_self ..)
              simp only [convOps, List.attach_cons, List.map_cons, pauliOpsMat, List.prod_cons, ha, ↓reduceDIte]
              congr 1
              rw [List.map_map]
              have hrest : rest.attach.map ((fun x : { qp // qp ∈ a :: rest } =>
                    ((⟨x.1.1, hos x.1 x.2⟩ : Fin G.N), if x.1.2 then PauliXZ.X else PauliXZ.Z)) ∘
                    fun x : { qp // qp ∈ rest } => ⟨x.1, List.mem_cons_of_mem a x.2⟩) =
                  convOps rest (fun qp hqp => hos qp (List.mem_cons_of_mem a hqp)) :=
                List.map_congr_left fun _ _ => rfl
              rw [hrest]; exact ih (fun qp hqp => hos qp (List.mem_cons_of_mem a hqp))
          exact hops x.1.ops (hwf.2.2 x.1 (hl x.1 x.2)).2.2
        rw [heq]; simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
      have hpart : ∀ l : List PauliXZTermInt,
          (l.map termMatG).sum =
          ((l.filter fun t => decide (t.ops.length ≤ threshEff)).map termMatG).sum +
          ((l.filter fun t => decide (threshEff < t.ops.length)).map termMatG).sum := by
        intro l; induction l with
        | nil => simp
        | cons hd tl ih =>
          by_cases hle : hd.ops.length ≤ threshEff
          · have hnot : ¬(threshEff < hd.ops.length) := by omega
            simp only [List.filter_cons, decide_eq_true hle, decide_eq_false hnot, ↓reduceIte, Bool.false_eq_true,
              List.map_cons, List.sum_cons, ih, add_assoc]
          · have hgt : threshEff < hd.ops.length := by omega
            simp only [List.filter_cons, decide_eq_false hle, decide_eq_true hgt, ↓reduceIte, Bool.false_eq_true,
              List.map_cons, List.sum_cons, ih]; abel
      have hH_eq : pauliXZHamMat H = (G.terms.map termMatG).sum := hconv_list G.terms (fun _ h => h)
      have hK_eq : pauliXZHamMat keepH = (keepI.map termMatG).sum := hconv_list keepI (fun _ h => (List.mem_filter.mp h).1)
      have hS_eq : (toSplitI.map termMatG).sum = ∑ i : Fin M, (toSplitH i).toMatrix := by
        rw [← hconv_list toSplitI (fun _ h => (List.mem_filter.mp h).1)]
        unfold pauliXZHamMat; rw [← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp [M]); intro i hi _
        simp [toSplitH, List.getElem_ofFn]
      rw [hH_eq, hK_eq, ← hS_eq]
      exact hpart G.terms
    have hdiff : H_approx - pauliXZHamMat H =
        ∑ i : Fin M, ((cApprox i - ((toSplitI[i.val]'i.isLt).coeff : ℝ) : ℝ) : ℂ) • pauliOpsMat (toSplitH i).ops := by
      dsimp only [H_approx]; rw [hH_decomp]
      have h1 : (pauliXZHamMat keepH + ∑ i : Fin M, (gs i).targetOp) -
          (pauliXZHamMat keepH + ∑ i : Fin M, (toSplitH i).toMatrix) =
          ∑ i : Fin M, ((gs i).targetOp - (toSplitH i).toMatrix) := by
        rw [add_sub_add_left_eq_sub, Finset.sum_sub_distrib]
      rw [h1]; refine Finset.sum_congr rfl fun i _ => ?_
      unfold MediatorTarget.targetOp PauliXZTerm.toMatrix
      dsimp only [gs, toSplitH]
      by_cases h3 : split3to2 = true
      · simp only [h3, ↓reduceIte]
        have hprod : pauliOpsMat (opsA i) * pauliOpsMat (opsB i) * pauliOpsMat (opsC i) =
            pauliOpsMat (toSplitH i).ops := by
          rw [hsplit_eq i, pauliOpsMat_append, pauliOpsMat_append]
        rw [hprod]; dsimp only [toSplitH]; rw [Complex.ofReal_sub, sub_smul]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        have hprod : pauliOpsMat (opsA i) * pauliOpsMat (opsB i) =
            pauliOpsMat (toSplitH i).ops := by
          rw [hsplit_eq i, pauliOpsMat_append, pauliOpsMat_append]; simp [opsC, h3, pauliOpsMat]
        rw [hprod]; dsimp only [toSplitH]; rw [Complex.ofReal_sub, sub_smul]
    have hop_diff : opNormBound (H_approx - pauliXZHamMat H) (1 / 2) := by
      rw [hdiff]
      have hsum_op : opNormBound (∑ i : Fin M, ((cApprox i - ((toSplitI[i.val]'i.isLt).coeff : ℝ) : ℝ) : ℂ) • pauliOpsMat (toSplitH i).ops)
          (∑ i : Fin M, |cApprox i - ((toSplitI[i.val]'i.isLt).coeff : ℝ)|) := by
        refine QMC.Preconditions.Mediator.opNormBound_finset_sum Finset.univ _ _ fun i _ => ?_
        have hp_inv := opNormBound_invol (pauliOpsMat_isHermitian _ (toSplitH i).nodup) (pauliOpsMat_sq _ (toSplitH i).nodup)
        simpa only [mul_one] using opNormBound_csmul_real (cApprox i - ((toSplitI[i.val]'i.isLt).coeff : ℝ)) hp_inv
      refine QMC.Preconditions.BDL.opNormBound_mono hsum_op ?_
      have hpt : ∀ i : Fin M, |cApprox i - ((toSplitI[i.val]'i.isLt).coeff : ℝ)| ≤
          (2 * ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) + 2) / (P : ℝ) := fun i => by
        set cI := (toSplitI[i.val]'i.isLt).coeff
        set cAbs := cI.natAbs
        have hcI_eq : (cI : ℝ) = (if 0 ≤ cI then (1 : ℝ) else -1) * (cAbs : ℝ) := by
          by_cases hc : 0 ≤ cI
          · have hZ : (cAbs : ℤ) = cI := Int.natAbs_of_nonneg hc
            have hR : ((cAbs : ℕ) : ℝ) = (cI : ℝ) := by exact_mod_cast hZ
            simp only [hc, ↓reduceIte, one_mul, hR]
          · have hZ : (cAbs : ℤ) = -cI := by omega
            have hR : ((cAbs : ℕ) : ℝ) = -(cI : ℝ) := by exact_mod_cast hZ
            simp only [hc, ↓reduceIte, neg_mul, one_mul, hR, neg_neg]
        have hfactor : |cApprox i - (cI : ℝ)| = |(aNat i : ℝ) ^ 2 / (K_sc : ℝ) - (cAbs : ℝ)| := by
          dsimp only [cApprox]
          rw [hcI_eq, ← mul_sub, abs_mul]; split_ifs <;> simp
        rw [hfactor]
        by_cases h3 : split3to2 = true
        · have happrox := nat_sqrt_mul_sq_approx (6 * cAbs) P (by omega)
          have ha_eq : aNat i = Nat.sqrt (6 * cAbs * P * P) := by simp [aNat, h3, cAbs, cI]
          have hK_eq : (K_sc : ℝ) = 6 * (P : ℝ) ^ 2 := by simp [K_sc, h3]; ring
          rw [ha_eq, hK_eq]
          have hdiv6 : (Nat.sqrt (6 * cAbs * P * P) : ℝ) ^ 2 / (6 * (P : ℝ) ^ 2) - (cAbs : ℝ) =
              (1 / 6) * (((Nat.sqrt (6 * cAbs * P * P) : ℝ) / (P : ℝ)) ^ 2 - ((6 * cAbs : ℕ) : ℝ)) := by
            push_cast; field_simp [hP_pos.ne']
          rw [hdiv6, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
          calc (1 / 6) * |((Nat.sqrt (6 * cAbs * P * P) : ℝ) / (P : ℝ)) ^ 2 - ((6 * cAbs : ℕ) : ℝ)|
              ≤ (1 / 6) * ((2 * ((6 * cAbs : ℕ) : ℝ) + 2) / (P : ℝ)) :=
                mul_le_mul_of_nonneg_left happrox (by norm_num)
            _ ≤ (2 * (cAbs : ℝ) + 2) / (P : ℝ) := by
                rw [← mul_div_assoc]
                refine div_le_div_of_nonneg_right ?_ hP_pos.le
                have hlin : (1 / 6 : ℝ) * (2 * ((6 * cAbs : ℕ) : ℝ) + 2) = 2 * (cAbs : ℝ) + 1 / 3 := by
                  push_cast; ring
                linarith only [hlin]
        · have happrox := nat_sqrt_mul_sq_approx cAbs P (by omega)
          have ha_eq : aNat i = Nat.sqrt (cAbs * P * P) := by simp [aNat, h3, cAbs, cI]
          have hK_eq : (K_sc : ℝ) = (P : ℝ) ^ 2 := by simp [K_sc, h3]; ring
          rw [ha_eq, hK_eq, ← div_pow]
          exact happrox
      have htoSplit_sum : ∑ i : Fin M, ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) ≤ (sumAbs : ℝ) := by
        have hsum : ∑ i : Fin M, ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) = (((toSplitI.map fun t => t.coeff.natAbs).sum : ℕ) : ℝ) := by
          rw [← List.sum_ofFn]; norm_cast; congr 1
          apply List.ext_getElem (by simp [M]); intro i hi _; simp [List.getElem_ofFn]
        rw [hsum]
        have hsub : (toSplitI.map fun t => t.coeff.natAbs).sum ≤ sumAbs :=
          sublist_sum_natAbs_le (List.filter_sublist (l := G.terms) (p := fun t => decide (threshEff < t.ops.length)))
        exact Nat.cast_le.mpr hsub
      have hsum_le : ∑ i : Fin M, |cApprox i - ((toSplitI[i.val]'i.isLt).coeff : ℝ)| ≤ (2 * (sumAbs : ℝ) + 2 * (M : ℝ)) / (P : ℝ) := by
        calc _ ≤ ∑ i : Fin M, (2 * ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) + 2) / (P : ℝ) := Finset.sum_le_sum fun i _ => hpt i
          _ = (∑ i : Fin M, (2 * ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) + 2)) / (P : ℝ) := (Finset.sum_div ..).symm
          _ = (2 * (∑ i : Fin M, ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ)) + 2 * (M : ℝ)) / (P : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
          _ ≤ (2 * (sumAbs : ℝ) + 2 * (M : ℝ)) / (P : ℝ) := by
              exact div_le_div_of_nonneg_right (by linarith only [htoSplit_sum]) hP_pos.le
      have hM_le_T : (M : ℝ) ≤ (G.terms.length : ℝ) := by exact_mod_cast hM_le
      have hP_eq : (P : ℝ) = 4 * ((sumAbs : ℝ) + (G.terms.length : ℝ) + 1) := by dsimp only [P, B]; push_cast; ring
      calc _ ≤ (2 * (sumAbs : ℝ) + 2 * (M : ℝ)) / (P : ℝ) := hsum_le
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hP_pos (by norm_num), hP_eq]; linarith only [hM_le_T]
    exact QMC.Preconditions.SingletDimer.weyl_groundEnergy_le (Nat.two_pow_pos G.N) hop_diff
  -- Step 5: Combine Weyl + BDL + scaling by `K_sc`!
  have hE_sim : |QMC.Reduction.groundEnergy H_sim - QMC.Reduction.groundEnergy (pauliXZHamMat H)| ≤ 1 := by
    have htri := abs_sub_le (QMC.Reduction.groundEnergy H_sim) (QMC.Reduction.groundEnergy H_approx) (QMC.Reduction.groundEnergy (pauliXZHamMat H))
    linarith only [htri, hbdl_half, hweyl_half]
  have hE_scaled : QMC.Reduction.groundEnergy (pauliXZHamMat (G'.toPauliXZHam hwf')) =
      (K_sc : ℝ) * QMC.Reduction.groundEnergy H_sim := by
    rw [hmat_eq]
    exact groundEnergy_smul_pos (Nat.two_pow_pos (G.N + M)) H_sim hKsc_posR
  refine ⟨hab_diff, by exact_mod_cast hKsc_pos, ha_abs, hb_abs, ?_, ?_⟩
  · intro hY
    rw [hE_scaled]
    have h1 : QMC.Reduction.groundEnergy H_sim ≤ (G.alpha : ℝ) + 1 := by linarith only [hY, (abs_le.mp hE_sim).2]
    have h2 : (K_sc : ℝ) * QMC.Reduction.groundEnergy H_sim ≤ (K_sc : ℝ) * ((G.alpha : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left h1 hKsc_posR.le
    have ha' : (G'.alpha : ℝ) = (K_sc : ℝ) * ((G.alpha : ℝ) + 1) := by
      change (((K_sc : ℤ) * G.alpha + (K_sc : ℤ) : ℤ) : ℝ) = _; push_cast; ring
    linarith only [h2, ha']
  · intro hN
    rw [hE_scaled]
    have h1 : (G.beta : ℝ) - 1 ≤ QMC.Reduction.groundEnergy H_sim := by linarith only [hN, (abs_le.mp hE_sim).1]
    have h2 : (K_sc : ℝ) * ((G.beta : ℝ) - 1) ≤ (K_sc : ℝ) * QMC.Reduction.groundEnergy H_sim :=
      mul_le_mul_of_nonneg_left h1 hKsc_posR.le
    have hb' : (G'.beta : ℝ) = (K_sc : ℝ) * ((G.beta : ℝ) - 1) := by
      change (((K_sc : ℤ) * G.beta - (K_sc : ℤ) : ℤ) : ℝ) = _; push_cast; ring
    linarith only [h2, hb']

/-- **Unified Soundness & Structural Spec for Stages 2–4 (`splitPauliRoundStruct`)**:
    Proves exact well-formedness, locality reduction (`≤ thresh` or `≤ 2`), injective grid lifting
    (`radius ≤ (D + 1) * R + D`, `deg ≤ max (6 * D) 6`), linear size/term blowup, polynomial
    norm bound, and exact integer YES/NO ground-energy soundness! -/
theorem splitPauliRoundStruct_spec (thresh D R : ℕ) (split3to2 : Bool)
    (G : GridPauliInt) (hwf : G.WellFormed)
    (hth : if split3to2 then True else 2 ≤ thresh ∧ thresh ≤ 6)
    (hbound : ∀ t ∈ G.toPauliXZHam hwf, if split3to2 then t.ops.length ≤ 3 else t.ops.length ≤ 2 * thresh - 2)
    (hrad : HasTermRadius (G.toPauliXZHam hwf) (G.posFn hwf) R)
    (hdeg : ∀ q : Fin G.N, pauliTermDeg (G.toPauliXZHam hwf) q ≤ D)
    (_hgap : G.alpha + 2 ≤ G.beta) :
    let G' := splitPauliRoundStruct thresh D split3to2 G
    ∃ hwf' : G'.WellFormed,
      G'.N ≤ G.N + G.terms.length ∧
      G'.terms.length ≤ 10 * G.terms.length ∧
      (∀ t ∈ G'.toPauliXZHam hwf', t.ops.length ≤ if split3to2 then 2 else thresh) ∧
      HasTermRadius (G'.toPauliXZHam hwf') (G'.posFn hwf') ((D + 1) * R + D) ∧
      (∀ q' : Fin G'.N, pauliTermDeg (G'.toPauliXZHam hwf') q' ≤ max (6 * D) 6) ∧
      pauliHamNorm (G'.toPauliXZHam hwf') ≤ (10 ^ 17 : ℝ) * (pauliHamNorm (G.toPauliXZHam hwf) + (G.terms.length : ℝ) + 1) ^ 9 ∧
      (G.alpha + 2 ≤ G.beta →
        let K_sc : ℤ := if split3to2 then 6 * (4 * (((G.terms.map fun t => t.coeff.natAbs).sum + G.terms.length + 1 : ℕ) : ℤ)) ^ 2
                        else (4 * (((G.terms.map fun t => t.coeff.natAbs).sum + G.terms.length + 1 : ℕ) : ℤ)) ^ 2
        G'.beta - G'.alpha = K_sc * (G.beta - G.alpha - 2) ∧
        1 ≤ K_sc ∧
        G'.alpha.natAbs ≤ K_sc.natAbs * (G.alpha.natAbs + 1) ∧
        G'.beta.natAbs ≤ K_sc.natAbs * (G.beta.natAbs + 1) ∧
        (QMC.Reduction.groundEnergy (pauliXZHamMat (G.toPauliXZHam hwf)) ≤ (G.alpha : ℝ) →
          QMC.Reduction.groundEnergy (pauliXZHamMat (G'.toPauliXZHam hwf')) ≤ (G'.alpha : ℝ)) ∧
        ((G.beta : ℝ) ≤ QMC.Reduction.groundEnergy (pauliXZHamMat (G.toPauliXZHam hwf)) →
          (G'.beta : ℝ) ≤ QMC.Reduction.groundEnergy (pauliXZHamMat (G'.toPauliXZHam hwf')))) := by
  obtain ⟨hwf', hN, hT, hloc, hrad', hdeg', hnorm'⟩ :=
    splitPauliRoundStruct_geom thresh D R split3to2 G hwf hth hbound hrad hdeg
  exact ⟨hwf', hN, hT, hloc, hrad', hdeg', hnorm', fun _ =>
    splitPauliRoundStruct_spectral thresh D split3to2 G hwf hth hbound hwf'⟩

/-! ### 4C. Stage 5: Integer 2-Local `GridPauliInt` → Grid-Embedded `RealXZInt` -/

/-- Integer-coefficient 1-term-per-edge real `{XX, XZ, ZX, ZZ, X, Z}` Hamiltonian on `ℤ²`. -/
structure RealXZInt where
  N : ℕ
  sites : List Point
  constShift : ℤ
  oneLocalX : List ℤ
  oneLocalZ : List ℤ
  twoLocal : List (ℕ × ℕ × Bool × Bool × ℤ)
  alpha : ℤ
  beta : ℤ
deriving DecidableEq

/-- Flat `List ℕ` serialization of `RealXZInt`:
    `[N, twoLocal.length, encZ constShift, encZ alpha, encZ beta] ++ sites(2*N) ++ oneX(N) ++ oneZ(N) ++ twoLocal(5*E)`. -/
def realXZIntToNatList (R : RealXZInt) : List ℕ :=
  [R.N, R.twoLocal.length, encZ R.constShift, encZ R.alpha, encZ R.beta] ++
  (R.sites.flatMap fun p => [encZ p.1, encZ p.2]) ++
  (R.oneLocalX.map encZ) ++
  (R.oneLocalZ.map encZ) ++
  (R.twoLocal.flatMap fun e =>
    [e.1, e.2.1, if e.2.2.1 then 1 else 0, if e.2.2.2.1 then 1 else 0, encZ e.2.2.2.2])

/-- Well-formedness of a `RealXZInt`. -/
def RealXZInt.WellFormed (R : RealXZInt) : Prop :=
  R.sites.length = R.N ∧
  R.sites.Nodup ∧
  R.oneLocalX.length = R.N ∧
  R.oneLocalZ.length = R.N ∧
  (∀ e ∈ R.twoLocal, e.1 < e.2.1 ∧ e.2.1 < R.N) ∧
  (R.twoLocal.map fun e => (e.1, e.2.1)).Nodup

/-- Position map `Fin R.N → Point` for a well-formed `RealXZInt`. -/
def RealXZInt.posFn (R : RealXZInt) (hwf : R.WellFormed) : Fin R.N → Point :=
  fun q => R.sites[q.val]'(by rw [hwf.1]; exact q.isLt)

lemma RealXZInt.posFn_inj (R : RealXZInt) (hwf : R.WellFormed) :
    Function.Injective (R.posFn hwf) := by
  intro q1 q2 h
  exact Fin.ext ((List.Nodup.getElem_inj_iff hwf.2.1).mp h)

/-- Convert a well-formed `RealXZInt` to a `CMPGlobal.RealXZHam R.N`. -/
def RealXZInt.toRealXZHam (R : RealXZInt) (hwf : R.WellFormed) : RealXZHam R.N :=
  { constShift := (R.constShift : ℝ)
    oneLocalX := fun q => ((R.oneLocalX[q.val]'(by rw [hwf.2.2.1]; exact q.isLt) : ℤ) : ℝ)
    oneLocalZ := fun q => ((R.oneLocalZ[q.val]'(by rw [hwf.2.2.2.1]; exact q.isLt) : ℤ) : ℝ)
    twoLocal := R.twoLocal.attach.map fun ⟨e, he⟩ =>
      { u := ⟨e.1, Nat.lt_trans (hwf.2.2.2.2.1 e he).1 (hwf.2.2.2.2.1 e he).2⟩
        v := ⟨e.2.1, (hwf.2.2.2.2.1 e he).2⟩
        huv := (hwf.2.2.2.2.1 e he).1
        p₁ := if e.2.2.1 then PauliXZ.X else PauliXZ.Z
        p₂ := if e.2.2.2.1 then PauliXZ.X else PauliXZ.Z
        coeff := (e.2.2.2.2 : ℝ) }
    distinct_edges := by
      have hnd := hwf.2.2.2.2.2
      have hmap : ((R.twoLocal.attach.map fun ⟨e, he⟩ =>
          (({ u := ⟨e.1, Nat.lt_trans (hwf.2.2.2.2.1 e he).1 (hwf.2.2.2.2.1 e he).2⟩
              v := ⟨e.2.1, (hwf.2.2.2.2.1 e he).2⟩
              huv := (hwf.2.2.2.2.1 e he).1
              p₁ := if e.2.2.1 then PauliXZ.X else PauliXZ.Z
              p₂ := if e.2.2.2.1 then PauliXZ.X else PauliXZ.Z
              coeff := (e.2.2.2.2 : ℝ) } : TwoLocalXZTerm R.N))).map fun t => (t.u, t.v)).map
            (fun p : Fin R.N × Fin R.N => (p.1.val, p.2.val)) =
          R.twoLocal.map fun e => (e.1, e.2.1) := by
        rw [List.map_map, List.map_map]
        change (R.twoLocal.attach.map fun x => (x.1.1, x.1.2.1)) = _
        rw [List.map_attach_eq_pmap]; simp [List.pmap_eq_map]
      exact List.Nodup.of_map (fun p : Fin R.N × Fin R.N => (p.1.val, p.2.val)) (by rwa [hmap]) }

/-- Exact integer Stage 5 compiler: `≤ 2`-local `GridPauliInt` → `RealXZInt` with ZERO mediator rounding! -/
def pauli2ToRealXZStruct (D : ℕ) (G : GridPauliInt) : RealXZInt :=
  let keep := G.terms.filter fun t => decide (t.ops.length ≤ 1)
  let toSplit := G.terms.filter fun t => decide (1 < t.ops.length)
  let M := toSplit.length
  let sumAbs := (G.terms.map fun t => t.coeff.natAbs).sum
  let B := sumAbs + G.terms.length + 1
  let P := 4 * B
  let s := 2000000 * B ^ 3
  let K_sc : ℕ := P * P
  let K_pos : ℤ := (D : ℤ) + 1
  let origSites := G.sites.map fun p => (K_pos * p.1, K_pos * p.2)
  let anchors : List ℕ := toSplit.map fun t => (t.ops[0]?.map Prod.fst).getD 0
  let medSites := (List.range M).map fun i =>
    let q := anchors[i]?.getD 0
    let r := ((List.range i).filter fun j => decide (anchors[j]?.getD 0 = q)).length
    let p := G.sites[q]?.getD (0, 0)
    (K_pos * p.1 + (r : ℤ) + 1, K_pos * p.2)
  let constKeep := (keep.map fun t => if t.ops.length = 0 then t.coeff else 0).sum
  let oneXKeep (q : ℕ) : ℤ := (keep.map fun t => if t.ops = [(q, true)] then t.coeff else 0).sum
  let oneZKeep (q : ℕ) : ℤ := (keep.map fun t => if t.ops = [(q, false)] then t.coeff else 0).sum
  let splitConst := ((List.range M).map fun i =>
    let cAbs := (toSplit[i]?.getD ⟨0, []⟩).coeff.natAbs
    let a := Nat.sqrt (cAbs * P * P)
    ((P * P * s * s + a * a : ℕ) : ℤ)).sum
  let constShift := (K_sc : ℤ) * constKeep + splitConst
  let oneLocalX := ((List.range G.N).map fun q => (K_sc : ℤ) * oneXKeep q) ++ List.replicate M 0
  let oneLocalZ := ((List.range G.N).map fun q => (K_sc : ℤ) * oneZKeep q) ++
    List.replicate M (-((P * P * s * s : ℕ) : ℤ))
  let twoLocal := (List.range M).flatMap fun i =>
    let t := toSplit[i]?.getD ⟨0, []⟩
    let cAbs := t.coeff.natAbs
    let sgn : ℤ := if 0 ≤ t.coeff then 1 else -1
    let a := Nat.sqrt (cAbs * P * P)
    let vmC : ℤ := (s * P * a : ℕ)
    let qp0 := t.ops[0]?.getD (0, false)
    let qp1 := t.ops[1]?.getD (0, false)
    [ (qp0.1, G.N + i, qp0.2, true, vmC),
      (qp1.1, G.N + i, qp1.2, true, -(sgn * vmC)) ]
  { N := G.N + M
    sites := origSites ++ medSites
    constShift := constShift
    oneLocalX := oneLocalX
    oneLocalZ := oneLocalZ
    twoLocal := twoLocal
    alpha := (K_sc : ℤ) * G.alpha + (K_sc : ℤ)
    beta := (K_sc : ℤ) * G.beta - (K_sc : ℤ) }

/-- Flat `List ℕ → List ℕ` Stage 5 compiler. -/
def pauli2ToRealXZFlat (D : ℕ) (xs : List ℕ) : List ℕ :=
  match natListToGridPauliInt? xs with
  | some G => realXZIntToNatList (pauli2ToRealXZStruct D G)
  | none => []

set_option maxHeartbeats 1200000 in
theorem pauli2ToRealXZStruct_geom (D R : ℕ) (G : GridPauliInt) (hwf : G.WellFormed)
    (h2 : ∀ t ∈ G.toPauliXZHam hwf, t.ops.length ≤ 2)
    (hrad : HasTermRadius (G.toPauliXZHam hwf) (G.posFn hwf) R)
    (hdeg : ∀ q : Fin G.N, pauliTermDeg (G.toPauliXZHam hwf) q ≤ D) :
    let Rz := pauli2ToRealXZStruct D G
    ∃ hwf' : Rz.WellFormed,
      Rz.N ≤ G.N + G.terms.length ∧
      Rz.twoLocal.length ≤ 2 * G.terms.length ∧
      (∀ e ∈ (Rz.toRealXZHam hwf').twoLocal,
        |(Rz.posFn hwf' e.u).1 - (Rz.posFn hwf' e.v).1| ≤ (((D + 1) * R + D : ℕ) : ℤ) ∧
        |(Rz.posFn hwf' e.u).2 - (Rz.posFn hwf' e.v).2| ≤ (((D + 1) * R + D : ℕ) : ℤ)) ∧
      realXZHamNorm (Rz.toRealXZHam hwf') ≤ (10 ^ 17 : ℝ) * (pauliHamNorm (G.toPauliXZHam hwf) + (G.terms.length : ℝ) + 1) ^ 9 := by
  intro Rz
  let H := G.toPauliXZHam hwf
  let keepI := G.terms.filter fun t => decide (t.ops.length ≤ 1)
  let toSplitI := G.terms.filter fun t => decide (1 < t.ops.length)
  let M := toSplitI.length
  let sumAbs := (G.terms.map fun t => t.coeff.natAbs).sum
  let B := sumAbs + G.terms.length + 1
  let P := 4 * B
  let s := 2000000 * B ^ 3
  let K_sc : ℕ := P * P
  have hB_ge1 : 1 ≤ B := by dsimp only [B]; omega
  have hP_ge4 : 4 ≤ P := by dsimp only [P]; omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hKsc_pos : 0 < K_sc := by dsimp only [K_sc]; positivity
  have hKsc_posR : (0 : ℝ) < (K_sc : ℝ) := by exact_mod_cast hKsc_pos
  have hM_le : M ≤ G.terms.length := List.length_filter_le _ _
  let convOps : ∀ (ops : List (ℕ × Bool)), (∀ qp ∈ ops, qp.1 < G.N) → List (Fin G.N × PauliXZ) :=
    fun ops hlt => ops.attach.map fun ⟨qp, hqp⟩ => (⟨qp.1, hlt qp hqp⟩, if qp.2 then PauliXZ.X else PauliXZ.Z)
  have hconvOps_len : ∀ ops hlt, (convOps ops hlt).length = ops.length := fun ops hlt => by simp [convOps]
  have hconvOps_fst : ∀ ops hlt, ((convOps ops hlt).map Prod.fst).map Fin.val = ops.map Prod.fst := fun ops hlt => by
    dsimp only [convOps]; rw [List.map_map, List.map_map]
    change (ops.attach.map fun x => x.1.1) = ops.map Prod.fst
    rw [List.map_attach_eq_pmap]; simp [List.pmap_eq_map]
  have hconvOps_nd : ∀ ops hlt, (ops.map Prod.fst).Nodup → ((convOps ops hlt).map Prod.fst).Nodup := fun ops hlt hnd =>
    List.Nodup.of_map Fin.val (by rwa [hconvOps_fst])
  have hH_len : H.length = G.terms.length := by simp [H, GridPauliInt.toPauliXZHam]
  have hH_get : ∀ (k : ℕ) (hk : k < G.terms.length),
      (H[k]'(by rw [hH_len]; exact hk)).ops.length = (G.terms[k]'hk).ops.length ∧
      ((H[k]'(by rw [hH_len]; exact hk)).ops.map Prod.fst).map Fin.val = (G.terms[k]'hk).ops.map Prod.fst := by
    intro k hk
    constructor
    · simp only [H, GridPauliInt.toPauliXZHam, List.getElem_map, List.getElem_attach, List.length_map, List.length_attach]
    · have h1 : (H[k]'(by rw [hH_len]; exact hk)).ops =
          convOps (G.terms[k]'hk).ops (hwf.2.2 _ (List.getElem_mem hk)).2.2 := by
        dsimp only [H, GridPauliInt.toPauliXZHam]; rw [List.getElem_map, List.getElem_attach]
      rw [h1]; exact hconvOps_fst _ _
  have h2I : ∀ t ∈ G.terms, t.ops.length ≤ 2 := by
    intro t ht; rcases List.mem_iff_getElem.mp ht with ⟨k, hk, rfl⟩
    have hb := h2 (H[k]'(by rw [hH_len]; exact hk)) (List.getElem_mem _)
    rwa [(hH_get k hk).1] at hb
  have hsplit_mem : ∀ i : Fin M, (toSplitI[i.val]'i.isLt) ∈ G.terms := fun i =>
    (List.mem_filter.mp (List.getElem_mem i.isLt)).1
  have hsplit_len2 : ∀ i : Fin M, (toSplitI[i.val]'i.isLt).ops.length = 2 := fun i => by
    have hgt : 1 < (toSplitI[i.val]'i.isLt).ops.length := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2
    have hle := h2I _ (hsplit_mem i); omega
  have hsplit_wf : ∀ i : Fin M, (toSplitI[i.val]'i.isLt).ops.length ≤ 6 ∧
      ((toSplitI[i.val]'i.isLt).ops.map Prod.fst).Nodup ∧ ∀ qp ∈ (toSplitI[i.val]'i.isLt).ops, qp.1 < G.N :=
    fun i => hwf.2.2 _ (hsplit_mem i)
  have hqp01 : ∀ i : Fin M,
      let qp0 := (toSplitI[i.val]'i.isLt).ops[0]'(by rw [hsplit_len2 i]; omega)
      let qp1 := (toSplitI[i.val]'i.isLt).ops[1]'(by rw [hsplit_len2 i]; omega)
      (toSplitI[i.val]'i.isLt).ops = [qp0, qp1] ∧ qp0.1 < G.N ∧ qp1.1 < G.N ∧ qp0.1 ≠ qp1.1 := fun i => by
    have hnd := (hsplit_wf i).2.1
    have hlt := (hsplit_wf i).2.2
    rcases List.length_eq_two.mp (hsplit_len2 i) with ⟨a, b, hm⟩
    simp only [hm, List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at hnd
    have h0 : (toSplitI[i.val]'i.isLt).ops[0]'(by rw [hsplit_len2 i]; omega) = a := by simp [hm]
    have h1 : (toSplitI[i.val]'i.isLt).ops[1]'(by rw [hsplit_len2 i]; omega) = b := by simp [hm]
    dsimp only; rw [h0, h1]
    exact ⟨hm, hlt a (by simp [hm]), hlt b (by simp [hm]), hnd.1⟩
  let medAnchor : Fin M → Fin G.N := fun i =>
    ⟨((toSplitI[i.val]'i.isLt).ops[0]'(by rw [hsplit_len2 i]; omega)).1, (hqp01 i).2.1⟩
  let anchors : List ℕ := toSplitI.map fun t => (t.ops[0]?.map Prod.fst).getD 0
  have hanch_get : ∀ i : Fin M, anchors[i.val]?.getD 0 = (medAnchor i).val := fun i => by
    have hlt : i.val < anchors.length := by simp [anchors, M]
    rw [List.getElem?_eq_getElem hlt]
    simp [anchors, medAnchor, List.getElem?_eq_getElem (by rw [hsplit_len2 i]; omega : 0 < (toSplitI[i.val]'i.isLt).ops.length)]
  have hrank_eq : ∀ i : Fin M,
      ((List.range i.val).filter fun j => decide (anchors[j]?.getD 0 = (medAnchor i).val)).length =
      medRank medAnchor i := fun i => by
    unfold medRank
    have hmap : ((List.finRange M).filter fun j => decide (j.val < i.val ∧ medAnchor j = medAnchor i)).map Fin.val =
        (List.range i.val).filter fun j => decide (anchors[j]?.getD 0 = (medAnchor i).val) := by
      have hsub : ∀ k (hk : k ≤ M),
          (((List.finRange M).take k).filter fun j => decide (j.val < i.val ∧ medAnchor j = medAnchor i)).map Fin.val =
          (List.range (min k i.val)).filter fun j => decide (anchors[j]?.getD 0 = (medAnchor i).val) := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have htake : (List.finRange M).take (k + 1) = (List.finRange M).take k ++ [⟨k, by omega⟩] := by
            rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
          rw [htake, List.filter_append, List.map_append, ih (by omega)]
          by_cases hki : k < i.val
          · rw [show min (k + 1) i.val = k + 1 by omega, show min k i.val = k by omega, List.range_succ, List.filter_append]
            congr 1; have hanch_k := hanch_get ⟨k, by omega⟩
            simp only [List.filter_cons, List.filter_nil, hki, true_and, hanch_k]
            by_cases hm : medAnchor ⟨k, by omega⟩ = medAnchor i
            · simp [hm]
            · have hne : (medAnchor ⟨k, by omega⟩).val ≠ (medAnchor i).val := fun h => hm (Fin.ext h)
              simp [hm, hne]
          · rw [show min (k + 1) i.val = i.val by omega, show min k i.val = i.val by omega]
            simp only [List.filter_cons, List.filter_nil, hki, false_and, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.map_nil, List.append_nil]
      have hfin := hsub M (le_refl M)
      rw [List.take_of_length_le (by simp), Nat.min_eq_right (le_of_lt i.isLt)] at hfin
      exact hfin
    rw [← hmap, List.length_map]
  have hanch_deg : ∀ q : Fin G.N, (List.finRange M).countP (fun i => decide (medAnchor i = q)) ≤ D := fun q => by
    have hcount_toSplit : (List.finRange M).countP (fun i => decide (medAnchor i = q)) ≤
        toSplitI.countP (fun t => decide (q.val ∈ t.ops.map Prod.fst)) := by
      have h1 : (List.finRange M).countP (fun i => decide (medAnchor i = q)) ≤
          (List.finRange M).countP (fun i => decide (q.val ∈ (toSplitI[i.val]'i.isLt).ops.map Prod.fst)) := by
        have hmono : ∀ (l : List (Fin M)) (p1 p2 : Fin M → Bool), (∀ x ∈ l, p1 x = true → p2 x = true) →
            l.countP p1 ≤ l.countP p2 := by
          intro l p1 p2 hp; induction l with
          | nil => simp
          | cons hd tl ih =>
            simp only [List.countP_cons]
            have htl := ih fun x hx => hp x (List.mem_cons_of_mem _ hx)
            have hhd := hp hd (List.mem_cons_self ..)
            cases hp1 : p1 hd <;> cases hp2 : p2 hd <;> simp [List.countP_cons, hp1, hp2] at hhd ⊢ <;> omega
        refine hmono _ _ _ fun i _ hi => ?_
        rw [decide_eq_true_eq] at hi ⊢; rw [← hi]
        exact List.mem_map.mpr ⟨(toSplitI[i.val]'i.isLt).ops[0]'(by rw [hsplit_len2 i]; omega), List.getElem_mem _, rfl⟩
      have hmap : (List.finRange M).map (fun i => toSplitI[i.val]'i.isLt) = toSplitI := by
        apply List.ext_getElem (by simp [M]); intro i hi _; simp
      have h2 := List.countP_map (l := List.finRange M) (f := fun i : Fin M => toSplitI[i.val]'i.isLt)
        (p := fun t => decide (q.val ∈ t.ops.map Prod.fst))
      rw [hmap] at h2; rw [h2]; exact h1
    have hsub_deg : toSplitI.countP (fun t => decide (q.val ∈ t.ops.map Prod.fst)) ≤
        G.terms.countP (fun t => decide (q.val ∈ t.ops.map Prod.fst)) :=
      sublist_countP_le (List.filter_sublist (l := G.terms) (p := fun t => decide (1 < t.ops.length))) _
    have hdeg_eq : G.terms.countP (fun t => decide (q.val ∈ t.ops.map Prod.fst)) = pauliTermDeg H q := by
      unfold pauliTermDeg
      have hmap_H : H.countP (fun t => decide (q ∈ t.ops.map Prod.fst)) =
          G.terms.attach.countP (fun x => decide (q.val ∈ x.1.ops.map Prod.fst)) := by
        dsimp only [H, GridPauliInt.toPauliXZHam]
        rw [List.countP_map]; refine List.countP_congr fun x _ => ?_
        simp only [Function.comp_apply, decide_eq_true_eq, List.map_map]
        constructor
        · intro h; rcases List.mem_map.mp h with ⟨⟨qp, hqp⟩, _, hq⟩
          exact List.mem_map.mpr ⟨qp, hqp, congrArg Fin.val hq⟩
        · intro h; rcases List.mem_map.mp h with ⟨qp, hqp, hval⟩
          exact List.mem_map.mpr ⟨⟨qp, hqp⟩, List.mem_attach _ _, Fin.ext hval⟩
      rw [hmap_H]
      have hat : G.terms.attach.map Subtype.val = G.terms := by
        rw [List.map_attach_eq_pmap]; simp [List.pmap_eq_map]
      conv_lhs => rw [← hat]
      rw [List.countP_map]; rfl
    exact le_trans hcount_toSplit (le_trans hsub_deg (by rw [hdeg_eq]; exact hdeg q))
  -- Sites & well-formedness of `Rz`:
  have hsites_len' : Rz.sites.length = G.N + M := by simp [Rz, pauli2ToRealXZStruct, hwf.1, M, toSplitI]
  have hsites_get' : ∀ u : Fin (G.N + M),
      Rz.sites[u.val]'(by rw [hsites_len']; exact u.isLt) = liftGridPos (G.posFn hwf) medAnchor D u := fun u => by
    dsimp only [Rz, pauli2ToRealXZStruct]
    by_cases hu : u.val < G.N
    · rw [List.getElem_append_left (by simp [hwf.1]; exact hu)]
      simp only [List.getElem_map, liftGridPos, hu, ↓reduceDIte, GridPauliInt.posFn]
    · have hu_ge : (G.sites.map fun p => (((D : ℤ) + 1) * p.1, ((D : ℤ) + 1) * p.2)).length ≤ u.val := by
        simp [hwf.1]; omega
      rw [List.getElem_append_right hu_ge]
      simp only [List.length_map, hwf.1, List.getElem_map, List.getElem_range]
      let i : Fin M := ⟨u.val - G.N, by omega⟩
      have hanch_i := hanch_get i
      have hsite_i : G.sites[(medAnchor i).val]?.getD (0, 0) = G.posFn hwf (medAnchor i) := by
        rw [List.getElem?_eq_getElem (by rw [hwf.1]; exact (medAnchor i).isLt)]; rfl
      have hr_i := hrank_eq i
      simp only [liftGridPos, hu, ↓reduceDIte]
      change (((D : ℤ) + 1) * (G.sites[anchors[i.val]?.getD 0]?.getD (0, 0)).1 +
          (((List.range i.val).filter fun j => decide (anchors[j]?.getD 0 = anchors[i.val]?.getD 0)).length : ℤ) + 1,
          ((D : ℤ) + 1) * (G.sites[anchors[i.val]?.getD 0]?.getD (0, 0)).2) = _
      rw [hanch_i, hsite_i, hr_i]
  have hsites_nd' : Rz.sites.Nodup := by
    have hinj := liftGridPos_inj (G.posFn_inj hwf) hanch_deg
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have ha' : a < G.N + M := by rwa [← hsites_len']
    have hb' : b < G.N + M := by rwa [← hsites_len']
    have heq : liftGridPos (G.posFn hwf) medAnchor D ⟨a, ha'⟩ = liftGridPos (G.posFn hwf) medAnchor D ⟨b, hb'⟩ := by
      rw [← hsites_get' ⟨a, ha'⟩, ← hsites_get' ⟨b, hb'⟩]; exact hab
    exact Fin.ext (by simpa using congrArg Fin.val (hinj heq))
  let twoBody : ℕ → List (ℕ × ℕ × Bool × Bool × ℤ) := fun i =>
    let t := toSplitI[i]?.getD ⟨0, []⟩
    let cAbs := t.coeff.natAbs
    let sgn : ℤ := if 0 ≤ t.coeff then 1 else -1
    let a := Nat.sqrt (cAbs * P * P)
    let vmC : ℤ := (s * P * a : ℕ)
    let qp0 := t.ops[0]?.getD (0, false)
    let qp1 := t.ops[1]?.getD (0, false)
    [ (qp0.1, G.N + i, qp0.2, true, vmC),
      (qp1.1, G.N + i, qp1.2, true, -(sgn * vmC)) ]
  have hRz_two_eq : Rz.twoLocal = (List.range M).flatMap twoBody := rfl
  have htwo_wf : (∀ e ∈ Rz.twoLocal, e.1 < e.2.1 ∧ e.2.1 < G.N + M) ∧
      (Rz.twoLocal.map fun e => (e.1, e.2.1)).Nodup := by
    rw [hRz_two_eq]
    constructor
    · intro e he
      rcases List.mem_flatMap.mp he with ⟨i, hi, hei⟩
      simp only [List.mem_range] at hi
      let fi : Fin M := ⟨i, hi⟩
      have hget : toSplitI[i]?.getD ⟨0, []⟩ = (toSplitI[fi.val]'fi.isLt) := by rw [List.getElem?_eq_getElem hi]; rfl
      have ⟨_, h0, h1, _⟩ := hqp01 fi
      have hq0 : (toSplitI[fi.val]'fi.isLt).ops[0]?.getD (0, false) = (toSplitI[fi.val]'fi.isLt).ops[0]'(by rw [hsplit_len2 fi]; omega) := by
        rw [List.getElem?_eq_getElem (by rw [hsplit_len2 fi]; omega)]; rfl
      have hq1 : (toSplitI[fi.val]'fi.isLt).ops[1]?.getD (0, false) = (toSplitI[fi.val]'fi.isLt).ops[1]'(by rw [hsplit_len2 fi]; omega) := by
        rw [List.getElem?_eq_getElem (by rw [hsplit_len2 fi]; omega)]; rfl
      dsimp only [twoBody] at hei
      rw [hget, hq0, hq1] at hei
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hei
      rcases hei with rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun i hi => ?_, ?_⟩
      · simp only [List.mem_range] at hi
        let fi : Fin M := ⟨i, hi⟩
        have hget : toSplitI[i]?.getD ⟨0, []⟩ = (toSplitI[fi.val]'fi.isLt) := by rw [List.getElem?_eq_getElem hi]; rfl
        have ⟨_, _, _, hne⟩ := hqp01 fi
        have hq0 : (toSplitI[fi.val]'fi.isLt).ops[0]?.getD (0, false) = (toSplitI[fi.val]'fi.isLt).ops[0]'(by rw [hsplit_len2 fi]; omega) := by
          rw [List.getElem?_eq_getElem (by rw [hsplit_len2 fi]; omega)]; rfl
        have hq1 : (toSplitI[fi.val]'fi.isLt).ops[1]?.getD (0, false) = (toSplitI[fi.val]'fi.isLt).ops[1]'(by rw [hsplit_len2 fi]; omega) := by
          rw [List.getElem?_eq_getElem (by rw [hsplit_len2 fi]; omega)]; rfl
        dsimp only [twoBody]
        rw [hget, hq0, hq1]
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
          List.nodup_nil, and_true, Prod.mk.injEq]
        exact ⟨hne, List.not_mem_nil⟩
      · refine (List.nodup_range (n := M)).imp ?_
        intro i j hij
        dsimp only [Function.onFun]; rw [List.disjoint_iff_ne]
        intro a ha b hb heq
        dsimp only [twoBody] at ha hb
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha hb
        have hv := congrArg Prod.snd heq
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> exact hij (Nat.add_left_cancel hv)
  have hwf' : Rz.WellFormed :=
    ⟨hsites_len', hsites_nd',
     by simp only [Rz, pauli2ToRealXZStruct, List.length_append, List.length_map, List.length_range, List.length_replicate, M, toSplitI],
     by simp only [Rz, pauli2ToRealXZStruct, List.length_append, List.length_map, List.length_range, List.length_replicate, M, toSplitI],
     htwo_wf.1, htwo_wf.2⟩
  have htwo_len : Rz.twoLocal.length ≤ 2 * G.terms.length := by
    have hgen : ∀ n, ((List.range n).flatMap twoBody).length = 2 * n := fun n => by
      induction n with
      | zero => simp
      | succ k ih => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih]; simp [twoBody]; omega
    rw [hRz_two_eq, hgen M]; omega
  -- Radius bound on `Rz.twoLocal`:
  have hrad' : ∀ e ∈ (Rz.toRealXZHam hwf').twoLocal,
      |(Rz.posFn hwf' e.u).1 - (Rz.posFn hwf' e.v).1| ≤ (((D + 1) * R + D : ℕ) : ℤ) ∧
      |(Rz.posFn hwf' e.u).2 - (Rz.posFn hwf' e.v).2| ≤ (((D + 1) * R + D : ℕ) : ℤ) := by
    intro e he
    rcases List.mem_map.mp he with ⟨⟨ei, hei⟩, _, rfl⟩
    have hpos_eq' : Rz.posFn hwf' = liftGridPos (G.posFn hwf) medAnchor D := funext hsites_get'
    rw [hpos_eq']
    rw [hRz_two_eq] at hei
    rcases List.mem_flatMap.mp hei with ⟨i, hi, hei'⟩
    simp only [List.mem_range] at hi
    let fi : Fin M := ⟨i, hi⟩
    have hget : toSplitI[i]?.getD ⟨0, []⟩ = (toSplitI[fi.val]'fi.isLt) := by rw [List.getElem?_eq_getElem hi]; rfl
    have hq0 : (toSplitI[fi.val]'fi.isLt).ops[0]?.getD (0, false) = (toSplitI[fi.val]'fi.isLt).ops[0]'(by rw [hsplit_len2 fi]; omega) := by
      rw [List.getElem?_eq_getElem (by rw [hsplit_len2 fi]; omega)]; rfl
    have hq1 : (toSplitI[fi.val]'fi.isLt).ops[1]?.getD (0, false) = (toSplitI[fi.val]'fi.isLt).ops[1]'(by rw [hsplit_len2 fi]; omega) := by
      rw [List.getElem?_eq_getElem (by rw [hsplit_len2 fi]; omega)]; rfl
    dsimp only [twoBody] at hei'
    rw [hget, hq0, hq1] at hei'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hei'
    have hri : (medRank medAnchor fi : ℤ) + 1 ≤ (D : ℤ) := by
      have hlt := lt_of_lt_of_le (medRank_lt_countP medAnchor fi) (hanch_deg (medAnchor fi)); omega
    set K : ℤ := (D : ℤ) + 1
    have hK_nn : 0 ≤ K := by dsimp only [K]; omega
    have hrad_int : ∀ (q1 q2 : Fin G.N),
        q1.val ∈ (toSplitI[fi.val]'fi.isLt).ops.map Prod.fst → q2.val ∈ (toSplitI[fi.val]'fi.isLt).ops.map Prod.fst →
        |(G.posFn hwf q1).1 - (G.posFn hwf q2).1| ≤ (R : ℤ) ∧
        |(G.posFn hwf q1).2 - (G.posFn hwf q2).2| ≤ (R : ℤ) := by
      intro q1 q2 h1 h2
      rcases List.mem_iff_getElem.mp (hsplit_mem fi) with ⟨k, hk, htk⟩
      have hmemH : H[k]'(by rw [hH_len]; exact hk) ∈ H := List.getElem_mem _
      have hq_in : ∀ q : Fin G.N, q.val ∈ (toSplitI[fi.val]'fi.isLt).ops.map Prod.fst →
          q ∈ (H[k]'(by rw [hH_len]; exact hk)).ops.map Prod.fst := fun q hq => by
        rw [← htk, ← (hH_get k hk).2] at hq
        rcases List.mem_map.mp hq with ⟨q', hq', hval⟩
        exact Fin.ext hval ▸ hq'
      exact hrad _ hmemH q1 (hq_in q1 h1) q2 (hq_in q2 h2)
    have hpair_bd : ∀ q : Fin G.N, q.val ∈ (toSplitI[fi.val]'fi.isLt).ops.map Prod.fst →
        |(liftGridPos (G.posFn hwf) medAnchor D (origEmb G.N M q)).1 -
          (liftGridPos (G.posFn hwf) medAnchor D (medIdx G.N M fi)).1| ≤ (((D + 1) * R + D : ℕ) : ℤ) ∧
        |(liftGridPos (G.posFn hwf) medAnchor D (origEmb G.N M q)).2 -
          (liftGridPos (G.posFn hwf) medAnchor D (medIdx G.N M fi)).2| ≤ (((D + 1) * R + D : ℕ) : ℤ) := by
      intro q hq
      rw [liftGridPos_orig, liftGridPos_med]
      have hanch_mem : (medAnchor fi).val ∈ (toSplitI[fi.val]'fi.isLt).ops.map Prod.fst :=
        List.mem_map.mpr ⟨(toSplitI[fi.val]'fi.isLt).ops[0]'(by rw [hsplit_len2 fi]; omega), List.getElem_mem _, rfl⟩
      have ⟨hx, hy⟩ := hrad_int q (medAnchor fi) hq hanch_mem
      have hdx : K * (G.posFn hwf q).1 - (K * (G.posFn hwf (medAnchor fi)).1 + (medRank medAnchor fi : ℤ) + 1) =
          K * ((G.posFn hwf q).1 - (G.posFn hwf (medAnchor fi)).1) + (-((medRank medAnchor fi : ℤ) + 1)) := by ring
      have hdy : K * (G.posFn hwf q).2 - K * (G.posFn hwf (medAnchor fi)).2 =
          K * ((G.posFn hwf q).2 - (G.posFn hwf (medAnchor fi)).2) := by ring
      change |K * (G.posFn hwf q).1 - (K * (G.posFn hwf (medAnchor fi)).1 + (medRank medAnchor fi : ℤ) + 1)| ≤ _ ∧
             |K * (G.posFn hwf q).2 - K * (G.posFn hwf (medAnchor fi)).2| ≤ _
      rw [hdx, hdy]
      have hx1 : |K * ((G.posFn hwf q).1 - (G.posFn hwf (medAnchor fi)).1)| ≤ K * (R : ℤ) := by
        rw [abs_mul, abs_of_nonneg hK_nn]; exact mul_le_mul_of_nonneg_left hx hK_nn
      have hx2 : |-((medRank medAnchor fi : ℤ) + 1)| ≤ (D : ℤ) := by rw [abs_neg, abs_of_nonneg (by omega)]; exact hri
      have htri := abs_add_le (K * ((G.posFn hwf q).1 - (G.posFn hwf (medAnchor fi)).1)) (-((medRank medAnchor fi : ℤ) + 1))
      have hy1 : |K * ((G.posFn hwf q).2 - (G.posFn hwf (medAnchor fi)).2)| ≤ K * (R : ℤ) := by
        rw [abs_mul, abs_of_nonneg hK_nn]; exact mul_le_mul_of_nonneg_left hy hK_nn
      have hcastR : (((D + 1) * R + D : ℕ) : ℤ) = K * (R : ℤ) + (D : ℤ) := by dsimp only [K]; push_cast; ring
      have hD_nn : (0 : ℤ) ≤ (D : ℤ) := Nat.cast_nonneg D
      rw [hcastR]; exact ⟨by linarith only [htri, hx1, hx2], by linarith only [hy1, hD_nn]⟩
    rcases hei' with rfl | rfl
    · exact hpair_bd ⟨((toSplitI[fi.val]'fi.isLt).ops[0]'(by rw [hsplit_len2 fi]; omega)).1, (hqp01 fi).2.1⟩
        (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
    · exact hpair_bd ⟨((toSplitI[fi.val]'fi.isLt).ops[1]'(by rw [hsplit_len2 fi]; omega)).1, (hqp01 fi).2.2.1⟩
        (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
  -- Norm bound `realXZHamNorm ≤ 10^17 * (pauliHamNorm H + T + 1)^9`:
  have hnorm' : realXZHamNorm (Rz.toRealXZHam hwf') ≤
      (10 ^ 17 : ℝ) * (pauliHamNorm H + (G.terms.length : ℝ) + 1) ^ 9 := by
    rw [pauliHamNorm_toPauliXZHam G hwf]
    have hBR : ((B : ℕ) : ℝ) = ((sumAbs : ℕ) : ℝ) + (G.terms.length : ℝ) + 1 := by dsimp only [B]; push_cast; ring
    suffices hR : realXZHamNorm (Rz.toRealXZHam hwf') ≤ (10 ^ 17 : ℝ) * (B : ℝ) ^ 9 by
      simpa only [hBR] using hR
    have hB_pow : ∀ a b, a ≤ b → B ^ a ≤ B ^ b := fun a b hab => Nat.pow_le_pow_right hB_ge1 hab
    have hsum_le_B : sumAbs ≤ B := by dsimp only [B]; omega
    have hM_le_B : M ≤ B := by dsimp only [B]; omega
    have hP_eq : P = 4 * B := rfl
    have hs_eq : s = 2000000 * B ^ 3 := rfl
    have hP2s2 : P * P * s * s = 64000000000000 * B ^ 8 := by rw [hP_eq, hs_eq]; ring
    have hKsc_eq : K_sc = 16 * B ^ 2 := by dsimp only [K_sc, P]; ring
    have hkeep_abs : (keepI.map fun t => t.coeff.natAbs).sum ≤ sumAbs :=
      sublist_sum_natAbs_le (List.filter_sublist (l := G.terms) (p := fun t => decide (t.ops.length ≤ 1)))
    have hconstKeep_abs : ((keepI.map fun t : PauliXZTermInt => if t.ops.length = 0 then t.coeff else 0).sum).natAbs ≤ sumAbs := by
      have h1 : ∀ l : List PauliXZTermInt, ((l.map fun t : PauliXZTermInt => if t.ops.length = 0 then t.coeff else 0).sum).natAbs ≤
          (l.map fun t : PauliXZTermInt => t.coeff.natAbs).sum := by
        intro l; induction l with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have := Int.natAbs_add_le (if hd.ops.length = 0 then hd.coeff else 0) (tl.map fun t : PauliXZTermInt => if t.ops.length = 0 then t.coeff else 0).sum
          split_ifs at this ⊢ <;> omega
      exact le_trans (h1 keepI) hkeep_abs
    have ha_bd_all : ∀ k, k < M →
        let cAbs := (toSplitI[k]?.getD ⟨0, []⟩).coeff.natAbs
        let a := Nat.sqrt (cAbs * P * P)
        a * a ≤ 16 * B ^ 3 ∧ s * P * a ≤ 32000000 * B ^ 6 := fun k hk => by
      dsimp only
      have hcAbs_le : (toSplitI[k]?.getD ⟨0, []⟩).coeff.natAbs ≤ B := by
        have hmem : toSplitI[k]?.getD ⟨0, []⟩ ∈ G.terms := by
          rw [List.getElem?_eq_getElem hk]; exact hsplit_mem ⟨k, hk⟩
        exact le_trans (List.le_sum_of_mem (List.mem_map.mpr ⟨_, hmem, rfl⟩)) hsum_le_B
      exact med_norm_stage5_a B P s (toSplitI[k]?.getD ⟨0, []⟩).coeff.natAbs
        (Nat.sqrt ((toSplitI[k]?.getD ⟨0, []⟩).coeff.natAbs * P * P)) hB_ge1 hcAbs_le hP_eq hs_eq (Nat.sqrt_le _)
    have hsplitConst_bd : (((List.range M).map fun i =>
        ((P * P * s * s + Nat.sqrt ((toSplitI[i]?.getD ⟨0, []⟩).coeff.natAbs * P * P) *
          Nat.sqrt ((toSplitI[i]?.getD ⟨0, []⟩).coeff.natAbs * P * P) : ℕ) : ℤ)).sum).natAbs ≤
        M * (65000000000000 * B ^ 8) := by
      have hgen : ∀ n, n ≤ M → (((List.range n).map fun i =>
          ((P * P * s * s + Nat.sqrt ((toSplitI[i]?.getD ⟨0, []⟩).coeff.natAbs * P * P) *
            Nat.sqrt ((toSplitI[i]?.getD ⟨0, []⟩).coeff.natAbs * P * P) : ℕ) : ℤ)).sum).natAbs ≤
          n * (65000000000000 * B ^ 8) := by
        intro n; induction n with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          have h1 := Int.natAbs_add_le
            (((List.range k).map fun i =>
              ((P * P * s * s + Nat.sqrt ((toSplitI[i]?.getD ⟨0, []⟩).coeff.natAbs * P * P) *
                Nat.sqrt ((toSplitI[i]?.getD ⟨0, []⟩).coeff.natAbs * P * P) : ℕ) : ℤ)).sum)
            ((P * P * s * s + Nat.sqrt ((toSplitI[k]?.getD ⟨0, []⟩).coeff.natAbs * P * P) *
              Nat.sqrt ((toSplitI[k]?.getD ⟨0, []⟩).coeff.natAbs * P * P) : ℕ) : ℤ)
          have hih := ih (by omega)
          have ha2 := (ha_bd_all k (by omega)).1
          have hB38 := hB_pow 3 8 (by decide)
          have hB8_nn : 0 ≤ B ^ 8 := Nat.zero_le _
          rw [Int.natAbs_natCast] at h1
          have hstep_k : P * P * s * s +
              Nat.sqrt ((toSplitI[k]?.getD ⟨0, []⟩).coeff.natAbs * P * P) *
              Nat.sqrt ((toSplitI[k]?.getD ⟨0, []⟩).coeff.natAbs * P * P) ≤ 65000000000000 * B ^ 8 := by
            linarith only [ha2, hP2s2, hB38, hB8_nn]
          rw [Nat.add_mul, Nat.one_mul]
          exact le_trans h1 (Nat.add_le_add hih hstep_k)
      exact hgen M (le_refl M)
    have hconst_bd : |(Rz.toRealXZHam hwf').constShift| ≤ (66000000000000 : ℝ) * (B : ℝ) ^ 9 := by
      have hnat : Rz.constShift.natAbs ≤ 66000000000000 * B ^ 9 := by
        have hcs_eq : Rz.constShift = (K_sc : ℤ) * (keepI.map fun t : PauliXZTermInt => if t.ops.length = 0 then t.coeff else 0).sum +
            ((List.range M).map fun i =>
              ((P * P * s * s + Nat.sqrt ((toSplitI[i]?.getD ⟨0, []⟩).coeff.natAbs * P * P) *
                Nat.sqrt ((toSplitI[i]?.getD ⟨0, []⟩).coeff.natAbs * P * P) : ℕ) : ℤ)).sum := rfl
        rw [hcs_eq]
        have h1 := Int.natAbs_add_le ((K_sc : ℤ) * (keepI.map fun t : PauliXZTermInt => if t.ops.length = 0 then t.coeff else 0).sum)
          (((List.range M).map fun i =>
            ((P * P * s * s + Nat.sqrt ((toSplitI[i]?.getD ⟨0, []⟩).coeff.natAbs * P * P) *
              Nat.sqrt ((toSplitI[i]?.getD ⟨0, []⟩).coeff.natAbs * P * P) : ℕ) : ℤ)).sum)
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
        have h2 : K_sc * ((keepI.map fun t : PauliXZTermInt => if t.ops.length = 0 then t.coeff else 0).sum).natAbs ≤ 16 * B ^ 3 := by
          calc _ ≤ (16 * B ^ 2) * B := Nat.mul_le_mul hKsc_eq.le (le_trans hconstKeep_abs hsum_le_B)
            _ = 16 * B ^ 3 := by ring
        have h3 : M * (65000000000000 * B ^ 8) ≤ 65000000000000 * B ^ 9 := by
          calc _ ≤ B * (65000000000000 * B ^ 8) := Nat.mul_le_mul_right _ hM_le_B
            _ = 65000000000000 * B ^ 9 := by ring
        have hB39 := hB_pow 3 9 (by decide)
        have hB9_nn : 0 ≤ B ^ 9 := Nat.zero_le _
        have hsum12 := le_trans h1 (Nat.add_le_add h2 (le_trans hsplitConst_bd h3))
        linarith only [hsum12, hB39, hB9_nn]
      change |(Rz.constShift : ℝ)| ≤ _
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hR : ((Rz.constShift.natAbs : ℕ) : ℝ) ≤ ((66000000000000 * B ^ 9 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hR
    have hone_bd : ∑ q : Fin Rz.N, (|(Rz.toRealXZHam hwf').oneLocalX q| + |(Rz.toRealXZHam hwf').oneLocalZ q|) ≤
        (65000000000000 : ℝ) * (B : ℝ) ^ 9 := by
      have hsum_nat : (Rz.oneLocalX.map Int.natAbs).sum + (Rz.oneLocalZ.map Int.natAbs).sum ≤ 65000000000000 * B ^ 9 := by
        have hox_eq : Rz.oneLocalX = ((List.range G.N).map fun q => (K_sc : ℤ) * (keepI.map fun t => if t.ops = [(q, true)] then t.coeff else 0).sum) ++ List.replicate M 0 := rfl
        have hoz_eq : Rz.oneLocalZ = ((List.range G.N).map fun q => (K_sc : ℤ) * (keepI.map fun t => if t.ops = [(q, false)] then t.coeff else 0).sum) ++ List.replicate M (-((P * P * s * s : ℕ) : ℤ)) := rfl
        rw [hox_eq, hoz_eq]
        rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
        have hrep0 : ((List.replicate M (0 : ℤ)).map Int.natAbs).sum = 0 := by
          have hgen : ∀ n : ℕ, ((List.replicate n (0 : ℤ)).map Int.natAbs).sum = 0 := by
            intro n; induction n with | zero => simp | succ k ih => simp [List.replicate_succ, ih]
          exact hgen M
        have hrepZ : ((List.replicate M (-((P * P * s * s : ℕ) : ℤ))).map Int.natAbs).sum = M * (P * P * s * s) :=
          replicate_neg_natCast_natAbs_sum M (P * P * s * s)
        have h1loc : ∀ isX : Bool, (((List.range G.N).map fun q =>
            ((K_sc : ℤ) * (keepI.map fun t : PauliXZTermInt => if t.ops = [(q, isX)] then t.coeff else 0).sum)).map Int.natAbs).sum ≤
            K_sc * sumAbs := fun isX => by
          rw [List.map_map]
          have hpull : ∀ l : List ℕ, (l.map fun q =>
              ((K_sc : ℤ) * (keepI.map fun t : PauliXZTermInt => if t.ops = [(q, isX)] then t.coeff else 0).sum).natAbs).sum =
              K_sc * (l.map fun q => ((keepI.map fun t : PauliXZTermInt => if t.ops = [(q, isX)] then t.coeff else 0).sum).natAbs).sum := by
            intro l; induction l with
            | nil => simp
            | cons hd tl ih =>
              rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_add]
          change ((List.range G.N).map fun q =>
            ((K_sc : ℤ) * (keepI.map fun t : PauliXZTermInt => if t.ops = [(q, isX)] then t.coeff else 0).sum).natAbs).sum ≤ _
          rw [hpull]
          refine Nat.mul_le_mul_left K_sc (le_trans ?_ hkeep_abs)
          have hswap : ∀ l : List PauliXZTermInt,
              ((List.range G.N).map fun q => ((l.map fun t : PauliXZTermInt => if t.ops = [(q, isX)] then t.coeff else 0).sum).natAbs).sum ≤
              (l.map fun t : PauliXZTermInt => t.coeff.natAbs).sum := by
            intro l; induction l with
            | nil => simp
            | cons hd tl ih =>
              have htri_l : ∀ r : List ℕ,
                  (r.map fun q => ((if hd.ops = [(q, isX)] then hd.coeff else 0) +
                    (tl.map fun t : PauliXZTermInt => if t.ops = [(q, isX)] then t.coeff else 0).sum).natAbs).sum ≤
                  (r.map fun q => (if hd.ops = [(q, isX)] then hd.coeff.natAbs else 0)).sum +
                  (r.map fun q => ((tl.map fun t : PauliXZTermInt => if t.ops = [(q, isX)] then t.coeff else 0).sum).natAbs).sum := by
                intro r; induction r with
                | nil => simp
                | cons q0 r' ihr =>
                  simp only [List.map_cons, List.sum_cons]
                  have hle := Int.natAbs_add_le (if hd.ops = [(q0, isX)] then hd.coeff else 0)
                    (tl.map fun t : PauliXZTermInt => if t.ops = [(q0, isX)] then t.coeff else 0).sum
                  split_ifs at hle ⊢ <;> omega
              have huniq : ((List.range G.N).map fun q => if hd.ops = [(q, isX)] then hd.coeff.natAbs else 0).sum ≤ hd.coeff.natAbs := by
                have hgen : ∀ n, ((List.range n).map fun q => if hd.ops = [(q, isX)] then hd.coeff.natAbs else 0).sum ≤ hd.coeff.natAbs := by
                  intro n; induction n with
                  | zero => simp
                  | succ k ihk =>
                    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
                    by_cases heq : hd.ops = [(k, isX)]
                    · have h0 : ((List.range k).map fun q => if hd.ops = [(q, isX)] then hd.coeff.natAbs else 0).sum = 0 := by
                        refine List.sum_eq_zero fun x hx => ?_
                        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
                        simp only [List.mem_range] at hq
                        have hne : hd.ops ≠ [(q, isX)] := by rw [heq]; intro h; simp at h; omega
                        simp [hne]
                      rw [h0, zero_add, if_pos heq]
                    · rw [if_neg heq, add_zero]; exact ihk
                exact hgen G.N
              simp only [List.map_cons, List.sum_cons]
              have htr := htri_l (List.range G.N)
              linarith only [htr, huniq, ih]
          exact hswap keepI
        have hX := h1loc true
        have hZ := h1loc false
        have hKsum : K_sc * sumAbs ≤ 16 * B ^ 3 := by
          calc _ ≤ (16 * B ^ 2) * B := Nat.mul_le_mul hKsc_eq.le hsum_le_B
            _ = 16 * B ^ 3 := by ring
        have hMZ : M * (P * P * s * s) ≤ 64000000000000 * B ^ 9 := by
          calc _ ≤ B * (64000000000000 * B ^ 8) := Nat.mul_le_mul hM_le_B hP2s2.le
            _ = 64000000000000 * B ^ 9 := by ring
        have hB39 := hB_pow 3 9 (by decide)
        have hB9_nn : 0 ≤ B ^ 9 := Nat.zero_le _
        rw [hrep0, hrepZ]
        linarith only [hX, hZ, hKsum, hMZ, hB39, hB9_nn]
      have hsum_eq : ∑ q : Fin Rz.N, (|(Rz.toRealXZHam hwf').oneLocalX q| + |(Rz.toRealXZHam hwf').oneLocalZ q|) =
          ((Rz.oneLocalX.map Int.natAbs).sum + (Rz.oneLocalZ.map Int.natAbs).sum : ℕ) := by
        have hlist : ∀ (l : List ℤ) (hl : l.length = Rz.N),
            ∑ q : Fin Rz.N, |((l[q.val]'(by rw [hl]; exact q.isLt) : ℤ) : ℝ)| = (((l.map Int.natAbs).sum : ℕ) : ℝ) := fun l hl => by
          rw [← List.sum_ofFn]
          have hcast : ∀ a : List ℤ, (((a.map Int.natAbs).sum : ℕ) : ℝ) = (a.map fun z : ℤ => |(z : ℝ)|).sum := by
            intro a; induction a with
            | nil => simp
            | cons hd tl ih =>
              rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, ih,
                ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [hcast]; congr 1
          apply List.ext_getElem (by simp [hl]); intro i hi _; simp only [List.getElem_ofFn, List.getElem_map]
        rw [Finset.sum_add_distrib, Nat.cast_add]
        exact congrArg₂ (· + ·) (hlist Rz.oneLocalX hwf'.2.2.1) (hlist Rz.oneLocalZ hwf'.2.2.2.1)
      rw [hsum_eq]
      have hR : ((((Rz.oneLocalX.map Int.natAbs).sum + (Rz.oneLocalZ.map Int.natAbs).sum : ℕ) : ℝ)) ≤
          ((65000000000000 * B ^ 9 : ℕ) : ℝ) := Nat.cast_le.mpr hsum_nat
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hR
    have htwo_bd : ((Rz.toRealXZHam hwf').twoLocal.map fun t => |t.coeff|).sum +
        ((Rz.toRealXZHam hwf').twoLocal.length : ℝ) ≤ (1000000000 : ℝ) * (B : ℝ) ^ 9 := by
      have hsum_nat : (Rz.twoLocal.map fun e => e.2.2.2.2.natAbs).sum ≤ 64000000 * B ^ 7 := by
        have hgen : ∀ n, n ≤ M → (((List.range n).flatMap twoBody).map fun e => e.2.2.2.2.natAbs).sum ≤
            n * (64000000 * B ^ 6) := by
          intro n; induction n with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append, List.sum_append]
            have hih := ih (by omega)
            have hsPa := (ha_bd_all k (by omega)).2
            have hsgn1 : (if 0 ≤ (toSplitI[k]?.getD ⟨0, []⟩).coeff then (1 : ℤ) else -1).natAbs = 1 := by split_ifs <;> decide
            have hbody_k : ((twoBody k).map fun e => e.2.2.2.2.natAbs).sum ≤ 64000000 * B ^ 6 := by
              dsimp only [twoBody]
              rw [twoBody_natAbs_sum _ _ _ _ _ _ _ hsgn1]
              linarith only [hsPa]
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add hih hbody_k
        rw [hRz_two_eq]
        calc _ ≤ M * (64000000 * B ^ 6) := hgen M (le_refl M)
          _ ≤ B * (64000000 * B ^ 6) := Nat.mul_le_mul_right _ hM_le_B
          _ = 64000000 * B ^ 7 := by ring
      have hsum_eq : ((Rz.toRealXZHam hwf').twoLocal.map fun t => |t.coeff|).sum =
          (((Rz.twoLocal.map fun e => e.2.2.2.2.natAbs).sum : ℕ) : ℝ) := by
        dsimp only [RealXZInt.toRealXZHam]
        rw [List.map_map]
        have hcomp : Rz.twoLocal.attach.map (fun x : { e // e ∈ Rz.twoLocal } => |(x.1.2.2.2.2 : ℝ)|) =
            Rz.twoLocal.map fun e => ((e.2.2.2.2.natAbs : ℕ) : ℝ) := by
          have h1 : Rz.twoLocal.attach.map (fun x : { e // e ∈ Rz.twoLocal } => |(x.1.2.2.2.2 : ℝ)|) =
              Rz.twoLocal.attach.map (fun x : { e // e ∈ Rz.twoLocal } => ((x.1.2.2.2.2.natAbs : ℕ) : ℝ)) :=
            List.map_congr_left fun x _ => by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [h1]; simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
        change (Rz.twoLocal.attach.map (fun x : { e // e ∈ Rz.twoLocal } => |(x.1.2.2.2.2 : ℝ)|)).sum = _
        rw [hcomp]
        have hcast : ∀ l : List (ℕ × ℕ × Bool × Bool × ℤ),
            (l.map fun e => ((e.2.2.2.2.natAbs : ℕ) : ℝ)).sum = (((l.map fun e => e.2.2.2.2.natAbs).sum : ℕ) : ℝ) := by
          intro l; induction l with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
        exact hcast Rz.twoLocal
      have hlen_eq : (Rz.toRealXZHam hwf').twoLocal.length = Rz.twoLocal.length := by simp [RealXZInt.toRealXZHam]
      have hlen_le_B : Rz.twoLocal.length ≤ 2 * B := by dsimp only [B]; omega
      have hB19 := hB_pow 1 9 (by decide)
      have hB79 := hB_pow 7 9 (by decide)
      rw [hsum_eq, hlen_eq]
      have htot_nat : (Rz.twoLocal.map fun e => e.2.2.2.2.natAbs).sum + Rz.twoLocal.length ≤ 1000000000 * B ^ 9 := by
        simp only [pow_one] at hB19
        have hB9_nn : 0 ≤ B ^ 9 := Nat.zero_le _
        linarith only [hsum_nat, hlen_le_B, hB19, hB79, hB9_nn]
      have htotR : ((((Rz.twoLocal.map fun e => e.2.2.2.2.natAbs).sum + Rz.twoLocal.length : ℕ) : ℝ)) ≤
          ((1000000000 * B ^ 9 : ℕ) : ℝ) := Nat.cast_le.mpr htot_nat
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using htotR
    unfold realXZHamNorm
    have hB9_nn : (0 : ℝ) ≤ (B : ℝ) ^ 9 := by positivity
    have h1017 : (10 ^ 17 : ℝ) = 100000000000000000 := by norm_num
    rw [h1017]
    linarith only [hconst_bd, hone_bd, htwo_bd, hB9_nn]
  exact ⟨hwf', by change G.N + M ≤ G.N + G.terms.length; omega, htwo_len, hrad', hnorm'⟩

set_option maxHeartbeats 1200000 in
theorem pauli2ToRealXZStruct_spectral (D : ℕ) (G : GridPauliInt) (hwf : G.WellFormed)
    (h2 : ∀ t ∈ G.toPauliXZHam hwf, t.ops.length ≤ 2)
    (hwf' : (pauli2ToRealXZStruct D G).WellFormed) :
    let Rz := pauli2ToRealXZStruct D G
    let K_sc : ℤ := (4 * (((G.terms.map fun t => t.coeff.natAbs).sum + G.terms.length + 1 : ℕ) : ℤ)) ^ 2
    Rz.beta - Rz.alpha = K_sc * (G.beta - G.alpha - 2) ∧
    1 ≤ K_sc ∧
    Rz.alpha.natAbs ≤ K_sc.natAbs * (G.alpha.natAbs + 1) ∧
    Rz.beta.natAbs ≤ K_sc.natAbs * (G.beta.natAbs + 1) ∧
    (QMC.Reduction.groundEnergy (pauliXZHamMat (G.toPauliXZHam hwf)) ≤ (G.alpha : ℝ) →
      QMC.Reduction.groundEnergy (Rz.toRealXZHam hwf').toMatrix ≤ (Rz.alpha : ℝ)) ∧
    ((G.beta : ℝ) ≤ QMC.Reduction.groundEnergy (pauliXZHamMat (G.toPauliXZHam hwf)) →
      (Rz.beta : ℝ) ≤ QMC.Reduction.groundEnergy (Rz.toRealXZHam hwf').toMatrix) := by
  intro Rz
  let H := G.toPauliXZHam hwf
  let keepI := G.terms.filter fun t => decide (t.ops.length ≤ 1)
  let toSplitI := G.terms.filter fun t => decide (1 < t.ops.length)
  let M := toSplitI.length
  let sumAbs := (G.terms.map fun t => t.coeff.natAbs).sum
  let B := sumAbs + G.terms.length + 1
  let P := 4 * B
  let s := 2000000 * B ^ 3
  let K_sc : ℕ := P * P
  have hB_ge1 : 1 ≤ B := by dsimp only [B]; omega
  have hP_ge4 : 4 ≤ P := by dsimp only [P]; omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hKsc_pos : 0 < K_sc := by dsimp only [K_sc]; positivity
  have hKsc_posR : (0 : ℝ) < (K_sc : ℝ) := by exact_mod_cast hKsc_pos
  have hM_le : M ≤ G.terms.length := List.length_filter_le _ _
  let convOps : ∀ (ops : List (ℕ × Bool)), (∀ qp ∈ ops, qp.1 < G.N) → List (Fin G.N × PauliXZ) :=
    fun ops hlt => ops.attach.map fun ⟨qp, hqp⟩ => (⟨qp.1, hlt qp hqp⟩, if qp.2 then PauliXZ.X else PauliXZ.Z)
  have hconvOps_fst : ∀ ops hlt, ((convOps ops hlt).map Prod.fst).map Fin.val = ops.map Prod.fst := fun ops hlt => by
    dsimp only [convOps]; rw [List.map_map, List.map_map]
    change (ops.attach.map fun x => x.1.1) = ops.map Prod.fst
    rw [List.map_attach_eq_pmap]; simp [List.pmap_eq_map]
  have hconvOps_nd : ∀ ops hlt, (ops.map Prod.fst).Nodup → ((convOps ops hlt).map Prod.fst).Nodup := fun ops hlt hnd =>
    List.Nodup.of_map Fin.val (by rwa [hconvOps_fst])
  have hH_len : H.length = G.terms.length := by simp [H, GridPauliInt.toPauliXZHam]
  have hH_get : ∀ (k : ℕ) (hk : k < G.terms.length),
      (H[k]'(by rw [hH_len]; exact hk)).ops.length = (G.terms[k]'hk).ops.length := fun k hk => by
    simp only [H, GridPauliInt.toPauliXZHam, List.getElem_map, List.getElem_attach, List.length_map, List.length_attach]
  have h2I : ∀ t ∈ G.terms, t.ops.length ≤ 2 := by
    intro t ht; rcases List.mem_iff_getElem.mp ht with ⟨k, hk, rfl⟩
    have hb := h2 (H[k]'(by rw [hH_len]; exact hk)) (List.getElem_mem _); rwa [hH_get k hk] at hb
  have hsplit_mem : ∀ i : Fin M, (toSplitI[i.val]'i.isLt) ∈ G.terms := fun i =>
    (List.mem_filter.mp (List.getElem_mem i.isLt)).1
  have hsplit_len2 : ∀ i : Fin M, (toSplitI[i.val]'i.isLt).ops.length = 2 := fun i => by
    have hgt : 1 < (toSplitI[i.val]'i.isLt).ops.length := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2
    have hle := h2I _ (hsplit_mem i); omega
  have hsplit_wf : ∀ i : Fin M, (toSplitI[i.val]'i.isLt).ops.length ≤ 6 ∧
      ((toSplitI[i.val]'i.isLt).ops.map Prod.fst).Nodup ∧ ∀ qp ∈ (toSplitI[i.val]'i.isLt).ops, qp.1 < G.N :=
    fun i => hwf.2.2 _ (hsplit_mem i)
  have hqp01 : ∀ i : Fin M,
      let qp0 := (toSplitI[i.val]'i.isLt).ops[0]'(by rw [hsplit_len2 i]; omega)
      let qp1 := (toSplitI[i.val]'i.isLt).ops[1]'(by rw [hsplit_len2 i]; omega)
      (toSplitI[i.val]'i.isLt).ops = [qp0, qp1] ∧ qp0.1 < G.N ∧ qp1.1 < G.N ∧ qp0.1 ≠ qp1.1 := fun i => by
    have hnd := (hsplit_wf i).2.1
    have hlt := (hsplit_wf i).2.2
    rcases List.length_eq_two.mp (hsplit_len2 i) with ⟨a, b, hm⟩
    simp only [hm, List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at hnd
    have h0 : (toSplitI[i.val]'i.isLt).ops[0]'(by rw [hsplit_len2 i]; omega) = a := by simp [hm]
    have h1 : (toSplitI[i.val]'i.isLt).ops[1]'(by rw [hsplit_len2 i]; omega) = b := by simp [hm]
    dsimp only; rw [h0, h1]
    exact ⟨hm, hlt a (by simp [hm]), hlt b (by simp [hm]), hnd.1⟩
  let twoBody : ℕ → List (ℕ × ℕ × Bool × Bool × ℤ) := fun i =>
    let t := toSplitI[i]?.getD ⟨0, []⟩
    let cAbs := t.coeff.natAbs
    let sgn : ℤ := if 0 ≤ t.coeff then 1 else -1
    let a := Nat.sqrt (cAbs * P * P)
    let vmC : ℤ := (s * P * a : ℕ)
    let qp0 := t.ops[0]?.getD (0, false)
    let qp1 := t.ops[1]?.getD (0, false)
    [ (qp0.1, G.N + i, qp0.2, true, vmC),
      (qp1.1, G.N + i, qp1.2, true, -(sgn * vmC)) ]
  have hRz_two_eq : Rz.twoLocal = (List.range M).flatMap twoBody := rfl
  have hKsc_eqZ : ((K_sc : ℕ) : ℤ) = (4 * (((G.terms.map fun t => t.coeff.natAbs).sum + G.terms.length + 1 : ℕ) : ℤ)) ^ 2 := by
    dsimp only [K_sc, P, B, sumAbs]; push_cast; ring
  rw [← hKsc_eqZ]
  have hab_diff : Rz.beta - Rz.alpha = (K_sc : ℤ) * (G.beta - G.alpha - 2) := by
    change ((K_sc : ℤ) * G.beta - (K_sc : ℤ)) - ((K_sc : ℤ) * G.alpha + (K_sc : ℤ)) = _; ring
  have ha_abs : Rz.alpha.natAbs ≤ ((K_sc : ℤ).natAbs) * (G.alpha.natAbs + 1) := by
    change ((K_sc : ℤ) * G.alpha + (K_sc : ℤ)).natAbs ≤ _
    have h1 := Int.natAbs_add_le ((K_sc : ℤ) * G.alpha) (K_sc : ℤ)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    rw [Int.natAbs_natCast]; nlinarith only [h1]
  have hb_abs : Rz.beta.natAbs ≤ ((K_sc : ℤ).natAbs) * (G.beta.natAbs + 1) := by
    change ((K_sc : ℤ) * G.beta - (K_sc : ℤ)).natAbs ≤ _
    have h1 := Int.natAbs_sub_le ((K_sc : ℤ) * G.beta) (K_sc : ℤ)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    rw [Int.natAbs_natCast]; nlinarith only [h1]
  -- Mediator targets `gs : Fin M → MediatorTarget G.N` with `hasC = false`, `A = P_{q0}`, `B = P_{q1}`!
  let keepH : PauliXZHam G.N := keepI.attach.map fun ⟨t, ht⟩ =>
    { coeff := (t.coeff : ℝ)
      ops := convOps t.ops (hwf.2.2 t (List.mem_filter.mp ht).1).2.2
      nodup := hconvOps_nd _ _ (hwf.2.2 t (List.mem_filter.mp ht).1).2.1 }
  let qp0F : Fin M → Fin G.N × PauliXZ := fun i =>
    let qp := (toSplitI[i.val]'i.isLt).ops[0]'(by rw [hsplit_len2 i]; omega)
    (⟨qp.1, (hqp01 i).2.1⟩, if qp.2 then PauliXZ.X else PauliXZ.Z)
  let qp1F : Fin M → Fin G.N × PauliXZ := fun i =>
    let qp := (toSplitI[i.val]'i.isLt).ops[1]'(by rw [hsplit_len2 i]; omega)
    (⟨qp.1, (hqp01 i).2.2.1⟩, if qp.2 then PauliXZ.X else PauliXZ.Z)
  let aNat : Fin M → ℕ := fun i => Nat.sqrt ((toSplitI[i.val]'i.isLt).coeff.natAbs * P * P)
  let cApprox : Fin M → ℝ := fun i =>
    let sgn : ℝ := if 0 ≤ (toSplitI[i.val]'i.isLt).coeff then 1 else -1
    sgn * (((aNat i : ℝ) ^ 2) / (K_sc : ℝ))
  let gs : Fin M → MediatorTarget G.N := fun i =>
    { coeff := cApprox i
      hasC := false
      A := embedOp (singleEmb G.N (qp0F i).1) (pauliXZMat (qp0F i).2)
      B := embedOp (singleEmb G.N (qp1F i).1) (pauliXZMat (qp1F i).2)
      C := 1
      hA_herm := embedOp_isHermitian _ (QMC.Preconditions.Mediator.pauliXZMat_isHermitian _)
      hB_herm := embedOp_isHermitian _ (QMC.Preconditions.Mediator.pauliXZMat_isHermitian _)
      hC_herm := Matrix.isHermitian_one
      hA_sq := by rw [← embedOp_mul, pauliXZMat_sq, embedOp_one]
      hB_sq := by rw [← embedOp_mul, pauliXZMat_sq, embedOp_one]
      hC_sq := Matrix.one_mul 1
      hAB := embedOp_comm_disjoint _ _ (fun _ _ h => (hqp01 i).2.2.2 (by
        have hv := congrArg Fin.val h; simpa [singleEmb_apply, qp0F, qp1F] using hv)) _ _
      hAC := by simp
      hBC := by simp }
  have hsgn_match : ∀ i : Fin M, (0 ≤ cApprox i ↔ 0 ≤ (toSplitI[i.val]'i.isLt).coeff) := fun i => by
    dsimp only [cApprox]
    by_cases hc : 0 ≤ (toSplitI[i.val]'i.isLt).coeff
    · simp only [hc, ↓reduceIte, one_mul, iff_true]; positivity
    · simp only [hc, ↓reduceIte, neg_mul, one_mul, iff_false, not_le]
      have hcAbs_pos : 1 ≤ (toSplitI[i.val]'i.isLt).coeff.natAbs := by omega
      have ha_pos : 0 < aNat i :=
        Nat.sqrt_pos.mpr (Nat.mul_pos (Nat.mul_pos hcAbs_pos (by omega)) (by omega))
      have haR : (0 : ℝ) < (aNat i : ℝ) := by exact_mod_cast ha_pos
      have hpos_c : (0 : ℝ) < (aNat i : ℝ) ^ 2 / (K_sc : ℝ) := by positivity
      linarith only [hpos_c]
  have habs_cApprox : ∀ i : Fin M, |(gs i).coeff| = (aNat i : ℝ) ^ 2 / (K_sc : ℝ) := fun i => by
    dsimp only [gs, cApprox]; rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hKsc_posR.le)]
    by_cases hc : 0 ≤ (toSplitI[i.val]'i.isLt).coeff <;> simp only [hc, ↓reduceIte, abs_neg, abs_one, one_mul]
  have hmedAlpha_eq : ∀ i : Fin M, medAlpha (gs i) = (aNat i : ℝ) / (P : ℝ) := fun i => by
    unfold medAlpha; dsimp only [gs]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show |(cApprox i)| = (aNat i : ℝ) ^ 2 / (K_sc : ℝ) from habs_cApprox i]
    have heq : (aNat i : ℝ) ^ 2 / (K_sc : ℝ) = ((aNat i : ℝ) / (P : ℝ)) ^ 2 := by
      dsimp only [K_sc]; push_cast; field_simp [hP_pos.ne']
    rw [heq, Real.sqrt_sq (by positivity)]
  have hmedBeta_eq : ∀ i : Fin M, medBeta (gs i) =
      (if 0 ≤ (toSplitI[i.val]'i.isLt).coeff then (1 : ℝ) else -1) * ((aNat i : ℝ) / (P : ℝ)) := fun i => by
    unfold medBeta; rw [hmedAlpha_eq i]
    have hiff : (0 ≤ (gs i).coeff) ↔ (0 ≤ (toSplitI[i.val]'i.isLt).coeff) := hsgn_match i
    dsimp only [gs] at hiff ⊢
    by_cases hc : 0 ≤ (toSplitI[i.val]'i.isLt).coeff
    · simp [hc, hiff.mpr hc]
    · have hc' : ¬(0 ≤ cApprox i) := fun h => hc (hiff.mp h)
      simp [hc, hc']
  -- Exact matrix equality `(Rz.toRealXZHam hwf').toMatrix = (K_sc : ℂ) • H_sim`!
  let Δ_real : ℝ := (s : ℝ) ^ 2
  have hs_posR : (0 : ℝ) < (s : ℝ) := by dsimp only [s]; positivity
  have hsqrtΔ : Real.sqrt Δ_real = (s : ℝ) := Real.sqrt_sq hs_posR.le
  let H_sim : Matrix (Fin (2 ^ (G.N + M))) (Fin (2 ^ (G.N + M))) ℂ :=
    (Δ_real : ℂ) • parallelMedH0 gs + ((Real.sqrt Δ_real : ℝ) : ℂ) • parallelMedVm gs +
    parallelMedVe (pauliXZHamMat keepH) gs
  have hmat_eq : (Rz.toRealXZHam hwf').toMatrix = (K_sc : ℂ) • H_sim := by
    -- Express `pauliXZHamMat keepH` in 0-local + 1-local form!
    have hkeep_eq : pauliXZHamMat keepH =
        (((keepI.map fun t => if t.ops.length = 0 then t.coeff else 0).sum : ℤ) : ℂ) •
          (1 : Matrix (Fin (2 ^ G.N)) (Fin (2 ^ G.N)) ℂ) +
        ∑ q : Fin G.N,
          ((((keepI.map fun t => if t.ops = [(q.val, true)] then t.coeff else 0).sum : ℤ) : ℂ) •
            embedOp (singleEmb G.N q) matX2 +
           (((keepI.map fun t => if t.ops = [(q.val, false)] then t.coeff else 0).sum : ℤ) : ℂ) •
            embedOp (singleEmb G.N q) matZ2) := by
      have hgen : ∀ (l : List PauliXZTermInt) (hl : ∀ t ∈ l, t ∈ keepI),
          pauliXZHamMat (l.attach.map fun ⟨t, ht⟩ =>
            { coeff := (t.coeff : ℝ)
              ops := convOps t.ops (hwf.2.2 t (List.mem_filter.mp (hl t ht)).1).2.2
              nodup := hconvOps_nd _ _ (hwf.2.2 t (List.mem_filter.mp (hl t ht)).1).2.1 }) =
          (((l.map fun t => if t.ops.length = 0 then t.coeff else 0).sum : ℤ) : ℂ) •
            (1 : Matrix (Fin (2 ^ G.N)) (Fin (2 ^ G.N)) ℂ) +
          ∑ q : Fin G.N,
            ((((l.map fun t => if t.ops = [(q.val, true)] then t.coeff else 0).sum : ℤ) : ℂ) •
              embedOp (singleEmb G.N q) matX2 +
             (((l.map fun t => if t.ops = [(q.val, false)] then t.coeff else 0).sum : ℤ) : ℂ) •
              embedOp (singleEmb G.N q) matZ2) := by
        intro l; induction l with
        | nil => intro _; simp [pauliXZHamMat]
        | cons hd tl ih =>
          intro hl
          have hih := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
          have hmem := List.mem_filter.mp (hl hd (List.mem_cons_self ..))
          have hle1 : hd.ops.length ≤ 1 := of_decide_eq_true hmem.2
          have hwf_hd := hwf.2.2 hd hmem.1
          unfold pauliXZHamMat at hih ⊢
          simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map] at hih ⊢
          have htl_eq : tl.attach.map (PauliXZTerm.toMatrix ∘
              (fun x : { t // t ∈ hd :: tl } =>
                ({ coeff := (x.1.coeff : ℝ)
                   ops := convOps x.1.ops (hwf.2.2 x.1 (List.mem_filter.mp (hl x.1 x.2)).1).2.2
                   nodup := hconvOps_nd _ _ (hwf.2.2 x.1 (List.mem_filter.mp (hl x.1 x.2)).1).2.1 } : PauliXZTerm G.N)) ∘
              fun x : { t // t ∈ tl } => ⟨x.1, List.mem_cons_of_mem hd x.2⟩) =
              tl.attach.map (PauliXZTerm.toMatrix ∘ fun x : { t // t ∈ tl } =>
                ({ coeff := (x.1.coeff : ℝ)
                   ops := convOps x.1.ops (hwf.2.2 x.1 (List.mem_filter.mp (hl x.1 (List.mem_cons_of_mem hd x.2))).1).2.2
                   nodup := hconvOps_nd _ _ (hwf.2.2 x.1 (List.mem_filter.mp (hl x.1 (List.mem_cons_of_mem hd x.2))).1).2.1 } : PauliXZTerm G.N)) :=
            List.map_congr_left fun _ _ => rfl
          rw [htl_eq, hih]
          rcases hd with ⟨c0, ops0⟩
          dsimp only at hle1 hwf_hd ⊢
          match ops0 with
          | [] =>
            have h1 : ∀ q : Fin G.N, (if ([] : List (ℕ × Bool)) = [(q.val, true)] then c0 else 0) = 0 := by simp
            have h2 : ∀ q : Fin G.N, (if ([] : List (ℕ × Bool)) = [(q.val, false)] then c0 else 0) = 0 := by simp
            simp only [PauliXZTerm.toMatrix, convOps, List.attach_nil, List.map_nil, pauliOpsMat,
              List.length_nil, ↓reduceIte, h1, h2, zero_add, Int.cast_add, add_smul, Complex.ofReal_intCast]
            abel
          | [(q0, b0)] =>
            have hq0N : q0 < G.N := hwf_hd.2.2 (q0, b0) (by simp)
            let fq0 : Fin G.N := ⟨q0, hq0N⟩
            have h0 : (if [(q0, b0)].length = 0 then c0 else 0) = 0 := by simp
            simp only [PauliXZTerm.toMatrix, convOps, List.attach_cons, List.attach_nil, List.map_cons,
              List.map_nil, pauliOpsMat, Matrix.mul_one, h0, zero_add, Complex.ofReal_intCast]
            cases b0
            · have hsum_split :
                  ∑ q : Fin G.N,
                    ((((if [(q0, false)] = [(q.val, true)] then c0 else 0) +
                       (tl.map fun t => if t.ops = [(q.val, true)] then t.coeff else 0).sum : ℤ) : ℂ) •
                      embedOp (singleEmb G.N q) matX2 +
                     (((if [(q0, false)] = [(q.val, false)] then c0 else 0) +
                       (tl.map fun t => if t.ops = [(q.val, false)] then t.coeff else 0).sum : ℤ) : ℂ) •
                      embedOp (singleEmb G.N q) matZ2) =
                  (c0 : ℂ) • embedOp (singleEmb G.N fq0) matZ2 +
                  ∑ q : Fin G.N,
                    ((((tl.map fun t => if t.ops = [(q.val, true)] then t.coeff else 0).sum : ℤ) : ℂ) •
                      embedOp (singleEmb G.N q) matX2 +
                     (((tl.map fun t => if t.ops = [(q.val, false)] then t.coeff else 0).sum : ℤ) : ℂ) •
                      embedOp (singleEmb G.N q) matZ2) := by
                have hZ : ∑ q : Fin G.N, ((if [(q0, false)] = [(q.val, false)] then c0 else 0 : ℤ) : ℂ) •
                    embedOp (singleEmb G.N q) matZ2 = (c0 : ℂ) • embedOp (singleEmb G.N fq0) matZ2 := by
                  rw [Finset.sum_eq_single fq0]
                  · simp [fq0]
                  · intro q _ hq; have hne : q0 ≠ q.val := fun h => hq (Fin.ext h.symm); simp [hne]
                  · intro hm; exact (hm (Finset.mem_univ _)).elim
                rw [← hZ, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun q _ => ?_
                have hX0 : (if [(q0, false)] = [(q.val, true)] then c0 else 0) = 0 := by simp
                rw [hX0, zero_add, Int.cast_add, add_smul]; abel
              rw [hsum_split]; simp [pauliXZMat, fq0]; abel
            · have hsum_split :
                  ∑ q : Fin G.N,
                    ((((if [(q0, true)] = [(q.val, true)] then c0 else 0) +
                       (tl.map fun t => if t.ops = [(q.val, true)] then t.coeff else 0).sum : ℤ) : ℂ) •
                      embedOp (singleEmb G.N q) matX2 +
                     (((if [(q0, true)] = [(q.val, false)] then c0 else 0) +
                       (tl.map fun t => if t.ops = [(q.val, false)] then t.coeff else 0).sum : ℤ) : ℂ) •
                      embedOp (singleEmb G.N q) matZ2) =
                  (c0 : ℂ) • embedOp (singleEmb G.N fq0) matX2 +
                  ∑ q : Fin G.N,
                    ((((tl.map fun t => if t.ops = [(q.val, true)] then t.coeff else 0).sum : ℤ) : ℂ) •
                      embedOp (singleEmb G.N q) matX2 +
                     (((tl.map fun t => if t.ops = [(q.val, false)] then t.coeff else 0).sum : ℤ) : ℂ) •
                      embedOp (singleEmb G.N q) matZ2) := by
                have hX : ∑ q : Fin G.N, ((if [(q0, true)] = [(q.val, true)] then c0 else 0 : ℤ) : ℂ) •
                    embedOp (singleEmb G.N q) matX2 = (c0 : ℂ) • embedOp (singleEmb G.N fq0) matX2 := by
                  rw [Finset.sum_eq_single fq0]
                  · simp [fq0]
                  · intro q _ hq; have hne : q0 ≠ q.val := fun h => hq (Fin.ext h.symm); simp [hne]
                  · intro hm; exact (hm (Finset.mem_univ _)).elim
                rw [← hX, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun q _ => ?_
                have hZ0 : (if [(q0, true)] = [(q.val, false)] then c0 else 0) = 0 := by simp
                rw [hZ0, zero_add, Int.cast_add, add_smul]; abel
              rw [hsum_split]; simp [pauliXZMat, fq0]; abel
          | _ :: _ :: _ => simp at hle1
      exact hgen keepI (fun _ h => h)
    -- Split the `∑ q : Fin (G.N + M)` in `Rz.toRealXZHam.toMatrix` into original `Fin G.N` + mediators `Fin M`!
    unfold RealXZHam.toMatrix
    have hsplit_fin : ∀ f : Fin (G.N + M) → Matrix (Fin (2 ^ (G.N + M))) (Fin (2 ^ (G.N + M))) ℂ,
        ∑ q : Fin (G.N + M), f q = (∑ q : Fin G.N, f (origEmb G.N M q)) + ∑ i : Fin M, f (medIdx G.N M i) := fun f => by
      exact Fin.sum_univ_add (f := f) (a := G.N) (b := M)
    change ((Rz.toRealXZHam hwf').constShift : ℂ) • 1 +
      (∑ b : Fin (G.N + M), _) + _ = _
    rw [hsplit_fin]
    have horig_sum : ∑ q : Fin G.N,
        ((((Rz.toRealXZHam hwf').oneLocalX (origEmb G.N M q) : ℝ) : ℂ) • embedOp (singleEmb Rz.N (origEmb G.N M q)) matX2 +
         (((Rz.toRealXZHam hwf').oneLocalZ (origEmb G.N M q) : ℝ) : ℂ) • embedOp (singleEmb Rz.N (origEmb G.N M q)) matZ2) =
        (K_sc : ℂ) • embedOp (origEmb G.N M) (∑ q : Fin G.N,
          ((((keepI.map fun t => if t.ops = [(q.val, true)] then t.coeff else 0).sum : ℤ) : ℂ) • embedOp (singleEmb G.N q) matX2 +
           (((keepI.map fun t => if t.ops = [(q.val, false)] then t.coeff else 0).sum : ℤ) : ℂ) • embedOp (singleEmb G.N q) matZ2)) := by
      have hemb_sum : ∀ (ss : Finset (Fin G.N)) (f : Fin G.N → Matrix (Fin (2 ^ G.N)) (Fin (2 ^ G.N)) ℂ),
          embedOp (origEmb G.N M) (∑ q ∈ ss, f q) = ∑ q ∈ ss, embedOp (origEmb G.N M) (f q) := by
        intro ss f; classical
        induction ss using Finset.induction_on with
        | empty => simp [embedOp_zero]
        | insert a ss ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, embedOp_add, ih]
      rw [hemb_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hox_q : ((Rz.toRealXZHam hwf').oneLocalX (origEmb G.N M q) : ℝ) =
          (((K_sc : ℤ) * (keepI.map fun t => if t.ops = [(q.val, true)] then t.coeff else 0).sum : ℤ) : ℝ) := by
        have hqN : (origEmb G.N M q).val < ((List.range G.N).map fun q => (K_sc : ℤ) * (keepI.map fun t => if t.ops = [(q, true)] then t.coeff else 0).sum).length := by
          simp [origEmb_val]
        change ((((((List.range G.N).map fun q => (K_sc : ℤ) * (keepI.map fun t => if t.ops = [(q, true)] then t.coeff else 0).sum) ++ List.replicate M 0)[(origEmb G.N M q).val]'_) : ℤ) : ℝ) = _
        rw [List.getElem_append_left hqN]; simp [origEmb_val]
      have hoz_q : ((Rz.toRealXZHam hwf').oneLocalZ (origEmb G.N M q) : ℝ) =
          (((K_sc : ℤ) * (keepI.map fun t => if t.ops = [(q.val, false)] then t.coeff else 0).sum : ℤ) : ℝ) := by
        have hqN : (origEmb G.N M q).val < ((List.range G.N).map fun q => (K_sc : ℤ) * (keepI.map fun t => if t.ops = [(q, false)] then t.coeff else 0).sum).length := by
          simp [origEmb_val]
        change ((((((List.range G.N).map fun q => (K_sc : ℤ) * (keepI.map fun t => if t.ops = [(q, false)] then t.coeff else 0).sum) ++ List.replicate M (-((P * P * s * s : ℕ) : ℤ)))[(origEmb G.N M q).val]'_) : ℤ) : ℝ) = _
        rw [List.getElem_append_left hqN]; simp [origEmb_val]
      rw [hox_q, hoz_q]
      have hX_emb : embedOp (origEmb G.N M) (embedOp (singleEmb G.N q) matX2) =
          embedOp (singleEmb (G.N + M) (origEmb G.N M q)) matX2 :=
        embedOp_origEmb_singleEmb q PauliXZ.X
      have hZ_emb : embedOp (origEmb G.N M) (embedOp (singleEmb G.N q) matZ2) =
          embedOp (singleEmb (G.N + M) (origEmb G.N M q)) matZ2 :=
        embedOp_origEmb_singleEmb q PauliXZ.Z
      simp only [embedOp_add, embedOp_smul, hX_emb, hZ_emb, smul_add, smul_smul,
        Int.cast_mul, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_intCast]
      rfl
    have hmed_sum : ∑ i : Fin M,
        ((((Rz.toRealXZHam hwf').oneLocalX (medIdx G.N M i) : ℝ) : ℂ) • embedOp (singleEmb Rz.N (medIdx G.N M i)) matX2 +
         (((Rz.toRealXZHam hwf').oneLocalZ (medIdx G.N M i) : ℝ) : ℂ) • embedOp (singleEmb Rz.N (medIdx G.N M i)) matZ2) =
        ∑ i : Fin M, ((-((P * P * s * s : ℕ) : ℂ)) • embedOp (singleEmb (G.N + M) (medIdx G.N M i)) matZ2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hox_i : ((Rz.toRealXZHam hwf').oneLocalX (medIdx G.N M i) : ℝ) = 0 := by
        have hge : ((List.range G.N).map fun q => (K_sc : ℤ) * (keepI.map fun t => if t.ops = [(q, true)] then t.coeff else 0).sum).length ≤ (medIdx G.N M i).val := by
          simp [medIdx_val]
        change ((((((List.range G.N).map fun q => (K_sc : ℤ) * (keepI.map fun t => if t.ops = [(q, true)] then t.coeff else 0).sum) ++ List.replicate M 0)[(medIdx G.N M i).val]'_) : ℤ) : ℝ) = 0
        rw [List.getElem_append_right hge]; simp [medIdx_val]
      have hoz_i : ((Rz.toRealXZHam hwf').oneLocalZ (medIdx G.N M i) : ℝ) = -((P * P * s * s : ℕ) : ℝ) := by
        have hge : ((List.range G.N).map fun q => (K_sc : ℤ) * (keepI.map fun t => if t.ops = [(q, false)] then t.coeff else 0).sum).length ≤ (medIdx G.N M i).val := by
          simp [medIdx_val]
        change ((((((List.range G.N).map fun q => (K_sc : ℤ) * (keepI.map fun t => if t.ops = [(q, false)] then t.coeff else 0).sum) ++ List.replicate M (-((P * P * s * s : ℕ) : ℤ)))[(medIdx G.N M i).val]'_) : ℤ) : ℝ) = _
        rw [List.getElem_append_right hge]; simp [medIdx_val]
      rw [hox_i, hoz_i]
      simp only [Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_neg, Complex.ofReal_natCast]
      rfl
    have htwo_sum : ((Rz.toRealXZHam hwf').twoLocal.map fun t =>
        (t.coeff : ℂ) • (embedOp (singleEmb Rz.N t.u) (pauliXZMat t.p₁) *
                         embedOp (singleEmb Rz.N t.v) (pauliXZMat t.p₂))).sum =
        (K_sc : ℂ) • (((Real.sqrt Δ_real : ℝ) : ℂ) • parallelMedVm gs) := by
      have hconv_two : ∀ (l : List (ℕ × ℕ × Bool × Bool × ℤ)) (hl : ∀ e ∈ l, e.1 < e.2.1 ∧ e.2.1 < G.N + M),
          ((l.attach.map fun x : { e // e ∈ l } =>
            ({ u := ⟨x.1.1, Nat.lt_trans (hl x.1 x.2).1 (hl x.1 x.2).2⟩
               v := ⟨x.1.2.1, (hl x.1 x.2).2⟩
               huv := (hl x.1 x.2).1
               p₁ := if x.1.2.2.1 then PauliXZ.X else PauliXZ.Z
               p₂ := if x.1.2.2.2.1 then PauliXZ.X else PauliXZ.Z
               coeff := (x.1.2.2.2.2 : ℝ) } : TwoLocalXZTerm (G.N + M))).map fun t =>
            (t.coeff : ℂ) • (embedOp (singleEmb (G.N + M) t.u) (pauliXZMat t.p₁) *
                             embedOp (singleEmb (G.N + M) t.v) (pauliXZMat t.p₂))).sum =
          (l.map fun e => (e.2.2.2.2 : ℂ) •
            ((if h1 : e.1 < G.N + M then embedOp (singleEmb (G.N + M) ⟨e.1, h1⟩) (pauliXZMat (if e.2.2.1 then PauliXZ.X else PauliXZ.Z)) else 1) *
             (if h2 : e.2.1 < G.N + M then embedOp (singleEmb (G.N + M) ⟨e.2.1, h2⟩) (pauliXZMat (if e.2.2.2.1 then PauliXZ.X else PauliXZ.Z)) else 1))).sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons hd tl ih =>
          intro hl
          have hhd := hl hd (List.mem_cons_self ..)
          have hih := ih (fun e he => hl e (List.mem_cons_of_mem _ he))
          simp only [List.attach_cons, List.map_cons, List.sum_cons, Nat.lt_trans hhd.1 hhd.2, hhd.2, ↓reduceDIte,
            Complex.ofReal_intCast]
          congr 1
          rw [← hih]; congr 1
          rw [List.map_map, List.map_map, List.map_map]
          refine List.map_congr_left fun x _ => rfl
      have hlhs : ((Rz.toRealXZHam hwf').twoLocal.map fun t =>
          (t.coeff : ℂ) • (embedOp (singleEmb Rz.N t.u) (pauliXZMat t.p₁) *
                           embedOp (singleEmb Rz.N t.v) (pauliXZMat t.p₂))).sum =
          (Rz.twoLocal.map fun e => (e.2.2.2.2 : ℂ) •
            ((if h1 : e.1 < G.N + M then embedOp (singleEmb (G.N + M) ⟨e.1, h1⟩) (pauliXZMat (if e.2.2.1 then PauliXZ.X else PauliXZ.Z)) else 1) *
             (if h2 : e.2.1 < G.N + M then embedOp (singleEmb (G.N + M) ⟨e.2.1, h2⟩) (pauliXZMat (if e.2.2.2.1 then PauliXZ.X else PauliXZ.Z)) else 1))).sum :=
        hconv_two Rz.twoLocal hwf'.2.2.2.2.1
      rw [hlhs, hRz_two_eq]
      have hsum_range : ∀ (f : ℕ → List (ℕ × ℕ × Bool × Bool × ℤ))
          (g : (ℕ × ℕ × Bool × Bool × ℤ) → Matrix (Fin (2 ^ (G.N + M))) (Fin (2 ^ (G.N + M))) ℂ),
          (((List.range M).flatMap f).map g).sum = ∑ i : Fin M, ((f i.val).map g).sum := by
        intro f g
        have h1 : ∀ n, (((List.range n).flatMap f).map g).sum =
            ((List.range n).map fun i => ((f i).map g).sum).sum := by
          intro n; induction n with
          | zero => simp
          | succ k ih => simp [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih]
        rw [h1 M, ← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp); intro i hi _; simp [List.getElem_ofFn]
      rw [hsum_range twoBody]
      unfold parallelMedVm; rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [twoBody]
      have hget : toSplitI[i.val]?.getD ⟨0, []⟩ = (toSplitI[i.val]'i.isLt) := by rw [List.getElem?_eq_getElem i.isLt]; rfl
      have hq0 : (toSplitI[i.val]'i.isLt).ops[0]?.getD (0, false) = (toSplitI[i.val]'i.isLt).ops[0]'(by rw [hsplit_len2 i]; omega) := by
        rw [List.getElem?_eq_getElem (by rw [hsplit_len2 i]; omega)]; rfl
      have hq1 : (toSplitI[i.val]'i.isLt).ops[1]?.getD (0, false) = (toSplitI[i.val]'i.isLt).ops[1]'(by rw [hsplit_len2 i]; omega) := by
        rw [List.getElem?_eq_getElem (by rw [hsplit_len2 i]; omega)]; rfl
      have hlt0 : ((toSplitI[i.val]'i.isLt).ops[0]'(by rw [hsplit_len2 i]; omega)).1 < G.N + M := by have := (hqp01 i).2.1; omega
      have hlt1 : ((toSplitI[i.val]'i.isLt).ops[1]'(by rw [hsplit_len2 i]; omega)).1 < G.N + M := by have := (hqp01 i).2.2.1; omega
      have hltM : G.N + i.val < G.N + M := by omega
      have hcomm0 : embedOp (singleEmb (G.N + M) ⟨((toSplitI[i.val]'i.isLt).ops[0]'(by rw [hsplit_len2 i]; omega)).1, hlt0⟩)
            (pauliXZMat (qp0F i).2) * embedOp (singleEmb (G.N + M) (medIdx G.N M i)) matX2 =
          embedOp (singleEmb (G.N + M) (medIdx G.N M i)) matX2 *
            embedOp (origEmb G.N M) (embedOp (singleEmb G.N (qp0F i).1) (pauliXZMat (qp0F i).2)) := by
        rw [embedOp_origEmb_singleEmb]
        exact embedOp_comm_disjoint _ _ (fun _ _ h => by
          have hv := congrArg Fin.val h; simp [singleEmb_apply, medIdx_val, qp0F] at hv; have := (hqp01 i).2.1; omega) _ _
      have hcomm1 : embedOp (singleEmb (G.N + M) ⟨((toSplitI[i.val]'i.isLt).ops[1]'(by rw [hsplit_len2 i]; omega)).1, hlt1⟩)
            (pauliXZMat (qp1F i).2) * embedOp (singleEmb (G.N + M) (medIdx G.N M i)) matX2 =
          embedOp (singleEmb (G.N + M) (medIdx G.N M i)) matX2 *
            embedOp (origEmb G.N M) (embedOp (singleEmb G.N (qp1F i).1) (pauliXZMat (qp1F i).2)) := by
        rw [embedOp_origEmb_singleEmb]
        exact embedOp_comm_disjoint _ _ (fun _ _ h => by
          have hv := congrArg Fin.val h; simp [singleEmb_apply, medIdx_val, qp1F] at hv; have := (hqp01 i).2.2.1; omega) _ _
      have hma := hmedAlpha_eq i
      have hmb := hmedBeta_eq i
      have hP_neC : (P : ℂ) ≠ 0 := by exact_mod_cast hP_pos.ne'
      have hKsc_eqC : (K_sc : ℂ) = (P : ℂ) * (P : ℂ) := by simp [K_sc]
      simp only [hget, hq0, hq1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hlt0, hlt1, hltM, ↓reduceDIte, pauliXZMat, hsqrtΔ, hma, hmb]
      change (((s * P * aNat i : ℕ) : ℂ) •
          (embedOp (singleEmb (G.N + M) ⟨((toSplitI[i.val]'i.isLt).ops[0]'(by rw [hsplit_len2 i]; omega)).1, hlt0⟩)
            (pauliXZMat (qp0F i).2) * embedOp (singleEmb (G.N + M) (medIdx G.N M i)) matX2) +
          ((-((if 0 ≤ (toSplitI[i.val]'i.isLt).coeff then (1 : ℤ) else -1) * ((s * P * aNat i : ℕ) : ℤ)) : ℤ) : ℂ) •
          (embedOp (singleEmb (G.N + M) ⟨((toSplitI[i.val]'i.isLt).ops[1]'(by rw [hsplit_len2 i]; omega)).1, hlt1⟩)
            (pauliXZMat (qp1F i).2) * embedOp (singleEmb (G.N + M) (medIdx G.N M i)) matX2)) = _
      rw [hcomm0, hcomm1]
      dsimp only [gs]
      rw [mul_sub, Matrix.mul_smul, Matrix.mul_smul, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
      have hc0 : ((s * P * aNat i : ℕ) : ℂ) = (K_sc : ℂ) * (((s : ℝ) : ℂ) * (((aNat i : ℝ) / (P : ℝ) : ℝ) : ℂ)) := by
        rw [hKsc_eqC]; push_cast; exact med_scalar_2_vmA (P : ℂ) (s : ℂ) (aNat i : ℂ) hP_neC
      have hc1 : (((if 0 ≤ (toSplitI[i.val]'i.isLt).coeff then (1 : ℤ) else -1) * ((s * P * aNat i : ℕ) : ℤ) : ℤ) : ℂ) =
          (K_sc : ℂ) * (((s : ℝ) : ℂ) * ((((if 0 ≤ (toSplitI[i.val]'i.isLt).coeff then (1 : ℝ) else -1) * ((aNat i : ℝ) / (P : ℝ)) : ℝ)) : ℂ)) := by
        rw [hKsc_eqC]
        by_cases hcs : 0 ≤ (toSplitI[i.val]'i.isLt).coeff <;> (simp only [hcs, ↓reduceIte]; push_cast)
        · exact med_scalar_2_vmB_pos (P : ℂ) (s : ℂ) (aNat i : ℂ) hP_neC
        · exact med_scalar_2_vmB_neg (P : ℂ) (s : ℂ) (aNat i : ℂ) hP_neC
      rw [Int.cast_neg, hc0, hc1]
      simp only [neg_smul, sub_eq_add_neg, mul_assoc]
    have hconst_sum : ((Rz.toRealXZHam hwf').constShift : ℂ) • (1 : Matrix (Fin (2 ^ (G.N + M))) (Fin (2 ^ (G.N + M))) ℂ) =
        (K_sc : ℂ) • ((((keepI.map fun t => if t.ops.length = 0 then t.coeff else 0).sum : ℤ) : ℂ) • (1 : Matrix (Fin (2 ^ (G.N + M))) (Fin (2 ^ (G.N + M))) ℂ)) +
        ∑ i : Fin M, (((P * P * s * s : ℕ) : ℂ) • (1 : Matrix (Fin (2 ^ (G.N + M))) (Fin (2 ^ (G.N + M))) ℂ) +
                      ((aNat i * aNat i : ℕ) : ℂ) • (1 : Matrix (Fin (2 ^ (G.N + M))) (Fin (2 ^ (G.N + M))) ℂ)) := by
      have hcs_eq : Rz.constShift = (K_sc : ℤ) * (keepI.map fun t => if t.ops.length = 0 then t.coeff else 0).sum +
          ((List.range M).map fun i =>
            ((P * P * s * s + Nat.sqrt ((toSplitI[i]?.getD ⟨0, []⟩).coeff.natAbs * P * P) *
              Nat.sqrt ((toSplitI[i]?.getD ⟨0, []⟩).coeff.natAbs * P * P) : ℕ) : ℤ)).sum := rfl
      have hsc_sum : ((((List.range M).map fun i =>
          ((P * P * s * s + Nat.sqrt ((toSplitI[i]?.getD ⟨0, []⟩).coeff.natAbs * P * P) *
            Nat.sqrt ((toSplitI[i]?.getD ⟨0, []⟩).coeff.natAbs * P * P) : ℕ) : ℤ)).sum : ℤ) : ℂ) =
          ∑ i : Fin M, (((P * P * s * s : ℕ) : ℂ) + ((aNat i * aNat i : ℕ) : ℂ)) := by
        rw [← List.sum_ofFn]
        have h1 : ∀ l : List ℤ, ((l.sum : ℤ) : ℂ) = (l.map fun z : ℤ => (z : ℂ)).sum := by
          intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]
        rw [h1, List.map_map]; congr 1
        apply List.ext_getElem (by simp); intro i hi _
        have hiM : i < M := by simpa using hi
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply,
          List.getElem?_eq_getElem hiM, Option.getD_some, aNat, Nat.cast_add, Int.cast_add, Int.cast_natCast]
      change (((Rz.constShift : ℤ) : ℝ) : ℂ) • _ = _
      rw [Complex.ofReal_intCast, hcs_eq, Int.cast_add, Int.cast_mul, Int.cast_natCast, hsc_sum,
        add_smul, smul_smul, Finset.sum_smul]
      congr 1; refine Finset.sum_congr rfl fun i _ => by rw [add_smul]
    have hH0_eq : (K_sc : ℂ) • ((Δ_real : ℂ) • parallelMedH0 gs) =
        ∑ i : Fin M, (((P * P * s * s : ℕ) : ℂ) • (1 : Matrix (Fin (2 ^ (G.N + M))) (Fin (2 ^ (G.N + M))) ℂ) +
          (-((P * P * s * s : ℕ) : ℂ)) • embedOp (singleEmb (G.N + M) (medIdx G.N M i)) matZ2) := by
      unfold parallelMedH0; rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hP1 : embedOp (singleEmb (G.N + M) (medIdx G.N M i)) matP1 =
          ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin (2 ^ (G.N + M))) (Fin (2 ^ (G.N + M))) ℂ) -
            embedOp (singleEmb (G.N + M) (medIdx G.N M i)) matZ2) := by
        rw [matP1_eq_half_sub, embedOp_smul, embedOp_sub, embedOp_one]
      simp only [gs, Bool.false_eq_true, ↓reduceIte, add_zero, hP1, Matrix.mul_smul, Matrix.mul_one,
        smul_sub, smul_smul]
      have hc : (K_sc : ℂ) * ((Δ_real : ℂ) * (2 * (2 : ℂ)⁻¹)) = ((P * P * s * s : ℕ) : ℂ) := by
        simp only [K_sc, Δ_real]; push_cast
        exact (fun (p s' : ℂ) => by ring : ∀ p s' : ℂ, p * p * (s' ^ 2 * (2 * 2⁻¹)) = p * p * s' * s') (P : ℂ) (s : ℂ)
      rw [hc, sub_eq_add_neg, neg_smul]
    have hCancel_eq : (K_sc : ℂ) • embedOp (origEmb G.N M) (parallelMedCancel gs) =
        ∑ i : Fin M, ((aNat i * aNat i : ℕ) : ℂ) • (1 : Matrix (Fin (2 ^ (G.N + M))) (Fin (2 ^ (G.N + M))) ℂ) := by
      unfold parallelMedCancel
      have hemb_sum : ∀ (ss : Finset (Fin M)) (f : Fin M → Matrix (Fin (2 ^ G.N)) (Fin (2 ^ G.N)) ℂ),
          embedOp (origEmb G.N M) (∑ i ∈ ss, f i) = ∑ i ∈ ss, embedOp (origEmb G.N M) (f i) := by
        intro ss f; classical
        induction ss using Finset.induction_on with
        | empty => simp [embedOp_zero]
        | insert a ss ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, embedOp_add, ih]
      rw [hemb_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have habs := habs_cApprox i
      have hK_ne : (K_sc : ℂ) ≠ 0 := by exact_mod_cast hKsc_pos.ne'
      simp only [gs, Bool.false_eq_true, ↓reduceIte, embedOp_smul, embedOp_one, smul_smul]
      rw [show |(cApprox i)| = (aNat i : ℝ) ^ 2 / (K_sc : ℝ) from habs]
      congr 1; push_cast; exact med_scalar_2_c1 (K_sc : ℂ) (aNat i : ℂ) hK_ne
    rw [hconst_sum, horig_sum, hmed_sum, htwo_sum]
    dsimp only [H_sim, parallelMedVe]
    rw [smul_add, smul_add, embedOp_add, smul_add, hkeep_eq, embedOp_add, embedOp_smul, embedOp_one, smul_add,
      hH0_eq, hCancel_eq]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    exact (fun (cK h0I cA oS h0Z vm : Matrix (Fin (2 ^ (G.N + M))) (Fin (2 ^ (G.N + M))) ℂ) => by abel :
      ∀ cK h0I cA oS h0Z vm : Matrix (Fin (2 ^ (G.N + M))) (Fin (2 ^ (G.N + M))) ℂ,
        cK + (h0I + cA) + (oS + h0Z) + vm = (h0I + h0Z) + vm + (cK + oS + cA)) _ _ _ _ _ _
  -- BDL error `≤ 1/2`:
  let H_approx : Matrix (Fin (2 ^ G.N)) (Fin (2 ^ G.N)) ℂ := pauliXZHamMat keepH + ∑ i : Fin M, (gs i).targetOp
  have hbdl_half : |QMC.Reduction.groundEnergy H_sim - QMC.Reduction.groundEnergy H_approx| ≤ 1 / 2 := by
    have hK_keep_le : (keepH.map fun t => |t.coeff|).sum ≤ (sumAbs : ℝ) := by
      have h1 : ∀ l : List PauliXZTermInt, (hl : ∀ t ∈ l, t ∈ keepI) →
          ((l.attach.map fun ⟨t, ht⟩ =>
            ({ coeff := (t.coeff : ℝ)
               ops := convOps t.ops (hwf.2.2 t (List.mem_filter.mp (hl t ht)).1).2.2
               nodup := hconvOps_nd _ _ (hwf.2.2 t (List.mem_filter.mp (hl t ht)).1).2.1 } : PauliXZTerm G.N)).map fun t => |t.coeff|).sum =
          (((l.map fun t => t.coeff.natAbs).sum : ℕ) : ℝ) := by
        intro l; induction l with
        | nil => intro _; simp
        | cons hd tl ih =>
          intro hl; simp only [List.attach_cons, List.map_cons, List.sum_cons]
          have habs_hd : |(hd.coeff : ℝ)| = ((hd.coeff.natAbs : ℕ) : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          have htl := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
          simp only [List.map_map] at htl ⊢
          have htl_eq : tl.attach.map ((fun t : PauliXZTerm G.N => |t.coeff|) ∘
              (fun x : { t // t ∈ hd :: tl } =>
                ({ coeff := (x.1.coeff : ℝ)
                   ops := convOps x.1.ops (hwf.2.2 x.1 (List.mem_filter.mp (hl x.1 x.2)).1).2.2
                   nodup := hconvOps_nd _ _ (hwf.2.2 x.1 (List.mem_filter.mp (hl x.1 x.2)).1).2.1 } : PauliXZTerm G.N)) ∘
              fun x : { t // t ∈ tl } => ⟨x.1, List.mem_cons_of_mem hd x.2⟩) =
              tl.attach.map ((fun t : PauliXZTerm G.N => |t.coeff|) ∘ fun x : { t // t ∈ tl } =>
                ({ coeff := (x.1.coeff : ℝ)
                   ops := convOps x.1.ops (hwf.2.2 x.1 (List.mem_filter.mp (hl x.1 (List.mem_cons_of_mem hd x.2))).1).2.2
                   nodup := hconvOps_nd _ _ (hwf.2.2 x.1 (List.mem_filter.mp (hl x.1 (List.mem_cons_of_mem hd x.2))).1).2.1 } : PauliXZTerm G.N)) :=
            List.map_congr_left fun _ _ => rfl
          rw [habs_hd, htl_eq, htl]; push_cast; ring
      rw [h1 keepI (fun _ h => h)]
      have hsub : (keepI.map fun t => t.coeff.natAbs).sum ≤ sumAbs :=
        sublist_sum_natAbs_le (List.filter_sublist (l := G.terms) (p := fun t => decide (t.ops.length ≤ 1)))
      exact Nat.cast_le.mpr hsub
    have htoSplit_sum : ∑ i : Fin M, ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) ≤ (sumAbs : ℝ) := by
      have hsum : ∑ i : Fin M, ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) = (((toSplitI.map fun t => t.coeff.natAbs).sum : ℕ) : ℝ) := by
        rw [← List.sum_ofFn]; norm_cast; congr 1
        apply List.ext_getElem (by simp [M]); intro i hi _; simp [List.getElem_ofFn]
      rw [hsum]
      have hsub : (toSplitI.map fun t => t.coeff.natAbs).sum ≤ sumAbs :=
        sublist_sum_natAbs_le (List.filter_sublist (l := G.terms) (p := fun t => decide (1 < t.ops.length)))
      exact Nat.cast_le.mpr hsub
    have hΛ_le : (keepH.map fun t => |t.coeff|).sum +
        ∑ i : Fin M, (5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)|) + 1 ≤ 10 * (B : ℝ) := by
      have hterm_le : ∀ i : Fin M,
          5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)| ≤ 9 * ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) + 2 := fun i => by
        have hc_le : |(gs i).coeff| ≤ ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) := by
          rw [habs_cApprox i, div_le_iff₀ hKsc_posR]
          have hsq : aNat i * aNat i ≤ K_sc * (toSplitI[i.val]'i.isLt).coeff.natAbs := by
            calc Nat.sqrt ((toSplitI[i.val]'i.isLt).coeff.natAbs * P * P) * Nat.sqrt ((toSplitI[i.val]'i.isLt).coeff.natAbs * P * P)
                ≤ (toSplitI[i.val]'i.isLt).coeff.natAbs * P * P := Nat.sqrt_le _
              _ = P * P * (toSplitI[i.val]'i.isLt).coeff.natAbs := by ring
          have hsqR : (aNat i : ℝ) ^ 2 ≤ ((K_sc : ℝ)) * ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) := by
            have h1 : ((aNat i * aNat i : ℕ) : ℝ) ≤ ((K_sc * (toSplitI[i.val]'i.isLt).coeff.natAbs : ℕ) : ℝ) := by exact_mod_cast hsq
            push_cast at h1; linarith only [h1]
          linarith only [hsqR]
        have hα_le : |medAlpha (gs i)| ≤ 2 * |(gs i).coeff| + 1 := by
          unfold medAlpha; dsimp only [gs]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          have hnn := abs_nonneg (cApprox i)
          have hsq : (Real.sqrt |(cApprox i)|) ^ 2 ≤ (2 * |(cApprox i)| + 1) ^ 2 := by
            rw [Real.sq_sqrt hnn]; nlinarith only [hnn]
          nlinarith only [hsq, Real.sqrt_nonneg |(cApprox i)|, hnn]
        have hβ_eq : |medBeta (gs i)| = |medAlpha (gs i)| := by unfold medBeta; split_ifs <;> simp [abs_mul]
        linarith only [hc_le, hα_le, hβ_eq]
      have hsum_bd : ∑ i : Fin M, (5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)|) ≤
          9 * (sumAbs : ℝ) + 2 * (M : ℝ) := by
        calc _ ≤ ∑ i : Fin M, (9 * ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) + 2) := Finset.sum_le_sum fun i _ => hterm_le i
          _ = 9 * (∑ i : Fin M, ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ)) + 2 * (M : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
          _ ≤ 9 * (sumAbs : ℝ) + 2 * (M : ℝ) := by linarith only [htoSplit_sum]
      have hM_le_T : (M : ℝ) ≤ (G.terms.length : ℝ) := by exact_mod_cast hM_le
      have hBR : (B : ℝ) = (sumAbs : ℝ) + (G.terms.length : ℝ) + 1 := by dsimp only [B]; push_cast; ring
      linarith only [hK_keep_le, hsum_bd, hM_le_T, hBR]
    have hS_ge : 16 * ((keepH.map fun t => |t.coeff|).sum +
        ∑ i : Fin M, (5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)|) + 1) +
      (75 * ((keepH.map fun t => |t.coeff|).sum +
        ∑ i : Fin M, (5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)|) + 1) ^ 2 +
       624 * ((keepH.map fun t => |t.coeff|).sum +
        ∑ i : Fin M, (5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)|) + 1) ^ 3) / (1 / 2) +
      4 * ((keepH.map fun t => |t.coeff|).sum +
        ∑ i : Fin M, (5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)|) + 1) + 2 ≤ (s : ℝ) := by
      set Λ0 := (keepH.map fun t => |t.coeff|).sum +
        ∑ i : Fin M, (5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)|) + 1
      have hΛ0_nn : 0 ≤ Λ0 := by
        have h1 : 0 ≤ (keepH.map fun t => |t.coeff|).sum := pauliHamNorm_nonneg keepH
        have h2 : 0 ≤ ∑ i : Fin M, (5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)|) :=
          Finset.sum_nonneg fun i _ => by positivity
        dsimp only [Λ0]; linarith only [h1, h2]
      have hΛ0_le : Λ0 ≤ 10 * (B : ℝ) := hΛ_le
      have hB1R : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge1
      have hΛ2 : Λ0 ^ 2 ≤ (10 * (B : ℝ)) ^ 2 := by nlinarith only [hΛ0_le, hΛ0_nn]
      have hΛ3 : Λ0 ^ 3 ≤ (10 * (B : ℝ)) ^ 3 := by nlinarith only [hΛ0_le, hΛ0_nn, hΛ2, hB1R]
      have hs_val : (s : ℝ) = 2000000 * (B : ℝ) ^ 3 := by dsimp only [s]; push_cast; ring
      have hB_le2 : (B : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith only [hB1R]
      have hB2_le3 : (B : ℝ) ^ 2 ≤ (B : ℝ) ^ 3 := by nlinarith only [hB1R, hB_le2]
      have hB_le3 : (B : ℝ) ≤ (B : ℝ) ^ 3 := le_trans hB_le2 hB2_le3
      linarith only [hΛ0_le, hΛ2, hΛ3, hs_val, hB_le3, hB2_le3, hB1R]
    exact parallel_mediator_groundEnergy_of_le (pauliXZHamMat_isHermitian keepH) (pauliXZHamMat_opNormBound keepH) gs (by norm_num) hS_ge
  -- Weyl error `≤ 1/2`:
  have hweyl_half : |QMC.Reduction.groundEnergy H_approx - QMC.Reduction.groundEnergy (pauliXZHamMat H)| ≤ 1 / 2 := by
    have hH_decomp : pauliXZHamMat H = pauliXZHamMat keepH +
        ∑ i : Fin M, (((toSplitI[i.val]'i.isLt).coeff : ℝ) : ℂ) • ((gs i).A * (gs i).B) := by
      let termMatG : PauliXZTermInt → Matrix (Fin (2 ^ G.N)) (Fin (2 ^ G.N)) ℂ := fun t =>
        (t.coeff : ℂ) • (t.ops.map fun qp =>
          if hq : qp.1 < G.N then embedOp (singleEmb G.N ⟨qp.1, hq⟩) (pauliXZMat (if qp.2 then PauliXZ.X else PauliXZ.Z)) else 1).prod
      have hconv_list : ∀ (l : List PauliXZTermInt) (hl : ∀ t ∈ l, t ∈ G.terms),
          pauliXZHamMat (l.attach.map fun ⟨t, ht⟩ =>
            { coeff := (t.coeff : ℝ), ops := convOps t.ops (hwf.2.2 t (hl t ht)).2.2,
              nodup := hconvOps_nd _ _ (hwf.2.2 t (hl t ht)).2.1 }) =
          (l.map termMatG).sum := by
        intro l hl
        unfold pauliXZHamMat
        rw [List.map_map]
        have heq : l.attach.map (PauliXZTerm.toMatrix ∘ fun x : { t // t ∈ l } =>
              ({ coeff := (x.1.coeff : ℝ), ops := convOps x.1.ops (hwf.2.2 x.1 (hl x.1 x.2)).2.2,
                 nodup := hconvOps_nd _ _ (hwf.2.2 x.1 (hl x.1 x.2)).2.1 } : PauliXZTerm G.N)) =
            l.attach.map (fun x : { t // t ∈ l } => termMatG x.1) := by
          refine List.map_congr_left fun x _ => ?_
          simp only [Function.comp_apply, PauliXZTerm.toMatrix, termMatG, Complex.ofReal_intCast]
          congr 1
          have hops : ∀ (os : List (ℕ × Bool)) (hos : ∀ qp ∈ os, qp.1 < G.N),
              pauliOpsMat (convOps os hos) =
              (os.map fun qp => if hq : qp.1 < G.N then embedOp (singleEmb G.N ⟨qp.1, hq⟩) (pauliXZMat (if qp.2 then PauliXZ.X else PauliXZ.Z)) else 1).prod := by
            intro os; induction os with
            | nil => intro _; simp [convOps, pauliOpsMat]
            | cons a rest ih =>
              intro hos
              have ha := hos a (List.mem_cons_self ..)
              simp only [convOps, List.attach_cons, List.map_cons, pauliOpsMat, List.prod_cons, ha, ↓reduceDIte]
              congr 1
              rw [List.map_map]
              have hrest : rest.attach.map ((fun x : { qp // qp ∈ a :: rest } =>
                    ((⟨x.1.1, hos x.1 x.2⟩ : Fin G.N), if x.1.2 then PauliXZ.X else PauliXZ.Z)) ∘
                    fun x : { qp // qp ∈ rest } => ⟨x.1, List.mem_cons_of_mem a x.2⟩) =
                  convOps rest (fun qp hqp => hos qp (List.mem_cons_of_mem a hqp)) :=
                List.map_congr_left fun _ _ => rfl
              rw [hrest]; exact ih (fun qp hqp => hos qp (List.mem_cons_of_mem a hqp))
          exact hops x.1.ops (hwf.2.2 x.1 (hl x.1 x.2)).2.2
        rw [heq]; simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
      have hpart : ∀ l : List PauliXZTermInt,
          (l.map termMatG).sum =
          ((l.filter fun t => decide (t.ops.length ≤ 1)).map termMatG).sum +
          ((l.filter fun t => decide (1 < t.ops.length)).map termMatG).sum := by
        intro l; induction l with
        | nil => simp
        | cons hd tl ih =>
          by_cases hle : hd.ops.length ≤ 1
          · have hnot : ¬(1 < hd.ops.length) := by omega
            simp only [List.filter_cons, decide_eq_true hle, decide_eq_false hnot, ↓reduceIte, Bool.false_eq_true,
              List.map_cons, List.sum_cons, ih, add_assoc]
          · have hgt : 1 < hd.ops.length := by omega
            simp only [List.filter_cons, decide_eq_false hle, decide_eq_true hgt, ↓reduceIte, Bool.false_eq_true,
              List.map_cons, List.sum_cons, ih]; abel
      have hH_eq : pauliXZHamMat H = (G.terms.map termMatG).sum := hconv_list G.terms (fun _ h => h)
      have hK_eq : pauliXZHamMat keepH = (keepI.map termMatG).sum := hconv_list keepI (fun _ h => (List.mem_filter.mp h).1)
      have hS_eq : (toSplitI.map termMatG).sum =
          ∑ i : Fin M, (((toSplitI[i.val]'i.isLt).coeff : ℝ) : ℂ) • ((gs i).A * (gs i).B) := by
        rw [← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp [M]); intro i hi _
        have hiM : i < M := by simpa [M] using hi
        let fi : Fin M := ⟨i, hiM⟩
        have ⟨h2eq, hlt0, hlt1, _⟩ := hqp01 fi
        simp only [List.getElem_map, List.getElem_ofFn, termMatG, Complex.ofReal_intCast]
        congr 1
        rw [h2eq]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one, hlt0, hlt1, ↓reduceDIte]
        rfl
      rw [hH_eq, hK_eq, ← hS_eq]
      exact hpart G.terms
    have hdiff : H_approx - pauliXZHamMat H =
        ∑ i : Fin M, ((cApprox i - ((toSplitI[i.val]'i.isLt).coeff : ℝ) : ℝ) : ℂ) • ((gs i).A * (gs i).B) := by
      dsimp only [H_approx]; rw [hH_decomp, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold MediatorTarget.targetOp; dsimp only [gs]; simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_sub, sub_smul]
    have hop_diff : opNormBound (H_approx - pauliXZHamMat H) (1 / 2) := by
      rw [hdiff]
      have hsum_op : opNormBound (∑ i : Fin M, ((cApprox i - ((toSplitI[i.val]'i.isLt).coeff : ℝ) : ℝ) : ℂ) • ((gs i).A * (gs i).B))
          (∑ i : Fin M, |cApprox i - ((toSplitI[i.val]'i.isLt).coeff : ℝ)|) := by
        refine QMC.Preconditions.Mediator.opNormBound_finset_sum Finset.univ _ _ fun i _ => ?_
        have hAB := opNormBound_mul (opNormBound_invol (gs i).hA_herm (gs i).hA_sq) (opNormBound_invol (gs i).hB_herm (gs i).hB_sq)
        simpa only [mul_one] using opNormBound_csmul_real (cApprox i - ((toSplitI[i.val]'i.isLt).coeff : ℝ)) hAB
      refine QMC.Preconditions.BDL.opNormBound_mono hsum_op ?_
      have hpt : ∀ i : Fin M, |cApprox i - ((toSplitI[i.val]'i.isLt).coeff : ℝ)| ≤
          (2 * ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) + 2) / (P : ℝ) := fun i => by
        set cI := (toSplitI[i.val]'i.isLt).coeff; set cAbs := cI.natAbs
        have hcI_eq : (cI : ℝ) = (if 0 ≤ cI then (1 : ℝ) else -1) * (cAbs : ℝ) := by
          by_cases hc : 0 ≤ cI
          · have hZ : (cAbs : ℤ) = cI := Int.natAbs_of_nonneg hc
            have hR : ((cAbs : ℕ) : ℝ) = (cI : ℝ) := by exact_mod_cast hZ
            simp only [hc, ↓reduceIte, one_mul, hR]
          · have hZ : (cAbs : ℤ) = -cI := by omega
            have hR : ((cAbs : ℕ) : ℝ) = -(cI : ℝ) := by exact_mod_cast hZ
            simp only [hc, ↓reduceIte, neg_mul, one_mul, hR, neg_neg]
        have hfactor : |cApprox i - (cI : ℝ)| = |(aNat i : ℝ) ^ 2 / (K_sc : ℝ) - (cAbs : ℝ)| := by
          dsimp only [cApprox]; rw [hcI_eq, ← mul_sub, abs_mul]; split_ifs <;> simp
        rw [hfactor]
        have hK_eq : (K_sc : ℝ) = (P : ℝ) ^ 2 := by dsimp only [K_sc]; push_cast; ring
        rw [hK_eq, ← div_pow]; exact nat_sqrt_mul_sq_approx cAbs P (by omega)
      have htoSplit_sum : ∑ i : Fin M, ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) ≤ (sumAbs : ℝ) := by
        have hsum : ∑ i : Fin M, ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) = (((toSplitI.map fun t => t.coeff.natAbs).sum : ℕ) : ℝ) := by
          rw [← List.sum_ofFn]; norm_cast; congr 1
          apply List.ext_getElem (by simp [M]); intro i hi _; simp [List.getElem_ofFn]
        rw [hsum]
        have hsub : (toSplitI.map fun t => t.coeff.natAbs).sum ≤ sumAbs :=
          sublist_sum_natAbs_le (List.filter_sublist (l := G.terms) (p := fun t => decide (1 < t.ops.length)))
        exact Nat.cast_le.mpr hsub
      have hsum_le : ∑ i : Fin M, |cApprox i - ((toSplitI[i.val]'i.isLt).coeff : ℝ)| ≤ (2 * (sumAbs : ℝ) + 2 * (M : ℝ)) / (P : ℝ) := by
        calc _ ≤ ∑ i : Fin M, (2 * ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) + 2) / (P : ℝ) := Finset.sum_le_sum fun i _ => hpt i
          _ = (∑ i : Fin M, (2 * ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ) + 2)) / (P : ℝ) := (Finset.sum_div ..).symm
          _ = (2 * (∑ i : Fin M, ((toSplitI[i.val]'i.isLt).coeff.natAbs : ℝ)) + 2 * (M : ℝ)) / (P : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
          _ ≤ (2 * (sumAbs : ℝ) + 2 * (M : ℝ)) / (P : ℝ) := div_le_div_of_nonneg_right (by linarith only [htoSplit_sum]) hP_pos.le
      have hM_le_T : (M : ℝ) ≤ (G.terms.length : ℝ) := by exact_mod_cast hM_le
      have hP_eq : (P : ℝ) = 4 * ((sumAbs : ℝ) + (G.terms.length : ℝ) + 1) := by dsimp only [P, B]; push_cast; ring
      calc _ ≤ (2 * (sumAbs : ℝ) + 2 * (M : ℝ)) / (P : ℝ) := hsum_le
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hP_pos (by norm_num), hP_eq]; linarith only [hM_le_T]
    exact QMC.Preconditions.SingletDimer.weyl_groundEnergy_le (Nat.two_pow_pos G.N) hop_diff
  have hE_sim : |QMC.Reduction.groundEnergy H_sim - QMC.Reduction.groundEnergy (pauliXZHamMat H)| ≤ 1 := by
    have htri := abs_sub_le (QMC.Reduction.groundEnergy H_sim) (QMC.Reduction.groundEnergy H_approx) (QMC.Reduction.groundEnergy (pauliXZHamMat H))
    linarith only [htri, hbdl_half, hweyl_half]
  have hE_scaled : QMC.Reduction.groundEnergy (Rz.toRealXZHam hwf').toMatrix = (K_sc : ℝ) * QMC.Reduction.groundEnergy H_sim := by
    rw [hmat_eq]; exact groundEnergy_smul_pos (Nat.two_pow_pos (G.N + M)) H_sim hKsc_posR
  refine ⟨hab_diff, by exact_mod_cast hKsc_pos, ha_abs, hb_abs, ?_, ?_⟩
  · intro hY; rw [hE_scaled]
    have h1 : QMC.Reduction.groundEnergy H_sim ≤ (G.alpha : ℝ) + 1 := by linarith only [hY, (abs_le.mp hE_sim).2]
    have h2 : (K_sc : ℝ) * QMC.Reduction.groundEnergy H_sim ≤ (K_sc : ℝ) * ((G.alpha : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left h1 hKsc_posR.le
    have ha' : (Rz.alpha : ℝ) = (K_sc : ℝ) * ((G.alpha : ℝ) + 1) := by
      change (((K_sc : ℤ) * G.alpha + (K_sc : ℤ) : ℤ) : ℝ) = _; push_cast; ring
    linarith only [h2, ha']
  · intro hN; rw [hE_scaled]
    have h1 : (G.beta : ℝ) - 1 ≤ QMC.Reduction.groundEnergy H_sim := by linarith only [hN, (abs_le.mp hE_sim).1]
    have h2 : (K_sc : ℝ) * ((G.beta : ℝ) - 1) ≤ (K_sc : ℝ) * QMC.Reduction.groundEnergy H_sim :=
      mul_le_mul_of_nonneg_left h1 hKsc_posR.le
    have hb' : (Rz.beta : ℝ) = (K_sc : ℝ) * ((G.beta : ℝ) - 1) := by
      change (((K_sc : ℤ) * G.beta - (K_sc : ℤ) : ℤ) : ℝ) = _; push_cast; ring
    linarith only [h2, hb']

/-- **Soundness & Structural Spec for Stage 5 (`pauli2ToRealXZStruct`)**:
    Converts any well-formed `≤ 2`-local `GridPauliInt` to a well-formed `RealXZInt` with
    radius `≤ (D + 1) * R + D`, `≤ 2 * T` two-local edges, polynomial `realXZHamNorm`,
    and exact integer YES/NO ground-energy soundness! -/
theorem pauli2ToRealXZStruct_spec (D R : ℕ) (G : GridPauliInt) (hwf : G.WellFormed)
    (h2 : ∀ t ∈ G.toPauliXZHam hwf, t.ops.length ≤ 2)
    (hrad : HasTermRadius (G.toPauliXZHam hwf) (G.posFn hwf) R)
    (hdeg : ∀ q : Fin G.N, pauliTermDeg (G.toPauliXZHam hwf) q ≤ D)
    (_hgap : G.alpha + 2 ≤ G.beta) :
    let Rz := pauli2ToRealXZStruct D G
    ∃ hwf' : Rz.WellFormed,
      Rz.N ≤ G.N + G.terms.length ∧
      Rz.twoLocal.length ≤ 2 * G.terms.length ∧
      (∀ e ∈ (Rz.toRealXZHam hwf').twoLocal,
        |(Rz.posFn hwf' e.u).1 - (Rz.posFn hwf' e.v).1| ≤ (((D + 1) * R + D : ℕ) : ℤ) ∧
        |(Rz.posFn hwf' e.u).2 - (Rz.posFn hwf' e.v).2| ≤ (((D + 1) * R + D : ℕ) : ℤ)) ∧
      realXZHamNorm (Rz.toRealXZHam hwf') ≤ (10 ^ 17 : ℝ) * (pauliHamNorm (G.toPauliXZHam hwf) + (G.terms.length : ℝ) + 1) ^ 9 ∧
      (let K_sc : ℤ := (4 * (((G.terms.map fun t => t.coeff.natAbs).sum + G.terms.length + 1 : ℕ) : ℤ)) ^ 2
       Rz.beta - Rz.alpha = K_sc * (G.beta - G.alpha - 2) ∧
       1 ≤ K_sc ∧
       Rz.alpha.natAbs ≤ K_sc.natAbs * (G.alpha.natAbs + 1) ∧
       Rz.beta.natAbs ≤ K_sc.natAbs * (G.beta.natAbs + 1) ∧
       (QMC.Reduction.groundEnergy (pauliXZHamMat (G.toPauliXZHam hwf)) ≤ (G.alpha : ℝ) →
         QMC.Reduction.groundEnergy (Rz.toRealXZHam hwf').toMatrix ≤ (Rz.alpha : ℝ)) ∧
       ((G.beta : ℝ) ≤ QMC.Reduction.groundEnergy (pauliXZHamMat (G.toPauliXZHam hwf)) →
         (Rz.beta : ℝ) ≤ QMC.Reduction.groundEnergy (Rz.toRealXZHam hwf').toMatrix)) := by
  obtain ⟨hwf', hN, htwo, hrad', hnorm'⟩ := pauli2ToRealXZStruct_geom D R G hwf h2 hrad hdeg
  exact ⟨hwf', hN, htwo, hrad', hnorm', pauli2ToRealXZStruct_spectral D G hwf h2 hwf'⟩

/-! ### 4D. TM2 Polynomial-Time Computability for Stages 2–5 (`stage2to5Flat_polyTimeComputable`, `stage2to5_spec`) -/

/-! #### 4D.1: Reusable `encZ` Arithmetic `BImp` Macros -/

lemma decZ_natAbs (e : ℕ) : (decZ e).natAbs = e / 2 := by
  unfold decZ; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]

lemma encZ_decZ_of_canonical (n : ℕ) (h : n % 2 = 1 → n / 2 ≠ 0) : encZ (decZ n) = n := by
  unfold decZ encZ
  by_cases h1 : n % 2 = 1
  · simp only [h1, ↓reduceIte]
    have hnz := h h1
    have hlt : -((n / 2 : ℕ) : ℤ) < 0 := by omega
    simp only [hlt, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]; omega
  · simp only [h1, ↓reduceIte]
    have hnn : ¬(((n / 2 : ℕ) : ℤ) < 0) := by omega
    simp only [hnn, ↓reduceIte, Int.natAbs_natCast]; omega

lemma encZNegNat_eq_encZ (e : ℕ) : encZNegNat e = encZ (-(decZ e)) := by
  rw [← decZ_encZNegNat]
  refine (encZ_decZ_of_canonical _ ?_).symm
  unfold encZNegNat
  by_cases h0 : e / 2 = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]; split_ifs <;> intro _ <;> omega

lemma encZScaleNat_eq_encZ (k e : ℕ) : encZScaleNat k e = encZ ((k : ℤ) * decZ e) := by
  rw [← decZ_encZScaleNat]
  refine (encZ_decZ_of_canonical _ ?_).symm
  unfold encZScaleNat
  by_cases h0 : k * (e / 2) = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]; intro _; omega

lemma encZAddNat_eq_encZ (a b : ℕ) : encZAddNat a b = encZ (decZ a + decZ b) := by
  rw [← decZ_encZAddNat]
  refine (encZ_decZ_of_canonical _ ?_).symm
  unfold encZAddNat; dsimp only
  by_cases hp : a % 2 = b % 2
  · simp only [hp, ↓reduceIte]
    by_cases h0 : a / 2 + b / 2 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]; intro _; omega
  · simp only [hp, ↓reduceIte]
    by_cases hle : b / 2 ≤ a / 2
    · simp only [hle, ↓reduceIte]
      by_cases h0 : a / 2 - b / 2 = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]; intro _; omega
    · simp only [hle, ↓reduceIte]; intro _; omega

lemma decZ_lt_zero_iff (e : ℕ) : decZ e < 0 ↔ e % 2 * (e / 2) ≠ 0 := by
  unfold decZ
  split_ifs with h
  · rw [h, one_mul]; omega
  · have hm : e % 2 = 0 := by omega
    rw [hm, zero_mul]; omega

/-- Negate an `encZ`-encoded integer from `regs src` into `regs dst` (works even if `dst = src`). -/
def encZNegBImp (src dst : Fin 16) : BImp :=
  .ifNz (.div (.reg src) (.const 2))
    (.ifNz (.mod (.reg src) (.const 2))
      (.assign dst (.sub (.reg src) (.const 1)))
      (.assign dst (.add (.reg src) (.const 1))))
    (.assign dst (.const 0))

lemma encZNegBImp_ok (src dst : Fin 16) : (encZNegBImp src dst).ok = true := by
  simp [encZNegBImp, BImp.ok, RExpr.depth]

lemma encZNegBImp_writesReg (src dst r : Fin 16) :
    (encZNegBImp src dst).writesReg r = (dst == r) := by
  simp [encZNegBImp, BImp.writesReg]

lemma encZNegBImp_run {src dst : Fin 16} {s : ImpState} {e V M : ℕ}
    (hs : s.regs src = e) (hV : e + 2 ≤ V) :
    (encZNegBImp src dst).Run s (s.setReg dst (encZNegNat e)) 20 V M := by
  unfold encZNegBImp encZNegNat
  by_cases h0 : e / 2 = 0
  · simp only [h0, ↓reduceIte]
    have h1 := BImp.Run.assign (dst := dst) (e := .const 0) (s := s) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
    exact (BImp.Run.ifNz_false (by simp [RExpr.eval, hs, h0]) (by simp [RExpr.maxVal, RExpr.eval, hs]; omega) h1).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  · simp only [h0, ↓reduceIte]
    by_cases hp : e % 2 = 0
    · simp only [hp, ↓reduceIte]
      have h1 := BImp.Run.assign (dst := dst) (e := .add (.reg src) (.const 1)) (s := s) (v := e + 1) (V := V) (M := M)
        (by simp [RExpr.eval, hs]) (by simp [RExpr.maxVal, RExpr.eval, hs]; omega)
      have h2 := BImp.Run.ifNz_false (c := .mod (.reg src) (.const 2))
        (t := .assign dst (.sub (.reg src) (.const 1)))
        (by simp [RExpr.eval, hs, hp]) (by simp [RExpr.maxVal, RExpr.eval, hs]; omega) h1
      exact (BImp.Run.ifNz_true (by simp [RExpr.eval, hs, h0]) (by simp [RExpr.maxVal, RExpr.eval, hs]; omega) h2).mono
        (by simp [RExpr.steps]) le_rfl le_rfl
    · simp only [hp, ↓reduceIte]
      have h1 := BImp.Run.assign (dst := dst) (e := .sub (.reg src) (.const 1)) (s := s) (v := e - 1) (V := V) (M := M)
        (by simp [RExpr.eval, hs]) (by simp [RExpr.maxVal, RExpr.eval, hs]; omega)
      have h2 := BImp.Run.ifNz_true (c := .mod (.reg src) (.const 2))
        (e := .assign dst (.add (.reg src) (.const 1)))
        (by simp [RExpr.eval, hs, hp]) (by simp [RExpr.maxVal, RExpr.eval, hs]; omega) h1
      exact (BImp.Run.ifNz_true (by simp [RExpr.eval, hs, h0]) (by simp [RExpr.maxVal, RExpr.eval, hs]; omega) h2).mono
        (by simp [RExpr.steps]) le_rfl le_rfl

/-- Multiply `encZ`-encoded `regs src` by `regs kReg : ℕ` into `regs dst`. -/
def encZScaleBImp (kReg src dst : Fin 16) : BImp :=
  .ifNz (.mul (.reg kReg) (.div (.reg src) (.const 2)))
    (.assign dst (.add (.mul (.const 2) (.mul (.reg kReg) (.div (.reg src) (.const 2)))) (.mod (.reg src) (.const 2))))
    (.assign dst (.const 0))

lemma encZScaleBImp_ok (kReg src dst : Fin 16) : (encZScaleBImp kReg src dst).ok = true := by
  simp [encZScaleBImp, BImp.ok, RExpr.depth]

lemma encZScaleBImp_writesReg (kReg src dst r : Fin 16) :
    (encZScaleBImp kReg src dst).writesReg r = (dst == r) := by
  simp [encZScaleBImp, BImp.writesReg]

lemma encZScaleBImp_run {kReg src dst : Fin 16} {s : ImpState} {k e V M : ℕ}
    (hk : s.regs kReg = k) (he : s.regs src = e)
    (hV : max (2 * (k * (e / 2)) + 2) (max k (e + 2)) ≤ V) :
    (encZScaleBImp kReg src dst).Run s (s.setReg dst (encZScaleNat k e)) 30 V M := by
  unfold encZScaleBImp encZScaleNat
  have hcondV : (RExpr.mul (.reg kReg) (.div (.reg src) (.const 2))).maxVal s.regs s.mem ≤ V := by
    simp only [RExpr.maxVal, RExpr.eval, hk, he, max_le_iff]; omega
  by_cases h0 : k * (e / 2) = 0
  · simp only [h0, ↓reduceIte]
    have h1 := BImp.Run.assign (dst := dst) (e := .const 0) (s := s) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
    exact (BImp.Run.ifNz_false (by simp [RExpr.eval, hk, he, h0]) hcondV h1).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  · simp only [h0, ↓reduceIte]
    have h1 := BImp.Run.assign (dst := dst)
      (e := .add (.mul (.const 2) (.mul (.reg kReg) (.div (.reg src) (.const 2)))) (.mod (.reg src) (.const 2)))
      (s := s) (v := 2 * (k * (e / 2)) + e % 2) (V := V) (M := M)
      (by simp [RExpr.eval, hk, he])
      (by simp only [RExpr.maxVal, RExpr.eval, hk, he, max_le_iff]; omega)
    exact (BImp.Run.ifNz_true (by simp [RExpr.eval, hk, he, h0]) hcondV h1).mono
      (by simp [RExpr.steps]) le_rfl le_rfl

/-- Multiply `encZ`-encoded `regs src` by constant `k : ℕ` into `regs dst`. -/
def encZScaleConstBImp (k : ℕ) (src dst : Fin 16) : BImp :=
  .ifNz (.mul (.const k) (.div (.reg src) (.const 2)))
    (.assign dst (.add (.mul (.const 2) (.mul (.const k) (.div (.reg src) (.const 2)))) (.mod (.reg src) (.const 2))))
    (.assign dst (.const 0))

lemma encZScaleConstBImp_ok (k : ℕ) (src dst : Fin 16) : (encZScaleConstBImp k src dst).ok = true := by
  simp [encZScaleConstBImp, BImp.ok, RExpr.depth]

lemma encZScaleConstBImp_writesReg (k : ℕ) (src dst r : Fin 16) :
    (encZScaleConstBImp k src dst).writesReg r = (dst == r) := by
  simp [encZScaleConstBImp, BImp.writesReg]

lemma encZScaleConstBImp_run {k : ℕ} {src dst : Fin 16} {s : ImpState} {e V M : ℕ}
    (he : s.regs src = e)
    (hV : max (2 * (k * (e / 2)) + 2) (max k (e + 2)) ≤ V) :
    (encZScaleConstBImp k src dst).Run s (s.setReg dst (encZScaleNat k e)) 30 V M := by
  unfold encZScaleConstBImp encZScaleNat
  have hcondV : (RExpr.mul (.const k) (.div (.reg src) (.const 2))).maxVal s.regs s.mem ≤ V := by
    simp only [RExpr.maxVal, RExpr.eval, he, max_le_iff]; omega
  by_cases h0 : k * (e / 2) = 0
  · simp only [h0, ↓reduceIte]
    have h1 := BImp.Run.assign (dst := dst) (e := .const 0) (s := s) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
    exact (BImp.Run.ifNz_false (by simp [RExpr.eval, he, h0]) hcondV h1).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  · simp only [h0, ↓reduceIte]
    have h1 := BImp.Run.assign (dst := dst)
      (e := .add (.mul (.const 2) (.mul (.const k) (.div (.reg src) (.const 2)))) (.mod (.reg src) (.const 2)))
      (s := s) (v := 2 * (k * (e / 2)) + e % 2) (V := V) (M := M)
      (by simp [RExpr.eval, he])
      (by simp only [RExpr.maxVal, RExpr.eval, he, max_le_iff]; omega)
    exact (BImp.Run.ifNz_true (by simp [RExpr.eval, he, h0]) hcondV h1).mono
      (by simp [RExpr.steps]) le_rfl le_rfl

/-- Add two `encZ`-encoded integers `regs aReg` and `regs bReg` into `regs dst` (zero scratch regs!). -/
def encZAddBImp (aReg bReg dst : Fin 16) : BImp :=
  .ifNz (.eq (.mod (.reg aReg) (.const 2)) (.mod (.reg bReg) (.const 2)))
    (.ifNz (.add (.div (.reg aReg) (.const 2)) (.div (.reg bReg) (.const 2)))
      (.assign dst (.add (.mul (.const 2) (.add (.div (.reg aReg) (.const 2)) (.div (.reg bReg) (.const 2))))
        (.mod (.reg aReg) (.const 2))))
      (.assign dst (.const 0)))
    (.ifNz (.lt (.div (.reg aReg) (.const 2)) (.div (.reg bReg) (.const 2)))
      (.assign dst (.add (.mul (.const 2) (.sub (.div (.reg bReg) (.const 2)) (.div (.reg aReg) (.const 2))))
        (.mod (.reg bReg) (.const 2))))
      (.ifNz (.sub (.div (.reg aReg) (.const 2)) (.div (.reg bReg) (.const 2)))
        (.assign dst (.add (.mul (.const 2) (.sub (.div (.reg aReg) (.const 2)) (.div (.reg bReg) (.const 2))))
          (.mod (.reg aReg) (.const 2))))
        (.assign dst (.const 0))))

lemma encZAddBImp_ok (aReg bReg dst : Fin 16) : (encZAddBImp aReg bReg dst).ok = true := by
  simp [encZAddBImp, BImp.ok, RExpr.depth]

lemma encZAddBImp_writesReg (aReg bReg dst r : Fin 16) :
    (encZAddBImp aReg bReg dst).writesReg r = (dst == r) := by
  simp [encZAddBImp, BImp.writesReg]

lemma encZAddBImp_run {aReg bReg dst : Fin 16} {s : ImpState} {a b V M : ℕ}
    (ha : s.regs aReg = a) (hb : s.regs bReg = b) (hV : a + b + 4 ≤ V) :
    (encZAddBImp aReg bReg dst).Run s (s.setReg dst (encZAddNat a b)) 50 V M := by
  unfold encZAddBImp encZAddNat
  dsimp only
  have hc1V : (RExpr.eq (.mod (.reg aReg) (.const 2)) (.mod (.reg bReg) (.const 2))).maxVal s.regs s.mem ≤ V := by
    simp only [RExpr.maxVal, RExpr.eval, ha, hb, max_le_iff]; omega
  by_cases hp : a % 2 = b % 2
  · simp only [hp, ↓reduceIte]
    have hc1aV : (RExpr.add (.div (.reg aReg) (.const 2)) (.div (.reg bReg) (.const 2))).maxVal s.regs s.mem ≤ V := by
      simp only [RExpr.maxVal, RExpr.eval, ha, hb, max_le_iff]; omega
    by_cases h0 : a / 2 + b / 2 = 0
    · simp only [h0, ↓reduceIte]
      have h1 := BImp.Run.assign (dst := dst) (e := .const 0) (s := s) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
      exact (BImp.Run.ifNz_true (by simp [RExpr.eval, ha, hb, hp]) hc1V
        (BImp.Run.ifNz_false (by simp [RExpr.eval, ha, hb, h0]) hc1aV h1)).mono (by simp [RExpr.steps]) le_rfl le_rfl
    · simp only [h0, ↓reduceIte]
      have h1 := BImp.Run.assign (dst := dst)
        (e := .add (.mul (.const 2) (.add (.div (.reg aReg) (.const 2)) (.div (.reg bReg) (.const 2)))) (.mod (.reg aReg) (.const 2)))
        (s := s) (v := 2 * (a / 2 + b / 2) + b % 2) (V := V) (M := M)
        (by simp [RExpr.eval, ha, hb, hp])
        (by simp only [RExpr.maxVal, RExpr.eval, ha, hb, max_le_iff]; omega)
      exact (BImp.Run.ifNz_true (by simp [RExpr.eval, ha, hb, hp]) hc1V
        (BImp.Run.ifNz_true (by simp only [RExpr.eval, ha, hb]; exact h0) hc1aV h1)).mono (by simp [RExpr.steps]) le_rfl le_rfl
  · simp only [hp, ↓reduceIte]
    have hc2aV : (RExpr.lt (.div (.reg aReg) (.const 2)) (.div (.reg bReg) (.const 2))).maxVal s.regs s.mem ≤ V := by
      simp only [RExpr.maxVal, RExpr.eval, ha, hb, max_le_iff]; omega
    by_cases hle : b / 2 ≤ a / 2
    · simp only [hle, ↓reduceIte]
      have hlt_f : ¬(a / 2 < b / 2) := by omega
      have hc2bV : (RExpr.sub (.div (.reg aReg) (.const 2)) (.div (.reg bReg) (.const 2))).maxVal s.regs s.mem ≤ V := by
        simp only [RExpr.maxVal, RExpr.eval, ha, hb, max_le_iff]; omega
      by_cases h0 : a / 2 - b / 2 = 0
      · simp only [h0, ↓reduceIte]
        have h1 := BImp.Run.assign (dst := dst) (e := .const 0) (s := s) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
        exact (BImp.Run.ifNz_false (by simp [RExpr.eval, ha, hb, hp]) hc1V
          (BImp.Run.ifNz_false (by simp [RExpr.eval, ha, hb, hlt_f]) hc2aV
            (BImp.Run.ifNz_false (by simp [RExpr.eval, ha, hb, h0]) hc2bV h1))).mono (by simp [RExpr.steps]) le_rfl le_rfl
      · simp only [h0, ↓reduceIte]
        have h1 := BImp.Run.assign (dst := dst)
          (e := .add (.mul (.const 2) (.sub (.div (.reg aReg) (.const 2)) (.div (.reg bReg) (.const 2)))) (.mod (.reg aReg) (.const 2)))
          (s := s) (v := 2 * (a / 2 - b / 2) + a % 2) (V := V) (M := M)
          (by simp [RExpr.eval, ha, hb])
          (by simp only [RExpr.maxVal, RExpr.eval, ha, hb, max_le_iff]; omega)
        exact (BImp.Run.ifNz_false (by simp [RExpr.eval, ha, hb, hp]) hc1V
          (BImp.Run.ifNz_false (by simp [RExpr.eval, ha, hb, hlt_f]) hc2aV
            (BImp.Run.ifNz_true (by simp only [RExpr.eval, ha, hb]; exact h0) hc2bV h1))).mono (by simp [RExpr.steps]) le_rfl le_rfl
    · simp only [hle, ↓reduceIte]
      have hlt_t : a / 2 < b / 2 := by omega
      have h1 := BImp.Run.assign (dst := dst)
        (e := .add (.mul (.const 2) (.sub (.div (.reg bReg) (.const 2)) (.div (.reg aReg) (.const 2)))) (.mod (.reg bReg) (.const 2)))
        (s := s) (v := 2 * (b / 2 - a / 2) + b % 2) (V := V) (M := M)
        (by simp [RExpr.eval, ha, hb])
        (by simp only [RExpr.maxVal, RExpr.eval, ha, hb, max_le_iff]; omega)
      exact (BImp.Run.ifNz_false (by simp [RExpr.eval, ha, hb, hp]) hc1V
        (BImp.Run.ifNz_true (by simp [RExpr.eval, ha, hb, hlt_t]) hc2aV h1)).mono (by simp [RExpr.steps]) le_rfl le_rfl

/-! #### 4D.2: Shared `GridPauliInt` Validator & 14-Word Term Slice Emitter -/

/-- Validate a single `j < 6` operand slot of a Pauli term at `mem[r9 ..]`. -/
def pauliValidateSlot (j : ℕ) : BImp :=
  .ifNz (.lt (.const j) (.reg 10))
    (.ifNz (.lt (.load (.add (.reg 9) (.const (2 + 2 * j)))) (.reg 2))
      .skip (.assign 1 (.const 0)))
    .skip

lemma pauliValidateSlot_ok (j : ℕ) : (pauliValidateSlot j).ok = true := by
  simp [pauliValidateSlot, BImp.ok, RExpr.depth]

/-- Validate `natListToGridPauliInt? xs` and simultaneously compute `r2 = N`, `r3 = T`,
    `r4 = sumAbs`, `r5 = M` (count of terms with `threshEff < k`), `r1 ∈ {0, 1}` (valid flag).
    Does NOT modify memory or `out`! -/
def pauliValidateBImp (threshEff : ℕ) : BImp :=
  .ifNz (.lt (.const 3) (.reg 0))
    (bSeq [
      .assign 2 (.load (.const 0)),
      .assign 3 (.load (.const 1)),
      .ifNz (.eq (.add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 3)))) (.reg 0))
        (bSeq [
          .assign 4 (.const 0),
          .assign 5 (.const 0),
          .forLoop 7 8 (.reg 3) (bSeq [
            .assign 9 (.add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 7)))),
            .assign 4 (.add (.reg 4) (.div (.load (.reg 9)) (.const 2))),
            .assign 10 (.load (.add (.reg 9) (.const 1))),
            .ifNz (.lt (.const threshEff) (.reg 10)) (.assign 5 (.add (.reg 5) (.const 1))) .skip,
            .ifNz (.lt (.const 6) (.reg 10))
              (.assign 1 (.const 0))
              (bSeq [pauliValidateSlot 0, pauliValidateSlot 1, pauliValidateSlot 2,
                     pauliValidateSlot 3, pauliValidateSlot 4, pauliValidateSlot 5])
          ])
        ])
        (.assign 1 (.const 0))
    ])
    (.assign 1 (.const 0))

lemma pauliValidateBImp_ok (threshEff : ℕ) : (pauliValidateBImp threshEff).ok = true := by
  simp [pauliValidateBImp, pauliValidateSlot, bSeq, BImp.ok, RExpr.depth, BImp.writesReg]

lemma pauliValidateSlot_run {j : ℕ} {s : ImpState} {xs : List ℕ} {N base k V M : ℕ}
    (hj5 : j ≤ 5)
    (hmem : ∀ idx (hidx : idx < xs.length), memRead s.mem idx = xs[idx])
    (hr2 : s.regs 2 = N) (hr9 : s.regs 9 = base) (hr10 : s.regs 10 = k)
    (hk6 : k ≤ 6) (hbase : base + 14 ≤ xs.length) (hV : max (base + 14) (max N 10) ≤ V)
    (hxsV : ∀ x ∈ xs, x ≤ V) :
    (pauliValidateSlot j).Run s
      (if j < k ∧ ¬(xs[base + 2 + 2 * j]?.getD 0 < N) then s.setReg 1 0 else s)
      25 V M := by
  unfold pauliValidateSlot
  by_cases hjk : j < k
  · have hidx : base + (2 + 2 * j) < xs.length := by omega
    have hidx' : base + 2 + 2 * j = base + (2 + 2 * j) := by omega
    have hget : xs[base + 2 + 2 * j]?.getD 0 = xs[base + (2 + 2 * j)]'hidx := by
      rw [hidx', List.getElem?_eq_getElem hidx]; rfl
    have hld : memRead s.mem (base + (2 + 2 * j)) = xs[base + (2 + 2 * j)]'hidx := hmem _ hidx
    have hxv : xs[base + (2 + 2 * j)]'hidx ≤ V := hxsV _ (List.getElem_mem hidx)
    have hc2V : (RExpr.lt (.load (.add (.reg 9) (.const (2 + 2 * j)))) (.reg 2)).maxVal s.regs s.mem ≤ V := by
      simp only [RExpr.maxVal, RExpr.eval, hr9, hr2, hld, max_le_iff]; omega
    have hc1V : (RExpr.lt (.const j) (.reg 10)).maxVal s.regs s.mem ≤ V := by
      simp only [RExpr.maxVal, hr10, max_le_iff]; omega
    by_cases hq : xs[base + 2 + 2 * j]?.getD 0 < N
    · simp only [hjk, hq, not_true_eq_false, and_false, ↓reduceIte]
      have hq' : xs[base + (2 + 2 * j)]'hidx < N := by rwa [← hget]
      exact (BImp.Run.ifNz_true (by simp [RExpr.eval, hr10, hjk]) hc1V
        (BImp.Run.ifNz_true (by simp [RExpr.eval, hr9, hr2, hld, hq']) hc2V (BImp.Run.skip s V M))).mono
        (by simp [RExpr.steps]) le_rfl le_rfl
    · simp only [hjk, hq, not_false_eq_true, and_self, ↓reduceIte]
      have hq' : ¬(xs[base + (2 + 2 * j)]'hidx < N) := by rwa [← hget]
      have hass := BImp.Run.assign (dst := 1) (e := .const 0) (s := s) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
      exact (BImp.Run.ifNz_true (by simp [RExpr.eval, hr10, hjk]) hc1V
        (BImp.Run.ifNz_false (by simp [RExpr.eval, hr9, hr2, hld, hq']) hc2V hass)).mono
        (by simp [RExpr.steps]) le_rfl le_rfl
  · simp only [hjk, false_and, ↓reduceIte]
    have hc1V : (RExpr.lt (.const j) (.reg 10)).maxVal s.regs s.mem ≤ V := by
      simp only [RExpr.maxVal, hr10, max_le_iff]; omega
    exact (BImp.Run.ifNz_false (by simp [RExpr.eval, hr10, hjk]) hc1V (BImp.Run.skip s V M)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl

/-- Helper lemma for 6-slot zero-propagation in `pauliValidateBImp_run`. -/
lemma ite_zero_six {p0 p1 p2 p3 p4 p5 : Prop}
    [Decidable p0] [Decidable p1] [Decidable p2] [Decidable p3] [Decidable p4] [Decidable p5]
    (v : ℕ) (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5) :
    (if p5 then 0 else if p4 then 0 else if p3 then 0 else if p2 then 0 else if p1 then 0 else if p0 then 0 else v) = 0 := by
  by_cases h5 : p5; · simp [h5]
  by_cases h4 : p4; · simp [h5, h4]
  by_cases h3 : p3; · simp [h5, h4, h3]
  by_cases h2 : p2; · simp [h5, h4, h3, h2]
  by_cases h1 : p1; · simp [h5, h4, h3, h2, h1]
  by_cases h0 : p0; · simp [h5, h4, h3, h2, h1, h0]
  rcases h with h | h | h | h | h | h <;> contradiction

set_option maxHeartbeats 600000 in
/-- Exact behavioral specification of `pauliValidateBImp threshEff` on ANY `xs : List ℕ`! -/
lemma pauliValidateBImp_run (threshEff : ℕ) {L V M : ℕ} {xs : List ℕ} {st : ImpState}
    (hlen : xs.length ≤ L) (hlt : ∀ x ∈ xs, x < 2 ^ L)
    (hr0 : st.regs 0 = xs.length) (hr1 : st.regs 1 = 1) (hout : st.out = [])
    (hmem : ∀ j (hj : j < xs.length), memRead st.mem j = xs[j])
    (hV : max (threshEff + 10) ((L + 20) * 2 ^ L + 100) ≤ V) :
    ∃ s1 : ImpState,
      (pauliValidateBImp threshEff).Run st s1 (400 * L + 60) V M ∧
      s1.mem = st.mem ∧ s1.out = [] ∧ s1.regs 0 = xs.length ∧
      (match natListToGridPauliInt? xs with
       | none => s1.regs 1 = 0
       | some G =>
           s1.regs 1 = 1 ∧
           s1.regs 2 = G.N ∧
           s1.regs 3 = G.terms.length ∧
           s1.regs 4 = (G.terms.map fun t => t.coeff.natAbs).sum ∧
           s1.regs 5 = (G.terms.filter fun t => decide (threshEff < t.ops.length)).length) := by
  have h2L_ge1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hL_le_2L : L ≤ 2 ^ L := le_of_lt Nat.lt_two_pow_self
  have h2L_le_V : 20 * 2 ^ L ≤ V := by
    have h1 : 20 * 2 ^ L ≤ (L + 20) * 2 ^ L := Nat.mul_le_mul_right _ (by omega)
    omega
  have hxsV : ∀ x ∈ xs, x ≤ V := fun x hx => by
    have hxlt := hlt x hx; omega
  unfold pauliValidateBImp
  by_cases h4 : 4 ≤ xs.length
  · have h3lt : 3 < xs.length := by omega
    set N := xs[0]'(by omega)
    set T := xs[1]'(by omega)
    have hN2L : N < 2 ^ L := hlt N (List.getElem_mem (by omega))
    have hT2L : T < 2 ^ L := hlt T (List.getElem_mem (by omega))
    have hld0 : memRead st.mem 0 = N := hmem 0 (by omega)
    have hld1 : memRead st.mem 1 = T := hmem 1 (by omega)
    have hNV : N ≤ V := hxsV N (List.getElem_mem (by omega))
    have hTV : T ≤ V := hxsV T (List.getElem_mem (by omega))
    let sa := st.setReg 2 N
    let sb := sa.setReg 3 T
    have ha := BImp.Run.assign (dst := 2) (e := .load (.const 0)) (s := st) (v := N) (V := V) (M := M)
      (by simp [RExpr.eval, hld0]) (by simp [RExpr.maxVal, RExpr.eval, hld0, hNV])
    have hb := BImp.Run.assign (dst := 3) (e := .load (.const 1)) (s := sa) (v := T) (V := V) (M := M)
      (by simp [RExpr.eval, sa, ImpState.setReg, hld1]) (by simp [RExpr.maxVal, RExpr.eval, sa, ImpState.setReg, hld1, hTV]; omega)
    have hsb0 : sb.regs 0 = xs.length := by simp [sb, sa, ImpState.setReg, hr0]
    have hsb1 : sb.regs 1 = 1 := by simp [sb, sa, ImpState.setReg, hr1]
    have hsb2 : sb.regs 2 = N := by simp [sb, sa, ImpState.setReg]
    have hsb3 : sb.regs 3 = T := by simp [sb, sa, ImpState.setReg]
    have h2N14T : 4 + (2 * N + 14 * T) ≤ V := by omega
    have hchkV : (RExpr.eq (.add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 3)))) (.reg 0)).maxVal sb.regs sb.mem ≤ V := by
      simp only [RExpr.maxVal, RExpr.eval, hsb0, hsb2, hsb3, max_le_iff]; omega
    by_cases hlenEq : xs.length = 4 + 2 * N + 14 * T
    · have hEqC : 4 + (2 * N + 14 * T) = xs.length := by omega
      have hTL : T ≤ L := by omega
      have hNL : N ≤ L := by omega
      let sc := sb.setReg 4 0
      let sd := sc.setReg 5 0
      have hc := BImp.Run.assign (dst := 4) (e := .const 0) (s := sb) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
      have hd := BImp.Run.assign (dst := 5) (e := .const 0) (s := sc) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
      let termOk : ℕ → Bool := fun t =>
        let base := 4 + 2 * N + 14 * t
        let k := xs[base + 1]?.getD 0
        decide (k ≤ 6) && (List.range k).all fun j => decide (xs[base + 2 + 2 * j]?.getD 0 < N)
      let prefSum : ℕ → ℕ := fun m => ((List.range m).map fun t => xs[4 + 2 * N + 14 * t]?.getD 0 / 2).sum
      let prefM : ℕ → ℕ := fun m => ((List.range m).filter fun t => decide (threshEff < xs[4 + 2 * N + 14 * t + 1]?.getD 0)).length
      let prefOk : ℕ → Bool := fun m => (List.range m).all termOk
      let Inv : ℕ → ImpState → Prop := fun m s =>
        s.mem = st.mem ∧ s.out = [] ∧ s.regs 0 = xs.length ∧ s.regs 2 = N ∧ s.regs 3 = T ∧
        s.regs 7 = m ∧ s.regs 8 = T ∧
        s.regs 4 = prefSum m ∧ s.regs 5 = prefM m ∧
        s.regs 1 = (if prefOk m then 1 else 0)
      have hprefSum_le : ∀ m ≤ T, prefSum m ≤ m * 2 ^ L := fun m hm => by
        induction m with
        | zero => simp [prefSum]
        | succ m ih =>
          rw [show prefSum (m + 1) = prefSum m + xs[4 + 2 * N + 14 * m]?.getD 0 / 2 by
            simp [prefSum, List.range_succ]]
          have hidx : 4 + 2 * N + 14 * m < xs.length := by omega
          have hget : xs[4 + 2 * N + 14 * m]?.getD 0 = xs[4 + 2 * N + 14 * m]'hidx := by
            rw [List.getElem?_eq_getElem hidx]; rfl
          have hltm : xs[4 + 2 * N + 14 * m]'hidx < 2 ^ L := hlt _ (List.getElem_mem hidx)
          have hih := ih (by omega)
          rw [hget, Nat.add_mul, Nat.one_mul]; omega
      have hprefM_le : ∀ m ≤ T, prefM m ≤ m := fun m _ =>
        le_trans (List.length_filter_le _ _) (by simp)
      obtain ⟨sf, hsf, hloop⟩ := BImp.Run.forLoop (i := 7) (limReg := 8) (lim := .reg 3)
        (s := sd) (N := T) (K := 340) (V := V) (M := M) Inv
        (by simp [RExpr.eval, sd, sc, sb, sa, ImpState.setReg])
        (by simp [RExpr.maxVal, sd, sc, sb, sa, ImpState.setReg, hTV])
        (by omega)
        (by refine ⟨rfl, hout, by simp [sd, sc, sb, sa, ImpState.setReg, hr0],
              by simp [sd, sc, sb, sa, ImpState.setReg], by simp [sd, sc, sb, sa, ImpState.setReg],
              by simp [ImpState.setReg], by simp [ImpState.setReg],
              by simp [prefSum, sd, sc, ImpState.setReg],
              by simp [prefM, sd, sc, ImpState.setReg],
              by simp [prefOk, sd, sc, sb, sa, ImpState.setReg, hr1]⟩)
        (fun j hj s hinv => by
          rcases hinv with ⟨hsmem, hsout, hsr0, hsr2, hsr3, hsr7, hsr8, hsr4, hsr5, hsr1⟩
          have hsmem' : ∀ idx (hidx : idx < xs.length), memRead s.mem idx = xs[idx] := by rw [hsmem]; exact hmem
          set base := 4 + 2 * N + 14 * j
          have hbase14 : base + 14 ≤ xs.length := by omega
          have hidx0 : base < xs.length := by omega
          have hidx1 : base + 1 < xs.length := by omega
          set cE := xs[base]'hidx0
          set k := xs[base + 1]'hidx1
          have hcE_get : xs[base]?.getD 0 = cE := by rw [List.getElem?_eq_getElem hidx0]; rfl
          have hk_get : xs[base + 1]?.getD 0 = k := by rw [List.getElem?_eq_getElem hidx1]; rfl
          have hcE_lt : cE < 2 ^ L := hlt cE (List.getElem_mem hidx0)
          have hk_lt : k < 2 ^ L := hlt k (List.getElem_mem hidx1)
          have hsum_le : prefSum j + cE / 2 ≤ V := by
            have h1 := hprefSum_le j (by omega)
            have h2 : (j + 1) * 2 ^ L ≤ (L + 20) * 2 ^ L := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h2; omega
          have hM_le : prefM j + 1 ≤ V := by have := hprefM_le j (by omega); omega
          let t1 := s.setReg 9 base
          let t2 := t1.setReg 4 (prefSum j + cE / 2)
          let t3 := t2.setReg 10 k
          let t4 := if threshEff < k then t3.setReg 5 (prefM j + 1) else t3
          have ht1 := BImp.Run.assign (dst := 9) (e := .add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 7))))
            (s := s) (v := base) (V := V) (M := M)
            (by simp [RExpr.eval, hsr2, hsr7, base]; omega)
            (by simp only [RExpr.maxVal, RExpr.eval, hsr2, hsr7, max_le_iff]; omega)
          have ht1_r4 : t1.regs 4 = prefSum j := by simp [t1, ImpState.setReg, hsr4]
          have ht1_r9 : t1.regs 9 = base := by simp [t1, ImpState.setReg]
          have ht1_ld : memRead t1.mem base = cE := hsmem' base hidx0
          have ht2 := BImp.Run.assign (dst := 4) (e := .add (.reg 4) (.div (.load (.reg 9)) (.const 2)))
            (s := t1) (v := prefSum j + cE / 2) (V := V) (M := M)
            (by simp [RExpr.eval, ht1_r4, ht1_r9, ht1_ld])
            (by simp only [RExpr.maxVal, RExpr.eval, ht1_r4, ht1_r9, ht1_ld, max_le_iff]; omega)
          have ht2_r9 : t2.regs 9 = base := by simp [t2, t1, ImpState.setReg]
          have ht2_ld : memRead t2.mem (base + 1) = k := hsmem' (base + 1) hidx1
          have ht3 := BImp.Run.assign (dst := 10) (e := .load (.add (.reg 9) (.const 1)))
            (s := t2) (v := k) (V := V) (M := M)
            (by simp [RExpr.eval, ht2_r9, ht2_ld])
            (by simp only [RExpr.maxVal, RExpr.eval, ht2_r9, ht2_ld, max_le_iff]; omega)
          have ht3_r5 : t3.regs 5 = prefM j := by simp [t3, t2, t1, ImpState.setReg, hsr5]
          have ht3_r10 : t3.regs 10 = k := by simp [t3, ImpState.setReg]
          have ht4 : (BImp.ifNz (.lt (.const threshEff) (.reg 10)) (.assign 5 (.add (.reg 5) (.const 1))) .skip).Run
              t3 t4 15 V M := by
            by_cases htk : threshEff < k
            · simp only [t4, htk, ↓reduceIte]
              have ha5 := BImp.Run.assign (dst := 5) (e := .add (.reg 5) (.const 1)) (s := t3) (v := prefM j + 1) (V := V) (M := M)
                (by simp [RExpr.eval, ht3_r5])
                (by simp only [RExpr.maxVal, RExpr.eval, ht3_r5, max_le_iff]; omega)
              exact (BImp.Run.ifNz_true (by simp [RExpr.eval, ht3_r10, htk])
                (by simp only [RExpr.maxVal, ht3_r10, max_le_iff]; omega) ha5).mono
                (by simp [RExpr.steps]) le_rfl le_rfl
            · simp only [t4, htk, ↓reduceIte]
              exact (BImp.Run.ifNz_false (by simp [RExpr.eval, ht3_r10, htk])
                (by simp only [RExpr.maxVal, ht3_r10, max_le_iff]; omega) (BImp.Run.skip t3 V M)).mono
                (by simp [RExpr.steps]) le_rfl le_rfl
          have ht4_mem : t4.mem = st.mem := by dsimp only [t4]; split_ifs <;> exact hsmem
          have ht4_out : t4.out = [] := by dsimp only [t4]; split_ifs <;> exact hsout
          have ht4_r1 : t4.regs 1 = if prefOk j then 1 else 0 := by by_cases htk : threshEff < k <;> simp [t4, htk, t3, t2, t1, ImpState.setReg, hsr1]
          have ht4_r2 : t4.regs 2 = N := by by_cases htk : threshEff < k <;> simp [t4, htk, t3, t2, t1, ImpState.setReg, hsr2]
          have ht4_r9 : t4.regs 9 = base := by by_cases htk : threshEff < k <;> simp [t4, htk, t3, t2, t1, ImpState.setReg]
          have ht4_r10 : t4.regs 10 = k := by by_cases htk : threshEff < k <;> simp [t4, htk, t3, t2, t1, ImpState.setReg]
          have ht4_r4 : t4.regs 4 = prefSum (j + 1) := by
            have : prefSum (j + 1) = prefSum j + cE / 2 := by simp [prefSum, List.range_succ, base, hcE_get]
            rw [this]; by_cases htk : threshEff < k <;> simp [t4, htk, t3, t2, t1, ImpState.setReg]
          have ht4_r5 : t4.regs 5 = prefM (j + 1) := by
            have : prefM (j + 1) = prefM j + if threshEff < k then 1 else 0 := by
              simp only [prefM, List.range_succ, List.filter_append, List.length_append, List.filter_cons,
                List.filter_nil, base, hk_get]
              by_cases htk : threshEff < k <;> simp [htk]
            rw [this]; by_cases htk : threshEff < k <;> simp [t4, htk, t3, t2, t1, ImpState.setReg, hsr5]
          have hmem_t4 : ∀ idx (hidx : idx < xs.length), memRead t4.mem idx = xs[idx] := by rw [ht4_mem]; exact hmem
          have hprefOk_succ : prefOk (j + 1) = (prefOk j && termOk j) := by
            simp [prefOk, List.range_succ]
          by_cases hk6 : 6 < k
          · have htok_f : termOk j = false := by
              simp only [termOk, base, hk_get]; rw [decide_eq_false (by omega)]; rfl
            let t5 := t4.setReg 1 0
            have ha1 := BImp.Run.assign (dst := 1) (e := .const 0) (s := t4) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
            have hchk := BImp.Run.ifNz_true (c := .lt (.const 6) (.reg 10))
              (e := bSeq [pauliValidateSlot 0, pauliValidateSlot 1, pauliValidateSlot 2,
                          pauliValidateSlot 3, pauliValidateSlot 4, pauliValidateSlot 5])
              (by simp [RExpr.eval, ht4_r10, hk6])
              (by simp only [RExpr.maxVal, ht4_r10, max_le_iff]; omega) ha1
            refine ⟨t5, (ht1.seq (ht2.seq (ht3.seq (ht4.seq (hchk.seq (BImp.Run.skip t5 V M)))))).mono (by simp [RExpr.steps]) le_rfl le_rfl, ?_⟩
            refine ⟨ht4_mem, ht4_out,
              by dsimp only [t5, t4]; split_ifs <;> simp [t3, t2, t1, ImpState.setReg, hsr0],
              by simp [t5, ImpState.setReg, ht4_r2],
              by dsimp only [t5, t4]; split_ifs <;> simp [t3, t2, t1, ImpState.setReg, hsr3],
              by simp [ImpState.setReg],
              by dsimp only [t5, t4]; split_ifs <;> simp [t3, t2, t1, ImpState.setReg, hsr8],
              by simp [t5, ImpState.setReg, ht4_r4],
              by simp [t5, ImpState.setReg, ht4_r5],
              by simp [t5, ImpState.setReg, hprefOk_succ, htok_f]⟩
          · have hk_le6 : k ≤ 6 := by omega
            have hVslot : max (base + 14) (max N 10) ≤ V := by omega
            let fslot (m : ℕ) (st0 : ImpState) : ImpState :=
              if m < k ∧ ¬(xs[base + 2 + 2 * m]?.getD 0 < N) then st0.setReg 1 0 else st0
            let u0 := fslot 0 t4
            let u1 := fslot 1 u0
            let u2 := fslot 2 u1
            let u3 := fslot 3 u2
            let u4 := fslot 4 u3
            let u5 := fslot 5 u4
            have hf_pres : ∀ m (st0 : ImpState),
                (fslot m st0).mem = st0.mem ∧ (fslot m st0).out = st0.out ∧
                (∀ r, r ≠ 1 → (fslot m st0).regs r = st0.regs r) ∧
                (fslot m st0).regs 1 = (if m < k ∧ ¬(xs[base + 2 + 2 * m]?.getD 0 < N) then 0 else st0.regs 1) := fun m st0 => by
              dsimp only [fslot]; split_ifs
              · exact ⟨rfl, rfl, fun r hr => by simp [ImpState.setReg, Function.update_of_ne hr], by simp [ImpState.setReg]⟩
              · exact ⟨rfl, rfl, fun _ _ => rfl, rfl⟩
            have hru0 := pauliValidateSlot_run (j := 0) (M := M) (by omega) hmem_t4 ht4_r2 ht4_r9 ht4_r10 hk_le6 hbase14 hVslot hxsV
            have hru1 := pauliValidateSlot_run (j := 1) (M := M) (by omega) (by rw [(hf_pres 0 t4).1]; exact hmem_t4)
              (by rw [(hf_pres 0 t4).2.2.1 2 (by decide)]; exact ht4_r2)
              (by rw [(hf_pres 0 t4).2.2.1 9 (by decide)]; exact ht4_r9)
              (by rw [(hf_pres 0 t4).2.2.1 10 (by decide)]; exact ht4_r10) hk_le6 hbase14 hVslot hxsV
            have hru2 := pauliValidateSlot_run (j := 2) (M := M) (by omega) (by rw [(hf_pres 1 u0).1, (hf_pres 0 t4).1]; exact hmem_t4)
              (by rw [(hf_pres 1 u0).2.2.1 2 (by decide), (hf_pres 0 t4).2.2.1 2 (by decide)]; exact ht4_r2)
              (by rw [(hf_pres 1 u0).2.2.1 9 (by decide), (hf_pres 0 t4).2.2.1 9 (by decide)]; exact ht4_r9)
              (by rw [(hf_pres 1 u0).2.2.1 10 (by decide), (hf_pres 0 t4).2.2.1 10 (by decide)]; exact ht4_r10) hk_le6 hbase14 hVslot hxsV
            have hru3 := pauliValidateSlot_run (j := 3) (M := M) (by omega) (by rw [(hf_pres 2 u1).1, (hf_pres 1 u0).1, (hf_pres 0 t4).1]; exact hmem_t4)
              (by rw [(hf_pres 2 u1).2.2.1 2 (by decide), (hf_pres 1 u0).2.2.1 2 (by decide), (hf_pres 0 t4).2.2.1 2 (by decide)]; exact ht4_r2)
              (by rw [(hf_pres 2 u1).2.2.1 9 (by decide), (hf_pres 1 u0).2.2.1 9 (by decide), (hf_pres 0 t4).2.2.1 9 (by decide)]; exact ht4_r9)
              (by rw [(hf_pres 2 u1).2.2.1 10 (by decide), (hf_pres 1 u0).2.2.1 10 (by decide), (hf_pres 0 t4).2.2.1 10 (by decide)]; exact ht4_r10) hk_le6 hbase14 hVslot hxsV
            have hru4 := pauliValidateSlot_run (j := 4) (M := M) (by omega) (by rw [(hf_pres 3 u2).1, (hf_pres 2 u1).1, (hf_pres 1 u0).1, (hf_pres 0 t4).1]; exact hmem_t4)
              (by rw [(hf_pres 3 u2).2.2.1 2 (by decide), (hf_pres 2 u1).2.2.1 2 (by decide), (hf_pres 1 u0).2.2.1 2 (by decide), (hf_pres 0 t4).2.2.1 2 (by decide)]; exact ht4_r2)
              (by rw [(hf_pres 3 u2).2.2.1 9 (by decide), (hf_pres 2 u1).2.2.1 9 (by decide), (hf_pres 1 u0).2.2.1 9 (by decide), (hf_pres 0 t4).2.2.1 9 (by decide)]; exact ht4_r9)
              (by rw [(hf_pres 3 u2).2.2.1 10 (by decide), (hf_pres 2 u1).2.2.1 10 (by decide), (hf_pres 1 u0).2.2.1 10 (by decide), (hf_pres 0 t4).2.2.1 10 (by decide)]; exact ht4_r10) hk_le6 hbase14 hVslot hxsV
            have hru5 := pauliValidateSlot_run (j := 5) (M := M) (by omega) (by rw [(hf_pres 4 u3).1, (hf_pres 3 u2).1, (hf_pres 2 u1).1, (hf_pres 1 u0).1, (hf_pres 0 t4).1]; exact hmem_t4)
              (by rw [(hf_pres 4 u3).2.2.1 2 (by decide), (hf_pres 3 u2).2.2.1 2 (by decide), (hf_pres 2 u1).2.2.1 2 (by decide), (hf_pres 1 u0).2.2.1 2 (by decide), (hf_pres 0 t4).2.2.1 2 (by decide)]; exact ht4_r2)
              (by rw [(hf_pres 4 u3).2.2.1 9 (by decide), (hf_pres 3 u2).2.2.1 9 (by decide), (hf_pres 2 u1).2.2.1 9 (by decide), (hf_pres 1 u0).2.2.1 9 (by decide), (hf_pres 0 t4).2.2.1 9 (by decide)]; exact ht4_r9)
              (by rw [(hf_pres 4 u3).2.2.1 10 (by decide), (hf_pres 3 u2).2.2.1 10 (by decide), (hf_pres 2 u1).2.2.1 10 (by decide), (hf_pres 1 u0).2.2.1 10 (by decide), (hf_pres 0 t4).2.2.1 10 (by decide)]; exact ht4_r10) hk_le6 hbase14 hVslot hxsV
            have hslots := hru0.seq (hru1.seq (hru2.seq (hru3.seq (hru4.seq (hru5.seq (BImp.Run.skip u5 V M))))))
            have hchk := BImp.Run.ifNz_false (c := .lt (.const 6) (.reg 10)) (t := .assign 1 (.const 0))
              (by simp [RExpr.eval, ht4_r10, hk6])
              (by simp only [RExpr.maxVal, ht4_r10, max_le_iff]; omega) hslots
            have hu5_r1 : u5.regs 1 = if prefOk (j + 1) then 1 else 0 := by
              rw [(hf_pres 5 u4).2.2.2, (hf_pres 4 u3).2.2.2, (hf_pres 3 u2).2.2.2,
                  (hf_pres 2 u1).2.2.2, (hf_pres 1 u0).2.2.2, (hf_pres 0 t4).2.2.2, ht4_r1, hprefOk_succ]
              have htok_iff : termOk j = true ↔ ∀ m < k, xs[base + 2 + 2 * m]?.getD 0 < N := by
                simp only [termOk, base, hk_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
                exact ⟨fun h m hm => h.2 m hm, fun h => ⟨hk_le6, h⟩⟩
              by_cases hok_all : ∀ m < k, xs[base + 2 + 2 * m]?.getD 0 < N
              · have ht_t : termOk j = true := htok_iff.mpr hok_all
                have hb0 : ¬(0 < k ∧ ¬(xs[base + 2 + 2 * 0]?.getD 0 < N)) := fun h => h.2 (hok_all 0 h.1)
                have hb1 : ¬(1 < k ∧ ¬(xs[base + 2 + 2 * 1]?.getD 0 < N)) := fun h => h.2 (hok_all 1 h.1)
                have hb2 : ¬(2 < k ∧ ¬(xs[base + 2 + 2 * 2]?.getD 0 < N)) := fun h => h.2 (hok_all 2 h.1)
                have hb3 : ¬(3 < k ∧ ¬(xs[base + 2 + 2 * 3]?.getD 0 < N)) := fun h => h.2 (hok_all 3 h.1)
                have hb4 : ¬(4 < k ∧ ¬(xs[base + 2 + 2 * 4]?.getD 0 < N)) := fun h => h.2 (hok_all 4 h.1)
                have hb5 : ¬(5 < k ∧ ¬(xs[base + 2 + 2 * 5]?.getD 0 < N)) := fun h => h.2 (hok_all 5 h.1)
                simp only [ht_t, Bool.and_true, hb0, hb1, hb2, hb3, hb4, hb5, ↓reduceIte]
              · have ht_f : termOk j = false := Bool.eq_false_iff.mpr fun h => hok_all (htok_iff.mp h)
                rw [ht_f, Bool.and_false]
                have hex : ∃ m < k, ¬(xs[base + 2 + 2 * m]?.getD 0 < N) := by
                  by_contra hall; exact hok_all fun m hm => by_contra fun hge => hall ⟨m, hm, hge⟩
                rcases hex with ⟨m, hmk, hmge⟩
                refine ite_zero_six _ ?_
                have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
                rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
                · exact Or.inl ⟨hmk, hmge⟩
                · exact Or.inr (Or.inl ⟨hmk, hmge⟩)
                · exact Or.inr (Or.inr (Or.inl ⟨hmk, hmge⟩))
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hmk, hmge⟩)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hmk, hmge⟩))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hmk, hmge⟩))))
            have hu5_reg : ∀ r, r ≠ 1 → u5.regs r = t4.regs r := fun r hr => by
              rw [(hf_pres 5 u4).2.2.1 r hr, (hf_pres 4 u3).2.2.1 r hr, (hf_pres 3 u2).2.2.1 r hr,
                  (hf_pres 2 u1).2.2.1 r hr, (hf_pres 1 u0).2.2.1 r hr, (hf_pres 0 t4).2.2.1 r hr]
            refine ⟨u5, (ht1.seq (ht2.seq (ht3.seq (ht4.seq (hchk.seq (BImp.Run.skip u5 V M)))))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, ?_⟩
            refine ⟨by change u5.mem = st.mem; rw [(hf_pres 5 u4).1, (hf_pres 4 u3).1, (hf_pres 3 u2).1, (hf_pres 2 u1).1, (hf_pres 1 u0).1, (hf_pres 0 t4).1]; exact ht4_mem,
              by change u5.out = []; rw [(hf_pres 5 u4).2.1, (hf_pres 4 u3).2.1, (hf_pres 3 u2).2.1, (hf_pres 2 u1).2.1, (hf_pres 1 u0).2.1, (hf_pres 0 t4).2.1]; exact ht4_out,
              by simp only [ImpState.setReg, Function.update_of_ne (by decide : (0 : Fin 16) ≠ 7)]; rw [hu5_reg 0 (by decide)]; by_cases htk : threshEff < k <;> simp [t4, htk, t3, t2, t1, ImpState.setReg, hsr0],
              by simp only [ImpState.setReg, Function.update_of_ne (by decide : (2 : Fin 16) ≠ 7)]; rw [hu5_reg 2 (by decide)]; exact ht4_r2,
              by simp only [ImpState.setReg, Function.update_of_ne (by decide : (3 : Fin 16) ≠ 7)]; rw [hu5_reg 3 (by decide)]; by_cases htk : threshEff < k <;> simp [t4, htk, t3, t2, t1, ImpState.setReg, hsr3],
              by simp [ImpState.setReg],
              by simp only [ImpState.setReg, Function.update_of_ne (by decide : (8 : Fin 16) ≠ 7)]; rw [hu5_reg 8 (by decide)]; by_cases htk : threshEff < k <;> simp [t4, htk, t3, t2, t1, ImpState.setReg, hsr8],
              by simp only [ImpState.setReg, Function.update_of_ne (by decide : (4 : Fin 16) ≠ 7)]; rw [hu5_reg 4 (by decide)]; exact ht4_r4,
              by simp only [ImpState.setReg, Function.update_of_ne (by decide : (5 : Fin 16) ≠ 7)]; rw [hu5_reg 5 (by decide)]; exact ht4_r5,
              by simp [ImpState.setReg, hu5_r1]⟩)
      rcases hsf with ⟨hfmem, hfout, hfr0, hfr2, hfr3, _, _, hfr4, hfr5, hfr1⟩
      have hbody := hc.seq (hd.seq (hloop.seq (BImp.Run.skip sf V M)))
      have hifEq := BImp.Run.ifNz_true (c := .eq (.add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 3)))) (.reg 0))
        (e := .assign 1 (.const 0)) (by simp [RExpr.eval, hsb0, hsb2, hsb3, hEqC]) hchkV hbody
      have hif4 := BImp.Run.ifNz_true (c := .lt (.const 3) (.reg 0)) (e := .assign 1 (.const 0)) (by simp [RExpr.eval, hr0, h3lt])
        (by simp only [RExpr.maxVal, hr0, max_le_iff]; omega)
        (ha.seq (hb.seq (hifEq.seq (BImp.Run.skip sf V M))))
      refine ⟨sf, hif4.mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, hfmem, hfout, hfr0, ?_⟩
      unfold natListToGridPauliInt?
      rw [dif_pos h4, if_pos hlenEq]
      dsimp only
      by_cases hpok : prefOk T = true
      · rw [if_pos hpok]
        refine ⟨by simp [hfr1, hpok], hfr2, by simp [hfr3]; rfl, ?_, ?_⟩
        · rw [hfr4]; simp only [prefSum, List.map_map]; congr 1
          refine List.map_congr_left fun t _ => ?_
          exact (decZ_natAbs _).symm
        · rw [hfr5]; simp only [prefM, List.filter_map, List.length_map]
          congr 1; refine List.filter_congr fun t _ => by simp [N, T]
      · have hpokF : prefOk T = false := Bool.eq_false_iff.mpr hpok
        rw [if_neg hpok]
        simp [hfr1, hpokF]
    · have hNeC : ¬(4 + (2 * N + 14 * T) = xs.length) := by omega
      let sf := sb.setReg 1 0
      have hass := BImp.Run.assign (dst := 1) (e := .const 0) (s := sb) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
      have hifEq := BImp.Run.ifNz_false (c := .eq (.add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 3)))) (.reg 0))
        (t := bSeq [
          .assign 4 (.const 0),
          .assign 5 (.const 0),
          .forLoop 7 8 (.reg 3) (bSeq [
            .assign 9 (.add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 7)))),
            .assign 4 (.add (.reg 4) (.div (.load (.reg 9)) (.const 2))),
            .assign 10 (.load (.add (.reg 9) (.const 1))),
            .ifNz (.lt (.const threshEff) (.reg 10)) (.assign 5 (.add (.reg 5) (.const 1))) .skip,
            .ifNz (.lt (.const 6) (.reg 10))
              (.assign 1 (.const 0))
              (bSeq [pauliValidateSlot 0, pauliValidateSlot 1, pauliValidateSlot 2,
                     pauliValidateSlot 3, pauliValidateSlot 4, pauliValidateSlot 5])
          ])])
        (by simp [RExpr.eval, hsb0, hsb2, hsb3, hNeC]) hchkV hass
      have hif4 := BImp.Run.ifNz_true (c := .lt (.const 3) (.reg 0)) (e := .assign 1 (.const 0)) (by simp [RExpr.eval, hr0, h3lt])
        (by simp only [RExpr.maxVal, hr0, max_le_iff]; omega)
        (ha.seq (hb.seq (hifEq.seq (BImp.Run.skip sf V M))))
      refine ⟨sf, hif4.mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, rfl, hout,
        by simp [sf, hsb0, ImpState.setReg], ?_⟩
      have hnone : natListToGridPauliInt? xs = none := by
        unfold natListToGridPauliInt?; rw [dif_pos h4, if_neg hlenEq]
      rw [hnone]; simp [sf, ImpState.setReg]
  · have h3nlt : ¬(3 < xs.length) := by omega
    let sf := st.setReg 1 0
    have hass := BImp.Run.assign (dst := 1) (e := .const 0) (s := st) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
    have hif4 := BImp.Run.ifNz_false (c := .lt (.const 3) (.reg 0)) (t := bSeq [
      .assign 2 (.load (.const 0)),
      .assign 3 (.load (.const 1)),
      .ifNz (.eq (.add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 3)))) (.reg 0))
        (bSeq [
          .assign 4 (.const 0),
          .assign 5 (.const 0),
          .forLoop 7 8 (.reg 3) (bSeq [
            .assign 9 (.add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 7)))),
            .assign 4 (.add (.reg 4) (.div (.load (.reg 9)) (.const 2))),
            .assign 10 (.load (.add (.reg 9) (.const 1))),
            .ifNz (.lt (.const threshEff) (.reg 10)) (.assign 5 (.add (.reg 5) (.const 1))) .skip,
            .ifNz (.lt (.const 6) (.reg 10))
              (.assign 1 (.const 0))
              (bSeq [pauliValidateSlot 0, pauliValidateSlot 1, pauliValidateSlot 2,
                     pauliValidateSlot 3, pauliValidateSlot 4, pauliValidateSlot 5])
          ])
        ])
        (.assign 1 (.const 0))])
      (by simp [RExpr.eval, hr0, h3nlt])
      (by simp only [RExpr.maxVal, hr0, max_le_iff]; omega) hass
    refine ⟨sf, hif4.mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, rfl, hout,
      by simp [sf, hr0, ImpState.setReg], ?_⟩
    have hnone : natListToGridPauliInt? xs = none := by
      unfold natListToGridPauliInt?; rw [dif_neg h4]
    rw [hnone]; simp [sf, ImpState.setReg]

/-- Emit a 0-op constant Pauli term `[coeff, 0, 0, ..., 0]` (14 words). -/
def emitConstPauliTerm14 (coeffE : RExpr) : BImp :=
  pushOutList [coeffE, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0,
               .const 0, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0]

lemma emitConstPauliTerm14_ok (coeffE : RExpr) (hd : coeffE.depth ≤ 7) :
    (emitConstPauliTerm14 coeffE).ok = true := by
  refine pushOutList_ok _ ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hd
  all_goals simp [RExpr.depth]

lemma emitConstPauliTerm14_run {coeffE : RExpr} {s : ImpState} {base : ℕ} {acc : List ℕ} {c : ℤ} {V M : ℕ}
    (hr13 : s.regs 13 = base) (hr14 : s.regs 14 = acc.length)
    (h14 : coeffE.noReg 14 = true) (hnl : coeffE.noLoad = true)
    (hc : coeffE.eval s.regs s.mem = encZ c) (hcV : coeffE.maxVal s.regs s.mem ≤ V)
    (hblV : base + acc.length + 14 ≤ V) (hblM : base + acc.length + 14 ≤ M)
    (hmo : ∀ j (hj : j < acc.length), memRead s.mem (base + j) = acc[j]) :
    ∃ s' : ImpState,
      (emitConstPauliTerm14 coeffE).Run s s' (coeffE.steps + 130) V M ∧
      s'.out = s.out ∧
      s'.regs 14 = (acc ++ pauliTermIntToNats ⟨c, []⟩).length ∧
      (∀ r, r ≠ 14 → s'.regs r = s.regs r) ∧
      (∀ j, j < base → memRead s'.mem j = memRead s.mem j) ∧
      (∀ j (hj : j < (acc ++ pauliTermIntToNats ⟨c, []⟩).length),
        memRead s'.mem (base + j) = (acc ++ pauliTermIntToNats ⟨c, []⟩)[j]) := by
  obtain ⟨s', hrun, ho, hr14', hregs, hlo, hhi⟩ := pushOutList_run_append
    [coeffE, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0,
     .const 0, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0]
    s base acc (pauliTermIntToNats ⟨c, []⟩) V M hr13 hr14
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h14 | rfl)
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hnl | rfl)
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hcV | simp [RExpr.maxVal])
    (by simp [pauliTermIntToNats, RExpr.eval, hc]) hblV hblM hmo
  exact ⟨s', hrun.mono (by simp only [RExpr.steps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) le_rfl le_rfl, ho, hr14', hregs, hlo, hhi⟩

/-- Emit a 1-op Pauli term `[coeff, 1, q, b, 0, ..., 0]` (14 words). -/
def emitSinglePauliTerm14 (coeffE qE : RExpr) (b : Bool) : BImp :=
  pushOutList [coeffE, .const 1, qE, .const (if b then 1 else 0),
               .const 0, .const 0, .const 0, .const 0, .const 0, .const 0,
               .const 0, .const 0, .const 0, .const 0]

lemma emitSinglePauliTerm14_ok (coeffE qE : RExpr) (b : Bool)
    (hd1 : coeffE.depth ≤ 7) (hd2 : qE.depth ≤ 7) :
    (emitSinglePauliTerm14 coeffE qE b).ok = true := by
  refine pushOutList_ok _ ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hd1
  · simp [RExpr.depth]
  · exact hd2
  all_goals simp [RExpr.depth]

lemma emitSinglePauliTerm14_run {coeffE qE : RExpr} {b : Bool} {s : ImpState} {base q : ℕ}
    {acc : List ℕ} {c : ℤ} {V M : ℕ}
    (hr13 : s.regs 13 = base) (hr14 : s.regs 14 = acc.length)
    (h14c : coeffE.noReg 14 = true) (hnlc : coeffE.noLoad = true)
    (h14q : qE.noReg 14 = true) (hnlq : qE.noLoad = true)
    (hc : coeffE.eval s.regs s.mem = encZ c) (hcV : coeffE.maxVal s.regs s.mem ≤ V)
    (hq : qE.eval s.regs s.mem = q) (hqV : qE.maxVal s.regs s.mem ≤ V)
    (h1V : 1 ≤ V) (hblV : base + acc.length + 14 ≤ V) (hblM : base + acc.length + 14 ≤ M)
    (hmo : ∀ j (hj : j < acc.length), memRead s.mem (base + j) = acc[j]) :
    ∃ s' : ImpState,
      (emitSinglePauliTerm14 coeffE qE b).Run s s' (coeffE.steps + qE.steps + 130) V M ∧
      s'.out = s.out ∧
      s'.regs 14 = (acc ++ pauliTermIntToNats ⟨c, [(q, b)]⟩).length ∧
      (∀ r, r ≠ 14 → s'.regs r = s.regs r) ∧
      (∀ j, j < base → memRead s'.mem j = memRead s.mem j) ∧
      (∀ j (hj : j < (acc ++ pauliTermIntToNats ⟨c, [(q, b)]⟩).length),
        memRead s'.mem (base + j) = (acc ++ pauliTermIntToNats ⟨c, [(q, b)]⟩)[j]) := by
  obtain ⟨s', hrun, ho, hr14', hregs, hlo, hhi⟩ := pushOutList_run_append
    [coeffE, .const 1, qE, .const (if b then 1 else 0),
     .const 0, .const 0, .const 0, .const 0, .const 0, .const 0,
     .const 0, .const 0, .const 0, .const 0]
    s base acc (pauliTermIntToNats ⟨c, [(q, b)]⟩) V M hr13 hr14
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h14c | exact h14q | rfl)
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hnlc | exact hnlq | rfl)
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hcV
        · simp [RExpr.maxVal, h1V]
        · exact hqV
        · cases b <;> simp [RExpr.maxVal, h1V]
        all_goals simp [RExpr.maxVal])
    (by cases b <;> simp [pauliTermIntToNats, RExpr.eval, hc, hq]) hblV hblM hmo
  exact ⟨s', hrun.mono (by simp only [RExpr.steps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) le_rfl le_rfl, ho, hr14', hregs, hlo, hhi⟩

/-- Emit one `(q, b)` operand pair for slot `m` of a slice starting at `startOff` from `mem[rBase + 2 + 2*(startOff+m)..]`,
    emitting `(0, 0)` if `m ≥ lenE`. -/
def emitSliceSlot (rBase : Fin 16) (startOff m : ℕ) (lenE : RExpr) : BImp :=
  .ifNz (.lt (.const m) lenE)
    (bSeq [
      pushOut (.load (.add (.reg rBase) (.const (2 + 2 * (startOff + m))))),
      pushOut (.lt (.const 0) (.load (.add (.reg rBase) (.const (3 + 2 * (startOff + m))))))
    ])
    (bSeq [pushOut (.const 0), pushOut (.const 0)])

lemma emitSliceSlot_ok (rBase : Fin 16) (startOff m : ℕ) (lenE : RExpr) (hd : lenE.depth ≤ 6) :
    (emitSliceSlot rBase startOff m lenE).ok = true := by
  simp [emitSliceSlot, bSeq, pushOut, BImp.ok, RExpr.depth]; omega

/-- Emit a 14-word Pauli term with optional prepended `(qMedE, medB)` and a slice of length `lenE`
    starting at `startOff` from the input term stored at `mem[rBase .. rBase + 13]`!
    Note: `rBase ≠ 14`, `coeffE, qMedE, lenE` do not reference `r14` and `rBase + 14 ≤ base`. -/
def emitSlicePauliTerm14 (rBase : Fin 16) (coeffE : RExpr) (hasMed : Bool) (qMedE : RExpr) (medB : Bool)
    (startOff : ℕ) (lenE : RExpr) : BImp :=
  if hasMed then
    bSeq [
      pushOut coeffE,
      pushOut (.add (.const 1) lenE),
      pushOut qMedE,
      pushOut (.const (if medB then 1 else 0)),
      emitSliceSlot rBase startOff 0 lenE,
      emitSliceSlot rBase startOff 1 lenE,
      emitSliceSlot rBase startOff 2 lenE,
      emitSliceSlot rBase startOff 3 lenE,
      emitSliceSlot rBase startOff 4 lenE
    ]
  else
    bSeq [
      pushOut coeffE,
      pushOut lenE,
      emitSliceSlot rBase startOff 0 lenE,
      emitSliceSlot rBase startOff 1 lenE,
      emitSliceSlot rBase startOff 2 lenE,
      emitSliceSlot rBase startOff 3 lenE,
      emitSliceSlot rBase startOff 4 lenE,
      emitSliceSlot rBase startOff 5 lenE
    ]

lemma emitSlicePauliTerm14_ok (rBase : Fin 16) (coeffE : RExpr) (hasMed : Bool) (qMedE : RExpr) (medB : Bool)
    (startOff : ℕ) (lenE : RExpr)
    (hdc : coeffE.depth ≤ 7) (hdq : qMedE.depth ≤ 7) (hdl : lenE.depth ≤ 6) :
    (emitSlicePauliTerm14 rBase coeffE hasMed qMedE medB startOff lenE).ok = true := by
  unfold emitSlicePauliTerm14
  have h1 : (pushOut (.add (.const 1) lenE)).ok = true := pushOut_ok _ (by simp [RExpr.depth]; omega)
  have h2 : (pushOut lenE).ok = true := pushOut_ok _ (by omega)
  cases hasMed <;> simp [bSeq, pushOut_ok, emitSliceSlot_ok, RExpr.depth, BImp.ok, hdc, hdq, hdl, h1, h2]

lemma emitSliceSlot_run {rBase : Fin 16} {startOff m : ℕ} {lenE : RExpr}
    {s : ImpState} {xs : List ℕ} {tBase outBase sliceLen V M : ℕ} {acc : List ℕ}
    (hrBase14 : rBase ≠ 14) (hm : m ≤ 5)
    (hrBase : s.regs rBase = tBase) (hr13 : s.regs 13 = outBase) (hr14 : s.regs 14 = acc.length)
    (htBase_le : tBase + 14 ≤ outBase) (htBase_xs : tBase + 14 ≤ xs.length)
    (hmem_in : ∀ idx (hidx : idx < xs.length), memRead s.mem idx = xs[idx])
    (hmem_out : ∀ j (hj : j < acc.length), memRead s.mem (outBase + j) = acc[j])
    (hlenE : lenE.eval s.regs s.mem = sliceLen) (hlenV : lenE.maxVal s.regs s.mem ≤ V)
    (hsm : startOff + sliceLen ≤ 6) (hxsV : ∀ x ∈ xs, x ≤ V)
    (hV : max (outBase + acc.length + 2) (max (tBase + 14) 10) ≤ V)
    (hM : outBase + acc.length + 2 ≤ M) :
    let pair : List ℕ :=
      if m < sliceLen then
        [xs[tBase + 2 + 2 * (startOff + m)]?.getD 0,
         if xs[tBase + 2 + 2 * (startOff + m) + 1]?.getD 0 != 0 then 1 else 0]
      else [0, 0]
    ∃ s' : ImpState,
      (emitSliceSlot rBase startOff m lenE).Run s s' (lenE.steps + 40) V M ∧
      s'.out = s.out ∧
      s'.regs 14 = (acc ++ pair).length ∧
      (∀ r, r ≠ 14 → s'.regs r = s.regs r) ∧
      (∀ j, j < outBase → memRead s'.mem j = memRead s.mem j) ∧
      (∀ j (hj : j < (acc ++ pair).length), memRead s'.mem (outBase + j) = (acc ++ pair)[j]) := by
  intro pair
  unfold emitSliceSlot
  have hcondV : (RExpr.lt (.const m) lenE).maxVal s.regs s.mem ≤ V := by
    simp only [RExpr.maxVal, RExpr.eval, hlenE, max_le_iff]
    exact ⟨⟨by omega, hlenV⟩, by omega⟩
  by_cases hml : m < sliceLen
  · have hidxQ : tBase + (2 + 2 * (startOff + m)) < xs.length := by omega
    have hidxB : tBase + (3 + 2 * (startOff + m)) < xs.length := by omega
    have hq_eq : xs[tBase + 2 + 2 * (startOff + m)]?.getD 0 = xs[tBase + (2 + 2 * (startOff + m))]'hidxQ := by
      rw [show tBase + 2 + 2 * (startOff + m) = tBase + (2 + 2 * (startOff + m)) by omega,
        List.getElem?_eq_getElem hidxQ]; rfl
    have hb_eq : xs[tBase + 2 + 2 * (startOff + m) + 1]?.getD 0 = xs[tBase + (3 + 2 * (startOff + m))]'hidxB := by
      rw [show tBase + 2 + 2 * (startOff + m) + 1 = tBase + (3 + 2 * (startOff + m)) by omega,
        List.getElem?_eq_getElem hidxB]; rfl
    set qv := xs[tBase + (2 + 2 * (startOff + m))]'hidxQ
    set bv := xs[tBase + (3 + 2 * (startOff + m))]'hidxB
    have hqvV : qv ≤ V := hxsV qv (List.getElem_mem hidxQ)
    have hbvV : bv ≤ V := hxsV bv (List.getElem_mem hidxB)
    have hpair_eq : pair = [qv, if 0 < bv then 1 else 0] := by
      simp only [pair, hml, ↓reduceIte, hq_eq, hb_eq, bne_iff_ne, ne_eq]
      congr 1; by_cases h0 : bv = 0 <;> simp [h0]
    have hldQ : memRead s.mem (tBase + (2 + 2 * (startOff + m))) = qv := hmem_in _ hidxQ
    have h1 := pushOut_run (e := .load (.add (.reg rBase) (.const (2 + 2 * (startOff + m)))))
      (s := s) (base := outBase) (len := acc.length) (val := qv) (V := V) (M := M) hr13 hr14
      (by simp [RExpr.eval, hrBase, hldQ])
      (by simp only [RExpr.maxVal, RExpr.eval, hrBase, hldQ, max_le_iff]; omega) (by omega) (by omega)
    let s1 := ({ s with mem := memWrite s.mem (outBase + acc.length) qv }).setReg 14 (acc.length + 1)
    have hs1_in : memRead s1.mem (tBase + (3 + 2 * (startOff + m))) = bv := by
      dsimp only [s1, ImpState.setReg]
      rw [memRead_memWrite_ne s.mem (by omega)]
      exact hmem_in _ hidxB
    have hs1_rBase : s1.regs rBase = tBase := by
      simp [s1, ImpState.setReg, Function.update_of_ne hrBase14, hrBase]
    have h2 := pushOut_run (e := .lt (.const 0) (.load (.add (.reg rBase) (.const (3 + 2 * (startOff + m))))))
      (s := s1) (base := outBase) (len := acc.length + 1) (val := if 0 < bv then 1 else 0) (V := V) (M := M)
      (by simp [s1, ImpState.setReg, hr13]) (by simp [s1, ImpState.setReg])
      (by simp [RExpr.eval, hs1_rBase, hs1_in])
      (by simp only [RExpr.maxVal, RExpr.eval, hs1_rBase, hs1_in, max_le_iff]; omega) (by omega) (by omega)
    let s2 := ({ s1 with mem := memWrite s1.mem (outBase + (acc.length + 1)) (if 0 < bv then 1 else 0) }).setReg 14 (acc.length + 2)
    have hbr := h1.seq (h2.seq (BImp.Run.skip s2 V M))
    have hif := BImp.Run.ifNz_true (e := bSeq [pushOut (.const 0), pushOut (.const 0)])
      (by simp [RExpr.eval, hlenE, hml]) hcondV hbr
    refine ⟨s2, hif.mono (by simp [RExpr.steps]; omega) le_rfl le_rfl, rfl,
      by simp [s2, ImpState.setReg, hpair_eq],
      fun r hr => by simp [s2, s1, ImpState.setReg, Function.update_of_ne hr],
      fun j hj => by
        dsimp only [s2, s1, ImpState.setReg]
        rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)],
      fun j hj => ?_⟩
    simp only [hpair_eq] at hj ⊢
    by_cases hja : j < acc.length
    · rw [List.getElem_append_left hja]
      dsimp only [s2, s1, ImpState.setReg]
      rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]
      exact hmem_out j hja
    · rw [List.getElem_append_right (by omega)]
      have hcases : j = acc.length ∨ j = acc.length + 1 := by simp only [List.length_append, List.length_cons, List.length_nil] at hj; omega
      rcases hcases with rfl | rfl
      · simp only [Nat.sub_self, List.getElem_cons_zero]
        dsimp only [s2, s1, ImpState.setReg]
        rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_self]
      · simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
        dsimp only [s2, s1, ImpState.setReg]
        rw [memRead_memWrite_self]
  · have hpair_eq : pair = [0, 0] := by simp [pair, hml]
    have h1 := pushOut_run (e := .const 0) (s := s) (base := outBase) (len := acc.length) (val := 0) (V := V) (M := M)
      hr13 hr14 rfl (by simp [RExpr.maxVal]) (by omega) (by omega)
    let s1 := ({ s with mem := memWrite s.mem (outBase + acc.length) 0 }).setReg 14 (acc.length + 1)
    have h2 := pushOut_run (e := .const 0) (s := s1) (base := outBase) (len := acc.length + 1) (val := 0) (V := V) (M := M)
      (by simp [s1, ImpState.setReg, hr13]) (by simp [s1, ImpState.setReg]) rfl (by simp [RExpr.maxVal]) (by omega) (by omega)
    let s2 := ({ s1 with mem := memWrite s1.mem (outBase + (acc.length + 1)) 0 }).setReg 14 (acc.length + 2)
    have hbr := h1.seq (h2.seq (BImp.Run.skip s2 V M))
    have hif := BImp.Run.ifNz_false (t := bSeq [
      pushOut (.load (.add (.reg rBase) (.const (2 + 2 * (startOff + m))))),
      pushOut (.lt (.const 0) (.load (.add (.reg rBase) (.const (3 + 2 * (startOff + m))))))])
      (by simp [RExpr.eval, hlenE, hml]) hcondV hbr
    refine ⟨s2, hif.mono (by simp [RExpr.steps]; omega) le_rfl le_rfl, rfl,
      by simp [s2, ImpState.setReg, hpair_eq],
      fun r hr => by simp [s2, s1, ImpState.setReg, Function.update_of_ne hr],
      fun j hj => by
        dsimp only [s2, s1, ImpState.setReg]
        rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)],
      fun j hj => ?_⟩
    simp only [hpair_eq] at hj ⊢
    by_cases hja : j < acc.length
    · rw [List.getElem_append_left hja]
      dsimp only [s2, s1, ImpState.setReg]
      rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]
      exact hmem_out j hja
    · rw [List.getElem_append_right (by omega)]
      have hcases : j = acc.length ∨ j = acc.length + 1 := by simp only [List.length_append, List.length_cons, List.length_nil] at hj; omega
      rcases hcases with rfl | rfl
      · simp only [Nat.sub_self, List.getElem_cons_zero]
        dsimp only [s2, s1, ImpState.setReg]
        rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_self]
      · simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
        dsimp only [s2, s1, ImpState.setReg]
        rw [memRead_memWrite_self]

/-- Helper: `pauliTermIntToNats` for a slice of length `sliceLen` from `xs[tBase..]` with optional prepended `(qMed, medB)`. -/
lemma emitSlicePauliTerm14_run {rBase : Fin 16} {coeffE qMedE lenE : RExpr} {hasMed medB : Bool}
    {startOff : ℕ} {s : ImpState} {xs : List ℕ} {tBase outBase qMed sliceLen V M : ℕ}
    {acc : List ℕ} {c : ℤ}
    (hrBase14 : rBase ≠ 14) (hrBase : s.regs rBase = tBase)
    (hr13 : s.regs 13 = outBase) (hr14 : s.regs 14 = acc.length)
    (hxs_out : xs.length ≤ outBase) (htBase_xs : tBase + 14 ≤ xs.length)
    (hmem_in : ∀ idx (hidx : idx < xs.length), memRead s.mem idx = xs[idx])
    (hmem_out : ∀ j (hj : j < acc.length), memRead s.mem (outBase + j) = acc[j])
    (h14c : coeffE.noReg 14 = true) (hnlc : coeffE.noLoad = true)
    (hc : coeffE.eval s.regs s.mem = encZ c) (hcV : coeffE.maxVal s.regs s.mem ≤ V)
    (h14q : qMedE.noReg 14 = true) (hnlq : qMedE.noLoad = true)
    (hq : qMedE.eval s.regs s.mem = qMed) (hqV : qMedE.maxVal s.regs s.mem ≤ V)
    (h14l : lenE.noReg 14 = true) (hnll : lenE.noLoad = true)
    (hl : lenE.eval s.regs s.mem = sliceLen) (hlV : lenE.maxVal s.regs s.mem ≤ V)
    (hsm : startOff + sliceLen ≤ 6) (hmedLen : hasMed = true → sliceLen ≤ 5)
    (hxsV : ∀ x ∈ xs, x ≤ V)
    (hV : max (outBase + acc.length + 14) (max (tBase + 14) 10) ≤ V)
    (hM : outBase + acc.length + 14 ≤ M) :
    let sliceOps : List (ℕ × Bool) := (List.range sliceLen).map fun m =>
      (xs[tBase + 2 + 2 * (startOff + m)]?.getD 0, xs[tBase + 2 + 2 * (startOff + m) + 1]?.getD 0 != 0)
    let fullOps : List (ℕ × Bool) := if hasMed then (qMed, medB) :: sliceOps else sliceOps
    ∃ s' : ImpState,
      (emitSlicePauliTerm14 rBase coeffE hasMed qMedE medB startOff lenE).Run s s'
        (coeffE.steps + qMedE.steps + 7 * lenE.steps + 320) V M ∧
      s'.out = s.out ∧
      s'.regs 14 = (acc ++ pauliTermIntToNats ⟨c, fullOps⟩).length ∧
      (∀ r, r ≠ 14 → s'.regs r = s.regs r) ∧
      (∀ j, j < outBase → memRead s'.mem j = memRead s.mem j) ∧
      (∀ j (hj : j < (acc ++ pauliTermIntToNats ⟨c, fullOps⟩).length),
        memRead s'.mem (outBase + j) = (acc ++ pauliTermIntToNats ⟨c, fullOps⟩)[j]) := by
  intro sliceOps fullOps
  have htBase_le : tBase + 14 ≤ outBase := le_trans htBase_xs hxs_out
  let pairOf (m : ℕ) : List ℕ :=
    if m < sliceLen then
      [xs[tBase + 2 + 2 * (startOff + m)]?.getD 0,
       if xs[tBase + 2 + 2 * (startOff + m) + 1]?.getD 0 != 0 then 1 else 0]
    else [0, 0]
  have hslot_step : ∀ (m : ℕ) (_hm : m ≤ 5) (st0 : ImpState) (acc0 : List ℕ),
      st0.regs rBase = tBase → st0.regs 13 = outBase → st0.regs 14 = acc0.length →
      (∀ r, r ≠ 14 → st0.regs r = s.regs r) →
      (∀ j, j < outBase → memRead st0.mem j = memRead s.mem j) →
      (∀ j (hj : j < acc0.length), memRead st0.mem (outBase + j) = acc0[j]) →
      acc0.length + 2 ≤ acc.length + 14 →
      ∃ st1 : ImpState,
        (emitSliceSlot rBase startOff m lenE).Run st0 st1 (lenE.steps + 40) V M ∧
        st1.out = st0.out ∧ st1.regs 14 = (acc0 ++ pairOf m).length ∧
        (∀ r, r ≠ 14 → st1.regs r = s.regs r) ∧
        (∀ j, j < outBase → memRead st1.mem j = memRead s.mem j) ∧
        (∀ j (hj : j < (acc0 ++ pairOf m).length), memRead st1.mem (outBase + j) = (acc0 ++ pairOf m)[j]) := by
    intro m hm st0 acc0 hrb h13 h14 hregs hlo hmo hlen_le
    have hregs_eq : st0.regs = Function.update s.regs 14 acc0.length := by
      funext r; by_cases hr : r = 14
      · subst hr; simpa using h14
      · simp [Function.update_of_ne hr, hregs r hr]
    have hlenE0 : lenE.eval st0.regs st0.mem = sliceLen := by
      rw [hregs_eq, lenE.noReg_eval 14 h14l, lenE.noLoad_eval hnll s.regs st0.mem s.mem]; exact hl
    have hlenV0 : lenE.maxVal st0.regs st0.mem ≤ V := by
      rw [hregs_eq, lenE.noReg_maxVal 14 h14l, lenE.noLoad_maxVal hnll s.regs st0.mem s.mem]; exact hlV
    have hin0 : ∀ idx (hidx : idx < xs.length), memRead st0.mem idx = xs[idx] := fun idx hidx => by
      rw [hlo idx (by omega)]; exact hmem_in idx hidx
    obtain ⟨st1, hrun, ho, hr14', hregs1, hlo1, hhi1⟩ := emitSliceSlot_run (rBase := rBase)
      (startOff := startOff) (m := m) (lenE := lenE) (V := V) (M := M) hrBase14 hm hrb h13 h14 htBase_le htBase_xs hin0 hmo hlenE0 hlenV0 hsm hxsV
      (by omega) (by omega)
    exact ⟨st1, hrun, ho, hr14', fun r hr => by rw [hregs1 r hr, hregs r hr],
      fun j hj => by rw [hlo1 j hj, hlo j hj], hhi1⟩
  have hgetSlice : ∀ m,
      (match sliceOps[m]? with | some (q, _) => q | none => 0) = (if m < sliceLen then xs[tBase + 2 + 2 * (startOff + m)]?.getD 0 else 0) ∧
      (match sliceOps[m]? with | some (_, true) => 1 | _ => 0) = (if m < sliceLen then (if xs[tBase + 2 + 2 * (startOff + m) + 1]?.getD 0 != 0 then 1 else 0) else 0) := by
    intro m
    by_cases hml : m < sliceLen
    · have hm : m < sliceOps.length := by simp [sliceOps, hml]
      have hget : sliceOps[m]? = some (xs[tBase + 2 + 2 * (startOff + m)]?.getD 0,
          xs[tBase + 2 + 2 * (startOff + m) + 1]?.getD 0 != 0) := by
        rw [List.getElem?_eq_getElem hm]; simp [sliceOps]
      rw [hget]; simp only [hml, ↓reduceIte, true_and]
      cases (xs[tBase + 2 + 2 * (startOff + m) + 1]?.getD 0 != 0) <;> rfl
    · have hget : sliceOps[m]? = none := List.getElem?_eq_none (by simp [sliceOps]; omega)
      rw [hget]; simp [hml]
  have hpair_eq_get : ∀ m, pairOf m =
      [match sliceOps[m]? with | some (q, _) => q | none => 0,
       match sliceOps[m]? with | some (_, true) => 1 | _ => 0] := fun m => by
    rw [(hgetSlice m).1, (hgetSlice m).2]
    dsimp only [pairOf]; split_ifs <;> rfl
  unfold emitSlicePauliTerm14
  cases hasMed
  · -- `hasMed = false`: 2 header words + 6 slots!
    let hdr : List ℕ := [encZ c, sliceLen]
    have h0 := pushOut_run (e := coeffE) (s := s) (base := outBase) (len := acc.length) (val := encZ c) (V := V) (M := M)
      hr13 hr14 hc hcV (by omega) (by omega)
    let s0 := ({ s with mem := memWrite s.mem (outBase + acc.length) (encZ c) }).setReg 14 (acc.length + 1)
    have hs0_lenE : lenE.eval s0.regs s0.mem = sliceLen := by
      change lenE.eval (Function.update s.regs 14 (acc.length + 1)) _ = sliceLen
      rw [lenE.noReg_eval 14 h14l, lenE.noLoad_eval hnll s.regs _ s.mem]; exact hl
    have hs0_lenV : lenE.maxVal s0.regs s0.mem ≤ V := by
      change lenE.maxVal (Function.update s.regs 14 (acc.length + 1)) _ ≤ V
      rw [lenE.noReg_maxVal 14 h14l, lenE.noLoad_maxVal hnll s.regs _ s.mem]; exact hlV
    have h1 := pushOut_run (e := lenE) (s := s0) (base := outBase) (len := acc.length + 1) (val := sliceLen) (V := V) (M := M)
      (by simp [s0, ImpState.setReg, hr13]) (by simp [s0, ImpState.setReg]) hs0_lenE hs0_lenV (by omega) (by omega)
    let s1 := ({ s0 with mem := memWrite s0.mem (outBase + (acc.length + 1)) sliceLen }).setReg 14 (acc.length + 2)
    have hs1_regs : ∀ r, r ≠ 14 → s1.regs r = s.regs r := fun r hr => by simp [s1, s0, ImpState.setReg, Function.update_of_ne hr]
    have hs1_lo : ∀ j, j < outBase → memRead s1.mem j = memRead s.mem j := fun j hj => by
      dsimp only [s1, s0, ImpState.setReg]; rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]
    have hs1_mo : ∀ j (hj : j < (acc ++ hdr).length), memRead s1.mem (outBase + j) = (acc ++ hdr)[j] := fun j hj => by
      by_cases hja : j < acc.length
      · rw [List.getElem_append_left hja]; dsimp only [s1, s0, ImpState.setReg]
        rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]; exact hmem_out j hja
      · rw [List.getElem_append_right (by omega)]
        have hcases : j = acc.length ∨ j = acc.length + 1 := by simp only [hdr, List.length_append, List.length_cons, List.length_nil] at hj; omega
        rcases hcases with rfl | rfl
        · simp only [hdr, Nat.sub_self, List.getElem_cons_zero]; dsimp only [s1, s0, ImpState.setReg]
          rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_self]
        · simp only [hdr, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
          dsimp only [s1, s0, ImpState.setReg]; rw [memRead_memWrite_self]
    have hlen_p : ∀ m, (pairOf m).length = 2 := fun m => by dsimp only [pairOf]; split_ifs <;> rfl
    obtain ⟨u0, hu0, ho0, h140, hrg0, hlo0, hmo0⟩ := hslot_step 0 (by omega) s1 (acc ++ hdr)
      (by rw [hs1_regs rBase hrBase14, hrBase]) (by rw [hs1_regs 13 (by decide), hr13])
      (by simp [s1, ImpState.setReg, hdr]) hs1_regs hs1_lo hs1_mo (by simp [hdr])
    obtain ⟨u1, hu1, ho1, h141, hrg1, hlo1, hmo1⟩ := hslot_step 1 (by omega) u0 (acc ++ hdr ++ pairOf 0)
      (by rw [hrg0 rBase hrBase14, hrBase]) (by rw [hrg0 13 (by decide), hr13]) h140 hrg0 hlo0 hmo0 (by simp [hdr, hlen_p])
    obtain ⟨u2, hu2, ho2, h142, hrg2, hlo2, hmo2⟩ := hslot_step 2 (by omega) u1 (acc ++ hdr ++ pairOf 0 ++ pairOf 1)
      (by rw [hrg1 rBase hrBase14, hrBase]) (by rw [hrg1 13 (by decide), hr13]) h141 hrg1 hlo1 hmo1 (by simp [hdr, hlen_p])
    obtain ⟨u3, hu3, ho3, h143, hrg3, hlo3, hmo3⟩ := hslot_step 3 (by omega) u2 (acc ++ hdr ++ pairOf 0 ++ pairOf 1 ++ pairOf 2)
      (by rw [hrg2 rBase hrBase14, hrBase]) (by rw [hrg2 13 (by decide), hr13]) h142 hrg2 hlo2 hmo2 (by simp [hdr, hlen_p])
    obtain ⟨u4, hu4, ho4, h144, hrg4, hlo4, hmo4⟩ := hslot_step 4 (by omega) u3 (acc ++ hdr ++ pairOf 0 ++ pairOf 1 ++ pairOf 2 ++ pairOf 3)
      (by rw [hrg3 rBase hrBase14, hrBase]) (by rw [hrg3 13 (by decide), hr13]) h143 hrg3 hlo3 hmo3 (by simp [hdr, hlen_p])
    obtain ⟨u5, hu5, ho5, h145, hrg5, hlo5, hmo5⟩ := hslot_step 5 (by omega) u4 (acc ++ hdr ++ pairOf 0 ++ pairOf 1 ++ pairOf 2 ++ pairOf 3 ++ pairOf 4)
      (by rw [hrg4 rBase hrBase14, hrBase]) (by rw [hrg4 13 (by decide), hr13]) h144 hrg4 hlo4 hmo4 (by simp [hdr, hlen_p])
    have heq_acc : acc ++ hdr ++ pairOf 0 ++ pairOf 1 ++ pairOf 2 ++ pairOf 3 ++ pairOf 4 ++ pairOf 5 =
        acc ++ pauliTermIntToNats ⟨c, sliceOps⟩ := by
      simp only [List.append_assoc]; congr 1
      simp only [hdr, hpair_eq_get, pauliTermIntToNats, sliceOps, List.length_map, List.length_range,
        List.cons_append, List.nil_append]; rfl
    refine ⟨u5, (h0.seq (h1.seq (hu0.seq (hu1.seq (hu2.seq (hu3.seq (hu4.seq (hu5.seq (BImp.Run.skip u5 V M))))))))).mono
      (by omega) le_rfl le_rfl,
      by rw [ho5, ho4, ho3, ho2, ho1, ho0]; rfl,
      by rw [h145, heq_acc]; rfl, hrg5, hlo5,
      fun j hj => by
        have hj' : j < (acc ++ hdr ++ pairOf 0 ++ pairOf 1 ++ pairOf 2 ++ pairOf 3 ++ pairOf 4 ++ pairOf 5).length := by rwa [heq_acc]
        rw [hmo5 j hj']; congr 1⟩
  · -- `hasMed = true`: 4 header words + 5 slots!
    let hdr : List ℕ := [encZ c, 1 + sliceLen, qMed, if medB then 1 else 0]
    have h0 := pushOut_run (e := coeffE) (s := s) (base := outBase) (len := acc.length) (val := encZ c) (V := V) (M := M)
      hr13 hr14 hc hcV (by omega) (by omega)
    let s0 := ({ s with mem := memWrite s.mem (outBase + acc.length) (encZ c) }).setReg 14 (acc.length + 1)
    have hs0_lenE : lenE.eval s0.regs s0.mem = sliceLen := by
      change lenE.eval (Function.update s.regs 14 (acc.length + 1)) _ = sliceLen
      rw [lenE.noReg_eval 14 h14l, lenE.noLoad_eval hnll s.regs _ s.mem]; exact hl
    have hs0_lenV : lenE.maxVal s0.regs s0.mem ≤ V := by
      change lenE.maxVal (Function.update s.regs 14 (acc.length + 1)) _ ≤ V
      rw [lenE.noReg_maxVal 14 h14l, lenE.noLoad_maxVal hnll s.regs _ s.mem]; exact hlV
    have h1 := pushOut_run (e := .add (.const 1) lenE) (s := s0) (base := outBase) (len := acc.length + 1) (val := 1 + sliceLen) (V := V) (M := M)
      (by simp [s0, ImpState.setReg, hr13]) (by simp [s0, ImpState.setReg])
      (by simp [RExpr.eval, hs0_lenE])
      (by simp only [RExpr.maxVal, RExpr.eval, hs0_lenE, max_le_iff]; exact ⟨⟨by omega, hs0_lenV⟩, by omega⟩)
      (by omega) (by omega)
    let s1 := ({ s0 with mem := memWrite s0.mem (outBase + (acc.length + 1)) (1 + sliceLen) }).setReg 14 (acc.length + 2)
    have hs1_qE : qMedE.eval s1.regs s1.mem = qMed := by
      have hrg : s1.regs = Function.update s.regs 14 (acc.length + 2) := by
        funext r; by_cases hr : r = 14
        · subst hr; simp [s1, ImpState.setReg]
        · simp [s1, s0, ImpState.setReg, Function.update_of_ne hr]
      rw [hrg, qMedE.noReg_eval 14 h14q, qMedE.noLoad_eval hnlq s.regs _ s.mem]; exact hq
    have hs1_qV : qMedE.maxVal s1.regs s1.mem ≤ V := by
      have hrg : s1.regs = Function.update s.regs 14 (acc.length + 2) := by
        funext r; by_cases hr : r = 14
        · subst hr; simp [s1, ImpState.setReg]
        · simp [s1, s0, ImpState.setReg, Function.update_of_ne hr]
      rw [hrg, qMedE.noReg_maxVal 14 h14q, qMedE.noLoad_maxVal hnlq s.regs _ s.mem]; exact hqV
    have h2 := pushOut_run (e := qMedE) (s := s1) (base := outBase) (len := acc.length + 2) (val := qMed) (V := V) (M := M)
      (by simp [s1, s0, ImpState.setReg, hr13]) (by simp [s1, ImpState.setReg]) hs1_qE hs1_qV (by omega) (by omega)
    let s2 := ({ s1 with mem := memWrite s1.mem (outBase + (acc.length + 2)) qMed }).setReg 14 (acc.length + 3)
    have h3 := pushOut_run (e := .const (if medB then 1 else 0)) (s := s2) (base := outBase) (len := acc.length + 3)
      (val := if medB then 1 else 0) (V := V) (M := M)
      (by simp [s2, s1, s0, ImpState.setReg, hr13]) (by simp [s2, ImpState.setReg]) rfl
      (by cases medB <;> simp [RExpr.maxVal] <;> omega) (by omega) (by omega)
    let s3 := ({ s2 with mem := memWrite s2.mem (outBase + (acc.length + 3)) (if medB then 1 else 0) }).setReg 14 (acc.length + 4)
    have hs3_regs : ∀ r, r ≠ 14 → s3.regs r = s.regs r := fun r hr => by simp [s3, s2, s1, s0, ImpState.setReg, Function.update_of_ne hr]
    have hs3_lo : ∀ j, j < outBase → memRead s3.mem j = memRead s.mem j := fun j hj => by
      dsimp only [s3, s2, s1, s0, ImpState.setReg]
      rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega),
          memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]
    have hs3_mo : ∀ j (hj : j < (acc ++ hdr).length), memRead s3.mem (outBase + j) = (acc ++ hdr)[j] := fun j hj => by
      by_cases hja : j < acc.length
      · rw [List.getElem_append_left hja]; dsimp only [s3, s2, s1, s0, ImpState.setReg]
        rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega),
            memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]; exact hmem_out j hja
      · rw [List.getElem_append_right (by omega)]
        have hcases : j = acc.length ∨ j = acc.length + 1 ∨ j = acc.length + 2 ∨ j = acc.length + 3 := by
          simp only [hdr, List.length_append, List.length_cons, List.length_nil] at hj; omega
        rcases hcases with rfl | rfl | rfl | rfl
        · simp only [hdr, Nat.sub_self, List.getElem_cons_zero]; dsimp only [s3, s2, s1, s0, ImpState.setReg]
          rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega),
              memRead_memWrite_ne _ (by omega), memRead_memWrite_self]
        · simp only [hdr, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
          dsimp only [s3, s2, s1, s0, ImpState.setReg]
          rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega), memRead_memWrite_self]
        · simp only [hdr, show acc.length + 2 - acc.length = 2 by omega, List.getElem_cons_succ, List.getElem_cons_zero]
          dsimp only [s3, s2, s1, s0, ImpState.setReg]
          rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_self]
        · simp only [hdr, show acc.length + 3 - acc.length = 3 by omega, List.getElem_cons_succ, List.getElem_cons_zero]
          dsimp only [s3, s2, s1, s0, ImpState.setReg]; rw [memRead_memWrite_self]
    have hlen_p : ∀ m, (pairOf m).length = 2 := fun m => by dsimp only [pairOf]; split_ifs <;> rfl
    obtain ⟨u0, hu0, ho0, h140, hrg0, hlo0, hmo0⟩ := hslot_step 0 (by omega) s3 (acc ++ hdr)
      (by rw [hs3_regs rBase hrBase14, hrBase]) (by rw [hs3_regs 13 (by decide), hr13])
      (by simp [s3, ImpState.setReg, hdr]) hs3_regs hs3_lo hs3_mo (by simp [hdr])
    obtain ⟨u1, hu1, ho1, h141, hrg1, hlo1, hmo1⟩ := hslot_step 1 (by omega) u0 (acc ++ hdr ++ pairOf 0)
      (by rw [hrg0 rBase hrBase14, hrBase]) (by rw [hrg0 13 (by decide), hr13]) h140 hrg0 hlo0 hmo0 (by simp [hdr, hlen_p])
    obtain ⟨u2, hu2, ho2, h142, hrg2, hlo2, hmo2⟩ := hslot_step 2 (by omega) u1 (acc ++ hdr ++ pairOf 0 ++ pairOf 1)
      (by rw [hrg1 rBase hrBase14, hrBase]) (by rw [hrg1 13 (by decide), hr13]) h141 hrg1 hlo1 hmo1 (by simp [hdr, hlen_p])
    obtain ⟨u3, hu3, ho3, h143, hrg3, hlo3, hmo3⟩ := hslot_step 3 (by omega) u2 (acc ++ hdr ++ pairOf 0 ++ pairOf 1 ++ pairOf 2)
      (by rw [hrg2 rBase hrBase14, hrBase]) (by rw [hrg2 13 (by decide), hr13]) h142 hrg2 hlo2 hmo2 (by simp [hdr, hlen_p])
    obtain ⟨u4, hu4, ho4, h144, hrg4, hlo4, hmo4⟩ := hslot_step 4 (by omega) u3 (acc ++ hdr ++ pairOf 0 ++ pairOf 1 ++ pairOf 2 ++ pairOf 3)
      (by rw [hrg3 rBase hrBase14, hrBase]) (by rw [hrg3 13 (by decide), hr13]) h143 hrg3 hlo3 hmo3 (by simp [hdr, hlen_p])
    have heq_acc : acc ++ hdr ++ pairOf 0 ++ pairOf 1 ++ pairOf 2 ++ pairOf 3 ++ pairOf 4 =
        acc ++ pauliTermIntToNats ⟨c, (qMed, medB) :: sliceOps⟩ := by
      simp only [List.append_assoc]; congr 1
      cases medB <;> (simp only [hdr, hpair_eq_get, pauliTermIntToNats, sliceOps, List.length_cons, List.length_map,
        List.length_range, List.getElem?_cons_zero, List.getElem?_cons_succ, List.cons_append, List.nil_append,
        add_comm 1 sliceLen, ↓reduceIte, Bool.false_eq_true]; rfl)
    refine ⟨u4, (h0.seq (h1.seq (h2.seq (h3.seq (hu0.seq (hu1.seq (hu2.seq (hu3.seq (hu4.seq (BImp.Run.skip u4 V M)))))))))).mono
      (by simp [RExpr.steps]; omega) le_rfl le_rfl,
      by rw [ho4, ho3, ho2, ho1, ho0]; rfl,
      by rw [h144, heq_acc]; rfl, hrg4, hlo4,
      fun j hj => by
        have hj' : j < (acc ++ hdr ++ pairOf 0 ++ pairOf 1 ++ pairOf 2 ++ pairOf 3 ++ pairOf 4).length := by rwa [heq_acc]
        rw [hmo4 j hj']; congr 1⟩

/-! #### 4D.3: Shared Site Passes & `splitPauliRoundFlat_polyTimeComputable` -/

/-- Helper lemma extracting structural properties from `natListToGridPauliInt? xs = some G`. -/
lemma natListToGridPauliInt?_some_props {xs : List ℕ} {G : GridPauliInt}
    (hG : natListToGridPauliInt? xs = some G) :
    xs.length = 4 + 2 * G.N + 14 * G.terms.length ∧
    G.sites.length = G.N ∧
    G.alpha = decZ (xs[2]?.getD 0) ∧
    G.beta = decZ (xs[3]?.getD 0) ∧
    (∀ q (hq : q < G.N),
      G.sites[q]?.getD (0, 0) = (decZ (xs[4 + 2 * q]?.getD 0), decZ (xs[4 + 2 * q + 1]?.getD 0))) ∧
    (∀ t (ht : t < G.terms.length),
      let base := 4 + 2 * G.N + 14 * t
      let k := xs[base + 1]?.getD 0
      G.terms[t]'ht = ⟨decZ (xs[base]?.getD 0), (List.range k).map fun j =>
        (xs[base + 2 + 2 * j]?.getD 0, xs[base + 2 + 2 * j + 1]?.getD 0 != 0)⟩ ∧
      k ≤ 6 ∧ ∀ j < k, xs[base + 2 + 2 * j]?.getD 0 < G.N) := by
  unfold natListToGridPauliInt? at hG
  by_cases h4 : 4 ≤ xs.length
  · rw [dif_pos h4] at hG
    dsimp only at hG
    by_cases hlen : xs.length = 4 + 2 * xs[0] + 14 * xs[1]
    · rw [if_pos hlen] at hG
      by_cases htok : ((List.range xs[1]).all fun t =>
          let base := 4 + 2 * xs[0] + 14 * t
          let k := xs[base + 1]?.getD 0
          decide (k ≤ 6) && (List.range k).all fun j => decide (xs[base + 2 + 2 * j]?.getD 0 < xs[0])) = true
      · rw [if_pos htok] at hG
        injection hG with hGeq; subst hGeq
        simp only [List.length_map, List.length_range]
        refine ⟨hlen, trivial,
          by rw [List.getElem?_eq_getElem (by omega)]; rfl,
          by rw [List.getElem?_eq_getElem (by omega)]; rfl,
          fun q hq => by
            rw [List.getElem?_eq_getElem (by simp; omega)]; simp,
          fun t ht => ?_⟩
        have htok_t := List.all_eq_true.mp htok t (List.mem_range.mpr ht)
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at htok_t
        refine ⟨by simp, htok_t.1, htok_t.2⟩
      · rw [if_neg htok] at hG; exact absurd hG (by simp)
    · rw [if_neg hlen] at hG; exact absurd hG (by simp)
  · rw [dif_neg h4] at hG; exact absurd hG (by simp)

/-- Shared Pass: emit scaled original sites `origSites` (and optionally zero `cnt[0..N-1]` at `mem[r0..]`). -/
def pauliOrigSitesPassBImp (D : ℕ) (zeroCnt : Bool) : BImp :=
  .forLoop 7 8 (.reg 2) (bSeq [
    if zeroCnt then .store (.add (.reg 0) (.reg 7)) (.const 0) else .skip,
    .assign 9 (.load (.add (.const 4) (.mul (.const 2) (.reg 7)))),
    encZScaleConstBImp (D + 1) 9 10,
    pushOut (.reg 10),
    .assign 9 (.load (.add (.const 5) (.mul (.const 2) (.reg 7)))),
    encZScaleConstBImp (D + 1) 9 10,
    pushOut (.reg 10)
  ])

lemma pauliOrigSitesPassBImp_ok (D : ℕ) (zeroCnt : Bool) :
    (pauliOrigSitesPassBImp D zeroCnt).ok = true := by
  cases zeroCnt <;> simp [pauliOrigSitesPassBImp, bSeq, encZScaleConstBImp_ok, encZScaleConstBImp_writesReg,
    pushOut_ok, pushOut_writesReg, BImp.ok, RExpr.depth, BImp.writesReg]

lemma pauliOrigSitesPassBImp_run (D : ℕ) (zeroCnt : Bool) {xs : List ℕ} {G : GridPauliInt}
    {s : ImpState} {outBase V M : ℕ} {acc : List ℕ}
    (hG : natListToGridPauliInt? xs = some G)
    (hr0 : s.regs 0 = xs.length) (hr2 : s.regs 2 = G.N)
    (hr13 : s.regs 13 = outBase) (hr14 : s.regs 14 = acc.length)
    (hxs_out : xs.length + G.N ≤ outBase)
    (hmem_in : ∀ idx (hidx : idx < xs.length), memRead s.mem idx = xs[idx])
    (hmem_out : ∀ j (hj : j < acc.length), memRead s.mem (outBase + j) = acc[j])
    (hV_sc : ∀ x ∈ xs, 2 * ((D + 1) * (x / 2)) + 2 ≤ V ∧ x + 2 ≤ V)
    (hV_b : max (outBase + acc.length + 2 * G.N + 2) (max (D + 2) (xs.length + G.N + 4)) ≤ V)
    (hM : outBase + acc.length + 2 * G.N ≤ M) :
    let origFlat : List ℕ :=
      (G.sites.map fun p => (((D : ℤ) + 1) * p.1, ((D : ℤ) + 1) * p.2)).flatMap fun p => [encZ p.1, encZ p.2]
    ∃ s' : ImpState,
      (pauliOrigSitesPassBImp D zeroCnt).Run s s' (120 * G.N + 20) V M ∧
      s'.out = s.out ∧
      s'.regs 14 = (acc ++ origFlat).length ∧
      (∀ r, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 14 → s'.regs r = s.regs r) ∧
      (∀ idx (hidx : idx < xs.length), memRead s'.mem idx = xs[idx]) ∧
      (zeroCnt = true → ∀ q < G.N, memRead s'.mem (xs.length + q) = 0) ∧
      (∀ j, (zeroCnt = true → xs.length + G.N ≤ j) → j < outBase → memRead s'.mem j = memRead s.mem j) ∧
      (∀ j (hj : j < (acc ++ origFlat).length), memRead s'.mem (outBase + j) = (acc ++ origFlat)[j]) := by
  intro origFlat
  obtain ⟨hlen_xs, hsites_len, _, _, hsite_get, _⟩ := natListToGridPauliInt?_some_props hG
  let prefFlat : ℕ → List ℕ := fun m =>
    ((G.sites.take m).map fun p => (((D : ℤ) + 1) * p.1, ((D : ℤ) + 1) * p.2)).flatMap fun p => [encZ p.1, encZ p.2]
  have hpref_len : ∀ m ≤ G.N, (prefFlat m).length = 2 * m := fun m hm => by
    have hgen : ∀ l : List Point, (l.flatMap fun p => [encZ p.1, encZ p.2]).length = 2 * l.length := fun l => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    rw [show prefFlat m = _ from rfl, hgen, List.length_map, List.length_take, hsites_len]; omega
  let Inv : ℕ → ImpState → Prop := fun m st =>
    st.out = s.out ∧ st.regs 7 = m ∧ st.regs 8 = G.N ∧ st.regs 14 = (acc ++ prefFlat m).length ∧
    (∀ r, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 14 → st.regs r = s.regs r) ∧
    (∀ idx (hidx : idx < xs.length), memRead st.mem idx = xs[idx]) ∧
    (zeroCnt = true → ∀ q < m, memRead st.mem (xs.length + q) = 0) ∧
    (∀ j, (zeroCnt = true → xs.length + G.N ≤ j) → j < outBase → memRead st.mem j = memRead s.mem j) ∧
    (∀ j (hj : j < (acc ++ prefFlat m).length), memRead st.mem (outBase + j) = (acc ++ prefFlat m)[j])
  unfold pauliOrigSitesPassBImp
  obtain ⟨sf, hsf, hrun⟩ := BImp.Run.forLoop (i := 7) (limReg := 8) (lim := .reg 2)
    (body := bSeq [
      if zeroCnt then .store (.add (.reg 0) (.reg 7)) (.const 0) else .skip,
      .assign 9 (.load (.add (.const 4) (.mul (.const 2) (.reg 7)))),
      encZScaleConstBImp (D + 1) 9 10,
      pushOut (.reg 10),
      .assign 9 (.load (.add (.const 5) (.mul (.const 2) (.reg 7)))),
      encZScaleConstBImp (D + 1) 9 10,
      pushOut (.reg 10)])
    (s := s) (N := G.N) (K := 110) (V := V) (M := M) Inv
    (by simp [RExpr.eval, hr2]) (by simp [RExpr.maxVal, hr2]; omega) (by omega)
    (by refine ⟨rfl, by simp [ImpState.setReg], by simp [ImpState.setReg],
          by simp [ImpState.setReg, prefFlat, hr14],
          (fun r h7 h8 _ _ _ => by simp [ImpState.setReg, Function.update_of_ne h7, Function.update_of_ne h8]),
          hmem_in, (fun _ _ h => nomatch h), (fun _ _ _ => rfl),
          (fun j hj => by simpa [prefFlat] using hmem_out j (by simpa [prefFlat] using hj))⟩)
    (fun q hq st hinv => by
      rcases hinv with ⟨ho, h7, h8, h14, hregs, hin, hcnt, hlo, hmo⟩
      have h0 : st.regs 0 = xs.length := by rw [hregs 0 (by decide) (by decide) (by decide) (by decide) (by decide), hr0]
      have h13 : st.regs 13 = outBase := by rw [hregs 13 (by decide) (by decide) (by decide) (by decide) (by decide), hr13]
      have hpl := hpref_len q (by omega)
      let st1 : ImpState := if zeroCnt then { st with mem := memWrite st.mem (xs.length + q) 0 } else st
      have hst1 : (if zeroCnt then BImp.store (.add (.reg 0) (.reg 7)) (.const 0) else .skip).Run st st1 10 V M := by
        cases zeroCnt
        · exact (BImp.Run.skip st V M).mono (by omega) le_rfl le_rfl
        · exact (BImp.Run.store (by simp [RExpr.eval, h0, h7]) rfl
            (by simp only [RExpr.maxVal, RExpr.eval, h0, h7, max_le_iff]; omega)
            (by simp [RExpr.maxVal]) (by omega)).mono (by simp [RExpr.steps]) le_rfl le_rfl
      have hst1_regs : ∀ r, st1.regs r = st.regs r := fun r => by dsimp only [st1]; cases zeroCnt <;> rfl
      have hst1_in : ∀ idx (hidx : idx < xs.length), memRead st1.mem idx = xs[idx] := fun idx hidx => by
        dsimp only [st1]; cases zeroCnt
        · exact hin idx hidx
        · simp only [↓reduceIte]; rw [memRead_memWrite_ne _ (by omega)]; exact hin idx hidx
      have hst1_mo : ∀ j (hj : j < (acc ++ prefFlat q).length), memRead st1.mem (outBase + j) = (acc ++ prefFlat q)[j] := fun j hj => by
        dsimp only [st1]; cases zeroCnt
        · exact hmo j hj
        · simp only [↓reduceIte]; rw [memRead_memWrite_ne _ (by omega)]; exact hmo j hj
      have hidxX : 4 + 2 * q < xs.length := by omega
      have hidxY : 5 + 2 * q < xs.length := by omega
      set xE := xs[4 + 2 * q]'hidxX
      set yE := xs[5 + 2 * q]'hidxY
      have hxV := hV_sc xE (List.getElem_mem hidxX)
      have hyV := hV_sc yE (List.getElem_mem hidxY)
      have hldX : memRead st1.mem (4 + 2 * q) = xE := hst1_in _ hidxX
      let st2 := st1.setReg 9 xE
      have hst2 := BImp.Run.assign (dst := 9) (e := .load (.add (.const 4) (.mul (.const 2) (.reg 7))))
        (s := st1) (v := xE) (V := V) (M := M)
        (by simp [RExpr.eval, hst1_regs, h7, hldX])
        (by simp only [RExpr.maxVal, RExpr.eval, hst1_regs, h7, hldX, max_le_iff]; omega)
      let st3 := st2.setReg 10 (encZScaleNat (D + 1) xE)
      have hst3 := encZScaleConstBImp_run (k := D + 1) (src := 9) (dst := 10) (s := st2) (e := xE) (V := V) (M := M)
        (by simp [st2, ImpState.setReg]) (by omega)
      have hst3_r10 : st3.regs 10 = encZScaleNat (D + 1) xE := by simp [st3, ImpState.setReg]
      let st4 := ({ st3 with mem := memWrite st3.mem (outBase + (acc ++ prefFlat q).length) (encZScaleNat (D + 1) xE) }).setReg 14 ((acc ++ prefFlat q).length + 1)
      have hst4 := pushOut_run (e := .reg 10) (s := st3) (base := outBase) (len := (acc ++ prefFlat q).length)
        (val := encZScaleNat (D + 1) xE) (V := V) (M := M)
        (by simp [st3, st2, ImpState.setReg, hst1_regs, h13])
        (by simp [st3, st2, ImpState.setReg, hst1_regs, h14])
        (by simp [RExpr.eval, hst3_r10])
        (by simp only [RExpr.maxVal, hst3_r10, encZScaleNat]; split_ifs <;> omega)
        (by simp only [List.length_append, hpl]; omega) (by simp only [List.length_append, hpl]; omega)
      have hst4_r7 : st4.regs 7 = q := by simp [st4, st3, st2, ImpState.setReg, hst1_regs, h7]
      have hldY : memRead st4.mem (5 + 2 * q) = yE := by
        dsimp only [st4, st3, st2, ImpState.setReg]
        rw [memRead_memWrite_ne _ (by omega)]; exact hst1_in _ hidxY
      let st5 := st4.setReg 9 yE
      have hst5 := BImp.Run.assign (dst := 9) (e := .load (.add (.const 5) (.mul (.const 2) (.reg 7))))
        (s := st4) (v := yE) (V := V) (M := M)
        (by simp [RExpr.eval, hst4_r7, hldY])
        (by simp only [RExpr.maxVal, RExpr.eval, hst4_r7, hldY, max_le_iff]; omega)
      let st6 := st5.setReg 10 (encZScaleNat (D + 1) yE)
      have hst6 := encZScaleConstBImp_run (k := D + 1) (src := 9) (dst := 10) (s := st5) (e := yE) (V := V) (M := M)
        (by simp [st5, ImpState.setReg]) (by omega)
      have hst6_r10 : st6.regs 10 = encZScaleNat (D + 1) yE := by simp [st6, ImpState.setReg]
      let st7 := ({ st6 with mem := memWrite st6.mem (outBase + ((acc ++ prefFlat q).length + 1)) (encZScaleNat (D + 1) yE) }).setReg 14 ((acc ++ prefFlat q).length + 2)
      have hst7 := pushOut_run (e := .reg 10) (s := st6) (base := outBase) (len := (acc ++ prefFlat q).length + 1)
        (val := encZScaleNat (D + 1) yE) (V := V) (M := M)
        (by simp [st6, st5, st4, st3, st2, ImpState.setReg, hst1_regs, h13])
        (by simp [st6, st5, st4, ImpState.setReg])
        (by simp [RExpr.eval, hst6_r10])
        (by simp only [RExpr.maxVal, hst6_r10, encZScaleNat]; split_ifs <;> omega)
        (by simp only [List.length_append, hpl]; omega) (by simp only [List.length_append, hpl]; omega)
      have hstep_pref : prefFlat (q + 1) = prefFlat q ++ [encZScaleNat (D + 1) xE, encZScaleNat (D + 1) yE] := by
        have htake : G.sites.take (q + 1) = G.sites.take q ++ [G.sites[q]'(by rw [hsites_len]; exact hq)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hsites_len]; exact hq)]; simp
        have hgetP : G.sites[q]'(by rw [hsites_len]; exact hq) = (decZ xE, decZ yE) := by
          have hs := hsite_get q hq
          rw [List.getElem?_eq_getElem (by rw [hsites_len]; exact hq)] at hs
          rw [List.getElem?_eq_getElem hidxX, show 4 + 2 * q + 1 = 5 + 2 * q by omega, List.getElem?_eq_getElem hidxY] at hs
          exact hs
        dsimp only [prefFlat]
        rw [htake, List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton, hgetP]
        congr 1
        have hcast : ((D + 1 : ℕ) : ℤ) = (D : ℤ) + 1 := by push_cast; ring
        rw [encZScaleNat_eq_encZ, encZScaleNat_eq_encZ, hcast]
      refine ⟨st7, (hst1.seq (hst2.seq (hst3.seq (hst4.seq (hst5.seq (hst6.seq (hst7.seq (BImp.Run.skip st7 V M)))))))).mono
        (by simp only [RExpr.steps]; omega) le_rfl le_rfl, ?_⟩
      refine ⟨by dsimp only [st7, st6, st5, st4, st3, st2, st1, ImpState.setReg]; cases zeroCnt <;> exact ho,
        by simp [ImpState.setReg],
        by simp [st7, st6, st5, st4, st3, st2, ImpState.setReg, hst1_regs, h8],
        by simp [st7, ImpState.setReg, hstep_pref, List.length_append]; omega,
        fun r hr7 hr8 hr9 hr10 hr14 => by
          simp [st7, st6, st5, st4, st3, st2, ImpState.setReg, Function.update_of_ne hr7,
            Function.update_of_ne hr9, Function.update_of_ne hr10, Function.update_of_ne hr14, hst1_regs,
            hregs r hr7 hr8 hr9 hr10 hr14],
        fun idx hidx => by
          dsimp only [st7, st6, st5, st4, st3, st2, ImpState.setReg]
          rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]
          exact hst1_in idx hidx,
        fun hz q' hq' => by
          dsimp only [st7, st6, st5, st4, st3, st2, st1, ImpState.setReg]
          rw [hz]; simp only [↓reduceIte]
          rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]
          by_cases hqq : q' = q
          · subst hqq; exact memRead_memWrite_self _ _ _
          · rw [memRead_memWrite_ne _ (by omega)]; exact hcnt hz q' (by omega),
        fun j hge hj => by
          dsimp only [st7, st6, st5, st4, st3, st2, st1, ImpState.setReg]
          rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]
          cases hz : zeroCnt
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact hlo j (fun h => by rw [hz] at h; cases h) hj
          · simp only [↓reduceIte]
            have hge' := hge hz
            rw [memRead_memWrite_ne _ (by omega)]
            exact hlo j (fun _ => hge') hj,
        fun j hj => ?_⟩
      simp only [hstep_pref, ← List.append_assoc] at hj ⊢
      by_cases hja : j < (acc ++ prefFlat q).length
      · rw [List.getElem_append_left hja]
        dsimp only [st7, st6, st5, st4, st3, st2, ImpState.setReg]
        rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]
        exact hst1_mo j hja
      · rw [List.getElem_append_right (by omega)]
        have hcases : j = (acc ++ prefFlat q).length ∨ j = (acc ++ prefFlat q).length + 1 := by
          have hj2 : j < (acc ++ prefFlat q).length + 2 := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hj ⊢; omega
          omega
        rcases hcases with rfl | rfl
        · simp only [Nat.sub_self, List.getElem_cons_zero]
          dsimp only [st7, st6, st5, st4, st3, st2, ImpState.setReg]
          rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_self]
        · simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
          dsimp only [st7, st6, st5, st4, st3, st2, ImpState.setReg]
          rw [memRead_memWrite_self])
  rcases hsf with ⟨ho, _, _, h14, hregs, hin, hcnt, hlo, hmo⟩
  have hpref_full : prefFlat G.N = origFlat := by
    dsimp only [prefFlat, origFlat]; rw [show G.sites.take G.N = G.sites by rw [← hsites_len]; exact List.take_length]
  rw [hpref_full] at h14 hmo
  exact ⟨sf, hrun.mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, ho, h14, hregs, hin, hcnt, hlo, hmo⟩

/-- Flat mediator site list for a prefix of `toSplit` terms. -/
def medSitesFlatOf (D : ℕ) (sites : List Point) (toSplit : List PauliXZTermInt) : List ℕ :=
  let anchors := toSplit.map fun t => (t.ops[0]?.map Prod.fst).getD 0
  let K_pos : ℤ := (D : ℤ) + 1
  ((List.range toSplit.length).map fun i =>
    let q := anchors[i]?.getD 0
    let r := ((List.range i).filter fun j => decide (anchors[j]?.getD 0 = q)).length
    let p := sites[q]?.getD (0, 0)
    (K_pos * p.1 + (r : ℤ) + 1, K_pos * p.2)).flatMap fun p => [encZ p.1, encZ p.2]

lemma medSitesFlatOf_append_singleton (D : ℕ) (sites : List Point)
    (l : List PauliXZTermInt) (t : PauliXZTermInt) :
    let q := (t.ops[0]?.map Prod.fst).getD 0
    let r := l.countP fun u => decide ((u.ops[0]?.map Prod.fst).getD 0 = q)
    let p := sites[q]?.getD (0, 0)
    let K_pos : ℤ := (D : ℤ) + 1
    medSitesFlatOf D sites (l ++ [t]) =
      medSitesFlatOf D sites l ++ [encZ (K_pos * p.1 + (r : ℤ) + 1), encZ (K_pos * p.2)] := by
  intro q r p K_pos
  unfold medSitesFlatOf
  dsimp only
  set anc := l.map fun u => (u.ops[0]?.map Prod.fst).getD 0
  have hanc_app : (l ++ [t]).map (fun u => (u.ops[0]?.map Prod.fst).getD 0) = anc ++ [q] := by
    simp [anc, q]
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, List.flatMap_append,
    List.map_singleton, List.flatMap_singleton, hanc_app]
  congr 1
  · congr 1
    refine List.map_congr_left fun i hi => ?_
    have hil : i < l.length := List.mem_range.mp hi
    have hanc_i : (anc ++ [q])[i]? = anc[i]? := List.getElem?_append_left (by simp [anc, hil])
    rw [hanc_i]
    have hfilt : (List.range i).filter (fun j => decide ((anc ++ [q])[j]?.getD 0 = anc[i]?.getD 0)) =
        (List.range i).filter (fun j => decide (anc[j]?.getD 0 = anc[i]?.getD 0)) := by
      refine List.filter_congr fun j hj => ?_
      have hjl : j < l.length := Nat.lt_trans (List.mem_range.mp hj) hil
      rw [List.getElem?_append_left (by simp [anc, hjl])]
    rw [hfilt]
  · have hanc_last : (anc ++ [q])[l.length]? = some q := by
      have hlen : anc.length = l.length := by simp [anc]
      rw [List.getElem?_append_right (by omega), show l.length - anc.length = 0 by omega]; rfl
    rw [hanc_last]; dsimp only [Option.getD_some]
    have hcnt : ((List.range l.length).filter fun j => decide ((anc ++ [q])[j]?.getD 0 = q)).length = r := by
      have hf1 : (List.range l.length).filter (fun j => decide ((anc ++ [q])[j]?.getD 0 = q)) =
          (List.range l.length).filter (fun j => decide (anc[j]?.getD 0 = q)) := by
        refine List.filter_congr fun j hj => ?_
        have hjl : j < l.length := List.mem_range.mp hj
        rw [List.getElem?_append_left (by simp [anc, hjl])]
      rw [hf1]
      have hgen : ∀ (m : List PauliXZTermInt),
          ((List.range m.length).filter fun j =>
            decide ((m.map fun u => (u.ops[0]?.map Prod.fst).getD 0)[j]?.getD 0 = q)).length =
          m.countP fun u => decide ((u.ops[0]?.map Prod.fst).getD 0 = q) := fun m => by
        induction m with
        | nil => simp
        | cons hd tl ih =>
          rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map, List.countP_cons]
          have h0 : ((hd :: tl).map fun u => (u.ops[0]?.map Prod.fst).getD 0)[0]?.getD 0 = (hd.ops[0]?.map Prod.fst).getD 0 := rfl
          have htail : (List.range tl.length).filter ((fun j =>
              decide (((hd :: tl).map fun u => (u.ops[0]?.map Prod.fst).getD 0)[j]?.getD 0 = q)) ∘ Nat.succ) =
              (List.range tl.length).filter (fun j =>
                decide ((tl.map fun u => (u.ops[0]?.map Prod.fst).getD 0)[j]?.getD 0 = q)) := by
            refine List.filter_congr fun j _ => by simp
          rw [h0, htail]; split_ifs <;> simp only [List.length_cons, List.length_map, ih, add_comm, Nat.zero_add]
      exact hgen l
    rw [hcnt]

/-- Shared Pass: emit mediator sites `medSites` using `cnt[0..N-1]` at `mem[r0 .. r0 + N - 1]`. -/
def pauliMedSitesPassBImp (threshEff D : ℕ) : BImp :=
  .forLoop 7 8 (.reg 3) (bSeq [
    .assign 9 (.add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 7)))),
    .ifNz (.lt (.const threshEff) (.load (.add (.reg 9) (.const 1))))
      (bSeq [
        .assign 10 (.load (.add (.reg 9) (.const 2))),
        .assign 11 (.load (.add (.reg 0) (.reg 10))),
        .store (.add (.reg 0) (.reg 10)) (.add (.reg 11) (.const 1)),
        .assign 12 (.load (.add (.const 4) (.mul (.const 2) (.reg 10)))),
        encZScaleConstBImp (D + 1) 12 12,
        .assign 15 (.mul (.const 2) (.add (.reg 11) (.const 1))),
        encZAddBImp 12 15 12,
        pushOut (.reg 12),
        .assign 12 (.load (.add (.const 5) (.mul (.const 2) (.reg 10)))),
        encZScaleConstBImp (D + 1) 12 12,
        pushOut (.reg 12)
      ])
      .skip
  ])

lemma pauliMedSitesPassBImp_ok (threshEff D : ℕ) :
    (pauliMedSitesPassBImp threshEff D).ok = true := by
  simp [pauliMedSitesPassBImp, bSeq, encZScaleConstBImp_ok, encZScaleConstBImp_writesReg,
    encZAddBImp_ok, encZAddBImp_writesReg, pushOut_ok, pushOut_writesReg, BImp.ok, RExpr.depth, BImp.writesReg]

lemma pauliMedSitesPassBImp_run (threshEff D : ℕ) (hth : 1 ≤ threshEff)
    {xs : List ℕ} {G : GridPauliInt} {s : ImpState} {outBase V M : ℕ} {acc : List ℕ}
    (hG : natListToGridPauliInt? xs = some G)
    (hr0 : s.regs 0 = xs.length) (hr2 : s.regs 2 = G.N) (hr3 : s.regs 3 = G.terms.length)
    (hr13 : s.regs 13 = outBase) (hr14 : s.regs 14 = acc.length)
    (hxs_out : xs.length + G.N ≤ outBase)
    (hmem_in : ∀ idx (hidx : idx < xs.length), memRead s.mem idx = xs[idx])
    (hcnt0 : ∀ q < G.N, memRead s.mem (xs.length + q) = 0)
    (hmem_out : ∀ j (hj : j < acc.length), memRead s.mem (outBase + j) = acc[j])
    (hV_sc : ∀ x ∈ xs, 2 * ((D + 1) * (x / 2)) + 2 * G.terms.length + 10 ≤ V ∧ x + 2 ≤ V)
    (hV_b : max (outBase + acc.length + 2 * G.terms.length + 2) (max (D + 2) (max (threshEff + 2) (xs.length + G.N + 2 * G.terms.length + 4))) ≤ V)
    (hM : outBase + acc.length + 2 * G.terms.length ≤ M) :
    let toSplit := G.terms.filter fun t => decide (threshEff < t.ops.length)
    let medFlat := medSitesFlatOf D G.sites toSplit
    ∃ s' : ImpState,
      (pauliMedSitesPassBImp threshEff D).Run s s' (220 * G.terms.length + 20) V M ∧
      s'.out = s.out ∧
      s'.regs 14 = (acc ++ medFlat).length ∧
      (∀ r, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → s'.regs r = s.regs r) ∧
      (∀ idx (hidx : idx < xs.length), memRead s'.mem idx = xs[idx]) ∧
      (∀ j, xs.length + G.N ≤ j → j < outBase → memRead s'.mem j = memRead s.mem j) ∧
      (∀ j (hj : j < (acc ++ medFlat).length), memRead s'.mem (outBase + j) = (acc ++ medFlat)[j]) := by
  intro toSplit medFlat
  obtain ⟨hlen_xs, hsites_len, _, _, hsite_get, hterm_get⟩ := natListToGridPauliInt?_some_props hG
  let toSplitPref (m : ℕ) : List PauliXZTermInt :=
    (G.terms.take m).filter fun t => decide (threshEff < t.ops.length)
  have hmed_len : ∀ l : List PauliXZTermInt, (medSitesFlatOf D G.sites l).length = 2 * l.length := fun l => by
    have hgen : ∀ ps : List Point, (ps.flatMap fun p => [encZ p.1, encZ p.2]).length = 2 * ps.length := fun ps => by
      induction ps with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    unfold medSitesFlatOf; rw [hgen, List.length_map, List.length_range]
  have hpref_len_le : ∀ m ≤ G.terms.length, (toSplitPref m).length ≤ m := fun m _ =>
    le_trans (List.length_filter_le _ _) (List.length_take_le m G.terms)
  let Inv : ℕ → ImpState → Prop := fun m st =>
    st.out = s.out ∧ st.regs 7 = m ∧ st.regs 8 = G.terms.length ∧
    st.regs 14 = (acc ++ medSitesFlatOf D G.sites (toSplitPref m)).length ∧
    (∀ r, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → st.regs r = s.regs r) ∧
    (∀ idx (hidx : idx < xs.length), memRead st.mem idx = xs[idx]) ∧
    (∀ q < G.N, memRead st.mem (xs.length + q) =
      (toSplitPref m).countP fun u => decide ((u.ops[0]?.map Prod.fst).getD 0 = q)) ∧
    (∀ j, xs.length + G.N ≤ j → j < outBase → memRead st.mem j = memRead s.mem j) ∧
    (∀ j (hj : j < (acc ++ medSitesFlatOf D G.sites (toSplitPref m)).length),
      memRead st.mem (outBase + j) = (acc ++ medSitesFlatOf D G.sites (toSplitPref m))[j])
  unfold pauliMedSitesPassBImp
  obtain ⟨sf, hsf, hrun⟩ := BImp.Run.forLoop (i := 7) (limReg := 8) (lim := .reg 3)
    (body := bSeq [
      .assign 9 (.add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 7)))),
      .ifNz (.lt (.const threshEff) (.load (.add (.reg 9) (.const 1))))
        (bSeq [
          .assign 10 (.load (.add (.reg 9) (.const 2))),
          .assign 11 (.load (.add (.reg 0) (.reg 10))),
          .store (.add (.reg 0) (.reg 10)) (.add (.reg 11) (.const 1)),
          .assign 12 (.load (.add (.const 4) (.mul (.const 2) (.reg 10)))),
          encZScaleConstBImp (D + 1) 12 12,
          .assign 15 (.mul (.const 2) (.add (.reg 11) (.const 1))),
          encZAddBImp 12 15 12,
          pushOut (.reg 12),
          .assign 12 (.load (.add (.const 5) (.mul (.const 2) (.reg 10)))),
          encZScaleConstBImp (D + 1) 12 12,
          pushOut (.reg 12)])
        .skip])
    (s := s) (N := G.terms.length) (K := 210) (V := V) (M := M) Inv
    (by simp [RExpr.eval, hr3]) (by simp [RExpr.maxVal, hr3]; omega) (by omega)
    (by refine ⟨rfl, by simp [ImpState.setReg], by simp [ImpState.setReg],
          by simp [ImpState.setReg, toSplitPref, medSitesFlatOf, hr14],
          (fun r h7 h8 _ _ _ _ _ _ => by simp [ImpState.setReg, Function.update_of_ne h7, Function.update_of_ne h8]),
          hmem_in, (fun q hq => by simp [toSplitPref, hcnt0 q hq]), (fun _ _ _ => rfl),
          (fun j hj => by simpa [toSplitPref, medSitesFlatOf] using hmem_out j (by simpa [toSplitPref, medSitesFlatOf] using hj))⟩)
    (fun t ht st hinv => by
      rcases hinv with ⟨ho, h7, h8, h14, hregs, hin, hcnt, hmid, hmo⟩
      have h0 : st.regs 0 = xs.length := by rw [hregs 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr0]
      have h2 : st.regs 2 = G.N := by rw [hregs 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr2]
      have h13 : st.regs 13 = outBase := by rw [hregs 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr13]
      set base := 4 + 2 * G.N + 14 * t
      have hbase14 : base + 14 ≤ xs.length := by omega
      have hidxK : base + 1 < xs.length := by omega
      set k := xs[base + 1]'hidxK
      have hk_get : xs[4 + 2 * G.N + 14 * t + 1]?.getD 0 = k := by
        rw [show 4 + 2 * G.N + 14 * t + 1 = base + 1 from rfl, List.getElem?_eq_getElem hidxK]; rfl
      obtain ⟨hterm_eq, hk6, hq_lt⟩ := hterm_get t ht
      have htake_succ : G.terms.take (t + 1) = G.terms.take t ++ [G.terms[t]'ht] := by
        rw [List.take_add_one, List.getElem?_eq_getElem ht]; simp
      have hops_len : (G.terms[t]'ht).ops.length = k := by rw [hterm_eq]; simp [hk_get]
      let st1 := st.setReg 9 base
      have hst1 := BImp.Run.assign (dst := 9) (e := .add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 7))))
        (s := st) (v := base) (V := V) (M := M)
        (by simp [RExpr.eval, h2, h7, base]; omega)
        (by simp only [RExpr.maxVal, RExpr.eval, h2, h7, max_le_iff]; omega)
      have hst1_r9 : st1.regs 9 = base := by simp [st1, ImpState.setReg]
      have hldK : memRead st1.mem (base + 1) = k := hin (base + 1) hidxK
      have hcondV : (RExpr.lt (.const threshEff) (.load (.add (.reg 9) (.const 1)))).maxVal st1.regs st1.mem ≤ V := by
        have hkV := (hV_sc k (List.getElem_mem hidxK)).2
        simp only [RExpr.maxVal, RExpr.eval, hst1_r9, hldK, max_le_iff]; omega
      by_cases htk : threshEff < k
      · have hpref_succ : toSplitPref (t + 1) = toSplitPref t ++ [G.terms[t]'ht] := by
          dsimp only [toSplitPref]; rw [htake_succ, List.filter_append, List.filter_cons, List.filter_nil, hops_len]
          simp [htk]
        have hkpos : 0 < k := by omega
        have hidxQ : base + 2 < xs.length := by omega
        set q := xs[base + 2]'hidxQ
        have hqN : q < G.N := by
          have := hq_lt 0 (by rw [hk_get]; exact hkpos)
          rwa [show 4 + 2 * G.N + 14 * t + 2 + 2 * 0 = base + 2 by omega, List.getElem?_eq_getElem hidxQ] at this
        have hanc_eq : ((G.terms[t]'ht).ops[0]?.map Prod.fst).getD 0 = q := by
          rw [hterm_eq]; simp only [hk_get, List.getElem?_map, List.getElem?_range hkpos, Option.map_some,
            Nat.mul_zero, add_zero, show 4 + 2 * G.N + 14 * t + 2 = base + 2 from rfl,
            List.getElem?_eq_getElem hidxQ, Option.getD_some]; rfl
        set r := (toSplitPref t).countP fun u => decide ((u.ops[0]?.map Prod.fst).getD 0 = q)
        have hr_le : r ≤ t := le_trans (List.countP_le_length) (hpref_len_le t (by omega))
        have hldQ : memRead st1.mem (base + 2) = q := hin (base + 2) hidxQ
        let st2 := st1.setReg 10 q
        have hst2 := BImp.Run.assign (dst := 10) (e := .load (.add (.reg 9) (.const 2)))
          (s := st1) (v := q) (V := V) (M := M)
          (by simp [RExpr.eval, hst1_r9, hldQ])
          (by simp only [RExpr.maxVal, RExpr.eval, hst1_r9, hldQ, max_le_iff]; omega)
        have hst2_r0 : st2.regs 0 = xs.length := by simp [st2, st1, ImpState.setReg, h0]
        have hst2_r10 : st2.regs 10 = q := by simp [st2, ImpState.setReg]
        have hldR : memRead st2.mem (xs.length + q) = r := hcnt q hqN
        let st3 := st2.setReg 11 r
        have hst3 := BImp.Run.assign (dst := 11) (e := .load (.add (.reg 0) (.reg 10)))
          (s := st2) (v := r) (V := V) (M := M)
          (by simp [RExpr.eval, hst2_r0, hst2_r10, hldR])
          (by simp only [RExpr.maxVal, RExpr.eval, hst2_r0, hst2_r10, hldR, max_le_iff]; omega)
        have hst3_r0 : st3.regs 0 = xs.length := by simp [st3, ImpState.setReg, hst2_r0]
        have hst3_r10 : st3.regs 10 = q := by simp [st3, ImpState.setReg, hst2_r10]
        have hst3_r11 : st3.regs 11 = r := by simp [st3, ImpState.setReg]
        let st4 := { st3 with mem := memWrite st3.mem (xs.length + q) (r + 1) }
        have hst4 := BImp.Run.store (a := .add (.reg 0) (.reg 10)) (v := .add (.reg 11) (.const 1))
          (s := st3) (idx := xs.length + q) (val := r + 1) (V := V) (M := M)
          (by simp [RExpr.eval, hst3_r0, hst3_r10])
          (by simp [RExpr.eval, hst3_r11])
          (by simp only [RExpr.maxVal, RExpr.eval, hst3_r0, hst3_r10, max_le_iff]; omega)
          (by simp only [RExpr.maxVal, RExpr.eval, hst3_r11, max_le_iff]; omega) (by omega)
        have hidxX : 4 + 2 * q < xs.length := by omega
        have hidxY : 5 + 2 * q < xs.length := by omega
        set xE := xs[4 + 2 * q]'hidxX
        set yE := xs[5 + 2 * q]'hidxY
        have hxV := hV_sc xE (List.getElem_mem hidxX)
        have hyV := hV_sc yE (List.getElem_mem hidxY)
        have hldX : memRead st4.mem (4 + 2 * q) = xE := by
          dsimp only [st4, st3, st2, st1, ImpState.setReg]
          rw [memRead_memWrite_ne _ (by omega)]; exact hin _ hidxX
        have hst4_r10 : st4.regs 10 = q := hst3_r10
        let st5 := st4.setReg 12 xE
        have hst5 := BImp.Run.assign (dst := 12) (e := .load (.add (.const 4) (.mul (.const 2) (.reg 10))))
          (s := st4) (v := xE) (V := V) (M := M)
          (by simp [RExpr.eval, hst4_r10, hldX])
          (by simp only [RExpr.maxVal, RExpr.eval, hst4_r10, hldX, max_le_iff]; omega)
        let st6 := st5.setReg 12 (encZScaleNat (D + 1) xE)
        have hst6 := encZScaleConstBImp_run (k := D + 1) (src := 12) (dst := 12) (s := st5) (e := xE) (V := V) (M := M)
          (by simp [st5, ImpState.setReg]) (by omega)
        have hst6_r11 : st6.regs 11 = r := by simp [st6, st5, st4, ImpState.setReg, hst3_r11]
        let st7 := st6.setReg 15 (2 * (r + 1))
        have hst7 := BImp.Run.assign (dst := 15) (e := .mul (.const 2) (.add (.reg 11) (.const 1)))
          (s := st6) (v := 2 * (r + 1)) (V := V) (M := M)
          (by simp [RExpr.eval, hst6_r11])
          (by simp only [RExpr.maxVal, RExpr.eval, hst6_r11, max_le_iff]; omega)
        set xMed := encZAddNat (encZScaleNat (D + 1) xE) (2 * (r + 1))
        let st8 := st7.setReg 12 xMed
        have hxSc_le : encZScaleNat (D + 1) xE ≤ 2 * ((D + 1) * (xE / 2)) + 1 := by
          unfold encZScaleNat; split_ifs <;> omega
        have hst8 := encZAddBImp_run (aReg := 12) (bReg := 15) (dst := 12) (s := st7)
          (a := encZScaleNat (D + 1) xE) (b := 2 * (r + 1)) (V := V) (M := M)
          (by simp [st7, st6, ImpState.setReg]) (by simp [st7, ImpState.setReg]) (by omega)
        have hxMed_le : xMed ≤ 2 * ((D + 1) * (xE / 2)) + 2 * (r + 1) + 2 := by
          dsimp only [xMed, encZAddNat]; split_ifs <;> omega
        set accCur := acc ++ medSitesFlatOf D G.sites (toSplitPref t)
        have hacc_len : accCur.length ≤ acc.length + 2 * t := by
          dsimp only [accCur]; rw [List.length_append, hmed_len]; have := hpref_len_le t (by omega); omega
        have hst8_r12 : st8.regs 12 = xMed := by simp [st8, ImpState.setReg]
        let st9 := ({ st8 with mem := memWrite st8.mem (outBase + accCur.length) xMed }).setReg 14 (accCur.length + 1)
        have hst9 := pushOut_run (e := .reg 12) (s := st8) (base := outBase) (len := accCur.length) (val := xMed) (V := V) (M := M)
          (by simp [st8, st7, st6, st5, st4, st3, st2, st1, ImpState.setReg, h13])
          (by simp [st8, st7, st6, st5, st4, st3, st2, st1, ImpState.setReg, h14, accCur])
          (by simp [RExpr.eval, hst8_r12])
          (by simp only [RExpr.maxVal, hst8_r12]; omega) (by omega) (by omega)
        have hst9_r10 : st9.regs 10 = q := by simp [st9, st8, st7, st6, st5, ImpState.setReg, hst4_r10]
        have hldY : memRead st9.mem (5 + 2 * q) = yE := by
          dsimp only [st9, st8, st7, st6, st5, st4, st3, st2, st1, ImpState.setReg]
          rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]; exact hin _ hidxY
        let st10 := st9.setReg 12 yE
        have hst10 := BImp.Run.assign (dst := 12) (e := .load (.add (.const 5) (.mul (.const 2) (.reg 10))))
          (s := st9) (v := yE) (V := V) (M := M)
          (by simp [RExpr.eval, hst9_r10, hldY])
          (by simp only [RExpr.maxVal, RExpr.eval, hst9_r10, hldY, max_le_iff]; omega)
        set yMed := encZScaleNat (D + 1) yE
        let st11 := st10.setReg 12 yMed
        have hst11 := encZScaleConstBImp_run (k := D + 1) (src := 12) (dst := 12) (s := st10) (e := yE) (V := V) (M := M)
          (by simp [st10, ImpState.setReg]) (by omega)
        have hst11_r12 : st11.regs 12 = yMed := by simp [st11, ImpState.setReg]
        let st12 := ({ st11 with mem := memWrite st11.mem (outBase + (accCur.length + 1)) yMed }).setReg 14 (accCur.length + 2)
        have hst12 := pushOut_run (e := .reg 12) (s := st11) (base := outBase) (len := accCur.length + 1) (val := yMed) (V := V) (M := M)
          (by simp [st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, ImpState.setReg, h13])
          (by simp [st11, st10, st9, ImpState.setReg])
          (by simp [RExpr.eval, hst11_r12])
          (by simp only [RExpr.maxVal, hst11_r12, yMed, encZScaleNat]; split_ifs <;> omega) (by omega) (by omega)
        have hbody := hst2.seq (hst3.seq (hst4.seq (hst5.seq (hst6.seq (hst7.seq (hst8.seq (hst9.seq (hst10.seq (hst11.seq (hst12.seq (BImp.Run.skip st12 V M)))))))))))
        have hif := BImp.Run.ifNz_true (c := .lt (.const threshEff) (.load (.add (.reg 9) (.const 1)))) (e := .skip)
          (by simp [RExpr.eval, hst1_r9, hldK, htk]) hcondV hbody
        have hmed_step : medSitesFlatOf D G.sites (toSplitPref (t + 1)) =
            medSitesFlatOf D G.sites (toSplitPref t) ++ [xMed, yMed] := by
          rw [hpref_succ]
          have hstep := medSitesFlatOf_append_singleton D G.sites (toSplitPref t) (G.terms[t]'ht)
          dsimp only at hstep
          rw [hanc_eq] at hstep
          have hgetP : G.sites[q]?.getD (0, 0) = (decZ xE, decZ yE) := by
            have hs := hsite_get q hqN
            rw [List.getElem?_eq_getElem hidxX, show 4 + 2 * q + 1 = 5 + 2 * q by omega, List.getElem?_eq_getElem hidxY] at hs
            exact hs
          rw [hgetP] at hstep
          rw [hstep]; congr 1
          have hxM : xMed = encZ (((D : ℤ) + 1) * decZ xE + (r : ℤ) + 1) := by
            dsimp only [xMed]
            rw [encZAddNat_eq_encZ, decZ_encZScaleNat, show 2 * (r + 1) = encZ ((r + 1 : ℕ) : ℤ) from (encZ_ofNat (r + 1)).symm, decZ_encZ]
            congr 1; push_cast; ring
          have hyM : yMed = encZ (((D : ℤ) + 1) * decZ yE) := by
            dsimp only [yMed]; rw [encZScaleNat_eq_encZ]; simp [Nat.cast_add]
          rw [hxM, hyM]
        refine ⟨st12, (hst1.seq (hif.seq (BImp.Run.skip st12 V M))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, ?_⟩
        refine ⟨ho, by simp [ImpState.setReg],
          by simp [st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, ImpState.setReg, h8],
          by simp [st12, ImpState.setReg, hmed_step, accCur, List.length_append]; omega,
          fun r0 hr7 hr8 hr9 hr10 hr11 hr12 hr14 hr15 => by
            simp [st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, ImpState.setReg,
              Function.update_of_ne hr7, Function.update_of_ne hr9, Function.update_of_ne hr10,
              Function.update_of_ne hr11, Function.update_of_ne hr12, Function.update_of_ne hr14,
              Function.update_of_ne hr15, hregs r0 hr7 hr8 hr9 hr10 hr11 hr12 hr14 hr15],
          fun idx hidx => by
            dsimp only [st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, ImpState.setReg]
            rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]
            exact hin idx hidx,
          fun q' hq' => by
            dsimp only [st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, ImpState.setReg]
            rw [hpref_succ, List.countP_append, List.countP_cons, List.countP_nil, hanc_eq]
            rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]
            by_cases hqq : q' = q
            · subst hqq; rw [memRead_memWrite_self]; simp [r]
            · rw [memRead_memWrite_ne _ (by omega), hcnt q' hq']; simp [Ne.symm hqq],
          fun j hj1 hj2 => by
            dsimp only [st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, ImpState.setReg]
            rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]
            exact hmid j hj1 hj2,
          fun j hj => ?_⟩
        simp only [hmed_step, ← List.append_assoc] at hj ⊢
        by_cases hja : j < accCur.length
        · rw [List.getElem_append_left hja]
          dsimp only [st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, ImpState.setReg]
          rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]
          exact hmo j hja
        · rw [List.getElem_append_right (by dsimp only [accCur] at hja; omega)]
          have hcases : j = accCur.length ∨ j = accCur.length + 1 := by
            have hj2 : j < accCur.length + 2 := by
              simp only [accCur, List.length_append, List.length_cons, List.length_nil] at hj ⊢; omega
            omega
          rcases hcases with rfl | rfl
          · have hsub0 : accCur.length - (acc ++ medSitesFlatOf D G.sites (toSplitPref t)).length = 0 := by
              dsimp only [accCur]; omega
            simp only [hsub0, List.getElem_cons_zero]
            dsimp only [st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, ImpState.setReg]
            rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_self]
          · have hsub1 : accCur.length + 1 - (acc ++ medSitesFlatOf D G.sites (toSplitPref t)).length = 1 := by
              dsimp only [accCur]; omega
            simp only [hsub1, List.getElem_cons_succ, List.getElem_cons_zero]
            dsimp only [st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, ImpState.setReg]
            rw [memRead_memWrite_self]
      · have hpref_succ : toSplitPref (t + 1) = toSplitPref t := by
          dsimp only [toSplitPref]; rw [htake_succ, List.filter_append, List.filter_cons, List.filter_nil, hops_len]
          simp [htk]
        have hif := BImp.Run.ifNz_false (c := .lt (.const threshEff) (.load (.add (.reg 9) (.const 1))))
          (t := bSeq [
            .assign 10 (.load (.add (.reg 9) (.const 2))),
            .assign 11 (.load (.add (.reg 0) (.reg 10))),
            .store (.add (.reg 0) (.reg 10)) (.add (.reg 11) (.const 1)),
            .assign 12 (.load (.add (.const 4) (.mul (.const 2) (.reg 10)))),
            encZScaleConstBImp (D + 1) 12 12,
            .assign 15 (.mul (.const 2) (.add (.reg 11) (.const 1))),
            encZAddBImp 12 15 12,
            pushOut (.reg 12),
            .assign 12 (.load (.add (.const 5) (.mul (.const 2) (.reg 10)))),
            encZScaleConstBImp (D + 1) 12 12,
            pushOut (.reg 12)])
          (by simp [RExpr.eval, hst1_r9, hldK, htk]) hcondV (BImp.Run.skip st1 V M)
        refine ⟨st1, (hst1.seq (hif.seq (BImp.Run.skip st1 V M))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, ?_⟩
        refine ⟨ho, by simp [ImpState.setReg], by simp [st1, ImpState.setReg, h8],
          by simp [st1, ImpState.setReg, hpref_succ, h14],
          fun r0 hr7 hr8 hr9 hr10 hr11 hr12 hr14 hr15 => by
            simp [st1, ImpState.setReg, Function.update_of_ne hr7, Function.update_of_ne hr9,
              hregs r0 hr7 hr8 hr9 hr10 hr11 hr12 hr14 hr15],
          hin, fun q hq => by rw [hpref_succ]; exact hcnt q hq, hmid,
          fun j hj => by simp only [hpref_succ] at hj ⊢; exact hmo j hj⟩)
  rcases hsf with ⟨ho, _, _, h14, hregs, hin, _, hmid, hmo⟩
  have hfull : toSplitPref G.terms.length = toSplit := by
    dsimp only [toSplitPref, toSplit]; rw [List.take_length]
  rw [hfull] at h14 hmo
  exact ⟨sf, hrun.mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, ho, h14, hregs, hin, hmid, hmo⟩

/-- Pass 3 of `splitPauliRoundBImp`: emit scaled `keepTerms`. -/
def splitKeepTermsPassBImp (threshEff : ℕ) : BImp :=
  .forLoop 7 8 (.reg 3) (bSeq [
    .assign 9 (.add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 7)))),
    .assign 10 (.load (.add (.reg 9) (.const 1))),
    .ifNz (.lt (.const threshEff) (.reg 10))
      .skip
      (bSeq [
        .assign 11 (.load (.reg 9)),
        encZScaleBImp 1 11 11,
        emitSlicePauliTerm14 9 (.reg 11) false (.const 0) false 0 (.reg 10)
      ])
  ])

lemma splitKeepTermsPassBImp_ok (threshEff : ℕ) : (splitKeepTermsPassBImp threshEff).ok = true := by
  simp [splitKeepTermsPassBImp, bSeq, encZScaleBImp_ok, encZScaleBImp_writesReg,
    emitSlicePauliTerm14_ok, emitSlicePauliTerm14, emitSliceSlot, pushOut, BImp.ok, RExpr.depth, BImp.writesReg]

lemma splitKeepTermsPassBImp_run (threshEff : ℕ) {xs : List ℕ} {G : GridPauliInt}
    {s : ImpState} {K_sc outBase V M : ℕ} {acc : List ℕ}
    (hG : natListToGridPauliInt? xs = some G)
    (hr1 : s.regs 1 = K_sc) (hr2 : s.regs 2 = G.N) (hr3 : s.regs 3 = G.terms.length)
    (hr13 : s.regs 13 = outBase) (hr14 : s.regs 14 = acc.length)
    (hxs_out : xs.length ≤ outBase)
    (hmem_in : ∀ idx (hidx : idx < xs.length), memRead s.mem idx = xs[idx])
    (hmem_out : ∀ j (hj : j < acc.length), memRead s.mem (outBase + j) = acc[j])
    (hV_sc : ∀ x ∈ xs, 2 * (K_sc * (x / 2)) + 2 ≤ V ∧ x + 2 ≤ V)
    (hV_b : max (outBase + acc.length + 14 * G.terms.length + 2) (max K_sc (max (threshEff + 2) (xs.length + 14))) ≤ V)
    (hM : outBase + acc.length + 14 * G.terms.length ≤ M) :
    let keepFlat := ((G.terms.filter fun t => decide (t.ops.length ≤ threshEff)).map fun t =>
      (⟨(K_sc : ℤ) * t.coeff, t.ops⟩ : PauliXZTermInt)).flatMap pauliTermIntToNats
    ∃ s' : ImpState,
      (splitKeepTermsPassBImp threshEff).Run s s' (420 * G.terms.length + 20) V M ∧
      s'.out = s.out ∧
      s'.regs 14 = (acc ++ keepFlat).length ∧
      (∀ r, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 14 → s'.regs r = s.regs r) ∧
      (∀ idx (hidx : idx < xs.length), memRead s'.mem idx = xs[idx]) ∧
      (∀ j (hj : j < (acc ++ keepFlat).length), memRead s'.mem (outBase + j) = (acc ++ keepFlat)[j]) := by
  intro keepFlat
  obtain ⟨hlen_xs, _, _, _, _, hterm_get⟩ := natListToGridPauliInt?_some_props hG
  let keepPref (m : ℕ) : List ℕ :=
    (((G.terms.take m).filter fun t => decide (t.ops.length ≤ threshEff)).map fun t =>
      (⟨(K_sc : ℤ) * t.coeff, t.ops⟩ : PauliXZTermInt)).flatMap pauliTermIntToNats
  have hkp_len : ∀ m ≤ G.terms.length, (keepPref m).length ≤ 14 * m := fun m _ => by
    have hgen : ∀ l : List PauliXZTermInt, (l.flatMap pauliTermIntToNats).length = 14 * l.length := fun l => by
      induction l with | nil => simp | cons _ tl ih => rw [List.flatMap_cons, List.length_append, ih]; simp [pauliTermIntToNats]; omega
    dsimp only [keepPref]; rw [hgen, List.length_map]
    have hle := le_trans (List.length_filter_le (l := G.terms.take m) (p := fun t => decide (t.ops.length ≤ threshEff))) (List.length_take_le m G.terms); omega
  let Inv : ℕ → ImpState → Prop := fun m st =>
    st.out = s.out ∧ st.regs 7 = m ∧ st.regs 8 = G.terms.length ∧ st.regs 14 = (acc ++ keepPref m).length ∧
    (∀ r, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 14 → st.regs r = s.regs r) ∧
    (∀ idx (hidx : idx < xs.length), memRead st.mem idx = xs[idx]) ∧
    (∀ j (hj : j < (acc ++ keepPref m).length), memRead st.mem (outBase + j) = (acc ++ keepPref m)[j])
  unfold splitKeepTermsPassBImp
  obtain ⟨sf, hsf, hrun⟩ := BImp.Run.forLoop (i := 7) (limReg := 8) (lim := .reg 3)
    (body := bSeq [
      .assign 9 (.add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 7)))),
      .assign 10 (.load (.add (.reg 9) (.const 1))),
      .ifNz (.lt (.const threshEff) (.reg 10))
        .skip
        (bSeq [
          .assign 11 (.load (.reg 9)),
          encZScaleBImp 1 11 11,
          emitSlicePauliTerm14 9 (.reg 11) false (.const 0) false 0 (.reg 10)])])
    (s := s) (N := G.terms.length) (K := 410) (V := V) (M := M) Inv
    (by simp [RExpr.eval, hr3]) (by simp [RExpr.maxVal, hr3]; omega) (by omega)
    (by refine ⟨rfl, by simp [ImpState.setReg], by simp [ImpState.setReg],
          by simp [ImpState.setReg, keepPref, hr14],
          (fun r h7 h8 _ _ _ _ => by simp [ImpState.setReg, Function.update_of_ne h7, Function.update_of_ne h8]),
          hmem_in, (fun j hj => by simpa [keepPref] using hmem_out j (by simpa [keepPref] using hj))⟩)
    (fun t ht st hinv => by
      rcases hinv with ⟨ho, h7, h8, h14, hregs, hin, hmo⟩
      have h1 : st.regs 1 = K_sc := by rw [hregs 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr1]
      have h2 : st.regs 2 = G.N := by rw [hregs 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr2]
      have h13 : st.regs 13 = outBase := by rw [hregs 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr13]
      set base := 4 + 2 * G.N + 14 * t
      have hbase14 : base + 14 ≤ xs.length := by omega
      have hidx0 : base < xs.length := by omega
      have hidx1 : base + 1 < xs.length := by omega
      set cE := xs[base]'hidx0
      set k := xs[base + 1]'hidx1
      have hcE_get : xs[4 + 2 * G.N + 14 * t]?.getD 0 = cE := by
        rw [show 4 + 2 * G.N + 14 * t = base from rfl, List.getElem?_eq_getElem hidx0]; rfl
      have hk_get : xs[4 + 2 * G.N + 14 * t + 1]?.getD 0 = k := by
        rw [show 4 + 2 * G.N + 14 * t + 1 = base + 1 from rfl, List.getElem?_eq_getElem hidx1]; rfl
      obtain ⟨hterm_eq, hk6, _⟩ := hterm_get t ht
      have hk_le6 : k ≤ 6 := by rwa [← hk_get]
      have htake_succ : G.terms.take (t + 1) = G.terms.take t ++ [G.terms[t]'ht] := by
        rw [List.take_add_one, List.getElem?_eq_getElem ht]; simp
      have hops_len : (G.terms[t]'ht).ops.length = k := by rw [hterm_eq]; simp [hk_get]
      let st1 := st.setReg 9 base
      have hst1 := BImp.Run.assign (dst := 9) (e := .add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 7))))
        (s := st) (v := base) (V := V) (M := M)
        (by simp [RExpr.eval, h2, h7, base]; omega)
        (by simp only [RExpr.maxVal, RExpr.eval, h2, h7, max_le_iff]; omega)
      have hst1_r9 : st1.regs 9 = base := by simp [st1, ImpState.setReg]
      have hldK : memRead st1.mem (base + 1) = k := hin (base + 1) hidx1
      let st2 := st1.setReg 10 k
      have hst2 := BImp.Run.assign (dst := 10) (e := .load (.add (.reg 9) (.const 1)))
        (s := st1) (v := k) (V := V) (M := M)
        (by simp [RExpr.eval, hst1_r9, hldK])
        (by simp only [RExpr.maxVal, RExpr.eval, hst1_r9, hldK, max_le_iff]; omega)
      have hst2_r9 : st2.regs 9 = base := by simp [st2, ImpState.setReg, hst1_r9]
      have hst2_r10 : st2.regs 10 = k := by simp [st2, ImpState.setReg]
      have hcondV : (RExpr.lt (.const threshEff) (.reg 10)).maxVal st2.regs st2.mem ≤ V := by
        simp only [RExpr.maxVal, hst2_r10, max_le_iff]; omega
      by_cases htk : threshEff < k
      · have hkp_succ : keepPref (t + 1) = keepPref t := by
          dsimp only [keepPref]; rw [htake_succ, List.filter_append, List.filter_cons, List.filter_nil, hops_len]
          simp [show ¬(k ≤ threshEff) by omega]
        have hif := BImp.Run.ifNz_true (c := .lt (.const threshEff) (.reg 10))
          (e := bSeq [.assign 11 (.load (.reg 9)), encZScaleBImp 1 11 11,
                      emitSlicePauliTerm14 9 (.reg 11) false (.const 0) false 0 (.reg 10)])
          (by simp [RExpr.eval, hst2_r10, htk]) hcondV (BImp.Run.skip st2 V M)
        refine ⟨st2, (hst1.seq (hst2.seq (hif.seq (BImp.Run.skip st2 V M)))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, ?_⟩
        refine ⟨ho, by simp [ImpState.setReg], by simp [st2, st1, ImpState.setReg, h8],
          by simp [st2, st1, ImpState.setReg, hkp_succ, h14],
          fun r0 hr7 hr8 hr9 hr10 hr11 hr14 => by
            simp [st2, st1, ImpState.setReg, Function.update_of_ne hr7, Function.update_of_ne hr9,
              Function.update_of_ne hr10, hregs r0 hr7 hr8 hr9 hr10 hr11 hr14],
          hin, fun j hj => by simp only [hkp_succ] at hj ⊢; exact hmo j hj⟩
      · have hkle : k ≤ threshEff := by omega
        have hkp_succ : keepPref (t + 1) = keepPref t ++ pauliTermIntToNats ⟨(K_sc : ℤ) * (G.terms[t]'ht).coeff, (G.terms[t]'ht).ops⟩ := by
          dsimp only [keepPref]; rw [htake_succ, List.filter_append, List.filter_cons, List.filter_nil, hops_len]
          simp [hkle]
        have hcV := hV_sc cE (List.getElem_mem hidx0)
        have hldC : memRead st2.mem base = cE := hin base hidx0
        let st3 := st2.setReg 11 cE
        have hst3 := BImp.Run.assign (dst := 11) (e := .load (.reg 9)) (s := st2) (v := cE) (V := V) (M := M)
          (by simp [RExpr.eval, hst2_r9, hldC])
          (by simp only [RExpr.maxVal, RExpr.eval, hst2_r9, hldC, max_le_iff]; omega)
        let st4 := st3.setReg 11 (encZScaleNat K_sc cE)
        have hst4 := encZScaleBImp_run (kReg := 1) (src := 11) (dst := 11) (s := st3) (k := K_sc) (e := cE) (V := V) (M := M)
          (by simp [st3, st2, st1, ImpState.setReg, h1]) (by simp [st3, ImpState.setReg]) (by omega)
        have hst4_r10 : st4.regs 10 = k := by simp [st4, st3, ImpState.setReg, hst2_r10]
        have hst4_r11 : st4.regs 11 = encZScaleNat K_sc cE := by simp [st4, ImpState.setReg]
        have hkp_bd := hkp_len t (by omega)
        obtain ⟨st5, hst5, ho5, h145, hregs5, hlo5, hmo5⟩ := emitSlicePauliTerm14_run
          (rBase := 9) (coeffE := .reg 11) (hasMed := false) (qMedE := .const 0) (medB := false)
          (startOff := 0) (lenE := .reg 10) (s := st4) (xs := xs) (tBase := base) (outBase := outBase)
          (qMed := 0) (sliceLen := k) (V := V) (M := M) (acc := acc ++ keepPref t)
          (c := (K_sc : ℤ) * decZ cE)
          (by decide) (by simp [st4, st3, ImpState.setReg, hst2_r9])
          (by simp [st4, st3, st2, st1, ImpState.setReg, h13])
          (by simp [st4, st3, st2, st1, ImpState.setReg, h14])
          hxs_out hbase14 hin hmo rfl rfl
          (by simp [RExpr.eval, hst4_r11, encZScaleNat_eq_encZ])
          (by simp only [RExpr.maxVal, hst4_r11, encZScaleNat]; split_ifs <;> omega)
          rfl rfl rfl (by simp [RExpr.maxVal]) rfl rfl
          (by simp [RExpr.eval, hst4_r10])
          (by simp only [RExpr.maxVal, hst4_r10]; omega)
          (by omega) (by intro h; cases h) (fun x hx => le_trans (Nat.le_add_right x 2) (hV_sc x hx).2)
          (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
        have hterm_eq' : (⟨(K_sc : ℤ) * (G.terms[t]'ht).coeff, (G.terms[t]'ht).ops⟩ : PauliXZTermInt) =
            ⟨(K_sc : ℤ) * decZ cE, (List.range k).map fun m =>
              (xs[base + 2 + 2 * (0 + m)]?.getD 0, xs[base + 2 + 2 * (0 + m) + 1]?.getD 0 != 0)⟩ := by
          rw [hterm_eq]; simp [hcE_get, hk_get, base]
        simp only [Bool.false_eq_true, ↓reduceIte] at h145 hmo5
        have hbr := hst3.seq (hst4.seq (hst5.seq (BImp.Run.skip st5 V M)))
        have hif := BImp.Run.ifNz_false (c := .lt (.const threshEff) (.reg 10)) (t := .skip)
          (by simp [RExpr.eval, hst2_r10, htk]) hcondV hbr
        refine ⟨st5, (hst1.seq (hst2.seq (hif.seq (BImp.Run.skip st5 V M)))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, ?_⟩
        refine ⟨by change st5.out = s.out; rw [ho5]; exact ho, by simp [ImpState.setReg],
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (8 : Fin 16) ≠ 7)]; rw [hregs5 8 (by decide)]; simp [st4, st3, st2, st1, ImpState.setReg, h8],
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 7)]; rw [h145, hkp_succ, ← List.append_assoc, hterm_eq'],
          fun r0 hr7 hr8 hr9 hr10 hr11 hr14 => by
            simp only [ImpState.setReg, Function.update_of_ne hr7]
            rw [hregs5 r0 hr14]
            simp [st4, st3, st2, st1, ImpState.setReg, Function.update_of_ne hr9, Function.update_of_ne hr10,
              Function.update_of_ne hr11, hregs r0 hr7 hr8 hr9 hr10 hr11 hr14],
          fun idx hidx => by change memRead st5.mem idx = xs[idx]; rw [hlo5 idx (by omega)]; exact hin idx hidx,
          fun j hj => by
            change memRead st5.mem (outBase + j) = (acc ++ keepPref (t + 1))[j]
            have hj' : j < (acc ++ keepPref t ++ pauliTermIntToNats ⟨(K_sc : ℤ) * decZ cE, (List.range k).map fun m =>
                (xs[base + 2 + 2 * (0 + m)]?.getD 0, xs[base + 2 + 2 * (0 + m) + 1]?.getD 0 != 0)⟩).length := by
              rw [hkp_succ, ← List.append_assoc, hterm_eq'] at hj; exact hj
            rw [hmo5 j hj']; simp only [hkp_succ, ← List.append_assoc, hterm_eq']⟩)
  rcases hsf with ⟨ho, _, _, h14, hregs, hin, hmo⟩
  have hfull : keepPref G.terms.length = keepFlat := by
    dsimp only [keepPref, keepFlat]; rw [List.take_length]
  rw [hfull] at h14 hmo
  exact ⟨sf, hrun.mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, ho, h14, hregs, hin, hmo⟩

/-- Sign-adjust helper: given `r11 = encZ v` (`v ≥ 0`) and `r6 = cE`,
    if `negOnNeg = true` sets `r12 = encZ (sgn * v)` (`negate` if `decZ cE < 0`),
    if `negOnNeg = false` sets `r12 = encZ (-(sgn * v))` (`negate` if `0 ≤ decZ cE`). -/
def signAdjustR11ToR12 (negOnNeg : Bool) : BImp :=
  .ifNz (.mul (.mod (.reg 6) (.const 2)) (.div (.reg 6) (.const 2)))
    (if negOnNeg then encZNegBImp 11 12 else .assign 12 (.reg 11))
    (if negOnNeg then .assign 12 (.reg 11) else encZNegBImp 11 12)

lemma signAdjustR11ToR12_ok (negOnNeg : Bool) : (signAdjustR11ToR12 negOnNeg).ok = true := by
  cases negOnNeg <;> simp [signAdjustR11ToR12, encZNegBImp_ok, BImp.ok, RExpr.depth]

lemma signAdjustR11ToR12_writesReg (negOnNeg : Bool) (r : Fin 16) :
    (signAdjustR11ToR12 negOnNeg).writesReg r = (12 == r) := by
  cases negOnNeg <;> simp [signAdjustR11ToR12, encZNegBImp_writesReg, BImp.writesReg]

lemma signAdjustR11ToR12_run (negOnNeg : Bool) {s : ImpState} {cE v V M : ℕ}
    (hr6 : s.regs 6 = cE) (hr11 : s.regs 11 = encZ (v : ℤ))
    (hV : max (cE + 4) (2 * v + 4) ≤ V) :
    let sgn : ℤ := if 0 ≤ decZ cE then 1 else -1
    let res : ℤ := if negOnNeg then sgn * (v : ℤ) else -(sgn * (v : ℤ))
    (signAdjustR11ToR12 negOnNeg).Run s (s.setReg 12 (encZ res)) 35 V M := by
  intro sgn res
  have hcV : (RExpr.mul (.mod (.reg 6) (.const 2)) (.div (.reg 6) (.const 2))).maxVal s.regs s.mem ≤ V := by
    simp only [RExpr.maxVal, RExpr.eval, hr6, max_le_iff]
    have hm : cE % 2 ≤ 1 := by omega
    have hmul : cE % 2 * (cE / 2) ≤ cE / 2 := by
      have := Nat.mul_le_mul_right (cE / 2) hm; simpa using this
    omega
  have hr11_v : encZ (v : ℤ) = 2 * v := encZ_ofNat v
  unfold signAdjustR11ToR12
  by_cases hneg : decZ cE < 0
  · have hnz : cE % 2 * (cE / 2) ≠ 0 := (decZ_lt_zero_iff cE).mp hneg
    have hsgn : sgn = -1 := by dsimp only [sgn]; rw [if_neg (not_le.mpr hneg)]
    cases negOnNeg
    · have hres : res = (v : ℤ) := by dsimp only [res]; rw [hsgn]; simp
      rw [hres]
      have ha := BImp.Run.assign (dst := 12) (e := .reg 11) (s := s) (v := encZ (v : ℤ)) (V := V) (M := M)
        (by simp [RExpr.eval, hr11]) (by simp [RExpr.maxVal, hr11, hr11_v]; omega)
      exact (BImp.Run.ifNz_true (by simp only [RExpr.eval, hr6]; exact hnz) hcV ha).mono (by simp [RExpr.steps]) le_rfl le_rfl
    · have hres : res = -(v : ℤ) := by dsimp only [res]; rw [hsgn]; simp
      rw [hres, ← encZNegNat_encZ]
      have hn := encZNegBImp_run (src := 11) (dst := 12) (s := s) (e := encZ (v : ℤ)) (V := V) (M := M) hr11 (by rw [hr11_v]; omega)
      exact (BImp.Run.ifNz_true (by simp only [RExpr.eval, hr6]; exact hnz) hcV hn).mono (by simp [RExpr.steps]) le_rfl le_rfl
  · have hge : 0 ≤ decZ cE := not_lt.mp hneg
    have hz : cE % 2 * (cE / 2) = 0 := by
      by_contra hnz; exact hneg ((decZ_lt_zero_iff cE).mpr hnz)
    have hsgn : sgn = 1 := by dsimp only [sgn]; rw [if_pos hge]
    cases negOnNeg
    · have hres : res = -(v : ℤ) := by dsimp only [res]; rw [hsgn]; simp
      rw [hres, ← encZNegNat_encZ]
      have hn := encZNegBImp_run (src := 11) (dst := 12) (s := s) (e := encZ (v : ℤ)) (V := V) (M := M) hr11 (by rw [hr11_v]; omega)
      exact (BImp.Run.ifNz_false (by simp only [RExpr.eval, hr6]; exact hz) hcV hn).mono (by simp [RExpr.steps]) le_rfl le_rfl
    · have hres : res = (v : ℤ) := by dsimp only [res]; rw [hsgn]; simp
      rw [hres]
      have ha := BImp.Run.assign (dst := 12) (e := .reg 11) (s := s) (v := encZ (v : ℤ)) (V := V) (M := M)
        (by simp [RExpr.eval, hr11]) (by simp [RExpr.maxVal, hr11, hr11_v]; omega)
      exact (BImp.Run.ifNz_false (by simp only [RExpr.eval, hr6]; exact hz) hcV ha).mono (by simp [RExpr.steps]) le_rfl le_rfl

/-- Pass 4 body for a single split term in `splitPauliRoundBImp` (`split3to2 = true` emits 9 terms; `false` emits 5 terms). -/
def splitOneTermBImp (thresh : ℕ) (split3to2 : Bool) : BImp :=
  if split3to2 then
    bSeq [
      .assign 6 (.mul (.const 6) (.mul (.div (.load (.reg 9)) (.const 2)) (.mul (.reg 4) (.reg 4)))),
      .sqrt 6 10 11 12,
      .assign 11 (.mul (.const 2) (.mul (.const 24) (.mul (.mul (.reg 4) (.reg 4)) (.mul (.reg 5) (.reg 5))))),
      emitConstPauliTerm14 (.reg 11),
      encZNegBImp 11 12,
      emitSinglePauliTerm14 (.reg 12) (.add (.reg 2) (.reg 15)) false,
      .assign 6 (.sub (.load (.add (.reg 9) (.const 1))) (.const 2)),
      .assign 11 (.mul (.const 2) (.mul (.const 12) (.mul (.mul (.reg 4) (.reg 4)) (.mul (.reg 5) (.reg 5))))),
      emitSlicePauliTerm14 9 (.reg 11) false (.const 0) false 2 (.reg 6),
      encZNegBImp 11 12,
      emitSlicePauliTerm14 9 (.reg 12) true (.add (.reg 2) (.reg 15)) false 2 (.reg 6),
      .assign 11 (.mul (.const 2) (.mul (.const 6) (.mul (.mul (.reg 5) (.reg 4)) (.reg 10)))),
      emitSlicePauliTerm14 9 (.reg 11) true (.add (.reg 2) (.reg 15)) true 0 (.const 1),
      .assign 6 (.load (.reg 9)),
      signAdjustR11ToR12 true,
      emitSlicePauliTerm14 9 (.reg 12) true (.add (.reg 2) (.reg 15)) true 1 (.const 1),
      .assign 11 (.mul (.const 2) (.mul (.const 2) (.mul (.reg 10) (.reg 10)))),
      emitConstPauliTerm14 (.reg 11),
      .assign 6 (.sub (.load (.add (.reg 9) (.const 1))) (.const 2)),
      .assign 12 (.mul (.const 2) (.mul (.reg 10) (.reg 10))),
      encZNegBImp 12 12,
      emitSlicePauliTerm14 9 (.reg 12) false (.const 0) false 2 (.reg 6),
      .assign 6 (.load (.reg 9)),
      signAdjustR11ToR12 true,
      emitSlicePauliTerm14 9 (.reg 12) false (.const 0) false 0 (.const 2),
      .assign 15 (.add (.reg 15) (.const 1))
    ]
  else
    bSeq [
      .assign 6 (.mul (.div (.load (.reg 9)) (.const 2)) (.mul (.reg 4) (.reg 4))),
      .sqrt 6 10 11 12,
      .assign 11 (.mul (.const 2) (.mul (.mul (.reg 4) (.reg 4)) (.mul (.reg 5) (.reg 5)))),
      emitConstPauliTerm14 (.reg 11),
      encZNegBImp 11 12,
      emitSinglePauliTerm14 (.reg 12) (.add (.reg 2) (.reg 15)) false,
      .assign 11 (.mul (.const 2) (.mul (.mul (.reg 5) (.reg 4)) (.reg 10))),
      emitSlicePauliTerm14 9 (.reg 11) true (.add (.reg 2) (.reg 15)) true 0 (.const (thresh - 1)),
      .assign 6 (.load (.reg 9)),
      signAdjustR11ToR12 false,
      .assign 6 (.sub (.load (.add (.reg 9) (.const 1))) (.const (thresh - 1))),
      emitSlicePauliTerm14 9 (.reg 12) true (.add (.reg 2) (.reg 15)) true (thresh - 1) (.reg 6),
      .assign 11 (.mul (.const 2) (.mul (.reg 10) (.reg 10))),
      emitConstPauliTerm14 (.reg 11),
      .assign 15 (.add (.reg 15) (.const 1))
    ]

lemma splitOneTermBImp_ok (thresh : ℕ) (split3to2 : Bool) : (splitOneTermBImp thresh split3to2).ok = true := by
  cases split3to2 <;> simp [splitOneTermBImp, bSeq, emitConstPauliTerm14_ok, emitSinglePauliTerm14_ok,
    emitSlicePauliTerm14_ok, encZNegBImp_ok, signAdjustR11ToR12_ok, BImp.ok, RExpr.depth]

/-- Pass 4 of `splitPauliRoundBImp`: emit all `splitTerms`. -/
def splitTermsPassBImp (thresh : ℕ) (split3to2 : Bool) : BImp :=
  let threshEff := if split3to2 then 2 else thresh
  bSeq [
    .assign 15 (.const 0),
    .forLoop 7 8 (.reg 3) (bSeq [
      .assign 9 (.add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 7)))),
      .ifNz (.lt (.const threshEff) (.load (.add (.reg 9) (.const 1))))
        (splitOneTermBImp thresh split3to2)
        .skip
    ])
  ]

lemma splitTermsPassBImp_ok (thresh : ℕ) (split3to2 : Bool) : (splitTermsPassBImp thresh split3to2).ok = true := by
  cases split3to2 <;> simp [splitTermsPassBImp, splitOneTermBImp, bSeq, emitConstPauliTerm14_ok,
    emitSinglePauliTerm14_ok, emitSlicePauliTerm14_ok, encZNegBImp_ok, encZNegBImp_writesReg,
    signAdjustR11ToR12_ok, signAdjustR11ToR12_writesReg, emitConstPauliTerm14, emitSinglePauliTerm14,
    emitSlicePauliTerm14, emitSliceSlot, pushOutList, pushOut, BImp.ok, RExpr.depth, BImp.writesReg]

/-- Full `BImp` compiler for `splitPauliRoundFlat thresh D split3to2`! -/
def splitPauliRoundBImp (thresh D : ℕ) (split3to2 : Bool) : BImp :=
  let threshEff := if split3to2 then 2 else thresh
  bSeq [
    pauliValidateBImp threshEff,
    .assign 13 (.const 0),
    .assign 14 (.const 0),
    .ifNz (.reg 1)
      (bSeq [
        .assign 13 (.add (.reg 0) (.reg 2)),
        -- Setup scalars: r6 = M, r7 = B, r4 = P, r5 = s, r1 = K_sc
        .assign 6 (.reg 5),
        .assign 7 (.add (.reg 4) (.add (.reg 3) (.const 1))),
        .assign 4 (.mul (.const 4) (.reg 7)),
        .assign 5 (.mul (.const 2000000) (.mul (.reg 7) (.mul (.reg 7) (.reg 7)))),
        .assign 1 (if split3to2 then .mul (.const 6) (.mul (.reg 4) (.reg 4)) else .mul (.reg 4) (.reg 4)),
        -- Header: [N + M, (T - M) + (9 or 5) * M, encZ alpha', encZ beta']
        .assign 9 (.load (.const 2)),
        encZScaleBImp 1 9 9,
        .assign 10 (.mul (.const 2) (.reg 1)),
        encZAddBImp 9 10 9,
        .assign 11 (.load (.const 3)),
        encZScaleBImp 1 11 11,
        encZNegBImp 10 10,
        encZAddBImp 11 10 11,
        pushOutList [
          .add (.reg 2) (.reg 6),
          .add (.sub (.reg 3) (.reg 6)) (.mul (.const (if split3to2 then 9 else 5)) (.reg 6)),
          .reg 9,
          .reg 11
        ],
        -- Passes 1–4: origSites + zero cnt, medSites, keepTerms, splitTerms
        pauliOrigSitesPassBImp D true,
        pauliMedSitesPassBImp threshEff D,
        splitKeepTermsPassBImp threshEff,
        splitTermsPassBImp thresh split3to2
      ])
      .skip
  ]

lemma splitPauliRoundBImp_ok (thresh D : ℕ) (split3to2 : Bool) :
    (splitPauliRoundBImp thresh D split3to2).ok = true := by
  cases split3to2 <;> simp [splitPauliRoundBImp, bSeq, pauliValidateBImp_ok, encZScaleBImp_ok,
    encZAddBImp_ok, encZNegBImp_ok, pushOutList_ok, pauliOrigSitesPassBImp_ok,
    pauliMedSitesPassBImp_ok, splitKeepTermsPassBImp_ok, splitTermsPassBImp_ok, BImp.ok, RExpr.depth]

/-- Flat output of splitting a single term `t` at mediator index `i` (matches `splitPauliRoundStruct`). -/
def splitOneTermList (thresh : ℕ) (split3to2 : Bool) (N P s i : ℕ) (t : PauliXZTermInt) : List PauliXZTermInt :=
  let cAbs := t.coeff.natAbs
  let sgn : ℤ := if 0 ≤ t.coeff then 1 else -1
  let qMed := N + i
  if split3to2 then
    let a := Nat.sqrt (6 * cAbs * P * P)
    let opA := t.ops.take 1
    let opB := (t.ops.drop 1).take 1
    let opC := t.ops.drop 2
    let h0C : ℤ := (24 * P * P * s * s : ℕ)
    let h0Ch : ℤ := (12 * P * P * s * s : ℕ)
    let vmC : ℤ := (6 * s * P * a : ℕ)
    let aSq : ℤ := (a * a : ℕ)
    [ ⟨h0C, []⟩, ⟨-h0C, [(qMed, false)]⟩, ⟨h0Ch, opC⟩, ⟨-h0Ch, (qMed, false) :: opC⟩,
      ⟨vmC, (qMed, true) :: opA⟩, ⟨sgn * vmC, (qMed, true) :: opB⟩,
      ⟨2 * aSq, []⟩, ⟨-aSq, opC⟩, ⟨sgn * (2 * aSq), opA ++ opB⟩ ]
  else
    let a := Nat.sqrt (cAbs * P * P)
    let opA := t.ops.take (thresh - 1)
    let opB := t.ops.drop (thresh - 1)
    let h0C : ℤ := (P * P * s * s : ℕ)
    let vmC : ℤ := (s * P * a : ℕ)
    let aSq : ℤ := (a * a : ℕ)
    [ ⟨h0C, []⟩, ⟨-h0C, [(qMed, false)]⟩,
      ⟨vmC, (qMed, true) :: opA⟩, ⟨-(sgn * vmC), (qMed, true) :: opB⟩,
      ⟨aSq, []⟩ ]

lemma list_take_range_map {α : Type*} (f : ℕ → α) (k m : ℕ) (hmk : m ≤ k) :
    ((List.range k).map f).take m = (List.range m).map f := by
  apply List.ext_getElem (by simp; omega); intro j hj _
  simp only [List.getElem_take, List.getElem_map, List.getElem_range]

lemma list_drop_range_map {α : Type*} (f : ℕ → α) (k m : ℕ) (hmk : m ≤ k) :
    ((List.range k).map f).drop m = (List.range (k - m)).map (fun j => f (m + j)) := by
  apply List.ext_getElem (by simp); intro j hj _
  simp only [List.getElem_drop, List.getElem_map, List.getElem_range]

lemma list_drop_take_range_map {α : Type*} (f : ℕ → α) (k m n : ℕ) (hmnk : m + n ≤ k) :
    (((List.range k).map f).drop m).take n = (List.range n).map (fun j => f (m + j)) := by
  rw [list_drop_range_map f k m (by omega), list_take_range_map (fun j => f (m + j)) (k - m) n (by omega)]

set_option maxHeartbeats 800000 in
lemma splitOneTerm3to2_run {xs : List ℕ} {st : ImpState} {N P s i tBase outBase cE k V M : ℕ}
    {acc : List ℕ}
    (hr2 : st.regs 2 = N) (hr4 : st.regs 4 = P) (hr5 : st.regs 5 = s)
    (hr9 : st.regs 9 = tBase) (hr13 : st.regs 13 = outBase) (hr14 : st.regs 14 = acc.length) (hr15 : st.regs 15 = i)
    (hxs_out : xs.length ≤ outBase) (htBase_xs : tBase + 14 ≤ xs.length)
    (hmem_in : ∀ idx (hidx : idx < xs.length), memRead st.mem idx = xs[idx])
    (hmem_out : ∀ j (hj : j < acc.length), memRead st.mem (outBase + j) = acc[j])
    (hcE_eq : xs[tBase]?.getD 0 = cE) (hk_eq : xs[tBase + 1]?.getD 0 = k)
    (hk_gt : 2 < k) (hk_le : k ≤ 6) (hP1 : 1 ≤ P) (hs1 : 1 ≤ s)
    (hxsV : ∀ x ∈ xs, x ≤ V)
    (hV_rad : (6 * (cE / 2) * P * P + 1) ^ 2 + 2 ≤ V)
    (hV_h0 : 48 * P * P * s * s + 4 ≤ V)
    (hV_vm : 12 * s * P * Nat.sqrt (6 * (cE / 2) * P * P) + 4 ≤ V)
    (hV_a2 : 4 * Nat.sqrt (6 * (cE / 2) * P * P) * Nat.sqrt (6 * (cE / 2) * P * P) + 4 ≤ V)
    (hV_b : max (outBase + acc.length + 126) (max (N + i + 2) (max (tBase + 14) (max (cE + 4) 100))) ≤ V)
    (hM : outBase + acc.length + 126 ≤ M) :
    let t : PauliXZTermInt := ⟨decZ cE, (List.range k).map fun m =>
      (xs[tBase + 2 + 2 * m]?.getD 0, xs[tBase + 2 + 2 * m + 1]?.getD 0 != 0)⟩
    let seg : List ℕ := (splitOneTermList 0 true N P s i t).flatMap pauliTermIntToNats
    ∃ sf : ImpState,
      (splitOneTermBImp 0 true).Run st sf (40 * (Nat.log 2 (6 * (cE / 2) * P * P + 1) + 2) + 3200) V M ∧
      sf.out = st.out ∧
      sf.regs 14 = (acc ++ seg).length ∧
      sf.regs 15 = i + 1 ∧
      (∀ r, r ≠ 6 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → sf.regs r = st.regs r) ∧
      (∀ j < outBase, memRead sf.mem j = memRead st.mem j) ∧
      (∀ j (hj : j < (acc ++ seg).length), memRead sf.mem (outBase + j) = (acc ++ seg)[j]) := by
  intro t seg
  have hidx0 : tBase < xs.length := by omega
  have hidx1 : tBase + 1 < xs.length := by omega
  have hld0 : memRead st.mem tBase = cE := by
    rw [hmem_in tBase hidx0]; rw [List.getElem?_eq_getElem hidx0] at hcE_eq; exact hcE_eq
  have hld1 : memRead st.mem (tBase + 1) = k := by
    rw [hmem_in (tBase + 1) hidx1]; rw [List.getElem?_eq_getElem hidx1] at hk_eq; exact hk_eq
  set rad := 6 * ((cE / 2) * (P * P))
  have hrad_eq : rad = 6 * (cE / 2) * P * P := by dsimp only [rad]; ring
  set a := Nat.sqrt rad
  have ha_eq : a = Nat.sqrt (6 * (cE / 2) * P * P) := by rw [← hrad_eq]
  have hrad_le_V : rad ≤ V := by
    have h1 : rad ≤ (rad + 1) ^ 2 := by nlinarith only
    rw [hrad_eq] at h1; omega
  have hP2s2_eq : P * P * (s * s) = P * P * s * s := by ring
  have hP2s2_le : P * P * (s * s) ≤ V := by
    have h48 : P * P * (s * s) ≤ 48 * P * P * s * s := by nlinarith only [hP2s2_eq]
    omega
  have hP2_le : P * P ≤ V := le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hs1)) hP2s2_le
  have hs2_le : s * s ≤ V := le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hP1 hP1)) hP2s2_le
  have hP_le : P ≤ V := le_trans (Nat.le_mul_self P) hP2_le
  have hs_le : s ≤ V := le_trans (Nat.le_mul_self s) hs2_le
  have ha_le : a ≤ V := by
    have h1 : a ≤ a * a := Nat.le_mul_self a
    have h2 : a * a ≤ 4 * a * a := by nlinarith only
    have h3 : 4 * a * a + 4 ≤ V := by rw [ha_eq]; exact hV_a2
    omega
  have hmul_sP : s * P ≤ V := by
    have hp := Nat.le_mul_self P; have hs' := Nat.le_mul_self s
    have h1 : P * s ≤ (P * P) * (s * s) := Nat.mul_le_mul hp hs'
    have h2 : s * P = P * s := Nat.mul_comm s P
    omega
  have h24_eq : 24 * (P * P * (s * s)) = 24 * P * P * s * s := by ring
  have h48_eq : 2 * (24 * (P * P * (s * s))) = 48 * P * P * s * s := by ring
  have h12_eq : 12 * (P * P * (s * s)) = 12 * P * P * s * s := by ring
  have h24h_eq : 2 * (12 * (P * P * (s * s))) = 24 * P * P * s * s := by ring
  have h24_le_48 : 24 * P * P * s * s ≤ 48 * P * P * s * s := by rw [← h24_eq, ← h48_eq]; omega
  have h12_le_48 : 12 * P * P * s * s ≤ 48 * P * P * s * s := by rw [← h12_eq, ← h48_eq]; omega
  have h6vm_eq : 6 * (s * P * a) = 6 * s * P * a := by ring
  have h12vm_eq : 2 * (6 * (s * P * a)) = 12 * s * P * a := by ring
  have h2a2_eq : 2 * (a * a) = 2 * a * a := by ring
  have h4a2_eq : 2 * (2 * (a * a)) = 4 * a * a := by ring
  have hV_vm' : 12 * s * P * a + 4 ≤ V := by rw [ha_eq]; exact hV_vm
  have hV_a2' : 4 * a * a + 4 ≤ V := by rw [ha_eq]; exact hV_a2
  have henc_neg : ∀ n : ℕ, encZ (-(n : ℤ)) ≤ 2 * n + 1 := fun n => by unfold encZ; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> omega
  -- 1. `r6 := rad`, `sqrt 6 10 11 12` → `r10 = a`
  let s1 := st.setReg 6 rad
  have hs1_run := BImp.Run.assign (dst := 6) (e := .mul (.const 6) (.mul (.div (.load (.reg 9)) (.const 2)) (.mul (.reg 4) (.reg 4))))
    (s := st) (v := rad) (V := V) (M := M)
    (by simp [RExpr.eval, hr9, hr4, hld0, rad])
    (by simp only [RExpr.maxVal, RExpr.eval, hr9, hr4, hld0, max_le_iff]
        have hc2P2 : cE / 2 * (P * P) ≤ rad := by dsimp only [rad]; omega
        omega)
  let s2 := ((s1.setReg 10 a).setReg 11 0).setReg 12 0
  have hs2_run := BImp.Run.sqrt (x := 6) (lo := 10) (hi := 11) (mid := 12) (s := s1) (v := rad) (V := V) (M := M)
    (by simp [s1, ImpState.setReg]) (by rw [hrad_eq]; exact hV_rad)
  -- Helper: track register preservation cleanly from `s2` onward
  have hs2_r : ∀ r, r ≠ 6 → r ≠ 10 → r ≠ 11 → r ≠ 12 → s2.regs r = st.regs r := fun r h6 h10 h11 h12 => by
    simp [s2, s1, ImpState.setReg, Function.update_of_ne h6, Function.update_of_ne h10,
      Function.update_of_ne h11, Function.update_of_ne h12]
  have hs2_r10 : s2.regs 10 = a := by simp [s2, ImpState.setReg]
  have hs2_mem : s2.mem = st.mem := rfl
  -- Define the 9 emitted PauliXZTermInts explicitly
  set h0C : ℤ := ((24 * P * P * s * s : ℕ) : ℤ)
  set h0Ch : ℤ := ((12 * P * P * s * s : ℕ) : ℤ)
  set vmC : ℤ := ((6 * s * P * a : ℕ) : ℤ)
  set aSq : ℤ := ((a * a : ℕ) : ℤ)
  set sgn : ℤ := if 0 ≤ decZ cE then 1 else -1
  let fop (m : ℕ) : ℕ × Bool := (xs[tBase + 2 + 2 * m]?.getD 0, xs[tBase + 2 + 2 * m + 1]?.getD 0 != 0)
  let opA : List (ℕ × Bool) := (List.range 1).map fun m => fop (0 + m)
  let opB : List (ℕ × Bool) := (List.range 1).map fun m => fop (1 + m)
  let opC : List (ℕ × Bool) := (List.range (k - 2)).map fun m => fop (2 + m)
  let opAB : List (ℕ × Bool) := (List.range 2).map fun m => fop (0 + m)
  let T1 : PauliXZTermInt := ⟨h0C, []⟩
  let T2 : PauliXZTermInt := ⟨-h0C, [(N + i, false)]⟩
  let T3 : PauliXZTermInt := ⟨h0Ch, opC⟩
  let T4 : PauliXZTermInt := ⟨-h0Ch, (N + i, false) :: opC⟩
  let T5 : PauliXZTermInt := ⟨vmC, (N + i, true) :: opA⟩
  let T6 : PauliXZTermInt := ⟨sgn * vmC, (N + i, true) :: opB⟩
  let T7 : PauliXZTermInt := ⟨2 * aSq, []⟩
  let T8 : PauliXZTermInt := ⟨-aSq, opC⟩
  let T9 : PauliXZTermInt := ⟨sgn * (2 * aSq), opAB⟩
  have hpt_len : ∀ u : PauliXZTermInt, (pauliTermIntToNats u).length = 14 := fun _ => rfl
  -- Term 1: `r11 := encZ h0C`, emitConst
  let s3 := s2.setReg 11 (encZ h0C)
  have hs3_run := BImp.Run.assign (dst := 11) (e := .mul (.const 2) (.mul (.const 24) (.mul (.mul (.reg 4) (.reg 4)) (.mul (.reg 5) (.reg 5)))))
    (s := s2) (v := encZ h0C) (V := V) (M := M)
    (by simp only [RExpr.eval, hs2_r 4 (by decide) (by decide) (by decide) (by decide),
          hs2_r 5 (by decide) (by decide) (by decide) (by decide), hr4, hr5, h0C, encZ_ofNat]; ring)
    (by simp only [RExpr.maxVal, RExpr.eval, hs2_r 4 (by decide) (by decide) (by decide) (by decide),
          hs2_r 5 (by decide) (by decide) (by decide) (by decide), hr4, hr5, max_le_iff]; omega)
  have hs3_r11 : s3.regs 11 = encZ h0C := by simp [s3, ImpState.setReg]
  obtain ⟨u1, hu1, ho1, h14_1, hrg1, hlo1, hmo1⟩ := emitConstPauliTerm14_run (coeffE := .reg 11) (s := s3)
    (base := outBase) (acc := acc) (c := h0C) (V := V) (M := M)
    (by simp [s3, ImpState.setReg, hs2_r 13 (by decide) (by decide) (by decide) (by decide), hr13])
    (by simp [s3, ImpState.setReg, hs2_r 14 (by decide) (by decide) (by decide) (by decide), hr14])
    rfl rfl (by simp [RExpr.eval, hs3_r11]) (by simp only [RExpr.maxVal, hs3_r11, h0C, encZ_ofNat]; omega)
    (by omega) (by omega) hmem_out
  -- Term 2: `encZNegBImp 11 12`, emitSingle `[(N+i, false)]`
  let s4 := u1.setReg 12 (encZ (-h0C))
  have hs4_run : (encZNegBImp 11 12).Run u1 s4 20 V M := by
    rw [show s4 = u1.setReg 12 (encZNegNat (encZ h0C)) by rw [encZNegNat_encZ]]
    exact encZNegBImp_run (by rw [hrg1 11 (by decide), hs3_r11]) (by rw [show encZ h0C = 2 * (24 * P * P * s * s) from encZ_ofNat _]; omega)
  have hs4_r2 : s4.regs 2 = N := by simp [s4, ImpState.setReg, hrg1 2 (by decide), s3, hs2_r 2 (by decide) (by decide) (by decide) (by decide), hr2]
  have hs4_r15 : s4.regs 15 = i := by simp [s4, ImpState.setReg, hrg1 15 (by decide), s3, hs2_r 15 (by decide) (by decide) (by decide) (by decide), hr15]
  have hs4_r12 : s4.regs 12 = encZ (-h0C) := by simp [s4, ImpState.setReg]
  obtain ⟨u2, hu2, ho2, h14_2, hrg2, hlo2, hmo2⟩ := emitSinglePauliTerm14_run (coeffE := .reg 12) (qE := .add (.reg 2) (.reg 15)) (b := false)
    (s := s4) (base := outBase) (q := N + i) (acc := acc ++ pauliTermIntToNats T1) (c := -h0C) (V := V) (M := M)
    (by simp [s4, ImpState.setReg, hrg1 13 (by decide), s3, hs2_r 13 (by decide) (by decide) (by decide) (by decide), hr13])
    (by simpa [s4, ImpState.setReg] using h14_1) rfl rfl rfl rfl
    (by simp [RExpr.eval, hs4_r12])
    (by simp only [RExpr.maxVal, hs4_r12]; have := henc_neg (24 * P * P * s * s); dsimp only [h0C]; omega)
    (by simp [RExpr.eval, hs4_r2, hs4_r15]) (by simp only [RExpr.maxVal, RExpr.eval, hs4_r2, hs4_r15, max_le_iff]; omega)
    (by omega) (by simp [hpt_len]; omega) (by simp [hpt_len]; omega) hmo1
  -- Term 3: `r6 := k - 2`, `r11 := encZ h0Ch`, emitSlice false 2 (.reg 6)
  have hu2_lo : ∀ j < outBase, memRead u2.mem j = memRead st.mem j := fun j hj => (hlo2 j hj).trans (hlo1 j hj)
  have hu2_in : ∀ idx (hidx : idx < xs.length), memRead u2.mem idx = xs[idx] := fun idx hidx => by rw [hu2_lo idx (by omega)]; exact hmem_in idx hidx
  have hu2_r9 : u2.regs 9 = tBase := by rw [hrg2 9 (by decide)]; simp [s4, ImpState.setReg, hrg1 9 (by decide), s3, hs2_r 9 (by decide) (by decide) (by decide) (by decide), hr9]
  let s5 := u2.setReg 6 (k - 2)
  have hs5_run := BImp.Run.assign (dst := 6) (e := .sub (.load (.add (.reg 9) (.const 1))) (.const 2))
    (s := u2) (v := k - 2) (V := V) (M := M)
    (by simp [RExpr.eval, hu2_r9, hu2_lo (tBase + 1) (by omega), hld1])
    (by simp only [RExpr.maxVal, RExpr.eval, hu2_r9, hu2_lo (tBase + 1) (by omega), hld1, max_le_iff]; omega)
  have hs5_r4 : s5.regs 4 = P := by simp [s5, ImpState.setReg, hrg2 4 (by decide), s4, hrg1 4 (by decide), s3, hs2_r 4 (by decide) (by decide) (by decide) (by decide), hr4]
  have hs5_r5 : s5.regs 5 = s := by simp [s5, ImpState.setReg, hrg2 5 (by decide), s4, hrg1 5 (by decide), s3, hs2_r 5 (by decide) (by decide) (by decide) (by decide), hr5]
  let s6 := s5.setReg 11 (encZ h0Ch)
  have hs6_run := BImp.Run.assign (dst := 11) (e := .mul (.const 2) (.mul (.const 12) (.mul (.mul (.reg 4) (.reg 4)) (.mul (.reg 5) (.reg 5)))))
    (s := s5) (v := encZ h0Ch) (V := V) (M := M)
    (by simp only [RExpr.eval, hs5_r4, hs5_r5, h0Ch, encZ_ofNat]; ring)
    (by simp only [RExpr.maxVal, RExpr.eval, hs5_r4, hs5_r5, max_le_iff]; omega)
  have hs6_r6 : s6.regs 6 = k - 2 := by simp [s6, s5, ImpState.setReg]
  have hs6_r11 : s6.regs 11 = encZ h0Ch := by simp [s6, ImpState.setReg]
  obtain ⟨u3, hu3, ho3, h14_3, hrg3, hlo3, hmo3⟩ := emitSlicePauliTerm14_run (rBase := 9) (coeffE := .reg 11) (hasMed := false) (qMedE := .const 0) (medB := false)
    (startOff := 2) (lenE := .reg 6) (s := s6) (xs := xs) (tBase := tBase) (outBase := outBase) (qMed := 0) (sliceLen := k - 2) (V := V) (M := M)
    (acc := acc ++ pauliTermIntToNats T1 ++ pauliTermIntToNats T2) (c := h0Ch)
    (by decide) (by simp [s6, s5, ImpState.setReg, hu2_r9])
    (by simp [s6, s5, ImpState.setReg, hrg2 13 (by decide), s4, hrg1 13 (by decide), s3, hs2_r 13 (by decide) (by decide) (by decide) (by decide), hr13])
    (by simpa [s6, s5, ImpState.setReg] using h14_2) hxs_out htBase_xs hu2_in hmo2 rfl rfl
    (by simp [RExpr.eval, hs6_r11]) (by simp only [RExpr.maxVal, hs6_r11, h0Ch, encZ_ofNat]; omega)
    rfl rfl rfl (by simp [RExpr.maxVal]) rfl rfl (by simp [RExpr.eval, hs6_r6]) (by simp only [RExpr.maxVal, hs6_r6]; omega)
    (by omega) (by intro h; cases h) hxsV (by simp [hpt_len]; omega) (by simp [hpt_len]; omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at h14_3 hmo3
  -- Term 4: `encZNegBImp 11 12`, emitSlice true (N+i) false 2 (.reg 6)
  have hu3_lo : ∀ j < outBase, memRead u3.mem j = memRead st.mem j := fun j hj => (hlo3 j hj).trans (hu2_lo j hj)
  have hu3_in : ∀ idx (hidx : idx < xs.length), memRead u3.mem idx = xs[idx] := fun idx hidx => by rw [hu3_lo idx (by omega)]; exact hmem_in idx hidx
  let s7 := u3.setReg 12 (encZ (-h0Ch))
  have hs7_run : (encZNegBImp 11 12).Run u3 s7 20 V M := by
    rw [show s7 = u3.setReg 12 (encZNegNat (encZ h0Ch)) by rw [encZNegNat_encZ]]
    exact encZNegBImp_run (by rw [hrg3 11 (by decide), hs6_r11]) (by rw [show encZ h0Ch = 2 * (12 * P * P * s * s) from encZ_ofNat _]; omega)
  have hs7_r2 : s7.regs 2 = N := by simp [s7, ImpState.setReg, hrg3 2 (by decide), s6, s5, hrg2 2 (by decide), hs4_r2]
  have hs7_r6 : s7.regs 6 = k - 2 := by simp [s7, ImpState.setReg, hrg3 6 (by decide), hs6_r6]
  have hs7_r12 : s7.regs 12 = encZ (-h0Ch) := by simp [s7, ImpState.setReg]
  have hs7_r15 : s7.regs 15 = i := by simp [s7, ImpState.setReg, hrg3 15 (by decide), s6, s5, hrg2 15 (by decide), hs4_r15]
  obtain ⟨u4, hu4, ho4, h14_4, hrg4, hlo4, hmo4⟩ := emitSlicePauliTerm14_run (rBase := 9) (coeffE := .reg 12) (hasMed := true) (qMedE := .add (.reg 2) (.reg 15)) (medB := false)
    (startOff := 2) (lenE := .reg 6) (s := s7) (xs := xs) (tBase := tBase) (outBase := outBase) (qMed := N + i) (sliceLen := k - 2) (V := V) (M := M)
    (acc := acc ++ pauliTermIntToNats T1 ++ pauliTermIntToNats T2 ++ pauliTermIntToNats T3) (c := -h0Ch)
    (by decide) (by simp [s7, ImpState.setReg, hrg3 9 (by decide), s6, s5, hu2_r9])
    (by simp [s7, ImpState.setReg, hrg3 13 (by decide), s6, s5, hrg2 13 (by decide), s4, hrg1 13 (by decide), s3, hs2_r 13 (by decide) (by decide) (by decide) (by decide), hr13])
    (by simpa [s7, ImpState.setReg] using h14_3) hxs_out htBase_xs hu3_in hmo3 rfl rfl
    (by simp [RExpr.eval, hs7_r12])
    (by simp only [RExpr.maxVal, hs7_r12]; have := henc_neg (12 * P * P * s * s); dsimp only [h0Ch]; omega)
    rfl rfl (by simp [RExpr.eval, hs7_r2, hs7_r15]) (by simp only [RExpr.maxVal, RExpr.eval, hs7_r2, hs7_r15, max_le_iff]; omega)
    rfl rfl (by simp [RExpr.eval, hs7_r6]) (by simp only [RExpr.maxVal, hs7_r6]; omega)
    (by omega) (by intro _; omega) hxsV (by simp [hpt_len]; omega) (by simp [hpt_len]; omega)
  simp only [↓reduceIte] at h14_4 hmo4
  -- Term 5: `r11 := encZ vmC`, emitSlice true (N+i) true 0 (.const 1)
  have hu4_lo : ∀ j < outBase, memRead u4.mem j = memRead st.mem j := fun j hj => (hlo4 j hj).trans (hu3_lo j hj)
  have hu4_in : ∀ idx (hidx : idx < xs.length), memRead u4.mem idx = xs[idx] := fun idx hidx => by rw [hu4_lo idx (by omega)]; exact hmem_in idx hidx
  have hu4_r4 : u4.regs 4 = P := by rw [hrg4 4 (by decide)]; simp [s7, ImpState.setReg, hrg3 4 (by decide), s6, hs5_r4]
  have hu4_r5 : u4.regs 5 = s := by rw [hrg4 5 (by decide)]; simp [s7, ImpState.setReg, hrg3 5 (by decide), s6, hs5_r5]
  have hu4_r10 : u4.regs 10 = a := by rw [hrg4 10 (by decide)]; simp [s7, ImpState.setReg, hrg3 10 (by decide), s6, s5, hrg2 10 (by decide), s4, hrg1 10 (by decide), s3, hs2_r10]
  let s8 := u4.setReg 11 (encZ vmC)
  have hs8_run := BImp.Run.assign (dst := 11) (e := .mul (.const 2) (.mul (.const 6) (.mul (.mul (.reg 5) (.reg 4)) (.reg 10))))
    (s := u4) (v := encZ vmC) (V := V) (M := M)
    (by simp only [RExpr.eval, hu4_r4, hu4_r5, hu4_r10, vmC, encZ_ofNat]; ring)
    (by simp only [RExpr.maxVal, RExpr.eval, hu4_r4, hu4_r5, hu4_r10, max_le_iff]; omega)
  have hs8_r2 : s8.regs 2 = N := by simp [s8, ImpState.setReg, hrg4 2 (by decide), hs7_r2]
  have hs8_r11 : s8.regs 11 = encZ vmC := by simp [s8, ImpState.setReg]
  have hs8_r15 : s8.regs 15 = i := by simp [s8, ImpState.setReg, hrg4 15 (by decide), hs7_r15]
  have hs8_r9 : s8.regs 9 = tBase := by simp [s8, ImpState.setReg, hrg4 9 (by decide), s7, hrg3 9 (by decide), s6, s5, hu2_r9]
  have hs8_r13 : s8.regs 13 = outBase := by simp [s8, ImpState.setReg, hrg4 13 (by decide), s7, hrg3 13 (by decide), s6, s5, hrg2 13 (by decide), s4, hrg1 13 (by decide), s3, hs2_r 13 (by decide) (by decide) (by decide) (by decide), hr13]
  obtain ⟨u5, hu5, ho5, h14_5, hrg5, hlo5, hmo5⟩ := emitSlicePauliTerm14_run (rBase := 9) (coeffE := .reg 11) (hasMed := true) (qMedE := .add (.reg 2) (.reg 15)) (medB := true)
    (startOff := 0) (lenE := .const 1) (s := s8) (xs := xs) (tBase := tBase) (outBase := outBase) (qMed := N + i) (sliceLen := 1) (V := V) (M := M)
    (acc := acc ++ pauliTermIntToNats T1 ++ pauliTermIntToNats T2 ++ pauliTermIntToNats T3 ++ pauliTermIntToNats T4) (c := vmC)
    (by decide) hs8_r9 hs8_r13 (by simpa [s8, ImpState.setReg] using h14_4) hxs_out htBase_xs hu4_in hmo4 rfl rfl
    (by simp [RExpr.eval, hs8_r11]) (by simp only [RExpr.maxVal, hs8_r11, vmC, encZ_ofNat]; omega)
    rfl rfl (by simp [RExpr.eval, hs8_r2, hs8_r15]) (by simp only [RExpr.maxVal, RExpr.eval, hs8_r2, hs8_r15, max_le_iff]; omega)
    rfl rfl rfl (by simp [RExpr.maxVal]; omega) (by omega) (by intro _; omega) hxsV (by simp [hpt_len]; omega) (by simp [hpt_len]; omega)
  simp only [↓reduceIte] at h14_5 hmo5
  -- Term 6: `r6 := mem[r9]`, `signAdjustR11ToR12 true`, emitSlice true (N+i) true 1 (.const 1)
  have hu5_lo : ∀ j < outBase, memRead u5.mem j = memRead st.mem j := fun j hj => (hlo5 j hj).trans (hu4_lo j hj)
  have hu5_in : ∀ idx (hidx : idx < xs.length), memRead u5.mem idx = xs[idx] := fun idx hidx => by rw [hu5_lo idx (by omega)]; exact hmem_in idx hidx
  have hu5_r9 : u5.regs 9 = tBase := by rw [hrg5 9 (by decide), hs8_r9]
  let s9 := u5.setReg 6 cE
  have hs9_run := BImp.Run.assign (dst := 6) (e := .load (.reg 9)) (s := u5) (v := cE) (V := V) (M := M)
    (by simp [RExpr.eval, hu5_r9, hu5_lo tBase (by omega), hld0])
    (by simp only [RExpr.maxVal, RExpr.eval, hu5_r9, hu5_lo tBase (by omega), hld0, max_le_iff]; omega)
  let s10 := s9.setReg 12 (encZ (sgn * vmC))
  have hs10_run : (signAdjustR11ToR12 true).Run s9 s10 35 V M := by
    have h := signAdjustR11ToR12_run true (s := s9) (cE := cE) (v := 6 * s * P * a) (V := V) (M := M)
      (by simp [s9, ImpState.setReg]) (by simp [s9, ImpState.setReg, hrg5 11 (by decide), hs8_r11, vmC]) (by omega)
    simpa [s10, sgn, vmC] using h
  have hs10_r2 : s10.regs 2 = N := by simp [s10, s9, ImpState.setReg, hrg5 2 (by decide), hs8_r2]
  have hs10_r12 : s10.regs 12 = encZ (sgn * vmC) := by simp [s10, ImpState.setReg]
  have hs10_r15 : s10.regs 15 = i := by simp [s10, s9, ImpState.setReg, hrg5 15 (by decide), hs8_r15]
  obtain ⟨u6, hu6, ho6, h14_6, hrg6, hlo6, hmo6⟩ := emitSlicePauliTerm14_run (rBase := 9) (coeffE := .reg 12) (hasMed := true) (qMedE := .add (.reg 2) (.reg 15)) (medB := true)
    (startOff := 1) (lenE := .const 1) (s := s10) (xs := xs) (tBase := tBase) (outBase := outBase) (qMed := N + i) (sliceLen := 1) (V := V) (M := M)
    (acc := acc ++ pauliTermIntToNats T1 ++ pauliTermIntToNats T2 ++ pauliTermIntToNats T3 ++ pauliTermIntToNats T4 ++ pauliTermIntToNats T5) (c := sgn * vmC)
    (by decide) (by simp [s10, s9, ImpState.setReg, hu5_r9]) (by simp [s10, s9, ImpState.setReg, hrg5 13 (by decide), hs8_r13])
    (by simp only [s10, s9, ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 12), Function.update_of_ne (by decide : (14 : Fin 16) ≠ 6)]; exact h14_5) hxs_out htBase_xs hu5_in hmo5 rfl rfl
    (by simp [RExpr.eval, hs10_r12])
    (by simp only [RExpr.maxVal, hs10_r12]; dsimp only [sgn, vmC]; split_ifs
        · rw [one_mul, encZ_ofNat]; omega
        · rw [neg_mul, one_mul]; have := henc_neg (6 * s * P * a); omega)
    rfl rfl (by simp [RExpr.eval, hs10_r2, hs10_r15]) (by simp only [RExpr.maxVal, RExpr.eval, hs10_r2, hs10_r15, max_le_iff]; omega)
    rfl rfl rfl (by simp [RExpr.maxVal]; omega) (by omega) (by intro _; omega) hxsV (by simp [hpt_len]; omega) (by simp [hpt_len]; omega)
  simp only [↓reduceIte] at h14_6 hmo6
  -- Term 7: `r11 := encZ (2 * aSq)`, emitConst
  have hu6_lo : ∀ j < outBase, memRead u6.mem j = memRead st.mem j := fun j hj => (hlo6 j hj).trans (hu5_lo j hj)
  have hu6_in : ∀ idx (hidx : idx < xs.length), memRead u6.mem idx = xs[idx] := fun idx hidx => by rw [hu6_lo idx (by omega)]; exact hmem_in idx hidx
  have hu6_r10 : u6.regs 10 = a := by rw [hrg6 10 (by decide)]; simp [s10, s9, ImpState.setReg, hrg5 10 (by decide), s8, hu4_r10]
  let s11 := u6.setReg 11 (encZ (2 * aSq))
  have hs11_run := BImp.Run.assign (dst := 11) (e := .mul (.const 2) (.mul (.const 2) (.mul (.reg 10) (.reg 10))))
    (s := u6) (v := encZ (2 * aSq)) (V := V) (M := M)
    (by simp only [RExpr.eval, hu6_r10, aSq, show (2 : ℤ) * (a * a : ℕ) = ((2 * (a * a) : ℕ) : ℤ) by push_cast; ring, encZ_ofNat])
    (by simp only [RExpr.maxVal, RExpr.eval, hu6_r10, max_le_iff]; omega)
  have hs11_r11 : s11.regs 11 = encZ (2 * aSq) := by simp [s11, ImpState.setReg]
  obtain ⟨u7, hu7, ho7, h14_7, hrg7, hlo7, hmo7⟩ := emitConstPauliTerm14_run (coeffE := .reg 11) (s := s11)
    (base := outBase) (acc := acc ++ pauliTermIntToNats T1 ++ pauliTermIntToNats T2 ++ pauliTermIntToNats T3 ++ pauliTermIntToNats T4 ++ pauliTermIntToNats T5 ++ pauliTermIntToNats T6)
    (c := 2 * aSq) (V := V) (M := M)
    (by simp [s11, ImpState.setReg, hrg6 13 (by decide), s10, s9, hrg5 13 (by decide), hs8_r13])
    (by simp only [s11, ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 11)]; exact h14_6) rfl rfl (by simp [RExpr.eval, hs11_r11])
    (by simp only [RExpr.maxVal, hs11_r11, aSq, show (2 : ℤ) * (a * a : ℕ) = ((2 * (a * a) : ℕ) : ℤ) by push_cast; ring, encZ_ofNat]; omega)
    (by simp [hpt_len]; omega) (by simp [hpt_len]; omega) hmo6
  -- Term 8: `r6 := k - 2`, `r12 := encZ aSq`, `encZNegBImp 12 12`, emitSlice false 2 (.reg 6)
  have hu7_lo : ∀ j < outBase, memRead u7.mem j = memRead st.mem j := fun j hj => (hlo7 j hj).trans (hu6_lo j hj)
  have hu7_in : ∀ idx (hidx : idx < xs.length), memRead u7.mem idx = xs[idx] := fun idx hidx => by rw [hu7_lo idx (by omega)]; exact hmem_in idx hidx
  have hu7_r9 : u7.regs 9 = tBase := by rw [hrg7 9 (by decide)]; simp [s11, ImpState.setReg, hrg6 9 (by decide), s10, s9, hu5_r9]
  let s12 := u7.setReg 6 (k - 2)
  have hs12_run := BImp.Run.assign (dst := 6) (e := .sub (.load (.add (.reg 9) (.const 1))) (.const 2))
    (s := u7) (v := k - 2) (V := V) (M := M)
    (by simp [RExpr.eval, hu7_r9, hu7_lo (tBase + 1) (by omega), hld1])
    (by simp only [RExpr.maxVal, RExpr.eval, hu7_r9, hu7_lo (tBase + 1) (by omega), hld1, max_le_iff]; omega)
  have hs12_r10 : s12.regs 10 = a := by simp [s12, ImpState.setReg, hrg7 10 (by decide), s11, hu6_r10]
  let s13 := s12.setReg 12 (encZ aSq)
  have hs13_run := BImp.Run.assign (dst := 12) (e := .mul (.const 2) (.mul (.reg 10) (.reg 10)))
    (s := s12) (v := encZ aSq) (V := V) (M := M)
    (by simp only [RExpr.eval, hs12_r10, aSq, encZ_ofNat])
    (by simp only [RExpr.maxVal, RExpr.eval, hs12_r10, max_le_iff]; omega)
  let s14 := s13.setReg 12 (encZ (-aSq))
  have hs14_run : (encZNegBImp 12 12).Run s13 s14 20 V M := by
    rw [show s14 = s13.setReg 12 (encZNegNat (encZ aSq)) by rw [encZNegNat_encZ]]
    exact encZNegBImp_run (by simp [s13, ImpState.setReg]) (by rw [show encZ aSq = 2 * (a * a) from encZ_ofNat _]; omega)
  have hs14_r6 : s14.regs 6 = k - 2 := by simp [s14, s13, s12, ImpState.setReg]
  have hs14_r12 : s14.regs 12 = encZ (-aSq) := by simp [s14, ImpState.setReg]
  obtain ⟨u8, hu8, ho8, h14_8, hrg8, hlo8, hmo8⟩ := emitSlicePauliTerm14_run (rBase := 9) (coeffE := .reg 12) (hasMed := false) (qMedE := .const 0) (medB := false)
    (startOff := 2) (lenE := .reg 6) (s := s14) (xs := xs) (tBase := tBase) (outBase := outBase) (qMed := 0) (sliceLen := k - 2) (V := V) (M := M)
    (acc := acc ++ pauliTermIntToNats T1 ++ pauliTermIntToNats T2 ++ pauliTermIntToNats T3 ++ pauliTermIntToNats T4 ++ pauliTermIntToNats T5 ++ pauliTermIntToNats T6 ++ pauliTermIntToNats T7)
    (c := -aSq) (by decide) (by simp [s14, s13, s12, ImpState.setReg, hu7_r9])
    (by simp [s14, s13, s12, ImpState.setReg, hrg7 13 (by decide), s11, hrg6 13 (by decide), s10, s9, hrg5 13 (by decide), hs8_r13])
    (by simpa [s14, s13, s12, ImpState.setReg] using h14_7) hxs_out htBase_xs hu7_in hmo7 rfl rfl
    (by simp [RExpr.eval, hs14_r12])
    (by simp only [RExpr.maxVal, hs14_r12]; have := henc_neg (a * a); dsimp only [aSq]; omega)
    rfl rfl rfl (by simp [RExpr.maxVal]) rfl rfl (by simp [RExpr.eval, hs14_r6]) (by simp only [RExpr.maxVal, hs14_r6]; omega)
    (by omega) (by intro h; cases h) hxsV (by simp [hpt_len]; omega) (by simp [hpt_len]; omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at h14_8 hmo8
  -- Term 9: `r6 := mem[r9]`, `signAdjustR11ToR12 true`, emitSlice false 0 (.const 2), `r15 := r15 + 1`
  have hu8_lo : ∀ j < outBase, memRead u8.mem j = memRead st.mem j := fun j hj => (hlo8 j hj).trans (hu7_lo j hj)
  have hu8_in : ∀ idx (hidx : idx < xs.length), memRead u8.mem idx = xs[idx] := fun idx hidx => by rw [hu8_lo idx (by omega)]; exact hmem_in idx hidx
  have hu8_r9 : u8.regs 9 = tBase := by rw [hrg8 9 (by decide)]; simp [s14, s13, s12, ImpState.setReg, hu7_r9]
  let s15 := u8.setReg 6 cE
  have hs15_run := BImp.Run.assign (dst := 6) (e := .load (.reg 9)) (s := u8) (v := cE) (V := V) (M := M)
    (by simp [RExpr.eval, hu8_r9, hu8_lo tBase (by omega), hld0])
    (by simp only [RExpr.maxVal, RExpr.eval, hu8_r9, hu8_lo tBase (by omega), hld0, max_le_iff]; omega)
  let s16 := s15.setReg 12 (encZ (sgn * (2 * aSq)))
  have hs16_run : (signAdjustR11ToR12 true).Run s15 s16 35 V M := by
    have h := signAdjustR11ToR12_run true (s := s15) (cE := cE) (v := 2 * (a * a)) (V := V) (M := M)
      (by simp [s15, ImpState.setReg])
      (by simp [s15, ImpState.setReg, hrg8 11 (by decide), s14, s13, s12, hrg7 11 (by decide), hs11_r11, aSq,
            show (2 : ℤ) * (a * a : ℕ) = ((2 * (a * a) : ℕ) : ℤ) by push_cast; ring])
      (by omega)
    simpa [s16, sgn, aSq, show (2 : ℤ) * (a * a : ℕ) = ((2 * (a * a) : ℕ) : ℤ) by push_cast; ring] using h
  have hs16_r12 : s16.regs 12 = encZ (sgn * (2 * aSq)) := by simp [s16, ImpState.setReg]
  obtain ⟨u9, hu9, ho9, h14_9, hrg9, hlo9, hmo9⟩ := emitSlicePauliTerm14_run (rBase := 9) (coeffE := .reg 12) (hasMed := false) (qMedE := .const 0) (medB := false)
    (startOff := 0) (lenE := .const 2) (s := s16) (xs := xs) (tBase := tBase) (outBase := outBase) (qMed := 0) (sliceLen := 2) (V := V) (M := M)
    (acc := acc ++ pauliTermIntToNats T1 ++ pauliTermIntToNats T2 ++ pauliTermIntToNats T3 ++ pauliTermIntToNats T4 ++ pauliTermIntToNats T5 ++ pauliTermIntToNats T6 ++ pauliTermIntToNats T7 ++ pauliTermIntToNats T8)
    (c := sgn * (2 * aSq)) (by decide) (by simp [s16, s15, ImpState.setReg, hu8_r9])
    (by simp [s16, s15, ImpState.setReg, hrg8 13 (by decide), s14, s13, s12, hrg7 13 (by decide), s11, hrg6 13 (by decide), s10, s9, hrg5 13 (by decide), hs8_r13])
    (by simpa [s16, s15, ImpState.setReg] using h14_8) hxs_out htBase_xs hu8_in hmo8 rfl rfl
    (by simp [RExpr.eval, hs16_r12])
    (by simp only [RExpr.maxVal, hs16_r12]; dsimp only [sgn, aSq]
        rw [show (2 : ℤ) * (a * a : ℕ) = ((2 * (a * a) : ℕ) : ℤ) by push_cast; ring]
        split_ifs
        · rw [one_mul, encZ_ofNat]; omega
        · rw [neg_mul, one_mul]; have := henc_neg (2 * (a * a)); omega)
    rfl rfl rfl (by simp [RExpr.maxVal]) rfl rfl rfl (by simp [RExpr.maxVal]; omega) (by omega) (by intro h; cases h) hxsV
    (by simp [hpt_len]; omega) (by simp [hpt_len]; omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at h14_9 hmo9
  have hu9_r15 : u9.regs 15 = i := by
    rw [hrg9 15 (by decide)]; simp [s16, s15, ImpState.setReg, hrg8 15 (by decide), s14, s13, s12, hrg7 15 (by decide), s11, hrg6 15 (by decide), hs10_r15]
  let sf := u9.setReg 15 (i + 1)
  have hsf_run := BImp.Run.assign (dst := 15) (e := .add (.reg 15) (.const 1)) (s := u9) (v := i + 1) (V := V) (M := M)
    (by simp [RExpr.eval, hu9_r15]) (by simp only [RExpr.maxVal, RExpr.eval, hu9_r15, max_le_iff]; omega)
  -- Match the 9 terms to `seg`
  have hseg_eq : acc ++ pauliTermIntToNats T1 ++ pauliTermIntToNats T2 ++ pauliTermIntToNats T3 ++
      pauliTermIntToNats T4 ++ pauliTermIntToNats T5 ++ pauliTermIntToNats T6 ++
      pauliTermIntToNats T7 ++ pauliTermIntToNats T8 ++ pauliTermIntToNats T9 = acc ++ seg := by
    simp only [List.append_assoc]; congr 1
    have hA : t.ops.take 1 = opA := by
      dsimp only [t, opA, fop]; rw [list_take_range_map _ k 1 (by omega)]; simp
    have hB : (t.ops.drop 1).take 1 = opB := by
      dsimp only [t, opB, fop]; exact list_drop_take_range_map fop k 1 1 (by omega)
    have hC : t.ops.drop 2 = opC := by
      dsimp only [t, opC, fop]; exact list_drop_range_map fop k 2 (by omega)
    have hAB : t.ops.take 1 ++ (t.ops.drop 1).take 1 = opAB := by
      rw [hA, hB]; dsimp only [opA, opB, opAB]; simp [List.range_succ]
    have hca : t.coeff.natAbs = cE / 2 := decZ_natAbs cE
    dsimp only [seg, splitOneTermList]
    simp only [↓reduceIte, hca, ← ha_eq, hA, hB, hC, hAB, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  have hchain := hs1_run.seq (hs2_run.seq (hs3_run.seq (hu1.seq (hs4_run.seq (hu2.seq (hs5_run.seq (hs6_run.seq (hu3.seq (hs7_run.seq (hu4.seq (hs8_run.seq (hu5.seq (hs9_run.seq (hs10_run.seq (hu6.seq (hs11_run.seq (hu7.seq (hs12_run.seq (hs13_run.seq (hs14_run.seq (hu8.seq (hs15_run.seq (hs16_run.seq (hu9.seq (hsf_run.seq (BImp.Run.skip sf V M))))))))))))))))))))))))))
  refine ⟨sf, hchain.mono (by simp only [RExpr.steps, hrad_eq]; omega) le_rfl le_rfl,
    by change u9.out = st.out; rw [ho9]; change u8.out = st.out; rw [ho8]; change u7.out = st.out; rw [ho7]; change u6.out = st.out; rw [ho6]; change u5.out = st.out; rw [ho5]; change u4.out = st.out; rw [ho4]; change u3.out = st.out; rw [ho3]; change u2.out = st.out; rw [ho2]; change u1.out = st.out; exact ho1,
    by simp only [sf, ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 15)]; exact h14_9.trans (congrArg List.length hseg_eq),
    by simp [sf, ImpState.setReg],
    fun r h6 h10 h11 h12 h14 h15 => by
      simp only [sf, ImpState.setReg, Function.update_of_ne h15]
      rw [hrg9 r h14]; simp only [s16, s15, ImpState.setReg, Function.update_of_ne h12, Function.update_of_ne h6]
      rw [hrg8 r h14]; simp only [s14, s13, s12, ImpState.setReg, Function.update_of_ne h12, Function.update_of_ne h6]
      rw [hrg7 r h14]; simp only [s11, ImpState.setReg, Function.update_of_ne h11]
      rw [hrg6 r h14]; simp only [s10, s9, ImpState.setReg, Function.update_of_ne h12, Function.update_of_ne h6]
      rw [hrg5 r h14]; simp only [s8, ImpState.setReg, Function.update_of_ne h11]
      rw [hrg4 r h14]; simp only [s7, ImpState.setReg, Function.update_of_ne h12]
      rw [hrg3 r h14]; simp only [s6, s5, ImpState.setReg, Function.update_of_ne h11, Function.update_of_ne h6]
      rw [hrg2 r h14]; simp only [s4, ImpState.setReg, Function.update_of_ne h12]
      rw [hrg1 r h14]; simp only [s3, ImpState.setReg, Function.update_of_ne h11]
      exact hs2_r r h6 h10 h11 h12,
    fun j hj => (hlo9 j hj).trans (hu8_lo j hj),
    fun j hj => by
      change memRead u9.mem (outBase + j) = (acc ++ seg)[j]
      have hj' : j < (acc ++ pauliTermIntToNats T1 ++ pauliTermIntToNats T2 ++ pauliTermIntToNats T3 ++
          pauliTermIntToNats T4 ++ pauliTermIntToNats T5 ++ pauliTermIntToNats T6 ++
          pauliTermIntToNats T7 ++ pauliTermIntToNats T8 ++ pauliTermIntToNats T9).length := by rwa [hseg_eq]
      have hget : ∀ (l₁ l₂ : List ℕ), l₁ = l₂ → ∀ (k : ℕ) (h1 : k < l₁.length) (h2 : k < l₂.length), l₁[k]'h1 = l₂[k]'h2 := by
        rintro _ _ rfl _ _ _; rfl
      exact (hmo9 j hj').trans (hget _ _ hseg_eq j hj' hj)⟩

set_option maxHeartbeats 600000 in
lemma splitOneTermGen_run (thresh : ℕ) (hth : 2 ≤ thresh ∧ thresh ≤ 5)
    {xs : List ℕ} {st : ImpState} {N P s i tBase outBase cE k V M : ℕ} {acc : List ℕ}
    (hr2 : st.regs 2 = N) (hr4 : st.regs 4 = P) (hr5 : st.regs 5 = s)
    (hr9 : st.regs 9 = tBase) (hr13 : st.regs 13 = outBase) (hr14 : st.regs 14 = acc.length) (hr15 : st.regs 15 = i)
    (hxs_out : xs.length ≤ outBase) (htBase_xs : tBase + 14 ≤ xs.length)
    (hmem_in : ∀ idx (hidx : idx < xs.length), memRead st.mem idx = xs[idx])
    (hmem_out : ∀ j (hj : j < acc.length), memRead st.mem (outBase + j) = acc[j])
    (hcE_eq : xs[tBase]?.getD 0 = cE) (hk_eq : xs[tBase + 1]?.getD 0 = k)
    (hk_gt : thresh < k) (hk_le : k ≤ 6) (hP1 : 1 ≤ P) (hs1 : 1 ≤ s)
    (hxsV : ∀ x ∈ xs, x ≤ V)
    (hV_rad : ((cE / 2) * P * P + 1) ^ 2 + 2 ≤ V)
    (hV_h0 : 2 * P * P * s * s + 4 ≤ V)
    (hV_vm : 2 * s * P * Nat.sqrt ((cE / 2) * P * P) + 4 ≤ V)
    (hV_a2 : 2 * Nat.sqrt ((cE / 2) * P * P) * Nat.sqrt ((cE / 2) * P * P) + 4 ≤ V)
    (hV_b : max (outBase + acc.length + 70) (max (N + i + 2) (max (tBase + 14) (max (cE + 4) 100))) ≤ V)
    (hM : outBase + acc.length + 70 ≤ M) :
    let t : PauliXZTermInt := ⟨decZ cE, (List.range k).map fun m =>
      (xs[tBase + 2 + 2 * m]?.getD 0, xs[tBase + 2 + 2 * m + 1]?.getD 0 != 0)⟩
    let seg : List ℕ := (splitOneTermList thresh false N P s i t).flatMap pauliTermIntToNats
    ∃ sf : ImpState,
      (splitOneTermBImp thresh false).Run st sf (40 * (Nat.log 2 ((cE / 2) * P * P + 1) + 2) + 1800) V M ∧
      sf.out = st.out ∧
      sf.regs 14 = (acc ++ seg).length ∧
      sf.regs 15 = i + 1 ∧
      (∀ r, r ≠ 6 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → sf.regs r = st.regs r) ∧
      (∀ j < outBase, memRead sf.mem j = memRead st.mem j) ∧
      (∀ j (hj : j < (acc ++ seg).length), memRead sf.mem (outBase + j) = (acc ++ seg)[j]) := by
  intro t seg
  have hidx0 : tBase < xs.length := by omega
  have hidx1 : tBase + 1 < xs.length := by omega
  have hld0 : memRead st.mem tBase = cE := by
    rw [hmem_in tBase hidx0]; rw [List.getElem?_eq_getElem hidx0] at hcE_eq; exact hcE_eq
  have hld1 : memRead st.mem (tBase + 1) = k := by
    rw [hmem_in (tBase + 1) hidx1]; rw [List.getElem?_eq_getElem hidx1] at hk_eq; exact hk_eq
  set rad := (cE / 2) * (P * P)
  have hrad_eq : rad = (cE / 2) * P * P := by dsimp only [rad]; ring
  set a := Nat.sqrt rad
  have ha_eq : a = Nat.sqrt ((cE / 2) * P * P) := by rw [← hrad_eq]
  have hrad_le_V : rad ≤ V := by
    have h1 : rad ≤ (rad + 1) ^ 2 := by nlinarith only
    rw [hrad_eq] at h1; omega
  have hP2s2_eq : P * P * (s * s) = P * P * s * s := by ring
  have hP2s2_le : P * P * (s * s) ≤ V := by
    have h2 : P * P * (s * s) ≤ 2 * P * P * s * s := by nlinarith only [hP2s2_eq]
    omega
  have hP2_le : P * P ≤ V := le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hs1)) hP2s2_le
  have hs2_le : s * s ≤ V := le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hP1 hP1)) hP2s2_le
  have hP_le : P ≤ V := le_trans (Nat.le_mul_self P) hP2_le
  have hs_le : s ≤ V := le_trans (Nat.le_mul_self s) hs2_le
  have ha_le : a ≤ V := by
    have h1 : a ≤ a * a := Nat.le_mul_self a
    have h2 : a * a ≤ 2 * a * a := by nlinarith only
    have h3 : 2 * a * a + 4 ≤ V := by rw [ha_eq]; exact hV_a2
    omega
  have hmul_sP : s * P ≤ V := by
    have hp := Nat.le_mul_self P; have hs' := Nat.le_mul_self s
    have h1 : P * s ≤ (P * P) * (s * s) := Nat.mul_le_mul hp hs'
    have h2 : s * P = P * s := Nat.mul_comm s P
    omega
  have h2h0_eq : 2 * (P * P * (s * s)) = 2 * P * P * s * s := by ring
  have h2vm_eq : 2 * (s * P * a) = 2 * s * P * a := by ring
  have h2a2_eq : 2 * (a * a) = 2 * a * a := by ring
  have hV_vm' : 2 * s * P * a + 4 ≤ V := by rw [ha_eq]; exact hV_vm
  have hV_a2' : 2 * a * a + 4 ≤ V := by rw [ha_eq]; exact hV_a2
  have henc_neg : ∀ n : ℕ, encZ (-(n : ℤ)) ≤ 2 * n + 1 := fun n => by unfold encZ; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> omega
  let s1 := st.setReg 6 rad
  have hs1_run := BImp.Run.assign (dst := 6) (e := .mul (.div (.load (.reg 9)) (.const 2)) (.mul (.reg 4) (.reg 4)))
    (s := st) (v := rad) (V := V) (M := M)
    (by simp [RExpr.eval, hr9, hr4, hld0, rad])
    (by simp only [RExpr.maxVal, RExpr.eval, hr9, hr4, hld0, max_le_iff]; omega)
  let s2 := ((s1.setReg 10 a).setReg 11 0).setReg 12 0
  have hs2_run := BImp.Run.sqrt (x := 6) (lo := 10) (hi := 11) (mid := 12) (s := s1) (v := rad) (V := V) (M := M)
    (by simp [s1, ImpState.setReg]) (by rw [hrad_eq]; exact hV_rad)
  have hs2_r : ∀ r, r ≠ 6 → r ≠ 10 → r ≠ 11 → r ≠ 12 → s2.regs r = st.regs r := fun r h6 h10 h11 h12 => by
    simp [s2, s1, ImpState.setReg, Function.update_of_ne h6, Function.update_of_ne h10,
      Function.update_of_ne h11, Function.update_of_ne h12]
  have hs2_r10 : s2.regs 10 = a := by simp [s2, ImpState.setReg]
  set h0C : ℤ := ((P * P * s * s : ℕ) : ℤ)
  set vmC : ℤ := ((s * P * a : ℕ) : ℤ)
  set aSq : ℤ := ((a * a : ℕ) : ℤ)
  set sgn : ℤ := if 0 ≤ decZ cE then 1 else -1
  let fop (m : ℕ) : ℕ × Bool := (xs[tBase + 2 + 2 * m]?.getD 0, xs[tBase + 2 + 2 * m + 1]?.getD 0 != 0)
  let opA : List (ℕ × Bool) := (List.range (thresh - 1)).map fun m => fop (0 + m)
  let opB : List (ℕ × Bool) := (List.range (k - (thresh - 1))).map fun m => fop ((thresh - 1) + m)
  let T1 : PauliXZTermInt := ⟨h0C, []⟩
  let T2 : PauliXZTermInt := ⟨-h0C, [(N + i, false)]⟩
  let T3 : PauliXZTermInt := ⟨vmC, (N + i, true) :: opA⟩
  let T4 : PauliXZTermInt := ⟨-(sgn * vmC), (N + i, true) :: opB⟩
  let T5 : PauliXZTermInt := ⟨aSq, []⟩
  have hpt_len : ∀ u : PauliXZTermInt, (pauliTermIntToNats u).length = 14 := fun _ => rfl
  -- Term 1: `r11 := encZ h0C`, emitConst
  let s3 := s2.setReg 11 (encZ h0C)
  have hs3_run := BImp.Run.assign (dst := 11) (e := .mul (.const 2) (.mul (.mul (.reg 4) (.reg 4)) (.mul (.reg 5) (.reg 5))))
    (s := s2) (v := encZ h0C) (V := V) (M := M)
    (by simp only [RExpr.eval, hs2_r 4 (by decide) (by decide) (by decide) (by decide),
          hs2_r 5 (by decide) (by decide) (by decide) (by decide), hr4, hr5, h0C, encZ_ofNat]; ring)
    (by simp only [RExpr.maxVal, RExpr.eval, hs2_r 4 (by decide) (by decide) (by decide) (by decide),
          hs2_r 5 (by decide) (by decide) (by decide) (by decide), hr4, hr5, max_le_iff]; omega)
  have hs3_r11 : s3.regs 11 = encZ h0C := by simp [s3, ImpState.setReg]
  obtain ⟨u1, hu1, ho1, h14_1, hrg1, hlo1, hmo1⟩ := emitConstPauliTerm14_run (coeffE := .reg 11) (s := s3)
    (base := outBase) (acc := acc) (c := h0C) (V := V) (M := M)
    (by simp [s3, ImpState.setReg, hs2_r 13 (by decide) (by decide) (by decide) (by decide), hr13])
    (by simp [s3, ImpState.setReg, hs2_r 14 (by decide) (by decide) (by decide) (by decide), hr14])
    rfl rfl (by simp [RExpr.eval, hs3_r11]) (by simp only [RExpr.maxVal, hs3_r11, h0C, encZ_ofNat]; omega)
    (by omega) (by omega) hmem_out
  -- Term 2: `encZNegBImp 11 12`, emitSingle `[(N+i, false)]`
  let s4 := u1.setReg 12 (encZ (-h0C))
  have hs4_run : (encZNegBImp 11 12).Run u1 s4 20 V M := by
    rw [show s4 = u1.setReg 12 (encZNegNat (encZ h0C)) by rw [encZNegNat_encZ]]
    exact encZNegBImp_run (by rw [hrg1 11 (by decide), hs3_r11]) (by rw [show encZ h0C = 2 * (P * P * s * s) from encZ_ofNat _]; omega)
  have hs4_r2 : s4.regs 2 = N := by simp [s4, ImpState.setReg, hrg1 2 (by decide), s3, hs2_r 2 (by decide) (by decide) (by decide) (by decide), hr2]
  have hs4_r15 : s4.regs 15 = i := by simp [s4, ImpState.setReg, hrg1 15 (by decide), s3, hs2_r 15 (by decide) (by decide) (by decide) (by decide), hr15]
  have hs4_r12 : s4.regs 12 = encZ (-h0C) := by simp [s4, ImpState.setReg]
  obtain ⟨u2, hu2, ho2, h14_2, hrg2, hlo2, hmo2⟩ := emitSinglePauliTerm14_run (coeffE := .reg 12) (qE := .add (.reg 2) (.reg 15)) (b := false)
    (s := s4) (base := outBase) (q := N + i) (acc := acc ++ pauliTermIntToNats T1) (c := -h0C) (V := V) (M := M)
    (by simp [s4, ImpState.setReg, hrg1 13 (by decide), s3, hs2_r 13 (by decide) (by decide) (by decide) (by decide), hr13])
    (by simpa [s4, ImpState.setReg] using h14_1) rfl rfl rfl rfl
    (by simp [RExpr.eval, hs4_r12])
    (by simp only [RExpr.maxVal, hs4_r12]; have := henc_neg (P * P * s * s); dsimp only [h0C]; omega)
    (by simp [RExpr.eval, hs4_r2, hs4_r15]) (by simp only [RExpr.maxVal, RExpr.eval, hs4_r2, hs4_r15, max_le_iff]; omega)
    (by omega) (by simp [hpt_len]; omega) (by simp [hpt_len]; omega) hmo1
  -- Term 3: `r11 := encZ vmC`, emitSlice true (N+i) true 0 (.const (thresh - 1))
  have hu2_lo : ∀ j < outBase, memRead u2.mem j = memRead st.mem j := fun j hj => (hlo2 j hj).trans (hlo1 j hj)
  have hu2_in : ∀ idx (hidx : idx < xs.length), memRead u2.mem idx = xs[idx] := fun idx hidx => by rw [hu2_lo idx (by omega)]; exact hmem_in idx hidx
  have hu2_r4 : u2.regs 4 = P := by rw [hrg2 4 (by decide)]; simp [s4, ImpState.setReg, hrg1 4 (by decide), s3, hs2_r 4 (by decide) (by decide) (by decide) (by decide), hr4]
  have hu2_r5 : u2.regs 5 = s := by rw [hrg2 5 (by decide)]; simp [s4, ImpState.setReg, hrg1 5 (by decide), s3, hs2_r 5 (by decide) (by decide) (by decide) (by decide), hr5]
  have hu2_r10 : u2.regs 10 = a := by rw [hrg2 10 (by decide)]; simp [s4, ImpState.setReg, hrg1 10 (by decide), s3, hs2_r10]
  let s5 := u2.setReg 11 (encZ vmC)
  have hs5_run := BImp.Run.assign (dst := 11) (e := .mul (.const 2) (.mul (.mul (.reg 5) (.reg 4)) (.reg 10)))
    (s := u2) (v := encZ vmC) (V := V) (M := M)
    (by simp only [RExpr.eval, hu2_r4, hu2_r5, hu2_r10, vmC, encZ_ofNat])
    (by simp only [RExpr.maxVal, RExpr.eval, hu2_r4, hu2_r5, hu2_r10, max_le_iff]; omega)
  have hs5_r2 : s5.regs 2 = N := by simp [s5, ImpState.setReg, hrg2 2 (by decide), hs4_r2]
  have hs5_r9 : s5.regs 9 = tBase := by simp [s5, ImpState.setReg, hrg2 9 (by decide), s4, hrg1 9 (by decide), s3, hs2_r 9 (by decide) (by decide) (by decide) (by decide), hr9]
  have hs5_r11 : s5.regs 11 = encZ vmC := by simp [s5, ImpState.setReg]
  have hs5_r13 : s5.regs 13 = outBase := by simp [s5, ImpState.setReg, hrg2 13 (by decide), s4, hrg1 13 (by decide), s3, hs2_r 13 (by decide) (by decide) (by decide) (by decide), hr13]
  have hs5_r15 : s5.regs 15 = i := by simp [s5, ImpState.setReg, hrg2 15 (by decide), hs4_r15]
  obtain ⟨u3, hu3, ho3, h14_3, hrg3, hlo3, hmo3⟩ := emitSlicePauliTerm14_run (rBase := 9) (coeffE := .reg 11) (hasMed := true) (qMedE := .add (.reg 2) (.reg 15)) (medB := true)
    (startOff := 0) (lenE := .const (thresh - 1)) (s := s5) (xs := xs) (tBase := tBase) (outBase := outBase) (qMed := N + i) (sliceLen := thresh - 1) (V := V) (M := M)
    (acc := acc ++ pauliTermIntToNats T1 ++ pauliTermIntToNats T2) (c := vmC)
    (by decide) hs5_r9 hs5_r13 (by simpa [s5, ImpState.setReg] using h14_2) hxs_out htBase_xs hu2_in hmo2 rfl rfl
    (by simp [RExpr.eval, hs5_r11]) (by simp only [RExpr.maxVal, hs5_r11, vmC, encZ_ofNat]; omega)
    rfl rfl (by simp [RExpr.eval, hs5_r2, hs5_r15]) (by simp only [RExpr.maxVal, RExpr.eval, hs5_r2, hs5_r15, max_le_iff]; omega)
    rfl rfl rfl (by simp [RExpr.maxVal]; omega) (by omega) (by intro _; omega) hxsV (by simp [hpt_len]; omega) (by simp [hpt_len]; omega)
  simp only [↓reduceIte] at h14_3 hmo3
  -- Term 4: `r6 := mem[r9]`, `signAdjustR11ToR12 false`, `r6 := k - (thresh - 1)`, emitSlice true (N+i) true (thresh - 1) (.reg 6)
  have hu3_lo : ∀ j < outBase, memRead u3.mem j = memRead st.mem j := fun j hj => (hlo3 j hj).trans (hu2_lo j hj)
  have hu3_in : ∀ idx (hidx : idx < xs.length), memRead u3.mem idx = xs[idx] := fun idx hidx => by rw [hu3_lo idx (by omega)]; exact hmem_in idx hidx
  have hu3_r9 : u3.regs 9 = tBase := by rw [hrg3 9 (by decide), hs5_r9]
  let s6 := u3.setReg 6 cE
  have hs6_run := BImp.Run.assign (dst := 6) (e := .load (.reg 9)) (s := u3) (v := cE) (V := V) (M := M)
    (by simp [RExpr.eval, hu3_r9, hu3_lo tBase (by omega), hld0])
    (by simp only [RExpr.maxVal, RExpr.eval, hu3_r9, hu3_lo tBase (by omega), hld0, max_le_iff]; omega)
  let s7 := s6.setReg 12 (encZ (-(sgn * vmC)))
  have hs7_run : (signAdjustR11ToR12 false).Run s6 s7 35 V M := by
    have h := signAdjustR11ToR12_run false (s := s6) (cE := cE) (v := s * P * a) (V := V) (M := M)
      (by simp [s6, ImpState.setReg]) (by simp [s6, ImpState.setReg, hrg3 11 (by decide), hs5_r11, vmC]) (by omega)
    simpa [s7, sgn, vmC] using h
  have hs7_r9 : s7.regs 9 = tBase := by simp [s7, s6, ImpState.setReg, hu3_r9]
  let s8 := s7.setReg 6 (k - (thresh - 1))
  have hs8_run := BImp.Run.assign (dst := 6) (e := .sub (.load (.add (.reg 9) (.const 1))) (.const (thresh - 1)))
    (s := s7) (v := k - (thresh - 1)) (V := V) (M := M)
    (by simp only [RExpr.eval, hs7_r9, s7, s6, ImpState.setReg_mem, hu3_lo (tBase + 1) (by omega), hld1])
    (by simp only [RExpr.maxVal, RExpr.eval, hs7_r9, s7, s6, ImpState.setReg_mem, hu3_lo (tBase + 1) (by omega), hld1, max_le_iff]; omega)
  have hs8_r2 : s8.regs 2 = N := by simp [s8, s7, s6, ImpState.setReg, hrg3 2 (by decide), hs5_r2]
  have hs8_r6 : s8.regs 6 = k - (thresh - 1) := by simp [s8, ImpState.setReg]
  have hs8_r12 : s8.regs 12 = encZ (-(sgn * vmC)) := by simp [s8, s7, ImpState.setReg]
  have hs8_r15 : s8.regs 15 = i := by simp [s8, s7, s6, ImpState.setReg, hrg3 15 (by decide), hs5_r15]
  obtain ⟨u4, hu4, ho4, h14_4, hrg4, hlo4, hmo4⟩ := emitSlicePauliTerm14_run (rBase := 9) (coeffE := .reg 12) (hasMed := true) (qMedE := .add (.reg 2) (.reg 15)) (medB := true)
    (startOff := thresh - 1) (lenE := .reg 6) (s := s8) (xs := xs) (tBase := tBase) (outBase := outBase) (qMed := N + i) (sliceLen := k - (thresh - 1)) (V := V) (M := M)
    (acc := acc ++ pauliTermIntToNats T1 ++ pauliTermIntToNats T2 ++ pauliTermIntToNats T3) (c := -(sgn * vmC))
    (by decide) (by simp [s8, ImpState.setReg, hs7_r9]) (by simp [s8, s7, s6, ImpState.setReg, hrg3 13 (by decide), hs5_r13])
    (by simp only [s8, s7, s6, ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 6), Function.update_of_ne (by decide : (14 : Fin 16) ≠ 12)]; exact h14_3) hxs_out htBase_xs hu3_in hmo3 rfl rfl
    (by simp [RExpr.eval, hs8_r12])
    (by simp only [RExpr.maxVal, hs8_r12]; dsimp only [sgn, vmC]; split_ifs
        · rw [one_mul]; have := henc_neg (s * P * a); omega
        · rw [neg_mul, one_mul, neg_neg, encZ_ofNat]; omega)
    rfl rfl (by simp [RExpr.eval, hs8_r2, hs8_r15]) (by simp only [RExpr.maxVal, RExpr.eval, hs8_r2, hs8_r15, max_le_iff]; omega)
    rfl rfl (by simp [RExpr.eval, hs8_r6]) (by simp only [RExpr.maxVal, hs8_r6]; omega)
    (by omega) (by intro _; omega) hxsV (by simp [hpt_len]; omega) (by simp [hpt_len]; omega)
  simp only [↓reduceIte] at h14_4 hmo4
  -- Term 5: `r11 := encZ aSq`, emitConst, `r15 := r15 + 1`
  have hu4_lo : ∀ j < outBase, memRead u4.mem j = memRead st.mem j := fun j hj => (hlo4 j hj).trans (hu3_lo j hj)
  have hu4_r10 : u4.regs 10 = a := by rw [hrg4 10 (by decide)]; simp [s8, s7, s6, ImpState.setReg, hrg3 10 (by decide), s5, hu2_r10]
  let s9 := u4.setReg 11 (encZ aSq)
  have hs9_run := BImp.Run.assign (dst := 11) (e := .mul (.const 2) (.mul (.reg 10) (.reg 10)))
    (s := u4) (v := encZ aSq) (V := V) (M := M)
    (by simp only [RExpr.eval, hu4_r10, aSq, encZ_ofNat])
    (by simp only [RExpr.maxVal, RExpr.eval, hu4_r10, max_le_iff]; omega)
  have hs9_r11 : s9.regs 11 = encZ aSq := by simp [s9, ImpState.setReg]
  obtain ⟨u5, hu5, ho5, h14_5, hrg5, hlo5, hmo5⟩ := emitConstPauliTerm14_run (coeffE := .reg 11) (s := s9)
    (base := outBase) (acc := acc ++ pauliTermIntToNats T1 ++ pauliTermIntToNats T2 ++ pauliTermIntToNats T3 ++ pauliTermIntToNats T4)
    (c := aSq) (V := V) (M := M)
    (by simp [s9, ImpState.setReg, hrg4 13 (by decide), s8, s7, s6, hrg3 13 (by decide), hs5_r13])
    (by simpa [s9, ImpState.setReg] using h14_4) rfl rfl (by simp [RExpr.eval, hs9_r11])
    (by simp only [RExpr.maxVal, hs9_r11, aSq, encZ_ofNat]; omega)
    (by simp [hpt_len]; omega) (by simp [hpt_len]; omega) hmo4
  have hu5_r15 : u5.regs 15 = i := by rw [hrg5 15 (by decide)]; simp [s9, ImpState.setReg, hrg4 15 (by decide), hs8_r15]
  let sf := u5.setReg 15 (i + 1)
  have hsf_run := BImp.Run.assign (dst := 15) (e := .add (.reg 15) (.const 1)) (s := u5) (v := i + 1) (V := V) (M := M)
    (by simp [RExpr.eval, hu5_r15]) (by simp only [RExpr.maxVal, RExpr.eval, hu5_r15, max_le_iff]; omega)
  have hseg_eq : acc ++ pauliTermIntToNats T1 ++ pauliTermIntToNats T2 ++ pauliTermIntToNats T3 ++
      pauliTermIntToNats T4 ++ pauliTermIntToNats T5 = acc ++ seg := by
    simp only [List.append_assoc]; congr 1
    have hA : t.ops.take (thresh - 1) = opA := by
      dsimp only [t, opA, fop]; rw [list_take_range_map _ k (thresh - 1) (by omega)]; simp
    have hB : t.ops.drop (thresh - 1) = opB := by
      dsimp only [t, opB, fop]; exact list_drop_range_map fop k (thresh - 1) (by omega)
    have hca : t.coeff.natAbs = cE / 2 := decZ_natAbs cE
    dsimp only [seg, splitOneTermList]
    simp only [Bool.false_eq_true, ↓reduceIte, hca, ← ha_eq, hA, hB, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  have hchain := hs1_run.seq (hs2_run.seq (hs3_run.seq (hu1.seq (hs4_run.seq (hu2.seq (hs5_run.seq (hu3.seq (hs6_run.seq (hs7_run.seq (hs8_run.seq (hu4.seq (hs9_run.seq (hu5.seq (hsf_run.seq (BImp.Run.skip sf V M)))))))))))))))
  refine ⟨sf, hchain.mono (by simp only [RExpr.steps, hrad_eq]; omega) le_rfl le_rfl,
    by change u5.out = st.out; rw [ho5]; change u4.out = st.out; rw [ho4]; change u3.out = st.out; rw [ho3]; change u2.out = st.out; rw [ho2]; change u1.out = st.out; exact ho1,
    by simp only [sf, ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 15)]; exact h14_5.trans (congrArg List.length hseg_eq),
    by simp [sf, ImpState.setReg],
    fun r h6 h10 h11 h12 h14 h15 => by
      simp only [sf, ImpState.setReg, Function.update_of_ne h15]
      rw [hrg5 r h14]; simp only [s9, ImpState.setReg, Function.update_of_ne h11]
      rw [hrg4 r h14]; simp only [s8, s7, s6, ImpState.setReg, Function.update_of_ne h12, Function.update_of_ne h6]
      rw [hrg3 r h14]; simp only [s5, ImpState.setReg, Function.update_of_ne h11]
      rw [hrg2 r h14]; simp only [s4, ImpState.setReg, Function.update_of_ne h12]
      rw [hrg1 r h14]; simp only [s3, ImpState.setReg, Function.update_of_ne h11]
      exact hs2_r r h6 h10 h11 h12,
    fun j hj => (hlo5 j hj).trans (hu4_lo j hj),
    fun j hj => by
      change memRead u5.mem (outBase + j) = (acc ++ seg)[j]
      have hj' : j < (acc ++ pauliTermIntToNats T1 ++ pauliTermIntToNats T2 ++ pauliTermIntToNats T3 ++
          pauliTermIntToNats T4 ++ pauliTermIntToNats T5).length := by rwa [hseg_eq]
      have hget : ∀ (l₁ l₂ : List ℕ), l₁ = l₂ → ∀ (k : ℕ) (h1 : k < l₁.length) (h2 : k < l₂.length), l₁[k]'h1 = l₂[k]'h2 := by
        rintro _ _ rfl _ _ _; rfl
      exact (hmo5 j hj').trans (hget _ _ hseg_eq j hj' hj)⟩

/-- Helper: `splitTerms` in `splitPauliRoundStruct` equals `flatMap` of `splitOneTermList` over `List.range toSplit.length`. -/
lemma splitTermsPass_append_singleton (thresh : ℕ) (split3to2 : Bool) (N P s : ℕ)
    (l : List PauliXZTermInt) (t : PauliXZTermInt) :
    ((List.range (l ++ [t]).length).flatMap fun i => splitOneTermList thresh split3to2 N P s i ((l ++ [t])[i]?.getD ⟨0, []⟩)) =
    ((List.range l.length).flatMap fun i => splitOneTermList thresh split3to2 N P s i (l[i]?.getD ⟨0, []⟩)) ++
    splitOneTermList thresh split3to2 N P s l.length t := by
  rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  congr 1
  · refine List.flatMap_congr fun i hi => ?_
    rw [List.getElem?_append_left (List.mem_range.mp hi)]
  · rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl

/-- Pass 4 run spec: `splitTermsPassBImp` emits all `splitTerms`! -/
lemma splitTermsPassBImp_run (thresh : ℕ) (split3to2 : Bool)
    (hth : if split3to2 then True else 2 ≤ thresh ∧ thresh ≤ 5)
    {xs : List ℕ} {G : GridPauliInt} {st : ImpState} {P s outBase logRad V M : ℕ} {acc : List ℕ}
    (hG : natListToGridPauliInt? xs = some G)
    (hr2 : st.regs 2 = G.N) (hr3 : st.regs 3 = G.terms.length)
    (hr4 : st.regs 4 = P) (hr5 : st.regs 5 = s)
    (hr13 : st.regs 13 = outBase) (hr14 : st.regs 14 = acc.length)
    (hxs_out : xs.length ≤ outBase) (hP1 : 1 ≤ P) (hs1 : 1 ≤ s)
    (hmem_in : ∀ idx (hidx : idx < xs.length), memRead st.mem idx = xs[idx])
    (hmem_out : ∀ j (hj : j < acc.length), memRead st.mem (outBase + j) = acc[j])
    (hxsV : ∀ x ∈ xs, x ≤ V)
    (hlog : ∀ x ∈ xs, Nat.log 2 (6 * (x / 2) * P * P + 1) ≤ logRad)
    (hV_rad : ∀ x ∈ xs, (6 * (x / 2) * P * P + 1) ^ 2 + 2 ≤ V)
    (hV_h0 : 48 * P * P * s * s + 4 ≤ V)
    (hV_vm : ∀ x ∈ xs, 12 * s * P * Nat.sqrt (6 * (x / 2) * P * P) + 4 ≤ V)
    (hV_a2 : ∀ x ∈ xs, 4 * Nat.sqrt (6 * (x / 2) * P * P) * Nat.sqrt (6 * (x / 2) * P * P) + 4 ≤ V)
    (hV_b : max (outBase + acc.length + 126 * G.terms.length + 20) (max (G.N + G.terms.length + 4) (max (xs.length + 14) 200)) ≤ V)
    (hV_x4 : ∀ x ∈ xs, x + 4 ≤ V)
    (hM : outBase + acc.length + 126 * G.terms.length ≤ M) :
    let threshEff := if split3to2 then 2 else thresh
    let toSplit := G.terms.filter fun t => decide (threshEff < t.ops.length)
    let splitFlat : List ℕ :=
      ((List.range toSplit.length).flatMap fun i =>
        splitOneTermList thresh split3to2 G.N P s i (toSplit[i]?.getD ⟨0, []⟩)).flatMap pauliTermIntToNats
    ∃ sf : ImpState,
      (splitTermsPassBImp thresh split3to2).Run st sf (G.terms.length * (40 * logRad + 3400) + 40) V M ∧
      sf.out = st.out ∧
      sf.regs 14 = (acc ++ splitFlat).length ∧
      (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → sf.regs r = st.regs r) ∧
      (∀ j < outBase, memRead sf.mem j = memRead st.mem j) ∧
      (∀ j (hj : j < (acc ++ splitFlat).length), memRead sf.mem (outBase + j) = (acc ++ splitFlat)[j]) := by
  intro threshEff toSplit splitFlat
  obtain ⟨hlen_xs, _, _, _, _, hterm_get⟩ := natListToGridPauliInt?_some_props hG
  let toSplitPref (m : ℕ) : List PauliXZTermInt :=
    (G.terms.take m).filter fun t => decide (threshEff < t.ops.length)
  let splitPref (m : ℕ) : List ℕ :=
    ((List.range (toSplitPref m).length).flatMap fun i =>
      splitOneTermList thresh split3to2 G.N P s i ((toSplitPref m)[i]?.getD ⟨0, []⟩)).flatMap pauliTermIntToNats
  have hsp_len : ∀ m ≤ G.terms.length, (splitPref m).length ≤ 126 * m := fun m _ => by
    have hgen : ∀ l : List PauliXZTermInt, (l.flatMap pauliTermIntToNats).length = 14 * l.length := fun l => by
      induction l with | nil => simp | cons _ tl ih => rw [List.flatMap_cons, List.length_append, ih]; simp [pauliTermIntToNats]; omega
    have h9 : ∀ n (f : ℕ → List PauliXZTermInt), (∀ i, (f i).length ≤ 9) → ((List.range n).flatMap f).length ≤ 9 * n := fun n f hf => by
      induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]; have := hf n; omega
    dsimp only [splitPref]; rw [hgen]
    have h1 := h9 (toSplitPref m).length (fun i => splitOneTermList thresh split3to2 G.N P s i ((toSplitPref m)[i]?.getD ⟨0, []⟩))
      (fun i => by unfold splitOneTermList; cases split3to2 <;> simp)
    have h2 : (toSplitPref m).length ≤ m := le_trans (List.length_filter_le (l := G.terms.take m) (p := fun t => decide (threshEff < t.ops.length))) (List.length_take_le m G.terms)
    omega
  have hthreshV : threshEff + 2 ≤ V := by dsimp only [threshEff]; cases split3to2 <;> simp_all <;> omega
  let s0 := st.setReg 15 0
  have hs0_run := BImp.Run.assign (dst := 15) (e := .const 0) (s := st) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
  let Inv : ℕ → ImpState → Prop := fun m st0 =>
    st0.out = st.out ∧ st0.regs 7 = m ∧ st0.regs 8 = G.terms.length ∧
    st0.regs 14 = (acc ++ splitPref m).length ∧ st0.regs 15 = (toSplitPref m).length ∧
    (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → st0.regs r = st.regs r) ∧
    (∀ j < outBase, memRead st0.mem j = memRead st.mem j) ∧
    (∀ j (hj : j < (acc ++ splitPref m).length), memRead st0.mem (outBase + j) = (acc ++ splitPref m)[j])
  unfold splitTermsPassBImp
  obtain ⟨sf, hsf, hloop⟩ := BImp.Run.forLoop (i := 7) (limReg := 8) (lim := .reg 3)
    (body := bSeq [
      .assign 9 (.add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 7)))),
      .ifNz (.lt (.const threshEff) (.load (.add (.reg 9) (.const 1))))
        (splitOneTermBImp thresh split3to2)
        .skip])
    (s := s0) (N := G.terms.length) (K := 40 * logRad + 3350) (V := V) (M := M) Inv
    (by simp [RExpr.eval, s0, ImpState.setReg, hr3]) (by simp [RExpr.maxVal, s0, ImpState.setReg, hr3]; omega) (by omega)
    (by refine ⟨rfl, by simp [ImpState.setReg], by simp [ImpState.setReg],
          by simp [s0, ImpState.setReg, splitPref, toSplitPref, hr14], by simp [s0, ImpState.setReg, toSplitPref],
          (fun r _ h7 h8 _ _ _ _ _ h15 => by simp [s0, ImpState.setReg, Function.update_of_ne h7, Function.update_of_ne h8, Function.update_of_ne h15]),
          (fun _ _ => rfl), (fun j hj => by simpa [s0, splitPref, toSplitPref] using hmem_out j (by simpa [splitPref, toSplitPref] using hj))⟩)
    (fun t ht st0 hinv => by
      rcases hinv with ⟨ho, h7, h8, h14, h15, hregs, hlo, hmo⟩
      have h2 : st0.regs 2 = G.N := by rw [hregs 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr2]
      have h4 : st0.regs 4 = P := by rw [hregs 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr4]
      have h5 : st0.regs 5 = s := by rw [hregs 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr5]
      have h13 : st0.regs 13 = outBase := by rw [hregs 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr13]
      set base := 4 + 2 * G.N + 14 * t
      have hbase14 : base + 14 ≤ xs.length := by omega
      have hidx0 : base < xs.length := by omega
      have hidx1 : base + 1 < xs.length := by omega
      set cE := xs[base]'hidx0
      set k := xs[base + 1]'hidx1
      have hcE_get : xs[base]?.getD 0 = cE := by rw [List.getElem?_eq_getElem hidx0]; rfl
      have hk_get : xs[base + 1]?.getD 0 = k := by rw [List.getElem?_eq_getElem hidx1]; rfl
      obtain ⟨hterm_eq, hk6, _⟩ := hterm_get t ht
      have hk_le6 : k ≤ 6 := by rwa [show 4 + 2 * G.N + 14 * t + 1 = base + 1 from rfl, hk_get] at hk6
      have htake_succ : G.terms.take (t + 1) = G.terms.take t ++ [G.terms[t]'ht] := by
        rw [List.take_add_one, List.getElem?_eq_getElem ht]; simp
      have hops_len : (G.terms[t]'ht).ops.length = k := by rw [hterm_eq]; simp [show 4 + 2 * G.N + 14 * t + 1 = base + 1 from rfl, hk_get]
      have hst0_in : ∀ idx (hidx : idx < xs.length), memRead st0.mem idx = xs[idx] := fun idx hidx => by
        rw [hlo idx (by omega)]; exact hmem_in idx hidx
      let st1 := st0.setReg 9 base
      have hst1 := BImp.Run.assign (dst := 9) (e := .add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 7))))
        (s := st0) (v := base) (V := V) (M := M)
        (by simp [RExpr.eval, h2, h7, base]; omega)
        (by simp only [RExpr.maxVal, RExpr.eval, h2, h7, max_le_iff]; omega)
      have hst1_r9 : st1.regs 9 = base := by simp [st1, ImpState.setReg]
      have hldK : memRead st1.mem (base + 1) = k := hst0_in (base + 1) hidx1
      have hcondV : (RExpr.lt (.const threshEff) (.load (.add (.reg 9) (.const 1)))).maxVal st1.regs st1.mem ≤ V := by
        simp only [RExpr.maxVal, RExpr.eval, hst1_r9, hldK, max_le_iff]; omega
      by_cases htk : threshEff < k
      · have hpref_succ : toSplitPref (t + 1) = toSplitPref t ++ [G.terms[t]'ht] := by
          dsimp only [toSplitPref]; rw [htake_succ, List.filter_append, List.filter_cons, List.filter_nil, hops_len]; simp [htk]
        have hsp_succ : splitPref (t + 1) = splitPref t ++
            (splitOneTermList thresh split3to2 G.N P s (toSplitPref t).length (G.terms[t]'ht)).flatMap pauliTermIntToNats := by
          dsimp only [splitPref]; rw [hpref_succ, splitTermsPass_append_singleton, List.flatMap_append]
        have hterm_eq' : G.terms[t]'ht = ⟨decZ cE, (List.range k).map fun m =>
            (xs[base + 2 + 2 * m]?.getD 0, xs[base + 2 + 2 * m + 1]?.getD 0 != 0)⟩ := by
          have hbd : 4 + 2 * G.N + 14 * t = base := rfl
          rw [hterm_eq, hbd, hcE_get, hk_get]
        have hlen_le_t : (toSplitPref t).length ≤ t :=
          le_trans (List.length_filter_le (l := G.terms.take t) (p := fun u => decide (threshEff < u.ops.length))) (List.length_take_le t G.terms)
        have hsp_t := hsp_len t (by omega)
        have hcE_mem : cE ∈ xs := List.getElem_mem hidx0
        have hcE_rad := hV_rad cE hcE_mem
        have hcE_vm := hV_vm cE hcE_mem
        have hcE_a2 := hV_a2 cE hcE_mem
        have hcE_log := hlog cE hcE_mem
        have hcE_4 := hV_x4 cE hcE_mem
        cases split3to2
        · -- `split3to2 = false`
          have hth' : 2 ≤ thresh ∧ thresh ≤ 5 := hth
          have hrad_le1 : (cE / 2) * P * P ≤ 6 * (cE / 2) * P * P := by
            rw [show 6 * (cE / 2) * P * P = 6 * ((cE / 2) * P * P) by ring]; omega
          have hsq_le : Nat.sqrt ((cE / 2) * P * P) ≤ Nat.sqrt (6 * (cE / 2) * P * P) :=
            Nat.sqrt_le_sqrt hrad_le1
          have hlog1 : Nat.log 2 ((cE / 2) * P * P + 1) ≤ logRad :=
            le_trans (Nat.log_mono_right (by omega)) hcE_log
          obtain ⟨st2, hst2, ho2, h14_2, h15_2, hrg2, hlo2, hmo2⟩ := splitOneTermGen_run thresh hth'
            (xs := xs) (st := st1) (N := G.N) (P := P) (s := s) (i := (toSplitPref t).length)
            (tBase := base) (outBase := outBase) (cE := cE) (k := k) (V := V) (M := M) (acc := acc ++ splitPref t)
            (by simp [st1, ImpState.setReg, h2]) (by simp [st1, ImpState.setReg, h4]) (by simp [st1, ImpState.setReg, h5])
            hst1_r9 (by simp [st1, ImpState.setReg, h13]) (by simp [st1, ImpState.setReg, h14]) (by simp [st1, ImpState.setReg, h15])
            hxs_out hbase14 hst0_in hmo hcE_get hk_get htk hk_le6 hP1 hs1 hxsV
            (le_trans (by have := Nat.pow_le_pow_left (by omega : (cE / 2) * P * P + 1 ≤ 6 * (cE / 2) * P * P + 1) 2; omega) hcE_rad)
            (by have h248 : 2 * P * P * s * s ≤ 48 * P * P * s * s := by
                  have h1 : 2 * (P * P * s * s) ≤ 48 * (P * P * s * s) := by omega
                  linarith only [h1]
                omega)
            (by have := Nat.mul_le_mul_left (2 * s * P) hsq_le
                have h212 : 2 * s * P * Nat.sqrt (6 * (cE / 2) * P * P) ≤ 12 * s * P * Nat.sqrt (6 * (cE / 2) * P * P) := by
                  have h1 : 2 * (s * P * Nat.sqrt (6 * (cE / 2) * P * P)) ≤ 12 * (s * P * Nat.sqrt (6 * (cE / 2) * P * P)) := by omega
                  linarith only [h1]
                linarith only [this, h212, hcE_vm])
            (by have := Nat.mul_le_mul hsq_le hsq_le
                have h24 : 2 * Nat.sqrt ((cE / 2) * P * P) * Nat.sqrt ((cE / 2) * P * P) ≤ 4 * Nat.sqrt (6 * (cE / 2) * P * P) * Nat.sqrt (6 * (cE / 2) * P * P) := by
                  nlinarith only [this]
                omega)
            (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
          have hif := BImp.Run.ifNz_true (c := .lt (.const threshEff) (.load (.add (.reg 9) (.const 1)))) (e := .skip)
            (by simp [RExpr.eval, hst1_r9, hldK, htk]) hcondV hst2
          refine ⟨st2, (hst1.seq (hif.seq (BImp.Run.skip st2 V M))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, ?_⟩
          refine ⟨by change st2.out = st.out; rw [ho2]; exact ho, by simp [ImpState.setReg],
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (8 : Fin 16) ≠ 7)]; rw [hrg2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [st1, ImpState.setReg, h8],
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 7)]; rw [h14_2, hsp_succ, ← List.append_assoc, hterm_eq'],
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (15 : Fin 16) ≠ 7)]; rw [h15_2, hpref_succ]; simp,
            fun r h6 h7' h8' h9 h10 h11 h12 h14' h15' => by
              simp only [ImpState.setReg, Function.update_of_ne h7']
              rw [hrg2 r h6 h10 h11 h12 h14' h15']; simp only [st1, ImpState.setReg, Function.update_of_ne h9]
              exact hregs r h6 h7' h8' h9 h10 h11 h12 h14' h15',
            fun j hj => by change memRead st2.mem j = memRead st.mem j; rw [hlo2 j hj]; exact hlo j hj,
            fun j hj => by
              change memRead st2.mem (outBase + j) = (acc ++ splitPref (t + 1))[j]
              have hj' : j < (acc ++ splitPref t ++ (splitOneTermList thresh false G.N P s (toSplitPref t).length ⟨decZ cE, (List.range k).map fun m => (xs[base + 2 + 2 * m]?.getD 0, xs[base + 2 + 2 * m + 1]?.getD 0 != 0)⟩).flatMap pauliTermIntToNats).length := by
                rwa [hsp_succ, ← List.append_assoc, hterm_eq'] at hj
              rw [hmo2 j hj']; simp only [hsp_succ, ← List.append_assoc, hterm_eq']⟩
        · -- `split3to2 = true`
          have hst1_eq : splitOneTermBImp thresh true = splitOneTermBImp 0 true := rfl
          have hlist_eq : ∀ u, splitOneTermList thresh true G.N P s (toSplitPref t).length u =
              splitOneTermList 0 true G.N P s (toSplitPref t).length u := fun _ => rfl
          obtain ⟨st2, hst2, ho2, h14_2, h15_2, hrg2, hlo2, hmo2⟩ := splitOneTerm3to2_run
            (xs := xs) (st := st1) (N := G.N) (P := P) (s := s) (i := (toSplitPref t).length)
            (tBase := base) (outBase := outBase) (cE := cE) (k := k) (V := V) (M := M) (acc := acc ++ splitPref t)
            (by simp [st1, ImpState.setReg, h2]) (by simp [st1, ImpState.setReg, h4]) (by simp [st1, ImpState.setReg, h5])
            hst1_r9 (by simp [st1, ImpState.setReg, h13]) (by simp [st1, ImpState.setReg, h14]) (by simp [st1, ImpState.setReg, h15])
            hxs_out hbase14 hst0_in hmo hcE_get hk_get htk hk_le6 hP1 hs1 hxsV hcE_rad hV_h0 hcE_vm hcE_a2
            (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
          rw [← hst1_eq] at hst2
          have hif := BImp.Run.ifNz_true (c := .lt (.const threshEff) (.load (.add (.reg 9) (.const 1)))) (e := .skip)
            (by simp [RExpr.eval, hst1_r9, hldK, htk]) hcondV hst2
          refine ⟨st2, (hst1.seq (hif.seq (BImp.Run.skip st2 V M))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, ?_⟩
          refine ⟨by change st2.out = st.out; rw [ho2]; exact ho, by simp [ImpState.setReg],
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (8 : Fin 16) ≠ 7)]; rw [hrg2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [st1, ImpState.setReg, h8],
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 7)]; rw [h14_2, hsp_succ, ← List.append_assoc, hterm_eq', hlist_eq],
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (15 : Fin 16) ≠ 7)]; rw [h15_2, hpref_succ]; simp,
            fun r h6 h7' h8' h9 h10 h11 h12 h14' h15' => by
              simp only [ImpState.setReg, Function.update_of_ne h7']
              rw [hrg2 r h6 h10 h11 h12 h14' h15']; simp only [st1, ImpState.setReg, Function.update_of_ne h9]
              exact hregs r h6 h7' h8' h9 h10 h11 h12 h14' h15',
            fun j hj => by change memRead st2.mem j = memRead st.mem j; rw [hlo2 j hj]; exact hlo j hj,
            fun j hj => by
              change memRead st2.mem (outBase + j) = (acc ++ splitPref (t + 1))[j]
              have hj' : j < (acc ++ splitPref t ++ (splitOneTermList 0 true G.N P s (toSplitPref t).length ⟨decZ cE, (List.range k).map fun m => (xs[base + 2 + 2 * m]?.getD 0, xs[base + 2 + 2 * m + 1]?.getD 0 != 0)⟩).flatMap pauliTermIntToNats).length := by
                rwa [hsp_succ, ← List.append_assoc, hterm_eq', hlist_eq] at hj
              rw [hmo2 j hj']; simp only [hsp_succ, ← List.append_assoc, hterm_eq', hlist_eq]⟩
      · have hpref_succ : toSplitPref (t + 1) = toSplitPref t := by
          dsimp only [toSplitPref]; rw [htake_succ, List.filter_append, List.filter_cons, List.filter_nil, hops_len]; simp [htk]
        have hsp_succ : splitPref (t + 1) = splitPref t := by simp only [splitPref, hpref_succ]
        have hif := BImp.Run.ifNz_false (c := .lt (.const threshEff) (.load (.add (.reg 9) (.const 1))))
          (t := splitOneTermBImp thresh split3to2)
          (by simp [RExpr.eval, hst1_r9, hldK, htk]) hcondV (BImp.Run.skip st1 V M)
        refine ⟨st1, (hst1.seq (hif.seq (BImp.Run.skip st1 V M))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, ?_⟩
        refine ⟨ho, by simp [ImpState.setReg], by simp [st1, ImpState.setReg, h8],
          by simp [st1, ImpState.setReg, hsp_succ, h14], by simp [st1, ImpState.setReg, hpref_succ, h15],
          fun r h6 h7' h8' h9 h10 h11 h12 h14' h15' => by
            simp only [st1, ImpState.setReg, Function.update_of_ne h7', Function.update_of_ne h9]
            exact hregs r h6 h7' h8' h9 h10 h11 h12 h14' h15',
          hlo, fun j hj => by simp only [hsp_succ] at hj ⊢; exact hmo j hj⟩)
  rcases hsf with ⟨ho, _, _, h14, _, hregs, hlo, hmo⟩
  have hfull : splitPref G.terms.length = splitFlat := by
    dsimp only [splitPref, toSplitPref, splitFlat, toSplit]; rw [List.take_length]
  rw [hfull] at h14 hmo
  refine ⟨sf, (hs0_run.seq (hloop.seq (BImp.Run.skip sf V M))).mono ?_ le_rfl le_rfl, ho, h14, hregs, hlo, hmo⟩
  simp only [RExpr.steps]
  have hmul : G.terms.length * (40 * logRad + 3350 + 8) ≤ G.terms.length * (40 * logRad + 3400) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

set_option maxHeartbeats 1200000 in
/-- **TM2 Polynomial-Time Computability of Stages 2–4 (`splitPauliRoundFlat`)**! -/
theorem splitPauliRoundFlat_polyTimeComputable (thresh D : ℕ) (split3to2 : Bool)
    (hth : if split3to2 then True else 2 ≤ thresh ∧ thresh ≤ 5) :
    PolyTimeComputable (liftNatListFn (splitPauliRoundFlat thresh D split3to2)) := by
  let threshEff := if split3to2 then 2 else thresh
  have hth_ge1 : 1 ≤ threshEff := by dsimp only [threshEff]; cases split3to2 <;> simp_all <;> omega
  let pSteps : Polynomial ℕ :=
    Polynomial.C 4000 * Polynomial.X ^ 2 + Polynomial.C 12000 * Polynomial.X + Polynomial.C 4000
  let pBits : Polynomial ℕ :=
    Polynomial.C 81 * Polynomial.X + Polynomial.C (D + 250)
  let pMem : Polynomial ℕ :=
    Polynomial.C 150 * Polynomial.X + Polynomial.C 20
  let valBound : ℕ → ℕ := fun L => (D + 10) * 2 ^ (80 * (L + 1)) * (L + 1) ^ 0 + 100
  refine bimpNatListStage_run_polyTimeComputable (splitPauliRoundFlat thresh D split3to2)
    (splitPauliRoundBImp thresh D split3to2) (splitPauliRoundBImp_ok thresh D split3to2)
    pSteps pBits pMem valBound
    (fun L => by
      dsimp only [valBound]; rw [Nat.pow_zero, mul_one]
      have h1 : 2 ^ (L + 1) ≤ 2 ^ (80 * (L + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 1 * 2 ^ (80 * (L + 1)) ≤ (D + 10) * 2 ^ (80 * (L + 1)) := Nat.mul_le_mul_right _ (by omega)
      omega)
    (fun L => by simp only [pMem, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega)
    (fun L v hv => by
      have h := bitsOfNat_length_le_exp_poly hv
      simp only [pBits, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
    (fun L xs st hlen hlt hr0 hr1 hout hmem _ => ?_)
  have h2pow_mono : ∀ a b, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b h => Nat.pow_le_pow_right (by decide) h
  set V := valBound L
  set M := pMem.eval L
  set W := 2 ^ (80 * (L + 1))
  have hM_eq : M = 150 * L + 20 := by simp [M, pMem]
  have hV_eq : V = (D + 10) * W + 100 := by simp [V, valBound, W]
  have hW_ge1 : 1 ≤ W := Nat.one_le_two_pow
  have h2pow_W : ∀ k, k ≤ 80 * (L + 1) → 2 ^ k ≤ W := fun k hk => h2pow_mono k (80 * (L + 1)) hk
  have hW_le_DW : W ≤ (D + 10) * W := by simpa using Nat.mul_le_mul_right W (show 1 ≤ D + 10 by omega)
  have hW_le_V : W + 100 ≤ V := by omega
  have hD_le_V : D + 2 ≤ V := by
    have : (D + 10) * 1 ≤ (D + 10) * W := Nat.mul_le_mul_left (D + 10) hW_ge1
    omega
  clear_value V W M
  have hL_le_2L : L ≤ 2 ^ L := le_of_lt Nat.lt_two_pow_self
  have hL1_le : L + 1 ≤ 2 ^ (L + 1) := le_of_lt Nat.lt_two_pow_self
  have h2L_le_2L1 : 2 ^ L ≤ 2 ^ (L + 1) := h2pow_mono _ _ (by omega)
  have h2L_le_W : 2 ^ L ≤ W := h2pow_W L (by omega)
  have h1000L_le_W : 1000 * L + 200 ≤ W := by
    have h1 : 1000 * L + 200 ≤ 2048 * 2 ^ L := by
      have := Nat.le_mul_of_pos_right 200 (Nat.one_le_two_pow (n := L))
      omega
    have h2 : 2048 * 2 ^ L = 2 ^ (L + 11) := by rw [Nat.pow_add, show 2 ^ 11 = 2048 by decide]; ring
    exact le_trans h1 (le_trans (le_of_eq h2) (h2pow_W _ (by omega)))
  have hV_val_bd : max (threshEff + 10) ((L + 20) * 2 ^ L + 100) ≤ V := by
    have hth6 : threshEff ≤ 6 := by dsimp only [threshEff]; cases split3to2 <;> simp_all <;> omega
    have h1 : (L + 20) * 2 ^ L ≤ 2 ^ (L + 5) * 2 ^ L := Nat.mul_le_mul_right _ (by
      have : L + 20 ≤ 2 ^ L + 20 := by omega
      have h32 : 20 ≤ 20 * 2 ^ L := Nat.le_mul_of_pos_right 20 Nat.one_le_two_pow
      have : L + 20 ≤ 32 * 2 ^ L := by omega
      rw [Nat.pow_add, show 2 ^ 5 = 32 by decide]; linarith only [this])
    have h2 : 2 ^ (L + 5) * 2 ^ L = 2 ^ (2 * L + 5) := by rw [← Nat.pow_add]; congr 1; omega
    have h3 : 2 ^ (2 * L + 5) ≤ W := h2pow_W _ (by omega)
    omega
  obtain ⟨s1, hs1_run, hs1_mem, hs1_out, hs1_r0, hmatch⟩ := pauliValidateBImp_run threshEff (V := V) (M := M) hlen hlt hr0 hr1 hout hmem hV_val_bd
  have hs1_in : ∀ idx (hidx : idx < xs.length), memRead s1.mem idx = xs[idx] := by rw [hs1_mem]; exact hmem
  cases hG : natListToGridPauliInt? xs with
  | none =>
    rw [hG] at hmatch
    let s2 := s1.setReg 13 0
    let s3 := s2.setReg 14 0
    have hs2 := BImp.Run.assign (dst := 13) (e := .const 0) (s := s1) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
    have hs3 := BImp.Run.assign (dst := 14) (e := .const 0) (s := s2) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
    have hs3_r1 : s3.regs 1 = 0 := by simp [s3, s2, ImpState.setReg, hmatch]
    have hif := BImp.Run.ifNz_false (c := .reg 1)
      (t := bSeq [
        .assign 13 (.add (.reg 0) (.reg 2)),
        .assign 6 (.reg 5),
        .assign 7 (.add (.reg 4) (.add (.reg 3) (.const 1))),
        .assign 4 (.mul (.const 4) (.reg 7)),
        .assign 5 (.mul (.const 2000000) (.mul (.reg 7) (.mul (.reg 7) (.reg 7)))),
        .assign 1 (if split3to2 then .mul (.const 6) (.mul (.reg 4) (.reg 4)) else .mul (.reg 4) (.reg 4)),
        .assign 9 (.load (.const 2)),
        encZScaleBImp 1 9 9,
        .assign 10 (.mul (.const 2) (.reg 1)),
        encZAddBImp 9 10 9,
        .assign 11 (.load (.const 3)),
        encZScaleBImp 1 11 11,
        encZNegBImp 10 10,
        encZAddBImp 11 10 11,
        pushOutList [
          .add (.reg 2) (.reg 6),
          .add (.sub (.reg 3) (.reg 6)) (.mul (.const (if split3to2 then 9 else 5)) (.reg 6)),
          .reg 9,
          .reg 11
        ],
        pauliOrigSitesPassBImp D true,
        pauliMedSitesPassBImp threshEff D,
        splitKeepTermsPassBImp threshEff,
        splitTermsPassBImp thresh split3to2])
      (by simp [RExpr.eval, hs3_r1]) (by simp [RExpr.maxVal, hs3_r1]) (BImp.Run.skip s3 V M)
    have hfnil : splitPauliRoundFlat thresh D split3to2 xs = [] := by
      unfold splitPauliRoundFlat; rw [hG]
    refine ⟨s3, (hs1_run.seq (hs2.seq (hs3.seq (hif.seq (BImp.Run.skip s3 V M))))).mono ?_ le_rfl le_rfl,
      hs1_out, by simp [s3, ImpState.setReg, hfnil],
      by simp [s3, s2, ImpState.setReg, hfnil], by simp [s3, s2, ImpState.setReg, hfnil],
      by simp [hfnil], fun _ h => by simp [hfnil] at h⟩
    simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, RExpr.steps]
    omega
  | some G =>
    rw [hG] at hmatch
    rcases hmatch with ⟨hs1_r1, hs1_r2, hs1_r3, hs1_r4, hs1_r5⟩
    obtain ⟨hlen_xs, hsites_len, halpha_eq, hbeta_eq, _, _⟩ := natListToGridPauliInt?_some_props hG
    set N := G.N
    set T := G.terms.length
    set sumAbs := (G.terms.map fun t => t.coeff.natAbs).sum
    set M_sp := (G.terms.filter fun t => decide (threshEff < t.ops.length)).length
    set B := sumAbs + T + 1
    set P := 4 * B
    set s := 2000000 * B ^ 3
    set K_sc := if split3to2 then 6 * P * P else P * P
    set outBase := xs.length + N
    have hNL : N ≤ L := by omega
    have hTL : T ≤ L := by omega
    have hM_le_T : M_sp ≤ T := List.length_filter_le (l := G.terms) (p := fun t => decide (threshEff < t.ops.length))
    have hsumAbs_le : sumAbs ≤ T * 2 ^ L := by
      have hgen : ∀ l : List PauliXZTermInt, (∀ t ∈ l, t.coeff.natAbs < 2 ^ L) → (l.map fun t => t.coeff.natAbs).sum ≤ l.length * 2 ^ L := by
        intro l; induction l with
        | nil => intro _; simp
        | cons hd tl ih =>
          intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          have h1 := h hd (List.mem_cons_self ..)
          have h2 := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
          omega
      refine hgen G.terms fun t ht => ?_
      rcases List.mem_iff_getElem.mp ht with ⟨idx, hidx, rfl⟩
      have hterm := (natListToGridPauliInt?_some_props hG).2.2.2.2.2 idx hidx
      rw [hterm.1]; dsimp only; rw [decZ_natAbs]
      have hb_lt : 4 + 2 * N + 14 * idx < xs.length := by omega
      rw [List.getElem?_eq_getElem hb_lt]; dsimp only [Option.getD_some]
      have := hlt _ (List.getElem_mem hb_lt); omega
    have hB_le : B ≤ 2 ^ (2 * (L + 1)) := by
      have h1 : T * 2 ^ L ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ (le_trans hTL hL_le_2L)
      have h2 : 2 ^ L * 2 ^ L = 2 ^ (2 * L) := by rw [← Nat.pow_add]; congr 1; omega
      have h4 : 2 ^ (2 * L) + 2 ^ (2 * L) + 2 ^ (2 * L) ≤ 4 * 2 ^ (2 * L) := by omega
      have h5 : 4 * 2 ^ (2 * L) = 2 ^ (2 * (L + 1)) := by
        rw [show 2 * (L + 1) = 2 * L + 2 by omega, Nat.pow_add, show 2 ^ 2 = 4 by decide]; ring
      have hT1 : T + 1 ≤ 2 ^ (2 * L) + 2 ^ (2 * L) := by
        have h2ge1 : 1 ≤ 2 ^ (2 * L) := Nat.one_le_two_pow
        have hT2 : T ≤ 2 ^ (2 * L) := le_trans hTL (le_trans hL_le_2L (h2pow_mono L (2 * L) (by omega)))
        omega
      omega
    have hB_ge1 : 1 ≤ B := by dsimp only [B]; omega
    have hP_ge4 : 4 ≤ P := by dsimp only [P]; omega
    have hs_ge1 : 1 ≤ s := Nat.mul_pos (by decide) (Nat.pow_pos hB_ge1)
    have hP_le : P ≤ 2 ^ (2 * (L + 1) + 2) := by
      dsimp only [P]; rw [Nat.pow_add, show 2 ^ 2 = 4 by decide]; omega
    have hB3_le : B ^ 3 ≤ 2 ^ (6 * (L + 1)) := by
      calc B ^ 3 ≤ (2 ^ (2 * (L + 1))) ^ 3 := Nat.pow_le_pow_left hB_le 3
        _ = 2 ^ (6 * (L + 1)) := by rw [← Nat.pow_mul]; congr 1; ring
    have hs_le : s ≤ 2 ^ (6 * (L + 1) + 21) := by
      have h2m : 2000000 ≤ 2 ^ 21 := by decide
      calc s = 2000000 * B ^ 3 := rfl
        _ ≤ 2 ^ 21 * 2 ^ (6 * (L + 1)) := Nat.mul_le_mul h2m hB3_le
        _ = 2 ^ (6 * (L + 1) + 21) := by rw [← Nat.pow_add]; congr 1; omega
    have hP2_le : P * P ≤ 2 ^ (4 * (L + 1) + 4) := by
      calc P * P ≤ 2 ^ (2 * (L + 1) + 2) * 2 ^ (2 * (L + 1) + 2) := Nat.mul_le_mul hP_le hP_le
        _ = 2 ^ (4 * (L + 1) + 4) := by rw [← Nat.pow_add]; congr 1; omega
    have hs2_le : s * s ≤ 2 ^ (12 * (L + 1) + 42) := by
      calc s * s ≤ 2 ^ (6 * (L + 1) + 21) * 2 ^ (6 * (L + 1) + 21) := Nat.mul_le_mul hs_le hs_le
        _ = 2 ^ (12 * (L + 1) + 42) := by rw [← Nat.pow_add]; congr 1; omega
    have hKsc_le : K_sc ≤ 2 ^ (4 * (L + 1) + 7) := by
      dsimp only [K_sc]; cases split3to2
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_trans hP2_le (h2pow_mono _ _ (by omega))
      · simp only [↓reduceIte]
        have h6 : 6 * P * P = 6 * (P * P) := by ring
        rw [show 4 * (L + 1) + 7 = (4 * (L + 1) + 4) + 3 by omega, Nat.pow_add, show 2 ^ 3 = 8 by decide]; omega
    have h1_le_V : W ≤ V := by omega
    have h48_le : 48 * P * P * s * s + 4 ≤ V := by
      have h1 : 48 * P * P * s * s = 48 * (P * P) * (s * s) := by ring
      have h2 : 48 * (P * P) * (s * s) ≤ 2 ^ 6 * 2 ^ (4 * (L + 1) + 4) * 2 ^ (12 * (L + 1) + 42) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by decide) hP2_le) hs2_le
      have h3 : 2 ^ 6 * 2 ^ (4 * (L + 1) + 4) * 2 ^ (12 * (L + 1) + 42) = 2 ^ (16 * (L + 1) + 52) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have h4 : 2 ^ (16 * (L + 1) + 52) ≤ W := h2pow_W _ (by omega)
      omega
    have hrad_le_all : ∀ x ∈ xs, 6 * (x / 2) * P * P + 1 ≤ 2 ^ (5 * (L + 1) + 8) := fun x hx => by
      have hxlt := hlt x hx
      have h1 : 6 * (x / 2) * P * P = 6 * (x / 2) * (P * P) := by ring
      have h2 : 6 * (x / 2) * (P * P) ≤ 2 ^ 3 * 2 ^ (L + 1) * 2 ^ (4 * (L + 1) + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by decide) (by omega)) hP2_le
      have h3 : 2 ^ 3 * 2 ^ (L + 1) * 2 ^ (4 * (L + 1) + 4) = 2 ^ (5 * (L + 1) + 7) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have h4 : 2 ^ (5 * (L + 1) + 7) + 1 ≤ 2 ^ (5 * (L + 1) + 8) := by
        have heq : 2 ^ (5 * (L + 1) + 8) = 2 ^ (5 * (L + 1) + 7) * 2 := by
          rw [show 5 * (L + 1) + 8 = (5 * (L + 1) + 7) + 1 by omega, Nat.pow_succ]
        have : 1 ≤ 2 ^ (5 * (L + 1) + 7) := Nat.one_le_two_pow; omega
      omega
    have hV_rad_all : ∀ x ∈ xs, (6 * (x / 2) * P * P + 1) ^ 2 + 2 ≤ V := fun x hx => by
      have h1 := Nat.pow_le_pow_left (hrad_le_all x hx) 2
      have h2 : (2 ^ (5 * (L + 1) + 8)) ^ 2 = 2 ^ (10 * (L + 1) + 16) := by rw [← Nat.pow_mul]; congr 1; ring
      have h3 : 2 ^ (10 * (L + 1) + 16) ≤ W := h2pow_W _ (by omega)
      omega
    have hlog_all : ∀ x ∈ xs, Nat.log 2 (6 * (x / 2) * P * P + 1) ≤ 5 * L + 14 := fun x hx => by
      have h1 := Nat.log_mono_right (b := 2) (hrad_le_all x hx)
      rw [Nat.log_pow (by decide : 1 < 2)] at h1; omega
    have hV_vm_all : ∀ x ∈ xs, 12 * s * P * Nat.sqrt (6 * (x / 2) * P * P) + 4 ≤ V := fun x hx => by
      have hsq : Nat.sqrt (6 * (x / 2) * P * P) ≤ 2 ^ (5 * (L + 1) + 8) :=
        le_trans (Nat.sqrt_le_self _) (le_trans (Nat.le_succ _) (hrad_le_all x hx))
      have h1 : 12 * s * P * Nat.sqrt (6 * (x / 2) * P * P) ≤
          2 ^ 4 * 2 ^ (6 * (L + 1) + 21) * 2 ^ (2 * (L + 1) + 2) * 2 ^ (5 * (L + 1) + 8) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide) hs_le) hP_le) hsq
      have h2 : 2 ^ 4 * 2 ^ (6 * (L + 1) + 21) * 2 ^ (2 * (L + 1) + 2) * 2 ^ (5 * (L + 1) + 8) =
          2 ^ (13 * (L + 1) + 35) := by rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have h3 : 2 ^ (13 * (L + 1) + 35) ≤ W := h2pow_W _ (by omega)
      omega
    have hV_a2_all : ∀ x ∈ xs, 4 * Nat.sqrt (6 * (x / 2) * P * P) * Nat.sqrt (6 * (x / 2) * P * P) + 4 ≤ V := fun x hx => by
      have hsq : Nat.sqrt (6 * (x / 2) * P * P) * Nat.sqrt (6 * (x / 2) * P * P) ≤ 6 * (x / 2) * P * P := Nat.sqrt_le _
      have h1 := hrad_le_all x hx
      have h2 : 4 * (6 * (x / 2) * P * P) ≤ 2 ^ 2 * 2 ^ (5 * (L + 1) + 8) := Nat.mul_le_mul (by decide) (by omega)
      have h3 : 2 ^ 2 * 2 ^ (5 * (L + 1) + 8) = 2 ^ (5 * (L + 1) + 10) := by rw [← Nat.pow_add]; congr 1; omega
      have h4 : 2 ^ (5 * (L + 1) + 10) ≤ W := h2pow_W _ (by omega)
      nlinarith only [hsq, h2, h3, h4, h1_le_V, hV_eq]
    have hV_scD : ∀ x ∈ xs, 2 * ((D + 1) * (x / 2)) + 2 * T + 10 ≤ V ∧ x + 2 ≤ V := fun x hx => by
      have hxlt := hlt x hx
      have h1 : 2 * ((D + 1) * (x / 2)) ≤ (D + 1) * 2 ^ (L + 1) := by
        have h2 : 2 * (x / 2) ≤ 2 ^ (L + 1) := by omega
        calc 2 * ((D + 1) * (x / 2)) = (D + 1) * (2 * (x / 2)) := by ring
          _ ≤ (D + 1) * 2 ^ (L + 1) := Nat.mul_le_mul_left _ h2
      have h2 : (D + 1) * 2 ^ (L + 1) ≤ (D + 1) * W := Nat.mul_le_mul_left _ (h2pow_W _ (by omega))
      have h3 : 2 * T + 10 ≤ W := by
        have : 2 * T + 10 ≤ 2 ^ (L + 5) := by
          have : T ≤ 2 ^ L := le_trans hTL hL_le_2L
          have h10 : 10 ≤ 10 * 2 ^ L := Nat.le_mul_of_pos_right 10 Nat.one_le_two_pow
          rw [Nat.pow_add, show 2 ^ 5 = 32 by decide]; omega
        exact le_trans this (h2pow_W _ (by omega))
      have h4 : (D + 1) * W + W ≤ (D + 10) * W := by
        have : (D + 2) * W ≤ (D + 10) * W := Nat.mul_le_mul_right _ (by omega)
        linarith only [this]
      have h5 : 2 ^ L ≤ W := h2pow_W _ (by omega)
      omega
    have hV_scK : ∀ x ∈ xs, 2 * (K_sc * (x / 2)) + 2 ≤ V ∧ x + 2 ≤ V := fun x hx => by
      have hxlt := hlt x hx
      have h1 : 2 * (K_sc * (x / 2)) ≤ 2 ^ 1 * 2 ^ (4 * (L + 1) + 7) * 2 ^ (L + 1) := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) hKsc_le) (by omega : x / 2 ≤ 2 ^ (L + 1))
        simpa [mul_assoc] using this
      have h2 : 2 ^ 1 * 2 ^ (4 * (L + 1) + 7) * 2 ^ (L + 1) = 2 ^ (5 * (L + 1) + 8) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have h3 : 2 ^ (5 * (L + 1) + 8) ≤ W := h2pow_W _ (by omega)
      have h4 : 2 ^ L ≤ W := h2pow_W _ (by omega)
      omega
    -- Step-by-step execution of `splitPauliRoundBImp`
    let s2 := s1.setReg 13 0
    let s3 := s2.setReg 14 0
    have hs2 := BImp.Run.assign (dst := 13) (e := .const 0) (s := s1) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
    have hs3 := BImp.Run.assign (dst := 14) (e := .const 0) (s := s2) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
    -- Inside `.ifNz (.reg 1)`:
    let t0 := s3.setReg 13 outBase
    let t1 := t0.setReg 6 M_sp
    let t2 := t1.setReg 7 B
    let t3 := t2.setReg 4 P
    let t4 := t3.setReg 5 s
    let t5 := t4.setReg 1 K_sc
    have ht0 := BImp.Run.assign (dst := 13) (e := .add (.reg 0) (.reg 2)) (s := s3) (v := outBase) (V := V) (M := M)
      (by simp [RExpr.eval, s3, s2, ImpState.setReg, hs1_r0, hs1_r2, outBase])
      (by simp only [RExpr.maxVal, RExpr.eval, s3, s2, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hs1_r0, hs1_r2, max_le_iff]; omega)
    have ht1 := BImp.Run.assign (dst := 6) (e := .reg 5) (s := t0) (v := M_sp) (V := V) (M := M)
      (by simp [RExpr.eval, t0, s3, s2, ImpState.setReg, hs1_r5])
      (by simp only [RExpr.maxVal, t0, s3, s2, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hs1_r5]; omega)
    have ht1_r3 : t1.regs 3 = T := by simp [t1, t0, s3, s2, ImpState.setReg, hs1_r3]
    have ht1_r4 : t1.regs 4 = sumAbs := by simp [t1, t0, s3, s2, ImpState.setReg, hs1_r4]
    have ht2 := BImp.Run.assign (dst := 7) (e := .add (.reg 4) (.add (.reg 3) (.const 1))) (s := t1) (v := B) (V := V) (M := M)
      (by simp [RExpr.eval, ht1_r3, ht1_r4, B]; omega)
      (by simp only [RExpr.maxVal, RExpr.eval, ht1_r3, ht1_r4, max_le_iff]
          have hB_V : B ≤ V := le_trans hB_le (le_trans (h2pow_W _ (by omega)) h1_le_V); omega)
    have ht2_r7 : t2.regs 7 = B := by simp [t2, ImpState.setReg]
    have ht3 := BImp.Run.assign (dst := 4) (e := .mul (.const 4) (.reg 7)) (s := t2) (v := P) (V := V) (M := M)
      (by simp [RExpr.eval, ht2_r7, P])
      (by simp only [RExpr.maxVal, RExpr.eval, ht2_r7, max_le_iff]
          have hP_V : P ≤ V := le_trans hP_le (le_trans (h2pow_W _ (by omega)) h1_le_V); omega)
    have ht3_r7 : t3.regs 7 = B := by simp [t3, ImpState.setReg, ht2_r7]
    have ht4 := BImp.Run.assign (dst := 5) (e := .mul (.const 2000000) (.mul (.reg 7) (.mul (.reg 7) (.reg 7))))
      (s := t3) (v := s) (V := V) (M := M)
      (by simp only [RExpr.eval, ht3_r7, s]; ring)
      (by simp only [RExpr.maxVal, RExpr.eval, ht3_r7, max_le_iff]
          have hB_V : B ≤ V := le_trans hB_le (le_trans (h2pow_W _ (by omega)) h1_le_V)
          have hB2_V : B * B ≤ V := le_trans (by have := Nat.mul_le_mul hB_le hB_le; rw [← Nat.pow_add] at this; exact this) (le_trans (h2pow_W _ (by omega)) h1_le_V)
          have hB3_V : B * (B * B) ≤ V := le_trans (by rw [show B * (B * B) = B ^ 3 by ring]; exact hB3_le) (le_trans (h2pow_W _ (by omega)) h1_le_V)
          have hs_V : 2000000 * (B * (B * B)) ≤ V := le_trans (by rw [show 2000000 * (B * (B * B)) = s by dsimp only [s]; ring]; exact hs_le) (le_trans (h2pow_W _ (by omega)) h1_le_V)
          have h2m_V : 2000000 ≤ V := le_trans (by decide : 2000000 ≤ 2 ^ 21) (le_trans (h2pow_W _ (by omega)) h1_le_V)
          omega)
    have ht4_r4 : t4.regs 4 = P := by simp [t4, t3, ImpState.setReg]
    have ht5 : (BImp.assign 1 (if split3to2 then .mul (.const 6) (.mul (.reg 4) (.reg 4)) else .mul (.reg 4) (.reg 4))).Run t4 t5 10 V M := by
      have hP2_V : P * P ≤ V := le_trans hP2_le (le_trans (h2pow_W _ (by omega)) h1_le_V)
      have hK_V : K_sc ≤ V := le_trans hKsc_le (le_trans (h2pow_W _ (by omega)) h1_le_V)
      have hP_V : P ≤ V := le_trans (Nat.le_mul_self P) hP2_V
      cases split3to2
      · exact (BImp.Run.assign (dst := 1) (e := .mul (.reg 4) (.reg 4)) (s := t4) (v := K_sc) (V := V) (M := M)
          (by simp [RExpr.eval, ht4_r4, K_sc]) (by simp only [RExpr.maxVal, RExpr.eval, ht4_r4, max_le_iff]; omega)).mono (by simp [RExpr.steps]) le_rfl le_rfl
      · exact (BImp.Run.assign (dst := 1) (e := .mul (.const 6) (.mul (.reg 4) (.reg 4))) (s := t4) (v := K_sc) (V := V) (M := M)
          (by simp [RExpr.eval, ht4_r4, K_sc]; ring)
          (by simp only [RExpr.maxVal, RExpr.eval, ht4_r4, max_le_iff]; dsimp only [K_sc] at hK_V; simp only [↓reduceIte] at hK_V; have h6p : 6 * (P * P) = 6 * P * P := (by ring); omega)).mono (by simp [RExpr.steps]) le_rfl le_rfl
    -- Header: compute `alpha'`, `beta'` and push 4 header words
    have hidx2 : 2 < xs.length := by omega
    have hidx3 : 3 < xs.length := by omega
    set aE := xs[2]'hidx2
    set bE := xs[3]'hidx3
    have haE_get : xs[2]?.getD 0 = aE := by rw [List.getElem?_eq_getElem hidx2]; rfl
    have hbE_get : xs[3]?.getD 0 = bE := by rw [List.getElem?_eq_getElem hidx3]; rfl
    have haE_V := hV_scK aE (List.getElem_mem hidx2)
    have hbE_V := hV_scK bE (List.getElem_mem hidx3)
    have hK_V : 2 * K_sc + 4 ≤ V := by
      have h1 : 2 * K_sc ≤ 2 ^ (4 * (L + 1) + 8) := by
        rw [show 4 * (L + 1) + 8 = (4 * (L + 1) + 7) + 1 by omega, Nat.pow_succ]; omega
      have h2 := h2pow_W (4 * (L + 1) + 8) (by omega)
      omega
    have hld2 : memRead t5.mem 2 = aE := hs1_in 2 hidx2
    have hld3 : memRead t5.mem 3 = bE := hs1_in 3 hidx3
    have ht5_r1 : t5.regs 1 = K_sc := by simp [t5, ImpState.setReg]
    let h1s := t5.setReg 9 aE
    let h2s := h1s.setReg 9 (encZScaleNat K_sc aE)
    let h3s := h2s.setReg 10 (2 * K_sc)
    let h4s := h3s.setReg 9 (encZAddNat (encZScaleNat K_sc aE) (2 * K_sc))
    let h5s := h4s.setReg 11 bE
    let h6s := h5s.setReg 11 (encZScaleNat K_sc bE)
    let h7s := h6s.setReg 10 (encZNegNat (2 * K_sc))
    let h8s := h7s.setReg 11 (encZAddNat (encZScaleNat K_sc bE) (encZNegNat (2 * K_sc)))
    have hh1 := BImp.Run.assign (dst := 9) (e := .load (.const 2)) (s := t5) (v := aE) (V := V) (M := M)
      (by simp [RExpr.eval, hld2]) (by simp [RExpr.maxVal, RExpr.eval, hld2]; omega)
    have hh2 := encZScaleBImp_run (kReg := 1) (src := 9) (dst := 9) (s := h1s) (k := K_sc) (e := aE) (V := V) (M := M)
      (by simp [h1s, ImpState.setReg, ht5_r1]) (by simp [h1s, ImpState.setReg]) (by omega)
    have hh3 := BImp.Run.assign (dst := 10) (e := .mul (.const 2) (.reg 1)) (s := h2s) (v := 2 * K_sc) (V := V) (M := M)
      (by simp [RExpr.eval, h2s, h1s, ImpState.setReg, ht5_r1])
      (by simp only [RExpr.maxVal, RExpr.eval, h2s, h1s, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, ht5_r1, max_le_iff]; omega)
    have hscA_le : encZScaleNat K_sc aE ≤ 2 * (K_sc * (aE / 2)) + 1 := by unfold encZScaleNat; split_ifs <;> omega
    have hscB_le : encZScaleNat K_sc bE ≤ 2 * (K_sc * (bE / 2)) + 1 := by unfold encZScaleNat; split_ifs <;> omega
    have hscK_sum : ∀ e ∈ xs, 2 * (K_sc * (e / 2)) + 2 * K_sc + 10 ≤ V := fun e he => by
      have h1 := (hV_scK e he).1
      have hlt_e := hlt e he
      have h2 : 2 * (K_sc * (e / 2)) ≤ 2 ^ (5 * (L + 1) + 8) := by
        have hm := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) hKsc_le) (by omega : e / 2 ≤ 2 ^ (L + 1))
        have hpow : 2 * 2 ^ (4 * (L + 1) + 7) * 2 ^ (L + 1) = 2 ^ (5 * (L + 1) + 8) := by
          rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
        have hassoc : 2 * (K_sc * (e / 2)) = 2 * K_sc * (e / 2) := by ring
        omega
      have h3 : 2 * K_sc ≤ 2 ^ (5 * (L + 1) + 8) := by
        have hm := Nat.mul_le_mul_left 2 hKsc_le
        have hpow : 2 * 2 ^ (4 * (L + 1) + 7) = 2 ^ (4 * (L + 1) + 8) := by rw [← Nat.pow_succ']
        exact le_trans hm (le_trans (le_of_eq hpow) (h2pow_mono _ _ (by omega)))
      have h4 : 2 ^ (5 * (L + 1) + 8) + 2 ^ (5 * (L + 1) + 8) + 10 ≤ W + 10 := by
        have : 2 ^ (5 * (L + 1) + 9) ≤ W := h2pow_W _ (by omega)
        rw [Nat.pow_succ] at this; omega
      omega
    have hh4 := encZAddBImp_run (aReg := 9) (bReg := 10) (dst := 9) (s := h3s)
      (a := encZScaleNat K_sc aE) (b := 2 * K_sc) (V := V) (M := M)
      (by simp [h3s, h2s, ImpState.setReg]) (by simp [h3s, ImpState.setReg])
      (by have := hscK_sum aE (List.getElem_mem hidx2); omega)
    have hh5 := BImp.Run.assign (dst := 11) (e := .load (.const 3)) (s := h4s) (v := bE) (V := V) (M := M)
      (by simp [RExpr.eval, h4s, h3s, h2s, h1s, ImpState.setReg, hld3])
      (by simp [RExpr.maxVal, RExpr.eval, h4s, h3s, h2s, h1s, ImpState.setReg, hld3]; omega)
    have hh6 := encZScaleBImp_run (kReg := 1) (src := 11) (dst := 11) (s := h5s) (k := K_sc) (e := bE) (V := V) (M := M)
      (by simp [h5s, h4s, h3s, h2s, h1s, ImpState.setReg, ht5_r1]) (by simp [h5s, ImpState.setReg]) (by omega)
    have hh7 := encZNegBImp_run (src := 10) (dst := 10) (s := h6s) (e := 2 * K_sc) (V := V) (M := M)
      (by simp [h6s, h5s, h4s, h3s, ImpState.setReg]) (by omega)
    have hnegK_le : encZNegNat (2 * K_sc) ≤ 2 * K_sc + 1 := by unfold encZNegNat; split_ifs <;> omega
    have hh8 := encZAddBImp_run (aReg := 11) (bReg := 10) (dst := 11) (s := h7s)
      (a := encZScaleNat K_sc bE) (b := encZNegNat (2 * K_sc)) (V := V) (M := M)
      (by simp [h7s, h6s, ImpState.setReg]) (by simp [h7s, ImpState.setReg])
      (by have := hscK_sum bE (List.getElem_mem hidx3); omega)
    -- Push 4-word header
    set G' := splitPauliRoundStruct thresh D split3to2 G
    have ha'_eq : encZAddNat (encZScaleNat K_sc aE) (2 * K_sc) = encZ G'.alpha := by
      rw [encZAddNat_eq_encZ, decZ_encZScaleNat, show 2 * K_sc = encZ (K_sc : ℤ) from (encZ_ofNat K_sc).symm, decZ_encZ]
      dsimp only [G', splitPauliRoundStruct]; rw [halpha_eq, haE_get]
    have hb'_eq : encZAddNat (encZScaleNat K_sc bE) (encZNegNat (2 * K_sc)) = encZ G'.beta := by
      rw [encZAddNat_eq_encZ, decZ_encZScaleNat, decZ_encZNegNat, show 2 * K_sc = encZ (K_sc : ℤ) from (encZ_ofNat K_sc).symm, decZ_encZ]
      dsimp only [G', splitPauliRoundStruct]; rw [hbeta_eq, hbE_get]; congr 1
    have hT'_eq : (T - M_sp) + (if split3to2 then 9 else 5) * M_sp = G'.terms.length := by
      dsimp only [G', splitPauliRoundStruct]; rw [List.length_append, List.length_map]
      have hkeep_len : (G.terms.filter fun t => decide (t.ops.length ≤ threshEff)).length = T - M_sp := by
        have hpart : ∀ l : List PauliXZTermInt,
            (l.filter fun t => decide (t.ops.length ≤ threshEff)).length +
            (l.filter fun t => decide (threshEff < t.ops.length)).length = l.length := fun l => by
          induction l with
          | nil => simp
          | cons hd tl ih =>
            by_cases hle : hd.ops.length ≤ threshEff
            · simp only [List.filter_cons, decide_eq_true hle, decide_eq_false (show ¬(threshEff < hd.ops.length) by omega),
                ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
            · simp only [List.filter_cons, decide_eq_false hle, decide_eq_true (show threshEff < hd.ops.length by omega),
                ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
        have := hpart G.terms; omega
      have hsplit_len : ((List.range M_sp).flatMap fun i =>
          let t := (G.terms.filter fun t => decide (threshEff < t.ops.length))[i]?.getD ⟨0, []⟩
          let cAbs := t.coeff.natAbs
          let sgn : ℤ := if 0 ≤ t.coeff then 1 else -1
          let qMed := N + i
          if split3to2 then
            let a := Nat.sqrt (6 * cAbs * P * P)
            let opA := t.ops.take 1; let opB := (t.ops.drop 1).take 1; let opC := t.ops.drop 2
            let h0C : ℤ := (24 * P * P * s * s : ℕ); let h0Ch : ℤ := (12 * P * P * s * s : ℕ)
            let vmC : ℤ := (6 * s * P * a : ℕ); let aSq : ℤ := (a * a : ℕ)
            ([⟨h0C, []⟩, ⟨-h0C, [(qMed, false)]⟩, ⟨h0Ch, opC⟩, ⟨-h0Ch, (qMed, false) :: opC⟩,
              ⟨vmC, (qMed, true) :: opA⟩, ⟨sgn * vmC, (qMed, true) :: opB⟩,
              ⟨2 * aSq, []⟩, ⟨-aSq, opC⟩, ⟨sgn * (2 * aSq), opA ++ opB⟩] : List PauliXZTermInt)
          else
            let a := Nat.sqrt (cAbs * P * P)
            let opA := t.ops.take (thresh - 1); let opB := t.ops.drop (thresh - 1)
            let h0C : ℤ := (P * P * s * s : ℕ); let vmC : ℤ := (s * P * a : ℕ); let aSq : ℤ := (a * a : ℕ)
            [⟨h0C, []⟩, ⟨-h0C, [(qMed, false)]⟩, ⟨vmC, (qMed, true) :: opA⟩, ⟨-(sgn * vmC), (qMed, true) :: opB⟩, ⟨aSq, []⟩]).length =
          (if split3to2 then 9 else 5) * M_sp := by
        have hgen : ∀ n (f : ℕ → List PauliXZTermInt) (c : ℕ), (∀ i, (f i).length = c) → ((List.range n).flatMap f).length = c * n := by
          intro n f c hf; induction n with | zero => simp | succ n ih => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih, hf n]; ring
        refine hgen M_sp _ (if split3to2 then 9 else 5) fun _ => by cases split3to2 <;> simp
      rw [hkeep_len, hsplit_len]
    let hdr : List ℕ := [G'.N, G'.terms.length, encZ G'.alpha, encZ G'.beta]
    have hh8_r2 : h8s.regs 2 = N := by simp [h8s, h7s, h6s, h5s, h4s, h3s, h2s, h1s, t5, t4, t3, t2, t1, t0, s3, s2, ImpState.setReg, hs1_r2]
    have hh8_r3 : h8s.regs 3 = T := by simp [h8s, h7s, h6s, h5s, h4s, h3s, h2s, h1s, t5, t4, t3, t2, t1, t0, s3, s2, ImpState.setReg, hs1_r3]
    have hh8_r6 : h8s.regs 6 = M_sp := by simp [h8s, h7s, h6s, h5s, h4s, h3s, h2s, h1s, t5, t4, t3, t2, t1, ImpState.setReg]
    have hh8_r9 : h8s.regs 9 = encZ G'.alpha := by simp [h8s, h7s, h6s, h5s, h4s, ImpState.setReg, ha'_eq]
    have hh8_r11 : h8s.regs 11 = encZ G'.beta := by simp [h8s, ImpState.setReg, hb'_eq]
    have hh8_r13 : h8s.regs 13 = outBase := by simp [h8s, h7s, h6s, h5s, h4s, h3s, h2s, h1s, t5, t4, t3, t2, t1, t0, ImpState.setReg]
    have hh8_r14 : h8s.regs 14 = 0 := by simp [h8s, h7s, h6s, h5s, h4s, h3s, h2s, h1s, t5, t4, t3, t2, t1, t0, s3, ImpState.setReg]
    have hV_a' : encZ G'.alpha ≤ V := by
      rw [← ha'_eq]; have := hscK_sum aE (List.getElem_mem hidx2); unfold encZAddNat; dsimp only; split_ifs <;> omega
    have hV_b' : encZ G'.beta ≤ V := by
      rw [← hb'_eq]; have := hscK_sum bE (List.getElem_mem hidx3); unfold encZAddNat; dsimp only; split_ifs <;> omega
    obtain ⟨p0, hp0, ho0, h14_0, hrg0, hlo0, hmo0⟩ := pushOutList_run_append
      [.add (.reg 2) (.reg 6), .add (.sub (.reg 3) (.reg 6)) (.mul (.const (if split3to2 then 9 else 5)) (.reg 6)), .reg 9, .reg 11]
      h8s outBase [] hdr V M hh8_r13 hh8_r14
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> rfl)
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> rfl)
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl
          · simp only [RExpr.maxVal, RExpr.eval, hh8_r2, hh8_r6, max_le_iff]; omega
          · simp only [RExpr.maxVal, RExpr.eval, hh8_r3, hh8_r6, max_le_iff]; cases split3to2 <;> simp <;> omega
          · simp only [RExpr.maxVal, hh8_r9]; exact hV_a'
          · simp only [RExpr.maxVal, hh8_r11]; exact hV_b')
      (by simp only [List.map_cons, List.map_nil, RExpr.eval, hh8_r2, hh8_r3, hh8_r6, hh8_r9, hh8_r11, hT'_eq]; rfl)
      (by simp; omega) (by simp; omega) (fun _ h => nomatch h)
    simp only [List.nil_append] at h14_0 hmo0
    -- Pass 1: origSites + zero cnt
    have hp0_in : ∀ idx (hidx : idx < xs.length), memRead p0.mem idx = xs[idx] := fun idx hidx => by
      rw [hlo0 idx (by omega)]; exact hs1_in idx hidx
    obtain ⟨p1, hp1, ho1, h14_1, hrg1, hin1, hcnt1, _, hmo1⟩ := pauliOrigSitesPassBImp_run D true (V := V) (M := M) hG
      (by rw [hrg0 0 (by decide)]; simp [h8s, h7s, h6s, h5s, h4s, h3s, h2s, h1s, t5, t4, t3, t2, t1, t0, s3, s2, ImpState.setReg, hs1_r0])
      (by rw [hrg0 2 (by decide), hh8_r2]) (by rw [hrg0 13 (by decide), hh8_r13]) h14_0 le_rfl hp0_in hmo0
      (fun x hx => ⟨by have := (hV_scD x hx).1; omega, (hV_scD x hx).2⟩)
      (by simp only [hdr, List.length_cons, List.length_nil]; omega)
      (by simp only [hdr, List.length_cons, List.length_nil]; omega)
    -- Pass 2: medSites
    set origFlat := (G.sites.map fun p => (((D : ℤ) + 1) * p.1, ((D : ℤ) + 1) * p.2)).flatMap fun p => [encZ p.1, encZ p.2]
    have horig_len : origFlat.length = 2 * N := by
      have hgen : ∀ l : List Point, (l.flatMap fun p => [encZ p.1, encZ p.2]).length = 2 * l.length := fun l => by
        induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
      dsimp only [origFlat]; rw [hgen, List.length_map, hsites_len]
    obtain ⟨p2, hp2, ho2, h14_2, hrg2, hin2, _, hmo2⟩ := pauliMedSitesPassBImp_run threshEff D hth_ge1 (V := V) (M := M) hG
      (by rw [hrg1 0 (by decide) (by decide) (by decide) (by decide) (by decide), hrg0 0 (by decide)]; simp [h8s, h7s, h6s, h5s, h4s, h3s, h2s, h1s, t5, t4, t3, t2, t1, t0, s3, s2, ImpState.setReg, hs1_r0])
      (by rw [hrg1 2 (by decide) (by decide) (by decide) (by decide) (by decide), hrg0 2 (by decide), hh8_r2])
      (by rw [hrg1 3 (by decide) (by decide) (by decide) (by decide) (by decide), hrg0 3 (by decide), hh8_r3])
      (by rw [hrg1 13 (by decide) (by decide) (by decide) (by decide) (by decide), hrg0 13 (by decide), hh8_r13])
      h14_1 le_rfl hin1 (hcnt1 rfl) hmo1 hV_scD
      (by simp only [List.length_append, hdr, List.length_cons, List.length_nil, horig_len]; omega)
      (by simp only [List.length_append, hdr, List.length_cons, List.length_nil, horig_len]; omega)
    -- Pass 3: keepTerms
    set medFlat := medSitesFlatOf D G.sites (G.terms.filter fun t => decide (threshEff < t.ops.length))
    have hmed_len : medFlat.length = 2 * M_sp := by
      have hgen : ∀ l : List Point, (l.flatMap fun p => [encZ p.1, encZ p.2]).length = 2 * l.length := fun l => by
        induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
      dsimp only [medFlat, medSitesFlatOf]; rw [hgen, List.length_map, List.length_range]
    obtain ⟨p3, hp3, ho3, h14_3, hrg3, hin3, hmo3⟩ := splitKeepTermsPassBImp_run threshEff (V := V) (M := M) hG
      (by rw [hrg2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hrg1 1 (by decide) (by decide) (by decide) (by decide) (by decide), hrg0 1 (by decide)]
          simp [h8s, h7s, h6s, h5s, h4s, h3s, h2s, h1s, ImpState.setReg, ht5_r1])
      (by rw [hrg2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hrg1 2 (by decide) (by decide) (by decide) (by decide) (by decide), hrg0 2 (by decide), hh8_r2])
      (by rw [hrg2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hrg1 3 (by decide) (by decide) (by decide) (by decide) (by decide), hrg0 3 (by decide), hh8_r3])
      (by rw [hrg2 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hrg1 13 (by decide) (by decide) (by decide) (by decide) (by decide), hrg0 13 (by decide), hh8_r13])
      h14_2 (by omega) hin2 hmo2 hV_scK
      (by simp only [List.length_append, hdr, List.length_cons, List.length_nil, horig_len, hmed_len]; omega)
      (by simp only [List.length_append, hdr, List.length_cons, List.length_nil, horig_len, hmed_len]; omega)
    -- Pass 4: splitTerms
    set keepFlat := ((G.terms.filter fun t => decide (t.ops.length ≤ threshEff)).map fun t =>
      (⟨(K_sc : ℤ) * t.coeff, t.ops⟩ : PauliXZTermInt)).flatMap pauliTermIntToNats
    have hkeep_flat_len : keepFlat.length ≤ 14 * T := by
      have hgen : ∀ l : List PauliXZTermInt, (l.flatMap pauliTermIntToNats).length = 14 * l.length := fun l => by
        induction l with | nil => simp | cons _ tl ih => rw [List.flatMap_cons, List.length_append, ih]; simp [pauliTermIntToNats]; omega
      dsimp only [keepFlat]; rw [hgen, List.length_map]
      have := List.length_filter_le (l := G.terms) (p := fun t => decide (t.ops.length ≤ threshEff)); omega
    obtain ⟨p4, hp4, ho4, h14_4, hrg4, _, hmo4⟩ := splitTermsPassBImp_run thresh split3to2 hth (V := V) (M := M) hG
      (by rw [hrg3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hrg2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hrg1 2 (by decide) (by decide) (by decide) (by decide) (by decide), hrg0 2 (by decide), hh8_r2])
      (by rw [hrg3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hrg2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hrg1 3 (by decide) (by decide) (by decide) (by decide) (by decide), hrg0 3 (by decide), hh8_r3])
      (by rw [hrg3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hrg2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hrg1 4 (by decide) (by decide) (by decide) (by decide) (by decide), hrg0 4 (by decide)]
          simp [h8s, h7s, h6s, h5s, h4s, h3s, h2s, h1s, t5, ImpState.setReg, ht4_r4])
      (by rw [hrg3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hrg2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hrg1 5 (by decide) (by decide) (by decide) (by decide) (by decide), hrg0 5 (by decide)]
          simp [h8s, h7s, h6s, h5s, h4s, h3s, h2s, h1s, t5, t4, ImpState.setReg])
      (by rw [hrg3 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hrg2 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hrg1 13 (by decide) (by decide) (by decide) (by decide) (by decide), hrg0 13 (by decide), hh8_r13])
      h14_3 (by omega) (by omega) hs_ge1 hin3 hmo3
      (fun x hx => le_trans (le_of_lt (hlt x hx)) (le_trans (h2pow_W _ (by omega)) h1_le_V))
      hlog_all hV_rad_all h48_le hV_vm_all hV_a2_all
      (by simp only [List.length_append, hdr, List.length_cons, List.length_nil, horig_len, hmed_len]; omega)
      (fun x hx => by have := hlt x hx; have := h2pow_W L (by omega); omega)
      (by simp only [List.length_append, hdr, List.length_cons, List.length_nil, horig_len, hmed_len]; omega)
    -- Match final output to `splitPauliRoundFlat thresh D split3to2 xs`!
    set splitFlat := ((List.range M_sp).flatMap fun i =>
      splitOneTermList thresh split3to2 N P s i ((G.terms.filter fun t => decide (threshEff < t.ops.length))[i]?.getD ⟨0, []⟩)).flatMap pauliTermIntToNats
    have hsplit_len_le : splitFlat.length ≤ 126 * T := by
      have hgen : ∀ l : List PauliXZTermInt, (l.flatMap pauliTermIntToNats).length = 14 * l.length := fun l => by
        induction l with | nil => simp | cons _ tl ih => rw [List.flatMap_cons, List.length_append, ih]; simp [pauliTermIntToNats]; omega
      have h9 : ∀ n (f : ℕ → List PauliXZTermInt), (∀ i, (f i).length ≤ 9) → ((List.range n).flatMap f).length ≤ 9 * n := fun n f hf => by
        induction n with | zero => simp | succ n ih => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]; have := hf n; omega
      dsimp only [splitFlat]; rw [hgen]
      have := h9 M_sp (fun i => splitOneTermList thresh split3to2 N P s i ((G.terms.filter fun t => decide (threshEff < t.ops.length))[i]?.getD ⟨0, []⟩))
        (fun _ => by unfold splitOneTermList; cases split3to2 <;> simp)
      omega
    have hout_eq : hdr ++ origFlat ++ medFlat ++ keepFlat ++ splitFlat = splitPauliRoundFlat thresh D split3to2 xs := by
      unfold splitPauliRoundFlat; rw [hG]
      simp only [gridPauliIntToNatList, G', splitPauliRoundStruct, List.flatMap_append, List.append_assoc]
      rfl
    have hp4_r13 : p4.regs 13 = outBase := by
      rw [hrg4 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hrg3 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hrg2 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hrg1 13 (by decide) (by decide) (by decide) (by decide) (by decide), hrg0 13 (by decide), hh8_r13]
    have hbody := ht0.seq (ht1.seq (ht2.seq (ht3.seq (ht4.seq (ht5.seq (hh1.seq (hh2.seq (hh3.seq (hh4.seq (hh5.seq (hh6.seq (hh7.seq (hh8.seq (hp0.seq (hp1.seq (hp2.seq (hp3.seq (hp4.seq (BImp.Run.skip p4 V M)))))))))))))))))))
    have hs3_r1 : s3.regs 1 = 1 := by simp [s3, s2, ImpState.setReg, hs1_r1]
    have hif := BImp.Run.ifNz_true (c := .reg 1) (e := .skip) (by simp [RExpr.eval, hs3_r1])
      (by simp [RExpr.maxVal, hs3_r1]; omega) hbody
    have hfull_len : (splitPauliRoundFlat thresh D split3to2 xs).length ≤ 144 * L + 4 := by
      rw [← hout_eq]; simp only [List.length_append, hdr, List.length_cons, List.length_nil, horig_len, hmed_len]; omega
    refine ⟨p4, (hs1_run.seq (hs2.seq (hs3.seq (hif.seq (BImp.Run.skip p4 V M))))).mono ?_ le_rfl le_rfl,
      by rw [ho4, ho3, ho2, ho1, ho0]; exact hs1_out,
      by rw [h14_4, hout_eq],
      by rw [hp4_r13]; omega,
      by rw [hp4_r13]; omega,
      by simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; nlinarith only [hfull_len],
      fun j hj => by
        rw [hp4_r13]
        have hj' : j < (hdr ++ origFlat ++ medFlat ++ keepFlat ++ splitFlat).length := by rwa [hout_eq]
        rw [hmo4 j hj']; congr 1⟩
    simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, RExpr.steps]
    have hmul : T * (40 * (5 * L + 14) + 3400) ≤ L * (200 * L + 3960) :=
      Nat.mul_le_mul hTL (by omega)
    nlinarith only [hNL, hTL, hmul]

/-! #### 4D.4. Stage 5 (`pauli2ToRealXZBImp`, `pauli2ToRealXZFlat_polyTimeComputable`) & Combined Stage 2–5 -/

/-- Pass A of Stage 5: zero `oneX[0..N-1]` at `xs.length + N + q` and `oneZ[0..N-1]` at `xs.length + 2*N + q`. -/
def pauli2ZeroOneLocalBImp : BImp :=
  .forLoop 7 8 (.reg 2) (bSeq [
    .store (.add (.add (.reg 0) (.reg 2)) (.reg 7)) (.const 0),
    .store (.add (.add (.reg 0) (.mul (.const 2) (.reg 2))) (.reg 7)) (.const 0)
  ])

lemma pauli2ZeroOneLocalBImp_ok : pauli2ZeroOneLocalBImp.ok = true := by
  simp [pauli2ZeroOneLocalBImp, bSeq, BImp.ok, RExpr.depth, BImp.writesReg]

lemma pauli2ZeroOneLocalBImp_run {st : ImpState} {len N V M : ℕ}
    (hr0 : st.regs 0 = len) (hr2 : st.regs 2 = N)
    (hV : len + 3 * N + 2 ≤ V) (hM : len + 3 * N ≤ M) :
    ∃ sf : ImpState,
      pauli2ZeroOneLocalBImp.Run st sf (N * 35 + 20) V M ∧
      sf.out = st.out ∧
      (∀ r, r ≠ 7 → r ≠ 8 → sf.regs r = st.regs r) ∧
      (∀ j, j < len + N ∨ len + 3 * N ≤ j → memRead sf.mem j = memRead st.mem j) ∧
      (∀ q < N, memRead sf.mem (len + N + q) = 0 ∧ memRead sf.mem (len + 2 * N + q) = 0) := by
  let Inv : ℕ → ImpState → Prop := fun m s =>
    s.out = st.out ∧ s.regs 7 = m ∧ s.regs 8 = N ∧
    (∀ r, r ≠ 7 → r ≠ 8 → s.regs r = st.regs r) ∧
    (∀ j, j < len + N ∨ len + 3 * N ≤ j → memRead s.mem j = memRead st.mem j) ∧
    (∀ q < m, memRead s.mem (len + N + q) = 0 ∧ memRead s.mem (len + 2 * N + q) = 0)
  unfold pauli2ZeroOneLocalBImp
  obtain ⟨sf, hsf, hloop⟩ := BImp.Run.forLoop (i := 7) (limReg := 8) (lim := .reg 2)
    (body := bSeq [
      .store (.add (.add (.reg 0) (.reg 2)) (.reg 7)) (.const 0),
      .store (.add (.add (.reg 0) (.mul (.const 2) (.reg 2))) (.reg 7)) (.const 0)])
    (s := st) (N := N) (K := 25) (V := V) (M := M) Inv
    (by simp [RExpr.eval, hr2]) (by simp [RExpr.maxVal, hr2]; omega) (by omega)
    (by refine ⟨rfl, by simp [ImpState.setReg], by simp [ImpState.setReg],
          (fun r h7 h8 => by simp [ImpState.setReg, Function.update_of_ne h7, Function.update_of_ne h8]),
          (fun _ _ => rfl), (fun _ h => by omega)⟩)
    (fun q hq s hinv => by
      rcases hinv with ⟨ho, h7, h8, hregs, hpres, hzero⟩
      have h0 : s.regs 0 = len := by rw [hregs 0 (by decide) (by decide), hr0]
      have h2 : s.regs 2 = N := by rw [hregs 2 (by decide) (by decide), hr2]
      let s1 : ImpState := { s with mem := memWrite s.mem (len + N + q) 0 }
      have hs1 := BImp.Run.store (a := .add (.add (.reg 0) (.reg 2)) (.reg 7)) (v := .const 0)
        (s := s) (idx := len + N + q) (val := 0) (V := V) (M := M)
        (by simp [RExpr.eval, h0, h2, h7]) rfl
        (by simp only [RExpr.maxVal, RExpr.eval, h0, h2, h7, max_le_iff]; omega)
        (by simp [RExpr.maxVal]) (by omega)
      let s2 : ImpState := { s1 with mem := memWrite s1.mem (len + 2 * N + q) 0 }
      have hs2 := BImp.Run.store (a := .add (.add (.reg 0) (.mul (.const 2) (.reg 2))) (.reg 7)) (v := .const 0)
        (s := s1) (idx := len + 2 * N + q) (val := 0) (V := V) (M := M)
        (by simp [RExpr.eval, s1, h0, h2, h7]) rfl
        (by simp only [RExpr.maxVal, RExpr.eval, s1, h0, h2, h7, max_le_iff]; omega)
        (by simp [RExpr.maxVal]) (by omega)
      refine ⟨s2, (hs1.seq (hs2.seq (BImp.Run.skip s2 V M))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, ?_⟩
      refine ⟨ho, by simp [s2, s1, ImpState.setReg], by simp [s2, s1, ImpState.setReg, h8],
        fun r h7' h8' => by simp [s2, s1, ImpState.setReg, Function.update_of_ne h7', hregs r h7' h8'],
        fun j hj => by
          dsimp only [s2, s1, ImpState.setReg]
          rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]; exact hpres j hj,
        fun q' hq' => by
          dsimp only [s2, s1, ImpState.setReg]
          by_cases heq : q' = q
          · subst heq; constructor
            · rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_self]
            · rw [memRead_memWrite_self]
          · constructor
            · rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]; exact (hzero q' (by omega)).1
            · rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]; exact (hzero q' (by omega)).2⟩)
  rcases hsf with ⟨ho, _, _, hregs, hpres, hzero⟩
  refine ⟨sf, hloop.mono ?_ le_rfl le_rfl, ho, hregs, hpres, hzero⟩
  simp only [RExpr.steps]; omega

/-- Pass B of Stage 5: scan `t = 0..T-1` accumulating `constKeep` in `r15` (encZ), `splitConst` in `r14` (nat),
    `oneX[q]` in `mem[len + N + q]` (encZ), and `oneZ[q]` in `mem[len + 2*N + q]` (encZ). -/
def pauli2AccumPassBImp : BImp :=
  bSeq [
    .assign 15 (.const 0),
    .assign 14 (.const 0),
    .forLoop 7 8 (.reg 3) (bSeq [
      .assign 9 (.add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 7)))),
      .assign 10 (.load (.add (.reg 9) (.const 1))),
      .ifNz (.eq (.reg 10) (.const 0)) (bSeq [
        .assign 11 (.load (.reg 9)),
        encZAddBImp 15 11 15
      ]) (.ifNz (.eq (.reg 10) (.const 1)) (bSeq [
        .assign 11 (.load (.reg 9)),
        .assign 6 (.load (.add (.reg 9) (.const 2))),
        .ifNz (.load (.add (.reg 9) (.const 3))) (bSeq [
          .assign 12 (.load (.add (.add (.reg 0) (.reg 2)) (.reg 6))),
          encZAddBImp 12 11 12,
          .store (.add (.add (.reg 0) (.reg 2)) (.reg 6)) (.reg 12)
        ]) (bSeq [
          .assign 12 (.load (.add (.add (.reg 0) (.mul (.const 2) (.reg 2))) (.reg 6))),
          encZAddBImp 12 11 12,
          .store (.add (.add (.reg 0) (.mul (.const 2) (.reg 2))) (.reg 6)) (.reg 12)
        ])
      ]) (bSeq [
        .assign 6 (.mul (.div (.load (.reg 9)) (.const 2)) (.mul (.reg 4) (.reg 4))),
        .sqrt 6 10 11 12,
        .assign 14 (.add (.reg 14) (.add (.mul (.mul (.reg 4) (.reg 4)) (.mul (.reg 5) (.reg 5))) (.mul (.reg 10) (.reg 10))))
      ]))
    ])
  ]

lemma pauli2AccumPassBImp_ok : pauli2AccumPassBImp.ok = true := by
  simp [pauli2AccumPassBImp, bSeq, encZAddBImp_ok, encZAddBImp_writesReg, BImp.ok, RExpr.depth, BImp.writesReg]

set_option maxHeartbeats 800000 in
lemma pauli2AccumPassBImp_run {xs : List ℕ} {G : GridPauliInt} {st : ImpState} {P s logRad V M : ℕ}
    (hG : natListToGridPauliInt? xs = some G)
    (hr0 : st.regs 0 = xs.length) (hr2 : st.regs 2 = G.N) (hr3 : st.regs 3 = G.terms.length)
    (hr4 : st.regs 4 = P) (hr5 : st.regs 5 = s)
    (hP1 : 1 ≤ P) (hs1 : 1 ≤ s)
    (hmem_in : ∀ idx (hidx : idx < xs.length), memRead st.mem idx = xs[idx])
    (hzero : ∀ q < G.N, memRead st.mem (xs.length + G.N + q) = 0 ∧ memRead st.mem (xs.length + 2 * G.N + q) = 0)
    (hlog : ∀ x ∈ xs, Nat.log 2 ((x / 2) * P * P + 1) ≤ logRad)
    (hV_rad : ∀ x ∈ xs, ((x / 2) * P * P + 1) ^ 2 + 2 ≤ V)
    (hV_sum : ∀ x ∈ xs, 2 * (G.terms.map fun t => t.coeff.natAbs).sum + 2 * (x / 2) + 10 ≤ V ∧ x + 4 ≤ V)
    (hV_split : G.terms.length * (P * P * s * s + (G.terms.map fun t => t.coeff.natAbs).sum * P * P) + P * P * s * s + 10 ≤ V)
    (hV_b : max (xs.length + 3 * G.N + 4) 100 ≤ V)
    (hM : xs.length + 3 * G.N ≤ M) :
    let keep := G.terms.filter fun t => decide (t.ops.length ≤ 1)
    let toSplit := G.terms.filter fun t => decide (1 < t.ops.length)
    let constKeep : ℤ := (keep.map fun t => if t.ops.length = 0 then t.coeff else 0).sum
    let oneXKeep (q : ℕ) : ℤ := (keep.map fun t => if t.ops = [(q, true)] then t.coeff else 0).sum
    let oneZKeep (q : ℕ) : ℤ := (keep.map fun t => if t.ops = [(q, false)] then t.coeff else 0).sum
    let splitConstNat : ℕ := (toSplit.map fun t =>
      P * P * s * s + Nat.sqrt (t.coeff.natAbs * P * P) * Nat.sqrt (t.coeff.natAbs * P * P)).sum
    ∃ sf : ImpState,
      pauli2AccumPassBImp.Run st sf (G.terms.length * (40 * logRad + 350) + 40) V M ∧
      sf.out = st.out ∧
      sf.regs 15 = encZ constKeep ∧
      sf.regs 14 = splitConstNat ∧
      (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → sf.regs r = st.regs r) ∧
      (∀ j, j < xs.length + G.N ∨ xs.length + 3 * G.N ≤ j → memRead sf.mem j = memRead st.mem j) ∧
      (∀ q < G.N, memRead sf.mem (xs.length + G.N + q) = encZ (oneXKeep q) ∧
                  memRead sf.mem (xs.length + 2 * G.N + q) = encZ (oneZKeep q)) := by
  intro keep toSplit constKeep oneXKeep oneZKeep splitConstNat
  obtain ⟨hlen_xs, _, _, _, _, hterm_get⟩ := natListToGridPauliInt?_some_props hG
  set Sabs := (G.terms.map fun t => t.coeff.natAbs).sum
  let keepPref (m : ℕ) := (G.terms.take m).filter fun t => decide (t.ops.length ≤ 1)
  let splitPref (m : ℕ) := (G.terms.take m).filter fun t => decide (1 < t.ops.length)
  let constP (m : ℕ) : ℤ := ((keepPref m).map fun t => if t.ops.length = 0 then t.coeff else 0).sum
  let oneXP (m q : ℕ) : ℤ := ((keepPref m).map fun t => if t.ops = [(q, true)] then t.coeff else 0).sum
  let oneZP (m q : ℕ) : ℤ := ((keepPref m).map fun t => if t.ops = [(q, false)] then t.coeff else 0).sum
  let spNatP (m : ℕ) : ℕ := ((splitPref m).map fun t =>
    P * P * s * s + Nat.sqrt (t.coeff.natAbs * P * P) * Nat.sqrt (t.coeff.natAbs * P * P)).sum
  -- Prefix sum absolute value bounds (`≤ Sabs`)
  have hsum_le_Sabs : ∀ (m : ℕ) (f : PauliXZTermInt → ℤ), (∀ u, (f u).natAbs ≤ u.coeff.natAbs) →
      ((keepPref m).map f).sum.natAbs ≤ Sabs := fun m f hf => by
    have h1 : ∀ l : List PauliXZTermInt, (l.map f).sum.natAbs ≤ (l.map fun u => u.coeff.natAbs).sum := by
      intro l; induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have htri := Int.natAbs_add_le (f hd) (tl.map f).sum
        have hhd := hf hd; omega
    have h2 : ∀ (p : PauliXZTermInt → Bool) (l : List PauliXZTermInt),
        ((l.filter p).map fun u => u.coeff.natAbs).sum ≤ (l.map fun u => u.coeff.natAbs).sum := by
      intro p l; induction l with
      | nil => simp
      | cons hd tl ih =>
        by_cases hp : p hd = true
        · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons, List.sum_cons]; omega
        · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]; omega
    have h3 : ((G.terms.take m).map fun u => u.coeff.natAbs).sum ≤ Sabs := by
      have hsp := List.take_append_drop m G.terms
      have : Sabs = ((G.terms.take m ++ G.terms.drop m).map fun u => u.coeff.natAbs).sum := by rw [hsp]
      rw [this, List.map_append, List.sum_append]; omega
    exact le_trans (h1 _) (le_trans (h2 _ _) h3)
  have hsp_le : ∀ m ≤ G.terms.length, spNatP m ≤ m * (P * P * s * s + Sabs * P * P) := fun m _ => by
    have hmem_le : ∀ u ∈ splitPref m, u.coeff.natAbs ≤ Sabs := fun u hu => by
      have huG : u ∈ G.terms := List.mem_of_mem_take (List.mem_filter.mp hu).1
      exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨u, huG, rfl⟩)
    have hgen : ∀ l : List PauliXZTermInt, (∀ u ∈ l, u.coeff.natAbs ≤ Sabs) →
        (l.map fun u => P * P * s * s + Nat.sqrt (u.coeff.natAbs * P * P) * Nat.sqrt (u.coeff.natAbs * P * P)).sum ≤
        l.length * (P * P * s * s + Sabs * P * P) := by
      intro l; induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hl; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hsq : Nat.sqrt (hd.coeff.natAbs * P * P) * Nat.sqrt (hd.coeff.natAbs * P * P) ≤ hd.coeff.natAbs * P * P := Nat.sqrt_le _
        have hhd := Nat.mul_le_mul_right P (Nat.mul_le_mul_right P (hl hd (List.mem_cons_self ..)))
        have htl := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
        omega
    have hlen_sp : (splitPref m).length ≤ m :=
      le_trans (List.length_filter_le (l := G.terms.take m) (p := fun u => decide (1 < u.ops.length))) (List.length_take_le m G.terms)
    exact le_trans (hgen (splitPref m) hmem_le) (Nat.mul_le_mul_right _ hlen_sp)
  have hP2s2_eq : P * P * (s * s) = P * P * s * s := by ring
  have hP2s2_le : P * P * (s * s) ≤ V := by have h2 : P * P * (s * s) ≤ 2 * P * P * s * s := (by nlinarith only [hP2s2_eq]); omega
  have hP2_le : P * P ≤ V := le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hs1)) hP2s2_le
  have hs2_le : s * s ≤ V := le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hP1 hP1)) hP2s2_le
  have hP_le : P ≤ V := le_trans (Nat.le_mul_self P) hP2_le
  have hs_le : s ≤ V := le_trans (Nat.le_mul_self s) hs2_le
  have henc_le : ∀ z : ℤ, encZ z ≤ 2 * z.natAbs + 1 := fun z => by unfold encZ; split_ifs <;> omega
  let s0 := st.setReg 15 0
  let s1 := s0.setReg 14 0
  have hs0 := BImp.Run.assign (dst := 15) (e := .const 0) (s := st) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
  have hs1 := BImp.Run.assign (dst := 14) (e := .const 0) (s := s0) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
  let Inv : ℕ → ImpState → Prop := fun m st0 =>
    st0.out = st.out ∧ st0.regs 7 = m ∧ st0.regs 8 = G.terms.length ∧
    st0.regs 15 = encZ (constP m) ∧ st0.regs 14 = spNatP m ∧
    (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → st0.regs r = st.regs r) ∧
    (∀ j, j < xs.length + G.N ∨ xs.length + 3 * G.N ≤ j → memRead st0.mem j = memRead st.mem j) ∧
    (∀ q < G.N, memRead st0.mem (xs.length + G.N + q) = encZ (oneXP m q) ∧
                memRead st0.mem (xs.length + 2 * G.N + q) = encZ (oneZP m q))
  unfold pauli2AccumPassBImp
  obtain ⟨sf, hsf, hloop⟩ := BImp.Run.forLoop (i := 7) (limReg := 8) (lim := .reg 3)
    (body := bSeq [
      .assign 9 (.add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 7)))),
      .assign 10 (.load (.add (.reg 9) (.const 1))),
      .ifNz (.eq (.reg 10) (.const 0)) (bSeq [
        .assign 11 (.load (.reg 9)),
        encZAddBImp 15 11 15
      ]) (.ifNz (.eq (.reg 10) (.const 1)) (bSeq [
        .assign 11 (.load (.reg 9)),
        .assign 6 (.load (.add (.reg 9) (.const 2))),
        .ifNz (.load (.add (.reg 9) (.const 3))) (bSeq [
          .assign 12 (.load (.add (.add (.reg 0) (.reg 2)) (.reg 6))),
          encZAddBImp 12 11 12,
          .store (.add (.add (.reg 0) (.reg 2)) (.reg 6)) (.reg 12)
        ]) (bSeq [
          .assign 12 (.load (.add (.add (.reg 0) (.mul (.const 2) (.reg 2))) (.reg 6))),
          encZAddBImp 12 11 12,
          .store (.add (.add (.reg 0) (.mul (.const 2) (.reg 2))) (.reg 6)) (.reg 12)
        ])
      ]) (bSeq [
        .assign 6 (.mul (.div (.load (.reg 9)) (.const 2)) (.mul (.reg 4) (.reg 4))),
        .sqrt 6 10 11 12,
        .assign 14 (.add (.reg 14) (.add (.mul (.mul (.reg 4) (.reg 4)) (.mul (.reg 5) (.reg 5))) (.mul (.reg 10) (.reg 10))))
      ]))])
    (s := s1) (N := G.terms.length) (K := 40 * logRad + 300) (V := V) (M := M) Inv
    (by simp [RExpr.eval, s1, s0, ImpState.setReg, hr3])
    (by simp [RExpr.maxVal, s1, s0, ImpState.setReg, hr3]; omega) (by omega)
    (by refine ⟨rfl, by simp [ImpState.setReg], by simp [ImpState.setReg],
          by simp [s1, s0, ImpState.setReg, constP, keepPref, encZ],
          by simp [s1, s0, ImpState.setReg, spNatP, splitPref],
          (fun r _ h7 h8 _ _ _ _ h14 h15 => by simp [s1, s0, ImpState.setReg, Function.update_of_ne h7, Function.update_of_ne h8, Function.update_of_ne h14, Function.update_of_ne h15]),
          (fun _ _ => rfl),
          (fun q hq => by simpa [s1, s0, ImpState.setReg, oneXP, oneZP, keepPref, encZ] using hzero q hq)⟩)
    (fun t ht st0 hinv => by
      rcases hinv with ⟨ho, h7, h8, h15, h14, hregs, hpres, hxz⟩
      have h0 : st0.regs 0 = xs.length := by rw [hregs 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr0]
      have h2 : st0.regs 2 = G.N := by rw [hregs 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr2]
      have h4 : st0.regs 4 = P := by rw [hregs 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr4]
      have h5 : st0.regs 5 = s := by rw [hregs 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr5]
      set base := 4 + 2 * G.N + 14 * t
      have hbase14 : base + 14 ≤ xs.length := by omega
      have hidx0 : base < xs.length := by omega
      have hidx1 : base + 1 < xs.length := by omega
      set cE := xs[base]'hidx0
      set k := xs[base + 1]'hidx1
      have hcE_get : xs[base]?.getD 0 = cE := by rw [List.getElem?_eq_getElem hidx0]; rfl
      have hk_get : xs[base + 1]?.getD 0 = k := by rw [List.getElem?_eq_getElem hidx1]; rfl
      obtain ⟨hterm_eq, hk6, hq_lt⟩ := hterm_get t ht
      have htake_succ : G.terms.take (t + 1) = G.terms.take t ++ [G.terms[t]'ht] := by
        rw [List.take_add_one, List.getElem?_eq_getElem ht]; simp
      have hops_len : (G.terms[t]'ht).ops.length = k := by
        rw [hterm_eq]; simp [show 4 + 2 * G.N + 14 * t + 1 = base + 1 from rfl, hk_get]
      have hcoeff_eq : (G.terms[t]'ht).coeff = decZ cE := by
        rw [hterm_eq]; simp [show 4 + 2 * G.N + 14 * t = base from rfl, hcE_get]
      have hst0_in : ∀ idx (hidx : idx < xs.length), memRead st0.mem idx = xs[idx] := fun idx hidx => by
        rw [hpres idx (Or.inl (by omega))]; exact hmem_in idx hidx
      have hcE_mem : cE ∈ xs := List.getElem_mem hidx0
      have hcE_sum := hV_sum cE hcE_mem
      have hk_V : k ≤ V := by have := (hV_sum k (List.getElem_mem hidx1)).2; omega
      let st1 := st0.setReg 9 base
      have hst1 := BImp.Run.assign (dst := 9) (e := .add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 7))))
        (s := st0) (v := base) (V := V) (M := M)
        (by simp [RExpr.eval, h2, h7, base]; omega)
        (by simp only [RExpr.maxVal, RExpr.eval, h2, h7, max_le_iff]; omega)
      have hst1_r9 : st1.regs 9 = base := by simp [st1, ImpState.setReg]
      have hldK : memRead st1.mem (base + 1) = k := hst0_in (base + 1) hidx1
      let st2 := st1.setReg 10 k
      have hst2 := BImp.Run.assign (dst := 10) (e := .load (.add (.reg 9) (.const 1))) (s := st1) (v := k) (V := V) (M := M)
        (by simp [RExpr.eval, hst1_r9, hldK])
        (by simp only [RExpr.maxVal, RExpr.eval, hst1_r9, hldK, max_le_iff]; omega)
      have hst2_r9 : st2.regs 9 = base := by simp [st2, ImpState.setReg, hst1_r9]
      have hst2_r10 : st2.regs 10 = k := by simp [st2, ImpState.setReg]
      have hst2_r15 : st2.regs 15 = encZ (constP t) := by simp [st2, st1, ImpState.setReg, h15]
      have hldC : memRead st2.mem base = cE := hst0_in base hidx0
      have hcond0V : (RExpr.eq (.reg 10) (.const 0)).maxVal st2.regs st2.mem ≤ V := by
        simp only [RExpr.maxVal, RExpr.eval, hst2_r10, max_le_iff]; omega
      by_cases hk0 : k = 0
      · -- Case `k = 0`: `constKeep += decZ cE`
        have hkeep_succ : keepPref (t + 1) = keepPref t ++ [G.terms[t]'ht] := by
          dsimp only [keepPref]; rw [htake_succ, List.filter_append, List.filter_cons, List.filter_nil, hops_len, hk0]; simp
        have hsp_succ : splitPref (t + 1) = splitPref t := by
          dsimp only [splitPref]; rw [htake_succ, List.filter_append, List.filter_cons, List.filter_nil, hops_len, hk0]; simp
        have hcp_succ : constP (t + 1) = constP t + decZ cE := by
          dsimp only [constP]; rw [hkeep_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hops_len, hk0, hcoeff_eq]; simp
        have hox_succ : ∀ q, oneXP (t + 1) q = oneXP t q := fun q => by
          dsimp only [oneXP]; rw [hkeep_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          have hne : (G.terms[t]'ht).ops ≠ [(q, true)] := fun h => by have := congrArg List.length h; simp [hops_len, hk0] at this
          simp [hne]
        have hoz_succ : ∀ q, oneZP (t + 1) q = oneZP t q := fun q => by
          dsimp only [oneZP]; rw [hkeep_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          have hne : (G.terms[t]'ht).ops ≠ [(q, false)] := fun h => by have := congrArg List.length h; simp [hops_len, hk0] at this
          simp [hne]
        let st3 := st2.setReg 11 cE
        have hst3 := BImp.Run.assign (dst := 11) (e := .load (.reg 9)) (s := st2) (v := cE) (V := V) (M := M)
          (by simp [RExpr.eval, hst2_r9, hldC])
          (by simp only [RExpr.maxVal, RExpr.eval, hst2_r9, hldC, max_le_iff]; omega)
        have hcp_le : (constP t).natAbs ≤ Sabs := hsum_le_Sabs t _ (fun u => by split_ifs <;> simp)
        have hcp_enc_le : encZ (constP t) ≤ 2 * Sabs + 1 := le_trans (henc_le _) (by omega)
        let st4 := st3.setReg 15 (encZ (constP (t + 1)))
        have hst4 : (encZAddBImp 15 11 15).Run st3 st4 50 V M := by
          have heq : encZAddNat (encZ (constP t)) cE = encZ (constP (t + 1)) := by
            rw [encZAddNat_eq_encZ, decZ_encZ, hcp_succ]
          rw [show st4 = st3.setReg 15 (encZAddNat (encZ (constP t)) cE) by rw [heq]]
          exact encZAddBImp_run (by simp [st3, ImpState.setReg, hst2_r15]) (by simp [st3, ImpState.setReg]) (by omega)
        have hif0 := BImp.Run.ifNz_true (c := .eq (.reg 10) (.const 0))
          (e := .ifNz (.eq (.reg 10) (.const 1)) (bSeq [
              .assign 11 (.load (.reg 9)),
              .assign 6 (.load (.add (.reg 9) (.const 2))),
              .ifNz (.load (.add (.reg 9) (.const 3))) (bSeq [
                .assign 12 (.load (.add (.add (.reg 0) (.reg 2)) (.reg 6))),
                encZAddBImp 12 11 12,
                .store (.add (.add (.reg 0) (.reg 2)) (.reg 6)) (.reg 12)
              ]) (bSeq [
                .assign 12 (.load (.add (.add (.reg 0) (.mul (.const 2) (.reg 2))) (.reg 6))),
                encZAddBImp 12 11 12,
                .store (.add (.add (.reg 0) (.mul (.const 2) (.reg 2))) (.reg 6)) (.reg 12)
              ])
            ]) (bSeq [
              .assign 6 (.mul (.div (.load (.reg 9)) (.const 2)) (.mul (.reg 4) (.reg 4))),
              .sqrt 6 10 11 12,
              .assign 14 (.add (.reg 14) (.add (.mul (.mul (.reg 4) (.reg 4)) (.mul (.reg 5) (.reg 5))) (.mul (.reg 10) (.reg 10))))
            ]))
          (by simp [RExpr.eval, hst2_r10, hk0]) hcond0V (hst3.seq (hst4.seq (BImp.Run.skip st4 V M)))
        refine ⟨st4, (hst1.seq (hst2.seq (hif0.seq (BImp.Run.skip st4 V M)))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, ?_⟩
        refine ⟨ho, by simp [st4, st3, st2, st1, ImpState.setReg],
          by simp [st4, st3, st2, st1, ImpState.setReg, h8],
          by simp [st4, ImpState.setReg],
          by simp [st4, st3, st2, st1, ImpState.setReg, spNatP, hsp_succ, h14],
          fun r h6 h7' h8' h9 h10 h11 h12 h14' h15' => by
            simp only [st4, st3, st2, st1, ImpState.setReg, Function.update_of_ne h7', Function.update_of_ne h15',
              Function.update_of_ne h11, Function.update_of_ne h10, Function.update_of_ne h9]
            exact hregs r h6 h7' h8' h9 h10 h11 h12 h14' h15',
          hpres, fun q hq => by rw [hox_succ, hoz_succ]; exact hxz q hq⟩
      · have hcond1V : (RExpr.eq (.reg 10) (.const 1)).maxVal st2.regs st2.mem ≤ V := by
          simp only [RExpr.maxVal, RExpr.eval, hst2_r10, max_le_iff]; omega
        by_cases hk1 : k = 1
        · -- Case `k = 1`: `oneX[q] += decZ cE` or `oneZ[q] += decZ cE`
          have hkeep_succ : keepPref (t + 1) = keepPref t ++ [G.terms[t]'ht] := by
            dsimp only [keepPref]; rw [htake_succ, List.filter_append, List.filter_cons, List.filter_nil, hops_len, hk1]; simp
          have hsp_succ : splitPref (t + 1) = splitPref t := by
            dsimp only [splitPref]; rw [htake_succ, List.filter_append, List.filter_cons, List.filter_nil, hops_len, hk1]; simp
          have hcp_succ : constP (t + 1) = constP t := by
            dsimp only [constP]; rw [hkeep_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hops_len, hk1]; simp
          have hidx2 : base + 2 < xs.length := by omega
          have hidx3 : base + 3 < xs.length := by omega
          set q := xs[base + 2]'hidx2
          set bNat := xs[base + 3]'hidx3
          have hqN : q < G.N := by
            have := hq_lt 0 (by rw [show 4 + 2 * G.N + 14 * t + 1 = base + 1 from rfl, hk_get, hk1]; omega)
            rw [show 4 + 2 * G.N + 14 * t + 2 + 2 * 0 = base + 2 from rfl, List.getElem?_eq_getElem hidx2] at this
            exact this
          have hops_eq : (G.terms[t]'ht).ops = [(q, bNat != 0)] := by
            rw [hterm_eq]; simp only [show 4 + 2 * G.N + 14 * t + 1 = base + 1 from rfl, hk_get, hk1,
              List.range_one, List.map_cons, List.map_nil]
            rw [show 4 + 2 * G.N + 14 * t + 2 + 2 * 0 = base + 2 from rfl,
                show base + 2 + 1 = base + 3 from rfl,
                List.getElem?_eq_getElem hidx2, List.getElem?_eq_getElem hidx3]; rfl
          let st3 := st2.setReg 11 cE
          have hst3 := BImp.Run.assign (dst := 11) (e := .load (.reg 9)) (s := st2) (v := cE) (V := V) (M := M)
            (by simp [RExpr.eval, hst2_r9, hldC])
            (by simp only [RExpr.maxVal, RExpr.eval, hst2_r9, hldC, max_le_iff]; omega)
          have hldQ : memRead st2.mem (base + 2) = q := hst0_in (base + 2) hidx2
          let st4 := st3.setReg 6 q
          have hst4 := BImp.Run.assign (dst := 6) (e := .load (.add (.reg 9) (.const 2))) (s := st3) (v := q) (V := V) (M := M)
            (by simp [RExpr.eval, st3, ImpState.setReg, hst2_r9, hldQ])
            (by simp only [RExpr.maxVal, RExpr.eval, st3, ImpState.setReg, Function.update_of_ne (by decide : (9 : Fin 16) ≠ 11), hst2_r9, hldQ, max_le_iff]; omega)
          have hldB : memRead st4.mem (base + 3) = bNat := hst0_in (base + 3) hidx3
          have hbNat_V : bNat ≤ V := by have := (hV_sum bNat (List.getElem_mem hidx3)).2; omega
          have hst4_r0 : st4.regs 0 = xs.length := by simp [st4, st3, st2, st1, ImpState.setReg, h0]
          have hst4_r2 : st4.regs 2 = G.N := by simp [st4, st3, st2, st1, ImpState.setReg, h2]
          have hst4_r6 : st4.regs 6 = q := by simp [st4, ImpState.setReg]
          have hst4_r9 : st4.regs 9 = base := by simp [st4, st3, ImpState.setReg, hst2_r9]
          have hst4_r11 : st4.regs 11 = cE := by simp [st4, st3, ImpState.setReg]
          have hcondBV : (RExpr.load (.add (.reg 9) (.const 3))).maxVal st4.regs st4.mem ≤ V := by
            simp only [RExpr.maxVal, RExpr.eval, hst4_r9, hldB, max_le_iff]; omega
          by_cases hb : bNat ≠ 0
          · -- X term (`bNat ≠ 0`): update `oneX[q]`
            have hb_bool : (bNat != 0) = true := by simp [hb]
            have hox_succ : ∀ q', oneXP (t + 1) q' = if q' = q then oneXP t q + decZ cE else oneXP t q' := fun q' => by
              dsimp only [oneXP]; rw [hkeep_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hops_eq, hb_bool, hcoeff_eq]
              by_cases hqq : q' = q <;> simp [hqq, eq_comm]
            have hoz_succ : ∀ q', oneZP (t + 1) q' = oneZP t q' := fun q' => by
              dsimp only [oneZP]; rw [hkeep_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hops_eq, hb_bool]; simp
            have hox_le : (oneXP t q).natAbs ≤ Sabs := hsum_le_Sabs t _ (fun u => by split_ifs <;> simp)
            have hox_enc_le : encZ (oneXP t q) ≤ 2 * Sabs + 1 := le_trans (henc_le _) (by omega)
            have hldX : memRead st4.mem (xs.length + G.N + q) = encZ (oneXP t q) := (hxz q hqN).1
            let st5 := st4.setReg 12 (encZ (oneXP t q))
            have hst5 := BImp.Run.assign (dst := 12) (e := .load (.add (.add (.reg 0) (.reg 2)) (.reg 6)))
              (s := st4) (v := encZ (oneXP t q)) (V := V) (M := M)
              (by simp [RExpr.eval, hst4_r0, hst4_r2, hst4_r6, hldX])
              (by simp only [RExpr.maxVal, RExpr.eval, hst4_r0, hst4_r2, hst4_r6, hldX, max_le_iff]; omega)
            let st6 := st5.setReg 12 (encZ (oneXP t q + decZ cE))
            have hst6 : (encZAddBImp 12 11 12).Run st5 st6 50 V M := by
              have heq : encZAddNat (encZ (oneXP t q)) cE = encZ (oneXP t q + decZ cE) := by rw [encZAddNat_eq_encZ, decZ_encZ]
              rw [show st6 = st5.setReg 12 (encZAddNat (encZ (oneXP t q)) cE) by rw [heq]]
              exact encZAddBImp_run (by simp [st5, ImpState.setReg]) (by simp [st5, ImpState.setReg, hst4_r11]) (by omega)
            have hnew_le : encZ (oneXP t q + decZ cE) ≤ V := by
              have h1 := henc_le (oneXP t q + decZ cE)
              have h2 := Int.natAbs_add_le (oneXP t q) (decZ cE)
              have h3 := decZ_natAbs cE; omega
            let st7 : ImpState := { st6 with mem := memWrite st6.mem (xs.length + G.N + q) (encZ (oneXP t q + decZ cE)) }
            have hst7 := BImp.Run.store (a := .add (.add (.reg 0) (.reg 2)) (.reg 6)) (v := .reg 12)
              (s := st6) (idx := xs.length + G.N + q) (val := encZ (oneXP t q + decZ cE)) (V := V) (M := M)
              (by simp [RExpr.eval, st6, st5, ImpState.setReg, hst4_r0, hst4_r2, hst4_r6])
              (by simp [RExpr.eval, st6, ImpState.setReg])
              (by simp only [RExpr.maxVal, RExpr.eval, st6, st5, ImpState.setReg,
                    Function.update_of_ne (by decide : (0 : Fin 16) ≠ 12),
                    Function.update_of_ne (by decide : (2 : Fin 16) ≠ 12),
                    Function.update_of_ne (by decide : (6 : Fin 16) ≠ 12), hst4_r0, hst4_r2, hst4_r6, max_le_iff]; omega)
              (by simp [RExpr.maxVal, st6, ImpState.setReg]; exact hnew_le) (by omega)
            have hifB := BImp.Run.ifNz_true (c := .load (.add (.reg 9) (.const 3)))
              (e := bSeq [
                .assign 12 (.load (.add (.add (.reg 0) (.mul (.const 2) (.reg 2))) (.reg 6))),
                encZAddBImp 12 11 12,
                .store (.add (.add (.reg 0) (.mul (.const 2) (.reg 2))) (.reg 6)) (.reg 12)])
              (by simp [RExpr.eval, hst4_r9, hldB, hb]) hcondBV (hst5.seq (hst6.seq (hst7.seq (BImp.Run.skip st7 V M))))
            have hif1 := BImp.Run.ifNz_true (c := .eq (.reg 10) (.const 1))
              (e := bSeq [
                .assign 6 (.mul (.div (.load (.reg 9)) (.const 2)) (.mul (.reg 4) (.reg 4))),
                .sqrt 6 10 11 12,
                .assign 14 (.add (.reg 14) (.add (.mul (.mul (.reg 4) (.reg 4)) (.mul (.reg 5) (.reg 5))) (.mul (.reg 10) (.reg 10))))])
              (by simp [RExpr.eval, hst2_r10, hk1]) hcond1V (hst3.seq (hst4.seq (hifB.seq (BImp.Run.skip st7 V M))))
            have hif0 := BImp.Run.ifNz_false (c := .eq (.reg 10) (.const 0))
              (t := bSeq [.assign 11 (.load (.reg 9)), encZAddBImp 15 11 15])
              (by simp [RExpr.eval, hst2_r10, hk0]) hcond0V hif1
            refine ⟨st7, (hst1.seq (hst2.seq (hif0.seq (BImp.Run.skip st7 V M)))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, ?_⟩
            refine ⟨ho, by simp [st7, st6, st5, st4, st3, st2, st1, ImpState.setReg],
              by simp [st7, st6, st5, st4, st3, st2, st1, ImpState.setReg, h8],
              by simp [st7, st6, st5, st4, st3, st2, st1, ImpState.setReg, hcp_succ, h15],
              by simp [st7, st6, st5, st4, st3, st2, st1, ImpState.setReg, spNatP, hsp_succ, h14],
              fun r h6 h7' h8' h9 h10 h11 h12 h14' h15' => by
                simp only [st7, st6, st5, st4, st3, st2, st1, ImpState.setReg, Function.update_of_ne h7',
                  Function.update_of_ne h12, Function.update_of_ne h6, Function.update_of_ne h11,
                  Function.update_of_ne h10, Function.update_of_ne h9]
                exact hregs r h6 h7' h8' h9 h10 h11 h12 h14' h15',
              fun j hj => by dsimp only [st7, st6, st5, st4, st3, st2, st1, ImpState.setReg]; rw [memRead_memWrite_ne _ (by omega)]; exact hpres j hj,
              fun q' hq' => by
                dsimp only [st7, st6, st5, st4, st3, st2, st1, ImpState.setReg]
                rw [hox_succ, hoz_succ]; constructor
                · by_cases hqq : q' = q
                  · subst hqq; rw [memRead_memWrite_self]; simp
                  · rw [memRead_memWrite_ne _ (by omega), if_neg hqq]; exact (hxz q' hq').1
                · rw [memRead_memWrite_ne _ (by omega)]; exact (hxz q' hq').2⟩
          · -- Z term (`bNat = 0`): update `oneZ[q]`
            push_neg at hb
            have hb_bool : (bNat != 0) = false := by simp [hb]
            have hox_succ : ∀ q', oneXP (t + 1) q' = oneXP t q' := fun q' => by
              dsimp only [oneXP]; rw [hkeep_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hops_eq, hb_bool]; simp
            have hoz_succ : ∀ q', oneZP (t + 1) q' = if q' = q then oneZP t q + decZ cE else oneZP t q' := fun q' => by
              dsimp only [oneZP]; rw [hkeep_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hops_eq, hb_bool, hcoeff_eq]
              by_cases hqq : q' = q <;> simp [hqq, eq_comm]
            have hoz_le : (oneZP t q).natAbs ≤ Sabs := hsum_le_Sabs t _ (fun u => by split_ifs <;> simp)
            have hoz_enc_le : encZ (oneZP t q) ≤ 2 * Sabs + 1 := le_trans (henc_le _) (by omega)
            have hldZ : memRead st4.mem (xs.length + 2 * G.N + q) = encZ (oneZP t q) := (hxz q hqN).2
            let st5 := st4.setReg 12 (encZ (oneZP t q))
            have hst5 := BImp.Run.assign (dst := 12) (e := .load (.add (.add (.reg 0) (.mul (.const 2) (.reg 2))) (.reg 6)))
              (s := st4) (v := encZ (oneZP t q)) (V := V) (M := M)
              (by simp [RExpr.eval, hst4_r0, hst4_r2, hst4_r6, hldZ])
              (by simp only [RExpr.maxVal, RExpr.eval, hst4_r0, hst4_r2, hst4_r6, hldZ, max_le_iff]; omega)
            let st6 := st5.setReg 12 (encZ (oneZP t q + decZ cE))
            have hst6 : (encZAddBImp 12 11 12).Run st5 st6 50 V M := by
              have heq : encZAddNat (encZ (oneZP t q)) cE = encZ (oneZP t q + decZ cE) := by rw [encZAddNat_eq_encZ, decZ_encZ]
              rw [show st6 = st5.setReg 12 (encZAddNat (encZ (oneZP t q)) cE) by rw [heq]]
              exact encZAddBImp_run (by simp [st5, ImpState.setReg]) (by simp [st5, ImpState.setReg, hst4_r11]) (by omega)
            have hnew_le : encZ (oneZP t q + decZ cE) ≤ V := by
              have h1 := henc_le (oneZP t q + decZ cE)
              have h2 := Int.natAbs_add_le (oneZP t q) (decZ cE)
              have h3 := decZ_natAbs cE; omega
            let st7 : ImpState := { st6 with mem := memWrite st6.mem (xs.length + 2 * G.N + q) (encZ (oneZP t q + decZ cE)) }
            have hst7 := BImp.Run.store (a := .add (.add (.reg 0) (.mul (.const 2) (.reg 2))) (.reg 6)) (v := .reg 12)
              (s := st6) (idx := xs.length + 2 * G.N + q) (val := encZ (oneZP t q + decZ cE)) (V := V) (M := M)
              (by simp [RExpr.eval, st6, st5, ImpState.setReg, hst4_r0, hst4_r2, hst4_r6])
              (by simp [RExpr.eval, st6, ImpState.setReg])
              (by simp only [RExpr.maxVal, RExpr.eval, st6, st5, ImpState.setReg,
                    Function.update_of_ne (by decide : (0 : Fin 16) ≠ 12),
                    Function.update_of_ne (by decide : (2 : Fin 16) ≠ 12),
                    Function.update_of_ne (by decide : (6 : Fin 16) ≠ 12), hst4_r0, hst4_r2, hst4_r6, max_le_iff]; omega)
              (by simp [RExpr.maxVal, st6, ImpState.setReg]; exact hnew_le) (by omega)
            have hifB := BImp.Run.ifNz_false (c := .load (.add (.reg 9) (.const 3)))
              (t := bSeq [
                .assign 12 (.load (.add (.add (.reg 0) (.reg 2)) (.reg 6))),
                encZAddBImp 12 11 12,
                .store (.add (.add (.reg 0) (.reg 2)) (.reg 6)) (.reg 12)])
              (by simp [RExpr.eval, hst4_r9, hldB, hb]) hcondBV (hst5.seq (hst6.seq (hst7.seq (BImp.Run.skip st7 V M))))
            have hif1 := BImp.Run.ifNz_true (c := .eq (.reg 10) (.const 1))
              (e := bSeq [
                .assign 6 (.mul (.div (.load (.reg 9)) (.const 2)) (.mul (.reg 4) (.reg 4))),
                .sqrt 6 10 11 12,
                .assign 14 (.add (.reg 14) (.add (.mul (.mul (.reg 4) (.reg 4)) (.mul (.reg 5) (.reg 5))) (.mul (.reg 10) (.reg 10))))])
              (by simp [RExpr.eval, hst2_r10, hk1]) hcond1V (hst3.seq (hst4.seq (hifB.seq (BImp.Run.skip st7 V M))))
            have hif0 := BImp.Run.ifNz_false (c := .eq (.reg 10) (.const 0))
              (t := bSeq [.assign 11 (.load (.reg 9)), encZAddBImp 15 11 15])
              (by simp [RExpr.eval, hst2_r10, hk0]) hcond0V hif1
            refine ⟨st7, (hst1.seq (hst2.seq (hif0.seq (BImp.Run.skip st7 V M)))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, ?_⟩
            refine ⟨ho, by simp [st7, st6, st5, st4, st3, st2, st1, ImpState.setReg],
              by simp [st7, st6, st5, st4, st3, st2, st1, ImpState.setReg, h8],
              by simp [st7, st6, st5, st4, st3, st2, st1, ImpState.setReg, hcp_succ, h15],
              by simp [st7, st6, st5, st4, st3, st2, st1, ImpState.setReg, spNatP, hsp_succ, h14],
              fun r h6 h7' h8' h9 h10 h11 h12 h14' h15' => by
                simp only [st7, st6, st5, st4, st3, st2, st1, ImpState.setReg, Function.update_of_ne h7',
                  Function.update_of_ne h12, Function.update_of_ne h6, Function.update_of_ne h11,
                  Function.update_of_ne h10, Function.update_of_ne h9]
                exact hregs r h6 h7' h8' h9 h10 h11 h12 h14' h15',
              fun j hj => by dsimp only [st7, st6, st5, st4, st3, st2, st1, ImpState.setReg]; rw [memRead_memWrite_ne _ (by omega)]; exact hpres j hj,
              fun q' hq' => by
                dsimp only [st7, st6, st5, st4, st3, st2, st1, ImpState.setReg]
                rw [hox_succ, hoz_succ]; constructor
                · rw [memRead_memWrite_ne _ (by omega)]; exact (hxz q' hq').1
                · by_cases hqq : q' = q
                  · subst hqq; rw [memRead_memWrite_self]; simp
                  · rw [memRead_memWrite_ne _ (by omega), if_neg hqq]; exact (hxz q' hq').2⟩
        · -- Case `1 < k`: `splitConst += P*P*s*s + a*a`
          have hkgt : 1 < k := by omega
          have hkeep_succ : keepPref (t + 1) = keepPref t := by
            dsimp only [keepPref]; rw [htake_succ, List.filter_append, List.filter_cons, List.filter_nil, hops_len]; simp [show ¬(k ≤ 1) by omega]
          have hsp_succ : splitPref (t + 1) = splitPref t ++ [G.terms[t]'ht] := by
            dsimp only [splitPref]; rw [htake_succ, List.filter_append, List.filter_cons, List.filter_nil, hops_len]; simp [hkgt]
          set rad := (cE / 2) * (P * P)
          have hrad_eq : rad = (cE / 2) * P * P := by dsimp only [rad]; ring
          set a := Nat.sqrt rad
          have ha_eq : a = Nat.sqrt ((cE / 2) * P * P) := by rw [← hrad_eq]
          have hrad_V : (rad + 1) ^ 2 + 2 ≤ V := by rw [hrad_eq]; exact hV_rad cE hcE_mem
          have hrad_le_V : rad ≤ V := by have h1 : rad ≤ (rad + 1) ^ 2 := (by nlinarith only); omega
          have ha2_le_rad : a * a ≤ rad := Nat.sqrt_le rad
          have ha_le : a ≤ V := le_trans (Nat.le_mul_self a) (le_trans ha2_le_rad hrad_le_V)
          have hcE_abs : (G.terms[t]'ht).coeff.natAbs = cE / 2 := by rw [hcoeff_eq]; exact decZ_natAbs cE
          have hspNat_succ : spNatP (t + 1) = spNatP t + (P * P * s * s + a * a) := by
            dsimp only [spNatP]; rw [hsp_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcE_abs, ha_eq]; omega
          have hsp_t1_le : spNatP (t + 1) ≤ V := by
            have h1 := hsp_le (t + 1) (by omega)
            have h2 := Nat.mul_le_mul_right (P * P * s * s + Sabs * P * P) (show t + 1 ≤ G.terms.length by omega)
            omega
          have hst2_r4 : st2.regs 4 = P := by simp [st2, st1, ImpState.setReg, h4]
          let st3 := st2.setReg 6 rad
          have hst3 := BImp.Run.assign (dst := 6) (e := .mul (.div (.load (.reg 9)) (.const 2)) (.mul (.reg 4) (.reg 4)))
            (s := st2) (v := rad) (V := V) (M := M)
            (by simp [RExpr.eval, hst2_r9, hst2_r4, hldC, rad])
            (by simp only [RExpr.maxVal, RExpr.eval, hst2_r9, hst2_r4, hldC, max_le_iff]; omega)
          let st4 := ((st3.setReg 10 a).setReg 11 0).setReg 12 0
          have hst4 := BImp.Run.sqrt (x := 6) (lo := 10) (hi := 11) (mid := 12) (s := st3) (v := rad) (V := V) (M := M)
            (by simp [st3, ImpState.setReg]) hrad_V
          have hst4_r4 : st4.regs 4 = P := by simp [st4, st3, ImpState.setReg, hst2_r4]
          have hst4_r5 : st4.regs 5 = s := by simp [st4, st3, st2, st1, ImpState.setReg, h5]
          have hst4_r10 : st4.regs 10 = a := by simp [st4, ImpState.setReg]
          have hst4_r14 : st4.regs 14 = spNatP t := by simp [st4, st3, st2, st1, ImpState.setReg, h14]
          let st5 := st4.setReg 14 (spNatP (t + 1))
          have hst5 := BImp.Run.assign (dst := 14)
            (e := .add (.reg 14) (.add (.mul (.mul (.reg 4) (.reg 4)) (.mul (.reg 5) (.reg 5))) (.mul (.reg 10) (.reg 10))))
            (s := st4) (v := spNatP (t + 1)) (V := V) (M := M)
            (by simp only [RExpr.eval, hst4_r4, hst4_r5, hst4_r10, hst4_r14, hP2s2_eq, hspNat_succ])
            (by simp only [RExpr.maxVal, RExpr.eval, hst4_r4, hst4_r5, hst4_r10, hst4_r14, max_le_iff]; omega)
          have hif1 := BImp.Run.ifNz_false (c := .eq (.reg 10) (.const 1))
            (t := bSeq [
              .assign 11 (.load (.reg 9)),
              .assign 6 (.load (.add (.reg 9) (.const 2))),
              .ifNz (.load (.add (.reg 9) (.const 3))) (bSeq [
                .assign 12 (.load (.add (.add (.reg 0) (.reg 2)) (.reg 6))),
                encZAddBImp 12 11 12,
                .store (.add (.add (.reg 0) (.reg 2)) (.reg 6)) (.reg 12)
              ]) (bSeq [
                .assign 12 (.load (.add (.add (.reg 0) (.mul (.const 2) (.reg 2))) (.reg 6))),
                encZAddBImp 12 11 12,
                .store (.add (.add (.reg 0) (.mul (.const 2) (.reg 2))) (.reg 6)) (.reg 12)
              ])])
            (by simp [RExpr.eval, hst2_r10, hk1]) hcond1V (hst3.seq (hst4.seq (hst5.seq (BImp.Run.skip st5 V M))))
          have hif0 := BImp.Run.ifNz_false (c := .eq (.reg 10) (.const 0))
            (t := bSeq [.assign 11 (.load (.reg 9)), encZAddBImp 15 11 15])
            (by simp [RExpr.eval, hst2_r10, hk0]) hcond0V hif1
          have hlog_c := hlog cE hcE_mem
          refine ⟨st5, (hst1.seq (hst2.seq (hif0.seq (BImp.Run.skip st5 V M)))).mono (by simp only [RExpr.steps, hrad_eq]; omega) le_rfl le_rfl, ?_⟩
          refine ⟨ho, by simp [st5, st4, st3, st2, st1, ImpState.setReg],
            by simp [st5, st4, st3, st2, st1, ImpState.setReg, h8],
            by simp [st5, st4, st3, st2, st1, ImpState.setReg, constP, hkeep_succ, h15],
            by simp [st5, ImpState.setReg],
            fun r h6 h7' h8' h9 h10 h11 h12 h14' h15' => by
              simp only [st5, st4, st3, st2, st1, ImpState.setReg, Function.update_of_ne h7',
                Function.update_of_ne h14', Function.update_of_ne h12, Function.update_of_ne h11,
                Function.update_of_ne h10, Function.update_of_ne h6, Function.update_of_ne h9]
              exact hregs r h6 h7' h8' h9 h10 h11 h12 h14' h15',
            hpres, fun q hq => by simp only [oneXP, oneZP, hkeep_succ]; exact hxz q hq⟩)
  rcases hsf with ⟨ho, _, _, h15, h14, hregs, hpres, hxz⟩
  have htake_full : G.terms.take G.terms.length = G.terms := List.take_length
  have hcp_full : constP G.terms.length = constKeep := by simp [constP, keepPref, keep, constKeep, htake_full]
  have hox_full : ∀ q, oneXP G.terms.length q = oneXKeep q := fun q => by simp [oneXP, keepPref, keep, oneXKeep, htake_full]
  have hoz_full : ∀ q, oneZP G.terms.length q = oneZKeep q := fun q => by simp [oneZP, keepPref, keep, oneZKeep, htake_full]
  have hsp_full : spNatP G.terms.length = splitConstNat := by simp [spNatP, splitPref, toSplit, splitConstNat, htake_full]
  rw [hcp_full] at h15; rw [hsp_full] at h14
  refine ⟨sf, (hs0.seq (hs1.seq (hloop.seq (BImp.Run.skip sf V M)))).mono ?_ le_rfl le_rfl,
    ho, h15, h14, hregs, hpres, fun q hq => by rw [← hox_full, ← hoz_full]; exact hxz q hq⟩
  simp only [RExpr.steps]
  have hmul : G.terms.length * (40 * logRad + 300 + 8) ≤ G.terms.length * (40 * logRad + 350) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- Passes E & F of Stage 5: emit `oneLocalX` (`isZ = false`) or `oneLocalZ` (`isZ = true`). -/
def pauli2EmitOneLocalBImp (isZ : Bool) : BImp :=
  bSeq [
    .forLoop 7 8 (.reg 2) (bSeq [
      .assign 9 (.load (.add (.add (.reg 0) (if isZ then .mul (.const 2) (.reg 2) else .reg 2)) (.reg 7))),
      encZScaleBImp 1 9 9,
      pushOut (.reg 9)
    ]),
    .assign 6 (.load (.sub (.reg 13) (.const 1))),
    .assign 9 (if isZ then .mul (.const 2) (.mul (.mul (.reg 4) (.reg 4)) (.mul (.reg 5) (.reg 5))) else .const 0),
    (if isZ then encZNegBImp 9 9 else .skip),
    .forLoop 7 8 (.reg 6) (pushOut (.reg 9))
  ]

lemma pauli2EmitOneLocalBImp_ok (isZ : Bool) : (pauli2EmitOneLocalBImp isZ).ok = true := by
  cases isZ <;> simp [pauli2EmitOneLocalBImp, bSeq, encZScaleBImp_ok, encZScaleBImp_writesReg,
    encZNegBImp_ok, pushOut, BImp.ok, RExpr.depth, BImp.writesReg]

lemma pauli2EmitOneLocalBImp_run (isZ : Bool)
    {st : ImpState} {len N M_sp K_sc P s outBase V M : ℕ} {vals : ℕ → ℤ} {acc : List ℕ}
    (hr0 : st.regs 0 = len) (hr1 : st.regs 1 = K_sc) (hr2 : st.regs 2 = N)
    (hr4 : st.regs 4 = P) (hr5 : st.regs 5 = s)
    (hr13 : st.regs 13 = outBase) (hr14 : st.regs 14 = acc.length)
    (houtBase : len + 3 * N + 1 ≤ outBase) (hP1 : 1 ≤ P) (hs1 : 1 ≤ s)
    (hmem_M : memRead st.mem (outBase - 1) = M_sp)
    (hmem_vals : ∀ q < N, memRead st.mem (len + (if isZ then 2 * N else N) + q) = encZ (vals q))
    (hmem_out : ∀ j (hj : j < acc.length), memRead st.mem (outBase + j) = acc[j])
    (hV_sc : ∀ q < N, 2 * (K_sc * (vals q).natAbs) + 4 ≤ V ∧ 2 * (vals q).natAbs + 4 ≤ V)
    (hV_h0 : 2 * P * P * s * s + 4 ≤ V)
    (hV_b : max (outBase + acc.length + N + M_sp + 4) (max (len + 3 * N + 4) (max (K_sc + 4) 100)) ≤ V)
    (hM : outBase + acc.length + N + M_sp ≤ M) :
    let origFlat := (List.range N).map fun q => encZ ((K_sc : ℤ) * vals q)
    let medFlat := List.replicate M_sp (if isZ then encZ (-((P * P * s * s : ℕ) : ℤ)) else 0)
    ∃ sf : ImpState,
      (pauli2EmitOneLocalBImp isZ).Run st sf ((N + M_sp) * 80 + 100) V M ∧
      sf.out = st.out ∧
      sf.regs 14 = (acc ++ origFlat ++ medFlat).length ∧
      (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 14 → sf.regs r = st.regs r) ∧
      (∀ j < outBase, memRead sf.mem j = memRead st.mem j) ∧
      (∀ j (hj : j < (acc ++ origFlat ++ medFlat).length), memRead sf.mem (outBase + j) = (acc ++ origFlat ++ medFlat)[j]) := by
  intro origFlat medFlat
  have hP2s2_eq : P * P * (s * s) = P * P * s * s := by ring
  have h2P2s2_eq : 2 * (P * P * (s * s)) = 2 * P * P * s * s := by ring
  have hP2s2_le : P * P * (s * s) ≤ V := by omega
  have hP2_le : P * P ≤ V := le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hs1)) hP2s2_le
  have hs2_le : s * s ≤ V := le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hP1 hP1)) hP2s2_le
  have hP_le : P ≤ V := le_trans (Nat.le_mul_self P) hP2_le
  have hs_le : s ≤ V := le_trans (Nat.le_mul_self s) hs2_le
  -- Loop 1: emit `origFlat`
  let origP (m : ℕ) := (List.range m).map fun q => encZ ((K_sc : ℤ) * vals q)
  let Inv1 : ℕ → ImpState → Prop := fun m s0 =>
    s0.out = st.out ∧ s0.regs 7 = m ∧ s0.regs 8 = N ∧
    s0.regs 14 = (acc ++ origP m).length ∧
    (∀ r, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 14 → s0.regs r = st.regs r) ∧
    (∀ j < outBase, memRead s0.mem j = memRead st.mem j) ∧
    (∀ j (hj : j < (acc ++ origP m).length), memRead s0.mem (outBase + j) = (acc ++ origP m)[j])
  unfold pauli2EmitOneLocalBImp
  obtain ⟨u1, hu1, hloop1⟩ := BImp.Run.forLoop (i := 7) (limReg := 8) (lim := .reg 2)
    (body := bSeq [
      .assign 9 (.load (.add (.add (.reg 0) (if isZ then .mul (.const 2) (.reg 2) else .reg 2)) (.reg 7))),
      encZScaleBImp 1 9 9,
      pushOut (.reg 9)])
    (s := st) (N := N) (K := 65) (V := V) (M := M) Inv1
    (by simp [RExpr.eval, hr2]) (by simp [RExpr.maxVal, hr2]; omega) (by omega)
    (by refine ⟨rfl, by simp [ImpState.setReg], by simp [ImpState.setReg],
          by simp [ImpState.setReg, origP, hr14],
          (fun r h7 h8 _ _ => by simp [ImpState.setReg, Function.update_of_ne h7, Function.update_of_ne h8]),
          (fun _ _ => rfl),
          (fun j hj => by simpa [origP] using hmem_out j (by simpa [origP] using hj))⟩)
    (fun q hq s0 hinv => by
      rcases hinv with ⟨ho, h7, h8, h14, hregs, hlo, hmo⟩
      have h0 : s0.regs 0 = len := by rw [hregs 0 (by decide) (by decide) (by decide) (by decide), hr0]
      have h1 : s0.regs 1 = K_sc := by rw [hregs 1 (by decide) (by decide) (by decide) (by decide), hr1]
      have h2 : s0.regs 2 = N := by rw [hregs 2 (by decide) (by decide) (by decide) (by decide), hr2]
      have h13 : s0.regs 13 = outBase := by rw [hregs 13 (by decide) (by decide) (by decide) (by decide), hr13]
      have haddr_lt : len + (if isZ then 2 * N else N) + q < outBase := by cases isZ <;> simp <;> omega
      have hld : memRead s0.mem (len + (if isZ then 2 * N else N) + q) = encZ (vals q) := by
        rw [hlo _ haddr_lt]; exact hmem_vals q hq
      have hv_bd := hV_sc q hq
      have hv_enc_le : encZ (vals q) ≤ 2 * (vals q).natAbs + 1 := by unfold encZ; split_ifs <;> omega
      have hv_div : encZ (vals q) / 2 = (vals q).natAbs := by unfold encZ; split_ifs <;> omega
      let s1 := s0.setReg 9 (encZ (vals q))
      have hs1 := BImp.Run.assign (dst := 9)
        (e := .load (.add (.add (.reg 0) (if isZ then .mul (.const 2) (.reg 2) else .reg 2)) (.reg 7)))
        (s := s0) (v := encZ (vals q)) (V := V) (M := M)
        (by cases isZ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hld ⊢ <;> simp only [RExpr.eval, h0, h2, h7, hld])
        (by cases isZ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hld ⊢ <;> simp only [RExpr.maxVal, RExpr.eval, h0, h2, h7, hld, max_le_iff] <;> omega)
      let s2 := s1.setReg 9 (encZ ((K_sc : ℤ) * vals q))
      have hs2 : (encZScaleBImp 1 9 9).Run s1 s2 30 V M := by
        have heq : encZScaleNat K_sc (encZ (vals q)) = encZ ((K_sc : ℤ) * vals q) := by rw [encZScaleNat_eq_encZ, decZ_encZ]
        rw [show s2 = s1.setReg 9 (encZScaleNat K_sc (encZ (vals q))) by rw [heq]]
        exact encZScaleBImp_run (by simp [s1, ImpState.setReg, h1]) (by simp [s1, ImpState.setReg]) (by rw [hv_div]; omega)
      have hsc_le : encZ ((K_sc : ℤ) * vals q) ≤ V := by
        have h1' : encZ ((K_sc : ℤ) * vals q) ≤ 2 * ((K_sc : ℤ) * vals q).natAbs + 1 := by unfold encZ; split_ifs <;> omega
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h1'; omega
      have hlen_p : (acc ++ origP q).length = acc.length + q := by simp [origP]
      have hpush := pushOut_run (e := .reg 9) (s := s2) (base := outBase) (len := (acc ++ origP q).length)
        (val := encZ ((K_sc : ℤ) * vals q)) (V := V) (M := M)
        (by simp [s2, s1, ImpState.setReg, h13]) (by simp [s2, s1, ImpState.setReg, h14])
        (by simp [RExpr.eval, s2, ImpState.setReg]) (by simp [RExpr.maxVal, s2, ImpState.setReg]; exact hsc_le)
        (by rw [hlen_p]; omega) (by rw [hlen_p]; omega)
      let s3 := ({ s2 with mem := memWrite s2.mem (outBase + (acc ++ origP q).length) (encZ ((K_sc : ℤ) * vals q)) }).setReg 14 ((acc ++ origP q).length + 1)
      have horig_succ : acc ++ origP (q + 1) = (acc ++ origP q) ++ [encZ ((K_sc : ℤ) * vals q)] := by
        simp [origP, List.range_succ, List.append_assoc]
      refine ⟨s3, (hs1.seq (hs2.seq (hpush.seq (BImp.Run.skip s3 V M)))).mono (by cases isZ <;> simp only [Bool.false_eq_true, ↓reduceIte, RExpr.steps] <;> omega) le_rfl le_rfl, ?_⟩
      refine ⟨ho, by simp [s3, s2, s1, ImpState.setReg], by simp [s3, s2, s1, ImpState.setReg, h8],
        by simp [s3, ImpState.setReg, horig_succ]; omega,
        fun r h7' h8' h9' h14' => by
          simp only [s3, s2, s1, ImpState.setReg, Function.update_of_ne h7', Function.update_of_ne h14', Function.update_of_ne h9']
          exact hregs r h7' h8' h9' h14',
        fun j hj => by dsimp only [s3, s2, s1, ImpState.setReg]; rw [memRead_memWrite_ne _ (by omega)]; exact hlo j hj,
        fun j hj => by
          dsimp only [s3, s2, s1, ImpState.setReg]
          simp only [horig_succ] at hj ⊢
          by_cases hlt : j < (acc ++ origP q).length
          · rw [memRead_memWrite_ne _ (by omega), List.getElem_append_left hlt]; exact hmo j hlt
          · have heq : j = (acc ++ origP q).length := by simp only [List.length_append, List.length_singleton] at hj hlt ⊢; omega
            subst heq; rw [memRead_memWrite_self, List.getElem_append_right le_rfl]; simp⟩)
  rcases hu1 with ⟨ho1, _, _, h14_1, hregs1, hlo1, hmo1⟩
  -- Setup `r6 = M_sp`, `r9 = medVal`
  have hu1_r4 : u1.regs 4 = P := by rw [hregs1 4 (by decide) (by decide) (by decide) (by decide), hr4]
  have hu1_r5 : u1.regs 5 = s := by rw [hregs1 5 (by decide) (by decide) (by decide) (by decide), hr5]
  have hu1_r13 : u1.regs 13 = outBase := by rw [hregs1 13 (by decide) (by decide) (by decide) (by decide), hr13]
  have hldM : memRead u1.mem (outBase - 1) = M_sp := by rw [hlo1 (outBase - 1) (by omega)]; exact hmem_M
  let t1 := u1.setReg 6 M_sp
  have ht1 := BImp.Run.assign (dst := 6) (e := .load (.sub (.reg 13) (.const 1))) (s := u1) (v := M_sp) (V := V) (M := M)
    (by simp [RExpr.eval, hu1_r13, hldM])
    (by simp only [RExpr.maxVal, RExpr.eval, hu1_r13, hldM, max_le_iff]; omega)
  set medVal : ℕ := if isZ then encZ (-((P * P * s * s : ℕ) : ℤ)) else 0
  have hmedVal_le : medVal ≤ V := by
    dsimp only [medVal]; cases isZ
    · simp
    · simp only [↓reduceIte]; unfold encZ; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> omega
  let t2 := t1.setReg 9 medVal
  -- Loop 2: emit `M_sp` copies of `medVal`
  let Inv2 : ℕ → ImpState → Prop := fun m s0 =>
    s0.out = st.out ∧ s0.regs 7 = m ∧ s0.regs 8 = M_sp ∧
    s0.regs 14 = (acc ++ origFlat ++ List.replicate m medVal).length ∧
    (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 14 → s0.regs r = st.regs r) ∧
    s0.regs 9 = medVal ∧
    (∀ j < outBase, memRead s0.mem j = memRead st.mem j) ∧
    (∀ j (hj : j < (acc ++ origFlat ++ List.replicate m medVal).length),
      memRead s0.mem (outBase + j) = (acc ++ origFlat ++ List.replicate m medVal)[j])
  obtain ⟨sf, hsf, hloop2⟩ := BImp.Run.forLoop (i := 7) (limReg := 8) (lim := .reg 6)
    (body := pushOut (.reg 9)) (s := t2) (N := M_sp) (K := 12) (V := V) (M := M) Inv2
    (by simp [RExpr.eval, t2, t1, ImpState.setReg]) (by simp [RExpr.maxVal, t2, t1, ImpState.setReg]; omega) (by omega)
    (by refine ⟨ho1, by simp [ImpState.setReg], by simp [ImpState.setReg],
          by simp only [t2, t1, ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 7),
               Function.update_of_ne (by decide : (14 : Fin 16) ≠ 8), Function.update_of_ne (by decide : (14 : Fin 16) ≠ 9),
               Function.update_of_ne (by decide : (14 : Fin 16) ≠ 6), List.replicate_zero, List.append_nil]; exact h14_1,
          (fun r h6 h7 h8 h9 h14 => by simp [t2, t1, ImpState.setReg, Function.update_of_ne h6, Function.update_of_ne h7, Function.update_of_ne h8, Function.update_of_ne h9]; exact hregs1 r h7 h8 h9 h14),
          by simp [t2, ImpState.setReg], hlo1,
          (fun j hj => by simp only [List.replicate_zero, List.append_nil] at hj ⊢; exact hmo1 j hj)⟩)
    (fun m hm s0 hinv => by
      rcases hinv with ⟨ho, h7, h8, h14, hregs, hr9, hlo, hmo⟩
      have h13 : s0.regs 13 = outBase := by rw [hregs 13 (by decide) (by decide) (by decide) (by decide) (by decide), hr13]
      have hlen_cur : (acc ++ origFlat ++ List.replicate m medVal).length = acc.length + N + m := by simp [origFlat]; omega
      have hpush := pushOut_run (e := .reg 9) (s := s0) (base := outBase)
        (len := (acc ++ origFlat ++ List.replicate m medVal).length) (val := medVal) (V := V) (M := M)
        h13 h14 (by simp [RExpr.eval, hr9]) (by simp [RExpr.maxVal, hr9]; exact hmedVal_le)
        (by rw [hlen_cur]; omega) (by rw [hlen_cur]; omega)
      let s1 := ({ s0 with mem := memWrite s0.mem (outBase + (acc ++ origFlat ++ List.replicate m medVal).length) medVal }).setReg 14 ((acc ++ origFlat ++ List.replicate m medVal).length + 1)
      have hrep_succ : acc ++ origFlat ++ List.replicate (m + 1) medVal =
          (acc ++ origFlat ++ List.replicate m medVal) ++ [medVal] := by
        simp only [List.replicate_succ', List.append_assoc]
      refine ⟨s1, hpush.mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, ?_⟩
      refine ⟨ho, by simp [s1, ImpState.setReg], by simp [s1, ImpState.setReg, h8],
        by simp [s1, ImpState.setReg, hrep_succ]; omega,
        fun r h6 h7' h8' h9' h14' => by
          simp only [s1, ImpState.setReg, Function.update_of_ne h7', Function.update_of_ne h14']
          exact hregs r h6 h7' h8' h9' h14',
        by simp [s1, ImpState.setReg, hr9],
        fun j hj => by dsimp only [s1, ImpState.setReg]; rw [memRead_memWrite_ne _ (by omega)]; exact hlo j hj,
        fun j hj => by
          dsimp only [s1, ImpState.setReg]
          simp only [hrep_succ] at hj ⊢
          by_cases hlt : j < (acc ++ origFlat ++ List.replicate m medVal).length
          · rw [memRead_memWrite_ne _ (by omega), List.getElem_append_left hlt]; exact hmo j hlt
          · have heq : j = (acc ++ origFlat ++ List.replicate m medVal).length := by simp only [List.length_append, List.length_singleton] at hj hlt ⊢; omega
            subst heq; rw [memRead_memWrite_self, List.getElem_append_right le_rfl]; simp⟩)
  rcases hsf with ⟨ho, _, _, h14, hregs, _, hlo, hmo⟩
  have hchain' : (pauli2EmitOneLocalBImp isZ).Run st sf ((N + M_sp) * 80 + 100) V M := by
    unfold pauli2EmitOneLocalBImp
    cases isZ
    · simp only [Bool.false_eq_true, ↓reduceIte] at hloop1 hloop2 ⊢
      have ha := BImp.Run.assign (dst := 9) (e := .const 0) (s := t1) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
      exact (hloop1.seq (ht1.seq (ha.seq ((BImp.Run.skip t2 V M).seq (hloop2.seq (BImp.Run.skip sf V M)))))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl
    · simp only [↓reduceIte] at hloop1 hloop2 ⊢
      have ht1_r4 : t1.regs 4 = P := by simp [t1, ImpState.setReg, hu1_r4]
      have ht1_r5 : t1.regs 5 = s := by simp [t1, ImpState.setReg, hu1_r5]
      let t1b := t1.setReg 9 (2 * (P * P * s * s))
      have ha := BImp.Run.assign (dst := 9) (e := .mul (.const 2) (.mul (.mul (.reg 4) (.reg 4)) (.mul (.reg 5) (.reg 5))))
        (s := t1) (v := 2 * (P * P * s * s)) (V := V) (M := M)
        (by simp only [RExpr.eval, ht1_r4, ht1_r5, hP2s2_eq])
        (by simp only [RExpr.maxVal, RExpr.eval, ht1_r4, ht1_r5, max_le_iff]; omega)
      have hb : (encZNegBImp 9 9).Run t1b t2 20 V M := by
        have heq : encZNegNat (2 * (P * P * s * s)) = medVal := by
          dsimp only [medVal]; simp only [↓reduceIte]
          rw [show 2 * (P * P * s * s) = encZ ((P * P * s * s : ℕ) : ℤ) from (encZ_ofNat _).symm, encZNegNat_encZ]
        rw [show t2 = t1b.setReg 9 (encZNegNat (2 * (P * P * s * s))) by simp [t2, t1b, ImpState.setReg, heq]]
        exact encZNegBImp_run (by simp [t1b, ImpState.setReg]) (by omega)
      exact (hloop1.seq (ht1.seq (ha.seq (hb.seq (hloop2.seq (BImp.Run.skip sf V M)))))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl
  exact ⟨sf, hchain', ho, h14, hregs, hlo, hmo⟩

/-- Pass G of Stage 5: emit `twoLocal` (2 edges × 5 words = 10 words per split term). -/
def pauli2TwoLocalPassBImp : BImp :=
  bSeq [
    .assign 15 (.const 0),
    .forLoop 7 8 (.reg 3) (bSeq [
      .assign 9 (.add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 7)))),
      .ifNz (.lt (.const 1) (.load (.add (.reg 9) (.const 1)))) (bSeq [
        .assign 6 (.mul (.div (.load (.reg 9)) (.const 2)) (.mul (.reg 4) (.reg 4))),
        .sqrt 6 10 11 12,
        .assign 11 (.mul (.const 2) (.mul (.mul (.reg 5) (.reg 4)) (.reg 10))),
        .assign 6 (.load (.reg 9)),
        signAdjustR11ToR12 false,
        .assign 6 (.load (.add (.reg 9) (.const 2))),
        .assign 10 (.lt (.const 0) (.load (.add (.reg 9) (.const 3)))),
        pushOutList [.reg 6, .add (.reg 2) (.reg 15), .reg 10, .const 1, .reg 11],
        .assign 6 (.load (.add (.reg 9) (.const 4))),
        .assign 10 (.lt (.const 0) (.load (.add (.reg 9) (.const 5)))),
        pushOutList [.reg 6, .add (.reg 2) (.reg 15), .reg 10, .const 1, .reg 12],
        .assign 15 (.add (.reg 15) (.const 1))
      ]) .skip
    ])
  ]

lemma pauli2TwoLocalPassBImp_ok : pauli2TwoLocalPassBImp.ok = true := by
  simp [pauli2TwoLocalPassBImp, bSeq, signAdjustR11ToR12_ok, signAdjustR11ToR12_writesReg,
    pushOutList, pushOut, BImp.ok, RExpr.depth, BImp.writesReg]

set_option maxHeartbeats 800000 in
lemma pauli2TwoLocalPassBImp_run {xs : List ℕ} {G : GridPauliInt} {st : ImpState} {P s outBase logRad V M : ℕ} {acc : List ℕ}
    (hG : natListToGridPauliInt? xs = some G)
    (hr2 : st.regs 2 = G.N) (hr3 : st.regs 3 = G.terms.length)
    (hr4 : st.regs 4 = P) (hr5 : st.regs 5 = s)
    (hr13 : st.regs 13 = outBase) (hr14 : st.regs 14 = acc.length)
    (hxs_out : xs.length ≤ outBase) (hP1 : 1 ≤ P) (hs1 : 1 ≤ s)
    (hmem_in : ∀ idx (hidx : idx < xs.length), memRead st.mem idx = xs[idx])
    (hmem_out : ∀ j (hj : j < acc.length), memRead st.mem (outBase + j) = acc[j])
    (hxsV : ∀ x ∈ xs, x + 4 ≤ V)
    (hlog : ∀ x ∈ xs, Nat.log 2 ((x / 2) * P * P + 1) ≤ logRad)
    (hV_rad : ∀ x ∈ xs, ((x / 2) * P * P + 1) ^ 2 + 2 ≤ V)
    (hV_h0 : 2 * P * P * s * s + 4 ≤ V)
    (hV_vm : ∀ x ∈ xs, 2 * s * P * Nat.sqrt ((x / 2) * P * P) + 4 ≤ V)
    (hV_b : max (outBase + acc.length + 10 * G.terms.length + 20) (max (G.N + G.terms.length + 4) (max (xs.length + 14) 200)) ≤ V)
    (hM : outBase + acc.length + 10 * G.terms.length ≤ M) :
    let toSplit := G.terms.filter fun t => decide (1 < t.ops.length)
    let twoFlat : List ℕ := ((List.range toSplit.length).flatMap fun i =>
      let t := toSplit[i]?.getD ⟨0, []⟩
      let cAbs := t.coeff.natAbs
      let sgn : ℤ := if 0 ≤ t.coeff then 1 else -1
      let a := Nat.sqrt (cAbs * P * P)
      let vmC : ℤ := (s * P * a : ℕ)
      let qp0 := t.ops[0]?.getD (0, false)
      let qp1 := t.ops[1]?.getD (0, false)
      [ (qp0.1, G.N + i, qp0.2, true, vmC),
        (qp1.1, G.N + i, qp1.2, true, -(sgn * vmC)) ]).flatMap fun e =>
      [e.1, e.2.1, if e.2.2.1 then 1 else 0, if e.2.2.2.1 then 1 else 0, encZ e.2.2.2.2]
    ∃ sf : ImpState,
      pauli2TwoLocalPassBImp.Run st sf (G.terms.length * (40 * logRad + 350) + 40) V M ∧
      sf.out = st.out ∧
      sf.regs 14 = (acc ++ twoFlat).length ∧
      (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → sf.regs r = st.regs r) ∧
      (∀ j < outBase, memRead sf.mem j = memRead st.mem j) ∧
      (∀ j (hj : j < (acc ++ twoFlat).length), memRead sf.mem (outBase + j) = (acc ++ twoFlat)[j]) := by
  intro toSplit twoFlat
  obtain ⟨hlen_xs, _, _, _, _, hterm_get⟩ := natListToGridPauliInt?_some_props hG
  let edgeEnc : (ℕ × ℕ × Bool × Bool × ℤ) → List ℕ := fun e =>
    [e.1, e.2.1, if e.2.2.1 then 1 else 0, if e.2.2.2.1 then 1 else 0, encZ e.2.2.2.2]
  let oneEdges (i : ℕ) (t : PauliXZTermInt) : List (ℕ × ℕ × Bool × Bool × ℤ) :=
    let cAbs := t.coeff.natAbs
    let sgn : ℤ := if 0 ≤ t.coeff then 1 else -1
    let a := Nat.sqrt (cAbs * P * P)
    let vmC : ℤ := (s * P * a : ℕ)
    let qp0 := t.ops[0]?.getD (0, false)
    let qp1 := t.ops[1]?.getD (0, false)
    [ (qp0.1, G.N + i, qp0.2, true, vmC),
      (qp1.1, G.N + i, qp1.2, true, -(sgn * vmC)) ]
  let toSplitP (m : ℕ) := (G.terms.take m).filter fun t => decide (1 < t.ops.length)
  let twoP (m : ℕ) : List ℕ := ((List.range (toSplitP m).length).flatMap fun i =>
    oneEdges i ((toSplitP m)[i]?.getD ⟨0, []⟩)).flatMap edgeEnc
  have htwoP_len : ∀ m, (twoP m).length = 10 * (toSplitP m).length := fun m => by
    have h1 : ∀ l : List (ℕ × ℕ × Bool × Bool × ℤ), (l.flatMap edgeEnc).length = 5 * l.length := fun l => by
      induction l with | nil => simp | cons _ tl ih => rw [List.flatMap_cons, List.length_append, ih]; simp [edgeEnc]; omega
    have h2 : ∀ n (f : ℕ → List (ℕ × ℕ × Bool × Bool × ℤ)), (∀ i, (f i).length = 2) → ((List.range n).flatMap f).length = 2 * n := fun n f hf => by
      induction n with | zero => simp | succ n ih => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih, hf n]; omega
    dsimp only [twoP]; rw [h1, h2 _ _ (fun _ => rfl)]; omega
  have hP2s2_eq : P * P * (s * s) = P * P * s * s := by ring
  have hP2s2_le : P * P * (s * s) ≤ V := by have h2 : P * P * (s * s) ≤ 2 * P * P * s * s := (by nlinarith only [hP2s2_eq]); omega
  have hP2_le : P * P ≤ V := le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hs1)) hP2s2_le
  have hs2_le : s * s ≤ V := le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hP1 hP1)) hP2s2_le
  have hP_le : P ≤ V := le_trans (Nat.le_mul_self P) hP2_le
  have hs_le : s ≤ V := le_trans (Nat.le_mul_self s) hs2_le
  have hmul_sP : s * P ≤ V := by
    have h1 : P * s ≤ (P * P) * (s * s) := Nat.mul_le_mul (Nat.le_mul_self P) (Nat.le_mul_self s)
    have h2 : s * P = P * s := Nat.mul_comm s P; omega
  have henc_neg : ∀ n : ℕ, encZ (-(n : ℤ)) ≤ 2 * n + 1 := fun n => by unfold encZ; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> omega
  let s0 := st.setReg 15 0
  have hs0 := BImp.Run.assign (dst := 15) (e := .const 0) (s := st) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
  let Inv : ℕ → ImpState → Prop := fun m st0 =>
    st0.out = st.out ∧ st0.regs 7 = m ∧ st0.regs 8 = G.terms.length ∧
    st0.regs 14 = (acc ++ twoP m).length ∧ st0.regs 15 = (toSplitP m).length ∧
    (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → st0.regs r = st.regs r) ∧
    (∀ j < outBase, memRead st0.mem j = memRead st.mem j) ∧
    (∀ j (hj : j < (acc ++ twoP m).length), memRead st0.mem (outBase + j) = (acc ++ twoP m)[j])
  unfold pauli2TwoLocalPassBImp
  obtain ⟨sf, hsf, hloop⟩ := BImp.Run.forLoop (i := 7) (limReg := 8) (lim := .reg 3)
    (body := bSeq [
      .assign 9 (.add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 7)))),
      .ifNz (.lt (.const 1) (.load (.add (.reg 9) (.const 1)))) (bSeq [
        .assign 6 (.mul (.div (.load (.reg 9)) (.const 2)) (.mul (.reg 4) (.reg 4))),
        .sqrt 6 10 11 12,
        .assign 11 (.mul (.const 2) (.mul (.mul (.reg 5) (.reg 4)) (.reg 10))),
        .assign 6 (.load (.reg 9)),
        signAdjustR11ToR12 false,
        .assign 6 (.load (.add (.reg 9) (.const 2))),
        .assign 10 (.lt (.const 0) (.load (.add (.reg 9) (.const 3)))),
        pushOutList [.reg 6, .add (.reg 2) (.reg 15), .reg 10, .const 1, .reg 11],
        .assign 6 (.load (.add (.reg 9) (.const 4))),
        .assign 10 (.lt (.const 0) (.load (.add (.reg 9) (.const 5)))),
        pushOutList [.reg 6, .add (.reg 2) (.reg 15), .reg 10, .const 1, .reg 12],
        .assign 15 (.add (.reg 15) (.const 1))
      ]) .skip])
    (s := s0) (N := G.terms.length) (K := 40 * logRad + 300) (V := V) (M := M) Inv
    (by simp [RExpr.eval, s0, ImpState.setReg, hr3]) (by simp [RExpr.maxVal, s0, ImpState.setReg, hr3]; omega) (by omega)
    (by refine ⟨rfl, by simp [ImpState.setReg], by simp [ImpState.setReg],
          by simp [s0, ImpState.setReg, twoP, toSplitP, hr14], by simp [s0, ImpState.setReg, toSplitP],
          (fun r _ h7 h8 _ _ _ _ _ h15 => by simp [s0, ImpState.setReg, Function.update_of_ne h7, Function.update_of_ne h8, Function.update_of_ne h15]),
          (fun _ _ => rfl), (fun j hj => by simpa [s0, twoP, toSplitP] using hmem_out j (by simpa [twoP, toSplitP] using hj))⟩)
    (fun t ht st0 hinv => by
      rcases hinv with ⟨ho, h7, h8, h14, h15, hregs, hlo, hmo⟩
      have h2 : st0.regs 2 = G.N := by rw [hregs 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr2]
      have h4 : st0.regs 4 = P := by rw [hregs 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr4]
      have h5 : st0.regs 5 = s := by rw [hregs 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr5]
      have h13 : st0.regs 13 = outBase := by rw [hregs 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr13]
      set base := 4 + 2 * G.N + 14 * t
      have hbase14 : base + 14 ≤ xs.length := by omega
      have hidx0 : base < xs.length := by omega
      have hidx1 : base + 1 < xs.length := by omega
      set cE := xs[base]'hidx0
      set k := xs[base + 1]'hidx1
      have hcE_get : xs[base]?.getD 0 = cE := by rw [List.getElem?_eq_getElem hidx0]; rfl
      have hk_get : xs[base + 1]?.getD 0 = k := by rw [List.getElem?_eq_getElem hidx1]; rfl
      obtain ⟨hterm_eq, hk6, _⟩ := hterm_get t ht
      have htake_succ : G.terms.take (t + 1) = G.terms.take t ++ [G.terms[t]'ht] := by
        rw [List.take_add_one, List.getElem?_eq_getElem ht]; simp
      have hops_len : (G.terms[t]'ht).ops.length = k := by rw [hterm_eq]; simp [show 4 + 2 * G.N + 14 * t + 1 = base + 1 from rfl, hk_get]
      have hst0_in : ∀ idx (hidx : idx < xs.length), memRead st0.mem idx = xs[idx] := fun idx hidx => by
        rw [hlo idx (by omega)]; exact hmem_in idx hidx
      let st1 := st0.setReg 9 base
      have hst1 := BImp.Run.assign (dst := 9) (e := .add (.const 4) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 14) (.reg 7))))
        (s := st0) (v := base) (V := V) (M := M)
        (by simp [RExpr.eval, h2, h7, base]; omega)
        (by simp only [RExpr.maxVal, RExpr.eval, h2, h7, max_le_iff]; omega)
      have hst1_r9 : st1.regs 9 = base := by simp [st1, ImpState.setReg]
      have hldK : memRead st1.mem (base + 1) = k := hst0_in (base + 1) hidx1
      have hk_V := hxsV k (List.getElem_mem hidx1)
      have hcondV : (RExpr.lt (.const 1) (.load (.add (.reg 9) (.const 1)))).maxVal st1.regs st1.mem ≤ V := by
        simp only [RExpr.maxVal, RExpr.eval, hst1_r9, hldK, max_le_iff]; omega
      by_cases htk : 1 < k
      · have hpref_succ : toSplitP (t + 1) = toSplitP t ++ [G.terms[t]'ht] := by
          dsimp only [toSplitP]; rw [htake_succ, List.filter_append, List.filter_cons, List.filter_nil, hops_len]; simp [htk]
        set i := (toSplitP t).length
        have hi_le : i ≤ t := le_trans (List.length_filter_le (l := G.terms.take t) (p := fun u => decide (1 < u.ops.length))) (List.length_take_le t G.terms)
        have htwo_succ : twoP (t + 1) = twoP t ++ (oneEdges i (G.terms[t]'ht)).flatMap edgeEnc := by
          dsimp only [twoP]; rw [hpref_succ, List.length_append, List.length_singleton, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_append]
          congr 2
          · refine List.flatMap_congr fun j hj => ?_; rw [List.getElem?_append_left (List.mem_range.mp hj)]
          · rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        have hcE_mem : cE ∈ xs := List.getElem_mem hidx0
        have hcE_V := hxsV cE hcE_mem
        set rad := (cE / 2) * (P * P)
        have hrad_eq : rad = (cE / 2) * P * P := by dsimp only [rad]; ring
        set a := Nat.sqrt rad
        have ha_eq : a = Nat.sqrt ((cE / 2) * P * P) := by rw [← hrad_eq]
        have hrad_V : (rad + 1) ^ 2 + 2 ≤ V := by rw [hrad_eq]; exact hV_rad cE hcE_mem
        have hrad_le_V : rad ≤ V := by have h1 : rad ≤ (rad + 1) ^ 2 := (by nlinarith only); omega
        have ha_le : a ≤ V := le_trans (Nat.le_mul_self a) (le_trans (Nat.sqrt_le rad) hrad_le_V)
        have hvm_V : 2 * s * P * a + 4 ≤ V := by rw [ha_eq]; exact hV_vm cE hcE_mem
        have h2vm_eq : 2 * (s * P * a) = 2 * s * P * a := by ring
        have hldC : memRead st1.mem base = cE := hst0_in base hidx0
        have hst1_r4 : st1.regs 4 = P := by simp [st1, ImpState.setReg, h4]
        let st2 := st1.setReg 6 rad
        have hst2 := BImp.Run.assign (dst := 6) (e := .mul (.div (.load (.reg 9)) (.const 2)) (.mul (.reg 4) (.reg 4)))
          (s := st1) (v := rad) (V := V) (M := M)
          (by simp [RExpr.eval, hst1_r9, hst1_r4, hldC, rad])
          (by simp only [RExpr.maxVal, RExpr.eval, hst1_r9, hst1_r4, hldC, max_le_iff]; omega)
        let st3 := ((st2.setReg 10 a).setReg 11 0).setReg 12 0
        have hst3 := BImp.Run.sqrt (x := 6) (lo := 10) (hi := 11) (mid := 12) (s := st2) (v := rad) (V := V) (M := M)
          (by simp [st2, ImpState.setReg]) hrad_V
        have hst3_r4 : st3.regs 4 = P := by simp [st3, st2, ImpState.setReg, hst1_r4]
        have hst3_r5 : st3.regs 5 = s := by simp [st3, st2, st1, ImpState.setReg, h5]
        have hst3_r10 : st3.regs 10 = a := by simp [st3, ImpState.setReg]
        set vmC : ℤ := ((s * P * a : ℕ) : ℤ)
        set sgn : ℤ := if 0 ≤ decZ cE then 1 else -1
        let st4 := st3.setReg 11 (encZ vmC)
        have hst4 := BImp.Run.assign (dst := 11) (e := .mul (.const 2) (.mul (.mul (.reg 5) (.reg 4)) (.reg 10)))
          (s := st3) (v := encZ vmC) (V := V) (M := M)
          (by simp only [RExpr.eval, hst3_r4, hst3_r5, hst3_r10, vmC, encZ_ofNat])
          (by simp only [RExpr.maxVal, RExpr.eval, hst3_r4, hst3_r5, hst3_r10, max_le_iff]; omega)
        have hst4_r9 : st4.regs 9 = base := by simp [st4, st3, st2, ImpState.setReg, hst1_r9]
        have hldC4 : memRead st4.mem base = cE := hldC
        let st5 := st4.setReg 6 cE
        have hst5 := BImp.Run.assign (dst := 6) (e := .load (.reg 9)) (s := st4) (v := cE) (V := V) (M := M)
          (by simp [RExpr.eval, hst4_r9, hldC4])
          (by simp only [RExpr.maxVal, RExpr.eval, hst4_r9, hldC4, max_le_iff]; omega)
        let st6 := st5.setReg 12 (encZ (-(sgn * vmC)))
        have hst6 : (signAdjustR11ToR12 false).Run st5 st6 35 V M := by
          have h := signAdjustR11ToR12_run false (s := st5) (cE := cE) (v := s * P * a) (V := V) (M := M)
            (by simp [st5, ImpState.setReg]) (by simp [st5, st4, ImpState.setReg, vmC]) (by omega)
          simpa [st6, sgn, vmC] using h
        have hidx2 : base + 2 < xs.length := by omega
        have hidx3 : base + 3 < xs.length := by omega
        have hidx4 : base + 4 < xs.length := by omega
        have hidx5 : base + 5 < xs.length := by omega
        set q0 := xs[base + 2]'hidx2; set b0 := xs[base + 3]'hidx3
        set q1 := xs[base + 4]'hidx4; set b1 := xs[base + 5]'hidx5
        have hq0V := hxsV q0 (List.getElem_mem hidx2); have hb0V := hxsV b0 (List.getElem_mem hidx3)
        have hq1V := hxsV q1 (List.getElem_mem hidx4); have hb1V := hxsV b1 (List.getElem_mem hidx5)
        have hst6_r2 : st6.regs 2 = G.N := by simp [st6, st5, st4, st3, st2, st1, ImpState.setReg, h2]
        have hst6_r9 : st6.regs 9 = base := by simp [st6, st5, ImpState.setReg, hst4_r9]
        have hst6_r11 : st6.regs 11 = encZ vmC := by simp [st6, st5, st4, ImpState.setReg]
        have hst6_r12 : st6.regs 12 = encZ (-(sgn * vmC)) := by simp [st6, ImpState.setReg]
        have hst6_r13 : st6.regs 13 = outBase := by simp [st6, st5, st4, st3, st2, st1, ImpState.setReg, h13]
        have hst6_r14 : st6.regs 14 = (acc ++ twoP t).length := by simp [st6, st5, st4, st3, st2, st1, ImpState.setReg, h14]
        have hst6_r15 : st6.regs 15 = i := by simp [st6, st5, st4, st3, st2, st1, ImpState.setReg, h15]
        have hld2 : memRead st6.mem (base + 2) = q0 := hst0_in (base + 2) hidx2
        have hld3 : memRead st6.mem (base + 3) = b0 := hst0_in (base + 3) hidx3
        have hseg10 : ((oneEdges i (G.terms[t]'ht)).flatMap edgeEnc) =
            [q0, G.N + i, if 0 < b0 then 1 else 0, 1, encZ vmC,
             q1, G.N + i, if 0 < b1 then 1 else 0, 1, encZ (-(sgn * vmC))] := by
          have hcoeff : (G.terms[t]'ht).coeff = decZ cE := by rw [hterm_eq]; simp [show 4 + 2 * G.N + 14 * t = base from rfl, hcE_get]
          have hqp0 : (G.terms[t]'ht).ops[0]?.getD (0, false) = (q0, b0 != 0) := by
            rw [hterm_eq]; simp only [show 4 + 2 * G.N + 14 * t + 1 = base + 1 from rfl, hk_get]
            rw [List.getElem?_map, List.getElem?_range (by omega)]
            simp only [Option.map_some, Option.getD_some, mul_zero, add_zero]
            rw [show 4 + 2 * G.N + 14 * t + 2 = base + 2 from rfl, show base + 2 + 1 = base + 3 from rfl,
                List.getElem?_eq_getElem hidx2, List.getElem?_eq_getElem hidx3]; rfl
          have hqp1 : (G.terms[t]'ht).ops[1]?.getD (0, false) = (q1, b1 != 0) := by
            rw [hterm_eq]; simp only [show 4 + 2 * G.N + 14 * t + 1 = base + 1 from rfl, hk_get]
            rw [List.getElem?_map, List.getElem?_range (by omega)]
            simp only [Option.map_some, Option.getD_some, mul_one]
            rw [show 4 + 2 * G.N + 14 * t + 2 + 2 = base + 4 from by omega, show base + 4 + 1 = base + 5 from by omega,
                List.getElem?_eq_getElem hidx4, List.getElem?_eq_getElem hidx5]; rfl
          have hbn : ∀ x : ℕ, (if (x != 0) = true then 1 else 0) = (if 0 < x then 1 else 0) := fun x => by
            by_cases hx : x = 0 <;> simp [hx]
          dsimp only [oneEdges, edgeEnc]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hcoeff, decZ_natAbs, ← ha_eq, hqp0, hqp1, hbn]
          rfl
        have hV_r11 : encZ vmC ≤ V := by dsimp only [vmC]; rw [encZ_ofNat]; omega
        have hV_r12 : encZ (-(sgn * vmC)) ≤ V := by
          dsimp only [sgn, vmC]; split_ifs
          · rw [one_mul]; have := henc_neg (s * P * a); omega
          · rw [neg_mul, one_mul, neg_neg, encZ_ofNat]; omega
        set e0 : List ℕ := [q0, G.N + i, if 0 < b0 then 1 else 0, 1, encZ vmC]
        set e1 : List ℕ := [q1, G.N + i, if 0 < b1 then 1 else 0, 1, encZ (-(sgn * vmC))]
        -- Edge 0: load q0 → r6, (0 < b0) → r10, push 5 words
        let st6a := st6.setReg 6 q0
        have hst6a := BImp.Run.assign (dst := 6) (e := .load (.add (.reg 9) (.const 2))) (s := st6) (v := q0) (V := V) (M := M)
          (by simp [RExpr.eval, hst6_r9, hld2])
          (by simp only [RExpr.maxVal, RExpr.eval, hst6_r9, hld2, max_le_iff]; omega)
        have hst6a_r9 : st6a.regs 9 = base := by simp [st6a, ImpState.setReg, hst6_r9]
        have hld3a : memRead st6a.mem (base + 3) = b0 := hld3
        let st6b := st6a.setReg 10 (if 0 < b0 then 1 else 0)
        have hst6b := BImp.Run.assign (dst := 10) (e := .lt (.const 0) (.load (.add (.reg 9) (.const 3)))) (s := st6a)
          (v := if 0 < b0 then 1 else 0) (V := V) (M := M)
          (by simp [RExpr.eval, hst6a_r9, hld3a])
          (by simp only [RExpr.maxVal, RExpr.eval, hst6a_r9, hld3a, max_le_iff]; omega)
        have hst6b_r2 : st6b.regs 2 = G.N := by simp [st6b, st6a, ImpState.setReg, hst6_r2]
        have hst6b_r6 : st6b.regs 6 = q0 := by simp [st6b, st6a, ImpState.setReg]
        have hst6b_r10 : st6b.regs 10 = if 0 < b0 then 1 else 0 := by simp [st6b, ImpState.setReg]
        have hst6b_r11 : st6b.regs 11 = encZ vmC := by simp [st6b, st6a, ImpState.setReg, hst6_r11]
        have hst6b_r13 : st6b.regs 13 = outBase := by simp [st6b, st6a, ImpState.setReg, hst6_r13]
        have hst6b_r14 : st6b.regs 14 = (acc ++ twoP t).length := by simp [st6b, st6a, ImpState.setReg, hst6_r14]
        have hst6b_r15 : st6b.regs 15 = i := by simp [st6b, st6a, ImpState.setReg, hst6_r15]
        obtain ⟨st6c, hst6c, ho6c, h14_6c, hrg6c, hlo6c, hmo6c⟩ := pushOutList_run_append
          [.reg 6, .add (.reg 2) (.reg 15), .reg 10, .const 1, .reg 11]
          st6b outBase (acc ++ twoP t) e0 V M hst6b_r13 hst6b_r14
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl <;> rfl)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl <;> rfl)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl|rfl|rfl|rfl|rfl
              · simp only [RExpr.maxVal, hst6b_r6]; omega
              · simp only [RExpr.maxVal, RExpr.eval, hst6b_r2, hst6b_r15, max_le_iff]; omega
              · simp only [RExpr.maxVal, hst6b_r10]; split_ifs <;> omega
              · simp [RExpr.maxVal]; omega
              · simp only [RExpr.maxVal, hst6b_r11]; exact hV_r11)
          (by simp only [List.map_cons, List.map_nil, RExpr.eval, hst6b_r6, hst6b_r2, hst6b_r15, hst6b_r10, hst6b_r11, e0])
          (by simp [e0, htwoP_len]; omega) (by simp [e0, htwoP_len]; omega) hmo
        -- Edge 1: load q1 → r6, (0 < b1) → r10, push 5 words
        have hst6c_r9 : st6c.regs 9 = base := by rw [hrg6c 9 (by decide)]; simp [st6b, st6a, ImpState.setReg, hst6_r9]
        have hld4c : memRead st6c.mem (base + 4) = q1 := by rw [hlo6c (base + 4) (by omega)]; exact hst0_in (base + 4) hidx4
        have hld5c : memRead st6c.mem (base + 5) = b1 := by rw [hlo6c (base + 5) (by omega)]; exact hst0_in (base + 5) hidx5
        let st6d := st6c.setReg 6 q1
        have hst6d := BImp.Run.assign (dst := 6) (e := .load (.add (.reg 9) (.const 4))) (s := st6c) (v := q1) (V := V) (M := M)
          (by simp [RExpr.eval, hst6c_r9, hld4c])
          (by simp only [RExpr.maxVal, RExpr.eval, hst6c_r9, hld4c, max_le_iff]; omega)
        have hst6d_r9 : st6d.regs 9 = base := by simp [st6d, ImpState.setReg, hst6c_r9]
        have hld5d : memRead st6d.mem (base + 5) = b1 := hld5c
        let st6e := st6d.setReg 10 (if 0 < b1 then 1 else 0)
        have hst6e := BImp.Run.assign (dst := 10) (e := .lt (.const 0) (.load (.add (.reg 9) (.const 5)))) (s := st6d)
          (v := if 0 < b1 then 1 else 0) (V := V) (M := M)
          (by simp [RExpr.eval, hst6d_r9, hld5d])
          (by simp only [RExpr.maxVal, RExpr.eval, hst6d_r9, hld5d, max_le_iff]; omega)
        have hst6e_r2 : st6e.regs 2 = G.N := by simp [st6e, st6d, ImpState.setReg, hrg6c 2 (by decide), hst6b_r2]
        have hst6e_r6 : st6e.regs 6 = q1 := by simp [st6e, st6d, ImpState.setReg]
        have hst6e_r10 : st6e.regs 10 = if 0 < b1 then 1 else 0 := by simp [st6e, ImpState.setReg]
        have hst6e_r12 : st6e.regs 12 = encZ (-(sgn * vmC)) := by simp [st6e, st6d, ImpState.setReg, hrg6c 12 (by decide), st6b, st6a, hst6_r12]
        have hst6e_r13 : st6e.regs 13 = outBase := by simp [st6e, st6d, ImpState.setReg, hrg6c 13 (by decide), hst6b_r13]
        have hst6e_r14 : st6e.regs 14 = (acc ++ twoP t ++ e0).length := by simp [st6e, st6d, ImpState.setReg, h14_6c]
        have hst6e_r15 : st6e.regs 15 = i := by simp [st6e, st6d, ImpState.setReg, hrg6c 15 (by decide), hst6b_r15]
        obtain ⟨st7, hst7, ho7, h14_7, hrg7, hlo7, hmo7⟩ := pushOutList_run_append
          [.reg 6, .add (.reg 2) (.reg 15), .reg 10, .const 1, .reg 12]
          st6e outBase (acc ++ twoP t ++ e0) e1 V M hst6e_r13 hst6e_r14
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl <;> rfl)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl <;> rfl)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl|rfl|rfl|rfl|rfl
              · simp only [RExpr.maxVal, hst6e_r6]; omega
              · simp only [RExpr.maxVal, RExpr.eval, hst6e_r2, hst6e_r15, max_le_iff]; omega
              · simp only [RExpr.maxVal, hst6e_r10]; split_ifs <;> omega
              · simp [RExpr.maxVal]; omega
              · simp only [RExpr.maxVal, hst6e_r12]; exact hV_r12)
          (by simp only [List.map_cons, List.map_nil, RExpr.eval, hst6e_r6, hst6e_r2, hst6e_r15, hst6e_r10, hst6e_r12, e1])
          (by simp only [List.length_append, List.length_cons, List.length_nil, e0, e1, htwoP_len]; omega)
          (by simp only [List.length_append, List.length_cons, List.length_nil, e0, e1, htwoP_len]; omega) hmo6c
        have hst7_r15 : st7.regs 15 = i := by rw [hrg7 15 (by decide), hst6e_r15]
        let st8 := st7.setReg 15 (i + 1)
        have hst8 := BImp.Run.assign (dst := 15) (e := .add (.reg 15) (.const 1)) (s := st7) (v := i + 1) (V := V) (M := M)
          (by simp [RExpr.eval, hst7_r15]) (by simp only [RExpr.maxVal, RExpr.eval, hst7_r15, max_le_iff]; omega)
        have hif := BImp.Run.ifNz_true (c := .lt (.const 1) (.load (.add (.reg 9) (.const 1)))) (e := .skip)
          (by simp [RExpr.eval, hst1_r9, hldK, htk]) hcondV
          (hst2.seq (hst3.seq (hst4.seq (hst5.seq (hst6.seq (hst6a.seq (hst6b.seq (hst6c.seq (hst6d.seq (hst6e.seq (hst7.seq (hst8.seq (BImp.Run.skip st8 V M)))))))))))))
        have hlog_c := hlog cE hcE_mem
        have happeq : acc ++ twoP t ++ e0 ++ e1 = acc ++ twoP (t + 1) := by
          rw [htwo_succ, hseg10]; simp only [e0, e1, List.append_assoc]; rfl
        refine ⟨st8, (hst1.seq (hif.seq (BImp.Run.skip st8 V M))).mono (by simp only [RExpr.steps, hrad_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) le_rfl le_rfl, ?_⟩
        refine ⟨by change st7.out = st.out; rw [ho7]; change st6c.out = st.out; rw [ho6c]; exact ho,
          by simp [st8, ImpState.setReg],
          by simp only [st8, ImpState.setReg, Function.update_of_ne (by decide : (8 : Fin 16) ≠ 7), Function.update_of_ne (by decide : (8 : Fin 16) ≠ 15)]
             rw [hrg7 8 (by decide)]; simp only [st6e, st6d, ImpState.setReg, Function.update_of_ne (by decide : (8 : Fin 16) ≠ 10), Function.update_of_ne (by decide : (8 : Fin 16) ≠ 6)]
             rw [hrg6c 8 (by decide)]; simp [st6b, st6a, st6, st5, st4, st3, st2, st1, ImpState.setReg, h8],
          by simp only [st8, ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 7), Function.update_of_ne (by decide : (14 : Fin 16) ≠ 15), h14_7, happeq],
          by simp [st8, ImpState.setReg, hpref_succ, i],
          fun r h6 h7' h8' h9 h10 h11 h12 h14' h15' => by
            simp only [st8, ImpState.setReg, Function.update_of_ne h7', Function.update_of_ne h15']
            rw [hrg7 r h14']
            simp only [st6e, st6d, ImpState.setReg, Function.update_of_ne h10, Function.update_of_ne h6]
            rw [hrg6c r h14']
            simp only [st6b, st6a, st6, st5, st4, st3, st2, st1, ImpState.setReg, Function.update_of_ne h12,
              Function.update_of_ne h6, Function.update_of_ne h11, Function.update_of_ne h10, Function.update_of_ne h9]
            exact hregs r h6 h7' h8' h9 h10 h11 h12 h14' h15',
          fun j hj => (hlo7 j hj).trans ((hlo6c j hj).trans (hlo j hj)),
          fun j hj => by
            change memRead st7.mem (outBase + j) = (acc ++ twoP (t + 1))[j]
            have hj' : j < (acc ++ twoP t ++ e0 ++ e1).length := by rwa [happeq]
            have hget : ∀ (l₁ l₂ : List ℕ), l₁ = l₂ → ∀ (m : ℕ) (h1 : m < l₁.length) (h2 : m < l₂.length), l₁[m]'h1 = l₂[m]'h2 := by
              rintro _ _ rfl _ _ _; rfl
            exact (hmo7 j hj').trans (hget _ _ happeq j hj' hj)⟩
      · have hpref_succ : toSplitP (t + 1) = toSplitP t := by
          dsimp only [toSplitP]; rw [htake_succ, List.filter_append, List.filter_cons, List.filter_nil, hops_len]; simp [htk]
        have htwo_succ : twoP (t + 1) = twoP t := by simp only [twoP, hpref_succ]
        have hif := BImp.Run.ifNz_false (c := .lt (.const 1) (.load (.add (.reg 9) (.const 1))))
          (t := bSeq [
            .assign 6 (.mul (.div (.load (.reg 9)) (.const 2)) (.mul (.reg 4) (.reg 4))),
            .sqrt 6 10 11 12,
            .assign 11 (.mul (.const 2) (.mul (.mul (.reg 5) (.reg 4)) (.reg 10))),
            .assign 6 (.load (.reg 9)),
            signAdjustR11ToR12 false,
            .assign 6 (.load (.add (.reg 9) (.const 2))),
            .assign 10 (.lt (.const 0) (.load (.add (.reg 9) (.const 3)))),
            pushOutList [.reg 6, .add (.reg 2) (.reg 15), .reg 10, .const 1, .reg 11],
            .assign 6 (.load (.add (.reg 9) (.const 4))),
            .assign 10 (.lt (.const 0) (.load (.add (.reg 9) (.const 5)))),
            pushOutList [.reg 6, .add (.reg 2) (.reg 15), .reg 10, .const 1, .reg 12],
            .assign 15 (.add (.reg 15) (.const 1))])
          (by simp [RExpr.eval, hst1_r9, hldK, htk]) hcondV (BImp.Run.skip st1 V M)
        refine ⟨st1, (hst1.seq (hif.seq (BImp.Run.skip st1 V M))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, ?_⟩
        refine ⟨ho, by simp [ImpState.setReg], by simp [st1, ImpState.setReg, h8],
          by simp [st1, ImpState.setReg, htwo_succ, h14], by simp [st1, ImpState.setReg, hpref_succ, h15],
          fun r h6 h7' h8' h9 h10 h11 h12 h14' h15' => by
            simp only [st1, ImpState.setReg, Function.update_of_ne h7', Function.update_of_ne h9]
            exact hregs r h6 h7' h8' h9 h10 h11 h12 h14' h15',
          hlo, fun j hj => by simp only [htwo_succ] at hj ⊢; exact hmo j hj⟩)
  rcases hsf with ⟨ho, _, _, h14, _, hregs, hlo, hmo⟩
  have hfull : twoP G.terms.length = twoFlat := by
    dsimp only [twoP, toSplitP, twoFlat, toSplit, oneEdges, edgeEnc]; rw [List.take_length]
  rw [hfull] at h14 hmo
  refine ⟨sf, (hs0.seq (hloop.seq (BImp.Run.skip sf V M))).mono ?_ le_rfl le_rfl, ho, h14, hregs, hlo, hmo⟩
  simp only [RExpr.steps]
  have hmul : G.terms.length * (40 * logRad + 300 + 8) ≤ G.terms.length * (40 * logRad + 350) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- Complete `BImp` program for Stage 5 (`pauli2ToRealXZFlat D`)! -/
def pauli2ToRealXZBImp (D : ℕ) : BImp :=
  bSeq [
    pauliValidateBImp 1,
    .assign 13 (.const 0),
    .assign 14 (.const 0),
    .ifNz (.reg 1) (bSeq [
      .assign 13 (.add (.reg 0) (.add (.mul (.const 3) (.reg 2)) (.const 1))),
      .store (.sub (.reg 13) (.const 1)) (.reg 5),
      .assign 7 (.add (.reg 4) (.add (.reg 3) (.const 1))),
      .assign 4 (.mul (.const 4) (.reg 7)),
      .assign 5 (.mul (.const 2000000) (.mul (.reg 7) (.mul (.reg 7) (.reg 7)))),
      .assign 1 (.mul (.reg 4) (.reg 4)),
      pauli2ZeroOneLocalBImp,
      pauli2AccumPassBImp,
      encZScaleBImp 1 15 15,
      .assign 10 (.mul (.const 2) (.reg 14)),
      encZAddBImp 15 10 15,
      .assign 9 (.load (.const 2)),
      encZScaleBImp 1 9 9,
      .assign 10 (.mul (.const 2) (.reg 1)),
      encZAddBImp 9 10 9,
      .assign 11 (.load (.const 3)),
      encZScaleBImp 1 11 11,
      encZNegBImp 10 10,
      encZAddBImp 11 10 11,
      .assign 6 (.load (.sub (.reg 13) (.const 1))),
      .assign 14 (.const 0),
      pushOutList [
        .add (.reg 2) (.reg 6),
        .mul (.const 2) (.reg 6),
        .reg 15,
        .reg 9,
        .reg 11
      ],
      pauliOrigSitesPassBImp D true,
      pauliMedSitesPassBImp 1 D,
      pauli2EmitOneLocalBImp false,
      pauli2EmitOneLocalBImp true,
      pauli2TwoLocalPassBImp
    ]) .skip
  ]

lemma pauli2ToRealXZBImp_ok (D : ℕ) : (pauli2ToRealXZBImp D).ok = true := by
  simp [pauli2ToRealXZBImp, bSeq, pauliValidateBImp_ok, pauli2ZeroOneLocalBImp_ok,
    pauli2AccumPassBImp_ok, pauliOrigSitesPassBImp_ok, pauliMedSitesPassBImp_ok,
    pauli2EmitOneLocalBImp_ok, pauli2TwoLocalPassBImp_ok,
    encZScaleBImp_ok, encZAddBImp_ok, encZNegBImp_ok,
    pushOutList, pushOut, BImp.ok, RExpr.depth]

set_option maxHeartbeats 1200000 in
/-- **TM2 Polynomial-Time Computability of Stage 5 (`pauli2ToRealXZFlat`)**! -/
theorem pauli2ToRealXZFlat_polyTimeComputable (D : ℕ) :
    PolyTimeComputable (liftNatListFn (pauli2ToRealXZFlat D)) := by
  let pSteps : Polynomial ℕ :=
    Polynomial.C 4000 * Polynomial.X ^ 2 + Polynomial.C 12000 * Polynomial.X + Polynomial.C 4000
  let pBits : Polynomial ℕ :=
    Polynomial.C 81 * Polynomial.X + Polynomial.C (D + 250)
  let pMem : Polynomial ℕ :=
    Polynomial.C 40 * Polynomial.X + Polynomial.C 20
  let valBound : ℕ → ℕ := fun L => (D + 10) * 2 ^ (80 * (L + 1)) * (L + 1) ^ 0 + 100
  refine bimpNatListStage_run_polyTimeComputable (pauli2ToRealXZFlat D)
    (pauli2ToRealXZBImp D) (pauli2ToRealXZBImp_ok D)
    pSteps pBits pMem valBound
    (fun L => by
      dsimp only [valBound]; rw [Nat.pow_zero, mul_one]
      have h1 : 2 ^ (L + 1) ≤ 2 ^ (80 * (L + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 1 * 2 ^ (80 * (L + 1)) ≤ (D + 10) * 2 ^ (80 * (L + 1)) := Nat.mul_le_mul_right _ (by omega)
      omega)
    (fun L => by simp only [pMem, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega)
    (fun L v hv => by
      have h := bitsOfNat_length_le_exp_poly hv
      simp only [pBits, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
    (fun L xs st hlen hlt hr0 hr1 hout hmem _ => ?_)
  have h2pow_mono : ∀ a b, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b h => Nat.pow_le_pow_right (by decide) h
  set V := valBound L
  set M := pMem.eval L
  set W := 2 ^ (80 * (L + 1))
  have hM_eq : M = 40 * L + 20 := by simp [M, pMem]
  have hV_eq : V = (D + 10) * W + 100 := by simp [V, valBound, W]
  have hW_ge1 : 1 ≤ W := Nat.one_le_two_pow
  have h2pow_W : ∀ k, k ≤ 80 * (L + 1) → 2 ^ k ≤ W := fun k hk => h2pow_mono k (80 * (L + 1)) hk
  have hW_le_DW : W ≤ (D + 10) * W := by simpa using Nat.mul_le_mul_right W (show 1 ≤ D + 10 by omega)
  have hW_le_V : W + 100 ≤ V := by omega
  have hD_le_V : D + 2 ≤ V := by
    have : (D + 10) * 1 ≤ (D + 10) * W := Nat.mul_le_mul_left (D + 10) hW_ge1; omega
  clear_value V W M
  have hL_le_2L : L ≤ 2 ^ L := le_of_lt Nat.lt_two_pow_self
  have h2L_le_2L1 : 2 ^ L ≤ 2 ^ (L + 1) := h2pow_mono _ _ (by omega)
  have h2L_le_W : 2 ^ L ≤ W := h2pow_W L (by omega)
  have h1000L_le_W : 1000 * L + 200 ≤ W := by
    have h1 : 1000 * L + 200 ≤ 2048 * 2 ^ L := by
      have := Nat.le_mul_of_pos_right 200 (Nat.one_le_two_pow (n := L)); omega
    have h2 : 2048 * 2 ^ L = 2 ^ (L + 11) := by rw [Nat.pow_add, show 2 ^ 11 = 2048 by decide]; ring
    exact le_trans h1 (le_trans (le_of_eq h2) (h2pow_W _ (by omega)))
  have hV_val_bd : max (1 + 10) ((L + 20) * 2 ^ L + 100) ≤ V := by
    have h1 : (L + 20) * 2 ^ L ≤ 2 ^ (L + 5) * 2 ^ L := Nat.mul_le_mul_right _ (by
      have h32 : 20 ≤ 20 * 2 ^ L := Nat.le_mul_of_pos_right 20 Nat.one_le_two_pow
      have : L + 20 ≤ 32 * 2 ^ L := by omega
      rw [Nat.pow_add, show 2 ^ 5 = 32 by decide]; linarith only [this])
    have h2 : 2 ^ (L + 5) * 2 ^ L = 2 ^ (2 * L + 5) := by rw [← Nat.pow_add]; congr 1; omega
    have h3 : 2 ^ (2 * L + 5) ≤ W := h2pow_W _ (by omega)
    omega
  obtain ⟨s1, hs1_run, hs1_mem, hs1_out, hs1_r0, hmatch⟩ := pauliValidateBImp_run 1 (V := V) (M := M) hlen hlt hr0 hr1 hout hmem hV_val_bd
  have hs1_in : ∀ idx (hidx : idx < xs.length), memRead s1.mem idx = xs[idx] := by rw [hs1_mem]; exact hmem
  cases hG : natListToGridPauliInt? xs with
  | none =>
    rw [hG] at hmatch
    let s2 := s1.setReg 13 0
    let s3 := s2.setReg 14 0
    have hs2 := BImp.Run.assign (dst := 13) (e := .const 0) (s := s1) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
    have hs3 := BImp.Run.assign (dst := 14) (e := .const 0) (s := s2) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
    have hs3_r1 : s3.regs 1 = 0 := by simp [s3, s2, ImpState.setReg, hmatch]
    have hif := BImp.Run.ifNz_false (c := .reg 1)
      (t := bSeq [
        .assign 13 (.add (.reg 0) (.add (.mul (.const 3) (.reg 2)) (.const 1))),
        .store (.sub (.reg 13) (.const 1)) (.reg 5),
        .assign 7 (.add (.reg 4) (.add (.reg 3) (.const 1))),
        .assign 4 (.mul (.const 4) (.reg 7)),
        .assign 5 (.mul (.const 2000000) (.mul (.reg 7) (.mul (.reg 7) (.reg 7)))),
        .assign 1 (.mul (.reg 4) (.reg 4)),
        pauli2ZeroOneLocalBImp, pauli2AccumPassBImp,
        encZScaleBImp 1 15 15, .assign 10 (.mul (.const 2) (.reg 14)), encZAddBImp 15 10 15,
        .assign 9 (.load (.const 2)), encZScaleBImp 1 9 9, .assign 10 (.mul (.const 2) (.reg 1)), encZAddBImp 9 10 9,
        .assign 11 (.load (.const 3)), encZScaleBImp 1 11 11, encZNegBImp 10 10, encZAddBImp 11 10 11,
        .assign 6 (.load (.sub (.reg 13) (.const 1))), .assign 14 (.const 0),
        pushOutList [.add (.reg 2) (.reg 6), .mul (.const 2) (.reg 6), .reg 15, .reg 9, .reg 11],
        pauliOrigSitesPassBImp D true, pauliMedSitesPassBImp 1 D,
        pauli2EmitOneLocalBImp false, pauli2EmitOneLocalBImp true, pauli2TwoLocalPassBImp])
      (by simp [RExpr.eval, hs3_r1]) (by simp [RExpr.maxVal, hs3_r1]) (BImp.Run.skip s3 V M)
    have hfnil : pauli2ToRealXZFlat D xs = [] := by unfold pauli2ToRealXZFlat; rw [hG]
    refine ⟨s3, (hs1_run.seq (hs2.seq (hs3.seq (hif.seq (BImp.Run.skip s3 V M))))).mono ?_ le_rfl le_rfl,
      hs1_out, by simp [s3, ImpState.setReg, hfnil],
      by simp [s3, s2, ImpState.setReg, hfnil], by simp [s3, s2, ImpState.setReg, hfnil],
      by simp [hfnil], fun _ h => by simp [hfnil] at h⟩
    simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, RExpr.steps]; omega
  | some G =>
    rw [hG] at hmatch
    rcases hmatch with ⟨hs1_r1, hs1_r2, hs1_r3, hs1_r4, hs1_r5⟩
    obtain ⟨hlen_xs, hsites_len, halpha_eq, hbeta_eq, _, _⟩ := natListToGridPauliInt?_some_props hG
    set N := G.N
    set T := G.terms.length
    set sumAbs := (G.terms.map fun t => t.coeff.natAbs).sum
    set M_sp := (G.terms.filter fun t => decide (1 < t.ops.length)).length
    set B := sumAbs + T + 1
    set P := 4 * B
    set s := 2000000 * B ^ 3
    set K_sc := P * P
    set outBase := xs.length + 3 * N + 1
    have hNL : N ≤ L := by omega
    have hTL : T ≤ L := by omega
    have hM_le_T : M_sp ≤ T := List.length_filter_le (l := G.terms) (p := fun t => decide (1 < t.ops.length))
    have hsumAbs_le : sumAbs ≤ T * 2 ^ L := by
      have hgen : ∀ l : List PauliXZTermInt, (∀ t ∈ l, t.coeff.natAbs < 2 ^ L) → (l.map fun t => t.coeff.natAbs).sum ≤ l.length * 2 ^ L := by
        intro l; induction l with
        | nil => intro _; simp
        | cons hd tl ih =>
          intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          have h1 := h hd (List.mem_cons_self ..); have h2 := ih (fun t ht => h t (List.mem_cons_of_mem _ ht)); omega
      refine hgen G.terms fun t ht => ?_
      rcases List.mem_iff_getElem.mp ht with ⟨idx, hidx, rfl⟩
      have hterm := (natListToGridPauliInt?_some_props hG).2.2.2.2.2 idx hidx
      rw [hterm.1]; dsimp only; rw [decZ_natAbs]
      have hb_lt : 4 + 2 * N + 14 * idx < xs.length := by omega
      rw [List.getElem?_eq_getElem hb_lt]; dsimp only [Option.getD_some]
      have := hlt _ (List.getElem_mem hb_lt); omega
    have hB_le : B ≤ 2 ^ (2 * (L + 1)) := by
      have h1 : T * 2 ^ L ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ (le_trans hTL hL_le_2L)
      have h2 : 2 ^ L * 2 ^ L = 2 ^ (2 * L) := by rw [← Nat.pow_add]; congr 1; omega
      have h4 : 2 ^ (2 * L) + 2 ^ (2 * L) + 2 ^ (2 * L) ≤ 4 * 2 ^ (2 * L) := by omega
      have h5 : 4 * 2 ^ (2 * L) = 2 ^ (2 * (L + 1)) := by
        rw [show 2 * (L + 1) = 2 * L + 2 by omega, Nat.pow_add, show 2 ^ 2 = 4 by decide]; ring
      have hT1 : T + 1 ≤ 2 ^ (2 * L) + 2 ^ (2 * L) := by
        have h2ge1 : 1 ≤ 2 ^ (2 * L) := Nat.one_le_two_pow
        have hT2 : T ≤ 2 ^ (2 * L) := le_trans hTL (le_trans hL_le_2L (h2pow_mono L (2 * L) (by omega))); omega
      omega
    have hB_ge1 : 1 ≤ B := by dsimp only [B]; omega
    have hP_ge4 : 4 ≤ P := by dsimp only [P]; omega
    have hs_ge1 : 1 ≤ s := Nat.mul_pos (by decide) (Nat.pow_pos hB_ge1)
    have hP_le : P ≤ 2 ^ (2 * (L + 1) + 2) := by dsimp only [P]; rw [Nat.pow_add, show 2 ^ 2 = 4 by decide]; omega
    have hB3_le : B ^ 3 ≤ 2 ^ (6 * (L + 1)) := by
      calc B ^ 3 ≤ (2 ^ (2 * (L + 1))) ^ 3 := Nat.pow_le_pow_left hB_le 3
        _ = 2 ^ (6 * (L + 1)) := by rw [← Nat.pow_mul]; congr 1; ring
    have hs_le : s ≤ 2 ^ (6 * (L + 1) + 21) := by
      calc s = 2000000 * B ^ 3 := rfl
        _ ≤ 2 ^ 21 * 2 ^ (6 * (L + 1)) := Nat.mul_le_mul (by decide) hB3_le
        _ = 2 ^ (6 * (L + 1) + 21) := by rw [← Nat.pow_add]; congr 1; omega
    have hP2_le : P * P ≤ 2 ^ (4 * (L + 1) + 4) := by
      calc P * P ≤ 2 ^ (2 * (L + 1) + 2) * 2 ^ (2 * (L + 1) + 2) := Nat.mul_le_mul hP_le hP_le
        _ = 2 ^ (4 * (L + 1) + 4) := by rw [← Nat.pow_add]; congr 1; omega
    have hs2_le : s * s ≤ 2 ^ (12 * (L + 1) + 42) := by
      calc s * s ≤ 2 ^ (6 * (L + 1) + 21) * 2 ^ (6 * (L + 1) + 21) := Nat.mul_le_mul hs_le hs_le
        _ = 2 ^ (12 * (L + 1) + 42) := by rw [← Nat.pow_add]; congr 1; omega
    have h1_le_V : W ≤ V := by omega
    have h2P2s2_le : 2 * P * P * s * s + 4 ≤ V := by
      have h1 : 2 * P * P * s * s = 2 * (P * P) * (s * s) := by ring
      have h2 : 2 * (P * P) * (s * s) ≤ 2 ^ 1 * 2 ^ (4 * (L + 1) + 4) * 2 ^ (12 * (L + 1) + 42) :=
        Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) hP2_le) hs2_le
      have h3 : 2 ^ 1 * 2 ^ (4 * (L + 1) + 4) * 2 ^ (12 * (L + 1) + 42) = 2 ^ (16 * (L + 1) + 47) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have h4 : 2 ^ (16 * (L + 1) + 47) ≤ W := h2pow_W _ (by omega)
      omega
    have hrad_le_all : ∀ x ∈ xs, (x / 2) * P * P + 1 ≤ 2 ^ (5 * (L + 1) + 6) := fun x hx => by
      have hxlt := hlt x hx
      have h1 : (x / 2) * P * P = (x / 2) * (P * P) := by ring
      have h2 : (x / 2) * (P * P) ≤ 2 ^ (L + 1) * 2 ^ (4 * (L + 1) + 4) := Nat.mul_le_mul (by omega) hP2_le
      have h3 : 2 ^ (L + 1) * 2 ^ (4 * (L + 1) + 4) = 2 ^ (5 * (L + 1) + 4) := by rw [← Nat.pow_add]; congr 1; omega
      have h4 : 2 ^ (5 * (L + 1) + 4) + 1 ≤ 2 ^ (5 * (L + 1) + 6) := by
        have hpow : 2 ^ (5 * (L + 1) + 6) = 2 ^ (5 * (L + 1) + 4) * 4 := by
          rw [show 5 * (L + 1) + 6 = (5 * (L + 1) + 4) + 2 by omega, Nat.pow_add, show 2 ^ 2 = 4 by decide]
        have : 1 ≤ 2 ^ (5 * (L + 1) + 4) := Nat.one_le_two_pow; omega
      omega
    have hV_rad_all : ∀ x ∈ xs, ((x / 2) * P * P + 1) ^ 2 + 2 ≤ V := fun x hx => by
      have h1 := Nat.pow_le_pow_left (hrad_le_all x hx) 2
      have h2 : (2 ^ (5 * (L + 1) + 6)) ^ 2 = 2 ^ (10 * (L + 1) + 12) := by rw [← Nat.pow_mul]; congr 1; ring
      have h3 : 2 ^ (10 * (L + 1) + 12) ≤ W := h2pow_W _ (by omega); omega
    have hlog_all : ∀ x ∈ xs, Nat.log 2 ((x / 2) * P * P + 1) ≤ 5 * L + 12 := fun x hx => by
      have h1 := Nat.log_mono_right (b := 2) (hrad_le_all x hx)
      rw [Nat.log_pow (by decide : 1 < 2)] at h1; omega
    have hV_vm_all : ∀ x ∈ xs, 2 * s * P * Nat.sqrt ((x / 2) * P * P) + 4 ≤ V := fun x hx => by
      have hsq : Nat.sqrt ((x / 2) * P * P) ≤ 2 ^ (5 * (L + 1) + 6) :=
        le_trans (Nat.sqrt_le_self _) (le_trans (Nat.le_succ _) (hrad_le_all x hx))
      have h1 : 2 * s * P * Nat.sqrt ((x / 2) * P * P) ≤
          2 ^ 1 * 2 ^ (6 * (L + 1) + 21) * 2 ^ (2 * (L + 1) + 2) * 2 ^ (5 * (L + 1) + 6) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) hs_le) hP_le) hsq
      have h2 : 2 ^ 1 * 2 ^ (6 * (L + 1) + 21) * 2 ^ (2 * (L + 1) + 2) * 2 ^ (5 * (L + 1) + 6) =
          2 ^ (13 * (L + 1) + 30) := by rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have h3 : 2 ^ (13 * (L + 1) + 30) ≤ W := h2pow_W _ (by omega); omega
    have hV_split : T * (P * P * s * s + sumAbs * P * P) + P * P * s * s + 10 ≤ V := by
      have hP2s2 : P * P * s * s ≤ 2 ^ (16 * (L + 1) + 46) := by
        have h1 : P * P * s * s = (P * P) * (s * s) := by ring
        have h2 := Nat.mul_le_mul hP2_le hs2_le
        have h3 : 2 ^ (4 * (L + 1) + 4) * 2 ^ (12 * (L + 1) + 42) = 2 ^ (16 * (L + 1) + 46) := by rw [← Nat.pow_add]; congr 1; omega
        omega
      have hsumP2 : sumAbs * P * P ≤ 2 ^ (16 * (L + 1) + 46) := by
        have h1 : sumAbs * P * P = sumAbs * (P * P) := by ring
        have h2 : sumAbs * (P * P) ≤ 2 ^ (2 * (L + 1)) * 2 ^ (4 * (L + 1) + 4) := Nat.mul_le_mul (by omega) hP2_le
        have h3 : 2 ^ (2 * (L + 1)) * 2 ^ (4 * (L + 1) + 4) = 2 ^ (6 * (L + 1) + 4) := by rw [← Nat.pow_add]; congr 1; omega
        have h4 : 2 ^ (6 * (L + 1) + 4) ≤ 2 ^ (16 * (L + 1) + 46) := h2pow_mono _ _ (by omega); omega
      have h1 : T * (P * P * s * s + sumAbs * P * P) ≤ 2 ^ L * (2 ^ (16 * (L + 1) + 47)) := by
        have hsum2 : P * P * s * s + sumAbs * P * P ≤ 2 ^ (16 * (L + 1) + 47) := by
          have : 2 ^ (16 * (L + 1) + 47) = 2 ^ (16 * (L + 1) + 46) * 2 := by rw [show 16 * (L + 1) + 47 = (16 * (L + 1) + 46) + 1 by omega, Nat.pow_succ]
          omega
        exact Nat.mul_le_mul (le_trans hTL hL_le_2L) hsum2
      have h2 : 2 ^ L * 2 ^ (16 * (L + 1) + 47) = 2 ^ (L + 16 * (L + 1) + 47) := by rw [← Nat.pow_add, add_assoc]
      have h3 : 2 ^ (L + 16 * (L + 1) + 47) + 2 ^ (16 * (L + 1) + 46) + 10 ≤ W + 10 := by
        have ha : 2 ^ (L + 16 * (L + 1) + 47) ≤ 2 ^ (17 * (L + 1) + 47) := h2pow_mono _ _ (by omega)
        have hb : 2 ^ (16 * (L + 1) + 46) ≤ 2 ^ (17 * (L + 1) + 47) := h2pow_mono _ _ (by omega)
        have hc : 2 ^ (17 * (L + 1) + 48) ≤ W := h2pow_W _ (by omega)
        have hd : 2 ^ (17 * (L + 1) + 48) = 2 ^ (17 * (L + 1) + 47) * 2 := by
          rw [show 17 * (L + 1) + 48 = (17 * (L + 1) + 47) + 1 by omega, Nat.pow_succ]
        omega
      omega
    have hV_scD : ∀ x ∈ xs, 2 * ((D + 1) * (x / 2)) + 2 * T + 10 ≤ V ∧ x + 2 ≤ V := fun x hx => by
      have hxlt := hlt x hx
      have h1 : 2 * ((D + 1) * (x / 2)) ≤ (D + 1) * 2 ^ (L + 1) := by
        calc 2 * ((D + 1) * (x / 2)) = (D + 1) * (2 * (x / 2)) := by ring
          _ ≤ (D + 1) * 2 ^ (L + 1) := Nat.mul_le_mul_left _ (by omega)
      have h2 : (D + 1) * 2 ^ (L + 1) ≤ (D + 1) * W := Nat.mul_le_mul_left _ (h2pow_W _ (by omega))
      have h3 : 2 * T + 10 ≤ W := by omega
      have h4 : (D + 1) * W + W ≤ (D + 10) * W := by
        have : (D + 2) * W ≤ (D + 10) * W := Nat.mul_le_mul_right _ (by omega); linarith only [this]
      omega
    have hKsc_le : K_sc ≤ 2 ^ (4 * (L + 1) + 4) := hP2_le
    have hV_scK_gen : ∀ n ≤ sumAbs + 2 ^ L, 2 * (K_sc * n) + 2 * K_sc + 10 ≤ V := fun n hn => by
      have hn2 : n ≤ 2 ^ (2 * (L + 1) + 1) := by
        have h21 : 2 ^ (2 * (L + 1) + 1) = 2 ^ (2 * (L + 1)) * 2 := by rw [Nat.pow_succ]
        have : 2 ^ L ≤ 2 ^ (2 * (L + 1)) := h2pow_mono _ _ (by omega); omega
      have h1 : 2 * (K_sc * n) ≤ 2 ^ 1 * 2 ^ (4 * (L + 1) + 4) * 2 ^ (2 * (L + 1) + 1) := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) hKsc_le) hn2; simpa [mul_assoc] using this
      have h2 : 2 ^ 1 * 2 ^ (4 * (L + 1) + 4) * 2 ^ (2 * (L + 1) + 1) = 2 ^ (6 * (L + 1) + 6) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have h3 : 2 * K_sc ≤ 2 ^ (6 * (L + 1) + 6) := by
        have := Nat.mul_le_mul_left 2 hKsc_le
        have hpow : 2 * 2 ^ (4 * (L + 1) + 4) = 2 ^ (4 * (L + 1) + 5) := by rw [← Nat.pow_succ']
        exact le_trans this (le_trans (le_of_eq hpow) (h2pow_mono _ _ (by omega)))
      have h4 : 2 ^ (6 * (L + 1) + 6) + 2 ^ (6 * (L + 1) + 6) + 10 ≤ W + 10 := by
        have : 2 ^ (6 * (L + 1) + 7) ≤ W := h2pow_W _ (by omega)
        have hpow : 2 ^ (6 * (L + 1) + 7) = 2 ^ (6 * (L + 1) + 6) * 2 := by
          rw [show 6 * (L + 1) + 7 = (6 * (L + 1) + 6) + 1 by omega, Nat.pow_succ]
        omega
      omega
    -- Execute `pauli2ToRealXZBImp D` step by step
    let s2 := s1.setReg 13 0
    let s3 := s2.setReg 14 0
    have hs2 := BImp.Run.assign (dst := 13) (e := .const 0) (s := s1) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
    have hs3 := BImp.Run.assign (dst := 14) (e := .const 0) (s := s2) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
    -- Inside `.ifNz (.reg 1)`: setup
    let t0 := s3.setReg 13 outBase
    let t1 : ImpState := { t0 with mem := memWrite t0.mem (xs.length + 3 * N) M_sp }
    let t2 := t1.setReg 7 B
    let t3 := t2.setReg 4 P
    let t4 := t3.setReg 5 s
    let t5 := t4.setReg 1 K_sc
    have ht0 := BImp.Run.assign (dst := 13) (e := .add (.reg 0) (.add (.mul (.const 3) (.reg 2)) (.const 1)))
      (s := s3) (v := outBase) (V := V) (M := M)
      (by simp [RExpr.eval, s3, s2, ImpState.setReg, hs1_r0, hs1_r2, outBase]; omega)
      (by simp only [RExpr.maxVal, RExpr.eval, s3, s2, ImpState.setReg,
            Function.update_of_ne (by decide : (0 : Fin 16) ≠ 14), Function.update_of_ne (by decide : (0 : Fin 16) ≠ 13),
            Function.update_of_ne (by decide : (2 : Fin 16) ≠ 14), Function.update_of_ne (by decide : (2 : Fin 16) ≠ 13),
            hs1_r0, hs1_r2, max_le_iff]; omega)
    have ht0_r5 : t0.regs 5 = M_sp := by simp [t0, s3, s2, ImpState.setReg, hs1_r5]
    have ht0_r13 : t0.regs 13 = outBase := by simp [t0, ImpState.setReg]
    have ht1 := BImp.Run.store (a := .sub (.reg 13) (.const 1)) (v := .reg 5)
      (s := t0) (idx := xs.length + 3 * N) (val := M_sp) (V := V) (M := M)
      (by simp [RExpr.eval, ht0_r13, outBase]) (by simp [RExpr.eval, ht0_r5])
      (by simp only [RExpr.maxVal, RExpr.eval, ht0_r13, max_le_iff]; omega)
      (by simp only [RExpr.maxVal, ht0_r5]; omega) (by omega)
    have ht1_r3 : t1.regs 3 = T := by simp [t1, t0, s3, s2, ImpState.setReg, hs1_r3]
    have ht1_r4 : t1.regs 4 = sumAbs := by simp [t1, t0, s3, s2, ImpState.setReg, hs1_r4]
    have ht2 := BImp.Run.assign (dst := 7) (e := .add (.reg 4) (.add (.reg 3) (.const 1))) (s := t1) (v := B) (V := V) (M := M)
      (by simp [RExpr.eval, ht1_r3, ht1_r4, B]; omega)
      (by simp only [RExpr.maxVal, RExpr.eval, ht1_r3, ht1_r4, max_le_iff]
          have hB_V : B ≤ V := le_trans hB_le (le_trans (h2pow_W _ (by omega)) h1_le_V); omega)
    have ht2_r7 : t2.regs 7 = B := by simp [t2, ImpState.setReg]
    have ht3 := BImp.Run.assign (dst := 4) (e := .mul (.const 4) (.reg 7)) (s := t2) (v := P) (V := V) (M := M)
      (by simp [RExpr.eval, ht2_r7, P])
      (by simp only [RExpr.maxVal, RExpr.eval, ht2_r7, max_le_iff]
          have hP_V : P ≤ V := le_trans hP_le (le_trans (h2pow_W _ (by omega)) h1_le_V); omega)
    have ht3_r7 : t3.regs 7 = B := by simp [t3, ImpState.setReg, ht2_r7]
    have ht4 := BImp.Run.assign (dst := 5) (e := .mul (.const 2000000) (.mul (.reg 7) (.mul (.reg 7) (.reg 7))))
      (s := t3) (v := s) (V := V) (M := M)
      (by simp only [RExpr.eval, ht3_r7, s]; ring)
      (by simp only [RExpr.maxVal, RExpr.eval, ht3_r7, max_le_iff]
          have hB_V : B ≤ V := le_trans hB_le (le_trans (h2pow_W _ (by omega)) h1_le_V)
          have hB2_V : B * B ≤ V := le_trans (by have := Nat.mul_le_mul hB_le hB_le; rw [← Nat.pow_add] at this; exact this) (le_trans (h2pow_W _ (by omega)) h1_le_V)
          have hB3_V : B * (B * B) ≤ V := le_trans (by rw [show B * (B * B) = B ^ 3 by ring]; exact hB3_le) (le_trans (h2pow_W _ (by omega)) h1_le_V)
          have hs_V : 2000000 * (B * (B * B)) ≤ V := le_trans (by rw [show 2000000 * (B * (B * B)) = s by dsimp only [s]; ring]; exact hs_le) (le_trans (h2pow_W _ (by omega)) h1_le_V)
          have h2m_V : 2000000 ≤ V := le_trans (by decide : 2000000 ≤ 2 ^ 21) (le_trans (h2pow_W _ (by omega)) h1_le_V)
          omega)
    have ht4_r4 : t4.regs 4 = P := by simp [t4, t3, ImpState.setReg]
    have ht5 := BImp.Run.assign (dst := 1) (e := .mul (.reg 4) (.reg 4)) (s := t4) (v := K_sc) (V := V) (M := M)
      (by simp [RExpr.eval, ht4_r4, K_sc])
      (by simp only [RExpr.maxVal, RExpr.eval, ht4_r4, max_le_iff]
          have hP2_V : P * P ≤ V := le_trans hP2_le (le_trans (h2pow_W _ (by omega)) h1_le_V)
          have hP_V : P ≤ V := le_trans (Nat.le_mul_self P) hP2_V; omega)
    -- Pass A: zero `oneX, oneZ`
    obtain ⟨pa, hpa, hoa, hrga, hpresa, hzeroa⟩ := pauli2ZeroOneLocalBImp_run (st := t5) (len := xs.length) (N := N) (V := V) (M := M)
      (by simp only [t5, t4, t3, t2, t1, t0, s3, s2, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hs1_r0])
      (by simp only [t5, t4, t3, t2, t1, t0, s3, s2, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hs1_r2]) (by omega) (by omega)
    have hpa_in : ∀ idx (hidx : idx < xs.length), memRead pa.mem idx = xs[idx] := fun idx hidx => by
      rw [hpresa idx (Or.inl (by omega))]; dsimp only [t5, t4, t3, t2, t1, t0, s3, s2, ImpState.setReg]
      rw [memRead_memWrite_ne _ (by omega)]; exact hs1_in idx hidx
    -- Pass B: accumulate `constKeep`, `splitConstNat`, `oneX`, `oneZ`
    obtain ⟨pb, hpb, hob, hpb_r15, hpb_r14, hrgb, hpresb, hxzb⟩ := pauli2AccumPassBImp_run (V := V) (M := M) hG
      (by rw [hrga 0 (by decide) (by decide)]; simp only [t5, t4, t3, t2, t1, t0, s3, s2, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hs1_r0])
      (by rw [hrga 2 (by decide) (by decide)]; simp only [t5, t4, t3, t2, t1, t0, s3, s2, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hs1_r2]; rfl)
      (by rw [hrga 3 (by decide) (by decide)]; simp only [t5, t4, t3, t2, t1, t0, s3, s2, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hs1_r3]; rfl)
      (by rw [hrga 4 (by decide) (by decide)]; simp only [t5, t4, t3, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_self])
      (by rw [hrga 5 (by decide) (by decide)]; simp only [t5, t4, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_self])
      (by omega) hs_ge1 hpa_in hzeroa hlog_all hV_rad_all
      (fun x hx => ⟨by
          have h1 := hlt x hx
          have h2 : 2 * sumAbs ≤ 2 ^ (2 * (L + 1) + 1) := by
            have hpow : 2 ^ (2 * (L + 1) + 1) = 2 ^ (2 * (L + 1)) * 2 := by rw [Nat.pow_succ]
            omega
          have h3 : 2 ^ (2 * (L + 1) + 1) + 2 ^ L ≤ W := by
            have ha : 2 ^ L ≤ 2 ^ (2 * (L + 1) + 1) := h2pow_mono _ _ (by omega)
            have hb : 2 ^ (2 * (L + 1) + 2) ≤ W := h2pow_W _ (by omega)
            have hpow : 2 ^ (2 * (L + 1) + 2) = 2 ^ (2 * (L + 1) + 1) * 2 := by
              rw [show 2 * (L + 1) + 2 = (2 * (L + 1) + 1) + 1 by omega, Nat.pow_succ]
            omega
          omega, by have := hlt x hx; omega⟩)
      hV_split (by omega) (by omega)
    have hpb_in : ∀ idx (hidx : idx < xs.length), memRead pb.mem idx = xs[idx] := fun idx hidx => by
      rw [hpresb idx (Or.inl (by omega))]; exact hpa_in idx hidx
    have hpb_M : memRead pb.mem (xs.length + 3 * N) = M_sp := by
      rw [hpresb _ (Or.inr le_rfl), hpresa _ (Or.inr le_rfl)]
      dsimp only [t5, t4, t3, t2, t1, t0, s3, s2, ImpState.setReg]; rw [memRead_memWrite_self]
    -- Header arithmetic (`constShift`, `alpha'`, `beta'`, `M`, `r14 := 0`, push 5 header words)
    set keep := G.terms.filter fun t => decide (t.ops.length ≤ 1)
    set toSplit := G.terms.filter fun t => decide (1 < t.ops.length)
    set constKeep : ℤ := (keep.map fun t => if t.ops.length = 0 then t.coeff else 0).sum
    set oneXKeep : ℕ → ℤ := fun q => (keep.map fun t => if t.ops = [(q, true)] then t.coeff else 0).sum
    set oneZKeep : ℕ → ℤ := fun q => (keep.map fun t => if t.ops = [(q, false)] then t.coeff else 0).sum
    set splitConstNat : ℕ := (toSplit.map fun t => P * P * s * s + Nat.sqrt (t.coeff.natAbs * P * P) * Nat.sqrt (t.coeff.natAbs * P * P)).sum
    have hkeep_abs_le : ∀ (f : PauliXZTermInt → ℤ), (∀ u, (f u).natAbs ≤ u.coeff.natAbs) → (keep.map f).sum.natAbs ≤ sumAbs := fun f hf => by
      have h1 : ∀ l : List PauliXZTermInt, (l.map f).sum.natAbs ≤ (l.map fun u => u.coeff.natAbs).sum := by
        intro l; induction l with
        | nil => simp
        | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; have := Int.natAbs_add_le (f hd) (tl.map f).sum; have := hf hd; omega
      have h2 : ∀ (p : PauliXZTermInt → Bool) (l : List PauliXZTermInt), ((l.filter p).map fun u => u.coeff.natAbs).sum ≤ (l.map fun u => u.coeff.natAbs).sum := by
        intro p l; induction l with
        | nil => simp
        | cons hd tl ih => by_cases hp : p hd = true <;> simp [List.filter_cons, hp] <;> omega
      exact le_trans (h1 keep) (h2 _ G.terms)
    have hconstKeep_le : constKeep.natAbs ≤ sumAbs := hkeep_abs_le _ (fun u => by split_ifs <;> simp)
    have hsplitNat_le : 2 * splitConstNat + 2 * (K_sc * sumAbs) + 10 ≤ V := by
      have hsp_bd : splitConstNat ≤ T * (P * P * s * s + sumAbs * P * P) := by
        have hmem_le : ∀ u ∈ toSplit, u.coeff.natAbs ≤ sumAbs := fun u hu =>
          List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨u, (List.mem_filter.mp hu).1, rfl⟩)
        have hgen : ∀ l : List PauliXZTermInt, (∀ u ∈ l, u.coeff.natAbs ≤ sumAbs) →
            (l.map fun u => P * P * s * s + Nat.sqrt (u.coeff.natAbs * P * P) * Nat.sqrt (u.coeff.natAbs * P * P)).sum ≤
            l.length * (P * P * s * s + sumAbs * P * P) := by
          intro l; induction l with
          | nil => intro _; simp
          | cons hd tl ih =>
            intro hl; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
            have hsq := Nat.sqrt_le (hd.coeff.natAbs * P * P)
            have hhd := Nat.mul_le_mul_right P (Nat.mul_le_mul_right P (hl hd (List.mem_cons_self ..)))
            have htl := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
            rw [add_comm (tl.length * _)]
            exact Nat.add_le_add (Nat.add_le_add_left (le_trans hsq hhd) _) htl
        exact le_trans (hgen toSplit hmem_le) (Nat.mul_le_mul_right _ hM_le_T)
      have hsp2 : 2 * splitConstNat ≤ 2 ^ (18 * (L + 1) + 50) := by
        have hP2s2 : P * P * s * s ≤ 2 ^ (16 * (L + 1) + 46) := by
          have : P * P * s * s = (P * P) * (s * s) := by ring
          have := Nat.mul_le_mul hP2_le hs2_le
          have hpow : 2 ^ (4 * (L + 1) + 4) * 2 ^ (12 * (L + 1) + 42) = 2 ^ (16 * (L + 1) + 46) := by rw [← Nat.pow_add]; congr 1; omega
          omega
        have hsumP2 : sumAbs * P * P ≤ 2 ^ (16 * (L + 1) + 46) := by
          have : sumAbs * P * P = sumAbs * (P * P) := by ring
          have := Nat.mul_le_mul (show sumAbs ≤ 2 ^ (2 * (L + 1)) by omega) hP2_le
          have hpow : 2 ^ (2 * (L + 1)) * 2 ^ (4 * (L + 1) + 4) = 2 ^ (6 * (L + 1) + 4) := by rw [← Nat.pow_add]; congr 1; omega
          have := h2pow_mono (6 * (L + 1) + 4) (16 * (L + 1) + 46) (by omega); omega
        have h1 : P * P * s * s + sumAbs * P * P ≤ 2 ^ (16 * (L + 1) + 47) := by
          have : 2 ^ (16 * (L + 1) + 47) = 2 ^ (16 * (L + 1) + 46) * 2 := by rw [show 16 * (L + 1) + 47 = (16 * (L + 1) + 46) + 1 by omega, Nat.pow_succ]
          omega
        have h2 : 2 * (T * (P * P * s * s + sumAbs * P * P)) ≤ 2 ^ 1 * (2 ^ L * 2 ^ (16 * (L + 1) + 47)) :=
          Nat.mul_le_mul (le_refl 2) (Nat.mul_le_mul (le_trans hTL hL_le_2L) h1)
        have h3 : 2 ^ 1 * (2 ^ L * 2 ^ (16 * (L + 1) + 47)) = 2 ^ (L + 16 * (L + 1) + 48) := by
          rw [← mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        have h4 : 2 ^ (L + 16 * (L + 1) + 48) ≤ 2 ^ (18 * (L + 1) + 50) := h2pow_mono _ _ (by omega); omega
      have hKsum : 2 * (K_sc * sumAbs) ≤ 2 ^ (18 * (L + 1) + 50) := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) hKsc_le) (show sumAbs ≤ 2 ^ (2 * (L + 1)) by omega)
        have hpow : 2 * 2 ^ (4 * (L + 1) + 4) * 2 ^ (2 * (L + 1)) = 2 ^ (6 * (L + 1) + 5) := by
          rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
        have := h2pow_mono (6 * (L + 1) + 5) (18 * (L + 1) + 50) (by omega)
        have : 2 * (K_sc * sumAbs) = 2 * K_sc * sumAbs := by ring
        omega
      have hW_big : 2 ^ (18 * (L + 1) + 51) ≤ W := h2pow_W _ (by omega)
      have hpow2 : 2 ^ (18 * (L + 1) + 51) = 2 ^ (18 * (L + 1) + 50) * 2 := by
        rw [show 18 * (L + 1) + 51 = (18 * (L + 1) + 50) + 1 by omega, Nat.pow_succ]
      omega
    have hpb_r1 : pb.regs 1 = K_sc := by
      rw [hrgb 1 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
          hrga 1 (ne_of_beq_false rfl) (ne_of_beq_false rfl)]
      simp only [t5, ImpState.setReg, Function.update_self]
    have hpb_r13 : pb.regs 13 = outBase := by
      rw [hrgb 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
          hrga 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl)]
      simp only [t5, t4, t3, t2, t1, t0, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_self]
    have hidx2 : 2 < xs.length := by omega
    have hidx3 : 3 < xs.length := by omega
    set aE := xs[2]'hidx2; set bE := xs[3]'hidx3
    have haE_get : xs[2]?.getD 0 = aE := by rw [List.getElem?_eq_getElem hidx2]; rfl
    have hbE_get : xs[3]?.getD 0 = bE := by rw [List.getElem?_eq_getElem hidx3]; rfl
    have haE_bd := hV_scK_gen (aE / 2) (by have := hlt aE (List.getElem_mem hidx2); omega)
    have hbE_bd := hV_scK_gen (bE / 2) (by have := hlt bE (List.getElem_mem hidx3); omega)
    have hck_div : encZ constKeep / 2 = constKeep.natAbs := by unfold encZ; split_ifs <;> omega
    have hck_le : encZ constKeep ≤ 2 * sumAbs + 1 := by unfold encZ; split_ifs <;> omega
    let h1s := pb.setReg 15 (encZScaleNat K_sc (encZ constKeep))
    let h2s := h1s.setReg 10 (2 * splitConstNat)
    let h3s := h2s.setReg 15 (encZAddNat (encZScaleNat K_sc (encZ constKeep)) (2 * splitConstNat))
    let h4s := h3s.setReg 9 aE
    let h5s := h4s.setReg 9 (encZScaleNat K_sc aE)
    let h6s := h5s.setReg 10 (2 * K_sc)
    let h7s := h6s.setReg 9 (encZAddNat (encZScaleNat K_sc aE) (2 * K_sc))
    let h8s := h7s.setReg 11 bE
    let h9s := h8s.setReg 11 (encZScaleNat K_sc bE)
    let h10s := h9s.setReg 10 (encZNegNat (2 * K_sc))
    let h11s := h10s.setReg 11 (encZAddNat (encZScaleNat K_sc bE) (encZNegNat (2 * K_sc)))
    let h12s := h11s.setReg 6 M_sp
    let h13s := h12s.setReg 14 0
    have hK_mul_ck : K_sc * constKeep.natAbs ≤ K_sc * sumAbs := Nat.mul_le_mul_left K_sc hconstKeep_le
    have hKsc_V : K_sc ≤ V := by have := hV_scK_gen 0 (Nat.zero_le _); omega
    have h2s_V : 2 * sumAbs + 4 ≤ V := by
      have hpow : 2 ^ (2 * (L + 1) + 1) = 2 ^ (2 * (L + 1)) * 2 := by rw [Nat.pow_succ]
      have := h2pow_W (2 * (L + 1) + 1) (by omega); omega
    have hh1 := encZScaleBImp_run (kReg := 1) (src := 15) (dst := 15) (s := pb) (k := K_sc) (e := encZ constKeep) (V := V) (M := M)
      hpb_r1 hpb_r15 (by rw [hck_div]; omega)
    have hh2 := BImp.Run.assign (dst := 10) (e := .mul (.const 2) (.reg 14)) (s := h1s) (v := 2 * splitConstNat) (V := V) (M := M)
      (by simp only [RExpr.eval, h1s, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 15), hpb_r14])
      (by simp only [RExpr.maxVal, RExpr.eval, h1s, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 15), hpb_r14, max_le_iff]; omega)
    have hsc_ck_le : encZScaleNat K_sc (encZ constKeep) ≤ 2 * (K_sc * sumAbs) + 1 := by
      unfold encZScaleNat; rw [hck_div]; split_ifs <;> omega
    have hh3 := encZAddBImp_run (aReg := 15) (bReg := 10) (dst := 15) (s := h2s)
      (a := encZScaleNat K_sc (encZ constKeep)) (b := 2 * splitConstNat) (V := V) (M := M)
      (by simp only [h2s, h1s, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (15 : Fin 16) ≠ 10), Function.update_self])
      (by simp only [h2s, ImpState.setReg, Function.update_self]) (by omega)
    have hh4 := BImp.Run.assign (dst := 9) (e := .load (.const 2)) (s := h3s) (v := aE) (V := V) (M := M)
      (by simp only [RExpr.eval, h3s, h2s, h1s, ImpState.setReg, hpb_in 2 hidx2]; rfl)
      (by simp only [RExpr.maxVal, RExpr.eval, h3s, h2s, h1s, ImpState.setReg, hpb_in 2 hidx2, max_le_iff]; have := hlt aE (List.getElem_mem hidx2); omega)
    have hh5 := encZScaleBImp_run (kReg := 1) (src := 9) (dst := 9) (s := h4s) (k := K_sc) (e := aE) (V := V) (M := M)
      (by simp only [h4s, h3s, h2s, h1s, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hpb_r1])
      (by simp only [h4s, ImpState.setReg, Function.update_self])
      (by have := hlt aE (List.getElem_mem hidx2); omega)
    have hh6 := BImp.Run.assign (dst := 10) (e := .mul (.const 2) (.reg 1)) (s := h5s) (v := 2 * K_sc) (V := V) (M := M)
      (by simp only [RExpr.eval, h5s, h4s, h3s, h2s, h1s, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hpb_r1])
      (by simp only [RExpr.maxVal, RExpr.eval, h5s, h4s, h3s, h2s, h1s, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hpb_r1, max_le_iff]; omega)
    have hscA_le : encZScaleNat K_sc aE ≤ 2 * (K_sc * (aE / 2)) + 1 := by unfold encZScaleNat; split_ifs <;> omega
    have hscB_le : encZScaleNat K_sc bE ≤ 2 * (K_sc * (bE / 2)) + 1 := by unfold encZScaleNat; split_ifs <;> omega
    have hh7 := encZAddBImp_run (aReg := 9) (bReg := 10) (dst := 9) (s := h6s)
      (a := encZScaleNat K_sc aE) (b := 2 * K_sc) (V := V) (M := M)
      (by simp only [h6s, h5s, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (9 : Fin 16) ≠ 10), Function.update_self])
      (by simp only [h6s, ImpState.setReg, Function.update_self]) (by omega)
    have hh8 := BImp.Run.assign (dst := 11) (e := .load (.const 3)) (s := h7s) (v := bE) (V := V) (M := M)
      (by simp only [RExpr.eval, h7s, h6s, h5s, h4s, h3s, h2s, h1s, ImpState.setReg, hpb_in 3 hidx3]; rfl)
      (by simp only [RExpr.maxVal, RExpr.eval, h7s, h6s, h5s, h4s, h3s, h2s, h1s, ImpState.setReg, hpb_in 3 hidx3, max_le_iff]; have := hlt bE (List.getElem_mem hidx3); omega)
    have hh9 := encZScaleBImp_run (kReg := 1) (src := 11) (dst := 11) (s := h8s) (k := K_sc) (e := bE) (V := V) (M := M)
      (by simp only [h8s, h7s, h6s, h5s, h4s, h3s, h2s, h1s, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hpb_r1])
      (by simp only [h8s, ImpState.setReg, Function.update_self])
      (by have := hlt bE (List.getElem_mem hidx3); omega)
    have hh10 := encZNegBImp_run (src := 10) (dst := 10) (s := h9s) (e := 2 * K_sc) (V := V) (M := M)
      (by simp only [h9s, h8s, h7s, h6s, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_self]) (by omega)
    have hnegK_le : encZNegNat (2 * K_sc) ≤ 2 * K_sc + 1 := by unfold encZNegNat; split_ifs <;> omega
    have hh11 := encZAddBImp_run (aReg := 11) (bReg := 10) (dst := 11) (s := h10s)
      (a := encZScaleNat K_sc bE) (b := encZNegNat (2 * K_sc)) (V := V) (M := M)
      (by simp only [h10s, h9s, ImpState.setReg, Function.update_of_ne (by decide : (11 : Fin 16) ≠ 10), Function.update_self])
      (by simp only [h10s, ImpState.setReg, Function.update_self]) (by omega)
    have hh12 := BImp.Run.assign (dst := 6) (e := .load (.sub (.reg 13) (.const 1))) (s := h11s) (v := M_sp) (V := V) (M := M)
      (by simp only [RExpr.eval, h11s, h10s, h9s, h8s, h7s, h6s, h5s, h4s, h3s, h2s, h1s, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hpb_r13, outBase, Nat.add_sub_cancel, hpb_M])
      (by simp only [RExpr.maxVal, RExpr.eval, h11s, h10s, h9s, h8s, h7s, h6s, h5s, h4s, h3s, h2s, h1s, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hpb_r13, outBase, Nat.add_sub_cancel, hpb_M, max_le_iff]; omega)
    have hh13 := BImp.Run.assign (dst := 14) (e := .const 0) (s := h12s) (v := 0) (V := V) (M := M) rfl (by simp only [RExpr.maxVal, Nat.zero_le])
    -- Match header words to `Rz := pauli2ToRealXZStruct D G`
    set Rz := pauli2ToRealXZStruct D G
    have hsplitConst_eq : ((splitConstNat : ℕ) : ℤ) = ((List.range M_sp).map fun i =>
        let cAbs := (toSplit[i]?.getD ⟨0, []⟩).coeff.natAbs
        let a := Nat.sqrt (cAbs * P * P)
        ((P * P * s * s + a * a : ℕ) : ℤ)).sum := by
      have hgen : ∀ (l : List PauliXZTermInt) (f : PauliXZTermInt → ℕ),
          ((l.map f).sum : ℤ) = ((List.range l.length).map fun i => ((f (l[i]?.getD ⟨0, []⟩) : ℕ) : ℤ)).sum := by
        intro l f; induction l with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons,
            Nat.cast_add, ih, Function.comp_def, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      have h1 := hgen toSplit (fun u => P * P * s * s + Nat.sqrt (u.coeff.natAbs * P * P) * Nat.sqrt (u.coeff.natAbs * P * P))
      simpa [splitConstNat, M_sp, toSplit] using h1
    have hcs_eq : encZAddNat (encZScaleNat K_sc (encZ constKeep)) (2 * splitConstNat) = encZ Rz.constShift := by
      rw [encZAddNat_eq_encZ, decZ_encZScaleNat, decZ_encZ,
          show 2 * splitConstNat = encZ ((splitConstNat : ℕ) : ℤ) from (encZ_ofNat _).symm, decZ_encZ, hsplitConst_eq]
      rfl
    have ha'_eq : encZAddNat (encZScaleNat K_sc aE) (2 * K_sc) = encZ Rz.alpha := by
      rw [encZAddNat_eq_encZ, decZ_encZScaleNat, show 2 * K_sc = encZ (K_sc : ℤ) from (encZ_ofNat K_sc).symm, decZ_encZ]
      dsimp only [Rz, pauli2ToRealXZStruct]; rw [halpha_eq, haE_get]
    have hb'_eq : encZAddNat (encZScaleNat K_sc bE) (encZNegNat (2 * K_sc)) = encZ Rz.beta := by
      rw [encZAddNat_eq_encZ, decZ_encZScaleNat, decZ_encZNegNat, show 2 * K_sc = encZ (K_sc : ℤ) from (encZ_ofNat K_sc).symm, decZ_encZ]
      dsimp only [Rz, pauli2ToRealXZStruct]; rw [hbeta_eq, hbE_get]; congr 1
    have hE_eq : 2 * M_sp = Rz.twoLocal.length := by
      dsimp only [Rz, pauli2ToRealXZStruct]
      have hgen : ∀ n (f : ℕ → List (ℕ × ℕ × Bool × Bool × ℤ)), (∀ i, (f i).length = 2) → ((List.range n).flatMap f).length = 2 * n := fun n f hf => by
        induction n with | zero => simp | succ n ih => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih, hf n]; omega
      exact (hgen M_sp _ (fun _ => rfl)).symm
    let hdr : List ℕ := [Rz.N, Rz.twoLocal.length, encZ Rz.constShift, encZ Rz.alpha, encZ Rz.beta]
    have hh13_r2 : h13s.regs 2 = N := by
      simp only [h13s, h12s, h11s, h10s, h9s, h8s, h7s, h6s, h5s, h4s, h3s, h2s, h1s, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
      rw [hrgb 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
          hrga 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl)]
      simp only [t5, t4, t3, t2, t1, t0, s3, s2, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hs1_r2]
    have hh13_r6 : h13s.regs 6 = M_sp := by
      simp only [h13s, h12s, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (6 : Fin 16) ≠ 14), Function.update_self]
    have hh13_r9 : h13s.regs 9 = encZ Rz.alpha := by
      simp only [h13s, h12s, h11s, h10s, h9s, h8s, h7s, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_self, ha'_eq]
    have hh13_r11 : h13s.regs 11 = encZ Rz.beta := by
      simp only [h13s, h12s, h11s, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_self, hb'_eq]
    have hh13_r13 : h13s.regs 13 = outBase := by
      simp only [h13s, h12s, h11s, h10s, h9s, h8s, h7s, h6s, h5s, h4s, h3s, h2s, h1s, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hpb_r13]
    have hh13_r14 : h13s.regs 14 = 0 := by simp only [h13s, ImpState.setReg, Function.update_self]
    have hh13_r15 : h13s.regs 15 = encZ Rz.constShift := by
      simp only [h13s, h12s, h11s, h10s, h9s, h8s, h7s, h6s, h5s, h4s, h3s, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_self, hcs_eq]
    have hV_cs : encZ Rz.constShift ≤ V := by rw [← hcs_eq]; unfold encZAddNat; dsimp only; split_ifs <;> omega
    have hV_a' : encZ Rz.alpha ≤ V := by rw [← ha'_eq]; unfold encZAddNat; dsimp only; split_ifs <;> omega
    have hV_b' : encZ Rz.beta ≤ V := by rw [← hb'_eq]; unfold encZAddNat; dsimp only; split_ifs <;> omega
    obtain ⟨p0, hp0, ho0, h14_0, hrg0, hlo0, hmo0⟩ := pushOutList_run_append
      [.add (.reg 2) (.reg 6), .mul (.const 2) (.reg 6), .reg 15, .reg 9, .reg 11]
      h13s outBase [] hdr V M hh13_r13 hh13_r14
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl <;> rfl)
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl <;> rfl)
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl|rfl|rfl|rfl|rfl
          · simp only [RExpr.maxVal, RExpr.eval, hh13_r2, hh13_r6, max_le_iff]; omega
          · simp only [RExpr.maxVal, RExpr.eval, hh13_r6, max_le_iff]; omega
          · simp only [RExpr.maxVal, hh13_r15]; exact hV_cs
          · simp only [RExpr.maxVal, hh13_r9]; exact hV_a'
          · simp only [RExpr.maxVal, hh13_r11]; exact hV_b')
      (by simp only [List.map_cons, List.map_nil, RExpr.eval, hh13_r2, hh13_r6, hh13_r15, hh13_r9, hh13_r11, hE_eq]; rfl)
      (by simp; omega) (by simp; omega) (fun _ h => nomatch h)
    simp only [List.nil_append] at h14_0 hmo0
    -- Pass C: origSites (+ zero cnt)
    have hp0_in : ∀ idx (hidx : idx < xs.length), memRead p0.mem idx = xs[idx] := fun idx hidx => by
      rw [hlo0 idx (by omega)]; exact hpb_in idx hidx
    have hh13_r0 : h13s.regs 0 = xs.length := by
      simp only [h13s, h12s, h11s, h10s, h9s, h8s, h7s, h6s, h5s, h4s, h3s, h2s, h1s, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
      rw [hrgb 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
          hrga 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl)]
      simp only [t5, t4, t3, t2, t1, t0, s3, s2, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hs1_r0]
    have hh13_r1 : h13s.regs 1 = K_sc := by
      simp only [h13s, h12s, h11s, h10s, h9s, h8s, h7s, h6s, h5s, h4s, h3s, h2s, h1s, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hpb_r1]
    have hh13_r3 : h13s.regs 3 = T := by
      simp only [h13s, h12s, h11s, h10s, h9s, h8s, h7s, h6s, h5s, h4s, h3s, h2s, h1s, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
      rw [hrgb 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
          hrga 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl)]
      simp only [t5, t4, t3, t2, t1, t0, s3, s2, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hs1_r3]
    have hh13_r4 : h13s.regs 4 = P := by
      simp only [h13s, h12s, h11s, h10s, h9s, h8s, h7s, h6s, h5s, h4s, h3s, h2s, h1s, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
      rw [hrgb 4 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
          hrga 4 (ne_of_beq_false rfl) (ne_of_beq_false rfl)]
      simp only [t5, t4, t3, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_self]
    have hh13_r5 : h13s.regs 5 = s := by
      simp only [h13s, h12s, h11s, h10s, h9s, h8s, h7s, h6s, h5s, h4s, h3s, h2s, h1s, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
      rw [hrgb 5 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
          hrga 5 (ne_of_beq_false rfl) (ne_of_beq_false rfl)]
      simp only [t5, t4, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_self]
    obtain ⟨p1, hp1, ho1, h14_1, hrg1, hin1, hcnt1, hmid1, hmo1⟩ := pauliOrigSitesPassBImp_run D true (V := V) (M := M) hG
      (by rw [hrg0 0 (ne_of_beq_false rfl), hh13_r0]) (by rw [hrg0 2 (ne_of_beq_false rfl), hh13_r2])
      (by rw [hrg0 13 (ne_of_beq_false rfl), hh13_r13]) h14_0 (by omega) hp0_in hmo0
      (fun x hx => ⟨by have := (hV_scD x hx).1; omega, (hV_scD x hx).2⟩)
      (by simp only [hdr, List.length_cons, List.length_nil]; omega)
      (by simp only [hdr, List.length_cons, List.length_nil]; omega)
    -- Pass D: medSites
    set origFlat := (G.sites.map fun p => (((D : ℤ) + 1) * p.1, ((D : ℤ) + 1) * p.2)).flatMap fun p => [encZ p.1, encZ p.2]
    have horig_len : origFlat.length = 2 * N := by
      have hgen : ∀ l : List Point, (l.flatMap fun p => [encZ p.1, encZ p.2]).length = 2 * l.length := fun l => by
        induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
      dsimp only [origFlat]; rw [hgen, List.length_map, hsites_len]
    obtain ⟨p2, hp2, ho2, h14_2, hrg2, hin2, hmid2, hmo2⟩ := pauliMedSitesPassBImp_run 1 D le_rfl (V := V) (M := M) hG
      (by rw [hrg1 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 0 (ne_of_beq_false rfl), hh13_r0])
      (by rw [hrg1 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 2 (ne_of_beq_false rfl), hh13_r2])
      (by rw [hrg1 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 3 (ne_of_beq_false rfl), hh13_r3])
      (by rw [hrg1 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 13 (ne_of_beq_false rfl), hh13_r13])
      h14_1 (by omega) hin1 (hcnt1 rfl) hmo1 hV_scD
      (by simp only [List.length_append, hdr, List.length_cons, List.length_nil, horig_len]; omega)
      (by simp only [List.length_append, hdr, List.length_cons, List.length_nil, horig_len]; omega)
    -- Pass E: oneLocalX
    set medFlat := medSitesFlatOf D G.sites toSplit
    have hmed_len : medFlat.length = 2 * M_sp := by
      have hgen : ∀ l : List Point, (l.flatMap fun p => [encZ p.1, encZ p.2]).length = 2 * l.length := fun l => by
        induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
      dsimp only [medFlat, medSitesFlatOf]; rw [hgen, List.length_map, List.length_range]
    have hp2_mid : ∀ j, xs.length + N ≤ j → j < outBase → memRead p2.mem j = memRead pb.mem j := fun j hj1 hj2 => by
      rw [hmid2 j hj1 hj2, hmid1 j (fun _ => hj1) hj2, hlo0 j hj2]; rfl
    have h2sumAbs_V : 2 * sumAbs + 4 ≤ V := h2s_V
    have hK_V_4 : K_sc + 4 ≤ V := by have := hV_scK_gen 0 (by omega); omega
    obtain ⟨p3, hp3, ho3, h14_3, hrg3, hlo3, hmo3⟩ := pauli2EmitOneLocalBImp_run false
      (st := p2) (len := xs.length) (N := N) (M_sp := M_sp) (K_sc := K_sc) (P := P) (s := s)
      (outBase := outBase) (V := V) (M := M) (vals := oneXKeep) (acc := hdr ++ origFlat ++ medFlat)
      (by rw [hrg2 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg1 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 0 (ne_of_beq_false rfl), hh13_r0])
      (by rw [hrg2 1 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg1 1 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 1 (ne_of_beq_false rfl), hh13_r1])
      (by rw [hrg2 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg1 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 2 (ne_of_beq_false rfl), hh13_r2])
      (by rw [hrg2 4 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg1 4 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 4 (ne_of_beq_false rfl), hh13_r4])
      (by rw [hrg2 5 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg1 5 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 5 (ne_of_beq_false rfl), hh13_r5])
      (by rw [hrg2 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg1 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 13 (ne_of_beq_false rfl), hh13_r13])
      h14_2 le_rfl (by omega) hs_ge1
      (by rw [show outBase - 1 = xs.length + 3 * N by omega, hp2_mid _ (by omega) (by omega), hpb_M])
      (fun q hq => by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hp2_mid _ (by omega) (by omega)]; exact (hxzb q hq).1)
      hmo2
      (fun q _ => by
        have hq_le : (oneXKeep q).natAbs ≤ sumAbs := hkeep_abs_le _ (fun u => by split_ifs <;> simp)
        have h1 := hV_scK_gen (oneXKeep q).natAbs (by omega)
        exact ⟨by omega, by omega⟩)
      h2P2s2_le
      (by simp only [List.length_append, hdr, List.length_cons, List.length_nil, horig_len, hmed_len]; omega)
      (by simp only [List.length_append, hdr, List.length_cons, List.length_nil, horig_len, hmed_len]; omega)
    -- Pass F: oneLocalZ
    set oneXFlat := ((List.range N).map fun q => encZ ((K_sc : ℤ) * oneXKeep q)) ++ List.replicate M_sp 0
    have honeX_len : oneXFlat.length = N + M_sp := by simp only [oneXFlat, List.length_append, List.length_map, List.length_range, List.length_replicate]
    simp only [Bool.false_eq_true, ↓reduceIte] at h14_3 hmo3
    have h14_3' : p3.regs 14 = (hdr ++ origFlat ++ medFlat ++ oneXFlat).length := by
      have heq : hdr ++ origFlat ++ medFlat ++ ((List.range N).map fun q => encZ ((K_sc : ℤ) * oneXKeep q)) ++ List.replicate M_sp 0 =
          hdr ++ origFlat ++ medFlat ++ oneXFlat := by simp only [oneXFlat, List.append_assoc]
      rwa [heq] at h14_3
    have hmo3' : ∀ j (hj : j < (hdr ++ origFlat ++ medFlat ++ oneXFlat).length), memRead p3.mem (outBase + j) = (hdr ++ origFlat ++ medFlat ++ oneXFlat)[j] := by
      have heq : hdr ++ origFlat ++ medFlat ++ ((List.range N).map fun q => encZ ((K_sc : ℤ) * oneXKeep q)) ++ List.replicate M_sp 0 =
          hdr ++ origFlat ++ medFlat ++ oneXFlat := by simp only [oneXFlat, List.append_assoc]
      intro j hj
      have hj0 : j < (hdr ++ origFlat ++ medFlat ++ ((List.range N).map fun q => encZ ((K_sc : ℤ) * oneXKeep q)) ++ List.replicate M_sp 0).length := by rwa [heq]
      exact (hmo3 j hj0).trans (by congr 1)
    obtain ⟨p4, hp4, ho4, h14_4, hrg4, hlo4, hmo4⟩ := pauli2EmitOneLocalBImp_run true
      (st := p3) (len := xs.length) (N := N) (M_sp := M_sp) (K_sc := K_sc) (P := P) (s := s)
      (outBase := outBase) (V := V) (M := M) (vals := oneZKeep) (acc := hdr ++ origFlat ++ medFlat ++ oneXFlat)
      (by rw [hrg3 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg2 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg1 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 0 (ne_of_beq_false rfl), hh13_r0])
      (by rw [hrg3 1 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg2 1 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg1 1 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 1 (ne_of_beq_false rfl), hh13_r1])
      (by rw [hrg3 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg2 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg1 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 2 (ne_of_beq_false rfl), hh13_r2])
      (by rw [hrg3 4 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg2 4 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg1 4 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 4 (ne_of_beq_false rfl), hh13_r4])
      (by rw [hrg3 5 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg2 5 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg1 5 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 5 (ne_of_beq_false rfl), hh13_r5])
      (by rw [hrg3 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg2 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg1 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 13 (ne_of_beq_false rfl), hh13_r13])
      h14_3' le_rfl (by omega) hs_ge1
      (by rw [hlo3 (outBase - 1) (by omega), show outBase - 1 = xs.length + 3 * N by omega, hp2_mid _ (by omega) (by omega), hpb_M])
      (fun q hq => by simp only [↓reduceIte]; rw [hlo3 _ (by omega), hp2_mid _ (by omega) (by omega)]; exact (hxzb q hq).2)
      hmo3'
      (fun q _ => by
        have hq_le : (oneZKeep q).natAbs ≤ sumAbs := hkeep_abs_le _ (fun u => by split_ifs <;> simp)
        have h1 := hV_scK_gen (oneZKeep q).natAbs (by omega)
        exact ⟨by omega, by omega⟩)
      h2P2s2_le
      (by simp only [List.length_append, hdr, List.length_cons, List.length_nil, horig_len, hmed_len, honeX_len]; omega)
      (by simp only [List.length_append, hdr, List.length_cons, List.length_nil, horig_len, hmed_len, honeX_len]; omega)
    -- Pass G: twoLocal
    set oneZFlat := ((List.range N).map fun q => encZ ((K_sc : ℤ) * oneZKeep q)) ++ List.replicate M_sp (encZ (-((P * P * s * s : ℕ) : ℤ)))
    have honeZ_len : oneZFlat.length = N + M_sp := by simp only [oneZFlat, List.length_append, List.length_map, List.length_range, List.length_replicate]
    simp only [↓reduceIte] at h14_4 hmo4
    have h14_4' : p4.regs 14 = (hdr ++ origFlat ++ medFlat ++ oneXFlat ++ oneZFlat).length := by
      have heq : hdr ++ origFlat ++ medFlat ++ oneXFlat ++ ((List.range N).map fun q => encZ ((K_sc : ℤ) * oneZKeep q)) ++ List.replicate M_sp (encZ (-((P * P * s * s : ℕ) : ℤ))) =
          hdr ++ origFlat ++ medFlat ++ oneXFlat ++ oneZFlat := by simp only [oneZFlat, List.append_assoc]
      rwa [heq] at h14_4
    have hmo4' : ∀ j (hj : j < (hdr ++ origFlat ++ medFlat ++ oneXFlat ++ oneZFlat).length),
        memRead p4.mem (outBase + j) = (hdr ++ origFlat ++ medFlat ++ oneXFlat ++ oneZFlat)[j] := by
      have heq : hdr ++ origFlat ++ medFlat ++ oneXFlat ++ ((List.range N).map fun q => encZ ((K_sc : ℤ) * oneZKeep q)) ++ List.replicate M_sp (encZ (-((P * P * s * s : ℕ) : ℤ))) =
          hdr ++ origFlat ++ medFlat ++ oneXFlat ++ oneZFlat := by simp only [oneZFlat, List.append_assoc]
      intro j hj
      have hj0 : j < (hdr ++ origFlat ++ medFlat ++ oneXFlat ++ ((List.range N).map fun q => encZ ((K_sc : ℤ) * oneZKeep q)) ++ List.replicate M_sp (encZ (-((P * P * s * s : ℕ) : ℤ)))).length := by rwa [heq]
      exact (hmo4 j hj0).trans (by congr 1)
    have hp4_in : ∀ idx (hidx : idx < xs.length), memRead p4.mem idx = xs[idx] := fun idx hidx => by
      rw [hlo4 idx (by omega), hlo3 idx (by omega)]; exact hin2 idx hidx
    obtain ⟨p5, hp5, ho5, h14_5, hrg5, _, hmo5⟩ := pauli2TwoLocalPassBImp_run (V := V) (M := M) hG
      (by rw [hrg4 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg3 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg2 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg1 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 2 (ne_of_beq_false rfl), hh13_r2])
      (by rw [hrg4 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg3 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg2 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg1 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 3 (ne_of_beq_false rfl), hh13_r3])
      (by rw [hrg4 4 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg3 4 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg2 4 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg1 4 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 4 (ne_of_beq_false rfl), hh13_r4])
      (by rw [hrg4 5 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg3 5 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg2 5 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg1 5 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 5 (ne_of_beq_false rfl), hh13_r5])
      (by rw [hrg4 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg3 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg2 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
              hrg1 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 13 (ne_of_beq_false rfl), hh13_r13])
      h14_4' (by omega) (by omega) hs_ge1 hp4_in hmo4'
      (fun x hx => by have := hlt x hx; omega) hlog_all hV_rad_all h2P2s2_le hV_vm_all
      (by simp only [List.length_append, hdr, List.length_cons, List.length_nil, horig_len, hmed_len, honeX_len, honeZ_len]; omega)
      (by simp only [List.length_append, hdr, List.length_cons, List.length_nil, horig_len, hmed_len, honeX_len, honeZ_len]; omega)
    -- Match final output to `pauli2ToRealXZFlat D xs`!
    set twoFlat := ((List.range M_sp).flatMap fun i =>
      let t := toSplit[i]?.getD ⟨0, []⟩
      let cAbs := t.coeff.natAbs; let sgn : ℤ := if 0 ≤ t.coeff then 1 else -1
      let a := Nat.sqrt (cAbs * P * P); let vmC : ℤ := (s * P * a : ℕ)
      let qp0 := t.ops[0]?.getD (0, false); let qp1 := t.ops[1]?.getD (0, false)
      [(qp0.1, N + i, qp0.2, true, vmC), (qp1.1, N + i, qp1.2, true, -(sgn * vmC))]).flatMap fun e =>
      [e.1, e.2.1, if e.2.2.1 then 1 else 0, if e.2.2.2.1 then 1 else 0, encZ e.2.2.2.2]
    have htwo_len : twoFlat.length = 10 * M_sp := by
      have h1 : ∀ l : List (ℕ × ℕ × Bool × Bool × ℤ), (l.flatMap fun e => [e.1, e.2.1, if e.2.2.1 then 1 else 0, if e.2.2.2.1 then 1 else 0, encZ e.2.2.2.2]).length = 5 * l.length := fun l => by
        induction l with | nil => simp | cons _ tl ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega
      have h2 : ∀ n (f : ℕ → List (ℕ × ℕ × Bool × Bool × ℤ)), (∀ i, (f i).length = 2) → ((List.range n).flatMap f).length = 2 * n := fun n f hf => by
        induction n with | zero => simp | succ n ih => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih, hf n]; omega
      dsimp only [twoFlat]; rw [h1, h2 M_sp _ (fun _ => rfl)]; omega
    have hout_eq : hdr ++ origFlat ++ medFlat ++ oneXFlat ++ oneZFlat ++ twoFlat = pauli2ToRealXZFlat D xs := by
      unfold pauli2ToRealXZFlat; rw [hG]
      change hdr ++ origFlat ++ medFlat ++ oneXFlat ++ oneZFlat ++ twoFlat = realXZIntToNatList Rz
      unfold realXZIntToNatList
      have h1 : (Rz.sites.flatMap fun p => [encZ p.1, encZ p.2]) = origFlat ++ medFlat := by
        dsimp only [Rz, pauli2ToRealXZStruct, origFlat, medFlat, medSitesFlatOf]; rw [List.flatMap_append]
      have h2 : Rz.oneLocalX.map encZ = oneXFlat := by
        dsimp only [Rz, pauli2ToRealXZStruct, oneXFlat, oneXKeep, keep]
        rw [List.map_append, List.map_map, List.map_replicate]; rfl
      have h3 : Rz.oneLocalZ.map encZ = oneZFlat := by
        dsimp only [Rz, pauli2ToRealXZStruct, oneZFlat, oneZKeep, keep]
        rw [List.map_append, List.map_map, List.map_replicate]; rfl
      have h4 : (Rz.twoLocal.flatMap fun e => [e.1, e.2.1, if e.2.2.1 then 1 else 0, if e.2.2.2.1 then 1 else 0, encZ e.2.2.2.2]) = twoFlat := rfl
      rw [h1, h2, h3, h4]; simp only [hdr, List.append_assoc]
    have hp5_r13 : p5.regs 13 = outBase := by
      rw [hrg5 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
          hrg4 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
          hrg3 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
          hrg2 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl),
          hrg1 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hrg0 13 (ne_of_beq_false rfl), hh13_r13]
    have hbody_tail := hp0.seq (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (BImp.Run.skip p5 V M))))))
    have hbody_mid := hh1.seq (hh2.seq (hh3.seq (hh4.seq (hh5.seq (hh6.seq (hh7.seq (hh8.seq (hh9.seq (hh10.seq (hh11.seq (hh12.seq (hh13.seq hbody_tail))))))))))))
    have hbody := ht0.seq (ht1.seq (ht2.seq (ht3.seq (ht4.seq (ht5.seq (hpa.seq (hpb.seq hbody_mid)))))))
    have hs3_r1 : s3.regs 1 = 1 := by simp [s3, s2, ImpState.setReg, hs1_r1]
    have hif := BImp.Run.ifNz_true (c := .reg 1) (e := .skip) (by simp [RExpr.eval, hs3_r1])
      (by simp [RExpr.maxVal, hs3_r1]; omega) hbody
    have hfull_len : (pauli2ToRealXZFlat D xs).length ≤ 25 * L + 5 := by
      rw [← hout_eq]; simp only [List.length_append, hdr, List.length_cons, List.length_nil, horig_len, hmed_len, honeX_len, honeZ_len, htwo_len]; omega
    refine ⟨p5, (hs1_run.seq (hs2.seq (hs3.seq (hif.seq (BImp.Run.skip p5 V M))))).mono ?_ le_rfl le_rfl,
      by rw [ho5, ho4, ho3, ho2, ho1, ho0]; change pb.out = []; rw [hob, hoa]; exact hs1_out,
      by rw [h14_5, hout_eq],
      by rw [hp5_r13]; omega,
      by rw [hp5_r13]; omega,
      by simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; nlinarith only [hfull_len],
      fun j hj => by
        rw [hp5_r13]
        have hj' : j < (hdr ++ origFlat ++ medFlat ++ oneXFlat ++ oneZFlat ++ twoFlat).length := by rwa [hout_eq]
        have hget : ∀ (l₁ l₂ : List ℕ), l₁ = l₂ → ∀ (k : ℕ) (h1 : k < l₁.length) (h2 : k < l₂.length), l₁[k]'h1 = l₂[k]'h2 := by
          rintro _ _ rfl _ _ _; rfl
        exact (hmo5 j hj').trans (hget _ _ hout_eq j hj' hj)⟩
    simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, RExpr.steps]
    have hmul : T * (40 * (5 * L + 12) + 350) ≤ L * (200 * L + 830) := Nat.mul_le_mul hTL (by omega)
    nlinarith only [hNL, hTL, hM_le_T, hmul]

/-- Combined Stages 2–5 flat compiler (`GridPauliInt (≤6-local)` → `RealXZInt`). -/
def stage2to5Flat (xs : List ℕ) : List ℕ :=
  pauli2ToRealXZFlat 1296000
    (splitPauliRoundFlat 2 216000 true
      (splitPauliRoundFlat 3 36000 false
        (splitPauliRoundFlat 4 6000 false xs)))

/-- Combined Stages 2–5 structured compiler (`GridPauliInt (≤6-local)` → `RealXZInt`). -/
def stage2to5Struct (G : GridPauliInt) : RealXZInt :=
  pauli2ToRealXZStruct 1296000
    (splitPauliRoundStruct 2 216000 true
      (splitPauliRoundStruct 3 36000 false
        (splitPauliRoundStruct 4 6000 false G)))

/-- **TM2 Polynomial-Time Computability of Combined Stages 2–5 (`stage2to5Flat`)**! -/
theorem stage2to5Flat_polyTimeComputable :
    PolyTimeComputable (liftNatListFn stage2to5Flat) := by
  have h1 := splitPauliRoundFlat_polyTimeComputable 4 6000 false (by decide)
  have h2 := splitPauliRoundFlat_polyTimeComputable 3 36000 false (by decide)
  have h3 := splitPauliRoundFlat_polyTimeComputable 2 216000 true trivial
  have h4 := pauli2ToRealXZFlat_polyTimeComputable 1296000
  have h12 := liftNatListFn_comp_polyTimeComputable h1 h2
  have h123 := liftNatListFn_comp_polyTimeComputable h12 h3
  exact liftNatListFn_comp_polyTimeComputable h123 h4

/-- Radius after the 4 mediator rounds (`6 → 4 → 3 → 2 → RealXZInt`), satisfying `2 * R4_piddock + 1 = R_fin_piddock`. -/
def R4_piddock : ℕ :=
  let R1 := (6000 + 1) * 22 + 6000
  let R2 := (36000 + 1) * R1 + 36000
  let R3 := (216000 + 1) * R2 + 216000
  (1296000 + 1) * R3 + 1296000

lemma two_mul_R4_piddock_add_one : 2 * R4_piddock + 1 = R_fin_piddock := by
  unfold R4_piddock R_fin_piddock pauli6GridRadius; decide

lemma stage2to5Flat_enc (G0 : GridPauliInt) (hwf0 : G0.WellFormed)
    (h6 : ∀ t ∈ G0.toPauliXZHam hwf0, t.ops.length ≤ 6)
    (hrad0 : HasTermRadius (G0.toPauliXZHam hwf0) (G0.posFn hwf0) 22)
    (hdeg0 : ∀ q : Fin G0.N, pauliTermDeg (G0.toPauliXZHam hwf0) q ≤ 6000)
    (hgap0 : G0.alpha + 4 ≤ G0.beta) :
    stage2to5Flat (gridPauliIntToNatList G0) = realXZIntToNatList (stage2to5Struct G0) := by
  let G1 := splitPauliRoundStruct 4 6000 false G0
  let G2 := splitPauliRoundStruct 3 36000 false G1
  let G3 := splitPauliRoundStruct 2 216000 true G2
  obtain ⟨hwf1, _, _, h4, hrad1, hdeg1, _, hsp1⟩ :=
    splitPauliRoundStruct_spec 4 6000 22 false G0 hwf0 (by decide) h6 hrad0 hdeg0 (by omega)
  have h1gap : G1.alpha + 2 ≤ G1.beta := by
    have ⟨hd, hK, _⟩ := hsp1 (by omega)
    dsimp only [G1]; nlinarith only [hd, hK, hgap0]
  have hdeg1' : ∀ q, pauliTermDeg (G1.toPauliXZHam hwf1) q ≤ 36000 := fun q =>
    le_trans (hdeg1 q) (by decide)
  obtain ⟨hwf2, _, _, h3, hrad2, hdeg2, _, hsp2⟩ :=
    splitPauliRoundStruct_spec 3 36000 _ false G1 hwf1 (by decide) (by simpa using h4) hrad1 hdeg1' h1gap
  have h2gap : G2.alpha + 2 ≤ G2.beta := by
    have ⟨hd, hK, _⟩ := hsp2 h1gap
    have h1gap' : G1.alpha + 4 ≤ G1.beta := by
      have ⟨hd1, hK1, _⟩ := hsp1 (by omega)
      have hK16 : (16 : ℤ) ≤ (4 * (((G0.terms.map fun t => t.coeff.natAbs).sum + G0.terms.length + 1 : ℕ) : ℤ)) ^ 2 := by
        have hpos : (1 : ℤ) ≤ ((G0.terms.map fun t => t.coeff.natAbs).sum + G0.terms.length + 1 : ℕ) := by omega
        nlinarith only [hpos]
      dsimp only [G1]; simp only [Bool.false_eq_true, ↓reduceIte] at hd1; nlinarith only [hd1, hK16, hgap0]
    dsimp only [G2]; nlinarith only [hd, hK, h1gap']
  have hdeg2' : ∀ q, pauliTermDeg (G2.toPauliXZHam hwf2) q ≤ 216000 := fun q =>
    le_trans (hdeg2 q) (by decide)
  obtain ⟨hwf3, _, _, _, _, _, _, _⟩ :=
    splitPauliRoundStruct_spec 2 216000 _ true G2 hwf2 trivial (by simpa using h3) hrad2 hdeg2' h2gap
  unfold stage2to5Flat stage2to5Struct splitPauliRoundFlat pauli2ToRealXZFlat
  rw [natListToGridPauliInt?_enc G0 hwf0,
      natListToGridPauliInt?_enc G1 hwf1,
      natListToGridPauliInt?_enc G2 hwf2,
      natListToGridPauliInt?_enc G3 hwf3]

/-- Helper: combine a single-round `K_sc` bound into a clean real bound with `Int.natAbs`! -/
lemma stage25_Ksc_le_real (G : GridPauliInt) (hwf : G.WellFormed) (c : ℕ) :
    (((c : ℤ) * (4 * (((G.terms.map fun t : PauliXZTermInt => t.coeff.natAbs).sum + G.terms.length + 1 : ℕ) : ℤ)) ^ 2).natAbs : ℝ) ≤
      (16 * (c : ℝ)) * (pauliHamNorm (G.toPauliXZHam hwf) + (G.terms.length : ℝ) + 1) ^ 2 := by
  have hsum : (((G.terms.map fun t : PauliXZTermInt => t.coeff.natAbs).sum : ℕ) : ℝ) = pauliHamNorm (G.toPauliXZHam hwf) := by
    unfold pauliHamNorm GridPauliInt.toPauliXZHam
    have hgen : ∀ (l : List PauliXZTermInt) (hl : ∀ t ∈ l, t ∈ G.terms),
        (((l.map fun t => t.coeff.natAbs).sum : ℕ) : ℝ) =
        ((l.attach.map fun x =>
          ({ coeff := (x.1.coeff : ℝ)
             ops := x.1.ops.attach.map fun y => (⟨y.1.1, (hwf.2.2 x.1 (hl x.1 x.2)).2.2 y.1 y.2⟩, if y.1.2 then PauliXZ.X else PauliXZ.Z)
             nodup := by
               have hnd := (hwf.2.2 x.1 (hl x.1 x.2)).2.1
               have hmp : ((x.1.ops.attach.map (fun y => (⟨y.1.1, (hwf.2.2 x.1 (hl x.1 x.2)).2.2 y.1 y.2⟩, if y.1.2 then PauliXZ.X else PauliXZ.Z))).map Prod.fst).map Fin.val = x.1.ops.map Prod.fst := by
                 rw [List.map_map, List.map_map]; simp only [Function.comp_def, List.map_attach_eq_pmap, List.pmap_eq_map]
               exact List.Nodup.of_map Fin.val (by rwa [hmp]) } : PauliXZTerm G.N)).map fun t => |t.coeff|).sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.attach_cons]
        have habs : ((hd.coeff.natAbs : ℕ) : ℝ) = |(hd.coeff : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have htl := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
        rw [habs, htl]; congr 1
        simp only [List.map_map]
        exact congrArg List.sum (List.map_congr_left fun _ _ => rfl)
    exact hgen G.terms (fun _ h => h)
  have hnat : ((c : ℤ) * (4 * (((G.terms.map fun t : PauliXZTermInt => t.coeff.natAbs).sum + G.terms.length + 1 : ℕ) : ℤ)) ^ 2).natAbs =
      c * (4 * ((G.terms.map fun t : PauliXZTermInt => t.coeff.natAbs).sum + G.terms.length + 1)) ^ 2 := by
    have heq : (c : ℤ) * (4 * (((G.terms.map fun t : PauliXZTermInt => t.coeff.natAbs).sum + G.terms.length + 1 : ℕ) : ℤ)) ^ 2 =
        ((c * (4 * ((G.terms.map fun t : PauliXZTermInt => t.coeff.natAbs).sum + G.terms.length + 1)) ^ 2 : ℕ) : ℤ) := by
      push_cast; rfl
    rw [heq, Int.natAbs_natCast]
  rw [hnat, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, hsum]
  ring_nf; exact le_rfl

set_option maxHeartbeats 600000 in
/-- **Master Specification for Combined Stages 2–5 (`stage2to5Struct` / `stage2to5Flat`)**:
    Maps any well-formed `≤ 6`-local `GridPauliInt` of radius `≤ 22`, degree `≤ 6000`, and gap `≥ 4`
    to a well-formed `RealXZInt` of radius `≤ R4_piddock`, linear vertex/edge counts, polynomial
    `realXZHamNorm` and threshold magnitudes, gap `≥ 4`, and exact YES/NO ground-energy soundness! -/
theorem stage2to5_spec :
    ∃ (C_S25 : ℝ), 0 < C_S25 ∧
      ∀ (G0 : GridPauliInt) (hwf0 : G0.WellFormed),
        (∀ t ∈ G0.toPauliXZHam hwf0, t.ops.length ≤ 6) →
        HasTermRadius (G0.toPauliXZHam hwf0) (G0.posFn hwf0) 22 →
        (∀ q : Fin G0.N, pauliTermDeg (G0.toPauliXZHam hwf0) q ≤ 6000) →
        G0.alpha + 4 ≤ G0.beta →
        let Rz := stage2to5Struct G0
        stage2to5Flat (gridPauliIntToNatList G0) = realXZIntToNatList Rz ∧
        ∃ hwf : Rz.WellFormed,
          Rz.N ≤ G0.N + 1111 * G0.terms.length ∧
          Rz.twoLocal.length ≤ 2000 * G0.terms.length ∧
          (∀ e ∈ (Rz.toRealXZHam hwf).twoLocal,
            |(Rz.posFn hwf e.u).1 - (Rz.posFn hwf e.v).1| ≤ (R4_piddock : ℤ) ∧
            |(Rz.posFn hwf e.u).2 - (Rz.posFn hwf e.v).2| ≤ (R4_piddock : ℤ)) ∧
          realXZHamNorm (Rz.toRealXZHam hwf) ≤
            C_S25 * (pauliHamNorm (G0.toPauliXZHam hwf0) + (G0.terms.length : ℝ) + 1) ^ 6561 ∧
          Rz.alpha + 4 ≤ Rz.beta ∧
          (Rz.alpha.natAbs : ℝ) ≤
            C_S25 * (pauliHamNorm (G0.toPauliXZHam hwf0) + (G0.terms.length : ℝ) + (G0.alpha.natAbs : ℝ) + (G0.beta.natAbs : ℝ) + 1) ^ 6561 ∧
          (Rz.beta.natAbs : ℝ) ≤
            C_S25 * (pauliHamNorm (G0.toPauliXZHam hwf0) + (G0.terms.length : ℝ) + (G0.alpha.natAbs : ℝ) + (G0.beta.natAbs : ℝ) + 1) ^ 6561 ∧
          (QMC.Reduction.groundEnergy (pauliXZHamMat (G0.toPauliXZHam hwf0)) ≤ (G0.alpha : ℝ) →
            QMC.Reduction.groundEnergy (Rz.toRealXZHam hwf).toMatrix ≤ (Rz.alpha : ℝ)) ∧
          ((G0.beta : ℝ) ≤ QMC.Reduction.groundEnergy (pauliXZHamMat (G0.toPauliXZHam hwf0)) →
            (Rz.beta : ℝ) ≤ QMC.Reduction.groundEnergy (Rz.toRealXZHam hwf).toMatrix) := by
  -- Keep stage constants opaque so `whnf` never expands `((10^17)^9)^9^9`!
  obtain ⟨c17, hc17⟩ : ∃ x : ℝ, x = (10 ^ 17 : ℝ) := ⟨_, rfl⟩
  have hc17_ge1 : 1 ≤ c17 := by rw [hc17]; norm_num
  obtain ⟨A1, hA1⟩ : ∃ x : ℝ, x = c17 + 12 := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ x : ℝ, x = c17 * A1 ^ 9 + 102 := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ x : ℝ, x = c17 * A2 ^ 9 + 1002 := ⟨_, rfl⟩
  obtain ⟨C_S25, hCS⟩ : ∃ x : ℝ, x = 2000000 * c17 * A3 ^ 9 := ⟨_, rfl⟩
  have hA1_ge1 : 1 ≤ A1 := by linarith only [hA1, hc17_ge1]
  have hA2_ge1 : 1 ≤ A2 := by
    have : 1 ≤ c17 * A1 ^ 9 := one_le_mul_of_one_le_of_one_le hc17_ge1 (one_le_pow₀ hA1_ge1)
    linarith only [hA2, this]
  have hA3_ge1 : 1 ≤ A3 := by
    have : 1 ≤ c17 * A2 ^ 9 := one_le_mul_of_one_le_of_one_le hc17_ge1 (one_le_pow₀ hA2_ge1)
    linarith only [hA3, this]
  have hCS_pos : 0 < C_S25 := by
    have : 1 ≤ c17 * A3 ^ 9 := one_le_mul_of_one_le_of_one_le hc17_ge1 (one_le_pow₀ hA3_ge1)
    linarith only [hCS, this]
  refine ⟨C_S25, hCS_pos, fun G0 hwf0 h6 hrad0 hdeg0 hgap0 => ?_⟩
  refine ⟨stage2to5Flat_enc G0 hwf0 h6 hrad0 hdeg0 hgap0, ?_⟩
  set G1 := splitPauliRoundStruct 4 6000 false G0
  set G2 := splitPauliRoundStruct 3 36000 false G1
  set G3 := splitPauliRoundStruct 2 216000 true G2
  set Rz := pauli2ToRealXZStruct 1296000 G3
  -- Round 1 (`6 → 4`)
  obtain ⟨hwf1, hN1, hT1, h4, hrad1, hdeg1, hnorm1, hsp1⟩ :=
    splitPauliRoundStruct_spec 4 6000 22 false G0 hwf0 (by decide) h6 hrad0 hdeg0 (by omega)
  change G1.WellFormed at hwf1; change G1.N ≤ G0.N + G0.terms.length at hN1; change G1.terms.length ≤ 10 * G0.terms.length at hT1
  obtain ⟨hdiff1, hK1_ge1, ha1_bd, hb1_bd, hY1, hN1_sp⟩ := hsp1 (by omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hdiff1 hK1_ge1 ha1_bd hb1_bd
  change G1.beta - G1.alpha = _ at hdiff1; change G1.alpha.natAbs ≤ _ at ha1_bd; change G1.beta.natAbs ≤ _ at hb1_bd
  have hK1_16 : (16 : ℤ) ≤ (4 * (((G0.terms.map fun t => t.coeff.natAbs).sum + G0.terms.length + 1 : ℕ) : ℤ)) ^ 2 := by
    have h1 : (1 : ℤ) ≤ ((G0.terms.map fun t => t.coeff.natAbs).sum + G0.terms.length + 1 : ℕ) := by omega
    nlinarith only [h1]
  have hgap1 : G1.alpha + 4 ≤ G1.beta := by nlinarith only [hdiff1, hK1_16, hgap0]
  have hdeg1' : ∀ q, pauliTermDeg (G1.toPauliXZHam hwf1) q ≤ 36000 := fun q => le_trans (hdeg1 q) (by decide)
  -- Round 2 (`4 → 3`)
  obtain ⟨hwf2, hN2, hT2, h3, hrad2, hdeg2, hnorm2, hsp2⟩ :=
    splitPauliRoundStruct_spec 3 36000 _ false G1 hwf1 (by decide) (by simpa using h4) hrad1 hdeg1' (by omega)
  change G2.WellFormed at hwf2; change G2.N ≤ G1.N + G1.terms.length at hN2; change G2.terms.length ≤ 10 * G1.terms.length at hT2
  obtain ⟨hdiff2, hK2_ge1, ha2_bd, hb2_bd, hY2, hN2_sp⟩ := hsp2 (by omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hdiff2 hK2_ge1 ha2_bd hb2_bd
  change G2.beta - G2.alpha = _ at hdiff2; change G2.alpha.natAbs ≤ _ at ha2_bd; change G2.beta.natAbs ≤ _ at hb2_bd
  have hK2_16 : (16 : ℤ) ≤ (4 * (((G1.terms.map fun t => t.coeff.natAbs).sum + G1.terms.length + 1 : ℕ) : ℤ)) ^ 2 := by
    have h1 : (1 : ℤ) ≤ ((G1.terms.map fun t => t.coeff.natAbs).sum + G1.terms.length + 1 : ℕ) := by omega
    nlinarith only [h1]
  have hgap2 : G2.alpha + 4 ≤ G2.beta := by nlinarith only [hdiff2, hK2_16, hgap1]
  have hdeg2' : ∀ q, pauliTermDeg (G2.toPauliXZHam hwf2) q ≤ 216000 := fun q => le_trans (hdeg2 q) (by decide)
  -- Round 3 (`3 → 2`)
  obtain ⟨hwf3, hN3, hT3, h2, hrad3, hdeg3, hnorm3, hsp3⟩ :=
    splitPauliRoundStruct_spec 2 216000 _ true G2 hwf2 trivial (by simpa using h3) hrad2 hdeg2' (by omega)
  change G3.WellFormed at hwf3; change G3.N ≤ G2.N + G2.terms.length at hN3; change G3.terms.length ≤ 10 * G2.terms.length at hT3
  obtain ⟨hdiff3, hK3_ge1, ha3_bd, hb3_bd, hY3, hN3_sp⟩ := hsp3 (by omega)
  simp only [↓reduceIte] at hdiff3 hK3_ge1 ha3_bd hb3_bd
  change G3.beta - G3.alpha = _ at hdiff3; change G3.alpha.natAbs ≤ _ at ha3_bd; change G3.beta.natAbs ≤ _ at hb3_bd
  have hK3_16 : (16 : ℤ) ≤ 6 * (4 * (((G2.terms.map fun t => t.coeff.natAbs).sum + G2.terms.length + 1 : ℕ) : ℤ)) ^ 2 := by
    have h1 : (1 : ℤ) ≤ ((G2.terms.map fun t => t.coeff.natAbs).sum + G2.terms.length + 1 : ℕ) := by omega
    nlinarith only [h1]
  have hgap3 : G3.alpha + 4 ≤ G3.beta := by nlinarith only [hdiff3, hK3_16, hgap2]
  have hdeg3' : ∀ q, pauliTermDeg (G3.toPauliXZHam hwf3) q ≤ 1296000 := fun q => le_trans (hdeg3 q) (by decide)
  -- Round 4 (`2 → RealXZInt`)
  obtain ⟨hwf4, hN4, htwo4, hrad4, hnorm4, hdiff4, hK4_ge1, ha4_bd, hb4_bd, hY4, hN4_sp⟩ :=
    pauli2ToRealXZStruct_spec 1296000 _ G3 hwf3 (by simpa using h2) hrad3 hdeg3' (by omega)
  change Rz.WellFormed at hwf4; change Rz.N ≤ G3.N + G3.terms.length at hN4; change Rz.twoLocal.length ≤ 2 * G3.terms.length at htwo4
  change Rz.beta - Rz.alpha = _ at hdiff4; change Rz.alpha.natAbs ≤ _ at ha4_bd; change Rz.beta.natAbs ≤ _ at hb4_bd
  change realXZHamNorm (Rz.toRealXZHam hwf4) ≤ _ at hnorm4
  change (∀ e ∈ (Rz.toRealXZHam hwf4).twoLocal,
    |(Rz.posFn hwf4 e.u).1 - (Rz.posFn hwf4 e.v).1| ≤ (R4_piddock : ℤ) ∧
    |(Rz.posFn hwf4 e.u).2 - (Rz.posFn hwf4 e.v).2| ≤ (R4_piddock : ℤ)) at hrad4
  change (QMC.Reduction.groundEnergy (pauliXZHamMat (G3.toPauliXZHam hwf3)) ≤ (G3.alpha : ℝ) → QMC.Reduction.groundEnergy (Rz.toRealXZHam hwf4).toMatrix ≤ (Rz.alpha : ℝ)) at hY4
  change ((G3.beta : ℝ) ≤ QMC.Reduction.groundEnergy (pauliXZHamMat (G3.toPauliXZHam hwf3)) → (Rz.beta : ℝ) ≤ QMC.Reduction.groundEnergy (Rz.toRealXZHam hwf4).toMatrix) at hN4_sp
  change pauliHamNorm (G1.toPauliXZHam hwf1) ≤ _ at hnorm1
  change pauliHamNorm (G2.toPauliXZHam hwf2) ≤ _ at hnorm2
  change pauliHamNorm (G3.toPauliXZHam hwf3) ≤ _ at hnorm3
  change (QMC.Reduction.groundEnergy (pauliXZHamMat (G0.toPauliXZHam hwf0)) ≤ (G0.alpha : ℝ) → QMC.Reduction.groundEnergy (pauliXZHamMat (G1.toPauliXZHam hwf1)) ≤ (G1.alpha : ℝ)) at hY1
  change ((G0.beta : ℝ) ≤ QMC.Reduction.groundEnergy (pauliXZHamMat (G0.toPauliXZHam hwf0)) → (G1.beta : ℝ) ≤ QMC.Reduction.groundEnergy (pauliXZHamMat (G1.toPauliXZHam hwf1))) at hN1_sp
  change (QMC.Reduction.groundEnergy (pauliXZHamMat (G1.toPauliXZHam hwf1)) ≤ (G1.alpha : ℝ) → QMC.Reduction.groundEnergy (pauliXZHamMat (G2.toPauliXZHam hwf2)) ≤ (G2.alpha : ℝ)) at hY2
  change ((G1.beta : ℝ) ≤ QMC.Reduction.groundEnergy (pauliXZHamMat (G1.toPauliXZHam hwf1)) → (G2.beta : ℝ) ≤ QMC.Reduction.groundEnergy (pauliXZHamMat (G2.toPauliXZHam hwf2))) at hN2_sp
  change (QMC.Reduction.groundEnergy (pauliXZHamMat (G2.toPauliXZHam hwf2)) ≤ (G2.alpha : ℝ) → QMC.Reduction.groundEnergy (pauliXZHamMat (G3.toPauliXZHam hwf3)) ≤ (G3.alpha : ℝ)) at hY3
  change ((G2.beta : ℝ) ≤ QMC.Reduction.groundEnergy (pauliXZHamMat (G2.toPauliXZHam hwf2)) → (G3.beta : ℝ) ≤ QMC.Reduction.groundEnergy (pauliXZHamMat (G3.toPauliXZHam hwf3))) at hN3_sp
  have hK4_16 : (16 : ℤ) ≤ (4 * (((G3.terms.map fun t => t.coeff.natAbs).sum + G3.terms.length + 1 : ℕ) : ℤ)) ^ 2 := by
    have h1 : (1 : ℤ) ≤ ((G3.terms.map fun t => t.coeff.natAbs).sum + G3.terms.length + 1 : ℕ) := by omega
    nlinarith only [h1]
  have hgap4 : Rz.alpha + 4 ≤ Rz.beta := by nlinarith only [hdiff4, hK4_16, hgap3]
  have hT2_0 : G2.terms.length ≤ 100 * G0.terms.length := by linarith only [hT1, hT2]
  have hT3_0 : G3.terms.length ≤ 1000 * G0.terms.length := by linarith only [hT2_0, hT3]
  have hN4_fin : Rz.N ≤ G0.N + 1111 * G0.terms.length := by linarith only [hN1, hN2, hN3, hN4, hT1, hT2_0, hT3_0]
  have htwo4_fin : Rz.twoLocal.length ≤ 2000 * G0.terms.length := by linarith only [htwo4, hT3_0]
  have hRz_eq : Rz = stage2to5Struct G0 := rfl
  clear hsp1 hsp2 hsp3 h4 h3 h2 hrad1 hrad2 hrad3 hdeg1 hdeg2 hdeg3 hdeg1' hdeg2' hdeg3' hdiff1 hdiff2 hdiff3 hdiff4 hK1_ge1 hK2_ge1 hK3_ge1 hK4_ge1 hK1_16 hK2_16 hK3_16 hK4_16 hgap1 hgap2 hgap3 hN1 hN2 hN3 hN4 htwo4
  clear_value G1 G2 G3 Rz
  -- Monomial norm & threshold bounds (keeping `B0` opaque!)
  obtain ⟨B0, hB0_eq⟩ : ∃ x : ℝ, x = pauliHamNorm (G0.toPauliXZHam hwf0) + (G0.terms.length : ℝ) + 1 := ⟨_, rfl⟩
  have hB0_ge1 : 1 ≤ B0 := by
    have h0 := pauliHamNorm_nonneg (G0.toPauliXZHam hwf0)
    have h1 : (0 : ℝ) ≤ (G0.terms.length : ℝ) := Nat.cast_nonneg _
    linarith only [hB0_eq, h0, h1]
  have hT0_le_B0 : (G0.terms.length : ℝ) ≤ B0 := by
    have h0 := pauliHamNorm_nonneg (G0.toPauliXZHam hwf0); linarith only [hB0_eq, h0]
  have hB0_pow : ∀ a b, a ≤ b → B0 ^ a ≤ B0 ^ b := fun a b hab => pow_le_pow_right₀ hB0_ge1 hab
  rw [← hc17] at hnorm1 hnorm2 hnorm3 hnorm4
  have hN1_B : pauliHamNorm (G1.toPauliXZHam hwf1) ≤ c17 * B0 ^ 9 := by rw [← hB0_eq] at hnorm1; exact hnorm1
  have hArg1 : pauliHamNorm (G1.toPauliXZHam hwf1) + (G1.terms.length : ℝ) + 1 ≤ A1 * B0 ^ 9 := by
    have hT1R : (G1.terms.length : ℝ) ≤ 10 * B0 := by
      have : (G1.terms.length : ℝ) ≤ 10 * (G0.terms.length : ℝ) := by exact_mod_cast hT1
      linarith only [this, hT0_le_B0]
    have h1 := hB0_pow 0 9 (by decide); simp only [pow_zero] at h1
    have hB := hB0_pow 1 9 (by decide); simp only [pow_one] at hB
    have hB09_nn : 0 ≤ B0 ^ 9 := by positivity
    have hcoef := mul_le_mul_of_nonneg_right (show c17 + 10 + 1 ≤ A1 by linarith only [hA1]) hB09_nn
    linarith only [hN1_B, hT1R, h1, hB, hcoef]
  have hN2_B : pauliHamNorm (G2.toPauliXZHam hwf2) ≤ c17 * A1 ^ 9 * B0 ^ 81 := by
    have hnn : 0 ≤ pauliHamNorm (G1.toPauliXZHam hwf1) + (G1.terms.length : ℝ) + 1 := by
      have := pauliHamNorm_nonneg (G1.toPauliXZHam hwf1); linarith [Nat.cast_nonneg (α := ℝ) G1.terms.length]
    calc _ ≤ c17 * (A1 * B0 ^ 9) ^ 9 := le_trans hnorm2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hArg1 9) (by linarith only [hc17_ge1]))
      _ = c17 * A1 ^ 9 * B0 ^ 81 := by rw [mul_pow, ← pow_mul, mul_assoc]
  have hArg2 : pauliHamNorm (G2.toPauliXZHam hwf2) + (G2.terms.length : ℝ) + 1 ≤ A2 * B0 ^ 81 := by
    have hT2R : (G2.terms.length : ℝ) ≤ 100 * B0 := by
      have : (G2.terms.length : ℝ) ≤ 100 * (G0.terms.length : ℝ) := by exact_mod_cast hT2_0
      linarith only [this, hT0_le_B0]
    have h1 := hB0_pow 0 81 (by decide); simp only [pow_zero] at h1
    have hB := hB0_pow 1 81 (by decide); simp only [pow_one] at hB
    have hB081_nn : 0 ≤ B0 ^ 81 := by positivity
    have hcoef := mul_le_mul_of_nonneg_right (show c17 * A1 ^ 9 + 100 + 1 ≤ A2 by linarith only [hA2]) hB081_nn
    linarith only [hN2_B, hT2R, h1, hB, hcoef]
  have hN3_B : pauliHamNorm (G3.toPauliXZHam hwf3) ≤ c17 * A2 ^ 9 * B0 ^ 729 := by
    have hnn : 0 ≤ pauliHamNorm (G2.toPauliXZHam hwf2) + (G2.terms.length : ℝ) + 1 := by
      have := pauliHamNorm_nonneg (G2.toPauliXZHam hwf2); linarith [Nat.cast_nonneg (α := ℝ) G2.terms.length]
    calc _ ≤ c17 * (A2 * B0 ^ 81) ^ 9 := le_trans hnorm3 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hArg2 9) (by linarith only [hc17_ge1]))
      _ = c17 * A2 ^ 9 * B0 ^ 729 := by rw [mul_pow, ← pow_mul, mul_assoc]
  have hArg3 : pauliHamNorm (G3.toPauliXZHam hwf3) + (G3.terms.length : ℝ) + 1 ≤ A3 * B0 ^ 729 := by
    have hT3R : (G3.terms.length : ℝ) ≤ 1000 * B0 := by
      have : (G3.terms.length : ℝ) ≤ 1000 * (G0.terms.length : ℝ) := by exact_mod_cast hT3_0
      linarith only [this, hT0_le_B0]
    have h1 := hB0_pow 0 729 (by decide); simp only [pow_zero] at h1
    have hB := hB0_pow 1 729 (by decide); simp only [pow_one] at hB
    have hB0729_nn : 0 ≤ B0 ^ 729 := by positivity
    have hcoef := mul_le_mul_of_nonneg_right (show c17 * A2 ^ 9 + 1000 + 1 ≤ A3 by linarith only [hA3]) hB0729_nn
    linarith only [hN3_B, hT3R, h1, hB, hcoef]
  have hN4_B : realXZHamNorm (Rz.toRealXZHam hwf4) ≤ c17 * A3 ^ 9 * B0 ^ 6561 := by
    have hnn : 0 ≤ pauliHamNorm (G3.toPauliXZHam hwf3) + (G3.terms.length : ℝ) + 1 := by
      have := pauliHamNorm_nonneg (G3.toPauliXZHam hwf3); linarith [Nat.cast_nonneg (α := ℝ) G3.terms.length]
    calc _ ≤ c17 * (A3 * B0 ^ 729) ^ 9 := le_trans hnorm4 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hArg3 9) (by linarith only [hc17_ge1]))
      _ = c17 * A3 ^ 9 * B0 ^ 6561 := by rw [mul_pow, ← pow_mul, mul_assoc]
  -- Threshold magnitude bounds via `stage25_Ksc_le_real`!
  set K1n := ((4 * (((G0.terms.map fun t : PauliXZTermInt => t.coeff.natAbs).sum + G0.terms.length + 1 : ℕ) : ℤ)) ^ 2).natAbs
  set K2n := ((4 * (((G1.terms.map fun t : PauliXZTermInt => t.coeff.natAbs).sum + G1.terms.length + 1 : ℕ) : ℤ)) ^ 2).natAbs
  set K3n := (6 * (4 * (((G2.terms.map fun t : PauliXZTermInt => t.coeff.natAbs).sum + G2.terms.length + 1 : ℕ) : ℤ)) ^ 2).natAbs
  set K4n := ((4 * (((G3.terms.map fun t : PauliXZTermInt => t.coeff.natAbs).sum + G3.terms.length + 1 : ℕ) : ℤ)) ^ 2).natAbs
  have hK1R : (K1n : ℝ) ≤ 16 * B0 ^ 2 := by
    have h1 := stage25_Ksc_le_real G0 hwf0 1
    simpa only [Nat.cast_one, one_mul, mul_one, ← hB0_eq] using h1
  have hK2R : (K2n : ℝ) ≤ 16 * (A1 * B0 ^ 9) ^ 2 := by
    have h1 := stage25_Ksc_le_real G1 hwf1 1
    simp only [Nat.cast_one, one_mul, mul_one] at h1
    have hnn : 0 ≤ pauliHamNorm (G1.toPauliXZHam hwf1) + (G1.terms.length : ℝ) + 1 := by
      have := pauliHamNorm_nonneg (G1.toPauliXZHam hwf1); linarith [Nat.cast_nonneg (α := ℝ) G1.terms.length]
    exact le_trans h1 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hArg1 2) (by norm_num))
  have hK3R : (K3n : ℝ) ≤ 96 * (A2 * B0 ^ 81) ^ 2 := by
    have h1 := stage25_Ksc_le_real G2 hwf2 6
    have hnn : 0 ≤ pauliHamNorm (G2.toPauliXZHam hwf2) + (G2.terms.length : ℝ) + 1 := by
      have := pauliHamNorm_nonneg (G2.toPauliXZHam hwf2); linarith [Nat.cast_nonneg (α := ℝ) G2.terms.length]
    have h2 : (16 * ((6 : ℕ) : ℝ)) * (pauliHamNorm (G2.toPauliXZHam hwf2) + (G2.terms.length : ℝ) + 1) ^ 2 ≤ 96 * (A2 * B0 ^ 81) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hArg2 2) (by norm_num : (0 : ℝ) ≤ 96)
      push_cast; linarith only [this]
    exact le_trans h1 h2
  have hK4R : (K4n : ℝ) ≤ 16 * (A3 * B0 ^ 729) ^ 2 := by
    have h1 := stage25_Ksc_le_real G3 hwf3 1
    simp only [Nat.cast_one, one_mul, mul_one] at h1
    have hnn : 0 ≤ pauliHamNorm (G3.toPauliXZHam hwf3) + (G3.terms.length : ℝ) + 1 := by
      have := pauliHamNorm_nonneg (G3.toPauliXZHam hwf3); linarith [Nat.cast_nonneg (α := ℝ) G3.terms.length]
    exact le_trans h1 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hArg3 2) (by norm_num))
  -- Generic 4-step threshold propagation: `x_{i+1} ≤ K_i * (x_i + 1)`
  obtain ⟨B_all, hBall_eq⟩ : ∃ x : ℝ, x = pauliHamNorm (G0.toPauliXZHam hwf0) + (G0.terms.length : ℝ) + (G0.alpha.natAbs : ℝ) + (G0.beta.natAbs : ℝ) + 1 := ⟨_, rfl⟩
  have hB0_le_Ball : B0 ≤ B_all := by
    linarith only [hB0_eq, hBall_eq, Nat.cast_nonneg (α := ℝ) G0.alpha.natAbs, Nat.cast_nonneg (α := ℝ) G0.beta.natAbs]
  have hBall_ge1 : 1 ≤ B_all := le_trans hB0_ge1 hB0_le_Ball
  have hchain_thr : ∀ (x0 x1 x2 x3 x4 : ℕ),
      (x0 : ℝ) ≤ B_all →
      x1 ≤ K1n * (x0 + 1) → x2 ≤ K2n * (x1 + 1) → x3 ≤ K3n * (x2 + 1) → x4 ≤ K4n * (x3 + 1) →
      (x4 : ℝ) ≤ C_S25 * B_all ^ 6561 := fun x0 x1 x2 x3 x4 hx0 h1 h2 h3 h4 => by
    have hBall_pow : ∀ a b, a ≤ b → B_all ^ a ≤ B_all ^ b := fun a b hab => pow_le_pow_right₀ hBall_ge1 hab
    have hB0_p : ∀ k, B0 ^ k ≤ B_all ^ k := fun k => pow_le_pow_left₀ (by linarith only [hB0_ge1]) hB0_le_Ball k
    have hx1 : (x1 : ℝ) ≤ 32 * B_all ^ 3 := by
      have h1R : (x1 : ℝ) ≤ (K1n : ℝ) * ((x0 : ℝ) + 1) := by exact_mod_cast h1
      have hmul := mul_le_mul (le_trans hK1R (mul_le_mul_of_nonneg_left (hB0_p 2) (by norm_num))) (show (x0 : ℝ) + 1 ≤ 2 * B_all by linarith only [hx0, hBall_ge1]) (by positivity) (by positivity)
      calc (x1 : ℝ) ≤ (16 * B_all ^ 2) * (2 * B_all) := le_trans h1R hmul
        _ = 32 * B_all ^ 3 := by ring
    have hx2 : (x2 : ℝ) ≤ 1024 * A1 ^ 2 * B_all ^ 21 := by
      have h2R : (x2 : ℝ) ≤ (K2n : ℝ) * ((x1 : ℝ) + 1) := by exact_mod_cast h2
      have hK2' : (K2n : ℝ) ≤ 16 * A1 ^ 2 * B_all ^ 18 :=
        le_trans hK2R (by rw [mul_pow, ← pow_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_left (hB0_p 18) (by positivity))
      have hx1' : (x1 : ℝ) + 1 ≤ 64 * B_all ^ 3 := by
        have : (1 : ℝ) ≤ B_all ^ 3 := one_le_pow₀ hBall_ge1; linarith only [hx1, this]
      calc (x2 : ℝ) ≤ (16 * A1 ^ 2 * B_all ^ 18) * (64 * B_all ^ 3) := le_trans h2R (mul_le_mul hK2' hx1' (by positivity) (by positivity))
        _ = 1024 * A1 ^ 2 * B_all ^ 21 := by ring
    have hx3 : (x3 : ℝ) ≤ 200000 * A1 ^ 2 * A2 ^ 2 * B_all ^ 183 := by
      have h3R : (x3 : ℝ) ≤ (K3n : ℝ) * ((x2 : ℝ) + 1) := by exact_mod_cast h3
      have hK3' : (K3n : ℝ) ≤ 96 * A2 ^ 2 * B_all ^ 162 :=
        le_trans hK3R (by rw [mul_pow, ← pow_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_left (hB0_p 162) (by positivity))
      have hx2' : (x2 : ℝ) + 1 ≤ 2048 * A1 ^ 2 * B_all ^ 21 := by
        have : (1 : ℝ) ≤ A1 ^ 2 * B_all ^ 21 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA1_ge1) (one_le_pow₀ hBall_ge1)
        linarith only [hx2, this]
      have hmul := le_trans h3R (mul_le_mul hK3' hx2' (by positivity) (by positivity))
      have heq : (96 * A2 ^ 2 * B_all ^ 162) * (2048 * A1 ^ 2 * B_all ^ 21) = 196608 * A1 ^ 2 * A2 ^ 2 * B_all ^ 183 := by ring
      have hnn : 0 ≤ A1 ^ 2 * A2 ^ 2 * B_all ^ 183 := by positivity
      linarith only [hmul, heq, hnn]
    have hx4 : (x4 : ℝ) ≤ 16 * A3 ^ 2 * B_all ^ 1458 * (400000 * A1 ^ 2 * A2 ^ 2 * B_all ^ 183) := by
      have h4R : (x4 : ℝ) ≤ (K4n : ℝ) * ((x3 : ℝ) + 1) := by exact_mod_cast h4
      have hK4' : (K4n : ℝ) ≤ 16 * A3 ^ 2 * B_all ^ 1458 :=
        le_trans hK4R (by rw [mul_pow, ← pow_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_left (hB0_p 1458) (by positivity))
      have hx3' : (x3 : ℝ) + 1 ≤ 400000 * A1 ^ 2 * A2 ^ 2 * B_all ^ 183 := by
        have : (1 : ℝ) ≤ A1 ^ 2 * A2 ^ 2 * B_all ^ 183 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA1_ge1) (one_le_pow₀ hA2_ge1)) (one_le_pow₀ hBall_ge1)
        linarith only [hx3, this]
      exact le_trans h4R (mul_le_mul hK4' hx3' (by positivity) (by positivity))
    have hA1_le_A3 : A1 ≤ A3 := by
      have hA1_le_A2 : A1 ≤ A2 := by
        have h1 : A1 ≤ A1 ^ 9 := by simpa using pow_le_pow_right₀ hA1_ge1 (by decide : 1 ≤ 9)
        have h2 : A1 ^ 9 ≤ c17 * A1 ^ 9 := le_mul_of_one_le_left (by positivity) hc17_ge1
        linarith only [hA2, h1, h2]
      have h1 : A2 ≤ A2 ^ 9 := by simpa using pow_le_pow_right₀ hA2_ge1 (by decide : 1 ≤ 9)
      have h2 : A2 ^ 9 ≤ c17 * A2 ^ 9 := le_mul_of_one_le_left (by positivity) hc17_ge1
      linarith only [hA3, hA1_le_A2, h1, h2]
    have hA2_le_A3 : A2 ≤ A3 := by
      have h1 : A2 ≤ A2 ^ 9 := by simpa using pow_le_pow_right₀ hA2_ge1 (by decide : 1 ≤ 9)
      have h2 : A2 ^ 9 ≤ c17 * A2 ^ 9 := le_mul_of_one_le_left (by positivity) hc17_ge1
      linarith only [hA3, h1, h2]
    have hAprod : A1 ^ 2 * A2 ^ 2 * A3 ^ 2 ≤ A3 ^ 9 := by
      have h1 : A1 ^ 2 ≤ A3 ^ 2 := pow_le_pow_left₀ (by linarith only [hA1_ge1]) hA1_le_A3 2
      have h2 : A2 ^ 2 ≤ A3 ^ 2 := pow_le_pow_left₀ (by linarith only [hA2_ge1]) hA2_le_A3 2
      have h3 : A1 ^ 2 * A2 ^ 2 * A3 ^ 2 ≤ A3 ^ 6 := by
        calc _ ≤ A3 ^ 2 * A3 ^ 2 * A3 ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
          _ = A3 ^ 6 := by ring
      exact le_trans h3 (pow_le_pow_right₀ hA3_ge1 (by decide))
    have hc17_A : 6400000 ≤ 2000000 * c17 := by rw [hc17]; norm_num
    have hstep1 : 16 * A3 ^ 2 * B_all ^ 1458 * (400000 * A1 ^ 2 * A2 ^ 2 * B_all ^ 183) =
        6400000 * (A1 ^ 2 * A2 ^ 2 * A3 ^ 2) * B_all ^ 1641 := by ring
    rw [hstep1] at hx4
    calc (x4 : ℝ) ≤ 6400000 * (A1 ^ 2 * A2 ^ 2 * A3 ^ 2) * B_all ^ 1641 := hx4
      _ ≤ (2000000 * c17) * A3 ^ 9 * B_all ^ 6561 :=
          mul_le_mul (mul_le_mul hc17_A hAprod (by positivity) (by positivity)) (hBall_pow 1641 6561 (by decide)) (by positivity) (by positivity)
      _ = C_S25 * B_all ^ 6561 := by rw [hCS]
  rw [← hRz_eq]
  refine ⟨hwf4, hN4_fin, htwo4_fin, hrad4, ?_, hgap4, ?_, ?_, fun hY => hY4 (hY3 (hY2 (hY1 hY))), fun hN => hN4_sp (hN3_sp (hN2_sp (hN1_sp hN)))⟩
  · rw [← hB0_eq]
    have h1 : c17 * A3 ^ 9 ≤ C_S25 := by rw [hCS, mul_assoc]; exact le_mul_of_one_le_left (by positivity) (by norm_num)
    exact le_trans hN4_B (mul_le_mul_of_nonneg_right h1 (by positivity))
  · rw [← hBall_eq]
    exact hchain_thr G0.alpha.natAbs G1.alpha.natAbs G2.alpha.natAbs G3.alpha.natAbs Rz.alpha.natAbs
      (by have := pauliHamNorm_nonneg (G0.toPauliXZHam hwf0); linarith only [hBall_eq, this, Nat.cast_nonneg (α := ℝ) G0.terms.length, Nat.cast_nonneg (α := ℝ) G0.beta.natAbs])
      ha1_bd ha2_bd ha3_bd ha4_bd
  · rw [← hBall_eq]
    exact hchain_thr G0.beta.natAbs G1.beta.natAbs G2.beta.natAbs G3.beta.natAbs Rz.beta.natAbs
      (by have := pauliHamNorm_nonneg (G0.toPauliXZHam hwf0); linarith only [hBall_eq, this, Nat.cast_nonneg (α := ℝ) G0.terms.length, Nat.cast_nonneg (α := ℝ) G0.alpha.natAbs])
      hb1_bd hb2_bd hb3_bd hb4_bd

end Stage2to5


end QMC.QMA
