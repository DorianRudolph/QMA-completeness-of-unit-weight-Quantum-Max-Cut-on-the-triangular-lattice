import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import QMC.DiamondWires.SpinCell
import QMC.DiamondWires.MatrixAnalysis
import QMC.DiamondWires.ChainDefs
import QMC.DiamondWires.OpenChainGap

/-!
# Spatial Transfer Matrix Contraction, Open-Chain Energy & Distant-Bond Stability

Formalizes Steps 3, 4, 5, and 6 of Section 4.2 (`sec:buffer`) of the paper:

1. **Step 3 — Leading eigenvalue & exponential convergence (`transferMat_pow_rankOne_bound`,
   `transferMat_tensor_rankOne_bound`)**:
   At every doubling scale `n = 4 · 2^j`, `t = 3 n`, the spatial transfer matrix `T_t` has a
   strictly positive leading eigenvalue `λ_t` separated by a uniform exponential gap from all
   other eigenvalues (`|θ_i / λ_t| ≤ e^{-2 c_rate}`), giving trace-norm and operator-norm
   convergence of `(T_t / λ_t)^m` and of `p`-segment tensor products to rank-one projectors.
2. **Step 4 — Bulk and boundary energy (`bulkEnergy`, `boundaryEnergy`,
   `openChainGroundEnergy_asymp`, Eq. `eq:openenergy`)**:
   Convergence of `e_t = -(log λ_t)/t → e` and asymptotic formula
   `E(B_m) = m e + 2 b + O(e^{-c' m})` for every open wire length `m ≥ 1`.
3. **Step 5 — Trace & Gibbs-vs-ground bounds for fixed networks (`fixed_network_trace_bounds`,
   `shifted_partFn_le`, `gibbs_excited_weight_le`, `gibbs_ground_traceNorm_le`)**:
   Doubling-time partition-function bounds, polynomial bounds on shifted traces, excited-weight
   exponential decay, and Gibbs-to-ground trace-norm convergence for gapped networks.
4. **Step 6 — Distant-bond reduced-state comparison across `p` separating wires
   (`distant_bond_expectation_diff_at_doubling`, `distant_bond_reduced_state_diff_at_doubling`,
   `distant_bond_expectation_diff`, `distant_bond_reduced_state_diff`)**:
   Exact Trotter factorization across `p` separating wire segments, doubled-network norm bounds
   via time-reversal conjugation, algebraic rank-one cancellation, and exponential decay of
   reduced-state trace-norm distance across unchanged wire buffers.
-/

namespace QMC.DiamondWires.TransferBuffer

open Matrix BigOperators Finset Filter Topology
open scoped Kronecker
open QMC.DiamondWires QMC.DiamondWires.OpenChainGap

noncomputable section

/-! ## Section 0: Spectral, Gibbs, Trace-Norm, Kronecker & Trotter Utilities -/

/-- Rank-one outer product `|u⟩⟨v|` (definitionally equal to `outer u v`). -/
def ketBra {ι : Type*} (u v : ι → ℂ) : Matrix ι ι ℂ :=
  outer u v

/-- Ground-state energy `E₀(H) = min_i λ_i(H)` of a Hermitian matrix on a nonempty finite index. -/
def hermGroundEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty hH.eigenvalues

/-- Thermal Gibbs density matrix `ρ_H(t) = e^{-t H} / Z_H(t)`. -/
def gibbsState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) : Matrix ι ι ℂ :=
  ((partFn hH t)⁻¹ : ℂ) • hermExp hH t

lemma gibbsState_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (gibbsState hH t).IsHermitian := by
  unfold gibbsState
  rw [Matrix.IsHermitian, conjTranspose_smul, (hermExp_isHermitian hH t).eq]
  simp

lemma hermGroundEnergy_le_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i : ι) :
    hermGroundEnergy hH ≤ hH.eigenvalues i :=
  Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)

lemma exists_eigenvalue_eq_hermGroundEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∃ i : ι, hH.eigenvalues i = hermGroundEnergy hH := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
  exact ⟨i, hi.symm⟩

lemma hermGroundEnergy_mul_normSqG_le_rayleighG {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (v : ι → ℂ) :
    hermGroundEnergy hH * normSqG v ≤ rayleighG H v := by
  obtain ⟨hray, hnorm⟩ := herm_rayleigh_eigenvector hH v
  unfold rayleighG normSqG
  rw [hray, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (hermGroundEnergy_le_eigenvalues hH i) (Complex.normSq_nonneg _)

lemma hermGroundEnergy_le_rayleighG {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {v : ι → ℂ} (hv : normSqG v = 1) :
    hermGroundEnergy hH ≤ rayleighG H v := by
  have h := hermGroundEnergy_mul_normSqG_le_rayleighG hH v
  rwa [hv, mul_one] at h

lemma exists_ground_unit_vec {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∃ v : ι → ℂ, normSqG v = 1 ∧ H *ᵥ v = ((hermGroundEnergy hH : ℝ) : ℂ) • v ∧
      rayleighG H v = hermGroundEnergy hH := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_hermGroundEnergy hH
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let v : ι → ℂ := fun r => U r i
  have hUv : Uᴴ *ᵥ v = Pi.single i 1 := by
    ext k
    have h := congr_fun (congr_fun hU2 k) i
    simpa [Matrix.mul_apply, mulVec, dotProduct, v, Matrix.one_apply, Pi.single_apply] using h
  have hnv : normSqG v = 1 := by
    rw [← normSqG_eq_dotProduct_re]
    have hdot : star v ⬝ᵥ v = (Uᴴ * U) i i := by simp [Matrix.mul_apply, dotProduct, v]
    rw [hdot, hU2]; simp
  have hHv : H *ᵥ v = ((hermGroundEnergy hH : ℝ) : ℂ) • v := by
    have hUDU := herm_spectral_decomp hH
    calc H *ᵥ v
        = (U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ) *ᵥ v := by
            conv_lhs => rw [hUDU]
      _ = U *ᵥ (Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) *ᵥ (Uᴴ *ᵥ v)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = U *ᵥ (Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) *ᵥ Pi.single i 1) := by
            rw [hUv]
      _ = U *ᵥ (((hH.eigenvalues i : ℝ) : ℂ) • Pi.single i 1) := by
            congr 1; ext k; by_cases hki : k = i <;> simp [Matrix.mulVec_diagonal, hki]
      _ = ((hH.eigenvalues i : ℝ) : ℂ) • (U *ᵥ Pi.single i 1) := by rw [Matrix.mulVec_smul]
      _ = ((hermGroundEnergy hH : ℝ) : ℂ) • v := by
            rw [hi]
            exact congrArg (((hermGroundEnergy hH : ℝ) : ℂ) • ·) (funext fun r => by
              simp [mulVec, dotProduct, Pi.single_apply, v])
  have hray : rayleighG H v = hermGroundEnergy hH := by
    unfold rayleighG
    rw [hHv, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, normSqG_eq_dotProduct_re, hnv, mul_one]
  exact ⟨v, hnv, hHv, hray⟩

lemma le_hermGroundEnergy_of_forall_rayleighG {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {E : ℝ}
    (hle : ∀ v : ι → ℂ, normSqG v = 1 → E ≤ rayleighG H v) :
    E ≤ hermGroundEnergy hH := by
  obtain ⟨v, hnv, _, hray⟩ := exists_ground_unit_vec hH
  rw [← hray]
  exact hle v hnv

lemma rayleighG_abs_le_of_opNormBoundGen {ι : Type*} [Fintype ι]
    {V : Matrix ι ι ℂ} {K : ℝ} (hV : opNormBoundGen V K) (v : ι → ℂ) :
    |rayleighG V v| ≤ K * normSqG v := by
  unfold rayleighG
  calc |(star v ⬝ᵥ (V *ᵥ v)).re|
      ≤ ‖star v ⬝ᵥ (V *ᵥ v)‖ := Complex.abs_re_le_norm _
    _ ≤ K * Real.sqrt (normSqG v) * Real.sqrt (normSqG v) := norm_dotProduct_mulVec_le hV v v
    _ = K * (Real.sqrt (normSqG v) * Real.sqrt (normSqG v)) := by ring
    _ = K * normSqG v := by rw [Real.mul_self_sqrt (normSqG_nonneg v)]

lemma abs_hermGroundEnergy_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H H₀ : Matrix ι ι ℂ} (hH : H.IsHermitian) (hH₀ : H₀.IsHermitian)
    {K : ℝ} (hK : opNormBoundGen (H - H₀) K) :
    |hermGroundEnergy hH - hermGroundEnergy hH₀| ≤ K := by
  rw [abs_le]
  constructor
  · have hlb : hermGroundEnergy hH₀ - K ≤ hermGroundEnergy hH := by
      refine le_hermGroundEnergy_of_forall_rayleighG hH fun v hv => ?_
      have h1 := hermGroundEnergy_le_rayleighG hH₀ hv
      have h2 := rayleighG_abs_le_of_opNormBoundGen hK v
      rw [hv, mul_one] at h2
      have hsplit : rayleighG H v = rayleighG H₀ v + rayleighG (H - H₀) v := by
        rw [← rayleighG_add]; congr 1; abel
      linarith [(abs_le.mp h2).1]
    linarith
  · have hub : hermGroundEnergy hH ≤ hermGroundEnergy hH₀ + K := by
      obtain ⟨v, hnv, _, hray₀⟩ := exists_ground_unit_vec hH₀
      have h1 := hermGroundEnergy_le_rayleighG hH hnv
      have h2 := rayleighG_abs_le_of_opNormBoundGen hK v
      rw [hnv, mul_one] at h2
      have hsplit : rayleighG H v = rayleighG H₀ v + rayleighG (H - H₀) v := by
        rw [← rayleighG_add]; congr 1; abel
      linarith [(abs_le.mp h2).2]
    linarith

lemma opNormBoundGen_unitary_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (d : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (hd : ∀ i, |d i| ≤ B) :
    opNormBoundGen (U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ) B := by
  refine ⟨hB, fun v => ?_⟩
  let w : ι → ℂ := Uᴴ *ᵥ v
  have hnw : normSqG w = normSqG v := by
    have hU' : Uᴴᴴ * Uᴴ = 1 := by rwa [conjTranspose_conjTranspose]
    exact normSq_unitary_mulVec hU' v
  have hact : (U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ) *ᵥ v =
      U *ᵥ (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) *ᵥ w) := by
    simp only [w, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [hact, normSq_unitary_mulVec hU2, ← hnw]
  unfold normSqG
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.mulVec_diagonal, map_mul, Complex.normSq_ofReal]
  have hsq : d i * d i ≤ B ^ 2 := by
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
  exact mul_le_mul_of_nonneg_right hsq (Complex.normSq_nonneg _)

lemma traceNorm_unitary_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (_hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (d : ι → ℝ) :
    traceNorm (U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ) = ∑ i : ι, |d i| := by
  set M := U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ
  set Y := U * Matrix.diagonal (fun i => ((|d i| : ℝ) : ℂ)) * Uᴴ
  have hY_herm : Y.IsHermitian := by
    dsimp only [Y]
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    have hdiag : Matrix.diagonal (star fun i => ((|d i| : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => ((|d i| : ℝ) : ℂ)) := by
      ext i j; simp [Matrix.diagonal_apply]
    rw [hdiag, ← Matrix.mul_assoc]
  have hY_psd : ∀ v : ι → ℂ, 0 ≤ rayleighG Y v := fun v => by
    unfold rayleighG
    dsimp only [Y]
    set w : ι → ℂ := Uᴴ *ᵥ v
    have hact : (U * Matrix.diagonal (fun i => ((|d i| : ℝ) : ℂ)) * Uᴴ) *ᵥ v =
        Uᴴᴴ *ᵥ (Matrix.diagonal (fun i => ((|d i| : ℝ) : ℂ)) *ᵥ w) := by
      rw [conjTranspose_conjTranspose]; simp only [w, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    have hdot : star v ⬝ᵥ (Uᴴᴴ *ᵥ (Matrix.diagonal (fun i => ((|d i| : ℝ) : ℂ)) *ᵥ w)) =
        star w ⬝ᵥ (Matrix.diagonal (fun i => ((|d i| : ℝ) : ℂ)) *ᵥ w) := by
      rw [dotProduct_mulVec, ← star_mulVec]
    rw [hact, hdot]
    have h : star w ⬝ᵥ (Matrix.diagonal (fun i => ((|d i| : ℝ) : ℂ)) *ᵥ w) =
        ∑ i : ι, ((|d i| : ℝ) : ℂ) * (star (w i) * w i) := by
      simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    have hsm : star (w i) * w i = ((Complex.normSq (w i) : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
    rw [hsm, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (abs_nonneg _) (Complex.normSq_nonneg _)
  have hY_sq : Y * Y = Mᴴ * M := by
    have hM_herm : M.IsHermitian := by
      dsimp only [M]
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      have hdiag : Matrix.diagonal (star fun i => ((d i : ℝ) : ℂ)) =
          Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) := by
        ext i j; simp [Matrix.diagonal_apply]
      rw [hdiag, ← Matrix.mul_assoc]
    rw [hM_herm.eq]
    dsimp only [Y, M]
    calc U * Matrix.diagonal (fun i => ((|d i| : ℝ) : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => ((|d i| : ℝ) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => ((|d i| : ℝ) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => ((|d i| : ℝ) : ℂ))) * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => ((|d i| : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => ((|d i| : ℝ) : ℂ))) * Uᴴ := by rw [hU2, Matrix.mul_one]
      _ = U * (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => ((d i : ℝ) : ℂ))) * Uᴴ := by
            congr 2; rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
            congr 1; funext i
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← sq, sq_abs]
      _ = U * (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => ((d i : ℝ) : ℂ))) * Uᴴ := by rw [hU2, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ) := by simp [Matrix.mul_assoc]
  have habs : absMat M = Y :=
    (psd_sqrt_unique (isHermitian_conjTranspose_mul_self M) hY_herm
      (fun v => by rw [rayleigh_conjTranspose_mul_self]; exact normSqG_nonneg _)
      hY_psd hY_sq).symm
  unfold traceNorm
  rw [habs]
  dsimp only [Y]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag]

/-- Trace-norm duality for Hermitian matrices on any finite index type:
    if `‖(X * H).trace‖ ≤ C` for all `X` with `opNormBoundGen X 1`, then `traceNorm H ≤ C`. -/
lemma traceNorm_herm_le_of_forall_trace_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {C : ℝ}
    (hbound : ∀ X : Matrix ι ι ℂ, opNormBoundGen X 1 → ‖(X * H).trace‖ ≤ C) :
    traceNorm H ≤ C := by
  let S : Matrix ι ι ℂ := hermFunGen hH (fun x => if 0 ≤ x then (1 : ℝ) else -1)
  have hS_op : opNormBoundGen S 1 :=
    opNormBoundGen_hermFunGen hH _ (by norm_num) fun i => by
      by_cases h : 0 ≤ hH.eigenvalues i <;> simp [h]
  have hSH : S * H = hermFunGen hH abs := by
    conv_lhs => arg 2; rw [← hermFunGen_id hH]
    dsimp only [S]
    rw [hermFunGen_mul]
    congr 1; funext x
    by_cases hx : 0 ≤ x
    · simp [hx, abs_of_nonneg hx]
    · simp [hx, abs_of_neg (lt_of_not_ge hx)]
  have htr : ((S * H).trace).re = traceNorm H := by
    rw [hSH, hermFunGen_trace_re, traceNorm_hermitian hH]
  calc traceNorm H = ((S * H).trace).re := htr.symm
    _ ≤ |((S * H).trace).re| := le_abs_self _
    _ ≤ ‖(S * H).trace‖ := Complex.abs_re_le_norm _
    _ ≤ C := hbound S hS_op

lemma ptraceR_isHermitian {ι κ : Type*} [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.IsHermitian) :
    (ptraceR ρ).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, ptraceR, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congr_fun (congr_fun hρ.eq (i, k)) (j, k)

lemma traceNorm_ptraceR_sub_le_of_forall {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {ρ₁ ρ₂ : Matrix (ι × κ) (ι × κ) ℂ} (h₁ : ρ₁.IsHermitian) (h₂ : ρ₂.IsHermitian) {C : ℝ}
    (hbound : ∀ X : Matrix ι ι ℂ, opNormBoundGen X 1 →
      ‖((X ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ₁).trace - ((X ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ₂).trace‖ ≤ C) :
    traceNorm (ptraceR ρ₁ - ptraceR ρ₂) ≤ C := by
  have hH : (ptraceR ρ₁ - ptraceR ρ₂).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, (ptraceR_isHermitian h₁).eq,
      (ptraceR_isHermitian h₂).eq]
  refine traceNorm_herm_le_of_forall_trace_mul_le hH fun X hX => ?_
  rw [mul_sub, Matrix.trace_sub, ← trace_mul_kron_one, ← trace_mul_kron_one]
  exact hbound X hX

/-- Weyl / Courant–Fischer partition-function monotonicity on arbitrary finite index types. -/
lemma partFn_antitone_of_rayleighG_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hle : ∀ v : ι → ℂ, rayleighG A v ≤ rayleighG B v)
    {t : ℝ} (ht : 0 ≤ t) :
    partFn hB t ≤ partFn hA t := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let A' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ := Matrix.reindex e e A
  let B' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ := Matrix.reindex e e B
  have hA' : A'.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    simp only [A', conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact congr_fun (congr_fun hA.eq (e.symm i)) (e.symm j)
  have hB' : B'.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    simp only [B', conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact congr_fun (congr_fun hB.eq (e.symm i)) (e.symm j)
  have hray_reindex : ∀ (M : Matrix ι ι ℂ) (v : Fin (Fintype.card ι) → ℂ),
      rayleighG (Matrix.reindex e e M) v = rayleighG M (v ∘ e) := fun M v => by
    unfold rayleighG
    apply congrArg Complex.re
    simp only [dotProduct, mulVec, Pi.star_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ => by simp
  have hle' : ∀ v : Fin (Fintype.card ι) → ℂ,
      rayleighG A' v ≤ rayleighG B' v := fun v => by
    rw [hray_reindex A v, hray_reindex B v]; exact hle (v ∘ e)
  have h1 := partFn_antitone_of_rayleigh_le hA' hB' hle' ht
  rw [partFn_reindex e hA t, partFn_reindex e hB t] at h1
  exact h1

lemma partFn_ge_exp_neg_ground {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    Real.exp (-t * hermGroundEnergy hH) ≤ partFn hH t := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_hermGroundEnergy hH
  rw [← hi]
  exact Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)

lemma partFn_add_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (c t : ℝ) :
    have hc : (H + (c : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_one, hH.eq]; simp
    partFn hc t = Real.exp (-t * c) * partFn hH t := by
  intro hc
  rw [partFn_eq_trace_re, partFn_eq_trace_re]
  have hexp : hermExp hc t = ((Real.exp (-t * c) : ℝ) : ℂ) • hermExp hH t := by
    set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
    have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hdiag : H + (c : ℂ) • (1 : Matrix ι ι ℂ) =
        U * Matrix.diagonal (fun i => ((hH.eigenvalues i + c : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [herm_spectral_decomp hH]
      have h1 : (c : ℂ) • (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ : ι => (c : ℂ)) * Uᴴ := by
        have hd : Matrix.diagonal (fun _ : ι => (c : ℂ)) = (c : ℂ) • (1 : Matrix ι ι ℂ) := by
          ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
        rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
      rw [h1, ← add_mul, ← mul_add]
      congr 2; ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp
    rw [hermExp_eq_matrix_exp]
    let Uu : (Matrix ι ι ℂ)ˣ := ⟨U, Uᴴ, hU1, hU2⟩
    have hscale : (-t : ℂ) • (H + (c : ℂ) • (1 : Matrix ι ι ℂ)) =
        (Uu : Matrix ι ι ℂ) * Matrix.diagonal (fun i => ((-t * (hH.eigenvalues i + c) : ℝ) : ℂ)) *
          (↑Uu⁻¹ : Matrix ι ι ℂ) := by
      rw [hdiag, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hscale, Matrix.exp_units_conj, Matrix.exp_diagonal]
    have hpi_exp : ∀ (v : ι → ℂ) (i : ι), NormedSpace.exp v i = Complex.exp (v i) := by
      intro v i
      rw [NormedSpace.exp_eq_tsum_rat, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_rat]
      have hs : Summable (fun n : ℕ => ((Nat.factorial n : ℚ)⁻¹) • v ^ n) := by
        rw [Pi.summable]; intro k
        simpa [Pi.smul_apply, Pi.pow_apply] using (NormedSpace.expSeries_summable' (𝕂 := ℚ) (v k))
      exact (Pi.hasSum.mp hs.hasSum i).tsum_eq.symm.trans (by simp [Pi.smul_apply, Pi.pow_apply])
    change U * Matrix.diagonal (NormedSpace.exp _) * Uᴴ =
      ((Real.exp (-t * c) : ℝ) : ℂ) •
        (U * Matrix.diagonal (fun i => ((Real.exp (-t * hH.eigenvalues i) : ℝ) : ℂ)) * Uᴴ)
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with hij
    · subst hij
      rw [hpi_exp, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; ring
    · simp
  rw [hexp, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

lemma partFn_perturbation_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H H₀ : Matrix ι ι ℂ} (hH : H.IsHermitian) (hH₀ : H₀.IsHermitian)
    {K : ℝ} (hK : opNormBoundGen (H - H₀) K) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t * K) * partFn hH₀ t ≤ partFn hH t ∧
    partFn hH t ≤ Real.exp (t * K) * partFn hH₀ t := by
  have hplus : (H₀ + (K : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_one, hH₀.eq]; simp
  have hminus : (H₀ + ((-K : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_one, hH₀.eq]; simp
  have h1 : ∀ v : ι → ℂ, rayleighG H v ≤ rayleighG (H₀ + (K : ℂ) • 1) v := fun v => by
    rw [rayleighG_add, rayleighG_real_smul]
    have h1v : rayleighG (1 : Matrix ι ι ℂ) v = normSqG v := by
      unfold rayleighG; rw [one_mulVec, normSqG_eq_dotProduct_re]
    rw [h1v]
    have hsplit : rayleighG H v = rayleighG H₀ v + rayleighG (H - H₀) v := by
      rw [← rayleighG_add]; congr 1; abel
    have hb := rayleighG_abs_le_of_opNormBoundGen hK v
    linarith [(abs_le.mp hb).2]
  have h2 : ∀ v : ι → ℂ, rayleighG (H₀ + ((-K : ℝ) : ℂ) • 1) v ≤ rayleighG H v := fun v => by
    rw [rayleighG_add, rayleighG_real_smul]
    have h1v : rayleighG (1 : Matrix ι ι ℂ) v = normSqG v := by
      unfold rayleighG; rw [one_mulVec, normSqG_eq_dotProduct_re]
    rw [h1v]
    have hsplit : rayleighG H v = rayleighG H₀ v + rayleighG (H - H₀) v := by
      rw [← rayleighG_add]; congr 1; abel
    have hb := rayleighG_abs_le_of_opNormBoundGen hK v
    linarith [(abs_le.mp hb).1]
  constructor
  · have hle := partFn_antitone_of_rayleighG_le hH hplus h1 ht
    rwa [partFn_add_scalar hH₀ K t] at hle
  · have hle := partFn_antitone_of_rayleighG_le hminus hH h2 ht
    rw [partFn_add_scalar hH₀ (-K) t] at hle
    simpa [mul_neg, neg_neg] using hle

/-! ### Kronecker Sums, Dependent Pi-Products & Their Exponentials / Partition Functions -/

/-- Kronecker sum `H₁ ⊗ I + I ⊗ H₂`. -/
def kronSum {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (H₁ : Matrix ι₁ ι₁ ℂ) (H₂ : Matrix ι₂ ι₂ ℂ) : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
  H₁ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) + (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ H₂

lemma kronSum_isHermitian {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {H₁ : Matrix ι₁ ι₁ ℂ} {H₂ : Matrix ι₂ ι₂ ℂ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) :
    (kronSum H₁ H₂).IsHermitian := by
  unfold kronSum
  rw [Matrix.IsHermitian, conjTranspose_add, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, conjTranspose_one, conjTranspose_one, h₁.eq, h₂.eq]

lemma hermExp_kronSum {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {H₁ : Matrix ι₁ ι₁ ℂ} {H₂ : Matrix ι₂ ι₂ ℂ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (τ : ℝ) :
    hermExp (kronSum_isHermitian h₁ h₂) τ = hermExp h₁ τ ⊗ₖ hermExp h₂ τ := by
  set U₁ : Matrix ι₁ ι₁ ℂ := (h₁.eigenvectorUnitary : Matrix ι₁ ι₁ ℂ)
  set U₂ : Matrix ι₂ ι₂ ℂ := (h₂.eigenvectorUnitary : Matrix ι₂ ι₂ ℂ)
  have hU₁1 : U₁ * U₁ᴴ = 1 := Unitary.coe_mul_star_self h₁.eigenvectorUnitary
  have hU₁2 : U₁ᴴ * U₁ = 1 := Unitary.coe_star_mul_self h₁.eigenvectorUnitary
  have hU₂1 : U₂ * U₂ᴴ = 1 := Unitary.coe_mul_star_self h₂.eigenvectorUnitary
  have hU₂2 : U₂ᴴ * U₂ = 1 := Unitary.coe_star_mul_self h₂.eigenvectorUnitary
  set U : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ := U₁ ⊗ₖ U₂
  have hU1 : U * Uᴴ = 1 := by
    dsimp [U]; rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU₁1, hU₂1,
      Matrix.one_kronecker_one]
  have hU2 : Uᴴ * U = 1 := by
    dsimp [U]; rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU₁2, hU₂2,
      Matrix.one_kronecker_one]
  have hdiag : kronSum H₁ H₂ =
      U * Matrix.diagonal (fun p : ι₁ × ι₂ => ((h₁.eigenvalues p.1 + h₂.eigenvalues p.2 : ℝ) : ℂ)) * Uᴴ := by
    have hD1 : H₁ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) =
        U * Matrix.diagonal (fun p : ι₁ × ι₂ => ((h₁.eigenvalues p.1 : ℝ) : ℂ)) * Uᴴ := by
      have h12 : (1 : Matrix ι₂ ι₂ ℂ) = U₂ * (1 : Matrix ι₂ ι₂ ℂ) * U₂ᴴ := by
        rw [Matrix.mul_one, hU₂1]
      calc H₁ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)
          = (U₁ * Matrix.diagonal (fun i => ((h₁.eigenvalues i : ℝ) : ℂ)) * U₁ᴴ) ⊗ₖ
              (U₂ * (1 : Matrix ι₂ ι₂ ℂ) * U₂ᴴ) := by
              rw [← herm_spectral_decomp h₁, ← h12]
        _ = U * (Matrix.diagonal (fun i => ((h₁.eigenvalues i : ℝ) : ℂ)) ⊗ₖ
              (1 : Matrix ι₂ ι₂ ℂ)) * Uᴴ := by
              dsimp only [U]
              rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        _ = U * Matrix.diagonal (fun p : ι₁ × ι₂ => ((h₁.eigenvalues p.1 : ℝ) : ℂ)) * Uᴴ := by
              congr 2; ext ⟨a, b⟩ ⟨c, d⟩
              simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply]
              by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2]
    have hD2 : (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ H₂ =
        U * Matrix.diagonal (fun p : ι₁ × ι₂ => ((h₂.eigenvalues p.2 : ℝ) : ℂ)) * Uᴴ := by
      have h11 : (1 : Matrix ι₁ ι₁ ℂ) = U₁ * (1 : Matrix ι₁ ι₁ ℂ) * U₁ᴴ := by
        rw [Matrix.mul_one, hU₁1]
      calc (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ H₂
          = (U₁ * (1 : Matrix ι₁ ι₁ ℂ) * U₁ᴴ) ⊗ₖ
              (U₂ * Matrix.diagonal (fun j => ((h₂.eigenvalues j : ℝ) : ℂ)) * U₂ᴴ) := by
              rw [← herm_spectral_decomp h₂, ← h11]
        _ = U * ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ
              Matrix.diagonal (fun j => ((h₂.eigenvalues j : ℝ) : ℂ))) * Uᴴ := by
              dsimp only [U]
              rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        _ = U * Matrix.diagonal (fun p : ι₁ × ι₂ => ((h₂.eigenvalues p.2 : ℝ) : ℂ)) * Uᴴ := by
              congr 2; ext ⟨a, b⟩ ⟨c, d⟩
              simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply]
              by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2]
    unfold kronSum
    rw [hD1, hD2, ← add_mul, ← mul_add]
    congr 2; ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.diagonal_apply]; split_ifs <;> simp
  rw [hermExp_eq_matrix_exp]
  let Uu : (Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ)ˣ := ⟨U, Uᴴ, hU1, hU2⟩
  have hscale : (-τ : ℂ) • kronSum H₁ H₂ =
      (Uu : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) *
        Matrix.diagonal (fun p : ι₁ × ι₂ => ((-τ * (h₁.eigenvalues p.1 + h₂.eigenvalues p.2) : ℝ) : ℂ)) *
        (↑Uu⁻¹ : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) := by
    rw [hdiag, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext p q; simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hscale, Matrix.exp_units_conj, Matrix.exp_diagonal]
  have hpi_exp : ∀ (v : ι₁ × ι₂ → ℂ) (p : ι₁ × ι₂), NormedSpace.exp v p = Complex.exp (v p) := by
    intro v p
    rw [NormedSpace.exp_eq_tsum_rat, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_rat]
    have hs : Summable (fun n : ℕ => ((Nat.factorial n : ℚ)⁻¹) • v ^ n) := by
      rw [Pi.summable]; intro k
      simpa [Pi.smul_apply, Pi.pow_apply] using (NormedSpace.expSeries_summable' (𝕂 := ℚ) (v k))
    exact (Pi.hasSum.mp hs.hasSum p).tsum_eq.symm.trans (by simp [Pi.smul_apply, Pi.pow_apply])
  have hdiag_exp : Matrix.diagonal (NormedSpace.exp fun p : ι₁ × ι₂ =>
      ((-τ * (h₁.eigenvalues p.1 + h₂.eigenvalues p.2) : ℝ) : ℂ)) =
      Matrix.diagonal (fun i => ((Real.exp (-τ * h₁.eigenvalues i) : ℝ) : ℂ)) ⊗ₖ
        Matrix.diagonal (fun j => ((Real.exp (-τ * h₂.eigenvalues j) : ℝ) : ℂ)) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.diagonal_apply, Matrix.kroneckerMap_apply]
    by_cases h1 : a = c <;> by_cases h2 : b = d
    · subst h1; subst h2
      simp only [↓reduceIte, hpi_exp]
      rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; ring
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  change U * Matrix.diagonal _ * Uᴴ = hermExp h₁ τ ⊗ₖ hermExp h₂ τ
  rw [hdiag_exp]
  unfold hermExp hermFunGen
  dsimp only [U, U₁, U₂]
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

lemma partFn_kronSum {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {H₁ : Matrix ι₁ ι₁ ℂ} {H₂ : Matrix ι₂ ι₂ ℂ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (t : ℝ) :
    partFn (kronSum_isHermitian h₁ h₂) t = partFn h₁ t * partFn h₂ t := by
  rw [partFn_eq_trace_re, hermExp_kronSum h₁ h₂ t]
  have htr : (hermExp h₁ t ⊗ₖ hermExp h₂ t).trace = (hermExp h₁ t).trace * (hermExp h₂ t).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  rw [htr]
  simp only [hermExp, hermFunGen_trace]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

lemma hermGroundEnergy_kronSum {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {H₁ : Matrix ι₁ ι₁ ℂ} {H₂ : Matrix ι₂ ι₂ ℂ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) :
    hermGroundEnergy (kronSum_isHermitian h₁ h₂) =
      hermGroundEnergy h₁ + hermGroundEnergy h₂ := by
  apply le_antisymm
  · obtain ⟨v₁, hv₁, _, hray₁⟩ := exists_ground_unit_vec h₁
    obtain ⟨v₂, hv₂, _, hray₂⟩ := exists_ground_unit_vec h₂
    let v : ι₁ × ι₂ → ℂ := fun p => v₁ p.1 * v₂ p.2
    have hnv : normSqG v = 1 := by
      unfold normSqG v
      rw [Fintype.sum_prod_type]
      simp_rw [map_mul, ← Finset.mul_sum]
      rw [← Finset.sum_mul]
      change normSqG v₁ * normSqG v₂ = 1
      rw [hv₁, hv₂, mul_one]
    have hray : rayleighG (kronSum H₁ H₂) v = rayleighG H₁ v₁ + rayleighG H₂ v₂ := by
      unfold kronSum
      rw [rayleighG_add]
      have hA : rayleighG (H₁ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) v = rayleighG H₁ v₁ := by
        unfold rayleighG
        have hdot : star v ⬝ᵥ ((H₁ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) *ᵥ v) =
            (star v₁ ⬝ᵥ (H₁ *ᵥ v₁)) * (star v₂ ⬝ᵥ v₂) := by
          simp only [dotProduct, mulVec, Pi.star_apply, v, Matrix.kroneckerMap_apply,
            Matrix.one_apply, star_mul']
          rw [Fintype.sum_prod_type]
          have hin : ∀ a b, ∑ p : ι₁ × ι₂, (H₁ a p.1 * if b = p.2 then 1 else 0) * (v₁ p.1 * v₂ p.2) =
              (∑ c : ι₁, H₁ a c * v₁ c) * v₂ b := fun a b => by
            rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => ?_
            simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte]
            ring
          simp_rw [hin]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [hdot, Complex.mul_re]
        have him : (star v₂ ⬝ᵥ v₂).im = 0 := by
          simp only [dotProduct, Pi.star_apply, Complex.im_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hsm : star (v₂ j) * v₂ j = ((Complex.normSq (v₂ j) : ℝ) : ℂ) := by
            rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
          rw [hsm, Complex.ofReal_im]
        rw [him, mul_zero, sub_zero, normSqG_eq_dotProduct_re, hv₂, mul_one]
      have hB : rayleighG ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ H₂) v = rayleighG H₂ v₂ := by
        unfold rayleighG
        have hdot : star v ⬝ᵥ (((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ H₂) *ᵥ v) =
            (star v₁ ⬝ᵥ v₁) * (star v₂ ⬝ᵥ (H₂ *ᵥ v₂)) := by
          simp only [dotProduct, mulVec, Pi.star_apply, v, Matrix.kroneckerMap_apply,
            Matrix.one_apply, star_mul']
          rw [Fintype.sum_prod_type]
          have hin : ∀ a b, ∑ p : ι₁ × ι₂, ((if a = p.1 then 1 else 0) * H₂ b p.2) * (v₁ p.1 * v₂ p.2) =
              v₁ a * (∑ d : ι₂, H₂ b d * v₂ d) := fun a b => by
            rw [Fintype.sum_prod_type_right, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            ring
          simp_rw [hin]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [hdot, Complex.mul_re]
        have him : (star v₁ ⬝ᵥ v₁).im = 0 := by
          simp only [dotProduct, Pi.star_apply, Complex.im_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hsm : star (v₁ i) * v₁ i = ((Complex.normSq (v₁ i) : ℝ) : ℂ) := by
            rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
          rw [hsm, Complex.ofReal_im]
        rw [him, zero_mul, sub_zero, normSqG_eq_dotProduct_re, hv₁, one_mul]
      rw [hA, hB]
    have hle := hermGroundEnergy_le_rayleighG (kronSum_isHermitian h₁ h₂) hnv
    rw [hray, hray₁, hray₂] at hle
    exact hle
  · refine le_hermGroundEnergy_of_forall_rayleighG (kronSum_isHermitian h₁ h₂) fun v hv => ?_
    unfold kronSum
    rw [rayleighG_add]
    have hA : hermGroundEnergy h₁ * normSqG v ≤ rayleighG (H₁ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) v := by
      have hslice : rayleighG (H₁ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) v =
          ∑ b : ι₂, rayleighG H₁ (fun a => v (a, b)) := by
        unfold rayleighG
        rw [← Complex.re_sum]
        apply congrArg Complex.re
        simp only [dotProduct, mulVec, Pi.star_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        congr 1
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      have hnorm : normSqG v = ∑ b : ι₂, normSqG (fun a => v (a, b)) := by
        unfold normSqG; exact Fintype.sum_prod_type_right _
      rw [hslice, hnorm, Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ => hermGroundEnergy_mul_normSqG_le_rayleighG h₁ _
    have hB : hermGroundEnergy h₂ * normSqG v ≤ rayleighG ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ H₂) v := by
      have hslice : rayleighG ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ H₂) v =
          ∑ a : ι₁, rayleighG H₂ (fun b => v (a, b)) := by
        unfold rayleighG
        rw [← Complex.re_sum]
        apply congrArg Complex.re
        simp only [dotProduct, mulVec, Pi.star_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        congr 1
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hnorm : normSqG v = ∑ a : ι₁, normSqG (fun b => v (a, b)) := by
        unfold normSqG; exact Fintype.sum_prod_type _
      rw [hslice, hnorm, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => hermGroundEnergy_mul_normSqG_le_rayleighG h₂ _
    rw [hv, mul_one] at hA hB
    linarith

lemma partFn_zero_mat {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℝ) :
    partFn (Matrix.isHermitian_zero (n := ι) (α := ℂ)) t = (Fintype.card ι : ℝ) := by
  have h0 : (0 : Matrix ι ι ℂ).IsHermitian := Matrix.isHermitian_zero
  have heig : ∀ i : ι, h0.eigenvalues i = 0 := fun i => by
    set U : Matrix ι ι ℂ := (h0.eigenvectorUnitary : Matrix ι ι ℂ)
    have h := herm_rayleigh_eigenvector h0 (fun r => U r i)
    have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self h0.eigenvectorUnitary
    have hUv : Uᴴ *ᵥ (fun r => U r i) = Pi.single i 1 := by
      ext k; have hc := congr_fun (congr_fun hU2 k) i
      simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply, Pi.single_apply] using hc
    have h1 := h.1
    simp only [Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re] at h1
    change 0 = ∑ k, h0.eigenvalues k * Complex.normSq ((Uᴴ *ᵥ fun r => U r i) k) at h1
    rw [hUv] at h1
    simp [Pi.single_apply] at h1
    exact h1.symm
  unfold partFn
  simp [heig]

lemma hermGroundEnergy_congr {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H₁ H₂ : Matrix ι ι ℂ} (h1 : H₁.IsHermitian) (h2 : H₂.IsHermitian) (heq : H₁ = H₂) :
    hermGroundEnergy h1 = hermGroundEnergy h2 := by
  subst heq; rfl

lemma hermGroundEnergy_zero_mat {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    hermGroundEnergy (Matrix.isHermitian_zero (n := ι) (α := ℂ)) = 0 := by
  apply le_antisymm
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have h := hermGroundEnergy_le_rayleighG (Matrix.isHermitian_zero (n := ι) (α := ℂ))
      (v := Pi.single i 1) (by unfold normSqG; simp [Pi.single_apply])
    simpa [rayleighG] using h
  · refine le_hermGroundEnergy_of_forall_rayleighG _ fun v _ => by simp [rayleighG]

lemma partFn_kron_one {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {H : Matrix ι₁ ι₁ ℂ} (hH : H.IsHermitian) (t : ℝ) :
    have hHk : (H ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, conjTranspose_one, hH.eq]
    partFn hHk t = (Fintype.card ι₂ : ℝ) * partFn hH t := by
  intro hHk
  have heq : H ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) = kronSum H (0 : Matrix ι₂ ι₂ ℂ) := by
    unfold kronSum; simp
  rw [partFn_congr hHk (kronSum_isHermitian hH Matrix.isHermitian_zero) heq t,
    partFn_kronSum hH Matrix.isHermitian_zero t, partFn_zero_mat, mul_comm]

lemma hermGroundEnergy_kron_one {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {H : Matrix ι₁ ι₁ ℂ} (hH : H.IsHermitian) :
    have hHk : (H ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, conjTranspose_one, hH.eq]
    hermGroundEnergy hHk = hermGroundEnergy hH := by
  intro hHk
  have heq : H ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) = kronSum H (0 : Matrix ι₂ ι₂ ℂ) := by
    unfold kronSum; simp
  have h1 := hermGroundEnergy_kronSum hH (Matrix.isHermitian_zero (n := ι₂) (α := ℂ))
  rw [hermGroundEnergy_zero_mat, add_zero] at h1
  rw [hermGroundEnergy_congr hHk (kronSum_isHermitian hH Matrix.isHermitian_zero) heq, h1]

/-- Dependent tensor product of matrices over `r : Fin p`. -/
def piKronDep {p : ℕ} {κ : Fin p → Type*}
    (M : ∀ r : Fin p, Matrix (κ r) (κ r) ℂ) :
    Matrix (∀ r : Fin p, κ r) (∀ r : Fin p, κ r) ℂ :=
  Matrix.of fun u v => ∏ r : Fin p, M r (u r) (v r)

/-- Single-factor operator acting on component `r : Fin p` of `∀ j, κ j`. -/
def piOpAt {p : ℕ} {κ : Fin p → Type*} [∀ r, DecidableEq (κ r)]
    (r : Fin p) (A : Matrix (κ r) (κ r) ℂ) :
    Matrix (∀ j : Fin p, κ j) (∀ j : Fin p, κ j) ℂ :=
  Matrix.of fun u v =>
    if ∀ j : Fin p, j ≠ r → u j = v j then A (u r) (v r) else 0

/-- Sum of single-factor Hamiltonians on `∀ r : Fin p, κ r`. -/
def piSumDep {p : ℕ} {κ : Fin p → Type*} [∀ r, DecidableEq (κ r)]
    (H : ∀ r : Fin p, Matrix (κ r) (κ r) ℂ) :
    Matrix (∀ r : Fin p, κ r) (∀ r : Fin p, κ r) ℂ :=
  ∑ r : Fin p, piOpAt r (H r)

lemma piKronDep_one {p : ℕ} {κ : Fin p → Type*} [∀ r, DecidableEq (κ r)] :
    piKronDep (fun r : Fin p => (1 : Matrix (κ r) (κ r) ℂ)) = 1 := by
  ext u v
  simp only [piKronDep, Matrix.of_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv; simp
  · rw [ite_eq_right huv]
    obtain ⟨r, hr⟩ : ∃ r : Fin p, u r ≠ v r := by
      by_contra hall; push Not at hall; exact huv (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)

lemma piKronDep_mul {p : ℕ} {κ : Fin p → Type*} [∀ r, Fintype (κ r)]
    (M N : ∀ r : Fin p, Matrix (κ r) (κ r) ℂ) :
    piKronDep M * piKronDep N = piKronDep (fun r => M r * N r) := by
  ext u v
  simp only [Matrix.mul_apply, piKronDep, Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun r x => M r (u r) x * N r x (v r))).symm

lemma piKronDep_conjTranspose {p : ℕ} {κ : Fin p → Type*}
    (M : ∀ r : Fin p, Matrix (κ r) (κ r) ℂ) :
    (piKronDep M)ᴴ = piKronDep (fun r => (M r)ᴴ) := by
  ext u v
  simp only [conjTranspose_apply, piKronDep, Matrix.of_apply, star_prod]

lemma piKronDep_trace {p : ℕ} {κ : Fin p → Type*} [∀ r, Fintype (κ r)]
    (M : ∀ r : Fin p, Matrix (κ r) (κ r) ℂ) :
    (piKronDep M).trace = ∏ r : Fin p, (M r).trace := by
  simp only [Matrix.trace, Matrix.diag, piKronDep, Matrix.of_apply]
  exact (Fintype.prod_sum (fun r x => M r x x)).symm

lemma piKronDep_finProd {p : ℕ} {κ : Fin p → Type*} [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)] :
    ∀ {s : ℕ} (F : Fin s → ∀ r : Fin p, Matrix (κ r) (κ r) ℂ),
      finProd (fun ℓ => piKronDep (F ℓ)) = piKronDep (fun r => finProd (fun ℓ => F ℓ r))
  | 0, _ => by simp only [finProd_zero, piKronDep_one]
  | s + 1, F => by
    simp only [finProd_succ]
    rw [piKronDep_finProd (fun ℓ => F ℓ.succ), piKronDep_mul]

lemma piOpAt_eq_piKronDep {p : ℕ} {κ : Fin p → Type*} [∀ r, DecidableEq (κ r)]
    (r : Fin p) (A : Matrix (κ r) (κ r) ℂ) :
    piOpAt r A = piKronDep (fun j => if h : j = r then h ▸ A else 1) := by
  ext u v
  simp only [piOpAt, piKronDep, Matrix.of_apply]
  by_cases hall : ∀ j : Fin p, j ≠ r → u j = v j
  · rw [ite_eq_left hall]
    rw [Finset.prod_eq_single r]
    · simp
    · intro j _ hjr
      rw [dite_eq_right hjr, Matrix.one_apply, ite_eq_left (hall j hjr)]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨j, hjr, hne⟩ := hall
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [dite_eq_right hjr, Matrix.one_apply, ite_eq_right hne]

lemma piOpAt_isHermitian {p : ℕ} {κ : Fin p → Type*} [∀ r, DecidableEq (κ r)]
    (r : Fin p) {A : Matrix (κ r) (κ r) ℂ} (hA : A.IsHermitian) :
    (piOpAt r A).IsHermitian := by
  ext u v
  simp only [conjTranspose_apply, piOpAt, Matrix.of_apply]
  have heq : (∀ j : Fin p, j ≠ r → v j = u j) ↔ (∀ j : Fin p, j ≠ r → u j = v j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  split_ifs with h1 h2 h2
  · exact congr_fun (congr_fun hA.eq (u r)) (v r)
  · exact absurd (heq.mp h1) h2
  · exact absurd (heq.mpr h2) h1
  · exact star_zero ℂ

lemma piSumDep_isHermitian {p : ℕ} {κ : Fin p → Type*} [∀ r, DecidableEq (κ r)]
    {H : ∀ r : Fin p, Matrix (κ r) (κ r) ℂ} (hH : ∀ r, (H r).IsHermitian) :
    (piSumDep H).IsHermitian := by
  unfold piSumDep
  ext u v
  simp only [conjTranspose_apply, Matrix.sum_apply, star_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact congr_fun (congr_fun (piOpAt_isHermitian r (hH r)).eq u) v

lemma hermExp_piSumDep {p : ℕ} {κ : Fin p → Type*} [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)]
    {H : ∀ r : Fin p, Matrix (κ r) (κ r) ℂ} (hH : ∀ r, (H r).IsHermitian) (τ : ℝ) :
    hermExp (piSumDep_isHermitian hH) τ = piKronDep (fun r => hermExp (hH r) τ) := by
  set U0 : ∀ r : Fin p, Matrix (κ r) (κ r) ℂ :=
    fun r => ((hH r).eigenvectorUnitary : Matrix (κ r) (κ r) ℂ)
  have hU0_1 : ∀ r, U0 r * (U0 r)ᴴ = 1 := fun r => Unitary.coe_mul_star_self (hH r).eigenvectorUnitary
  have hU0_2 : ∀ r, (U0 r)ᴴ * U0 r = 1 := fun r => Unitary.coe_star_mul_self (hH r).eigenvectorUnitary
  set U : Matrix (∀ r, κ r) (∀ r, κ r) ℂ := piKronDep U0
  have hU1 : U * Uᴴ = 1 := by
    dsimp [U]; rw [piKronDep_conjTranspose, piKronDep_mul]; simp_rw [hU0_1]; exact piKronDep_one
  have hU2 : Uᴴ * U = 1 := by
    dsimp [U]; rw [piKronDep_conjTranspose, piKronDep_mul]; simp_rw [hU0_2]; exact piKronDep_one
  let D : Matrix (∀ r, κ r) (∀ r, κ r) ℂ :=
    Matrix.diagonal (fun u => ∑ r : Fin p, (((hH r).eigenvalues (u r) : ℝ) : ℂ))
  have hD_eq : D = ∑ r : Fin p, piOpAt r (Matrix.diagonal (fun x => (((hH r).eigenvalues x : ℝ) : ℂ))) := by
    ext u v
    simp only [D, Matrix.diagonal_apply, Matrix.sum_apply, piOpAt, Matrix.of_apply]
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left rfl]
      refine Finset.sum_congr rfl fun r _ => by simp
    · rw [ite_eq_right huv]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hall : ∀ j : Fin p, j ≠ r → u j = v j
      · rw [ite_eq_left hall]
        have hur : u r ≠ v r := fun h => huv (funext fun j =>
          if hj : j = r then hj ▸ h else hall j hj)
        rw [ite_eq_right hur]
      · rw [ite_eq_right hall]
  have hH_diag : piSumDep H = U * D * Uᴴ := by
    rw [hD_eq, Finset.mul_sum, Finset.sum_mul]
    unfold piSumDep
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [piOpAt_eq_piKronDep, piOpAt_eq_piKronDep]
    dsimp only [U]
    rw [piKronDep_conjTranspose, piKronDep_mul, piKronDep_mul]
    congr 1; funext j
    by_cases hjr : j = r
    · subst hjr; simp only [↓reduceDIte]
      exact herm_spectral_decomp (hH j)
    · simp only [dite_eq_right hjr, Matrix.mul_one, hU0_1]
  rw [hermExp_eq_matrix_exp]
  let Uu : (Matrix (∀ r, κ r) (∀ r, κ r) ℂ)ˣ := ⟨U, Uᴴ, hU1, hU2⟩
  have hscale : (-τ : ℂ) • piSumDep H =
      (Uu : Matrix (∀ r, κ r) (∀ r, κ r) ℂ) *
        Matrix.diagonal (fun u => ∑ r : Fin p, ((-τ * (hH r).eigenvalues (u r) : ℝ) : ℂ)) *
        (↑Uu⁻¹ : Matrix (∀ r, κ r) (∀ r, κ r) ℂ) := by
    rw [hH_diag, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext u v
    simp only [D, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with huv
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by push_cast; ring
    · simp
  rw [hscale, Matrix.exp_units_conj, Matrix.exp_diagonal]
  have hpi_exp : ∀ (v : (∀ r, κ r) → ℂ) (u : ∀ r, κ r), NormedSpace.exp v u = Complex.exp (v u) := by
    intro v u
    rw [NormedSpace.exp_eq_tsum_rat, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_rat]
    have hs : Summable (fun n : ℕ => ((Nat.factorial n : ℚ)⁻¹) • v ^ n) := by
      rw [Pi.summable]; intro k
      simpa [Pi.smul_apply, Pi.pow_apply] using (NormedSpace.expSeries_summable' (𝕂 := ℚ) (v k))
    exact (Pi.hasSum.mp hs.hasSum u).tsum_eq.symm.trans (by simp [Pi.smul_apply, Pi.pow_apply])
  have hdiag_exp : Matrix.diagonal (NormedSpace.exp fun u : ∀ r, κ r =>
      ∑ r : Fin p, ((-τ * (hH r).eigenvalues (u r) : ℝ) : ℂ)) =
      piKronDep (fun r => Matrix.diagonal (fun x => ((Real.exp (-τ * (hH r).eigenvalues x) : ℝ) : ℂ))) := by
    ext u v
    simp only [Matrix.diagonal_apply, piKronDep, Matrix.of_apply]
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left rfl, hpi_exp, Complex.exp_sum]
      refine Finset.prod_congr rfl fun r _ => by rw [ite_eq_left rfl, Complex.ofReal_exp]
    · rw [ite_eq_right huv]
      obtain ⟨r, hr⟩ : ∃ r : Fin p, u r ≠ v r := by
        by_contra hall; push Not at hall; exact huv (funext hall)
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)
  change U * Matrix.diagonal _ * Uᴴ = piKronDep (fun r => hermExp (hH r) τ)
  rw [hdiag_exp]
  dsimp only [U]
  rw [piKronDep_conjTranspose, piKronDep_mul, piKronDep_mul]
  rfl

lemma partFn_piSumDep {p : ℕ} {κ : Fin p → Type*} [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)]
    {H : ∀ r : Fin p, Matrix (κ r) (κ r) ℂ} (hH : ∀ r, (H r).IsHermitian) (t : ℝ) :
    partFn (piSumDep_isHermitian hH) t = ∏ r : Fin p, partFn (hH r) t := by
  rw [partFn_eq_trace_re, hermExp_piSumDep hH t, piKronDep_trace]
  have htr : ∀ r : Fin p, (hermExp (hH r) t).trace = ((partFn (hH r) t : ℝ) : ℂ) := fun r => by
    unfold hermExp partFn
    rw [hermFunGen_trace, Complex.ofReal_sum]
  simp_rw [htr, ← Complex.ofReal_prod, Complex.ofReal_re]

lemma hermGroundEnergy_piSumDep {p : ℕ} {κ : Fin p → Type*}
    [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)] [∀ r, Nonempty (κ r)]
    {H : ∀ r : Fin p, Matrix (κ r) (κ r) ℂ} (hH : ∀ r, (H r).IsHermitian) :
    hermGroundEnergy (piSumDep_isHermitian hH) = ∑ r : Fin p, hermGroundEnergy (hH r) := by
  apply le_antisymm
  · have hex : ∀ r : Fin p, ∃ v : κ r → ℂ, normSqG v = 1 ∧ rayleighG (H r) v = hermGroundEnergy (hH r) :=
      fun r => let ⟨v, h1, _, h3⟩ := exists_ground_unit_vec (hH r); ⟨v, h1, h3⟩
    choose vr hvr_norm hvr_ray using hex
    let v : (∀ r : Fin p, κ r) → ℂ := fun u => ∏ r : Fin p, vr r (u r)
    have hnv : normSqG v = 1 := by
      unfold normSqG v
      simp_rw [map_prod]
      rw [(Fintype.prod_sum (fun r x => Complex.normSq (vr r x))).symm]
      refine Finset.prod_eq_one fun r _ => hvr_norm r
    have hray : rayleighG (piSumDep H) v = ∑ r : Fin p, hermGroundEnergy (hH r) := by
      unfold piSumDep rayleighG
      simp_rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← hvr_ray r]
      unfold rayleighG
      have hdot : star v ⬝ᵥ (piOpAt r (H r) *ᵥ v) =
          (star (vr r) ⬝ᵥ (H r *ᵥ vr r)) * ∏ j ∈ Finset.univ.erase r, (star (vr j) ⬝ᵥ vr j) := by
        rw [piOpAt_eq_piKronDep]
        have hact : ∀ u : ∀ j, κ j, (piKronDep (fun j => if h : j = r then h ▸ H r else 1) *ᵥ v) u =
            ∏ j : Fin p, ((if h : j = r then h ▸ H r else (1 : Matrix (κ j) (κ j) ℂ)) *ᵥ vr j) (u j) := by
          intro u
          simp only [mulVec, dotProduct, piKronDep, Matrix.of_apply, v]
          simp_rw [← Finset.prod_mul_distrib]
          exact (Fintype.prod_sum (fun j x =>
            (if h : j = r then h ▸ H r else (1 : Matrix (κ j) (κ j) ℂ)) (u j) x * vr j x)).symm
        simp only [dotProduct, Pi.star_apply]
        simp_rw [hact, v, star_prod, ← Finset.prod_mul_distrib]
        rw [(Fintype.prod_sum (fun j x =>
          star (vr j x) * ((if h : j = r then h ▸ H r else (1 : Matrix (κ j) (κ j) ℂ)) *ᵥ vr j) x)).symm,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hjr : j ≠ r := (Finset.mem_erase.mp hj).1
          simp [dite_eq_right hjr]
      have hrest : ∀ j : Fin p, star (vr j) ⬝ᵥ vr j = 1 := fun j => by
        apply Complex.ext
        · rw [normSqG_eq_dotProduct_re, hvr_norm j, Complex.one_re]
        · simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.one_im]
          refine Finset.sum_eq_zero fun x _ => ?_
          have hsm : star (vr j x) * vr j x = ((Complex.normSq (vr j x) : ℝ) : ℂ) := by
            rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
          rw [hsm, Complex.ofReal_im]
      rw [hdot, Finset.prod_eq_one (fun j _ => hrest j), mul_one]
    have hle := hermGroundEnergy_le_rayleighG (piSumDep_isHermitian hH) hnv
    rwa [hray] at hle
  · refine le_hermGroundEnergy_of_forall_rayleighG (piSumDep_isHermitian hH) fun v hv => ?_
    unfold piSumDep rayleighG
    simp_rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    -- Split `∀ j, κ j` into `κ r × (∀ j : {j // j ≠ r}, κ j)` via `Equiv.piSplitAt`!
    let e : (∀ j : Fin p, κ j) ≃ κ r × (∀ j : {j : Fin p // j ≠ r}, κ j.1) :=
      Equiv.piSplitAt r κ
    have hslice : (star v ⬝ᵥ (piOpAt r (H r) *ᵥ v)).re =
        ∑ rest : (∀ j : {j : Fin p // j ≠ r}, κ j.1),
          rayleighG (H r) (fun x => v (e.symm (x, rest))) := by
      unfold rayleighG
      rw [← Complex.re_sum]
      apply congrArg Complex.re
      simp only [dotProduct, mulVec, Pi.star_apply, piOpAt, Matrix.of_apply]
      rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun rest _ => Finset.sum_congr rfl fun x _ => ?_
      congr 1
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single rest]
      · have hall : ∀ j : Fin p, j ≠ r → e.symm (x, rest) j = e.symm (y, rest) j := fun j hj => by
          simp [e, Equiv.piSplitAt_symm_apply, hj]
        have hx : e.symm (x, rest) r = x := by simp [e]
        have hy : e.symm (y, rest) r = y := by simp [e]
        rw [ite_eq_left hall, hx, hy]
      · intro rest' _ hne
        have hnot : ¬ ∀ j : Fin p, j ≠ r → e.symm (x, rest) j = e.symm (y, rest') j := by
          intro hall; apply hne; funext ⟨j, hj⟩
          have := hall j hj
          simpa [e, Equiv.piSplitAt_symm_apply, hj] using this.symm
        rw [ite_eq_right hnot, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hnorm : normSqG v = ∑ rest : (∀ j : {j : Fin p // j ≠ r}, κ j.1),
        normSqG (fun x => v (e.symm (x, rest))) := by
      unfold normSqG
      rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
    rw [hslice]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun rest _ =>
      hermGroundEnergy_mul_normSqG_le_rayleighG (hH r) (fun x => v (e.symm (x, rest)))
    rw [← Finset.mul_sum, ← hnorm, hv, mul_one] at hsum
    exact hsum

/-- Homogeneous `p`-fold Kronecker product of matrices on `Fin p → ι`. -/
def piKron {p : ℕ} {ι : Type*} (A : Fin p → Matrix ι ι ℂ) :
    Matrix (Fin p → ι) (Fin p → ι) ℂ :=
  piKronDep (κ := fun _ => ι) A

/-- Homogeneous `p`-fold tensor product of vectors on `Fin p → ι`. -/
def piVec {p : ℕ} {ι : Type*} (v : Fin p → ι → ℂ) : (Fin p → ι) → ℂ :=
  fun u => ∏ r : Fin p, v r (u r)

lemma normSqG_piVec {p : ℕ} {ι : Type*} [Fintype ι] (v : Fin p → ι → ℂ) :
    normSqG (piVec v) = ∏ r : Fin p, normSqG (v r) := by
  unfold normSqG piVec
  simp_rw [map_prod]
  exact (Fintype.prod_sum (fun r x => Complex.normSq (v r x))).symm

/-! ### Spin-1/2 Tip Operator Norms & Open-Chain Upper Bound -/

lemma opNormBoundGen_spinHalfComp (α : Fin 3) :
    opNormBoundGen (spinHalfComp α) (1 / 2) := by
  refine ⟨by norm_num, fun v => ?_⟩
  unfold normSqG
  fin_cases α <;>
    simp only [spinHalfComp, spinHalfX, spinHalfY, spinHalfZ, mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', zero_mul, add_zero, zero_add]
  · simp only [map_mul, Complex.normSq_inv, Complex.normSq_ofNat]; ring_nf; exact le_rfl
  · simp only [map_mul, Complex.normSq_neg, Complex.normSq_I, Complex.normSq_inv,
      Complex.normSq_ofNat, one_mul]; ring_nf; exact le_rfl
  · simp only [map_mul, Complex.normSq_neg, Complex.normSq_inv, Complex.normSq_ofNat]; ring_nf; exact le_rfl

lemma opNormBoundGen_leftTipOp (α : Fin 3) :
    opNormBoundGen (leftTipOp α) (1 / 2) := by
  unfold leftTipOp
  have h1 : opNormBoundGen ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 := by
    rw [Matrix.one_kronecker_one]; exact opNormBoundGen_one
  simpa [mul_one] using opNormBoundGen_kron (opNormBoundGen_spinHalfComp α) h1

lemma opNormBoundGen_rightTipOp (α : Fin 3) :
    opNormBoundGen (rightTipOp α) (1 / 2) := by
  unfold rightTipOp
  have h1 := opNormBoundGen_one_kron (ι := Fin 3) (opNormBoundGen_spinHalfComp α)
  exact opNormBoundGen_one_kron (ι := Fin 2) h1

/-- Exact open-chain partition-function upper bound `Y_m(t) ≤ λ_t^m` for all `m ≥ 1` and `t ≥ 0`. -/
lemma openPartFn_le_transferLambda_pow {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    openPartFn m t ≤ (transferLambda t) ^ m := by
  refine le_of_tendsto_of_tendsto' (tendsto_transferMat_pow_freeHist m (by omega) ht)
    ((tendsto_transferNorm ht).pow m) fun s => ?_
  rw [transferMat_pow_freeHist_eq_sum_eig]
  calc ∑ i : HistIdx s, freeHistWeight s t i * ((transferMat_isHermitian s t).eigenvalues i) ^ m
      ≤ ∑ i : HistIdx s, freeHistWeight s t i * (transferNorm s t) ^ m := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (freeHistWeight_nonneg s t i)
        calc ((transferMat_isHermitian s t).eigenvalues i) ^ m
            ≤ |((transferMat_isHermitian s t).eigenvalues i) ^ m| := le_abs_self _
          _ = |(transferMat_isHermitian s t).eigenvalues i| ^ m := abs_pow _ _
          _ ≤ (transferNorm s t) ^ m :=
              pow_le_pow_left₀ (abs_nonneg _) (abs_eig_le_transferNorm s t i) m
    _ = (∑ i : HistIdx s, freeHistWeight s t i) * (transferNorm s t) ^ m :=
        (Finset.sum_mul _ _ _).symm
    _ = (transferNorm s t) ^ m := by rw [sum_freeHistWeight, one_mul]

/-! ### General List-Based Trotter Product Formula Convergence with Observable -/

private lemma ring_pow_sub_pow_aux {R : Type*} [Ring R] (A B : R) :
    ∀ s : ℕ, A ^ s - B ^ s = ∑ k : Fin s, A ^ k.val * (A - B) * B ^ (s - 1 - k.val)
  | 0 => by simp
  | s + 1 => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
    have hsub_eq : ∀ k : Fin s, s - (k.val + 1) = s - 1 - k.val := fun k => by omega
    simp_rw [hsub_eq]
    have hpull : (∑ k : Fin s, A ^ (k.val + 1) * (A - B) * B ^ (s - 1 - k.val)) =
        A * ∑ k : Fin s, A ^ k.val * (A - B) * B ^ (s - 1 - k.val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [pow_succ', mul_assoc, mul_assoc, mul_assoc]
    rw [hpull, ← ring_pow_sub_pow_aux A B s, pow_succ', pow_succ', sub_mul, mul_sub]
    abel

lemma opNormBoundGen_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {M : ℝ} (hA : opNormBoundGen A M) :
    ∀ k : ℕ, opNormBoundGen (A ^ k) (M ^ k)
  | 0 => by simpa using opNormBoundGen_one
  | k + 1 => by rw [pow_succ, pow_succ]; exact opNormBoundGen_mul (opNormBoundGen_pow hA k) hA

lemma opNormBoundGen_sum {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (s : Finset α) (f : α → Matrix ι κ ℂ) (M : α → ℝ)
    (hf : ∀ i ∈ s, opNormBoundGen (f i) (M i)) :
    opNormBoundGen (∑ i ∈ s, f i) (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using opNormBoundGen_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact opNormBoundGen_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma herm_abs_eig_le_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {K : ℝ} (hK : opNormBoundGen H K) (i : ι) :
    |hH.eigenvalues i| ≤ K := by
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let v : ι → ℂ := fun r => U r i
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hnv : normSqG v = 1 := by
    rw [← normSqG_eq_dotProduct_re]
    have hdot : star v ⬝ᵥ v = (Uᴴ * U) i i := by simp [Matrix.mul_apply, dotProduct, v]
    rw [hdot, hU2]; simp
  have hHv : H *ᵥ v = ((hH.eigenvalues i : ℝ) : ℂ) • v := by
    have hUDU := herm_spectral_decomp hH
    have hUv : Uᴴ *ᵥ v = Pi.single i 1 := by
      ext k; have h := congr_fun (congr_fun hU2 k) i
      simpa [Matrix.mul_apply, mulVec, dotProduct, v, Matrix.one_apply, Pi.single_apply] using h
    calc H *ᵥ v = (U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ) *ᵥ v := by
            conv_lhs => rw [hUDU]
      _ = U *ᵥ (Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) *ᵥ Pi.single i 1) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUv]
      _ = U *ᵥ (((hH.eigenvalues i : ℝ) : ℂ) • Pi.single i 1) := by
            congr 1; ext k; by_cases hki : k = i <;> simp [Matrix.mulVec_diagonal, hki]
      _ = ((hH.eigenvalues i : ℝ) : ℂ) • v := by
            rw [Matrix.mulVec_smul]
            exact congrArg (((hH.eigenvalues i : ℝ) : ℂ) • ·) (funext fun r => by
              simp [mulVec, dotProduct, Pi.single_apply, v])
  have hbound := hK.2 v
  rw [hHv, normSq_smul, hnv, mul_one, mul_one, Complex.normSq_ofReal, ← sq, ← sq_abs] at hbound
  nlinarith [abs_nonneg (hH.eigenvalues i), hK.1]

private lemma opNormBoundGen_hermExp_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {K : ℝ} (hK : opNormBoundGen H K)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    opNormBoundGen (hermExp hH τ) (Real.exp (K * τ)) := by
  unfold hermExp
  refine opNormBoundGen_hermFunGen hH _ (Real.exp_pos _).le fun i => ?_
  rw [abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have habs := herm_abs_eig_le_opNorm hH hK i
  have h1 : -(hH.eigenvalues i) ≤ K := by linarith [(abs_le.mp habs).1]
  nlinarith

private lemma opNormBoundGen_hermExp_sub_lin_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {K : ℝ} (hK : opNormBoundGen H K)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτK : τ * K ≤ 1) :
    opNormBoundGen (hermExp hH τ - (1 - (τ : ℂ) • H)) ((3 / 2 * K ^ 2) * τ ^ 2) := by
  have hsub : ∀ f g : ℝ → ℝ, hermFunGen hH f - hermFunGen hH g = hermFunGen hH (fun x => f x - g x) := by
    intro f g; unfold hermFunGen; rw [← sub_mul, ← mul_sub]; congr 2; ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> simp
  have hsmul : ∀ (c : ℝ) (f : ℝ → ℝ), (c : ℂ) • hermFunGen hH f = hermFunGen hH (fun x => c * f x) := by
    intro c f; unfold hermFunGen; rw [← Matrix.smul_mul, ← Matrix.mul_smul]; congr 2; ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]; split_ifs <;> simp
  have hfun : hermExp hH τ - (1 - (τ : ℂ) • H) =
      hermFunGen hH (fun x => Real.exp (-τ * x) - (1 - τ * x)) := by
    have hlin : (1 : Matrix ι ι ℂ) - (τ : ℂ) • H = hermFunGen hH (fun x => 1 - τ * x) := by
      have hid := (hermFunGen_id hH).symm
      have hone := (hermFunGen_one hH).symm
      calc (1 : Matrix ι ι ℂ) - (τ : ℂ) • H
          = hermFunGen hH (fun _ => 1) - (τ : ℂ) • hermFunGen hH id := by rw [← hone, ← hid]
        _ = hermFunGen hH (fun _ => 1) - hermFunGen hH (fun x => τ * id x) := by rw [hsmul]
        _ = hermFunGen hH (fun x => 1 - τ * x) := by rw [hsub]; rfl
    rw [hlin, hermExp, hsub]
  rw [hfun]
  refine opNormBoundGen_hermFunGen hH _ (by positivity) fun i => ?_
  set u := -τ * hH.eigenvalues i
  have hu : |u| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hτ]
    exact le_trans (mul_le_mul_of_nonneg_left (herm_abs_eig_le_opNorm hH hK i) hτ) hτK
  have hb := Real.exp_bound hu (n := 2) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at hb
  have hrew : 1 - τ * hH.eigenvalues i = 1 + u := by dsimp [u]; ring
  rw [hrew]
  refine le_trans hb ?_
  have hsq : |u| ^ 2 ≤ K ^ 2 * τ ^ 2 := by
    rw [sq_abs]
    have habs := herm_abs_eig_le_opNorm hH hK i
    have h2 : (hH.eigenvalues i) ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc (-τ * hH.eigenvalues i) ^ 2 = (hH.eigenvalues i) ^ 2 * τ ^ 2 := by ring
      _ ≤ K ^ 2 * τ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg τ)
  have hc : ((Nat.succ 2 : ℕ) : ℝ) / ((2 : ℝ) * 2) = 3 / 4 := by norm_num
  nlinarith

private lemma opNormBoundGen_list_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Bs : List (Matrix ι ι ℂ)) {K : ℝ} (_hK : 0 ≤ K)
    (hB : ∀ B ∈ Bs, opNormBoundGen B K) {τ : ℝ} (hτ : 0 ≤ τ) :
    opNormBoundGen ((Bs.map fun B => (1 : Matrix ι ι ℂ) - (τ : ℂ) • B).prod)
      (Real.exp ((Bs.length : ℝ) * K * τ)) := by
  induction Bs with
  | nil => simp [opNormBoundGen_one]
  | cons B Bs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hB0 : opNormBoundGen ((1 : Matrix ι ι ℂ) - (τ : ℂ) • B) (Real.exp (K * τ)) := by
      have h1 := opNormBoundGen_smul (τ : ℂ) (hB B (by simp))
      rw [Complex.norm_real, Real.norm_of_nonneg hτ] at h1
      refine opNormBoundGen_mono (opNormBoundGen_sub opNormBoundGen_one h1) ?_
      linarith [Real.add_one_le_exp (K * τ)]
    have hrest := ih (fun B' h' => hB B' (List.mem_cons_of_mem B h'))
    refine opNormBoundGen_mono (opNormBoundGen_mul hB0 hrest) ?_
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr (by ring_nf; exact le_rfl)

private lemma opNormBoundGen_list_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Bs : List (Matrix ι ι ℂ)) {K : ℝ} (_hK : 0 ≤ K)
    (hB : ∀ B ∈ Bs, opNormBoundGen B K) :
    opNormBoundGen Bs.sum ((Bs.length : ℝ) * K) := by
  induction Bs with
  | nil => simpa using opNormBoundGen_zero
  | cons B Bs ih =>
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine opNormBoundGen_mono
      (opNormBoundGen_add (hB B (by simp)) (ih fun B' h' => hB B' (List.mem_cons_of_mem B h'))) ?_
    linarith

private lemma exists_list_one_sub_approx {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Bs : List (Matrix ι ι ℂ)) {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ B ∈ Bs, opNormBoundGen B K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      opNormBoundGen
        ((Bs.map fun B => (1 : Matrix ι ι ℂ) - (τ : ℂ) • B).prod -
          ((1 : Matrix ι ι ℂ) - (τ : ℂ) • Bs.sum))
        (C * τ ^ 2) := by
  induction Bs with
  | nil =>
    exact ⟨0, le_refl 0, fun τ _ _ => by simp [opNormBoundGen_zero]⟩
  | cons B Bs ih =>
    obtain ⟨C', hC'0, hC'⟩ := ih (fun B' h' => hB B' (List.mem_cons_of_mem B h'))
    refine ⟨(1 + K) * C' + (Bs.length : ℝ) * K ^ 2, by positivity, fun τ hτ0 hτ1 => ?_⟩
    set P' := (Bs.map fun B' => (1 : Matrix ι ι ℂ) - (τ : ℂ) • B').prod
    set S' := Bs.sum
    set R' := P' - (1 - (τ : ℂ) • S')
    have hP'_eq : P' = (1 - (τ : ℂ) • S') + R' := by dsimp [R']; abel
    have hsplit : ((B :: Bs).map fun B' => (1 : Matrix ι ι ℂ) - (τ : ℂ) • B').prod -
        ((1 : Matrix ι ι ℂ) - (τ : ℂ) • (B :: Bs).sum) =
        ((1 : Matrix ι ι ℂ) - (τ : ℂ) • B) * R' + ((τ ^ 2 : ℝ) : ℂ) • (B * S') := by
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      change ((1 : Matrix ι ι ℂ) - (τ : ℂ) • B) * P' - (1 - (τ : ℂ) • (B + S')) = _
      rw [hP'_eq]
      simp only [mul_add, mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, sq, Complex.ofReal_mul]
      abel
    rw [hsplit]
    have h1B : opNormBoundGen ((1 : Matrix ι ι ℂ) - (τ : ℂ) • B) (1 + K) := by
      have h0 := opNormBoundGen_smul (τ : ℂ) (hB B (by simp))
      rw [Complex.norm_real, Real.norm_of_nonneg hτ0] at h0
      exact opNormBoundGen_mono (opNormBoundGen_sub opNormBoundGen_one h0) (by nlinarith)
    have hR' := hC' τ hτ0 hτ1
    have hS' := opNormBoundGen_list_sum Bs hK (fun B' h' => hB B' (List.mem_cons_of_mem B h'))
    have hterm1 := opNormBoundGen_mul h1B hR'
    have hterm2 : opNormBoundGen (((τ ^ 2 : ℝ) : ℂ) • (B * S'))
        ((Bs.length : ℝ) * K ^ 2 * τ ^ 2) := by
      have h := opNormBoundGen_smul ((τ ^ 2 : ℝ) : ℂ) (opNormBoundGen_mul (hB B (by simp)) hS')
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg τ)] at h
      exact opNormBoundGen_mono h (by nlinarith)
    exact opNormBoundGen_mono (opNormBoundGen_add hterm1 hterm2) (by ring_nf; exact le_rfl)

/-- General list-based first-order Trotter product formula convergence in trace with observable `Y`:
    `(Y * (e^{-(t/s) H₀} ∏_{B ∈ Bs} (1 - (t/s) B))^s).trace → (Y * e^{-t H}).trace`. -/
lemma tendsto_trotter_list_mul_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H₀ : Matrix ι ι ℂ} (hH₀ : H₀.IsHermitian)
    (Bs : List (Matrix ι ι ℂ))
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hsplit : H = H₀ + Bs.sum)
    (Y : Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s : ℕ =>
      (Y * (hermExp hH₀ (t / (s : ℝ)) *
        (Bs.map fun B => (1 : Matrix ι ι ℂ) - ((t / (s : ℝ) : ℝ) : ℂ) • B).prod) ^ s).trace)
      atTop (nhds ((Y * hermExp hH t).trace)) := by
  set K₀ := hsNorm H₀
  set K := hsNorm H
  set K_B := (Bs.map hsNorm).sum
  have hK₀ : opNormBoundGen H₀ K₀ := opNormBoundGen_of_hsNorm H₀
  have hK : opNormBoundGen H K := opNormBoundGen_of_hsNorm H
  have hK_B0 : 0 ≤ K_B := by
    dsimp only [K_B]
    exact List.sum_nonneg fun x hx => by
      obtain ⟨B, _, rfl⟩ := List.mem_map.mp hx; exact hsNorm_nonneg B
  have hB : ∀ B ∈ Bs, opNormBoundGen B K_B := fun B hBm => by
    refine opNormBoundGen_mono (opNormBoundGen_of_hsNorm B) ?_
    exact List.single_le_sum (fun x hx => by
      obtain ⟨B', _, rfl⟩ := List.mem_map.mp hx; exact hsNorm_nonneg B') (hsNorm B)
      (List.mem_map_of_mem hBm)
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_list_one_sub_approx Bs hK_B0 hB
  set M := max K (K₀ + (Bs.length : ℝ) * K_B)
  have hM0 : 0 ≤ M := le_trans hK.1 (le_max_left _ _)
  have hSB : opNormBoundGen Bs.sum ((Bs.length : ℝ) * K_B) := opNormBoundGen_list_sum Bs hK_B0 hB
  set K_max := max (max K₀ K) 1
  have hKmax_pos : 0 < K_max := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  set C₀ := 3 / 2 * K₀ ^ 2
  set C_H := 3 / 2 * K ^ 2
  set C_step := (1 + K₀) * C₁ + C₀ * (1 + (Bs.length : ℝ) * K_B) + C₀ * C₁ +
    K₀ * ((Bs.length : ℝ) * K_B) + C_H
  have hCstep0 : 0 ≤ C_step := by
    have h1 : 0 ≤ K₀ := hK₀.1
    have h2 : 0 ≤ K := hK.1
    dsimp only [C_step, C₀, C_H]; positivity
  have hstep_err : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 / K_max →
      opNormBoundGen
        (hermExp hH₀ τ * (Bs.map fun B => (1 : Matrix ι ι ℂ) - (τ : ℂ) • B).prod - hermExp hH τ)
        (C_step * τ ^ 2) := by
    intro τ hτ0 hτ1
    have hτ_le1 : τ ≤ 1 := le_trans hτ1 (by rw [div_le_one hKmax_pos]; exact le_max_right _ _)
    have hτK₀ : τ * K₀ ≤ 1 := by
      have hle : K₀ ≤ K_max := le_trans (le_max_left _ _) (le_max_left _ _)
      calc τ * K₀ ≤ (1 / K_max) * K_max := mul_le_mul hτ1 hle hK₀.1 (by positivity)
        _ = 1 := one_div_mul_cancel hKmax_pos.ne'
    have hτK : τ * K ≤ 1 := by
      have hle : K ≤ K_max := le_trans (le_max_right _ _) (le_max_left _ _)
      calc τ * K ≤ (1 / K_max) * K_max := mul_le_mul hτ1 hle hK.1 (by positivity)
        _ = 1 := one_div_mul_cancel hKmax_pos.ne'
    set R₀ := hermExp hH₀ τ - (1 - (τ : ℂ) • H₀)
    set R₁ := (Bs.map fun B => (1 : Matrix ι ι ℂ) - (τ : ℂ) • B).prod - (1 - (τ : ℂ) • Bs.sum)
    set R_H := hermExp hH τ - (1 - (τ : ℂ) • H)
    have hR₀ := opNormBoundGen_hermExp_sub_lin_aux hH₀ hK₀ hτ0 hτK₀
    have hR₁ := hC₁ τ hτ0 hτ_le1
    have hRH := opNormBoundGen_hermExp_sub_lin_aux hH hK hτ0 hτK
    have halg : hermExp hH₀ τ * (Bs.map fun B => (1 : Matrix ι ι ℂ) - (τ : ℂ) • B).prod -
        hermExp hH τ =
        (1 - (τ : ℂ) • H₀) * R₁ + R₀ * (1 - (τ : ℂ) • Bs.sum) + R₀ * R₁ +
          ((τ ^ 2 : ℝ) : ℂ) • (H₀ * Bs.sum) - R_H := by
      have hE0 : hermExp hH₀ τ = (1 - (τ : ℂ) • H₀) + R₀ := by dsimp [R₀]; abel
      have hP1 : (Bs.map fun B => (1 : Matrix ι ι ℂ) - (τ : ℂ) • B).prod =
          (1 - (τ : ℂ) • Bs.sum) + R₁ := by dsimp [R₁]; abel
      have hEH : hermExp hH τ = (1 - (τ : ℂ) • H) + R_H := by dsimp [R_H]; abel
      rw [hE0, hP1, hEH, hsplit]
      change ((1 - (τ : ℂ) • H₀) + R₀) * ((1 - (τ : ℂ) • Bs.sum) + R₁) -
        ((1 - (τ : ℂ) • (H₀ + Bs.sum)) + R_H) = _
      simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, sq, Complex.ofReal_mul]
      abel
    rw [halg]
    have h1H₀ : opNormBoundGen ((1 : Matrix ι ι ℂ) - (τ : ℂ) • H₀) (1 + K₀) := by
      have h := opNormBoundGen_smul (τ : ℂ) hK₀
      rw [Complex.norm_real, Real.norm_of_nonneg hτ0] at h
      exact opNormBoundGen_mono (opNormBoundGen_sub opNormBoundGen_one h) (by nlinarith [hK₀.1])
    have h1SB : opNormBoundGen ((1 : Matrix ι ι ℂ) - (τ : ℂ) • Bs.sum) (1 + (Bs.length : ℝ) * K_B) := by
      have h := opNormBoundGen_smul (τ : ℂ) hSB
      rw [Complex.norm_real, Real.norm_of_nonneg hτ0] at h
      exact opNormBoundGen_mono (opNormBoundGen_sub opNormBoundGen_one h)
        (by nlinarith [mul_nonneg (Nat.cast_nonneg Bs.length) hK_B0])
    have hτ2_le1 : τ ^ 2 ≤ 1 := by nlinarith
    have hb1 := opNormBoundGen_mul h1H₀ hR₁
    have hb2 := opNormBoundGen_mul hR₀ h1SB
    have hb3 : opNormBoundGen (R₀ * R₁) (C₀ * C₁ * τ ^ 2) := by
      refine opNormBoundGen_mono (opNormBoundGen_mul hR₀ hR₁) ?_
      have hC0 : 0 ≤ C₀ := by dsimp [C₀]; positivity
      calc C₀ * τ ^ 2 * (C₁ * τ ^ 2) = C₀ * C₁ * τ ^ 2 * τ ^ 2 := by ring
        _ ≤ C₀ * C₁ * τ ^ 2 * 1 := mul_le_mul_of_nonneg_left hτ2_le1 (by positivity)
        _ = C₀ * C₁ * τ ^ 2 := mul_one _
    have hb4 : opNormBoundGen (((τ ^ 2 : ℝ) : ℂ) • (H₀ * Bs.sum))
        (K₀ * ((Bs.length : ℝ) * K_B) * τ ^ 2) := by
      have h := opNormBoundGen_smul ((τ ^ 2 : ℝ) : ℂ) (opNormBoundGen_mul hK₀ hSB)
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg τ)] at h
      exact opNormBoundGen_mono h (by nlinarith)
    exact opNormBoundGen_mono
      (opNormBoundGen_sub (opNormBoundGen_add (opNormBoundGen_add (opNormBoundGen_add hb1 hb2) hb3) hb4) hRH)
      (le_of_eq (by dsimp [C_step]; ring))
  set D_const := (Fintype.card ι : ℝ) * (hsNorm Y * (Real.exp (M * t) * C_step * t ^ 2))
  have hmain : ∀ᶠ s : ℕ in atTop,
      ‖(Y * (hermExp hH₀ (t / (s : ℝ)) *
          (Bs.map fun B => (1 : Matrix ι ι ℂ) - ((t / (s : ℝ) : ℝ) : ℂ) • B).prod) ^ s).trace -
        (Y * hermExp hH t).trace‖ ≤ D_const / (s : ℝ) := by
    obtain ⟨S₀, hS₀⟩ := exists_nat_gt (t * K_max)
    refine Filter.eventually_atTop.mpr ⟨max S₀ 1, fun s hs => ?_⟩
    have hs1 : 0 < s := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hs)
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
    set τ := t / (s : ℝ)
    have hτ0 : 0 ≤ τ := div_nonneg ht hs_pos.le
    have hτ1 : τ ≤ 1 / K_max := by
      have hsS : t * K_max < (s : ℝ) := lt_of_lt_of_le hS₀
        (Nat.cast_le.mpr (le_trans (le_max_left _ _) hs))
      rw [div_le_div_iff₀ hs_pos hKmax_pos, one_mul]; exact hsS.le
    set A := hermExp hH₀ τ * (Bs.map fun B => (1 : Matrix ι ι ℂ) - (τ : ℂ) • B).prod
    set E := hermExp hH τ
    have hA_norm : opNormBoundGen A (Real.exp (M * τ)) := by
      have h1 := opNormBoundGen_hermExp_aux hH₀ hK₀ hτ0
      have h2 := opNormBoundGen_list_one_sub Bs hK_B0 hB hτ0
      refine opNormBoundGen_mono (opNormBoundGen_mul h1 h2) ?_
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hM : K₀ + (Bs.length : ℝ) * K_B ≤ M := le_max_right _ _
      nlinarith
    have hE_norm : opNormBoundGen E (Real.exp (M * τ)) := by
      refine opNormBoundGen_mono (opNormBoundGen_hermExp_aux hH hK hτ0) ?_
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ0)
    have hdiff_norm : opNormBoundGen (A ^ s - E ^ s) (Real.exp (M * t) * C_step * t ^ 2 / (s : ℝ)) := by
      rw [ring_pow_sub_pow_aux A E s]
      have hterm : ∀ k : Fin s,
          opNormBoundGen (A ^ k.val * (A - E) * E ^ (s - 1 - k.val))
            (Real.exp (M * t) * C_step * τ ^ 2) := fun k => by
        have h1 := opNormBoundGen_pow hA_norm k.val
        have h2 := hstep_err τ hτ0 hτ1
        have h3 := opNormBoundGen_pow hE_norm (s - 1 - k.val)
        refine opNormBoundGen_mono (opNormBoundGen_mul (opNormBoundGen_mul h1 h2) h3) ?_
        have hpow : (Real.exp (M * τ)) ^ k.val * (Real.exp (M * τ)) ^ (s - 1 - k.val) ≤
            Real.exp (M * t) := by
          rw [← pow_add, ← Real.exp_nat_mul]
          refine Real.exp_le_exp.mpr ?_
          have hle : ((k.val + (s - 1 - k.val) : ℕ) : ℝ) ≤ (s : ℝ) := by
            have : k.val + (s - 1 - k.val) ≤ s := by omega
            exact Nat.cast_le.mpr this
          have hMt : (s : ℝ) * (M * τ) = M * t := by dsimp [τ]; field_simp [hs_pos.ne']
          rw [← hMt]
          exact mul_le_mul_of_nonneg_right hle (mul_nonneg hM0 hτ0)
        calc (Real.exp (M * τ)) ^ k.val * (C_step * τ ^ 2) * (Real.exp (M * τ)) ^ (s - 1 - k.val)
            = ((Real.exp (M * τ)) ^ k.val * (Real.exp (M * τ)) ^ (s - 1 - k.val)) * (C_step * τ ^ 2) := by ring
          _ ≤ Real.exp (M * t) * (C_step * τ ^ 2) := mul_le_mul_of_nonneg_right hpow (by positivity)
          _ = Real.exp (M * t) * C_step * τ ^ 2 := by ring
      have hsum := opNormBoundGen_sum Finset.univ
        (fun k : Fin s => A ^ k.val * (A - E) * E ^ (s - 1 - k.val))
        (fun _ => Real.exp (M * t) * C_step * τ ^ 2) (fun k _ => hterm k)
      refine opNormBoundGen_mono hsum ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [τ]
      field_simp [hs_pos.ne']
      exact le_rfl
    have hEs : E ^ s = hermExp hH t := by
      dsimp only [E, hermExp]
      rw [hermFunGen_pow]
      congr 1; funext x; rw [← Real.exp_nat_mul]; congr 1
      dsimp only [τ]; field_simp [hs_pos.ne']
    have hYdiff := opNormBoundGen_mul (opNormBoundGen_of_hsNorm Y) hdiff_norm
    rw [← Matrix.trace_sub, ← mul_sub, ← hEs]
    calc ‖(Y * (A ^ s - E ^ s)).trace‖
        = ‖∑ i : ι, (Y * (A ^ s - E ^ s)) i i‖ := rfl
      _ ≤ ∑ i : ι, ‖(Y * (A ^ s - E ^ s)) i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, hsNorm Y * (Real.exp (M * t) * C_step * t ^ 2 / (s : ℝ)) :=
          Finset.sum_le_sum fun i _ => norm_entry_le_opNormBoundGen hYdiff i i
      _ = D_const / (s : ℝ) := by simp [D_const]; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun s : ℕ => D_const / (s : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := D_const)).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hmain hzero

/-! ## Section 1 (Step 3): Leading Eigenvalue & Exponential Convergence of `(T_t / λ_t)^m` -/

/-- Doubling length `n_j = 4 · 2^j`. -/
def doublingLen (j : ℕ) : ℕ := 4 * 2 ^ j

/-- Doubling imaginary time `t_j = 3 · n_j = 12 · 2^j`. -/
def doublingTime (j : ℕ) : ℝ := 3 * (doublingLen j : ℝ)

/-- Exponential decay rate `c_rate = -log(x₀) / 4 > 0` determined by `BaseTraceHyp`. -/
def c_rate (h : BaseTraceHyp) : ℝ := -Real.log h.x0 / 4

lemma doublingLen_pos (j : ℕ) : 0 < doublingLen j := by
  unfold doublingLen; positivity

lemma doublingLen_succ (j : ℕ) : doublingLen (j + 1) = 2 * doublingLen j := by
  unfold doublingLen; ring

lemma doublingTime_pos (j : ℕ) : 0 < doublingTime j := by
  unfold doublingTime doublingLen; positivity

lemma doublingTime_nonneg (j : ℕ) : 0 ≤ doublingTime j :=
  (doublingTime_pos j).le

lemma doublingTime_succ (j : ℕ) : doublingTime (j + 1) = 2 * doublingTime j := by
  unfold doublingTime doublingLen; push_cast; ring

lemma doublingTime_ge_twelve (j : ℕ) : (12 : ℝ) ≤ doublingTime j := by
  unfold doublingTime doublingLen
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := by
    have := Nat.one_le_pow j 2 (by omega)
    exact_mod_cast this
  push_cast; linarith

lemma c_rate_pos (h : BaseTraceHyp) : 0 < c_rate h := by
  unfold c_rate
  have hlog : Real.log h.x0 < 0 := Real.log_neg h.hx0_pos h.hx0_lt
  linarith

lemma x0_pow_eq_exp (h : BaseTraceHyp) (j : ℕ) :
    h.x0 ^ (2 ^ j) = Real.exp (-(c_rate h) * (doublingLen j : ℝ)) := by
  have hexp : h.x0 = Real.exp (Real.log h.x0) := (Real.exp_log h.hx0_pos).symm
  conv_lhs => rw [hexp]
  rw [← Real.exp_nat_mul]
  congr 1
  unfold c_rate doublingLen
  push_cast; ring

lemma x0_pow_sq_eq_exp (h : BaseTraceHyp) (j : ℕ) :
    (h.x0 ^ (2 ^ j)) ^ 2 = Real.exp (-(2 * c_rate h) * (doublingLen j : ℝ)) := by
  rw [x0_pow_eq_exp h j, sq, ← Real.exp_add]
  congr 1; ring

/-- At every doubling scale `j`, eventually as `s → ∞`, the transfer matrix `T_t^{(s)}` has
    strictly positive leading eigenvalue `λ = ‖T_t^{(s)}‖`, and every non-leading eigenvalue
    satisfies `|θ_i / λ| ≤ exp(-2 c_rate h)`. -/
theorem transferMat_nonleading_eig_le (h : BaseTraceHyp) (j : ℕ) :
    let n : ℕ := doublingLen j
    let t : ℝ := doublingTime j
    let x := h.x0 ^ (2 ^ j)
    ∀ᶠ s : ℕ in atTop,
      0 < transferNorm s t ∧
      ∃ i₀ : HistIdx s,
        (transferMat_isHermitian s t).eigenvalues i₀ = transferNorm s t ∧
        (∑ i ∈ Finset.univ.erase i₀,
          |(transferMat_isHermitian s t).eigenvalues i / transferNorm s t| ^ n ≤ x ^ 2 / 14) ∧
        (∀ i : HistIdx s, i ≠ i₀ →
          |(transferMat_isHermitian s t).eigenvalues i / transferNorm s t| ≤
            Real.exp (-(2 * c_rate h))) := by
  intro n t x
  have hgap := transferMat_leading_gap_at_doubling h j
  dsimp only at hgap
  refine hgap.mono fun s ⟨hμ_pos, i₀, hi₀, hsum⟩ => ?_
  refine ⟨hμ_pos, i₀, hi₀, hsum, fun i hi => ?_⟩
  have hterm : |(transferMat_isHermitian s t).eigenvalues i / transferNorm s t| ^ n ≤
      x ^ 2 / 14 :=
    le_trans (Finset.single_le_sum (s := Finset.univ.erase i₀)
      (f := fun k => |(transferMat_isHermitian s t).eigenvalues k / transferNorm s t| ^ n)
      (fun k _ => pow_nonneg (abs_nonneg _) n)
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)) hsum
  have hx2_le : x ^ 2 / 14 ≤ (Real.exp (-(2 * c_rate h))) ^ n := by
    have hx2_eq : x ^ 2 = (Real.exp (-(2 * c_rate h))) ^ n := by
      rw [← Real.exp_nat_mul]
      have h1 := x0_pow_sq_eq_exp h j
      dsimp only [x, n]
      rw [h1]; congr 1; ring
    linarith [sq_nonneg x]
  have hpow_le : |(transferMat_isHermitian s t).eigenvalues i / transferNorm s t| ^ n ≤
      (Real.exp (-(2 * c_rate h))) ^ n := le_trans hterm hx2_le
  by_contra hlt
  push Not at hlt
  have hstrict : (Real.exp (-(2 * c_rate h))) ^ n <
      |(transferMat_isHermitian s t).eigenvalues i / transferNorm s t| ^ n :=
    pow_lt_pow_left₀ hlt (Real.exp_pos _).le (doublingLen_pos j).ne'
  linarith

private lemma real_transferMat_unitary_diag (s : ℕ) (t : ℝ) (lam : ℝ) (m : ℕ) :
    let hT := transferMat_isHermitian s t
    let U : Matrix (HistIdx s) (HistIdx s) ℂ :=
      ((hT.eigenvectorUnitary : Matrix (HistIdx s) (HistIdx s) ℝ)).map ((↑) : ℝ → ℂ)
    U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
    (((lam⁻¹ : ℂ) • transferMatC s t) ^ m) =
      U * Matrix.diagonal (fun i => (((hT.eigenvalues i / lam) ^ m : ℝ) : ℂ)) * Uᴴ := by
  intro hT U
  set UR : Matrix (HistIdx s) (HistIdx s) ℝ := (hT.eigenvectorUnitary : Matrix (HistIdx s) (HistIdx s) ℝ)
  have hUR1 : UR * URᴴ = 1 := Unitary.coe_mul_star_self hT.eigenvectorUnitary
  have hUR2 : URᴴ * UR = 1 := Unitary.coe_star_mul_self hT.eigenvectorUnitary
  have hU_adj : Uᴴ = URᴴ.map ((↑) : ℝ → ℂ) := by
    ext u v; simp [U, UR, conjTranspose_apply]
  have hmap_mul : ∀ A B : Matrix (HistIdx s) (HistIdx s) ℝ,
      (A * B).map ((↑) : ℝ → ℂ) = A.map ((↑) : ℝ → ℂ) * B.map ((↑) : ℝ → ℂ) := fun A B => by
    ext u v; simp [Matrix.mul_apply]
  have hmap_one : (1 : Matrix (HistIdx s) (HistIdx s) ℝ).map ((↑) : ℝ → ℂ) = 1 := by
    ext u v; simp [Matrix.one_apply]; split_ifs <;> simp
  have hU1 : U * Uᴴ = 1 := by rw [hU_adj, ← hmap_mul, hUR1, hmap_one]
  have hU2 : Uᴴ * U = 1 := by rw [hU_adj, ← hmap_mul, hUR2, hmap_one]
  refine ⟨hU1, hU2, ?_⟩
  have hT_diag : (lam⁻¹ : ℂ) • transferMatC s t =
      U * Matrix.diagonal (fun i => ((hT.eigenvalues i / lam : ℝ) : ℂ)) * Uᴴ := by
    have hspecR : transferMat s t = UR * Matrix.diagonal hT.eigenvalues * URᴴ := by
      have h := hT.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      simpa [UR, Matrix.star_eq_conjTranspose, Function.comp_def] using h
    have hTC : transferMatC s t = (transferMat s t).map ((↑) : ℝ → ℂ) := by
      ext u v; simp [transferMat_coe]
    calc (lam⁻¹ : ℂ) • transferMatC s t
        = (lam⁻¹ : ℂ) • (UR * Matrix.diagonal hT.eigenvalues * URᴴ).map ((↑) : ℝ → ℂ) := by
            rw [hTC, ← hspecR]
      _ = (lam⁻¹ : ℂ) • (U * (Matrix.diagonal hT.eigenvalues).map ((↑) : ℝ → ℂ) * Uᴴ) := by
            rw [hmap_mul, hmap_mul, ← hU_adj]
      _ = U * ((lam⁻¹ : ℂ) • (Matrix.diagonal hT.eigenvalues).map ((↑) : ℝ → ℂ)) * Uᴴ := by
            rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      _ = U * Matrix.diagonal (fun i => ((hT.eigenvalues i / lam : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext i j
            simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.diagonal_apply, smul_eq_mul]
            split_ifs with hij
            · push_cast; ring
            · simp
  clear hUR1 hUR2 hU_adj hmap_mul hmap_one
  induction m with
  | zero =>
    have hd : Matrix.diagonal (fun _ : HistIdx s => ((1 : ℝ) : ℂ)) = 1 := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    simpa [pow_zero, hd, Matrix.mul_one] using hU1.symm
  | succ m ih =>
    rw [pow_succ, ih, hT_diag]
    calc U * Matrix.diagonal (fun i => (((hT.eigenvalues i / lam) ^ m : ℝ) : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => ((hT.eigenvalues i / lam : ℝ) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (((hT.eigenvalues i / lam) ^ m : ℝ) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => ((hT.eigenvalues i / lam : ℝ) : ℂ))) * Uᴴ := by
            simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (((hT.eigenvalues i / lam) ^ m : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => ((hT.eigenvalues i / lam : ℝ) : ℂ))) * Uᴴ := by
            rw [hU2, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i => (((hT.eigenvalues i / lam) ^ (m + 1) : ℝ) : ℂ)) * Uᴴ := by
            rw [diagonal_mul_diagonal]
            congr 2; ext i j; simp only [Matrix.diagonal_apply]
            split_ifs with hij
            · rw [← Complex.ofReal_mul, ← pow_succ]
            · rfl

/-- **Step 3 (Single-segment trace-norm and operator-norm contraction)**:
    At doubling scale `j` (`n = 4 · 2^j`, `t = 3 n`, `x = x₀^{2^j}`), eventually as `s → ∞`:
    for the normalized transfer matrix `T̃ = (‖T_t^{(s)}‖)⁻¹ • T_t^{(s)}` and its leading unit
    eigenvector `q`, for EVERY `m ≥ n`:
    1. `∑_{i ≠ i₀} |θ_i / λ|^m ≤ (x^2 / 14) · exp(-2 c_rate (m - n)) ≤ exp(-2 c_rate m)`,
    2. `traceNorm (T̃^m - |q⟩⟨q|) ≤ exp(-2 c_rate m)`,
    3. `opNormBoundGen (T̃^m - |q⟩⟨q|) (exp(-2 c_rate m))`. -/
theorem transferMat_pow_rankOne_bound (h : BaseTraceHyp) (j : ℕ) :
    let n : ℕ := doublingLen j
    let t : ℝ := doublingTime j
    let x := h.x0 ^ (2 ^ j)
    ∀ᶠ s : ℕ in atTop,
      0 < transferNorm s t ∧
      ∃ (i₀ : HistIdx s) (q : HistIdx s → ℂ),
        normSqG q = 1 ∧
        (transferMat_isHermitian s t).eigenvalues i₀ = transferNorm s t ∧
        ∀ m : ℕ, n ≤ m →
          let Tbar : Matrix (HistIdx s) (HistIdx s) ℂ :=
            (((transferNorm s t)⁻¹ : ℝ) : ℂ) • transferMatC s t
          (∑ i ∈ Finset.univ.erase i₀,
              |(transferMat_isHermitian s t).eigenvalues i / transferNorm s t| ^ m ≤
            (x ^ 2 / 14) * Real.exp (-(2 * c_rate h) * ((m - n : ℕ) : ℝ))) ∧
          traceNorm (Tbar ^ m - ketBra q q) ≤ Real.exp (-(2 * c_rate h) * (m : ℝ)) ∧
          opNormBoundGen (Tbar ^ m - ketBra q q) (Real.exp (-(2 * c_rate h) * (m : ℝ))) := by
  intro n t x
  refine (transferMat_nonleading_eig_le h j).mono fun s ⟨hμ_pos, i₀, hi₀, hsum_n, hnonlead⟩ => ?_
  set hT := transferMat_isHermitian s t
  set U : Matrix (HistIdx s) (HistIdx s) ℂ :=
    ((hT.eigenvectorUnitary : Matrix (HistIdx s) (HistIdx s) ℝ)).map ((↑) : ℝ → ℂ)
  obtain ⟨hU1, hU2, _⟩ := real_transferMat_unitary_diag s t (transferNorm s t) 1
  let q : HistIdx s → ℂ := fun u => U u i₀
  have hnq : normSqG q = 1 := by
    rw [← normSqG_eq_dotProduct_re]
    have hdot : star q ⬝ᵥ q = (Uᴴ * U) i₀ i₀ := by simp [Matrix.mul_apply, dotProduct, q]
    rw [hdot, hU2]; simp
  have hkb : ketBra q q = U * Matrix.diagonal (fun i : HistIdx s => if i = i₀ then (1 : ℂ) else 0) * Uᴴ := by
    ext u v
    simp only [ketBra, outer, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      conjTranspose_apply, q]
    rw [Finset.sum_eq_single i₀]
    · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · intro k _ hk
      have h0 : ∑ x : HistIdx s, U u x * (if x = k then (1 : ℂ) else 0) = U u k := by
        simp [mul_ite]
      --Wait: the diagonal is `if x = i₀ then 1 else 0`, not `if x = k`! Let's compute directly:
      have hinner : ∑ x : HistIdx s, U u x * (if x = k then (if x = i₀ then (1 : ℂ) else 0) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hxk : x = k
        · subst hxk; simp [hk]
        · simp [hxk]
      rw [hinner, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  refine ⟨hμ_pos, i₀, q, hnq, hi₀, fun m hnm => ?_⟩
  set Tbar : Matrix (HistIdx s) (HistIdx s) ℂ :=
    (((transferNorm s t)⁻¹ : ℝ) : ℂ) • transferMatC s t
  obtain ⟨_, _, hTm_diag⟩ := real_transferMat_unitary_diag s t (transferNorm s t) m
  let d : HistIdx s → ℝ := fun i => if i = i₀ then 0 else (hT.eigenvalues i / transferNorm s t) ^ m
  have hdiff_diag : Tbar ^ m - ketBra q q = U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ := by
    dsimp only [Tbar]
    rw [show (((transferNorm s t)⁻¹ : ℝ) : ℂ) = ((transferNorm s t : ℂ)⁻¹) by push_cast; rfl]
    rw [hTm_diag, hkb, ← sub_mul, ← mul_sub]
    congr 2; ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, d]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = i₀
      · subst hi
        have hdiv : hT.eigenvalues i / transferNorm s t = 1 := by
          dsimp only [t]; rw [hi₀, div_self hμ_pos.ne']
        simp [hdiv]
      · simp [hi]
    · simp [hij]
  have hsum_m : ∑ i ∈ Finset.univ.erase i₀, |hT.eigenvalues i / transferNorm s t| ^ m ≤
      (x ^ 2 / 14) * Real.exp (-(2 * c_rate h) * ((m - n : ℕ) : ℝ)) := by
    calc ∑ i ∈ Finset.univ.erase i₀, |hT.eigenvalues i / transferNorm s t| ^ m
        = ∑ i ∈ Finset.univ.erase i₀,
            |hT.eigenvalues i / transferNorm s t| ^ n *
              |hT.eigenvalues i / transferNorm s t| ^ (m - n) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← pow_add, show n + (m - n) = m by omega]
      _ ≤ ∑ i ∈ Finset.univ.erase i₀,
            |hT.eigenvalues i / transferNorm s t| ^ n *
              (Real.exp (-(2 * c_rate h))) ^ (m - n) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg _) _)
          exact pow_le_pow_left₀ (abs_nonneg _) (hnonlead i (Finset.mem_erase.mp hi).1) (m - n)
      _ = (∑ i ∈ Finset.univ.erase i₀, |hT.eigenvalues i / transferNorm s t| ^ n) *
            Real.exp (-(2 * c_rate h) * ((m - n : ℕ) : ℝ)) := by
          rw [← Finset.sum_mul, ← Real.exp_nat_mul]; congr 2; ring
      _ ≤ (x ^ 2 / 14) * Real.exp (-(2 * c_rate h) * ((m - n : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum_n (Real.exp_pos _).le
  have hexp_le : (x ^ 2 / 14) * Real.exp (-(2 * c_rate h) * ((m - n : ℕ) : ℝ)) ≤
      Real.exp (-(2 * c_rate h) * (m : ℝ)) := by
    have hx2_le : x ^ 2 / 14 ≤ Real.exp (-(2 * c_rate h) * (n : ℝ)) := by
      have h1 := x0_pow_sq_eq_exp h j
      dsimp only [x, n]; rw [← h1]; linarith [sq_nonneg (h.x0 ^ (2 ^ j))]
    calc (x ^ 2 / 14) * Real.exp (-(2 * c_rate h) * ((m - n : ℕ) : ℝ))
        ≤ Real.exp (-(2 * c_rate h) * (n : ℝ)) * Real.exp (-(2 * c_rate h) * ((m - n : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hx2_le (Real.exp_pos _).le
      _ = Real.exp (-(2 * c_rate h) * (m : ℝ)) := by
          rw [← Real.exp_add]; congr 1
          have hm_cast : (n : ℝ) + ((m - n : ℕ) : ℝ) = (m : ℝ) := by
            rw [← Nat.cast_add, show n + (m - n) = m by omega]
          linear_combination -(2 * c_rate h) * hm_cast
  have htn_eq : traceNorm (Tbar ^ m - ketBra q q) =
      ∑ i ∈ Finset.univ.erase i₀, |hT.eigenvalues i / transferNorm s t| ^ m := by
    rw [hdiff_diag, traceNorm_unitary_diag hU1 hU2 d, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [d, ↓reduceIte, abs_zero, zero_add]
    refine Finset.sum_congr rfl fun i hi => by
      rw [ite_eq_right (Finset.mem_erase.mp hi).1, abs_pow]
  have htn_le : traceNorm (Tbar ^ m - ketBra q q) ≤ Real.exp (-(2 * c_rate h) * (m : ℝ)) :=
    htn_eq ▸ le_trans hsum_m hexp_le
  have hop : opNormBoundGen (Tbar ^ m - ketBra q q) (Real.exp (-(2 * c_rate h) * (m : ℝ))) := by
    rw [hdiff_diag]
    refine opNormBoundGen_unitary_diag hU1 hU2 d (Real.exp_pos _).le fun i => ?_
    by_cases hi : i = i₀
    · subst hi; simp [d, (Real.exp_pos _).le]
    · simp only [d, ite_eq_right hi, abs_pow]
      calc |hT.eigenvalues i / transferNorm s t| ^ m
          ≤ (Real.exp (-(2 * c_rate h))) ^ m :=
            pow_le_pow_left₀ (abs_nonneg _) (hnonlead i hi) m
        _ = Real.exp (-(2 * c_rate h) * (m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  exact ⟨hsum_m, htn_le, hop⟩

/-- **Step 3 (`p`-segment tensor product rank-one contraction)**:
    At doubling scale `j` (`t = doublingTime j`), eventually as `s → ∞`, for ANY `p : ℕ`,
    ANY segment lengths `m : Fin p → ℕ`, and ANY lower bound `m_min : ℕ` with `∀ r, m_min ≤ m r`:
    the tensor-product matrix `K = ⨂_{r=1}^p (T_t^{(s)} / ‖T_t^{(s)}‖)^{m_r}` equals
    `|Q⟩⟨Q| + R` with `normSqG Q = 1` (`Q = q^{⊗ p}`) and
    `opNormBoundGen (K - |Q⟩⟨Q|) (Real.exp (-(2 * c_rate h) * (m_min : ℝ)))`
    (with constant 1, independent of `p`!). -/
theorem transferMat_tensor_rankOne_bound (h : BaseTraceHyp) (j : ℕ) :
    let t : ℝ := doublingTime j
    ∀ᶠ s : ℕ in atTop,
      0 < transferNorm s t ∧
      ∃ q : HistIdx s → ℂ,
        normSqG q = 1 ∧
        ∀ (p : ℕ) (m : Fin p → ℕ) (m_min : ℕ), (∀ r : Fin p, m_min ≤ m r) →
          let Tbar : Matrix (HistIdx s) (HistIdx s) ℂ :=
            (((transferNorm s t)⁻¹ : ℝ) : ℂ) • transferMatC s t
          let K : Matrix (Fin p → HistIdx s) (Fin p → HistIdx s) ℂ :=
            piKron (fun r : Fin p => Tbar ^ (m r))
          let Q : (Fin p → HistIdx s) → ℂ := piVec (fun _ : Fin p => q)
          normSqG Q = 1 ∧
          opNormBoundGen (K - ketBra Q Q) (Real.exp (-(2 * c_rate h) * (m_min : ℝ))) := by
  intro t
  refine (transferMat_nonleading_eig_le h j).mono fun s ⟨hμ_pos, i₀, hi₀, _, hnonlead⟩ => ?_
  set hT := transferMat_isHermitian s t
  set U : Matrix (HistIdx s) (HistIdx s) ℂ :=
    ((hT.eigenvectorUnitary : Matrix (HistIdx s) (HistIdx s) ℝ)).map ((↑) : ℝ → ℂ)
  obtain ⟨hU1, hU2, _⟩ := real_transferMat_unitary_diag s t (transferNorm s t) 1
  let q : HistIdx s → ℂ := fun u => U u i₀
  have hnq : normSqG q = 1 := by
    rw [← normSqG_eq_dotProduct_re]
    have hdot : star q ⬝ᵥ q = (Uᴴ * U) i₀ i₀ := by simp [Matrix.mul_apply, dotProduct, q]
    rw [hdot, hU2]; simp
  refine ⟨hμ_pos, q, hnq, fun p m m_min hmin => ?_⟩
  set Tbar : Matrix (HistIdx s) (HistIdx s) ℂ :=
    (((transferNorm s t)⁻¹ : ℝ) : ℂ) • transferMatC s t
  set K : Matrix (Fin p → HistIdx s) (Fin p → HistIdx s) ℂ := piKron (fun r : Fin p => Tbar ^ (m r))
  set Q : (Fin p → HistIdx s) → ℂ := piVec (fun _ : Fin p => q)
  have hnQ : normSqG Q = 1 := by
    dsimp only [Q]; rw [normSqG_piVec]; simp [hnq]
  refine ⟨hnQ, ?_⟩
  set Up : Matrix (Fin p → HistIdx s) (Fin p → HistIdx s) ℂ := piKron (fun _ : Fin p => U)
  have hUp1 : Up * Upᴴ = 1 := by
    dsimp only [Up, piKron]
    rw [piKronDep_conjTranspose, piKronDep_mul]
    have h1 : (fun _ : Fin p => U * Uᴴ) = fun _ => (1 : Matrix (HistIdx s) (HistIdx s) ℂ) :=
      funext fun _ => hU1
    rw [h1]; exact piKronDep_one
  have hUp2 : Upᴴ * Up = 1 := by
    dsimp only [Up, piKron]
    rw [piKronDep_conjTranspose, piKronDep_mul]
    have h2 : (fun _ : Fin p => Uᴴ * U) = fun _ => (1 : Matrix (HistIdx s) (HistIdx s) ℂ) :=
      funext fun _ => hU2
    rw [h2]; exact piKronDep_one
  let idx₀ : Fin p → HistIdx s := fun _ => i₀
  let e : (Fin p → HistIdx s) → ℝ := fun idx =>
    if idx = idx₀ then 0 else ∏ r : Fin p, (hT.eigenvalues (idx r) / transferNorm s t) ^ (m r)
  have hK_diag : K = Up * Matrix.diagonal (fun idx : Fin p → HistIdx s =>
      ((∏ r : Fin p, (hT.eigenvalues (idx r) / transferNorm s t) ^ (m r) : ℝ) : ℂ)) * Upᴴ := by
    have hfac : ∀ r : Fin p, Tbar ^ (m r) =
        U * Matrix.diagonal (fun i => (((hT.eigenvalues i / transferNorm s t) ^ (m r) : ℝ) : ℂ)) * Uᴴ := fun r => by
      dsimp only [Tbar]
      rw [show (((transferNorm s t)⁻¹ : ℝ) : ℂ) = ((transferNorm s t : ℂ)⁻¹) by push_cast; rfl]
      exact (real_transferMat_unitary_diag s t (transferNorm s t) (m r)).2.2
    have hdiag_eq : piKronDep (κ := fun _ : Fin p => HistIdx s)
        (fun r => Matrix.diagonal (fun i => (((hT.eigenvalues i / transferNorm s t) ^ (m r) : ℝ) : ℂ))) =
        Matrix.diagonal (fun idx : Fin p → HistIdx s =>
          ((∏ r : Fin p, (hT.eigenvalues (idx r) / transferNorm s t) ^ (m r) : ℝ) : ℂ)) := by
      ext u v
      simp only [piKronDep, Matrix.of_apply, Matrix.diagonal_apply]
      by_cases huv : u = v
      · subst huv; rw [ite_eq_left rfl, Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun r _ => by rw [ite_eq_left rfl]
      · rw [ite_eq_right huv]
        obtain ⟨r, hr⟩ : ∃ r : Fin p, u r ≠ v r := by
          by_contra hall; push Not at hall; exact huv (funext hall)
        exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)
    dsimp only [K, Up, piKron]
    rw [← hdiag_eq, piKronDep_conjTranspose, piKronDep_mul, piKronDep_mul]
    congr 1; funext r; exact hfac r
  have hQQ_diag : ketBra Q Q = Up * Matrix.diagonal (fun idx : Fin p → HistIdx s =>
      if idx = idx₀ then (1 : ℂ) else 0) * Upᴴ := by
    ext u v
    simp only [ketBra, outer, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      conjTranspose_apply, Q, piVec, Up, piKron, piKronDep, q]
    rw [Finset.sum_eq_single idx₀]
    · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        star_prod, idx₀]
    · intro k _ hk
      have hinner : ∑ x : Fin p → HistIdx s,
          (∏ r : Fin p, U (u r) (x r)) * (if x = k then (if x = idx₀ then (1 : ℂ) else 0) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hxk : x = k
        · subst hxk; simp [hk]
        · simp [hxk]
      rw [hinner, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ idx₀) hmem
  have hdiff_diag : K - ketBra Q Q = Up * Matrix.diagonal (fun idx => ((e idx : ℝ) : ℂ)) * Upᴴ := by
    rw [hK_diag, hQQ_diag, ← sub_mul, ← mul_sub]
    congr 2; ext u v
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, e]
    by_cases huv : u = v
    · subst huv
      by_cases hu0 : u = idx₀
      · subst hu0
        have hdiv : hT.eigenvalues i₀ / transferNorm s t = 1 := by
          dsimp only [t]; rw [hi₀, div_self hμ_pos.ne']
        simp [idx₀, hdiv]
      · simp [hu0]
    · simp [huv]
  rw [hdiff_diag]
  refine opNormBoundGen_unitary_diag hUp1 hUp2 e (Real.exp_pos _).le fun idx => ?_
  by_cases hidx : idx = idx₀
  · subst hidx; simp [e, (Real.exp_pos _).le]
  · obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin p, idx r₀ ≠ i₀ := by
      by_contra hall; push Not at hall; exact hidx (funext hall)
    simp only [e, ite_eq_right hidx, Finset.abs_prod]
    have hfac_le1 : ∀ r : Fin p, |((hT.eigenvalues (idx r) / transferNorm s t) ^ (m r))| ≤ 1 := fun r => by
      rw [abs_pow, abs_div, abs_of_pos hμ_pos]
      exact pow_le_one₀ (div_nonneg (abs_nonneg _) hμ_pos.le)
        ((div_le_one hμ_pos).mpr (abs_eig_le_transferNorm s t (idx r)))
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀)]
    have hrest_le1 : ∏ r ∈ Finset.univ.erase r₀,
        |((hT.eigenvalues (idx r) / transferNorm s t) ^ (m r))| ≤ 1 := by
      have hprod_le : ∀ S : Finset (Fin p),
          ∏ r ∈ S, |((hT.eigenvalues (idx r) / transferNorm s t) ^ (m r))| ≤ 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.prod_insert ha]
          have ha1 := hfac_le1 a
          have hnn : 0 ≤ ∏ r ∈ S, |((hT.eigenvalues (idx r) / transferNorm s t) ^ (m r))| :=
            Finset.prod_nonneg fun r _ => abs_nonneg _
          nlinarith [abs_nonneg ((hT.eigenvalues (idx a) / transferNorm s t) ^ (m a))]
      exact hprod_le _
    have hr0_le : |((hT.eigenvalues (idx r₀) / transferNorm s t) ^ (m r₀))| ≤
        Real.exp (-(2 * c_rate h) * (m_min : ℝ)) := by
      rw [abs_pow]
      calc |hT.eigenvalues (idx r₀) / transferNorm s t| ^ (m r₀)
          ≤ (Real.exp (-(2 * c_rate h))) ^ (m r₀) :=
            pow_le_pow_left₀ (abs_nonneg _) (hnonlead (idx r₀) hr₀) (m r₀)
        _ = Real.exp (-(2 * c_rate h) * (m r₀ : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(2 * c_rate h) * (m_min : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hle : (m_min : ℝ) ≤ (m r₀ : ℝ) := Nat.cast_le.mpr (hmin r₀)
            nlinarith [c_rate_pos h]
    calc |((hT.eigenvalues (idx r₀) / transferNorm s t) ^ (m r₀))| *
          ∏ r ∈ Finset.univ.erase r₀, |((hT.eigenvalues (idx r) / transferNorm s t) ^ (m r))|
        ≤ |((hT.eigenvalues (idx r₀) / transferNorm s t) ^ (m r₀))| * 1 :=
          mul_le_mul_of_nonneg_left hrest_le1 (abs_nonneg _)
      _ = |((hT.eigenvalues (idx r₀) / transferNorm s t) ^ (m r₀))| := mul_one _
      _ ≤ Real.exp (-(2 * c_rate h) * (m_min : ℝ)) := hr0_le

/-! ## Section 2 (Step 4): Bulk Energy `bulkEnergy` and Boundary Energy `boundaryEnergy` -/

/-- Effective free energy per cell at imaginary time `t`: `e_t = -(log λ_t) / t`. -/
def eOfTime (t : ℝ) : ℝ := -Real.log (transferLambda t) / t

lemma exp_neg_mul_eOfTime {t : ℝ} (ht : 0 < t) :
    Real.exp (-t * eOfTime t) = transferLambda t := by
  unfold eOfTime
  have h1 : -t * (-Real.log (transferLambda t) / t) = Real.log (transferLambda t) := by
    field_simp [ht.ne']
  rw [h1, Real.exp_log (transferLambda_pos ht.le)]

lemma transferLambda_pow_eq_exp_eOfTime {t : ℝ} (ht : 0 < t) (M : ℕ) :
    (transferLambda t) ^ M = Real.exp (-t * (M : ℝ) * eOfTime t) := by
  rw [← exp_neg_mul_eOfTime ht, ← Real.exp_nat_mul]
  congr 1; ring

private lemma neg_log_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ 2 * u := by
  have hpos : 0 < 1 - u := by linarith
  have h1 : -Real.log (1 - u) = Real.log ((1 - u)⁻¹) := (Real.log_inv (1 - u)).symm
  rw [h1]
  have h2 : Real.log ((1 - u)⁻¹) ≤ (1 - u)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  have h3 : (1 - u)⁻¹ - 1 ≤ 2 * u := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  linarith

private lemma abs_log_le_of_abs_sub_one_le {r u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2)
    (hr : |r - 1| ≤ u) :
    |Real.log r| ≤ 2 * u := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hr
  have h1mu : 0 < 1 - u := by linarith
  have hr_ge : 1 - u ≤ r := by linarith
  have hr_le : r ≤ 1 + u := by linarith
  have hr_pos : 0 < r := lt_of_lt_of_le h1mu hr_ge
  rw [abs_le]
  constructor
  · have hlog_ge : Real.log (1 - u) ≤ Real.log r := Real.log_le_log h1mu hr_ge
    linarith [neg_log_one_sub_le hu0 hu]
  · have hlog_le : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
    linarith

lemma eOfTime_le_two_mul {t : ℝ} (ht : 0 < t) : eOfTime t ≤ eOfTime (2 * t) := by
  unfold eOfTime
  have h2t : 0 < 2 * t := by linarith
  have hlam_pos : 0 < transferLambda t := transferLambda_pos ht.le
  have hlam2_pos : 0 < transferLambda (2 * t) := transferLambda_pos h2t.le
  have hsq : transferLambda (2 * t) ≤ (transferLambda t) ^ 2 := transferLambda_two_mul_le_sq ht.le
  have hlog := Real.log_le_log hlam2_pos hsq
  rw [Real.log_pow] at hlog
  push_cast at hlog
  rw [div_le_div_iff₀ ht h2t]
  nlinarith

lemma eOfTime_doubling_mono : Monotone (fun j : ℕ => eOfTime (doublingTime j)) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rw [doublingTime_succ]
  exact eOfTime_le_two_mul (doublingTime_pos j)

lemma eOfTime_doubling_step_le (h : BaseTraceHyp) (j : ℕ) :
    0 ≤ eOfTime (doublingTime (j + 1)) - eOfTime (doublingTime j) ∧
    eOfTime (doublingTime (j + 1)) - eOfTime (doublingTime j) ≤
      (1 / 16 : ℝ) * h.x0 ^ (2 ^ (j + 1)) := by
  set n : ℕ := doublingLen j
  set t : ℝ := doublingTime j
  set x : ℝ := h.x0 ^ (2 ^ j)
  have hn_pos : 0 < n := doublingLen_pos j
  have ht_pos : 0 < t := doublingTime_pos j
  have h2t_pos : 0 < 2 * t := by linarith
  have hx_pos : 0 < x := pow_pos h.hx0_pos _
  have hx_lt1 : x < 1 := pow_lt_one₀ h.hx0_pos.le h.hx0_lt (by positivity)
  have hx2_le1 : x ^ 2 ≤ 1 := by nlinarith
  have hstep_ge : 0 ≤ eOfTime (doublingTime (j + 1)) - eOfTime t :=
    sub_nonneg.mpr (eOfTime_doubling_mono (Nat.le_succ j))
  refine ⟨hstep_ge, ?_⟩
  rw [doublingTime_succ]
  have hboot := (doubling_bootstrap h j).1
  set Z := ringPartFn n hn_pos t
  have hZ_pos : 0 < Z := ringPartFn_pos n hn_pos t
  have hlam_t_pos : 0 < transferLambda t := transferLambda_pos ht_pos.le
  have hlam_2t_pos : 0 < transferLambda (2 * t) := transferLambda_pos h2t_pos.le
  have hlam_le_Z : (transferLambda t) ^ n ≤ Z := by
    have h1 := transferLambda_pow_le_ringPartFn (k := 2 * 2 ^ j)
      (by have := Nat.one_le_pow j 2 (by omega); omega) ht_pos.le
    have hmul : 2 * (2 * 2 ^ j) = n := by dsimp [n, doublingLen]; ring
    rw [ringPartFn_congr_m hmul _ hn_pos t] at h1
    simpa only [hmul] using h1
  have hrat : 1 - x ^ 2 / 16 ≤ (transferLambda (2 * t) / (transferLambda t) ^ 2) ^ n := by
    have hpow : ((transferLambda t) ^ 2) ^ n = ((transferLambda t) ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm 2 n, pow_mul]
    rw [div_pow, hpow]
    have hden : ((transferLambda t) ^ n) ^ 2 ≤ Z ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg hlam_t_pos.le n) hlam_le_Z 2
    exact le_trans hboot (div_le_div_of_nonneg_left (pow_nonneg hlam_2t_pos.le n)
      (sq_pos_of_pos (pow_pos hlam_t_pos n)) hden)
  have hlog := Real.log_le_log (by nlinarith : 0 < 1 - x ^ 2 / 16) hrat
  rw [Real.log_pow, Real.log_div hlam_2t_pos.ne' (sq_pos_of_pos hlam_t_pos).ne', Real.log_pow] at hlog
  push_cast at hlog
  have hdiff_eq : -((n : ℝ) * (Real.log (transferLambda (2 * t)) - 2 * Real.log (transferLambda t))) =
      2 * t * (n : ℝ) * (eOfTime (2 * t) - eOfTime t) := by
    unfold eOfTime
    field_simp [ht_pos.ne']
    ring
  have hneg_log : -Real.log (1 - x ^ 2 / 16) ≤ x ^ 2 / 8 := by
    have h1 := neg_log_one_sub_le (u := x ^ 2 / 16) (by positivity) (by nlinarith)
    linarith
  have h2tn_ge2 : (2 : ℝ) ≤ 2 * t * (n : ℝ) := by
    have ht12 : (12 : ℝ) ≤ t := doublingTime_ge_twelve j
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
    nlinarith
  have hmul_le : 2 * t * (n : ℝ) * (eOfTime (2 * t) - eOfTime t) ≤ x ^ 2 / 8 := by linarith
  have hstep_le : eOfTime (2 * t) - eOfTime t ≤ x ^ 2 / 16 := by
    have h0 : 0 ≤ eOfTime (2 * t) - eOfTime t := by
      have := hstep_ge; rwa [doublingTime_succ] at this
    nlinarith
  have hx2_eq : x ^ 2 = h.x0 ^ (2 ^ (j + 1)) := by dsimp only [x]; rw [← pow_mul, ← pow_succ]
  rw [← hx2_eq]
  linarith

private lemma two_pow_add_le_mul (j d : ℕ) : 2 ^ (j + 1) + d ≤ 2 ^ (j + d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : 1 ≤ 2 ^ (j + d + 1) := Nat.one_le_pow _ 2 (by omega)
    have h2 : 2 ^ (j + (d + 1) + 1) = 2 * 2 ^ (j + d + 1) := by
      rw [show j + (d + 1) + 1 = (j + d + 1) + 1 by omega, pow_succ, mul_comm]
    omega

private lemma eOfTime_doubling_tail_partial (h : BaseTraceHyp) (j N : ℕ) (hN : j ≤ N) :
    eOfTime (doublingTime N) - eOfTime (doublingTime j) ≤
      (1 / (16 * (1 - h.x0))) * h.x0 ^ (2 ^ (j + 1)) := by
  have htele : eOfTime (doublingTime N) - eOfTime (doublingTime j) =
      ∑ d ∈ Finset.range (N - j),
        (eOfTime (doublingTime (j + d + 1)) - eOfTime (doublingTime (j + d))) := by
    have hsub : ∀ k : ℕ, eOfTime (doublingTime (j + k)) - eOfTime (doublingTime j) =
        ∑ d ∈ Finset.range k,
          (eOfTime (doublingTime (j + d + 1)) - eOfTime (doublingTime (j + d))) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih, show j + (k + 1) = j + k + 1 by omega]
        ring
    simpa [Nat.add_sub_cancel' hN] using hsub (N - j)
  rw [htele]
  have h1mx : 0 < 1 - h.x0 := sub_pos.mpr h.hx0_lt
  calc ∑ d ∈ Finset.range (N - j),
        (eOfTime (doublingTime (j + d + 1)) - eOfTime (doublingTime (j + d)))
      ≤ ∑ d ∈ Finset.range (N - j), ((1 / 16 : ℝ) * h.x0 ^ (2 ^ (j + d + 1))) :=
        Finset.sum_le_sum fun d _ => (eOfTime_doubling_step_le h (j + d)).2
    _ ≤ ∑ d ∈ Finset.range (N - j), ((1 / 16 : ℝ) * (h.x0 ^ (2 ^ (j + 1)) * h.x0 ^ d)) := by
        refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [← pow_add]
        exact pow_le_pow_of_le_one h.hx0_pos.le h.hx0_lt.le (two_pow_add_le_mul j d)
    _ = ((1 / 16 : ℝ) * h.x0 ^ (2 ^ (j + 1))) * ∑ d ∈ Finset.range (N - j), h.x0 ^ d := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    _ ≤ ((1 / 16 : ℝ) * h.x0 ^ (2 ^ (j + 1))) * (1 - h.x0)⁻¹ := by
        have hx0_nn : 0 ≤ h.x0 := h.hx0_pos.le
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [geom_sum_eq h.hx0_lt.ne]
        have hrew : (h.x0 ^ (N - j) - 1) / (h.x0 - 1) = (1 - h.x0 ^ (N - j)) / (1 - h.x0) := by
          field_simp [h1mx.ne', (sub_ne_zero.mpr h.hx0_lt.ne)]; ring
        rw [hrew, div_le_iff₀ h1mx, inv_mul_cancel₀ h1mx.ne']
        linarith [pow_nonneg h.hx0_pos.le (N - j)]
    _ = (1 / (16 * (1 - h.x0))) * h.x0 ^ (2 ^ (j + 1)) := by field_simp [h1mx.ne']

/-- Bulk energy per cell `e = lim_{j → ∞} e_{t_j}` (Section 4.2 Step 4). -/
def bulkEnergy (_h : BaseTraceHyp) : ℝ :=
  ⨆ j : ℕ, eOfTime (doublingTime j)

lemma bddAbove_eOfTime_doubling (h : BaseTraceHyp) :
    BddAbove (Set.range fun j : ℕ => eOfTime (doublingTime j)) := by
  refine ⟨eOfTime (doublingTime 0) + (1 / (16 * (1 - h.x0))) * h.x0 ^ 2, ?_⟩
  rintro _ ⟨N, rfl⟩
  have h1 := eOfTime_doubling_tail_partial h 0 N (Nat.zero_le N)
  simp only [zero_add, pow_one] at h1
  linarith

lemma tendsto_eOfTime_doubling (h : BaseTraceHyp) :
    Tendsto (fun j : ℕ => eOfTime (doublingTime j)) atTop (nhds (bulkEnergy h)) :=
  tendsto_atTop_ciSup eOfTime_doubling_mono (bddAbove_eOfTime_doubling h)

/-- Exponential convergence of `e_{t_j}` to `bulkEnergy h` at doubling scales. -/
theorem bulkEnergy_sub_eOfTime_bounds (h : BaseTraceHyp) (j : ℕ) :
    0 ≤ bulkEnergy h - eOfTime (doublingTime j) ∧
    bulkEnergy h - eOfTime (doublingTime j) ≤
      (1 / (16 * (1 - h.x0))) * Real.exp (-(2 * c_rate h) * (doublingLen j : ℝ)) := by
  have hle : eOfTime (doublingTime j) ≤ bulkEnergy h :=
    le_ciSup (bddAbove_eOfTime_doubling h) j
  refine ⟨sub_nonneg.mpr hle, ?_⟩
  have hlim : Tendsto (fun N : ℕ => eOfTime (doublingTime N) - eOfTime (doublingTime j))
      atTop (nhds (bulkEnergy h - eOfTime (doublingTime j))) :=
    (tendsto_eOfTime_doubling h).sub tendsto_const_nhds
  have hbound : bulkEnergy h - eOfTime (doublingTime j) ≤
      (1 / (16 * (1 - h.x0))) * h.x0 ^ (2 ^ (j + 1)) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop j] with N hN
    exact eOfTime_doubling_tail_partial h j N hN
  have hx2 : h.x0 ^ (2 ^ (j + 1)) = Real.exp (-(2 * c_rate h) * (doublingLen j : ℝ)) := by
    rw [pow_succ, pow_mul, x0_pow_sq_eq_exp h j]
  rwa [hx2] at hbound

lemma bulkEnergy_sub_eOfTime_le_time (h : BaseTraceHyp) (j : ℕ) :
    bulkEnergy h - eOfTime (doublingTime j) ≤
      (1 / (16 * (1 - h.x0))) * Real.exp (-(2 * c_rate h / 3) * doublingTime j) := by
  have h1 := (bulkEnergy_sub_eOfTime_bounds h j).2
  have heq : -(2 * c_rate h / 3) * doublingTime j = -(2 * c_rate h) * (doublingLen j : ℝ) := by
    unfold doublingTime; ring
  rwa [heq]

/-- Partition-function sandwich via squaring ratio `F = Y_m(2t) / Y_m(t)^2`:
    `exp(-2t E(B_m)) ≤ Y_m(2t) ≤ F⁻¹ · exp(-2t E(B_m))`. -/
lemma openPartFn_div_exp_ground_bounds (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let E := openChainGroundEnergy m
    let F := openPartFn m (2 * t) / (openPartFn m t) ^ 2
    Real.exp (-(2 * t) * E) ≤ openPartFn m (2 * t) ∧
    openPartFn m (2 * t) ≤ F⁻¹ * Real.exp (-(2 * t) * E) := by
  intro E F
  have hY_pos : 0 < openPartFn m t := openPartFn_pos m t
  have hY2_pos : 0 < openPartFn m (2 * t) := openPartFn_pos m (2 * t)
  have hF_pos : 0 < F := div_pos hY2_pos (sq_pos_of_pos hY_pos)
  have hlb : Real.exp (-(2 * t) * E) ≤ openPartFn m (2 * t) := by
    rw [openPartFn_eq_partFn]
    exact partFn_ge_exp_neg_ground (openChainHam_isHermitian m) (2 * t)
  refine ⟨hlb, ?_⟩
  let hH := openChainHam_isHermitian m
  obtain ⟨c₀, hc₀⟩ := exists_eigenvalue_eq_hermGroundEnergy hH
  let p : ChainIdx m → ℝ := fun c => Real.exp (-t * hH.eigenvalues c) / openPartFn m t
  have hp_pos : ∀ c, 0 < p c := fun c => div_pos (Real.exp_pos _) hY_pos
  have hp_sum : ∑ c : ChainIdx m, p c = 1 := by
    simp only [p, ← Finset.sum_div]
    have hsum : ∑ c : ChainIdx m, Real.exp (-t * hH.eigenvalues c) = openPartFn m t :=
      (openPartFn_eq_partFn m t).symm
    rw [hsum, div_self hY_pos.ne']
  have hp_sq_sum : ∑ c : ChainIdx m, (p c) ^ 2 = F := by
    simp only [p, div_pow, ← Finset.sum_div, F]
    congr 1
    rw [openPartFn_eq_partFn]; unfold partFn
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hp_le_p0 : ∀ c : ChainIdx m, p c ≤ p c₀ := fun c => by
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hY_pos.le
    have hge : hH.eigenvalues c₀ ≤ hH.eigenvalues c := by
      rw [hc₀]; exact hermGroundEnergy_le_eigenvalues hH c
    nlinarith
  have hF_le_p0 : F ≤ p c₀ := by
    rw [← hp_sq_sum]
    calc ∑ c : ChainIdx m, (p c) ^ 2 = ∑ c : ChainIdx m, p c * p c :=
          Finset.sum_congr rfl fun c _ => sq _
      _ ≤ ∑ c : ChainIdx m, p c₀ * p c :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hp_le_p0 c) (hp_pos c).le
      _ = p c₀ * ∑ c : ChainIdx m, p c := (Finset.mul_sum _ _ _).symm
      _ = p c₀ := by rw [hp_sum, mul_one]
  have hp0_sq : (p c₀) ^ 2 = Real.exp (-(2 * t) * E) / (openPartFn m t) ^ 2 := by
    dsimp only [p]
    rw [div_pow, sq, ← Real.exp_add]
    congr 2; change -t * hH.eigenvalues c₀ + -t * hH.eigenvalues c₀ = -(2 * t) * hermGroundEnergy hH
    rw [hc₀]; ring
  have hF_sq : F ^ 2 ≤ (p c₀) ^ 2 := pow_le_pow_left₀ hF_pos.le hF_le_p0 2
  rw [hp0_sq] at hF_sq
  have hmul : F * (openPartFn m (2 * t) / (openPartFn m t) ^ 2) ≤
      Real.exp (-(2 * t) * E) / (openPartFn m t) ^ 2 := by
    simpa [F, sq] using hF_sq
  have hmul2 : F * openPartFn m (2 * t) ≤ Real.exp (-(2 * t) * E) := by
    have := mul_le_mul_of_nonneg_right hmul (sq_pos_of_pos hY_pos).le
    have hpos2 : (openPartFn m t) ^ 2 ≠ 0 := (sq_pos_of_pos hY_pos).ne'
    field_simp [hpos2] at this
    simpa [neg_mul] using this
  calc openPartFn m (2 * t) = F⁻¹ * (F * openPartFn m (2 * t)) := by field_simp [hF_pos.ne']
    _ ≤ F⁻¹ * Real.exp (-(2 * t) * E) := mul_le_mul_of_nonneg_left hmul2 (inv_nonneg.mpr hF_pos.le)

lemma hermGroundEnergy_openChainHam (m : ℕ) :
    hermGroundEnergy (openChainHam_isHermitian m) = openChainGroundEnergy m := rfl

attribute [local irreducible] openPartFn ringPartFn openChainGroundEnergy

/-- Exponential convergence of open-chain ground energy increments:
    `|(E(B_{m+1}) - E(B_m)) - e| ≤ C_inc · exp(-(c_rate / 2) m)` for every `m ≥ 4`. -/
theorem openChainGroundEnergy_inc_bound (h : BaseTraceHyp) {m : ℕ} (hm : 4 ≤ m) :
    |(openChainGroundEnergy (m + 1) - openChainGroundEnergy m) - bulkEnergy h| ≤
      (1 + 1 / (16 * (1 - h.x0))) * Real.exp (-(c_rate h / 2) * (m : ℝ)) := by
  let j : ℕ := Nat.log 2 (m / 4)
  let n : ℕ := doublingLen j
  have hm4_ne : m / 4 ≠ 0 := by omega
  have h2j_le : 2 ^ j ≤ m / 4 := Nat.pow_log_le_self 2 hm4_ne
  have hlt_2j1 : m / 4 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m / 4)
  have hnm : n ≤ m := by dsimp [n, doublingLen]; omega
  have hm_lt_2n : m < 2 * n := by dsimp [n, doublingLen]; rw [pow_succ] at hlt_2j1; omega
  have hm2n : m ≤ 2 * n := by omega
  have hm1_ge : n ≤ m + 1 := by omega
  have hm1_le : m + 1 ≤ 2 * n := by omega
  set t : ℝ := doublingTime j
  set x : ℝ := h.x0 ^ (2 ^ j)
  have ht_pos : 0 < t := doublingTime_pos j
  have h2t_pos : 0 < 2 * t := by linarith
  have hx_pos : 0 < x := pow_pos h.hx0_pos _
  have hx_lt1 : x < 1 := pow_lt_one₀ h.hx0_pos.le h.hx0_lt (by positivity)
  have hx2_le_x : x ^ 2 ≤ x := by nlinarith
  have hlog_delta : ∀ k : ℕ, n ≤ k → k ≤ 2 * n →
      0 ≤ Real.log (openPartFn k (2 * t)) + 2 * t * openChainGroundEnergy k ∧
      Real.log (openPartFn k (2 * t)) + 2 * t * openChainGroundEnergy k ≤ (9 / 20 : ℝ) * x := by
    intro k hnk hk2n
    have hF := openPartFn_squaring_at_length h j hnk hk2n
    set F := openPartFn k (2 * t) / (openPartFn k t) ^ 2
    have hF_ge : 1 - (9 / 40 : ℝ) * x ≤ F := hF
    have h1m : 0 < 1 - (9 / 40 : ℝ) * x := by linarith
    have hF_pos : 0 < F := lt_of_lt_of_le h1m hF_ge
    obtain ⟨hlb, hub⟩ := openPartFn_div_exp_ground_bounds k ht_pos.le
    have hYk_pos : 0 < openPartFn k (2 * t) := openPartFn_pos k (2 * t)
    have hlog_lb := Real.log_le_log (Real.exp_pos _) hlb
    rw [Real.log_exp] at hlog_lb
    have hlog_ub := Real.log_le_log hYk_pos hub
    rw [Real.log_mul (inv_pos.mpr hF_pos).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp] at hlog_ub
    have hlog_F : -Real.log F ≤ (9 / 20 : ℝ) * x := by
      have h1 : Real.log (1 - (9 / 40 : ℝ) * x) ≤ Real.log F := Real.log_le_log h1m hF_ge
      have h2 := neg_log_one_sub_le (u := (9 / 40 : ℝ) * x) (by positivity) (by linarith)
      linarith
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hδm0, hδm1⟩ := hlog_delta m hnm hm2n
  obtain ⟨hδm10, hδm11⟩ := hlog_delta (m + 1) hm1_ge hm1_le
  set Rm := openPartFn m (2 * t) / ((transferLambda (2 * t)) ^ (m - n) * openPartFn n (2 * t))
  set Rm1 := openPartFn (m + 1) (2 * t) / ((transferLambda (2 * t)) ^ (m + 1 - n) * openPartFn n (2 * t))
  have hrat_m : |Rm - 1| ≤ x ^ 2 / 10 := openPartFn_ratio_at_length h j hnm
  have hrat_m1 : |Rm1 - 1| ≤ x ^ 2 / 10 := openPartFn_ratio_at_length h j hm1_ge
  have hlog_Rm : |Real.log Rm| ≤ x ^ 2 / 5 := by
    have h1 := abs_log_le_of_abs_sub_one_le (u := x ^ 2 / 10) (by positivity) (by nlinarith) hrat_m
    linarith
  have hlog_Rm1 : |Real.log Rm1| ≤ x ^ 2 / 5 := by
    have h1 := abs_log_le_of_abs_sub_one_le (u := x ^ 2 / 10) (by positivity) (by nlinarith) hrat_m1
    linarith
  have hlam2_pos : 0 < transferLambda (2 * t) := transferLambda_pos h2t_pos.le
  have hYn_pos : 0 < openPartFn n (2 * t) := openPartFn_pos n (2 * t)
  have hlog_diff : Real.log Rm1 - Real.log Rm =
      Real.log (openPartFn (m + 1) (2 * t)) - Real.log (openPartFn m (2 * t)) -
        Real.log (transferLambda (2 * t)) := by
    dsimp only [Rm, Rm1]
    rw [Real.log_div (openPartFn_pos _ _).ne' (mul_pos (pow_pos hlam2_pos _) hYn_pos).ne',
      Real.log_div (openPartFn_pos _ _).ne' (mul_pos (pow_pos hlam2_pos _) hYn_pos).ne',
      Real.log_mul (pow_pos hlam2_pos _).ne' hYn_pos.ne',
      Real.log_mul (pow_pos hlam2_pos _).ne' hYn_pos.ne',
      Real.log_pow, Real.log_pow]
    have hsub1 : ((m + 1 - n : ℕ) : ℝ) = ((m - n : ℕ) : ℝ) + 1 := by
      rw [show m + 1 - n = (m - n) + 1 by omega]; push_cast; rfl
    rw [hsub1]; ring
  set ε := Real.log Rm1 - Real.log Rm
  have hε_abs : |ε| ≤ (2 / 5 : ℝ) * x := by
    calc |ε| = |Real.log Rm1 + (-Real.log Rm)| := by dsimp [ε]; ring_nf
      _ ≤ |Real.log Rm1| + |-Real.log Rm| := abs_add_le _ _
      _ = |Real.log Rm1| + |Real.log Rm| := by rw [abs_neg]
      _ ≤ x ^ 2 / 5 + x ^ 2 / 5 := add_le_add hlog_Rm1 hlog_Rm
      _ ≤ (2 / 5 : ℝ) * x := by linarith
  have hlog_lam : Real.log (transferLambda (2 * t)) = -(2 * t) * eOfTime (2 * t) := by
    unfold eOfTime; field_simp [h2t_pos.ne']
  have h2t_diff : 2 * t * ((openChainGroundEnergy (m + 1) - openChainGroundEnergy m) - eOfTime (2 * t)) =
      ((Real.log (openPartFn (m + 1) (2 * t)) + 2 * t * openChainGroundEnergy (m + 1)) -
        (Real.log (openPartFn m (2 * t)) + 2 * t * openChainGroundEnergy m)) - ε := by
    rw [show ε = Real.log (openPartFn (m + 1) (2 * t)) - Real.log (openPartFn m (2 * t)) -
      Real.log (transferLambda (2 * t)) from hlog_diff, hlog_lam]
    ring
  have hδ_diff : |(Real.log (openPartFn (m + 1) (2 * t)) + 2 * t * openChainGroundEnergy (m + 1)) -
      (Real.log (openPartFn m (2 * t)) + 2 * t * openChainGroundEnergy m)| ≤ (9 / 20 : ℝ) * x := by
    rw [abs_le]; constructor <;> linarith
  have h2t_abs : |2 * t * ((openChainGroundEnergy (m + 1) - openChainGroundEnergy m) - eOfTime (2 * t))| ≤ x := by
    rw [h2t_diff]
    calc |((Real.log (openPartFn (m + 1) (2 * t)) + 2 * t * openChainGroundEnergy (m + 1)) -
            (Real.log (openPartFn m (2 * t)) + 2 * t * openChainGroundEnergy m)) - ε|
        ≤ |(Real.log (openPartFn (m + 1) (2 * t)) + 2 * t * openChainGroundEnergy (m + 1)) -
            (Real.log (openPartFn m (2 * t)) + 2 * t * openChainGroundEnergy m)| + |ε| := abs_sub _ _
      _ ≤ (9 / 20 : ℝ) * x + (2 / 5 : ℝ) * x := add_le_add hδ_diff hε_abs
      _ ≤ x := by linarith
  have hinc_2t : |(openChainGroundEnergy (m + 1) - openChainGroundEnergy m) - eOfTime (2 * t)| ≤ x := by
    rw [abs_mul, abs_of_pos h2t_pos] at h2t_abs
    have h2t_ge1 : (1 : ℝ) ≤ 2 * t := by linarith [doublingTime_ge_twelve j]
    nlinarith [abs_nonneg ((openChainGroundEnergy (m + 1) - openChainGroundEnergy m) - eOfTime (2 * t))]
  have hbulk_2t : |eOfTime (2 * t) - bulkEnergy h| ≤ (1 / (16 * (1 - h.x0))) * x := by
    have hb := bulkEnergy_sub_eOfTime_bounds h (j + 1)
    rw [doublingTime_succ] at hb
    rw [abs_sub_comm, abs_of_nonneg hb.1]
    have hexp_le : Real.exp (-(2 * c_rate h) * (doublingLen (j + 1) : ℝ)) ≤ x := by
      have hx_eq : x = Real.exp (-(c_rate h) * (n : ℝ)) := x0_pow_eq_exp h j
      rw [hx_eq]
      refine Real.exp_le_exp.mpr ?_
      have hlen : (doublingLen (j + 1) : ℝ) = 2 * (n : ℝ) := by
        dsimp [n]; rw [doublingLen_succ]; push_cast; ring
      rw [hlen]
      nlinarith [c_rate_pos h, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact le_trans hb.2 (mul_le_mul_of_nonneg_left hexp_le (by
      have := sub_pos.mpr h.hx0_lt; positivity))
  have hx_le_m : x ≤ Real.exp (-(c_rate h / 2) * (m : ℝ)) := by
    have hx_eq : x = Real.exp (-(c_rate h) * (n : ℝ)) := x0_pow_eq_exp h j
    rw [hx_eq]
    refine Real.exp_le_exp.mpr ?_
    have hm_le_2n : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hm2n
    nlinarith [c_rate_pos h]
  calc |(openChainGroundEnergy (m + 1) - openChainGroundEnergy m) - bulkEnergy h|
      = |((openChainGroundEnergy (m + 1) - openChainGroundEnergy m) - eOfTime (2 * t)) +
          (eOfTime (2 * t) - bulkEnergy h)| := by ring_nf
    _ ≤ |(openChainGroundEnergy (m + 1) - openChainGroundEnergy m) - eOfTime (2 * t)| +
          |eOfTime (2 * t) - bulkEnergy h| := abs_add_le _ _
    _ ≤ x + (1 / (16 * (1 - h.x0))) * x := add_le_add hinc_2t hbulk_2t
    _ = (1 + 1 / (16 * (1 - h.x0))) * x := by ring
    _ ≤ (1 + 1 / (16 * (1 - h.x0))) * Real.exp (-(c_rate h / 2) * (m : ℝ)) := by
        refine mul_le_mul_of_nonneg_left hx_le_m ?_
        have := sub_pos.mpr h.hx0_lt; positivity

private lemma summable_openChainGroundEnergy_inc (h : BaseTraceHyp) :
    Summable (fun k : ℕ =>
      (openChainGroundEnergy (k + 5) - openChainGroundEnergy (k + 4)) - bulkEnergy h) := by
  let C := 1 + 1 / (16 * (1 - h.x0))
  let r := Real.exp (-(c_rate h / 2))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [c_rate_pos h])
  have hdom : Summable (fun k : ℕ => (C * r ^ 4) * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (C * r ^ 4)
  refine Summable.of_norm_bounded hdom fun k => ?_
  rw [Real.norm_eq_abs]
  have hb := openChainGroundEnergy_inc_bound h (m := k + 4) (by omega)
  have hpow : Real.exp (-(c_rate h / 2) * ((k + 4 : ℕ) : ℝ)) = r ^ 4 * r ^ k := by
    dsimp [r]; rw [← pow_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hpow] at hb
  linarith

/-- Boundary energy per open wire end `b` (Section 4.2 Step 4, Eq. `eq:openenergy`). -/
def boundaryEnergy (h : BaseTraceHyp) : ℝ :=
  (openChainGroundEnergy 4 - 4 * bulkEnergy h +
    ∑' k : ℕ, ((openChainGroundEnergy (k + 5) - openChainGroundEnergy (k + 4)) - bulkEnergy h)) / 2

/-- **Eq. `eq:openenergy` (Section 4.2 Step 4)**:
    Open-chain ground energy decomposes as `E(B_m) = m e + 2 b + O(e^{-c_b m})` for EVERY `m ≥ 1`. -/
theorem openChainGroundEnergy_asymp (h : BaseTraceHyp) :
    ∃ C_b c_b : ℝ, 0 < C_b ∧ 0 < c_b ∧
      ∀ m : ℕ, 1 ≤ m →
        |openChainGroundEnergy m - ((m : ℝ) * bulkEnergy h + 2 * boundaryEnergy h)| ≤
          C_b * Real.exp (-c_b * (m : ℝ)) := by
  let c_b : ℝ := c_rate h / 2
  have hc_b : 0 < c_b := half_pos (c_rate_pos h)
  let C_inc : ℝ := 1 + 1 / (16 * (1 - h.x0))
  have h1mx : 0 < 1 - h.x0 := sub_pos.mpr h.hx0_lt
  have hC_inc : 0 < C_inc := by dsimp [C_inc]; positivity
  let r : ℝ := Real.exp (-c_b)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  let C_tail : ℝ := C_inc / (1 - r)
  have hC_tail : 0 < C_tail := div_pos hC_inc h1mr
  have htail_bound : ∀ m : ℕ, 4 ≤ m →
      |openChainGroundEnergy m - ((m : ℝ) * bulkEnergy h + 2 * boundaryEnergy h)| ≤
        C_tail * Real.exp (-c_b * (m : ℝ)) := by
    intro m hm4
    let f : ℕ → ℝ := fun k => (openChainGroundEnergy (k + 5) - openChainGroundEnergy (k + 4)) - bulkEnergy h
    have hf_sum : Summable f := summable_openChainGroundEnergy_inc h
    have hsplit := hf_sum.sum_add_tsum_nat_add (m - 4)
    have hpartial : ∑ k ∈ Finset.range (m - 4), f k =
        (openChainGroundEnergy m - (m : ℝ) * bulkEnergy h) -
          (openChainGroundEnergy 4 - 4 * bulkEnergy h) := by
      have hgen : ∀ d : ℕ, ∑ k ∈ Finset.range d, f k =
          (openChainGroundEnergy (d + 4) - ((d + 4 : ℕ) : ℝ) * bulkEnergy h) -
            (openChainGroundEnergy 4 - 4 * bulkEnergy h) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          rw [Finset.sum_range_succ, ih]
          dsimp only [f]; push_cast; ring
      simpa [Nat.sub_add_cancel hm4] using hgen (m - 4)
    have h2b : 2 * boundaryEnergy h = (openChainGroundEnergy 4 - 4 * bulkEnergy h) + ∑' k, f k := by
      unfold boundaryEnergy; ring
    have hdiff : openChainGroundEnergy m - ((m : ℝ) * bulkEnergy h + 2 * boundaryEnergy h) =
        -(∑' k : ℕ, f (k + (m - 4))) := by
      linarith
    rw [hdiff, abs_neg]
    have hg_sum : Summable (fun k : ℕ => (C_inc * r ^ m) * r ^ k) :=
      (summable_geometric_of_lt_one hr0.le hr1).mul_left (C_inc * r ^ m)
    have hf_shift_sum : Summable (fun k : ℕ => f (k + (m - 4))) :=
      hf_sum.comp_injective (add_left_injective (m - 4))
    have hnorm_le : ∀ k : ℕ, ‖f (k + (m - 4))‖ ≤ (C_inc * r ^ m) * r ^ k := fun k => by
      rw [Real.norm_eq_abs]
      have hidx : k + (m - 4) + 4 = k + m := by omega
      have hidx1 : k + (m - 4) + 5 = k + m + 1 := by omega
      have hb := openChainGroundEnergy_inc_bound h (m := k + m) (by omega)
      dsimp only [f]; rw [hidx, hidx1]
      have hpow : Real.exp (-(c_rate h / 2) * ((k + m : ℕ) : ℝ)) = r ^ m * r ^ k := by
        dsimp only [r, c_b]; rw [← pow_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hpow] at hb
      linarith
    have htsum_le : |∑' k : ℕ, f (k + (m - 4))| ≤ ∑' k : ℕ, (C_inc * r ^ m) * r ^ k := by
      calc |∑' k : ℕ, f (k + (m - 4))|
          = ‖∑' k : ℕ, f (k + (m - 4))‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' k : ℕ, ‖f (k + (m - 4))‖ := norm_tsum_le_tsum_norm hf_shift_sum.norm
        _ ≤ ∑' k : ℕ, (C_inc * r ^ m) * r ^ k :=
            Summable.tsum_le_tsum hnorm_le hf_shift_sum.norm hg_sum
    have hgeom : ∑' k : ℕ, (C_inc * r ^ m) * r ^ k = C_tail * Real.exp (-c_b * (m : ℝ)) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
      dsimp only [C_tail, r]
      rw [← Real.exp_nat_mul]
      have harg : (m : ℝ) * -c_b = -c_b * (m : ℝ) := by ring
      rw [harg]
      field_simp [h1mr.ne']
    linarith
  let err : ℕ → ℝ := fun k =>
    |openChainGroundEnergy k - ((k : ℝ) * bulkEnergy h + 2 * boundaryEnergy h)| *
      Real.exp (c_b * (k : ℝ))
  let C_b : ℝ := max C_tail (max (err 1) (max (err 2) (err 3)))
  refine ⟨C_b, c_b, lt_of_lt_of_le hC_tail (le_max_left _ _), hc_b, fun m hm => ?_⟩
  by_cases hm4 : 4 ≤ m
  · exact le_trans (htail_bound m hm4)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hcases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    have hfin : ∀ k : ℕ, err k ≤ C_b →
        |openChainGroundEnergy k - ((k : ℝ) * bulkEnergy h + 2 * boundaryEnergy h)| ≤
          C_b * Real.exp (-c_b * (k : ℝ)) := fun k hk => by
      have hmul := mul_le_mul_of_nonneg_right hk (Real.exp_pos (-c_b * (k : ℝ))).le
      dsimp only [err] at hmul
      rw [mul_assoc, ← Real.exp_add, show c_b * (k : ℝ) + -c_b * (k : ℝ) = 0 by ring,
        Real.exp_zero, mul_one] at hmul
      exact hmul
    rcases hcases with rfl | rfl | rfl
    · exact hfin 1 (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact hfin 2 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    · exact hfin 3 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))

/-- Uniform end-energy constant `C_end > 0` such that `|E(B_m) - m · e| ≤ C_end` for every `m ≥ 1`. -/
def openChainEndConst (h : BaseTraceHyp) : ℝ :=
  2 * |boundaryEnergy h| + (openChainGroundEnergy_asymp h).choose

lemma openChainEndConst_pos (h : BaseTraceHyp) : 0 < openChainEndConst h := by
  unfold openChainEndConst
  have hCb : 0 < (openChainGroundEnergy_asymp h).choose :=
    (openChainGroundEnergy_asymp h).choose_spec.choose_spec.1
  linarith [abs_nonneg (boundaryEnergy h)]

lemma abs_openChainGroundEnergy_sub_bulk_le (h : BaseTraceHyp) {m : ℕ} (hm : 1 ≤ m) :
    |openChainGroundEnergy m - (m : ℝ) * bulkEnergy h| ≤ openChainEndConst h := by
  set C_b := (openChainGroundEnergy_asymp h).choose
  obtain ⟨c_b, _, hc_b, hbound⟩ := (openChainGroundEnergy_asymp h).choose_spec
  have hb := hbound m hm
  have hexp_le1 : Real.exp (-c_b * (m : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  have hCb_pos : 0 < C_b := (openChainGroundEnergy_asymp h).choose_spec.choose_spec.1
  calc |openChainGroundEnergy m - (m : ℝ) * bulkEnergy h|
      = |(openChainGroundEnergy m - ((m : ℝ) * bulkEnergy h + 2 * boundaryEnergy h)) +
          2 * boundaryEnergy h| := by ring_nf
    _ ≤ |openChainGroundEnergy m - ((m : ℝ) * bulkEnergy h + 2 * boundaryEnergy h)| +
          |2 * boundaryEnergy h| := abs_add_le _ _
    _ ≤ C_b * Real.exp (-c_b * (m : ℝ)) + 2 * |boundaryEnergy h| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact add_le_add hb le_rfl
    _ ≤ C_b * 1 + 2 * |boundaryEnergy h| :=
        add_le_add (mul_le_mul_of_nonneg_left hexp_le1 hCb_pos.le) le_rfl
    _ = openChainEndConst h := by unfold openChainEndConst; ring

/-! ## Section 3 (Step 5): Trace & Gibbs-vs-Ground Bounds for Fixed Networks -/

/-- Decoupled Hamiltonian of `r` open chains of lengths `m 0, ..., m (r - 1)`. -/
def multiChainHam (r : ℕ) (m : Fin r → ℕ) :
    Matrix (∀ a : Fin r, ChainIdx (m a)) (∀ a : Fin r, ChainIdx (m a)) ℂ :=
  piSumDep (fun a => openChainHam (m a))

lemma multiChainHam_isHermitian (r : ℕ) (m : Fin r → ℕ) :
    (multiChainHam r m).IsHermitian :=
  piSumDep_isHermitian (fun a => openChainHam_isHermitian (m a))

/-- Decoupled network Hamiltonian: `r` open chains tensored with an auxiliary space `ι_ext`
    carrying zero Hamiltonian. -/
def decoupledNetworkHam (r : ℕ) (m : Fin r → ℕ) (ι_ext : Type*) [DecidableEq ι_ext] :
    Matrix ((∀ a : Fin r, ChainIdx (m a)) × ι_ext) ((∀ a : Fin r, ChainIdx (m a)) × ι_ext) ℂ :=
  multiChainHam r m ⊗ₖ (1 : Matrix ι_ext ι_ext ℂ)

lemma decoupledNetworkHam_isHermitian (r : ℕ) (m : Fin r → ℕ) (ι_ext : Type*) [DecidableEq ι_ext] :
    (decoupledNetworkHam r m ι_ext).IsHermitian := by
  unfold decoupledNetworkHam
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, conjTranspose_one,
    (multiChainHam_isHermitian r m).eq]

lemma partFn_decoupledNetworkHam (r : ℕ) (m : Fin r → ℕ) (ι_ext : Type*)
    [Fintype ι_ext] [DecidableEq ι_ext] (t : ℝ) :
    partFn (decoupledNetworkHam_isHermitian r m ι_ext) t =
      (Fintype.card ι_ext : ℝ) * ∏ a : Fin r, openPartFn (m a) t := by
  unfold decoupledNetworkHam
  rw [partFn_kron_one (multiChainHam_isHermitian r m) t]
  congr 1
  unfold multiChainHam
  rw [partFn_piSumDep (fun a => openChainHam_isHermitian (m a)) t]
  simp_rw [← openPartFn_eq_partFn]

lemma hermGroundEnergy_decoupledNetworkHam (r : ℕ) (m : Fin r → ℕ) (ι_ext : Type*)
    [Fintype ι_ext] [DecidableEq ι_ext] [Nonempty ι_ext] :
    hermGroundEnergy (decoupledNetworkHam_isHermitian r m ι_ext) =
      ∑ a : Fin r, openChainGroundEnergy (m a) := by
  unfold decoupledNetworkHam
  rw [hermGroundEnergy_kron_one (multiChainHam_isHermitian r m)]
  unfold multiChainHam
  rw [hermGroundEnergy_piSumDep (fun a => openChainHam_isHermitian (m a))]
  simp_rw [hermGroundEnergy_openChainHam]

/-- Weyl perturbation & bulk-energy asymptotic for a fixed network Hamiltonian `H` obtained by
    perturbing `r` open chains (`m a ≥ 1`) + auxiliary space by `V` with `opNormBoundGen V K`. -/
theorem network_groundEnergy_asymp (h : BaseTraceHyp) {r : ℕ} {m : Fin r → ℕ}
    (hm : ∀ a : Fin r, 1 ≤ m a) {ι_ext : Type*} [Fintype ι_ext] [DecidableEq ι_ext] [Nonempty ι_ext]
    {H : Matrix ((∀ a : Fin r, ChainIdx (m a)) × ι_ext)
      ((∀ a : Fin r, ChainIdx (m a)) × ι_ext) ℂ}
    (hH : H.IsHermitian) {K : ℝ}
    (hK : opNormBoundGen (H - decoupledNetworkHam r m ι_ext) K) :
    |hermGroundEnergy hH - ∑ a : Fin r, openChainGroundEnergy (m a)| ≤ K ∧
    |hermGroundEnergy hH - ((∑ a : Fin r, m a : ℕ) : ℝ) * bulkEnergy h| ≤
      K + openChainEndConst h * (r : ℝ) := by
  have h1 : |hermGroundEnergy hH - ∑ a : Fin r, openChainGroundEnergy (m a)| ≤ K := by
    rw [← hermGroundEnergy_decoupledNetworkHam r m ι_ext]
    exact abs_hermGroundEnergy_sub_le hH (decoupledNetworkHam_isHermitian r m ι_ext) hK
  refine ⟨h1, ?_⟩
  have hsum_err : |∑ a : Fin r, openChainGroundEnergy (m a) -
      ((∑ a : Fin r, m a : ℕ) : ℝ) * bulkEnergy h| ≤ openChainEndConst h * (r : ℝ) := by
    have hrew : (∑ a : Fin r, openChainGroundEnergy (m a)) -
        ((∑ a : Fin r, m a : ℕ) : ℝ) * bulkEnergy h =
        ∑ a : Fin r, (openChainGroundEnergy (m a) - (m a : ℝ) * bulkEnergy h) := by
      rw [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [hrew]
    calc |∑ a : Fin r, (openChainGroundEnergy (m a) - (m a : ℝ) * bulkEnergy h)|
        ≤ ∑ a : Fin r, |openChainGroundEnergy (m a) - (m a : ℝ) * bulkEnergy h| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin r, openChainEndConst h :=
          Finset.sum_le_sum fun a _ => abs_openChainGroundEnergy_sub_bulk_le h (hm a)
      _ = openChainEndConst h * (r : ℝ) := by simp [mul_comm]
  calc |hermGroundEnergy hH - ((∑ a : Fin r, m a : ℕ) : ℝ) * bulkEnergy h|
      = |(hermGroundEnergy hH - ∑ a : Fin r, openChainGroundEnergy (m a)) +
          (∑ a : Fin r, openChainGroundEnergy (m a) -
            ((∑ a : Fin r, m a : ℕ) : ℝ) * bulkEnergy h)| := by ring_nf
    _ ≤ |hermGroundEnergy hH - ∑ a : Fin r, openChainGroundEnergy (m a)| +
          |∑ a : Fin r, openChainGroundEnergy (m a) -
            ((∑ a : Fin r, m a : ℕ) : ℝ) * bulkEnergy h| := abs_add_le _ _
    _ ≤ K + openChainEndConst h * (r : ℝ) := add_le_add h1 hsum_err

/-- Existence of a logarithmic doubling time `t₀ = doublingTime j₀ ≤ C₀ · log(M + 2)` such that
    `M · (bulkEnergy h - eOfTime t₀) ≤ 1`. -/
theorem exists_doublingTime_for_cells (h : BaseTraceHyp) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ M : ℕ, ∃ j₀ : ℕ,
      (M : ℝ) * (bulkEnergy h - eOfTime (doublingTime j₀)) ≤ 1 ∧
      doublingTime j₀ ≤ C₀ * Real.log ((M : ℝ) + 2) := by
  let C_e : ℝ := 1 / (16 * (1 - h.x0))
  let c_e : ℝ := 2 * c_rate h / 3
  have h1mx : 0 < 1 - h.x0 := sub_pos.mpr h.hx0_lt
  have hCe_pos : 0 < C_e := by dsimp [C_e]; positivity
  have hce_pos : 0 < c_e := by dsimp [c_e]; linarith [c_rate_pos h]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C₀ : ℝ := max (24 / Real.log 2) ((2 / c_e) * (1 + |Real.log C_e| / Real.log 2))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (div_pos (by norm_num) hlog2) (le_max_left _ _)
  refine ⟨C₀, hC₀_pos, fun M => ?_⟩
  let R : ℝ := max 12 ((1 / c_e) * Real.log (max 1 (C_e * ((M : ℝ) + 2))))
  have hR_ge12 : 12 ≤ R := le_max_left _ _
  have hex : ∃ j : ℕ, R ≤ doublingTime j := by
    obtain ⟨n, hn⟩ := exists_nat_gt R
    refine ⟨n, ?_⟩
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      have : n ≤ 2 ^ n := Nat.le_of_lt (Nat.lt_two_pow_self)
      exact_mod_cast this
    unfold doublingTime doublingLen; push_cast; linarith
  classical
  let j₀ : ℕ := Nat.find hex
  have hj₀_ge : R ≤ doublingTime j₀ := Nat.find_spec hex
  have hj₀_le : doublingTime j₀ ≤ 2 * R := by
    by_cases h0 : j₀ = 0
    · rw [h0]; unfold doublingTime doublingLen; push_cast; linarith
    · have hlt : ¬ (R ≤ doublingTime (j₀ - 1)) := Nat.find_min hex (by omega)
      push Not at hlt
      have hsucc : doublingTime j₀ = 2 * doublingTime (j₀ - 1) := by
        rw [← doublingTime_succ, show j₀ - 1 + 1 = j₀ by omega]
      linarith
  refine ⟨j₀, ?_, ?_⟩
  · have hstep := bulkEnergy_sub_eOfTime_le_time h j₀
    have hexp_arg : (1 / c_e) * Real.log (max 1 (C_e * ((M : ℝ) + 2))) ≤ doublingTime j₀ :=
      le_trans (le_max_right _ _) hj₀_ge
    have hneg : -c_e * doublingTime j₀ ≤ -Real.log (max 1 (C_e * ((M : ℝ) + 2))) := by
      have hmul := mul_le_mul_of_nonneg_left hexp_arg hce_pos.le
      rw [one_div, mul_inv_cancel_left₀ hce_pos.ne'] at hmul
      linarith
    have hmax_pos : 0 < max 1 (C_e * ((M : ℝ) + 2)) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hexp_le : Real.exp (-c_e * doublingTime j₀) ≤ (max 1 (C_e * ((M : ℝ) + 2)))⁻¹ := by
      calc Real.exp (-c_e * doublingTime j₀)
          ≤ Real.exp (-Real.log (max 1 (C_e * ((M : ℝ) + 2)))) := Real.exp_le_exp.mpr hneg
        _ = (Real.exp (Real.log (max 1 (C_e * ((M : ℝ) + 2)))))⁻¹ := Real.exp_neg _
        _ = (max 1 (C_e * ((M : ℝ) + 2)))⁻¹ := by rw [Real.exp_log hmax_pos]
    have hCe_exp : C_e * Real.exp (-c_e * doublingTime j₀) ≤ 1 / ((M : ℝ) + 2) := by
      have hinv : (max 1 (C_e * ((M : ℝ) + 2)))⁻¹ ≤ (C_e * ((M : ℝ) + 2))⁻¹ :=
        inv_anti₀ (by positivity) (le_max_right _ _)
      calc C_e * Real.exp (-c_e * doublingTime j₀)
          ≤ C_e * (C_e * ((M : ℝ) + 2))⁻¹ := mul_le_mul_of_nonneg_left (le_trans hexp_le hinv) hCe_pos.le
        _ = 1 / ((M : ℝ) + 2) := by field_simp [hCe_pos.ne', (by positivity : (M : ℝ) + 2 ≠ 0)]
    calc (M : ℝ) * (bulkEnergy h - eOfTime (doublingTime j₀))
        ≤ (M : ℝ) * (C_e * Real.exp (-c_e * doublingTime j₀)) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg M)
      _ ≤ (M : ℝ) * (1 / ((M : ℝ) + 2)) := mul_le_mul_of_nonneg_left hCe_exp (Nat.cast_nonneg M)
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity : (0 : ℝ) < (M : ℝ) + 2)]
          linarith
  · have hlogM_ge : Real.log 2 ≤ Real.log ((M : ℝ) + 2) :=
      Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) M])
    have hlogM_pos : 0 < Real.log ((M : ℝ) + 2) := lt_of_lt_of_le hlog2 hlogM_ge
    have h24 : (24 : ℝ) ≤ C₀ * Real.log ((M : ℝ) + 2) := by
      calc (24 : ℝ) = (24 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
        _ ≤ C₀ * Real.log ((M : ℝ) + 2) :=
            mul_le_mul (le_max_left _ _) hlogM_ge hlog2.le hC₀_pos.le
    have hlog_max : Real.log (max 1 (C_e * ((M : ℝ) + 2))) ≤
        (1 + |Real.log C_e| / Real.log 2) * Real.log ((M : ℝ) + 2) := by
      by_cases hle : C_e * ((M : ℝ) + 2) ≤ 1
      · rw [max_eq_left hle, Real.log_one]
        exact mul_nonneg (by positivity) hlogM_pos.le
      · push Not at hle
        rw [max_eq_right hle.le, Real.log_mul hCe_pos.ne' (by positivity)]
        have h1 : Real.log C_e ≤ (|Real.log C_e| / Real.log 2) * Real.log ((M : ℝ) + 2) := by
          calc Real.log C_e ≤ |Real.log C_e| := le_abs_self _
            _ = (|Real.log C_e| / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
            _ ≤ (|Real.log C_e| / Real.log 2) * Real.log ((M : ℝ) + 2) :=
                mul_le_mul_of_nonneg_left hlogM_ge (by positivity)
        linarith
    have h2log : 2 * ((1 / c_e) * Real.log (max 1 (C_e * ((M : ℝ) + 2)))) ≤
        C₀ * Real.log ((M : ℝ) + 2) := by
      calc 2 * ((1 / c_e) * Real.log (max 1 (C_e * ((M : ℝ) + 2))))
          = (2 / c_e) * Real.log (max 1 (C_e * ((M : ℝ) + 2))) := by ring
        _ ≤ (2 / c_e) * ((1 + |Real.log C_e| / Real.log 2) * Real.log ((M : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left hlog_max (by positivity)
        _ = ((2 / c_e) * (1 + |Real.log C_e| / Real.log 2)) * Real.log ((M : ℝ) + 2) := by ring
        _ ≤ C₀ * Real.log ((M : ℝ) + 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hlogM_pos.le
    calc doublingTime j₀ ≤ 2 * R := hj₀_le
      _ = max 24 (2 * ((1 / c_e) * Real.log (max 1 (C_e * ((M : ℝ) + 2))))) := by
          dsimp [R]; rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      _ ≤ C₀ * Real.log ((M : ℝ) + 2) := max_le h24 h2log

/-- **Step 5 (Doubling-time normalized trace bounds for fixed networks)**:
    For a network Hamiltonian `H` obtained by perturbing `r` open chains (`m a ≥ 1`,
    total cells `M = ∑ a, m a`) and auxiliary space `ι_ext` by `V` with `opNormBoundGen V K`:
    1. At EVERY `t ≥ 0`: `Z_H(t) ≤ |ι_ext| · exp(K t) · λ_t^M`.
    2. At EVERY doubling time `t = doublingTime j` with `M · (e - e_t) ≤ 1`:
       `exp(-(1 + K + C_end · r) t) · λ_t^M ≤ Z_H(t)`. -/
theorem fixed_network_trace_bounds (h : BaseTraceHyp) {r : ℕ} {m : Fin r → ℕ}
    (hm : ∀ a : Fin r, 1 ≤ m a) {ι_ext : Type*} [Fintype ι_ext] [DecidableEq ι_ext] [Nonempty ι_ext]
    {H : Matrix ((∀ a : Fin r, ChainIdx (m a)) × ι_ext)
      ((∀ a : Fin r, ChainIdx (m a)) × ι_ext) ℂ}
    (hH : H.IsHermitian) {K : ℝ}
    (hK : opNormBoundGen (H - decoupledNetworkHam r m ι_ext) K) :
    let M : ℕ := ∑ a : Fin r, m a
    (∀ t : ℝ, 0 ≤ t → partFn hH t ≤ (Fintype.card ι_ext : ℝ) * Real.exp (K * t) * (transferLambda t) ^ M) ∧
    (∀ j : ℕ, (M : ℝ) * (bulkEnergy h - eOfTime (doublingTime j)) ≤ 1 →
      Real.exp (-(1 + K + openChainEndConst h * (r : ℝ)) * doublingTime j) *
        (transferLambda (doublingTime j)) ^ M ≤ partFn hH (doublingTime j)) := by
  intro M
  constructor
  · intro t ht
    have hpert := (partFn_perturbation_bounds hH (decoupledNetworkHam_isHermitian r m ι_ext) hK ht).2
    rw [partFn_decoupledNetworkHam] at hpert
    have hprod_le : ∏ a : Fin r, openPartFn (m a) t ≤ (transferLambda t) ^ M := by
      have h1 : ∀ S : Finset (Fin r),
          ∏ a ∈ S, openPartFn (m a) t ≤ ∏ a ∈ S, (transferLambda t) ^ (m a) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (openPartFn_le_transferLambda_pow (hm a) ht) ih
            (Finset.prod_nonneg fun b _ => (openPartFn_pos (m b) t).le)
            (pow_nonneg (transferLambda_pos ht).le _)
      have h2 := h1 Finset.univ
      rwa [Finset.prod_pow_eq_pow_sum] at h2
    calc partFn hH t
        ≤ Real.exp (t * K) * ((Fintype.card ι_ext : ℝ) * ∏ a : Fin r, openPartFn (m a) t) := hpert
      _ = (Fintype.card ι_ext : ℝ) * Real.exp (K * t) * ∏ a : Fin r, openPartFn (m a) t := by
          rw [mul_comm t K]; ring
      _ ≤ (Fintype.card ι_ext : ℝ) * Real.exp (K * t) * (transferLambda t) ^ M :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
  · intro j hMj
    set t := doublingTime j
    have ht_pos : 0 < t := doublingTime_pos j
    have hE := (network_groundEnergy_asymp h hm hH hK).2
    have hE_ub : hermGroundEnergy hH ≤ (M : ℝ) * eOfTime t + (1 + K + openChainEndConst h * (r : ℝ)) := by
      have h1 := (abs_le.mp hE).2
      linarith
    have hneg : -(1 + K + openChainEndConst h * (r : ℝ)) * t + (-t * (M : ℝ) * eOfTime t) ≤
        -t * hermGroundEnergy hH := by nlinarith
    calc Real.exp (-(1 + K + openChainEndConst h * (r : ℝ)) * t) * (transferLambda t) ^ M
        = Real.exp (-(1 + K + openChainEndConst h * (r : ℝ)) * t) *
            Real.exp (-t * (M : ℝ) * eOfTime t) := by rw [transferLambda_pow_eq_exp_eOfTime ht_pos M]
      _ = Real.exp (-(1 + K + openChainEndConst h * (r : ℝ)) * t + (-t * (M : ℝ) * eOfTime t)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (-t * hermGroundEnergy hH) := Real.exp_le_exp.mpr hneg
      _ ≤ partFn hH t := partFn_ge_exp_neg_ground hH t

/-- **Step 5 (Shifted partition-function bound for fixed networks)**:
    For any doubling scale `j₀` with `M · (e - e_{t₀}) ≤ 1` (`t₀ = doublingTime j₀`) and ANY `t ≥ t₀`:
    `∑ i, exp(-t (E_i - E₀)) ≤ ∑ i, exp(-t₀ (E_i - E₀)) ≤ |ι_ext| · exp((1 + 2K + C_end · r) t₀)`. -/
theorem shifted_partFn_le (h : BaseTraceHyp) {r : ℕ} {m : Fin r → ℕ}
    (hm : ∀ a : Fin r, 1 ≤ m a) {ι_ext : Type*} [Fintype ι_ext] [DecidableEq ι_ext] [Nonempty ι_ext]
    {H : Matrix ((∀ a : Fin r, ChainIdx (m a)) × ι_ext)
      ((∀ a : Fin r, ChainIdx (m a)) × ι_ext) ℂ}
    (hH : H.IsHermitian) {K : ℝ}
    (hK : opNormBoundGen (H - decoupledNetworkHam r m ι_ext) K)
    {j₀ : ℕ} (hM0 : ((∑ a : Fin r, m a : ℕ) : ℝ) * (bulkEnergy h - eOfTime (doublingTime j₀)) ≤ 1)
    {t : ℝ} (ht : doublingTime j₀ ≤ t) :
    ∑ i, Real.exp (-t * (hH.eigenvalues i - hermGroundEnergy hH)) ≤
      (Fintype.card ι_ext : ℝ) *
        Real.exp ((1 + 2 * K + openChainEndConst h * (r : ℝ)) * doublingTime j₀) := by
  set t₀ := doublingTime j₀
  set M : ℕ := ∑ a : Fin r, m a
  have ht₀_pos : 0 < t₀ := doublingTime_pos j₀
  have hmono : ∑ i, Real.exp (-t * (hH.eigenvalues i - hermGroundEnergy hH)) ≤
      ∑ i, Real.exp (-t₀ * (hH.eigenvalues i - hermGroundEnergy hH)) := by
    refine Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr ?_
    have hnn : 0 ≤ hH.eigenvalues i - hermGroundEnergy hH :=
      sub_nonneg.mpr (hermGroundEnergy_le_eigenvalues hH i)
    nlinarith
  have hshift_eq : ∑ i, Real.exp (-t₀ * (hH.eigenvalues i - hermGroundEnergy hH)) =
      Real.exp (t₀ * hermGroundEnergy hH) * partFn hH t₀ := by
    unfold partFn; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [← Real.exp_add]; congr 1; ring
  have hub := (fixed_network_trace_bounds h hm hH hK).1 t₀ ht₀_pos.le
  have hE_ub : hermGroundEnergy hH ≤ (M : ℝ) * eOfTime t₀ + (1 + K + openChainEndConst h * (r : ℝ)) := by
    have h1 := (abs_le.mp (network_groundEnergy_asymp h hm hH hK).2).2
    linarith
  calc ∑ i, Real.exp (-t * (hH.eigenvalues i - hermGroundEnergy hH))
      ≤ Real.exp (t₀ * hermGroundEnergy hH) * partFn hH t₀ := by rw [← hshift_eq]; exact hmono
    _ ≤ Real.exp (t₀ * hermGroundEnergy hH) *
          ((Fintype.card ι_ext : ℝ) * Real.exp (K * t₀) * (transferLambda t₀) ^ M) :=
        mul_le_mul_of_nonneg_left hub (Real.exp_pos _).le
    _ = (Fintype.card ι_ext : ℝ) *
          Real.exp (t₀ * hermGroundEnergy hH + K * t₀ + (-t₀ * (M : ℝ) * eOfTime t₀)) := by
        rw [transferLambda_pow_eq_exp_eOfTime ht₀_pos M, Real.exp_add, Real.exp_add]; ring
    _ ≤ (Fintype.card ι_ext : ℝ) *
          Real.exp ((1 + 2 * K + openChainEndConst h * (r : ℝ)) * t₀) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
        nlinarith

/-- **Step 5 (Polynomial bound on shifted partition function)**:
    Combining `exists_doublingTime_for_cells` and `shifted_partFn_le`, there is a universal
    constant `C₀ > 0` (depending only on `h`) giving a doubling scale `t₀ ≤ C₀ · log(M + 2)`
    above which `∑ i, exp(-t (E_i - E₀)) ≤ |ι_ext| · (M + 2)^{(1 + 2K + C_end · r) C₀}`. -/
theorem shifted_partFn_le_poly (h : BaseTraceHyp) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {r : ℕ} {m : Fin r → ℕ}, (∀ a : Fin r, 1 ≤ m a) →
        ∀ {ι_ext : Type*} [Fintype ι_ext] [DecidableEq ι_ext] [Nonempty ι_ext]
          {H : Matrix ((∀ a : Fin r, ChainIdx (m a)) × ι_ext)
            ((∀ a : Fin r, ChainIdx (m a)) × ι_ext) ℂ}
          (hH : H.IsHermitian) {K : ℝ},
          opNormBoundGen (H - decoupledNetworkHam r m ι_ext) K →
          let M : ℕ := ∑ a : Fin r, m a
          ∃ j₀ : ℕ, doublingTime j₀ ≤ C₀ * Real.log ((M : ℝ) + 2) ∧
            ∀ t : ℝ, doublingTime j₀ ≤ t →
              ∑ i, Real.exp (-t * (hH.eigenvalues i - hermGroundEnergy hH)) ≤
                (Fintype.card ι_ext : ℝ) *
                  ((M : ℝ) + 2) ^ ((1 + 2 * K + openChainEndConst h * (r : ℝ)) * C₀) := by
  obtain ⟨C₀, hC₀_pos, hdoub⟩ := exists_doublingTime_for_cells h
  refine ⟨C₀, hC₀_pos, ?_⟩
  intro r m hm ι_ext _ _ _ H hH K hK M
  obtain ⟨j₀, hM0, hj₀_le⟩ := hdoub M
  refine ⟨j₀, hj₀_le, fun t ht => ?_⟩
  have h1 := shifted_partFn_le h hm hH hK hM0 ht
  have hA_nn : 0 ≤ 1 + 2 * K + openChainEndConst h * (r : ℝ) := by
    have hK0 : 0 ≤ K := hK.1
    have hCe := openChainEndConst_pos h
    positivity
  have hM2_pos : (0 : ℝ) < (M : ℝ) + 2 := by positivity
  refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [Real.rpow_def_of_pos hM2_pos]
  refine Real.exp_le_exp.mpr ?_
  calc (1 + 2 * K + openChainEndConst h * (r : ℝ)) * doublingTime j₀
      ≤ (1 + 2 * K + openChainEndConst h * (r : ℝ)) * (C₀ * Real.log ((M : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hj₀_le hA_nn
    _ = Real.log ((M : ℝ) + 2) * ((1 + 2 * K + openChainEndConst h * (r : ℝ)) * C₀) := by ring

/-- **Step 5 (Excited-weight exponential tail)**:
    For any Hermitian `H`, gap `g > 0`, and `t ≥ 2 t₀` (`t₀ ≥ 0`), the total Boltzmann weight of
    all eigenvalues at least `g` above the ground energy is bounded by
    `exp(-t g / 2) · ∑ i, exp(-t₀ (E_i - E₀))`. -/
theorem gibbs_excited_weight_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {g t₀ t : ℝ}
    (hg : 0 < g) (ht₀ : 0 ≤ t₀) (ht : 2 * t₀ ≤ t) :
    ∑ i ∈ Finset.univ.filter (fun i => hermGroundEnergy hH + g ≤ hH.eigenvalues i),
      Real.exp (-t * (hH.eigenvalues i - hermGroundEnergy hH)) ≤
    Real.exp (-t * g / 2) * ∑ i : ι, Real.exp (-t₀ * (hH.eigenvalues i - hermGroundEnergy hH)) := by
  rw [Finset.mul_sum]
  calc ∑ i ∈ Finset.univ.filter (fun i => hermGroundEnergy hH + g ≤ hH.eigenvalues i),
        Real.exp (-t * (hH.eigenvalues i - hermGroundEnergy hH))
      ≤ ∑ i ∈ Finset.univ.filter (fun i => hermGroundEnergy hH + g ≤ hH.eigenvalues i),
          Real.exp (-t * g / 2) * Real.exp (-t₀ * (hH.eigenvalues i - hermGroundEnergy hH)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hgi : g ≤ hH.eigenvalues i - hermGroundEnergy hH := by
          have := (Finset.mem_filter.mp hi).2; linarith
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have ht_nn : 0 ≤ t := by linarith
        nlinarith
    _ ≤ ∑ i : ι, Real.exp (-t * g / 2) * Real.exp (-t₀ * (hH.eigenvalues i - hermGroundEnergy hH)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

/-- **Step 5 (Gibbs-to-ground trace-norm convergence for gapped unique-ground-state Hamiltonians)**:
    If `H` has a unique ground state `ψ₀` (`normSqG ψ₀ = 1`, `H *ᵥ ψ₀ = E₀ • ψ₀`) and spectral
    gap `g > 0` (`∀ i ≠ i₀, E₀ + g ≤ E_i`), then for any `t ≥ 2 t₀` (`t₀ ≥ 0`),
    `traceNorm (gibbsState hH t - ketBra ψ₀ ψ₀) ≤ 2 · exp(-t g / 2) · ∑ i, exp(-t₀ (E_i - E₀))`. -/
theorem gibbs_ground_traceNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ₀ : ι → ℂ} (hψ₀_norm : normSqG ψ₀ = 1)
    (hψ₀_eig : H *ᵥ ψ₀ = ((hermGroundEnergy hH : ℝ) : ℂ) • ψ₀)
    {i₀ : ι} (hi₀ : hH.eigenvalues i₀ = hermGroundEnergy hH)
    {g : ℝ} (hg : 0 < g) (hgap : ∀ i : ι, i ≠ i₀ → hermGroundEnergy hH + g ≤ hH.eigenvalues i)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : 2 * t₀ ≤ t) :
    traceNorm (gibbsState hH t - ketBra ψ₀ ψ₀) ≤
      2 * Real.exp (-t * g / 2) *
        ∑ i : ι, Real.exp (-t₀ * (hH.eigenvalues i - hermGroundEnergy hH)) := by
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  -- Show `ψ₀` is a unit-modulus scalar multiple of column `i₀` of `U`, hence `ketBra ψ₀ ψ₀ = U diag(δ_{i₀}) Uᴴ`
  set w : ι → ℂ := Uᴴ *ᵥ ψ₀
  have hnw : normSqG w = 1 := by
    have hU' : Uᴴᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hU1
    rw [normSq_unitary_mulVec hU' ψ₀, hψ₀_norm]
  have hw_zero : ∀ i : ι, i ≠ i₀ → w i = 0 := by
    intro i hi
    have hUDU := herm_spectral_decomp hH
    have hDw : Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) *ᵥ w =
        ((hermGroundEnergy hH : ℝ) : ℂ) • w := by
      calc Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) *ᵥ w
          = (Uᴴ * U) *ᵥ (Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) *ᵥ (Uᴴ *ᵥ ψ₀)) := by
              rw [hU2, one_mulVec]
        _ = Uᴴ *ᵥ ((U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ) *ᵥ ψ₀) := by
              simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = Uᴴ *ᵥ (H *ᵥ ψ₀) := by rw [← hUDU]
        _ = Uᴴ *ᵥ (((hermGroundEnergy hH : ℝ) : ℂ) • ψ₀) := by rw [hψ₀_eig]
        _ = ((hermGroundEnergy hH : ℝ) : ℂ) • w := by rw [Matrix.mulVec_smul]
    have hcomp := congr_fun hDw i
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hcomp
    have hne : ((hH.eigenvalues i : ℝ) : ℂ) - ((hermGroundEnergy hH : ℝ) : ℂ) ≠ 0 := by
      intro hz
      have hre : hH.eigenvalues i = hermGroundEnergy hH := by
        exact_mod_cast sub_eq_zero.mp hz
      linarith [hgap i hi]
    have hmul : (((hH.eigenvalues i : ℝ) : ℂ) - ((hermGroundEnergy hH : ℝ) : ℂ)) * w i = 0 := by
      linear_combination hcomp
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hwi₀_normSq : Complex.normSq (w i₀) = 1 := by
    rw [← hnw]; unfold normSqG
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hz : ∑ i ∈ Finset.univ.erase i₀, Complex.normSq (w i) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hw_zero i (Finset.mem_erase.mp hi).1, map_zero]
    linarith
  have hψ₀_eq : ∀ r : ι, ψ₀ r = w i₀ * U r i₀ := fun r => by
    have h1 : ψ₀ = U *ᵥ w := by dsimp [w]; rw [Matrix.mulVec_mulVec, hU1, one_mulVec]
    conv_lhs => rw [h1]
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single i₀]
    · ring
    · intro k _ hk; rw [hw_zero k hk, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  have hkb : ketBra ψ₀ ψ₀ = U * Matrix.diagonal (fun i : ι => if i = i₀ then (1 : ℂ) else 0) * Uᴴ := by
    ext r c
    simp only [ketBra, outer, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      conjTranspose_apply, hψ₀_eq]
    rw [Finset.sum_eq_single i₀]
    · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        star_mul']
      have hsm : w i₀ * star (w i₀) = 1 := by
        rw [mul_comm, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          ← Complex.normSq_eq_norm_sq, hwi₀_normSq, Complex.ofReal_one]
      calc w i₀ * U r i₀ * (star (w i₀) * star (U c i₀))
          = (w i₀ * star (w i₀)) * (U r i₀ * star (U c i₀)) := by ring
        _ = U r i₀ * star (U c i₀) := by rw [hsm, one_mul]
    · intro k _ hk
      have hin : ∑ x : ι, U r x * (if x = k then (if x = i₀ then (1 : ℂ) else 0) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          by_cases hxk : x = k
          · subst hxk; simp [hk]
          · simp [hxk]
      rw [hin, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  set Z := partFn hH t
  have hZ_pos : 0 < Z := partFn_pos hH t
  let p : ι → ℝ := fun i => Real.exp (-t * hH.eigenvalues i) / Z
  have hp_pos : ∀ i, 0 < p i := fun i => div_pos (Real.exp_pos _) hZ_pos
  have hp_sum : ∑ i : ι, p i = 1 := by
    simp only [p, ← Finset.sum_div]; exact div_self hZ_pos.ne'
  let d : ι → ℝ := fun i => if i = i₀ then p i₀ - 1 else p i
  have hdiff_diag : gibbsState hH t - ketBra ψ₀ ψ₀ =
      U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ := by
    unfold gibbsState hermExp hermFunGen
    rw [hkb, ← Matrix.smul_mul, ← Matrix.mul_smul, ← sub_mul, ← mul_sub]
    congr 2; ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, d, p, Z]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = i₀
      · subst hi; simp only [↓reduceIte]; push_cast; ring
      · simp only [↓reduceIte, ite_eq_right hi, sub_zero]; push_cast; ring
    · simp [hij]
  have hpi₀_sub : p i₀ - 1 = -(∑ i ∈ Finset.univ.erase i₀, p i) := by
    have h1 := hp_sum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h1
    linarith
  have htn_eq : traceNorm (gibbsState hH t - ketBra ψ₀ ψ₀) =
      2 * ∑ i ∈ Finset.univ.erase i₀, p i := by
    rw [hdiff_diag, traceNorm_unitary_diag hU1 hU2 d,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, p i :=
      Finset.sum_nonneg fun i _ => (hp_pos i).le
    have hd0 : |d i₀| = ∑ i ∈ Finset.univ.erase i₀, p i := by
      simp only [d, ↓reduceIte, hpi₀_sub, abs_neg, abs_of_nonneg hsum_nn]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, |d i| = ∑ i ∈ Finset.univ.erase i₀, p i :=
      Finset.sum_congr rfl fun i hi => by
        simp only [d, ite_eq_right (Finset.mem_erase.mp hi).1, abs_of_pos (hp_pos i)]
    rw [hd0, hrest]; ring
  rw [htn_eq]
  have hZ_ge : Real.exp (-t * hermGroundEnergy hH) ≤ Z := partFn_ge_exp_neg_ground hH t
  have hpi_le : ∀ i : ι, p i ≤ Real.exp (-t * (hH.eigenvalues i - hermGroundEnergy hH)) := fun i => by
    dsimp only [p]
    calc Real.exp (-t * hH.eigenvalues i) / Z
        ≤ Real.exp (-t * hH.eigenvalues i) / Real.exp (-t * hermGroundEnergy hH) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hZ_ge
      _ = Real.exp (-t * (hH.eigenvalues i - hermGroundEnergy hH)) := by
          rw [← Real.exp_sub]; congr 1; ring
  have hsub : Finset.univ.erase i₀ ⊆
      Finset.univ.filter (fun i => hermGroundEnergy hH + g ≤ hH.eigenvalues i) := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgap i (Finset.mem_erase.mp hi).1⟩
  have hsum_le : ∑ i ∈ Finset.univ.erase i₀, p i ≤
      ∑ i ∈ Finset.univ.filter (fun i => hermGroundEnergy hH + g ≤ hH.eigenvalues i),
        Real.exp (-t * (hH.eigenvalues i - hermGroundEnergy hH)) := by
    calc ∑ i ∈ Finset.univ.erase i₀, p i
        ≤ ∑ i ∈ Finset.univ.erase i₀, Real.exp (-t * (hH.eigenvalues i - hermGroundEnergy hH)) :=
          Finset.sum_le_sum fun i _ => hpi_le i
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => hermGroundEnergy hH + g ≤ hH.eigenvalues i),
            Real.exp (-t * (hH.eigenvalues i - hermGroundEnergy hH)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
  have htail := gibbs_excited_weight_le hH hg ht₀ ht
  linarith [mul_le_mul_of_nonneg_left (le_trans hsum_le htail) (by norm_num : (0 : ℝ) ≤ 2)]

/-- Rayleigh-gap version of `gibbs_ground_traceNorm_le`: derives the eigenbasis gap directly from
    `∀ v, star ψ₀ ⬝ᵥ v = 0 → (E₀ + g) · normSqG v ≤ rayleighG H v`. -/
theorem gibbs_ground_traceNorm_le_of_rayleigh_gap {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ₀ : ι → ℂ} (hψ₀_norm : normSqG ψ₀ = 1)
    (hψ₀_eig : H *ᵥ ψ₀ = ((hermGroundEnergy hH : ℝ) : ℂ) • ψ₀)
    {g : ℝ} (hg : 0 < g)
    (hray_gap : ∀ v : ι → ℂ, star ψ₀ ⬝ᵥ v = 0 →
      (hermGroundEnergy hH + g) * normSqG v ≤ rayleighG H v)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : 2 * t₀ ≤ t) :
    traceNorm (gibbsState hH t - ketBra ψ₀ ψ₀) ≤
      2 * Real.exp (-t * g / 2) *
        ∑ i : ι, Real.exp (-t₀ * (hH.eigenvalues i - hermGroundEnergy hH)) := by
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_hermGroundEnergy hH
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hcol_norm : ∀ i : ι, normSqG (fun r => U r i) = 1 := fun i => by
    rw [← normSqG_eq_dotProduct_re]
    have hdot : star (fun r => U r i) ⬝ᵥ (fun r => U r i) = (Uᴴ * U) i i := by
      simp [Matrix.mul_apply, dotProduct]
    rw [hdot, hU2]; simp
  have hcol_eig : ∀ i : ι, H *ᵥ (fun r => U r i) = ((hH.eigenvalues i : ℝ) : ℂ) • (fun r => U r i) := fun i => by
    have hUDU := herm_spectral_decomp hH
    have hUv : Uᴴ *ᵥ (fun r => U r i) = Pi.single i 1 := by
      ext k; have h := congr_fun (congr_fun hU2 k) i
      simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply, Pi.single_apply] using h
    calc H *ᵥ (fun r => U r i)
        = (U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ) *ᵥ (fun r => U r i) := by
            conv_lhs => rw [hUDU]
      _ = U *ᵥ (Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) *ᵥ Pi.single i 1) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUv]
      _ = U *ᵥ (((hH.eigenvalues i : ℝ) : ℂ) • Pi.single i 1) := by
            congr 1; ext k; by_cases hki : k = i <;> simp [Matrix.mulVec_diagonal, hki]
      _ = ((hH.eigenvalues i : ℝ) : ℂ) • (fun r => U r i) := by
            rw [Matrix.mulVec_smul]
            exact congrArg (((hH.eigenvalues i : ℝ) : ℂ) • ·) (funext fun r => by
              simp [mulVec, dotProduct, Pi.single_apply])
  have hcol_ray : ∀ i : ι, rayleighG H (fun r => U r i) = hH.eigenvalues i := fun i => by
    unfold rayleighG
    rw [hcol_eig i, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, normSqG_eq_dotProduct_re, hcol_norm i, mul_one]
  -- Every eigenvector `u` with `H *ᵥ u = E₀ • u` is a scalar multiple of `ψ₀`
  have huniq : ∀ u : ι → ℂ, H *ᵥ u = ((hermGroundEnergy hH : ℝ) : ℂ) • u →
      ∃ c : ℂ, u = c • ψ₀ := by
    intro u hu
    let c : ℂ := star ψ₀ ⬝ᵥ u
    let v : ι → ℂ := u - c • ψ₀
    have hv_orth : star ψ₀ ⬝ᵥ v = 0 := by
      dsimp only [v, c]
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hψ1 : star ψ₀ ⬝ᵥ ψ₀ = 1 := by
        apply Complex.ext
        · rw [normSqG_eq_dotProduct_re, hψ₀_norm, Complex.one_re]
        · simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.one_im]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hsm : star (ψ₀ k) * ψ₀ k = ((Complex.normSq (ψ₀ k) : ℝ) : ℂ) := by
            rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
          rw [hsm, Complex.ofReal_im]
      rw [hψ1, mul_one, sub_self]
    have hHv : H *ᵥ v = ((hermGroundEnergy hH : ℝ) : ℂ) • v := by
      dsimp only [v]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hu, hψ₀_eig, smul_sub, smul_comm]
    have hray_v : rayleighG H v = hermGroundEnergy hH * normSqG v := by
      unfold rayleighG
      rw [hHv, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, normSqG_eq_dotProduct_re]
    have hgap_v := hray_gap v hv_orth
    rw [hray_v] at hgap_v
    have hv_norm0 : normSqG v = 0 := by nlinarith [normSqG_nonneg v]
    have hv0 : v = 0 := (normSq_eq_zero_iff v).mp hv_norm0
    exact ⟨c, sub_eq_zero.mp hv0⟩
  -- For any `i ≠ i₀`, `col i U` is orthogonal to `col i₀ U` (hence orthogonal to `ψ₀`)!
  obtain ⟨c₀, hc₀_eq⟩ := huniq (fun r => U r i₀) (by rw [← hi₀]; exact hcol_eig i₀)
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hc₀_eq
    have h1 := hcol_norm i₀
    rw [hc₀_eq] at h1; simp [normSqG] at h1
  have hgap : ∀ i : ι, i ≠ i₀ → hermGroundEnergy hH + g ≤ hH.eigenvalues i := by
    intro i hi
    have horth_col : star (fun r => U r i₀) ⬝ᵥ (fun r => U r i) = 0 := by
      have hdot : star (fun r => U r i₀) ⬝ᵥ (fun r => U r i) = (Uᴴ * U) i₀ i := by
        simp [Matrix.mul_apply, dotProduct]
      rw [hdot, hU2, Matrix.one_apply, ite_eq_right hi.symm]
    have horth_ψ : star ψ₀ ⬝ᵥ (fun r => U r i) = 0 := by
      rw [hc₀_eq, star_smul, smul_dotProduct, smul_eq_mul] at horth_col
      exact (mul_eq_zero.mp horth_col).resolve_left (star_ne_zero.mpr hc₀_ne)
    have h1 := hray_gap (fun r => U r i) horth_ψ
    rw [hcol_norm i, mul_one, hcol_ray i] at h1
    exact h1
  exact gibbs_ground_traceNorm_le hH hψ₀_norm hψ₀_eig hi₀ hg hgap ht₀ ht

/-! ## Section 4 (Step 6): Distant-Bond Reduced-State Comparison Across `p` Separating Wires -/

/-- A finite-dimensional spin subsystem with `p` exposed spin-vector connector tips and an
    anti-unitary time-reversal symmetry `Θ = U ∘ conj` fixing `H` and negating each tip operator. -/
structure TimeRevPiece (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℕ) where
  H : Matrix ι ι ℂ
  hH : H.IsHermitian
  tip : Fin p → Fin 3 → Matrix ι ι ℂ
  htip : ∀ r α, (tip r α).IsHermitian
  U : Matrix ι ι ℂ
  hU1 : U * Uᴴ = 1
  hU2 : Uᴴ * U = 1
  hUH : U * H.map (starRingEnd ℂ) * Uᴴ = H
  hUtip : ∀ r α, U * (tip r α).map (starRingEnd ℂ) * Uᴴ = -(tip r α)

/-- Piece-side Trotter connector expansion operator `A_0 = 1`, `A_α = i √τ tip_r^α` (`α = 1, 2, 3`). -/
def tipAOp {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (A : TimeRevPiece ι p) (τ : ℝ) (r : Fin p) : Fin 4 → Matrix ι ι ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • A.tip r 0
  | ⟨2, _⟩ => (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • A.tip r 1
  | ⟨3, _⟩ => (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • A.tip r 2

private lemma map_star_mul_aux {ι κ μ : Type*} [Fintype κ]
    (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_star_one_aux {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℂ).map (starRingEnd ℂ) = 1 := by
  ext i j; simp [Matrix.one_apply]

private lemma map_star_smul_aux {ι κ : Type*} (c : ℂ) (A : Matrix ι κ ℂ) :
    (c • A).map (starRingEnd ℂ) = star c • A.map (starRingEnd ℂ) := by
  ext i j; simp

private lemma map_star_finProd_aux {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {s : ℕ} (f : Fin s → Matrix ι ι ℂ),
      (finProd f).map (starRingEnd ℂ) = finProd (fun ℓ => (f ℓ).map (starRingEnd ℂ))
  | 0, _ => by simp [finProd_zero]
  | s + 1, f => by
    rw [finProd_succ, finProd_succ, map_star_mul_aux, map_star_finProd_aux (fun ℓ => f ℓ.succ)]

private lemma kron_finProd_aux {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] :
    ∀ {s : ℕ} (f : Fin s → Matrix ι₁ ι₁ ℂ) (g : Fin s → Matrix ι₂ ι₂ ℂ),
      finProd (fun ℓ => f ℓ ⊗ₖ g ℓ) = finProd f ⊗ₖ finProd g
  | 0, _, _ => by simp [finProd_zero]
  | s + 1, f, g => by
    rw [finProd_succ, finProd_succ, finProd_succ,
      kron_finProd_aux (fun ℓ => f ℓ.succ) (fun ℓ => g ℓ.succ), ← Matrix.mul_kronecker_mul]

private lemma finProd_eq_list_prod_aux {α : Type*} [Monoid α] {r : ℕ} (f : Fin r → α) :
    finProd f = ((List.finRange r).map f).prod := rfl

private lemma list_sum_map_finRange {α : Type*} [AddCommMonoid α] {r : ℕ} (f : Fin r → α) :
    ((List.finRange r).map f).sum = ∑ i : Fin r, f i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih (fun i => f i.succ))

private lemma list_sum_flatMap_aux {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma sqrt_I_mul_self {τ : ℝ} (hτ : 0 ≤ τ) :
    (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) * (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) = -(τ : ℂ) := by
  have hr : ((Real.sqrt τ : ℝ) : ℂ) * ((Real.sqrt τ : ℝ) : ℂ) = (τ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hτ]
  calc (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) * (Complex.I * ((Real.sqrt τ : ℝ) : ℂ))
      = (Complex.I * Complex.I) * (((Real.sqrt τ : ℝ) : ℂ) * ((Real.sqrt τ : ℝ) : ℂ)) := by ring
    _ = (-1) * (τ : ℂ) := by rw [Complex.I_mul_I, hr]
    _ = -(τ : ℂ) := by ring

lemma timeRev_conj_tipAOp {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (A : TimeRevPiece ι p) (τ : ℝ) (r : Fin p) (α : Fin 4) :
    A.U * (tipAOp A τ r α).map (starRingEnd ℂ) * A.Uᴴ = tipAOp A τ r α := by
  have hc : star (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) = -(Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) := by
    simp
  fin_cases α
  · simp [tipAOp, A.hU1]
  · simp [tipAOp, map_star_smul_aux, A.hUtip, hc]
  · simp [tipAOp, map_star_smul_aux, A.hUtip, hc]
  · simp [tipAOp, map_star_smul_aux, A.hUtip, hc]

lemma timeRev_conj_hermExp {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (A : TimeRevPiece ι p) (τ : ℝ) :
    A.U * (hermExp A.hH τ).map (starRingEnd ℂ) * A.Uᴴ = hermExp A.hH τ :=
  hermFunGen_conj_antiunitary A.hH A.hU1 A.hU2 A.hUH _

lemma opNormBoundGen_timeRev_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (A : TimeRevPiece ι p) {X : Matrix ι ι ℂ} {M : ℝ} (hX : opNormBoundGen X M) :
    opNormBoundGen (A.U * X.map (starRingEnd ℂ) * A.Uᴴ) M := by
  have hmap : opNormBoundGen (X.map (starRingEnd ℂ)) M := by
    refine ⟨hX.1, fun v => ?_⟩
    have h1 : normSqG (X.map (starRingEnd ℂ) *ᵥ v) = normSqG (X *ᵥ star v) := by
      unfold normSqG
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc : star ((X.map star *ᵥ v) i) = (X *ᵥ star v) i := by
        simp [mulVec, dotProduct, star_sum]
      change Complex.normSq ((X.map star *ᵥ v) i) = Complex.normSq ((X *ᵥ star v) i)
      rw [← Complex.normSq_conj, ← RCLike.star_def, hc]
    have h2 : normSqG (star v) = normSqG v := by
      unfold normSqG; simp [RCLike.star_def, Complex.normSq_conj]
    rw [h1, ← h2]
    exact hX.2 (star v)
  have hU := opNormBoundGen_unitary A.hU2
  have hU' := opNormBoundGen_conjTranspose hU
  simpa [one_mul, mul_one] using opNormBoundGen_mul (opNormBoundGen_mul hU hmap) hU'

lemma sum_tipAOp_kron_tipAOp {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (A : TimeRevPiece ι p) {τ : ℝ} (hτ : 0 ≤ τ) (r : Fin p) :
    ∑ α : Fin 4, tipAOp A τ r α ⊗ₖ tipAOp A τ r α =
      (1 : Matrix (ι × ι) (ι × ι) ℂ) - (τ : ℂ) • ∑ β : Fin 3, A.tip r β ⊗ₖ A.tip r β := by
  have hsq := sqrt_I_mul_self hτ
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, tipAOp, Matrix.one_kronecker_one,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, hsq]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Doubled-network Hamiltonian on `ι × ι` obtained by joining `A` to a copy along all `p` tips. -/
def doubledHam {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (A : TimeRevPiece ι p) : Matrix (ι × ι) (ι × ι) ℂ :=
  kronSum A.H A.H + ∑ r : Fin p, ∑ β : Fin 3, A.tip r β ⊗ₖ A.tip r β

lemma doubledHam_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (A : TimeRevPiece ι p) : (doubledHam A).IsHermitian := by
  unfold doubledHam
  refine (kronSum_isHermitian A.hH A.hH).add ?_
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [conjTranspose_apply, Matrix.sum_apply, star_sum, Matrix.kroneckerMap_apply, star_mul']
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun β _ => ?_
  have h1 := congr_fun (congr_fun (A.htip r β).eq a) c
  have h2 := congr_fun (congr_fun (A.htip r β).eq b) d
  simp only [conjTranspose_apply] at h1 h2
  rw [h1, h2, mul_comm]

lemma partFn_doubledHam_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (A : TimeRevPiece ι p) {τ_tip : ℝ} (htip : ∀ r β, opNormBoundGen (A.tip r β) τ_tip)
    {t : ℝ} (ht : 0 ≤ t) :
    partFn (doubledHam_isHermitian A) t ≤
      Real.exp (t * (3 * (p : ℝ) * τ_tip ^ 2)) * (partFn A.hH t) ^ 2 := by
  have hV : opNormBoundGen (doubledHam A - kronSum A.H A.H) (3 * (p : ℝ) * τ_tip ^ 2) := by
    have hdiff : doubledHam A - kronSum A.H A.H =
        ∑ r : Fin p, ∑ β : Fin 3, A.tip r β ⊗ₖ A.tip r β := by
      unfold doubledHam; abel
    rw [hdiff]
    have hsum := opNormBoundGen_sum Finset.univ
      (fun r : Fin p => ∑ β : Fin 3, A.tip r β ⊗ₖ A.tip r β)
      (fun _ => 3 * τ_tip ^ 2) fun r _ => by
        have hin := opNormBoundGen_sum Finset.univ
          (fun β : Fin 3 => A.tip r β ⊗ₖ A.tip r β)
          (fun _ => τ_tip * τ_tip) fun β _ => opNormBoundGen_kron (htip r β) (htip r β)
        refine opNormBoundGen_mono hin (le_of_eq (by simp [sq]))
    refine opNormBoundGen_mono hsum (le_of_eq (by simp; ring))
  have hpert := (partFn_perturbation_bounds (doubledHam_isHermitian A)
    (kronSum_isHermitian A.hH A.hH) hV ht).2
  rw [partFn_kronSum A.hH A.hH t, ← sq] at hpert
  exact hpert

/-- Piece imaginary-time Trotter propagator for fixed connector histories `u : Fin p → HistIdx s`. -/
def pieceProp {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (A : TimeRevPiece ι p) (s : ℕ) (t : ℝ) (u : Fin p → HistIdx s) : Matrix ι ι ℂ :=
  let τ := t / (s : ℝ)
  finProd (fun ℓ : Fin s => hermExp A.hH τ * finProd (fun r : Fin p => tipAOp A τ r (u r ℓ)))

/-- Piece history vector `u_X(h) = Tr(X · pieceProp A s t h)`. -/
def pieceVec {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (A : TimeRevPiece ι p) (X : Matrix ι ι ℂ) (s : ℕ) (t : ℝ) :
    (Fin p → HistIdx s) → ℂ :=
  fun u => (X * pieceProp A s t u).trace

lemma timeRev_conj_pieceProp {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (A : TimeRevPiece ι p) (s : ℕ) (t : ℝ) (u : Fin p → HistIdx s) :
    A.U * (pieceProp A s t u).map (starRingEnd ℂ) * A.Uᴴ = pieceProp A s t u := by
  unfold pieceProp
  set τ := t / (s : ℝ)
  rw [map_star_finProd_aux, finProd_conj A.U A.Uᴴ A.hU1 A.hU2]
  refine finProd_congr fun ℓ => ?_
  rw [map_star_mul_aux, map_star_finProd_aux]
  calc A.U * ((hermExp A.hH τ).map (starRingEnd ℂ) *
          finProd (fun r : Fin p => (tipAOp A τ r (u r ℓ)).map (starRingEnd ℂ))) * A.Uᴴ
      = (A.U * (hermExp A.hH τ).map (starRingEnd ℂ) * A.Uᴴ) *
          (A.U * finProd (fun r : Fin p => (tipAOp A τ r (u r ℓ)).map (starRingEnd ℂ)) * A.Uᴴ) := by
          calc A.U * ((hermExp A.hH τ).map (starRingEnd ℂ) *
                finProd (fun r : Fin p => (tipAOp A τ r (u r ℓ)).map (starRingEnd ℂ))) * A.Uᴴ
              = A.U * (hermExp A.hH τ).map (starRingEnd ℂ) * 1 *
                  finProd (fun r : Fin p => (tipAOp A τ r (u r ℓ)).map (starRingEnd ℂ)) * A.Uᴴ := by
                  simp [Matrix.mul_assoc]
            _ = A.U * (hermExp A.hH τ).map (starRingEnd ℂ) * (A.Uᴴ * A.U) *
                  finProd (fun r : Fin p => (tipAOp A τ r (u r ℓ)).map (starRingEnd ℂ)) * A.Uᴴ := by
                  rw [A.hU2]
            _ = _ := by simp [Matrix.mul_assoc]
    _ = hermExp A.hH τ * finProd (fun r : Fin p => tipAOp A τ r (u r ℓ)) := by
          rw [timeRev_conj_hermExp A τ, finProd_conj A.U A.Uᴴ A.hU1 A.hU2]
          congr 1; exact finProd_congr fun r => timeRev_conj_tipAOp A τ r (u r ℓ)

lemma star_pieceVec {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (A : TimeRevPiece ι p) (X : Matrix ι ι ℂ) (s : ℕ) (t : ℝ) (u : Fin p → HistIdx s) :
    star (pieceVec A X s t u) =
      ((A.U * X.map (starRingEnd ℂ) * A.Uᴴ) * pieceProp A s t u).trace := by
  unfold pieceVec
  have htr_star : star (X * pieceProp A s t u).trace = ((X * pieceProp A s t u).map (starRingEnd ℂ)).trace := by
    simp [Matrix.trace, Matrix.diag]
  rw [htr_star, map_star_mul_aux]
  calc (X.map (starRingEnd ℂ) * (pieceProp A s t u).map (starRingEnd ℂ)).trace
      = (A.Uᴴ * A.U * X.map (starRingEnd ℂ) * (A.Uᴴ * A.U) *
          (pieceProp A s t u).map (starRingEnd ℂ)).trace := by
          rw [A.hU2]; simp
    _ = ((A.U * X.map (starRingEnd ℂ) * A.Uᴴ) *
          (A.U * (pieceProp A s t u).map (starRingEnd ℂ) * A.Uᴴ)).trace := by
          have hcyc := Matrix.trace_mul_comm A.Uᴴ
            (A.U * X.map (starRingEnd ℂ) * A.Uᴴ * A.U * (pieceProp A s t u).map (starRingEnd ℂ))
          simpa [Matrix.mul_assoc] using hcyc
    _ = ((A.U * X.map (starRingEnd ℂ) * A.Uᴴ) * pieceProp A s t u).trace := by
          rw [timeRev_conj_pieceProp]

lemma normSqG_pieceVec_eq_doubled_trotter {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (A : TimeRevPiece ι p) (X : Matrix ι ι ℂ) (s : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let X_TR := A.U * X.map (starRingEnd ℂ) * A.Uᴴ
    let Bs : List (Matrix (ι × ι) (ι × ι) ℂ) :=
      (List.finRange p).map (fun r => ∑ β : Fin 3, A.tip r β ⊗ₖ A.tip r β)
    ((normSqG (pieceVec A X s t) : ℝ) : ℂ) =
      ((X_TR ⊗ₖ X) *
        (hermExp (kronSum_isHermitian A.hH A.hH) (t / (s : ℝ)) *
          (Bs.map fun B => (1 : Matrix (ι × ι) (ι × ι) ℂ) - ((t / (s : ℝ) : ℝ) : ℂ) • B).prod) ^ s).trace := by
  intro X_TR Bs
  set τ := t / (s : ℝ)
  have hτ : 0 ≤ τ := div_nonneg ht (Nat.cast_nonneg s)
  have hns : ((normSqG (pieceVec A X s t) : ℝ) : ℂ) =
      ∑ u : Fin p → HistIdx s, star (pieceVec A X s t u) * pieceVec A X s t u := by
    unfold normSqG; rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun u _ => by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
  rw [hns]
  have hterm : ∀ u : Fin p → HistIdx s,
      star (pieceVec A X s t u) * pieceVec A X s t u =
      ((X_TR ⊗ₖ X) * (pieceProp A s t u ⊗ₖ pieceProp A s t u)).trace := fun u => by
    rw [star_pieceVec, pieceVec, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  simp_rw [hterm]
  rw [← Matrix.trace_sum, ← Finset.mul_sum]
  congr 2
  have hkron_prop : ∀ u : Fin p → HistIdx s,
      pieceProp A s t u ⊗ₖ pieceProp A s t u =
      finProd (fun ℓ : Fin s =>
        hermExp (kronSum_isHermitian A.hH A.hH) τ *
          finProd (fun r : Fin p => tipAOp A τ r (u r ℓ) ⊗ₖ tipAOp A τ r (u r ℓ))) := fun u => by
    unfold pieceProp
    rw [← kron_finProd_aux]
    refine finProd_congr fun ℓ => ?_
    rw [Matrix.mul_kronecker_mul, ← hermExp_kronSum A.hH A.hH τ, ← kron_finProd_aux]
  simp_rw [hkron_prop]
  let e : (Fin p → Fin s → Fin 4) ≃ (Fin s → Fin p → Fin 4) := Equiv.piComm _
  rw [← e.symm.sum_comp]
  have hflip : ∀ v : Fin s → Fin p → Fin 4,
      (finProd fun ℓ : Fin s =>
        hermExp (kronSum_isHermitian A.hH A.hH) τ *
          finProd (fun r : Fin p => tipAOp A τ r (e.symm v r ℓ) ⊗ₖ tipAOp A τ r (e.symm v r ℓ))) =
      finProd fun ℓ : Fin s =>
        hermExp (kronSum_isHermitian A.hH A.hH) τ *
          finProd (fun r : Fin p => tipAOp A τ r (v ℓ r) ⊗ₖ tipAOp A τ r (v ℓ r)) := fun v =>
    finProd_congr fun ℓ => congrArg _ (finProd_congr fun r => by simp [e])
  simp_rw [hflip]
  rw [sum_finProd (F := fun (_ : Fin s) (a : Fin p → Fin 4) =>
    hermExp (kronSum_isHermitian A.hH A.hH) τ *
      finProd (fun r : Fin p => tipAOp A τ r (a r) ⊗ₖ tipAOp A τ r (a r)))]
  have hstep : ∀ ℓ : Fin s,
      (∑ a : Fin p → Fin 4,
        hermExp (kronSum_isHermitian A.hH A.hH) τ *
          finProd (fun r : Fin p => tipAOp A τ r (a r) ⊗ₖ tipAOp A τ r (a r))) =
      hermExp (kronSum_isHermitian A.hH A.hH) τ *
        (Bs.map fun B => (1 : Matrix (ι × ι) (ι × ι) ℂ) - (τ : ℂ) • B).prod := fun _ => by
    rw [← Finset.mul_sum,
      sum_finProd (F := fun (r : Fin p) (α : Fin 4) => tipAOp A τ r α ⊗ₖ tipAOp A τ r α)]
    congr 1
    dsimp only [Bs]
    rw [List.map_map, ← finProd_eq_list_prod_aux]
    refine finProd_congr fun r => sum_tipAOp_kron_tipAOp A hτ r
  rw [finProd_congr hstep, finProd_const]

/-- **Doubled-network limit & norm bound for `pieceVec`**:
    `normSqG (pieceVec A X s t)` converges as `s → ∞` to a limit bounded by
    `exp(t · 3 p τ_tip²) · (partFn A.hH t)²` whenever `opNormBoundGen X 1`. -/
theorem tendsto_normSqG_pieceVec {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (A : TimeRevPiece ι p) (X : Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) :
    let X_TR := A.U * X.map (starRingEnd ℂ) * A.Uᴴ
    Tendsto (fun s : ℕ => normSqG (pieceVec A X s t)) atTop
      (nhds ((((X_TR ⊗ₖ X) * hermExp (doubledHam_isHermitian A) t).trace).re)) := by
  intro X_TR
  let Bs : List (Matrix (ι × ι) (ι × ι) ℂ) :=
    (List.finRange p).map (fun r => ∑ β : Fin 3, A.tip r β ⊗ₖ A.tip r β)
  have hsplit : doubledHam A = kronSum A.H A.H + Bs.sum := by
    unfold doubledHam; dsimp only [Bs]; rw [list_sum_map_finRange]
  have hlimC := tendsto_trotter_list_mul_trace (kronSum_isHermitian A.hH A.hH) Bs
    (doubledHam_isHermitian A) hsplit (X_TR ⊗ₖ X) ht
  have hlimR := Complex.continuous_re.continuousAt.tendsto.comp hlimC
  refine hlimR.congr fun s => ?_
  simp only [Function.comp_def]
  rw [← normSqG_pieceVec_eq_doubled_trotter A X s ht, Complex.ofReal_re]

theorem lim_normSqG_pieceVec_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (A : TimeRevPiece ι p) {X : Matrix ι ι ℂ} (hX : opNormBoundGen X 1)
    {τ_tip : ℝ} (htip : ∀ r β, opNormBoundGen (A.tip r β) τ_tip)
    {t : ℝ} (ht : 0 ≤ t) :
    let X_TR := A.U * X.map (starRingEnd ℂ) * A.Uᴴ
    0 ≤ (((X_TR ⊗ₖ X) * hermExp (doubledHam_isHermitian A) t).trace).re ∧
    (((X_TR ⊗ₖ X) * hermExp (doubledHam_isHermitian A) t).trace).re ≤
      Real.exp (t * (3 * (p : ℝ) * τ_tip ^ 2)) * (partFn A.hH t) ^ 2 := by
  intro X_TR
  have hnn : 0 ≤ (((X_TR ⊗ₖ X) * hermExp (doubledHam_isHermitian A) t).trace).re :=
    ge_of_tendsto (tendsto_normSqG_pieceVec A X ht)
      (Eventually.of_forall fun s => normSqG_nonneg _)
  refine ⟨hnn, ?_⟩
  have hXTR : opNormBoundGen X_TR 1 := opNormBoundGen_timeRev_conj A hX
  have hY : opNormBoundGen (X_TR ⊗ₖ X) 1 := by simpa using opNormBoundGen_kron hXTR hX
  have hE_psd : ∀ v : ι × ι → ℂ, 0 ≤ rayleighG (hermExp (doubledHam_isHermitian A) t) v :=
    hermFunGen_rayleigh_nonneg (doubledHam_isHermitian A) (fun _ => (Real.exp_pos _).le)
  have hE_tn : traceNorm (hermExp (doubledHam_isHermitian A) t) = partFn (doubledHam_isHermitian A) t := by
    rw [traceNorm_psd (hermExp_isHermitian _ _) hE_psd, ← partFn_eq_trace_re]
  calc (((X_TR ⊗ₖ X) * hermExp (doubledHam_isHermitian A) t).trace).re
      ≤ ‖((X_TR ⊗ₖ X) * hermExp (doubledHam_isHermitian A) t).trace‖ :=
        le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
    _ = ‖(hermExp (doubledHam_isHermitian A) t * (X_TR ⊗ₖ X)).trace‖ := by
        rw [Matrix.trace_mul_comm]
    _ ≤ traceNorm (hermExp (doubledHam_isHermitian A) t) * 1 :=
        norm_trace_mul_le_traceNorm_herm (hermExp_isHermitian _ _) hY
    _ = partFn (doubledHam_isHermitian A) t := by rw [mul_one, hE_tn]
    _ ≤ Real.exp (t * (3 * (p : ℝ) * τ_tip ^ 2)) * (partFn A.hH t) ^ 2 :=
        partFn_doubledHam_le A htip ht

/-! ### Full Separated Network Hamiltonian & Exact Trotter Factorization -/

/-- State space of `p` separating wire segments of lengths `m 0, ..., m (p - 1)`. -/
abbrev WireIdx {p : ℕ} (m : Fin p → ℕ) := ∀ r : Fin p, ChainIdx (m r)

/-- Full state space `ι_A × (WireIdx m × ι_B)` of a network separated by `p` wires. -/
abbrev NetIdx (ι_A ι_B : Type*) {p : ℕ} (m : Fin p → ℕ) := ι_A × (WireIdx m × ι_B)

instance instDecidableEqWireIdx {p : ℕ} (m : Fin p → ℕ) : DecidableEq (WireIdx m) :=
  fun f g => Fintype.decidablePiFintype f g

instance instDecidableEqNetIdx {ι_A ι_B : Type*} [DecidableEq ι_A] [DecidableEq ι_B]
    {p : ℕ} (m : Fin p → ℕ) : DecidableEq (NetIdx ι_A ι_B m) :=
  instDecidableEqProd

/-- Left junction bond connecting `A.tip r` to the left tip of cell `0` of separating wire `r`. -/
def leftJuncBond {ι_A ι_B : Type*} [Fintype ι_A] [DecidableEq ι_A] [DecidableEq ι_B]
    {p : ℕ} (A : TimeRevPiece ι_A p) (m : Fin p → ℕ) (hm : ∀ r, 1 ≤ m r) (r : Fin p) :
    Matrix (NetIdx ι_A ι_B m) (NetIdx ι_A ι_B m) ℂ :=
  ∑ β : Fin 3, A.tip r β ⊗ₖ
    (piOpAt (κ := fun j => ChainIdx (m j)) r (cellOpAt (m r) ⟨0, hm r⟩ (leftTipOp β)) ⊗ₖ
      (1 : Matrix ι_B ι_B ℂ))

/-- Right junction bond connecting the right tip of cell `m r - 1` of wire `r` to `B.tip r`. -/
def rightJuncBond {ι_A ι_B : Type*} [DecidableEq ι_A] [Fintype ι_B] [DecidableEq ι_B]
    {p : ℕ} (B : TimeRevPiece ι_B p) (m : Fin p → ℕ) (hm : ∀ r, 1 ≤ m r) (r : Fin p) :
    Matrix (NetIdx ι_A ι_B m) (NetIdx ι_A ι_B m) ℂ :=
  ∑ β : Fin 3, (1 : Matrix ι_A ι_A ℂ) ⊗ₖ
    (piOpAt (κ := fun j => ChainIdx (m j)) r
        (cellOpAt (m r) ⟨m r - 1, by have := hm r; omega⟩ (rightTipOp β)) ⊗ₖ B.tip r β)

/-- Internal wire connector bond `(r, j)` embedded into `NetIdx ι_A ι_B m`. -/
def wireIntBond {ι_A ι_B : Type*} [DecidableEq ι_A] [DecidableEq ι_B]
    {p : ℕ} (m : Fin p → ℕ) (r : Fin p) (j : Fin (m r - 1)) :
    Matrix (NetIdx ι_A ι_B m) (NetIdx ι_A ι_B m) ℂ :=
  (1 : Matrix ι_A ι_A ℂ) ⊗ₖ
    (piOpAt (κ := fun k => ChainIdx (m k)) r
      (chainConnector (m r) ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩) ⊗ₖ
      (1 : Matrix ι_B ι_B ℂ))

/-- Decoupled base Hamiltonian `H_A + ∑_r B_{m_r} + H_B` on `NetIdx ι_A ι_B m`. -/
def sepBaseHam {ι_A ι_B : Type*} [Fintype ι_A] [DecidableEq ι_A] [Fintype ι_B] [DecidableEq ι_B]
    {p : ℕ} (A : TimeRevPiece ι_A p) (m : Fin p → ℕ) (B : TimeRevPiece ι_B p) :
    Matrix (NetIdx ι_A ι_B m) (NetIdx ι_A ι_B m) ℂ :=
  kronSum A.H (kronSum (multiChainHam p m) B.H)

/-- Full separated network Hamiltonian `H(A, m, B) = H_A + ∑_r B_{m_r} + H_B + junctions`. -/
def sepNetworkHam {ι_A ι_B : Type*} [Fintype ι_A] [DecidableEq ι_A] [Fintype ι_B] [DecidableEq ι_B]
    {p : ℕ} (A : TimeRevPiece ι_A p) (m : Fin p → ℕ) (hm : ∀ r, 1 ≤ m r)
    (B : TimeRevPiece ι_B p) :
    Matrix (NetIdx ι_A ι_B m) (NetIdx ι_A ι_B m) ℂ :=
  sepBaseHam A m B +
    (∑ r : Fin p, leftJuncBond (ι_B := ι_B) A m hm r) +
    (∑ r : Fin p, rightJuncBond (ι_A := ι_A) B m hm r)

lemma sepBaseHam_isHermitian {ι_A ι_B : Type*} [Fintype ι_A] [DecidableEq ι_A]
    [Fintype ι_B] [DecidableEq ι_B] {p : ℕ}
    (A : TimeRevPiece ι_A p) (m : Fin p → ℕ) (B : TimeRevPiece ι_B p) :
    (sepBaseHam A m B).IsHermitian :=
  kronSum_isHermitian A.hH (kronSum_isHermitian (multiChainHam_isHermitian p m) B.hH)

lemma leftJuncBond_isHermitian {ι_A ι_B : Type*} [Fintype ι_A] [DecidableEq ι_A] [DecidableEq ι_B]
    {p : ℕ} (A : TimeRevPiece ι_A p) (m : Fin p → ℕ) (hm : ∀ r, 1 ≤ m r) (r : Fin p) :
    (leftJuncBond (ι_B := ι_B) A m hm r).IsHermitian := by
  unfold leftJuncBond
  ext ⟨a, w, b⟩ ⟨a', w', b'⟩
  simp only [conjTranspose_apply, Matrix.sum_apply, star_sum, Matrix.kroneckerMap_apply, star_mul']
  refine Finset.sum_congr rfl fun β _ => ?_
  have h1 := congr_fun (congr_fun (A.htip r β).eq a) a'
  have h2 := congr_fun (congr_fun (piOpAt_isHermitian r
    (cellOpAt_isHermitian (m := m r) (i := ⟨0, hm r⟩) (leftTipOp_isHermitian β))).eq w) w'
  have h3 := congr_fun (congr_fun (Matrix.isHermitian_one (n := ι_B) (α := ℂ)).eq b) b'
  simp only [conjTranspose_apply] at h1 h2 h3
  rw [h1, h2, h3]

lemma rightJuncBond_isHermitian {ι_A ι_B : Type*} [DecidableEq ι_A] [Fintype ι_B] [DecidableEq ι_B]
    {p : ℕ} (B : TimeRevPiece ι_B p) (m : Fin p → ℕ) (hm : ∀ r, 1 ≤ m r) (r : Fin p) :
    (rightJuncBond (ι_A := ι_A) B m hm r).IsHermitian := by
  unfold rightJuncBond
  ext ⟨a, w, b⟩ ⟨a', w', b'⟩
  simp only [conjTranspose_apply, Matrix.sum_apply, star_sum, Matrix.kroneckerMap_apply, star_mul']
  refine Finset.sum_congr rfl fun β _ => ?_
  have h1 := congr_fun (congr_fun (Matrix.isHermitian_one (n := ι_A) (α := ℂ)).eq a) a'
  have h2 := congr_fun (congr_fun (piOpAt_isHermitian r
    (cellOpAt_isHermitian (m := m r) (i := ⟨m r - 1, by have := hm r; omega⟩)
      (rightTipOp_isHermitian β))).eq w) w'
  have h3 := congr_fun (congr_fun (B.htip r β).eq b) b'
  simp only [conjTranspose_apply] at h1 h2 h3
  rw [h1, h2, h3]

lemma sepNetworkHam_isHermitian {ι_A ι_B : Type*} [Fintype ι_A] [DecidableEq ι_A]
    [Fintype ι_B] [DecidableEq ι_B] {p : ℕ}
    (A : TimeRevPiece ι_A p) (m : Fin p → ℕ) (hm : ∀ r, 1 ≤ m r)
    (B : TimeRevPiece ι_B p) :
    (sepNetworkHam A m hm B).IsHermitian := by
  unfold sepNetworkHam
  refine ((sepBaseHam_isHermitian A m B).add ?_).add ?_
  · ext x y; simp only [conjTranspose_apply, Matrix.sum_apply, star_sum]
    refine Finset.sum_congr rfl fun r _ =>
      congr_fun (congr_fun (leftJuncBond_isHermitian (ι_B := ι_B) A m hm r).eq x) y
  · ext x y; simp only [conjTranspose_apply, Matrix.sum_apply, star_sum]
    refine Finset.sum_congr rfl fun r _ =>
      congr_fun (congr_fun (rightJuncBond_isHermitian (ι_A := ι_A) B m hm r).eq x) y

lemma opNormBoundGen_piOpAt {p : ℕ} {κ : Fin p → Type*} [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)]
    (r : Fin p) {A : Matrix (κ r) (κ r) ℂ} {M : ℝ} (hA : opNormBoundGen A M) :
    opNormBoundGen (piOpAt r A) M := by
  refine ⟨hA.1, fun v => ?_⟩
  let e : (∀ j : Fin p, κ j) ≃ κ r × (∀ j : {j : Fin p // j ≠ r}, κ j.1) := Equiv.piSplitAt r κ
  have hslice : ∀ (x : κ r) (rest : ∀ j : {j : Fin p // j ≠ r}, κ j.1),
      (piOpAt r A *ᵥ v) (e.symm (x, rest)) = (A *ᵥ (fun y => v (e.symm (y, rest)))) x := fun x rest => by
    simp only [mulVec, dotProduct, piOpAt, Matrix.of_apply]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single rest]
    · have hall : ∀ j : Fin p, j ≠ r → e.symm (x, rest) j = e.symm (y, rest) j := fun j hj => by
        simp [e, Equiv.piSplitAt_symm_apply, hj]
      rw [ite_eq_left hall]; simp [e]
    · intro rest' _ hne
      have hnot : ¬ ∀ j : Fin p, j ≠ r → e.symm (x, rest) j = e.symm (y, rest') j := by
        intro hall; apply hne; funext ⟨j, hj⟩
        simpa [e, Equiv.piSplitAt_symm_apply, hj] using (hall j hj).symm
      rw [ite_eq_right hnot, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold normSqG
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right, ← e.symm.sum_comp, Fintype.sum_prod_type_right,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun rest _ => ?_
  simp_rw [hslice]
  exact hA.2 (fun y => v (e.symm (y, rest)))

lemma opNormBoundGen_cellOpAt (m : ℕ) (i : Fin m) {A : Matrix CellIdx CellIdx ℂ} {M : ℝ}
    (hA : opNormBoundGen A M) : opNormBoundGen (cellOpAt m i A) M :=
  opNormBoundGen_piOpAt (κ := fun _ : Fin m => CellIdx) i hA

lemma partFn_sepBaseHam {ι_A ι_B : Type*} [Fintype ι_A] [DecidableEq ι_A]
    [Fintype ι_B] [DecidableEq ι_B] {p : ℕ}
    (A : TimeRevPiece ι_A p) (m : Fin p → ℕ) (B : TimeRevPiece ι_B p) (t : ℝ) :
    partFn (sepBaseHam_isHermitian A m B) t =
      partFn A.hH t * ((∏ r : Fin p, openPartFn (m r) t) * partFn B.hH t) := by
  unfold sepBaseHam
  rw [partFn_kronSum A.hH (kronSum_isHermitian (multiChainHam_isHermitian p m) B.hH),
      partFn_kronSum (multiChainHam_isHermitian p m) B.hH]
  congr 2
  unfold multiChainHam
  rw [partFn_piSumDep (fun r => openChainHam_isHermitian (m r)) t]
  simp_rw [← openPartFn_eq_partFn]

lemma partFn_sepNetworkHam_ge {ι_A ι_B : Type*} [Fintype ι_A] [DecidableEq ι_A]
    [Fintype ι_B] [DecidableEq ι_B] {p : ℕ}
    (A : TimeRevPiece ι_A p) (m : Fin p → ℕ) (hm : ∀ r, 1 ≤ m r) (B : TimeRevPiece ι_B p)
    {τ_tip : ℝ} (hA_tip : ∀ r β, opNormBoundGen (A.tip r β) τ_tip)
    (hB_tip : ∀ r β, opNormBoundGen (B.tip r β) τ_tip)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t * (3 * (p : ℝ) * τ_tip)) *
      (partFn A.hH t * ((∏ r : Fin p, openPartFn (m r) t) * partFn B.hH t)) ≤
    partFn (sepNetworkHam_isHermitian A m hm B) t := by
  have hdiff : sepNetworkHam A m hm B - sepBaseHam A m B =
      (∑ r : Fin p, leftJuncBond (ι_B := ι_B) A m hm r) +
      (∑ r : Fin p, rightJuncBond (ι_A := ι_A) B m hm r) := by
    unfold sepNetworkHam; abel
  have hL : opNormBoundGen (∑ r : Fin p, leftJuncBond (ι_B := ι_B) A m hm r)
      (3 / 2 * (p : ℝ) * τ_tip) := by
    have hs := opNormBoundGen_sum Finset.univ
      (fun r : Fin p => leftJuncBond (ι_B := ι_B) A m hm r)
      (fun _ => 3 / 2 * τ_tip) fun r _ => by
        unfold leftJuncBond
        have hin := opNormBoundGen_sum Finset.univ
          (fun β : Fin 3 => A.tip r β ⊗ₖ
            (piOpAt (κ := fun j => ChainIdx (m j)) r (cellOpAt (m r) ⟨0, hm r⟩ (leftTipOp β)) ⊗ₖ
              (1 : Matrix ι_B ι_B ℂ)))
          (fun _ => τ_tip * (1 / 2 * 1)) fun β _ =>
            opNormBoundGen_kron (hA_tip r β)
              (opNormBoundGen_kron
                (opNormBoundGen_piOpAt r (opNormBoundGen_cellOpAt (m r) _ (opNormBoundGen_leftTipOp β)))
                opNormBoundGen_one)
        exact opNormBoundGen_mono hin (by simp; ring_nf; exact le_rfl)
    exact opNormBoundGen_mono hs (by simp; ring_nf; exact le_rfl)
  have hR : opNormBoundGen (∑ r : Fin p, rightJuncBond (ι_A := ι_A) B m hm r)
      (3 / 2 * (p : ℝ) * τ_tip) := by
    have hs := opNormBoundGen_sum Finset.univ
      (fun r : Fin p => rightJuncBond (ι_A := ι_A) B m hm r)
      (fun _ => 3 / 2 * τ_tip) fun r _ => by
        unfold rightJuncBond
        have hin := opNormBoundGen_sum Finset.univ
          (fun β : Fin 3 => (1 : Matrix ι_A ι_A ℂ) ⊗ₖ
            (piOpAt (κ := fun j => ChainIdx (m j)) r
                (cellOpAt (m r) ⟨m r - 1, by have := hm r; omega⟩ (rightTipOp β)) ⊗ₖ B.tip r β))
          (fun _ => 1 * (1 / 2 * τ_tip)) fun β _ =>
            opNormBoundGen_kron opNormBoundGen_one
              (opNormBoundGen_kron
                (opNormBoundGen_piOpAt r (opNormBoundGen_cellOpAt (m r) _ (opNormBoundGen_rightTipOp β)))
                (hB_tip r β))
        exact opNormBoundGen_mono hin (by simp; ring_nf; exact le_rfl)
    exact opNormBoundGen_mono hs (by simp; ring_nf; exact le_rfl)
  have hV : opNormBoundGen (sepNetworkHam A m hm B - sepBaseHam A m B) (3 * (p : ℝ) * τ_tip) := by
    rw [hdiff]
    exact opNormBoundGen_mono (opNormBoundGen_add hL hR) (le_of_eq (by ring))
  have hpert := (partFn_perturbation_bounds (sepNetworkHam_isHermitian A m hm B)
    (sepBaseHam_isHermitian A m B) hV ht).1
  rwa [partFn_sepBaseHam] at hpert

/-! ### Exact Trotter Factorization Across `p` Separating Wires -/

private lemma finProd_piOpAt_eq_piKronDep {p : ℕ} {κ : Fin p → Type*}
    [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)]
    (M : ∀ r : Fin p, Matrix (κ r) (κ r) ℂ) :
    finProd (fun r : Fin p => piOpAt r (M r)) = piKronDep M := by
  simp_rw [piOpAt_eq_piKronDep]
  rw [piKronDep_finProd]
  congr 1; funext r
  have h1 : (fun j : Fin p => if h : r = j then h ▸ M j else (1 : Matrix (κ r) (κ r) ℂ)) =
      (fun j : Fin p => if j = r then M r else 1) := by
    funext j
    by_cases hj : j = r
    · subst hj; simp
    · rw [dite_eq_right (Ne.symm hj), ite_eq_right hj]
  rw [h1]
  -- `finProd (fun j => if j = r then M r else 1) = M r`
  have hsingle : ∀ {n : ℕ} (j0 : Fin n) (x : Matrix (κ r) (κ r) ℂ),
      finProd (fun j : Fin n => if j = j0 then x else 1) = x := by
    intro n j0 x
    induction n with
    | zero => exact Fin.elim0 j0
    | succ n ih =>
      rw [finProd_succ]
      refine Fin.cases ?_ ?_ j0
      · simp only [↓reduceIte]
        have hrest : (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then x else 1) = fun _ => 1 := by
          funext i; simp [Fin.succ_ne_zero]
        rw [hrest, finProd_const, one_pow, mul_one]
      · intro j0'
        rw [ite_eq_right (Fin.succ_ne_zero j0').symm, one_mul]
        have hsub : (fun i : Fin n => if i.succ = j0'.succ then x else 1) =
            (fun i : Fin n => if i = j0' then x else 1) := by funext i; simp [Fin.succ_inj]
        rw [hsub, ih j0']
  exact hsingle r (M r)

private lemma matrix_pow_apply_succ_aux {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (T : Matrix ι ι R) :
    ∀ (k : ℕ) (a b : ι),
      (T ^ (k + 1)) a b =
        ∑ u : Fin k → ι, ∏ i : Fin (k + 1),
          T (if h : i.val = 0 then a else u ⟨i.val - 1, by omega⟩)
            (if h : i.val < k then u ⟨i.val, h⟩ else b)
  | 0, a, b => by
    have : Unique (Fin 0 → ι) := inferInstance
    rw [pow_one, Fintype.sum_unique]; simp
  | k + 1, a, b => by
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [matrix_pow_apply_succ_aux T k]
    let e : (Fin (k + 1) → ι) ≃ ι × (Fin k → ι) :=
      { toFun := fun u => (u 0, fun j => u j.succ)
        invFun := fun p => Fin.cases p.1 p.2
        left_inv := fun u => by funext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨c, v⟩ => by ext <;> simp }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    conv_rhs => rw [Fin.prod_univ_succ]
    refine congrArg (T a c * ·) ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Fin.val_succ, Nat.add_sub_cancel, e, Equiv.coe_fn_symm_mk]
    congr 1
    · refine Fin.cases (by simp) (fun j => by simp) i
    · by_cases hik : i.val < k
      · have hik' : i.val + 1 < k + 1 := by omega
        rw [dite_eq_left hik, dite_eq_left hik']
        have : (⟨i.val + 1, hik'⟩ : Fin (k + 1)) = (⟨i.val, hik⟩ : Fin k).succ := by ext; simp
        rw [this, Fin.cases_succ]
      · have hik' : ¬ (i.val + 1 < k + 1) := by omega
        rw [dite_eq_right hik, dite_eq_right hik']

private lemma transferMatC_pow_apply_eq_sum (s : ℕ) {m : ℕ} (hm : 1 ≤ m) (t : ℝ)
    (u₀ v₀ : HistIdx s) :
    let τ := t / (s : ℝ)
    ((transferMatC s t) ^ m) u₀ v₀ =
      ∑ w : Fin (m - 1) → HistIdx s,
        (finProd fun ℓ : Fin s =>
          chainKron m fun i =>
            cellProp τ *
              leftTipA τ (if h0 : i.val = 0 then u₀ ℓ else w ⟨i.val - 1, by omega⟩ ℓ) *
              rightTipA τ (if hk : i.val < m - 1 then w ⟨i.val, hk⟩ ℓ else v₀ ℓ)).trace := by
  intro τ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [matrix_pow_apply_succ_aux (transferMatC s t) k u₀ v₀]
  simp only [transferMatC, Matrix.of_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← chainKron_trace, ← chainKron_finProd]
  refine congrArg Matrix.trace (finProd_congr fun ℓ =>
    congrArg (chainKron (k + 1)) (funext fun i => ?_))
  have hsub : k.succ - 1 = k := Nat.succ_sub_one k
  by_cases h0 : i.val = 0 <;> by_cases hk : i.val < k
  · have hk' : i.val < k.succ - 1 := by omega
    rw [dite_eq_left h0, dite_eq_left h0, dite_eq_left hk, dite_eq_left hk']
  · have hk' : ¬ (i.val < k.succ - 1) := by omega
    rw [dite_eq_left h0, dite_eq_left h0, dite_eq_right hk, dite_eq_right hk']
  · have hk' : i.val < k.succ - 1 := by omega
    rw [dite_eq_right h0, dite_eq_right h0, dite_eq_left hk, dite_eq_left hk']
  · have hk' : ¬ (i.val < k.succ - 1) := by omega
    rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right hk, dite_eq_right hk']

private lemma wire_open_connectors_chainKron (m : ℕ) (hm : 1 ≤ m) (τ : ℝ)
    (a b : Fin 4) (w : Fin (m - 1) → Fin 4) :
    cellOpAt m ⟨0, hm⟩ (leftTipA τ a) *
      finProd (fun j : Fin (m - 1) =>
        cellOpAt m ⟨j.val, by omega⟩ (rightTipA τ (w j)) *
          cellOpAt m ⟨j.val + 1, by omega⟩ (leftTipA τ (w j))) *
      cellOpAt m ⟨m - 1, by omega⟩ (rightTipA τ b) =
    chainKron m (fun i =>
      leftTipA τ (if h0 : i.val = 0 then a else w ⟨i.val - 1, by omega⟩) *
        rightTipA τ (if hk : i.val < m - 1 then w ⟨i.val, hk⟩ else b)) := by
  simp_rw [cellOpAt_eq_chainKron, chainKron_mul]
  rw [chainKron_finProd, chainKron_mul, chainKron_mul]
  congr 1; funext i
  -- Factor `finProd (fun j => f j * g j)` since `rightTipA` commutes with `leftTipA`
  have hfin_comm : ∀ {n : ℕ} (f g : Fin n → Matrix CellIdx CellIdx ℂ),
      (∀ i j, f i * g j = g j * f i) → finProd (fun i => f i * g i) = finProd f * finProd g := by
    intro n f g hc
    induction n with
    | zero => simp [finProd_zero]
    | succ n ih =>
      rw [finProd_succ, finProd_succ, finProd_succ,
        ih (fun i => f i.succ) (fun i => g i.succ) (fun i j => hc i.succ j.succ)]
      have hcp : ∀ {k : ℕ} (x : Matrix CellIdx CellIdx ℂ) (h : Fin k → Matrix CellIdx CellIdx ℂ),
          (∀ i, h i * x = x * h i) → finProd h * x = x * finProd h := by
        intro k x h hh
        induction k with
        | zero => simp [finProd_zero]
        | succ k ihk =>
          rw [finProd_succ, mul_assoc, ihk (fun i => h i.succ) (fun i => hh i.succ),
            ← mul_assoc, hh 0, mul_assoc]
      have hg0 := hcp (g 0) (fun i => f i.succ) (fun i => hc i.succ 0)
      calc f 0 * g 0 * (finProd (fun i : Fin n => f i.succ) * finProd (fun i : Fin n => g i.succ))
          = f 0 * (g 0 * finProd (fun i : Fin n => f i.succ)) *
              finProd (fun i : Fin n => g i.succ) := by simp [mul_assoc]
        _ = f 0 * (finProd (fun i : Fin n => f i.succ) * g 0) *
              finProd (fun i : Fin n => g i.succ) := by rw [← hg0]
        _ = f 0 * finProd (fun i : Fin n => f i.succ) *
              (g 0 * finProd (fun i : Fin n => g i.succ)) := by simp [mul_assoc]
  have hsingle : ∀ {n : ℕ} (j0 : Fin n) (x : Matrix CellIdx CellIdx ℂ),
      finProd (fun j : Fin n => if j = j0 then x else 1) = x := by
    intro n j0 x
    induction n with
    | zero => exact Fin.elim0 j0
    | succ n ih =>
      rw [finProd_succ]
      refine Fin.cases ?_ ?_ j0
      · simp only [↓reduceIte]
        have hrest : (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then x else 1) = fun _ => 1 := by
          funext i; simp [Fin.succ_ne_zero]
        rw [hrest, finProd_const, one_pow, mul_one]
      · intro j0'
        rw [ite_eq_right (Fin.succ_ne_zero j0').symm, one_mul]
        have hsub : (fun i : Fin n => if i.succ = j0'.succ then x else 1) =
            (fun i : Fin n => if i = j0' then x else 1) := by funext i; simp [Fin.succ_inj]
        rw [hsub, ih j0']
  rw [hfin_comm _ _ fun j1 j2 => by simp only [Function.update_apply]; split_ifs <;> simp [rightTipA_comm_leftTipA]]
  have hR : finProd (fun j : Fin (m - 1) =>
      Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ))
        ⟨j.val, by omega⟩ (rightTipA τ (w j)) i) =
      rightTipA τ (if hk : i.val < m - 1 then w ⟨i.val, hk⟩ else 0) := by
    by_cases hi : i.val < m - 1
    · let j0 : Fin (m - 1) := ⟨i.val, hi⟩
      have heq : (fun j : Fin (m - 1) =>
          Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ))
            ⟨j.val, by omega⟩ (rightTipA τ (w j)) i) =
          (fun j : Fin (m - 1) => if j = j0 then rightTipA τ (w j0) else 1) := by
        funext j
        by_cases hj : j = j0
        · subst hj; simp [j0]
        · have hne : i ≠ ⟨j.val, by omega⟩ := fun h => hj (Fin.ext (by simp [j0, h]))
          simp [hj, Function.update, hne]
      rw [heq, hsingle, dite_eq_left hi]
    · have h1 : (fun j : Fin (m - 1) =>
          Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ))
            ⟨j.val, by omega⟩ (rightTipA τ (w j)) i) = fun _ => 1 := by
        funext j
        have hne : i ≠ ⟨j.val, by omega⟩ := fun h =>
          hi (by have := congrArg Fin.val h; exact lt_of_eq_of_lt this j.isLt)
        simp [Function.update, hne]
      rw [h1, finProd_const, one_pow, dite_eq_right hi]; rfl
  have hL : finProd (fun j : Fin (m - 1) =>
      Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ))
        ⟨j.val + 1, by omega⟩ (leftTipA τ (w j)) i) =
      leftTipA τ (if h0 : i.val = 0 then 0 else w ⟨i.val - 1, by omega⟩) := by
    by_cases hi0 : i.val = 0
    · have h1 : (fun j : Fin (m - 1) =>
          Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ))
            ⟨j.val + 1, by omega⟩ (leftTipA τ (w j)) i) = fun _ => 1 := by
        funext j
        have hne : i ≠ ⟨j.val + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        simp [Function.update, hne]
      rw [h1, finProd_const, one_pow, dite_eq_left hi0]; rfl
    · let j0 : Fin (m - 1) := ⟨i.val - 1, by omega⟩
      have heq : (fun j : Fin (m - 1) =>
          Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ))
            ⟨j.val + 1, by omega⟩ (leftTipA τ (w j)) i) =
          (fun j : Fin (m - 1) => if j = j0 then leftTipA τ (w j0) else 1) := by
        funext j
        by_cases hj : j = j0
        · subst hj
          have hEq : i = ⟨j0.val + 1, by omega⟩ := Fin.ext (by simp [j0]; omega)
          rw [ite_eq_left rfl, hEq, Function.update_self]
        · have hne : i ≠ ⟨j.val + 1, by omega⟩ := fun h => hj (Fin.ext (by
            have := congrArg Fin.val h; simp [j0] at this ⊢; omega))
          simp [hj, Function.update, hne]
      rw [heq, hsingle, dite_eq_right hi0]
  have hL0 : leftTipA τ 0 = 1 := rfl
  have hR0 : rightTipA τ 0 = 1 := rfl
  rw [hR, hL, rightTipA_comm_leftTipA]
  by_cases h0 : i.val = 0 <;> by_cases hk : i.val < m - 1
  · have hEq0 : i = ⟨0, hm⟩ := Fin.ext h0
    have hneEnd : i ≠ ⟨m - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
    have hupd0 : Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ)) ⟨0, hm⟩
        (leftTipA τ a) i = leftTipA τ a := by
      rw [Function.update_apply, ite_eq_left hEq0]
    rw [dite_eq_left h0, dite_eq_left h0, dite_eq_left hk, dite_eq_left hk,
      Function.update_of_ne hneEnd, hupd0]
    simp only [hL0, Matrix.one_mul, Matrix.mul_one]
  · have hEq0 : i = ⟨0, hm⟩ := Fin.ext h0
    have hEqEnd : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
    have hupd0 : Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ)) ⟨0, hm⟩
        (leftTipA τ a) i = leftTipA τ a := by
      rw [Function.update_apply, ite_eq_left hEq0]
    have hupdE : Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ)) ⟨m - 1, by omega⟩
        (rightTipA τ b) i = rightTipA τ b := by
      rw [Function.update_apply, ite_eq_left hEqEnd]
    rw [dite_eq_left h0, dite_eq_left h0, dite_eq_right hk, dite_eq_right hk, hupd0, hupdE]
    simp only [hL0, hR0, Matrix.mul_one]
  · have hne0 : i ≠ ⟨0, hm⟩ := fun h => h0 (congrArg Fin.val h)
    have hneEnd : i ≠ ⟨m - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
    rw [Function.update_of_ne hne0, Function.update_of_ne hneEnd, dite_eq_right h0, dite_eq_right h0,
      dite_eq_left hk, dite_eq_left hk]
    simp only [Matrix.one_mul, Matrix.mul_one]
  · have hne0 : i ≠ ⟨0, hm⟩ := fun h => h0 (congrArg Fin.val h)
    have hEqEnd : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
    have hupdE : Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ)) ⟨m - 1, by omega⟩
        (rightTipA τ b) i = rightTipA τ b := by
      rw [Function.update_apply, ite_eq_left hEqEnd]
    rw [Function.update_of_ne hne0, dite_eq_right h0, dite_eq_right h0,
      dite_eq_right hk, dite_eq_right hk, hupdE]
    simp only [hR0, Matrix.one_mul, Matrix.mul_one]

/-- The list of all connector bonds (left junctions, internal wire bonds, right junctions)
    for the Trotter splitting of `sepNetworkHam A m hm B`. -/
def sepNetworkBondList {ι_A ι_B : Type*} [Fintype ι_A] [DecidableEq ι_A]
    [Fintype ι_B] [DecidableEq ι_B] {p : ℕ}
    (A : TimeRevPiece ι_A p) (m : Fin p → ℕ) (hm : ∀ r, 1 ≤ m r)
    (B : TimeRevPiece ι_B p) : List (Matrix (NetIdx ι_A ι_B m) (NetIdx ι_A ι_B m) ℂ) :=
  (List.finRange p).map (leftJuncBond (ι_B := ι_B) A m hm) ++
  (List.finRange p).flatMap (fun r => (List.finRange (m r - 1)).map (wireIntBond (ι_A := ι_A) (ι_B := ι_B) m r)) ++
  (List.finRange p).map (rightJuncBond (ι_A := ι_A) B m hm)

/-- Decoupled cell-only Hamiltonian `H_A + ∑_r cellSumHam(m_r) + H_B` for Trotter splitting. -/
def sepCellHam {ι_A ι_B : Type*} [Fintype ι_A] [DecidableEq ι_A] [Fintype ι_B] [DecidableEq ι_B]
    {p : ℕ} (A : TimeRevPiece ι_A p) (m : Fin p → ℕ) (B : TimeRevPiece ι_B p) :
    Matrix (NetIdx ι_A ι_B m) (NetIdx ι_A ι_B m) ℂ :=
  kronSum A.H (kronSum (piSumDep (fun r => cellSumHam (m r))) B.H)

lemma sepCellHam_isHermitian {ι_A ι_B : Type*} [Fintype ι_A] [DecidableEq ι_A]
    [Fintype ι_B] [DecidableEq ι_B] {p : ℕ}
    (A : TimeRevPiece ι_A p) (m : Fin p → ℕ) (B : TimeRevPiece ι_B p) :
    (sepCellHam A m B).IsHermitian :=
  kronSum_isHermitian A.hH
    (kronSum_isHermitian (piSumDep_isHermitian fun r => cellSumHam_isHermitian (m r)) B.hH)

lemma sepNetworkHam_eq_cell_add_bonds {ι_A ι_B : Type*} [Fintype ι_A] [DecidableEq ι_A]
    [Fintype ι_B] [DecidableEq ι_B] {p : ℕ}
    (A : TimeRevPiece ι_A p) (m : Fin p → ℕ) (hm : ∀ r, 1 ≤ m r)
    (B : TimeRevPiece ι_B p) :
    sepNetworkHam A m hm B = sepCellHam A m B + (sepNetworkBondList A m hm B).sum := by
  have hflat : ((List.finRange p).flatMap fun r =>
      (List.finRange (m r - 1)).map (wireIntBond (ι_A := ι_A) (ι_B := ι_B) m r)).sum =
      ∑ r : Fin p, ∑ j : Fin (m r - 1), wireIntBond (ι_A := ι_A) (ι_B := ι_B) m r j := by
    rw [list_sum_flatMap_aux, list_sum_map_finRange]
    refine Finset.sum_congr rfl fun r _ => list_sum_map_finRange _
  have hwire : (1 : Matrix ι_A ι_A ℂ) ⊗ₖ
      ((multiChainHam p m - piSumDep (fun r => cellSumHam (m r))) ⊗ₖ (1 : Matrix ι_B ι_B ℂ)) =
      ∑ r : Fin p, ∑ j : Fin (m r - 1), wireIntBond (ι_A := ι_A) (ι_B := ι_B) m r j := by
    have hdiff : multiChainHam p m - piSumDep (fun r => cellSumHam (m r)) =
        ∑ r : Fin p, ∑ j : Fin (m r - 1),
          piOpAt (κ := fun k => ChainIdx (m k)) r
            (chainConnector (m r) ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩) := by
      unfold multiChainHam piSumDep
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      ext u v
      simp only [Matrix.sub_apply, Matrix.sum_apply, piOpAt, Matrix.of_apply]
      by_cases hall : ∀ k : Fin p, k ≠ r → u k = v k
      · rw [ite_eq_left hall, ite_eq_left hall]
        simp only [openChainHam, cellSumHam, Matrix.add_apply, Matrix.sum_apply,
          add_sub_cancel_left]
        refine Finset.sum_congr rfl fun j _ => (ite_eq_left hall).symm
      · rw [ite_eq_right hall, ite_eq_right hall, sub_self]
        symm; exact Finset.sum_eq_zero fun j _ => ite_eq_right hall
    rw [hdiff]
    ext ⟨a, w, b⟩ ⟨a', w', b'⟩
    simp only [wireIntBond, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  have hbase : sepBaseHam A m B = sepCellHam A m B +
      ∑ r : Fin p, ∑ j : Fin (m r - 1), wireIntBond (ι_A := ι_A) (ι_B := ι_B) m r j := by
    rw [← hwire]
    unfold sepBaseHam sepCellHam kronSum
    ext ⟨a, w, b⟩ ⟨a', w', b'⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply]
    ring
  unfold sepNetworkHam sepNetworkBondList
  simp only [List.sum_append, list_sum_map_finRange, hflat, hbase]
  abel

private lemma piOpAt_one {p : ℕ} {κ : Fin p → Type*} [∀ r, DecidableEq (κ r)] (r : Fin p) :
    piOpAt (κ := κ) r (1 : Matrix (κ r) (κ r) ℂ) = 1 := by
  ext u v
  simp only [piOpAt, Matrix.of_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv; simp
  · rw [ite_eq_right huv]
    by_cases hall : ∀ j : Fin p, j ≠ r → u j = v j
    · rw [ite_eq_left hall]
      have hne : u r ≠ v r := fun h => huv (funext fun j => if hj : j = r then hj ▸ h else hall j hj)
      rw [ite_eq_right hne]
    · rw [ite_eq_right hall]

private lemma list_prod_flatMap_aux {α M : Type*} [Monoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).prod = (l.map (fun x => (f x).prod)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]

private lemma trace_kronecker_aux {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α α ℂ) (N : Matrix β β ℂ) :
    (M ⊗ₖ N).trace = M.trace * N.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]

private lemma sepNetwork_step_expand {ι_A ι_B : Type*} [Fintype ι_A] [DecidableEq ι_A]
    [Fintype ι_B] [DecidableEq ι_B] {p : ℕ}
    (A : TimeRevPiece ι_A p) (m : Fin p → ℕ) (hm : ∀ r, 1 ≤ m r)
    (B : TimeRevPiece ι_B p) {τ : ℝ} (hτ : 0 ≤ τ) :
    hermExp (sepCellHam_isHermitian A m B) τ *
      ((sepNetworkBondList A m hm B).map fun C =>
        (1 : Matrix (NetIdx ι_A ι_B m) (NetIdx ι_A ι_B m) ℂ) - (τ : ℂ) • C).prod =
    ∑ cfg : (Fin p → Fin 4) × (Fin p → Fin 4) × (∀ r : Fin p, Fin (m r - 1) → Fin 4),
      (hermExp A.hH τ * finProd (fun r : Fin p => tipAOp A τ r (cfg.1 r))) ⊗ₖ
        (piKronDep (κ := fun r => ChainIdx (m r)) (fun r =>
          chainKron (m r) (fun i =>
            cellProp τ *
              leftTipA τ (if h0 : i.val = 0 then cfg.1 r else cfg.2.2 r ⟨i.val - 1, by omega⟩) *
              rightTipA τ (if hk : i.val < m r - 1 then cfg.2.2 r ⟨i.val, hk⟩ else cfg.2.1 r))) ⊗ₖ
          (hermExp B.hH τ * finProd (fun r : Fin p => tipAOp B τ r (cfg.2.1 r)))) := by
  -- Express `hermExp (sepCellHam_isHermitian A m B) τ` as a triple Kronecker product
  have hE0 : hermExp (sepCellHam_isHermitian A m B) τ =
      hermExp A.hH τ ⊗ₖ
        (piKronDep (κ := fun r => ChainIdx (m r)) (fun r => chainKron (m r) (fun _ => cellProp τ)) ⊗ₖ
          hermExp B.hH τ) := by
    unfold sepCellHam
    rw [hermExp_kronSum A.hH
          (kronSum_isHermitian (piSumDep_isHermitian fun r => cellSumHam_isHermitian (m r)) B.hH),
        hermExp_kronSum (piSumDep_isHermitian fun r => cellSumHam_isHermitian (m r)) B.hH,
        hermExp_piSumDep (fun r => cellSumHam_isHermitian (m r))]
    refine congrArg (fun M => _ ⊗ₖ (M ⊗ₖ _)) (congrArg piKronDep (funext fun r => ?_))
    exact hermExp_piSumDep (κ := fun _ : Fin (m r) => CellIdx) (fun _ => cellHam_isHermitian) τ
  -- Expand each of the three bond products in `Pstep`
  have hL_one : ∀ r : Fin p,
      (1 : Matrix (NetIdx ι_A ι_B m) (NetIdx ι_A ι_B m) ℂ) -
        (τ : ℂ) • leftJuncBond (ι_B := ι_B) A m hm r =
      ∑ α : Fin 4, tipAOp A τ r α ⊗ₖ
        (piOpAt (κ := fun k => ChainIdx (m k)) r (cellOpAt (m r) ⟨0, hm r⟩ (leftTipA τ α)) ⊗ₖ
          (1 : Matrix ι_B ι_B ℂ)) := by
    intro r
    have hsq := sqrt_I_mul_self hτ
    have hsmul_cell : ∀ (c : ℂ) (M : Matrix CellIdx CellIdx ℂ),
        cellOpAt (m r) ⟨0, hm r⟩ (c • M) = c • cellOpAt (m r) ⟨0, hm r⟩ M := fun c M => by
      ext u v; simp only [cellOpAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
    have hsmul_pi : ∀ (c : ℂ) (M : Matrix (ChainIdx (m r)) (ChainIdx (m r)) ℂ),
        piOpAt (κ := fun k => ChainIdx (m k)) r (c • M) =
          c • piOpAt (κ := fun k => ChainIdx (m k)) r M := fun c M => by
      ext u v; simp only [piOpAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
    unfold leftJuncBond
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, tipAOp, leftTipA, cellOpAt_one, piOpAt_one,
      Matrix.one_kronecker_one, hsmul_cell, hsmul_pi, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, hsq]
    ext ⟨a, w, b⟩ ⟨a', w', b'⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hR_one : ∀ r : Fin p,
      (1 : Matrix (NetIdx ι_A ι_B m) (NetIdx ι_A ι_B m) ℂ) -
        (τ : ℂ) • rightJuncBond (ι_A := ι_A) B m hm r =
      ∑ α : Fin 4, (1 : Matrix ι_A ι_A ℂ) ⊗ₖ
        (piOpAt (κ := fun k => ChainIdx (m k)) r
            (cellOpAt (m r) ⟨m r - 1, by have := hm r; omega⟩ (rightTipA τ α)) ⊗ₖ
          tipAOp B τ r α) := by
    intro r
    have hsq := sqrt_I_mul_self hτ
    have hsmul_cell : ∀ (c : ℂ) (M : Matrix CellIdx CellIdx ℂ),
        cellOpAt (m r) ⟨m r - 1, by have := hm r; omega⟩ (c • M) =
          c • cellOpAt (m r) ⟨m r - 1, by have := hm r; omega⟩ M := fun c M => by
      ext u v; simp only [cellOpAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
    have hsmul_pi : ∀ (c : ℂ) (M : Matrix (ChainIdx (m r)) (ChainIdx (m r)) ℂ),
        piOpAt (κ := fun k => ChainIdx (m k)) r (c • M) =
          c • piOpAt (κ := fun k => ChainIdx (m k)) r M := fun c M => by
      ext u v; simp only [piOpAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
    unfold rightJuncBond
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, tipAOp, rightTipA, cellOpAt_one, piOpAt_one,
      Matrix.one_kronecker_one, hsmul_cell, hsmul_pi, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, hsq]
    ext ⟨a, w, b⟩ ⟨a', w', b'⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hW_one : ∀ (r : Fin p) (j : Fin (m r - 1)),
      (1 : Matrix (NetIdx ι_A ι_B m) (NetIdx ι_A ι_B m) ℂ) -
        (τ : ℂ) • wireIntBond (ι_A := ι_A) (ι_B := ι_B) m r j =
      (1 : Matrix ι_A ι_A ℂ) ⊗ₖ
        (piOpAt (κ := fun k => ChainIdx (m k)) r
          (∑ α : Fin 4, cellOpAt (m r) ⟨j.val, by omega⟩ (rightTipA τ α) *
            cellOpAt (m r) ⟨j.val + 1, by omega⟩ (leftTipA τ α)) ⊗ₖ
          (1 : Matrix ι_B ι_B ℂ)) := by
    intro r j
    rw [sum_connector_tipA (m r) _ _ hτ]
    ext ⟨a, w, b⟩ ⟨a', w', b'⟩
    simp only [wireIntBond, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, piOpAt, Matrix.of_apply, smul_eq_mul]
    by_cases ha : a = a' <;> by_cases hb : b = b' <;>
      by_cases hall : ∀ k : Fin p, k ≠ r → w k = w' k
    · subst ha; subst hb
      simp only [↓reduceIte, mul_one, one_mul]
      rw [ite_eq_left hall, ite_eq_left hall]
      by_cases hw : w = w'
      · subst hw; simp
      · have hwr : w r ≠ w' r := fun h => hw (funext fun k => if hk : k = r then hk ▸ h else hall k hk)
        simp [hw, hwr]
    · subst ha; subst hb
      have hne : w ≠ w' := fun h => hall fun k _ => congr_fun h k
      simp [hne, hall]
    · simp [hb]
    · simp [hb]
    · simp [ha]
    · simp [ha]
    · simp [ha]
    · simp [ha]
  -- Combine all factors into a single sum over `StepCfg`
  have hPL : (((List.finRange p).map (leftJuncBond (ι_B := ι_B) A m hm)).map
      fun C => (1 : Matrix (NetIdx ι_A ι_B m) _ ℂ) - (τ : ℂ) • C).prod =
      ∑ a : Fin p → Fin 4,
        finProd (fun r : Fin p => tipAOp A τ r (a r)) ⊗ₖ
          (piKronDep (κ := fun r => ChainIdx (m r))
              (fun r => cellOpAt (m r) ⟨0, hm r⟩ (leftTipA τ (a r))) ⊗ₖ
            (1 : Matrix ι_B ι_B ℂ)) := by
    rw [List.map_map, ← finProd_eq_list_prod_aux]
    simp_rw [Function.comp_def, hL_one, ← sum_finProd]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [kron_finProd_aux, kron_finProd_aux, finProd_const, one_pow, finProd_piOpAt_eq_piKronDep]
  have hPR : (((List.finRange p).map (rightJuncBond (ι_A := ι_A) B m hm)).map
      fun C => (1 : Matrix (NetIdx ι_A ι_B m) _ ℂ) - (τ : ℂ) • C).prod =
      ∑ b : Fin p → Fin 4,
        (1 : Matrix ι_A ι_A ℂ) ⊗ₖ
          (piKronDep (κ := fun r => ChainIdx (m r))
              (fun r => cellOpAt (m r) ⟨m r - 1, by have := hm r; omega⟩ (rightTipA τ (b r))) ⊗ₖ
            finProd (fun r : Fin p => tipAOp B τ r (b r))) := by
    rw [List.map_map, ← finProd_eq_list_prod_aux]
    simp_rw [Function.comp_def, hR_one, ← sum_finProd]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [kron_finProd_aux, kron_finProd_aux, finProd_const, one_pow, finProd_piOpAt_eq_piKronDep]
  have hPW : ((((List.finRange p).flatMap fun r =>
      (List.finRange (m r - 1)).map (wireIntBond (ι_A := ι_A) (ι_B := ι_B) m r)).map
      fun C => (1 : Matrix (NetIdx ι_A ι_B m) _ ℂ) - (τ : ℂ) • C).prod) =
      ∑ w : ∀ r : Fin p, Fin (m r - 1) → Fin 4,
        (1 : Matrix ι_A ι_A ℂ) ⊗ₖ
          (piKronDep (κ := fun r => ChainIdx (m r)) (fun r =>
            finProd fun j : Fin (m r - 1) =>
              cellOpAt (m r) ⟨j.val, by omega⟩ (rightTipA τ (w r j)) *
                cellOpAt (m r) ⟨j.val + 1, by omega⟩ (leftTipA τ (w r j))) ⊗ₖ
            (1 : Matrix ι_B ι_B ℂ)) := by
    rw [List.map_flatMap, list_prod_flatMap_aux, ← finProd_eq_list_prod_aux]
    have hper_r : ∀ r : Fin p,
        (((List.finRange (m r - 1)).map (wireIntBond (ι_A := ι_A) (ι_B := ι_B) m r)).map
          fun C => (1 : Matrix (NetIdx ι_A ι_B m) _ ℂ) - (τ : ℂ) • C).prod =
        (1 : Matrix ι_A ι_A ℂ) ⊗ₖ
          (piOpAt (κ := fun k => ChainIdx (m k)) r
            (∑ wr : Fin (m r - 1) → Fin 4, finProd fun j : Fin (m r - 1) =>
              cellOpAt (m r) ⟨j.val, by omega⟩ (rightTipA τ (wr j)) *
                cellOpAt (m r) ⟨j.val + 1, by omega⟩ (leftTipA τ (wr j))) ⊗ₖ
            (1 : Matrix ι_B ι_B ℂ)) := fun r => by
      rw [List.map_map, ← finProd_eq_list_prod_aux]
      simp_rw [Function.comp_def, hW_one]
      rw [kron_finProd_aux, kron_finProd_aux, finProd_const, one_pow, finProd_const, one_pow]
      refine congrArg (fun M => _ ⊗ₖ (M ⊗ₖ _)) ?_
      have hpi_finProd : ∀ {n : ℕ} (f : Fin n → Matrix (ChainIdx (m r)) (ChainIdx (m r)) ℂ),
          finProd (fun j => piOpAt (κ := fun k => ChainIdx (m k)) r (f j)) =
            piOpAt (κ := fun k => ChainIdx (m k)) r (finProd f) := by
        intro n f
        induction n with
        | zero =>
          simp only [finProd_zero, piOpAt_one]
        | succ n ih =>
          rw [finProd_succ, finProd_succ, ih (fun j => f j.succ)]
          rw [piOpAt_eq_piKronDep, piOpAt_eq_piKronDep, piOpAt_eq_piKronDep, piKronDep_mul]
          congr 1; funext j; by_cases hj : j = r
          · subst hj; simp
          · simp [hj]
      rw [hpi_finProd, ← sum_finProd]
    simp_rw [hper_r]
    rw [kron_finProd_aux, kron_finProd_aux, finProd_const, one_pow, finProd_const, one_pow,
      finProd_piOpAt_eq_piKronDep]
    ext ⟨a, u, b⟩ ⟨a', u', b'⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, piKronDep, Matrix.of_apply]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    congr 1; congr 1
    have hprod := Fintype.prod_sum (fun (r : Fin p) (wr : Fin (m r - 1) → Fin 4) =>
      (finProd fun j : Fin (m r - 1) =>
        cellOpAt (m r) ⟨j.val, by omega⟩ (rightTipA τ (wr j)) *
          cellOpAt (m r) ⟨j.val + 1, by omega⟩ (leftTipA τ (wr j))) (u r) (u' r))
    simpa only [Matrix.sum_apply] using hprod
  dsimp only [sepNetworkBondList]
  simp only [List.map_append, List.prod_append, hE0, hPL, hPW, hPR]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, piKronDep_mul]
  refine congrArg (fun M => _ ⊗ₖ (M ⊗ₖ _)) (congrArg piKronDep (funext fun r => ?_))
  rw [wire_open_connectors_chainKron (m r) (hm r) τ (a r) (b r) (w r), chainKron_mul]
  exact congrArg (chainKron (m r)) (funext fun i => (Matrix.mul_assoc _ _ _).symm)

/-- **Exact Trotter Factorization Across `p` Separating Wires**:
    At finite Trotter step count `s`, `Tr((X ⊗ 1) · P_full(t/s)^s)` factors identically as
    `∑ u v, pieceVec A X s t u * (∏ r, (T_t^{(s)})^{m_r}_{u_r, v_r}) * pieceVec B 1 s t v`. -/
theorem sepNetwork_trotter_factorization {ι_A ι_B : Type*} [Fintype ι_A] [DecidableEq ι_A]
    [Fintype ι_B] [DecidableEq ι_B] {p : ℕ}
    (A : TimeRevPiece ι_A p) (m : Fin p → ℕ) (hm : ∀ r, 1 ≤ m r)
    (B : TimeRevPiece ι_B p) (X : Matrix ι_A ι_A ℂ) (s : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let τ := t / (s : ℝ)
    let Pstep := hermExp (sepCellHam_isHermitian A m B) τ *
      ((sepNetworkBondList A m hm B).map fun C =>
        (1 : Matrix (NetIdx ι_A ι_B m) (NetIdx ι_A ι_B m) ℂ) - (τ : ℂ) • C).prod
    ((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B) (WireIdx m × ι_B) ℂ)) * Pstep ^ s).trace =
      ∑ u : Fin p → HistIdx s, ∑ v : Fin p → HistIdx s,
        pieceVec A X s t u *
          (∏ r : Fin p, ((transferMatC s t) ^ (m r)) (u r) (v r)) *
          pieceVec B 1 s t v := by
  intro τ Pstep
  have hτ : 0 ≤ τ := div_nonneg ht (Nat.cast_nonneg s)
  let StepCfg := (Fin p → Fin 4) × (Fin p → Fin 4) × (∀ r : Fin p, Fin (m r - 1) → Fin 4)
  let stepTerm : StepCfg → Matrix (NetIdx ι_A ι_B m) (NetIdx ι_A ι_B m) ℂ := fun cfg =>
    (hermExp A.hH τ * finProd (fun r : Fin p => tipAOp A τ r (cfg.1 r))) ⊗ₖ
      (piKronDep (κ := fun r => ChainIdx (m r)) (fun r =>
        chainKron (m r) (fun i =>
          cellProp τ *
            leftTipA τ (if h0 : i.val = 0 then cfg.1 r else cfg.2.2 r ⟨i.val - 1, by omega⟩) *
            rightTipA τ (if hk : i.val < m r - 1 then cfg.2.2 r ⟨i.val, hk⟩ else cfg.2.1 r))) ⊗ₖ
        (hermExp B.hH τ * finProd (fun r : Fin p => tipAOp B τ r (cfg.2.1 r))))
  have hPstep_eq : Pstep = ∑ cfg : StepCfg, stepTerm cfg :=
    sepNetwork_step_expand A m hm B hτ
  rw [hPstep_eq, ← finProd_const, ← sum_finProd, Finset.mul_sum, Matrix.trace_sum]
  -- Reindex `Fin s → StepCfg` as `(Fin p → HistIdx s) × (Fin p → HistIdx s) × (∀ r, Fin (m r - 1) → HistIdx s)`
  let eIdx : (Fin s → StepCfg) ≃
      (Fin p → HistIdx s) × (Fin p → HistIdx s) × (∀ r : Fin p, Fin (m r - 1) → HistIdx s) :=
    { toFun := fun f => (fun r ℓ => (f ℓ).1 r, fun r ℓ => (f ℓ).2.1 r, fun r j ℓ => (f ℓ).2.2 r j)
      invFun := fun ⟨u, v, w⟩ ℓ => (fun r => u r ℓ, fun r => v r ℓ, fun r j => w r j ℓ)
      left_inv := fun f => by funext ℓ; exact Prod.ext rfl (Prod.ext rfl rfl)
      right_inv := fun ⟨u, v, w⟩ => rfl }
  rw [← eIdx.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hterm_w : ∀ w : ∀ r : Fin p, Fin (m r - 1) → HistIdx s,
      ((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B) (WireIdx m × ι_B) ℂ)) *
        finProd (fun ℓ : Fin s => stepTerm (eIdx.symm (u, v, w) ℓ))).trace =
      pieceVec A X s t u *
        (∏ r : Fin p,
          (finProd fun ℓ : Fin s =>
            chainKron (m r) fun i =>
              cellProp τ *
                leftTipA τ (if h0 : i.val = 0 then u r ℓ else w r ⟨i.val - 1, by omega⟩ ℓ) *
                rightTipA τ (if hk : i.val < m r - 1 then w r ⟨i.val, hk⟩ ℓ else v r ℓ)).trace) *
        pieceVec B 1 s t v := fun w => by
    have hprod_split : finProd (fun ℓ : Fin s => stepTerm (eIdx.symm (u, v, w) ℓ)) =
        pieceProp A s t u ⊗ₖ
          (piKronDep (κ := fun r => ChainIdx (m r)) (fun r =>
            finProd fun ℓ : Fin s =>
              chainKron (m r) fun i =>
                cellProp τ *
                  leftTipA τ (if h0 : i.val = 0 then u r ℓ else w r ⟨i.val - 1, by omega⟩ ℓ) *
                  rightTipA τ (if hk : i.val < m r - 1 then w r ⟨i.val, hk⟩ ℓ else v r ℓ)) ⊗ₖ
            pieceProp B s t v) := by
      dsimp only [stepTerm, eIdx, Equiv.coe_fn_symm_mk]
      rw [kron_finProd_aux, kron_finProd_aux, piKronDep_finProd]; rfl
    rw [hprod_split, ← Matrix.one_kronecker_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [trace_kronecker_aux, trace_kronecker_aux, piKronDep_trace, ← mul_assoc]
    rfl
  simp_rw [hterm_w]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  congr 1; congr 1
  simp_rw [transferMatC_pow_apply_eq_sum s (hm _) t]
  exact (Fintype.prod_sum (fun (r : Fin p) (wr : Fin (m r - 1) → HistIdx s) =>
    (finProd fun ℓ : Fin s =>
      chainKron (m r) fun i =>
        cellProp τ *
          leftTipA τ (if h0 : i.val = 0 then u r ℓ else wr ⟨i.val - 1, by omega⟩ ℓ) *
          rightTipA τ (if hk : i.val < m r - 1 then wr ⟨i.val, hk⟩ ℓ else v r ℓ)).trace)).symm

/-- **Algebraic Rank-One Cancellation Bound**:
    If `K = |Q⟩⟨Q| + R` with `normSqG Q = 1` and `opNormBoundGen R ε` (`0 ≤ ε ≤ 1`), then the
    rank-one part cancels identically in `N_X / N_I - N'_X / N'_I`, yielding a bound linear in `ε`. -/
theorem rankOne_ratio_diff_bound {κ : Type*} [Fintype κ]
    (u₁ u₀ v₁ v₂ Q : κ → ℂ) (hQ : normSqG Q = 1)
    {K R : Matrix κ κ ℂ} (hK : K = ketBra Q Q + R)
    {ε : ℝ} (hR : opNormBoundGen R ε) (hε1 : ε ≤ 1)
    (hN₁ : star u₀ ⬝ᵥ (K *ᵥ v₁) ≠ 0) (hN₂ : star u₀ ⬝ᵥ (K *ᵥ v₂) ≠ 0) :
    ‖(star u₁ ⬝ᵥ (K *ᵥ v₁)) / (star u₀ ⬝ᵥ (K *ᵥ v₁)) -
      (star u₁ ⬝ᵥ (K *ᵥ v₂)) / (star u₀ ⬝ᵥ (K *ᵥ v₂))‖ ≤
      6 * ε * (Real.sqrt (normSqG u₁) * Real.sqrt (normSqG u₀) *
        Real.sqrt (normSqG v₁) * Real.sqrt (normSqG v₂)) /
        (‖star u₀ ⬝ᵥ (K *ᵥ v₁)‖ * ‖star u₀ ⬝ᵥ (K *ᵥ v₂)‖) := by
  have hkb_dot : ∀ x y : κ → ℂ, star x ⬝ᵥ (ketBra Q Q *ᵥ y) = (star x ⬝ᵥ Q) * (star Q ⬝ᵥ y) := by
    intro x y
    simp only [ketBra, outer, dotProduct, mulVec, Matrix.of_apply, Pi.star_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hK_dot : ∀ x y : κ → ℂ,
      star x ⬝ᵥ (K *ᵥ y) = (star x ⬝ᵥ Q) * (star Q ⬝ᵥ y) + star x ⬝ᵥ (R *ᵥ y) := fun x y => by
    rw [hK, Matrix.add_mulVec, dotProduct_add, hkb_dot]
  set a₁ := star u₁ ⬝ᵥ Q
  set a₀ := star u₀ ⬝ᵥ Q
  set b₁ := star Q ⬝ᵥ v₁
  set b₂ := star Q ⬝ᵥ v₂
  set r₁₁ := star u₁ ⬝ᵥ (R *ᵥ v₁)
  set r₀₁ := star u₀ ⬝ᵥ (R *ᵥ v₁)
  set r₁₂ := star u₁ ⬝ᵥ (R *ᵥ v₂)
  set r₀₂ := star u₀ ⬝ᵥ (R *ᵥ v₂)
  have hnum_eq :
      (star u₁ ⬝ᵥ (K *ᵥ v₁)) * (star u₀ ⬝ᵥ (K *ᵥ v₂)) -
        (star u₁ ⬝ᵥ (K *ᵥ v₂)) * (star u₀ ⬝ᵥ (K *ᵥ v₁)) =
      a₁ * b₁ * r₀₂ + r₁₁ * a₀ * b₂ + r₁₁ * r₀₂ - a₁ * b₂ * r₀₁ - r₁₂ * a₀ * b₁ - r₁₂ * r₀₁ := by
    rw [hK_dot u₁ v₁, hK_dot u₀ v₂, hK_dot u₁ v₂, hK_dot u₀ v₁]
    ring
  have ha₁ : ‖a₁‖ ≤ Real.sqrt (normSqG u₁) := by
    simpa [hQ] using norm_dotProduct_le u₁ Q
  have ha₀ : ‖a₀‖ ≤ Real.sqrt (normSqG u₀) := by
    simpa [hQ] using norm_dotProduct_le u₀ Q
  have hb₁ : ‖b₁‖ ≤ Real.sqrt (normSqG v₁) := by
    simpa [hQ] using norm_dotProduct_le Q v₁
  have hb₂ : ‖b₂‖ ≤ Real.sqrt (normSqG v₂) := by
    simpa [hQ] using norm_dotProduct_le Q v₂
  have hr₁₁ : ‖r₁₁‖ ≤ ε * Real.sqrt (normSqG u₁) * Real.sqrt (normSqG v₁) :=
    norm_dotProduct_mulVec_le hR u₁ v₁
  have hr₀₁ : ‖r₀₁‖ ≤ ε * Real.sqrt (normSqG u₀) * Real.sqrt (normSqG v₁) :=
    norm_dotProduct_mulVec_le hR u₀ v₁
  have hr₁₂ : ‖r₁₂‖ ≤ ε * Real.sqrt (normSqG u₁) * Real.sqrt (normSqG v₂) :=
    norm_dotProduct_mulVec_le hR u₁ v₂
  have hr₀₂ : ‖r₀₂‖ ≤ ε * Real.sqrt (normSqG u₀) * Real.sqrt (normSqG v₂) :=
    norm_dotProduct_mulVec_le hR u₀ v₂
  set P := Real.sqrt (normSqG u₁) * Real.sqrt (normSqG u₀) *
    Real.sqrt (normSqG v₁) * Real.sqrt (normSqG v₂)
  have hP_nn : 0 ≤ P := by dsimp [P]; positivity
  have hε0 : 0 ≤ ε := hR.1
  have ht1 : ‖a₁ * b₁ * r₀₂‖ ≤ ε * P := by
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul (mul_le_mul ha₁ hb₁ (norm_nonneg _) (Real.sqrt_nonneg _)) hr₀₂
      (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    linarith [show Real.sqrt (normSqG u₁) * Real.sqrt (normSqG v₁) *
      (ε * Real.sqrt (normSqG u₀) * Real.sqrt (normSqG v₂)) = ε * P by dsimp [P]; ring]
  have ht2 : ‖r₁₁ * a₀ * b₂‖ ≤ ε * P := by
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul (mul_le_mul hr₁₁ ha₀ (norm_nonneg _) (by positivity)) hb₂
      (norm_nonneg _) (by positivity)
    linarith [show ε * Real.sqrt (normSqG u₁) * Real.sqrt (normSqG v₁) *
      Real.sqrt (normSqG u₀) * Real.sqrt (normSqG v₂) = ε * P by dsimp [P]; ring]
  have ht3 : ‖r₁₁ * r₀₂‖ ≤ ε * P := by
    rw [norm_mul]
    have h1 := mul_le_mul hr₁₁ hr₀₂ (norm_nonneg _) (by positivity)
    have hsq : ε * ε ≤ ε := by nlinarith
    have h2 : ε * Real.sqrt (normSqG u₁) * Real.sqrt (normSqG v₁) *
        (ε * Real.sqrt (normSqG u₀) * Real.sqrt (normSqG v₂)) = (ε * ε) * P := by dsimp [P]; ring
    rw [h2] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hsq hP_nn)
  have ht4 : ‖a₁ * b₂ * r₀₁‖ ≤ ε * P := by
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul (mul_le_mul ha₁ hb₂ (norm_nonneg _) (Real.sqrt_nonneg _)) hr₀₁
      (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    linarith [show Real.sqrt (normSqG u₁) * Real.sqrt (normSqG v₂) *
      (ε * Real.sqrt (normSqG u₀) * Real.sqrt (normSqG v₁)) = ε * P by dsimp [P]; ring]
  have ht5 : ‖r₁₂ * a₀ * b₁‖ ≤ ε * P := by
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul (mul_le_mul hr₁₂ ha₀ (norm_nonneg _) (by positivity)) hb₁
      (norm_nonneg _) (by positivity)
    linarith [show ε * Real.sqrt (normSqG u₁) * Real.sqrt (normSqG v₂) *
      Real.sqrt (normSqG u₀) * Real.sqrt (normSqG v₁) = ε * P by dsimp [P]; ring]
  have ht6 : ‖r₁₂ * r₀₁‖ ≤ ε * P := by
    rw [norm_mul]
    have h1 := mul_le_mul hr₁₂ hr₀₁ (norm_nonneg _) (by positivity)
    have hsq : ε * ε ≤ ε := by nlinarith
    have h2 : ε * Real.sqrt (normSqG u₁) * Real.sqrt (normSqG v₂) *
        (ε * Real.sqrt (normSqG u₀) * Real.sqrt (normSqG v₁)) = (ε * ε) * P := by dsimp [P]; ring
    rw [h2] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hsq hP_nn)
  have hnum_le : ‖(star u₁ ⬝ᵥ (K *ᵥ v₁)) * (star u₀ ⬝ᵥ (K *ᵥ v₂)) -
      (star u₁ ⬝ᵥ (K *ᵥ v₂)) * (star u₀ ⬝ᵥ (K *ᵥ v₁))‖ ≤ 6 * ε * P := by
    rw [hnum_eq]
    have htri :=
      calc ‖a₁ * b₁ * r₀₂ + r₁₁ * a₀ * b₂ + r₁₁ * r₀₂ - a₁ * b₂ * r₀₁ - r₁₂ * a₀ * b₁ - r₁₂ * r₀₁‖
          ≤ ‖a₁ * b₁ * r₀₂ + r₁₁ * a₀ * b₂ + r₁₁ * r₀₂ - a₁ * b₂ * r₀₁ - r₁₂ * a₀ * b₁‖ +
              ‖r₁₂ * r₀₁‖ := norm_sub_le _ _
        _ ≤ ‖a₁ * b₁ * r₀₂ + r₁₁ * a₀ * b₂ + r₁₁ * r₀₂ - a₁ * b₂ * r₀₁‖ + ‖r₁₂ * a₀ * b₁‖ +
              ‖r₁₂ * r₀₁‖ := by linarith [norm_sub_le (a₁ * b₁ * r₀₂ + r₁₁ * a₀ * b₂ + r₁₁ * r₀₂ - a₁ * b₂ * r₀₁) (r₁₂ * a₀ * b₁)]
        _ ≤ ‖a₁ * b₁ * r₀₂ + r₁₁ * a₀ * b₂ + r₁₁ * r₀₂‖ + ‖a₁ * b₂ * r₀₁‖ + ‖r₁₂ * a₀ * b₁‖ +
              ‖r₁₂ * r₀₁‖ := by linarith [norm_sub_le (a₁ * b₁ * r₀₂ + r₁₁ * a₀ * b₂ + r₁₁ * r₀₂) (a₁ * b₂ * r₀₁)]
        _ ≤ ‖a₁ * b₁ * r₀₂ + r₁₁ * a₀ * b₂‖ + ‖r₁₁ * r₀₂‖ + ‖a₁ * b₂ * r₀₁‖ + ‖r₁₂ * a₀ * b₁‖ +
              ‖r₁₂ * r₀₁‖ := by linarith [norm_add_le (a₁ * b₁ * r₀₂ + r₁₁ * a₀ * b₂) (r₁₁ * r₀₂)]
        _ ≤ ‖a₁ * b₁ * r₀₂‖ + ‖r₁₁ * a₀ * b₂‖ + ‖r₁₁ * r₀₂‖ + ‖a₁ * b₂ * r₀₁‖ + ‖r₁₂ * a₀ * b₁‖ +
              ‖r₁₂ * r₀₁‖ := by linarith [norm_add_le (a₁ * b₁ * r₀₂) (r₁₁ * a₀ * b₂)]
    linarith
  have hdiv : (star u₁ ⬝ᵥ (K *ᵥ v₁)) / (star u₀ ⬝ᵥ (K *ᵥ v₁)) -
      (star u₁ ⬝ᵥ (K *ᵥ v₂)) / (star u₀ ⬝ᵥ (K *ᵥ v₂)) =
      ((star u₁ ⬝ᵥ (K *ᵥ v₁)) * (star u₀ ⬝ᵥ (K *ᵥ v₂)) -
        (star u₁ ⬝ᵥ (K *ᵥ v₂)) * (star u₀ ⬝ᵥ (K *ᵥ v₁))) /
        ((star u₀ ⬝ᵥ (K *ᵥ v₁)) * (star u₀ ⬝ᵥ (K *ᵥ v₂))) := by
    field_simp [hN₁, hN₂]
  rw [hdiv, norm_div, norm_mul]
  exact div_le_div_of_nonneg_right hnum_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Constant in the `t`-exponent of Step 6 (`C_buf_exp h p τ_tip`), depending ONLY on `h`, the
    number of cuts `p`, and the tip operator norm bound `τ_tip` (independent of `A, B, B'`). -/
def C_buf_exp (h : BaseTraceHyp) (p : ℕ) (τ_tip : ℝ) : ℝ :=
  6 * (p : ℝ) * (τ_tip ^ 2 + τ_tip) + 2 * (p : ℝ) * openChainEndConst h + 2

lemma C_buf_exp_pos (h : BaseTraceHyp) (p : ℕ) {τ_tip : ℝ} (hτ : 0 ≤ τ_tip) :
    0 < C_buf_exp h p τ_tip := by
  unfold C_buf_exp
  have hCe := openChainEndConst_pos h
  positivity

/-- **Step 6 (Distant-bond observable comparison at any doubling time `t = doublingTime j`)**:
    For any `A, B, B'` satisfying `TimeRevPiece` with tip norm bound `τ_tip`, separated by `p`
    unchanged wire segments of lengths `m r ≥ m_min` (`m r ≥ 1`), at ANY doubling scale `j` where
    `(∑ r, m r) · (e - e_t) ≤ 1`, every observable `X` on `A` with `opNormBoundGen X 1` satisfies:
    `‖Tr((X ⊗ 1) ρ_H(t)) - Tr((X ⊗ 1) ρ_{H'}(t))‖ ≤ 6 · exp(C_buf_exp(h, p, τ_tip) t - 2 c_rate m_min)`. -/
theorem distant_bond_expectation_diff_at_doubling (h : BaseTraceHyp) {p : ℕ}
    {ι_A ι_B ι_B' : Type*}
    [Fintype ι_A] [DecidableEq ι_A] [Nonempty ι_A]
    [Fintype ι_B] [DecidableEq ι_B] [Nonempty ι_B]
    [Fintype ι_B'] [DecidableEq ι_B'] [Nonempty ι_B']
    (A : TimeRevPiece ι_A p) (B : TimeRevPiece ι_B p) (B' : TimeRevPiece ι_B' p)
    {τ_tip : ℝ} (_hτ_nn : 0 ≤ τ_tip)
    (hA_tip : ∀ r β, opNormBoundGen (A.tip r β) τ_tip)
    (hB_tip : ∀ r β, opNormBoundGen (B.tip r β) τ_tip)
    (hB'_tip : ∀ r β, opNormBoundGen (B'.tip r β) τ_tip)
    {m : Fin p → ℕ} (hm : ∀ r, 1 ≤ m r) {m_min : ℕ} (hm_min : ∀ r, m_min ≤ m r)
    {j : ℕ}
    (hMj : ((∑ r : Fin p, m r : ℕ) : ℝ) * (bulkEnergy h - eOfTime (doublingTime j)) ≤ 1)
    {X : Matrix ι_A ι_A ℂ} (hX : opNormBoundGen X 1) :
    let t := doublingTime j
    let hH := sepNetworkHam_isHermitian A m hm B
    let hH' := sepNetworkHam_isHermitian A m hm B'
    ‖((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B) (WireIdx m × ι_B) ℂ)) * gibbsState hH t).trace -
      ((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B') (WireIdx m × ι_B') ℂ)) * gibbsState hH' t).trace‖ ≤
    6 * Real.exp (C_buf_exp h p τ_tip * t - (2 * c_rate h) * (m_min : ℝ)) := by
  intro t hH hH'
  have ht_pos : 0 < t := doublingTime_pos j
  set M_sep : ℕ := ∑ r : Fin p, m r
  set ε : ℝ := Real.exp (-(2 * c_rate h) * (m_min : ℝ))
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_le1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [c_rate_pos h, (Nat.cast_nonneg m_min : (0 : ℝ) ≤ m_min)])
  have hlam_pos : 0 < transferLambda t := transferLambda_pos ht_pos.le
  -- Define finite-`s` normalized traces `N_X, N_I, N'_X, N'_I`
  let Pstep : ℕ → Matrix (NetIdx ι_A ι_B m) (NetIdx ι_A ι_B m) ℂ := fun s =>
    hermExp (sepCellHam_isHermitian A m B) (t / (s : ℝ)) *
      ((sepNetworkBondList A m hm B).map fun C =>
        (1 : Matrix (NetIdx ι_A ι_B m) _ ℂ) - ((t / (s : ℝ) : ℝ) : ℂ) • C).prod
  let Pstep' : ℕ → Matrix (NetIdx ι_A ι_B' m) (NetIdx ι_A ι_B' m) ℂ := fun s =>
    hermExp (sepCellHam_isHermitian A m B') (t / (s : ℝ)) *
      ((sepNetworkBondList A m hm B').map fun C =>
        (1 : Matrix (NetIdx ι_A ι_B' m) _ ℂ) - ((t / (s : ℝ) : ℝ) : ℂ) • C).prod
  let Z1 := ((partFn hH t : ℝ) : ℂ)
  let Z2 := ((partFn hH' t : ℝ) : ℂ)
  have hZ1_pos : 0 < partFn hH t := partFn_pos hH t
  have hZ2_pos : 0 < partFn hH' t := partFn_pos hH' t
  -- Trotter limits for the four traces
  have hlim_NX : Tendsto (fun s : ℕ =>
      ((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B) _ ℂ)) * (Pstep s) ^ s).trace)
      atTop (nhds (((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B) _ ℂ)) * hermExp hH t).trace)) :=
    tendsto_trotter_list_mul_trace (sepCellHam_isHermitian A m B) (sepNetworkBondList A m hm B)
      hH (sepNetworkHam_eq_cell_add_bonds A m hm B) _ ht_pos.le
  have hlim_NI : Tendsto (fun s : ℕ =>
      (((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B) _ ℂ)) * (Pstep s) ^ s).trace)
      atTop (nhds Z1) := by
    have h1 := tendsto_trotter_list_mul_trace (sepCellHam_isHermitian A m B) (sepNetworkBondList A m hm B)
      hH (sepNetworkHam_eq_cell_add_bonds A m hm B)
      ((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B) _ ℂ)) ht_pos.le
    have htr : (((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B) _ ℂ)) * hermExp hH t).trace = Z1 := by
      rw [Matrix.one_kronecker_one, Matrix.one_mul]
      dsimp only [Z1]; unfold hermExp partFn; rw [hermFunGen_trace, Complex.ofReal_sum]
    rwa [htr] at h1
  have hlim_NX' : Tendsto (fun s : ℕ =>
      ((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B') _ ℂ)) * (Pstep' s) ^ s).trace)
      atTop (nhds (((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B') _ ℂ)) * hermExp hH' t).trace)) :=
    tendsto_trotter_list_mul_trace (sepCellHam_isHermitian A m B') (sepNetworkBondList A m hm B')
      hH' (sepNetworkHam_eq_cell_add_bonds A m hm B') _ ht_pos.le
  have hlim_NI' : Tendsto (fun s : ℕ =>
      (((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B') _ ℂ)) * (Pstep' s) ^ s).trace)
      atTop (nhds Z2) := by
    have h1 := tendsto_trotter_list_mul_trace (sepCellHam_isHermitian A m B') (sepNetworkBondList A m hm B')
      hH' (sepNetworkHam_eq_cell_add_bonds A m hm B')
      ((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B') _ ℂ)) ht_pos.le
    have htr : (((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B') _ ℂ)) * hermExp hH' t).trace = Z2 := by
      rw [Matrix.one_kronecker_one, Matrix.one_mul]
      dsimp only [Z2]; unfold hermExp partFn; rw [hermFunGen_trace, Complex.ofReal_sum]
    rwa [htr] at h1
  -- LHS limit
  have hZ1_ne : Z1 ≠ 0 := Complex.ofReal_ne_zero.mpr hZ1_pos.ne'
  have hZ2_ne : Z2 ≠ 0 := Complex.ofReal_ne_zero.mpr hZ2_pos.ne'
  have hLHS_lim : Tendsto (fun s : ℕ =>
      ‖((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B) _ ℂ)) * (Pstep s) ^ s).trace /
          (((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B) _ ℂ)) * (Pstep s) ^ s).trace -
        ((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B') _ ℂ)) * (Pstep' s) ^ s).trace /
          (((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B') _ ℂ)) * (Pstep' s) ^ s).trace‖)
      atTop
      (nhds ‖((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B) _ ℂ)) * gibbsState hH t).trace -
        ((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B') _ ℂ)) * gibbsState hH' t).trace‖) := by
    have hsub := (hlim_NX.div hlim_NI hZ1_ne).sub (hlim_NX'.div hlim_NI' hZ2_ne)
    have hnorm := continuous_norm.continuousAt.tendsto.comp hsub
    have heq_lim :
        ((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B) _ ℂ)) * hermExp hH t).trace / Z1 -
          ((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B') _ ℂ)) * hermExp hH' t).trace / Z2 =
        ((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B) _ ℂ)) * gibbsState hH t).trace -
          ((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B') _ ℂ)) * gibbsState hH' t).trace := by
      unfold gibbsState
      simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, div_eq_inv_mul, Z1, Z2]
    rwa [heq_lim] at hnorm
  -- RHS limit
  let L_uX := ((((A.U * X.map (starRingEnd ℂ) * A.Uᴴ) ⊗ₖ X) * hermExp (doubledHam_isHermitian A) t).trace).re
  let L_uI := ((((A.U * (1 : Matrix ι_A ι_A ℂ).map (starRingEnd ℂ) * A.Uᴴ) ⊗ₖ (1 : Matrix ι_A ι_A ℂ)) *
    hermExp (doubledHam_isHermitian A) t).trace).re
  let L_vB := ((((B.U * (1 : Matrix ι_B ι_B ℂ).map (starRingEnd ℂ) * B.Uᴴ) ⊗ₖ (1 : Matrix ι_B ι_B ℂ)) *
    hermExp (doubledHam_isHermitian B) t).trace).re
  let L_vB' := ((((B'.U * (1 : Matrix ι_B' ι_B' ℂ).map (starRingEnd ℂ) * B'.Uᴴ) ⊗ₖ (1 : Matrix ι_B' ι_B' ℂ)) *
    hermExp (doubledHam_isHermitian B') t).trace).re
  let rhsSeq : ℕ → ℝ := fun s =>
    6 * ε * (Real.sqrt (normSqG (pieceVec A X s t)) * Real.sqrt (normSqG (pieceVec A 1 s t)) *
        Real.sqrt (normSqG (pieceVec B 1 s t)) * Real.sqrt (normSqG (pieceVec B' 1 s t))) /
      ((‖(((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B) _ ℂ)) * (Pstep s) ^ s).trace‖ /
          (transferNorm s t) ^ M_sep) *
        (‖(((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B') _ ℂ)) * (Pstep' s) ^ s).trace‖ /
          (transferNorm s t) ^ M_sep))
  let rhsLim : ℝ :=
    6 * ε * (Real.sqrt L_uX * Real.sqrt L_uI * Real.sqrt L_vB * Real.sqrt L_vB') /
      ((partFn hH t / (transferLambda t) ^ M_sep) * (partFn hH' t / (transferLambda t) ^ M_sep))
  have hRHS_lim : Tendsto rhsSeq atTop (nhds rhsLim) := by
    have hnum : Tendsto (fun s => 6 * ε * (Real.sqrt (normSqG (pieceVec A X s t)) *
        Real.sqrt (normSqG (pieceVec A 1 s t)) * Real.sqrt (normSqG (pieceVec B 1 s t)) *
        Real.sqrt (normSqG (pieceVec B' 1 s t))))
        atTop (nhds (6 * ε * (Real.sqrt L_uX * Real.sqrt L_uI * Real.sqrt L_vB * Real.sqrt L_vB'))) := by
      refine tendsto_const_nhds.mul ?_
      refine (((Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_normSqG_pieceVec A X ht_pos.le)).mul
        (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_normSqG_pieceVec A 1 ht_pos.le))).mul
        (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_normSqG_pieceVec B 1 ht_pos.le))).mul
        (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_normSqG_pieceVec B' 1 ht_pos.le))
    have hlamM : Tendsto (fun s => (transferNorm s t) ^ M_sep) atTop (nhds ((transferLambda t) ^ M_sep)) :=
      (tendsto_transferNorm ht_pos.le).pow M_sep
    have hlamM_ne : (transferLambda t) ^ M_sep ≠ 0 := (pow_pos hlam_pos M_sep).ne'
    have hd1 : Tendsto (fun s => ‖(((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B) _ ℂ)) *
        (Pstep s) ^ s).trace‖ / (transferNorm s t) ^ M_sep)
        atTop (nhds (partFn hH t / (transferLambda t) ^ M_sep)) := by
      have h1 := (continuous_norm.continuousAt.tendsto.comp hlim_NI).div hlamM hlamM_ne
      have hnormZ : ‖Z1‖ = partFn hH t := by dsimp [Z1]; rw [Complex.norm_real, Real.norm_of_nonneg hZ1_pos.le]
      rwa [hnormZ] at h1
    have hd2 : Tendsto (fun s => ‖(((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B') _ ℂ)) *
        (Pstep' s) ^ s).trace‖ / (transferNorm s t) ^ M_sep)
        atTop (nhds (partFn hH' t / (transferLambda t) ^ M_sep)) := by
      have h1 := (continuous_norm.continuousAt.tendsto.comp hlim_NI').div hlamM hlamM_ne
      have hnormZ : ‖Z2‖ = partFn hH' t := by dsimp [Z2]; rw [Complex.norm_real, Real.norm_of_nonneg hZ2_pos.le]
      rwa [hnormZ] at h1
    have hden_pos : 0 < (partFn hH t / (transferLambda t) ^ M_sep) *
        (partFn hH' t / (transferLambda t) ^ M_sep) :=
      mul_pos (div_pos hZ1_pos (pow_pos hlam_pos M_sep)) (div_pos hZ2_pos (pow_pos hlam_pos M_sep))
    exact hnum.div (hd1.mul hd2) hden_pos.ne'
  -- Finite-`s` inequality via `transferMat_tensor_rankOne_bound` + `rankOne_ratio_diff_bound`
  have hfin_le : ∀ᶠ s : ℕ in atTop,
      ‖((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B) _ ℂ)) * (Pstep s) ^ s).trace /
          (((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B) _ ℂ)) * (Pstep s) ^ s).trace -
        ((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B') _ ℂ)) * (Pstep' s) ^ s).trace /
          (((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B') _ ℂ)) * (Pstep' s) ^ s).trace‖ ≤
      rhsSeq s := by
    have hev_NI : ∀ᶠ s : ℕ in atTop,
        (((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B) _ ℂ)) * (Pstep s) ^ s).trace ≠ 0 :=
      hlim_NI.eventually (isOpen_ne.mem_nhds hZ1_ne)
    have hev_NI' : ∀ᶠ s : ℕ in atTop,
        (((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B') _ ℂ)) * (Pstep' s) ^ s).trace ≠ 0 :=
      hlim_NI'.eventually (isOpen_ne.mem_nhds hZ2_ne)
    filter_upwards [transferMat_tensor_rankOne_bound h j, hev_NI, hev_NI'] with s hten hNI_ne hNI'_ne
    obtain ⟨hμ_pos, q, _, hKQ⟩ := hten
    obtain ⟨hnQ, hR_op⟩ := hKQ p m m_min hm_min
    set lam := transferNorm s t
    set Tbar : Matrix (HistIdx s) (HistIdx s) ℂ := ((lam⁻¹ : ℝ) : ℂ) • transferMatC s t
    set K : Matrix (Fin p → HistIdx s) (Fin p → HistIdx s) ℂ := piKron (fun r => Tbar ^ (m r))
    set Q : (Fin p → HistIdx s) → ℂ := piVec (fun _ => q)
    let u₁ : (Fin p → HistIdx s) → ℂ := fun u => star (pieceVec A X s t u)
    let u₀ : (Fin p → HistIdx s) → ℂ := fun u => star (pieceVec A 1 s t u)
    let v₁ : (Fin p → HistIdx s) → ℂ := pieceVec B 1 s t
    let v₂ : (Fin p → HistIdx s) → ℂ := pieceVec B' 1 s t
    have hlamM_pos : 0 < lam ^ M_sep := pow_pos hμ_pos M_sep
    have hlamM_C_ne : (((lam ^ M_sep : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hlamM_pos.ne'
    have hK_entry : ∀ u v : Fin p → HistIdx s,
        K u v = (((lam ^ M_sep : ℝ) : ℂ))⁻¹ * ∏ r : Fin p, ((transferMatC s t) ^ (m r)) (u r) (v r) := by
      intro u v
      dsimp only [K, piKron, piKronDep, Matrix.of_apply, Tbar]
      have hfac : ∀ r : Fin p, (((lam⁻¹ : ℝ) : ℂ) • transferMatC s t) ^ (m r) =
          (((lam⁻¹ : ℝ) ^ (m r) : ℝ) : ℂ) • (transferMatC s t) ^ (m r) := fun r => by
        rw [smul_pow, Complex.ofReal_pow]
      simp_rw [hfac, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, ← Complex.ofReal_prod,
        Finset.prod_pow_eq_pow_sum, inv_pow, Complex.ofReal_inv]
      rfl
    have hdot_B : ∀ Y : Matrix ι_A ι_A ℂ,
        star (fun u => star (pieceVec A Y s t u)) ⬝ᵥ (K *ᵥ v₁) =
          (((lam ^ M_sep : ℝ) : ℂ))⁻¹ *
            (∑ u : Fin p → HistIdx s, ∑ v : Fin p → HistIdx s,
              pieceVec A Y s t u * (∏ r : Fin p, ((transferMatC s t) ^ (m r)) (u r) (v r)) *
                pieceVec B 1 s t v) := fun Y => by
      simp only [dotProduct, mulVec, Pi.star_apply, star_star, hK_entry, Finset.mul_sum, v₁]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    have hdot_B' : ∀ Y : Matrix ι_A ι_A ℂ,
        star (fun u => star (pieceVec A Y s t u)) ⬝ᵥ (K *ᵥ v₂) =
          (((lam ^ M_sep : ℝ) : ℂ))⁻¹ *
            (∑ u : Fin p → HistIdx s, ∑ v : Fin p → HistIdx s,
              pieceVec A Y s t u * (∏ r : Fin p, ((transferMatC s t) ^ (m r)) (u r) (v r)) *
                pieceVec B' 1 s t v) := fun Y => by
      simp only [dotProduct, mulVec, Pi.star_apply, star_star, hK_entry, Finset.mul_sum, v₂]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    have hNX_eq : star u₁ ⬝ᵥ (K *ᵥ v₁) =
        (((lam ^ M_sep : ℝ) : ℂ))⁻¹ *
          ((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B) _ ℂ)) * (Pstep s) ^ s).trace := by
      dsimp only [u₁]
      rw [hdot_B X, sepNetwork_trotter_factorization A m hm B X s ht_pos.le]
    have hNI_eq : star u₀ ⬝ᵥ (K *ᵥ v₁) =
        (((lam ^ M_sep : ℝ) : ℂ))⁻¹ *
          (((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B) _ ℂ)) * (Pstep s) ^ s).trace := by
      dsimp only [u₀]
      rw [hdot_B 1, sepNetwork_trotter_factorization A m hm B 1 s ht_pos.le]
    have hNX'_eq : star u₁ ⬝ᵥ (K *ᵥ v₂) =
        (((lam ^ M_sep : ℝ) : ℂ))⁻¹ *
          ((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B') _ ℂ)) * (Pstep' s) ^ s).trace := by
      dsimp only [u₁]
      rw [hdot_B' X, sepNetwork_trotter_factorization A m hm B' X s ht_pos.le]
    have hNI'_eq : star u₀ ⬝ᵥ (K *ᵥ v₂) =
        (((lam ^ M_sep : ℝ) : ℂ))⁻¹ *
          (((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B') _ ℂ)) * (Pstep' s) ^ s).trace := by
      dsimp only [u₀]
      rw [hdot_B' 1, sepNetwork_trotter_factorization A m hm B' 1 s ht_pos.le]
    have hrat1 : (star u₁ ⬝ᵥ (K *ᵥ v₁)) / (star u₀ ⬝ᵥ (K *ᵥ v₁)) =
        ((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B) _ ℂ)) * (Pstep s) ^ s).trace /
          (((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B) _ ℂ)) * (Pstep s) ^ s).trace := by
      rw [hNX_eq, hNI_eq, mul_div_mul_left _ _ (inv_ne_zero hlamM_C_ne)]
    have hrat2 : (star u₁ ⬝ᵥ (K *ᵥ v₂)) / (star u₀ ⬝ᵥ (K *ᵥ v₂)) =
        ((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B') _ ℂ)) * (Pstep' s) ^ s).trace /
          (((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B') _ ℂ)) * (Pstep' s) ^ s).trace := by
      rw [hNX'_eq, hNI'_eq, mul_div_mul_left _ _ (inv_ne_zero hlamM_C_ne)]
    have hN1_ne' : star u₀ ⬝ᵥ (K *ᵥ v₁) ≠ 0 := by
      rw [hNI_eq]; exact mul_ne_zero (inv_ne_zero hlamM_C_ne) hNI_ne
    have hN2_ne' : star u₀ ⬝ᵥ (K *ᵥ v₂) ≠ 0 := by
      rw [hNI'_eq]; exact mul_ne_zero (inv_ne_zero hlamM_C_ne) hNI'_ne
    have hcancel := rankOne_ratio_diff_bound u₁ u₀ v₁ v₂ Q hnQ (K := K) (R := K - ketBra Q Q)
      (by abel) hR_op hε_le1 hN1_ne' hN2_ne'
    rw [hrat1, hrat2] at hcancel
    have hns_u1 : normSqG u₁ = normSqG (pieceVec A X s t) := by
      unfold normSqG u₁; simp [RCLike.star_def, Complex.normSq_conj]
    have hns_u0 : normSqG u₀ = normSqG (pieceVec A 1 s t) := by
      unfold normSqG u₀; simp [RCLike.star_def, Complex.normSq_conj]
    have hnorm_d1 : ‖star u₀ ⬝ᵥ (K *ᵥ v₁)‖ =
        ‖(((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B) _ ℂ)) * (Pstep s) ^ s).trace‖ /
          lam ^ M_sep := by
      rw [hNI_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hlamM_pos.le,
        inv_mul_eq_div]
    have hnorm_d2 : ‖star u₀ ⬝ᵥ (K *ᵥ v₂)‖ =
        ‖(((1 : Matrix ι_A ι_A ℂ) ⊗ₖ (1 : Matrix (WireIdx m × ι_B') _ ℂ)) * (Pstep' s) ^ s).trace‖ /
          lam ^ M_sep := by
      rw [hNI'_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hlamM_pos.le,
        inv_mul_eq_div]
    rw [hns_u1, hns_u0, hnorm_d1, hnorm_d2] at hcancel
    exact hcancel
  have hlim_le : ‖((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B) _ ℂ)) * gibbsState hH t).trace -
      ((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B') _ ℂ)) * gibbsState hH' t).trace‖ ≤ rhsLim :=
    le_of_tendsto_of_tendsto hLHS_lim hRHS_lim hfin_le
  -- Now bound `rhsLim` cleanly — `partFn A.hH t`, `partFn B.hH t`, `partFn B'.hH t` cancel identically!
  have hZA_pos : 0 < partFn A.hH t := partFn_pos A.hH t
  have hZB_pos : 0 < partFn B.hH t := partFn_pos B.hH t
  have hZB'_pos : 0 < partFn B'.hH t := partFn_pos B'.hH t
  have hYprod_pos : 0 < ∏ r : Fin p, openPartFn (m r) t :=
    Finset.prod_pos fun r _ => openPartFn_pos (m r) t
  obtain ⟨hLuX_nn, hLuX_ub⟩ := lim_normSqG_pieceVec_le A hX hA_tip ht_pos.le
  obtain ⟨hLuI_nn, hLuI_ub⟩ := lim_normSqG_pieceVec_le A opNormBoundGen_one hA_tip ht_pos.le
  obtain ⟨hLvB_nn, hLvB_ub⟩ := lim_normSqG_pieceVec_le B opNormBoundGen_one hB_tip ht_pos.le
  obtain ⟨hLvB'_nn, hLvB'_ub⟩ := lim_normSqG_pieceVec_le B' opNormBoundGen_one hB'_tip ht_pos.le
  have hsqrt_le : ∀ {a c z : ℝ}, 0 ≤ z → a ≤ Real.exp c * z ^ 2 →
      Real.sqrt a ≤ Real.exp (c / 2) * z := fun {a c z} hz ha => by
    have h1 : Real.exp c * z ^ 2 = (Real.exp (c / 2) * z) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    rw [h1] at ha
    calc Real.sqrt a ≤ Real.sqrt ((Real.exp (c / 2) * z) ^ 2) := Real.sqrt_le_sqrt ha
      _ = Real.exp (c / 2) * z := Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le hz)
  have hsq1 := hsqrt_le hZA_pos.le hLuX_ub
  have hsq2 := hsqrt_le hZA_pos.le hLuI_ub
  have hsq3 := hsqrt_le hZB_pos.le hLvB_ub
  have hsq4 := hsqrt_le hZB'_pos.le hLvB'_ub
  have hnum_ub : Real.sqrt L_uX * Real.sqrt L_uI * Real.sqrt L_vB * Real.sqrt L_vB' ≤
      Real.exp (t * (6 * (p : ℝ) * τ_tip ^ 2)) * (partFn A.hH t ^ 2 * partFn B.hH t * partFn B'.hH t) := by
    have h12 := mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)
    have h123 := mul_le_mul h12 hsq3 (Real.sqrt_nonneg _) (by positivity)
    have h1234 := mul_le_mul h123 hsq4 (Real.sqrt_nonneg _) (by positivity)
    refine le_trans h1234 (le_of_eq ?_)
    have hexp : Real.exp (t * (3 * (p : ℝ) * τ_tip ^ 2) / 2) *
        Real.exp (t * (3 * (p : ℝ) * τ_tip ^ 2) / 2) *
        Real.exp (t * (3 * (p : ℝ) * τ_tip ^ 2) / 2) *
        Real.exp (t * (3 * (p : ℝ) * τ_tip ^ 2) / 2) =
        Real.exp (t * (6 * (p : ℝ) * τ_tip ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (t * (3 * (p : ℝ) * τ_tip ^ 2) / 2) * partFn A.hH t *
          (Real.exp (t * (3 * (p : ℝ) * τ_tip ^ 2) / 2) * partFn A.hH t) *
          (Real.exp (t * (3 * (p : ℝ) * τ_tip ^ 2) / 2) * partFn B.hH t) *
          (Real.exp (t * (3 * (p : ℝ) * τ_tip ^ 2) / 2) * partFn B'.hH t)
        = (Real.exp (t * (3 * (p : ℝ) * τ_tip ^ 2) / 2) *
            Real.exp (t * (3 * (p : ℝ) * τ_tip ^ 2) / 2) *
            Real.exp (t * (3 * (p : ℝ) * τ_tip ^ 2) / 2) *
            Real.exp (t * (3 * (p : ℝ) * τ_tip ^ 2) / 2)) *
            (partFn A.hH t ^ 2 * partFn B.hH t * partFn B'.hH t) := by ring
      _ = Real.exp (t * (6 * (p : ℝ) * τ_tip ^ 2)) *
            (partFn A.hH t ^ 2 * partFn B.hH t * partFn B'.hH t) := by rw [hexp]
  -- Lower bound on `∏ r, openPartFn (m r) t / (transferLambda t) ^ M_sep`
  have hY_ratio_lb : Real.exp (-t * ((p : ℝ) * openChainEndConst h + 1)) * (transferLambda t) ^ M_sep ≤
      ∏ r : Fin p, openPartFn (m r) t := by
    have hper : ∀ r : Fin p,
        Real.exp (-t * ((m r : ℝ) * bulkEnergy h + openChainEndConst h)) ≤ openPartFn (m r) t := fun r => by
      have hEr := (abs_le.mp (abs_openChainGroundEnergy_sub_bulk_le h (hm r))).2
      calc Real.exp (-t * ((m r : ℝ) * bulkEnergy h + openChainEndConst h))
          ≤ Real.exp (-t * openChainGroundEnergy (m r)) := Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ openPartFn (m r) t := by
            rw [openPartFn_eq_partFn, ← hermGroundEnergy_openChainHam]
            exact partFn_ge_exp_neg_ground (openChainHam_isHermitian (m r)) t
    have hprod_lb : ∀ S : Finset (Fin p),
        ∏ r ∈ S, Real.exp (-t * ((m r : ℝ) * bulkEnergy h + openChainEndConst h)) ≤
          ∏ r ∈ S, openPartFn (m r) t := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hper a) ih (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
          (openPartFn_pos _ _).le
    have h1 := hprod_lb Finset.univ
    rw [← Real.exp_sum] at h1
    have hsum_eq : ∑ r : Fin p, -t * ((m r : ℝ) * bulkEnergy h + openChainEndConst h) =
        -t * ((M_sep : ℝ) * bulkEnergy h + (p : ℝ) * openChainEndConst h) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
      simp [M_sep, Nat.cast_sum]
    rw [hsum_eq] at h1
    rw [transferLambda_pow_eq_exp_eOfTime ht_pos M_sep, ← Real.exp_add]
    refine le_trans (Real.exp_le_exp.mpr ?_) h1
    nlinarith [hMj]
  have hden1_lb : Real.exp (-t * (3 * (p : ℝ) * τ_tip + (p : ℝ) * openChainEndConst h + 1)) *
      (partFn A.hH t * partFn B.hH t) ≤ partFn hH t / (transferLambda t) ^ M_sep := by
    have h1 := partFn_sepNetworkHam_ge A m hm B hA_tip hB_tip ht_pos.le
    rw [le_div_iff₀ (pow_pos hlam_pos M_sep)]
    refine le_trans ?_ h1
    have h2 : Real.exp (-t * (3 * (p : ℝ) * τ_tip + (p : ℝ) * openChainEndConst h + 1)) *
        (partFn A.hH t * partFn B.hH t) * (transferLambda t) ^ M_sep =
        Real.exp (-t * (3 * (p : ℝ) * τ_tip)) *
          (partFn A.hH t * (Real.exp (-t * ((p : ℝ) * openChainEndConst h + 1)) *
            (transferLambda t) ^ M_sep * partFn B.hH t)) := by
      have hexp : Real.exp (-t * (3 * (p : ℝ) * τ_tip + (p : ℝ) * openChainEndConst h + 1)) =
          Real.exp (-t * (3 * (p : ℝ) * τ_tip)) * Real.exp (-t * ((p : ℝ) * openChainEndConst h + 1)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hY_ratio_lb hZB_pos.le) hZA_pos.le)
      (Real.exp_pos _).le
  have hden2_lb : Real.exp (-t * (3 * (p : ℝ) * τ_tip + (p : ℝ) * openChainEndConst h + 1)) *
      (partFn A.hH t * partFn B'.hH t) ≤ partFn hH' t / (transferLambda t) ^ M_sep := by
    have h1 := partFn_sepNetworkHam_ge A m hm B' hA_tip hB'_tip ht_pos.le
    rw [le_div_iff₀ (pow_pos hlam_pos M_sep)]
    refine le_trans ?_ h1
    have h2 : Real.exp (-t * (3 * (p : ℝ) * τ_tip + (p : ℝ) * openChainEndConst h + 1)) *
        (partFn A.hH t * partFn B'.hH t) * (transferLambda t) ^ M_sep =
        Real.exp (-t * (3 * (p : ℝ) * τ_tip)) *
          (partFn A.hH t * (Real.exp (-t * ((p : ℝ) * openChainEndConst h + 1)) *
            (transferLambda t) ^ M_sep * partFn B'.hH t)) := by
      have hexp : Real.exp (-t * (3 * (p : ℝ) * τ_tip + (p : ℝ) * openChainEndConst h + 1)) =
          Real.exp (-t * (3 * (p : ℝ) * τ_tip)) * Real.exp (-t * ((p : ℝ) * openChainEndConst h + 1)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hY_ratio_lb hZB'_pos.le) hZA_pos.le)
      (Real.exp_pos _).le
  have hden_lb : Real.exp (-t * (6 * (p : ℝ) * τ_tip + 2 * (p : ℝ) * openChainEndConst h + 2)) *
      (partFn A.hH t ^ 2 * partFn B.hH t * partFn B'.hH t) ≤
      (partFn hH t / (transferLambda t) ^ M_sep) * (partFn hH' t / (transferLambda t) ^ M_sep) := by
    have hmul := mul_le_mul hden1_lb hden2_lb (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) hmul
    have hexp : Real.exp (-t * (3 * (p : ℝ) * τ_tip + (p : ℝ) * openChainEndConst h + 1)) *
        Real.exp (-t * (3 * (p : ℝ) * τ_tip + (p : ℝ) * openChainEndConst h + 1)) =
        Real.exp (-t * (6 * (p : ℝ) * τ_tip + 2 * (p : ℝ) * openChainEndConst h + 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hexp]; ring
  have hZprod_pos : 0 < partFn A.hH t ^ 2 * partFn B.hH t * partFn B'.hH t := by positivity
  have hrhs_le : rhsLim ≤ 6 * Real.exp (C_buf_exp h p τ_tip * t - (2 * c_rate h) * (m_min : ℝ)) := by
    dsimp only [rhsLim]
    have h1 : 6 * ε * (Real.sqrt L_uX * Real.sqrt L_uI * Real.sqrt L_vB * Real.sqrt L_vB') /
        ((partFn hH t / (transferLambda t) ^ M_sep) * (partFn hH' t / (transferLambda t) ^ M_sep)) ≤
        6 * ε * (Real.exp (t * (6 * (p : ℝ) * τ_tip ^ 2)) *
            (partFn A.hH t ^ 2 * partFn B.hH t * partFn B'.hH t)) /
          (Real.exp (-t * (6 * (p : ℝ) * τ_tip + 2 * (p : ℝ) * openChainEndConst h + 2)) *
            (partFn A.hH t ^ 2 * partFn B.hH t * partFn B'.hH t)) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_ub (by positivity))
        (mul_pos (Real.exp_pos _) hZprod_pos) hden_lb
    refine le_trans h1 (le_of_eq ?_)
    rw [← mul_assoc (6 * ε), mul_div_mul_right _ _ hZprod_pos.ne']
    dsimp only [ε, C_buf_exp]
    rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc 6, mul_assoc 6, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  exact le_trans hlim_le hrhs_le

/-- **Step 6 (Reduced-state trace-norm bound at any doubling time `t = doublingTime j`)**:
    Tracing out the separating wires and changed region `B / B'`,
    `traceNorm (ptraceR (gibbsState hH t) - ptraceR (gibbsState hH' t)) ≤ 6 · exp(C_buf_exp t - 2 c_rate m_min)`. -/
theorem distant_bond_reduced_state_diff_at_doubling (h : BaseTraceHyp) {p : ℕ}
    {ι_A ι_B ι_B' : Type*}
    [Fintype ι_A] [DecidableEq ι_A] [Nonempty ι_A]
    [Fintype ι_B] [DecidableEq ι_B] [Nonempty ι_B]
    [Fintype ι_B'] [DecidableEq ι_B'] [Nonempty ι_B']
    (A : TimeRevPiece ι_A p) (B : TimeRevPiece ι_B p) (B' : TimeRevPiece ι_B' p)
    {τ_tip : ℝ} (hτ_nn : 0 ≤ τ_tip)
    (hA_tip : ∀ r β, opNormBoundGen (A.tip r β) τ_tip)
    (hB_tip : ∀ r β, opNormBoundGen (B.tip r β) τ_tip)
    (hB'_tip : ∀ r β, opNormBoundGen (B'.tip r β) τ_tip)
    {m : Fin p → ℕ} (hm : ∀ r, 1 ≤ m r) {m_min : ℕ} (hm_min : ∀ r, m_min ≤ m r)
    {j : ℕ}
    (hMj : ((∑ r : Fin p, m r : ℕ) : ℝ) * (bulkEnergy h - eOfTime (doublingTime j)) ≤ 1) :
    let t := doublingTime j
    let hH := sepNetworkHam_isHermitian A m hm B
    let hH' := sepNetworkHam_isHermitian A m hm B'
    traceNorm (ptraceR (gibbsState hH t) - ptraceR (gibbsState hH' t)) ≤
      6 * Real.exp (C_buf_exp h p τ_tip * t - (2 * c_rate h) * (m_min : ℝ)) := by
  intro t hH hH'
  have hdiff_herm : (ptraceR (gibbsState hH t) - ptraceR (gibbsState hH' t)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub,
      (ptraceR_isHermitian (gibbsState_isHermitian hH t)).eq,
      (ptraceR_isHermitian (gibbsState_isHermitian hH' t)).eq]
  refine traceNorm_herm_le_of_forall_trace_mul_le hdiff_herm fun X hX => ?_
  rw [mul_sub, Matrix.trace_sub, ← trace_mul_kron_one, ← trace_mul_kron_one]
  exact distant_bond_expectation_diff_at_doubling h A B B' hτ_nn hA_tip hB_tip hB'_tip
    hm hm_min hMj hX

/-- **Step 6 (Existence of linear doubling time & uniform exponential decay across `p` cuts)**:
    Given `p` cuts, tip norm bound `τ_tip ≥ 0`, and upper length ratio `a ≥ 1`, there exist
    `η > 0` and `m₀ : ℕ` (depending ONLY on `h, p, τ_tip, a`) such that for EVERY `m_min ≥ m₀`
    and EVERY `m : Fin p → ℕ` with `∀ r, m_min ≤ m r` and `∑ r, m r ≤ a · m_min`, there is a
    doubling scale `j` with `t = doublingTime j ∈ [η m_min / 2, η m_min]` at which, for ALL
    `TimeRevPiece` regions `A, B, B'` with tip norm `≤ τ_tip`:
    1. `∀ X, opNormBoundGen X 1 → ‖Tr((X ⊗ 1) ρ_H(t)) - Tr((X ⊗ 1) ρ_{H'}(t))‖ ≤ 6 · exp(-c_rate h · m_min)`,
    2. `traceNorm (ptraceR (gibbsState hH t) - ptraceR (gibbsState hH' t)) ≤ 6 · exp(-c_rate h · m_min)`. -/
theorem distant_bond_reduced_state_diff (h : BaseTraceHyp) (p : ℕ) {τ_tip a : ℝ}
    (hτ_nn : 0 ≤ τ_tip) (ha : 1 ≤ a) :
    ∃ (η : ℝ) (m₀ : ℕ), 0 < η ∧ 1 ≤ m₀ ∧
      ∀ (m_min : ℕ), m₀ ≤ m_min →
        ∃ j : ℕ,
          η * (m_min : ℝ) / 2 ≤ doublingTime j ∧ doublingTime j ≤ η * (m_min : ℝ) ∧
          ∀ (m : Fin p → ℕ) (hm : ∀ r, 1 ≤ m r),
            (∀ r, m_min ≤ m r) → ((∑ r : Fin p, m r : ℕ) : ℝ) ≤ a * (m_min : ℝ) →
            ∀ {ι_A ι_B ι_B' : Type*}
              [Fintype ι_A] [DecidableEq ι_A] [Nonempty ι_A]
              [Fintype ι_B] [DecidableEq ι_B] [Nonempty ι_B]
              [Fintype ι_B'] [DecidableEq ι_B'] [Nonempty ι_B']
              (A : TimeRevPiece ι_A p) (B : TimeRevPiece ι_B p) (B' : TimeRevPiece ι_B' p),
              (∀ r β, opNormBoundGen (A.tip r β) τ_tip) →
              (∀ r β, opNormBoundGen (B.tip r β) τ_tip) →
              (∀ r β, opNormBoundGen (B'.tip r β) τ_tip) →
              let t := doublingTime j
              let hH := sepNetworkHam_isHermitian A m hm B
              let hH' := sepNetworkHam_isHermitian A m hm B'
              (∀ X : Matrix ι_A ι_A ℂ, opNormBoundGen X 1 →
                ‖((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B) (WireIdx m × ι_B) ℂ)) * gibbsState hH t).trace -
                  ((X ⊗ₖ (1 : Matrix (WireIdx m × ι_B') (WireIdx m × ι_B') ℂ)) * gibbsState hH' t).trace‖ ≤
                6 * Real.exp (-c_rate h * (m_min : ℝ))) ∧
              traceNorm (ptraceR (gibbsState hH t) - ptraceR (gibbsState hH' t)) ≤
                6 * Real.exp (-c_rate h * (m_min : ℝ)) := by
  let C_b := C_buf_exp h p τ_tip
  have hCb_pos : 0 < C_b := C_buf_exp_pos h p hτ_nn
  let η : ℝ := c_rate h / C_b
  have hη_pos : 0 < η := div_pos (c_rate_pos h) hCb_pos
  let C_e : ℝ := 1 / (16 * (1 - h.x0))
  let c_e : ℝ := 2 * c_rate h / 3
  have h1mx : 0 < 1 - h.x0 := sub_pos.mpr h.hx0_lt
  have hCe_pos : 0 < C_e := by dsimp [C_e]; positivity
  have hce_pos : 0 < c_e := by dsimp [c_e]; linarith [c_rate_pos h]
  -- Choose `m₀ ≥ 1` so `η * m₀ ≥ 24` AND `a * m * C_e * exp(-c_e * (η * m / 2)) ≤ 1` for all `m ≥ m₀`.
  -- Using `exp(u) ≥ u^2 / 2` for `u ≥ 0`, `a * C_e * m ≤ (c_e * η / 2)^2 * m^2 / 2` holds once
  -- `m ≥ 2 * a * C_e / (c_e * η / 2)^2`!
  set α : ℝ := c_e * η / 2
  have hα_pos : 0 < α := by positivity
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt (max (24 / η) (2 * a * C_e / α ^ 2))
  let m₀ : ℕ := max m₁ 1
  refine ⟨η, m₀, hη_pos, le_max_right _ _, fun m_min hm_min => ?_⟩
  have hm_ge1 : (1 : ℝ) ≤ (m_min : ℝ) := Nat.one_le_cast.mpr (le_trans (le_max_right _ _) hm_min)
  have hm_gt : max (24 / η) (2 * a * C_e / α ^ 2) < (m_min : ℝ) :=
    lt_of_lt_of_le hm₁ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hm_min))
  have hηm_ge24 : (24 : ℝ) ≤ η * (m_min : ℝ) := by
    have h1 : 24 / η < (m_min : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm_gt
    have := (div_lt_iff₀ hη_pos).mp h1
    linarith
  -- Find `j : ℕ` with `η * m_min / 2 ≤ doublingTime j ≤ η * m_min`
  have hex : ∃ j : ℕ, η * (m_min : ℝ) / 2 ≤ doublingTime j := by
    obtain ⟨n, hn⟩ := exists_nat_gt (η * (m_min : ℝ) / 2)
    refine ⟨n, ?_⟩
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      have : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast this
    unfold doublingTime doublingLen; push_cast; linarith
  classical
  let j : ℕ := Nat.find hex
  have hj_ge : η * (m_min : ℝ) / 2 ≤ doublingTime j := Nat.find_spec hex
  have hj_le : doublingTime j ≤ η * (m_min : ℝ) := by
    by_cases h0 : j = 0
    · rw [h0]; unfold doublingTime doublingLen; push_cast; linarith
    · have hlt : ¬ (η * (m_min : ℝ) / 2 ≤ doublingTime (j - 1)) := Nat.find_min hex (by omega)
      push Not at hlt
      have hsucc : doublingTime j = 2 * doublingTime (j - 1) := by
        rw [← doublingTime_succ, show j - 1 + 1 = j by omega]
      linarith
  refine ⟨j, hj_ge, hj_le, fun m hm hmin_m hsum_m ι_A ι_B ι_B' _ _ _ _ _ _ _ _ _ A B B' hAt hBt hB't => ?_⟩
  -- Verify `(∑ r, m r) * (bulkEnergy h - eOfTime (doublingTime j)) ≤ 1`
  have hMj : ((∑ r : Fin p, m r : ℕ) : ℝ) * (bulkEnergy h - eOfTime (doublingTime j)) ≤ 1 := by
    have hbulk := bulkEnergy_sub_eOfTime_le_time h j
    have hquad : α ^ 2 * (m_min : ℝ) ^ 2 / 2 ≤ Real.exp (α * (m_min : ℝ)) := by
      have hu : 0 ≤ α * (m_min : ℝ) := by positivity
      have h2 := Real.sum_le_exp_of_nonneg hu 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at h2
      have hsq : (α * (m_min : ℝ)) ^ 2 / 2 = α ^ 2 * (m_min : ℝ) ^ 2 / 2 := by ring
      linarith
    have hexp_le : Real.exp (-c_e * doublingTime j) ≤ 2 / (α ^ 2 * (m_min : ℝ) ^ 2) := by
      have h1 : -c_e * doublingTime j ≤ -(α * (m_min : ℝ)) := by dsimp [α]; nlinarith
      calc Real.exp (-c_e * doublingTime j)
          ≤ Real.exp (-(α * (m_min : ℝ))) := Real.exp_le_exp.mpr h1
        _ = (Real.exp (α * (m_min : ℝ)))⁻¹ := Real.exp_neg _
        _ ≤ (α ^ 2 * (m_min : ℝ) ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hquad
        _ = 2 / (α ^ 2 * (m_min : ℝ) ^ 2) := by field_simp
    have h2aCe : 2 * a * C_e ≤ α ^ 2 * (m_min : ℝ) := by
      have h1 : 2 * a * C_e / α ^ 2 < (m_min : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm_gt
      have := (div_lt_iff₀ (sq_pos_of_pos hα_pos)).mp h1
      linarith
    calc ((∑ r : Fin p, m r : ℕ) : ℝ) * (bulkEnergy h - eOfTime (doublingTime j))
        ≤ (a * (m_min : ℝ)) * (C_e * Real.exp (-c_e * doublingTime j)) :=
          mul_le_mul hsum_m hbulk (bulkEnergy_sub_eOfTime_bounds h j).1 (by positivity)
      _ ≤ (a * (m_min : ℝ)) * (C_e * (2 / (α ^ 2 * (m_min : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hCe_pos.le) (by positivity)
      _ = (2 * a * C_e) / (α ^ 2 * (m_min : ℝ)) := by
          have hm_ne : (m_min : ℝ) ≠ 0 := by linarith
          field_simp [hα_pos.ne', hm_ne]
      _ ≤ 1 := (div_le_one (by positivity)).mpr h2aCe
  have hexp_decay : C_buf_exp h p τ_tip * doublingTime j - (2 * c_rate h) * (m_min : ℝ) ≤
      -c_rate h * (m_min : ℝ) := by
    have hmul : C_b * doublingTime j ≤ c_rate h * (m_min : ℝ) := by
      calc C_b * doublingTime j ≤ C_b * (η * (m_min : ℝ)) := mul_le_mul_of_nonneg_left hj_le hCb_pos.le
        _ = c_rate h * (m_min : ℝ) := by dsimp [η]; field_simp [hCb_pos.ne']
    dsimp only [C_b] at hmul
    linarith
  constructor
  · intro X hX
    exact le_trans (distant_bond_expectation_diff_at_doubling h A B B' hτ_nn hAt hBt hB't hm hmin_m hMj hX)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_decay) (by norm_num))
  · exact le_trans (distant_bond_reduced_state_diff_at_doubling h A B B' hτ_nn hAt hBt hB't hm hmin_m hMj)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_decay) (by norm_num))

/-! ### Bonus Utility: Wire-Reversal Unitary (Flips `B → A` Wires to `A → B` Orientation) -/

/-- Index involution on `ChainIdx m` reversing cell order `i ↦ m - 1 - i` and swapping cell tips. -/
def wireReverseEquiv (m : ℕ) : ChainIdx m ≃ ChainIdx m where
  toFun := fun c i => tipSwapEquiv (c ⟨m - 1 - i.val, by omega⟩)
  invFun := fun c i => tipSwapEquiv (c ⟨m - 1 - i.val, by omega⟩)
  left_inv := fun c => by
    funext i; dsimp only
    have hi := i.isLt
    have hidx : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i := Fin.ext (by simp; omega)
    rw [hidx]; exact tipSwapEquiv.left_inv (c i)
  right_inv := fun c => by
    funext i; dsimp only
    have hi := i.isLt
    have hidx : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i := Fin.ext (by simp; omega)
    rw [hidx]; exact tipSwapEquiv.right_inv (c i)

/-- Unitary permutation matrix on `ChainIdx m` reversing an `m`-cell open wire (`U = Uᴴ`, `U² = 1`),
    fixing `openChainHam m` and exchanging the left tip of cell `0` with the right tip of cell `m - 1`. -/
def wireReverseUnitary (m : ℕ) : Matrix (ChainIdx m) (ChainIdx m) ℂ :=
  Matrix.of fun r c => if c = wireReverseEquiv m r then 1 else 0

lemma wireReverseUnitary_isHermitian (m : ℕ) : (wireReverseUnitary m).IsHermitian := by
  ext r c
  simp only [conjTranspose_apply, wireReverseUnitary, Matrix.of_apply]
  have hiff : r = wireReverseEquiv m c ↔ c = wireReverseEquiv m r := by
    constructor <;> intro h
    · rw [h]; exact ((wireReverseEquiv m).left_inv c).symm
    · rw [h]; exact ((wireReverseEquiv m).left_inv r).symm
  by_cases h : c = wireReverseEquiv m r
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, star_one]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, star_zero]

lemma wireReverseUnitary_mul_self (m : ℕ) :
    wireReverseUnitary m * wireReverseUnitary m = 1 := by
  ext r c
  simp only [Matrix.mul_apply, wireReverseUnitary, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (wireReverseEquiv m r)]
  · have hinv : wireReverseEquiv m (wireReverseEquiv m r) = r := (wireReverseEquiv m).left_inv r
    rw [ite_eq_left rfl, one_mul, hinv]
    by_cases hrc : r = c
    · subst hrc; simp
    · rw [ite_eq_right (Ne.symm hrc), ite_eq_right hrc]
  · intro k _ hk; rw [ite_eq_right hk, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma wireReverseUnitary_conj_cellOpAt (m : ℕ) (i : Fin m) (M : Matrix CellIdx CellIdx ℂ) :
    wireReverseUnitary m * cellOpAt m i M * (wireReverseUnitary m)ᴴ =
      cellOpAt m ⟨m - 1 - i.val, by omega⟩ (tipSwapMat * M * tipSwapMat) := by
  rw [(wireReverseUnitary_isHermitian m).eq]
  have htip_conj : ∀ x y : CellIdx,
      (tipSwapMat * M * tipSwapMat) x y = M (tipSwapEquiv x) (tipSwapEquiv y) := fun x y => by
    simp only [Matrix.mul_apply, tipSwapMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (tipSwapEquiv y)]
    · have hinv : tipSwapEquiv (tipSwapEquiv y) = y := tipSwapEquiv.left_inv y
      rw [ite_eq_left hinv.symm, mul_one]
      rw [Finset.sum_eq_single (tipSwapEquiv x)]
      · simp
      · intro k _ hk; rw [ite_eq_right hk, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      have hk' : y ≠ tipSwapEquiv k := fun h => hk (by rw [h]; exact (tipSwapEquiv.left_inv k).symm)
      rw [ite_eq_right hk', mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext r c
  simp only [Matrix.mul_apply, wireReverseUnitary, Matrix.of_apply]
  rw [Finset.sum_eq_single (wireReverseEquiv m c)]
  · have h1 : c = wireReverseEquiv m (wireReverseEquiv m c) := ((wireReverseEquiv m).left_inv c).symm
    rw [ite_eq_left h1, mul_one]
    rw [Finset.sum_eq_single (wireReverseEquiv m r)]
    · simp only [↓reduceIte, one_mul, cellOpAt, Matrix.of_apply, htip_conj]
      have hiff : (∀ j : Fin m, j ≠ i → wireReverseEquiv m r j = wireReverseEquiv m c j) ↔
          (∀ j : Fin m, j ≠ ⟨m - 1 - i.val, by omega⟩ → r j = c j) := by
        constructor
        · intro hall j hj
          have hji := j.isLt
          have hii := i.isLt
          let j' : Fin m := ⟨m - 1 - j.val, by omega⟩
          have hj'i : j' ≠ i := fun h => hj (Fin.ext (by have := congrArg Fin.val h; simp [j'] at this ⊢; omega))
          have h := hall j' hj'i
          simp only [wireReverseEquiv, Equiv.coe_fn_mk, j'] at h
          have hidx : (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin m) = j := Fin.ext (by simp; omega)
          rw [hidx] at h
          exact tipSwapEquiv.injective h
        · intro hall j hj
          have hji := j.isLt
          have hii := i.isLt
          simp only [wireReverseEquiv, Equiv.coe_fn_mk]
          congr 1
          exact hall ⟨m - 1 - j.val, by omega⟩ fun h => hj (Fin.ext (by
            have := congrArg Fin.val h; simp at this; omega))
      by_cases hall : ∀ j : Fin m, j ≠ ⟨m - 1 - i.val, by omega⟩ → r j = c j
      · rw [ite_eq_left (hiff.mpr hall), ite_eq_left hall]; rfl
      · rw [ite_eq_right (mt hiff.mp hall), ite_eq_right hall]
    · intro k _ hk; rw [ite_eq_right hk, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    have hk' : c ≠ wireReverseEquiv m k := fun h => hk (by rw [h]; exact ((wireReverseEquiv m).left_inv k).symm)
    rw [ite_eq_right hk', mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma wireReverseUnitary_conj_leftTip (m : ℕ) (hm : 1 ≤ m) (α : Fin 3) :
    wireReverseUnitary m * cellOpAt m ⟨0, hm⟩ (leftTipOp α) * (wireReverseUnitary m)ᴴ =
      cellOpAt m ⟨m - 1, by omega⟩ (rightTipOp α) := by
  have h := wireReverseUnitary_conj_cellOpAt m ⟨0, hm⟩ (leftTipOp α)
  rw [tipSwapMat_conj_leftTipOp] at h
  simpa using h

lemma wireReverseUnitary_conj_rightTip (m : ℕ) (hm : 1 ≤ m) (α : Fin 3) :
    wireReverseUnitary m * cellOpAt m ⟨m - 1, by omega⟩ (rightTipOp α) * (wireReverseUnitary m)ᴴ =
      cellOpAt m ⟨0, hm⟩ (leftTipOp α) := by
  have h := wireReverseUnitary_conj_cellOpAt m ⟨m - 1, by omega⟩ (rightTipOp α)
  rw [tipSwapMat_conj_rightTipOp] at h
  have hidx : (⟨m - 1 - (m - 1), by omega⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext (by simp)
  simpa [hidx] using h

lemma wireReverseUnitary_conj_openChainHam (m : ℕ) :
    wireReverseUnitary m * openChainHam m * (wireReverseUnitary m)ᴴ = openChainHam m := by
  unfold openChainHam
  rw [Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · simp_rw [wireReverseUnitary_conj_cellOpAt, tipSwapMat_conj_cellHam]
    let e : Fin m ≃ Fin m :=
      { toFun := fun i => ⟨m - 1 - i.val, by omega⟩
        invFun := fun i => ⟨m - 1 - i.val, by omega⟩
        left_inv := fun i => Fin.ext (by have := i.isLt; simp; omega)
        right_inv := fun i => Fin.ext (by have := i.isLt; simp; omega) }
    exact e.sum_comp (fun i => cellOpAt m i cellHam)
  · have hconn : ∀ j : Fin (m - 1),
        wireReverseUnitary m * chainConnector m ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ *
          (wireReverseUnitary m)ᴴ =
        chainConnector m ⟨m - 2 - j.val, by omega⟩ ⟨(m - 2 - j.val) + 1, by omega⟩ := fun j => by
      have hj := j.isLt
      unfold chainConnector
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hU2 : (wireReverseUnitary m)ᴴ * wireReverseUnitary m = 1 := by
        rw [(wireReverseUnitary_isHermitian m).eq, wireReverseUnitary_mul_self]
      calc wireReverseUnitary m *
            (cellOpAt m ⟨j.val, by omega⟩ (rightTipOp α) *
              cellOpAt m ⟨j.val + 1, by omega⟩ (leftTipOp α)) * (wireReverseUnitary m)ᴴ
          = (wireReverseUnitary m * cellOpAt m ⟨j.val, by omega⟩ (rightTipOp α) *
              (wireReverseUnitary m)ᴴ) *
            (wireReverseUnitary m * cellOpAt m ⟨j.val + 1, by omega⟩ (leftTipOp α) *
              (wireReverseUnitary m)ᴴ) := by
              calc wireReverseUnitary m *
                    (cellOpAt m ⟨j.val, by omega⟩ (rightTipOp α) *
                      cellOpAt m ⟨j.val + 1, by omega⟩ (leftTipOp α)) * (wireReverseUnitary m)ᴴ
                  = wireReverseUnitary m * cellOpAt m ⟨j.val, by omega⟩ (rightTipOp α) * 1 *
                      cellOpAt m ⟨j.val + 1, by omega⟩ (leftTipOp α) * (wireReverseUnitary m)ᴴ := by
                      simp [Matrix.mul_assoc]
                _ = wireReverseUnitary m * cellOpAt m ⟨j.val, by omega⟩ (rightTipOp α) *
                      ((wireReverseUnitary m)ᴴ * wireReverseUnitary m) *
                      cellOpAt m ⟨j.val + 1, by omega⟩ (leftTipOp α) * (wireReverseUnitary m)ᴴ := by
                      rw [hU2]
                _ = _ := by simp [Matrix.mul_assoc]
        _ = cellOpAt m ⟨m - 1 - j.val, by omega⟩ (leftTipOp α) *
              cellOpAt m ⟨m - 1 - (j.val + 1), by omega⟩ (rightTipOp α) := by
              rw [wireReverseUnitary_conj_cellOpAt, wireReverseUnitary_conj_cellOpAt,
                tipSwapMat_conj_rightTipOp, tipSwapMat_conj_leftTipOp]
        _ = cellOpAt m ⟨m - 2 - j.val, by omega⟩ (rightTipOp α) *
              cellOpAt m ⟨(m - 2 - j.val) + 1, by omega⟩ (leftTipOp α) := by
              rw [cellOpAt_comm_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)]
              congr 1
              · congr 1; ext; simp; omega
              · congr 1; ext; simp; omega
    simp_rw [hconn]
    let e : Fin (m - 1) ≃ Fin (m - 1) :=
      { toFun := fun j => ⟨m - 2 - j.val, by omega⟩
        invFun := fun j => ⟨m - 2 - j.val, by omega⟩
        left_inv := fun j => Fin.ext (by have := j.isLt; simp; omega)
        right_inv := fun j => Fin.ext (by have := j.isLt; simp; omega) }
    exact e.sum_comp (fun j : Fin (m - 1) =>
      chainConnector m ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩)

end

end QMC.DiamondWires.TransferBuffer
