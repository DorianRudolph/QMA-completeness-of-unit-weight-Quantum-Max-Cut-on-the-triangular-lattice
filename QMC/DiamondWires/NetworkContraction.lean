import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic
import QMC.DiamondWires.SpinCell
import QMC.DiamondWires.MatrixAnalysis
import QMC.DiamondWires.PauliCluster

/-!
# Tensor-Network Wire-Remainder Contraction, Half-Turn Odd-Part Expansion & Cluster Bounds

Formalizes the abstract finite-dimensional tensor-network contraction engine for Sections 6.1,
6.2, 6.4, and 6.5 of the paper:

1. **Section 1 (Real Trace Norm, Exact Real SVD & Half-Turn Parity Projections)**:
   - Real Euclidean norms `vecNormSqR`, `vecNormR`, complex norm `vecNormC`, real outer product
     `outerR`, real trace norm `traceNormR`, reindexing invariance (`traceNorm_reindex`), and exact
     real singular-value decomposition (`exists_svd_real`).
   - Diagonal half-turn parity projectors `evenProjMat`, `oddProjMat`, sided variants
     `sideEvenProj`, `sideOddProj`, contraction of trace norms, and vanishing on even cut wires.
   - Local tensor evaluation `evalTensor`, all-`q` evaluation `allQVal`, and Cauchy–Schwarz
     (`norm_evalTensor_le`).
2. **Section 2 (Abstract Wire-Remainder Tensor Network, Section 6.1)**:
   - Incident half-edges `Inc`, full contraction `contractNet`, rank-one factorization
     `contractNet_outerR`, exact subset-remainder expansion `contractNet_subset_expansion`,
     untouched-vertex factorization `contractSubset_factor_untouched`, and the core local
     contraction bound `norm_contractSubset_le`.
3. **Section 3 (Pauli-String Traces & Filter Rank-One Approximation, Section 6.2)**:
   - Scalar contraction bound `normalized_scalar_contraction_bound`.
   - Partial-trace and trace bounds `partialTraceRight_and_trace_bound` (`eq:first-log`).
   - Off-identity Hilbert–Schmidt sum bound `pauliBlock_offDiag_hsNorm_sum_bound` and rank-one
     ancilla approximation `filter_approx_id_tensor_rankOne` (`eq:product-log`).
4. **Section 4 (Half-Turn Telescoping & Multi-Wire Interaction Bound, Section 6.4)**:
   - Exact half-turn telescoping identity `contractSubset_halfTurn_telescope`, cut-wire vanishing,
     and odd-part contraction bounds `norm_contractSubset_odd_le`, `norm_contractSubset_odd_le_deg3`.
   - Two-qubit operator embedding `embedPairOp` (isometry `opNormBoundGen_embedPairOp` and
     `embedPairOp_spinDot`).
   - Isolated pair contraction `contractPair`, exact single-remainder agreement
     `contractSubset_singleton_eq_singleWirePairVal`, multi-wire bounds on `M_log` and `K`.
5. **Section 5 (Polynomial Cluster Expansion of `S(x) - 1` & Möbius Tail, Section 6.5)**:
   - Multilinear expansion `scalarNetOfCut_multilinear_expansion`, `log S` Möbius tail bound
     `scalarNetOfCut_log_cluster_tail_bound`, shift tail bound `energyShift_cluster_tail_bound`,
     and uniform limit-transfer lemma `log_cluster_tail_bound_of_approx`.
-/

namespace QMC.DiamondWires.NetworkContraction

open Matrix BigOperators Finset QMC.Spin QMC.Reduction QMC.Preconditions.BDL QMC.QMA.SpectralApprox
  QMC.DiamondWires QMC.DiamondWires.PauliCluster
open scoped Matrix Kronecker

noncomputable section

/-! ## Section 1: Real Vectors, Real Outer Products, Real Trace Norm & Exact Real SVD -/

/-- Squared Euclidean norm of a real vector `u : H → ℝ`. -/
def vecNormSqR {H : Type*} [Fintype H] (u : H → ℝ) : ℝ :=
  ∑ h : H, (u h) ^ 2

/-- Euclidean norm of a real vector `u : H → ℝ`. -/
def vecNormR {H : Type*} [Fintype H] (u : H → ℝ) : ℝ :=
  Real.sqrt (vecNormSqR u)

/-- Euclidean norm of a complex vector `v : ι → ℂ`. -/
def vecNormC {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  Real.sqrt (normSqG v)

/-- Real rank-one outer product `(outerR u v) h₁ h₂ = u h₁ * v h₂`. -/
def outerR {H : Type*} (u v : H → ℝ) : Matrix H H ℝ :=
  Matrix.of fun h₁ h₂ => u h₁ * v h₂

/-- Entrywise coercion of a real matrix to a complex matrix. -/
def ofRealMat {ι κ : Type*} (A : Matrix ι κ ℝ) : Matrix ι κ ℂ :=
  A.map Complex.ofReal

/-- Trace norm (Schatten 1-norm) of a real square matrix `A : Matrix H H ℝ`. -/
def traceNormR {H : Type*} [Fintype H] [DecidableEq H] (A : Matrix H H ℝ) : ℝ :=
  traceNorm (ofRealMat A)

lemma vecNormSqR_nonneg {H : Type*} [Fintype H] (u : H → ℝ) : 0 ≤ vecNormSqR u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vecNormSqR_eq_dotProduct {H : Type*} [Fintype H] (u : H → ℝ) :
    vecNormSqR u = u ⬝ᵥ u := by
  unfold vecNormSqR dotProduct
  refine Finset.sum_congr rfl fun _ _ => sq _

lemma vecNormR_nonneg {H : Type*} [Fintype H] (u : H → ℝ) : 0 ≤ vecNormR u :=
  Real.sqrt_nonneg _

lemma vecNormR_sq {H : Type*} [Fintype H] (u : H → ℝ) : vecNormR u ^ 2 = vecNormSqR u :=
  Real.sq_sqrt (vecNormSqR_nonneg u)

lemma vecNormSqR_zero {H : Type*} [Fintype H] : vecNormSqR (0 : H → ℝ) = 0 := by
  simp [vecNormSqR]

lemma vecNormR_zero {H : Type*} [Fintype H] : vecNormR (0 : H → ℝ) = 0 := by
  simp [vecNormR, vecNormSqR_zero]

lemma vecNormSqR_eq_zero_iff {H : Type*} [Fintype H] (u : H → ℝ) :
    vecNormSqR u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u j))).mp h
      i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · rintro rfl; exact vecNormSqR_zero

lemma vecNormSqR_smul {H : Type*} [Fintype H] (c : ℝ) (u : H → ℝ) :
    vecNormSqR (c • u) = c ^ 2 * vecNormSqR u := by
  unfold vecNormSqR
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp [mul_pow]

lemma vecNormC_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ vecNormC v :=
  Real.sqrt_nonneg _

lemma vecNormC_smul {ι : Type*} [Fintype ι] (c : ℂ) (v : ι → ℂ) :
    vecNormC (c • v) = ‖c‖ * vecNormC v := by
  unfold vecNormC
  rw [normSq_smul, Real.sqrt_mul (Complex.normSq_nonneg c), ← Complex.sq_norm,
    Real.sqrt_sq (norm_nonneg c)]

lemma normSqG_ofReal {H : Type*} [Fintype H] (u : H → ℝ) :
    normSqG (fun h => (u h : ℂ)) = vecNormSqR u := by
  unfold normSqG vecNormSqR
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Complex.normSq_ofReal, sq]

lemma ofRealMat_apply {ι κ : Type*} (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    ofRealMat A i j = (A i j : ℂ) := rfl

lemma ofRealMat_zero {ι κ : Type*} : ofRealMat (0 : Matrix ι κ ℝ) = 0 := by
  ext i j; simp [ofRealMat]

lemma ofRealMat_one {ι : Type*} [DecidableEq ι] : ofRealMat (1 : Matrix ι ι ℝ) = 1 := by
  ext i j; simp [ofRealMat, Matrix.one_apply]; split_ifs <;> simp

lemma ofRealMat_add {ι κ : Type*} (A B : Matrix ι κ ℝ) :
    ofRealMat (A + B) = ofRealMat A + ofRealMat B := by
  ext i j; simp [ofRealMat]

lemma ofRealMat_sub {ι κ : Type*} (A B : Matrix ι κ ℝ) :
    ofRealMat (A - B) = ofRealMat A - ofRealMat B := by
  ext i j; simp [ofRealMat]

lemma ofRealMat_smul {ι κ : Type*} (c : ℝ) (A : Matrix ι κ ℝ) :
    ofRealMat (c • A) = (c : ℂ) • ofRealMat A := by
  ext i j; simp [ofRealMat]

lemma ofRealMat_mul {ι κ μ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) :
    ofRealMat (A * B) = ofRealMat A * ofRealMat B := by
  ext i j; simp [ofRealMat, Matrix.mul_apply, Complex.ofReal_sum]

lemma ofRealMat_transpose {ι κ : Type*} (A : Matrix ι κ ℝ) :
    ofRealMat Aᵀ = (ofRealMat A)ᴴ := by
  ext i j; simp [ofRealMat, conjTranspose_apply]

lemma ofRealMat_diagonal {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    ofRealMat (Matrix.diagonal d) = Matrix.diagonal (fun i => (d i : ℂ)) := by
  ext i j; simp [ofRealMat, Matrix.diagonal_apply]; split_ifs <;> simp

lemma ofRealMat_trace {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    (ofRealMat A).trace = (A.trace : ℂ) := by
  simp [ofRealMat, Matrix.trace, Matrix.diag, Complex.ofReal_sum]

lemma ofRealMat_outerR {H : Type*} (u v : H → ℝ) :
    ofRealMat (outerR u v) = Matrix.of fun i j => (u i : ℂ) * star (v j : ℂ) := by
  ext i j; simp [ofRealMat, outerR]

/-! ### Reindexing Invariance of `absMat` and `traceNorm` -/

lemma absMat_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    absMat (A.reindex e e) = (absMat A).reindex e e := by
  symm
  refine psd_sqrt_unique (isHermitian_conjTranspose_mul_self (A.reindex e e)) ?_
    (fun v => by rw [rayleigh_conjTranspose_mul_self]; exact normSqG_nonneg _)
    (fun v => ?_) ?_
  · rw [Matrix.IsHermitian]
    ext i j
    simp only [conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact congr_fun (congr_fun (absMat_isHermitian A).eq (e.symm i)) (e.symm j)
  · have hray : rayleighG ((absMat A).reindex e e) v = rayleighG (absMat A) (v ∘ e) := by
      unfold rayleighG
      congr 1
      simp only [dotProduct, mulVec, Pi.star_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Function.comp_apply]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [hray]
    exact psdSqrt_rayleigh_nonneg _ _
  · ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, conjTranspose_apply]
    rw [← e.sum_comp, ← e.sum_comp]
    have hmul := congr_fun (congr_fun (absMat_mul_self A) (e.symm i)) (e.symm j)
    simp only [Matrix.mul_apply, conjTranspose_apply] at hmul
    simpa only [Equiv.symm_apply_apply] using hmul

lemma traceNorm_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    traceNorm (A.reindex e e) = traceNorm A := by
  unfold traceNorm
  rw [absMat_reindex e A]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => by simp

lemma opNormBoundGen_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) {A : Matrix ι ι ℂ} {M : ℝ} (hA : opNormBoundGen A M) :
    opNormBoundGen (A.reindex e e) M := by
  refine ⟨hA.1, fun v => ?_⟩
  have h1 : normSqG (A.reindex e e *ᵥ v) = normSqG (A *ᵥ (v ∘ e)) := by
    unfold normSqG
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, Function.comp_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ => by simp
  have h2 : normSqG v = normSqG (v ∘ e) := by
    unfold normSqG
    rw [← e.sum_comp]
    rfl
  rw [h1, h2]
  exact hA.2 (v ∘ e)

lemma traceNorm_add_le_gen {H : Type*} [Fintype H] [DecidableEq H] (A B : Matrix H H ℂ) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  let e := Fintype.equivFin H
  rw [← traceNorm_reindex e (A + B), ← traceNorm_reindex e A, ← traceNorm_reindex e B]
  have hadd : (A + B).reindex e e = A.reindex e e + B.reindex e e := by
    ext i j; simp [Matrix.reindex_apply]
  rw [hadd]
  exact traceNorm_add_le (A.reindex e e) (B.reindex e e)

lemma traceNorm_smul_gen {H : Type*} [Fintype H] [DecidableEq H] (c : ℂ) (A : Matrix H H ℂ) :
    traceNorm (c • A) = ‖c‖ * traceNorm A := by
  let e := Fintype.equivFin H
  rw [← traceNorm_reindex e (c • A), ← traceNorm_reindex e A]
  have hsm : (c • A).reindex e e = c • A.reindex e e := by
    ext i j; simp [Matrix.reindex_apply]
  rw [hsm]
  exact traceNorm_smul c (A.reindex e e)

lemma traceNorm_conjTranspose_gen {H : Type*} [Fintype H] [DecidableEq H] (A : Matrix H H ℂ) :
    traceNorm Aᴴ = traceNorm A := by
  let e := Fintype.equivFin H
  rw [← traceNorm_reindex e Aᴴ, ← traceNorm_reindex e A]
  have hadj : Aᴴ.reindex e e = (A.reindex e e)ᴴ := by
    ext i j; simp [Matrix.reindex_apply, conjTranspose_apply]
  rw [hadj]
  exact traceNorm_conjTranspose (A.reindex e e)

lemma traceNorm_mul_le_opNorm_left_gen {H : Type*} [Fintype H] [DecidableEq H]
    (A B : Matrix H H ℂ) {M : ℝ} (hA : opNormBoundGen A M) :
    traceNorm (A * B) ≤ M * traceNorm B := by
  let e := Fintype.equivFin H
  rw [← traceNorm_reindex e (A * B), ← traceNorm_reindex e B]
  have hmul : (A * B).reindex e e = A.reindex e e * B.reindex e e := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ => by simp
  rw [hmul]
  exact traceNorm_mul_le_opNorm_left (A.reindex e e) (B.reindex e e) (opNormBoundGen_reindex e hA)

lemma traceNorm_mul_le_opNorm_right_gen {H : Type*} [Fintype H] [DecidableEq H]
    (A B : Matrix H H ℂ) {M : ℝ} (hB : opNormBoundGen B M) :
    traceNorm (A * B) ≤ traceNorm A * M := by
  let e := Fintype.equivFin H
  rw [← traceNorm_reindex e (A * B), ← traceNorm_reindex e A]
  have hmul : (A * B).reindex e e = A.reindex e e * B.reindex e e := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ => by simp
  rw [hmul]
  exact traceNorm_mul_le_opNorm_right (A.reindex e e) (B.reindex e e) (opNormBoundGen_reindex e hB)

lemma traceNorm_rankOne_gen {H : Type*} [Fintype H] [DecidableEq H] (u v : H → ℂ) :
    traceNorm (Matrix.of fun i j => u i * star (v j)) =
      Real.sqrt (normSqG u) * Real.sqrt (normSqG v) := by
  let e := Fintype.equivFin H
  rw [← traceNorm_reindex e]
  have hr : (Matrix.of fun i j => u i * star (v j)).reindex e e =
      Matrix.of fun i j => (u ∘ e.symm) i * star ((v ∘ e.symm) j) := by
    ext i j; simp [Matrix.reindex_apply]
  rw [hr, traceNorm_rankOne]
  have hnu : normSqG (u ∘ e.symm) = normSqG u := by
    unfold normSqG; exact e.symm.sum_comp (fun x => Complex.normSq (u x))
  have hnv : normSqG (v ∘ e.symm) = normSqG v := by
    unfold normSqG; exact e.symm.sum_comp (fun x => Complex.normSq (v x))
  rw [hnu, hnv]

/-! ### Basic Properties of `traceNormR` -/

lemma traceNormR_nonneg {H : Type*} [Fintype H] [DecidableEq H] (A : Matrix H H ℝ) :
    0 ≤ traceNormR A :=
  traceNorm_nonneg _

lemma traceNormR_zero {H : Type*} [Fintype H] [DecidableEq H] :
    traceNormR (0 : Matrix H H ℝ) = 0 := by
  unfold traceNormR
  rw [ofRealMat_zero]
  have h0 : absMat (0 : Matrix H H ℂ) = 0 := by
    symm
    refine psd_sqrt_unique (isHermitian_conjTranspose_mul_self 0) Matrix.isHermitian_zero
      (fun v => by rw [rayleigh_conjTranspose_mul_self]; exact normSqG_nonneg _)
      (fun v => by simp [rayleighG]) (by simp)
  unfold traceNorm
  rw [h0]; simp

lemma traceNormR_add_le {H : Type*} [Fintype H] [DecidableEq H] (A B : Matrix H H ℝ) :
    traceNormR (A + B) ≤ traceNormR A + traceNormR B := by
  unfold traceNormR; rw [ofRealMat_add]; exact traceNorm_add_le_gen _ _

lemma traceNormR_smul {H : Type*} [Fintype H] [DecidableEq H] (c : ℝ) (A : Matrix H H ℝ) :
    traceNormR (c • A) = |c| * traceNormR A := by
  unfold traceNormR
  rw [ofRealMat_smul, traceNorm_smul_gen, Complex.norm_real, Real.norm_eq_abs]

lemma traceNormR_neg {H : Type*} [Fintype H] [DecidableEq H] (A : Matrix H H ℝ) :
    traceNormR (-A) = traceNormR A := by
  have h : -A = (-1 : ℝ) • A := by simp
  rw [h, traceNormR_smul, abs_neg, abs_one, one_mul]

lemma traceNormR_sub_le {H : Type*} [Fintype H] [DecidableEq H] (A B : Matrix H H ℝ) :
    traceNormR (A - B) ≤ traceNormR A + traceNormR B := by
  rw [sub_eq_add_neg, ← traceNormR_neg B]
  exact traceNormR_add_le A (-B)

lemma traceNormR_transpose {H : Type*} [Fintype H] [DecidableEq H] (A : Matrix H H ℝ) :
    traceNormR Aᵀ = traceNormR A := by
  unfold traceNormR; rw [ofRealMat_transpose]; exact traceNorm_conjTranspose_gen _

lemma traceNormR_outerR {H : Type*} [Fintype H] [DecidableEq H] (u v : H → ℝ) :
    traceNormR (outerR u v) = vecNormR u * vecNormR v := by
  unfold traceNormR vecNormR
  rw [ofRealMat_outerR, traceNorm_rankOne_gen, normSqG_ofReal, normSqG_ofReal]

lemma opNormBoundGen_ofRealMat_diagonal {H : Type*} [Fintype H] [DecidableEq H]
    (d : H → ℝ) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ h : H, |d h| ≤ M) :
    opNormBoundGen (ofRealMat (Matrix.diagonal d)) M := by
  refine ⟨hM, fun v => ?_⟩
  rw [ofRealMat_diagonal]
  unfold normSqG
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [Matrix.mulVec_diagonal, map_mul, Complex.normSq_ofReal]
  have hsq : d h * d h ≤ M ^ 2 := by
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd h) 2
  exact mul_le_mul_of_nonneg_right hsq (Complex.normSq_nonneg _)

lemma traceNormR_diagonal_mul_le {H : Type*} [Fintype H] [DecidableEq H]
    (d : H → ℝ) (A : Matrix H H ℝ) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ h : H, |d h| ≤ M) :
    traceNormR (Matrix.diagonal d * A) ≤ M * traceNormR A := by
  unfold traceNormR
  rw [ofRealMat_mul]
  exact traceNorm_mul_le_opNorm_left_gen _ _ (opNormBoundGen_ofRealMat_diagonal d hM hd)

lemma traceNormR_mul_diagonal_le {H : Type*} [Fintype H] [DecidableEq H]
    (A : Matrix H H ℝ) (d : H → ℝ) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ h : H, |d h| ≤ M) :
    traceNormR (A * Matrix.diagonal d) ≤ traceNormR A * M := by
  unfold traceNormR
  rw [ofRealMat_mul]
  exact traceNorm_mul_le_opNorm_right_gen _ _ (opNormBoundGen_ofRealMat_diagonal d hM hd)

/-! ### Exact Real Singular-Value Decomposition (`exists_svd_real`) -/

/-- **Exact Real SVD**: Every real square matrix `D : Matrix H H ℝ` admits a decomposition
    `D = ∑ k, σ k • outerR (u k) (v k)` with `σ k ≥ 0`, `vecNormR (u k) ≤ 1`,
    `vecNormR (v k) ≤ 1`, and `∑ k, σ k = traceNormR D`. -/
theorem exists_svd_real {H : Type*} [Fintype H] [DecidableEq H] (D : Matrix H H ℝ) :
    ∃ (σ : H → ℝ) (u v : H → H → ℝ),
      (∀ k, 0 ≤ σ k) ∧
      (∀ k, vecNormR (u k) ≤ 1) ∧
      (∀ k, vecNormR (v k) ≤ 1) ∧
      (∑ k : H, σ k = traceNormR D) ∧
      D = ∑ k : H, σ k • outerR (u k) (v k) := by
  set B : Matrix H H ℝ := Dᵀ * D
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [B]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  set V : Matrix H H ℝ := (hB.eigenvectorUnitary : Matrix H H ℝ)
  have hV_star : Vᴴ = Vᵀ := Matrix.conjTranspose_eq_transpose_of_trivial V
  have hV1 : V * Vᵀ = 1 := by
    rw [← hV_star]; exact Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hV2 : Vᵀ * V = 1 := by
    rw [← hV_star]; exact Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hB_spec : B = V * Matrix.diagonal hB.eigenvalues * Vᵀ := by
    have h := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have hst : star (hB.eigenvectorUnitary : Matrix H H ℝ) = Vᵀ := hV_star
    simpa only [V, hst, RCLike.ofReal_real_eq_id, Function.id_comp] using h
  let v : H → H → ℝ := fun k h => V h k
  have hv_normSq : ∀ k : H, vecNormSqR (v k) = 1 := fun k => by
    have h := congr_fun (congr_fun hV2 k) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
    unfold vecNormSqR
    simpa only [v, sq] using h
  have hv_norm : ∀ k : H, vecNormR (v k) = 1 := fun k => by
    unfold vecNormR; rw [hv_normSq k, Real.sqrt_one]
  have hBv : ∀ k : H, B *ᵥ v k = hB.eigenvalues k • v k := fun k => by
    have hVt_v : Vᵀ *ᵥ v k = Pi.single k 1 := by
      ext j
      have h := congr_fun (congr_fun hV2 j) k
      simpa [Matrix.mul_apply, Matrix.transpose_apply, mulVec, dotProduct, v, Matrix.one_apply,
        Pi.single_apply] using h
    conv_lhs => rw [hB_spec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVt_v]
    have hdiag : Matrix.diagonal hB.eigenvalues *ᵥ Pi.single k 1 =
        hB.eigenvalues k • Pi.single k 1 := by
      ext j; simp [mulVec_diagonal, Pi.single_apply]; split_ifs with hjk
      · subst hjk; simp
      · simp
    rw [hdiag, Matrix.mulVec_smul, ← hVt_v, Matrix.mulVec_mulVec, hV1, Matrix.one_mulVec]
  have hDv_normSq : ∀ k : H, vecNormSqR (D *ᵥ v k) = hB.eigenvalues k := fun k => by
    rw [vecNormSqR_eq_dotProduct]
    have hdot : (D *ᵥ v k) ⬝ᵥ (D *ᵥ v k) = v k ⬝ᵥ (B *ᵥ v k) := by
      symm
      dsimp only [B]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hvt : v k ᵥ* Dᵀ = D *ᵥ v k := by
        ext i; simp only [vecMul, mulVec, dotProduct, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hvt]
    rw [hdot, hBv k, dotProduct_smul, smul_eq_mul, ← vecNormSqR_eq_dotProduct, hv_normSq k, mul_one]
  have heig_nn : ∀ k : H, 0 ≤ hB.eigenvalues k := fun k => by
    rw [← hDv_normSq k]; exact vecNormSqR_nonneg _
  let σ : H → ℝ := fun k => Real.sqrt (hB.eigenvalues k)
  have hσ_nn : ∀ k : H, 0 ≤ σ k := fun k => Real.sqrt_nonneg _
  have hσ_sq : ∀ k : H, σ k ^ 2 = hB.eigenvalues k := fun k => Real.sq_sqrt (heig_nn k)
  let u : H → H → ℝ := fun k => if σ k = 0 then 0 else (σ k)⁻¹ • (D *ᵥ v k)
  have hu_norm : ∀ k : H, vecNormR (u k) ≤ 1 := fun k => by
    dsimp only [u]
    by_cases h0 : σ k = 0
    · rw [ite_eq_left h0, vecNormR_zero]; norm_num
    · rw [ite_eq_right h0]
      unfold vecNormR
      rw [vecNormSqR_smul, hDv_normSq k, ← hσ_sq k, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 h0),
        Real.sqrt_one]
  have hσu : ∀ k : H, σ k • u k = D *ᵥ v k := fun k => by
    dsimp only [u]
    by_cases h0 : σ k = 0
    · rw [ite_eq_left h0, smul_zero]
      have he0 : hB.eigenvalues k = 0 := by rw [← hσ_sq k, h0, zero_pow (by norm_num)]
      have hDv0 : vecNormSqR (D *ᵥ v k) = 0 := by rw [hDv_normSq k, he0]
      exact ((vecNormSqR_eq_zero_iff _).mp hDv0).symm
    · rw [ite_eq_right h0, smul_smul, mul_inv_cancel₀ h0, one_smul]
  -- Prove `D = ∑ k, σ k • outerR (u k) (v k)`.
  have hD_eq : D = ∑ k : H, σ k • outerR (u k) (v k) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, outerR, Matrix.of_apply, smul_eq_mul]
    have hterm : ∀ k : H, σ k * (u k i * v k j) = (D *ᵥ v k) i * v k j := fun k => by
      have hki := congr_fun (hσu k) i
      simp only [Pi.smul_apply, smul_eq_mul] at hki
      rw [← mul_assoc, hki]
    simp_rw [hterm]
    simp only [mulVec, dotProduct, v, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ l : H, ∑ k : H, D i l * V l k * V j k = D i l * (V * Vᵀ) l j := fun l => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hinner, hV1, Matrix.one_apply]
    simp [mul_ite]
  -- Prove `∑ k, σ k = traceNormR D` via `psd_sqrt_unique` on `ofRealMat (V * diag σ * Vᵀ)`.
  set S_mat : Matrix H H ℝ := V * Matrix.diagonal σ * Vᵀ
  have hS_sq : S_mat * S_mat = B := by
    dsimp only [S_mat]
    calc (V * Matrix.diagonal σ * Vᵀ) * (V * Matrix.diagonal σ * Vᵀ)
        = V * Matrix.diagonal σ * (Vᵀ * V) * Matrix.diagonal σ * Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal σ * Matrix.diagonal σ) * Vᵀ := by
            rw [hV2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal hB.eigenvalues * Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j; simp only [Matrix.diagonal_apply]
            split_ifs with hij
            · subst hij; rw [← sq, hσ_sq i]
            · rfl
      _ = B := hB_spec.symm
  have habs_eq : absMat (ofRealMat D) = ofRealMat S_mat := by
    symm
    refine psd_sqrt_unique (isHermitian_conjTranspose_mul_self (ofRealMat D)) ?_
      (fun w => by rw [rayleigh_conjTranspose_mul_self]; exact normSqG_nonneg _)
      (fun w => ?_) ?_
    · rw [Matrix.IsHermitian, ← ofRealMat_transpose]
      congr 1
      dsimp only [S_mat]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    · unfold rayleighG
      set VC : Matrix H H ℂ := ofRealMat V
      have hVCh : VCᴴ = ofRealMat Vᵀ := (ofRealMat_transpose V).symm
      set z : H → ℂ := VCᴴ *ᵥ w
      have hact : ofRealMat S_mat *ᵥ w = VC *ᵥ (Matrix.diagonal (fun k => (σ k : ℂ)) *ᵥ z) := by
        dsimp only [S_mat, z]
        rw [ofRealMat_mul, ofRealMat_mul, ofRealMat_diagonal, ← hVCh]
        simp only [VC, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      have hdot : star w ⬝ᵥ (VC *ᵥ (Matrix.diagonal (fun k => (σ k : ℂ)) *ᵥ z)) =
          star z ⬝ᵥ (Matrix.diagonal (fun k => (σ k : ℂ)) *ᵥ z) := by
        have hVC' : VC = VCᴴᴴ := (conjTranspose_conjTranspose VC).symm
        conv_lhs => rw [hVC']
        rw [dotProduct_mulVec, ← star_mulVec]
      rw [hact, hdot]
      have hsum : (star z ⬝ᵥ (Matrix.diagonal (fun k => (σ k : ℂ)) *ᵥ z)).re =
          ∑ k : H, σ k * Complex.normSq (z k) := by
        simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_left_comm, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hsum]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hσ_nn k) (Complex.normSq_nonneg _)
    · rw [← ofRealMat_mul, hS_sq]
      dsimp only [B]
      rw [ofRealMat_mul, ofRealMat_transpose]
  have htr : ∑ k : H, σ k = traceNormR D := by
    unfold traceNormR traceNorm
    rw [habs_eq, ofRealMat_trace, Complex.ofReal_re]
    dsimp only [S_mat]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hV2, Matrix.mul_one,
      Matrix.trace_diagonal]
  exact ⟨σ, u, v, hσ_nn, hu_norm, fun k => (hv_norm k).le, htr, hD_eq⟩

/-! ### Half-Turn Parity Projections -/

/-- Even parity diagonal projector `((1 + S h) / 2)` for a half-turn `S : H → ℝ` (`S h ^ 2 = 1`). -/
def evenProjDiag {H : Type*} (S : H → ℝ) : H → ℝ :=
  fun h => (1 + S h) / 2

/-- Odd parity diagonal projector `((1 - S h) / 2)` for a half-turn `S : H → ℝ` (`S h ^ 2 = 1`). -/
def oddProjDiag {H : Type*} (S : H → ℝ) : H → ℝ :=
  fun h => (1 - S h) / 2

/-- Even parity diagonal matrix `P_{+,S} = diag((1 + S)/2)`. -/
def evenProjMat {H : Type*} [DecidableEq H] (S : H → ℝ) : Matrix H H ℝ :=
  Matrix.diagonal (evenProjDiag S)

/-- Odd parity diagonal matrix `P_{-,S} = diag((1 - S)/2)`. -/
def oddProjMat {H : Type*} [DecidableEq H] (S : H → ℝ) : Matrix H H ℝ :=
  Matrix.diagonal (oddProjDiag S)

/-- Sided even projection: acts on rows (`false`, `src` end) or columns (`true`, `dst` end). -/
def sideEvenProj {H : Type*} [Fintype H] [DecidableEq H]
    (b : Bool) (S : H → ℝ) (M : Matrix H H ℝ) : Matrix H H ℝ :=
  if b then M * evenProjMat S else evenProjMat S * M

/-- Sided odd projection: acts on rows (`false`, `src` end) or columns (`true`, `dst` end). -/
def sideOddProj {H : Type*} [Fintype H] [DecidableEq H]
    (b : Bool) (S : H → ℝ) (M : Matrix H H ℝ) : Matrix H H ℝ :=
  if b then M * oddProjMat S else oddProjMat S * M

lemma evenProjDiag_add_oddProjDiag {H : Type*} (S : H → ℝ) (h : H) :
    evenProjDiag S h + oddProjDiag S h = 1 := by
  unfold evenProjDiag oddProjDiag; ring

lemma evenProjMat_add_oddProjMat {H : Type*} [DecidableEq H] (S : H → ℝ) :
    evenProjMat S + oddProjMat S = 1 := by
  ext i j
  simp only [evenProjMat, oddProjMat, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · exact evenProjDiag_add_oddProjDiag S i
  · simp

lemma sideEvenProj_add_sideOddProj {H : Type*} [Fintype H] [DecidableEq H]
    (b : Bool) (S : H → ℝ) (M : Matrix H H ℝ) :
    sideEvenProj b S M + sideOddProj b S M = M := by
  cases b with
  | false => simp [sideEvenProj, sideOddProj, ← add_mul, evenProjMat_add_oddProjMat]
  | true => simp [sideEvenProj, sideOddProj, ← mul_add, evenProjMat_add_oddProjMat]

lemma abs_evenProjDiag_le_one {H : Type*} {S : H → ℝ} (hS : ∀ h, (S h) ^ 2 = 1) (h : H) :
    |evenProjDiag S h| ≤ 1 := by
  have h1 : S h = 1 ∨ S h = -1 := sq_eq_one_iff.mp (hS h)
  rcases h1 with h1 | h1 <;> simp [evenProjDiag, h1]

lemma abs_oddProjDiag_le_one {H : Type*} {S : H → ℝ} (hS : ∀ h, (S h) ^ 2 = 1) (h : H) :
    |oddProjDiag S h| ≤ 1 := by
  have h1 : S h = 1 ∨ S h = -1 := sq_eq_one_iff.mp (hS h)
  rcases h1 with h1 | h1 <;> simp [oddProjDiag, h1]

lemma mul_evenProjDiag_eq {H : Type*} {S : H → ℝ} (hS : ∀ h, (S h) ^ 2 = 1) (h : H) :
    S h * evenProjDiag S h = evenProjDiag S h := by
  have h1 : S h = 1 ∨ S h = -1 := sq_eq_one_iff.mp (hS h)
  rcases h1 with h1 | h1 <;> simp [evenProjDiag, h1]

lemma traceNormR_sideEvenProj_le {H : Type*} [Fintype H] [DecidableEq H]
    (b : Bool) {S : H → ℝ} (hS : ∀ h, (S h) ^ 2 = 1) (M : Matrix H H ℝ) :
    traceNormR (sideEvenProj b S M) ≤ traceNormR M := by
  cases b with
  | false =>
    simpa [sideEvenProj, evenProjMat] using
      traceNormR_diagonal_mul_le (evenProjDiag S) M (by norm_num) (abs_evenProjDiag_le_one hS)
  | true =>
    simpa [sideEvenProj, evenProjMat] using
      traceNormR_mul_diagonal_le M (evenProjDiag S) (by norm_num) (abs_evenProjDiag_le_one hS)

lemma traceNormR_sideOddProj_le {H : Type*} [Fintype H] [DecidableEq H]
    (b : Bool) {S : H → ℝ} (hS : ∀ h, (S h) ^ 2 = 1) (M : Matrix H H ℝ) :
    traceNormR (sideOddProj b S M) ≤ traceNormR M := by
  cases b with
  | false =>
    simpa [sideOddProj, oddProjMat] using
      traceNormR_diagonal_mul_le (oddProjDiag S) M (by norm_num) (abs_oddProjDiag_le_one hS)
  | true =>
    simpa [sideOddProj, oddProjMat] using
      traceNormR_mul_diagonal_le M (oddProjDiag S) (by norm_num) (abs_oddProjDiag_le_one hS)

lemma traceNormR_sideOddProj_symm {H : Type*} [Fintype H] [DecidableEq H]
    (S : H → ℝ) {M : Matrix H H ℝ} (hM : Mᵀ = M) :
    traceNormR (sideOddProj true S M) = traceNormR (sideOddProj false S M) := by
  simp only [sideOddProj, ↓reduceIte, Bool.false_eq_true]
  rw [← traceNormR_transpose (M * oddProjMat S), Matrix.transpose_mul, hM,
    oddProjMat, Matrix.diagonal_transpose]

lemma sideOddProj_outerR_eq_zero {H : Type*} [Fintype H] [DecidableEq H]
    (b : Bool) {S u v : H → ℝ}
    (hu : ∀ h, S h * u h = u h) (hv : ∀ h, S h * v h = v h) :
    sideOddProj b S (outerR u v) = 0 := by
  cases b with
  | false =>
    ext i j
    simp only [sideOddProj, Bool.false_eq_true, ↓reduceIte, oddProjMat, oddProjDiag, outerR,
      Matrix.diagonal_mul, Matrix.of_apply, Matrix.zero_apply]
    have h1 := hu i
    linear_combination -(v j / 2) * h1
  | true =>
    ext i j
    simp only [sideOddProj, ↓reduceIte, oddProjMat, oddProjDiag, outerR,
      Matrix.mul_diagonal, Matrix.of_apply, Matrix.zero_apply]
    have h1 := hv j
    linear_combination -(u i / 2) * h1

lemma sideOddProj_cutWire_eq_zero {H : Type*} [Fintype H] [DecidableEq H]
    (b : Bool) {S q r₁ r₂ : H → ℝ}
    (hq : ∀ h, S h * q h = q h) (hr₁ : ∀ h, S h * r₁ h = r₁ h) (hr₂ : ∀ h, S h * r₂ h = r₂ h) :
    sideOddProj b S (outerR (q + r₁) (q + r₂) - outerR q q) = 0 := by
  have h1 : ∀ h, S h * (q + r₁) h = (q + r₁) h := fun h => by
    simp only [Pi.add_apply]; linarith [hq h, hr₁ h]
  have h2 : ∀ h, S h * (q + r₂) h = (q + r₂) h := fun h => by
    simp only [Pi.add_apply]; linarith [hq h, hr₂ h]
  cases b with
  | false =>
    simp only [sideOddProj, Bool.false_eq_true, ↓reduceIte, mul_sub]
    have ha := sideOddProj_outerR_eq_zero false h1 h2
    have hb := sideOddProj_outerR_eq_zero false hq hq
    simp only [sideOddProj, Bool.false_eq_true, ↓reduceIte] at ha hb
    rw [ha, hb, sub_self]
  | true =>
    simp only [sideOddProj, ↓reduceIte, sub_mul]
    have ha := sideOddProj_outerR_eq_zero true h1 h2
    have hb := sideOddProj_outerR_eq_zero true hq hq
    simp only [sideOddProj, ↓reduceIte] at ha hb
    rw [ha, hb, sub_self]

/-! ### Local Tensor Evaluation & Cauchy–Schwarz -/

/-- Contraction of a local tensor `T : (I → H) → ℂ` against real vectors `u : I → H → ℝ`
    on each incident leg. -/
def evalTensor {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H]
    (T : (I → H) → ℂ) (u : I → H → ℝ) : ℂ :=
  ∑ g : I → H, T g * ∏ p : I, ((u p (g p) : ℝ) : ℂ)

/-- Contraction of a local tensor `T : (I → H) → ℂ` against `q` on every incident leg. -/
def allQVal {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H]
    (T : (I → H) → ℂ) (q : H → ℝ) : ℂ :=
  evalTensor T (fun _ => q)

lemma evalTensor_smul {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H]
    (c : ℂ) (T : (I → H) → ℂ) (u : I → H → ℝ) :
    evalTensor (c • T) u = c * evalTensor T u := by
  unfold evalTensor
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => by simp [mul_assoc]

lemma allQVal_smul {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H]
    (c : ℂ) (T : (I → H) → ℂ) (q : H → ℝ) :
    allQVal (c • T) q = c * allQVal T q :=
  evalTensor_smul c T (fun _ => q)

/-- Local Cauchy–Schwarz contraction bound:
    `‖evalTensor T u‖ ≤ vecNormC T * ∏ p, vecNormR (u p)`. -/
lemma norm_evalTensor_le {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H]
    (T : (I → H) → ℂ) (u : I → H → ℝ) :
    ‖evalTensor T u‖ ≤ vecNormC T * ∏ p : I, vecNormR (u p) := by
  let a : (I → H) → ℂ := fun g => star (T g)
  let b : (I → H) → ℂ := fun g => ∏ p : I, ((u p (g p) : ℝ) : ℂ)
  have heq : evalTensor T u = star a ⬝ᵥ b := by
    unfold evalTensor dotProduct a b
    refine Finset.sum_congr rfl fun g _ => by simp
  have hna : normSqG a = normSqG T := by
    unfold normSqG a
    refine Finset.sum_congr rfl fun g _ => by
      rw [RCLike.star_def, Complex.normSq_conj]
  have hnb : normSqG b = ∏ p : I, vecNormSqR (u p) := by
    unfold normSqG b vecNormSqR
    have h1 : ∀ g : I → H, Complex.normSq (∏ p : I, ((u p (g p) : ℝ) : ℂ)) =
        ∏ p : I, (u p (g p)) ^ 2 := fun g => by
      rw [map_prod]
      refine Finset.prod_congr rfl fun p _ => by rw [Complex.normSq_ofReal, sq]
    simp_rw [h1]
    exact (Fintype.prod_sum (fun p h => (u p h) ^ 2)).symm
  have hsqrt_prod : ∀ (s : Finset I) (f : I → ℝ), (∀ p ∈ s, 0 ≤ f p) →
      Real.sqrt (∏ p ∈ s, f p) = ∏ p ∈ s, Real.sqrt (f p) := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx,
        Real.sqrt_mul (hf x (Finset.mem_insert_self x s)),
        ih fun p hp => hf p (Finset.mem_insert_of_mem hp)]
  rw [heq]
  have hcs := norm_dotProduct_le a b
  rw [hna, hnb, hsqrt_prod Finset.univ (fun p => vecNormSqR (u p))
    (fun p _ => vecNormSqR_nonneg _)] at hcs
  exact hcs

/-- Half-turn vanishing for `allQVal`: if `T` changes sign under `S` on all incident legs and
    `q` is even under `S`, then `allQVal T q = 0`. -/
lemma allQVal_eq_zero_of_halfTurn_odd {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H]
    (T : (I → H) → ℂ) (q S : H → ℝ)
    (hSq : ∀ h : H, S h * q h = q h)
    (hodd : ∀ g : I → H, (∏ p : I, ((S (g p) : ℝ) : ℂ)) * T g = -T g) :
    allQVal T q = 0 := by
  unfold allQVal evalTensor
  refine Finset.sum_eq_zero fun g _ => ?_
  have hq_inv : (∏ p : I, ((S (g p) : ℝ) : ℂ)) * (∏ p : I, ((q (g p) : ℝ) : ℂ)) =
      ∏ p : I, ((q (g p) : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => by
      rw [← Complex.ofReal_mul, hSq (g p)]
  have hneg : T g * ∏ p : I, ((q (g p) : ℝ) : ℂ) =
      -(T g * ∏ p : I, ((q (g p) : ℝ) : ℂ)) := by
    calc T g * ∏ p : I, ((q (g p) : ℝ) : ℂ)
        = T g * ((∏ p : I, ((S (g p) : ℝ) : ℂ)) * ∏ p : I, ((q (g p) : ℝ) : ℂ)) := by rw [hq_inv]
      _ = ((∏ p : I, ((S (g p) : ℝ) : ℂ)) * T g) * ∏ p : I, ((q (g p) : ℝ) : ℂ) := by ring
      _ = (-T g) * ∏ p : I, ((q (g p) : ℝ) : ℂ) := by rw [hodd g]
      _ = -(T g * ∏ p : I, ((q (g p) : ℝ) : ℂ)) := by ring
  exact CharZero.eq_neg_self_iff.mp hneg

lemma traceNormR_sum_le {γ H : Type*} [DecidableEq γ] [Fintype H] [DecidableEq H]
    (s : Finset γ) (f : γ → Matrix H H ℝ) :
    traceNormR (∑ x ∈ s, f x) ≤ ∑ x ∈ s, traceNormR (f x) := by
  induction s using Finset.induction_on with
  | empty => simp [traceNormR_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd := traceNormR_add_le (f a) (∑ x ∈ s, f x)
    linarith

/-! ## Section 2: Abstract Wire-Remainder Tensor Network & Core Contraction Engine (Section 6.1) -/

/-- Endpoint vertex of a half-edge `(e, b)` (`false ↦ src e`, `true ↦ dst e`). -/
def endVertex {N : ℕ} {E : Type*} (src dst : E → Fin N) (p : E × Bool) : Fin N :=
  if p.2 then dst p.1 else src p.1

/-- Incident half-edges at vertex `v : Fin N`. -/
def Inc {N : ℕ} {E : Type*} (src dst : E → Fin N) (v : Fin N) : Type _ :=
  { p : E × Bool // endVertex src dst p = v }

instance instDecidableEqInc {N : ℕ} {E : Type*} [DecidableEq E]
    (src dst : E → Fin N) (v : Fin N) : DecidableEq (Inc src dst v) :=
  inferInstanceAs (DecidableEq { p : E × Bool // endVertex src dst p = v })

instance instFintypeInc {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin N) (v : Fin N) : Fintype (Inc src dst v) :=
  inferInstanceAs (Fintype { p : E × Bool // endVertex src dst p = v })

/-- Vertices touched by an edge subset `F : Finset E`. -/
def touched {N : ℕ} {E : Type*} (src dst : E → Fin N) (F : Finset E) : Finset (Fin N) :=
  F.biUnion fun e => ({src e, dst e} : Finset (Fin N))

lemma mem_touched_src {N : ℕ} {E : Type*} (src dst : E → Fin N) {F : Finset E} {e : E}
    (he : e ∈ F) : src e ∈ touched src dst F :=
  Finset.mem_biUnion.mpr ⟨e, he, by simp⟩

lemma mem_touched_dst {N : ℕ} {E : Type*} (src dst : E → Fin N) {F : Finset E} {e : E}
    (he : e ∈ F) : dst e ∈ touched src dst F :=
  Finset.mem_biUnion.mpr ⟨e, he, by simp⟩

lemma not_mem_of_not_mem_touched {N : ℕ} {E : Type*} (src dst : E → Fin N) {F : Finset E}
    {v : Fin N} (hv : v ∉ touched src dst F) (p : Inc src dst v) : p.1.1 ∉ F := by
  intro hmem
  apply hv
  have hv_eq : endVertex src dst p.1 = v := p.2
  cases hb : p.1.2
  · simp only [endVertex, hb, Bool.false_eq_true, ↓reduceIte] at hv_eq
    rw [← hv_eq]; exact mem_touched_src src dst hmem
  · simp only [endVertex, hb, ↓reduceIte] at hv_eq
    rw [← hv_eq]; exact mem_touched_dst src dst hmem

lemma card_touched_le {N : ℕ} {E : Type*} (src dst : E → Fin N) (F : Finset E) :
    (touched src dst F).card ≤ 2 * F.card := by
  unfold touched
  calc (F.biUnion fun e => ({src e, dst e} : Finset (Fin N))).card
      ≤ ∑ e ∈ F, ({src e, dst e} : Finset (Fin N)).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ F, 2 := Finset.sum_le_sum fun e _ => Finset.card_le_two
    _ = 2 * F.card := by simp [mul_comm]

lemma inc_edge_injective {N : ℕ} {E : Type*} {src dst : E → Fin N}
    (hsimple : ∀ e : E, src e ≠ dst e) (v : Fin N) :
    Function.Injective (fun p : Inc src dst v => p.1.1) := by
  intro ⟨⟨e₁, b₁⟩, h₁⟩ ⟨⟨e₂, b₂⟩, h₂⟩ heq
  dsimp only at heq
  subst heq
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂
    · rfl
    · exfalso; simp only [endVertex, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
      exact hsimple e₁ (h₁.trans h₂.symm)
    · exfalso; simp only [endVertex, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
      exact hsimple e₁ (h₂.trans h₁.symm)
    · rfl
  subst hb; rfl

/-- Canonical equivalence between half-edges `E × Bool` and `Σ v, Inc src dst v`. -/
def halfEdgeSigmaEquiv {N : ℕ} {E : Type*} (src dst : E → Fin N) :
    (E × Bool) ≃ Σ v : Fin N, Inc src dst v where
  toFun p := ⟨endVertex src dst p, ⟨p, rfl⟩⟩
  invFun x := x.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨v, ⟨p, hp⟩⟩
    cases hp; rfl

lemma sum_card_Inc_eq_two_mul_card_edges {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin N) :
    ∑ v : Fin N, Fintype.card (Inc src dst v) = 2 * Fintype.card E := by
  have hcard := Fintype.card_congr (halfEdgeSigmaEquiv src dst)
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, mul_comm] at hcard
  exact hcard.symm

lemma card_edges_le_of_deg3 {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin N) (hdeg : ∀ v : Fin N, Fintype.card (Inc src dst v) ≤ 3) :
    2 * Fintype.card E ≤ 3 * N ∧ Fintype.card E ≤ 3 * N := by
  have h1 : 2 * Fintype.card E ≤ 3 * N := by
    rw [← sum_card_Inc_eq_two_mul_card_edges src dst]
    calc ∑ v : Fin N, Fintype.card (Inc src dst v)
        ≤ ∑ _v : Fin N, 3 := Finset.sum_le_sum fun v _ => hdeg v
      _ = 3 * N := by simp [mul_comm]
  exact ⟨h1, by omega⟩

/-- Restrict an edge-end history assignment `η : E → H × H` to the incident half-edges of `v`. -/
def restrictAt {N : ℕ} {E H : Type*} (src dst : E → Fin N) (η : E → H × H)
    (v : Fin N) (p : Inc src dst v) : H :=
  if p.1.2 then (η p.1.1).2 else (η p.1.1).1

/-- Reassemble per-vertex incident history assignments into an edge-end assignment `E → H × H`. -/
def unrestrictNet {N : ℕ} {E H : Type*} (src dst : E → Fin N)
    (f : ∀ v : Fin N, Inc src dst v → H) : E → H × H :=
  fun e => (f (src e) ⟨(e, false), rfl⟩, f (dst e) ⟨(e, true), rfl⟩)

/-- Bijection `(E → H × H) ≃ (∀ v : Fin N, Inc src dst v → H)`. -/
def netHistEquiv {N : ℕ} {E H : Type*} (src dst : E → Fin N) :
    (E → H × H) ≃ (∀ v : Fin N, Inc src dst v → H) where
  toFun η := restrictAt src dst η
  invFun f := unrestrictNet src dst f
  left_inv η := by
    funext e
    simp [unrestrictNet, restrictAt]
  right_inv f := by
    funext v ⟨⟨e, b⟩, hb⟩
    cases b with
    | false =>
      simp only [endVertex, Bool.false_eq_true, ↓reduceIte] at hb
      subst hb; rfl
    | true =>
      simp only [endVertex, ↓reduceIte] at hb
      subst hb; rfl

/-- Full tensor-network contraction of local arrays `T v` against wire matrices `W e`. -/
def contractNet {N : ℕ} {E H : Type*} [Fintype E] [DecidableEq E] [Fintype H]
    (src dst : E → Fin N)
    (T : ∀ v : Fin N, (Inc src dst v → H) → ℂ)
    (W : E → Matrix H H ℝ) : ℂ :=
  ∑ η : E → H × H,
    (∏ v : Fin N, T v (restrictAt src dst η v)) *
    (∏ e : E, ((W e (η e).1 (η e).2 : ℝ) : ℂ))

/-- Subset-remainder contraction using `D e` on `e ∈ F` and `outerR q q` on `e ∉ F`. -/
def contractSubset {N : ℕ} {E H : Type*} [Fintype E] [DecidableEq E] [Fintype H]
    (src dst : E → Fin N)
    (T : ∀ v : Fin N, (Inc src dst v → H) → ℂ)
    (q : H → ℝ) (D : E → Matrix H H ℝ) (F : Finset E) : ℂ :=
  contractNet src dst T (fun e => if e ∈ F then D e else outerR q q)

lemma contractNet_smul_vertex {N : ℕ} {E H : Type*} [Fintype E] [DecidableEq E] [Fintype H]
    (src dst : E → Fin N)
    (c : Fin N → ℂ) (T : ∀ v : Fin N, (Inc src dst v → H) → ℂ)
    (W : E → Matrix H H ℝ) :
    contractNet src dst (fun v => c v • T v) W =
      (∏ v : Fin N, c v) * contractNet src dst T W := by
  unfold contractNet
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_assoc]

lemma contractNet_update_add {N : ℕ} {E H : Type*} [Fintype E] [DecidableEq E] [Fintype H]
    (src dst : E → Fin N)
    (T : ∀ v : Fin N, (Inc src dst v → H) → ℂ)
    (W : E → Matrix H H ℝ) (e₀ : E) (M₁ M₂ : Matrix H H ℝ) :
    contractNet src dst T (Function.update W e₀ (M₁ + M₂)) =
      contractNet src dst T (Function.update W e₀ M₁) +
      contractNet src dst T (Function.update W e₀ M₂) := by
  unfold contractNet
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun η _ => ?_
  have hprod : ∀ M : Matrix H H ℝ,
      ∏ e : E, ((Function.update W e₀ M e (η e).1 (η e).2 : ℝ) : ℂ) =
      ((M (η e₀).1 (η e₀).2 : ℝ) : ℂ) *
        ∏ e ∈ Finset.univ.erase e₀, ((W e (η e).1 (η e).2 : ℝ) : ℂ) := fun M => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e₀), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun e he => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  rw [hprod (M₁ + M₂), hprod M₁, hprod M₂, Matrix.add_apply, Complex.ofReal_add]
  ring

lemma contractNet_update_sub {N : ℕ} {E H : Type*} [Fintype E] [DecidableEq E] [Fintype H]
    (src dst : E → Fin N)
    (T : ∀ v : Fin N, (Inc src dst v → H) → ℂ)
    (W : E → Matrix H H ℝ) (e₀ : E) (M₁ M₂ : Matrix H H ℝ) :
    contractNet src dst T (Function.update W e₀ (M₁ - M₂)) =
      contractNet src dst T (Function.update W e₀ M₁) -
      contractNet src dst T (Function.update W e₀ M₂) := by
  have h := contractNet_update_add src dst T W e₀ (M₁ - M₂) M₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Incident leg vectors induced by edge endpoint vectors `u, w : E → H → ℝ`. -/
def legVec {N : ℕ} {E H : Type*} (src dst : E → Fin N)
    (u w : E → H → ℝ) (v : Fin N) (p : Inc src dst v) : H → ℝ :=
  if p.1.2 then w p.1.1 else u p.1.1

/-- **Rank-One Wire Factorization**: When every wire matrix is a rank-one outer product
    `W e = outerR (u e) (w e)`, `contractNet` factors completely across vertices. -/
theorem contractNet_outerR {N : ℕ} {E H : Type*} [Fintype E] [DecidableEq E] [Fintype H]
    (src dst : E → Fin N)
    (T : ∀ v : Fin N, (Inc src dst v → H) → ℂ)
    (u w : E → H → ℝ) :
    contractNet src dst T (fun e => outerR (u e) (w e)) =
      ∏ v : Fin N, evalTensor (T v) (legVec src dst u w v) := by
  unfold contractNet
  have hwire : ∀ η : E → H × H,
      ∏ e : E, ((outerR (u e) (w e) (η e).1 (η e).2 : ℝ) : ℂ) =
      ∏ v : Fin N, ∏ p : Inc src dst v,
        ((legVec src dst u w v p (restrictAt src dst η v p) : ℝ) : ℂ) := by
    intro η
    let f : E × Bool → ℂ := fun p =>
      if p.2 then ((w p.1 (η p.1).2 : ℝ) : ℂ) else ((u p.1 (η p.1).1 : ℝ) : ℂ)
    have h1 : ∏ e : E, ((outerR (u e) (w e) (η e).1 (η e).2 : ℝ) : ℂ) = ∏ p : E × Bool, f p := by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun e _ => ?_
      simp [outerR, f, mul_comm]
    rw [h1]
    have h2 : ∏ p : E × Bool, f p =
        ∏ x : Σ v : Fin N, Inc src dst v, f ((halfEdgeSigmaEquiv src dst).symm x) :=
      ((halfEdgeSigmaEquiv src dst).symm.prod_comp f).symm
    rw [h2, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun p _ => ?_
    change f p.1 = _
    cases hb : p.1.2 <;> simp [f, legVec, restrictAt, hb]
  simp_rw [hwire, ← Finset.prod_mul_distrib]
  have hre : ∑ η : E → H × H,
        ∏ v : Fin N, T v (restrictAt src dst η v) *
          ∏ p : Inc src dst v, ((legVec src dst u w v p (restrictAt src dst η v p) : ℝ) : ℂ) =
      ∑ g : (∀ v : Fin N, Inc src dst v → H),
        ∏ v : Fin N, T v (g v) *
          ∏ p : Inc src dst v, ((legVec src dst u w v p (g v p) : ℝ) : ℂ) :=
    (netHistEquiv src dst).sum_comp
      (fun g : (∀ v : Fin N, Inc src dst v → H) =>
        ∏ v : Fin N, T v (g v) *
          ∏ p : Inc src dst v, ((legVec src dst u w v p (g v p) : ℝ) : ℂ))
  rw [hre]
  exact (Fintype.prod_sum
    (fun v g_v => T v g_v * ∏ p : Inc src dst v, ((legVec src dst u w v p (g_v p) : ℝ) : ℂ))).symm

/-- **General Wire-Sum Expansion**: Expanding `W e = A e + B e` over all subsets `F : Finset E`. -/
theorem contractNet_add_expansion {N : ℕ} {E H : Type*} [Fintype E] [DecidableEq E] [Fintype H]
    (src dst : E → Fin N)
    (T : ∀ v : Fin N, (Inc src dst v → H) → ℂ)
    (A B : E → Matrix H H ℝ) :
    contractNet src dst T (fun e => A e + B e) =
      ∑ F : Finset E, contractNet src dst T (fun e => if e ∈ F then B e else A e) := by
  unfold contractNet
  have hexp : ∀ η : E → H × H,
      ∏ e : E, (((A e + B e) (η e).1 (η e).2 : ℝ) : ℂ) =
      ∑ F : Finset E, ∏ e : E, (((if e ∈ F then B e else A e) (η e).1 (η e).2 : ℝ) : ℂ) := by
    intro η
    have h1 : ∏ e : E, (((A e + B e) (η e).1 (η e).2 : ℝ) : ℂ) =
        ∏ e : E, (((B e (η e).1 (η e).2 : ℝ) : ℂ) + ((A e (η e).1 (η e).2 : ℝ) : ℂ)) :=
      Finset.prod_congr rfl fun e _ => by simp [add_comm]
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : E => e ∈ F)]
    have hL : Finset.univ.filter (fun e : E => e ∈ F) = F := by ext e; simp
    have hR : Finset.univ.filter (fun e : E => e ∉ F) = Finset.univ \ F := by ext e; simp
    rw [hL, hR]
    congr 1
    · refine Finset.prod_congr rfl fun e he => by simp [he]
    · refine Finset.prod_congr rfl fun e he => by simp [(Finset.mem_sdiff.mp he).2]
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **Exact Subset-Remainder Expansion (Section 6.1)**:
    `contractNet T (fun e => outerR q q + D e) = ∑ F : Finset E, contractSubset T q D F`. -/
theorem contractNet_subset_expansion {N : ℕ} {E H : Type*} [Fintype E] [DecidableEq E] [Fintype H]
    (src dst : E → Fin N)
    (T : ∀ v : Fin N, (Inc src dst v → H) → ℂ)
    (q : H → ℝ) (D : E → Matrix H H ℝ) :
    contractNet src dst T (fun e => outerR q q + D e) =
      ∑ F : Finset E, contractSubset src dst T q D F :=
  contractNet_add_expansion src dst T (fun _ => outerR q q) D

lemma contractSubset_empty {N : ℕ} {E H : Type*} [Fintype E] [DecidableEq E] [Fintype H]
    (src dst : E → Fin N)
    (T : ∀ v : Fin N, (Inc src dst v → H) → ℂ)
    (q : H → ℝ) (D : E → Matrix H H ℝ) :
    contractSubset src dst T q D ∅ = ∏ v : Fin N, allQVal (T v) q := by
  unfold contractSubset
  have hfn : (fun e : E => if e ∈ (∅ : Finset E) then D e else outerR q q) =
      fun _ => outerR q q := by funext e; simp
  rw [hfn, contractNet_outerR]
  refine Finset.prod_congr rfl fun v _ => ?_
  unfold allQVal
  congr 1; funext p; simp [legVec]

/-- Local tensor mask that retains `T v` for `v ∈ S` and replaces `v ∉ S` by the unit
    product tensor `∏ p, q (g p)` (whose `allQVal` is `1`). -/
def maskTensor {N : ℕ} {E H : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin N) (S : Finset (Fin N))
    (T : ∀ v : Fin N, (Inc src dst v → H) → ℂ) (q : H → ℝ) :
    ∀ v : Fin N, (Inc src dst v → H) → ℂ :=
  fun v => if v ∈ S then T v else fun g => ∏ p : Inc src dst v, ((q (g p) : ℝ) : ℂ)

/-- Touched-part contraction factor of `contractSubset src dst T q D F`, depending ONLY on
    `T v` for `v ∈ touched src dst F`. -/
def touchedFactor {N : ℕ} {E H : Type*} [Fintype E] [DecidableEq E] [Fintype H]
    (src dst : E → Fin N)
    (T : ∀ v : Fin N, (Inc src dst v → H) → ℂ)
    (q : H → ℝ) (D : E → Matrix H H ℝ) (F : Finset E) : ℂ :=
  contractSubset src dst (maskTensor src dst (touched src dst F) T q) q D F

lemma touchedFactor_congr {N : ℕ} {E H : Type*} [Fintype E] [DecidableEq E] [Fintype H]
    (src dst : E → Fin N)
    {T₁ T₂ : ∀ v : Fin N, (Inc src dst v → H) → ℂ}
    (q : H → ℝ) (D : E → Matrix H H ℝ) (F : Finset E)
    (hT : ∀ v ∈ touched src dst F, T₁ v = T₂ v) :
    touchedFactor src dst T₁ q D F = touchedFactor src dst T₂ q D F := by
  unfold touchedFactor
  congr 1
  funext v
  unfold maskTensor
  by_cases hv : v ∈ touched src dst F
  · simp [hv, hT v hv]
  · simp [hv]

private lemma allQVal_prodQ_eq_one {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H]
    {q : H → ℝ} (hq : vecNormSqR q = 1) :
    allQVal (fun g : I → H => ∏ p : I, ((q (g p) : ℝ) : ℂ)) q = 1 := by
  unfold allQVal evalTensor
  have h1 : ∀ g : I → H,
      (∏ p : I, ((q (g p) : ℝ) : ℂ)) * (∏ p : I, ((q (g p) : ℝ) : ℂ)) =
      ∏ p : I, (((q (g p)) ^ 2 : ℝ) : ℂ) := fun g => by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => by rw [← Complex.ofReal_mul, sq]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (_ : I) (h : H) => (((q h) ^ 2 : ℝ) : ℂ))]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [← Complex.ofReal_sum]
  change ((vecNormSqR q : ℝ) : ℂ) = 1
  rw [hq, Complex.ofReal_one]

/-- **Untouched-Vertex Factorization & Touched-Part SVD Contraction Bound**:
    For every subset `F : Finset E`, `contractSubset` factors cleanly into the product of
    `allQVal (T v) q` over untouched vertices `v ∉ touched F` times `touchedFactor` (which
    depends ONLY on `T v` for `v ∈ touched F`), and `‖touchedFactor‖` is bounded by
    `(∏ v ∈ touched F, vecNormC (T v)) * (∏ e ∈ F, traceNormR (D e))`. -/
theorem contractSubset_factor_untouched {N : ℕ} {E H : Type*} [Fintype E] [DecidableEq E]
    [Fintype H] [DecidableEq H]
    (src dst : E → Fin N)
    (T : ∀ v : Fin N, (Inc src dst v → H) → ℂ)
    (q : H → ℝ) (hq : vecNormSqR q = 1)
    (D : E → Matrix H H ℝ) (F : Finset E) :
    contractSubset src dst T q D F =
      (∏ v ∈ Finset.univ \ touched src dst F, allQVal (T v) q) *
        touchedFactor src dst T q D F ∧
    ‖touchedFactor src dst T q D F‖ ≤
      (∏ v ∈ touched src dst F, vecNormC (T v)) *
        (∏ e ∈ F, traceNormR (D e)) := by
  have hsv : ∀ e : E, ∃ (σ : H → ℝ) (u v : H → H → ℝ),
      (∀ k, 0 ≤ σ k) ∧ (∀ k, vecNormR (u k) ≤ 1) ∧ (∀ k, vecNormR (v k) ≤ 1) ∧
      (∑ k : H, σ k = traceNormR (D e)) ∧ D e = ∑ k : H, σ k • outerR (u k) (v k) :=
    fun e => exists_svd_real (D e)
  choose σ u v hσ_nn hu_norm hv_norm hσ_sum hD_svd using hsv
  -- Helper: expand `contractSubset src dst T' q D F` over SVD indices `κ : {e // e ∈ F} → H`.
  let uOf : ({e // e ∈ F} → H) → E → H → ℝ := fun κ e =>
    if h : e ∈ F then u e (κ ⟨e, h⟩) else q
  let vOf : ({e // e ∈ F} → H) → E → H → ℝ := fun κ e =>
    if h : e ∈ F then v e (κ ⟨e, h⟩) else q
  have hexpand : ∀ T' : ∀ w : Fin N, (Inc src dst w → H) → ℂ,
      contractSubset src dst T' q D F =
        (∏ w ∈ Finset.univ \ touched src dst F, allQVal (T' w) q) *
        ∑ κ : {e // e ∈ F} → H,
          (∏ e : {e // e ∈ F}, ((σ e.1 (κ e) : ℝ) : ℂ)) *
            ∏ w ∈ touched src dst F, evalTensor (T' w) (legVec src dst (uOf κ) (vOf κ) w) := by
    intro T'
    have hstep1 : contractSubset src dst T' q D F =
        ∑ κ : {e // e ∈ F} → H,
          (∏ e : {e // e ∈ F}, ((σ e.1 (κ e) : ℝ) : ℂ)) *
            contractNet src dst T' (fun e => outerR (uOf κ e) (vOf κ e)) := by
      unfold contractSubset contractNet
      have hprod_η : ∀ η : E → H × H,
          ∏ e : E, (((if e ∈ F then D e else outerR q q) (η e).1 (η e).2 : ℝ) : ℂ) =
          ∑ κ : {e // e ∈ F} → H,
            (∏ e : {e // e ∈ F}, ((σ e.1 (κ e) : ℝ) : ℂ)) *
              ∏ e : E, ((outerR (uOf κ e) (vOf κ e) (η e).1 (η e).2 : ℝ) : ℂ) := by
        intro η
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : E => e ∈ F)]
        have hL : Finset.univ.filter (fun e : E => e ∈ F) = F := by ext e; simp
        have hR : Finset.univ.filter (fun e : E => e ∉ F) = Finset.univ \ F := by ext e; simp
        rw [hL, hR]
        have hF_prod : ∏ e ∈ F, (((if e ∈ F then D e else outerR q q) (η e).1 (η e).2 : ℝ) : ℂ) =
            ∑ κ : {e // e ∈ F} → H,
              ∏ e : {e // e ∈ F},
                ((σ e.1 (κ e) : ℝ) : ℂ) * ((outerR (u e.1 (κ e)) (v e.1 (κ e)) (η e.1).1 (η e.1).2 : ℝ) : ℂ) := by
          have h1 : ∏ e ∈ F, (((if e ∈ F then D e else outerR q q) (η e).1 (η e).2 : ℝ) : ℂ) =
              ∏ e : {e // e ∈ F}, ∑ k : H,
                ((σ e.1 k : ℝ) : ℂ) * ((outerR (u e.1 k) (v e.1 k) (η e.1).1 (η e.1).2 : ℝ) : ℂ) := by
            rw [← Finset.prod_attach F]
            change ∏ e : {e // e ∈ F}, _ = _
            refine Finset.prod_congr rfl fun e _ => ?_
            rw [ite_eq_left e.2, hD_svd e.1]
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum,
              Complex.ofReal_mul]
          rw [h1]
          exact Fintype.prod_sum
            (fun (e : {e // e ∈ F}) (k : H) =>
              ((σ e.1 k : ℝ) : ℂ) * ((outerR (u e.1 k) (v e.1 k) (η e.1).1 (η e.1).2 : ℝ) : ℂ))
        rw [hF_prod, Finset.sum_mul]
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [Finset.prod_mul_distrib, mul_assoc]
        congr 1
        symm
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : E => e ∈ F), hL, hR]
        congr 1
        · rw [← Finset.prod_attach F]
          change ∏ e : {e // e ∈ F}, _ = _
          refine Finset.prod_congr rfl fun e _ => by
            simp only [uOf, vOf, e.2, ↓reduceDIte]
        · refine Finset.prod_congr rfl fun e he => by
            have hne : e ∉ F := (Finset.mem_sdiff.mp he).2
            simp only [uOf, vOf, hne, ↓reduceDIte, ↓reduceIte]
      simp_rw [hprod_η, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun κ _ => ?_
      refine Finset.sum_congr rfl fun η _ => by ring
    rw [hstep1]
    simp_rw [contractNet_outerR]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    have hsplit : ∏ w : Fin N, evalTensor (T' w) (legVec src dst (uOf κ) (vOf κ) w) =
        (∏ w ∈ Finset.univ \ touched src dst F, allQVal (T' w) q) *
        (∏ w ∈ touched src dst F, evalTensor (T' w) (legVec src dst (uOf κ) (vOf κ) w)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun w : Fin N => w ∈ touched src dst F),
        mul_comm]
      have h1 : Finset.univ.filter (fun w : Fin N => w ∈ touched src dst F) = touched src dst F := by
        ext w; simp
      have h2 : Finset.univ.filter (fun w : Fin N => w ∉ touched src dst F) =
          Finset.univ \ touched src dst F := by
        ext w; simp
      rw [h1, h2]
      congr 1
      refine Finset.prod_congr rfl fun w hw => ?_
      have hnot : w ∉ touched src dst F := (Finset.mem_sdiff.mp hw).2
      unfold allQVal
      congr 1
      funext p
      have hpe : p.1.1 ∉ F := not_mem_of_not_mem_touched src dst hnot p
      cases hb : p.1.2 <;> simp [legVec, uOf, vOf, hpe, hb]
    rw [hsplit]
    ring
  have hmask_untouched :
      ∏ w ∈ Finset.univ \ touched src dst F,
        allQVal (maskTensor src dst (touched src dst F) T q w) q = 1 := by
    refine Finset.prod_eq_one fun w hw => ?_
    have hnot : w ∉ touched src dst F := (Finset.mem_sdiff.mp hw).2
    simp only [maskTensor, hnot, ↓reduceIte]
    exact allQVal_prodQ_eq_one hq
  have htf_eq : touchedFactor src dst T q D F =
      ∑ κ : {e // e ∈ F} → H,
        (∏ e : {e // e ∈ F}, ((σ e.1 (κ e) : ℝ) : ℂ)) *
          ∏ w ∈ touched src dst F, evalTensor (T w) (legVec src dst (uOf κ) (vOf κ) w) := by
    unfold touchedFactor
    rw [hexpand, hmask_untouched, one_mul]
    refine Finset.sum_congr rfl fun κ _ => ?_
    apply congrArg ((∏ e : {e // e ∈ F}, ((σ e.1 (κ e) : ℝ) : ℂ)) * ·)
    refine Finset.prod_congr rfl fun w hw => by simp [maskTensor, hw]
  refine ⟨by rw [hexpand T, htf_eq], ?_⟩
  rw [htf_eq]
  have hq_norm : vecNormR q = 1 := by unfold vecNormR; rw [hq, Real.sqrt_one]
  have hterm_le : ∀ κ : {e // e ∈ F} → H,
      ‖(∏ e : {e // e ∈ F}, ((σ e.1 (κ e) : ℝ) : ℂ)) *
        ∏ w ∈ touched src dst F, evalTensor (T w) (legVec src dst (uOf κ) (vOf κ) w)‖ ≤
      (∏ e : {e // e ∈ F}, σ e.1 (κ e)) * (∏ w ∈ touched src dst F, vecNormC (T w)) := by
    intro κ
    rw [norm_mul, norm_prod, norm_prod]
    have hσ_norm : ∏ e : {e // e ∈ F}, ‖((σ e.1 (κ e) : ℝ) : ℂ)‖ =
        ∏ e : {e // e ∈ F}, σ e.1 (κ e) := by
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hσ_nn e.1 (κ e))]
    rw [hσ_norm]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun e _ => hσ_nn e.1 (κ e))
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => ?_
    have hev := norm_evalTensor_le (T w) (legVec src dst (uOf κ) (vOf κ) w)
    have hleg_le : ∏ p : Inc src dst w, vecNormR (legVec src dst (uOf κ) (vOf κ) w p) ≤ 1 := by
      calc ∏ p : Inc src dst w, vecNormR (legVec src dst (uOf κ) (vOf κ) w p)
          ≤ ∏ _p : Inc src dst w, (1 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ => vecNormR_nonneg _) fun p _ => ?_
            cases hb : p.1.2 <;> simp only [legVec, hb, Bool.false_eq_true, ↓reduceIte, uOf, vOf]
            · split_ifs with hm
              · exact hu_norm p.1.1 _
              · exact hq_norm.le
            · split_ifs with hm
              · exact hv_norm p.1.1 _
              · exact hq_norm.le
        _ = 1 := by simp
    calc ‖evalTensor (T w) (legVec src dst (uOf κ) (vOf κ) w)‖
        ≤ vecNormC (T w) * ∏ p : Inc src dst w, vecNormR (legVec src dst (uOf κ) (vOf κ) w p) := hev
      _ ≤ vecNormC (T w) * 1 := mul_le_mul_of_nonneg_left hleg_le (vecNormC_nonneg _)
      _ = vecNormC (T w) := mul_one _
  calc ‖∑ κ : {e // e ∈ F} → H,
          (∏ e : {e // e ∈ F}, ((σ e.1 (κ e) : ℝ) : ℂ)) *
            ∏ w ∈ touched src dst F, evalTensor (T w) (legVec src dst (uOf κ) (vOf κ) w)‖
      ≤ ∑ κ : {e // e ∈ F} → H,
          ‖(∏ e : {e // e ∈ F}, ((σ e.1 (κ e) : ℝ) : ℂ)) *
            ∏ w ∈ touched src dst F, evalTensor (T w) (legVec src dst (uOf κ) (vOf κ) w)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ κ : {e // e ∈ F} → H,
          (∏ e : {e // e ∈ F}, σ e.1 (κ e)) * (∏ w ∈ touched src dst F, vecNormC (T w)) :=
        Finset.sum_le_sum fun κ _ => hterm_le κ
    _ = (∑ κ : {e // e ∈ F} → H, ∏ e : {e // e ∈ F}, σ e.1 (κ e)) *
          (∏ w ∈ touched src dst F, vecNormC (T w)) := (Finset.sum_mul _ _ _).symm
    _ = (∏ e : {e // e ∈ F}, ∑ k : H, σ e.1 k) *
          (∏ w ∈ touched src dst F, vecNormC (T w)) := by
        rw [← Fintype.prod_sum (fun (e : {e // e ∈ F}) (k : H) => σ e.1 k)]
    _ = (∏ w ∈ touched src dst F, vecNormC (T w)) * (∏ e ∈ F, traceNormR (D e)) := by
        rw [mul_comm]
        congr 1
        rw [← Finset.prod_attach F]
        change ∏ e : {e // e ∈ F}, ∑ k : H, σ e.1 k = ∏ e : {e // e ∈ F}, traceNormR (D e.1)
        exact Finset.prod_congr rfl fun e _ => hσ_sum e.1

/-- **Core Local-Contraction Bound (Section 6.1)**:
    `‖contractSubset T q D F‖ ≤ (∏ v ∉ touched F, ‖allQVal (T v) q‖) *
    (∏ v ∈ touched F, vecNormC (T v)) * (∏ e ∈ F, traceNormR (D e))`. -/
theorem norm_contractSubset_le {N : ℕ} {E H : Type*} [Fintype E] [DecidableEq E]
    [Fintype H] [DecidableEq H]
    (src dst : E → Fin N)
    (T : ∀ v : Fin N, (Inc src dst v → H) → ℂ)
    (q : H → ℝ) (hq : vecNormSqR q = 1)
    (D : E → Matrix H H ℝ) (F : Finset E) :
    ‖contractSubset src dst T q D F‖ ≤
      (∏ v ∈ Finset.univ \ touched src dst F, ‖allQVal (T v) q‖) *
      (∏ v ∈ touched src dst F, vecNormC (T v)) *
      (∏ e ∈ F, traceNormR (D e)) := by
  obtain ⟨hfac, hbound⟩ := contractSubset_factor_untouched src dst T q hq D F
  rw [hfac, norm_mul, norm_prod, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- Uniform-constant version of `norm_contractSubset_le` with `vecNormC (T v) ≤ C₁`. -/
theorem norm_contractSubset_le_uniform {N : ℕ} {E H : Type*} [Fintype E] [DecidableEq E]
    [Fintype H] [DecidableEq H]
    (src dst : E → Fin N)
    (T : ∀ v : Fin N, (Inc src dst v → H) → ℂ)
    (q : H → ℝ) (hq : vecNormSqR q = 1)
    (D : E → Matrix H H ℝ) (F : Finset E)
    {C₁ : ℝ} (hC₁ : ∀ v : Fin N, vecNormC (T v) ≤ C₁) :
    ‖contractSubset src dst T q D F‖ ≤
      (∏ v ∈ Finset.univ \ touched src dst F, ‖allQVal (T v) q‖) *
      C₁ ^ (touched src dst F).card *
      (∏ e ∈ F, traceNormR (D e)) := by
  have h := norm_contractSubset_le src dst T q hq D F
  refine le_trans h ?_
  have hprod_le : ∏ v ∈ touched src dst F, vecNormC (T v) ≤ C₁ ^ (touched src dst F).card := by
    calc ∏ v ∈ touched src dst F, vecNormC (T v)
        ≤ ∏ _v ∈ touched src dst F, C₁ :=
          Finset.prod_le_prod₀ (fun _ _ => vecNormC_nonneg _) fun v _ => hC₁ v
      _ = C₁ ^ (touched src dst F).card := by simp
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    (Finset.prod_nonneg fun _ _ => traceNormR_nonneg _)

/-- Vanishing when any untouched vertex has `allQVal (T v) q = 0`. -/
lemma contractSubset_eq_zero_of_untouched_allQVal_zero {N : ℕ} {E H : Type*}
    [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
    (src dst : E → Fin N)
    (T : ∀ v : Fin N, (Inc src dst v → H) → ℂ)
    (q : H → ℝ) (hq : vecNormSqR q = 1)
    (D : E → Matrix H H ℝ) (F : Finset E)
    {v : Fin N} (hv : v ∉ touched src dst F) (h0 : allQVal (T v) q = 0) :
    contractSubset src dst T q D F = 0 := by
  obtain ⟨hfac, _⟩ := contractSubset_factor_untouched src dst T q hq D F
  rw [hfac]
  have hprod0 : ∏ w ∈ Finset.univ \ touched src dst F, allQVal (T w) q = 0 :=
    Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩) h0
  rw [hprod0, zero_mul]

/-! ## Section 3: Pauli-String Trace Bounds & Filter Rank-One Approximation (Section 6.2) -/

/-! ### Combinatorial, Exponential & Operator-Norm Limit Helpers -/

lemma sum_pow_card_eq_one_add_pow' {E : Type*} [Fintype E] [DecidableEq E] (x : ℝ) :
    ∑ F : Finset E, x ^ F.card = (1 + x) ^ Fintype.card E := by
  have h1 : (1 + x) ^ Fintype.card E = ∏ _e : E, (x + 1) := by simp [add_comm]
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun F _ => by simp

lemma sum_erase_empty_pow_card {E : Type*} [Fintype E] [DecidableEq E] (x : ℝ) :
    ∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅, x ^ F.card =
      (1 + x) ^ Fintype.card E - 1 := by
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Finset E))
    (fun F : Finset E => x ^ F.card) (Finset.mem_univ (∅ : Finset E))
  rw [sum_pow_card_eq_one_add_pow'] at hsplit
  simp only [Finset.card_empty, pow_zero] at hsplit
  linarith

lemma norm_prod_sub_one_le {N : ℕ} (z : Fin N → ℂ) {ε : ℝ} (_hε : 0 ≤ ε)
    (hz : ∀ v : Fin N, ‖z v - 1‖ ≤ ε) :
    ‖(∏ v : Fin N, z v) - 1‖ ≤ (1 + ε) ^ N - 1 := by
  have hexp : ∏ v : Fin N, z v = ∑ S : Finset (Fin N), ∏ v ∈ S, (z v - 1) := by
    have h1 : ∏ v : Fin N, z v = ∏ v : Fin N, ((z v - 1) + 1) :=
      Finset.prod_congr rfl fun v _ => by ring
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => by simp
  have hsub : (∏ v : Fin N, z v) - 1 =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅, ∏ v ∈ S, (z v - 1) := by
    rw [hexp, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin N)))]
    simp
  rw [hsub]
  calc ‖∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅, ∏ v ∈ S, (z v - 1)‖
      ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅, ‖∏ v ∈ S, (z v - 1)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅, ε ^ S.card := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [norm_prod]
        calc ∏ v ∈ S, ‖z v - 1‖ ≤ ∏ _v ∈ S, ε :=
              Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => hz v
          _ = ε ^ S.card := by simp
    _ = (1 + ε) ^ N - 1 := by
        rw [sum_erase_empty_pow_card, Fintype.card_fin]

lemma one_add_pow_le_inv_one_sub {m : ℕ} {u : ℝ} (hu : 0 ≤ u) (hmu : (m : ℝ) * u < 1) :
    (1 + u) ^ m ≤ (1 - (m : ℝ) * u)⁻¹ := by
  have h1 : (1 + u) ^ m ≤ Real.exp ((m : ℝ) * u) := by
    calc (1 + u) ^ m ≤ (Real.exp u) ^ m :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp u]) m
      _ = Real.exp ((m : ℝ) * u) := by rw [← Real.exp_nat_mul]
  have h2 : 1 - (m : ℝ) * u ≤ Real.exp (-((m : ℝ) * u)) := by
    linarith [Real.add_one_le_exp (-((m : ℝ) * u))]
  have hpos : 0 < 1 - (m : ℝ) * u := by linarith
  have h3 : Real.exp ((m : ℝ) * u) ≤ (1 - (m : ℝ) * u)⁻¹ := by
    rw [Real.exp_neg] at h2
    have hinv := inv_anti₀ hpos h2
    rwa [inv_inv] at hinv
  exact le_trans h1 h3

lemma one_add_pow_sub_one_le {m : ℕ} {u : ℝ} (hu : 0 ≤ u) (hmu : (m : ℝ) * u ≤ 1 / 2) :
    (1 + u) ^ m - 1 ≤ 2 * (m : ℝ) * u := by
  have hinv := one_add_pow_le_inv_one_sub hu (by linarith)
  set y := (m : ℝ) * u
  have hy0 : 0 ≤ y := mul_nonneg (Nat.cast_nonneg m) hu
  have hpos : 0 < 1 - y := by linarith
  have hbound : (1 - y)⁻¹ - 1 ≤ 2 * y := by
    have hmul : (1 - y) * ((1 - y)⁻¹ - 1) ≤ (1 - y) * (2 * y) := by
      rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one]
      nlinarith
    exact le_of_mul_le_mul_left hmul hpos
  linarith

lemma one_add_pow_sub_one_sub_mul_le {m : ℕ} {u : ℝ} (hu : 0 ≤ u) (hmu : (m : ℝ) * u ≤ 1 / 2) :
    (1 + u) ^ m - 1 - (m : ℝ) * u ≤ 2 * ((m : ℝ) * u) ^ 2 := by
  have hinv := one_add_pow_le_inv_one_sub hu (by linarith)
  set y := (m : ℝ) * u
  have hy0 : 0 ≤ y := mul_nonneg (Nat.cast_nonneg m) hu
  have hpos : 0 < 1 - y := by linarith
  have hbound : (1 - y)⁻¹ - 1 - y ≤ 2 * y ^ 2 := by
    have hmul : (1 - y) * ((1 - y)⁻¹ - 1 - y) ≤ (1 - y) * (2 * y ^ 2) := by
      rw [mul_sub, mul_sub, mul_inv_cancel₀ hpos.ne', mul_one]
      nlinarith [sq_nonneg y]
    exact le_of_mul_le_mul_left hmul hpos
  linarith

lemma sum_card_ge_two_pow_sub_one_le {E : Type*} [Fintype E] [DecidableEq E]
    {A δ₀ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ₀)
    (hsmall : (Fintype.card E : ℝ) * (A * δ₀) ≤ 1 / 2) :
    ∑ F ∈ (Finset.univ : Finset (Finset E)).filter (fun F => 2 ≤ F.card),
      A ^ F.card * δ₀ ^ (F.card - 1) ≤
      2 * (Fintype.card E : ℝ) ^ 2 * A ^ 2 * δ₀ := by
  set m := Fintype.card E
  by_cases hδ0 : δ₀ = 0
  · subst hδ0
    have hz : ∑ F ∈ (Finset.univ : Finset (Finset E)).filter (fun F => 2 ≤ F.card),
        A ^ F.card * (0 : ℝ) ^ (F.card - 1) = 0 := by
      refine Finset.sum_eq_zero fun F hF => ?_
      have hc : 2 ≤ F.card := (Finset.mem_filter.mp hF).2
      have hne : F.card - 1 ≠ 0 := by omega
      rw [zero_pow hne, mul_zero]
    rw [hz]; simp
  · have hδ_pos : 0 < δ₀ := lt_of_le_of_ne hδ (Ne.symm hδ0)
    have hmul_eq : δ₀ * ∑ F ∈ (Finset.univ : Finset (Finset E)).filter (fun F => 2 ≤ F.card),
        A ^ F.card * δ₀ ^ (F.card - 1) =
        ∑ F ∈ (Finset.univ : Finset (Finset E)).filter (fun F => 2 ≤ F.card),
          (A * δ₀) ^ F.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun F hF => ?_
      have hc : 2 ≤ F.card := (Finset.mem_filter.mp hF).2
      rw [mul_pow, mul_left_comm, ← pow_succ']
      congr 2; omega
    have hsplit : ∑ F : Finset E, (A * δ₀) ^ F.card =
        1 + (m : ℝ) * (A * δ₀) +
        ∑ F ∈ (Finset.univ : Finset (Finset E)).filter (fun F => 2 ≤ F.card),
          (A * δ₀) ^ F.card := by
      have hpart : (Finset.univ : Finset (Finset E)) =
          {∅} ∪ (Finset.univ.filter fun F : Finset E => F.card = 1) ∪
            (Finset.univ.filter fun F : Finset E => 2 ≤ F.card) := by
        ext F
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
          true_and, true_iff]
        by_cases h0 : F.card = 0
        · exact Or.inl (Or.inl (Finset.card_eq_zero.mp h0))
        · by_cases h1 : F.card = 1
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (by omega)
      have hd1 : Disjoint ({∅} : Finset (Finset E))
          (Finset.univ.filter fun F : Finset E => F.card = 1) := by
        rw [Finset.disjoint_left]
        intro F h1 h2
        rw [Finset.mem_singleton] at h1
        subst h1
        have := (Finset.mem_filter.mp h2).2
        simp at this
      have hd2 : Disjoint ({∅} ∪ Finset.univ.filter fun F : Finset E => F.card = 1)
          (Finset.univ.filter fun F : Finset E => 2 ≤ F.card) := by
        rw [Finset.disjoint_left]
        intro F h1 h2
        have hc2 := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h0 | h1'
        · rw [Finset.mem_singleton] at h0; subst h0; simp at hc2
        · have := (Finset.mem_filter.mp h1').2; omega
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
      simp only [Finset.card_empty, pow_zero]
      have hcard1 : ∑ F ∈ Finset.univ.filter (fun F : Finset E => F.card = 1),
          (A * δ₀) ^ F.card = (m : ℝ) * (A * δ₀) := by
        have hbij : (Finset.univ.filter (fun F : Finset E => F.card = 1)) =
            Finset.univ.image (fun e : E => ({e} : Finset E)) := by
          ext F
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.card_eq_one]
          constructor
          · rintro ⟨e, rfl⟩; exact ⟨e, rfl⟩
          · rintro ⟨e, rfl⟩; exact ⟨e, rfl⟩
        rw [hbij, Finset.sum_image]
        · simp [m]
        · intro e₁ _ e₂ _ heq; exact Finset.singleton_injective heq
      rw [hcard1]
    rw [sum_pow_card_eq_one_add_pow'] at hsplit
    have hsub_le := one_add_pow_sub_one_sub_mul_le (mul_nonneg hA hδ) hsmall
    have hmul_le : δ₀ * ∑ F ∈ (Finset.univ : Finset (Finset E)).filter (fun F => 2 ≤ F.card),
        A ^ F.card * δ₀ ^ (F.card - 1) ≤ δ₀ * (2 * (m : ℝ) ^ 2 * A ^ 2 * δ₀) := by
      rw [hmul_eq]
      have : (∑ F ∈ (Finset.univ : Finset (Finset E)).filter (fun F => 2 ≤ F.card),
          (A * δ₀) ^ F.card) = (1 + A * δ₀) ^ m - 1 - (m : ℝ) * (A * δ₀) := by linarith
      rw [this]
      calc (1 + A * δ₀) ^ m - 1 - (m : ℝ) * (A * δ₀)
          ≤ 2 * ((m : ℝ) * (A * δ₀)) ^ 2 := hsub_le
        _ = δ₀ * (2 * (m : ℝ) ^ 2 * A ^ 2 * δ₀) := by ring
    exact le_of_mul_le_mul_left hmul_le hδ_pos

lemma card_pauliStr_supported {N : ℕ} (S : Finset (Fin N)) :
    ((Finset.univ : Finset (Fin N → Fin 4)).filter (fun P => ∀ v ∉ S, P v = 0)).card =
      4 ^ S.card := by
  let extFn : ({v : Fin N // v ∈ S} → Fin 4) → (Fin N → Fin 4) :=
    fun f v => if hv : v ∈ S then f ⟨v, hv⟩ else 0
  have hbij : (Finset.univ : Finset (Fin N → Fin 4)).filter (fun P => ∀ v ∉ S, P v = 0) =
      Finset.univ.image extFn := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hP
      refine ⟨fun v => P v.1, ?_⟩
      funext v
      dsimp only [extFn]
      split_ifs with hv
      · rfl
      · exact (hP v hv).symm
    · rintro ⟨f, rfl⟩ v hv
      simp [extFn, hv]
  rw [hbij, Finset.card_image_of_injective]
  · simp [Fintype.card_fin]
  · intro f₁ f₂ heq
    funext ⟨v, hv⟩
    have hv' := congr_fun heq v
    simpa [extFn, hv] using hv'

lemma opNormBoundGen_of_forall_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ ε > 0, opNormBoundGen A (M + ε)) :
    opNormBoundGen A M := by
  refine ⟨hM, fun v => ?_⟩
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  by_cases hv : normSqG v = 0
  · rw [hv, mul_zero]
    have h0 := (h 1 (by norm_num)).2 v
    rw [hv, mul_zero] at h0
    linarith
  · have hv_pos : 0 < normSqG v := lt_of_le_of_ne (normSqG_nonneg v) (Ne.symm hv)
    set ε := min 1 (δ / ((2 * M + 1) * normSqG v))
    have hden_pos : 0 < (2 * M + 1) * normSqG v := by positivity
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ hden_pos)
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_le2 : ε ≤ δ / ((2 * M + 1) * normSqG v) := min_le_right _ _
    have hbound := (h ε hε_pos).2 v
    have hsq : (M + ε) ^ 2 ≤ M ^ 2 + (2 * M + 1) * ε := by nlinarith
    have hmul : (2 * M + 1) * ε * normSqG v ≤ δ := by
      have h1 : ε * ((2 * M + 1) * normSqG v) ≤ δ := (le_div_iff₀ hden_pos).mp hε_le2
      linarith
    calc normSqG (A *ᵥ v) ≤ (M + ε) ^ 2 * normSqG v := hbound
      _ ≤ (M ^ 2 + (2 * M + 1) * ε) * normSqG v :=
          mul_le_mul_of_nonneg_right hsq hv_pos.le
      _ = M ^ 2 * normSqG v + (2 * M + 1) * ε * normSqG v := by ring
      _ ≤ M ^ 2 * normSqG v + δ := by linarith

/-! ### Pauli-String Decomposition of `partialTraceRight` -/

lemma partialTraceRight_kron {ι α : Type*} [Fintype α]
    (M : Matrix ι ι ℂ) (B : Matrix α α ℂ) :
    partialTraceRight (M ⊗ₖ B) = B.trace • M := by
  ext i j
  simp only [partialTraceRight, ptraceR, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => mul_comm _ _

lemma pauliBlock_trace {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ) (P : Fin N → Fin 4) :
    (pauliBlock A P).trace =
      (2 ^ N : ℂ)⁻¹ * ((pauliStr N P ⊗ₖ (1 : Matrix α α ℂ)) * A).trace := by
  unfold pauliBlock
  rw [Matrix.trace_smul, smul_eq_mul, partialTraceLeft_trace]

lemma partialTraceRight_pauli_decomp {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ) :
    partialTraceRight A =
      ∑ P : Fin N → Fin 4,
        ((2 ^ N : ℂ)⁻¹ * ((pauliStr N P ⊗ₖ (1 : Matrix α α ℂ)) * A).trace) • pauliStr N P := by
  conv_lhs => rw [pauliBlock_decomp A]
  have hsum : ∀ (s : Finset (Fin N → Fin 4)) (f : (Fin N → Fin 4) → Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ),
      partialTraceRight (∑ P ∈ s, f P) = ∑ P ∈ s, partialTraceRight (f P) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => ext i j; simp [partialTraceRight, ptraceR]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, partialTraceRight_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [partialTraceRight_kron, pauliBlock_trace]

/-! ### Normalized Scalar Contraction Bound (Section 6.2 & 6.4) -/

/-- **Normalized Scalar Contraction Bound**:
    If `allQVal (Tnorm v) q = 1` and `vecNormC (Tnorm v) ≤ C_n` for all `v`, and
    `traceNormR (D e) ≤ δ₀` for all `e`, then
    `‖contractNet Tnorm (fun e => outerR q q + D e) - 1‖ ≤ (1 + (max 1 C_n)^2 * δ₀)^|E| - 1`. -/
theorem normalized_scalar_contraction_bound {N : ℕ} {E H : Type*}
    [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
    (src dst : E → Fin N)
    (Tnorm : ∀ v : Fin N, (Inc src dst v → H) → ℂ)
    (q : H → ℝ) (hq : vecNormSqR q = 1)
    (D : E → Matrix H H ℝ)
    {C_n δ₀ : ℝ} (_hδ₀ : 0 ≤ δ₀)
    (hD : ∀ e : E, traceNormR (D e) ≤ δ₀)
    (h1 : ∀ v : Fin N, allQVal (Tnorm v) q = 1)
    (hC : ∀ v : Fin N, vecNormC (Tnorm v) ≤ C_n) :
    ‖contractNet src dst Tnorm (fun e => outerR q q + D e) - 1‖ ≤
      (1 + (max 1 C_n) ^ 2 * δ₀) ^ Fintype.card E - 1 := by
  set C' := max 1 C_n
  have hC'1 : 1 ≤ C' := le_max_left 1 C_n
  have hC'_le : ∀ v : Fin N, vecNormC (Tnorm v) ≤ C' := fun v => le_trans (hC v) (le_max_right 1 C_n)
  rw [contractNet_subset_expansion]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset E)), contractSubset_empty]
  have hprod1 : ∏ v : Fin N, allQVal (Tnorm v) q = 1 :=
    Finset.prod_eq_one fun v _ => h1 v
  rw [hprod1, add_sub_cancel_left]
  calc ‖∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅, contractSubset src dst Tnorm q D F‖
      ≤ ∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅, ‖contractSubset src dst Tnorm q D F‖ :=
        norm_sum_le _ _
    _ ≤ ∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅, (C' ^ 2 * δ₀) ^ F.card := by
        refine Finset.sum_le_sum fun F _ => ?_
        have hsub := norm_contractSubset_le_uniform src dst Tnorm q hq D F hC'_le
        have hunt : ∏ v ∈ Finset.univ \ touched src dst F, ‖allQVal (Tnorm v) q‖ = 1 :=
          Finset.prod_eq_one fun v _ => by rw [h1 v, norm_one]
        have hCpow : C' ^ (touched src dst F).card ≤ (C' ^ 2) ^ F.card := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ hC'1 (card_touched_le src dst F)
        have hDprod : ∏ e ∈ F, traceNormR (D e) ≤ δ₀ ^ F.card := by
          calc ∏ e ∈ F, traceNormR (D e) ≤ ∏ _e ∈ F, δ₀ :=
                Finset.prod_le_prod₀ (fun _ _ => traceNormR_nonneg _) fun e _ => hD e
            _ = δ₀ ^ F.card := by simp
        rw [hunt, one_mul] at hsub
        calc ‖contractSubset src dst Tnorm q D F‖
            ≤ C' ^ (touched src dst F).card * ∏ e ∈ F, traceNormR (D e) := hsub
          _ ≤ (C' ^ 2) ^ F.card * δ₀ ^ F.card :=
              mul_le_mul hCpow hDprod (Finset.prod_nonneg fun _ _ => traceNormR_nonneg _) (by positivity)
          _ = (C' ^ 2 * δ₀) ^ F.card := (mul_pow _ _ _).symm
    _ = (1 + C' ^ 2 * δ₀) ^ Fintype.card E - 1 := sum_erase_empty_pow_card _

/-! ### Section 6.2 — `eq:first-log`: Trace & Partial-Trace Bounds -/

/-- **Partial-Trace & Trace Bounds (Section 6.2, `eq:first-log`, with optional Trotter error `η₁ ≥ 0`)**:
    Given `A` whose Pauli traces `Tr((P ⊗ 1) A)` agree with `contractNet (T1 · (P ·)) (qqᵀ + D1)`
    to within `η₁ ≥ 0`, with `‖allQVal (T1 v 0) q1 - 2‖ ≤ 2 * ε_loc`, `allQVal (T1 v p) q1 = 0`
    for `p ≠ 0`, `vecNormC (T1 v p) ≤ C₁`, and `traceNormR (D1 e) ≤ δ₀`:
    - `‖Tr(A) / 2^N - 1‖ ≤ (1 + ε_loc)^N (1 + C_eff² δ₀)^|E| - 1 + η₁ / 2^N`
    - `|Re Tr(pauliBlock A 0) - 1| ≤ (1 + ε_loc)^N (1 + C_eff² δ₀)^|E| - 1 + η₁ / 2^N`
    - `opNormBoundGen (partialTraceRight A - 1) ((1 + ε_loc)^N (1 + 16 C_eff² δ₀)^|E| - 1 + 2^N η₁)`. -/
theorem partialTraceRight_and_trace_bound {N : ℕ} {α E H : Type*}
    [Fintype α] [DecidableEq α] [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
    (src dst : E → Fin N)
    (A : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ)
    (T1 : ∀ v : Fin N, Fin 4 → (Inc src dst v → H) → ℂ)
    (q1 : H → ℝ) (hq1 : vecNormSqR q1 = 1)
    (D1 : E → Matrix H H ℝ)
    {ε_loc C₁ δ₀ η₁ : ℝ} (hε : 0 ≤ ε_loc) (hδ₀ : 0 ≤ δ₀) (_hη₁ : 0 ≤ η₁)
    (hD1 : ∀ e : E, traceNormR (D1 e) ≤ δ₀)
    (hT1_norm : ∀ (v : Fin N) (p : Fin 4), vecNormC (T1 v p) ≤ C₁)
    (hT1_q0 : ∀ v : Fin N, ‖allQVal (T1 v 0) q1 - 2‖ ≤ 2 * ε_loc)
    (hT1_qp : ∀ (v : Fin N) (p : Fin 4), p ≠ 0 → allQVal (T1 v p) q1 = 0)
    (htr1 : ∀ P : Fin N → Fin 4,
      ‖((pauliStr N P ⊗ₖ (1 : Matrix α α ℂ)) * A).trace -
        contractNet src dst (fun v => T1 v (P v)) (fun e => outerR q1 q1 + D1 e)‖ ≤ η₁) :
    let C_eff := max 1 (C₁ / 2)
    ‖A.trace / (2 ^ N : ℂ) - 1‖ ≤
      (1 + ε_loc) ^ N * (1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1 + η₁ / (2 ^ N : ℝ) ∧
    |((A.trace).re) / (2 ^ N : ℝ) - 1| ≤
      (1 + ε_loc) ^ N * (1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1 + η₁ / (2 ^ N : ℝ) ∧
    |((pauliBlock A 0).trace).re - 1| ≤
      (1 + ε_loc) ^ N * (1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1 + η₁ / (2 ^ N : ℝ) ∧
    opNormBoundGen (partialTraceRight A - 1)
      ((1 + ε_loc) ^ N * (1 + 16 * C_eff ^ 2 * δ₀) ^ Fintype.card E - 1 + (2 ^ N : ℝ) * η₁) := by
  intro C_eff
  have hCeff1 : 1 ≤ C_eff := le_max_left 1 (C₁ / 2)
  let T1' : ∀ v : Fin N, Fin 4 → (Inc src dst v → H) → ℂ := fun v p => ((2 : ℂ)⁻¹) • T1 v p
  have hT1'_norm : ∀ (v : Fin N) (p : Fin 4), vecNormC (T1' v p) ≤ C_eff := fun v p => by
    dsimp only [T1']
    rw [vecNormC_smul, norm_inv, Complex.norm_ofNat]
    have h1 := hT1_norm v p
    have h2 : (2 : ℝ)⁻¹ * vecNormC (T1 v p) ≤ C₁ / 2 := by linarith
    exact le_trans h2 (le_max_right 1 (C₁ / 2))
  have hT1'_q0_sub : ∀ v : Fin N, ‖allQVal (T1' v 0) q1 - 1‖ ≤ ε_loc := fun v => by
    dsimp only [T1']
    rw [allQVal_smul]
    have hfac : (2 : ℂ)⁻¹ * allQVal (T1 v 0) q1 - 1 = (2 : ℂ)⁻¹ * (allQVal (T1 v 0) q1 - 2) := by
      ring
    rw [hfac, norm_mul, norm_inv, Complex.norm_ofNat]
    linarith [hT1_q0 v]
  have hT1'_q0_norm : ∀ v : Fin N, ‖allQVal (T1' v 0) q1‖ ≤ 1 + ε_loc := fun v => by
    have h := hT1'_q0_sub v
    have htri : ‖allQVal (T1' v 0) q1‖ = ‖(allQVal (T1' v 0) q1 - 1) + 1‖ := by ring_nf
    rw [htri]
    calc ‖(allQVal (T1' v 0) q1 - 1) + 1‖ ≤ ‖allQVal (T1' v 0) q1 - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ ε_loc + 1 := by rw [norm_one]; linarith
      _ = 1 + ε_loc := add_comm _ _
  have hT1'_qp : ∀ (v : Fin N) (p : Fin 4), p ≠ 0 → allQVal (T1' v p) q1 = 0 := fun v p hp => by
    dsimp only [T1']; rw [allQVal_smul, hT1_qp v p hp, mul_zero]
  have hscale : ∀ P : Fin N → Fin 4,
      contractNet src dst (fun v => T1' v (P v)) (fun e => outerR q1 q1 + D1 e) =
        (2 ^ N : ℂ)⁻¹ *
          contractNet src dst (fun v => T1 v (P v)) (fun e => outerR q1 q1 + D1 e) := fun P => by
    dsimp only [T1']
    rw [contractNet_smul_vertex]
    simp
  have happrox' : ∀ P : Fin N → Fin 4,
      ‖(2 ^ N : ℂ)⁻¹ * ((pauliStr N P ⊗ₖ (1 : Matrix α α ℂ)) * A).trace -
        contractNet src dst (fun v => T1' v (P v)) (fun e => outerR q1 q1 + D1 e)‖ ≤
        η₁ / (2 ^ N : ℝ) := fun P => by
    rw [hscale P, ← mul_sub, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (htr1 P) (by positivity)
  -- Per-subset bound for any `(P, F)` with `P` supported on `touched F`:
  have hsub_bound : ∀ (P : Fin N → Fin 4) (F : Finset E),
      ‖contractSubset src dst (fun v => T1' v (P v)) q1 D1 F‖ ≤
        if ∀ v ∉ touched src dst F, P v = 0 then
          (1 + ε_loc) ^ N * (C_eff ^ 2 * δ₀) ^ F.card
        else 0 := by
    intro P F
    by_cases hsupp : ∀ v ∉ touched src dst F, P v = 0
    · rw [ite_eq_left hsupp]
      have hb := norm_contractSubset_le_uniform src dst (fun v => T1' v (P v)) q1 hq1 D1 F
        (fun v => hT1'_norm v (P v))
      have hunt : ∏ v ∈ Finset.univ \ touched src dst F, ‖allQVal (T1' v (P v)) q1‖ ≤
          (1 + ε_loc) ^ N := by
        calc ∏ v ∈ Finset.univ \ touched src dst F, ‖allQVal (T1' v (P v)) q1‖
            ≤ ∏ _v ∈ Finset.univ \ touched src dst F, (1 + ε_loc) := by
              refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v hv => ?_
              rw [hsupp v (Finset.mem_sdiff.mp hv).2]
              exact hT1'_q0_norm v
          _ = (1 + ε_loc) ^ (Finset.univ \ touched src dst F).card := by simp
          _ ≤ (1 + ε_loc) ^ N := by
              refine pow_le_pow_right₀ (by linarith) ?_
              have hle : (Finset.univ \ touched src dst F).card ≤ (Finset.univ : Finset (Fin N)).card :=
                Finset.card_le_card Finset.sdiff_subset
              simpa [Fintype.card_fin] using hle
      have hCpow : C_eff ^ (touched src dst F).card ≤ (C_eff ^ 2) ^ F.card := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hCeff1 (card_touched_le src dst F)
      have hDprod : ∏ e ∈ F, traceNormR (D1 e) ≤ δ₀ ^ F.card := by
        calc ∏ e ∈ F, traceNormR (D1 e) ≤ ∏ _e ∈ F, δ₀ :=
              Finset.prod_le_prod₀ (fun _ _ => traceNormR_nonneg _) fun e _ => hD1 e
          _ = δ₀ ^ F.card := by simp
      calc ‖contractSubset src dst (fun v => T1' v (P v)) q1 D1 F‖
          ≤ (∏ v ∈ Finset.univ \ touched src dst F, ‖allQVal (T1' v (P v)) q1‖) *
              C_eff ^ (touched src dst F).card * ∏ e ∈ F, traceNormR (D1 e) := hb
        _ ≤ (1 + ε_loc) ^ N * (C_eff ^ 2) ^ F.card * δ₀ ^ F.card := by
            refine mul_le_mul (mul_le_mul hunt hCpow (by positivity) (by positivity))
              hDprod (Finset.prod_nonneg fun _ _ => traceNormR_nonneg _) (by positivity)
        _ = (1 + ε_loc) ^ N * (C_eff ^ 2 * δ₀) ^ F.card := by rw [mul_pow, mul_assoc]
    · rw [ite_eq_right hsupp]
      push Not at hsupp
      obtain ⟨v, hv, hPv⟩ := hsupp
      have hz := contractSubset_eq_zero_of_untouched_allQVal_zero src dst
        (fun w => T1' w (P w)) q1 hq1 D1 F hv (hT1'_qp v (P v) hPv)
      rw [hz, norm_zero]
  -- Bound `P = 0`:
  have hP0_net : ‖contractNet src dst (fun v => T1' v 0) (fun e => outerR q1 q1 + D1 e) - 1‖ ≤
      (1 + ε_loc) ^ N * (1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1 := by
    rw [contractNet_subset_expansion,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset E)), contractSubset_empty]
    have hsplit : (∏ v : Fin N, allQVal (T1' v 0) q1) +
        (∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
          contractSubset src dst (fun v => T1' v 0) q1 D1 F) - 1 =
        ((∏ v : Fin N, allQVal (T1' v 0) q1) - 1) +
        ∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
          contractSubset src dst (fun v => T1' v 0) q1 D1 F := by ring
    rw [hsplit]
    have h1 := norm_prod_sub_one_le (fun v => allQVal (T1' v 0) q1) hε hT1'_q0_sub
    have h2 : ‖∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
          contractSubset src dst (fun v => T1' v 0) q1 D1 F‖ ≤
        (1 + ε_loc) ^ N * ((1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1) := by
      calc ‖∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
              contractSubset src dst (fun v => T1' v 0) q1 D1 F‖
          ≤ ∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
              ‖contractSubset src dst (fun v => T1' v 0) q1 D1 F‖ := norm_sum_le _ _
        _ ≤ ∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
              (1 + ε_loc) ^ N * (C_eff ^ 2 * δ₀) ^ F.card := by
            refine Finset.sum_le_sum fun F _ => ?_
            have hb := hsub_bound 0 F
            simpa only [Pi.zero_apply, implies_true, ↓reduceIte] using hb
        _ = (1 + ε_loc) ^ N * ((1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1) := by
            rw [← Finset.mul_sum, sum_erase_empty_pow_card]
    calc ‖((∏ v : Fin N, allQVal (T1' v 0) q1) - 1) +
            ∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
              contractSubset src dst (fun v => T1' v 0) q1 D1 F‖
        ≤ ‖(∏ v : Fin N, allQVal (T1' v 0) q1) - 1‖ +
          ‖∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
            contractSubset src dst (fun v => T1' v 0) q1 D1 F‖ := norm_add_le _ _
      _ ≤ ((1 + ε_loc) ^ N - 1) + (1 + ε_loc) ^ N * ((1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1) :=
          add_le_add h1 h2
      _ = (1 + ε_loc) ^ N * (1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1 := by ring
  have htrA : ‖A.trace / (2 ^ N : ℂ) - 1‖ ≤
      (1 + ε_loc) ^ N * (1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1 + η₁ / (2 ^ N : ℝ) := by
    have h0 := happrox' 0
    rw [pauliStr_zero, Matrix.one_kronecker_one, Matrix.one_mul] at h0
    have hdiv : A.trace / (2 ^ N : ℂ) = (2 ^ N : ℂ)⁻¹ * A.trace := by rw [div_eq_inv_mul]
    rw [hdiv]
    have hsplit : (2 ^ N : ℂ)⁻¹ * A.trace - 1 =
        ((2 ^ N : ℂ)⁻¹ * A.trace -
          contractNet src dst (fun v => T1' v 0) (fun e => outerR q1 q1 + D1 e)) +
        (contractNet src dst (fun v => T1' v 0) (fun e => outerR q1 q1 + D1 e) - 1) := by ring
    rw [hsplit]
    calc ‖((2 ^ N : ℂ)⁻¹ * A.trace -
            contractNet src dst (fun v => T1' v 0) (fun e => outerR q1 q1 + D1 e)) +
          (contractNet src dst (fun v => T1' v 0) (fun e => outerR q1 q1 + D1 e) - 1)‖
        ≤ ‖(2 ^ N : ℂ)⁻¹ * A.trace -
            contractNet src dst (fun v => T1' v 0) (fun e => outerR q1 q1 + D1 e)‖ +
          ‖contractNet src dst (fun v => T1' v 0) (fun e => outerR q1 q1 + D1 e) - 1‖ :=
          norm_add_le _ _
      _ ≤ η₁ / (2 ^ N : ℝ) + ((1 + ε_loc) ^ N * (1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1) :=
          add_le_add h0 hP0_net
      _ = (1 + ε_loc) ^ N * (1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1 + η₁ / (2 ^ N : ℝ) := by ring
  have htrA_re : |((A.trace).re) / (2 ^ N : ℝ) - 1| ≤
      (1 + ε_loc) ^ N * (1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1 + η₁ / (2 ^ N : ℝ) := by
    have hre : ((A.trace / (2 ^ N : ℂ) - 1)).re = ((A.trace).re) / (2 ^ N : ℝ) - 1 := by
      have h2 : (2 ^ N : ℂ) = ((2 ^ N : ℝ) : ℂ) := by push_cast; rfl
      rw [Complex.sub_re, Complex.one_re, h2, Complex.div_ofReal_re]
    rw [← hre]
    exact le_trans (Complex.abs_re_le_norm _) htrA
  have hblock0 : |((pauliBlock A 0).trace).re - 1| ≤
      (1 + ε_loc) ^ N * (1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1 + η₁ / (2 ^ N : ℝ) := by
    have htr0 : (pauliBlock A 0).trace = A.trace / (2 ^ N : ℂ) := by
      rw [pauliBlock_trace, pauliStr_zero, Matrix.one_kronecker_one, Matrix.one_mul, div_eq_inv_mul]
    rw [htr0]
    have h2 : (2 ^ N : ℂ) = ((2 ^ N : ℝ) : ℂ) := by push_cast; rfl
    rw [h2, Complex.div_ofReal_re]
    exact htrA_re
  -- Bound `opNormBoundGen (partialTraceRight A - 1)` by summing over all `P : Fin N → Fin 4`!
  have hptr_bound : opNormBoundGen (partialTraceRight A - 1)
      ((1 + ε_loc) ^ N * (1 + 16 * C_eff ^ 2 * δ₀) ^ Fintype.card E - 1 + (2 ^ N : ℝ) * η₁) := by
    let coeff : (Fin N → Fin 4) → ℂ := fun P =>
      (2 ^ N : ℂ)⁻¹ * ((pauliStr N P ⊗ₖ (1 : Matrix α α ℂ)) * A).trace
    have hdiff : partialTraceRight A - 1 =
        (coeff 0 - 1) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) +
        ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, coeff P • pauliStr N P := by
      rw [partialTraceRight_pauli_decomp A]
      change (∑ P : Fin N → Fin 4, coeff P • pauliStr N P) - 1 = _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N → Fin 4)), pauliStr_zero,
        sub_smul, one_smul]
      abel
    have hop : opNormBoundGen (partialTraceRight A - 1)
        (‖coeff 0 - 1‖ + ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, ‖coeff P‖) := by
      rw [hdiff]
      refine opNormBoundGen_add ?_ ?_
      · simpa only [mul_one] using opNormBoundGen_smul (coeff 0 - 1) opNormBoundGen_one
      · refine opNormBoundGen_sum _ _ (fun P => ‖coeff P‖) fun P _ => ?_
        simpa only [mul_one] using opNormBoundGen_smul (coeff P) (opNormBoundGen_pauliStr N P)
    refine opNormBoundGen_mono hop ?_
    -- Split `coeff P = (coeff P - net P) + net P`!
    let net : (Fin N → Fin 4) → ℂ := fun P =>
      contractNet src dst (fun v => T1' v (P v)) (fun e => outerR q1 q1 + D1 e)
    have herr_sum : ‖coeff 0 - net 0‖ +
        ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, ‖coeff P - net P‖ ≤
        (2 ^ N : ℝ) * η₁ := by
      rw [Finset.add_sum_erase (Finset.univ : Finset (Fin N → Fin 4))
        (fun P => ‖coeff P - net P‖) (Finset.mem_univ (0 : Fin N → Fin 4))]
      calc ∑ P : Fin N → Fin 4, ‖coeff P - net P‖
          ≤ ∑ _P : Fin N → Fin 4, (η₁ / (2 ^ N : ℝ)) :=
            Finset.sum_le_sum fun P _ => happrox' P
        _ = (4 ^ N : ℝ) * (η₁ / (2 ^ N : ℝ)) := by simp [Fintype.card_fin]
        _ = (2 ^ N : ℝ) * η₁ := by
            have h4 : (4 : ℝ) ^ N = (2 : ℝ) ^ N * (2 : ℝ) ^ N := by
              rw [← mul_pow]; norm_num
            have h2ne : (2 ^ N : ℝ) ≠ 0 := pow_ne_zero N (by norm_num)
            rw [h4]; field_simp [h2ne]
    have hnet_sum : ‖net 0 - 1‖ +
        ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, ‖net P‖ ≤
        (1 + ε_loc) ^ N * (1 + 16 * C_eff ^ 2 * δ₀) ^ Fintype.card E - 1 := by
      have hnet0_split : ‖net 0 - 1‖ ≤ ((1 + ε_loc) ^ N - 1) +
          ∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
            ‖contractSubset src dst (fun v => T1' v 0) q1 D1 F‖ := by
        dsimp only [net]
        simp only [Pi.zero_apply]
        rw [contractNet_subset_expansion,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset E)), contractSubset_empty]
        have hs : (∏ v : Fin N, allQVal (T1' v 0) q1) +
            (∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
              contractSubset src dst (fun v => T1' v 0) q1 D1 F) - 1 =
            ((∏ v : Fin N, allQVal (T1' v 0) q1) - 1) +
            ∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
              contractSubset src dst (fun v => T1' v 0) q1 D1 F := by ring
        rw [hs]
        exact le_trans (norm_add_le _ _)
          (add_le_add (norm_prod_sub_one_le _ hε hT1'_q0_sub) (norm_sum_le _ _))
      have hnetP_split : ∀ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0,
          ‖net P‖ ≤ ∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
            ‖contractSubset src dst (fun v => T1' v (P v)) q1 D1 F‖ := by
        intro P hP
        have hPne : P ≠ 0 := Finset.ne_of_mem_erase hP
        dsimp only [net]
        rw [contractNet_subset_expansion,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset E)), contractSubset_empty]
        have hemp0 : ∏ v : Fin N, allQVal (T1' v (P v)) q1 = 0 := by
          have hex : ∃ v : Fin N, P v ≠ 0 := by
            by_contra hall; push Not at hall; exact hPne (funext hall)
          obtain ⟨v, hv⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ v) (hT1'_qp v (P v) hv)
        rw [hemp0, zero_add]
        exact norm_sum_le _ _
      have hcomb : ‖net 0 - 1‖ +
          ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, ‖net P‖ ≤
          ((1 + ε_loc) ^ N - 1) +
          ∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
            ∑ P : Fin N → Fin 4,
              ‖contractSubset src dst (fun v => T1' v (P v)) q1 D1 F‖ := by
        have hsum_all : (∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
              ‖contractSubset src dst (fun v => T1' v 0) q1 D1 F‖) +
            ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0,
              ∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
                ‖contractSubset src dst (fun v => T1' v (P v)) q1 D1 F‖ =
            ∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
              ∑ P : Fin N → Fin 4,
                ‖contractSubset src dst (fun v => T1' v (P v)) q1 D1 F‖ := by
          rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset E)).erase ∅)]
          exact Finset.add_sum_erase (Finset.univ : Finset (Fin N → Fin 4))
            (fun P => ∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
              ‖contractSubset src dst (fun v => T1' v (P v)) q1 D1 F‖)
            (Finset.mem_univ (0 : Fin N → Fin 4))
        have h2 := Finset.sum_le_sum hnetP_split
        linarith
      have hinner : ∀ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
          ∑ P : Fin N → Fin 4, ‖contractSubset src dst (fun v => T1' v (P v)) q1 D1 F‖ ≤
            (1 + ε_loc) ^ N * (16 * C_eff ^ 2 * δ₀) ^ F.card := by
        intro F _
        calc ∑ P : Fin N → Fin 4, ‖contractSubset src dst (fun v => T1' v (P v)) q1 D1 F‖
            ≤ ∑ P : Fin N → Fin 4,
                if ∀ v ∉ touched src dst F, P v = 0 then
                  (1 + ε_loc) ^ N * (C_eff ^ 2 * δ₀) ^ F.card
                else 0 := Finset.sum_le_sum fun P _ => hsub_bound P F
          _ = ((Finset.univ.filter (fun P : Fin N → Fin 4 =>
                ∀ v ∉ touched src dst F, P v = 0)).card : ℝ) *
                ((1 + ε_loc) ^ N * (C_eff ^ 2 * δ₀) ^ F.card) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ = (4 : ℝ) ^ (touched src dst F).card *
                ((1 + ε_loc) ^ N * (C_eff ^ 2 * δ₀) ^ F.card) := by
              rw [card_pauliStr_supported]; push_cast; rfl
          _ ≤ 16 ^ F.card * ((1 + ε_loc) ^ N * (C_eff ^ 2 * δ₀) ^ F.card) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc (4 : ℝ) ^ (touched src dst F).card
                  ≤ (4 : ℝ) ^ (2 * F.card) := pow_le_pow_right₀ (by norm_num) (card_touched_le src dst F)
                _ = (4 ^ 2 : ℝ) ^ F.card := pow_mul 4 2 F.card
                _ = 16 ^ F.card := by norm_num
          _ = (1 + ε_loc) ^ N * (16 * C_eff ^ 2 * δ₀) ^ F.card := by
              rw [mul_pow, mul_pow]; ring
      calc ‖net 0 - 1‖ + ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, ‖net P‖
          ≤ ((1 + ε_loc) ^ N - 1) +
              ∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
                (1 + ε_loc) ^ N * (16 * C_eff ^ 2 * δ₀) ^ F.card :=
            le_trans hcomb (add_le_add_right (Finset.sum_le_sum hinner) _)
        _ = ((1 + ε_loc) ^ N - 1) +
              (1 + ε_loc) ^ N * ((1 + 16 * C_eff ^ 2 * δ₀) ^ Fintype.card E - 1) := by
            rw [← Finset.mul_sum, sum_erase_empty_pow_card]
        _ = (1 + ε_loc) ^ N * (1 + 16 * C_eff ^ 2 * δ₀) ^ Fintype.card E - 1 := by ring
    have htri0 : ‖coeff 0 - 1‖ ≤ ‖coeff 0 - net 0‖ + ‖net 0 - 1‖ := by
      have h : coeff 0 - 1 = (coeff 0 - net 0) + (net 0 - 1) := by ring
      rw [h]; exact norm_add_le _ _
    have htriP : ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, ‖coeff P‖ ≤
        (∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, ‖coeff P - net P‖) +
        ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, ‖net P‖ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun P _ => ?_
      calc ‖coeff P‖ = ‖(coeff P - net P) + net P‖ := by ring_nf
        _ ≤ ‖coeff P - net P‖ + ‖net P‖ := norm_add_le _ _
    linarith
  exact ⟨htrA, htrA_re, hblock0, hptr_bound⟩

/-! ### Section 6.2 — Two-Insertion Pauli-Block HS Bound & Rank-One Ancilla Approximation -/

private lemma sum_pauliSign1 (p : Fin 4) :
    ∑ q : Fin 4, pauliSign1 p q = if p = 0 then 4 else 0 := by
  have h := pauliSign1_orthog p 0
  have h1 : ∀ q : Fin 4, pauliSign1 0 q = 1 := fun q => by simp [pauliSign1]
  simpa only [h1, mul_one] using h

private lemma abs_pauliSign1 (p q : Fin 4) : |pauliSign1 p q| = 1 := by
  unfold pauliSign1; split_ifs <;> norm_num

private lemma abs_pauliSign {N : ℕ} (P Q : Fin N → Fin 4) : |pauliSign P Q| = 1 := by
  unfold pauliSign
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ => abs_pauliSign1 (P i) (Q i)

private lemma pauliBlock_unit_diag {N : ℕ} (c : (Fin N → Fin 4) → ℝ) :
    let M : Matrix (Fin (2 ^ N) × Unit) (Fin (2 ^ N) × Unit) ℂ :=
      ∑ P : Fin N → Fin 4, pauliStr N P ⊗ₖ Matrix.of (fun (_ _ : Unit) => (c P : ℂ))
    ∀ P : Fin N → Fin 4, pauliBlock M P = Matrix.of (fun (_ _ : Unit) => (c P : ℂ)) := by
  intro M P
  ext a b
  cases a; cases b
  rw [pauliBlock_apply]
  have hM_apply : ∀ (r c' : Fin (2 ^ N)),
      M (c', ()) (r, ()) = ∑ P' : Fin N → Fin 4, pauliStr N P' c' r * (c P' : ℂ) := fun r c' => by
    simp [M, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  have hinner : ∑ r : Fin (2 ^ N), ∑ c' : Fin (2 ^ N), pauliStr N P r c' * M (c', ()) (r, ()) =
      (2 ^ N : ℂ) * (c P : ℂ) := by
    have h1 : ∀ r : Fin (2 ^ N),
        ∑ c' : Fin (2 ^ N), pauliStr N P r c' * M (c', ()) (r, ()) =
        ∑ P' : Fin N → Fin 4,
          (∑ c' : Fin (2 ^ N), pauliStr N P r c' * pauliStr N P' c' r) * (c P' : ℂ) := fun r => by
      simp_rw [hM_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c' _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∑ P' : Fin N → Fin 4,
        ∑ r : Fin (2 ^ N), (∑ c' : Fin (2 ^ N), pauliStr N P r c' * pauliStr N P' c' r) * (c P' : ℂ) =
        ∑ P' : Fin N → Fin 4, (pauliStr N P * pauliStr N P').trace * (c P' : ℂ) := by
      refine Finset.sum_congr rfl fun P' _ => ?_
      rw [← Finset.sum_mul]
      rfl
    rw [h2]
    simp_rw [pauliStr_trace_orthog]
    rw [Finset.sum_eq_single P]
    · simp only [↓reduceIte]
    · intro P' _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ P) hm
  rw [hinner]
  simp only [Matrix.of_apply]
  have h2ne : (2 ^ N : ℂ) ≠ 0 := pow_ne_zero N (by norm_num)
  rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]

/-- **Off-Identity Pauli-Block HS Sum Bound (Section 6.2, with optional Trotter error `η₂ ≥ 0`)**:
    Given Hermitian `A` and two-insertion wire network `(T2, q2, D2)` (on history index `H2`)
    with `‖Tr(A (Q ⊗ 1) A (Q ⊗ 1)) - contractNet (T2 · (Q ·)) (q2 q2ᵀ + D2)‖ ≤ η₂`,
    `‖allQVal (T2 v q_v) q2 - 2‖ ≤ 2 * ε_loc`, `vecNormC (T2 v q_v) ≤ C₁`, `traceNormR (D2 e) ≤ δ₀`:
    1. `∑_{P ≠ 0} hsNorm (pauliBlock A P) ≤ (1 + C₂ √ε_loc)^N (1 + C₂ √δ₀)^|E| - 1 + 4^N √(η₂ / 2^N)`
    2. `|Re Tr(A²) / 2^N - 1| ≤ (1 + ε_loc)^N (1 + C_eff² δ₀)^|E| - 1 + η₂ / 2^N`,
    where `C_eff = max 1 (C₁ / 2)` and `C₂ = max 5 (16 * C_eff)`. -/
theorem pauliBlock_offDiag_hsNorm_sum_bound {N : ℕ} {α E H2 : Type*}
    [Fintype α] [DecidableEq α] [Fintype E] [DecidableEq E] [Fintype H2] [DecidableEq H2]
    (src dst : E → Fin N)
    {A : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hA : A.IsHermitian)
    (T2 : ∀ v : Fin N, Fin 4 → (Inc src dst v → H2) → ℂ)
    (q2 : H2 → ℝ) (hq2 : vecNormSqR q2 = 1)
    (D2 : E → Matrix H2 H2 ℝ)
    {ε_loc C₁ δ₀ η₂ : ℝ} (hε0 : 0 ≤ ε_loc) (hε1 : ε_loc ≤ 1) (hδ₀ : 0 ≤ δ₀) (hη₂ : 0 ≤ η₂)
    (hD2 : ∀ e : E, traceNormR (D2 e) ≤ δ₀)
    (hT2_norm : ∀ (v : Fin N) (q_v : Fin 4), vecNormC (T2 v q_v) ≤ C₁)
    (hT2_q : ∀ (v : Fin N) (q_v : Fin 4), ‖allQVal (T2 v q_v) q2 - 2‖ ≤ 2 * ε_loc)
    (htr2 : ∀ Q : Fin N → Fin 4,
      ‖(A * (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ)) * A *
          (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ))).trace -
        contractNet src dst (fun v => T2 v (Q v)) (fun e => outerR q2 q2 + D2 e)‖ ≤ η₂) :
    let C_eff := max 1 (C₁ / 2)
    let C₂ := max 5 (16 * C_eff)
    ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, hsNorm (pauliBlock A P) ≤
      (1 + C₂ * Real.sqrt ε_loc) ^ N * (1 + C₂ * Real.sqrt δ₀) ^ Fintype.card E - 1 +
        (4 ^ N : ℝ) * Real.sqrt (η₂ / (2 ^ N : ℝ)) ∧
    |((A * A).trace).re / (2 ^ N : ℝ) - 1| ≤
      (1 + ε_loc) ^ N * (1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1 + η₂ / (2 ^ N : ℝ) := by
  intro C_eff C₂
  have hCeff1 : 1 ≤ C_eff := le_max_left 1 (C₁ / 2)
  have hCeff0 : 0 ≤ C_eff := le_trans (by norm_num) hCeff1
  let T2' : ∀ v : Fin N, Fin 4 → (Inc src dst v → H2) → ℂ := fun v q_v => ((2 : ℂ)⁻¹) • T2 v q_v
  have hT2'_norm : ∀ (v : Fin N) (q_v : Fin 4), vecNormC (T2' v q_v) ≤ C_eff := fun v q_v => by
    dsimp only [T2']
    rw [vecNormC_smul, norm_inv, Complex.norm_ofNat]
    have h1 := hT2_norm v q_v
    exact le_trans (by linarith : (2 : ℝ)⁻¹ * vecNormC (T2 v q_v) ≤ C₁ / 2) (le_max_right 1 (C₁ / 2))
  have hT2'_q_sub : ∀ (v : Fin N) (q_v : Fin 4), ‖allQVal (T2' v q_v) q2 - 1‖ ≤ ε_loc := fun v q_v => by
    dsimp only [T2']
    rw [allQVal_smul]
    have hfac : (2 : ℂ)⁻¹ * allQVal (T2 v q_v) q2 - 1 = (2 : ℂ)⁻¹ * (allQVal (T2 v q_v) q2 - 2) := by
      ring
    rw [hfac, norm_mul, norm_inv, Complex.norm_ofNat]
    linarith [hT2_q v q_v]
  have hT2'_q_norm : ∀ (v : Fin N) (q_v : Fin 4), ‖allQVal (T2' v q_v) q2‖ ≤ 1 + ε_loc := fun v q_v => by
    have h := hT2'_q_sub v q_v
    have htri : ‖allQVal (T2' v q_v) q2‖ = ‖(allQVal (T2' v q_v) q2 - 1) + 1‖ := by ring_nf
    rw [htri]
    calc ‖(allQVal (T2' v q_v) q2 - 1) + 1‖ ≤ ‖allQVal (T2' v q_v) q2 - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ ε_loc + 1 := by rw [norm_one]; linarith
      _ = 1 + ε_loc := add_comm _ _
  have hscale : ∀ Q : Fin N → Fin 4,
      contractNet src dst (fun v => T2' v (Q v)) (fun e => outerR q2 q2 + D2 e) =
        (2 ^ N : ℂ)⁻¹ *
          contractNet src dst (fun v => T2 v (Q v)) (fun e => outerR q2 q2 + D2 e) := fun Q => by
    dsimp only [T2']
    rw [contractNet_smul_vertex]
    simp
  have happrox' : ∀ Q : Fin N → Fin 4,
      ‖(A * (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ)) * A *
          (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ))).trace / (2 ^ N : ℂ) -
        contractNet src dst (fun v => T2' v (Q v)) (fun e => outerR q2 q2 + D2 e)‖ ≤
        η₂ / (2 ^ N : ℝ) := fun Q => by
    rw [div_eq_inv_mul, hscale Q, ← mul_sub, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (htr2 Q) (by positivity)
  -- Define subset-resolved averaged coefficients `a P F : ℝ`.
  let a : (Fin N → Fin 4) → Finset E → ℝ := fun P F =>
    (4 ^ N : ℝ)⁻¹ * ∑ Q : Fin N → Fin 4,
      pauliSign P Q * (contractSubset src dst (fun v => T2' v (Q v)) q2 D2 F).re
  -- Step 1: Bound `|a P F|` via `contractSubset_factor_untouched`!
  have ha_bound : ∀ (P : Fin N → Fin 4) (F : Finset E),
      let VF := touched src dst F
      |a P F| ≤ (1 + ε_loc) ^ (N - VF.card) *
        ε_loc ^ ((Finset.univ \ VF).filter (fun i => P i ≠ 0)).card *
        (C_eff ^ 2 * δ₀) ^ F.card := by
    intro P F VF
    -- Write `a P F` as the real part of the complex average.
    let z : ℂ := (((4 ^ N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ Q : Fin N → Fin 4,
      (pauliSign P Q : ℂ) * contractSubset src dst (fun v => T2' v (Q v)) q2 D2 F
    have ha_re : a P F = z.re := by
      dsimp only [a, z]
      rw [Complex.re_ofReal_mul, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun Q _ => by rw [Complex.re_ofReal_mul]
    rw [ha_re]
    refine le_trans (Complex.abs_re_le_norm z) ?_
    -- Split `Q : Fin N → Fin 4` into `Q_in : VF → Fin 4` and `Q_out : (univ \ VF) → Fin 4`!
    let splitQ : (Fin N → Fin 4) ≃ ({v : Fin N // v ∈ VF} → Fin 4) × ({v : Fin N // v ∈ Finset.univ \ VF} → Fin 4) :=
      { toFun := fun Q => (fun v => Q v.1, fun v => Q v.1)
        invFun := fun p v => if hv : v ∈ VF then p.1 ⟨v, hv⟩ else p.2 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
        left_inv := fun Q => by funext v; dsimp only; split_ifs <;> rfl
        right_inv := fun ⟨f, g⟩ => by
          apply Prod.ext
          · funext ⟨v, hv⟩; simp [hv]
          · funext ⟨v, hv⟩; simp [(Finset.mem_sdiff.mp hv).2] }
    let liftIn : ({v : Fin N // v ∈ VF} → Fin 4) → Fin N → Fin 4 :=
      fun f v => if hv : v ∈ VF then f ⟨v, hv⟩ else 0
    let finTerm : ({v : Fin N // v ∈ VF} → Fin 4) → ℂ := fun f =>
      (∏ v : {v : Fin N // v ∈ VF}, (pauliSign1 (P v.1) (f v) : ℂ)) *
        touchedFactor src dst (fun v => T2' v (liftIn f v)) q2 D2 F
    let foutTerm : ({v : Fin N // v ∈ Finset.univ \ VF} → Fin 4) → ℂ := fun g =>
      ∏ v : {v : Fin N // v ∈ Finset.univ \ VF},
        (pauliSign1 (P v.1) (g v) : ℂ) * allQVal (T2' v.1 (g v)) q2
    have hfac_z : z =
        ((((4 ^ VF.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ f : {v : Fin N // v ∈ VF} → Fin 4, finTerm f) *
        (∏ v ∈ Finset.univ \ VF,
          (((4 : ℝ)⁻¹ : ℝ) : ℂ) * ∑ q_v : Fin 4, (pauliSign1 (P v) q_v : ℂ) * allQVal (T2' v q_v) q2) := by
      have hterm : ∀ Q : Fin N → Fin 4,
          (pauliSign P Q : ℂ) * contractSubset src dst (fun v => T2' v (Q v)) q2 D2 F =
          finTerm (splitQ Q).1 * foutTerm (splitQ Q).2 := by
        intro Q
        obtain ⟨hfac, _⟩ := contractSubset_factor_untouched src dst (fun v => T2' v (Q v)) q2 hq2 D2 F
        rw [hfac]
        have htf : touchedFactor src dst (fun v => T2' v (Q v)) q2 D2 F =
            touchedFactor src dst (fun v => T2' v (liftIn (splitQ Q).1 v)) q2 D2 F :=
          touchedFactor_congr src dst q2 D2 F fun v hv => by
            have hv' : v ∈ VF := hv
            simp only [liftIn, splitQ, Equiv.coe_fn_mk, hv', ↓reduceDIte]
        rw [htf]
        have hsign : (pauliSign P Q : ℂ) =
            (∏ v : {v : Fin N // v ∈ VF}, (pauliSign1 (P v.1) (Q v.1) : ℂ)) *
            (∏ v : {v : Fin N // v ∈ Finset.univ \ VF}, (pauliSign1 (P v.1) (Q v.1) : ℂ)) := by
          unfold pauliSign
          rw [Complex.ofReal_prod,
            ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Fin N => v ∈ VF)]
          have h1 : Finset.univ.filter (fun v : Fin N => v ∈ VF) = VF := by ext v; simp
          have h2 : Finset.univ.filter (fun v : Fin N => v ∉ VF) = Finset.univ \ VF := by ext v; simp
          rw [h1, h2, ← Finset.prod_attach VF, ← Finset.prod_attach (Finset.univ \ VF)]
          rfl
        have hunt : ∏ v ∈ Finset.univ \ VF, allQVal (T2' v (Q v)) q2 =
            ∏ v : {v : Fin N // v ∈ Finset.univ \ VF}, allQVal (T2' v.1 (Q v.1)) q2 := by
          rw [← Finset.prod_attach (Finset.univ \ VF)]; rfl
        dsimp only [finTerm, foutTerm, splitQ, Equiv.coe_fn_mk]
        rw [hsign, hunt, Finset.prod_mul_distrib]
        ring
      have hsum_eq : ∑ Q : Fin N → Fin 4,
            (pauliSign P Q : ℂ) * contractSubset src dst (fun v => T2' v (Q v)) q2 D2 F =
          (∑ f : {v : Fin N // v ∈ VF} → Fin 4, finTerm f) *
          (∑ g : {v : Fin N // v ∈ Finset.univ \ VF} → Fin 4, foutTerm g) := by
        simp_rw [hterm]
        have hre : ∑ Q : Fin N → Fin 4, finTerm (splitQ Q).1 * foutTerm (splitQ Q).2 =
            ∑ p : ({v : Fin N // v ∈ VF} → Fin 4) × ({v : Fin N // v ∈ Finset.univ \ VF} → Fin 4),
              finTerm p.1 * foutTerm p.2 :=
          splitQ.sum_comp (fun p => finTerm p.1 * foutTerm p.2)
        rw [hre, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => (Finset.mul_sum Finset.univ foutTerm (finTerm f)).symm
      have hcard_sum : VF.card + (Finset.univ \ VF).card = N := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have hle : VF.card ≤ N := by
          simpa [Fintype.card_fin] using (Finset.card_le_univ VF)
        omega
      have h4split : (((4 ^ N : ℝ)⁻¹ : ℝ) : ℂ) =
          (((4 ^ VF.card : ℝ)⁻¹ : ℝ) : ℂ) * (((4 ^ (Finset.univ \ VF).card : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        conv_lhs => rw [← hcard_sum]
        rw [pow_add, mul_inv]
      have hout_prod : (((4 ^ (Finset.univ \ VF).card : ℝ)⁻¹ : ℝ) : ℂ) *
          (∑ g : {v : Fin N // v ∈ Finset.univ \ VF} → Fin 4, foutTerm g) =
          ∏ v ∈ Finset.univ \ VF,
            (((4 : ℝ)⁻¹ : ℝ) : ℂ) * ∑ q_v : Fin 4, (pauliSign1 (P v) q_v : ℂ) * allQVal (T2' v q_v) q2 := by
        dsimp only [foutTerm]
        rw [← Fintype.prod_sum (fun (v : {v : Fin N // v ∈ Finset.univ \ VF}) (q_v : Fin 4) =>
          (pauliSign1 (P v.1) q_v : ℂ) * allQVal (T2' v.1 q_v) q2)]
        have h4prod : (((4 ^ (Finset.univ \ VF).card : ℝ)⁻¹ : ℝ) : ℂ) =
            ∏ _v ∈ Finset.univ \ VF, (((4 : ℝ)⁻¹ : ℝ) : ℂ) := by
          rw [Finset.prod_const, ← Complex.ofReal_pow, inv_pow]
        rw [h4prod]
        conv_rhs => rw [← Finset.prod_attach (Finset.univ \ VF)]
        conv_lhs => arg 1; rw [← Finset.prod_attach (Finset.univ \ VF)]
        change (∏ _v : {v : Fin N // v ∈ Finset.univ \ VF}, (((4 : ℝ)⁻¹ : ℝ) : ℂ)) * _ =
          ∏ v : {v : Fin N // v ∈ Finset.univ \ VF}, _
        rw [← Finset.prod_mul_distrib]
      dsimp only [z]
      rw [hsum_eq, h4split]
      set sIn := ∑ f : {v : Fin N // v ∈ VF} → Fin 4, finTerm f
      set sOut := ∑ g : {v : Fin N // v ∈ Finset.univ \ VF} → Fin 4, foutTerm g
      calc ((((4 ^ VF.card : ℝ)⁻¹ : ℝ) : ℂ) * (((4 ^ (Finset.univ \ VF).card : ℝ)⁻¹ : ℝ) : ℂ)) *
            (sIn * sOut)
          = ((((4 ^ VF.card : ℝ)⁻¹ : ℝ) : ℂ) * sIn) *
            ((((4 ^ (Finset.univ \ VF).card : ℝ)⁻¹ : ℝ) : ℂ) * sOut) := by ring
        _ = _ := by rw [hout_prod]
    rw [hfac_z, norm_mul, norm_prod]
    -- Bound touched average:
    have htouch_le : ‖(((4 ^ VF.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ f : {v : Fin N // v ∈ VF} → Fin 4, finTerm f‖ ≤
        (C_eff ^ 2 * δ₀) ^ F.card := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsum_le : ‖∑ f : {v : Fin N // v ∈ VF} → Fin 4, finTerm f‖ ≤
          (4 ^ VF.card : ℝ) * (C_eff ^ 2 * δ₀) ^ F.card := by
        calc ‖∑ f : {v : Fin N // v ∈ VF} → Fin 4, finTerm f‖
            ≤ ∑ f : {v : Fin N // v ∈ VF} → Fin 4, ‖finTerm f‖ := norm_sum_le _ _
          _ ≤ ∑ _f : {v : Fin N // v ∈ VF} → Fin 4, (C_eff ^ 2 * δ₀) ^ F.card := by
              refine Finset.sum_le_sum fun f _ => ?_
              dsimp only [finTerm]
              rw [norm_mul, norm_prod]
              have hs1 : ∏ v : {v : Fin N // v ∈ VF}, ‖(pauliSign1 (P v.1) (f v) : ℂ)‖ = 1 :=
                Finset.prod_eq_one fun v _ => by
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_pauliSign1]
              rw [hs1, one_mul]
              have htf := (contractSubset_factor_untouched src dst (fun v => T2' v (liftIn f v))
                q2 hq2 D2 F).2
              have hCprod : ∏ v ∈ VF, vecNormC (T2' v (liftIn f v)) ≤ (C_eff ^ 2) ^ F.card := by
                calc ∏ v ∈ VF, vecNormC (T2' v (liftIn f v))
                    ≤ ∏ _v ∈ VF, C_eff :=
                      Finset.prod_le_prod₀ (fun _ _ => vecNormC_nonneg _) fun v _ => hT2'_norm v _
                  _ = C_eff ^ VF.card := by simp
                  _ ≤ C_eff ^ (2 * F.card) := pow_le_pow_right₀ hCeff1 (card_touched_le src dst F)
                  _ = (C_eff ^ 2) ^ F.card := pow_mul C_eff 2 F.card
              have hDprod : ∏ e ∈ F, traceNormR (D2 e) ≤ δ₀ ^ F.card := by
                calc ∏ e ∈ F, traceNormR (D2 e) ≤ ∏ _e ∈ F, δ₀ :=
                      Finset.prod_le_prod₀ (fun _ _ => traceNormR_nonneg _) fun e _ => hD2 e
                  _ = δ₀ ^ F.card := by simp
              calc ‖touchedFactor src dst (fun v => T2' v (liftIn f v)) q2 D2 F‖
                  ≤ (∏ v ∈ VF, vecNormC (T2' v (liftIn f v))) * ∏ e ∈ F, traceNormR (D2 e) := htf
                _ ≤ (C_eff ^ 2) ^ F.card * δ₀ ^ F.card :=
                    mul_le_mul hCprod hDprod (Finset.prod_nonneg fun _ _ => traceNormR_nonneg _) (by positivity)
                _ = (C_eff ^ 2 * δ₀) ^ F.card := (mul_pow _ _ _).symm
          _ = (4 ^ VF.card : ℝ) * (C_eff ^ 2 * δ₀) ^ F.card := by simp
      calc (4 ^ VF.card : ℝ)⁻¹ * ‖∑ f : {v : Fin N // v ∈ VF} → Fin 4, finTerm f‖
          ≤ (4 ^ VF.card : ℝ)⁻¹ * ((4 ^ VF.card : ℝ) * (C_eff ^ 2 * δ₀) ^ F.card) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (C_eff ^ 2 * δ₀) ^ F.card := by
            have h4ne : (4 ^ VF.card : ℝ) ≠ 0 := pow_ne_zero _ (by norm_num)
            rw [← mul_assoc, inv_mul_cancel₀ h4ne, one_mul]
    -- Bound each untouched site `v ∈ Finset.univ \ VF`:
    have hunt_site : ∀ v ∈ Finset.univ \ VF,
        ‖(((4 : ℝ)⁻¹ : ℝ) : ℂ) * ∑ q_v : Fin 4, (pauliSign1 (P v) q_v : ℂ) * allQVal (T2' v q_v) q2‖ ≤
          (1 + ε_loc) * (if P v ≠ 0 then ε_loc else 1) := by
      intro v _
      have hdecomp : ∑ q_v : Fin 4, (pauliSign1 (P v) q_v : ℂ) * allQVal (T2' v q_v) q2 =
          (∑ q_v : Fin 4, (pauliSign1 (P v) q_v : ℂ)) +
          ∑ q_v : Fin 4, (pauliSign1 (P v) q_v : ℂ) * (allQVal (T2' v q_v) q2 - 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q_v _ => by ring
      have hsign_sum : ∑ q_v : Fin 4, (pauliSign1 (P v) q_v : ℂ) =
          if P v = 0 then (4 : ℂ) else 0 := by
        rw [← Complex.ofReal_sum, sum_pauliSign1]
        split_ifs <;> simp
      have hrem_le : ‖∑ q_v : Fin 4, (pauliSign1 (P v) q_v : ℂ) * (allQVal (T2' v q_v) q2 - 1)‖ ≤
          4 * ε_loc := by
        calc ‖∑ q_v : Fin 4, (pauliSign1 (P v) q_v : ℂ) * (allQVal (T2' v q_v) q2 - 1)‖
            ≤ ∑ q_v : Fin 4, ‖(pauliSign1 (P v) q_v : ℂ) * (allQVal (T2' v q_v) q2 - 1)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _q_v : Fin 4, ε_loc := by
              refine Finset.sum_le_sum fun q_v _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pauliSign1, one_mul]
              exact hT2'_q_sub v q_v
          _ = 4 * ε_loc := by simp
      rw [hdecomp, hsign_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      by_cases hPv : P v = 0
      · simp only [hPv, ↓reduceIte, ne_eq, not_true_eq_false, mul_one]
        calc (4 : ℝ)⁻¹ * ‖(4 : ℂ) + ∑ q_v : Fin 4, (pauliSign1 0 q_v : ℂ) * (allQVal (T2' v q_v) q2 - 1)‖
            ≤ (4 : ℝ)⁻¹ * (‖(4 : ℂ)‖ + ‖∑ q_v : Fin 4, (pauliSign1 0 q_v : ℂ) * (allQVal (T2' v q_v) q2 - 1)‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
          _ ≤ (4 : ℝ)⁻¹ * (4 + 4 * ε_loc) := by
              rw [Complex.norm_ofNat]
              have hrem0 : ‖∑ q_v : Fin 4, (pauliSign1 0 q_v : ℂ) * (allQVal (T2' v q_v) q2 - 1)‖ ≤ 4 * ε_loc := by
                simpa [hPv] using hrem_le
              linarith
          _ = 1 + ε_loc := by ring
      · simp only [hPv, ↓reduceIte, zero_add, ne_eq, not_false_eq_true]
        calc (4 : ℝ)⁻¹ * ‖∑ q_v : Fin 4, (pauliSign1 (P v) q_v : ℂ) * (allQVal (T2' v q_v) q2 - 1)‖
            ≤ (4 : ℝ)⁻¹ * (4 * ε_loc) := mul_le_mul_of_nonneg_left hrem_le (by positivity)
          _ = ε_loc := by ring
          _ ≤ (1 + ε_loc) * ε_loc := by nlinarith
    have hunt_prod : ∏ v ∈ Finset.univ \ VF,
          ‖(((4 : ℝ)⁻¹ : ℝ) : ℂ) * ∑ q_v : Fin 4, (pauliSign1 (P v) q_v : ℂ) * allQVal (T2' v q_v) q2‖ ≤
        (1 + ε_loc) ^ (N - VF.card) * ε_loc ^ ((Finset.univ \ VF).filter (fun i => P i ≠ 0)).card := by
      calc ∏ v ∈ Finset.univ \ VF,
              ‖(((4 : ℝ)⁻¹ : ℝ) : ℂ) * ∑ q_v : Fin 4, (pauliSign1 (P v) q_v : ℂ) * allQVal (T2' v q_v) q2‖
          ≤ ∏ v ∈ Finset.univ \ VF, ((1 + ε_loc) * (if P v ≠ 0 then ε_loc else 1)) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hunt_site
        _ = (1 + ε_loc) ^ (Finset.univ \ VF).card *
              ∏ v ∈ Finset.univ \ VF, (if P v ≠ 0 then ε_loc else 1) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ = (1 + ε_loc) ^ (N - VF.card) *
              ε_loc ^ ((Finset.univ \ VF).filter (fun i => P i ≠ 0)).card := by
            have hc : (Finset.univ \ VF).card = N - VF.card := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            rw [hc, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    calc ‖(((4 ^ VF.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ f : {v : Fin N // v ∈ VF} → Fin 4, finTerm f‖ *
          ∏ v ∈ Finset.univ \ VF,
            ‖(((4 : ℝ)⁻¹ : ℝ) : ℂ) * ∑ q_v : Fin 4, (pauliSign1 (P v) q_v : ℂ) * allQVal (T2' v q_v) q2‖
        ≤ (C_eff ^ 2 * δ₀) ^ F.card *
          ((1 + ε_loc) ^ (N - VF.card) * ε_loc ^ ((Finset.univ \ VF).filter (fun i => P i ≠ 0)).card) :=
          mul_le_mul htouch_le hunt_prod (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = (1 + ε_loc) ^ (N - VF.card) *
            ε_loc ^ ((Finset.univ \ VF).filter (fun i => P i ≠ 0)).card *
            (C_eff ^ 2 * δ₀) ^ F.card := by ring
  -- Step 2: Connect `hsNorm (pauliBlock A P)` to `√(∑ F, |a P F|) + √(η₂ / 2^N)`.
  have hhs_le : ∀ P : Fin N → Fin 4,
      hsNorm (pauliBlock A P) ≤
        Real.sqrt (∑ F : Finset E, |a P F|) + Real.sqrt (η₂ / (2 ^ N : ℝ)) := by
    intro P
    have hsq : hsNormSq (pauliBlock A P) ≤ (∑ F : Finset E, |a P F|) + η₂ / (2 ^ N : ℝ) := by
      rw [pauliBlock_hsNormSq_eq_avg hA P]
      have hnet_sum : (4 ^ N : ℝ)⁻¹ * ∑ Q : Fin N → Fin 4,
            pauliSign P Q * (contractNet src dst (fun v => T2' v (Q v))
              (fun e => outerR q2 q2 + D2 e)).re = ∑ F : Finset E, a P F := by
        dsimp only [a]
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [contractNet_subset_expansion, Complex.re_sum, Finset.mul_sum]
      have hdiff_le : |(4 ^ N : ℝ)⁻¹ * ∑ Q : Fin N → Fin 4,
            pauliSign P Q * ((A * (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ)) * A *
              (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ))).trace / (2 ^ N : ℂ)).re -
          ∑ F : Finset E, a P F| ≤ η₂ / (2 ^ N : ℝ) := by
        rw [← hnet_sum, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 ^ N : ℝ)⁻¹)]
        have hsum_d : |∑ Q : Fin N → Fin 4,
            (pauliSign P Q * ((A * (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ)) * A *
              (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ))).trace / (2 ^ N : ℂ)).re -
            pauliSign P Q * (contractNet src dst (fun v => T2' v (Q v))
              (fun e => outerR q2 q2 + D2 e)).re)| ≤ (4 ^ N : ℝ) * (η₂ / (2 ^ N : ℝ)) := by
          calc |∑ Q : Fin N → Fin 4, _|
              ≤ ∑ Q : Fin N → Fin 4, |pauliSign P Q *
                  (((A * (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ)) * A *
                    (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ))).trace / (2 ^ N : ℂ) -
                  contractNet src dst (fun v => T2' v (Q v))
                    (fun e => outerR q2 q2 + D2 e)).re)| := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun Q _ => ?_)
                rw [Complex.sub_re, mul_sub]
            _ ≤ ∑ _Q : Fin N → Fin 4, (η₂ / (2 ^ N : ℝ)) := by
                refine Finset.sum_le_sum fun Q _ => ?_
                rw [abs_mul, abs_pauliSign, one_mul]
                exact le_trans (Complex.abs_re_le_norm _) (happrox' Q)
            _ = (4 ^ N : ℝ) * (η₂ / (2 ^ N : ℝ)) := by simp [Fintype.card_fin]
        calc (4 ^ N : ℝ)⁻¹ * |∑ Q : Fin N → Fin 4, _|
            ≤ (4 ^ N : ℝ)⁻¹ * ((4 ^ N : ℝ) * (η₂ / (2 ^ N : ℝ))) :=
              mul_le_mul_of_nonneg_left hsum_d (by positivity)
          _ = η₂ / (2 ^ N : ℝ) := by
              have h4ne : (4 ^ N : ℝ) ≠ 0 := pow_ne_zero N (by norm_num)
              rw [← mul_assoc, inv_mul_cancel₀ h4ne, one_mul]
      have h1 : ∑ F : Finset E, a P F ≤ ∑ F : Finset E, |a P F| :=
        Finset.sum_le_sum fun F _ => le_abs_self _
      linarith [(abs_le.mp hdiff_le).2]
    unfold hsNorm
    have hnn1 : 0 ≤ ∑ F : Finset E, |a P F| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnn2 : 0 ≤ η₂ / (2 ^ N : ℝ) := by positivity
    have hadd : Real.sqrt ((∑ F : Finset E, |a P F|) + η₂ / (2 ^ N : ℝ)) ≤
        Real.sqrt (∑ F : Finset E, |a P F|) + Real.sqrt (η₂ / (2 ^ N : ℝ)) := by
      have hsq' : (∑ F : Finset E, |a P F|) + η₂ / (2 ^ N : ℝ) ≤
          (Real.sqrt (∑ F : Finset E, |a P F|) + Real.sqrt (η₂ / (2 ^ N : ℝ))) ^ 2 := by
        have r1 : Real.sqrt (∑ F : Finset E, |a P F|) ^ 2 = ∑ F : Finset E, |a P F| := Real.sq_sqrt hnn1
        have r2 : Real.sqrt (η₂ / (2 ^ N : ℝ)) ^ 2 = η₂ / (2 ^ N : ℝ) := Real.sq_sqrt hnn2
        nlinarith [Real.sqrt_nonneg (∑ F : Finset E, |a P F|), Real.sqrt_nonneg (η₂ / (2 ^ N : ℝ))]
      calc Real.sqrt ((∑ F : Finset E, |a P F|) + η₂ / (2 ^ N : ℝ))
          ≤ Real.sqrt ((Real.sqrt (∑ F : Finset E, |a P F|) + Real.sqrt (η₂ / (2 ^ N : ℝ))) ^ 2) :=
            Real.sqrt_le_sqrt hsq'
        _ = Real.sqrt (∑ F : Finset E, |a P F|) + Real.sqrt (η₂ / (2 ^ N : ℝ)) :=
            Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    exact le_trans (Real.sqrt_le_sqrt hsq) hadd
  -- Step 3: Apply `PauliCluster.sum_ne_zero_sqrt_expansion_le_const` via the auxiliary Unit-ancilla matrix!
  let M_aux : Matrix (Fin (2 ^ N) × Unit) (Fin (2 ^ N) × Unit) ℂ :=
    ∑ P : Fin N → Fin 4, pauliStr N P ⊗ₖ
      Matrix.of (fun (_ _ : Unit) => (Real.sqrt (∑ F : Finset E, |a P F|) : ℂ))
  have hM_hsSq : ∀ P : Fin N → Fin 4, hsNormSq (pauliBlock M_aux P) = ∑ F : Finset E, |a P F| := fun P => by
    rw [pauliBlock_unit_diag]
    unfold hsNormSq
    simp only [Fintype.sum_unique, Matrix.of_apply, Complex.normSq_ofReal]
    exact Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hM_hs : ∀ P : Fin N → Fin 4, hsNorm (pauliBlock M_aux P) = Real.sqrt (∑ F : Finset E, |a P F|) := fun P => by
    unfold hsNorm; rw [hM_hsSq P]
  have hcomb := sum_ne_zero_sqrt_expansion_le_const M_aux (fun e => ({src e, dst e} : Finset (Fin N)))
    (fun e => Finset.card_le_two) (fun P F => |a P F|)
    hε0 hε1 (sq_nonneg C_eff) hδ₀
    (fun P => (hM_hsSq P).le)
    (fun P F => by rw [abs_abs]; exact ha_bound P F)
  have hC2_eq : max 5 (16 * Real.sqrt (C_eff ^ 2)) = C₂ := by
    rw [Real.sqrt_sq hCeff0]
  rw [hC2_eq] at hcomb
  have hsum_ne_bound :
      ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, hsNorm (pauliBlock A P) ≤
        (1 + C₂ * Real.sqrt ε_loc) ^ N * (1 + C₂ * Real.sqrt δ₀) ^ Fintype.card E - 1 +
          (4 ^ N : ℝ) * Real.sqrt (η₂ / (2 ^ N : ℝ)) := by
    calc ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, hsNorm (pauliBlock A P)
        ≤ ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0,
            (Real.sqrt (∑ F : Finset E, |a P F|) + Real.sqrt (η₂ / (2 ^ N : ℝ))) :=
          Finset.sum_le_sum fun P _ => hhs_le P
      _ = (∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, hsNorm (pauliBlock M_aux P)) +
            (((Finset.univ : Finset (Fin N → Fin 4)).erase 0).card : ℝ) *
              Real.sqrt (η₂ / (2 ^ N : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1
          exact Finset.sum_congr rfl fun P _ => (hM_hs P).symm
      _ ≤ ((1 + C₂ * Real.sqrt ε_loc) ^ N * (1 + C₂ * Real.sqrt δ₀) ^ Fintype.card E - 1) +
            (4 ^ N : ℝ) * Real.sqrt (η₂ / (2 ^ N : ℝ)) := by
          refine add_le_add hcomb ?_
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          have hle : ((Finset.univ : Finset (Fin N → Fin 4)).erase 0).card ≤
              (Finset.univ : Finset (Fin N → Fin 4)).card := Finset.card_le_card (Finset.erase_subset _ _)
          have hcast : (((Finset.univ : Finset (Fin N → Fin 4)).erase 0).card : ℝ) ≤ (4 ^ N : ℝ) := by
            have h4 : ((Finset.univ : Finset (Fin N → Fin 4)).card : ℝ) = (4 ^ N : ℝ) := by
              simp [Fintype.card_fin]
            rw [← h4]; exact_mod_cast hle
          exact hcast
  -- Step 4: Bound `|Re Tr(A²) / 2^N - 1|` via `Q = 0`!
  have htrAA : |((A * A).trace).re / (2 ^ N : ℝ) - 1| ≤
      (1 + ε_loc) ^ N * (1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1 + η₂ / (2 ^ N : ℝ) := by
    have h0 := happrox' 0
    rw [pauliStr_zero, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_one] at h0
    have hnet0 : ‖contractNet src dst (fun v => T2' v 0) (fun e => outerR q2 q2 + D2 e) - 1‖ ≤
        (1 + ε_loc) ^ N * (1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1 := by
      rw [contractNet_subset_expansion,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset E)), contractSubset_empty]
      have hs : (∏ v : Fin N, allQVal (T2' v 0) q2) +
          (∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
            contractSubset src dst (fun v => T2' v 0) q2 D2 F) - 1 =
          ((∏ v : Fin N, allQVal (T2' v 0) q2) - 1) +
          ∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
            contractSubset src dst (fun v => T2' v 0) q2 D2 F := by ring
      rw [hs]
      have h1 := norm_prod_sub_one_le (fun v => allQVal (T2' v 0) q2) hε0 (fun v => hT2'_q_sub v 0)
      have h2 : ‖∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
            contractSubset src dst (fun v => T2' v 0) q2 D2 F‖ ≤
          (1 + ε_loc) ^ N * ((1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1) := by
        calc ‖∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
                contractSubset src dst (fun v => T2' v 0) q2 D2 F‖
            ≤ ∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
                ‖contractSubset src dst (fun v => T2' v 0) q2 D2 F‖ := norm_sum_le _ _
          _ ≤ ∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
                (1 + ε_loc) ^ N * (C_eff ^ 2 * δ₀) ^ F.card := by
              refine Finset.sum_le_sum fun F _ => ?_
              have hb := norm_contractSubset_le_uniform src dst (fun v => T2' v 0) q2 hq2 D2 F
                (fun v => hT2'_norm v 0)
              have hunt : ∏ v ∈ Finset.univ \ touched src dst F, ‖allQVal (T2' v 0) q2‖ ≤
                  (1 + ε_loc) ^ N := by
                calc ∏ v ∈ Finset.univ \ touched src dst F, ‖allQVal (T2' v 0) q2‖
                    ≤ ∏ _v ∈ Finset.univ \ touched src dst F, (1 + ε_loc) :=
                      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => hT2'_q_norm v 0
                  _ = (1 + ε_loc) ^ (Finset.univ \ touched src dst F).card := by simp
                  _ ≤ (1 + ε_loc) ^ N := by
                      refine pow_le_pow_right₀ (by linarith) ?_
                      have hle : (Finset.univ \ touched src dst F).card ≤
                          (Finset.univ : Finset (Fin N)).card := Finset.card_le_card Finset.sdiff_subset
                      simpa [Fintype.card_fin] using hle
              have hCpow : C_eff ^ (touched src dst F).card ≤ (C_eff ^ 2) ^ F.card := by
                rw [← pow_mul]
                exact pow_le_pow_right₀ hCeff1 (card_touched_le src dst F)
              have hDprod : ∏ e ∈ F, traceNormR (D2 e) ≤ δ₀ ^ F.card := by
                calc ∏ e ∈ F, traceNormR (D2 e) ≤ ∏ _e ∈ F, δ₀ :=
                      Finset.prod_le_prod₀ (fun _ _ => traceNormR_nonneg _) fun e _ => hD2 e
                  _ = δ₀ ^ F.card := by simp
              calc ‖contractSubset src dst (fun v => T2' v 0) q2 D2 F‖
                  ≤ (∏ v ∈ Finset.univ \ touched src dst F, ‖allQVal (T2' v 0) q2‖) *
                      C_eff ^ (touched src dst F).card * ∏ e ∈ F, traceNormR (D2 e) := hb
                _ ≤ (1 + ε_loc) ^ N * (C_eff ^ 2) ^ F.card * δ₀ ^ F.card :=
                    mul_le_mul (mul_le_mul hunt hCpow (by positivity) (by positivity))
                      hDprod (Finset.prod_nonneg fun _ _ => traceNormR_nonneg _) (by positivity)
                _ = (1 + ε_loc) ^ N * (C_eff ^ 2 * δ₀) ^ F.card := by rw [mul_pow, mul_assoc]
          _ = (1 + ε_loc) ^ N * ((1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1) := by
              rw [← Finset.mul_sum, sum_erase_empty_pow_card]
      calc ‖((∏ v : Fin N, allQVal (T2' v 0) q2) - 1) +
              ∑ F ∈ (Finset.univ : Finset (Finset E)).erase ∅,
                contractSubset src dst (fun v => T2' v 0) q2 D2 F‖
          ≤ ((1 + ε_loc) ^ N - 1) + (1 + ε_loc) ^ N * ((1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1) :=
            le_trans (norm_add_le _ _) (add_le_add h1 h2)
        _ = (1 + ε_loc) ^ N * (1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1 := by ring
    have hre : (((A * A).trace / (2 ^ N : ℂ) - 1)).re = ((A * A).trace).re / (2 ^ N : ℝ) - 1 := by
      have h2 : (2 ^ N : ℂ) = ((2 ^ N : ℝ) : ℂ) := by push_cast; rfl
      rw [Complex.sub_re, Complex.one_re, h2, Complex.div_ofReal_re]
    rw [← hre]
    have hsplit : (A * A).trace / (2 ^ N : ℂ) - 1 =
        ((A * A).trace / (2 ^ N : ℂ) -
          contractNet src dst (fun v => T2' v 0) (fun e => outerR q2 q2 + D2 e)) +
        (contractNet src dst (fun v => T2' v 0) (fun e => outerR q2 q2 + D2 e) - 1) := by ring
    calc |(((A * A).trace / (2 ^ N : ℂ) - 1)).re|
        ≤ ‖(A * A).trace / (2 ^ N : ℂ) - 1‖ := Complex.abs_re_le_norm _
      _ ≤ ‖(A * A).trace / (2 ^ N : ℂ) -
            contractNet src dst (fun v => T2' v 0) (fun e => outerR q2 q2 + D2 e)‖ +
          ‖contractNet src dst (fun v => T2' v 0) (fun e => outerR q2 q2 + D2 e) - 1‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ η₂ / (2 ^ N : ℝ) + ((1 + ε_loc) ^ N * (1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1) :=
          add_le_add h0 hnet0
      _ = (1 + ε_loc) ^ N * (1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1 + η₂ / (2 ^ N : ℝ) := by ring
  exact ⟨hsum_ne_bound, htrAA⟩

/-- **Filter Rank-One Ancilla Approximation (`eq:product-log`, Section 6.2)**:
    Combines `partialTraceRight_and_trace_bound`, `pauliBlock_offDiag_hsNorm_sum_bound`, and
    `PauliCluster.hermitian_approx_id_tensor_rankOne` to produce a unit ancilla state `ω : α → ℂ`
    with `opNormBoundGen (A - (1 ⊗ₖ ketBra ω ω)) (err₁ + 2 * (err₁ ^ 2 + 2 * err₂ + err₃))`. -/
theorem filter_approx_id_tensor_rankOne {N : ℕ} {α E H1 H2 : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype E] [DecidableEq E]
    [Fintype H1] [DecidableEq H1] [Fintype H2] [DecidableEq H2]
    (src dst : E → Fin N)
    {A : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ}
    (hA : A.IsHermitian)
    (hA_psd : ∀ v : Fin (2 ^ N) × α → ℂ, 0 ≤ rayleighG A v)
    (T1 : ∀ v : Fin N, Fin 4 → (Inc src dst v → H1) → ℂ)
    (q1 : H1 → ℝ) (hq1 : vecNormSqR q1 = 1) (D1 : E → Matrix H1 H1 ℝ)
    (T2 : ∀ v : Fin N, Fin 4 → (Inc src dst v → H2) → ℂ)
    (q2 : H2 → ℝ) (hq2 : vecNormSqR q2 = 1) (D2 : E → Matrix H2 H2 ℝ)
    {ε_loc C₁ δ₀ η₁ η₂ : ℝ} (hε0 : 0 ≤ ε_loc) (hε1 : ε_loc ≤ 1)
    (hδ₀ : 0 ≤ δ₀) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂)
    (hD1 : ∀ e : E, traceNormR (D1 e) ≤ δ₀)
    (hT1_norm : ∀ (v : Fin N) (p : Fin 4), vecNormC (T1 v p) ≤ C₁)
    (hT1_q0 : ∀ v : Fin N, ‖allQVal (T1 v 0) q1 - 2‖ ≤ 2 * ε_loc)
    (hT1_qp : ∀ (v : Fin N) (p : Fin 4), p ≠ 0 → allQVal (T1 v p) q1 = 0)
    (htr1 : ∀ P : Fin N → Fin 4,
      ‖((pauliStr N P ⊗ₖ (1 : Matrix α α ℂ)) * A).trace -
        contractNet src dst (fun v => T1 v (P v)) (fun e => outerR q1 q1 + D1 e)‖ ≤ η₁)
    (hD2 : ∀ e : E, traceNormR (D2 e) ≤ δ₀)
    (hT2_norm : ∀ (v : Fin N) (q_v : Fin 4), vecNormC (T2 v q_v) ≤ C₁)
    (hT2_q : ∀ (v : Fin N) (q_v : Fin 4), ‖allQVal (T2 v q_v) q2 - 2‖ ≤ 2 * ε_loc)
    (htr2 : ∀ Q : Fin N → Fin 4,
      ‖(A * (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ)) * A *
          (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ))).trace -
        contractNet src dst (fun v => T2 v (Q v)) (fun e => outerR q2 q2 + D2 e)‖ ≤ η₂)
    (hsmall : (1 + ε_loc) ^ N * (1 + (max 1 (C₁ / 2)) ^ 2 * δ₀) ^ Fintype.card E - 1 +
      η₁ / (2 ^ N : ℝ) < 1) :
    let C_eff := max 1 (C₁ / 2)
    let C₂ := max 5 (16 * C_eff)
    let err₁ := (1 + C₂ * Real.sqrt ε_loc) ^ N * (1 + C₂ * Real.sqrt δ₀) ^ Fintype.card E - 1 +
      (4 ^ N : ℝ) * Real.sqrt (η₂ / (2 ^ N : ℝ))
    let err₂ := (1 + ε_loc) ^ N * (1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1 + η₁ / (2 ^ N : ℝ)
    let err₃ := (1 + ε_loc) ^ N * (1 + C_eff ^ 2 * δ₀) ^ Fintype.card E - 1 + η₂ / (2 ^ N : ℝ)
    ∃ ω : α → ℂ, normSqG ω = 1 ∧
      opNormBoundGen (pauliBlock A 0 - ketBra ω ω) (err₁ ^ 2 + 2 * err₂ + err₃) ∧
      opNormBoundGen (A - (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ ketBra ω ω)
        (err₁ + (err₁ ^ 2 + 2 * err₂ + err₃)) ∧
      opNormBoundGen (A - (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ ketBra ω ω)
        (err₁ + 2 * (err₁ ^ 2 + 2 * err₂ + err₃)) := by
  intro C_eff C₂ err₁ err₂ err₃
  obtain ⟨_, _, hblock0, _⟩ :=
    partialTraceRight_and_trace_bound src dst A T1 q1 hq1 D1 hε0 hδ₀ hη₁ hD1 hT1_norm hT1_q0 hT1_qp htr1
  obtain ⟨hsum_ne, htrAA⟩ :=
    pauliBlock_offDiag_hsNorm_sum_bound src dst hA T2 q2 hq2 D2 hε0 hε1 hδ₀ hη₂ hD2 hT2_norm hT2_q htr2
  have herr₂_nn : 0 ≤ err₂ := le_trans (abs_nonneg _) hblock0
  have herr₃_nn : 0 ≤ err₃ := le_trans (abs_nonneg _) htrAA
  exact hermitian_approx_id_tensor_rankOne hA hA_psd herr₂_nn hsmall herr₃_nn hsum_ne hblock0 htrAA

/-! ## Section 4: Half-Turn Telescoping & Multi-Wire Interaction Bound (Section 6.4) -/

/-! ### Half-Turn Zero-Contraction & Telescoping Lemmas -/

/-- **Half-Turn Vanishing Lemma**: If vertex `v`'s local array changes sign under a half-turn `S`
    on all incident legs, and every edge incident to `v` is even on its `v`-side under `S`,
    then `contractNet src dst T W = 0`. -/
theorem contractNet_eq_zero_of_vertex_odd_and_edges_even {N : ℕ} {E H : Type*}
    [Fintype E] [DecidableEq E] [Fintype H]
    {src dst : E → Fin N} (hsimple : ∀ e : E, src e ≠ dst e)
    (T : ∀ u : Fin N, (Inc src dst u → H) → ℂ)
    (W : E → Matrix H H ℝ)
    (v : Fin N) (S : H → ℝ)
    (hodd : ∀ g : Inc src dst v → H,
      (∏ p : Inc src dst v, ((S (g p) : ℝ) : ℂ)) * T v g = -T v g)
    (heven : ∀ p : Inc src dst v, ∀ h₁ h₂ : H,
      (if p.1.2 then S h₂ else S h₁) * W p.1.1 h₁ h₂ = W p.1.1 h₁ h₂) :
    contractNet src dst T W = 0 := by
  unfold contractNet
  refine Finset.sum_eq_zero fun η _ => ?_
  let eSet : Finset E := Finset.univ.image (fun p : Inc src dst v => p.1.1)
  have hS_wire : (∏ p : Inc src dst v, ((S (restrictAt src dst η v p) : ℝ) : ℂ)) *
      (∏ e : E, ((W e (η e).1 (η e).2 : ℝ) : ℂ)) =
      ∏ e : E, ((W e (η e).1 (η e).2 : ℝ) : ℂ) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : E => e ∈ eSet)]
    have h1 : Finset.univ.filter (fun e : E => e ∈ eSet) = eSet := by ext e; simp
    rw [h1, ← mul_assoc]
    congr 1
    dsimp only [eSet]
    rw [Finset.prod_image (fun p₁ _ p₂ _ h => inc_edge_injective hsimple v h),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Complex.ofReal_mul]
    congr 1
    have hp := heven p (η p.1.1).1 (η p.1.1).2
    cases hb : p.1.2 <;> simp only [restrictAt, hb, Bool.false_eq_true, ↓reduceIte] at hp ⊢ <;> exact hp
  have hneg : (∏ u : Fin N, T u (restrictAt src dst η u)) *
        (∏ e : E, ((W e (η e).1 (η e).2 : ℝ) : ℂ)) =
      -((∏ u : Fin N, T u (restrictAt src dst η u)) *
        (∏ e : E, ((W e (η e).1 (η e).2 : ℝ) : ℂ))) := by
    calc (∏ u : Fin N, T u (restrictAt src dst η u)) *
          (∏ e : E, ((W e (η e).1 (η e).2 : ℝ) : ℂ))
        = (∏ u : Fin N, T u (restrictAt src dst η u)) *
          ((∏ p : Inc src dst v, ((S (restrictAt src dst η v p) : ℝ) : ℂ)) *
            (∏ e : E, ((W e (η e).1 (η e).2 : ℝ) : ℂ))) := by rw [hS_wire]
      _ = ((∏ p : Inc src dst v, ((S (restrictAt src dst η v p) : ℝ) : ℂ)) *
            T v (restrictAt src dst η v)) *
          (∏ u ∈ Finset.univ.erase v, T u (restrictAt src dst η u)) *
          (∏ e : E, ((W e (η e).1 (η e).2 : ℝ) : ℂ)) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]; ring
      _ = (-T v (restrictAt src dst η v)) *
          (∏ u ∈ Finset.univ.erase v, T u (restrictAt src dst η u)) *
          (∏ e : E, ((W e (η e).1 (η e).2 : ℝ) : ℂ)) := by rw [hodd (restrictAt src dst η v)]
      _ = -((∏ u : Fin N, T u (restrictAt src dst η u)) *
          (∏ e : E, ((W e (η e).1 (η e).2 : ℝ) : ℂ))) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]; ring
  exact CharZero.eq_neg_self_iff.mp hneg

private lemma side_eq_decide_src_ne {N : ℕ} {E : Type*} {src dst : E → Fin N}
    (hsimple : ∀ e : E, src e ≠ dst e) {v : Fin N} (p : Inc src dst v) :
    p.1.2 = decide (src p.1.1 ≠ v) := by
  have hp := p.2
  cases hb : p.1.2
  · simp only [endVertex, hb, Bool.false_eq_true, ↓reduceIte] at hp
    simp [hp]
  · simp only [endVertex, hb, ↓reduceIte] at hp
    have hne : src p.1.1 ≠ v := fun h => hsimple p.1.1 (h.trans hp.symm)
    simp [hne]

private lemma mul_sideEvenProj_eq {H : Type*} [Fintype H] [DecidableEq H]
    (b : Bool) {S : H → ℝ} (hS : ∀ h, (S h) ^ 2 = 1) (M : Matrix H H ℝ) (h₁ h₂ : H) :
    (if b then S h₂ else S h₁) * sideEvenProj b S M h₁ h₂ = sideEvenProj b S M h₁ h₂ := by
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, sideEvenProj, evenProjMat, Matrix.diagonal_mul]
    rw [← mul_assoc, mul_evenProjDiag_eq hS h₁]
  | true =>
    simp only [↓reduceIte, sideEvenProj, evenProjMat, Matrix.mul_diagonal]
    rw [mul_left_comm, mul_evenProjDiag_eq hS h₂]

private lemma fin_telescope {G : Type*} [AddCommGroup G] :
    ∀ (n : ℕ) (f : ℕ → G), ∑ i : Fin n, (f i.val - f (i.val + 1)) = f 0 - f n
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [fin_telescope n f]
    abel

/-- **Half-Turn Telescoping & Odd-Part Contraction Bound (`norm_contractSubset_odd_le`)**:
    If vertex `v`'s tensor changes sign under half-turn `S` (fixing `q`), then telescoping the
    incident edges of `v` in `F` into even + odd parts yields:
    `‖contractSubset T q D F‖ ≤ (∏ v' ∉ touched F, ‖allQVal (T v') q‖) *
    (∏ v' ∈ touched F, vecNormC (T v')) * ∑_{p ∈ Inc v, p.1.1 ∈ F} ‖sideOddProj (D p)‖₁ * ∏_{e ∈ F \ {p}} ‖D e‖₁`. -/
theorem norm_contractSubset_odd_le {N : ℕ} {E H : Type*}
    [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
    {src dst : E → Fin N} (hsimple : ∀ e : E, src e ≠ dst e)
    (T : ∀ u : Fin N, (Inc src dst u → H) → ℂ)
    (q : H → ℝ) (hq : vecNormSqR q = 1)
    (D : E → Matrix H H ℝ) (F : Finset E)
    (v : Fin N) (S : H → ℝ) (hS_sq : ∀ h, (S h) ^ 2 = 1) (hSq : ∀ h, S h * q h = q h)
    (hodd : ∀ g : Inc src dst v → H,
      (∏ p : Inc src dst v, ((S (g p) : ℝ) : ℂ)) * T v g = -T v g) :
    ‖contractSubset src dst T q D F‖ ≤
      (∏ v' ∈ Finset.univ \ touched src dst F, ‖allQVal (T v') q‖) *
      (∏ v' ∈ touched src dst F, vecNormC (T v')) *
      ∑ p ∈ (Finset.univ : Finset (Inc src dst v)).filter (fun p => p.1.1 ∈ F),
        traceNormR (sideOddProj p.1.2 S (D p.1.1)) *
          ∏ e ∈ F.erase p.1.1, traceNormR (D e) := by
  set incF : Finset (Inc src dst v) :=
    (Finset.univ : Finset (Inc src dst v)).filter (fun p => p.1.1 ∈ F)
  let L : List (Inc src dst v) := incF.toList
  have hL_nodup : L.Nodup := Finset.nodup_toList incF
  have hL_mem : ∀ p : Inc src dst v, p ∈ L ↔ p ∈ incF := fun p => Finset.mem_toList
  let prefSet : ℕ → Finset E := fun k =>
    ((Finset.univ : Finset (Fin L.length)).filter (fun i => i.val < k)).image (fun i => (L.get i).1.1)
  let Dstep : ℕ → E → Matrix H H ℝ := fun k e =>
    if e ∈ prefSet k then sideEvenProj (decide (src e ≠ v)) S (D e) else D e
  -- Step 1: `k = 0` recovers `contractSubset T q D F`.
  have hD0 : Dstep 0 = D := by
    funext e
    have hnot : e ∉ prefSet 0 := by simp [prefSet]
    simp [Dstep, hnot]
  -- Step 2: `k = L.length` vanishes by half-turn symmetry.
  have hDlast : contractSubset src dst T q (Dstep L.length) F = 0 := by
    unfold contractSubset
    refine contractNet_eq_zero_of_vertex_odd_and_edges_even hsimple T _ v S hodd ?_
    intro p h₁ h₂
    by_cases hpF : p.1.1 ∈ F
    · rw [ite_eq_left hpF]
      have hp_inc : p ∈ incF := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpF⟩
      have hp_L : p ∈ L := (hL_mem p).mpr hp_inc
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp_L
      have hmem_pref : p.1.1 ∈ prefSet L.length := by
        refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, i.isLt⟩, ?_⟩
        rw [hi]
      simp only [Dstep, hmem_pref, ↓reduceIte]
      rw [← side_eq_decide_src_ne hsimple p]
      exact mul_sideEvenProj_eq p.1.2 hS_sq (D p.1.1) h₁ h₂
    · rw [ite_eq_right hpF]
      cases hb : p.1.2
      · simp only [Bool.false_eq_true, ↓reduceIte, outerR, Matrix.of_apply]
        rw [← mul_assoc, hSq h₁]
      · simp only [↓reduceIte, outerR, Matrix.of_apply]
        rw [mul_left_comm, hSq h₂]
  -- Step 3: Each step `i : Fin L.length` produces `sideOddProj` on `e_i = (L.get i).1.1`.
  let DoddStep : Fin L.length → E → Matrix H H ℝ := fun i =>
    Function.update (Dstep i.val) (L.get i).1.1
      (sideOddProj (L.get i).1.2 S (D (L.get i).1.1))
  have hstep_diff : ∀ i : Fin L.length,
      contractSubset src dst T q (Dstep i.val) F -
        contractSubset src dst T q (Dstep (i.val + 1)) F =
      contractSubset src dst T q (DoddStep i) F := by
    intro i
    set p_i := L.get i
    set e_i := p_i.1.1
    have hp_inc : p_i ∈ incF := (hL_mem p_i).mp (List.get_mem L i)
    have he_F : e_i ∈ F := (Finset.mem_filter.mp hp_inc).2
    have he_not_pref : e_i ∉ prefSet i.val := by
      intro hm
      obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp hm
      have hj_lt : j.val < i.val := (Finset.mem_filter.mp hj).2
      have hp_eq : L.get j = L.get i := inc_edge_injective hsimple v hje
      have hij : j = i := (List.Nodup.get_inj_iff hL_nodup).mp hp_eq
      omega
    have hpref_succ : prefSet (i.val + 1) = insert e_i (prefSet i.val) := by
      ext e
      simp only [prefSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert]
      constructor
      · rintro ⟨j, hj, rfl⟩
        by_cases hji : j.val = i.val
        · left; have : j = i := Fin.ext hji; subst this; rfl
        · right; exact ⟨j, by omega, rfl⟩
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨i, by omega, rfl⟩
        · exact ⟨j, by omega, rfl⟩
    let Wbase : E → Matrix H H ℝ := fun e => if e ∈ F then Dstep i.val e else outerR q q
    have hW1 : (fun e => if e ∈ F then Dstep i.val e else outerR q q) =
        Function.update Wbase e_i (D e_i) := by
      funext e
      by_cases he : e = e_i
      · subst he; simp [Wbase, he_F, Dstep, he_not_pref]
      · simp [Wbase, Function.update_of_ne he]
    have hW2 : (fun e => if e ∈ F then Dstep (i.val + 1) e else outerR q q) =
        Function.update Wbase e_i (sideEvenProj p_i.1.2 S (D e_i)) := by
      funext e
      by_cases he : e = e_i
      · subst he
        simp only [he_F, ↓reduceIte, Dstep, hpref_succ, Finset.mem_insert_self, Function.update_self]
        rw [← side_eq_decide_src_ne hsimple p_i]
      · simp only [Function.update_of_ne he, Wbase]
        split_ifs with hm
        · simp only [Dstep, hpref_succ, Finset.mem_insert, he, false_or]
        · rfl
    have hW3 : (fun e => if e ∈ F then DoddStep i e else outerR q q) =
        Function.update Wbase e_i (sideOddProj p_i.1.2 S (D e_i)) := by
      funext e
      by_cases he : e = e_i
      · rw [he]
        simp only [he_F, ↓reduceIte, Function.update_self]
        change DoddStep i (L.get i).1.1 = sideOddProj (L.get i).1.2 S (D (L.get i).1.1)
        simp [DoddStep]
      · simp only [Function.update_of_ne he, Wbase]
        split_ifs with hm
        · have hne' : e ≠ (L.get i).1.1 := he
          dsimp only [DoddStep]
          exact Function.update_of_ne hne' _ _
        · rfl
    have hsub_mat : D e_i - sideEvenProj p_i.1.2 S (D e_i) = sideOddProj p_i.1.2 S (D e_i) := by
      have h := sideEvenProj_add_sideOddProj p_i.1.2 S (D e_i)
      exact (eq_sub_of_add_eq' h).symm
    unfold contractSubset
    rw [hW1, hW2, hW3, ← contractNet_update_sub, hsub_mat]
  -- Step 4: Telescope `contractSubset T q D F = ∑ i, contractSubset T q (DoddStep i) F`.
  have hteles : contractSubset src dst T q D F =
      ∑ i : Fin L.length, contractSubset src dst T q (DoddStep i) F := by
    have h1 := fin_telescope L.length (fun k => contractSubset src dst T q (Dstep k) F)
    rw [hD0, hDlast, sub_zero] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => hstep_diff i
  -- Step 5: Apply `norm_contractSubset_le` to each `DoddStep i` and reindex `Fin L.length ≃ incF`.
  have hterm_le : ∀ i : Fin L.length,
      ‖contractSubset src dst T q (DoddStep i) F‖ ≤
        (∏ v' ∈ Finset.univ \ touched src dst F, ‖allQVal (T v') q‖) *
        (∏ v' ∈ touched src dst F, vecNormC (T v')) *
        (traceNormR (sideOddProj (L.get i).1.2 S (D (L.get i).1.1)) *
          ∏ e ∈ F.erase (L.get i).1.1, traceNormR (D e)) := by
    intro i
    have hb := norm_contractSubset_le src dst T q hq (DoddStep i) F
    refine le_trans hb ?_
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (Finset.prod_nonneg fun _ _ => vecNormC_nonneg _))
    have he_F : (L.get i).1.1 ∈ F := (Finset.mem_filter.mp ((hL_mem (L.get i)).mp (List.get_mem L i))).2
    rw [← Finset.mul_prod_erase F (fun e => traceNormR (DoddStep i e)) he_F]
    have hself : traceNormR (DoddStep i (L.get i).1.1) =
        traceNormR (sideOddProj (L.get i).1.2 S (D (L.get i).1.1)) := by
      simp [DoddStep]
    rw [hself]
    refine mul_le_mul_of_nonneg_left ?_ (traceNormR_nonneg _)
    refine Finset.prod_le_prod₀ (fun _ _ => traceNormR_nonneg _) fun e he => ?_
    have hne : e ≠ (L.get i).1.1 := Finset.ne_of_mem_erase he
    dsimp only [DoddStep]
    rw [Function.update_of_ne hne]
    dsimp only [Dstep]
    split_ifs
    · exact traceNormR_sideEvenProj_le _ hS_sq (D e)
    · exact le_refl _
  have hsum_eq_incF :
      ∑ i : Fin L.length,
        (traceNormR (sideOddProj (L.get i).1.2 S (D (L.get i).1.1)) *
          ∏ e ∈ F.erase (L.get i).1.1, traceNormR (D e)) =
      ∑ p ∈ incF,
        (traceNormR (sideOddProj p.1.2 S (D p.1.1)) *
          ∏ e ∈ F.erase p.1.1, traceNormR (D e)) := by
    refine Finset.sum_bij (fun i _ => L.get i) ?_ ?_ ?_ ?_
    · intro i _; exact (hL_mem (L.get i)).mp (List.get_mem L i)
    · intro i₁ _ i₂ _ heq; exact (List.Nodup.get_inj_iff hL_nodup).mp heq
    · intro p hp
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((hL_mem p).mpr hp)
      exact ⟨i, Finset.mem_univ i, hi⟩
    · intro i _; rfl
  rw [hteles]
  calc ‖∑ i : Fin L.length, contractSubset src dst T q (DoddStep i) F‖
      ≤ ∑ i : Fin L.length, ‖contractSubset src dst T q (DoddStep i) F‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin L.length,
          (∏ v' ∈ Finset.univ \ touched src dst F, ‖allQVal (T v') q‖) *
          (∏ v' ∈ touched src dst F, vecNormC (T v')) *
          (traceNormR (sideOddProj (L.get i).1.2 S (D (L.get i).1.1)) *
            ∏ e ∈ F.erase (L.get i).1.1, traceNormR (D e)) :=
        Finset.sum_le_sum fun i _ => hterm_le i
    _ = (∏ v' ∈ Finset.univ \ touched src dst F, ‖allQVal (T v') q‖) *
        (∏ v' ∈ touched src dst F, vecNormC (T v')) *
        ∑ i : Fin L.length,
          (traceNormR (sideOddProj (L.get i).1.2 S (D (L.get i).1.1)) *
            ∏ e ∈ F.erase (L.get i).1.1, traceNormR (D e)) := (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [hsum_eq_incF]

/-- **Cut-Wire Vanishing**: If every edge in `F` incident to `v` has vanishing `S`-odd part,
    and `T v` is `S`-odd, then `contractSubset src dst T q D F = 0`. -/
theorem contractSubset_eq_zero_of_all_incident_odd_zero {N : ℕ} {E H : Type*}
    [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
    {src dst : E → Fin N} (hsimple : ∀ e : E, src e ≠ dst e)
    (T : ∀ u : Fin N, (Inc src dst u → H) → ℂ)
    (q : H → ℝ) (hq : vecNormSqR q = 1)
    (D : E → Matrix H H ℝ) (F : Finset E)
    (v : Fin N) (S : H → ℝ) (hS_sq : ∀ h, (S h) ^ 2 = 1) (hSq : ∀ h, S h * q h = q h)
    (hodd : ∀ g : Inc src dst v → H,
      (∏ p : Inc src dst v, ((S (g p) : ℝ) : ℂ)) * T v g = -T v g)
    (hcut : ∀ p : Inc src dst v, p.1.1 ∈ F → sideOddProj p.1.2 S (D p.1.1) = 0) :
    contractSubset src dst T q D F = 0 := by
  have hb := norm_contractSubset_odd_le hsimple T q hq D F v S hS_sq hSq hodd
  have hsum0 : ∑ p ∈ (Finset.univ : Finset (Inc src dst v)).filter (fun p => p.1.1 ∈ F),
      traceNormR (sideOddProj p.1.2 S (D p.1.1)) *
        ∏ e ∈ F.erase p.1.1, traceNormR (D e) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [hcut p (Finset.mem_filter.mp hp).2, traceNormR_zero, zero_mul]
  rw [hsum0, mul_zero] at hb
  exact norm_le_zero_iff.mp hb

/-- **Uniform Degree-≤3 Odd-Part Contraction Bound (Section 6.4)**:
    For `deg(v) ≤ 3`, `traceNormR (D e) ≤ δ₀`, and `traceNormR (sideOddProj b S (D e)) ≤ δ_odd`,
    `‖contractSubset T q D F‖ ≤ 3 * (∏ v' ∉ touched F, ‖allQVal (T v') q‖) *
    (∏ v' ∈ touched F, vecNormC (T v')) * δ_odd * δ₀ ^ (F.card - 1)`. -/
theorem norm_contractSubset_odd_le_deg3 {N : ℕ} {E H : Type*}
    [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
    {src dst : E → Fin N} (hsimple : ∀ e : E, src e ≠ dst e)
    (T : ∀ u : Fin N, (Inc src dst u → H) → ℂ)
    (q : H → ℝ) (hq : vecNormSqR q = 1)
    (D : E → Matrix H H ℝ) (F : Finset E)
    (v : Fin N) (hdeg_v : Fintype.card (Inc src dst v) ≤ 3)
    (S : H → ℝ) (hS_sq : ∀ h, (S h) ^ 2 = 1) (hSq : ∀ h, S h * q h = q h)
    (hodd : ∀ g : Inc src dst v → H,
      (∏ p : Inc src dst v, ((S (g p) : ℝ) : ℂ)) * T v g = -T v g)
    {δ₀ δ_odd : ℝ} (hδ₀ : 0 ≤ δ₀) (hδ_odd : 0 ≤ δ_odd)
    (hD0 : ∀ e : E, traceNormR (D e) ≤ δ₀)
    (hDodd : ∀ (e : E) (b : Bool), traceNormR (sideOddProj b S (D e)) ≤ δ_odd) :
    ‖contractSubset src dst T q D F‖ ≤
      3 * (∏ v' ∈ Finset.univ \ touched src dst F, ‖allQVal (T v') q‖) *
      (∏ v' ∈ touched src dst F, vecNormC (T v')) *
      δ_odd * δ₀ ^ (F.card - 1) := by
  have hb := norm_contractSubset_odd_le hsimple T q hq D F v S hS_sq hSq hodd
  have hsum_le : ∑ p ∈ (Finset.univ : Finset (Inc src dst v)).filter (fun p => p.1.1 ∈ F),
        traceNormR (sideOddProj p.1.2 S (D p.1.1)) *
          ∏ e ∈ F.erase p.1.1, traceNormR (D e) ≤
      3 * (δ_odd * δ₀ ^ (F.card - 1)) := by
    calc ∑ p ∈ (Finset.univ : Finset (Inc src dst v)).filter (fun p => p.1.1 ∈ F),
            traceNormR (sideOddProj p.1.2 S (D p.1.1)) *
              ∏ e ∈ F.erase p.1.1, traceNormR (D e)
        ≤ ∑ _p ∈ (Finset.univ : Finset (Inc src dst v)).filter (fun p => p.1.1 ∈ F),
            (δ_odd * δ₀ ^ (F.card - 1)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpF : p.1.1 ∈ F := (Finset.mem_filter.mp hp).2
          have hprod : ∏ e ∈ F.erase p.1.1, traceNormR (D e) ≤ δ₀ ^ (F.card - 1) := by
            calc ∏ e ∈ F.erase p.1.1, traceNormR (D e)
                ≤ ∏ _e ∈ F.erase p.1.1, δ₀ :=
                  Finset.prod_le_prod₀ (fun _ _ => traceNormR_nonneg _) fun e _ => hD0 e
              _ = δ₀ ^ (F.erase p.1.1).card := by simp
              _ = δ₀ ^ (F.card - 1) := by rw [Finset.card_erase_of_mem hpF]
          exact mul_le_mul (hDodd p.1.1 p.1.2) hprod
            (Finset.prod_nonneg fun _ _ => traceNormR_nonneg _) hδ_odd
      _ = (((Finset.univ : Finset (Inc src dst v)).filter (fun p => p.1.1 ∈ F)).card : ℝ) *
            (δ_odd * δ₀ ^ (F.card - 1)) := by simp
      _ ≤ 3 * (δ_odd * δ₀ ^ (F.card - 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hδ_odd (pow_nonneg hδ₀ _))
          have hc : ((Finset.univ : Finset (Inc src dst v)).filter (fun p => p.1.1 ∈ F)).card ≤ 3 :=
            le_trans (Finset.card_le_univ _) hdeg_v
          exact_mod_cast hc
  have hprod_nn : 0 ≤ (∏ v' ∈ Finset.univ \ touched src dst F, ‖allQVal (T v') q‖) *
      (∏ v' ∈ touched src dst F, vecNormC (T v')) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_nonneg fun _ _ => vecNormC_nonneg _)
  calc ‖contractSubset src dst T q D F‖
      ≤ (∏ v' ∈ Finset.univ \ touched src dst F, ‖allQVal (T v') q‖) *
        (∏ v' ∈ touched src dst F, vecNormC (T v')) * (3 * (δ_odd * δ₀ ^ (F.card - 1))) :=
        le_trans hb (mul_le_mul_of_nonneg_left hsum_le hprod_nn)
    _ = 3 * (∏ v' ∈ Finset.univ \ touched src dst F, ‖allQVal (T v') q‖) *
        (∏ v' ∈ touched src dst F, vecNormC (T v')) * δ_odd * δ₀ ^ (F.card - 1) := by ring

/-- Sharp single-edge odd-part bound (no factor `3`, no `δ₀` factor). -/
lemma norm_contractSubset_singleton_odd_le {N : ℕ} {E H : Type*}
    [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
    {src dst : E → Fin N} (hsimple : ∀ e : E, src e ≠ dst e)
    (T : ∀ u : Fin N, (Inc src dst u → H) → ℂ)
    (q : H → ℝ) (hq : vecNormSqR q = 1)
    (D : E → Matrix H H ℝ) (e : E)
    (v : Fin N) (hv : v = src e ∨ v = dst e)
    (S : H → ℝ) (hS_sq : ∀ h, (S h) ^ 2 = 1) (hSq : ∀ h, S h * q h = q h)
    (hodd : ∀ g : Inc src dst v → H,
      (∏ p : Inc src dst v, ((S (g p) : ℝ) : ℂ)) * T v g = -T v g)
    {δ_odd : ℝ}
    (hDodd : ∀ b : Bool, traceNormR (sideOddProj b S (D e)) ≤ δ_odd) :
    ‖contractSubset src dst T q D {e}‖ ≤
      (∏ v' ∈ Finset.univ \ touched src dst {e}, ‖allQVal (T v') q‖) *
      (∏ v' ∈ touched src dst {e}, vecNormC (T v')) * δ_odd := by
  have hb := norm_contractSubset_odd_le hsimple T q hq D {e} v S hS_sq hSq hodd
  rcases hv with rfl | rfl
  · let pv : Inc src dst (src e) := ⟨(e, false), rfl⟩
    have hfilter : (Finset.univ : Finset (Inc src dst (src e))).filter (fun p => p.1.1 ∈ ({e} : Finset E)) =
        {pv} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hpe => inc_edge_injective hsimple (src e) hpe, fun h => by rw [h]⟩
    rw [hfilter, Finset.sum_singleton] at hb
    simp only [pv, Finset.erase_singleton, Finset.prod_empty, mul_one] at hb
    exact le_trans hb (mul_le_mul_of_nonneg_left (hDodd false)
      (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (Finset.prod_nonneg fun _ _ => vecNormC_nonneg _)))
  · let pv : Inc src dst (dst e) := ⟨(e, true), rfl⟩
    have hfilter : (Finset.univ : Finset (Inc src dst (dst e))).filter (fun p => p.1.1 ∈ ({e} : Finset E)) =
        {pv} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hpe => inc_edge_injective hsimple (dst e) hpe, fun h => by rw [h]⟩
    rw [hfilter, Finset.sum_singleton] at hb
    simp only [pv, Finset.erase_singleton, Finset.prod_empty, mul_one] at hb
    exact le_trans hb (mul_le_mul_of_nonneg_left (hDodd true)
      (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (Finset.prod_nonneg fun _ _ => vecNormC_nonneg _)))

/-! ### Two-Qubit Operator Embedding (`embedPairPauli`, `embedPairOp`) -/

/-- Exact Pauli-string expansion of any `2^N × 2^N` complex matrix. -/
lemma pauliStr_matrix_decomp {N : ℕ} (B : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) :
    B = ∑ P : Fin N → Fin 4, ((2 ^ N : ℂ)⁻¹ * (pauliStr N P * B).trace) • pauliStr N P := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply]
  have hswap : ∑ P : Fin N → Fin 4,
        ((2 ^ N : ℂ)⁻¹ * ∑ r₂ : Fin (2 ^ N), ∑ c₂ : Fin (2 ^ N),
          pauliStr N P r₂ c₂ * B c₂ r₂) * pauliStr N P r c =
      (2 ^ N : ℂ)⁻¹ * ∑ r₂ : Fin (2 ^ N), ∑ c₂ : Fin (2 ^ N),
        (∑ P : Fin N → Fin 4, pauliStr N P r c * pauliStr N P r₂ c₂) * B c₂ r₂ := by
    have h1 : ∀ P : Fin N → Fin 4,
        ((2 ^ N : ℂ)⁻¹ * ∑ r₂ : Fin (2 ^ N), ∑ c₂ : Fin (2 ^ N),
          pauliStr N P r₂ c₂ * B c₂ r₂) * pauliStr N P r c =
        (2 ^ N : ℂ)⁻¹ * ∑ r₂ : Fin (2 ^ N), ∑ c₂ : Fin (2 ^ N),
          pauliStr N P r c * pauliStr N P r₂ c₂ * B c₂ r₂ := fun P => by
      rw [mul_assoc, mul_comm _ (pauliStr N P r c), Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c₂ _ => by ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    rw [Finset.sum_mul]
  rw [hswap]
  have hcomp : ∀ r₂ c₂ : Fin (2 ^ N),
      (∑ P : Fin N → Fin 4, pauliStr N P r c * pauliStr N P r₂ c₂) * B c₂ r₂ =
      if r = c₂ ∧ c = r₂ then (2 ^ N : ℂ) * B c₂ r₂ else 0 := fun r₂ c₂ => by
    rw [pauliStr_completeness N r c c₂ r₂]
    split_ifs <;> simp
  simp_rw [hcomp]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single r]
    · simp only [and_self, ↓reduceIte]
      have h2ne : (2 ^ N : ℂ) ≠ 0 := pow_ne_zero N (by norm_num)
      rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
    · intro c₂ _ hc₂; simp [Ne.symm hc₂]
    · intro hm; exact absurd (Finset.mem_univ r) hm
  · intro r₂ _ hr₂
    exact Finset.sum_eq_zero fun c₂ _ => by simp [Ne.symm hr₂]
  · intro hm; exact absurd (Finset.mem_univ c) hm

/-- Embed a 2-qubit Pauli `(p₁, p₂)` onto qubits `(u, w)` of an `N`-qubit system. -/
def embedPairPauli {N : ℕ} (u w : Fin N) (p₁ p₂ : Fin 4) : Fin N → Fin 4 :=
  Function.update (Function.update 0 u p₁) w p₂

lemma embedPairPauli_eq_zero_iff {N : ℕ} {u w : Fin N} (huw : u ≠ w) (p₁ p₂ : Fin 4) :
    embedPairPauli u w p₁ p₂ = 0 ↔ p₁ = 0 ∧ p₂ = 0 := by
  constructor
  · intro h
    have hu := congr_fun h u
    have hw := congr_fun h w
    simp only [embedPairPauli, Function.update_of_ne huw, Function.update_self, Pi.zero_apply] at hu hw
    exact ⟨hu, hw⟩
  · rintro ⟨rfl, rfl⟩
    funext v; simp [embedPairPauli, Function.update_apply]

lemma embedPairPauli_injective {N : ℕ} {u w : Fin N} (huw : u ≠ w) :
    Function.Injective (fun p : Fin 2 → Fin 4 => embedPairPauli u w (p 0) (p 1)) := by
  intro p q heq
  funext i
  fin_cases i
  · have hu := congr_fun heq u
    simpa [embedPairPauli, Function.update_of_ne huw] using hu
  · have hw := congr_fun heq w
    simpa [embedPairPauli] using hw

/-- Embed any 2-qubit operator `B : Matrix (Fin 4) (Fin 4) ℂ` onto qubits `(u, w)` of `Fin (2^N)`,
    acting as identity on all other qubits. -/
def embedPairOp {N : ℕ} (u w : Fin N) (B : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  ∑ p : Fin 2 → Fin 4,
    ((4 : ℂ)⁻¹ * (pauliStr 2 p * B).trace) •
      pauliStr N (embedPairPauli u w (p 0) (p 1))

lemma embedPairOp_pauliStr {N : ℕ} (u w : Fin N) (p : Fin 2 → Fin 4) :
    embedPairOp u w (pauliStr 2 p) = pauliStr N (embedPairPauli u w (p 0) (p 1)) := by
  unfold embedPairOp
  simp_rw [pauliStr_trace_orthog 2]
  rw [Finset.sum_eq_single p]
  · simp only [↓reduceIte]
    have h4 : ((4 : ℂ)⁻¹ * (2 ^ 2 : ℂ)) = 1 := by norm_num
    rw [h4, one_smul]
  · intro q _ hqp; simp [hqp]
  · intro hm; exact absurd (Finset.mem_univ p) hm

lemma embedPairOp_one {N : ℕ} (u w : Fin N) :
    embedPairOp u w (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) = 1 := by
  rw [← pauliStr_zero 2, embedPairOp_pauliStr]
  have h0 : embedPairPauli u w ((0 : Fin 2 → Fin 4) 0) ((0 : Fin 2 → Fin 4) 1) = 0 := by
    funext v; simp [embedPairPauli, Function.update_apply]
  rw [h0, pauliStr_zero]

lemma embedPairOp_add {N : ℕ} (u w : Fin N) (B₁ B₂ : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    embedPairOp u w (B₁ + B₂) = embedPairOp u w B₁ + embedPairOp u w B₂ := by
  unfold embedPairOp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_add, Matrix.trace_add, mul_add, add_smul]

lemma embedPairOp_smul {N : ℕ} (u w : Fin N) (c : ℂ) (B : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    embedPairOp u w (c • B) = c • embedPairOp u w B := by
  unfold embedPairOp
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_smul]
  congr 1; ring

lemma embedPairOp_sub {N : ℕ} (u w : Fin N) (B₁ B₂ : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    embedPairOp u w (B₁ - B₂) = embedPairOp u w B₁ - embedPairOp u w B₂ := by
  have h := embedPairOp_add u w (B₁ - B₂) B₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma embedPairOp_sum {N : ℕ} {γ : Type*} (u w : Fin N) (s : Finset γ)
    (f : γ → Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :
    embedPairOp u w (∑ x ∈ s, f x) = ∑ x ∈ s, embedPairOp u w (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [embedPairOp]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, embedPairOp_add, ih]

private lemma pauliStr_embedPair_mul_diag {N : ℕ} {u w : Fin N} (huw : u ≠ w) (a : Fin 4) :
    pauliStr N (embedPairPauli u w a a) =
      pauliStr N (Function.update 0 u a) * pauliStr N (Function.update 0 w a) := by
  unfold pauliStr
  rw [tensorBit_mul]
  congr 1
  funext j
  by_cases hju : j = u
  · subst hju
    simp [embedPairPauli, Function.update_of_ne huw, pauli1_zero]
  · by_cases hjw : j = w
    · subst hjw
      simp [embedPairPauli, Function.update_of_ne (Ne.symm huw), pauli1_zero]
    · simp [embedPairPauli, Function.update_of_ne hju, Function.update_of_ne hjw, pauli1_zero]

/-- Embedding the 2-qubit Heisenberg operator `spinDot 2 0 1` onto `(u, w)` yields `spinDot N u w`. -/
lemma embedPairOp_spinDot {N : ℕ} {u w : Fin N} (huw : u ≠ w) :
    embedPairOp u w (spinDot 2 ⟨0, by omega⟩ ⟨1, by omega⟩) = spinDot N u w := by
  have hheis : ∀ (m : ℕ) (i j : Fin m), i ≠ j →
      spinDot m i j = ((4 : ℂ)⁻¹) •
        (pauliStr m (embedPairPauli i j 1 1) +
         pauliStr m (embedPairPauli i j 2 2) +
         pauliStr m (embedPairPauli i j 3 3)) := fun m i j hij => by
    unfold spinDot heisenberg
    rw [pauliStr_embedPair_mul_diag hij 1, pauliStr_embedPair_mul_diag hij 2,
      pauliStr_embedPair_mul_diag hij 3,
      pauliStr_single_X, pauliStr_single_X, pauliStr_single_Y, pauliStr_single_Y,
      pauliStr_single_Z, pauliStr_single_Z]
  have h2eq : ∀ a : Fin 4, embedPairPauli (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ a a = fun _ => a := by
    intro a; funext k; fin_cases k <;> simp [embedPairPauli]
  rw [hheis 2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide), hheis N u w huw,
    h2eq 1, h2eq 2, h2eq 3,
    embedPairOp_smul, embedPairOp_add, embedPairOp_add,
    embedPairOp_pauliStr, embedPairOp_pauliStr, embedPairOp_pauliStr]

/-- **Isometry of `embedPairOp`**: Embedding a 2-qubit operator onto distinct qubits `(u, w)`
    preserves `opNormBoundGen` with constant `1`. -/
theorem opNormBoundGen_embedPairOp {N : ℕ} {u w : Fin N} (huw : u ≠ w)
    {B : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ} {M : ℝ} (hB : opNormBoundGen B M) :
    opNormBoundGen (embedPairOp u w B) M := by
  let Rest := { j : Fin N // j ≠ u ∧ j ≠ w }
  let pairBits : Fin (2 ^ N) → Fin (2 ^ 2) := fun r =>
    (bitsEquiv 2).symm (fun i => if i = 0 then bitOf r u else bitOf r w)
  let restBits : Fin (2 ^ N) → Rest → Fin 2 := fun r j => bitOf r j.1
  let splitEquiv : Fin (2 ^ N) ≃ Fin (2 ^ 2) × (Rest → Fin 2) :=
    { toFun := fun r => (pairBits r, restBits r)
      invFun := fun x =>
        (bitsEquiv N).symm (fun j =>
          if hju : j = u then bitOf x.1 0
          else if hjw : j = w then bitOf x.1 1
          else x.2 ⟨j, hju, hjw⟩)
      left_inv := fun r => by
        apply (bitsEquiv N).injective
        funext j
        let fN : Fin N → Fin 2 := fun k =>
          if hku : k = u then bitOf (pairBits r) 0
          else if hkw : k = w then bitOf (pairBits r) 1
          else restBits r ⟨k, hku, hkw⟩
        have hinv : bitOf ((bitsEquiv N).symm fN) j = fN j :=
          congr_fun ((bitsEquiv N).apply_symm_apply fN) j
        change bitOf ((bitsEquiv N).symm fN) j = bitOf r j
        rw [hinv]
        dsimp only [fN]
        by_cases hju : j = u
        · subst hju
          simp only [↓reduceDIte]
          have h2 : bitOf (pairBits r) 0 = (fun i : Fin 2 => if i = 0 then bitOf r j else bitOf r w) 0 :=
            congr_fun ((bitsEquiv 2).apply_symm_apply (fun i : Fin 2 => if i = 0 then bitOf r j else bitOf r w)) 0
          simpa using h2
        · by_cases hjw : j = w
          · subst hjw
            simp only [hju, ↓reduceDIte]
            have h2 : bitOf (pairBits r) 1 = (fun i : Fin 2 => if i = 0 then bitOf r u else bitOf r j) 1 :=
              congr_fun ((bitsEquiv 2).apply_symm_apply (fun i : Fin 2 => if i = 0 then bitOf r u else bitOf r j)) 1
            simpa using h2
          · simp [hju, hjw, restBits]
      right_inv := fun ⟨b, rest⟩ => by
        let fN : Fin N → Fin 2 := fun k =>
          if hku : k = u then bitOf b 0
          else if hkw : k = w then bitOf b 1
          else rest ⟨k, hku, hkw⟩
        apply Prod.ext
        · apply (bitsEquiv 2).injective
          funext i
          let f2 : Fin 2 → Fin 2 := fun k =>
            if k = 0 then bitOf ((bitsEquiv N).symm fN) u else bitOf ((bitsEquiv N).symm fN) w
          have h2 : bitOf ((bitsEquiv 2).symm f2) i = f2 i :=
            congr_fun ((bitsEquiv 2).apply_symm_apply f2) i
          change bitOf ((bitsEquiv 2).symm f2) i = bitOf b i
          rw [h2]
          have hu' : bitOf ((bitsEquiv N).symm fN) u = fN u :=
            congr_fun ((bitsEquiv N).apply_symm_apply fN) u
          have hw' : bitOf ((bitsEquiv N).symm fN) w = fN w :=
            congr_fun ((bitsEquiv N).apply_symm_apply fN) w
          fin_cases i
          · simp [f2, hu', fN]
          · simp [f2, hw', fN, Ne.symm huw]
        · funext ⟨j, hju, hjw⟩
          have hj' : bitOf ((bitsEquiv N).symm fN) j = fN j :=
            congr_fun ((bitsEquiv N).apply_symm_apply fN) j
          change bitOf ((bitsEquiv N).symm fN) j = rest ⟨j, hju, hjw⟩
          rw [hj']; simp [fN, hju, hjw] }
  have hentry : ∀ r c : Fin (2 ^ N),
      embedPairOp u w B r c =
        if restBits r = restBits c then B (pairBits r) (pairBits c) else 0 := by
    intro r c
    have hpauli : ∀ p : Fin 2 → Fin 4,
        pauliStr N (embedPairPauli u w (p 0) (p 1)) r c =
          pauliStr 2 p (pairBits r) (pairBits c) *
            if restBits r = restBits c then (1 : ℂ) else 0 := by
      intro p
      have hpr0 : bitOf (pairBits r) 0 = bitOf r u := by
        have h : bitOf (pairBits r) 0 = (fun i : Fin 2 => if i = 0 then bitOf r u else bitOf r w) 0 :=
          congr_fun ((bitsEquiv 2).apply_symm_apply
            (fun i : Fin 2 => if i = 0 then bitOf r u else bitOf r w)) 0
        simpa using h
      have hpr1 : bitOf (pairBits r) 1 = bitOf r w := by
        have h : bitOf (pairBits r) 1 = (fun i : Fin 2 => if i = 0 then bitOf r u else bitOf r w) 1 :=
          congr_fun ((bitsEquiv 2).apply_symm_apply
            (fun i : Fin 2 => if i = 0 then bitOf r u else bitOf r w)) 1
        simpa using h
      have hpc0 : bitOf (pairBits c) 0 = bitOf c u := by
        have h : bitOf (pairBits c) 0 = (fun i : Fin 2 => if i = 0 then bitOf c u else bitOf c w) 0 :=
          congr_fun ((bitsEquiv 2).apply_symm_apply
            (fun i : Fin 2 => if i = 0 then bitOf c u else bitOf c w)) 0
        simpa using h
      have hpc1 : bitOf (pairBits c) 1 = bitOf c w := by
        have h : bitOf (pairBits c) 1 = (fun i : Fin 2 => if i = 0 then bitOf c u else bitOf c w) 1 :=
          congr_fun ((bitsEquiv 2).apply_symm_apply
            (fun i : Fin 2 => if i = 0 then bitOf c u else bitOf c w)) 1
        simpa using h
      simp only [pauliStr, tensorBit, Matrix.of_apply, Fin.prod_univ_two, hpr0, hpr1, hpc0, hpc1]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.mul_prod_erase (Finset.univ.erase u) _
          (Finset.mem_erase.mpr ⟨Ne.symm huw, Finset.mem_univ w⟩)]
      have hpu : embedPairPauli u w (p 0) (p 1) u = p 0 := by
        simp [embedPairPauli, Function.update_of_ne huw]
      have hpw : embedPairPauli u w (p 0) (p 1) w = p 1 := by
        simp [embedPairPauli]
      rw [hpu, hpw, ← mul_assoc]
      congr 1
      have hrest_prod : ∏ j ∈ (Finset.univ.erase u).erase w,
            pauli1 (embedPairPauli u w (p 0) (p 1) j) (bitOf r j) (bitOf c j) =
          if restBits r = restBits c then (1 : ℂ) else 0 := by
        by_cases hrc : restBits r = restBits c
        · rw [ite_eq_left hrc]
          refine Finset.prod_eq_one fun j hj => ?_
          have hjw : j ≠ w := (Finset.mem_erase.mp hj).1
          have hju : j ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hbit : bitOf r j = bitOf c j := congr_fun hrc ⟨j, hju, hjw⟩
          simp [embedPairPauli, Function.update_of_ne hju, Function.update_of_ne hjw,
            pauli1_zero, hbit]
        · rw [ite_eq_right hrc]
          have hex : ∃ j : Rest, bitOf r j.1 ≠ bitOf c j.1 := by
            by_contra hall; push Not at hall; exact hrc (funext hall)
          obtain ⟨⟨j, hju, hjw⟩, hjne⟩ := hex
          refine Finset.prod_eq_zero
            (Finset.mem_erase.mpr ⟨hjw, Finset.mem_erase.mpr ⟨hju, Finset.mem_univ j⟩⟩) ?_
          simp [embedPairPauli, Function.update_of_ne hju, Function.update_of_ne hjw,
            pauli1_zero, hjne]
      exact hrest_prod
    unfold embedPairOp
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [hpauli, ← mul_assoc, ← Finset.sum_mul]
    have hB_dec := congr_fun (congr_fun (pauliStr_matrix_decomp B) (pairBits r)) (pairBits c)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hB_dec
    have h4eq : (2 ^ 2 : ℂ) = (4 : ℂ) := by norm_num
    rw [h4eq] at hB_dec
    rw [← hB_dec]
    split_ifs <;> simp
  refine ⟨hB.1, fun v => ?_⟩
  let vSlice : (Rest → Fin 2) → Fin (2 ^ 2) → ℂ := fun rest b => v (splitEquiv.symm (b, rest))
  have hact : ∀ (b : Fin (2 ^ 2)) (rest : Rest → Fin 2),
      (embedPairOp u w B *ᵥ v) (splitEquiv.symm (b, rest)) = (B *ᵥ vSlice rest) b := by
    intro b rest
    simp only [mulVec, dotProduct]
    rw [← splitEquiv.symm.sum_comp]
    rw [Fintype.sum_prod_type]
    have hpair_r : pairBits (splitEquiv.symm (b, rest)) = b :=
      congrArg Prod.fst (splitEquiv.apply_symm_apply (b, rest))
    have hrest_r : restBits (splitEquiv.symm (b, rest)) = rest :=
      congrArg Prod.snd (splitEquiv.apply_symm_apply (b, rest))
    have hinner : ∀ b' : Fin (2 ^ 2),
        ∑ rest' : Rest → Fin 2,
          embedPairOp u w B (splitEquiv.symm (b, rest)) (splitEquiv.symm (b', rest')) *
            v (splitEquiv.symm (b', rest')) =
        B b b' * vSlice rest b' := fun b' => by
      have hterm : ∀ rest' : Rest → Fin 2,
          embedPairOp u w B (splitEquiv.symm (b, rest)) (splitEquiv.symm (b', rest')) *
            v (splitEquiv.symm (b', rest')) =
          if rest = rest' then B b b' * vSlice rest b' else 0 := fun rest' => by
        rw [hentry, hpair_r, hrest_r]
        have hp' : pairBits (splitEquiv.symm (b', rest')) = b' :=
          congrArg Prod.fst (splitEquiv.apply_symm_apply (b', rest'))
        have hr' : restBits (splitEquiv.symm (b', rest')) = rest' :=
          congrArg Prod.snd (splitEquiv.apply_symm_apply (b', rest'))
        rw [hp', hr']
        by_cases hrr : rest = rest'
        · subst hrr; simp [vSlice]
        · simp [hrr]
      simp_rw [hterm]
      rw [Finset.sum_eq_single rest]
      · simp
      · intro rest' _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ rest) hm
    simp_rw [hinner]
  have hns_L : normSqG (embedPairOp u w B *ᵥ v) =
      ∑ rest : Rest → Fin 2, normSqG (B *ᵥ vSlice rest) := by
    unfold normSqG
    rw [← splitEquiv.symm.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun rest _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hact b rest]
  have hns_R : normSqG v = ∑ rest : Rest → Fin 2, normSqG (vSlice rest) := by
    unfold normSqG
    rw [← splitEquiv.symm.sum_comp, Fintype.sum_prod_type_right]
  rw [hns_L, hns_R, Finset.mul_sum]
  exact Finset.sum_le_sum fun rest _ => hB.2 (vSlice rest)

/-! ### Normalized Logical Filter Operator `M_t^log` & Link to `PauliCluster.linearizedOp` -/

/-- Normalized logical filter operator `M_t^log = (Tr A / 2^N)⁻¹ • Tr_anc(A)` (Section 6.3). -/
def logicalFilterOp {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ) : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  (A.trace / (2 ^ N : ℂ))⁻¹ • partialTraceRight A

/-- Exact identity connecting `PauliCluster.linearizedOp` to `(M_B^log - M_{2B}^log) / B`. -/
theorem linearizedOp_eq_sub_logicalFilterOp {N : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α]
    {H : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH : H.IsHermitian)
    {B : ℝ} (hB : 0 < B) :
    linearizedOp hH B =
      (((B : ℝ) : ℂ)⁻¹) •
        (logicalFilterOp (hermExp hH B) - logicalFilterOp (hermExp hH (2 * B))) := by
  set ZB := partFn hH B
  set Z2B := partFn hH (2 * B)
  have hZB_pos : 0 < ZB := partFn_pos hH B
  have hZ2B_pos : 0 < Z2B := partFn_pos hH (2 * B)
  have hA_eq : filterA hH B = (((ZB / Z2B : ℝ) : ℂ)) • hermExp hH B :=
    filterA_eq_smul_hermExp hH hB
  have hA2_eq : filterA hH B * filterA hH B =
      (((ZB / Z2B : ℝ) ^ 2 : ℝ) : ℂ) • hermExp hH (2 * B) := by
    rw [hA_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, ← sq,
      ← hermExp_add, ← two_mul]
  have htr_exp : ∀ t : ℝ, (hermExp hH t).trace = ((partFn hH t : ℝ) : ℂ) := fun t => by
    unfold hermExp partFn
    rw [hermFunGen_trace, Complex.ofReal_sum]
  have hr_eq : filterRatio hH B = (ZB / Z2B) * ZB / (2 ^ N : ℝ) := by
    unfold filterRatio
    rw [hA_eq, Matrix.trace_smul, smul_eq_mul, htr_exp B, ← Complex.ofReal_mul, Complex.ofReal_re]
  unfold linearizedOp logicalFilterOp
  rw [partialTraceRight_sub, hA2_eq, hA_eq, partialTraceRight_smul, partialTraceRight_smul,
    htr_exp B, htr_exp (2 * B), hr_eq, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
  have h2ne : (2 ^ N : ℝ) ≠ 0 := pow_ne_zero N (by norm_num)
  have hBne : B ≠ 0 := hB.ne'
  have hZBne : ZB ≠ 0 := hZB_pos.ne'
  have hZ2Bne : Z2B ≠ 0 := hZ2B_pos.ne'
  congr 1
  · congr 1
    have hc : ((B * ((ZB / Z2B) * ZB / (2 ^ N : ℝ)))⁻¹ * (ZB / Z2B) : ℝ) =
        B⁻¹ * (ZB / (2 ^ N : ℝ))⁻¹ := by
      field_simp [hBne, hZBne, hZ2Bne, h2ne]
    exact_mod_cast hc
  · congr 1
    have hc : ((B * ((ZB / Z2B) * ZB / (2 ^ N : ℝ)))⁻¹ * (ZB / Z2B) ^ 2 : ℝ) =
        B⁻¹ * (Z2B / (2 ^ N : ℝ))⁻¹ := by
      field_simp [hBne, hZBne, hZ2Bne, h2ne]
    exact_mod_cast hc

/-- Exact `M_log = 1 + S⁻¹ • U` representation from normalized local arrays `Tnorm`. -/
lemma logicalFilterOp_eq_one_add_inv_smul {N : ℕ} {α E H : Type*}
    [Fintype α] [DecidableEq α] [Fintype E] [DecidableEq E] [Fintype H]
    (src dst : E → Fin N)
    (A : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ)
    (T : ∀ v : Fin N, Fin 4 → (Inc src dst v → H) → ℂ)
    (q : H → ℝ) (W : E → Matrix H H ℝ)
    (hq0 : ∀ v : Fin N, allQVal (T v 0) q ≠ 0)
    (htr : ∀ P : Fin N → Fin 4,
      ((pauliStr N P ⊗ₖ (1 : Matrix α α ℂ)) * A).trace =
        contractNet src dst (fun v => T v (P v)) W)
    (hS_ne : contractNet src dst (fun v => (allQVal (T v 0) q)⁻¹ • T v 0) W ≠ 0) :
    let Tnorm : ∀ v : Fin N, Fin 4 → (Inc src dst v → H) → ℂ :=
      fun v p => (allQVal (T v 0) q)⁻¹ • T v p
    let S := contractNet src dst (fun v => Tnorm v 0) W
    let U := ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0,
      contractNet src dst (fun v => Tnorm v (P v)) W • pauliStr N P
    logicalFilterOp A = 1 + S⁻¹ • U := by
  intro Tnorm S U
  set Cprod : ℂ := ∏ v : Fin N, allQVal (T v 0) q
  have hCprod_ne : Cprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => hq0 v
  have hnet_scale : ∀ P : Fin N → Fin 4,
      contractNet src dst (fun v => T v (P v)) W =
        Cprod * contractNet src dst (fun v => Tnorm v (P v)) W := fun P => by
    have h1 : contractNet src dst (fun v => Tnorm v (P v)) W =
        (∏ v : Fin N, (allQVal (T v 0) q)⁻¹) * contractNet src dst (fun v => T v (P v)) W :=
      contractNet_smul_vertex src dst (fun v => (allQVal (T v 0) q)⁻¹) (fun v => T v (P v)) W
    rw [h1, ← mul_assoc, Finset.prod_inv_distrib, mul_inv_cancel₀ hCprod_ne, one_mul]
  have htrA : A.trace = Cprod * S := by
    have h0 := htr 0
    rw [pauliStr_zero, Matrix.one_kronecker_one, Matrix.one_mul] at h0
    rw [h0]; exact hnet_scale 0
  have h2ne : (2 ^ N : ℂ) ≠ 0 := pow_ne_zero N (by norm_num)
  unfold logicalFilterOp
  rw [partialTraceRight_pauli_decomp A, Finset.smul_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N → Fin 4)), pauliStr_zero]
  have hcoeff : ∀ P : Fin N → Fin 4,
      (A.trace / (2 ^ N : ℂ))⁻¹ * ((2 ^ N : ℂ)⁻¹ * ((pauliStr N P ⊗ₖ (1 : Matrix α α ℂ)) * A).trace) =
        S⁻¹ * contractNet src dst (fun v => Tnorm v (P v)) W := fun P => by
    rw [htr P, htrA, hnet_scale P]
    field_simp [h2ne, hCprod_ne, hS_ne]
  simp_rw [smul_smul, hcoeff]
  have h0_eq : (A.trace / (2 ^ N : ℂ))⁻¹ *
      ((2 ^ N : ℂ)⁻¹ * (((1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ (1 : Matrix α α ℂ)) * A).trace) = 1 := by
    rw [Matrix.one_kronecker_one, Matrix.one_mul, htrA]
    field_simp [h2ne, hCprod_ne, hS_ne]
    exact div_self hS_ne
  rw [h0_eq, one_smul]
  congr 1
  dsimp only [U]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun P _ => (smul_smul _ _ _).symm

/-! ### Exact Single-Remainder Matching & Multi-Wire Bound (Section 6.4) -/

/-- Exact single-wire contraction value between two local arrays `Tu, Tw` joined on legs `(pu, pw)`
    by remainder matrix `De`, with `q` on all remaining legs. -/
def singleWirePairVal {H Iu Iw : Type*} [Fintype H] [Fintype Iu] [DecidableEq Iu]
    [Fintype Iw] [DecidableEq Iw]
    (Tu : (Iu → H) → ℂ) (Tw : (Iw → H) → ℂ)
    (pu : Iu) (pw : Iw) (De : Matrix H H ℝ) (q : H → ℝ) : ℂ :=
  ∑ gu : Iu → H, ∑ gw : Iw → H,
    Tu gu * Tw gw * ((De (gu pu) (gw pw) : ℝ) : ℂ) *
    (∏ p ∈ Finset.univ.erase pu, ((q (gu p) : ℝ) : ℂ)) *
    (∏ p ∈ Finset.univ.erase pw, ((q (gw p) : ℝ) : ℂ))

/-- **Exact Single-Remainder Match**: For `F = {e}` and any arrays `T` with `allQVal (T v) q = 1`
    outside `{src e, dst e}`, `contractSubset src dst T q D {e}` equals `singleWirePairVal`. -/
theorem contractSubset_singleton_eq_singleWirePairVal {N : ℕ} {E H : Type*}
    [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
    {src dst : E → Fin N} (hsimple : ∀ e' : E, src e' ≠ dst e')
    (T : ∀ v : Fin N, (Inc src dst v → H) → ℂ)
    (q : H → ℝ) (D : E → Matrix H H ℝ) (e : E)
    (hunt : ∀ v : Fin N, v ≠ src e → v ≠ dst e → allQVal (T v) q = 1) :
    contractSubset src dst T q D {e} =
      singleWirePairVal (T (src e)) (T (dst e))
        ⟨(e, false), rfl⟩ ⟨(e, true), rfl⟩ (D e) q := by
  obtain ⟨σ, u, v, _, _, _, _, hD_svd⟩ := exists_svd_real (D e)
  set pu : Inc src dst (src e) := ⟨(e, false), rfl⟩
  set pw : Inc src dst (dst e) := ⟨(e, true), rfl⟩
  have hstep1 : contractSubset src dst T q D {e} =
      ∑ k : H, ((σ k : ℝ) : ℂ) *
        contractNet src dst T (fun e' => if e' = e then outerR (u k) (v k) else outerR q q) := by
    unfold contractSubset contractNet
    have hprod : ∀ η : E → H × H,
        ∏ e' : E, (((if e' ∈ ({e} : Finset E) then D e' else outerR q q) (η e').1 (η e').2 : ℝ) : ℂ) =
        ∑ k : H, ((σ k : ℝ) : ℂ) *
          ∏ e' : E, (((if e' = e then outerR (u k) (v k) else outerR q q) (η e').1 (η e').2 : ℝ) : ℂ) := by
      intro η
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
      simp only [Finset.mem_singleton, ↓reduceIte]
      rw [hD_svd]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum,
        Complex.ofReal_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc]
      congr 1
      symm
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun e' he' => by
        simp [Finset.ne_of_mem_erase he']
    simp_rw [hprod, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun η _ => by ring
  rw [hstep1]
  have houter_k : ∀ k : H,
      contractNet src dst T (fun e' => if e' = e then outerR (u k) (v k) else outerR q q) =
        evalTensor (T (src e)) (Function.update (fun _ => q) pu (u k)) *
        evalTensor (T (dst e)) (Function.update (fun _ => q) pw (v k)) := by
    intro k
    have hfun : (fun e' : E => if e' = e then outerR (u k) (v k) else outerR q q) =
        fun e' => outerR (if e' = e then u k else q) (if e' = e then v k else q) := by
      funext e'; split_ifs <;> rfl
    rw [hfun, contractNet_outerR]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (src e)),
      ← Finset.mul_prod_erase (Finset.univ.erase (src e)) _
        (Finset.mem_erase.mpr ⟨(hsimple e).symm, Finset.mem_univ (dst e)⟩)]
    have hrest1 : ∏ x ∈ (Finset.univ.erase (src e)).erase (dst e),
        evalTensor (T x) (legVec src dst (fun e' => if e' = e then u k else q)
          (fun e' => if e' = e then v k else q) x) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      have hxd : x ≠ dst e := (Finset.mem_erase.mp hx).1
      have hxs : x ≠ src e := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hleg : legVec src dst (fun e' => if e' = e then u k else q)
            (fun e' => if e' = e then v k else q) x = fun _ => q := by
        funext p
        have hne : p.1.1 ≠ e := by
          intro hpe
          have hp2 := p.2
          cases hb : p.1.2
          · simp only [endVertex, hb, Bool.false_eq_true, ↓reduceIte, hpe] at hp2
            exact hxs hp2.symm
          · simp only [endVertex, hb, ↓reduceIte, hpe] at hp2
            exact hxd hp2.symm
        cases hb : p.1.2 <;> simp [legVec, hb, hne]
      rw [hleg]; exact hunt x hxs hxd
    have hleg_u : legVec src dst (fun e' => if e' = e then u k else q)
          (fun e' => if e' = e then v k else q) (src e) =
        Function.update (fun _ => q) pu (u k) := by
      funext p
      by_cases hp : p = pu
      · subst hp; rw [Function.update_self]; simp [legVec, pu]
      · have hne : p.1.1 ≠ e := fun heq => hp (inc_edge_injective hsimple (src e) heq)
        rw [Function.update_of_ne hp]
        cases hb : p.1.2 <;> simp [legVec, hb, hne]
    have hleg_w : legVec src dst (fun e' => if e' = e then u k else q)
          (fun e' => if e' = e then v k else q) (dst e) =
        Function.update (fun _ => q) pw (v k) := by
      funext p
      by_cases hp : p = pw
      · subst hp; rw [Function.update_self]; simp [legVec, pw]
      · have hne : p.1.1 ≠ e := fun heq => hp (inc_edge_injective hsimple (dst e) heq)
        rw [Function.update_of_ne hp]
        cases hb : p.1.2 <;> simp [legVec, hb, hne]
    rw [hrest1, mul_one, hleg_u, hleg_w]
  simp_rw [houter_k]
  unfold evalTensor singleWirePairVal
  have hexp_k : ∀ k : H,
      ((σ k : ℝ) : ℂ) *
        (∑ gu : Inc src dst (src e) → H, T (src e) gu *
          ∏ p : Inc src dst (src e), ((Function.update (fun _ => q) pu (u k) p (gu p) : ℝ) : ℂ)) *
        (∑ gw : Inc src dst (dst e) → H, T (dst e) gw *
          ∏ p : Inc src dst (dst e), ((Function.update (fun _ => q) pw (v k) p (gw p) : ℝ) : ℂ)) =
      ∑ gu : Inc src dst (src e) → H, ∑ gw : Inc src dst (dst e) → H,
        T (src e) gu * T (dst e) gw * (((σ k * (u k (gu pu) * v k (gw pw)) : ℝ) : ℂ)) *
        (∏ p ∈ Finset.univ.erase pu, ((q (gu p) : ℝ) : ℂ)) *
        (∏ p ∈ Finset.univ.erase pw, ((q (gw p) : ℝ) : ℂ)) := by
    intro k
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun gu _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun gw _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ pu),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ pw),
      Function.update_self, Function.update_self]
    have hqu : ∏ p ∈ Finset.univ.erase pu,
          ((Function.update (fun _ => q) pu (u k) p (gu p) : ℝ) : ℂ) =
        ∏ p ∈ Finset.univ.erase pu, ((q (gu p) : ℝ) : ℂ) :=
      Finset.prod_congr rfl fun p hp => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
    have hqw : ∏ p ∈ Finset.univ.erase pw,
          ((Function.update (fun _ => q) pw (v k) p (gw p) : ℝ) : ℂ) =
        ∏ p ∈ Finset.univ.erase pw, ((q (gw p) : ℝ) : ℂ) :=
      Finset.prod_congr rfl fun p hp => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
    rw [hqu, hqw, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  have hmul_assoc : ∀ k : H,
      ((σ k : ℝ) : ℂ) *
        ((∑ gu : Inc src dst (src e) → H, T (src e) gu *
          ∏ p : Inc src dst (src e), ((Function.update (fun _ => q) pu (u k) p (gu p) : ℝ) : ℂ)) *
        (∑ gw : Inc src dst (dst e) → H, T (dst e) gw *
          ∏ p : Inc src dst (dst e), ((Function.update (fun _ => q) pw (v k) p (gw p) : ℝ) : ℂ))) =
      ((σ k : ℝ) : ℂ) *
        (∑ gu : Inc src dst (src e) → H, T (src e) gu *
          ∏ p : Inc src dst (src e), ((Function.update (fun _ => q) pu (u k) p (gu p) : ℝ) : ℂ)) *
        (∑ gw : Inc src dst (dst e) → H, T (dst e) gw *
          ∏ p : Inc src dst (dst e), ((Function.update (fun _ => q) pw (v k) p (gw p) : ℝ) : ℂ)) :=
    fun _ => (mul_assoc _ _ _).symm
  simp_rw [hmul_assoc, hexp_k]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun gu _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun gw _ => ?_
  have hsvd_entry : ((D e (gu pu) (gw pw) : ℝ) : ℂ) =
      ∑ k : H, ((σ k * (u k (gu pu) * v k (gw pw)) : ℝ) : ℂ) := by
    rw [hD_svd]
    simp [outerR, Complex.ofReal_sum]
  rw [hsvd_entry, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]

/-- The single-remainder logical operator contributed by an intact edge `e` (embedded onto
    `{src e, dst e}`). -/
def singleWireOp {N : ℕ} {E H : Type*} [Fintype E] [DecidableEq E] [Fintype H]
    (src dst : E → Fin N)
    (Tnorm : ∀ v : Fin N, Fin 4 → (Inc src dst v → H) → ℂ)
    (q : H → ℝ) (D : E → Matrix H H ℝ) (e : E) : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  ∑ p ∈ (Finset.univ : Finset (Fin 2 → Fin 4)).erase 0,
    (singleWirePairVal (Tnorm (src e) (p 0)) (Tnorm (dst e) (p 1))
      ⟨(e, false), rfl⟩ ⟨(e, true), rfl⟩ (D e) q) •
      pauliStr N (embedPairPauli (src e) (dst e) (p 0) (p 1))

/-- **Multi-Wire Bound Against Single-Remainder Operators (Section 6.4)**:
    For normalized local arrays `Tnorm` with `allQVal (Tnorm v 0) q = 1`, half-turn equivariance
    for `p ≠ 0`, `vecNormC (Tnorm v p) ≤ C_n` (`1 ≤ C_n`), degree `≤ 3`, wire remainders `D e`
    with `traceNormR (D e) ≤ δ₀`, cut wires having vanishing odd part, and intact wires having
    odd-part trace norm `≤ δ_odd`, assuming `16 * |E| * C_n² * δ₀ ≤ 1/2`:
    - `‖S - 1‖ ≤ 2 * |E| * C_n² * δ₀ ≤ 1/2` (so `S ≠ 0`)
    - `opNormBoundGen (S⁻¹ • U - ∑_{e intact} singleWireOp e) (3136 * |E|² * C_n⁴ * δ₀ * δ_odd)`. -/
theorem multiwire_Mlog_sub_singleSum_bound {N : ℕ} {E H : Type*}
    [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
    {src dst : E → Fin N} (hsimple : ∀ e : E, src e ≠ dst e)
    (hdeg : ∀ v : Fin N, Fintype.card (Inc src dst v) ≤ 3)
    (Tnorm : ∀ v : Fin N, Fin 4 → (Inc src dst v → H) → ℂ)
    (q : H → ℝ) (hq : vecNormSqR q = 1)
    (S_half : Fin 3 → H → ℝ)
    (hS_sq : ∀ α h, (S_half α h) ^ 2 = 1)
    (hSq : ∀ α h, S_half α h * q h = q h)
    (hT_q0 : ∀ v : Fin N, allQVal (Tnorm v 0) q = 1)
    (hT_odd : ∀ (v : Fin N) (p : Fin 4), p ≠ 0 →
      ∃ α : Fin 3, ∀ g : Inc src dst v → H,
        (∏ i : Inc src dst v, ((S_half α (g i) : ℝ) : ℂ)) * Tnorm v p g = -Tnorm v p g)
    (x : E → Bool) (D : E → Matrix H H ℝ)
    {C_n δ₀ δ_odd : ℝ} (hCn1 : 1 ≤ C_n) (hδ₀ : 0 ≤ δ₀) (hδ_odd : 0 ≤ δ_odd)
    (hT_norm : ∀ (v : Fin N) (p : Fin 4), vecNormC (Tnorm v p) ≤ C_n)
    (hD0 : ∀ e : E, traceNormR (D e) ≤ δ₀)
    (hDodd : ∀ (e : E) (α : Fin 3) (b : Bool), x e = true →
      traceNormR (sideOddProj b (S_half α) (D e)) ≤ δ_odd)
    (hDcut : ∀ (e : E) (α : Fin 3) (b : Bool), x e = false →
      sideOddProj b (S_half α) (D e) = 0)
    (hsmall : 16 * (Fintype.card E : ℝ) * C_n ^ 2 * δ₀ ≤ 1 / 2) :
    let W := fun e => outerR q q + D e
    let S := contractNet src dst (fun v => Tnorm v 0) W
    let U := ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0,
      contractNet src dst (fun v => Tnorm v (P v)) W • pauliStr N P
    S ≠ 0 ∧
    ‖S - 1‖ ≤ 2 * (Fintype.card E : ℝ) * C_n ^ 2 * δ₀ ∧
    opNormBoundGen
      (S⁻¹ • U - ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
        singleWireOp src dst Tnorm q D e)
      (3136 * (Fintype.card E : ℝ) ^ 2 * C_n ^ 4 * δ₀ * δ_odd) := by
  intro W S U
  set m := Fintype.card E
  have hCn0 : 0 ≤ C_n := le_trans (by norm_num) hCn1
  have hT_qp : ∀ (v : Fin N) (p : Fin 4), p ≠ 0 → allQVal (Tnorm v p) q = 0 := fun v p hp => by
    obtain ⟨α, hα⟩ := hT_odd v p hp
    exact allQVal_eq_zero_of_halfTurn_odd (Tnorm v p) q (S_half α) (hSq α) hα
  have hDodd_all : ∀ (e : E) (α : Fin 3) (b : Bool),
      traceNormR (sideOddProj b (S_half α) (D e)) ≤ δ_odd := fun e α b => by
    cases hx : x e
    · rw [hDcut e α b hx, traceNormR_zero]; exact hδ_odd
    · exact hDodd e α b hx
  -- Step 1: Bound `‖S - 1‖ ≤ 2 * m * C_n² * δ₀ ≤ 1/2`.
  have hS_bound : ‖S - 1‖ ≤ 2 * (m : ℝ) * C_n ^ 2 * δ₀ := by
    have h1 := normalized_scalar_contraction_bound src dst (fun v => Tnorm v 0) q hq D hδ₀ hD0
      hT_q0 (fun v => hT_norm v 0)
    rw [max_eq_right hCn1] at h1
    have hmu : (m : ℝ) * (C_n ^ 2 * δ₀) ≤ 1 / 2 := by nlinarith [sq_nonneg C_n]
    have h2 := one_add_pow_sub_one_le (mul_nonneg (sq_nonneg C_n) hδ₀) hmu
    linarith
  have hS_half_le : ‖S - 1‖ ≤ 1 / 2 := by nlinarith [sq_nonneg C_n]
  have hS_ge : 1 / 2 ≤ ‖S‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖S‖ + ‖S - 1‖ := by
      calc ‖(1 : ℂ)‖ = ‖S - (S - 1)‖ := by ring_nf
        _ ≤ ‖S‖ + ‖S - 1‖ := norm_sub_le _ _
    rw [norm_one] at htri
    linarith
  have hS_ne : S ≠ 0 := by intro h0; rw [h0, norm_zero] at hS_ge; linarith
  have hSinv_norm : ‖S⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    have hpos : (0 : ℝ) < ‖S‖ := by linarith
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hS_ge
    simpa using h1
  have hSinv_sub : ‖S⁻¹ - 1‖ ≤ 4 * (m : ℝ) * C_n ^ 2 * δ₀ := by
    have heq : S⁻¹ - 1 = S⁻¹ * (1 - S) := by field_simp [hS_ne]
    rw [heq, norm_mul, norm_sub_rev]
    calc ‖S⁻¹‖ * ‖S - 1‖ ≤ 2 * (2 * (m : ℝ) * C_n ^ 2 * δ₀) :=
          mul_le_mul hSinv_norm hS_bound (norm_nonneg _) (by norm_num)
      _ = 4 * (m : ℝ) * C_n ^ 2 * δ₀ := by ring
  -- Step 2: Decompose `U = U₁ + U₂` where `U₁ = ∑_{e intact} singleWireOp e` and `U₂` has `|F| ≥ 2`.
  let U₁ : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
    ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
      singleWireOp src dst Tnorm q D e
  let U₂ : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
    ∑ F ∈ (Finset.univ : Finset (Finset E)).filter (fun F => 2 ≤ F.card),
      ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0,
        contractSubset src dst (fun v => Tnorm v (P v)) q D F • pauliStr N P
  -- Single-edge equality: for every `e : E`, summing `contractSubset ... {e} • pauliStr N P` over `P ≠ 0`
  -- gives `singleWireOp e` if `x e = true` and `0` if `x e = false`!
  have hsingle_sum : ∀ e : E,
      (∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0,
        contractSubset src dst (fun v => Tnorm v (P v)) q D {e} • pauliStr N P) =
      if x e = true then singleWireOp src dst Tnorm q D e else 0 := by
    intro e
    by_cases hxe : x e = true
    · rw [ite_eq_left hxe]
      unfold singleWireOp
      let suppE := ((Finset.univ : Finset (Fin N → Fin 4)).erase 0).filter
        (fun P => ∀ v, v ≠ src e → v ≠ dst e → P v = 0)
      have hfilt : ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0,
            contractSubset src dst (fun v => Tnorm v (P v)) q D {e} • pauliStr N P =
          ∑ P ∈ suppE,
            contractSubset src dst (fun v => Tnorm v (P v)) q D {e} • pauliStr N P := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun P hP hnot => ?_
        have hex : ∃ v : Fin N, v ≠ src e ∧ v ≠ dst e ∧ P v ≠ 0 := by
          by_contra hall; push Not at hall
          exact hnot (Finset.mem_filter.mpr ⟨hP, hall⟩)
        obtain ⟨v, hvs, hvd, hPv⟩ := hex
        have hv_not : v ∉ touched src dst {e} := by
          simp [touched, hvs, hvd]
        rw [contractSubset_eq_zero_of_untouched_allQVal_zero src dst
          (fun w => Tnorm w (P w)) q hq D {e} hv_not (hT_qp v (P v) hPv), zero_smul]
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun p _ => embedPairPauli (src e) (dst e) (p 0) (p 1)) ?_ ?_ ?_ ?_
      · intro p hp
        have hpne : p ≠ 0 := Finset.ne_of_mem_erase hp
        have hne0 : embedPairPauli (src e) (dst e) (p 0) (p 1) ≠ 0 := by
          intro h0
          obtain ⟨h00, h01⟩ := (embedPairPauli_eq_zero_iff (hsimple e) (p 0) (p 1)).mp h0
          apply hpne; funext i; fin_cases i <;> assumption
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩, ?_⟩
        intro v hvs hvd
        simp [embedPairPauli, Function.update_of_ne hvs, Function.update_of_ne hvd]
      · intro p₁ _ p₂ _ heq; exact embedPairPauli_injective (hsimple e) heq
      · intro P hP
        obtain ⟨hPne, hPsupp⟩ := Finset.mem_filter.mp hP
        let p : Fin 2 → Fin 4 := fun i => if i = 0 then P (src e) else P (dst e)
        have hpne : p ≠ 0 := by
          intro hp0
          apply Finset.ne_of_mem_erase hPne
          funext v
          by_cases hvs : v = src e
          · subst hvs; simpa [p] using congr_fun hp0 0
          · by_cases hvd : v = dst e
            · subst hvd; simpa [p] using congr_fun hp0 1
            · exact hPsupp v hvs hvd
        refine ⟨p, Finset.mem_erase.mpr ⟨hpne, Finset.mem_univ p⟩, ?_⟩
        funext v
        by_cases hvs : v = src e
        · subst hvs; simp [embedPairPauli, Function.update_of_ne (hsimple e), p]
        · by_cases hvd : v = dst e
          · subst hvd; simp [embedPairPauli, p]
          · simp [embedPairPauli, Function.update_of_ne hvs, Function.update_of_ne hvd,
              (hPsupp v hvs hvd).symm]
      · intro p _
        congr 1
        have heq := contractSubset_singleton_eq_singleWirePairVal hsimple
          (fun v => Tnorm v (embedPairPauli (src e) (dst e) (p 0) (p 1) v)) q D e
          (fun v hvs hvd => by
            simp [embedPairPauli, Function.update_of_ne hvs, Function.update_of_ne hvd, hT_q0 v])
        rw [heq]
        simp only [embedPairPauli, Function.update_of_ne (hsimple e), Function.update_self]
    · have hxf : x e = false := Bool.eq_false_iff.mpr hxe
      rw [ite_eq_right hxe]
      refine Finset.sum_eq_zero fun P hP => ?_
      have hPne : P ≠ 0 := Finset.ne_of_mem_erase hP
      have hex : ∃ v : Fin N, P v ≠ 0 := by
        by_contra hall; push Not at hall; exact hPne (funext hall)
      obtain ⟨v, hv⟩ := hex
      obtain ⟨α, hα⟩ := hT_odd v (P v) hv
      have h0 : contractSubset src dst (fun w => Tnorm w (P w)) q D {e} = 0 := by
        refine contractSubset_eq_zero_of_all_incident_odd_zero hsimple
          (fun w => Tnorm w (P w)) q hq D {e} v (S_half α) (hS_sq α) (hSq α) hα ?_
        intro p hp
        have hpe : p.1.1 = e := Finset.mem_singleton.mp hp
        rw [hpe]
        exact hDcut e α p.1.2 hxf
      rw [h0, zero_smul]
  have hU_eq : U = U₁ + U₂ := by
    dsimp only [U, U₁, U₂]
    have hexp : ∀ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0,
        contractNet src dst (fun v => Tnorm v (P v)) W • pauliStr N P =
        ∑ F : Finset E, contractSubset src dst (fun v => Tnorm v (P v)) q D F • pauliStr N P := by
      intro P _
      dsimp only [W]
      rw [contractNet_subset_expansion, Finset.sum_smul]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    have hpart : (Finset.univ : Finset (Finset E)) =
        {∅} ∪ (Finset.univ.filter fun F : Finset E => F.card = 1) ∪
          (Finset.univ.filter fun F : Finset E => 2 ≤ F.card) := by
      ext F
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        true_and, true_iff]
      by_cases h0 : F.card = 0
      · exact Or.inl (Or.inl (Finset.card_eq_zero.mp h0))
      · by_cases h1 : F.card = 1
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (by omega)
    have hd1 : Disjoint ({∅} : Finset (Finset E))
        (Finset.univ.filter fun F : Finset E => F.card = 1) := by
      rw [Finset.disjoint_left]; intro F h1 h2
      rw [Finset.mem_singleton] at h1; subst h1
      have := (Finset.mem_filter.mp h2).2; simp at this
    have hd2 : Disjoint ({∅} ∪ Finset.univ.filter fun F : Finset E => F.card = 1)
        (Finset.univ.filter fun F : Finset E => 2 ≤ F.card) := by
      rw [Finset.disjoint_left]; intro F h1 h2
      have hc2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h0 | h1'
      · rw [Finset.mem_singleton] at h0; subst h0; simp at hc2
      · have := (Finset.mem_filter.mp h1').2; omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    have hemp : ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0,
        contractSubset src dst (fun v => Tnorm v (P v)) q D ∅ • pauliStr N P = 0 := by
      refine Finset.sum_eq_zero fun P hP => ?_
      have hPne : P ≠ 0 := Finset.ne_of_mem_erase hP
      have hex : ∃ v : Fin N, P v ≠ 0 := by
        by_contra hall; push Not at hall; exact hPne (funext hall)
      obtain ⟨v, hv⟩ := hex
      rw [contractSubset_empty, Finset.prod_eq_zero (Finset.mem_univ v) (hT_qp v (P v) hv),
        zero_smul]
    rw [hemp, zero_add]
    congr 1
    have hbij : (Finset.univ.filter (fun F : Finset E => F.card = 1)) =
        Finset.univ.image (fun e : E => ({e} : Finset E)) := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.card_eq_one]
      exact ⟨fun ⟨e, h⟩ => ⟨e, h.symm⟩, fun ⟨e, h⟩ => ⟨e, h.symm⟩⟩
    rw [hbij, Finset.sum_image (fun e₁ _ e₂ _ h => Finset.singleton_injective h)]
    simp_rw [hsingle_sum, ← Finset.sum_filter]
  -- Step 3: Bound `U₁` (`≤ 16 * m * C_n² * δ_odd`).
  have hU₁_bound : opNormBoundGen U₁ (16 * (m : ℝ) * C_n ^ 2 * δ_odd) := by
    have hedge : ∀ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
        opNormBoundGen (singleWireOp src dst Tnorm q D e) (16 * C_n ^ 2 * δ_odd) := by
      intro e he
      have hxe : x e = true := (Finset.mem_filter.mp he).2
      have hs := hsingle_sum e
      rw [ite_eq_left hxe] at hs
      rw [← hs]
      -- Bound each `P ≠ 0` supported on `{src e, dst e}`.
      let suppE := ((Finset.univ : Finset (Fin N → Fin 4)).erase 0).filter
        (fun P => ∀ v, v ≠ src e → v ≠ dst e → P v = 0)
      have hfilt : ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0,
            contractSubset src dst (fun v => Tnorm v (P v)) q D {e} • pauliStr N P =
          ∑ P ∈ suppE,
            contractSubset src dst (fun v => Tnorm v (P v)) q D {e} • pauliStr N P := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun P hP hnot => ?_
        have hex : ∃ v : Fin N, v ≠ src e ∧ v ≠ dst e ∧ P v ≠ 0 := by
          by_contra hall; push Not at hall; exact hnot (Finset.mem_filter.mpr ⟨hP, hall⟩)
        obtain ⟨v, hvs, hvd, hPv⟩ := hex
        have hv_not : v ∉ touched src dst {e} := by simp [touched, hvs, hvd]
        rw [contractSubset_eq_zero_of_untouched_allQVal_zero src dst
          (fun w => Tnorm w (P w)) q hq D {e} hv_not (hT_qp v (P v) hPv), zero_smul]
      rw [hfilt]
      refine opNormBoundGen_mono
        (opNormBoundGen_sum suppE _ (fun _ => C_n ^ 2 * δ_odd) fun P hP => ?_) ?_
      · obtain ⟨hPne, hPsupp⟩ := Finset.mem_filter.mp hP
        have hex : ∃ v : Fin N, (v = src e ∨ v = dst e) ∧ P v ≠ 0 := by
          by_contra hall; push Not at hall
          apply Finset.ne_of_mem_erase hPne; funext v
          by_cases hvs : v = src e
          · exact hall v (Or.inl hvs)
          · by_cases hvd : v = dst e
            · exact hall v (Or.inr hvd)
            · exact hPsupp v hvs hvd
        obtain ⟨v, hv_end, hPv⟩ := hex
        obtain ⟨α, hα⟩ := hT_odd v (P v) hPv
        have hb := norm_contractSubset_singleton_odd_le hsimple
          (fun w => Tnorm w (P w)) q hq D e v hv_end (S_half α) (hS_sq α) (hSq α) hα
          (fun b => hDodd_all e α b)
        have hunt1 : ∏ v' ∈ Finset.univ \ touched src dst {e}, ‖allQVal (Tnorm v' (P v')) q‖ = 1 := by
          refine Finset.prod_eq_one fun v' hv' => ?_
          have hnot : v' ∉ touched src dst {e} := (Finset.mem_sdiff.mp hv').2
          have hvs : v' ≠ src e := fun h => hnot (by simp [touched, h])
          have hvd : v' ≠ dst e := fun h => hnot (by simp [touched, h])
          rw [hPsupp v' hvs hvd, hT_q0 v', norm_one]
        have hCprod : ∏ v' ∈ touched src dst {e}, vecNormC (Tnorm v' (P v')) ≤ C_n ^ 2 := by
          calc ∏ v' ∈ touched src dst {e}, vecNormC (Tnorm v' (P v'))
              ≤ ∏ _v' ∈ touched src dst {e}, C_n :=
                Finset.prod_le_prod₀ (fun _ _ => vecNormC_nonneg _) fun v' _ => hT_norm v' (P v')
            _ = C_n ^ (touched src dst {e}).card := by simp
            _ ≤ C_n ^ 2 := pow_le_pow_right₀ hCn1 (by simpa using card_touched_le src dst {e})
        rw [hunt1, one_mul] at hb
        have hnorm_le : ‖contractSubset src dst (fun w => Tnorm w (P w)) q D {e}‖ ≤ C_n ^ 2 * δ_odd :=
          le_trans hb (mul_le_mul_of_nonneg_right hCprod hδ_odd)
        have hsm := opNormBoundGen_smul
          (contractSubset src dst (fun w => Tnorm w (P w)) q D {e}) (opNormBoundGen_pauliStr N P)
        rw [mul_one] at hsm
        exact opNormBoundGen_mono hsm hnorm_le
      · rw [Finset.sum_const, nsmul_eq_mul, mul_assoc 16]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg C_n) hδ_odd)
        have hsub : suppE ⊆ (Finset.univ : Finset (Fin N → Fin 4)).filter
            (fun P => ∀ v ∉ ({src e, dst e} : Finset (Fin N)), P v = 0) := by
          intro P hP
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ P, fun v hv => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          exact (Finset.mem_filter.mp hP).2 v hv.1 hv.2
        have hcard : suppE.card ≤ 16 := by
          calc suppE.card
              ≤ ((Finset.univ : Finset (Fin N → Fin 4)).filter
                  (fun P => ∀ v ∉ ({src e, dst e} : Finset (Fin N)), P v = 0)).card :=
                Finset.card_le_card hsub
            _ = 4 ^ ({src e, dst e} : Finset (Fin N)).card := card_pauliStr_supported _
            _ ≤ 4 ^ 2 := Nat.pow_le_pow_right (by norm_num) Finset.card_le_two
            _ = 16 := by norm_num
        exact_mod_cast hcard
    refine opNormBoundGen_mono (opNormBoundGen_sum _ _ (fun _ => 16 * C_n ^ 2 * δ_odd) hedge) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (((Finset.univ : Finset E).filter (fun e => x e = true)).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _)
    calc (((Finset.univ : Finset E).filter (fun e => x e = true)).card : ℝ) * (16 * C_n ^ 2 * δ_odd)
        ≤ (m : ℝ) * (16 * C_n ^ 2 * δ_odd) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 16 * (m : ℝ) * C_n ^ 2 * δ_odd := by ring
  -- Step 4: Bound `U₂` (`≤ 1536 * m² * C_n⁴ * δ₀ * δ_odd`).
  have hU₂_bound : opNormBoundGen U₂ (1536 * (m : ℝ) ^ 2 * C_n ^ 4 * δ₀ * δ_odd) := by
    have hF_bound : ∀ F ∈ (Finset.univ : Finset (Finset E)).filter (fun F => 2 ≤ F.card),
        opNormBoundGen
          (∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0,
            contractSubset src dst (fun v => Tnorm v (P v)) q D F • pauliStr N P)
          (3 * δ_odd * ((16 * C_n ^ 2) ^ F.card * δ₀ ^ (F.card - 1))) := by
      intro F _
      let suppF := ((Finset.univ : Finset (Fin N → Fin 4)).erase 0).filter
        (fun P => ∀ v ∉ touched src dst F, P v = 0)
      have hfilt : ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0,
            contractSubset src dst (fun v => Tnorm v (P v)) q D F • pauliStr N P =
          ∑ P ∈ suppF,
            contractSubset src dst (fun v => Tnorm v (P v)) q D F • pauliStr N P := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun P hP hnot => ?_
        have hex : ∃ v : Fin N, v ∉ touched src dst F ∧ P v ≠ 0 := by
          by_contra hall; push Not at hall; exact hnot (Finset.mem_filter.mpr ⟨hP, hall⟩)
        obtain ⟨v, hv, hPv⟩ := hex
        rw [contractSubset_eq_zero_of_untouched_allQVal_zero src dst
          (fun w => Tnorm w (P w)) q hq D F hv (hT_qp v (P v) hPv), zero_smul]
      rw [hfilt]
      refine opNormBoundGen_mono
        (opNormBoundGen_sum suppF _ (fun _ => 3 * (C_n ^ 2) ^ F.card * δ_odd * δ₀ ^ (F.card - 1))
          fun P hP => ?_) ?_
      · obtain ⟨hPne, hPsupp⟩ := Finset.mem_filter.mp hP
        have hex : ∃ v : Fin N, P v ≠ 0 := by
          by_contra hall; push Not at hall; exact Finset.ne_of_mem_erase hPne (funext hall)
        obtain ⟨v, hPv⟩ := hex
        obtain ⟨α, hα⟩ := hT_odd v (P v) hPv
        have hb := norm_contractSubset_odd_le_deg3 hsimple (fun w => Tnorm w (P w)) q hq D F
          v (hdeg v) (S_half α) (hS_sq α) (hSq α) hα hδ₀ hδ_odd hD0 (fun e b => hDodd_all e α b)
        have hunt1 : ∏ v' ∈ Finset.univ \ touched src dst F, ‖allQVal (Tnorm v' (P v')) q‖ = 1 :=
          Finset.prod_eq_one fun v' hv' => by
            rw [hPsupp v' (Finset.mem_sdiff.mp hv').2, hT_q0 v', norm_one]
        have hCprod : ∏ v' ∈ touched src dst F, vecNormC (Tnorm v' (P v')) ≤ (C_n ^ 2) ^ F.card := by
          calc ∏ v' ∈ touched src dst F, vecNormC (Tnorm v' (P v'))
              ≤ ∏ _v' ∈ touched src dst F, C_n :=
                Finset.prod_le_prod₀ (fun _ _ => vecNormC_nonneg _) fun v' _ => hT_norm v' (P v')
            _ = C_n ^ (touched src dst F).card := by simp
            _ ≤ C_n ^ (2 * F.card) := pow_le_pow_right₀ hCn1 (card_touched_le src dst F)
            _ = (C_n ^ 2) ^ F.card := pow_mul C_n 2 F.card
        rw [hunt1, mul_one] at hb
        have hnorm_le : ‖contractSubset src dst (fun w => Tnorm w (P w)) q D F‖ ≤
            3 * (C_n ^ 2) ^ F.card * δ_odd * δ₀ ^ (F.card - 1) := by
          have h1 : 3 * (∏ v' ∈ touched src dst F, vecNormC (Tnorm v' (P v'))) *
                δ_odd * δ₀ ^ (F.card - 1) ≤
              3 * (C_n ^ 2) ^ F.card * δ_odd * δ₀ ^ (F.card - 1) := by
            have h3 : 3 * (∏ v' ∈ touched src dst F, vecNormC (Tnorm v' (P v'))) ≤
                3 * (C_n ^ 2) ^ F.card := mul_le_mul_of_nonneg_left hCprod (by norm_num)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hδ_odd) (pow_nonneg hδ₀ _)
          exact le_trans hb h1
        have hsm := opNormBoundGen_smul
          (contractSubset src dst (fun w => Tnorm w (P w)) q D F) (opNormBoundGen_pauliStr N P)
        rw [mul_one] at hsm
        exact opNormBoundGen_mono hsm hnorm_le
      · rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (suppF.card : ℝ) ≤ 16 ^ F.card := by
          have hsub : suppF ⊆ (Finset.univ : Finset (Fin N → Fin 4)).filter
              (fun P => ∀ v ∉ touched src dst F, P v = 0) :=
            fun P hP => Finset.mem_filter.mpr ⟨Finset.mem_univ P, (Finset.mem_filter.mp hP).2⟩
          have hle : suppF.card ≤ 16 ^ F.card := by
            calc suppF.card
                ≤ ((Finset.univ : Finset (Fin N → Fin 4)).filter
                    (fun P => ∀ v ∉ touched src dst F, P v = 0)).card := Finset.card_le_card hsub
              _ = 4 ^ (touched src dst F).card := card_pauliStr_supported _
              _ ≤ 4 ^ (2 * F.card) := Nat.pow_le_pow_right (by norm_num) (card_touched_le src dst F)
              _ = (4 ^ 2) ^ F.card := pow_mul 4 2 F.card
              _ = 16 ^ F.card := by norm_num
          exact_mod_cast hle
        calc (suppF.card : ℝ) * (3 * (C_n ^ 2) ^ F.card * δ_odd * δ₀ ^ (F.card - 1))
            ≤ 16 ^ F.card * (3 * (C_n ^ 2) ^ F.card * δ_odd * δ₀ ^ (F.card - 1)) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 3 * δ_odd * ((16 * C_n ^ 2) ^ F.card * δ₀ ^ (F.card - 1)) := by
              rw [mul_pow]; ring
    refine opNormBoundGen_mono
      (opNormBoundGen_sum _ _ (fun F => 3 * δ_odd * ((16 * C_n ^ 2) ^ F.card * δ₀ ^ (F.card - 1)))
        hF_bound) ?_
    rw [← Finset.mul_sum]
    have hsm : (m : ℝ) * (16 * C_n ^ 2 * δ₀) ≤ 1 / 2 := by linarith
    have hge2 := sum_card_ge_two_pow_sub_one_le (E := E) (A := 16 * C_n ^ 2) (δ₀ := δ₀)
      (by positivity) hδ₀ hsm
    calc 3 * δ_odd * ∑ F ∈ (Finset.univ : Finset (Finset E)).filter (fun F => 2 ≤ F.card),
            (16 * C_n ^ 2) ^ F.card * δ₀ ^ (F.card - 1)
        ≤ 3 * δ_odd * (2 * (m : ℝ) ^ 2 * (16 * C_n ^ 2) ^ 2 * δ₀) :=
          mul_le_mul_of_nonneg_left hge2 (by positivity)
      _ = 1536 * (m : ℝ) ^ 2 * C_n ^ 4 * δ₀ * δ_odd := by ring
  -- Step 5: Combine `S⁻¹ • U - U₁ = (S⁻¹ - 1) • U₁ + S⁻¹ • U₂`.
  refine ⟨hS_ne, hS_bound, ?_⟩
  have hsplit : S⁻¹ • U - U₁ = (S⁻¹ - 1) • U₁ + S⁻¹ • U₂ := by
    rw [hU_eq, smul_add, sub_smul, one_smul]; abel
  rw [hsplit]
  have hterm1 : opNormBoundGen ((S⁻¹ - 1) • U₁) (64 * (m : ℝ) ^ 2 * C_n ^ 4 * δ₀ * δ_odd) := by
    refine opNormBoundGen_mono (opNormBoundGen_smul (S⁻¹ - 1) hU₁_bound) ?_
    calc ‖S⁻¹ - 1‖ * (16 * (m : ℝ) * C_n ^ 2 * δ_odd)
        ≤ (4 * (m : ℝ) * C_n ^ 2 * δ₀) * (16 * (m : ℝ) * C_n ^ 2 * δ_odd) :=
          mul_le_mul_of_nonneg_right hSinv_sub (by positivity)
      _ = 64 * (m : ℝ) ^ 2 * C_n ^ 4 * δ₀ * δ_odd := by ring
  have hterm2 : opNormBoundGen (S⁻¹ • U₂) (3072 * (m : ℝ) ^ 2 * C_n ^ 4 * δ₀ * δ_odd) := by
    refine opNormBoundGen_mono (opNormBoundGen_smul S⁻¹ hU₂_bound) ?_
    calc ‖S⁻¹‖ * (1536 * (m : ℝ) ^ 2 * C_n ^ 4 * δ₀ * δ_odd)
        ≤ 2 * (1536 * (m : ℝ) ^ 2 * C_n ^ 4 * δ₀ * δ_odd) :=
          mul_le_mul_of_nonneg_right hSinv_norm (by positivity)
      _ = 3072 * (m : ℝ) ^ 2 * C_n ^ 4 * δ₀ * δ_odd := by ring
  refine opNormBoundGen_mono (opNormBoundGen_add hterm1 hterm2) ?_
  linarith

/-! ### Isolated Pair Contraction & Full Pair-Sum Multi-Wire Bound (Section 6.4) -/

/-- Exact contraction of an isolated pair `(Tu, Tw)` joined by wire matrix `We` on `(pu, pw)`
    with auxiliary free-arm vectors `fu` on `Iu \ {pu}` and `fw` on `Iw \ {pw}`. -/
def contractPair {H Iu Iw : Type*} [Fintype H] [Fintype Iu] [DecidableEq Iu]
    [Fintype Iw] [DecidableEq Iw]
    (Tu : (Iu → H) → ℂ) (Tw : (Iw → H) → ℂ)
    (pu : Iu) (pw : Iw)
    (We : Matrix H H ℝ) (fu : Iu → H → ℝ) (fw : Iw → H → ℝ) : ℂ :=
  ∑ gu : Iu → H, ∑ gw : Iw → H,
    Tu gu * Tw gw * ((We (gu pu) (gw pw) : ℝ) : ℂ) *
    (∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ)) *
    (∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ))

lemma contractPair_outerR {H Iu Iw : Type*} [Fintype H] [Fintype Iu] [DecidableEq Iu]
    [Fintype Iw] [DecidableEq Iw]
    (Tu : (Iu → H) → ℂ) (Tw : (Iw → H) → ℂ)
    (pu : Iu) (pw : Iw)
    (u v : H → ℝ) (fu : Iu → H → ℝ) (fw : Iw → H → ℝ) :
    contractPair Tu Tw pu pw (outerR u v) fu fw =
      evalTensor Tu (Function.update fu pu u) * evalTensor Tw (Function.update fw pw v) := by
  unfold contractPair evalTensor
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun gu _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun gw _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ pu),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ pw),
    Function.update_self, Function.update_self]
  have h1 : ∏ p ∈ Finset.univ.erase pu, ((Function.update fu pu u p (gu p) : ℝ) : ℂ) =
      ∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ) :=
    Finset.prod_congr rfl fun p hp => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
  have h2 : ∏ p ∈ Finset.univ.erase pw, ((Function.update fw pw v p (gw p) : ℝ) : ℂ) =
      ∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ) :=
    Finset.prod_congr rfl fun p hp => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
  rw [h1, h2]
  simp only [outerR, Matrix.of_apply, Complex.ofReal_mul]
  ring

lemma contractPair_add_wire {H Iu Iw : Type*} [Fintype H] [Fintype Iu] [DecidableEq Iu]
    [Fintype Iw] [DecidableEq Iw]
    (Tu : (Iu → H) → ℂ) (Tw : (Iw → H) → ℂ)
    (pu : Iu) (pw : Iw)
    (W₁ W₂ : Matrix H H ℝ) (fu : Iu → H → ℝ) (fw : Iw → H → ℝ) :
    contractPair Tu Tw pu pw (W₁ + W₂) fu fw =
      contractPair Tu Tw pu pw W₁ fu fw + contractPair Tu Tw pu pw W₂ fu fw := by
  unfold contractPair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun gu _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun gw _ => by
    simp only [Matrix.add_apply, Complex.ofReal_add]; ring

lemma norm_contractPair_le {H Iu Iw : Type*} [Fintype H] [DecidableEq H]
    [Fintype Iu] [DecidableEq Iu] [Fintype Iw] [DecidableEq Iw]
    (Tu : (Iu → H) → ℂ) (Tw : (Iw → H) → ℂ)
    (pu : Iu) (pw : Iw)
    (W : Matrix H H ℝ) (fu : Iu → H → ℝ) (fw : Iw → H → ℝ) :
    ‖contractPair Tu Tw pu pw W fu fw‖ ≤
      vecNormC Tu * vecNormC Tw * traceNormR W *
      (∏ p ∈ Finset.univ.erase pu, vecNormR (fu p)) *
      (∏ p ∈ Finset.univ.erase pw, vecNormR (fw p)) := by
  obtain ⟨σ, u, v, hσ_nn, hu_norm, hv_norm, hσ_sum, hW_svd⟩ := exists_svd_real W
  have hexp : contractPair Tu Tw pu pw W fu fw =
      ∑ k : H, ((σ k : ℝ) : ℂ) * contractPair Tu Tw pu pw (outerR (u k) (v k)) fu fw := by
    unfold contractPair
    have h1 : ∀ gu gw,
        Tu gu * Tw gw * ((W (gu pu) (gw pw) : ℝ) : ℂ) *
          (∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ)) *
          (∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ)) =
        ∑ k : H, ((σ k : ℝ) : ℂ) *
          (Tu gu * Tw gw * ((outerR (u k) (v k) (gu pu) (gw pw) : ℝ) : ℂ) *
            (∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ)) *
            (∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ))) := fun gu gw => by
      rw [hW_svd]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum,
        Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∑ gu : Iu → H, ∑ k : H, ∑ gw : Iw → H,
          ((σ k : ℝ) : ℂ) *
            (Tu gu * Tw gw * ((outerR (u k) (v k) (gu pu) (gw pw) : ℝ) : ℂ) *
              (∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ)) *
              (∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ))) =
        ∑ k : H, ∑ gu : Iu → H, ∑ gw : Iw → H,
          ((σ k : ℝ) : ℂ) *
            (Tu gu * Tw gw * ((outerR (u k) (v k) (gu pu) (gw pw) : ℝ) : ℂ) *
              (∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ)) *
              (∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ))) := Finset.sum_comm
    calc ∑ gw : Iw → H, ∑ gu : Iu → H, ∑ k : H, _
        = ∑ gu : Iu → H, ∑ gw : Iw → H, ∑ k : H, _ := Finset.sum_comm
      _ = ∑ gu : Iu → H, ∑ k : H, ∑ gw : Iw → H, _ :=
          Finset.sum_congr rfl fun gu _ => Finset.sum_comm
      _ = ∑ k : H, ∑ gu : Iu → H, ∑ gw : Iw → H, _ := h2
      _ = ∑ k : H, ((σ k : ℝ) : ℂ) * ∑ gu : Iu → H, ∑ gw : Iw → H, _ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun gu _ => (Finset.mul_sum _ _ _).symm
  rw [hexp]
  have hterm : ∀ k : H,
      ‖((σ k : ℝ) : ℂ) * contractPair Tu Tw pu pw (outerR (u k) (v k)) fu fw‖ ≤
        σ k * (vecNormC Tu * vecNormC Tw *
          (∏ p ∈ Finset.univ.erase pu, vecNormR (fu p)) *
          (∏ p ∈ Finset.univ.erase pw, vecNormR (fw p))) := by
    intro k
    rw [contractPair_outerR, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hσ_nn k)]
    refine mul_le_mul_of_nonneg_left ?_ (hσ_nn k)
    have hu := norm_evalTensor_le Tu (Function.update fu pu (u k))
    have hw := norm_evalTensor_le Tw (Function.update fw pw (v k))
    have hpu : ∏ p : Iu, vecNormR (Function.update fu pu (u k) p) ≤
        ∏ p ∈ Finset.univ.erase pu, vecNormR (fu p) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ pu), Function.update_self]
      have hcongr : ∏ p ∈ Finset.univ.erase pu, vecNormR (Function.update fu pu (u k) p) =
          ∏ p ∈ Finset.univ.erase pu, vecNormR (fu p) :=
        Finset.prod_congr rfl fun p hp => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
      rw [hcongr]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => vecNormR_nonneg _) (hu_norm k)
    have hpw : ∏ p : Iw, vecNormR (Function.update fw pw (v k) p) ≤
        ∏ p ∈ Finset.univ.erase pw, vecNormR (fw p) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ pw), Function.update_self]
      have hcongr : ∏ p ∈ Finset.univ.erase pw, vecNormR (Function.update fw pw (v k) p) =
          ∏ p ∈ Finset.univ.erase pw, vecNormR (fw p) :=
        Finset.prod_congr rfl fun p hp => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
      rw [hcongr]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => vecNormR_nonneg _) (hv_norm k)
    have hu' : ‖evalTensor Tu (Function.update fu pu (u k))‖ ≤
        vecNormC Tu * ∏ p ∈ Finset.univ.erase pu, vecNormR (fu p) :=
      le_trans hu (mul_le_mul_of_nonneg_left hpu (vecNormC_nonneg _))
    have hw' : ‖evalTensor Tw (Function.update fw pw (v k))‖ ≤
        vecNormC Tw * ∏ p ∈ Finset.univ.erase pw, vecNormR (fw p) :=
      le_trans hw (mul_le_mul_of_nonneg_left hpw (vecNormC_nonneg _))
    calc ‖evalTensor Tu (Function.update fu pu (u k))‖ * ‖evalTensor Tw (Function.update fw pw (v k))‖
        ≤ (vecNormC Tu * ∏ p ∈ Finset.univ.erase pu, vecNormR (fu p)) *
          (vecNormC Tw * ∏ p ∈ Finset.univ.erase pw, vecNormR (fw p)) :=
          mul_le_mul hu' hw' (norm_nonneg _)
            (mul_nonneg (vecNormC_nonneg _) (Finset.prod_nonneg fun _ _ => vecNormR_nonneg _))
      _ = vecNormC Tu * vecNormC Tw *
          (∏ p ∈ Finset.univ.erase pu, vecNormR (fu p)) *
          (∏ p ∈ Finset.univ.erase pw, vecNormR (fw p)) := by ring
  calc ‖∑ k : H, ((σ k : ℝ) : ℂ) * contractPair Tu Tw pu pw (outerR (u k) (v k)) fu fw‖
      ≤ ∑ k : H, ‖((σ k : ℝ) : ℂ) * contractPair Tu Tw pu pw (outerR (u k) (v k)) fu fw‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k : H, σ k * (vecNormC Tu * vecNormC Tw *
          (∏ p ∈ Finset.univ.erase pu, vecNormR (fu p)) *
          (∏ p ∈ Finset.univ.erase pw, vecNormR (fw p))) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (∑ k : H, σ k) * (vecNormC Tu * vecNormC Tw *
          (∏ p ∈ Finset.univ.erase pu, vecNormR (fu p)) *
          (∏ p ∈ Finset.univ.erase pw, vecNormR (fw p))) := (Finset.sum_mul _ _ _).symm
    _ = vecNormC Tu * vecNormC Tw * traceNormR W *
          (∏ p ∈ Finset.univ.erase pu, vecNormR (fu p)) *
          (∏ p ∈ Finset.univ.erase pw, vecNormR (fw p)) := by rw [hσ_sum]; ring

lemma contractPair_eq_zero_of_left_odd {H Iu Iw : Type*} [Fintype H] [Fintype Iu] [DecidableEq Iu]
    [Fintype Iw] [DecidableEq Iw]
    (Tu : (Iu → H) → ℂ) (Tw : (Iw → H) → ℂ)
    (pu : Iu) (pw : Iw)
    (W : Matrix H H ℝ) (fu : Iu → H → ℝ) (fw : Iw → H → ℝ)
    (S : H → ℝ)
    (hodd : ∀ gu : Iu → H, (∏ p : Iu, ((S (gu p) : ℝ) : ℂ)) * Tu gu = -Tu gu)
    (hW_even : ∀ h₁ h₂ : H, S h₁ * W h₁ h₂ = W h₁ h₂)
    (hfu_even : ∀ p ∈ Finset.univ.erase pu, ∀ h : H, S h * fu p h = fu p h) :
    contractPair Tu Tw pu pw W fu fw = 0 := by
  unfold contractPair
  refine Finset.sum_eq_zero fun gu _ => Finset.sum_eq_zero fun gw _ => ?_
  have hS_inv : (∏ p : Iu, ((S (gu p) : ℝ) : ℂ)) *
      (((W (gu pu) (gw pw) : ℝ) : ℂ) * ∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ)) =
      ((W (gu pu) (gw pw) : ℝ) : ℂ) * ∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ pu)]
    have h1 : ((S (gu pu) : ℝ) : ℂ) * ((W (gu pu) (gw pw) : ℝ) : ℂ) = ((W (gu pu) (gw pw) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hW_even]
    have h2 : (∏ p ∈ Finset.univ.erase pu, ((S (gu p) : ℝ) : ℂ)) *
          (∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ)) =
        ∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => by
        rw [← Complex.ofReal_mul, hfu_even p hp]
    calc (((S (gu pu) : ℝ) : ℂ) * ∏ p ∈ Finset.univ.erase pu, ((S (gu p) : ℝ) : ℂ)) *
          (((W (gu pu) (gw pw) : ℝ) : ℂ) * ∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ))
        = (((S (gu pu) : ℝ) : ℂ) * ((W (gu pu) (gw pw) : ℝ) : ℂ)) *
          ((∏ p ∈ Finset.univ.erase pu, ((S (gu p) : ℝ) : ℂ)) *
            (∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ))) := by ring
      _ = _ := by rw [h1, h2]
  have hneg : Tu gu * Tw gw * ((W (gu pu) (gw pw) : ℝ) : ℂ) *
        (∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ)) *
        (∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ)) =
      -(Tu gu * Tw gw * ((W (gu pu) (gw pw) : ℝ) : ℂ) *
        (∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ)) *
        (∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ))) := by
    calc Tu gu * Tw gw * ((W (gu pu) (gw pw) : ℝ) : ℂ) *
          (∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ)) *
          (∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ))
        = Tu gu * Tw gw *
          (((W (gu pu) (gw pw) : ℝ) : ℂ) * ∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ)) *
          (∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ)) := by ring
      _ = Tu gu * Tw gw *
          ((∏ p : Iu, ((S (gu p) : ℝ) : ℂ)) *
            (((W (gu pu) (gw pw) : ℝ) : ℂ) * ∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ))) *
          (∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ)) := by rw [hS_inv]
      _ = ((∏ p : Iu, ((S (gu p) : ℝ) : ℂ)) * Tu gu) * Tw gw * ((W (gu pu) (gw pw) : ℝ) : ℂ) *
          (∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ)) *
          (∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ)) := by ring
      _ = (-Tu gu) * Tw gw * ((W (gu pu) (gw pw) : ℝ) : ℂ) *
          (∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ)) *
          (∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ)) := by rw [hodd gu]
      _ = _ := by ring
  exact CharZero.eq_neg_self_iff.mp hneg

lemma contractPair_eq_zero_of_right_odd {H Iu Iw : Type*} [Fintype H] [Fintype Iu] [DecidableEq Iu]
    [Fintype Iw] [DecidableEq Iw]
    (Tu : (Iu → H) → ℂ) (Tw : (Iw → H) → ℂ)
    (pu : Iu) (pw : Iw)
    (W : Matrix H H ℝ) (fu : Iu → H → ℝ) (fw : Iw → H → ℝ)
    (S : H → ℝ)
    (hodd : ∀ gw : Iw → H, (∏ p : Iw, ((S (gw p) : ℝ) : ℂ)) * Tw gw = -Tw gw)
    (hW_even : ∀ h₁ h₂ : H, S h₂ * W h₁ h₂ = W h₁ h₂)
    (hfw_even : ∀ p ∈ Finset.univ.erase pw, ∀ h : H, S h * fw p h = fw p h) :
    contractPair Tu Tw pu pw W fu fw = 0 := by
  unfold contractPair
  refine Finset.sum_eq_zero fun gu _ => Finset.sum_eq_zero fun gw _ => ?_
  have hS_inv : (∏ p : Iw, ((S (gw p) : ℝ) : ℂ)) *
      (((W (gu pu) (gw pw) : ℝ) : ℂ) * ∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ)) =
      ((W (gu pu) (gw pw) : ℝ) : ℂ) * ∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ pw)]
    have h1 : ((S (gw pw) : ℝ) : ℂ) * ((W (gu pu) (gw pw) : ℝ) : ℂ) = ((W (gu pu) (gw pw) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hW_even]
    have h2 : (∏ p ∈ Finset.univ.erase pw, ((S (gw p) : ℝ) : ℂ)) *
          (∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ)) =
        ∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => by
        rw [← Complex.ofReal_mul, hfw_even p hp]
    calc (((S (gw pw) : ℝ) : ℂ) * ∏ p ∈ Finset.univ.erase pw, ((S (gw p) : ℝ) : ℂ)) *
          (((W (gu pu) (gw pw) : ℝ) : ℂ) * ∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ))
        = (((S (gw pw) : ℝ) : ℂ) * ((W (gu pu) (gw pw) : ℝ) : ℂ)) *
          ((∏ p ∈ Finset.univ.erase pw, ((S (gw p) : ℝ) : ℂ)) *
            (∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ))) := by ring
      _ = _ := by rw [h1, h2]
  have hneg : Tu gu * Tw gw * ((W (gu pu) (gw pw) : ℝ) : ℂ) *
        (∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ)) *
        (∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ)) =
      -(Tu gu * Tw gw * ((W (gu pu) (gw pw) : ℝ) : ℂ) *
        (∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ)) *
        (∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ))) := by
    calc Tu gu * Tw gw * ((W (gu pu) (gw pw) : ℝ) : ℂ) *
          (∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ)) *
          (∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ))
        = Tu gu * Tw gw *
          (((W (gu pu) (gw pw) : ℝ) : ℂ) * ∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ)) *
          (∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ)) := by ring
      _ = Tu gu * Tw gw *
          ((∏ p : Iw, ((S (gw p) : ℝ) : ℂ)) *
            (((W (gu pu) (gw pw) : ℝ) : ℂ) * ∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ))) *
          (∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ)) := by rw [hS_inv]
      _ = Tu gu * ((∏ p : Iw, ((S (gw p) : ℝ) : ℂ)) * Tw gw) * ((W (gu pu) (gw pw) : ℝ) : ℂ) *
          (∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ)) *
          (∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ)) := by ring
      _ = Tu gu * (-Tw gw) * ((W (gu pu) (gw pw) : ℝ) : ℂ) *
          (∏ p ∈ Finset.univ.erase pu, ((fu p (gu p) : ℝ) : ℂ)) *
          (∏ p ∈ Finset.univ.erase pw, ((fw p (gw p) : ℝ) : ℂ)) := by rw [hodd gw]
      _ = _ := by ring
  exact CharZero.eq_neg_self_iff.mp hneg

private lemma prod_add_powerset_ite {I : Type*} [DecidableEq I] (s : Finset I) (a b : I → ℂ) :
    ∏ p ∈ s, (a p + b p) =
      ∑ U ∈ s.powerset, ∏ p ∈ s, (if p ∈ U then b p else a p) := by
  have h1 : ∏ p ∈ s, (a p + b p) = ∏ p ∈ s, (b p + a p) :=
    Finset.prod_congr rfl fun _ _ => add_comm _ _
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hUs : U ⊆ s := Finset.mem_powerset.mp hU
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun p => p ∈ U)]
  have hL : s.filter (fun p => p ∈ U) = U := by
    ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hUs h, h⟩⟩
  have hR : s.filter (fun p => p ∉ U) = s \ U := by ext p; simp [Finset.mem_sdiff]
  rw [hL, hR]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => by simp [hp]
  · refine Finset.prod_congr rfl fun p hp => by simp [(Finset.mem_sdiff.mp hp).2]

private lemma sum_powerset_pow_card {I : Type*} [DecidableEq I] (s : Finset I) (x : ℝ) :
    ∑ U ∈ s.powerset, x ^ U.card = (1 + x) ^ s.card := by
  have h1 : (1 + x) ^ s.card = ∏ _p ∈ s, (x + 1) := by simp [add_comm]
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun U _ => by simp

private lemma contractPair_arms_expansion {H Iu Iw : Type*} [Fintype H]
    [Fintype Iu] [DecidableEq Iu] [Fintype Iw] [DecidableEq Iw]
    (Tu : (Iu → H) → ℂ) (Tw : (Iw → H) → ℂ)
    (pu : Iu) (pw : Iw) (W : Matrix H H ℝ)
    (q : H → ℝ) (ru : Iu → H → ℝ) (rw_ : Iw → H → ℝ) :
    contractPair Tu Tw pu pw W (fun p => q + ru p) (fun p => q + rw_ p) =
      ∑ A ∈ (Finset.univ.erase pu).powerset, ∑ B ∈ (Finset.univ.erase pw).powerset,
        contractPair Tu Tw pu pw W
          (fun p => if p ∈ A then ru p else q)
          (fun p => if p ∈ B then rw_ p else q) := by
  unfold contractPair
  have hterm : ∀ gu gw,
      Tu gu * Tw gw * ((W (gu pu) (gw pw) : ℝ) : ℂ) *
        (∏ p ∈ Finset.univ.erase pu, (((q + ru p) (gu p) : ℝ) : ℂ)) *
        (∏ p ∈ Finset.univ.erase pw, (((q + rw_ p) (gw p) : ℝ) : ℂ)) =
      ∑ A ∈ (Finset.univ.erase pu).powerset, ∑ B ∈ (Finset.univ.erase pw).powerset,
        Tu gu * Tw gw * ((W (gu pu) (gw pw) : ℝ) : ℂ) *
          (∏ p ∈ Finset.univ.erase pu, (((if p ∈ A then ru p else q) (gu p) : ℝ) : ℂ)) *
          (∏ p ∈ Finset.univ.erase pw, (((if p ∈ B then rw_ p else q) (gw p) : ℝ) : ℂ)) := by
    intro gu gw
    have hu_exp : ∏ p ∈ Finset.univ.erase pu, (((q + ru p) (gu p) : ℝ) : ℂ) =
        ∑ A ∈ (Finset.univ.erase pu).powerset,
          ∏ p ∈ Finset.univ.erase pu, (((if p ∈ A then ru p else q) (gu p) : ℝ) : ℂ) := by
      have h1 : ∏ p ∈ Finset.univ.erase pu, (((q + ru p) (gu p) : ℝ) : ℂ) =
          ∏ p ∈ Finset.univ.erase pu, (((q (gu p) : ℝ) : ℂ) + ((ru p (gu p) : ℝ) : ℂ)) :=
        Finset.prod_congr rfl fun p _ => by simp [Pi.add_apply]
      rw [h1, prod_add_powerset_ite]
      refine Finset.sum_congr rfl fun A _ => Finset.prod_congr rfl fun p _ => by split_ifs <;> rfl
    have hw_exp : ∏ p ∈ Finset.univ.erase pw, (((q + rw_ p) (gw p) : ℝ) : ℂ) =
        ∑ B ∈ (Finset.univ.erase pw).powerset,
          ∏ p ∈ Finset.univ.erase pw, (((if p ∈ B then rw_ p else q) (gw p) : ℝ) : ℂ) := by
      have h1 : ∏ p ∈ Finset.univ.erase pw, (((q + rw_ p) (gw p) : ℝ) : ℂ) =
          ∏ p ∈ Finset.univ.erase pw, (((q (gw p) : ℝ) : ℂ) + ((rw_ p (gw p) : ℝ) : ℂ)) :=
        Finset.prod_congr rfl fun p _ => by simp [Pi.add_apply]
      rw [h1, prod_add_powerset_ite]
      refine Finset.sum_congr rfl fun B _ => Finset.prod_congr rfl fun p _ => by split_ifs <;> rfl
    rw [hu_exp, hw_exp]
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hterm]
  -- Swap sums `(gu, gw)` with `(A, B)`:
  calc ∑ gu : Iu → H, ∑ gw : Iw → H, ∑ A ∈ (Finset.univ.erase pu).powerset,
          ∑ B ∈ (Finset.univ.erase pw).powerset, _
      = ∑ gu : Iu → H, ∑ A ∈ (Finset.univ.erase pu).powerset, ∑ gw : Iw → H,
          ∑ B ∈ (Finset.univ.erase pw).powerset, _ :=
        Finset.sum_congr rfl fun gu _ => Finset.sum_comm
    _ = ∑ A ∈ (Finset.univ.erase pu).powerset, ∑ gu : Iu → H, ∑ gw : Iw → H,
          ∑ B ∈ (Finset.univ.erase pw).powerset, _ := Finset.sum_comm
    _ = ∑ A ∈ (Finset.univ.erase pu).powerset, ∑ gu : Iu → H,
          ∑ B ∈ (Finset.univ.erase pw).powerset, ∑ gw : Iw → H, _ :=
        Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun gu _ => Finset.sum_comm
    _ = ∑ A ∈ (Finset.univ.erase pu).powerset, ∑ B ∈ (Finset.univ.erase pw).powerset,
          ∑ gu : Iu → H, ∑ gw : Iw → H, _ :=
        Finset.sum_congr rfl fun A _ => Finset.sum_comm

/-- **Isolated Pair Single-Remainder Error Bound (Section 6.4)**:
    For an isolated pair with normalized local arrays `(Tu, Tw)` of degrees `≤ 3`, connecting wire
    `outerR q q + De`, and even auxiliary free-arm vectors `q + ru p`, `q + rw p` with
    `vecNormR ≤ δ₀` and `16 * C_n² * δ₀ ≤ 1/2`:
    - `S_pair ≠ 0` and `‖S_pair - 1‖ ≤ 10 * C_n² * δ₀`
    - `opNormBoundGen (S_pair⁻¹ • U_pair - U_pair_single) (576 * C_n⁴ * δ₀ * δ_odd)`. -/
theorem isolatedPair_Mlog_sub_single_bound {H Iu Iw : Type*}
    [Fintype H] [DecidableEq H] [Fintype Iu] [DecidableEq Iu] [Fintype Iw] [DecidableEq Iw]
    (Tu : Fin 4 → (Iu → H) → ℂ) (Tw : Fin 4 → (Iw → H) → ℂ)
    (pu : Iu) (pw : Iw)
    (hdu : Fintype.card Iu ≤ 3) (hdw : Fintype.card Iw ≤ 3)
    (q : H → ℝ) (hq : vecNormSqR q = 1)
    (S_half : Fin 3 → H → ℝ)
    (hS_sq : ∀ α h, (S_half α h) ^ 2 = 1)
    (hSq : ∀ α h, S_half α h * q h = q h)
    (hTu_q0 : allQVal (Tu 0) q = 1) (hTw_q0 : allQVal (Tw 0) q = 1)
    (hTu_odd : ∀ p : Fin 4, p ≠ 0 →
      ∃ α : Fin 3, ∀ g : Iu → H, (∏ i : Iu, ((S_half α (g i) : ℝ) : ℂ)) * Tu p g = -Tu p g)
    (hTw_odd : ∀ p : Fin 4, p ≠ 0 →
      ∃ α : Fin 3, ∀ g : Iw → H, (∏ i : Iw, ((S_half α (g i) : ℝ) : ℂ)) * Tw p g = -Tw p g)
    (De : Matrix H H ℝ) (ru : Iu → H → ℝ) (rw_ : Iw → H → ℝ)
    {C_n δ₀ δ_odd : ℝ} (hCn1 : 1 ≤ C_n) (hδ₀ : 0 ≤ δ₀) (hδ_odd : 0 ≤ δ_odd)
    (hTu_norm : ∀ p : Fin 4, vecNormC (Tu p) ≤ C_n)
    (hTw_norm : ∀ p : Fin 4, vecNormC (Tw p) ≤ C_n)
    (hDe0 : traceNormR De ≤ δ₀)
    (hDe_odd : ∀ (α : Fin 3) (b : Bool), traceNormR (sideOddProj b (S_half α) De) ≤ δ_odd)
    (hru_norm : ∀ p ∈ Finset.univ.erase pu, vecNormR (ru p) ≤ δ₀)
    (hrw_norm : ∀ p ∈ Finset.univ.erase pw, vecNormR (rw_ p) ≤ δ₀)
    (hru_even : ∀ (α : Fin 3), ∀ p ∈ Finset.univ.erase pu, ∀ h : H, S_half α h * ru p h = ru p h)
    (hrw_even : ∀ (α : Fin 3), ∀ p ∈ Finset.univ.erase pw, ∀ h : H, S_half α h * rw_ p h = rw_ p h)
    (hsmall : 16 * C_n ^ 2 * δ₀ ≤ 1 / 2) :
    let We := outerR q q + De
    let fu := fun p => q + ru p
    let fw := fun p => q + rw_ p
    let S_pair := contractPair (Tu 0) (Tw 0) pu pw We fu fw
    let U_pair := ∑ p ∈ (Finset.univ : Finset (Fin 2 → Fin 4)).erase 0,
      contractPair (Tu (p 0)) (Tw (p 1)) pu pw We fu fw • pauliStr 2 p
    let U_single := ∑ p ∈ (Finset.univ : Finset (Fin 2 → Fin 4)).erase 0,
      singleWirePairVal (Tu (p 0)) (Tw (p 1)) pu pw De q • pauliStr 2 p
    S_pair ≠ 0 ∧
    ‖S_pair - 1‖ ≤ 10 * C_n ^ 2 * δ₀ ∧
    opNormBoundGen (S_pair⁻¹ • U_pair - U_single) (576 * C_n ^ 4 * δ₀ * δ_odd) := by
  intro We fu fw S_pair U_pair U_single
  have hq_norm : vecNormR q = 1 := by unfold vecNormR; rw [hq, Real.sqrt_one]
  have hdu_er : (Finset.univ.erase pu).card ≤ 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ pu), Finset.card_univ]; omega
  have hdw_er : (Finset.univ.erase pw).card ≤ 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ pw), Finset.card_univ]; omega
  have hC2_ge1 : 1 ≤ C_n ^ 2 := by nlinarith
  have hδ₀_le : δ₀ ≤ 1 / 32 := by nlinarith
  have harm_prod_u : ∀ A ∈ (Finset.univ.erase pu).powerset,
      ∏ p ∈ Finset.univ.erase pu, vecNormR (if p ∈ A then ru p else q) ≤ δ₀ ^ A.card := by
    intro A hA
    have hAsub : A ⊆ Finset.univ.erase pu := Finset.mem_powerset.mp hA
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase pu) (fun p => p ∈ A)]
    have hL : (Finset.univ.erase pu).filter (fun p => p ∈ A) = A := by
      ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hAsub h, h⟩⟩
    rw [hL]
    have hR1 : ∏ p ∈ (Finset.univ.erase pu).filter (fun p => p ∉ A),
        vecNormR (if p ∈ A then ru p else q) = 1 :=
      Finset.prod_eq_one fun p hp => by simp [(Finset.mem_filter.mp hp).2, hq_norm]
    rw [hR1, mul_one]
    calc ∏ p ∈ A, vecNormR (if p ∈ A then ru p else q)
        ≤ ∏ _p ∈ A, δ₀ := Finset.prod_le_prod₀ (fun _ _ => vecNormR_nonneg _) fun p hp => by
          rw [ite_eq_left hp]; exact hru_norm p (hAsub hp)
      _ = δ₀ ^ A.card := by simp
  have harm_prod_w : ∀ B ∈ (Finset.univ.erase pw).powerset,
      ∏ p ∈ Finset.univ.erase pw, vecNormR (if p ∈ B then rw_ p else q) ≤ δ₀ ^ B.card := by
    intro B hB
    have hBsub : B ⊆ Finset.univ.erase pw := Finset.mem_powerset.mp hB
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase pw) (fun p => p ∈ B)]
    have hL : (Finset.univ.erase pw).filter (fun p => p ∈ B) = B := by
      ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hBsub h, h⟩⟩
    rw [hL]
    have hR1 : ∏ p ∈ (Finset.univ.erase pw).filter (fun p => p ∉ B),
        vecNormR (if p ∈ B then rw_ p else q) = 1 :=
      Finset.prod_eq_one fun p hp => by simp [(Finset.mem_filter.mp hp).2, hq_norm]
    rw [hR1, mul_one]
    calc ∏ p ∈ B, vecNormR (if p ∈ B then rw_ p else q)
        ≤ ∏ _p ∈ B, δ₀ := Finset.prod_le_prod₀ (fun _ _ => vecNormR_nonneg _) fun p hp => by
          rw [ite_eq_left hp]; exact hrw_norm p (hBsub hp)
      _ = δ₀ ^ B.card := by simp
  -- Step 1: Bound `‖S_pair - 1‖ ≤ 10 * C_n² * δ₀`.
  have hS_bound : ‖S_pair - 1‖ ≤ 10 * C_n ^ 2 * δ₀ := by
    dsimp only [S_pair, We, fu, fw]
    rw [contractPair_add_wire, contractPair_arms_expansion, contractPair_arms_expansion]
    -- Separate `(A, B) = (∅, ∅)` from the `outerR q q` sum!
    have h00 : contractPair (Tu 0) (Tw 0) pu pw (outerR q q)
        (fun p => if p ∈ (∅ : Finset Iu) then ru p else q)
        (fun p => if p ∈ (∅ : Finset Iw) then rw_ p else q) = 1 := by
      rw [contractPair_outerR]
      have hu0 : Function.update (fun p => if p ∈ (∅ : Finset Iu) then ru p else q) pu q = fun _ => q := by
        funext p; by_cases hp : p = pu <;> simp [hp]
      have hw0 : Function.update (fun p => if p ∈ (∅ : Finset Iw) then rw_ p else q) pw q = fun _ => q := by
        funext p; by_cases hp : p = pw <;> simp [hp]
      rw [hu0, hw0]
      change allQVal (Tu 0) q * allQVal (Tw 0) q = 1
      rw [hTu_q0, hTw_q0, mul_one]
    have hqq_norm : traceNormR (outerR q q) = 1 := by rw [traceNormR_outerR, hq_norm, mul_one]
    have hterm_le : ∀ (W : Matrix H H ℝ) (A : Finset Iu) (B : Finset Iw),
        A ∈ (Finset.univ.erase pu).powerset → B ∈ (Finset.univ.erase pw).powerset →
        ‖contractPair (Tu 0) (Tw 0) pu pw W
          (fun p => if p ∈ A then ru p else q) (fun p => if p ∈ B then rw_ p else q)‖ ≤
          C_n ^ 2 * traceNormR W * δ₀ ^ A.card * δ₀ ^ B.card := by
      intro W A B hA hB
      have hb := norm_contractPair_le (Tu 0) (Tw 0) pu pw W
        (fun p => if p ∈ A then ru p else q) (fun p => if p ∈ B then rw_ p else q)
      have hC : vecNormC (Tu 0) * vecNormC (Tw 0) ≤ C_n ^ 2 := by
        rw [sq]; exact mul_le_mul (hTu_norm 0) (hTw_norm 0) (vecNormC_nonneg _) (by positivity)
      calc ‖contractPair (Tu 0) (Tw 0) pu pw W _ _‖
          ≤ vecNormC (Tu 0) * vecNormC (Tw 0) * traceNormR W *
              (∏ p ∈ Finset.univ.erase pu, vecNormR (if p ∈ A then ru p else q)) *
              (∏ p ∈ Finset.univ.erase pw, vecNormR (if p ∈ B then rw_ p else q)) := hb
        _ ≤ C_n ^ 2 * traceNormR W * δ₀ ^ A.card * δ₀ ^ B.card := by
            have h1 : vecNormC (Tu 0) * vecNormC (Tw 0) * traceNormR W ≤ C_n ^ 2 * traceNormR W :=
              mul_le_mul_of_nonneg_right hC (traceNormR_nonneg _)
            have h2 := mul_le_mul h1 (harm_prod_u A hA)
              (Finset.prod_nonneg fun _ _ => vecNormR_nonneg _)
              (mul_nonneg (sq_nonneg C_n) (traceNormR_nonneg _))
            exact mul_le_mul h2 (harm_prod_w B hB)
              (Finset.prod_nonneg fun _ _ => vecNormR_nonneg _)
              (mul_nonneg (mul_nonneg (sq_nonneg C_n) (traceNormR_nonneg _)) (pow_nonneg hδ₀ _))
    -- Bound `(outerR q q sum) - 1`:
    have hqq_sub : ‖(∑ A ∈ (Finset.univ.erase pu).powerset, ∑ B ∈ (Finset.univ.erase pw).powerset,
          contractPair (Tu 0) (Tw 0) pu pw (outerR q q)
            (fun p => if p ∈ A then ru p else q) (fun p => if p ∈ B then rw_ p else q)) - 1‖ ≤
        C_n ^ 2 * ((1 + δ₀) ^ 4 - 1) := by
      rw [← Finset.sum_product']
      have hmem00 : (∅, ∅) ∈ (Finset.univ.erase pu).powerset ×ˢ (Finset.univ.erase pw).powerset :=
        Finset.mem_product.mpr ⟨Finset.empty_mem_powerset _, Finset.empty_mem_powerset _⟩
      rw [← Finset.add_sum_erase _ _ hmem00, h00, add_sub_cancel_left]
      calc ‖∑ p ∈ ((Finset.univ.erase pu).powerset ×ˢ (Finset.univ.erase pw).powerset).erase (∅, ∅), _‖
          ≤ ∑ p ∈ ((Finset.univ.erase pu).powerset ×ˢ (Finset.univ.erase pw).powerset).erase (∅, ∅),
              C_n ^ 2 * (δ₀ ^ p.1.card * δ₀ ^ p.2.card) := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun p hp => ?_)
            have hp' := Finset.mem_product.mp (Finset.mem_of_mem_erase hp)
            have h := hterm_le (outerR q q) p.1 p.2 hp'.1 hp'.2
            rw [hqq_norm, mul_one] at h
            linarith
        _ = C_n ^ 2 * ∑ p ∈ ((Finset.univ.erase pu).powerset ×ˢ (Finset.univ.erase pw).powerset).erase (∅, ∅),
              (δ₀ ^ p.1.card * δ₀ ^ p.2.card) := (Finset.mul_sum _ _ _).symm
        _ = C_n ^ 2 * ((1 + δ₀) ^ (Finset.univ.erase pu).card *
              (1 + δ₀) ^ (Finset.univ.erase pw).card - 1) := by
            congr 1
            have hfull := Finset.add_sum_erase
              ((Finset.univ.erase pu).powerset ×ˢ (Finset.univ.erase pw).powerset)
              (fun p : Finset Iu × Finset Iw => δ₀ ^ p.1.card * δ₀ ^ p.2.card) hmem00
            have hprod : ∑ p ∈ (Finset.univ.erase pu).powerset ×ˢ (Finset.univ.erase pw).powerset,
                (δ₀ ^ p.1.card * δ₀ ^ p.2.card) =
                (1 + δ₀) ^ (Finset.univ.erase pu).card * (1 + δ₀) ^ (Finset.univ.erase pw).card := by
              rw [Finset.sum_product]
              dsimp only
              rw [← Finset.sum_mul_sum, sum_powerset_pow_card, sum_powerset_pow_card]
            simp only [Finset.card_empty, pow_zero, mul_one] at hfull
            linarith
        _ ≤ C_n ^ 2 * ((1 + δ₀) ^ 4 - 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C_n)
            rw [← pow_add]
            have hle : (1 + δ₀) ^ ((Finset.univ.erase pu).card + (Finset.univ.erase pw).card) ≤
                (1 + δ₀) ^ 4 := pow_le_pow_right₀ (by linarith) (by omega)
            linarith
    -- Bound `De sum`:
    have hDe_sum : ‖∑ A ∈ (Finset.univ.erase pu).powerset, ∑ B ∈ (Finset.univ.erase pw).powerset,
          contractPair (Tu 0) (Tw 0) pu pw De
            (fun p => if p ∈ A then ru p else q) (fun p => if p ∈ B then rw_ p else q)‖ ≤
        C_n ^ 2 * δ₀ * (1 + δ₀) ^ 4 := by
      calc ‖∑ A ∈ (Finset.univ.erase pu).powerset, ∑ B ∈ (Finset.univ.erase pw).powerset, _‖
          ≤ ∑ A ∈ (Finset.univ.erase pu).powerset, ∑ B ∈ (Finset.univ.erase pw).powerset,
              C_n ^ 2 * δ₀ * δ₀ ^ A.card * δ₀ ^ B.card := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun A hA =>
              le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun B hB => ?_))
            have h := hterm_le De A B hA hB
            have h1 : C_n ^ 2 * traceNormR De * δ₀ ^ A.card * δ₀ ^ B.card ≤
                C_n ^ 2 * δ₀ * δ₀ ^ A.card * δ₀ ^ B.card := by
              have h2 := mul_le_mul_of_nonneg_left hDe0 (sq_nonneg C_n)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h2 (pow_nonneg hδ₀ _)) (pow_nonneg hδ₀ _)
            exact le_trans h h1
        _ = C_n ^ 2 * δ₀ * ((1 + δ₀) ^ (Finset.univ.erase pu).card *
              (1 + δ₀) ^ (Finset.univ.erase pw).card) := by
            have hfac : ∑ A ∈ (Finset.univ.erase pu).powerset, ∑ B ∈ (Finset.univ.erase pw).powerset,
                  C_n ^ 2 * δ₀ * δ₀ ^ A.card * δ₀ ^ B.card =
                C_n ^ 2 * δ₀ * ((∑ A ∈ (Finset.univ.erase pu).powerset, δ₀ ^ A.card) *
                  (∑ B ∈ (Finset.univ.erase pw).powerset, δ₀ ^ B.card)) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun B _ => by ring
            rw [hfac, sum_powerset_pow_card, sum_powerset_pow_card]
        _ ≤ C_n ^ 2 * δ₀ * (1 + δ₀) ^ 4 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← pow_add]
            exact pow_le_pow_right₀ (by linarith) (by omega)
    have hsplit_s : (∑ A ∈ (Finset.univ.erase pu).powerset, ∑ B ∈ (Finset.univ.erase pw).powerset,
          contractPair (Tu 0) (Tw 0) pu pw (outerR q q)
            (fun p => if p ∈ A then ru p else q) (fun p => if p ∈ B then rw_ p else q)) +
        (∑ A ∈ (Finset.univ.erase pu).powerset, ∑ B ∈ (Finset.univ.erase pw).powerset,
          contractPair (Tu 0) (Tw 0) pu pw De
            (fun p => if p ∈ A then ru p else q) (fun p => if p ∈ B then rw_ p else q)) - 1 =
        ((∑ A ∈ (Finset.univ.erase pu).powerset, ∑ B ∈ (Finset.univ.erase pw).powerset,
          contractPair (Tu 0) (Tw 0) pu pw (outerR q q)
            (fun p => if p ∈ A then ru p else q) (fun p => if p ∈ B then rw_ p else q)) - 1) +
        (∑ A ∈ (Finset.univ.erase pu).powerset, ∑ B ∈ (Finset.univ.erase pw).powerset,
          contractPair (Tu 0) (Tw 0) pu pw De
            (fun p => if p ∈ A then ru p else q) (fun p => if p ∈ B then rw_ p else q)) := by ring
    rw [hsplit_s]
    have h5 : (1 + δ₀) ^ 5 - 1 ≤ 10 * δ₀ := by
      have h := one_add_pow_sub_one_le (m := 5) hδ₀ (by norm_num; linarith)
      norm_num at h; linarith
    calc ‖(_ - 1) + _‖
        ≤ ‖_ - 1‖ + ‖_‖ := norm_add_le _ _
      _ ≤ C_n ^ 2 * ((1 + δ₀) ^ 4 - 1) + C_n ^ 2 * δ₀ * (1 + δ₀) ^ 4 := add_le_add hqq_sub hDe_sum
      _ = C_n ^ 2 * ((1 + δ₀) ^ 5 - 1) := by ring
      _ ≤ C_n ^ 2 * (10 * δ₀) := mul_le_mul_of_nonneg_left h5 (sq_nonneg C_n)
      _ = 10 * C_n ^ 2 * δ₀ := by ring
  have hS_half : ‖S_pair - 1‖ ≤ 1 / 2 := by nlinarith [sq_nonneg C_n]
  have hS_ge : 1 / 2 ≤ ‖S_pair‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖S_pair‖ + ‖S_pair - 1‖ := by
      calc ‖(1 : ℂ)‖ = ‖S_pair - (S_pair - 1)‖ := by ring_nf
        _ ≤ ‖S_pair‖ + ‖S_pair - 1‖ := norm_sub_le _ _
    rw [norm_one] at htri; linarith
  have hS_ne : S_pair ≠ 0 := by intro h0; rw [h0, norm_zero] at hS_ge; linarith
  have hSinv_norm : ‖S_pair⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hS_ge
  have hSinv_sub : ‖S_pair⁻¹ - 1‖ ≤ 20 * C_n ^ 2 * δ₀ := by
    have heq : S_pair⁻¹ - 1 = S_pair⁻¹ * (1 - S_pair) := by field_simp [hS_ne]
    rw [heq, norm_mul, norm_sub_rev]
    calc ‖S_pair⁻¹‖ * ‖S_pair - 1‖ ≤ 2 * (10 * C_n ^ 2 * δ₀) :=
          mul_le_mul hSinv_norm hS_bound (norm_nonneg _) (by norm_num)
      _ = 20 * C_n ^ 2 * δ₀ := by ring
  -- Step 2: For every `p ≠ 0`, bound `singleWirePairVal` (`≤ C_n² δ_odd`) and `contractPair - singleWirePairVal` (`≤ 8 C_n² δ₀ δ_odd`).
  have hp_bounds : ∀ p ∈ (Finset.univ : Finset (Fin 2 → Fin 4)).erase 0,
      ‖singleWirePairVal (Tu (p 0)) (Tw (p 1)) pu pw De q‖ ≤ C_n ^ 2 * δ_odd ∧
      ‖contractPair (Tu (p 0)) (Tw (p 1)) pu pw We fu fw -
        singleWirePairVal (Tu (p 0)) (Tw (p 1)) pu pw De q‖ ≤ 8 * C_n ^ 2 * δ₀ * δ_odd := by
    intro p hp
    have hpne : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
      by_contra h; push Not at h
      apply Finset.ne_of_mem_erase hp
      funext i; fin_cases i <;> [exact h.1; exact h.2]
    -- Show for ANY `(A, B)`: `outerR q q` term is `0` and `De` term has norm `≤ C_n² δ_odd δ₀^|A| δ₀^|B|`.
    have hAB_bound : ∀ A ∈ (Finset.univ.erase pu).powerset, ∀ B ∈ (Finset.univ.erase pw).powerset,
        contractPair (Tu (p 0)) (Tw (p 1)) pu pw (outerR q q)
          (fun i => if i ∈ A then ru i else q) (fun i => if i ∈ B then rw_ i else q) = 0 ∧
        ‖contractPair (Tu (p 0)) (Tw (p 1)) pu pw De
          (fun i => if i ∈ A then ru i else q) (fun i => if i ∈ B then rw_ i else q)‖ ≤
          C_n ^ 2 * δ_odd * δ₀ ^ A.card * δ₀ ^ B.card := by
      intro A hA B hB
      have hfu_ev : ∀ α, ∀ i ∈ Finset.univ.erase pu, ∀ h : H,
          S_half α h * (if i ∈ A then ru i else q) h = (if i ∈ A then ru i else q) h := by
        intro α i hi h; split_ifs
        · exact hru_even α i hi h
        · exact hSq α h
      have hfw_ev : ∀ α, ∀ i ∈ Finset.univ.erase pw, ∀ h : H,
          S_half α h * (if i ∈ B then rw_ i else q) h = (if i ∈ B then rw_ i else q) h := by
        intro α i hi h; split_ifs
        · exact hrw_even α i hi h
        · exact hSq α h
      have hCprod : vecNormC (Tu (p 0)) * vecNormC (Tw (p 1)) ≤ C_n ^ 2 := by
        rw [sq]; exact mul_le_mul (hTu_norm _) (hTw_norm _) (vecNormC_nonneg _) (by positivity)
      rcases hpne with hp0 | hp1
      · obtain ⟨α, hα⟩ := hTu_odd (p 0) hp0
        refine ⟨?_, ?_⟩
        · exact contractPair_eq_zero_of_left_odd (Tu (p 0)) (Tw (p 1)) pu pw (outerR q q) _ _
            (S_half α) hα (fun h₁ h₂ => by simp only [outerR, Matrix.of_apply]; rw [← mul_assoc, hSq α h₁])
            (hfu_ev α)
        · have hsplitW : De = sideEvenProj false (S_half α) De + sideOddProj false (S_half α) De :=
            (sideEvenProj_add_sideOddProj false (S_half α) De).symm
          have hev0 : contractPair (Tu (p 0)) (Tw (p 1)) pu pw (sideEvenProj false (S_half α) De)
              (fun i => if i ∈ A then ru i else q) (fun i => if i ∈ B then rw_ i else q) = 0 :=
            contractPair_eq_zero_of_left_odd (Tu (p 0)) (Tw (p 1)) pu pw _ _ _ (S_half α) hα
              (fun h₁ h₂ => by
                have h := mul_sideEvenProj_eq false (hS_sq α) De h₁ h₂
                simpa only [Bool.false_eq_true, ↓reduceIte] using h) (hfu_ev α)
          rw [hsplitW, contractPair_add_wire, hev0, zero_add]
          have hb := norm_contractPair_le (Tu (p 0)) (Tw (p 1)) pu pw
            (sideOddProj false (S_half α) De)
            (fun i => if i ∈ A then ru i else q) (fun i => if i ∈ B then rw_ i else q)
          have h1 : vecNormC (Tu (p 0)) * vecNormC (Tw (p 1)) *
                traceNormR (sideOddProj false (S_half α) De) ≤ C_n ^ 2 * δ_odd :=
            mul_le_mul hCprod (hDe_odd α false) (traceNormR_nonneg _) (sq_nonneg C_n)
          have h2 := mul_le_mul h1 (harm_prod_u A hA)
            (Finset.prod_nonneg fun _ _ => vecNormR_nonneg _) (by positivity)
          exact le_trans hb (mul_le_mul h2 (harm_prod_w B hB)
            (Finset.prod_nonneg fun _ _ => vecNormR_nonneg _) (by positivity))
      · obtain ⟨α, hα⟩ := hTw_odd (p 1) hp1
        refine ⟨?_, ?_⟩
        · exact contractPair_eq_zero_of_right_odd (Tu (p 0)) (Tw (p 1)) pu pw (outerR q q) _ _
            (S_half α) hα (fun h₁ h₂ => by simp only [outerR, Matrix.of_apply]; rw [mul_left_comm, hSq α h₂])
            (hfw_ev α)
        · have hsplitW : De = sideEvenProj true (S_half α) De + sideOddProj true (S_half α) De :=
            (sideEvenProj_add_sideOddProj true (S_half α) De).symm
          have hev0 : contractPair (Tu (p 0)) (Tw (p 1)) pu pw (sideEvenProj true (S_half α) De)
              (fun i => if i ∈ A then ru i else q) (fun i => if i ∈ B then rw_ i else q) = 0 :=
            contractPair_eq_zero_of_right_odd (Tu (p 0)) (Tw (p 1)) pu pw _ _ _ (S_half α) hα
              (fun h₁ h₂ => by
                have h := mul_sideEvenProj_eq true (hS_sq α) De h₁ h₂
                simpa only [↓reduceIte] using h) (hfw_ev α)
          rw [hsplitW, contractPair_add_wire, hev0, zero_add]
          have hb := norm_contractPair_le (Tu (p 0)) (Tw (p 1)) pu pw
            (sideOddProj true (S_half α) De)
            (fun i => if i ∈ A then ru i else q) (fun i => if i ∈ B then rw_ i else q)
          have h1 : vecNormC (Tu (p 0)) * vecNormC (Tw (p 1)) *
                traceNormR (sideOddProj true (S_half α) De) ≤ C_n ^ 2 * δ_odd :=
            mul_le_mul hCprod (hDe_odd α true) (traceNormR_nonneg _) (sq_nonneg C_n)
          have h2 := mul_le_mul h1 (harm_prod_u A hA)
            (Finset.prod_nonneg fun _ _ => vecNormR_nonneg _) (by positivity)
          exact le_trans hb (mul_le_mul h2 (harm_prod_w B hB)
            (Finset.prod_nonneg fun _ _ => vecNormR_nonneg _) (by positivity))
    have h00_eq : contractPair (Tu (p 0)) (Tw (p 1)) pu pw De
        (fun i => if i ∈ (∅ : Finset Iu) then ru i else q)
        (fun i => if i ∈ (∅ : Finset Iw) then rw_ i else q) =
        singleWirePairVal (Tu (p 0)) (Tw (p 1)) pu pw De q := by
      unfold contractPair singleWirePairVal; simp
    refine ⟨?_, ?_⟩
    · rw [← h00_eq]
      have h := (hAB_bound ∅ (Finset.empty_mem_powerset _) ∅ (Finset.empty_mem_powerset _)).2
      simpa using h
    · dsimp only [We, fu, fw]
      rw [contractPair_add_wire, contractPair_arms_expansion, contractPair_arms_expansion]
      have hqq0 : ∑ A ∈ (Finset.univ.erase pu).powerset, ∑ B ∈ (Finset.univ.erase pw).powerset,
          contractPair (Tu (p 0)) (Tw (p 1)) pu pw (outerR q q)
            (fun i => if i ∈ A then ru i else q) (fun i => if i ∈ B then rw_ i else q) = 0 :=
        Finset.sum_eq_zero fun A hA => Finset.sum_eq_zero fun B hB => (hAB_bound A hA B hB).1
      rw [hqq0, zero_add, ← Finset.sum_product']
      have hmem00 : (∅, ∅) ∈ (Finset.univ.erase pu).powerset ×ˢ (Finset.univ.erase pw).powerset :=
        Finset.mem_product.mpr ⟨Finset.empty_mem_powerset _, Finset.empty_mem_powerset _⟩
      rw [← Finset.add_sum_erase _ _ hmem00, h00_eq, add_sub_cancel_left]
      calc ‖∑ q' ∈ ((Finset.univ.erase pu).powerset ×ˢ (Finset.univ.erase pw).powerset).erase (∅, ∅), _‖
          ≤ ∑ q' ∈ ((Finset.univ.erase pu).powerset ×ˢ (Finset.univ.erase pw).powerset).erase (∅, ∅),
              C_n ^ 2 * δ_odd * (δ₀ ^ q'.1.card * δ₀ ^ q'.2.card) := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun q' hq' => ?_)
            have hq'' := Finset.mem_product.mp (Finset.mem_of_mem_erase hq')
            have h := (hAB_bound q'.1 hq''.1 q'.2 hq''.2).2
            linarith
        _ = C_n ^ 2 * δ_odd *
              ∑ q' ∈ ((Finset.univ.erase pu).powerset ×ˢ (Finset.univ.erase pw).powerset).erase (∅, ∅),
                (δ₀ ^ q'.1.card * δ₀ ^ q'.2.card) := (Finset.mul_sum _ _ _).symm
        _ = C_n ^ 2 * δ_odd * ((1 + δ₀) ^ (Finset.univ.erase pu).card *
              (1 + δ₀) ^ (Finset.univ.erase pw).card - 1) := by
            congr 1
            have hfull := Finset.add_sum_erase
              ((Finset.univ.erase pu).powerset ×ˢ (Finset.univ.erase pw).powerset)
              (fun q' : Finset Iu × Finset Iw => δ₀ ^ q'.1.card * δ₀ ^ q'.2.card) hmem00
            have hprod : ∑ q' ∈ (Finset.univ.erase pu).powerset ×ˢ (Finset.univ.erase pw).powerset,
                (δ₀ ^ q'.1.card * δ₀ ^ q'.2.card) =
                (1 + δ₀) ^ (Finset.univ.erase pu).card * (1 + δ₀) ^ (Finset.univ.erase pw).card := by
              rw [Finset.sum_product]
              dsimp only
              rw [← Finset.sum_mul_sum, sum_powerset_pow_card, sum_powerset_pow_card]
            simp only [Finset.card_empty, pow_zero, mul_one] at hfull
            linarith
        _ ≤ C_n ^ 2 * δ_odd * ((1 + δ₀) ^ 4 - 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← pow_add]
            have hle : (1 + δ₀) ^ ((Finset.univ.erase pu).card + (Finset.univ.erase pw).card) ≤
                (1 + δ₀) ^ 4 := pow_le_pow_right₀ (by linarith) (by omega)
            linarith
        _ ≤ C_n ^ 2 * δ_odd * (8 * δ₀) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h4 := one_add_pow_sub_one_le (m := 4) hδ₀ (by norm_num; linarith)
            norm_num at h4; linarith
        _ = 8 * C_n ^ 2 * δ₀ * δ_odd := by ring
  -- Step 3: Combine `S_pair⁻¹ • U_pair - U_single = (S_pair⁻¹ - 1) • U_single + S_pair⁻¹ • (U_pair - U_single)`.
  refine ⟨hS_ne, hS_bound, ?_⟩
  have hcard15 : (((Finset.univ : Finset (Fin 2 → Fin 4)).erase 0).card : ℝ) ≤ 16 := by
    have h1 : ((Finset.univ : Finset (Fin 2 → Fin 4)).erase 0).card ≤ 16 := by
      have hle := Finset.card_le_card (Finset.erase_subset (0 : Fin 2 → Fin 4) Finset.univ)
      simp [Fintype.card_fin] at hle ⊢
    exact_mod_cast h1
  have hUs_op : opNormBoundGen U_single (16 * C_n ^ 2 * δ_odd) := by
    refine opNormBoundGen_mono
      (opNormBoundGen_sum _ _ (fun _ => C_n ^ 2 * δ_odd) fun p hp => ?_) ?_
    · have hsm := opNormBoundGen_smul
        (singleWirePairVal (Tu (p 0)) (Tw (p 1)) pu pw De q) (opNormBoundGen_pauliStr 2 p)
      rw [mul_one] at hsm
      exact opNormBoundGen_mono hsm (hp_bounds p hp).1
    · rw [Finset.sum_const, nsmul_eq_mul]
      calc (((Finset.univ : Finset (Fin 2 → Fin 4)).erase 0).card : ℝ) * (C_n ^ 2 * δ_odd)
          ≤ 16 * (C_n ^ 2 * δ_odd) := mul_le_mul_of_nonneg_right hcard15 (by positivity)
        _ = 16 * C_n ^ 2 * δ_odd := by ring
  have hUdiff_op : opNormBoundGen (U_pair - U_single) (128 * C_n ^ 2 * δ₀ * δ_odd) := by
    have hsub : U_pair - U_single =
        ∑ p ∈ (Finset.univ : Finset (Fin 2 → Fin 4)).erase 0,
          (contractPair (Tu (p 0)) (Tw (p 1)) pu pw We fu fw -
            singleWirePairVal (Tu (p 0)) (Tw (p 1)) pu pw De q) • pauliStr 2 p := by
      dsimp only [U_pair, U_single]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => (sub_smul _ _ _).symm
    rw [hsub]
    refine opNormBoundGen_mono
      (opNormBoundGen_sum _ _ (fun _ => 8 * C_n ^ 2 * δ₀ * δ_odd) fun p hp => ?_) ?_
    · have hsm := opNormBoundGen_smul
        (contractPair (Tu (p 0)) (Tw (p 1)) pu pw We fu fw -
          singleWirePairVal (Tu (p 0)) (Tw (p 1)) pu pw De q)
        (opNormBoundGen_pauliStr 2 p)
      rw [mul_one] at hsm
      exact opNormBoundGen_mono hsm (hp_bounds p hp).2
    · rw [Finset.sum_const, nsmul_eq_mul]
      calc (((Finset.univ : Finset (Fin 2 → Fin 4)).erase 0).card : ℝ) * (8 * C_n ^ 2 * δ₀ * δ_odd)
          ≤ 16 * (8 * C_n ^ 2 * δ₀ * δ_odd) := mul_le_mul_of_nonneg_right hcard15 (by positivity)
        _ = 128 * C_n ^ 2 * δ₀ * δ_odd := by ring
  have hsplit : S_pair⁻¹ • U_pair - U_single =
      (S_pair⁻¹ - 1) • U_single + S_pair⁻¹ • (U_pair - U_single) := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [hsplit]
  have ht1 : opNormBoundGen ((S_pair⁻¹ - 1) • U_single) (320 * C_n ^ 4 * δ₀ * δ_odd) := by
    refine opNormBoundGen_mono (opNormBoundGen_smul (S_pair⁻¹ - 1) hUs_op) ?_
    calc ‖S_pair⁻¹ - 1‖ * (16 * C_n ^ 2 * δ_odd)
        ≤ (20 * C_n ^ 2 * δ₀) * (16 * C_n ^ 2 * δ_odd) :=
          mul_le_mul_of_nonneg_right hSinv_sub (by positivity)
      _ = 320 * C_n ^ 4 * δ₀ * δ_odd := by ring
  have ht2 : opNormBoundGen (S_pair⁻¹ • (U_pair - U_single)) (256 * C_n ^ 4 * δ₀ * δ_odd) := by
    refine opNormBoundGen_mono (opNormBoundGen_smul S_pair⁻¹ hUdiff_op) ?_
    have hC4 : C_n ^ 2 ≤ C_n ^ 4 := by
      have : C_n ^ 2 * 1 ≤ C_n ^ 2 * C_n ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg C_n)
      linarith
    calc ‖S_pair⁻¹‖ * (128 * C_n ^ 2 * δ₀ * δ_odd)
        ≤ 2 * (128 * C_n ^ 2 * δ₀ * δ_odd) :=
          mul_le_mul_of_nonneg_right hSinv_norm (by positivity)
      _ = 256 * C_n ^ 2 * δ₀ * δ_odd := by ring
      _ ≤ 256 * C_n ^ 4 * δ₀ * δ_odd := by
          have h1 : 256 * C_n ^ 2 ≤ 256 * C_n ^ 4 := by linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hδ₀) hδ_odd
  refine opNormBoundGen_mono (opNormBoundGen_add ht1 ht2) ?_
  linarith

/-- **Full Network vs. Isolated-Pair Multi-Wire Bound (Section 6.4)**:
    Combines `multiwire_Mlog_sub_singleSum_bound` and `isolatedPair_Mlog_sub_single_bound`
    to bound `(M_log - 1) - ∑_{e intact} embedPairOp (src e) (dst e) (M_pair e - 1)` in operator norm
    by `3712 * |E|² * C_n⁴ * δ₀ * δ_odd` (and `≤ 33408 * N² * C_n⁴ * δ₀ * δ_odd` since `|E| ≤ 3 N`). -/
theorem multiwire_Mlog_sub_pairSum_bound {N : ℕ} {E H : Type*}
    [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
    {src dst : E → Fin N} (hsimple : ∀ e : E, src e ≠ dst e)
    (hdeg : ∀ v : Fin N, Fintype.card (Inc src dst v) ≤ 3)
    (Tnorm : ∀ v : Fin N, Fin 4 → (Inc src dst v → H) → ℂ)
    (q : H → ℝ) (hq : vecNormSqR q = 1)
    (S_half : Fin 3 → H → ℝ)
    (hS_sq : ∀ α h, (S_half α h) ^ 2 = 1)
    (hSq : ∀ α h, S_half α h * q h = q h)
    (hT_q0 : ∀ v : Fin N, allQVal (Tnorm v 0) q = 1)
    (hT_odd : ∀ (v : Fin N) (p : Fin 4), p ≠ 0 →
      ∃ α : Fin 3, ∀ g : Inc src dst v → H,
        (∏ i : Inc src dst v, ((S_half α (g i) : ℝ) : ℂ)) * Tnorm v p g = -Tnorm v p g)
    (x : E → Bool) (D : E → Matrix H H ℝ)
    (ru : ∀ e : E, Inc src dst (src e) → H → ℝ)
    (rw_ : ∀ e : E, Inc src dst (dst e) → H → ℝ)
    {C_n δ₀ δ_odd : ℝ} (hCn1 : 1 ≤ C_n) (hδ₀ : 0 ≤ δ₀) (hδ_odd : 0 ≤ δ_odd)
    (hT_norm : ∀ (v : Fin N) (p : Fin 4), vecNormC (Tnorm v p) ≤ C_n)
    (hD0 : ∀ e : E, traceNormR (D e) ≤ δ₀)
    (hDodd : ∀ (e : E) (α : Fin 3) (b : Bool), x e = true →
      traceNormR (sideOddProj b (S_half α) (D e)) ≤ δ_odd)
    (hDcut : ∀ (e : E) (α : Fin 3) (b : Bool), x e = false →
      sideOddProj b (S_half α) (D e) = 0)
    (hru_norm : ∀ e : E, ∀ p ∈ Finset.univ.erase (⟨(e, false), rfl⟩ : Inc src dst (src e)),
      vecNormR (ru e p) ≤ δ₀)
    (hrw_norm : ∀ e : E, ∀ p ∈ Finset.univ.erase (⟨(e, true), rfl⟩ : Inc src dst (dst e)),
      vecNormR (rw_ e p) ≤ δ₀)
    (hru_even : ∀ (e : E) (α : Fin 3),
      ∀ p ∈ Finset.univ.erase (⟨(e, false), rfl⟩ : Inc src dst (src e)),
      ∀ h : H, S_half α h * ru e p h = ru e p h)
    (hrw_even : ∀ (e : E) (α : Fin 3),
      ∀ p ∈ Finset.univ.erase (⟨(e, true), rfl⟩ : Inc src dst (dst e)),
      ∀ h : H, S_half α h * rw_ e p h = rw_ e p h)
    (hsmall : 16 * max 1 (Fintype.card E : ℝ) * C_n ^ 2 * δ₀ ≤ 1 / 2) :
    let W := fun e => outerR q q + D e
    let S := contractNet src dst (fun v => Tnorm v 0) W
    let U := ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0,
      contractNet src dst (fun v => Tnorm v (P v)) W • pauliStr N P
    let M_log := (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) + S⁻¹ • U
    let M_pair : E → Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := fun e =>
      let fu := fun p => q + ru e p
      let fw := fun p => q + rw_ e p
      let Se := contractPair (Tnorm (src e) 0) (Tnorm (dst e) 0)
        ⟨(e, false), rfl⟩ ⟨(e, true), rfl⟩ (W e) fu fw
      let Ue := ∑ p ∈ (Finset.univ : Finset (Fin 2 → Fin 4)).erase 0,
        contractPair (Tnorm (src e) (p 0)) (Tnorm (dst e) (p 1))
          ⟨(e, false), rfl⟩ ⟨(e, true), rfl⟩ (W e) fu fw • pauliStr 2 p
      1 + Se⁻¹ • Ue
    opNormBoundGen
      ((M_log - 1) - ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
        embedPairOp (src e) (dst e) (M_pair e - 1))
      (3712 * (Fintype.card E : ℝ) ^ 2 * C_n ^ 4 * δ₀ * δ_odd) ∧
    opNormBoundGen
      ((M_log - 1) - ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
        embedPairOp (src e) (dst e) (M_pair e - 1))
      (33408 * (N : ℝ) ^ 2 * C_n ^ 4 * δ₀ * δ_odd) := by
  intro W S U M_log M_pair
  have hsmall_E : 16 * (Fintype.card E : ℝ) * C_n ^ 2 * δ₀ ≤ 1 / 2 := by
    have h1 : (Fintype.card E : ℝ) ≤ max 1 (Fintype.card E : ℝ) := le_max_right _ _
    have h2 : 0 ≤ 16 * C_n ^ 2 * δ₀ := by positivity
    nlinarith
  have hsmall_1 : 16 * C_n ^ 2 * δ₀ ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ max 1 (Fintype.card E : ℝ) := le_max_left _ _
    have h2 : 0 ≤ 16 * C_n ^ 2 * δ₀ := by positivity
    nlinarith
  have hnet := (multiwire_Mlog_sub_singleSum_bound hsimple hdeg Tnorm q hq S_half hS_sq hSq
    hT_q0 hT_odd x D hCn1 hδ₀ hδ_odd hT_norm hD0 hDodd hDcut hsmall_E).2.2
  have hpair_diff : ∀ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
      opNormBoundGen
        (singleWireOp src dst Tnorm q D e - embedPairOp (src e) (dst e) (M_pair e - 1))
        (576 * C_n ^ 4 * δ₀ * δ_odd) := by
    intro e he
    have hxe : x e = true := (Finset.mem_filter.mp he).2
    set fu := fun p => q + ru e p
    set fw := fun p => q + rw_ e p
    set Se := contractPair (Tnorm (src e) 0) (Tnorm (dst e) 0)
      ⟨(e, false), rfl⟩ ⟨(e, true), rfl⟩ (outerR q q + D e) fu fw
    set Ue := ∑ p ∈ (Finset.univ : Finset (Fin 2 → Fin 4)).erase 0,
      contractPair (Tnorm (src e) (p 0)) (Tnorm (dst e) (p 1))
        ⟨(e, false), rfl⟩ ⟨(e, true), rfl⟩ (outerR q q + D e) fu fw • pauliStr 2 p
    set Us := ∑ p ∈ (Finset.univ : Finset (Fin 2 → Fin 4)).erase 0,
      singleWirePairVal (Tnorm (src e) (p 0)) (Tnorm (dst e) (p 1))
        ⟨(e, false), rfl⟩ ⟨(e, true), rfl⟩ (D e) q • pauliStr 2 p
    have hp : opNormBoundGen (Se⁻¹ • Ue - Us) (576 * C_n ^ 4 * δ₀ * δ_odd) :=
      (isolatedPair_Mlog_sub_single_bound (Tnorm (src e)) (Tnorm (dst e))
        ⟨(e, false), rfl⟩ ⟨(e, true), rfl⟩ (hdeg (src e)) (hdeg (dst e))
        q hq S_half hS_sq hSq (hT_q0 (src e)) (hT_q0 (dst e))
        (hT_odd (src e)) (hT_odd (dst e)) (D e) (ru e) (rw_ e)
        hCn1 hδ₀ hδ_odd (hT_norm (src e)) (hT_norm (dst e)) (hD0 e)
        (fun α b => hDodd e α b hxe) (hru_norm e) (hrw_norm e) (hru_even e) (hrw_even e) hsmall_1).2.2
    have hMp_sub : M_pair e - 1 = Se⁻¹ • Ue := by
      change (1 + Se⁻¹ • Ue) - 1 = Se⁻¹ • Ue; abel
    have hUs_emb : embedPairOp (src e) (dst e) Us = singleWireOp src dst Tnorm q D e := by
      dsimp only [Us]; unfold singleWireOp
      rw [embedPairOp_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [embedPairOp_smul, embedPairOp_pauliStr]
    have hemb := opNormBoundGen_embedPairOp (hsimple e) hp
    rw [embedPairOp_sub, ← hMp_sub, hUs_emb] at hemb
    have hneg := opNormBoundGen_neg hemb
    simpa only [neg_sub] using hneg
  have hsum_pairs : opNormBoundGen
      ((∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
          singleWireOp src dst Tnorm q D e) -
        ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
          embedPairOp (src e) (dst e) (M_pair e - 1))
      (576 * (Fintype.card E : ℝ) ^ 2 * C_n ^ 4 * δ₀ * δ_odd) := by
    rw [← Finset.sum_sub_distrib]
    refine opNormBoundGen_mono
      (opNormBoundGen_sum _ _ (fun _ => 576 * C_n ^ 4 * δ₀ * δ_odd) hpair_diff) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (((Finset.univ : Finset E).filter (fun e => x e = true)).card : ℝ) ≤
        (Fintype.card E : ℝ) ^ 2 := by
      have h1 : ((Finset.univ : Finset E).filter (fun e => x e = true)).card ≤ Fintype.card E :=
        Finset.card_le_univ _
      have h2 : Fintype.card E ≤ Fintype.card E ^ 2 := by
        rw [sq]; exact Nat.le_mul_self _
      exact_mod_cast le_trans h1 h2
    calc (((Finset.univ : Finset E).filter (fun e => x e = true)).card : ℝ) *
            (576 * C_n ^ 4 * δ₀ * δ_odd)
        ≤ (Fintype.card E : ℝ) ^ 2 * (576 * C_n ^ 4 * δ₀ * δ_odd) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 576 * (Fintype.card E : ℝ) ^ 2 * C_n ^ 4 * δ₀ * δ_odd := by ring
  have hmain : opNormBoundGen
      ((M_log - 1) - ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
        embedPairOp (src e) (dst e) (M_pair e - 1))
      (3712 * (Fintype.card E : ℝ) ^ 2 * C_n ^ 4 * δ₀ * δ_odd) := by
    have hMsub : M_log - 1 = S⁻¹ • U := by dsimp only [M_log]; abel
    have htri : (M_log - 1) - ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
          embedPairOp (src e) (dst e) (M_pair e - 1) =
        (S⁻¹ • U - ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
          singleWireOp src dst Tnorm q D e) +
        ((∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
          singleWireOp src dst Tnorm q D e) -
        ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
          embedPairOp (src e) (dst e) (M_pair e - 1)) := by
      rw [hMsub]; abel
    rw [htri]
    refine opNormBoundGen_mono (opNormBoundGen_add hnet hsum_pairs) ?_
    linarith
  refine ⟨hmain, opNormBoundGen_mono hmain ?_⟩
  have hE_le : (Fintype.card E : ℝ) ≤ 3 * (N : ℝ) := by
    exact_mod_cast (card_edges_le_of_deg3 src dst hdeg).2
  have hE_sq : (Fintype.card E : ℝ) ^ 2 ≤ 9 * (N : ℝ) ^ 2 := by
    calc (Fintype.card E : ℝ) ^ 2 ≤ (3 * (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hE_le 2
      _ = 9 * (N : ℝ) ^ 2 := by ring
  have h1 : 3712 * (Fintype.card E : ℝ) ^ 2 ≤ 33408 * (N : ℝ) ^ 2 := by linarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) hδ₀) hδ_odd

/-- **Multi-Wire Bound on Linearized Coupling Operator `K = (M_B^log - M_{2B}^log) / B`**:
    Subtracted at `t = B, 2B` and divided by `B > 0`, and combined with per-pair spin-dot
    approximations `opNormBoundGen (K_pair e - J e • spinDot 2 0 1) err_pair`. -/
theorem multiwire_linearizedOp_bound {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {src dst : E → Fin N} (_hsimple : ∀ e : E, src e ≠ dst e)
    (x : E → Bool) {B err_B err_2B : ℝ} (hB : 0 < B)
    (M_log_B M_log_2B : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)
    (M_pair_B M_pair_2B : E → Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
    (hB_bound : opNormBoundGen
      ((M_log_B - 1) - ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
        embedPairOp (src e) (dst e) (M_pair_B e - 1)) err_B)
    (h2B_bound : opNormBoundGen
      ((M_log_2B - 1) - ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
        embedPairOp (src e) (dst e) (M_pair_2B e - 1)) err_2B) :
    let K := (((B : ℝ) : ℂ)⁻¹) • (M_log_B - M_log_2B)
    let K_pair : E → Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := fun e =>
      (((B : ℝ) : ℂ)⁻¹) • (M_pair_B e - M_pair_2B e)
    opNormBoundGen
      (K - ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
        embedPairOp (src e) (dst e) (K_pair e))
      ((err_B + err_2B) / B) := by
  intro K K_pair
  have hdiff : K - ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
        embedPairOp (src e) (dst e) (K_pair e) =
      (((B : ℝ) : ℂ)⁻¹) •
        (((M_log_B - 1) - ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
          embedPairOp (src e) (dst e) (M_pair_B e - 1)) -
        ((M_log_2B - 1) - ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
          embedPairOp (src e) (dst e) (M_pair_2B e - 1))) := by
    dsimp only [K, K_pair]
    have hsum_sub :
        (∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
          embedPairOp (src e) (dst e) (M_pair_B e - 1)) -
        (∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
          embedPairOp (src e) (dst e) (M_pair_2B e - 1)) =
        ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
          embedPairOp (src e) (dst e) (M_pair_B e - M_pair_2B e) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← embedPairOp_sub]
      apply congrArg (embedPairOp (src e) (dst e))
      abel
    have hsum_smul : ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
          embedPairOp (src e) (dst e) ((((B : ℝ) : ℂ)⁻¹) • (M_pair_B e - M_pair_2B e)) =
        (((B : ℝ) : ℂ)⁻¹) • ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
          embedPairOp (src e) (dst e) (M_pair_B e - M_pair_2B e) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun e _ => embedPairOp_smul _ _ _ _
    rw [hsum_smul, ← smul_sub]
    apply congrArg ((((B : ℝ) : ℂ)⁻¹) • ·)
    rw [← hsum_sub]
    set SB := ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
      embedPairOp (src e) (dst e) (M_pair_B e - 1)
    set S2B := ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
      embedPairOp (src e) (dst e) (M_pair_2B e - 1)
    abel
  rw [hdiff]
  have hsub := opNormBoundGen_sub hB_bound h2B_bound
  have hsm := opNormBoundGen_smul (((B : ℝ) : ℂ)⁻¹) hsub
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB, inv_mul_eq_div] at hsm
  exact hsm

/-- Combining `multiwire_linearizedOp_bound` with per-pair Heisenberg approximations
    `opNormBoundGen (K_pair e - J e • spinDot 2 0 1) (err_pair e)` yields the Section 6.4 multi-wire error bound. -/
theorem multiwire_heisenberg_approx {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {src dst : E → Fin N} (hsimple : ∀ e : E, src e ≠ dst e)
    (x : E → Bool)
    (K : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)
    (K_pair : E → Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)
    (J : E → ℝ) {err_multi : ℝ} (err_pair : E → ℝ)
    (hmulti : opNormBoundGen
      (K - ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
        embedPairOp (src e) (dst e) (K_pair e)) err_multi)
    (hpair : ∀ e : E, x e = true →
      opNormBoundGen
        (K_pair e - ((J e : ℝ) : ℂ) • spinDot 2 ⟨0, by omega⟩ ⟨1, by omega⟩) (err_pair e)) :
    opNormBoundGen
      (K - ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
        ((J e : ℝ) : ℂ) • spinDot N (src e) (dst e))
      (err_multi + ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true), err_pair e) := by
  have hsplit : K - ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
        ((J e : ℝ) : ℂ) • spinDot N (src e) (dst e) =
      (K - ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
        embedPairOp (src e) (dst e) (K_pair e)) +
      ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
        embedPairOp (src e) (dst e)
          (K_pair e - ((J e : ℝ) : ℂ) • spinDot 2 ⟨0, by omega⟩ ⟨1, by omega⟩) := by
    have hsum : ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
          embedPairOp (src e) (dst e)
            (K_pair e - ((J e : ℝ) : ℂ) • spinDot 2 ⟨0, by omega⟩ ⟨1, by omega⟩) =
        (∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
          embedPairOp (src e) (dst e) (K_pair e)) -
        ∑ e ∈ (Finset.univ : Finset E).filter (fun e => x e = true),
          ((J e : ℝ) : ℂ) • spinDot N (src e) (dst e) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [embedPairOp_sub, embedPairOp_smul, embedPairOp_spinDot (hsimple e)]
    rw [hsum]; abel
  rw [hsplit]
  refine opNormBoundGen_add hmulti
    (opNormBoundGen_sum _ _ err_pair fun e he =>
      opNormBoundGen_embedPairOp (hsimple e) (hpair e (Finset.mem_filter.mp he).2))

/-! ## Section 5: Polynomial Cluster Expansion of `S(x) - 1` & Möbius Tail (Section 6.5) -/

/-- Cut/intact wire matrix interpolating linearly in `x e ∈ Bool`:
    `outerR q q + D_cut e + (if x e then 1 else 0) • (D_intact e - D_cut e)`. -/
def wireMatrixOfCut {E H : Type*} (q : H → ℝ)
    (D_cut D_intact : E → Matrix H H ℝ) (x : E → Bool) (e : E) : Matrix H H ℝ :=
  outerR q q + D_cut e + (if x e then (1 : ℝ) else 0) • (D_intact e - D_cut e)

lemma wireMatrixOfCut_eq_ite {E H : Type*} (q : H → ℝ)
    (D_cut D_intact : E → Matrix H H ℝ) (x : E → Bool) (e : E) :
    wireMatrixOfCut q D_cut D_intact x e =
      outerR q q + if x e then D_intact e else D_cut e := by
  unfold wireMatrixOfCut
  cases hx : x e <;> simp [add_assoc]

/-- Real-part scalar contraction `S(x)` as a function of the cut/intact bitstring `x : E → Bool`. -/
def scalarNetOfCut {N : ℕ} {E H : Type*} [Fintype E] [DecidableEq E] [Fintype H]
    (src dst : E → Fin N)
    (Tnorm : ∀ v : Fin N, (Inc src dst v → H) → ℂ)
    (q : H → ℝ) (D_cut D_intact : E → Matrix H H ℝ) (x : E → Bool) : ℝ :=
  (contractNet src dst Tnorm (wireMatrixOfCut q D_cut D_intact x)).re

/-- Explicit multilinear coefficient `a_U` in `scalarNetOfCut x = ∑ U, a_U * boolMonom U x`. -/
def scalarNetCoeff {N : ℕ} {E H : Type*} [Fintype E] [DecidableEq E] [Fintype H]
    (src dst : E → Fin N)
    (Tnorm : ∀ v : Fin N, (Inc src dst v → H) → ℂ)
    (q : H → ℝ) (D_cut D_intact : E → Matrix H H ℝ) (U : Finset E) : ℝ :=
  ∑ G ∈ (Finset.univ \ U).powerset,
    (contractSubset src dst Tnorm q
      (fun e => if e ∈ U then D_intact e - D_cut e else D_cut e) (U ∪ G)).re

private lemma nat_choose_le_pow (m j : ℕ) : m.choose j ≤ m ^ j := by
  have h1 : m.choose j ≤ j.factorial * m.choose j :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
  rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact le_trans h1 (Nat.descFactorial_le_pow m j)

private lemma card_filter_card_eq_le_pow {E : Type*} [Fintype E] [DecidableEq E] (j : ℕ) :
    ((Finset.univ : Finset (Finset E)).filter (fun U => U.card = j)).card ≤
      (Fintype.card E) ^ j := by
  have hfilt : (Finset.univ : Finset (Finset E)).filter (fun U => U.card = j) =
      (Finset.univ : Finset E).powersetCard j := by
    ext U; simp [Finset.mem_powersetCard]
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ]
  exact nat_choose_le_pow (Fintype.card E) j

/-- **Multilinear Cluster Expansion of `S(x)` (Section 6.5)**:
    For normalized local arrays (`allQVal (Tnorm v) q = 1`, `vecNormC (Tnorm v) ≤ C_n` with `1 ≤ C_n`)
    and cut/intact remainders (`traceNormR (D_cut e) ≤ δ₀`, `traceNormR (D_intact e) ≤ δ₀`):
    1. `scalarNetOfCut x = ∑ U : Finset E, scalarNetCoeff U * boolMonom U x`
    2. `|scalarNetCoeff ∅ - 1| ≤ (1 + C_n² δ₀)^|E| - 1`
    3. For every `j ≥ 1`,
       `∑_{U : U.card = j} |scalarNetCoeff U| ≤ (1 + C_n² δ₀)^|E| * (2 |E| C_n² δ₀)^j`. -/
theorem scalarNetOfCut_multilinear_expansion {N : ℕ} {E H : Type*}
    [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
    (src dst : E → Fin N)
    (Tnorm : ∀ v : Fin N, (Inc src dst v → H) → ℂ)
    (q : H → ℝ) (hq : vecNormSqR q = 1)
    (D_cut D_intact : E → Matrix H H ℝ)
    {C_n δ₀ : ℝ} (hCn1 : 1 ≤ C_n) (hδ₀ : 0 ≤ δ₀)
    (h1 : ∀ v : Fin N, allQVal (Tnorm v) q = 1)
    (hC : ∀ v : Fin N, vecNormC (Tnorm v) ≤ C_n)
    (hDcut : ∀ e : E, traceNormR (D_cut e) ≤ δ₀)
    (hDint : ∀ e : E, traceNormR (D_intact e) ≤ δ₀) :
    (∀ x : E → Bool,
      scalarNetOfCut src dst Tnorm q D_cut D_intact x =
        ∑ U : Finset E, scalarNetCoeff src dst Tnorm q D_cut D_intact U * boolMonom U x) ∧
    |scalarNetCoeff src dst Tnorm q D_cut D_intact ∅ - 1| ≤
      (1 + C_n ^ 2 * δ₀) ^ Fintype.card E - 1 ∧
    (∀ j : ℕ, 1 ≤ j →
      ∑ U ∈ (Finset.univ : Finset (Finset E)).filter (fun U => U.card = j),
        |scalarNetCoeff src dst Tnorm q D_cut D_intact U| ≤
        (1 + C_n ^ 2 * δ₀) ^ Fintype.card E * (2 * (Fintype.card E : ℝ) * C_n ^ 2 * δ₀) ^ j) := by
  let ΔD : E → Matrix H H ℝ := fun e => D_intact e - D_cut e
  have hΔD_norm : ∀ e : E, traceNormR (ΔD e) ≤ 2 * δ₀ := fun e => by
    have h := traceNormR_sub_le (D_intact e) (D_cut e)
    linarith [hDint e, hDcut e]
  -- Part 1: Exact multilinear expansion.
  have hexp : ∀ x : E → Bool,
      scalarNetOfCut src dst Tnorm q D_cut D_intact x =
        ∑ U : Finset E, scalarNetCoeff src dst Tnorm q D_cut D_intact U * boolMonom U x := by
    intro x
    unfold scalarNetOfCut wireMatrixOfCut
    rw [contractNet_add_expansion src dst Tnorm (fun e => outerR q q + D_cut e)
      (fun e => (if x e then (1 : ℝ) else 0) • ΔD e)]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    -- Pull `boolMonom U x` out of `contractNet`.
    have hpull : contractNet src dst Tnorm
          (fun e => if e ∈ U then (if x e then (1 : ℝ) else 0) • ΔD e else outerR q q + D_cut e) =
        ((boolMonom U x : ℝ) : ℂ) * contractNet src dst Tnorm
          (fun e => if e ∈ U then ΔD e else outerR q q + D_cut e) := by
      unfold contractNet boolMonom
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => ?_
      have hwire : ∏ e : E,
            (((if e ∈ U then (if x e then (1 : ℝ) else 0) • ΔD e else outerR q q + D_cut e)
              (η e).1 (η e).2 : ℝ) : ℂ) =
          ((∏ e ∈ U, if x e then (1 : ℝ) else 0 : ℝ) : ℂ) *
          ∏ e : E, (((if e ∈ U then ΔD e else outerR q q + D_cut e) (η e).1 (η e).2 : ℝ) : ℂ) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : E => e ∈ U)]
        conv_rhs => arg 2; rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : E => e ∈ U)]
        have hL : Finset.univ.filter (fun e : E => e ∈ U) = U := by ext e; simp
        rw [hL, ← mul_assoc]
        congr 1
        · rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun e he => by
            simp only [he, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
        · refine Finset.prod_congr rfl fun e he => by
            simp only [Finset.mem_filter] at he
            simp only [he.2, ↓reduceIte]
      rw [hwire]; ring
    -- Expand `e ∉ U` wires into `outerR q q` and `D_cut e`:
    have hexp_U : contractNet src dst Tnorm
          (fun e => if e ∈ U then ΔD e else outerR q q + D_cut e) =
        ∑ G ∈ (Finset.univ \ U).powerset,
          contractSubset src dst Tnorm q
            (fun e => if e ∈ U then ΔD e else D_cut e) (U ∪ G) := by
      have hsplit_W : (fun e : E => if e ∈ U then ΔD e else outerR q q + D_cut e) =
          fun e => (if e ∈ U then ΔD e else outerR q q) + (if e ∈ U then 0 else D_cut e) := by
        funext e; by_cases he : e ∈ U <;> simp [he]
      rw [hsplit_W, contractNet_add_expansion]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ U).powerset)]
      · refine Finset.sum_congr rfl fun G hG => ?_
        have hGsub : G ⊆ Finset.univ \ U := Finset.mem_powerset.mp hG
        unfold contractSubset
        congr 1; funext e
        by_cases heU : e ∈ U
        · have heG : e ∉ G := fun h => (Finset.mem_sdiff.mp (hGsub h)).2 heU
          simp [heU, heG]
        · by_cases heG : e ∈ G <;> simp [heU, heG]
      · intro G _ hGnot
        rw [Finset.mem_powerset] at hGnot
        have hex : ∃ e ∈ G, e ∈ U := by
          by_contra hall; push Not at hall
          apply hGnot; intro e he
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, hall e he⟩
        obtain ⟨e₀, heG, heU⟩ := hex
        unfold contractNet
        refine Finset.sum_eq_zero fun η _ => ?_
        have hprod0 : ∏ e : E,
            (((if e ∈ G then if e ∈ U then (0 : Matrix H H ℝ) else D_cut e
              else if e ∈ U then ΔD e else outerR q q) (η e).1 (η e).2 : ℝ) : ℂ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [heG, heU])
        rw [hprod0, mul_zero]
    rw [hpull, Complex.re_ofReal_mul, hexp_U, Complex.re_sum, mul_comm]
    rfl
  -- Part 2: Bound `|scalarNetCoeff ∅ - 1|`.
  have h0_bound : |scalarNetCoeff src dst Tnorm q D_cut D_intact ∅ - 1| ≤
      (1 + C_n ^ 2 * δ₀) ^ Fintype.card E - 1 := by
    have hcoeff0 : scalarNetCoeff src dst Tnorm q D_cut D_intact ∅ =
        (contractNet src dst Tnorm (fun e => outerR q q + D_cut e)).re := by
      have h := hexp (fun _ => false)
      have hfalse : scalarNetOfCut src dst Tnorm q D_cut D_intact (fun _ => false) =
          (contractNet src dst Tnorm (fun e => outerR q q + D_cut e)).re := by
        unfold scalarNetOfCut wireMatrixOfCut; simp
      rw [hfalse] at h
      rw [h]
      symm
      rw [Finset.sum_eq_single (∅ : Finset E)]
      · simp [boolMonom_empty]
      · intro U _ hUne
        have hne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hUne
        obtain ⟨e, he⟩ := hne
        have hbm : boolMonom U (fun _ => false) = 0 := by
          unfold boolMonom
          exact Finset.prod_eq_zero he (by simp)
        rw [hbm, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ ∅) hm
    rw [hcoeff0]
    have hre : (contractNet src dst Tnorm (fun e => outerR q q + D_cut e)).re - 1 =
        (contractNet src dst Tnorm (fun e => outerR q q + D_cut e) - 1).re := by simp
    rw [hre]
    have hnb := normalized_scalar_contraction_bound src dst Tnorm q hq D_cut hδ₀ hDcut h1 hC
    rw [max_eq_right hCn1] at hnb
    exact le_trans (Complex.abs_re_le_norm _) hnb
  -- Part 3: Per-`U` bound and sum over `U.card = j`.
  have hU_bound : ∀ U : Finset E,
      |scalarNetCoeff src dst Tnorm q D_cut D_intact U| ≤
        (1 + C_n ^ 2 * δ₀) ^ Fintype.card E * (2 * C_n ^ 2 * δ₀) ^ U.card := by
    intro U
    unfold scalarNetCoeff
    have hG_le : ∀ G ∈ (Finset.univ \ U).powerset,
        ‖contractSubset src dst Tnorm q
            (fun e => if e ∈ U then ΔD e else D_cut e) (U ∪ G)‖ ≤
          (2 * C_n ^ 2 * δ₀) ^ U.card * (C_n ^ 2 * δ₀) ^ G.card := by
      intro G hG
      have hGsub : G ⊆ Finset.univ \ U := Finset.mem_powerset.mp hG
      have hdisj : Disjoint U G := Finset.disjoint_of_subset_right hGsub disjoint_sdiff_self_right
      have hb := norm_contractSubset_le_uniform src dst Tnorm q hq
        (fun e => if e ∈ U then ΔD e else D_cut e) (U ∪ G) hC
      have hunt : ∏ v ∈ Finset.univ \ touched src dst (U ∪ G), ‖allQVal (Tnorm v) q‖ = 1 :=
        Finset.prod_eq_one fun v _ => by rw [h1 v, norm_one]
      have hCpow : C_n ^ (touched src dst (U ∪ G)).card ≤ (C_n ^ 2) ^ (U.card + G.card) := by
        rw [← pow_mul, ← Finset.card_union_of_disjoint hdisj]
        exact pow_le_pow_right₀ hCn1 (card_touched_le src dst (U ∪ G))
      have hDprod : ∏ e ∈ U ∪ G, traceNormR (if e ∈ U then ΔD e else D_cut e) ≤
          (2 * δ₀) ^ U.card * δ₀ ^ G.card := by
        rw [Finset.prod_union hdisj]
        have hL : ∏ e ∈ U, traceNormR (if e ∈ U then ΔD e else D_cut e) ≤ (2 * δ₀) ^ U.card := by
          calc ∏ e ∈ U, traceNormR (if e ∈ U then ΔD e else D_cut e)
              ≤ ∏ _e ∈ U, (2 * δ₀) :=
                Finset.prod_le_prod₀ (fun _ _ => traceNormR_nonneg _) fun e he => by
                  rw [ite_eq_left he]; exact hΔD_norm e
            _ = (2 * δ₀) ^ U.card := by simp
        have hR : ∏ e ∈ G, traceNormR (if e ∈ U then ΔD e else D_cut e) ≤ δ₀ ^ G.card := by
          calc ∏ e ∈ G, traceNormR (if e ∈ U then ΔD e else D_cut e)
              ≤ ∏ _e ∈ G, δ₀ :=
                Finset.prod_le_prod₀ (fun _ _ => traceNormR_nonneg _) fun e he => by
                  have hnot : e ∉ U := (Finset.mem_sdiff.mp (hGsub he)).2
                  rw [ite_eq_right hnot]; exact hDcut e
            _ = δ₀ ^ G.card := by simp
        exact mul_le_mul hL hR (Finset.prod_nonneg fun _ _ => traceNormR_nonneg _) (by positivity)
      rw [hunt, one_mul] at hb
      calc ‖contractSubset src dst Tnorm q (fun e => if e ∈ U then ΔD e else D_cut e) (U ∪ G)‖
          ≤ C_n ^ (touched src dst (U ∪ G)).card *
              ∏ e ∈ U ∪ G, traceNormR (if e ∈ U then ΔD e else D_cut e) := hb
        _ ≤ (C_n ^ 2) ^ (U.card + G.card) * ((2 * δ₀) ^ U.card * δ₀ ^ G.card) :=
            mul_le_mul hCpow hDprod (Finset.prod_nonneg fun _ _ => traceNormR_nonneg _) (by positivity)
        _ = (2 * C_n ^ 2 * δ₀) ^ U.card * (C_n ^ 2 * δ₀) ^ G.card := by
            rw [pow_add, mul_pow, mul_pow, mul_pow, mul_pow]; ring
    calc |∑ G ∈ (Finset.univ \ U).powerset,
            (contractSubset src dst Tnorm q
              (fun e => if e ∈ U then D_intact e - D_cut e else D_cut e) (U ∪ G)).re|
        ≤ ∑ G ∈ (Finset.univ \ U).powerset,
            |(contractSubset src dst Tnorm q
              (fun e => if e ∈ U then D_intact e - D_cut e else D_cut e) (U ∪ G)).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ G ∈ (Finset.univ \ U).powerset,
            (2 * C_n ^ 2 * δ₀) ^ U.card * (C_n ^ 2 * δ₀) ^ G.card :=
          Finset.sum_le_sum fun G hG => le_trans (Complex.abs_re_le_norm _) (hG_le G hG)
      _ = (2 * C_n ^ 2 * δ₀) ^ U.card * (1 + C_n ^ 2 * δ₀) ^ (Finset.univ \ U).card := by
          rw [← Finset.mul_sum, sum_powerset_pow_card]
      _ ≤ (2 * C_n ^ 2 * δ₀) ^ U.card * (1 + C_n ^ 2 * δ₀) ^ Fintype.card E := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_right₀ (by nlinarith [sq_nonneg C_n]) (Finset.card_le_univ _)
      _ = (1 + C_n ^ 2 * δ₀) ^ Fintype.card E * (2 * C_n ^ 2 * δ₀) ^ U.card := mul_comm _ _
  refine ⟨hexp, h0_bound, fun j _ => ?_⟩
  calc ∑ U ∈ (Finset.univ : Finset (Finset E)).filter (fun U => U.card = j),
          |scalarNetCoeff src dst Tnorm q D_cut D_intact U|
      ≤ ∑ U ∈ (Finset.univ : Finset (Finset E)).filter (fun U => U.card = j),
          (1 + C_n ^ 2 * δ₀) ^ Fintype.card E * (2 * C_n ^ 2 * δ₀) ^ j := by
        refine Finset.sum_le_sum fun U hU => ?_
        rw [← (Finset.mem_filter.mp hU).2]
        exact hU_bound U
    _ = (((Finset.univ : Finset (Finset E)).filter (fun U => U.card = j)).card : ℝ) *
          ((1 + C_n ^ 2 * δ₀) ^ Fintype.card E * (2 * C_n ^ 2 * δ₀) ^ j) := by simp
    _ ≤ (Fintype.card E : ℝ) ^ j *
          ((1 + C_n ^ 2 * δ₀) ^ Fintype.card E * (2 * C_n ^ 2 * δ₀) ^ j) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_filter_card_eq_le_pow (E := E) j
    _ = (1 + C_n ^ 2 * δ₀) ^ Fintype.card E * (2 * (Fintype.card E : ℝ) * C_n ^ 2 * δ₀) ^ j := by
        rw [mul_left_comm, ← mul_pow]; congr 2; ring

private lemma mobiusCoeff_const_add {E : Type*} [DecidableEq E]
    (c : ℝ) (f : Finset E → ℝ) {T : Finset E} (hT : T ≠ ∅) :
    mobiusCoeff (fun U => c + f U) T = mobiusCoeff f T := by
  have hconst : mobiusCoeff (fun _ : Finset E => c) T = 0 := by
    let g : Finset E → ℝ := fun S => if S = ∅ then c else 0
    have hsum : ∀ R : Finset E, c = ∑ S ∈ R.powerset, g S := fun R => by
      rw [Finset.sum_eq_single (∅ : Finset E)]
      · simp [g]
      · intro S _ hS; simp [g, hS]
      · intro hm; exact absurd (Finset.empty_mem_powerset R) hm
    have h := mobius_coeff_eq (fun _ => c) g hsum T
    rw [← h]; simp [g, hT]
  unfold mobiusCoeff at hconst ⊢
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hconst, zero_add]

/-- **`log S(x)` Möbius Cluster Tail Bound (Section 6.5)**:
    Plugs `scalarNetOfCut_multilinear_expansion` (normalized by `S(false) ≥ 1/2`) directly into
    `PauliCluster.log_cluster_tail_bound`.
    With `q_param := 8 * |E| * C_n² * δ₀` and `2 * q_param < 1`:
    1. `∀ x, 0 < S x ∧ Real.log (S x) = ∑ T, d T * boolMonom T x`
    2. `∀ k : ℕ, ∑_{T : k < T.card} |d T| ≤ (2 * q_param)^(k + 1) / (1 - 2 * q_param)`. -/
theorem scalarNetOfCut_log_cluster_tail_bound {N : ℕ} {E H : Type*}
    [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
    (src dst : E → Fin N)
    (Tnorm : ∀ v : Fin N, (Inc src dst v → H) → ℂ)
    (q : H → ℝ) (hq : vecNormSqR q = 1)
    (D_cut D_intact : E → Matrix H H ℝ)
    {C_n δ₀ : ℝ} (hCn1 : 1 ≤ C_n) (hδ₀ : 0 ≤ δ₀)
    (h1 : ∀ v : Fin N, allQVal (Tnorm v) q = 1)
    (hC : ∀ v : Fin N, vecNormC (Tnorm v) ≤ C_n)
    (hDcut : ∀ e : E, traceNormR (D_cut e) ≤ δ₀)
    (hDint : ∀ e : E, traceNormR (D_intact e) ≤ δ₀)
    (hsmall : 16 * (Fintype.card E : ℝ) * C_n ^ 2 * δ₀ < 1) :
    let S := scalarNetOfCut src dst Tnorm q D_cut D_intact
    let d := mobiusCoeff (fun U => Real.log (S (fun e => decide (e ∈ U))))
    let q_param := 8 * (Fintype.card E : ℝ) * C_n ^ 2 * δ₀
    (∀ x : E → Bool, 0 < S x ∧ Real.log (S x) = ∑ T : Finset E, d T * boolMonom T x) ∧
    (∀ k : ℕ,
      ∑ T ∈ (Finset.univ : Finset (Finset E)).filter (fun T => k < T.card), |d T| ≤
        (2 * q_param) ^ (k + 1) / (1 - 2 * q_param)) := by
  intro S d q_param
  obtain ⟨hexp, h0_bound, hj_bound⟩ :=
    scalarNetOfCut_multilinear_expansion src dst Tnorm q hq D_cut D_intact hCn1 hδ₀ h1 hC hDcut hDint
  set S₀ := scalarNetCoeff src dst Tnorm q D_cut D_intact ∅
  have hpow_le : (1 + C_n ^ 2 * δ₀) ^ Fintype.card E - 1 ≤ 1 / 2 := by
    have hmu : (Fintype.card E : ℝ) * (C_n ^ 2 * δ₀) ≤ 1 / 2 := by nlinarith [sq_nonneg C_n]
    have h2 := one_add_pow_sub_one_le (mul_nonneg (sq_nonneg C_n) hδ₀) hmu
    linarith
  have hpow_le2 : (1 + C_n ^ 2 * δ₀) ^ Fintype.card E ≤ 2 := by linarith
  have hS₀_ge : 1 / 2 ≤ S₀ := by linarith [(abs_le.mp (le_trans h0_bound hpow_le)).1]
  have hS₀_pos : 0 < S₀ := by linarith
  have hS₀_inv : S₀⁻¹ ≤ 2 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hS₀_ge
    simpa using h
  let S_tilde : (E → Bool) → ℝ := fun x => S x / S₀
  let b : Finset E → ℝ := fun U => scalarNetCoeff src dst Tnorm q D_cut D_intact U / S₀
  have hS_tilde_eq : ∀ x : E → Bool,
      S_tilde x = 1 + ∑ U ∈ (Finset.univ : Finset (Finset E)).erase ∅, b U * boolMonom U x := by
    intro x
    dsimp only [S_tilde, S, b]
    rw [hexp x, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset E)), boolMonom_empty,
      mul_one, add_div, div_self hS₀_pos.ne', Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun U _ => by ring
  have hb_bound : ∀ j : ℕ, 1 ≤ j →
      ∑ U ∈ (Finset.univ : Finset (Finset E)).filter (fun U => U.card = j), |b U| ≤ q_param ^ j := by
    intro j hj
    have hsum_eq : ∑ U ∈ (Finset.univ : Finset (Finset E)).filter (fun U => U.card = j), |b U| =
        S₀⁻¹ * ∑ U ∈ (Finset.univ : Finset (Finset E)).filter (fun U => U.card = j),
          |scalarNetCoeff src dst Tnorm q D_cut D_intact U| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      dsimp only [b]
      rw [abs_div, abs_of_pos hS₀_pos, div_eq_inv_mul]
    rw [hsum_eq]
    have h4pow : (4 : ℝ) ≤ 4 ^ j := by
      calc (4 : ℝ) = 4 ^ 1 := (pow_one 4).symm
        _ ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) hj
    calc S₀⁻¹ * ∑ U ∈ (Finset.univ : Finset (Finset E)).filter (fun U => U.card = j),
            |scalarNetCoeff src dst Tnorm q D_cut D_intact U|
        ≤ 2 * ((1 + C_n ^ 2 * δ₀) ^ Fintype.card E *
            (2 * (Fintype.card E : ℝ) * C_n ^ 2 * δ₀) ^ j) :=
          mul_le_mul hS₀_inv (hj_bound j hj) (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
      _ ≤ 2 * (2 * (2 * (Fintype.card E : ℝ) * C_n ^ 2 * δ₀) ^ j) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul_of_nonneg_right hpow_le2 (by positivity)
      _ = 4 * (2 * (Fintype.card E : ℝ) * C_n ^ 2 * δ₀) ^ j := by ring
      _ ≤ 4 ^ j * (2 * (Fintype.card E : ℝ) * C_n ^ 2 * δ₀) ^ j :=
          mul_le_mul_of_nonneg_right h4pow (by positivity)
      _ = q_param ^ j := by rw [← mul_pow]; congr 1; dsimp only [q_param]; ring
  have hq0 : 0 ≤ q_param := by positivity
  have hq_lt : 2 * q_param < 1 := by dsimp only [q_param]; linarith
  obtain ⟨hpos_tilde, htail_tilde⟩ :=
    log_cluster_tail_bound S_tilde b hq0 hq_lt hS_tilde_eq hb_bound
  have hS_pos : ∀ x : E → Bool, 0 < S x := fun x => by
    have h := (hpos_tilde x).1
    dsimp only [S_tilde] at h
    exact (div_pos_iff_of_pos_right hS₀_pos).mp h
  have hlog_shift : ∀ x : E → Bool, Real.log (S x) = Real.log S₀ + Real.log (S_tilde x) := fun x => by
    have hmul : S x = S₀ * S_tilde x := by dsimp only [S_tilde]; field_simp [hS₀_pos.ne']
    rw [hmul, Real.log_mul hS₀_pos.ne' (hpos_tilde x).1.ne']
  have hd_eq_tilde : ∀ T : Finset E, T ≠ ∅ →
      d T = mobiusCoeff (fun U => Real.log (S_tilde (fun e => decide (e ∈ U)))) T := by
    intro T hT
    dsimp only [d]
    have hfun : (fun U : Finset E => Real.log (S (fun e => decide (e ∈ U)))) =
        fun U => Real.log S₀ + Real.log (S_tilde (fun e => decide (e ∈ U))) :=
      funext fun U => hlog_shift _
    rw [hfun]
    exact mobiusCoeff_const_add (Real.log S₀) _ hT
  refine ⟨fun x => ⟨hS_pos x, ?_⟩, fun k => ?_⟩
  · -- Exact Möbius representation of `Real.log (S x)`.
    let R : Finset E := Finset.univ.filter fun e => x e = true
    have hxR : x = fun e => decide (e ∈ R) := by
      funext e; simp [R]
    conv_lhs => rw [hxR]
    rw [mobius_inversion (fun U => Real.log (S (fun e => decide (e ∈ U)))) R]
    symm
    rw [hxR]
    simp_rw [boolMonom_indicator, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext T; simp [Finset.mem_powerset]
  · have hcongr : ∑ T ∈ (Finset.univ : Finset (Finset E)).filter (fun T => k < T.card), |d T| =
        ∑ T ∈ (Finset.univ : Finset (Finset E)).filter (fun T => k < T.card),
          |mobiusCoeff (fun U => Real.log (S_tilde (fun e => decide (e ∈ U)))) T| := by
      refine Finset.sum_congr rfl fun T hT => ?_
      have hcard : k < T.card := (Finset.mem_filter.mp hT).2
      have hne : T ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
      rw [hd_eq_tilde T hne]
    rw [hcongr]
    exact htail_tilde k

/-- **Energy-Shift Cluster Tail Bound (Section 6.5)**:
    If `z₀(x) = a₀ + ∑_e a_e x_e + (log S_B(x) - log S_{2B}(x)) / B` with `0 < B`, and `S_B, S_{2B}`
    have `log`-Möbius tail bounds `tail_B, tail_2B` above size `k ≥ 1`, then:
    `∑_{|T| > k} |mobiusCoeff z₀ T| ≤ (tail_B + tail_2B) / B`. -/
theorem energyShift_cluster_tail_bound {E : Type*} [Fintype E] [DecidableEq E]
    (z₀ S_B S_2B : (E → Bool) → ℝ) (a₀ : ℝ) (a_e : E → ℝ) {B tail_B tail_2B : ℝ} (hB : 0 < B)
    (hz₀ : ∀ x : E → Bool,
      z₀ x = a₀ + (∑ e : E, a_e e * (if x e then (1 : ℝ) else 0)) +
        (Real.log (S_B x) - Real.log (S_2B x)) / B)
    {k : ℕ} (hk : 1 ≤ k)
    (hB_tail : ∑ T ∈ (Finset.univ : Finset (Finset E)).filter (fun T => k < T.card),
      |mobiusCoeff (fun U => Real.log (S_B (fun e => decide (e ∈ U)))) T| ≤ tail_B)
    (h2B_tail : ∑ T ∈ (Finset.univ : Finset (Finset E)).filter (fun T => k < T.card),
      |mobiusCoeff (fun U => Real.log (S_2B (fun e => decide (e ∈ U)))) T| ≤ tail_2B) :
    ∑ T ∈ (Finset.univ : Finset (Finset E)).filter (fun T => k < T.card),
      |mobiusCoeff (fun U => z₀ (fun e => decide (e ∈ U))) T| ≤ (tail_B + tail_2B) / B := by
  let z_lin : Finset E → ℝ := fun R => a₀ + ∑ e : E, a_e e * (if e ∈ R then (1 : ℝ) else 0)
  have hlin_zero : ∀ T : Finset E, 2 ≤ T.card → mobiusCoeff z_lin T = 0 := by
    intro T hT2
    let c_lin : Finset E → ℝ := fun S =>
      if S = ∅ then a₀
      else if h : S.card = 1 then a_e (Finset.card_eq_one.mp h).choose else 0
    have hsum_lin : ∀ R : Finset E, z_lin R = ∑ S ∈ R.powerset, c_lin S := by
      intro R
      dsimp only [z_lin]
      have hpart : R.powerset =
          {∅} ∪ (R.powerset.filter fun S => S.card = 1) ∪
            (R.powerset.filter fun S => 2 ≤ S.card) := by
        ext S
        simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
        constructor
        · intro hSR
          by_cases h0 : S.card = 0
          · exact Or.inl (Or.inl (Finset.card_eq_zero.mp h0))
          · by_cases h1 : S.card = 1
            · exact Or.inl (Or.inr ⟨hSR, h1⟩)
            · exact Or.inr ⟨hSR, by omega⟩
        · rintro ((rfl | ⟨hSR, _⟩) | ⟨hSR, _⟩)
          · exact Finset.empty_subset R
          · exact hSR
          · exact hSR
      have hd1 : Disjoint ({∅} : Finset (Finset E)) (R.powerset.filter fun S => S.card = 1) := by
        rw [Finset.disjoint_left]; intro S h1 h2
        rw [Finset.mem_singleton] at h1; subst h1
        have := (Finset.mem_filter.mp h2).2; simp at this
      have hd2 : Disjoint ({∅} ∪ R.powerset.filter fun S => S.card = 1)
          (R.powerset.filter fun S => 2 ≤ S.card) := by
        rw [Finset.disjoint_left]; intro S h1 h2
        have hc2 := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h0 | h1'
        · rw [Finset.mem_singleton] at h0; subst h0; simp at hc2
        · have := (Finset.mem_filter.mp h1').2; omega
      conv_rhs => rw [hpart]
      rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
      have h0 : c_lin ∅ = a₀ := by simp [c_lin]
      have h2 : ∑ S ∈ R.powerset.filter (fun S => 2 ≤ S.card), c_lin S = 0 := by
        refine Finset.sum_eq_zero fun S hS => ?_
        have hc2 := (Finset.mem_filter.mp hS).2
        have hne0 : S ≠ ∅ := by intro h; subst h; simp at hc2
        have hne1 : S.card ≠ 1 := by omega
        simp [c_lin, hne0, hne1]
      have h1 : ∑ S ∈ R.powerset.filter (fun S => S.card = 1), c_lin S =
          ∑ e : E, a_e e * (if e ∈ R then (1 : ℝ) else 0) := by
        have hbij : R.powerset.filter (fun S => S.card = 1) = R.image (fun e => ({e} : Finset E)) := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, Finset.card_eq_one]
          constructor
          · rintro ⟨hSR, ⟨e, rfl⟩⟩; exact ⟨e, hSR (Finset.mem_singleton_self e), rfl⟩
          · rintro ⟨e, heR, rfl⟩; exact ⟨Finset.singleton_subset_iff.mpr heR, ⟨e, rfl⟩⟩
        rw [hbij, Finset.sum_image (fun e₁ _ e₂ _ h => Finset.singleton_injective h)]
        have hrhs : ∑ e : E, a_e e * (if e ∈ R then (1 : ℝ) else 0) = ∑ e ∈ R, a_e e := by
          simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext e; simp
        rw [hrhs]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hne : ({e} : Finset E) ≠ ∅ := Finset.singleton_ne_empty e
        have hc1 : ({e} : Finset E).card = 1 := Finset.card_singleton e
        simp only [c_lin, hne, ↓reduceIte, hc1, ↓reduceDIte]
        have hch := (Finset.card_eq_one.mp hc1).choose_spec
        have heq : (Finset.card_eq_one.mp hc1).choose = e :=
          Finset.singleton_injective hch.symm
        rw [heq]
      rw [h0, h1, h2, add_zero]
    have h := mobius_coeff_eq z_lin c_lin hsum_lin T
    rw [← h]
    have hne0 : T ≠ ∅ := by intro h0; subst h0; simp at hT2
    have hne1 : T.card ≠ 1 := by omega
    simp [c_lin, hne0, hne1]
  have hcoeff_eq : ∀ T : Finset E, k < T.card →
      mobiusCoeff (fun U => z₀ (fun e => decide (e ∈ U))) T =
        (mobiusCoeff (fun U => Real.log (S_B (fun e => decide (e ∈ U)))) T -
         mobiusCoeff (fun U => Real.log (S_2B (fun e => decide (e ∈ U)))) T) / B := by
    intro T hTk
    have hT2 : 2 ≤ T.card := by omega
    have hfun : (fun U : Finset E => z₀ (fun e => decide (e ∈ U))) =
        fun U => z_lin U + (Real.log (S_B (fun e => decide (e ∈ U))) -
          Real.log (S_2B (fun e => decide (e ∈ U)))) / B := by
      funext U; rw [hz₀]; simp [z_lin]
    rw [hfun]
    unfold mobiusCoeff
    have hsplit : ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) *
          (z_lin U + (Real.log (S_B (fun e => decide (e ∈ U))) -
            Real.log (S_2B (fun e => decide (e ∈ U)))) / B) =
        (∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * z_lin U) +
        ((∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) *
            Real.log (S_B (fun e => decide (e ∈ U)))) -
         (∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) *
            Real.log (S_2B (fun e => decide (e ∈ U))))) / B := by
      rw [sub_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun U _ => by ring
    rw [hsplit]
    have hlin0 : ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * z_lin U = 0 := hlin_zero T hT2
    rw [hlin0, zero_add]
  calc ∑ T ∈ (Finset.univ : Finset (Finset E)).filter (fun T => k < T.card),
          |mobiusCoeff (fun U => z₀ (fun e => decide (e ∈ U))) T|
      ≤ ∑ T ∈ (Finset.univ : Finset (Finset E)).filter (fun T => k < T.card),
          (|mobiusCoeff (fun U => Real.log (S_B (fun e => decide (e ∈ U)))) T| +
           |mobiusCoeff (fun U => Real.log (S_2B (fun e => decide (e ∈ U)))) T|) / B := by
        refine Finset.sum_le_sum fun T hT => ?_
        rw [hcoeff_eq T (Finset.mem_filter.mp hT).2, abs_div, abs_of_pos hB]
        exact div_le_div_of_nonneg_right (abs_sub _ _) hB.le
    _ = ((∑ T ∈ (Finset.univ : Finset (Finset E)).filter (fun T => k < T.card),
            |mobiusCoeff (fun U => Real.log (S_B (fun e => decide (e ∈ U)))) T|) +
         (∑ T ∈ (Finset.univ : Finset (Finset E)).filter (fun T => k < T.card),
            |mobiusCoeff (fun U => Real.log (S_2B (fun e => decide (e ∈ U)))) T|)) / B := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ (tail_B + tail_2B) / B := div_le_div_of_nonneg_right (add_le_add hB_tail h2B_tail) hB.le

private lemma abs_log_sub_log_le {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / m := by
  have ha_pos : 0 < a := lt_of_lt_of_le hm ha
  have hb_pos : 0 < b := lt_of_lt_of_le hm hb
  rw [abs_le]
  constructor
  · have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
    rw [Real.log_div hb_pos.ne' ha_pos.ne'] at h1
    have h2 : b / a - 1 = (b - a) / a := by field_simp [ha_pos.ne']
    have h3 : (b - a) / a ≤ |a - b| / m := by
      calc (b - a) / a ≤ |b - a| / a := div_le_div_of_nonneg_right (le_abs_self _) ha_pos.le
        _ = |a - b| / a := by rw [abs_sub_comm]
        _ ≤ |a - b| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm ha
    linarith
  · have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
    rw [Real.log_div ha_pos.ne' hb_pos.ne'] at h1
    have h2 : a / b - 1 = (a - b) / b := by field_simp [hb_pos.ne']
    have h3 : (a - b) / b ≤ |a - b| / m := by
      calc (a - b) / b ≤ |a - b| / b := div_le_div_of_nonneg_right (le_abs_self _) hb_pos.le
        _ ≤ |a - b| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm hb
    linarith

/-- **Uniform Limit-Transfer Lemma for `log S` Möbius Tail Bounds (Section 6.5)**:
    If `S : (E → Bool) → ℝ` is positive and uniformly approximable to arbitrary accuracy `ε > 0`
    by functions `S'` obeying a uniform Möbius tail bound `B_tail`, then `S` obeys `B_tail`. -/
theorem log_cluster_tail_bound_of_approx {E : Type*} [Fintype E] [DecidableEq E]
    (S : (E → Bool) → ℝ) (hS_pos : ∀ x : E → Bool, 0 < S x)
    (k : ℕ) {B_tail : ℝ}
    (happrox : ∀ ε > 0, ∃ S' : (E → Bool) → ℝ,
      (∀ x : E → Bool, |S x - S' x| < ε) ∧
      (∀ x : E → Bool, 0 < S' x) ∧
      ∑ T ∈ (Finset.univ : Finset (Finset E)).filter (fun T => k < T.card),
        |mobiusCoeff (fun U => Real.log (S' (fun e => decide (e ∈ U)))) T| ≤ B_tail) :
    ∑ T ∈ (Finset.univ : Finset (Finset E)).filter (fun T => k < T.card),
      |mobiusCoeff (fun U => Real.log (S (fun e => decide (e ∈ U)))) T| ≤ B_tail := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hne : (Finset.univ : Finset (E → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨x₀, _, hx₀_min⟩ := Finset.exists_min_image Finset.univ S hne
  set m := S x₀
  have hm_pos : 0 < m := hS_pos x₀
  set C : ℝ := (2 ^ Fintype.card E : ℝ) * (2 ^ Fintype.card E : ℝ) * (2 / m)
  have hC_pos : 0 < C := by positivity
  set ε := min (m / 2) (δ / C)
  have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hδ hC_pos)
  obtain ⟨S', hclose, _, hS'_tail⟩ := happrox ε hε_pos
  have hS'_ge : ∀ x : E → Bool, m / 2 ≤ S' x := fun x => by
    have h1 := hx₀_min x (Finset.mem_univ x)
    have h2 := (abs_lt.mp (hclose x)).2
    have h3 : ε ≤ m / 2 := min_le_left _ _
    linarith
  have hlog_close : ∀ x : E → Bool, |Real.log (S x) - Real.log (S' x)| ≤ (2 / m) * ε := fun x => by
    have h1 := abs_log_sub_log_le (a := S x) (b := S' x) (m := m / 2)
      (by linarith) (by linarith [hx₀_min x (Finset.mem_univ x)]) (hS'_ge x)
    have h2 : |S x - S' x| / (m / 2) = (2 / m) * |S x - S' x| := by field_simp [hm_pos.ne']
    rw [h2] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left (hclose x).le (by positivity))
  have hmob_close : ∀ T : Finset E,
      |mobiusCoeff (fun U => Real.log (S (fun e => decide (e ∈ U)))) T -
       mobiusCoeff (fun U => Real.log (S' (fun e => decide (e ∈ U)))) T| ≤
        (2 ^ Fintype.card E : ℝ) * ((2 / m) * ε) := by
    intro T
    unfold mobiusCoeff
    rw [← Finset.sum_sub_distrib]
    calc |∑ U ∈ T.powerset, ((-1 : ℝ) ^ (T.card - U.card) * Real.log (S (fun e => decide (e ∈ U))) -
            (-1 : ℝ) ^ (T.card - U.card) * Real.log (S' (fun e => decide (e ∈ U))))|
        ≤ ∑ U ∈ T.powerset, |(-1 : ℝ) ^ (T.card - U.card) *
            (Real.log (S (fun e => decide (e ∈ U))) - Real.log (S' (fun e => decide (e ∈ U))))| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun U _ => ?_)
          rw [mul_sub]
      _ ≤ ∑ _U ∈ T.powerset, ((2 / m) * ε) := by
          refine Finset.sum_le_sum fun U _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hlog_close _
      _ = (2 ^ T.card : ℝ) * ((2 / m) * ε) := by
          rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; rfl
      _ ≤ (2 ^ Fintype.card E : ℝ) * ((2 / m) * ε) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_pow_right₀ (by norm_num) (Finset.card_le_univ T)
  have hsum_diff : ∑ T ∈ (Finset.univ : Finset (Finset E)).filter (fun T => k < T.card),
        |mobiusCoeff (fun U => Real.log (S (fun e => decide (e ∈ U)))) T| ≤
      (∑ T ∈ (Finset.univ : Finset (Finset E)).filter (fun T => k < T.card),
        |mobiusCoeff (fun U => Real.log (S' (fun e => decide (e ∈ U)))) T|) +
      C * ε := by
    have h1 : ∑ T ∈ (Finset.univ : Finset (Finset E)).filter (fun T => k < T.card),
          |mobiusCoeff (fun U => Real.log (S (fun e => decide (e ∈ U)))) T| ≤
        ∑ T ∈ (Finset.univ : Finset (Finset E)).filter (fun T => k < T.card),
          (|mobiusCoeff (fun U => Real.log (S' (fun e => decide (e ∈ U)))) T| +
            (2 ^ Fintype.card E : ℝ) * ((2 / m) * ε)) := by
      refine Finset.sum_le_sum fun T _ => ?_
      have htri := abs_add_le
        (mobiusCoeff (fun U => Real.log (S (fun e => decide (e ∈ U)))) T -
         mobiusCoeff (fun U => Real.log (S' (fun e => decide (e ∈ U)))) T)
        (mobiusCoeff (fun U => Real.log (S' (fun e => decide (e ∈ U)))) T)
      rw [sub_add_cancel] at htri
      linarith [hmob_close T]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    have hcard : (((Finset.univ : Finset (Finset E)).filter (fun T => k < T.card)).card : ℝ) ≤
        (2 ^ Fintype.card E : ℝ) := by
      have hle : ((Finset.univ : Finset (Finset E)).filter (fun T => k < T.card)).card ≤
          (Finset.univ : Finset (Finset E)).card := Finset.card_le_univ _
      have h2 : (Finset.univ : Finset (Finset E)).card = 2 ^ Fintype.card E := by simp
      rw [h2] at hle
      exact_mod_cast hle
    have hprod : (((Finset.univ : Finset (Finset E)).filter (fun T => k < T.card)).card : ℝ) *
          ((2 ^ Fintype.card E : ℝ) * ((2 / m) * ε)) ≤ C * ε := by
      calc _ ≤ (2 ^ Fintype.card E : ℝ) * ((2 ^ Fintype.card E : ℝ) * ((2 / m) * ε)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = C * ε := by dsimp only [C]; ring
    linarith
  have hCε : C * ε ≤ δ := by
    have hle : ε ≤ δ / C := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle hC_pos.le
    rwa [mul_div_cancel₀ _ hC_pos.ne'] at hmul
  linarith

end
end QMC.DiamondWires.NetworkContraction
