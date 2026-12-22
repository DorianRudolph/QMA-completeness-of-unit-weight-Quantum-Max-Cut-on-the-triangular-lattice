import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic
import QMC.DiamondWires.OpenChainCert
import QMC.DiamondWires.StarJoining
import QMC.DiamondWires.TransferParity
import QMC.DiamondWires.WireTrotter
import QMC.DiamondWires.NetworkContraction
import QMC.DiamondWires.PauliCluster
import QMC.DiamondWires.DWCompEval
import QMC.DiamondWires.DWEvalPure
import QMC.DiamondWires.DWEvalSpec

/-!
# Section 6 Core: Combining the Wire Interactions (Sections 6.1–6.5)

Formalizes Sections 6.1–6.5 of the paper unconditionally (parameterized only by the
single-wire pair coupling interface `PairCouplingHyp` supplied by `SingleWire.lean`):

1. **Section 1 — `SU(2)`, Half-Turn Commutation, 2-Qubit Schur & Spectral Helpers**:
   - Total spin operators `wireStarTotSpin`, `actTotSpin`, `actTotSpinSq`, unitary complex exponential
     `hermExpI`, proof that `SU(2)` equivariance implies `starHalfTurn` commutation, 2-qubit
     traceless `SU(2)` Schur lemma (`twoQubit_su2_traceless_eq_smul_spinDot`), unique-eigenvector
     singlet lemma, reverse `kronSum` low-cluster extraction, and elementary low-energy mean bound.
2. **Section 2 — Local Star Coordinate Change `U_star` & `localStarPauli` (Section 6.1)**:
   - Rotation-equivariant unitary `localStarUnitary I a` on `WireTrotter.StarIdx I a` (`0 ≤ |I| ≤ 3`)
     built from the inner Uhlmann doublet map and the outer `StarJoining.starCutNet` collar unitary.
   - Conjugated local Pauli operators `localStarPauli I a γ`, exact half-turn sign law
     (`gpVec_localStarPauli_halfTurn`), and isolated-star ground-projector conjugation.
3. **Section 3 — Local Contraction Bounds & Wire Remainder Decomposition (Section 6.1)**:
   - Property 1: uniform Euclidean norm bound on normalized `gpVec` and `gpVec2` via doubled stars
     (`StarNetwork 2 0 d`) + `StarJoining.starNetwork_low_energies_near_offset`.
   - Property 2: `allQVal` estimates (`2 + O(ε_loc)`, exact `0` for `γ ≠ 0`, `2 + O(ε_loc)` for
     2-copy) via star-with-`freeCapPiece` contraction + `normTransferMat_dominant_even_bounds`.
   - Intact & cut wire remainder trace-norm bounds and odd-part trace-norm bounds for all three
     axes via `SO(3)` rotation + `normTransferMat_odd_trace_identity` + `common_odd_decay_rate_ge_uncond`.
4. **Section 4 — Universal Filter Approximation, Uniform Gap `g_net`, & `pairSegs` Bridge (Section 6.2)**:
   - Conjugated `coordActHam` with 1-copy/2-copy Trotter contraction limits for arbitrary max-degree-3
     graphs and for `pairSegs m d1 d2 halfLen`.
   - Universal constant spectral gap `g_net > 0` (obtained at `t = L`, independent of `N`, `L`, `x`,
     and `B/L`), parameter choices (`C_pow_sec6`, `K_ξ`, `k_cut_sec6`, `g_inv_sec6`), and filter
     approximation at `t ∈ {B/2, B, 2 B}`.
5. **Section 5 — Isolated Pair Readout, Multi-Wire Comparison & Additivity (Sections 6.3–6.4)**:
   - `PairCouplingHyp` interface, high-energy partial-trace bound, isolated pair `K` readout
     (`isolated_pair_K_bound`), multi-wire Heisenberg approximation (`multiwire_heisenberg_approx`),
     and ground-energy additivity (`lem:wire` Step 1).
6. **Section 6 — Möbius Shift Truncation, Disconnected Cancellation, Means & `CompSpectralSpec` (Section 6.5)**:
   - `log S` cluster tail bound (`scalarNetOfCut_log_cluster_tail_bound`, `log_cluster_tail_bound_of_approx`,
     `energyShift_cluster_tail_bound`), exact disconnected cancellation (`mobius_coeff_disconnected_zero`),
     `CompSpectralSpec` for pairs, isolated stars, and connected Möbius subsets, low-energy mean
     approximation, `+(M : ℝ) / 4` diamond-shift restoration, and `enumConnectedSubsets` linear bound.

- ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace QMC.DiamondWires.Section6Core

open Matrix BigOperators Finset Filter Topology
open scoped Matrix Kronecker
open QMC.Spin QMC.Reduction QMC.Preconditions.BDL QMC.QMA.SpectralApprox
open QMC.DiamondWires QMC.DiamondWires.OpenChainGap QMC.DiamondWires.OpenChainCert
open QMC.DiamondWires.TransferBuffer QMC.DiamondWires.LoopExpansion
open QMC.DiamondWires.StarJoining QMC.DiamondWires.TransferParity
open QMC.DiamondWires.PauliCluster QMC.DiamondWires.NetworkContraction
open QMC.DiamondWires.WireTrotter
open QMC.DiamondWires.DWCompEval QMC.DiamondWires.DWEvalPure QMC.DiamondWires.DWEvalSpec

noncomputable section

/-! ## Section 1: `SU(2)`, Half-Turn Commutation, 2-Qubit Schur & Spectral Helpers -/

section SpinAndSpectralHelpers

/-- Spin-1 component operator `S_1^α` on `Fin 3` (`0 = X, 1 = Y, 2 = Z`). -/
def spin1Comp : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ
  | ⟨0, _⟩ => spin1X
  | ⟨1, _⟩ => spin1Y
  | ⟨2, _⟩ => spin1Z

lemma spin1Comp_isHermitian (α : Fin 3) : (spin1Comp α).IsHermitian := by
  fin_cases α
  · exact spin1X_isHermitian
  · exact spin1Y_isHermitian
  · exact spin1Z_isHermitian

private lemma sqrt2_sq_C : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

lemma spin1HalfTurn_eq_one_sub_two_sq (α : Fin 3) :
    spin1HalfTurn α = 1 - (2 : ℂ) • (spin1Comp α * spin1Comp α) := by
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq, sqrt2_sq_C]
  fin_cases α <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [spin1HalfTurn, spin1RotX, spin1Comp, spin1X, spin1Y, spin1Z, hsq2] <;>
      ring_nf <;> simp [sqrt2_sq_C, Complex.I_sq]); norm_num

lemma cellSpinComp_eq_kron (α : Fin 3) :
    cellSpinComp α =
      spinHalfComp α ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (spin1Comp α ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ spinHalfComp α) := by
  have h2_inv : (2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hne]; exact sqrt2_sq_C
  have hhalf_x : ((2 : ℂ)⁻¹) • (spinHalfSp + spinHalfSm) = spinHalfX := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [spinHalfSp, spinHalfSm, spinHalfX]
  have hhalf_y : (-Complex.I * (2 : ℂ)⁻¹) • (spinHalfSp - spinHalfSm) = spinHalfY := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [spinHalfSp, spinHalfSm, spinHalfY]
  have h1_x : ((2 : ℂ)⁻¹) • (spin1Sp + spin1Sm) = spin1X := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [spin1Sp, spin1Sm, spin1X, h2_inv]
  have h1_y : (-Complex.I * (2 : ℂ)⁻¹) • (spin1Sp - spin1Sm) = spin1Y := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [spin1Sp, spin1Sm, spin1Y] <;> ring_nf <;> rw [← h2_inv] <;> ring
  fin_cases α
  · simp only [cellSpinComp, cellSx, cellSp, cellSm, spinHalfComp, spin1Comp]
    rw [← hhalf_x, ← h1_x]
    ext ⟨a, d, b⟩ ⟨a', d', b'⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]; ring
  · simp only [cellSpinComp, cellSy, cellSp, cellSm, spinHalfComp, spin1Comp]
    rw [← hhalf_y, ← h1_y]
    ext ⟨a, d, b⟩ ⟨a', d', b'⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]; ring
  · simp only [cellSpinComp, cellSz, spinHalfComp, spin1Comp]

/-- Unitary exponential `exp(i θ A) = cos(θ A) + i sin(θ A)` for any Hermitian matrix `A`. -/
def hermExpI {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (θ : ℝ) : Matrix ι ι ℂ :=
  hermFunGen hA (fun x => Real.cos (θ * x)) +
    Complex.I • hermFunGen hA (fun x => Real.sin (θ * x))

lemma hermExpI_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (heq : A = B) (θ : ℝ) :
    hermExpI hA θ = hermExpI hB θ := by
  subst heq; rfl

lemma hermExpI_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (θ : ℝ) (hcomm : B * A = A * B) :
    B * hermExpI hA θ = hermExpI hA θ * B := by
  unfold hermExpI
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    hermFunGen_commute hA _ hcomm, hermFunGen_commute hA _ hcomm]

lemma hermExpI_kronSum {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {A : Matrix ι₁ ι₁ ℂ} {B : Matrix ι₂ ι₂ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (θ : ℝ) :
    hermExpI (kronSum_isHermitian hA hB) θ = hermExpI hA θ ⊗ₖ hermExpI hB θ := by
  unfold hermExpI
  rw [hermFunGen_kronSum_diag hA hB, hermFunGen_kronSum_diag hA hB]
  set U₁ : Matrix ι₁ ι₁ ℂ := hA.eigenvectorUnitary.1
  set U₂ : Matrix ι₂ ι₂ ℂ := hB.eigenvectorUnitary.1
  have hVh : (U₁ ⊗ₖ U₂)ᴴ = U₁ᴴ ⊗ₖ U₂ᴴ := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [conjTranspose_apply, Matrix.kroneckerMap_apply]
  have hL : ((U₁ ⊗ₖ U₂) *
        Matrix.diagonal (fun p : ι₁ × ι₂ => ((Real.cos (θ * (hA.eigenvalues p.1 + hB.eigenvalues p.2)) : ℝ) : ℂ)) *
        (U₁ ⊗ₖ U₂)ᴴ) +
      Complex.I • ((U₁ ⊗ₖ U₂) *
        Matrix.diagonal (fun p : ι₁ × ι₂ => ((Real.sin (θ * (hA.eigenvalues p.1 + hB.eigenvalues p.2)) : ℝ) : ℂ)) *
        (U₁ ⊗ₖ U₂)ᴴ) =
      (U₁ ⊗ₖ U₂) *
        (Matrix.diagonal (fun p : ι₁ × ι₂ => ((Real.cos (θ * (hA.eigenvalues p.1 + hB.eigenvalues p.2)) : ℝ) : ℂ)) +
         Complex.I • Matrix.diagonal (fun p : ι₁ × ι₂ => ((Real.sin (θ * (hA.eigenvalues p.1 + hB.eigenvalues p.2)) : ℝ) : ℂ))) *
        (U₁ ⊗ₖ U₂)ᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hR : (hermFunGen hA (fun x => Real.cos (θ * x)) +
        Complex.I • hermFunGen hA (fun x => Real.sin (θ * x))) ⊗ₖ
      (hermFunGen hB (fun x => Real.cos (θ * x)) +
        Complex.I • hermFunGen hB (fun x => Real.sin (θ * x))) =
      (U₁ ⊗ₖ U₂) *
        (Matrix.diagonal (fun i => ((Real.cos (θ * hA.eigenvalues i) : ℝ) : ℂ) +
            Complex.I * ((Real.sin (θ * hA.eigenvalues i) : ℝ) : ℂ)) ⊗ₖ
         Matrix.diagonal (fun j => ((Real.cos (θ * hB.eigenvalues j) : ℝ) : ℂ) +
            Complex.I * ((Real.sin (θ * hB.eigenvalues j) : ℝ) : ℂ))) *
        (U₁ ⊗ₖ U₂)ᴴ := by
    have hA_eq : hermFunGen hA (fun x => Real.cos (θ * x)) +
          Complex.I • hermFunGen hA (fun x => Real.sin (θ * x)) =
        U₁ * Matrix.diagonal (fun i => ((Real.cos (θ * hA.eigenvalues i) : ℝ) : ℂ) +
          Complex.I * ((Real.sin (θ * hA.eigenvalues i) : ℝ) : ℂ)) * U₁ᴴ := by
      unfold hermFunGen
      have h1 : U₁ * Matrix.diagonal (fun i => ((Real.cos (θ * hA.eigenvalues i) : ℝ) : ℂ)) * U₁ᴴ +
          Complex.I • (U₁ * Matrix.diagonal (fun i => ((Real.sin (θ * hA.eigenvalues i) : ℝ) : ℂ)) * U₁ᴴ) =
          U₁ * (Matrix.diagonal (fun i => ((Real.cos (θ * hA.eigenvalues i) : ℝ) : ℂ)) +
            Complex.I • Matrix.diagonal (fun i => ((Real.sin (θ * hA.eigenvalues i) : ℝ) : ℂ))) * U₁ᴴ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [h1]; congr 2; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    have hB_eq : hermFunGen hB (fun x => Real.cos (θ * x)) +
          Complex.I • hermFunGen hB (fun x => Real.sin (θ * x)) =
        U₂ * Matrix.diagonal (fun j => ((Real.cos (θ * hB.eigenvalues j) : ℝ) : ℂ) +
          Complex.I * ((Real.sin (θ * hB.eigenvalues j) : ℝ) : ℂ)) * U₂ᴴ := by
      unfold hermFunGen
      have h1 : U₂ * Matrix.diagonal (fun j => ((Real.cos (θ * hB.eigenvalues j) : ℝ) : ℂ)) * U₂ᴴ +
          Complex.I • (U₂ * Matrix.diagonal (fun j => ((Real.sin (θ * hB.eigenvalues j) : ℝ) : ℂ)) * U₂ᴴ) =
          U₂ * (Matrix.diagonal (fun j => ((Real.cos (θ * hB.eigenvalues j) : ℝ) : ℂ)) +
            Complex.I • Matrix.diagonal (fun j => ((Real.sin (θ * hB.eigenvalues j) : ℝ) : ℂ))) * U₂ᴴ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [h1]; congr 2; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hA_eq, hB_eq, hVh, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  rw [hL, hR]
  congr 2
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.kroneckerMap_apply,
    Prod.mk.injEq, smul_eq_mul]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂
  · subst h1; subst h2
    simp only [and_self, ↓reduceIte, mul_add, Real.cos_add, Real.sin_add]
    push_cast
    ring_nf; simp [Complex.I_sq]; ring
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

lemma hermExpI_spinHalfComp_pi (α : Fin 3) :
    hermExpI (spinHalfComp_isHermitian α) Real.pi = Complex.I • ((2 : ℂ) • spinHalfComp α) := by
  have hsq : spinHalfComp α * spinHalfComp α = ((4 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    fin_cases α <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [spinHalfComp, spinHalfX, spinHalfY, spinHalfZ, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring_nf <;> simp [Complex.I_sq] <;> norm_num)
  have heig : ∀ i : Fin 2, (spinHalfComp_isHermitian α).eigenvalues i = 1 / 2 ∨
      (spinHalfComp_isHermitian α).eigenvalues i = -(1 / 2) := fun i => by
    set hA := spinHalfComp_isHermitian α
    have h1 : hermFunGen hA (fun x => x * x) = ((4 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hid : (fun x : ℝ => x) = id := rfl
      rw [← hermFunGen_mul, hid, hermFunGen_id, hsq]
    set U : Matrix (Fin 2) (Fin 2) ℂ := hA.eigenvectorUnitary.1
    have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hD : Matrix.diagonal (fun k : Fin 2 => ((hA.eigenvalues k * hA.eigenvalues k : ℝ) : ℂ)) =
        ((4 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have h2 := congrArg (fun M => Uᴴ * M * U) h1
      unfold hermFunGen at h2
      change Uᴴ * (U * Matrix.diagonal _ * Uᴴ) * U = _ at h2
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul] at h2
      exact h2
    have hi := congrFun (congrFun hD i) i
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hi
    have hre : hA.eigenvalues i * hA.eigenvalues i = (1 / 4 : ℝ) := by
      have := congrArg Complex.re hi
      simpa using this
    have hfac : (hA.eigenvalues i - 1 / 2) * (hA.eigenvalues i + 1 / 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · left; linarith
    · right; linarith
  unfold hermExpI
  have hcos : hermFunGen (spinHalfComp_isHermitian α) (fun x => Real.cos (Real.pi * x)) = 0 := by
    unfold hermFunGen
    have hd : Matrix.diagonal (fun i : Fin 2 =>
        ((Real.cos (Real.pi * (spinHalfComp_isHermitian α).eigenvalues i) : ℝ) : ℂ)) = 0 := by
      ext i j; simp only [Matrix.diagonal_apply, Matrix.zero_apply]
      split_ifs with hij
      · rcases heig i with h | h <;> rw [h]
        · rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]; simp
        · rw [show Real.pi * -(1 / 2) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]; simp
      · rfl
    rw [hd, Matrix.mul_zero, Matrix.zero_mul]
  have hsin : hermFunGen (spinHalfComp_isHermitian α) (fun x => Real.sin (Real.pi * x)) =
      (2 : ℂ) • spinHalfComp α := by
    have h2 : (2 : ℂ) • spinHalfComp α = hermFunGen (spinHalfComp_isHermitian α) (fun x => 2 * x) := by
      conv_lhs => rw [← hermFunGen_id (spinHalfComp_isHermitian α)]
      unfold hermFunGen
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; simp only [Matrix.smul_apply, Matrix.diagonal_apply, id, smul_eq_mul]
      split_ifs <;> simp
    rw [h2]
    unfold hermFunGen
    congr 2; ext i j; simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · rcases heig i with h | h <;> rw [h]
      · rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
      · rw [show Real.pi * -(1 / 2) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]; norm_num
    · rfl
  rw [hcos, zero_add, hsin]

lemma hermExpI_spin1Comp_pi (α : Fin 3) :
    hermExpI (spin1Comp_isHermitian α) Real.pi = spin1HalfTurn α := by
  have hsqrt2_cube : (((Real.sqrt 2 : ℝ) : ℂ) ^ 3)⁻¹ * 2 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sqrt2_sq_C]
    field_simp [hne]
  have hcube : spin1Comp α * spin1Comp α * spin1Comp α = spin1Comp α := by
    fin_cases α <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [spin1Comp, spin1X, spin1Y, spin1Z, Matrix.mul_apply, Fin.sum_univ_three] <;>
        ring_nf <;> simp [sqrt2_sq_C, hsqrt2_cube, Complex.I_sq, mul_assoc])
  have heig : ∀ i : Fin 3, (spin1Comp_isHermitian α).eigenvalues i = 0 ∨
      (spin1Comp_isHermitian α).eigenvalues i = 1 ∨
      (spin1Comp_isHermitian α).eigenvalues i = -1 := fun i => by
    set hA := spin1Comp_isHermitian α
    have h1 : hermFunGen hA (fun x => x * x * x) = hermFunGen hA id := by
      have hid : (fun x : ℝ => x) = id := rfl
      rw [← hermFunGen_mul, ← hermFunGen_mul, hid, hermFunGen_id, hcube]
    set U : Matrix (Fin 3) (Fin 3) ℂ := hA.eigenvectorUnitary.1
    have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hD : Matrix.diagonal (fun k : Fin 3 => ((hA.eigenvalues k * hA.eigenvalues k * hA.eigenvalues k : ℝ) : ℂ)) =
        Matrix.diagonal (fun k : Fin 3 => ((hA.eigenvalues k : ℝ) : ℂ)) := by
      have h2 := congrArg (fun M => Uᴴ * M * U) h1
      unfold hermFunGen at h2
      change Uᴴ * (U * Matrix.diagonal _ * Uᴴ) * U = Uᴴ * (U * Matrix.diagonal _ * Uᴴ) * U at h2
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul, Matrix.mul_one] at h2
      exact h2
    have hi_c := congrFun (congrFun hD i) i
    simp only [Matrix.diagonal_apply_eq] at hi_c
    have hi : hA.eigenvalues i * hA.eigenvalues i * hA.eigenvalues i = hA.eigenvalues i :=
      Complex.ofReal_inj.mp hi_c
    have hfac : hA.eigenvalues i * ((hA.eigenvalues i - 1) * (hA.eigenvalues i + 1)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | hpm
    · exact Or.inl h0
    · rcases mul_eq_zero.mp hpm with h1' | hm1
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  unfold hermExpI
  have hsin : hermFunGen (spin1Comp_isHermitian α) (fun x => Real.sin (Real.pi * x)) = 0 := by
    unfold hermFunGen
    have hd : Matrix.diagonal (fun i : Fin 3 =>
        ((Real.sin (Real.pi * (spin1Comp_isHermitian α).eigenvalues i) : ℝ) : ℂ)) = 0 := by
      ext i j; simp only [Matrix.diagonal_apply, Matrix.zero_apply]
      split_ifs with hij
      · rcases heig i with h | h | h <;> rw [h]
        · simp
        · simp [Real.sin_pi]
        · simp [Real.sin_pi]
      · rfl
    rw [hd, Matrix.mul_zero, Matrix.zero_mul]
  have hcos : hermFunGen (spin1Comp_isHermitian α) (fun x => Real.cos (Real.pi * x)) =
      spin1HalfTurn α := by
    rw [spin1HalfTurn_eq_one_sub_two_sq α]
    set hA := spin1Comp_isHermitian α
    set U : Matrix (Fin 3) (Fin 3) ℂ := hA.eigenvectorUnitary.1
    have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    have hrhs : (1 : Matrix (Fin 3) (Fin 3) ℂ) - (2 : ℂ) • (spin1Comp α * spin1Comp α) =
        hermFunGen hA (fun x => 1 - 2 * (x * x)) := by
      have hsq_fg : spin1Comp α * spin1Comp α = hermFunGen hA (fun x => x * x) := by
        have hid : (fun x : ℝ => x) = id := rfl
        rw [← hermFunGen_mul, hid, hermFunGen_id]
      have h1_fg : (1 : Matrix (Fin 3) (Fin 3) ℂ) = hermFunGen hA (fun _ => 1) := by
        unfold hermFunGen
        have hd : Matrix.diagonal (fun _ : Fin 3 => ((1 : ℝ) : ℂ)) = 1 := by
          ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
        change 1 = U * Matrix.diagonal (fun _ : Fin 3 => ((1 : ℝ) : ℂ)) * Uᴴ
        rw [hd, Matrix.mul_one, hU1]
      rw [h1_fg, hsq_fg]
      unfold hermFunGen
      change U * Matrix.diagonal _ * Uᴴ - (2 : ℂ) • (U * Matrix.diagonal _ * Uᴴ) = U * Matrix.diagonal _ * Uᴴ
      have halg : U * Matrix.diagonal (fun _ : Fin 3 => ((1 : ℝ) : ℂ)) * Uᴴ -
            (2 : ℂ) • (U * Matrix.diagonal (fun i => ((hA.eigenvalues i * hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ) =
          U * (Matrix.diagonal (fun _ : Fin 3 => ((1 : ℝ) : ℂ)) -
            (2 : ℂ) • Matrix.diagonal (fun i => ((hA.eigenvalues i * hA.eigenvalues i : ℝ) : ℂ))) * Uᴴ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [halg]; congr 2; ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hrhs]
    unfold hermFunGen
    congr 2; ext i j; simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · rcases heig i with h | h | h <;> rw [h]
      · simp
      · simp [Real.cos_pi]; norm_num
      · simp [Real.cos_pi]; norm_num
    · rfl
  rw [hsin, smul_zero, add_zero, hcos]

lemma hermExpI_cellSpinComp_pi (α : Fin 3) :
    hermExpI (cellSpinComp_isHermitian α) Real.pi = -cellHalfTurn α := by
  have hsplit : cellSpinComp α = kronSum (spinHalfComp α) (kronSum (spin1Comp α) (spinHalfComp α)) := by
    rw [cellSpinComp_eq_kron α]
    unfold kronSum
    rw [Matrix.kronecker_add, Matrix.one_kronecker_one, add_assoc]
  have h1 := hermExpI_kronSum (spinHalfComp_isHermitian α)
    (kronSum_isHermitian (spin1Comp_isHermitian α) (spinHalfComp_isHermitian α)) Real.pi
  rw [hermExpI_kronSum (spin1Comp_isHermitian α) (spinHalfComp_isHermitian α) Real.pi,
    hermExpI_spinHalfComp_pi α, hermExpI_spin1Comp_pi α] at h1
  rw [hermExpI_congr (cellSpinComp_isHermitian α)
    (kronSum_isHermitian (spinHalfComp_isHermitian α)
      (kronSum_isHermitian (spin1Comp_isHermitian α) (spinHalfComp_isHermitian α)))
    hsplit Real.pi, h1]
  unfold cellHalfTurn
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.kronecker_smul, smul_smul,
    Complex.I_mul_I, neg_one_smul]

/-- Total Cartesian spin operator `S_star^α` on `WireTrotter.StarIdx I a = Fin 2 × (I → ChainIdx a)`. -/
def wireStarTotSpin (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) (α : Fin 3) :
    Matrix (WireTrotter.StarIdx I a) (WireTrotter.StarIdx I a) ℂ :=
  kronSum (spinHalfComp α)
    (genPiSum (κ := fun _ : I => ChainIdx a) (fun _ => chainSpinComp a α))

lemma wireStarTotSpin_isHermitian (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) (α : Fin 3) :
    (wireStarTotSpin I a α).IsHermitian :=
  kronSum_isHermitian (spinHalfComp_isHermitian α)
    (genPiSum_isHermitian (κ := fun _ : I => ChainIdx a) _ fun _ => chainSpinComp_isHermitian a α)

private lemma hermExpI_genPiSum {I : Type*} [Fintype I] [DecidableEq I]
    {κ : I → Type*} [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)]
    (A : ∀ r : I, Matrix (κ r) (κ r) ℂ) (hA : ∀ r, (A r).IsHermitian) (θ : ℝ) :
    hermExpI (genPiSum_isHermitian (κ := κ) A hA) θ =
      genPiKron (κ := κ) (fun r => hermExpI (hA r) θ) := by
  let U : ∀ r : I, Matrix (κ r) (κ r) ℂ := fun r => (hA r).eigenvectorUnitary.1
  have hU1 : ∀ r, U r * (U r)ᴴ = 1 := fun r => Unitary.coe_mul_star_self (hA r).eigenvectorUnitary
  have hU2 : ∀ r, (U r)ᴴ * U r = 1 := fun r => Unitary.coe_star_mul_self (hA r).eigenvectorUnitary
  set V : Matrix (∀ r, κ r) (∀ r, κ r) ℂ := genPiKron (κ := κ) U
  have hV1 : V * Vᴴ = 1 := by
    dsimp only [V]; rw [genPiKron_conjTranspose, genPiKron_mul]
    have h1 : (fun r => U r * (U r)ᴴ) = fun _ => 1 := funext hU1
    rw [h1, genPiKron_one]
  have hV2 : Vᴴ * V = 1 := by
    dsimp only [V]; rw [genPiKron_conjTranspose, genPiKron_mul]
    have h1 : (fun r => (U r)ᴴ * U r) = fun _ => 1 := funext hU2
    rw [h1, genPiKron_one]
  let d : (∀ r, κ r) → ℝ := fun x => ∑ r : I, (hA r).eigenvalues (x r)
  set D : Matrix (∀ r, κ r) (∀ r, κ r) ℂ := Matrix.diagonal (fun x => ((d x : ℝ) : ℂ))
  have hD : D.IsHermitian := by
    ext x y; by_cases h : x = y
    · subst h; simp [D]
    · simp [D, h, Ne.symm h]
  have hVDV : V * D * Vᴴ = genPiSum (κ := κ) A := by
    have hD_sum : D = genPiSum (κ := κ) (fun r => Matrix.diagonal (fun k => (((hA r).eigenvalues k : ℝ) : ℂ))) := by
      ext x y
      simp only [D, d, genPiSum, genPiOpAt, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.of_apply]
      by_cases hxy : x = y
      · subst hxy; simp [Complex.ofReal_sum]
      · rw [ite_eq_right hxy]
        symm; refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hall : ∀ j, j ≠ r → x j = y j
        · rw [ite_eq_left hall]
          have hne : x r ≠ y r := fun h => hxy (funext fun j => if hj : j = r then hj ▸ h else hall j hj)
          simp [hne]
        · rw [ite_eq_right hall]
    rw [hD_sum]; unfold genPiSum
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [genPiKron_conj_genPiOpAt (κ := κ) U hU1 r]
    congr 1; exact (herm_spectral_decomp (hA r)).symm
  have hfg : ∀ f : ℝ → ℝ, hermFunGen (genPiSum_isHermitian (κ := κ) A hA) f =
      V * Matrix.diagonal (fun x => ((f (d x) : ℝ) : ℂ)) * Vᴴ := fun f => by
    rw [← hermFunGen_conj_unitary hD (genPiSum_isHermitian (κ := κ) A hA) V hV1 hV2 hVDV f]
    exact congrArg (fun M => V * M * Vᴴ) (hermFunGen_diagonal d f)
  unfold hermExpI
  rw [hfg, hfg]
  have hL : V * Matrix.diagonal (fun x => ((Real.cos (θ * d x) : ℝ) : ℂ)) * Vᴴ +
      Complex.I • (V * Matrix.diagonal (fun x => ((Real.sin (θ * d x) : ℝ) : ℂ)) * Vᴴ) =
      V * (Matrix.diagonal (fun x => ((Real.cos (θ * d x) : ℝ) : ℂ)) +
        Complex.I • Matrix.diagonal (fun x => ((Real.sin (θ * d x) : ℝ) : ℂ))) * Vᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hR : genPiKron (κ := κ) (fun r => hermFunGen (hA r) (fun x => Real.cos (θ * x)) +
        Complex.I • hermFunGen (hA r) (fun x => Real.sin (θ * x))) =
      V * genPiKron (κ := κ) (fun r => Matrix.diagonal (fun k =>
        ((Real.cos (θ * (hA r).eigenvalues k) : ℝ) : ℂ) +
        Complex.I * ((Real.sin (θ * (hA r).eigenvalues k) : ℝ) : ℂ))) * Vᴴ := by
    dsimp only [V]
    rw [genPiKron_conjTranspose, genPiKron_mul, genPiKron_mul]
    congr 1; funext r
    unfold hermFunGen
    have h1 : U r * Matrix.diagonal (fun k => ((Real.cos (θ * (hA r).eigenvalues k) : ℝ) : ℂ)) * (U r)ᴴ +
        Complex.I • (U r * Matrix.diagonal (fun k => ((Real.sin (θ * (hA r).eigenvalues k) : ℝ) : ℂ)) * (U r)ᴴ) =
        U r * (Matrix.diagonal (fun k => ((Real.cos (θ * (hA r).eigenvalues k) : ℝ) : ℂ)) +
          Complex.I • Matrix.diagonal (fun k => ((Real.sin (θ * (hA r).eigenvalues k) : ℝ) : ℂ))) * (U r)ᴴ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [h1]; congr 2; ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hL, hR]; congr 2
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, genPiKron, Matrix.of_apply,
    smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, d, Finset.mul_sum]
    have hprod : ∀ (s : Finset I) (f : I → ℝ),
        ((Real.cos (∑ r ∈ s, f r) : ℝ) : ℂ) + Complex.I * ((Real.sin (∑ r ∈ s, f r) : ℝ) : ℂ) =
        ∏ r ∈ s, (((Real.cos (f r) : ℝ) : ℂ) + Complex.I * ((Real.sin (f r) : ℝ) : ℂ)) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, Real.cos_add, Real.sin_add, ← ih]
        push_cast; ring_nf; simp [Complex.I_sq]; ring
    exact hprod Finset.univ (fun r => θ * (hA r).eigenvalues (x r))
  · rw [ite_eq_right hxy, ite_eq_right hxy, mul_zero, add_zero]
    obtain ⟨r, hr⟩ : ∃ r, x r ≠ y r := by by_contra hall; push Not at hall; exact hxy (funext hall)
    exact (Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])).symm

lemma hermExpI_chainSpinComp_pi (a : ℕ) (α : Fin 3) :
    hermExpI (chainSpinComp_isHermitian a α) Real.pi =
      ((-1 : ℂ) ^ a) • chainKron a (fun _ => cellHalfTurn α) := by
  have heq : chainSpinComp a α = genPiSum (κ := fun _ : Fin a => CellIdx) (fun _ => cellSpinComp α) := by
    rw [chainSpinComp_eq_sum a α]
    unfold genPiSum; refine Finset.sum_congr rfl fun i _ => ?_
    ext x y; simp [cellOpAt, genPiOpAt]
  have h1 := hermExpI_genPiSum (I := Fin a) (κ := fun _ : Fin a => CellIdx)
    (fun _ => cellSpinComp α) (fun _ => cellSpinComp_isHermitian α) Real.pi
  rw [hermExpI_congr (chainSpinComp_isHermitian a α)
    (genPiSum_isHermitian (κ := fun _ : Fin a => CellIdx) (fun _ => cellSpinComp α)
      (fun _ => cellSpinComp_isHermitian α)) heq Real.pi, h1]
  simp_rw [hermExpI_cellSpinComp_pi α]
  ext x y
  simp only [genPiKron, chainKron, Matrix.of_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  calc ∏ i : Fin a, -(cellHalfTurn α (x i) (y i))
      = ∏ i : Fin a, ((-1 : ℂ) * cellHalfTurn α (x i) (y i)) :=
          Finset.prod_congr rfl fun i _ => by ring
    _ = (∏ _i : Fin a, (-1 : ℂ)) * ∏ i : Fin a, cellHalfTurn α (x i) (y i) := Finset.prod_mul_distrib
    _ = (-1 : ℂ) ^ a * ∏ i : Fin a, cellHalfTurn α (x i) (y i) := by simp

lemma hermExpI_wireStarTotSpin_pi (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) (α : Fin 3) :
    hermExpI (wireStarTotSpin_isHermitian I a α) Real.pi =
      (Complex.I * (-1 : ℂ) ^ (Fintype.card I * a)) • starHalfTurn I a α := by
  unfold wireStarTotSpin
  rw [hermExpI_kronSum (spinHalfComp_isHermitian α)
    (genPiSum_isHermitian (κ := fun _ : I => ChainIdx a) _ fun _ => chainSpinComp_isHermitian a α) Real.pi,
    hermExpI_spinHalfComp_pi α,
    hermExpI_genPiSum (κ := fun _ : I => ChainIdx a) _ (fun _ => chainSpinComp_isHermitian a α) Real.pi]
  simp_rw [hermExpI_chainSpinComp_pi a α]
  unfold starHalfTurn
  ext ⟨q₁, f₁⟩ ⟨q₂, f₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, genPiKron, Matrix.of_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm a]
  ring

/-- **Key `SU(2)` → Half-Turn Commutation Lemma**:
    ANY matrix `U` on `WireTrotter.StarIdx I a` commuting with `wireStarTotSpin I a α`
    AUTOMATICALLY commutes with `starHalfTurn I a α`! -/
lemma comm_starHalfTurn_of_comm_wireStarTotSpin {I : Type*} [Fintype I] [DecidableEq I]
    {a : ℕ} {α : Fin 3} {U : Matrix (WireTrotter.StarIdx I a) (WireTrotter.StarIdx I a) ℂ}
    (hcomm : U * wireStarTotSpin I a α = wireStarTotSpin I a α * U) :
    starHalfTurn I a α * U = U * starHalfTurn I a α := by
  have h1 := hermExpI_commute (wireStarTotSpin_isHermitian I a α) Real.pi hcomm
  rw [hermExpI_wireStarTotSpin_pi I a α, Matrix.mul_smul, Matrix.smul_mul] at h1
  have hne : (Complex.I * (-1 : ℂ) ^ (Fintype.card I * a)) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (pow_ne_zero _ (by norm_num))
  exact (smul_right_injective _ hne h1).symm

/-- `cellFlipOp b` (`tipSwapMat` or `1`) commutes with `cellSpinComp α`. -/
lemma cellFlipOp_comm_cellSpinComp (b : Bool) (α : Fin 3) :
    cellFlipOp b * cellSpinComp α = cellSpinComp α * cellFlipOp b := by
  cases b with
  | false => simp [cellFlipOp]
  | true =>
    have hsw : tipSwapMat * cellSpinComp α * tipSwapMat = cellSpinComp α := by
      rw [cellSpinComp_eq_kron α]
      simp only [Matrix.mul_add, Matrix.add_mul, tipSwapMat_conj_kron]
      abel
    have htf : cellFlipOp true = tipSwapMat := rfl
    rw [htf]
    calc tipSwapMat * cellSpinComp α
        = tipSwapMat * cellSpinComp α * (tipSwapMat * tipSwapMat) := by
            rw [tipSwapMat_mul_self, Matrix.mul_one]
      _ = (tipSwapMat * cellSpinComp α * tipSwapMat) * tipSwapMat := by rw [← Matrix.mul_assoc]
      _ = cellSpinComp α * tipSwapMat := by rw [hsw]

/-- Total Cartesian spin operator `S_tot^α` on `Fin (2^N) × (Fin M → CellIdx)`. -/
def actTotSpin (N M : ℕ) (α : Fin 3) :
    Matrix (Fin (2 ^ N) × (Fin M → CellIdx)) (Fin (2 ^ N) × (Fin M → CellIdx)) ℂ :=
  kronSum (∑ v : Fin N, ((2 : ℂ)⁻¹) • pauliComp N v α)
    (genPiSum (κ := fun _ : Fin M => CellIdx) (fun _ => cellSpinComp α))

/-- Total spin Casimir `S_tot² = ∑_α (S_tot^α)²` on `Fin (2^N) × (Fin M → CellIdx)`. -/
def actTotSpinSq (N M : ℕ) :
    Matrix (Fin (2 ^ N) × (Fin M → CellIdx)) (Fin (2 ^ N) × (Fin M → CellIdx)) ℂ :=
  ∑ α : Fin 3, actTotSpin N M α * actTotSpin N M α

private lemma twoQubit_pauliZ_sum_eq :
    pauliComp 2 ⟨0, by omega⟩ 2 + pauliComp 2 ⟨1, by omega⟩ 2 =
      Matrix.diagonal ![(2 : ℂ), 0, 0, -2] := by
  have h11 : Nat.testBit 1 1 = false := by decide
  have h21 : Nat.testBit 2 1 = true := by decide
  have h31 : Nat.testBit 3 1 = true := by decide
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliComp, σZ, h11, h21, h31] <;> norm_num

private lemma twoQubit_pauliX_sum_eq :
    pauliComp 2 ⟨0, by omega⟩ 0 + pauliComp 2 ⟨1, by omega⟩ 0 =
      !![(0 : ℂ), 1, 1, 0; 1, 0, 0, 1; 1, 0, 0, 1; 0, 1, 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliComp, σX, bitFlip]

private lemma spinDot2_explicit :
    spinDot 2 ⟨0, by omega⟩ ⟨1, by omega⟩ =
      !![(4 : ℂ)⁻¹, 0, 0, 0; 0, -(4 : ℂ)⁻¹, (2 : ℂ)⁻¹, 0;
         0, (2 : ℂ)⁻¹, -(4 : ℂ)⁻¹, 0; 0, 0, 0, (4 : ℂ)⁻¹] := by
  have h11 : Nat.testBit 1 1 = false := by decide
  have h21 : Nat.testBit 2 1 = true := by decide
  have h31 : Nat.testBit 3 1 = true := by decide
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinDot, heisenberg, σX, σY, σZ, bitFlip, Matrix.mul_apply, h11, h21, h31] <;> norm_num

/-- **2-Qubit Traceless `SU(2)`-Invariant Schur Lemma**:
    Any `4 × 4` traceless Hermitian matrix `K` commuting with `s₀^α + s₁^α` for all `α : Fin 3`
    equals `(κ : ℂ) • spinDot 2 0 1` for some `κ : ℝ`. -/
lemma twoQubit_su2_traceless_eq_smul_spinDot
    {K : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ}
    (hKh : K.IsHermitian) (hKtr : K.trace = 0)
    (hcomm : ∀ α : Fin 3,
      (pauliComp 2 ⟨0, by omega⟩ α + pauliComp 2 ⟨1, by omega⟩ α) * K =
      K * (pauliComp 2 ⟨0, by omega⟩ α + pauliComp 2 ⟨1, by omega⟩ α)) :
    ∃ κ : ℝ, K = ((κ : ℝ) : ℂ) • spinDot 2 ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  have hZ := hcomm 2
  have hX := hcomm 0
  rw [twoQubit_pauliZ_sum_eq] at hZ
  rw [twoQubit_pauliX_sum_eq] at hX
  have hZ_eval : ∀ i j : Fin 4,
      (Matrix.diagonal ![(2 : ℂ), 0, 0, -2] * K) i j =
      (K * Matrix.diagonal ![(2 : ℂ), 0, 0, -2]) i j :=
    fun i j => congrFun (congrFun hZ i) j
  have hX_eval : ∀ i j : Fin 4,
      (!![(0 : ℂ), 1, 1, 0; 1, 0, 0, 1; 1, 0, 0, 1; 0, 1, 1, 0] * K) i j =
      (K * !![(0 : ℂ), 1, 1, 0; 1, 0, 0, 1; 1, 0, 0, 1; 0, 1, 1, 0]) i j :=
    fun i j => congrFun (congrFun hX i) j
  have h01 : K 0 1 = 0 := by
    have h := hZ_eval 0 1; simp [Matrix.diagonal_mul, Matrix.mul_diagonal] at h; exact h
  have h02 : K 0 2 = 0 := by
    have h := hZ_eval 0 2; simp [Matrix.diagonal_mul, Matrix.mul_diagonal] at h; exact h
  have h03 : K 0 3 = 0 := by
    have h := hZ_eval 0 3; simp [Matrix.diagonal_mul, Matrix.mul_diagonal] at h; linear_combination h / 4
  have h10 : K 1 0 = 0 := by
    have h := hZ_eval 1 0; simp [Matrix.diagonal_mul, Matrix.mul_diagonal] at h; exact h
  have h20 : K 2 0 = 0 := by
    have h := hZ_eval 2 0; simp [Matrix.diagonal_mul, Matrix.mul_diagonal] at h; exact h
  have h30 : K 3 0 = 0 := by
    have h := hZ_eval 3 0; simp [Matrix.diagonal_mul, Matrix.mul_diagonal] at h; linear_combination -h / 4
  have h13 : K 1 3 = 0 := by
    have h := hZ_eval 1 3; simp [Matrix.diagonal_mul, Matrix.mul_diagonal] at h; exact h
  have h23 : K 2 3 = 0 := by
    have h := hZ_eval 2 3; simp [Matrix.diagonal_mul, Matrix.mul_diagonal] at h; exact h
  have h31 : K 3 1 = 0 := by
    have h := hZ_eval 3 1; simp [Matrix.diagonal_mul, Matrix.mul_diagonal] at h; exact h
  have h32 : K 3 2 = 0 := by
    have h := hZ_eval 3 2; simp [Matrix.diagonal_mul, Matrix.mul_diagonal] at h; exact h
  have hX01 := hX_eval 0 1
  have hX02 := hX_eval 0 2
  have hX10 := hX_eval 1 0
  have hX31 := hX_eval 3 1
  simp [Matrix.mul_apply, Fin.sum_univ_four, h01, h02, h03, h10, h20, h30, h13, h31, h32] at hX01 hX02 hX10 hX31
  have htr : K 0 0 + K 1 1 + K 2 2 + K 3 3 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_four, add_assoc] using hKtr
  have hK00_real : (K 0 0).im = 0 := by
    have h := congrFun (congrFun hKh.eq 0) 0
    simp only [conjTranspose_apply, RCLike.star_def] at h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him
    linarith
  have hK00_eq : K 0 0 = ((K 0 0).re : ℂ) := Complex.ext rfl (by simp [hK00_real])
  have hK33 : K 3 3 = K 0 0 := by linear_combination hX01 - hX31
  have hK12_eq : K 1 2 = K 2 1 := by linear_combination -(hX01 + hX10)
  have hK11_eq : K 1 1 = K 2 2 := by linear_combination hX01 - hX02 + hK12_eq
  have hK11 : K 1 1 = -K 0 0 := by linear_combination (htr - hK33 + hK11_eq) / 2
  have hK22 : K 2 2 = -K 0 0 := by linear_combination hK11 - hK11_eq
  have hK12 : K 1 2 = 2 * K 0 0 := by linear_combination hX02 - hK22
  have hK21 : K 2 1 = 2 * K 0 0 := by linear_combination hK12 - hK12_eq
  refine ⟨4 * (K 0 0).re, ?_⟩
  rw [spinDot2_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h01, h02, h03, h10, h20, h30, h13, h23, h31, h32, hK33, hK11, hK22, hK12, hK21] <;>
    (rw [hK00_eq]; simp only [Complex.ofReal_re]; ring)

/-- **Unique Eigenvector of an `su(2)`-Invariant Operator is a Singlet**:
    If Hermitian `M` commutes with `(S 0, S 1, S 2)` obeying the `su(2)` commutation relations
    `[S 0, S 1] = i S 2`, `[S 1, S 2] = i S 0`, `[S 2, S 0] = i S 1`, and `ω` is a unique
    eigenvector of `M` at eigenvalue `λ`, then `S α *ᵥ ω = 0` for all `α : Fin 3`! -/
lemma unique_eigenvector_su2_singlet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (S : Fin 3 → Matrix ι ι ℂ) (ω : ι → ℂ) (lam : ℝ)
    (hcomm : ∀ α : Fin 3, S α * M = M * S α)
    (hsu01 : S 0 * S 1 - S 1 * S 0 = Complex.I • S 2)
    (hsu12 : S 1 * S 2 - S 2 * S 1 = Complex.I • S 0)
    (hsu20 : S 2 * S 0 - S 0 * S 2 = Complex.I • S 1)
    (hω_eig : M *ᵥ ω = ((lam : ℝ) : ℂ) • ω)
    (huniq : ∀ v : ι → ℂ, M *ᵥ v = ((lam : ℝ) : ℂ) • v → ∃ c : ℂ, v = c • ω)
    (hω_ne : ω ≠ 0) :
    ∀ α : Fin 3, S α *ᵥ ω = 0 := by
  have hc : ∀ α : Fin 3, ∃ c : ℂ, S α *ᵥ ω = c • ω := fun α => by
    apply huniq
    rw [Matrix.mulVec_mulVec, ← hcomm α, ← Matrix.mulVec_mulVec, hω_eig, Matrix.mulVec_smul]
  choose c hc using hc
  have hzero : ∀ {α β γ : Fin 3}, S α * S β - S β * S α = Complex.I • S γ → c γ = 0 := by
    intro α β γ hrel
    have hact : (S α * S β - S β * S α) *ᵥ ω = (Complex.I * c γ) • ω := by
      rw [hrel, Matrix.smul_mulVec, hc γ, smul_smul]
    have hlhs : (S α * S β - S β * S α) *ᵥ ω = 0 := by
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hc β, hc α, Matrix.mulVec_smul, Matrix.mulVec_smul, hc α, hc β, smul_smul, smul_smul,
        mul_comm (c β) (c α), sub_self]
    rw [hlhs] at hact
    have hmul0 : Complex.I * c γ = 0 := (smul_eq_zero.mp hact.symm).resolve_right hω_ne
    exact (mul_eq_zero.mp hmul0).resolve_left Complex.I_ne_zero
  intro α
  fin_cases α
  · change S 0 *ᵥ ω = 0; rw [hc 0, hzero hsu12, zero_smul]
  · change S 1 *ᵥ ω = 0; rw [hc 1, hzero hsu20, zero_smul]
  · change S 2 *ᵥ ω = 0; rw [hc 2, hzero hsu01, zero_smul]

/-- **Elementary Low-Energy Mean vs. `energyShift` Bound (Section 6.5)**:
    For ANY Hermitian matrix `H` with `d` low eigenvalues in `[E₀, E₀ + W]` (`0 < d`),
    all remaining eigenvalues `≥ E₀ + g`, and `2 * B * W ≤ 1 / 2`, `W < g`,
    letting `z_bar = (1 / d) * ∑_{i ∈ S_low} λ_i`:
    `|energyShift hH B - z_bar| ≤ 4 * B * W ^ 2 + (H_hi(B) + H_hi(2 * B)) / (B * d)`
    where `H_hi(t) = ∑_{i ∉ S_low} exp(-t * (λ_i - z_bar))`! -/
lemma abs_energyShift_sub_lowMean_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {E₀ W B : ℝ} (hB : 0 < B)
    (hBW : 2 * B * W ≤ 1 / 2)
    (hE₀ : hermGroundEnergy hH = E₀) :
    let S_low := Finset.univ.filter fun i : ι => hH.eigenvalues i ≤ E₀ + W
    let d : ℝ := (S_low.card : ℝ)
    let z_bar : ℝ := (∑ i ∈ S_low, hH.eigenvalues i) / d
    let H_hi : ℝ → ℝ := fun t => ∑ i ∈ Finset.univ \ S_low, Real.exp (-t * (hH.eigenvalues i - z_bar))
    0 < d →
    |energyShift hH B - z_bar| ≤ 4 * B * W ^ 2 + (H_hi B + H_hi (2 * B)) / (B * d) := by
  intro S_low d z_bar H_hi hd_pos
  have hexp_ub : ∀ x : ℝ, |x| ≤ 1 / 2 → Real.exp (-x) ≤ 1 - x + x ^ 2 := fun x hx => by
    have h1 := Real.exp_bound (x := -x) (n := 2) (by rw [abs_neg]; linarith) (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add, Nat.factorial_two,
      Nat.cast_ofNat] at h1
    have h2 := (abs_le.mp h1).2
    rw [abs_neg, sq_abs] at h2
    have hnum : ((2 + 1 : ℕ) : ℝ) / (2 * 2) = 3 / 4 := by norm_num
    rw [hnum] at h2
    nlinarith [sq_nonneg x]
  have hge_E0 : ∀ i : ι, E₀ ≤ hH.eigenvalues i := fun i => hE₀ ▸ hermGroundEnergy_le_eigenvalues hH i
  have hzbar_bounds : E₀ ≤ z_bar ∧ z_bar ≤ E₀ + W := by
    have hlo : d * E₀ ≤ ∑ i ∈ S_low, hH.eigenvalues i := by
      calc d * E₀ = ∑ _i ∈ S_low, E₀ := by simp [d]
        _ ≤ ∑ i ∈ S_low, hH.eigenvalues i := Finset.sum_le_sum fun i _ => hge_E0 i
    have hhi : ∑ i ∈ S_low, hH.eigenvalues i ≤ d * (E₀ + W) := by
      calc ∑ i ∈ S_low, hH.eigenvalues i ≤ ∑ _i ∈ S_low, (E₀ + W) :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
        _ = d * (E₀ + W) := by dsimp only [d]; rw [Finset.sum_const, nsmul_eq_mul]
    exact ⟨(le_div_iff₀ hd_pos).mpr (by linarith), (div_le_iff₀ hd_pos).mpr (by linarith)⟩
  have hsum_zero : ∑ i ∈ S_low, (hH.eigenvalues i - z_bar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have : d * z_bar = ∑ i ∈ S_low, hH.eigenvalues i := mul_div_cancel₀ _ hd_pos.ne'
    dsimp only [d] at this; linarith
  have hratio : ∀ t : ℝ, 0 < t → t * W ≤ 1 / 2 →
      let R_t := partFn hH t / (d * Real.exp (-t * z_bar))
      1 ≤ R_t ∧ R_t ≤ 1 + (t * W) ^ 2 + H_hi t / d := by
    intro t ht htW R_t
    have hsplit : partFn hH t =
        (∑ i ∈ S_low, Real.exp (-t * hH.eigenvalues i)) +
        (∑ i ∈ Finset.univ \ S_low, Real.exp (-t * hH.eigenvalues i)) := by
      unfold partFn
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have hshift : ∀ i : ι, Real.exp (-t * hH.eigenvalues i) / Real.exp (-t * z_bar) =
        Real.exp (-t * (hH.eigenvalues i - z_bar)) := fun i => by
      rw [← Real.exp_sub]; congr 1; ring
    have hRt_eq : R_t =
        ((∑ i ∈ S_low, Real.exp (-t * (hH.eigenvalues i - z_bar))) + H_hi t) / d := by
      dsimp only [R_t, H_hi]
      rw [hsplit, div_mul_eq_div_div, div_right_comm, add_div, Finset.sum_div, Finset.sum_div]
      simp_rw [hshift]
    have hlow_lb : d ≤ ∑ i ∈ S_low, Real.exp (-t * (hH.eigenvalues i - z_bar)) := by
      calc d = ∑ i ∈ S_low, (1 - t * (hH.eigenvalues i - z_bar)) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
                ← Finset.mul_sum, hsum_zero, mul_zero, sub_zero]
        _ ≤ ∑ i ∈ S_low, Real.exp (-t * (hH.eigenvalues i - z_bar)) :=
              Finset.sum_le_sum fun i _ => by
                have := Real.add_one_le_exp (-t * (hH.eigenvalues i - z_bar)); linarith
    have hlow_ub : ∑ i ∈ S_low, Real.exp (-t * (hH.eigenvalues i - z_bar)) ≤ d * (1 + (t * W) ^ 2) := by
      calc ∑ i ∈ S_low, Real.exp (-t * (hH.eigenvalues i - z_bar))
          ≤ ∑ i ∈ S_low, (1 - t * (hH.eigenvalues i - z_bar) + (t * (hH.eigenvalues i - z_bar)) ^ 2) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hle_i := (Finset.mem_filter.mp hi).2
            have habs : |hH.eigenvalues i - z_bar| ≤ W := by
              rw [abs_le]; constructor <;> linarith [hge_E0 i, hzbar_bounds.1, hzbar_bounds.2]
            have htx : |t * (hH.eigenvalues i - z_bar)| ≤ 1 / 2 := by
              rw [abs_mul, abs_of_pos ht]
              exact le_trans (mul_le_mul_of_nonneg_left habs ht.le) htW
            have h1 := hexp_ub (t * (hH.eigenvalues i - z_bar)) htx
            simpa only [neg_mul] using h1
        _ ≤ ∑ i ∈ S_low, (1 - t * (hH.eigenvalues i - z_bar) + (t * W) ^ 2) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hle_i := (Finset.mem_filter.mp hi).2
            have habs : |hH.eigenvalues i - z_bar| ≤ W := by
              rw [abs_le]; constructor <;> linarith [hge_E0 i, hzbar_bounds.1, hzbar_bounds.2]
            have hsq : (t * (hH.eigenvalues i - z_bar)) ^ 2 ≤ (t * W) ^ 2 := by
              rw [← sq_abs (t * (hH.eigenvalues i - z_bar)), abs_mul, abs_of_pos ht]
              exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left habs ht.le) 2
            linarith
        _ = d * (1 + (t * W) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
              nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum, hsum_zero]
            dsimp only [d]; ring
    have hHhi_nn : 0 ≤ H_hi t := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    rw [hRt_eq]
    constructor
    · rw [le_div_iff₀ hd_pos]; linarith
    · rw [div_le_iff₀ hd_pos]
      have hd_ne : d ≠ 0 := hd_pos.ne'
      have : (1 + (t * W) ^ 2 + H_hi t / d) * d = d * (1 + (t * W) ^ 2) + H_hi t := by
        field_simp [hd_ne]
      linarith
  obtain ⟨hR1_lo, hR1_hi⟩ := hratio B hB (by nlinarith)
  obtain ⟨hR2_lo, hR2_hi⟩ := hratio (2 * B) (by linarith) hBW
  set R1 := partFn hH B / (d * Real.exp (-B * z_bar))
  set R2 := partFn hH (2 * B) / (d * Real.exp (-(2 * B) * z_bar))
  have hlog1_lo : 0 ≤ Real.log R1 := Real.log_nonneg hR1_lo
  have hlog2_lo : 0 ≤ Real.log R2 := Real.log_nonneg hR2_lo
  have hlog1_hi : Real.log R1 ≤ (B * W) ^ 2 + H_hi B / d := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < R1)
    linarith
  have hlog2_hi : Real.log R2 ≤ (2 * B * W) ^ 2 + H_hi (2 * B) / d := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < R2)
    linarith
  have hdiff : energyShift hH B - z_bar = (Real.log R1 - Real.log R2) / B := by
    unfold energyShift
    have hZB : 0 < partFn hH B := partFn_pos hH B
    have hZ2B : 0 < partFn hH (2 * B) := partFn_pos hH (2 * B)
    have h1 : Real.log R1 = Real.log (partFn hH B) - Real.log d + B * z_bar := by
      dsimp only [R1]
      rw [Real.log_div hZB.ne' (mul_pos hd_pos (Real.exp_pos _)).ne',
        Real.log_mul hd_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    have h2 : Real.log R2 = Real.log (partFn hH (2 * B)) - Real.log d + 2 * B * z_bar := by
      dsimp only [R2]
      rw [Real.log_div hZ2B.ne' (mul_pos hd_pos (Real.exp_pos _)).ne',
        Real.log_mul hd_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [Real.log_div hZB.ne' hZ2B.ne', h1, h2]
    field_simp [hB.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos hB]
  have habs_diff : |Real.log R1 - Real.log R2| ≤ 4 * (B * W) ^ 2 + (H_hi B + H_hi (2 * B)) / d := by
    have hHhi1 : 0 ≤ H_hi B / d := div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hd_pos.le
    have hHhi2 : 0 ≤ H_hi (2 * B) / d := div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hd_pos.le
    rw [abs_le]
    constructor
    · have : (2 * B * W) ^ 2 = 4 * (B * W) ^ 2 := by ring
      rw [add_div]; linarith
    · rw [add_div]; nlinarith [sq_nonneg (B * W)]
  calc |Real.log R1 - Real.log R2| / B
      ≤ (4 * (B * W) ^ 2 + (H_hi B + H_hi (2 * B)) / d) / B :=
        div_le_div_of_nonneg_right habs_diff hB.le
    _ = 4 * B * W ^ 2 + (H_hi B + H_hi (2 * B)) / (B * d) := by
        field_simp [hB.ne', hd_pos.ne']

/-- **Reverse `kronSum` Low-Cluster Extraction**:
    If `kronSum H₁ H₂` has a gapped low cluster of size `r₁ * r₂` in `[E₁ + E₂, E₁ + E₂ + W]` with
    gap `g_full`, while `H₂` has an EXACT degenerate ground space of size `r₂` at `E₂` with gap
    `g₂ > W`, then `H₁` ITSELF has exact low cluster of size `r₁` in `[E₁, E₁ + W]` with gap `g_full`! -/
lemma kronSum_extract_left_lowCluster {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {H₁ : Matrix ι₁ ι₁ ℂ} {H₂ : Matrix ι₂ ι₂ ℂ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    {W g_full g₂ : ℝ} {r₁ r₂ : ℕ}
    (hW : 0 ≤ W) (hWg : W < g_full) (hWg2 : W < g₂) (hr₂ : 0 < r₂)
    (hspec12 : ∀ p : ι₁ × ι₂,
      (kronSum_isHermitian h₁ h₂).eigenvalues p ≤ hermGroundEnergy (kronSum_isHermitian h₁ h₂) + W ∨
      hermGroundEnergy (kronSum_isHermitian h₁ h₂) + g_full ≤ (kronSum_isHermitian h₁ h₂).eigenvalues p)
    (hcard12 : (Finset.univ.filter fun p : ι₁ × ι₂ =>
      (kronSum_isHermitian h₁ h₂).eigenvalues p ≤ hermGroundEnergy (kronSum_isHermitian h₁ h₂) + W).card =
      r₁ * r₂)
    (hspec2 : ∀ j : ι₂,
      h₂.eigenvalues j = hermGroundEnergy h₂ ∨ hermGroundEnergy h₂ + g₂ ≤ h₂.eigenvalues j)
    (hcard2 : (Finset.univ.filter fun j : ι₂ => h₂.eigenvalues j = hermGroundEnergy h₂).card = r₂) :
    (∀ i : ι₁, h₁.eigenvalues i ≤ hermGroundEnergy h₁ + W ∨
      hermGroundEnergy h₁ + g_full ≤ h₁.eigenvalues i) ∧
    (Finset.univ.filter fun i : ι₁ => h₁.eigenvalues i ≤ hermGroundEnergy h₁ + W).card = r₁ := by
  set h12 := kronSum_isHermitian h₁ h₂
  set E₁ := hermGroundEnergy h₁
  set E₂ := hermGroundEnergy h₂
  have hE12 : hermGroundEnergy h12 = E₁ + E₂ := hermGroundEnergy_kronSum h₁ h₂
  have htr_sum : ∀ f : ℝ → ℝ,
      ∑ p : ι₁ × ι₂, f (h12.eigenvalues p) = ∑ i : ι₁, ∑ j : ι₂, f (h₁.eigenvalues i + h₂.eigenvalues j) := by
    intro f
    have htr1 : (hermFunGen h12 f).trace = ((∑ p : ι₁ × ι₂, f (h12.eigenvalues p) : ℝ) : ℂ) := by
      rw [hermFunGen_trace, Complex.ofReal_sum]
    have htr2 : (hermFunGen h12 f).trace =
        ((∑ p : ι₁ × ι₂, f (h₁.eigenvalues p.1 + h₂.eigenvalues p.2) : ℝ) : ℂ) := by
      rw [hermFunGen_kronSum_diag h₁ h₂ f]
      set U₁ : Matrix ι₁ ι₁ ℂ := h₁.eigenvectorUnitary.1
      set U₂ : Matrix ι₂ ι₂ ℂ := h₂.eigenvectorUnitary.1
      set V : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ := U₁ ⊗ₖ U₂
      have hU1 : U₁ᴴ * U₁ = 1 := Unitary.coe_star_mul_self h₁.eigenvectorUnitary
      have hU2 : U₂ᴴ * U₂ = 1 := Unitary.coe_star_mul_self h₂.eigenvectorUnitary
      have hV2 : Vᴴ * V = 1 := by
        have hVh : Vᴴ = U₁ᴴ ⊗ₖ U₂ᴴ := by
          ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [V, conjTranspose_apply, Matrix.kroneckerMap_apply]
        rw [hVh]; dsimp only [V]
        rw [← Matrix.mul_kronecker_mul, hU1, hU2, Matrix.one_kronecker_one]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV2, Matrix.one_mul, Matrix.trace_diagonal,
        Complex.ofReal_sum]
    have heq := Complex.ofReal_inj.mp (htr1.symm.trans htr2)
    rw [heq, Fintype.sum_prod_type]
  have hpair_mem : ∀ (i : ι₁) (j : ι₂), ∃ p : ι₁ × ι₂, h12.eigenvalues p = h₁.eigenvalues i + h₂.eigenvalues j := by
    intro i j
    let f : ℝ → ℝ := fun x => if x = h₁.eigenvalues i + h₂.eigenvalues j then 1 else 0
    have hs := htr_sum f
    have hpos : 0 < ∑ i' : ι₁, ∑ j' : ι₂, f (h₁.eigenvalues i' + h₂.eigenvalues j') := by
      have h1 : (1 : ℝ) ≤ ∑ j' : ι₂, f (h₁.eigenvalues i + h₂.eigenvalues j') := by
        have hle := Finset.single_le_sum (f := fun j' => f (h₁.eigenvalues i + h₂.eigenvalues j'))
          (fun j' _ => by dsimp [f]; split_ifs <;> norm_num) (Finset.mem_univ j)
        simpa [f] using hle
      have h2 := Finset.single_le_sum (f := fun i' => ∑ j' : ι₂, f (h₁.eigenvalues i' + h₂.eigenvalues j'))
        (fun i' _ => Finset.sum_nonneg fun j' _ => by dsimp [f]; split_ifs <;> norm_num) (Finset.mem_univ i)
      linarith
    rw [← hs] at hpos
    by_contra hnone
    push Not at hnone
    have hz : ∑ p : ι₁ × ι₂, f (h12.eigenvalues p) = 0 :=
      Finset.sum_eq_zero fun p _ => by simp [f, hnone p]
    linarith
  have hex_j0 : ∃ j₀ : ι₂, h₂.eigenvalues j₀ = E₂ := by
    have hne : (Finset.univ.filter fun j : ι₂ => h₂.eigenvalues j = E₂).Nonempty :=
      Finset.card_pos.mp (by rw [hcard2]; exact hr₂)
    obtain ⟨j₀, hj₀⟩ := hne
    exact ⟨j₀, (Finset.mem_filter.mp hj₀).2⟩
  obtain ⟨j₀, hj₀⟩ := hex_j0
  have hspec1 : ∀ i : ι₁, h₁.eigenvalues i ≤ E₁ + W ∨ E₁ + g_full ≤ h₁.eigenvalues i := fun i => by
    obtain ⟨p, hp⟩ := hpair_mem i j₀
    rw [hj₀] at hp
    rcases hspec12 p with h | h <;> rw [hp, hE12] at h
    · left; linarith
    · right; linarith
  refine ⟨hspec1, ?_⟩
  let f : ℝ → ℝ := fun x => if x ≤ E₁ + E₂ + W then 1 else 0
  have hs := htr_sum f
  have hlhs : ∑ p : ι₁ × ι₂, f (h12.eigenvalues p) = ((r₁ * r₂ : ℕ) : ℝ) := by
    dsimp only [f]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← hE12, hcard12]
  have hrhs : ∑ i : ι₁, ∑ j : ι₂, f (h₁.eigenvalues i + h₂.eigenvalues j) =
      (((Finset.univ.filter fun i : ι₁ => h₁.eigenvalues i ≤ E₁ + W).card : ℕ) : ℝ) * (r₂ : ℝ) := by
    have hterm : ∀ (i : ι₁) (j : ι₂), f (h₁.eigenvalues i + h₂.eigenvalues j) =
        (if h₁.eigenvalues i ≤ E₁ + W then (1 : ℝ) else 0) * (if h₂.eigenvalues j = E₂ then 1 else 0) := by
      intro i j
      have hge1 : E₁ ≤ h₁.eigenvalues i := hermGroundEnergy_le_eigenvalues h₁ i
      rcases hspec1 i with hi | hi <;> rcases hspec2 j with hj | hj
      · have hle : h₁.eigenvalues i + h₂.eigenvalues j ≤ E₁ + E₂ + W := by linarith
        dsimp only [f]; rw [ite_eq_left hle, ite_eq_left hi, ite_eq_left hj, mul_one]
      · have hnot : ¬ (h₁.eigenvalues i + h₂.eigenvalues j ≤ E₁ + E₂ + W) := by linarith
        have hne : h₂.eigenvalues j ≠ E₂ := by linarith
        dsimp only [f]; rw [ite_eq_right hnot, ite_eq_right hne, mul_zero]
      · have hnot1 : ¬ (h₁.eigenvalues i ≤ E₁ + W) := by linarith
        have hnot2 : ¬ (h₁.eigenvalues i + h₂.eigenvalues j ≤ E₁ + E₂ + W) := by linarith
        dsimp only [f]; rw [ite_eq_right hnot2, ite_eq_right hnot1, zero_mul]
      · have hnot1 : ¬ (h₁.eigenvalues i ≤ E₁ + W) := by linarith
        have hnot2 : ¬ (h₁.eigenvalues i + h₂.eigenvalues j ≤ E₁ + E₂ + W) := by linarith
        dsimp only [f]; rw [ite_eq_right hnot2, ite_eq_right hnot1, zero_mul]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard2]
  rw [hlhs, hrhs] at hs
  have hr2_ne : (r₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr₂.ne'
  have hcast : (((Finset.univ.filter fun i : ι₁ => h₁.eigenvalues i ≤ E₁ + W).card : ℕ) : ℝ) = (r₁ : ℝ) := by
    push_cast at hs
    exact mul_right_cancel₀ hr2_ne hs.symm
  exact Nat.cast_injective hcast

end SpinAndSpectralHelpers

/-! ## Section 2: Local Star Coordinate Change `U_star` & `localStarPauli` (Section 6.1) -/

section LocalStarUnitary

local instance instDecidableEqStarIdx_sec6 (c : CenterKind) (L : Fin c.deg → ℕ) :
    DecidableEq (StarJoining.StarIdx c L) :=
  inferInstanceAs (DecidableEq (c.CoreIdx × (StarNode c L → CellIdx)))

local instance instDecidableEqStarTailIdx_sec6 (c : CenterKind) (L : Fin c.deg → ℕ) (k : ℕ) :
    DecidableEq (StarTailIdx c L k) :=
  Fintype.decidablePiFintype

/-- Canonical equivalence between `WireTrotter.StarIdx I a` and
    `StarJoining.StarIdx (CenterKind.qubit d hd1 hd3) (fun _ => a)` induced by
    `eI : I ≃ Fin (CenterKind.qubit d hd1 hd3).deg`. -/
def wireStarEquiv {I : Type*} [Fintype I] [DecidableEq I]
    {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (eI : I ≃ Fin (CenterKind.qubit d hd1 hd3).deg) (a : ℕ) :
    WireTrotter.StarIdx I a ≃ StarJoining.StarIdx (CenterKind.qubit d hd1 hd3) (fun _ => a) where
  toFun := fun p => (p.1, fun ⟨r, i⟩ => p.2 (eI.symm r) i)
  invFun := fun q => (q.1, fun r i => q.2 ⟨eI r, i⟩)
  left_inv := fun ⟨q, f⟩ => Prod.ext rfl (funext fun r => funext fun i => by simp)
  right_inv := fun ⟨q, g⟩ => Prod.ext rfl (funext fun ⟨r, i⟩ => by simp)

private lemma wireStarEquiv_cellOp {I : Type*} [Fintype I] [DecidableEq I]
    {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (eI : I ≃ Fin (CenterKind.qubit d hd1 hd3).deg) (a : ℕ)
    (r : I) (i : Fin a) (A : Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix CellIdx CellIdx ℂ) :
    Matrix.reindex (wireStarEquiv hd1 hd3 eI a) (wireStarEquiv hd1 hd3 eI a)
      (A ⊗ₖ genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a i M)) =
    A ⊗ₖ nodeOpAt (⟨eI r, i⟩ : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => a)) M := by
  ext ⟨q₁, g₁⟩ ⟨q₂, g₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    wireStarEquiv, Equiv.coe_fn_symm_mk, genPiOpAt, cellOpAt, nodeOpAt, Matrix.of_apply]
  congr 1
  have hiff : (∀ r' : I, r' ≠ r → (fun j : Fin a => g₁ ⟨eI r', j⟩) = (fun j : Fin a => g₂ ⟨eI r', j⟩)) ∧
      (∀ j : Fin a, j ≠ i → g₁ ⟨eI r, j⟩ = g₂ ⟨eI r, j⟩) ↔
      (∀ x : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => a), x ≠ ⟨eI r, i⟩ → g₁ x = g₂ x) := by
    constructor
    · rintro ⟨h1, h2⟩ ⟨r', j⟩ hx
      by_cases hr : r' = eI r
      · subst hr
        have hj : j ≠ i := fun h => hx (by rw [h])
        exact h2 j hj
      · have hne : eI.symm r' ≠ r := fun h => hr (by rw [← h, Equiv.apply_symm_apply])
        have h := congr_fun (h1 (eI.symm r') hne) j
        simpa using h
    · intro h
      refine ⟨fun r' hr' => funext fun j => h ⟨eI r', j⟩ fun heq => hr' (eI.injective (congrArg Sigma.fst heq)),
        fun j hj => h ⟨eI r, j⟩ fun heq => hj (eq_of_heq (Sigma.mk.inj heq).2)⟩
  by_cases h1 : ∀ r' : I, r' ≠ r → (fun j : Fin a => g₁ ⟨eI r', j⟩) = (fun j : Fin a => g₂ ⟨eI r', j⟩)
  · rw [ite_eq_left h1]
    by_cases h2 : ∀ j : Fin a, j ≠ i → g₁ ⟨eI r, j⟩ = g₂ ⟨eI r, j⟩
    · rw [ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
    · rw [ite_eq_right h2, ite_eq_right (fun hall => h2 (hiff.mpr hall).2)]
  · rw [ite_eq_right h1, ite_eq_right (fun hall => h1 (hiff.mpr hall).1)]

lemma wireStarEquiv_starHam {I : Type*} [Fintype I] [DecidableEq I]
    {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (eI : I ≃ Fin (CenterKind.qubit d hd1 hd3).deg) (a : ℕ) (ha : 1 ≤ a) :
    Matrix.reindex (wireStarEquiv hd1 hd3 eI a) (wireStarEquiv hd1 hd3 eI a)
      (WireTrotter.starHam I a ha) =
    StarJoining.starHam (CenterKind.qubit d hd1 hd3) true (fun _ => a) (fun _ => ha) := by
  let e := wireStarEquiv hd1 hd3 eI a
  let c := CenterKind.qubit d hd1 hd3
  have hchain : ∀ r : I,
      Matrix.reindex e e ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        genPiOpAt (κ := fun _ : I => ChainIdx a) r (openChainHam a)) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ segChainHam (fun _ : Fin c.deg => a) (eI r) := fun r => by
    unfold openChainHam segChainHam
    have hadd_g : genPiOpAt (κ := fun _ : I => ChainIdx a) r
          ((∑ i : Fin a, cellOpAt a i cellHam) +
            ∑ j : Fin (a - 1), chainConnector a ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩) =
        (∑ i : Fin a, genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a i cellHam)) +
        (∑ j : Fin (a - 1), genPiOpAt (κ := fun _ : I => ChainIdx a) r
          (chainConnector a ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩)) := by
      ext x y
      simp only [genPiOpAt, Matrix.add_apply, Matrix.sum_apply, Matrix.of_apply]
      split_ifs <;> simp
    rw [hadd_g, Matrix.kronecker_add, reindex_add_eq, Matrix.kronecker_add]
    have hk_sum : ∀ {κ : Type} [Fintype κ] (f : κ → Matrix (I → ChainIdx a) (I → ChainIdx a) ℂ),
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (∑ k : κ, f k) =
        ∑ k : κ, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ f k := by
      intro κ _ f; ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    have hk_sum2 : ∀ {κ : Type} [Fintype κ]
        (f : κ → Matrix (StarNode c (fun _ => a) → CellIdx) (StarNode c (fun _ => a) → CellIdx) ℂ),
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (∑ k : κ, f k) =
        ∑ k : κ, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ f k := by
      intro κ _ f; ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [hk_sum (fun i : Fin a => genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a i cellHam)),
      hk_sum (fun j : Fin (a - 1) => genPiOpAt (κ := fun _ : I => ChainIdx a) r
        (chainConnector a ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩)),
      reindex_sum_eq, reindex_sum_eq,
      hk_sum2 (fun i : Fin a => nodeOpAt (⟨eI r, i⟩ : StarNode c (fun _ => a)) cellHam),
      hk_sum2 (fun i : Fin (a - 1) => nodeBond (⟨eI r, ⟨i.val, by dsimp; omega⟩⟩ : StarNode c (fun _ => a))
        (⟨eI r, ⟨i.val + 1, by dsimp; omega⟩⟩ : StarNode c (fun _ => a)) true false)]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => wireStarEquiv_cellOp hd1 hd3 eI a r i 1 cellHam
    · refine Finset.sum_congr rfl fun j _ => ?_
      unfold chainConnector nodeBond
      have hconn_g : genPiOpAt (κ := fun _ : I => ChainIdx a) r
            (∑ β : Fin 3, cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β) *
              cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β)) =
          ∑ β : Fin 3, genPiOpAt (κ := fun _ : I => ChainIdx a) r
              (cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β)) *
            genPiOpAt (κ := fun _ : I => ChainIdx a) r
              (cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β)) := by
        have h1 : ∀ β : Fin 3,
            genPiOpAt (κ := fun _ : I => ChainIdx a) r
              (cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β) *
                cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β)) =
            genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β)) *
            genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β)) := by
          intro β; ext x y
          simp only [genPiOpAt, Matrix.mul_apply, Matrix.of_apply]
          by_cases hxy : ∀ r' : I, r' ≠ r → x r' = y r'
          · rw [ite_eq_left hxy]
            let z0 : ChainIdx a → (I → ChainIdx a) := Function.update x r
            have hsum_eq : ∑ z : I → ChainIdx a,
                  (if ∀ r' : I, r' ≠ r → x r' = z r' then cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β) (x r) (z r) else 0) *
                  (if ∀ r' : I, r' ≠ r → z r' = y r' then cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β) (z r) (y r) else 0) =
                ∑ c' : ChainIdx a,
                  cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β) (x r) c' *
                  cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β) c' (y r) := by
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.image z0 Finset.univ))]
              · rw [Finset.sum_image]
                · refine Finset.sum_congr rfl fun c' _ => ?_
                  have hxz : ∀ r' : I, r' ≠ r → x r' = z0 c' r' := fun r' hr' => by simp [z0, hr']
                  have hzy : ∀ r' : I, r' ≠ r → z0 c' r' = y r' := fun r' hr' => by simp [z0, hr', hxy r' hr']
                  rw [ite_eq_left hxz, ite_eq_left hzy]; simp [z0]
                · intro c₁ _ c₂ _ h
                  have := congr_fun h r; simpa [z0] using this
              · intro z _ hz
                have hnot : ¬ (∀ r' : I, r' ≠ r → x r' = z r') := by
                  intro hall; apply hz; refine Finset.mem_image.mpr ⟨z r, Finset.mem_univ _, ?_⟩
                  funext r'; by_cases hr' : r' = r
                  · subst hr'; simp [z0]
                  · simp [z0, hr', hall r' hr']
                simp [hnot]
            exact hsum_eq.symm
          · rw [ite_eq_right hxy]
            symm; refine Finset.sum_eq_zero fun z _ => ?_
            by_cases hxz : ∀ r' : I, r' ≠ r → x r' = z r'
            · have hzy : ¬ (∀ r' : I, r' ≠ r → z r' = y r') := fun h => hxy fun r' hr' => (hxz r' hr').trans (h r' hr')
              simp [hzy]
            · simp [hxz]
        calc genPiOpAt (κ := fun _ : I => ChainIdx a) r
              (∑ β : Fin 3, cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β) * cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β))
            = ∑ β : Fin 3, genPiOpAt (κ := fun _ : I => ChainIdx a) r
                (cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β) * cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β)) := by
              ext x y; simp only [genPiOpAt, Matrix.sum_apply, Matrix.of_apply]; split_ifs <;> simp
          _ = _ := Finset.sum_congr rfl fun β _ => h1 β
      rw [hconn_g,
        hk_sum (fun β : Fin 3 => genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β)) *
          genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β))),
        reindex_sum_eq,
        hk_sum2 (fun β : Fin 3 => nodeOpAt (⟨eI r, ⟨j.val, by dsimp; omega⟩⟩ : StarNode c (fun _ => a)) (sideTipOp true β) *
          nodeOpAt (⟨eI r, ⟨j.val + 1, by dsimp; omega⟩⟩ : StarNode c (fun _ => a)) (sideTipOp false β))]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hmul1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            (genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β)) *
             genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β))) =
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β))) *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β))) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      have hmul2 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            (nodeOpAt (⟨eI r, ⟨j.val, by dsimp; omega⟩⟩ : StarNode c (fun _ => a)) (sideTipOp true β) *
             nodeOpAt (⟨eI r, ⟨j.val + 1, by dsimp; omega⟩⟩ : StarNode c (fun _ => a)) (sideTipOp false β)) =
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            nodeOpAt (⟨eI r, ⟨j.val, by dsimp; omega⟩⟩ : StarNode c (fun _ => a)) (rightTipOp β)) *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            nodeOpAt (⟨eI r, ⟨j.val + 1, by dsimp; omega⟩⟩ : StarNode c (fun _ => a)) (leftTipOp β)) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]; rfl
      rw [hmul1, reindex_mul_eq, wireStarEquiv_cellOp, wireStarEquiv_cellOp, hmul2]
  unfold WireTrotter.starHam StarJoining.starHam kronSum
  simp only [CenterKind.coreHam, Matrix.zero_kronecker, zero_add, ↓reduceIte, CenterKind.coreTipOp]
  rw [reindex_add_eq]
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold genPiSum
    have hk_sum : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          ∑ r : I, genPiOpAt (κ := fun _ : I => ChainIdx a) r (openChainHam a) =
        ∑ r : I, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          genPiOpAt (κ := fun _ : I => ChainIdx a) r (openChainHam a) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    have hk_sum2 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          ∑ r : Fin c.deg, segChainHam (fun _ : Fin c.deg => a) r =
        ∑ r : Fin c.deg, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ segChainHam (fun _ : Fin c.deg => a) r := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [hk_sum, reindex_sum_eq, hk_sum2]
    refine (Finset.sum_congr rfl fun r _ => hchain r).trans ?_
    exact eI.sum_comp (fun r : Fin c.deg => (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ segChainHam (fun _ : Fin c.deg => a) r)
  · rw [reindex_sum_eq]
    have hstep : ∀ r : I,
        Matrix.reindex e e (∑ β : Fin 3,
          spinHalfComp β ⊗ₖ genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a ⟨0, ha⟩ (leftTipOp β))) =
        ∑ β : Fin 3,
          spinHalfComp β ⊗ₖ nodeOpAt (⟨eI r, ⟨0, ha⟩⟩ : StarNode c (fun _ => a)) (leftTipOp β) := fun r => by
      rw [reindex_sum_eq]
      exact Finset.sum_congr rfl fun β _ => wireStarEquiv_cellOp hd1 hd3 eI a r ⟨0, ha⟩ (spinHalfComp β) (leftTipOp β)
    refine (Finset.sum_congr rfl fun r _ => hstep r).trans ?_
    exact eI.sum_comp (fun r : Fin c.deg => ∑ β : Fin 3,
      spinHalfComp β ⊗ₖ nodeOpAt (⟨r, ⟨0, ha⟩⟩ : StarNode c (fun _ => a)) (leftTipOp β))

lemma wireStarEquiv_totSpin {I : Type*} [Fintype I] [DecidableEq I]
    {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (eI : I ≃ Fin (CenterKind.qubit d hd1 hd3).deg) (a : ℕ) (α : Fin 3) :
    Matrix.reindex (wireStarEquiv hd1 hd3 eI a) (wireStarEquiv hd1 hd3 eI a)
      (wireStarTotSpin I a α) =
    StarJoining.starSpinComp (CenterKind.qubit d hd1 hd3) (fun _ => a) α := by
  let e := wireStarEquiv hd1 hd3 eI a
  let c := CenterKind.qubit d hd1 hd3
  unfold wireStarTotSpin StarJoining.starSpinComp kronSum nodeSpinComp
  simp only [CenterKind.coreSpinComp]
  rw [reindex_add_eq]
  refine congrArg₂ (· + ·) ?_ ?_
  · ext ⟨q₁, g₁⟩ ⟨q₂, g₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, wireStarEquiv, Equiv.coe_fn_symm_mk]
    congr 1
    have hiff : (fun r i => g₁ ⟨eI r, i⟩) = (fun r i => g₂ ⟨eI r, i⟩) ↔ g₁ = g₂ := by
      constructor
      · intro h; funext ⟨r, i⟩
        have h' := congr_fun (congr_fun h (eI.symm r)) i
        simpa using h'
      · intro h; subst h; rfl
    by_cases hg : g₁ = g₂
    · rw [ite_eq_left (hiff.mpr hg), ite_eq_left hg]
    · rw [ite_eq_right (mt hiff.mp hg), ite_eq_right hg]
  · unfold genPiSum
    have hsum1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          ∑ r : I, genPiOpAt (κ := fun _ : I => ChainIdx a) r (chainSpinComp a α) =
        ∑ r : I, ∑ i : Fin a, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a i (cellSpinComp α)) := by
      ext ⟨q₁, f₁⟩ ⟨q₂, f₂⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, genPiOpAt, Matrix.of_apply,
        chainSpinComp_eq_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with hr
      · rw [Finset.mul_sum]
      · simp
    have hsum2 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          ∑ x : StarNode c (fun _ => a), nodeOpAt x (cellSpinComp α) =
        ∑ r : Fin c.deg, ∑ i : Fin a, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          nodeOpAt (⟨r, i⟩ : StarNode c (fun _ => a)) (cellSpinComp α) := by
      ext ⟨q₁, g₁⟩ ⟨q₂, g₂⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply]
      rw [Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
    rw [hsum1, reindex_sum_eq, hsum2]
    have hstep : ∀ r : I, Matrix.reindex e e (∑ i : Fin a, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a i (cellSpinComp α))) =
        ∑ i : Fin a, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          nodeOpAt (⟨eI r, i⟩ : StarNode c (fun _ => a)) (cellSpinComp α) := fun r => by
      rw [reindex_sum_eq]
      exact Finset.sum_congr rfl fun i _ => wireStarEquiv_cellOp hd1 hd3 eI a r i 1 (cellSpinComp α)
    refine (Finset.sum_congr rfl fun r _ => hstep r).trans ?_
    exact eI.sum_comp (fun r : Fin c.deg => ∑ i : Fin a, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
      nodeOpAt (⟨r, i⟩ : StarNode c (fun _ => a)) (cellSpinComp α))

lemma wireStarEquiv_starCenterPauli {I : Type*} [Fintype I] [DecidableEq I]
    {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (eI : I ≃ Fin (CenterKind.qubit d hd1 hd3).deg) (a : ℕ) (γ : Fin 4) :
    Matrix.reindex (wireStarEquiv hd1 hd3 eI a) (wireStarEquiv hd1 hd3 eI a)
      (starCenterPauli I a γ) =
    pauli1 γ ⊗ₖ (1 : Matrix (StarNode (CenterKind.qubit d hd1 hd3) (fun _ => a) → CellIdx) _ ℂ) := by
  ext ⟨q₁, g₁⟩ ⟨q₂, g₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, starCenterPauli,
    Matrix.kroneckerMap_apply, Matrix.one_apply, wireStarEquiv, Equiv.coe_fn_symm_mk]
  congr 1
  have hiff : (fun r i => g₁ ⟨eI r, i⟩) = (fun r i => g₂ ⟨eI r, i⟩) ↔ g₁ = g₂ := by
    constructor
    · intro h; funext ⟨r, i⟩
      have h' := congr_fun (congr_fun h (eI.symm r)) i; simpa using h'
    · intro h; subst h; rfl
  by_cases hg : g₁ = g₂
  · rw [ite_eq_left (hiff.mpr hg), ite_eq_left hg]
  · rw [ite_eq_right (mt hiff.mp hg), ite_eq_right hg]

/-- Exact `SU(2)`-equivariant inner star unitary `V_inner` mapping the 2-dim ground doublet of
    `starHam (CenterKind.qubit d hd1 hd3) true (fun _ => k)` onto `Fin 2 ⊗ |ω_k⟩`, where `ω_k` is a
    product of open-chain singlet ground states. -/
theorem exists_innerStarUnitary (h : BaseTraceHyp)
    (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (k : ℕ) (hk1 : 1 ≤ k) :
    let c := CenterKind.qubit d hd1 hd3
    let hH := StarJoining.starHam_isHermitian c true (fun _ => k) (fun _ => hk1)
    let E := hermGroundEnergy hH
    ∃ (V : Matrix (StarJoining.StarIdx c (fun _ => k)) (StarJoining.StarIdx c (fun _ => k)) ℂ)
      (ω_k : (StarNode c (fun _ => k) → CellIdx) → ℂ)
      (ψ_up ψ_dn : StarJoining.StarIdx c (fun _ => k) → ℂ),
      V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧
      (∀ α : Fin 3, starSpinComp c (fun _ => k) α * V = V * starSpinComp c (fun _ => k) α) ∧
      normSqG ω_k = 1 ∧
      (∀ α : Fin 3, nodeSpinComp (StarNode c (fun _ => k)) α *ᵥ ω_k = 0) ∧
      star ψ_up ⬝ᵥ ψ_up = 1 ∧ star ψ_dn ⬝ᵥ ψ_dn = 1 ∧ star ψ_up ⬝ᵥ ψ_dn = 0 ∧
      StarJoining.starHam c true (fun _ => k) (fun _ => hk1) *ᵥ ψ_up = ((E : ℝ) : ℂ) • ψ_up ∧
      StarJoining.starHam c true (fun _ => k) (fun _ => hk1) *ᵥ ψ_dn = ((E : ℝ) : ℂ) • ψ_dn ∧
      V * (TransferBuffer.ketBra ψ_up ψ_up + TransferBuffer.ketBra ψ_dn ψ_dn) * Vᴴ =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ TransferBuffer.ketBra ω_k ω_k := by
  intro c hH E
  obtain ⟨ψ_up, ψ_dn, hup_n, hdn_n, hupdn_0, hup_eig, hdn_eig,
    hS0_up, hS0_dn, hS1_up, hS1_dn, hS2_up, hS2_dn⟩ :=
    qubit_star_doublet_basis h d hd1 hd3 true (fun _ => k) (fun _ => hk1)
  obtain ⟨ψ_ch, hch_n, _, _, _, _, hch_sing⟩ := openChain_ground_singlet k hk1
  let ω_k : (StarNode c (fun _ => k) → CellIdx) → ℂ :=
    fun g => ∏ r : Fin c.deg, ψ_ch (fun i => g ⟨r, i⟩)
  let eArm : (StarNode c (fun _ => k) → CellIdx) ≃ (Fin c.deg → ChainIdx k) :=
    { toFun := fun g r i => g ⟨r, i⟩
      invFun := fun f ⟨r, i⟩ => f r i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hω_norm : normSqG ω_k = 1 := by
    unfold normSqG
    rw [← eArm.symm.sum_comp]
    have h1 : ∑ f : Fin c.deg → ChainIdx k, Complex.normSq (ω_k (eArm.symm f)) =
        ∑ f : Fin c.deg → ChainIdx k, ∏ r : Fin c.deg, Complex.normSq (ψ_ch (f r)) := by
      refine Finset.sum_congr rfl fun f _ => ?_
      simp [ω_k, eArm, map_prod]
    rw [h1, ← Fintype.prod_sum (fun (_ : Fin c.deg) (v : ChainIdx k) => Complex.normSq (ψ_ch v))]
    have hch_sum : ∑ v : ChainIdx k, Complex.normSq (ψ_ch v) = 1 := hch_n
    simp [hch_sum]
  have hω_dot : star ω_k ⬝ᵥ ω_k = 1 := by
    have hre : (star ω_k ⬝ᵥ ω_k).re = 1 := by rw [normSqG_eq_dotProduct_re, hω_norm]
    have him : (star ω_k ⬝ᵥ ω_k).im = 0 := by
      simp only [dotProduct, Pi.star_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
    exact Complex.ext (by simp [hre]) (by simp [him])
  have hω_sing : ∀ α : Fin 3, nodeSpinComp (StarNode c (fun _ => k)) α *ᵥ ω_k = 0 := by
    intro α; ext g
    simp only [nodeSpinComp, Matrix.sum_mulVec, Finset.sum_apply, Pi.zero_apply]
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun r _ => ?_
    have harm_eq : ∑ i : Fin k, (nodeOpAt (⟨r, i⟩ : StarNode c (fun _ => k)) (cellSpinComp α) *ᵥ ω_k) g =
        (∏ r' ∈ Finset.univ.erase r, ψ_ch (fun j => g ⟨r', j⟩)) *
          (chainSpinComp k α *ᵥ ψ_ch) (fun j => g ⟨r, j⟩) := by
      rw [chainSpinComp_eq_sum k α, Matrix.sum_mulVec, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mulVec, dotProduct, nodeOpAt, cellOpAt, Matrix.of_apply]
      rw [← eArm.symm.sum_comp]
      let g0 : Fin c.deg → ChainIdx k := eArm g
      let emb : ChainIdx k → (Fin c.deg → ChainIdx k) := Function.update g0 r
      rw [Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.image emb Finset.univ))]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun x _ => ?_
          have hcond : (∀ y : StarNode c (fun _ => k), y ≠ ⟨r, i⟩ → g y = (eArm.symm (emb x)) y) ↔
              (∀ j : Fin k, j ≠ i → g0 r j = x j) := by
            constructor
            · intro hall j hj
              have h := hall ⟨r, j⟩ (fun heq => hj (eq_of_heq (Sigma.mk.inj heq).2))
              simpa [g0, eArm, emb] using h
            · intro hall ⟨r', j⟩ hy
              by_cases hr' : r' = r
              · subst hr'
                have hj : j ≠ i := fun h => hy (by rw [h])
                simpa [g0, eArm, emb] using hall j hj
              · simp [g0, eArm, emb, hr']
          have hω_split : ω_k (eArm.symm (emb x)) =
              (∏ r' ∈ Finset.univ.erase r, ψ_ch (g0 r')) * ψ_ch x := by
            have hraw : ω_k (eArm.symm (emb x)) = ∏ r' : Fin c.deg, ψ_ch (emb x r') := rfl
            rw [hraw, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), mul_comm]
            congr 1
            · refine Finset.prod_congr rfl fun r' hr' => ?_
              simp [emb, Finset.ne_of_mem_erase hr']
            · simp [emb]
          have hcell_eq : (eArm.symm (emb x)) ⟨r, i⟩ = x i := by simp [eArm, emb]
          rw [hω_split, hcell_eq]
          change (if ∀ y : StarNode c (fun _ => k), y ≠ ⟨r, i⟩ → g y = (eArm.symm (emb x)) y
              then cellSpinComp α (g0 r i) (x i) else 0) * ((∏ r' ∈ Finset.univ.erase r, ψ_ch (g0 r')) * ψ_ch x) =
            (∏ r' ∈ Finset.univ.erase r, ψ_ch (g0 r')) *
              ((if ∀ j : Fin k, j ≠ i → g0 r j = x j then cellSpinComp α (g0 r i) (x i) else 0) * ψ_ch x)
          by_cases hc : ∀ j : Fin k, j ≠ i → g0 r j = x j
          · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]; ring
          · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc]; ring
        · intro x₁ _ x₂ _ h
          have := congr_fun h r; simpa [emb] using this
      · intro f _ hf
        have hnot : ¬ (∀ y : StarNode c (fun _ => k), y ≠ ⟨r, i⟩ → g y = (eArm.symm f) y) := by
          intro hall; apply hf
          refine Finset.mem_image.mpr ⟨f r, Finset.mem_univ _, ?_⟩
          funext r' j
          by_cases hr' : r' = r
          · subst hr'; simp [emb]
          · simp only [emb, Function.update_of_ne hr']
            exact hall ⟨r', j⟩ (fun heq => hr' (congrArg Sigma.fst heq))
        simp [hnot]
    rw [harm_eq, hch_sing α]; simp
  let e_up : StarJoining.StarIdx c (fun _ => k) → ℂ := fun p => (if p.1 = 0 then 1 else 0) * ω_k p.2
  let e_dn : StarJoining.StarIdx c (fun _ => k) → ℂ := fun p => (if p.1 = 1 then 1 else 0) * ω_k p.2
  have he_dot : star e_up ⬝ᵥ e_up = 1 ∧ star e_dn ⬝ᵥ e_dn = 1 ∧ star e_up ⬝ᵥ e_dn = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [dotProduct, Pi.star_apply, e_up, Fintype.sum_prod_type]
      simpa [dotProduct] using hω_dot
    · simp only [dotProduct, Pi.star_apply, e_dn, Fintype.sum_prod_type]
      simpa [dotProduct] using hω_dot
    · simp only [dotProduct, Pi.star_apply, e_up, e_dn, Fintype.sum_prod_type]
      simp
  have hSe_act : ∀ (α : Fin 3) (v : Fin 2 → ℂ),
      starSpinComp c (fun _ => k) α *ᵥ (fun p => v p.1 * ω_k p.2) =
      fun p => (spinHalfComp α *ᵥ v) p.1 * ω_k p.2 := fun α v => by
    ext ⟨q, g⟩
    unfold starSpinComp kronSum
    simp only [CenterKind.coreSpinComp, Matrix.add_mulVec, Pi.add_apply]
    have h1 : ((spinHalfComp α ⊗ₖ (1 : Matrix (StarNode c (fun _ => k) → CellIdx) _ ℂ)) *ᵥ
        fun p => v p.1 * ω_k p.2) (q, g) = (spinHalfComp α *ᵥ v) q * ω_k g := by
      simp only [mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [Finset.sum_eq_single g]
      · simp; ring
      · intro g' _ hg'; simp [Ne.symm hg']
      · intro hm; exact absurd (Finset.mem_univ g) hm
    have h2 : (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ nodeSpinComp (StarNode c (fun _ => k)) α) *ᵥ
        fun p => v p.1 * ω_k p.2) (q, g) = 0 := by
      simp only [mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single q]
      · simp only [↓reduceIte, one_mul]
        have hsing := congr_fun (hω_sing α) g
        simp only [mulVec, dotProduct, Pi.zero_apply] at hsing
        calc ∑ g' : StarNode c (fun _ => k) → CellIdx, nodeSpinComp (StarNode c (fun _ => k)) α g g' * (v q * ω_k g')
            = v q * ∑ g' : StarNode c (fun _ => k) → CellIdx, nodeSpinComp (StarNode c (fun _ => k)) α g g' * ω_k g' := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = v q * 0 := by rw [hsing]
          _ = 0 := mul_zero _
      · intro q' _ hq'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hq']
      · intro hm; exact absurd (Finset.mem_univ q) hm
    rw [h1, h2, add_zero]
  have hS0_eup : starSpinComp c (fun _ => k) 0 *ᵥ e_up = ((2 : ℂ)⁻¹) • e_dn := by
    rw [hSe_act 0 (fun q => if q = 0 then 1 else 0)]
    ext ⟨q, g⟩; fin_cases q <;> simp [e_dn, spinHalfComp, spinHalfX, mulVec, dotProduct]
  have hS0_edn : starSpinComp c (fun _ => k) 0 *ᵥ e_dn = ((2 : ℂ)⁻¹) • e_up := by
    rw [hSe_act 0 (fun q => if q = 1 then 1 else 0)]
    ext ⟨q, g⟩; fin_cases q <;> simp [e_up, spinHalfComp, spinHalfX, mulVec, dotProduct]
  have hS1_eup : starSpinComp c (fun _ => k) 1 *ᵥ e_up = (Complex.I * (2 : ℂ)⁻¹) • e_dn := by
    rw [hSe_act 1 (fun q => if q = 0 then 1 else 0)]
    ext ⟨q, g⟩; fin_cases q <;> simp [e_dn, spinHalfComp, spinHalfY, mulVec, dotProduct]
  have hS1_edn : starSpinComp c (fun _ => k) 1 *ᵥ e_dn = (-Complex.I * (2 : ℂ)⁻¹) • e_up := by
    rw [hSe_act 1 (fun q => if q = 1 then 1 else 0)]
    ext ⟨q, g⟩; fin_cases q <;> simp [e_up, spinHalfComp, spinHalfY, mulVec, dotProduct]
  have hS2_eup : starSpinComp c (fun _ => k) 2 *ᵥ e_up = ((2 : ℂ)⁻¹) • e_up := by
    rw [hSe_act 2 (fun q => if q = 0 then 1 else 0)]
    ext ⟨q, g⟩; fin_cases q <;> simp [e_up, spinHalfComp, spinHalfZ, mulVec, dotProduct]
  have hS2_edn : starSpinComp c (fun _ => k) 2 *ᵥ e_dn = (-(2 : ℂ)⁻¹) • e_dn := by
    rw [hSe_act 2 (fun q => if q = 1 then 1 else 0)]
    ext ⟨q, g⟩; fin_cases q <;> simp [e_dn, spinHalfComp, spinHalfZ, mulVec, dotProduct]
  let φ : Fin 2 × StarJoining.StarIdx c (fun _ => k) → ℂ :=
    fun p => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if p.1 = 0 then ψ_up p.2 else ψ_dn p.2)
  let ψ : Fin 2 × StarJoining.StarIdx c (fun _ => k) → ℂ :=
    fun p => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if p.1 = 0 then e_up p.2 else e_dn p.2)
  have hsqrt2_ns : Complex.normSq (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℝ) := by
    rw [map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
  have hφ_norm : normSqG φ = 1 := by
    unfold normSqG
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [φ, ↓reduceIte, h1ne0, Complex.normSq_mul, hsqrt2_ns, ← Finset.mul_sum]
    have hu : normSqG ψ_up = 1 := by rw [← normSqG_eq_dotProduct_re, hup_n]; simp
    have hd : normSqG ψ_dn = 1 := by rw [← normSqG_eq_dotProduct_re, hdn_n]; simp
    unfold normSqG at hu hd; linarith
  have hψ_norm : normSqG ψ = 1 := by
    unfold normSqG
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [ψ, ↓reduceIte, h1ne0, Complex.normSq_mul, hsqrt2_ns, ← Finset.mul_sum]
    have hu : normSqG e_up = 1 := by rw [← normSqG_eq_dotProduct_re, he_dot.1]; simp
    have hd : normSqG e_dn = 1 := by rw [← normSqG_eq_dotProduct_re, he_dot.2.1]; simp
    unfold normSqG at hu hd; linarith
  obtain ⟨W, hW1, hW2, hWcomm, hWerr⟩ := uhlmann_equivariant_unitary_gen φ ψ hφ_norm hψ_norm
  have hdot_symm : ∀ {u v : StarJoining.StarIdx c (fun _ => k) → ℂ}, star u ⬝ᵥ v = 0 → star v ⬝ᵥ u = 0 := by
    intro u v huv
    have h := congrArg star huv
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero] at h
    rw [← h]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hdnup_0 : star ψ_dn ⬝ᵥ ψ_up = 0 := hdot_symm hupdn_0
  have hedneup_0 : star e_dn ⬝ᵥ e_up = 0 := hdot_symm he_dot.2.2
  have hinv_mul : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← sq, sqrt2_sq_C]
  have hρ_eq : ptraceR (outer φ φ) = ptraceR (outer ψ ψ) := by
    ext i j
    simp only [ptraceR, outer, Matrix.of_apply, φ, ψ]
    have hfactor : ∀ (f g : StarJoining.StarIdx c (fun _ => k) → ℂ),
        ∑ b, (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * f b) * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * g b) =
          (2 : ℂ)⁻¹ * (star g ⬝ᵥ f) := fun f g => by
      simp only [star_mul', dotProduct, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      calc _ = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) * (star (g b) * f b) := by ring
        _ = (2 : ℂ)⁻¹ * (star (g b) * f b) := by rw [hinv_mul]
    fin_cases i <;> fin_cases j <;>
      simp only [↓reduceIte, h1ne0, Fin.zero_eta, Fin.mk_one, hfactor,
        hup_n, hdn_n, hupdn_0, hdnup_0, he_dot.1, he_dot.2.1, he_dot.2.2, hedneup_0]
  have hW_exact : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ W) *ᵥ φ = ψ := by
    rw [hρ_eq, sub_self] at hWerr
    have htr0 : traceNorm (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      have hle := traceNorm_herm_le_sqrt_card_mul_hsNorm (Matrix.isHermitian_zero (n := Fin 2) (α := ℂ))
      have hhs : hsNorm (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
        unfold hsNorm hsNormSq; simp
      rw [hhs, mul_zero] at hle
      exact le_antisymm hle (traceNorm_nonneg _)
    rw [htr0] at hWerr
    have h0 : normSqG (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ W) *ᵥ φ - ψ) = 0 :=
      le_antisymm hWerr (normSqG_nonneg _)
    ext x
    by_contra hx
    have hsub_ne : (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ W) *ᵥ φ - ψ) x ≠ 0 := sub_ne_zero.mpr hx
    have hpos : 0 < Complex.normSq ((((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ W) *ᵥ φ - ψ) x) :=
      Complex.normSq_pos.mpr hsub_ne
    have hle : Complex.normSq ((((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ W) *ᵥ φ - ψ) x) ≤
        normSqG (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ W) *ᵥ φ - ψ) :=
      Finset.single_le_sum (fun y _ => Complex.normSq_nonneg _) (Finset.mem_univ x)
    linarith
  have hW_up : W *ᵥ ψ_up = e_up := by
    ext b
    have h := congr_fun hW_exact (0, b)
    simp only [mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, ↓reduceIte, one_mul, h1ne0.symm, zero_mul, Finset.sum_const_zero, add_zero, φ, ψ] at h
    have hne : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne')
    have hmul : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (∑ x, W b x * ψ_up x) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * e_up b := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun q _ => ?_).trans h
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by ring
    exact mul_left_cancel₀ hne hmul
  have hW_dn : W *ᵥ ψ_dn = e_dn := by
    ext b
    have h := congr_fun hW_exact (1, b)
    simp only [mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, ↓reduceIte, one_mul, h1ne0, zero_mul, Finset.sum_const_zero, zero_add, φ, ψ] at h
    have hne : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne')
    have hmul : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (∑ x, W b x * ψ_dn x) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * e_dn b := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun q _ => ?_).trans h
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by ring
    exact mul_left_cancel₀ hne hmul
  have hM_eq : ptraceL (outer φ ψ) = ((2 : ℂ)⁻¹) • (outer ψ_up e_up + outer ψ_dn e_dn) := by
    ext b₁ b₂
    simp only [ptraceL, outer, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
      Fin.sum_univ_two, φ, ψ, ↓reduceIte, h1ne0, smul_eq_mul]
    have h1 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ψ_up b₁) * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * e_up b₂) =
        (2 : ℂ)⁻¹ * (ψ_up b₁ * star (e_up b₂)) := by
      rw [star_mul']
      calc _ = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) * (ψ_up b₁ * star (e_up b₂)) := by ring
        _ = _ := by rw [hinv_mul]
    have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ψ_dn b₁) * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * e_dn b₂) =
        (2 : ℂ)⁻¹ * (ψ_dn b₁ * star (e_dn b₂)) := by
      rw [star_mul']
      calc _ = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) * (ψ_dn b₁ * star (e_dn b₂)) := by ring
        _ = _ := by rw [hinv_mul]
    rw [h1, h2, mul_add]
  have hmul_outer : ∀ (G : Matrix (StarJoining.StarIdx c (fun _ => k)) _ ℂ)
      (hG : G.IsHermitian) (u v : StarJoining.StarIdx c (fun _ => k) → ℂ),
      G * outer u v = outer (G *ᵥ u) v ∧ outer u v * G = outer u (G *ᵥ v) := fun G hG u v => by
    constructor
    · ext i j
      simp only [Matrix.mul_apply, outer, Matrix.of_apply, mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    · ext i j
      simp only [Matrix.mul_apply, outer, Matrix.of_apply, mulVec, dotProduct, Finset.mul_sum,
        star_sum, star_mul']
      refine Finset.sum_congr rfl fun r _ => ?_
      have hGij : G r j = star (G j r) := by
        have h := congr_fun (congr_fun hG.eq r) j
        simpa [conjTranspose_apply] using h.symm
      rw [hGij]; ring
  have hS_comm_W : ∀ α : Fin 3, starSpinComp c (fun _ => k) α * W = W * starSpinComp c (fun _ => k) α := by
    intro α
    refine hWcomm (starSpinComp c (fun _ => k) α) (starSpinComp_isHermitian c (fun _ => k) α) ?_
    rw [hM_eq, Matrix.mul_smul, Matrix.smul_mul]
    refine congrArg (((2 : ℂ)⁻¹) • ·) ?_
    rw [Matrix.mul_add, Matrix.add_mul]
    have hmo := hmul_outer (starSpinComp c (fun _ => k) α) (starSpinComp_isHermitian c (fun _ => k) α)
    rw [(hmo ψ_up e_up).1, (hmo ψ_dn e_dn).1, (hmo ψ_up e_up).2, (hmo ψ_dn e_dn).2]
    fin_cases α
    · change outer (starSpinComp c (fun _ => k) 0 *ᵥ ψ_up) e_up +
          outer (starSpinComp c (fun _ => k) 0 *ᵥ ψ_dn) e_dn =
        outer ψ_up (starSpinComp c (fun _ => k) 0 *ᵥ e_up) +
          outer ψ_dn (starSpinComp c (fun _ => k) 0 *ᵥ e_dn)
      rw [hS0_up, hS0_dn, hS0_eup, hS0_edn]
      ext i j
      simp only [Matrix.add_apply, outer, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        star_mul', RCLike.star_def, map_inv₀, map_ofNat]
      ring
    · change outer (starSpinComp c (fun _ => k) 1 *ᵥ ψ_up) e_up +
          outer (starSpinComp c (fun _ => k) 1 *ᵥ ψ_dn) e_dn =
        outer ψ_up (starSpinComp c (fun _ => k) 1 *ᵥ e_up) +
          outer ψ_dn (starSpinComp c (fun _ => k) 1 *ᵥ e_dn)
      rw [hS1_up, hS1_dn, hS1_eup, hS1_edn]
      ext i j
      simp only [Matrix.add_apply, outer, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        star_mul', star_neg, RCLike.star_def, Complex.conj_I, map_inv₀, map_ofNat]
      ring
    · change outer (starSpinComp c (fun _ => k) 2 *ᵥ ψ_up) e_up +
          outer (starSpinComp c (fun _ => k) 2 *ᵥ ψ_dn) e_dn =
        outer ψ_up (starSpinComp c (fun _ => k) 2 *ᵥ e_up) +
          outer ψ_dn (starSpinComp c (fun _ => k) 2 *ᵥ e_dn)
      rw [hS2_up, hS2_dn, hS2_eup, hS2_edn]
      ext i j
      simp only [Matrix.add_apply, outer, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        star_mul', star_neg, RCLike.star_def, map_inv₀, map_ofNat]
      ring
  have hW_proj : W * (TransferBuffer.ketBra ψ_up ψ_up + TransferBuffer.ketBra ψ_dn ψ_dn) * Wᴴ =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ TransferBuffer.ketBra ω_k ω_k := by
    have hconj : ∀ u : StarJoining.StarIdx c (fun _ => k) → ℂ,
        W * TransferBuffer.ketBra u u * Wᴴ = TransferBuffer.ketBra (W *ᵥ u) (W *ᵥ u) := fun u => by
      ext i j
      simp only [Matrix.mul_apply, TransferBuffer.ketBra, outer, Matrix.of_apply, conjTranspose_apply, mulVec, dotProduct]
      rw [Finset.sum_mul, star_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum, star_mul']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by ring
    rw [Matrix.mul_add, Matrix.add_mul, hconj, hconj, hW_up, hW_dn]
    ext ⟨q₁, g₁⟩ ⟨q₂, g₂⟩
    simp only [Matrix.add_apply, TransferBuffer.ketBra, outer, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, e_up, e_dn]
    fin_cases q₁ <;> fin_cases q₂ <;> simp
  exact ⟨W, ω_k, ψ_up, ψ_dn, hW1, hW2, hS_comm_W, hω_norm, hω_sing,
    hup_n, hdn_n, hupdn_0, hup_eig, hdn_eig, hW_proj⟩

/-- Any rank-2 orthogonal projection `specFilterMat hA g` of `H - E • 1` equals
    `TransferBuffer.ketBra ψ₁ ψ₁ + TransferBuffer.ketBra ψ₂ ψ₂` for any two orthonormal ground eigenvectors. -/
lemma specFilterMat_eq_sum_two_ketBra {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {E g : ℝ}
    (hA : (H - ((E : ℝ) : ℂ) • 1).IsHermitian)
    (hP2 : specFilterMat hA g * specFilterMat hA g = specFilterMat hA g)
    (hPtr : (specFilterMat hA g).trace = 2)
    {ψ₁ ψ₂ : ι → ℂ} (h1 : star ψ₁ ⬝ᵥ ψ₁ = 1) (h2 : star ψ₂ ⬝ᵥ ψ₂ = 1) (h12 : star ψ₁ ⬝ᵥ ψ₂ = 0)
    (heig1 : H *ᵥ ψ₁ = ((E : ℝ) : ℂ) • ψ₁) (heig2 : H *ᵥ ψ₂ = ((E : ℝ) : ℂ) • ψ₂) :
    specFilterMat hA g = TransferBuffer.ketBra ψ₁ ψ₁ + TransferBuffer.ketBra ψ₂ ψ₂ := by
  set P := specFilterMat hA g
  set Q := TransferBuffer.ketBra ψ₁ ψ₁ + TransferBuffer.ketBra ψ₂ ψ₂
  have hPh : P.IsHermitian := specFilterMat_isHermitian hA g
  have h21 : star ψ₂ ⬝ᵥ ψ₁ = 0 := by
    have h := congrArg star h12
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero] at h
    rw [← h]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hQh : Q.IsHermitian := by
    ext i j
    simp only [Q, conjTranspose_apply, Matrix.add_apply, TransferBuffer.ketBra, outer, Matrix.of_apply,
      star_add, star_mul', star_star]
    ring
  have hQmul : ∀ u v : ι → ℂ, TransferBuffer.ketBra u u * TransferBuffer.ketBra v v =
      (star u ⬝ᵥ v) • TransferBuffer.ketBra u v := fun u v => by
    ext i j
    simp only [Matrix.mul_apply, TransferBuffer.ketBra, outer, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, dotProduct, Pi.star_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hQ2 : Q * Q = Q := by
    dsimp only [Q]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hQmul, hQmul, hQmul, hQmul,
      h1, h2, h12, h21]
    simp
  have hQtr : Q.trace = 2 := by
    have htr_kb : ∀ u : ι → ℂ, (TransferBuffer.ketBra u u).trace = star u ⬝ᵥ u := fun u => by
      simp only [Matrix.trace, Matrix.diag, TransferBuffer.ketBra, outer, Matrix.of_apply, dotProduct, Pi.star_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    dsimp only [Q]; rw [Matrix.trace_add, htr_kb, htr_kb, h1, h2]; norm_num
  have hP_fix : ∀ v : ι → ℂ, (H - ((E : ℝ) : ℂ) • 1) *ᵥ v = 0 → P *ᵥ v = v := by
    intro v hv
    set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
    have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hAD : Uᴴ *ᵥ ((H - ((E : ℝ) : ℂ) • 1) *ᵥ v) =
        Matrix.diagonal (fun k => ((hA.eigenvalues k : ℝ) : ℂ)) *ᵥ (Uᴴ *ᵥ v) := by
      have hsd := congrArg (fun M => Uᴴ *ᵥ (M *ᵥ v)) (herm_spectral_decomp hA)
      refine hsd.trans ?_
      change Uᴴ *ᵥ ((U * Matrix.diagonal (fun k => ((hA.eigenvalues k : ℝ) : ℂ)) * Uᴴ) *ᵥ v) = _
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
    rw [hv, Matrix.mulVec_zero] at hAD
    have hsupp : ∀ k : ι, hA.eigenvalues k ≠ 0 → (Uᴴ *ᵥ v) k = 0 := fun k hk => by
      have h := congr_fun hAD k
      simp only [Pi.zero_apply, Matrix.mulVec_diagonal] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (Complex.ofReal_ne_zero.mpr hk)
    have hDfix : Matrix.diagonal (fun k => ((specFilter g (hA.eigenvalues k) : ℝ) : ℂ)) *ᵥ (Uᴴ *ᵥ v) =
        Uᴴ *ᵥ v := by
      ext k; simp only [Matrix.mulVec_diagonal]
      by_cases hk : hA.eigenvalues k = 0
      · simp [hk, specFilter_zero]
      · rw [hsupp k hk, mul_zero]
    change (U * Matrix.diagonal (fun k => ((specFilter g (hA.eigenvalues k) : ℝ) : ℂ)) * Uᴴ) *ᵥ v = v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDfix, Matrix.mulVec_mulVec, hU1, one_mulVec]
  have hP1 : P *ᵥ ψ₁ = ψ₁ := hP_fix ψ₁ (by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, heig1, sub_self])
  have hP2' : P *ᵥ ψ₂ = ψ₂ := hP_fix ψ₂ (by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, heig2, sub_self])
  have hPQ : P * Q = Q := by
    have hmk : ∀ u : ι → ℂ, P * TransferBuffer.ketBra u u = TransferBuffer.ketBra (P *ᵥ u) u := fun u => by
      ext i j; simp only [Matrix.mul_apply, TransferBuffer.ketBra, outer, Matrix.of_apply, mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    dsimp only [Q]; rw [Matrix.mul_add, hmk, hmk, hP1, hP2']
  have hQP : Q * P = Q := by
    have h := congrArg Matrix.conjTranspose hPQ
    rw [Matrix.conjTranspose_mul, hQh.eq, hPh.eq] at h
    exact h
  have hdiff_sq : (P - Q)ᴴ * (P - Q) = P - Q := by
    rw [Matrix.conjTranspose_sub, hPh.eq, hQh.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hP2, hPQ, hQP, hQ2]
    abel
  have hhs0 : hsNormSq (P - Q) = 0 := by
    rw [hsNormSq_eq_trace_re, hdiff_sq, Matrix.trace_sub, hPtr, hQtr, sub_self, Complex.zero_re]
  exact sub_eq_zero.mp ((hsNormSq_eq_zero_iff (P - Q)).mp hhs0)

/-- Operator-norm invariance under unitary conjugation (`opNormBoundGen (U * A * Uᴴ) C`). -/
lemma opNormBoundGen_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A U : Matrix ι ι ℂ} {C : ℝ}
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (hA : opNormBoundGen A C) :
    opNormBoundGen (U * A * Uᴴ) C := by
  refine ⟨hA.1, fun v => ?_⟩
  have hU1' : Uᴴᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hU1
  have h1 : normSqG ((U * A * Uᴴ) *ᵥ v) = normSqG (A *ᵥ (Uᴴ *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact normSq_unitary_mulVec hU2 (A *ᵥ (Uᴴ *ᵥ v))
  have h2 : normSqG (Uᴴ *ᵥ v) = normSqG v := normSq_unitary_mulVec hU1' v
  rw [h1, ← h2]
  exact hA.2 (Uᴴ *ᵥ v)

/-- Operator-norm invariance under `Matrix.reindex e e`. -/
lemma opNormBoundGen_reindex {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e : ι₁ ≃ ι₂) {A : Matrix ι₁ ι₁ ℂ} {C : ℝ}
    (hA : opNormBoundGen A C) :
    opNormBoundGen (Matrix.reindex e e A) C := by
  refine ⟨hA.1, fun v => ?_⟩
  let w : ι₁ → ℂ := v ∘ e
  have hnw : normSqG w = normSqG v := by
    unfold normSqG w; exact e.sum_comp (fun x => Complex.normSq (v x))
  have hmul : normSqG ((Matrix.reindex e e A) *ᵥ v) = normSqG (A *ᵥ w) := by
    unfold normSqG
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, w, Function.comp_apply]
    exact e.sum_comp (fun j => A i (e.symm j) * v j) |>.symm.trans (Finset.sum_congr rfl fun j _ => by simp)
  rw [hmul, ← hnw]
  exact hA.2 w

/-- **Rank-2 Projection Trace Comparison**:
    If `P, Q` are Hermitian orthogonal projections of trace `2` with `opNormBoundGen (P - Q) ε`,
    and `opNormBoundGen X 1`, then BOTH:
    1. `‖(P * X).trace - (Q * X).trace‖ ≤ 4 * ε`, and
    2. `‖(P * X * P * X).trace - (Q * X * Q * X).trace‖ ≤ 4 * ε`! -/
lemma norm_trace_rank2_proj_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q X : Matrix ι ι ℂ} {ε : ℝ}
    (hPh : P.IsHermitian) (hP2 : P * P = P) (hPtr : P.trace = 2)
    (hQh : Q.IsHermitian) (hQ2 : Q * Q = Q) (hQtr : Q.trace = 2)
    (hPQ : opNormBoundGen (P - Q) ε) (hX : opNormBoundGen X 1) :
    ‖(P * X).trace - (Q * X).trace‖ ≤ 4 * ε ∧
    ‖(P * X * P * X).trace - (Q * X * Q * X).trace‖ ≤ 4 * ε := by
  have hP_hs : hsNorm P = Real.sqrt 2 := by
    unfold hsNorm; rw [hsNormSq_eq_trace_re, hPh.eq, hP2, hPtr]; norm_num
  have hQ_hs : hsNorm Q = Real.sqrt 2 := by
    unfold hsNorm; rw [hsNormSq_eq_trace_re, hQh.eq, hQ2, hQtr]; norm_num
  have hsqrt2_mul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hbound_P : ∀ M : Matrix ι ι ℂ, opNormBoundGen M ε → ‖(P * M).trace‖ ≤ 2 * ε := fun M hM => by
    have htr : (P * M).trace = (Pᴴ * (M * P)).trace := by
      calc (P * M).trace = ((P * P) * M).trace := by rw [hP2]
        _ = (P * (M * P)).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm P (P * M), Matrix.mul_assoc]
        _ = (Pᴴ * (M * P)).trace := by rw [hPh.eq]
    rw [htr]
    calc ‖(Pᴴ * (M * P)).trace‖
        ≤ hsNorm P * hsNorm (M * P) := norm_trace_conjTranspose_mul_le_hsNorm P (M * P)
      _ ≤ hsNorm P * (ε * hsNorm P) :=
            mul_le_mul_of_nonneg_left (hsNorm_mul_le_opNorm_left hM P) (hsNorm_nonneg P)
      _ = (Real.sqrt 2 * Real.sqrt 2) * ε := by rw [hP_hs]; ring
      _ = 2 * ε := by rw [hsqrt2_mul]
  have hbound_Q : ∀ M : Matrix ι ι ℂ, opNormBoundGen M ε → ‖(M * Q).trace‖ ≤ 2 * ε := fun M hM => by
    have htr : (M * Q).trace = (Qᴴ * (M * Q)).trace := by
      calc (M * Q).trace = (M * (Q * Q)).trace := by rw [hQ2]
        _ = (Q * (M * Q)).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (M * Q) Q]
        _ = (Qᴴ * (M * Q)).trace := by rw [hQh.eq]
    rw [htr]
    calc ‖(Qᴴ * (M * Q)).trace‖
        ≤ hsNorm Q * hsNorm (M * Q) := norm_trace_conjTranspose_mul_le_hsNorm Q (M * Q)
      _ ≤ hsNorm Q * (ε * hsNorm Q) :=
            mul_le_mul_of_nonneg_left (hsNorm_mul_le_opNorm_left hM Q) (hsNorm_nonneg Q)
      _ = (Real.sqrt 2 * Real.sqrt 2) * ε := by rw [hQ_hs]; ring
      _ = 2 * ε := by rw [hsqrt2_mul]
  have hPQ_id : P - Q = P * (P - Q) + (P - Q) * Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hP2, hQ2]; abel
  have hM1 : opNormBoundGen ((P - Q) * X) ε := by
    simpa only [mul_one] using opNormBoundGen_mul hPQ hX
  have hM2 : opNormBoundGen (X * (P - Q)) ε := by
    simpa only [one_mul] using opNormBoundGen_mul hX hPQ
  constructor
  · have htr1 : (P * X).trace - (Q * X).trace = (P * ((P - Q) * X)).trace + ((X * (P - Q)) * Q).trace := by
      calc (P * X).trace - (Q * X).trace
          = ((P - Q) * X).trace := by rw [← Matrix.trace_sub, ← Matrix.sub_mul]
        _ = ((P * (P - Q) + (P - Q) * Q) * X).trace := by rw [← hPQ_id]
        _ = (P * (P - Q) * X).trace + ((P - Q) * Q * X).trace := by rw [Matrix.add_mul, Matrix.trace_add]
        _ = (P * ((P - Q) * X)).trace + ((X * (P - Q)) * Q).trace := by
              rw [Matrix.mul_assoc P (P - Q) X, Matrix.trace_mul_comm ((P - Q) * Q) X, Matrix.mul_assoc X (P - Q) Q]
    rw [htr1]
    calc ‖(P * ((P - Q) * X)).trace + ((X * (P - Q)) * Q).trace‖
        ≤ ‖(P * ((P - Q) * X)).trace‖ + ‖((X * (P - Q)) * Q).trace‖ := norm_add_le _ _
      _ ≤ 2 * ε + 2 * ε := add_le_add (hbound_P _ hM1) (hbound_Q _ hM2)
      _ = 4 * ε := by ring
  · have hM3 : opNormBoundGen (X * (P - Q) * X) ε := by
      simpa only [mul_one] using opNormBoundGen_mul hM2 hX
    have htr2 : (P * X * P * X).trace - (Q * X * Q * X).trace =
        (P * (X * (P - Q) * X)).trace + ((X * (P - Q) * X) * Q).trace := by
      have halg : (P - Q) * X * P * X + Q * X * (P - Q) * X = P * X * P * X - Q * X * Q * X := by
        calc (P - Q) * X * P * X + Q * X * (P - Q) * X
            = (P * X * P * X - Q * X * P * X) + (Q * X * P * X - Q * X * Q * X) := by
                rw [Matrix.sub_mul P Q X, Matrix.sub_mul (P * X) (Q * X) P, Matrix.sub_mul (P * X * P) (Q * X * P) X,
                  Matrix.mul_sub (Q * X) P Q, Matrix.sub_mul (Q * X * P) (Q * X * Q) X]
          _ = P * X * P * X - Q * X * Q * X := sub_add_sub_cancel _ _ _
      have h1 : (P * X * P * X).trace - (Q * X * Q * X).trace =
          ((P - Q) * X * P * X).trace + (Q * X * (P - Q) * X).trace := by
        rw [← Matrix.trace_add, halg, Matrix.trace_sub]
      rw [h1]
      refine congrArg₂ (· + ·) ?_ ?_
      · calc ((P - Q) * X * P * X).trace
            = (((P - Q) * X) * (P * X)).trace := by rw [Matrix.mul_assoc ((P - Q) * X) P X]
          _ = ((P * X) * ((P - Q) * X)).trace := Matrix.trace_mul_comm _ _
          _ = (P * (X * (P - Q) * X)).trace := by
                rw [Matrix.mul_assoc P X ((P - Q) * X), Matrix.mul_assoc X (P - Q) X]
      · calc (Q * X * (P - Q) * X).trace
            = (Q * (X * (P - Q) * X)).trace := by
                rw [Matrix.mul_assoc Q X (P - Q), Matrix.mul_assoc Q (X * (P - Q)) X]
          _ = ((X * (P - Q) * X) * Q).trace := Matrix.trace_mul_comm _ _
    rw [htr2]
    calc ‖(P * (X * (P - Q) * X)).trace + ((X * (P - Q) * X) * Q).trace‖
        ≤ ‖(P * (X * (P - Q) * X)).trace‖ + ‖((X * (P - Q) * X) * Q).trace‖ := norm_add_le _ _
      _ ≤ 2 * ε + 2 * ε := add_le_add (hbound_P _ hM3) (hbound_Q _ hM3)
      _ = 4 * ε := by ring

private lemma starSpinComp_cut_split {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (L : Fin (CenterKind.qubit d hd1 hd3).deg → ℕ) (m : ℕ)
    (hm : ∀ r : Fin (CenterKind.qubit d hd1 hd3).deg, m ≤ L r) (α : Fin 3) :
    let c := CenterKind.qubit d hd1 hd3
    Matrix.reindex (starCutEquiv c L m hm) (starCutEquiv c L m hm) (starSpinComp c L α) =
      kronSum (starSpinComp c (fun _ => m) α) (depSum fun r : Fin c.deg => chainSpinComp (L r - m) α) := by
  intro c
  let ecm := starCutEquiv c L m hm
  ext ⟨⟨q₁, f₁⟩, t₁⟩ ⟨⟨q₂, f₂⟩, t₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, starSpinComp, kronSum, nodeSpinComp,
    depSum, depOpAt, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.sum_apply, Matrix.of_apply, CenterKind.coreSpinComp]
  have hcore1 : (ecm.symm ((q₁, f₁), t₁)).1 = q₁ := rfl
  have hcore2 : (ecm.symm ((q₂, f₂), t₂)).1 = q₂ := rfl
  have htail_iff : (ecm.symm ((q₁, f₁), t₁)).2 = (ecm.symm ((q₂, f₂), t₂)).2 ↔ (f₁ = f₂ ∧ t₁ = t₂) := by
    constructor
    · intro h
      have hsame : ecm.symm ((q₁, f₁), t₁) = ecm.symm ((q₁, f₂), t₂) := Prod.ext rfl h
      have heq := Prod.mk.inj (ecm.symm.injective hsame)
      exact ⟨(Prod.mk.inj heq.1).2, heq.2⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have hcore_term : spinHalfComp α q₁ q₂ *
        (if (ecm.symm ((q₁, f₁), t₁)).2 = (ecm.symm ((q₂, f₂), t₂)).2 then 1 else 0) =
      spinHalfComp α q₁ q₂ * (if f₁ = f₂ then 1 else 0) * (if t₁ = t₂ then 1 else 0) := by
    by_cases hf : f₁ = f₂ <;> by_cases ht : t₁ = t₂
    · rw [ite_eq_left (htail_iff.mpr ⟨hf, ht⟩), ite_eq_left hf, ite_eq_left ht]; ring
    · rw [ite_eq_right (fun h => ht (htail_iff.mp h).2), ite_eq_right ht]; ring
    · rw [ite_eq_right (fun h => hf (htail_iff.mp h).1), ite_eq_right hf]; ring
    · rw [ite_eq_right (fun h => hf (htail_iff.mp h).1), ite_eq_right hf]; ring
  have hnode_term : (∑ x : StarNode c L,
        nodeOpAt x (cellSpinComp α) (ecm.symm ((q₁, f₁), t₁)).2 (ecm.symm ((q₂, f₂), t₂)).2) =
      (∑ x : StarNode c (fun _ => m), nodeOpAt x (cellSpinComp α) f₁ f₂) * (if t₁ = t₂ then 1 else 0) +
      (if f₁ = f₂ then 1 else 0) *
        (∑ r : Fin c.deg, if ∀ j : Fin c.deg, j ≠ r → t₁ j = t₂ j then chainSpinComp (L r - m) α (t₁ r) (t₂ r) else 0) := by
    rw [Fintype.sum_sigma, Fintype.sum_sigma, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsplit_len : m + (L r - m) = L r := by have := hm r; omega
    have hre_sum := ((finCongr hsplit_len).sum_comp (fun i : Fin (L r) =>
      nodeOpAt (⟨r, i⟩ : StarNode c L) (cellSpinComp α)
        (ecm.symm ((q₁, f₁), t₁)).2 (ecm.symm ((q₂, f₂), t₂)).2)).symm
    rw [hre_sum, Fin.sum_univ_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hidx_eq : finCongr hsplit_len (Fin.castAdd (L r - m) i) = ⟨i.val, by have := hm r; omega⟩ :=
        Fin.ext rfl
      rw [hidx_eq]
      have hiff : (∀ x : StarNode c L, x ≠ ⟨r, ⟨i.val, by have := hm r; omega⟩⟩ →
            (ecm.symm ((q₁, f₁), t₁)).2 x = (ecm.symm ((q₂, f₂), t₂)).2 x) ↔
          ((∀ x : StarNode c (fun _ => m), x ≠ ⟨r, i⟩ → f₁ x = f₂ x) ∧ t₁ = t₂) := by
        constructor
        · intro hall
          refine ⟨fun ⟨r', j⟩ hx => ?_, funext fun r' => funext fun j => ?_⟩
          · have hj_lt : j.val < m := j.isLt
            have h := hall ⟨r', ⟨j.val, by have := hm r'; omega⟩⟩ (fun heq => hx (by
              have h1 := congrArg Sigma.fst heq; dsimp at h1; subst h1
              have h2 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj heq).2); dsimp at h2
              exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))))
            simpa [ecm, starCutEquiv, dite_eq_left hj_lt] using h
          · have hge : ¬ (m + j.val < m) := by omega
            have hj_lt : j.val < L r' - m := j.isLt
            have h := hall ⟨r', ⟨m + j.val, by have := hm r'; omega⟩⟩ (fun heq => by
              have h1 := congrArg Sigma.fst heq; dsimp at h1; subst h1
              have h2 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj heq).2); dsimp at h2; omega)
            simp only [ecm, starCutEquiv, Equiv.coe_fn_symm_mk, dite_eq_right hge] at h
            have hj : (⟨m + j.val - m, by have := hm r'; omega⟩ : Fin (L r' - m)) = j :=
              Fin.ext (by dsimp; omega)
            simpa [hj] using h
        · rintro ⟨hf, rfl⟩ ⟨r', j⟩ hx
          simp only [ecm, starCutEquiv, Equiv.coe_fn_symm_mk]
          split_ifs with hlt
          · exact hf ⟨r', ⟨j.val, hlt⟩⟩ (fun heq => hx (by
              have h1 := congrArg Sigma.fst heq; dsimp at h1; subst h1
              have h2 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj heq).2); dsimp at h2
              exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))))
          · rfl
      have hv1 : (ecm.symm ((q₁, f₁), t₁)).2 ⟨r, ⟨i.val, by have := hm r; omega⟩⟩ = f₁ ⟨r, i⟩ := by
        simp [ecm, starCutEquiv]
      have hv2 : (ecm.symm ((q₂, f₂), t₂)).2 ⟨r, ⟨i.val, by have := hm r; omega⟩⟩ = f₂ ⟨r, i⟩ := by
        simp [ecm, starCutEquiv]
      simp only [nodeOpAt, Matrix.of_apply, hv1, hv2]
      by_cases hf : ∀ x : StarNode c (fun _ => m), x ≠ ⟨r, i⟩ → f₁ x = f₂ x
      · by_cases ht : t₁ = t₂
        · rw [ite_eq_left (hiff.mpr ⟨hf, ht⟩), ite_eq_left hf, ite_eq_left ht, mul_one]
        · rw [ite_eq_right (fun h => ht (hiff.mp h).2), ite_eq_right ht, mul_zero]
      · rw [ite_eq_right (fun h => hf (hiff.mp h).1), ite_eq_right hf, zero_mul]
    · rw [chainSpinComp_eq_sum (L r - m) α, Matrix.sum_apply]
      have hmul_sum : (if f₁ = f₂ then (1 : ℂ) else 0) *
            (if ∀ j : Fin c.deg, j ≠ r → t₁ j = t₂ j then ∑ i : Fin (L r - m), cellOpAt (L r - m) i (cellSpinComp α) (t₁ r) (t₂ r) else 0) =
          ∑ i : Fin (L r - m),
            (if f₁ = f₂ then (1 : ℂ) else 0) *
            (if ∀ j : Fin c.deg, j ≠ r → t₁ j = t₂ j then cellOpAt (L r - m) i (cellSpinComp α) (t₁ r) (t₂ r) else 0) := by
        by_cases hf : f₁ = f₂ <;> by_cases ht : ∀ j : Fin c.deg, j ≠ r → t₁ j = t₂ j <;> simp [hf, ht]
      rw [hmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_lt : i.val < L r - m := i.isLt
      have hidx_eq : finCongr hsplit_len (Fin.natAdd m i) = ⟨m + i.val, by have := hm r; omega⟩ :=
        Fin.ext rfl
      rw [hidx_eq]
      have hge : ¬ (m + i.val < m) := by omega
      have hv1 : (ecm.symm ((q₁, f₁), t₁)).2 ⟨r, ⟨m + i.val, by have := hm r; omega⟩⟩ = t₁ r i := by
        simp only [ecm, starCutEquiv, Equiv.coe_fn_symm_mk, dite_eq_right hge]
        exact congrArg (t₁ r) (Fin.ext (by dsimp; omega))
      have hv2 : (ecm.symm ((q₂, f₂), t₂)).2 ⟨r, ⟨m + i.val, by have := hm r; omega⟩⟩ = t₂ r i := by
        simp only [ecm, starCutEquiv, Equiv.coe_fn_symm_mk, dite_eq_right hge]
        exact congrArg (t₂ r) (Fin.ext (by dsimp; omega))
      have hiff : (∀ x : StarNode c L, x ≠ ⟨r, ⟨m + i.val, by have := hm r; omega⟩⟩ →
            (ecm.symm ((q₁, f₁), t₁)).2 x = (ecm.symm ((q₂, f₂), t₂)).2 x) ↔
          (f₁ = f₂ ∧ (∀ j : Fin c.deg, j ≠ r → t₁ j = t₂ j) ∧ (∀ j : Fin (L r - m), j ≠ i → t₁ r j = t₂ r j)) := by
        constructor
        · intro hall
          refine ⟨funext fun ⟨r', j⟩ => ?_, fun r' hr' => funext fun j => ?_, fun j hj => ?_⟩
          · have hj_lt : j.val < m := j.isLt
            have h := hall ⟨r', ⟨j.val, by have := hm r'; omega⟩⟩ (fun heq => by
              have h1 := congrArg Sigma.fst heq; dsimp at h1; subst h1
              have h2 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj heq).2); dsimp at h2; omega)
            simpa [ecm, starCutEquiv, dite_eq_left hj_lt] using h
          · have hge' : ¬ (m + j.val < m) := by omega
            have hj_lt : j.val < L r' - m := j.isLt
            have h := hall ⟨r', ⟨m + j.val, by have := hm r'; omega⟩⟩ (fun heq => hr' (congrArg Sigma.fst heq))
            simp only [ecm, starCutEquiv, Equiv.coe_fn_symm_mk, dite_eq_right hge'] at h
            have hj' : (⟨m + j.val - m, by have := hm r'; omega⟩ : Fin (L r' - m)) = j :=
              Fin.ext (by dsimp; omega)
            simpa [hj'] using h
          · have hge' : ¬ (m + j.val < m) := by omega
            have hj_lt : j.val < L r - m := j.isLt
            have h := hall ⟨r, ⟨m + j.val, by have := hm r; omega⟩⟩ (fun heq => hj (by
              have h2 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj heq).2); dsimp at h2; exact Fin.ext (by omega)))
            simp only [ecm, starCutEquiv, Equiv.coe_fn_symm_mk, dite_eq_right hge'] at h
            have hj' : (⟨m + j.val - m, by have := hm r; omega⟩ : Fin (L r - m)) = j :=
              Fin.ext (by dsimp; omega)
            simpa [hj'] using h
        · rintro ⟨rfl, htr, htj⟩ ⟨r', j⟩ hx
          simp only [ecm, starCutEquiv, Equiv.coe_fn_symm_mk]
          split_ifs with hlt
          · rfl
          · by_cases hr' : r' = r
            · subst hr'
              have hj_lt : j.val < L r' := j.isLt
              refine htj ⟨j.val - m, by omega⟩ (fun heq => hx ?_)
              have hval := congrArg Fin.val heq; dsimp at hval
              exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
            · exact congr_fun (htr r' hr') _
      simp only [nodeOpAt, cellOpAt, Matrix.of_apply, hv1, hv2]
      by_cases hf : f₁ = f₂
      · by_cases htr : ∀ j : Fin c.deg, j ≠ r → t₁ j = t₂ j
        · by_cases htj : ∀ j : Fin (L r - m), j ≠ i → t₁ r j = t₂ r j
          · rw [ite_eq_left (hiff.mpr ⟨hf, htr, htj⟩), ite_eq_left hf, ite_eq_left htr, ite_eq_left htj, one_mul]
          · rw [ite_eq_right (fun h => htj (hiff.mp h).2.2), ite_eq_left hf, ite_eq_left htr, ite_eq_right htj, mul_zero]
        · rw [ite_eq_right (fun h => htr (hiff.mp h).2.1), ite_eq_left hf, ite_eq_right htr, mul_zero]
      · rw [ite_eq_right (fun h => hf (hiff.mp h).1), ite_eq_right hf, zero_mul]
  rw [hcore1, hcore2, hcore_term, hnode_term]
  dsimp only [c]
  by_cases hq : q₁ = q₂ <;> by_cases hf : f₁ = f₂ <;> by_cases ht : t₁ = t₂ <;>
    simp [hq, hf, ht]; ring

open Classical in
/-- **Universal Local Star Coordinate Change Family (Section 6.1)**:
    Depends ONLY on `h : BaseTraceHyp` (independent of graph size `N`, wire lengths `L`,
    `B/L`, and stub ratio `K_ξ`).
    For every degree `d ∈ {1, 2, 3}` and stub length `a ≥ a_star0`, yields an `SU(2)`-equivariant
    unitary `U_std` on `StarJoining.StarIdx (CenterKind.qubit d) (fun _ => a)` whose extension
    `U_std ⊗ 1` to the reference `2 * a`-arm star maps its exact rank-2 ground projector to within
    `C_star * exp(-c_star * a)` (in operator norm) of `1_{Fin 2} ⊗ |ω_{2a}⟩⟨ω_{2a}|`! -/
theorem exists_localStarUnitary_std (h : BaseTraceHyp) :
    ∃ (c_star C_star g_star_ref : ℝ) (a_star0 : ℕ) (_ : 0 < c_star) (_ : 0 < C_star)
      (_ : 0 < g_star_ref) (ha0 : 48 ≤ a_star0),
      ∃ (U_std : ∀ (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (a : ℕ), a_star0 ≤ a →
          Matrix (StarJoining.StarIdx (CenterKind.qubit d hd1 hd3) (fun _ => a))
                 (StarJoining.StarIdx (CenterKind.qubit d hd1 hd3) (fun _ => a)) ℂ),
        ∀ (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (a : ℕ) (ha : a_star0 ≤ a),
          let c := CenterKind.qubit d hd1 hd3
          let U := U_std d hd1 hd3 a ha
          have ha2 : 1 ≤ 2 * a := by omega
          let L2 : Fin c.deg → ℕ := fun _ => 2 * a
          let hH2 := StarJoining.starHam_isHermitian c true L2 (fun _ => ha2)
          let E2 := hermGroundEnergy hH2
          have hA2 : (StarJoining.starHam c true L2 (fun _ => ha2) - ((E2 : ℝ) : ℂ) • 1).IsHermitian := by
            rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
              hH2.eq, RCLike.star_def, Complex.conj_ofReal]
          let ec := starCutEquiv c L2 a (fun _ => by dsimp [L2]; omega)
          let U2 : Matrix (StarJoining.StarIdx c L2) (StarJoining.StarIdx c L2) ℂ :=
            Matrix.reindex ec.symm ec.symm (U ⊗ₖ (1 : Matrix (StarTailIdx c L2 a) (StarTailIdx c L2 a) ℂ))
          U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
          (∀ α : Fin 3, starSpinComp c (fun _ => a) α * U = U * starSpinComp c (fun _ => a) α) ∧
          (Finset.univ.filter fun i : StarJoining.StarIdx c L2 => hH2.eigenvalues i = E2).card = 2 ∧
          (∀ i : StarJoining.StarIdx c L2, hH2.eigenvalues i = E2 ∨ E2 + g_star_ref ≤ hH2.eigenvalues i) ∧
          specFilterMat hA2 g_star_ref * specFilterMat hA2 g_star_ref = specFilterMat hA2 g_star_ref ∧
          (specFilterMat hA2 g_star_ref).trace = 2 ∧
          ∃ ω2 : (StarNode c L2 → CellIdx) → ℂ,
            normSqG ω2 = 1 ∧
            opNormBoundGen
              (U2 * specFilterMat hA2 g_star_ref * U2ᴴ -
                (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ TransferBuffer.ketBra ω2 ω2)
              (C_star * Real.exp (-c_star * (a : ℝ))) := by
  obtain ⟨c_cut, g_cut, C_cut, p_cut, hc_cut, hg_cut, _, hC_cut, hp_cut, hcut⟩ :=
    star_single_cut_step h 32 (by norm_num)
  obtain ⟨g_iso, _, hg_iso, _, hiso⟩ := isolated_star_uniform_gap_and_overlap h 1 le_rfl
  let g_ref : ℝ := min g_cut g_iso
  have hg_ref_pos : 0 < g_ref := lt_min hg_cut hg_iso
  let c_star : ℝ := c_cut / 16
  have hc_star_pos : 0 < c_star := by positivity
  let C_star : ℝ := C_cut / g_ref
  have hC_star_pos : 0 < C_star := div_pos hC_cut hg_ref_pos
  let a_star0 : ℕ := max 48 (12 * p_cut + 24)
  have ha0_48 : 48 ≤ a_star0 := le_max_left _ _
  have hbuild : ∀ (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (a : ℕ) (ha : a_star0 ≤ a),
      let c := CenterKind.qubit d hd1 hd3
      have ha2 : 1 ≤ 2 * a := by omega
      let L2 : Fin c.deg → ℕ := fun _ => 2 * a
      let hH2 := StarJoining.starHam_isHermitian c true L2 (fun _ => ha2)
      let E2 := hermGroundEnergy hH2
      have hA2 : (StarJoining.starHam c true L2 (fun _ => ha2) - ((E2 : ℝ) : ℂ) • 1).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
          hH2.eq, RCLike.star_def, Complex.conj_ofReal]
      let ec := starCutEquiv c L2 a (fun _ => by dsimp [L2]; omega)
      ∃ U : Matrix (StarJoining.StarIdx c (fun _ => a)) (StarJoining.StarIdx c (fun _ => a)) ℂ,
        let U2 : Matrix (StarJoining.StarIdx c L2) (StarJoining.StarIdx c L2) ℂ :=
          Matrix.reindex ec.symm ec.symm (U ⊗ₖ (1 : Matrix (StarTailIdx c L2 a) (StarTailIdx c L2 a) ℂ))
        U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
        (∀ α : Fin 3, starSpinComp c (fun _ => a) α * U = U * starSpinComp c (fun _ => a) α) ∧
        (Finset.univ.filter fun i : StarJoining.StarIdx c L2 => hH2.eigenvalues i = E2).card = 2 ∧
        (∀ i : StarJoining.StarIdx c L2, hH2.eigenvalues i = E2 ∨ E2 + g_ref ≤ hH2.eigenvalues i) ∧
        specFilterMat hA2 g_ref * specFilterMat hA2 g_ref = specFilterMat hA2 g_ref ∧
        (specFilterMat hA2 g_ref).trace = 2 ∧
        ∃ ω2 : (StarNode c L2 → CellIdx) → ℂ,
          normSqG ω2 = 1 ∧
          opNormBoundGen
            (U2 * specFilterMat hA2 g_ref * U2ᴴ -
              (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ TransferBuffer.ketBra ω2 ω2)
            (C_star * Real.exp (-c_star * (a : ℝ))) := by
    intro d hd1 hd3 a ha c ha2 L2 hH2 E2 hA2 ec
    have ha48 : 48 ≤ a := le_trans ha0_48 ha
    have ha_p : 12 * p_cut + 24 ≤ a := le_trans (le_max_right _ _) ha
    let k : ℕ := a / 2
    let p : ℕ := k / 6
    have hk1 : 1 ≤ k := by dsimp [k]; omega
    have hp_ge : p_cut ≤ p := by dsimp [p, k]; omega
    have hLp : ∀ r : Fin c.deg, k + 3 * p + 1 ≤ L2 r := fun _ => by dsimp [L2, k, p]; omega
    have hLlen : ∀ r : Fin c.deg, (L2 r : ℝ) ≤ 32 * (p : ℝ) := fun _ => by
      have hnat : 2 * a ≤ 32 * p := by dsimp [p, k]; omega
      exact_mod_cast hnat
    obtain ⟨W_star, ω_tail, hWs1, hWs2, hWs_spin, hWs_in, _, hωt_norm, _, hWs_filt⟩ :=
      hcut c L2 (fun _ => ha2) k hp_ge hLp hLlen
    have hkp1_a : k + p + 1 ≤ a := by dsimp [k, p]; omega
    obtain ⟨W_stub, hWstub_eq⟩ := hWs_in a (fun _ => by dsimp [L2]; omega) hkp1_a
    have htail_ne : Nonempty (StarTailIdx c L2 a) := ⟨fun _ _ => (0, 0, 0)⟩
    let t0 : StarTailIdx c L2 a := Classical.arbitrary _
    have hWstub1 : W_stub * W_stubᴴ = 1 := by
      have h1 : Matrix.reindex ec ec (W_star * W_starᴴ) =
          (1 : Matrix (StarJoining.StarIdx c (fun _ => a)) _ ℂ) ⊗ₖ
          (1 : Matrix (StarTailIdx c L2 a) (StarTailIdx c L2 a) ℂ) := by
        rw [hWs1, reindex_one_eq, Matrix.one_kronecker_one]
      rw [reindex_mul_eq, reindex_conjTranspose_eq, hWstub_eq, Matrix.conjTranspose_kronecker,
        conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one] at h1
      ext i j
      have h2 := congr_fun (congr_fun h1 (i, t0)) (j, t0)
      simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using h2
    have hWstub2 : W_stubᴴ * W_stub = 1 := by
      have h1 : Matrix.reindex ec ec (W_starᴴ * W_star) =
          (1 : Matrix (StarJoining.StarIdx c (fun _ => a)) _ ℂ) ⊗ₖ
          (1 : Matrix (StarTailIdx c L2 a) (StarTailIdx c L2 a) ℂ) := by
        rw [hWs2, reindex_one_eq, Matrix.one_kronecker_one]
      rw [reindex_mul_eq, reindex_conjTranspose_eq, hWstub_eq, Matrix.conjTranspose_kronecker,
        conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one] at h1
      ext i j
      have h2 := congr_fun (congr_fun h1 (i, t0)) (j, t0)
      simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using h2
    have hWstub_spin : ∀ α : Fin 3, starSpinComp c (fun _ => a) α * W_stub = W_stub * starSpinComp c (fun _ => a) α := by
      intro α
      have h1 := congrArg (Matrix.reindex ec ec) (hWs_spin α)
      rw [reindex_mul_eq, reindex_mul_eq, hWstub_eq,
        starSpinComp_cut_split hd1 hd3 L2 a (fun _ => by dsimp [L2]; omega) α] at h1
      ext i j
      have h2 := congr_fun (congr_fun h1 (i, t0)) (j, t0)
      simp only [kronSum, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.add_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, ↓reduceIte, mul_one] at h2
      exact add_right_cancel h2
    obtain ⟨V_in, ω_k, ψ_up, ψ_dn, hV1, hV2, hV_spin, hωk_norm, _, hup_n, hdn_n, hupdn_0,
      hup_eig, hdn_eig, hV_proj⟩ := exists_innerStarUnitary h d hd1 hd3 k hk1
    let ec_ak := starCutEquiv c (fun _ => a) k (fun _ => by dsimp [k]; omega)
    let V_ext : Matrix (StarJoining.StarIdx c (fun _ => a)) (StarJoining.StarIdx c (fun _ => a)) ℂ :=
      Matrix.reindex ec_ak.symm ec_ak.symm
        (V_in ⊗ₖ (1 : Matrix (StarTailIdx c (fun _ => a) k) (StarTailIdx c (fun _ => a) k) ℂ))
    have hVe1 : V_ext * V_extᴴ = 1 := by
      dsimp only [V_ext]
      rw [← reindex_conjTranspose_eq, ← reindex_mul_eq, Matrix.conjTranspose_kronecker, conjTranspose_one,
        ← Matrix.mul_kronecker_mul, hV1, Matrix.mul_one, Matrix.one_kronecker_one, reindex_one_eq]
    have hVe2 : V_extᴴ * V_ext = 1 := by
      dsimp only [V_ext]
      rw [← reindex_conjTranspose_eq, ← reindex_mul_eq, Matrix.conjTranspose_kronecker, conjTranspose_one,
        ← Matrix.mul_kronecker_mul, hV2, Matrix.mul_one, Matrix.one_kronecker_one, reindex_one_eq]
    have hVe_spin : ∀ α : Fin 3, starSpinComp c (fun _ => a) α * V_ext = V_ext * starSpinComp c (fun _ => a) α := by
      intro α
      apply (Matrix.reindex ec_ak ec_ak).injective
      rw [reindex_mul_eq, reindex_mul_eq,
        starSpinComp_cut_split hd1 hd3 (fun _ => a) k (fun _ => by dsimp [k]; omega) α]
      have hVe_re : Matrix.reindex ec_ak ec_ak V_ext =
          V_in ⊗ₖ (1 : Matrix (StarTailIdx c (fun _ => a) k) _ ℂ) := by
        dsimp only [V_ext]; ext p q; simp
      rw [hVe_re]
      unfold kronSum
      rw [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hV_spin α]
    let U : Matrix (StarJoining.StarIdx c (fun _ => a)) (StarJoining.StarIdx c (fun _ => a)) ℂ :=
      V_ext * W_stubᴴ
    have hU1 : U * Uᴴ = 1 := by
      dsimp only [U]
      rw [Matrix.conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc W_stubᴴ, hWstub2, Matrix.one_mul, hVe1]
    have hU2 : Uᴴ * U = 1 := by
      dsimp only [U]
      rw [Matrix.conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc V_extᴴ, hVe2, Matrix.one_mul, hWstub1]
    have hU_spin : ∀ α : Fin 3, starSpinComp c (fun _ => a) α * U = U * starSpinComp c (fun _ => a) α := by
      intro α
      have hWsH : starSpinComp c (fun _ => a) α * W_stubᴴ = W_stubᴴ * starSpinComp c (fun _ => a) α := by
        have h := congrArg Matrix.conjTranspose (hWstub_spin α)
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (starSpinComp_isHermitian c (fun _ => a) α).eq] at h
        exact h.symm
      dsimp only [U]
      rw [← Matrix.mul_assoc, hVe_spin α, Matrix.mul_assoc, hWsH, ← Matrix.mul_assoc]
    have hiso2 := ((hiso c L2 (fun _ => ha2) (fun _ _ => by simp [L2])).1 true)
    have hcard2 : (Finset.univ.filter fun i : StarJoining.StarIdx c L2 => hH2.eigenvalues i = E2).card = 2 := hiso2.1
    have hgap2 : ∀ i : StarJoining.StarIdx c L2, hH2.eigenvalues i = E2 ∨ E2 + g_ref ≤ hH2.eigenvalues i := fun i => by
      rcases hiso2.2.1 i with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith [min_le_right g_cut g_iso])
    have hP2_props := hiso2.2.2 hg_ref_pos (min_le_right g_cut g_iso)
    have hiso_k := ((hiso c (fun _ => k) (fun _ => hk1) (fun _ _ => by simp)).1 true)
    have hPk_props := hiso_k.2.2 hg_ref_pos (min_le_right g_cut g_iso)
    let hH_k := StarJoining.starHam_isHermitian c true (fun _ => k) (fun _ => hk1)
    have hA_k : (StarJoining.starHam c true (fun _ => k) (fun _ => hk1) -
        ((hermGroundEnergy hH_k : ℝ) : ℂ) • 1).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
        hH_k.eq, RCLike.star_def, Complex.conj_ofReal]
    have hPk_eq : specFilterMat hA_k g_ref =
        TransferBuffer.ketBra ψ_up ψ_up + TransferBuffer.ketBra ψ_dn ψ_dn :=
      specFilterMat_eq_sum_two_ketBra hA_k hPk_props.1 hPk_props.2 hup_n hdn_n hupdn_0 hup_eig hdn_eig
    have hfilt := hWs_filt true hg_ref_pos (min_le_left g_cut g_iso)
    let eNode : (StarNode c L2 → CellIdx) ≃
        (StarNode c (fun _ => k) → CellIdx) × StarTailIdx c L2 k :=
      { toFun := fun g =>
          (fun ⟨r, i⟩ => g ⟨r, ⟨i.val, by have hi : i.val < k := i.isLt; change i.val < 2 * a; dsimp [k] at hi; omega⟩⟩,
           fun r j => g ⟨r, ⟨k + j.val, by have hj : j.val < 2 * a - k := j.isLt; change k + j.val < 2 * a; dsimp [k] at *; omega⟩⟩)
        invFun := fun p ⟨r, i⟩ =>
          if hi : i.val < k then p.1 ⟨r, ⟨i.val, hi⟩⟩
          else p.2 r ⟨i.val - k, by have hi' : i.val < 2 * a := i.isLt; change i.val - k < 2 * a - k; omega⟩
        left_inv := fun g => funext fun ⟨r, i⟩ => by
          dsimp only; split_ifs with hi
          · rfl
          · congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
        right_inv := fun ⟨f, t⟩ => Prod.ext
          (funext fun ⟨r, i⟩ => by dsimp only; rw [dite_eq_left i.isLt])
          (funext fun r => funext fun j => by
            dsimp only; rw [dite_eq_right (by omega : ¬ (k + j.val < k))]
            exact congrArg (t r) (Fin.ext (by dsimp; omega))) }
    let ω2 : (StarNode c L2 → CellIdx) → ℂ := fun g => ω_k (eNode g).1 * ω_tail (eNode g).2
    have hω2_norm : normSqG ω2 = 1 := by
      unfold normSqG
      rw [← eNode.symm.sum_comp]
      simp only [ω2, Equiv.apply_symm_apply, Complex.normSq_mul]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      have h1 : ∑ f : StarNode c (fun _ => k) → CellIdx, Complex.normSq (ω_k f) = 1 := hωk_norm
      have h2 : ∑ t : StarTailIdx c L2 k, Complex.normSq (ω_tail t) = 1 := hωt_norm
      rw [h1, h2, mul_one]
    let ec_k := starCutEquiv c L2 k (fun _ => by dsimp [L2, k]; omega)
    let U2 : Matrix (StarJoining.StarIdx c L2) (StarJoining.StarIdx c L2) ℂ :=
      Matrix.reindex ec.symm ec.symm (U ⊗ₖ (1 : Matrix (StarTailIdx c L2 a) (StarTailIdx c L2 a) ℂ))
    let V2 : Matrix (StarJoining.StarIdx c L2) (StarJoining.StarIdx c L2) ℂ :=
      Matrix.reindex ec_k.symm ec_k.symm (V_in ⊗ₖ (1 : Matrix (StarTailIdx c L2 k) (StarTailIdx c L2 k) ℂ))
    have hU2_eq : U2 = V2 * W_starᴴ := by
      have hWsH_re : Matrix.reindex ec ec W_starᴴ =
          W_stubᴴ ⊗ₖ (1 : Matrix (StarTailIdx c L2 a) (StarTailIdx c L2 a) ℂ) := by
        rw [reindex_conjTranspose_eq, hWstub_eq, Matrix.conjTranspose_kronecker, conjTranspose_one]
      have hVe2_eq : Matrix.reindex ec.symm ec.symm
            (V_ext ⊗ₖ (1 : Matrix (StarTailIdx c L2 a) (StarTailIdx c L2 a) ℂ)) = V2 := by
        let e_join := starTailJoinEquiv c L2 (by dsimp [k]; omega : k ≤ a) (fun _ => by dsimp [L2]; omega)
        ext x y
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.kroneckerMap_apply, Matrix.one_apply, V2, V_ext]
        have hx := starCutEquiv_comp_assoc c L2 (by dsimp [k]; omega : k ≤ a)
          (fun _ => by dsimp [L2]; omega) (fun _ => by dsimp [L2, k]; omega) x
        have hy := starCutEquiv_comp_assoc c L2 (by dsimp [k]; omega : k ≤ a)
          (fun _ => by dsimp [L2]; omega) (fun _ => by dsimp [L2, k]; omega) y
        change (V_in (ec_ak (ec x).1).1 (ec_ak (ec y).1).1 *
            (if (ec_ak (ec x).1).2 = (ec_ak (ec y).1).2 then 1 else 0)) *
            (if (ec x).2 = (ec y).2 then 1 else 0) =
          V_in (ec_k x).1 (ec_k y).1 * (if (ec_k x).2 = (ec_k y).2 then 1 else 0)
        have hx1 : (ec_k x).1 = (ec_ak (ec x).1).1 := congrArg Prod.fst hx
        have hy1 : (ec_k y).1 = (ec_ak (ec y).1).1 := congrArg Prod.fst hy
        have hx2 : (ec_k x).2 = e_join ((ec_ak (ec x).1).2, (ec x).2) := congrArg Prod.snd hx
        have hy2 : (ec_k y).2 = e_join ((ec_ak (ec y).1).2, (ec y).2) := congrArg Prod.snd hy
        rw [hx1, hy1, hx2, hy2]
        have hiff : e_join ((ec_ak (ec x).1).2, (ec x).2) = e_join ((ec_ak (ec y).1).2, (ec y).2) ↔
            ((ec_ak (ec x).1).2 = (ec_ak (ec y).1).2 ∧ (ec x).2 = (ec y).2) := by
          constructor
          · intro h; exact Prod.mk.inj (e_join.injective h)
          · rintro ⟨h1, h2⟩; rw [h1, h2]
        by_cases h1 : (ec_ak (ec x).1).2 = (ec_ak (ec y).1).2 <;> by_cases h2 : (ec x).2 = (ec y).2
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mpr ⟨h1, h2⟩)]; ring
        · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 (hiff.mp h).2)]; ring
        · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (fun h => h1 (hiff.mp h).1)]; ring
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => h1 (hiff.mp h).1)]; ring
      have hWsH_back : W_starᴴ = Matrix.reindex ec.symm ec.symm
          (W_stubᴴ ⊗ₖ (1 : Matrix (StarTailIdx c L2 a) (StarTailIdx c L2 a) ℂ)) := by
        rw [← hWsH_re]; ext x y; simp
      dsimp only [U2, U]
      rw [← hVe2_eq, hWsH_back, ← reindex_mul_eq, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hV_conj : (V_in ⊗ₖ (1 : Matrix (StarTailIdx c L2 k) (StarTailIdx c L2 k) ℂ)) *
          (specFilterMat hA_k g_ref ⊗ₖ TransferBuffer.ketBra ω_tail ω_tail) *
          (V_in ⊗ₖ (1 : Matrix (StarTailIdx c L2 k) (StarTailIdx c L2 k) ℂ))ᴴ =
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ TransferBuffer.ketBra ω_k ω_k) ⊗ₖ
          TransferBuffer.ketBra ω_tail ω_tail := by
      rw [Matrix.conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hPk_eq, hV_proj]
    have hω2_re : Matrix.reindex ec_k.symm ec_k.symm
          (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ TransferBuffer.ketBra ω_k ω_k) ⊗ₖ
            TransferBuffer.ketBra ω_tail ω_tail) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ TransferBuffer.ketBra ω2 ω2 := by
      ext ⟨q₁, g₁⟩ ⟨q₂, g₂⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.kroneckerMap_apply, Matrix.one_apply, TransferBuffer.ketBra, outer, Matrix.of_apply,
        ω2, ec_k, starCutEquiv, eNode, Equiv.coe_fn_mk, star_mul']
      ring
    have hU2_filt_eq : U2 * specFilterMat hA2 g_ref * U2ᴴ -
          (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ TransferBuffer.ketBra ω2 ω2 =
        V2 * (Matrix.reindex ec_k.symm ec_k.symm
          (Matrix.reindex ec_k ec_k (W_starᴴ * specFilterMat hA2 g_ref * W_star) -
            specFilterMat hA_k g_ref ⊗ₖ TransferBuffer.ketBra ω_tail ω_tail)) * V2ᴴ := by
      have hV2_re : V2 = Matrix.reindex ec_k.symm ec_k.symm
          (V_in ⊗ₖ (1 : Matrix (StarTailIdx c L2 k) (StarTailIdx c L2 k) ℂ)) := rfl
      have hV2H_re : V2ᴴ = Matrix.reindex ec_k.symm ec_k.symm
          ((V_in ⊗ₖ (1 : Matrix (StarTailIdx c L2 k) (StarTailIdx c L2 k) ℂ))ᴴ) :=
        (reindex_conjTranspose_eq ec_k.symm _).symm
      rw [reindex_sub_eq, Matrix.mul_sub, Matrix.sub_mul]
      refine congrArg₂ (· - ·) ?_ ?_
      · have hU2H : U2ᴴ = W_star * V2ᴴ := by
          rw [hU2_eq, Matrix.conjTranspose_mul, conjTranspose_conjTranspose]
        have hback : Matrix.reindex ec_k.symm ec_k.symm
              (Matrix.reindex ec_k ec_k (W_starᴴ * specFilterMat hA2 g_ref * W_star)) =
            W_starᴴ * specFilterMat hA2 g_ref * W_star := by ext x y; simp
        rw [hU2H, hU2_eq, hback]; simp [Matrix.mul_assoc]
      · conv_rhs => rw [hV2_re, hV2H_re]
        rw [← reindex_mul_eq, ← reindex_mul_eq, hV_conj, hω2_re]
    have hV2_1 : V2 * V2ᴴ = 1 := by
      dsimp only [V2]
      rw [← reindex_conjTranspose_eq, ← reindex_mul_eq, Matrix.conjTranspose_kronecker, conjTranspose_one,
        ← Matrix.mul_kronecker_mul, hV1, Matrix.mul_one]
      ext x y; simp [Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.one_apply, Prod.ext_iff, ec_k.injective.eq_iff]
    have hV2_2 : V2ᴴ * V2 = 1 := by
      dsimp only [V2]
      rw [← reindex_conjTranspose_eq, ← reindex_mul_eq, Matrix.conjTranspose_kronecker, conjTranspose_one,
        ← Matrix.mul_kronecker_mul, hV2, Matrix.mul_one]
      ext x y; simp [Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.one_apply, Prod.ext_iff, ec_k.injective.eq_iff]
    have hop : opNormBoundGen
        (U2 * specFilterMat hA2 g_ref * U2ᴴ -
          (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ TransferBuffer.ketBra ω2 ω2)
        ((C_cut / g_ref) * Real.exp (-c_cut * (p : ℝ))) := by
      rw [hU2_filt_eq]
      exact opNormBoundGen_conj_unitary hV2_1 hV2_2 (opNormBoundGen_reindex ec_k.symm hfilt)
    have hexp_le : (C_cut / g_ref) * Real.exp (-c_cut * (p : ℝ)) ≤ C_star * Real.exp (-c_star * (a : ℝ)) := by
      dsimp only [C_star, c_star]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_of_lt hC_star_pos)
      have hpa : (a : ℝ) ≤ 16 * (p : ℝ) := by
        have hnat : a ≤ 16 * p := by dsimp [p, k]; omega
        exact_mod_cast hnat
      nlinarith
    exact ⟨U, hU1, hU2, hU_spin, hcard2, hgap2, hP2_props.1, hP2_props.2,
      ω2, hω2_norm, opNormBoundGen_mono hop hexp_le⟩
  refine ⟨c_star, C_star, g_ref, a_star0, hc_star_pos, hC_star_pos, hg_ref_pos, ha0_48,
    fun d hd1 hd3 a ha => Classical.choose (hbuild d hd1 hd3 a ha),
    fun d hd1 hd3 a ha => Classical.choose_spec (hbuild d hd1 hd3 a ha)⟩

/-- Conjugated local star Pauli operator `Uᴴ * starCenterPauli I a γ * U` on `WireTrotter.StarIdx I a`. -/
def localStarPauli {I : Type*} [Fintype I] [DecidableEq I] {a : ℕ}
    (U : Matrix (WireTrotter.StarIdx I a) (WireTrotter.StarIdx I a) ℂ) (γ : Fin 4) :
    Matrix (WireTrotter.StarIdx I a) (WireTrotter.StarIdx I a) ℂ :=
  Uᴴ * starCenterPauli I a γ * U

lemma localStarPauli_zero {I : Type*} [Fintype I] [DecidableEq I] {a : ℕ}
    {U : Matrix (WireTrotter.StarIdx I a) (WireTrotter.StarIdx I a) ℂ} (hU2 : Uᴴ * U = 1) :
    localStarPauli U 0 = 1 := by
  unfold localStarPauli
  rw [starCenterPauli_zero, Matrix.mul_one, hU2]

lemma localStarPauli_isHermitian {I : Type*} [Fintype I] [DecidableEq I] {a : ℕ}
    (U : Matrix (WireTrotter.StarIdx I a) (WireTrotter.StarIdx I a) ℂ) (γ : Fin 4) :
    (localStarPauli U γ).IsHermitian := by
  unfold localStarPauli
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    conjTranspose_conjTranspose, (starCenterPauli_isHermitian I a γ).eq, Matrix.mul_assoc]

lemma localStarPauli_mul_self {I : Type*} [Fintype I] [DecidableEq I] {a : ℕ}
    {U : Matrix (WireTrotter.StarIdx I a) (WireTrotter.StarIdx I a) ℂ}
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (γ : Fin 4) :
    localStarPauli U γ * localStarPauli U γ = 1 := by
  unfold localStarPauli
  calc (Uᴴ * starCenterPauli I a γ * U) * (Uᴴ * starCenterPauli I a γ * U)
      = Uᴴ * starCenterPauli I a γ * (U * Uᴴ) * starCenterPauli I a γ * U := by simp [Matrix.mul_assoc]
    _ = Uᴴ * (starCenterPauli I a γ * starCenterPauli I a γ) * U := by
          rw [hU1, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = 1 := by rw [starCenterPauli_mul_self, Matrix.mul_one, hU2]

lemma opNormBoundGen_localStarPauli {I : Type*} [Fintype I] [DecidableEq I] {a : ℕ}
    {U : Matrix (WireTrotter.StarIdx I a) (WireTrotter.StarIdx I a) ℂ}
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (γ : Fin 4) :
    opNormBoundGen (localStarPauli U γ) 1 := by
  have h1 := opNormBoundGen_conj_unitary (U := Uᴴ)
    (by rw [conjTranspose_conjTranspose]; exact hU2)
    (by rw [conjTranspose_conjTranspose]; exact hU1)
    (opNormBoundGen_starCenterPauli I a γ)
  simpa only [localStarPauli, conjTranspose_conjTranspose] using h1

lemma starHalfTurn_conj_localStarPauli {I : Type*} [Fintype I] [DecidableEq I] {a : ℕ}
    {U : Matrix (WireTrotter.StarIdx I a) (WireTrotter.StarIdx I a) ℂ}
    (hspin : ∀ α : Fin 3, U * wireStarTotSpin I a α = wireStarTotSpin I a α * U)
    (α : Fin 3) (γ : Fin 4) :
    starHalfTurn I a α * localStarPauli U γ * (starHalfTurn I a α)ᴴ =
      ((axisHalfTurnLabelSign α γ : ℝ) : ℂ) • localStarPauli U γ := by
  have hcomm : starHalfTurn I a α * U = U * starHalfTurn I a α :=
    comm_starHalfTurn_of_comm_wireStarTotSpin (hspin α)
  have hcommH : starHalfTurn I a α * Uᴴ = Uᴴ * starHalfTurn I a α := by
    have h := congrArg Matrix.conjTranspose hcomm
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (starHalfTurn_isHermitian I a α).eq] at h
    exact h.symm
  unfold localStarPauli
  calc starHalfTurn I a α * (Uᴴ * starCenterPauli I a γ * U) * (starHalfTurn I a α)ᴴ
      = (starHalfTurn I a α * Uᴴ) * starCenterPauli I a γ * (U * (starHalfTurn I a α)ᴴ) := by
          simp [Matrix.mul_assoc]
    _ = Uᴴ * (starHalfTurn I a α * starCenterPauli I a γ * (starHalfTurn I a α)ᴴ) * U := by
          rw [hcommH, (starHalfTurn_isHermitian I a α).eq, ← hcomm]
          simp [Matrix.mul_assoc]
    _ = Uᴴ * (((axisHalfTurnLabelSign α γ : ℝ) : ℂ) • starCenterPauli I a γ) * U := by
          rw [starHalfTurn_conj_starCenterPauli I a α γ]
    _ = ((axisHalfTurnLabelSign α γ : ℝ) : ℂ) • (Uᴴ * starCenterPauli I a γ * U) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **Local Star Pauli Half-Turn Parity Law**:
    For ANY `SU(2)`-equivariant unitary `U` on `WireTrotter.StarIdx I a`, `gpVec` with
    `localStarPauli U γ` obeys the EXACT Pauli half-turn sign law `axisHalfTurnLabelSign α γ`! -/
theorem gpVec_localStarPauli_halfTurn {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℕ) (ha : 1 ≤ a)
    {U : Matrix (WireTrotter.StarIdx I a) (WireTrotter.StarIdx I a) ℂ}
    (hspin : ∀ α : Fin 3, U * wireStarTotSpin I a α = wireStarTotSpin I a α * U)
    (α : Fin 3) (γ : Fin 4) (s : ℕ) (t : ℝ) (u : I → HistIdx s) :
    (∏ r : I, ((histHalfTurnSign s α (u r) : ℝ) : ℂ)) *
      gpVec (starPiece I a ha) (localStarPauli U γ) s t u =
    ((axisHalfTurnLabelSign α γ : ℝ) : ℂ) *
      gpVec (starPiece I a ha) (localStarPauli U γ) s t u := by
  have hR1 : starHalfTurn I a α * (starHalfTurn I a α)ᴴ = 1 := by
    rw [(starHalfTurn_isHermitian I a α).eq]; exact starHalfTurn_mul_self I a α
  have hR2 : (starHalfTurn I a α)ᴴ * starHalfTurn I a α = 1 := by
    rw [(starHalfTurn_isHermitian I a α).eq]; exact starHalfTurn_mul_self I a α
  exact gpVec_halfTurn (starPiece I a ha) (localStarPauli U γ) (starHalfTurn I a α) α
    (axisHalfTurnLabelSign α γ) hR1 hR2
    (starHalfTurn_conj_starHam I a ha α)
    (starHalfTurn_conj_starTip I a ha α)
    (starHalfTurn_conj_localStarPauli hspin α γ) s t u

end LocalStarUnitary

/-! ## Section 3: Local Contraction Bounds & Wire Remainder Decomposition (Section 6.1) -/

section LocalContractionAndWireBounds

local instance instDecidableEqArmMap_sec6 (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) :
    DecidableEq (I → ChainIdx a) :=
  Fintype.decidablePiFintype

/-! ### Part 3A: Property 1 — Uniform `vecNormC` Bound via Doubled Stars -/

/-- Local energy offset of an isolated `a`-cell star of degree `d ≤ 3`:
    `f_v(true) + d * a * e` for `1 ≤ d ≤ 3`, and `0` for `d = 0`. -/
def starLocalOffset (h : BaseTraceHyp) (d : ℕ) (hd3 : d ≤ 3) (a : ℕ) : ℝ :=
  if hd0 : d = 0 then 0
  else starEnergyOffset h (CenterKind.qubit d (Nat.pos_of_ne_zero hd0) hd3) true +
    ((d * a : ℕ) : ℝ) * bulkEnergy h

/-- Elementary PSD trace contraction inequality: for any Hermitian PSD matrix `E` and any
    contraction `Y` (`opNormBoundGen Y 1`), `‖(Y * E).trace‖ ≤ (E.trace).re`. -/
lemma norm_trace_mul_herm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℂ} (hE : E.IsHermitian) (hE_nn : ∀ i, 0 ≤ hE.eigenvalues i)
    {Y : Matrix ι ι ℂ} (hY : opNormBoundGen Y 1) :
    ‖(Y * E).trace‖ ≤ (E.trace).re := by
  set U : Matrix ι ι ℂ := hE.eigenvectorUnitary.1
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hE.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hE.eigenvectorUnitary
  set D : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((hE.eigenvalues i : ℝ) : ℂ))
  have hE_eq : E = U * D * Uᴴ := by
    simpa [U, D, hermFunGen] using (hermFunGen_id hE).symm
  set Z : Matrix ι ι ℂ := Uᴴ * Y * U
  have hZ : opNormBoundGen Z 1 := by
    have h1 := opNormBoundGen_conj_unitary (U := Uᴴ)
      (by rw [conjTranspose_conjTranspose]; exact hU2)
      (by rw [conjTranspose_conjTranspose]; exact hU1) hY
    simpa only [Z, conjTranspose_conjTranspose] using h1
  have hZ_diag : ∀ i : ι, ‖Z i i‖ ≤ 1 := fun i => by
    let ei : ι → ℂ := Pi.single i 1
    have hnei : normSqG ei = 1 := by
      unfold normSqG ei
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hact : (Z *ᵥ ei) i = Z i i := by
      simp [mulVec, dotProduct, ei, Pi.single_apply]
    have hle_sq : Complex.normSq (Z i i) ≤ normSqG (Z *ᵥ ei) := by
      rw [← hact]
      exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg ((Z *ᵥ ei) j)) (Finset.mem_univ i)
    have hbd := hZ.2 ei
    rw [hnei, one_pow, mul_one] at hbd
    have hsq : ‖Z i i‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq]; exact le_trans hle_sq hbd
    nlinarith [norm_nonneg (Z i i)]
  have htr_eq : (Y * E).trace = ∑ i : ι, Z i i * ((hE.eigenvalues i : ℝ) : ℂ) := by
    calc (Y * E).trace = (Y * (U * D * Uᴴ)).trace := congrArg (fun M => (Y * M).trace) hE_eq
      _ = ((Y * (U * D)) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (Y * (U * D))).trace := Matrix.trace_mul_comm (Y * (U * D)) Uᴴ
      _ = (Z * D).trace := by simp only [Z, Matrix.mul_assoc]
      _ = ∑ i : ι, Z i i * ((hE.eigenvalues i : ℝ) : ℂ) := by
            simp only [Matrix.trace, Matrix.diag, D, Matrix.mul_diagonal]
  have hE_tr : (E.trace).re = ∑ i : ι, hE.eigenvalues i := by
    calc (E.trace).re = ((U * D * Uᴴ).trace).re := congrArg (fun M => (M.trace).re) hE_eq
      _ = ((Uᴴ * (U * D)).trace).re := congrArg Complex.re (Matrix.trace_mul_comm (U * D) Uᴴ)
      _ = ((Uᴴ * U * D).trace).re := by simp only [Matrix.mul_assoc]
      _ = (D.trace).re := by rw [hU2, Matrix.one_mul]
      _ = ∑ i : ι, hE.eigenvalues i := by
            simp only [Matrix.trace, Matrix.diag, D, Matrix.diagonal_apply_eq, Complex.re_sum,
              Complex.ofReal_re]
  rw [htr_eq, hE_tr]
  calc ‖∑ i : ι, Z i i * ((hE.eigenvalues i : ℝ) : ℂ)‖
      ≤ ∑ i : ι, ‖Z i i * ((hE.eigenvalues i : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i : ι, ‖Z i i‖ * hE.eigenvalues i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hE_nn i)]
    _ ≤ ∑ i : ι, 1 * hE.eigenvalues i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hZ_diag i) (hE_nn i)
    _ = ∑ i : ι, hE.eigenvalues i := by simp

/-- Doubled `a`-cell star packaged as a `StarNetwork 2 0 d`: two identical degree-`d` qubit
    stars with `a`-cell arms joined tip-to-tip along all `d` matching arms. -/
def dblStarNet (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (a : ℕ) (ha : 1 ≤ a) :
    StarNetwork 2 0 d where
  kind := fun _ => CenterKind.qubit d hd1 hd3
  on := fun _ => true
  armLen := fun _ _ => a
  harmLen := fun _ _ => ha
  wireLen := fun w => Fin.elim0 w
  hwireLen := fun w => Fin.elim0 w
  joinL := fun r => (Sum.inl ⟨⟨0, by omega⟩, r⟩, true)
  joinR := fun r => (Sum.inl ⟨⟨1, by omega⟩, r⟩, true)
  hjoin_ne := fun r h => by
    have h1 := congrArg (fun x => x.1) h
    simp only [Sum.inl.injEq] at h1
    have h0 := congrArg Sigma.fst h1
    simp at h0
  hjoin_disj := fun r₁ r₂ hne => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; apply hne
      have h1 := congrArg (fun x => x.1) h
      simp only [Sum.inl.injEq] at h1
      exact eq_of_heq (Sigma.mk.inj h1).2
    · intro h
      have h1 := congrArg (fun x => x.1) h
      simp only [Sum.inl.injEq] at h1
      have h0 := congrArg Sigma.fst h1; simp at h0
    · intro h
      have h1 := congrArg (fun x => x.1) h
      simp only [Sum.inl.injEq] at h1
      have h0 := congrArg Sigma.fst h1; simp at h0
    · intro h; apply hne
      have h1 := congrArg (fun x => x.1) h
      simp only [Sum.inl.injEq] at h1
      exact eq_of_heq (Sigma.mk.inj h1).2
  hjoin_not_att := fun r v r' => by simp

lemma dblStarNet_numQubits (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (a : ℕ) (ha : 1 ≤ a) :
    (dblStarNet d hd1 hd3 a ha).numQubits = 2 := by
  unfold StarNetwork.numQubits dblStarNet
  simp [CenterKind.isQubit]

lemma dblStarNet_offset_eq (h : BaseTraceHyp) (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (a : ℕ) (ha : 1 ≤ a) :
    networkEnergyOffset h (dblStarNet d hd1 hd3 a ha) = 2 * starLocalOffset h d hd3 a := by
  have hd0 : d ≠ 0 := by omega
  unfold networkEnergyOffset starLocalOffset
  rw [dite_eq_right hd0]
  have hsum_cells : ((∑ v : Fin 2, ∑ r : Fin ((dblStarNet d hd1 hd3 a ha).kind v).deg,
      (dblStarNet d hd1 hd3 a ha).armLen v r) +
      ∑ w : Fin 0, (dblStarNet d hd1 hd3 a ha).wireLen w) = 2 * (d * a) := by
    change (∑ _v : Fin 2, ∑ _r : Fin d, a) + 0 = 2 * (d * a)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, add_zero]
  have hsum_deg : (∑ v : Fin 2, ((dblStarNet d hd1 hd3 a ha).kind v).deg) = 2 * d := by
    simp [dblStarNet, CenterKind.deg]
  have hsum_star : (∑ v : Fin 2, starEnergyOffset h ((dblStarNet d hd1 hd3 a ha).kind v)
      ((dblStarNet d hd1 hd3 a ha).on v)) =
      2 * starEnergyOffset h (CenterKind.qubit d hd1 hd3) true := by
    simp [dblStarNet]
  rw [hsum_cells, hsum_deg, hsum_star]
  push_cast; ring

lemma dblStarNet_wellSeparated (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (a : ℕ) (ha : 1 ≤ a) :
    (dblStarNet d hd1 hd3 a ha).WellSeparated ((a - 1) / 3) := by
  intro s
  cases s with
  | inr w => exact Fin.elim0 w
  | inl vr =>
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨r, h | h⟩ <;> simp [dblStarNet, StarNetwork.toSegNetwork] at h
    · intro _
      change 3 * ((a - 1) / 3) + 1 ≤ a
      omega
    · rintro ⟨⟨r, h | h⟩, _⟩ <;> simp [dblStarNet, StarNetwork.toSegNetwork] at h

/-- Exact index equivalence between `(dblStarNet d hd1 hd3 a ha).Idx` and
    `WireTrotter.StarIdx I a × WireTrotter.StarIdx I a` induced by `eI : I ≃ Fin d`. -/
def dblStarEquiv {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (eI : I ≃ Fin d) (a : ℕ) (ha : 1 ≤ a) :
    (dblStarNet d hd1 hd3 a ha).Idx ≃ (WireTrotter.StarIdx I a × WireTrotter.StarIdx I a) :=
  let N := dblStarNet d hd1 hd3 a ha
  let eW : N.WiresIdx ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ w => Fin.elim0 w
      left_inv := fun f => funext fun w => Fin.elim0 w
      right_inv := fun _ => rfl }
  let e2 : N.StarsIdx ≃
      (StarJoining.StarIdx (CenterKind.qubit d hd1 hd3) (fun _ => a) ×
        StarJoining.StarIdx (CenterKind.qubit d hd1 hd3) (fun _ => a)) :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun p v => if v = 0 then p.1 else p.2
      left_inv := fun f => funext fun v => by fin_cases v <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  N.decompEquiv.trans
    ((Equiv.prodCongr e2 eW).trans
      ((Equiv.prodPUnit _).trans
        (Equiv.prodCongr (wireStarEquiv hd1 hd3 eI a).symm (wireStarEquiv hd1 hd3 eI a).symm)))

lemma dblStarNet_H₁_equiv_doubledHam {I : Type*} [Fintype I] [DecidableEq I]
    {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (eI : I ≃ Fin d) (a : ℕ) (ha : 1 ≤ a) :
    Matrix.reindex (dblStarEquiv hd1 hd3 eI a ha) (dblStarEquiv hd1 hd3 eI a ha)
        (dblStarNet d hd1 hd3 a ha).H₁ =
      doubledHam (starPiece I a ha).toTimeRevPiece := by
  let N := dblStarNet d hd1 hd3 a ha
  let e := dblStarEquiv hd1 hd3 eI a ha
  let eW : N.WiresIdx ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ w => Fin.elim0 w
      left_inv := fun f => funext fun w => Fin.elim0 w
      right_inv := fun _ => rfl }
  let e2 : N.StarsIdx ≃
      (StarJoining.StarIdx (CenterKind.qubit d hd1 hd3) (fun _ => a) ×
        StarJoining.StarIdx (CenterKind.qubit d hd1 hd3) (fun _ => a)) :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun p v => if v = 0 then p.1 else p.2
      left_inv := fun f => funext fun v => by fin_cases v <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eRest := (Equiv.prodCongr e2 eW).trans
    ((Equiv.prodPUnit _).trans
      (Equiv.prodCongr (wireStarEquiv hd1 hd3 eI a).symm (wireStarEquiv hd1 hd3 eI a).symm))
  have he_eq : e = N.decompEquiv.trans eRest := rfl
  -- Part 1: Reindexing `N.H₀` gives `kronSum (WireTrotter.starHam I a ha) (WireTrotter.starHam I a ha)`.
  have hH0 : Matrix.reindex e e N.H₀ =
      kronSum (WireTrotter.starHam I a ha) (WireTrotter.starHam I a ha) := by
    have hcomp : Matrix.reindex e e N.H₀ =
        Matrix.reindex eRest eRest (Matrix.reindex N.decompEquiv N.decompEquiv N.H₀) := by
      ext x y; rfl
    rw [hcomp, N.H₀_reindex_decomp]
    let eI_deg : I ≃ Fin (CenterKind.qubit d hd1 hd3).deg := eI
    let φ := wireStarEquiv hd1 hd3 eI_deg a
    have hS : StarJoining.starHam (CenterKind.qubit d hd1 hd3) true (fun _ => a) (fun _ => ha) =
        Matrix.reindex φ φ (WireTrotter.starHam I a ha) :=
      (wireStarEquiv_starHam hd1 hd3 eI_deg a ha).symm
    have hW0 : depSum (fun w : Fin 0 => openChainHam (N.wireLen w)) = 0 := by
      unfold depSum; simp
    rw [hW0]
    have hks : kronSum (depSum (fun v : Fin 2 =>
          StarJoining.starHam (N.kind v) (N.on v) (N.armLen v) (N.harmLen v)))
        (0 : Matrix N.WiresIdx N.WiresIdx ℂ) =
        depSum (fun v : Fin 2 =>
          StarJoining.starHam (N.kind v) (N.on v) (N.armLen v) (N.harmLen v)) ⊗ₖ
          (1 : Matrix N.WiresIdx N.WiresIdx ℂ) := by
      unfold kronSum; rw [Matrix.kronecker_zero, add_zero]
    rw [hks]
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    let fx : N.StarsIdx := fun v => if v = 0 then φ x₁ else φ x₂
    let fy : N.StarsIdx := fun v => if v = 0 then φ y₁ else φ y₂
    have heRest_x : eRest.symm (x₁, x₂) = (fx, eW.symm ()) := rfl
    have heRest_y : eRest.symm (y₁, y₂) = (fy, eW.symm ()) := rfl
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, heRest_x, heRest_y]
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_eq_left rfl, mul_one]
    simp only [kronSum, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      depSum, Matrix.sum_apply, depOpAt, Matrix.of_apply, Fin.sum_univ_two]
    have h01 : (∀ j : Fin 2, j ≠ 0 → fx j = fy j) ↔ x₂ = y₂ := by
      constructor
      · intro h; exact φ.injective (h 1 (by decide))
      · intro h j hj; fin_cases j
        · exact absurd rfl hj
        · change φ x₂ = φ y₂; rw [h]
    have h10 : (∀ j : Fin 2, j ≠ 1 → fx j = fy j) ↔ x₁ = y₁ := by
      constructor
      · intro h; exact φ.injective (h 0 (by decide))
      · intro h j hj; fin_cases j
        · change φ x₁ = φ y₁; rw [h]
        · exact absurd rfl hj
    have hS1 : StarJoining.starHam (N.kind 0) (N.on 0) (N.armLen 0) (N.harmLen 0) (fx 0) (fy 0) =
        WireTrotter.starHam I a ha x₁ y₁ := by
      change StarJoining.starHam (CenterKind.qubit d hd1 hd3) true (fun _ => a) (fun _ => ha)
        (φ x₁) (φ y₁) = _
      rw [hS]; simp
    have hS2 : StarJoining.starHam (N.kind 1) (N.on 1) (N.armLen 1) (N.harmLen 1) (fx 1) (fy 1) =
        WireTrotter.starHam I a ha x₂ y₂ := by
      change StarJoining.starHam (CenterKind.qubit d hd1 hd3) true (fun _ => a) (fun _ => ha)
        (φ x₂) (φ y₂) = _
      rw [hS]; simp
    rw [hS1, hS2]
    by_cases hx1 : x₁ = y₁ <;> by_cases hx2 : x₂ = y₂
    · rw [ite_eq_left (h01.mpr hx2), ite_eq_left (h10.mpr hx1),
        ite_eq_left hx1, ite_eq_left hx2]; ring
    · rw [ite_eq_right (fun h => hx2 (h01.mp h)), ite_eq_left (h10.mpr hx1),
        ite_eq_left hx1, ite_eq_right hx2]; ring
    · rw [ite_eq_left (h01.mpr hx2), ite_eq_right (fun h => hx1 (h10.mp h)),
        ite_eq_right hx1, ite_eq_left hx2]; ring
    · rw [ite_eq_right (fun h => hx2 (h01.mp h)), ite_eq_right (fun h => hx1 (h10.mp h)),
        ite_eq_right hx1, ite_eq_right hx2]; ring
  -- Part 2: Reindexing each join bond `r : Fin d` gives `∑ β, starTip (eI.symm r) β ⊗ₖ starTip (eI.symm r) β`.
  have hjoin : ∀ (r : Fin d) (β : Fin 3),
      Matrix.reindex e e
          ((1 : Matrix (StarNetCoreIdx N.kind) (StarNetCoreIdx N.kind) ℂ) ⊗ₖ
            (nodeOpAt (segTipNode N.hsegLen (N.joinL r)) (sideTipOp (N.joinL r).2 β) *
             nodeOpAt (segTipNode N.hsegLen (N.joinR r)) (sideTipOp (N.joinR r).2 β))) =
        starTip I a ha (eI.symm r) β ⊗ₖ starTip I a ha (eI.symm r) β := fun r β => by
    let uL : SegNode N.segLen := segTipNode N.hsegLen (N.joinL r)
    let uR : SegNode N.segLen := segTipNode N.hsegLen (N.joinR r)
    have hsideL : sideTipOp (N.joinL r).2 β = rightTipOp β := rfl
    have hsideR : sideTipOp (N.joinR r).2 β = rightTipOp β := rfl
    have hu_ne : uL ≠ uR := by
      intro h
      have h1 : (Sum.inl ⟨(0 : Fin 2), r⟩ : StarNetSeg N.kind 0) = Sum.inl ⟨(1 : Fin 2), r⟩ :=
        congrArg Sigma.fst h
      simp only [Sum.inl.injEq] at h1
      have h0 : (0 : Fin 2) = 1 := congrArg Sigma.fst h1
      exact absurd h0 (by decide)
    ext ⟨⟨q₁, g₁⟩, ⟨q₂, g₂⟩⟩ ⟨⟨q₁', g₁'⟩, ⟨q₂', g₂'⟩⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    set p := e.symm ((q₁, g₁), (q₂, g₂))
    set p' := e.symm ((q₁', g₁'), (q₂', g₂'))
    -- Compute `(nodeOpAt uL (rightTipOp β) * nodeOpAt uR (rightTipOp β)) p.2 p'.2` directly
    have hmul_entry : (nodeOpAt uL (sideTipOp (N.joinL r).2 β) *
          nodeOpAt uR (sideTipOp (N.joinR r).2 β)) p.2 p'.2 =
        if ∀ z : SegNode N.segLen, z ≠ uL → z ≠ uR → p.2 z = p'.2 z
        then rightTipOp β (p.2 uL) (p'.2 uL) * rightTipOp β (p.2 uR) (p'.2 uR)
        else 0 := by
      rw [hsideL, hsideR, Matrix.mul_apply]
      let mid : SegNode N.segLen → CellIdx := Function.update p.2 uL (p'.2 uL)
      rw [Finset.sum_eq_single mid]
      · simp only [nodeOpAt, Matrix.of_apply]
        have hL_all : ∀ z : SegNode N.segLen, z ≠ uL → p.2 z = mid z := fun z hz => by
          simp [mid, Function.update_of_ne hz]
        have hmidL : mid uL = p'.2 uL := by simp [mid]
        have hmidR : mid uR = p.2 uR := by simp [mid, Function.update_of_ne hu_ne.symm]
        rw [ite_eq_left hL_all, hmidL, hmidR]
        have hR_iff : (∀ z : SegNode N.segLen, z ≠ uR → mid z = p'.2 z) ↔
            (∀ z : SegNode N.segLen, z ≠ uL → z ≠ uR → p.2 z = p'.2 z) := by
          constructor
          · intro h z hzL hzR; rw [hL_all z hzL]; exact h z hzR
          · intro h z hzR
            by_cases hzL : z = uL
            · subst hzL; exact hmidL
            · rw [← hL_all z hzL]; exact h z hzL hzR
        by_cases hcond : ∀ z : SegNode N.segLen, z ≠ uL → z ≠ uR → p.2 z = p'.2 z
        · rw [ite_eq_left (hR_iff.mpr hcond), ite_eq_left hcond]
        · rw [ite_eq_right (fun h => hcond (hR_iff.mp h)), ite_eq_right hcond, mul_zero]
      · intro w _ hne
        simp only [nodeOpAt, Matrix.of_apply]
        by_cases hL : ∀ z : SegNode N.segLen, z ≠ uL → p.2 z = w z
        · by_cases hR : ∀ z : SegNode N.segLen, z ≠ uR → w z = p'.2 z
          · exfalso; apply hne; funext z
            by_cases hzL : z = uL
            · subst hzL; rw [hR uL hu_ne]; simp [mid]
            · rw [← hL z hzL]; simp [mid, Function.update_of_ne hzL]
          · rw [ite_eq_right hR, mul_zero]
        · rw [ite_eq_right hL, zero_mul]
      · intro h; exact absurd (Finset.mem_univ mid) h
    rw [hmul_entry]
    -- Unpack `p` and `p'` explicitly
    have hp1_0 : p.1 0 = q₁ := rfl
    have hp1_1 : p.1 1 = q₂ := rfl
    have hp1'_0 : p'.1 0 = q₁' := rfl
    have hp1'_1 : p'.1 1 = q₂' := rfl
    have hp2_0 : ∀ (j : Fin d) (k : Fin a),
        p.2 (⟨Sum.inl ⟨(0 : Fin 2), j⟩, k⟩ : SegNode N.segLen) = g₁ (eI.symm j) k := fun _ _ => rfl
    have hp2_1 : ∀ (j : Fin d) (k : Fin a),
        p.2 (⟨Sum.inl ⟨(1 : Fin 2), j⟩, k⟩ : SegNode N.segLen) = g₂ (eI.symm j) k := fun _ _ => rfl
    have hp2'_0 : ∀ (j : Fin d) (k : Fin a),
        p'.2 (⟨Sum.inl ⟨(0 : Fin 2), j⟩, k⟩ : SegNode N.segLen) = g₁' (eI.symm j) k := fun _ _ => rfl
    have hp2'_1 : ∀ (j : Fin d) (k : Fin a),
        p'.2 (⟨Sum.inl ⟨(1 : Fin 2), j⟩, k⟩ : SegNode N.segLen) = g₂' (eI.symm j) k := fun _ _ => rfl
    have hcore_iff : p.1 = p'.1 ↔ (q₁ = q₁' ∧ q₂ = q₂') := by
      constructor
      · intro h; exact ⟨by rw [← hp1_0, ← hp1'_0, h], by rw [← hp1_1, ← hp1'_1, h]⟩
      · rintro ⟨h1, h2⟩; funext v; fin_cases v
        · exact h1
        · exact h2
    have hcell_iff : (∀ z : SegNode N.segLen, z ≠ uL → z ≠ uR → p.2 z = p'.2 z) ↔
        ((∀ j : I, j ≠ eI.symm r → g₁ j = g₁' j) ∧
         (∀ k : Fin a, k ≠ ⟨a - 1, by omega⟩ → g₁ (eI.symm r) k = g₁' (eI.symm r) k) ∧
         (∀ j : I, j ≠ eI.symm r → g₂ j = g₂' j) ∧
         (∀ k : Fin a, k ≠ ⟨a - 1, by omega⟩ → g₂ (eI.symm r) k = g₂' (eI.symm r) k)) := by
      constructor
      · intro hall
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro j hj; funext k
          have hneL : (⟨Sum.inl ⟨(0 : Fin 2), eI j⟩, k⟩ : SegNode N.segLen) ≠ uL := by
            intro heq; apply hj
            have h1 : (Sum.inl ⟨(0 : Fin 2), eI j⟩ : StarNetSeg N.kind 0) = Sum.inl ⟨(0 : Fin 2), r⟩ :=
              congrArg Sigma.fst heq
            simp only [Sum.inl.injEq] at h1
            have hr : eI j = r := eq_of_heq (Sigma.mk.inj h1).2
            rw [← hr, Equiv.symm_apply_apply]
          have hneR : (⟨Sum.inl ⟨(0 : Fin 2), eI j⟩, k⟩ : SegNode N.segLen) ≠ uR := by
            intro heq
            have h1 : (Sum.inl ⟨(0 : Fin 2), eI j⟩ : StarNetSeg N.kind 0) = Sum.inl ⟨(1 : Fin 2), r⟩ :=
              congrArg Sigma.fst heq
            simp only [Sum.inl.injEq] at h1
            have h0 : (0 : Fin 2) = 1 := congrArg Sigma.fst h1
            exact absurd h0 (by decide)
          have h := hall ⟨Sum.inl ⟨(0 : Fin 2), eI j⟩, k⟩ hneL hneR
          simpa only [hp2_0, hp2'_0, Equiv.symm_apply_apply] using h
        · intro k hk
          have hneL : (⟨Sum.inl ⟨(0 : Fin 2), r⟩, k⟩ : SegNode N.segLen) ≠ uL := by
            intro heq; apply hk
            have h2 := congrArg (fun z : SegNode N.segLen => z.2.val) heq
            exact Fin.ext h2
          have hneR : (⟨Sum.inl ⟨(0 : Fin 2), r⟩, k⟩ : SegNode N.segLen) ≠ uR := by
            intro heq
            have h1 : (Sum.inl ⟨(0 : Fin 2), r⟩ : StarNetSeg N.kind 0) = Sum.inl ⟨(1 : Fin 2), r⟩ :=
              congrArg Sigma.fst heq
            simp only [Sum.inl.injEq] at h1
            have h0 : (0 : Fin 2) = 1 := congrArg Sigma.fst h1
            exact absurd h0 (by decide)
          simpa only [hp2_0, hp2'_0] using hall ⟨Sum.inl ⟨(0 : Fin 2), r⟩, k⟩ hneL hneR
        · intro j hj; funext k
          have hneL : (⟨Sum.inl ⟨(1 : Fin 2), eI j⟩, k⟩ : SegNode N.segLen) ≠ uL := by
            intro heq
            have h1 : (Sum.inl ⟨(1 : Fin 2), eI j⟩ : StarNetSeg N.kind 0) = Sum.inl ⟨(0 : Fin 2), r⟩ :=
              congrArg Sigma.fst heq
            simp only [Sum.inl.injEq] at h1
            have h0 : (1 : Fin 2) = 0 := congrArg Sigma.fst h1
            exact absurd h0 (by decide)
          have hneR : (⟨Sum.inl ⟨(1 : Fin 2), eI j⟩, k⟩ : SegNode N.segLen) ≠ uR := by
            intro heq; apply hj
            have h1 : (Sum.inl ⟨(1 : Fin 2), eI j⟩ : StarNetSeg N.kind 0) = Sum.inl ⟨(1 : Fin 2), r⟩ :=
              congrArg Sigma.fst heq
            simp only [Sum.inl.injEq] at h1
            have hr : eI j = r := eq_of_heq (Sigma.mk.inj h1).2
            rw [← hr, Equiv.symm_apply_apply]
          have h := hall ⟨Sum.inl ⟨(1 : Fin 2), eI j⟩, k⟩ hneL hneR
          simpa only [hp2_1, hp2'_1, Equiv.symm_apply_apply] using h
        · intro k hk
          have hneL : (⟨Sum.inl ⟨(1 : Fin 2), r⟩, k⟩ : SegNode N.segLen) ≠ uL := by
            intro heq
            have h1 : (Sum.inl ⟨(1 : Fin 2), r⟩ : StarNetSeg N.kind 0) = Sum.inl ⟨(0 : Fin 2), r⟩ :=
              congrArg Sigma.fst heq
            simp only [Sum.inl.injEq] at h1
            have h0 : (1 : Fin 2) = 0 := congrArg Sigma.fst h1
            exact absurd h0 (by decide)
          have hneR : (⟨Sum.inl ⟨(1 : Fin 2), r⟩, k⟩ : SegNode N.segLen) ≠ uR := by
            intro heq; apply hk
            have h2 := congrArg (fun z : SegNode N.segLen => z.2.val) heq
            exact Fin.ext h2
          simpa only [hp2_1, hp2'_1] using hall ⟨Sum.inl ⟨(1 : Fin 2), r⟩, k⟩ hneL hneR
      · rintro ⟨h1a, h1b, h2a, h2b⟩ ⟨s, k⟩ hneL hneR
        let k_end : Fin a := ⟨a - 1, by omega⟩
        cases s with
        | inr w => exact Fin.elim0 w
        | inl vr =>
          rcases vr with ⟨v, j⟩
          fin_cases v
          · change g₁ (eI.symm j) k = g₁' (eI.symm j) k
            by_cases hj : j = r
            · subst hj
              have hk : (k : Fin a) ≠ k_end := fun hk => hneL (by
                have hk_val : k.val = a - 1 := congrArg Fin.val hk
                exact Sigma.ext rfl (heq_of_eq (Fin.ext hk_val)))
              exact h1b k hk
            · exact congr_fun (h1a (eI.symm j) (fun h => hj (eI.symm.injective h))) k
          · change g₂ (eI.symm j) k = g₂' (eI.symm j) k
            by_cases hj : j = r
            · subst hj
              have hk : (k : Fin a) ≠ k_end := fun hk => hneR (by
                have hk_val : k.val = a - 1 := congrArg Fin.val hk
                exact Sigma.ext rfl (heq_of_eq (Fin.ext hk_val)))
              exact h2b k hk
            · exact congr_fun (h2a (eI.symm j) (fun h => hj (eI.symm.injective h))) k
    have htipL : p.2 uL = g₁ (eI.symm r) ⟨a - 1, by omega⟩ := rfl
    have htipL' : p'.2 uL = g₁' (eI.symm r) ⟨a - 1, by omega⟩ := rfl
    have htipR : p.2 uR = g₂ (eI.symm r) ⟨a - 1, by omega⟩ := rfl
    have htipR' : p'.2 uR = g₂' (eI.symm r) ⟨a - 1, by omega⟩ := rfl
    simp only [starTip, Matrix.kroneckerMap_apply, Matrix.one_apply, genPiOpAt, cellOpAt,
      Matrix.of_apply]
    rw [htipL, htipL', htipR, htipR']
    by_cases hcond : (q₁ = q₁' ∧ q₂ = q₂') ∧
        ((∀ j : I, j ≠ eI.symm r → g₁ j = g₁' j) ∧
         (∀ k : Fin a, k ≠ ⟨a - 1, by omega⟩ → g₁ (eI.symm r) k = g₁' (eI.symm r) k) ∧
         (∀ j : I, j ≠ eI.symm r → g₂ j = g₂' j) ∧
         (∀ k : Fin a, k ≠ ⟨a - 1, by omega⟩ → g₂ (eI.symm r) k = g₂' (eI.symm r) k))
    · rcases hcond with ⟨⟨hq1, hq2⟩, ⟨hg1a, hg1b, hg2a, hg2b⟩⟩
      rw [ite_eq_left (hcore_iff.mpr ⟨hq1, hq2⟩),
        ite_eq_left (hcell_iff.mpr ⟨hg1a, hg1b, hg2a, hg2b⟩),
        ite_eq_left hq1, ite_eq_left hq2, ite_eq_left hg1a, ite_eq_left hg1b,
        ite_eq_left hg2a, ite_eq_left hg2b]
      ring
    · have hlhs0 : (if p.1 = p'.1 then (1 : ℂ) else 0) *
          (if ∀ z : SegNode N.segLen, z ≠ uL → z ≠ uR → p.2 z = p'.2 z
           then rightTipOp β (g₁ (eI.symm r) ⟨a - 1, by omega⟩) (g₁' (eI.symm r) ⟨a - 1, by omega⟩) *
                rightTipOp β (g₂ (eI.symm r) ⟨a - 1, by omega⟩) (g₂' (eI.symm r) ⟨a - 1, by omega⟩)
           else 0) = 0 := by
        by_cases h1 : p.1 = p'.1
        · have h2 : ¬ ∀ z : SegNode N.segLen, z ≠ uL → z ≠ uR → p.2 z = p'.2 z :=
            fun hc => hcond ⟨hcore_iff.mp h1, hcell_iff.mp hc⟩
          rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      have hrhs0 : ((if q₁ = q₁' then (1 : ℂ) else 0) *
            if ∀ j : I, j ≠ eI.symm r → g₁ j = g₁' j then
              if ∀ k : Fin a, k ≠ ⟨a - 1, by omega⟩ → g₁ (eI.symm r) k = g₁' (eI.symm r) k then
                rightTipOp β (g₁ (eI.symm r) ⟨a - 1, by omega⟩) (g₁' (eI.symm r) ⟨a - 1, by omega⟩)
              else 0
            else 0) *
          ((if q₂ = q₂' then (1 : ℂ) else 0) *
            if ∀ j : I, j ≠ eI.symm r → g₂ j = g₂' j then
              if ∀ k : Fin a, k ≠ ⟨a - 1, by omega⟩ → g₂ (eI.symm r) k = g₂' (eI.symm r) k then
                rightTipOp β (g₂ (eI.symm r) ⟨a - 1, by omega⟩) (g₂' (eI.symm r) ⟨a - 1, by omega⟩)
              else 0
            else 0) = 0 := by
        by_cases hq1 : q₁ = q₁'
        · by_cases hq2 : q₂ = q₂'
          · by_cases hg1a : ∀ j : I, j ≠ eI.symm r → g₁ j = g₁' j
            · by_cases hg1b : ∀ k : Fin a, k ≠ ⟨a - 1, by omega⟩ → g₁ (eI.symm r) k = g₁' (eI.symm r) k
              · by_cases hg2a : ∀ j : I, j ≠ eI.symm r → g₂ j = g₂' j
                · have hg2b : ¬ ∀ k : Fin a, k ≠ ⟨a - 1, by omega⟩ → g₂ (eI.symm r) k = g₂' (eI.symm r) k :=
                    fun h => hcond ⟨⟨hq1, hq2⟩, ⟨hg1a, hg1b, hg2a, h⟩⟩
                  rw [ite_eq_right hg2b, ite_eq_left hg2a, mul_zero, mul_zero]
                · rw [ite_eq_right hg2a, mul_zero, mul_zero]
              · rw [ite_eq_right hg1b, ite_eq_left hg1a, mul_zero, zero_mul]
            · rw [ite_eq_right hg1a, mul_zero, zero_mul]
          · rw [ite_eq_right hq2, zero_mul, mul_zero]
        · rw [ite_eq_right hq1, zero_mul, zero_mul]
      rw [hlhs0, hrhs0]
  -- Assemble `N.H₁ = N.H₀ + ∑ r, 1 ⊗ₖ nodeBond ...`
  change Matrix.reindex e e (N.H₀ + ∑ r : Fin d,
      (1 : Matrix (StarNetCoreIdx N.kind) (StarNetCoreIdx N.kind) ℂ) ⊗ₖ
        nodeBond (segTipNode N.hsegLen (N.joinL r)) (segTipNode N.hsegLen (N.joinR r))
          (N.joinL r).2 (N.joinR r).2) = _
  rw [reindex_add_eq, hH0]
  unfold doubledHam
  refine congrArg (kronSum (WireTrotter.starHam I a ha) (WireTrotter.starHam I a ha) + ·) ?_
  have hsum_re : Matrix.reindex e e (∑ r : Fin d,
        (1 : Matrix (StarNetCoreIdx N.kind) (StarNetCoreIdx N.kind) ℂ) ⊗ₖ
          nodeBond (segTipNode N.hsegLen (N.joinL r)) (segTipNode N.hsegLen (N.joinR r))
            (N.joinL r).2 (N.joinR r).2) =
      ∑ r : Fin d, ∑ β : Fin 3, starTip I a ha (eI.symm r) β ⊗ₖ starTip I a ha (eI.symm r) β := by
    rw [reindex_sum_eq]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold nodeBond
    have hksum : (1 : Matrix (StarNetCoreIdx N.kind) (StarNetCoreIdx N.kind) ℂ) ⊗ₖ
          (∑ α : Fin 3, nodeOpAt (segTipNode N.hsegLen (N.joinL r)) (sideTipOp (N.joinL r).2 α) *
            nodeOpAt (segTipNode N.hsegLen (N.joinR r)) (sideTipOp (N.joinR r).2 α)) =
        ∑ α : Fin 3, (1 : Matrix (StarNetCoreIdx N.kind) (StarNetCoreIdx N.kind) ℂ) ⊗ₖ
          (nodeOpAt (segTipNode N.hsegLen (N.joinL r)) (sideTipOp (N.joinL r).2 α) *
            nodeOpAt (segTipNode N.hsegLen (N.joinR r)) (sideTipOp (N.joinR r).2 α)) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [hksum, reindex_sum_eq]
    exact Finset.sum_congr rfl fun β _ => hjoin r β
  rw [hsum_re]
  change ∑ r : Fin d, ∑ β : Fin 3, starTip I a ha (eI.symm r) β ⊗ₖ starTip I a ha (eI.symm r) β =
    ∑ k : Fin (Fintype.card I), ∑ β : Fin 3,
      starTip I a ha (gpOrd I k) β ⊗ₖ starTip I a ha (gpOrd I k) β
  let σ : Fin (Fintype.card I) ≃ Fin d := (gpOrd I).trans eI
  rw [← σ.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsymm : eI.symm (σ k) = gpOrd I k := by simp [σ]
  rw [hsymm]

/-- **Doubled-Star Partition Function Bound (Property 1 core)**:
    Uniformly over all `I` with `|I| ≤ 3`, all sufficiently large `a`, and all `τ` in the
    exponential-to-logarithmic window `C_t1 * (log(a + 2) + 1) ≤ τ` and `τ * exp(-c_p1 * a) ≤ 1/4`,
    the shifted doubled-star partition function satisfies
    `exp(2 * τ * starLocalOffset) * partFn (doubledHam (starPiece I a)) τ ≤ 10`. -/
theorem star_doubled_partFn_bound (h : BaseTraceHyp) :
    ∃ (c_p1 C_t1 : ℝ) (a_p1 : ℕ), 0 < c_p1 ∧ 0 < C_t1 ∧ 16 ≤ a_p1 ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] (hd3 : Fintype.card I ≤ 3)
        (a : ℕ) (_ha : a_p1 ≤ a) (ha1 : 1 ≤ a) (τ : ℝ),
        C_t1 * (Real.log ((a : ℝ) + 2) + 1) ≤ τ →
        τ * Real.exp (-c_p1 * (a : ℝ)) ≤ 1 / 4 →
        Real.exp (2 * τ * starLocalOffset h (Fintype.card I) hd3 a) *
          partFn (doubledHam_isHermitian (starPiece I a ha1).toTimeRevPiece) τ ≤ 10 := by
  -- Extract uniform constants for `d = 1, 2, 3` from `starNetwork_low_energies_near_offset` & `shiftedPartFn_poly`
  obtain ⟨C₀, hC₀_pos, hpoly⟩ := SegNetwork.shiftedPartFn_poly h
  obtain ⟨c1, g1, C1, p1, hc1, hg1, hC1, hp1, hnet1⟩ :=
    starNetwork_low_energies_near_offset h 2 0 1 4 (by norm_num)
  obtain ⟨c2, g2, C2, p2, hc2, hg2, hC2, hp2, hnet2⟩ :=
    starNetwork_low_energies_near_offset h 2 0 2 4 (by norm_num)
  obtain ⟨c3, g3, C3, p3, hc3, hg3, hC3, hp3, hnet3⟩ :=
    starNetwork_low_energies_near_offset h 2 0 3 4 (by norm_num)
  let c_min : ℝ := min c1 (min c2 c3)
  let g_min : ℝ := min g1 (min g2 g3)
  let C_max : ℝ := max C1 (max C2 C3)
  let p_max : ℕ := max p1 (max p2 p3)
  have hc_min : 0 < c_min := lt_min hc1 (lt_min hc2 hc3)
  have hg_min : 0 < g_min := lt_min hg1 (lt_min hg2 hg3)
  have hC_max : 0 < C_max := lt_of_lt_of_le hC1 (le_max_left _ _)
  let c_p1 : ℝ := c_min / 8
  have hc_p1 : 0 < c_p1 := by positivity
  -- Polynomial exponent upper bound `D_max` valid for all `d ∈ {1, 2, 3}` (kept opaque to avoid unfolding `openChainEndConst`)
  let K_max : ℝ := 8 * 2 + (3 / 4 : ℝ) * ((6 + 3 : ℕ) : ℝ)
  obtain ⟨c_end, hc_end_nn, hc_end_ge⟩ : ∃ c_end : ℝ, 0 ≤ c_end ∧ openChainEndConst h ≤ c_end :=
    ⟨max 0 (openChainEndConst h), le_max_left _ _, le_max_right _ _⟩
  let D_max : ℝ := (1 + 2 * K_max + c_end * 6) * C₀
  have hD_nn : 0 ≤ D_max := by dsimp [D_max, K_max]; positivity
  -- Choose `C_t1` so that `τ ≥ C_t1 * (log(a + 2) + 1)` implies:
  -- (i) `τ / 2 ≥ C₀ * log(6 * a + 2)`, and (ii) `(τ / 2) * g_min ≥ D_max * log(6 * a + 2) + 4`.
  obtain ⟨C_t1, hC_t1_ge1, hC_t1_ge2⟩ :
      ∃ C_t1 : ℝ, 4 * C₀ + 2 ≤ C_t1 ∧ 2 * (D_max * (Real.log 6 + 1) + 4) / g_min + 2 ≤ C_t1 :=
    ⟨max (4 * C₀ + 2) (2 * (D_max * (Real.log 6 + 1) + 4) / g_min + 2), le_max_left _ _, le_max_right _ _⟩
  have hC_t1 : 0 < C_t1 := by linarith only [hC₀_pos, hC_t1_ge1]
  -- Choose `a_p1 ≥ max 16 (4 * p_max + 4)` so that `C_max * exp(-c_min * p) ≤ exp(-c_p1 * a)` for `p = (a - 1) / 3`.
  obtain ⟨a_C, ha_C⟩ := exists_nat_gt (Real.log (C_max + 1) / c_p1)
  let a_p1 : ℕ := max (max 16 (4 * p_max + 4)) a_C
  refine ⟨c_p1, C_t1, a_p1, hc_p1, hC_t1, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro I _ _ hd3 a ha ha1 τ hτ_lo hτ_hi
  have ha16 : 16 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have hlog_pos : 0 < Real.log ((a : ℝ) + 2) := by
    have ha1r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    exact Real.log_pos (by linarith only [ha1r])
  have hτ_pos : 0 < τ := lt_of_lt_of_le (mul_pos hC_t1 (by linarith only [hlog_pos])) hτ_lo
  by_cases hd0 : Fintype.card I = 0
  · -- Degree-0 case: `starPiece I a ha` has `H = 0`, `doubledHam = 0`, `card = 4`.
    have : IsEmpty I := Fintype.card_eq_zero_iff.mp hd0
    have hH0 : doubledHam (starPiece I a ha1).toTimeRevPiece = 0 := by
      have hs0 : WireTrotter.starHam I a ha1 = 0 := by
        unfold WireTrotter.starHam genPiSum
        simp only [Finset.univ_eq_empty, Finset.sum_empty, Matrix.kronecker_zero, add_zero]
      have htip0 : ∑ r : Fin (Fintype.card I), ∑ β : Fin 3,
          (starPiece I a ha1).toTimeRevPiece.tip r β ⊗ₖ
          (starPiece I a ha1).toTimeRevPiece.tip r β = 0 := by
        have : IsEmpty (Fin (Fintype.card I)) := by rw [hd0]; infer_instance
        simp
      change kronSum (WireTrotter.starHam I a ha1) (WireTrotter.starHam I a ha1) +
        ∑ r : Fin (Fintype.card I), ∑ β : Fin 3,
          (starPiece I a ha1).toTimeRevPiece.tip r β ⊗ₖ
          (starPiece I a ha1).toTimeRevPiece.tip r β = 0
      rw [hs0, htip0, kronSum, Matrix.zero_kronecker, Matrix.kronecker_zero, add_zero, add_zero]
    have hcard_idx : Fintype.card (WireTrotter.StarIdx I a × WireTrotter.StarIdx I a) = 4 := by
      simp [WireTrotter.StarIdx]
    have hoff0 : starLocalOffset h (Fintype.card I) hd3 a = 0 := by
      unfold starLocalOffset; rw [dite_eq_left hd0]
    rw [hoff0, mul_zero, Real.exp_zero, one_mul]
    have hpf : partFn (doubledHam_isHermitian (starPiece I a ha1).toTimeRevPiece) τ = 4 := by
      rw [partFn_congr (doubledHam_isHermitian _)
        (Matrix.isHermitian_zero (n := WireTrotter.StarIdx I a × WireTrotter.StarIdx I a) (α := ℂ)) hH0 τ]
      set h0 := Matrix.isHermitian_zero (n := WireTrotter.StarIdx I a × WireTrotter.StarIdx I a) (α := ℂ)
      have heig : ∀ i, h0.eigenvalues i = 0 := fun i => by
        have hid := hermFunGen_id h0
        set U := h0.eigenvectorUnitary.1
        have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self h0.eigenvectorUnitary
        have hD0 : Matrix.diagonal (fun k => ((h0.eigenvalues k : ℝ) : ℂ)) = 0 := by
          calc Matrix.diagonal (fun k => ((h0.eigenvalues k : ℝ) : ℂ))
              = Uᴴ * (U * Matrix.diagonal (fun k => ((h0.eigenvalues k : ℝ) : ℂ)) * Uᴴ) * U := by
                  simp only [Matrix.mul_assoc, hU2, Matrix.mul_one]
                  rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul]
            _ = Uᴴ * 0 * U := congrArg (fun M => Uᴴ * M * U) hid
            _ = 0 := by simp
        simpa using congrFun (congrFun hD0 i) i
      unfold partFn
      simp only [heig, mul_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, hcard_idx]
      norm_num
    rw [hpf]; norm_num
  · -- Degree `d ∈ {1, 2, 3}` case: reduce to `dblStarNet d hd1 hd3 a ha1`.
    have hd1 : 1 ≤ Fintype.card I := Nat.pos_of_ne_zero hd0
    let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    let N := dblStarNet (Fintype.card I) hd1 hd3 a ha1
    let p : ℕ := (a - 1) / 3
    have hp_ge2 : 2 ≤ p := by dsimp [p]; omega
    have hp_pmax : p_max ≤ p := by
      have ha_pmax : 4 * p_max + 4 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
      dsimp [p]; omega
    have hsep : N.WellSeparated p := dblStarNet_wellSeparated (Fintype.card I) hd1 hd3 a ha1
    have hlen : ∀ s : StarNetSeg N.kind 0, p ≤ N.segLen s ∧ (N.segLen s : ℝ) ≤ 4 * (p : ℝ) := fun s => by
      cases s with
      | inr w => exact Fin.elim0 w
      | inl vr =>
        change p ≤ a ∧ (a : ℝ) ≤ 4 * (p : ℝ)
        exact ⟨by dsimp [p]; omega, by exact_mod_cast (by dsimp [p]; omega : a ≤ 4 * p)⟩
    -- Obtain `starNetwork_low_energies_near_offset` data for `d ∈ {1, 2, 3}` with exact band `δ ≤ exp(-c_p1 * a)`
    have hδ_bound : ∀ {c C : ℝ}, c_min ≤ c → 0 < C → C ≤ C_max →
        C * Real.exp (-c * (p : ℝ)) ≤ Real.exp (-c_p1 * (a : ℝ)) := fun {c C} hc hC_pos hC => by
      have ha_geC : Real.log (C_max + 1) / c_p1 < (a : ℝ) :=
        lt_of_lt_of_le ha_C (Nat.cast_le.mpr (le_trans (le_max_right _ _) ha))
      have hC_exp : C_max ≤ Real.exp (c_p1 * (a : ℝ)) := by
        have h1 : Real.log (C_max + 1) < c_p1 * (a : ℝ) := by
          have h := (div_lt_iff₀ hc_p1).mp ha_geC
          linarith only [h]
        have h2 := Real.exp_le_exp.mpr h1.le
        rw [Real.exp_log (by linarith only [hC_max])] at h2
        linarith only [h2]
      have hpa : (a : ℝ) ≤ 4 * (p : ℝ) := by exact_mod_cast (by dsimp [p]; omega : a ≤ 4 * p)
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      calc C * Real.exp (-c * (p : ℝ))
          ≤ C_max * Real.exp (-c_min * (p : ℝ)) :=
            mul_le_mul hC (Real.exp_le_exp.mpr (by nlinarith only [hc, hp_nn])) (Real.exp_pos _).le hC_max.le
        _ ≤ Real.exp (c_p1 * (a : ℝ)) * Real.exp (-c_min * (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hC_exp (Real.exp_pos _).le
        _ = Real.exp (c_p1 * (a : ℝ) - c_min * (p : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-c_p1 * (a : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hc8 : 8 * c_p1 = c_min := by dsimp [c_p1]; ring
            nlinarith only [hc8, hpa, hc_p1, hp_nn]
    have hspec_all : ∀ (d : ℕ) (hd1' : 1 ≤ d) (hd3' : d ≤ 3),
        let N' := dblStarNet d hd1' hd3' a ha1
        have hsep' : N'.WellSeparated p := dblStarNet_wellSeparated d hd1' hd3' a ha1
        ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ Real.exp (-c_p1 * (a : ℝ)) ∧
          have hH₁' : N'.H₁.IsHermitian := N'.hH₁ hp_ge2 hsep'
          let E₁' := hermGroundEnergy hH₁'
          let E_star' := networkEnergyOffset h N'
          |E₁' - E_star'| ≤ δ ∧
          (Finset.univ.filter fun i : N'.Idx => |hH₁'.eigenvalues i - E_star'| ≤ δ).card = 4 ∧
          (∀ i : N'.Idx, |hH₁'.eigenvalues i - E_star'| ≤ δ ∨ E₁' + g_min ≤ hH₁'.eigenvalues i) := by
      intro d hd1' hd3'
      have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases hd_cases with rfl | rfl | rfl
      · let N' := dblStarNet 1 hd1' hd3' a ha1
        have hsep' : N'.WellSeparated p := dblStarNet_wellSeparated 1 hd1' hd3' a ha1
        have hlen' : ∀ s : StarNetSeg N'.kind 0, p ≤ N'.segLen s ∧ (N'.segLen s : ℝ) ≤ 4 * (p : ℝ) := fun s => by
          cases s with
          | inr w => exact Fin.elim0 w
          | inl vr => change p ≤ a ∧ (a : ℝ) ≤ 4 * (p : ℝ); exact ⟨by dsimp [p]; omega, by exact_mod_cast (by dsimp [p]; omega : a ≤ 4 * p)⟩
        obtain ⟨hE, hcard, hall⟩ := hnet1 p (le_trans (le_max_left _ _) hp_pmax) hp_ge2 N' hlen' hsep'
        have hnum : 2 ^ N'.numQubits = 4 := by rw [dblStarNet_numQubits]; norm_num
        rw [hnum] at hcard
        exact ⟨C1 * Real.exp (-c1 * (p : ℝ)), by positivity,
          hδ_bound (min_le_left _ _) hC1 (le_max_left _ _),
          hE, hcard, fun i => (hall i).imp id (fun h => by linarith only [h, min_le_left g1 (min g2 g3)])⟩
      · let N' := dblStarNet 2 hd1' hd3' a ha1
        have hsep' : N'.WellSeparated p := dblStarNet_wellSeparated 2 hd1' hd3' a ha1
        have hlen' : ∀ s : StarNetSeg N'.kind 0, p ≤ N'.segLen s ∧ (N'.segLen s : ℝ) ≤ 4 * (p : ℝ) := fun s => by
          cases s with
          | inr w => exact Fin.elim0 w
          | inl vr => change p ≤ a ∧ (a : ℝ) ≤ 4 * (p : ℝ); exact ⟨by dsimp [p]; omega, by exact_mod_cast (by dsimp [p]; omega : a ≤ 4 * p)⟩
        obtain ⟨hE, hcard, hall⟩ := hnet2 p (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp_pmax) hp_ge2 N' hlen' hsep'
        have hnum : 2 ^ N'.numQubits = 4 := by rw [dblStarNet_numQubits]; norm_num
        rw [hnum] at hcard
        exact ⟨C2 * Real.exp (-c2 * (p : ℝ)), by positivity,
          hδ_bound (le_trans (min_le_right _ _) (min_le_left _ _)) hC2 (le_trans (le_max_left _ _) (le_max_right _ _)),
          hE, hcard, fun i => (hall i).imp id (fun h => by linarith only [h, le_trans (min_le_right g1 (min g2 g3)) (min_le_left g2 g3)])⟩
      · let N' := dblStarNet 3 hd1' hd3' a ha1
        have hsep' : N'.WellSeparated p := dblStarNet_wellSeparated 3 hd1' hd3' a ha1
        have hlen' : ∀ s : StarNetSeg N'.kind 0, p ≤ N'.segLen s ∧ (N'.segLen s : ℝ) ≤ 4 * (p : ℝ) := fun s => by
          cases s with
          | inr w => exact Fin.elim0 w
          | inl vr => change p ≤ a ∧ (a : ℝ) ≤ 4 * (p : ℝ); exact ⟨by dsimp [p]; omega, by exact_mod_cast (by dsimp [p]; omega : a ≤ 4 * p)⟩
        obtain ⟨hE, hcard, hall⟩ := hnet3 p (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp_pmax) hp_ge2 N' hlen' hsep'
        have hnum : 2 ^ N'.numQubits = 4 := by rw [dblStarNet_numQubits]; norm_num
        rw [hnum] at hcard
        exact ⟨C3 * Real.exp (-c3 * (p : ℝ)), by positivity,
          hδ_bound (le_trans (min_le_right _ _) (min_le_right _ _)) hC3 (le_trans (le_max_right _ _) (le_max_right _ _)),
          hE, hcard, fun i => (hall i).imp id (fun h => by linarith only [h, le_trans (min_le_right g1 (min g2 g3)) (min_le_right g2 g3)])⟩
    obtain ⟨δ, hδ_nn, hδ_le, hE_diff, hlow_card, hall_spec⟩ := hspec_all (Fintype.card I) hd1 hd3
    have hH₁ : N.H₁.IsHermitian := N.hH₁ hp_ge2 hsep
    let E₁ := hermGroundEnergy hH₁
    let E_star := networkEnergyOffset h N
    -- Reindex `partFn` from `doubledHam` to `N.H₁`
    have hpf_eq : partFn (doubledHam_isHermitian (starPiece I a ha1).toTimeRevPiece) τ = partFn hH₁ τ := by
      have hre := dblStarNet_H₁_equiv_doubledHam hd1 hd3 eI a ha1
      have h1 : partFn (doubledHam_isHermitian (starPiece I a ha1).toTimeRevPiece) τ =
          partFn (isHermitian_reindex (dblStarEquiv hd1 hd3 eI a ha1) hH₁) τ :=
        partFn_congr (doubledHam_isHermitian _) (isHermitian_reindex _ hH₁) hre.symm τ
      rw [h1]
      exact partFn_reindex (dblStarEquiv hd1 hd3 eI a ha1) hH₁ τ
    rw [hpf_eq]
    have hoff_eq : 2 * τ * starLocalOffset h (Fintype.card I) hd3 a = τ * E_star := by
      dsimp only [E_star, N]; rw [dblStarNet_offset_eq h (Fintype.card I) hd1 hd3 a ha1]; ring
    rw [hoff_eq]
    -- Apply `SegNetwork.shiftedPartFn_poly h` to `N.toSegNetwork` at `τ / 2`
    obtain ⟨t₀, ht₀_le, hpoly_N⟩ := hpoly N.toSegNetwork hp_ge2 hsep
    have hM_le : ((∑ s : StarNetSeg N.kind 0, N.toSegNetwork.len s : ℕ) : ℝ) ≤ 6 * (a : ℝ) := by
      have hM_nat : (∑ s : StarNetSeg N.kind 0, N.toSegNetwork.len s) = 2 * Fintype.card I * a := by
        rw [Fintype.sum_sum_type]
        have h1 : (∑ vr : (Σ v : Fin 2, Fin (N.kind v).deg), N.toSegNetwork.len (Sum.inl vr)) =
            2 * Fintype.card I * a := by
          change ∑ vr : (Σ v : Fin 2, Fin (N.kind v).deg), a = 2 * Fintype.card I * a
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_sigma]
          simp only [N, dblStarNet, CenterKind.deg, Fintype.card_fin, Finset.sum_const,
            Finset.card_univ, smul_eq_mul]
        have h2 : (∑ w : Fin 0, N.toSegNetwork.len (Sum.inr w)) = 0 := by simp
        rw [h1, h2, add_zero]
      rw [hM_nat]
      have hnat : 2 * Fintype.card I * a ≤ 6 * a := Nat.mul_le_mul_right a (by omega)
      have hcast : ((2 * Fintype.card I * a : ℕ) : ℝ) ≤ ((6 * a : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast ⊢; exact hcast
    have hlog6 : Real.log (6 * (a : ℝ) + 2) ≤ (Real.log 6 + 1) * (Real.log ((a : ℝ) + 2) + 1) := by
      have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have hle6 : 6 * (a : ℝ) + 2 ≤ 6 * ((a : ℝ) + 2) := by linarith only [ha_nn]
      have h1 : Real.log (6 * (a : ℝ) + 2) ≤ Real.log (6 * ((a : ℝ) + 2)) :=
        Real.log_le_log (by positivity) hle6
      rw [Real.log_mul (by norm_num) (by positivity)] at h1
      have hlog6_pos : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
      nlinarith only [h1, hlog6_pos, hlog_pos]
    have hlogM_le : Real.log (((∑ s : StarNetSeg N.kind 0, N.toSegNetwork.len s : ℕ) : ℝ) + 2) ≤
        Real.log (6 * (a : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith only [hM_le])
    have hτ2_ge_t₀ : t₀ ≤ τ / 2 := by
      have hC1 : 4 * C₀ + 2 ≤ C_t1 := hC_t1_ge1
      have hlog6_le2 : Real.log 6 ≤ 2 := by
        have h6 : (6 : ℝ) ≤ Real.exp 2 := by
          have he2 : (7 : ℝ) < Real.exp 2 := by
            have h1 := Real.exp_one_gt_d9
            have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            nlinarith only [h1, h2]
          linarith only [he2]
        calc Real.log 6 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h6
          _ = 2 := Real.log_exp 2
      have hlog_bound : Real.log (((∑ s : StarNetSeg N.kind 0, N.toSegNetwork.len s : ℕ) : ℝ) + 2) ≤
          2 * (Real.log ((a : ℝ) + 2) + 1) := by
        have h1 : Real.log (6 * (a : ℝ) + 2) ≤ Real.log 6 + Real.log ((a : ℝ) + 2) := by
          have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
          have hle6 : 6 * (a : ℝ) + 2 ≤ 6 * ((a : ℝ) + 2) := by linarith only [ha_nn]
          rw [← Real.log_mul (by norm_num) (by positivity)]
          exact Real.log_le_log (by positivity) hle6
        linarith only [hlogM_le, h1, hlog6_le2, hlog_pos]
      calc t₀ ≤ C₀ * Real.log (((∑ s : StarNetSeg N.kind 0, N.toSegNetwork.len s : ℕ) : ℝ) + 2) := ht₀_le
        _ ≤ C₀ * (2 * (Real.log ((a : ℝ) + 2) + 1)) := mul_le_mul_of_nonneg_left hlog_bound hC₀_pos.le
        _ = (2 * C₀) * (Real.log ((a : ℝ) + 2) + 1) := by ring
        _ ≤ (C_t1 / 2) * (Real.log ((a : ℝ) + 2) + 1) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC1]) (by linarith only [hlog_pos])
        _ ≤ τ / 2 := by linarith only [hτ_lo]
    have hspf_le : shiftedPartFn hH₁ (τ / 2) ≤ 4 * (6 * (a : ℝ) + 2) ^ D_max := by
      have h1 := (hpoly_N (τ / 2) hτ2_ge_t₀).2
      have hcard_core : (Fintype.card (StarNetCoreIdx N.kind) : ℝ) = 4 := by
        have hc : Fintype.card (StarNetCoreIdx N.kind) = 4 := by
          unfold StarNetCoreIdx
          rw [Fintype.card_pi]
          simp [N, dblStarNet, CenterKind.CoreIdx]
        exact_mod_cast hc
      rw [hcard_core] at h1
      refine le_trans h1 ?_
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hK_le : N.toSegNetwork.K_ext +
            (3 / 4 : ℝ) * ((Fintype.card (Σ v : Fin 2, Fin (N.kind v).deg) + Fintype.card I : ℕ) : ℝ) ≤ K_max := by
        have hKext : N.toSegNetwork.K_ext = 8 * (2 : ℝ) := rfl
        have hc_sig : Fintype.card (Σ v : Fin 2, Fin (N.kind v).deg) = 2 * Fintype.card I := by
          simp [N, dblStarNet, CenterKind.deg]
        rw [hKext, hc_sig]
        dsimp [K_max]
        have hd_le : ((2 * Fintype.card I + Fintype.card I : ℕ) : ℝ) ≤ ((6 + 3 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * Fintype.card I + Fintype.card I ≤ 6 + 3)
        norm_num at hd_le ⊢
        linarith only [hd_le]
      have hS_card : (Fintype.card (StarNetSeg N.kind 0) : ℝ) ≤ 6 := by
        have hc_seg : Fintype.card (StarNetSeg N.kind 0) = 2 * Fintype.card I := by
          simp [StarNetSeg, N, dblStarNet, CenterKind.deg]
        rw [hc_seg]; exact_mod_cast (by omega : 2 * Fintype.card I ≤ 6)
      have hD_le : (1 + 2 * (N.toSegNetwork.K_ext +
            (3 / 4 : ℝ) * ((Fintype.card (Σ v : Fin 2, Fin (N.kind v).deg) + Fintype.card I : ℕ) : ℝ)) +
            openChainEndConst h * (Fintype.card (StarNetSeg N.kind 0) : ℝ)) * C₀ ≤ D_max := by
        dsimp [D_max]
        refine mul_le_mul_of_nonneg_right ?_ hC₀_pos.le
        have h2 : openChainEndConst h * (Fintype.card (StarNetSeg N.kind 0) : ℝ) ≤
            c_end * 6 :=
          calc openChainEndConst h * (Fintype.card (StarNetSeg N.kind 0) : ℝ)
              ≤ c_end * (Fintype.card (StarNetSeg N.kind 0) : ℝ) :=
                mul_le_mul_of_nonneg_right hc_end_ge (Nat.cast_nonneg _)
            _ ≤ c_end * 6 :=
                mul_le_mul_of_nonneg_left hS_card hc_end_nn
        linarith only [hK_le, h2]
      have hbase_ge1 : (1 : ℝ) ≤ ((∑ s : StarNetSeg N.kind 0, N.toSegNetwork.len s : ℕ) : ℝ) + 2 := by
        have hnn : (0 : ℝ) ≤ ((∑ s : StarNetSeg N.kind 0, N.toSegNetwork.len s : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith only [hnn]
      calc (((∑ s : StarNetSeg N.kind 0, N.toSegNetwork.len s : ℕ) : ℝ) + 2) ^
              ((1 + 2 * (N.toSegNetwork.K_ext +
                (3 / 4 : ℝ) * ((Fintype.card (Σ v : Fin 2, Fin (N.kind v).deg) + Fintype.card I : ℕ) : ℝ)) +
                openChainEndConst h * (Fintype.card (StarNetSeg N.kind 0) : ℝ)) * C₀)
          ≤ (((∑ s : StarNetSeg N.kind 0, N.toSegNetwork.len s : ℕ) : ℝ) + 2) ^ D_max :=
            Real.rpow_le_rpow_of_exponent_le hbase_ge1 hD_le
        _ ≤ (6 * (a : ℝ) + 2) ^ D_max :=
            Real.rpow_le_rpow (by positivity) (by linarith only [hM_le]) hD_nn
    -- Split `exp(τ * E_star) * partFn hH₁ τ` into `low` (`card = 4`) and `high` (`λ_i ≥ E₁ + g_min`)
    have hτδ : τ * δ ≤ 1 / 4 := le_trans (mul_le_mul_of_nonneg_left hδ_le hτ_pos.le) hτ_hi
    have hexp_quarter : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
      have h := Real.exp_bound (x := (1 / 4 : ℝ)) (by norm_num) (n := 2) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, pow_one, div_one, zero_add] at h
      have h1 := (abs_le.mp h).2
      norm_num at h1
      linarith only [h1]
    let low : Finset N.Idx := Finset.univ.filter fun i => |hH₁.eigenvalues i - E_star| ≤ δ
    have hpf_sum : Real.exp (τ * E_star) * partFn hH₁ τ =
        ∑ i : N.Idx, Real.exp (-τ * (hH₁.eigenvalues i - E_star)) := by
      unfold partFn
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Real.exp_add]; congr 1; ring
    rw [hpf_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : N.Idx => |hH₁.eigenvalues i - E_star| ≤ δ)]
    have hlow_sum : ∑ i ∈ low, Real.exp (-τ * (hH₁.eigenvalues i - E_star)) ≤ 6 := by
      calc ∑ i ∈ low, Real.exp (-τ * (hH₁.eigenvalues i - E_star))
          ≤ ∑ _i ∈ low, Real.exp (1 / 4 : ℝ) := by
            refine Finset.sum_le_sum fun i hi => Real.exp_le_exp.mpr ?_
            have hbi := (abs_le.mp (Finset.mem_filter.mp hi).2).1
            nlinarith only [hbi, hτ_pos, hτδ]
        _ = (low.card : ℝ) * Real.exp (1 / 4 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 4 * Real.exp (1 / 4 : ℝ) := by rw [hlow_card]; norm_num
        _ ≤ 6 := by linarith only [hexp_quarter]
    have hhigh_sum : ∑ i ∈ Finset.univ.filter (fun i : N.Idx => ¬ |hH₁.eigenvalues i - E_star| ≤ δ),
          Real.exp (-τ * (hH₁.eigenvalues i - E_star)) ≤ 4 := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : N.Idx => ¬ |hH₁.eigenvalues i - E_star| ≤ δ),
          Real.exp (-τ * (hH₁.eigenvalues i - E_star)) ≤
            Real.exp (1 / 4 : ℝ) * Real.exp (-(τ / 2) * g_min) *
              Real.exp (-(τ / 2) * (hH₁.eigenvalues i - E₁)) := fun i hi => by
        have hnot := (Finset.mem_filter.mp hi).2
        have hgap : E₁ + g_min ≤ hH₁.eigenvalues i := (hall_spec i).resolve_left hnot
        have hE_lo : -(δ) ≤ E₁ - E_star := (abs_le.mp hE_diff).1
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        nlinarith only [hgap, hE_lo, hτ_pos, hτδ]
      calc ∑ i ∈ Finset.univ.filter (fun i : N.Idx => ¬ |hH₁.eigenvalues i - E_star| ≤ δ),
              Real.exp (-τ * (hH₁.eigenvalues i - E_star))
          ≤ ∑ i ∈ Finset.univ.filter (fun i : N.Idx => ¬ |hH₁.eigenvalues i - E_star| ≤ δ),
              Real.exp (1 / 4 : ℝ) * Real.exp (-(τ / 2) * g_min) *
                Real.exp (-(τ / 2) * (hH₁.eigenvalues i - E₁)) := Finset.sum_le_sum hterm
        _ ≤ ∑ i : N.Idx,
              Real.exp (1 / 4 : ℝ) * Real.exp (-(τ / 2) * g_min) *
                Real.exp (-(τ / 2) * (hH₁.eigenvalues i - E₁)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
        _ = Real.exp (1 / 4 : ℝ) * Real.exp (-(τ / 2) * g_min) * shiftedPartFn hH₁ (τ / 2) := by
            rw [← Finset.mul_sum]; rfl
        _ ≤ Real.exp (1 / 4 : ℝ) * Real.exp (-(τ / 2) * g_min) * (4 * (6 * (a : ℝ) + 2) ^ D_max) :=
            mul_le_mul_of_nonneg_left hspf_le (by positivity)
        _ ≤ (3 / 2 : ℝ) * (4 * Real.exp (-4)) := by
            have hdec : Real.exp (-(τ / 2) * g_min) * (6 * (a : ℝ) + 2) ^ D_max ≤ Real.exp (-4) := by
              rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 6 * (a : ℝ) + 2), ← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              have hC2 : 2 * (D_max * (Real.log 6 + 1) + 4) / g_min + 2 ≤ C_t1 := hC_t1_ge2
              have hτg : (D_max * (Real.log 6 + 1) + 4) * (Real.log ((a : ℝ) + 2) + 1) ≤ (τ / 2) * g_min := by
                have h1 : 2 * (D_max * (Real.log 6 + 1) + 4) / g_min * (Real.log ((a : ℝ) + 2) + 1) ≤ τ :=
                  le_trans (mul_le_mul_of_nonneg_right (by linarith only [hC2]) (by linarith only [hlog_pos])) hτ_lo
                have h2 := mul_le_mul_of_nonneg_right h1 hg_min.le
                have h3 : 2 * (D_max * (Real.log 6 + 1) + 4) / g_min * (Real.log ((a : ℝ) + 2) + 1) * g_min =
                    2 * ((D_max * (Real.log 6 + 1) + 4) * (Real.log ((a : ℝ) + 2) + 1)) := by
                  field_simp [hg_min.ne']
                linarith only [h2, h3]
              have hDlog := mul_le_mul_of_nonneg_left hlog6 hD_nn
              nlinarith only [hτg, hDlog, hlog_pos]
            have hmul : Real.exp (-(τ / 2) * g_min) * (4 * (6 * (a : ℝ) + 2) ^ D_max) ≤ 4 * Real.exp (-4) := by
              have : Real.exp (-(τ / 2) * g_min) * (4 * (6 * (a : ℝ) + 2) ^ D_max) =
                  4 * (Real.exp (-(τ / 2) * g_min) * (6 * (a : ℝ) + 2) ^ D_max) := by ring
              rw [this]; exact mul_le_mul_of_nonneg_left hdec (by norm_num)
            calc Real.exp (1 / 4 : ℝ) * Real.exp (-(τ / 2) * g_min) * (4 * (6 * (a : ℝ) + 2) ^ D_max)
                = Real.exp (1 / 4 : ℝ) * (Real.exp (-(τ / 2) * g_min) * (4 * (6 * (a : ℝ) + 2) ^ D_max)) := by ring
              _ ≤ (3 / 2 : ℝ) * (4 * Real.exp (-4)) :=
                mul_le_mul hexp_quarter hmul (by positivity) (by norm_num)
        _ ≤ 4 := by
            have he4 : Real.exp (-4 : ℝ) ≤ 1 / 2 := by
              rw [Real.exp_neg]
              have h4 : ((1 / 2 : ℝ)⁻¹) ≤ Real.exp 4 := by
                have h := Real.add_one_le_exp (4 : ℝ); norm_num; linarith only [h]
              exact (inv_le_comm₀ (Real.exp_pos 4) (by norm_num)).mpr h4
            linarith only [he4]
    linarith only [hlow_sum, hhigh_sum]

/-- **Property 1 (Uniform Euclidean Norm Bound for Normalized 1-Copy & 2-Copy Star Tensors)**:
    For ANY aspect ratio `a_t ≥ 1`, there exists `a_p1' ≥ 16` such that for all `a ≥ a_p1'`,
    all `t ∈ [a / a_t, a_t * a]`, any leg index type `I` with `|I| ≤ 3`, and any contraction
    `X` (`opNormBoundGen X 1`), eventually as `s → ∞`:
    - `vecNormC (exp(t * starLocalOffset) • gpVec (starPiece I a) X s t) ≤ 4`,
    - `vecNormC (exp(2 * t * starLocalOffset) • gpVec2 (starPiece I a) X s t) ≤ 4`. -/
theorem localStar_vecNormC_bound (h : BaseTraceHyp) (a_t : ℝ) (hat : 1 ≤ a_t) :
    ∃ a_p1' : ℕ, 16 ≤ a_p1' ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] (hd3 : Fintype.card I ≤ 3)
        (a : ℕ), a_p1' ≤ a → ∀ (ha1 : 1 ≤ a) (t : ℝ),
        (a : ℝ) / a_t ≤ t → t ≤ a_t * (a : ℝ) →
        ∀ {X : Matrix (WireTrotter.StarIdx I a) (WireTrotter.StarIdx I a) ℂ},
          opNormBoundGen X 1 →
          ∀ᶠ s : ℕ in atTop,
            vecNormC (((Real.exp (t * starLocalOffset h (Fintype.card I) hd3 a) : ℝ) : ℂ) •
              gpVec (starPiece I a ha1) X s t) ≤ 4 ∧
            vecNormC (((Real.exp (2 * t * starLocalOffset h (Fintype.card I) hd3 a) : ℝ) : ℂ) •
              gpVec2 (starPiece I a ha1) X s t) ≤ 4 := by
  obtain ⟨c_p1, C_t1, a_p1, hc_p1, hC_t1, ha_p1, hpf_bd⟩ := star_doubled_partFn_bound h
  -- Choose `a_p1' ≥ a_p1` so that for all `a ≥ a_p1'`, both `τ = t` and `τ = 2 * t` satisfy
  -- `C_t1 * (log(a + 2) + 1) ≤ τ` and `τ * exp(-c_p1 * a) ≤ 1/4`.
  obtain ⟨a_lo, _ha_lo⟩ := exists_nat_gt (2 * a_t * C_t1 * 4 + 2 * a_t * C_t1 + 4)
  -- Use `log(a + 2) ≤ 2 * √a` and `a ≤ (2 / c_p1) * exp(c_p1 * a / 2)`
  obtain ⟨a_log, ha_log⟩ := exists_nat_gt ((4 * a_t * C_t1) ^ 2 + 4)
  obtain ⟨a_exp, ha_exp⟩ := exists_nat_gt (Real.log (16 * a_t / c_p1 + 1) / (c_p1 / 2) + 4)
  let a_p1' : ℕ := max (max a_p1 a_lo) (max a_log a_exp)
  refine ⟨a_p1', le_trans ha_p1 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro I _ _ hd3 a ha ha1 t ht_lo ht_hi X hX
  have ha_ge1 : a_p1 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have ha16 : 16 ≤ a := le_trans ha_p1 ha_ge1
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos ha_pos (by linarith)) ht_lo
  -- Verify `τ ≥ C_t1 * (log(a + 2) + 1)` for `τ = t` (and hence `2 * t`)
  have hlog_le_sqrt : Real.log ((a : ℝ) + 2) + 1 ≤ 3 * Real.sqrt (a : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr ha_pos
    have hsq : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) := Real.sq_sqrt ha_pos.le
    have hge4 : (4 : ℝ) ≤ Real.sqrt (a : ℝ) := by
      have ha16r : (16 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha16
      have : (4 : ℝ) = Real.sqrt 16 := by norm_num
      rw [this]; exact Real.sqrt_le_sqrt ha16r
    have h1 : (a : ℝ) + 2 ≤ Real.exp (2 * Real.sqrt (a : ℝ)) := by
      have hexp2 := Real.sum_le_exp_of_nonneg (x := 2 * Real.sqrt (a : ℝ)) (by positivity) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, pow_one, div_one, zero_add] at hexp2
      norm_num at hexp2
      nlinarith
    have h2 : Real.log ((a : ℝ) + 2) ≤ 2 * Real.sqrt (a : ℝ) := by
      calc Real.log ((a : ℝ) + 2) ≤ Real.log (Real.exp (2 * Real.sqrt (a : ℝ))) :=
            Real.log_le_log (by positivity) h1
        _ = 2 * Real.sqrt (a : ℝ) := Real.log_exp _
    linarith
  have ht_ge_Ct : C_t1 * (Real.log ((a : ℝ) + 2) + 1) ≤ t := by
    have ha_gt_log : (4 * a_t * C_t1) ^ 2 < (a : ℝ) := by
      have h1 : (4 * a_t * C_t1) ^ 2 + 4 < (a : ℝ) :=
        lt_of_lt_of_le ha_log (Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha))
      linarith
    have hsqrt_gt : 4 * a_t * C_t1 ≤ Real.sqrt (a : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * a_t * C_t1)]
      exact Real.sqrt_le_sqrt ha_gt_log.le
    have hsq : Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) = (a : ℝ) := Real.mul_self_sqrt ha_pos.le
    have h1 : 3 * a_t * C_t1 * Real.sqrt (a : ℝ) ≤ (a : ℝ) := by
      have hnn : 0 ≤ Real.sqrt (a : ℝ) := Real.sqrt_nonneg _
      nlinarith
    have h2 : C_t1 * (3 * Real.sqrt (a : ℝ)) ≤ (a : ℝ) / a_t := by
      rw [le_div_iff₀ (by linarith : 0 < a_t)]; linarith
    exact le_trans (mul_le_mul_of_nonneg_left hlog_le_sqrt hC_t1.le) (le_trans h2 ht_lo)
  -- Verify `2 * t * exp(-c_p1 * a) ≤ 1/4` (and hence `t * exp(-c_p1 * a) ≤ 1/4`)
  have h2t_exp : (2 * t) * Real.exp (-c_p1 * (a : ℝ)) ≤ 1 / 4 := by
    have ha_gt_exp : Real.log (16 * a_t / c_p1 + 1) / (c_p1 / 2) < (a : ℝ) := by
      have h1 : Real.log (16 * a_t / c_p1 + 1) / (c_p1 / 2) + 4 < (a : ℝ) :=
        lt_of_lt_of_le ha_exp (Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha))
      linarith
    have hexp_half1 : 16 * a_t / c_p1 ≤ Real.exp ((c_p1 / 2) * (a : ℝ)) := by
      have h1 : Real.log (16 * a_t / c_p1 + 1) < (c_p1 / 2) * (a : ℝ) := by
        have h := (div_lt_iff₀ (by positivity : 0 < c_p1 / 2)).mp ha_gt_exp
        linarith
      have h2 := Real.exp_le_exp.mpr h1.le
      rw [Real.exp_log (by positivity)] at h2
      linarith
    have hexp_half2 : (c_p1 / 2) * (a : ℝ) ≤ Real.exp ((c_p1 / 2) * (a : ℝ)) := by
      have := Real.add_one_le_exp ((c_p1 / 2) * (a : ℝ)); linarith
    have hprod : 8 * a_t * (a : ℝ) ≤ Real.exp (c_p1 * (a : ℝ)) := by
      have hmul := mul_le_mul hexp_half1 hexp_half2 (by positivity) (Real.exp_pos _).le
      rw [← Real.exp_add] at hmul
      have hl : (16 * a_t / c_p1) * ((c_p1 / 2) * (a : ℝ)) = 8 * a_t * (a : ℝ) := by
        field_simp [hc_p1.ne']; ring
      have hr : (c_p1 / 2) * (a : ℝ) + (c_p1 / 2) * (a : ℝ) = c_p1 * (a : ℝ) := by ring
      rw [hl, hr] at hmul; exact hmul
    have hle1 : (2 * t) ≤ 2 * a_t * (a : ℝ) := by linarith
    calc (2 * t) * Real.exp (-c_p1 * (a : ℝ))
        ≤ (2 * a_t * (a : ℝ)) * Real.exp (-c_p1 * (a : ℝ)) :=
          mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
      _ = (2 * a_t * (a : ℝ)) / Real.exp (c_p1 * (a : ℝ)) := by rw [neg_mul, Real.exp_neg, div_eq_mul_inv]
      _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
          linarith
  have ht_exp : t * Real.exp (-c_p1 * (a : ℝ)) ≤ 1 / 4 := by
    have : 0 ≤ t * Real.exp (-c_p1 * (a : ℝ)) := by positivity
    linarith
  -- Apply `star_doubled_partFn_bound` at `τ = t` and `τ = 2 * t`
  have hpf1 : Real.exp (2 * t * starLocalOffset h (Fintype.card I) hd3 a) *
      partFn (doubledHam_isHermitian (starPiece I a ha1).toTimeRevPiece) t ≤ 10 :=
    hpf_bd hd3 a ha_ge1 ha1 t ht_ge_Ct ht_exp
  have hpf2 : Real.exp (2 * (2 * t) * starLocalOffset h (Fintype.card I) hd3 a) *
      partFn (doubledHam_isHermitian (starPiece I a ha1).toTimeRevPiece) (2 * t) ≤ 10 :=
    hpf_bd hd3 a ha_ge1 ha1 (2 * t) (by linarith) h2t_exp
  -- Bound the limits of `normSqG (gpVec ...)` and `normSqG (gpVec2 ...)` by `partFn ... t` and `partFn ... (2 * t)`
  set A := starPiece I a ha1
  set X_TR := A.U * X.map (starRingEnd ℂ) * A.Uᴴ
  have hXTR : opNormBoundGen X_TR 1 := opNormBoundGen_timeRev_conj A.toTimeRevPiece hX
  have hY : opNormBoundGen (X_TR ⊗ₖ X) 1 := by simpa using opNormBoundGen_kron hXTR hX
  set E := hermExp (doubledHam_isHermitian A.toTimeRevPiece) t
  have hE_herm : E.IsHermitian := hermExp_isHermitian (doubledHam_isHermitian A.toTimeRevPiece) t
  have hE_nn : ∀ i, 0 ≤ hE_herm.eigenvalues i :=
    herm_eigenvalues_nonneg_of_rayleigh_nonneg hE_herm fun v =>
      hermFunGen_rayleigh_nonneg (doubledHam_isHermitian A.toTimeRevPiece)
        (f := fun x => Real.exp (-t * x)) (fun _ => (Real.exp_pos _).le) v
  have hlim1_le : (((X_TR ⊗ₖ X) * E).trace).re ≤
      partFn (doubledHam_isHermitian A.toTimeRevPiece) t := by
    calc (((X_TR ⊗ₖ X) * E).trace).re
        ≤ ‖((X_TR ⊗ₖ X) * E).trace‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
      _ ≤ (E.trace).re := norm_trace_mul_herm_le hE_herm hE_nn hY
      _ = partFn (doubledHam_isHermitian A.toTimeRevPiece) t := (partFn_eq_trace_re _ t).symm
  have hlim2_le : ((E * (X_TR ⊗ₖ X) * E * (X_TR ⊗ₖ X)).trace).re ≤
      partFn (doubledHam_isHermitian A.toTimeRevPiece) (2 * t) := by
    have hEE_eq : E * E = hermExp (doubledHam_isHermitian A.toTimeRevPiece) (2 * t) := by
      dsimp only [E]; rw [← hermExp_add, two_mul]
    have htr_cyc : (E * (X_TR ⊗ₖ X) * E * (X_TR ⊗ₖ X)).trace =
        ((X_TR ⊗ₖ X) * E * (X_TR ⊗ₖ X) * E).trace := by
      calc (E * (X_TR ⊗ₖ X) * E * (X_TR ⊗ₖ X)).trace
          = ((X_TR ⊗ₖ X) * (E * (X_TR ⊗ₖ X) * E)).trace := Matrix.trace_mul_comm _ _
        _ = ((X_TR ⊗ₖ X) * E * (X_TR ⊗ₖ X) * E).trace := by simp only [Matrix.mul_assoc]
    calc ((E * (X_TR ⊗ₖ X) * E * (X_TR ⊗ₖ X)).trace).re
        ≤ ‖((X_TR ⊗ₖ X) * E * (X_TR ⊗ₖ X) * E).trace‖ := by
          rw [htr_cyc]; exact le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
      _ ≤ ((E * E).trace).re := norm_trace_mul_herm_mul_mul_le hE_herm hE_nn hY
      _ = partFn (doubledHam_isHermitian A.toTimeRevPiece) (2 * t) := by
          rw [hEE_eq, ← partFn_eq_trace_re]
  have hT1 := (tendsto_normSqG_gpVec A X ht_pos.le).const_mul
    (Real.exp (2 * t * starLocalOffset h (Fintype.card I) hd3 a))
  have hT2 := (tendsto_normSqG_gpVec2 A X ht_pos.le).const_mul
    (Real.exp (4 * t * starLocalOffset h (Fintype.card I) hd3 a))
  have hlim1_lt : Real.exp (2 * t * starLocalOffset h (Fintype.card I) hd3 a) *
      (((X_TR ⊗ₖ X) * E).trace).re < 16 := by
    have h1 := mul_le_mul_of_nonneg_left hlim1_le
      (Real.exp_pos (2 * t * starLocalOffset h (Fintype.card I) hd3 a)).le
    linarith
  have hlim2_lt : Real.exp (4 * t * starLocalOffset h (Fintype.card I) hd3 a) *
      ((E * (X_TR ⊗ₖ X) * E * (X_TR ⊗ₖ X)).trace).re < 16 := by
    have h1 := mul_le_mul_of_nonneg_left hlim2_le
      (Real.exp_pos (4 * t * starLocalOffset h (Fintype.card I) hd3 a)).le
    have h2 : 4 * t * starLocalOffset h (Fintype.card I) hd3 a =
        2 * (2 * t) * starLocalOffset h (Fintype.card I) hd3 a := by ring
    rw [h2] at h1 ⊢; linarith
  have hev1 := hT1.eventually (gt_mem_nhds hlim1_lt)
  have hev2 := hT2.eventually (gt_mem_nhds hlim2_lt)
  filter_upwards [hev1, hev2] with s hs1 hs2
  constructor
  · rw [vecNormC_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hsq : (Real.exp (t * starLocalOffset h (Fintype.card I) hd3 a) *
        vecNormC (gpVec A X s t)) ^ 2 ≤ 16 := by
      rw [mul_pow, ← Real.exp_nat_mul, vecNormC, Real.sq_sqrt (normSqG_nonneg _)]
      have h2 : (2 : ℕ) * (t * starLocalOffset h (Fintype.card I) hd3 a) =
          2 * t * starLocalOffset h (Fintype.card I) hd3 a := by push_cast; ring
      rw [h2]; exact hs1.le
    nlinarith [vecNormC_nonneg (gpVec A X s t), Real.exp_pos (t * starLocalOffset h (Fintype.card I) hd3 a)]
  · rw [vecNormC_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hsq : (Real.exp (2 * t * starLocalOffset h (Fintype.card I) hd3 a) *
        vecNormC (gpVec2 A X s t)) ^ 2 ≤ 16 := by
      rw [mul_pow, ← Real.exp_nat_mul, vecNormC, Real.sq_sqrt (normSqG_nonneg _)]
      have h4 : (2 : ℕ) * (2 * t * starLocalOffset h (Fintype.card I) hd3 a) =
          4 * t * starLocalOffset h (Fintype.card I) hd3 a := by push_cast; ring
      rw [h4]; exact hs2.le
    nlinarith [vecNormC_nonneg (gpVec2 A X s t), Real.exp_pos (2 * t * starLocalOffset h (Fintype.card I) hd3 a)]

/-! ### Part 3B: `SO(3)` Half-Turn Identities, Leading Vector Uniqueness & Wire Remainder Bounds -/

/-- `3 × 3` proper rotation (`∈ SO(3)`) performing a half-turn (`π`) about axis `α : Fin 3`. -/
def halfTurn3 (α : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i => if i = α then 1 else -1

lemma halfTurn3_so3 (α : Fin 3) :
    halfTurn3 α * (halfTurn3 α)ᵀ = 1 ∧ (halfTurn3 α).det = 1 := by
  constructor
  · fin_cases α <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [halfTurn3, Matrix.mul_apply, Fin.sum_univ_three])
  · fin_cases α <;> simp [halfTurn3, Fin.prod_univ_three]

/-- `3 × 3` proper rotation (`∈ SO(3)`) mapping the `z`-axis (`2`) to axis `α : Fin 3`. -/
def axisRotToZ : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ
  | ⟨0, _⟩ => Matrix.of ![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]]
  | ⟨1, _⟩ => Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]]
  | ⟨2, _⟩ => 1

lemma axisRotToZ_so3 (α : Fin 3) :
    axisRotToZ α * (axisRotToZ α)ᵀ = 1 ∧ (axisRotToZ α)ᵀ * axisRotToZ α = 1 ∧
      (axisRotToZ α).det = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · fin_cases α <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [axisRotToZ, Matrix.mul_apply, Fin.sum_univ_three])
  · fin_cases α <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [axisRotToZ, Matrix.mul_apply, Fin.sum_univ_three])
  · fin_cases α <;> simp [axisRotToZ, Matrix.det_fin_three]

lemma axisRotToZ_conj_halfTurn3 (α : Fin 3) :
    axisRotToZ α * halfTurn3 2 * (axisRotToZ α)ᵀ = halfTurn3 α := by
  fin_cases α <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [axisRotToZ, halfTurn3, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_three])

lemma histRotMat_halfTurn3 (s : ℕ) (α : Fin 3) :
    histRotMat s (halfTurn3 α) = histHalfTurnMat s α := by
  have hblk : ∀ a b : Fin 4, blockRot4 (halfTurn3 α) a b =
      if a = b then axisHalfTurnLabelSign α a else 0 := by
    intro a b
    fin_cases α <;> fin_cases a <;> fin_cases b <;>
      simp [blockRot4, halfTurn3, axisHalfTurnLabelSign]
  ext u v
  simp only [histRotMat, Matrix.of_apply, histHalfTurnMat, Matrix.diagonal_apply, hblk]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, histHalfTurnSign_eq_prod]
  · rw [ite_eq_right huv]
    have hex : ∃ ℓ : Fin s, u ℓ ≠ v ℓ := by
      by_contra hall; push Not at hall; exact huv (funext hall)
    obtain ⟨ℓ₀, hℓ₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (by rw [ite_eq_right hℓ₀])

lemma histHalfTurnMat_conj_axisRotToZ (s : ℕ) (α : Fin 3) :
    histRotMat s (axisRotToZ α) * histHalfTurnMat s 2 * (histRotMat s (axisRotToZ α))ᵀ =
      histHalfTurnMat s α := by
  rw [← histRotMat_halfTurn3 s 2, ← histRotMat_halfTurn3 s α,
    ← histRotMat_transpose, ← histRotMat_mul, ← histRotMat_mul, axisRotToZ_conj_halfTurn3]

lemma parityOp_eq_histHalfTurnMat_two (s : ℕ) :
    StarJoining.parityOp s = histHalfTurnMat s 2 := by
  ext u v
  simp only [StarJoining.parityOp, histHalfTurnMat, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, StarJoining.paritySign, histHalfTurnSign_eq_prod]
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    generalize u ℓ = x
    fin_cases x <;> simp [tipParitySign, axisHalfTurnLabelSign]
  · simp [huv]

lemma freeVec_eq_freeEndVec (s : ℕ) :
    StarJoining.freeVec s = TransferParity.freeEndVec s := by
  funext u
  simp only [StarJoining.freeVec, TransferParity.freeEndVec, Pi.single_apply]

lemma oddProjMat_histHalfTurnSign_eq (s : ℕ) (α : Fin 3) :
    oddProjMat (histHalfTurnSign s α) =
      (1 / 2 : ℝ) • ((1 : Matrix (HistIdx s) (HistIdx s) ℝ) - histHalfTurnMat s α) := by
  ext u v
  simp only [oddProjMat, oddProjDiag, histHalfTurnMat, Matrix.diagonal_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Real orthogonal conjugation invariance of `NetworkContraction.traceNormR`. -/
lemma traceNormR_conj_orth {H : Type*} [Fintype H] [DecidableEq H]
    {O : Matrix H H ℝ} (hO1 : O * Oᵀ = 1) (hO2 : Oᵀ * O = 1) (A : Matrix H H ℝ) :
    NetworkContraction.traceNormR (O * A * Oᵀ) = NetworkContraction.traceNormR A := by
  unfold NetworkContraction.traceNormR
  have hmap_mul : ∀ X Y : Matrix H H ℝ, ofRealMat (X * Y) = ofRealMat X * ofRealMat Y := fun X Y => by
    ext i j; simp [ofRealMat, Matrix.mul_apply]
  have hmap_T : ∀ X : Matrix H H ℝ, ofRealMat Xᵀ = (ofRealMat X)ᴴ := fun X => by
    ext i j; simp [ofRealMat]
  have hmap_one : ofRealMat (1 : Matrix H H ℝ) = 1 := by
    ext i j; simp only [ofRealMat, Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  have hU1 : ofRealMat O * (ofRealMat O)ᴴ = 1 := by
    rw [← hmap_T, ← hmap_mul, hO1, hmap_one]
  have hU2 : (ofRealMat O)ᴴ * ofRealMat O = 1 := by
    rw [← hmap_T, ← hmap_mul, hO2, hmap_one]
  rw [hmap_mul, hmap_mul, hmap_T]
  exact StarJoining.traceNorm_conj_unitary hU1 hU2 (ofRealMat A)

/-- For a real symmetric matrix `M`, `|v ⬝ᵥ (M *ᵥ v)| ≤ traceNormR M` for any unit vector `v`. -/
lemma abs_quad_le_traceNormR_of_isSymm {H : Type*} [Fintype H] [DecidableEq H]
    {M : Matrix H H ℝ} (hM : M.IsSymm) {v : H → ℝ} (hv : v ⬝ᵥ v = 1) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ NetworkContraction.traceNormR M := by
  have hMh : (ofRealMat M).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    have hij := congrFun (congrFun hM.eq i) j
    simp only [Matrix.transpose_apply] at hij
    simp [ofRealMat, hij]
  have htr : NetworkContraction.traceNormR M = ∑ i : H, |hMh.eigenvalues i| := by
    unfold NetworkContraction.traceNormR
    exact traceNorm_hermitian hMh
  set vC : H → ℂ := fun h => ((v h : ℝ) : ℂ)
  have hvC : normSqG vC = 1 := by
    unfold normSqG vC
    have hsum : ∑ h : H, Complex.normSq ((v h : ℝ) : ℂ) = v ⬝ᵥ v := by
      unfold dotProduct; refine Finset.sum_congr rfl fun h _ => by rw [Complex.normSq_ofReal]
    rw [hsum, hv]
  have hray_eq : rayleighG (ofRealMat M) vC = v ⬝ᵥ (M *ᵥ v) := by
    unfold rayleighG
    have hprod : star vC ⬝ᵥ (ofRealMat M *ᵥ vC) = (((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ)) := by
      simp only [dotProduct, mulVec, vC, ofRealMat, Pi.star_apply, Complex.star_def,
        Complex.conj_ofReal, Matrix.map_apply]
      push_cast; rfl
    rw [hprod, Complex.ofReal_re]
  rw [htr, ← hray_eq]
  -- Express `rayleighG (ofRealMat M) vC` in the eigenbasis of `hMh`
  set U := hMh.eigenvectorUnitary.1
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hMh.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hMh.eigenvectorUnitary
  set w : H → ℂ := Uᴴ *ᵥ vC
  have hw_norm : normSqG w = 1 := by
    rw [← normSqG_eq_dotProduct_re, ← hvC, ← normSqG_eq_dotProduct_re]
    dsimp only [w]
    rw [star_mulVec, conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
  have hM_eq : ofRealMat M = U * Matrix.diagonal (fun i => ((hMh.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    simpa [U, hermFunGen] using (hermFunGen_id hMh).symm
  have hray_w : rayleighG (ofRealMat M) vC = ∑ i : H, hMh.eigenvalues i * Complex.normSq (w i) := by
    have hstep1 : rayleighG (ofRealMat M) vC =
        (star vC ⬝ᵥ ((U * Matrix.diagonal (fun i => ((hMh.eigenvalues i : ℝ) : ℂ)) * Uᴴ) *ᵥ vC)).re :=
      congrArg (fun X => (star vC ⬝ᵥ (X *ᵥ vC)).re) hM_eq
    rw [hstep1]
    have hact : (U * Matrix.diagonal (fun i => ((hMh.eigenvalues i : ℝ) : ℂ)) * Uᴴ) *ᵥ vC =
        U *ᵥ (Matrix.diagonal (fun i => ((hMh.eigenvalues i : ℝ) : ℂ)) *ᵥ w) := by
      simp only [w, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [hact, Matrix.dotProduct_mulVec]
    have hst : star vC ᵥ* U = star w := by
      dsimp only [w]; rw [star_mulVec, conjTranspose_conjTranspose]
    rw [hst]
    have hsum : star w ⬝ᵥ (Matrix.diagonal (fun i => ((hMh.eigenvalues i : ℝ) : ℂ)) *ᵥ w) =
        ∑ i : H, ((hMh.eigenvalues i * Complex.normSq (w i) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.ofReal_mul, Complex.star_def]
      calc starRingEnd ℂ (w i) * (((hMh.eigenvalues i : ℝ) : ℂ) * w i)
          = ((hMh.eigenvalues i : ℝ) : ℂ) * (w i * starRingEnd ℂ (w i)) := by ring
        _ = ((hMh.eigenvalues i : ℝ) : ℂ) * ((Complex.normSq (w i) : ℝ) : ℂ) := by
              rw [Complex.mul_conj]
    rw [hsum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  rw [hray_w]
  calc |∑ i : H, hMh.eigenvalues i * Complex.normSq (w i)|
      ≤ ∑ i : H, |hMh.eigenvalues i * Complex.normSq (w i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : H, |hMh.eigenvalues i| * Complex.normSq (w i) := by
          refine Finset.sum_congr rfl fun i _ => by
            rw [abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
    _ ≤ ∑ i : H, |hMh.eigenvalues i| * 1 := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hle := Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (w j)) (Finset.mem_univ i)
          exact le_trans hle (le_of_eq hw_norm)
    _ = ∑ i : H, |hMh.eigenvalues i| := by simp

/-- **Uniqueness of the Dominant Eigenvector Across Different Lengths**:
    If `q` and `q'` are both leading unit eigenvectors of the symmetric matrix `A` with positive
    overlap with `f`, `q` is simple (`huniq`) with `traceNormR (A^k - outerR q q) ≤ 1/4`, and
    `1/2 ≤ |lam'|^k`, then `q' = q`! -/
lemma normTransferMat_leading_vec_unique {H : Type*} [Fintype H] [DecidableEq H]
    {A : Matrix H H ℝ} (hA : A.IsSymm) {f q q' : H → ℝ} {lam lam' : ℝ} {k : ℕ}
    (hq : q ⬝ᵥ q = 1) (hq' : q' ⬝ᵥ q' = 1)
    (hqf : 0 < q ⬝ᵥ f) (hq'f : 0 < q' ⬝ᵥ f)
    (heig : A *ᵥ q = lam • q) (heig' : A *ᵥ q' = lam' • q')
    (huniq : ∀ w : H → ℝ, A *ᵥ w = lam • w → w = (q ⬝ᵥ w) • q)
    (hrem : NetworkContraction.traceNormR (A ^ k - NetworkContraction.outerR q q) ≤ 1 / 4)
    (hlam' : (1 / 2 : ℝ) ≤ |lam'| ^ k) :
    q' = q := by
  have hpow_eig : ∀ n : ℕ, A ^ n *ᵥ q' = lam' ^ n • q' := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, heig', Matrix.mulVec_smul, ih, smul_smul]; ring_nf
  have hlam_eq : lam = lam' := by
    by_contra hne
    have horth : q ⬝ᵥ q' = 0 := by
      have h1 : lam * (q ⬝ᵥ q') = lam' * (q ⬝ᵥ q') := by
        calc lam * (q ⬝ᵥ q') = (lam • q) ⬝ᵥ q' := by rw [smul_dotProduct, smul_eq_mul]
          _ = (A *ᵥ q) ⬝ᵥ q' := by rw [heig]
          _ = q ⬝ᵥ (Aᵀ *ᵥ q') := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
          _ = q ⬝ᵥ (A *ᵥ q') := by rw [hA.eq]
          _ = q ⬝ᵥ (lam' • q') := by rw [heig']
          _ = lam' * (q ⬝ᵥ q') := by rw [dotProduct_smul, smul_eq_mul]
      have h2 : (lam - lam') * (q ⬝ᵥ q') = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)
    have hsymm_Ak : (A ^ k).IsSymm := by
      change (A ^ k)ᵀ = A ^ k; rw [Matrix.transpose_pow, hA.eq]
    have hsymm_out : (NetworkContraction.outerR q q).IsSymm := by
      change (NetworkContraction.outerR q q)ᵀ = NetworkContraction.outerR q q
      ext i j; simp [NetworkContraction.outerR, mul_comm]
    have hsymm_diff : (A ^ k - NetworkContraction.outerR q q).IsSymm := by
      change (A ^ k - NetworkContraction.outerR q q)ᵀ = A ^ k - NetworkContraction.outerR q q
      rw [Matrix.transpose_sub, hsymm_Ak.eq, hsymm_out.eq]
    have hquad : q' ⬝ᵥ ((A ^ k - NetworkContraction.outerR q q) *ᵥ q') = lam' ^ k := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hpow_eig k, dotProduct_smul, hq', smul_eq_mul, mul_one]
      have hout : q' ⬝ᵥ (NetworkContraction.outerR q q *ᵥ q') = 0 := by
        have h1 : NetworkContraction.outerR q q *ᵥ q' = (q ⬝ᵥ q') • q := by
          ext i; simp only [mulVec, dotProduct, NetworkContraction.outerR, Matrix.of_apply,
            Pi.smul_apply, smul_eq_mul]
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum, mul_comm]
        rw [h1, horth, zero_smul, dotProduct_zero]
      rw [hout, sub_zero]
    have hbd := abs_quad_le_traceNormR_of_isSymm hsymm_diff hq'
    rw [hquad, abs_pow] at hbd
    linarith
  have hcol : q' = (q ⬝ᵥ q') • q := huniq q' (by rw [hlam_eq]; exact heig')
  have hc_sq : (q ⬝ᵥ q') ^ 2 = 1 := by
    have h1 := hq'
    conv_lhs at h1 => rw [hcol]
    rw [smul_dotProduct, dotProduct_smul, hq, smul_eq_mul, smul_eq_mul, mul_one, ← sq] at h1
    exact h1
  rcases sq_eq_one_iff.mp hc_sq with hc1 | hcm1
  · rw [hcol, hc1, one_smul]
  · exfalso
    have hneg : q' ⬝ᵥ f = -(q ⬝ᵥ f) := by
      rw [hcol, hcm1, neg_one_smul, neg_dotProduct]
    linarith

/-- Positivity of `wM h B k hk` for any even `k ≥ 2` and `B ≥ 2` via `ring_twist_two_matching_lb`. -/
lemma wM_pos_of_even (h : BaseTraceHyp) {B : ℝ} (hB : 2 ≤ B) {k : ℕ} (hk : 0 < k) (heven : Even k) :
    0 < wM h B k hk := by
  have hZ := ringPartFn_pos k hk B
  have hlb := ring_twist_two_matching_lb k hk heven B hB
  have hdiff : 0 < ringPartFn k hk B - twistedRingPartFn k hk B :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZ) ((le_div_iff₀ hZ).mp hlb)
  unfold wM; positivity

/-- Trotter limit of `(oddProj s * (normTransferMat h s t) ^ k).trace` to `wM h t k hk` for even `k > 0`. -/
lemma tendsto_oddProj_normTransferMat_pow_trace (h : BaseTraceHyp) {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s : ℕ => (((normTransferMat h s t) ^ k).trace -
        (StarJoining.parityOp s * (normTransferMat h s t) ^ k).trace) / 2)
      atTop (nhds (wM h t k hk)) := by
  have h1 := (OpenChainGap.tendsto_transferMat_pow_trace k hk ht).sub
    (TransferParity.tendsto_histParityMat_mul_transferMat_pow_trace k hk ht)
  have h2 := (h1.const_mul (Real.exp (t * (k : ℝ) * bulkEnergy h))).div_const 2
  refine h2.congr fun s => ?_
  have hpar : StarJoining.parityOp s = histParityMat s := by
    rw [parityOp_eq_histHalfTurnMat_two, histHalfTurnMat_two]
  rw [hpar]
  unfold normTransferMat
  rw [smul_pow, Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    ← Real.exp_nat_mul]
  have hmul : (k : ℝ) * (t * bulkEnergy h) = t * (k : ℝ) * bulkEnergy h := by ring
  rw [hmul]; ring

/-- **Odd-Part Trace-Norm Bound on Intact Normalized Wires**:
    For ANY `k ≥ 2`, `t ≥ 2` with `k_even := 2 * (k / 2)`, if `(M^{k_even}).trace ≤ 2` and `q` is
    `SO(3)`-invariant, then for EVERY axis `α : Fin 3` and side `b : Bool`,
    `traceNormR (sideOddProj b (histHalfTurnSign s α) (M^k - outerR q q)) ≤ 2 * oddTrace(k_even)`. -/
lemma traceNormR_sideOddProj_normTransferMat_pow_le (h : BaseTraceHyp) (s : ℕ) (t : ℝ)
    (α : Fin 3) (b : Bool) (q : HistIdx s → ℝ)
    (hq_so3 : ∀ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 → R.det = 1 → histRotMat s R *ᵥ q = q)
    {k : ℕ} (hk2 : 2 ≤ k)
    (htr_le2 : ((normTransferMat h s t) ^ (2 * (k / 2))).trace ≤ 2) :
    let M := normTransferMat h s t
    let ke := 2 * (k / 2)
    NetworkContraction.traceNormR
        (sideOddProj b (histHalfTurnSign s α) (M ^ k - NetworkContraction.outerR q q)) ≤
      2 * (((M ^ ke).trace - (StarJoining.parityOp s * M ^ ke).trace) / 2) := by
  intro M ke
  have hke_ge2 : 2 ≤ ke := by dsimp [ke]; omega
  have hke_even : 2 ∣ ke := ⟨k / 2, rfl⟩
  -- Step 1: `outerR q q` is annihilated by `sideOddProj b (histHalfTurnSign s α)`
  have hq_even : ∀ u : HistIdx s, histHalfTurnSign s α u * q u = q u := fun u => by
    have hrot := hq_so3 (halfTurn3 α) (halfTurn3_so3 α).1 (halfTurn3_so3 α).2
    rw [histRotMat_halfTurn3] at hrot
    have hu := congrFun hrot u
    simpa [histHalfTurnMat, Matrix.mulVec_diagonal] using hu
  have hdrop_q : sideOddProj b (histHalfTurnSign s α) (M ^ k - NetworkContraction.outerR q q) =
      sideOddProj b (histHalfTurnSign s α) (M ^ k) := by
    have hz := sideOddProj_outerR_eq_zero b hq_even hq_even
    cases b with
    | false =>
      simp only [sideOddProj, Bool.false_eq_true, ↓reduceIte, mul_sub] at hz ⊢
      rw [hz, sub_zero]
    | true =>
      simp only [sideOddProj, ↓reduceIte, sub_mul] at hz ⊢
      rw [hz, sub_zero]
  rw [hdrop_q]
  -- Step 2: By symmetry of `M^k`, reduce to `b = false`
  have hM_symm : Mᵀ = M := (normTransferMat_isSymm h s t).eq
  have hMk_symm : (M ^ k)ᵀ = M ^ k := by rw [Matrix.transpose_pow, hM_symm]
  have hside : NetworkContraction.traceNormR (sideOddProj b (histHalfTurnSign s α) (M ^ k)) =
      NetworkContraction.traceNormR (oddProjMat (histHalfTurnSign s α) * M ^ k) := by
    cases b with
    | false => rfl
    | true => exact traceNormR_sideOddProj_symm (histHalfTurnSign s α) hMk_symm
  rw [hside]
  -- Step 3: Rotate axis `α` to axis `2` (`z`) via `O = histRotMat s (axisRotToZ α)`
  let O := histRotMat s (axisRotToZ α)
  have hO1 : O * Oᵀ = 1 := by
    dsimp only [O]; rw [← histRotMat_transpose, ← histRotMat_mul, (axisRotToZ_so3 α).1, histRotMat_one]
  have hO2 : Oᵀ * O = 1 := by
    dsimp only [O]; rw [← histRotMat_transpose, ← histRotMat_mul, (axisRotToZ_so3 α).2.1, histRotMat_one]
  have hOM : O * M = M * O :=
    histRotMat_comm_normTransferMat h s t (axisRotToZ α) (axisRotToZ_so3 α).1 (axisRotToZ_so3 α).2.2
  have hOM_pow : ∀ n : ℕ, O * M ^ n = M ^ n * O := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hOM, ← Matrix.mul_assoc]
  have hOMk : O * M ^ k = M ^ k * O := hOM_pow k
  have hO_conj : O * (oddProjMat (histHalfTurnSign s 2) * M ^ k) * Oᵀ =
      oddProjMat (histHalfTurnSign s α) * M ^ k := by
    have hP_conj : O * oddProjMat (histHalfTurnSign s 2) * Oᵀ = oddProjMat (histHalfTurnSign s α) := by
      rw [oddProjMat_histHalfTurnSign_eq, oddProjMat_histHalfTurnSign_eq,
        Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, Matrix.mul_one, hO1,
        histHalfTurnMat_conj_axisRotToZ]
    calc O * (oddProjMat (histHalfTurnSign s 2) * M ^ k) * Oᵀ
        = (O * oddProjMat (histHalfTurnSign s 2)) * (M ^ k * Oᵀ) := by simp only [Matrix.mul_assoc]
      _ = (O * oddProjMat (histHalfTurnSign s 2) * Oᵀ) * (O * M ^ k * Oᵀ) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Oᵀ O, hO2, Matrix.one_mul]
      _ = oddProjMat (histHalfTurnSign s α) * (M ^ k * (O * Oᵀ)) := by
            rw [hP_conj, hOMk, Matrix.mul_assoc]
      _ = oddProjMat (histHalfTurnSign s α) * M ^ k := by rw [hO1, Matrix.mul_one]
  rw [← hO_conj, traceNormR_conj_orth hO1 hO2]
  -- Step 4: Evaluate `traceNormR (oddProjMat (histHalfTurnSign s 2) * M^k)` in the joint eigenbasis
  obtain ⟨u, lam, sgn, hu_orth, hu_eig, hu_par, hsgn_pm, htr_id⟩ :=
    normTransferMat_odd_trace_identity h s t
  -- Build orthogonal matrix `U_eig` whose columns are `u j`
  let U_eig : Matrix (HistIdx s) (HistIdx s) ℝ := Matrix.of fun i j => u j i
  have hU_orth2 : U_eigᵀ * U_eig = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U_eig, Matrix.of_apply, Matrix.one_apply]
    exact hu_orth i j
  have hU_orth1 : U_eig * U_eigᵀ = 1 := mul_eq_one_comm.mp hU_orth2
  have hM_pow_eig : ∀ (n : ℕ) (j : HistIdx s), M ^ n *ᵥ u j = (lam j) ^ n • u j := fun n j => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hu_eig, Matrix.mulVec_smul, ih, smul_smul]; ring_nf
  have hP2_eq : oddProjMat (histHalfTurnSign s 2) =
      (1 / 2 : ℝ) • ((1 : Matrix (HistIdx s) (HistIdx s) ℝ) - StarJoining.parityOp s) := by
    rw [oddProjMat_histHalfTurnSign_eq, parityOp_eq_histHalfTurnMat_two]
  have hdiag_eq : oddProjMat (histHalfTurnSign s 2) * M ^ k =
      U_eig * Matrix.diagonal (fun j => if sgn j = -1 then (lam j) ^ k else 0) * U_eigᵀ := by
    have hmul : (oddProjMat (histHalfTurnSign s 2) * M ^ k) * U_eig =
        U_eig * Matrix.diagonal (fun j => if sgn j = -1 then (lam j) ^ k else 0) := by
      ext i j
      have hcol : ∀ (X : Matrix (HistIdx s) (HistIdx s) ℝ), (X * U_eig) i j = (X *ᵥ u j) i := fun X => by
        simp [Matrix.mul_apply, mulVec, dotProduct, U_eig]
      rw [hcol, ← Matrix.mulVec_mulVec, hM_pow_eig k j, Matrix.mulVec_smul, hP2_eq,
        Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hu_par j]
      simp only [Matrix.mul_diagonal, U_eig, Matrix.of_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rcases hsgn_pm j with hp | hm
      · rw [hp, ite_eq_right (by norm_num : (1 : ℝ) ≠ -1)]; ring
      · rw [hm, ite_eq_left rfl]; ring
    calc oddProjMat (histHalfTurnSign s 2) * M ^ k
        = (oddProjMat (histHalfTurnSign s 2) * M ^ k) * (U_eig * U_eigᵀ) := by rw [hU_orth1, Matrix.mul_one]
      _ = ((oddProjMat (histHalfTurnSign s 2) * M ^ k) * U_eig) * U_eigᵀ := by rw [← Matrix.mul_assoc]
      _ = U_eig * Matrix.diagonal (fun j => if sgn j = -1 then (lam j) ^ k else 0) * U_eigᵀ := by rw [hmul]
  have htn_eq : NetworkContraction.traceNormR (oddProjMat (histHalfTurnSign s 2) * M ^ k) =
      ∑ j ∈ Finset.univ.filter (fun j => sgn j = -1), |lam j| ^ k := by
    rw [hdiag_eq]
    unfold NetworkContraction.traceNormR
    have hmap_mul : ∀ X Y : Matrix (HistIdx s) (HistIdx s) ℝ,
        ofRealMat (X * Y) = ofRealMat X * ofRealMat Y := fun X Y => by
      ext a b; simp [ofRealMat, Matrix.mul_apply]
    have hmap_T : ofRealMat U_eigᵀ = (ofRealMat U_eig)ᴴ := by ext a b; simp [ofRealMat]
    have hmap_one : ofRealMat (1 : Matrix (HistIdx s) (HistIdx s) ℝ) = 1 := by
      ext a b; simp only [ofRealMat, Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
    have hU1C : ofRealMat U_eig * (ofRealMat U_eig)ᴴ = 1 := by
      rw [← hmap_T, ← hmap_mul, hU_orth1, hmap_one]
    have hU2C : (ofRealMat U_eig)ᴴ * ofRealMat U_eig = 1 := by
      rw [← hmap_T, ← hmap_mul, hU_orth2, hmap_one]
    have hmap_diag : ofRealMat (Matrix.diagonal (fun j => if sgn j = -1 then (lam j) ^ k else 0)) =
        Matrix.diagonal (fun j => (((if sgn j = -1 then (lam j) ^ k else 0 : ℝ)) : ℂ)) := by
      ext a b; simp only [ofRealMat, Matrix.map_apply, Matrix.diagonal_apply]; split_ifs <;> simp
    rw [hmap_mul, hmap_mul, hmap_T, hmap_diag, traceNorm_unitary_diag hU1C hU2C]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [abs_pow]
    · simp
  rw [htn_eq]
  -- Step 5: Relate `∑_{sgn j = -1} |lam j|^k` to `∑_{sgn j = -1} |lam j|^ke = ((M^ke).trace - (parityOp * M^ke).trace) / 2`
  have hodd_ke : ∑ j ∈ Finset.univ.filter (fun j => sgn j = -1), |lam j| ^ ke =
      ((M ^ ke).trace - (StarJoining.parityOp s * M ^ ke).trace) / 2 := by
    have h := (htr_id ke hke_even).2.1
    linarith
  rw [← hodd_ke]
  have hk_cases : k = ke ∨ k = ke + 1 := by dsimp [ke]; omega
  rcases hk_cases with hke_eq | hke_succ
  · rw [hke_eq]
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j => sgn j = -1), |lam j| ^ ke :=
      Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _
    linarith
  · -- Bound `|lam j| ≤ 2` from `∑ j, |lam j|^ke = (M^ke).trace ≤ 2`
    have htr_ke : (M ^ ke).trace = ∑ j : HistIdx s, |lam j| ^ ke := by
      have hMke_diag : M ^ ke = U_eig * Matrix.diagonal (fun j => (lam j) ^ ke) * U_eigᵀ := by
        have hmul : M ^ ke * U_eig = U_eig * Matrix.diagonal (fun j => (lam j) ^ ke) := by
          ext i j
          have hcol : (M ^ ke * U_eig) i j = (M ^ ke *ᵥ u j) i := by
            simp [Matrix.mul_apply, mulVec, dotProduct, U_eig]
          rw [hcol, hM_pow_eig ke j]
          simp [Matrix.mul_diagonal, U_eig, mul_comm]
        calc M ^ ke = M ^ ke * (U_eig * U_eigᵀ) := by rw [hU_orth1, Matrix.mul_one]
          _ = (M ^ ke * U_eig) * U_eigᵀ := by rw [← Matrix.mul_assoc]
          _ = U_eig * Matrix.diagonal (fun j => (lam j) ^ ke) * U_eigᵀ := by rw [hmul]
      rw [hMke_diag, Matrix.trace_mul_comm _ U_eigᵀ, ← Matrix.mul_assoc, hU_orth2, Matrix.one_mul,
        Matrix.trace_diagonal]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [ke]; rw [pow_mul, pow_mul, sq_abs]
    have hlam_le2 : ∀ j : HistIdx s, |lam j| ≤ 2 := fun j => by
      have hpow_le : |lam j| ^ ke ≤ 2 := by
        calc |lam j| ^ ke ≤ ∑ i : HistIdx s, |lam i| ^ ke :=
              Finset.single_le_sum (f := fun i : HistIdx s => |lam i| ^ ke)
                (fun i _ => pow_nonneg (abs_nonneg _) _) (Finset.mem_univ j)
          _ = (M ^ ke).trace := htr_ke.symm
          _ ≤ 2 := htr_le2
      by_contra hgt; push Not at hgt
      have h2pow : (2 : ℝ) ^ ke < |lam j| ^ ke := pow_lt_pow_left₀ hgt (by norm_num) (by omega)
      have h2ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ ke := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ ke := pow_le_pow_right₀ (by norm_num) hke_ge2
      linarith
    rw [hke_succ, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (hlam_le2 j) (pow_nonneg (abs_nonneg _) _)

/-- **Cut-Wire Remainder Decomposition Bound**:
    If `‖w₁ - q‖₂ ≤ ε` and `‖w₂ - q‖₂ ≤ ε` with `‖q‖₂ = 1` and `ε ≤ 1`, and `q, w₁, w₂` are all
    even under `S`, then `D_cut := outerR w₁ w₂ - outerR q q` satisfies:
    1. `traceNormR D_cut ≤ 3 * ε`,
    2. `sideOddProj b S D_cut = 0` for both `b : Bool`. -/
lemma wireRemainder_cut_bounds {H : Type*} [Fintype H] [DecidableEq H]
    {q w₁ w₂ S : H → ℝ} {ε : ℝ}
    (hq : vecNormSqR q = 1) (hε1 : ε ≤ 1)
    (hw₁ : vecNormR (w₁ - q) ≤ ε) (hw₂ : vecNormR (w₂ - q) ≤ ε)
    (hqS : ∀ h, S h * q h = q h) (hw₁S : ∀ h, S h * w₁ h = w₁ h) (hw₂S : ∀ h, S h * w₂ h = w₂ h) :
    NetworkContraction.traceNormR (NetworkContraction.outerR w₁ w₂ - NetworkContraction.outerR q q) ≤ 3 * ε ∧
    ∀ b : Bool, sideOddProj b S (NetworkContraction.outerR w₁ w₂ - NetworkContraction.outerR q q) = 0 := by
  have hq_norm : vecNormR q = 1 := by rw [vecNormR, hq, Real.sqrt_one]
  have hε_nn : 0 ≤ ε := le_trans (vecNormR_nonneg _) hw₁
  have hr₁_even : ∀ h, S h * (w₁ - q) h = (w₁ - q) h := fun h => by
    simp only [Pi.sub_apply]; linarith [hw₁S h, hqS h]
  have hr₂_even : ∀ h, S h * (w₂ - q) h = (w₂ - q) h := fun h => by
    simp only [Pi.sub_apply]; linarith [hw₂S h, hqS h]
  have hrew : NetworkContraction.outerR w₁ w₂ - NetworkContraction.outerR q q =
      NetworkContraction.outerR (w₁ - q) q + NetworkContraction.outerR q (w₂ - q) +
      NetworkContraction.outerR (w₁ - q) (w₂ - q) := by
    ext i j
    simp only [NetworkContraction.outerR, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply,
      Pi.sub_apply]
    ring
  constructor
  · rw [hrew]
    have h1 := traceNormR_add_le
      (NetworkContraction.outerR (w₁ - q) q + NetworkContraction.outerR q (w₂ - q))
      (NetworkContraction.outerR (w₁ - q) (w₂ - q))
    have h2 := traceNormR_add_le
      (NetworkContraction.outerR (w₁ - q) q) (NetworkContraction.outerR q (w₂ - q))
    rw [traceNormR_outerR] at h1
    rw [traceNormR_outerR, traceNormR_outerR, hq_norm, mul_one, one_mul] at h2
    have hmul : vecNormR (w₁ - q) * vecNormR (w₂ - q) ≤ ε :=
      calc vecNormR (w₁ - q) * vecNormR (w₂ - q) ≤ ε * ε :=
            mul_le_mul hw₁ hw₂ (vecNormR_nonneg _) hε_nn
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hε1 hε_nn
        _ = ε := mul_one ε
    linarith
  · intro b
    have h1 : w₁ = q + (w₁ - q) := by funext h; simp
    have h2 : w₂ = q + (w₂ - q) := by funext h; simp
    conv_lhs => rw [h1, h2]
    exact sideOddProj_cutWire_eq_zero b hqS hr₁_even hr₂_even

/-! ### Part 3C: Property 2 — Canonical Local Star Unitary & `allQVal` Estimates -/

/-- Packaged data from `exists_localStarUnitary_std h` (opaque structure avoids `Classical.choose` unfolding). -/
structure StarUnitaryData (h : BaseTraceHyp) where
  c_star : ℝ
  C_star : ℝ
  g_ref : ℝ
  a_star0 : ℕ
  hc_star : 0 < c_star
  hC_star : 0 < C_star
  hg_ref : 0 < g_ref
  ha_star0 : 48 ≤ a_star0
  U_std : ∀ (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (a : ℕ), a_star0 ≤ a →
    Matrix (StarJoining.StarIdx (CenterKind.qubit d hd1 hd3) (fun _ => a))
           (StarJoining.StarIdx (CenterKind.qubit d hd1 hd3) (fun _ => a)) ℂ
  hspec : ∀ (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (a : ℕ) (ha : a_star0 ≤ a),
    let c := CenterKind.qubit d hd1 hd3
    have ha2 : 1 ≤ 2 * a := by omega
    let L2 : Fin c.deg → ℕ := fun _ => 2 * a
    let hH2 := StarJoining.starHam_isHermitian c true L2 (fun _ => ha2)
    let E2 := hermGroundEnergy hH2
    have hA2 : (StarJoining.starHam c true L2 (fun _ => ha2) - ((E2 : ℝ) : ℂ) • 1).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
        hH2.eq, RCLike.star_def, Complex.conj_ofReal]
    let ec := starCutEquiv c L2 a (fun _ => by dsimp [L2]; omega)
    let U := U_std d hd1 hd3 a ha
    let U2 : Matrix (StarJoining.StarIdx c L2) (StarJoining.StarIdx c L2) ℂ :=
      Matrix.reindex ec.symm ec.symm (U ⊗ₖ (1 : Matrix (StarTailIdx c L2 a) (StarTailIdx c L2 a) ℂ))
    U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
    (∀ α : Fin 3, starSpinComp c (fun _ => a) α * U = U * starSpinComp c (fun _ => a) α) ∧
    (Finset.univ.filter fun i : StarJoining.StarIdx c L2 => hH2.eigenvalues i = E2).card = 2 ∧
    (∀ i : StarJoining.StarIdx c L2, hH2.eigenvalues i = E2 ∨ E2 + g_ref ≤ hH2.eigenvalues i) ∧
    specFilterMat hA2 g_ref * specFilterMat hA2 g_ref = specFilterMat hA2 g_ref ∧
    (specFilterMat hA2 g_ref).trace = 2 ∧
    ∃ ω2 : (StarNode c L2 → CellIdx) → ℂ,
      normSqG ω2 = 1 ∧
      opNormBoundGen
        (U2 * specFilterMat hA2 g_ref * U2ᴴ -
          (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ TransferBuffer.ketBra ω2 ω2)
        (C_star * Real.exp (-c_star * (a : ℝ)))

theorem exists_starUnitaryData (h : BaseTraceHyp) : Nonempty (StarUnitaryData h) := by
  obtain ⟨c_star, C_star, g_ref, a_star0, hc, hC, hg, ha0, U_fn, hspec⟩ :=
    exists_localStarUnitary_std h
  exact ⟨⟨c_star, C_star, g_ref, a_star0, hc, hC, hg, ha0, U_fn, hspec⟩⟩

/-- Canonical `SU(2)`-equivariant local star coordinate unitary `U_star` on `WireTrotter.StarIdx I a`
    for ANY finite leg-index type `I` with `|I| ≤ 3` and `a ≥ S.a_star0`. -/
def localStarUnitary {h : BaseTraceHyp} (S : StarUnitaryData h)
    {I : Type*} [Fintype I] [DecidableEq I]
    (hd3 : Fintype.card I ≤ 3) (a : ℕ) (ha : S.a_star0 ≤ a) :
    Matrix (WireTrotter.StarIdx I a) (WireTrotter.StarIdx I a) ℂ :=
  if hd0 : Fintype.card I = 0 then 1
  else
    let hd1 : 1 ≤ Fintype.card I := Nat.pos_of_ne_zero hd0
    let eI : I ≃ Fin (CenterKind.qubit (Fintype.card I) hd1 hd3).deg := Fintype.equivFin I
    Matrix.reindex (wireStarEquiv hd1 hd3 eI a).symm (wireStarEquiv hd1 hd3 eI a).symm
      (S.U_std (Fintype.card I) hd1 hd3 a ha)

lemma localStarUnitary_unitary {h : BaseTraceHyp} (S : StarUnitaryData h)
    {I : Type*} [Fintype I] [DecidableEq I]
    (hd3 : Fintype.card I ≤ 3) (a : ℕ) (ha : S.a_star0 ≤ a) :
    localStarUnitary S hd3 a ha * (localStarUnitary S hd3 a ha)ᴴ = 1 ∧
    (localStarUnitary S hd3 a ha)ᴴ * localStarUnitary S hd3 a ha = 1 := by
  unfold localStarUnitary
  by_cases hd0 : Fintype.card I = 0
  · rw [dite_eq_left hd0]; simp
  · rw [dite_eq_right hd0]
    have hd1 : 1 ≤ Fintype.card I := Nat.pos_of_ne_zero hd0
    let eI : I ≃ Fin (CenterKind.qubit (Fintype.card I) hd1 hd3).deg := Fintype.equivFin I
    have hspec := S.hspec (Fintype.card I) hd1 hd3 a ha
    constructor
    · rw [← reindex_conjTranspose_eq, ← reindex_mul_eq, hspec.1, reindex_one_eq]
    · rw [← reindex_conjTranspose_eq, ← reindex_mul_eq, hspec.2.1, reindex_one_eq]

lemma localStarUnitary_comm_totSpin {h : BaseTraceHyp} (S : StarUnitaryData h)
    {I : Type*} [Fintype I] [DecidableEq I]
    (hd3 : Fintype.card I ≤ 3) (a : ℕ) (ha : S.a_star0 ≤ a) (α : Fin 3) :
    localStarUnitary S hd3 a ha * wireStarTotSpin I a α =
      wireStarTotSpin I a α * localStarUnitary S hd3 a ha := by
  unfold localStarUnitary
  by_cases hd0 : Fintype.card I = 0
  · rw [dite_eq_left hd0]; simp
  · rw [dite_eq_right hd0]
    have hd1 : 1 ≤ Fintype.card I := Nat.pos_of_ne_zero hd0
    let eI : I ≃ Fin (CenterKind.qubit (Fintype.card I) hd1 hd3).deg := Fintype.equivFin I
    have hcomm := (S.hspec (Fintype.card I) hd1 hd3 a ha).2.2.1 α
    have hspin : wireStarTotSpin I a α =
        Matrix.reindex (wireStarEquiv hd1 hd3 eI a).symm (wireStarEquiv hd1 hd3 eI a).symm
          (starSpinComp (CenterKind.qubit (Fintype.card I) hd1 hd3) (fun _ => a) α) := by
      rw [← wireStarEquiv_totSpin hd1 hd3 eI a α]
      ext x y; simp
    rw [hspin, ← reindex_mul_eq, ← reindex_mul_eq, hcomm]

/-- Canonical conjugated local star Pauli operator `localStarPauli (localStarUnitary S ...) γ`. -/
def localStarPauliOf {h : BaseTraceHyp} (S : StarUnitaryData h)
    {I : Type*} [Fintype I] [DecidableEq I]
    (hd3 : Fintype.card I ≤ 3) (a : ℕ) (ha : S.a_star0 ≤ a) (γ : Fin 4) :
    Matrix (WireTrotter.StarIdx I a) (WireTrotter.StarIdx I a) ℂ :=
  localStarPauli (localStarUnitary S hd3 a ha) γ

/-- Helper: `starTip` operators on distinct arms commute. -/
lemma starTip_comm_ne {I : Type*} [Fintype I] [DecidableEq I] (a : ℕ) (ha : 1 ≤ a)
    {r₁ r₂ : I} (hne : r₁ ≠ r₂) (β₁ β₂ : Fin 3) :
    starTip I a ha r₁ β₁ * starTip I a ha r₂ β₂ =
      starTip I a ha r₂ β₂ * starTip I a ha r₁ β₁ := by
  unfold starTip
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  refine congrArg ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ·) ?_
  ext u v
  simp only [Matrix.mul_apply, genPiOpAt, Matrix.of_apply]
  let m1 : I → ChainIdx a := Function.update u r₁ (v r₁)
  let m2 : I → ChainIdx a := Function.update u r₂ (v r₂)
  rw [Finset.sum_eq_single m1, Finset.sum_eq_single m2]
  · have h1a : ∀ j, j ≠ r₁ → u j = m1 j := fun j hj => by simp [m1, Function.update_of_ne hj]
    have h2a : ∀ j, j ≠ r₂ → u j = m2 j := fun j hj => by simp [m2, Function.update_of_ne hj]
    rw [ite_eq_left h1a, ite_eq_left h2a]
    have hm11 : m1 r₁ = v r₁ := by simp [m1]
    have hm12 : m1 r₂ = u r₂ := by simp [m1, Function.update_of_ne hne.symm]
    have hm22 : m2 r₂ = v r₂ := by simp [m2]
    have hm21 : m2 r₁ = u r₁ := by simp [m2, Function.update_of_ne hne]
    rw [hm11, hm12, hm22, hm21]
    have hiff1 : (∀ j, j ≠ r₂ → m1 j = v j) ↔ (∀ j, j ≠ r₁ → j ≠ r₂ → u j = v j) := by
      constructor
      · intro h j hj1 hj2; rw [h1a j hj1]; exact h j hj2
      · intro h j hj2
        by_cases hj1 : j = r₁
        · subst hj1; exact hm11
        · rw [← h1a j hj1]; exact h j hj1 hj2
    have hiff2 : (∀ j, j ≠ r₁ → m2 j = v j) ↔ (∀ j, j ≠ r₁ → j ≠ r₂ → u j = v j) := by
      constructor
      · intro h j hj1 hj2; rw [h2a j hj2]; exact h j hj1
      · intro h j hj1
        by_cases hj2 : j = r₂
        · subst hj2; exact hm22
        · rw [← h2a j hj2]; exact h j hj1 hj2
    by_cases hcond : ∀ j, j ≠ r₁ → j ≠ r₂ → u j = v j
    · rw [ite_eq_left (hiff1.mpr hcond), ite_eq_left (hiff2.mpr hcond), mul_comm]
    · rw [ite_eq_right (fun h => hcond (hiff1.mp h)), ite_eq_right (fun h => hcond (hiff2.mp h)),
        mul_zero, mul_zero]
  · intro w _ hw
    by_cases h1 : ∀ j, j ≠ r₂ → u j = w j
    · by_cases h2 : ∀ j, j ≠ r₁ → w j = v j
      · exfalso; apply hw; funext j
        by_cases hj2 : j = r₂
        · rw [hj2, h2 r₂ hne.symm]; simp [m2]
        · rw [← h1 j hj2]; simp [m2, Function.update_of_ne hj2]
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  · intro h; exact absurd (Finset.mem_univ m2) h
  · intro w _ hw
    by_cases h1 : ∀ j, j ≠ r₁ → u j = w j
    · by_cases h2 : ∀ j, j ≠ r₂ → w j = v j
      · exfalso; apply hw; funext j
        by_cases hj1 : j = r₁
        · rw [hj1, h2 r₁ hne]; simp [m1]
        · rw [← h1 j hj1]; simp [m1, Function.update_of_ne hj1]
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  · intro h; exact absurd (Finset.mem_univ m1) h

/-- Helper: trace is invariant under `Matrix.reindex e e`. -/
private lemma trace_reindex_eq {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix α α ℂ) : (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun x => M x x)

/-- Helper: `hermExp` commutes with `Matrix.reindex e e`. -/
private lemma hermExp_reindex_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {H : Matrix α α ℂ} (hH : H.IsHermitian) (t : ℝ) :
    hermExp (isHermitian_reindex e hH) t = Matrix.reindex e e (hermExp hH t) :=
  hermFunGen_reindex e hH (fun x => Real.exp (-t * x))

/-- Helper: `hermExp` depends only on the underlying matrix. -/
private lemma hermExp_congr_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H₁ H₂ : Matrix ι ι ℂ} (h1 : H₁.IsHermitian) (h2 : H₂.IsHermitian) (heq : H₁ = H₂) (t : ℝ) :
    hermExp h1 t = hermExp h2 t := by
  rw [hermExp_eq_matrix_exp, hermExp_eq_matrix_exp, heq]

/-- Helper: `Matrix.reindex` commutes with scalar multiplication. -/
private lemma reindex_smul_eq {α β : Type*} (e : α ≃ β) (c : ℂ) (M : Matrix α α ℂ) :
    Matrix.reindex e e (c • M) = c • Matrix.reindex e e M := by
  ext x y; simp [Matrix.reindex_apply]

/-- Helper: operator norm bound `opNormBoundGen (pauli1 γ) 1`. -/
lemma opNormBoundGen_pauli1 (γ : Fin 4) : opNormBoundGen (pauli1 γ) 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  have hns : normSqG (pauli1 γ *ᵥ v) = normSqG v := by
    fin_cases γ <;>
      simp [normSqG, pauli1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Complex.normSq_neg, Complex.normSq_mul, add_comm]
  rw [hns]; simp

/-- Helper: Kronecker product distributes over finite sums on the right. -/
private lemma kronecker_sum_right_eq {α β γ : Type*} (A : Matrix α α ℂ)
    (s : Finset γ) (F : γ → Matrix β β ℂ) :
    A ⊗ₖ (∑ x ∈ s, F x) = ∑ x ∈ s, (A ⊗ₖ F x) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- Pull index `k` to the front of `finProd` for a pairwise-commuting family. -/
private lemma finProd_move_front {M : Type*} [Monoid M] :
    ∀ {n : ℕ} (f : Fin (n + 1) → M), (∀ i j, Commute (f i) (f j)) →
      ∀ k : Fin (n + 1), finProd f = f k * finProd (fun i : Fin n => f (k.succAbove i))
  | 0, f, _, k => by
      have hk : k = 0 := Fin.eq_zero k
      subst hk; simp [finProd_succ, finProd_zero]
  | n + 1, f, hcomm, k => by
      refine Fin.cases ?_ (fun j => ?_) k
      · rw [finProd_succ]; rfl
      · rw [finProd_succ, finProd_move_front (fun i => f i.succ) (fun i j => hcomm i.succ j.succ) j,
          ← mul_assoc, (hcomm 0 j.succ).eq, mul_assoc]
        refine congrArg (f j.succ * ·) ?_
        rw [finProd_succ]
        refine congrArg₂ (· * ·) rfl (finProd_congr fun i => congrArg f ?_)
        apply Fin.ext
        have hiff : i.succ.castSucc < j.succ ↔ i.castSucc < j := by
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
        by_cases h1 : i.castSucc < j
        · simp only [Fin.succAbove, h1, hiff.mpr h1, ↓reduceIte, Fin.val_succ, Fin.val_castSucc]
        · simp only [Fin.succAbove, h1, mt hiff.mp h1, ↓reduceIte, Fin.val_succ]

/-- Swapping `0` and `k` leaves `finProd` unchanged for a pairwise-commuting family. -/
private lemma finProd_swap_zero {M : Type*} [Monoid M] {n : ℕ}
    (f : Fin (n + 1) → M) (hcomm : ∀ i j, Commute (f i) (f j)) (k : Fin (n + 1)) :
    finProd (fun i => f (Equiv.swap 0 k i)) = finProd f := by
  refine Fin.cases ?_ (fun j => ?_) k
  · simp
  · rw [finProd_succ, Equiv.swap_apply_left]
    cases n with
    | zero => exact Fin.elim0 j
    | succ m =>
      rw [finProd_move_front (fun i : Fin (m + 1) => f (Equiv.swap (0 : Fin (m + 2)) j.succ i.succ))
        (fun a b => hcomm _ _) j, Equiv.swap_apply_right]
      have hrest : finProd (fun i : Fin m => f (Equiv.swap (0 : Fin (m + 2)) j.succ (j.succAbove i).succ)) =
          finProd (fun i : Fin m => f (j.succAbove i).succ) :=
        finProd_congr fun i => by
          have hne1 : (j.succAbove i).succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
          have hne2 : (j.succAbove i).succ ≠ j.succ := fun h =>
            Fin.succAbove_ne j i (Fin.succ_injective _ h)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      rw [hrest, ← mul_assoc, (hcomm j.succ 0).eq, mul_assoc,
        ← finProd_move_front (fun i : Fin (m + 1) => f i.succ) (fun a b => hcomm a.succ b.succ) j,
        ← finProd_succ]

/-- Invariance of `finProd` under arbitrary permutations of a pairwise-commuting family. -/
private lemma finProd_equiv_of_comm {M : Type*} [Monoid M] :
    ∀ {n : ℕ} (f : Fin n → M), (∀ i j : Fin n, Commute (f i) (f j)) → ∀ (σ : Fin n ≃ Fin n),
      finProd (fun k => f (σ k)) = finProd f
  | 0, f, _, σ => by simp [finProd_zero]
  | n + 1, f, hcomm, σ => by
      let k : Fin (n + 1) := σ 0
      let g : Fin (n + 1) → M := fun i => f (Equiv.swap 0 k i)
      have hcomm_g : ∀ i j, Commute (g i) (g j) := fun i j => hcomm _ _
      let σ₁ : Fin (n + 1) ≃ Fin (n + 1) := σ.trans (Equiv.swap 0 k)
      have hσ₁0 : σ₁ 0 = 0 := by simp [σ₁, k]
      have hfg : ∀ i, f (σ i) = g (σ₁ i) := fun i => by simp [g, σ₁]
      rw [finProd_congr hfg, ← finProd_swap_zero f hcomm k]
      have hne0 : ∀ i : Fin n, σ₁ i.succ ≠ 0 := fun i h =>
        Fin.succ_ne_zero i (σ₁.injective (h.trans hσ₁0.symm))
      have hne0' : ∀ i : Fin n, σ₁.symm i.succ ≠ 0 := fun i h =>
        Fin.succ_ne_zero i (by
          have := congrArg σ₁ h
          rw [Equiv.apply_symm_apply, hσ₁0] at this; exact this)
      let τ : Fin n ≃ Fin n :=
        { toFun := fun i => (σ₁ i.succ).pred (hne0 i)
          invFun := fun i => (σ₁.symm i.succ).pred (hne0' i)
          left_inv := fun i => by
            apply Fin.succ_injective
            rw [Fin.succ_pred, Fin.succ_pred, Equiv.symm_apply_apply]
          right_inv := fun i => by
            apply Fin.succ_injective
            rw [Fin.succ_pred, Fin.succ_pred, Equiv.apply_symm_apply] }
      rw [finProd_succ, finProd_succ, hσ₁0]
      refine congrArg (g 0 * ·) ?_
      have hstep : ∀ i : Fin n, g (σ₁ i.succ) = g (τ i).succ := fun i => by
        dsimp [τ]; rw [Fin.succ_pred]
      rw [finProd_congr hstep]
      exact finProd_equiv_of_comm (fun i : Fin n => g i.succ) (fun i j => hcomm_g i.succ j.succ) τ

/-- Helper: `tipAOp` operators on `starPiece` commute across distinct arms. -/
private lemma tipAOp_starPiece_comm {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℕ) (ha : 1 ≤ a) (τ : ℝ) {i j : Fin (Fintype.card I)} (hij : i ≠ j) (li lj : Fin 4) :
    Commute (tipAOp (starPiece I a ha).toTimeRevPiece τ i li)
      (tipAOp (starPiece I a ha).toTimeRevPiece τ j lj) := by
  have hne : gpOrd I i ≠ gpOrd I j := fun h => hij ((gpOrd I).injective h)
  have htip : ∀ (k : Fin (Fintype.card I)) (l : Fin 4),
      tipAOp (starPiece I a ha).toTimeRevPiece τ k l =
        match l with
        | 0 => 1
        | 1 => (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • starTip I a ha (gpOrd I k) 0
        | 2 => (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • starTip I a ha (gpOrd I k) 1
        | 3 => (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • starTip I a ha (gpOrd I k) 2 := fun k l => by
    fin_cases l <;> simp [tipAOp, GraphPiece.toTimeRevPiece, starPiece]
  rw [htip i li, htip j lj]
  have hcomm_smul : ∀ β₁ β₂ : Fin 3,
      Commute ((Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • starTip I a ha (gpOrd I i) β₁)
        ((Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • starTip I a ha (gpOrd I j) β₂) := fun β₁ β₂ => by
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      starTip_comm_ne a ha hne]
  fin_cases li <;> fin_cases lj
  · exact Commute.one_left _
  · exact Commute.one_left _
  · exact Commute.one_left _
  · exact Commute.one_left _
  · exact Commute.one_right _
  · exact hcomm_smul 0 0
  · exact hcomm_smul 0 1
  · exact hcomm_smul 0 2
  · exact Commute.one_right _
  · exact hcomm_smul 1 0
  · exact hcomm_smul 1 1
  · exact hcomm_smul 1 2
  · exact Commute.one_right _
  · exact hcomm_smul 2 0
  · exact hcomm_smul 2 1
  · exact hcomm_smul 2 2

/-- **Leg-Reindexing Invariance of `starPiece` (`gpVec` & `gpVec2`)**:
    Any bijection `φ : I₁ ≃ I₂` induces `eφ : StarIdx I₁ a ≃ StarIdx I₂ a` transporting
    `gpVec (starPiece I₁ a)` and `gpVec2 (starPiece I₁ a)` identically onto `starPiece I₂ a`! -/
lemma gpVec_starPiece_reindex {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] (φ : I₁ ≃ I₂) (a : ℕ) (ha : 1 ≤ a)
    (X : Matrix (WireTrotter.StarIdx I₂ a) (WireTrotter.StarIdx I₂ a) ℂ) (s : ℕ) (t : ℝ)
    (u₁ : I₁ → HistIdx s) (u₂ : I₁ → HistIdx (2 * s)) :
    let eφ : WireTrotter.StarIdx I₁ a ≃ WireTrotter.StarIdx I₂ a :=
      Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.arrowCongr φ (Equiv.refl (ChainIdx a)))
    gpVec (starPiece I₁ a ha) (Matrix.reindex eφ.symm eφ.symm X) s t u₁ =
      gpVec (starPiece I₂ a ha) X s t (u₁ ∘ φ.symm) ∧
    gpVec2 (starPiece I₁ a ha) (Matrix.reindex eφ.symm eφ.symm X) s t u₂ =
      gpVec2 (starPiece I₂ a ha) X s t (u₂ ∘ φ.symm) := by
  intro eφ
  have hcard : Fintype.card I₁ = Fintype.card I₂ := Fintype.card_congr φ
  have hre_H : Matrix.reindex eφ eφ (WireTrotter.starHam I₁ a ha) = WireTrotter.starHam I₂ a ha := by
    unfold WireTrotter.starHam genPiSum
    rw [reindex_add_eq]
    refine congrArg₂ (· + ·) ?_ ?_
    · have hkr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            (∑ r : I₁, genPiOpAt (κ := fun _ : I₁ => ChainIdx a) r (openChainHam a)) =
          ∑ r : I₁, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            genPiOpAt (κ := fun _ : I₁ => ChainIdx a) r (openChainHam a) :=
        kronecker_sum_right_eq (1 : Matrix (Fin 2) (Fin 2) ℂ) Finset.univ
          (fun r : I₁ => genPiOpAt (κ := fun _ : I₁ => ChainIdx a) r (openChainHam a))
      have hkr2 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            (∑ r : I₂, genPiOpAt (κ := fun _ : I₂ => ChainIdx a) r (openChainHam a)) =
          ∑ r : I₂, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            genPiOpAt (κ := fun _ : I₂ => ChainIdx a) r (openChainHam a) :=
        kronecker_sum_right_eq (1 : Matrix (Fin 2) (Fin 2) ℂ) Finset.univ
          (fun r : I₂ => genPiOpAt (κ := fun _ : I₂ => ChainIdx a) r (openChainHam a))
      rw [hkr1, hkr2, reindex_sum_eq]
      rw [← φ.sum_comp]
      refine Finset.sum_congr rfl fun r _ => ?_
      ext ⟨q₁, g₁⟩ ⟨q₂, g₂⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, genPiOpAt, Matrix.of_apply, eφ, Equiv.prodCongr_symm,
        Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply,
        Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.symm_symm, Function.comp_apply]
      have hiff : (∀ j : I₁, j ≠ r → g₁ (φ j) = g₂ (φ j)) ↔ (∀ j : I₂, j ≠ φ r → g₁ j = g₂ j) := by
        constructor
        · intro h j hj; simpa using h (φ.symm j) (fun h' => hj (by rw [← h', Equiv.apply_symm_apply]))
        · intro h j hj; exact h (φ j) (fun h' => hj (φ.injective h'))
      by_cases h1 : ∀ j : I₁, j ≠ r → g₁ (φ j) = g₂ (φ j)
      · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.mpr h))]
    · rw [reindex_sum_eq, ← φ.sum_comp]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [reindex_sum_eq]
      refine Finset.sum_congr rfl fun α _ => ?_
      ext ⟨q₁, g₁⟩ ⟨q₂, g₂⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        genPiOpAt, Matrix.of_apply, eφ, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
        Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply, Equiv.arrowCongr_symm,
        Equiv.arrowCongr_apply, Equiv.symm_symm, Function.comp_apply]
      have hiff : (∀ j : I₁, j ≠ r → g₁ (φ j) = g₂ (φ j)) ↔ (∀ j : I₂, j ≠ φ r → g₁ j = g₂ j) := by
        constructor
        · intro h j hj; simpa using h (φ.symm j) (fun h' => hj (by rw [← h', Equiv.apply_symm_apply]))
        · intro h j hj; exact h (φ j) (fun h' => hj (φ.injective h'))
      by_cases h1 : ∀ j : I₁, j ≠ r → g₁ (φ j) = g₂ (φ j)
      · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.mpr h))]
  have hre_tip : ∀ (r : I₁) (β : Fin 3),
      Matrix.reindex eφ eφ (starTip I₁ a ha r β) = starTip I₂ a ha (φ r) β := fun r β => by
    unfold starTip
    ext ⟨q₁, g₁⟩ ⟨q₂, g₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, genPiOpAt, Matrix.of_apply, eφ, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply,
      Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.symm_symm, Function.comp_apply]
    have hiff : (∀ j : I₁, j ≠ r → g₁ (φ j) = g₂ (φ j)) ↔ (∀ j : I₂, j ≠ φ r → g₁ j = g₂ j) := by
      constructor
      · intro h j hj; simpa using h (φ.symm j) (fun h' => hj (by rw [← h', Equiv.apply_symm_apply]))
      · intro h j hj; exact h (φ j) (fun h' => hj (φ.injective h'))
    by_cases h1 : ∀ j : I₁, j ≠ r → g₁ (φ j) = g₂ (φ j)
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.mpr h))]
  have hre_prop : ∀ (u : I₁ → HistIdx s),
      Matrix.reindex eφ eφ (gpProp (starPiece I₁ a ha) s t u) =
        gpProp (starPiece I₂ a ha) s t (u ∘ φ.symm) := fun u => by
    unfold gpProp pieceProp
    have hre_finProd : ∀ {m : ℕ} (F : Fin m → Matrix (WireTrotter.StarIdx I₁ a) _ ℂ),
        Matrix.reindex eφ eφ (finProd F) = finProd (fun k => Matrix.reindex eφ eφ (F k)) := by
      intro m; induction m with
      | zero => intro F; simp [finProd_zero]
      | succ m ih =>
        intro F
        rw [finProd_succ, finProd_succ, reindex_mul_eq, ih]
    rw [hre_finProd]
    refine finProd_congr fun ℓ => ?_
    rw [reindex_mul_eq, hre_finProd]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← hermExp_reindex_eq eφ]
      exact hermExp_congr_eq _ _ hre_H (t / (s : ℝ))
    -- Reindex the `finProd` over tips by `σ : Fin (card I₁) ≃ Fin (card I₂)`
    let σ_raw : Fin (Fintype.card I₁) ≃ Fin (Fintype.card I₂) := (gpOrd I₁).trans (φ.trans (gpOrd I₂).symm)
    have htip_eq : ∀ k : Fin (Fintype.card I₁),
        Matrix.reindex eφ eφ (tipAOp (starPiece I₁ a ha).toTimeRevPiece (t / (s : ℝ)) k (u (gpOrd I₁ k) ℓ)) =
        tipAOp (starPiece I₂ a ha).toTimeRevPiece (t / (s : ℝ)) (σ_raw k) ((u ∘ φ.symm) (gpOrd I₂ (σ_raw k)) ℓ) := by
      intro k
      have harg : (u ∘ φ.symm) (gpOrd I₂ (σ_raw k)) ℓ = u (gpOrd I₁ k) ℓ := by
        simp [σ_raw]
      rw [harg]
      generalize u (gpOrd I₁ k) ℓ = lbl
      have hgp : gpOrd I₂ (σ_raw k) = φ (gpOrd I₁ k) := by simp [σ_raw]
      fin_cases lbl
      · simp [tipAOp]
      · simp only [tipAOp, GraphPiece.toTimeRevPiece, starPiece, reindex_smul_eq, hre_tip, hgp]
      · simp only [tipAOp, GraphPiece.toTimeRevPiece, starPiece, reindex_smul_eq, hre_tip, hgp]
      · simp only [tipAOp, GraphPiece.toTimeRevPiece, starPiece, reindex_smul_eq, hre_tip, hgp]
    rw [finProd_congr htip_eq]
    -- Cast `Fin (card I₁)` to `Fin (card I₂)` via `hcard` and apply `finProd_equiv_of_comm`
    let g₂ : Fin (Fintype.card I₂) → Matrix (WireTrotter.StarIdx I₂ a) (WireTrotter.StarIdx I₂ a) ℂ :=
      fun j => tipAOp (starPiece I₂ a ha).toTimeRevPiece (t / (s : ℝ)) j ((u ∘ φ.symm) (gpOrd I₂ j) ℓ)
    have hcomm_g₂ : ∀ i j : Fin (Fintype.card I₂), Commute (g₂ i) (g₂ j) := fun i j => by
      by_cases hij : i = j
      · subst hij; exact Commute.refl _
      · exact tipAOp_starPiece_comm a ha (t / (s : ℝ)) hij _ _
    -- Transport `finProd (g₂ ∘ σ_raw)` via `hcard`
    have hcast : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (e : Fin n₁ ≃ Fin n₂)
        (g : Fin n₂ → Matrix (WireTrotter.StarIdx I₂ a) (WireTrotter.StarIdx I₂ a) ℂ),
        (∀ i j, Commute (g i) (g j)) → finProd (fun k => g (e k)) = finProd g := by
      intro n₁ n₂ hn e g hc
      subst hn
      exact finProd_equiv_of_comm g hc e
    exact hcast hcard σ_raw g₂ hcomm_g₂
  constructor
  · unfold gpVec
    have hX : Matrix.reindex eφ eφ (Matrix.reindex eφ.symm eφ.symm X) = X := by ext x y; simp
    calc (Matrix.reindex eφ.symm eφ.symm X * gpProp (starPiece I₁ a ha) s t u₁).trace
        = (Matrix.reindex eφ eφ (Matrix.reindex eφ.symm eφ.symm X * gpProp (starPiece I₁ a ha) s t u₁)).trace :=
            (trace_reindex_eq eφ _).symm
      _ = (X * gpProp (starPiece I₂ a ha) s t (u₁ ∘ φ.symm)).trace := by
            rw [reindex_mul_eq, hX, hre_prop]
  · unfold gpVec2
    have hX : Matrix.reindex eφ eφ (Matrix.reindex eφ.symm eφ.symm X) = X := by ext x y; simp
    have hs1 : (splitHist2 (u₂ ∘ φ.symm)).1 = (splitHist2 u₂).1 ∘ φ.symm := rfl
    have hs2 : (splitHist2 (u₂ ∘ φ.symm)).2 = (splitHist2 u₂).2 ∘ φ.symm := rfl
    dsimp only
    calc (gpProp (starPiece I₁ a ha) s t (splitHist2 u₂).1 * Matrix.reindex eφ.symm eφ.symm X *
            gpProp (starPiece I₁ a ha) s t (splitHist2 u₂).2 * Matrix.reindex eφ.symm eφ.symm X).trace
        = (Matrix.reindex eφ eφ (gpProp (starPiece I₁ a ha) s t (splitHist2 u₂).1 *
            Matrix.reindex eφ.symm eφ.symm X * gpProp (starPiece I₁ a ha) s t (splitHist2 u₂).2 *
            Matrix.reindex eφ.symm eφ.symm X)).trace := (trace_reindex_eq eφ _).symm
      _ = (gpProp (starPiece I₂ a ha) s t (splitHist2 (u₂ ∘ φ.symm)).1 * X *
            gpProp (starPiece I₂ a ha) s t (splitHist2 (u₂ ∘ φ.symm)).2 * X).trace := by
            rw [reindex_mul_eq, reindex_mul_eq, reindex_mul_eq, hX, hre_prop, hre_prop, hs1, hs2]

/-- Telescoping bound on `‖evalTensor T (fun _ => w) - allQVal T q‖` via `norm_evalTensor_le`. -/
lemma norm_evalTensor_const_sub_le {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H]
    (T : (I → H) → ℂ) (w q : H → ℝ) :
    ‖evalTensor T (fun _ => w) - allQVal T q‖ ≤
      vecNormC T * (Fintype.card I : ℝ) *
        (max (vecNormR w) (vecNormR q)) ^ (Fintype.card I - 1) * vecNormR (w - q) := by
  set d := Fintype.card I
  let eI : I ≃ Fin d := Fintype.equivFin I
  let u : Fin (d + 1) → I → H → ℝ := fun k p => if (eI p).val < k.val then q else w
  have hu0 : u 0 = fun _ => w := by funext p; simp [u]
  have hud : u ⟨d, by omega⟩ = fun _ => q := by
    funext p; simp [u, (eI p).isLt]
  have htele : evalTensor T (fun _ => w) - allQVal T q =
      ∑ k : Fin d, (evalTensor T (u ⟨k.val, by omega⟩) - evalTensor T (u ⟨k.val + 1, by omega⟩)) := by
    change evalTensor T (fun _ => w) - evalTensor T (fun _ => q) = _
    rw [← hu0, ← hud]
    have hsum : ∀ (m : ℕ) (f : Fin (m + 1) → ℂ),
        ∑ k : Fin m, (f ⟨k.val, by omega⟩ - f ⟨k.val + 1, by omega⟩) = f 0 - f ⟨m, by omega⟩ := by
      intro m; induction m with
      | zero => intro f; simp
      | succ m ih =>
        intro f
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hrec := ih (fun i : Fin (m + 1) => f ⟨i.val, by omega⟩)
        dsimp only at hrec
        rw [hrec]
        have h0 : (⟨(0 : Fin (m + 1)).val, by omega⟩ : Fin (m + 1 + 1)) = 0 := Fin.ext rfl
        rw [h0]
        ring
    exact (hsum d (fun k => evalTensor T (u k))).symm
  rw [htele]
  have hterm : ∀ k : Fin d,
      ‖evalTensor T (u ⟨k.val, by omega⟩) - evalTensor T (u ⟨k.val + 1, by omega⟩)‖ ≤
        vecNormC T * (max (vecNormR w) (vecNormR q)) ^ (d - 1) * vecNormR (w - q) := fun k => by
    let p₀ : I := eI.symm k
    let vk : I → H → ℝ := Function.update (u ⟨k.val, by omega⟩) p₀ (w - q)
    have hdiff_eq : evalTensor T (u ⟨k.val, by omega⟩) - evalTensor T (u ⟨k.val + 1, by omega⟩) =
        evalTensor T vk := by
      unfold evalTensor
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← mul_sub]
      refine congrArg (T g * ·) ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀)]
      have hsame : ∀ p ∈ Finset.univ.erase p₀,
          u ⟨k.val, by omega⟩ p = vk p ∧ u ⟨k.val + 1, by omega⟩ p = vk p := fun p hp => by
        have hne : p ≠ p₀ := (Finset.mem_erase.mp hp).1
        have hval_ne : (eI p).val ≠ k.val := fun h => hne (eI.injective (by
          rw [Equiv.apply_symm_apply]; exact Fin.ext h))
        refine ⟨by simp [vk, Function.update_of_ne hne], ?_⟩
        simp only [vk, Function.update_of_ne hne, u]
        by_cases hlt : (eI p).val < k.val
        · rw [ite_eq_left (by omega), ite_eq_left hlt]
        · rw [ite_eq_right (by omega), ite_eq_right hlt]
      have hprod1 : ∏ p ∈ Finset.univ.erase p₀, ((u ⟨k.val, by omega⟩ p (g p) : ℝ) : ℂ) =
          ∏ p ∈ Finset.univ.erase p₀, ((vk p (g p) : ℝ) : ℂ) :=
        Finset.prod_congr rfl fun p hp => by rw [(hsame p hp).1]
      have hprod2 : ∏ p ∈ Finset.univ.erase p₀, ((u ⟨k.val + 1, by omega⟩ p (g p) : ℝ) : ℂ) =
          ∏ p ∈ Finset.univ.erase p₀, ((vk p (g p) : ℝ) : ℂ) :=
        Finset.prod_congr rfl fun p hp => by rw [(hsame p hp).2]
      rw [hprod1, hprod2, ← sub_mul]
      refine congrArg (· * ∏ p ∈ Finset.univ.erase p₀, ((vk p (g p) : ℝ) : ℂ)) ?_
      have hp0_1 : u ⟨k.val, by omega⟩ p₀ = w := by simp [u, p₀]
      have hp0_2 : u ⟨k.val + 1, by omega⟩ p₀ = q := by simp [u, p₀]
      have hp0_3 : vk p₀ = w - q := by simp [vk]
      rw [hp0_1, hp0_2, hp0_3]; simp
    rw [hdiff_eq]
    refine le_trans (norm_evalTensor_le T vk) ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun p => vecNormR (vk p)) (Finset.mem_univ p₀)]
    have hvk0 : vecNormR (vk p₀) = vecNormR (w - q) := by simp [vk]
    rw [hvk0]
    have hprod_le : ∏ p ∈ Finset.univ.erase p₀, vecNormR (vk p) ≤
        (max (vecNormR w) (vecNormR q)) ^ (d - 1) := by
      have hcard_er : (Finset.univ.erase p₀).card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ]
      calc ∏ p ∈ Finset.univ.erase p₀, vecNormR (vk p)
          ≤ ∏ _p ∈ Finset.univ.erase p₀, max (vecNormR w) (vecNormR q) := by
            refine Finset.prod_le_prod₀ (fun p _ => vecNormR_nonneg _) fun p hp => ?_
            have hne : p ≠ p₀ := (Finset.mem_erase.mp hp).1
            simp only [vk, Function.update_of_ne hne, u]
            split_ifs
            · exact le_max_right _ _
            · exact le_max_left _ _
        _ = (max (vecNormR w) (vecNormR q)) ^ (d - 1) := by
            rw [Finset.prod_const, hcard_er]
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hprod_le (vecNormR_nonneg (w - q))) (vecNormC_nonneg T)
    linarith only [hmul]
  calc ‖∑ k : Fin d, (evalTensor T (u ⟨k.val, by omega⟩) - evalTensor T (u ⟨k.val + 1, by omega⟩))‖
      ≤ ∑ k : Fin d, ‖evalTensor T (u ⟨k.val, by omega⟩) - evalTensor T (u ⟨k.val + 1, by omega⟩)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k : Fin d, (vecNormC T * (max (vecNormR w) (vecNormR q)) ^ (d - 1) * vecNormR (w - q)) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (d : ℝ) * (vecNormC T * (max (vecNormR w) (vecNormR q)) ^ (d - 1) * vecNormR (w - q)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = vecNormC T * (d : ℝ) * (max (vecNormR w) (vecNormR q)) ^ (d - 1) * vecNormR (w - q) := by ring

/-- Helper: `hermExp` of `H` equals `exp(-t * E) • hermExp (H - E • 1) t`. -/
private lemma hermExp_eq_smul_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (E t : ℝ)
    (hA : (H - ((E : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian) :
    hermExp hH t = ((Real.exp (-t * E) : ℝ) : ℂ) • hermExp hA t := by
  set U : Matrix ι ι ℂ := hH.eigenvectorUnitary.1
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let Uu : (Matrix ι ι ℂ)ˣ := ⟨U, Uᴴ, hU1, hU2⟩
  have hpi : ∀ (v : ι → ℂ) (i : ι), NormedSpace.exp v i = Complex.exp (v i) := fun v i => by
    rw [NormedSpace.exp_eq_tsum_rat, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_rat]
    have hs : Summable (fun n : ℕ => ((Nat.factorial n : ℚ)⁻¹) • v ^ n) := by
      rw [Pi.summable]
      intro j
      simpa [Pi.smul_apply, Pi.pow_apply] using
        (NormedSpace.expSeries_summable' (𝕂 := ℚ) (v j))
    exact (Pi.hasSum.mp hs.hasSum i).tsum_eq.symm.trans (by simp [Pi.smul_apply, Pi.pow_apply])
  have hA_conj : (-((t : ℝ) : ℂ) • (H - ((E : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))) =
      (Uu : Matrix ι ι ℂ) * Matrix.diagonal (fun i => ((-t * (hH.eigenvalues i - E) : ℝ) : ℂ)) *
        (↑Uu⁻¹ : Matrix ι ι ℂ) := by
    have hspec : H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ :=
      herm_spectral_decomp hH
    have h1_eq : (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ : ι => (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hU1]
    have hsub : H - ((E : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
        U * Matrix.diagonal (fun i => (((hH.eigenvalues i - E : ℝ)) : ℂ)) * Uᴴ := by
      conv_lhs => rw [hspec, h1_eq]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
      refine congrArg (fun D => U * D * Uᴴ) ?_
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hsub, ← Matrix.smul_mul, ← Matrix.mul_smul]
    refine congrArg (fun D => U * D * Uᴴ) ?_
    ext i j; simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  have hA_exp : hermExp hA t =
      U * Matrix.diagonal (fun i => ((Real.exp (-t * (hH.eigenvalues i - E)) : ℝ) : ℂ)) * Uᴴ := by
    rw [hermExp_eq_matrix_exp hA t, hA_conj, Matrix.exp_units_conj, Matrix.exp_diagonal]
    refine congrArg (fun D => U * D * Uᴴ) ?_
    ext i j; simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij; rw [hpi, Complex.ofReal_exp]
    · rfl
  rw [hA_exp, ← Matrix.smul_mul, ← Matrix.mul_smul]
  unfold hermExp hermFunGen
  refine congrArg (fun D => U * D * Uᴴ) ?_
  ext i j; simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs
  · rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  · simp

/-- Helper: Eigenvalue dichotomy, partition function equality, and rank-2 low count for
    `A = H - E₀ • 1` when `H` has exact 2-fold ground energy `E₀` and gap `g`. -/
private lemma shifted_herm_dich_and_card {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {g : ℝ} (hg : 0 < g)
    (hcard : (Finset.univ.filter fun i : ι => hH.eigenvalues i = hermGroundEnergy hH).card = 2)
    (hgap : ∀ i : ι, hH.eigenvalues i = hermGroundEnergy hH ∨ hermGroundEnergy hH + g ≤ hH.eigenvalues i)
    (hA : (H - ((hermGroundEnergy hH : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian) :
    (∀ i : ι, hA.eigenvalues i = 0 ∨ g ≤ hA.eigenvalues i) ∧
    (∀ τ : ℝ, partFn hA τ = shiftedPartFn hH τ) ∧
    (Finset.univ.filter fun i : ι => hA.eigenvalues i < g).card = 2 := by
  set E₀ := hermGroundEnergy hH
  have hμ_dich : ∀ i : ι, hA.eigenvalues i = 0 ∨ g ≤ hA.eigenvalues i := fun i => by
    let v : ι → ℂ := fun j => (hA.eigenvectorBasis i) j
    have hv_ne : v ≠ 0 := by
      have hn : normSqG v = 1 := by
        have h1 := Orthonormal.norm_eq_one (hA.eigenvectorBasis.orthonormal) i
        have h2 : normSqG v = ‖hA.eigenvectorBasis i‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; unfold normSqG v
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Complex.normSq_eq_norm_sq]
        rw [h2, h1, one_pow]
      intro h0; rw [h0] at hn; simp [normSqG] at hn
    have hAv : (H - ((E₀ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ v = ((hA.eigenvalues i : ℝ) : ℂ) • v := by
      simpa [v] using hA.mulVec_eigenvectorBasis i
    have hHv : H *ᵥ v = (((hA.eigenvalues i + E₀ : ℝ)) : ℂ) • v := by
      have h1 : (H - ((E₀ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ v =
          H *ᵥ v - ((E₀ : ℝ) : ℂ) • v := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [h1] at hAv
      have h2 : H *ᵥ v = ((hA.eigenvalues i : ℝ) : ℂ) • v + ((E₀ : ℝ) : ℂ) • v :=
        eq_add_of_sub_eq hAv
      rw [h2, ← add_smul, Complex.ofReal_add]
    set UH := hH.eigenvectorUnitary.1
    have hUH1 : UH * UHᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hH_spec : H = UH * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * UHᴴ := by
      simpa [UH, hermFunGen] using (hermFunGen_id hH).symm
    set w : ι → ℂ := UHᴴ *ᵥ v
    have hw_ne : ∃ k : ι, w k ≠ 0 := by
      by_contra hall; push Not at hall
      have hw0 : w = 0 := funext hall
      apply hv_ne
      calc v = (UH * UHᴴ) *ᵥ v := by rw [hUH1, Matrix.one_mulVec]
        _ = UH *ᵥ w := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hw0, Matrix.mulVec_zero]
    obtain ⟨k, hwk⟩ := hw_ne
    have hUH2 : UHᴴ * UH = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hdiag_w : Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) *ᵥ w =
        (((hA.eigenvalues i + E₀ : ℝ)) : ℂ) • w := by
      have h1 := congrArg (UHᴴ *ᵥ ·) hHv
      rw [Matrix.mulVec_smul] at h1
      have h2 : UHᴴ *ᵥ (H *ᵥ v) = Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) *ᵥ w := by
        have hstep := congrArg (fun M => UHᴴ *ᵥ (M *ᵥ v)) hH_spec
        rw [hstep]
        simp only [w, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hUH2, Matrix.one_mul]
      rw [← h2]; exact h1
    have hk_eq := congrFun hdiag_w k
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hk_eq
    have heig_k : hH.eigenvalues k = hA.eigenvalues i + E₀ :=
      Complex.ofReal_injective (mul_right_cancel₀ hwk hk_eq)
    rcases hgap k with heq | hge
    · left; linarith only [heig_k, heq]
    · right; linarith only [heig_k, hge]
  have hpartA_eq : ∀ τ : ℝ, partFn hA τ = shiftedPartFn hH τ := fun τ => by
    have h1 := congrArg (fun M => (M.trace).re) (hermExp_eq_smul_sub_one hH E₀ τ hA)
    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ← partFn_eq_trace_re, ← partFn_eq_trace_re] at h1
    rw [shiftedPartFn_eq_exp_mul_partFn, h1, ← mul_assoc, ← Real.exp_add]
    have h0 : τ * E₀ + -τ * E₀ = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  have hcardA : (Finset.univ.filter fun i : ι => hA.eigenvalues i < g).card = 2 := by
    set cA := (Finset.univ.filter fun i : ι => hA.eigenvalues i < g).card
    have hdiff_lt : |(cA : ℝ) - 2| < 1 := by
      let τ : ℝ := (Real.log ((Fintype.card ι : ℝ) + 2) + 2) / g
      have hτ_pos : 0 < τ := by
        have h1 : (0 : ℝ) < Real.log ((Fintype.card ι : ℝ) + 2) :=
          Real.log_pos (by have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _; linarith)
        exact div_pos (by linarith) hg
      have htail : (Fintype.card ι : ℝ) * Real.exp (-τ * g) < 1 / 2 := by
        have hτg : τ * g = Real.log ((Fintype.card ι : ℝ) + 2) + 2 := by
          dsimp [τ]; field_simp [hg.ne']
        have hexp : Real.exp (-τ * g) = (((Fintype.card ι : ℝ) + 2) * Real.exp 2)⁻¹ := by
          rw [show -τ * g = -(Real.log ((Fintype.card ι : ℝ) + 2) + 2) by linarith,
            Real.exp_neg, Real.exp_add, Real.exp_log (by positivity)]
        rw [hexp]
        have he2 : (4 : ℝ) < Real.exp 2 := by
          have h1 := Real.exp_one_gt_d9
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith only [h1, h2]
        have hden : 0 < ((Fintype.card ι : ℝ) + 2) * Real.exp 2 := by positivity
        rw [← div_eq_mul_inv, div_lt_div_iff₀ hden (by norm_num)]
        have hnn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
        nlinarith only [he2, hnn]
      have hA_sand : (cA : ℝ) ≤ partFn hA τ ∧ partFn hA τ ≤ (cA : ℝ) + (Fintype.card ι : ℝ) * Real.exp (-τ * g) := by
        unfold partFn
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι => hA.eigenvalues i < g)]
        have hlow : ∑ i ∈ Finset.univ.filter (fun i : ι => hA.eigenvalues i < g),
            Real.exp (-τ * hA.eigenvalues i) = (cA : ℝ) := by
          have h1 : ∀ i ∈ Finset.univ.filter (fun i : ι => hA.eigenvalues i < g),
              Real.exp (-τ * hA.eigenvalues i) = 1 := fun i hi => by
            have hlt := (Finset.mem_filter.mp hi).2
            have h0 : hA.eigenvalues i = 0 := (hμ_dich i).resolve_right (not_le.mpr hlt)
            simp [h0]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hhi_nn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : ι => ¬ hA.eigenvalues i < g),
            Real.exp (-τ * hA.eigenvalues i) := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
        have hhi_le : ∑ i ∈ Finset.univ.filter (fun i : ι => ¬ hA.eigenvalues i < g),
            Real.exp (-τ * hA.eigenvalues i) ≤ (Fintype.card ι : ℝ) * Real.exp (-τ * g) := by
          calc _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : ι => ¬ hA.eigenvalues i < g), Real.exp (-τ * g) := by
                refine Finset.sum_le_sum fun i hi => Real.exp_le_exp.mpr ?_
                have hge : g ≤ hA.eigenvalues i := not_lt.mp (Finset.mem_filter.mp hi).2
                nlinarith only [hge, hτ_pos]
            _ ≤ ∑ _i : ι, Real.exp (-τ * g) :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
            _ = (Fintype.card ι : ℝ) * Real.exp (-τ * g) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [hlow]; exact ⟨by linarith only [hhi_nn], by linarith only [hhi_le]⟩
      have hH_sand : (2 : ℝ) ≤ shiftedPartFn hH τ ∧
          shiftedPartFn hH τ ≤ 2 + (Fintype.card ι : ℝ) * Real.exp (-τ * g) := by
        unfold shiftedPartFn
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι => hH.eigenvalues i = E₀)]
        have hlow : ∑ i ∈ Finset.univ.filter (fun i : ι => hH.eigenvalues i = E₀),
            Real.exp (-τ * (hH.eigenvalues i - E₀)) = 2 := by
          have h1 : ∀ i ∈ Finset.univ.filter (fun i : ι => hH.eigenvalues i = E₀),
              Real.exp (-τ * (hH.eigenvalues i - E₀)) = 1 := fun i hi => by
            rw [(Finset.mem_filter.mp hi).2, sub_self, mul_zero, Real.exp_zero]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, hcard]; norm_num
        have hhi_nn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : ι => ¬ hH.eigenvalues i = E₀),
            Real.exp (-τ * (hH.eigenvalues i - E₀)) := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
        have hhi_le : ∑ i ∈ Finset.univ.filter (fun i : ι => ¬ hH.eigenvalues i = E₀),
            Real.exp (-τ * (hH.eigenvalues i - E₀)) ≤ (Fintype.card ι : ℝ) * Real.exp (-τ * g) := by
          calc _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : ι => ¬ hH.eigenvalues i = E₀), Real.exp (-τ * g) := by
                refine Finset.sum_le_sum fun i hi => Real.exp_le_exp.mpr ?_
                have hge : E₀ + g ≤ hH.eigenvalues i := (hgap i).resolve_left (Finset.mem_filter.mp hi).2
                nlinarith only [hge, hτ_pos]
            _ ≤ ∑ _i : ι, Real.exp (-τ * g) :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
            _ = (Fintype.card ι : ℝ) * Real.exp (-τ * g) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [hlow]; exact ⟨by linarith only [hhi_nn], by linarith only [hhi_le]⟩
      rw [hpartA_eq τ] at hA_sand
      exact abs_lt.mpr ⟨by linarith only [hA_sand.2, hH_sand.1, htail],
        by linarith only [hA_sand.1, hH_sand.2, htail]⟩
    have h1 := abs_lt.mp hdiff_lt
    have hlt1 : (cA : ℤ) - 2 < 1 := by exact_mod_cast h1.2
    have hgt1 : (-1 : ℤ) < (cA : ℤ) - 2 := by exact_mod_cast h1.1
    omega
  exact ⟨hμ_dich, hpartA_eq, hcardA⟩

/-- Helper: trace bound `‖((U * diag d * Uᴴ) * B).trace‖ ≤ (∑ i, |d i|) * M` for unitary `U`
    and `opNormBoundGen B M` (kept separate so `U` is abstract and never unfolded). -/
private lemma norm_trace_unitary_diag_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (d : ι → ℝ)
    {B : Matrix ι ι ℂ} {M : ℝ} (hB : opNormBoundGen B M) :
    ‖((U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ) * B).trace‖ ≤
      (∑ i : ι, |d i|) * M := by
  set Z := Uᴴ * B * U
  have hZ : opNormBoundGen Z M := by
    have h1 := opNormBoundGen_conj_unitary (U := Uᴴ)
      (by rw [conjTranspose_conjTranspose]; exact hU2)
      (by rw [conjTranspose_conjTranspose]; exact hU1) hB
    simpa only [Z, conjTranspose_conjTranspose] using h1
  have hZ_diag : ∀ i : ι, ‖Z i i‖ ≤ M := fun i => by
    let ei : ι → ℂ := Pi.single i 1
    have hnei : normSqG ei = 1 := by
      unfold normSqG ei
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hact : (Z *ᵥ ei) i = Z i i := by simp [mulVec, dotProduct, ei, Pi.single_apply]
    have hle_sq : Complex.normSq (Z i i) ≤ normSqG (Z *ᵥ ei) := by
      rw [← hact]
      exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg ((Z *ᵥ ei) j)) (Finset.mem_univ i)
    have hbd := hZ.2 ei
    rw [hnei, mul_one] at hbd
    have hsq : ‖Z i i‖ ^ 2 ≤ M ^ 2 := by rw [← Complex.normSq_eq_norm_sq]; exact le_trans hle_sq hbd
    nlinarith only [hsq, norm_nonneg (Z i i), hB.1]
  have htr : ((U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ) * B).trace =
      ∑ i : ι, ((d i : ℝ) : ℂ) * Z i i := by
    calc ((U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ) * B).trace
        = (U * (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * (Uᴴ * B))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * (Uᴴ * B) * U).trace :=
            Matrix.trace_mul_comm U _
      _ = (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Z).trace := by
            simp only [Z, Matrix.mul_assoc]
      _ = ∑ i : ι, ((d i : ℝ) : ℂ) * Z i i := by
            simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  rw [htr]
  calc ‖∑ i : ι, ((d i : ℝ) : ℂ) * Z i i‖
      ≤ ∑ i : ι, ‖((d i : ℝ) : ℂ) * Z i i‖ := norm_sum_le _ _
    _ = ∑ i : ι, |d i| * ‖Z i i‖ :=
          Finset.sum_congr rfl fun i _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ i : ι, |d i| * M :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hZ_diag i) (abs_nonneg _)
    _ = (∑ i : ι, |d i|) * M := (Finset.sum_mul _ _ _).symm

/-- Helper: operator-norm bound `opNormBoundGen (U * diag d * Uᴴ) M` for abstract unitary `U`. -/
private lemma opNormBoundGen_unitary_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (d : ι → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hd : ∀ i : ι, |d i| ≤ M) :
    opNormBoundGen (U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ) M := by
  refine opNormBoundGen_conj_unitary hU1 hU2 ⟨hM, fun v => ?_⟩
  unfold normSqG
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Matrix.mulVec_diagonal, Complex.normSq_mul, Complex.normSq_ofReal]
  have hsq : d i * d i ≤ M ^ 2 := by
    have h1 : |d i| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
    rw [sq_abs, sq] at h1; exact h1
  exact mul_le_mul_of_nonneg_right hsq (Complex.normSq_nonneg _)

/-- Helper: trace of `U * diag d * Uᴴ` equals `∑ i, (d i : ℂ)` for abstract unitary `U`. -/
private lemma trace_unitary_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU2 : Uᴴ * U = 1) (d : ι → ℝ) :
    (U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ).trace = ∑ i : ι, ((d i : ℝ) : ℂ) := by
  calc (U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ).trace
      = (Uᴴ * (U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)))).trace :=
          Matrix.trace_mul_comm (U * Matrix.diagonal _) Uᴴ
    _ = (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ))).trace := by
          simp only [← Matrix.mul_assoc, hU2, Matrix.one_mul]
    _ = ∑ i : ι, ((d i : ℝ) : ℂ) := by simp [Matrix.trace, Matrix.diag]

/-- Spectral trace comparison between `A = exp(t * E_star) • hermExp hH t` and the rank-2
    ground projector `P = specFilterMat hA g` when `H` has exact 2-fold ground energy `E₀`
    and spectral gap `g`. -/
lemma norm_trace_exp_sub_rank2_proj_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {g E_star δ t : ℝ}
    (hg : 0 < g) (ht : 0 ≤ t) (hδ : |hermGroundEnergy hH - E_star| ≤ δ)
    (hcard : (Finset.univ.filter fun i : ι => hH.eigenvalues i = hermGroundEnergy hH).card = 2)
    (hgap : ∀ i : ι, hH.eigenvalues i = hermGroundEnergy hH ∨ hermGroundEnergy hH + g ≤ hH.eigenvalues i)
    (hA : (H - ((hermGroundEnergy hH : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian)
    (htδ : t * δ ≤ 1 / 2) :
    let A := ((Real.exp (t * E_star) : ℝ) : ℂ) • hermExp hH t
    let P := specFilterMat hA g
    let η₁ : ℝ := 2 * t * δ
    let η₂ : ℝ := Real.exp (t * δ) * Real.exp (-(t / 2) * g) * shiftedPartFn hH (t / 2)
    ‖A.trace - 2‖ ≤ 2 * η₁ + η₂ ∧
    ∀ {X : Matrix ι ι ℂ}, opNormBoundGen X 1 →
      ‖(A * X * A * X).trace - (P * X * P * X).trace‖ ≤ (2 * η₁ + η₂) * (2 + η₁ + η₂) := by
  intro A P η₁ η₂
  set E₀ := hermGroundEnergy hH
  have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) hδ
  have hA_eq : A = ((Real.exp (t * (E_star - E₀)) : ℝ) : ℂ) • hermExp hA t := by
    dsimp only [A]
    rw [hermExp_eq_smul_sub_one hH E₀ t hA, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    refine congrArg (fun x => ((Real.exp x : ℝ) : ℂ) • hermExp hA t) (by ring)
  obtain ⟨hμ_dich, hpartA_eq, hcardA⟩ := shifted_herm_dich_and_card hH hg hcard hgap hA
  set U : Matrix ι ι ℂ := hA.eigenvectorUnitary.1
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  let a_ev : ι → ℝ := fun i => Real.exp (t * (E_star - E₀)) * Real.exp (-t * hA.eigenvalues i)
  let p_ev : ι → ℝ := fun i => if hA.eigenvalues i < g then 1 else 0
  have hA_diag : A = U * Matrix.diagonal (fun i => ((a_ev i : ℝ) : ℂ)) * Uᴴ := by
    rw [hA_eq]; unfold hermExp hermFunGen
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    refine congrArg (fun D => U * D * Uᴴ) ?_
    ext i j; simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, a_ev]
    split_ifs <;> simp [Complex.ofReal_mul]
  have hP_diag : P = U * Matrix.diagonal (fun i => ((p_ev i : ℝ) : ℂ)) * Uᴴ := by
    have hD : Matrix.diagonal (fun i => ((specFilter g (hA.eigenvalues i) : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => ((p_ev i : ℝ) : ℂ)) := by
      ext i j; simp only [Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij; congr 1
        rcases hμ_dich i with h0 | hge
        · simp [p_ev, specFilter, h0, hg]
        · have hle : 1 - hA.eigenvalues i / g ≤ 0 := by
            have : 1 ≤ hA.eigenvalues i / g := (one_le_div hg).mpr hge
            linarith only [this]
          simp [p_ev, specFilter, not_lt.mpr hge, max_eq_left hle]
      · rfl
    dsimp only [P]; unfold specFilterMat hermFunGen
    rw [hD]
  have hexp_diff : |Real.exp (t * (E_star - E₀)) - 1| ≤ η₁ := by
    have habs : |t * (E_star - E₀)| ≤ t * δ := by
      rw [abs_mul, abs_of_nonneg ht, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hδ ht
    have hbd := Real.abs_exp_sub_one_le (x := t * (E_star - E₀)) (by linarith only [habs, htδ])
    calc |Real.exp (t * (E_star - E₀)) - 1|
        ≤ 2 * |t * (E_star - E₀)| := hbd
      _ ≤ 2 * (t * δ) := by linarith only [habs]
      _ = η₁ := by dsimp [η₁]; ring
  have hsum_abs : ∑ i : ι, |a_ev i - p_ev i| ≤ 2 * η₁ + η₂ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι => hA.eigenvalues i < g)]
    have hlow : ∑ i ∈ Finset.univ.filter (fun i : ι => hA.eigenvalues i < g), |a_ev i - p_ev i| ≤ 2 * η₁ := by
      calc _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : ι => hA.eigenvalues i < g), η₁ := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hlt := (Finset.mem_filter.mp hi).2
            have h0 : hA.eigenvalues i = 0 := (hμ_dich i).resolve_right (not_le.mpr hlt)
            simp only [a_ev, p_ev, h0, hg, ↓reduceIte, mul_zero, Real.exp_zero, mul_one]
            exact hexp_diff
        _ = 2 * η₁ := by rw [Finset.sum_const, hcardA]; norm_num
    have hhi : ∑ i ∈ Finset.univ.filter (fun i : ι => ¬ hA.eigenvalues i < g), |a_ev i - p_ev i| ≤ η₂ := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : ι => ¬ hA.eigenvalues i < g),
          |a_ev i - p_ev i| ≤
            Real.exp (t * δ) * Real.exp (-(t / 2) * g) * Real.exp (-(t / 2) * hA.eigenvalues i) := fun i hi => by
        have hge : g ≤ hA.eigenvalues i := not_lt.mp (Finset.mem_filter.mp hi).2
        simp only [a_ev, p_ev, not_lt.mpr hge, ↓reduceIte, sub_zero, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hE_hi : E_star - E₀ ≤ δ := by
          have h1 := (abs_le.mp hδ).1; linarith only [h1]
        nlinarith only [hE_hi, hge, ht]
      calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i : ι => ¬ hA.eigenvalues i < g),
              Real.exp (t * δ) * Real.exp (-(t / 2) * g) * Real.exp (-(t / 2) * hA.eigenvalues i) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ i : ι, Real.exp (t * δ) * Real.exp (-(t / 2) * g) * Real.exp (-(t / 2) * hA.eigenvalues i) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
        _ = Real.exp (t * δ) * Real.exp (-(t / 2) * g) * partFn hA (t / 2) := by
            rw [← Finset.mul_sum]; rfl
        _ = η₂ := by rw [hpartA_eq (t / 2)]
    linarith only [hlow, hhi]
  have hdiag_trace_bound : ∀ {B : Matrix ι ι ℂ} {M : ℝ}, opNormBoundGen B M →
      ‖((A - P) * B).trace‖ ≤ (2 * η₁ + η₂) * M := fun {B M} hB => by
    have hdiff_diag : A - P = U * Matrix.diagonal (fun i => (((a_ev i - p_ev i : ℝ)) : ℂ)) * Uᴴ := by
      rw [hA_diag, hP_diag, ← Matrix.sub_mul, ← Matrix.mul_sub]
      refine congrArg (fun D => U * D * Uᴴ) ?_
      ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> simp
    rw [congrArg (fun X => ‖(X * B).trace‖) hdiff_diag]
    exact le_trans (norm_trace_unitary_diag_mul_le U hU1 hU2 (fun i => a_ev i - p_ev i) hB)
      (mul_le_mul_of_nonneg_right hsum_abs hB.1)
  have hP_tr : P.trace = 2 := by
    rw [hP_diag, trace_unitary_diag U hU2 p_ev]
    simp only [p_ev]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι => hA.eigenvalues i < g)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : ι => hA.eigenvalues i < g),
        (((if hA.eigenvalues i < g then (1 : ℝ) else 0) : ℝ) : ℂ) = 2 := by
      have hc : ∀ i ∈ Finset.univ.filter (fun i : ι => hA.eigenvalues i < g),
          (((if hA.eigenvalues i < g then (1 : ℝ) else 0) : ℝ) : ℂ) = 1 := fun i hi => by
        rw [ite_eq_left (Finset.mem_filter.mp hi).2]; simp
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hcardA]; norm_num
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : ι => ¬ hA.eigenvalues i < g),
        (((if hA.eigenvalues i < g then (1 : ℝ) else 0) : ℝ) : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun i hi => by
        rw [ite_eq_right (Finset.mem_filter.mp hi).2]; simp
    rw [h1, h2, add_zero]
  constructor
  · have h1 := hdiag_trace_bound (opNormBoundGen_one (ι := ι))
    rw [Matrix.mul_one, Matrix.trace_sub, hP_tr, mul_one] at h1
    exact h1
  · intro X hX
    have hη₁_nn : 0 ≤ η₁ := by dsimp [η₁]; positivity
    have hη₂_nn : 0 ≤ η₂ := by dsimp [η₂]; exact mul_nonneg (by positivity) (shiftedPartFn_pos hH (t / 2)).le
    have ha_abs : ∀ i : ι, |a_ev i| ≤ 1 + η₁ + η₂ := fun i => by
      have ha_pos : 0 < a_ev i := mul_pos (Real.exp_pos _) (Real.exp_pos _)
      rw [abs_of_pos ha_pos]
      by_cases hlt : hA.eigenvalues i < g
      · have h0 : hA.eigenvalues i = 0 := (hμ_dich i).resolve_right (not_le.mpr hlt)
        have h2 : |a_ev i - 1| ≤ η₁ := by
          simp only [a_ev, h0, mul_zero, Real.exp_zero, mul_one]; exact hexp_diff
        linarith only [(abs_le.mp h2).2, hη₂_nn]
      · have hhi_i : a_ev i ≤ Real.exp (t * δ) * Real.exp (-(t / 2) * g) * Real.exp (-(t / 2) * hA.eigenvalues i) := by
          dsimp [a_ev]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hge : g ≤ hA.eigenvalues i := not_lt.mp hlt
          have hE_hi : E_star - E₀ ≤ δ := by linarith only [(abs_le.mp hδ).1]
          nlinarith only [hE_hi, hge, ht]
        have hle_sum : Real.exp (-(t / 2) * hA.eigenvalues i) ≤ shiftedPartFn hH (t / 2) := by
          rw [← hpartA_eq (t / 2)]
          exact Finset.single_le_sum (f := fun j => Real.exp (-(t / 2) * hA.eigenvalues j))
            (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)
        have h2 : a_ev i ≤ η₂ := le_trans hhi_i (mul_le_mul_of_nonneg_left hle_sum (by positivity))
        linarith only [h2, hη₁_nn]
    have hA_op : opNormBoundGen A (1 + η₁ + η₂) := by
      rw [hA_diag]
      exact opNormBoundGen_unitary_diag U hU1 hU2 a_ev (by linarith only [hη₁_nn, hη₂_nn]) ha_abs
    have hP_op : opNormBoundGen P 1 := by
      rw [hP_diag]
      refine opNormBoundGen_unitary_diag U hU1 hU2 p_ev zero_le_one fun i => ?_
      dsimp [p_ev]; split_ifs <;> norm_num
    have hXAX : opNormBoundGen (X * A * X) (1 + η₁ + η₂) := by
      have h1 := opNormBoundGen_mul (opNormBoundGen_mul hX hA_op) hX
      simpa only [one_mul, mul_one] using h1
    have hXPX : opNormBoundGen (X * P * X) 1 := by
      have h1 := opNormBoundGen_mul (opNormBoundGen_mul hX hP_op) hX
      simpa only [one_mul] using h1
    have hsplit : (A * X * A * X).trace - (P * X * P * X).trace =
        ((A - P) * (X * A * X)).trace + ((A - P) * (X * P * X)).trace := by
      have hcyc : ((A - P) * (X * P * X)).trace = (P * X * (A - P) * X).trace := by
        calc ((A - P) * (X * P * X)).trace
            = (((A - P) * X) * (P * X)).trace := by simp only [Matrix.mul_assoc]
          _ = ((P * X) * ((A - P) * X)).trace := Matrix.trace_mul_comm _ _
          _ = (P * X * (A - P) * X).trace := by simp only [Matrix.mul_assoc]
      rw [hcyc, ← Matrix.trace_add, ← Matrix.trace_sub]
      refine congrArg Matrix.trace ?_
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      exact (sub_add_sub_cancel (A * (X * (A * X))) (P * (X * (A * X))) (P * (X * (P * X)))).symm
    rw [hsplit]
    have h1 := hdiag_trace_bound hXAX
    have h2 := hdiag_trace_bound hXPX
    have htri := norm_add_le (((A - P) * (X * A * X)).trace) (((A - P) * (X * P * X)).trace)
    linarith only [htri, h1, h2]

/-- Single isolated star wrapped as a `StarNetwork 1 0 0` (so `SegNetwork.shiftedPartFn_poly`
    gives a polynomial upper bound on `shiftedPartFn` of `StarJoining.starHam`). -/
private def singleStarNet (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (L : ℕ) (hL : 1 ≤ L) :
    StarNetwork 1 0 0 where
  kind := fun _ => CenterKind.qubit d hd1 hd3
  on := fun _ => true
  armLen := fun _ _ => L
  harmLen := fun _ _ => hL
  wireLen := fun w => Fin.elim0 w
  hwireLen := fun w => Fin.elim0 w
  joinL := fun j => Fin.elim0 j
  joinR := fun j => Fin.elim0 j
  hjoin_ne := fun j => Fin.elim0 j
  hjoin_disj := fun j => Fin.elim0 j
  hjoin_not_att := fun j => Fin.elim0 j

private lemma singleStar_shiftedPartFn_poly (h : BaseTraceHyp) :
    ∃ (C_sp D_sp : ℝ), 0 < C_sp ∧ 0 ≤ D_sp ∧
      ∀ (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (L : ℕ) (hL : 1 ≤ L) (τ : ℝ),
        C_sp * (Real.log ((L : ℝ) + 2) + 1) ≤ τ →
        shiftedPartFn (StarJoining.starHam_isHermitian (CenterKind.qubit d hd1 hd3) true (fun _ => L) (fun _ => hL)) τ ≤
          2 * (3 * (L : ℝ) + 2) ^ D_sp := by
  obtain ⟨C₀, hC₀_pos, hpoly⟩ := SegNetwork.shiftedPartFn_poly h
  obtain ⟨c_end, hc_end_nn, hc_end_ge⟩ : ∃ c_end : ℝ, 0 ≤ c_end ∧ openChainEndConst h ≤ c_end :=
    ⟨max 0 (openChainEndConst h), le_max_left _ _, le_max_right _ _⟩
  let K_max : ℝ := 8 * 1 + (3 / 4 : ℝ) * (3 : ℝ)
  let D_sp : ℝ := (1 + 2 * K_max + c_end * 3) * C₀
  have hD_nn : 0 ≤ D_sp := by dsimp [D_sp, K_max]; positivity
  let C_sp : ℝ := 2 * C₀ + 1
  refine ⟨C_sp, D_sp, by positivity, hD_nn, ?_⟩
  intro d hd1 hd3 L hL τ hτ
  let N := singleStarNet d hd1 hd3 L hL
  have hsep : N.WellSeparated 2 := fun s =>
    ⟨fun ⟨j, _⟩ => Fin.elim0 j, fun ⟨j, _⟩ => Fin.elim0 j, fun ⟨⟨j, _⟩, _⟩ => Fin.elim0 j⟩
  obtain ⟨t₀, ht₀_le, hpoly_N⟩ := hpoly N.toSegNetwork (by omega : 2 ≤ 2) hsep
  have hM_le : ((∑ s : StarNetSeg N.kind 0, N.toSegNetwork.len s : ℕ) : ℝ) ≤ 3 * (L : ℝ) := by
    have hM_nat : (∑ s : StarNetSeg N.kind 0, N.toSegNetwork.len s) = d * L := by
      rw [Fintype.sum_sum_type]
      have h1 : (∑ vr : (Σ v : Fin 1, Fin (N.kind v).deg), N.toSegNetwork.len (Sum.inl vr)) = d * L := by
        change ∑ vr : (Σ v : Fin 1, Fin (N.kind v).deg), L = d * L
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_sigma]
        simp only [N, singleStarNet, CenterKind.deg, Fintype.card_fin, Finset.sum_const,
          Finset.card_univ, smul_eq_mul, one_mul]
      have h2 : (∑ w : Fin 0, N.toSegNetwork.len (Sum.inr w)) = 0 := by simp
      rw [h1, h2, add_zero]
    rw [hM_nat]
    have hnat : d * L ≤ 3 * L := Nat.mul_le_mul_right L hd3
    have hcast : ((d * L : ℕ) : ℝ) ≤ ((3 * L : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast ⊢; exact hcast
  have ht₀_τ : t₀ ≤ τ := by
    have hlog3 : Real.log (3 * (L : ℝ) + 2) ≤ 2 * (Real.log ((L : ℝ) + 2) + 1) := by
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      have hle : 3 * (L : ℝ) + 2 ≤ 3 * ((L : ℝ) + 2) := by linarith only [hL_nn]
      have h1 : Real.log (3 * (L : ℝ) + 2) ≤ Real.log 3 + Real.log ((L : ℝ) + 2) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]
        exact Real.log_le_log (by positivity) hle
      have hlog3_le : Real.log 3 ≤ 2 := by
        have h3 : (3 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (2 : ℝ); linarith
        calc Real.log 3 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h3
          _ = 2 := Real.log_exp 2
      have hlogL : 0 ≤ Real.log ((L : ℝ) + 2) := Real.log_nonneg (by linarith only [hL_nn])
      linarith only [h1, hlog3_le, hlogL]
    have hlogM : Real.log (((∑ s : StarNetSeg N.kind 0, N.toSegNetwork.len s : ℕ) : ℝ) + 2) ≤
        Real.log (3 * (L : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith only [hM_le])
    have hlogL : 0 ≤ Real.log ((L : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) L])
    calc t₀ ≤ C₀ * Real.log (((∑ s : StarNetSeg N.kind 0, N.toSegNetwork.len s : ℕ) : ℝ) + 2) := ht₀_le
      _ ≤ C₀ * (2 * (Real.log ((L : ℝ) + 2) + 1)) :=
          mul_le_mul_of_nonneg_left (le_trans hlogM hlog3) hC₀_pos.le
      _ ≤ C_sp * (Real.log ((L : ℝ) + 2) + 1) := by
          dsimp [C_sp]; nlinarith only [hlogL]
      _ ≤ τ := hτ
  -- Reindex `N.H₀` directly to `StarJoining.starHam (CenterKind.qubit d hd1 hd3) true (fun _ => L)`
  let eW : N.WiresIdx ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ w => Fin.elim0 w
      left_inv := fun f => funext fun w => Fin.elim0 w
      right_inv := fun _ => rfl }
  let e1 : N.StarsIdx ≃ StarJoining.StarIdx (CenterKind.qubit d hd1 hd3) (fun _ => L) :=
    { toFun := fun f => f 0
      invFun := fun x _ => x
      left_inv := fun f => funext fun v => by fin_cases v; rfl
      right_inv := fun _ => rfl }
  let eAll : N.Idx ≃ StarJoining.StarIdx (CenterKind.qubit d hd1 hd3) (fun _ => L) :=
    N.decompEquiv.trans ((Equiv.prodCongr e1 eW).trans (Equiv.prodPUnit _))
  have hH0_re : Matrix.reindex eAll eAll N.H₀ =
      StarJoining.starHam (CenterKind.qubit d hd1 hd3) true (fun _ => L) (fun _ => hL) := by
    let eR := (Equiv.prodCongr e1 eW).trans (Equiv.prodPUnit _)
    have hcomp : Matrix.reindex eAll eAll N.H₀ =
        Matrix.reindex eR eR (Matrix.reindex N.decompEquiv N.decompEquiv N.H₀) := by ext x y; rfl
    rw [hcomp, N.H₀_reindex_decomp]
    have hW0 : depSum (fun w : Fin 0 => openChainHam (N.wireLen w)) = 0 := by unfold depSum; simp
    rw [hW0]
    have hks : kronSum (depSum (fun v : Fin 1 =>
          StarJoining.starHam (N.kind v) (N.on v) (N.armLen v) (N.harmLen v)))
        (0 : Matrix N.WiresIdx N.WiresIdx ℂ) =
        depSum (fun v : Fin 1 =>
          StarJoining.starHam (N.kind v) (N.on v) (N.armLen v) (N.harmLen v)) ⊗ₖ
          (1 : Matrix N.WiresIdx N.WiresIdx ℂ) := by
      unfold kronSum; rw [Matrix.kronecker_zero, add_zero]
    rw [hks]
    ext x y
    have hR : ∀ z, eR.symm z = ((fun _ : Fin 1 => z : N.StarsIdx), eW.symm ()) := fun _ => rfl
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hR]
    change (depSum (fun v : Fin 1 =>
          StarJoining.starHam (N.kind v) (N.on v) (N.armLen v) (N.harmLen v)))
        (fun _ => x) (fun _ => y) *
        (1 : Matrix N.WiresIdx N.WiresIdx ℂ) (eW.symm ()) (eW.symm ()) = _
    rw [Matrix.one_apply, ite_eq_left rfl, mul_one]
    simp only [depSum, depOpAt, Fin.sum_univ_one]
    change (if ∀ j : Fin 1, j ≠ 0 → x = y then
        StarJoining.starHam (CenterKind.qubit d hd1 hd3) true (fun _ => L) (fun _ => hL) x y else 0) = _
    have hall : ∀ j : Fin 1, j ≠ 0 → x = y := fun j hj => absurd (Fin.eq_zero j) hj
    rw [ite_eq_left hall]
  have hspf_eq : shiftedPartFn (StarJoining.starHam_isHermitian (CenterKind.qubit d hd1 hd3) true (fun _ => L) (fun _ => hL)) τ =
      shiftedPartFn N.hH₀ τ := by
    have h1 := shiftedPartFn_reindex eAll N.hH₀ τ
    have h2 : shiftedPartFn (StarJoining.starHam_isHermitian (CenterKind.qubit d hd1 hd3) true (fun _ => L) (fun _ => hL)) τ =
        shiftedPartFn (isHermitian_reindex eAll N.hH₀) τ := by
      rw [shiftedPartFn_eq_exp_mul_partFn, shiftedPartFn_eq_exp_mul_partFn]
      have hg := hermGroundEnergy_congr (StarJoining.starHam_isHermitian _ _ _ _) (isHermitian_reindex eAll N.hH₀) hH0_re.symm
      have hp := partFn_congr (StarJoining.starHam_isHermitian _ _ _ _) (isHermitian_reindex eAll N.hH₀) hH0_re.symm τ
      rw [hg, hp]
    rw [h2, h1]
  rw [hspf_eq]
  have hbd := (hpoly_N τ ht₀_τ).1
  have hcard_core : (Fintype.card (StarNetCoreIdx N.kind) : ℝ) = 2 := by
    have hc : Fintype.card (StarNetCoreIdx N.kind) = 2 := by
      unfold StarNetCoreIdx
      rw [Fintype.card_pi]
      simp [N, singleStarNet, CenterKind.CoreIdx]
    exact_mod_cast hc
  rw [hcard_core] at hbd
  refine le_trans hbd ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hK_le : N.toSegNetwork.K_ext +
      (3 / 4 : ℝ) * ((Fintype.card (Σ v : Fin 1, Fin (N.kind v).deg) + 0 : ℕ) : ℝ) ≤ K_max := by
    have hKext : N.toSegNetwork.K_ext = 8 * (1 : ℝ) := rfl
    have hc_sig : Fintype.card (Σ v : Fin 1, Fin (N.kind v).deg) = d := by
      simp [N, singleStarNet, CenterKind.deg]
    rw [hKext, hc_sig, Nat.add_zero]
    dsimp [K_max]
    have hd_r : (d : ℝ) ≤ (3 : ℝ) := by exact_mod_cast hd3
    linarith only [hd_r]
  have hS_card : (Fintype.card (StarNetSeg N.kind 0) : ℝ) ≤ 3 := by
    have hc_seg : Fintype.card (StarNetSeg N.kind 0) = d := by
      simp [StarNetSeg, N, singleStarNet, CenterKind.deg]
    rw [hc_seg]; exact_mod_cast hd3
  have hD_le : (1 + 2 * (N.toSegNetwork.K_ext +
      (3 / 4 : ℝ) * ((Fintype.card (Σ v : Fin 1, Fin (N.kind v).deg) + 0 : ℕ) : ℝ)) +
      openChainEndConst h * (Fintype.card (StarNetSeg N.kind 0) : ℝ)) * C₀ ≤ D_sp := by
    dsimp [D_sp]
    refine mul_le_mul_of_nonneg_right ?_ hC₀_pos.le
    have h2 : openChainEndConst h * (Fintype.card (StarNetSeg N.kind 0) : ℝ) ≤ c_end * 3 :=
      calc _ ≤ c_end * (Fintype.card (StarNetSeg N.kind 0) : ℝ) :=
            mul_le_mul_of_nonneg_right hc_end_ge (Nat.cast_nonneg _)
        _ ≤ c_end * 3 := mul_le_mul_of_nonneg_left hS_card hc_end_nn
    simp only [Nat.add_zero] at hK_le ⊢
    linarith only [hK_le, h2]
  have hbase_ge1 : (1 : ℝ) ≤ ((∑ s : StarNetSeg N.kind 0, N.toSegNetwork.len s : ℕ) : ℝ) + 2 := by
    have hnn : (0 : ℝ) ≤ ((∑ s : StarNetSeg N.kind 0, N.toSegNetwork.len s : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith only [hnn]
  calc (((∑ s : StarNetSeg N.kind 0, N.toSegNetwork.len s : ℕ) : ℝ) + 2) ^
          ((1 + 2 * (N.toSegNetwork.K_ext +
            (3 / 4 : ℝ) * ((Fintype.card (Σ v : Fin 1, Fin (N.kind v).deg) + 0 : ℕ) : ℝ)) +
            openChainEndConst h * (Fintype.card (StarNetSeg N.kind 0) : ℝ)) * C₀)
      ≤ (((∑ s : StarNetSeg N.kind 0, N.toSegNetwork.len s : ℕ) : ℝ) + 2) ^ D_sp :=
        Real.rpow_le_rpow_of_exponent_le hbase_ge1 hD_le
    _ ≤ (3 * (L : ℝ) + 2) ^ D_sp :=
        Real.rpow_le_rpow (by positivity) (by linarith only [hM_le]) hD_nn

/-- Helper definitions for the star-with-`d`-free-caps graph on `Fin (d + 1)`. -/
private abbrev starCapSrc (d : ℕ) : Fin d → Fin (d + 1) := fun _ => 0
private abbrev starCapDst (d : ℕ) : Fin d → Fin (d + 1) := fun r => r.succ

private abbrev starCapIdx (d a : ℕ) : Fin (d + 1) → Type :=
  Fin.cases (WireTrotter.StarIdx (Inc (starCapSrc d) (starCapDst d) 0) a) (fun _ => Unit)

private local instance instFintypeStarCapIdx (d a : ℕ) : ∀ v : Fin (d + 1), Fintype (starCapIdx d a v) :=
  Fin.cases (by dsimp [starCapIdx]; exact inferInstance) (fun _ => by dsimp [starCapIdx]; exact inferInstance)

private local instance instDecidableEqStarCapIdx (d a : ℕ) : ∀ v : Fin (d + 1), DecidableEq (starCapIdx d a v) :=
  Fin.cases (by dsimp [starCapIdx]; exact inferInstance) (fun _ => by dsimp [starCapIdx]; exact inferInstance)

private def starCapInc0Equiv (d : ℕ) : Inc (starCapSrc d) (starCapDst d) 0 ≃ Fin d where
  toFun := fun p => p.1.1
  invFun := fun r => ⟨(r, false), rfl⟩
  left_inv := fun ⟨⟨r, b⟩, hp⟩ => by
    cases b
    · rfl
    · exfalso; exact Fin.succ_ne_zero r hp
  right_inv := fun _ => rfl

@[instance_reducible]
private def starCapIncSuccUnique (d : ℕ) (r : Fin d) : Unique (Inc (starCapSrc d) (starCapDst d) r.succ) where
  default := ⟨(r, true), rfl⟩
  uniq := fun ⟨⟨r', b⟩, hp⟩ => by
    cases b
    · exfalso; exact (Fin.succ_ne_zero r) hp.symm
    · have hr : r' = r := Fin.succ_injective _ hp
      subst hr; rfl

private def starCapPiece (d a : ℕ) (ha1 : 1 ≤ a) :
    ∀ v : Fin (d + 1), GraphPiece (starCapIdx d a v) (Inc (starCapSrc d) (starCapDst d) v) :=
  Fin.cases (starPiece (Inc (starCapSrc d) (starCapDst d) 0) a ha1)
    (fun r => freeCapPiece (Inc (starCapSrc d) (starCapDst d) r.succ))

private def starCapOp {d a : ℕ}
    (X0 : Matrix (WireTrotter.StarIdx (Inc (starCapSrc d) (starCapDst d) 0) a)
      (WireTrotter.StarIdx (Inc (starCapSrc d) (starCapDst d) 0) a) ℂ) :
    ∀ v : Fin (d + 1), Matrix (starCapIdx d a v) (starCapIdx d a v) ℂ :=
  Fin.cases X0 (fun _ => (1 : Matrix Unit Unit ℂ))

private def starCapEquiv {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (a : ℕ) :
    GraphNetIdx (starCapIdx d a) (fun _ : Fin d => a / 2) (fun _ : Fin d => a - a / 2) ≃
      StarJoining.StarIdx (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a) where
  toFun := fun ⟨v_cfg, br_cfg⟩ =>
    ((v_cfg 0).1,
     fun ⟨r, j⟩ =>
       if hj1 : j.val < a then (v_cfg 0).2 ⟨(r, false), rfl⟩ ⟨j.val, hj1⟩
       else if hj2 : j.val < a + a / 2 then (br_cfg r).1 ⟨j.val - a, by dsimp only; omega⟩
       else (br_cfg r).2 ⟨j.val - (a + a / 2), by have hj := j.isLt; dsimp only at hj ⊢; omega⟩)
  invFun := fun ⟨q, cells⟩ =>
    (Fin.cases (q, fun p i => cells ⟨p.1.1, ⟨i.val, by have hi := i.isLt; dsimp only; omega⟩⟩) (fun _ => ()),
     fun r => (fun i => cells ⟨r, ⟨a + i.val, by have hi := i.isLt; dsimp only at hi ⊢; omega⟩⟩,
               fun i => cells ⟨r, ⟨a + a / 2 + i.val, by have hi := i.isLt; dsimp only at hi ⊢; omega⟩⟩))
  left_inv := fun ⟨v_cfg, br_cfg⟩ => by
    refine Prod.ext (funext fun v => ?_) (funext fun r => Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · refine Fin.cases ?_ (fun r => rfl) v
      refine Prod.ext rfl (funext fun p => funext fun i => ?_)
      have hp_eq : p = ⟨(p.1.1, false), rfl⟩ := by
        rcases p with ⟨⟨r', b'⟩, hp'⟩
        cases b'
        · rfl
        · exfalso; exact Fin.succ_ne_zero r' hp'
      change (if hj1 : i.val < a then (v_cfg 0).2 ⟨(p.1.1, false), rfl⟩ ⟨i.val, hj1⟩ else _) = (v_cfg 0).2 p i
      rw [dite_eq_left i.isLt, ← hp_eq]
    · dsimp only
      have hi := i.isLt
      dsimp only at hi
      have h1 : ¬ a + i.val < a := by omega
      have h2 : a + i.val < a + a / 2 := by omega
      rw [dite_eq_right h1, dite_eq_left h2]
      exact congrArg (br_cfg r).1 (Fin.ext (by dsimp; omega))
    · dsimp only
      have h1 : ¬ a + a / 2 + i.val < a := by omega
      have h2 : ¬ a + a / 2 + i.val < a + a / 2 := by omega
      rw [dite_eq_right h1, dite_eq_right h2]
      exact congrArg (br_cfg r).2 (Fin.ext (by dsimp; omega))
  right_inv := fun ⟨q, cells⟩ => by
    refine Prod.ext rfl (funext fun ⟨r, j⟩ => ?_)
    dsimp only
    by_cases hj1 : j.val < a
    · rw [dite_eq_left hj1]; rfl
    · by_cases hj2 : j.val < a + a / 2
      · rw [dite_eq_right hj1, dite_eq_left hj2]
        exact congrArg cells (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega))))
      · rw [dite_eq_right hj1, dite_eq_right hj2]
        exact congrArg cells (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega))))

/-- Part 1 of star-cap equivalence: 1-copy and 2-copy `contractNet` equal `evalTensor`. -/
private lemma starCap_contractNet_eq {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
    (eI : I ≃ Fin d) (a : ℕ) (ha2 : 2 ≤ a)
    (X_I : Matrix (WireTrotter.StarIdx I a) (WireTrotter.StarIdx I a) ℂ) (t : ℝ) (s : ℕ) :
    have ha1 : 1 ≤ a := by omega
    let eInc0' : Inc (starCapSrc d) (starCapDst d) 0 ≃ I := (starCapInc0Equiv d).trans eI.symm
    let e_s0 : WireTrotter.StarIdx (Inc (starCapSrc d) (starCapDst d) 0) a ≃ WireTrotter.StarIdx I a :=
      Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.arrowCongr eInc0' (Equiv.refl (ChainIdx a)))
    let X0 := Matrix.reindex e_s0.symm e_s0.symm X_I
    let V_c := starCapPiece d a ha1
    let X_c := starCapOp X0
    let bL : Fin d → ℕ := fun _ => a / 2
    let bR : Fin d → ℕ := fun _ => a - a / 2
    let x_on : Fin d → Bool := fun _ => true
    contractNet (starCapSrc d) (starCapDst d) (fun v => gpVec (V_c v) (X_c v) s t)
        (graphWireMat bL bR x_on s t) =
      evalTensor (gpVec (starPiece I a ha1) X_I s t)
        (fun _ => (transferMat s t) ^ a *ᵥ freeEndVec s) ∧
    contractNet (starCapSrc d) (starCapDst d) (fun v => gpVec2 (V_c v) (X_c v) s t)
        (graphWireMat bL bR x_on (2 * s) (2 * t)) =
      evalTensor (gpVec2 (starPiece I a ha1) X_I s t)
        (fun _ => (transferMat (2 * s) (2 * t)) ^ a *ᵥ freeEndVec (2 * s)) := by
  intro ha1 eInc0' e_s0 X0 V_c X_c bL bR x_on
  constructor
  · unfold contractNet evalTensor
    let e_pair : (Fin d → HistIdx s × HistIdx s) ≃ ((Fin d → HistIdx s) × (Fin d → HistIdx s)) :=
      Equiv.arrowProdEquivProdArrow _ _ _
    rw [← e_pair.symm.sum_comp, Fintype.sum_prod_type]
    let e_g : (I → HistIdx s) ≃ (Fin d → HistIdx s) := Equiv.arrowCongr eI (Equiv.refl (HistIdx s))
    rw [← e_g.sum_comp]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_eq_single (fun _ : Fin d => freeHist s)]
    · rw [Fin.prod_univ_succ]
      have hcap : ∏ r : Fin d, gpVec (V_c r.succ) (X_c r.succ) s t
          (restrictAt (starCapSrc d) (starCapDst d) (e_pair.symm (e_g g, fun _ => freeHist s)) r.succ) = 1 := by
        refine Finset.prod_eq_one fun r _ => ?_
        have h1 := @gpVec_freeCapPiece (Inc (starCapSrc d) (starCapDst d) r.succ) _ _
          (starCapIncSuccUnique d r) s t
          (restrictAt (starCapSrc d) (starCapDst d) (e_pair.symm (e_g g, fun _ => freeHist s)) r.succ)
        change gpVec (freeCapPiece (Inc (starCapSrc d) (starCapDst d) r.succ)) 1 s t _ = 1
        rw [h1]
        have hdef : restrictAt (starCapSrc d) (starCapDst d)
            (e_pair.symm (e_g g, fun _ => freeHist s)) r.succ (starCapIncSuccUnique d r).default = freeHist s := rfl
        rw [hdef]; simp [freeEndVec]
      rw [hcap, mul_one]
      have hv0 : gpVec (V_c 0) (X_c 0) s t
          (restrictAt (starCapSrc d) (starCapDst d) (e_pair.symm (e_g g, fun _ => freeHist s)) 0) =
          gpVec (starPiece I a ha1) X_I s t g := by
        change gpVec (starPiece (Inc (starCapSrc d) (starCapDst d) 0) a ha1) X0 s t _ = _
        have hre := (gpVec_starPiece_reindex eInc0' a ha1 X_I s t
          (restrictAt (starCapSrc d) (starCapDst d) (e_pair.symm (e_g g, fun _ => freeHist s)) 0)
          (fun _ => freeHist (2 * s))).1
        rw [hre]
        congr 1; funext r
        have hinc : eInc0'.symm r = ⟨(eI r, false), rfl⟩ := by
          dsimp only [eInc0']
          rw [Equiv.symm_trans_apply, Equiv.symm_symm]
          rfl
        simp only [Function.comp_apply, hinc, restrictAt, e_pair, e_g,
          Equiv.arrowProdEquivProdArrow_symm_apply, Equiv.arrowCongr_apply,
          Equiv.refl_apply, Equiv.symm_apply_apply, Bool.false_eq_true, ↓reduceIte]
      dsimp only
      rw [hv0]
      refine congrArg (gpVec (starPiece I a ha1) X_I s t g * ·) ?_
      rw [← eI.prod_comp]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hsum_ab : bL (eI r) + bR (eI r) = a := by dsimp [bL, bR]; omega
      simp only [graphWireMat, x_on, ↓reduceIte, hsum_ab, e_pair, e_g,
        Equiv.arrowProdEquivProdArrow_symm_apply, Equiv.arrowCongr_apply]
      congr 1
      simp [mulVec, dotProduct, freeEndVec]
    · intro h₂ _ hh₂
      have hex : ∃ r : Fin d, h₂ r ≠ freeHist s := by
        by_contra hall; push Not at hall; exact hh₂ (funext hall)
      obtain ⟨r₀, hr₀⟩ := hex
      have hprod0 : (∏ v : Fin (d + 1), gpVec (V_c v) (X_c v) s t
          (restrictAt (starCapSrc d) (starCapDst d) (e_pair.symm (e_g g, h₂)) v)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ r₀.succ) ?_
        have h1 := @gpVec_freeCapPiece (Inc (starCapSrc d) (starCapDst d) r₀.succ) _ _
          (starCapIncSuccUnique d r₀) s t
          (restrictAt (starCapSrc d) (starCapDst d) (e_pair.symm (e_g g, h₂)) r₀.succ)
        change gpVec (freeCapPiece (Inc (starCapSrc d) (starCapDst d) r₀.succ)) 1 s t _ = 0
        rw [h1]
        have hdef : restrictAt (starCapSrc d) (starCapDst d)
            (e_pair.symm (e_g g, h₂)) r₀.succ (starCapIncSuccUnique d r₀).default = h₂ r₀ := rfl
        rw [hdef]; simp [freeEndVec, hr₀]
      rw [hprod0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · unfold contractNet evalTensor
    let e_pair : (Fin d → HistIdx (2 * s) × HistIdx (2 * s)) ≃
        ((Fin d → HistIdx (2 * s)) × (Fin d → HistIdx (2 * s))) :=
      Equiv.arrowProdEquivProdArrow _ _ _
    rw [← e_pair.symm.sum_comp, Fintype.sum_prod_type]
    let e_g : (I → HistIdx (2 * s)) ≃ (Fin d → HistIdx (2 * s)) :=
      Equiv.arrowCongr eI (Equiv.refl (HistIdx (2 * s)))
    rw [← e_g.sum_comp]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_eq_single (fun _ : Fin d => freeHist (2 * s))]
    · rw [Fin.prod_univ_succ]
      have hcap : ∏ r : Fin d, gpVec2 (V_c r.succ) (X_c r.succ) s t
          (restrictAt (starCapSrc d) (starCapDst d) (e_pair.symm (e_g g, fun _ => freeHist (2 * s))) r.succ) = 1 := by
        refine Finset.prod_eq_one fun r _ => ?_
        have h1 := @gpVec2_freeCapPiece (Inc (starCapSrc d) (starCapDst d) r.succ) _ _
          (starCapIncSuccUnique d r) s t
          (restrictAt (starCapSrc d) (starCapDst d) (e_pair.symm (e_g g, fun _ => freeHist (2 * s))) r.succ)
        change gpVec2 (freeCapPiece (Inc (starCapSrc d) (starCapDst d) r.succ)) 1 s t _ = 1
        rw [h1]
        have hdef : restrictAt (starCapSrc d) (starCapDst d)
            (e_pair.symm (e_g g, fun _ => freeHist (2 * s))) r.succ (starCapIncSuccUnique d r).default = freeHist (2 * s) := rfl
        rw [hdef]; simp [freeEndVec]
      rw [hcap, mul_one]
      have hv0 : gpVec2 (V_c 0) (X_c 0) s t
          (restrictAt (starCapSrc d) (starCapDst d) (e_pair.symm (e_g g, fun _ => freeHist (2 * s))) 0) =
          gpVec2 (starPiece I a ha1) X_I s t g := by
        change gpVec2 (starPiece (Inc (starCapSrc d) (starCapDst d) 0) a ha1) X0 s t _ = _
        have hre := (gpVec_starPiece_reindex eInc0' a ha1 X_I s t
          (fun _ => freeHist s)
          (restrictAt (starCapSrc d) (starCapDst d) (e_pair.symm (e_g g, fun _ => freeHist (2 * s))) 0)).2
        rw [hre]
        congr 1; funext r
        have hinc : eInc0'.symm r = ⟨(eI r, false), rfl⟩ := by
          dsimp only [eInc0']
          rw [Equiv.symm_trans_apply, Equiv.symm_symm]
          rfl
        simp only [Function.comp_apply, hinc, restrictAt, e_pair, e_g,
          Equiv.arrowProdEquivProdArrow_symm_apply, Equiv.arrowCongr_apply,
          Equiv.refl_apply, Equiv.symm_apply_apply, Bool.false_eq_true, ↓reduceIte]
      dsimp only
      rw [hv0]
      refine congrArg (gpVec2 (starPiece I a ha1) X_I s t g * ·) ?_
      rw [← eI.prod_comp]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hsum_ab : bL (eI r) + bR (eI r) = a := by dsimp [bL, bR]; omega
      simp only [graphWireMat, x_on, ↓reduceIte, hsum_ab, e_pair, e_g,
        Equiv.arrowProdEquivProdArrow_symm_apply, Equiv.arrowCongr_apply]
      congr 1
      simp [mulVec, dotProduct, freeEndVec]
    · intro h₂ _ hh₂
      have hex : ∃ r : Fin d, h₂ r ≠ freeHist (2 * s) := by
        by_contra hall; push Not at hall; exact hh₂ (funext hall)
      obtain ⟨r₀, hr₀⟩ := hex
      have hprod0 : (∏ v : Fin (d + 1), gpVec2 (V_c v) (X_c v) s t
          (restrictAt (starCapSrc d) (starCapDst d) (e_pair.symm (e_g g, h₂)) v)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ r₀.succ) ?_
        have h1 := @gpVec2_freeCapPiece (Inc (starCapSrc d) (starCapDst d) r₀.succ) _ _
          (starCapIncSuccUnique d r₀) s t
          (restrictAt (starCapSrc d) (starCapDst d) (e_pair.symm (e_g g, h₂)) r₀.succ)
        change gpVec2 (freeCapPiece (Inc (starCapSrc d) (starCapDst d) r₀.succ)) 1 s t _ = 0
        rw [h1]
        have hdef : restrictAt (starCapSrc d) (starCapDst d)
            (e_pair.symm (e_g g, h₂)) r₀.succ (starCapIncSuccUnique d r₀).default = h₂ r₀ := rfl
        rw [hdef]; simp [freeEndVec, hr₀]
      rw [hprod0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

set_option backward.isDefEq.respectTransparency false in
/-- Part 2 of star-cap equivalence: reindexing the local Pauli observable. -/
private lemma starCap_X_reindex {h : BaseTraceHyp} (S : StarUnitaryData h)
    {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (eI : I ≃ Fin (CenterKind.qubit d hd1 hd3).deg) (a : ℕ) (ha : S.a_star0 ≤ a) (γ : Fin 4) :
    let c := CenterKind.qubit d hd1 hd3
    let L2 : Fin c.deg → ℕ := fun _ => 2 * a
    let ec := starCutEquiv c L2 a (fun _ => by dsimp [L2]; omega)
    let U_w : Matrix (WireTrotter.StarIdx I a) (WireTrotter.StarIdx I a) ℂ :=
      Matrix.reindex (wireStarEquiv hd1 hd3 eI a).symm (wireStarEquiv hd1 hd3 eI a).symm
        (S.U_std d hd1 hd3 a ha)
    let U2 : Matrix (StarJoining.StarIdx c L2) (StarJoining.StarIdx c L2) ℂ :=
      Matrix.reindex ec.symm ec.symm
        (S.U_std d hd1 hd3 a ha ⊗ₖ (1 : Matrix (StarTailIdx c L2 a) (StarTailIdx c L2 a) ℂ))
    let X2 : Matrix (StarJoining.StarIdx c L2) (StarJoining.StarIdx c L2) ℂ :=
      U2ᴴ * (pauli1 γ ⊗ₖ (1 : Matrix (StarNode c L2 → CellIdx) (StarNode c L2 → CellIdx) ℂ)) * U2
    let eInc0' : Inc (starCapSrc d) (starCapDst d) 0 ≃ I := (starCapInc0Equiv d).trans eI.symm
    let e_s0 : WireTrotter.StarIdx (Inc (starCapSrc d) (starCapDst d) 0) a ≃ WireTrotter.StarIdx I a :=
      Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.arrowCongr eInc0' (Equiv.refl (ChainIdx a)))
    let X0 := Matrix.reindex e_s0.symm e_s0.symm (localStarPauli U_w γ)
    let X_c := starCapOp X0
    let bL : Fin d → ℕ := fun _ => a / 2
    let bR : Fin d → ℕ := fun _ => a - a / 2
    let e_cap := starCapEquiv hd1 hd3 a
    Matrix.reindex e_cap e_cap
      (piKronDep X_c ⊗ₖ (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) = X2 := by
  intro c L2 ec U_w U2 X2 eInc0' e_s0 X0 X_c bL bR e_cap
  let eInc0_f' := starCapInc0Equiv d
  have hX0_eq : X0 = Matrix.reindex (wireStarEquiv hd1 hd3 eInc0_f' a).symm
      (wireStarEquiv hd1 hd3 eInc0_f' a).symm
      ((S.U_std d hd1 hd3 a ha)ᴴ *
        (pauli1 γ ⊗ₖ (1 : Matrix (StarNode c (fun _ => a) → CellIdx) _ ℂ)) *
        S.U_std d hd1 hd3 a ha) := by
    have hcomp : e_s0.trans (wireStarEquiv hd1 hd3 eI a) = wireStarEquiv hd1 hd3 eInc0_f' a := by
      apply Equiv.ext; rintro ⟨q, g⟩
      refine Prod.ext rfl (funext fun ⟨r, j⟩ => ?_)
      have hinc : eInc0'.symm (eI.symm r) = eInc0_f'.symm r := by
        apply eInc0'.injective
        rw [Equiv.apply_symm_apply]
        change eI.symm (starCapInc0Equiv d ((starCapInc0Equiv d).symm r)) = eI.symm r
        rw [Equiv.apply_symm_apply]
      change g (eInc0'.symm (eI.symm r)) j = g (eInc0_f'.symm r) j
      rw [hinc]
    have hU_re : U_w = Matrix.reindex (wireStarEquiv hd1 hd3 eI a).symm
        (wireStarEquiv hd1 hd3 eI a).symm (S.U_std d hd1 hd3 a ha) := rfl
    have hP_re : starCenterPauli I a γ =
        Matrix.reindex (wireStarEquiv hd1 hd3 eI a).symm (wireStarEquiv hd1 hd3 eI a).symm
          (pauli1 γ ⊗ₖ (1 : Matrix (StarNode c (fun _ => a) → CellIdx) _ ℂ)) := by
      rw [← wireStarEquiv_starCenterPauli hd1 hd3 eI a γ]
      ext x y; simp
    dsimp only [X0, localStarPauli]
    rw [hU_re, hP_re, ← reindex_conjTranspose_eq, ← reindex_mul_eq, ← reindex_mul_eq]
    have htr : ∀ M : Matrix (StarJoining.StarIdx c (fun _ => a)) _ ℂ,
        Matrix.reindex e_s0.symm e_s0.symm
          (Matrix.reindex (wireStarEquiv hd1 hd3 eI a).symm (wireStarEquiv hd1 hd3 eI a).symm M) =
        Matrix.reindex (wireStarEquiv hd1 hd3 eInc0_f' a).symm (wireStarEquiv hd1 hd3 eInc0_f' a).symm M := fun M => by
      ext x y
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      have hx : wireStarEquiv hd1 hd3 eI a (e_s0 x) = wireStarEquiv hd1 hd3 eInc0_f' a x :=
        congrArg (fun f => f x) hcomp
      have hy : wireStarEquiv hd1 hd3 eI a (e_s0 y) = wireStarEquiv hd1 hd3 eInc0_f' a y :=
        congrArg (fun f => f y) hcomp
      rw [hx, hy]
    exact htr _
  have hX2_eq : X2 = Matrix.reindex ec.symm ec.symm
      (((S.U_std d hd1 hd3 a ha)ᴴ *
          (pauli1 γ ⊗ₖ (1 : Matrix (StarNode c (fun _ => a) → CellIdx) _ ℂ)) *
          S.U_std d hd1 hd3 a ha) ⊗ₖ
        (1 : Matrix (StarTailIdx c L2 a) (StarTailIdx c L2 a) ℂ)) := by
    dsimp only [X2, U2]
    have hP2_re : pauli1 γ ⊗ₖ (1 : Matrix (StarNode c L2 → CellIdx) (StarNode c L2 → CellIdx) ℂ) =
        Matrix.reindex ec.symm ec.symm
          ((pauli1 γ ⊗ₖ (1 : Matrix (StarNode c (fun _ => a) → CellIdx) _ ℂ)) ⊗ₖ
            (1 : Matrix (StarTailIdx c L2 a) (StarTailIdx c L2 a) ℂ)) := by
      ext ⟨q₁, g₁⟩ ⟨q₂, g₂⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      have hiff : g₁ = g₂ ↔ (ec (q₁, g₁)).1.2 = (ec (q₂, g₂)).1.2 ∧ (ec (q₁, g₁)).2 = (ec (q₂, g₂)).2 := by
        constructor
        · intro h; subst h; exact ⟨rfl, rfl⟩
        · rintro ⟨h1, h2⟩
          funext ⟨r, j⟩
          by_cases hj : j.val < a
          · exact congrFun h1 ⟨r, ⟨j.val, hj⟩⟩
          · have hjlt := j.isLt
            have h2' := congrFun (congrFun h2 r) ⟨j.val - a, by dsimp [L2] at hjlt ⊢; omega⟩
            have hj_eq : (⟨a + (j.val - a), by dsimp [L2] at hjlt ⊢; omega⟩ : Fin (L2 r)) = j :=
              Fin.ext (by dsimp; omega)
            simpa [ec, starCutEquiv, hj_eq] using h2'
      by_cases hg : g₁ = g₂
      · have hq1 : (ec (q₁, g₁)).1.1 = q₁ := rfl
        have hq2 : (ec (q₂, g₂)).1.1 = q₂ := rfl
        rw [ite_eq_left hg, ite_eq_left (hiff.mp hg).1, ite_eq_left (hiff.mp hg).2,
          hq1, hq2, mul_one, mul_one]
      · rw [ite_eq_right hg]
        by_cases h1 : (ec (q₁, g₁)).1.2 = (ec (q₂, g₂)).1.2
        · rw [ite_eq_left h1, ite_eq_right (fun h2 => hg (hiff.mpr ⟨h1, h2⟩))]; ring
        · rw [ite_eq_right h1]; ring
    rw [hP2_re, ← reindex_conjTranspose_eq, Matrix.conjTranspose_kronecker, conjTranspose_one,
      ← reindex_mul_eq, ← reindex_mul_eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  rw [hX2_eq]
  ext ⟨q₁, g₁⟩ ⟨q₂, g₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.kroneckerMap_apply, Matrix.one_apply, piKronDep, Matrix.of_apply, Fin.prod_univ_succ]
  have hprod1 : ∏ r : Fin d, (X_c r.succ) ((e_cap.symm (q₁, g₁)).1 r.succ) ((e_cap.symm (q₂, g₂)).1 r.succ) = 1 :=
    Finset.prod_eq_one fun r _ => by
      change (1 : Matrix Unit Unit ℂ) () () = 1; simp
  rw [hprod1, mul_one]
  have h0_eq : X_c 0 ((e_cap.symm (q₁, g₁)).1 0) ((e_cap.symm (q₂, g₂)).1 0) =
      ((S.U_std d hd1 hd3 a ha)ᴴ *
        (pauli1 γ ⊗ₖ (1 : Matrix (StarNode c (fun _ => a) → CellIdx) (StarNode c (fun _ => a) → CellIdx) ℂ)) *
        S.U_std d hd1 hd3 a ha) (ec (q₁, g₁)).1 (ec (q₂, g₂)).1 := by
    change X0 _ _ = _
    rw [hX0_eq]
    simp only [Matrix.reindex_apply]
    rfl
  rw [h0_eq]
  have htail_iff : (e_cap.symm (q₁, g₁)).2 = (e_cap.symm (q₂, g₂)).2 ↔ (ec (q₁, g₁)).2 = (ec (q₂, g₂)).2 := by
    constructor
    · intro h
      funext r k
      by_cases hk : k.val < bL r
      · exact congrFun (congrArg Prod.fst (congrFun h r)) ⟨k.val, hk⟩
      · have hklt := k.isLt
        have h2 := congrFun (congrArg Prod.snd (congrFun h r)) ⟨k.val - bL r, by dsimp [L2, bL, bR] at hklt hk ⊢; omega⟩
        have hk_eq : a + a / 2 + (k.val - bL r) = a + k.val := by dsimp [bL] at hk ⊢; omega
        simpa only [e_cap, starCapEquiv, ec, starCutEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, hk_eq] using h2
    · intro h
      funext r
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · have hilt := i.isLt
        exact congrFun (congrFun h r) ⟨i.val, by dsimp [L2, bL] at hilt ⊢; omega⟩
      · have hilt := i.isLt
        have h2 := congrFun (congrFun h r) ⟨bL r + i.val, by dsimp [L2, bL, bR] at hilt ⊢; omega⟩
        have hk_eq : a + (bL r + i.val) = a + a / 2 + i.val := by dsimp [bL]; omega
        simpa only [e_cap, starCapEquiv, ec, starCutEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, hk_eq] using h2
  by_cases ht_eq : (ec (q₁, g₁)).2 = (ec (q₂, g₂)).2
  · rw [ite_eq_left (htail_iff.mpr ht_eq), ite_eq_left ht_eq]
  · rw [ite_eq_right (fun h => ht_eq (htail_iff.mp h)), ite_eq_right ht_eq]

/-- Helper: multiplication of two `piOpAt` operators at the same site. -/
private lemma piOpAt_mul_self_same {n : ℕ} {κ : Fin n → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (v : Fin n) (A B : Matrix (κ v) (κ v) ℂ) :
    piOpAt v A * piOpAt v B = piOpAt v (A * B) := by
  ext u w
  simp only [Matrix.mul_apply, piOpAt, Matrix.of_apply]
  by_cases hall : ∀ j, j ≠ v → u j = w j
  · rw [ite_eq_left hall]
    let f : κ v → (∀ j, κ j) := fun x => Function.update u v x
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun x _ y _ hxy => by simpa [f] using congrFun hxy v)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h1 : ∀ j, j ≠ v → u j = f x j := fun j hj => by simp [f, Function.update_of_ne hj]
      have h2 : ∀ j, j ≠ v → f x j = w j := fun j hj => by rw [← h1 j hj]; exact hall j hj
      rw [ite_eq_left h1, ite_eq_left h2]; simp [f]
    · intro z _ hz
      by_cases h1 : ∀ j, j ≠ v → u j = z j
      · exfalso; apply hz; rw [Finset.mem_image]
        refine ⟨z v, Finset.mem_univ _, funext fun j => ?_⟩
        by_cases hj : j = v
        · subst hj; simp [f]
        · simp [f, Function.update_of_ne hj, h1 j hj]
      · rw [ite_eq_right h1, zero_mul]
  · rw [ite_eq_right hall]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ j, j ≠ v → u j = z j
    · have h2 : ¬ ∀ j, j ≠ v → z j = w j := fun h2 => hall fun j hj => (h1 j hj).trans (h2 j hj)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- Helper 3a: reindexing a single-cell stub operator under `starCapEquiv`. -/
private lemma starCap_re_cell_stub {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (a : ℕ)
    (r : Fin d) (j : Fin a) (A : Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix CellIdx CellIdx ℂ) :
    let bL : Fin d → ℕ := fun _ => a / 2
    let bR : Fin d → ℕ := fun _ => a - a / 2
    Matrix.reindex (starCapEquiv hd1 hd3 a) (starCapEquiv hd1 hd3 a)
      (piOpAt (κ := starCapIdx d a) 0
        (A ⊗ₖ genPiOpAt (κ := fun _ : Inc (starCapSrc d) (starCapDst d) 0 => ChainIdx a)
          ⟨(r, false), rfl⟩ (cellOpAt a j M)) ⊗ₖ
        (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) =
    A ⊗ₖ nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
      ⟨r, ⟨j.val, by dsimp only; omega⟩⟩ M := by
  intro bL bR
  ext ⟨q₁, g₁⟩ ⟨q₂, g₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    piOpAt, genPiOpAt, cellOpAt, nodeOpAt, Matrix.of_apply, Matrix.one_apply]
  have hpi_v : ∀ v : Fin (d + 1), v ≠ 0 →
      ((starCapEquiv hd1 hd3 a).symm (q₁, g₁)).1 v = ((starCapEquiv hd1 hd3 a).symm (q₂, g₂)).1 v := fun v hv =>
    Fin.cases (fun h => absurd rfl h) (fun _ _ => rfl) v hv
  rw [ite_eq_left hpi_v]
  have h0_1 : ((starCapEquiv hd1 hd3 a).symm (q₁, g₁)).1 0 =
      (q₁, fun p i => g₁ ⟨p.1.1, ⟨i.val, by dsimp only; omega⟩⟩) := rfl
  have h0_2 : ((starCapEquiv hd1 hd3 a).symm (q₂, g₂)).1 0 =
      (q₂, fun p i => g₂ ⟨p.1.1, ⟨i.val, by dsimp only; omega⟩⟩) := rfl
  rw [h0_1, h0_2]
  dsimp only [Matrix.kroneckerMap_apply, Matrix.of_apply]
  have hiff : ((∀ p : Inc (starCapSrc d) (starCapDst d) 0, p ≠ ⟨(r, false), rfl⟩ →
          (fun i : Fin a => g₁ ⟨p.1.1, ⟨i.val, by dsimp only; omega⟩⟩) =
          (fun i : Fin a => g₂ ⟨p.1.1, ⟨i.val, by dsimp only; omega⟩⟩)) ∧
        (∀ i : Fin a, i ≠ j → g₁ ⟨r, ⟨i.val, by dsimp only; omega⟩⟩ = g₂ ⟨r, ⟨i.val, by dsimp only; omega⟩⟩) ∧
        ((starCapEquiv hd1 hd3 a).symm (q₁, g₁)).2 = ((starCapEquiv hd1 hd3 a).symm (q₂, g₂)).2) ↔
      (∀ x : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a),
        x ≠ ⟨r, ⟨j.val, by dsimp only; omega⟩⟩ → g₁ x = g₂ x) := by
    constructor
    · rintro ⟨h1, h2, h3⟩ ⟨r', k⟩ hne
      by_cases hk : k.val < a
      · by_cases hr' : r' = r
        · have hki : (⟨k.val, hk⟩ : Fin a) ≠ j := fun heq => hne (by
            have hval : k.val = j.val := congrArg Fin.val heq
            exact Sigma.ext hr' (heq_of_eq (Fin.ext hval)))
          have h2k := h2 ⟨k.val, hk⟩ hki
          have hsig : (⟨r', k⟩ : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) =
              ⟨r, ⟨k.val, by dsimp only; omega⟩⟩ :=
            Sigma.ext hr' (heq_of_eq (Fin.ext rfl))
          rw [hsig]; exact h2k
        · have hp_ne : (⟨(r', false), rfl⟩ : Inc (starCapSrc d) (starCapDst d) 0) ≠ ⟨(r, false), rfl⟩ :=
            fun h => hr' (congrArg (fun p : Inc (starCapSrc d) (starCapDst d) 0 => p.1.1) h)
          exact congrFun (h1 ⟨(r', false), rfl⟩ hp_ne) ⟨k.val, hk⟩
      · by_cases hk2 : k.val < a + bL r'
        · have hklt := k.isLt
          have hb := congrFun (congrArg Prod.fst (congrFun h3 r'))
            ⟨k.val - a, by dsimp [bL] at hklt hk2 ⊢; omega⟩
          have hk_eq : (⟨a + (k.val - a), by dsimp [bL] at hklt hk2 ⊢; omega⟩ : Fin (2 * a)) = k :=
            Fin.ext (by dsimp; omega)
          simpa only [starCapEquiv, Equiv.coe_fn_symm_mk, hk_eq] using hb
        · have hklt := k.isLt
          have hb := congrFun (congrArg Prod.snd (congrFun h3 r'))
            ⟨k.val - (a + bL r'), by dsimp [bL, bR] at hklt hk2 ⊢; omega⟩
          have hk_eq : (⟨a + a / 2 + (k.val - (a + bL r')), by dsimp [bL, bR] at hklt hk2 ⊢; omega⟩ : Fin (2 * a)) = k :=
            Fin.ext (by dsimp [bL] at hk2 ⊢; omega)
          simpa only [starCapEquiv, Equiv.coe_fn_symm_mk, hk_eq] using hb
    · intro hall
      refine ⟨fun p hp => funext fun i => hall ⟨p.1.1, ⟨i.val, by dsimp only; omega⟩⟩ fun heq => hp (by
          have hr' : p.1.1 = r := congrArg Sigma.fst heq
          rcases p with ⟨⟨r'', b''⟩, hp''⟩
          cases b''
          · dsimp at hr'; subst hr'; rfl
          · exfalso; exact Fin.succ_ne_zero r'' hp''),
        fun i hi => hall ⟨r, ⟨i.val, by dsimp only; omega⟩⟩ fun heq => hi (Fin.ext (by
          have := congrArg (fun x : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a) => x.2.val) heq
          exact this)),
        funext fun r' => Prod.ext
          (funext fun i => hall ⟨r', ⟨a + i.val, by have hi := i.isLt; dsimp [bL] at hi ⊢; omega⟩⟩ fun heq => by
            have hval := congrArg (fun x : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a) => x.2.val) heq
            dsimp at hval; omega)
          (funext fun i => hall ⟨r', ⟨a + a / 2 + i.val, by have hi := i.isLt; dsimp [bR] at hi ⊢; omega⟩⟩ fun heq => by
            have hval := congrArg (fun x : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a) => x.2.val) heq
            dsimp at hval; omega)⟩
  by_cases hc : ∀ x : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a),
      x ≠ ⟨r, ⟨j.val, by dsimp only; omega⟩⟩ → g₁ x = g₂ x
  · obtain ⟨h1, h2, h3⟩ := hiff.mpr hc
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left hc]; ring
  · rw [ite_eq_right hc, mul_zero]
    by_cases h1 : ∀ p : Inc (starCapSrc d) (starCapDst d) 0, p ≠ ⟨(r, false), rfl⟩ →
          (fun i : Fin a => g₁ ⟨p.1.1, ⟨i.val, by dsimp only; omega⟩⟩) =
          (fun i : Fin a => g₂ ⟨p.1.1, ⟨i.val, by dsimp only; omega⟩⟩)
    · by_cases h2 : ∀ i : Fin a, i ≠ j →
          g₁ ⟨r, ⟨i.val, by dsimp only; omega⟩⟩ = g₂ ⟨r, ⟨i.val, by dsimp only; omega⟩⟩
      · have h3 : ((starCapEquiv hd1 hd3 a).symm (q₁, g₁)).2 ≠ ((starCapEquiv hd1 hd3 a).symm (q₂, g₂)).2 :=
          fun h3 => hc (hiff.mp ⟨h1, h2, h3⟩)
        rw [ite_eq_right h3, mul_zero]
      · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, zero_mul]
    · rw [ite_eq_right h1, mul_zero, zero_mul]

/-- Helper 3b: reindexing a single-cell left-bridge operator under `starCapEquiv`. -/
private lemma starCap_re_cell_bL {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (a : ℕ)
    (r : Fin d) (j : Fin (a / 2)) (M : Matrix CellIdx CellIdx ℂ) :
    let bL : Fin d → ℕ := fun _ => a / 2
    let bR : Fin d → ℕ := fun _ => a - a / 2
    Matrix.reindex (starCapEquiv hd1 hd3 a) (starCapEquiv hd1 hd3 a)
      ((1 : Matrix (∀ v : Fin (d + 1), starCapIdx d a v) _ ℂ) ⊗ₖ
        piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r
          (cellOpAt (bL r) j M ⊗ₖ (1 : Matrix (ChainIdx (bR r)) (ChainIdx (bR r)) ℂ))) =
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
      nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
        ⟨r, ⟨a + j.val, by have hj := j.isLt; dsimp [bL] at hj ⊢; omega⟩⟩ M := by
  intro bL bR
  ext ⟨q₁, g₁⟩ ⟨q₂, g₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    piOpAt, cellOpAt, nodeOpAt, Matrix.of_apply, Matrix.one_apply]
  have hbL_1 : (((starCapEquiv hd1 hd3 a).symm (q₁, g₁)).2 r).1 =
      fun i => g₁ ⟨r, ⟨a + i.val, by have hi := i.isLt; dsimp [bL] at hi ⊢; omega⟩⟩ := rfl
  have hbL_2 : (((starCapEquiv hd1 hd3 a).symm (q₂, g₂)).2 r).1 =
      fun i => g₂ ⟨r, ⟨a + i.val, by have hi := i.isLt; dsimp [bL] at hi ⊢; omega⟩⟩ := rfl
  rw [hbL_1, hbL_2]
  dsimp only
  have hiff : (((starCapEquiv hd1 hd3 a).symm (q₁, g₁)).1 = ((starCapEquiv hd1 hd3 a).symm (q₂, g₂)).1 ∧
        (∀ r' : Fin d, r' ≠ r → ((starCapEquiv hd1 hd3 a).symm (q₁, g₁)).2 r' =
          ((starCapEquiv hd1 hd3 a).symm (q₂, g₂)).2 r') ∧
        (∀ i : Fin (bL r), i ≠ j → g₁ ⟨r, ⟨a + i.val, by have hi := i.isLt; dsimp [bL] at hi ⊢; omega⟩⟩ =
          g₂ ⟨r, ⟨a + i.val, by have hi := i.isLt; dsimp [bL] at hi ⊢; omega⟩⟩) ∧
        (((starCapEquiv hd1 hd3 a).symm (q₁, g₁)).2 r).2 = (((starCapEquiv hd1 hd3 a).symm (q₂, g₂)).2 r).2) ↔
      (q₁ = q₂ ∧ ∀ x : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a),
        x ≠ ⟨r, ⟨a + j.val, by have hj := j.isLt; dsimp [bL] at hj ⊢; omega⟩⟩ → g₁ x = g₂ x) := by
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have hv0 := congrFun h1 0
      have hq : q₁ = q₂ := congrArg Prod.fst hv0
      refine ⟨hq, fun ⟨r', k⟩ hne => ?_⟩
      by_cases hk : k.val < a
      · exact congrFun (congrFun (congrArg Prod.snd hv0) ⟨(r', false), rfl⟩) ⟨k.val, hk⟩
      · by_cases hr' : r' = r
        · by_cases hk2 : k.val < a + bL r
          · have hki : (⟨k.val - a, by dsimp [bL] at hk2 ⊢; omega⟩ : Fin (bL r)) ≠ j := fun heq => hne (by
              have hval := congrArg Fin.val heq
              exact Sigma.ext hr' (heq_of_eq (Fin.ext (by dsimp at hval ⊢; omega))))
            have h := h3 ⟨k.val - a, by dsimp [bL] at hk2 ⊢; omega⟩ hki
            have hsig : (⟨r', k⟩ : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) =
                ⟨r, ⟨a + (k.val - a), by dsimp [bL] at hk2 ⊢; omega⟩⟩ :=
              Sigma.ext hr' (heq_of_eq (Fin.ext (by dsimp; omega)))
            rw [hsig]; exact h
          · have hklt := k.isLt
            have hb := congrFun h4 ⟨k.val - (a + bL r), by dsimp [bL, bR] at hklt hk2 ⊢; omega⟩
            have hsig : (⟨r', k⟩ : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) =
                ⟨r, ⟨a + a / 2 + (k.val - (a + bL r)), by dsimp [bL, bR] at hklt hk2 ⊢; omega⟩⟩ :=
              Sigma.ext hr' (heq_of_eq (Fin.ext (by dsimp [bL] at hk2 ⊢; omega)))
            rw [hsig]; simpa only [starCapEquiv, Equiv.coe_fn_symm_mk] using hb
        · by_cases hk2 : k.val < a + bL r'
          · have hklt := k.isLt
            have hb := congrFun (congrArg Prod.fst (h2 r' hr'))
              ⟨k.val - a, by dsimp [bL] at hklt hk2 ⊢; omega⟩
            have hk_eq : (⟨a + (k.val - a), by dsimp [bL] at hklt hk2 ⊢; omega⟩ : Fin (2 * a)) = k :=
              Fin.ext (by dsimp; omega)
            simpa only [starCapEquiv, Equiv.coe_fn_symm_mk, hk_eq] using hb
          · have hklt := k.isLt
            have hb := congrFun (congrArg Prod.snd (h2 r' hr'))
              ⟨k.val - (a + bL r'), by dsimp [bL, bR] at hklt hk2 ⊢; omega⟩
            have hk_eq : (⟨a + a / 2 + (k.val - (a + bL r')), by dsimp [bL, bR] at hklt hk2 ⊢; omega⟩ : Fin (2 * a)) = k :=
              Fin.ext (by dsimp [bL] at hk2 ⊢; omega)
            simpa only [starCapEquiv, Equiv.coe_fn_symm_mk, hk_eq] using hb
    · rintro ⟨hq, hall⟩
      refine ⟨funext fun v => Fin.cases (Prod.ext hq (funext fun p => funext fun i =>
          hall ⟨p.1.1, ⟨i.val, by dsimp only; omega⟩⟩ fun heq => by
            have hval := congrArg (fun x : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a) => x.2.val) heq
            dsimp at hval; omega))
          (fun _ => rfl) v,
        fun r' hr' => Prod.ext
          (funext fun i => hall ⟨r', ⟨a + i.val, by have hi := i.isLt; dsimp [bL] at hi ⊢; omega⟩⟩ fun heq =>
            hr' (congrArg Sigma.fst heq))
          (funext fun i => hall ⟨r', ⟨a + a / 2 + i.val, by have hi := i.isLt; dsimp [bR] at hi ⊢; omega⟩⟩ fun heq =>
            hr' (congrArg Sigma.fst heq)),
        fun i hi => hall ⟨r, ⟨a + i.val, by have hi' := i.isLt; dsimp [bL] at hi' ⊢; omega⟩⟩ fun heq => hi (Fin.ext (by
          have hval := congrArg (fun x : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a) => x.2.val) heq
          dsimp at hval; omega)),
        funext fun i => hall ⟨r, ⟨a + a / 2 + i.val, by have hi := i.isLt; dsimp [bR] at hi ⊢; omega⟩⟩ fun heq => by
          have hval := congrArg (fun x : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a) => x.2.val) heq
          have hj := j.isLt; dsimp [bL] at hj hval; omega⟩
  by_cases hc : q₁ = q₂ ∧ ∀ x : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a),
      x ≠ ⟨r, ⟨a + j.val, by have hj := j.isLt; dsimp [bL] at hj ⊢; omega⟩⟩ → g₁ x = g₂ x
  · obtain ⟨h1, h2, h3, h4⟩ := hiff.mpr hc
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4,
      ite_eq_left hc.1, ite_eq_left hc.2]; ring
  · have hrhs0 : (if q₁ = q₂ then (1 : ℂ) else 0) *
        (if ∀ x : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a),
            x ≠ ⟨r, ⟨a + j.val, by have hj := j.isLt; dsimp [bL] at hj ⊢; omega⟩⟩ → g₁ x = g₂ x
         then M (g₁ ⟨r, ⟨a + j.val, by have hj := j.isLt; dsimp [bL] at hj ⊢; omega⟩⟩)
                (g₂ ⟨r, ⟨a + j.val, by have hj := j.isLt; dsimp [bL] at hj ⊢; omega⟩⟩)
         else 0) = 0 := by
      by_cases hq : q₁ = q₂
      · rw [ite_eq_right (fun h => hc ⟨hq, h⟩), mul_zero]
      · rw [ite_eq_right hq, zero_mul]
    rw [hrhs0]
    by_cases h1 : ((starCapEquiv hd1 hd3 a).symm (q₁, g₁)).1 = ((starCapEquiv hd1 hd3 a).symm (q₂, g₂)).1
    · by_cases h2 : ∀ r' : Fin d, r' ≠ r →
          ((starCapEquiv hd1 hd3 a).symm (q₁, g₁)).2 r' = ((starCapEquiv hd1 hd3 a).symm (q₂, g₂)).2 r'
      · by_cases h3 : ∀ i : Fin (bL r), i ≠ j →
            g₁ ⟨r, ⟨a + i.val, by have hi := i.isLt; dsimp [bL] at hi ⊢; omega⟩⟩ =
            g₂ ⟨r, ⟨a + i.val, by have hi := i.isLt; dsimp [bL] at hi ⊢; omega⟩⟩
        · have h4 : (((starCapEquiv hd1 hd3 a).symm (q₁, g₁)).2 r).2 ≠
              (((starCapEquiv hd1 hd3 a).symm (q₂, g₂)).2 r).2 :=
            fun h4 => hc (hiff.mp ⟨h1, h2, h3, h4⟩)
          rw [ite_eq_left h2, ite_eq_right h4, mul_zero, mul_zero]
        · rw [ite_eq_left h2, ite_eq_right h3, zero_mul, mul_zero]
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- Helper 3c: reindexing a single-cell right-bridge operator under `starCapEquiv`. -/
private lemma starCap_re_cell_bR {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (a : ℕ)
    (r : Fin d) (j : Fin (a - a / 2)) (M : Matrix CellIdx CellIdx ℂ) :
    let bL : Fin d → ℕ := fun _ => a / 2
    let bR : Fin d → ℕ := fun _ => a - a / 2
    Matrix.reindex (starCapEquiv hd1 hd3 a) (starCapEquiv hd1 hd3 a)
      ((1 : Matrix (∀ v : Fin (d + 1), starCapIdx d a v) _ ℂ) ⊗ₖ
        piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r
          ((1 : Matrix (ChainIdx (bL r)) (ChainIdx (bL r)) ℂ) ⊗ₖ cellOpAt (bR r) j M)) =
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
      nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
        ⟨r, ⟨a + bL r + j.val, by have hj := j.isLt; dsimp [bL, bR] at hj ⊢; omega⟩⟩ M := by
  intro bL bR
  ext ⟨q₁, g₁⟩ ⟨q₂, g₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    piOpAt, cellOpAt, nodeOpAt, Matrix.of_apply, Matrix.one_apply]
  have hbR_1 : (((starCapEquiv hd1 hd3 a).symm (q₁, g₁)).2 r).2 =
      fun i => g₁ ⟨r, ⟨a + bL r + i.val, by have hi := i.isLt; dsimp [bL, bR] at hi ⊢; omega⟩⟩ := rfl
  have hbR_2 : (((starCapEquiv hd1 hd3 a).symm (q₂, g₂)).2 r).2 =
      fun i => g₂ ⟨r, ⟨a + bL r + i.val, by have hi := i.isLt; dsimp [bL, bR] at hi ⊢; omega⟩⟩ := rfl
  rw [hbR_1, hbR_2]
  dsimp only
  have hiff : (((starCapEquiv hd1 hd3 a).symm (q₁, g₁)).1 = ((starCapEquiv hd1 hd3 a).symm (q₂, g₂)).1 ∧
        (∀ r' : Fin d, r' ≠ r → ((starCapEquiv hd1 hd3 a).symm (q₁, g₁)).2 r' =
          ((starCapEquiv hd1 hd3 a).symm (q₂, g₂)).2 r') ∧
        (((starCapEquiv hd1 hd3 a).symm (q₁, g₁)).2 r).1 = (((starCapEquiv hd1 hd3 a).symm (q₂, g₂)).2 r).1 ∧
        (∀ i : Fin (bR r), i ≠ j → g₁ ⟨r, ⟨a + bL r + i.val, by have hi := i.isLt; dsimp [bL, bR] at hi ⊢; omega⟩⟩ =
          g₂ ⟨r, ⟨a + bL r + i.val, by have hi := i.isLt; dsimp [bL, bR] at hi ⊢; omega⟩⟩)) ↔
      (q₁ = q₂ ∧ ∀ x : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a),
        x ≠ ⟨r, ⟨a + bL r + j.val, by have hj := j.isLt; dsimp [bL, bR] at hj ⊢; omega⟩⟩ → g₁ x = g₂ x) := by
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have hv0 := congrFun h1 0
      have hq : q₁ = q₂ := congrArg Prod.fst hv0
      refine ⟨hq, fun ⟨r', k⟩ hne => ?_⟩
      by_cases hk : k.val < a
      · exact congrFun (congrFun (congrArg Prod.snd hv0) ⟨(r', false), rfl⟩) ⟨k.val, hk⟩
      · by_cases hr' : r' = r
        · by_cases hk2 : k.val < a + bL r
          · have hb := congrFun h3 ⟨k.val - a, by dsimp [bL] at hk2 ⊢; omega⟩
            have hsig : (⟨r', k⟩ : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) =
                ⟨r, ⟨a + (k.val - a), by dsimp [bL] at hk2 ⊢; omega⟩⟩ :=
              Sigma.ext hr' (heq_of_eq (Fin.ext (by dsimp; omega)))
            rw [hsig]; simpa only [starCapEquiv, Equiv.coe_fn_symm_mk] using hb
          · have hklt := k.isLt
            have hki : (⟨k.val - (a + bL r), by dsimp [bL, bR] at hklt hk2 ⊢; omega⟩ : Fin (bR r)) ≠ j := fun heq => hne (by
              have hval := congrArg Fin.val heq
              exact Sigma.ext hr' (heq_of_eq (Fin.ext (by dsimp at hval ⊢; omega))))
            have h := h4 ⟨k.val - (a + bL r), by dsimp [bL, bR] at hklt hk2 ⊢; omega⟩ hki
            have hsig : (⟨r', k⟩ : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) =
                ⟨r, ⟨a + bL r + (k.val - (a + bL r)), by dsimp [bL, bR] at hklt hk2 ⊢; omega⟩⟩ :=
              Sigma.ext hr' (heq_of_eq (Fin.ext (by dsimp; omega)))
            rw [hsig]; exact h
        · by_cases hk2 : k.val < a + bL r'
          · have hklt := k.isLt
            have hb := congrFun (congrArg Prod.fst (h2 r' hr'))
              ⟨k.val - a, by dsimp [bL] at hklt hk2 ⊢; omega⟩
            have hk_eq : (⟨a + (k.val - a), by dsimp [bL] at hklt hk2 ⊢; omega⟩ : Fin (2 * a)) = k :=
              Fin.ext (by dsimp; omega)
            simpa only [starCapEquiv, Equiv.coe_fn_symm_mk, hk_eq] using hb
          · have hklt := k.isLt
            have hb := congrFun (congrArg Prod.snd (h2 r' hr'))
              ⟨k.val - (a + bL r'), by dsimp [bL, bR] at hklt hk2 ⊢; omega⟩
            have hk_eq : (⟨a + a / 2 + (k.val - (a + bL r')), by dsimp [bL, bR] at hklt hk2 ⊢; omega⟩ : Fin (2 * a)) = k :=
              Fin.ext (by dsimp [bL] at hk2 ⊢; omega)
            simpa only [starCapEquiv, Equiv.coe_fn_symm_mk, hk_eq] using hb
    · rintro ⟨hq, hall⟩
      refine ⟨funext fun v => Fin.cases (Prod.ext hq (funext fun p => funext fun i =>
          hall ⟨p.1.1, ⟨i.val, by dsimp only; omega⟩⟩ fun heq => by
            have hval := congrArg (fun x : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a) => x.2.val) heq
            dsimp at hval; omega))
          (fun _ => rfl) v,
        fun r' hr' => Prod.ext
          (funext fun i => hall ⟨r', ⟨a + i.val, by have hi := i.isLt; dsimp [bL] at hi ⊢; omega⟩⟩ fun heq =>
            hr' (congrArg Sigma.fst heq))
          (funext fun i => hall ⟨r', ⟨a + a / 2 + i.val, by have hi := i.isLt; dsimp [bR] at hi ⊢; omega⟩⟩ fun heq =>
            hr' (congrArg Sigma.fst heq)),
        funext fun i => hall ⟨r, ⟨a + i.val, by have hi := i.isLt; dsimp [bL] at hi ⊢; omega⟩⟩ fun heq => by
          have hval := congrArg (fun x : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a) => x.2.val) heq
          have hi := i.isLt; dsimp [bL] at hi hval; omega,
        fun i hi => hall ⟨r, ⟨a + bL r + i.val, by have hi' := i.isLt; dsimp [bL, bR] at hi' ⊢; omega⟩⟩ fun heq => hi (Fin.ext (by
          have hval := congrArg (fun x : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a) => x.2.val) heq
          dsimp at hval; omega))⟩
  by_cases hc : q₁ = q₂ ∧ ∀ x : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a),
      x ≠ ⟨r, ⟨a + bL r + j.val, by have hj := j.isLt; dsimp [bL, bR] at hj ⊢; omega⟩⟩ → g₁ x = g₂ x
  · obtain ⟨h1, h2, h3, h4⟩ := hiff.mpr hc
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4,
      ite_eq_left hc.1, ite_eq_left hc.2]; ring
  · have hrhs0 : (if q₁ = q₂ then (1 : ℂ) else 0) *
        (if ∀ x : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a),
            x ≠ ⟨r, ⟨a + bL r + j.val, by have hj := j.isLt; dsimp [bL, bR] at hj ⊢; omega⟩⟩ → g₁ x = g₂ x
         then M (g₁ ⟨r, ⟨a + bL r + j.val, by have hj := j.isLt; dsimp [bL, bR] at hj ⊢; omega⟩⟩)
                (g₂ ⟨r, ⟨a + bL r + j.val, by have hj := j.isLt; dsimp [bL, bR] at hj ⊢; omega⟩⟩)
         else 0) = 0 := by
      by_cases hq : q₁ = q₂
      · rw [ite_eq_right (fun h => hc ⟨hq, h⟩), mul_zero]
      · rw [ite_eq_right hq, zero_mul]
    rw [hrhs0]
    by_cases h1 : ((starCapEquiv hd1 hd3 a).symm (q₁, g₁)).1 = ((starCapEquiv hd1 hd3 a).symm (q₂, g₂)).1
    · by_cases h2 : ∀ r' : Fin d, r' ≠ r →
          ((starCapEquiv hd1 hd3 a).symm (q₁, g₁)).2 r' = ((starCapEquiv hd1 hd3 a).symm (q₂, g₂)).2 r'
      · by_cases h3 : (((starCapEquiv hd1 hd3 a).symm (q₁, g₁)).2 r).1 =
            (((starCapEquiv hd1 hd3 a).symm (q₂, g₂)).2 r).1
        · have h4 : ¬ ∀ i : Fin (bR r), i ≠ j →
              g₁ ⟨r, ⟨a + bL r + i.val, by have hi := i.isLt; dsimp [bL, bR] at hi ⊢; omega⟩⟩ =
              g₂ ⟨r, ⟨a + bL r + i.val, by have hi := i.isLt; dsimp [bL, bR] at hi ⊢; omega⟩⟩ :=
            fun h4 => hc (hiff.mp ⟨h1, h2, h3, h4⟩)
          rw [ite_eq_left h2, ite_eq_right h4, mul_zero, mul_zero]
        · rw [ite_eq_left h2, ite_eq_right h3, zero_mul, mul_zero]
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

set_option backward.isDefEq.respectTransparency false in
/-- Helper 3d: reindexing `graphCellHam` under `starCapEquiv`. -/
private lemma starCap_cellHam_reindex {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (a : ℕ) (ha48 : 48 ≤ a) :
    have ha1 : 1 ≤ a := by omega
    have ha2 : 1 ≤ 2 * a := by omega
    let bL : Fin d → ℕ := fun _ => a / 2
    let bR : Fin d → ℕ := fun _ => a - a / 2
    Matrix.reindex (starCapEquiv hd1 hd3 a) (starCapEquiv hd1 hd3 a)
        (graphCellHam (starCapPiece d a ha1) bL bR) =
      (∑ r : Fin d, ∑ α : Fin 3,
        spinHalfComp α ⊗ₖ nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
          ⟨r, ⟨0, ha2⟩⟩ (leftTipOp α)) +
      ∑ r : Fin d,
        ((∑ j : Fin a, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨j.val, by dsimp only; omega⟩⟩ cellHam) +
         (∑ j : Fin (a - 1), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨j.val, by dsimp only; omega⟩⟩ (rightTipOp β) *
              nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨j.val + 1, by dsimp only; omega⟩⟩ (leftTipOp β))) +
         (∑ j : Fin (bL r), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a + j.val, by have hj := j.isLt; dsimp [bL] at hj ⊢; omega⟩⟩ cellHam) +
         (∑ j : Fin (bR r), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a + bL r + j.val, by have hj := j.isLt; dsimp [bL, bR] at hj ⊢; omega⟩⟩ cellHam)) := by
  intro ha1 ha2 bL bR
  unfold graphCellHam kronSum piSumDep
  have hV_sum : ∑ v : Fin (d + 1), piOpAt (κ := starCapIdx d a) v (starCapPiece d a ha1 v).H =
      piOpAt (κ := starCapIdx d a) 0 (WireTrotter.starHam (Inc (starCapSrc d) (starCapDst d) 0) a ha1) := by
    rw [Fin.sum_univ_succ]
    have h0 : ∑ r : Fin d, piOpAt (κ := starCapIdx d a) r.succ (starCapPiece d a ha1 r.succ).H = 0 :=
      Finset.sum_eq_zero fun r _ => by
        change piOpAt (κ := starCapIdx d a) r.succ (0 : Matrix Unit Unit ℂ) = 0
        ext u v
        change (if ∀ j, j ≠ r.succ → u j = v j then (0 : Matrix Unit Unit ℂ) (u r.succ) (v r.succ) else 0) = 0
        split_ifs <;> rfl
    rw [h0, add_zero]; rfl
  rw [hV_sum, reindex_add_eq]
  have hP1 : Matrix.reindex (starCapEquiv hd1 hd3 a) (starCapEquiv hd1 hd3 a)
        (piOpAt (κ := starCapIdx d a) 0 (WireTrotter.starHam (Inc (starCapSrc d) (starCapDst d) 0) a ha1) ⊗ₖ
          (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) =
      (∑ r : Fin d, ∑ α : Fin 3,
        spinHalfComp α ⊗ₖ nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
          ⟨r, ⟨0, ha2⟩⟩ (leftTipOp α)) +
      ∑ r : Fin d,
        ((∑ j : Fin a, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨j.val, by dsimp only; omega⟩⟩ cellHam) +
         (∑ j : Fin (a - 1), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨j.val, by dsimp only; omega⟩⟩ (rightTipOp β) *
              nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨j.val + 1, by dsimp only; omega⟩⟩ (leftTipOp β)))) := by
    unfold WireTrotter.starHam genPiSum
    have hadd_pi : ∀ A B : Matrix (WireTrotter.StarIdx (Inc (starCapSrc d) (starCapDst d) 0) a)
          (WireTrotter.StarIdx (Inc (starCapSrc d) (starCapDst d) 0) a) ℂ,
        piOpAt (κ := starCapIdx d a) 0 (A + B) ⊗ₖ (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) =
        (piOpAt (κ := starCapIdx d a) 0 A ⊗ₖ 1) + (piOpAt (κ := starCapIdx d a) 0 B ⊗ₖ 1) := fun A B => by
      ext ⟨u1, u2⟩ ⟨v1, v2⟩
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, piOpAt, Matrix.of_apply]
      by_cases h1 : ∀ j : Fin (d + 1), j ≠ 0 → u1 j = v1 j
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1]; ring
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1]; ring
    have hsum_pi : ∀ {κ : Type} (s : Finset κ)
        (F : κ → Matrix (WireTrotter.StarIdx (Inc (starCapSrc d) (starCapDst d) 0) a)
          (WireTrotter.StarIdx (Inc (starCapSrc d) (starCapDst d) 0) a) ℂ),
        piOpAt (κ := starCapIdx d a) 0 (∑ x ∈ s, F x) ⊗ₖ (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) =
        ∑ x ∈ s, (piOpAt (κ := starCapIdx d a) 0 (F x) ⊗ₖ 1) := fun s F => by
      ext ⟨u1, u2⟩ ⟨v1, v2⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, piOpAt, Matrix.of_apply]
      by_cases h1 : ∀ j : Fin (d + 1), j ≠ 0 → u1 j = v1 j
      · rw [ite_eq_left h1]
        simp only [ite_eq_left h1]
        exact Finset.sum_mul s _ _
      · simp [ite_eq_right h1]
    rw [hadd_pi, reindex_add_eq, add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [hsum_pi, reindex_sum_eq, ← (starCapInc0Equiv d).symm.sum_comp]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hsum_pi, reindex_sum_eq]
      refine Finset.sum_congr rfl fun α _ => ?_
      exact starCap_re_cell_stub hd1 hd3 a r ⟨0, ha1⟩ (spinHalfComp α) (leftTipOp α)
    · have hkr : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            (∑ p : Inc (starCapSrc d) (starCapDst d) 0, genPiOpAt (κ := fun _ => ChainIdx a) p (openChainHam a)) =
          ∑ p : Inc (starCapSrc d) (starCapDst d) 0,
            (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ genPiOpAt (κ := fun _ => ChainIdx a) p (openChainHam a) := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
      rw [hkr, hsum_pi, reindex_sum_eq, ← (starCapInc0Equiv d).symm.sum_comp]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hopen : openChainHam a = cellSumHam a +
          ∑ j : Fin (a - 1), chainConnector a ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ := rfl
      have hgp_add : ∀ A B : Matrix (ChainIdx a) (ChainIdx a) ℂ,
          (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            genPiOpAt (κ := fun _ : Inc (starCapSrc d) (starCapDst d) 0 => ChainIdx a)
              ((starCapInc0Equiv d).symm r) (A + B) =
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ genPiOpAt ((starCapInc0Equiv d).symm r) A) +
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ genPiOpAt ((starCapInc0Equiv d).symm r) B) := fun A B => by
        ext ⟨q1, g1⟩ ⟨q2, g2⟩; simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, genPiOpAt, Matrix.of_apply]
        split_ifs <;> ring
      have hgp_sum : ∀ {κ : Type} (s : Finset κ) (F : κ → Matrix (ChainIdx a) (ChainIdx a) ℂ),
          (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            genPiOpAt (κ := fun _ : Inc (starCapSrc d) (starCapDst d) 0 => ChainIdx a)
              ((starCapInc0Equiv d).symm r) (∑ x ∈ s, F x) =
          ∑ x ∈ s, ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ genPiOpAt ((starCapInc0Equiv d).symm r) (F x)) := fun s F => by
        ext ⟨q1, g1⟩ ⟨q2, g2⟩; simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, genPiOpAt, Matrix.of_apply]
        split_ifs
        · rw [Finset.mul_sum]
        · simp
      rw [hopen, hgp_add, hadd_pi, reindex_add_eq]
      refine congrArg₂ (· + ·) ?_ ?_
      · unfold cellSumHam
        rw [hgp_sum, hsum_pi, reindex_sum_eq]
        exact Finset.sum_congr rfl fun j _ => starCap_re_cell_stub hd1 hd3 a r j 1 cellHam
      · rw [hgp_sum, hsum_pi, reindex_sum_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold chainConnector
        rw [hgp_sum, hsum_pi, reindex_sum_eq]
        have hks : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
              (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                  ⟨r, ⟨j.val, by dsimp only; omega⟩⟩ (rightTipOp β) *
                nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                  ⟨r, ⟨j.val + 1, by dsimp only; omega⟩⟩ (leftTipOp β)) =
            ∑ β : Fin 3, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
              (nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                  ⟨r, ⟨j.val, by dsimp only; omega⟩⟩ (rightTipOp β) *
                nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                  ⟨r, ⟨j.val + 1, by dsimp only; omega⟩⟩ (leftTipOp β)) := by
          ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
        rw [hks]
        refine Finset.sum_congr rfl fun β _ => ?_
        have hprod_in : piOpAt (κ := starCapIdx d a) 0
              ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ genPiOpAt ((starCapInc0Equiv d).symm r)
                (cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β) * cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β))) ⊗ₖ
              (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) =
            (piOpAt (κ := starCapIdx d a) 0 ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ genPiOpAt ((starCapInc0Equiv d).symm r)
              (cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β))) ⊗ₖ 1) *
            (piOpAt (κ := starCapIdx d a) 0 ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ genPiOpAt ((starCapInc0Equiv d).symm r)
              (cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β))) ⊗ₖ 1) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
          refine congrArg (· ⊗ₖ (1 : Matrix (BridgeIdx bL bR) _ ℂ)) ?_
          rw [piOpAt_mul_self_same]
          refine congrArg (piOpAt (κ := starCapIdx d a) 0) ?_
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
          refine congrArg ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ·) ?_
          ext u v
          simp only [Matrix.mul_apply, genPiOpAt, Matrix.of_apply]
          by_cases hall : ∀ p, p ≠ (starCapInc0Equiv d).symm r → u p = v p
          · rw [ite_eq_left hall]
            let f : ChainIdx a → (Inc (starCapSrc d) (starCapDst d) 0 → ChainIdx a) :=
              fun w => Function.update u ((starCapInc0Equiv d).symm r) w
            have hsum : ∑ w : Inc (starCapSrc d) (starCapDst d) 0 → ChainIdx a,
                (if ∀ p, p ≠ (starCapInc0Equiv d).symm r → u p = w p then
                    cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β) (u ((starCapInc0Equiv d).symm r)) (w ((starCapInc0Equiv d).symm r))
                  else 0) *
                (if ∀ p, p ≠ (starCapInc0Equiv d).symm r → w p = v p then
                    cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β) (w ((starCapInc0Equiv d).symm r)) (v ((starCapInc0Equiv d).symm r))
                  else 0) =
                ∑ x : ChainIdx a, cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β) (u ((starCapInc0Equiv d).symm r)) x *
                  cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β) x (v ((starCapInc0Equiv d).symm r)) := by
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
              · rw [Finset.sum_image (fun x _ y _ hxy => by simpa [f] using congrFun hxy ((starCapInc0Equiv d).symm r))]
                refine Finset.sum_congr rfl fun x _ => ?_
                have h1 : ∀ p, p ≠ (starCapInc0Equiv d).symm r → u p = f x p := fun p hp => by simp [f, Function.update_of_ne hp]
                have h2 : ∀ p, p ≠ (starCapInc0Equiv d).symm r → f x p = v p := fun p hp => by rw [← h1 p hp]; exact hall p hp
                rw [ite_eq_left h1, ite_eq_left h2]; simp [f]
              · intro w _ hw
                by_cases h1 : ∀ p, p ≠ (starCapInc0Equiv d).symm r → u p = w p
                · exfalso; apply hw; rw [Finset.mem_image]
                  refine ⟨w ((starCapInc0Equiv d).symm r), Finset.mem_univ _, funext fun p => ?_⟩
                  by_cases hp : p = (starCapInc0Equiv d).symm r
                  · subst hp; simp [f]
                  · simp [f, Function.update_of_ne hp, h1 p hp]
                · rw [ite_eq_right h1, zero_mul]
            exact hsum.symm
          · rw [ite_eq_right hall]
            symm; refine Finset.sum_eq_zero fun w _ => ?_
            by_cases h1 : ∀ p, p ≠ (starCapInc0Equiv d).symm r → u p = w p
            · have h2 : ¬ ∀ p, p ≠ (starCapInc0Equiv d).symm r → w p = v p :=
                fun h2 => hall fun p hp => (h1 p hp).trans (h2 p hp)
              rw [ite_eq_right h2, mul_zero]
            · rw [ite_eq_right h1, zero_mul]
        have hinc_eq : (starCapInc0Equiv d).symm r = ⟨(r, false), rfl⟩ := rfl
        rw [hprod_in, reindex_mul_eq, hinc_eq,
          starCap_re_cell_stub hd1 hd3 a r ⟨j.val, by omega⟩ 1 (rightTipOp β),
          starCap_re_cell_stub hd1 hd3 a r ⟨j.val + 1, by omega⟩ 1 (leftTipOp β),
          ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hP2 : Matrix.reindex (starCapEquiv hd1 hd3 a) (starCapEquiv hd1 hd3 a)
        ((1 : Matrix (∀ v : Fin (d + 1), starCapIdx d a v) _ ℂ) ⊗ₖ
          ∑ r : Fin d, piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r
            (cellSumHam (bL r) ⊗ₖ (1 : Matrix (ChainIdx (bR r)) (ChainIdx (bR r)) ℂ) +
             (1 : Matrix (ChainIdx (bL r)) (ChainIdx (bL r)) ℂ) ⊗ₖ cellSumHam (bR r))) =
      ∑ r : Fin d,
        ((∑ j : Fin (bL r), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a + j.val, by have hj := j.isLt; dsimp [bL] at hj ⊢; omega⟩⟩ cellHam) +
         (∑ j : Fin (bR r), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a + bL r + j.val, by have hj := j.isLt; dsimp [bL, bR] at hj ⊢; omega⟩⟩ cellHam)) := by
    have hkr_br : (1 : Matrix (∀ v : Fin (d + 1), starCapIdx d a v) _ ℂ) ⊗ₖ
          (∑ r : Fin d, piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r
            (cellSumHam (bL r) ⊗ₖ (1 : Matrix (ChainIdx (bR r)) (ChainIdx (bR r)) ℂ) +
             (1 : Matrix (ChainIdx (bL r)) (ChainIdx (bL r)) ℂ) ⊗ₖ cellSumHam (bR r))) =
        ∑ r : Fin d, (1 : Matrix (∀ v : Fin (d + 1), starCapIdx d a v) _ ℂ) ⊗ₖ
          piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r
            (cellSumHam (bL r) ⊗ₖ (1 : Matrix (ChainIdx (bR r)) (ChainIdx (bR r)) ℂ) +
             (1 : Matrix (ChainIdx (bL r)) (ChainIdx (bL r)) ℂ) ⊗ₖ cellSumHam (bR r)) :=
      kronecker_sum_right_eq _ Finset.univ _
    rw [hkr_br, reindex_sum_eq]
    refine Finset.sum_congr rfl fun r _ => ?_
    let I_v : Matrix (∀ v : Fin (d + 1), starCapIdx d a v) (∀ v : Fin (d + 1), starCapIdx d a v) ℂ := 1
    have hbr_add : ∀ A B : Matrix (ChainIdx (bL r) × ChainIdx (bR r)) (ChainIdx (bL r) × ChainIdx (bR r)) ℂ,
        I_v ⊗ₖ piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r (A + B) =
        (I_v ⊗ₖ piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r A) +
        (I_v ⊗ₖ piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r B) := fun A B => by
      ext ⟨u1, u2⟩ ⟨v1, v2⟩; simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, piOpAt, Matrix.of_apply]
      split_ifs <;> ring
    have hbr_sum : ∀ {κ : Type} (s : Finset κ)
          (F : κ → Matrix (ChainIdx (bL r) × ChainIdx (bR r)) (ChainIdx (bL r) × ChainIdx (bR r)) ℂ),
        I_v ⊗ₖ piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r (∑ x ∈ s, F x) =
        ∑ x ∈ s, (I_v ⊗ₖ piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r (F x)) := fun s F => by
      ext ⟨u1, u2⟩ ⟨v1, v2⟩; simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, piOpAt, Matrix.of_apply]
      split_ifs
      · rw [Finset.mul_sum]
      · simp
    change Matrix.reindex (starCapEquiv hd1 hd3 a) (starCapEquiv hd1 hd3 a)
      (I_v ⊗ₖ piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r
        (cellSumHam (bL r) ⊗ₖ (1 : Matrix (ChainIdx (bR r)) (ChainIdx (bR r)) ℂ) +
         (1 : Matrix (ChainIdx (bL r)) (ChainIdx (bL r)) ℂ) ⊗ₖ cellSumHam (bR r))) = _
    rw [hbr_add, reindex_add_eq]
    refine congrArg₂ (· + ·) ?_ ?_
    · unfold cellSumHam
      have h1 : (∑ j : Fin (bL r), cellOpAt (bL r) j cellHam) ⊗ₖ (1 : Matrix (ChainIdx (bR r)) (ChainIdx (bR r)) ℂ) =
          ∑ j : Fin (bL r), cellOpAt (bL r) j cellHam ⊗ₖ (1 : Matrix (ChainIdx (bR r)) (ChainIdx (bR r)) ℂ) := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
      rw [h1, hbr_sum, reindex_sum_eq]
      exact Finset.sum_congr rfl fun j _ => starCap_re_cell_bL hd1 hd3 a r j cellHam
    · unfold cellSumHam
      have h1 : (1 : Matrix (ChainIdx (bL r)) (ChainIdx (bL r)) ℂ) ⊗ₖ (∑ j : Fin (bR r), cellOpAt (bR r) j cellHam) =
          ∑ j : Fin (bR r), (1 : Matrix (ChainIdx (bL r)) (ChainIdx (bL r)) ℂ) ⊗ₖ cellOpAt (bR r) j cellHam := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
      rw [h1, hbr_sum, reindex_sum_eq]
      exact Finset.sum_congr rfl fun j _ => starCap_re_cell_bR hd1 hd3 a r j cellHam
  rw [hP1, hP2, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun r _ => by abel)

set_option backward.isDefEq.respectTransparency false in
/-- Helper 3e: reindexing `(graphBondList ...).sum` under `starCapEquiv`. -/
private lemma starCap_bonds_reindex {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (a : ℕ) (ha48 : 48 ≤ a) :
    have ha1 : 1 ≤ a := by omega
    let bL : Fin d → ℕ := fun _ => a / 2
    let bR : Fin d → ℕ := fun _ => a - a / 2
    have hbL : ∀ e : Fin d, 1 ≤ bL e := fun _ => by dsimp [bL]; omega
    have hbR : ∀ e : Fin d, 1 ≤ bR e := fun _ => by dsimp [bR]; omega
    let x_on : Fin d → Bool := fun _ => true
    Matrix.reindex (starCapEquiv hd1 hd3 a) (starCapEquiv hd1 hd3 a)
        (graphBondList (starCapPiece d a ha1) bL bR hbL hbR x_on).sum =
      ∑ r : Fin d,
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a - 1, by dsimp only; omega⟩⟩ (rightTipOp β) *
            nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a, by dsimp only; omega⟩⟩ (leftTipOp β)) +
         (∑ j : Fin (bL r - 1), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨a + j.val, by have hj := j.isLt; dsimp [bL] at hj ⊢; omega⟩⟩ (rightTipOp β) *
              nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨a + j.val + 1, by have hj := j.isLt; dsimp [bL] at hj ⊢; omega⟩⟩ (leftTipOp β))) +
         (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a + bL r - 1, by dsimp [bL]; omega⟩⟩ (rightTipOp β) *
            nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a + bL r, by dsimp [bL]; omega⟩⟩ (leftTipOp β)) +
         (∑ j : Fin (bR r - 1), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨a + bL r + j.val, by have hj := j.isLt; dsimp [bL, bR] at hj ⊢; omega⟩⟩ (rightTipOp β) *
              nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨a + bL r + j.val + 1, by have hj := j.isLt; dsimp [bL, bR] at hj ⊢; omega⟩⟩ (leftTipOp β)))) := by
  intro ha1 bL bR hbL hbR x_on
  unfold graphBondList
  rw [List.sum_append, reindex_add_eq]
  have hflat_sum : ∀ {α : Type} (l : List α)
        (f : α → List (Matrix (GraphNetIdx (starCapIdx d a) bL bR) (GraphNetIdx (starCapIdx d a) bL bR) ℂ)),
      (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := fun l f => by
    induction l with
    | nil => simp
    | cons hd tl ih => simp [List.flatMap_cons, List.sum_append, ih]
  have hJunc : Matrix.reindex (starCapEquiv hd1 hd3 a) (starCapEquiv hd1 hd3 a)
        (((List.finRange (d + 1)).flatMap fun v =>
          (List.finRange (Fintype.card (Inc (starCapSrc d) (starCapDst d) v))).map fun k =>
            graphJuncBond (starCapPiece d a ha1) bL bR hbL hbR v
              (gpOrd (Inc (starCapSrc d) (starCapDst d) v) k)).sum) =
      ∑ r : Fin d, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
            ⟨r, ⟨a - 1, by dsimp only; omega⟩⟩ (rightTipOp β) *
          nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
            ⟨r, ⟨a, by dsimp only; omega⟩⟩ (leftTipOp β)) := by
    rw [hflat_sum, ← Fin.sum_univ_def, Fin.sum_univ_succ]
    have hcaps0 : ∑ r : Fin d, (((List.finRange (Fintype.card (Inc (starCapSrc d) (starCapDst d) r.succ))).map fun k =>
        graphJuncBond (starCapPiece d a ha1) bL bR hbL hbR r.succ
          (gpOrd (Inc (starCapSrc d) (starCapDst d) r.succ) k)).sum) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [← Fin.sum_univ_def]
      refine Finset.sum_eq_zero fun k _ => ?_
      unfold graphJuncBond
      refine Finset.sum_eq_zero fun β _ => ?_
      have htip0 : (starCapPiece d a ha1 r.succ).tip (gpOrd (Inc (starCapSrc d) (starCapDst d) r.succ) k) β = 0 := rfl
      rw [htip0]
      have hpi0 : piOpAt (κ := starCapIdx d a) r.succ (0 : Matrix Unit Unit ℂ) = 0 := by
        ext u v
        change (if ∀ j, j ≠ r.succ → u j = v j then (0 : Matrix Unit Unit ℂ) (u r.succ) (v r.succ) else 0) = 0
        split_ifs <;> rfl
      rw [hpi0, Matrix.zero_kronecker]
    rw [hcaps0, add_zero, ← Fin.sum_univ_def, reindex_sum_eq]
    let σ : Fin (Fintype.card (Inc (starCapSrc d) (starCapDst d) 0)) ≃ Fin d :=
      (gpOrd (Inc (starCapSrc d) (starCapDst d) 0)).trans (starCapInc0Equiv d)
    rw [← σ.symm.sum_comp]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hp_eq : gpOrd (Inc (starCapSrc d) (starCapDst d) 0) (σ.symm r) = ⟨(r, false), rfl⟩ := by
      apply (starCapInc0Equiv d).injective; simp [σ, starCapInc0Equiv]
    rw [hp_eq]
    unfold graphJuncBond
    rw [reindex_sum_eq]
    have hks : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a - 1, by dsimp only; omega⟩⟩ (rightTipOp β) *
            nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a, by dsimp only; omega⟩⟩ (leftTipOp β)) =
        ∑ β : Fin 3, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          (nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a - 1, by dsimp only; omega⟩⟩ (rightTipOp β) *
            nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a, by dsimp only; omega⟩⟩ (leftTipOp β)) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [hks]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hfac : piOpAt (κ := starCapIdx d a) 0 ((starCapPiece d a ha1 0).tip ⟨(r, false), rfl⟩ β) ⊗ₖ
          piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r
            (bridgeHalfTipOp bL bR hbL hbR r false β) =
        (piOpAt (κ := starCapIdx d a) 0 ((starCapPiece d a ha1 0).tip ⟨(r, false), rfl⟩ β) ⊗ₖ 1) *
        ((1 : Matrix (∀ v : Fin (d + 1), starCapIdx d a v) _ ℂ) ⊗ₖ
          piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r
            (bridgeHalfTipOp bL bR hbL hbR r false β)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hfac, reindex_mul_eq]
    have htip_eq : (starCapPiece d a ha1 0).tip ⟨(r, false), rfl⟩ β =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ genPiOpAt (κ := fun _ : Inc (starCapSrc d) (starCapDst d) 0 => ChainIdx a)
          ⟨(r, false), rfl⟩ (cellOpAt a ⟨a - 1, by omega⟩ (rightTipOp β)) := rfl
    have hbr_eq : bridgeHalfTipOp bL bR hbL hbR r false β =
        cellOpAt (bL r) ⟨0, hbL r⟩ (leftTipOp β) ⊗ₖ (1 : Matrix (ChainIdx (bR r)) (ChainIdx (bR r)) ℂ) := rfl
    have hL := starCap_re_cell_stub hd1 hd3 a r ⟨a - 1, by omega⟩ 1 (rightTipOp β)
    have hR := starCap_re_cell_bL hd1 hd3 a r ⟨0, hbL r⟩ (leftTipOp β)
    dsimp only at hL hR
    have hR' : (⟨r, ⟨a + 0, by dsimp only; omega⟩⟩ : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) =
        ⟨r, ⟨a, by dsimp only; omega⟩⟩ := Sigma.ext rfl (heq_of_eq (Fin.ext (by simp)))
    rw [htip_eq, hbr_eq, hL, hR, hR', ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hBridge : Matrix.reindex (starCapEquiv hd1 hd3 a) (starCapEquiv hd1 hd3 a)
        (((List.finRange d).flatMap fun e =>
          ((List.finRange (bL e - 1)).map (graphLeftBridgeBond (ι := starCapIdx d a) bL bR e)) ++
          (if x_on e then [graphMidBridgeBond (ι := starCapIdx d a) bL bR hbL hbR e] else []) ++
          ((List.finRange (bR e - 1)).map (graphRightBridgeBond (ι := starCapIdx d a) bL bR e))).sum) =
      ∑ r : Fin d,
        ((∑ j : Fin (bL r - 1), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨a + j.val, by have hj := j.isLt; dsimp [bL] at hj ⊢; omega⟩⟩ (rightTipOp β) *
              nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨a + j.val + 1, by have hj := j.isLt; dsimp [bL] at hj ⊢; omega⟩⟩ (leftTipOp β))) +
         (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a + bL r - 1, by dsimp [bL]; omega⟩⟩ (rightTipOp β) *
            nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a + bL r, by dsimp [bL]; omega⟩⟩ (leftTipOp β)) +
         (∑ j : Fin (bR r - 1), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨a + bL r + j.val, by have hj := j.isLt; dsimp [bL, bR] at hj ⊢; omega⟩⟩ (rightTipOp β) *
              nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨a + bL r + j.val + 1, by have hj := j.isLt; dsimp [bL, bR] at hj ⊢; omega⟩⟩ (leftTipOp β)))) := by
    rw [hflat_sum, ← Fin.sum_univ_def, reindex_sum_eq]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [x_on, ↓reduceIte, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
      reindex_add_eq, ← Fin.sum_univ_def, reindex_sum_eq]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine Finset.sum_congr rfl fun j _ => ?_
      unfold graphLeftBridgeBond chainConnector
      let I_v : Matrix (∀ v : Fin (d + 1), starCapIdx d a v) (∀ v : Fin (d + 1), starCapIdx d a v) ℂ := 1
      let I_R : Matrix (ChainIdx (bR r)) (ChainIdx (bR r)) ℂ := 1
      have h1 : I_v ⊗ₖ
            piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r
              ((∑ β : Fin 3, cellOpAt (bL r) ⟨j.val, by omega⟩ (rightTipOp β) *
                  cellOpAt (bL r) ⟨j.val + 1, by omega⟩ (leftTipOp β)) ⊗ₖ I_R) =
          ∑ β : Fin 3,
            (I_v ⊗ₖ piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r
              (cellOpAt (bL r) ⟨j.val, by omega⟩ (rightTipOp β) ⊗ₖ I_R)) *
            (I_v ⊗ₖ piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r
              (cellOpAt (bL r) ⟨j.val + 1, by omega⟩ (leftTipOp β) ⊗ₖ I_R)) := by
        have hsum_k : (∑ β : Fin 3, cellOpAt (bL r) ⟨j.val, by omega⟩ (rightTipOp β) *
              cellOpAt (bL r) ⟨j.val + 1, by omega⟩ (leftTipOp β)) ⊗ₖ I_R =
            ∑ β : Fin 3, (cellOpAt (bL r) ⟨j.val, by omega⟩ (rightTipOp β) *
              cellOpAt (bL r) ⟨j.val + 1, by omega⟩ (leftTipOp β)) ⊗ₖ I_R := by
          ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
        have hsum_br : ∀ F : Fin 3 → Matrix (ChainIdx (bL r) × ChainIdx (bR r)) (ChainIdx (bL r) × ChainIdx (bR r)) ℂ,
            I_v ⊗ₖ piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r (∑ β : Fin 3, F β) =
            ∑ β : Fin 3, (I_v ⊗ₖ piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r (F β)) := fun F => by
          ext ⟨u1, u2⟩ ⟨v1, v2⟩; simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, piOpAt, Matrix.of_apply]
          split_ifs
          · rw [Finset.mul_sum]
          · simp
        rw [hsum_k, hsum_br]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [← Matrix.mul_kronecker_mul, show I_v * I_v = I_v from Matrix.mul_one I_v,
          piOpAt_mul_self_same, ← Matrix.mul_kronecker_mul, show I_R * I_R = I_R from Matrix.mul_one I_R]
      change Matrix.reindex (starCapEquiv hd1 hd3 a) (starCapEquiv hd1 hd3 a)
        (I_v ⊗ₖ piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r
          ((∑ β : Fin 3, cellOpAt (bL r) ⟨j.val, by omega⟩ (rightTipOp β) *
              cellOpAt (bL r) ⟨j.val + 1, by omega⟩ (leftTipOp β)) ⊗ₖ I_R)) = _
      rw [h1, reindex_sum_eq]
      have hks : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨a + j.val, by have hj := j.isLt; dsimp [bL] at hj ⊢; omega⟩⟩ (rightTipOp β) *
              nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨a + j.val + 1, by have hj := j.isLt; dsimp [bL] at hj ⊢; omega⟩⟩ (leftTipOp β)) =
          ∑ β : Fin 3, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            (nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨a + j.val, by have hj := j.isLt; dsimp [bL] at hj ⊢; omega⟩⟩ (rightTipOp β) *
              nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨a + j.val + 1, by have hj := j.isLt; dsimp [bL] at hj ⊢; omega⟩⟩ (leftTipOp β)) := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
      rw [hks]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [reindex_mul_eq]
      have hL1 := starCap_re_cell_bL hd1 hd3 a r ⟨j.val, by have hj := j.isLt; dsimp [bL] at hj; omega⟩ (rightTipOp β)
      have hL2 := starCap_re_cell_bL hd1 hd3 a r ⟨j.val + 1, by have hj := j.isLt; dsimp [bL] at hj; omega⟩ (leftTipOp β)
      dsimp only at hL1 hL2
      rw [hL1, hL2, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      have hidx : (⟨r, ⟨a + (j.val + 1), by have hj := j.isLt; dsimp [bL] at hj ⊢; omega⟩⟩ :
            StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) =
          ⟨r, ⟨a + j.val + 1, by have hj := j.isLt; dsimp [bL] at hj ⊢; omega⟩⟩ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
      rw [hidx]
    · unfold graphMidBridgeBond
      let I_v : Matrix (∀ v : Fin (d + 1), starCapIdx d a v) (∀ v : Fin (d + 1), starCapIdx d a v) ℂ := 1
      let I_L : Matrix (ChainIdx (bL r)) (ChainIdx (bL r)) ℂ := 1
      let I_R : Matrix (ChainIdx (bR r)) (ChainIdx (bR r)) ℂ := 1
      have h1 : I_v ⊗ₖ
            piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r
              (∑ β : Fin 3, cellOpAt (bL r) ⟨bL r - 1, by have := hbL r; omega⟩ (rightTipOp β) ⊗ₖ
                cellOpAt (bR r) ⟨0, hbR r⟩ (leftTipOp β)) =
          ∑ β : Fin 3,
            (I_v ⊗ₖ piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r
              (cellOpAt (bL r) ⟨bL r - 1, by have := hbL r; omega⟩ (rightTipOp β) ⊗ₖ I_R)) *
            (I_v ⊗ₖ piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r
              (I_L ⊗ₖ cellOpAt (bR r) ⟨0, hbR r⟩ (leftTipOp β))) := by
        have hsum_br : ∀ F : Fin 3 → Matrix (ChainIdx (bL r) × ChainIdx (bR r)) (ChainIdx (bL r) × ChainIdx (bR r)) ℂ,
            I_v ⊗ₖ piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r (∑ β : Fin 3, F β) =
            ∑ β : Fin 3, (I_v ⊗ₖ piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r (F β)) := fun F => by
          ext ⟨u1, u2⟩ ⟨v1, v2⟩; simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, piOpAt, Matrix.of_apply]
          split_ifs
          · rw [Finset.mul_sum]
          · simp
        rw [hsum_br]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [← Matrix.mul_kronecker_mul, show I_v * I_v = I_v from Matrix.mul_one I_v,
          piOpAt_mul_self_same, ← Matrix.mul_kronecker_mul,
          show cellOpAt (bL r) ⟨bL r - 1, by have := hbL r; omega⟩ (rightTipOp β) * I_L =
            cellOpAt (bL r) ⟨bL r - 1, by have := hbL r; omega⟩ (rightTipOp β) from Matrix.mul_one _,
          show I_R * cellOpAt (bR r) ⟨0, hbR r⟩ (leftTipOp β) =
            cellOpAt (bR r) ⟨0, hbR r⟩ (leftTipOp β) from Matrix.one_mul _]
      change Matrix.reindex (starCapEquiv hd1 hd3 a) (starCapEquiv hd1 hd3 a)
        (I_v ⊗ₖ piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r
          (∑ β : Fin 3, cellOpAt (bL r) ⟨bL r - 1, by have := hbL r; omega⟩ (rightTipOp β) ⊗ₖ
            cellOpAt (bR r) ⟨0, hbR r⟩ (leftTipOp β))) = _
      rw [h1, reindex_sum_eq]
      have hks : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨a + bL r - 1, by dsimp [bL]; omega⟩⟩ (rightTipOp β) *
              nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨a + bL r, by dsimp [bL]; omega⟩⟩ (leftTipOp β)) =
          ∑ β : Fin 3, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            (nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨a + bL r - 1, by dsimp [bL]; omega⟩⟩ (rightTipOp β) *
              nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨a + bL r, by dsimp [bL]; omega⟩⟩ (leftTipOp β)) := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
      rw [hks]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [reindex_mul_eq]
      have hM1 := starCap_re_cell_bL hd1 hd3 a r ⟨bL r - 1, by have := hbL r; dsimp [bL] at *; omega⟩ (rightTipOp β)
      have hM2 := starCap_re_cell_bR hd1 hd3 a r ⟨0, hbR r⟩ (leftTipOp β)
      dsimp only at hM1 hM2
      rw [hM1, hM2, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      have hidx1 : (⟨r, ⟨a + (bL r - 1), by dsimp [bL]; omega⟩⟩ : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) =
          ⟨r, ⟨a + bL r - 1, by dsimp [bL]; omega⟩⟩ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [bL]; omega)))
      have hidx2 : (⟨r, ⟨a + bL r + 0, by dsimp [bL]; omega⟩⟩ : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) =
          ⟨r, ⟨a + bL r, by dsimp [bL]; omega⟩⟩ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext (by simp)))
      rw [hidx1, hidx2]
    · refine Finset.sum_congr rfl fun j _ => ?_
      unfold graphRightBridgeBond chainConnector
      let I_v : Matrix (∀ v : Fin (d + 1), starCapIdx d a v) (∀ v : Fin (d + 1), starCapIdx d a v) ℂ := 1
      let I_L : Matrix (ChainIdx (bL r)) (ChainIdx (bL r)) ℂ := 1
      have h1 : I_v ⊗ₖ
            piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r
              (I_L ⊗ₖ ∑ β : Fin 3, cellOpAt (bR r) ⟨j.val, by omega⟩ (rightTipOp β) *
                  cellOpAt (bR r) ⟨j.val + 1, by omega⟩ (leftTipOp β)) =
          ∑ β : Fin 3,
            (I_v ⊗ₖ piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r
              (I_L ⊗ₖ cellOpAt (bR r) ⟨j.val, by omega⟩ (rightTipOp β))) *
            (I_v ⊗ₖ piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r
              (I_L ⊗ₖ cellOpAt (bR r) ⟨j.val + 1, by omega⟩ (leftTipOp β))) := by
        have hsum_k : I_L ⊗ₖ
              (∑ β : Fin 3, cellOpAt (bR r) ⟨j.val, by omega⟩ (rightTipOp β) *
                cellOpAt (bR r) ⟨j.val + 1, by omega⟩ (leftTipOp β)) =
            ∑ β : Fin 3, I_L ⊗ₖ
              (cellOpAt (bR r) ⟨j.val, by omega⟩ (rightTipOp β) *
                cellOpAt (bR r) ⟨j.val + 1, by omega⟩ (leftTipOp β)) := by
          ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
        have hsum_br : ∀ F : Fin 3 → Matrix (ChainIdx (bL r) × ChainIdx (bR r)) (ChainIdx (bL r) × ChainIdx (bR r)) ℂ,
            I_v ⊗ₖ piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r (∑ β : Fin 3, F β) =
            ∑ β : Fin 3, (I_v ⊗ₖ piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r (F β)) := fun F => by
          ext ⟨u1, u2⟩ ⟨v1, v2⟩; simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, piOpAt, Matrix.of_apply]
          split_ifs
          · rw [Finset.mul_sum]
          · simp
        rw [hsum_k, hsum_br]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [← Matrix.mul_kronecker_mul, show I_v * I_v = I_v from Matrix.mul_one I_v,
          piOpAt_mul_self_same, ← Matrix.mul_kronecker_mul, show I_L * I_L = I_L from Matrix.mul_one I_L]
      change Matrix.reindex (starCapEquiv hd1 hd3 a) (starCapEquiv hd1 hd3 a)
        (I_v ⊗ₖ piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r
          (I_L ⊗ₖ ∑ β : Fin 3, cellOpAt (bR r) ⟨j.val, by omega⟩ (rightTipOp β) *
              cellOpAt (bR r) ⟨j.val + 1, by omega⟩ (leftTipOp β))) = _
      rw [h1, reindex_sum_eq]
      have hks : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨a + bL r + j.val, by have hj := j.isLt; dsimp [bL, bR] at hj ⊢; omega⟩⟩ (rightTipOp β) *
              nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨a + bL r + j.val + 1, by have hj := j.isLt; dsimp [bL, bR] at hj ⊢; omega⟩⟩ (leftTipOp β)) =
          ∑ β : Fin 3, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            (nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨a + bL r + j.val, by have hj := j.isLt; dsimp [bL, bR] at hj ⊢; omega⟩⟩ (rightTipOp β) *
              nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨a + bL r + j.val + 1, by have hj := j.isLt; dsimp [bL, bR] at hj ⊢; omega⟩⟩ (leftTipOp β)) := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
      rw [hks]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [reindex_mul_eq]
      have hR1 := starCap_re_cell_bR hd1 hd3 a r ⟨j.val, by have hj := j.isLt; dsimp [bR] at hj; omega⟩ (rightTipOp β)
      have hR2 := starCap_re_cell_bR hd1 hd3 a r ⟨j.val + 1, by have hj := j.isLt; dsimp [bR] at hj; omega⟩ (leftTipOp β)
      dsimp only at hR1 hR2
      rw [hR1, hR2, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      have hidx : (⟨r, ⟨a + a / 2 + (j.val + 1), by have hj := j.isLt; dsimp [bR] at hj ⊢; omega⟩⟩ :
            StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) =
          ⟨r, ⟨a + bL r + j.val + 1, by have hj := j.isLt; dsimp [bL, bR] at hj ⊢; omega⟩⟩ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [bL]; omega)))
      rw [hidx]
  rw [hJunc, hBridge, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => by abel

set_option backward.isDefEq.respectTransparency false in
/-- Part 3 of star-cap equivalence: reindexing `graphNetHam` to `StarJoining.starHam`. -/
private lemma starCap_ham_reindex {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (a : ℕ) (ha48 : 48 ≤ a) :
    have ha1 : 1 ≤ a := by omega
    have ha2 : 1 ≤ 2 * a := by omega
    let bL : Fin d → ℕ := fun _ => a / 2
    let bR : Fin d → ℕ := fun _ => a - a / 2
    have hbL : ∀ e : Fin d, 1 ≤ bL e := fun _ => by dsimp [bL]; omega
    have hbR : ∀ e : Fin d, 1 ≤ bR e := fun _ => by dsimp [bR]; omega
    let x_on : Fin d → Bool := fun _ => true
    Matrix.reindex (starCapEquiv hd1 hd3 a) (starCapEquiv hd1 hd3 a)
        (graphNetHam (starCapPiece d a ha1) bL bR hbL hbR x_on) =
      StarJoining.starHam (CenterKind.qubit d hd1 hd3) true (fun _ => 2 * a) (fun _ => ha2) := by
  intro ha1 ha2 bL bR hbL hbR x_on
  unfold graphNetHam
  rw [reindex_add_eq, starCap_cellHam_reindex hd1 hd3 a ha48, starCap_bonds_reindex hd1 hd3 a ha48,
    add_assoc, ← Finset.sum_add_distrib]
  unfold StarJoining.starHam
  have hcore0 : (CenterKind.qubit d hd1 hd3).coreHam = 0 := rfl
  rw [kronSum, hcore0, Matrix.zero_kronecker, zero_add]
  have hkr_arms : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        (∑ r : Fin (CenterKind.qubit d hd1 hd3).deg, segChainHam (fun _ => 2 * a) r) =
      ∑ r : Fin (CenterKind.qubit d hd1 hd3).deg,
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ segChainHam (fun _ => 2 * a) r :=
    kronecker_sum_right_eq (1 : Matrix (Fin 2) (Fin 2) ℂ) Finset.univ
      (fun r : Fin (CenterKind.qubit d hd1 hd3).deg => segChainHam (fun _ => 2 * a) r)
  rw [hkr_arms]
  conv_rhs => rw [add_comm]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun r _ => ?_)
  · rfl
  · unfold segChainHam
    have hkr_add : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          ((∑ j : Fin (2 * a), nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) ⟨r, j⟩ cellHam) +
           ∑ j : Fin (2 * a - 1), nodeBond (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
             ⟨r, ⟨j.val, by dsimp only; omega⟩⟩ ⟨r, ⟨j.val + 1, by dsimp only; omega⟩⟩ true false) =
        (∑ j : Fin (2 * a), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) ⟨r, j⟩ cellHam) +
        ∑ j : Fin (2 * a - 1), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨j.val, by dsimp only; omega⟩⟩ (rightTipOp β) *
            nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨j.val + 1, by dsimp only; omega⟩⟩ (leftTipOp β)) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply, nodeBond,
        sideTipOp, ↓reduceIte, Bool.false_eq_true, mul_add, Finset.mul_sum]
    rw [hkr_add]
    have hcells : (∑ j : Fin (2 * a), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) ⟨r, j⟩ cellHam) =
        (∑ j : Fin a, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) ⟨r, ⟨j.val, by dsimp only; omega⟩⟩ cellHam) +
        (∑ j : Fin (bL r), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
            ⟨r, ⟨a + j.val, by have hj := j.isLt; dsimp [bL] at hj ⊢; omega⟩⟩ cellHam) +
        (∑ j : Fin (bR r), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
            ⟨r, ⟨a + bL r + j.val, by have hj := j.isLt; dsimp [bL, bR] at hj ⊢; omega⟩⟩ cellHam) := by
      let F : ℕ → Matrix (StarJoining.StarIdx (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
          (StarJoining.StarIdx (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) ℂ := fun k =>
        if hk : k < 2 * a then (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) ⟨r, ⟨k, hk⟩⟩ cellHam else 0
      have hL2 : 2 * a = a + bL r + bR r := by dsimp [bL, bR]; omega
      have hlhs : (∑ j : Fin (2 * a), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) ⟨r, j⟩ cellHam) =
          ∑ k ∈ Finset.range (a + bL r + bR r), F k := by
        rw [← hL2, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ => by simp [F, j.isLt]
      rw [hlhs, Finset.sum_range_add, Finset.sum_range_add]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ => by
          dsimp [F]; rw [dite_eq_left (by omega)]
      · rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ => by
          dsimp [F]; rw [dite_eq_left (by have hj := j.isLt; dsimp [bL] at hj; omega)]
      · rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ => by
          dsimp [F]; rw [dite_eq_left (by have hj := j.isLt; dsimp [bL, bR] at hj ⊢; omega)]
    have hbonds_part : (∑ j : Fin (2 * a - 1), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨j.val, by dsimp only; omega⟩⟩ (rightTipOp β) *
            nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨j.val + 1, by dsimp only; omega⟩⟩ (leftTipOp β))) =
        (∑ j : Fin (a - 1), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨j.val, by dsimp only; omega⟩⟩ (rightTipOp β) *
            nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨j.val + 1, by dsimp only; omega⟩⟩ (leftTipOp β))) +
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a - 1, by dsimp only; omega⟩⟩ (rightTipOp β) *
            nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a, by dsimp only; omega⟩⟩ (leftTipOp β)) +
        (∑ j : Fin (bL r - 1), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a + j.val, by have hj := j.isLt; dsimp [bL] at hj ⊢; omega⟩⟩ (rightTipOp β) *
            nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a + j.val + 1, by have hj := j.isLt; dsimp [bL] at hj ⊢; omega⟩⟩ (leftTipOp β))) +
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a + bL r - 1, by dsimp [bL]; omega⟩⟩ (rightTipOp β) *
            nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a + bL r, by dsimp [bL]; omega⟩⟩ (leftTipOp β)) +
        (∑ j : Fin (bR r - 1), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a + bL r + j.val, by have hj := j.isLt; dsimp [bL, bR] at hj ⊢; omega⟩⟩ (rightTipOp β) *
            nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
              ⟨r, ⟨a + bL r + j.val + 1, by have hj := j.isLt; dsimp [bL, bR] at hj ⊢; omega⟩⟩ (leftTipOp β))) := by
      let G : ℕ → Matrix (StarJoining.StarIdx (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
          (StarJoining.StarIdx (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) ℂ := fun k =>
        if hk : k + 1 < 2 * a then
          (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨k, by dsimp only; omega⟩⟩ (rightTipOp β) *
              nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨k + 1, hk⟩⟩ (leftTipOp β))
        else 0
      have hL2m : 2 * a - 1 = (a - 1) + 1 + (bL r - 1) + 1 + (bR r - 1) := by dsimp [bL, bR]; omega
      have hlhs : (∑ j : Fin (2 * a - 1), (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            (∑ β : Fin 3, nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨j.val, by dsimp only; omega⟩⟩ (rightTipOp β) *
              nodeOpAt (V := StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a))
                ⟨r, ⟨j.val + 1, by dsimp only; omega⟩⟩ (leftTipOp β))) =
          ∑ k ∈ Finset.range ((a - 1) + 1 + (bL r - 1) + 1 + (bR r - 1)), G k := by
        rw [← hL2m, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ => by dsimp [G]; rw [dite_eq_left (by omega)]
      rw [hlhs, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
      simp only [Finset.sum_range_one, add_zero]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
      · rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ => by
          dsimp [G]; rw [dite_eq_left (by omega)]
      · dsimp [G]; rw [dite_eq_left (by omega)]
        have h1 : (⟨r, ⟨a - 1 + 1, by dsimp only; omega⟩⟩ : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) =
            ⟨r, ⟨a, by dsimp only; omega⟩⟩ := Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
        rw [h1]
      · rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ => by
          have hj := j.isLt
          dsimp [G]; rw [dite_eq_left (by dsimp [bL] at hj; omega)]
          have h1 : (⟨r, ⟨a - 1 + 1 + j.val, by dsimp [bL] at hj ⊢; omega⟩⟩ : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) =
              ⟨r, ⟨a + j.val, by dsimp [bL] at hj ⊢; omega⟩⟩ := Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
          have h2 : (⟨r, ⟨a - 1 + 1 + j.val + 1, by dsimp [bL] at hj ⊢; omega⟩⟩ : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) =
              ⟨r, ⟨a + j.val + 1, by dsimp [bL] at hj ⊢; omega⟩⟩ := Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
          rw [h1, h2]
      · dsimp [G]; rw [dite_eq_left (by dsimp [bL]; omega)]
        have h1 : (⟨r, ⟨a - 1 + 1 + (bL r - 1), by dsimp [bL]; omega⟩⟩ : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) =
            ⟨r, ⟨a + bL r - 1, by dsimp [bL]; omega⟩⟩ := Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [bL]; omega)))
        have h2 : (⟨r, ⟨a - 1 + 1 + (bL r - 1) + 1, by dsimp [bL]; omega⟩⟩ : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) =
            ⟨r, ⟨a + bL r, by dsimp [bL]; omega⟩⟩ := Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [bL]; omega)))
        rw [h1, h2]
      · rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ => by
          have hj := j.isLt
          dsimp [G]; rw [dite_eq_left (by dsimp [bL, bR] at hj ⊢; omega)]
          have h1 : (⟨r, ⟨a - 1 + 1 + (bL r - 1) + 1 + j.val, by dsimp [bL, bR] at hj ⊢; omega⟩⟩ : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) =
              ⟨r, ⟨a + bL r + j.val, by dsimp [bL, bR] at hj ⊢; omega⟩⟩ :=
            Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [bL]; omega)))
          have h2 : (⟨r, ⟨a - 1 + 1 + (bL r - 1) + 1 + j.val + 1, by dsimp [bL, bR] at hj ⊢; omega⟩⟩ : StarNode (CenterKind.qubit d hd1 hd3) (fun _ => 2 * a)) =
              ⟨r, ⟨a + bL r + j.val + 1, by dsimp [bL, bR] at hj ⊢; omega⟩⟩ :=
            Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [bL]; omega)))
          rw [h1, h2]
    rw [hcells, hbonds_part]; abel

/-- **Star-Cap Graph Hamiltonian & Operator Equivalence**:
    Attaching `d` `freeCapPiece` vertices to a degree-`d` `starPiece` via intact bridges of
    length `bL = a / 2`, `bR = a - a / 2` yields a `graphNetHam` unitarily reindexed to
    `StarJoining.starHam (CenterKind.qubit d hd1 hd3) true (fun _ => 2 * a)`, intertwining
    `localStarPauli U γ` on the star (and `1` on the caps) with `U2ᴴ * (pauli1 γ ⊗ₖ 1) * U2`,
    while its 1-copy and 2-copy `contractNet` equal `evalTensor` against the `a`-cell open-chain
    boundary vector! -/
private lemma starCap_evalTensor_tendsto {h : BaseTraceHyp} (S : StarUnitaryData h)
    {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (eI : I ≃ Fin (CenterKind.qubit d hd1 hd3).deg) (a : ℕ) (ha : S.a_star0 ≤ a)
    (γ : Fin 4) {t : ℝ} (ht : 0 ≤ t) :
    have ha1 : 1 ≤ a := by have := S.ha_star0; omega
    have ha2 : 1 ≤ 2 * a := by omega
    let c := CenterKind.qubit d hd1 hd3
    let L2 : Fin c.deg → ℕ := fun _ => 2 * a
    let ec := starCutEquiv c L2 a (fun _ => by dsimp [L2]; omega)
    let U_w : Matrix (WireTrotter.StarIdx I a) (WireTrotter.StarIdx I a) ℂ :=
      Matrix.reindex (wireStarEquiv hd1 hd3 eI a).symm (wireStarEquiv hd1 hd3 eI a).symm
        (S.U_std d hd1 hd3 a ha)
    let U2 : Matrix (StarJoining.StarIdx c L2) (StarJoining.StarIdx c L2) ℂ :=
      Matrix.reindex ec.symm ec.symm
        (S.U_std d hd1 hd3 a ha ⊗ₖ (1 : Matrix (StarTailIdx c L2 a) (StarTailIdx c L2 a) ℂ))
    let X2 : Matrix (StarJoining.StarIdx c L2) (StarJoining.StarIdx c L2) ℂ :=
      U2ᴴ * (pauli1 γ ⊗ₖ (1 : Matrix (StarNode c L2 → CellIdx) (StarNode c L2 → CellIdx) ℂ)) * U2
    let hH2 := StarJoining.starHam_isHermitian c true L2 (fun _ => ha2)
    let E2_op := hermExp hH2 t
    Tendsto (fun s : ℕ =>
      evalTensor (gpVec (starPiece I a ha1) (localStarPauli U_w γ) s t)
        (fun _ => (transferMat s t) ^ a *ᵥ freeEndVec s))
      atTop (nhds ((X2 * E2_op).trace)) ∧
    Tendsto (fun s : ℕ =>
      evalTensor (gpVec2 (starPiece I a ha1) (localStarPauli U_w γ) s t)
        (fun _ => (transferMat (2 * s) (2 * t)) ^ a *ᵥ freeEndVec (2 * s)))
      atTop (nhds ((E2_op * X2 * E2_op * X2).trace)) := by
  intro ha1 ha2 c L2 ec U_w U2 X2 hH2 E2_op
  have ha48 : 48 ≤ a := le_trans S.ha_star0 ha
  let bL : Fin d → ℕ := fun _ => a / 2
  let bR : Fin d → ℕ := fun _ => a - a / 2
  have hbL : ∀ e : Fin d, 1 ≤ bL e := fun _ => by dsimp [bL]; omega
  have hbR : ∀ e : Fin d, 1 ≤ bR e := fun _ => by dsimp [bR]; omega
  let x_on : Fin d → Bool := fun _ => true
  let eInc0' : Inc (starCapSrc d) (starCapDst d) 0 ≃ I := (starCapInc0Equiv d).trans eI.symm
  let e_s0 : WireTrotter.StarIdx (Inc (starCapSrc d) (starCapDst d) 0) a ≃ WireTrotter.StarIdx I a :=
    Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.arrowCongr eInc0' (Equiv.refl (ChainIdx a)))
  let X0 := Matrix.reindex e_s0.symm e_s0.symm (localStarPauli U_w γ)
  let V_c := starCapPiece d a ha1
  let X_c := starCapOp X0
  let e_cap := starCapEquiv hd1 hd3 a
  have hcn1 : ∀ s : ℕ,
      contractNet (starCapSrc d) (starCapDst d) (fun v => gpVec (V_c v) (X_c v) s t)
        (graphWireMat bL bR x_on s t) =
      evalTensor (gpVec (starPiece I a ha1) (localStarPauli U_w γ) s t)
        (fun _ => (transferMat s t) ^ a *ᵥ freeEndVec s) := fun s =>
    (starCap_contractNet_eq eI a (by omega) (localStarPauli U_w γ) t s).1
  have hcn2 : ∀ s : ℕ,
      contractNet (starCapSrc d) (starCapDst d) (fun v => gpVec2 (V_c v) (X_c v) s t)
        (graphWireMat bL bR x_on (2 * s) (2 * t)) =
      evalTensor (gpVec2 (starPiece I a ha1) (localStarPauli U_w γ) s t)
        (fun _ => (transferMat (2 * s) (2 * t)) ^ a *ᵥ freeEndVec (2 * s)) := fun s =>
    (starCap_contractNet_eq eI a (by omega) (localStarPauli U_w γ) t s).2
  have hX_re : Matrix.reindex e_cap e_cap
      (piKronDep X_c ⊗ₖ (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) = X2 :=
    starCap_X_reindex S hd1 hd3 eI a ha γ
  have hH_re : Matrix.reindex e_cap e_cap (graphNetHam V_c bL bR hbL hbR x_on) =
      StarJoining.starHam c true L2 (fun _ => ha2) :=
    starCap_ham_reindex hd1 hd3 a ha48
  have hE_re : Matrix.reindex e_cap e_cap
      (hermExp (graphNetHam_isHermitian V_c bL bR hbL hbR x_on) t) = E2_op := by
    rw [← hermExp_reindex_eq e_cap (graphNetHam_isHermitian V_c bL bR hbL hbR x_on)]
    exact hermExp_congr_eq (isHermitian_reindex e_cap (graphNetHam_isHermitian V_c bL bR hbL hbR x_on)) hH2 hH_re t
  constructor
  · have hlim := tendsto_graphNet_oneCopy V_c bL bR hbL hbR x_on X_c ht
    have htr_eq : ((piKronDep X_c ⊗ₖ (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) *
          hermExp (graphNetHam_isHermitian V_c bL bR hbL hbR x_on) t).trace = (X2 * E2_op).trace := by
      rw [← trace_reindex_eq e_cap, reindex_mul_eq, hX_re, hE_re]
    rw [htr_eq] at hlim
    exact hlim.congr hcn1
  · have hlim := tendsto_graphNet_twoCopy V_c bL bR hbL hbR x_on X_c ht
    dsimp only at hlim
    have htr_eq : (hermExp (graphNetHam_isHermitian V_c bL bR hbL hbR x_on) t *
          (piKronDep X_c ⊗ₖ (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) *
          hermExp (graphNetHam_isHermitian V_c bL bR hbL hbR x_on) t *
          (piKronDep X_c ⊗ₖ (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ))).trace =
        (E2_op * X2 * E2_op * X2).trace := by
      rw [← trace_reindex_eq e_cap, reindex_mul_eq, reindex_mul_eq, reindex_mul_eq, hE_re, hX_re]
    rw [htr_eq] at hlim
    exact hlim.congr hcn2

/-- **Property 2 (All-`q` Local Contraction Estimates & Exact Non-Identity Vanishing)**:
    For ANY aspect ratio `a_t ≥ 1` and `StarUnitaryData h` `S`, there exist `c_loc, C_loc > 0`
    and `a_loc0 ≥ S.a_star0` such that for ALL `I` with `|I| ≤ 3`, ALL `a ≥ a_loc0`, and ALL
    `t ∈ [a / a_t, a_t * a]`, eventually as `s → ∞`:
    given ANY `SO(3)`-invariant unit vectors `q1 : HistIdx s → ℝ` and `q2 : HistIdx (2 * s) → ℝ`
    approximating the `a`-cell open-chain boundary vectors to within `C_tm * exp(-c_tm * a)`
    (as supplied by `normTransferMat_dominant_even_bounds h (2 * a_t)`):
    1. `vecNormC (T1 γ) ≤ 4` and `vecNormC (T2 γ) ≤ 4` for all `γ : Fin 4`,
    2. `‖allQVal (T1 0) q1 - 2‖ ≤ 2 * (C_loc * exp(-c_loc * a))`,
    3. `∀ γ ≠ 0, allQVal (T1 γ) q1 = 0` (EXACT!),
    4. `∀ γ, ‖allQVal (T2 γ) q2 - 2‖ ≤ 2 * (C_loc * exp(-c_loc * a))`. -/
theorem localStar_allQVal_bounds {h : BaseTraceHyp} (S : StarUnitaryData h)
    (a_t : ℝ) (hat : 1 ≤ a_t)
    (c_tm_a C_tm_a : ℝ) (hc_tm_a : 0 < c_tm_a) (hC_tm_a : 0 < C_tm_a) :
    ∃ (c_loc C_loc : ℝ) (a_loc0 : ℕ) (ha_loc0_S : S.a_star0 ≤ a_loc0),
      0 < c_loc ∧ 0 < C_loc ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] (hd3 : Fintype.card I ≤ 3)
        (a : ℕ) (ha : a_loc0 ≤ a) (t : ℝ),
        (a : ℝ) / a_t ≤ t → t ≤ a_t * (a : ℝ) →
        have haS : S.a_star0 ≤ a := le_trans ha_loc0_S ha
        have ha1 : 1 ≤ a := le_trans (by have := S.ha_star0; omega) haS
        ∀ᶠ s : ℕ in atTop,
          let T1 : Fin 4 → (I → HistIdx s) → ℂ := fun γ =>
            ((Real.exp (t * starLocalOffset h (Fintype.card I) hd3 a) : ℝ) : ℂ) •
              gpVec (starPiece I a ha1) (localStarPauliOf S hd3 a haS γ) s t
          let T2 : Fin 4 → (I → HistIdx (2 * s)) → ℂ := fun γ =>
            ((Real.exp (2 * t * starLocalOffset h (Fintype.card I) hd3 a) : ℝ) : ℂ) •
              gpVec2 (starPiece I a ha1) (localStarPauliOf S hd3 a haS γ) s t
          let w1 : HistIdx s → ℝ :=
            Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ a *ᵥ StarJoining.freeVec s)
          let w2 : HistIdx (2 * s) → ℝ :=
            Real.exp (2 * t * boundaryEnergy h) • ((normTransferMat h (2 * s) (2 * t)) ^ a *ᵥ StarJoining.freeVec (2 * s))
          (∀ γ : Fin 4, vecNormC (T1 γ) ≤ 4 ∧ vecNormC (T2 γ) ≤ 4) ∧
          (∀ q1 : HistIdx s → ℝ,
            vecNormSqR q1 = 1 →
            (∀ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 → R.det = 1 → histRotMat s R *ᵥ q1 = q1) →
            vecNormR (w1 - q1) ≤ C_tm_a * Real.exp (-c_tm_a * (a : ℝ)) →
            ‖allQVal (T1 0) q1 - 2‖ ≤ 2 * (C_loc * Real.exp (-c_loc * (a : ℝ))) ∧
            ∀ γ : Fin 4, γ ≠ 0 → allQVal (T1 γ) q1 = 0) ∧
          (∀ q2 : HistIdx (2 * s) → ℝ,
            vecNormSqR q2 = 1 →
            vecNormR (w2 - q2) ≤ C_tm_a * Real.exp (-c_tm_a * (a : ℝ)) →
            ∀ γ : Fin 4, ‖allQVal (T2 γ) q2 - 2‖ ≤ 2 * (C_loc * Real.exp (-c_loc * (a : ℝ)))) := by
  obtain ⟨a_p1', ha_p1'16, hp1⟩ := localStar_vecNormC_bound h a_t hat
  obtain ⟨c_st, C_st, hc_st, hC_st, hst_asymp⟩ := starGroundEnergy_asymp h 1 le_rfl
  obtain ⟨C_sp, D_sp, hC_sp, hD_sp, hsp_poly⟩ := singleStar_shiftedPartFn_poly h
  -- Choose decay rate `c_loc` slower than `S.c_star`, `c_st / 2`, `c_tm_a`, and `S.g_ref / (8 * a_t)`!
  let c_loc : ℝ := min (min S.c_star (c_st / 2)) (min c_tm_a (S.g_ref / (8 * a_t)))
  have hc_loc : 0 < c_loc :=
    lt_min (lt_min S.hc_star (by positivity)) (lt_min hc_tm_a (div_pos S.hg_ref (by linarith only [hat])))
  -- Choose `C_loc` large enough to absorb all constant prefactors
  let C_loc : ℝ := 128 * (S.C_star + C_tm_a + 4)
  have hC_loc : 0 < C_loc := by
    have h1 := S.hC_star
    linarith only [h1, hC_tm_a]
  -- Choose threshold `a_loc0` large enough for every asymptotic side condition!
  obtain ⟨a_tm_sm, ha_tm_sm⟩ := exists_nat_gt (Real.log (C_tm_a + 1) / c_tm_a + 2)
  obtain ⟨a_sp_lo, ha_sp_lo⟩ := exists_nat_gt ((8 * a_t * C_sp) ^ 2 + 4)
  obtain ⟨a_st_sm, ha_st_sm⟩ := exists_nat_gt (Real.log (4 * a_t * C_st / c_st + 2) / c_st + 4)
  obtain ⟨a_sp_dec, ha_sp_dec⟩ := exists_nat_gt
    (Real.log (100 * (12 * (D_sp + 1) / (S.g_ref / (8 * a_t)) + 2) + 2) / (S.g_ref / (8 * a_t)) + 4)
  -- Simple explicit threshold for `(6 * a + 2) ^ D_sp ≤ exp((S.g_ref / (4 * a_t)) * a)`!
  -- Using `log (6 * a + 2) ≤ 4 * √a`, we just need `4 * D_sp * √a ≤ (S.g_ref / (4 * a_t)) * a`, i.e. `a ≥ (16 * a_t * D_sp / S.g_ref)^2 + 16`!
  obtain ⟨a_poly, ha_poly⟩ := exists_nat_gt ((32 * a_t * (D_sp + 1) / S.g_ref) ^ 2 + 16)
  let a_loc0 : ℕ := max (max (max S.a_star0 a_p1') (max 0 a_tm_sm))
    (max (max a_sp_lo a_st_sm) (max a_sp_dec a_poly))
  have ha_loc0_S : S.a_star0 ≤ a_loc0 :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨c_loc, C_loc, a_loc0, ha_loc0_S, hc_loc, hC_loc, ?_⟩
  intro I _ _ hd3 a ha t ht_lo ht_hi haS ha1
  have ha48 : 48 ≤ a := le_trans S.ha_star0 haS
  have ha_p1 : a_p1' ≤ a := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) ha
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos ha_pos (by linarith only [hat])) ht_lo
  -- Property 1 for all `γ : Fin 4` simultaneously via finite intersection of `atTop` filters
  have hp1_all : ∀ᶠ s : ℕ in atTop,
      ∀ γ : Fin 4,
        vecNormC (((Real.exp (t * starLocalOffset h (Fintype.card I) hd3 a) : ℝ) : ℂ) •
          gpVec (starPiece I a ha1) (localStarPauliOf S hd3 a haS γ) s t) ≤ 4 ∧
        vecNormC (((Real.exp (2 * t * starLocalOffset h (Fintype.card I) hd3 a) : ℝ) : ℂ) •
          gpVec2 (starPiece I a ha1) (localStarPauliOf S hd3 a haS γ) s t) ≤ 4 := by
    have hU := localStarUnitary_unitary S hd3 a haS
    have hfor : ∀ γ : Fin 4, ∀ᶠ s : ℕ in atTop,
        vecNormC (((Real.exp (t * starLocalOffset h (Fintype.card I) hd3 a) : ℝ) : ℂ) •
          gpVec (starPiece I a ha1) (localStarPauliOf S hd3 a haS γ) s t) ≤ 4 ∧
        vecNormC (((Real.exp (2 * t * starLocalOffset h (Fintype.card I) hd3 a) : ℝ) : ℂ) •
          gpVec2 (starPiece I a ha1) (localStarPauliOf S hd3 a haS γ) s t) ≤ 4 := fun γ =>
      hp1 hd3 a ha_p1 ha1 t ht_lo ht_hi (opNormBoundGen_localStarPauli hU.1 hU.2 γ)
    exact Filter.eventually_all.mpr hfor
  -- Exact vanishing for `γ ≠ 0` (holds for EVERY `s`!)
  have hvanish : ∀ (s : ℕ) (q1 : HistIdx s → ℝ),
      (∀ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 → R.det = 1 → histRotMat s R *ᵥ q1 = q1) →
      ∀ γ : Fin 4, γ ≠ 0 →
        allQVal (((Real.exp (t * starLocalOffset h (Fintype.card I) hd3 a) : ℝ) : ℂ) •
          gpVec (starPiece I a ha1) (localStarPauliOf S hd3 a haS γ) s t) q1 = 0 := fun s q1 hq_so3 γ hγ => by
    -- Pick an axis `α : Fin 3` with `axisHalfTurnLabelSign α γ = -1`
    have hex_α : ∃ α : Fin 3, axisHalfTurnLabelSign α γ = -1 := by
      fin_cases γ
      · exact absurd rfl hγ
      · exact ⟨1, by simp [axisHalfTurnLabelSign]⟩
      · exact ⟨0, by simp [axisHalfTurnLabelSign]⟩
      · exact ⟨0, by simp [axisHalfTurnLabelSign]⟩
    obtain ⟨α, hα⟩ := hex_α
    rw [allQVal_smul]
    have h0 : allQVal (gpVec (starPiece I a ha1) (localStarPauliOf S hd3 a haS γ) s t) q1 = 0 := by
      refine allQVal_eq_zero_of_halfTurn_odd _ q1 (histHalfTurnSign s α) ?_ ?_
      · intro u
        have hrot := hq_so3 (halfTurn3 α) (halfTurn3_so3 α).1 (halfTurn3_so3 α).2
        rw [histRotMat_halfTurn3] at hrot
        simpa [histHalfTurnMat, Matrix.mulVec_diagonal] using congrFun hrot u
      · intro g
        have hht := gpVec_localStarPauli_halfTurn a ha1
          (localStarUnitary_comm_totSpin S hd3 a haS) α γ s t g
        rw [hα] at hht
        simpa only [localStarPauliOf, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] using hht
    rw [h0, mul_zero]
  -- Split `Fintype.card I = 0` vs `1 ≤ Fintype.card I`
  by_cases hd0 : Fintype.card I = 0
  · -- Degree-0 case: `starPiece` has `H = 0`, `U = 1`, `evalTensor` is literally `Tr(pauli1 γ)` / `Tr(pauli1 γ ^ 2) = 2`!
    have : IsEmpty I := Fintype.card_eq_zero_iff.mp hd0
    have hU1 : localStarUnitary S hd3 a haS = 1 := by
      unfold localStarUnitary; rw [dite_eq_left hd0]
    have hoff0 : starLocalOffset h (Fintype.card I) hd3 a = 0 := by
      unfold starLocalOffset; rw [dite_eq_left hd0]
    have hH0 : WireTrotter.starHam I a ha1 = 0 := by
      unfold WireTrotter.starHam genPiSum
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Matrix.kronecker_zero, add_zero]
    have hE1 : ∀ s : ℕ, hermExp (starPiece I a ha1).hH (t / (s : ℝ)) = 1 := fun s => by
      change hermExp (WireTrotter.starHam_isHermitian I a ha1) (t / (s : ℝ)) = 1
      rw [hermExp_congr_eq (WireTrotter.starHam_isHermitian I a ha1) Matrix.isHermitian_zero hH0,
        hermExp_eq_matrix_exp, smul_zero, NormedSpace.exp_zero]
    have hgpProp1 : ∀ (s : ℕ) (u : I → HistIdx s), gpProp (starPiece I a ha1) s t u = 1 := fun s u => by
      unfold gpProp pieceProp
      dsimp only
      have hcard0 : Fintype.card I = 0 := hd0
      have hstep : ∀ ℓ : Fin s,
          hermExp (starPiece I a ha1).hH (t / (s : ℝ)) *
            finProd (fun r : Fin (Fintype.card I) =>
              tipAOp (starPiece I a ha1).toTimeRevPiece (t / (s : ℝ)) r (u (gpOrd I r) ℓ)) = 1 := fun ℓ => by
        rw [hE1 s, Matrix.one_mul]
        have hfp : ∀ {n : ℕ} (hn : n = 0)
            (f : Fin n → Matrix (WireTrotter.StarIdx I a) (WireTrotter.StarIdx I a) ℂ),
            finProd f = 1 := fun hn f => by subst hn; exact finProd_zero f
        exact hfp hcard0 _
      exact (finProd_congr fun ℓ => hstep ℓ).trans (by rw [finProd_const, one_pow])
    have hcard_I0 : Fintype.card (WireTrotter.StarIdx I a) = 2 := by simp [WireTrotter.StarIdx]
    filter_upwards [hp1_all] with s hs_p1
    refine ⟨hs_p1, fun q1 _ hq_so3 _ => ⟨?_, hvanish s q1 hq_so3⟩, fun q2 _ _ γ => ?_⟩
    · -- `allQVal (T1 0) q1 = 2`
      have hval : allQVal (((Real.exp (t * starLocalOffset h (Fintype.card I) hd3 a) : ℝ) : ℂ) •
          gpVec (starPiece I a ha1) (localStarPauliOf S hd3 a haS 0) s t) q1 = 2 := by
        rw [hoff0, mul_zero, Real.exp_zero, Complex.ofReal_one, one_smul]
        unfold allQVal evalTensor gpVec
        have huniq : Unique (I → HistIdx s) := ⟨⟨IsEmpty.elim this⟩, fun f => funext fun i => IsEmpty.elim this i⟩
        rw [Fintype.sum_unique]
        have hP0 : localStarPauliOf S hd3 a haS 0 = 1 :=
          localStarPauli_zero (U := localStarUnitary S hd3 a haS) (by rw [hU1]; simp)
        simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, hgpProp1,
          hP0, Matrix.trace_one, hcard_I0]
        norm_num
      rw [hval, sub_self, norm_zero]
      positivity
    · -- `allQVal (T2 γ) q2 = 2`
      have hval : allQVal (((Real.exp (2 * t * starLocalOffset h (Fintype.card I) hd3 a) : ℝ) : ℂ) •
          gpVec2 (starPiece I a ha1) (localStarPauliOf S hd3 a haS γ) s t) q2 = 2 := by
        rw [hoff0, mul_zero, Real.exp_zero, Complex.ofReal_one, one_smul]
        unfold allQVal evalTensor gpVec2
        have huniq : Unique (I → HistIdx (2 * s)) := ⟨⟨IsEmpty.elim this⟩, fun f => funext fun i => IsEmpty.elim this i⟩
        rw [Fintype.sum_unique]
        have hsq : localStarPauliOf S hd3 a haS γ * localStarPauliOf S hd3 a haS γ = 1 :=
          localStarPauli_mul_self (by rw [hU1]; simp) (by rw [hU1]; simp) γ
        simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, hgpProp1, Matrix.one_mul,
          hsq, Matrix.trace_one, hcard_I0]
        norm_num
      rw [hval, sub_self, norm_zero]
      positivity
  · -- Degree `d ∈ {1, 2, 3}` case: use `starCap_evalTensor_tendsto` + `norm_trace_exp_sub_rank2_proj_le` + `norm_evalTensor_const_sub_le`!
    have hd1 : 1 ≤ Fintype.card I := Nat.pos_of_ne_zero hd0
    let d := Fintype.card I
    let c := CenterKind.qubit d hd1 hd3
    let eI : I ≃ Fin c.deg := Fintype.equivFin I
    let L2 : Fin c.deg → ℕ := fun _ => 2 * a
    have ha2 : 1 ≤ 2 * a := by omega
    let hH2 := StarJoining.starHam_isHermitian c true L2 (fun _ => ha2)
    let E2 := hermGroundEnergy hH2
    let E_star2 : ℝ := starEnergyOffset h c true + ((d * (2 * a) : ℕ) : ℝ) * bulkEnergy h +
      (d : ℝ) * boundaryEnergy h
    have hE_star2_split : E_star2 = starLocalOffset h d hd3 a +
        (d : ℝ) * ((a : ℝ) * bulkEnergy h + boundaryEnergy h) := by
      dsimp only [E_star2]; unfold starLocalOffset; rw [dite_eq_right hd0]
      push_cast; ring
    have hA2 : (StarJoining.starHam c true L2 (fun _ => ha2) - ((E2 : ℝ) : ℂ) • 1).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
        hH2.eq, RCLike.star_def, Complex.conj_ofReal]
    let ec := starCutEquiv c L2 a (fun _ => by dsimp [L2]; omega)
    let U2 : Matrix (StarJoining.StarIdx c L2) (StarJoining.StarIdx c L2) ℂ :=
      Matrix.reindex ec.symm ec.symm
        (S.U_std d hd1 hd3 a haS ⊗ₖ (1 : Matrix (StarTailIdx c L2 a) (StarTailIdx c L2 a) ℂ))
    obtain ⟨hUs1, hUs2, _, hcard2, hgap2, hP2_idemp, hP2_tr, ω2, hω2_norm, hU2_filt⟩ :=
      S.hspec d hd1 hd3 a haS
    have hU2_1 : U2 * U2ᴴ = 1 := by
      dsimp only [U2]
      rw [← reindex_conjTranspose_eq, Matrix.conjTranspose_kronecker, conjTranspose_one,
        ← reindex_mul_eq, ← Matrix.mul_kronecker_mul, hUs1, Matrix.mul_one,
        Matrix.one_kronecker_one, reindex_one_eq]
    have hU2_2 : U2ᴴ * U2 = 1 := by
      dsimp only [U2]
      rw [← reindex_conjTranspose_eq, Matrix.conjTranspose_kronecker, conjTranspose_one,
        ← reindex_mul_eq, ← Matrix.mul_kronecker_mul, hUs2, Matrix.mul_one,
        Matrix.one_kronecker_one, reindex_one_eq]
    -- Ground energy asymptotic `|E2 - E_star2| ≤ δ` where `δ = C_st * exp(-c_st * (2 * a))`
    let δ : ℝ := C_st * Real.exp (-c_st * ((2 * a : ℕ) : ℝ))
    have hE2_diff : |E2 - E_star2| ≤ δ := by
      have hbd := hst_asymp c true L2 (fun _ => ha2)
        (fun r₁ r₂ => by dsimp [L2]; linarith) (2 * a) (fun _ => le_rfl) ⟨⟨0, hd1⟩, rfl⟩
      have hsum_eq : starEnergyOffset h c true +
            ∑ r : Fin c.deg, ((L2 r : ℝ) * bulkEnergy h + boundaryEnergy h) = E_star2 := by
        dsimp only [E_star2, L2]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        change starEnergyOffset h c true + (d : ℝ) * (((2 * a : ℕ) : ℝ) * bulkEnergy h + boundaryEnergy h) = _
        push_cast; ring
      rwa [hsum_eq] at hbd
    -- Bound `t * δ ≤ (1 / 2) * exp(-(c_st / 2) * a) ≤ (1 / 2) * exp(-c_loc * a) ≤ 1 / 2`
    have hc_loc_le_star : c_loc ≤ S.c_star := le_trans (min_le_left _ _) (min_le_left _ _)
    have hc_loc_le_st : c_loc ≤ c_st / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hc_loc_le_tm : c_loc ≤ c_tm_a := le_trans (min_le_right _ _) (min_le_left _ _)
    have hc_loc_le_gap : c_loc ≤ S.g_ref / (8 * a_t) := le_trans (min_le_right _ _) (min_le_right _ _)
    have htδ_le : t * δ ≤ (1 / 2 : ℝ) * Real.exp (-c_loc * (a : ℝ)) := by
      have ha_st : Real.log (4 * a_t * C_st / c_st + 2) / c_st < (a : ℝ) := by
        have h1 : Real.log (4 * a_t * C_st / c_st + 2) / c_st + 4 < (a : ℝ) :=
          lt_of_lt_of_le ha_st_sm (Nat.cast_le.mpr
            (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) ha))
        linarith only [h1]
      have h1 : 4 * a_t * C_st / c_st ≤ Real.exp (c_st * (a : ℝ)) := by
        have hlt : Real.log (4 * a_t * C_st / c_st + 2) < c_st * (a : ℝ) := by
          have := (div_lt_iff₀ hc_st).mp ha_st; linarith only [this]
        have he := Real.exp_le_exp.mpr hlt.le
        rw [Real.exp_log (by positivity)] at he
        linarith only [he]
      have h2 : (c_st / 2) * (a : ℝ) ≤ Real.exp ((c_st / 2) * (a : ℝ)) := by
        have := Real.add_one_le_exp ((c_st / 2) * (a : ℝ)); linarith only [this]
      have hprod : 2 * a_t * C_st * (a : ℝ) ≤ Real.exp ((3 / 2 : ℝ) * c_st * (a : ℝ)) := by
        have hm := mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
        rw [← Real.exp_add] at hm
        have hl : (4 * a_t * C_st / c_st) * ((c_st / 2) * (a : ℝ)) = 2 * a_t * C_st * (a : ℝ) := by
          field_simp [hc_st.ne']; ring
        have hr : c_st * (a : ℝ) + (c_st / 2) * (a : ℝ) = (3 / 2 : ℝ) * c_st * (a : ℝ) := by ring
        rw [hl, hr] at hm; exact hm
      have hhalf : t * δ ≤ (1 / 2 : ℝ) * Real.exp (-(c_st / 2) * (a : ℝ)) := by
        dsimp only [δ]
        have h2a : ((2 * a : ℕ) : ℝ) = 2 * (a : ℝ) := by push_cast; ring
        rw [h2a]
        calc t * (C_st * Real.exp (-c_st * (2 * (a : ℝ))))
            ≤ (a_t * (a : ℝ)) * (C_st * Real.exp (-c_st * (2 * (a : ℝ)))) :=
              mul_le_mul_of_nonneg_right ht_hi (by positivity)
          _ = (1 / 2 : ℝ) * ((2 * a_t * C_st * (a : ℝ)) * Real.exp (-c_st * (2 * (a : ℝ)))) := by ring
          _ ≤ (1 / 2 : ℝ) * (Real.exp ((3 / 2 : ℝ) * c_st * (a : ℝ)) * Real.exp (-c_st * (2 * (a : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le) (by norm_num)
          _ = (1 / 2 : ℝ) * Real.exp (-(c_st / 2) * (a : ℝ)) := by
              rw [← Real.exp_add]
              exact congrArg (fun x => (1 / 2 : ℝ) * Real.exp x) (by ring)
      exact le_trans hhalf (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith only [hc_loc_le_st, ha_pos])) (by norm_num))
    have htδ_half : t * δ ≤ 1 / 2 := by
      have he1 : Real.exp (-c_loc * (a : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith only [hc_loc, ha_pos])
      linarith only [htδ_le, he1]
    -- Bound `η₂ = exp(t * δ) * exp(-(t/2) * S.g_ref) * shiftedPartFn hH2 (t/2) ≤ 4 * exp(-c_loc * a)`
    have hη₂_le : Real.exp (t * δ) * Real.exp (-(t / 2) * S.g_ref) * shiftedPartFn hH2 (t / 2) ≤
        4 * Real.exp (-c_loc * (a : ℝ)) := by
      have ha_sqrt4 : (4 : ℝ) ≤ Real.sqrt (a : ℝ) := by
        have ha16 : (16 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 16 ≤ a)
        have h4 : (4 : ℝ) = Real.sqrt 16 := by norm_num
        rw [h4]; exact Real.sqrt_le_sqrt ha16
      have hsq_a : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) := Real.sq_sqrt ha_pos.le
      have hlog6a : Real.log (6 * (a : ℝ) + 2) ≤ 4 * Real.sqrt (a : ℝ) := by
        have h1 : 6 * (a : ℝ) + 2 ≤ Real.exp (4 * Real.sqrt (a : ℝ)) := by
          have hexp3 := Real.sum_le_exp_of_nonneg (x := 4 * Real.sqrt (a : ℝ)) (by positivity) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
            pow_zero, pow_one, div_one, zero_add] at hexp3
          norm_num at hexp3
          nlinarith only [hexp3, hsq_a, ha_sqrt4]
        calc Real.log (6 * (a : ℝ) + 2) ≤ Real.log (Real.exp (4 * Real.sqrt (a : ℝ))) :=
              Real.log_le_log (by positivity) h1
          _ = 4 * Real.sqrt (a : ℝ) := Real.log_exp _
      have hlog2a : Real.log (((2 * a : ℕ) : ℝ) + 2) + 1 ≤ 4 * Real.sqrt (a : ℝ) := by
        have hle : ((2 * a : ℕ) : ℝ) + 2 ≤ 6 * (a : ℝ) + 2 := by push_cast; linarith only [ha_pos]
        have h1 : Real.log (((2 * a : ℕ) : ℝ) + 2) ≤ 3 * Real.sqrt (a : ℝ) := by
          have h2 : ((2 * a : ℕ) : ℝ) + 2 ≤ Real.exp (3 * Real.sqrt (a : ℝ)) := by
            have hexp3 := Real.sum_le_exp_of_nonneg (x := 3 * Real.sqrt (a : ℝ)) (by positivity) 3
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
              pow_zero, pow_one, div_one, zero_add] at hexp3
            norm_num at hexp3
            push_cast
            nlinarith only [hexp3, hsq_a, ha_sqrt4]
          calc Real.log (((2 * a : ℕ) : ℝ) + 2) ≤ Real.log (Real.exp (3 * Real.sqrt (a : ℝ))) :=
                Real.log_le_log (by positivity) h2
            _ = 3 * Real.sqrt (a : ℝ) := Real.log_exp _
        linarith only [h1, ha_sqrt4]
      have ht2_sp : C_sp * (Real.log (((2 * a : ℕ) : ℝ) + 2) + 1) ≤ t / 2 := by
        have ha_gt : (8 * a_t * C_sp) ^ 2 < (a : ℝ) := by
          have h1 : (8 * a_t * C_sp) ^ 2 + 4 < (a : ℝ) :=
            lt_of_lt_of_le ha_sp_lo (Nat.cast_le.mpr
              (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) ha))
          linarith only [h1]
        have hsqrt_gt : 8 * a_t * C_sp ≤ Real.sqrt (a : ℝ) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * a_t * C_sp)]
          exact Real.sqrt_le_sqrt ha_gt.le
        have h1 : 8 * a_t * C_sp * Real.sqrt (a : ℝ) ≤ (a : ℝ) := by
          have hsq' : Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) = (a : ℝ) := Real.mul_self_sqrt ha_pos.le
          nlinarith only [hsqrt_gt, hsq', ha_sqrt4]
        have h2 : C_sp * (4 * Real.sqrt (a : ℝ)) ≤ ((a : ℝ) / a_t) / 2 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ (by linarith only [hat])]
          linarith only [h1]
        exact le_trans (mul_le_mul_of_nonneg_left hlog2a hC_sp.le) (le_trans h2 (by linarith only [ht_lo]))
      have hspf : shiftedPartFn hH2 (t / 2) ≤ 2 * (6 * (a : ℝ) + 2) ^ D_sp := by
        have h1 := hsp_poly d hd1 hd3 (2 * a) ha2 (t / 2) ht2_sp
        have h32 : 3 * ((2 * a : ℕ) : ℝ) + 2 = 6 * (a : ℝ) + 2 := by push_cast; ring
        rwa [h32] at h1
      have hpoly_exp : (6 * (a : ℝ) + 2) ^ D_sp ≤ Real.exp ((S.g_ref / (8 * a_t)) * (a : ℝ)) := by
        rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 6 * (a : ℝ) + 2)]
        refine Real.exp_le_exp.mpr ?_
        have ha_gt : (32 * a_t * (D_sp + 1) / S.g_ref) ^ 2 < (a : ℝ) := by
          have h1 : (32 * a_t * (D_sp + 1) / S.g_ref) ^ 2 + 16 < (a : ℝ) :=
            lt_of_lt_of_le ha_poly (Nat.cast_le.mpr
              (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) ha))
          linarith only [h1]
        have hsqrt_gt : 32 * a_t * (D_sp + 1) / S.g_ref ≤ Real.sqrt (a : ℝ) := by
          have hg := S.hg_ref
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 32 * a_t * (D_sp + 1) / S.g_ref)]
          exact Real.sqrt_le_sqrt ha_gt.le
        have hsq' : Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) = (a : ℝ) := Real.mul_self_sqrt ha_pos.le
        have h1 : 4 * D_sp * Real.sqrt (a : ℝ) ≤ (S.g_ref / (8 * a_t)) * (a : ℝ) := by
          have hg := S.hg_ref
          have hm : (32 * a_t * (D_sp + 1) / S.g_ref) * Real.sqrt (a : ℝ) ≤ (a : ℝ) := by
            nlinarith only [hsqrt_gt, hsq', ha_sqrt4]
          have hm2 := mul_le_mul_of_nonneg_left hm (div_pos hg (by linarith only [hat] : (0 : ℝ) < 8 * a_t)).le
          have hl : (S.g_ref / (8 * a_t)) * ((32 * a_t * (D_sp + 1) / S.g_ref) * Real.sqrt (a : ℝ)) =
              4 * (D_sp + 1) * Real.sqrt (a : ℝ) := by
            field_simp [hg.ne', (by linarith only [hat] : (a_t : ℝ) ≠ 0)]; ring
          rw [hl] at hm2
          nlinarith only [hm2, ha_sqrt4]
        calc Real.log (6 * (a : ℝ) + 2) * D_sp ≤ (4 * Real.sqrt (a : ℝ)) * D_sp :=
              mul_le_mul_of_nonneg_right hlog6a hD_sp
          _ = 4 * D_sp * Real.sqrt (a : ℝ) := by ring
          _ ≤ (S.g_ref / (8 * a_t)) * (a : ℝ) := h1
      have hexp_half_le2 : Real.exp (t * δ) ≤ 2 := by
        have h1 : Real.exp (t * δ) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr htδ_half
        have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hb := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (n := 2) (by norm_num)
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
            pow_zero, pow_one, div_one, zero_add] at hb
          have h3 := (abs_le.mp hb).2; norm_num at h3; linarith only [h3]
        linarith only [h1, h2]
      have ht_gap : -(t / 2) * S.g_ref ≤ -(4 * (S.g_ref / (8 * a_t))) * (a : ℝ) := by
        have hg := S.hg_ref
        have h1 : (a : ℝ) / (2 * a_t) ≤ t / 2 := by
          have h := div_le_div_of_nonneg_right ht_lo (by norm_num : (0 : ℝ) ≤ 2)
          rw [div_div, mul_comm a_t 2] at h; exact h
        have h2 := mul_le_mul_of_nonneg_right h1 hg.le
        have h3 : (a : ℝ) / (2 * a_t) * S.g_ref = 4 * (S.g_ref / (8 * a_t)) * (a : ℝ) := by
          field_simp [(by linarith only [hat] : (a_t : ℝ) ≠ 0)]; ring
        linarith only [h2, h3]
      calc Real.exp (t * δ) * Real.exp (-(t / 2) * S.g_ref) * shiftedPartFn hH2 (t / 2)
          ≤ 2 * Real.exp (-(4 * (S.g_ref / (8 * a_t))) * (a : ℝ)) * (2 * Real.exp ((S.g_ref / (8 * a_t)) * (a : ℝ))) := by
            refine mul_le_mul ?_ (le_trans hspf (mul_le_mul_of_nonneg_left hpoly_exp (by norm_num)))
              (shiftedPartFn_pos hH2 (t / 2)).le (by positivity)
            exact mul_le_mul hexp_half_le2 (Real.exp_le_exp.mpr ht_gap) (Real.exp_pos _).le (by norm_num)
        _ = 4 * Real.exp (-(3 * (S.g_ref / (8 * a_t))) * (a : ℝ)) := by
            have h1 : 2 * Real.exp (-(4 * (S.g_ref / (8 * a_t))) * (a : ℝ)) * (2 * Real.exp ((S.g_ref / (8 * a_t)) * (a : ℝ))) =
                4 * (Real.exp (-(4 * (S.g_ref / (8 * a_t))) * (a : ℝ)) * Real.exp ((S.g_ref / (8 * a_t)) * (a : ℝ))) := by ring
            rw [h1, ← Real.exp_add]
            exact congrArg (fun x => 4 * Real.exp x) (by ring)
        _ ≤ 4 * Real.exp (-c_loc * (a : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            have hg := S.hg_ref
            have hdiv : 0 < S.g_ref / (8 * a_t) := div_pos hg (by linarith only [hat])
            nlinarith only [hc_loc_le_gap, hdiv, ha_pos]
    -- Apply `norm_trace_exp_sub_rank2_proj_le` to `H2`
    set A2 := ((Real.exp (t * E_star2) : ℝ) : ℂ) • hermExp hH2 t
    set P2 := specFilterMat hA2 S.g_ref
    obtain ⟨hA2_tr, hA2_two⟩ :=
      norm_trace_exp_sub_rank2_proj_le hH2 S.hg_ref ht_pos.le hE2_diff hcard2 hgap2 hA2 htδ_half
    have hη_sum : 2 * (2 * t * δ) + Real.exp (t * δ) * Real.exp (-(t / 2) * S.g_ref) * shiftedPartFn hH2 (t / 2) ≤
        6 * Real.exp (-c_loc * (a : ℝ)) := by
      linarith only [htδ_le, hη₂_le]
    have hη_fac : 2 + 2 * t * δ + Real.exp (t * δ) * Real.exp (-(t / 2) * S.g_ref) * shiftedPartFn hH2 (t / 2) ≤ 7 := by
      have he1 : Real.exp (-c_loc * (a : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith only [hc_loc, ha_pos])
      linarith only [htδ_half, hη₂_le, he1]
    have hA2_tr_bd : ‖A2.trace - 2‖ ≤ 6 * Real.exp (-c_loc * (a : ℝ)) := le_trans hA2_tr hη_sum
    -- For every `γ : Fin 4`, bound `‖(A2 * X2 γ * A2 * X2 γ).trace - 2‖ ≤ (42 + 12 * S.C_star) * exp(-c_loc * a)`!
    let X2 : Fin 4 → Matrix (StarJoining.StarIdx c L2) (StarJoining.StarIdx c L2) ℂ := fun γ =>
      U2ᴴ * (pauli1 γ ⊗ₖ (1 : Matrix (StarNode c L2 → CellIdx) (StarNode c L2 → CellIdx) ℂ)) * U2
    have hX2_two_bd : ∀ γ : Fin 4, ‖(A2 * X2 γ * A2 * X2 γ).trace - 2‖ ≤
        (42 + 12 * S.C_star) * Real.exp (-c_loc * (a : ℝ)) := fun γ => by
      have hpauli_op : opNormBoundGen
          (pauli1 γ ⊗ₖ (1 : Matrix (StarNode c L2 → CellIdx) (StarNode c L2 → CellIdx) ℂ)) 1 := by
        simpa only [mul_one] using opNormBoundGen_kron (opNormBoundGen_pauli1 γ)
          (opNormBoundGen_one (ι := StarNode c L2 → CellIdx))
      have hX2_op : opNormBoundGen (X2 γ) 1 := by
        have h1 := opNormBoundGen_conj_unitary (U := U2ᴴ)
          (by rw [conjTranspose_conjTranspose]; exact hU2_2)
          (by rw [conjTranspose_conjTranspose]; exact hU2_1) hpauli_op
        simpa only [X2, conjTranspose_conjTranspose] using h1
      have h1 : ‖(A2 * X2 γ * A2 * X2 γ).trace - (P2 * X2 γ * P2 * X2 γ).trace‖ ≤
          42 * Real.exp (-c_loc * (a : ℝ)) := by
        have h := hA2_two hX2_op
        have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
        have hfac_nn : 0 ≤ 2 + 2 * t * δ + Real.exp (t * δ) * Real.exp (-(t / 2) * S.g_ref) * shiftedPartFn hH2 (t / 2) := by
          have hsp := (shiftedPartFn_pos hH2 (t / 2)).le
          have htd : 0 ≤ t * δ := mul_nonneg ht_pos.le hδ_nn
          have he1 := (Real.exp_pos (t * δ)).le
          have he2 := (Real.exp_pos (-(t / 2) * S.g_ref)).le
          have hprod : 0 ≤ Real.exp (t * δ) * Real.exp (-(t / 2) * S.g_ref) * shiftedPartFn hH2 (t / 2) :=
            mul_nonneg (mul_nonneg he1 he2) hsp
          linarith only [htd, hprod]
        calc _ ≤ _ := h
          _ ≤ (6 * Real.exp (-c_loc * (a : ℝ))) * 7 :=
              mul_le_mul hη_sum hη_fac hfac_nn (by positivity)
          _ = 42 * Real.exp (-c_loc * (a : ℝ)) := by ring
      -- Compare `(P2 * X2 γ * P2 * X2 γ).trace` with `2` via `norm_trace_rank2_proj_sub_le`!
      set P' := U2 * P2 * U2ᴴ
      set Q' := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ TransferBuffer.ketBra ω2 ω2
      set Y := pauli1 γ ⊗ₖ (1 : Matrix (StarNode c L2 → CellIdx) (StarNode c L2 → CellIdx) ℂ)
      have hP'_tr : (P2 * X2 γ * P2 * X2 γ).trace = (P' * Y * P' * Y).trace := by
        dsimp only [P', X2, Y]
        have h1' : U2 * (P2 * (U2ᴴ * Y * U2) * P2 * (U2ᴴ * Y * U2)) * U2ᴴ =
            (U2 * P2 * U2ᴴ) * Y * (U2 * P2 * U2ᴴ) * Y := by
          simp only [Matrix.mul_assoc, hU2_1, Matrix.mul_one]
        calc (P2 * (U2ᴴ * Y * U2) * P2 * (U2ᴴ * Y * U2)).trace
            = (U2 * (P2 * (U2ᴴ * Y * U2) * P2 * (U2ᴴ * Y * U2)) * U2ᴴ).trace := by
                rw [Matrix.trace_mul_comm (U2 * _) U2ᴴ, ← Matrix.mul_assoc U2ᴴ U2, hU2_2, Matrix.one_mul]
          _ = ((U2 * P2 * U2ᴴ) * Y * (U2 * P2 * U2ᴴ) * Y).trace := congrArg Matrix.trace h1'
      have hQ'_val : (Q' * Y * Q' * Y).trace = 2 := by
        dsimp only [Q', Y]
        simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, pauli1_mul_self]
        have hkb_sq : TransferBuffer.ketBra ω2 ω2 * TransferBuffer.ketBra ω2 ω2 =
            TransferBuffer.ketBra ω2 ω2 := by
          ext i j
          simp only [Matrix.mul_apply, TransferBuffer.ketBra, outer, Matrix.of_apply]
          have hsum : ∑ k, ω2 i * star (ω2 k) * (ω2 k * star (ω2 j)) =
              (ω2 i * star (ω2 j)) * ∑ k, star (ω2 k) * ω2 k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [hsum]
          have hdot : ∑ k, star (ω2 k) * ω2 k = 1 := by
            have h1' : ∑ k, star (ω2 k) * ω2 k = ((normSqG ω2 : ℝ) : ℂ) := by
              unfold normSqG; push_cast
              refine Finset.sum_congr rfl fun k _ => by
                rw [RCLike.star_def, mul_comm, Complex.mul_conj]
            rw [h1', hω2_norm]; simp
          rw [hdot, mul_one]
        rw [hkb_sq, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]
        have hkb_tr : (TransferBuffer.ketBra ω2 ω2).trace = 1 := by
          simp only [Matrix.trace, Matrix.diag, TransferBuffer.ketBra, outer, Matrix.of_apply]
          have h1' : ∑ k, ω2 k * star (ω2 k) = ((normSqG ω2 : ℝ) : ℂ) := by
            unfold normSqG; push_cast
            refine Finset.sum_congr rfl fun k _ => by rw [RCLike.star_def, Complex.mul_conj]
          rw [h1', hω2_norm]; simp
        rw [hkb_tr]; norm_num
      have hP'_herm : P'.IsHermitian := by
        dsimp only [P', P2]
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          conjTranspose_conjTranspose, (specFilterMat_isHermitian hA2 S.g_ref).eq, Matrix.mul_assoc]
      have hP'_idemp : P' * P' = P' := by
        dsimp only [P', P2]
        calc (U2 * specFilterMat hA2 S.g_ref * U2ᴴ) * (U2 * specFilterMat hA2 S.g_ref * U2ᴴ)
            = U2 * specFilterMat hA2 S.g_ref * (U2ᴴ * U2) * specFilterMat hA2 S.g_ref * U2ᴴ := by
                simp only [Matrix.mul_assoc]
          _ = U2 * (specFilterMat hA2 S.g_ref * specFilterMat hA2 S.g_ref) * U2ᴴ := by
                rw [hU2_2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U2 * specFilterMat hA2 S.g_ref * U2ᴴ := by rw [hP2_idemp]
      have hP'_trace : P'.trace = 2 := by
        dsimp only [P', P2]
        rw [Matrix.trace_mul_comm _ U2ᴴ, ← Matrix.mul_assoc, hU2_2, Matrix.one_mul, hP2_tr]
      have hQ'_herm : Q'.IsHermitian := by
        dsimp only [Q']
        rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, conjTranspose_one]
        refine congrArg ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ·) ?_
        ext i j; simp [TransferBuffer.ketBra, outer, mul_comm]
      have hQ'_idemp : Q' * Q' = Q' := by
        dsimp only [Q']
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
        refine congrArg ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ·) ?_
        ext i j
        simp only [Matrix.mul_apply, TransferBuffer.ketBra, outer, Matrix.of_apply]
        have hsum : ∑ k, ω2 i * star (ω2 k) * (ω2 k * star (ω2 j)) =
            (ω2 i * star (ω2 j)) * ∑ k, star (ω2 k) * ω2 k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsum]
        have hdot : ∑ k, star (ω2 k) * ω2 k = 1 := by
          have h1' : ∑ k, star (ω2 k) * ω2 k = ((normSqG ω2 : ℝ) : ℂ) := by
            unfold normSqG; push_cast
            refine Finset.sum_congr rfl fun k _ => by rw [RCLike.star_def, mul_comm, Complex.mul_conj]
          rw [h1', hω2_norm]; simp
        rw [hdot, mul_one]
      have hQ'_trace : Q'.trace = 2 := by
        dsimp only [Q']
        rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]
        have hkb_tr : (TransferBuffer.ketBra ω2 ω2).trace = 1 := by
          simp only [Matrix.trace, Matrix.diag, TransferBuffer.ketBra, outer, Matrix.of_apply]
          have h1' : ∑ k, ω2 k * star (ω2 k) = ((normSqG ω2 : ℝ) : ℂ) := by
            unfold normSqG; push_cast
            refine Finset.sum_congr rfl fun k _ => by rw [RCLike.star_def, Complex.mul_conj]
          rw [h1', hω2_norm]; simp
        rw [hkb_tr]; norm_num
      have h2_raw := (norm_trace_rank2_proj_sub_le hP'_herm hP'_idemp hP'_trace hQ'_herm hQ'_idemp
        hQ'_trace hU2_filt hpauli_op).2
      rw [← hP'_tr, hQ'_val] at h2_raw
      have h2 : ‖(P2 * X2 γ * P2 * X2 γ).trace - 2‖ ≤ 12 * S.C_star * Real.exp (-c_loc * (a : ℝ)) := by
        have h4le12 : 4 * (S.C_star * Real.exp (-S.c_star * (a : ℝ))) ≤
            12 * (S.C_star * Real.exp (-S.c_star * (a : ℝ))) := by
          have hnn : 0 ≤ S.C_star * Real.exp (-S.c_star * (a : ℝ)) :=
            mul_nonneg S.hC_star.le (Real.exp_pos _).le
          linarith only [hnn]
        calc _ ≤ 4 * (S.C_star * Real.exp (-S.c_star * (a : ℝ))) := h2_raw
          _ ≤ 12 * (S.C_star * Real.exp (-S.c_star * (a : ℝ))) := h4le12
          _ ≤ 12 * (S.C_star * Real.exp (-c_loc * (a : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by nlinarith only [hc_loc_le_star, ha_pos])) S.hC_star.le) (by norm_num)
          _ = 12 * S.C_star * Real.exp (-c_loc * (a : ℝ)) := by ring
      have htri : (A2 * X2 γ * A2 * X2 γ).trace - 2 =
          ((A2 * X2 γ * A2 * X2 γ).trace - (P2 * X2 γ * P2 * X2 γ).trace) +
          ((P2 * X2 γ * P2 * X2 γ).trace - 2) := by ring
      rw [htri]
      have hn := norm_add_le ((A2 * X2 γ * A2 * X2 γ).trace - (P2 * X2 γ * P2 * X2 γ).trace)
        ((P2 * X2 γ * P2 * X2 γ).trace - 2)
      linarith only [hn, h1, h2]
    -- Step 5: Combine `starCap_evalTensor_tendsto` for `γ = 0` (1-copy) and all `γ : Fin 4` (2-copy)!
    have hU_local_eq : localStarUnitary S hd3 a haS =
        Matrix.reindex (wireStarEquiv hd1 hd3 eI a).symm (wireStarEquiv hd1 hd3 eI a).symm
          (S.U_std d hd1 hd3 a haS) := by
      unfold localStarUnitary; rw [dite_eq_right hd0]
    have hlim_1 : ∀ᶠ s : ℕ in atTop,
        let T1_0 := ((Real.exp (t * starLocalOffset h d hd3 a) : ℝ) : ℂ) •
          gpVec (starPiece I a ha1) (localStarPauliOf S hd3 a haS 0) s t
        let w1 := Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ a *ᵥ StarJoining.freeVec s)
        ‖evalTensor T1_0 (fun _ => w1) - A2.trace‖ ≤ Real.exp (-c_loc * (a : ℝ)) := by
      have hcap := (starCap_evalTensor_tendsto S hd1 hd3 eI a haS 0 ht_pos.le).1
      have hX2_0 : X2 0 = 1 := by
        dsimp only [X2]
        rw [pauli1_zero, Matrix.one_kronecker_one, Matrix.mul_one, hU2_2]
      have hA2_eq_tr : ((Real.exp (t * E_star2) : ℝ) : ℂ) * (X2 0 * hermExp hH2 t).trace = A2.trace := by
        rw [hX2_0, Matrix.one_mul]; simp [A2, Matrix.trace_smul]
      have hlim_sc := hcap.const_mul ((Real.exp (t * E_star2) : ℝ) : ℂ)
      rw [hA2_eq_tr] at hlim_sc
      have hev := (Metric.tendsto_atTop.mp hlim_sc (Real.exp (-c_loc * (a : ℝ))) (Real.exp_pos _))
      rw [Filter.eventually_atTop]
      obtain ⟨N0, hN0⟩ := hev
      refine ⟨N0, fun s hs => ?_⟩
      have hdist : ‖((Real.exp (t * E_star2) : ℝ) : ℂ) *
            evalTensor (gpVec (starPiece I a ha1) (localStarPauli (localStarUnitary S hd3 a haS) 0) s t)
              (fun _ => (transferMat s t) ^ a *ᵥ freeEndVec s) - A2.trace‖ ≤ Real.exp (-c_loc * (a : ℝ)) := by
        rw [hU_local_eq]; exact (by simpa [Complex.dist_eq] using hN0 s hs : _ < _).le
      refine le_trans (le_of_eq (congrArg (fun z => ‖z - A2.trace‖) ?_)) hdist
      -- Algebraic identity matching the scalar prefactors!
      rw [evalTensor_smul]
      unfold evalTensor
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hprod_w : (∏ r : I, (((Real.exp (t * boundaryEnergy h) •
            ((normTransferMat h s t) ^ a *ᵥ StarJoining.freeVec s)) (g r) : ℝ) : ℂ)) =
          ((Real.exp (t * ((d : ℝ) * ((a : ℝ) * bulkEnergy h + boundaryEnergy h))) : ℝ) : ℂ) *
            (∏ r : I, ((((transferMat s t) ^ a *ᵥ freeEndVec s) (g r) : ℝ) : ℂ)) := by
        have hvec : ∀ u : HistIdx s,
            (Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ a *ᵥ StarJoining.freeVec s)) u =
            Real.exp (t * ((a : ℝ) * bulkEnergy h + boundaryEnergy h)) * ((transferMat s t) ^ a *ᵥ freeEndVec s) u := fun u => by
          rw [freeVec_eq_freeEndVec]; unfold normTransferMat
          rw [smul_pow, Matrix.smul_mulVec, smul_smul, Pi.smul_apply, smul_eq_mul,
            ← Real.exp_nat_mul, ← Real.exp_add]
          exact congrArg (fun x => Real.exp x * ((transferMat s t) ^ a *ᵥ freeEndVec s) u) (by ring)
        simp_rw [hvec, Complex.ofReal_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        refine congrArg (· * ∏ r : I, ((((transferMat s t) ^ a *ᵥ freeEndVec s) (g r) : ℝ) : ℂ)) ?_
        rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
        exact congrArg (fun x => ((Real.exp x : ℝ) : ℂ)) (by dsimp [d]; ring)
      rw [hprod_w]
      have hexp_split : ((Real.exp (t * E_star2) : ℝ) : ℂ) =
          ((Real.exp (t * starLocalOffset h d hd3 a) : ℝ) : ℂ) *
          ((Real.exp (t * ((d : ℝ) * ((a : ℝ) * bulkEnergy h + boundaryEnergy h))) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, hE_star2_split]
        exact congrArg (fun x => ((Real.exp x : ℝ) : ℂ)) (by ring)
      rw [hexp_split]
      unfold localStarPauliOf
      ring
    have hlim_2 : ∀ᶠ s : ℕ in atTop, ∀ γ : Fin 4,
        let T2_γ := ((Real.exp (2 * t * starLocalOffset h d hd3 a) : ℝ) : ℂ) •
          gpVec2 (starPiece I a ha1) (localStarPauliOf S hd3 a haS γ) s t
        let w2 := Real.exp (2 * t * boundaryEnergy h) •
          ((normTransferMat h (2 * s) (2 * t)) ^ a *ᵥ StarJoining.freeVec (2 * s))
        ‖evalTensor T2_γ (fun _ => w2) - (A2 * X2 γ * A2 * X2 γ).trace‖ ≤ Real.exp (-c_loc * (a : ℝ)) := by
      refine Filter.eventually_all.mpr fun γ => ?_
      have hcap := (starCap_evalTensor_tendsto S hd1 hd3 eI a haS γ ht_pos.le).2
      have hA2_eq_tr : ((Real.exp (2 * t * E_star2) : ℝ) : ℂ) *
            (hermExp hH2 t * X2 γ * hermExp hH2 t * X2 γ).trace = (A2 * X2 γ * A2 * X2 γ).trace := by
        simp only [A2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
          ← Complex.ofReal_mul, ← Real.exp_add]
        exact congrArg (fun x => ((Real.exp x : ℝ) : ℂ) * (hermExp hH2 t * X2 γ * hermExp hH2 t * X2 γ).trace) (by ring)
      have hlim_sc := hcap.const_mul ((Real.exp (2 * t * E_star2) : ℝ) : ℂ)
      rw [hA2_eq_tr] at hlim_sc
      have hev := Metric.tendsto_atTop.mp hlim_sc (Real.exp (-c_loc * (a : ℝ))) (Real.exp_pos _)
      rw [Filter.eventually_atTop]
      obtain ⟨N0, hN0⟩ := hev
      refine ⟨N0, fun s hs => ?_⟩
      have hdist : ‖((Real.exp (2 * t * E_star2) : ℝ) : ℂ) *
            evalTensor (gpVec2 (starPiece I a ha1) (localStarPauli (localStarUnitary S hd3 a haS) γ) s t)
              (fun _ => (transferMat (2 * s) (2 * t)) ^ a *ᵥ freeEndVec (2 * s)) -
            (A2 * X2 γ * A2 * X2 γ).trace‖ ≤ Real.exp (-c_loc * (a : ℝ)) := by
        rw [hU_local_eq]; exact (by simpa [Complex.dist_eq] using hN0 s hs : _ < _).le
      refine le_trans (le_of_eq (congrArg (fun z => ‖z - (A2 * X2 γ * A2 * X2 γ).trace‖) ?_)) hdist
      rw [evalTensor_smul]
      unfold evalTensor
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hprod_w : (∏ r : I, (((Real.exp (2 * t * boundaryEnergy h) •
            ((normTransferMat h (2 * s) (2 * t)) ^ a *ᵥ StarJoining.freeVec (2 * s))) (g r) : ℝ) : ℂ)) =
          ((Real.exp (2 * t * ((d : ℝ) * ((a : ℝ) * bulkEnergy h + boundaryEnergy h))) : ℝ) : ℂ) *
            (∏ r : I, ((((transferMat (2 * s) (2 * t)) ^ a *ᵥ freeEndVec (2 * s)) (g r) : ℝ) : ℂ)) := by
        have hvec : ∀ u : HistIdx (2 * s),
            (Real.exp (2 * t * boundaryEnergy h) • ((normTransferMat h (2 * s) (2 * t)) ^ a *ᵥ StarJoining.freeVec (2 * s))) u =
            Real.exp (2 * t * ((a : ℝ) * bulkEnergy h + boundaryEnergy h)) *
              ((transferMat (2 * s) (2 * t)) ^ a *ᵥ freeEndVec (2 * s)) u := fun u => by
          rw [freeVec_eq_freeEndVec]; unfold normTransferMat
          rw [smul_pow, Matrix.smul_mulVec, smul_smul, Pi.smul_apply, smul_eq_mul,
            ← Real.exp_nat_mul, ← Real.exp_add]
          exact congrArg (fun x => Real.exp x * ((transferMat (2 * s) (2 * t)) ^ a *ᵥ freeEndVec (2 * s)) u) (by ring)
        simp_rw [hvec, Complex.ofReal_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        refine congrArg (· * ∏ r : I, ((((transferMat (2 * s) (2 * t)) ^ a *ᵥ freeEndVec (2 * s)) (g r) : ℝ) : ℂ)) ?_
        rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
        exact congrArg (fun x => ((Real.exp x : ℝ) : ℂ)) (by dsimp [d]; ring)
      rw [hprod_w]
      have hexp_split : ((Real.exp (2 * t * E_star2) : ℝ) : ℂ) =
          ((Real.exp (2 * t * starLocalOffset h d hd3 a) : ℝ) : ℂ) *
          ((Real.exp (2 * t * ((d : ℝ) * ((a : ℝ) * bulkEnergy h + boundaryEnergy h))) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, hE_star2_split]
        exact congrArg (fun x => ((Real.exp x : ℝ) : ℂ)) (by ring)
      rw [hexp_split]
      unfold localStarPauliOf
      ring
    -- Helper: `C_tm_a * exp(-c_tm_a * a) ≤ 1` (so `vecNormR w ≤ 2` whenever `vecNormR (w - q) ≤ C_tm_a * exp(-c_tm_a * a)`)
    have htm_le1 : C_tm_a * Real.exp (-c_tm_a * (a : ℝ)) ≤ 1 := by
      have ha_tm : Real.log (C_tm_a + 1) / c_tm_a < (a : ℝ) := by
        have h1 : Real.log (C_tm_a + 1) / c_tm_a + 2 < (a : ℝ) :=
          lt_of_lt_of_le ha_tm_sm (Nat.cast_le.mpr
            (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) ha))
        linarith only [h1]
      have h1 : C_tm_a ≤ Real.exp (c_tm_a * (a : ℝ)) := by
        have hlt : Real.log (C_tm_a + 1) < c_tm_a * (a : ℝ) := by
          have := (div_lt_iff₀ hc_tm_a).mp ha_tm; linarith only [this]
        have he := Real.exp_le_exp.mpr hlt.le
        rw [Real.exp_log (by linarith only [hC_tm_a])] at he
        linarith only [he]
      rw [neg_mul, Real.exp_neg]
      calc C_tm_a * (Real.exp (c_tm_a * (a : ℝ)))⁻¹ ≤ Real.exp (c_tm_a * (a : ℝ)) * (Real.exp (c_tm_a * (a : ℝ)))⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_pos.mpr (Real.exp_pos _)).le
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
    have hvecNormR_tri : ∀ {H : Type} [Fintype H] (w q : H → ℝ),
        vecNormSqR q = 1 → vecNormR (w - q) ≤ 1 → vecNormR w ≤ 2 := fun w q hq hwq => by
      have hq1 : vecNormR q = 1 := by rw [vecNormR, hq, Real.sqrt_one]
      have h1 : vecNormR w ≤ vecNormR (w - q) + vecNormR q := by
        have hsq : vecNormSqR w ≤ (vecNormR (w - q) + vecNormR q) ^ 2 := by
          have hadd : w = (w - q) + q := by funext x; simp
          have hdot : (w - q) ⬝ᵥ q ≤ vecNormR (w - q) * vecNormR q := by
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset _) (w - q) q
            have hsq_dot : ((w - q) ⬝ᵥ q) ^ 2 ≤ (vecNormR (w - q) * vecNormR q) ^ 2 := by
              rw [mul_pow, vecNormR_sq, vecNormR_sq]
              exact hcs
            nlinarith only [hsq_dot, mul_nonneg (vecNormR_nonneg (w - q)) (vecNormR_nonneg q)]
          rw [vecNormSqR_eq_dotProduct]
          conv_lhs => rw [hadd]
          rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm q (w - q),
            ← vecNormSqR_eq_dotProduct, ← vecNormSqR_eq_dotProduct,
            ← vecNormR_sq (w - q), ← vecNormR_sq q]
          nlinarith only [hdot]
        rw [vecNormR]
        calc Real.sqrt (vecNormSqR w) ≤ Real.sqrt ((vecNormR (w - q) + vecNormR q) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = vecNormR (w - q) + vecNormR q := Real.sqrt_sq (add_nonneg (vecNormR_nonneg _) (vecNormR_nonneg _))
      linarith only [h1, hq1, hwq]
    -- Combine everything via `filter_upwards`!
    filter_upwards [hp1_all, hlim_1, hlim_2] with s hs_p1 hs_lim1 hs_lim2
    refine ⟨hs_p1, fun q1 hq1 hq1_so3 hw1 => ⟨?_, hvanish s q1 hq1_so3⟩, fun q2 hq2 hw2 γ => ?_⟩
    · -- 1-copy allQVal bound for `γ = 0`
      set T1_0 := ((Real.exp (t * starLocalOffset h d hd3 a) : ℝ) : ℂ) •
        gpVec (starPiece I a ha1) (localStarPauliOf S hd3 a haS 0) s t
      set w1 := Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ a *ᵥ StarJoining.freeVec s)
      have hw1_n : vecNormR w1 ≤ 2 := hvecNormR_tri w1 q1 hq1 (le_trans hw1 htm_le1)
      have hq1_n : vecNormR q1 = 1 := by rw [vecNormR, hq1, Real.sqrt_one]
      have hmax : max (vecNormR w1) (vecNormR q1) ≤ 2 := max_le hw1_n (by linarith only [hq1_n])
      have htele := norm_evalTensor_const_sub_le T1_0 w1 q1
      have hpow_le : (max (vecNormR w1) (vecNormR q1)) ^ (d - 1) ≤ 4 := by
        have hd_m1 : d - 1 ≤ 2 := by omega
        calc (max (vecNormR w1) (vecNormR q1)) ^ (d - 1)
            ≤ (2 : ℝ) ^ (d - 1) := pow_le_pow_left₀ (le_trans (vecNormR_nonneg _) (le_max_left _ _)) hmax _
          _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hd_m1
          _ = 4 := by norm_num
      have htele_bd : ‖evalTensor T1_0 (fun _ => w1) - allQVal T1_0 q1‖ ≤
          48 * C_tm_a * Real.exp (-c_loc * (a : ℝ)) := by
        have hd_r : (d : ℝ) ≤ 3 := by exact_mod_cast hd3
        have hv1 : vecNormC T1_0 ≤ 4 := (hs_p1 0).1
        have hstep1 : vecNormC T1_0 * (d : ℝ) * (max (vecNormR w1) (vecNormR q1)) ^ (d - 1) ≤ 48 := by
          have hm1 : vecNormC T1_0 * (d : ℝ) ≤ 4 * 3 :=
            mul_le_mul hv1 hd_r (Nat.cast_nonneg _) (by norm_num)
          have hm2 := mul_le_mul hm1 hpow_le (pow_nonneg (le_trans (vecNormR_nonneg _) (le_max_left _ _)) _) (by norm_num)
          linarith only [hm2]
        calc ‖evalTensor T1_0 (fun _ => w1) - allQVal T1_0 q1‖
            ≤ vecNormC T1_0 * (d : ℝ) * (max (vecNormR w1) (vecNormR q1)) ^ (d - 1) * vecNormR (w1 - q1) := htele
          _ ≤ 48 * (C_tm_a * Real.exp (-c_tm_a * (a : ℝ))) :=
              mul_le_mul hstep1 hw1 (vecNormR_nonneg _) (by norm_num)
          _ ≤ 48 * (C_tm_a * Real.exp (-c_loc * (a : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by nlinarith only [hc_loc_le_tm, ha_pos])) hC_tm_a.le) (by norm_num)
          _ = 48 * C_tm_a * Real.exp (-c_loc * (a : ℝ)) := by ring
      have htri : allQVal T1_0 q1 - 2 =
          -(evalTensor T1_0 (fun _ => w1) - allQVal T1_0 q1) +
          (evalTensor T1_0 (fun _ => w1) - A2.trace) + (A2.trace - 2) := by ring
      rw [htri]
      have hn1 := norm_add_le (-(evalTensor T1_0 (fun _ => w1) - allQVal T1_0 q1) +
        (evalTensor T1_0 (fun _ => w1) - A2.trace)) (A2.trace - 2)
      have hn2 := norm_add_le (-(evalTensor T1_0 (fun _ => w1) - allQVal T1_0 q1))
        (evalTensor T1_0 (fun _ => w1) - A2.trace)
      rw [norm_neg] at hn2
      have hcoeff : 48 * C_tm_a + 1 + 6 ≤ 2 * C_loc := by
        dsimp only [C_loc]; linarith only [S.hC_star, hC_tm_a]
      have hexp_pos := Real.exp_pos (-c_loc * (a : ℝ))
      calc ‖-(evalTensor T1_0 (fun _ => w1) - allQVal T1_0 q1) +
              (evalTensor T1_0 (fun _ => w1) - A2.trace) + (A2.trace - 2)‖
          ≤ (48 * C_tm_a + 1 + 6) * Real.exp (-c_loc * (a : ℝ)) := by
            linarith only [hn1, hn2, htele_bd, hs_lim1, hA2_tr_bd]
        _ ≤ (2 * C_loc) * Real.exp (-c_loc * (a : ℝ)) := mul_le_mul_of_nonneg_right hcoeff hexp_pos.le
        _ = 2 * (C_loc * Real.exp (-c_loc * (a : ℝ))) := by ring
    · -- 2-copy allQVal bound for every `γ : Fin 4`
      set T2_γ := ((Real.exp (2 * t * starLocalOffset h d hd3 a) : ℝ) : ℂ) •
        gpVec2 (starPiece I a ha1) (localStarPauliOf S hd3 a haS γ) s t
      set w2 := Real.exp (2 * t * boundaryEnergy h) •
        ((normTransferMat h (2 * s) (2 * t)) ^ a *ᵥ StarJoining.freeVec (2 * s))
      have hw2_n : vecNormR w2 ≤ 2 := hvecNormR_tri w2 q2 hq2 (le_trans hw2 htm_le1)
      have hq2_n : vecNormR q2 = 1 := by rw [vecNormR, hq2, Real.sqrt_one]
      have hmax : max (vecNormR w2) (vecNormR q2) ≤ 2 := max_le hw2_n (by linarith only [hq2_n])
      have htele := norm_evalTensor_const_sub_le T2_γ w2 q2
      have hpow_le : (max (vecNormR w2) (vecNormR q2)) ^ (d - 1) ≤ 4 := by
        have hd_m1 : d - 1 ≤ 2 := by omega
        calc (max (vecNormR w2) (vecNormR q2)) ^ (d - 1)
            ≤ (2 : ℝ) ^ (d - 1) := pow_le_pow_left₀ (le_trans (vecNormR_nonneg _) (le_max_left _ _)) hmax _
          _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hd_m1
          _ = 4 := by norm_num
      have htele_bd : ‖evalTensor T2_γ (fun _ => w2) - allQVal T2_γ q2‖ ≤
          48 * C_tm_a * Real.exp (-c_loc * (a : ℝ)) := by
        have hd_r : (d : ℝ) ≤ 3 := by exact_mod_cast hd3
        have hv2 : vecNormC T2_γ ≤ 4 := (hs_p1 γ).2
        have hstep1 : vecNormC T2_γ * (d : ℝ) * (max (vecNormR w2) (vecNormR q2)) ^ (d - 1) ≤ 48 := by
          have hm1 : vecNormC T2_γ * (d : ℝ) ≤ 4 * 3 :=
            mul_le_mul hv2 hd_r (Nat.cast_nonneg _) (by norm_num)
          have hm2 := mul_le_mul hm1 hpow_le (pow_nonneg (le_trans (vecNormR_nonneg _) (le_max_left _ _)) _) (by norm_num)
          linarith only [hm2]
        calc ‖evalTensor T2_γ (fun _ => w2) - allQVal T2_γ q2‖
            ≤ vecNormC T2_γ * (d : ℝ) * (max (vecNormR w2) (vecNormR q2)) ^ (d - 1) * vecNormR (w2 - q2) := htele
          _ ≤ 48 * (C_tm_a * Real.exp (-c_tm_a * (a : ℝ))) :=
              mul_le_mul hstep1 hw2 (vecNormR_nonneg _) (by norm_num)
          _ ≤ 48 * (C_tm_a * Real.exp (-c_loc * (a : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by nlinarith only [hc_loc_le_tm, ha_pos])) hC_tm_a.le) (by norm_num)
          _ = 48 * C_tm_a * Real.exp (-c_loc * (a : ℝ)) := by ring
      have htri : allQVal T2_γ q2 - 2 =
          -(evalTensor T2_γ (fun _ => w2) - allQVal T2_γ q2) +
          (evalTensor T2_γ (fun _ => w2) - (A2 * X2 γ * A2 * X2 γ).trace) +
          ((A2 * X2 γ * A2 * X2 γ).trace - 2) := by ring
      rw [htri]
      have hn1 := norm_add_le (-(evalTensor T2_γ (fun _ => w2) - allQVal T2_γ q2) +
        (evalTensor T2_γ (fun _ => w2) - (A2 * X2 γ * A2 * X2 γ).trace))
        ((A2 * X2 γ * A2 * X2 γ).trace - 2)
      have hn2 := norm_add_le (-(evalTensor T2_γ (fun _ => w2) - allQVal T2_γ q2))
        (evalTensor T2_γ (fun _ => w2) - (A2 * X2 γ * A2 * X2 γ).trace)
      rw [norm_neg] at hn2
      have hcoeff : 48 * C_tm_a + 1 + (42 + 12 * S.C_star) ≤ 2 * C_loc := by
        dsimp only [C_loc]; linarith only [S.hC_star, hC_tm_a]
      have hexp_pos := Real.exp_pos (-c_loc * (a : ℝ))
      have hs2 := hs_lim2 γ
      have hX2 := hX2_two_bd γ
      calc ‖-(evalTensor T2_γ (fun _ => w2) - allQVal T2_γ q2) +
              (evalTensor T2_γ (fun _ => w2) - (A2 * X2 γ * A2 * X2 γ).trace) +
              ((A2 * X2 γ * A2 * X2 γ).trace - 2)‖
          ≤ (48 * C_tm_a + 1 + (42 + 12 * S.C_star)) * Real.exp (-c_loc * (a : ℝ)) := by
            linarith only [hn1, hn2, htele_bd, hs2, hX2]
        _ ≤ (2 * C_loc) * Real.exp (-c_loc * (a : ℝ)) := mul_le_mul_of_nonneg_right hcoeff hexp_pos.le
        _ = 2 * (C_loc * Real.exp (-c_loc * (a : ℝ))) := by ring

end LocalContractionAndWireBounds

/-! ## Section 4: Universal Filter Approximation, Uniform Gap & `CompSpectralSpec` (Section 6.2) -/

section FilterAndUniformGap

/-! ### Part 4A: Graph Energy Offset & Normalized Contraction Identity -/

/-- Center energy offset for a qubit star of degree `d ≤ 3` (`0` for degree `0`). -/
def starCenterOffset (h : BaseTraceHyp) (d : ℕ) (hd3 : d ≤ 3) : ℝ :=
  if hd0 : d = 0 then 0
  else starEnergyOffset h (CenterKind.qubit d (Nat.pos_of_ne_zero hd0) hd3) true

lemma starLocalOffset_eq_center_add (h : BaseTraceHyp) (d : ℕ) (hd3 : d ≤ 3) (a : ℕ) :
    starLocalOffset h d hd3 a =
      starCenterOffset h d hd3 + ((d * a : ℕ) : ℝ) * bulkEnergy h := by
  unfold starLocalOffset starCenterOffset
  by_cases hd0 : d = 0
  · subst hd0; simp
  · rw [dite_eq_right hd0, dite_eq_right hd0]

/-- Reference energy offset `E_*(x)` of a degree-`≤ 3` graph with wire lengths `mLen` and intact mask `x`.
    Note `E_*(x)` is independent of the stub length `a` and affine in `x`! -/
def graphRefOffset (h : BaseTraceHyp) {N mE : ℕ} (src dst : Fin mE → Fin N)
    (mLen : Fin mE → ℕ) (hdeg : ∀ v : Fin N, Fintype.card (Inc src dst v) ≤ 3)
    (x : Fin mE → Bool) : ℝ :=
  (∑ v : Fin N, starCenterOffset h (Fintype.card (Inc src dst v)) (hdeg v)) +
  ∑ e : Fin mE, ((mLen e : ℝ) * bulkEnergy h + if x e then 0 else 2 * boundaryEnergy h)

lemma sum_card_inc_eq_two_mul {N mE : ℕ} (src dst : Fin mE → Fin N) :
    ∑ v : Fin N, Fintype.card (Inc src dst v) = 2 * mE := by
  let eInc : (Σ v : Fin N, Inc src dst v) ≃ Fin mE × Bool :=
    { toFun := fun p => p.2.1
      invFun := fun eb => ⟨if eb.2 then dst eb.1 else src eb.1, ⟨eb, rfl⟩⟩
      left_inv := fun ⟨v, ⟨⟨e, b⟩, hv⟩⟩ => by
        subst hv; rfl
      right_inv := fun ⟨e, b⟩ => rfl }
  have h1 := Fintype.card_congr eInc
  rw [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1
  omega

lemma sum_starLocalOffset_add_bridges (h : BaseTraceHyp) {N mE : ℕ} (src dst : Fin mE → Fin N)
    (mLen bL bR : Fin mE → ℕ) (a : ℕ)
    (hdeg : ∀ v : Fin N, Fintype.card (Inc src dst v) ≤ 3)
    (hsum : ∀ e : Fin mE, 2 * a + bL e + bR e = mLen e)
    (x : Fin mE → Bool) :
    (∑ v : Fin N, starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) +
      (∑ e : Fin mE, (((bL e + bR e : ℕ) : ℝ) * bulkEnergy h +
        if x e then 0 else 2 * boundaryEnergy h)) =
      graphRefOffset h src dst mLen hdeg x := by
  have hL1 : (∑ v : Fin N, starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) =
      (∑ v : Fin N, starCenterOffset h (Fintype.card (Inc src dst v)) (hdeg v)) +
      (∑ v : Fin N, ((Fintype.card (Inc src dst v) * a : ℕ) : ℝ) * bulkEnergy h) := by
    simp_rw [starLocalOffset_eq_center_add, Finset.sum_add_distrib]
  rw [hL1]
  have hstub : (∑ v : Fin N, ((Fintype.card (Inc src dst v) * a : ℕ) : ℝ) * bulkEnergy h) =
      ∑ _e : Fin mE, ((2 * a : ℕ) : ℝ) * bulkEnergy h := by
    have h1 : (∑ v : Fin N, ((Fintype.card (Inc src dst v) * a : ℕ) : ℝ) * bulkEnergy h) =
        (((∑ v : Fin N, Fintype.card (Inc src dst v)) * a : ℕ) : ℝ) * bulkEnergy h := by
      rw [← Finset.sum_mul, Finset.sum_mul]
      simp_rw [Nat.cast_mul, Nat.cast_sum, Finset.sum_mul]
    rw [h1, sum_card_inc_eq_two_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  unfold graphRefOffset
  rw [add_assoc, hstub]
  have hsum_comb :
      (∑ _e : Fin mE, ((2 * a : ℕ) : ℝ) * bulkEnergy h) +
      (∑ e : Fin mE, (((bL e + bR e : ℕ) : ℝ) * bulkEnergy h +
        if x e then 0 else 2 * boundaryEnergy h)) =
      ∑ e : Fin mE, ((mLen e : ℝ) * bulkEnergy h + if x e then 0 else 2 * boundaryEnergy h) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hm : (mLen e : ℝ) = ((2 * a : ℕ) : ℝ) + ((bL e + bR e : ℕ) : ℝ) := by
      have := hsum e; exact_mod_cast (by omega : mLen e = 2 * a + (bL e + bR e))
    rw [hm]; ring
  rw [hsum_comb]

/-- Normalized graph wire matrix at time `t` and Trotter count `s` (matching `normTransferMat`). -/
def normGraphWireMat (h : BaseTraceHyp) {mE : ℕ} (bL bR : Fin mE → ℕ)
    (x : Fin mE → Bool) (s : ℕ) (t : ℝ) (e : Fin mE) :
    Matrix (HistIdx s) (HistIdx s) ℝ :=
  if x e then (normTransferMat h s t) ^ (bL e + bR e)
  else NetworkContraction.outerR
    (Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ (bL e) *ᵥ StarJoining.freeVec s))
    (Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ (bR e) *ᵥ StarJoining.freeVec s))

lemma normGraphWireMat_eq_smul (h : BaseTraceHyp) {mE : ℕ} (bL bR : Fin mE → ℕ)
    (x : Fin mE → Bool) (s : ℕ) (t : ℝ) (e : Fin mE) :
    normGraphWireMat h bL bR x s t e =
      Real.exp (t * (((bL e + bR e : ℕ) : ℝ) * bulkEnergy h +
        if x e then 0 else 2 * boundaryEnergy h)) •
      graphWireMat bL bR x s t e := by
  unfold normGraphWireMat graphWireMat normTransferMat
  cases hx : x e
  · simp only [Bool.false_eq_true, ↓reduceIte, smul_pow, Matrix.smul_mulVec, smul_smul,
      freeVec_eq_freeEndVec]
    ext u v
    simp only [NetworkContraction.outerR, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    have hmul : Real.exp (t * boundaryEnergy h + ↑(bL e) * (t * bulkEnergy h)) *
          ((transferMat s t ^ bL e *ᵥ freeEndVec s) u) *
          (Real.exp (t * boundaryEnergy h + ↑(bR e) * (t * bulkEnergy h)) *
            ((transferMat s t ^ bR e *ᵥ freeEndVec s) v)) =
        (Real.exp (t * boundaryEnergy h + ↑(bL e) * (t * bulkEnergy h)) *
          Real.exp (t * boundaryEnergy h + ↑(bR e) * (t * bulkEnergy h))) *
        ((transferMat s t ^ bL e *ᵥ freeEndVec s) u * (transferMat s t ^ bR e *ᵥ freeEndVec s) v) := by
      ring
    rw [hmul, ← Real.exp_add]
    refine congrArg (fun z => Real.exp z * _) ?_
    push_cast; ring
  · simp only [↓reduceIte, add_zero, smul_pow, ← Real.exp_nat_mul]
    refine congrArg (fun z => Real.exp z • _) ?_
    ring

lemma contractNet_normGraph_eq (h : BaseTraceHyp) {N mE : ℕ} {src dst : Fin mE → Fin N}
    (mLen bL bR : Fin mE → ℕ) (a : ℕ)
    (hdeg : ∀ v : Fin N, Fintype.card (Inc src dst v) ≤ 3)
    (hsum : ∀ e : Fin mE, 2 * a + bL e + bR e = mLen e)
    (x : Fin mE → Bool) (s : ℕ) (t : ℝ)
    (T : ∀ v : Fin N, (Inc src dst v → HistIdx s) → ℂ) :
    ((Real.exp (t * graphRefOffset h src dst mLen hdeg x) : ℝ) : ℂ) *
      NetworkContraction.contractNet src dst T (graphWireMat bL bR x s t) =
    NetworkContraction.contractNet src dst
      (fun v => ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) • T v)
      (normGraphWireMat h bL bR x s t) := by
  unfold NetworkContraction.contractNet
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  have hT_prod : (∏ v : Fin N, (((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) • T v)
        (NetworkContraction.restrictAt src dst η v)) =
      ((Real.exp (t * ∑ v : Fin N, starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) *
        ∏ v : Fin N, T v (NetworkContraction.restrictAt src dst η v) := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, ← Complex.ofReal_prod,
      ← Real.exp_sum, Finset.mul_sum]
  have hW_prod : (∏ e : Fin mE, ((normGraphWireMat h bL bR x s t e (η e).1 (η e).2 : ℝ) : ℂ)) =
      ((Real.exp (t * ∑ e : Fin mE, (((bL e + bR e : ℕ) : ℝ) * bulkEnergy h +
          if x e then 0 else 2 * boundaryEnergy h)) : ℝ) : ℂ) *
        ∏ e : Fin mE, ((graphWireMat bL bR x s t e (η e).1 (η e).2 : ℝ) : ℂ) := by
    simp_rw [normGraphWireMat_eq_smul, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum, Finset.mul_sum]
  rw [hT_prod, hW_prod]
  have hexp_eq : ((Real.exp (t * graphRefOffset h src dst mLen hdeg x) : ℝ) : ℂ) =
      ((Real.exp (t * ∑ v : Fin N, starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) *
      ((Real.exp (t * ∑ e : Fin mE, (((bL e + bR e : ℕ) : ℝ) * bulkEnergy h +
          if x e then 0 else 2 * boundaryEnergy h)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, ← mul_add,
      sum_starLocalOffset_add_bridges h src dst mLen bL bR a hdeg hsum x]
  rw [hexp_eq]; ring

/-! ### Part 4B: Coordinate-Changed Graph Hamiltonian & 1-Copy/2-Copy Trotter Limits -/

private lemma matrix_one_congr_decEq_local {α : Type*} (d₁ d₂ : DecidableEq α) :
    @OfNat.ofNat (Matrix α α ℂ) 1 (@One.toOfNat1 _ (@Matrix.one _ ℂ d₁ _ _)) =
      @OfNat.ofNat (Matrix α α ℂ) 1 (@One.toOfNat1 _ (@Matrix.one _ ℂ d₂ _ _)) := by
  ext i j; simp [Matrix.one_apply]

private lemma hermExp_congr_decEq_local {α : Type*} [Fintype α] (d₁ d₂ : DecidableEq α)
    {H : Matrix α α ℂ} (hH : H.IsHermitian) (t : ℝ) :
    @hermExp α _ d₁ _ hH t = @hermExp α _ d₂ _ hH t := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma piKronDep_mul_local {N : ℕ}
    {κ : Fin N → Type*} [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)]
    (A B : ∀ r : Fin N, Matrix (κ r) (κ r) ℂ) :
    piKronDep A * piKronDep B = piKronDep (fun r => A r * B r) := by
  ext f g
  simp only [Matrix.mul_apply, piKronDep, Matrix.of_apply]
  have h1 : ∀ h : ∀ r, κ r, (∏ r : Fin N, A r (f r) (h r)) * (∏ r : Fin N, B r (h r) (g r)) =
      ∏ r : Fin N, (A r (f r) (h r) * B r (h r) (g r)) := fun h => by rw [← Finset.prod_mul_distrib]
  simp_rw [h1]
  exact (Fintype.prod_sum fun r x => A r (f r) x * B r x (g r)).symm

private lemma piKronDep_conjTranspose_local {N : ℕ}
    {κ : Fin N → Type*} [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)]
    (A : ∀ r : Fin N, Matrix (κ r) (κ r) ℂ) :
    (piKronDep A)ᴴ = piKronDep (fun r => (A r)ᴴ) := by
  ext f g
  simp only [Matrix.conjTranspose_apply, piKronDep, Matrix.of_apply, star_prod]

private lemma piKronDep_one_local {N : ℕ}
    {κ : Fin N → Type*} [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)] :
    piKronDep (fun r : Fin N => (1 : Matrix (κ r) (κ r) ℂ)) = 1 := by
  ext f g
  simp only [piKronDep, Matrix.of_apply, Matrix.one_apply]
  by_cases h : f = g
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ r : Fin N, f r ≠ g r := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨r, hr⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **Coordinate-Changed Active Hamiltonian & Normalized Contraction Limits**:
    For ANY degree-`≤ 3` graph `(N, lenEdges)` with edge lengths `≥ 2 * a + 2` (`a ≥ S.a_star0`),
    and ANY cut mask `x` matching `intact`, produces a unitary `V` on the active Hilbert space
    such that `H_coord := V * segsActHam * Vᴴ` (and its shifted version `H_sh := H_coord - E_*(x) • 1`)
    has 1-copy and 2-copy Pauli-string traces given by the `s → ∞` limits of the normalized
    `localStarPauliOf` + `normGraphWireMat` contractions! -/
theorem coordActHam_equiv_and_tendsto {h : BaseTraceHyp} (S : StarUnitaryData h)
    {N : ℕ} (lenEdges : List (ℕ × ℕ × ℕ))
    (a : ℕ) (haS : S.a_star0 ≤ a)
    (hvalid : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ 2 * a + 2 ≤ e.2.2)
    (hdeg : ∀ v : Fin N, Fintype.card (Inc
      (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩ : Fin N))
      (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩ : Fin N)) v) ≤ 3)
    (x : Fin lenEdges.length → Bool) (intact : List ℕ)
    (hint : ∀ e : Fin lenEdges.length, intact.contains e.val = x e) :
    let mE := lenEdges.length
    let src : Fin mE → Fin N := fun e => ⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩
    let dst : Fin mE → Fin N := fun e => ⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩
    let mLen : Fin mE → ℕ := fun e => (lenEdges[e.val]'e.isLt).2.2
    let bL : Fin mE → ℕ := fun e => cutHalfLen (mLen e) true - a
    let bR : Fin mE → ℕ := fun e => cutHalfLen (mLen e) false - a
    have ha1 : 1 ≤ a := le_trans (by have := S.ha_star0; omega) haS
    let segs := subsetSegs lenEdges (List.range N) intact
    have hval_segs : ValidSegs N segs := by
      have h' := subsetSegs_valid (edges := lenEdges) (verts := List.range N) (intact := intact)
        (fun e he => ⟨(hvalid e he).2.2.1, by have := (hvalid e he).2.2.2; omega⟩)
      simpa [List.length_range] using h'
    let H_segs := segsActHam N segs hval_segs
    let E_star := graphRefOffset h src dst mLen hdeg x
    ∃ V : Matrix (Fin (2 ^ N) × (Fin (segsTotalDiamonds segs) → CellIdx))
                 (Fin (2 ^ N) × (Fin (segsTotalDiamonds segs) → CellIdx)) ℂ,
      V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧
      let H_coord := V * H_segs * Vᴴ
      let H_sh := H_coord - ((E_star : ℝ) : ℂ) • 1
      ∀ (_hH_coord : H_coord.IsHermitian) (hH_sh : H_sh.IsHermitian) {t : ℝ}, 0 ≤ t →
        (∀ P : Fin N → Fin 4,
          Tendsto (fun s : ℕ =>
            NetworkContraction.contractNet src dst
              (fun v => ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
                gpVec (starPiece (Inc src dst v) a ha1) (localStarPauliOf S (hdeg v) a haS (P v)) s t)
              (normGraphWireMat h bL bR x s t))
            atTop
            (nhds (((pauliStr N P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
                (Fin (segsTotalDiamonds segs) → CellIdx) ℂ)) * hermExp hH_sh t).trace))) ∧
        (∀ Q : Fin N → Fin 4,
          Tendsto (fun s : ℕ =>
            NetworkContraction.contractNet src dst
              (fun v => ((Real.exp (2 * t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
                gpVec2 (starPiece (Inc src dst v) a ha1) (localStarPauliOf S (hdeg v) a haS (Q v)) s t)
              (normGraphWireMat h bL bR x (2 * s) (2 * t)))
            atTop
            (nhds ((hermExp hH_sh t *
              (pauliStr N Q ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
                (Fin (segsTotalDiamonds segs) → CellIdx) ℂ)) *
              hermExp hH_sh t *
              (pauliStr N Q ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
                (Fin (segsTotalDiamonds segs) → CellIdx) ℂ))).trace))) := by
  intro mE src dst mLen bL bR ha1 segs hval_segs H_segs E_star
  have hbL : ∀ e : Fin mE, 1 ≤ bL e := fun e => by
    have h' := (hvalid _ (List.getElem_mem e.isLt)).2.2.2; dsimp [bL, mLen, cutHalfLen]; omega
  have hbR : ∀ e : Fin mE, 1 ≤ bR e := fun e => by
    have h' := (hvalid _ (List.getElem_mem e.isLt)).2.2.2; dsimp [bR, mLen, cutHalfLen]; omega
  have hlen_sum : ∀ e : Fin mE, 2 * a + bL e + bR e = mLen e := fun e => by
    have h' := (hvalid _ (List.getElem_mem e.isLt)).2.2.2
    have hcut := cutHalfLen_add (mLen e)
    dsimp [bL, bR, mLen, cutHalfLen] at *; omega
  obtain ⟨U, hU1, hU2, hUH, hUP⟩ := starGraphNet_equiv_subsetSegs lenEdges a ha1 hvalid x intact hint
  let W_loc : Matrix (GraphNetIdx (fun v => WireTrotter.StarIdx (Inc src dst v) a) bL bR)
                     (GraphNetIdx (fun v => WireTrotter.StarIdx (Inc src dst v) a) bL bR) ℂ :=
    piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
      (fun v => localStarUnitary S (hdeg v) a haS) ⊗ₖ
      (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)
  have hW1 : W_loc * W_locᴴ = 1 := by
    dsimp only [W_loc]
    rw [Matrix.conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      piKronDep_conjTranspose_local, piKronDep_mul_local]
    have h1 : (fun v => localStarUnitary S (hdeg v) a haS * (localStarUnitary S (hdeg v) a haS)ᴴ) =
        fun v => (1 : Matrix (WireTrotter.StarIdx (Inc src dst v) a) _ ℂ) :=
      funext fun v => (localStarUnitary_unitary S (hdeg v) a haS).1
    rw [h1, piKronDep_one_local]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
  have hW2 : W_locᴴ * W_loc = 1 := by
    dsimp only [W_loc]
    rw [Matrix.conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      piKronDep_conjTranspose_local, piKronDep_mul_local]
    have h1 : (fun v => (localStarUnitary S (hdeg v) a haS)ᴴ * localStarUnitary S (hdeg v) a haS) =
        fun v => (1 : Matrix (WireTrotter.StarIdx (Inc src dst v) a) _ ℂ) :=
      funext fun v => (localStarUnitary_unitary S (hdeg v) a haS).2
    rw [h1, piKronDep_one_local]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
  let V : Matrix (Fin (2 ^ N) × (Fin (segsTotalDiamonds segs) → CellIdx))
                 (Fin (2 ^ N) × (Fin (segsTotalDiamonds segs) → CellIdx)) ℂ :=
    U * W_loc * Uᴴ
  have hV1 : V * Vᴴ = 1 := by
    dsimp only [V]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul, ← Matrix.mul_assoc W_loc W_locᴴ, hW1,
      Matrix.one_mul, hU1]
  have hV2 : Vᴴ * V = 1 := by
    dsimp only [V]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul, ← Matrix.mul_assoc W_locᴴ W_loc, hW2,
      Matrix.one_mul, hU1]
  refine ⟨V, hV1, hV2, ?_⟩
  intro H_coord H_sh hH_coord hH_sh t ht
  let U' := U * W_loc
  have hU'1 : U' * U'ᴴ = 1 := by
    dsimp only [U']
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W_loc W_locᴴ, hW1, Matrix.one_mul, hU1]
  have hU'2 : U'ᴴ * U' = 1 := by
    dsimp only [U']
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul, hW2]
  have hU'H : U' * graphNetHam (fun v => starPiece (Inc src dst v) a ha1) bL bR hbL hbR x * U'ᴴ = H_coord := by
    dsimp only [H_coord, V, U', H_segs]
    rw [← hUH]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul]
  have hU'P : ∀ P : Fin N → Fin 4,
      U' * (piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
            (fun v => localStarPauliOf S (hdeg v) a haS (P v)) ⊗ₖ
        (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) * U'ᴴ =
      pauliStr N P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
        (Fin (segsTotalDiamonds segs) → CellIdx) ℂ) := fun P => by
    let P_loc := piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
      (fun v => localStarPauliOf S (hdeg v) a haS (P v)) ⊗ₖ
      (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)
    have hconjW : W_loc * P_loc * W_locᴴ =
        piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
          (fun v => starCenterPauli (Inc src dst v) a (P v)) ⊗ₖ
          (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) := by
      dsimp only [W_loc, P_loc]
      rw [Matrix.conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
        piKronDep_conjTranspose_local, piKronDep_mul_local, piKronDep_mul_local]
      congr 1; congr 1; funext v
      unfold localStarPauliOf localStarPauli
      have hUv1 := (localStarUnitary_unitary S (hdeg v) a haS).1
      calc localStarUnitary S (hdeg v) a haS *
            ((localStarUnitary S (hdeg v) a haS)ᴴ * starCenterPauli (Inc src dst v) a (P v) *
              localStarUnitary S (hdeg v) a haS) * (localStarUnitary S (hdeg v) a haS)ᴴ
          = (localStarUnitary S (hdeg v) a haS * (localStarUnitary S (hdeg v) a haS)ᴴ) *
              starCenterPauli (Inc src dst v) a (P v) *
              (localStarUnitary S (hdeg v) a haS * (localStarUnitary S (hdeg v) a haS)ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = starCenterPauli (Inc src dst v) a (P v) := by rw [hUv1, Matrix.one_mul, Matrix.mul_one]
    have hU'P_mid : U' * P_loc * U'ᴴ =
        U * (piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
            (fun v => starCenterPauli (Inc src dst v) a (P v)) ⊗ₖ
          (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) * Uᴴ := by
      dsimp only [U']; rw [conjTranspose_mul]
      calc U * W_loc * P_loc * (W_locᴴ * Uᴴ) = U * (W_loc * P_loc * W_locᴴ) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hconjW]
    exact hU'P_mid.trans (hUP P)
  have hHg := graphNetHam_isHermitian (fun v => starPiece (Inc src dst v) a ha1) bL bR hbL hbR x
  have h1_br : @OfNat.ofNat (Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) 1
      (@One.toOfNat1 _ (@Matrix.one _ ℂ Fintype.decidablePiFintype _ _)) =
      (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) := matrix_one_congr_decEq_local _ _
  have hE_dec := hermExp_congr_decEq_local
    (Classical.decEq (GraphNetIdx (fun v => WireTrotter.StarIdx (Inc src dst v) a) bL bR))
    (@instDecidableEqProd _ _ Fintype.decidablePiFintype Fintype.decidablePiFintype) hHg t
  have hsh_exp : hermExp hH_sh t = ((Real.exp (t * E_star) : ℝ) : ℂ) • hermExp hH_coord t :=
    PauliCluster.hermExp_sub_scalar hH_coord E_star t hH_sh
  constructor
  · intro P
    have ht1 := tendsto_graphNet_oneCopy (fun v => starPiece (Inc src dst v) a ha1) bL bR hbL hbR x
      (fun v => localStarPauliOf S (hdeg v) a haS (P v)) ht
    have htr_eq : ((pauliStr N P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
            (Fin (segsTotalDiamonds segs) → CellIdx) ℂ)) * hermExp hH_coord t).trace =
        ((piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
            (fun v => localStarPauliOf S (hdeg v) a haS (P v)) ⊗ₖ
          @OfNat.ofNat (Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) 1
            (@One.toOfNat1 _ (@Matrix.one _ ℂ Fintype.decidablePiFintype _ _))) *
          @hermExp (GraphNetIdx (fun v => WireTrotter.StarIdx (Inc src dst v) a) bL bR) _
            (@instDecidableEqProd _ _ Fintype.decidablePiFintype Fintype.decidablePiFintype) _ hHg t).trace := by
      have heq := trace_hermExp_mul_conj_unitary hHg hH_coord U' hU'1 hU'2 hU'H
        (piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
          (fun v => localStarPauliOf S (hdeg v) a haS (P v)) ⊗ₖ
          (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ))
        (pauliStr N P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
          (Fin (segsTotalDiamonds segs) → CellIdx) ℂ))
        (hU'P P) t
      rw [Matrix.trace_mul_comm, heq, Matrix.trace_mul_comm]
      exact congrArg Matrix.trace (congrArg₂ (· * ·) (congrArg (_ ⊗ₖ ·) h1_br.symm) hE_dec)
    have hlim := (ht1.const_mul ((Real.exp (t * E_star) : ℝ) : ℂ)).congr fun s =>
      contractNet_normGraph_eq h mLen bL bR a hdeg hlen_sum x s t _
    have hlim_val : ((Real.exp (t * E_star) : ℝ) : ℂ) *
        ((piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
            (fun v => localStarPauliOf S (hdeg v) a haS (P v)) ⊗ₖ
          @OfNat.ofNat (Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) 1
            (@One.toOfNat1 _ (@Matrix.one _ ℂ Fintype.decidablePiFintype _ _))) *
          @hermExp (GraphNetIdx (fun v => WireTrotter.StarIdx (Inc src dst v) a) bL bR) _
            (@instDecidableEqProd _ _ Fintype.decidablePiFintype Fintype.decidablePiFintype) _ hHg t).trace =
        ((pauliStr N P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
          (Fin (segsTotalDiamonds segs) → CellIdx) ℂ)) * hermExp hH_sh t).trace := by
      rw [← htr_eq, hsh_exp, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rwa [hlim_val] at hlim
  · intro Q
    have ht2 := tendsto_graphNet_twoCopy (fun v => starPiece (Inc src dst v) a ha1) bL bR hbL hbR x
      (fun v => localStarPauliOf S (hdeg v) a haS (Q v)) ht
    dsimp only at ht2
    have htr_eq : (hermExp hH_coord t *
          (pauliStr N Q ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
            (Fin (segsTotalDiamonds segs) → CellIdx) ℂ)) *
          hermExp hH_coord t *
          (pauliStr N Q ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
            (Fin (segsTotalDiamonds segs) → CellIdx) ℂ))).trace =
        (@hermExp (GraphNetIdx (fun v => WireTrotter.StarIdx (Inc src dst v) a) bL bR) _
            (@instDecidableEqProd _ _ Fintype.decidablePiFintype Fintype.decidablePiFintype) _ hHg t *
          (piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
            (fun v => localStarPauliOf S (hdeg v) a haS (Q v)) ⊗ₖ
            @OfNat.ofNat (Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) 1
              (@One.toOfNat1 _ (@Matrix.one _ ℂ Fintype.decidablePiFintype _ _))) *
          @hermExp (GraphNetIdx (fun v => WireTrotter.StarIdx (Inc src dst v) a) bL bR) _
            (@instDecidableEqProd _ _ Fintype.decidablePiFintype Fintype.decidablePiFintype) _ hHg t *
          (piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
            (fun v => localStarPauliOf S (hdeg v) a haS (Q v)) ⊗ₖ
            @OfNat.ofNat (Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) 1
              (@One.toOfNat1 _ (@Matrix.one _ ℂ Fintype.decidablePiFintype _ _)))).trace := by
      have heq := trace_hermExp_twoCopy_conj_unitary hHg hH_coord U' hU'1 hU'2 hU'H
        (piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
          (fun v => localStarPauliOf S (hdeg v) a haS (Q v)) ⊗ₖ
          (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ))
        (piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
          (fun v => localStarPauliOf S (hdeg v) a haS (Q v)) ⊗ₖ
          (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ))
        (pauliStr N Q ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
          (Fin (segsTotalDiamonds segs) → CellIdx) ℂ))
        (pauliStr N Q ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
          (Fin (segsTotalDiamonds segs) → CellIdx) ℂ))
        (hU'P Q) (hU'P Q) t
      rw [heq]
      exact congrArg Matrix.trace
        (congrArg₂ (· * ·)
          (congrArg₂ (· * ·)
            (congrArg₂ (· * ·) hE_dec (congrArg (_ ⊗ₖ ·) h1_br.symm))
            hE_dec)
          (congrArg (_ ⊗ₖ ·) h1_br.symm))
    have hlim := (ht2.const_mul ((Real.exp (2 * t * E_star) : ℝ) : ℂ)).congr fun s =>
      contractNet_normGraph_eq h mLen bL bR a hdeg hlen_sum x (2 * s) (2 * t) _
    have hlim_val : ((Real.exp (2 * t * E_star) : ℝ) : ℂ) *
        (@hermExp (GraphNetIdx (fun v => WireTrotter.StarIdx (Inc src dst v) a) bL bR) _
            (@instDecidableEqProd _ _ Fintype.decidablePiFintype Fintype.decidablePiFintype) _ hHg t *
          (piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
            (fun v => localStarPauliOf S (hdeg v) a haS (Q v)) ⊗ₖ
            @OfNat.ofNat (Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) 1
              (@One.toOfNat1 _ (@Matrix.one _ ℂ Fintype.decidablePiFintype _ _))) *
          @hermExp (GraphNetIdx (fun v => WireTrotter.StarIdx (Inc src dst v) a) bL bR) _
            (@instDecidableEqProd _ _ Fintype.decidablePiFintype Fintype.decidablePiFintype) _ hHg t *
          (piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
            (fun v => localStarPauliOf S (hdeg v) a haS (Q v)) ⊗ₖ
            @OfNat.ofNat (Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) 1
              (@One.toOfNat1 _ (@Matrix.one _ ℂ Fintype.decidablePiFintype _ _)))).trace =
        (hermExp hH_sh t *
          (pauliStr N Q ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
            (Fin (segsTotalDiamonds segs) → CellIdx) ℂ)) *
          hermExp hH_sh t *
          (pauliStr N Q ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
            (Fin (segsTotalDiamonds segs) → CellIdx) ℂ))).trace := by
      rw [← htr_eq, hsh_exp]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
        ← Complex.ofReal_mul, ← Real.exp_add]
      exact congrArg (fun z => ((Real.exp z : ℝ) : ℂ) * _) (by ring)
    rwa [hlim_val] at hlim

/-! ### Part 4C: Shared Dominant Eigenvector & Wire Remainder Bounds -/

/-- Helper: `histHalfTurnSign s α` fixes `Real.exp (t * b) • (normTransferMat^k *ᵥ freeVec s)`. -/
lemma halfTurn_fix_normTransferMat_freeVec (h : BaseTraceHyp) (s k : ℕ) (t : ℝ) (α : Fin 3) :
    ∀ u : HistIdx s,
      histHalfTurnSign s α u *
        (Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ k *ᵥ StarJoining.freeVec s)) u =
      (Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ k *ᵥ StarJoining.freeVec s)) u := by
  have hfree : histHalfTurnMat s α *ᵥ StarJoining.freeVec s = StarJoining.freeVec s := by
    ext u
    simp only [histHalfTurnMat, Matrix.mulVec_diagonal, freeVec_eq_freeEndVec, freeEndVec]
    by_cases hu : u = freeHist s
    · subst hu
      have hs1 : histHalfTurnSign s α (freeHist s) = 1 := by simp [histHalfTurnSign, freeHist]
      simp [hs1]
    · simp [hu]
  have hcomm : histHalfTurnMat s α * normTransferMat h s t =
      normTransferMat h s t * histHalfTurnMat s α := by
    unfold normTransferMat
    rw [Matrix.mul_smul, Matrix.smul_mul, TransferParity.histHalfTurnMat_comm_transferMat]
  have hcomm_pow : ∀ n : ℕ, histHalfTurnMat s α * (normTransferMat h s t) ^ n =
      (normTransferMat h s t) ^ n * histHalfTurnMat s α := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]
  have hvec : histHalfTurnMat s α *ᵥ
      (Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ k *ᵥ StarJoining.freeVec s)) =
      Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ k *ᵥ StarJoining.freeVec s) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hcomm_pow k, ← Matrix.mulVec_mulVec, hfree]
  intro u
  have hu := congrFun hvec u
  simpa only [histHalfTurnMat, Matrix.mulVec_diagonal] using hu

/-- Helper: `traceNorm` of `(A^k).map ofReal - ketBra (ofReal ∘ q) (ofReal ∘ q)` equals
    `NetworkContraction.traceNormR (A^k - outerR q q)`. -/
lemma traceNormR_sub_outerR_eq_traceNorm {H : Type*} [Fintype H] [DecidableEq H]
    (M : Matrix H H ℝ) (q : H → ℝ) :
    NetworkContraction.traceNormR (M - NetworkContraction.outerR q q) =
      traceNorm (M.map Complex.ofReal -
        TransferBuffer.ketBra (fun u => ((q u : ℝ) : ℂ)) (fun u => ((q u : ℝ) : ℂ))) := by
  unfold NetworkContraction.traceNormR
  congr 1
  ext i j
  simp [ofRealMat, NetworkContraction.outerR, TransferBuffer.ketBra, outer]

/-- Helper: Single-time shared dominant eigenvector & wire remainder bounds for `normGraphWireMat`.
    Crucially, `(c₀, C₀, k₀)` comes from `normTransferMat_dominant_even_bounds h (8 * a_t)`,
    completely INDEPENDENT of `K_ξ ≥ 12`! -/
theorem wireRemainder_normGraph_single (h : BaseTraceHyp) (a_t : ℝ) (hat : 1 ≤ a_t)
    (c₀ C₀ : ℝ) (k₀ : ℕ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (htm₀ : ∀ (k : ℕ), k₀ ≤ k → ∀ t : ℝ, (k : ℝ) / (8 * a_t) ≤ t → t ≤ (8 * a_t) * (k : ℝ) →
      ∀ᶠ s : ℕ in atTop,
        let A := normTransferMat h s t
        let ε := C₀ * Real.exp (-c₀ * (k : ℝ))
        |(A ^ k).trace - 1| ≤ ε ∧
        |Real.exp (2 * t * boundaryEnergy h) * (StarJoining.freeVec s ⬝ᵥ (A ^ k *ᵥ StarJoining.freeVec s)) - 1| ≤ ε ∧
        ∃ (q : HistIdx s → ℝ) (lam₀ : ℝ),
          q ⬝ᵥ q = 1 ∧ 0 < q ⬝ᵥ StarJoining.freeVec s ∧ A *ᵥ q = lam₀ • q ∧ |lam₀ - 1| ≤ ε ∧
          (∀ w : HistIdx s → ℝ, A *ᵥ w = lam₀ • w → w = (q ⬝ᵥ w) • q) ∧
          StarJoining.parityOp s *ᵥ q = q ∧
          (∀ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 → R.det = 1 → histRotMat s R *ᵥ q = q) ∧
          traceNorm ((A ^ k).map Complex.ofReal -
            TransferBuffer.ketBra (fun u => ((q u : ℝ) : ℂ)) (fun u => ((q u : ℝ) : ℂ))) ≤ ε ∧
          Real.sqrt ((Real.exp (t * boundaryEnergy h) • (A ^ k *ᵥ StarJoining.freeVec s) - q) ⬝ᵥ
            (Real.exp (t * boundaryEnergy h) • (A ^ k *ᵥ StarJoining.freeVec s) - q)) ≤ ε)
    (K_ξ : ℕ) (hK : 12 ≤ K_ξ)
    (c_tm_a C_tm_a : ℝ) (k_tm_a : ℕ) (hc_tm_a : 0 < c_tm_a) (hC_tm_a : 0 < C_tm_a)
    (htm_a : ∀ (k : ℕ), k_tm_a ≤ k → ∀ t : ℝ,
      (k : ℝ) / (4 * (K_ξ : ℝ) * a_t) ≤ t → t ≤ (4 * (K_ξ : ℝ) * a_t) * (k : ℝ) →
      ∀ᶠ s : ℕ in atTop,
        let A := normTransferMat h s t
        let ε := C_tm_a * Real.exp (-c_tm_a * (k : ℝ))
        |(A ^ k).trace - 1| ≤ ε ∧
        |Real.exp (2 * t * boundaryEnergy h) * (StarJoining.freeVec s ⬝ᵥ (A ^ k *ᵥ StarJoining.freeVec s)) - 1| ≤ ε ∧
        ∃ (q : HistIdx s → ℝ) (lam₀ : ℝ),
          q ⬝ᵥ q = 1 ∧ 0 < q ⬝ᵥ StarJoining.freeVec s ∧ A *ᵥ q = lam₀ • q ∧ |lam₀ - 1| ≤ ε ∧
          (∀ w : HistIdx s → ℝ, A *ᵥ w = lam₀ • w → w = (q ⬝ᵥ w) • q) ∧
          StarJoining.parityOp s *ᵥ q = q ∧
          (∀ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 → R.det = 1 → histRotMat s R *ᵥ q = q) ∧
          traceNorm ((A ^ k).map Complex.ofReal -
            TransferBuffer.ketBra (fun u => ((q u : ℝ) : ℂ)) (fun u => ((q u : ℝ) : ℂ))) ≤ ε ∧
          Real.sqrt ((Real.exp (t * boundaryEnergy h) • (A ^ k *ᵥ StarJoining.freeVec s) - q) ⬝ᵥ
            (Real.exp (t * boundaryEnergy h) • (A ^ k *ᵥ StarJoining.freeVec s) - q)) ≤ ε) :
    ∃ L_w0 : ℕ, 24 * K_ξ ≤ L_w0 ∧
      ∀ {mE : ℕ} (mLen : Fin mE → ℕ) (x : Fin mE → Bool) (L : ℕ), L_w0 ≤ L →
        (∀ e : Fin mE, L ≤ mLen e ∧ mLen e ≤ 2 * L) →
        ∀ t : ℝ, (L : ℝ) / a_t ≤ t → t ≤ 2 * a_t * (L : ℝ) →
          let a := L / K_ξ
          let bL : Fin mE → ℕ := fun e => cutHalfLen (mLen e) true - a
          let bR : Fin mE → ℕ := fun e => cutHalfLen (mLen e) false - a
          ∀ᶠ s : ℕ in atTop,
            ∃ q : HistIdx s → ℝ,
              vecNormSqR q = 1 ∧
              StarJoining.parityOp s *ᵥ q = q ∧
              (∀ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 → R.det = 1 → histRotMat s R *ᵥ q = q) ∧
              vecNormR (Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ a *ᵥ StarJoining.freeVec s) - q) ≤
                C_tm_a * Real.exp (-c_tm_a * (a : ℝ)) ∧
              (∀ e : Fin mE,
                NetworkContraction.traceNormR (normGraphWireMat h bL bR x s t e - NetworkContraction.outerR q q) ≤
                  3 * C₀ * Real.exp (-c₀ * ((L : ℝ) / 4))) ∧
              (∀ e : Fin mE, x e = false → ∀ (α : Fin 3) (b : Bool),
                sideOddProj b (histHalfTurnSign s α)
                  (normGraphWireMat h bL bR x s t e - NetworkContraction.outerR q q) = 0) ∧
              (∀ e : Fin mE, x e = true →
                ((normTransferMat h s t) ^ (2 * ((bL e + bR e) / 2))).trace ≤ 2) := by
  obtain ⟨L_c0, hL_c0⟩ := exists_nat_gt (8 * Real.log (4 * C₀ / (c₀ / 8) + 4) / c₀ + 16)
  obtain ⟨L_c1, hL_c1⟩ := exists_nat_gt (4 * Real.log (4 * C₀ + 2) / c₀ + 16)
  obtain ⟨L_ca, hL_ca⟩ := exists_nat_gt (2 * (K_ξ : ℝ) * (Real.log (4 * C_tm_a + 2) / c_tm_a + 2))
  let L_w0 : ℕ := max (max (24 * K_ξ) (max (4 * k₀ + 24) (K_ξ * (k_tm_a + 2))))
    (max (max L_c0 L_c1) L_ca)
  refine ⟨L_w0, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro mE mLen x L hL hmLen t ht_lo ht_hi a bL bR
  have hL24K : 24 * K_ξ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLk0 : 4 * k₀ + 24 ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hLka : K_ξ * (k_tm_a + 2) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hK_pos : (0 : ℝ) < (K_ξ : ℝ) := by exact_mod_cast (by omega : 0 < K_ξ)
  -- `a` bounds
  have ha_ge_ktm : k_tm_a ≤ a := by
    dsimp [a]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < K_ξ)).mpr (by nlinarith)
  have ha_ge_half : (L : ℝ) / (2 * (K_ξ : ℝ)) ≤ (a : ℝ) := by
    have hnat : L ≤ 2 * K_ξ * a := by
      have hdiv := Nat.div_add_mod L K_ξ
      have hmod := Nat.mod_lt L (by omega : 0 < K_ξ)
      have ha1 : 1 ≤ a := by dsimp [a]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      dsimp [a] at ha1 ⊢; nlinarith
    have hr : (L : ℝ) ≤ 2 * (K_ξ : ℝ) * (a : ℝ) := by exact_mod_cast hnat
    rw [div_le_iff₀ (by positivity)]; linarith only [hr]
  have ha_le_div : (a : ℝ) ≤ (L : ℝ) / (K_ξ : ℝ) := by
    have hnat : a * K_ξ ≤ L := Nat.div_mul_le_self L K_ξ
    have hr : (a : ℝ) * (K_ξ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hnat
    exact (le_div_iff₀ hK_pos).mpr hr
  have ha_le_L : (a : ℝ) ≤ (L : ℝ) := by
    have hnat : a ≤ L := Nat.div_le_self L K_ξ
    exact_mod_cast hnat
  have hK12 : (12 : ℝ) ≤ (K_ξ : ℝ) := by exact_mod_cast hK
  have ha_t_lo : (a : ℝ) / (4 * (K_ξ : ℝ) * a_t) ≤ t := by
    have h1 : (a : ℝ) / (4 * (K_ξ : ℝ) * a_t) ≤ (L : ℝ) / a_t := by
      rw [div_le_div_iff₀ (by positivity) (by linarith only [hat])]
      have hmul : (a : ℝ) * a_t ≤ (L : ℝ) * a_t := mul_le_mul_of_nonneg_right ha_le_L (by linarith only [hat])
      have h4K : (L : ℝ) * a_t ≤ (L : ℝ) * (4 * (K_ξ : ℝ) * a_t) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hK12, hat]) hL_pos.le
      linarith only [hmul, h4K]
    exact le_trans h1 ht_lo
  have ha_t_hi : t ≤ (4 * (K_ξ : ℝ) * a_t) * (a : ℝ) := by
    have h1 : 2 * a_t * (L : ℝ) ≤ (4 * (K_ξ : ℝ) * a_t) * (a : ℝ) := by
      have h2 := (div_le_iff₀ (by positivity : 0 < 2 * (K_ξ : ℝ))).mp ha_ge_half
      nlinarith only [h2, hat]
    exact le_trans ht_hi h1
  -- Smallness bounds for `ε_a` and `L * ε_0`
  have hεa_le : C_tm_a * Real.exp (-c_tm_a * (a : ℝ)) ≤ 1 / 4 := by
    have hLgt : 2 * (K_ξ : ℝ) * (Real.log (4 * C_tm_a + 2) / c_tm_a + 2) < (L : ℝ) :=
      lt_of_lt_of_le hL_ca (Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL))
    have hagt : Real.log (4 * C_tm_a + 2) / c_tm_a < (a : ℝ) := by
      have h1 : Real.log (4 * C_tm_a + 2) / c_tm_a + 2 < (L : ℝ) / (2 * (K_ξ : ℝ)) :=
        (lt_div_iff₀ (by positivity : 0 < 2 * (K_ξ : ℝ))).mpr (by linarith only [hLgt])
      linarith only [h1, ha_ge_half]
    have hexp : 4 * C_tm_a ≤ Real.exp (c_tm_a * (a : ℝ)) := by
      have hlt : Real.log (4 * C_tm_a + 2) < c_tm_a * (a : ℝ) := by
        have := (div_lt_iff₀ hc_tm_a).mp hagt; linarith only [this]
      have he := Real.exp_le_exp.mpr hlt.le
      rw [Real.exp_log (by linarith only [hC_tm_a])] at he
      linarith only [he]
    rw [neg_mul, Real.exp_neg]
    have hpos := Real.exp_pos (c_tm_a * (a : ℝ))
    have hmul := mul_le_mul_of_nonneg_right hexp (inv_pos.mpr hpos).le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul
    linarith only [hmul]
  have hε0_le : C₀ * Real.exp (-c₀ * ((L : ℝ) / 4)) ≤ 1 / 4 := by
    have hLgt : 4 * Real.log (4 * C₀ + 2) / c₀ < (L : ℝ) := by
      have h1 : 4 * Real.log (4 * C₀ + 2) / c₀ + 16 < (L : ℝ) :=
        lt_of_lt_of_le hL_c1 (Nat.cast_le.mpr
          (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL))
      linarith only [h1]
    have hexp : 4 * C₀ ≤ Real.exp (c₀ * ((L : ℝ) / 4)) := by
      have hlt : Real.log (4 * C₀ + 2) < c₀ * ((L : ℝ) / 4) := by
        have h1 := (div_lt_iff₀ hc₀).mp hLgt; linarith only [h1]
      have he := Real.exp_le_exp.mpr hlt.le
      rw [Real.exp_log (by linarith only [hC₀])] at he
      linarith only [he]
    rw [neg_mul, Real.exp_neg]
    have hpos := Real.exp_pos (c₀ * ((L : ℝ) / 4))
    have hmul := mul_le_mul_of_nonneg_right hexp (inv_pos.mpr hpos).le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul
    linarith only [hmul]
  have hLε0_le : (L : ℝ) * (C₀ * Real.exp (-c₀ * ((L : ℝ) / 4))) ≤ 1 / 4 := by
    have hLgt : 8 * Real.log (4 * C₀ / (c₀ / 8) + 4) / c₀ < (L : ℝ) := by
      have h1 : 8 * Real.log (4 * C₀ / (c₀ / 8) + 4) / c₀ + 16 < (L : ℝ) :=
        lt_of_lt_of_le hL_c0 (Nat.cast_le.mpr
          (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL))
      linarith only [h1]
    have h1 : 4 * C₀ / (c₀ / 8) ≤ Real.exp (c₀ * (L : ℝ) / 8) := by
      have hlt : Real.log (4 * C₀ / (c₀ / 8) + 4) < c₀ * (L : ℝ) / 8 := by
        have h2 := (div_lt_iff₀ hc₀).mp hLgt; linarith only [h2]
      have he := Real.exp_le_exp.mpr hlt.le
      rw [Real.exp_log (by positivity)] at he
      linarith only [he]
    have h2 : (c₀ / 8) * (L : ℝ) ≤ Real.exp (c₀ * (L : ℝ) / 8) := by
      have := Real.add_one_le_exp (c₀ * (L : ℝ) / 8); linarith only [this]
    have hprod : 4 * C₀ * (L : ℝ) ≤ Real.exp (c₀ * ((L : ℝ) / 4)) := by
      have hm := mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
      rw [← Real.exp_add] at hm
      have hl : (4 * C₀ / (c₀ / 8)) * ((c₀ / 8) * (L : ℝ)) = 4 * C₀ * (L : ℝ) := by
        field_simp [hc₀.ne']
      have hr : c₀ * (L : ℝ) / 8 + c₀ * (L : ℝ) / 8 = c₀ * ((L : ℝ) / 4) := by ring
      rw [hl, hr] at hm; exact hm
    rw [neg_mul, Real.exp_neg]
    have hpos := Real.exp_pos (c₀ * ((L : ℝ) / 4))
    have hmul := mul_le_mul_of_nonneg_right hprod (inv_pos.mpr hpos).le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul
    linarith only [hmul]
  -- Helper: check any length `k` with `L / 4 ≤ k ≤ 2 * L` satisfies `htm₀` conditions!
  have hk_range : ∀ k : ℕ, L / 4 ≤ k → k ≤ 2 * L → (L : ℝ) / 4 ≤ (k : ℝ) →
      k₀ ≤ k ∧ (k : ℝ) / (8 * a_t) ≤ t ∧ t ≤ (8 * a_t) * (k : ℝ) := fun k hk_lo hk_hi hk_r => by
    refine ⟨by omega, ?_, ?_⟩
    · have h1 : (k : ℝ) / (8 * a_t) ≤ (L : ℝ) / a_t := by
        have hkr : (k : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hk_hi
        rw [div_le_div_iff₀ (by linarith only [hat]) (by linarith only [hat])]
        nlinarith only [hkr, hat, hL_pos]
      exact le_trans h1 ht_lo
    · have h1 : 2 * a_t * (L : ℝ) ≤ (8 * a_t) * (k : ℝ) := by nlinarith only [hk_r, hat]
      exact le_trans ht_hi h1
  -- Length bounds for `bL e`, `bR e`, `bL e + bR e`, and `2 * ((bL e + bR e) / 2)`
  have hlen_ge : ∀ e : Fin mE,
      (L / 4 ≤ bL e ∧ bL e ≤ 2 * L ∧ (L : ℝ) / 4 ≤ (bL e : ℝ)) ∧
      (L / 4 ≤ bR e ∧ bR e ≤ 2 * L ∧ (L : ℝ) / 4 ≤ (bR e : ℝ)) ∧
      (L / 4 ≤ bL e + bR e ∧ bL e + bR e ≤ 2 * L ∧ (L : ℝ) / 4 ≤ ((bL e + bR e : ℕ) : ℝ)) ∧
      (L / 4 ≤ 2 * ((bL e + bR e) / 2) ∧ 2 * ((bL e + bR e) / 2) ≤ 2 * L ∧
        (L : ℝ) / 4 ≤ ((2 * ((bL e + bR e) / 2) : ℕ) : ℝ)) := fun e => by
    obtain ⟨hm1, hm2⟩ := hmLen e
    have ha_le : a ≤ L / 12 := by
      dsimp [a]
      exact Nat.div_le_div_left hK (by omega : 0 < 12)
    have hbL_lo : L / 3 ≤ bL e := by dsimp [bL, cutHalfLen]; omega
    have hbR_lo : L / 3 ≤ bR e := by dsimp [bR, cutHalfLen]; omega
    have hbL_hi : bL e ≤ 2 * L := by dsimp [bL, cutHalfLen]; omega
    have hbR_hi : bR e ≤ 2 * L := by dsimp [bR, cutHalfLen]; omega
    have hsum_hi : bL e + bR e ≤ 2 * L := by dsimp [bL, bR, cutHalfLen]; omega
    have h4L : ∀ n : ℕ, L / 3 - 2 ≤ n → L / 4 ≤ n ∧ (L : ℝ) / 4 ≤ (n : ℝ) := fun n hn => by
      have hn4 : L ≤ 4 * n := by omega
      have hnr : (L : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hn4
      exact ⟨by omega, by linarith only [hnr]⟩
    refine ⟨⟨(h4L _ (by omega)).1, hbL_hi, (h4L _ (by omega)).2⟩,
      ⟨(h4L _ (by omega)).1, hbR_hi, (h4L _ (by omega)).2⟩,
      ⟨(h4L _ (by omega)).1, hsum_hi, (h4L _ (by omega)).2⟩,
      ⟨(h4L _ (by omega)).1, by omega, (h4L _ (by omega)).2⟩⟩
  -- Intersect the finitely many `atTop` filters!
  have hev_a := htm_a a ha_ge_ktm t ha_t_lo ha_t_hi
  have hev_edges : ∀ᶠ s : ℕ in atTop, ∀ e : Fin mE,
      let A := normTransferMat h s t
      let ε_bL := C₀ * Real.exp (-c₀ * (bL e : ℝ))
      let ε_bR := C₀ * Real.exp (-c₀ * (bR e : ℝ))
      let ε_sum := C₀ * Real.exp (-c₀ * ((bL e + bR e : ℕ) : ℝ))
      let ke := 2 * ((bL e + bR e) / 2)
      let ε_ke := C₀ * Real.exp (-c₀ * (ke : ℝ))
      |(A ^ ke).trace - 1| ≤ ε_ke ∧
      (∃ (qL : HistIdx s → ℝ) (lamL : ℝ),
        qL ⬝ᵥ qL = 1 ∧ 0 < qL ⬝ᵥ StarJoining.freeVec s ∧ A *ᵥ qL = lamL • qL ∧ |lamL - 1| ≤ ε_bL ∧
        Real.sqrt ((Real.exp (t * boundaryEnergy h) • (A ^ bL e *ᵥ StarJoining.freeVec s) - qL) ⬝ᵥ
          (Real.exp (t * boundaryEnergy h) • (A ^ bL e *ᵥ StarJoining.freeVec s) - qL)) ≤ ε_bL) ∧
      (∃ (qR : HistIdx s → ℝ) (lamR : ℝ),
        qR ⬝ᵥ qR = 1 ∧ 0 < qR ⬝ᵥ StarJoining.freeVec s ∧ A *ᵥ qR = lamR • qR ∧ |lamR - 1| ≤ ε_bR ∧
        Real.sqrt ((Real.exp (t * boundaryEnergy h) • (A ^ bR e *ᵥ StarJoining.freeVec s) - qR) ⬝ᵥ
          (Real.exp (t * boundaryEnergy h) • (A ^ bR e *ᵥ StarJoining.freeVec s) - qR)) ≤ ε_bR) ∧
      (∃ (qS : HistIdx s → ℝ) (lamS : ℝ),
        qS ⬝ᵥ qS = 1 ∧ 0 < qS ⬝ᵥ StarJoining.freeVec s ∧ A *ᵥ qS = lamS • qS ∧ |lamS - 1| ≤ ε_sum ∧
        traceNorm ((A ^ (bL e + bR e)).map Complex.ofReal -
          TransferBuffer.ketBra (fun u => ((qS u : ℝ) : ℂ)) (fun u => ((qS u : ℝ) : ℂ))) ≤ ε_sum) := by
    refine Filter.eventually_all.mpr fun e => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hlen_ge e
    have hL1 := hk_range _ h1.1 h1.2.1 h1.2.2
    have hL2 := hk_range _ h2.1 h2.2.1 h2.2.2
    have hL3 := hk_range _ h3.1 h3.2.1 h3.2.2
    have hL4 := hk_range _ h4.1 h4.2.1 h4.2.2
    filter_upwards [htm₀ _ hL1.1 t hL1.2.1 hL1.2.2, htm₀ _ hL2.1 t hL2.2.1 hL2.2.2,
      htm₀ _ hL3.1 t hL3.2.1 hL3.2.2, htm₀ _ hL4.1 t hL4.2.1 hL4.2.2] with s hs1 hs2 hs3 hs4
    obtain ⟨qL, lamL, hqL1, hqL2, hqL3, hqL4, _, _, _, _, hqL9⟩ := hs1.2.2
    obtain ⟨qR, lamR, hqR1, hqR2, hqR3, hqR4, _, _, _, _, hqR9⟩ := hs2.2.2
    obtain ⟨qS, lamS, hqS1, hqS2, hqS3, hqS4, _, _, _, hqS8, _⟩ := hs3.2.2
    exact ⟨hs4.1, ⟨qL, lamL, hqL1, hqL2, hqL3, hqL4, hqL9⟩,
      ⟨qR, lamR, hqR1, hqR2, hqR3, hqR4, hqR9⟩, ⟨qS, lamS, hqS1, hqS2, hqS3, hqS4, hqS8⟩⟩
  filter_upwards [hev_a, hev_edges] with s hsa hse
  obtain ⟨q, lam, hq1, hqf, hqeig, _, hquniq, hqpar, hqso3, hqrem, hqw_a⟩ := hsa.2.2
  have hA_symm : (normTransferMat h s t).IsSymm := by
    unfold normTransferMat
    rw [Matrix.IsSymm, Matrix.transpose_smul, (transferMat_isSymm s t).eq]
  have hqrem' : NetworkContraction.traceNormR ((normTransferMat h s t) ^ a - NetworkContraction.outerR q q) ≤ 1 / 4 := by
    rw [traceNormR_sub_outerR_eq_traceNorm]; exact le_trans hqrem hεa_le
  -- Uniqueness helper: any `(q', lam')` with `|lam' - 1| ≤ C₀ * exp(-c₀ * (L / 4))` equals `q`!
  have hq_eq_of : ∀ (q' : HistIdx s → ℝ) (lam' : ℝ),
      q' ⬝ᵥ q' = 1 → 0 < q' ⬝ᵥ StarJoining.freeVec s →
      normTransferMat h s t *ᵥ q' = lam' • q' →
      |lam' - 1| ≤ C₀ * Real.exp (-c₀ * ((L : ℝ) / 4)) → q' = q := fun q' lam' h1 h2 h3 h4 => by
    have hlam'_ge : (1 / 2 : ℝ) ≤ |lam'| ^ a := by
      have hlam_lo : 1 - C₀ * Real.exp (-c₀ * ((L : ℝ) / 4)) ≤ |lam'| := by
        have hlo : 1 - C₀ * Real.exp (-c₀ * ((L : ℝ) / 4)) ≤ lam' := by linarith [(abs_le.mp h4).1]
        exact le_trans hlo (le_abs_self lam')
      have hneg1 : (-2 : ℝ) ≤ -(C₀ * Real.exp (-c₀ * ((L : ℝ) / 4))) := by linarith only [hε0_le]
      have hbern := one_add_mul_le_pow hneg1 a
      have ha_mul : (a : ℝ) * (C₀ * Real.exp (-c₀ * ((L : ℝ) / 4))) ≤ 1 / 4 :=
        le_trans (mul_le_mul_of_nonneg_right ha_le_L (by positivity)) hLε0_le
      calc (1 / 2 : ℝ) ≤ 1 + (a : ℝ) * -(C₀ * Real.exp (-c₀ * ((L : ℝ) / 4))) := by linarith only [ha_mul]
        _ ≤ (1 + -(C₀ * Real.exp (-c₀ * ((L : ℝ) / 4)))) ^ a := hbern
        _ = (1 - C₀ * Real.exp (-c₀ * ((L : ℝ) / 4))) ^ a := by ring
        _ ≤ |lam'| ^ a := pow_le_pow_left₀ (by linarith only [hε0_le]) hlam_lo a
    exact normTransferMat_leading_vec_unique hA_symm hq1 h1 hqf h2 hqeig h3 hquniq hqrem' hlam'_ge
  have hq_ht : ∀ (α : Fin 3) (u : HistIdx s), histHalfTurnSign s α u * q u = q u := fun α u => by
    have hrot := hqso3 (halfTurn3 α) (halfTurn3_so3 α).1 (halfTurn3_so3 α).2
    rw [histRotMat_halfTurn3] at hrot
    simpa [histHalfTurnMat, Matrix.mulVec_diagonal] using congrFun hrot u
  refine ⟨q, by rwa [vecNormSqR_eq_dotProduct], hqpar, hqso3, ?_, ?_, ?_, ?_⟩
  · simpa [vecNormR, vecNormSqR_eq_dotProduct] using hqw_a
  · intro e
    obtain ⟨_, ⟨qL, lamL, hqL1, hqL2, hqL3, hqL4, hqL9⟩,
      ⟨qR, lamR, hqR1, hqR2, hqR3, hqR4, hqR9⟩,
      ⟨qS, lamS, hqS1, hqS2, hqS3, hqS4, hqS8⟩⟩ := hse e
    obtain ⟨hl1, hl2, hl3, _⟩ := hlen_ge e
    have hε_le : ∀ {r : ℝ}, (L : ℝ) / 4 ≤ r →
        C₀ * Real.exp (-c₀ * r) ≤ C₀ * Real.exp (-c₀ * ((L : ℝ) / 4)) := fun hr =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hc₀, hr])) hC₀.le
    unfold normGraphWireMat
    cases hxe : x e
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hqL_eq : qL = q := hq_eq_of qL lamL hqL1 hqL2 hqL3 (le_trans hqL4 (hε_le hl1.2.2))
      have hqR_eq : qR = q := hq_eq_of qR lamR hqR1 hqR2 hqR3 (le_trans hqR4 (hε_le hl2.2.2))
      rw [hqL_eq] at hqL9; rw [hqR_eq] at hqR9
      have hwL : vecNormR (Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ bL e *ᵥ StarJoining.freeVec s) - q) ≤
          C₀ * Real.exp (-c₀ * ((L : ℝ) / 4)) :=
        le_trans (by simpa [vecNormR, vecNormSqR_eq_dotProduct] using hqL9) (hε_le hl1.2.2)
      have hwR : vecNormR (Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ bR e *ᵥ StarJoining.freeVec s) - q) ≤
          C₀ * Real.exp (-c₀ * ((L : ℝ) / 4)) :=
        le_trans (by simpa [vecNormR, vecNormSqR_eq_dotProduct] using hqR9) (hε_le hl2.2.2)
      have hcut := (wireRemainder_cut_bounds (S := histHalfTurnSign s 0) (by rwa [vecNormSqR_eq_dotProduct])
        (by linarith only [hε0_le]) hwL hwR (hq_ht 0)
        (halfTurn_fix_normTransferMat_freeVec h s (bL e) t 0)
        (halfTurn_fix_normTransferMat_freeVec h s (bR e) t 0)).1
      linarith only [hcut]
    · simp only [↓reduceIte]
      have hqS_eq : qS = q := hq_eq_of qS lamS hqS1 hqS2 hqS3 (le_trans hqS4 (hε_le hl3.2.2))
      rw [hqS_eq] at hqS8
      rw [traceNormR_sub_outerR_eq_traceNorm]
      have h1 := le_trans hqS8 (hε_le hl3.2.2)
      have hnn : 0 ≤ C₀ * Real.exp (-c₀ * ((L : ℝ) / 4)) := by positivity
      linarith only [h1, hnn]
  · intro e hxe α b
    unfold normGraphWireMat
    rw [hxe]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hwL := halfTurn_fix_normTransferMat_freeVec h s (bL e) t α
    have hwR := halfTurn_fix_normTransferMat_freeVec h s (bR e) t α
    -- `sideOddProj` vanishes identically on `outerR wL wR - outerR q q` whenever `q, wL, wR` are even!
    set wL := Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ bL e *ᵥ StarJoining.freeVec s)
    set wR := Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ bR e *ᵥ StarJoining.freeVec s)
    have h1 : wL = q + (wL - q) := by funext u; simp
    have h2 : wR = q + (wR - q) := by funext u; simp
    conv_lhs => rw [h1, h2]
    exact sideOddProj_cutWire_eq_zero b (hq_ht α)
      (fun u => by simp only [Pi.sub_apply]; linarith [hwL u, hq_ht α u])
      (fun u => by simp only [Pi.sub_apply]; linarith [hwR u, hq_ht α u])
  · intro e _
    obtain ⟨hke, _, _, _⟩ := hse e
    obtain ⟨_, _, _, hl4⟩ := hlen_ge e
    have h1 : C₀ * Real.exp (-c₀ * ((2 * ((bL e + bR e) / 2) : ℕ) : ℝ)) ≤
        C₀ * Real.exp (-c₀ * ((L : ℝ) / 4)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hc₀, hl4.2.2])) hC₀.le
    linarith [(abs_le.mp hke).2, h1, hε0_le]

/-! ### Part 4D: Universal Filter Approximation & Log-Trace Bounds -/

/-- Helper: `(1 + x)^N * (1 + y)^m - 1 ≤ 2 * (N * x + m * y)` when `0 ≤ x, y` and `N * x + m * y ≤ 1 / 2`. -/
private lemma prod_one_add_pow_sub_one_le {N m : ℕ} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hsm : (N : ℝ) * x + (m : ℝ) * y ≤ 1 / 2) :
    (1 + x) ^ N * (1 + y) ^ m - 1 ≤ 2 * ((N : ℝ) * x + (m : ℝ) * y) := by
  have h1 : (1 + x) ^ N ≤ Real.exp ((N : ℝ) * x) := by
    calc (1 + x) ^ N ≤ (Real.exp x) ^ N := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) N
      _ = Real.exp ((N : ℝ) * x) := (Real.exp_nat_mul x N).symm
  have h2 : (1 + y) ^ m ≤ Real.exp ((m : ℝ) * y) := by
    calc (1 + y) ^ m ≤ (Real.exp y) ^ m := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp y]) m
      _ = Real.exp ((m : ℝ) * y) := (Real.exp_nat_mul y m).symm
  have hprod : (1 + x) ^ N * (1 + y) ^ m ≤ Real.exp ((N : ℝ) * x + (m : ℝ) * y) := by
    rw [Real.exp_add]
    exact mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
  set u := (N : ℝ) * x + (m : ℝ) * y
  have hu_nn : 0 ≤ u := by positivity
  have hexp_le : Real.exp u - 1 ≤ 2 * u := by
    have hq := Real.exp_bound (x := u) (by rw [abs_of_nonneg hu_nn]; linarith only [hsm]) (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      pow_zero, pow_one, div_one, zero_add] at hq
    norm_num at hq
    have hupper := (abs_le.mp hq).2
    nlinarith only [hupper, hu_nn, hsm]
  linarith only [hprod, hexp_le]

set_option backward.isDefEq.respectTransparency false in
/-- **Universal Filter Approximation & Log-Trace Theorem from Contraction Limits (Section 6.2)**:
    For ANY `StarUnitaryData h` `S`, aspect ratio `a_t ≥ 1`, and stub inverse fraction `K_ξ ≥ 12`,
    there exist `c_net > 0` and `C_L ≥ 24 * K_ξ * (S.a_star0 + 2)` such that for EVERY max-degree-3
    graph `(N, lenEdges)` (`N ≥ 1`, wire lengths `m_e ∈ [L, 2 L]`, `L ≥ C_L * (log (N + 2) + 1)`),
    ANY cut mask `x`, ANY Hermitian `H_sh` on `Fin (2^N) × α` whose 1-copy and 2-copy Pauli traces
    at `t ∈ [L / a_t, a_t * L]` are the `s → ∞` limits of the normalized `localStarPauliOf` +
    `normGraphWireMat` contractions (with `a = L / K_ξ`):
    letting `ε := 24 * exp(-c_net * L)`:
    1. `ε ≤ 1 / 16`,
    2. `|(hermExp hH_sh t).trace.re / 2^N - 1| ≤ ε`,
    3. `opNormBoundGen (partialTraceRight (hermExp hH_sh t) - 1) ε`,
    4. `∃ ω, normSqG ω = 1 ∧ opNormBoundGen (hermExp hH_sh t - 1 ⊗ₖ ketBra ω ω) ε`! -/
theorem filter_and_log_bounds_of_tendsto {h : BaseTraceHyp} (S : StarUnitaryData h)
    (a_t : ℝ) (hat : 1 ≤ a_t) (K_ξ : ℕ) (hK : 12 ≤ K_ξ) :
    ∃ (c_net C_L : ℝ), 0 < c_net ∧
      (24 * (K_ξ : ℝ) * ((S.a_star0 : ℝ) + 2)) ≤ C_L ∧
      ∀ {N : ℕ} (_hN : 1 ≤ N) (lenEdges : List (ℕ × ℕ × ℕ)) (L : ℕ)
        (hL_C : C_L * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ))
        (hvalid : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ L ≤ e.2.2 ∧ e.2.2 ≤ 2 * L),
        let mE := lenEdges.length
        let src : Fin mE → Fin N := fun e => ⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩
        let dst : Fin mE → Fin N := fun e => ⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩
        let mLen : Fin mE → ℕ := fun e => (lenEdges[e.val]'e.isLt).2.2
        let a := L / K_ξ
        let bL : Fin mE → ℕ := fun e => cutHalfLen (mLen e) true - a
        let bR : Fin mE → ℕ := fun e => cutHalfLen (mLen e) false - a
        ∀ (hdeg : ∀ v : Fin N, Fintype.card (Inc src dst v) ≤ 3)
          (haS : S.a_star0 ≤ a)
          (x : Fin mE → Bool)
          {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
          {H_sh : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH_sh : H_sh.IsHermitian)
          {t : ℝ}, (L : ℝ) / a_t ≤ t → t ≤ a_t * (L : ℝ) →
          have ha1 : 1 ≤ a := le_trans (by have := S.ha_star0; omega) haS
          (∀ P : Fin N → Fin 4,
            Tendsto (fun s : ℕ =>
              NetworkContraction.contractNet src dst
                (fun v => ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
                  gpVec (starPiece (Inc src dst v) a ha1) (localStarPauliOf S (hdeg v) a haS (P v)) s t)
                (normGraphWireMat h bL bR x s t))
              atTop
              (nhds (((pauliStr N P ⊗ₖ (1 : Matrix α α ℂ)) * hermExp hH_sh t).trace))) →
          (∀ Q : Fin N → Fin 4,
            Tendsto (fun s : ℕ =>
              NetworkContraction.contractNet src dst
                (fun v => ((Real.exp (2 * t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
                  gpVec2 (starPiece (Inc src dst v) a ha1) (localStarPauliOf S (hdeg v) a haS (Q v)) s t)
                (normGraphWireMat h bL bR x (2 * s) (2 * t)))
              atTop
              (nhds ((hermExp hH_sh t * (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ)) *
                hermExp hH_sh t * (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ))).trace))) →
          let ε := 24 * Real.exp (-c_net * (L : ℝ))
          ε ≤ 1 / 16 ∧
          |((hermExp hH_sh t).trace).re / (2 ^ N : ℝ) - 1| ≤ ε ∧
          opNormBoundGen (partialTraceRight (hermExp hH_sh t) - 1) ε ∧
          ∃ ω : α → ℂ, normSqG ω = 1 ∧
            opNormBoundGen
              (hermExp hH_sh t - (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ PauliCluster.ketBra ω ω) ε := by
  have hK12 : (12 : ℝ) ≤ (K_ξ : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K_ξ : ℝ) := by linarith only [hK12]
  obtain ⟨c₀, C₀, k₀, hc₀, hC₀, _hk₀, htm₀⟩ :=
    normTransferMat_dominant_even_bounds h (8 * a_t) (by linarith only [hat])
  obtain ⟨c_tm_a, C_tm_a, k_tm_a, hc_tm_a, hC_tm_a, _hk_tm_a, htm_a⟩ :=
    normTransferMat_dominant_even_bounds h (4 * (K_ξ : ℝ) * a_t) (by nlinarith only [hat, hK12])
  obtain ⟨c_loc, C_loc, a_loc0, ha_loc0_S, hc_loc, hC_loc, hloc⟩ :=
    localStar_allQVal_bounds S (2 * (K_ξ : ℝ) * a_t) (by nlinarith only [hat, hK12])
      c_tm_a C_tm_a hc_tm_a hC_tm_a
  obtain ⟨L_w0, _hLw0_24K, hwire⟩ :=
    wireRemainder_normGraph_single h a_t hat c₀ C₀ k₀ hc₀ hC₀ htm₀ K_ξ hK c_tm_a C_tm_a k_tm_a hc_tm_a hC_tm_a htm_a
  let c_net : ℝ := min (c_loc / (8 * (K_ξ : ℝ))) (c₀ / 16)
  have hc_net : 0 < c_net := lt_min (div_pos hc_loc (by positivity)) (by positivity)
  have hc_net_loc : 2 * c_net ≤ c_loc / (4 * (K_ξ : ℝ)) := by
    have h1 : c_net ≤ c_loc / (8 * (K_ξ : ℝ)) := min_le_left _ _
    have h2 : 2 * (c_loc / (8 * (K_ξ : ℝ))) = c_loc / (4 * (K_ξ : ℝ)) := by ring
    linarith only [h1, h2]
  have hc_net_c0 : 2 * c_net ≤ c₀ / 8 := by
    have h1 : c_net ≤ c₀ / 16 := min_le_right _ _
    linarith only [h1]
  let M_err : ℝ := 32 * (Real.sqrt C_loc + Real.sqrt (3 * C₀) + C_loc + 64 * (3 * C₀) + 1)
  have hM_err : 1 ≤ M_err := by
    dsimp only [M_err]
    have h1 : 0 ≤ Real.sqrt C_loc := Real.sqrt_nonneg _
    have h2 : 0 ≤ Real.sqrt (3 * C₀) := Real.sqrt_nonneg _
    linarith only [h1, h2, hC_loc, hC₀]
  let C_base : ℝ := max (24 * (K_ξ : ℝ) * ((S.a_star0 : ℝ) + 2))
    (max (L_w0 : ℝ) ((K_ξ : ℝ) * ((a_loc0 : ℝ) + 2)))
  let C_log : ℝ := (Real.log (3 * M_err + 1) + Real.log 384 + 4) / c_net
  let C_L : ℝ := max C_base C_log
  have hCL_ge : 24 * (K_ξ : ℝ) * ((S.a_star0 : ℝ) + 2) ≤ C_L :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨c_net, C_L, hc_net, hCL_ge, ?_⟩
  intro N hN lenEdges L hL_C hvalid mE src dst mLen a bL bR hdeg haS x α _ _ _ H_sh hH_sh t ht_lo ht_hi ha1 ht1 ht2 ε
  have hlogN_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by have hNr : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN; linarith only [hNr])
  have hL_ge_CL : C_L ≤ (L : ℝ) := by
    have hCL_nn : 0 ≤ C_L := le_trans (by positivity) hCL_ge
    nlinarith only [hL_C, hlogN_nn, hCL_nn]
  have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) hCL_ge) hL_ge_CL
  have hL_w0 : L_w0 ≤ L := by
    have hr : (L_w0 : ℝ) ≤ (L : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hL_ge_CL)
    exact_mod_cast hr
  have ha_loc0 : a_loc0 ≤ a := by
    have hr : (K_ξ : ℝ) * ((a_loc0 : ℝ) + 2) ≤ (L : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hL_ge_CL)
    have hnat : K_ξ * a_loc0 ≤ L := by
      have hr2 : ((K_ξ * a_loc0 : ℕ) : ℝ) ≤ (L : ℝ) := by
        push_cast; nlinarith only [hr, hK_pos]
      exact_mod_cast hr2
    dsimp [a]; exact (Nat.le_div_iff_mul_le (by omega : 0 < K_ξ)).mpr (by rw [mul_comm]; exact hnat)
  have ha_ge_half : (L : ℝ) / (2 * (K_ξ : ℝ)) ≤ (a : ℝ) := by
    have hL24K : 24 * K_ξ ≤ L := le_trans _hLw0_24K hL_w0
    have hnat : L ≤ 2 * K_ξ * a := by
      have hdiv := Nat.div_add_mod L K_ξ
      have hmod := Nat.mod_lt L (by omega : 0 < K_ξ)
      have ha_ge1 : 1 ≤ a := by dsimp [a]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      dsimp [a] at ha_ge1 ⊢; nlinarith
    have hr : (L : ℝ) ≤ 2 * (K_ξ : ℝ) * (a : ℝ) := by exact_mod_cast hnat
    rw [div_le_iff₀ (by positivity)]; linarith only [hr]
  have ha_le_L : (a : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.div_le_self L K_ξ
  have hmE_le : (mE : ℝ) ≤ 2 * (N : ℝ) := by
    have hsum := sum_card_inc_eq_two_mul src dst
    have h3N : ∑ v : Fin N, Fintype.card (Inc src dst v) ≤ 3 * N := by
      calc ∑ v : Fin N, Fintype.card (Inc src dst v)
          ≤ ∑ _v : Fin N, 3 := Finset.sum_le_sum fun v _ => hdeg v
        _ = 3 * N := by simp [mul_comm]
    have hnat : mE ≤ 2 * N := by omega
    exact_mod_cast hnat
  -- Exponential smallness bounds
  set e_net := Real.exp (-c_net * (L : ℝ))
  have he_net_pos : 0 < e_net := Real.exp_pos _
  have hcL_ge : (Real.log (3 * M_err + 1) + Real.log 384 + 4) * (Real.log ((N : ℝ) + 2) + 1) ≤
      c_net * (L : ℝ) := by
    have hCL_log : C_log ≤ C_L := le_max_right _ _
    have h1 : C_log * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hCL_log (by linarith only [hlogN_nn])) hL_C
    dsimp only [C_log] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hc_net.le
    rw [← mul_assoc, mul_div_cancel₀ _ hc_net.ne'] at hmul
    exact hmul
  have he_net_384 : e_net ≤ 1 / 384 := by
    have hlog384_le : Real.log 384 ≤ c_net * (L : ℝ) := by
      have h1 : 0 ≤ Real.log (3 * M_err + 1) := Real.log_nonneg (by linarith only [hM_err])
      have h2 : 0 ≤ Real.log 384 := Real.log_nonneg (by norm_num)
      nlinarith only [hcL_ge, hlogN_nn, h1, h2]
    have h384 : (384 : ℝ) ≤ Real.exp (c_net * (L : ℝ)) := by
      have he := Real.exp_le_exp.mpr hlog384_le
      rwa [Real.exp_log (by norm_num)] at he
    dsimp only [e_net]; rw [neg_mul, Real.exp_neg]
    have hpos := Real.exp_pos (c_net * (L : ℝ))
    have hmul := mul_le_mul_of_nonneg_right h384 (inv_pos.mpr hpos).le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul
    linarith only [hmul]
  have hε_le : ε ≤ 1 / 16 := by dsimp only [ε]; linarith only [he_net_384]
  have h3NM_e : 3 * (N : ℝ) * M_err * e_net ≤ 1 := by
    have hlog_sum : Real.log ((N : ℝ) + 2) + Real.log (3 * M_err + 1) ≤ c_net * (L : ℝ) := by
      have h1 : 0 ≤ Real.log (3 * M_err + 1) := Real.log_nonneg (by linarith only [hM_err])
      have h2 : 0 ≤ Real.log 384 := Real.log_nonneg (by norm_num)
      nlinarith only [hcL_ge, hlogN_nn, h1, h2]
    have hprod_le : ((N : ℝ) + 2) * (3 * M_err + 1) ≤ Real.exp (c_net * (L : ℝ)) := by
      have he := Real.exp_le_exp.mpr hlog_sum
      rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by linarith only [hM_err])] at he
      exact he
    have h3NM_le : 3 * (N : ℝ) * M_err ≤ Real.exp (c_net * (L : ℝ)) := by
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      nlinarith only [hprod_le, hM_err, hN_nn]
    dsimp only [e_net]; rw [neg_mul, Real.exp_neg]
    have hpos := Real.exp_pos (c_net * (L : ℝ))
    have hmul := mul_le_mul_of_nonneg_right h3NM_le (inv_pos.mpr hpos).le
    rwa [mul_inv_cancel₀ hpos.ne'] at hmul
  -- Define `ε_loc` and `δ₀` and compare them against `M_err * e_net^2`!
  set ε_loc := C_loc * Real.exp (-c_loc * (a : ℝ))
  set δ₀ := 3 * C₀ * Real.exp (-c₀ * ((L : ℝ) / 4))
  have hε_loc_nn : 0 ≤ ε_loc := by positivity
  have hδ₀_nn : 0 ≤ δ₀ := by positivity
  have he_sq : Real.exp (-2 * c_net * (L : ℝ)) = e_net * e_net := by
    dsimp only [e_net]; rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
  have hsqrt_εloc : Real.sqrt ε_loc ≤ Real.sqrt C_loc * (e_net * e_net) := by
    have h1 : ε_loc ≤ C_loc * Real.exp (-(c_loc / (2 * (K_ξ : ℝ))) * (L : ℝ)) := by
      dsimp only [ε_loc]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_loc.le
      have h := (div_le_iff₀ (by positivity : 0 < 2 * (K_ξ : ℝ))).mp ha_ge_half
      have hrw : (c_loc / (2 * (K_ξ : ℝ))) * (L : ℝ) = c_loc * ((L : ℝ) / (2 * (K_ξ : ℝ))) := by ring
      rw [neg_mul, neg_mul, hrw]
      nlinarith only [hc_loc, ha_ge_half]
    have h2 : Real.sqrt ε_loc ≤ Real.sqrt C_loc * Real.exp (-(c_loc / (4 * (K_ξ : ℝ))) * (L : ℝ)) := by
      calc Real.sqrt ε_loc
          ≤ Real.sqrt (C_loc * Real.exp (-(c_loc / (2 * (K_ξ : ℝ))) * (L : ℝ))) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt C_loc * Real.sqrt (Real.exp (-(c_loc / (2 * (K_ξ : ℝ))) * (L : ℝ))) :=
            Real.sqrt_mul hC_loc.le _
        _ = Real.sqrt C_loc * Real.exp (-(c_loc / (4 * (K_ξ : ℝ))) * (L : ℝ)) := by
            congr 1
            rw [← Real.exp_half]
            exact congrArg Real.exp (by ring)
    refine le_trans h2 ?_
    rw [← he_sq]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [hc_net_loc, hL_pos])) (Real.sqrt_nonneg _)
  have hsqrt_δ₀ : Real.sqrt δ₀ ≤ Real.sqrt (3 * C₀) * (e_net * e_net) := by
    have h1 : Real.sqrt δ₀ = Real.sqrt (3 * C₀) * Real.exp (-(c₀ / 8) * (L : ℝ)) := by
      dsimp only [δ₀]
      rw [Real.sqrt_mul (by positivity), ← Real.exp_half]
      congr 1; exact congrArg Real.exp (by ring)
    rw [h1, ← he_sq]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [hc_net_c0, hL_pos])) (Real.sqrt_nonneg _)
  have hε_loc_le : ε_loc ≤ C_loc * (e_net * e_net) := by
    rw [← he_sq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_loc.le
    have h2c : 2 * c_net ≤ c_loc / (2 * (K_ξ : ℝ)) := by
      have hdiv : c_loc / (4 * (K_ξ : ℝ)) ≤ c_loc / (2 * (K_ξ : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hc_loc, hK_pos]
      linarith only [hc_net_loc, hdiv]
    have h1 : (c_loc / (2 * (K_ξ : ℝ))) * (L : ℝ) ≤ c_loc * (a : ℝ) := by
      have hrw : (c_loc / (2 * (K_ξ : ℝ))) * (L : ℝ) = c_loc * ((L : ℝ) / (2 * (K_ξ : ℝ))) := by ring
      rw [hrw]; exact mul_le_mul_of_nonneg_left ha_ge_half hc_loc.le
    nlinarith only [h2c, h1, hL_pos]
  have hδ₀_le : δ₀ ≤ 3 * C₀ * (e_net * e_net) := by
    rw [← he_sq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith only [hc_net_c0, hc₀, hL_pos]
  -- Check linear error sums are `≤ e_net`
  have hu1_le : (N : ℝ) * (32 * Real.sqrt ε_loc) + (mE : ℝ) * (32 * Real.sqrt δ₀) ≤ e_net := by
    have h1 : 32 * Real.sqrt ε_loc ≤ M_err * (e_net * e_net) := by
      have hle : 32 * Real.sqrt C_loc ≤ M_err := by
        dsimp only [M_err]; linarith only [Real.sqrt_nonneg (3 * C₀), hC_loc, hC₀]
      calc 32 * Real.sqrt ε_loc ≤ 32 * (Real.sqrt C_loc * (e_net * e_net)) :=
            mul_le_mul_of_nonneg_left hsqrt_εloc (by norm_num)
        _ = (32 * Real.sqrt C_loc) * (e_net * e_net) := by ring
        _ ≤ M_err * (e_net * e_net) := mul_le_mul_of_nonneg_right hle (by positivity)
    have h2 : 32 * Real.sqrt δ₀ ≤ M_err * (e_net * e_net) := by
      have hle : 32 * Real.sqrt (3 * C₀) ≤ M_err := by
        dsimp only [M_err]; linarith only [Real.sqrt_nonneg C_loc, hC_loc, hC₀]
      calc 32 * Real.sqrt δ₀ ≤ 32 * (Real.sqrt (3 * C₀) * (e_net * e_net)) :=
            mul_le_mul_of_nonneg_left hsqrt_δ₀ (by norm_num)
        _ = (32 * Real.sqrt (3 * C₀)) * (e_net * e_net) := by ring
        _ ≤ M_err * (e_net * e_net) := mul_le_mul_of_nonneg_right hle (by positivity)
    have hsum : (N : ℝ) * (32 * Real.sqrt ε_loc) + (mE : ℝ) * (32 * Real.sqrt δ₀) ≤
        3 * (N : ℝ) * M_err * (e_net * e_net) := by
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      have hmE_nn : (0 : ℝ) ≤ (mE : ℝ) := Nat.cast_nonneg _
      have hm1 := mul_le_mul_of_nonneg_left h1 hN_nn
      have hm2 := mul_le_mul_of_nonneg_left h2 hmE_nn
      have hm3 : (mE : ℝ) * (M_err * (e_net * e_net)) ≤ (2 * (N : ℝ)) * (M_err * (e_net * e_net)) :=
        mul_le_mul_of_nonneg_right hmE_le (by positivity)
      linarith only [hm1, hm2, hm3]
    calc _ ≤ (3 * (N : ℝ) * M_err * e_net) * e_net := by linarith only [hsum]
      _ ≤ 1 * e_net := mul_le_mul_of_nonneg_right h3NM_e he_net_pos.le
      _ = e_net := one_mul _
  have hu2_le : (N : ℝ) * ε_loc + (mE : ℝ) * (64 * δ₀) ≤ e_net := by
    have h1 : ε_loc ≤ M_err * (e_net * e_net) := by
      have hle : C_loc ≤ M_err := by
        dsimp only [M_err]; linarith only [Real.sqrt_nonneg C_loc, Real.sqrt_nonneg (3 * C₀), hC_loc, hC₀]
      exact le_trans hε_loc_le (mul_le_mul_of_nonneg_right hle (by positivity))
    have h2 : 64 * δ₀ ≤ M_err * (e_net * e_net) := by
      have hle : 64 * (3 * C₀) ≤ M_err := by
        dsimp only [M_err]; linarith only [Real.sqrt_nonneg C_loc, Real.sqrt_nonneg (3 * C₀), hC_loc, hC₀]
      calc 64 * δ₀ ≤ 64 * (3 * C₀ * (e_net * e_net)) := mul_le_mul_of_nonneg_left hδ₀_le (by norm_num)
        _ = (64 * (3 * C₀)) * (e_net * e_net) := by ring
        _ ≤ M_err * (e_net * e_net) := mul_le_mul_of_nonneg_right hle (by positivity)
    have hsum : (N : ℝ) * ε_loc + (mE : ℝ) * (64 * δ₀) ≤ 3 * (N : ℝ) * M_err * (e_net * e_net) := by
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      have hmE_nn : (0 : ℝ) ≤ (mE : ℝ) := Nat.cast_nonneg _
      have hm1 := mul_le_mul_of_nonneg_left h1 hN_nn
      have hm2 := mul_le_mul_of_nonneg_left h2 hmE_nn
      have hm3 : (mE : ℝ) * (M_err * (e_net * e_net)) ≤ (2 * (N : ℝ)) * (M_err * (e_net * e_net)) :=
        mul_le_mul_of_nonneg_right hmE_le (by positivity)
      linarith only [hm1, hm2, hm3]
    calc _ ≤ (3 * (N : ℝ) * M_err * e_net) * e_net := by linarith only [hsum]
      _ ≤ 1 * e_net := mul_le_mul_of_nonneg_right h3NM_e he_net_pos.le
      _ = e_net := one_mul _
  have hu3_le : (N : ℝ) * ε_loc + (mE : ℝ) * (4 * δ₀) ≤ e_net := by
    have hnn : 0 ≤ (mE : ℝ) * (60 * δ₀) := by positivity
    linarith only [hu2_le, hnn]
  have hε_loc_le1 : ε_loc ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hnn : 0 ≤ (mE : ℝ) * (64 * δ₀) := by positivity
    nlinarith only [hu2_le, h1, hnn, hε_loc_nn, he_net_384]
  -- Pick tiny Trotter tolerance `η > 0` so all `η`-terms are `≤ e_net`!
  set η : ℝ := (e_net / (16 ^ N : ℝ)) ^ 2
  have hη_pos : 0 < η := by positivity
  -- Collect `∀ᶠ s in atTop` events: 1-copy & 2-copy Trotter convergence, `hwire` at `(s, t)` and `(2*s, 2*t)`, and `hloc` at all `v : Fin N`!
  have hev_t1 : ∀ᶠ s : ℕ in atTop, ∀ P : Fin N → Fin 4,
      ‖((pauliStr N P ⊗ₖ (1 : Matrix α α ℂ)) * hermExp hH_sh t).trace -
        NetworkContraction.contractNet src dst
          (fun v => ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
            gpVec (starPiece (Inc src dst v) a ha1) (localStarPauliOf S (hdeg v) a haS (P v)) s t)
          (normGraphWireMat h bL bR x s t)‖ ≤ η := by
    refine Filter.eventually_all.mpr fun P => ?_
    have hlim := Metric.tendsto_atTop.mp (ht1 P) η hη_pos
    rw [Filter.eventually_atTop]
    obtain ⟨N0, hN0⟩ := hlim
    exact ⟨N0, fun s hs => by rw [norm_sub_rev]; exact (by simpa [Complex.dist_eq] using hN0 s hs : _ < _).le⟩
  have hev_t2 : ∀ᶠ s : ℕ in atTop, ∀ Q : Fin N → Fin 4,
      ‖(hermExp hH_sh t * (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ)) *
          hermExp hH_sh t * (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ))).trace -
        NetworkContraction.contractNet src dst
          (fun v => ((Real.exp (2 * t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
            gpVec2 (starPiece (Inc src dst v) a ha1) (localStarPauliOf S (hdeg v) a haS (Q v)) s t)
          (normGraphWireMat h bL bR x (2 * s) (2 * t))‖ ≤ η := by
    refine Filter.eventually_all.mpr fun Q => ?_
    have hlim := Metric.tendsto_atTop.mp (ht2 Q) η hη_pos
    rw [Filter.eventually_atTop]
    obtain ⟨N0, hN0⟩ := hlim
    exact ⟨N0, fun s hs => by rw [norm_sub_rev]; exact (by simpa [Complex.dist_eq] using hN0 s hs : _ < _).le⟩
  have hev_w1 := hwire mLen x L hL_w0 (fun e => (hvalid _ (List.getElem_mem e.isLt)).2.2.2) t ht_lo
    (by nlinarith only [ht_hi, hat, hL_pos])
  have hev_w2_raw := hwire mLen x L hL_w0 (fun e => (hvalid _ (List.getElem_mem e.isLt)).2.2.2) (2 * t)
    (by linarith only [ht_lo, div_nonneg hL_pos.le (by linarith only [hat] : (0 : ℝ) ≤ a_t)])
    (by linarith only [ht_hi])
  have hev_w2 := (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩ :
    Tendsto (fun s : ℕ => 2 * s) atTop atTop).eventually hev_w2_raw
  have hev_loc : ∀ᶠ s : ℕ in atTop, ∀ v : Fin N,
      let T1v : Fin 4 → (Inc src dst v → HistIdx s) → ℂ := fun γ =>
        ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
          gpVec (starPiece (Inc src dst v) a ha1) (localStarPauliOf S (hdeg v) a haS γ) s t
      let T2v : Fin 4 → (Inc src dst v → HistIdx (2 * s)) → ℂ := fun γ =>
        ((Real.exp (2 * t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
          gpVec2 (starPiece (Inc src dst v) a ha1) (localStarPauliOf S (hdeg v) a haS γ) s t
      let w1 : HistIdx s → ℝ :=
        Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ a *ᵥ StarJoining.freeVec s)
      let w2 : HistIdx (2 * s) → ℝ :=
        Real.exp (2 * t * boundaryEnergy h) • ((normTransferMat h (2 * s) (2 * t)) ^ a *ᵥ StarJoining.freeVec (2 * s))
      (∀ γ : Fin 4, vecNormC (T1v γ) ≤ 4 ∧ vecNormC (T2v γ) ≤ 4) ∧
      (∀ q1 : HistIdx s → ℝ,
        vecNormSqR q1 = 1 →
        (∀ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 → R.det = 1 → histRotMat s R *ᵥ q1 = q1) →
        vecNormR (w1 - q1) ≤ C_tm_a * Real.exp (-c_tm_a * (a : ℝ)) →
        ‖allQVal (T1v 0) q1 - 2‖ ≤ 2 * ε_loc ∧ ∀ γ : Fin 4, γ ≠ 0 → allQVal (T1v γ) q1 = 0) ∧
      (∀ q2 : HistIdx (2 * s) → ℝ,
        vecNormSqR q2 = 1 →
        vecNormR (w2 - q2) ≤ C_tm_a * Real.exp (-c_tm_a * (a : ℝ)) →
        ∀ γ : Fin 4, ‖allQVal (T2v γ) q2 - 2‖ ≤ 2 * ε_loc) := by
    refine Filter.eventually_all.mpr fun v => ?_
    have ha_t_lo : (a : ℝ) / (2 * (K_ξ : ℝ) * a_t) ≤ t := by
      have h1 : (a : ℝ) / (2 * (K_ξ : ℝ) * a_t) ≤ (L : ℝ) / a_t := by
        rw [div_le_div_iff₀ (by positivity) (by linarith only [hat])]
        have hmul : (a : ℝ) * a_t ≤ (L : ℝ) * a_t := mul_le_mul_of_nonneg_right ha_le_L (by linarith only [hat])
        have h2K : (L : ℝ) * a_t ≤ (L : ℝ) * (2 * (K_ξ : ℝ) * a_t) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [hK12, hat]) hL_pos.le
        linarith only [hmul, h2K]
      exact le_trans h1 ht_lo
    have ha_t_hi : t ≤ (2 * (K_ξ : ℝ) * a_t) * (a : ℝ) := by
      have h1 := (div_le_iff₀ (by positivity : 0 < 2 * (K_ξ : ℝ))).mp ha_ge_half
      nlinarith only [ht_hi, h1, hat]
    exact hloc (hdeg v) a ha_loc0 t ha_t_lo ha_t_hi
  -- Extract a single `s` satisfying all five `atTop` conditions!
  have hall : ∀ᶠ s : ℕ in atTop, _ := hev_t1.and (hev_t2.and (hev_w1.and (hev_w2.and hev_loc)))
  obtain ⟨s, hs_t1, hs_t2, hs_w1, hs_w2, hs_loc⟩ := hall.exists
  obtain ⟨q1, hq1_sq, _, hq1_so3, hw1_bd, hD1_bd, _, _⟩ := hs_w1
  obtain ⟨q2, hq2_sq, _, _, hw2_bd, hD2_bd, _, _⟩ := hs_w2
  let T1 : ∀ v : Fin N, Fin 4 → (Inc src dst v → HistIdx s) → ℂ := fun v γ =>
    ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
      gpVec (starPiece (Inc src dst v) a ha1) (localStarPauliOf S (hdeg v) a haS γ) s t
  let T2 : ∀ v : Fin N, Fin 4 → (Inc src dst v → HistIdx (2 * s)) → ℂ := fun v γ =>
    ((Real.exp (2 * t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
      gpVec2 (starPiece (Inc src dst v) a ha1) (localStarPauliOf S (hdeg v) a haS γ) s t
  let D1 : Fin mE → Matrix (HistIdx s) (HistIdx s) ℝ := fun e =>
    normGraphWireMat h bL bR x s t e - NetworkContraction.outerR q1 q1
  let D2 : Fin mE → Matrix (HistIdx (2 * s)) (HistIdx (2 * s)) ℝ := fun e =>
    normGraphWireMat h bL bR x (2 * s) (2 * t) e - NetworkContraction.outerR q2 q2
  have hW1_eq : (fun e => NetworkContraction.outerR q1 q1 + D1 e) = normGraphWireMat h bL bR x s t := by
    funext e; simp [D1]
  have hW2_eq : (fun e => NetworkContraction.outerR q2 q2 + D2 e) = normGraphWireMat h bL bR x (2 * s) (2 * t) := by
    funext e; simp [D2]
  have hη_2N : (2 ^ N : ℝ) * η ≤ e_net := by
    dsimp only [η]
    have h1 : (2 ^ N : ℝ) ≤ (16 ^ N : ℝ) ^ 2 := by
      have h16 : (2 : ℝ) ≤ (16 : ℝ) ^ 2 := by norm_num
      rw [← pow_mul, mul_comm N 2, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) h16 N
    have hden_pos : (0 : ℝ) < (16 ^ N : ℝ) ^ 2 := by positivity
    rw [div_pow, mul_div_assoc']
    have hdiv1 : (2 ^ N : ℝ) / (16 ^ N : ℝ) ^ 2 ≤ 1 := (div_le_one hden_pos).mpr h1
    have he1 : e_net ≤ 1 := by linarith only [he_net_384]
    calc (2 ^ N : ℝ) * e_net ^ 2 / (16 ^ N : ℝ) ^ 2
        = ((2 ^ N : ℝ) / (16 ^ N : ℝ) ^ 2) * (e_net * e_net) := by ring
      _ ≤ 1 * (1 * e_net) := mul_le_mul hdiv1 (mul_le_mul_of_nonneg_right he1 he_net_pos.le) (by positivity) (by norm_num)
      _ = e_net := by ring
  have hη_div2N : η / (2 ^ N : ℝ) ≤ e_net := by
    have h2ge1 : (1 : ℝ) ≤ (2 ^ N : ℝ) := one_le_pow₀ (by norm_num)
    calc η / (2 ^ N : ℝ) ≤ η := div_le_self hη_pos.le h2ge1
      _ ≤ (2 ^ N : ℝ) * η := le_mul_of_one_le_left hη_pos.le h2ge1
      _ ≤ e_net := hη_2N
  have hη_sqrt : (4 ^ N : ℝ) * Real.sqrt (η / (2 ^ N : ℝ)) ≤ e_net := by
    have h2ge1 : (1 : ℝ) ≤ (2 ^ N : ℝ) := one_le_pow₀ (by norm_num)
    have h4le16 : (4 ^ N : ℝ) ≤ (16 ^ N : ℝ) := pow_le_pow_left₀ (by norm_num) (by norm_num) N
    calc (4 ^ N : ℝ) * Real.sqrt (η / (2 ^ N : ℝ))
        ≤ (4 ^ N : ℝ) * Real.sqrt η :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_self hη_pos.le h2ge1)) (by positivity)
      _ = (4 ^ N : ℝ) * (e_net / (16 ^ N : ℝ)) := by
          dsimp only [η]; rw [Real.sqrt_sq (by positivity)]
      _ = ((4 ^ N : ℝ) / (16 ^ N : ℝ)) * e_net := by ring
      _ ≤ 1 * e_net := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr h4le16) he_net_pos.le
      _ = e_net := one_mul _
  -- Check `C_eff = 2`, `C₂ = 32`, and bound `err₁, err₂, err₃`!
  have hCeff : max (1 : ℝ) ((4 : ℝ) / 2) = 2 := by norm_num
  have hC2 : max (5 : ℝ) (16 * max (1 : ℝ) ((4 : ℝ) / 2)) = 32 := by norm_num
  have herr1_le : (1 + max (5 : ℝ) (16 * max (1 : ℝ) ((4 : ℝ) / 2)) * Real.sqrt ε_loc) ^ N *
        (1 + max (5 : ℝ) (16 * max (1 : ℝ) ((4 : ℝ) / 2)) * Real.sqrt δ₀) ^ Fintype.card (Fin mE) - 1 +
      (4 ^ N : ℝ) * Real.sqrt (η / (2 ^ N : ℝ)) ≤ 3 * e_net := by
    rw [hC2, Fintype.card_fin]
    have hp := prod_one_add_pow_sub_one_le (N := N) (m := mE)
      (by positivity : 0 ≤ 32 * Real.sqrt ε_loc) (by positivity : 0 ≤ 32 * Real.sqrt δ₀)
      (by linarith only [hu1_le, he_net_384])
    linarith only [hp, hu1_le, hη_sqrt]
  have herr2_le : (1 + ε_loc) ^ N * (1 + (max (1 : ℝ) ((4 : ℝ) / 2)) ^ 2 * δ₀) ^ Fintype.card (Fin mE) - 1 +
      η / (2 ^ N : ℝ) ≤ 3 * e_net := by
    rw [hCeff, Fintype.card_fin]
    have h2sq : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h2sq]
    have hp := prod_one_add_pow_sub_one_le (N := N) (m := mE) hε_loc_nn
      (by positivity : 0 ≤ 4 * δ₀) (by linarith only [hu3_le, he_net_384])
    linarith only [hp, hu3_le, hη_div2N]
  have hptr_le : (1 + ε_loc) ^ N * (1 + 16 * (max (1 : ℝ) ((4 : ℝ) / 2)) ^ 2 * δ₀) ^ Fintype.card (Fin mE) - 1 +
      (2 ^ N : ℝ) * η ≤ 3 * e_net := by
    rw [hCeff, Fintype.card_fin]
    have h64 : 16 * (2 : ℝ) ^ 2 = 64 := by norm_num
    rw [h64]
    have hp := prod_one_add_pow_sub_one_le (N := N) (m := mE) hε_loc_nn
      (by positivity : 0 ≤ 64 * δ₀) (by linarith only [hu2_le, he_net_384])
    linarith only [hp, hu2_le, hη_2N]
  have hsmall : (1 + ε_loc) ^ N * (1 + (max (1 : ℝ) ((4 : ℝ) / 2)) ^ 2 * δ₀) ^ Fintype.card (Fin mE) - 1 +
      η / (2 ^ N : ℝ) < 1 := by linarith only [herr2_le, he_net_384]
  -- Apply `NetworkContraction.partialTraceRight_and_trace_bound` and `filter_approx_id_tensor_rankOne`!
  have hptr_res := NetworkContraction.partialTraceRight_and_trace_bound src dst (hermExp hH_sh t)
    T1 q1 hq1_sq D1 hε_loc_nn hδ₀_nn hη_pos.le hD1_bd (fun v p => ((hs_loc v).1 p).1)
    (fun v => ((hs_loc v).2.1 q1 hq1_sq hq1_so3 hw1_bd).1)
    (fun v p hp => ((hs_loc v).2.1 q1 hq1_sq hq1_so3 hw1_bd).2 p hp)
    (fun P => by rw [hW1_eq]; exact hs_t1 P)
  have hA_psd : ∀ v : Fin (2 ^ N) × α → ℂ, 0 ≤ rayleighG (hermExp hH_sh t) v := fun v =>
    hermFunGen_rayleigh_nonneg hH_sh (f := fun x => Real.exp (-t * x)) (fun _ => (Real.exp_pos _).le) v
  obtain ⟨ω, hω, _, _, hfilt_bd⟩ := NetworkContraction.filter_approx_id_tensor_rankOne src dst
    (hermExp_isHermitian hH_sh t) hA_psd T1 q1 hq1_sq D1 T2 q2 hq2_sq D2
    hε_loc_nn hε_loc_le1 hδ₀_nn hη_pos.le hη_pos.le
    hD1_bd (fun v p => ((hs_loc v).1 p).1)
    (fun v => ((hs_loc v).2.1 q1 hq1_sq hq1_so3 hw1_bd).1)
    (fun v p hp => ((hs_loc v).2.1 q1 hq1_sq hq1_so3 hw1_bd).2 p hp)
    (fun P => by rw [hW1_eq]; exact hs_t1 P)
    hD2_bd (fun v qv => ((hs_loc v).1 qv).2)
    (fun v qv => (hs_loc v).2.2 q2 hq2_sq hw2_bd qv)
    (fun Q => by rw [hW2_eq]; exact hs_t2 Q)
    hsmall
  refine ⟨hε_le, ?_, ?_, ω, hω, ?_⟩
  · have htr := hptr_res.2.1
    dsimp only [ε]; linarith only [htr, herr2_le, he_net_pos]
  · refine opNormBoundGen_mono hptr_res.2.2.2 ?_
    dsimp only [ε]; linarith only [hptr_le, he_net_pos]
  · refine opNormBoundGen_mono hfilt_bd ?_
    set e1 := (1 + max (5 : ℝ) (16 * max (1 : ℝ) ((4 : ℝ) / 2)) * Real.sqrt ε_loc) ^ N *
      (1 + max (5 : ℝ) (16 * max (1 : ℝ) ((4 : ℝ) / 2)) * Real.sqrt δ₀) ^ Fintype.card (Fin mE) - 1 +
      (4 ^ N : ℝ) * Real.sqrt (η / (2 ^ N : ℝ))
    set e2 := (1 + ε_loc) ^ N * (1 + (max (1 : ℝ) ((4 : ℝ) / 2)) ^ 2 * δ₀) ^ Fintype.card (Fin mE) - 1 +
      η / (2 ^ N : ℝ)
    have he1_nn : 0 ≤ e1 := by
      have hm1 : 0 ≤ max (5 : ℝ) (16 * max (1 : ℝ) ((4 : ℝ) / 2)) * Real.sqrt ε_loc := by positivity
      have hm2 : 0 ≤ max (5 : ℝ) (16 * max (1 : ℝ) ((4 : ℝ) / 2)) * Real.sqrt δ₀ := by positivity
      have h1 : (1 : ℝ) ≤ (1 + max (5 : ℝ) (16 * max (1 : ℝ) ((4 : ℝ) / 2)) * Real.sqrt ε_loc) ^ N :=
        one_le_pow₀ (by linarith only [hm1])
      have h2 : (1 : ℝ) ≤ (1 + max (5 : ℝ) (16 * max (1 : ℝ) ((4 : ℝ) / 2)) * Real.sqrt δ₀) ^ Fintype.card (Fin mE) :=
        one_le_pow₀ (by linarith only [hm2])
      have hprod : 1 ≤ (1 + max (5 : ℝ) (16 * max (1 : ℝ) ((4 : ℝ) / 2)) * Real.sqrt ε_loc) ^ N *
          (1 + max (5 : ℝ) (16 * max (1 : ℝ) ((4 : ℝ) / 2)) * Real.sqrt δ₀) ^ Fintype.card (Fin mE) :=
        one_le_mul_of_one_le_of_one_le h1 h2
      have hsq : 0 ≤ (4 ^ N : ℝ) * Real.sqrt (η / (2 ^ N : ℝ)) := by positivity
      dsimp only [e1]; linarith only [hprod, hsq]
    have he1_le : e1 ≤ 3 * e_net := herr1_le
    have he2_le : e2 ≤ 3 * e_net := herr2_le
    have he1_sq : e1 ^ 2 ≤ 9 * e_net ^ 2 := by nlinarith only [he1_nn, he1_le]
    change e1 + 2 * (e1 ^ 2 + 2 * e2 + e2) ≤ 24 * e_net
    nlinarith only [he1_le, he2_le, he1_sq, he_net_pos, he_net_384]

/-! ### Part 4E: Shifted Filter `filterA` Bounds & High-Energy Partial-Trace Bound `η_hi` -/

/-- Helper: `matGroundEnergy H = hermGroundEnergy hH` for any Hermitian matrix on a nonempty type. -/
lemma matGroundEnergy_eq_hermGroundEnergy_local {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    matGroundEnergy H = hermGroundEnergy hH := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_matGroundEnergy_gen hH
  have h1 : hermGroundEnergy hH ≤ matGroundEnergy H := hi ▸ hermGroundEnergy_le_eigenvalues hH i
  obtain ⟨v, hv, _, hray⟩ := exists_ground_unit_vec hH
  have h2 : matGroundEnergy H ≤ hermGroundEnergy hH := hray ▸ matGroundEnergy_le_rayleighG H hv
  exact le_antisymm h2 h1

/-- Helper: `hermGroundEnergy (H - c • 1) = hermGroundEnergy H - c`. -/
lemma hermGroundEnergy_sub_scalar_local {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (c : ℝ)
    (hHs : (H - ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian) :
    hermGroundEnergy hHs = hermGroundEnergy hH - c := by
  have hray : ∀ v : ι → ℂ, normSqG v = 1 →
      rayleighG (H - ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) v = rayleighG H v - c := fun v hv => by
    unfold rayleighG
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, normSqG_eq_dotProduct_re, hv, mul_one]
  obtain ⟨v1, hv1, _, hr1⟩ := exists_ground_unit_vec hH
  obtain ⟨v2, hv2, _, hr2⟩ := exists_ground_unit_vec hHs
  have hle1 : hermGroundEnergy hHs ≤ hermGroundEnergy hH - c := by
    rw [← matGroundEnergy_eq_hermGroundEnergy_local hHs, ← hr1, ← hray v1 hv1]
    exact matGroundEnergy_le_rayleighG _ hv1
  have hle2 : hermGroundEnergy hH - c ≤ hermGroundEnergy hHs := by
    have h := matGroundEnergy_le_rayleighG H hv2
    rw [matGroundEnergy_eq_hermGroundEnergy_local hH] at h
    have h2 := hray v2 hv2
    rw [hr2] at h2
    linarith only [h, h2]
  exact le_antisymm hle1 hle2

/-- Helper: `hermFunGen hH f - hermFunGen hH g = hermFunGen hH (fun x => f x - g x)`. -/
private lemma hermFunGen_sub_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f g : ℝ → ℝ) :
    hermFunGen hH f - hermFunGen hH g = hermFunGen hH (fun x => f x - g x) := by
  unfold hermFunGen
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  refine congrArg (fun D => _ * D * _) ?_
  ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> simp

/-- Helper: Rayleigh quotient of `hermFunGen hH f` in the eigenbasis of `hH`. -/
private lemma hermFunGen_rayleigh_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) (v : ι → ℂ) :
    rayleighG (hermFunGen hH f) v =
      ∑ j : ι, f (hH.eigenvalues j) * Complex.normSq ((hH.eigenvectorUnitary.1ᴴ *ᵥ v) j) := by
  set U : Matrix ι ι ℂ := hH.eigenvectorUnitary.1
  set w : ι → ℂ := Uᴴ *ᵥ v
  unfold rayleighG hermFunGen
  have hact : (U * Matrix.diagonal (fun j => ((f (hH.eigenvalues j) : ℝ) : ℂ)) * Uᴴ) *ᵥ v =
      Uᴴᴴ *ᵥ (Matrix.diagonal (fun j => ((f (hH.eigenvalues j) : ℝ) : ℂ)) *ᵥ w) := by
    rw [conjTranspose_conjTranspose]; simp only [w, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  have hdot : star v ⬝ᵥ (Uᴴᴴ *ᵥ (Matrix.diagonal (fun j => ((f (hH.eigenvalues j) : ℝ) : ℂ)) *ᵥ w)) =
      star w ⬝ᵥ (Matrix.diagonal (fun j => ((f (hH.eigenvalues j) : ℝ) : ℂ)) *ᵥ w) := by
    rw [dotProduct_mulVec, ← star_mulVec]
  rw [hact, hdot]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Helper: Eigenvalue shift dichotomy and low-cluster cardinality preservation under `H - c • 1`. -/
lemma shifted_spectrum_dich_and_card {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (c : ℝ)
    (hHs : (H - ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian)
    {E₀ W g : ℝ} (hWg : W < g)
    (hdich : ∀ k : ι, hH.eigenvalues k ≤ E₀ + W ∨ E₀ + g ≤ hH.eigenvalues k) :
    (∀ j : ι, hHs.eigenvalues j ≤ E₀ - c + W ∨ E₀ - c + g ≤ hHs.eigenvalues j) ∧
    (Finset.univ.filter fun j : ι => hHs.eigenvalues j ≤ E₀ - c + W).card =
      (Finset.univ.filter fun k : ι => hH.eigenvalues k ≤ E₀ + W).card := by
  set U : Matrix ι ι ℂ := hH.eigenvectorUnitary.1
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hHs_spec : H - ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
      U * Matrix.diagonal (fun k => (((hH.eigenvalues k - c : ℝ)) : ℂ)) * Uᴴ := by
    have hH_sp : H = U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ :=
      herm_spectral_decomp hH
    have h1 : (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ : ι => (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hU1]
    conv_lhs => rw [hH_sp, h1]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    refine congrArg (fun D => U * D * Uᴴ) ?_
    ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  have hEig_mem : ∀ j : ι, ∃ k : ι, hHs.eigenvalues j = hH.eigenvalues k - c := fun j => by
    let v : ι → ℂ := fun p => (hHs.eigenvectorBasis j) p
    have hv_ne : v ≠ 0 := by
      have hn : normSqG v = 1 := by
        have h1 := Orthonormal.norm_eq_one hHs.eigenvectorBasis.orthonormal j
        have h2 : normSqG v = ‖hHs.eigenvectorBasis j‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; unfold normSqG v
          refine Finset.sum_congr rfl fun p _ => by rw [Complex.normSq_eq_norm_sq]
        rw [h2, h1, one_pow]
      intro h0; rw [h0] at hn; simp [normSqG] at hn
    have hHsv : (H - ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ v = ((hHs.eigenvalues j : ℝ) : ℂ) • v := by
      simpa [v] using hHs.mulVec_eigenvectorBasis j
    set w : ι → ℂ := Uᴴ *ᵥ v
    have hw_ne : ∃ k : ι, w k ≠ 0 := by
      by_contra hall; push Not at hall
      have hw0 : w = 0 := funext hall
      apply hv_ne
      calc v = (U * Uᴴ) *ᵥ v := by rw [hU1, Matrix.one_mulVec]
        _ = U *ᵥ w := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hw0, Matrix.mulVec_zero]
    obtain ⟨k, hwk⟩ := hw_ne
    have hdiag_w : Matrix.diagonal (fun p => (((hH.eigenvalues p - c : ℝ)) : ℂ)) *ᵥ w =
        ((hHs.eigenvalues j : ℝ) : ℂ) • w := by
      have h1 := congrArg (Uᴴ *ᵥ ·) hHsv
      rw [Matrix.mulVec_smul] at h1
      have h2 := congrArg (fun M => Uᴴ *ᵥ (M *ᵥ v)) hHs_spec
      rw [h2] at h1
      simpa only [w, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU2, Matrix.one_mul] using h1
    have hk_eq := congrFun hdiag_w k
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hk_eq
    exact ⟨k, (Complex.ofReal_injective (mul_right_cancel₀ hwk hk_eq)).symm⟩
  have hdich_s : ∀ j : ι, hHs.eigenvalues j ≤ E₀ - c + W ∨ E₀ - c + g ≤ hHs.eigenvalues j := fun j => by
    obtain ⟨k, hk⟩ := hEig_mem j
    rcases hdich k with h1 | h2
    · left; linarith only [hk, h1]
    · right; linarith only [hk, h2]
  -- Identify `P_c = U * diag(1_{λ_k ≤ E₀ + W}) * Uᴴ` with `hermFunGen hHs (1_{x ≤ E₀ - c + W})`!
  let Pc : Matrix ι ι ℂ :=
    U * Matrix.diagonal (fun k => if hH.eigenvalues k ≤ E₀ + W then (1 : ℂ) else 0) * Uᴴ
  let Ps : Matrix ι ι ℂ :=
    hermFunGen hHs (fun x => if x ≤ E₀ - c + W then 1 else 0)
  have hPc_eq_Ps : Pc = Ps := by
    set Us : Matrix ι ι ℂ := hHs.eigenvectorUnitary.1
    have hUs1 : Us * Usᴴ = 1 := Unitary.coe_mul_star_self hHs.eigenvectorUnitary
    have hUs2 : Usᴴ * Us = 1 := Unitary.coe_star_mul_self hHs.eigenvectorUnitary
    have hact : ∀ j : ι, Pc *ᵥ (fun p => Us p j) =
        (if hHs.eigenvalues j ≤ E₀ - c + W then (1 : ℂ) else 0) • (fun p => Us p j) := fun j => by
      let vj : ι → ℂ := fun p => Us p j
      have hvj_eig : (H - ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ vj = ((hHs.eigenvalues j : ℝ) : ℂ) • vj := by
        simpa [vj, Us] using hHs.mulVec_eigenvectorBasis j
      set w : ι → ℂ := Uᴴ *ᵥ vj
      have hdiag_w : ∀ k : ι, (((hH.eigenvalues k - c : ℝ)) : ℂ) * w k = ((hHs.eigenvalues j : ℝ) : ℂ) * w k := by
        intro k
        have h1 := congrArg (Uᴴ *ᵥ ·) hvj_eig
        rw [Matrix.mulVec_smul] at h1
        have h1' := congrArg (fun M => Uᴴ *ᵥ (M *ᵥ vj)) hHs_spec
        rw [h1'] at h1
        have h2 : Matrix.diagonal (fun p => (((hH.eigenvalues p - c : ℝ)) : ℂ)) *ᵥ w =
            ((hHs.eigenvalues j : ℝ) : ℂ) • w := by
          simpa only [w, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU2, Matrix.one_mul] using h1
        simpa only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using congrFun h2 k
      have hdw : Matrix.diagonal (fun k => if hH.eigenvalues k ≤ E₀ + W then (1 : ℂ) else 0) *ᵥ w =
          (if hHs.eigenvalues j ≤ E₀ - c + W then (1 : ℂ) else 0) • w := by
        ext k
        simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
        by_cases hj : hHs.eigenvalues j ≤ E₀ - c + W
        · rw [ite_eq_left hj, one_mul]
          by_cases hk : hH.eigenvalues k ≤ E₀ + W
          · rw [ite_eq_left hk, one_mul]
          · rw [ite_eq_right hk, zero_mul]
            have hk_hi : E₀ + g ≤ hH.eigenvalues k := (hdich k).resolve_left hk
            have hne : (((hH.eigenvalues k - c : ℝ)) : ℂ) ≠ ((hHs.eigenvalues j : ℝ) : ℂ) := fun he => by
              have hr := Complex.ofReal_injective he; linarith only [hr, hk_hi, hj, hWg]
            have hw0 : w k = 0 := by
              have hsub : ((((hH.eigenvalues k - c : ℝ)) : ℂ) - ((hHs.eigenvalues j : ℝ) : ℂ)) * w k = 0 := by
                linear_combination hdiag_w k
              exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
            exact hw0.symm
        · rw [ite_eq_right hj, zero_mul]
          have hj_hi : E₀ - c + g ≤ hHs.eigenvalues j := (hdich_s j).resolve_left hj
          by_cases hk : hH.eigenvalues k ≤ E₀ + W
          · rw [ite_eq_left hk, one_mul]
            have hne : (((hH.eigenvalues k - c : ℝ)) : ℂ) ≠ ((hHs.eigenvalues j : ℝ) : ℂ) := fun he => by
              have hr := Complex.ofReal_injective he; linarith only [hr, hk, hj_hi, hWg]
            have hsub : ((((hH.eigenvalues k - c : ℝ)) : ℂ) - ((hHs.eigenvalues j : ℝ) : ℂ)) * w k = 0 := by
              linear_combination hdiag_w k
            exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
          · rw [ite_eq_right hk, zero_mul]
      calc Pc *ᵥ vj = U *ᵥ (Matrix.diagonal (fun k => if hH.eigenvalues k ≤ E₀ + W then (1 : ℂ) else 0) *ᵥ w) := by
            simp only [Pc, w, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = U *ᵥ ((if hHs.eigenvalues j ≤ E₀ - c + W then (1 : ℂ) else 0) • w) := by rw [hdw]
        _ = (if hHs.eigenvalues j ≤ E₀ - c + W then (1 : ℂ) else 0) • (U *ᵥ (Uᴴ *ᵥ vj)) := by
            rw [Matrix.mulVec_smul]
        _ = (if hHs.eigenvalues j ≤ E₀ - c + W then (1 : ℂ) else 0) • vj := by
            rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
    have hmul : Pc * Us = Us * Matrix.diagonal (fun j => if hHs.eigenvalues j ≤ E₀ - c + W then (1 : ℂ) else 0) := by
      ext p j
      have h1 : (Pc * Us) p j = (Pc *ᵥ fun q => Us q j) p := by simp [Matrix.mul_apply, mulVec, dotProduct]
      rw [h1, hact j]
      simp [Matrix.mul_diagonal, mul_comm]
    calc Pc = Pc * (Us * Usᴴ) := by rw [hUs1, Matrix.mul_one]
      _ = (Pc * Us) * Usᴴ := by rw [← Matrix.mul_assoc]
      _ = Us * Matrix.diagonal (fun j => if hHs.eigenvalues j ≤ E₀ - c + W then (1 : ℂ) else 0) * Usᴴ := by rw [hmul]
      _ = Ps := by
          unfold Ps hermFunGen
          refine congrArg (fun D => Us * D * Usᴴ) ?_
          ext a b; simp only [Matrix.diagonal_apply]; split_ifs <;> simp
  have htr_Pc : Pc.trace = ((Finset.univ.filter fun k : ι => hH.eigenvalues k ≤ E₀ + W).card : ℂ) := by
    dsimp only [Pc]
    rw [Matrix.trace_mul_comm _ Uᴴ, ← Matrix.mul_assoc, hU2, Matrix.one_mul, Matrix.trace_diagonal]
    simp
  have htr_Ps : Ps.trace = ((Finset.univ.filter fun j : ι => hHs.eigenvalues j ≤ E₀ - c + W).card : ℂ) := by
    dsimp only [Ps]
    rw [hermFunGen_trace]
    simp [apply_ite Complex.ofReal]
  have hcard_c : ((Finset.univ.filter fun j : ι => hHs.eigenvalues j ≤ E₀ - c + W).card : ℂ) =
      ((Finset.univ.filter fun k : ι => hH.eigenvalues k ≤ E₀ + W).card : ℂ) := by
    rw [← htr_Ps, ← htr_Pc, hPc_eq_Ps]
  exact ⟨hdich_s, Nat.cast_injective hcard_c⟩

/-- **Shifted Filter `filterA` & High-Energy Partial-Trace Bound (`shifted_filter_and_hi_bounds`)**:
    Given `H` with low-energy cluster of rank `2^N` in `[E₀, E₀ + W]` and gap `g` (`0 ≤ W ≤ g / 4`,
    `4 ≤ B * g`), and reference-shifted filter approximations at `t = B / 2`, `B`, and `2 * B`
    with tolerance `ε₀ ≤ 1 / 20`, yields all hypotheses of `PauliCluster.linearization_readout_bound`
    with `ε := 5 * ε₀ ≤ 1 / 4` and `η_hi := 2 * Real.exp (-B * g / 4)`! -/
theorem shifted_filter_and_hi_bounds {N : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α]
    {H : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH : H.IsHermitian)
    {E_star B ε₀ W g : ℝ} (hB : 0 < B) (hε₀_nn : 0 ≤ ε₀) (hε₀ : ε₀ ≤ 1 / 20)
    (hW_nn : 0 ≤ W) (hWg : W ≤ g / 4) (hBg : 4 ≤ B * g)
    (hH_E : (H - ((E_star : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ)).IsHermitian)
    (hptr_half : opNormBoundGen (partialTraceRight (hermExp hH_E (B / 2)) - 1) ε₀)
    (htr_B : |((hermExp hH_E B).trace).re / (2 ^ N : ℝ) - 1| ≤ ε₀)
    (hptr_B : opNormBoundGen (partialTraceRight (hermExp hH_E B) - 1) ε₀)
    {ω : α → ℂ} (hω : normSqG ω = 1)
    (hfilt_B : opNormBoundGen
      (hermExp hH_E B - (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ PauliCluster.ketBra ω ω) ε₀)
    (htr_2B : |((hermExp hH_E (2 * B)).trace).re / (2 ^ N : ℝ) - 1| ≤ ε₀)
    (hgap_dich : ∀ k : Fin (2 ^ N) × α,
      hH.eigenvalues k ≤ hermGroundEnergy hH + W ∨ hermGroundEnergy hH + g ≤ hH.eigenvalues k)
    (hgap_card : (Finset.univ.filter fun k : Fin (2 ^ N) × α =>
      hH.eigenvalues k ≤ hermGroundEnergy hH + W).card = 2 ^ N) :
    let ε := 5 * ε₀
    ε ≤ 1 / 4 ∧
    |B * (energyShift hH B - E_star)| ≤ 6 * ε₀ ∧
    |filterRatio hH B - 1| ≤ ε ∧
    opNormBoundGen (partialTraceRight (filterA hH B) - 1) ε ∧
    opNormBoundGen
      (filterA hH B - (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ PauliCluster.ketBra ω ω) ε ∧
    opNormBoundGen
      (partialTraceRight ((1 - lowEnergyProj hH B ε) *
        (filterA hH B - filterA hH B * filterA hH B)))
      (2 * Real.exp (-B * g / 4)) := by
  intro ε
  have hg_pos : 0 < g := by nlinarith only [hBg, hB]
  have hε_le : ε ≤ 1 / 4 := by dsimp only [ε]; linarith only [hε₀]
  -- Step 1: Compare `z₀ = energyShift hH B` with `E_star` via `r₁, r₂ ∈ [1 - ε₀, 1 + ε₀]`.
  set r₁ := ((hermExp hH_E B).trace).re / (2 ^ N : ℝ)
  set r₂ := ((hermExp hH_E (2 * B)).trace).re / (2 ^ N : ℝ)
  have hr₁_lo : 19 / 20 ≤ r₁ := by linarith [(abs_le.mp htr_B).1, hε₀]
  have hr₁_hi : r₁ ≤ 21 / 20 := by linarith [(abs_le.mp htr_B).2, hε₀]
  have hr₂_lo : 19 / 20 ≤ r₂ := by linarith [(abs_le.mp htr_2B).1, hε₀]
  have hr₂_hi : r₂ ≤ 21 / 20 := by linarith [(abs_le.mp htr_2B).2, hε₀]
  have hpart_rel : ∀ τ : ℝ, ((hermExp hH_E τ).trace).re = Real.exp (τ * E_star) * partFn hH τ := fun τ => by
    have h1 := congrArg (fun M => (M.trace).re) (PauliCluster.hermExp_sub_scalar hH E_star τ hH_E)
    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ← partFn_eq_trace_re hH τ] at h1
    exact h1
  have hratio_eq : partFn hH B / partFn hH (2 * B) = Real.exp (B * E_star) * (r₁ / r₂) := by
    have h1 := hpart_rel B
    have h2 := hpart_rel (2 * B)
    have h2N : (2 ^ N : ℝ) ≠ 0 := by positivity
    have hZ2_ne : partFn hH (2 * B) ≠ 0 := (partFn_pos hH (2 * B)).ne'
    have he1_ne : Real.exp (B * E_star) ≠ 0 := (Real.exp_pos _).ne'
    have he2_eq : Real.exp (2 * B * E_star) = Real.exp (B * E_star) * Real.exp (B * E_star) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [r₁, r₂]
    rw [h1, h2, he2_eq]
    field_simp [h2N, hZ2_ne, he1_ne]
  have hBz_sub : B * (energyShift hH B - E_star) = Real.log (r₁ / r₂) := by
    unfold energyShift
    have hlog_eq : Real.log (partFn hH B / partFn hH (2 * B)) = B * E_star + Real.log (r₁ / r₂) := by
      rw [hratio_eq, Real.log_mul (Real.exp_pos _).ne' (div_pos (by linarith) (by linarith)).ne',
        Real.log_exp]
    rw [hlog_eq]; field_simp [hB.ne']; ring
  set s_fac := Real.exp (B * (energyShift hH B - E_star))
  have hs_fac_eq : s_fac = r₁ / r₂ := by
    dsimp only [s_fac]; rw [hBz_sub, Real.exp_log (div_pos (by linarith) (by linarith))]
  have hs_fac_sub : |s_fac - 1| ≤ 3 * ε₀ := by
    rw [hs_fac_eq]
    have hsub : r₁ / r₂ - 1 = (r₁ - r₂) / r₂ := by field_simp [(by linarith : r₂ ≠ 0)]
    rw [hsub, abs_div, abs_of_pos (by linarith : 0 < r₂), div_le_iff₀ (by linarith : 0 < r₂)]
    have hdiff : |r₁ - r₂| ≤ 2 * ε₀ := by
      have h1 : r₁ - r₂ = (r₁ - 1) - (r₂ - 1) := by ring
      rw [h1]; exact le_trans (abs_sub _ _) (by linarith only [htr_B, htr_2B])
    nlinarith only [hdiff, hr₂_lo, hε₀_nn]
  have hBz_abs : |B * (energyShift hH B - E_star)| ≤ 6 * ε₀ := by
    rw [hBz_sub]
    have hlo : 1 - 3 * ε₀ ≤ r₁ / r₂ := by rw [← hs_fac_eq]; linarith [(abs_le.mp hs_fac_sub).1]
    have hhi : r₁ / r₂ ≤ 1 + 3 * ε₀ := by rw [← hs_fac_eq]; linarith [(abs_le.mp hs_fac_sub).2]
    have hub : Real.log (r₁ / r₂) ≤ 6 * ε₀ := by
      calc Real.log (r₁ / r₂) ≤ r₁ / r₂ - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
        _ ≤ 3 * ε₀ := by linarith only [hhi]
        _ ≤ 6 * ε₀ := by linarith only [hε₀_nn]
    have hlb : -(6 * ε₀) ≤ Real.log (r₁ / r₂) := by
      have h1 : Real.log (1 - 3 * ε₀) ≤ Real.log (r₁ / r₂) :=
        Real.log_le_log (by linarith only [hε₀]) hlo
      have h2 : -(6 * ε₀) ≤ Real.log (1 - 3 * ε₀) := by
        have hpos : 0 < 1 - 3 * ε₀ := by linarith only [hε₀]
        have hinv : (1 - 3 * ε₀)⁻¹ - 1 ≤ 6 * ε₀ := by
          have hmul : (1 - 3 * ε₀) * (1 + 6 * ε₀) = 1 + 3 * ε₀ - 18 * ε₀ ^ 2 := by ring
          have hge1 : 1 ≤ (1 - 3 * ε₀) * (1 + 6 * ε₀) := by nlinarith only [hmul, hε₀_nn, hε₀]
          have hle : (1 - 3 * ε₀)⁻¹ ≤ 1 + 6 * ε₀ := by
            rw [inv_eq_one_div, div_le_iff₀ hpos]; linarith only [hge1]
          linarith only [hle]
        have hlog_inv : Real.log ((1 - 3 * ε₀)⁻¹) ≤ 6 * ε₀ :=
          le_trans (Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)) hinv
        rw [Real.log_inv] at hlog_inv
        linarith only [hlog_inv]
      linarith only [h1, h2]
    exact abs_le.mpr ⟨hlb, hub⟩
  -- Step 2: Express `filterA hH B = s_fac • hermExp hH_E B` and deduce `filterRatio`, `partialTraceRight`, `filterA - P`!
  have hHs := shiftedHam_isHermitian hH B
  have hA_eq : filterA hH B = ((s_fac : ℝ) : ℂ) • hermExp hH_E B := by
    have h1 := PauliCluster.hermExp_sub_scalar hH (energyShift hH B) B hHs
    have h2 := PauliCluster.hermExp_sub_scalar hH E_star B hH_E
    change hermExp hHs B = ((s_fac : ℝ) : ℂ) • hermExp hH_E B
    refine h1.trans ?_
    rw [h2, smul_smul, ← Complex.ofReal_mul]
    congr 1; congr 1
    dsimp only [s_fac]; rw [← Real.exp_add]; congr 1; ring
  have hs_nn : 0 ≤ s_fac := (Real.exp_pos _).le
  have hs_hi : s_fac ≤ 23 / 20 := by linarith [(abs_le.mp hs_fac_sub).2, hε₀]
  have hr_bd : |filterRatio hH B - 1| ≤ ε := by
    have hfr : filterRatio hH B = s_fac * r₁ := by
      unfold filterRatio; dsimp only [r₁]
      rw [hA_eq, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, mul_div_assoc]
    rw [hfr]
    have hsplit : s_fac * r₁ - 1 = (s_fac - 1) * r₁ + (r₁ - 1) := by ring
    rw [hsplit]
    have h1 := abs_add_le ((s_fac - 1) * r₁) (r₁ - 1)
    rw [abs_mul, abs_of_pos (by linarith : 0 < r₁)] at h1
    have habs_nn : 0 ≤ |s_fac - 1| := abs_nonneg _
    dsimp only [ε]; nlinarith only [h1, hs_fac_sub, hr₁_lo, hr₁_hi, htr_B, hε₀_nn, habs_nn]
  have hptr_A : opNormBoundGen (partialTraceRight (filterA hH B) - 1) ε := by
    have hdecomp : partialTraceRight (filterA hH B) - 1 =
        ((s_fac : ℝ) : ℂ) • (partialTraceRight (hermExp hH_E B) - 1) +
        (((s_fac - 1 : ℝ)) : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) := by
      rw [hA_eq, partialTraceRight_smul]
      ext i j; simp [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply]; ring
    rw [hdecomp]
    have h1 : opNormBoundGen (((s_fac : ℝ) : ℂ) • (partialTraceRight (hermExp hH_E B) - 1)) (s_fac * ε₀) := by
      have h := opNormBoundGen_smul ((s_fac : ℝ) : ℂ) hptr_B
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs_nn] at h
    have h2 : opNormBoundGen ((((s_fac - 1 : ℝ)) : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)) (3 * ε₀) := by
      have h := opNormBoundGen_smul (((s_fac - 1 : ℝ)) : ℂ) (opNormBoundGen_one (ι := Fin (2 ^ N)))
      rw [Complex.norm_real, Real.norm_eq_abs, mul_one] at h
      exact opNormBoundGen_mono h hs_fac_sub
    refine opNormBoundGen_mono (opNormBoundGen_add h1 h2) ?_
    dsimp only [ε]; nlinarith only [hs_hi, hε₀_nn]
  have hA_P : opNormBoundGen
      (filterA hH B - (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ PauliCluster.ketBra ω ω) ε := by
    set P : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ :=
      (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ PauliCluster.ketBra ω ω
    have hdecomp : filterA hH B - P =
        ((s_fac : ℝ) : ℂ) • (hermExp hH_E B - P) + (((s_fac - 1 : ℝ)) : ℂ) • P := by
      rw [hA_eq]; ext i j; simp [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply]; ring
    rw [hdecomp]
    have h1 : opNormBoundGen (((s_fac : ℝ) : ℂ) • (hermExp hH_E B - P)) (s_fac * ε₀) := by
      have h := opNormBoundGen_smul ((s_fac : ℝ) : ℂ) hfilt_B
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs_nn] at h
    have hP_op : opNormBoundGen P 1 := by
      have hk : opNormBoundGen (PauliCluster.ketBra ω ω) 1 := opNormBoundGen_ketBra hω
      simpa [P] using opNormBoundGen_kron (opNormBoundGen_one (ι := Fin (2 ^ N))) hk
    have h2 : opNormBoundGen ((((s_fac - 1 : ℝ)) : ℂ) • P) (3 * ε₀) := by
      have h := opNormBoundGen_smul (((s_fac - 1 : ℝ)) : ℂ) hP_op
      rw [Complex.norm_real, Real.norm_eq_abs, mul_one] at h
      exact opNormBoundGen_mono h hs_fac_sub
    refine opNormBoundGen_mono (opNormBoundGen_add h1 h2) ?_
    dsimp only [ε]; nlinarith only [hs_hi, hε₀_nn]
  -- Step 3: High-energy partial-trace bound `η_hi = 2 * Real.exp (-B * g / 4)`!
  set z₀ := energyShift hH B
  set E₀ := hermGroundEnergy hH
  set τ := -(Real.log (1 - ε)) / B
  have hspec_s := low_energy_spectrum_of_filter_approx hHs hB (by linarith only [hε_le] : ε < 1 / 2) hω hA_P
  obtain ⟨hS_low_card, hS_low_bds, _, _⟩ := hspec_s
  obtain ⟨hdich_s, hcard_W⟩ := shifted_spectrum_dich_and_card hH z₀ hHs (by linarith only [hWg, hg_pos] : W < g) hgap_dich
  rw [hgap_card] at hcard_W
  -- Show `{j | λ_j ≤ τ} = {j | λ_j ≤ E₀ - z₀ + W}` because both are downward-closed of card `2^N`!
  set S_τ := Finset.univ.filter fun j : Fin (2 ^ N) × α => hHs.eigenvalues j ≤ τ
  set S_W := Finset.univ.filter fun j : Fin (2 ^ N) × α => hHs.eigenvalues j ≤ E₀ - z₀ + W
  have hS_τ_card : S_τ.card = 2 ^ N := hS_low_card
  have hS_W_card : S_W.card = 2 ^ N := hcard_W
  have hS_eq : S_τ = S_W := by
    by_cases hcmp : τ ≤ E₀ - z₀ + W
    · exact Finset.eq_of_subset_of_card_le
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hj).2 hcmp⟩)
        (by rw [hS_τ_card, hS_W_card])
    · exact (Finset.eq_of_subset_of_card_le
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hj).2 (le_of_not_ge hcmp)⟩)
        (by rw [hS_τ_card, hS_W_card])).symm
  -- Lower bound `E₀ - z₀ ≥ -(log (1 + ε)) / B ≥ -g / 4`, hence `j ∉ S_τ → hHs.eigenvalues j ≥ g / 2`!
  have hE0_z0_lo : -(g / 4) ≤ E₀ - z₀ := by
    obtain ⟨j₁, hj₁⟩ := exists_eigenvalue_eq_matGroundEnergy_gen hHs
    have hj₁_eq : hHs.eigenvalues j₁ = E₀ - z₀ :=
      hj₁.trans ((matGroundEnergy_eq_hermGroundEnergy_local hHs).trans (hermGroundEnergy_sub_scalar_local hH z₀ hHs))
    have hj₁_in : j₁ ∈ S_τ := by
      rw [hS_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith only [hj₁_eq, hW_nn]⟩
    have hlo1 : -(Real.log (1 + ε)) / B ≤ E₀ - z₀ := by rw [← hj₁_eq]; exact (hS_low_bds j₁ hj₁_in).1
    have hlog_le : Real.log (1 + ε) ≤ 1 / 4 := by
      calc Real.log (1 + ε) ≤ (1 + ε) - 1 := Real.log_le_sub_one_of_pos (by dsimp only [ε]; linarith only [hε₀_nn])
        _ = ε := by ring
        _ ≤ 1 / 4 := hε_le
    have hdiv_le : Real.log (1 + ε) / B ≤ g / 4 := by
      rw [div_le_iff₀ hB]; nlinarith only [hlog_le, hBg]
    have hneg_div : -(Real.log (1 + ε)) / B = -(Real.log (1 + ε) / B) := neg_div _ _
    linarith only [hlo1, hdiv_le, hneg_div]
  have hhi_eig : ∀ j : Fin (2 ^ N) × α, ¬ (hHs.eigenvalues j ≤ τ) → g / 2 ≤ hHs.eigenvalues j := fun j hj => by
    have hj_not : j ∉ S_W := by rw [← hS_eq]; simpa [S_τ] using hj
    have hj_nle : ¬ (hHs.eigenvalues j ≤ E₀ - z₀ + W) := by simpa [S_W] using hj_not
    have hj_ge := (hdich_s j).resolve_left hj_nle
    have hstep : g / 2 ≤ E₀ - z₀ + g := by linarith only [hE0_z0_lo, hg_pos]
    exact le_trans hstep hj_ge
  -- Pointwise operator inequality `|rayleighG ((1 - Proj)(A - A²)) v| ≤ exp(-B g / 4) * rayleighG (hermExp hHs (B/2)) v`!
  set M_hi := (1 - lowEnergyProj hH B ε) * (filterA hH B - filterA hH B * filterA hH B)
  have hM_hi_func : M_hi = hermFunGen hHs
      (fun x => (if x ≤ τ then 0 else 1) * (Real.exp (-B * x) - Real.exp (-2 * B * x))) := by
    have h1mP : (1 : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ) - lowEnergyProj hH B ε =
        hermFunGen hHs (fun x => if x ≤ τ then 0 else 1) := by
      unfold lowEnergyProj
      rw [← hermFunGen_one hHs, hermFunGen_sub_local]
      congr 1; funext x; split_ifs <;> ring
    have hAmAA : filterA hH B - filterA hH B * filterA hH B =
        hermFunGen hHs (fun x => Real.exp (-B * x) - Real.exp (-2 * B * x)) := by
      unfold filterA hermExp
      rw [hermFunGen_mul, hermFunGen_sub_local]
      congr 1; funext x
      rw [← Real.exp_add]; congr 2; ring
    dsimp only [M_hi]; rw [h1mP, hAmAA, hermFunGen_mul]
  have hM_hi_herm : M_hi.IsHermitian := by rw [hM_hi_func]; exact hermFunGen_isHermitian _ _
  have hray_hi : ∀ v : Fin (2 ^ N) × α → ℂ,
      |rayleighG M_hi v| ≤
        rayleighG (((Real.exp (-B * g / 4) : ℝ) : ℂ) • hermExp hHs (B / 2)) v := fun v => by
    have hsmul_ray : rayleighG (((Real.exp (-B * g / 4) : ℝ) : ℂ) • hermExp hHs (B / 2)) v =
        Real.exp (-B * g / 4) * rayleighG (hermExp hHs (B / 2)) v := by
      unfold rayleighG
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [hsmul_ray, hM_hi_func]
    set f : ℝ → ℝ := fun x => (if x ≤ τ then 0 else 1) * (Real.exp (-B * x) - Real.exp (-2 * B * x))
    have hrf := hermFunGen_rayleigh_local hHs f v
    have hre := hermFunGen_rayleigh_local hHs (fun x => Real.exp (-(B / 2) * x)) v
    change |rayleighG (hermFunGen hHs f) v| ≤ Real.exp (-B * g / 4) * rayleighG (hermFunGen hHs (fun x => Real.exp (-(B / 2) * x))) v
    rw [hrf, hre, Finset.mul_sum]
    calc |∑ j, f (hHs.eigenvalues j) * Complex.normSq ((hHs.eigenvectorUnitary.1ᴴ *ᵥ v) j)|
        ≤ ∑ j, |f (hHs.eigenvalues j) * Complex.normSq ((hHs.eigenvectorUnitary.1ᴴ *ᵥ v) j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, Real.exp (-B * g / 4) * (Real.exp (-(B / 2) * hHs.eigenvalues j) *
            Complex.normSq ((hHs.eigenvectorUnitary.1ᴴ *ᵥ v) j)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (Complex.normSq_nonneg _), ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
          dsimp only [f]
          by_cases hj : hHs.eigenvalues j ≤ τ
          · rw [ite_eq_left hj, zero_mul, abs_zero]; positivity
          · rw [ite_eq_right hj, one_mul]
            have hge := hhi_eig j hj
            have h2B_le : Real.exp (-2 * B * hHs.eigenvalues j) ≤ Real.exp (-B * hHs.eigenvalues j) :=
              Real.exp_le_exp.mpr (by nlinarith only [hB, hge, hg_pos])
            rw [abs_of_nonneg (by linarith only [h2B_le])]
            have hsub_le : Real.exp (-B * hHs.eigenvalues j) - Real.exp (-2 * B * hHs.eigenvalues j) ≤
                Real.exp (-B * hHs.eigenvalues j) := by linarith [Real.exp_pos (-2 * B * hHs.eigenvalues j)]
            refine le_trans hsub_le ?_
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by nlinarith only [hB, hge])
  -- Bound `partialTraceRight (hermExp hHs (B / 2))` by `2`!
  have hptr_half_Hs : opNormBoundGen (partialTraceRight (hermExp hHs (B / 2))) 2 := by
    have hsc : hermExp hHs (B / 2) =
        ((Real.exp ((B / 2) * (z₀ - E_star)) : ℝ) : ℂ) • hermExp hH_E (B / 2) := by
      have h1 := PauliCluster.hermExp_sub_scalar hH z₀ (B / 2) hHs
      have h2 := PauliCluster.hermExp_sub_scalar hH E_star (B / 2) hH_E
      refine h1.trans ?_
      rw [h2, smul_smul, ← Complex.ofReal_mul]
      congr 1; congr 1; rw [← Real.exp_add]; congr 1; ring
    have hexp_le : Real.exp ((B / 2) * (z₀ - E_star)) ≤ 3 / 2 := by
      have hu : (B / 2) * (z₀ - E_star) ≤ 3 / 20 := by
        have h1 := (abs_le.mp hBz_abs).2; linarith only [h1, hε₀]
      have hq := Real.exp_bound (x := (3 / 20 : ℝ)) (by norm_num) (n := 2) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, pow_one, div_one, zero_add] at hq
      norm_num at hq
      have h320 := (abs_le.mp hq).2
      exact le_trans (Real.exp_le_exp.mpr hu) (by linarith only [h320])
    have hptr_E_le : opNormBoundGen (partialTraceRight (hermExp hH_E (B / 2))) (1 + ε₀) := by
      have hrew : partialTraceRight (hermExp hH_E (B / 2)) =
          (partialTraceRight (hermExp hH_E (B / 2)) - 1) + 1 := by abel
      rw [hrew]
      have h := opNormBoundGen_add hptr_half (opNormBoundGen_one (ι := Fin (2 ^ N)))
      exact opNormBoundGen_mono h (by linarith)
    rw [hsc, partialTraceRight_smul]
    have h := opNormBoundGen_smul ((Real.exp ((B / 2) * (z₀ - E_star)) : ℝ) : ℂ) hptr_E_le
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h
    exact opNormBoundGen_mono h (by nlinarith only [hexp_le, hε₀, hε₀_nn, Real.exp_pos ((B / 2) * (z₀ - E_star))])
  refine ⟨hε_le, hBz_abs, hr_bd, hptr_A, hA_P, ?_⟩
  refine opNormBoundGen_of_herm_rayleigh (partialTraceRight_isHermitian hM_hi_herm) (by positivity) fun x => ?_
  have h1 := partialTraceRight_rayleigh_abs_le hray_hi x
  rw [partialTraceRight_smul] at h1
  have h2 : rayleighG (((Real.exp (-B * g / 4) : ℝ) : ℂ) • partialTraceRight (hermExp hHs (B / 2))) x =
      Real.exp (-B * g / 4) * rayleighG (partialTraceRight (hermExp hHs (B / 2))) x := by
    unfold rayleighG
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [h2] at h1
  have h3 := (abs_le.mp (abs_rayleighG_le_of_opNormBoundGen hptr_half_Hs x)).2
  calc |rayleighG (partialTraceRight M_hi) x|
      ≤ Real.exp (-B * g / 4) * rayleighG (partialTraceRight (hermExp hHs (B / 2))) x := h1
    _ ≤ Real.exp (-B * g / 4) * (2 * normSqG x) := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = 2 * Real.exp (-B * g / 4) * normSqG x := by ring

/-! ### Part 4F: Universal Constant Spectral Gap `g_net > 0` (at `t = L`, `K_ξ = 12`) -/

set_option backward.isDefEq.respectTransparency false in
/-- **Universal Constant Spectral Gap Theorem (`universal_graph_gap`, Section 6.2)**:
    Applying `filter_and_log_bounds_of_tendsto` ONCE at `a_t = 2, K_ξ = 12, t = L` gives a SINGLE
    universal constant spectral gap `g_net > 0`, decay rate `c_g > 0`, and threshold `C_Lg > 0`
    (ALL depending ONLY on `h`, completely independent of `N, L, x`, and any later choice of `C_pow`
    or `K_ξ`!) such that for EVERY max-degree-3 graph `(N, lenEdges)` (`N ≥ 1`, `m_e ∈ [L, 2 L]`,
    `L ≥ C_Lg * (log (N + 2) + 1)`) and EVERY intact mask `intact`, `segsActHam N (subsetSegs lenEdges (List.range N) intact)`
    has EXACTLY `2^N` eigenvalues in `[E₀, E₀ + 64 * exp(-c_g * L)]` and ALL remaining eigenvalues
    `≥ E₀ + g_net` (with `64 * exp(-c_g * L) ≤ g_net / 16`)! -/
theorem universal_graph_gap {h : BaseTraceHyp} (S : StarUnitaryData h) :
    ∃ (g_net c_g C_Lg : ℝ) (_ : 0 < g_net) (_ : 0 < c_g) (hCLg_ge : 24 * 12 * ((S.a_star0 : ℝ) + 2) ≤ C_Lg),
      ∀ {N : ℕ} (_hN : 1 ≤ N) (lenEdges : List (ℕ × ℕ × ℕ)) (L : ℕ)
        (_hL_C : C_Lg * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ))
        (hvalid : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ L ≤ e.2.2 ∧ e.2.2 ≤ 2 * L)
        (hdeg : ∀ v : Fin N, Fintype.card (Inc
          (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩ : Fin N))
          (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩ : Fin N)) v) ≤ 3)
        (intact : List ℕ),
          let segs := subsetSegs lenEdges (List.range N) intact
          have hval_segs : ValidSegs N segs := by
            have h' := subsetSegs_valid (edges := lenEdges) (verts := List.range N) (intact := intact)
              (fun e he => ⟨(hvalid e he).2.2.1, by
                have hlog : 0 ≤ Real.log ((N : ℝ) + 2) :=
                  Real.log_nonneg (by have hNr : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr _hN; linarith only [hNr])
                have hCL2 : (2 : ℝ) ≤ C_Lg := by
                  have hnn : (0 : ℝ) ≤ (S.a_star0 : ℝ) := Nat.cast_nonneg _
                  linarith only [hnn, hCLg_ge]
                have hL_ge : (2 : ℝ) ≤ (L : ℝ) := by nlinarith only [_hL_C, hlog, hCL2]
                have hL2 : 2 ≤ L := by exact_mod_cast hL_ge
                have := (hvalid e he).2.2.2.1; omega⟩)
            simpa [List.length_range] using h'
          let hH := segsActHam_isHermitian N segs hval_segs
          let E₀ := hermGroundEnergy hH
          let W := 64 * Real.exp (-c_g * (L : ℝ))
          W ≤ g_net / 16 ∧
          (Finset.univ.filter fun i => hH.eigenvalues i ≤ E₀ + W).card = 2 ^ N ∧
          (∀ i, hH.eigenvalues i ≤ E₀ + W ∨ E₀ + g_net ≤ hH.eigenvalues i) := by
  obtain ⟨c_net, C_L, hc_net, hCL_ge, hfilt⟩ := filter_and_log_bounds_of_tendsto S 2 (by norm_num) 12 le_rfl
  let g_net : ℝ := c_net / 2
  have hg_net : 0 < g_net := by positivity
  let C_extra : ℝ := (Real.log (1024 / g_net + 100) + 4) / c_net
  let C_Lg : ℝ := max C_L C_extra
  have hCLg_ge : 24 * 12 * ((S.a_star0 : ℝ) + 2) ≤ C_Lg := by
    have h1 : 24 * 12 * ((S.a_star0 : ℝ) + 2) ≤ C_L := by simpa using hCL_ge
    exact le_trans h1 (le_max_left _ _)
  refine ⟨g_net, c_net, C_Lg, hg_net, hc_net, hCLg_ge, ?_⟩
  intro N hN lenEdges L hL_C hvalid hdeg intact segs hval_segs hH E₀ W
  have hlogN_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by have hNr : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN; linarith only [hNr])
  have hL_CL : C_L * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hlogN_nn])) hL_C
  have hL_ge_CL : C_L ≤ (L : ℝ) := by
    have hCL_nn : 0 ≤ C_L := le_trans (by positivity) hCL_ge
    nlinarith only [hL_CL, hlogN_nn, hCL_nn]
  have hL_ge_extra : C_extra ≤ (L : ℝ) := by
    have hCe_nn : 0 ≤ C_extra := div_nonneg (by
      have h1 : 0 ≤ Real.log (1024 / g_net + 100) :=
        Real.log_nonneg (by have := div_pos (by norm_num : (0 : ℝ) < 1024) hg_net; linarith only [this])
      linarith only [h1]) hc_net.le
    have h1 : C_extra * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith only [hlogN_nn])) hL_C
    nlinarith only [h1, hlogN_nn, hCe_nn]
  have haS : S.a_star0 ≤ L / 12 := by
    have hr : (12 * S.a_star0 : ℝ) ≤ (L : ℝ) := by
      have : (0 : ℝ) ≤ (S.a_star0 : ℝ) := Nat.cast_nonneg _
      have h1 : 24 * ((12 : ℕ) : ℝ) * ((S.a_star0 : ℝ) + 2) ≤ (L : ℝ) := le_trans hCL_ge hL_ge_CL
      norm_num at h1; linarith only [h1, this]
    have hnat : 12 * S.a_star0 ≤ L := by exact_mod_cast hr
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 12)).mpr (by omega)
  have hL_ge_2a2 : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ 2 * (L / 12) + 2 ≤ e.2.2 := fun e he => by
    have hv := hvalid e he
    have hL24 : 24 ≤ L := by
      have hr : (24 : ℝ) ≤ (L : ℝ) := by
        have h1 : 24 * ((12 : ℕ) : ℝ) * ((S.a_star0 : ℝ) + 2) ≤ (L : ℝ) := le_trans hCL_ge hL_ge_CL
        have : (0 : ℝ) ≤ (S.a_star0 : ℝ) := Nat.cast_nonneg _
        norm_num at h1; linarith only [h1, this]
      exact_mod_cast hr
    exact ⟨hv.1, hv.2.1, hv.2.2.1, by omega⟩
  let x : Fin lenEdges.length → Bool := fun e => intact.contains e.val
  obtain ⟨V, hV1, hV2, hV_tend⟩ := coordActHam_equiv_and_tendsto S lenEdges (L / 12) haS hL_ge_2a2 hdeg x intact (fun _ => rfl)
  let mE := lenEdges.length
  let src : Fin mE → Fin N := fun e => ⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩
  let dst : Fin mE → Fin N := fun e => ⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩
  let mLen : Fin mE → ℕ := fun e => (lenEdges[e.val]'e.isLt).2.2
  let E_star := graphRefOffset h src dst mLen hdeg x
  let H_coord := V * segsActHam N segs hval_segs * Vᴴ
  have hH_coord : H_coord.IsHermitian := by
    dsimp only [H_coord]
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hH.eq, Matrix.mul_assoc]
  let H_sh := H_coord - ((E_star : ℝ) : ℂ) • 1
  have hH_sh : H_sh.IsHermitian := by
    dsimp only [H_sh]
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
      hH_coord.eq, RCLike.star_def, Complex.conj_ofReal]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have h1 : 24 * ((12 : ℕ) : ℝ) * ((S.a_star0 : ℝ) + 2) ≤ (L : ℝ) := le_trans hCL_ge hL_ge_CL
    have : (0 : ℝ) ≤ (S.a_star0 : ℝ) := Nat.cast_nonneg _
    norm_num at h1; linarith only [h1, this]
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by
    have h1 : 24 * ((12 : ℕ) : ℝ) * ((S.a_star0 : ℝ) + 2) ≤ (L : ℝ) := le_trans hCL_ge hL_ge_CL
    have : (0 : ℝ) ≤ (S.a_star0 : ℝ) := Nat.cast_nonneg _
    norm_num at h1; linarith only [h1, this]
  obtain ⟨ht1, ht2⟩ := hV_tend hH_coord hH_sh hL_pos.le
  obtain ⟨hδ_le, _, _, ω, hω, hA_P⟩ := hfilt hN lenEdges L hL_CL hvalid hdeg haS x hH_sh
    (t := (L : ℝ)) (by linarith only [hL_pos]) (by linarith only [hL_pos]) ht1 ht2
  set δ := 24 * Real.exp (-c_net * (L : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hspec := low_energy_spectrum_of_filter_approx hH_sh hL_pos (by linarith only [hδ_le] : δ < 1 / 2) hω hA_P
  obtain ⟨hS_card, hS_bds, hS_hi, hS_gap⟩ := hspec
  -- Check `W ≤ g_net / 16` and `-(log(1 - δ) - log(1 + δ)) / L ≤ W` and `g_net ≤ log((1 - δ) / δ) / L`!
  have hcL_extra : Real.log (1024 / g_net + 100) + 4 ≤ c_net * (L : ℝ) := by
    dsimp only [C_extra] at hL_ge_extra
    have hmul := mul_le_mul_of_nonneg_left hL_ge_extra hc_net.le
    rwa [mul_div_cancel₀ _ hc_net.ne'] at hmul
  have hexp_sm : Real.exp (-c_net * (L : ℝ)) ≤ g_net / 1024 := by
    have h1 : 1024 / g_net ≤ Real.exp (c_net * (L : ℝ)) := by
      have hlt : Real.log (1024 / g_net + 100) ≤ c_net * (L : ℝ) := by linarith only [hcL_extra]
      have he := Real.exp_le_exp.mpr hlt
      rw [Real.exp_log (by positivity)] at he; linarith only [he]
    rw [neg_mul, Real.exp_neg]
    have hpos := Real.exp_pos (c_net * (L : ℝ))
    have hmul := mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hpos).le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1024)]
    have hmul2 := mul_le_mul_of_nonneg_left hmul hg_net.le
    rw [← mul_assoc, mul_div_cancel₀ _ hg_net.ne'] at hmul2
    have hrw : (Real.exp (c_net * (L : ℝ)))⁻¹ * 1024 = 1024 * (Real.exp (c_net * (L : ℝ)))⁻¹ := by ring
    linarith only [hmul2, hrw]
  have hW_le : W ≤ g_net / 16 := by dsimp only [W]; linarith only [hexp_sm]
  -- Width bound: `(log (1 + δ) - log (1 - δ)) / L ≤ 64 * exp(-c_net * L) = W`!
  have hwidth_le : (-(Real.log (1 - δ)) / (L : ℝ)) - (-(Real.log (1 + δ)) / (L : ℝ)) ≤ W := by
    have hlog1 : Real.log (1 + δ) ≤ δ := by
      have := Real.log_le_sub_one_of_pos (by linarith only [hδ_pos] : 0 < 1 + δ); linarith only [this]
    have hlog2 : -Real.log (1 - δ) ≤ (4 / 3 : ℝ) * δ := by
      have h1m : 0 < 1 - δ := by linarith only [hδ_le]
      have hinv_le : (1 - δ)⁻¹ - 1 ≤ (4 / 3 : ℝ) * δ := by
        have h1 : (1 - δ) * (1 + (4 / 3 : ℝ) * δ) = 1 + (1 / 3 : ℝ) * δ - (4 / 3 : ℝ) * δ ^ 2 := by ring
        have hge : 1 ≤ (1 - δ) * (1 + (4 / 3 : ℝ) * δ) := by nlinarith only [h1, hδ_pos, hδ_le]
        have hle : (1 - δ)⁻¹ ≤ 1 + (4 / 3 : ℝ) * δ := by rw [inv_eq_one_div, div_le_iff₀ h1m]; linarith only [hge]
        linarith only [hle]
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1m)
      rw [Real.log_inv] at h; linarith only [h, hinv_le]
    have hnum : -Real.log (1 - δ) - -Real.log (1 + δ) ≤ (7 / 3 : ℝ) * δ := by linarith only [hlog1, hlog2]
    have hdiv : (-Real.log (1 - δ) - -Real.log (1 + δ)) / (L : ℝ) ≤ (7 / 3 : ℝ) * δ :=
      le_trans (div_le_div_of_nonneg_right hnum hL_pos.le) (div_le_self (by positivity) hL_ge1)
    have hsub : -(Real.log (1 - δ)) / (L : ℝ) - -(Real.log (1 + δ)) / (L : ℝ) =
        (-Real.log (1 - δ) - -Real.log (1 + δ)) / (L : ℝ) := by ring
    rw [hsub]
    dsimp only [W, δ] at hdiv ⊢
    nlinarith only [hdiv, Real.exp_pos (-c_net * (L : ℝ))]
  -- Gap bound: `g_net ≤ Real.log ((1 - δ) / δ) / L`!
  have hgap_ge : g_net ≤ Real.log ((1 - δ) / δ) / (L : ℝ) := by
    rw [le_div_iff₀ hL_pos]
    have hlog_div : Real.log ((1 - δ) / δ) = Real.log (1 - δ) - Real.log 24 + c_net * (L : ℝ) := by
      dsimp only [δ]
      rw [Real.log_div (by linarith only [hδ_le]) hδ_pos.ne',
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [hlog_div]
    have hhalf : g_net * (L : ℝ) = (c_net * (L : ℝ)) / 2 := by dsimp only [g_net]; ring
    have hlog100_4 : 4 ≤ Real.log (1024 / g_net + 100) := by
      have h100 : Real.exp 4 ≤ 1024 / g_net + 100 := by
        have h1 := Real.exp_one_lt_d9
        have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        have hpos : 0 < 1024 / g_net := by positivity
        rw [h4]
        have hsq : Real.exp 1 ^ 2 < 8 := by nlinarith only [h1, Real.exp_pos 1]
        have h4lt : Real.exp 1 ^ 4 < 64 := by
          have : Real.exp 1 ^ 4 = (Real.exp 1 ^ 2) ^ 2 := by ring
          rw [this]; nlinarith only [hsq, sq_nonneg (Real.exp 1)]
        linarith only [h4lt, hpos]
      calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
        _ ≤ Real.log (1024 / g_net + 100) := Real.log_le_log (Real.exp_pos 4) h100
    have hlog1m_half : -(1 / 2 : ℝ) ≤ Real.log (1 - δ) := by
      have h1 : Real.exp (-(1 / 2 : ℝ)) ≤ 1 - δ := by
        have h2 : (15 / 16 : ℝ) ≤ 1 - δ := by linarith only [hδ_le]
        have hexp_le : Real.exp (-(1 / 2 : ℝ)) ≤ 15 / 16 := by
          have hadd : (1 / 2 : ℝ) + 1 ≤ Real.exp (1 / 2 : ℝ) := Real.add_one_le_exp (1 / 2 : ℝ)
          rw [Real.exp_neg]
          have hpos := Real.exp_pos (1 / 2 : ℝ)
          rw [inv_eq_one_div, div_le_div_iff₀ hpos (by norm_num)]
          linarith only [hadd]
        linarith only [h2, hexp_le]
      calc -(1 / 2 : ℝ) = Real.log (Real.exp (-(1 / 2 : ℝ))) := (Real.log_exp _).symm
        _ ≤ Real.log (1 - δ) := Real.log_le_log (Real.exp_pos _) h1
    have hlog24_35 : Real.log 24 ≤ 7 / 2 := by
      have hsq : (24 : ℝ) ^ 2 ≤ Real.exp 7 := by
        have h1 := Real.exp_one_gt_d9
        have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
        have hp2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [h1]
        have hp7 : (2.7 : ℝ) ^ 7 ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) hp2 7
        rw [← h7] at hp7
        norm_num at hp7; linarith only [hp7]
      have h1 : 2 * Real.log 24 ≤ 7 := by
        calc 2 * Real.log 24 = Real.log ((24 : ℝ) ^ 2) := by rw [Real.log_pow]; push_cast; ring
          _ ≤ Real.log (Real.exp 7) := Real.log_le_log (by norm_num) hsq
          _ = 7 := Real.log_exp 7
      linarith only [h1]
    linarith only [hhalf, hlog1m_half, hlog24_35, hlog100_4, hcL_extra]
  -- Translate the spectral dichotomy & card from `H_sh = V * H * Vᴴ - E_star • 1` back to `H`!
  set E₀_sh := hermGroundEnergy hH_sh
  have hE₀_sh_eq : E₀_sh = E₀ - E_star := by
    have h1 := hermGroundEnergy_sub_scalar_local hH_coord E_star hH_sh
    have h2 := WireTrotter.hermGroundEnergy_conj_unitary hH hH_coord V hV1 hV2 rfl
    exact h1.trans (congrArg (· - E_star) h2)
  have hE₀_sh_in : -(Real.log (1 + δ)) / (L : ℝ) ≤ E₀_sh ∧ E₀_sh ≤ -(Real.log (1 - δ)) / (L : ℝ) := by
    obtain ⟨j₀, hj₀⟩ := exists_eigenvalue_eq_matGroundEnergy_gen hH_sh
    have hj₀_eq : hH_sh.eigenvalues j₀ = E₀_sh := hj₀.trans (matGroundEnergy_eq_hermGroundEnergy_local hH_sh)
    have hne : (Finset.univ.filter fun i => hH_sh.eigenvalues i ≤ -(Real.log (1 - δ)) / (L : ℝ)).Nonempty :=
      Finset.card_pos.mp (by rw [hS_card]; positivity)
    obtain ⟨j₁, hj₁⟩ := hne
    have hj₀_le : hH_sh.eigenvalues j₀ ≤ -(Real.log (1 - δ)) / (L : ℝ) :=
      le_trans (hj₀_eq ▸ hermGroundEnergy_le_eigenvalues hH_sh j₁) (Finset.mem_filter.mp hj₁).2
    have hj₀_mem : j₀ ∈ Finset.univ.filter fun i => hH_sh.eigenvalues i ≤ -(Real.log (1 - δ)) / (L : ℝ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_le⟩
    rw [← hj₀_eq]; exact hS_bds j₀ hj₀_mem
  have hdich_sh : ∀ i, hH_sh.eigenvalues i ≤ E₀_sh + W ∨ E₀_sh + g_net ≤ hH_sh.eigenvalues i := fun i => by
    by_cases hi : hH_sh.eigenvalues i ≤ -(Real.log (1 - δ)) / (L : ℝ)
    · left; linarith only [hi, hE₀_sh_in.1, hwidth_le]
    · right
      obtain ⟨j₀, hj₀⟩ := exists_eigenvalue_eq_matGroundEnergy_gen hH_sh
      have hj₀_eq : hH_sh.eigenvalues j₀ = E₀_sh := hj₀.trans (matGroundEnergy_eq_hermGroundEnergy_local hH_sh)
      have hj₀_mem : j₀ ∈ Finset.univ.filter fun j => hH_sh.eigenvalues j ≤ -(Real.log (1 - δ)) / (L : ℝ) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith only [hj₀_eq, hE₀_sh_in.2]⟩
      have hi_not : i ∉ Finset.univ.filter fun j => hH_sh.eigenvalues j ≤ -(Real.log (1 - δ)) / (L : ℝ) := by
        simpa using hi
      have hgap_ij := hS_gap j₀ hj₀_mem i hi_not
      linarith only [hgap_ij, hj₀_eq, hgap_ge]
  have hcard_sh : (Finset.univ.filter fun i => hH_sh.eigenvalues i ≤ E₀_sh + W).card = 2 ^ N := by
    have hset : (Finset.univ.filter fun i => hH_sh.eigenvalues i ≤ E₀_sh + W) =
        (Finset.univ.filter fun i => hH_sh.eigenvalues i ≤ -(Real.log (1 - δ)) / (L : ℝ)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h1
        by_contra h2
        obtain ⟨j₀, hj₀⟩ := exists_eigenvalue_eq_matGroundEnergy_gen hH_sh
        have hj₀_eq : hH_sh.eigenvalues j₀ = E₀_sh := hj₀.trans (matGroundEnergy_eq_hermGroundEnergy_local hH_sh)
        have hj₀_mem : j₀ ∈ Finset.univ.filter fun j => hH_sh.eigenvalues j ≤ -(Real.log (1 - δ)) / (L : ℝ) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith only [hj₀_eq, hE₀_sh_in.2]⟩
        have hgap_ij := hS_gap j₀ hj₀_mem i (by simpa using h2)
        linarith only [hgap_ij, hj₀_eq, hgap_ge, h1, hW_le, hg_net]
      · intro h1; linarith only [h1, hE₀_sh_in.1, hwidth_le]
    rw [hset, hS_card]
  -- Shift `H_sh` back to `H_coord = H_sh - (-E_star) • 1`, then conjugate back to `H` via `Vᴴ`!
  have hH_coord_eq : H_coord = H_sh - (((-E_star : ℝ)) : ℂ) • 1 := by
    dsimp only [H_sh]; ext a b; simp [Matrix.sub_apply, Matrix.smul_apply]
  have hH_coord_from_sh : (H_sh - (((-E_star : ℝ)) : ℂ) • 1).IsHermitian := by
    rw [← hH_coord_eq]; exact hH_coord
  obtain ⟨hdich_c', hcard_c'⟩ := shifted_spectrum_dich_and_card hH_sh (-E_star) hH_coord_from_sh
    (by linarith only [hW_le, hg_net] : W < g_net) hdich_sh
  rw [hcard_sh] at hcard_c'
  have hE0_back : E₀_sh - (-E_star) = E₀ := by linarith only [hE₀_sh_eq]
  rw [hE0_back] at hdich_c' hcard_c'
  -- Transport spectrum from `H_coord_from_sh` to `H = Vᴴ * H_coord * V` using `hermFunGen_trace_conj_unitary`!
  have hVH : Vᴴ * (H_sh - (((-E_star : ℝ)) : ℂ) • 1) * Vᴴᴴ = segsActHam N segs hval_segs := by
    rw [← hH_coord_eq, conjTranspose_conjTranspose]
    dsimp only [H_coord]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV2, Matrix.one_mul, Matrix.mul_one]
  have hV'1 : Vᴴ * Vᴴᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hV2
  have hV'2 : Vᴴᴴ * Vᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hV1
  have hsum_eq : ∀ f : ℝ → ℝ, ∑ i, f (hH.eigenvalues i) = ∑ i, f (hH_coord_from_sh.eigenvalues i) := fun f => by
    have htr := (WireTrotter.hermFunGen_trace_conj_unitary hH_coord_from_sh hH Vᴴ hV'1 hV'2 hVH f).1
    rw [hermFunGen_trace, hermFunGen_trace] at htr
    exact Complex.ofReal_inj.mp (by simpa only [Complex.ofReal_sum] using htr)
  have hdich_H : ∀ i, hH.eigenvalues i ≤ E₀ + W ∨ E₀ + g_net ≤ hH.eigenvalues i := fun i => by
    let f_bad : ℝ → ℝ := fun x => if E₀ + W < x ∧ x < E₀ + g_net then 1 else 0
    have h0 : ∑ k, f_bad (hH.eigenvalues k) = 0 := by
      rw [hsum_eq f_bad]
      refine Finset.sum_eq_zero fun k _ => ?_
      dsimp only [f_bad]
      rcases hdich_c' k with h1 | h2
      · rw [ite_eq_right (fun h => by linarith only [h.1, h1])]
      · rw [ite_eq_right (fun h => by linarith only [h.2, h2])]
    have hle0 : f_bad (hH.eigenvalues i) ≤ 0 := by
      have h1 := Finset.single_le_sum (f := fun k => f_bad (hH.eigenvalues k))
        (fun k _ => by dsimp only [f_bad]; split_ifs <;> norm_num) (Finset.mem_univ i)
      linarith only [h1, h0]
    by_contra hnot; push Not at hnot
    have h1 : f_bad (hH.eigenvalues i) = 1 := by dsimp only [f_bad]; rw [ite_eq_left hnot]
    linarith only [h1, hle0]
  have hcard_H : (Finset.univ.filter fun i => hH.eigenvalues i ≤ E₀ + W).card = 2 ^ N := by
    let f_low : ℝ → ℝ := fun x => if x ≤ E₀ + W then 1 else 0
    have h1 := hsum_eq f_low
    simp only [f_low, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have hnat : (Finset.univ.filter fun i => hH.eigenvalues i ≤ E₀ + W).card =
        (Finset.univ.filter fun i => hH_coord_from_sh.eigenvalues i ≤ E₀ + W).card := by
      exact_mod_cast h1
    exact hnat.trans hcard_c'
  exact ⟨hW_le, hcard_H, hdich_H⟩

/-! ### Part 4G: Kramers Degeneracy, `kronSum` Splitting, `CompSpectralSpec`, and `Sec6Params` -/

/-- **Kramers Degeneracy Theorem**: Any Hermitian operator `H` commuting with an antiunitary
    time-reversal symmetry `T = K ∘ conj` where `K` is unitary and skew-symmetric (`Kᵀ = -K`)
    has ground-state multiplicity `≥ 2`! -/
theorem kramers_ground_mult_ge_two {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H K : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (_hK1 : K * Kᴴ = 1) (hK2 : Kᴴ * K = 1) (hK_skew : Kᵀ = -K)
    (hTR : K * H.map (starRingEnd ℂ) * Kᴴ = H) :
    2 ≤ (Finset.univ.filter fun i : ι => hH.eigenvalues i = hermGroundEnergy hH).card := by
  set E₀ := hermGroundEnergy hH
  obtain ⟨v, hv_norm, hv_eig, _⟩ := exists_ground_unit_vec hH
  let vc : ι → ℂ := fun i => starRingEnd ℂ (v i)
  let w : ι → ℂ := K *ᵥ vc
  have hvc_norm : normSqG vc = 1 := by
    rw [← hv_norm]; unfold normSqG vc
    refine Finset.sum_congr rfl fun i _ => Complex.normSq_conj (v i)
  have hw_norm : normSqG w = 1 := by
    dsimp only [w]
    rw [normSq_unitary_mulVec hK2 vc, hvc_norm]
  have hH_vc : H.map (starRingEnd ℂ) *ᵥ vc = ((E₀ : ℝ) : ℂ) • vc := by
    ext i
    have hi := congrFun hv_eig i
    have hst := congrArg (starRingEnd ℂ) hi
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      map_sum, map_mul, Complex.conj_ofReal, vc] at hst ⊢
    exact hst
  have hw_eig : H *ᵥ w = ((E₀ : ℝ) : ℂ) • w := by
    calc H *ᵥ w = (K * H.map (starRingEnd ℂ) * Kᴴ) *ᵥ (K *ᵥ vc) := by rw [hTR]
      _ = K *ᵥ (H.map (starRingEnd ℂ) *ᵥ ((Kᴴ * K) *ᵥ vc)) := by
            simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      _ = K *ᵥ (H.map (starRingEnd ℂ) *ᵥ vc) := by rw [hK2, Matrix.one_mulVec]
      _ = K *ᵥ (((E₀ : ℝ) : ℂ) • vc) := by rw [hH_vc]
      _ = ((E₀ : ℝ) : ℂ) • w := by rw [Matrix.mulVec_smul]
  have hvw_orth : star v ⬝ᵥ w = 0 := by
    have hsum : star v ⬝ᵥ w = ∑ i : ι, ∑ j : ι, vc i * K i j * vc j := by
      simp only [dotProduct, Matrix.mulVec, w, Pi.star_apply, RCLike.star_def, vc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hneg : (∑ i : ι, ∑ j : ι, vc i * K i j * vc j) = -(∑ i : ι, ∑ j : ι, vc i * K i j * vc j) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hKji : K j i = -K i j := by
        have h := congrFun (congrFun hK_skew i) j
        simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
      rw [hKji]; ring
    rw [hsum]
    have h2 : (2 : ℂ) * (∑ i : ι, ∑ j : ι, vc i * K i j * vc j) = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Express `v` and `w` in the eigenbasis `U` of `hH`: both are supported on `S₀ = {i | λ_i = E₀}`!
  set U : Matrix ι ι ℂ := hH.eigenvectorUnitary.1
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hH_spec : H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ :=
    herm_spectral_decomp hH
  have hsupp : ∀ (u : ι → ℂ), H *ᵥ u = ((E₀ : ℝ) : ℂ) • u →
      ∀ i : ι, hH.eigenvalues i ≠ E₀ → (Uᴴ *ᵥ u) i = 0 := fun u hu i hne => by
    have h1 := congrArg (Uᴴ *ᵥ ·) hu
    rw [Matrix.mulVec_smul] at h1
    have h2 := congrArg (fun M => Uᴴ *ᵥ (M *ᵥ u)) hH_spec
    rw [h2] at h1
    have h3 : Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) *ᵥ (Uᴴ *ᵥ u) =
        ((E₀ : ℝ) : ℂ) • (Uᴴ *ᵥ u) := by
      simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU2, Matrix.one_mul] using h1
    have hi := congrFun h3 i
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi
    have hsub : (((hH.eigenvalues i : ℝ) : ℂ) - ((E₀ : ℝ) : ℂ)) * (Uᴴ *ᵥ u) i = 0 := by linear_combination hi
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun h => hne (Complex.ofReal_injective h))
  let a : ι → ℂ := Uᴴ *ᵥ v
  let b : ι → ℂ := Uᴴ *ᵥ w
  have hU' : Uᴴᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hU1
  have ha_norm : normSqG a = 1 := by rw [normSq_unitary_mulVec hU' v, hv_norm]
  have hb_norm : normSqG b = 1 := by rw [normSq_unitary_mulVec hU' w, hw_norm]
  have hab_orth : star a ⬝ᵥ b = 0 := by
    dsimp only [a, b]
    rw [star_mulVec, conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec, hvw_orth]
  set S₀ := Finset.univ.filter fun i : ι => hH.eigenvalues i = E₀
  by_contra hlt
  have hle1 : S₀.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have hEmpty : S₀ = ∅ := Finset.card_eq_zero.mp h0
    have ha0 : normSqG a = 0 := by
      unfold normSqG
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : hH.eigenvalues i ≠ E₀ := fun he => by
        have hmem : i ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
        rw [hEmpty] at hmem; exact Finset.notMem_empty i hmem
      simp [a, hsupp v hv_eig i hne]
    linarith only [ha_norm, ha0]
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
    have hne_i0 : ∀ i : ι, i ≠ i₀ → hH.eigenvalues i ≠ E₀ := fun i hne he => by
      have hmem : i ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      rw [hi₀, Finset.mem_singleton] at hmem; exact hne hmem
    have ha_i0 : Complex.normSq (a i₀) = 1 := by
      rw [← ha_norm]; unfold normSqG
      rw [Finset.sum_eq_single i₀]
      · intro i _ hne; simp [a, hsupp v hv_eig i (hne_i0 i hne)]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hb_i0 : Complex.normSq (b i₀) = 1 := by
      rw [← hb_norm]; unfold normSqG
      rw [Finset.sum_eq_single i₀]
      · intro i _ hne; simp [b, hsupp w hw_eig i (hne_i0 i hne)]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hdot_i0 : star (a i₀) * b i₀ = 0 := by
      rw [← hab_orth]; unfold dotProduct
      rw [Finset.sum_eq_single i₀]
      · rfl
      · intro i _ hne; simp [a, hsupp v hv_eig i (hne_i0 i hne)]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rcases mul_eq_zero.mp hdot_i0 with hza | hzb
    · have h0 : a i₀ = 0 := star_eq_zero.mp hza
      rw [h0, map_zero] at ha_i0; norm_num at ha_i0
    · rw [hzb, map_zero] at hb_i0; norm_num at hb_i0

/-- Private helpers for `trHalfMat` and `trCellMat` skew-symmetry / symmetry and time-reversal. -/
private lemma trHalfMat_kramers :
    trHalfMat * trHalfMatᴴ = 1 ∧ trHalfMatᴴ * trHalfMat = 1 ∧ trHalfMatᵀ = -trHalfMat ∧
    (∀ β : Fin 3, trHalfMat * (spinHalfComp β).map (starRingEnd ℂ) * trHalfMatᴴ = -spinHalfComp β) := by
  refine ⟨?_, ?_, ?_, fun β => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [trHalfMat, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [trHalfMat, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [trHalfMat]
  · fin_cases β <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [trHalfMat, spinHalfComp, spinHalfX, spinHalfY, spinHalfZ, Matrix.mul_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat])

private lemma trCellMat_kramers :
    trCellMat * trCellMatᴴ = 1 ∧ trCellMatᴴ * trCellMat = 1 ∧ trCellMatᵀ = trCellMat ∧
    trCellMat * cellHam.map (starRingEnd ℂ) * trCellMatᴴ = cellHam ∧
    (∀ β : Fin 3, trCellMat * (leftTipOp β).map (starRingEnd ℂ) * trCellMatᴴ = -leftTipOp β) ∧
    (∀ β : Fin 3, trCellMat * (rightTipOp β).map (starRingEnd ℂ) * trCellMatᴴ = -rightTipOp β) := by
  have h1 : trOneMat * trOneMatᴴ = 1 ∧ trOneMatᴴ * trOneMat = 1 ∧ trOneMatᵀ = trOneMat := by
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [trOneMat, Matrix.mul_apply, Fin.sum_univ_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [trOneMat, Matrix.mul_apply, Fin.sum_univ_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [trOneMat]
  have h1s : trOneMat * spin1X.map (starRingEnd ℂ) * trOneMatᴴ = -spin1X ∧
      trOneMat * spin1Y.map (starRingEnd ℂ) * trOneMatᴴ = -spin1Y ∧
      trOneMat * spin1Z.map (starRingEnd ℂ) * trOneMatᴴ = -spin1Z := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [trOneMat, spin1X, spin1Y, spin1Z, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_three])
  have hmap_k : ∀ {α β : Type} (A : Matrix α α ℂ) (B : Matrix β β ℂ),
      (A ⊗ₖ B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) ⊗ₖ B.map (starRingEnd ℂ) := fun A B => by
    ext ⟨a, b⟩ ⟨a', b'⟩; simp
  have hmap_1 : ∀ {α : Type} [DecidableEq α], (1 : Matrix α α ℂ).map (starRingEnd ℂ) = 1 := by
    intro α _; ext i j; simp [Matrix.one_apply]
  have hhalf := trHalfMat_kramers
  refine ⟨?_, ?_, ?_, ?_, fun β => ?_, fun β => ?_⟩
  · unfold trCellMat
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hhalf.1, h1.1,
      Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  · unfold trCellMat
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hhalf.2.1, h1.2.1,
      Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  · unfold trCellMat
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [Matrix.transpose_apply, Matrix.kroneckerMap_apply]
    have ha := congrFun (congrFun hhalf.2.2.1 a) a'
    have hb := congrFun (congrFun h1.2.2 b) b'
    have hc := congrFun (congrFun hhalf.2.2.1 c) c'
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at ha hb hc
    rw [ha, hb, hc]; ring
  · have htr_c : trCellMat * cellHam.map (starRingEnd ℂ) * trCellMatᴴ = cellHam := by
      -- Reuse `OpenChainGap.trCellMat_conj_cellHam`? Prove directly from `cellHam` definition in 12 lines!
      unfold cellHam trCellMat
      have hterm : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ),
          (trHalfMat ⊗ₖ (trOneMat ⊗ₖ trHalfMat)) * (A ⊗ₖ (B ⊗ₖ C)).map (starRingEnd ℂ) *
            (trHalfMat ⊗ₖ (trOneMat ⊗ₖ trHalfMat))ᴴ =
          (trHalfMat * A.map (starRingEnd ℂ) * trHalfMatᴴ) ⊗ₖ
            ((trOneMat * B.map (starRingEnd ℂ) * trOneMatᴴ) ⊗ₖ
              (trHalfMat * C.map (starRingEnd ℂ) * trHalfMatᴴ)) := fun A B C => by
        rw [hmap_k, hmap_k, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      have hneg_k1 : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ),
          (-A) ⊗ₖ ((-B) ⊗ₖ C) = A ⊗ₖ (B ⊗ₖ C) ∧ A ⊗ₖ ((-B) ⊗ₖ (-C)) = A ⊗ₖ (B ⊗ₖ C) := fun A B C => by
        constructor <;> (ext ⟨a, b, c⟩ ⟨a', b', c'⟩; simp [Matrix.kroneckerMap_apply])
      have hmap_add : ∀ {α : Type} (X Y : Matrix α α ℂ),
          (X + Y).map (starRingEnd ℂ) = X.map (starRingEnd ℂ) + Y.map (starRingEnd ℂ) := fun X Y => by
        ext i j; simp
      simp only [hmap_add, Matrix.mul_add, Matrix.add_mul,
        hterm, hmap_1, Matrix.mul_one, hhalf.1, h1s.1, h1s.2.1, h1s.2.2,
        show trHalfMat * spinHalfX.map (starRingEnd ℂ) * trHalfMatᴴ = -spinHalfX from hhalf.2.2.2 0,
        show trHalfMat * spinHalfY.map (starRingEnd ℂ) * trHalfMatᴴ = -spinHalfY from hhalf.2.2.2 1,
        show trHalfMat * spinHalfZ.map (starRingEnd ℂ) * trHalfMatᴴ = -spinHalfZ from hhalf.2.2.2 2,
        (hneg_k1 _ _ _).1, (hneg_k1 _ _ _).2]
    exact htr_c
  · unfold trCellMat leftTipOp
    rw [hmap_k, hmap_k, hmap_1, hmap_1, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one, hhalf.2.2.2 β, h1.1, hhalf.1]
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩; simp [Matrix.kroneckerMap_apply]
  · unfold trCellMat rightTipOp
    rw [hmap_k, hmap_k, hmap_1, hmap_1, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one, hhalf.2.2.2 β, h1.1, hhalf.1]
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩; simp [Matrix.kroneckerMap_apply]

set_option backward.isDefEq.respectTransparency false in
/-- **Every 1-Center `segsActHam 1 segs hval` Has Ground-State Multiplicity `≥ 2` (Kramers Degeneracy)**:
    Applies to isolated stars of ANY degree `d ∈ {0, 1, 2, 3}` and any arm lengths! -/
theorem segsActHam_kramers_ground_mult_ge_two (segs : List WireSeg) (hval : ValidSegs 1 segs) :
    let hH := segsActHam_isHermitian 1 segs hval
    2 ≤ (Finset.univ.filter fun i => hH.eigenvalues i = hermGroundEnergy hH).card := by
  intro hH
  set M := segsTotalDiamonds segs
  let H_c : Matrix (CellNetIdx (Fin 1) (Fin M)) (CellNetIdx (Fin 1) (Fin M)) ℂ :=
    compCellNetHam (componentOfSegs 1 segs hval) (segsSiteEquiv 1 segs)
  have hHc : H_c.IsHermitian :=
    compCellNetHam_isHermitian (componentOfSegs 1 segs hval) (segsSiteEquiv 1 segs)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  -- Build skew-symmetric time-reversal unitary `K_tr = (⊗_{Fin 1} trHalfMat) ⊗ₖ (⊗_{Fin M} trCellMat)` on `CellNetIdx (Fin 1) (Fin M)`!
  let K_q : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ :=
    genPiKron (κ := fun _ : Fin 1 => Fin 2) (fun _ => trHalfMat)
  let K_c : Matrix (Fin M → CellIdx) (Fin M → CellIdx) ℂ :=
    genPiKron (κ := fun _ : Fin M => CellIdx) (fun _ => trCellMat)
  let K_tr : Matrix (CellNetIdx (Fin 1) (Fin M)) (CellNetIdx (Fin 1) (Fin M)) ℂ := K_q ⊗ₖ K_c
  have hhalf := trHalfMat_kramers
  have hcell := trCellMat_kramers
  have hKq1 : K_q * K_qᴴ = 1 := by
    dsimp only [K_q]; rw [genPiKron_conjTranspose, genPiKron_mul]
    simp_rw [hhalf.1]; exact genPiKron_one
  have hKq2 : K_qᴴ * K_q = 1 := by
    dsimp only [K_q]; rw [genPiKron_conjTranspose, genPiKron_mul]
    simp_rw [hhalf.2.1]; exact genPiKron_one
  have hKc1 : K_c * K_cᴴ = 1 := by
    dsimp only [K_c]; rw [genPiKron_conjTranspose, genPiKron_mul]
    simp_rw [hcell.1]; exact genPiKron_one
  have hKc2 : K_cᴴ * K_c = 1 := by
    dsimp only [K_c]; rw [genPiKron_conjTranspose, genPiKron_mul]
    simp_rw [hcell.2.1]; exact genPiKron_one
  have hKtr1 : K_tr * K_trᴴ = 1 := by
    dsimp only [K_tr]; rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hKq1, hKc1,
      Matrix.one_kronecker_one]
  have hKtr2 : K_trᴴ * K_tr = 1 := by
    dsimp only [K_tr]; rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hKq2, hKc2,
      Matrix.one_kronecker_one]
  have hKtr_skew : K_trᵀ = -K_tr := by
    ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
    simp only [Matrix.transpose_apply, Matrix.neg_apply, K_tr, K_q, K_c,
      Matrix.kroneckerMap_apply, genPiKron, Matrix.of_apply, Fin.prod_univ_one]
    have hq := congrFun (congrFun hhalf.2.2.1 (u₁ 0)) (u₂ 0)
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hq
    have hc : (∏ c : Fin M, trCellMat (w₂ c) (w₁ c)) = ∏ c : Fin M, trCellMat (w₁ c) (w₂ c) :=
      Finset.prod_congr rfl fun c _ => by
        have h := congrFun (congrFun hcell.2.2.1 (w₁ c)) (w₂ c)
        simpa only [Matrix.transpose_apply] using h
    rw [hq, hc]; ring
  have hport_TR : ∀ (p : NetPort (Fin 1) (Fin M)) (β : Fin 3),
      K_tr * (portSpinOp p β).map (starRingEnd ℂ) * K_trᴴ = -portSpinOp p β := fun p β => by
    have hmap_k : ∀ {α γ : Type} (A : Matrix α α ℂ) (B : Matrix γ γ ℂ),
        (A ⊗ₖ B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) ⊗ₖ B.map (starRingEnd ℂ) := fun A B => by
      ext ⟨a, b⟩ ⟨a', b'⟩; simp
    have hmap_1 : ∀ {α : Type} [DecidableEq α], (1 : Matrix α α ℂ).map (starRingEnd ℂ) = 1 := by
      intro α _; ext i j; simp [Matrix.one_apply]
    have hmap_op : ∀ {I : Type} [Fintype I] [DecidableEq I] {κ : I → Type} [∀ r, DecidableEq (κ r)]
        (r₀ : I) (A : Matrix (κ r₀) (κ r₀) ℂ),
        (genPiOpAt (κ := κ) r₀ A).map (starRingEnd ℂ) = genPiOpAt (κ := κ) r₀ (A.map (starRingEnd ℂ)) := by
      intro I _ _ κ _ r₀ A; ext f g; simp only [Matrix.map_apply, genPiOpAt, Matrix.of_apply]
      split_ifs <;> simp
    have hneg_op : ∀ {I : Type} [Fintype I] [DecidableEq I] {κ : I → Type} [∀ r, DecidableEq (κ r)]
        (r₀ : I) (A : Matrix (κ r₀) (κ r₀) ℂ),
        genPiOpAt (κ := κ) r₀ (-A) = -genPiOpAt (κ := κ) r₀ A := by
      intro I _ _ κ _ r₀ A; ext f g; simp only [Matrix.neg_apply, genPiOpAt, Matrix.of_apply]
      split_ifs <;> simp
    cases p with
    | center v =>
      dsimp only [portSpinOp, K_tr]
      rw [hmap_k, hmap_1, hmap_op, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hKc1,
        genPiKron_conj_genPiOpAt (κ := fun _ : Fin 1 => Fin 2) _ (fun _ => hhalf.1) v,
        hhalf.2.2.2 β, hneg_op]
      ext ⟨a, b⟩ ⟨a', b'⟩; simp [Matrix.kroneckerMap_apply]
    | cellLeft c =>
      dsimp only [portSpinOp, K_tr]
      rw [hmap_k, hmap_1, hmap_op, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hKq1,
        genPiKron_conj_genPiOpAt (κ := fun _ : Fin M => CellIdx) _ (fun _ => hcell.1) c,
        hcell.2.2.2.2.1 β, hneg_op]
      ext ⟨a, b⟩ ⟨a', b'⟩; simp [Matrix.kroneckerMap_apply]
    | cellRight c =>
      dsimp only [portSpinOp, K_tr]
      rw [hmap_k, hmap_1, hmap_op, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hKq1,
        genPiKron_conj_genPiOpAt (κ := fun _ : Fin M => CellIdx) _ (fun _ => hcell.1) c,
        hcell.2.2.2.2.2 β, hneg_op]
      ext ⟨a, b⟩ ⟨a', b'⟩; simp [Matrix.kroneckerMap_apply]
  have hHc_TR : K_tr * H_c.map (starRingEnd ℂ) * K_trᴴ = H_c := by
    have hcell_eq := compSegs_eq_cellNetHamOf 1 segs hval
    change H_c = cellNetHamOf (Fin 1) (Fin M) _ at hcell_eq
    rw [hcell_eq]
    unfold cellNetHamOf
    have hmap_add : ∀ (X Y : Matrix (CellNetIdx (Fin 1) (Fin M)) (CellNetIdx (Fin 1) (Fin M)) ℂ),
        (X + Y).map (starRingEnd ℂ) = X.map (starRingEnd ℂ) + Y.map (starRingEnd ℂ) := fun X Y => by
      ext i j; simp
    have hmap_sum_l : ∀ (l : List (Matrix (CellNetIdx (Fin 1) (Fin M)) (CellNetIdx (Fin 1) (Fin M)) ℂ)),
        K_tr * l.sum.map (starRingEnd ℂ) * K_trᴴ =
          (l.map fun X => K_tr * X.map (starRingEnd ℂ) * K_trᴴ).sum := fun l => by
      induction l with
      | nil =>
        have h0 : (0 : Matrix (CellNetIdx (Fin 1) (Fin M)) (CellNetIdx (Fin 1) (Fin M)) ℂ).map (starRingEnd ℂ) = 0 := by
          ext i j; simp
        simp [h0]
      | cons hd tl ih => simp [List.sum_cons, hmap_add, Matrix.mul_add, Matrix.add_mul, ih]
    rw [hmap_add, Matrix.mul_add, Matrix.add_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · have hmap_k : ((1 : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) ⊗ₖ
            genPiSum (κ := fun _ : Fin M => CellIdx) (fun _ => cellHam)).map (starRingEnd ℂ) =
          (1 : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) ⊗ₖ
            genPiSum (κ := fun _ : Fin M => CellIdx) (fun _ => cellHam.map (starRingEnd ℂ)) := by
        ext ⟨u, w⟩ ⟨u', w'⟩
        simp only [Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, genPiSum,
          Matrix.sum_apply, genPiOpAt, Matrix.of_apply, map_mul, map_sum]
        congr 1
        · split_ifs <;> simp
        · refine Finset.sum_congr rfl fun c _ => ?_; split_ifs <;> simp
      dsimp only [K_tr]
      rw [hmap_k, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, hKq1]
      congr 1
      unfold genPiSum
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [genPiKron_conj_genPiOpAt (κ := fun _ : Fin M => CellIdx) _ (fun _ => hcell.1) c,
        hcell.2.2.2.1]
    · rw [hmap_sum_l, List.map_map]
      congr 1
      refine List.map_congr_left fun b _ => ?_
      dsimp only [Function.comp_apply, netBondOp]
      have hmap_fin : ∀ (f : Fin 3 → Matrix (CellNetIdx (Fin 1) (Fin M)) (CellNetIdx (Fin 1) (Fin M)) ℂ),
          (∑ β : Fin 3, f β).map (starRingEnd ℂ) = ∑ β : Fin 3, (f β).map (starRingEnd ℂ) := fun f => by
        ext i j; simp [Matrix.sum_apply]
      have hmap_mul : ∀ (A B : Matrix (CellNetIdx (Fin 1) (Fin M)) (CellNetIdx (Fin 1) (Fin M)) ℂ),
          (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := fun A B => by
        ext i j; simp [Matrix.mul_apply]
      rw [hmap_fin, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hmap_mul]
      calc K_tr * ((portSpinOp b.1 β).map (starRingEnd ℂ) * (portSpinOp b.2 β).map (starRingEnd ℂ)) * K_trᴴ
          = (K_tr * (portSpinOp b.1 β).map (starRingEnd ℂ) * K_trᴴ) *
              (K_tr * (portSpinOp b.2 β).map (starRingEnd ℂ) * K_trᴴ) := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc K_trᴴ K_tr, hKtr2, Matrix.one_mul]
        _ = (-portSpinOp b.1 β) * (-portSpinOp b.2 β) := by rw [hport_TR b.1 β, hport_TR b.2 β]
        _ = portSpinOp b.1 β * portSpinOp b.2 β := by rw [neg_mul_neg]
  -- Apply `kramers_ground_mult_ge_two` to `H_c` and transport multiplicity to `segsActHam 1 segs hval` via `bitsPermMat`!
  have hmult_c := kramers_ground_mult_ge_two hHc hKtr1 hKtr2 hKtr_skew hHc_TR
  let B := bitsPermMat 1 (Fin M)
  have hB1 : B * Bᴴ = 1 := bitsPermMat_mul_conjTranspose 1 (Fin M)
  have hB2 : Bᴴ * B = 1 := bitsPermMat_conjTranspose_mul 1 (Fin M)
  have hBH : B * H_c * Bᴴ = segsActHam 1 segs hval := rfl
  have hE_eq : hermGroundEnergy hH = hermGroundEnergy hHc :=
    WireTrotter.hermGroundEnergy_conj_unitary hHc hH B hB1 hB2 hBH
  have htr := (WireTrotter.hermFunGen_trace_conj_unitary hHc hH B hB1 hB2 hBH
    (fun x => if x = hermGroundEnergy hHc then 1 else 0)).1
  rw [hermFunGen_trace, hermFunGen_trace] at htr
  have hcard_eq : (Finset.univ.filter fun i => hH.eigenvalues i = hermGroundEnergy hH).card =
      (Finset.univ.filter fun i => hHc.eigenvalues i = hermGroundEnergy hHc).card := by
    rw [hE_eq]
    have hre : ((Finset.univ.filter fun i => hH.eigenvalues i = hermGroundEnergy hHc).card : ℂ) =
        ((Finset.univ.filter fun i => hHc.eigenvalues i = hermGroundEnergy hHc).card : ℂ) := by
      simpa [apply_ite Complex.ofReal] using htr
    exact Nat.cast_injective hre
  rw [hcard_eq]; exact hmult_c

/-- **Low-Cluster Factor-Splitting Lemma for `kronSum`**:
    If `H₁ ⊕ H₂` has low cluster in `[E₁ + E₂, E₁ + E₂ + W]` of size `r12` and all other
    eigenvalues `≥ E₁ + E₂ + g` with `0 ≤ W` and `2 * W < g`, then BOTH `H₁` and `H₂` inherit
    the EXACT SAME `(W, g)` dichotomy AND `card(low₁) * card(low₂) = r12`! -/
theorem kronSum_split_lowCluster_factors {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {H₁ : Matrix ι₁ ι₁ ℂ} {H₂ : Matrix ι₂ ι₂ ℂ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    {W g : ℝ} {r12 : ℕ} (_hW : 0 ≤ W) (hWg : 2 * W < g)
    (hdich : ∀ p : ι₁ × ι₂,
      (kronSum_isHermitian h₁ h₂).eigenvalues p ≤ hermGroundEnergy (kronSum_isHermitian h₁ h₂) + W ∨
      hermGroundEnergy (kronSum_isHermitian h₁ h₂) + g ≤ (kronSum_isHermitian h₁ h₂).eigenvalues p)
    (hcard : (Finset.univ.filter fun p : ι₁ × ι₂ =>
      (kronSum_isHermitian h₁ h₂).eigenvalues p ≤ hermGroundEnergy (kronSum_isHermitian h₁ h₂) + W).card = r12) :
    (∀ i : ι₁, h₁.eigenvalues i ≤ hermGroundEnergy h₁ + W ∨ hermGroundEnergy h₁ + g ≤ h₁.eigenvalues i) ∧
    (∀ j : ι₂, h₂.eigenvalues j ≤ hermGroundEnergy h₂ + W ∨ hermGroundEnergy h₂ + g ≤ h₂.eigenvalues j) ∧
    (Finset.univ.filter fun i : ι₁ => h₁.eigenvalues i ≤ hermGroundEnergy h₁ + W).card *
      (Finset.univ.filter fun j : ι₂ => h₂.eigenvalues j ≤ hermGroundEnergy h₂ + W).card = r12 := by
  set h12 := kronSum_isHermitian h₁ h₂
  set E₁ := hermGroundEnergy h₁
  set E₂ := hermGroundEnergy h₂
  have hE12 : hermGroundEnergy h12 = E₁ + E₂ := hermGroundEnergy_kronSum h₁ h₂
  rw [hE12] at hdich hcard
  have hsum_f : ∀ f : ℝ → ℝ, ∑ p : ι₁ × ι₂, f (h12.eigenvalues p) =
      ∑ q : ι₁ × ι₂, f (h₁.eigenvalues q.1 + h₂.eigenvalues q.2) := fun f => by
    have htr : (hermFunGen h12 f).trace =
        ((∑ q : ι₁ × ι₂, f (h₁.eigenvalues q.1 + h₂.eigenvalues q.2) : ℝ) : ℂ) := by
      rw [hermFunGen_kronSum_diag h₁ h₂ f]
      set V : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
        (h₁.eigenvectorUnitary : Matrix ι₁ ι₁ ℂ) ⊗ₖ (h₂.eigenvectorUnitary : Matrix ι₂ ι₂ ℂ)
      have hV2 : Vᴴ * V = 1 := by
        have h1u : (h₁.eigenvectorUnitary : Matrix ι₁ ι₁ ℂ)ᴴ * (h₁.eigenvectorUnitary : Matrix ι₁ ι₁ ℂ) = 1 :=
          Unitary.coe_star_mul_self h₁.eigenvectorUnitary
        have h2u : (h₂.eigenvectorUnitary : Matrix ι₂ ι₂ ℂ)ᴴ * (h₂.eigenvectorUnitary : Matrix ι₂ ι₂ ℂ) = 1 :=
          Unitary.coe_star_mul_self h₂.eigenvectorUnitary
        dsimp only [V]
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h1u, h2u, Matrix.one_kronecker_one]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV2, Matrix.one_mul, Matrix.trace_diagonal,
        Complex.ofReal_sum]
    rw [hermFunGen_trace] at htr
    exact Complex.ofReal_inj.mp (by simpa only [Complex.ofReal_sum] using htr)
  have hpair_dich : ∀ (i : ι₁) (j : ι₂),
      h₁.eigenvalues i + h₂.eigenvalues j ≤ E₁ + E₂ + W ∨ E₁ + E₂ + g ≤ h₁.eigenvalues i + h₂.eigenvalues j := by
    let f_bad : ℝ → ℝ := fun x => if E₁ + E₂ + W < x ∧ x < E₁ + E₂ + g then 1 else 0
    have h0 : ∑ q : ι₁ × ι₂, f_bad (h₁.eigenvalues q.1 + h₂.eigenvalues q.2) = 0 := by
      rw [← hsum_f f_bad]
      refine Finset.sum_eq_zero fun p _ => ?_
      dsimp only [f_bad]
      rcases hdich p with h | h
      · rw [ite_eq_right (fun hc => by linarith only [hc.1, h])]
      · rw [ite_eq_right (fun hc => by linarith only [hc.2, h])]
    intro i j
    have hle0 : f_bad (h₁.eigenvalues i + h₂.eigenvalues j) ≤ 0 := by
      have h1 := Finset.single_le_sum (f := fun q : ι₁ × ι₂ => f_bad (h₁.eigenvalues q.1 + h₂.eigenvalues q.2))
        (fun q _ => by dsimp only [f_bad]; split_ifs <;> norm_num) (Finset.mem_univ (i, j))
      linarith only [h1, h0]
    by_contra hnot; push Not at hnot
    have h1 : f_bad (h₁.eigenvalues i + h₂.eigenvalues j) = 1 := by dsimp only [f_bad]; rw [ite_eq_left hnot]
    linarith only [h1, hle0]
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_matGroundEnergy_gen h₁
  have hi₀_eq : h₁.eigenvalues i₀ = E₁ := hi₀.trans (matGroundEnergy_eq_hermGroundEnergy_local h₁)
  obtain ⟨j₀, hj₀⟩ := exists_eigenvalue_eq_matGroundEnergy_gen h₂
  have hj₀_eq : h₂.eigenvalues j₀ = E₂ := hj₀.trans (matGroundEnergy_eq_hermGroundEnergy_local h₂)
  have hdich₁ : ∀ i : ι₁, h₁.eigenvalues i ≤ E₁ + W ∨ E₁ + g ≤ h₁.eigenvalues i := fun i => by
    rcases hpair_dich i j₀ with h | h <;> [left; right] <;> linarith only [h, hj₀_eq]
  have hdich₂ : ∀ j : ι₂, h₂.eigenvalues j ≤ E₂ + W ∨ E₂ + g ≤ h₂.eigenvalues j := fun j => by
    rcases hpair_dich i₀ j with h | h <;> [left; right] <;> linarith only [h, hi₀_eq]
  refine ⟨hdich₁, hdich₂, ?_⟩
  let f_low : ℝ → ℝ := fun x => if x ≤ E₁ + E₂ + W then 1 else 0
  have h1 := hsum_f f_low
  have hiff : ∀ q : ι₁ × ι₂,
      (h₁.eigenvalues q.1 + h₂.eigenvalues q.2 ≤ E₁ + E₂ + W) ↔
      (h₁.eigenvalues q.1 ≤ E₁ + W ∧ h₂.eigenvalues q.2 ≤ E₂ + W) := fun ⟨i, j⟩ => by
    have hge1 : E₁ ≤ h₁.eigenvalues i := hermGroundEnergy_le_eigenvalues h₁ i
    have hge2 : E₂ ≤ h₂.eigenvalues j := hermGroundEnergy_le_eigenvalues h₂ j
    constructor
    · intro h; exact ⟨by linarith only [h, hge2], by linarith only [h, hge1]⟩
    · rintro ⟨hi, hj⟩
      rcases hpair_dich i j with h | h
      · exact h
      · linarith only [h, hi, hj, hWg]
  have hrhs : ∑ q : ι₁ × ι₂, f_low (h₁.eigenvalues q.1 + h₂.eigenvalues q.2) =
      (((Finset.univ.filter fun i : ι₁ => h₁.eigenvalues i ≤ E₁ + W).card *
        (Finset.univ.filter fun j : ι₂ => h₂.eigenvalues j ≤ E₂ + W).card : ℕ) : ℝ) := by
    have hfilt : (Finset.univ.filter fun q : ι₁ × ι₂ => h₁.eigenvalues q.1 + h₂.eigenvalues q.2 ≤ E₁ + E₂ + W) =
        (Finset.univ.filter fun i : ι₁ => h₁.eigenvalues i ≤ E₁ + W) ×ˢ
        (Finset.univ.filter fun j : ι₂ => h₂.eigenvalues j ≤ E₂ + W) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]; exact hiff q
    simp only [f_low, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
    rw [hfilt, Finset.card_product, Nat.cast_mul]
  have hlhs : ∑ p : ι₁ × ι₂, f_low (h12.eigenvalues p) = (r12 : ℝ) := by
    simp only [f_low, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero, hcard]
  have heq : (((Finset.univ.filter fun i : ι₁ => h₁.eigenvalues i ≤ E₁ + W).card *
      (Finset.univ.filter fun j : ι₂ => h₂.eigenvalues j ≤ E₂ + W).card : ℕ) : ℝ) = (r12 : ℝ) := by
    linarith only [h1, hrhs, hlhs]
  exact_mod_cast heq

set_option backward.isDefEq.respectTransparency false in
/-- **Direct `CompSpectralSpec` Constructor from `segsActHam`**:
    Transports low-cluster rank `2^p`, width `ε_low ≤ 1/(8 g_inv)`, gap `1/g_inv`, and low-cluster
    mean `z_bar` from `segsActHam p segs hval` (shifting by `+(M : ℝ) / 4`) into `CompSpectralSpec`! -/
theorem compSpectralSpec_of_segsActHam (p : ℕ) (segs : List WireSeg) (hval : ValidSegs p segs)
    {g_inv : ℕ} (hginv : 1 ≤ g_inv) {ε_low : ℝ}
    (hε_nn : 0 ≤ ε_low) (hε_le : ε_low ≤ (1 : ℝ) / (8 * (g_inv : ℝ)))
    (hdich : ∀ i, (segsActHam_isHermitian p segs hval).eigenvalues i ≤
        hermGroundEnergy (segsActHam_isHermitian p segs hval) + ε_low ∨
      hermGroundEnergy (segsActHam_isHermitian p segs hval) + (1 : ℝ) / (g_inv : ℝ) ≤
        (segsActHam_isHermitian p segs hval).eigenvalues i)
    (hcard : (Finset.univ.filter fun i => (segsActHam_isHermitian p segs hval).eigenvalues i ≤
        hermGroundEnergy (segsActHam_isHermitian p segs hval) + ε_low).card = 2 ^ p) :
    let hH := segsActHam_isHermitian p segs hval
    let E₀ := hermGroundEnergy hH
    let P_low := hermFunGen hH (fun lam => if lam < E₀ + ((1 : ℝ) / (g_inv : ℝ)) / 2 then 1 else 0)
    let z_bar := ((P_low * segsActHam p segs hval).trace).re / ((2 ^ p : ℕ) : ℝ)
    let shift := (segsTotalDiamonds segs : ℝ) / 4
    CompSpectralSpec p segs hval g_inv (E₀ + shift) (z_bar + shift) := by
  intro hH E₀ P_low z_bar shift
  have hginv_pos : (0 : ℝ) < (g_inv : ℝ) := by exact_mod_cast hginv
  have hg_pos : (0 : ℝ) < (1 : ℝ) / (g_inv : ℝ) := div_pos one_pos hginv_pos
  have hε_lt_half : ε_low < ((1 : ℝ) / (g_inv : ℝ)) / 2 := by
    have h1 : (1 : ℝ) / (8 * (g_inv : ℝ)) < ((1 : ℝ) / (g_inv : ℝ)) / 2 := by
      rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hginv_pos]
    linarith only [hε_le, h1]
  refine compSpectralSpec_of_cellNetHam p segs hval hε_nn hε_le ?_
  intro C e H_act hAct P_act
  let B := bitsPermMat p (Fin (segsTotalDiamonds segs))
  have hB1 : B * Bᴴ = 1 := bitsPermMat_mul_conjTranspose p (Fin (segsTotalDiamonds segs))
  have hB2 : Bᴴ * B = 1 := bitsPermMat_conjTranspose_mul p (Fin (segsTotalDiamonds segs))
  -- `H_phys := B * H_act' * Bᴴ = segsActHam p segs hval - (-shift) • 1`!
  let H_act' : Matrix (CellNetIdx (Fin p) (Fin (segsTotalDiamonds segs)))
                      (CellNetIdx (Fin p) (Fin (segsTotalDiamonds segs))) ℂ := H_act
  have hAct' : H_act'.IsHermitian := hAct
  let H_phys : Matrix (Fin (2 ^ p) × (Fin (segsTotalDiamonds segs) → CellIdx))
                      (Fin (2 ^ p) × (Fin (segsTotalDiamonds segs) → CellIdx)) ℂ :=
    segsActHam p segs hval - (((-shift : ℝ)) : ℂ) • 1
  have hBH_phys : B * H_act' * Bᴴ = H_phys := by
    let H_cell' : Matrix (CellNetIdx (Fin p) (Fin (segsTotalDiamonds segs)))
                         (CellNetIdx (Fin p) (Fin (segsTotalDiamonds segs))) ℂ :=
      compCellNetHam C e
    have hHact_eq : H_act' = (((segsTotalDiamonds segs : ℝ) / 4 : ℝ) : ℂ) •
        (1 : Matrix (CellNetIdx (Fin p) (Fin (segsTotalDiamonds segs))) _ ℂ) + H_cell' := rfl
    rw [hHact_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hB1]
    have hcell : B * H_cell' * Bᴴ = segsActHam p segs hval := rfl
    rw [hcell]
    ext a b; simp [H_phys, shift, Matrix.add_apply, Matrix.smul_apply]; ring
  have hH_phys : H_phys.IsHermitian := by
    dsimp only [H_phys]
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
      hH.eq, RCLike.star_def, Complex.conj_ofReal]
  -- Spectrum & ground energy of `H_phys` from `hH` shifted by `+shift`!
  have hE_phys : hermGroundEnergy hH_phys = E₀ + shift := by
    have h1 := hermGroundEnergy_sub_scalar_local hH (-shift) hH_phys
    dsimp only [E₀]; linarith only [h1]
  have hE_act : hermGroundEnergy hAct = E₀ + shift := by
    have h1 := WireTrotter.hermGroundEnergy_conj_unitary hAct' hH_phys B hB1 hB2 hBH_phys
    change hermGroundEnergy hH_phys = hermGroundEnergy hAct at h1
    linarith only [h1, hE_phys]
  obtain ⟨hdich_p, hcard_p⟩ := shifted_spectrum_dich_and_card hH (-shift) hH_phys
    (by linarith only [hε_lt_half, hg_pos] : ε_low < (1 : ℝ) / (g_inv : ℝ)) hdich
  rw [hcard] at hcard_p
  have hE0_sub_neg : E₀ - -shift = E₀ + shift := by ring
  rw [hE0_sub_neg] at hdich_p hcard_p
  -- Transport spectrum & trace from `hH_phys` to `hAct'` via `Bᴴ`!
  have hB'H : Bᴴ * H_phys * Bᴴᴴ = H_act' := by
    rw [← hBH_phys, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ B, hB2, Matrix.one_mul, Matrix.mul_one]
  have hB'1 : Bᴴ * Bᴴᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hB2
  have hB'2 : Bᴴᴴ * Bᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hB1
  have hsum_act : ∀ f : ℝ → ℝ, ∑ j, f (hAct.eigenvalues j) = ∑ i, f (hH_phys.eigenvalues i) := fun f => by
    have htr := (WireTrotter.hermFunGen_trace_conj_unitary hH_phys hAct' Bᴴ hB'1 hB'2 hB'H f).1
    rw [hermFunGen_trace, hermFunGen_trace] at htr
    change ∑ j, ((f (hAct.eigenvalues j) : ℝ) : ℂ) = ∑ i, ((f (hH_phys.eigenvalues i) : ℝ) : ℂ) at htr
    exact Complex.ofReal_inj.mp (by simpa only [Complex.ofReal_sum] using htr)
  have hdich_act : ∀ j, hAct.eigenvalues j ≤ E₀ + shift + ε_low ∨
      E₀ + shift + (1 : ℝ) / (g_inv : ℝ) ≤ hAct.eigenvalues j := fun j => by
    let f_bad : ℝ → ℝ := fun x => if E₀ + shift + ε_low < x ∧ x < E₀ + shift + (1 : ℝ) / (g_inv : ℝ) then 1 else 0
    have h0 : ∑ k, f_bad (hAct.eigenvalues k) = 0 := by
      rw [hsum_act f_bad]
      refine Finset.sum_eq_zero fun k _ => ?_
      dsimp only [f_bad]
      rcases hdich_p k with h1 | h2
      · rw [ite_eq_right (fun hc => by linarith only [hc.1, h1])]
      · rw [ite_eq_right (fun hc => by linarith only [hc.2, h2])]
    have hle0 : f_bad (hAct.eigenvalues j) ≤ 0 := by
      have h1 := Finset.single_le_sum (f := fun k => f_bad (hAct.eigenvalues k))
        (fun k _ => by dsimp only [f_bad]; split_ifs <;> norm_num) (Finset.mem_univ j)
      linarith only [h1, h0]
    by_contra hnot; push Not at hnot
    have h1 : f_bad (hAct.eigenvalues j) = 1 := by dsimp only [f_bad]; rw [ite_eq_left hnot]
    linarith only [h1, hle0]
  -- Rank of `P_act` = `2^p`
  have hrank_act : (P_act.trace).re = ((2 ^ p : ℕ) : ℝ) := by
    have htr := hermFunGen_trace_re hAct (fun lam => if lam < E₀ + shift + ((1 : ℝ) / (g_inv : ℝ)) / 2 then 1 else 0)
    change (P_act.trace).re = _ at htr
    rw [htr, hsum_act (fun lam => if lam < E₀ + shift + ((1 : ℝ) / (g_inv : ℝ)) / 2 then 1 else 0)]
    have hcongr : ∀ i, (if hH_phys.eigenvalues i < E₀ + shift + ((1 : ℝ) / (g_inv : ℝ)) / 2 then (1 : ℝ) else 0) =
        if hH_phys.eigenvalues i ≤ E₀ + shift + ε_low then 1 else 0 := fun i => by
      rcases hdich_p i with h1 | h2
      · rw [ite_eq_left (by linarith only [h1, hε_lt_half]), ite_eq_left h1]
      · rw [ite_eq_right (by linarith only [h2, hg_pos]), ite_eq_right (by linarith only [h2, hε_lt_half, hg_pos])]
    simp_rw [hcongr, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero, hcard_p]
  -- Mean `((P_act * H_act).trace).re / 2^p = z_bar + shift`!
  have hmean_act : ((P_act * H_act).trace).re / ((2 ^ p : ℕ) : ℝ) = z_bar + shift := by
    have hf_act : P_act * H_act = hermFunGen hAct
        (fun lam => (if lam < E₀ + shift + ((1 : ℝ) / (g_inv : ℝ)) / 2 then 1 else 0) * lam) := by
      dsimp only [P_act]
      conv_lhs => arg 2; rw [← hermFunGen_id hAct]
      rw [hermFunGen_mul]; rfl
    have htr_act : ((P_act * H_act).trace).re =
        ∑ i, (if hH_phys.eigenvalues i < E₀ + shift + ((1 : ℝ) / (g_inv : ℝ)) / 2 then 1 else 0) * hH_phys.eigenvalues i := by
      rw [hf_act, hermFunGen_trace_re,
        hsum_act (fun lam => (if lam < E₀ + shift + ((1 : ℝ) / (g_inv : ℝ)) / 2 then 1 else 0) * lam)]
    -- Relate `P_phys * H_phys` to `P_low * (segsActHam + shift • 1)` via `H_phys = U_H * diag(λ_i + shift) * U_Hᴴ`!
    set UH := hH.eigenvectorUnitary.1
    have hUH1 : UH * UHᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hUH2 : UHᴴ * UH = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    let P_phys : Matrix (Fin (2 ^ p) × (Fin (segsTotalDiamonds segs) → CellIdx))
                        (Fin (2 ^ p) × (Fin (segsTotalDiamonds segs) → CellIdx)) ℂ :=
      hermFunGen hH_phys (fun lam => if lam < E₀ + shift + ((1 : ℝ) / (g_inv : ℝ)) / 2 then 1 else 0)
    have hPphys_eq_Plow : P_phys = P_low := by
      have hH_sp : H_phys = UH * Matrix.diagonal (fun k => (((hH.eigenvalues k + shift : ℝ)) : ℂ)) * UHᴴ := by
        have hs1 := herm_spectral_decomp hH
        have h1 : (1 : Matrix _ _ ℂ) = UH * Matrix.diagonal (fun _ => (1 : ℂ)) * UHᴴ := by
          rw [Matrix.diagonal_one, Matrix.mul_one, hUH1]
        dsimp only [H_phys]
        conv_lhs => rw [hs1, h1]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
        refine congrArg (fun D => UH * D * UHᴴ) ?_
        ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
        split_ifs <;> simp [sub_eq_add_neg]
      set Up := hH_phys.eigenvectorUnitary.1
      have hUp1 : Up * Upᴴ = 1 := Unitary.coe_mul_star_self hH_phys.eigenvectorUnitary
      have hact_j : ∀ j, P_low *ᵥ (fun q => Up q j) =
          (if hH_phys.eigenvalues j < E₀ + shift + ((1 : ℝ) / (g_inv : ℝ)) / 2 then (1 : ℂ) else 0) • (fun q => Up q j) := by
        intro j
        let vj : Fin (2 ^ p) × (Fin (segsTotalDiamonds segs) → CellIdx) → ℂ := fun q => Up q j
        have hvj : H_phys *ᵥ vj = ((hH_phys.eigenvalues j : ℝ) : ℂ) • vj := by
          simpa [vj, Up] using hH_phys.mulVec_eigenvectorBasis j
        set w := UHᴴ *ᵥ vj
        have hdw : ∀ k, (((hH.eigenvalues k + shift : ℝ)) : ℂ) * w k = ((hH_phys.eigenvalues j : ℝ) : ℂ) * w k := fun k => by
          have h1 := congrArg (UHᴴ *ᵥ ·) hvj
          rw [Matrix.mulVec_smul] at h1
          have h1' := congrArg (fun M => UHᴴ *ᵥ (M *ᵥ vj)) hH_sp
          rw [h1'] at h1
          have h2 : Matrix.diagonal (fun q => (((hH.eigenvalues q + shift : ℝ)) : ℂ)) *ᵥ w =
              ((hH_phys.eigenvalues j : ℝ) : ℂ) • w := by
            simpa only [w, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hUH2, Matrix.one_mul] using h1
          simpa only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using congrFun h2 k
        have hdiag_w : Matrix.diagonal (fun k => ((if hH.eigenvalues k < E₀ + ((1 : ℝ) / (g_inv : ℝ)) / 2 then (1 : ℝ) else 0 : ℝ) : ℂ)) *ᵥ w =
            (if hH_phys.eigenvalues j < E₀ + shift + ((1 : ℝ) / (g_inv : ℝ)) / 2 then (1 : ℂ) else 0) • w := by
          ext k; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
          rcases hdich_p j with hj1 | hj2 <;> rcases hdich k with hk1 | hk2
          · rw [ite_eq_left (by linarith only [hk1, hε_lt_half]), ite_eq_left (by linarith only [hj1, hε_lt_half])]; simp
          · rw [ite_eq_right (by linarith only [hk2, hg_pos]), ite_eq_left (by linarith only [hj1, hε_lt_half])]
            simp only [Complex.ofReal_zero, zero_mul, one_mul]
            have hne : (((hH.eigenvalues k + shift : ℝ)) : ℂ) ≠ ((hH_phys.eigenvalues j : ℝ) : ℂ) := fun he => by
              have hr := Complex.ofReal_injective he; linarith only [hr, hk2, hj1, hε_lt_half, hg_pos]
            have hsub : ((((hH.eigenvalues k + shift : ℝ)) : ℂ) - ((hH_phys.eigenvalues j : ℝ) : ℂ)) * w k = 0 := by
              linear_combination hdw k
            exact ((mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)).symm
          · rw [ite_eq_left (by linarith only [hk1, hε_lt_half]), ite_eq_right (by linarith only [hj2, hg_pos])]
            simp only [Complex.ofReal_one, one_mul, zero_mul]
            have hne : (((hH.eigenvalues k + shift : ℝ)) : ℂ) ≠ ((hH_phys.eigenvalues j : ℝ) : ℂ) := fun he => by
              have hr := Complex.ofReal_injective he; linarith only [hr, hk1, hj2, hε_lt_half, hg_pos]
            have hsub : ((((hH.eigenvalues k + shift : ℝ)) : ℂ) - ((hH_phys.eigenvalues j : ℝ) : ℂ)) * w k = 0 := by
              linear_combination hdw k
            exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
          · rw [ite_eq_right (by linarith only [hk2, hg_pos]), ite_eq_right (by linarith only [hj2, hg_pos])]; simp
        have hPl : P_low *ᵥ vj = (if hH_phys.eigenvalues j < E₀ + shift + ((1 : ℝ) / (g_inv : ℝ)) / 2 then (1 : ℂ) else 0) • vj := by
          unfold P_low hermFunGen
          calc (UH * Matrix.diagonal (fun k => ((if hH.eigenvalues k < E₀ + ((1 : ℝ) / (g_inv : ℝ)) / 2 then (1 : ℝ) else 0 : ℝ) : ℂ)) * UHᴴ) *ᵥ vj
              = UH *ᵥ (Matrix.diagonal (fun k => ((if hH.eigenvalues k < E₀ + ((1 : ℝ) / (g_inv : ℝ)) / 2 then (1 : ℝ) else 0 : ℝ) : ℂ)) *ᵥ w) := by
                  simp only [w, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
            _ = UH *ᵥ ((if hH_phys.eigenvalues j < E₀ + shift + ((1 : ℝ) / (g_inv : ℝ)) / 2 then (1 : ℂ) else 0) • w) := by rw [hdiag_w]
            _ = _ := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hUH1, Matrix.one_mulVec]
        exact hPl
      have hmul : P_low * Up = Up * Matrix.diagonal (fun j => if hH_phys.eigenvalues j < E₀ + shift + ((1 : ℝ) / (g_inv : ℝ)) / 2 then (1 : ℂ) else 0) := by
        ext q j
        have h1 : (P_low * Up) q j = (P_low *ᵥ fun r => Up r j) q := by simp [Matrix.mul_apply, mulVec, dotProduct]
        rw [h1, hact_j j]; simp [Matrix.mul_diagonal, mul_comm]
      symm
      calc P_low = P_low * (Up * Upᴴ) := by rw [hUp1, Matrix.mul_one]
        _ = (P_low * Up) * Upᴴ := by rw [← Matrix.mul_assoc]
        _ = Up * Matrix.diagonal (fun j => if hH_phys.eigenvalues j < E₀ + shift + ((1 : ℝ) / (g_inv : ℝ)) / 2 then (1 : ℂ) else 0) * Upᴴ := by rw [hmul]
        _ = P_phys := by
            unfold P_phys hermFunGen; refine congrArg (fun D => Up * D * Upᴴ) ?_
            ext a b; simp only [Matrix.diagonal_apply]; split_ifs <;> simp
    have htr_phys : ((P_act * H_act).trace).re = ((P_phys * H_phys).trace).re := by
      rw [htr_act]
      have h1 : P_phys * H_phys = hermFunGen hH_phys
          (fun lam => (if lam < E₀ + shift + ((1 : ℝ) / (g_inv : ℝ)) / 2 then 1 else 0) * lam) := by
        dsimp only [P_phys]; conv_lhs => arg 2; rw [← hermFunGen_id hH_phys]
        rw [hermFunGen_mul]; rfl
      rw [h1, hermFunGen_trace_re]
    have hPlow_tr : (P_low.trace).re = ((2 ^ p : ℕ) : ℝ) := by
      have htr := hermFunGen_trace_re hH (fun lam => if lam < E₀ + ((1 : ℝ) / (g_inv : ℝ)) / 2 then 1 else 0)
      change (P_low.trace).re = _ at htr
      rw [htr]
      have hcongr : ∀ i, (if hH.eigenvalues i < E₀ + ((1 : ℝ) / (g_inv : ℝ)) / 2 then (1 : ℝ) else 0) =
          if hH.eigenvalues i ≤ E₀ + ε_low then 1 else 0 := fun i => by
        rcases hdich i with h1 | h2
        · rw [ite_eq_left (by linarith only [h1, hε_lt_half]), ite_eq_left h1]
        · rw [ite_eq_right (by linarith only [h2, hg_pos]), ite_eq_right (by linarith only [h2, hε_lt_half, hg_pos])]
      simp_rw [hcongr, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
      exact_mod_cast hcard
    have hsplit : ((P_phys * H_phys).trace).re = ((P_low * segsActHam p segs hval).trace).re + shift * ((2 ^ p : ℕ) : ℝ) := by
      rw [hPphys_eq_Plow]
      have hH_add : H_phys = segsActHam p segs hval + ((shift : ℝ) : ℂ) • 1 := by
        dsimp only [H_phys]; ext a b
        simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, sub_neg_eq_add]
      rw [hH_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
        Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, hPlow_tr]
    rw [htr_phys, hsplit, add_div, mul_div_cancel_right₀ _ (by positivity : ((2 ^ p : ℕ) : ℝ) ≠ 0)]
  exact ⟨hE_act, hmean_act, hdich_act, hrank_act⟩

/-- **Master Section 6 Parameters (`Sec6Params`)**:
    Packages ALL universal constants of Sections 6.1–6.5 for a given `BaseTraceHyp h` in the exact
    dependency order of the paper (gap `g_net` BEFORE `C_pow`, `c₀` BEFORE `K_ξ` & `k_cut`!). -/
structure Sec6Params (h : BaseTraceHyp) where
  S : StarUnitaryData h
  -- Universal spectral gap from `t = L, K_ξ = 12` (independent of `C_pow`, `K_ξ`, `k_cut`!)
  g_net : ℝ
  c_g : ℝ
  C_Lg : ℝ
  hg_net : 0 < g_net
  hc_g : 0 < c_g
  hCLg_ge : 24 * 12 * ((S.a_star0 : ℝ) + 2) ≤ C_Lg
  hgap_full : ∀ {N : ℕ} (_hN : 1 ≤ N) (lenEdges : List (ℕ × ℕ × ℕ)) (L : ℕ)
    (_hL_C : C_Lg * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ))
    (hvalid : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ L ≤ e.2.2 ∧ e.2.2 ≤ 2 * L)
    (hdeg : ∀ v : Fin N, Fintype.card (Inc
      (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩ : Fin N))
      (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩ : Fin N)) v) ≤ 3)
    (intact : List ℕ),
      let segs := subsetSegs lenEdges (List.range N) intact
      have hval_segs : ValidSegs N segs := by
        have h' := subsetSegs_valid (edges := lenEdges) (verts := List.range N) (intact := intact)
          (fun e he => ⟨(hvalid e he).2.2.1, by
            have hlog : 0 ≤ Real.log ((N : ℝ) + 2) :=
              Real.log_nonneg (by have hNr : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr _hN; linarith only [hNr])
            have hCL2 : (2 : ℝ) ≤ C_Lg := by
              have hnn : (0 : ℝ) ≤ (S.a_star0 : ℝ) := Nat.cast_nonneg _
              linarith only [hnn, hCLg_ge]
            have hL_ge : (2 : ℝ) ≤ (L : ℝ) := by nlinarith only [_hL_C, hlog, hCL2]
            have hL2 : 2 ≤ L := by exact_mod_cast hL_ge
            have := (hvalid e he).2.2.2.1; omega⟩)
        simpa [List.length_range] using h'
      let hH := segsActHam_isHermitian N segs hval_segs
      let E₀ := hermGroundEnergy hH
      let W := 64 * Real.exp (-c_g * (L : ℝ))
      W ≤ g_net / 16 ∧
      (Finset.univ.filter fun i => hH.eigenvalues i ≤ E₀ + W).card = 2 ^ N ∧
      (∀ i, hH.eigenvalues i ≤ E₀ + W ∨ E₀ + g_net ≤ hH.eigenvalues i)
  g_inv : ℕ
  hg_inv : 1 ≤ g_inv
  hginv_le : (1 : ℝ) / (g_inv : ℝ) ≤ g_net
  -- Common odd-parity decay constants from `TransferParity.common_odd_decay_rate_ge`
  C_pow₀ : ℕ
  r_minus : ℝ
  r_plus : ℝ
  C_odd : ℝ
  hC_pow₀ : 1 ≤ C_pow₀
  hr_minus : 0 < r_minus
  hr_lt : r_minus < r_plus
  hr_plus : r_plus < 1
  hC_odd : 0 < C_odd
  -- Choice of `C_pow ≥ C_pow₀` so `B(L) = 8 * C_pow * L` kills high-energy excitations below `r_minus^(4 L) * e^{-200 L}`!
  C_pow : ℕ
  hC_pow_ge : C_pow₀ ≤ C_pow
  hC_pow_gap : 4 * |Real.log r_minus| + 200 ≤ 2 * (C_pow : ℝ) * g_net
  -- Bulk transfer-matrix decay `(c₀, C₀, k₀)` at `a_tm = 8 * (2 * C_B)`, INDEPENDENT of `K_ξ`!
  c₀ : ℝ
  C₀ : ℝ
  k₀ : ℕ
  hc₀ : 0 < c₀
  hC₀ : 0 < C₀
  hk₀ : 2 ≤ k₀
  htm₀ : ∀ (k : ℕ), k₀ ≤ k → ∀ t : ℝ,
    (k : ℝ) / (8 * (2 * (8 * (C_pow : ℝ)))) ≤ t → t ≤ (8 * (2 * (8 * (C_pow : ℝ)))) * (k : ℝ) →
    ∀ᶠ s : ℕ in atTop,
      let A := normTransferMat h s t
      let ε := C₀ * Real.exp (-c₀ * (k : ℝ))
      |(A ^ k).trace - 1| ≤ ε ∧
      |Real.exp (2 * t * boundaryEnergy h) * (StarJoining.freeVec s ⬝ᵥ (A ^ k *ᵥ StarJoining.freeVec s)) - 1| ≤ ε ∧
      ∃ (q : HistIdx s → ℝ) (lam₀ : ℝ),
        q ⬝ᵥ q = 1 ∧ 0 < q ⬝ᵥ StarJoining.freeVec s ∧ A *ᵥ q = lam₀ • q ∧ |lam₀ - 1| ≤ ε ∧
        (∀ w : HistIdx s → ℝ, A *ᵥ w = lam₀ • w → w = (q ⬝ᵥ w) • q) ∧
        StarJoining.parityOp s *ᵥ q = q ∧
        (∀ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 → R.det = 1 → histRotMat s R *ᵥ q = q) ∧
        traceNorm ((A ^ k).map Complex.ofReal -
          TransferBuffer.ketBra (fun u => ((q u : ℝ) : ℂ)) (fun u => ((q u : ℝ) : ℂ))) ≤ ε ∧
        Real.sqrt ((Real.exp (t * boundaryEnergy h) • (A ^ k *ᵥ StarJoining.freeVec s) - q) ⬝ᵥ
          (Real.exp (t * boundaryEnergy h) • (A ^ k *ᵥ StarJoining.freeVec s) - q)) ≤ ε
  -- Stub inverse fraction `K_ξ ≥ 12` chosen AFTER `c₀` so `2 * |log r_minus| / K_ξ < c₀ / 16`!
  K_ξ : ℕ
  hK_ξ : 12 ≤ K_ξ
  hK_ξ_odd : 2 * |Real.log r_minus| / (K_ξ : ℝ) ≤ c₀ / 16
  -- Möbius truncation order `k_cut ≥ 1` chosen AFTER `c₀` so `(k_cut + 1) * (c₀ / 8) ≥ 2 * |log r_minus| + 20`!
  k_cut : ℕ
  hk_cut : 1 ≤ k_cut
  hk_cut_tail : 2 * |Real.log r_minus| + 20 ≤ ((k_cut + 1 : ℕ) : ℝ) * (c₀ / 8)
  -- Odd-parity decay rate witnesses at `B = 8 * C_pow * L` and `2 * B = 8 * (2 * C_pow) * L`
  L_odd_B : ℕ
  hL_odd_B : 4 ≤ L_odd_B
  hodd_B : ∀ (L : ℕ) (hL : L_odd_B ≤ L),
    let B : ℝ := 8 * (C_pow : ℝ) * (L : ℝ)
    let k0 : ℕ := 2 * (L / 2)
    have hk0 : 0 < k0 := by dsimp [k0]; omega
    let ρ : ℝ := (wM h B k0 hk0) ^ ((k0 : ℝ)⁻¹)
    r_minus ≤ ρ ∧ ρ ≤ r_plus ∧
    (∀ (k : ℕ) (hk : 0 < k), Even k → L / 4 ≤ k → k ≤ 8 * L →
      ρ ^ k * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ wM h B k hk ∧
      wM h B k hk ≤ ρ ^ k * Real.exp (C_odd * Real.sqrt (L : ℝ)))
  L_odd_2B : ℕ
  hL_odd_2B : 4 ≤ L_odd_2B
  hodd_2B : ∀ (L : ℕ) (hL : L_odd_2B ≤ L),
    let B2 : ℝ := 8 * ((2 * C_pow : ℕ) : ℝ) * (L : ℝ)
    let k0 : ℕ := 2 * (L / 2)
    have hk0 : 0 < k0 := by dsimp [k0]; omega
    let ρ : ℝ := (wM h B2 k0 hk0) ^ ((k0 : ℝ)⁻¹)
    r_minus ≤ ρ ∧ ρ ≤ r_plus ∧
    (∀ (k : ℕ) (hk : 0 < k), Even k → L / 4 ≤ k → k ≤ 8 * L →
      ρ ^ k * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ wM h B2 k hk ∧
      wM h B2 k hk ≤ ρ ^ k * Real.exp (C_odd * Real.sqrt (L : ℝ)))

/-- Convenience: `C_B = 8 * C_pow` and `B(L) = C_B * L`. -/
def Sec6Params.C_B {h : BaseTraceHyp} (P : Sec6Params h) : ℝ := 8 * (P.C_pow : ℝ)
def Sec6Params.B {h : BaseTraceHyp} (P : Sec6Params h) (L : ℕ) : ℝ := P.C_B * (L : ℝ)

lemma Sec6Params.C_B_ge_8 {h : BaseTraceHyp} (P : Sec6Params h) : 8 ≤ P.C_B := by
  unfold Sec6Params.C_B
  have h1 : (1 : ℝ) ≤ (P.C_pow : ℝ) := by exact_mod_cast le_trans P.hC_pow₀ P.hC_pow_ge
  linarith only [h1]

/-- Existence of a valid `Sec6Params h` for ANY `BaseTraceHyp h`. -/
theorem exists_sec6Params (h : BaseTraceHyp) : Nonempty (Sec6Params h) := by
  obtain ⟨S⟩ := exists_starUnitaryData h
  obtain ⟨g_net, c_g, C_Lg, hg_net, hc_g, hCLg_ge, hgap_full⟩ := universal_graph_gap S
  let g_inv : ℕ := Nat.ceil (1 / g_net) + 1
  have hg_inv : 1 ≤ g_inv := by dsimp [g_inv]; omega
  have hginv_le : (1 : ℝ) / (g_inv : ℝ) ≤ g_net := by
    have hceil : 1 / g_net ≤ (g_inv : ℝ) := by
      have h1 : 1 / g_net ≤ (Nat.ceil (1 / g_net) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / g_net) : ℝ) ≤ (g_inv : ℝ) := by exact_mod_cast (by dsimp [g_inv]; omega : Nat.ceil (1 / g_net) ≤ g_inv)
      linarith only [h1, h2]
    have hginv_pos : (0 : ℝ) < (g_inv : ℝ) := by exact_mod_cast hg_inv
    rw [div_le_iff₀ hginv_pos]
    have hmul := mul_le_mul_of_nonneg_right hceil hg_net.le
    rw [div_mul_cancel₀ _ hg_net.ne'] at hmul
    linarith only [hmul]
  obtain ⟨C_pow₀, r_minus, r_plus, C_odd, hC_pow₀, hr_minus, hr_lt, hr_plus, hC_odd, hodd_all⟩ :=
    TransferParity.common_odd_decay_rate_ge h
  obtain ⟨n_pow, hn_pow⟩ := exists_nat_gt ((4 * |Real.log r_minus| + 200) / (2 * g_net))
  let C_pow : ℕ := max C_pow₀ n_pow
  have hC_pow_ge : C_pow₀ ≤ C_pow := le_max_left _ _
  have hC_pow_gap : 4 * |Real.log r_minus| + 200 ≤ 2 * (C_pow : ℝ) * g_net := by
    have h1 : (4 * |Real.log r_minus| + 200) / (2 * g_net) < (C_pow : ℝ) :=
      lt_of_lt_of_le hn_pow (Nat.cast_le.mpr (le_max_right _ _))
    have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * g_net)).mp h1
    linarith only [h2]
  have hCB_ge8 : (8 : ℝ) ≤ 8 * (C_pow : ℝ) := by
    have h1 : (1 : ℝ) ≤ (C_pow : ℝ) := by exact_mod_cast le_trans hC_pow₀ hC_pow_ge
    linarith only [h1]
  obtain ⟨c₀, C₀, k₀, hc₀, hC₀, hk₀, htm₀⟩ :=
    normTransferMat_dominant_even_bounds h (8 * (2 * (8 * (C_pow : ℝ)))) (by linarith only [hCB_ge8])
  obtain ⟨n_K, hn_K⟩ := exists_nat_gt (32 * |Real.log r_minus| / c₀ + 12)
  let K_ξ : ℕ := max 12 n_K
  have hK_ξ : 12 ≤ K_ξ := le_max_left _ _
  have hK_ξ_odd : 2 * |Real.log r_minus| / (K_ξ : ℝ) ≤ c₀ / 16 := by
    have hK_pos : (0 : ℝ) < (K_ξ : ℝ) := by exact_mod_cast (by omega : 0 < K_ξ)
    have h1 : 32 * |Real.log r_minus| / c₀ < (K_ξ : ℝ) := by
      have h2 := lt_of_lt_of_le hn_K (Nat.cast_le.mpr (le_max_right 12 n_K))
      linarith only [h2]
    have h2 : 32 * |Real.log r_minus| < (K_ξ : ℝ) * c₀ := (div_lt_iff₀ hc₀).mp h1
    rw [div_le_div_iff₀ hK_pos (by norm_num)]
    linarith only [h2]
  obtain ⟨n_k, hn_k⟩ := exists_nat_gt ((2 * |Real.log r_minus| + 20) / (c₀ / 8) + 1)
  let k_cut : ℕ := max 1 n_k
  have hk_cut : 1 ≤ k_cut := le_max_left _ _
  have hk_cut_tail : 2 * |Real.log r_minus| + 20 ≤ ((k_cut + 1 : ℕ) : ℝ) * (c₀ / 8) := by
    have h1 : (2 * |Real.log r_minus| + 20) / (c₀ / 8) < ((k_cut + 1 : ℕ) : ℝ) := by
      have h2 := lt_of_lt_of_le hn_k (Nat.cast_le.mpr (le_max_right 1 n_k))
      push_cast; linarith only [h2]
    exact ((div_lt_iff₀ (by positivity : 0 < c₀ / 8)).mp h1).le
  obtain ⟨L_odd_B, hL_odd_B, hodd_B_raw⟩ := hodd_all C_pow hC_pow_ge
  obtain ⟨L_odd_2B, hL_odd_2B, hodd_2B_raw⟩ := hodd_all (2 * C_pow) (by omega)
  refine ⟨⟨S, g_net, c_g, C_Lg, hg_net, hc_g, hCLg_ge, hgap_full, g_inv, hg_inv, hginv_le,
    C_pow₀, r_minus, r_plus, C_odd, hC_pow₀, hr_minus, hr_lt, hr_plus, hC_odd,
    C_pow, hC_pow_ge, hC_pow_gap, c₀, C₀, k₀, hc₀, hC₀, hk₀, htm₀,
    K_ξ, hK_ξ, hK_ξ_odd, k_cut, hk_cut, hk_cut_tail,
    L_odd_B, hL_odd_B, fun L hL => ?_, L_odd_2B, hL_odd_2B, fun L hL => ?_⟩⟩
  · have h := hodd_B_raw L hL
    exact ⟨h.1, h.2.1, fun k hk hev hk1 hk2 => ⟨(h.2.2.2.2.1 k hk hev hk1 hk2).1, (h.2.2.2.2.1 k hk hev hk1 hk2).2.1⟩⟩
  · have h := hodd_2B_raw L hL
    exact ⟨h.1, h.2.1, fun k hk hev hk1 hk2 => ⟨(h.2.2.2.2.1 k hk hev hk1 hk2).1, (h.2.2.2.2.1 k hk hev hk1 hk2).2.1⟩⟩

lemma validSegs2_of_hvalid {h : BaseTraceHyp} (P : Sec6Params h)
    {C_Lsub : ℝ} (hCL_ge : P.C_Lg ≤ C_Lsub)
    {N L : ℕ} (hN : 1 ≤ N) (hL_C : C_Lsub * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ))
    {lenEdges : List (ℕ × ℕ × ℕ)}
    (hvalid : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ L ≤ e.2.2 ∧ e.2.2 ≤ 2 * L) :
    ∀ e ∈ lenEdges, e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2 := fun e he =>
  ⟨(hvalid e he).2.2.1, by
    have hlog : 0 ≤ Real.log ((N : ℝ) + 2) :=
      Real.log_nonneg (by have hNr : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN; linarith only [hNr])
    have hCL2 : (2 : ℝ) ≤ C_Lsub := by
      have hnn : (0 : ℝ) ≤ (P.S.a_star0 : ℝ) := Nat.cast_nonneg _
      linarith only [hnn, P.hCLg_ge, hCL_ge]
    have hL_ge : (2 : ℝ) ≤ (L : ℝ) := by nlinarith only [hL_C, hlog, hCL2]
    have hL2 : 2 ≤ L := by exact_mod_cast hL_ge
    have := (hvalid e he).2.2.2.1; omega⟩

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **Uniform Gap & `CompSpectralSpec` for ALL Induced Subsets, Stars & Connected Clusters (Section 6.2)**:
    Combines `P.hgap_full`, `subsetSegs_cut_split_stars`, `segsActHam_kramers_ground_mult_ge_two`,
    `subsetSegs_perm_verts`, `subsetSegs_split_disjoint`, `kronSum_split_lowCluster_factors`, and
    `compSpectralSpec_of_segsActHam`!
    For ANY max-degree-3 graph `(N, lenEdges)` (`N ≥ 1`, `m_e ∈ [L, 2 L]`, `L ≥ C_Lg_sub * (log(N + 2) + 1)`),
    ANY `Nodup` vertex list `verts ⊆ range N` (`verts ≠ []`), and ANY intact edge list `intact`
    whose edges have both endpoints in `verts`:
    `segs_sub := subsetSegs lenEdges verts intact` has exact rank `2^{verts.length}` low cluster in
    `[E₀, E₀ + W]`, universal gap `P.g_net`, AND satisfies `CompSpectralSpec` with `P.g_inv`! -/
theorem subset_uniform_gap_and_compSpectralSpec {h : BaseTraceHyp} (P : Sec6Params h) :
    ∃ (C_Lsub : ℝ) (hCL_ge : P.C_Lg ≤ C_Lsub),
      ∀ {N : ℕ} (hN : 1 ≤ N) (lenEdges : List (ℕ × ℕ × ℕ)) (L : ℕ)
        (hL_C : C_Lsub * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ))
        (hvalid : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ L ≤ e.2.2 ∧ e.2.2 ≤ 2 * L)
        (_hdeg : ∀ v : Fin N, Fintype.card (Inc
          (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩ : Fin N))
          (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩ : Fin N)) v) ≤ 3)
        (verts : List ℕ) (_hnd : verts.Nodup) (_hsub : ∀ v ∈ verts, v < N)
        (intact : List ℕ)
        (_havoid : ∀ (k : ℕ) (hk : k < lenEdges.length), intact.contains k = true →
          (lenEdges[k]'hk).1 ∈ verts ∧ (lenEdges[k]'hk).2.1 ∈ verts),
          let segs := subsetSegs lenEdges verts intact
          have hval_segs : ValidSegs verts.length segs :=
            subsetSegs_valid (validSegs2_of_hvalid P hCL_ge hN hL_C hvalid)
          let hH := segsActHam_isHermitian verts.length segs hval_segs
          let E₀ := hermGroundEnergy hH
          let W := 64 * Real.exp (-P.c_g * (L : ℝ))
          let P_low := hermFunGen hH (fun lam => if lam < E₀ + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0)
          let z_bar := ((P_low * segsActHam verts.length segs hval_segs).trace).re / ((2 ^ verts.length : ℕ) : ℝ)
          let shift := (segsTotalDiamonds segs : ℝ) / 4
          W ≤ (1 : ℝ) / (8 * (P.g_inv : ℝ)) ∧
          (Finset.univ.filter fun i => hH.eigenvalues i ≤ E₀ + W).card = 2 ^ verts.length ∧
          (∀ i, hH.eigenvalues i ≤ E₀ + W ∨ E₀ + P.g_net ≤ hH.eigenvalues i) ∧
          CompSpectralSpec verts.length segs hval_segs P.g_inv (E₀ + shift) (z_bar + shift) := by
  let C_W : ℝ := (Real.log (512 * (P.g_inv : ℝ) + 2) + 2) / P.c_g
  let C_Lsub : ℝ := max P.C_Lg C_W
  have hCL_ge : P.C_Lg ≤ C_Lsub := le_max_left _ _
  refine ⟨C_Lsub, hCL_ge, ?_⟩
  intro N hN lenEdges L hL_C hvalid hdeg verts hnd hsub intact havoid segs hval_segs hH E₀ W P_low z_bar shift
  have hvalid2 : ∀ e ∈ lenEdges, e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2 :=
    validSegs2_of_hvalid P hCL_ge hN hL_C hvalid
  have hlogN_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by have hNr : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN; linarith only [hNr])
  have hL_Lg : P.C_Lg * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hCL_ge (by linarith only [hlogN_nn])) hL_C
  have hW_ginv : W ≤ (1 : ℝ) / (8 * (P.g_inv : ℝ)) := by
    have hginv_pos : (0 : ℝ) < (P.g_inv : ℝ) := by exact_mod_cast P.hg_inv
    have hCW_nn : 0 ≤ C_W := div_nonneg (by
      have h1 : 0 ≤ Real.log (512 * (P.g_inv : ℝ) + 2) := Real.log_nonneg (by linarith only [hginv_pos])
      linarith only [h1]) P.hc_g.le
    have hL_CW : C_W ≤ (L : ℝ) := by
      have h1 : C_W * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith only [hlogN_nn])) hL_C
      nlinarith only [h1, hlogN_nn, hCW_nn]
    have hcL : Real.log (512 * (P.g_inv : ℝ) + 2) ≤ P.c_g * (L : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hL_CW P.hc_g.le
      dsimp only [C_W] at hmul; rw [mul_div_cancel₀ _ P.hc_g.ne'] at hmul; linarith only [hmul]
    have hexp : 512 * (P.g_inv : ℝ) ≤ Real.exp (P.c_g * (L : ℝ)) := by
      have he := Real.exp_le_exp.mpr hcL
      rw [Real.exp_log (by positivity)] at he; linarith only [he]
    dsimp only [W]; rw [neg_mul, Real.exp_neg]
    have hpos := Real.exp_pos (P.c_g * (L : ℝ))
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (P.g_inv : ℝ))]
    have hmul := mul_le_mul_of_nonneg_right hexp (inv_pos.mpr hpos).le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul
    linarith only [hmul]
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  -- Helper: transport dichotomy & low-cluster card across any unitary equivalence!
  have hunit_trans : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
      [Fintype β] [DecidableEq β] [Nonempty β]
      {H₁ : Matrix α α ℂ} {H₂ : Matrix β β ℂ} (h1 : H₁.IsHermitian) (h2 : H₂.IsHermitian)
      (U : Matrix β α ℂ), U * Uᴴ = 1 → Uᴴ * U = 1 → U * H₁ * Uᴴ = H₂ →
      ∀ r : ℕ,
        ((Finset.univ.filter fun i => h1.eigenvalues i ≤ hermGroundEnergy h1 + W).card = r ∧
          ∀ i, h1.eigenvalues i ≤ hermGroundEnergy h1 + W ∨ hermGroundEnergy h1 + P.g_net ≤ h1.eigenvalues i) →
        ((Finset.univ.filter fun j => h2.eigenvalues j ≤ hermGroundEnergy h2 + W).card = r ∧
          ∀ j, h2.eigenvalues j ≤ hermGroundEnergy h2 + W ∨ hermGroundEnergy h2 + P.g_net ≤ h2.eigenvalues j) := by
    intro α β _ _ _ _ _ _ H₁ H₂ h1 h2 U hU1 hU2 hUH r ⟨hc1, hd1⟩
    have hE := WireTrotter.hermGroundEnergy_conj_unitary h1 h2 U hU1 hU2 hUH
    have hsum : ∀ f : ℝ → ℝ, ∑ j, f (h2.eigenvalues j) = ∑ i, f (h1.eigenvalues i) := fun f => by
      have htr := (WireTrotter.hermFunGen_trace_conj_unitary h1 h2 U hU1 hU2 hUH f).1
      rw [hermFunGen_trace, hermFunGen_trace] at htr
      exact Complex.ofReal_inj.mp (by simpa only [Complex.ofReal_sum] using htr)
    constructor
    · rw [hE]
      have h := hsum (fun x => if x ≤ hermGroundEnergy h1 + W then 1 else 0)
      simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero] at h
      exact (Nat.cast_injective h).trans hc1
    · intro j; rw [hE]
      let f_bad : ℝ → ℝ := fun x => if hermGroundEnergy h1 + W < x ∧ x < hermGroundEnergy h1 + P.g_net then 1 else 0
      have h0 : ∑ k, f_bad (h2.eigenvalues k) = 0 := by
        rw [hsum f_bad]; refine Finset.sum_eq_zero fun k _ => ?_; dsimp only [f_bad]
        rcases hd1 k with hk | hk
        · rw [ite_eq_right (fun hc => by linarith only [hc.1, hk])]
        · rw [ite_eq_right (fun hc => by linarith only [hc.2, hk])]
      have hle0 : f_bad (h2.eigenvalues j) ≤ 0 := by
        have h' := Finset.single_le_sum (f := fun k => f_bad (h2.eigenvalues k))
          (fun k _ => by dsimp only [f_bad]; split_ifs <;> norm_num) (Finset.mem_univ j)
        linarith only [h', h0]
      by_contra hnot; push Not at hnot
      have h' : f_bad (h2.eigenvalues j) = 1 := by dsimp only [f_bad]; rw [ite_eq_left hnot]
      linarith only [h', hle0]
  -- Step 1: On the all-cut full graph (`intact = []`), every single star `[v]` (`v < N`) has
  -- low-cluster card `≥ 2` (Kramers) and their product is `2^N`, forcing EVERY star to have card `= 2`!
  have hcut_full := P.hgap_full hN lenEdges L hL_Lg hvalid hdeg []
  have hW_g16 : W ≤ P.g_net / 16 := hcut_full.1
  have h2W_lt_g : 2 * W < P.g_net := by linarith only [hW_g16, P.hg_net]
  -- Inductively split any `Nodup` list `vs` with `vs ⊆ range N` on `intact = []` into single stars!
  have hcut_split_card : ∀ (vs : List ℕ), vs.Nodup →
      let segs_vs := subsetSegs lenEdges vs []
      let hH_vs := segsActHam_isHermitian vs.length segs_vs (subsetSegs_valid hvalid2)
      ∀ r : ℕ,
        ((Finset.univ.filter fun i => hH_vs.eigenvalues i ≤ hermGroundEnergy hH_vs + W).card = r ∧
          ∀ i, hH_vs.eigenvalues i ≤ hermGroundEnergy hH_vs + W ∨
            hermGroundEnergy hH_vs + P.g_net ≤ hH_vs.eigenvalues i) →
        (vs.map fun v =>
          (Finset.univ.filter fun i =>
            (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid2)).eigenvalues i ≤
              hermGroundEnergy (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid2)) + W).card).prod = r ∧
        (∀ v ∈ vs,
          ∀ i, (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid2)).eigenvalues i ≤
              hermGroundEnergy (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid2)) + W ∨
            hermGroundEnergy (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid2)) + P.g_net ≤
              (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid2)).eigenvalues i) := by
    intro vs
    induction vs with
    | nil =>
      intro _ segs_vs hH_vs r ⟨hrc, _⟩
      -- `segs_vs = []`, `ActIdx 0 0` has card 1, so `r = 1`!
      have hcard1 : Fintype.card (Fin (2 ^ ([] : List ℕ).length) × (Fin (segsTotalDiamonds segs_vs) → CellIdx)) = 1 := by
        have hnil : segs_vs = [] := by
          dsimp only [segs_vs]; unfold subsetSegs
          rw [List.flatMap_eq_nil_iff]; intro k _; simp [List.idxOf?, List.findIdx?, List.findIdx?.go]
        rw [hnil, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]; rfl
      have hr1 : r = 1 := by
        have hle : r ≤ 1 := by
          rw [← hrc]
          exact le_trans (Finset.card_le_univ _) (le_of_eq hcard1)
        obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_matGroundEnergy_gen hH_vs
        have hi₀_mem : i₀ ∈ Finset.univ.filter fun i => hH_vs.eigenvalues i ≤ hermGroundEnergy hH_vs + W := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hi₀, matGroundEnergy_eq_hermGroundEnergy_local hH_vs]; linarith only [hW_nn]
        have hge : 1 ≤ r := by rw [← hrc]; exact Finset.card_pos.mpr ⟨i₀, hi₀_mem⟩
        omega
      simp [hr1]
    | cons v rest ih =>
      intro hnd_vr segs_vs hH_vs r hspec_vr
      rw [List.nodup_cons] at hnd_vr
      have hdisj : ∀ u ∈ ([v] : List ℕ), u ∉ rest := fun u hu => by
        rw [List.mem_singleton] at hu; subst hu; exact hnd_vr.1
      have havoid0 : ∀ (k : ℕ) (hk : k < lenEdges.length), ([] : List ℕ).contains k = true →
          (lenEdges[k]'hk).1 ∉ rest ∧ (lenEdges[k]'hk).2.1 ∉ rest := fun _ _ hc => by simp at hc
      obtain ⟨_, U, hU1, hU2, hUH⟩ := subsetSegs_split_disjoint lenEdges [] hdisj hvalid2 havoid0
      set hv1 := segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid2)
      set hrest := segsActHam_isHermitian rest.length (subsetSegs lenEdges rest []) (subsetSegs_valid hvalid2)
      have h12 := @hunit_trans _ _ _ _ _ _
        (@instDecidableEqProd _ _ (Classical.decEq _) (Classical.decEq _)) _
        _ _ hH_vs (kronSum_isHermitian hv1 hrest) U
        (hU1.trans (matrix_one_congr_decEq_local _ _)) hU2 hUH r hspec_vr
      obtain ⟨hdv, hdrest, hprod⟩ := kronSum_split_lowCluster_factors hv1 hrest hW_nn h2W_lt_g h12.2 h12.1
      obtain ⟨hih_prod, hih_dich⟩ := ih hnd_vr.2 _ ⟨rfl, hdrest⟩
      refine ⟨?_, fun u hu => ?_⟩
      · simp only [List.map_cons, List.prod_cons, hih_prod, hprod]
      · rcases List.mem_cons.mp hu with rfl | hmem
        · exact hdv
        · exact hih_dich u hmem
  have hstar_kramers : ∀ v : ℕ,
      2 ≤ (Finset.univ.filter fun i =>
        (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid2)).eigenvalues i ≤
          hermGroundEnergy (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid2)) + W).card := fun v => by
    have hk := segsActHam_kramers_ground_mult_ge_two (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid2)
    refine le_trans hk (Finset.card_le_card fun i hi => ?_)
    have heq := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith only [heq, hW_nn]⟩
  -- Apply `hcut_split_card` to `List.range N`: product of `c_v ≥ 2` equals `2^N`, forcing `c_v = 2` for every `v < N`!
  have hrange_split : ( (List.range N).map fun v =>
        (Finset.univ.filter fun i =>
          (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid2)).eigenvalues i ≤
            hermGroundEnergy (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid2)) + W).card).prod = 2 ^ N ∧
      ∀ v ∈ List.range N,
        ∀ i, (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid2)).eigenvalues i ≤
            hermGroundEnergy (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid2)) + W ∨
          hermGroundEnergy (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid2)) + P.g_net ≤
            (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid2)).eigenvalues i := by
    have hspec_r : (Finset.univ.filter fun i =>
          (segsActHam_isHermitian (List.range N).length (subsetSegs lenEdges (List.range N) []) (subsetSegs_valid hvalid2)).eigenvalues i ≤
            hermGroundEnergy (segsActHam_isHermitian (List.range N).length (subsetSegs lenEdges (List.range N) []) (subsetSegs_valid hvalid2)) + W).card = 2 ^ N ∧
        ∀ i, (segsActHam_isHermitian (List.range N).length (subsetSegs lenEdges (List.range N) []) (subsetSegs_valid hvalid2)).eigenvalues i ≤
            hermGroundEnergy (segsActHam_isHermitian (List.range N).length (subsetSegs lenEdges (List.range N) []) (subsetSegs_valid hvalid2)) + W ∨
          hermGroundEnergy (segsActHam_isHermitian (List.range N).length (subsetSegs lenEdges (List.range N) []) (subsetSegs_valid hvalid2)) + P.g_net ≤
            (segsActHam_isHermitian (List.range N).length (subsetSegs lenEdges (List.range N) []) (subsetSegs_valid hvalid2)).eigenvalues i := by
      -- Only difference between `hcut_full` and this is `List.length_range : (List.range N).length = N`!
      have hlen : (List.range N).length = N := List.length_range
      -- Transport cleanly via `hlen`!
      have htrans : ∀ (n : ℕ) (hn : n = N) (hv : ValidSegs n (subsetSegs lenEdges (List.range N) [])),
          (Finset.univ.filter fun i => (segsActHam_isHermitian n (subsetSegs lenEdges (List.range N) []) hv).eigenvalues i ≤
              hermGroundEnergy (segsActHam_isHermitian n (subsetSegs lenEdges (List.range N) []) hv) + W).card = 2 ^ N ∧
          ∀ i, (segsActHam_isHermitian n (subsetSegs lenEdges (List.range N) []) hv).eigenvalues i ≤
              hermGroundEnergy (segsActHam_isHermitian n (subsetSegs lenEdges (List.range N) []) hv) + W ∨
            hermGroundEnergy (segsActHam_isHermitian n (subsetSegs lenEdges (List.range N) []) hv) + P.g_net ≤
              (segsActHam_isHermitian n (subsetSegs lenEdges (List.range N) []) hv).eigenvalues i := by
        rintro _ rfl hv; exact ⟨hcut_full.2.1, hcut_full.2.2⟩
      exact htrans (List.range N).length hlen (subsetSegs_valid hvalid2)
    exact hcut_split_card (List.range N) List.nodup_range (2 ^ N) hspec_r
  have hstar_card2 : ∀ v < N,
      (Finset.univ.filter fun i =>
        (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid2)).eigenvalues i ≤
          hermGroundEnergy (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid2)) + W).card = 2 := by
    have hprod_ge : ∀ (l : List ℕ) (f : ℕ → ℕ), (∀ x ∈ l, 2 ≤ f x) → (l.map f).prod = 2 ^ l.length →
        ∀ x ∈ l, f x = 2 := by
      intro l f hf hpr
      induction l with
      | nil => intro x hx; simp at hx
      | cons a tl ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ'] at hpr
        have ha2 : 2 ≤ f a := hf a List.mem_cons_self
        have htl_ge : 2 ^ tl.length ≤ (tl.map f).prod := by
          have hgen : ∀ l' : List ℕ, (∀ y ∈ l', 2 ≤ f y) → 2 ^ l'.length ≤ (l'.map f).prod := by
            intro l' hl'
            induction l' with
            | nil => simp
            | cons b bs ih2 =>
              simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
              exact Nat.mul_le_mul (hl' b List.mem_cons_self)
                (ih2 fun y hy => hl' y (List.mem_cons_of_mem b hy))
          exact hgen tl fun y hy => hf y (List.mem_cons_of_mem a hy)
        have hfa_eq : f a = 2 := by
          by_contra hne
          have hge3 : 3 ≤ f a := by omega
          have h3 : 3 * 2 ^ tl.length ≤ f a * (tl.map f).prod := Nat.mul_le_mul hge3 htl_ge
          have h2pos : 0 < 2 ^ tl.length := by positivity
          omega
        have htl_eq : (tl.map f).prod = 2 ^ tl.length := by
          rw [hfa_eq] at hpr; exact Nat.eq_of_mul_eq_mul_left (by norm_num) hpr
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hfa_eq
        · exact ih (fun y hy => hf y (List.mem_cons_of_mem a hy)) htl_eq x hmem
    have hall := hprod_ge (List.range N) _ (fun v _ => hstar_kramers v) (by rw [List.length_range]; exact hrange_split.1)
    intro v hv; exact hall v (List.mem_range.mpr hv)
  -- Step 2: Split `List.range N` into `verts ++ verts₂` via `subsetSegs_perm_verts` + `subsetSegs_split_disjoint`!
  let verts₂ : List ℕ := (List.range N).filter fun v => !verts.contains v
  have hnd₂ : verts₂.Nodup := List.Nodup.filter _ List.nodup_range
  have hdisj : ∀ v ∈ verts, v ∉ verts₂ := fun v hv hv2 => by
    have hf := (List.mem_filter.mp hv2).2
    have hc : verts.contains v = true := List.contains_iff_mem.mpr hv
    rw [hc] at hf; simp at hf
  have hnd_app : (verts ++ verts₂).Nodup :=
    List.nodup_append.mpr ⟨hnd, hnd₂, fun a ha b hb h => hdisj a ha (h ▸ hb)⟩
  have hperm : (verts ++ verts₂).Perm (List.range N) := by
    refine (List.perm_ext_iff_of_nodup hnd_app List.nodup_range).mpr fun v => ?_
    simp only [List.mem_append, verts₂, List.mem_filter, List.mem_range, Bool.not_eq_true']
    constructor
    · rintro (hv | ⟨hvr, _⟩)
      · exact hsub v hv
      · exact hvr
    · intro hvr
      by_cases hv : v ∈ verts
      · exact Or.inl hv
      · exact Or.inr ⟨hvr, Bool.eq_false_iff.mpr fun hc => hv (List.contains_iff_mem.mp hc)⟩
  have hlen_app : (verts ++ verts₂).length = N := hperm.length_eq.trans List.length_range
  have havoid₂ : ∀ (k : ℕ) (hk : k < lenEdges.length), intact.contains k = true →
      (lenEdges[k]'hk).1 ∉ verts₂ ∧ (lenEdges[k]'hk).2.1 ∉ verts₂ := fun k hk hc =>
    ⟨hdisj _ (havoid k hk hc).1, hdisj _ (havoid k hk hc).2⟩
  -- Transport `P.hgap_full` at `intact` from `List.range N` to `verts ++ verts₂`, then split via `subsetSegs_split_disjoint`!
  have hfull_int := P.hgap_full hN lenEdges L hL_Lg hvalid hdeg intact
  have hspec_range_int : (Finset.univ.filter fun i =>
        (segsActHam_isHermitian (List.range N).length (subsetSegs lenEdges (List.range N) intact) (subsetSegs_valid hvalid2)).eigenvalues i ≤
          hermGroundEnergy (segsActHam_isHermitian (List.range N).length (subsetSegs lenEdges (List.range N) intact) (subsetSegs_valid hvalid2)) + W).card = 2 ^ N ∧
      ∀ i, (segsActHam_isHermitian (List.range N).length (subsetSegs lenEdges (List.range N) intact) (subsetSegs_valid hvalid2)).eigenvalues i ≤
          hermGroundEnergy (segsActHam_isHermitian (List.range N).length (subsetSegs lenEdges (List.range N) intact) (subsetSegs_valid hvalid2)) + W ∨
        hermGroundEnergy (segsActHam_isHermitian (List.range N).length (subsetSegs lenEdges (List.range N) intact) (subsetSegs_valid hvalid2)) + P.g_net ≤
          (segsActHam_isHermitian (List.range N).length (subsetSegs lenEdges (List.range N) intact) (subsetSegs_valid hvalid2)).eigenvalues i := by
    have htrans : ∀ (n : ℕ) (hn : n = N) (hv : ValidSegs n (subsetSegs lenEdges (List.range N) intact)),
        (Finset.univ.filter fun i => (segsActHam_isHermitian n (subsetSegs lenEdges (List.range N) intact) hv).eigenvalues i ≤
            hermGroundEnergy (segsActHam_isHermitian n (subsetSegs lenEdges (List.range N) intact) hv) + W).card = 2 ^ N ∧
        ∀ i, (segsActHam_isHermitian n (subsetSegs lenEdges (List.range N) intact) hv).eigenvalues i ≤
            hermGroundEnergy (segsActHam_isHermitian n (subsetSegs lenEdges (List.range N) intact) hv) + W ∨
          hermGroundEnergy (segsActHam_isHermitian n (subsetSegs lenEdges (List.range N) intact) hv) + P.g_net ≤
            (segsActHam_isHermitian n (subsetSegs lenEdges (List.range N) intact) hv).eigenvalues i := by
      rintro _ rfl hv; exact ⟨hfull_int.2.1, hfull_int.2.2⟩
    exact htrans (List.range N).length List.length_range (subsetSegs_valid hvalid2)
  obtain ⟨U_p, hUp1, hUp2, hUpH⟩ := subsetSegs_perm_verts lenEdges intact List.nodup_range hnd_app hperm.symm hvalid2
  have hspec_app := hunit_trans
    (segsActHam_isHermitian (List.range N).length (subsetSegs lenEdges (List.range N) intact) (subsetSegs_valid hvalid2))
    (segsActHam_isHermitian (verts ++ verts₂).length (subsetSegs lenEdges (verts ++ verts₂) intact) (subsetSegs_valid hvalid2))
    U_p hUp1 hUp2 hUpH (2 ^ N) hspec_range_int
  obtain ⟨_, U_s, hUs1, hUs2, hUsH⟩ := subsetSegs_split_disjoint lenEdges intact hdisj hvalid2 havoid₂
  set hH_v2 := segsActHam_isHermitian verts₂.length (subsetSegs lenEdges verts₂ []) (subsetSegs_valid hvalid2)
  have hspec_ks := @hunit_trans _ _ _ _ _ _
    (@instDecidableEqProd _ _ (Classical.decEq _) (Classical.decEq _)) _
    _ _
    (segsActHam_isHermitian (verts ++ verts₂).length (subsetSegs lenEdges (verts ++ verts₂) intact) (subsetSegs_valid hvalid2))
    (kronSum_isHermitian hH hH_v2)
    U_s (hUs1.trans (matrix_one_congr_decEq_local _ _)) hUs2 hUsH (2 ^ N) hspec_app
  obtain ⟨hdich_sub, hdich_v2, hprod_sub⟩ := kronSum_split_lowCluster_factors hH hH_v2
    hW_nn h2W_lt_g hspec_ks.2 hspec_ks.1
  -- On `verts₂` (with `intact = []`), `hcut_split_card` + `hstar_card2` gives `card₂ = 2 ^ verts₂.length`!
  have hcard_v2 : (Finset.univ.filter fun j =>
      (segsActHam_isHermitian verts₂.length (subsetSegs lenEdges verts₂ []) (subsetSegs_valid hvalid2)).eigenvalues j ≤
        hermGroundEnergy (segsActHam_isHermitian verts₂.length (subsetSegs lenEdges verts₂ []) (subsetSegs_valid hvalid2)) + W).card =
      2 ^ verts₂.length := by
    have hsp2 := (hcut_split_card verts₂ hnd₂ _ ⟨rfl, hdich_v2⟩).1
    rw [← hsp2]
    have hmap2 : verts₂.map (fun v =>
        (Finset.univ.filter fun i =>
          (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid2)).eigenvalues i ≤
            hermGroundEnergy (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid2)) + W).card) =
        verts₂.map (fun _ => 2) := by
      refine List.map_congr_left fun v hv => hstar_card2 v (List.mem_range.mp (List.mem_filter.mp hv).1)
    rw [hmap2, List.map_const', List.prod_replicate]
  rw [hcard_v2] at hprod_sub
  have hcard_sub : (Finset.univ.filter fun i => hH.eigenvalues i ≤ E₀ + W).card = 2 ^ verts.length := by
    have hpow_eq : 2 ^ N = 2 ^ verts.length * 2 ^ verts₂.length := by
      rw [← pow_add, ← List.length_append, hlen_app]
    rw [hpow_eq] at hprod_sub
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hprod_sub
  have hdich_ginv : ∀ i, hH.eigenvalues i ≤ E₀ + W ∨ E₀ + (1 : ℝ) / (P.g_inv : ℝ) ≤ hH.eigenvalues i := fun i => by
    rcases hdich_sub i with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith only [h2, P.hginv_le])
  refine ⟨hW_ginv, hcard_sub, hdich_sub, ?_⟩
  exact compSpectralSpec_of_segsActHam verts.length segs hval_segs P.hg_inv hW_nn hW_ginv hdich_ginv hcard_sub

end FilterAndUniformGap

/-! ## Section 5: Isolated Pair Readout & Multi-Wire Effective Heisenberg Approximation (Sections 6.3–6.4) -/

section PairReadoutAndMultiwire

/-! ### Part 5A: 90° `SO(3)` Axis-Rotation Equivariance & Pair-Contraction Symmetry -/

/-- Exact permutation of `Fin 4` induced by `axisRotToZ α` (`0 ↦ 0`, and `z=3 ↦ α+1`). -/
private def axisRotPerm : Fin 3 → Fin 4 ≃ Fin 4
  | ⟨0, _⟩ =>
      { toFun := ![0, 3, 2, 1]
        invFun := ![0, 3, 2, 1]
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
  | ⟨1, _⟩ =>
      { toFun := ![0, 1, 3, 2]
        invFun := ![0, 1, 3, 2]
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
  | ⟨2, _⟩ => Equiv.refl (Fin 4)

/-- Exact sign `± 1` on `Fin 4` induced by `axisRotToZ α`. -/
private def axisRotSign : Fin 3 → Fin 4 → ℝ
  | ⟨0, _⟩ => ![1, -1, 1, 1]
  | ⟨1, _⟩ => ![1, 1, -1, 1]
  | ⟨2, _⟩ => fun _ => 1

private lemma axisRotSign_sq (α : Fin 3) (b : Fin 4) : (axisRotSign α b) ^ 2 = 1 := by
  fin_cases α <;> fin_cases b <;> norm_num [axisRotSign]

private lemma blockRot4_axisRotToZ_eq (α : Fin 3) (a b : Fin 4) :
    blockRot4 (axisRotToZ α) a b = if a = axisRotPerm α b then axisRotSign α b else 0 := by
  fin_cases α <;> fin_cases a <;> fin_cases b <;>
    simp [blockRot4, axisRotToZ, axisRotPerm, axisRotSign]

/-- Induced permutation on `HistIdx s = Fin s → Fin 4`. -/
private def histAxisRotPerm (s : ℕ) (α : Fin 3) : HistIdx s ≃ HistIdx s :=
  Equiv.arrowCongr (Equiv.refl (Fin s)) (axisRotPerm α)

/-- Induced sign `± 1` on `HistIdx s`. -/
private def histAxisRotSign (s : ℕ) (α : Fin 3) (u : HistIdx s) : ℝ :=
  ∏ ℓ : Fin s, axisRotSign α (u ℓ)

private lemma histAxisRotSign_sq (s : ℕ) (α : Fin 3) (u : HistIdx s) :
    (histAxisRotSign s α u) ^ 2 = 1 := by
  unfold histAxisRotSign
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun ℓ _ => axisRotSign_sq α (u ℓ)

private lemma histRotMat_axisRotToZ_apply (s : ℕ) (α : Fin 3) (u v : HistIdx s) :
    histRotMat s (axisRotToZ α) u v =
      if u = histAxisRotPerm s α v then histAxisRotSign s α v else 0 := by
  simp only [histRotMat, Matrix.of_apply, blockRot4_axisRotToZ_eq]
  by_cases huv : u = histAxisRotPerm s α v
  · rw [ite_eq_left huv]
    unfold histAxisRotSign
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    have hℓ : u ℓ = axisRotPerm α (v ℓ) := congrFun huv ℓ
    rw [ite_eq_left hℓ]
  · rw [ite_eq_right huv]
    have hex : ∃ ℓ : Fin s, u ℓ ≠ axisRotPerm α (v ℓ) := by
      by_contra hall; push Not at hall
      exact huv (funext hall)
    obtain ⟨ℓ₀, hℓ₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (ite_eq_right hℓ₀)

private lemma normTransferMat_pow_axisRot (h : BaseTraceHyp) (s k : ℕ) (t : ℝ) (α : Fin 3)
    (u v : HistIdx s) :
    ((normTransferMat h s t) ^ k) (histAxisRotPerm s α u) (histAxisRotPerm s α v) =
      histAxisRotSign s α u * histAxisRotSign s α v * ((normTransferMat h s t) ^ k) u v := by
  set O := histRotMat s (axisRotToZ α)
  set M := normTransferMat h s t
  have hOM : O * M = M * O :=
    histRotMat_comm_normTransferMat h s t (axisRotToZ α) (axisRotToZ_so3 α).1 (axisRotToZ_so3 α).2.2
  have hOMk : O * M ^ k = M ^ k * O := by
    induction k with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hOM, ← Matrix.mul_assoc]
  have h1 := congrFun (congrFun hOMk (histAxisRotPerm s α u)) v
  simp only [Matrix.mul_apply, O, histRotMat_axisRotToZ_apply] at h1
  rw [Finset.sum_eq_single u, Finset.sum_eq_single (histAxisRotPerm s α v)] at h1
  · simp only [↓reduceIte] at h1
    have hmul := congrArg (histAxisRotSign s α v * ·) h1
    have hsq : histAxisRotSign s α v * histAxisRotSign s α v = 1 := by
      rw [← sq]; exact histAxisRotSign_sq s α v
    calc (M ^ k) (histAxisRotPerm s α u) (histAxisRotPerm s α v)
        = (M ^ k) (histAxisRotPerm s α u) (histAxisRotPerm s α v) * 1 := (mul_one _).symm
      _ = (M ^ k) (histAxisRotPerm s α u) (histAxisRotPerm s α v) *
            (histAxisRotSign s α v * histAxisRotSign s α v) := by rw [hsq]
      _ = histAxisRotSign s α v * ((M ^ k) (histAxisRotPerm s α u) (histAxisRotPerm s α v) *
            histAxisRotSign s α v) := by ring
      _ = histAxisRotSign s α v * (histAxisRotSign s α u * (M ^ k) u v) := by rw [← hmul]
      _ = histAxisRotSign s α u * histAxisRotSign s α v * (M ^ k) u v := by ring
  · intro w _ hw; rw [ite_eq_right hw, mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro w _ hw
    have hne : histAxisRotPerm s α u ≠ histAxisRotPerm s α w :=
      fun he => hw ((histAxisRotPerm s α).injective he).symm
    rw [ite_eq_right hne, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma freeEnd_pow_axisRot (h : BaseTraceHyp) (s k : ℕ) (t : ℝ) (α : Fin 3)
    (u : HistIdx s) :
    (Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ k *ᵥ StarJoining.freeVec s))
        (histAxisRotPerm s α u) =
      histAxisRotSign s α u *
        (Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ k *ᵥ StarJoining.freeVec s)) u := by
  set O := histRotMat s (axisRotToZ α)
  set M := normTransferMat h s t
  have hOM : O * M = M * O :=
    histRotMat_comm_normTransferMat h s t (axisRotToZ α) (axisRotToZ_so3 α).1 (axisRotToZ_so3 α).2.2
  have hOMk : O * M ^ k = M ^ k * O := by
    induction k with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hOM, ← Matrix.mul_assoc]
  have hOf : O *ᵥ StarJoining.freeVec s = StarJoining.freeVec s := histRotMat_mulVec_freeVec s (axisRotToZ α)
  have hfix : O *ᵥ (Real.exp (t * boundaryEnergy h) • (M ^ k *ᵥ StarJoining.freeVec s)) =
      Real.exp (t * boundaryEnergy h) • (M ^ k *ᵥ StarJoining.freeVec s) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hOMk, ← Matrix.mulVec_mulVec, hOf]
  have h1 := congrFun hfix (histAxisRotPerm s α u)
  simp only [mulVec, dotProduct, O, histRotMat_axisRotToZ_apply] at h1
  rw [Finset.sum_eq_single u] at h1
  · simp only [↓reduceIte] at h1
    exact h1.symm
  · intro w _ hw
    have hne : histAxisRotPerm s α u ≠ histAxisRotPerm s α w :=
      fun he => hw ((histAxisRotPerm s α).injective he).symm
    rw [ite_eq_right hne, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Rotation axis & angle for `axisRotToZ α` (`α = 0`: `y, -π/2`; `α = 1`: `x, π/2`; `α = 2`: `z, 0`). -/
private def rotAxisOf : Fin 3 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 2

private def rotAngleOf : Fin 3 → ℝ
  | ⟨0, _⟩ => -(Real.pi / 2)
  | ⟨1, _⟩ => Real.pi / 2
  | ⟨2, _⟩ => 0

private lemma hermExpI_spinHalfComp_general (β : Fin 3) (θ : ℝ) :
    hermExpI (spinHalfComp_isHermitian β) θ =
      ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ) * 2) • spinHalfComp β := by
  have hsq : spinHalfComp β * spinHalfComp β = ((4 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    fin_cases β <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [spinHalfComp, spinHalfX, spinHalfY, spinHalfZ, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring_nf <;> simp [Complex.I_sq] <;> norm_num)
  set hA := spinHalfComp_isHermitian β
  have heig : ∀ i : Fin 2, hA.eigenvalues i = 1 / 2 ∨ hA.eigenvalues i = -(1 / 2) := fun i => by
    have h1 : hermFunGen hA (fun x => x * x) = ((4 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hid : (fun x : ℝ => x) = id := rfl
      rw [← hermFunGen_mul, hid, hermFunGen_id, hsq]
    set U : Matrix (Fin 2) (Fin 2) ℂ := hA.eigenvectorUnitary.1
    have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hD : Matrix.diagonal (fun k : Fin 2 => ((hA.eigenvalues k * hA.eigenvalues k : ℝ) : ℂ)) =
        ((4 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have h2 := congrArg (fun M => Uᴴ * M * U) h1
      unfold hermFunGen at h2
      change Uᴴ * (U * Matrix.diagonal _ * Uᴴ) * U = _ at h2
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul] at h2
      exact h2
    have hi := congrFun (congrFun hD i) i
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hi
    have hre : hA.eigenvalues i * hA.eigenvalues i = (1 / 4 : ℝ) := by
      have := congrArg Complex.re hi; simpa using this
    have hfac : (hA.eigenvalues i - 1 / 2) * (hA.eigenvalues i + 1 / 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h <;> [left; right] <;> linarith
  have hcos : hermFunGen hA (fun x => Real.cos (θ * x)) =
      ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h1_fg : (1 : Matrix (Fin 2) (Fin 2) ℂ) = hermFunGen hA (fun _ => 1) := by
      unfold hermFunGen
      have hd : Matrix.diagonal (fun _ : Fin 2 => ((1 : ℝ) : ℂ)) = 1 := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [hd, Matrix.mul_one]; exact (Unitary.coe_mul_star_self hA.eigenvectorUnitary).symm
    rw [h1_fg]; unfold hermFunGen
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j; simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with hij
    · rcases heig i with h | h <;> rw [h]
      · rw [show θ * (1 / 2) = θ / 2 by ring]; simp
      · rw [show θ * -(1 / 2) = -(θ / 2) by ring, Real.cos_neg]; simp
    · simp
  have hsin : hermFunGen hA (fun x => Real.sin (θ * x)) =
      (((Real.sin (θ / 2) : ℝ) : ℂ) * 2) • spinHalfComp β := by
    conv_rhs => rw [← hermFunGen_id hA]
    unfold hermFunGen
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j; simp only [Matrix.diagonal_apply, Matrix.smul_apply, id, smul_eq_mul]
    split_ifs with hij
    · rcases heig i with h | h <;> rw [h]
      · rw [show θ * (1 / 2) = θ / 2 by ring]; push_cast; ring
      · rw [show θ * -(1 / 2) = -(θ / 2) by ring, Real.sin_neg]; push_cast; ring
    · simp
  unfold hermExpI
  rw [hcos, hsin, smul_smul]; congr 2; ring

private lemma hermExpI_spin1Comp_general (β : Fin 3) (θ : ℝ) :
    hermExpI (spin1Comp_isHermitian β) θ =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) +
      (((Real.cos θ - 1 : ℝ)) : ℂ) • (spin1Comp β * spin1Comp β) +
      (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • spin1Comp β := by
  have hsqrt2_cube : (((Real.sqrt 2 : ℝ) : ℂ) ^ 3)⁻¹ * 2 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sqrt2_sq_C]; field_simp [hne]
  have hcube : spin1Comp β * spin1Comp β * spin1Comp β = spin1Comp β := by
    fin_cases β <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [spin1Comp, spin1X, spin1Y, spin1Z, Matrix.mul_apply, Fin.sum_univ_three] <;>
        ring_nf <;> simp [sqrt2_sq_C, hsqrt2_cube, Complex.I_sq, mul_assoc])
  set hA := spin1Comp_isHermitian β
  have heig : ∀ i : Fin 3, hA.eigenvalues i = 0 ∨ hA.eigenvalues i = 1 ∨ hA.eigenvalues i = -1 := fun i => by
    have h1 : hermFunGen hA (fun x => x * x * x) = hermFunGen hA id := by
      have hid : (fun x : ℝ => x) = id := rfl
      rw [← hermFunGen_mul, ← hermFunGen_mul, hid, hermFunGen_id, hcube]
    set U : Matrix (Fin 3) (Fin 3) ℂ := hA.eigenvectorUnitary.1
    have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hD : Matrix.diagonal (fun k : Fin 3 => ((hA.eigenvalues k * hA.eigenvalues k * hA.eigenvalues k : ℝ) : ℂ)) =
        Matrix.diagonal (fun k : Fin 3 => ((hA.eigenvalues k : ℝ) : ℂ)) := by
      have h2 := congrArg (fun M => Uᴴ * M * U) h1
      unfold hermFunGen at h2
      change Uᴴ * (U * Matrix.diagonal _ * Uᴴ) * U = Uᴴ * (U * Matrix.diagonal _ * Uᴴ) * U at h2
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul, Matrix.mul_one] at h2
      exact h2
    have hi : hA.eigenvalues i * hA.eigenvalues i * hA.eigenvalues i = hA.eigenvalues i :=
      Complex.ofReal_inj.mp (by simpa [Matrix.diagonal_apply] using congrFun (congrFun hD i) i)
    have hfac : hA.eigenvalues i * ((hA.eigenvalues i - 1) * (hA.eigenvalues i + 1)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | hpm
    · exact Or.inl h0
    · rcases mul_eq_zero.mp hpm with h1' | hm1
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  have hcos : hermFunGen hA (fun x => Real.cos (θ * x)) =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) + (((Real.cos θ - 1 : ℝ)) : ℂ) • (spin1Comp β * spin1Comp β) := by
    have h1_fg : (1 : Matrix (Fin 3) (Fin 3) ℂ) = hermFunGen hA (fun _ => 1) := by
      unfold hermFunGen
      have hd : Matrix.diagonal (fun _ : Fin 3 => ((1 : ℝ) : ℂ)) = 1 := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [hd, Matrix.mul_one]; exact (Unitary.coe_mul_star_self hA.eigenvectorUnitary).symm
    have hsq_fg : spin1Comp β * spin1Comp β = hermFunGen hA (fun x => x * x) := by
      have hid : (fun x : ℝ => x) = id := rfl
      rw [← hermFunGen_mul, hid, hermFunGen_id]
    rw [h1_fg, hsq_fg]; unfold hermFunGen
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j
    simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with hij
    · rcases heig i with h | h | h <;> rw [h]
      · simp
      · simp [Complex.ofReal_sub]
      · simp [Real.cos_neg, Complex.ofReal_sub]
    · simp
  have hsin : hermFunGen hA (fun x => Real.sin (θ * x)) = ((Real.sin θ : ℝ) : ℂ) • spin1Comp β := by
    conv_rhs => rw [← hermFunGen_id hA]
    unfold hermFunGen
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j; simp only [Matrix.diagonal_apply, Matrix.smul_apply, id, smul_eq_mul]
    split_ifs with hij
    · rcases heig i with h | h | h <;> rw [h]
      · simp
      · simp
      · simp [Real.sin_neg]
    · simp
  unfold hermExpI
  rw [hcos, hsin, smul_smul]

private lemma hermExpI_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (θ : ℝ) :
    hermExpI hA θ * (hermExpI hA θ)ᴴ = 1 ∧ (hermExpI hA θ)ᴴ * hermExpI hA θ = 1 := by
  set U : Matrix ι ι ℂ := hA.eigenvectorUnitary.1
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  let d : ι → ℂ := fun i => ((Real.cos (θ * hA.eigenvalues i) : ℝ) : ℂ) +
    Complex.I * ((Real.sin (θ * hA.eigenvalues i) : ℝ) : ℂ)
  have hE : hermExpI hA θ = U * Matrix.diagonal d * Uᴴ := by
    unfold hermExpI hermFunGen
    change U * Matrix.diagonal _ * Uᴴ + Complex.I • (U * Matrix.diagonal _ * Uᴴ) = _
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, d, smul_eq_mul]
    split_ifs <;> simp
  have hEH : (hermExpI hA θ)ᴴ = U * Matrix.diagonal (fun i => star (d i)) * Uᴴ := by
    rw [hE, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hd_mul : ∀ i, d i * star (d i) = 1 ∧ star (d i) * d i = 1 := fun i => by
    have hc : d i * star (d i) = ((Real.cos (θ * hA.eigenvalues i) ^ 2 + Real.sin (θ * hA.eigenvalues i) ^ 2 : ℝ) : ℂ) := by
      dsimp only [d]; simp only [map_add, map_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring_nf; simp [Complex.I_sq]
    rw [Real.cos_sq_add_sin_sq, Complex.ofReal_one] at hc
    exact ⟨hc, by rw [mul_comm]; exact hc⟩
  constructor
  · rw [hEH, hE]
    calc U * Matrix.diagonal d * Uᴴ * (U * Matrix.diagonal (fun i => star (d i)) * Uᴴ)
        = U * (Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal (fun i => star (d i))) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal (fun i => star (d i))) * Uᴴ := by rw [hU2, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]; ext i j
            simp only [Matrix.diagonal_apply, Matrix.one_apply, (hd_mul i).1]
      _ = 1 := by rw [Matrix.mul_one, hU1]
  · rw [hEH, hE]
    calc U * Matrix.diagonal (fun i => star (d i)) * Uᴴ * (U * Matrix.diagonal d * Uᴴ)
        = U * (Matrix.diagonal (fun i => star (d i)) * (Uᴴ * U) * Matrix.diagonal d) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => star (d i)) * Matrix.diagonal d) * Uᴴ := by rw [hU2, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]; ext i j
            simp only [Matrix.diagonal_apply, Matrix.one_apply, (hd_mul i).2]
      _ = 1 := by rw [Matrix.mul_one, hU1]

private noncomputable def rotHalfMat : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => (((Real.sqrt 2 : ℝ) : ℂ) / 2) • !![(1 : ℂ), -1; 1, 1]
  | ⟨1, _⟩ => (((Real.sqrt 2 : ℝ) : ℂ) / 2) • !![(1 : ℂ), Complex.I; Complex.I, 1]
  | ⟨2, _⟩ => 1

private lemma rotHalfAxis_eq_mat (α : Fin 3) :
    hermExpI (spinHalfComp_isHermitian (rotAxisOf α)) (rotAngleOf α) = rotHalfMat α := by
  rw [hermExpI_spinHalfComp_general (rotAxisOf α) (rotAngleOf α)]
  have hpi4_c : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hpi4_s : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  fin_cases α
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotAxisOf, rotAngleOf, rotHalfMat, spinHalfComp, spinHalfY,
        show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg, hpi4_c, hpi4_s] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotAxisOf, rotAngleOf, rotHalfMat, spinHalfComp, spinHalfX,
        show (Real.pi / 2) / 2 = Real.pi / 4 by ring, hpi4_c, hpi4_s] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotAxisOf, rotAngleOf, rotHalfMat, spinHalfComp, spinHalfZ]

private lemma rotHalfAxis_conj_spinHalf (α β : Fin 3) :
    let R := hermExpI (spinHalfComp_isHermitian (rotAxisOf α)) (rotAngleOf α)
    R * spinHalfComp β * Rᴴ =
      ∑ γ : Fin 3, ((axisRotToZ α γ β : ℝ) : ℂ) • spinHalfComp γ := by
  dsimp only; rw [rotHalfAxis_eq_mat α]
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]; ring
  fin_cases α
  · fin_cases β <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotHalfMat, axisRotToZ, spinHalfComp, spinHalfX, spinHalfY, spinHalfZ,
          Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;>
        ring_nf <;> simp only [hsq2] <;> ring)
  · fin_cases β <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotHalfMat, axisRotToZ, spinHalfComp, spinHalfX, spinHalfY, spinHalfZ,
          Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;>
        ring_nf <;> simp only [hsq2, Complex.I_sq, hI3] <;> ring)
  · fin_cases β <;> simp [rotHalfMat, axisRotToZ, Matrix.one_apply]

private lemma rotHalfAxis_conj_pauli1_three (α : Fin 3) :
    let R := hermExpI (spinHalfComp_isHermitian (rotAxisOf α)) (rotAngleOf α)
    R * pauli1 3 * Rᴴ = pauli1 ⟨α.val + 1, by omega⟩ := by
  intro R
  have h1 := rotHalfAxis_conj_spinHalf α 2
  have hp3 : pauli1 3 = (2 : ℂ) • spinHalfComp 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1, spinHalfComp, spinHalfZ]
  rw [hp3, Matrix.mul_smul, Matrix.smul_mul, h1]
  fin_cases α <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [axisRotToZ, Fin.sum_univ_three, spinHalfComp, spinHalfX, spinHalfY, spinHalfZ, pauli1] <;> ring)

private noncomputable def rotOneMat : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ
  | ⟨0, _⟩ =>
      Matrix.of ![![(1 / 2 : ℂ), -((Real.sqrt 2 : ℝ) : ℂ)⁻¹, (1 / 2 : ℂ)],
                  ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, 0, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹],
                  ![(1 / 2 : ℂ), ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, (1 / 2 : ℂ)]]
  | ⟨1, _⟩ =>
      Matrix.of ![![(1 / 2 : ℂ), Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -(1 / 2 : ℂ)],
                  ![Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, 0, Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹],
                  ![-(1 / 2 : ℂ), Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, (1 / 2 : ℂ)]]
  | ⟨2, _⟩ => 1

private lemma rotOneAxis_eq_mat (α : Fin 3) :
    hermExpI (spin1Comp_isHermitian (rotAxisOf α)) (rotAngleOf α) = rotOneMat α := by
  rw [hermExpI_spin1Comp_general (rotAxisOf α) (rotAngleOf α)]
  have hinv_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  fin_cases α
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotAxisOf, rotAngleOf, rotOneMat, spin1Comp, spin1Y,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two] <;>
      ring_nf <;> simp [hinv_sq, Complex.I_sq] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotAxisOf, rotAngleOf, rotOneMat, spin1Comp, spin1X,
        Real.cos_pi_div_two, Real.sin_pi_div_two] <;>
      ring_nf <;> simp [hinv_sq] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotAxisOf, rotAngleOf, rotOneMat, spin1Comp, spin1Z]

private lemma rotOneAxis_conj_spin1 (α β : Fin 3) :
    let R := hermExpI (spin1Comp_isHermitian (rotAxisOf α)) (rotAngleOf α)
    R * spin1Comp β * Rᴴ =
      ∑ γ : Fin 3, ((axisRotToZ α γ β : ℝ) : ℂ) • spin1Comp γ := by
  dsimp only; rw [rotOneAxis_eq_mat α]
  have hinv_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hinv_cube : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 3 = (2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [pow_succ', hinv_sq, mul_comm]
  fin_cases α
  · fin_cases β <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotOneMat, axisRotToZ, spin1Comp, spin1X, spin1Y, spin1Z,
          Fin.sum_univ_three, Matrix.mul_apply, map_ofNat] <;>
        ring_nf <;> simp only [hinv_sq, hinv_cube] <;> ring)
  · fin_cases β <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotOneMat, axisRotToZ, spin1Comp, spin1X, spin1Y, spin1Z,
          Fin.sum_univ_three, Matrix.mul_apply, map_ofNat] <;>
        ring_nf <;> simp only [hinv_sq, hinv_cube, Complex.I_sq] <;> ring)
  · fin_cases β <;> simp [rotOneMat, axisRotToZ, Matrix.one_apply]

private lemma rotCellAxis_eq_kron (α : Fin 3) :
    hermExpI (cellSpinComp_isHermitian (rotAxisOf α)) (rotAngleOf α) =
      hermExpI (spinHalfComp_isHermitian (rotAxisOf α)) (rotAngleOf α) ⊗ₖ
        (hermExpI (spin1Comp_isHermitian (rotAxisOf α)) (rotAngleOf α) ⊗ₖ
          hermExpI (spinHalfComp_isHermitian (rotAxisOf α)) (rotAngleOf α)) := by
  have hsplit : cellSpinComp (rotAxisOf α) =
      kronSum (spinHalfComp (rotAxisOf α)) (kronSum (spin1Comp (rotAxisOf α)) (spinHalfComp (rotAxisOf α))) := by
    rw [cellSpinComp_eq_kron (rotAxisOf α)]; unfold kronSum
    rw [Matrix.kronecker_add, Matrix.one_kronecker_one, add_assoc]
  rw [hermExpI_congr (cellSpinComp_isHermitian (rotAxisOf α))
      (kronSum_isHermitian (spinHalfComp_isHermitian (rotAxisOf α))
        (kronSum_isHermitian (spin1Comp_isHermitian (rotAxisOf α)) (spinHalfComp_isHermitian (rotAxisOf α))))
      hsplit (rotAngleOf α),
    hermExpI_kronSum (spinHalfComp_isHermitian (rotAxisOf α))
      (kronSum_isHermitian (spin1Comp_isHermitian (rotAxisOf α)) (spinHalfComp_isHermitian (rotAxisOf α)))
      (rotAngleOf α),
    hermExpI_kronSum (spin1Comp_isHermitian (rotAxisOf α)) (spinHalfComp_isHermitian (rotAxisOf α)) (rotAngleOf α)]

private lemma rotCellAxis_conj_cellHam_and_tips (α : Fin 3) :
    let R := hermExpI (cellSpinComp_isHermitian (rotAxisOf α)) (rotAngleOf α)
    R * cellHam * Rᴴ = cellHam ∧
    (∀ β : Fin 3, R * leftTipOp β * Rᴴ = ∑ γ : Fin 3, ((axisRotToZ α γ β : ℝ) : ℂ) • leftTipOp γ) ∧
    (∀ β : Fin 3, R * rightTipOp β * Rᴴ = ∑ γ : Fin 3, ((axisRotToZ α γ β : ℝ) : ℂ) • rightTipOp γ) := by
  intro R
  set Rh := hermExpI (spinHalfComp_isHermitian (rotAxisOf α)) (rotAngleOf α)
  set Ro := hermExpI (spin1Comp_isHermitian (rotAxisOf α)) (rotAngleOf α)
  have hRh1 : Rh * Rhᴴ = 1 := (hermExpI_unitary _ _).1
  have hRo1 : Ro * Roᴴ = 1 := (hermExpI_unitary _ _).1
  have hR_kr : R = Rh ⊗ₖ (Ro ⊗ₖ Rh) := rotCellAxis_eq_kron α
  have hkron : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ),
      R * (A ⊗ₖ (B ⊗ₖ C)) * Rᴴ = (Rh * A * Rhᴴ) ⊗ₖ ((Ro * B * Roᴴ) ⊗ₖ (Rh * C * Rhᴴ)) := fun A B C => by
    rw [hR_kr, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have horth : ∀ γ₁ γ₂ : Fin 3, ∑ β : Fin 3, axisRotToZ α γ₁ β * axisRotToZ α γ₂ β = if γ₁ = γ₂ then 1 else 0 := fun γ₁ γ₂ => by
    have h := congrFun (congrFun (axisRotToZ_so3 α).1 γ₁) γ₂
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  refine ⟨?_, ?_, ?_⟩
  · have hcell_eq : cellHam =
        (∑ β : Fin 3, spinHalfComp β ⊗ₖ (spin1Comp β ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) +
        (∑ β : Fin 3, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (spin1Comp β ⊗ₖ spinHalfComp β)) := by
      unfold cellHam; simp only [Fin.sum_univ_three, spinHalfComp, spin1Comp]
    rw [hcell_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · have hterm : ∀ β : Fin 3,
          R * (spinHalfComp β ⊗ₖ (spin1Comp β ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) * Rᴴ =
          ∑ γ₁ : Fin 3, ∑ γ₂ : Fin 3,
            (((axisRotToZ α γ₁ β * axisRotToZ α γ₂ β : ℝ)) : ℂ) •
              (spinHalfComp γ₁ ⊗ₖ (spin1Comp γ₂ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) := fun β => by
        rw [hkron, Matrix.mul_one, hRh1, rotHalfAxis_conj_spinHalf α β, rotOneAxis_conj_spin1 α β]
        ext ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun γ₁ _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ₂ _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ₁ _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ γ₂ : Fin 3,
          ∑ β : Fin 3, (((axisRotToZ α γ₁ β * axisRotToZ α γ₂ β : ℝ)) : ℂ) •
            (spinHalfComp γ₁ ⊗ₖ (spin1Comp γ₂ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) =
          (if γ₁ = γ₂ then (1 : ℂ) else 0) •
            (spinHalfComp γ₁ ⊗ₖ (spin1Comp γ₂ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) := fun γ₂ => by
        rw [← Finset.sum_smul, ← Complex.ofReal_sum, horth γ₁ γ₂]; split_ifs <;> simp
      simp_rw [hinner]
      rw [Finset.sum_eq_single γ₁]
      · simp
      · intro γ₂ _ hne; simp [Ne.symm hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · have hterm : ∀ β : Fin 3,
          R * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (spin1Comp β ⊗ₖ spinHalfComp β)) * Rᴴ =
          ∑ γ₁ : Fin 3, ∑ γ₂ : Fin 3,
            (((axisRotToZ α γ₁ β * axisRotToZ α γ₂ β : ℝ)) : ℂ) •
              ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (spin1Comp γ₁ ⊗ₖ spinHalfComp γ₂)) := fun β => by
        rw [hkron, Matrix.mul_one, hRh1, rotOneAxis_conj_spin1 α β, rotHalfAxis_conj_spinHalf α β]
        ext ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ₂ _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ₁ _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ γ₂ : Fin 3,
          ∑ β : Fin 3, (((axisRotToZ α γ₁ β * axisRotToZ α γ₂ β : ℝ)) : ℂ) •
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (spin1Comp γ₁ ⊗ₖ spinHalfComp γ₂)) =
          (if γ₁ = γ₂ then (1 : ℂ) else 0) •
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (spin1Comp γ₁ ⊗ₖ spinHalfComp γ₂)) := fun γ₂ => by
        rw [← Finset.sum_smul, ← Complex.ofReal_sum, horth γ₁ γ₂]; split_ifs <;> simp
      simp_rw [hinner]
      rw [Finset.sum_eq_single γ₁]
      · simp
      · intro γ₂ _ hne; simp [Ne.symm hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro β
    unfold leftTipOp
    rw [hkron, Matrix.mul_one, Matrix.mul_one, hRo1, hRh1, rotHalfAxis_conj_spinHalf α β]
    ext ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ => by ring
  · intro β
    unfold rightTipOp
    rw [hkron, Matrix.mul_one, Matrix.mul_one, hRh1, hRo1, rotHalfAxis_conj_spinHalf α β]
    ext ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => by ring

private lemma rotStarAxis_conj_props {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℕ) (ha : 1 ≤ a) (α : Fin 3) :
    let R := hermExpI (wireStarTotSpin_isHermitian I a (rotAxisOf α)) (rotAngleOf α)
    R * Rᴴ = 1 ∧ Rᴴ * R = 1 ∧
    R * WireTrotter.starHam I a ha * Rᴴ = WireTrotter.starHam I a ha ∧
    (∀ (r : I) (β : Fin 3), R * starTip I a ha r β * Rᴴ =
      ∑ γ : Fin 3, ((axisRotToZ α γ β : ℝ) : ℂ) • starTip I a ha r γ) ∧
    R * starCenterPauli I a 3 * Rᴴ = starCenterPauli I a ⟨α.val + 1, by omega⟩ := by
  intro R
  have hR_u := hermExpI_unitary (wireStarTotSpin_isHermitian I a (rotAxisOf α)) (rotAngleOf α)
  set Rh := hermExpI (spinHalfComp_isHermitian (rotAxisOf α)) (rotAngleOf α)
  set Rc := hermExpI (cellSpinComp_isHermitian (rotAxisOf α)) (rotAngleOf α)
  have hRh1 : Rh * Rhᴴ = 1 := (hermExpI_unitary _ _).1
  have hRc1 : Rc * Rcᴴ = 1 := (hermExpI_unitary _ _).1
  have hRch_eq : hermExpI (chainSpinComp_isHermitian a (rotAxisOf α)) (rotAngleOf α) =
      chainKron a (fun _ => Rc) := by
    have heq : chainSpinComp a (rotAxisOf α) =
        genPiSum (κ := fun _ : Fin a => CellIdx) (fun _ => cellSpinComp (rotAxisOf α)) := by
      rw [chainSpinComp_eq_sum]; unfold genPiSum
      refine Finset.sum_congr rfl fun i _ => by ext x y; simp [cellOpAt, genPiOpAt]
    have h1 := hermExpI_genPiSum (I := Fin a) (κ := fun _ : Fin a => CellIdx)
      (fun _ => cellSpinComp (rotAxisOf α)) (fun _ => cellSpinComp_isHermitian (rotAxisOf α)) (rotAngleOf α)
    rw [hermExpI_congr (chainSpinComp_isHermitian a (rotAxisOf α))
        (genPiSum_isHermitian (κ := fun _ : Fin a => CellIdx) _ fun _ => cellSpinComp_isHermitian (rotAxisOf α))
        heq (rotAngleOf α), h1]
    ext x y; simp [genPiKron, chainKron, Rc]
  set Rch := chainKron a (fun _ => Rc)
  have hRch1 : Rch * Rchᴴ = 1 := by
    rw [← hRch_eq]; exact (hermExpI_unitary _ _).1
  have hR_eq : R = Rh ⊗ₖ genPiKron (κ := fun _ : I => ChainIdx a) (fun _ => Rch) := by
    dsimp only [R]; unfold wireStarTotSpin
    rw [hermExpI_kronSum (spinHalfComp_isHermitian (rotAxisOf α))
        (genPiSum_isHermitian (κ := fun _ : I => ChainIdx a) _ fun _ => chainSpinComp_isHermitian a (rotAxisOf α)) (rotAngleOf α),
      hermExpI_genPiSum (κ := fun _ : I => ChainIdx a) _ (fun _ => chainSpinComp_isHermitian a (rotAxisOf α)) (rotAngleOf α)]
    simp_rw [hRch_eq]; rfl
  set Rarms := genPiKron (κ := fun _ : I => ChainIdx a) (fun _ => Rch)
  have hRarms1 : Rarms * Rarmsᴴ = 1 := by
    dsimp only [Rarms]
    rw [genPiKron_conjTranspose, genPiKron_mul]
    have h1 : (fun _ : I => Rch * Rchᴴ) = fun _ => 1 := funext fun _ => hRch1
    rw [h1, genPiKron_one]
  have hRc_props := rotCellAxis_conj_cellHam_and_tips α
  have hRch_cellOp : ∀ (i : Fin a) (M : Matrix CellIdx CellIdx ℂ),
      Rch * cellOpAt a i M * Rchᴴ = cellOpAt a i (Rc * M * Rcᴴ) := fun i M => by
    have hch_eq : Rch = genPiKron (κ := fun _ : Fin a => CellIdx) (fun _ => Rc) := by
      ext x y; simp [Rch, chainKron, genPiKron]
    have hc_eq : cellOpAt a i M = genPiOpAt (κ := fun _ : Fin a => CellIdx) i M := by
      ext x y; simp [cellOpAt, genPiOpAt]
    have hc_eq2 : cellOpAt a i (Rc * M * Rcᴴ) = genPiOpAt (κ := fun _ : Fin a => CellIdx) i (Rc * M * Rcᴴ) := by
      ext x y; simp [cellOpAt, genPiOpAt]
    rw [hch_eq, hc_eq, hc_eq2]
    exact genPiKron_conj_genPiOpAt (κ := fun _ : Fin a => CellIdx) (fun _ => Rc) (fun _ => hRc1) i M
  have horth : ∀ γ₁ γ₂ : Fin 3, ∑ β : Fin 3, axisRotToZ α γ₁ β * axisRotToZ α γ₂ β = if γ₁ = γ₂ then 1 else 0 := fun γ₁ γ₂ => by
    have h := congrFun (congrFun (axisRotToZ_so3 α).1 γ₁) γ₂
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hRch_open : Rch * openChainHam a * Rchᴴ = openChainHam a := by
    unfold openChainHam
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by rw [hRch_cellOp, hRc_props.1])
      (Finset.sum_congr rfl fun j _ => ?_)
    unfold chainConnector
    rw [Matrix.mul_sum, Matrix.sum_mul]
    have hRch2 : Rchᴴ * Rch = 1 := by rw [← hRch_eq]; exact (hermExpI_unitary _ _).2
    have hterm : ∀ β : Fin 3,
        Rch * (cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β) * cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β)) * Rchᴴ =
        ∑ γ₁ : Fin 3, ∑ γ₂ : Fin 3, (((axisRotToZ α γ₁ β * axisRotToZ α γ₂ β : ℝ)) : ℂ) •
          (cellOpAt a ⟨j.val, by omega⟩ (rightTipOp γ₁) * cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp γ₂)) := fun β => by
      have hsplit : Rch * (cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β) * cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β)) * Rchᴴ =
          (Rch * cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β) * Rchᴴ) *
          (Rch * cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β) * Rchᴴ) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Rchᴴ Rch, hRch2, Matrix.one_mul]
      rw [hsplit, hRch_cellOp, hRch_cellOp, hRc_props.2.2, hRc_props.2.1]
      have hcs1 : cellOpAt a ⟨j.val, by omega⟩ (∑ γ₁ : Fin 3, ((axisRotToZ α γ₁ β : ℝ) : ℂ) • rightTipOp γ₁) =
          ∑ γ₁ : Fin 3, ((axisRotToZ α γ₁ β : ℝ) : ℂ) • cellOpAt a ⟨j.val, by omega⟩ (rightTipOp γ₁) := by
        ext x y; simp only [cellOpAt, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        split_ifs <;> simp
      have hcs2 : cellOpAt a ⟨j.val + 1, by omega⟩ (∑ γ₂ : Fin 3, ((axisRotToZ α γ₂ β : ℝ) : ℂ) • leftTipOp γ₂) =
          ∑ γ₂ : Fin 3, ((axisRotToZ α γ₂ β : ℝ) : ℂ) • cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp γ₂) := by
        ext x y; simp only [cellOpAt, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        split_ifs <;> simp
      rw [hcs1, hcs2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ₂ _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ₁ _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ γ₂ : Fin 3,
        ∑ β : Fin 3, (((axisRotToZ α γ₁ β * axisRotToZ α γ₂ β : ℝ)) : ℂ) •
          (cellOpAt a ⟨j.val, by omega⟩ (rightTipOp γ₁) * cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp γ₂)) =
        (if γ₁ = γ₂ then (1 : ℂ) else 0) •
          (cellOpAt a ⟨j.val, by omega⟩ (rightTipOp γ₁) * cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp γ₂)) := fun γ₂ => by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, horth γ₁ γ₂]; split_ifs <;> simp
    simp_rw [hinner]
    rw [Finset.sum_eq_single γ₁]
    · simp
    · intro γ₂ _ hne; simp [Ne.symm hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  refine ⟨hR_u.1, hR_u.2, ?_, ?_, ?_⟩
  · unfold WireTrotter.starHam genPiSum
    rw [Matrix.mul_add, Matrix.add_mul, hR_eq, Matrix.conjTranspose_kronecker]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hRh1]
      congr 1
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [genPiKron_conj_genPiOpAt (κ := fun _ : I => ChainIdx a) (fun _ => Rch) (fun _ => hRch1) r, hRch_open]
    · rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      have hterm : ∀ β : Fin 3,
          (Rh ⊗ₖ Rarms) * (spinHalfComp β ⊗ₖ genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a ⟨0, ha⟩ (leftTipOp β))) *
            (Rhᴴ ⊗ₖ Rarmsᴴ) =
          ∑ γ₁ : Fin 3, ∑ γ₂ : Fin 3, (((axisRotToZ α γ₁ β * axisRotToZ α γ₂ β : ℝ)) : ℂ) •
            (spinHalfComp γ₁ ⊗ₖ genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a ⟨0, ha⟩ (leftTipOp γ₂))) := fun β => by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          rotHalfAxis_conj_spinHalf α β,
          genPiKron_conj_genPiOpAt (κ := fun _ : I => ChainIdx a) (fun _ => Rch) (fun _ => hRch1) r,
          hRch_cellOp, hRc_props.2.1]
        have hcs : genPiOpAt (κ := fun _ : I => ChainIdx a) r
              (cellOpAt a ⟨0, ha⟩ (∑ γ₂ : Fin 3, ((axisRotToZ α γ₂ β : ℝ) : ℂ) • leftTipOp γ₂)) =
            ∑ γ₂ : Fin 3, ((axisRotToZ α γ₂ β : ℝ) : ℂ) •
              genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a ⟨0, ha⟩ (leftTipOp γ₂)) := by
          ext x y; simp only [genPiOpAt, cellOpAt, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          split_ifs <;> simp
        rw [hcs]
        ext ⟨q1, g1⟩ ⟨q2, g2⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun γ₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ₂ _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ₁ _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ γ₂ : Fin 3,
          ∑ β : Fin 3, (((axisRotToZ α γ₁ β * axisRotToZ α γ₂ β : ℝ)) : ℂ) •
            (spinHalfComp γ₁ ⊗ₖ genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a ⟨0, ha⟩ (leftTipOp γ₂))) =
          (if γ₁ = γ₂ then (1 : ℂ) else 0) •
            (spinHalfComp γ₁ ⊗ₖ genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a ⟨0, ha⟩ (leftTipOp γ₂))) := fun γ₂ => by
        rw [← Finset.sum_smul, ← Complex.ofReal_sum, horth γ₁ γ₂]; split_ifs <;> simp
      simp_rw [hinner]
      rw [Finset.sum_eq_single γ₁]
      · simp
      · intro γ₂ _ hne; simp [Ne.symm hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro r β
    unfold starTip
    rw [hR_eq, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, hRh1,
      genPiKron_conj_genPiOpAt (κ := fun _ : I => ChainIdx a) (fun _ => Rch) (fun _ => hRch1) r,
      hRch_cellOp, hRc_props.2.2]
    ext ⟨q1, g1⟩ ⟨q2, g2⟩
    simp only [Matrix.kroneckerMap_apply, genPiOpAt, cellOpAt, Matrix.of_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hq : q1 = q2 <;> by_cases hg : ∀ r' : I, r' ≠ r → g1 r' = g2 r' <;>
      by_cases hi : ∀ i : Fin a, i ≠ ⟨a - 1, by omega⟩ → g1 r i = g2 r i <;>
      simp [hq, hg, hi, Finset.mul_sum, mul_left_comm]
  · unfold starCenterPauli
    rw [hR_eq, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, hRarms1, rotHalfAxis_conj_pauli1_three α]

set_option maxHeartbeats 400000 in
/-- **90° `SO(3)` Axis-Rotation Covariance of `gpVec (starPiece I a ha) (localStarPauli U ...)`**:
    For ANY `SU(2)`-equivariant unitary `U` on `StarIdx I a`, rotating by `axisRotToZ α`
    maps `gpVec` at Pauli `3` (`Z`) onto `gpVec` at Pauli `α + 1` (`X`, `Y`, or `Z`) with exact
    signed history permutation! -/
private lemma gpVec_localStarPauli_axisRot {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℕ) (ha : 1 ≤ a)
    {U : Matrix (WireTrotter.StarIdx I a) (WireTrotter.StarIdx I a) ℂ}
    (hspin : ∀ β : Fin 3, U * wireStarTotSpin I a β = wireStarTotSpin I a β * U)
    (α : Fin 3) (s : ℕ) (t : ℝ) (u : I → HistIdx s) :
    gpVec (starPiece I a ha) (localStarPauli U ⟨α.val + 1, by omega⟩) s t
        (fun r => histAxisRotPerm s α (u r)) =
      (∏ r : I, ((histAxisRotSign s α (u r) : ℝ) : ℂ)) *
        gpVec (starPiece I a ha) (localStarPauli U 3) s t u := by
  classical
  let _ : DecidableEq (I → ChainIdx a) := Fintype.decidablePiFintype
  set R := hermExpI (wireStarTotSpin_isHermitian I a (rotAxisOf α)) (rotAngleOf α)
  obtain ⟨hR1_0, hR2_0, hRH, hRtip, hRP3⟩ := rotStarAxis_conj_props (I := I) a ha α
  have hR1 : R * Rᴴ = 1 := hR1_0
  have hR2 : Rᴴ * R = 1 := hR2_0
  have hRU : R * U = U * R := (hermExpI_commute (wireStarTotSpin_isHermitian I a (rotAxisOf α))
    (rotAngleOf α) (hspin (rotAxisOf α))).symm
  have hRHU : Rᴴ * U = U * Rᴴ := by
    calc Rᴴ * U = Rᴴ * (U * (R * Rᴴ)) := by rw [hR1, Matrix.mul_one]
      _ = Rᴴ * (U * R) * Rᴴ := by simp only [Matrix.mul_assoc]
      _ = Rᴴ * (R * U) * Rᴴ := by rw [← hRU]
      _ = (Rᴴ * R) * U * Rᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Rᴴ := by rw [hR2, Matrix.one_mul]
  have hRUH : R * Uᴴ = Uᴴ * R := by
    have h3 := congrArg Matrix.conjTranspose hRHU
    simpa [conjTranspose_mul, conjTranspose_conjTranspose] using h3.symm
  have hRX : R * localStarPauli U 3 * Rᴴ = localStarPauli U ⟨α.val + 1, by omega⟩ := by
    unfold localStarPauli
    calc R * (Uᴴ * starCenterPauli I a 3 * U) * Rᴴ
        = (R * Uᴴ) * starCenterPauli I a 3 * (U * Rᴴ) := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ * R) * starCenterPauli I a 3 * (Rᴴ * U) := by rw [hRUH, ← hRHU]
      _ = Uᴴ * (R * starCenterPauli I a 3 * Rᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * starCenterPauli I a ⟨α.val + 1, by omega⟩ * U := by rw [hRP3]
  set A := starPiece I a ha
  set τ := t / (s : ℝ)
  have hRE : R * hermExp A.toTimeRevPiece.hH τ * Rᴴ = hermExp A.toTimeRevPiece.hH τ := by
    have hcomm : R * A.toTimeRevPiece.H = A.toTimeRevPiece.H * R := by
      calc R * A.toTimeRevPiece.H = R * A.toTimeRevPiece.H * (Rᴴ * R) := by rw [hR2, Matrix.mul_one]
        _ = (R * A.toTimeRevPiece.H * Rᴴ) * R := by simp only [Matrix.mul_assoc]
        _ = A.toTimeRevPiece.H * R := by rw [show A.toTimeRevPiece.H = WireTrotter.starHam I a ha from rfl, hRH]
    have hc : R * hermExp A.toTimeRevPiece.hH τ = hermExp A.toTimeRevPiece.hH τ * R := by
      unfold hermExp; exact hermFunGen_commute A.toTimeRevPiece.hH _ hcomm
    rw [hc, Matrix.mul_assoc, hR1, Matrix.mul_one]
  have hRtipA : ∀ (k : Fin (Fintype.card I)) (b : Fin 4),
      R * tipAOp A.toTimeRevPiece τ k b * Rᴴ =
        ((axisRotSign α b : ℝ) : ℂ) • tipAOp A.toTimeRevPiece τ k (axisRotPerm α b) := fun k b => by
    have htip_k : ∀ β : Fin 3, R * A.toTimeRevPiece.tip k β * Rᴴ =
        ∑ γ : Fin 3, ((axisRotToZ α γ β : ℝ) : ℂ) • A.toTimeRevPiece.tip k γ := fun β => hRtip (gpOrd I k) β
    fin_cases α <;> fin_cases b
    · simp [tipAOp, axisRotPerm, axisRotSign, hR1]
    · simp only [tipAOp, axisRotPerm, axisRotSign, Matrix.mul_smul, Matrix.smul_mul, htip_k,
        Fin.sum_univ_three, axisRotToZ]
      simp [smul_smul]
    · simp only [tipAOp, axisRotPerm, axisRotSign, Matrix.mul_smul, Matrix.smul_mul, htip_k,
        Fin.sum_univ_three, axisRotToZ]
      simp
    · simp only [tipAOp, axisRotPerm, axisRotSign, Matrix.mul_smul, Matrix.smul_mul, htip_k,
        Fin.sum_univ_three, axisRotToZ]
      simp
    · simp [tipAOp, axisRotPerm, axisRotSign, hR1]
    · simp only [tipAOp, axisRotPerm, axisRotSign, Matrix.mul_smul, Matrix.smul_mul, htip_k,
        Fin.sum_univ_three, axisRotToZ]
      simp
    · simp only [tipAOp, axisRotPerm, axisRotSign, Matrix.mul_smul, Matrix.smul_mul, htip_k,
        Fin.sum_univ_three, axisRotToZ]
      simp [smul_smul]
    · simp only [tipAOp, axisRotPerm, axisRotSign, Matrix.mul_smul, Matrix.smul_mul, htip_k,
        Fin.sum_univ_three, axisRotToZ]
      simp
    · simp [tipAOp, axisRotPerm, axisRotSign, hR1]
    · simp only [tipAOp, axisRotPerm, axisRotSign, Matrix.mul_smul, Matrix.smul_mul, htip_k,
        Fin.sum_univ_three, axisRotToZ]
      simp
    · simp only [tipAOp, axisRotPerm, axisRotSign, Matrix.mul_smul, Matrix.smul_mul, htip_k,
        Fin.sum_univ_three, axisRotToZ]
      simp
    · simp only [tipAOp, axisRotPerm, axisRotSign, Matrix.mul_smul, Matrix.smul_mul, htip_k,
        Fin.sum_univ_three, axisRotToZ]
      simp
  have hfinProd_smul : ∀ {m : ℕ} (c : Fin m → ℂ) (F : Fin m → Matrix (WireTrotter.StarIdx I a) (WireTrotter.StarIdx I a) ℂ),
      finProd (fun i => c i • F i) = (∏ i : Fin m, c i) • finProd F := by
    intro m c F; induction m with
    | zero => simp [finProd_zero]
    | succ m ih =>
      rw [finProd_succ, finProd_succ, Fin.prod_univ_succ, ih (fun i => c i.succ) (fun i => F i.succ),
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hRprop : R * gpProp A s t u * Rᴴ =
      (∏ r : I, ((histAxisRotSign s α (u r) : ℝ) : ℂ)) •
        gpProp A s t (fun r => histAxisRotPerm s α (u r)) := by
    unfold gpProp pieceProp
    rw [finProd_conj R Rᴴ hR1 hR2]
    have hstep : ∀ ℓ : Fin s,
        R * (hermExp A.toTimeRevPiece.hH τ *
          finProd (fun k : Fin (Fintype.card I) => tipAOp A.toTimeRevPiece τ k (u (gpOrd I k) ℓ))) * Rᴴ =
        (∏ k : Fin (Fintype.card I), ((axisRotSign α (u (gpOrd I k) ℓ) : ℝ) : ℂ)) •
          (hermExp A.toTimeRevPiece.hH τ *
            finProd (fun k : Fin (Fintype.card I) =>
              tipAOp A.toTimeRevPiece τ k (histAxisRotPerm s α (u (gpOrd I k)) ℓ))) := fun ℓ => by
      have hsplit : R * (hermExp A.toTimeRevPiece.hH τ *
            finProd (fun k : Fin (Fintype.card I) => tipAOp A.toTimeRevPiece τ k (u (gpOrd I k) ℓ))) * Rᴴ =
          (R * hermExp A.toTimeRevPiece.hH τ * Rᴴ) *
          (R * finProd (fun k : Fin (Fintype.card I) => tipAOp A.toTimeRevPiece τ k (u (gpOrd I k) ℓ)) * Rᴴ) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Rᴴ R, hR2, Matrix.one_mul]
      rw [hsplit, hRE, finProd_conj R Rᴴ hR1 hR2]
      have hcongr : (fun k : Fin (Fintype.card I) => R * tipAOp A.toTimeRevPiece τ k (u (gpOrd I k) ℓ) * Rᴴ) =
          fun k => ((axisRotSign α (u (gpOrd I k) ℓ) : ℝ) : ℂ) •
            tipAOp A.toTimeRevPiece τ k (histAxisRotPerm s α (u (gpOrd I k)) ℓ) :=
        funext fun k => hRtipA k (u (gpOrd I k) ℓ)
      rw [hcongr, hfinProd_smul, Matrix.mul_smul]
    rw [finProd_congr hstep, hfinProd_smul]
    congr 1
    rw [Finset.prod_comm]
    calc ∏ k : Fin (Fintype.card I), ∏ ℓ : Fin s, ((axisRotSign α (u (gpOrd I k) ℓ) : ℝ) : ℂ)
        = ∏ k : Fin (Fintype.card I), ((histAxisRotSign s α (u (gpOrd I k)) : ℝ) : ℂ) :=
            Finset.prod_congr rfl fun k _ => by simp [histAxisRotSign, Complex.ofReal_prod]
      _ = ∏ r : I, ((histAxisRotSign s α (u r) : ℝ) : ℂ) :=
            Fintype.prod_equiv (gpOrd I) _ _ fun _ => rfl
  have htr : gpVec A (localStarPauli U 3) s t u =
      (∏ r : I, ((histAxisRotSign s α (u r) : ℝ) : ℂ)) *
        gpVec A (localStarPauli U ⟨α.val + 1, by omega⟩) s t (fun r => histAxisRotPerm s α (u r)) := by
    unfold gpVec
    set X3 := localStarPauli U 3
    set P0 := gpProp A s t u
    have h1 : (X3 * P0).trace = (R * (X3 * P0) * Rᴴ).trace := by
      rw [Matrix.trace_mul_comm (R * (X3 * P0)) Rᴴ, ← Matrix.mul_assoc Rᴴ R, hR2, Matrix.one_mul]
    have h2 : R * (X3 * P0) * Rᴴ = (R * X3 * Rᴴ) * (R * P0 * Rᴴ) := by
      calc R * (X3 * P0) * Rᴴ
          = R * X3 * (1 * P0) * Rᴴ := by rw [Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = R * X3 * ((Rᴴ * R) * P0) * Rᴴ := by rw [hR2]
        _ = (R * X3 * Rᴴ) * (R * P0 * Rᴴ) := by simp only [Matrix.mul_assoc]
    rw [h1, h2, hRX, hRprop, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hsq_prod : (∏ r : I, ((histAxisRotSign s α (u r) : ℝ) : ℂ)) *
      (∏ r : I, ((histAxisRotSign s α (u r) : ℝ) : ℂ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun r _ => ?_
    rw [← Complex.ofReal_mul, ← sq, histAxisRotSign_sq, Complex.ofReal_one]
  calc gpVec A (localStarPauli U ⟨α.val + 1, by omega⟩) s t (fun r => histAxisRotPerm s α (u r))
      = 1 * gpVec A (localStarPauli U ⟨α.val + 1, by omega⟩) s t (fun r => histAxisRotPerm s α (u r)) := (one_mul _).symm
    _ = ((∏ r : I, ((histAxisRotSign s α (u r) : ℝ) : ℂ)) * (∏ r : I, ((histAxisRotSign s α (u r) : ℝ) : ℂ))) *
          gpVec A (localStarPauli U ⟨α.val + 1, by omega⟩) s t (fun r => histAxisRotPerm s α (u r)) := by rw [hsq_prod]
    _ = (∏ r : I, ((histAxisRotSign s α (u r) : ℝ) : ℂ)) * gpVec A (localStarPauli U 3) s t u := by
          rw [mul_assoc, ← htr]

/-- **Pair-Contraction `SO(3)` Isotropy**: `X ⊗ X`, `Y ⊗ Y`, `Z ⊗ Z` have IDENTICAL `contractPair` values! -/
private lemma contractPair_axisRot_eq {h : BaseTraceHyp} {Iu Iw : Type*}
    [Fintype Iu] [DecidableEq Iu] [Fintype Iw] [DecidableEq Iw]
    (a : ℕ) (ha : 1 ≤ a)
    {Uu : Matrix (WireTrotter.StarIdx Iu a) (WireTrotter.StarIdx Iu a) ℂ}
    {Uw : Matrix (WireTrotter.StarIdx Iw a) (WireTrotter.StarIdx Iw a) ℂ}
    (hspin_u : ∀ β : Fin 3, Uu * wireStarTotSpin Iu a β = wireStarTotSpin Iu a β * Uu)
    (hspin_w : ∀ β : Fin 3, Uw * wireStarTotSpin Iw a β = wireStarTotSpin Iw a β * Uw)
    (pu : Iu) (pw : Iw) (k k_h s : ℕ) (t : ℝ) (α : Fin 3) :
    let w_h := Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ k_h *ᵥ StarJoining.freeVec s)
    NetworkContraction.contractPair
        (gpVec (starPiece Iu a ha) (localStarPauli Uu ⟨α.val + 1, by omega⟩) s t)
        (gpVec (starPiece Iw a ha) (localStarPauli Uw ⟨α.val + 1, by omega⟩) s t)
        pu pw ((normTransferMat h s t) ^ k) (fun _ => w_h) (fun _ => w_h) =
      NetworkContraction.contractPair
        (gpVec (starPiece Iu a ha) (localStarPauli Uu 3) s t)
        (gpVec (starPiece Iw a ha) (localStarPauli Uw 3) s t)
        pu pw ((normTransferMat h s t) ^ k) (fun _ => w_h) (fun _ => w_h) := by
  intro w_h
  unfold NetworkContraction.contractPair
  let eu : (Iu → HistIdx s) ≃ (Iu → HistIdx s) := Equiv.arrowCongr (Equiv.refl Iu) (histAxisRotPerm s α)
  let ew : (Iw → HistIdx s) ≃ (Iw → HistIdx s) := Equiv.arrowCongr (Equiv.refl Iw) (histAxisRotPerm s α)
  rw [← eu.sum_comp]
  refine Finset.sum_congr rfl fun gu _ => ?_
  rw [← ew.sum_comp]
  refine Finset.sum_congr rfl fun gw _ => ?_
  have heu : eu gu = fun r => histAxisRotPerm s α (gu r) := rfl
  have hew : ew gw = fun r => histAxisRotPerm s α (gw r) := rfl
  rw [heu, hew, gpVec_localStarPauli_axisRot a ha hspin_u α s t gu,
    gpVec_localStarPauli_axisRot a ha hspin_w α s t gw,
    normTransferMat_pow_axisRot h s k t α (gu pu) (gw pw)]
  have hpu : (∏ r ∈ Finset.univ.erase pu, ((w_h (histAxisRotPerm s α (gu r)) : ℝ) : ℂ)) =
      (∏ r ∈ Finset.univ.erase pu, ((histAxisRotSign s α (gu r) : ℝ) : ℂ)) *
        ∏ r ∈ Finset.univ.erase pu, ((w_h (gu r) : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => by
      dsimp only [w_h]; rw [freeEnd_pow_axisRot, Complex.ofReal_mul]
  have hpw : (∏ r ∈ Finset.univ.erase pw, ((w_h (histAxisRotPerm s α (gw r)) : ℝ) : ℂ)) =
      (∏ r ∈ Finset.univ.erase pw, ((histAxisRotSign s α (gw r) : ℝ) : ℂ)) *
        ∏ r ∈ Finset.univ.erase pw, ((w_h (gw r) : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => by
      dsimp only [w_h]; rw [freeEnd_pow_axisRot, Complex.ofReal_mul]
  rw [hpu, hpw]
  have hsu : (∏ r : Iu, ((histAxisRotSign s α (gu r) : ℝ) : ℂ)) *
      (((histAxisRotSign s α (gu pu) : ℝ) : ℂ) *
        ∏ r ∈ Finset.univ.erase pu, ((histAxisRotSign s α (gu r) : ℝ) : ℂ)) = 1 := by
    rw [Finset.mul_prod_erase Finset.univ (fun r => ((histAxisRotSign s α (gu r) : ℝ) : ℂ)) (Finset.mem_univ pu),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun r _ => by
      rw [← Complex.ofReal_mul, ← sq, histAxisRotSign_sq, Complex.ofReal_one]
  have hsw : (∏ r : Iw, ((histAxisRotSign s α (gw r) : ℝ) : ℂ)) *
      (((histAxisRotSign s α (gw pw) : ℝ) : ℂ) *
        ∏ r ∈ Finset.univ.erase pw, ((histAxisRotSign s α (gw r) : ℝ) : ℂ)) = 1 := by
    rw [Finset.mul_prod_erase Finset.univ (fun r => ((histAxisRotSign s α (gw r) : ℝ) : ℂ)) (Finset.mem_univ pw),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun r _ => by
      rw [← Complex.ofReal_mul, ← sq, histAxisRotSign_sq, Complex.ofReal_one]
  simp only [Complex.ofReal_mul]
  set cu := ∏ r : Iu, ((histAxisRotSign s α (gu r) : ℝ) : ℂ)
  set cw := ∏ r : Iw, ((histAxisRotSign s α (gw r) : ℝ) : ℂ)
  set su := ((histAxisRotSign s α (gu pu) : ℝ) : ℂ)
  set sw := ((histAxisRotSign s α (gw pw) : ℝ) : ℂ)
  set eru := ∏ r ∈ Finset.univ.erase pu, ((histAxisRotSign s α (gu r) : ℝ) : ℂ)
  set erw := ∏ r ∈ Finset.univ.erase pw, ((histAxisRotSign s α (gw r) : ℝ) : ℂ)
  calc (cu * gpVec (starPiece Iu a ha) (localStarPauli Uu 3) s t gu) *
        (cw * gpVec (starPiece Iw a ha) (localStarPauli Uw 3) s t gw) *
        (su * sw * ((((normTransferMat h s t) ^ k) (gu pu) (gw pw) : ℝ) : ℂ)) *
        (eru * ∏ p ∈ Finset.univ.erase pu, ((w_h (gu p) : ℝ) : ℂ)) *
        (erw * ∏ p ∈ Finset.univ.erase pw, ((w_h (gw p) : ℝ) : ℂ))
      = (cu * (su * eru)) * (cw * (sw * erw)) *
        (gpVec (starPiece Iu a ha) (localStarPauli Uu 3) s t gu *
         gpVec (starPiece Iw a ha) (localStarPauli Uw 3) s t gw *
         ((((normTransferMat h s t) ^ k) (gu pu) (gw pw) : ℝ) : ℂ) *
         (∏ p ∈ Finset.univ.erase pu, ((w_h (gu p) : ℝ) : ℂ)) *
         (∏ p ∈ Finset.univ.erase pw, ((w_h (gw p) : ℝ) : ℂ))) := by ring
    _ = _ := by rw [hsu, hsw, one_mul, one_mul]

/-- **Pair-Contraction Half-Turn Selection Rule**: whenever `γ₁ ≠ γ₂`, `contractPair` vanishes IDENTICALLY! -/
private lemma contractPair_offDiag_zero {h : BaseTraceHyp} {Iu Iw : Type*}
    [Fintype Iu] [DecidableEq Iu] [Fintype Iw] [DecidableEq Iw]
    (a : ℕ) (ha : 1 ≤ a)
    {Uu : Matrix (WireTrotter.StarIdx Iu a) (WireTrotter.StarIdx Iu a) ℂ}
    {Uw : Matrix (WireTrotter.StarIdx Iw a) (WireTrotter.StarIdx Iw a) ℂ}
    (hspin_u : ∀ β : Fin 3, Uu * wireStarTotSpin Iu a β = wireStarTotSpin Iu a β * Uu)
    (hspin_w : ∀ β : Fin 3, Uw * wireStarTotSpin Iw a β = wireStarTotSpin Iw a β * Uw)
    (pu : Iu) (pw : Iw) (k k_h s : ℕ) (t : ℝ) {γ₁ γ₂ : Fin 4} (hne : γ₁ ≠ γ₂) :
    let w_h := Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ k_h *ᵥ StarJoining.freeVec s)
    NetworkContraction.contractPair
        (gpVec (starPiece Iu a ha) (localStarPauli Uu γ₁) s t)
        (gpVec (starPiece Iw a ha) (localStarPauli Uw γ₂) s t)
        pu pw ((normTransferMat h s t) ^ k) (fun _ => w_h) (fun _ => w_h) = 0 := by
  intro w_h
  have hex : ∃ α : Fin 3, axisHalfTurnLabelSign α γ₁ * axisHalfTurnLabelSign α γ₂ = -1 := by
    fin_cases γ₁ <;> fin_cases γ₂
    · exact absurd rfl hne
    · exact ⟨1, by norm_num [axisHalfTurnLabelSign]⟩
    · exact ⟨0, by norm_num [axisHalfTurnLabelSign]⟩
    · exact ⟨0, by norm_num [axisHalfTurnLabelSign]⟩
    · exact ⟨1, by norm_num [axisHalfTurnLabelSign]⟩
    · exact absurd rfl hne
    · exact ⟨0, by norm_num [axisHalfTurnLabelSign]⟩
    · exact ⟨0, by norm_num [axisHalfTurnLabelSign]⟩
    · exact ⟨0, by norm_num [axisHalfTurnLabelSign]⟩
    · exact ⟨0, by norm_num [axisHalfTurnLabelSign]⟩
    · exact absurd rfl hne
    · exact ⟨1, by norm_num [axisHalfTurnLabelSign]⟩
    · exact ⟨0, by norm_num [axisHalfTurnLabelSign]⟩
    · exact ⟨0, by norm_num [axisHalfTurnLabelSign]⟩
    · exact ⟨1, by norm_num [axisHalfTurnLabelSign]⟩
    · exact absurd rfl hne
  obtain ⟨α, hα⟩ := hex
  have hMk_ht : ∀ u v : HistIdx s,
      histHalfTurnSign s α u * histHalfTurnSign s α v * ((normTransferMat h s t) ^ k) u v =
        ((normTransferMat h s t) ^ k) u v := fun u v => by
    have hcomm : histHalfTurnMat s α * normTransferMat h s t = normTransferMat h s t * histHalfTurnMat s α := by
      unfold normTransferMat
      rw [Matrix.mul_smul, Matrix.smul_mul, TransferParity.histHalfTurnMat_comm_transferMat]
    have hpow : histHalfTurnMat s α * (normTransferMat h s t) ^ k = (normTransferMat h s t) ^ k * histHalfTurnMat s α := by
      induction k with
      | zero => simp
      | succ n ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]
    have h1 := congrFun (congrFun hpow u) v
    simp only [histHalfTurnMat, Matrix.diagonal_mul, Matrix.mul_diagonal] at h1
    have hsq : histHalfTurnSign s α v * histHalfTurnSign s α v = 1 :=
      TransferParity.histHalfTurnSign_sq s α v
    calc histHalfTurnSign s α u * histHalfTurnSign s α v * ((normTransferMat h s t) ^ k) u v
        = histHalfTurnSign s α v * (histHalfTurnSign s α u * ((normTransferMat h s t) ^ k) u v) := by ring
      _ = histHalfTurnSign s α v * (((normTransferMat h s t) ^ k) u v * histHalfTurnSign s α v) := by rw [h1]
      _ = ((normTransferMat h s t) ^ k) u v * (histHalfTurnSign s α v * histHalfTurnSign s α v) := by ring
      _ = ((normTransferMat h s t) ^ k) u v := by rw [hsq, mul_one]
  unfold NetworkContraction.contractPair
  refine Finset.sum_eq_zero fun gu _ => Finset.sum_eq_zero fun gw _ => ?_
  have hgu := gpVec_localStarPauli_halfTurn a ha hspin_u α γ₁ s t gu
  have hgw := gpVec_localStarPauli_halfTurn a ha hspin_w α γ₂ s t gw
  have hwu : ∏ r ∈ Finset.univ.erase pu, ((w_h (gu r) : ℝ) : ℂ) =
      (∏ r ∈ Finset.univ.erase pu, ((histHalfTurnSign s α (gu r) : ℝ) : ℂ)) *
        ∏ r ∈ Finset.univ.erase pu, ((w_h (gu r) : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => by
      dsimp only [w_h]; rw [← Complex.ofReal_mul, halfTurn_fix_normTransferMat_freeVec]
  have hww : ∏ r ∈ Finset.univ.erase pw, ((w_h (gw r) : ℝ) : ℂ) =
      (∏ r ∈ Finset.univ.erase pw, ((histHalfTurnSign s α (gw r) : ℝ) : ℂ)) *
        ∏ r ∈ Finset.univ.erase pw, ((w_h (gw r) : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => by
      dsimp only [w_h]; rw [← Complex.ofReal_mul, halfTurn_fix_normTransferMat_freeVec]
  set term := gpVec (starPiece Iu a ha) (localStarPauli Uu γ₁) s t gu *
    gpVec (starPiece Iw a ha) (localStarPauli Uw γ₂) s t gw *
    ((((normTransferMat h s t) ^ k) (gu pu) (gw pw) : ℝ) : ℂ) *
    (∏ p ∈ Finset.univ.erase pu, ((w_h (gu p) : ℝ) : ℂ)) *
    (∏ p ∈ Finset.univ.erase pw, ((w_h (gw p) : ℝ) : ℂ))
  have hneg : term = -term := by
    have h1 : term =
        (((histHalfTurnSign s α (gu pu) : ℝ) : ℂ) *
          ∏ r ∈ Finset.univ.erase pu, ((histHalfTurnSign s α (gu r) : ℝ) : ℂ)) *
        (((histHalfTurnSign s α (gw pw) : ℝ) : ℂ) *
          ∏ r ∈ Finset.univ.erase pw, ((histHalfTurnSign s α (gw r) : ℝ) : ℂ)) * term := by
      dsimp only [term]
      conv_lhs =>
        rw [← hMk_ht (gu pu) (gw pw), hwu, hww]
      simp only [Complex.ofReal_mul]; ring
    rw [Finset.mul_prod_erase Finset.univ (fun r => ((histHalfTurnSign s α (gu r) : ℝ) : ℂ)) (Finset.mem_univ pu),
      Finset.mul_prod_erase Finset.univ (fun r => ((histHalfTurnSign s α (gw r) : ℝ) : ℂ)) (Finset.mem_univ pw)] at h1
    have h2 : (((∏ r : Iu, ((histHalfTurnSign s α (gu r) : ℝ) : ℂ)) *
          gpVec (starPiece Iu a ha) (localStarPauli Uu γ₁) s t gu) *
        ((∏ r : Iw, ((histHalfTurnSign s α (gw r) : ℝ) : ℂ)) *
          gpVec (starPiece Iw a ha) (localStarPauli Uw γ₂) s t gw)) =
        (((axisHalfTurnLabelSign α γ₁ * axisHalfTurnLabelSign α γ₂ : ℝ)) : ℂ) *
          (gpVec (starPiece Iu a ha) (localStarPauli Uu γ₁) s t gu *
           gpVec (starPiece Iw a ha) (localStarPauli Uw γ₂) s t gw) := by
      rw [hgu, hgw, Complex.ofReal_mul]; ring
    rw [hα, Complex.ofReal_neg, Complex.ofReal_one] at h2
    calc term
        = (((∏ r : Iu, ((histHalfTurnSign s α (gu r) : ℝ) : ℂ)) *
            gpVec (starPiece Iu a ha) (localStarPauli Uu γ₁) s t gu) *
          ((∏ r : Iw, ((histHalfTurnSign s α (gw r) : ℝ) : ℂ)) *
            gpVec (starPiece Iw a ha) (localStarPauli Uw γ₂) s t gw)) *
          ((((normTransferMat h s t) ^ k) (gu pu) (gw pw) : ℝ) : ℂ) *
          (∏ p ∈ Finset.univ.erase pu, ((w_h (gu p) : ℝ) : ℂ)) *
          (∏ p ∈ Finset.univ.erase pw, ((w_h (gw p) : ℝ) : ℂ)) := by
            conv_lhs => rw [h1]; dsimp only [term]
            ring
      _ = -term := by rw [h2]; dsimp only [term]; ring
  exact CharZero.eq_neg_self_iff.mp hneg

/-! ### Part 5B: General Unitary Family `coordActHam`, Reindexed Filter Bounds & `pairExt` Factorization -/

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- Generalized `coordActHam_equiv_and_tendsto` accepting ANY family of local unitaries `U_v`
    on the `a`-cell star stubs (used for arm-permutation-matched `pairExtEdges`). -/
private theorem coordActHam_equiv_and_tendsto_of_unitaries {h : BaseTraceHyp}
    {N : ℕ} (lenEdges : List (ℕ × ℕ × ℕ))
    (a : ℕ) (ha1 : 1 ≤ a)
    (hvalid : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ 2 * a + 2 ≤ e.2.2)
    (hdeg : ∀ v : Fin N, Fintype.card (Inc
      (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩ : Fin N))
      (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩ : Fin N)) v) ≤ 3)
    (U_v : ∀ v : Fin N,
      Matrix (WireTrotter.StarIdx (Inc
        (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩ : Fin N))
        (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩ : Fin N)) v) a)
      (WireTrotter.StarIdx (Inc
        (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩ : Fin N))
        (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩ : Fin N)) v) a) ℂ)
    (hU_v : ∀ v : Fin N, U_v v * (U_v v)ᴴ = 1 ∧ (U_v v)ᴴ * U_v v = 1)
    (x : Fin lenEdges.length → Bool) (intact : List ℕ)
    (hint : ∀ e : Fin lenEdges.length, intact.contains e.val = x e) :
    let mE := lenEdges.length
    let src : Fin mE → Fin N := fun e => ⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩
    let dst : Fin mE → Fin N := fun e => ⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩
    let mLen : Fin mE → ℕ := fun e => (lenEdges[e.val]'e.isLt).2.2
    let bL : Fin mE → ℕ := fun e => cutHalfLen (mLen e) true - a
    let bR : Fin mE → ℕ := fun e => cutHalfLen (mLen e) false - a
    let segs := subsetSegs lenEdges (List.range N) intact
    have hval_segs : ValidSegs N segs := by
      have h' := subsetSegs_valid (edges := lenEdges) (verts := List.range N) (intact := intact)
        (fun e he => ⟨(hvalid e he).2.2.1, by have := (hvalid e he).2.2.2; omega⟩)
      simpa [List.length_range] using h'
    let H_segs := segsActHam N segs hval_segs
    let E_star := graphRefOffset h src dst mLen hdeg x
    ∃ V : Matrix (Fin (2 ^ N) × (Fin (segsTotalDiamonds segs) → CellIdx))
                 (Fin (2 ^ N) × (Fin (segsTotalDiamonds segs) → CellIdx)) ℂ,
      V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧
      let H_coord := V * H_segs * Vᴴ
      let H_sh := H_coord - ((E_star : ℝ) : ℂ) • 1
      ∀ (_hH_coord : H_coord.IsHermitian) (hH_sh : H_sh.IsHermitian) {t : ℝ}, 0 ≤ t →
        (∀ P : Fin N → Fin 4,
          Tendsto (fun s : ℕ =>
            NetworkContraction.contractNet src dst
              (fun v => ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
                gpVec (starPiece (Inc src dst v) a ha1) (localStarPauli (U_v v) (P v)) s t)
              (normGraphWireMat h bL bR x s t))
            atTop
            (nhds (((pauliStr N P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
                (Fin (segsTotalDiamonds segs) → CellIdx) ℂ)) * hermExp hH_sh t).trace))) ∧
        (∀ Q : Fin N → Fin 4,
          Tendsto (fun s : ℕ =>
            NetworkContraction.contractNet src dst
              (fun v => ((Real.exp (2 * t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
                gpVec2 (starPiece (Inc src dst v) a ha1) (localStarPauli (U_v v) (Q v)) s t)
              (normGraphWireMat h bL bR x (2 * s) (2 * t)))
            atTop
            (nhds ((hermExp hH_sh t *
              (pauliStr N Q ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
                (Fin (segsTotalDiamonds segs) → CellIdx) ℂ)) *
              hermExp hH_sh t *
              (pauliStr N Q ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
                (Fin (segsTotalDiamonds segs) → CellIdx) ℂ))).trace))) := by
  intro mE src dst mLen bL bR segs hval_segs H_segs E_star
  have hbL : ∀ e : Fin mE, 1 ≤ bL e := fun e => by
    have h' := (hvalid _ (List.getElem_mem e.isLt)).2.2.2; dsimp [bL, mLen, cutHalfLen]; omega
  have hbR : ∀ e : Fin mE, 1 ≤ bR e := fun e => by
    have h' := (hvalid _ (List.getElem_mem e.isLt)).2.2.2; dsimp [bR, mLen, cutHalfLen]; omega
  have hlen_sum : ∀ e : Fin mE, 2 * a + bL e + bR e = mLen e := fun e => by
    have h' := (hvalid _ (List.getElem_mem e.isLt)).2.2.2
    have hcut := cutHalfLen_add (mLen e)
    dsimp [bL, bR, mLen, cutHalfLen] at *; omega
  obtain ⟨U, hU1, hU2, hUH, hUP⟩ := starGraphNet_equiv_subsetSegs lenEdges a ha1 hvalid x intact hint
  let W_loc : Matrix (GraphNetIdx (fun v => WireTrotter.StarIdx (Inc src dst v) a) bL bR)
                     (GraphNetIdx (fun v => WireTrotter.StarIdx (Inc src dst v) a) bL bR) ℂ :=
    piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a) U_v ⊗ₖ
      (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)
  have hW1 : W_loc * W_locᴴ = 1 := by
    dsimp only [W_loc]
    rw [Matrix.conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      piKronDep_conjTranspose_local, piKronDep_mul_local]
    have h1 : (fun v => U_v v * (U_v v)ᴴ) = fun v => (1 : Matrix (WireTrotter.StarIdx (Inc src dst v) a) _ ℂ) :=
      funext fun v => (hU_v v).1
    rw [h1, piKronDep_one_local]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
  have hW2 : W_locᴴ * W_loc = 1 := by
    dsimp only [W_loc]
    rw [Matrix.conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      piKronDep_conjTranspose_local, piKronDep_mul_local]
    have h1 : (fun v => (U_v v)ᴴ * U_v v) = fun v => (1 : Matrix (WireTrotter.StarIdx (Inc src dst v) a) _ ℂ) :=
      funext fun v => (hU_v v).2
    rw [h1, piKronDep_one_local]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
  let V : Matrix (Fin (2 ^ N) × (Fin (segsTotalDiamonds segs) → CellIdx))
                 (Fin (2 ^ N) × (Fin (segsTotalDiamonds segs) → CellIdx)) ℂ :=
    U * W_loc * Uᴴ
  have hV1 : V * Vᴴ = 1 := by
    dsimp only [V]; rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul, ← Matrix.mul_assoc W_loc W_locᴴ, hW1, Matrix.one_mul, hU1]
  have hV2 : Vᴴ * V = 1 := by
    dsimp only [V]; rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul, ← Matrix.mul_assoc W_locᴴ W_loc, hW2, Matrix.one_mul, hU1]
  refine ⟨V, hV1, hV2, ?_⟩
  intro H_coord H_sh hH_coord hH_sh t ht
  let U' := U * W_loc
  have hU'1 : U' * U'ᴴ = 1 := by
    dsimp only [U']; rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W_loc W_locᴴ, hW1, Matrix.one_mul, hU1]
  have hU'2 : U'ᴴ * U' = 1 := by
    dsimp only [U']; rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul, hW2]
  have hU'H : U' * graphNetHam (fun v => starPiece (Inc src dst v) a ha1) bL bR hbL hbR x * U'ᴴ = H_coord := by
    dsimp only [H_coord, V, U', H_segs]; rw [← hUH]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul]
  have hU'P : ∀ P : Fin N → Fin 4,
      U' * (piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
            (fun v => localStarPauli (U_v v) (P v)) ⊗ₖ
        (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) * U'ᴴ =
      pauliStr N P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
        (Fin (segsTotalDiamonds segs) → CellIdx) ℂ) := fun P => by
    let P_loc := piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
      (fun v => localStarPauli (U_v v) (P v)) ⊗ₖ
      (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)
    have hconjW : W_loc * P_loc * W_locᴴ =
        piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
          (fun v => starCenterPauli (Inc src dst v) a (P v)) ⊗ₖ
          (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) := by
      dsimp only [W_loc, P_loc]
      rw [Matrix.conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
        piKronDep_conjTranspose_local, piKronDep_mul_local, piKronDep_mul_local]
      congr 1; congr 1; funext v
      unfold localStarPauli
      have hUv1 := (hU_v v).1
      calc U_v v * ((U_v v)ᴴ * starCenterPauli (Inc src dst v) a (P v) * U_v v) * (U_v v)ᴴ
          = (U_v v * (U_v v)ᴴ) * starCenterPauli (Inc src dst v) a (P v) * (U_v v * (U_v v)ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = starCenterPauli (Inc src dst v) a (P v) := by rw [hUv1, Matrix.one_mul, Matrix.mul_one]
    have hU'P_mid : U' * P_loc * U'ᴴ =
        U * (piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
            (fun v => starCenterPauli (Inc src dst v) a (P v)) ⊗ₖ
          (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) * Uᴴ := by
      dsimp only [U']; rw [conjTranspose_mul]
      calc U * W_loc * P_loc * (W_locᴴ * Uᴴ) = U * (W_loc * P_loc * W_locᴴ) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hconjW]
    exact hU'P_mid.trans (hUP P)
  have hHg := graphNetHam_isHermitian (fun v => starPiece (Inc src dst v) a ha1) bL bR hbL hbR x
  have h1_br : @OfNat.ofNat (Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) 1
      (@One.toOfNat1 _ (@Matrix.one _ ℂ Fintype.decidablePiFintype _ _)) =
      (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) := matrix_one_congr_decEq_local _ _
  have hE_dec := hermExp_congr_decEq_local
    (Classical.decEq (GraphNetIdx (fun v => WireTrotter.StarIdx (Inc src dst v) a) bL bR))
    (@instDecidableEqProd _ _ Fintype.decidablePiFintype Fintype.decidablePiFintype) hHg t
  have hsh_exp : hermExp hH_sh t = ((Real.exp (t * E_star) : ℝ) : ℂ) • hermExp hH_coord t :=
    PauliCluster.hermExp_sub_scalar hH_coord E_star t hH_sh
  constructor
  · intro P
    have ht1 := tendsto_graphNet_oneCopy (fun v => starPiece (Inc src dst v) a ha1) bL bR hbL hbR x
      (fun v => localStarPauli (U_v v) (P v)) ht
    have htr_eq : ((pauliStr N P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
            (Fin (segsTotalDiamonds segs) → CellIdx) ℂ)) * hermExp hH_coord t).trace =
        ((piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
            (fun v => localStarPauli (U_v v) (P v)) ⊗ₖ
          @OfNat.ofNat (Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) 1
            (@One.toOfNat1 _ (@Matrix.one _ ℂ Fintype.decidablePiFintype _ _))) *
          @hermExp (GraphNetIdx (fun v => WireTrotter.StarIdx (Inc src dst v) a) bL bR) _
            (@instDecidableEqProd _ _ Fintype.decidablePiFintype Fintype.decidablePiFintype) _ hHg t).trace := by
      have heq := trace_hermExp_mul_conj_unitary hHg hH_coord U' hU'1 hU'2 hU'H
        (piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
          (fun v => localStarPauli (U_v v) (P v)) ⊗ₖ
          (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ))
        (pauliStr N P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
          (Fin (segsTotalDiamonds segs) → CellIdx) ℂ))
        (hU'P P) t
      rw [Matrix.trace_mul_comm, heq, Matrix.trace_mul_comm]
      exact congrArg Matrix.trace (congrArg₂ (· * ·) (congrArg (_ ⊗ₖ ·) h1_br.symm) hE_dec)
    have hlim := (ht1.const_mul ((Real.exp (t * E_star) : ℝ) : ℂ)).congr fun s =>
      contractNet_normGraph_eq h mLen bL bR a hdeg hlen_sum x s t _
    have hlim_val : ((Real.exp (t * E_star) : ℝ) : ℂ) *
        ((piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
            (fun v => localStarPauli (U_v v) (P v)) ⊗ₖ
          @OfNat.ofNat (Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) 1
            (@One.toOfNat1 _ (@Matrix.one _ ℂ Fintype.decidablePiFintype _ _))) *
          @hermExp (GraphNetIdx (fun v => WireTrotter.StarIdx (Inc src dst v) a) bL bR) _
            (@instDecidableEqProd _ _ Fintype.decidablePiFintype Fintype.decidablePiFintype) _ hHg t).trace =
        ((pauliStr N P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
          (Fin (segsTotalDiamonds segs) → CellIdx) ℂ)) * hermExp hH_sh t).trace := by
      rw [← htr_eq, hsh_exp, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rwa [hlim_val] at hlim
  · intro Q
    have ht2 := tendsto_graphNet_twoCopy (fun v => starPiece (Inc src dst v) a ha1) bL bR hbL hbR x
      (fun v => localStarPauli (U_v v) (Q v)) ht
    dsimp only at ht2
    have htr_eq : (hermExp hH_coord t *
          (pauliStr N Q ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
            (Fin (segsTotalDiamonds segs) → CellIdx) ℂ)) *
          hermExp hH_coord t *
          (pauliStr N Q ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
            (Fin (segsTotalDiamonds segs) → CellIdx) ℂ))).trace =
        (@hermExp (GraphNetIdx (fun v => WireTrotter.StarIdx (Inc src dst v) a) bL bR) _
            (@instDecidableEqProd _ _ Fintype.decidablePiFintype Fintype.decidablePiFintype) _ hHg t *
          (piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
            (fun v => localStarPauli (U_v v) (Q v)) ⊗ₖ
            @OfNat.ofNat (Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) 1
              (@One.toOfNat1 _ (@Matrix.one _ ℂ Fintype.decidablePiFintype _ _))) *
          @hermExp (GraphNetIdx (fun v => WireTrotter.StarIdx (Inc src dst v) a) bL bR) _
            (@instDecidableEqProd _ _ Fintype.decidablePiFintype Fintype.decidablePiFintype) _ hHg t *
          (piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
            (fun v => localStarPauli (U_v v) (Q v)) ⊗ₖ
            @OfNat.ofNat (Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) 1
              (@One.toOfNat1 _ (@Matrix.one _ ℂ Fintype.decidablePiFintype _ _)))).trace := by
      have heq := trace_hermExp_twoCopy_conj_unitary hHg hH_coord U' hU'1 hU'2 hU'H
        (piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
          (fun v => localStarPauli (U_v v) (Q v)) ⊗ₖ
          (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ))
        (piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
          (fun v => localStarPauli (U_v v) (Q v)) ⊗ₖ
          (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ))
        (pauliStr N Q ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
          (Fin (segsTotalDiamonds segs) → CellIdx) ℂ))
        (pauliStr N Q ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
          (Fin (segsTotalDiamonds segs) → CellIdx) ℂ))
        (hU'P Q) (hU'P Q) t
      rw [heq]
      exact congrArg Matrix.trace
        (congrArg₂ (· * ·)
          (congrArg₂ (· * ·)
            (congrArg₂ (· * ·) hE_dec (congrArg (_ ⊗ₖ ·) h1_br.symm))
            hE_dec)
          (congrArg (_ ⊗ₖ ·) h1_br.symm))
    have hlim := (ht2.const_mul ((Real.exp (2 * t * E_star) : ℝ) : ℂ)).congr fun s =>
      contractNet_normGraph_eq h mLen bL bR a hdeg hlen_sum x (2 * s) (2 * t) _
    have hlim_val : ((Real.exp (2 * t * E_star) : ℝ) : ℂ) *
        (@hermExp (GraphNetIdx (fun v => WireTrotter.StarIdx (Inc src dst v) a) bL bR) _
            (@instDecidableEqProd _ _ Fintype.decidablePiFintype Fintype.decidablePiFintype) _ hHg t *
          (piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
            (fun v => localStarPauli (U_v v) (Q v)) ⊗ₖ
            @OfNat.ofNat (Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) 1
              (@One.toOfNat1 _ (@Matrix.one _ ℂ Fintype.decidablePiFintype _ _))) *
          @hermExp (GraphNetIdx (fun v => WireTrotter.StarIdx (Inc src dst v) a) bL bR) _
            (@instDecidableEqProd _ _ Fintype.decidablePiFintype Fintype.decidablePiFintype) _ hHg t *
          (piKronDep (κ := fun v => WireTrotter.StarIdx (Inc src dst v) a)
            (fun v => localStarPauli (U_v v) (Q v)) ⊗ₖ
            @OfNat.ofNat (Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) 1
              (@One.toOfNat1 _ (@Matrix.one _ ℂ Fintype.decidablePiFintype _ _)))).trace =
        (hermExp hH_sh t *
          (pauliStr N Q ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
            (Fin (segsTotalDiamonds segs) → CellIdx) ℂ)) *
          hermExp hH_sh t *
          (pauliStr N Q ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
            (Fin (segsTotalDiamonds segs) → CellIdx) ℂ))).trace := by
      rw [← htr_eq, hsh_exp]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
        ← Complex.ofReal_mul, ← Real.exp_add]
      exact congrArg (fun z => ((Real.exp z : ℝ) : ℂ) * _) (by ring)
    rwa [hlim_val] at hlim

/-- Reindexed local star unitary `U_φ` induced by an arm bijection `φ : I₁ ≃ I₂` from `localStarUnitary` on `I₂`. -/
private def localStarUnitaryReindex {h : BaseTraceHyp} (S : StarUnitaryData h)
    {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    (φ : I₁ ≃ I₂) (hd3 : Fintype.card I₂ ≤ 3) (a : ℕ) (ha : S.a_star0 ≤ a) :
    Matrix (WireTrotter.StarIdx I₁ a) (WireTrotter.StarIdx I₁ a) ℂ :=
  let eφ : WireTrotter.StarIdx I₁ a ≃ WireTrotter.StarIdx I₂ a :=
    Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.arrowCongr φ (Equiv.refl (ChainIdx a)))
  Matrix.reindex eφ.symm eφ.symm (localStarUnitary S hd3 a ha)

private lemma localStarUnitaryReindex_props {h : BaseTraceHyp} (S : StarUnitaryData h)
    {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    (φ : I₁ ≃ I₂) (hd3 : Fintype.card I₂ ≤ 3) (a : ℕ) (ha : S.a_star0 ≤ a) :
    let U := localStarUnitaryReindex S φ hd3 a ha
    let eφ : WireTrotter.StarIdx I₁ a ≃ WireTrotter.StarIdx I₂ a :=
      Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.arrowCongr φ (Equiv.refl (ChainIdx a)))
    U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
    (∀ β : Fin 3, U * wireStarTotSpin I₁ a β = wireStarTotSpin I₁ a β * U) ∧
    (∀ γ : Fin 4, localStarPauli U γ = Matrix.reindex eφ.symm eφ.symm (localStarPauliOf S hd3 a ha γ)) := by
  intro U eφ
  have hU2 := localStarUnitary_unitary S hd3 a ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [U, localStarUnitaryReindex]
    rw [← reindex_conjTranspose_eq, ← reindex_mul_eq, hU2.1, reindex_one_eq]
  · dsimp only [U, localStarUnitaryReindex]
    rw [← reindex_conjTranspose_eq, ← reindex_mul_eq, hU2.2, reindex_one_eq]
  · intro β
    have hspin_re : Matrix.reindex eφ.symm eφ.symm (wireStarTotSpin I₂ a β) = wireStarTotSpin I₁ a β := by
      unfold wireStarTotSpin kronSum genPiSum
      rw [reindex_add_eq]
      refine congrArg₂ (· + ·) ?_ ?_
      · ext ⟨q1, g1⟩ ⟨q2, g2⟩
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.kroneckerMap_apply, Matrix.one_apply, eφ, Equiv.prodCongr_apply, Prod.map_apply,
          Equiv.refl_apply]
        have hiff : (φ.arrowCongr (Equiv.refl (ChainIdx a))) g1 = (φ.arrowCongr (Equiv.refl (ChainIdx a))) g2 ↔ g1 = g2 :=
          (φ.arrowCongr (Equiv.refl (ChainIdx a))).injective.eq_iff
        by_cases h : g1 = g2
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
      · rw [kronecker_sum_right_eq, kronecker_sum_right_eq, reindex_sum_eq, ← φ.sum_comp]
        refine Finset.sum_congr rfl fun r _ => ?_
        ext ⟨q1, g1⟩ ⟨q2, g2⟩
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.kroneckerMap_apply, Matrix.one_apply, genPiOpAt, Matrix.of_apply, eφ,
          Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.arrowCongr_apply,
          Function.comp_apply, Equiv.symm_apply_apply]
        have hiff : (∀ r' : I₂, r' ≠ φ r → g1 (φ.symm r') = g2 (φ.symm r')) ↔ (∀ r' : I₁, r' ≠ r → g1 r' = g2 r') := by
          constructor
          · intro h r' hr'; have := h (φ r') (fun he => hr' (φ.injective he)); simpa using this
          · intro h r' hr'; exact h (φ.symm r') (fun he => hr' (by rw [← he, φ.apply_symm_apply]))
        by_cases h : ∀ r' : I₁, r' ≠ r → g1 r' = g2 r'
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
    dsimp only [U, localStarUnitaryReindex]
    rw [← hspin_re, ← reindex_mul_eq, ← reindex_mul_eq, localStarUnitary_comm_totSpin S hd3 a ha β]
  · intro γ
    unfold localStarPauli localStarPauliOf localStarPauli
    dsimp only [U, localStarUnitaryReindex]
    rw [← reindex_conjTranspose_eq]
    have hP_re : starCenterPauli I₁ a γ = Matrix.reindex eφ.symm eφ.symm (starCenterPauli I₂ a γ) := by
      unfold starCenterPauli
      ext ⟨q1, g1⟩ ⟨q2, g2⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.kroneckerMap_apply, Matrix.one_apply, eφ, Equiv.prodCongr_apply, Prod.map_apply,
        Equiv.refl_apply]
      have hiff : (φ.arrowCongr (Equiv.refl (ChainIdx a))) g1 = (φ.arrowCongr (Equiv.refl (ChainIdx a))) g2 ↔ g1 = g2 :=
        (φ.arrowCongr (Equiv.refl (ChainIdx a))).injective.eq_iff
      by_cases h : g1 = g2
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
    rw [hP_re, ← reindex_mul_eq, ← reindex_mul_eq]

private lemma vecNormC_comp_equiv {I₁ I₂ H : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] [Fintype H]
    (φ : I₁ ≃ I₂) (T : (I₂ → H) → ℂ) :
    NetworkContraction.vecNormC (fun u : I₁ → H => T (u ∘ φ.symm)) = NetworkContraction.vecNormC T := by
  unfold NetworkContraction.vecNormC normSqG
  congr 1
  let e : (I₁ → H) ≃ (I₂ → H) := Equiv.arrowCongr φ (Equiv.refl H)
  exact Fintype.sum_equiv e _ _ fun _ => rfl

private lemma allQVal_comp_equiv {I₁ I₂ H : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] [Fintype H]
    (φ : I₁ ≃ I₂) (T : (I₂ → H) → ℂ) (q : H → ℝ) :
    NetworkContraction.allQVal (fun u : I₁ → H => T (u ∘ φ.symm)) q = NetworkContraction.allQVal T q := by
  unfold NetworkContraction.allQVal NetworkContraction.evalTensor
  let e : (I₁ → H) ≃ (I₂ → H) := Equiv.arrowCongr φ (Equiv.refl H)
  refine Fintype.sum_equiv e _ _ fun u => ?_
  congr 1
  exact Fintype.prod_equiv φ _ _ fun r => by simp [e]

private lemma starLocalOffset_congr (h : BaseTraceHyp) {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (h1 : d₁ ≤ 3) (h2 : d₂ ≤ 3) (a : ℕ) :
    starLocalOffset h d₁ h1 a = starLocalOffset h d₂ h2 a := by
  subst hd; rfl

set_option backward.isDefEq.respectTransparency false in
/-- Reindexed version of `filter_and_log_bounds_of_tendsto` for ANY arm-reindexed local star unitaries
    `localStarUnitaryReindex S (φ v) (hdegI v) a haS`. -/
private theorem filter_and_log_bounds_of_eArm {h : BaseTraceHyp} (S : StarUnitaryData h)
    (a_t : ℝ) (hat : 1 ≤ a_t) (K_ξ : ℕ) (hK : 12 ≤ K_ξ) :
    ∃ (c_net C_L : ℝ), 0 < c_net ∧
      (24 * (K_ξ : ℝ) * ((S.a_star0 : ℝ) + 2)) ≤ C_L ∧
      ∀ {N : ℕ} (_hN : 1 ≤ N) (lenEdges : List (ℕ × ℕ × ℕ)) (L : ℕ)
        (_hL_C : C_L * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ))
        (hvalid : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ L ≤ e.2.2 ∧ e.2.2 ≤ 2 * L),
        let mE := lenEdges.length
        let src : Fin mE → Fin N := fun e => ⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩
        let dst : Fin mE → Fin N := fun e => ⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩
        let mLen : Fin mE → ℕ := fun e => (lenEdges[e.val]'e.isLt).2.2
        let a := L / K_ξ
        let bL : Fin mE → ℕ := fun e => cutHalfLen (mLen e) true - a
        let bR : Fin mE → ℕ := fun e => cutHalfLen (mLen e) false - a
        ∀ (hdeg : ∀ v : Fin N, Fintype.card (Inc src dst v) ≤ 3)
          (I_v : Fin N → Type) [∀ v, Fintype (I_v v)] [∀ v, DecidableEq (I_v v)]
          (φ : ∀ v : Fin N, Inc src dst v ≃ I_v v)
          (haS : S.a_star0 ≤ a)
          (x : Fin mE → Bool)
          {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
          {H_sh : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH_sh : H_sh.IsHermitian)
          {t : ℝ}, (L : ℝ) / a_t ≤ t → t ≤ a_t * (L : ℝ) →
          have ha1 : 1 ≤ a := le_trans (by have := S.ha_star0; omega) haS
          let U_v : ∀ v : Fin N, Matrix (WireTrotter.StarIdx (Inc src dst v) a) _ ℂ :=
            fun v => localStarUnitaryReindex S (φ v) (by rw [← Fintype.card_congr (φ v)]; exact hdeg v) a haS
          (∀ P : Fin N → Fin 4,
            Tendsto (fun s : ℕ =>
              NetworkContraction.contractNet src dst
                (fun v => ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
                  gpVec (starPiece (Inc src dst v) a ha1) (localStarPauli (U_v v) (P v)) s t)
                (normGraphWireMat h bL bR x s t))
              atTop
              (nhds (((pauliStr N P ⊗ₖ (1 : Matrix α α ℂ)) * hermExp hH_sh t).trace))) →
          (∀ Q : Fin N → Fin 4,
            Tendsto (fun s : ℕ =>
              NetworkContraction.contractNet src dst
                (fun v => ((Real.exp (2 * t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
                  gpVec2 (starPiece (Inc src dst v) a ha1) (localStarPauli (U_v v) (Q v)) s t)
                (normGraphWireMat h bL bR x (2 * s) (2 * t)))
              atTop
              (nhds ((hermExp hH_sh t * (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ)) *
                hermExp hH_sh t * (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ))).trace))) →
          let ε := 24 * Real.exp (-c_net * (L : ℝ))
          ε ≤ 1 / 16 ∧
          |((hermExp hH_sh t).trace).re / (2 ^ N : ℝ) - 1| ≤ ε ∧
          opNormBoundGen (partialTraceRight (hermExp hH_sh t) - 1) ε ∧
          ∃ ω : α → ℂ, normSqG ω = 1 ∧
            opNormBoundGen
              (hermExp hH_sh t - (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ PauliCluster.ketBra ω ω) ε := by
  have hK12 : (12 : ℝ) ≤ (K_ξ : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K_ξ : ℝ) := by linarith only [hK12]
  obtain ⟨c₀, C₀, k₀, hc₀, hC₀, _hk₀, htm₀⟩ :=
    normTransferMat_dominant_even_bounds h (8 * a_t) (by linarith only [hat])
  obtain ⟨c_tm_a, C_tm_a, k_tm_a, hc_tm_a, hC_tm_a, _hk_tm_a, htm_a⟩ :=
    normTransferMat_dominant_even_bounds h (4 * (K_ξ : ℝ) * a_t) (by nlinarith only [hat, hK12])
  obtain ⟨c_loc, C_loc, a_loc0, ha_loc0_S, hc_loc, hC_loc, hloc⟩ :=
    localStar_allQVal_bounds S (2 * (K_ξ : ℝ) * a_t) (by nlinarith only [hat, hK12])
      c_tm_a C_tm_a hc_tm_a hC_tm_a
  obtain ⟨L_w0, _hLw0_24K, hwire⟩ :=
    wireRemainder_normGraph_single h a_t hat c₀ C₀ k₀ hc₀ hC₀ htm₀ K_ξ hK c_tm_a C_tm_a k_tm_a hc_tm_a hC_tm_a htm_a
  let c_net : ℝ := min (c_loc / (8 * (K_ξ : ℝ))) (c₀ / 16)
  have hc_net : 0 < c_net := lt_min (div_pos hc_loc (by positivity)) (by positivity)
  have hc_net_loc : 2 * c_net ≤ c_loc / (4 * (K_ξ : ℝ)) := by
    have h1 : c_net ≤ c_loc / (8 * (K_ξ : ℝ)) := min_le_left _ _
    have h2 : 2 * (c_loc / (8 * (K_ξ : ℝ))) = c_loc / (4 * (K_ξ : ℝ)) := by ring
    linarith only [h1, h2]
  have hc_net_c0 : 2 * c_net ≤ c₀ / 8 := by
    have h1 : c_net ≤ c₀ / 16 := min_le_right _ _; linarith only [h1]
  let M_err : ℝ := 32 * (Real.sqrt C_loc + Real.sqrt (3 * C₀) + C_loc + 64 * (3 * C₀) + 1)
  have hM_err : 1 ≤ M_err := by
    dsimp only [M_err]; have h1 := Real.sqrt_nonneg C_loc; have h2 := Real.sqrt_nonneg (3 * C₀)
    linarith only [h1, h2, hC_loc, hC₀]
  let C_base : ℝ := max (24 * (K_ξ : ℝ) * ((S.a_star0 : ℝ) + 2))
    (max (L_w0 : ℝ) ((K_ξ : ℝ) * ((a_loc0 : ℝ) + 2)))
  let C_log : ℝ := (Real.log (3 * M_err + 1) + Real.log 384 + 4) / c_net
  let C_L : ℝ := max C_base C_log
  have hCL_ge : 24 * (K_ξ : ℝ) * ((S.a_star0 : ℝ) + 2) ≤ C_L :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨c_net, C_L, hc_net, hCL_ge, ?_⟩
  intro N hN lenEdges L hL_C hvalid mE src dst mLen a bL bR hdeg I_v _ _ φ haS x α _ _ _ H_sh hH_sh t ht_lo ht_hi ha1 U_v ht1 ht2 ε
  have hlogN_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by have hNr : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN; linarith only [hNr])
  have hL_ge_CL : C_L ≤ (L : ℝ) := by
    have hCL_nn : 0 ≤ C_L := le_trans (by positivity) hCL_ge
    nlinarith only [hL_C, hlogN_nn, hCL_nn]
  have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) hCL_ge) hL_ge_CL
  have hL_w0 : L_w0 ≤ L := by
    have hr : (L_w0 : ℝ) ≤ (L : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hL_ge_CL)
    exact_mod_cast hr
  have ha_loc0 : a_loc0 ≤ a := by
    have hr : (K_ξ : ℝ) * ((a_loc0 : ℝ) + 2) ≤ (L : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hL_ge_CL)
    have hnat : K_ξ * a_loc0 ≤ L := by
      have hr2 : ((K_ξ * a_loc0 : ℕ) : ℝ) ≤ (L : ℝ) := by push_cast; nlinarith only [hr, hK_pos]
      exact_mod_cast hr2
    dsimp [a]; exact (Nat.le_div_iff_mul_le (by omega : 0 < K_ξ)).mpr (by rw [mul_comm]; exact hnat)
  have ha_ge_half : (L : ℝ) / (2 * (K_ξ : ℝ)) ≤ (a : ℝ) := by
    have hL24K : 24 * K_ξ ≤ L := le_trans _hLw0_24K hL_w0
    have hnat : L ≤ 2 * K_ξ * a := by
      have hdiv := Nat.div_add_mod L K_ξ; have hmod := Nat.mod_lt L (by omega : 0 < K_ξ)
      have ha_ge1 : 1 ≤ a := by dsimp [a]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      dsimp [a] at ha_ge1 ⊢; nlinarith
    have hr : (L : ℝ) ≤ 2 * (K_ξ : ℝ) * (a : ℝ) := by exact_mod_cast hnat
    rw [div_le_iff₀ (by positivity)]; linarith only [hr]
  have ha_le_L : (a : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.div_le_self L K_ξ
  have hmE_le : (mE : ℝ) ≤ 2 * (N : ℝ) := by
    have hsum := sum_card_inc_eq_two_mul src dst
    have h3N : ∑ v : Fin N, Fintype.card (Inc src dst v) ≤ 3 * N := by
      calc ∑ v : Fin N, Fintype.card (Inc src dst v)
          ≤ ∑ _v : Fin N, 3 := Finset.sum_le_sum fun v _ => hdeg v
        _ = 3 * N := by simp [mul_comm]
    exact_mod_cast (by omega : mE ≤ 2 * N)
  set e_net := Real.exp (-c_net * (L : ℝ))
  have he_net_pos : 0 < e_net := Real.exp_pos _
  have hcL_ge : (Real.log (3 * M_err + 1) + Real.log 384 + 4) * (Real.log ((N : ℝ) + 2) + 1) ≤ c_net * (L : ℝ) := by
    have h1 : C_log * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith only [hlogN_nn])) hL_C
    dsimp only [C_log] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hc_net.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hc_net.ne'] at hmul
  have he_net_384 : e_net ≤ 1 / 384 := by
    have hlog384_le : Real.log 384 ≤ c_net * (L : ℝ) := by
      have h1 : 0 ≤ Real.log (3 * M_err + 1) := Real.log_nonneg (by linarith only [hM_err])
      have h2 : 0 ≤ Real.log 384 := Real.log_nonneg (by norm_num)
      nlinarith only [hcL_ge, hlogN_nn, h1, h2]
    have h384 : (384 : ℝ) ≤ Real.exp (c_net * (L : ℝ)) := by
      have he := Real.exp_le_exp.mpr hlog384_le; rwa [Real.exp_log (by norm_num)] at he
    dsimp only [e_net]; rw [neg_mul, Real.exp_neg]
    have hpos := Real.exp_pos (c_net * (L : ℝ))
    have hmul := mul_le_mul_of_nonneg_right h384 (inv_pos.mpr hpos).le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul; linarith only [hmul]
  have hε_le : ε ≤ 1 / 16 := by dsimp only [ε]; linarith only [he_net_384]
  have h3NM_e : 3 * (N : ℝ) * M_err * e_net ≤ 1 := by
    have hlog_sum : Real.log ((N : ℝ) + 2) + Real.log (3 * M_err + 1) ≤ c_net * (L : ℝ) := by
      have h1 : 0 ≤ Real.log (3 * M_err + 1) := Real.log_nonneg (by linarith only [hM_err])
      have h2 : 0 ≤ Real.log 384 := Real.log_nonneg (by norm_num)
      nlinarith only [hcL_ge, hlogN_nn, h1, h2]
    have hprod : ((N : ℝ) + 2) * (3 * M_err + 1) ≤ Real.exp (c_net * (L : ℝ)) := by
      rw [← Real.exp_log (by positivity : 0 < (N : ℝ) + 2), ← Real.exp_log (by positivity : 0 < 3 * M_err + 1),
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr hlog_sum
    have hlt : 3 * (N : ℝ) * M_err ≤ Real.exp (c_net * (L : ℝ)) := by
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith only [hprod, hN0, hM_err]
    dsimp only [e_net]; rw [neg_mul, Real.exp_neg]
    have hpos := Real.exp_pos (c_net * (L : ℝ))
    have hmul := mul_le_mul_of_nonneg_right hlt (inv_pos.mpr hpos).le
    rwa [mul_inv_cancel₀ hpos.ne'] at hmul
  have h3NM_e2 : 3 * (N : ℝ) * M_err * e_net ^ 2 ≤ e_net := by
    have h1 : 3 * (N : ℝ) * M_err * e_net ^ 2 = (3 * (N : ℝ) * M_err * e_net) * e_net := by ring
    rw [h1]; exact mul_le_of_le_one_left he_net_pos.le h3NM_e
  set ε_loc := C_loc * Real.exp (-c_loc * (a : ℝ))
  set δ₀ := 3 * C₀ * Real.exp (-c₀ * ((L : ℝ) / 4))
  have hε_loc_nn : 0 ≤ ε_loc := by positivity
  have hδ₀_nn : 0 ≤ δ₀ := by positivity
  have he_sq : Real.exp (-2 * c_net * (L : ℝ)) = e_net * e_net := by
    dsimp only [e_net]; rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
  have hsqrt_εloc : Real.sqrt ε_loc ≤ Real.sqrt C_loc * (e_net * e_net) := by
    have h1 : ε_loc ≤ C_loc * Real.exp (-(c_loc / (2 * (K_ξ : ℝ))) * (L : ℝ)) := by
      dsimp only [ε_loc]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_loc.le
      have hrw : (c_loc / (2 * (K_ξ : ℝ))) * (L : ℝ) = c_loc * ((L : ℝ) / (2 * (K_ξ : ℝ))) := by ring
      rw [neg_mul, neg_mul, hrw]; nlinarith only [hc_loc, ha_ge_half]
    have h2 : Real.sqrt ε_loc ≤ Real.sqrt C_loc * Real.exp (-(c_loc / (4 * (K_ξ : ℝ))) * (L : ℝ)) := by
      calc Real.sqrt ε_loc
          ≤ Real.sqrt (C_loc * Real.exp (-(c_loc / (2 * (K_ξ : ℝ))) * (L : ℝ))) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt C_loc * Real.sqrt (Real.exp (-(c_loc / (2 * (K_ξ : ℝ))) * (L : ℝ))) :=
            Real.sqrt_mul hC_loc.le _
        _ = Real.sqrt C_loc * Real.exp (-(c_loc / (4 * (K_ξ : ℝ))) * (L : ℝ)) := by
            congr 1; rw [← Real.exp_half]; exact congrArg Real.exp (by ring)
    refine le_trans h2 ?_
    rw [← he_sq]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [hc_net_loc, hL_pos])) (Real.sqrt_nonneg _)
  have hsqrt_δ₀ : Real.sqrt δ₀ ≤ Real.sqrt (3 * C₀) * (e_net * e_net) := by
    have h1 : Real.sqrt δ₀ = Real.sqrt (3 * C₀) * Real.exp (-(c₀ / 8) * (L : ℝ)) := by
      dsimp only [δ₀]; rw [Real.sqrt_mul (by positivity), ← Real.exp_half]
      congr 1; exact congrArg Real.exp (by ring)
    rw [h1, ← he_sq]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [hc_net_c0, hL_pos])) (Real.sqrt_nonneg _)
  have hε_loc_le : ε_loc ≤ C_loc * (e_net * e_net) := by
    rw [← he_sq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_loc.le
    have h2c : 2 * c_net ≤ c_loc / (2 * (K_ξ : ℝ)) := by
      have hdiv : c_loc / (4 * (K_ξ : ℝ)) ≤ c_loc / (2 * (K_ξ : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hc_loc, hK_pos]
      linarith only [hc_net_loc, hdiv]
    have h1 : (c_loc / (2 * (K_ξ : ℝ))) * (L : ℝ) ≤ c_loc * (a : ℝ) := by
      have hrw : (c_loc / (2 * (K_ξ : ℝ))) * (L : ℝ) = c_loc * ((L : ℝ) / (2 * (K_ξ : ℝ))) := by ring
      rw [hrw]; exact mul_le_mul_of_nonneg_left ha_ge_half hc_loc.le
    nlinarith only [h2c, h1, hL_pos]
  have hδ₀_le : δ₀ ≤ 3 * C₀ * (e_net * e_net) := by
    rw [← he_sq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith only [hc_net_c0, hc₀, hL_pos]
  have hu1_le : (N : ℝ) * (32 * Real.sqrt ε_loc) + (mE : ℝ) * (32 * Real.sqrt δ₀) ≤ e_net := by
    have h1 : 32 * Real.sqrt ε_loc ≤ M_err * (e_net * e_net) := by
      have hle : 32 * Real.sqrt C_loc ≤ M_err := by
        dsimp only [M_err]; linarith only [Real.sqrt_nonneg (3 * C₀), hC_loc, hC₀]
      calc 32 * Real.sqrt ε_loc ≤ 32 * (Real.sqrt C_loc * (e_net * e_net)) :=
            mul_le_mul_of_nonneg_left hsqrt_εloc (by norm_num)
        _ = (32 * Real.sqrt C_loc) * (e_net * e_net) := by ring
        _ ≤ M_err * (e_net * e_net) := mul_le_mul_of_nonneg_right hle (by positivity)
    have h2 : 32 * Real.sqrt δ₀ ≤ M_err * (e_net * e_net) := by
      have hle : 32 * Real.sqrt (3 * C₀) ≤ M_err := by
        dsimp only [M_err]; linarith only [Real.sqrt_nonneg C_loc, hC_loc, hC₀]
      calc 32 * Real.sqrt δ₀ ≤ 32 * (Real.sqrt (3 * C₀) * (e_net * e_net)) :=
            mul_le_mul_of_nonneg_left hsqrt_δ₀ (by norm_num)
        _ = (32 * Real.sqrt (3 * C₀)) * (e_net * e_net) := by ring
        _ ≤ M_err * (e_net * e_net) := mul_le_mul_of_nonneg_right hle (by positivity)
    have hsum : (N : ℝ) * (32 * Real.sqrt ε_loc) + (mE : ℝ) * (32 * Real.sqrt δ₀) ≤
        3 * (N : ℝ) * M_err * (e_net * e_net) := by
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      have hmE_nn : (0 : ℝ) ≤ (mE : ℝ) := Nat.cast_nonneg _
      have hm1 := mul_le_mul_of_nonneg_left h1 hN_nn
      have hm2 := mul_le_mul_of_nonneg_left h2 hmE_nn
      have hm3 : (mE : ℝ) * (M_err * (e_net * e_net)) ≤ (2 * (N : ℝ)) * (M_err * (e_net * e_net)) :=
        mul_le_mul_of_nonneg_right hmE_le (by positivity)
      linarith only [hm1, hm2, hm3]
    calc _ ≤ (3 * (N : ℝ) * M_err * e_net) * e_net := by linarith only [hsum]
      _ ≤ 1 * e_net := mul_le_mul_of_nonneg_right h3NM_e he_net_pos.le
      _ = e_net := one_mul _
  have hu2_le : (N : ℝ) * ε_loc + (mE : ℝ) * (64 * δ₀) ≤ e_net := by
    have h1 : ε_loc ≤ M_err * (e_net * e_net) := by
      have hle : C_loc ≤ M_err := by
        dsimp only [M_err]; linarith only [Real.sqrt_nonneg C_loc, Real.sqrt_nonneg (3 * C₀), hC_loc, hC₀]
      exact le_trans hε_loc_le (mul_le_mul_of_nonneg_right hle (by positivity))
    have h2 : 64 * δ₀ ≤ M_err * (e_net * e_net) := by
      have hle : 64 * (3 * C₀) ≤ M_err := by
        dsimp only [M_err]; linarith only [Real.sqrt_nonneg C_loc, Real.sqrt_nonneg (3 * C₀), hC_loc, hC₀]
      calc 64 * δ₀ ≤ 64 * (3 * C₀ * (e_net * e_net)) := mul_le_mul_of_nonneg_left hδ₀_le (by norm_num)
        _ = (64 * (3 * C₀)) * (e_net * e_net) := by ring
        _ ≤ M_err * (e_net * e_net) := mul_le_mul_of_nonneg_right hle (by positivity)
    have hsum : (N : ℝ) * ε_loc + (mE : ℝ) * (64 * δ₀) ≤ 3 * (N : ℝ) * M_err * (e_net * e_net) := by
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      have hmE_nn : (0 : ℝ) ≤ (mE : ℝ) := Nat.cast_nonneg _
      have hm1 := mul_le_mul_of_nonneg_left h1 hN_nn
      have hm2 := mul_le_mul_of_nonneg_left h2 hmE_nn
      have hm3 : (mE : ℝ) * (M_err * (e_net * e_net)) ≤ (2 * (N : ℝ)) * (M_err * (e_net * e_net)) :=
        mul_le_mul_of_nonneg_right hmE_le (by positivity)
      linarith only [hm1, hm2, hm3]
    calc _ ≤ (3 * (N : ℝ) * M_err * e_net) * e_net := by linarith only [hsum]
      _ ≤ 1 * e_net := mul_le_mul_of_nonneg_right h3NM_e he_net_pos.le
      _ = e_net := one_mul _
  have hu3_le : (N : ℝ) * ε_loc + (mE : ℝ) * (4 * δ₀) ≤ e_net := by
    have hnn : 0 ≤ (mE : ℝ) * (60 * δ₀) := by positivity
    linarith only [hu2_le, hnn]
  have hε_loc_le1 : ε_loc ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hnn : 0 ≤ (mE : ℝ) * (64 * δ₀) := by positivity
    nlinarith only [hu2_le, h1, hnn, hε_loc_nn, he_net_384]
  set η : ℝ := (e_net / (16 ^ N : ℝ)) ^ 2
  have hη_pos : 0 < η := by positivity
  have hev_t1 : ∀ᶠ s : ℕ in atTop, ∀ P : Fin N → Fin 4,
      ‖((pauliStr N P ⊗ₖ (1 : Matrix α α ℂ)) * hermExp hH_sh t).trace -
        NetworkContraction.contractNet src dst
          (fun v => ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
            gpVec (starPiece (Inc src dst v) a ha1) (localStarPauli (U_v v) (P v)) s t)
          (normGraphWireMat h bL bR x s t)‖ ≤ η := by
    refine Filter.eventually_all.mpr fun P => ?_
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp (ht1 P) η hη_pos
    rw [Filter.eventually_atTop]
    exact ⟨N0, fun s hs => by rw [norm_sub_rev]; exact (by simpa [Complex.dist_eq] using hN0 s hs : _ < _).le⟩
  have hev_t2 : ∀ᶠ s : ℕ in atTop, ∀ Q : Fin N → Fin 4,
      ‖(hermExp hH_sh t * (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ)) *
          hermExp hH_sh t * (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ))).trace -
        NetworkContraction.contractNet src dst
          (fun v => ((Real.exp (2 * t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
            gpVec2 (starPiece (Inc src dst v) a ha1) (localStarPauli (U_v v) (Q v)) s t)
          (normGraphWireMat h bL bR x (2 * s) (2 * t))‖ ≤ η := by
    refine Filter.eventually_all.mpr fun Q => ?_
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp (ht2 Q) η hη_pos
    rw [Filter.eventually_atTop]
    exact ⟨N0, fun s hs => by rw [norm_sub_rev]; exact (by simpa [Complex.dist_eq] using hN0 s hs : _ < _).le⟩
  have hev_w1 := hwire mLen x L hL_w0 (fun e => (hvalid _ (List.getElem_mem e.isLt)).2.2.2) t ht_lo
    (by nlinarith only [ht_hi, hat, hL_pos])
  have hev_w2_raw := hwire mLen x L hL_w0 (fun e => (hvalid _ (List.getElem_mem e.isLt)).2.2.2) (2 * t)
    (by linarith only [ht_lo, div_nonneg hL_pos.le (by linarith only [hat] : (0 : ℝ) ≤ a_t)])
    (by linarith only [ht_hi])
  have hev_w2 := (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩ :
    Tendsto (fun s : ℕ => 2 * s) atTop atTop).eventually hev_w2_raw
  have hev_loc : ∀ᶠ s : ℕ in atTop, ∀ v : Fin N,
      let T1v : Fin 4 → (Inc src dst v → HistIdx s) → ℂ := fun γ =>
        ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
          gpVec (starPiece (Inc src dst v) a ha1) (localStarPauli (U_v v) γ) s t
      let T2v : Fin 4 → (Inc src dst v → HistIdx (2 * s)) → ℂ := fun γ =>
        ((Real.exp (2 * t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
          gpVec2 (starPiece (Inc src dst v) a ha1) (localStarPauli (U_v v) γ) s t
      let w1 : HistIdx s → ℝ :=
        Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ a *ᵥ StarJoining.freeVec s)
      let w2 : HistIdx (2 * s) → ℝ :=
        Real.exp (2 * t * boundaryEnergy h) • ((normTransferMat h (2 * s) (2 * t)) ^ a *ᵥ StarJoining.freeVec (2 * s))
      (∀ γ : Fin 4, vecNormC (T1v γ) ≤ 4 ∧ vecNormC (T2v γ) ≤ 4) ∧
      (∀ q1 : HistIdx s → ℝ,
        vecNormSqR q1 = 1 →
        (∀ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 → R.det = 1 → histRotMat s R *ᵥ q1 = q1) →
        vecNormR (w1 - q1) ≤ C_tm_a * Real.exp (-c_tm_a * (a : ℝ)) →
        ‖allQVal (T1v 0) q1 - 2‖ ≤ 2 * ε_loc ∧ ∀ γ : Fin 4, γ ≠ 0 → allQVal (T1v γ) q1 = 0) ∧
      (∀ q2 : HistIdx (2 * s) → ℝ,
        vecNormSqR q2 = 1 →
        vecNormR (w2 - q2) ≤ C_tm_a * Real.exp (-c_tm_a * (a : ℝ)) →
        ∀ γ : Fin 4, ‖allQVal (T2v γ) q2 - 2‖ ≤ 2 * ε_loc) := by
    refine Filter.eventually_all.mpr fun v => ?_
    have ha_t_lo : (a : ℝ) / (2 * (K_ξ : ℝ) * a_t) ≤ t := by
      have h1 : (a : ℝ) / (2 * (K_ξ : ℝ) * a_t) ≤ (L : ℝ) / a_t := by
        rw [div_le_div_iff₀ (by positivity) (by linarith only [hat])]
        have hmul : (a : ℝ) * a_t ≤ (L : ℝ) * a_t := mul_le_mul_of_nonneg_right ha_le_L (by linarith only [hat])
        have h2K : (L : ℝ) * a_t ≤ (L : ℝ) * (2 * (K_ξ : ℝ) * a_t) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [hK12, hat]) hL_pos.le
        linarith only [hmul, h2K]
      exact le_trans h1 ht_lo
    have ha_t_hi : t ≤ (2 * (K_ξ : ℝ) * a_t) * (a : ℝ) := by
      have h1 := (div_le_iff₀ (by positivity : 0 < 2 * (K_ξ : ℝ))).mp ha_ge_half
      nlinarith only [ht_hi, h1, hat]
    have hdegIv : Fintype.card (I_v v) ≤ 3 := by rw [← Fintype.card_congr (φ v)]; exact hdeg v
    have hcard_eq : Fintype.card (Inc src dst v) = Fintype.card (I_v v) := Fintype.card_congr (φ v)
    have hoff_eq : starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a =
        starLocalOffset h (Fintype.card (I_v v)) hdegIv a :=
      starLocalOffset_congr h hcard_eq (hdeg v) hdegIv a
    filter_upwards [hloc hdegIv a ha_loc0 t ha_t_lo ha_t_hi] with s hs
    have hT1_re : ∀ γ : Fin 4,
        (((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
          gpVec (starPiece (Inc src dst v) a ha1) (localStarPauli (U_v v) γ) s t) =
        fun u => (((Real.exp (t * starLocalOffset h (Fintype.card (I_v v)) hdegIv a) : ℝ) : ℂ) •
          gpVec (starPiece (I_v v) a ha1) (localStarPauliOf S hdegIv a haS γ) s t) (u ∘ (φ v).symm) := fun γ => by
      funext u
      dsimp only [U_v]
      simp only [Pi.smul_apply, hoff_eq,
        (localStarUnitaryReindex_props S (φ v) hdegIv a haS).2.2.2 γ]
      rw [(gpVec_starPiece_reindex (φ v) a ha1 (localStarPauliOf S hdegIv a haS γ) s t u (fun _ => freeHist (2 * s))).1]
    have hT2_re : ∀ γ : Fin 4,
        (((Real.exp (2 * t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
          gpVec2 (starPiece (Inc src dst v) a ha1) (localStarPauli (U_v v) γ) s t) =
        fun u => (((Real.exp (2 * t * starLocalOffset h (Fintype.card (I_v v)) hdegIv a) : ℝ) : ℂ) •
          gpVec2 (starPiece (I_v v) a ha1) (localStarPauliOf S hdegIv a haS γ) s t) (u ∘ (φ v).symm) := fun γ => by
      funext u
      dsimp only [U_v]
      simp only [Pi.smul_apply, hoff_eq,
        (localStarUnitaryReindex_props S (φ v) hdegIv a haS).2.2.2 γ]
      rw [(gpVec_starPiece_reindex (φ v) a ha1 (localStarPauliOf S hdegIv a haS γ) s t (fun _ => freeHist s) u).2]
    refine ⟨fun γ => ?_, fun q1 hq1 hq1_so3 hw1 => ?_, fun q2 hq2 hw2 γ => ?_⟩
    · dsimp only; rw [hT1_re γ, hT2_re γ, vecNormC_comp_equiv, vecNormC_comp_equiv]
      exact hs.1 γ
    · dsimp only; rw [hT1_re 0, allQVal_comp_equiv]
      refine ⟨(hs.2.1 q1 hq1 hq1_so3 hw1).1, fun γ hγ => ?_⟩
      rw [hT1_re γ, allQVal_comp_equiv]; exact (hs.2.1 q1 hq1 hq1_so3 hw1).2 γ hγ
    · dsimp only; rw [hT2_re γ, allQVal_comp_equiv]
      exact hs.2.2 q2 hq2 hw2 γ
  have hall : ∀ᶠ s : ℕ in atTop, _ := hev_t1.and (hev_t2.and (hev_w1.and (hev_w2.and hev_loc)))
  obtain ⟨s, hs_t1, hs_t2, hs_w1, hs_w2, hs_loc⟩ := hall.exists
  obtain ⟨q1, hq1_sq, _, hq1_so3, hw1_bd, hD1_bd, _, _⟩ := hs_w1
  obtain ⟨q2, hq2_sq, _, _, hw2_bd, hD2_bd, _, _⟩ := hs_w2
  let T1 : ∀ v : Fin N, Fin 4 → (Inc src dst v → HistIdx s) → ℂ := fun v γ =>
    ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
      gpVec (starPiece (Inc src dst v) a ha1) (localStarPauli (U_v v) γ) s t
  let T2 : ∀ v : Fin N, Fin 4 → (Inc src dst v → HistIdx (2 * s)) → ℂ := fun v γ =>
    ((Real.exp (2 * t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
      gpVec2 (starPiece (Inc src dst v) a ha1) (localStarPauli (U_v v) γ) s t
  let D1 : Fin mE → Matrix (HistIdx s) (HistIdx s) ℝ := fun e =>
    normGraphWireMat h bL bR x s t e - NetworkContraction.outerR q1 q1
  let D2 : Fin mE → Matrix (HistIdx (2 * s)) (HistIdx (2 * s)) ℝ := fun e =>
    normGraphWireMat h bL bR x (2 * s) (2 * t) e - NetworkContraction.outerR q2 q2
  have hW1_eq : (fun e => NetworkContraction.outerR q1 q1 + D1 e) = normGraphWireMat h bL bR x s t := by
    funext e; simp [D1]
  have hW2_eq : (fun e => NetworkContraction.outerR q2 q2 + D2 e) = normGraphWireMat h bL bR x (2 * s) (2 * t) := by
    funext e; simp [D2]
  have hη_2N : (2 ^ N : ℝ) * η ≤ e_net := by
    dsimp only [η]
    have h1 : (2 ^ N : ℝ) ≤ (16 ^ N : ℝ) ^ 2 := by
      have h16 : (2 : ℝ) ≤ (16 : ℝ) ^ 2 := by norm_num
      rw [← pow_mul, mul_comm N 2, pow_mul]; exact pow_le_pow_left₀ (by norm_num) h16 N
    have hdiv1 : (2 ^ N : ℝ) / (16 ^ N : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr h1
    have he1 : e_net ≤ 1 := by linarith only [he_net_384]
    rw [div_pow, mul_div_assoc']
    calc (2 ^ N : ℝ) * e_net ^ 2 / (16 ^ N : ℝ) ^ 2
        = ((2 ^ N : ℝ) / (16 ^ N : ℝ) ^ 2) * (e_net * e_net) := by ring
      _ ≤ 1 * (1 * e_net) := mul_le_mul hdiv1 (mul_le_mul_of_nonneg_right he1 he_net_pos.le) (by positivity) (by norm_num)
      _ = e_net := by ring
  have hη_div2N : η / (2 ^ N : ℝ) ≤ e_net := by
    have h2ge1 : (1 : ℝ) ≤ (2 ^ N : ℝ) := one_le_pow₀ (by norm_num)
    exact le_trans (div_le_self hη_pos.le h2ge1) (le_trans (le_mul_of_one_le_left hη_pos.le h2ge1) hη_2N)
  have hη_sqrt : (4 ^ N : ℝ) * Real.sqrt (η / (2 ^ N : ℝ)) ≤ e_net := by
    have h2ge1 : (1 : ℝ) ≤ (2 ^ N : ℝ) := one_le_pow₀ (by norm_num)
    have h4le16 : (4 ^ N : ℝ) ≤ (16 ^ N : ℝ) := pow_le_pow_left₀ (by norm_num) (by norm_num) N
    calc (4 ^ N : ℝ) * Real.sqrt (η / (2 ^ N : ℝ))
        ≤ (4 ^ N : ℝ) * Real.sqrt η :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_self hη_pos.le h2ge1)) (by positivity)
      _ = (4 ^ N : ℝ) * (e_net / (16 ^ N : ℝ)) := by dsimp only [η]; rw [Real.sqrt_sq (by positivity)]
      _ = ((4 ^ N : ℝ) / (16 ^ N : ℝ)) * e_net := by ring
      _ ≤ 1 * e_net := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr h4le16) he_net_pos.le
      _ = e_net := one_mul _
  have hCeff : max (1 : ℝ) ((4 : ℝ) / 2) = 2 := by norm_num
  have hC2 : max (5 : ℝ) (16 * max (1 : ℝ) ((4 : ℝ) / 2)) = 32 := by norm_num
  have herr1_le : (1 + max (5 : ℝ) (16 * max (1 : ℝ) ((4 : ℝ) / 2)) * Real.sqrt ε_loc) ^ N *
        (1 + max (5 : ℝ) (16 * max (1 : ℝ) ((4 : ℝ) / 2)) * Real.sqrt δ₀) ^ Fintype.card (Fin mE) - 1 +
      (4 ^ N : ℝ) * Real.sqrt (η / (2 ^ N : ℝ)) ≤ 3 * e_net := by
    rw [hC2, Fintype.card_fin]
    have hp := prod_one_add_pow_sub_one_le (N := N) (m := mE)
      (by positivity : 0 ≤ 32 * Real.sqrt ε_loc) (by positivity : 0 ≤ 32 * Real.sqrt δ₀)
      (by linarith only [hu1_le, he_net_384])
    linarith only [hp, hu1_le, hη_sqrt]
  have herr2_le : (1 + ε_loc) ^ N * (1 + (max (1 : ℝ) ((4 : ℝ) / 2)) ^ 2 * δ₀) ^ Fintype.card (Fin mE) - 1 +
      η / (2 ^ N : ℝ) ≤ 3 * e_net := by
    rw [hCeff, Fintype.card_fin]
    have h2sq : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h2sq]
    have hp := prod_one_add_pow_sub_one_le (N := N) (m := mE) hε_loc_nn
      (by positivity : 0 ≤ 4 * δ₀) (by linarith only [hu3_le, he_net_384])
    linarith only [hp, hu3_le, hη_div2N]
  have hptr_le : (1 + ε_loc) ^ N * (1 + 16 * (max (1 : ℝ) ((4 : ℝ) / 2)) ^ 2 * δ₀) ^ Fintype.card (Fin mE) - 1 +
      (2 ^ N : ℝ) * η ≤ 3 * e_net := by
    rw [hCeff, Fintype.card_fin]
    have h64 : 16 * (2 : ℝ) ^ 2 = 64 := by norm_num
    rw [h64]
    have hp := prod_one_add_pow_sub_one_le (N := N) (m := mE) hε_loc_nn
      (by positivity : 0 ≤ 64 * δ₀) (by linarith only [hu2_le, he_net_384])
    linarith only [hp, hu2_le, hη_2N]
  have hsmall : (1 + ε_loc) ^ N * (1 + (max (1 : ℝ) ((4 : ℝ) / 2)) ^ 2 * δ₀) ^ Fintype.card (Fin mE) - 1 +
      η / (2 ^ N : ℝ) < 1 := by linarith only [herr2_le, he_net_384]
  have hptr_res := NetworkContraction.partialTraceRight_and_trace_bound src dst (hermExp hH_sh t)
    T1 q1 hq1_sq D1 hε_loc_nn hδ₀_nn hη_pos.le hD1_bd (fun v p => ((hs_loc v).1 p).1)
    (fun v => ((hs_loc v).2.1 q1 hq1_sq hq1_so3 hw1_bd).1)
    (fun v p hp => ((hs_loc v).2.1 q1 hq1_sq hq1_so3 hw1_bd).2 p hp)
    (fun P => by rw [hW1_eq]; exact hs_t1 P)
  have hA_psd : ∀ v : Fin (2 ^ N) × α → ℂ, 0 ≤ rayleighG (hermExp hH_sh t) v := fun v =>
    hermFunGen_rayleigh_nonneg hH_sh (f := fun x => Real.exp (-t * x)) (fun _ => (Real.exp_pos _).le) v
  obtain ⟨ω, hω, _, _, hfilt_bd⟩ := NetworkContraction.filter_approx_id_tensor_rankOne src dst
    (hermExp_isHermitian hH_sh t) hA_psd T1 q1 hq1_sq D1 T2 q2 hq2_sq D2
    hε_loc_nn hε_loc_le1 hδ₀_nn hη_pos.le hη_pos.le
    hD1_bd (fun v p => ((hs_loc v).1 p).1)
    (fun v => ((hs_loc v).2.1 q1 hq1_sq hq1_so3 hw1_bd).1)
    (fun v p hp => ((hs_loc v).2.1 q1 hq1_sq hq1_so3 hw1_bd).2 p hp)
    (fun P => by rw [hW1_eq]; exact hs_t1 P)
    hD2_bd (fun v qv => ((hs_loc v).1 qv).2)
    (fun v qv => (hs_loc v).2.2 q2 hq2_sq hw2_bd qv)
    (fun Q => by rw [hW2_eq]; exact hs_t2 Q)
    hsmall
  refine ⟨hε_le, ?_, ?_, ω, hω, ?_⟩
  · have htr := hptr_res.2.1; dsimp only [ε]; linarith only [htr, herr2_le, he_net_pos]
  · refine opNormBoundGen_mono hptr_res.2.2.2 ?_; dsimp only [ε]; linarith only [hptr_le, he_net_pos]
  · refine opNormBoundGen_mono hfilt_bd ?_
    set e1 := (1 + max (5 : ℝ) (16 * max (1 : ℝ) ((4 : ℝ) / 2)) * Real.sqrt ε_loc) ^ N *
      (1 + max (5 : ℝ) (16 * max (1 : ℝ) ((4 : ℝ) / 2)) * Real.sqrt δ₀) ^ Fintype.card (Fin mE) - 1 +
      (4 ^ N : ℝ) * Real.sqrt (η / (2 ^ N : ℝ))
    set e2 := (1 + ε_loc) ^ N * (1 + (max (1 : ℝ) ((4 : ℝ) / 2)) ^ 2 * δ₀) ^ Fintype.card (Fin mE) - 1 +
      η / (2 ^ N : ℝ)
    have he1_nn : 0 ≤ e1 := by
      have hprod : (1 : ℝ) ≤ (1 + max (5 : ℝ) (16 * max (1 : ℝ) ((4 : ℝ) / 2)) * Real.sqrt ε_loc) ^ N *
          (1 + max (5 : ℝ) (16 * max (1 : ℝ) ((4 : ℝ) / 2)) * Real.sqrt δ₀) ^ Fintype.card (Fin mE) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ (by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ max 5 (16 * max 1 (4 / 2))) (Real.sqrt_nonneg ε_loc)]))
          (one_le_pow₀ (by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ max 5 (16 * max 1 (4 / 2))) (Real.sqrt_nonneg δ₀)]))
      have hsq : 0 ≤ (4 ^ N : ℝ) * Real.sqrt (η / (2 ^ N : ℝ)) := by positivity
      dsimp only [e1]; linarith only [hprod, hsq]
    have he1_sq : e1 ^ 2 ≤ e_net := by
      calc e1 ^ 2 ≤ (3 * e_net) ^ 2 := pow_le_pow_left₀ he1_nn herr1_le 2
        _ = (9 * e_net) * e_net := by ring
        _ ≤ 1 * e_net := mul_le_mul_of_nonneg_right (by linarith only [he_net_384]) he_net_pos.le
        _ = e_net := one_mul _
    dsimp only [ε]; linarith only [herr1_le, herr2_le, he1_sq, he_net_pos]

/-! ### Structural & Contraction-Factorization Properties of `pairExtEdges m d1 d2 halfLen` -/

private lemma pairExtEdges_length (m d1 d2 halfLen : ℕ) :
    (pairExtEdges m d1 d2 halfLen).length = 1 + (d1 - 1) + (d2 - 1) := by
  unfold pairExtEdges; simp; omega

private lemma pairExtEdges_getElem (m d1 d2 halfLen : ℕ) {k : ℕ}
    (hk : k < (pairExtEdges m d1 d2 halfLen).length) :
    (pairExtEdges m d1 d2 halfLen)[k]'hk =
      if k = 0 then (0, 1, m)
      else if k < 1 + (d1 - 1) then (0, 2 + (k - 1), 2 * halfLen)
      else (1, 2 + (d1 - 1) + (k - 1 - (d1 - 1)), 2 * halfLen) := by
  unfold pairExtEdges at hk ⊢
  by_cases h0 : k = 0
  · subst h0; simp
  · rw [ite_eq_right h0]
    by_cases hL : k < 1 + (d1 - 1)
    · rw [ite_eq_left hL, List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp
    · rw [ite_eq_right hL, List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range, List.length_append, List.length_cons,
        List.length_nil, List.length_map, List.length_range]
      congr 1; congr 1; omega

private lemma pairExtEdges_valid {m d1 d2 halfLen L : ℕ}
    (hm_lo : L ≤ m) (hm_hi : m ≤ 2 * L) (hh_lo : L ≤ 2 * halfLen) (hh_hi : 2 * halfLen ≤ 2 * L) :
    let Np := 2 + (d1 - 1) + (d2 - 1)
    ∀ e ∈ pairExtEdges m d1 d2 halfLen,
      e.1 < Np ∧ e.2.1 < Np ∧ e.1 ≠ e.2.1 ∧ L ≤ e.2.2 ∧ e.2.2 ≤ 2 * L := by
  intro Np e he
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  have hlen := pairExtEdges_length m d1 d2 halfLen
  rw [pairExtEdges_getElem m d1 d2 halfLen hk]
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [Np] <;> omega

private lemma pairExtEdges_deg_card {m d1 d2 halfLen L : ℕ}
    (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (hm_lo : L ≤ m) (hm_hi : m ≤ 2 * L) (hh_lo : L ≤ 2 * halfLen) (hh_hi : 2 * halfLen ≤ 2 * L) :
    let Np := 2 + (d1 - 1) + (d2 - 1)
    let es := pairExtEdges m d1 d2 halfLen
    let hv := pairExtEdges_valid (d1 := d1) (d2 := d2) hm_lo hm_hi hh_lo hh_hi
    let src : Fin es.length → Fin Np := fun e => ⟨(es[e.val]'e.isLt).1, (hv _ (List.getElem_mem e.isLt)).1⟩
    let dst : Fin es.length → Fin Np := fun e => ⟨(es[e.val]'e.isLt).2.1, (hv _ (List.getElem_mem e.isLt)).2.1⟩
    Fintype.card (Inc src dst ⟨0, by dsimp [Np]; omega⟩) = d1 ∧
    Fintype.card (Inc src dst ⟨1, by dsimp [Np]; omega⟩) = d2 ∧
    (∀ w : Fin Np, 2 ≤ w.val →
      ∃ e : Fin es.length, 1 ≤ e.val ∧ ∃ hd : dst e = w,
        (∀ p : Inc src dst w, p = ⟨(e, true), hd⟩)) := by
  intro Np es hv src dst
  have hlen : es.length = 1 + (d1 - 1) + (d2 - 1) := pairExtEdges_length m d1 d2 halfLen
  have hsrc : ∀ e : Fin es.length, (src e).val =
      if e.val = 0 then 0 else if e.val < 1 + (d1 - 1) then 0 else 1 := fun e => by
    dsimp [src, es]; rw [pairExtEdges_getElem]; split_ifs <;> rfl
  have hdst : ∀ e : Fin es.length, (dst e).val =
      if e.val = 0 then 1
      else if e.val < 1 + (d1 - 1) then 2 + (e.val - 1)
      else 2 + (d1 - 1) + (e.val - 1 - (d1 - 1)) := fun e => by
    dsimp [dst, es]; rw [pairExtEdges_getElem]; split_ifs <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · -- `card (Inc src dst 0) = d1`: bijection with `Fin d1` (`k ↦ (⟨k, _⟩, false)`)
    let e0 : Fin d1 ≃ Inc src dst ⟨0, by dsimp [Np]; omega⟩ :=
      { toFun := fun k => ⟨(⟨k.val, by omega⟩, false), Fin.ext (by
          have := k.isLt
          change (src ⟨k.val, by omega⟩).val = 0
          rw [hsrc]; dsimp only; split_ifs <;> omega)⟩
        invFun := fun ⟨⟨e, b⟩, hb⟩ =>
          ⟨e.val, by
            cases b
            · have hs := congrArg Fin.val hb
              change (src e).val = 0 at hs; rw [hsrc] at hs; split_ifs at hs <;> omega
            · have hd := congrArg Fin.val hb
              change (dst e).val = 0 at hd; rw [hdst] at hd; split_ifs at hd <;> omega⟩
        left_inv := fun k => Fin.ext rfl
        right_inv := fun ⟨⟨e, b⟩, hb⟩ => by
          cases b
          · rfl
          · exfalso; have hd := congrArg Fin.val hb
            change (dst e).val = 0 at hd; rw [hdst] at hd; split_ifs at hd <;> omega }
    rw [← Fintype.card_congr e0, Fintype.card_fin]
  · -- `card (Inc src dst 1) = d2`: bijection with `Fin d2` (`0 ↦ (0, true)`, `j+1 ↦ (1+(d1-1)+j, false)`)
    let e1 : Fin d2 ≃ Inc src dst ⟨1, by dsimp [Np]; omega⟩ :=
      { toFun := fun k =>
          if hk : k.val = 0 then
            ⟨(⟨0, by omega⟩, true), Fin.ext (by
              change (dst ⟨0, by omega⟩).val = 1; rw [hdst]; simp)⟩
          else
            ⟨(⟨1 + (d1 - 1) + (k.val - 1), by omega⟩, false), Fin.ext (by
              have := k.isLt
              change (src ⟨1 + (d1 - 1) + (k.val - 1), by omega⟩).val = 1
              rw [hsrc]; dsimp only; split_ifs <;> omega)⟩
        invFun := fun ⟨⟨e, b⟩, hb⟩ =>
          if h0 : e.val = 0 then ⟨0, by omega⟩
          else ⟨e.val - (d1 - 1), by
            cases b
            · have hs := congrArg Fin.val hb
              change (src e).val = 1 at hs; rw [hsrc] at hs; split_ifs at hs; omega
            · have hd := congrArg Fin.val hb
              change (dst e).val = 1 at hd; rw [hdst] at hd; split_ifs at hd <;> omega⟩
        left_inv := fun k => by
          apply Fin.ext; dsimp only
          by_cases hk : k.val = 0
          · simp only [hk, ↓reduceDIte]
          · simp only [hk, ↓reduceDIte, show 1 + (d1 - 1) + (k.val - 1) ≠ 0 by omega]; omega
        right_inv := fun ⟨⟨e, b⟩, hb⟩ => by
          cases b
          · have hs := congrArg Fin.val hb
            change (src e).val = 1 at hs; rw [hsrc] at hs
            have he0 : e.val ≠ 0 := by intro h; simp [h] at hs
            have hege : ¬ e.val < 1 + (d1 - 1) := by intro h; simp [he0, h] at hs
            have hk_ne : e.val - (d1 - 1) ≠ 0 := by omega
            dsimp only; simp only [he0, ↓reduceDIte, hk_ne]
            exact Subtype.ext (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
          · have hd := congrArg Fin.val hb
            change (dst e).val = 1 at hd; rw [hdst] at hd
            have he0 : e.val = 0 := by split_ifs at hd <;> omega
            dsimp only; simp only [he0, ↓reduceDIte]
            exact Subtype.ext (Prod.ext (Fin.ext (by dsimp; omega)) rfl) }
    rw [← Fintype.card_congr e1, Fintype.card_fin]
  · -- For `w ≥ 2`, unique incident edge `e = w - 1` (`dst e = w`, `side = true`)!
    intro w hw2
    let e : Fin es.length := ⟨w.val - 1, by have := w.isLt; dsimp [Np] at this; omega⟩
    have he1 : 1 ≤ e.val := by dsimp [e]; omega
    have hedst : dst e = w := by
      apply Fin.ext; rw [hdst]; dsimp [e]; split_ifs <;> omega
    refine ⟨e, he1, hedst, fun ⟨⟨e', b'⟩, hb'⟩ => ?_⟩
    cases b'
    · exfalso; have hs := congrArg Fin.val hb'
      change (src e').val = w.val at hs; rw [hsrc] at hs; split_ifs at hs <;> omega
    · have hd := congrArg Fin.val hb'
      change (dst e').val = w.val at hd; rw [hdst] at hd
      have heq : e' = e := Fin.ext (by dsimp [e]; split_ifs at hd <;> omega)
      subst heq; rfl

/-- Exact factorization of `contractNet` on `pairExtEdges m d1 d2 halfLen` (`x e = decide (e.val = 0)`):
    all edges `e ≥ 1` are CUT (`outerR w_half w_half`), so `contractNet` factors into `contractPair`
    on `{0, 1}` times the product of leaf contractions `evalTensor (T w (P w)) (fun _ => w_half)`! -/
private lemma pairExt_contractNet_eq_mul_leaves {H : Type*} [Fintype H] [DecidableEq H]
    {m d1 d2 halfLen L : ℕ} (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (hm_lo : L ≤ m) (hm_hi : m ≤ 2 * L) (hh_lo : L ≤ 2 * halfLen) (hh_hi : 2 * halfLen ≤ 2 * L)
    (W0 : Matrix H H ℝ) (w_half : H → ℝ) :
    let Np := 2 + (d1 - 1) + (d2 - 1)
    let es := pairExtEdges m d1 d2 halfLen
    let hv := pairExtEdges_valid (d1 := d1) (d2 := d2) hm_lo hm_hi hh_lo hh_hi
    let src : Fin es.length → Fin Np := fun e => ⟨(es[e.val]'e.isLt).1, (hv _ (List.getElem_mem e.isLt)).1⟩
    let dst : Fin es.length → Fin Np := fun e => ⟨(es[e.val]'e.isLt).2.1, (hv _ (List.getElem_mem e.isLt)).2.1⟩
    let W : Fin es.length → Matrix H H ℝ := fun e => if e.val = 0 then W0 else NetworkContraction.outerR w_half w_half
    ∀ (T : ∀ v : Fin Np, (Inc src dst v → H) → ℂ),
      have he0_lt : 0 < es.length := by rw [pairExtEdges_length]; omega
      have hsrc0 : src ⟨0, he0_lt⟩ = ⟨0, by dsimp [Np]; omega⟩ := by
        apply Fin.ext; dsimp [src, es]; rw [pairExtEdges_getElem]; simp
      have hdst0 : dst ⟨0, he0_lt⟩ = ⟨1, by dsimp [Np]; omega⟩ := by
        apply Fin.ext; dsimp [dst, es]; rw [pairExtEdges_getElem]; simp
      NetworkContraction.contractNet src dst T W =
        NetworkContraction.contractPair
          (T ⟨0, by dsimp [Np]; omega⟩) (T ⟨1, by dsimp [Np]; omega⟩)
          ⟨(⟨0, he0_lt⟩, false), hsrc0⟩ ⟨(⟨0, he0_lt⟩, true), hdst0⟩
          W0 (fun _ => w_half) (fun _ => w_half) *
        ∏ w ∈ Finset.univ.filter (fun v : Fin Np => 2 ≤ v.val),
          NetworkContraction.evalTensor (T w) (fun _ => w_half) := by
  intro Np es hv src dst W T he0_lt hsrc0 hdst0
  have hlen : es.length = 1 + (d1 - 1) + (d2 - 1) := pairExtEdges_length m d1 d2 halfLen
  have hdeg_all := pairExtEdges_deg_card hd1 hd2 hm_lo hm_hi hh_lo hh_hi
  have hsrc : ∀ e : Fin es.length, (src e).val =
      if e.val = 0 then 0 else if e.val < 1 + (d1 - 1) then 0 else 1 := fun e => by
    dsimp [src, es]; rw [pairExtEdges_getElem]; split_ifs <;> rfl
  have hdst : ∀ e : Fin es.length, (dst e).val =
      if e.val = 0 then 1
      else if e.val < 1 + (d1 - 1) then 2 + (e.val - 1)
      else 2 + (d1 - 1) + (e.val - 1 - (d1 - 1)) := fun e => by
    dsimp [dst, es]; rw [pairExtEdges_getElem]; split_ifs <;> rfl
  set v0 : Fin Np := ⟨0, by dsimp [Np]; omega⟩
  set v1 : Fin Np := ⟨1, by dsimp [Np]; omega⟩
  set e0 : Fin es.length := ⟨0, he0_lt⟩
  set p0 : Inc src dst v0 := ⟨(e0, false), hsrc0⟩
  set p1 : Inc src dst v1 := ⟨(e0, true), hdst0⟩
  -- Bijection between edge-endpoint history configs `η : Fin es.length → H × H` and vertex-star configs
  -- `(gu, gw, gl)` where `gu : Inc src dst v0 → H`, `gw : Inc src dst v1 → H`, `gl : ∀ w ≥ 2, H`!
  let LVert := {w : Fin Np // 2 ≤ w.val}
  let toCfg : (Fin es.length → H × H) → (Inc src dst v0 → H) × (Inc src dst v1 → H) × (LVert → H) :=
    fun η =>
      (fun p => if p.1.2 then (η p.1.1).2 else (η p.1.1).1,
       fun p => if p.1.2 then (η p.1.1).2 else (η p.1.1).1,
       fun w => (η ⟨w.1.val - 1, by have := w.1.isLt; have := w.2; dsimp [Np] at this; omega⟩).2)
  let ofCfg : (Inc src dst v0 → H) × (Inc src dst v1 → H) × (LVert → H) → (Fin es.length → H × H) :=
    fun ⟨gu, gw, gl⟩ e =>
      if he0 : e.val = 0 then
        (gu p0, gw p1)
      else if hL : e.val < 1 + (d1 - 1) then
        (gu ⟨(e, false), Fin.ext (by change (src e).val = 0; rw [hsrc]; simp [he0, hL])⟩,
         gl ⟨⟨2 + (e.val - 1), by dsimp [Np]; omega⟩, by dsimp; omega⟩)
      else
        (gw ⟨(e, false), Fin.ext (by change (src e).val = 1; rw [hsrc]; simp [he0, hL])⟩,
         gl ⟨⟨2 + (d1 - 1) + (e.val - 1 - (d1 - 1)), by have := e.isLt; dsimp [Np]; omega⟩, by dsimp; omega⟩)
  let eCfg : (Fin es.length → H × H) ≃ (Inc src dst v0 → H) × (Inc src dst v1 → H) × (LVert → H) :=
    { toFun := toCfg
      invFun := ofCfg
      left_inv := fun η => funext fun e => by
        dsimp only [ofCfg, toCfg]
        by_cases he0 : e.val = 0
        · rw [dite_eq_left he0]
          have heq : e0 = e := Fin.ext he0.symm
          subst heq; rfl
        · rw [dite_eq_right he0]
          by_cases hL : e.val < 1 + (d1 - 1)
          · rw [dite_eq_left hL]
            refine Prod.ext rfl (congrArg (fun k : Fin es.length => (η k).2) (Fin.ext (by dsimp; omega)))
          · rw [dite_eq_right hL]
            refine Prod.ext rfl (congrArg (fun k : Fin es.length => (η k).2) (Fin.ext (by dsimp; omega)))
      right_inv := fun ⟨gu, gw, gl⟩ => by
        refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) (funext fun w => ?_))
        · rcases p with ⟨⟨e, b⟩, hb⟩
          cases b
          · have hs := congrArg Fin.val hb; change (src e).val = 0 at hs; rw [hsrc] at hs
            dsimp only [toCfg, ofCfg]; simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases he0 : e.val = 0
            · rw [dite_eq_left he0]
              have hp : p0 = ⟨(e, false), hb⟩ := Subtype.ext (Prod.ext (Fin.ext (by dsimp [p0, e0]; omega)) rfl)
              rw [hp]
            · have hL : e.val < 1 + (d1 - 1) := by
                by_contra hnot
                rw [ite_eq_right he0, ite_eq_right hnot] at hs
                omega
              rw [dite_eq_right he0, dite_eq_left hL]
          · exfalso; have hd := congrArg Fin.val hb; change (dst e).val = 0 at hd; rw [hdst] at hd
            split_ifs at hd <;> omega
        · rcases p with ⟨⟨e, b⟩, hb⟩
          cases b
          · have hs := congrArg Fin.val hb; change (src e).val = 1 at hs; rw [hsrc] at hs
            have he0 : e.val ≠ 0 := by intro h; simp [h] at hs
            have hL : ¬ e.val < 1 + (d1 - 1) := by intro h; simp [he0, h] at hs
            dsimp only [toCfg, ofCfg]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [dite_eq_right he0, dite_eq_right hL]
          · have hd := congrArg Fin.val hb; change (dst e).val = 1 at hd; rw [hdst] at hd
            have he0 : e.val = 0 := by split_ifs at hd <;> omega
            dsimp only [toCfg, ofCfg]; simp only [↓reduceIte, dite_eq_left he0]
            have hp : p1 = ⟨(e, true), hb⟩ := Subtype.ext (Prod.ext (Fin.ext (by dsimp [p1, e0]; omega)) rfl)
            rw [hp]
        · dsimp only [toCfg, ofCfg]
          have hw2 := w.2
          have he0 : ¬ (w.1.val - 1 = 0) := by omega
          rw [dite_eq_right he0]
          by_cases hL : w.1.val - 1 < 1 + (d1 - 1)
          · rw [dite_eq_left hL]
            refine congrArg gl (Subtype.ext (Fin.ext (by dsimp; omega)))
          · rw [dite_eq_right hL]
            refine congrArg gl (Subtype.ext (Fin.ext (by dsimp; omega))) }
  unfold NetworkContraction.contractNet
  rw [← eCfg.symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  -- Evaluate each summand in terms of `(gu, gw, gl)`!
  have hterm : ∀ (gu : Inc src dst v0 → H) (gw : Inc src dst v1 → H) (gl : LVert → H),
      (∏ v : Fin Np, T v (NetworkContraction.restrictAt src dst (eCfg.symm (gu, gw, gl)) v)) *
        (∏ e : Fin es.length, ((W e (eCfg.symm (gu, gw, gl) e).1 (eCfg.symm (gu, gw, gl) e).2 : ℝ) : ℂ)) =
      (T v0 gu * T v1 gw * ((W0 (gu p0) (gw p1) : ℝ) : ℂ) *
        (∏ p ∈ Finset.univ.erase p0, ((w_half (gu p) : ℝ) : ℂ)) *
        (∏ p ∈ Finset.univ.erase p1, ((w_half (gw p) : ℝ) : ℂ))) *
      (∏ w : LVert,
        T w.1 (fun _ => gl w) * ((w_half (gl w) : ℝ) : ℂ)) := by
    intro gu gw gl
    set η := eCfg.symm (gu, gw, gl)
    have hη_cfg : toCfg η = (gu, gw, gl) := eCfg.apply_symm_apply (gu, gw, gl)
    have hrest0 : NetworkContraction.restrictAt src dst η v0 = gu := by
      funext p; exact congrFun (congrArg Prod.fst hη_cfg) p
    have hrest1 : NetworkContraction.restrictAt src dst η v1 = gw := by
      funext p; exact congrFun (congrArg (fun x => x.2.1) hη_cfg) p
    have hrestw : ∀ w : LVert, NetworkContraction.restrictAt src dst η w.1 = fun _ => gl w := fun w => by
      funext p
      obtain ⟨ew, hew1, hewdst, huniq⟩ := hdeg_all.2.2 w.1 w.2
      rw [huniq p]
      have hglw : (η ⟨w.1.val - 1, by have := w.1.isLt; have := w.2; dsimp [Np] at this; omega⟩).2 = gl w :=
        congrFun (congrArg (fun x => x.2.2) hη_cfg) w
      have hew_eq : ew = ⟨w.1.val - 1, by have := w.1.isLt; have := w.2; have hles := pairExtEdges_length m d1 d2 halfLen; dsimp [Np] at this; omega⟩ := by
        apply Fin.ext
        change ew.val = w.1.val - 1
        have hd : (dst ew).val = w.1.val := congrArg Fin.val hewdst
        rw [hdst] at hd
        have hw2 := w.2
        split_ifs at hd <;> omega
      simpa [NetworkContraction.restrictAt, hew_eq] using hglw
    -- Split `∏ v : Fin Np` into `v0`, `v1`, and `LVert`!
    have hprod_v : ∏ v : Fin Np, T v (NetworkContraction.restrictAt src dst η v) =
        T v0 gu * T v1 gw * ∏ w : LVert, T w.1 (fun _ => gl w) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v0)]
      have hv1_mem : v1 ∈ (Finset.univ : Finset (Fin Np)).erase v0 :=
        Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [v0, v1] at this, Finset.mem_univ v1⟩
      rw [← Finset.mul_prod_erase _ _ hv1_mem, ← mul_assoc, hrest0, hrest1]
      congr 1
      have hset : ((Finset.univ : Finset (Fin Np)).erase v0).erase v1 =
          Finset.univ.filter (fun v : Fin Np => 2 ≤ v.val) := by
        ext v; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_filter, true_and, and_true]
        constructor
        · rintro ⟨h1, h0⟩
          have hv0 : v.val ≠ 0 := fun h => h0 (Fin.ext h)
          have hv1 : v.val ≠ 1 := fun h => h1 (Fin.ext h)
          omega
        · intro h2
          exact ⟨fun h => by have := congrArg Fin.val h; dsimp [v1] at this; omega,
                 fun h => by have := congrArg Fin.val h; dsimp [v0] at this; omega⟩
      rw [hset]
      refine Finset.prod_bij (fun v hv => (⟨v, (Finset.mem_filter.mp hv).2⟩ : LVert))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun w _ => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩)
        (fun v hv => by rw [hrestw ⟨v, (Finset.mem_filter.mp hv).2⟩])
    -- Split `∏ e : Fin es.length` into `e0` and `e ≥ 1`!
    have hprod_e : ∏ e : Fin es.length, ((W e (η e).1 (η e).2 : ℝ) : ℂ) =
        ((W0 (gu p0) (gw p1) : ℝ) : ℂ) *
        (∏ p ∈ Finset.univ.erase p0, ((w_half (gu p) : ℝ) : ℂ)) *
        (∏ p ∈ Finset.univ.erase p1, ((w_half (gw p) : ℝ) : ℂ)) *
        (∏ w : LVert, ((w_half (gl w) : ℝ) : ℂ)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e0)]
      have he0_val : ((W e0 (η e0).1 (η e0).2 : ℝ) : ℂ) = ((W0 (gu p0) (gw p1) : ℝ) : ℂ) := by
        have h1 : η e0 = (gu p0, gw p1) := by dsimp [η, eCfg, ofCfg, e0]
        rw [h1]; simp [W, e0]
      rw [he0_val]
      have her_split : ∏ e ∈ (Finset.univ : Finset (Fin es.length)).erase e0, ((W e (η e).1 (η e).2 : ℝ) : ℂ) =
          (∏ e ∈ (Finset.univ : Finset (Fin es.length)).erase e0, ((w_half (η e).1 : ℝ) : ℂ)) *
          (∏ e ∈ (Finset.univ : Finset (Fin es.length)).erase e0, ((w_half (η e).2 : ℝ) : ℂ)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun e he => ?_
        have hne : e.val ≠ 0 := fun h => (Finset.mem_erase.mp he).1 (Fin.ext h)
        simp [W, hne, NetworkContraction.outerR, Complex.ofReal_mul]
      rw [her_split]
      -- Right endpoints of `e ∈ univ.erase e0` biject with `w : LVert`!
      have hR_eq : ∏ e ∈ (Finset.univ : Finset (Fin es.length)).erase e0, ((w_half (η e).2 : ℝ) : ℂ) =
          ∏ w : LVert, ((w_half (gl w) : ℝ) : ℂ) := by
        refine Finset.prod_bij
          (fun e he => (⟨⟨e.val + 1, by have := e.isLt; dsimp [Np]; omega⟩, by
            have hne : e.val ≠ 0 := fun h => (Finset.mem_erase.mp he).1 (Fin.ext h); dsimp; omega⟩ : LVert))
          (fun _ _ => Finset.mem_univ _)
          (fun e₁ _ e₂ _ h => Fin.ext (by have := congrArg (fun x : LVert => x.1.val) h; dsimp at this; omega))
          (fun w _ => ⟨⟨w.1.val - 1, by have := w.1.isLt; have := w.2; dsimp [Np] at this; omega⟩,
            Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; change w.1.val - 1 = 0 at this; have := w.2; omega, Finset.mem_univ _⟩,
            Subtype.ext (Fin.ext (by have := w.2; dsimp; omega))⟩)
          (fun e he => by
            have hne : e.val ≠ 0 := fun h => (Finset.mem_erase.mp he).1 (Fin.ext h)
            have hgl := congrFun (congrArg (fun x => x.2.2) hη_cfg)
              ⟨⟨e.val + 1, by have := e.isLt; dsimp [Np]; omega⟩, by dsimp; omega⟩
            dsimp only [toCfg] at hgl
            have he_eq : (⟨e.val + 1 - 1, by have := e.isLt; dsimp [Np]; omega⟩ : Fin es.length) = e :=
              Fin.ext (by change e.val + 1 - 1 = e.val; omega)
            rw [he_eq] at hgl; rw [hgl])
      -- Left endpoints of `e ∈ univ.erase e0` split into `e < 1 + (d1 - 1)` (= `univ.erase p0`) and `≥` (= `univ.erase p1`)!
      have hL_eq : ∏ e ∈ (Finset.univ : Finset (Fin es.length)).erase e0, ((w_half (η e).1 : ℝ) : ℂ) =
          (∏ p ∈ Finset.univ.erase p0, ((w_half (gu p) : ℝ) : ℂ)) *
          (∏ p ∈ Finset.univ.erase p1, ((w_half (gw p) : ℝ) : ℂ)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.univ : Finset (Fin es.length)).erase e0)
          (fun e : Fin es.length => e.val < 1 + (d1 - 1))]
        refine congrArg₂ (· * ·) ?_ ?_
        · refine Finset.prod_bij
            (fun e he => (⟨(e, false), Fin.ext (by
              have hne : e.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp he).1).1 (Fin.ext h)
              change (src e).val = 0; rw [hsrc]; simp [hne, (Finset.mem_filter.mp he).2])⟩ : Inc src dst v0))
            (fun e he => Finset.mem_erase.mpr ⟨fun h => by
              have := congrArg (fun x : Inc src dst v0 => x.1.1) h
              exact (Finset.mem_erase.mp (Finset.mem_filter.mp he).1).1 this, Finset.mem_univ _⟩)
            (fun e₁ _ e₂ _ h => congrArg (fun x : Inc src dst v0 => x.1.1) h)
            (fun p hp => by
              rcases p with ⟨⟨e, b⟩, hb⟩
              cases b
              · have hne : e ≠ e0 := fun h => by
                  apply (Finset.mem_erase.mp hp).1; subst h; rfl
                have hs := congrArg Fin.val hb; change (src e).val = 0 at hs; rw [hsrc] at hs
                have hne0 : e.val ≠ 0 := fun h => hne (Fin.ext h)
                have hlt : e.val < 1 + (d1 - 1) := by split_ifs at hs <;> omega
                exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hlt⟩, rfl⟩
              · exfalso; have hd := congrArg Fin.val hb; change (dst e).val = 0 at hd; rw [hdst] at hd
                split_ifs at hd <;> omega)
            (fun e he => by
              have hne : e.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp he).1).1 (Fin.ext h)
              have hgu := congrFun (congrArg Prod.fst hη_cfg)
                ⟨(e, false), Fin.ext (by change (src e).val = 0; rw [hsrc]; simp [hne, (Finset.mem_filter.mp he).2])⟩
              simpa [toCfg] using congrArg (fun x => ((w_half x : ℝ) : ℂ)) hgu)
        · refine Finset.prod_bij
            (fun e he => (⟨(e, false), Fin.ext (by
              have hne : e.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp he).1).1 (Fin.ext h)
              change (src e).val = 1; rw [hsrc]; simp [hne, (Finset.mem_filter.mp he).2])⟩ : Inc src dst v1))
            (fun e _ => Finset.mem_erase.mpr ⟨fun h => by
              have := congrArg (fun x : Inc src dst v1 => x.1.2) h; simp [p1] at this, Finset.mem_univ _⟩)
            (fun e₁ _ e₂ _ h => congrArg (fun x : Inc src dst v1 => x.1.1) h)
            (fun p hp => by
              rcases p with ⟨⟨e, b⟩, hb⟩
              cases b
              · have hs := congrArg Fin.val hb; change (src e).val = 1 at hs; rw [hsrc] at hs
                have hne0 : e.val ≠ 0 := by intro h; simp [h] at hs
                have hge : ¬ e.val < 1 + (d1 - 1) := by intro h; simp [hne0, h] at hs
                exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hne0 (congrArg Fin.val h), Finset.mem_univ _⟩, hge⟩, rfl⟩
              · exfalso; have hd := congrArg Fin.val hb; change (dst e).val = 1 at hd; rw [hdst] at hd
                have h0 : e.val = 0 := by split_ifs at hd <;> omega
                apply (Finset.mem_erase.mp hp).1; exact Subtype.ext (Prod.ext (Fin.ext h0) rfl))
            (fun e he => by
              have hne : e.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp he).1).1 (Fin.ext h)
              have hgw := congrFun (congrArg (fun x => x.2.1) hη_cfg)
                ⟨(e, false), Fin.ext (by change (src e).val = 1; rw [hsrc]; simp [hne, (Finset.mem_filter.mp he).2])⟩
              simpa [toCfg] using congrArg (fun x => ((w_half x : ℝ) : ℂ)) hgw)
      rw [hL_eq, hR_eq]; ring
    rw [hprod_v, hprod_e, Finset.prod_mul_distrib]; ring
  simp_rw [hterm]
  have hgl_sum : ∑ gl : LVert → H, ∏ w : LVert, T w.1 (fun _ => gl w) * ((w_half (gl w) : ℝ) : ℂ) =
      ∏ w ∈ Finset.univ.filter (fun v : Fin Np => 2 ≤ v.val),
        NetworkContraction.evalTensor (T w) (fun _ => w_half) := by
    rw [← Fintype.prod_sum (fun (w : LVert) (x : H) => T w.1 (fun _ => x) * ((w_half x : ℝ) : ℂ))]
    symm
    refine Finset.prod_bij (fun v hv => (⟨v, (Finset.mem_filter.mp hv).2⟩ : LVert))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun w _ => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩)
      (fun v hv => ?_)
    obtain ⟨ew, _, hewdst, huniq⟩ := hdeg_all.2.2 v (Finset.mem_filter.mp hv).2
    let p_w : Inc src dst v := ⟨(ew, true), hewdst⟩
    have huniv : (Finset.univ : Finset (Inc src dst v)) = {p_w} := by
      ext p; simp only [Finset.mem_univ, true_iff]; exact Finset.mem_singleton.mpr (huniq p)
    let e_const : (Inc src dst v → H) ≃ H :=
      { toFun := fun f => f p_w
        invFun := fun x _ => x
        left_inv := fun f => funext fun p => by rw [huniq p]
        right_inv := fun _ => rfl }
    unfold NetworkContraction.evalTensor
    rw [← e_const.symm.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [huniv, Finset.prod_singleton]; rfl
  simp_rw [← Finset.mul_sum, hgl_sum, ← Finset.sum_mul]
  rfl

/-- Helper: given finite types `I₁, I₂` of the same cardinality and distinguished points `p₁, p₂`,
    there exists a bijection `φ : I₁ ≃ I₂` sending `p₁ ↦ p₂`. -/
private lemma exists_equiv_map_point {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] (hcard : Fintype.card I₁ = Fintype.card I₂)
    (p₁ : I₁) (p₂ : I₂) :
    ∃ φ : I₁ ≃ I₂, φ p₁ = p₂ := by
  have hsub_card : Fintype.card {x : I₁ // x ≠ p₁} = Fintype.card {y : I₂ // y ≠ p₂} := by
    have h1 : Fintype.card {x : I₁ // x = p₁} = 1 := Fintype.card_unique
    have h2 : Fintype.card {y : I₂ // y = p₂} = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1, h2, hcard]
  obtain ⟨ψ⟩ := Fintype.truncEquivOfCardEq hsub_card
  refine ⟨{
    toFun := fun x => if hx : x = p₁ then p₂ else (ψ ⟨x, hx⟩).1
    invFun := fun y => if hy : y = p₂ then p₁ else (ψ.symm ⟨y, hy⟩).1
    left_inv := fun x => by
      dsimp only
      by_cases hx : x = p₁
      · subst hx; simp
      · rw [dite_eq_right hx, dite_eq_right (ψ ⟨x, hx⟩).2]; simp
    right_inv := fun y => by
      dsimp only
      by_cases hy : y = p₂
      · subst hy; simp
      · rw [dite_eq_right hy, dite_eq_right (ψ.symm ⟨y, hy⟩).2]; simp }, by simp⟩

/-! ### Part 5C: Exact Logical Density Matrix `M_log_exact`, `PairCouplingHyp` & Isolated Pair Readout -/

/-- Exact normalized logical Gibbs matrix `M_log_exact hH t = (2^N / Z(t)) · Tr_anc(e^{-t H})`. -/
def M_log_exact {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH : H.IsHermitian) (t : ℝ) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  ((((2 ^ N : ℝ) / partFn hH t : ℝ)) : ℂ) • partialTraceRight (hermExp hH t)

lemma M_log_exact_sub_scalar {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {H : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH : H.IsHermitian) (c t : ℝ)
    (hHc : (H - ((c : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ)).IsHermitian) :
    M_log_exact hHc t = M_log_exact hH t := by
  unfold M_log_exact
  have hexp := PauliCluster.hermExp_sub_scalar hH c t hHc
  have hZ : partFn hHc t = Real.exp (t * c) * partFn hH t := by
    rw [partFn_eq_trace_re hHc t, partFn_eq_trace_re hH t, hexp, Matrix.trace_smul,
      smul_eq_mul, Complex.re_ofReal_mul]
  rw [hexp, PauliCluster.partialTraceRight_smul, hZ, smul_smul, ← Complex.ofReal_mul]
  congr 1; apply congrArg ((↑) : ℝ → ℂ)
  have hpos : 0 < Real.exp (t * c) := Real.exp_pos _
  have hZpos : 0 < partFn hH t := partFn_pos hH t
  field_simp [hpos.ne', hZpos.ne']

lemma M_log_exact_eq_pauli_sum {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {H : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH : H.IsHermitian) (t : ℝ) :
    M_log_exact hH t =
      (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) +
      ((partFn hH t : ℂ)⁻¹) •
        ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0,
          ((pauliStr N P ⊗ₖ (1 : Matrix α α ℂ)) * hermExp hH t).trace • pauliStr N P := by
  have htr_ptr : ∀ P : Fin N → Fin 4,
      (pauliStr N P * partialTraceRight (hermExp hH t)).trace =
        ((pauliStr N P ⊗ₖ (1 : Matrix α α ℂ)) * hermExp hH t).trace := fun P => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceRight, ptraceR,
      Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    symm
    calc ∑ r : Fin (2 ^ N), ∑ a : α, ∑ c : Fin (2 ^ N), ∑ b : α,
            pauliStr N P r c * (if a = b then (1 : ℂ) else 0) * hermExp hH t (c, b) (r, a)
        = ∑ r : Fin (2 ^ N), ∑ a : α, ∑ c : Fin (2 ^ N),
            pauliStr N P r c * hermExp hH t (c, a) (r, a) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro h; exact absurd (Finset.mem_univ a) h
      _ = ∑ r : Fin (2 ^ N), ∑ c : Fin (2 ^ N),
            pauliStr N P r c * ∑ a : α, hermExp hH t (c, a) (r, a) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
  have hdec := NetworkContraction.pauliStr_matrix_decomp (partialTraceRight (hermExp hH t))
  have hZne : (partFn hH t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (partFn_pos hH t).ne'
  have h2ne : (2 ^ N : ℂ) ≠ 0 := pow_ne_zero N (by norm_num)
  have htr0 : ((pauliStr N 0 ⊗ₖ (1 : Matrix α α ℂ)) * hermExp hH t).trace =
      (partFn hH t : ℂ) := by
    rw [pauliStr_zero, Matrix.one_kronecker_one, Matrix.one_mul]
    unfold hermExp partFn
    rw [hermFunGen_trace, Complex.ofReal_sum]
  unfold M_log_exact
  conv_lhs => rw [hdec]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N → Fin 4))]
  simp_rw [htr_ptr]
  rw [htr0, pauliStr_zero, smul_add, smul_smul, Finset.smul_sum, Finset.smul_sum]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun P _ => ?_)
  · have hsc : (((2 ^ N : ℝ) / partFn hH t : ℝ) : ℂ) *
        ((2 ^ N : ℂ)⁻¹ * (partFn hH t : ℂ)) = 1 := by
      push_cast; field_simp [hZne, h2ne]
    rw [hsc, one_smul]
  · rw [smul_smul, smul_smul]; congr 1; push_cast; field_simp [hZne, h2ne]

lemma linearizedOp_eq_M_log_exact_sub {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {H : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH : H.IsHermitian) {B : ℝ} (hB : 0 < B) :
    linearizedOp hH B =
      (((B : ℝ) : ℂ)⁻¹) • (M_log_exact hH B - M_log_exact hH (2 * B)) := by
  have hHs := PauliCluster.shiftedHam_isHermitian hH B
  rw [← M_log_exact_sub_scalar hH (energyShift hH B) B hHs,
      ← M_log_exact_sub_scalar hH (energyShift hH B) (2 * B) hHs]
  have hA2 : hermExp hHs (2 * B) = filterA hH B * filterA hH B := by
    unfold filterA; rw [← hermExp_add, two_mul]
  have hZ1 : partFn hHs B = (2 ^ N : ℝ) * filterRatio hH B := by
    rw [partFn_eq_trace_re hHs B]; unfold filterRatio filterA
    have h2pos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
    field_simp [h2pos.ne']
  have hZ2 : partFn hHs (2 * B) = (2 ^ N : ℝ) * filterRatio hH B := by
    rw [partFn_eq_trace_re hHs (2 * B), hA2, ← PauliCluster.filterA_trace_eq_sq hH hB]
    unfold filterRatio; have h2pos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
    field_simp [h2pos.ne']
  have hr_pos : 0 < filterRatio hH B := by
    have h1 := partFn_pos hHs B
    rw [hZ1] at h1
    exact pos_of_mul_pos_right h1 (by positivity)
  have h2ne : (2 ^ N : ℝ) ≠ 0 := by positivity
  unfold M_log_exact linearizedOp
  change (((B * filterRatio hH B)⁻¹ : ℝ) : ℂ) •
      partialTraceRight (filterA hH B - filterA hH B * filterA hH B) =
    (((B : ℝ) : ℂ)⁻¹) •
      (((((2 ^ N : ℝ) / partFn hHs B : ℝ)) : ℂ) • partialTraceRight (hermExp hHs B) -
       ((((2 ^ N : ℝ) / partFn hHs (2 * B) : ℝ)) : ℂ) • partialTraceRight (hermExp hHs (2 * B)))
  rw [hZ1, hZ2, hA2, PauliCluster.partialTraceRight_sub, ← smul_sub, smul_smul, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul]
  congr 1; apply congrArg ((↑) : ℝ → ℂ)
  field_simp [hB.ne', hr_pos.ne', h2ne]

lemma tendsto_finset_sum_local {ι M : Type*} [DecidableEq ι]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → ℕ → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert x s hxs ih =>
    simp_rw [Finset.sum_insert hxs]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma opNormBoundGen_of_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ → Matrix ι ι ℂ} {M₀ : Matrix ι ι ℂ} {C : ℝ} (hC : 0 ≤ C)
    (htend : ∀ i j : ι, Tendsto (fun s => M s i j) atTop (nhds (M₀ i j)))
    (hbd : ∀ᶠ s : ℕ in atTop, opNormBoundGen (M s) C) :
    opNormBoundGen M₀ C := by
  refine ⟨hC, fun v => ?_⟩
  have hmv : ∀ i : ι, Tendsto (fun s => (M s *ᵥ v) i) atTop (nhds ((M₀ *ᵥ v) i)) := fun i => by
    simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finset_sum_local Finset.univ fun j _ => (htend i j).mul_const (v j)
  have hnsq : Tendsto (fun s => normSqG (M s *ᵥ v)) atTop (nhds (normSqG (M₀ *ᵥ v))) := by
    unfold normSqG
    exact tendsto_finset_sum_local Finset.univ fun i _ =>
      (Complex.continuous_normSq.tendsto _).comp (hmv i)
  exact le_of_tendsto hnsq (hbd.mono fun s hs => hs.2 v)

/-- Odd-parity decay rates `ρ_B(L)` and `ρ_{2B}(L)` at `t = P.B L` and `t = 2 * P.B L`. -/
def Sec6Params.rhoB {h : BaseTraceHyp} (P : Sec6Params h) (L : ℕ) (hL : 2 ≤ L) : ℝ :=
  (wM h (P.B L) (2 * (L / 2)) (by omega)) ^ (((2 * (L / 2) : ℕ) : ℝ)⁻¹)

def Sec6Params.rho2B {h : BaseTraceHyp} (P : Sec6Params h) (L : ℕ) (hL : 2 ≤ L) : ℝ :=
  (wM h (2 * P.B L) (2 * (L / 2)) (by omega)) ^ (((2 * (L / 2) : ℕ) : ℝ)⁻¹)

/-- **Parameterized Single-Wire Isolated Pair Coupling Hypothesis (`PairCouplingHyp`)**:
    Captures the exact output of `SingleWire.single_wire_coupling` for `P : Sec6Params h`,
    decoupling `Section6Core.lean` cleanly from the parallel `SingleWire.lean` formalization. -/
structure PairCouplingHyp (h : BaseTraceHyp) (P : Sec6Params h) where
  L_sw0 : ℕ
  hL_sw0 : max P.L_odd_B P.L_odd_2B ≤ L_sw0
  C_sw : ℝ
  hC_sw : 0 < C_sw
  C_agree : ℝ
  hC_agree : 0 < C_agree
  g_pair : ℝ
  hg_pair : 0 < g_pair
  hagree : ∀ (L : ℕ) (_hL : L_sw0 ≤ L) (k : ℕ), k ≤ 4 * L →
    have hL2 : 2 ≤ L := by have := P.hL_odd_B; have := hL_sw0; omega
    P.rho2B L hL2 ^ k ≤ P.rhoB L hL2 ^ k * Real.exp (C_agree * Real.sqrt (L : ℝ)) ∧
    P.rhoB L hL2 ^ k ≤ P.rho2B L hL2 ^ k * Real.exp (C_agree * Real.sqrt (L : ℝ))
  E_s : ℕ → ℕ → ℕ → ℕ → ℝ
  E_t : ℕ → ℕ → ℕ → ℕ → ℝ
  hpair : ∀ (L m d1 d2 halfLen : ℕ) (_hL : L_sw0 ≤ L)
    (hm_lo : L ≤ m) (_hm_hi : m ≤ 2 * L) (_hd1_lo : 1 ≤ d1) (_hd1_hi : d1 ≤ 3)
    (_hd2_lo : 1 ≤ d2) (_hd2_hi : d2 ≤ 3)
    (hh_lo : L ≤ 2 * halfLen) (_hh_hi : 2 * halfLen ≤ 2 * L),
    have hL2 : 2 ≤ L := by have := P.hL_odd_B; have := hL_sw0; omega
    have hval : ValidSegs 2 (pairSegs m d1 d2 halfLen) :=
      pairSegs_valid (by have := hL2; omega) (by have := hL2; omega)
    let hH := segsActHam_isHermitian 2 (pairSegs m d1 d2 halfLen) hval
    let Es := E_s m d1 d2 halfLen
    let Et := E_t m d1 d2 halfLen
    let J := Et - Es
    P.rhoB L hL2 ^ m * Real.exp (-C_sw * Real.sqrt (L : ℝ)) ≤ |J| ∧
    |J| ≤ P.rhoB L hL2 ^ m * Real.exp (C_sw * Real.sqrt (L : ℝ)) ∧
    (Finset.univ.filter fun i => hH.eigenvalues i = Es).card = 1 ∧
    (Finset.univ.filter fun i => hH.eigenvalues i = Et).card = 3 ∧
    (∀ i, hH.eigenvalues i = Es ∨ hH.eigenvalues i = Et ∨ min Es Et + g_pair ≤ hH.eigenvalues i)

private lemma spinDot_eq_pauli_sum {N : ℕ} {u w : Fin N} (huw : u ≠ w) :
    spinDot N u w = ((4 : ℂ)⁻¹) •
      (pauliStr N (NetworkContraction.embedPairPauli u w 1 1) +
       pauliStr N (NetworkContraction.embedPairPauli u w 2 2) +
       pauliStr N (NetworkContraction.embedPairPauli u w 3 3)) := by
  have h2 : spinDot 2 ⟨0, by omega⟩ ⟨1, by omega⟩ = ((4 : ℂ)⁻¹) •
      (pauliStr 2 (NetworkContraction.embedPairPauli ⟨0, by omega⟩ ⟨1, by omega⟩ 1 1) +
       pauliStr 2 (NetworkContraction.embedPairPauli ⟨0, by omega⟩ ⟨1, by omega⟩ 2 2) +
       pauliStr 2 (NetworkContraction.embedPairPauli ⟨0, by omega⟩ ⟨1, by omega⟩ 3 3)) := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [spinDot, heisenberg, σX, σY, σZ, pauliStr, tensorBit, bitOf, bitFlip, pauli1,
        NetworkContraction.embedPairPauli, Fin.prod_univ_two, Matrix.mul_apply,
        show Nat.testBit 0 1 = false from rfl, show Nat.testBit 1 1 = false from rfl,
        show Nat.testBit 2 1 = true from rfl, show Nat.testBit 3 1 = true from rfl]
  have hemb := NetworkContraction.embedPairOp_spinDot huw
  rw [← hemb, h2, NetworkContraction.embedPairOp_smul, NetworkContraction.embedPairOp_add,
    NetworkContraction.embedPairOp_add, NetworkContraction.embedPairOp_pauliStr,
    NetworkContraction.embedPairOp_pauliStr, NetworkContraction.embedPairOp_pauliStr]
  simp [NetworkContraction.embedPairPauli]

lemma spinDot_trace_zero {N : ℕ} {u w : Fin N} (huw : u ≠ w) :
    (spinDot N u w).trace = 0 := by
  rw [spinDot_eq_pauli_sum huw, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add]
  have htr : ∀ a : Fin 4, a ≠ 0 → (pauliStr N (NetworkContraction.embedPairPauli u w a a)).trace = 0 := fun a ha => by
    have h1 := pauliStr_trace_orthog N (NetworkContraction.embedPairPauli u w a a) 0
    rw [pauliStr_zero, Matrix.mul_one] at h1
    have hne : NetworkContraction.embedPairPauli u w a a ≠ 0 := fun h0 =>
      ha ((NetworkContraction.embedPairPauli_eq_zero_iff huw a a).mp h0).1
    rw [h1, ite_eq_right hne]
  rw [htr 1 (by decide), htr 2 (by decide), htr 3 (by decide)]; simp

private lemma matGroundEnergy_smul_spinDot {N : ℕ} {u w : Fin N} (huw : u ≠ w) (κ : ℝ) :
    matGroundEnergy (((κ : ℝ) : ℂ) • spinDot N u w) = min (-(3 / 4) * κ) ((1 / 4) * κ) := by
  have hH : (((κ : ℝ) : ℂ) • spinDot N u w).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, (spinDot_isHermitian N u w).eq,
      RCLike.star_def, Complex.conj_ofReal]
  have hray_sm : ∀ v : Fin (2 ^ N) → ℂ,
      rayleighG (((κ : ℝ) : ℂ) • spinDot N u w) v = κ * rayleighG (spinDot N u w) v := fun v => by
    unfold rayleighG; rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  -- Two explicit unit witnesses on `Fin (2^N)`: `x_t` with `⟨s_u · s_w⟩ = 1/4`, `x_s` with `⟨s_u · s_w⟩ = -3/4`!
  let idx0 : Fin (2 ^ N) := (PauliCluster.bitsEquiv N).symm (fun _ => 0)
  let idxU : Fin (2 ^ N) := (PauliCluster.bitsEquiv N).symm (Function.update (fun _ => 0) u 1)
  let idxW : Fin (2 ^ N) := (PauliCluster.bitsEquiv N).symm (Function.update (fun _ => 0) w 1)
  have hbit0 : ∀ k : Fin N, bitOf idx0 k = 0 := fun k =>
    congrFun ((PauliCluster.bitsEquiv N).apply_symm_apply (fun _ => 0)) k
  have hbitU : ∀ k : Fin N, bitOf idxU k = if k = u then 1 else 0 := fun k => by
    have h : bitOf idxU k = Function.update (fun _ => (0 : Fin 2)) u 1 k :=
      congrFun ((PauliCluster.bitsEquiv N).apply_symm_apply (Function.update (fun _ => 0) u 1)) k
    rwa [Function.update_apply] at h
  have hbitW : ∀ k : Fin N, bitOf idxW k = if k = w then 1 else 0 := fun k => by
    have h : bitOf idxW k = Function.update (fun _ => (0 : Fin 2)) w 1 k :=
      congrFun ((PauliCluster.bitsEquiv N).apply_symm_apply (Function.update (fun _ => 0) w 1)) k
    rwa [Function.update_apply] at h
  have hneUW : idxU ≠ idxW := fun h => by
    have hu := congrArg (fun x => bitOf x u) h
    rw [hbitU u, hbitW u, ite_eq_left rfl, ite_eq_right huw] at hu; simp at hu
  have hpauli_diag0 : ∀ a : Fin 4,
      pauliStr N (NetworkContraction.embedPairPauli u w a a) idx0 idx0 =
        pauli1 a 0 0 * pauli1 a 0 0 := fun a => by
    simp only [pauliStr, tensorBit, Matrix.of_apply, hbit0]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase (Finset.univ.erase u) _
        (Finset.mem_erase.mpr ⟨Ne.symm huw, Finset.mem_univ w⟩)]
    have hrest : ∏ k ∈ (Finset.univ.erase u).erase w,
        pauli1 (NetworkContraction.embedPairPauli u w a a k) 0 0 = 1 :=
      Finset.prod_eq_one fun k hk => by
        have hkw : k ≠ w := (Finset.mem_erase.mp hk).1
        have hku : k ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [NetworkContraction.embedPairPauli, Function.update_of_ne hku, Function.update_of_ne hkw, pauli1]
    rw [hrest, mul_one]
    simp [NetworkContraction.embedPairPauli, Function.update_of_ne huw]
  have hpauli_UW : ∀ (a : Fin 4) (r c : Fin (2 ^ N)),
      (r = idxU ∨ r = idxW) → (c = idxU ∨ c = idxW) →
      pauliStr N (NetworkContraction.embedPairPauli u w a a) r c =
        pauli1 a (bitOf r u) (bitOf c u) * pauli1 a (bitOf r w) (bitOf c w) := fun a r c hr hc => by
    simp only [pauliStr, tensorBit, Matrix.of_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase (Finset.univ.erase u) _
        (Finset.mem_erase.mpr ⟨Ne.symm huw, Finset.mem_univ w⟩)]
    have hrest : ∏ k ∈ (Finset.univ.erase u).erase w,
        pauli1 (NetworkContraction.embedPairPauli u w a a k) (bitOf r k) (bitOf c k) = 1 :=
      Finset.prod_eq_one fun k hk => by
        have hkw : k ≠ w := (Finset.mem_erase.mp hk).1
        have hku : k ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hr0 : bitOf r k = 0 := by rcases hr with rfl | rfl <;> simp [hbitU, hbitW, hku, hkw]
        have hc0 : bitOf c k = 0 := by rcases hc with rfl | rfl <;> simp [hbitU, hbitW, hku, hkw]
        simp [NetworkContraction.embedPairPauli, Function.update_of_ne hku, Function.update_of_ne hkw, hr0, hc0, pauli1]
    rw [hrest, mul_one]
    simp [NetworkContraction.embedPairPauli, Function.update_of_ne huw]
  let xt : Fin (2 ^ N) → ℂ := Pi.single idx0 1
  have hxt_norm : normSqG xt = 1 := by unfold normSqG xt; simp [Pi.single_apply]
  have hxt_ray : rayleighG (spinDot N u w) xt = 1 / 4 := by
    unfold rayleighG
    have hdot : star xt ⬝ᵥ (spinDot N u w *ᵥ xt) = spinDot N u w idx0 idx0 := by
      simp [xt, dotProduct, mulVec, Pi.single_apply]
    rw [hdot, spinDot_eq_pauli_sum huw]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hpauli_diag0, pauli1]
    norm_num
  let xs : Fin (2 ^ N) → ℂ := (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (Pi.single idxU 1 - Pi.single idxW 1)
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hxs_norm : normSqG xs = 1 := by
    unfold normSqG xs
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_mul, Complex.normSq_inv,
      Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ idxU),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hneUW.symm, Finset.mem_univ idxW⟩)]
    have h0 : ∑ i ∈ (Finset.univ.erase idxU).erase idxW,
        Complex.normSq ((Pi.single idxU (1 : ℂ) : Fin (2 ^ N) → ℂ) i - (Pi.single idxW (1 : ℂ) : Fin (2 ^ N) → ℂ) i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hiw : i ≠ idxW := (Finset.mem_erase.mp hi).1
        have hiu : i ≠ idxU := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [hiu, hiw]
    rw [h0, add_zero]
    simp [hneUW.symm]; norm_num
  have hxs_ray : rayleighG (spinDot N u w) xs = -(3 / 4) := by
    have hdot_gen : ∀ M : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ,
        star xs ⬝ᵥ (M *ᵥ xs) = (2 : ℂ)⁻¹ * (M idxU idxU - M idxU idxW - M idxW idxU + M idxW idxW) := fun M => by
      dsimp only [xs]
      rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc]
      have hst : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp
      rw [hst, hsq2]
      congr 1
      simp only [dotProduct, mulVec, Pi.star_apply, Pi.sub_apply, Pi.single_apply, star_sub]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idxU),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hneUW.symm, Finset.mem_univ idxW⟩)]
      have h0 : ∑ i ∈ (Finset.univ.erase idxU).erase idxW,
          (star (if i = idxU then (1 : ℂ) else 0) - star (if i = idxW then (1 : ℂ) else 0)) *
            ∑ j, M i j * ((if j = idxU then (1 : ℂ) else 0) - if j = idxW then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hiw : i ≠ idxW := (Finset.mem_erase.mp hi).1
          have hiu : i ≠ idxU := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [hiu, hiw]
      rw [h0, add_zero]
      have hinner : ∀ r : Fin (2 ^ N),
          ∑ j : Fin (2 ^ N), M r j * ((if j = idxU then (1 : ℂ) else 0) - if j = idxW then (1 : ℂ) else 0) =
          M r idxU - M r idxW := fun r => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idxU),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hneUW.symm, Finset.mem_univ idxW⟩)]
        have h0' : ∑ j ∈ (Finset.univ.erase idxU).erase idxW,
            M r j * ((if j = idxU then (1 : ℂ) else 0) - if j = idxW then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have hjw : j ≠ idxW := (Finset.mem_erase.mp hj).1
            have hju : j ≠ idxU := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [hju, hjw]
        rw [h0', add_zero]; simp [hneUW, hneUW.symm]; ring
      simp_rw [hinner, hneUW, hneUW.symm]; simp; ring
    unfold rayleighG
    rw [hdot_gen, spinDot_eq_pauli_sum huw]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      hpauli_UW _ idxU idxU (Or.inl rfl) (Or.inl rfl),
      hpauli_UW _ idxU idxW (Or.inl rfl) (Or.inr rfl),
      hpauli_UW _ idxW idxU (Or.inr rfl) (Or.inl rfl),
      hpauli_UW _ idxW idxW (Or.inr rfl) (Or.inr rfl),
      hbitU, hbitW, huw, huw.symm, ↓reduceIte, pauli1]
    norm_num
  apply le_antisymm
  · refine le_min ?_ ?_
    · calc matGroundEnergy (((κ : ℝ) : ℂ) • spinDot N u w)
          ≤ rayleighG (((κ : ℝ) : ℂ) • spinDot N u w) xs := matGroundEnergy_le_rayleighG _ hxs_norm
        _ = -(3 / 4) * κ := by rw [hray_sm, hxs_ray]; ring
    · calc matGroundEnergy (((κ : ℝ) : ℂ) • spinDot N u w)
          ≤ rayleighG (((κ : ℝ) : ℂ) • spinDot N u w) xt := matGroundEnergy_le_rayleighG _ hxt_norm
        _ = (1 / 4) * κ := by rw [hray_sm, hxt_ray]; ring
  · rw [matGroundEnergy_eq_hermGroundEnergy_local hH]
    refine le_hermGroundEnergy_of_forall_rayleighG hH fun v hv => ?_
    rw [hray_sm]
    have hb := rayleigh_spinDot_bounds N huw hv
    change -(3 / 4 : ℝ) ≤ rayleighG (spinDot N u w) v ∧ rayleighG (spinDot N u w) v ≤ 1 / 4 at hb
    by_cases hκ : 0 ≤ κ
    · exact le_trans (min_le_left _ _) (by nlinarith only [hb.1, hκ])
    · exact le_trans (min_le_right _ _) (by nlinarith only [hb.2, hκ])

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- **4-Case Weyl Eigenvalue Readout Bound (`weyl_singlet_triplet_kappa_bound`, Section 6.3)**:
    If `Y` on `Fin (2^N) × α` has eigenvalues `{Es', Et', 0}` (all three occurring!),
    `opNormBoundGen (Y - (κ • spinDot N u w) ⊗ₖ |ω⟩⟨ω|) err`, and
    `|(Es' + 3 * Et') / 4| ≤ 2 * err`, then `|κ - (Et' - Es')| ≤ 12 * err`! -/
private lemma weyl_singlet_triplet_kappa_bound {N : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α]
    {u w : Fin N} (huw : u ≠ w)
    {Y : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hY : Y.IsHermitian)
    {Es' Et' κ err : ℝ} {ω : α → ℂ} (hω : normSqG ω = 1)
    (hocc_s : ∃ i, hY.eigenvalues i = Es')
    (hocc_t : ∃ i, hY.eigenvalues i = Et')
    (hocc_0 : ∃ i, hY.eigenvalues i = 0)
    (heig_all : ∀ i, hY.eigenvalues i = Es' ∨ hY.eigenvalues i = Et' ∨ hY.eigenvalues i = 0)
    (hmean : |(Es' + 3 * Et') / 4| ≤ 2 * err)
    (happrox : opNormBoundGen (Y - (((κ : ℝ) : ℂ) • spinDot N u w) ⊗ₖ PauliCluster.ketBra ω ω) err) :
    |κ - (Et' - Es')| ≤ 12 * err := by
  set J := Et' - Es'
  set μ := (Es' + 3 * Et') / 4
  have hEs_eq : Es' = -(3 / 4) * J + μ := by dsimp only [J, μ]; ring
  have hEt_eq : Et' = (1 / 4) * J + μ := by dsimp only [J, μ]; ring
  have hM_eq_min : matGroundEnergy ((((κ : ℝ) : ℂ) • spinDot N u w) ⊗ₖ PauliCluster.ketBra ω ω) =
      min (-(3 / 4) * κ) ((1 / 4) * κ) := by
    have hK_h : (((κ : ℝ) : ℂ) • spinDot N u w).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_smul, (spinDot_isHermitian N u w).eq,
        RCLike.star_def, Complex.conj_ofReal]
    have hle0 : matGroundEnergy (((κ : ℝ) : ℂ) • spinDot N u w) ≤ 0 := by
      rw [matGroundEnergy_smul_spinDot huw κ]
      by_cases hκ : 0 ≤ κ
      · exact le_trans (min_le_left _ _) (by linarith)
      · exact le_trans (min_le_right _ _) (by linarith)
    rw [PauliCluster.matGroundEnergy_kron_ketBra_of_nonpos hK_h hle0 hω,
      matGroundEnergy_smul_spinDot huw κ]
  have hM_eq_max : matGroundEnergy (-((((κ : ℝ) : ℂ) • spinDot N u w) ⊗ₖ PauliCluster.ketBra ω ω)) =
      -max (-(3 / 4) * κ) ((1 / 4) * κ) := by
    have hneg_eq : -((((κ : ℝ) : ℂ) • spinDot N u w) ⊗ₖ PauliCluster.ketBra ω ω) =
        ((((-κ : ℝ)) : ℂ) • spinDot N u w) ⊗ₖ PauliCluster.ketBra ω ω := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply]
    rw [hneg_eq]
    have hK_h : ((((-κ : ℝ)) : ℂ) • spinDot N u w).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_smul, (spinDot_isHermitian N u w).eq,
        RCLike.star_def, Complex.conj_ofReal]
    have hle0 : matGroundEnergy ((((-κ : ℝ)) : ℂ) • spinDot N u w) ≤ 0 := by
      rw [matGroundEnergy_smul_spinDot huw (-κ)]
      by_cases hκ : 0 ≤ κ
      · exact le_trans (min_le_right _ _) (by linarith)
      · exact le_trans (min_le_left _ _) (by linarith)
    rw [PauliCluster.matGroundEnergy_kron_ketBra_of_nonpos hK_h hle0 hω,
      matGroundEnergy_smul_spinDot huw (-κ)]
    by_cases hκ : 0 ≤ κ
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
  have hY_min : matGroundEnergy Y = min (min Es' Et') 0 := by
    apply le_antisymm
    · obtain ⟨i_s, hs⟩ := hocc_s
      obtain ⟨i_t, ht⟩ := hocc_t
      obtain ⟨i_0, h0⟩ := hocc_0
      refine le_min (le_min ?_ ?_) ?_
      · rw [← hs]; exact matGroundEnergy_le_eigenvalue_gen hY i_s
      · rw [← ht]; exact matGroundEnergy_le_eigenvalue_gen hY i_t
      · rw [← h0]; exact matGroundEnergy_le_eigenvalue_gen hY i_0
    · obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_matGroundEnergy_gen hY
      rw [← hi₀]
      rcases heig_all i₀ with h | h | h
      · rw [h]; exact le_trans (min_le_left _ _) (min_le_left _ _)
      · rw [h]; exact le_trans (min_le_left _ _) (min_le_right _ _)
      · rw [h]; exact min_le_right _ _
  have hY_max : matGroundEnergy (-Y) = -max (max Es' Et') 0 := by
    have hnegY : (-Y).IsHermitian := by rw [Matrix.IsHermitian, conjTranspose_neg, hY.eq]
    have hray_neg : ∀ v : Fin (2 ^ N) × α → ℂ, rayleighG (-Y) v = -rayleighG Y v := fun v => by
      unfold rayleighG; simp [Matrix.neg_mulVec, dotProduct_neg]
    apply le_antisymm
    · have hle_eig : ∀ i : Fin (2 ^ N) × α, matGroundEnergy (-Y) ≤ -hY.eigenvalues i := fun i => by
        let v : Fin (2 ^ N) × α → ℂ := ⇑(hY.eigenvectorBasis i)
        have hv : normSqG v = 1 := by
          have h1 := Unitary.coe_star_mul_self hY.eigenvectorUnitary
          have h2 := congrFun (congrFun h1 i) i
          simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h2
          have hre := congrArg Complex.re h2
          rw [Complex.one_re, Complex.re_sum] at hre
          rw [← hre]; unfold normSqG v
          refine Finset.sum_congr rfl fun k _ => ?_
          change Complex.normSq (hY.eigenvectorUnitary.1 k i) =
            (star (hY.eigenvectorUnitary.1 k i) * hY.eigenvectorUnitary.1 k i).re
          rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
        have hYv : Y *ᵥ v = ((hY.eigenvalues i : ℝ) : ℂ) • v := by
          simpa [v, RCLike.real_smul_eq_coe_smul] using hY.mulVec_eigenvectorBasis i
        have hr : rayleighG Y v = hY.eigenvalues i := by
          unfold rayleighG; rw [hYv, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
            normSqG_eq_dotProduct_re, hv, mul_one]
        calc matGroundEnergy (-Y) ≤ rayleighG (-Y) v := matGroundEnergy_le_rayleighG (-Y) hv
          _ = -hY.eigenvalues i := by rw [hray_neg, hr]
      obtain ⟨i_s, hs⟩ := hocc_s
      obtain ⟨i_t, ht⟩ := hocc_t
      obtain ⟨i_0, h0⟩ := hocc_0
      have h1 := hle_eig i_s; rw [hs] at h1
      have h2 := hle_eig i_t; rw [ht] at h2
      have h3 := hle_eig i_0; rw [h0] at h3
      have hmax : max (max Es' Et') 0 ≤ -matGroundEnergy (-Y) :=
        max_le (max_le (by linarith) (by linarith)) (by linarith)
      linarith
    · rw [matGroundEnergy_eq_hermGroundEnergy_local hnegY]
      refine le_hermGroundEnergy_of_forall_rayleighG hnegY fun v hv => ?_
      rw [hray_neg]
      obtain ⟨hray, hnorm⟩ := herm_rayleigh_eigenvector hY v
      set wv : Fin (2 ^ N) × α → ℂ :=
        (hY.eigenvectorUnitary : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ)ᴴ *ᵥ v
      have hle : rayleighG Y v ≤ max (max Es' Et') 0 := by
        unfold rayleighG; rw [hray]
        calc ∑ i, hY.eigenvalues i * Complex.normSq (wv i)
            ≤ ∑ i, max (max Es' Et') 0 * Complex.normSq (wv i) := by
              refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
              rcases heig_all i with h | h | h
              · rw [h]; exact le_trans (le_max_left _ _) (le_max_left _ _)
              · rw [h]; exact le_trans (le_max_right _ _) (le_max_left _ _)
              · rw [h]; exact le_max_right _ _
          _ = max (max Es' Et') 0 * ∑ i, Complex.normSq (wv i) := by rw [← Finset.mul_sum]
          _ = max (max Es' Et') 0 := by rw [← hnorm, show ∑ i, Complex.normSq (v i) = normSqG v from rfl, hv, mul_one]
      linarith
  have hweyl_min := weyl_groundEnergy_perturbation (A := Y)
    (B := (((κ : ℝ) : ℂ) • spinDot N u w) ⊗ₖ PauliCluster.ketBra ω ω)
    ⟨happrox.1, fun v => abs_rayleighG_le_of_opNormBoundGen happrox v⟩
  rw [hY_min, hM_eq_min] at hweyl_min
  have happrox_neg : opNormBoundGen (-Y - -((((κ : ℝ) : ℂ) • spinDot N u w) ⊗ₖ PauliCluster.ketBra ω ω)) err := by
    have heq : -Y - -((((κ : ℝ) : ℂ) • spinDot N u w) ⊗ₖ PauliCluster.ketBra ω ω) =
        -(Y - (((κ : ℝ) : ℂ) • spinDot N u w) ⊗ₖ PauliCluster.ketBra ω ω) := by abel
    rw [heq]; exact opNormBoundGen_neg happrox
  have hweyl_max := weyl_groundEnergy_perturbation (A := -Y)
    (B := -((((κ : ℝ) : ℂ) • spinDot N u w) ⊗ₖ PauliCluster.ketBra ω ω))
    ⟨happrox_neg.1, fun v => abs_rayleighG_le_of_opNormBoundGen happrox_neg v⟩
  rw [hY_max, hM_eq_max] at hweyl_max
  have hmax_close : |max (max Es' Et') 0 - max (-(3 / 4) * κ) ((1 / 4) * κ)| ≤ err := by
    have h1 : -max (max Es' Et') 0 - -max (-(3 / 4) * κ) ((1 / 4) * κ) =
        -(max (max Es' Et') 0 - max (-(3 / 4) * κ) ((1 / 4) * κ)) := by ring
    rw [h1, abs_neg] at hweyl_max; exact hweyl_max
  have hmin_shift : |min (min Es' Et') 0 - min (-(3 / 4) * J) ((1 / 4) * J)| ≤ |μ| := by
    have h1 : min Es' Et' = min (-(3 / 4) * J) ((1 / 4) * J) + μ := by
      rw [hEs_eq, hEt_eq, min_add_add_right]
    rw [h1]
    set a := min (-(3 / 4) * J) ((1 / 4) * J)
    have ha : a ≤ 0 := by
      by_cases hJ : 0 ≤ J
      · exact le_trans (min_le_left _ _) (by linarith)
      · exact le_trans (min_le_right _ _) (by linarith)
    rw [abs_le]; constructor
    · have hm : a - |μ| ≤ min (a + μ) 0 :=
        le_min (by linarith [neg_abs_le μ]) (by linarith [ha, abs_nonneg μ])
      linarith only [hm]
    · have hm : min (a + μ) 0 ≤ a + μ := min_le_left _ _
      linarith [hm, le_abs_self μ]
  have hmax_shift : |max (max Es' Et') 0 - max (-(3 / 4) * J) ((1 / 4) * J)| ≤ |μ| := by
    have h1 : max Es' Et' = max (-(3 / 4) * J) ((1 / 4) * J) + μ := by
      rw [hEs_eq, hEt_eq, max_add_add_right]
    rw [h1]
    set b := max (-(3 / 4) * J) ((1 / 4) * J)
    have hb : 0 ≤ b := by
      by_cases hJ : 0 ≤ J
      · exact le_trans (by linarith) (le_max_right _ _)
      · exact le_trans (by linarith) (le_max_left _ _)
    rw [abs_le]; constructor
    · have hm : b + μ ≤ max (b + μ) 0 := le_max_left _ _
      linarith [hm, neg_abs_le μ]
    · have hm : max (b + μ) 0 ≤ b + |μ| :=
        max_le (by linarith [le_abs_self μ]) (by linarith [hb, abs_nonneg μ])
      linarith only [hm]
  have hmean_μ : |μ| ≤ 2 * err := hmean
  have hd_min : |min (-(3 / 4) * J) ((1 / 4) * J) - min (-(3 / 4) * κ) ((1 / 4) * κ)| ≤ 3 * err := by
    have htri := abs_add_le (min (-(3 / 4) * J) ((1 / 4) * J) - min (min Es' Et') 0)
      (min (min Es' Et') 0 - min (-(3 / 4) * κ) ((1 / 4) * κ))
    rw [sub_add_sub_cancel] at htri
    rw [abs_sub_comm (min (min Es' Et') 0)] at hmin_shift
    linarith only [htri, hmin_shift, hweyl_min, hmean_μ]
  have hd_max : |max (-(3 / 4) * J) ((1 / 4) * J) - max (-(3 / 4) * κ) ((1 / 4) * κ)| ≤ 3 * err := by
    have htri := abs_add_le (max (-(3 / 4) * J) ((1 / 4) * J) - max (max Es' Et') 0)
      (max (max Es' Et') 0 - max (-(3 / 4) * κ) ((1 / 4) * κ))
    rw [sub_add_sub_cancel] at htri
    rw [abs_sub_comm (max (max Es' Et') 0)] at hmax_shift
    linarith only [htri, hmax_shift, hmax_close, hmean_μ]
  by_cases hJ : 0 ≤ J <;> by_cases hκ : 0 ≤ κ
  · rw [min_eq_left (by linarith), min_eq_left (by linarith)] at hd_min
    have h1 := abs_le.mp hd_min; rw [abs_le]; constructor <;> linarith
  · rw [min_eq_left (by linarith), min_eq_right (by linarith)] at hd_min
    rw [max_eq_right (by linarith), max_eq_left (by linarith)] at hd_max
    have h1 := abs_le.mp hd_min; have h2 := abs_le.mp hd_max
    rw [abs_le]; constructor <;> linarith
  · rw [min_eq_right (by linarith), min_eq_left (by linarith)] at hd_min
    rw [max_eq_left (by linarith), max_eq_right (by linarith)] at hd_max
    have h1 := abs_le.mp hd_min; have h2 := abs_le.mp hd_max
    rw [abs_le]; constructor <;> linarith
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)] at hd_max
    have h1 := abs_le.mp hd_max; rw [abs_le]; constructor <;> linarith

open Classical in
/-- Helper: adding a Kramers-degenerate star spectrum (`E_star` with mult `2`, gap `g`) to a
    singlet-triplet spectrum (`Es` mult `r`, `Et` mult `3*r`, gap `g`, `|Et - Es| < g`) doubles
    the low-energy multiplicities and shifts all levels by `+E_star`! -/
private lemma kronSum_singlet_triplet_add_deg2 {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {H₁ : Matrix ι₁ ι₁ ℂ} {H₂ : Matrix ι₂ ι₂ ℂ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    {Es Et E_star g : ℝ} {r : ℕ}
    (_hEs_ne_Et : Es ≠ Et) (hJ_lt : |Et - Es| < g)
    (hcs : (Finset.univ.filter fun i => h₁.eigenvalues i = Es).card = r)
    (hct : (Finset.univ.filter fun i => h₁.eigenvalues i = Et).card = 3 * r)
    (hd1 : ∀ i, h₁.eigenvalues i = Es ∨ h₁.eigenvalues i = Et ∨ min Es Et + g ≤ h₁.eigenvalues i)
    (hc2 : (Finset.univ.filter fun j => h₂.eigenvalues j = E_star).card = 2)
    (hd2 : ∀ j, h₂.eigenvalues j = E_star ∨ E_star + g ≤ h₂.eigenvalues j) :
    let h12 := kronSum_isHermitian h₁ h₂
    (Finset.univ.filter fun p => h12.eigenvalues p = Es + E_star).card = 2 * r ∧
    (Finset.univ.filter fun p => h12.eigenvalues p = Et + E_star).card = 3 * (2 * r) ∧
    (∀ p, h12.eigenvalues p = Es + E_star ∨ h12.eigenvalues p = Et + E_star ∨
      min (Es + E_star) (Et + E_star) + g ≤ h12.eigenvalues p) := by
  intro h12
  have hg_pos : 0 < g := lt_of_le_of_lt (abs_nonneg _) hJ_lt
  have hsum_f : ∀ f : ℝ → ℝ, ∑ p : ι₁ × ι₂, f (h12.eigenvalues p) =
      ∑ q : ι₁ × ι₂, f (h₁.eigenvalues q.1 + h₂.eigenvalues q.2) := fun f => by
    have htr : (hermFunGen h12 f).trace =
        ((∑ q : ι₁ × ι₂, f (h₁.eigenvalues q.1 + h₂.eigenvalues q.2) : ℝ) : ℂ) := by
      rw [hermFunGen_kronSum_diag h₁ h₂ f]
      set V : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
        (h₁.eigenvectorUnitary : Matrix ι₁ ι₁ ℂ) ⊗ₖ (h₂.eigenvectorUnitary : Matrix ι₂ ι₂ ℂ)
      have hV2 : Vᴴ * V = 1 := by
        dsimp only [V]
        have hu1 : (h₁.eigenvectorUnitary : Matrix ι₁ ι₁ ℂ)ᴴ * (h₁.eigenvectorUnitary : Matrix ι₁ ι₁ ℂ) = 1 :=
          Unitary.coe_star_mul_self h₁.eigenvectorUnitary
        have hu2 : (h₂.eigenvectorUnitary : Matrix ι₂ ι₂ ℂ)ᴴ * (h₂.eigenvectorUnitary : Matrix ι₂ ι₂ ℂ) = 1 :=
          Unitary.coe_star_mul_self h₂.eigenvectorUnitary
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hu1, hu2, Matrix.one_kronecker_one]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV2, Matrix.one_mul, Matrix.trace_diagonal,
        Complex.ofReal_sum]
    rw [hermFunGen_trace] at htr
    exact Complex.ofReal_inj.mp (by simpa only [Complex.ofReal_sum] using htr)
  have h1_ge : ∀ i, min Es Et ≤ h₁.eigenvalues i := fun i => by
    rcases hd1 i with h | h | h
    · rw [h]; exact min_le_left _ _
    · rw [h]; exact min_le_right _ _
    · linarith only [h, hg_pos]
  have h2_ge : ∀ j, E_star ≤ h₂.eigenvalues j := fun j => by
    rcases hd2 j with h | h
    · rw [h]
    · linarith only [h, hg_pos]
  have hEs_lt_gap : Es < min Es Et + g := by
    have h := (abs_le.mp hJ_lt.le)
    rcases le_total Es Et with hle | hle
    · rw [min_eq_left hle]; linarith only [hg_pos]
    · rw [min_eq_right hle]; linarith only [hJ_lt, abs_of_nonpos (by linarith only [hle] : Et - Es ≤ 0)]
  have hEt_lt_gap : Et < min Es Et + g := by
    rcases le_total Es Et with hle | hle
    · rw [min_eq_left hle]; linarith only [hJ_lt, abs_of_nonneg (by linarith only [hle] : 0 ≤ Et - Es)]
    · rw [min_eq_right hle]; linarith only [hg_pos]
  have hiff_s : ∀ q : ι₁ × ι₂,
      (h₁.eigenvalues q.1 + h₂.eigenvalues q.2 = Es + E_star) ↔
        (h₁.eigenvalues q.1 = Es ∧ h₂.eigenvalues q.2 = E_star) := fun ⟨i, j⟩ => by
    constructor
    · intro heq
      rcases hd2 j with hj | hj
      · exact ⟨by linarith only [heq, hj], hj⟩
      · exfalso; have := h1_ge i; linarith only [heq, hj, this, hEs_lt_gap]
    · rintro ⟨hi, hj⟩; linarith only [hi, hj]
  have hiff_t : ∀ q : ι₁ × ι₂,
      (h₁.eigenvalues q.1 + h₂.eigenvalues q.2 = Et + E_star) ↔
        (h₁.eigenvalues q.1 = Et ∧ h₂.eigenvalues q.2 = E_star) := fun ⟨i, j⟩ => by
    constructor
    · intro heq
      rcases hd2 j with hj | hj
      · exact ⟨by linarith only [heq, hj], hj⟩
      · exfalso; have := h1_ge i; linarith only [heq, hj, this, hEt_lt_gap]
    · rintro ⟨hi, hj⟩; linarith only [hi, hj]
  refine ⟨?_, ?_, ?_⟩
  · have h := hsum_f (fun x => if x = Es + E_star then 1 else 0)
    simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero] at h
    have hflt : (Finset.univ.filter fun q : ι₁ × ι₂ => h₁.eigenvalues q.1 + h₂.eigenvalues q.2 = Es + E_star) =
        (Finset.univ.filter fun i => h₁.eigenvalues i = Es) ×ˢ
        (Finset.univ.filter fun j => h₂.eigenvalues j = E_star) := by
      ext ⟨i, j⟩; simp [hiff_s]
    rw [hflt, Finset.card_product, hcs, hc2] at h
    have hnat : (Finset.univ.filter fun p => h12.eigenvalues p = Es + E_star).card = r * 2 :=
      Nat.cast_injective h
    omega
  · have h := hsum_f (fun x => if x = Et + E_star then 1 else 0)
    simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero] at h
    have hflt : (Finset.univ.filter fun q : ι₁ × ι₂ => h₁.eigenvalues q.1 + h₂.eigenvalues q.2 = Et + E_star) =
        (Finset.univ.filter fun i => h₁.eigenvalues i = Et) ×ˢ
        (Finset.univ.filter fun j => h₂.eigenvalues j = E_star) := by
      ext ⟨i, j⟩; simp [hiff_t]
    rw [hflt, Finset.card_product, hct, hc2] at h
    have hnat : (Finset.univ.filter fun p => h12.eigenvalues p = Et + E_star).card = (3 * r) * 2 :=
      Nat.cast_injective h
    omega
  · intro p
    let f_bad : ℝ → ℝ := fun x =>
      if x ≠ Es + E_star ∧ x ≠ Et + E_star ∧ x < min (Es + E_star) (Et + E_star) + g then 1 else 0
    have h0 : ∑ q : ι₁ × ι₂, f_bad (h12.eigenvalues q) = 0 := by
      rw [hsum_f f_bad]
      refine Finset.sum_eq_zero fun ⟨i, j⟩ _ => ?_
      dsimp only [f_bad]; rw [min_add_add_right]
      rcases hd2 j with hj | hj
      · rcases hd1 i with hi | hi | hi
        · rw [ite_eq_right (fun hc => hc.1 (by linarith only [hi, hj]))]
        · rw [ite_eq_right (fun hc => hc.2.1 (by linarith only [hi, hj]))]
        · rw [ite_eq_right (fun hc => by linarith only [hc.2.2, hi, hj])]
      · have := h1_ge i
        rw [ite_eq_right (fun hc => by linarith only [hc.2.2, hj, this])]
    have hle0 : f_bad (h12.eigenvalues p) ≤ 0 := by
      have h1 := Finset.single_le_sum (f := fun q => f_bad (h12.eigenvalues q))
        (fun q _ => by dsimp only [f_bad]; split_ifs <;> norm_num) (Finset.mem_univ p)
      linarith only [h1, h0]
    by_contra hnot; push Not at hnot
    have h1 : f_bad (h12.eigenvalues p) = 1 := by dsimp only [f_bad]; rw [ite_eq_left hnot]
    linarith only [h1, hle0]

/-- Helper: `r ^ L * exp(C * √L) ≤ exp(C^2 / |log r|) * exp(-(|log r| / 2) * L)` for `0 < r < 1`. -/
private lemma pow_mul_exp_sqrt_le {r C : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hC : 0 < C) (L : ℕ) :
    r ^ L * Real.exp (C * Real.sqrt (L : ℝ)) ≤
      Real.exp (C ^ 2 / (-Real.log r)) * Real.exp (-((-Real.log r) / 2) * (L : ℝ)) := by
  have hlr : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
  have hr_pow : r ^ L = Real.exp (-((-Real.log r) * (L : ℝ))) := by
    conv_lhs => rw [← Real.exp_log hr0]
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hr_pow, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ (Real.sqrt ((-Real.log r) / 2) * Real.sqrt (L : ℝ) - C / Real.sqrt (2 * (-Real.log r))) ^ 2 :=
    sq_nonneg _
  have h1 : Real.sqrt ((-Real.log r) / 2) ^ 2 = (-Real.log r) / 2 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (L : ℝ) ^ 2 = (L : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have h3 : Real.sqrt (2 * (-Real.log r)) ^ 2 = 2 * (-Real.log r) := Real.sq_sqrt (by positivity)
  have h4 : Real.sqrt ((-Real.log r) / 2) / Real.sqrt (2 * (-Real.log r)) = 1 / 2 := by
    rw [← Real.sqrt_div (by positivity)]
    have hlr_ne : Real.log r ≠ 0 := by linarith only [hlr]
    have heq : ((-Real.log r) / 2) / (2 * (-Real.log r)) = (1 / 2) ^ 2 := by field_simp [hlr_ne]
    rw [heq, Real.sqrt_sq (by norm_num)]
  have hmul : 2 * (Real.sqrt ((-Real.log r) / 2) * Real.sqrt (L : ℝ)) * (C / Real.sqrt (2 * (-Real.log r))) =
      C * Real.sqrt (L : ℝ) := by
    have hrew : 2 * (Real.sqrt ((-Real.log r) / 2) * Real.sqrt (L : ℝ)) * (C / Real.sqrt (2 * (-Real.log r))) =
        2 * (Real.sqrt ((-Real.log r) / 2) / Real.sqrt (2 * (-Real.log r))) * (C * Real.sqrt (L : ℝ)) := by ring
    rw [hrew, h4]; ring
  have hsq_exp : 0 ≤ ((-Real.log r) / 2) * (L : ℝ) - C * Real.sqrt (L : ℝ) + C ^ 2 / (2 * (-Real.log r)) := by
    have h5 : (Real.sqrt ((-Real.log r) / 2) * Real.sqrt (L : ℝ) - C / Real.sqrt (2 * (-Real.log r))) ^ 2 =
        (Real.sqrt ((-Real.log r) / 2) ^ 2 * Real.sqrt (L : ℝ) ^ 2) -
        2 * (Real.sqrt ((-Real.log r) / 2) * Real.sqrt (L : ℝ)) * (C / Real.sqrt (2 * (-Real.log r))) +
        C ^ 2 / Real.sqrt (2 * (-Real.log r)) ^ 2 := by ring
    rw [h5, h1, h2, h3, hmul] at hsq
    exact hsq
  have hhalf_le : C ^ 2 / (2 * (-Real.log r)) ≤ C ^ 2 / (-Real.log r) := by
    have hnn : 0 ≤ C ^ 2 / (-Real.log r) := by positivity
    have heq : C ^ 2 / (2 * (-Real.log r)) = (C ^ 2 / (-Real.log r)) / 2 := by ring
    linarith only [hnn, heq]
  linarith only [hsq_exp, hhalf_le]

/-- Helper: if a Hermitian matrix `H` is unitarily diagonalized as `U * diagonal d * Uᴴ`,
    then `∑ i, f (hH.eigenvalues i) = ∑ j, f (d j)` for every `f : ℝ → ℝ`. -/
private lemma hermFunGen_sum_of_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H U : Matrix ι ι ℂ} (hH : H.IsHermitian) {d : ι → ℝ}
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (hdiag : H = U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ) :
    ∀ f : ℝ → ℝ, ∑ i, f (hH.eigenvalues i) = ∑ j, f (d j) := fun f => by
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun j => ((d j : ℝ) : ℂ))
  have hD : D.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]; ext a b; simp [D, Matrix.diagonal_apply]
  have htrD := (WireTrotter.hermFunGen_trace_conj_unitary hD hH U hU1 hU2 hdiag.symm f).1
  have hD_eig : hermFunGen hD f = Matrix.diagonal (fun j => ((f (d j) : ℝ) : ℂ)) := by
    set UD := hD.eigenvectorUnitary.1
    have hUD1 : UD * UDᴴ = 1 := Unitary.coe_mul_star_self _
    have hcol : ∀ k a, ((d a : ℝ) : ℂ) * UD a k = ((hD.eigenvalues k : ℝ) : ℂ) * UD a k := fun k a => by
      have hmul := congrFun (hD.mulVec_eigenvectorBasis k) a
      simp only [D, Matrix.mulVec_diagonal, Pi.smul_apply] at hmul
      exact hmul
    have hmul_eq : Matrix.diagonal (fun a => ((f (d a) : ℝ) : ℂ)) * UD =
        UD * Matrix.diagonal (fun k => ((f (hD.eigenvalues k) : ℝ) : ℂ)) := by
      ext a k; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h0 : UD a k = 0
      · simp [h0]
      · have heq : d a = hD.eigenvalues k := by
          have hsub : (((d a : ℝ) : ℂ) - ((hD.eigenvalues k : ℝ) : ℂ)) * UD a k = 0 := by
            linear_combination hcol k a
          exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right h0))
        rw [heq]; ring
    unfold hermFunGen
    calc UD * Matrix.diagonal (fun k => ((f (hD.eigenvalues k) : ℝ) : ℂ)) * UDᴴ
        = (Matrix.diagonal (fun a => ((f (d a) : ℝ) : ℂ)) * UD) * UDᴴ := by rw [← hmul_eq]
      _ = Matrix.diagonal (fun a => ((f (d a) : ℝ) : ℂ)) := by rw [Matrix.mul_assoc, hUD1, Matrix.mul_one]
  rw [hermFunGen_trace, hD_eig, Matrix.trace_diagonal] at htrD
  exact Complex.ofReal_inj.mp (by simpa only [Complex.ofReal_sum] using htrD)

open Classical in
/-- Polymorphic transport of low-cluster ground energy, spectral-sum, multiplicity, and dichotomy
    across any unitary equivalence `U * H₁ * Uᴴ = H₂` (avoids unfolding concrete segment types!). -/
lemma conj_unitary_lowCluster_spec {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H₁ H₂ U : Matrix ι ι ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (hUH : U * H₁ * Uᴴ = H₂)
    {W g : ℝ} {d : ℕ}
    (hcard : (Finset.univ.filter fun i => hH₁.eigenvalues i ≤ hermGroundEnergy hH₁ + W).card = d)
    (hdich : ∀ i, hH₁.eigenvalues i ≤ hermGroundEnergy hH₁ + W ∨ hermGroundEnergy hH₁ + g ≤ hH₁.eigenvalues i) :
    hermGroundEnergy hH₂ = hermGroundEnergy hH₁ ∧
    (∀ f : ℝ → ℝ, ∑ i, f (hH₂.eigenvalues i) = ∑ j, f (hH₁.eigenvalues j)) ∧
    (Finset.univ.filter fun i => hH₂.eigenvalues i ≤ hermGroundEnergy hH₂ + W).card = d ∧
    (∀ i, hH₂.eigenvalues i ≤ hermGroundEnergy hH₂ + W ∨ hermGroundEnergy hH₂ + g ≤ hH₂.eigenvalues i) := by
  have hE0 : hermGroundEnergy hH₂ = hermGroundEnergy hH₁ :=
    WireTrotter.hermGroundEnergy_conj_unitary hH₁ hH₂ U hU1 hU2 hUH
  have hsum : ∀ f : ℝ → ℝ, ∑ i, f (hH₂.eigenvalues i) = ∑ j, f (hH₁.eigenvalues j) := fun f => by
    have htr := (WireTrotter.hermFunGen_trace_conj_unitary hH₁ hH₂ U hU1 hU2 hUH f).1
    rw [hermFunGen_trace, hermFunGen_trace] at htr
    exact Complex.ofReal_inj.mp (by simpa only [Complex.ofReal_sum] using htr)
  refine ⟨hE0, hsum, ?_, ?_⟩
  · have h1 := hsum (fun x => if x ≤ hermGroundEnergy hH₂ + W then 1 else 0)
    simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero] at h1
    rw [hE0] at h1
    have hnat : (Finset.univ.filter fun i => hH₂.eigenvalues i ≤ hermGroundEnergy hH₂ + W).card =
        (Finset.univ.filter fun j => hH₁.eigenvalues j ≤ hermGroundEnergy hH₁ + W).card := by
      have hcast : ((Finset.univ.filter fun i => hH₂.eigenvalues i ≤ hermGroundEnergy hH₂ + W).card : ℝ) =
          ((Finset.univ.filter fun j => hH₁.eigenvalues j ≤ hermGroundEnergy hH₁ + W).card : ℝ) := by
        simpa [hE0] using h1
      exact Nat.cast_injective hcast
    exact hnat.trans hcard
  · intro i
    let f_bad : ℝ → ℝ := fun x =>
      if hermGroundEnergy hH₂ + W < x ∧ x < hermGroundEnergy hH₂ + g then 1 else 0
    have h0 : ∑ k, f_bad (hH₂.eigenvalues k) = 0 := by
      rw [hsum f_bad]; refine Finset.sum_eq_zero fun k _ => ?_
      dsimp only [f_bad]; rw [hE0]
      rcases hdich k with h1 | h2
      · rw [ite_eq_right (fun hc => by linarith only [hc.1, h1])]
      · rw [ite_eq_right (fun hc => by linarith only [hc.2, h2])]
    have hle0 : f_bad (hH₂.eigenvalues i) ≤ 0 := by
      have h1 := Finset.single_le_sum (f := fun k => f_bad (hH₂.eigenvalues k))
        (fun k _ => by dsimp only [f_bad]; split_ifs <;> norm_num) (Finset.mem_univ i)
      linarith only [h1, h0]
    by_contra hnot; push Not at hnot
    have h1 : f_bad (hH₂.eigenvalues i) = 1 := by dsimp only [f_bad]; rw [ite_eq_left hnot]
    linarith only [h1, hle0]

open Classical in
/-- Polymorphic Kramers-doublet exact-degeneracy lemma: if `H` has ground multiplicity `≥ 2`,
    low-cluster card `= 2` in `[E₀, E₀ + W]` (`0 ≤ W`), and spectral gap `g` above `E₀ + W`,
    then `H` has EXACT ground multiplicity `2` and every other eigenvalue is `≥ E₀ + g`. -/
lemma kramers_deg2_of_lowCluster {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {W g : ℝ} (hW : 0 ≤ W)
    (hkr : 2 ≤ (Finset.univ.filter fun j => hH.eigenvalues j = hermGroundEnergy hH).card)
    (hcard : (Finset.univ.filter fun j => hH.eigenvalues j ≤ hermGroundEnergy hH + W).card = 2)
    (hdich : ∀ j, hH.eigenvalues j ≤ hermGroundEnergy hH + W ∨ hermGroundEnergy hH + g ≤ hH.eigenvalues j) :
    (Finset.univ.filter fun j => hH.eigenvalues j = hermGroundEnergy hH).card = 2 ∧
    (∀ j, hH.eigenvalues j = hermGroundEnergy hH ∨ hermGroundEnergy hH + g ≤ hH.eigenvalues j) := by
  set E₀ := hermGroundEnergy hH
  have hsub : Finset.univ.filter (fun j => hH.eigenvalues j = E₀) ⊆
      Finset.univ.filter (fun j => hH.eigenvalues j ≤ E₀ + W) := fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [(Finset.mem_filter.mp hj).2, hW]⟩
  have hle2 : (Finset.univ.filter fun j => hH.eigenvalues j = E₀).card ≤ 2 :=
    (Finset.card_le_card hsub).trans hcard.le
  have hcard2 : (Finset.univ.filter fun j => hH.eigenvalues j = E₀).card = 2 := le_antisymm hle2 hkr
  have heq : Finset.univ.filter (fun j => hH.eigenvalues j = E₀) =
      Finset.univ.filter (fun j => hH.eigenvalues j ≤ E₀ + W) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, hcard])
  refine ⟨hcard2, fun j => ?_⟩
  rcases hdich j with hlo | hhi
  · have hj : j ∈ Finset.univ.filter fun k => hH.eigenvalues k ≤ E₀ + W :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩
    rw [← heq] at hj; exact Or.inl (Finset.mem_filter.mp hj).2
  · exact Or.inr hhi

open Classical in
/-- Polymorphic transport of a singlet-triplet-plus-gap spectrum across any spectral-sum identity
    `∀ f, ∑ i, f (h₁.eigenvalues i) = ∑ j, f (h₂.eigenvalues j)`. -/
private lemma transport_singlet_triplet_of_sum {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {H₁ : Matrix ι₁ ι₁ ℂ} {H₂ : Matrix ι₂ ι₂ ℂ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (hsum : ∀ f : ℝ → ℝ, ∑ i, f (h₁.eigenvalues i) = ∑ j, f (h₂.eigenvalues j))
    {Es Et g : ℝ} {ms mt : ℕ}
    (hcs : (Finset.univ.filter fun j => h₂.eigenvalues j = Es).card = ms)
    (hct : (Finset.univ.filter fun j => h₂.eigenvalues j = Et).card = mt)
    (hd : ∀ j, h₂.eigenvalues j = Es ∨ h₂.eigenvalues j = Et ∨ min Es Et + g ≤ h₂.eigenvalues j) :
    (Finset.univ.filter fun i => h₁.eigenvalues i = Es).card = ms ∧
    (Finset.univ.filter fun i => h₁.eigenvalues i = Et).card = mt ∧
    (∀ i, h₁.eigenvalues i = Es ∨ h₁.eigenvalues i = Et ∨ min Es Et + g ≤ h₁.eigenvalues i) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hsum (fun x => if x = Es then 1 else 0)
    simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero] at h1
    exact (Nat.cast_injective h1).trans hcs
  · have h1 := hsum (fun x => if x = Et then 1 else 0)
    simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero] at h1
    exact (Nat.cast_injective h1).trans hct
  · intro i
    let f_bad : ℝ → ℝ := fun x => if x ≠ Es ∧ x ≠ Et ∧ x < min Es Et + g then 1 else 0
    have h0 : ∑ k, f_bad (h₁.eigenvalues k) = 0 := by
      rw [hsum f_bad]; refine Finset.sum_eq_zero fun j _ => ?_; dsimp only [f_bad]
      rcases hd j with h | h | h
      · rw [ite_eq_right (fun hc => hc.1 h)]
      · rw [ite_eq_right (fun hc => hc.2.1 h)]
      · rw [ite_eq_right (fun hc => by linarith only [hc.2.2, h])]
    have hle0 : f_bad (h₁.eigenvalues i) ≤ 0 := by
      have h1 := Finset.single_le_sum (f := fun k => f_bad (h₁.eigenvalues k))
        (fun k _ => by dsimp only [f_bad]; split_ifs <;> norm_num) (Finset.mem_univ i)
      linarith only [h1, h0]
    by_contra hnot; push Not at hnot
    have h1 : f_bad (h₁.eigenvalues i) = 1 := by dsimp only [f_bad]; rw [ite_eq_left hnot]
    linarith only [h1, hle0]

open Classical in
set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Polymorphic Step 2C of `isolated_pair_K_readout_and_spec`: given a Hermitian Hamiltonian `H`
    on `Fin (2^N) × α` (`N ≥ 2`, `|α| ≥ 2`) whose exact spectrum is `{Es (mult 2^{N-2}), Et (mult 3*2^{N-2}), ≥ min + g}`,
    with `linearizedOp hH B = κ • spinDot N u w` and Section 6.2 filter bounds `(ε ≤ 1/1000, η_hi)`,
    deduces `|κ - (Et - Es)| ≤ 936 * ε * |Et - Es| + 52 * (η_hi / B)`. -/
private lemma isolated_pair_kappa_readout_abstract {N : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α]
    (hN2 : 2 ≤ N) (hα2 : 2 ≤ Fintype.card α)
    {u w : Fin N} (huw : u ≠ w)
    {H : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH : H.IsHermitian)
    {B ε η_hi Es Et g κ : ℝ} (hB : 0 < B) (hε_nn : 0 ≤ ε) (hε1000 : ε ≤ 1 / 1000)
    (hη_nn : 0 ≤ η_hi) (hEs_ne_Et : Es ≠ Et) (hJ_lt : |Et - Es| < g)
    {ω : α → ℂ} (hω : normSqG ω = 1)
    (hA_P : opNormBoundGen (filterA hH B - 1 ⊗ₖ PauliCluster.ketBra ω ω) ε)
    (hptr : opNormBoundGen (partialTraceRight (filterA hH B) - 1) ε)
    (hr : |filterRatio hH B - 1| ≤ ε)
    (hη_hi : opNormBoundGen (partialTraceRight ((1 - lowEnergyProj hH B ε) *
      (filterA hH B - filterA hH B * filterA hH B))) η_hi)
    (hK_eq : linearizedOp hH B = ((κ : ℝ) : ℂ) • spinDot N u w)
    (hcs : (Finset.univ.filter fun j => hH.eigenvalues j = Es).card = 2 ^ (N - 2))
    (hct : (Finset.univ.filter fun j => hH.eigenvalues j = Et).card = 3 * 2 ^ (N - 2))
    (hdich : ∀ j, hH.eigenvalues j = Es ∨ hH.eigenvalues j = Et ∨ min Es Et + g ≤ hH.eigenvalues j) :
    |κ - (Et - Es)| ≤ 936 * ε * |Et - Es| + 52 * (η_hi / B) := by
  have hK_op : opNormBoundGen (linearizedOp hH B) ((3 / 4) * |κ|) := by
    rw [hK_eq]
    have h := opNormBoundGen_smul ((κ : ℝ) : ℂ) (opNormBound_spinDot N huw)
    rwa [Complex.norm_real, Real.norm_eq_abs, mul_comm] at h
  set w_Y : ℝ := 2 * ((3 / 4) * |κ|) + 4 * η_hi / B
  have hY_w := PauliCluster.linearization_self_consistent_Y_bound hH hB
    (by linarith only [hε1000] : ε ≤ 1 / 52) hω hA_P hptr hr hK_op hη_hi
  have hread := PauliCluster.linearization_readout_bound hH hB
    (by linarith only [hε1000] : ε ≤ 1 / 4) hω hA_P hptr hr hY_w hη_hi
  set Proj := PauliCluster.lowEnergyProj hH B ε
  set Y := Proj * PauliCluster.shiftedHam hH B * Proj
  set z0 := PauliCluster.energyShift hH B
  set err_Y : ℝ := 26 * ε * w_Y + 2 * η_hi / B
  have hY_approx : opNormBoundGen (Y - (((κ : ℝ) : ℂ) • spinDot N u w) ⊗ₖ PauliCluster.ketBra ω ω) err_Y := by
    rw [← hK_eq]; exact hread.2.1
  have hProj_tr : (Proj.trace).re = (2 ^ N : ℝ) :=
    PauliCluster.lowEnergyProj_trace_re hH hB (by linarith only [hε1000]) hω hA_P
  have hmean_raw := PauliCluster.low_energy_mean_approx_z0 hH
    (PauliCluster.lowEnergyProj_isHermitian hH B ε)
    (PauliCluster.lowEnergyProj_mul_self hH B ε)
    hProj_tr
    (PauliCluster.linearizedOp_isHermitian hH B)
    (PauliCluster.linearizedOp_trace_zero hH hB)
    hread.2.1
  set hHs := PauliCluster.shiftedHam_isHermitian hH B
  set τ := -(Real.log (1 - ε)) / B
  have hY_func : Y = hermFunGen hHs (fun x => if x ≤ τ then x else 0) := by
    dsimp only [Y, Proj, PauliCluster.lowEnergyProj]
    conv_lhs => arg 1; arg 2; rw [← hermFunGen_id hHs]
    rw [hermFunGen_mul, hermFunGen_mul]; congr 1; funext x; split_ifs <;> simp
  have hY_herm : Y.IsHermitian := by rw [hY_func]; exact hermFunGen_isHermitian _ _
  have hsum_Hs : ∀ f : ℝ → ℝ, ∑ i, f (hHs.eigenvalues i) = ∑ j, f (hH.eigenvalues j - z0) :=
    hermFunGen_sum_of_diag hHs (Unitary.coe_mul_star_self _) (Unitary.coe_star_mul_self _) (by
      change H - ((z0 : ℝ) : ℂ) • 1 = _
      have hU1 : (hH.eigenvectorUnitary : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ) *
          (hH.eigenvectorUnitary : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ)ᴴ = 1 :=
        Unitary.coe_mul_star_self hH.eigenvectorUnitary
      have h1 : (1 : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ) = hH.eigenvectorUnitary.1 *
          Matrix.diagonal (fun _ => (1 : ℂ)) * hH.eigenvectorUnitary.1ᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hU1]
      conv_lhs => arg 1; rw [herm_spectral_decomp hH]
      conv_lhs => arg 2; arg 2; rw [h1]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> simp)
  have hsum_Y : ∀ f : ℝ → ℝ, ∑ i, f (hY_herm.eigenvalues i) =
      ∑ j, f (if hH.eigenvalues j - z0 ≤ τ then hH.eigenvalues j - z0 else 0) := fun f => by
    have h1 := hermFunGen_sum_of_diag hY_herm (Unitary.coe_mul_star_self _) (Unitary.coe_star_mul_self _) hY_func f
    rw [h1]
    exact hsum_Hs (fun x => f (if x ≤ τ then x else 0))
  set S_s := Finset.univ.filter fun j => hH.eigenvalues j = Es
  set S_t := Finset.univ.filter fun j => hH.eigenvalues j = Et
  set S_low := S_s ∪ S_t
  set S_tau := Finset.univ.filter fun j => hH.eigenvalues j - z0 ≤ τ
  have hdisj_st : Disjoint S_s S_t := by
    rw [Finset.disjoint_left]; intro j hs ht
    exact hEs_ne_Et ((Finset.mem_filter.mp hs).2.symm.trans (Finset.mem_filter.mp ht).2)
  have hSlow_card : S_low.card = 2 ^ N := by
    rw [Finset.card_union_of_disjoint hdisj_st, hcs, hct]
    have hpow : 4 * 2 ^ (N - 2) = 2 ^ N := by
      have : 2 ^ N = 2 ^ ((N - 2) + 2) := by congr 1; omega
      rw [this, pow_add]; ring
    linarith only [hpow]
  have hStau_card : S_tau.card = 2 ^ N := by
    have h1 : (Proj.trace).re = (S_tau.card : ℝ) := by
      dsimp only [Proj, PauliCluster.lowEnergyProj]
      rw [hermFunGen_trace_re]
      change (∑ i, (fun x : ℝ => if x ≤ τ then (1 : ℝ) else 0) (hHs.eigenvalues i)) = (S_tau.card : ℝ)
      rw [hsum_Hs (fun x : ℝ => if x ≤ τ then (1 : ℝ) else 0)]
      simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
      rfl
    have h2 : (S_tau.card : ℝ) = ((2 ^ N : ℕ) : ℝ) := by push_cast; linarith only [h1, hProj_tr]
    exact Nat.cast_injective h2
  have hmax_le_tau : max Es Et - z0 ≤ τ := by
    by_contra hgt; push Not at hgt
    have hsub : S_tau ⊆ S_low := fun j hj => by
      have hjle := (Finset.mem_filter.mp hj).2
      rcases hdich j with hs | ht | hhi
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
      · exfalso
        have hmx_lt : max Es Et < min Es Et + g := by
          rcases le_total Es Et with hle | hle
          · rw [max_eq_right hle, min_eq_left hle]
            have := abs_of_nonneg (by linarith : 0 ≤ Et - Es); linarith
          · rw [max_eq_left hle, min_eq_right hle]
            have := abs_of_nonpos (by linarith : Et - Es ≤ 0); linarith
        linarith only [hjle, hhi, hmx_lt, hgt]
    have hssub : S_tau ⊂ S_low := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hsub, fun heq => ?_⟩
      rcases le_total Es Et with hle | hle
      · obtain ⟨jt, hjt⟩ := Finset.card_pos.mp (by rw [hct]; positivity : 0 < S_t.card)
        have hjt_tau : jt ∈ S_tau := by rw [heq]; exact Finset.mem_union_right _ hjt
        have h1 := (Finset.mem_filter.mp hjt).2
        have h2 := (Finset.mem_filter.mp hjt_tau).2
        rw [max_eq_right hle] at hgt; linarith
      · obtain ⟨js, hjs⟩ := Finset.card_pos.mp (by rw [hcs]; positivity : 0 < S_s.card)
        have hjs_tau : js ∈ S_tau := by rw [heq]; exact Finset.mem_union_left _ hjs
        have h1 := (Finset.mem_filter.mp hjs).2
        have h2 := (Finset.mem_filter.mp hjs_tau).2
        rw [max_eq_left hle] at hgt; linarith
    have hlt := Finset.card_lt_card hssub
    omega
  have hSlow_eq_Stau : S_low = S_tau := by
    refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) (by rw [hSlow_card, hStau_card])
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hj with hs | ht
    · have h1 := (Finset.mem_filter.mp hs).2; linarith [le_max_left Es Et, hmax_le_tau]
    · have h1 := (Finset.mem_filter.mp ht).2; linarith [le_max_right Es Et, hmax_le_tau]
  set Es' : ℝ := Es - z0
  set Et' : ℝ := Et - z0
  have hY_at : ∀ j,
      (if hH.eigenvalues j - z0 ≤ τ then hH.eigenvalues j - z0 else 0) =
      if j ∈ S_s then Es' else if j ∈ S_t then Et' else 0 := fun j => by
    by_cases hjs : j ∈ S_s
    · have hjtau : j ∈ S_tau := hSlow_eq_Stau ▸ Finset.mem_union_left _ hjs
      rw [ite_eq_left (Finset.mem_filter.mp hjtau).2, ite_eq_left hjs, (Finset.mem_filter.mp hjs).2]
    · by_cases hjt : j ∈ S_t
      · have hjtau : j ∈ S_tau := hSlow_eq_Stau ▸ Finset.mem_union_right _ hjt
        rw [ite_eq_left (Finset.mem_filter.mp hjtau).2, ite_eq_right hjs, ite_eq_left hjt, (Finset.mem_filter.mp hjt).2]
      · have hjntau : j ∉ S_tau := by
          rw [← hSlow_eq_Stau, Finset.mem_union]; push Not; exact ⟨hjs, hjt⟩
        have hnot : ¬(hH.eigenvalues j - z0 ≤ τ) := fun h =>
          hjntau (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [ite_eq_right hnot, ite_eq_right hjs, ite_eq_right hjt]
  have hocc_s : ∃ i, hY_herm.eigenvalues i = Es' := by
    by_contra hno; push Not at hno
    have h0 : ∑ i, (fun x : ℝ => if x = Es' then (1 : ℝ) else 0) (hY_herm.eigenvalues i) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right (hno i)
    rw [hsum_Y (fun x : ℝ => if x = Es' then (1 : ℝ) else 0)] at h0
    obtain ⟨js, hjs⟩ := Finset.card_pos.mp (by rw [hcs]; positivity : 0 < S_s.card)
    have hge : (1 : ℝ) ≤ ∑ j, (if (if hH.eigenvalues j - z0 ≤ τ then hH.eigenvalues j - z0 else 0) = Es' then (1 : ℝ) else 0) := by
      have hsingle := Finset.single_le_sum
        (f := fun j => if (if hH.eigenvalues j - z0 ≤ τ then hH.eigenvalues j - z0 else 0) = Es' then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ js)
      rw [hY_at js, ite_eq_left hjs, ite_eq_left rfl] at hsingle
      exact hsingle
    linarith only [h0, hge]
  have hocc_t : ∃ i, hY_herm.eigenvalues i = Et' := by
    by_contra hno; push Not at hno
    have h0 : ∑ i, (fun x : ℝ => if x = Et' then (1 : ℝ) else 0) (hY_herm.eigenvalues i) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right (hno i)
    rw [hsum_Y (fun x : ℝ => if x = Et' then (1 : ℝ) else 0)] at h0
    obtain ⟨jt, hjt⟩ := Finset.card_pos.mp (by rw [hct]; positivity : 0 < S_t.card)
    have hjns : jt ∉ S_s := Finset.disjoint_right.mp hdisj_st hjt
    have hge : (1 : ℝ) ≤ ∑ j, (if (if hH.eigenvalues j - z0 ≤ τ then hH.eigenvalues j - z0 else 0) = Et' then (1 : ℝ) else 0) := by
      have hsingle := Finset.single_le_sum
        (f := fun j => if (if hH.eigenvalues j - z0 ≤ τ then hH.eigenvalues j - z0 else 0) = Et' then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ jt)
      rw [hY_at jt, ite_eq_right hjns, ite_eq_left hjt, ite_eq_left rfl] at hsingle
      exact hsingle
    linarith only [h0, hge]
  have hocc_0 : ∃ i, hY_herm.eigenvalues i = 0 := by
    have hcard_lt : S_low.card < Fintype.card (Fin (2 ^ N) × α) := by
      rw [hSlow_card, Fintype.card_prod, Fintype.card_fin]
      exact lt_mul_of_one_lt_right (by positivity) (by omega)
    have hne_sdiff : (Finset.univ \ S_low).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    obtain ⟨j0, hj0⟩ := hne_sdiff
    have hj0_ns : j0 ∉ S_s := fun h => (Finset.mem_sdiff.mp hj0).2 (Finset.mem_union_left _ h)
    have hj0_nt : j0 ∉ S_t := fun h => (Finset.mem_sdiff.mp hj0).2 (Finset.mem_union_right _ h)
    by_contra hno; push Not at hno
    have h0 : ∑ i, (fun x : ℝ => if x = 0 then (1 : ℝ) else 0) (hY_herm.eigenvalues i) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right (hno i)
    rw [hsum_Y (fun x : ℝ => if x = 0 then (1 : ℝ) else 0)] at h0
    have hge : (1 : ℝ) ≤ ∑ j, (if (if hH.eigenvalues j - z0 ≤ τ then hH.eigenvalues j - z0 else 0) = 0 then (1 : ℝ) else 0) := by
      have hsingle := Finset.single_le_sum
        (f := fun j => if (if hH.eigenvalues j - z0 ≤ τ then hH.eigenvalues j - z0 else 0) = 0 then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j0)
      rw [hY_at j0, ite_eq_right hj0_ns, ite_eq_right hj0_nt, ite_eq_left rfl] at hsingle
      exact hsingle
    linarith only [h0, hge]
  have heig_all : ∀ i, hY_herm.eigenvalues i = Es' ∨ hY_herm.eigenvalues i = Et' ∨ hY_herm.eigenvalues i = 0 := fun i => by
    let f_bad : ℝ → ℝ := fun x => if x ≠ Es' ∧ x ≠ Et' ∧ x ≠ 0 then 1 else 0
    have h0 : ∑ k, f_bad (hY_herm.eigenvalues k) = 0 := by
      rw [hsum_Y f_bad]; refine Finset.sum_eq_zero fun j _ => ?_
      rw [hY_at j]; dsimp only [f_bad]
      by_cases hjs : j ∈ S_s
      · rw [ite_eq_left hjs, ite_eq_right (fun hc => hc.1 rfl)]
      · by_cases hjt : j ∈ S_t
        · rw [ite_eq_right hjs, ite_eq_left hjt, ite_eq_right (fun hc => hc.2.1 rfl)]
        · rw [ite_eq_right hjs, ite_eq_right hjt, ite_eq_right (fun hc => hc.2.2 rfl)]
    have hle0 : f_bad (hY_herm.eigenvalues i) ≤ 0 := by
      have h1 := Finset.single_le_sum (f := fun k => f_bad (hY_herm.eigenvalues k))
        (fun k _ => by dsimp only [f_bad]; split_ifs <;> norm_num) (Finset.mem_univ i)
      linarith only [h1, h0]
    by_contra hnot; push Not at hnot
    have h1 : f_bad (hY_herm.eigenvalues i) = 1 := by dsimp only [f_bad]; rw [ite_eq_left hnot]
    linarith only [h1, hle0]
  have hmean_st : |(Es' + 3 * Et') / 4| ≤ 2 * err_Y := by
    have hY_tr : (Y.trace).re = ((2 ^ N : ℕ) : ℝ) * ((Es' + 3 * Et') / 4) := by
      have h1 := hermFunGen_trace_re hY_herm id
      rw [hermFunGen_id] at h1
      simp only [id_eq] at h1
      rw [h1, show (∑ i, hY_herm.eigenvalues i) = ∑ i, id (hY_herm.eigenvalues i) from rfl, hsum_Y id]
      simp only [id_eq, hY_at]
      have hsplit : ∑ j, (if j ∈ S_s then Es' else if j ∈ S_t then Et' else 0) =
          (∑ j, if j ∈ S_s then Es' else 0) + (∑ j, if j ∈ S_t then Et' else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjs : j ∈ S_s
        · have hjnt : j ∉ S_t := Finset.disjoint_left.mp hdisj_st hjs
          simp only [hjs, hjnt, ↓reduceIte, add_zero]
        · simp only [hjs, ↓reduceIte, zero_add]
      rw [hsplit]
      simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hcs, hct]
      have hpow : (2 ^ N : ℝ) = 4 * (2 ^ (N - 2) : ℝ) := by
        have hnat : 2 ^ N = 4 * 2 ^ (N - 2) := by
          have : 2 ^ N = 2 ^ ((N - 2) + 2) := by congr 1; omega
          rw [this, pow_add]; ring
        exact_mod_cast hnat
      push_cast; rw [hpow]; ring
    have htr_rel : (Y.trace).re = ((Proj * H).trace).re - z0 * (2 ^ N : ℝ) := by
      have hcyc : Y.trace = (Proj * H).trace - ((z0 : ℝ) : ℂ) * Proj.trace := by
        dsimp only [Y, PauliCluster.shiftedHam, z0]
        rw [Matrix.trace_mul_comm _ Proj, ← Matrix.mul_assoc,
          PauliCluster.lowEnergyProj_mul_self hH B ε,
          mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
      rw [hcyc, Complex.sub_re, Complex.re_ofReal_mul, hProj_tr]
    have heq_mean : (Es' + 3 * Et') / 4 =
        (1 / ((2 ^ N : ℕ) : ℝ)) * ((Proj * H).trace).re - z0 := by
      have h2p : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by positivity
      have hcomb : ((2 ^ N : ℕ) : ℝ) * ((Es' + 3 * Et') / 4) =
          ((Proj * H).trace).re - z0 * ((2 ^ N : ℕ) : ℝ) := by
        rw [← hY_tr, htr_rel]; push_cast; rfl
      field_simp [h2p.ne']; linarith only [hcomb]
    rw [heq_mean]; exact_mod_cast hmean_raw
  have hweyl := weyl_singlet_triplet_kappa_bound huw hY_herm hω hocc_s hocc_t hocc_0 heig_all hmean_st hY_approx
  have hEtEs : Et' - Es' = Et - Es := by dsimp only [Es', Et']; ring
  rw [hEtEs] at hweyl
  have hκ_le : |κ| ≤ |Et - Es| + |κ - (Et - Es)| := by
    have h := abs_add_le (Et - Es) (κ - (Et - Es))
    rw [add_sub_cancel] at h; exact h
  have hηB_nn : 0 ≤ η_hi / B := div_nonneg hη_nn hB.le
  have h1 : 12 * err_Y = 468 * ε * |κ| + (1248 * ε + 24) * (η_hi / B) := by
    dsimp only [err_Y, w_Y]; ring
  have h2 : 468 * ε * |κ| ≤ 468 * ε * |Et - Es| + (1 / 2) * |κ - (Et - Es)| := by
    nlinarith only [hκ_le, hε1000, hε_nn, abs_nonneg (κ - (Et - Es))]
  have h3 : (1248 * ε + 24) * (η_hi / B) ≤ 26 * (η_hi / B) := by
    nlinarith only [hε1000, hηB_nn]
  linarith only [hweyl, h1, h2, h3]

open Classical in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Isolated Pair Readout & `CompSpectralSpec` (`isolated_pair_K_readout_and_spec`, Section 6.3, Eq. `eq:pair-k`)**:
    Given `P : Sec6Params h` and `H_pair : PairCouplingHyp h P`, there exist universal constants
    `c_pair > 0` and `L_pair0 ≥ max H_pair.L_sw0 (P.K_ξ * P.S.a_star0)` such that for EVERY `L ≥ L_pair0`,
    `m ∈ [L, 2 L]`, `d1, d2 ∈ {1, 2, 3}`, and `halfLen` with `L ≤ 2 * halfLen ≤ 2 * L`:
    1. `CompSpectralSpec 2 (pairSegs m d1 d2 halfLen) hval_p P.g_inv (min Es Et + shift_p) ((Es + 3 * Et) / 4 + shift_p)`!
    2. For ANY finite arm-index types `(Iu, pu)` (`|Iu| = d1`) and `(Iw, pw)` (`|Iw| = d2`),
       the 2-qubit pair contraction ratio `M_pair_s t s` at `t = P.B L` and `t = 2 * P.B L` converges
       entrywise as `s → ∞` to `M_pair_B, M_pair_2B` obeying:
       `opNormBoundGen (B⁻¹ • (M_pair_B - M_pair_2B) - J_m • spinDot 2 0 1) (exp(-c_pair * L) * |J_m| + exp(-(4 * |log r_minus| + 100) * L))`! -/
theorem isolated_pair_K_readout_and_spec {h : BaseTraceHyp}
    (P : Sec6Params h) (H_pair : PairCouplingHyp h P) :
    ∃ (c_pair : ℝ) (L_pair0 : ℕ) (_hc_pair : 0 < c_pair)
      (_hL0_sw : H_pair.L_sw0 ≤ L_pair0)
      (hL0_K : 24 * P.K_ξ * (P.S.a_star0 + 2) ≤ L_pair0),
      ∀ (L m d1 d2 halfLen : ℕ) (hL : L_pair0 ≤ L)
        (hm_lo : L ≤ m) (_hm_hi : m ≤ 2 * L)
        (_hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 3) (_hd2_lo : 1 ≤ d2) (hd2_hi : d2 ≤ 3)
        (hh_lo : L ≤ 2 * halfLen) (_hh_hi : 2 * halfLen ≤ 2 * L),
        have hL2_p : 2 ≤ L := by have := P.hK_ξ; have := P.S.ha_star0; nlinarith [hL0_K, hL]
        have hval_p : ValidSegs 2 (pairSegs m d1 d2 halfLen) :=
          pairSegs_valid (by omega) (by omega)
        let Es := H_pair.E_s m d1 d2 halfLen
        let Et := H_pair.E_t m d1 d2 halfLen
        let Jm := Et - Es
        let shift_p := (segsTotalDiamonds (pairSegs m d1 d2 halfLen) : ℝ) / 4
        CompSpectralSpec 2 (pairSegs m d1 d2 halfLen) hval_p P.g_inv
          (min Es Et + shift_p) ((Es + 3 * Et) / 4 + shift_p) ∧
        ∀ {Iu Iw : Type} [Fintype Iu] [DecidableEq Iu] [Fintype Iw] [DecidableEq Iw]
          (hcu : Fintype.card Iu = d1) (hcw : Fintype.card Iw = d2) (pu : Iu) (pw : Iw),
          let a := L / P.K_ξ
          have haS : P.S.a_star0 ≤ a :=
            (Nat.le_div_iff_mul_le (by have := P.hK_ξ; omega)).mpr (by nlinarith [hL0_K, hL])
          have ha1 : 1 ≤ a := le_trans (by have := P.S.ha_star0; omega) haS
          let C_pair : ℝ → ℕ → (Fin 2 → Fin 4) → ℂ := fun t s p =>
            let w_h := Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ (halfLen - a) *ᵥ StarJoining.freeVec s)
            NetworkContraction.contractPair
              (gpVec (starPiece Iu a ha1) (localStarPauliOf P.S (by omega) a haS (p 0)) s t)
              (gpVec (starPiece Iw a ha1) (localStarPauliOf P.S (by omega) a haS (p 1)) s t)
              pu pw ((normTransferMat h s t) ^ (m - 2 * a)) (fun _ => w_h) (fun _ => w_h)
          let M_pair_s : ℝ → ℕ → Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := fun t s =>
            (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) +
              (C_pair t s 0)⁻¹ • ∑ p ∈ (Finset.univ : Finset (Fin 2 → Fin 4)).erase 0,
                C_pair t s p • pauliStr 2 p
          ∃ M_pair_B M_pair_2B : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ,
            (∀ i j, Tendsto (fun s => M_pair_s (P.B L) s i j) atTop (nhds (M_pair_B i j))) ∧
            (∀ i j, Tendsto (fun s => M_pair_s (2 * P.B L) s i j) atTop (nhds (M_pair_2B i j))) ∧
            opNormBoundGen
              ((((P.B L : ℝ) : ℂ)⁻¹) • (M_pair_B - M_pair_2B) -
                ((Jm : ℝ) : ℂ) • spinDot 2 ⟨0, by omega⟩ ⟨1, by omega⟩)
              (Real.exp (-c_pair * (L : ℝ)) * |Jm| +
                Real.exp (-(4 * |Real.log P.r_minus| + 100) * (L : ℝ))) := by
  obtain ⟨C_Lsub, hCLsub_ge, hsub_spec⟩ := subset_uniform_gap_and_compSpectralSpec P
  have h2CB : 1 ≤ 2 * P.C_B := by linarith [P.C_B_ge_8]
  obtain ⟨c_net, C_Lnet, hc_net, hCLnet_ge, hfilt_eArm⟩ :=
    filter_and_log_bounds_of_eArm P.S (2 * P.C_B) h2CB P.K_ξ P.hK_ξ
  let c_pair : ℝ := min (c_net / 2) (P.c_g / 2)
  have hc_pair : 0 < c_pair := lt_min (by positivity) (by positivity [P.hc_g])
  let g_min : ℝ := min H_pair.g_pair ((1 : ℝ) / (4 * (P.g_inv : ℝ)))
  have hginv_pos : (0 : ℝ) < (P.g_inv : ℝ) := by exact_mod_cast P.hg_inv
  have hg_min_pos : 0 < g_min := lt_min H_pair.hg_pair (by positivity)
  have hrp_pos : 0 < P.r_plus := lt_trans P.hr_minus P.hr_lt
  let r_gap : ℝ := -Real.log P.r_plus
  have hr_gap_pos : 0 < r_gap := neg_pos.mpr (Real.log_neg hrp_pos P.hr_plus)
  let L_pair0 : ℕ :=
    max (max H_pair.L_sw0 (max (24 * P.K_ξ * (P.S.a_star0 + 2)) 10))
      (max (Nat.ceil (max C_Lsub C_Lnet * (Real.log 8 + 1)) + 1)
        (max (Nat.ceil ((2 * Real.log 150000 + 2) / c_net) + 1)
          (Nat.ceil ((H_pair.C_sw ^ 2 / r_gap + Real.log (2 / g_min) + 2) / (r_gap / 2)) + 1)))
  have hL0_sw : H_pair.L_sw0 ≤ L_pair0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL0_K : 24 * P.K_ξ * (P.S.a_star0 + 2) ≤ L_pair0 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hL0_10 : 10 ≤ L_pair0 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  refine ⟨c_pair, L_pair0, hc_pair, hL0_sw, hL0_K, ?_⟩
  intro L m d1 d2 halfLen hL hm_lo hm_hi hd1_lo hd1_hi hd2_lo hd2_hi hh_lo hh_hi
    _hL2_p hval_p Es Et Jm shift_p
  have hL_sw : H_pair.L_sw0 ≤ L := le_trans hL0_sw hL
  have hL_oddB : P.L_odd_B ≤ L := le_trans (le_trans (le_max_left _ _) H_pair.hL_sw0) hL_sw
  have hL2 : 2 ≤ L := by have := P.hL_odd_B; omega
  have hL10 : 10 ≤ L := le_trans hL0_10 hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hB_pos : 0 < P.B L := by unfold Sec6Params.B; have := P.C_B_ge_8; nlinarith only [this, hL_pos]
  let Np : ℕ := 2 + (d1 - 1) + (d2 - 1)
  have hNp_ge2 : 2 ≤ Np := by dsimp [Np]; omega
  have hNp_le6 : Np ≤ 6 := by dsimp [Np]; omega
  let es := pairExtEdges m d1 d2 halfLen
  have hv_es := pairExtEdges_valid (d1 := d1) (d2 := d2) hm_lo hm_hi hh_lo hh_hi
  let src : Fin es.length → Fin Np := fun e => ⟨(es[e.val]'e.isLt).1, (hv_es _ (List.getElem_mem e.isLt)).1⟩
  let dst : Fin es.length → Fin Np := fun e => ⟨(es[e.val]'e.isLt).2.1, (hv_es _ (List.getElem_mem e.isLt)).2.1⟩
  have hdeg_all := pairExtEdges_deg_card hd1_lo hd2_lo hm_lo hm_hi hh_lo hh_hi
  have hdeg : ∀ v : Fin Np, Fintype.card (Inc src dst v) ≤ 3 := fun v => by
    by_cases hv0 : v.val = 0
    · have hv_eq : v = ⟨0, by dsimp [Np]; omega⟩ := Fin.ext hv0
      rw [hv_eq, hdeg_all.1]; exact hd1_hi
    · by_cases hv1 : v.val = 1
      · have hv_eq : v = ⟨1, by dsimp [Np]; omega⟩ := Fin.ext hv1
        rw [hv_eq, hdeg_all.2.1]; exact hd2_hi
      · obtain ⟨ew, _, hedst, huniq⟩ := hdeg_all.2.2 v (by omega)
        have hsub : (Finset.univ : Finset (Inc src dst v)) ⊆ {⟨(ew, true), hedst⟩} := fun p _ => by
          rw [Finset.mem_singleton]; exact huniq p
        have hc := Finset.card_le_card hsub
        rw [Finset.card_univ, Finset.card_singleton] at hc; omega
  have hL_CL : max C_Lsub C_Lnet * (Real.log ((Np : ℝ) + 2) + 1) ≤ (L : ℝ) := by
    have hNp_le6r : (Np : ℝ) ≤ 6 := by exact_mod_cast hNp_le6
    have hlog_le : Real.log ((Np : ℝ) + 2) ≤ Real.log 8 :=
      Real.log_le_log (by positivity) (by linarith)
    have hmax_nn : 0 ≤ max C_Lsub C_Lnet := le_trans (by positivity) (le_trans hCLnet_ge (le_max_right _ _))
    have hceil_le : max C_Lsub C_Lnet * (Real.log 8 + 1) ≤ (L : ℝ) := by
      have h1 : Nat.ceil (max C_Lsub C_Lnet * (Real.log 8 + 1)) + 1 ≤ L :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
      have h2 : (Nat.ceil (max C_Lsub C_Lnet * (Real.log 8 + 1)) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (max C_Lsub C_Lnet * (Real.log 8 + 1)) ≤ L)
      exact le_trans (Nat.le_ceil _) h2
    nlinarith only [hlog_le, hmax_nn, hceil_le]
  have hNp_ge2r : (2 : ℝ) ≤ (Np : ℝ) := by exact_mod_cast hNp_ge2
  have hlog_nn_Np : 0 ≤ Real.log ((Np : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hL_Csub : C_Lsub * (Real.log ((Np : ℝ) + 2) + 1) ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hlog_nn_Np])) hL_CL
  have hL_Cnet : C_Lnet * (Real.log ((Np : ℝ) + 2) + 1) ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith only [hlog_nn_Np])) hL_CL
  have hL_CLg : P.C_Lg * (Real.log ((Np : ℝ) + 2) + 1) ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hCLsub_ge (by linarith only [hlog_nn_Np])) hL_Csub
  have hvalid2_es : ∀ e ∈ es, e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2 := fun e he =>
    ⟨(hv_es e he).2.2.1, le_trans hL2 (hv_es e he).2.2.2.1⟩
  -- Bound `|Jm| < g_min` and `0 < |Jm|`!
  obtain ⟨hJ_lo, hJ_hi, hcard_s, hcard_t, hdich_st⟩ :=
    H_pair.hpair L m d1 d2 halfLen hL_sw hm_lo hm_hi hd1_lo hd1_hi hd2_lo hd2_hi hh_lo hh_hi
  have hrhoB_bds := P.hodd_B L hL_oddB
  have hrhoB_lo : P.r_minus ≤ P.rhoB L hL2 := hrhoB_bds.1
  have hrhoB_hi : P.rhoB L hL2 ≤ P.r_plus := hrhoB_bds.2.1
  have hJ_pos : 0 < |Jm| := by
    have h1 : 0 < P.rhoB L hL2 ^ m * Real.exp (-H_pair.C_sw * Real.sqrt (L : ℝ)) :=
      mul_pos (pow_pos (lt_of_lt_of_le P.hr_minus hrhoB_lo) m) (Real.exp_pos _)
    exact lt_of_lt_of_le h1 hJ_lo
  have hEs_ne_Et : Es ≠ Et := fun heq => by
    have : Jm = 0 := by dsimp only [Jm]; linarith
    rw [this, abs_zero] at hJ_pos; exact lt_irrefl 0 hJ_pos
  have hJ_lt_gmin : |Jm| < g_min := by
    have hpow_le : P.rhoB L hL2 ^ m ≤ P.r_plus ^ L := by
      have h1 : P.rhoB L hL2 ^ m ≤ P.r_plus ^ m :=
        pow_le_pow_left₀ (le_trans P.hr_minus.le hrhoB_lo) hrhoB_hi m
      have h2 : P.r_plus ^ m ≤ P.r_plus ^ L := pow_le_pow_of_le_one hrp_pos.le P.hr_plus.le hm_lo
      exact le_trans h1 h2
    have hsq_le := pow_mul_exp_sqrt_le hrp_pos P.hr_plus H_pair.hC_sw L
    have hL_rg : (H_pair.C_sw ^ 2 / r_gap + Real.log (2 / g_min) + 2) / (r_gap / 2) ≤ (L : ℝ) := by
      have h1 : Nat.ceil ((H_pair.C_sw ^ 2 / r_gap + Real.log (2 / g_min) + 2) / (r_gap / 2)) + 1 ≤ L :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
      have h2 : (Nat.ceil ((H_pair.C_sw ^ 2 / r_gap + Real.log (2 / g_min) + 2) / (r_gap / 2)) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((H_pair.C_sw ^ 2 / r_gap + Real.log (2 / g_min) + 2) / (r_gap / 2)) ≤ L)
      exact le_trans (Nat.le_ceil _) h2
    have hexp_le : Real.exp (H_pair.C_sw ^ 2 / r_gap) * Real.exp (-(r_gap / 2) * (L : ℝ)) ≤ g_min / 2 := by
      rw [← Real.exp_add]
      have hmul := mul_le_mul_of_nonneg_left hL_rg (by positivity : (0 : ℝ) ≤ r_gap / 2)
      rw [mul_div_cancel₀ _ (by positivity : r_gap / 2 ≠ 0)] at hmul
      have hlog_eq : Real.exp (-Real.log (2 / g_min)) = g_min / 2 := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      rw [← hlog_eq]; exact Real.exp_le_exp.mpr (by linarith only [hmul])
    calc |Jm| ≤ P.rhoB L hL2 ^ m * Real.exp (H_pair.C_sw * Real.sqrt (L : ℝ)) := hJ_hi
      _ ≤ P.r_plus ^ L * Real.exp (H_pair.C_sw * Real.sqrt (L : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ ≤ Real.exp (H_pair.C_sw ^ 2 / r_gap) * Real.exp (-(r_gap / 2) * (L : ℝ)) := hsq_le
      _ ≤ g_min / 2 := hexp_le
      _ < g_min := by linarith only [hg_min_pos]
  -- Step 1: Apply `hsub_spec` to `verts = [0, 1]`, `intact = [0]` → `CompSpectralSpec` for `pairSegs`!
  have hsub_01 := hsub_spec (by omega : 1 ≤ Np) es L hL_Csub hv_es hdeg [0, 1]
    (by simp) (fun v hv => by simp at hv; rcases hv with rfl | rfl <;> omega)
    [0] (fun k hk hc => by
      have hk0 : k = 0 := by simpa using hc
      subst hk0; rw [pairExtEdges_getElem m d1 d2 halfLen hk]; simp)
  have heq_p : subsetSegs es [0, 1] [0] = pairSegs m d1 d2 halfLen :=
    pairSegs_eq_subsetSegs_pairExt m d1 d2 halfLen
  have hpair_sub :
      let hHp := segsActHam_isHermitian 2 (pairSegs m d1 d2 halfLen) hval_p
      let E0p := hermGroundEnergy hHp
      let W := 64 * Real.exp (-P.c_g * (L : ℝ))
      let Plow := hermFunGen hHp (fun lam => if lam < E0p + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0)
      let zb := ((Plow * segsActHam 2 (pairSegs m d1 d2 halfLen) hval_p).trace).re / ((2 ^ 2 : ℕ) : ℝ)
      W ≤ (1 : ℝ) / (8 * (P.g_inv : ℝ)) ∧
      (Finset.univ.filter fun i => hHp.eigenvalues i ≤ E0p + W).card = 4 ∧
      (∀ i, hHp.eigenvalues i ≤ E0p + W ∨ E0p + P.g_net ≤ hHp.eigenvalues i) ∧
      CompSpectralSpec 2 (pairSegs m d1 d2 halfLen) hval_p P.g_inv (E0p + shift_p) (zb + shift_p) := by
    have htr : ∀ (segs' : List WireSeg) (hseq : segs' = pairSegs m d1 d2 halfLen) (hv' : ValidSegs 2 segs'),
        let hHp := segsActHam_isHermitian 2 segs' hv'
        let E0p := hermGroundEnergy hHp
        let W := 64 * Real.exp (-P.c_g * (L : ℝ))
        let Plow := hermFunGen hHp (fun lam => if lam < E0p + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0)
        let zb := ((Plow * segsActHam 2 segs' hv').trace).re / ((2 ^ 2 : ℕ) : ℝ)
        let sh := (segsTotalDiamonds segs' : ℝ) / 4
        (W ≤ (1 : ℝ) / (8 * (P.g_inv : ℝ)) ∧
         (Finset.univ.filter fun i => hHp.eigenvalues i ≤ E0p + W).card = 4 ∧
         (∀ i, hHp.eigenvalues i ≤ E0p + W ∨ E0p + P.g_net ≤ hHp.eigenvalues i) ∧
         CompSpectralSpec 2 segs' hv' P.g_inv (E0p + sh) (zb + sh)) →
        (let hHp2 := segsActHam_isHermitian 2 (pairSegs m d1 d2 halfLen) hval_p
         let E0p2 := hermGroundEnergy hHp2
         let Plow2 := hermFunGen hHp2 (fun lam => if lam < E0p2 + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0)
         let zb2 := ((Plow2 * segsActHam 2 (pairSegs m d1 d2 halfLen) hval_p).trace).re / ((2 ^ 2 : ℕ) : ℝ)
         W ≤ (1 : ℝ) / (8 * (P.g_inv : ℝ)) ∧
         (Finset.univ.filter fun i => hHp2.eigenvalues i ≤ E0p2 + W).card = 4 ∧
         (∀ i, hHp2.eigenvalues i ≤ E0p2 + W ∨ E0p2 + P.g_net ≤ hHp2.eigenvalues i) ∧
         CompSpectralSpec 2 (pairSegs m d1 d2 halfLen) hval_p P.g_inv (E0p2 + shift_p) (zb2 + shift_p)) := by
      intro _ hseq hv'; subst hseq; intro _ _ _ _ _ _ h; exact h
    exact htr (subsetSegs es [0, 1] [0]) heq_p (subsetSegs_valid hvalid2_es) hsub_01
  set hHp := segsActHam_isHermitian 2 (pairSegs m d1 d2 halfLen) hval_p
  set E0p := hermGroundEnergy hHp
  set W := 64 * Real.exp (-P.c_g * (L : ℝ))
  have hE0p_eq : E0p = min Es Et := by
    have hocc_s : (Finset.univ.filter fun i => hHp.eigenvalues i = Es).Nonempty :=
      Finset.card_pos.mp (by rw [hcard_s]; norm_num)
    have hocc_t : (Finset.univ.filter fun i => hHp.eigenvalues i = Et).Nonempty :=
      Finset.card_pos.mp (by rw [hcard_t]; norm_num)
    obtain ⟨is0, his0⟩ := hocc_s
    obtain ⟨it0, hit0⟩ := hocc_t
    have hle1 : E0p ≤ Es := by
      dsimp only [E0p]
      rw [← (Finset.mem_filter.mp his0).2, ← matGroundEnergy_eq_hermGroundEnergy_local hHp]
      exact matGroundEnergy_le_eigenvalue_gen hHp is0
    have hle2 : E0p ≤ Et := by
      dsimp only [E0p]
      rw [← (Finset.mem_filter.mp hit0).2, ← matGroundEnergy_eq_hermGroundEnergy_local hHp]
      exact matGroundEnergy_le_eigenvalue_gen hHp it0
    apply le_antisymm (le_min hle1 hle2)
    obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_matGroundEnergy_gen hHp
    dsimp only [E0p]
    rw [← matGroundEnergy_eq_hermGroundEnergy_local hHp, ← hi₀]
    rcases hdich_st i₀ with h | h | h
    · rw [h]; exact min_le_left _ _
    · rw [h]; exact min_le_right _ _
    · linarith only [h, H_pair.hg_pair]
  -- Also strengthen `hdich_st` to gap `P.g_net`!
  have hpair_dich_gnet : ∀ i, hHp.eigenvalues i = Es ∨ hHp.eigenvalues i = Et ∨
      min Es Et + P.g_net ≤ hHp.eigenvalues i := by
    have hEs_lt : Es < E0p + P.g_net := by
      rw [hE0p_eq]; have h1 : g_min ≤ (1 : ℝ) / (4 * (P.g_inv : ℝ)) := min_le_right _ _
      have h2 : (1 : ℝ) / (4 * (P.g_inv : ℝ)) < P.g_net := by
        have hdiv : (1 : ℝ) / (4 * (P.g_inv : ℝ)) < (1 : ℝ) / (P.g_inv : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) hginv_pos]; nlinarith only [hginv_pos]
        linarith only [hdiv, P.hginv_le]
      rcases le_total Es Et with hle | hle
      · rw [min_eq_left hle]; linarith only [P.hg_net]
      · rw [min_eq_right hle]; have := abs_of_nonpos (by linarith only [hle] : Jm ≤ 0)
        dsimp only [Jm] at this; linarith only [hJ_lt_gmin, h1, h2, this]
    have hEt_lt : Et < E0p + P.g_net := by
      rw [hE0p_eq]; have h1 : g_min ≤ (1 : ℝ) / (4 * (P.g_inv : ℝ)) := min_le_right _ _
      have h2 : (1 : ℝ) / (4 * (P.g_inv : ℝ)) < P.g_net := by
        have hdiv : (1 : ℝ) / (4 * (P.g_inv : ℝ)) < (1 : ℝ) / (P.g_inv : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) hginv_pos]; nlinarith only [hginv_pos]
        linarith only [hdiv, P.hginv_le]
      rcases le_total Es Et with hle | hle
      · rw [min_eq_left hle]; have := abs_of_nonneg (by linarith only [hle] : 0 ≤ Jm)
        dsimp only [Jm] at this; linarith only [hJ_lt_gmin, h1, h2, this]
      · rw [min_eq_right hle]; linarith only [P.hg_net]
    have hsub_st : (Finset.univ.filter fun i => hHp.eigenvalues i = Es) ∪
        (Finset.univ.filter fun i => hHp.eigenvalues i = Et) ⊆
        Finset.univ.filter fun i => hHp.eigenvalues i ≤ E0p + W := fun i hi => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hi with hs | ht
      · have he := (Finset.mem_filter.mp hs).2
        exact (hpair_sub.2.2.1 i).resolve_right (by linarith only [he, hEs_lt])
      · have he := (Finset.mem_filter.mp ht).2
        exact (hpair_sub.2.2.1 i).resolve_right (by linarith only [he, hEt_lt])
    have hdisj_st : Disjoint (Finset.univ.filter fun i => hHp.eigenvalues i = Es)
        (Finset.univ.filter fun i => hHp.eigenvalues i = Et) := by
      rw [Finset.disjoint_left]; intro i hs ht
      exact hEs_ne_Et ((Finset.mem_filter.mp hs).2.symm.trans (Finset.mem_filter.mp ht).2)
    have hcard_u : ((Finset.univ.filter fun i => hHp.eigenvalues i = Es) ∪
        (Finset.univ.filter fun i => hHp.eigenvalues i = Et)).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj_st, hcard_s, hcard_t]
    have heq_set : (Finset.univ.filter fun i => hHp.eigenvalues i = Es) ∪
        (Finset.univ.filter fun i => hHp.eigenvalues i = Et) =
        Finset.univ.filter fun i => hHp.eigenvalues i ≤ E0p + W :=
      Finset.eq_of_subset_of_card_le hsub_st (by rw [hcard_u, hpair_sub.2.1])
    intro i
    rcases hpair_sub.2.2.1 i with hlo | hhi
    · have him : i ∈ Finset.univ.filter fun j => hHp.eigenvalues j ≤ E0p + W :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩
      rw [← heq_set, Finset.mem_union] at him
      rcases him with hs | ht
      · exact Or.inl (Finset.mem_filter.mp hs).2
      · exact Or.inr (Or.inl (Finset.mem_filter.mp ht).2)
    · change E0p + P.g_net ≤ hHp.eigenvalues i at hhi
      rw [hE0p_eq] at hhi; exact Or.inr (Or.inr hhi)
  have hcomp_spec : CompSpectralSpec 2 (pairSegs m d1 d2 halfLen) hval_p P.g_inv
      (min Es Et + shift_p) ((Es + 3 * Et) / 4 + shift_p) := by
    have hzb_eq :
        ((hermFunGen hHp (fun lam => if lam < E0p + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0) *
          segsActHam 2 (pairSegs m d1 d2 halfLen) hval_p).trace).re / ((2 ^ 2 : ℕ) : ℝ) =
        (Es + 3 * Et) / 4 := by
      have hmul : hermFunGen hHp (fun lam => if lam < E0p + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0) *
          segsActHam 2 (pairSegs m d1 d2 halfLen) hval_p =
          hermFunGen hHp (fun lam => (if lam < E0p + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0) * lam) := by
        conv_lhs => arg 2; rw [← hermFunGen_id hHp]
        rw [hermFunGen_mul]; rfl
      rw [hmul, hermFunGen_trace_re]
      have hlt_s : Es < E0p + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 := by
        rw [hE0p_eq]; have h1 : g_min ≤ (1 : ℝ) / (4 * (P.g_inv : ℝ)) := min_le_right _ _
        rcases le_total Es Et with hle | hle
        · rw [min_eq_left hle]; linarith [div_pos (div_pos one_pos hginv_pos) two_pos]
        · rw [min_eq_right hle]; have := abs_of_nonpos (by linarith only [hle] : Jm ≤ 0)
          dsimp only [Jm] at this
          have h42 : (1 : ℝ) / (4 * (P.g_inv : ℝ)) < ((1 : ℝ) / (P.g_inv : ℝ)) / 2 := by
            rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hginv_pos]
          linarith only [hJ_lt_gmin, h1, h42, this]
      have hlt_t : Et < E0p + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 := by
        rw [hE0p_eq]; have h1 : g_min ≤ (1 : ℝ) / (4 * (P.g_inv : ℝ)) := min_le_right _ _
        rcases le_total Es Et with hle | hle
        · rw [min_eq_left hle]; have := abs_of_nonneg (by linarith only [hle] : 0 ≤ Jm)
          dsimp only [Jm] at this
          have h42 : (1 : ℝ) / (4 * (P.g_inv : ℝ)) < ((1 : ℝ) / (P.g_inv : ℝ)) / 2 := by
            rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hginv_pos]
          linarith only [hJ_lt_gmin, h1, h42, this]
        · rw [min_eq_right hle]; linarith [div_pos (div_pos one_pos hginv_pos) two_pos]
      have hcongr : ∀ i,
          (if hHp.eigenvalues i < E0p + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then (1 : ℝ) else 0) * hHp.eigenvalues i =
          (if hHp.eigenvalues i = Es then Es else 0) + (if hHp.eigenvalues i = Et then Et else 0) := fun i => by
        rcases hpair_dich_gnet i with hs | ht | hhi
        · rw [hs, ite_eq_left hlt_s, ite_eq_left rfl, ite_eq_right hEs_ne_Et]; ring
        · rw [ht, ite_eq_left hlt_t, ite_eq_right hEs_ne_Et.symm, ite_eq_left rfl]; ring
        · have hge : ¬ hHp.eigenvalues i < E0p + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 := by
            rw [hE0p_eq]; linarith only [hhi, P.hginv_le, hginv_pos,
              div_pos one_pos hginv_pos]
          have hns : hHp.eigenvalues i ≠ Es := by linarith only [hge, hlt_s]
          have hnt : hHp.eigenvalues i ≠ Et := by linarith only [hge, hlt_t]
          rw [ite_eq_right hge, ite_eq_right hns, ite_eq_right hnt]; ring
      rw [Finset.sum_congr rfl fun i _ => hcongr i, Finset.sum_add_distrib]
      have hcs' : (Finset.univ.filter fun i => hHp.eigenvalues i = Es).card = 1 := by convert hcard_s
      have hct' : (Finset.univ.filter fun i => hHp.eigenvalues i = Et).card = 3 := by convert hcard_t
      simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
      rw [hcs', hct']; push_cast; ring
    have hsp := hpair_sub.2.2.2
    change CompSpectralSpec 2 (pairSegs m d1 d2 halfLen) hval_p P.g_inv (E0p + shift_p)
      (((hermFunGen hHp (fun lam => if lam < E0p + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0) *
        segsActHam 2 (pairSegs m d1 d2 halfLen) hval_p).trace).re / ((2 ^ 2 : ℕ) : ℝ) + shift_p) at hsp
    rwa [hzb_eq, hE0p_eq] at hsp
  refine ⟨hcomp_spec, ?_⟩
  -- Step 2: Convergence & readout of `M_pair_s` on ANY `(Iu, Iw, pu, pw)`!
  intro Iu Iw _ _ _ _ hcu hcw pu pw a haS ha1 C_pair M_pair_s
  have he0_lt : 0 < es.length := by rw [pairExtEdges_length]; omega
  set v0 : Fin Np := ⟨0, by dsimp [Np]; omega⟩
  set v1 : Fin Np := ⟨1, by dsimp [Np]; omega⟩
  set e0 : Fin es.length := ⟨0, he0_lt⟩
  have hsrc0 : src e0 = v0 := by apply Fin.ext; dsimp [src, es, e0, v0]; rw [pairExtEdges_getElem]; simp
  have hdst0 : dst e0 = v1 := by apply Fin.ext; dsimp [dst, es, e0, v1]; rw [pairExtEdges_getElem]; simp
  set p0 : Inc src dst v0 := ⟨(e0, false), hsrc0⟩
  set p1 : Inc src dst v1 := ⟨(e0, true), hdst0⟩
  obtain ⟨φ0, hφ0⟩ := exists_equiv_map_point (hdeg_all.1.trans hcu.symm) p0 pu
  obtain ⟨φ1, hφ1⟩ := exists_equiv_map_point (hdeg_all.2.1.trans hcw.symm) p1 pw
  let I_v : Fin Np → Type := fun v =>
    if v.val = 0 then Iu else if v.val = 1 then Iw else Inc src dst v
  let _ : ∀ v : Fin Np, Fintype (I_v v) := fun v => by
    dsimp [I_v]; split_ifs <;> infer_instance
  let _ : ∀ v : Fin Np, DecidableEq (I_v v) := fun v => by
    dsimp [I_v]; split_ifs <;> infer_instance
  let φ : ∀ v : Fin Np, Inc src dst v ≃ I_v v := fun v =>
    if hv0 : v.val = 0 then
      (Equiv.cast (congrArg (Inc src dst) (Fin.ext hv0 : v = v0))).trans
        (φ0.trans (Equiv.cast (by dsimp [I_v]; rw [ite_eq_left hv0] : I_v v = Iu).symm))
    else if hv1 : v.val = 1 then
      (Equiv.cast (congrArg (Inc src dst) (Fin.ext hv1 : v = v1))).trans
        (φ1.trans (Equiv.cast (by dsimp [I_v]; rw [ite_eq_right hv0, ite_eq_left hv1] : I_v v = Iw).symm))
    else
      Equiv.cast (by dsimp [I_v]; rw [ite_eq_right hv0, ite_eq_right hv1] : I_v v = Inc src dst v).symm
  let U_v : ∀ v : Fin Np, Matrix (WireTrotter.StarIdx (Inc src dst v) a) (WireTrotter.StarIdx (Inc src dst v) a) ℂ :=
    fun v => localStarUnitaryReindex P.S (φ v) (by rw [← Fintype.card_congr (φ v)]; exact hdeg v) a haS
  have hUv_props : ∀ v : Fin Np,
      U_v v * (U_v v)ᴴ = 1 ∧ (U_v v)ᴴ * U_v v = 1 ∧
      ∀ β : Fin 3, U_v v * wireStarTotSpin (Inc src dst v) a β = wireStarTotSpin (Inc src dst v) a β * U_v v :=
    fun v =>
      let hp := localStarUnitaryReindex_props P.S (φ v) (by rw [← Fintype.card_congr (φ v)]; exact hdeg v) a haS
      ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hL_24K : 24 * P.K_ξ ≤ L := by
    have : 24 * P.K_ξ ≤ 24 * P.K_ξ * (P.S.a_star0 + 2) := Nat.le_mul_of_pos_right _ (by omega)
    exact le_trans this (le_trans hL0_K hL)
  have hm_ge_4a : ∀ e : Fin es.length, 2 * a + 1 ≤ cutHalfLen (es[e.val]'e.isLt).2.2 true ∧
      2 * a + 1 ≤ cutHalfLen (es[e.val]'e.isLt).2.2 false := fun e => by
    have hme : L ≤ (es[e.val]'e.isLt).2.2 := (hv_es _ (List.getElem_mem e.isLt)).2.2.2.1
    have ha_le : 12 * a ≤ L := by
      have hK12 := P.hK_ξ
      have h1 : P.K_ξ * a ≤ L := Nat.mul_div_le L P.K_ξ
      nlinarith
    unfold cutHalfLen; simp; omega
  have hvalid_es_a : ∀ e ∈ es, e.1 < Np ∧ e.2.1 < Np ∧ e.1 ≠ e.2.1 ∧ 2 * a + 2 ≤ e.2.2 := fun e he => by
    have h1 := hv_es e he
    have ha_le : 12 * a ≤ L := by
      have hK12 := P.hK_ξ
      have h1' : P.K_ξ * a ≤ L := Nat.mul_div_le L P.K_ξ
      nlinarith
    exact ⟨h1.1, h1.2.1, h1.2.2.1, by omega⟩
  have hval_ext : ValidSegs Np (subsetSegs es (List.range Np) [0]) := by
    simpa [List.length_range] using subsetSegs_valid (edges := es) (verts := List.range Np) (intact := [0]) hvalid2_es
  let mLen : Fin es.length → ℕ := fun e => (es[e.val]'e.isLt).2.2
  let bL : Fin es.length → ℕ := fun e => cutHalfLen (mLen e) true - a
  let bR : Fin es.length → ℕ := fun e => cutHalfLen (mLen e) false - a
  let x_p : Fin es.length → Bool := fun e => ([0] : List ℕ).contains e.val
  set E_ref := graphRefOffset h src dst mLen hdeg x_p
  obtain ⟨U_coord, hUc1, hUc2, hUc_tend⟩ :=
    coordActHam_equiv_and_tendsto_of_unitaries (h := h) es a ha1 hvalid_es_a hdeg
      U_v (fun v => ⟨(hUv_props v).1, (hUv_props v).2.1⟩) x_p [0] (fun _ => rfl)
  set H_ext_coord := U_coord * segsActHam Np (subsetSegs es (List.range Np) [0]) hval_ext * U_coordᴴ
  have hUcH : U_coord * segsActHam Np (subsetSegs es (List.range Np) [0]) hval_ext * U_coordᴴ = H_ext_coord := rfl
  have hH_ext_coord : H_ext_coord.IsHermitian := by
    dsimp only [H_ext_coord]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (segsActHam_isHermitian Np (subsetSegs es (List.range Np) [0]) hval_ext).eq, Matrix.mul_assoc]
  set H_ext_sh := H_ext_coord - ((E_ref : ℝ) : ℂ) • 1
  have hH_ext_sh : H_ext_sh.IsHermitian := by
    dsimp only [H_ext_sh]
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
      hH_ext_coord.eq, RCLike.star_def, Complex.conj_ofReal]
  have hUc_t1 : ∀ t : ℝ, 0 ≤ t → ∀ P_str : Fin Np → Fin 4,
      Tendsto (fun s : ℕ =>
        NetworkContraction.contractNet src dst
          (fun v => ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
            gpVec (starPiece (Inc src dst v) a ha1) (localStarPauli (U_v v) (P_str v)) s t)
          (normGraphWireMat h bL bR x_p s t))
        atTop (nhds (((pauliStr Np P_str ⊗ₖ (1 : Matrix _ _ ℂ)) * hermExp hH_ext_sh t).trace)) :=
    fun t ht => (hUc_tend hH_ext_coord hH_ext_sh ht).1
  have hUc_t2 : ∀ t : ℝ, 0 ≤ t → ∀ Q_str : Fin Np → Fin 4,
      Tendsto (fun s : ℕ =>
        NetworkContraction.contractNet src dst
          (fun v => ((Real.exp (2 * t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
            gpVec2 (starPiece (Inc src dst v) a ha1) (localStarPauli (U_v v) (Q_str v)) s t)
          (normGraphWireMat h bL bR x_p (2 * s) (2 * t)))
        atTop (nhds ((hermExp hH_ext_sh t * (pauliStr Np Q_str ⊗ₖ (1 : Matrix _ _ ℂ)) *
          hermExp hH_ext_sh t * (pauliStr Np Q_str ⊗ₖ (1 : Matrix _ _ ℂ))).trace)) :=
    fun t ht => (hUc_tend hH_ext_coord hH_ext_sh ht).2
  have hCB_ge8 := P.C_B_ge_8
  have hB_half_lo : (L : ℝ) / (2 * P.C_B) ≤ P.B L / 2 := by
    unfold Sec6Params.B
    have h1 : (1 : ℝ) / (2 * P.C_B) ≤ P.C_B / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hCB_ge8]
    have hrew : (L : ℝ) / (2 * P.C_B) = ((1 : ℝ) / (2 * P.C_B)) * (L : ℝ) := by ring
    rw [hrew]; nlinarith only [h1, hL_pos]
  have hB_half_hi : P.B L / 2 ≤ (2 * P.C_B) * (L : ℝ) := by
    unfold Sec6Params.B; nlinarith only [hCB_ge8, hL_pos]
  have hB_lo : (L : ℝ) / (2 * P.C_B) ≤ P.B L := by linarith only [hB_half_lo, hB_pos]
  have hB_hi : P.B L ≤ (2 * P.C_B) * (L : ℝ) := by unfold Sec6Params.B; nlinarith only [hCB_ge8, hL_pos]
  have h2B_lo : (L : ℝ) / (2 * P.C_B) ≤ 2 * P.B L := by linarith only [hB_lo, hB_pos]
  have h2B_hi : 2 * P.B L ≤ (2 * P.C_B) * (L : ℝ) := by unfold Sec6Params.B; ring_nf; exact le_rfl
  have hf_half := hfilt_eArm (by omega : 1 ≤ Np) es L hL_Cnet hv_es hdeg I_v φ haS x_p hH_ext_sh
    hB_half_lo hB_half_hi (hUc_t1 (P.B L / 2) (by positivity)) (hUc_t2 (P.B L / 2) (by positivity))
  have hf_B := hfilt_eArm (by omega : 1 ≤ Np) es L hL_Cnet hv_es hdeg I_v φ haS x_p hH_ext_sh
    hB_lo hB_hi (hUc_t1 (P.B L) hB_pos.le) (hUc_t2 (P.B L) hB_pos.le)
  have hf_2B := hfilt_eArm (by omega : 1 ≤ Np) es L hL_Cnet hv_es hdeg I_v φ haS x_p hH_ext_sh
    h2B_lo h2B_hi (hUc_t1 (2 * P.B L) (by positivity)) (hUc_t2 (2 * P.B L) (by positivity))
  -- Transport `P.hgap_full` across `U_coord` to `H_ext_coord` and invoke `shifted_filter_and_hi_bounds`!
  have hgap_ext_raw := P.hgap_full (by omega : 1 ≤ Np) es L hL_CLg hv_es hdeg [0]
  obtain ⟨hE0_coord, hsum_coord, hgap_coord_card, hgap_coord_dich⟩ :=
    conj_unitary_lowCluster_spec
      (segsActHam_isHermitian Np (subsetSegs es (List.range Np) [0]) hval_ext)
      hH_ext_coord hUc1 hUc2 hUcH
      (by convert hgap_ext_raw.2.1) (by convert hgap_ext_raw.2.2)
  have hBg_ge4 : 4 ≤ P.B L * P.g_net := by
    have h1 : P.B L * P.g_net = 4 * (2 * (P.C_pow : ℝ) * P.g_net) * (L : ℝ) := by
      unfold Sec6Params.B Sec6Params.C_B; ring
    have h2 : (200 : ℝ) ≤ 2 * (P.C_pow : ℝ) * P.g_net := by linarith only [P.hC_pow_gap, abs_nonneg (Real.log P.r_minus)]
    have hL10r : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL10
    nlinarith only [h1, h2, hL10r]
  set ε₀ : ℝ := 24 * Real.exp (-c_net * (L : ℝ))
  have hε₀_le : ε₀ ≤ 1 / 20 := by
    have hL_cnet : (2 * Real.log 150000 + 2) / c_net ≤ (L : ℝ) := by
      have h1 : Nat.ceil ((2 * Real.log 150000 + 2) / c_net) + 1 ≤ L :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
      have h2 : (Nat.ceil ((2 * Real.log 150000 + 2) / c_net) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((2 * Real.log 150000 + 2) / c_net) ≤ L)
      exact le_trans (Nat.le_ceil _) h2
    have hmul := mul_le_mul_of_nonneg_left hL_cnet hc_net.le
    rw [mul_div_cancel₀ _ hc_net.ne'] at hmul
    have hexp : Real.exp (-c_net * (L : ℝ)) ≤ (150000 : ℝ)⁻¹ := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 150000), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith only [hmul, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 150000)])
    dsimp only [ε₀]; linarith only [hexp]
  obtain ⟨ω_ext, hω_ext, hfilt_B⟩ := hf_B.2.2.2
  obtain ⟨_, _, hr_ext, hptr_ext, hA_P_ext, hη_hi_ext⟩ :=
    shifted_filter_and_hi_bounds hH_ext_coord hB_pos (by dsimp only [ε₀]; positivity) hε₀_le
      (by positivity)
      (le_trans hgap_ext_raw.1 (by linarith only [P.hg_net])) hBg_ge4
      hH_ext_sh hf_half.2.2.1 hf_B.2.1 hf_B.2.2.1 hω_ext hfilt_B hf_2B.2.1
      hgap_coord_dich hgap_coord_card
  set ε_ext : ℝ := 5 * ε₀
  set η_hi_ext : ℝ := 2 * Real.exp (-P.B L * P.g_net / 4)
  -- Step 2A: Exact factorization of `contractNet` on `pairExtEdges` for ANY `t > 0`!
  have hnormW_eq : ∀ (t : ℝ) (s : ℕ),
      normGraphWireMat h bL bR x_p s t =
        fun e : Fin es.length =>
          if e.val = 0 then (normTransferMat h s t) ^ (m - 2 * a)
          else NetworkContraction.outerR
            (Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ (halfLen - a) *ᵥ StarJoining.freeVec s))
            (Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ (halfLen - a) *ᵥ StarJoining.freeVec s)) := fun t s => by
    funext e
    unfold normGraphWireMat
    by_cases he0 : e.val = 0
    · have hx : x_p e = true := by simp [x_p, he0]
      rw [ite_eq_left hx, ite_eq_left he0]
      congr 1
      have hme : mLen e = m := by dsimp [mLen, es]; rw [pairExtEdges_getElem]; simp [he0]
      have ha4 : 2 * a + 1 ≤ cutHalfLen (mLen e) true ∧ 2 * a + 1 ≤ cutHalfLen (mLen e) false := hm_ge_4a e
      dsimp only [bL, bR]; rw [hme] at ha4 ⊢
      unfold cutHalfLen at ha4 ⊢; simp at ha4 ⊢; omega
    · have hx : x_p e = false := by simp [x_p, he0]
      rw [ite_eq_right (by simp [hx]), ite_eq_right he0]
      have hme : mLen e = 2 * halfLen := by
        dsimp [mLen, es]; rw [pairExtEdges_getElem]; rw [ite_eq_right he0]; split_ifs <;> rfl
      have hbL_eq : bL e = halfLen - a := by dsimp [bL]; rw [hme]; unfold cutHalfLen; simp
      have hbR_eq : bR e = halfLen - a := by dsimp [bR]; rw [hme]; unfold cutHalfLen; simp; omega
      rw [hbL_eq, hbR_eq]
  -- Match `contractPair` on `(Inc v0, Inc v1)` with `C_pair` on `(Iu, Iw)`!
  have hcp_match : ∀ (t : ℝ) (s : ℕ) (γ0 γ1 : Fin 4),
      let w_h := Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ (halfLen - a) *ᵥ StarJoining.freeVec s)
      NetworkContraction.contractPair
          (((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v0)) (hdeg v0) a) : ℝ) : ℂ) •
            gpVec (starPiece (Inc src dst v0) a ha1) (localStarPauli (U_v v0) γ0) s t)
          (((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v1)) (hdeg v1) a) : ℝ) : ℂ) •
            gpVec (starPiece (Inc src dst v1) a ha1) (localStarPauli (U_v v1) γ1) s t)
          p0 p1 ((normTransferMat h s t) ^ (m - 2 * a)) (fun _ => w_h) (fun _ => w_h) =
        (((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v0)) (hdeg v0) a) : ℝ) : ℂ) *
         ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v1)) (hdeg v1) a) : ℝ) : ℂ)) *
        C_pair t s (fun i => if i = 0 then γ0 else γ1) := fun t s γ0 γ1 => by
    intro w_h
    have hre0 : ∀ g : Inc src dst v0 → HistIdx s,
        gpVec (starPiece (Inc src dst v0) a ha1) (localStarPauli (U_v v0) γ0) s t g =
        gpVec (starPiece Iu a ha1) (localStarPauliOf P.S (by omega) a haS γ0) s t (g ∘ φ0.symm) := fun g => by
      have hφ0_eq : φ v0 = φ0.trans (Equiv.cast (by dsimp [I_v]; rfl : Iu = I_v v0)) := by
        dsimp only [φ, v0]; rw [dite_eq_left rfl]; rfl
      have hU0 : U_v v0 = localStarUnitaryReindex P.S φ0 (by omega) a haS := by
        dsimp only [U_v, localStarUnitaryReindex]
        have hI0 : I_v v0 = Iu := rfl
        have htr : ∀ (J : Type) (instF : Fintype J) (instD : DecidableEq J) (hJ : J = Iu)
            (ψ : Inc src dst v0 ≃ J) (hψ : ∀ x, cast hJ (ψ x) = φ0 x) (hJ3 : @Fintype.card J instF ≤ 3),
            Matrix.reindex ((Equiv.refl (Fin 2)).prodCongr (ψ.arrowCongr (Equiv.refl (ChainIdx a)))).symm
              ((Equiv.refl (Fin 2)).prodCongr (ψ.arrowCongr (Equiv.refl (ChainIdx a)))).symm
              (@localStarUnitary h P.S J instF instD hJ3 a haS) =
            Matrix.reindex ((Equiv.refl (Fin 2)).prodCongr (φ0.arrowCongr (Equiv.refl (ChainIdx a)))).symm
              ((Equiv.refl (Fin 2)).prodCongr (φ0.arrowCongr (Equiv.refl (ChainIdx a)))).symm
              (localStarUnitary P.S (by omega) a haS) := by
          rintro J instF instD rfl ψ hψ hJ3
          have heq_ψ : ψ = φ0 := Equiv.ext fun x => hψ x
          subst heq_ψ
          have hf : instF = ‹Fintype J› := Subsingleton.elim _ _
          have hd : instD = ‹DecidableEq J› := Subsingleton.elim _ _
          subst hf; subst hd; rfl
        exact htr (I_v v0) _ _ hI0 (φ v0) (fun x => by rw [hφ0_eq]; simp; rfl) _
      rw [hU0, (localStarUnitaryReindex_props P.S φ0 (by omega) a haS).2.2.2 γ0]
      exact (gpVec_starPiece_reindex φ0 a ha1 (localStarPauliOf P.S (by omega) a haS γ0) s t g (fun _ => freeHist (2 * s))).1
    have hre1 : ∀ g : Inc src dst v1 → HistIdx s,
        gpVec (starPiece (Inc src dst v1) a ha1) (localStarPauli (U_v v1) γ1) s t g =
        gpVec (starPiece Iw a ha1) (localStarPauliOf P.S (by omega) a haS γ1) s t (g ∘ φ1.symm) := fun g => by
      have hI1 : I_v v1 = Iw := rfl
      have hφ1_eq : φ v1 = φ1.trans (Equiv.cast hI1.symm) := by
        dsimp only [φ, v1]; rw [dite_eq_right (by decide), dite_eq_left rfl]; rfl
      have hU1 : U_v v1 = localStarUnitaryReindex P.S φ1 (by omega) a haS := by
        dsimp only [U_v, localStarUnitaryReindex]
        have htr : ∀ (J : Type) (instF : Fintype J) (instD : DecidableEq J) (hJ : J = Iw)
            (ψ : Inc src dst v1 ≃ J) (hψ : ∀ x, cast hJ (ψ x) = φ1 x) (hJ3 : @Fintype.card J instF ≤ 3),
            Matrix.reindex ((Equiv.refl (Fin 2)).prodCongr (ψ.arrowCongr (Equiv.refl (ChainIdx a)))).symm
              ((Equiv.refl (Fin 2)).prodCongr (ψ.arrowCongr (Equiv.refl (ChainIdx a)))).symm
              (@localStarUnitary h P.S J instF instD hJ3 a haS) =
            Matrix.reindex ((Equiv.refl (Fin 2)).prodCongr (φ1.arrowCongr (Equiv.refl (ChainIdx a)))).symm
              ((Equiv.refl (Fin 2)).prodCongr (φ1.arrowCongr (Equiv.refl (ChainIdx a)))).symm
              (localStarUnitary P.S (by omega) a haS) := by
          rintro J instF instD rfl ψ hψ hJ3
          have heq_ψ : ψ = φ1 := Equiv.ext fun x => hψ x
          subst heq_ψ
          have hf : instF = ‹Fintype J› := Subsingleton.elim _ _
          have hd : instD = ‹DecidableEq J› := Subsingleton.elim _ _
          subst hf; subst hd; rfl
        exact htr (I_v v1) _ _ hI1 (φ v1) (fun x => by rw [hφ1_eq]; simp; rfl) _
      rw [hU1, (localStarUnitaryReindex_props P.S φ1 (by omega) a haS).2.2.2 γ1]
      exact (gpVec_starPiece_reindex φ1 a ha1 (localStarPauliOf P.S (by omega) a haS γ1) s t g (fun _ => freeHist (2 * s))).1
    unfold C_pair
    dsimp only
    unfold NetworkContraction.contractPair
    simp only [Pi.smul_apply, smul_eq_mul, hre0, hre1]
    rw [Finset.mul_sum]
    let eu : (Inc src dst v0 → HistIdx s) ≃ (Iu → HistIdx s) := Equiv.arrowCongr φ0 (Equiv.refl _)
    let ew : (Inc src dst v1 → HistIdx s) ≃ (Iw → HistIdx s) := Equiv.arrowCongr φ1 (Equiv.refl _)
    refine Fintype.sum_equiv eu _ _ fun gu => ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv ew _ _ fun gw => ?_
    have heu_p : eu gu pu = gu p0 := by
      change gu (φ0.symm pu) = gu p0; rw [← hφ0, φ0.symm_apply_apply]
    have hew_p : ew gw pw = gw p1 := by
      change gw (φ1.symm pw) = gw p1; rw [← hφ1, φ1.symm_apply_apply]
    have hpu_er : ∏ p ∈ Finset.univ.erase p0, ((w_h (gu p) : ℝ) : ℂ) =
        ∏ p ∈ Finset.univ.erase pu, ((w_h (eu gu p) : ℝ) : ℂ) := by
      refine Finset.prod_bij (fun p _ => φ0 p)
        (fun p hp => Finset.mem_erase.mpr ⟨fun he => (Finset.mem_erase.mp hp).1 (φ0.injective (he.trans hφ0.symm)), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => φ0.injective h)
        (fun q hq => ⟨φ0.symm q, Finset.mem_erase.mpr ⟨fun he => (Finset.mem_erase.mp hq).1 (by rw [← hφ0, ← he, φ0.apply_symm_apply]), Finset.mem_univ _⟩, φ0.apply_symm_apply q⟩)
        (fun p _ => by change ((w_h (gu p) : ℝ) : ℂ) = ((w_h (gu (φ0.symm (φ0 p))) : ℝ) : ℂ); rw [φ0.symm_apply_apply])
    have hpw_er : ∏ p ∈ Finset.univ.erase p1, ((w_h (gw p) : ℝ) : ℂ) =
        ∏ p ∈ Finset.univ.erase pw, ((w_h (ew gw p) : ℝ) : ℂ) := by
      refine Finset.prod_bij (fun p _ => φ1 p)
        (fun p hp => Finset.mem_erase.mpr ⟨fun he => (Finset.mem_erase.mp hp).1 (φ1.injective (he.trans hφ1.symm)), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => φ1.injective h)
        (fun q hq => ⟨φ1.symm q, Finset.mem_erase.mpr ⟨fun he => (Finset.mem_erase.mp hq).1 (by rw [← hφ1, ← he, φ1.apply_symm_apply]), Finset.mem_univ _⟩, φ1.apply_symm_apply q⟩)
        (fun p _ => by change ((w_h (gw p) : ℝ) : ℂ) = ((w_h (gw (φ1.symm (φ1 p))) : ℝ) : ℂ); rw [φ1.symm_apply_apply])
    have heu_f : eu gu = gu ∘ φ0.symm := rfl
    have hew_f : ew gw = gw ∘ φ1.symm := rfl
    rw [heu_p, hew_p, hpu_er, hpw_er, ← heu_f, ← hew_f]
    dsimp only [w_h]
    simp only [Pi.smul_apply, smul_eq_mul, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]; ring
  -- For any `t ≥ 0`, relate `M_pair_s t s` to `M_log_exact hH_ext_coord t` and prove `SO(3)` isotropy!
  have hM_pair_lim : ∀ (t : ℝ), 0 ≤ t →
      let c_t : ℂ := ((pauliStr Np (NetworkContraction.embedPairPauli v0 v1 3 3) ⊗ₖ
          (1 : Matrix (Fin (segsTotalDiamonds (subsetSegs es (List.range Np) [0])) → CellIdx) _ ℂ)) *
          hermExp hH_ext_coord t).trace / (partFn hH_ext_coord t : ℂ)
      (∀ i j, Tendsto (fun s => M_pair_s t s i j) atTop
        (nhds (((1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) + (4 * c_t) • spinDot 2 ⟨0, by omega⟩ ⟨1, by omega⟩) i j))) ∧
      M_log_exact hH_ext_coord t =
        (1 : Matrix (Fin (2 ^ Np)) (Fin (2 ^ Np)) ℂ) + (4 * c_t) • spinDot Np v0 v1 := by
    intro t ht c_t
    have hfact : ∀ (s : ℕ) (P_str : Fin Np → Fin 4),
        let w_h := Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ (halfLen - a) *ᵥ StarJoining.freeVec s)
        let Tv : ∀ v : Fin Np, (Inc src dst v → HistIdx s) → ℂ := fun v =>
          ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
            gpVec (starPiece (Inc src dst v) a ha1) (localStarPauli (U_v v) (P_str v)) s t
        NetworkContraction.contractNet src dst Tv (normGraphWireMat h bL bR x_p s t) =
        (((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v0)) (hdeg v0) a) : ℝ) : ℂ) *
         ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v1)) (hdeg v1) a) : ℝ) : ℂ)) *
        C_pair t s (fun i => if i = 0 then P_str v0 else P_str v1) *
        ∏ w ∈ Finset.univ.filter (fun v : Fin Np => 2 ≤ v.val),
          NetworkContraction.evalTensor (Tv w) (fun _ => w_h) := fun s P_str => by
      intro w_h Tv
      rw [hnormW_eq t s]
      have hpe := pairExt_contractNet_eq_mul_leaves hd1_lo hd2_lo hm_lo hm_hi hh_lo hh_hi
        ((normTransferMat h s t) ^ (m - 2 * a)) w_h Tv
      dsimp only at hpe
      rw [hpe, hcp_match t s (P_str v0) (P_str v1)]
    -- Leaf odd vanishing: if `P_str w ≠ 0` for any `w ≥ 2`, `contractNet = 0`!
    have hleaf_zero : ∀ (s : ℕ) (P_str : Fin Np → Fin 4),
        (∃ w : Fin Np, 2 ≤ w.val ∧ P_str w ≠ 0) →
        NetworkContraction.contractNet src dst
          (fun v => ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
            gpVec (starPiece (Inc src dst v) a ha1) (localStarPauli (U_v v) (P_str v)) s t)
          (normGraphWireMat h bL bR x_p s t) = 0 := fun s P_str ⟨w, hw2, hPw⟩ => by
      rw [hfact s P_str]
      have hα : ∃ α : Fin 3, axisHalfTurnLabelSign α (P_str w) = -1 := by
        generalize hγ : P_str w = γ at hPw ⊢
        fin_cases γ
        · exact absurd rfl hPw
        · exact ⟨1, by norm_num [axisHalfTurnLabelSign]⟩
        · exact ⟨0, by norm_num [axisHalfTurnLabelSign]⟩
        · exact ⟨0, by norm_num [axisHalfTurnLabelSign]⟩
      obtain ⟨α, hα⟩ := hα
      have hev0 : NetworkContraction.evalTensor
          (((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst w)) (hdeg w) a) : ℝ) : ℂ) •
            gpVec (starPiece (Inc src dst w) a ha1) (localStarPauli (U_v w) (P_str w)) s t)
          (fun _ => Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ (halfLen - a) *ᵥ StarJoining.freeVec s)) = 0 := by
        rw [NetworkContraction.evalTensor_smul]
        suffices h0 : NetworkContraction.allQVal
            (gpVec (starPiece (Inc src dst w) a ha1) (localStarPauli (U_v w) (P_str w)) s t)
            (Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ (halfLen - a) *ᵥ StarJoining.freeVec s)) = 0 by
          unfold NetworkContraction.allQVal at h0; rw [h0, mul_zero]
        refine NetworkContraction.allQVal_eq_zero_of_halfTurn_odd _ _ (histHalfTurnSign s α)
          (halfTurn_fix_normTransferMat_freeVec h s (halfLen - a) t α) (fun g => ?_)
        have hht := gpVec_localStarPauli_halfTurn a ha1 (hUv_props w).2.2 α (P_str w) s t g
        rw [hα, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at hht; exact hht
      have hprod0 :
          ∏ v ∈ Finset.univ.filter (fun v : Fin Np => 2 ≤ v.val),
            NetworkContraction.evalTensor
              (((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
                gpVec (starPiece (Inc src dst v) a ha1) (localStarPauli (U_v v) (P_str v)) s t)
              (fun _ => Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ (halfLen - a) *ᵥ StarJoining.freeVec s)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw2⟩) hev0
      rw [hprod0, mul_zero]
    -- Limit of `contractNet` for `P_str = 0` is `partFn hH_ext_sh t > 0`!
    have ht1_0 : Tendsto (fun s => NetworkContraction.contractNet src dst
          (fun v => ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
            gpVec (starPiece (Inc src dst v) a ha1) (localStarPauli (U_v v) 0) s t)
          (normGraphWireMat h bL bR x_p s t))
        atTop (nhds (partFn hH_ext_sh t : ℂ)) := by
      have h0 := hUc_t1 t ht 0
      have htr0 : ((pauliStr Np 0 ⊗ₖ (1 : Matrix _ _ ℂ)) * hermExp hH_ext_sh t).trace =
          (partFn hH_ext_sh t : ℂ) := by
        rw [pauliStr_zero, Matrix.one_kronecker_one, Matrix.one_mul]
        unfold hermExp partFn; rw [hermFunGen_trace, Complex.ofReal_sum]
      simpa only [Pi.zero_apply, htr0] using h0
    have hZsh_ne : (partFn hH_ext_sh t : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (partFn_pos hH_ext_sh t).ne'
    have htr_ratio : ∀ P_str : Fin Np → Fin 4,
        ((pauliStr Np P_str ⊗ₖ (1 : Matrix _ _ ℂ)) * hermExp hH_ext_sh t).trace /
          (partFn hH_ext_sh t : ℂ) =
        ((pauliStr Np P_str ⊗ₖ (1 : Matrix _ _ ℂ)) * hermExp hH_ext_coord t).trace /
          (partFn hH_ext_coord t : ℂ) := fun P_str => by
      have hexp := PauliCluster.hermExp_sub_scalar hH_ext_coord E_ref t hH_ext_sh
      have hZ : partFn hH_ext_sh t = Real.exp (t * E_ref) * partFn hH_ext_coord t := by
        rw [partFn_eq_trace_re hH_ext_sh t, partFn_eq_trace_re hH_ext_coord t, hexp, Matrix.trace_smul,
          smul_eq_mul, Complex.re_ofReal_mul]
      rw [hexp, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hZ, Complex.ofReal_mul]
      have hne : ((Real.exp (t * E_ref) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      exact mul_div_mul_left _ _ hne
    -- For every `p : Fin 2 → Fin 4`, `C_pair t s p / C_pair t s 0 → tr(embedPairPauli) / partFn`!
    have hratio_tend : ∀ p : Fin 2 → Fin 4,
        Tendsto (fun s => (C_pair t s 0)⁻¹ * C_pair t s p) atTop
          (nhds (((pauliStr Np (NetworkContraction.embedPairPauli v0 v1 (p 0) (p 1)) ⊗ₖ (1 : Matrix _ _ ℂ)) *
            hermExp hH_ext_coord t).trace / (partFn hH_ext_coord t : ℂ))) := fun p => by
      set P_e := NetworkContraction.embedPairPauli v0 v1 (p 0) (p 1)
      have hne01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v0, v1] at this
      have hPe0 : P_e v0 = p 0 := by simp [P_e, NetworkContraction.embedPairPauli, Function.update_of_ne hne01]
      have hPe1 : P_e v1 = p 1 := by simp [P_e, NetworkContraction.embedPairPauli]
      have hPe_ge2 : ∀ w : Fin Np, 2 ≤ w.val → P_e w = 0 := fun w hw => by
        have hw0 : w ≠ v0 := fun h => by have := congrArg Fin.val h; dsimp [v0] at this; omega
        have hw1 : w ≠ v1 := fun h => by have := congrArg Fin.val h; dsimp [v1] at this; omega
        simp [P_e, NetworkContraction.embedPairPauli, Function.update_of_ne hw0, Function.update_of_ne hw1]
      have hdiv_tend := (hUc_t1 t ht P_e).div ht1_0 hZsh_ne
      rw [htr_ratio P_e] at hdiv_tend
      refine hdiv_tend.congr' ?_
      have hev_ne : ∀ᶠ s : ℕ in atTop,
          NetworkContraction.contractNet src dst
            (fun v => ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
              gpVec (starPiece (Inc src dst v) a ha1) (localStarPauli (U_v v) 0) s t)
            (normGraphWireMat h bL bR x_p s t) ≠ 0 :=
        ht1_0.eventually_ne hZsh_ne
      filter_upwards [hev_ne] with s hs_ne
      simp only [Pi.div_apply]
      have hf0 := hfact s 0
      simp only [Pi.zero_apply] at hf0
      rw [hf0] at hs_ne
      rw [hfact s P_e, hf0]
      have hp_eq : (fun i : Fin 2 => if i = 0 then P_e v0 else P_e v1) = p := by
        funext i; fin_cases i <;> [exact hPe0; exact hPe1]
      have h0_eq : (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 0) = 0 := by
        funext i; fin_cases i <;> rfl
      rw [h0_eq] at hs_ne ⊢
      rw [hp_eq]
      have hleaves_eq :
          (∏ w ∈ Finset.univ.filter (fun v : Fin Np => 2 ≤ v.val),
            NetworkContraction.evalTensor
              (((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst w)) (hdeg w) a) : ℝ) : ℂ) •
                gpVec (starPiece (Inc src dst w) a ha1) (localStarPauli (U_v w) (P_e w)) s t)
              (fun _ => Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ (halfLen - a) *ᵥ StarJoining.freeVec s))) =
          ∏ w ∈ Finset.univ.filter (fun v : Fin Np => 2 ≤ v.val),
            NetworkContraction.evalTensor
              (((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst w)) (hdeg w) a) : ℝ) : ℂ) •
                gpVec (starPiece (Inc src dst w) a ha1) (localStarPauli (U_v w) 0) s t)
              (fun _ => Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ (halfLen - a) *ᵥ StarJoining.freeVec s)) :=
        Finset.prod_congr rfl fun w hw => by rw [hPe_ge2 w (Finset.mem_filter.mp hw).2]
      rw [hleaves_eq]
      have hsc_ne : (((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v0)) (hdeg v0) a) : ℝ) : ℂ) *
          ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v1)) (hdeg v1) a) : ℝ) : ℂ)) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
      have hlf_ne : (∏ w ∈ Finset.univ.filter (fun v : Fin Np => 2 ≤ v.val),
          NetworkContraction.evalTensor
            (((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst w)) (hdeg w) a) : ℝ) : ℂ) •
              gpVec (starPiece (Inc src dst w) a ha1) (localStarPauli (U_v w) 0) s t)
            (fun _ => Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ (halfLen - a) *ᵥ StarJoining.freeVec s))) ≠ 0 :=
        fun h0 => hs_ne (by rw [h0, mul_zero])
      have hC0_ne : C_pair t s 0 ≠ 0 := fun h0 => hs_ne (by rw [h0, mul_zero, zero_mul])
      field_simp [hsc_ne, hlf_ne, hC0_ne]
    -- Apply `contractPair_offDiag_zero` and `contractPair_axisRot_eq` at EVERY `s`!
    have hcp_off : ∀ (s : ℕ) (p : Fin 2 → Fin 4), p 0 ≠ p 1 → C_pair t s p = 0 := fun s p hne =>
      contractPair_offDiag_zero a ha1
        (localStarUnitary_comm_totSpin P.S (by omega) a haS)
        (localStarUnitary_comm_totSpin P.S (by omega) a haS)
        pu pw (m - 2 * a) (halfLen - a) s t hne
    have hcp_iso : ∀ (s : ℕ) (α : Fin 3),
        C_pair t s (NetworkContraction.embedPairPauli (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ ⟨α.val + 1, by omega⟩ ⟨α.val + 1, by omega⟩) =
        C_pair t s (NetworkContraction.embedPairPauli (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ 3 3) := fun s α => by
      have h0 : NetworkContraction.embedPairPauli (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ ⟨α.val + 1, by omega⟩ ⟨α.val + 1, by omega⟩ 0 =
          ⟨α.val + 1, by omega⟩ := by simp [NetworkContraction.embedPairPauli]
      have h1 : NetworkContraction.embedPairPauli (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ ⟨α.val + 1, by omega⟩ ⟨α.val + 1, by omega⟩ 1 =
          ⟨α.val + 1, by omega⟩ := by simp [NetworkContraction.embedPairPauli]
      have h0' : NetworkContraction.embedPairPauli (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ 3 3 0 = 3 := by
        simp [NetworkContraction.embedPairPauli]
      have h1' : NetworkContraction.embedPairPauli (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ 3 3 1 = 3 := by
        simp [NetworkContraction.embedPairPauli]
      dsimp only [C_pair]; rw [h0, h1, h0', h1']
      exact contractPair_axisRot_eq a ha1
        (localStarUnitary_comm_totSpin P.S (by omega) a haS)
        (localStarUnitary_comm_totSpin P.S (by omega) a haS)
        pu pw (m - 2 * a) (halfLen - a) s t α
    have hM_s_eq : ∀ s : ℕ, M_pair_s t s =
        (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) +
          (4 * ((C_pair t s 0)⁻¹ * C_pair t s (NetworkContraction.embedPairPauli ⟨0, by omega⟩ ⟨1, by omega⟩ 3 3))) •
            spinDot 2 ⟨0, by omega⟩ ⟨1, by omega⟩ := fun s => by
      dsimp only [M_pair_s]
      congr 1
      have hne01_2 : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp at this
      rw [spinDot_eq_pauli_sum hne01_2, smul_smul]
      have h44 : (4 * ((C_pair t s 0)⁻¹ * C_pair t s (NetworkContraction.embedPairPauli ⟨0, by omega⟩ ⟨1, by omega⟩ 3 3))) * (4 : ℂ)⁻¹ =
          (C_pair t s 0)⁻¹ * C_pair t s (NetworkContraction.embedPairPauli ⟨0, by omega⟩ ⟨1, by omega⟩ 3 3) := by ring
      rw [h44, Finset.smul_sum]
      let p11 := NetworkContraction.embedPairPauli (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ 1 1
      let p22 := NetworkContraction.embedPairPauli (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ 2 2
      let p33 := NetworkContraction.embedPairPauli (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ 3 3
      have hsupp : ∑ p ∈ (Finset.univ : Finset (Fin 2 → Fin 4)).erase 0,
            ((C_pair t s 0)⁻¹ • (C_pair t s p • pauliStr 2 p)) =
          ∑ p ∈ ({p11, p22, p33} : Finset (Fin 2 → Fin 4)),
            ((C_pair t s 0)⁻¹ * C_pair t s p) • pauliStr 2 p := by
        simp_rw [smul_smul]
        symm
        refine Finset.sum_subset (fun p hp => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          rcases hp with rfl | rfl | rfl <;> intro h0
          · have := congrFun h0 0; simp [p11, NetworkContraction.embedPairPauli] at this
          · have := congrFun h0 0; simp [p22, NetworkContraction.embedPairPauli] at this
          · have := congrFun h0 0; simp [p33, NetworkContraction.embedPairPauli] at this)
          (fun p hp hnot => by
            have hp0 : p ≠ 0 := Finset.ne_of_mem_erase hp
            have hne : p 0 ≠ p 1 := by
              intro heq
              apply hnot
              generalize h0 : p 0 = a0 at heq
              fin_cases a0
              · exfalso; apply hp0; funext i; fin_cases i <;> [exact h0; exact heq.symm]
              · refine Finset.mem_insert.mpr (Or.inl ?_); funext i; fin_cases i <;> simp [p11, NetworkContraction.embedPairPauli, h0, ← heq]
              · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl ?_))); funext i; fin_cases i <;> simp [p22, NetworkContraction.embedPairPauli, h0, ← heq]
              · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_)))); funext i; fin_cases i <;> simp [p33, NetworkContraction.embedPairPauli, h0, ← heq]
            rw [hcp_off s p hne, mul_zero, zero_smul])
      rw [hsupp]
      have hne12 : p11 ≠ p22 := fun h => by have := congrFun h 0; simp [p11, p22, NetworkContraction.embedPairPauli] at this
      have hne13 : p11 ≠ p33 := fun h => by have := congrFun h 0; simp [p11, p33, NetworkContraction.embedPairPauli] at this
      have hne23 : p22 ≠ p33 := fun h => by have := congrFun h 0; simp [p22, p33, NetworkContraction.embedPairPauli] at this
      rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
      have h1 := hcp_iso s 0; have h2 := hcp_iso s 1
      change C_pair t s p11 = C_pair t s p33 at h1
      change C_pair t s p22 = C_pair t s p33 at h2
      rw [h1, h2, ← smul_add, ← smul_add, add_assoc]
    -- Also prove the exact limit identities for every `P_str ≠ 0` on `H_ext_coord`!
    have hcoeff_c : ∀ α : Fin 3,
        ((pauliStr Np (NetworkContraction.embedPairPauli v0 v1 ⟨α.val + 1, by omega⟩ ⟨α.val + 1, by omega⟩) ⊗ₖ
          (1 : Matrix _ _ ℂ)) * hermExp hH_ext_coord t).trace / (partFn hH_ext_coord t : ℂ) = c_t := fun α => by
      let pa := NetworkContraction.embedPairPauli (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ ⟨α.val + 1, by omega⟩ ⟨α.val + 1, by omega⟩
      let p3 := NetworkContraction.embedPairPauli (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ 3 3
      have ha_t := hratio_tend pa
      have h3_t := hratio_tend p3
      have heq_fn : (fun s => (C_pair t s 0)⁻¹ * C_pair t s pa) = fun s => (C_pair t s 0)⁻¹ * C_pair t s p3 :=
        funext fun s => by rw [hcp_iso s α]
      rw [heq_fn] at ha_t
      have huniq := tendsto_nhds_unique ha_t h3_t
      simpa [pa, p3, NetworkContraction.embedPairPauli, c_t] using huniq
    have hcoeff_zero : ∀ P_str : Fin Np → Fin 4,
        P_str ≠ 0 →
        P_str ≠ NetworkContraction.embedPairPauli v0 v1 1 1 →
        P_str ≠ NetworkContraction.embedPairPauli v0 v1 2 2 →
        P_str ≠ NetworkContraction.embedPairPauli v0 v1 3 3 →
        ((pauliStr Np P_str ⊗ₖ (1 : Matrix _ _ ℂ)) * hermExp hH_ext_coord t).trace = 0 := fun P_str hne0 hne1 hne2 hne3 => by
      by_cases hleaf : ∃ w : Fin Np, 2 ≤ w.val ∧ P_str w ≠ 0
      · have h0 := hUc_t1 t ht P_str
        have hfn0 : (fun s => NetworkContraction.contractNet src dst
            (fun v => ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
              gpVec (starPiece (Inc src dst v) a ha1) (localStarPauli (U_v v) (P_str v)) s t)
            (normGraphWireMat h bL bR x_p s t)) = fun _ => 0 := funext fun s => hleaf_zero s P_str hleaf
        rw [hfn0] at h0
        have htr_sh0 : ((pauliStr Np P_str ⊗ₖ (1 : Matrix _ _ ℂ)) * hermExp hH_ext_sh t).trace = 0 :=
          tendsto_nhds_unique h0 tendsto_const_nhds
        have hr := htr_ratio P_str
        rw [htr_sh0, zero_div] at hr
        exact (div_eq_zero_iff.mp hr.symm).resolve_right (Complex.ofReal_ne_zero.mpr (partFn_pos hH_ext_coord t).ne')
      · push Not at hleaf
        have hP_emb : P_str = NetworkContraction.embedPairPauli v0 v1 (P_str v0) (P_str v1) := by
          funext w
          by_cases hw0 : w = v0
          · subst hw0; simp [NetworkContraction.embedPairPauli, show v0 ≠ v1 by intro h; have := congrArg Fin.val h; simp [v0, v1] at this]
          · by_cases hw1 : w = v1
            · subst hw1; simp [NetworkContraction.embedPairPauli]
            · have hw2 : 2 ≤ w.val := by
                have h0 : w.val ≠ 0 := fun h => hw0 (Fin.ext h)
                have h1 : w.val ≠ 1 := fun h => hw1 (Fin.ext h)
                omega
              simp [NetworkContraction.embedPairPauli, Function.update_of_ne hw0, Function.update_of_ne hw1, hleaf w hw2]
        have hne_01 : P_str v0 ≠ P_str v1 := by
          intro heq
          generalize h0 : P_str v0 = a0 at heq
          fin_cases a0
          · apply hne0; rw [hP_emb, h0, ← heq]; funext w; simp [NetworkContraction.embedPairPauli, Function.update_apply]
          · exact hne1 (hP_emb.trans (by rw [h0, ← heq]; rfl))
          · exact hne2 (hP_emb.trans (by rw [h0, ← heq]; rfl))
          · exact hne3 (hP_emb.trans (by rw [h0, ← heq]; rfl))
        let p : Fin 2 → Fin 4 := fun i => if i = 0 then P_str v0 else P_str v1
        have hp_t := hratio_tend p
        have hfn0 : (fun s => (C_pair t s 0)⁻¹ * C_pair t s p) = fun _ => 0 :=
          funext fun s => by rw [hcp_off s p (by simpa [p] using hne_01), mul_zero]
        rw [hfn0] at hp_t
        have h0_eq : ((pauliStr Np (NetworkContraction.embedPairPauli v0 v1 (p 0) (p 1)) ⊗ₖ (1 : Matrix _ _ ℂ)) *
            hermExp hH_ext_coord t).trace / (partFn hH_ext_coord t : ℂ) = 0 :=
          tendsto_nhds_unique hp_t tendsto_const_nhds
        have hpeq : NetworkContraction.embedPairPauli v0 v1 (p 0) (p 1) = P_str := by
          dsimp only [p]; simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]; exact hP_emb.symm
        rw [hpeq] at h0_eq
        exact (div_eq_zero_iff.mp h0_eq).resolve_right (Complex.ofReal_ne_zero.mpr (partFn_pos hH_ext_coord t).ne')
    refine ⟨fun i j => ?_, ?_⟩
    · simp_rw [hM_s_eq]
      have h3_t := hratio_tend (NetworkContraction.embedPairPauli ⟨0, by omega⟩ ⟨1, by omega⟩ 3 3)
      have h3_eq : NetworkContraction.embedPairPauli v0 v1
            (NetworkContraction.embedPairPauli (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ 3 3 0)
            (NetworkContraction.embedPairPauli (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ 3 3 1) =
          NetworkContraction.embedPairPauli v0 v1 3 3 := by
        simp [NetworkContraction.embedPairPauli]
      rw [h3_eq] at h3_t
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact tendsto_const_nhds.add ((tendsto_const_nhds.mul h3_t).mul tendsto_const_nhds)
    · rw [M_log_exact_eq_pauli_sum hH_ext_coord t]
      congr 1
      have hne01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v0, v1] at this
      rw [spinDot_eq_pauli_sum hne01, smul_smul, show (4 * c_t) * (4 : ℂ)⁻¹ = c_t by ring, Finset.smul_sum]
      let P11 := NetworkContraction.embedPairPauli v0 v1 1 1
      let P22 := NetworkContraction.embedPairPauli v0 v1 2 2
      let P33 := NetworkContraction.embedPairPauli v0 v1 3 3
      have hsupp : ∑ P ∈ (Finset.univ : Finset (Fin Np → Fin 4)).erase 0,
            (partFn hH_ext_coord t : ℂ)⁻¹ •
              (((pauliStr Np P ⊗ₖ (1 : Matrix _ _ ℂ)) * hermExp hH_ext_coord t).trace • pauliStr Np P) =
          ∑ P ∈ ({P11, P22, P33} : Finset (Fin Np → Fin 4)),
            (((pauliStr Np P ⊗ₖ (1 : Matrix _ _ ℂ)) * hermExp hH_ext_coord t).trace /
              (partFn hH_ext_coord t : ℂ)) • pauliStr Np P := by
        simp_rw [smul_smul, inv_mul_eq_div]
        symm
        refine Finset.sum_subset (fun P hP => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hP
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          rcases hP with rfl | rfl | rfl <;> intro h0
          · have := congrFun h0 v0; simp [P11, NetworkContraction.embedPairPauli, Function.update_of_ne hne01] at this
          · have := congrFun h0 v0; simp [P22, NetworkContraction.embedPairPauli, Function.update_of_ne hne01] at this
          · have := congrFun h0 v0; simp [P33, NetworkContraction.embedPairPauli, Function.update_of_ne hne01] at this)
          (fun P hP hnot => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            rw [hcoeff_zero P (Finset.ne_of_mem_erase hP) hnot.1 hnot.2.1 hnot.2.2, zero_div, zero_smul])
      rw [hsupp]
      have hne12 : P11 ≠ P22 := fun h => by have := congrFun h v0; simp [P11, P22, NetworkContraction.embedPairPauli, Function.update_of_ne hne01] at this
      have hne13 : P11 ≠ P33 := fun h => by have := congrFun h v0; simp [P11, P33, NetworkContraction.embedPairPauli, Function.update_of_ne hne01] at this
      have hne23 : P22 ≠ P33 := fun h => by have := congrFun h v0; simp [P22, P33, NetworkContraction.embedPairPauli, Function.update_of_ne hne01] at this
      rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
      have h1 := hcoeff_c 0; have h2 := hcoeff_c 1; have h3 := hcoeff_c 2
      change (((pauliStr Np P11 ⊗ₖ (1 : Matrix _ _ ℂ)) * hermExp hH_ext_coord t).trace / (partFn hH_ext_coord t : ℂ)) = c_t at h1
      change (((pauliStr Np P22 ⊗ₖ (1 : Matrix _ _ ℂ)) * hermExp hH_ext_coord t).trace / (partFn hH_ext_coord t : ℂ)) = c_t at h2
      change (((pauliStr Np P33 ⊗ₖ (1 : Matrix _ _ ℂ)) * hermExp hH_ext_coord t).trace / (partFn hH_ext_coord t : ℂ)) = c_t at h3
      rw [h1, h2, h3, ← smul_add, ← smul_add, add_assoc]
  -- Extract `M_pair_B`, `M_pair_2B`, and real `κ`!
  have hlim_B := hM_pair_lim (P.B L) hB_pos.le
  have hlim_2B := hM_pair_lim (2 * P.B L) (by positivity)
  set c_B : ℂ := ((pauliStr Np (NetworkContraction.embedPairPauli v0 v1 3 3) ⊗ₖ
      (1 : Matrix (Fin (segsTotalDiamonds (subsetSegs es (List.range Np) [0])) → CellIdx) _ ℂ)) *
      hermExp hH_ext_coord (P.B L)).trace / (partFn hH_ext_coord (P.B L) : ℂ)
  set c_2B : ℂ := ((pauliStr Np (NetworkContraction.embedPairPauli v0 v1 3 3) ⊗ₖ
      (1 : Matrix (Fin (segsTotalDiamonds (subsetSegs es (List.range Np) [0])) → CellIdx) _ ℂ)) *
      hermExp hH_ext_coord (2 * P.B L)).trace / (partFn hH_ext_coord (2 * P.B L) : ℂ)
  let M_pair_B : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
    (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) + (4 * c_B) • spinDot 2 ⟨0, by omega⟩ ⟨1, by omega⟩
  let M_pair_2B : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
    (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) + (4 * c_2B) • spinDot 2 ⟨0, by omega⟩ ⟨1, by omega⟩
  set z_κ : ℂ := (((P.B L : ℝ) : ℂ)⁻¹) * (4 * c_B - 4 * c_2B)
  have hK_ext_eq_z : linearizedOp hH_ext_coord (P.B L) = z_κ • spinDot Np v0 v1 := by
    rw [linearizedOp_eq_M_log_exact_sub hH_ext_coord hB_pos, hlim_B.2, hlim_2B.2]
    have hsub : ((1 : Matrix (Fin (2 ^ Np)) (Fin (2 ^ Np)) ℂ) + (4 * c_B) • spinDot Np v0 v1) -
        ((1 : Matrix (Fin (2 ^ Np)) (Fin (2 ^ Np)) ℂ) + (4 * c_2B) • spinDot Np v0 v1) =
        (4 * c_B - 4 * c_2B) • spinDot Np v0 v1 := by rw [sub_smul]; abel
    rw [hsub, smul_smul]
  have hz_real : z_κ = ((z_κ.re : ℝ) : ℂ) := by
    have hherm := PauliCluster.linearizedOp_isHermitian hH_ext_coord (P.B L)
    rw [hK_ext_eq_z, Matrix.IsHermitian, conjTranspose_smul, (spinDot_isHermitian Np v0 v1).eq] at hherm
    have hne01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v0, v1] at this
    let idx0 : Fin (2 ^ Np) := (PauliCluster.bitsEquiv Np).symm (fun _ => 0)
    have hsd0 : spinDot Np v0 v1 idx0 idx0 = (4 : ℂ)⁻¹ := by
      have hbit0 : ∀ k : Fin Np, bitOf idx0 k = 0 := fun k => congrFun ((PauliCluster.bitsEquiv Np).apply_symm_apply (fun _ => 0)) k
      have hdiag : ∀ a : Fin 4, pauliStr Np (NetworkContraction.embedPairPauli v0 v1 a a) idx0 idx0 =
          pauli1 a 0 0 * pauli1 a 0 0 := fun a => by
        simp only [pauliStr, tensorBit, Matrix.of_apply, hbit0]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v0),
          ← Finset.mul_prod_erase (Finset.univ.erase v0) _
            (Finset.mem_erase.mpr ⟨Ne.symm hne01, Finset.mem_univ v1⟩)]
        have hrest : ∏ k ∈ (Finset.univ.erase v0).erase v1,
            pauli1 (NetworkContraction.embedPairPauli v0 v1 a a k) 0 0 = 1 :=
          Finset.prod_eq_one fun k hk => by
            have hkw : k ≠ v1 := (Finset.mem_erase.mp hk).1
            have hku : k ≠ v0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [NetworkContraction.embedPairPauli, Function.update_of_ne hku, Function.update_of_ne hkw, pauli1]
        rw [hrest, mul_one]; simp [NetworkContraction.embedPairPauli, Function.update_of_ne hne01]
      rw [spinDot_eq_pauli_sum hne01]; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hdiag, pauli1]; norm_num
    have hent := congrFun (congrFun hherm idx0) idx0
    simp only [Matrix.smul_apply, smul_eq_mul, hsd0] at hent
    have hst : star z_κ = z_κ := mul_right_cancel₀ (by norm_num : (4 : ℂ)⁻¹ ≠ 0) hent
    exact Complex.ext (by simp) (by
      have him := congrArg Complex.im hst
      simp only [RCLike.star_def, Complex.conj_im] at him
      simp; linarith)
  set κ : ℝ := z_κ.re
  have hK_ext_eq : linearizedOp hH_ext_coord (P.B L) = ((κ : ℝ) : ℂ) • spinDot Np v0 v1 := by
    rw [hK_ext_eq_z, hz_real]
  have hK_pair_eq : (((P.B L : ℝ) : ℂ)⁻¹) • (M_pair_B - M_pair_2B) =
      ((κ : ℝ) : ℂ) • spinDot 2 ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    dsimp only [M_pair_B, M_pair_2B]
    have hsub : ((1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) + (4 * c_B) • spinDot 2 ⟨0, by omega⟩ ⟨1, by omega⟩) -
        ((1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) + (4 * c_2B) • spinDot 2 ⟨0, by omega⟩ ⟨1, by omega⟩) =
        (4 * c_B - 4 * c_2B) • spinDot 2 ⟨0, by omega⟩ ⟨1, by omega⟩ := by rw [sub_smul]; abel
    rw [hsub, smul_smul]; change z_κ • _ = _; rw [hz_real]
  -- Step 2B: Exact singlet-triplet-plus-leaves spectrum of `H_ext_coord`!
  have hstar_spec : ∀ w : ℕ, w < Np →
      let hHw := segsActHam_isHermitian 1 (subsetSegs es [w] []) (subsetSegs_valid hvalid2_es)
      let Ew := hermGroundEnergy hHw
      (Finset.univ.filter fun j => hHw.eigenvalues j = Ew).card = 2 ∧
      (∀ j, hHw.eigenvalues j = Ew ∨ Ew + P.g_net ≤ hHw.eigenvalues j) := fun w hw => by
    intro hHw Ew
    have hsw := hsub_spec (by omega : 1 ≤ Np) es L hL_Csub hv_es hdeg [w] (by simp) (by simp [hw]) [] (by simp)
    have hkr := segsActHam_kramers_ground_mult_ge_two (subsetSegs es [w] []) (subsetSegs_valid hvalid2_es)
    exact kramers_deg2_of_lowCluster hHw (by positivity : (0 : ℝ) ≤ 64 * Real.exp (-P.c_g * (L : ℝ)))
      (by convert hkr) (by convert hsw.2.1; simp) (by convert hsw.2.2.1)
  -- Inductively add leaves `2, ..., Np - 1` onto `[0, 1]`!
  have hleaves_spec : ∀ k : ℕ, 2 + k ≤ Np →
      let vs := List.range (2 + k)
      let hHv := segsActHam_isHermitian vs.length (subsetSegs es vs [0]) (subsetSegs_valid hvalid2_es)
      ∃ E_lv : ℝ,
        (Finset.univ.filter fun i => hHv.eigenvalues i = Es + E_lv).card = 2 ^ k ∧
        (Finset.univ.filter fun i => hHv.eigenvalues i = Et + E_lv).card = 3 * 2 ^ k ∧
        (∀ i, hHv.eigenvalues i = Es + E_lv ∨ hHv.eigenvalues i = Et + E_lv ∨
          min (Es + E_lv) (Et + E_lv) + P.g_net ≤ hHv.eigenvalues i) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, ?_, ?_, ?_⟩
      · have htr : ∀ (segs' : List WireSeg) (hseq : segs' = pairSegs m d1 d2 halfLen) (hv' : ValidSegs 2 segs'),
            (Finset.univ.filter fun i => (segsActHam_isHermitian 2 segs' hv').eigenvalues i = Es + 0).card = 1 := by
          rintro _ rfl hv'; simpa using hcard_s
        exact htr (subsetSegs es (List.range 2) [0]) (by simpa [List.range_succ] using heq_p) (subsetSegs_valid hvalid2_es)
      · have htr : ∀ (segs' : List WireSeg) (hseq : segs' = pairSegs m d1 d2 halfLen) (hv' : ValidSegs 2 segs'),
            (Finset.univ.filter fun i => (segsActHam_isHermitian 2 segs' hv').eigenvalues i = Et + 0).card = 3 := by
          rintro _ rfl hv'; simpa using hcard_t
        exact htr (subsetSegs es (List.range 2) [0]) (by simpa [List.range_succ] using heq_p) (subsetSegs_valid hvalid2_es)
      · have htr : ∀ (segs' : List WireSeg) (hseq : segs' = pairSegs m d1 d2 halfLen) (hv' : ValidSegs 2 segs'),
            ∀ i, (segsActHam_isHermitian 2 segs' hv').eigenvalues i = Es + 0 ∨
              (segsActHam_isHermitian 2 segs' hv').eigenvalues i = Et + 0 ∨
              min (Es + 0) (Et + 0) + P.g_net ≤ (segsActHam_isHermitian 2 segs' hv').eigenvalues i := by
          rintro _ rfl hv'; simpa using hpair_dich_gnet
        exact htr (subsetSegs es (List.range 2) [0]) (by simpa [List.range_succ] using heq_p) (subsetSegs_valid hvalid2_es)
    | succ k ih =>
      intro hk_le
      obtain ⟨E_lv, hcs_k, hct_k, hd_k⟩ := ih (by omega)
      have hdisj : ∀ x ∈ List.range (2 + k), x ∉ [2 + k] := fun x hx hmem => by
        rw [List.mem_range] at hx; rw [List.mem_singleton] at hmem; omega
      have havoid : ∀ (j : ℕ) (hj : j < es.length), ([0] : List ℕ).contains j = true →
          (es[j]'hj).1 ∉ [2 + k] ∧ (es[j]'hj).2.1 ∉ [2 + k] := fun j hj hc => by
        have hj0 : j = 0 := by simpa using hc
        subst hj0; rw [pairExtEdges_getElem m d1 d2 halfLen hj]; simp; omega
      obtain ⟨_, U_sp, hUsp1, hUsp2, hUspH⟩ := subsetSegs_split_disjoint es [0] hdisj hvalid2_es havoid
      obtain ⟨hstar_c, hstar_d⟩ := hstar_spec (2 + k) (by omega)
      set hH1 := segsActHam_isHermitian (List.range (2 + k)).length (subsetSegs es (List.range (2 + k)) [0]) (subsetSegs_valid hvalid2_es)
      set hH2 := segsActHam_isHermitian 1 (subsetSegs es [2 + k] []) (subsetSegs_valid hvalid2_es)
      set E_w := hermGroundEnergy hH2
      have hJ_lt_gnet : |(Et + E_lv) - (Es + E_lv)| < P.g_net := by
        have h1 : g_min ≤ (1 : ℝ) / (4 * (P.g_inv : ℝ)) := min_le_right _ _
        have h2 : (1 : ℝ) / (4 * (P.g_inv : ℝ)) < (1 : ℝ) / (P.g_inv : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) hginv_pos]; nlinarith only [hginv_pos]
        have heq : (Et + E_lv) - (Es + E_lv) = Jm := by dsimp only [Jm]; ring
        rw [heq]; linarith only [hJ_lt_gmin, h1, h2, P.hginv_le]
      obtain ⟨hks_s, hks_t, hks_d⟩ := kronSum_singlet_triplet_add_deg2 hH1 hH2
        (by intro h; exact hEs_ne_Et (by linarith)) hJ_lt_gnet hcs_k hct_k hd_k hstar_c hstar_d
      -- Transport from `kronSum hH1 hH2` back to `List.range (2 + (k + 1)) = List.range (2 + k) ++ [2 + k]`!
      have hrange_eq : List.range (2 + (k + 1)) = List.range (2 + k) ++ [2 + k] := by
        rw [show 2 + (k + 1) = (2 + k) + 1 by omega, List.range_succ]
      set hH_app := segsActHam_isHermitian (List.range (2 + k) ++ [2 + k]).length
        (subsetSegs es (List.range (2 + k) ++ [2 + k]) [0]) (subsetSegs_valid hvalid2_es)
      have hsum_app : ∀ f : ℝ → ℝ, ∑ i, f (hH_app.eigenvalues i) =
          ∑ p, f ((kronSum_isHermitian hH1 hH2).eigenvalues p) := fun f => by
        have htr := (WireTrotter.hermFunGen_trace_conj_unitary hH_app (kronSum_isHermitian hH1 hH2)
          U_sp (hUsp1.trans (matrix_one_congr_decEq_local _ _)) hUsp2 hUspH f).1
        rw [hermFunGen_trace, hermFunGen_trace] at htr
        exact (Complex.ofReal_inj.mp (by simpa only [Complex.ofReal_sum] using htr)).symm
      have happ_res :
          (Finset.univ.filter fun i => hH_app.eigenvalues i = Es + (E_lv + E_w)).card = 2 ^ (k + 1) ∧
          (Finset.univ.filter fun i => hH_app.eigenvalues i = Et + (E_lv + E_w)).card = 3 * 2 ^ (k + 1) ∧
          (∀ i, hH_app.eigenvalues i = Es + (E_lv + E_w) ∨ hH_app.eigenvalues i = Et + (E_lv + E_w) ∨
            min (Es + (E_lv + E_w)) (Et + (E_lv + E_w)) + P.g_net ≤ hH_app.eigenvalues i) := by
        have ha1 : Es + (E_lv + E_w) = Es + E_lv + E_w := by ring
        have ha2 : Et + (E_lv + E_w) = Et + E_lv + E_w := by ring
        rw [ha1, ha2, show 2 ^ (k + 1) = 2 * 2 ^ k from pow_succ' 2 k]
        exact transport_singlet_triplet_of_sum hH_app (kronSum_isHermitian hH1 hH2) hsum_app hks_s hks_t hks_d
      refine ⟨E_lv + E_w, ?_⟩
      have htr_r : ∀ (l : List ℕ) (hl : l = List.range (2 + k) ++ [2 + k]) (hvl : ValidSegs l.length (subsetSegs es l [0])),
          let hHl := segsActHam_isHermitian l.length (subsetSegs es l [0]) hvl
          (Finset.univ.filter fun i => hHl.eigenvalues i = Es + (E_lv + E_w)).card = 2 ^ (k + 1) ∧
          (Finset.univ.filter fun i => hHl.eigenvalues i = Et + (E_lv + E_w)).card = 3 * 2 ^ (k + 1) ∧
          (∀ i, hHl.eigenvalues i = Es + (E_lv + E_w) ∨ hHl.eigenvalues i = Et + (E_lv + E_w) ∨
            min (Es + (E_lv + E_w)) (Et + (E_lv + E_w)) + P.g_net ≤ hHl.eigenvalues i) := by
        rintro _ rfl _; exact happ_res
      exact htr_r (List.range (2 + (k + 1))) hrange_eq (subsetSegs_valid hvalid2_es)
  -- Transport `hleaves_spec (Np - 2)` to `H_ext_coord` via `U_coord`!
  obtain ⟨E_lv, hlv_s, hlv_t, hlv_d⟩ := hleaves_spec (Np - 2) (by omega)
  have hNp_eq : 2 + (Np - 2) = Np := by omega
  have hcoord_spec :
      (Finset.univ.filter fun i => hH_ext_coord.eigenvalues i = Es + E_lv).card = 2 ^ (Np - 2) ∧
      (Finset.univ.filter fun i => hH_ext_coord.eigenvalues i = Et + E_lv).card = 3 * 2 ^ (Np - 2) ∧
      (∀ i, hH_ext_coord.eigenvalues i = Es + E_lv ∨ hH_ext_coord.eigenvalues i = Et + E_lv ∨
        min (Es + E_lv) (Et + E_lv) + P.g_net ≤ hH_ext_coord.eigenvalues i) := by
    have htr_np : ∀ (n : ℕ) (hn : n = Np) (hv : ValidSegs n (subsetSegs es (List.range Np) [0])),
        (Finset.univ.filter fun i => (segsActHam_isHermitian n (subsetSegs es (List.range Np) [0]) hv).eigenvalues i = Es + E_lv).card = 2 ^ (Np - 2) ∧
        (Finset.univ.filter fun i => (segsActHam_isHermitian n (subsetSegs es (List.range Np) [0]) hv).eigenvalues i = Et + E_lv).card = 3 * 2 ^ (Np - 2) ∧
        (∀ i, (segsActHam_isHermitian n (subsetSegs es (List.range Np) [0]) hv).eigenvalues i = Es + E_lv ∨
          (segsActHam_isHermitian n (subsetSegs es (List.range Np) [0]) hv).eigenvalues i = Et + E_lv ∨
          min (Es + E_lv) (Et + E_lv) + P.g_net ≤ (segsActHam_isHermitian n (subsetSegs es (List.range Np) [0]) hv).eigenvalues i) →
        (Finset.univ.filter fun i => (segsActHam_isHermitian Np (subsetSegs es (List.range Np) [0]) hval_ext).eigenvalues i = Es + E_lv).card = 2 ^ (Np - 2) ∧
        (Finset.univ.filter fun i => (segsActHam_isHermitian Np (subsetSegs es (List.range Np) [0]) hval_ext).eigenvalues i = Et + E_lv).card = 3 * 2 ^ (Np - 2) ∧
        (∀ i, (segsActHam_isHermitian Np (subsetSegs es (List.range Np) [0]) hval_ext).eigenvalues i = Es + E_lv ∨
          (segsActHam_isHermitian Np (subsetSegs es (List.range Np) [0]) hval_ext).eigenvalues i = Et + E_lv ∨
          min (Es + E_lv) (Et + E_lv) + P.g_net ≤ (segsActHam_isHermitian Np (subsetSegs es (List.range Np) [0]) hval_ext).eigenvalues i) := by
      rintro _ rfl _ h; exact h
    have hseg_spec :
        (Finset.univ.filter fun i => (segsActHam_isHermitian Np (subsetSegs es (List.range Np) [0]) hval_ext).eigenvalues i = Es + E_lv).card = 2 ^ (Np - 2) ∧
        (Finset.univ.filter fun i => (segsActHam_isHermitian Np (subsetSegs es (List.range Np) [0]) hval_ext).eigenvalues i = Et + E_lv).card = 3 * 2 ^ (Np - 2) ∧
        (∀ i, (segsActHam_isHermitian Np (subsetSegs es (List.range Np) [0]) hval_ext).eigenvalues i = Es + E_lv ∨
          (segsActHam_isHermitian Np (subsetSegs es (List.range Np) [0]) hval_ext).eigenvalues i = Et + E_lv ∨
          min (Es + E_lv) (Et + E_lv) + P.g_net ≤ (segsActHam_isHermitian Np (subsetSegs es (List.range Np) [0]) hval_ext).eigenvalues i) := by
      refine htr_np (List.range Np).length List.length_range (subsetSegs_valid hvalid2_es) ?_
      have htr2 : ∀ (k : ℕ) (hk : k = Np),
          ((Finset.univ.filter fun i => (segsActHam_isHermitian (List.range k).length (subsetSegs es (List.range k) [0]) (subsetSegs_valid hvalid2_es)).eigenvalues i = Es + E_lv).card = 2 ^ (Np - 2) ∧
           (Finset.univ.filter fun i => (segsActHam_isHermitian (List.range k).length (subsetSegs es (List.range k) [0]) (subsetSegs_valid hvalid2_es)).eigenvalues i = Et + E_lv).card = 3 * 2 ^ (Np - 2) ∧
           (∀ i, (segsActHam_isHermitian (List.range k).length (subsetSegs es (List.range k) [0]) (subsetSegs_valid hvalid2_es)).eigenvalues i = Es + E_lv ∨
             (segsActHam_isHermitian (List.range k).length (subsetSegs es (List.range k) [0]) (subsetSegs_valid hvalid2_es)).eigenvalues i = Et + E_lv ∨
             min (Es + E_lv) (Et + E_lv) + P.g_net ≤ (segsActHam_isHermitian (List.range k).length (subsetSegs es (List.range k) [0]) (subsetSegs_valid hvalid2_es)).eigenvalues i)) →
          ((Finset.univ.filter fun i => (segsActHam_isHermitian (List.range Np).length (subsetSegs es (List.range Np) [0]) (subsetSegs_valid hvalid2_es)).eigenvalues i = Es + E_lv).card = 2 ^ (Np - 2) ∧
           (Finset.univ.filter fun i => (segsActHam_isHermitian (List.range Np).length (subsetSegs es (List.range Np) [0]) (subsetSegs_valid hvalid2_es)).eigenvalues i = Et + E_lv).card = 3 * 2 ^ (Np - 2) ∧
           (∀ i, (segsActHam_isHermitian (List.range Np).length (subsetSegs es (List.range Np) [0]) (subsetSegs_valid hvalid2_es)).eigenvalues i = Es + E_lv ∨
             (segsActHam_isHermitian (List.range Np).length (subsetSegs es (List.range Np) [0]) (subsetSegs_valid hvalid2_es)).eigenvalues i = Et + E_lv ∨
             min (Es + E_lv) (Et + E_lv) + P.g_net ≤ (segsActHam_isHermitian (List.range Np).length (subsetSegs es (List.range Np) [0]) (subsetSegs_valid hvalid2_es)).eigenvalues i)) := by
        rintro _ rfl h; exact h
      exact htr2 (2 + (Np - 2)) hNp_eq ⟨hlv_s, hlv_t, hlv_d⟩
    exact transport_singlet_triplet_of_sum hH_ext_coord
      (segsActHam_isHermitian Np (subsetSegs es (List.range Np) [0]) hval_ext)
      hsum_coord hseg_spec.1 hseg_spec.2.1 hseg_spec.2.2
  -- Step 2C: Apply `isolated_pair_kappa_readout_abstract`!
  have hε_ext_1000 : ε_ext ≤ 1 / 1000 := by
    have hL_cnet : (2 * Real.log 150000 + 2) / c_net ≤ (L : ℝ) := by
      have h1 : Nat.ceil ((2 * Real.log 150000 + 2) / c_net) + 1 ≤ L :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
      have h2 : (Nat.ceil ((2 * Real.log 150000 + 2) / c_net) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((2 * Real.log 150000 + 2) / c_net) ≤ L)
      exact le_trans (Nat.le_ceil _) h2
    have hmul := mul_le_mul_of_nonneg_left hL_cnet hc_net.le
    rw [mul_div_cancel₀ _ hc_net.ne'] at hmul
    have hexp : Real.exp (-c_net * (L : ℝ)) ≤ (150000 : ℝ)⁻¹ := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 150000), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith only [hmul, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 150000)])
    dsimp only [ε_ext, ε₀]; linarith only [hexp]
  have hne01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v0, v1] at this
  have hα2 : 2 ≤ Fintype.card (Fin (segsTotalDiamonds (subsetSegs es (List.range Np) [0])) → CellIdx) := by
    have hM_ext_pos : 1 ≤ segsTotalDiamonds (subsetSegs es (List.range Np) [0]) := by
      have hdec := (WireTrotter.subsetSegs_range_edge_decomp es
        (fun e he => ⟨(hv_es e he).1, (hv_es e he).2.1, (hv_es e he).2.2.1, le_trans hL2 (hv_es e he).2.2.2.1⟩) [0]).2.1
      rw [hdec]
      have hmem : m ∈ es.map (fun e => e.2.2) := by
        refine List.mem_map.mpr ⟨(0, 1, m), ?_, rfl⟩
        have h0 := pairExtEdges_getElem m d1 d2 halfLen he0_lt
        simp only [↓reduceIte] at h0
        rw [← h0]; exact List.getElem_mem he0_lt
      have hle := List.le_sum_of_mem hmem
      omega
    rw [Fintype.card_fun, Fintype.card_fin]
    have hcell : Fintype.card CellIdx = 12 := by decide
    rw [hcell]
    calc 2 ≤ 12 ^ 1 := by norm_num
      _ ≤ 12 ^ segsTotalDiamonds (subsetSegs es (List.range Np) [0]) := Nat.pow_le_pow_right (by norm_num) hM_ext_pos
  have hJm_lt_gnet : |(Et + E_lv) - (Es + E_lv)| < P.g_net := by
    have h1 : g_min ≤ (1 : ℝ) / (4 * (P.g_inv : ℝ)) := min_le_right _ _
    have h2 : (1 : ℝ) / (4 * (P.g_inv : ℝ)) < (1 : ℝ) / (P.g_inv : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hginv_pos]; nlinarith only [hginv_pos]
    have heq : (Et + E_lv) - (Es + E_lv) = Jm := by dsimp only [Jm]; ring
    rw [heq]; linarith only [hJ_lt_gmin, h1, h2, P.hginv_le]
  have hκ_Jm : |κ - Jm| ≤ 936 * ε_ext * |Jm| + 52 * (η_hi_ext / P.B L) := by
    have h1 := isolated_pair_kappa_readout_abstract hNp_ge2 hα2 hne01 hH_ext_coord hB_pos
      (by dsimp only [ε_ext, ε₀]; positivity) hε_ext_1000
      (by dsimp only [η_hi_ext]; positivity)
      (by intro h; exact hEs_ne_Et (by linarith)) hJm_lt_gnet
      hω_ext hA_P_ext hptr_ext hr_ext hη_hi_ext hK_ext_eq
      hcoord_spec.1 hcoord_spec.2.1 hcoord_spec.2.2
    have hsub : (Et + E_lv) - (Es + E_lv) = Jm := by dsimp only [Jm]; ring
    rwa [hsub] at h1
  have hfinal_op : opNormBoundGen
      ((((P.B L : ℝ) : ℂ)⁻¹) • (M_pair_B - M_pair_2B) -
        ((Jm : ℝ) : ℂ) • spinDot 2 ⟨0, by omega⟩ ⟨1, by omega⟩)
      (Real.exp (-c_pair * (L : ℝ)) * |Jm| +
        Real.exp (-(4 * |Real.log P.r_minus| + 100) * (L : ℝ))) := by
    rw [hK_pair_eq, ← sub_smul, ← Complex.ofReal_sub]
    have hne01_2 : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this
    have hsd := opNormBoundGen_smul (((κ - Jm : ℝ) : ℂ))
      (opNormBound_spinDot 2 hne01_2)
    rw [Complex.norm_real, Real.norm_eq_abs] at hsd
    refine opNormBoundGen_mono hsd ?_
    have hterm1 : (3 / 4) * (936 * ε_ext) ≤ Real.exp (-c_pair * (L : ℝ)) := by
      have hL_cnet : (2 * Real.log 150000 + 2) / c_net ≤ (L : ℝ) := by
        have h1 : Nat.ceil ((2 * Real.log 150000 + 2) / c_net) + 1 ≤ L :=
          le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
        have h2 : (Nat.ceil ((2 * Real.log 150000 + 2) / c_net) : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil ((2 * Real.log 150000 + 2) / c_net) ≤ L)
        exact le_trans (Nat.le_ceil _) h2
      have hmul := mul_le_mul_of_nonneg_left hL_cnet hc_net.le
      rw [mul_div_cancel₀ _ hc_net.ne'] at hmul
      have hhalf : Real.exp (-(c_net / 2) * (L : ℝ)) ≤ (150000 : ℝ)⁻¹ := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 150000), ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by linarith only [hmul])
      have hc_le : Real.exp (-(c_net / 2) * (L : ℝ)) ≤ Real.exp (-c_pair * (L : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith only [min_le_left (c_net / 2) (P.c_g / 2), hL_pos])
      have hsplit : Real.exp (-c_net * (L : ℝ)) =
          Real.exp (-(c_net / 2) * (L : ℝ)) * Real.exp (-(c_net / 2) * (L : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hcoef : (3 / 4) * (936 * ε_ext) = 84240 * Real.exp (-c_net * (L : ℝ)) := by
        dsimp only [ε_ext, ε₀]; ring
      rw [hcoef, hsplit]
      have h101 : 84240 * Real.exp (-(c_net / 2) * (L : ℝ)) ≤ 1 := by linarith only [hhalf]
      nlinarith only [h101, hc_le, Real.exp_pos (-(c_net / 2) * (L : ℝ))]
    have hterm2 : (3 / 4) * (52 * (η_hi_ext / P.B L)) ≤ Real.exp (-(4 * |Real.log P.r_minus| + 100) * (L : ℝ)) := by
      have hB_ge80 : (80 : ℝ) ≤ P.B L := by
        unfold Sec6Params.B
        have hL10r : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL10
        nlinarith only [hCB_ge8, hL10r]
      have hdiv_le1 : 78 / P.B L ≤ 1 := (div_le_one hB_pos).mpr (by linarith only [hB_ge80])
      have hexp_le : Real.exp (-P.B L * P.g_net / 4) ≤ Real.exp (-(4 * |Real.log P.r_minus| + 100) * (L : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : P.B L * P.g_net / 4 = (2 * (P.C_pow : ℝ) * P.g_net) * (L : ℝ) := by
          unfold Sec6Params.B Sec6Params.C_B; ring
        nlinarith only [h1, P.hC_pow_gap, hL_pos]
      have hrew : (3 / 4) * (52 * (η_hi_ext / P.B L)) = (78 / P.B L) * Real.exp (-P.B L * P.g_net / 4) := by
        dsimp only [η_hi_ext]; ring
      rw [hrew]
      nlinarith only [hdiv_le1, hexp_le, Real.exp_pos (-P.B L * P.g_net / 4)]
    have h1 : |κ - Jm| * (3 / 4) ≤ (3 / 4) * (936 * ε_ext) * |Jm| + (3 / 4) * (52 * (η_hi_ext / P.B L)) := by
      linarith only [hκ_Jm]
    nlinarith only [h1, hterm1, hterm2, abs_nonneg Jm]
  exact ⟨M_pair_B, M_pair_2B, hlim_B.1, hlim_2B.1, hfinal_op⟩

end PairReadoutAndMultiwire

end
end QMC.DiamondWires.Section6Core
