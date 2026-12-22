import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic
import QMC.DiamondWires.SpinCell
import QMC.DiamondWires.MatrixAnalysis

/-!
# Pauli-String Block Analysis, Linearization Readout & Shift Cluster Expansion

Formalizes the matrix-analysis, Pauli-string, linearization, and cluster-expansion components
of Sections 6.2, 6.3, and 6.5 of the paper:

1. **Part 1 (Section 6.2 — Pauli Strings, Block Expansion & Rank-One Ancilla Approximation)**:
   - `pauli1`, `pauliStr`, `pauliSign`, orthogonality and trace orthogonality.
   - `pauliBlock`, completeness (`pauliBlock_decomp`), Parseval (`pauliBlock_parseval`), and the
     exact averaged conjugation identity (`pauliBlock_hsNormSq_eq_avg`).
   - Termwise square-root combinatorial bound (`sum_ne_zero_sqrt_expansion_le`).
   - Rank-one ancilla approximation (`hermitian_approx_id_tensor_rankOne`) and Weyl spectral-gap
     corollary (`low_energy_spectrum_of_filter_approx`).
2. **Part 2 (Section 6.3 — Linearization & Logical Energy Readout)**:
   - Energy shift `energyShift`, linearized operator `linearizedOp`, `energyShift_ge_matGroundEnergy`,
     `linearizedOp_trace_zero`, and `scalar_linearization_bound`.
   - Linearization & restriction theorem (`linearization_readout_bound`, Eq. `eq:read`) and
     isolated pair readout (`isolated_pair_K_bound`, Eq. `eq:pair-k`).
3. **Part 3 (Section 6.5 — Direct `log S_t` Cluster Expansion, Möbius Cancellation & Low-Energy Mean)**:
   - Direct Mercator power-series tail bound (`log_cluster_tail_bound`).
   - Exact Möbius inversion (`mobius_inversion`, `mobius_coeff_eq`), disconnected-set cancellation
     (`mobius_coeff_disconnected_zero`, `mobius_coeff_zero_of_not_connected`), and bounded-degree
     connected edge-subset count (`card_connected_edge_subsets_le`).
   - Low-energy mean approximation (`low_energy_mean_approx_z0`).
-/

namespace QMC.DiamondWires.PauliCluster

open Matrix BigOperators Finset QMC.Spin QMC.Reduction QMC.Preconditions.BDL QMC.QMA.SpectralApprox
  QMC.DiamondWires
open scoped Matrix Kronecker

noncomputable section

/-! ## Section 0: Partial Trace, Ket-Bra, Tensor Vectors & Operator-Norm Helpers -/

/-- Partial trace over the first (left) subsystem `ι`. -/
abbrev partialTraceLeft {ι κ : Type*} [Fintype ι] (A : Matrix (ι × κ) (ι × κ) ℂ) : Matrix κ κ ℂ :=
  ptraceL A

/-- Partial trace over the second (right) subsystem `κ`. -/
abbrev partialTraceRight {ι κ : Type*} [Fintype κ] (A : Matrix (ι × κ) (ι × κ) ℂ) : Matrix ι ι ℂ :=
  ptraceR A

/-- Rank-one outer product `|u⟩⟨v|`. -/
abbrev ketBra {ι : Type*} (u v : ι → ℂ) : Matrix ι ι ℂ :=
  outer u v

/-- Product vector `u ⊗ v` on `ι × κ`. -/
def kronVec {ι κ : Type*} (u : ι → ℂ) (v : κ → ℂ) : ι × κ → ℂ :=
  fun p => u p.1 * v p.2

lemma normSqG_kronVec {ι κ : Type*} [Fintype ι] [Fintype κ] (u : ι → ℂ) (v : κ → ℂ) :
    normSqG (kronVec u v) = normSqG u * normSqG v := by
  unfold normSqG kronVec
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]

lemma kron_mulVec_kronVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (u : ι → ℂ) (v : κ → ℂ) :
    (A ⊗ₖ B) *ᵥ kronVec u v = kronVec (A *ᵥ u) (B *ᵥ v) := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, Matrix.kroneckerMap_apply, kronVec]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => by ring

lemma rayleighG_kron_kronVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (u : ι → ℂ) (v : κ → ℂ) :
    rayleighG (A ⊗ₖ B) (kronVec u v) =
      ((star u ⬝ᵥ (A *ᵥ u)) * (star v ⬝ᵥ (B *ᵥ v))).re := by
  unfold rayleighG
  rw [kron_mulVec_kronVec]
  apply congrArg Complex.re
  simp only [dotProduct, Pi.star_apply, kronVec, star_mul']
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma rayleighG_sub {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : ι → ℂ) :
    rayleighG (A - B) v = rayleighG A v - rayleighG B v := by
  simp [rayleighG, Matrix.sub_mulVec, dotProduct_sub]

lemma rayleighG_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    rayleighG (1 : Matrix ι ι ℂ) v = normSqG v := by
  unfold rayleighG
  rw [Matrix.one_mulVec, normSqG_eq_dotProduct_re]

lemma abs_rayleighG_le_of_opNormBoundGen {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} {M : ℝ} (hA : opNormBoundGen A M) (v : ι → ℂ) :
    |rayleighG A v| ≤ M * normSqG v := by
  calc |rayleighG A v|
      ≤ ‖star v ⬝ᵥ (A *ᵥ v)‖ := Complex.abs_re_le_norm _
    _ ≤ M * Real.sqrt (normSqG v) * Real.sqrt (normSqG v) := norm_dotProduct_mulVec_le hA v v
    _ = M * normSqG v := by rw [mul_assoc, Real.mul_self_sqrt (normSqG_nonneg v)]

lemma opNormBoundGen_sum {ι κ γ : Type*} [Fintype ι] [Fintype κ]
    (s : Finset γ) (f : γ → Matrix ι κ ℂ) (M : γ → ℝ)
    (hf : ∀ x ∈ s, opNormBoundGen (f x) (M x)) :
    opNormBoundGen (∑ x ∈ s, f x) (∑ x ∈ s, M x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using opNormBoundGen_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact opNormBoundGen_add (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma opNormBoundGen_of_herm_rayleigh {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {M : ℝ} (hM : 0 ≤ M)
    (hray : ∀ v : ι → ℂ, |rayleighG A v| ≤ M * normSqG v) :
    opNormBoundGen A M := by
  rw [← hermFunGen_id hA]
  refine opNormBoundGen_hermFunGen hA id hM fun i => ?_
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  let v : ι → ℂ := fun r => U r i
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUv : Uᴴ *ᵥ v = Pi.single i 1 := by
    ext k
    have h := congr_fun (congr_fun hU2 k) i
    simpa [Matrix.mul_apply, mulVec, dotProduct, v, Matrix.one_apply, Pi.single_apply] using h
  obtain ⟨hr, hn⟩ := herm_rayleigh_eigenvector hA v
  have hnv : normSqG v = 1 := by
    unfold normSqG; rw [hn]; change ∑ k, Complex.normSq ((Uᴴ *ᵥ v) k) = 1
    rw [hUv]; simp [Pi.single_apply]
  have hrv : rayleighG A v = hA.eigenvalues i := by
    unfold rayleighG; rw [hr]
    change ∑ k, hA.eigenvalues k * Complex.normSq ((Uᴴ *ᵥ v) k) = hA.eigenvalues i
    rw [hUv]; simp [Pi.single_apply]
  have hb := hray v
  rw [hrv, hnv, mul_one] at hb
  exact hb

lemma opNormBoundGen_herm_eigenvalue_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {M : ℝ} (hM : opNormBoundGen A M) (i : ι) :
    |hA.eigenvalues i| ≤ M := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  let v : ι → ℂ := fun r => U r i
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUv : Uᴴ *ᵥ v = Pi.single i 1 := by
    ext k
    have h := congr_fun (congr_fun hU2 k) i
    simpa [Matrix.mul_apply, mulVec, dotProduct, v, Matrix.one_apply, Pi.single_apply] using h
  obtain ⟨hr, hn⟩ := herm_rayleigh_eigenvector hA v
  have hnv : normSqG v = 1 := by
    unfold normSqG; rw [hn]; change ∑ k, Complex.normSq ((Uᴴ *ᵥ v) k) = 1
    rw [hUv]; simp [Pi.single_apply]
  have hrv : rayleighG A v = hA.eigenvalues i := by
    unfold rayleighG; rw [hr]
    change ∑ k, hA.eigenvalues k * Complex.normSq ((Uᴴ *ᵥ v) k) = hA.eigenvalues i
    rw [hUv]; simp [Pi.single_apply]
  have hb := abs_rayleighG_le_of_opNormBoundGen hM v
  rwa [hrv, hnv, mul_one] at hb

lemma ketBra_isHermitian {ι : Type*} (u : ι → ℂ) : (ketBra u u).IsHermitian := by
  ext i j
  simp [ketBra, outer, conjTranspose_apply, mul_comm]

lemma ketBra_mulVec {ι : Type*} [Fintype ι] (u v w : ι → ℂ) :
    ketBra u v *ᵥ w = (star v ⬝ᵥ w) • u := by
  ext i
  simp only [ketBra, outer, mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma ketBra_mul_self {ι : Type*} [Fintype ι] {ω : ι → ℂ} (hω : normSqG ω = 1) :
    ketBra ω ω * ketBra ω ω = ketBra ω ω := by
  ext i j
  simp only [ketBra, outer, Matrix.mul_apply, Matrix.of_apply]
  have hdot : ∑ k : ι, star (ω k) * ω k = 1 := by
    have h1 : ∀ k : ι, star (ω k) * ω k = ((Complex.normSq (ω k) : ℝ) : ℂ) := fun k => by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
    simp_rw [h1, ← Complex.ofReal_sum]
    change ((normSqG ω : ℝ) : ℂ) = 1
    rw [hω, Complex.ofReal_one]
  calc ∑ k : ι, ω i * star (ω k) * (ω k * star (ω j))
      = (ω i * star (ω j)) * ∑ k : ι, star (ω k) * ω k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ = ω i * star (ω j) := by rw [hdot, mul_one]

lemma ketBra_trace {ι : Type*} [Fintype ι] (ω : ι → ℂ) :
    (ketBra ω ω).trace = ((normSqG ω : ℝ) : ℂ) := by
  simp only [ketBra, outer, Matrix.trace, Matrix.diag, Matrix.of_apply, normSqG, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]

lemma opNormBoundGen_ketBra {ι : Type*} [Fintype ι] {ω : ι → ℂ} (hω : normSqG ω = 1) :
    opNormBoundGen (ketBra ω ω) 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  rw [ketBra_mulVec, normSq_smul, hω, mul_one, one_pow, one_mul, ← Complex.sq_norm]
  have hcs := norm_dotProduct_le ω v
  rw [hω, Real.sqrt_one, one_mul] at hcs
  calc ‖star ω ⬝ᵥ v‖ ^ 2 ≤ (Real.sqrt (normSqG v)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcs 2
    _ = normSqG v := Real.sq_sqrt (normSqG_nonneg v)

lemma rayleighG_ketBra {ι : Type*} [Fintype ι] (ω v : ι → ℂ) :
    rayleighG (ketBra ω ω) v = Complex.normSq (star ω ⬝ᵥ v) := by
  unfold rayleighG
  rw [ketBra_mulVec, dotProduct_smul, smul_eq_mul]
  have hconj : star v ⬝ᵥ ω = star (star ω ⬝ᵥ v) := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hconj, mul_comm, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma trace_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (A ⊗ₖ B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

lemma partialTraceLeft_isHermitian {ι κ : Type*} [Fintype ι]
    {A : Matrix (ι × κ) (ι × κ) ℂ} (hA : A.IsHermitian) :
    (partialTraceLeft A).IsHermitian := by
  ext a b
  simp only [partialTraceLeft, ptraceL, conjTranspose_apply, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congr_fun (congr_fun hA.eq (i, a)) (i, b)

lemma partialTraceRight_isHermitian {ι κ : Type*} [Fintype κ]
    {A : Matrix (ι × κ) (ι × κ) ℂ} (hA : A.IsHermitian) :
    (partialTraceRight A).IsHermitian := by
  ext i j
  simp only [partialTraceRight, ptraceR, conjTranspose_apply, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congr_fun (congr_fun hA.eq (i, a)) (j, a)

lemma partialTraceLeft_trace {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix (ι × κ) (ι × κ) ℂ) :
    (partialTraceLeft A).trace = A.trace := by
  simp only [partialTraceLeft, ptraceL, Matrix.trace, Matrix.diag, Matrix.of_apply]
  rw [Fintype.sum_prod_type_right]

lemma partialTraceRight_trace {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix (ι × κ) (ι × κ) ℂ) :
    (partialTraceRight A).trace = A.trace := by
  simp only [partialTraceRight, ptraceR, Matrix.trace, Matrix.diag, Matrix.of_apply]
  rw [Fintype.sum_prod_type]

lemma rayleighG_partialTraceLeft {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix (ι × κ) (ι × κ) ℂ) (w : κ → ℂ) :
    rayleighG (partialTraceLeft A) w =
      ∑ r : ι, rayleighG A (kronVec (Pi.single r 1) w) := by
  unfold rayleighG
  rw [← Complex.re_sum]
  apply congrArg Complex.re
  simp only [partialTraceLeft, ptraceL, Matrix.of_apply, dotProduct, mulVec, Pi.star_apply,
    kronVec, star_mul']
  have hrhs : ∀ r : ι,
      ∑ p : ι × κ, star ((Pi.single r 1 : ι → ℂ) p.1) * star (w p.2) *
        ∑ q : ι × κ, A p q * ((Pi.single r 1 : ι → ℂ) q.1 * w q.2) =
      ∑ a : κ, star (w a) * ∑ b : κ, A (r, a) (r, b) * w b := fun r => by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Pi.single_eq_same, star_one, one_mul]
      congr 1
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
      · refine Finset.sum_congr rfl fun b _ => by simp [Pi.single_eq_same]
      · intro r' _ hr'
        exact Finset.sum_eq_zero fun b _ => by simp [Pi.single_eq_of_ne hr']
      · intro hm; exact absurd (Finset.mem_univ r) hm
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun a _ => by simp [Pi.single_eq_of_ne hr']
    · intro hm; exact absurd (Finset.mem_univ r) hm
  simp_rw [hrhs]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]

lemma rayleighG_partialTraceRight {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix (ι × κ) (ι × κ) ℂ) (x : ι → ℂ) :
    rayleighG (partialTraceRight A) x =
      ∑ a : κ, rayleighG A (kronVec x (Pi.single a 1)) := by
  unfold rayleighG
  rw [← Complex.re_sum]
  apply congrArg Complex.re
  simp only [partialTraceRight, ptraceR, Matrix.of_apply, dotProduct, mulVec, Pi.star_apply,
    kronVec, star_mul']
  have hrhs : ∀ a : κ,
      ∑ p : ι × κ, star (x p.1) * star ((Pi.single a 1 : κ → ℂ) p.2) *
        ∑ q : ι × κ, A p q * (x q.1 * (Pi.single a 1 : κ → ℂ) q.2) =
      ∑ i : ι, star (x i) * ∑ j : ι, A (i, a) (j, a) * x j := fun a => by
    rw [Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.single_eq_same, star_one, mul_one]
      congr 1
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun j _ => by simp [Pi.single_eq_same]
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun j _ => by simp [Pi.single_eq_of_ne ha']
      · intro hm; exact absurd (Finset.mem_univ a) hm
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun i _ => by simp [Pi.single_eq_of_ne ha']
    · intro hm; exact absurd (Finset.mem_univ a) hm
  simp_rw [hrhs]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]

/-! ## Part 1: Pauli Strings on `N` Qubits & Partial-Trace / Block Expansion (Section 6.2) -/

/-- Single-qubit Pauli matrices `I, X, Y, Z` indexed by `Fin 4`. -/
def pauli1 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![1, 0; 0, 1]
  | ⟨1, _⟩ => !![0, 1; 1, 0]
  | ⟨2, _⟩ => !![0, -Complex.I; Complex.I, 0]
  | ⟨3, _⟩ => !![1, 0; 0, -1]

/-- Single-qubit Pauli commutation sign `χ_p(q) ∈ {+1, -1}` (`σ_q σ_p σ_q = χ_p(q) σ_p`). -/
def pauliSign1 (p q : Fin 4) : ℝ :=
  if p = 0 ∨ q = 0 ∨ p = q then 1 else -1

lemma pauli1_zero : pauli1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1]

lemma pauli1_isHermitian (p : Fin 4) : (pauli1 p).IsHermitian := by
  fin_cases p <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1])

lemma pauli1_mul_self (p : Fin 4) : pauli1 p * pauli1 p = 1 := by
  fin_cases p <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1, Matrix.mul_apply, Fin.sum_univ_two])

lemma pauli1_conj_eq_sign (p q : Fin 4) :
    pauli1 q * pauli1 p * pauli1 q = (pauliSign1 p q : ℂ) • pauli1 p := by
  fin_cases p <;> fin_cases q <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli1, pauliSign1, Matrix.mul_apply, Fin.sum_univ_two])

lemma pauliSign1_orthog (p p' : Fin 4) :
    ∑ q : Fin 4, pauliSign1 p q * pauliSign1 p' q = if p = p' then 4 else 0 := by
  fin_cases p <;> fin_cases p' <;> norm_num [Fin.sum_univ_four, pauliSign1]

lemma pauli1_trace_orthog (p p' : Fin 4) :
    (pauli1 p * pauli1 p').trace = if p = p' then 2 else 0 := by
  fin_cases p <;> fin_cases p' <;>
    simp [pauli1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

lemma pauli1_completeness (r₁ c₁ r₂ c₂ : Fin 2) :
    ∑ p : Fin 4, pauli1 p r₁ c₁ * pauli1 p c₂ r₂ =
      if r₁ = r₂ ∧ c₁ = c₂ then (2 : ℂ) else 0 := by
  fin_cases r₁ <;> fin_cases c₁ <;> fin_cases r₂ <;> fin_cases c₂ <;>
    simp [pauli1, Fin.sum_univ_four] <;> norm_num

/-- Bit `i : Fin N` of computational basis index `s : Fin (2 ^ N)`. -/
def bitOf {N : ℕ} (s : Fin (2 ^ N)) (i : Fin N) : Fin 2 :=
  if s.val.testBit i.val then 1 else 0

private lemma bitOf_injective (N : ℕ) :
    Function.Injective (fun s : Fin (2 ^ N) => fun i : Fin N => bitOf s i) := by
  intro r c h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < N
  · have hi := congr_fun h ⟨k, hk⟩
    dsimp only [bitOf] at hi
    cases hr : r.val.testBit k <;> cases hc : c.val.testBit k <;> simp_all
  · have hr : r.val.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)))
    have hc : c.val.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)))
    rw [hr, hc]

/-- Equivalence between `Fin (2 ^ N)` and bit-vectors `Fin N → Fin 2`. -/
def bitsEquiv (N : ℕ) : Fin (2 ^ N) ≃ (Fin N → Fin 2) :=
  Equiv.ofBijective (fun s i => bitOf s i)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨bitOf_injective N, by simp [Fintype.card_fin]⟩)

/-- Bit-indexed tensor product of `N` single-qubit `2 × 2` matrices on `Fin (2 ^ N)`. -/
def tensorBit (N : ℕ) (f : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  Matrix.of fun r c => ∏ i : Fin N, f i (bitOf r i) (bitOf c i)

lemma tensorBit_one (N : ℕ) :
    tensorBit N (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext r c
  simp only [tensorBit, Matrix.of_apply, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc; simp
  · rw [ite_eq_right hrc]
    have hex : ∃ i : Fin N, bitOf r i ≠ bitOf c i := by
      by_contra hall
      push Not at hall
      exact hrc (bitOf_injective N (funext hall))
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

lemma tensorBit_conjTranspose (N : ℕ) (f : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorBit N f)ᴴ = tensorBit N (fun i => (f i)ᴴ) := by
  ext r c
  simp only [tensorBit, conjTranspose_apply, Matrix.of_apply, star_prod]

lemma tensorBit_mul (N : ℕ) (f g : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorBit N f * tensorBit N g = tensorBit N (fun i => f i * g i) := by
  ext r c
  simp only [tensorBit, Matrix.mul_apply, Matrix.of_apply]
  have hre : ∑ k : Fin (2 ^ N), (∏ i : Fin N, f i (bitOf r i) (bitOf k i)) *
      (∏ i : Fin N, g i (bitOf k i) (bitOf c i)) =
      ∑ x : Fin N → Fin 2, ∏ i : Fin N, f i (bitOf r i) (x i) * g i (x i) (bitOf c i) := by
    rw [← (bitsEquiv N).sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.prod_mul_distrib]
    rfl
  rw [hre]
  exact (Fintype.prod_sum (fun i b => f i (bitOf r i) b * g i b (bitOf c i))).symm

lemma tensorBit_trace (N : ℕ) (f : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorBit N f).trace = ∏ i : Fin N, (f i).trace := by
  simp only [tensorBit, Matrix.trace, Matrix.diag, Matrix.of_apply]
  have hre : ∑ r : Fin (2 ^ N), ∏ i : Fin N, f i (bitOf r i) (bitOf r i) =
      ∑ x : Fin N → Fin 2, ∏ i : Fin N, f i (x i) (x i) :=
    (bitsEquiv N).sum_comp (fun x : Fin N → Fin 2 => ∏ i : Fin N, f i (x i) (x i))
  rw [hre]
  exact (Fintype.prod_sum (fun i b => f i b b)).symm

lemma tensorBit_smul (N : ℕ) (c : Fin N → ℂ) (f : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorBit N (fun i => c i • f i) = (∏ i : Fin N, c i) • tensorBit N f := by
  ext r k
  simp only [tensorBit, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- `N`-qubit Pauli string `⊗_{i=0}^{N-1} σ_{P(i)}` on `Fin (2 ^ N)`. -/
def pauliStr (N : ℕ) (P : Fin N → Fin 4) : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  tensorBit N (fun i => pauli1 (P i))

/-- `N`-qubit Pauli commutation sign `χ_P(Q) = ∏_i χ_{P_i}(Q_i) ∈ {+1, -1}`. -/
def pauliSign {N : ℕ} (P Q : Fin N → Fin 4) : ℝ :=
  ∏ i : Fin N, pauliSign1 (P i) (Q i)

lemma pauliStr_isHermitian (N : ℕ) (P : Fin N → Fin 4) : (pauliStr N P).IsHermitian := by
  unfold pauliStr
  rw [Matrix.IsHermitian, tensorBit_conjTranspose]
  congr 1; funext i; exact (pauli1_isHermitian (P i)).eq

lemma pauliStr_mul_self (N : ℕ) (P : Fin N → Fin 4) :
    pauliStr N P * pauliStr N P = 1 := by
  unfold pauliStr
  rw [tensorBit_mul]
  have h1 : (fun i : Fin N => pauli1 (P i) * pauli1 (P i)) = fun _ => 1 := by
    funext i; exact pauli1_mul_self (P i)
  rw [h1, tensorBit_one]

lemma pauliStr_zero (N : ℕ) : pauliStr N 0 = 1 := by
  unfold pauliStr
  have h1 : (fun i : Fin N => pauli1 ((0 : Fin N → Fin 4) i)) = fun _ => 1 := by
    funext i; exact pauli1_zero
  rw [h1, tensorBit_one]

lemma opNormBoundGen_pauliStr (N : ℕ) (P : Fin N → Fin 4) :
    opNormBoundGen (pauliStr N P) 1 := by
  refine opNormBoundGen_unitary ?_
  rw [(pauliStr_isHermitian N P).eq, pauliStr_mul_self]

lemma pauliStr_single_X (N : ℕ) (i : Fin N) :
    pauliStr N (Function.update 0 i 1) = σX N i := by
  ext r c
  simp only [pauliStr, tensorBit, Matrix.of_apply, σX]
  by_cases hrc : r = bitFlip N i c
  · subst hrc
    rw [ite_eq_left rfl]
    have hprod : ∏ j : Fin N, pauli1 (Function.update (0 : Fin N → Fin 4) i 1 j)
        (bitOf (bitFlip N i c) j) (bitOf c j) =
        pauli1 1 (bitOf (bitFlip N i c) i) (bitOf c i) := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji
        have hjv : j.val ≠ i.val := fun h => hji (Fin.ext h)
        simp [Function.update_of_ne hji, pauli1_zero, bitOf, bitFlip_testBit, hjv]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hprod]
    unfold bitOf
    rw [bitFlip_testBit, ite_eq_left rfl]
    cases hc : c.val.testBit i.val <;> simp [pauli1]
  · rw [ite_eq_right hrc]
    have hex : ∃ j : Fin N, bitOf r j ≠ bitOf (bitFlip N i c) j := by
      by_contra hall
      push Not at hall
      exact hrc (bitOf_injective N (funext hall))
    obtain ⟨j, hj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self]
      unfold bitOf at hj ⊢
      rw [bitFlip_testBit, ite_eq_left rfl] at hj
      cases hr : r.val.testBit j.val <;> cases hc : c.val.testBit j.val <;>
        simp_all [pauli1]
    · have hjv : j.val ≠ i.val := fun h => hji (Fin.ext h)
      rw [Function.update_of_ne hji, Pi.zero_apply, pauli1_zero]
      unfold bitOf at hj ⊢
      rw [bitFlip_testBit, ite_eq_right hjv] at hj
      exact ite_eq_right hj

lemma pauliStr_single_Y (N : ℕ) (i : Fin N) :
    pauliStr N (Function.update 0 i 2) = σY N i := by
  ext r c
  simp only [pauliStr, tensorBit, Matrix.of_apply, σY]
  by_cases hrc : r = bitFlip N i c
  · subst hrc
    rw [ite_eq_left rfl]
    have hprod : ∏ j : Fin N, pauli1 (Function.update (0 : Fin N → Fin 4) i 2 j)
        (bitOf (bitFlip N i c) j) (bitOf c j) =
        pauli1 2 (bitOf (bitFlip N i c) i) (bitOf c i) := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji
        have hjv : j.val ≠ i.val := fun h => hji (Fin.ext h)
        simp [Function.update_of_ne hji, pauli1_zero, bitOf, bitFlip_testBit, hjv]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hprod]
    unfold bitOf
    rw [bitFlip_testBit, ite_eq_left rfl]
    cases hc : c.val.testBit i.val <;> simp [pauli1]
  · rw [ite_eq_right hrc]
    have hex : ∃ j : Fin N, bitOf r j ≠ bitOf (bitFlip N i c) j := by
      by_contra hall
      push Not at hall
      exact hrc (bitOf_injective N (funext hall))
    obtain ⟨j, hj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self]
      unfold bitOf at hj ⊢
      rw [bitFlip_testBit, ite_eq_left rfl] at hj
      cases hr : r.val.testBit j.val <;> cases hc : c.val.testBit j.val <;>
        simp_all [pauli1]
    · have hjv : j.val ≠ i.val := fun h => hji (Fin.ext h)
      rw [Function.update_of_ne hji, Pi.zero_apply, pauli1_zero]
      unfold bitOf at hj ⊢
      rw [bitFlip_testBit, ite_eq_right hjv] at hj
      exact ite_eq_right hj

lemma pauliStr_single_Z (N : ℕ) (i : Fin N) :
    pauliStr N (Function.update 0 i 3) = σZ N i := by
  ext r c
  simp only [pauliStr, tensorBit, Matrix.of_apply, σZ]
  by_cases hrc : r = c
  · subst hrc
    rw [ite_eq_left rfl]
    have hprod : ∏ j : Fin N, pauli1 (Function.update (0 : Fin N → Fin 4) i 3 j)
        (bitOf r j) (bitOf r j) =
        pauli1 3 (bitOf r i) (bitOf r i) := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji
        simp [Function.update_of_ne hji, pauli1_zero]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hprod]
    unfold bitOf
    cases hr : r.val.testBit i.val <;> simp [pauli1]
  · rw [ite_eq_right hrc]
    have hex : ∃ j : Fin N, bitOf r j ≠ bitOf c j := by
      by_contra hall
      push Not at hall
      exact hrc (bitOf_injective N (funext hall))
    obtain ⟨j, hj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self]
      unfold bitOf at hj ⊢
      cases hr : r.val.testBit j.val <;> cases hc : c.val.testBit j.val <;>
        simp_all [pauli1]
    · rw [Function.update_of_ne hji, Pi.zero_apply, pauli1_zero]
      exact ite_eq_right hj

lemma pauliStr_conj_eq_sign (N : ℕ) (P Q : Fin N → Fin 4) :
    pauliStr N Q * pauliStr N P * pauliStr N Q = (pauliSign P Q : ℂ) • pauliStr N P := by
  unfold pauliStr pauliSign
  rw [tensorBit_mul, tensorBit_mul]
  have hfn : (fun i : Fin N => pauli1 (Q i) * pauli1 (P i) * pauli1 (Q i)) =
      fun i : Fin N => (pauliSign1 (P i) (Q i) : ℂ) • pauli1 (P i) := by
    funext i; exact pauli1_conj_eq_sign (P i) (Q i)
  rw [hfn, tensorBit_smul, Complex.ofReal_prod]

lemma pauliSign_orthog {N : ℕ} (P P' : Fin N → Fin 4) :
    ∑ Q : Fin N → Fin 4, pauliSign P Q * pauliSign P' Q =
      if P = P' then (4 ^ N : ℝ) else 0 := by
  unfold pauliSign
  have h1 : ∑ Q : Fin N → Fin 4,
      (∏ i : Fin N, pauliSign1 (P i) (Q i)) * (∏ i : Fin N, pauliSign1 (P' i) (Q i)) =
      ∏ i : Fin N, ∑ q : Fin 4, pauliSign1 (P i) q * pauliSign1 (P' i) q := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Finset.prod_mul_distrib]
  rw [h1]
  simp_rw [pauliSign1_orthog]
  by_cases hPP' : P = P'
  · subst hPP'; simp
  · rw [ite_eq_right hPP']
    have hex : ∃ i : Fin N, P i ≠ P' i := by
      by_contra hall; push Not at hall; exact hPP' (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

lemma pauliStr_trace_orthog (N : ℕ) (P P' : Fin N → Fin 4) :
    (pauliStr N P * pauliStr N P').trace = if P = P' then (2 ^ N : ℂ) else 0 := by
  unfold pauliStr
  rw [tensorBit_mul, tensorBit_trace]
  simp_rw [pauli1_trace_orthog]
  by_cases hPP' : P = P'
  · subst hPP'; simp
  · rw [ite_eq_right hPP']
    have hex : ∃ i : Fin N, P i ≠ P' i := by
      by_contra hall; push Not at hall; exact hPP' (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

lemma pauliStr_completeness (N : ℕ) (r₁ c₁ r₂ c₂ : Fin (2 ^ N)) :
    ∑ P : Fin N → Fin 4, pauliStr N P r₁ c₁ * pauliStr N P c₂ r₂ =
      if r₁ = r₂ ∧ c₁ = c₂ then (2 ^ N : ℂ) else 0 := by
  unfold pauliStr tensorBit
  simp only [Matrix.of_apply]
  have h1 : ∑ P : Fin N → Fin 4,
      (∏ i : Fin N, pauli1 (P i) (bitOf r₁ i) (bitOf c₁ i)) *
      (∏ i : Fin N, pauli1 (P i) (bitOf c₂ i) (bitOf r₂ i)) =
      ∏ i : Fin N, ∑ p : Fin 4,
        pauli1 p (bitOf r₁ i) (bitOf c₁ i) * pauli1 p (bitOf c₂ i) (bitOf r₂ i) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.prod_mul_distrib]
  rw [h1]
  simp_rw [pauli1_completeness]
  by_cases h : r₁ = r₂ ∧ c₁ = c₂
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin N, ¬ (bitOf r₁ i = bitOf r₂ i ∧ bitOf c₁ i = bitOf c₂ i) := by
      by_contra hall
      push Not at hall
      exact h ⟨bitOf_injective N (funext fun i => (hall i).1),
               bitOf_injective N (funext fun i => (hall i).2)⟩
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Pauli block `T_P = 2^{-N} Tr_log((P ⊗ 1) A)` in the decomposition `A = ∑_P P ⊗ T_P`. -/
def pauliBlock {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ) (P : Fin N → Fin 4) : Matrix α α ℂ :=
  ((2 ^ N : ℂ)⁻¹) • partialTraceLeft ((pauliStr N P ⊗ₖ (1 : Matrix α α ℂ)) * A)

lemma pauliBlock_apply {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ) (P : Fin N → Fin 4) (a b : α) :
    pauliBlock A P a b =
      (2 ^ N : ℂ)⁻¹ * ∑ r : Fin (2 ^ N), ∑ c : Fin (2 ^ N),
        pauliStr N P r c * A (c, a) (r, b) := by
  simp only [pauliBlock, partialTraceLeft, ptraceL, Matrix.smul_apply, Matrix.of_apply,
    Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [mul_ite, ite_mul]

lemma pauliBlock_zero_eq {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ) :
    pauliBlock A 0 = ((2 ^ N : ℂ)⁻¹) • partialTraceLeft A := by
  unfold pauliBlock
  rw [pauliStr_zero, Matrix.one_kronecker_one, Matrix.one_mul]

lemma pauliBlock_decomp {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ) :
    A = ∑ P : Fin N → Fin 4, pauliStr N P ⊗ₖ pauliBlock A P := by
  ext ⟨r₁, a⟩ ⟨c₁, b⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, pauliBlock_apply]
  have hswap : ∑ P : Fin N → Fin 4,
      pauliStr N P r₁ c₁ * ((2 ^ N : ℂ)⁻¹ * ∑ r₂ : Fin (2 ^ N), ∑ c₂ : Fin (2 ^ N),
        pauliStr N P r₂ c₂ * A (c₂, a) (r₂, b)) =
      (2 ^ N : ℂ)⁻¹ * ∑ r₂ : Fin (2 ^ N), ∑ c₂ : Fin (2 ^ N),
        (∑ P : Fin N → Fin 4, pauliStr N P r₁ c₁ * pauliStr N P r₂ c₂) * A (c₂, a) (r₂, b) := by
    have hL : ∀ P : Fin N → Fin 4,
        pauliStr N P r₁ c₁ * ((2 ^ N : ℂ)⁻¹ * ∑ r₂ : Fin (2 ^ N), ∑ c₂ : Fin (2 ^ N),
          pauliStr N P r₂ c₂ * A (c₂, a) (r₂, b)) =
        (2 ^ N : ℂ)⁻¹ * ∑ r₂ : Fin (2 ^ N), ∑ c₂ : Fin (2 ^ N),
          pauliStr N P r₁ c₁ * pauliStr N P r₂ c₂ * A (c₂, a) (r₂, b) := fun P => by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c₂ _ => by ring
    simp_rw [hL, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    rw [Finset.sum_mul]
  rw [hswap]
  have hcomp : ∀ r₂ c₂ : Fin (2 ^ N),
      (∑ P : Fin N → Fin 4, pauliStr N P r₁ c₁ * pauliStr N P r₂ c₂) * A (c₂, a) (r₂, b) =
      if r₁ = c₂ ∧ c₁ = r₂ then (2 ^ N : ℂ) * A (c₂, a) (r₂, b) else 0 := fun r₂ c₂ => by
    rw [pauliStr_completeness N r₁ c₁ c₂ r₂]
    split_ifs <;> simp
  simp_rw [hcomp]
  rw [Finset.sum_eq_single c₁]
  · rw [Finset.sum_eq_single r₁]
    · simp only [and_self, ↓reduceIte]
      have h2ne : (2 ^ N : ℂ) ≠ 0 := pow_ne_zero N (by norm_num)
      rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
    · intro c₂ _ hc₂; simp [Ne.symm hc₂]
    · intro hm; exact absurd (Finset.mem_univ r₁) hm
  · intro r₂ _ hr₂
    exact Finset.sum_eq_zero fun c₂ _ => by simp [Ne.symm hr₂]
  · intro hm; exact absurd (Finset.mem_univ c₁) hm

lemma pauliBlock_isHermitian {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hA : A.IsHermitian) (P : Fin N → Fin 4) :
    (pauliBlock A P).IsHermitian := by
  ext a b
  rw [conjTranspose_apply, pauliBlock_apply, pauliBlock_apply]
  have h2star : star ((2 ^ N : ℂ)⁻¹) = (2 ^ N : ℂ)⁻¹ := by simp
  rw [star_mul', h2star, star_sum]
  congr 1
  simp_rw [star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  have hP : star (pauliStr N P c r) = pauliStr N P r c :=
    congr_fun (congr_fun (pauliStr_isHermitian N P).eq r) c
  have hA' : star (A (r, b) (c, a)) = A (c, a) (r, b) :=
    congr_fun (congr_fun hA.eq (c, a)) (r, b)
  rw [hP, hA', mul_comm]

private lemma trace_A_Q_A_Q_re {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hA : A.IsHermitian)
    (Q : Fin N → Fin 4) :
    ((A * (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ)) * A *
        (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ))).trace / (2 ^ N : ℂ)).re =
      ∑ P : Fin N → Fin 4, pauliSign P Q * hsNormSq (pauliBlock A P) := by
  have hQconj : (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ)) * A *
      (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ)) =
      ∑ P₂ : Fin N → Fin 4, ((pauliSign P₂ Q : ℂ) • pauliStr N P₂) ⊗ₖ pauliBlock A P₂ := by
    conv_lhs => arg 1; arg 2; rw [pauliBlock_decomp A]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P₂ _ => ?_
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      pauliStr_conj_eq_sign]
  have hprod : A * (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ)) * A *
      (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ)) =
      ∑ P₁ : Fin N → Fin 4, ∑ P₂ : Fin N → Fin 4,
        (pauliSign P₂ Q : ℂ) •
          ((pauliStr N P₁ * pauliStr N P₂) ⊗ₖ (pauliBlock A P₁ * pauliBlock A P₂)) := by
    have hassoc : A * (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ)) * A *
        (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ)) =
        A * ((pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ)) * A *
          (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ))) := by simp only [Matrix.mul_assoc]
    rw [hassoc, hQconj]
    conv_lhs => arg 1; rw [pauliBlock_decomp A]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun P₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P₂ _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_smul, Matrix.smul_kronecker]
  have htr : (A * (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ)) * A *
      (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ))).trace =
      (2 ^ N : ℂ) * ∑ P : Fin N → Fin 4,
        (pauliSign P Q : ℂ) * (pauliBlock A P * pauliBlock A P).trace := by
    rw [hprod, Matrix.trace_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P₁ _ => ?_
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_smul, smul_eq_mul, trace_kronecker, pauliStr_trace_orthog]
    rw [Finset.sum_eq_single P₁]
    · simp only [↓reduceIte]; ring
    · intro P₂ _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ P₁) hm
  have h2ne : (2 ^ N : ℂ) ≠ 0 := pow_ne_zero N (by norm_num)
  rw [htr, mul_div_cancel_left₀ _ h2ne, Complex.re_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Complex.re_ofReal_mul, hsNormSq_eq_trace_re, (pauliBlock_isHermitian hA P).eq]

/-- Parseval identity for the Pauli block decomposition of a Hermitian matrix. -/
theorem pauliBlock_parseval {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hA : A.IsHermitian) :
    ((A * A).trace).re / (2 ^ N : ℝ) = ∑ P : Fin N → Fin 4, hsNormSq (pauliBlock A P) := by
  have h := trace_A_Q_A_Q_re hA 0
  rw [pauliStr_zero, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_one] at h
  have hdiv : ((A * A).trace / (2 ^ N : ℂ)).re = ((A * A).trace).re / (2 ^ N : ℝ) := by
    have h2 : (2 ^ N : ℂ) = ((2 ^ N : ℝ) : ℂ) := by push_cast; rfl
    rw [h2, Complex.div_ofReal_re]
  rw [hdiv] at h
  rw [h]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hsign : pauliSign P 0 = 1 := by
    unfold pauliSign
    refine Finset.prod_eq_one fun i _ => by simp [pauliSign1]
  rw [hsign, one_mul]

/-- **Streamlined Section 6.2 Exact Identity (`pauliBlock_hsNormSq_eq_avg`)**:
    For any Hermitian matrix `A` on `Fin (2^N) × α` and every Pauli string `P`,
    `‖T_P‖_HS² = 4^{-N} ∑_Q χ_P(Q) Re(Tr(A (Q ⊗ 1) A (Q ⊗ 1)) / 2^N)`. -/
theorem pauliBlock_hsNormSq_eq_avg {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hA : A.IsHermitian)
    (P : Fin N → Fin 4) :
    hsNormSq (pauliBlock A P) =
      (4 ^ N : ℝ)⁻¹ * ∑ Q : Fin N → Fin 4,
        pauliSign P Q *
          ((A * (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ)) * A *
            (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ))).trace / (2 ^ N : ℂ)).re := by
  have hsum : ∑ Q : Fin N → Fin 4,
      pauliSign P Q *
        ((A * (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ)) * A *
          (pauliStr N Q ⊗ₖ (1 : Matrix α α ℂ))).trace / (2 ^ N : ℂ)).re =
      (4 ^ N : ℝ) * hsNormSq (pauliBlock A P) := by
    simp_rw [trace_A_Q_A_Q_re hA, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ P' : Fin N → Fin 4,
        ∑ Q : Fin N → Fin 4, pauliSign P Q * (pauliSign P' Q * hsNormSq (pauliBlock A P')) =
        (if P = P' then (4 ^ N : ℝ) else 0) * hsNormSq (pauliBlock A P') := fun P' => by
      have h1 : ∀ Q, pauliSign P Q * (pauliSign P' Q * hsNormSq (pauliBlock A P')) =
          (pauliSign P Q * pauliSign P' Q) * hsNormSq (pauliBlock A P') := fun _ => by ring
      simp_rw [h1]
      rw [← Finset.sum_mul, pauliSign_orthog]
    simp_rw [hinner]
    rw [Finset.sum_eq_single P]
    · simp
    · intro P' _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ P) hm
  rw [hsum]
  have h4ne : (4 ^ N : ℝ) ≠ 0 := pow_ne_zero N (by norm_num)
  rw [← mul_assoc, inv_mul_cancel₀ h4ne, one_mul]

/-! ### Termwise Square-Root Combinatorial Bound (Section 6.2) -/

lemma sqrt_sum_le_sum_sqrt {γ : Type*} (s : Finset γ) (f : γ → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) :
    Real.sqrt (∑ x ∈ s, f x) ≤ ∑ x ∈ s, Real.sqrt (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∑ x ∈ s, f x :=
      Finset.sum_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hadd : Real.sqrt (f a + ∑ x ∈ s, f x) ≤ Real.sqrt (f a) + Real.sqrt (∑ x ∈ s, f x) := by
      have hsq : f a + ∑ x ∈ s, f x ≤ (Real.sqrt (f a) + Real.sqrt (∑ x ∈ s, f x)) ^ 2 := by
        have h1 : Real.sqrt (f a) ^ 2 = f a := Real.sq_sqrt hfa
        have h2 : Real.sqrt (∑ x ∈ s, f x) ^ 2 = ∑ x ∈ s, f x := Real.sq_sqrt hfs
        nlinarith [Real.sqrt_nonneg (f a), Real.sqrt_nonneg (∑ x ∈ s, f x)]
      calc Real.sqrt (f a + ∑ x ∈ s, f x)
          ≤ Real.sqrt ((Real.sqrt (f a) + Real.sqrt (∑ x ∈ s, f x)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (f a) + Real.sqrt (∑ x ∈ s, f x) :=
            Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    exact le_trans hadd (add_le_add_right (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)) _)

private lemma sum_pow_card_eq_one_add_pow {E : Type*} [Fintype E] [DecidableEq E] (x : ℝ) :
    ∑ S : Finset E, x ^ S.card = (1 + x) ^ Fintype.card E := by
  have h1 : (1 + x) ^ Fintype.card E = ∏ _e : E, (x + 1) := by simp [add_comm]
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Finset.prod_const_one, mul_one, Finset.prod_const]

private lemma sqrt_pow_nonneg {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, Real.sqrt (x ^ n) = Real.sqrt x ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx n), sqrt_pow_nonneg hx n]

private lemma sqrt_one_add_mul_bound {ε₀ : ℝ} (hε0 : 0 ≤ ε₀) (hε1 : ε₀ ≤ 1) :
    Real.sqrt (1 + ε₀) * (1 + 3 * Real.sqrt ε₀) ≤ 1 + 5 * Real.sqrt ε₀ := by
  set t := Real.sqrt ε₀
  have ht0 : 0 ≤ t := Real.sqrt_nonneg ε₀
  have ht1 : t ≤ 1 := by
    calc t = Real.sqrt ε₀ := rfl
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
      _ = 1 := Real.sqrt_one
  have hsq : (Real.sqrt (1 + ε₀) * (1 + 3 * t)) ^ 2 ≤ (1 + 5 * t) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    have ht_sq : t ^ 2 = ε₀ := Real.sq_sqrt hε0
    rw [← ht_sq]
    nlinarith [sq_nonneg t, sq_nonneg (t - 1), mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  nlinarith [Real.sqrt_nonneg (1 + ε₀), mul_nonneg (Real.sqrt_nonneg (1 + ε₀)) (by linarith : 0 ≤ 1 + 3 * t)]

/-- **Termwise Square-Root Combinatorial Bound (Section 6.2, explicit constants)**:
    If `hsNormSq (pauliBlock A P) ≤ ∑_{S ⊆ E} a P S` where each edge touches at most `2` vertices
    and `|a P S| ≤ (1 + ε₀)^{N - |V(S)|} · ε₀^{|{i ∉ V(S) : P i ≠ 0}|} · (C₁ δ₀)^{|S|}`, then
    `∑_{P ≠ 0} ‖T_P‖_HS ≤ (1 + 5 √ε₀)^N · (1 + 16 √(C₁ δ₀))^{|E|} - 1`. -/
theorem sum_ne_zero_sqrt_expansion_le {N : ℕ} {α E : Type*}
    [Fintype α] [DecidableEq α] [Fintype E] [DecidableEq E]
    (A : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ)
    (V : E → Finset (Fin N)) (hV : ∀ e : E, (V e).card ≤ 2)
    (a : (Fin N → Fin 4) → Finset E → ℝ)
    {ε₀ C₁ δ₀ : ℝ} (hε0 : 0 ≤ ε₀) (hε1 : ε₀ ≤ 1) (hC₁ : 0 ≤ C₁) (hδ₀ : 0 ≤ δ₀)
    (hexp : ∀ P : Fin N → Fin 4, hsNormSq (pauliBlock A P) ≤ ∑ S : Finset E, a P S)
    (hbound : ∀ (P : Fin N → Fin 4) (S : Finset E),
      let VS := S.biUnion V
      |a P S| ≤ (1 + ε₀) ^ (N - VS.card) *
        ε₀ ^ ((Finset.univ \ VS).filter (fun i => P i ≠ 0)).card *
        (C₁ * δ₀) ^ S.card) :
    ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, hsNorm (pauliBlock A P) ≤
      (1 + 5 * Real.sqrt ε₀) ^ N * (1 + 16 * Real.sqrt (C₁ * δ₀)) ^ Fintype.card E - 1 := by
  let term : (Fin N → Fin 4) → Finset E → ℝ := fun P S =>
    let VS := S.biUnion V
    Real.sqrt ((1 + ε₀) ^ (N - VS.card) *
      ε₀ ^ ((Finset.univ \ VS).filter (fun i => P i ≠ 0)).card *
      (C₁ * δ₀) ^ S.card)
  have hP_le : ∀ P : Fin N → Fin 4,
      hsNorm (pauliBlock A P) ≤ ∑ S : Finset E, term P S := fun P => by
    unfold hsNorm
    have h1 : hsNormSq (pauliBlock A P) ≤ ∑ S : Finset E, |a P S| :=
      le_trans (hexp P) (Finset.sum_le_sum fun S _ => le_abs_self _)
    calc Real.sqrt (hsNormSq (pauliBlock A P))
        ≤ Real.sqrt (∑ S : Finset E, |a P S|) := Real.sqrt_le_sqrt h1
      _ ≤ ∑ S : Finset E, Real.sqrt |a P S| :=
          sqrt_sum_le_sum_sqrt Finset.univ (fun S => |a P S|) (fun _ _ => abs_nonneg _)
      _ ≤ ∑ S : Finset E, term P S :=
          Finset.sum_le_sum fun S _ => Real.sqrt_le_sqrt (hbound P S)
  have hsum_ne : ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, hsNorm (pauliBlock A P) ≤
      (∑ P : Fin N → Fin 4, ∑ S : Finset E, term P S) - 1 := by
    have hsub := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N → Fin 4)).erase 0)
      fun P _ => hP_le P
    have hsplit : ∑ P : Fin N → Fin 4, ∑ S : Finset E, term P S =
        (∑ S : Finset E, term 0 S) +
        ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, ∑ S : Finset E, term P S :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N → Fin 4))).symm
    have hterm0 : 1 ≤ ∑ S : Finset E, term 0 S := by
      have hsingle : term 0 ∅ ≤ ∑ S : Finset E, term 0 S :=
        Finset.single_le_sum (fun S _ => Real.sqrt_nonneg _) (Finset.mem_univ ∅)
      have h00 : 1 ≤ term 0 ∅ := by
        dsimp only [term]
        simp only [Finset.biUnion_empty, Finset.card_empty, Nat.sub_zero, Pi.zero_apply, ne_eq,
          not_true_eq_false, Finset.filter_false, pow_zero, mul_one]
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt ((1 + ε₀) ^ N) := Real.sqrt_le_sqrt (one_le_pow₀ (by linarith))
      exact le_trans h00 hsingle
    linarith
  -- Swap sums and evaluate `∑ P, term P S` for each `S` via `Fintype.prod_sum`.
  have hS_bound : ∀ S : Finset E,
      ∑ P : Fin N → Fin 4, term P S ≤
        (1 + 5 * Real.sqrt ε₀) ^ N * (16 * Real.sqrt (C₁ * δ₀)) ^ S.card := by
    intro S
    set VS := S.biUnion V
    have hVS_card : VS.card ≤ 2 * S.card := by
      calc VS.card ≤ ∑ e ∈ S, (V e).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ S, 2 := Finset.sum_le_sum fun e _ => hV e
        _ = 2 * S.card := by simp [mul_comm]
    have hfactor : ∀ P : Fin N → Fin 4,
        term P S = Real.sqrt (C₁ * δ₀) ^ S.card *
          ∏ i : Fin N, if i ∈ VS then (1 : ℝ)
            else Real.sqrt (1 + ε₀) * (if P i ≠ 0 then Real.sqrt ε₀ else 1) := by
      intro P
      dsimp only [term]
      have hnn1 : 0 ≤ (1 + ε₀) ^ (N - VS.card) := pow_nonneg (by linarith) _
      have hnn2 : 0 ≤ ε₀ ^ ((Finset.univ \ VS).filter (fun i => P i ≠ 0)).card := pow_nonneg hε0 _
      have hnn3 : 0 ≤ C₁ * δ₀ := mul_nonneg hC₁ hδ₀
      rw [Real.sqrt_mul (mul_nonneg hnn1 hnn2), Real.sqrt_mul hnn1,
        sqrt_pow_nonneg (by linarith), sqrt_pow_nonneg hε0, sqrt_pow_nonneg hnn3,
        mul_comm _ (Real.sqrt (C₁ * δ₀) ^ S.card)]
      congr 1
      have hU_card : (Finset.univ \ VS).card = N - VS.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => i ∈ VS)]
      have hleft : ∏ i ∈ Finset.univ.filter (fun i : Fin N => i ∈ VS),
          (if i ∈ VS then (1 : ℝ) else Real.sqrt (1 + ε₀) * (if P i ≠ 0 then Real.sqrt ε₀ else 1)) = 1 :=
        Finset.prod_eq_one fun i hi => by rw [ite_eq_left (Finset.mem_filter.mp hi).2]
      rw [hleft, one_mul]
      have hflt_eq : Finset.univ.filter (fun i : Fin N => ¬ i ∈ VS) = Finset.univ \ VS := by
        ext i; simp
      rw [hflt_eq]
      have hright : ∏ i ∈ Finset.univ \ VS,
          (if i ∈ VS then (1 : ℝ) else Real.sqrt (1 + ε₀) * (if P i ≠ 0 then Real.sqrt ε₀ else 1)) =
          ∏ i ∈ Finset.univ \ VS, (Real.sqrt (1 + ε₀) * (if P i ≠ 0 then Real.sqrt ε₀ else 1)) :=
        Finset.prod_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_sdiff.mp hi).2]
      rw [hright, Finset.prod_mul_distrib, Finset.prod_const, hU_card]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    simp_rw [hfactor, ← Finset.mul_sum]
    have hprod_sum : ∑ P : Fin N → Fin 4,
        ∏ i : Fin N, (if i ∈ VS then (1 : ℝ)
          else Real.sqrt (1 + ε₀) * (if P i ≠ 0 then Real.sqrt ε₀ else 1)) =
        ∏ i : Fin N, ∑ p : Fin 4,
          (if i ∈ VS then (1 : ℝ)
            else Real.sqrt (1 + ε₀) * (if p ≠ 0 then Real.sqrt ε₀ else 1)) :=
      (Fintype.prod_sum (fun i p => if i ∈ VS then (1 : ℝ)
        else Real.sqrt (1 + ε₀) * (if p ≠ 0 then Real.sqrt ε₀ else 1))).symm
    rw [hprod_sum]
    have hsite : ∀ i : Fin N,
        (∑ p : Fin 4, if i ∈ VS then (1 : ℝ)
          else Real.sqrt (1 + ε₀) * (if p ≠ 0 then Real.sqrt ε₀ else 1)) =
        if i ∈ VS then (4 : ℝ) else Real.sqrt (1 + ε₀) * (1 + 3 * Real.sqrt ε₀) := fun i => by
      by_cases hi : i ∈ VS
      · simp [hi]
      · simp only [hi, ↓reduceIte, Fin.sum_univ_four]
        norm_num; ring
    simp_rw [hsite]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hc1 : (Finset.univ.filter fun i : Fin N => i ∈ VS).card = VS.card := by
      congr 1; ext i; simp
    have hc2 : (Finset.univ.filter fun i : Fin N => i ∉ VS).card = N - VS.card := by
      have heq : Finset.univ.filter (fun i : Fin N => i ∉ VS) = Finset.univ \ VS := by ext i; simp
      rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [hc1, hc2]
    have h4pow : (4 : ℝ) ^ VS.card ≤ 16 ^ S.card := by
      calc (4 : ℝ) ^ VS.card ≤ (4 : ℝ) ^ (2 * S.card) :=
            pow_le_pow_right₀ (by norm_num) hVS_card
        _ = (4 ^ 2 : ℝ) ^ S.card := pow_mul 4 2 S.card
        _ = 16 ^ S.card := by norm_num
    have hsite_le : (Real.sqrt (1 + ε₀) * (1 + 3 * Real.sqrt ε₀)) ^ (N - VS.card) ≤
        (1 + 5 * Real.sqrt ε₀) ^ N := by
      have h1 : Real.sqrt (1 + ε₀) * (1 + 3 * Real.sqrt ε₀) ≤ 1 + 5 * Real.sqrt ε₀ :=
        sqrt_one_add_mul_bound hε0 hε1
      have h0 : 0 ≤ Real.sqrt (1 + ε₀) * (1 + 3 * Real.sqrt ε₀) :=
        mul_nonneg (Real.sqrt_nonneg _) (by positivity)
      calc (Real.sqrt (1 + ε₀) * (1 + 3 * Real.sqrt ε₀)) ^ (N - VS.card)
          ≤ (1 + 5 * Real.sqrt ε₀) ^ (N - VS.card) := pow_le_pow_left₀ h0 h1 _
        _ ≤ (1 + 5 * Real.sqrt ε₀) ^ N :=
            pow_le_pow_right₀ (by linarith [Real.sqrt_nonneg ε₀]) (Nat.sub_le N VS.card)
    have hprod_le : (4 : ℝ) ^ VS.card *
        (Real.sqrt (1 + ε₀) * (1 + 3 * Real.sqrt ε₀)) ^ (N - VS.card) ≤
        16 ^ S.card * (1 + 5 * Real.sqrt ε₀) ^ N :=
      mul_le_mul h4pow hsite_le
        (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) _) (by positivity)
    calc Real.sqrt (C₁ * δ₀) ^ S.card *
          ((4 : ℝ) ^ VS.card * (Real.sqrt (1 + ε₀) * (1 + 3 * Real.sqrt ε₀)) ^ (N - VS.card))
        ≤ Real.sqrt (C₁ * δ₀) ^ S.card * (16 ^ S.card * (1 + 5 * Real.sqrt ε₀) ^ N) :=
          mul_le_mul_of_nonneg_left hprod_le (pow_nonneg (Real.sqrt_nonneg _) _)
      _ = (1 + 5 * Real.sqrt ε₀) ^ N * (16 * Real.sqrt (C₁ * δ₀)) ^ S.card := by
          rw [mul_pow]; ring
  calc ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, hsNorm (pauliBlock A P)
      ≤ (∑ P : Fin N → Fin 4, ∑ S : Finset E, term P S) - 1 := hsum_ne
    _ = (∑ S : Finset E, ∑ P : Fin N → Fin 4, term P S) - 1 := by rw [Finset.sum_comm]
    _ ≤ (∑ S : Finset E, (1 + 5 * Real.sqrt ε₀) ^ N * (16 * Real.sqrt (C₁ * δ₀)) ^ S.card) - 1 :=
        sub_le_sub_right (Finset.sum_le_sum fun S _ => hS_bound S) 1
    _ = (1 + 5 * Real.sqrt ε₀) ^ N * (1 + 16 * Real.sqrt (C₁ * δ₀)) ^ Fintype.card E - 1 := by
        rw [← Finset.mul_sum, sum_pow_card_eq_one_add_pow]

/-- Single-constant form of `sum_ne_zero_sqrt_expansion_le` with `C₂ = max 5 (16 √C₁)`. -/
theorem sum_ne_zero_sqrt_expansion_le_const {N : ℕ} {α E : Type*}
    [Fintype α] [DecidableEq α] [Fintype E] [DecidableEq E]
    (A : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ)
    (V : E → Finset (Fin N)) (hV : ∀ e : E, (V e).card ≤ 2)
    (a : (Fin N → Fin 4) → Finset E → ℝ)
    {ε₀ C₁ δ₀ : ℝ} (hε0 : 0 ≤ ε₀) (hε1 : ε₀ ≤ 1) (hC₁ : 0 ≤ C₁) (hδ₀ : 0 ≤ δ₀)
    (hexp : ∀ P : Fin N → Fin 4, hsNormSq (pauliBlock A P) ≤ ∑ S : Finset E, a P S)
    (hbound : ∀ (P : Fin N → Fin 4) (S : Finset E),
      let VS := S.biUnion V
      |a P S| ≤ (1 + ε₀) ^ (N - VS.card) *
        ε₀ ^ ((Finset.univ \ VS).filter (fun i => P i ≠ 0)).card *
        (C₁ * δ₀) ^ S.card) :
    let C₂ := max 5 (16 * Real.sqrt C₁)
    ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, hsNorm (pauliBlock A P) ≤
      (1 + C₂ * Real.sqrt ε₀) ^ N * (1 + C₂ * Real.sqrt δ₀) ^ Fintype.card E - 1 := by
  intro C₂
  have hbase := sum_ne_zero_sqrt_expansion_le A V hV a hε0 hε1 hC₁ hδ₀ hexp hbound
  have h1 : 1 + 5 * Real.sqrt ε₀ ≤ 1 + C₂ * Real.sqrt ε₀ := by
    have : 5 ≤ C₂ := le_max_left _ _
    nlinarith [Real.sqrt_nonneg ε₀]
  have h2 : 1 + 16 * Real.sqrt (C₁ * δ₀) ≤ 1 + C₂ * Real.sqrt δ₀ := by
    rw [Real.sqrt_mul hC₁]
    have : 16 * Real.sqrt C₁ ≤ C₂ := le_max_right _ _
    nlinarith [Real.sqrt_nonneg δ₀]
  refine le_trans hbase (sub_le_sub_right ?_ 1)
  exact mul_le_mul
    (pow_le_pow_left₀ (by positivity) h1 N)
    (pow_le_pow_left₀ (by positivity) h2 (Fintype.card E))
    (by positivity) (by positivity)

/-! ### Rank-One Ancilla Approximation & Spectral Gap Corollary (Section 6.2) -/

lemma opNormBoundGen_sub_id_kron_pauliBlock0 {N : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    (A : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ) {η₁ : ℝ}
    (h1 : ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, hsNorm (pauliBlock A P) ≤ η₁) :
    opNormBoundGen (A - (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ pauliBlock A 0) η₁ := by
  have hdiff : A - (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ pauliBlock A 0 =
      ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, pauliStr N P ⊗ₖ pauliBlock A P := by
    conv_lhs => arg 1; rw [pauliBlock_decomp A]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N → Fin 4)), pauliStr_zero]
    abel
  rw [hdiff]
  refine opNormBoundGen_mono (opNormBoundGen_sum _ _ (fun P => hsNorm (pauliBlock A P)) fun P _ => ?_) h1
  simpa only [one_mul] using
    opNormBoundGen_kron (opNormBoundGen_pauliStr N P) (opNormBoundGen_of_hsNorm (pauliBlock A P))

lemma pauliBlock0_psd {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ}
    (hA_psd : ∀ v : Fin (2 ^ N) × α → ℂ, 0 ≤ rayleighG A v)
    (w : α → ℂ) :
    0 ≤ rayleighG (pauliBlock A 0) w := by
  rw [pauliBlock_zero_eq]
  have h2 : ((2 ^ N : ℂ)⁻¹) = (((2 ^ N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h2, rayleighG_real_smul, rayleighG_partialTraceLeft]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => hA_psd _)

private lemma sum_sq_le_sq_sum {γ : Type*} (s : Finset γ) (f : γ → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∑ x ∈ s, f x ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have ih' := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    nlinarith

lemma pauliBlock0_trace_sq_ge {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hA : A.IsHermitian)
    {η₁ η₃ : ℝ}
    (h1 : ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, hsNorm (pauliBlock A P) ≤ η₁)
    (h3 : |((A * A).trace).re / (2 ^ N : ℝ) - 1| ≤ η₃) :
    1 - η₃ - η₁ ^ 2 ≤ ((pauliBlock A 0 * pauliBlock A 0).trace).re := by
  have hparse := pauliBlock_parseval hA
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N → Fin 4))] at hparse
  have hhs0 : hsNormSq (pauliBlock A 0) = ((pauliBlock A 0 * pauliBlock A 0).trace).re := by
    rw [hsNormSq_eq_trace_re, (pauliBlock_isHermitian hA 0).eq]
  have htail : ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, hsNormSq (pauliBlock A P) ≤
      η₁ ^ 2 := by
    have hsq : ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, hsNormSq (pauliBlock A P) =
        ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, hsNorm (pauliBlock A P) ^ 2 :=
      Finset.sum_congr rfl fun P _ => (hsNorm_sq _).symm
    rw [hsq]
    have hnn : 0 ≤ ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, hsNorm (pauliBlock A P) :=
      Finset.sum_nonneg fun _ _ => hsNorm_nonneg _
    calc ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, hsNorm (pauliBlock A P) ^ 2
        ≤ (∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, hsNorm (pauliBlock A P)) ^ 2 :=
          sum_sq_le_sq_sum _ _ fun _ _ => hsNorm_nonneg _
      _ ≤ η₁ ^ 2 := pow_le_pow_left₀ hnn h1 2
  have h3lo : 1 - η₃ ≤ ((A * A).trace).re / (2 ^ N : ℝ) := by linarith [(abs_le.mp h3).1]
  linarith

/-- **Rank-One Ancilla Approximation (Section 6.2, Eq. `eq:product-log`)**:
    For Hermitian PSD `A` on `Fin (2^N) × α` with small off-identity Pauli blocks (`≤ η₁`),
    trace `pauliBlock A 0` within `η₂ < 1` of `1`, and `Tr(A²)/2^N` within `η₃` of `1`,
    there exists a unit ancilla state `ω : α → ℂ` (leading eigenvector of `pauliBlock A 0`)
    such that `opNormBoundGen (pauliBlock A 0 - ketBra ω ω) (η₁^2 + 2 * η₂ + η₃)` and
    `opNormBoundGen (A - (1 ⊗ₖ ketBra ω ω)) (η₁ + 2 * (η₁^2 + 2 * η₂ + η₃))`. -/
theorem hermitian_approx_id_tensor_rankOne {N : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α]
    {A : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ}
    (hA : A.IsHermitian)
    (hA_psd : ∀ v : Fin (2 ^ N) × α → ℂ, 0 ≤ rayleighG A v)
    {η₁ η₂ η₃ : ℝ} (hη₂ : 0 ≤ η₂) (hη₂_lt : η₂ < 1) (hη₃ : 0 ≤ η₃)
    (h1 : ∑ P ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0, hsNorm (pauliBlock A P) ≤ η₁)
    (h2 : |((pauliBlock A 0).trace).re - 1| ≤ η₂)
    (h3 : |((A * A).trace).re / (2 ^ N : ℝ) - 1| ≤ η₃) :
    ∃ ω : α → ℂ, normSqG ω = 1 ∧
      opNormBoundGen (pauliBlock A 0 - ketBra ω ω) (η₁ ^ 2 + 2 * η₂ + η₃) ∧
      opNormBoundGen (A - (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ ketBra ω ω)
        (η₁ + (η₁ ^ 2 + 2 * η₂ + η₃)) ∧
      opNormBoundGen (A - (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ ketBra ω ω)
        (η₁ + 2 * (η₁ ^ 2 + 2 * η₂ + η₃)) := by
  set TI := pauliBlock A 0
  have hTI_herm : TI.IsHermitian := pauliBlock_isHermitian hA 0
  have hTI_psd : ∀ w : α → ℂ, 0 ≤ rayleighG TI w := pauliBlock0_psd hA_psd
  have hlam_nn : ∀ i : α, 0 ≤ hTI_herm.eigenvalues i :=
    herm_eigenvalues_nonneg_of_rayleigh_nonneg hTI_herm hTI_psd
  have htr_TI : ∑ i : α, hTI_herm.eigenvalues i = (TI.trace).re := by
    have h := hermFunGen_trace_re hTI_herm id
    rw [hermFunGen_id] at h
    exact h.symm
  have htr_TI2 : ∑ i : α, (hTI_herm.eigenvalues i) ^ 2 = ((TI * TI).trace).re := by
    have h := hsNormSq_hermFunGen hTI_herm id
    rw [hermFunGen_id, hsNormSq_eq_trace_re, hTI_herm.eq] at h
    exact h.symm
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ hTI_herm.eigenvalues Finset.univ_nonempty
  set lamMax := hTI_herm.eigenvalues i₀
  have htr_pos : 0 < ∑ i : α, hTI_herm.eigenvalues i := by
    rw [htr_TI]; linarith [(abs_le.mp h2).1]
  have htr_le : ∑ i : α, hTI_herm.eigenvalues i ≤ 1 + η₂ := by
    rw [htr_TI]; linarith [(abs_le.mp h2).2]
  have hsq_ge : 1 - η₃ - η₁ ^ 2 ≤ ∑ i : α, (hTI_herm.eigenvalues i) ^ 2 := by
    rw [htr_TI2]; exact pauliBlock0_trace_sq_ge hA h1 h3
  have hsq_le : ∑ i : α, (hTI_herm.eigenvalues i) ^ 2 ≤ lamMax * ∑ i : α, hTI_herm.eigenvalues i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hi₀_max i (Finset.mem_univ i)) (hlam_nn i)
  have hlamMax_ge : 1 - (η₁ ^ 2 + η₂ + η₃) ≤ lamMax := by
    have h1_pos : 0 < 1 + η₂ := by linarith
    have hmul : 1 - η₃ - η₁ ^ 2 ≤ lamMax * (1 + η₂) := by
      have hlamMax_nn : 0 ≤ lamMax := hlam_nn i₀
      calc 1 - η₃ - η₁ ^ 2 ≤ ∑ i : α, (hTI_herm.eigenvalues i) ^ 2 := hsq_ge
        _ ≤ lamMax * ∑ i : α, hTI_herm.eigenvalues i := hsq_le
        _ ≤ lamMax * (1 + η₂) := mul_le_mul_of_nonneg_left htr_le hlamMax_nn
    have hdiv : (1 - η₃ - η₁ ^ 2) / (1 + η₂) ≤ lamMax := (div_le_iff₀ h1_pos).mpr hmul
    have hgap : 1 - (η₁ ^ 2 + η₂ + η₃) ≤ (1 - η₃ - η₁ ^ 2) / (1 + η₂) := by
      rw [le_div_iff₀ h1_pos]
      have hnn : 0 ≤ η₁ ^ 2 + η₂ + η₃ := by positivity
      nlinarith
    exact le_trans hgap hdiv
  have hlamMax_le : lamMax ≤ 1 + η₂ := by
    calc lamMax ≤ ∑ i : α, hTI_herm.eigenvalues i :=
          Finset.single_le_sum (fun i _ => hlam_nn i) (Finset.mem_univ i₀)
      _ ≤ 1 + η₂ := htr_le
  set err := η₁ ^ 2 + 2 * η₂ + η₃
  have herr_nn : 0 ≤ err := by positivity
  have heig_bound : ∀ i : α, |hTI_herm.eigenvalues i - if i = i₀ then 1 else 0| ≤ err := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      rw [ite_eq_left rfl, abs_le]
      have hsq1 : 0 ≤ η₁ ^ 2 := sq_nonneg η₁
      constructor <;> dsimp only [err] <;> linarith
    · rw [ite_eq_right hi, sub_zero, abs_of_nonneg (hlam_nn i)]
      have hsum_erase : hTI_herm.eigenvalues i ≤
          ∑ j ∈ Finset.univ.erase i₀, hTI_herm.eigenvalues j :=
        Finset.single_le_sum (fun j _ => hlam_nn j) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      have hsplit : lamMax + ∑ j ∈ Finset.univ.erase i₀, hTI_herm.eigenvalues j =
          ∑ j : α, hTI_herm.eigenvalues j :=
        Finset.add_sum_erase _ _ (Finset.mem_univ i₀)
      dsimp only [err]; linarith
  set U : Matrix α α ℂ := (hTI_herm.eigenvectorUnitary : Matrix α α ℂ)
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hTI_herm.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hTI_herm.eigenvectorUnitary
  let ω : α → ℂ := fun r => U r i₀
  have hω : normSqG ω = 1 := by
    have hdot := congr_fun (congr_fun hU2 i₀) i₀
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at hdot
    rw [← normSqG_eq_dotProduct_re]
    change (∑ r : α, star (U r i₀) * U r i₀).re = 1
    rw [hdot, Complex.one_re]
  have hkb_eq : ketBra ω ω =
      U * Matrix.diagonal (fun i : α => if i = i₀ then (1 : ℂ) else 0) * Uᴴ := by
    ext r c
    simp only [ketBra, outer, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      conjTranspose_apply, ω]
    have hinner : ∀ k : α, (∑ x : α, U r x * if x = k then (if x = i₀ then (1 : ℂ) else 0) else 0) =
        if k = i₀ then U r i₀ else 0 := fun k => by
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
        by_cases hk : k = i₀
        · subst hk; simp
        · simp [hk]
      · intro x _ hx; simp [hx]
      · intro hm; exact absurd (Finset.mem_univ k) hm
    simp_rw [hinner]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ i₀) hm
  have hTI_sub : opNormBoundGen (TI - ketBra ω ω) err := by
    have hdiff : TI - ketBra ω ω =
        U * Matrix.diagonal (fun i : α => ((hTI_herm.eigenvalues i - if i = i₀ then 1 else 0 : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => arg 1; rw [herm_spectral_decomp hTI_herm]
      rw [hkb_eq, ← sub_mul, ← mul_sub]
      congr 2; ext i j
      simp only [Matrix.sub_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    refine ⟨herr_nn, fun v => ?_⟩
    rw [hdiff]
    let w : α → ℂ := Uᴴ *ᵥ v
    have hU' : Uᴴᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hU1
    have hnw : normSqG w = normSqG v := normSq_unitary_mulVec hU' v
    have hact : (U * Matrix.diagonal (fun i : α => ((hTI_herm.eigenvalues i - if i = i₀ then 1 else 0 : ℝ) : ℂ)) * Uᴴ) *ᵥ v =
        U *ᵥ (Matrix.diagonal (fun i : α => ((hTI_herm.eigenvalues i - if i = i₀ then 1 else 0 : ℝ) : ℂ)) *ᵥ w) := by
      simp only [w, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [hact, normSq_unitary_mulVec hU2, ← hnw]
    unfold normSqG
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.mulVec_diagonal, map_mul, Complex.normSq_ofReal]
    have hsq : (hTI_herm.eigenvalues i - if i = i₀ then 1 else 0) *
        (hTI_herm.eigenvalues i - if i = i₀ then 1 else 0) ≤ err ^ 2 := by
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (heig_bound i) 2
    exact mul_le_mul_of_nonneg_right hsq (Complex.normSq_nonneg _)
  have hA_sub : opNormBoundGen (A - (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ ketBra ω ω)
      (η₁ + err) := by
    have hsplit : A - (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ ketBra ω ω =
        (A - (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ TI) +
        (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ (TI - ketBra ω ω) := by
      ext ⟨r₁, a⟩ ⟨r₂, b⟩
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
      ring
    rw [hsplit]
    exact opNormBoundGen_add
      (opNormBoundGen_sub_id_kron_pauliBlock0 A h1)
      (opNormBoundGen_one_kron hTI_sub)
  refine ⟨ω, hω, hTI_sub, hA_sub, opNormBoundGen_mono hA_sub (by linarith)⟩

/-- **Spectral Gap Corollary (`low_energy_spectrum_of_filter_approx`, Section 6.2)**:
    If `A = hermExp hH t = e^{-t H}` (`t > 0`) satisfies `opNormBoundGen (A - (1 ⊗ₖ |ω⟩⟨ω|)) δ`
    with `δ < 1/2`, then `H` has EXACTLY `2^N` eigenvalues in `[-(log(1 + δ))/t, -(log(1 - δ))/t]`,
    all remaining eigenvalues are `≥ -(log δ)/t`, and the spectral gap between the two groups is
    at least `(log ((1 - δ) / δ)) / t`. -/
theorem low_energy_spectrum_of_filter_approx {N : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α]
    {H : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH : H.IsHermitian)
    {t δ : ℝ} (ht : 0 < t) (hδ : δ < 1 / 2)
    {ω : α → ℂ} (hω : normSqG ω = 1)
    (happrox : opNormBoundGen
      (hermExp hH t - (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ ketBra ω ω) δ) :
    let S_low := Finset.univ.filter fun i : Fin (2 ^ N) × α =>
      hH.eigenvalues i ≤ -(Real.log (1 - δ)) / t
    S_low.card = 2 ^ N ∧
    (∀ i ∈ S_low, -(Real.log (1 + δ)) / t ≤ hH.eigenvalues i ∧
      hH.eigenvalues i ≤ -(Real.log (1 - δ)) / t) ∧
    (∀ i ∉ S_low, Real.exp (-t * hH.eigenvalues i) ≤ δ ∧ -(Real.log δ) / t ≤ hH.eigenvalues i) ∧
    (∀ i ∈ S_low, ∀ j ∉ S_low,
      Real.log ((1 - δ) / δ) / t ≤ hH.eigenvalues j - hH.eigenvalues i) := by
  intro S_low
  set A := hermExp hH t
  set P : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ :=
    (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ ketBra ω ω
  set U : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ :=
    (hH.eigenvectorUnitary : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ)
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hδ_nn : 0 ≤ δ := happrox.1
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have h1pδ_pos : 0 < 1 + δ := by linarith
  have hray_A : ∀ v : Fin (2 ^ N) × α → ℂ,
      rayleighG A v = ∑ i : Fin (2 ^ N) × α,
        Real.exp (-t * hH.eigenvalues i) * Complex.normSq ((Uᴴ *ᵥ v) i) ∧
      normSqG v = ∑ i : Fin (2 ^ N) × α, Complex.normSq ((Uᴴ *ᵥ v) i) := by
    intro v
    set w := Uᴴ *ᵥ v
    have hU' : Uᴴᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hU1
    have hnw : normSqG w = normSqG v := normSq_unitary_mulVec hU' v
    refine ⟨?_, hnw.symm⟩
    unfold rayleighG A hermExp hermFunGen
    have hact : (U * Matrix.diagonal (fun i => ((Real.exp (-t * hH.eigenvalues i) : ℝ) : ℂ)) * Uᴴ) *ᵥ v =
        Uᴴᴴ *ᵥ (Matrix.diagonal (fun i => ((Real.exp (-t * hH.eigenvalues i) : ℝ) : ℂ)) *ᵥ w) := by
      rw [conjTranspose_conjTranspose]; simp only [w, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    have hdot : star v ⬝ᵥ (Uᴴᴴ *ᵥ (Matrix.diagonal (fun i => ((Real.exp (-t * hH.eigenvalues i) : ℝ) : ℂ)) *ᵥ w)) =
        star w ⬝ᵥ (Matrix.diagonal (fun i => ((Real.exp (-t * hH.eigenvalues i) : ℝ) : ℂ)) *ᵥ w) := by
      rw [dotProduct_mulVec, ← star_mulVec]
    rw [hact, hdot]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hray_P : ∀ v : Fin (2 ^ N) × α → ℂ,
      rayleighG P v = ∑ r : Fin (2 ^ N), Complex.normSq (star ω ⬝ᵥ fun a => v (r, a)) := by
    intro v
    unfold rayleighG P
    have hact : ∀ r : Fin (2 ^ N), ∀ a : α,
        (((1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ ketBra ω ω) *ᵥ v) (r, a) =
        (star ω ⬝ᵥ fun b => v (r, b)) * ω a := fun r a => by
      simp only [mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, ketBra, outer,
        Matrix.of_apply, Pi.star_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
      · simp only [↓reduceIte, one_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by ring
      · intro r' _ hr'; exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hr']
      · intro hm; exact absurd (Finset.mem_univ r) hm
    have hsum : star v ⬝ᵥ (((1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ ketBra ω ω) *ᵥ v) =
        ∑ r : Fin (2 ^ N), ((Complex.normSq (star ω ⬝ᵥ fun b => v (r, b)) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp_rw [hact r]
      have h1 : ∑ a : α, star (v (r, a)) * ((star ω ⬝ᵥ fun b => v (r, b)) * ω a) =
          (star ω ⬝ᵥ fun b => v (r, b)) * ∑ a : α, star (v (r, a)) * ω a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [h1]
      have hconj : ∑ a : α, star (v (r, a)) * ω a = star (star ω ⬝ᵥ fun b => v (r, b)) := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [hconj, mul_comm, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.normSq_eq_norm_sq]
      rfl
    rw [hsum, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
  -- Step 1: Every eigenvalue of `A` is `≤ 1 + δ`.
  have hA_ub : ∀ i : Fin (2 ^ N) × α, Real.exp (-t * hH.eigenvalues i) ≤ 1 + δ := by
    intro i
    let v : Fin (2 ^ N) × α → ℂ := fun p => U p i
    have hUv : Uᴴ *ᵥ v = Pi.single i 1 := by
      ext k
      have h := congr_fun (congr_fun hU2 k) i
      simpa [Matrix.mul_apply, mulVec, dotProduct, v, Matrix.one_apply, Pi.single_apply] using h
    obtain ⟨hrA, hn⟩ := hray_A v
    have hnv : normSqG v = 1 := by rw [hn, hUv]; simp [Pi.single_apply]
    have hrv : rayleighG A v = Real.exp (-t * hH.eigenvalues i) := by
      rw [hrA, hUv]; simp [Pi.single_apply]
    have hPv : rayleighG P v ≤ 1 := by
      have hPop : opNormBoundGen P 1 := opNormBoundGen_one_kron (opNormBoundGen_ketBra hω)
      have hb := abs_rayleighG_le_of_opNormBoundGen hPop v
      rw [hnv, mul_one] at hb
      exact (abs_le.mp hb).2
    have hdiff := abs_rayleighG_le_of_opNormBoundGen happrox v
    rw [rayleighG_sub, hrv, hnv, mul_one] at hdiff
    linarith [(abs_le.mp hdiff).2]
  -- Step 2: `S_hi = {i | δ < exp(-t λ_i)}` has card `≤ 2^N`.
  set S_hi := Finset.univ.filter fun i : Fin (2 ^ N) × α => δ < Real.exp (-t * hH.eigenvalues i)
  have hShi_le : S_hi.card ≤ 2 ^ N := by
    by_contra hgt
    have hlt : 2 ^ N < S_hi.card := Nat.lt_of_not_ge hgt
    let f : ({i : Fin (2 ^ N) × α // i ∈ S_hi} → ℂ) →ₗ[ℂ] (Fin (2 ^ N) → ℂ) :=
      { toFun := fun c r => star ω ⬝ᵥ fun a =>
          (U *ᵥ fun k => if hk : k ∈ S_hi then c ⟨k, hk⟩ else 0) (r, a)
        map_add' := fun c₁ c₂ => by
          ext r
          have hvec : (fun k => if hk : k ∈ S_hi then (c₁ + c₂) ⟨k, hk⟩ else 0) =
              (fun k => if hk : k ∈ S_hi then c₁ ⟨k, hk⟩ else 0) +
              (fun k => if hk : k ∈ S_hi then c₂ ⟨k, hk⟩ else 0) := by
            funext k; by_cases hk : k ∈ S_hi <;> simp [hk]
          rw [hvec, mulVec_add]
          simp [dotProduct, Finset.sum_add_distrib, mul_add]
        map_smul' := fun s c => by
          ext r
          have hvec : (fun k => if hk : k ∈ S_hi then (s • c) ⟨k, hk⟩ else 0) =
              s • (fun k => if hk : k ∈ S_hi then c ⟨k, hk⟩ else 0) := by
            funext k; by_cases hk : k ∈ S_hi <;> simp [hk]
          rw [hvec, mulVec_smul]
          simp [dotProduct, Finset.mul_sum, mul_left_comm] }
    have hfr : Module.finrank ℂ (Fin (2 ^ N) → ℂ) <
        Module.finrank ℂ ({i : Fin (2 ^ N) × α // i ∈ S_hi} → ℂ) := by
      rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe]
      exact hlt
    have hker : LinearMap.ker f ≠ ⊥ := by
      intro hbot
      have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
      omega
    obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    let w : Fin (2 ^ N) × α → ℂ := fun k => if hk : k ∈ S_hi then c ⟨k, hk⟩ else 0
    let v : Fin (2 ^ N) × α → ℂ := U *ᵥ w
    have hUv : Uᴴ *ᵥ v = w := by dsimp only [v]; rw [mulVec_mulVec, hU2, one_mulVec]
    have hnw_pos : 0 < normSqG v := by
      obtain ⟨j, hj⟩ : ∃ j : {i // i ∈ S_hi}, c j ≠ 0 := by
        by_contra hall; push Not at hall; exact hc_ne (funext hall)
      rw [(hray_A v).2, hUv]
      exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
        ⟨j.1, Finset.mem_univ _, by simp [w, j.2, Complex.normSq_pos.mpr hj]⟩
    have hPv : rayleighG P v = 0 := by
      rw [hray_P v]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hfr0 := congr_fun (LinearMap.mem_ker.mp hc_ker) r
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk] at hfr0
      change Complex.normSq (star ω ⬝ᵥ fun a => v (r, a)) = 0
      rw [hfr0, Pi.zero_apply, map_zero]
    have hAv_gt : δ * normSqG v < rayleighG A v := by
      rw [(hray_A v).1, (hray_A v).2, hUv, Finset.mul_sum]
      obtain ⟨j, hj⟩ : ∃ j : {i // i ∈ S_hi}, c j ≠ 0 := by
        by_contra hall; push Not at hall; exact hc_ne (funext hall)
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j.1, Finset.mem_univ _, ?_⟩
      · by_cases hi : i ∈ S_hi
        · exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hi).2.le (Complex.normSq_nonneg _)
        · simp [w, hi]
      · have hgt_j : δ < Real.exp (-t * hH.eigenvalues j.1) := (Finset.mem_filter.mp j.2).2
        have hpos_j : 0 < Complex.normSq (w j.1) := by simp [w, j.2, Complex.normSq_pos.mpr hj]
        exact mul_lt_mul_of_pos_right hgt_j hpos_j
    have hdiff := abs_rayleighG_le_of_opNormBoundGen happrox v
    rw [rayleighG_sub, hPv, sub_zero] at hdiff
    linarith [(abs_le.mp hdiff).2]
  -- Step 3: `S_low` has card `≥ 2^N`.
  have hSlow_iff : ∀ i : Fin (2 ^ N) × α,
      i ∈ S_low ↔ 1 - δ ≤ Real.exp (-t * hH.eigenvalues i) := fun i => by
    simp only [S_low, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Real.log_le_iff_le_exp h1mδ_pos]
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h ht.le
      rw [mul_div_cancel₀ _ ht.ne'] at hmul
      linarith
    · intro h
      rw [le_div_iff₀ ht]
      linarith
  have hSlow_ge : 2 ^ N ≤ S_low.card := by
    by_contra hlt_not
    have hlt : S_low.card < 2 ^ N := Nat.lt_of_not_ge hlt_not
    let g : (Fin (2 ^ N) → ℂ) →ₗ[ℂ] ({i : Fin (2 ^ N) × α // i ∈ S_low} → ℂ) :=
      { toFun := fun x i => (Uᴴ *ᵥ kronVec x ω) i.1
        map_add' := fun x₁ x₂ => by
          ext i
          have hkv : kronVec (x₁ + x₂) ω = kronVec x₁ ω + kronVec x₂ ω := by
            ext ⟨r, a⟩; simp [kronVec, add_mul]
          rw [hkv, mulVec_add]; rfl
        map_smul' := fun s x => by
          ext i
          have hkv : kronVec (s • x) ω = s • kronVec x ω := by
            ext ⟨r, a⟩; simp [kronVec, mul_assoc]
          rw [hkv, mulVec_smul]; rfl }
    have hfr : Module.finrank ℂ ({i : Fin (2 ^ N) × α // i ∈ S_low} → ℂ) <
        Module.finrank ℂ (Fin (2 ^ N) → ℂ) := by
      rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe]
      exact hlt
    have hker : LinearMap.ker g ≠ ⊥ := by
      intro hbot
      have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
      omega
    obtain ⟨x, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    let v : Fin (2 ^ N) × α → ℂ := kronVec x ω
    have hnv_pos : 0 < normSqG v := by
      rw [normSqG_kronVec, hω, mul_one]
      obtain ⟨r, hr⟩ : ∃ r : Fin (2 ^ N), x r ≠ 0 := by
        by_contra hall; push Not at hall; exact hx_ne (funext hall)
      exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
        ⟨r, Finset.mem_univ r, Complex.normSq_pos.mpr hr⟩
    have hPv : rayleighG P v = normSqG v := by
      rw [hray_P v, normSqG_kronVec, hω, mul_one]
      unfold normSqG
      refine Finset.sum_congr rfl fun r _ => ?_
      have hdot : (star ω ⬝ᵥ fun a => v (r, a)) = x r := by
        simp only [v, kronVec, dotProduct, Pi.star_apply]
        have h1 : ∑ a : α, star (ω a) * (x r * ω a) = x r * ∑ a : α, star (ω a) * ω a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [h1]
        have h2 : ∑ a : α, star (ω a) * ω a = 1 := by
          have h3 : ∀ a, star (ω a) * ω a = ((Complex.normSq (ω a) : ℝ) : ℂ) := fun a => by
            rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
          simp_rw [h3, ← Complex.ofReal_sum]
          change ((normSqG ω : ℝ) : ℂ) = 1
          rw [hω, Complex.ofReal_one]
        rw [h2, mul_one]
      rw [hdot]
    have hUv_zero : ∀ i ∈ S_low, (Uᴴ *ᵥ v) i = 0 := fun i hi =>
      congr_fun (LinearMap.mem_ker.mp hx_ker) ⟨i, hi⟩
    have hAv_lt : rayleighG A v < (1 - δ) * normSqG v := by
      rw [(hray_A v).1, (hray_A v).2, Finset.mul_sum]
      obtain ⟨j, hj_ne⟩ : ∃ j : Fin (2 ^ N) × α, (Uᴴ *ᵥ v) j ≠ 0 := by
        by_contra hall; push Not at hall
        have : normSqG v = 0 := by rw [(hray_A v).2]; simp [hall]
        linarith
      have hj_not : j ∉ S_low := fun hj => hj_ne (hUv_zero j hj)
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
      · by_cases hi : i ∈ S_low
        · simp [hUv_zero i hi]
        · have hlt_i : Real.exp (-t * hH.eigenvalues i) < 1 - δ :=
            lt_of_not_ge ((not_congr (hSlow_iff i)).mp hi)
          exact mul_le_mul_of_nonneg_right hlt_i.le (Complex.normSq_nonneg _)
      · have hlt_j : Real.exp (-t * hH.eigenvalues j) < 1 - δ :=
          lt_of_not_ge ((not_congr (hSlow_iff j)).mp hj_not)
        exact mul_lt_mul_of_pos_right hlt_j (Complex.normSq_pos.mpr hj_ne)
    have hdiff := abs_rayleighG_le_of_opNormBoundGen happrox v
    rw [rayleighG_sub, hPv] at hdiff
    linarith [(abs_le.mp hdiff).1]
  -- Step 4: Combine `S_low ⊆ S_hi`, `2^N ≤ |S_low| ≤ |S_hi| ≤ 2^N`!
  have hsub : S_low ⊆ S_hi := fun i hi => by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    have hle := (hSlow_iff i).mp hi
    linarith
  have hcard_eq : S_low.card = 2 ^ N := le_antisymm (le_trans (Finset.card_le_card hsub) hShi_le) hSlow_ge
  have hset_eq : S_low = S_hi :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨hcard_eq, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨?_, (Finset.mem_filter.mp hi).2⟩
    have hub := hA_ub i
    have hlog : -t * hH.eigenvalues i ≤ Real.log (1 + δ) :=
      (Real.le_log_iff_exp_le h1pδ_pos).mpr hub
    rw [div_le_iff₀ ht]; linarith
  · intro i hi
    have hi_not : i ∉ S_hi := by rwa [← hset_eq]
    have hexp_le : Real.exp (-t * hH.eigenvalues i) ≤ δ := by
      have h := (not_congr (Finset.mem_filter (s := Finset.univ))).mp hi_not
      simp only [Finset.mem_univ, true_and, not_lt] at h
      exact h
    have hδ_pos : 0 < δ := lt_of_lt_of_le (Real.exp_pos _) hexp_le
    have hlog : -t * hH.eigenvalues i ≤ Real.log δ :=
      (Real.le_log_iff_exp_le hδ_pos).mpr hexp_le
    refine ⟨hexp_le, ?_⟩
    rw [div_le_iff₀ ht]; linarith
  · intro i hi j hj
    have hlo : hH.eigenvalues i ≤ -(Real.log (1 - δ)) / t := (Finset.mem_filter.mp hi).2
    have hj_not : j ∉ S_hi := by rwa [← hset_eq]
    have hexp_le : Real.exp (-t * hH.eigenvalues j) ≤ δ := by
      have h := (not_congr (Finset.mem_filter (s := Finset.univ))).mp hj_not
      simp only [Finset.mem_univ, true_and, not_lt] at h
      exact h
    have hδ_pos : 0 < δ := lt_of_lt_of_le (Real.exp_pos _) hexp_le
    have hhi : -(Real.log δ) / t ≤ hH.eigenvalues j := by
      rw [div_le_iff₀ ht]
      linarith [(Real.le_log_iff_exp_le hδ_pos).mpr hexp_le]
    rw [Real.log_div h1mδ_pos.ne' hδ_pos.ne']
    have halg : (Real.log (1 - δ) - Real.log δ) / t =
        -(Real.log δ) / t - -(Real.log (1 - δ)) / t := by ring
    linarith

/-! ## Part 2: Linearization & Reading Off Logical Energy Differences (Section 6.3) -/

/-! ### General-Index `matGroundEnergy` Helpers -/

private lemma rayleigh_set_bddBelow_gen {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    BddBelow { r : ℝ | ∃ v : ι → ℂ, vNormSq v = 1 ∧ (star v ⬝ᵥ (A *ᵥ v)).re = r } := by
  let M : ℝ := hsNorm A
  refine ⟨-M, ?_⟩
  rintro r ⟨v, hv1, rfl⟩
  have hop := opNormBoundGen_of_hsNorm A
  have habs := abs_rayleighG_le_of_opNormBoundGen hop v
  have hnv : normSqG v = 1 := hv1
  rw [hnv, mul_one] at habs
  exact (abs_le.mp habs).1

lemma matGroundEnergy_le_rayleighG {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) {v : ι → ℂ} (hv : normSqG v = 1) :
    matGroundEnergy A ≤ rayleighG A v :=
  csInf_le (rayleigh_set_bddBelow_gen A) ⟨v, hv, rfl⟩

lemma matGroundEnergy_le_eigenvalue_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i : ι) :
    matGroundEnergy H ≤ hH.eigenvalues i := by
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let v : ι → ℂ := fun r => U r i
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUv : Uᴴ *ᵥ v = Pi.single i 1 := by
    ext k
    have h := congr_fun (congr_fun hU2 k) i
    simpa [Matrix.mul_apply, mulVec, dotProduct, v, Matrix.one_apply, Pi.single_apply] using h
  obtain ⟨hr, hn⟩ := herm_rayleigh_eigenvector hH v
  have hnv : normSqG v = 1 := by
    unfold normSqG; rw [hn]; change ∑ k, Complex.normSq ((Uᴴ *ᵥ v) k) = 1
    rw [hUv]; simp [Pi.single_apply]
  have hrv : rayleighG H v = hH.eigenvalues i := by
    unfold rayleighG; rw [hr]
    change ∑ k, hH.eigenvalues k * Complex.normSq ((Uᴴ *ᵥ v) k) = hH.eigenvalues i
    rw [hUv]; simp [Pi.single_apply]
  rw [← hrv]
  exact matGroundEnergy_le_rayleighG H hnv

lemma exists_eigenvalue_eq_matGroundEnergy_gen {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∃ i : ι, hH.eigenvalues i = matGroundEnergy H := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  refine ⟨i₀, le_antisymm ?_ (matGroundEnergy_le_eigenvalue_gen hH i₀)⟩
  unfold matGroundEnergy
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let v₀ : ι → ℂ := fun r => U r i₀
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hv₀ : vNormSq v₀ = 1 := by
    have hdot := congr_fun (congr_fun hU2 i₀) i₀
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at hdot
    change normSqG v₀ = 1
    rw [← normSqG_eq_dotProduct_re]
    change (∑ r : ι, star (U r i₀) * U r i₀).re = 1
    rw [hdot, Complex.one_re]
  refine le_csInf ⟨_, v₀, hv₀, rfl⟩ ?_
  rintro r ⟨v, hv1, rfl⟩
  obtain ⟨hr, hn⟩ := herm_rayleigh_eigenvector hH v
  have hnv : ∑ k : ι, Complex.normSq (((hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) k) = 1 := by
    rw [← hn]; exact hv1
  rw [hr]
  calc hH.eigenvalues i₀ = hH.eigenvalues i₀ * ∑ k : ι,
          Complex.normSq (((hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) k) := by rw [hnv, mul_one]
    _ = ∑ k : ι, hH.eigenvalues i₀ *
          Complex.normSq (((hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) k) := Finset.mul_sum _ _ _
    _ ≤ ∑ k : ι, hH.eigenvalues k *
          Complex.normSq (((hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) k) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hi₀ k (Finset.mem_univ k))
          (Complex.normSq_nonneg _)

lemma matGroundEnergy_sub_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Matrix ι ι ℂ) (c : ℝ) :
    matGroundEnergy (H - ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) = matGroundEnergy H - c := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let v₀ : ι → ℂ := Pi.single i₀ 1
  have hv₀ : vNormSq v₀ = 1 := by
    change normSqG v₀ = 1; unfold normSqG v₀; simp [Pi.single_apply]
  have hray_sub : ∀ v : ι → ℂ, vNormSq v = 1 →
      (star v ⬝ᵥ ((H - ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ v)).re =
        (star v ⬝ᵥ (H *ᵥ v)).re - c := fun v hv => by
    change rayleighG (H - ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) v = rayleighG H v - c
    have hnv : normSqG v = 1 := hv
    rw [rayleighG_sub, rayleighG_real_smul, rayleighG_one, hnv, mul_one]
  refine le_antisymm ?_ ?_
  · have hle : matGroundEnergy (H - ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) + c ≤ matGroundEnergy H := by
      refine le_csInf ⟨_, v₀, hv₀, rfl⟩ ?_
      rintro r ⟨v, hv1, rfl⟩
      have h1 : matGroundEnergy (H - ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) ≤
          (star v ⬝ᵥ ((H - ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ v)).re :=
        csInf_le (rayleigh_set_bddBelow_gen (H - ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))) ⟨v, hv1, rfl⟩
      rw [hray_sub v hv1] at h1
      linarith
    linarith
  · refine le_csInf ⟨_, v₀, hv₀, rfl⟩ ?_
    rintro r ⟨v, hv1, rfl⟩
    rw [hray_sub v hv1]
    have h1 : matGroundEnergy H ≤ (star v ⬝ᵥ (H *ᵥ v)).re :=
      csInf_le (rayleigh_set_bddBelow_gen H) ⟨v, hv1, rfl⟩
    linarith

lemma matGroundEnergy_trace_zero_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {K : Matrix ι ι ℂ} (hK : K.IsHermitian) (htr : (K.trace).re = 0) :
    matGroundEnergy K ≤ 0 := by
  have hsum : ∑ i : ι, hK.eigenvalues i = 0 := by
    have h := hermFunGen_trace_re hK id
    rw [hermFunGen_id, htr] at h
    exact h.symm
  have hle : (Fintype.card ι : ℝ) * matGroundEnergy K ≤ ∑ i : ι, hK.eigenvalues i := by
    calc (Fintype.card ι : ℝ) * matGroundEnergy K
        = ∑ _i : ι, matGroundEnergy K := by simp
      _ ≤ ∑ i : ι, hK.eigenvalues i :=
          Finset.sum_le_sum fun i _ => matGroundEnergy_le_eigenvalue_gen hK i
  rw [hsum] at hle
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  nlinarith

lemma matGroundEnergy_kron_ketBra_of_nonpos {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α] [DecidableEq α] [Nonempty α]
    {K : Matrix ι ι ℂ} (hK : K.IsHermitian) (hK_le0 : matGroundEnergy K ≤ 0)
    {ω : α → ℂ} (hω : normSqG ω = 1) :
    matGroundEnergy (K ⊗ₖ ketBra ω ω) = matGroundEnergy K := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_matGroundEnergy_gen hK
    set UK : Matrix ι ι ℂ := (hK.eigenvectorUnitary : Matrix ι ι ℂ)
    let x : ι → ℂ := fun r => UK r i₀
    have hUK2 : UKᴴ * UK = 1 := Unitary.coe_star_mul_self hK.eigenvectorUnitary
    have hUKx : UKᴴ *ᵥ x = Pi.single i₀ 1 := by
      ext k
      have h := congr_fun (congr_fun hUK2 k) i₀
      simpa [Matrix.mul_apply, mulVec, dotProduct, x, Matrix.one_apply, Pi.single_apply] using h
    obtain ⟨hrx, hnx⟩ := herm_rayleigh_eigenvector hK x
    have hnx1 : normSqG x = 1 := by
      unfold normSqG; rw [hnx]; change ∑ k, Complex.normSq ((UKᴴ *ᵥ x) k) = 1
      rw [hUKx]; simp [Pi.single_apply]
    have hrx_eq : rayleighG K x = matGroundEnergy K := by
      rw [← hi₀]; unfold rayleighG; rw [hrx]
      change ∑ k, hK.eigenvalues k * Complex.normSq ((UKᴴ *ᵥ x) k) = hK.eigenvalues i₀
      rw [hUKx]; simp [Pi.single_apply]
    have hkv1 : normSqG (kronVec x ω) = 1 := by rw [normSqG_kronVec, hnx1, hω, mul_one]
    have hray_kv : rayleighG (K ⊗ₖ ketBra ω ω) (kronVec x ω) = rayleighG K x := by
      rw [rayleighG_kron_kronVec]
      have hωkb : star ω ⬝ᵥ (ketBra ω ω *ᵥ ω) = 1 := by
        rw [ketBra_mulVec, dotProduct_smul, smul_eq_mul]
        have hdot : star ω ⬝ᵥ ω = 1 := by
          have h1 : ∀ a, star (ω a) * ω a = ((Complex.normSq (ω a) : ℝ) : ℂ) := fun a => by
            rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
          simp only [dotProduct, Pi.star_apply]
          simp_rw [h1, ← Complex.ofReal_sum]
          change ((normSqG ω : ℝ) : ℂ) = 1
          rw [hω, Complex.ofReal_one]
        rw [hdot, mul_one]
      rw [hωkb, mul_one]; rfl
    calc matGroundEnergy (K ⊗ₖ ketBra ω ω)
        ≤ rayleighG (K ⊗ₖ ketBra ω ω) (kronVec x ω) := matGroundEnergy_le_rayleighG _ hkv1
      _ = matGroundEnergy K := by rw [hray_kv, hrx_eq]
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨a₀⟩ := ‹Nonempty α›
    let v₀ : ι × α → ℂ := Pi.single (i₀, a₀) 1
    have hv₀ : vNormSq v₀ = 1 := by
      change normSqG v₀ = 1; unfold normSqG v₀; simp [Pi.single_apply]
    refine le_csInf ⟨_, v₀, hv₀, rfl⟩ ?_
    rintro r ⟨v, hv1, rfl⟩
    let x : ι → ℂ := fun i => star ω ⬝ᵥ fun a => v (i, a)
    have hray_eq : (star v ⬝ᵥ ((K ⊗ₖ ketBra ω ω) *ᵥ v)).re = rayleighG K x := by
      apply congrArg Complex.re
      have hact : ∀ i : ι, ∀ a : α,
          ((K ⊗ₖ ketBra ω ω) *ᵥ v) (i, a) = (K *ᵥ x) i * ω a := fun i a => by
        simp only [mulVec, dotProduct, Matrix.kroneckerMap_apply, ketBra, outer, Matrix.of_apply,
          x, Pi.star_apply]
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by ring
      simp only [dotProduct, Pi.star_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [hact i]
      have h1 : ∑ a : α, star (v (i, a)) * ((K *ᵥ x) i * ω a) =
          (∑ a : α, star (v (i, a)) * ω a) * (K *ᵥ x) i := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [h1]
      congr 1
      simp only [x, dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    have hnx_le : normSqG x ≤ 1 := by
      have hnv1 : normSqG v = 1 := hv1
      rw [← hnv1]
      unfold normSqG
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Complex.sq_norm]
      have hcs := norm_dotProduct_le ω (fun a => v (i, a))
      rw [hω, Real.sqrt_one, one_mul] at hcs
      calc ‖x i‖ ^ 2 ≤ (Real.sqrt (normSqG (fun a => v (i, a)))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hcs 2
        _ = ∑ a : α, Complex.normSq (v (i, a)) := Real.sq_sqrt (normSqG_nonneg _)
    rw [hray_eq]
    by_cases hx0 : normSqG x = 0
    · have hxz : x = 0 := (normSq_eq_zero_iff x).mp hx0
      rw [hxz]; simp only [rayleighG, Matrix.mulVec_zero, dotProduct_zero, Complex.zero_re]
      exact hK_le0
    · have hx_pos : 0 < normSqG x := lt_of_le_of_ne (normSqG_nonneg x) (Ne.symm hx0)
      set c := (Real.sqrt (normSqG x))⁻¹
      let u : ι → ℂ := ((c : ℝ) : ℂ) • x
      have hc_sq : c ^ 2 = (normSqG x)⁻¹ := by dsimp only [c]; rw [inv_pow, Real.sq_sqrt hx_pos.le]
      have hu1 : normSqG u = 1 := by
        dsimp only [u]
        rw [normSq_smul, Complex.normSq_ofReal, ← sq, hc_sq, inv_mul_cancel₀ hx0]
      have hru : rayleighG K u = (normSqG x)⁻¹ * rayleighG K x := by
        dsimp only [u]; unfold rayleighG
        rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul, RCLike.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
          ← sq, hc_sq, Complex.re_ofReal_mul]
      have hge := matGroundEnergy_le_rayleighG K hu1
      rw [hru] at hge
      have hmul := mul_le_mul_of_nonneg_left hge hx_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul] at hmul
      nlinarith

/-! ### Energy Shift `z₀`, Shifted Filter `A`, and Linearized Operator `K` -/

/-- Reference energy shift `z₀ = B⁻¹ log(Z_B / Z_{2B})` (Section 6.3). -/
def energyShift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (B : ℝ) : ℝ :=
  (1 / B) * Real.log (partFn hH B / partFn hH (2 * B))

/-- Shifted Hamiltonian `H - z₀ I`. -/
def shiftedHam {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (B : ℝ) : Matrix ι ι ℂ :=
  H - ((energyShift hH B : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)

lemma shiftedHam_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (B : ℝ) :
    (shiftedHam hH B).IsHermitian := by
  unfold shiftedHam
  rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hH.eq,
    RCLike.star_def, Complex.conj_ofReal]

/-- Shifted Gibbs filter `A = e^{-B(H - z₀)}`. -/
def filterA {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (B : ℝ) : Matrix ι ι ℂ :=
  hermExp (shiftedHam_isHermitian hH B) B

/-- Normalized filter trace `r = Tr(A) / 2^N`. -/
def filterRatio {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH : H.IsHermitian) (B : ℝ) : ℝ :=
  ((filterA hH B).trace).re / (2 ^ N : ℝ)

/-- Linearized logical operator `K = (B r)⁻¹ Tr_anc(A - A²)` (Section 6.3). -/
def linearizedOp {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH : H.IsHermitian) (B : ℝ) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  (((B * filterRatio hH B)⁻¹ : ℝ) : ℂ) •
    partialTraceRight (filterA hH B - filterA hH B * filterA hH B)

lemma energyShift_ge_matGroundEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {B : ℝ} (hB : 0 < B) :
    matGroundEnergy H ≤ energyShift hH B := by
  set E₀ := matGroundEnergy H
  have hZ2_le : partFn hH (2 * B) ≤ Real.exp (-B * E₀) * partFn hH B := by
    unfold partFn
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hi : E₀ ≤ hH.eigenvalues i := matGroundEnergy_le_eigenvalue_gen hH i
    nlinarith
  have hZB_pos : 0 < partFn hH B := partFn_pos hH B
  have hZ2B_pos : 0 < partFn hH (2 * B) := partFn_pos hH (2 * B)
  have hexp_le : Real.exp (B * E₀) ≤ partFn hH B / partFn hH (2 * B) := by
    rw [le_div_iff₀ hZ2B_pos]
    have hmul := mul_le_mul_of_nonneg_left hZ2_le (Real.exp_pos (B * E₀)).le
    rw [← mul_assoc, ← Real.exp_add] at hmul
    have h0 : B * E₀ + -B * E₀ = 0 := by ring
    rw [h0, Real.exp_zero, one_mul] at hmul
    linarith
  have hlog : B * E₀ ≤ Real.log (partFn hH B / partFn hH (2 * B)) :=
    (Real.le_log_iff_exp_le (div_pos hZB_pos hZ2B_pos)).mpr hexp_le
  unfold energyShift
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hB]
  linarith

lemma hermExp_sub_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (c t : ℝ)
    (hHs : (H - ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian) :
    hermExp hHs t = ((Real.exp (t * c) : ℝ) : ℂ) • hermExp hH t := by
  rw [hermExp_eq_matrix_exp]
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let Uu : (Matrix ι ι ℂ)ˣ := ⟨U, Uᴴ, hU1, hU2⟩
  have hHs_diag : (-t : ℂ) • (H - ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) =
      (Uu : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i => ((-t * (hH.eigenvalues i - c) : ℝ) : ℂ)) * (↑Uu⁻¹ : Matrix ι ι ℂ) := by
    have hUDU : H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ :=
      herm_spectral_decomp hH
    have h1 : (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ : ι => (1 : ℂ)) * Uᴴ := by
      have hd : Matrix.diagonal (fun _ : ι => (1 : ℂ)) = 1 := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [hd, Matrix.mul_one, hU1]
    change (-t : ℂ) • (H - ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) =
      U * Matrix.diagonal (fun i => ((-t * (hH.eigenvalues i - c) : ℝ) : ℂ)) * Uᴴ
    conv_lhs => rw [hUDU, h1]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← sub_mul, ← mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hij
    · subst hij; push_cast; ring
    · simp
  rw [hHs_diag, Matrix.exp_units_conj, Matrix.exp_diagonal]
  unfold hermExp hermFunGen
  change U * Matrix.diagonal (NormedSpace.exp fun i => ((-t * (hH.eigenvalues i - c) : ℝ) : ℂ)) * Uᴴ =
    ((Real.exp (t * c) : ℝ) : ℂ) • (U * Matrix.diagonal (fun i => ((Real.exp (-t * hH.eigenvalues i) : ℝ) : ℂ)) * Uᴴ)
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; ext i j
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    have hpi : NormedSpace.exp (fun k : ι => ((-t * (hH.eigenvalues k - c) : ℝ) : ℂ)) i =
        Complex.exp ((-t * (hH.eigenvalues i - c) : ℝ) : ℂ) := by
      rw [NormedSpace.exp_eq_tsum_rat, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_rat]
      have hs : Summable (fun n : ℕ => ((Nat.factorial n : ℚ)⁻¹) •
          (fun k : ι => ((-t * (hH.eigenvalues k - c) : ℝ) : ℂ)) ^ n) := by
        rw [Pi.summable]; intro k
        simpa [Pi.smul_apply, Pi.pow_apply] using
          (NormedSpace.expSeries_summable' (𝕂 := ℚ) ((-t * (hH.eigenvalues k - c) : ℝ) : ℂ))
      exact (Pi.hasSum.mp hs.hasSum i).tsum_eq.symm.trans (by simp [Pi.smul_apply, Pi.pow_apply])
    rw [hpi, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  · simp

lemma filterA_eq_smul_hermExp {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {B : ℝ} (hB : 0 < B) :
    filterA hH B = (((partFn hH B / partFn hH (2 * B) : ℝ) : ℂ)) • hermExp hH B := by
  unfold filterA
  have h := hermExp_sub_scalar hH (energyShift hH B) B (shiftedHam_isHermitian hH B)
  rw [show hermExp (shiftedHam_isHermitian hH B) B =
      ((Real.exp (B * energyShift hH B) : ℝ) : ℂ) • hermExp hH B from h]
  congr 1; apply congrArg ((↑) : ℝ → ℂ)
  unfold energyShift
  rw [one_div, mul_inv_cancel_left₀ hB.ne',
    Real.exp_log (div_pos (partFn_pos hH B) (partFn_pos hH (2 * B)))]

lemma filterA_trace_eq_sq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {B : ℝ} (hB : 0 < B) :
    (filterA hH B).trace = (filterA hH B * filterA hH B).trace := by
  have hsq : filterA hH B * filterA hH B = hermExp (shiftedHam_isHermitian hH B) (2 * B) := by
    unfold filterA
    rw [← hermExp_add, two_mul]
  have htr1 : (filterA hH B).trace = (((((filterA hH B).trace).re : ℝ) : ℂ)) := by
    unfold filterA hermExp
    rw [hermFunGen_trace, Complex.re_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_re]
  have htr2 : (filterA hH B * filterA hH B).trace =
      (((((filterA hH B * filterA hH B).trace).re : ℝ) : ℂ)) := by
    rw [hsq]; unfold hermExp
    rw [hermFunGen_trace, Complex.re_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_re]
  rw [htr1, htr2]
  apply congrArg ((↑) : ℝ → ℂ)
  have hA := filterA_eq_smul_hermExp hH hB
  set q := partFn hH B / partFn hH (2 * B)
  have hre1 : ((filterA hH B).trace).re = q * partFn hH B := by
    rw [hA, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, ← partFn_eq_trace_re]
  have hre2 : ((filterA hH B * filterA hH B).trace).re = q ^ 2 * partFn hH (2 * B) := by
    rw [hA, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, ← sq,
      ← hermExp_add, ← two_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      ← partFn_eq_trace_re]
  rw [hre1, hre2]
  dsimp only [q]
  have hZ2ne : partFn hH (2 * B) ≠ 0 := (partFn_pos hH (2 * B)).ne'
  field_simp [hZ2ne]

lemma filterRatio_eq_sq {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {H : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH : H.IsHermitian)
    {B : ℝ} (hB : 0 < B) :
    filterRatio hH B = ((filterA hH B * filterA hH B).trace).re / (2 ^ N : ℝ) := by
  unfold filterRatio
  rw [filterA_trace_eq_sq hH hB]

lemma linearizedOp_isHermitian {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH : H.IsHermitian) (B : ℝ) :
    (linearizedOp hH B).IsHermitian := by
  unfold linearizedOp
  have hA : (filterA hH B).IsHermitian := hermExp_isHermitian _ _
  have hsub : (filterA hH B - filterA hH B * filterA hH B).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_mul, hA.eq]
  have hptr := partialTraceRight_isHermitian hsub
  rw [Matrix.IsHermitian, conjTranspose_smul, hptr.eq, RCLike.star_def, Complex.conj_ofReal]

lemma linearizedOp_trace_zero {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {H : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH : H.IsHermitian)
    {B : ℝ} (hB : 0 < B) :
    (linearizedOp hH B).trace = 0 := by
  unfold linearizedOp
  rw [Matrix.trace_smul, smul_eq_mul, partialTraceRight_trace, Matrix.trace_sub,
    filterA_trace_eq_sq hH hB, sub_self, mul_zero]

/-! ### Scalar Linearization Inequality (Section 6.3) -/

private lemma exp_le_cubic_on_unit {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 3 := by
  let k : ℝ → ℝ := fun x => (1 + x + x ^ 2 / 2 + x ^ 3 / 3) * Real.exp (-x)
  have hk_deriv : ∀ x : ℝ, HasDerivAt k ((x ^ 2 * (1 / 2 - x / 3)) * Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2 + t ^ 3 / 3) (1 + x + x ^ 2) x := by
      have hp1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
      have hp3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
        convert (hasDerivAt_pow 3 x).div_const 3 using 1; ring
      exact (hp1.add hp2).add hp3
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * -1) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    convert h1.mul h2 using 1
    ring
  have hmono : MonotoneOn k (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact (fun x _ => (hk_deriv x).continuousAt.continuousWithinAt)
    · exact (fun x _ => (hk_deriv x).differentiableAt.differentiableWithinAt)
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hk_deriv x).deriv]
      have hpos : 0 ≤ 1 / 2 - x / 3 := by linarith [hx.2]
      exact mul_nonneg (mul_nonneg (sq_nonneg x) hpos) (Real.exp_pos _).le
  have hk0 : k 0 ≤ k u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  have hk0_eq : k 0 = 1 := by simp [k]
  rw [hk0_eq] at hk0
  have hmul := mul_le_mul_of_nonneg_right hk0 (Real.exp_pos u).le
  dsimp only [k] at hmul
  rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

private lemma exp_ge_quad_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    1 + y + y ^ 2 / 2 ≤ Real.exp y := by
  let m : ℝ → ℝ := fun x => Real.exp x - (1 + x + x ^ 2 / 2)
  have hm_deriv : ∀ x : ℝ, HasDerivAt m (Real.exp x - (1 + x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2) (1 + x) x := by
      have hp1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
      exact hp1.add hp2
    exact (Real.hasDerivAt_exp x).sub h1
  have hmono : MonotoneOn m (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x _ => (hm_deriv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hm_deriv x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hm_deriv x).deriv]
      linarith [Real.add_one_le_exp x]
  have hm0 : m 0 ≤ m y := hmono (le_refl (0 : ℝ)) hy hy
  have hm0_eq : m 0 = 0 := by simp [m]
  dsimp only [m] at hm0 hm0_eq
  linarith

private lemma exp_le_quad_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 := by
  let m : ℝ → ℝ := fun x => 1 + x + x ^ 2 / 2 - Real.exp x
  have hm_deriv : ∀ x : ℝ, HasDerivAt m (1 + x - Real.exp x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2) (1 + x) x := by
      have hp1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
      exact hp1.add hp2
    exact h1.sub (Real.hasDerivAt_exp x)
  have hanti : AntitoneOn m (Set.Iic 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic 0) ?_ ?_ ?_
    · exact fun x _ => (hm_deriv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hm_deriv x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hm_deriv x).deriv]
      linarith [Real.add_one_le_exp x]
  have hm0 : m 0 ≤ m u := hanti hu (le_refl (0 : ℝ)) hu
  have hm0_eq : m 0 = 0 := by simp [m]
  dsimp only [m] at hm0 hm0_eq
  linarith

/-- **Scalar Linearization Inequality (Section 6.3)**:
    For `B > 0`, `|h| ≤ w`, and `B * w ≤ 1/2`,
    `|(e^{-Bh} - e^{-2Bh}) / B - h| ≤ 3 * B * w²`. -/
theorem scalar_linearization_bound {B h w : ℝ} (hB : 0 < B)
    (hh : |h| ≤ w) (hBw : B * w ≤ 1 / 2) :
    |(Real.exp (-B * h) - Real.exp (-2 * B * h)) / B - h| ≤ 3 * B * w ^ 2 := by
  set x := B * h
  have hx_abs : |x| ≤ 1 / 2 := by
    dsimp only [x]
    rw [abs_mul, abs_of_pos hB]
    exact le_trans (mul_le_mul_of_nonneg_left hh hB.le) hBw
  have hcore : |Real.exp (-x) - Real.exp (-2 * x) - x| ≤ 3 * x ^ 2 := by
    by_cases hx0 : 0 ≤ x
    · have h1 := Real.add_one_le_exp (-x)
      have h2 := exp_le_quad_of_nonpos (by linarith : -x ≤ 0)
      have h3 := Real.add_one_le_exp (-2 * x)
      have h4 := exp_le_quad_of_nonpos (by linarith : -2 * x ≤ 0)
      rw [abs_le]
      constructor <;> nlinarith
    · set y := -x
      have hy0 : 0 ≤ y := by dsimp only [y]; linarith
      have hy_half : y ≤ 1 / 2 := by dsimp only [y]; linarith [(abs_le.mp hx_abs).1]
      have h1 : 1 + y + y ^ 2 / 2 ≤ Real.exp y := exp_ge_quad_of_nonneg hy0
      have h2 : Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 3 :=
        exp_le_cubic_on_unit hy0 (by linarith)
      have h3 : 1 + 2 * y + (2 * y) ^ 2 / 2 ≤ Real.exp (2 * y) :=
        exp_ge_quad_of_nonneg (by linarith)
      have h4 : Real.exp (2 * y) ≤ 1 + 2 * y + (2 * y) ^ 2 / 2 + (2 * y) ^ 3 / 3 :=
        exp_le_cubic_on_unit (by linarith) (by linarith)
      have hneg2 : -2 * x = 2 * y := by dsimp only [y]; ring
      rw [hneg2]
      have hx_eq : x = -y := by dsimp only [y]; ring
      rw [hx_eq, neg_sq, abs_le]
      have hy3 : y ^ 3 ≤ y ^ 2 / 2 := by nlinarith [sq_nonneg y]
      constructor <;> nlinarith
  have hdiv : (Real.exp (-B * h) - Real.exp (-2 * B * h)) / B - h =
      (Real.exp (-x) - Real.exp (-2 * x) - x) / B := by
    have h1 : -B * h = -x := by dsimp only [x]; ring
    have h2 : -2 * B * h = -2 * x := by dsimp only [x]; ring
    rw [h1, h2]
    dsimp only [x]
    field_simp [hB.ne']
  rw [hdiv, abs_div, abs_of_pos hB]
  have hx_sq_le : x ^ 2 ≤ B ^ 2 * w ^ 2 := by
    dsimp only [x]; rw [mul_pow]
    have hsq : h ^ 2 ≤ w ^ 2 := by
      rw [← sq_abs h]
      exact pow_le_pow_left₀ (abs_nonneg h) hh 2
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg B)
  calc |Real.exp (-x) - Real.exp (-2 * x) - x| / B
      ≤ (3 * x ^ 2) / B := div_le_div_of_nonneg_right hcore hB.le
    _ ≤ (3 * (B ^ 2 * w ^ 2)) / B := div_le_div_of_nonneg_right (by linarith) hB.le
    _ = 3 * B * w ^ 2 := by field_simp [hB.ne']

/-! ### Partial-Trace & Projection Helpers for Section 6.3 -/

lemma partialTraceRight_add {ι κ : Type*} [Fintype κ] (A B : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceRight (A + B) = partialTraceRight A + partialTraceRight B := by
  ext i j; simp [partialTraceRight, ptraceR, Finset.sum_add_distrib]

lemma partialTraceRight_sub {ι κ : Type*} [Fintype κ] (A B : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceRight (A - B) = partialTraceRight A - partialTraceRight B := by
  ext i j; simp [partialTraceRight, ptraceR, Finset.sum_sub_distrib]

lemma partialTraceRight_smul {ι κ : Type*} [Fintype κ] (c : ℂ) (A : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceRight (c • A) = c • partialTraceRight A := by
  ext i j; simp [partialTraceRight, ptraceR, Finset.mul_sum]

lemma partialTraceRight_mul_one_kron_comm {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix κ κ ℂ) (X : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceRight (((1 : Matrix ι ι ℂ) ⊗ₖ M) * X) =
      partialTraceRight (X * ((1 : Matrix ι ι ℂ) ⊗ₖ M)) := by
  ext i j
  simp only [partialTraceRight, ptraceR, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  have hL : ∀ a : κ, ∑ p : ι × κ, (if i = p.1 then (1 : ℂ) else 0) * M a p.2 * X p (j, a) =
      ∑ b : κ, M a b * X (i, b) (j, a) := fun a => by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp
    · intro r _ hr; exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hr]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have hR : ∀ a : κ, ∑ p : ι × κ, X (i, a) p * ((if p.1 = j then (1 : ℂ) else 0) * M p.2 a) =
      ∑ b : κ, X (i, a) (j, b) * M b a := fun a => by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · simp
    · intro r _ hr; exact Finset.sum_eq_zero fun b _ => by simp [hr]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => mul_comm _ _

lemma one_kron_ketBra_mul_mul {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {ω : α → ℂ} (hω : normSqG ω = 1) (X : Matrix (ι × α) (ι × α) ℂ) :
    let P : Matrix (ι × α) (ι × α) ℂ := (1 : Matrix ι ι ℂ) ⊗ₖ ketBra ω ω
    P * X * P = partialTraceRight (P * X * P) ⊗ₖ ketBra ω ω := by
  intro P
  have hdot : ∑ a : α, star (ω a) * ω a = 1 := by
    have h1 : ∀ a, star (ω a) * ω a = ((Complex.normSq (ω a) : ℝ) : ℂ) := fun a => by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
    simp_rw [h1, ← Complex.ofReal_sum]
    change ((normSqG ω : ℝ) : ℂ) = 1
    rw [hω, Complex.ofReal_one]
  have hPXP_entry : ∀ i j : ι, ∀ a b : α,
      (P * X * P) (i, a) (j, b) =
        (∑ c : α, ∑ d : α, star (ω c) * X (i, c) (j, d) * ω d) * (ω a * star (ω b)) := by
    intro i j a b
    simp only [P, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ketBra, outer,
      Matrix.of_apply]
    have h1 : ∀ p : ι × α,
        (∑ q : ι × α, (if i = q.1 then (1 : ℂ) else 0) * (ω a * star (ω q.2)) * X q p) =
        ω a * ∑ c : α, star (ω c) * X (i, c) p := fun p => by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simp only [↓reduceIte, one_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
      · intro r _ hr; exact Finset.sum_eq_zero fun c _ => by simp [Ne.symm hr]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    simp_rw [h1]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_mul]
      have h2 : ∑ d : α, (ω a * ∑ c : α, star (ω c) * X (i, c) (j, d)) * (ω d * star (ω b)) =
          ∑ d : α, ∑ c : α, star (ω c) * X (i, c) (j, d) * ω d * (ω a * star (ω b)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
    · intro r _ hr; exact Finset.sum_eq_zero fun d _ => by simp [hr]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.kroneckerMap_apply, partialTraceRight, ptraceR, Matrix.of_apply, ketBra, outer]
  rw [hPXP_entry i j a b]
  simp_rw [hPXP_entry i j]
  have hsum : ∑ c : α, (∑ c' : α, ∑ d' : α, star (ω c') * X (i, c') (j, d') * ω d') *
      (ω c * star (ω c)) =
      ∑ c' : α, ∑ d' : α, star (ω c') * X (i, c') (j, d') * ω d' := by
    rw [← Finset.mul_sum]
    have hsw : ∑ c : α, ω c * star (ω c) = 1 := by
      rw [← hdot]; refine Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [hsw, mul_one]
  rw [hsum]

lemma partialTraceRight_P_mul_Q_eq_zero {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {ω : α → ℂ} (hω : normSqG ω = 1)
    (X : Matrix (ι × α) (ι × α) ℂ) :
    let P : Matrix (ι × α) (ι × α) ℂ := (1 : Matrix ι ι ℂ) ⊗ₖ ketBra ω ω
    partialTraceRight (P * X * (1 - P)) = 0 := by
  intro P
  have hQ_eq : (1 : Matrix (ι × α) (ι × α) ℂ) - P =
      (1 : Matrix ι ι ℂ) ⊗ₖ ((1 : Matrix α α ℂ) - ketBra ω ω) := by
    ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
    simp only [P, Matrix.sub_apply, Matrix.one_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq]
    by_cases hi : i₁ = i₂ <;> simp [hi]
  rw [hQ_eq, ← partialTraceRight_mul_one_kron_comm, ← Matrix.mul_assoc, ← hQ_eq]
  have hQP : ((1 : Matrix (ι × α) (ι × α) ℂ) - P) * P = 0 := by
    rw [sub_mul, Matrix.one_mul]
    have hPP : P * P = P := by
      dsimp only [P]
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ketBra_mul_self hω]
    rw [hPP, sub_self]
  rw [hQP, Matrix.zero_mul]
  ext i j; simp [partialTraceRight, ptraceR]

lemma partialTraceRight_Q_mul_P_eq_zero {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {ω : α → ℂ} (hω : normSqG ω = 1)
    (X : Matrix (ι × α) (ι × α) ℂ) :
    let P : Matrix (ι × α) (ι × α) ℂ := (1 : Matrix ι ι ℂ) ⊗ₖ ketBra ω ω
    partialTraceRight ((1 - P) * X * P) = 0 := by
  intro P
  have hPQ : P * ((1 : Matrix (ι × α) (ι × α) ℂ) - P) = 0 := by
    rw [mul_sub, Matrix.mul_one]
    have hPP : P * P = P := by
      dsimp only [P]
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ketBra_mul_self hω]
    rw [hPP, sub_self]
  rw [← partialTraceRight_mul_one_kron_comm (ketBra ω ω) ((1 - P) * X)]
  change partialTraceRight (P * ((1 - P) * X)) = 0
  rw [← Matrix.mul_assoc, hPQ, Matrix.zero_mul]
  ext i j; simp [partialTraceRight, ptraceR]

lemma opNormBoundGen_of_kron_ketBra {ι α : Type*} [Fintype ι] [Fintype α]
    {M : Matrix ι ι ℂ} {ω : α → ℂ} (hω : normSqG ω = 1) {c : ℝ}
    (h : opNormBoundGen (M ⊗ₖ ketBra ω ω) c) :
    opNormBoundGen M c := by
  refine ⟨h.1, fun x => ?_⟩
  have hact : (M ⊗ₖ ketBra ω ω) *ᵥ kronVec x ω = kronVec (M *ᵥ x) ω := by
    rw [kron_mulVec_kronVec, ketBra_mulVec]
    have hdot : star ω ⬝ᵥ ω = 1 := by
      have h1 : ∀ a, star (ω a) * ω a = ((Complex.normSq (ω a) : ℝ) : ℂ) := fun a => by
        rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
      simp only [dotProduct, Pi.star_apply]
      simp_rw [h1, ← Complex.ofReal_sum]
      change ((normSqG ω : ℝ) : ℂ) = 1
      rw [hω, Complex.ofReal_one]
    rw [hdot, one_smul]
  have h2 := h.2 (kronVec x ω)
  rw [hact, normSqG_kronVec, normSqG_kronVec, hω, mul_one, mul_one] at h2
  exact h2

lemma partialTraceRight_rayleigh_abs_le {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {M N : Matrix (ι × α) (ι × α) ℂ}
    (hle : ∀ v : ι × α → ℂ, |rayleighG M v| ≤ rayleighG N v) (x : ι → ℂ) :
    |rayleighG (partialTraceRight M) x| ≤ rayleighG (partialTraceRight N) x := by
  rw [rayleighG_partialTraceRight, rayleighG_partialTraceRight]
  exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => hle _)

/-! ### Low-Energy Spectral Projector & Linearization Readout Theorem (Eq. `eq:read`) -/

/-- Low-energy spectral projector `Proj` of `H - z₀ I` at threshold `-(log(1 - ε)) / B`. -/
def lowEnergyProj {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH : H.IsHermitian) (B ε : ℝ) :
    Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ :=
  hermFunGen (shiftedHam_isHermitian hH B) (fun x => if x ≤ -(Real.log (1 - ε)) / B then 1 else 0)

lemma lowEnergyProj_isHermitian {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH : H.IsHermitian) (B ε : ℝ) :
    (lowEnergyProj hH B ε).IsHermitian :=
  hermFunGen_isHermitian _ _

lemma lowEnergyProj_mul_self {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH : H.IsHermitian) (B ε : ℝ) :
    lowEnergyProj hH B ε * lowEnergyProj hH B ε = lowEnergyProj hH B ε := by
  unfold lowEnergyProj
  rw [hermFunGen_mul]
  congr 1; funext x; split_ifs <;> norm_num

lemma opNormBoundGen_lowEnergyProj {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH : H.IsHermitian) (B ε : ℝ) :
    opNormBoundGen (lowEnergyProj hH B ε) 1 :=
  opNormBoundGen_hermFunGen _ _ (by norm_num) fun i => by split_ifs <;> norm_num

/-- **Linearization & Restriction Theorem (`linearization_readout_bound`, Section 6.3, Eq. `eq:read`)**:
    Under the Section 6.2 filter bounds (`‖A - P‖ ≤ ε`, `‖Tr_anc(A) - I‖ ≤ ε`, `|r - 1| ≤ ε` with
    `ε ≤ 1/4`), low-energy block bound `opNormBoundGen Y w`, and high-energy partial-trace bound
    `opNormBoundGen (Tr_anc((1 - Proj)(A - A²))) η_hi`, we have:
    1. `opNormBoundGen (K - Tr_anc(Y)) (18 * ε * w + 2 * η_hi / B)`
    2. `opNormBoundGen (Y - K ⊗ |ω⟩⟨ω|) (26 * ε * w + 2 * η_hi / B)`
    3. `|E_0(H) - z₀ - E_0(K)| ≤ 26 * ε * w + 2 * η_hi / B`. -/
theorem linearization_readout_bound {N : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α]
    {H : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH : H.IsHermitian)
    {B ε w η_hi : ℝ} (hB : 0 < B) (hε : ε ≤ 1 / 4)
    {ω : α → ℂ} (hω : normSqG ω = 1)
    (hA_P : opNormBoundGen
      (filterA hH B - (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ ketBra ω ω) ε)
    (hptrA : opNormBoundGen (partialTraceRight (filterA hH B) - 1) ε)
    (hr : |filterRatio hH B - 1| ≤ ε)
    (hY_w : opNormBoundGen (lowEnergyProj hH B ε * shiftedHam hH B * lowEnergyProj hH B ε) w)
    (hη_hi : opNormBoundGen
      (partialTraceRight ((1 - lowEnergyProj hH B ε) *
        (filterA hH B - filterA hH B * filterA hH B))) η_hi) :
    let Proj := lowEnergyProj hH B ε
    let Y := Proj * shiftedHam hH B * Proj
    let K := linearizedOp hH B
    opNormBoundGen (K - partialTraceRight Y) (18 * ε * w + 2 * η_hi / B) ∧
    opNormBoundGen (Y - K ⊗ₖ ketBra ω ω) (26 * ε * w + 2 * η_hi / B) ∧
    |matGroundEnergy H - energyShift hH B - matGroundEnergy K| ≤ 26 * ε * w + 2 * η_hi / B := by
  intro Proj Y K
  have hHs := shiftedHam_isHermitian hH B
  have hε_nn : 0 ≤ ε := hA_P.1
  have hw_nn : 0 ≤ w := hY_w.1
  have hη_nn : 0 ≤ η_hi := hη_hi.1
  have hr_ge : 3 / 4 ≤ filterRatio hH B := by linarith [(abs_le.mp hr).1]
  have hr_pos : 0 < filterRatio hH B := by linarith
  set τ := -(Real.log (1 - ε)) / B
  have hspec := low_energy_spectrum_of_filter_approx hHs hB (by linarith : ε < 1 / 2) hω hA_P
  obtain ⟨hSlow_card, hSlow_bounds, hShigh_bounds, _⟩ := hspec
  set S_low := Finset.univ.filter fun i : Fin (2 ^ N) × α => hHs.eigenvalues i ≤ τ
  have hY_func : Y = hermFunGen hHs (fun x => if x ≤ τ then x else 0) := by
    dsimp only [Y, Proj, lowEnergyProj]
    have hHs_id : shiftedHam hH B = hermFunGen hHs id := (hermFunGen_id hHs).symm
    conv_lhs => arg 1; arg 2; rw [hHs_id]
    rw [hermFunGen_mul, hermFunGen_mul]
    congr 1; funext x; split_ifs <;> simp
  have hY_herm : Y.IsHermitian := by rw [hY_func]; exact hermFunGen_isHermitian _ _
  -- Bound each low eigenvalue `|h_i| ≤ w` and `B * |h_i| ≤ (4/3) * ε ≤ 1/3`.
  have hlow_abs_w : ∀ i ∈ S_low, |hHs.eigenvalues i| ≤ w := by
    intro i hi
    have hle : hHs.eigenvalues i ≤ τ := (Finset.mem_filter.mp hi).2
    set U : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ :=
      (hHs.eigenvectorUnitary : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ)
    let v : Fin (2 ^ N) × α → ℂ := fun p => U p i
    have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hHs.eigenvectorUnitary
    have hUv : Uᴴ *ᵥ v = Pi.single i 1 := by
      ext k
      have h := congr_fun (congr_fun hU2 k) i
      simpa [Matrix.mul_apply, mulVec, dotProduct, v, Matrix.one_apply, Pi.single_apply] using h
    have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hHs.eigenvectorUnitary
    have hU' : Uᴴᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hU1
    have hnv : normSqG v = 1 := by
      have h := normSq_unitary_mulVec hU' v
      rw [← h, hUv]; unfold normSqG; simp [Pi.single_apply]
    have hYv : Y *ᵥ v = ((hHs.eigenvalues i : ℝ) : ℂ) • v := by
      rw [hY_func]; unfold hermFunGen
      change (U * Matrix.diagonal (fun k => ((if hHs.eigenvalues k ≤ τ then hHs.eigenvalues k else 0 : ℝ) : ℂ)) * Uᴴ) *ᵥ v = _
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUv]
      have hdiag : Matrix.diagonal (fun k => ((if hHs.eigenvalues k ≤ τ then hHs.eigenvalues k else 0 : ℝ) : ℂ)) *ᵥ Pi.single i 1 =
          ((hHs.eigenvalues i : ℝ) : ℂ) • Pi.single i 1 := by
        ext k; simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hk : k = i
        · subst hk; simp [hle]
        · simp [hk]
      rw [hdiag, Matrix.mulVec_smul]
      apply congrArg (((hHs.eigenvalues i : ℝ) : ℂ) • ·)
      rw [← hUv, Matrix.mulVec_mulVec, hU1, one_mulVec]
    have hray : rayleighG Y v = hHs.eigenvalues i := by
      unfold rayleighG
      rw [hYv, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, normSqG_eq_dotProduct_re, hnv, mul_one]
    have hb := abs_rayleighG_le_of_opNormBoundGen hY_w v
    rwa [hray, hnv, mul_one] at hb
  have hlow_abs_eps : ∀ i ∈ S_low, B * |hHs.eigenvalues i| ≤ (4 / 3) * ε := by
    intro i hi
    obtain ⟨hlo, hhi⟩ := hSlow_bounds i hi
    have hlog1 : Real.log (1 + ε) ≤ ε := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ε)
      linarith
    have hlog2 : -Real.log (1 - ε) ≤ (4 / 3) * ε := by
      have hpos : 0 < 1 - ε := by linarith
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hinv
      have hfrac : (1 - ε)⁻¹ - 1 ≤ (4 / 3) * ε := by
        have h1 : (1 - ε)⁻¹ - 1 = ε / (1 - ε) := by field_simp [hpos.ne']; ring
        rw [h1, div_le_iff₀ hpos]
        nlinarith
      linarith
    have hhi_B : B * hHs.eigenvalues i ≤ (4 / 3) * ε := by
      have h1 := mul_le_mul_of_nonneg_left hhi hB.le
      rw [mul_div_cancel₀ _ hB.ne'] at h1
      linarith
    have hlo_B : -(4 / 3) * ε ≤ B * hHs.eigenvalues i := by
      have h1 := mul_le_mul_of_nonneg_left hlo hB.le
      rw [mul_div_cancel₀ _ hB.ne'] at h1
      linarith
    have hmul_abs : B * |hHs.eigenvalues i| = |B * hHs.eigenvalues i| := by
      rw [abs_mul, abs_of_pos hB]
    have : |B * hHs.eigenvalues i| ≤ (4 / 3) * ε := abs_le.mpr ⟨by linarith, hhi_B⟩
    rwa [← hmul_abs] at this
  -- Step 1: Linearization bound `opNormBoundGen (K - partialTraceRight Y) (18 * ε * w + 2 * η_hi / B)`.
  have hProj_le_2A : ∀ v : Fin (2 ^ N) × α → ℂ, rayleighG Proj v ≤ 2 * rayleighG (filterA hH B) v := by
    intro v
    rw [← rayleighG_real_smul, ← sub_nonneg, ← rayleighG_sub]
    have hdiff : ((2 : ℝ) : ℂ) • filterA hH B - Proj =
        hermFunGen hHs (fun x => 2 * Real.exp (-B * x) - if x ≤ τ then 1 else 0) := by
      unfold filterA Proj lowEnergyProj hermExp hermFunGen
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← sub_mul, ← mul_sub]
      congr 2; ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp [Complex.ofReal_sub, Complex.ofReal_mul]
    rw [hdiff]
    refine hermFunGen_rayleigh_nonneg hHs (fun i => ?_) v
    by_cases hi : hHs.eigenvalues i ≤ τ
    · rw [ite_eq_left hi]
      have himem : i ∈ S_low := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hexp_ge : 1 - ε ≤ Real.exp (-B * hHs.eigenvalues i) := by
        have hhi := (hSlow_bounds i himem).2
        have hmul := mul_le_mul_of_nonneg_left hhi hB.le
        rw [mul_div_cancel₀ _ hB.ne'] at hmul
        rw [← Real.log_le_iff_le_exp (by linarith : 0 < 1 - ε)]
        linarith
      linarith
    · rw [ite_eq_right hi]
      linarith [Real.exp_pos (-B * hHs.eigenvalues i)]
  let Δ_low : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ :=
    hermFunGen hHs (fun x =>
      if x ≤ τ then (Real.exp (-B * x) - Real.exp (-2 * B * x)) / (B * filterRatio hH B) - x
      else 0)
  have hΔ_herm : Δ_low.IsHermitian := hermFunGen_isHermitian _ _
  have hΔ_eq : K - partialTraceRight Y =
      partialTraceRight Δ_low +
      (((B * filterRatio hH B)⁻¹ : ℝ) : ℂ) •
        partialTraceRight ((1 - Proj) * (filterA hH B - filterA hH B * filterA hH B)) := by
    have hsplit_mat : (((B * filterRatio hH B)⁻¹ : ℝ) : ℂ) •
        (filterA hH B - filterA hH B * filterA hH B) - Y =
        Δ_low + (((B * filterRatio hH B)⁻¹ : ℝ) : ℂ) •
          ((1 - Proj) * (filterA hH B - filterA hH B * filterA hH B)) := by
      have hAA : filterA hH B - filterA hH B * filterA hH B =
          hermFunGen hHs (fun x => Real.exp (-B * x) - Real.exp (-2 * B * x)) := by
        unfold filterA hermExp
        rw [hermFunGen_mul]
        unfold hermFunGen
        rw [← sub_mul, ← mul_sub]
        congr 2; ext i j
        simp only [Matrix.sub_apply, Matrix.diagonal_apply]
        split_ifs with hij
        · subst hij
          rw [← Complex.ofReal_sub]; congr 1
          rw [← Real.exp_add]; congr 2; ring
        · simp
      have h1mProj : (1 : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ) - Proj =
          hermFunGen hHs (fun x => if x ≤ τ then 0 else 1) := by
        rw [← hermFunGen_one hHs]
        unfold Proj lowEnergyProj hermFunGen
        rw [← sub_mul, ← mul_sub]
        congr 2; ext i j
        simp only [Matrix.sub_apply, Matrix.diagonal_apply]
        split_ifs <;> simp
      rw [hAA, hY_func, h1mProj, hermFunGen_mul]
      dsimp only [Δ_low]
      unfold hermFunGen
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
        ← sub_mul, ← mul_sub, ← add_mul, ← mul_add]
      congr 2; ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        smul_eq_mul]
      split_ifs with hij hle
      · subst hij
        simp only [zero_mul, Complex.ofReal_zero, mul_zero, add_zero]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_sub]
        congr 1; ring
      · subst hij
        simp only [one_mul, Complex.ofReal_zero, sub_zero, zero_add]
      · simp
    dsimp only [K, linearizedOp]
    rw [← partialTraceRight_smul, ← partialTraceRight_sub, hsplit_mat, partialTraceRight_add,
      partialTraceRight_smul]
  have hΔ_ray : ∀ v : Fin (2 ^ N) × α → ℂ,
      |rayleighG Δ_low v| ≤ (7 * ε * w) * rayleighG Proj v := by
    intro v
    have hcoeff : ∀ i : Fin (2 ^ N) × α,
        |(if hHs.eigenvalues i ≤ τ then
          (Real.exp (-B * hHs.eigenvalues i) - Real.exp (-2 * B * hHs.eigenvalues i)) /
            (B * filterRatio hH B) - hHs.eigenvalues i
        else 0)| ≤ (7 * ε * w) * (if hHs.eigenvalues i ≤ τ then 1 else 0) := by
      intro i
      by_cases hi : hHs.eigenvalues i ≤ τ
      · rw [ite_eq_left hi, ite_eq_left hi, mul_one]
        have himem : i ∈ S_low := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hw_i : |hHs.eigenvalues i| ≤ w := hlow_abs_w i himem
        have hBeps_i : B * |hHs.eigenvalues i| ≤ (4 / 3) * ε := hlow_abs_eps i himem
        have hlin := scalar_linearization_bound hB (le_refl |hHs.eigenvalues i|) (by linarith)
        have hsplit_r : (Real.exp (-B * hHs.eigenvalues i) - Real.exp (-2 * B * hHs.eigenvalues i)) /
            (B * filterRatio hH B) - hHs.eigenvalues i =
            (filterRatio hH B)⁻¹ *
              ((Real.exp (-B * hHs.eigenvalues i) - Real.exp (-2 * B * hHs.eigenvalues i)) / B -
                hHs.eigenvalues i) +
            ((filterRatio hH B)⁻¹ - 1) * hHs.eigenvalues i := by
          field_simp [hB.ne', hr_pos.ne']; ring
        rw [hsplit_r]
        have hinv_le : (filterRatio hH B)⁻¹ ≤ 4 / 3 := by
          rw [inv_le_comm₀ hr_pos (by norm_num)]; linarith
        have hinv_diff : |(filterRatio hH B)⁻¹ - 1| ≤ (4 / 3) * ε := by
          have heq : (filterRatio hH B)⁻¹ - 1 = (1 - filterRatio hH B) / filterRatio hH B := by
            field_simp [hr_pos.ne']
          rw [heq, abs_div, abs_of_pos hr_pos, abs_sub_comm]
          calc |filterRatio hH B - 1| / filterRatio hH B
              ≤ ε / (3 / 4) := div_le_div₀ hε_nn hr (by norm_num) hr_ge
            _ = (4 / 3) * ε := by ring
        have ht1 : |(filterRatio hH B)⁻¹ *
            ((Real.exp (-B * hHs.eigenvalues i) - Real.exp (-2 * B * hHs.eigenvalues i)) / B -
              hHs.eigenvalues i)| ≤ (16 / 3) * ε * w := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
          have hlin2 : |(Real.exp (-B * hHs.eigenvalues i) - Real.exp (-2 * B * hHs.eigenvalues i)) / B -
              hHs.eigenvalues i| ≤ 4 * ε * w := by
            calc |(Real.exp (-B * hHs.eigenvalues i) - Real.exp (-2 * B * hHs.eigenvalues i)) / B -
                    hHs.eigenvalues i|
                ≤ 3 * B * |hHs.eigenvalues i| ^ 2 := hlin
              _ = 3 * (B * |hHs.eigenvalues i|) * |hHs.eigenvalues i| := by ring
              _ ≤ 3 * ((4 / 3) * ε) * w := by
                  have h1 : 3 * (B * |hHs.eigenvalues i|) ≤ 3 * ((4 / 3) * ε) := by linarith
                  exact mul_le_mul h1 hw_i (abs_nonneg _) (by positivity)
              _ = 4 * ε * w := by ring
          calc (filterRatio hH B)⁻¹ *
                |(Real.exp (-B * hHs.eigenvalues i) - Real.exp (-2 * B * hHs.eigenvalues i)) / B -
                  hHs.eigenvalues i|
              ≤ (4 / 3) * (4 * ε * w) := mul_le_mul hinv_le hlin2 (abs_nonneg _) (by norm_num)
            _ = (16 / 3) * ε * w := by ring
        have ht2 : |((filterRatio hH B)⁻¹ - 1) * hHs.eigenvalues i| ≤ (4 / 3) * ε * w := by
          rw [abs_mul]
          calc |(filterRatio hH B)⁻¹ - 1| * |hHs.eigenvalues i|
              ≤ ((4 / 3) * ε) * w := mul_le_mul hinv_diff hw_i (abs_nonneg _) (by positivity)
            _ = (4 / 3) * ε * w := by ring
        calc |(filterRatio hH B)⁻¹ *
                ((Real.exp (-B * hHs.eigenvalues i) - Real.exp (-2 * B * hHs.eigenvalues i)) / B -
                  hHs.eigenvalues i) +
              ((filterRatio hH B)⁻¹ - 1) * hHs.eigenvalues i|
            ≤ |(filterRatio hH B)⁻¹ *
                ((Real.exp (-B * hHs.eigenvalues i) - Real.exp (-2 * B * hHs.eigenvalues i)) / B -
                  hHs.eigenvalues i)| +
              |((filterRatio hH B)⁻¹ - 1) * hHs.eigenvalues i| := abs_add_le _ _
          _ ≤ (16 / 3) * ε * w + (4 / 3) * ε * w := add_le_add ht1 ht2
          _ ≤ 7 * ε * w := by nlinarith [mul_nonneg hε_nn hw_nn]
      · rw [ite_eq_right hi, ite_eq_right hi, abs_zero, mul_zero]
    -- Convert pointwise eigenvalue bound to Rayleigh bound!
    rw [abs_le]
    have hpos_m : ∀ (s : ℝ), s = 1 ∨ s = -1 →
        0 ≤ rayleighG (hermFunGen hHs (fun x =>
          (7 * ε * w) * (if x ≤ τ then 1 else 0) -
            s * (if x ≤ τ then (Real.exp (-B * x) - Real.exp (-2 * B * x)) /
              (B * filterRatio hH B) - x else 0))) v := by
      intro s hs
      refine hermFunGen_rayleigh_nonneg hHs (fun i => ?_) v
      have hc := hcoeff i
      rcases hs with rfl | rfl
      · linarith [(abs_le.mp hc).2]
      · linarith [(abs_le.mp hc).1]
    have heq_pos : hermFunGen hHs (fun x =>
        (7 * ε * w) * (if x ≤ τ then 1 else 0) -
          1 * (if x ≤ τ then (Real.exp (-B * x) - Real.exp (-2 * B * x)) /
            (B * filterRatio hH B) - x else 0)) =
        ((7 * ε * w : ℝ) : ℂ) • Proj - Δ_low := by
      unfold Proj lowEnergyProj Δ_low hermFunGen
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← sub_mul, ← mul_sub]
      congr 2; ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp [Complex.ofReal_sub, Complex.ofReal_mul]
    have heq_neg : hermFunGen hHs (fun x =>
        (7 * ε * w) * (if x ≤ τ then 1 else 0) -
          (-1) * (if x ≤ τ then (Real.exp (-B * x) - Real.exp (-2 * B * x)) /
            (B * filterRatio hH B) - x else 0)) =
        ((7 * ε * w : ℝ) : ℂ) • Proj + Δ_low := by
      unfold Proj lowEnergyProj Δ_low hermFunGen
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← add_mul, ← mul_add]
      congr 2; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs
      · simp [Complex.ofReal_sub, Complex.ofReal_mul]; ring
      · simp
      · simp
    have h1 := hpos_m 1 (Or.inl rfl)
    have h2 := hpos_m (-1) (Or.inr rfl)
    rw [heq_pos, rayleighG_sub, rayleighG_real_smul] at h1
    rw [heq_neg, rayleighG_add, rayleighG_real_smul] at h2
    exact ⟨by linarith, by linarith⟩
  have hptrΔ_op : opNormBoundGen (partialTraceRight Δ_low) (18 * ε * w) := by
    refine opNormBoundGen_of_herm_rayleigh (partialTraceRight_isHermitian hΔ_herm) (by positivity) fun x => ?_
    have h1 : ∀ v, |rayleighG Δ_low v| ≤ rayleighG (((14 * ε * w : ℝ) : ℂ) • filterA hH B) v := fun v => by
      rw [rayleighG_real_smul]
      have h2 := hProj_le_2A v
      have h3 := hΔ_ray v
      nlinarith [mul_nonneg hε_nn hw_nn]
    have h2 := partialTraceRight_rayleigh_abs_le h1 x
    rw [partialTraceRight_smul, rayleighG_real_smul] at h2
    have hptrA_ub : rayleighG (partialTraceRight (filterA hH B)) x ≤ (5 / 4) * normSqG x := by
      have hb := abs_rayleighG_le_of_opNormBoundGen hptrA x
      rw [rayleighG_sub, rayleighG_one] at hb
      have hle := (abs_le.mp hb).2
      nlinarith [normSqG_nonneg x]
    calc |rayleighG (partialTraceRight Δ_low) x|
        ≤ 14 * ε * w * rayleighG (partialTraceRight (filterA hH B)) x := h2
      _ ≤ 14 * ε * w * ((5 / 4) * normSqG x) :=
          mul_le_mul_of_nonneg_left hptrA_ub (by positivity)
      _ ≤ 18 * ε * w * normSqG x := by nlinarith [mul_nonneg hε_nn hw_nn, normSqG_nonneg x]
  have hhi_op : opNormBoundGen
      ((((B * filterRatio hH B)⁻¹ : ℝ) : ℂ) •
        partialTraceRight ((1 - Proj) * (filterA hH B - filterA hH B * filterA hH B)))
      (2 * η_hi / B) := by
    have hsmul := opNormBoundGen_smul (((B * filterRatio hH B)⁻¹ : ℝ) : ℂ) hη_hi
    refine opNormBoundGen_mono hsmul ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hB hr_pos))]
    have hle : (B * filterRatio hH B)⁻¹ ≤ 2 / B := by
      rw [inv_le_iff_one_le_mul₀ (mul_pos hB hr_pos)]
      have : 2 / B * (B * filterRatio hH B) = 2 * filterRatio hH B := by field_simp [hB.ne']
      rw [this]; linarith
    calc (B * filterRatio hH B)⁻¹ * η_hi ≤ (2 / B) * η_hi := mul_le_mul_of_nonneg_right hle hη_nn
      _ = 2 * η_hi / B := by ring
  have hK_ptrY : opNormBoundGen (K - partialTraceRight Y) (18 * ε * w + 2 * η_hi / B) := by
    rw [hΔ_eq]
    exact opNormBoundGen_add hptrΔ_op hhi_op
  -- Step 2: Restriction to `P = 1 ⊗ |ω⟩⟨ω|`.
  set P : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ :=
    (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ ketBra ω ω
  set Q : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ := 1 - P
  have hP_herm : P.IsHermitian := by
    dsimp only [P]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, conjTranspose_one, (ketBra_isHermitian ω).eq]
  have hP_idem : P * P = P := by
    dsimp only [P]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ketBra_mul_self hω]
  have hP_op : opNormBoundGen P 1 := opNormBoundGen_one_kron (opNormBoundGen_ketBra hω)
  have hQ_herm : Q.IsHermitian := by
    dsimp only [Q]; rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one, hP_herm.eq]
  have hQ_idem : Q * Q = Q := by
    dsimp only [Q]; rw [mul_sub, Matrix.mul_one, sub_mul, Matrix.one_mul, hP_idem]; abel
  have hQ_op : opNormBoundGen Q 1 := by
    refine ⟨by norm_num, fun v => ?_⟩
    rw [one_pow, one_mul, ← rayleigh_conjTranspose_mul_self, hQ_herm.eq, hQ_idem]
    dsimp only [Q]
    rw [rayleighG_sub, rayleighG_one]
    have hP_nn : 0 ≤ rayleighG P v := by
      have : P = Pᴴ * P := by rw [hP_herm.eq, hP_idem]
      rw [this, rayleigh_conjTranspose_mul_self]; exact normSqG_nonneg _
    linarith
  have hA_Proj : opNormBoundGen (filterA hH B - Proj) ε := by
    have hdiff : filterA hH B - Proj =
        hermFunGen hHs (fun x => Real.exp (-B * x) - if x ≤ τ then 1 else 0) := by
      unfold filterA Proj lowEnergyProj hermExp hermFunGen
      rw [← sub_mul, ← mul_sub]
      congr 2; ext i j
      simp only [Matrix.sub_apply, Matrix.diagonal_apply]
      split_ifs <;> simp [Complex.ofReal_sub]
    rw [hdiff]
    refine opNormBoundGen_hermFunGen hHs _ hε_nn fun i => ?_
    by_cases hi : hHs.eigenvalues i ≤ τ
    · rw [ite_eq_left hi, abs_le]
      have himem : i ∈ S_low := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      obtain ⟨hlo, hhi⟩ := hSlow_bounds i himem
      have h1 : 1 - ε ≤ Real.exp (-B * hHs.eigenvalues i) := by
        rw [← Real.log_le_iff_le_exp (by linarith : 0 < 1 - ε)]
        have hmul := mul_le_mul_of_nonneg_left hhi hB.le
        rw [mul_div_cancel₀ _ hB.ne'] at hmul; linarith
      have h2 : Real.exp (-B * hHs.eigenvalues i) ≤ 1 + ε := by
        rw [← Real.le_log_iff_exp_le (by linarith : 0 < 1 + ε)]
        have hmul := mul_le_mul_of_nonneg_left hlo hB.le
        rw [mul_div_cancel₀ _ hB.ne'] at hmul; linarith
      exact ⟨by linarith, by linarith⟩
    · rw [ite_eq_right hi, sub_zero, abs_of_pos (Real.exp_pos _)]
      have hnot : i ∉ S_low := fun hm => hi (Finset.mem_filter.mp hm).2
      exact (hShigh_bounds i hnot).1
  have hProj_P : opNormBoundGen (Proj - P) (2 * ε) := by
    have hsplit : Proj - P = -(filterA hH B - Proj) + (filterA hH B - P) := by abel
    rw [hsplit]
    have h := opNormBoundGen_add (opNormBoundGen_neg hA_Proj) hA_P
    simpa [two_mul] using h
  have hQProj_op : opNormBoundGen (Q * Proj) (2 * ε) := by
    have heq : Q * Proj = Q * (Proj - P) := by
      have hQP : Q * P = 0 := by dsimp only [Q]; rw [sub_mul, Matrix.one_mul, hP_idem, sub_self]
      rw [mul_sub, hQP, sub_zero]
    rw [heq]
    simpa only [one_mul] using opNormBoundGen_mul hQ_op hProj_P
  have hProjQ_op : opNormBoundGen (Proj * Q) (2 * ε) := by
    have heq : Proj * Q = (Q * Proj)ᴴ := by
      rw [conjTranspose_mul, (lowEnergyProj_isHermitian hH B ε).eq, hQ_herm.eq]
    rw [heq]
    exact opNormBoundGen_conjTranspose hQProj_op
  have hY_PYP : opNormBoundGen (Y - P * Y * P) (4 * ε * w) := by
    have hProjY : Proj * Y = Y := by
      dsimp only [Y]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, lowEnergyProj_mul_self]
    have hYProj : Y * Proj = Y := by
      dsimp only [Y]; rw [Matrix.mul_assoc, lowEnergyProj_mul_self]
    have hsplit : Y - P * Y * P = (Q * Proj) * Y + P * Y * (Proj * Q) := by
      have h1 : Q = 1 - P := rfl
      rw [Matrix.mul_assoc Q Proj Y, hProjY, ← Matrix.mul_assoc (P * Y) Proj Q,
        Matrix.mul_assoc P Y Proj, hYProj, h1]
      simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [hsplit]
    have ht1 := opNormBoundGen_mul hQProj_op hY_w
    have ht2 := opNormBoundGen_mul (opNormBoundGen_mul hP_op hY_w) hProjQ_op
    have hadd := opNormBoundGen_add ht1 ht2
    refine opNormBoundGen_mono hadd ?_; linarith
  -- Bound `partialTraceRight (Q * Y * Q)`.
  have hptrQAQ_op : opNormBoundGen (partialTraceRight (Q * filterA hH B * Q)) (2 * ε) := by
    have hsplit : partialTraceRight (Q * filterA hH B * Q) =
        (partialTraceRight (filterA hH B) - 1) -
        (partialTraceRight (P * filterA hH B * P) - 1) := by
      have h1 : Q * filterA hH B * Q =
          filterA hH B - P * filterA hH B * P - P * filterA hH B * Q - Q * filterA hH B * P := by
        have hQ : Q = 1 - P := rfl
        rw [hQ]
        generalize filterA hH B = M
        simp only [mul_sub, sub_mul, Matrix.one_mul, Matrix.mul_one]
        abel
      rw [h1, partialTraceRight_sub, partialTraceRight_sub, partialTraceRight_sub,
        partialTraceRight_P_mul_Q_eq_zero hω, partialTraceRight_Q_mul_P_eq_zero hω,
        sub_zero, sub_zero]
      abel
    have hPAP_sub : opNormBoundGen (partialTraceRight (P * filterA hH B * P) - 1) ε := by
      refine opNormBoundGen_of_kron_ketBra hω ?_
      have heq : (partialTraceRight (P * filterA hH B * P) - 1) ⊗ₖ ketBra ω ω =
          P * (filterA hH B - P) * P := by
        have h1 : (partialTraceRight (P * filterA hH B * P) - 1) ⊗ₖ ketBra ω ω =
            partialTraceRight (P * filterA hH B * P) ⊗ₖ ketBra ω ω - P := by
          ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
          simp only [P, Matrix.sub_apply, Matrix.kroneckerMap_apply]; ring
        rw [h1, ← one_kron_ketBra_mul_mul hω (filterA hH B), mul_sub, sub_mul, hP_idem, hP_idem]
      rw [heq]
      simpa only [one_mul, mul_one] using opNormBoundGen_mul (opNormBoundGen_mul hP_op hA_P) hP_op
    rw [hsplit]
    have h := opNormBoundGen_sub hptrA hPAP_sub
    simpa [two_mul] using h
  have hptrQYQ_op : opNormBoundGen (partialTraceRight (Q * Y * Q)) (4 * ε * w) := by
    have hQYQ_herm : (Q * Y * Q).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, hQ_herm.eq, hY_herm.eq]
      simp only [Matrix.mul_assoc]
    have hconj_ray : ∀ {M X : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ},
        M.IsHermitian → ∀ v, rayleighG (M * X * M) v = rayleighG X (M *ᵥ v) := by
      intro M X hM v
      unfold rayleighG; apply congrArg Complex.re
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec]
      conv_lhs => arg 1; rw [← hM.eq]
      rw [← star_mulVec]
    refine opNormBoundGen_of_herm_rayleigh (partialTraceRight_isHermitian hQYQ_herm)
      (by positivity) fun x => ?_
    have hray_le : ∀ v, |rayleighG (Q * Y * Q) v| ≤
        rayleighG (((2 * w : ℝ) : ℂ) • (Q * filterA hH B * Q)) v := fun v => by
      rw [hconj_ray hQ_herm v, rayleighG_real_smul, hconj_ray hQ_herm v]
      have hY_le_Proj : |rayleighG Y (Q *ᵥ v)| ≤ w * rayleighG Proj (Q *ᵥ v) := by
        have hYProj : rayleighG Y (Q *ᵥ v) = rayleighG Y (Proj *ᵥ (Q *ᵥ v)) := by
          have hProjY : Proj * Y * Proj = Y := by
            dsimp only [Y]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, lowEnergyProj_mul_self,
              Matrix.mul_assoc, Matrix.mul_assoc, lowEnergyProj_mul_self, ← Matrix.mul_assoc]
          conv_lhs => rw [← hProjY]
          exact hconj_ray (lowEnergyProj_isHermitian hH B ε) (Q *ᵥ v)
        rw [hYProj]
        have hb := abs_rayleighG_le_of_opNormBoundGen hY_w (Proj *ᵥ (Q *ᵥ v))
        have hnorm : normSqG (Proj *ᵥ (Q *ᵥ v)) = rayleighG Proj (Q *ᵥ v) := by
          rw [← rayleigh_conjTranspose_mul_self, (lowEnergyProj_isHermitian hH B ε).eq,
            lowEnergyProj_mul_self]
        rwa [hnorm] at hb
      have hProj2A := hProj_le_2A (Q *ᵥ v)
      nlinarith
    have h2 := partialTraceRight_rayleigh_abs_le hray_le x
    rw [partialTraceRight_smul, rayleighG_real_smul] at h2
    have h3 := abs_rayleighG_le_of_opNormBoundGen hptrQAQ_op x
    have h3ub : rayleighG (partialTraceRight (Q * filterA hH B * Q)) x ≤ 2 * ε * normSqG x :=
      (abs_le.mp h3).2
    calc |rayleighG (partialTraceRight (Q * Y * Q)) x|
        ≤ 2 * w * rayleighG (partialTraceRight (Q * filterA hH B * Q)) x := h2
      _ ≤ 2 * w * (2 * ε * normSqG x) := mul_le_mul_of_nonneg_left h3ub (by positivity)
      _ = 4 * ε * w * normSqG x := by ring
  have hY_K : opNormBoundGen (Y - K ⊗ₖ ketBra ω ω) (26 * ε * w + 2 * η_hi / B) := by
    have hptrY_split : partialTraceRight (P * Y * P) - partialTraceRight Y =
        -partialTraceRight (Q * Y * Q) := by
      have hY_decomp : Y = P * Y * P + Q * Y * Q + P * Y * Q + Q * Y * P := by
        have hQ : Q = 1 - P := rfl
        rw [hQ]
        generalize Y = M
        simp only [mul_sub, sub_mul, Matrix.one_mul, Matrix.mul_one]
        abel
      conv_lhs => arg 2; rw [hY_decomp]
      rw [partialTraceRight_add, partialTraceRight_add, partialTraceRight_add,
        partialTraceRight_P_mul_Q_eq_zero hω, partialTraceRight_Q_mul_P_eq_zero hω]
      abel
    have hdecomp : Y - K ⊗ₖ ketBra ω ω =
        (Y - P * Y * P) +
        ((-partialTraceRight (Q * Y * Q)) ⊗ₖ ketBra ω ω) +
        ((-(K - partialTraceRight Y)) ⊗ₖ ketBra ω ω) := by
      have hPYP : P * Y * P = partialTraceRight (P * Y * P) ⊗ₖ ketBra ω ω :=
        one_kron_ketBra_mul_mul hω Y
      have h1 : (-partialTraceRight (Q * Y * Q)) ⊗ₖ ketBra ω ω =
          (partialTraceRight (P * Y * P) - partialTraceRight Y) ⊗ₖ ketBra ω ω := by
        rw [hptrY_split]
      rw [h1]
      ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
      have hPYP_e := congr_fun (congr_fun hPYP (i₁, a₁)) (i₂, a₂)
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.kroneckerMap_apply] at hPYP_e ⊢
      rw [hPYP_e]; ring
    rw [hdecomp]
    have ht2 : opNormBoundGen ((-partialTraceRight (Q * Y * Q)) ⊗ₖ ketBra ω ω) (4 * ε * w) := by
      simpa only [mul_one] using
        opNormBoundGen_kron (opNormBoundGen_neg hptrQYQ_op) (opNormBoundGen_ketBra hω)
    have ht3 : opNormBoundGen ((-(K - partialTraceRight Y)) ⊗ₖ ketBra ω ω)
        (18 * ε * w + 2 * η_hi / B) := by
      simpa only [mul_one] using
        opNormBoundGen_kron (opNormBoundGen_neg hK_ptrY) (opNormBoundGen_ketBra hω)
    refine opNormBoundGen_mono (opNormBoundGen_add (opNormBoundGen_add hY_PYP ht2) ht3) ?_
    linarith
  -- Step 3: Ground-energy bound `|E_0(H) - z₀ - E_0(K)| ≤ 26 * ε * w + 2 * η_hi / B`.
  have hE_bound : |matGroundEnergy H - energyShift hH B - matGroundEnergy K| ≤
      26 * ε * w + 2 * η_hi / B := by
    have hEK_le0 : matGroundEnergy K ≤ 0 := by
      refine matGroundEnergy_trace_zero_nonpos (linearizedOp_isHermitian hH B) ?_
      rw [linearizedOp_trace_zero hH hB, Complex.zero_re]
    have hEK_kron : matGroundEnergy (K ⊗ₖ ketBra ω ω) = matGroundEnergy K :=
      matGroundEnergy_kron_ketBra_of_nonpos (linearizedOp_isHermitian hH B) hEK_le0 hω
    have hEHs_le0 : matGroundEnergy (shiftedHam hH B) ≤ 0 := by
      unfold shiftedHam
      rw [matGroundEnergy_sub_scalar]
      linarith [energyShift_ge_matGroundEnergy hH hB]
    have hEY_eq : matGroundEnergy Y = matGroundEnergy H - energyShift hH B := by
      have hHs_eq : matGroundEnergy (shiftedHam hH B) = matGroundEnergy H - energyShift hH B :=
        matGroundEnergy_sub_scalar H (energyShift hH B)
      rw [← hHs_eq]
      obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_matGroundEnergy_gen hHs
      have hi₀_low : hHs.eigenvalues i₀ ≤ τ := by
        by_contra hnot
        have hnot_mem : i₀ ∉ S_low := fun hm => hnot (Finset.mem_filter.mp hm).2
        have hne : S_low.Nonempty := Finset.card_pos.mp (by rw [hSlow_card]; exact pow_pos (by norm_num) N)
        obtain ⟨j₀, hj₀⟩ := hne
        have hj_lt : hHs.eigenvalues j₀ < hHs.eigenvalues i₀ := by
          have hj_le := (Finset.mem_filter.mp hj₀).2
          have hi_ge := (hShigh_bounds i₀ hnot_mem).2
          have hε_pos : 0 < ε := lt_of_lt_of_le (Real.exp_pos _) (hShigh_bounds i₀ hnot_mem).1
          have hlog_lt : Real.log ε < Real.log (1 - ε) := Real.log_lt_log hε_pos (by linarith)
          have hdiv_lt : -(Real.log (1 - ε)) / B < -(Real.log ε) / B := by
            rw [div_lt_div_iff_of_pos_right hB]; linarith
          linarith
        have hle_j := matGroundEnergy_le_eigenvalue_gen hHs j₀
        linarith
      refine le_antisymm ?_ ?_
      · -- Upper bound: eigenvector `i₀` gives `rayleighG Y v₀ = hHs.eigenvalues i₀`.
        set U : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ :=
          (hHs.eigenvectorUnitary : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ)
        let v₀ : Fin (2 ^ N) × α → ℂ := fun p => U p i₀
        have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hHs.eigenvectorUnitary
        have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hHs.eigenvectorUnitary
        have hUv₀ : Uᴴ *ᵥ v₀ = Pi.single i₀ 1 := by
          ext k
          have h := congr_fun (congr_fun hU2 k) i₀
          simpa [Matrix.mul_apply, mulVec, dotProduct, v₀, Matrix.one_apply, Pi.single_apply] using h
        have hU' : Uᴴᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hU1
        have hnv₀ : normSqG v₀ = 1 := by
          have h := normSq_unitary_mulVec hU' v₀
          rw [← h, hUv₀]; unfold normSqG; simp [Pi.single_apply]
        have hYv₀ : Y *ᵥ v₀ = ((hHs.eigenvalues i₀ : ℝ) : ℂ) • v₀ := by
          rw [hY_func]; unfold hermFunGen
          change (U * Matrix.diagonal (fun k => ((if hHs.eigenvalues k ≤ τ then hHs.eigenvalues k else 0 : ℝ) : ℂ)) * Uᴴ) *ᵥ v₀ = _
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUv₀]
          have hdiag : Matrix.diagonal (fun k => ((if hHs.eigenvalues k ≤ τ then hHs.eigenvalues k else 0 : ℝ) : ℂ)) *ᵥ Pi.single i₀ 1 =
              ((hHs.eigenvalues i₀ : ℝ) : ℂ) • Pi.single i₀ 1 := by
            ext k; simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
            by_cases hk : k = i₀
            · subst hk; simp [hi₀_low]
            · simp [hk]
          rw [hdiag, Matrix.mulVec_smul]
          apply congrArg (((hHs.eigenvalues i₀ : ℝ) : ℂ) • ·)
          rw [← hUv₀, Matrix.mulVec_mulVec, hU1, one_mulVec]
        have hray : rayleighG Y v₀ = matGroundEnergy (shiftedHam hH B) := by
          rw [← hi₀]; unfold rayleighG
          rw [hYv₀, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, normSqG_eq_dotProduct_re, hnv₀, mul_one]
        rw [← hray]
        exact matGroundEnergy_le_rayleighG Y hnv₀
      · -- Lower bound: every eigenvalue of `Y` is either `hHs.eigenvalues k ≥ E_0(Hs)` or `0 ≥ E_0(Hs)`.
        obtain ⟨i₁, hi₁⟩ := exists_eigenvalue_eq_matGroundEnergy_gen hY_herm
        rw [← hi₁]
        set UY : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ :=
          (hY_herm.eigenvectorUnitary : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ)
        let v₁ : Fin (2 ^ N) × α → ℂ := fun p => UY p i₁
        have hUY1 : UY * UYᴴ = 1 := Unitary.coe_mul_star_self hY_herm.eigenvectorUnitary
        have hUY2 : UYᴴ * UY = 1 := Unitary.coe_star_mul_self hY_herm.eigenvectorUnitary
        have hUYv₁ : UYᴴ *ᵥ v₁ = Pi.single i₁ 1 := by
          ext k
          have h := congr_fun (congr_fun hUY2 k) i₁
          simpa [Matrix.mul_apply, mulVec, dotProduct, v₁, Matrix.one_apply, Pi.single_apply] using h
        have hUY' : UYᴴᴴ * UYᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hUY1
        have hnv₁ : normSqG v₁ = 1 := by
          have h := normSq_unitary_mulVec hUY' v₁
          rw [← h, hUYv₁]; unfold normSqG; simp [Pi.single_apply]
        obtain ⟨hrY, _⟩ := herm_rayleigh_eigenvector hY_herm v₁
        have hrv₁ : rayleighG Y v₁ = hY_herm.eigenvalues i₁ := by
          unfold rayleighG; rw [hrY]
          change ∑ k, hY_herm.eigenvalues k * Complex.normSq ((UYᴴ *ᵥ v₁) k) = hY_herm.eigenvalues i₁
          rw [hUYv₁]; simp [Pi.single_apply]
        rw [← hrv₁]
        have hge_E : 0 ≤ rayleighG (Y - ((matGroundEnergy (shiftedHam hH B) : ℝ) : ℂ) • 1) v₁ := by
          have hdiff : Y - ((matGroundEnergy (shiftedHam hH B) : ℝ) : ℂ) • 1 =
              hermFunGen hHs (fun x => (if x ≤ τ then x else 0) - matGroundEnergy (shiftedHam hH B)) := by
            rw [hY_func, ← hermFunGen_one hHs]
            unfold hermFunGen
            rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← sub_mul, ← mul_sub]
            congr 2; ext i j
            simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
            split_ifs <;> simp [Complex.ofReal_sub]
          rw [hdiff]
          refine hermFunGen_rayleigh_nonneg hHs (fun k => ?_) v₁
          by_cases hk : hHs.eigenvalues k ≤ τ
          · rw [ite_eq_left hk]; linarith [matGroundEnergy_le_eigenvalue_gen hHs k]
          · rw [ite_eq_right hk]; linarith
        rw [rayleighG_sub, rayleighG_real_smul, rayleighG_one, hnv₁, mul_one] at hge_E
        linarith
    have hweyl := weyl_groundEnergy_perturbation (A := Y) (B := K ⊗ₖ ketBra ω ω)
      (ε := 26 * ε * w + 2 * η_hi / B)
      ⟨hY_K.1, fun v => abs_rayleighG_le_of_opNormBoundGen hY_K v⟩
    rwa [hEY_eq, hEK_kron] at hweyl
  exact ⟨hK_ptrY, hY_K, hE_bound⟩

/-- **Self-Consistent Bound on `‖Y‖` (`linearization_self_consistent_Y_bound`, Section 6.3)**:
    Under the same hypotheses with `ε ≤ 1 / 52` and `opNormBoundGen K M_K`,
    the low-energy block `Y = Proj (H - z₀ I) Proj` satisfies `opNormBoundGen Y (2 * M_K + 4 * η_hi / B)`. -/
theorem linearization_self_consistent_Y_bound {N : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α]
    {H : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH : H.IsHermitian)
    {B ε M_K η_hi : ℝ} (hB : 0 < B) (hε : ε ≤ 1 / 52)
    {ω : α → ℂ} (hω : normSqG ω = 1)
    (hA_P : opNormBoundGen
      (filterA hH B - (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ ketBra ω ω) ε)
    (hptrA : opNormBoundGen (partialTraceRight (filterA hH B) - 1) ε)
    (hr : |filterRatio hH B - 1| ≤ ε)
    (hK_M : opNormBoundGen (linearizedOp hH B) M_K)
    (hη_hi : opNormBoundGen
      (partialTraceRight ((1 - lowEnergyProj hH B ε) *
        (filterA hH B - filterA hH B * filterA hH B))) η_hi) :
    opNormBoundGen (lowEnergyProj hH B ε * shiftedHam hH B * lowEnergyProj hH B ε)
      (2 * M_K + 4 * η_hi / B) := by
  set Proj := lowEnergyProj hH B ε
  set Y := Proj * shiftedHam hH B * Proj
  set K := linearizedOp hH B
  have hHs := shiftedHam_isHermitian hH B
  set τ := -(Real.log (1 - ε)) / B
  have hY_func : Y = hermFunGen hHs (fun x => if x ≤ τ then x else 0) := by
    dsimp only [Y, Proj, lowEnergyProj]
    have hHs_id : shiftedHam hH B = hermFunGen hHs id := (hermFunGen_id hHs).symm
    conv_lhs => arg 1; arg 2; rw [hHs_id]
    rw [hermFunGen_mul, hermFunGen_mul]
    congr 1; funext x; split_ifs <;> simp
  have hY_herm : Y.IsHermitian := by rw [hY_func]; exact hermFunGen_isHermitian _ _
  have hne : (Finset.univ : Finset (Fin (2 ^ N) × α)).Nonempty := Finset.univ_nonempty
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => |hY_herm.eigenvalues i|) hne
  set w₀ := |hY_herm.eigenvalues i₀|
  have hY_w₀ : opNormBoundGen Y w₀ := by
    rw [← hermFunGen_id hY_herm]
    exact opNormBoundGen_hermFunGen hY_herm id (abs_nonneg _) fun i => hi₀_max i (Finset.mem_univ i)
  have hread := linearization_readout_bound hH hB (by linarith : ε ≤ 1 / 4) hω hA_P hptrA hr hY_w₀ hη_hi
  have hY_K : opNormBoundGen (Y - K ⊗ₖ ketBra ω ω) (26 * ε * w₀ + 2 * η_hi / B) := hread.2.1
  have hK_kron : opNormBoundGen (K ⊗ₖ ketBra ω ω) M_K := by
    simpa only [mul_one] using opNormBoundGen_kron hK_M (opNormBoundGen_ketBra hω)
  have hY_ub : opNormBoundGen Y (M_K + (26 * ε * w₀ + 2 * η_hi / B)) := by
    have hsplit : Y = K ⊗ₖ ketBra ω ω + (Y - K ⊗ₖ ketBra ω ω) := by abel
    rw [hsplit]
    exact opNormBoundGen_add hK_kron hY_K
  have hw₀_le : w₀ ≤ M_K + (26 * ε * w₀ + 2 * η_hi / B) :=
    opNormBoundGen_herm_eigenvalue_le hY_herm hY_ub i₀
  have hw₀_bound : w₀ ≤ 2 * M_K + 4 * η_hi / B := by
    have hε_nn : 0 ≤ ε := hA_P.1
    have hw₀_nn : 0 ≤ w₀ := abs_nonneg _
    simp only [mul_div_assoc] at hw₀_le ⊢
    nlinarith
  exact opNormBoundGen_mono hY_w₀ hw₀_bound

/-! ### Isolated Pair Readout (Section 6.3, Eq. `eq:pair-k`) -/

/-- **Isolated Pair Readout (`isolated_pair_K_bound`, Section 6.3, Eq. `eq:pair-k`)**:
    For `N = 2`, if `K = κ • (s₀ · s₁)` and `H` has singlet low energy `E_s` and triplet low
    energy `E_t` on the low-energy subspace `Proj` (with `J_m = E_t - E_s`), then for `ε ≤ 1 / 168`:
    - `|κ - J_m| ≤ 168 * ε * |J_m| + 12 * η_hi / B`
    - `opNormBoundGen (K - J_m • (s₀ · s₁)) (126 * ε * |J_m| + 9 * η_hi / B)`. -/
theorem isolated_pair_K_bound {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α]
    {H : Matrix (Fin (2 ^ 2) × α) (Fin (2 ^ 2) × α) ℂ} (hH : H.IsHermitian)
    {B ε κ E_s E_t η_hi : ℝ} (hB : 0 < B) (hε : ε ≤ 1 / 168)
    {ω : α → ℂ} (hω : normSqG ω = 1)
    (hA_P : opNormBoundGen
      (filterA hH B - (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) ⊗ₖ ketBra ω ω) ε)
    (hptrA : opNormBoundGen (partialTraceRight (filterA hH B) - 1) ε)
    (hr : |filterRatio hH B - 1| ≤ ε)
    (hη_hi : opNormBoundGen
      (partialTraceRight ((1 - lowEnergyProj hH B ε) *
        (filterA hH B - filterA hH B * filterA hH B))) η_hi)
    (hK_eq : linearizedOp hH B = ((κ : ℝ) : ℂ) • spinDot 2 ⟨0, by omega⟩ ⟨1, by omega⟩)
    {x_s x_t : Fin (2 ^ 2) → ℂ}
    (hxs_norm : normSqG x_s = 1)
    (hxs_sing : singletProj 2 ⟨0, by omega⟩ ⟨1, by omega⟩ *ᵥ x_s = x_s)
    (hxt_norm : normSqG x_t = 1)
    (hxt_trip : singletProj 2 ⟨0, by omega⟩ ⟨1, by omega⟩ *ᵥ x_t = 0)
    (hEs : H *ᵥ (lowEnergyProj hH B ε *ᵥ kronVec x_s ω) =
      ((E_s : ℝ) : ℂ) • (lowEnergyProj hH B ε *ᵥ kronVec x_s ω))
    (hEt : H *ᵥ (lowEnergyProj hH B ε *ᵥ kronVec x_t ω) =
      ((E_t : ℝ) : ℂ) • (lowEnergyProj hH B ε *ᵥ kronVec x_t ω)) :
    let J_m := E_t - E_s
    |κ - J_m| ≤ 168 * ε * |J_m| + 12 * η_hi / B ∧
    opNormBoundGen
      (linearizedOp hH B - ((J_m : ℝ) : ℂ) • spinDot 2 ⟨0, by omega⟩ ⟨1, by omega⟩)
      (126 * ε * |J_m| + 9 * η_hi / B) := by
  intro J_m
  set s01 := spinDot 2 ⟨0, by omega⟩ ⟨1, by omega⟩
  set Proj := lowEnergyProj hH B ε
  set Y := Proj * shiftedHam hH B * Proj
  set K := linearizedOp hH B
  set z₀ := energyShift hH B
  set P : Matrix (Fin (2 ^ 2) × α) (Fin (2 ^ 2) × α) ℂ :=
    (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) ⊗ₖ ketBra ω ω
  have hε_nn : 0 ≤ ε := hA_P.1
  have hη_nn : 0 ≤ η_hi := hη_hi.1
  have hs01_op : opNormBoundGen s01 (3 / 4) := opNormBound_spinDot 2 (by decide)
  have hK_op : opNormBoundGen K ((3 / 4) * |κ|) := by
    rw [hK_eq]
    have h := opNormBoundGen_smul ((κ : ℝ) : ℂ) hs01_op
    rw [Complex.norm_real, Real.norm_eq_abs, mul_comm] at h
    exact h
  set w := 2 * ((3 / 4) * |κ|) + 4 * η_hi / B
  have hY_w : opNormBoundGen Y w :=
    linearization_self_consistent_Y_bound hH hB (by linarith) hω hA_P hptrA hr hK_op hη_hi
  have hw_nn : 0 ≤ w := hY_w.1
  have hread := linearization_readout_bound hH hB (by linarith) hω hA_P hptrA hr hY_w hη_hi
  have hY_K : opNormBoundGen (Y - K ⊗ₖ ketBra ω ω) (26 * ε * w + 2 * η_hi / B) := hread.2.1
  -- Compute `opNormBoundGen (Proj - P) (2 * ε)` as in `linearization_readout_bound`.
  have hProj_P : opNormBoundGen (Proj - P) (2 * ε) := by
    have hHs := shiftedHam_isHermitian hH B
    set τ := -(Real.log (1 - ε)) / B
    have hspec := low_energy_spectrum_of_filter_approx hHs hB (by linarith : ε < 1 / 2) hω hA_P
    obtain ⟨_, hSlow_bounds, hShigh_bounds, _⟩ := hspec
    have hA_Proj : opNormBoundGen (filterA hH B - Proj) ε := by
      have hdiff : filterA hH B - Proj =
          hermFunGen hHs (fun x => Real.exp (-B * x) - if x ≤ τ then 1 else 0) := by
        unfold filterA Proj lowEnergyProj hermExp hermFunGen
        rw [← sub_mul, ← mul_sub]
        congr 2; ext i j
        simp only [Matrix.sub_apply, Matrix.diagonal_apply]
        split_ifs <;> simp [Complex.ofReal_sub]
      rw [hdiff]
      refine opNormBoundGen_hermFunGen hHs _ hε_nn fun i => ?_
      by_cases hi : hHs.eigenvalues i ≤ τ
      · rw [ite_eq_left hi, abs_le]
        have himem : i ∈ Finset.univ.filter (fun k => hHs.eigenvalues k ≤ τ) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        obtain ⟨hlo, hhi⟩ := hSlow_bounds i himem
        have h1 : 1 - ε ≤ Real.exp (-B * hHs.eigenvalues i) := by
          rw [← Real.log_le_iff_le_exp (by linarith : 0 < 1 - ε)]
          have hmul := mul_le_mul_of_nonneg_left hhi hB.le
          rw [mul_div_cancel₀ _ hB.ne'] at hmul; linarith
        have h2 : Real.exp (-B * hHs.eigenvalues i) ≤ 1 + ε := by
          rw [← Real.le_log_iff_exp_le (by linarith : 0 < 1 + ε)]
          have hmul := mul_le_mul_of_nonneg_left hlo hB.le
          rw [mul_div_cancel₀ _ hB.ne'] at hmul; linarith
        exact ⟨by linarith, by linarith⟩
      · rw [ite_eq_right hi, sub_zero, abs_of_pos (Real.exp_pos _)]
        have hnot : i ∉ Finset.univ.filter (fun k => hHs.eigenvalues k ≤ τ) :=
          fun hm => hi (Finset.mem_filter.mp hm).2
        exact (hShigh_bounds i hnot).1
    have hsplit : Proj - P = -(filterA hH B - Proj) + (filterA hH B - P) := by abel
    rw [hsplit]
    simpa [two_mul] using opNormBoundGen_add (opNormBoundGen_neg hA_Proj) hA_P
  -- Helper: for any unit `x` with `H (Proj (x ⊗ ω)) = E_x (Proj (x ⊗ ω))`,
  -- `|rayleighG Y (x ⊗ ω) - (E_x - z₀)| ≤ 2 * ε * w`.
  have hray_Y_eig : ∀ (x : Fin (2 ^ 2) → ℂ) (E_x : ℝ),
      normSqG x = 1 →
      H *ᵥ (Proj *ᵥ kronVec x ω) = ((E_x : ℝ) : ℂ) • (Proj *ᵥ kronVec x ω) →
      |rayleighG Y (kronVec x ω) - (E_x - z₀)| ≤ 2 * ε * w := by
    intro x E_x hx1 hEx
    set v := kronVec x ω
    have hv1 : normSqG v = 1 := by rw [normSqG_kronVec, hx1, hω, mul_one]
    have hPv : P *ᵥ v = v := by
      dsimp only [P, v]; rw [kron_mulVec_kronVec, Matrix.one_mulVec, ketBra_mulVec]
      have hdot : star ω ⬝ᵥ ω = 1 := by
        have h1 : ∀ a, star (ω a) * ω a = ((Complex.normSq (ω a) : ℝ) : ℂ) := fun a => by
          rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
        simp only [dotProduct, Pi.star_apply]
        simp_rw [h1, ← Complex.ofReal_sum]
        change ((normSqG ω : ℝ) : ℂ) = 1
        rw [hω, Complex.ofReal_one]
      rw [hdot, one_smul]
    have hnormProjv : |normSqG (Proj *ᵥ v) - 1| ≤ 2 * ε := by
      have h1 : normSqG (Proj *ᵥ v) = rayleighG Proj v := by
        rw [← rayleigh_conjTranspose_mul_self, (lowEnergyProj_isHermitian hH B ε).eq,
          lowEnergyProj_mul_self]
      have h2 : rayleighG P v = 1 := by
        unfold rayleighG; rw [hPv, normSqG_eq_dotProduct_re, hv1]
      rw [h1, ← h2, ← rayleighG_sub]
      have hb := abs_rayleighG_le_of_opNormBoundGen hProj_P v
      rwa [hv1, mul_one] at hb
    have hYv : Y *ᵥ v = ((E_x - z₀ : ℝ) : ℂ) • (Proj *ᵥ v) := by
      dsimp only [Y]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hHsProjv : shiftedHam hH B *ᵥ (Proj *ᵥ v) = ((E_x - z₀ : ℝ) : ℂ) • (Proj *ᵥ v) := by
        unfold shiftedHam
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hEx]
        ext p; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub]; ring
      rw [hHsProjv, Matrix.mulVec_smul, Matrix.mulVec_mulVec, lowEnergyProj_mul_self]
    have hYProjv : Y *ᵥ (Proj *ᵥ v) = ((E_x - z₀ : ℝ) : ℂ) • (Proj *ᵥ v) := by
      have hYProj : Y * Proj = Y := by dsimp only [Y]; rw [Matrix.mul_assoc, lowEnergyProj_mul_self]
      rw [Matrix.mulVec_mulVec, hYProj, hYv]
    have hEx_le_w : |E_x - z₀| ≤ w := by
      have hpos : 0 < normSqG (Proj *ᵥ v) := by linarith [(abs_le.mp hnormProjv).1]
      have h2 := hY_w.2 (Proj *ᵥ v)
      rw [hYProjv, normSq_smul, Complex.normSq_ofReal, ← sq, ← sq_abs] at h2
      have hsq : |E_x - z₀| ^ 2 ≤ w ^ 2 := le_of_mul_le_mul_right h2 hpos
      nlinarith [abs_nonneg (E_x - z₀)]
    have hrayY : rayleighG Y v = (E_x - z₀) * normSqG (Proj *ᵥ v) := by
      unfold rayleighG
      rw [hYv, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
      have hdot : (star v ⬝ᵥ (Proj *ᵥ v)).re = normSqG (Proj *ᵥ v) := by
        change rayleighG Proj v = normSqG (Proj *ᵥ v)
        rw [← rayleigh_conjTranspose_mul_self, (lowEnergyProj_isHermitian hH B ε).eq,
          lowEnergyProj_mul_self]
      rw [hdot]
    rw [hrayY]
    have halg : (E_x - z₀) * normSqG (Proj *ᵥ v) - (E_x - z₀) =
        (E_x - z₀) * (normSqG (Proj *ᵥ v) - 1) := by ring
    rw [halg, abs_mul]
    calc |E_x - z₀| * |normSqG (Proj *ᵥ v) - 1|
        ≤ w * (2 * ε) := mul_le_mul hEx_le_w hnormProjv (abs_nonneg _) hw_nn
      _ = 2 * ε * w := by ring
  -- Evaluate `rayleighG (K ⊗ |ω⟩⟨ω|)` on `x_s ⊗ ω` and `x_t ⊗ ω`.
  have hs01_eq : s01 = (((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ)) -
      singletProj 2 ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    have h1 := singletProj_eq_quarter_sub_spinDot 2 (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by decide)
    have hc : ((1 / 4 : ℝ) : ℂ) = (4 : ℂ)⁻¹ := by push_cast; ring
    rw [hc]
    exact eq_sub_of_add_eq (by rw [h1]; abel)
  have hωkb : star ω ⬝ᵥ (ketBra ω ω *ᵥ ω) = 1 := by
    rw [ketBra_mulVec, dotProduct_smul, smul_eq_mul]
    have hdot : star ω ⬝ᵥ ω = 1 := by
      have h1 : ∀ a, star (ω a) * ω a = ((Complex.normSq (ω a) : ℝ) : ℂ) := fun a => by
        rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
      simp only [dotProduct, Pi.star_apply]
      simp_rw [h1, ← Complex.ofReal_sum]
      change ((normSqG ω : ℝ) : ℂ) = 1
      rw [hω, Complex.ofReal_one]
    rw [hdot, mul_one]
  have hK_xs : rayleighG (K ⊗ₖ ketBra ω ω) (kronVec x_s ω) = -(3 / 4) * κ := by
    rw [rayleighG_kron_kronVec, hωkb, mul_one]
    change rayleighG K x_s = -(3 / 4) * κ
    rw [hK_eq, rayleighG_real_smul, hs01_eq, rayleighG_sub, rayleighG_real_smul, rayleighG_one,
      hxs_norm, mul_one]
    have hsing : rayleighG (singletProj 2 ⟨0, by omega⟩ ⟨1, by omega⟩) x_s = 1 := by
      unfold rayleighG; rw [hxs_sing, normSqG_eq_dotProduct_re, hxs_norm]
    rw [hsing]; ring
  have hK_xt : rayleighG (K ⊗ₖ ketBra ω ω) (kronVec x_t ω) = (1 / 4) * κ := by
    rw [rayleighG_kron_kronVec, hωkb, mul_one]
    change rayleighG K x_t = (1 / 4) * κ
    rw [hK_eq, rayleighG_real_smul, hs01_eq, rayleighG_sub, rayleighG_real_smul, rayleighG_one,
      hxt_norm, mul_one]
    have htrip : rayleighG (singletProj 2 ⟨0, by omega⟩ ⟨1, by omega⟩) x_t = 0 := by
      unfold rayleighG; rw [hxt_trip, dotProduct_zero, Complex.zero_re]
    rw [htrip]; ring
  have hdiff_s : |-(3 / 4) * κ - (E_s - z₀)| ≤ 28 * ε * w + 2 * η_hi / B := by
    have h1 := hray_Y_eig x_s E_s hxs_norm hEs
    have h2 := abs_rayleighG_le_of_opNormBoundGen hY_K (kronVec x_s ω)
    rw [rayleighG_sub, hK_xs, normSqG_kronVec, hxs_norm, hω, mul_one, mul_one] at h2
    have htri : |-(3 / 4) * κ - (E_s - z₀)| ≤
        |rayleighG Y (kronVec x_s ω) - -(3 / 4) * κ| +
        |rayleighG Y (kronVec x_s ω) - (E_s - z₀)| := by
      have : -(3 / 4) * κ - (E_s - z₀) =
          -(rayleighG Y (kronVec x_s ω) - -(3 / 4) * κ) +
          (rayleighG Y (kronVec x_s ω) - (E_s - z₀)) := by ring
      rw [this]; exact le_trans (abs_add_le _ _) (by rw [abs_neg])
    linarith
  have hdiff_t : |(1 / 4) * κ - (E_t - z₀)| ≤ 28 * ε * w + 2 * η_hi / B := by
    have h1 := hray_Y_eig x_t E_t hxt_norm hEt
    have h2 := abs_rayleighG_le_of_opNormBoundGen hY_K (kronVec x_t ω)
    rw [rayleighG_sub, hK_xt, normSqG_kronVec, hxt_norm, hω, mul_one, mul_one] at h2
    have htri : |(1 / 4) * κ - (E_t - z₀)| ≤
        |rayleighG Y (kronVec x_t ω) - (1 / 4) * κ| +
        |rayleighG Y (kronVec x_t ω) - (E_t - z₀)| := by
      have : (1 / 4) * κ - (E_t - z₀) =
          -(rayleighG Y (kronVec x_t ω) - (1 / 4) * κ) +
          (rayleighG Y (kronVec x_t ω) - (E_t - z₀)) := by ring
      rw [this]; exact le_trans (abs_add_le _ _) (by rw [abs_neg])
    linarith
  have hκ_raw : |κ - J_m| ≤ 56 * ε * w + 4 * η_hi / B := by
    have halg : κ - J_m = ((1 / 4) * κ - (E_t - z₀)) - (-(3 / 4) * κ - (E_s - z₀)) := by
      dsimp only [J_m]; ring
    rw [halg]
    have htri := abs_sub ((1 / 4) * κ - (E_t - z₀)) (-(3 / 4) * κ - (E_s - z₀))
    simp only [mul_div_assoc] at hdiff_s hdiff_t ⊢
    linarith
  have hκ_bound : |κ - J_m| ≤ 168 * ε * |J_m| + 12 * η_hi / B := by
    have hκ_tri : |κ| ≤ |J_m| + |κ - J_m| := by
      have : κ = J_m + (κ - J_m) := by ring
      calc |κ| = |J_m + (κ - J_m)| := by rw [← this]
        _ ≤ |J_m| + |κ - J_m| := abs_add_le _ _
    have hηB_nn : 0 ≤ η_hi / B := div_nonneg hη_nn hB.le
    dsimp only [w] at hκ_raw
    simp only [mul_div_assoc] at hκ_raw ⊢
    have h84 : 84 * ε * |κ| ≤ 84 * ε * (|J_m| + |κ - J_m|) :=
      mul_le_mul_of_nonneg_left hκ_tri (by positivity)
    have hhalf : 84 * ε * |κ - J_m| ≤ (1 / 2) * |κ - J_m| := by
      nlinarith [abs_nonneg (κ - J_m)]
    have h224 : 224 * ε * (η_hi / B) ≤ 2 * (η_hi / B) := by nlinarith
    linarith
  refine ⟨hκ_bound, ?_⟩
  have hdiff : K - ((J_m : ℝ) : ℂ) • s01 = (((κ - J_m : ℝ) : ℂ)) • s01 := by
    rw [hK_eq, ← sub_smul, ← Complex.ofReal_sub]
  rw [hdiff]
  have hsmul := opNormBoundGen_smul (((κ - J_m : ℝ) : ℂ)) hs01_op
  rw [Complex.norm_real, Real.norm_eq_abs] at hsmul
  refine opNormBoundGen_mono hsmul ?_
  simp only [mul_div_assoc] at hκ_bound ⊢
  linarith

/-! ## Part 3: Streamlined Shift Cluster Expansion, Connected Cancellation & Low-Energy Mean (Section 6.5) -/

/-! ### Boolean Monomials & Möbius Inclusion–Exclusion -/

/-- Multilinear Boolean monomial `∏_{e ∈ U} x_e` (`x_e ∈ {0, 1}`). -/
def boolMonom {E : Type*} (U : Finset E) (x : E → Bool) : ℝ :=
  ∏ e ∈ U, if x e then (1 : ℝ) else 0

lemma boolMonom_empty {E : Type*} (x : E → Bool) : boolMonom (∅ : Finset E) x = 1 := by
  simp [boolMonom]

lemma boolMonom_eq_ite {E : Type*} [DecidableEq E] (U : Finset E) (x : E → Bool) :
    boolMonom U x = if ∀ e ∈ U, x e = true then 1 else 0 := by
  unfold boolMonom
  by_cases h : ∀ e ∈ U, x e = true
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun e he => by simp [h e he]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨e, he, hxe⟩ := h
    have hf : x e = false := Bool.eq_false_iff.mpr hxe
    exact Finset.prod_eq_zero he (by simp [hf])

lemma boolMonom_mul {E : Type*} [DecidableEq E] (U V : Finset E) (x : E → Bool) :
    boolMonom U x * boolMonom V x = boolMonom (U ∪ V) x := by
  rw [boolMonom_eq_ite, boolMonom_eq_ite, boolMonom_eq_ite]
  by_cases hU : ∀ e ∈ U, x e = true
  · by_cases hV : ∀ e ∈ V, x e = true
    · have hUV : ∀ e ∈ U ∪ V, x e = true := fun e he => by
        rcases Finset.mem_union.mp he with h | h
        · exact hU e h
        · exact hV e h
      rw [ite_eq_left hU, ite_eq_left hV, ite_eq_left hUV, mul_one]
    · have hUV : ¬ ∀ e ∈ U ∪ V, x e = true := fun h => hV fun e he => h e (Finset.mem_union_right U he)
      rw [ite_eq_left hU, ite_eq_right hV, ite_eq_right hUV, mul_zero]
  · have hUV : ¬ ∀ e ∈ U ∪ V, x e = true := fun h => hU fun e he => h e (Finset.mem_union_left V he)
    rw [ite_eq_right hU, ite_eq_right hUV, zero_mul]

lemma boolMonom_fin_prod {E : Type*} [DecidableEq E] :
    ∀ {r : ℕ} (f : Fin r → Finset E) (x : E → Bool),
      ∏ a : Fin r, boolMonom (f a) x = boolMonom (Finset.univ.biUnion f) x
  | 0, f, x => by simp [boolMonom_empty]
  | r + 1, f, x => by
    rw [Fin.prod_univ_succ, boolMonom_fin_prod (fun i => f i.succ) x, boolMonom_mul]
    congr 1
    ext e
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact ⟨0, h⟩
      · exact ⟨i.succ, hi⟩
    · rintro ⟨a, ha⟩
      cases a using Fin.cases with
      | zero => exact Or.inl ha
      | succ i => exact Or.inr ⟨i, ha⟩

lemma boolMonom_indicator {E : Type*} [DecidableEq E] (U R : Finset E) :
    boolMonom U (fun e => decide (e ∈ R)) = if U ⊆ R then 1 else 0 := by
  rw [boolMonom_eq_ite]
  have hiff : (∀ e ∈ U, decide (e ∈ R) = true) ↔ U ⊆ R := by
    simp [Finset.subset_iff]
  by_cases h : U ⊆ R
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hm => h (hiff.mp hm)), ite_eq_right h]

lemma abs_boolMonom_le_one {E : Type*} [DecidableEq E] (U : Finset E) (x : E → Bool) :
    |boolMonom U x| ≤ 1 := by
  rw [boolMonom_eq_ite]; split_ifs <;> norm_num

/-- Möbius inclusion–exclusion coefficient `c(S) = ∑_{T ⊆ S} (-1)^{|S| - |T|} z(T)`. -/
def mobiusCoeff {E : Type*} [DecidableEq E] (z : Finset E → ℝ) (S : Finset E) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * z T

private lemma sum_powerset_neg_one_pow {E : Type*} [DecidableEq E] (A : Finset E) :
    ∑ U ∈ A.powerset, (-1 : ℝ) ^ U.card = if A = ∅ then 1 else 0 := by
  have hprod : ∏ _e ∈ A, ((-1 : ℝ) + 1) = ∑ U ∈ A.powerset, (-1 : ℝ) ^ U.card := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun U _ => ?_
    simp only [Finset.prod_const_one, mul_one, Finset.prod_const]
  rw [← hprod]
  simp only [neg_add_cancel, Finset.prod_const]
  by_cases hA : A = ∅
  · subst hA; simp
  · rw [ite_eq_right hA, zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hA))]

private lemma sum_powerset_neg_one_pow_sub {E : Type*} [DecidableEq E] (A : Finset E) :
    ∑ U ∈ A.powerset, (-1 : ℝ) ^ (A.card - U.card) = if A = ∅ then 1 else 0 := by
  have hbij : ∑ U ∈ A.powerset, (-1 : ℝ) ^ (A.card - U.card) =
      ∑ V ∈ A.powerset, (-1 : ℝ) ^ V.card := by
    refine Finset.sum_bij (fun U _ => A \ U) ?_ ?_ ?_ ?_
    · intro U hU; rw [Finset.mem_powerset]; exact Finset.sdiff_subset
    · intro U₁ hU₁ U₂ hU₂ heq
      have h1 : U₁ ⊆ A := Finset.mem_powerset.mp hU₁
      have h2 : U₂ ⊆ A := Finset.mem_powerset.mp hU₂
      rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq]
    · intro V hV
      have hVA : V ⊆ A := Finset.mem_powerset.mp hV
      exact ⟨A \ V, Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hVA⟩
    · intro U hU
      have hUA : U ⊆ A := Finset.mem_powerset.mp hU
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUA]
  rw [hbij, sum_powerset_neg_one_pow]

/-- **Exact Möbius Inversion (`mobius_inversion`)**:
    For every `z : Finset E → ℝ` and every `R : Finset E`,
    `z R = ∑ S ∈ R.powerset, mobiusCoeff z S`. -/
theorem mobius_inversion {E : Type*} [DecidableEq E] (z : Finset E → ℝ) (R : Finset E) :
    z R = ∑ S ∈ R.powerset, mobiusCoeff z S := by
  unfold mobiusCoeff
  have hswap : ∑ S ∈ R.powerset, ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * z T =
      ∑ T ∈ R.powerset, (∑ S ∈ R.powerset.filter (fun S => T ⊆ S), (-1 : ℝ) ^ (S.card - T.card)) * z T := by
    have h1 : ∀ S ∈ R.powerset,
        ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * z T =
        ∑ T ∈ R.powerset, if T ⊆ S then (-1 : ℝ) ^ (S.card - T.card) * z T else 0 := by
      intro S hS
      have hSR : S ⊆ R := Finset.mem_powerset.mp hS
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext T
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.trans hSR, h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_filter]
  rw [hswap]
  have hinner : ∀ T ∈ R.powerset,
      ∑ S ∈ R.powerset.filter (fun S => T ⊆ S), (-1 : ℝ) ^ (S.card - T.card) =
      if T = R then 1 else 0 := by
    intro T hT
    have hTR : T ⊆ R := Finset.mem_powerset.mp hT
    have hbij : ∑ S ∈ R.powerset.filter (fun S => T ⊆ S), (-1 : ℝ) ^ (S.card - T.card) =
        ∑ U ∈ (R \ T).powerset, (-1 : ℝ) ^ U.card := by
      refine Finset.sum_bij (fun S _ => S \ T) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) (le_refl T)
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 : T ⊆ S₁ := (Finset.mem_filter.mp hS₁).2
        have h2 : T ⊆ S₂ := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
      · intro U hU
        have hU' : U ⊆ R \ T := Finset.mem_powerset.mp hU
        have hdisj : Disjoint T U := Finset.disjoint_of_subset_right hU' disjoint_sdiff_self_right
        refine ⟨T ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_left⟩, ?_⟩
        · exact Finset.union_subset hTR (hU'.trans Finset.sdiff_subset)
        · rw [Finset.union_sdiff_cancel_left hdisj]
      · intro S hS
        have hTS : T ⊆ S := (Finset.mem_filter.mp hS).2
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS]
    rw [hbij, sum_powerset_neg_one_pow]
    have hiff : R \ T = ∅ ↔ T = R := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Finset.Subset.antisymm hTR h, fun h => by rw [h]⟩
    by_cases h : T = R
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hm => h (hiff.mp hm)), ite_eq_right h]
  rw [Finset.sum_congr rfl fun T hT => by rw [hinner T hT]]
  rw [Finset.sum_eq_single R]
  · simp
  · intro T _ hTR; simp [hTR]
  · intro hm; exact absurd (Finset.mem_powerset.mpr (le_refl R)) hm

/-- **Uniqueness of Möbius Coefficients (`mobius_coeff_eq`)**:
    If `z R = ∑ S ∈ R.powerset, c S` for all `R`, then `c S = mobiusCoeff z S` for all `S`. -/
theorem mobius_coeff_eq {E : Type*} [DecidableEq E]
    (z c : Finset E → ℝ) (hz : ∀ R : Finset E, z R = ∑ S ∈ R.powerset, c S)
    (S : Finset E) :
    c S = mobiusCoeff z S := by
  unfold mobiusCoeff
  simp_rw [hz]
  have hswap : ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * ∑ U ∈ T.powerset, c U =
      ∑ U ∈ S.powerset, (∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (S.card - T.card)) * c U := by
    have h1 : ∀ T ∈ S.powerset,
        (-1 : ℝ) ^ (S.card - T.card) * ∑ U ∈ T.powerset, c U =
        ∑ U ∈ S.powerset, if U ⊆ T then (-1 : ℝ) ^ (S.card - T.card) * c U else 0 := by
      intro T hT
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext U
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.trans hTS, h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_filter]
  rw [hswap]
  have hinner : ∀ U ∈ S.powerset,
      ∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (S.card - T.card) =
      if U = S then 1 else 0 := by
    intro U hU
    have hUS : U ⊆ S := Finset.mem_powerset.mp hU
    have hbij : ∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (S.card - T.card) =
        ∑ V ∈ (S \ U).powerset, (-1 : ℝ) ^ V.card := by
      refine Finset.sum_bij (fun T _ => S \ T) ?_ ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff (le_refl S) (Finset.mem_filter.mp hT).2
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 : T₁ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1
        have h2 : T₂ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1
        rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq]
      · intro V hV
        have hV' : V ⊆ S \ U := Finset.mem_powerset.mp hV
        have hVS : V ⊆ S := hV'.trans Finset.sdiff_subset
        refine ⟨S \ V, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩,
          Finset.sdiff_sdiff_eq_self hVS⟩
        intro e he
        rw [Finset.mem_sdiff]
        exact ⟨hUS he, fun heV => (Finset.mem_sdiff.mp (hV' heV)).2 he⟩
      · intro T hT
        have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS]
    rw [hbij, sum_powerset_neg_one_pow]
    have hiff : S \ U = ∅ ↔ U = S := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Finset.Subset.antisymm hUS h, fun h => by rw [h]⟩
    by_cases h : U = S
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hm => h (hiff.mp hm)), ite_eq_right h]
  rw [Finset.sum_congr rfl fun U hU => by rw [hinner U hU]]
  rw [Finset.sum_eq_single S]
  · simp
  · intro U _ hUS; simp [hUS]
  · intro hm; exact absurd (Finset.mem_powerset.mpr (le_refl S)) hm

lemma multilinear_coeff_eq_mobius {E : Type*} [Fintype E] [DecidableEq E]
    (f : (E → Bool) → ℝ) (c : Finset E → ℝ)
    (hf : ∀ x : E → Bool, f x = ∑ S : Finset E, c S * boolMonom S x)
    (S : Finset E) :
    c S = mobiusCoeff (fun T => f (fun e => decide (e ∈ T))) S := by
  refine mobius_coeff_eq (fun T => f (fun e => decide (e ∈ T))) c (fun R => ?_) S
  rw [hf]
  simp_rw [boolMonom_indicator, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext T; simp [Finset.mem_powerset]

/-- **Exact Disconnected-Set Cancellation (`mobius_coeff_disconnected_zero`, Section 6.5)**:
    If `S = S₁ ∪ S₂` with `S₁, S₂` disjoint and nonempty, and `z` is additive across `(S₁, S₂)`
    (`z(T₁ ∪ T₂) + z(∅) = z(T₁) + z(T₂)` for all `T₁ ⊆ S₁, T₂ ⊆ S₂`), then `mobiusCoeff z S = 0`. -/
theorem mobius_coeff_disconnected_zero {E : Type*} [DecidableEq E]
    (z : Finset E → ℝ) {S S₁ S₂ : Finset E}
    (hdisj : Disjoint S₁ S₂) (h1 : S₁.Nonempty) (h2 : S₂.Nonempty) (hS : S = S₁ ∪ S₂)
    (hadd : ∀ T₁ ⊆ S₁, ∀ T₂ ⊆ S₂, z (T₁ ∪ T₂) + z ∅ = z T₁ + z T₂) :
    mobiusCoeff z S = 0 := by
  subst hS
  unfold mobiusCoeff
  have hbij : ∑ T ∈ (S₁ ∪ S₂).powerset, (-1 : ℝ) ^ ((S₁ ∪ S₂).card - T.card) * z T =
      ∑ p ∈ S₁.powerset ×ˢ S₂.powerset,
        (-1 : ℝ) ^ (S₁.card - p.1.card) * (-1 : ℝ) ^ (S₂.card - p.2.card) * z (p.1 ∪ p.2) := by
    symm
    refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1p, h2p⟩
      rw [Finset.mem_powerset]
      exact Finset.union_subset_union (Finset.mem_powerset.mp h1p) (Finset.mem_powerset.mp h2p)
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨hp11, hp12⟩
      rcases Finset.mem_product.mp hp₂ with ⟨hp21, hp22⟩
      have hsub11 : p₁.1 ⊆ S₁ := Finset.mem_powerset.mp hp11
      have hsub12 : p₁.2 ⊆ S₂ := Finset.mem_powerset.mp hp12
      have hsub21 : p₂.1 ⊆ S₁ := Finset.mem_powerset.mp hp21
      have hsub22 : p₂.2 ⊆ S₂ := Finset.mem_powerset.mp hp22
      have hfst : p₁.1 = p₂.1 := by
        ext e; constructor <;> intro he
        · have hmem : e ∈ p₂.1 ∪ p₂.2 := heq ▸ Finset.mem_union_left p₁.2 he
          rcases Finset.mem_union.mp hmem with h | h
          · exact h
          · exact absurd (hsub22 h) (Finset.disjoint_left.mp hdisj (hsub11 he))
        · have hmem : e ∈ p₁.1 ∪ p₁.2 := heq.symm ▸ Finset.mem_union_left p₂.2 he
          rcases Finset.mem_union.mp hmem with h | h
          · exact h
          · exact absurd (hsub12 h) (Finset.disjoint_left.mp hdisj (hsub21 he))
      have hsnd : p₁.2 = p₂.2 := by
        ext e; constructor <;> intro he
        · have hmem : e ∈ p₂.1 ∪ p₂.2 := heq ▸ Finset.mem_union_right p₁.1 he
          rcases Finset.mem_union.mp hmem with h | h
          · exact absurd (hsub12 he) (Finset.disjoint_left.mp hdisj (hsub21 h))
          · exact h
        · have hmem : e ∈ p₁.1 ∪ p₁.2 := heq.symm ▸ Finset.mem_union_right p₂.1 he
          rcases Finset.mem_union.mp hmem with h | h
          · exact absurd (hsub22 he) (Finset.disjoint_left.mp hdisj (hsub11 h))
          · exact h
      exact Prod.ext hfst hsnd
    · intro T hT
      have hTS : T ⊆ S₁ ∪ S₂ := Finset.mem_powerset.mp hT
      refine ⟨(T ∩ S₁, T ∩ S₂),
        Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
      ext e
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases Finset.mem_union.mp (hTS h) with h1e | h2e
        · exact Or.inl ⟨h, h1e⟩
        · exact Or.inr ⟨h, h2e⟩
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have hsub1 : p.1 ⊆ S₁ := Finset.mem_powerset.mp hp1
      have hsub2 : p.2 ⊆ S₂ := Finset.mem_powerset.mp hp2
      have hdisj_p : Disjoint p.1 p.2 := hdisj.mono hsub1 hsub2
      have hc1 : p.1.card ≤ S₁.card := Finset.card_le_card hsub1
      have hc2 : p.2.card ≤ S₂.card := Finset.card_le_card hsub2
      have hcard_eq : (S₁ ∪ S₂).card - (p.1 ∪ p.2).card = (S₁.card - p.1.card) + (S₂.card - p.2.card) := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdisj_p]
        omega
      rw [hcard_eq, pow_add]
  rw [hbij, Finset.sum_product]
  have hterm : ∀ T₁ ∈ S₁.powerset, ∀ T₂ ∈ S₂.powerset,
      (-1 : ℝ) ^ (S₁.card - T₁.card) * (-1 : ℝ) ^ (S₂.card - T₂.card) * z (T₁ ∪ T₂) =
      ((-1 : ℝ) ^ (S₁.card - T₁.card) * z T₁) * (-1 : ℝ) ^ (S₂.card - T₂.card) +
      (-1 : ℝ) ^ (S₁.card - T₁.card) * ((-1 : ℝ) ^ (S₂.card - T₂.card) * z T₂) -
      z ∅ * ((-1 : ℝ) ^ (S₁.card - T₁.card) * (-1 : ℝ) ^ (S₂.card - T₂.card)) := by
    intro T₁ hT₁ T₂ hT₂
    have ha := hadd T₁ (Finset.mem_powerset.mp hT₁) T₂ (Finset.mem_powerset.mp hT₂)
    have hz : z (T₁ ∪ T₂) = z T₁ + z T₂ - z ∅ := by linarith
    rw [hz]; ring
  have hsum1 : ∑ T₁ ∈ S₁.powerset, (-1 : ℝ) ^ (S₁.card - T₁.card) = 0 := by
    rw [sum_powerset_neg_one_pow_sub, ite_eq_right h1.ne_empty]
  have hsum2 : ∑ T₂ ∈ S₂.powerset, (-1 : ℝ) ^ (S₂.card - T₂.card) = 0 := by
    rw [sum_powerset_neg_one_pow_sub, ite_eq_right h2.ne_empty]
  calc ∑ T₁ ∈ S₁.powerset, ∑ T₂ ∈ S₂.powerset,
          (-1 : ℝ) ^ (S₁.card - T₁.card) * (-1 : ℝ) ^ (S₂.card - T₂.card) * z (T₁ ∪ T₂)
      = ∑ T₁ ∈ S₁.powerset, ∑ T₂ ∈ S₂.powerset,
          (((-1 : ℝ) ^ (S₁.card - T₁.card) * z T₁) * (-1 : ℝ) ^ (S₂.card - T₂.card) +
           (-1 : ℝ) ^ (S₁.card - T₁.card) * ((-1 : ℝ) ^ (S₂.card - T₂.card) * z T₂) -
           z ∅ * ((-1 : ℝ) ^ (S₁.card - T₁.card) * (-1 : ℝ) ^ (S₂.card - T₂.card))) :=
        Finset.sum_congr rfl fun T₁ hT₁ => Finset.sum_congr rfl fun T₂ hT₂ => hterm T₁ hT₁ T₂ hT₂
    _ = (∑ T₁ ∈ S₁.powerset, (-1 : ℝ) ^ (S₁.card - T₁.card) * z T₁) *
          (∑ T₂ ∈ S₂.powerset, (-1 : ℝ) ^ (S₂.card - T₂.card)) +
        (∑ T₁ ∈ S₁.powerset, (-1 : ℝ) ^ (S₁.card - T₁.card)) *
          (∑ T₂ ∈ S₂.powerset, (-1 : ℝ) ^ (S₂.card - T₂.card) * z T₂) -
        z ∅ * ((∑ T₁ ∈ S₁.powerset, (-1 : ℝ) ^ (S₁.card - T₁.card)) *
          (∑ T₂ ∈ S₂.powerset, (-1 : ℝ) ^ (S₂.card - T₂.card))) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = 0 := by rw [hsum1, hsum2]; ring

/-! ### Connected Edge Subsets on Bounded-Degree Graphs -/

/-- A nonempty edge subset `S` is connected if it cannot be split into two nonempty parts
    on disjoint vertex sets. -/
def EdgeSetConnected {V E : Type*} [DecidableEq V] [DecidableEq E]
    (endpoints : E → Finset V) (S : Finset E) : Prop :=
  S.Nonempty ∧ ∀ S₁ ∈ S.powerset, ∀ S₂ ∈ S.powerset,
    S₁.Nonempty → S₂.Nonempty → S = S₁ ∪ S₂ →
    ¬ Disjoint (S₁.biUnion endpoints) (S₂.biUnion endpoints)

instance {V E : Type*} [DecidableEq V] [DecidableEq E]
    (endpoints : E → Finset V) : DecidablePred (EdgeSetConnected endpoints) := fun S => by
  unfold EdgeSetConnected
  infer_instance

lemma mobius_coeff_zero_of_not_connected {V E : Type*} [DecidableEq V] [DecidableEq E]
    (endpoints : E → Finset V) (hne_end : ∀ e : E, (endpoints e).Nonempty)
    (z : Finset E → ℝ)
    (hadd : ∀ A B : Finset E, Disjoint (A.biUnion endpoints) (B.biUnion endpoints) →
      z (A ∪ B) + z ∅ = z A + z B)
    {S : Finset E} (hSne : S.Nonempty) (hnot : ¬ EdgeSetConnected endpoints S) :
    mobiusCoeff z S = 0 := by
  unfold EdgeSetConnected at hnot
  push Not at hnot
  obtain ⟨S₁, _, S₂, _, h1, h2, hS, hdisjV⟩ := hnot hSne
  have hdisjE : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨v, hv⟩ := hne_end e
    have hv1 : v ∈ S₁.biUnion endpoints := Finset.mem_biUnion.mpr ⟨e, he1, hv⟩
    have hv2 : v ∈ S₂.biUnion endpoints := Finset.mem_biUnion.mpr ⟨e, he2, hv⟩
    exact Finset.disjoint_left.mp hdisjV hv1 hv2
  refine mobius_coeff_disconnected_zero z hdisjE h1 h2 hS fun T₁ hT₁ T₂ hT₂ => ?_
  refine hadd T₁ T₂ ?_
  exact hdisjV.mono (Finset.biUnion_subset_biUnion_of_subset_left endpoints hT₁)
    (Finset.biUnion_subset_biUnion_of_subset_left endpoints hT₂)

private lemma edgeSetConnected_singleton {V E : Type*} [DecidableEq V] [DecidableEq E]
    (endpoints : E → Finset V) (hne_end : ∀ e : E, (endpoints e).Nonempty) (e : E) :
    EdgeSetConnected endpoints {e} := by
  refine ⟨Finset.singleton_nonempty e, fun S₁ _ S₂ _ h1 h2 heq => ?_⟩
  have he1 : e ∈ S₁ := by
    obtain ⟨x, hx⟩ := h1
    have hx' : x ∈ ({e} : Finset E) := heq ▸ Finset.mem_union_left S₂ hx
    rwa [Finset.mem_singleton.mp hx'] at hx
  have he2 : e ∈ S₂ := by
    obtain ⟨x, hx⟩ := h2
    have hx' : x ∈ ({e} : Finset E) := heq ▸ Finset.mem_union_right S₁ hx
    rwa [Finset.mem_singleton.mp hx'] at hx
  obtain ⟨v, hv⟩ := hne_end e
  intro hdisj
  exact Finset.disjoint_left.mp hdisj
    (Finset.mem_biUnion.mpr ⟨e, he1, hv⟩)
    (Finset.mem_biUnion.mpr ⟨e, he2, hv⟩)

private lemma edgeSetConnected_insert {V E : Type*} [DecidableEq V] [DecidableEq E]
    (endpoints : E → Finset V) (hne_end : ∀ e : E, (endpoints e).Nonempty)
    {A : Finset E} (hA : EdgeSetConnected endpoints A) {e : E} (heA : e ∉ A)
    (htouch : ¬ Disjoint (endpoints e) (A.biUnion endpoints)) :
    EdgeSetConnected endpoints (insert e A) := by
  refine ⟨Finset.insert_nonempty e A, fun S₁ _ S₂ _ h1 h2 heq => ?_⟩
  have hmain : ∀ {X Y : Finset E}, X.Nonempty → Y.Nonempty → insert e A = X ∪ Y → e ∈ X →
      ¬ Disjoint (X.biUnion endpoints) (Y.biUnion endpoints) := by
    intro X Y hX hY hXY heX hdisj
    by_cases heY : e ∈ Y
    · obtain ⟨v, hv⟩ := hne_end e
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_biUnion.mpr ⟨e, heX, hv⟩)
        (Finset.mem_biUnion.mpr ⟨e, heY, hv⟩)
    · by_cases hXer : (X.erase e).Nonempty
      · have hA_eq : A = X.erase e ∪ Y := by
          ext x
          simp only [Finset.mem_union, Finset.mem_erase]
          constructor
          · intro hxA
            have hxe : x ≠ e := fun h => heA (h ▸ hxA)
            have hmem : x ∈ X ∪ Y := hXY ▸ Finset.mem_insert_of_mem hxA
            rcases Finset.mem_union.mp hmem with hxX | hxY
            · exact Or.inl ⟨hxe, hxX⟩
            · exact Or.inr hxY
          · rintro (⟨hxe, hxX⟩ | hxY)
            · have hmem : x ∈ insert e A := hXY.symm ▸ Finset.mem_union_left Y hxX
              exact (Finset.mem_insert.mp hmem).resolve_left hxe
            · have hmem : x ∈ insert e A := hXY.symm ▸ Finset.mem_union_right X hxY
              exact (Finset.mem_insert.mp hmem).resolve_left (fun hxe => heY (hxe ▸ hxY))
        exact hA.2 (X.erase e) (Finset.mem_powerset.mpr (by rw [hA_eq]; exact Finset.subset_union_left))
          Y (Finset.mem_powerset.mpr (by rw [hA_eq]; exact Finset.subset_union_right))
          hXer hY hA_eq
          (hdisj.mono_left (Finset.biUnion_subset_biUnion_of_subset_left endpoints (Finset.erase_subset e X)))
      · have hX_sub : A ⊆ Y := by
          intro x hxA
          have hmem : x ∈ X ∪ Y := hXY ▸ Finset.mem_insert_of_mem hxA
          rcases Finset.mem_union.mp hmem with hxX | hxY
          · exfalso
            have hxe : x ≠ e := fun h => heA (h ▸ hxA)
            have hmem_er : x ∈ X.erase e := Finset.mem_erase.mpr ⟨hxe, hxX⟩
            rw [Finset.not_nonempty_iff_eq_empty.mp hXer] at hmem_er
            exact Finset.notMem_empty x hmem_er
          · exact hxY
        apply htouch
        exact hdisj.mono (Finset.subset_biUnion_of_mem endpoints heX)
          (Finset.biUnion_subset_biUnion_of_subset_left endpoints hX_sub)
  have he_mem : e ∈ S₁ ∪ S₂ := heq ▸ Finset.mem_insert_self e A
  rcases Finset.mem_union.mp he_mem with he1 | he2
  · exact hmain h1 h2 heq he1
  · intro hdisj
    exact hmain h2 h1 (by rw [heq, Finset.union_comm]) he2 hdisj.symm

private lemma exists_connected_subset_of_card {V E : Type*} [DecidableEq V] [DecidableEq E]
    (endpoints : E → Finset V) (hne_end : ∀ e : E, (endpoints e).Nonempty)
    {S : Finset E} (hS : EdgeSetConnected endpoints S) :
    ∀ t : ℕ, 1 ≤ t → t ≤ S.card →
      ∃ A ⊆ S, A.card = t ∧ EdgeSetConnected endpoints A := by
  intro t ht
  induction t with
  | zero => omega
  | succ m ih =>
    intro hle
    by_cases hm : m = 0
    · subst hm
      obtain ⟨e, he⟩ := hS.1
      exact ⟨{e}, Finset.singleton_subset_iff.mpr he, Finset.card_singleton e,
        edgeSetConnected_singleton endpoints hne_end e⟩
    · obtain ⟨A, hAS, hAcard, hAconn⟩ := ih (by omega) (by omega)
      have hsdiff_ne : (S \ A).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hSA : S ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hSA
        omega
      have hS_eq : S = A ∪ (S \ A) := (Finset.union_sdiff_of_subset hAS).symm
      have hnot_disj := hS.2 A (Finset.mem_powerset.mpr hAS)
        (S \ A) (Finset.mem_powerset.mpr Finset.sdiff_subset) hAconn.1 hsdiff_ne hS_eq
      rw [Finset.not_disjoint_iff] at hnot_disj
      obtain ⟨v, hvA, hvSA⟩ := hnot_disj
      obtain ⟨e, heSA, hve⟩ := Finset.mem_biUnion.mp hvSA
      have heS : e ∈ S := (Finset.mem_sdiff.mp heSA).1
      have heA : e ∉ A := (Finset.mem_sdiff.mp heSA).2
      have htouch : ¬ Disjoint (endpoints e) (A.biUnion endpoints) := by
        rw [Finset.not_disjoint_iff]; exact ⟨v, hve, hvA⟩
      refine ⟨insert e A, Finset.insert_subset_iff.mpr ⟨heS, hAS⟩,
        by rw [Finset.card_insert_of_notMem heA, hAcard],
        edgeSetConnected_insert endpoints hne_end hAconn heA htouch⟩

/-- **Bounded-Degree Connected Edge-Subset Count (`card_connected_edge_subsets_le`, Section 6.5)**:
    On a finite graph `(V, E)` where every edge has `1` or `2` endpoints and every vertex is
    incident to at most `Δ ≥ 1` edges, the number of nonempty connected edge subsets `S ⊆ E`
    of size `≤ k` is at most `|E| · (2 Δ k)^k ≤ |V| · Δ · (2 Δ k)^k`. -/
theorem card_connected_edge_subsets_le {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (endpoints : E → Finset V)
    (hne_end : ∀ e : E, (endpoints e).Nonempty)
    (hcard_end : ∀ e : E, (endpoints e).card ≤ 2)
    {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e : E => v ∈ endpoints e).card ≤ Δ)
    (k : ℕ) :
    (Finset.univ.filter fun S : Finset E => EdgeSetConnected endpoints S ∧ S.card ≤ k).card ≤
      Fintype.card E * (2 * Δ * k) ^ k ∧
    (Finset.univ.filter fun S : Finset E => EdgeSetConnected endpoints S ∧ S.card ≤ k).card ≤
      Fintype.card V * (Δ * (2 * Δ * k) ^ k) := by
  classical
  let Conn : ℕ → Finset (Finset E) := fun m =>
    Finset.univ.filter fun S : Finset E => EdgeSetConnected endpoints S ∧ S.card = m
  have hConn_card : ∀ m : ℕ, 1 ≤ m → (Conn m).card ≤ Fintype.card E * (2 * Δ * m) ^ (m - 1) := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      by_cases hr : r = 0
      · subst hr
        simp only [Nat.zero_add, Nat.sub_self, pow_zero, mul_one]
        have hsub : Conn 1 ⊆ (Finset.univ : Finset E).image (fun e => ({e} : Finset E)) := by
          intro S hS
          have hcard1 : S.card = 1 := (Finset.mem_filter.mp hS).2.2
          obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard1
          exact Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩
        calc (Conn 1).card ≤ ((Finset.univ : Finset E).image (fun e => ({e} : Finset E))).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset E).card := Finset.card_image_le
          _ = Fintype.card E := Finset.card_univ
      · have hr1 : 1 ≤ r := by omega
        let touch : Finset E → Finset E := fun A =>
          Finset.univ.filter fun e : E => ¬ Disjoint (endpoints e) (A.biUnion endpoints)
        have hsub : Conn (r + 1) ⊆ (Conn r).biUnion fun A => (touch A).image (fun e => insert e A) := by
          intro S hS
          obtain ⟨hconnS, hcardS⟩ := (Finset.mem_filter.mp hS).2
          obtain ⟨A, hAS, hAcard, hAconn⟩ :=
            exists_connected_subset_of_card endpoints hne_end hconnS r hr1 (by omega)
          have hsdiff_card : (S \ A).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAS, hcardS, hAcard]; omega
          obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hsdiff_card
          have he_mem : e ∈ S \ A := by rw [he_eq]; exact Finset.mem_singleton_self e
          have hS_eq : S = insert e A := by
            have h1 := (Finset.union_sdiff_of_subset hAS).symm
            rw [he_eq] at h1
            simpa [Finset.union_comm] using h1
          have htouch : ¬ Disjoint (endpoints e) (A.biUnion endpoints) := by
            have h := hconnS.2 A (Finset.mem_powerset.mpr hAS) {e}
              (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp he_mem).1))
              hAconn.1 (Finset.singleton_nonempty e) (by rw [hS_eq]; ext x; simp)
            rw [Finset.singleton_biUnion] at h
            exact fun hd => h hd.symm
          refine Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hAconn, hAcard⟩, ?_⟩
          exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, htouch⟩, hS_eq.symm⟩
        have htouch_card : ∀ A ∈ Conn r, (touch A).card ≤ 2 * Δ * r := by
          intro A hA
          have hAcard : A.card = r := (Finset.mem_filter.mp hA).2.2
          have hsub_t : touch A ⊆ (A.biUnion endpoints).biUnion
              (fun v => Finset.univ.filter fun e : E => v ∈ endpoints e) := by
            intro e he
            have hnd := (Finset.mem_filter.mp he).2
            rw [Finset.not_disjoint_iff] at hnd
            obtain ⟨v, hve, hvA⟩ := hnd
            exact Finset.mem_biUnion.mpr ⟨v, hvA, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hve⟩⟩
          have hVcard : (A.biUnion endpoints).card ≤ 2 * r := by
            calc (A.biUnion endpoints).card ≤ ∑ e ∈ A, (endpoints e).card := Finset.card_biUnion_le
              _ ≤ ∑ _e ∈ A, 2 := Finset.sum_le_sum fun e _ => hcard_end e
              _ = 2 * r := by rw [Finset.sum_const, hAcard]; ring
          calc (touch A).card
              ≤ ((A.biUnion endpoints).biUnion (fun v => Finset.univ.filter fun e : E => v ∈ endpoints e)).card :=
                Finset.card_le_card hsub_t
            _ ≤ ∑ v ∈ A.biUnion endpoints, (Finset.univ.filter fun e : E => v ∈ endpoints e).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _v ∈ A.biUnion endpoints, Δ := Finset.sum_le_sum fun v _ => hdeg v
            _ = (A.biUnion endpoints).card * Δ := by simp
            _ ≤ (2 * r) * Δ := Nat.mul_le_mul_right Δ hVcard
            _ = 2 * Δ * r := by ring
        have hstep : (Conn (r + 1)).card ≤ (Conn r).card * (2 * Δ * r) := by
          calc (Conn (r + 1)).card
              ≤ ((Conn r).biUnion fun A => (touch A).image (fun e => insert e A)).card :=
                Finset.card_le_card hsub
            _ ≤ ∑ A ∈ Conn r, ((touch A).image (fun e => insert e A)).card := Finset.card_biUnion_le
            _ ≤ ∑ A ∈ Conn r, (touch A).card := Finset.sum_le_sum fun A _ => Finset.card_image_le
            _ ≤ ∑ _A ∈ Conn r, (2 * Δ * r) := Finset.sum_le_sum htouch_card
            _ = (Conn r).card * (2 * Δ * r) := by simp
        have hih := ih hr1
        calc (Conn (r + 1)).card
            ≤ (Conn r).card * (2 * Δ * r) := hstep
          _ ≤ (Fintype.card E * (2 * Δ * r) ^ (r - 1)) * (2 * Δ * r) :=
              Nat.mul_le_mul_right _ hih
          _ = Fintype.card E * (2 * Δ * r) ^ r := by
              rw [mul_assoc, ← pow_succ]
              have : r - 1 + 1 = r := by omega
              rw [this]
          _ ≤ Fintype.card E * (2 * Δ * (r + 1)) ^ r := by
              refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ r)
              exact Nat.mul_le_mul_left _ (Nat.le_succ r)
  have hE_le : Fintype.card E ≤ Δ * Fintype.card V := by
    have hsub : (Finset.univ : Finset E) ⊆ (Finset.univ : Finset V).biUnion
        (fun v => Finset.univ.filter fun e : E => v ∈ endpoints e) := by
      intro e _
      obtain ⟨v, hv⟩ := hne_end e
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hv⟩⟩
    calc Fintype.card E = (Finset.univ : Finset E).card := Finset.card_univ.symm
      _ ≤ ((Finset.univ : Finset V).biUnion (fun v => Finset.univ.filter fun e : E => v ∈ endpoints e)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ v : V, (Finset.univ.filter fun e : E => v ∈ endpoints e).card := Finset.card_biUnion_le
      _ ≤ ∑ _v : V, Δ := Finset.sum_le_sum fun v _ => hdeg v
      _ = Δ * Fintype.card V := by simp [mul_comm]
  have hmain : (Finset.univ.filter fun S : Finset E => EdgeSetConnected endpoints S ∧ S.card ≤ k).card ≤
      Fintype.card E * (2 * Δ * k) ^ k := by
    by_cases hk : k = 0
    · subst hk
      have hemp : (Finset.univ.filter fun S : Finset E => EdgeSetConnected endpoints S ∧ S.card ≤ 0) = ∅ := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hconn, hle⟩
        have hpos := hconn.1.card_pos
        omega
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · have hk1 : 1 ≤ k := by omega
      have hsub : (Finset.univ.filter fun S : Finset E => EdgeSetConnected endpoints S ∧ S.card ≤ k) ⊆
          (Finset.Icc 1 k).biUnion Conn := by
        intro S hS
        obtain ⟨hconn, hle⟩ := (Finset.mem_filter.mp hS).2
        have hpos : 1 ≤ S.card := hconn.1.card_pos
        exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hpos, hle⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ S, hconn, rfl⟩⟩
      calc (Finset.univ.filter fun S : Finset E => EdgeSetConnected endpoints S ∧ S.card ≤ k).card
          ≤ ((Finset.Icc 1 k).biUnion Conn).card := Finset.card_le_card hsub
        _ ≤ ∑ m ∈ Finset.Icc 1 k, (Conn m).card := Finset.card_biUnion_le
        _ ≤ ∑ m ∈ Finset.Icc 1 k, Fintype.card E * (2 * Δ * m) ^ (m - 1) :=
            Finset.sum_le_sum fun m hm => hConn_card m (Finset.mem_Icc.mp hm).1
        _ ≤ ∑ _m ∈ Finset.Icc 1 k, Fintype.card E * (2 * Δ * k) ^ (k - 1) := by
            refine Finset.sum_le_sum fun m hm => ?_
            obtain ⟨hm1, hmk⟩ := Finset.mem_Icc.mp hm
            refine Nat.mul_le_mul_left _ ?_
            have hbase : 1 ≤ 2 * Δ * k := by nlinarith
            calc (2 * Δ * m) ^ (m - 1) ≤ (2 * Δ * k) ^ (m - 1) :=
                  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hmk) _
              _ ≤ (2 * Δ * k) ^ (k - 1) := Nat.pow_le_pow_right hbase (by omega)
        _ = k * (Fintype.card E * (2 * Δ * k) ^ (k - 1)) := by simp [Nat.card_Icc]
        _ = Fintype.card E * (k * (2 * Δ * k) ^ (k - 1)) := by ring
        _ ≤ Fintype.card E * ((2 * Δ * k) * (2 * Δ * k) ^ (k - 1)) := by
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
            nlinarith
        _ = Fintype.card E * (2 * Δ * k) ^ k := by
            congr 1; rw [← pow_succ']; congr 1; omega
  refine ⟨hmain, ?_⟩
  calc (Finset.univ.filter fun S : Finset E => EdgeSetConnected endpoints S ∧ S.card ≤ k).card
      ≤ Fintype.card E * (2 * Δ * k) ^ k := hmain
    _ ≤ (Δ * Fintype.card V) * (2 * Δ * k) ^ k := Nat.mul_le_mul_right _ hE_le
    _ = Fintype.card V * (Δ * (2 * Δ * k) ^ k) := by ring

theorem card_connected_edge_subsets_deg3_le {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (endpoints : E → Finset V)
    (hne_end : ∀ e : E, (endpoints e).Nonempty)
    (hcard_end : ∀ e : E, (endpoints e).card ≤ 2)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e : E => v ∈ endpoints e).card ≤ 3)
    (k : ℕ) :
    (Finset.univ.filter fun S : Finset E => EdgeSetConnected endpoints S ∧ S.card ≤ k).card ≤
      Fintype.card V * (3 * (6 * k) ^ k) := by
  have h := (card_connected_edge_subsets_le endpoints hne_end hcard_end (Δ := 3) (by norm_num) hdeg k).2
  simpa using h

/-! ### Direct `log S_t` Power Series Bound (`log_cluster_tail_bound`, Section 6.5) -/

/-- All positive integer compositions of `j` as lists of positive integers summing to `j`. -/
private def posComps : ℕ → Finset (List ℕ)
  | 0 => ∅
  | 1 => {[1]}
  | j + 2 =>
      (posComps (j + 1)).image (fun l => 1 :: l) ∪
      (posComps (j + 1)).image (fun l => match l with | [] => [] | a :: tl => (a + 1) :: tl)

private lemma card_posComps_le : ∀ j : ℕ, (posComps j).card ≤ 2 ^ (j - 1)
  | 0 => by simp [posComps]
  | 1 => by simp [posComps]
  | j + 2 => by
    unfold posComps
    have ih := card_posComps_le (j + 1)
    calc ((posComps (j + 1)).image (fun l => 1 :: l) ∪
          (posComps (j + 1)).image (fun l => match l with | [] => [] | a :: tl => (a + 1) :: tl)).card
        ≤ ((posComps (j + 1)).image (fun l => 1 :: l)).card +
          ((posComps (j + 1)).image (fun l => match l with | [] => [] | a :: tl => (a + 1) :: tl)).card :=
          Finset.card_union_le _ _
      _ ≤ (posComps (j + 1)).card + (posComps (j + 1)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 2 ^ j + 2 ^ j := Nat.add_le_add ih ih
      _ = 2 ^ (j + 1) := by ring

private lemma mem_posComps_of_pos_sum : ∀ (j : ℕ) (l : List ℕ),
    l ≠ [] → (∀ x ∈ l, 1 ≤ x) → l.sum = j → l ∈ posComps j
  | 0, l, hne, hpos, hsum => by
    cases l with
    | nil => exact absurd rfl hne
    | cons a tl =>
      have ha : 1 ≤ a := hpos a (by simp)
      simp only [List.sum_cons] at hsum
      omega
  | 1, l, hne, hpos, hsum => by
    cases l with
    | nil => exact absurd rfl hne
    | cons a tl =>
      have ha : 1 ≤ a := hpos a (by simp)
      simp only [List.sum_cons] at hsum
      have ha1 : a = 1 := by omega
      have htl0 : tl.sum = 0 := by omega
      have htl_nil : tl = [] := by
        cases tl with
        | nil => rfl
        | cons b tl' =>
          have hb : 1 ≤ b := hpos b (by simp)
          simp only [List.sum_cons] at htl0; omega
      subst ha1; subst htl_nil
      simp [posComps]
  | j + 2, l, hne, hpos, hsum => by
    cases l with
    | nil => exact absurd rfl hne
    | cons a tl =>
      have ha : 1 ≤ a := hpos a (by simp)
      simp only [List.sum_cons] at hsum
      by_cases ha1 : a = 1
      · subst ha1
        have htl_sum : tl.sum = j + 1 := by omega
        have htl_ne : tl ≠ [] := by intro h; subst h; simp at htl_sum
        have htl_pos : ∀ x ∈ tl, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem 1 hx)
        have hmem := mem_posComps_of_pos_sum (j + 1) tl htl_ne htl_pos htl_sum
        unfold posComps
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨tl, hmem, rfl⟩)
      · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
        have hb1 : 1 ≤ b := by omega
        let l' : List ℕ := b :: tl
        have hl'_ne : l' ≠ [] := List.cons_ne_nil b tl
        have hl'_pos : ∀ x ∈ l', 1 ≤ x := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hxtl
          · exact hb1
          · exact hpos x (List.mem_cons_of_mem _ hxtl)
        have hl'_sum : l'.sum = j + 1 := by simp only [l', List.sum_cons]; omega
        have hmem := mem_posComps_of_pos_sum (j + 1) l' hl'_ne hl'_pos hl'_sum
        unfold posComps
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l', hmem, rfl⟩)

/-- **Direct `log S_t` Power Series Tail Bound (`log_cluster_tail_bound`, Section 6.5)**:
    Suppose `S : (E → Bool) → ℝ` has multilinear expansion
    `S x = 1 + ∑_{U ≠ ∅} b U * boolMonom U x` with `∑_{|U| = j} |b U| ≤ q^j` for all `j ≥ 1`
    and `0 ≤ q`, `2 * q < 1`.
    Then `S x > 0` for all `x`, the unique multilinear expansion
    `Real.log (S x) = ∑ T : Finset E, d T * boolMonom T x` has `d = mobiusCoeff (fun U => log (S 1_U))`,
    and for every `k : ℕ`:
    `∑_{T : k < T.card} |d T| ≤ (2 * q) ^ (k + 1) / (1 - 2 * q)`. -/
theorem log_cluster_tail_bound {E : Type*} [Fintype E] [DecidableEq E]
    (S : (E → Bool) → ℝ) (b : Finset E → ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq : 2 * q < 1)
    (hS : ∀ x : E → Bool,
      S x = 1 + ∑ U ∈ (Finset.univ : Finset (Finset E)).erase ∅, b U * boolMonom U x)
    (hb : ∀ j : ℕ, 1 ≤ j →
      ∑ U ∈ (Finset.univ : Finset (Finset E)).filter (fun U => U.card = j), |b U| ≤ q ^ j) :
    let d : Finset E → ℝ := mobiusCoeff (fun U => Real.log (S (fun e => decide (e ∈ U))))
    (∀ x : E → Bool, 0 < S x ∧ Real.log (S x) = ∑ T : Finset E, d T * boolMonom T x) ∧
    (∀ k : ℕ,
      ∑ T ∈ (Finset.univ : Finset (Finset E)).filter (fun T => k < T.card), |d T| ≤
        (2 * q) ^ (k + 1) / (1 - 2 * q)) := by
  intro d
  let b' : Finset E → ℝ := fun U => if U = ∅ then 0 else b U
  let u : (E → Bool) → ℝ := fun x => ∑ U : Finset E, b' U * boolMonom U x
  have hu_eq : ∀ x : E → Bool, S x = 1 + u x := fun x => by
    rw [hS x]; congr 1; dsimp only [u]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset E))]
    simp only [b', ↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun U hU => by
      rw [ite_eq_right (Finset.ne_of_mem_erase hU)]
  have hB_le : ∑ U : Finset E, |b' U| ≤ q / (1 - q) := by
    have h1 : ∑ U : Finset E, |b' U| =
        ∑ j ∈ Finset.Icc 1 (Fintype.card E),
          ∑ U ∈ (Finset.univ : Finset (Finset E)).filter (fun U => U.card = j), |b' U| := by
      have hcard_range : ∀ U : Finset E, U ≠ ∅ → U.card ∈ Finset.Icc 1 (Fintype.card E) := fun U hU =>
        Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU), Finset.card_le_univ U⟩
      rw [← Finset.sum_biUnion]
      · symm
        refine Finset.sum_subset (Finset.subset_univ _) fun U _ hUnot => ?_
        by_cases hU0 : U = ∅
        · simp [b', hU0]
        · exfalso; apply hUnot
          exact Finset.mem_biUnion.mpr ⟨U.card, hcard_range U hU0,
            Finset.mem_filter.mpr ⟨Finset.mem_univ U, rfl⟩⟩
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro U hUi hUj
        exact hij ((Finset.mem_filter.mp hUi).2.symm.trans (Finset.mem_filter.mp hUj).2)
    rw [h1]
    have h2 : ∑ j ∈ Finset.Icc 1 (Fintype.card E),
        ∑ U ∈ (Finset.univ : Finset (Finset E)).filter (fun U => U.card = j), |b' U| ≤
        ∑ j ∈ Finset.Icc 1 (Fintype.card E), q ^ j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hcongr : ∑ U ∈ (Finset.univ : Finset (Finset E)).filter (fun U => U.card = j), |b' U| =
          ∑ U ∈ (Finset.univ : Finset (Finset E)).filter (fun U => U.card = j), |b U| := by
        refine Finset.sum_congr rfl fun U hU => ?_
        have hne : U ≠ ∅ := by
          intro h0; subst h0; have := (Finset.mem_filter.mp hU).2; simp at this; omega
        simp [b', hne]
      rw [hcongr]
      exact hb j hj1
    have hgeom : ∑ j ∈ Finset.Icc 1 (Fintype.card E), q ^ j ≤ q / (1 - q) := by
      have hsub : ∑ j ∈ Finset.Icc 1 (Fintype.card E), q ^ j =
          q * ∑ m ∈ Finset.range (Fintype.card E), q ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hj; omega
        · intro j₁ hj₁ j₂ hj₂ heq; have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega
        · intro m hm; rw [Finset.mem_range] at hm
          exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; have := (Finset.mem_Icc.mp hj).1
          rw [← pow_succ']; congr 1; omega
      rw [hsub]
      have hsum_le : ∑ m ∈ Finset.range (Fintype.card E), q ^ m ≤ (1 - q)⁻¹ := by
        rw [geom_sum_eq (by linarith : q ≠ 1)]
        have h1mq_pos : 0 < 1 - q := by linarith
        rw [← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ h1mq_pos, inv_mul_cancel₀ h1mq_pos.ne']
        linarith [pow_nonneg hq0 (Fintype.card E)]
      calc q * ∑ m ∈ Finset.range (Fintype.card E), q ^ m
          ≤ q * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hsum_le hq0
        _ = q / (1 - q) := by rw [div_eq_mul_inv]
    exact le_trans h2 hgeom
  set B := ∑ U : Finset E, |b' U|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB_lt1 : B < 1 := by
    have hq_lt1 : q / (1 - q) < 1 := by
      rw [div_lt_one (by linarith : 0 < 1 - q)]; linarith
    exact lt_of_le_of_lt hB_le hq_lt1
  have hu_abs_lt1 : ∀ x : E → Bool, |u x| < 1 := fun x => by
    have hle : |u x| ≤ B := by
      calc |u x| ≤ ∑ U : Finset E, |b' U * boolMonom U x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ U : Finset E, |b' U| := by
            refine Finset.sum_le_sum fun U _ => ?_
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (abs_boolMonom_le_one U x)
    exact lt_of_le_of_lt hle hB_lt1
  -- Multilinear expansion of `u(x)^(r+1)` into coefficients `c r T`.
  let c : ℕ → Finset E → ℝ := fun r T =>
    ∑ f ∈ (Finset.univ : Finset (Fin (r + 1) → Finset E)).filter (fun f => Finset.univ.biUnion f = T),
      ∏ a : Fin (r + 1), b' (f a)
  have hu_pow : ∀ (r : ℕ) (x : E → Bool),
      u x ^ (r + 1) = ∑ T : Finset E, c r T * boolMonom T x := by
    intro r x
    have hprod : u x ^ (r + 1) =
        ∑ f : Fin (r + 1) → Finset E, (∏ a : Fin (r + 1), b' (f a)) * boolMonom (Finset.univ.biUnion f) x := by
      calc u x ^ (r + 1) = ∏ _a : Fin (r + 1), ∑ U : Finset E, b' U * boolMonom U x := by
            simp [u]
        _ = ∑ f : Fin (r + 1) → Finset E, ∏ a : Fin (r + 1), (b' (f a) * boolMonom (f a) x) :=
            Fintype.prod_sum (fun (_ : Fin (r + 1)) U => b' U * boolMonom U x)
        _ = ∑ f : Fin (r + 1) → Finset E,
              (∏ a : Fin (r + 1), b' (f a)) * boolMonom (Finset.univ.biUnion f) x := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [Finset.prod_mul_distrib, boolMonom_fin_prod]
    rw [hprod]
    have hpart : (Finset.univ : Finset (Fin (r + 1) → Finset E)) =
        (Finset.univ : Finset (Finset E)).biUnion
          (fun T => (Finset.univ : Finset (Fin (r + 1) → Finset E)).filter (fun f => Finset.univ.biUnion f = T)) := by
      ext f; simp
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun T _ => ?_
      dsimp only [c]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [(Finset.mem_filter.mp hf).2]
    · intro T₁ _ T₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      exact hne ((Finset.mem_filter.mp hf1).2.symm.trans (Finset.mem_filter.mp hf2).2)
  have hc_abs_sum : ∀ r : ℕ, ∑ T : Finset E, |c r T| ≤ B ^ (r + 1) := by
    intro r
    have h1 : ∑ T : Finset E, |c r T| ≤
        ∑ T : Finset E,
          ∑ f ∈ (Finset.univ : Finset (Fin (r + 1) → Finset E)).filter (fun f => Finset.univ.biUnion f = T),
            ∏ a : Fin (r + 1), |b' (f a)| := by
      refine Finset.sum_le_sum fun T _ => ?_
      calc |c r T| ≤ ∑ f ∈ (Finset.univ : Finset (Fin (r + 1) → Finset E)).filter (fun f => Finset.univ.biUnion f = T),
              |∏ a : Fin (r + 1), b' (f a)| := Finset.abs_sum_le_sum_abs _ _
        _ = _ := Finset.sum_congr rfl fun f _ => Finset.abs_prod _ _
    have h2 : (∑ T : Finset E,
        ∑ f ∈ (Finset.univ : Finset (Fin (r + 1) → Finset E)).filter (fun f => Finset.univ.biUnion f = T),
          ∏ a : Fin (r + 1), |b' (f a)|) = B ^ (r + 1) := by
      rw [← Finset.sum_biUnion]
      · have hpart : (Finset.univ : Finset (Finset E)).biUnion
            (fun T => (Finset.univ : Finset (Fin (r + 1) → Finset E)).filter (fun f => Finset.univ.biUnion f = T)) =
            Finset.univ := by ext f; simp
        rw [hpart]
        calc ∑ f : Fin (r + 1) → Finset E, ∏ a : Fin (r + 1), |b' (f a)|
            = ∏ _a : Fin (r + 1), ∑ U : Finset E, |b' U| :=
              (Fintype.prod_sum (fun (_ : Fin (r + 1)) U => |b' U|)).symm
          _ = B ^ (r + 1) := by simp [B]
      · intro T₁ _ T₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        exact hne ((Finset.mem_filter.mp hf1).2.symm.trans (Finset.mem_filter.mp hf2).2)
    exact le_trans h1 h2.le
  -- Summability of each coefficient series `d' T = ∑' r, (-1)^r / (r + 1) * c r T`.
  have hB_summable : Summable (fun r : ℕ => B ^ (r + 1)) := by
    have h := summable_geometric_of_lt_one hB_nn hB_lt1
    exact (summable_nat_add_iff 1).mpr h
  have hc_summable : ∀ T : Finset E,
      Summable (fun r : ℕ => ((-1 : ℝ) ^ r / (r + 1 : ℝ)) * c r T) := fun T => by
    refine Summable.of_norm_bounded hB_summable fun r => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < r + 1)]
    have hdiv1 : (1 : ℝ) / (r + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hleB : |c r T| ≤ B ^ (r + 1) :=
      le_trans (Finset.single_le_sum (f := fun T => |c r T|) (fun _ _ => abs_nonneg _) (Finset.mem_univ T)) (hc_abs_sum r)
    calc 1 / (r + 1 : ℝ) * |c r T| ≤ 1 * |c r T| := mul_le_mul_of_nonneg_right hdiv1 (abs_nonneg _)
      _ = |c r T| := one_mul _
      _ ≤ B ^ (r + 1) := hleB
  let d' : Finset E → ℝ := fun T => ∑' r : ℕ, ((-1 : ℝ) ^ r / (r + 1 : ℝ)) * c r T
  have hlog_eq : ∀ x : E → Bool, Real.log (S x) = ∑ T : Finset E, d' T * boolMonom T x := by
    intro x
    have hmerc : HasSum (fun r : ℕ => ((-1 : ℝ) ^ r / (r + 1 : ℝ)) * u x ^ (r + 1)) (Real.log (S x)) := by
      have hneg := Real.hasSum_pow_div_log_of_abs_lt_one (x := -u x) (by rw [abs_neg]; exact hu_abs_lt1 x)
      have hneg' := hneg.neg
      rw [sub_neg_eq_add, neg_neg, ← hu_eq x] at hneg'
      refine hneg'.congr_fun fun r => ?_
      rw [neg_eq_neg_one_mul, mul_pow, pow_succ]
      ring
    have hsum_T : HasSum (fun r : ℕ => ∑ T : Finset E,
        (((-1 : ℝ) ^ r / (r + 1 : ℝ)) * c r T) * boolMonom T x)
        (∑ T : Finset E, d' T * boolMonom T x) := by
      refine hasSum_sum fun T _ => ?_
      exact ((hc_summable T).hasSum).mul_right (boolMonom T x)
    have hfun_eq : (fun r : ℕ => ((-1 : ℝ) ^ r / (r + 1 : ℝ)) * u x ^ (r + 1)) =
        (fun r : ℕ => ∑ T : Finset E, (((-1 : ℝ) ^ r / (r + 1 : ℝ)) * c r T) * boolMonom T x) := by
      funext r
      rw [hu_pow r x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => by ring
    rw [hfun_eq] at hmerc
    exact hmerc.unique hsum_T
  have hd_eq : ∀ T : Finset E, d T = d' T := fun T =>
    (multilinear_coeff_eq_mobius (fun x => Real.log (S x)) d' hlog_eq T).symm
  refine ⟨fun x => ⟨?_, ?_⟩, ?_⟩
  · rw [hu_eq x]; linarith [(abs_lt.mp (hu_abs_lt1 x)).1]
  · rw [hlog_eq x]; refine Finset.sum_congr rfl fun T _ => by rw [hd_eq T]
  -- Tail bound for `k : ℕ`:
  intro k
  set Sk := (Finset.univ : Finset (Finset E)).filter (fun T : Finset E => k < T.card)
  have habs_sum_summable : Summable (fun r : ℕ => ∑ T ∈ Sk, |c r T|) := by
    refine Summable.of_nonneg_of_le (fun r => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun r => le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => abs_nonneg _)) (hc_abs_sum r)) hB_summable
  have hstep1 : ∑ T ∈ Sk, |d T| ≤ ∑' r : ℕ, ∑ T ∈ Sk, |c r T| := by
    have hT_le : ∀ T ∈ Sk, |d T| ≤ ∑' r : ℕ, |c r T| := fun T _ => by
      rw [hd_eq T]
      have hcs : Summable (fun r : ℕ => |c r T|) :=
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
          (fun r => le_trans (Finset.single_le_sum (f := fun T => |c r T|) (fun _ _ => abs_nonneg _) (Finset.mem_univ T)) (hc_abs_sum r))
          hB_summable
      have hterm_le : ∀ r : ℕ, |((-1 : ℝ) ^ r / (r + 1 : ℝ)) * c r T| ≤ |c r T| := fun r => by
        rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_pos (by positivity : (0 : ℝ) < r + 1)]
        exact mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀ (by linarith) (by positivity))
      calc |∑' r : ℕ, ((-1 : ℝ) ^ r / (r + 1 : ℝ)) * c r T|
          ≤ ∑' r : ℕ, |((-1 : ℝ) ^ r / (r + 1 : ℝ)) * c r T| := by
            have hnorm := norm_tsum_le_tsum_norm (hc_summable T).norm
            simpa only [Real.norm_eq_abs] using hnorm
        _ ≤ ∑' r : ℕ, |c r T| :=
            Summable.tsum_le_tsum hterm_le (hc_summable T).abs hcs
    have hswap : ∑ T ∈ Sk, ∑' r : ℕ, |c r T| = ∑' r : ℕ, ∑ T ∈ Sk, |c r T| := by
      have hcs : ∀ T ∈ Sk, Summable (fun r : ℕ => |c r T|) := fun T _ =>
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
          (fun r => le_trans (Finset.single_le_sum (f := fun T => |c r T|) (fun _ _ => abs_nonneg _) (Finset.mem_univ T)) (hc_abs_sum r))
          hB_summable
      exact (Summable.tsum_finsetSum hcs).symm
    rw [← hswap]
    exact Finset.sum_le_sum hT_le
  -- Bound every finite partial sum `∑ r ∈ range N_max, ∑ T ∈ Sk, |c r T| ≤ (2 q)^(k+1) / (1 - 2 q)`!
  have hpartial : ∀ N_max : ℕ,
      ∑ r ∈ Finset.range N_max, ∑ T ∈ Sk, |c r T| ≤ (2 * q) ^ (k + 1) / (1 - 2 * q) := by
    intro N_max
    let M := N_max * Fintype.card E
    -- For each `r < N_max`, bound `∑ T ∈ Sk, |c r T|` by compositions of `j ∈ Ioc k M`.
    have hr_bound : ∀ r ∈ Finset.range N_max,
        ∑ T ∈ Sk, |c r T| ≤
          ∑ j ∈ Finset.Ioc k M,
            (((Finset.univ : Finset (Fin (r + 1) → Fin (j + 1))).filter
              (fun s => (∀ a, 1 ≤ (s a).val) ∧ ∑ a : Fin (r + 1), (s a).val = j)).card : ℝ) * q ^ j := by
      intro r hr
      have hr_lt : r < N_max := Finset.mem_range.mp hr
      have htri : ∑ T ∈ Sk, |c r T| ≤
          ∑ f ∈ (Finset.univ : Finset (Fin (r + 1) → Finset E)).filter
            (fun f => (∀ a, f a ≠ ∅) ∧ k < ∑ a : Fin (r + 1), (f a).card),
            ∏ a : Fin (r + 1), |b' (f a)| := by
        have h1 : ∑ T ∈ Sk, |c r T| ≤
            ∑ T ∈ Sk,
              ∑ f ∈ (Finset.univ : Finset (Fin (r + 1) → Finset E)).filter (fun f => Finset.univ.biUnion f = T),
                ∏ a : Fin (r + 1), |b' (f a)| := by
          refine Finset.sum_le_sum fun T _ => ?_
          calc |c r T| ≤ ∑ f ∈ (Finset.univ : Finset (Fin (r + 1) → Finset E)).filter (fun f => Finset.univ.biUnion f = T),
                  |∏ a : Fin (r + 1), b' (f a)| := Finset.abs_sum_le_sum_abs _ _
            _ = _ := Finset.sum_congr rfl fun f _ => Finset.abs_prod _ _
        refine le_trans h1 ?_
        rw [← Finset.sum_biUnion]
        · rw [← Finset.sum_filter_of_ne (p := fun f : Fin (r + 1) → Finset E => ∀ a, f a ≠ ∅)]
          · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
            intro f hf
            obtain ⟨hfU, hne⟩ := Finset.mem_filter.mp hf
            obtain ⟨T, hTSk, hfT⟩ := Finset.mem_biUnion.mp hfU
            have hT_card : k < T.card := (Finset.mem_filter.mp hTSk).2
            have hT_eq : Finset.univ.biUnion f = T := (Finset.mem_filter.mp hfT).2
            have hsum_gt : k < ∑ a : Fin (r + 1), (f a).card := by
              calc k < T.card := hT_card
                _ = (Finset.univ.biUnion f).card := by rw [hT_eq]
                _ ≤ ∑ a : Fin (r + 1), (f a).card := Finset.card_biUnion_le
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, hne, hsum_gt⟩
          · intro f _ hprod_ne a ha
            exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ a) (by simp [b', ha]))
        · intro T₁ _ T₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro f hf1 hf2
          exact hne ((Finset.mem_filter.mp hf1).2.symm.trans (Finset.mem_filter.mp hf2).2)
      -- Group those tuples `f` by `j = ∑ a, (f a).card` and `s a = (f a).card`!
      have hgroup : ∑ f ∈ (Finset.univ : Finset (Fin (r + 1) → Finset E)).filter
            (fun f => (∀ a, f a ≠ ∅) ∧ k < ∑ a : Fin (r + 1), (f a).card),
            ∏ a : Fin (r + 1), |b' (f a)| ≤
          ∑ j ∈ Finset.Ioc k M,
            (((Finset.univ : Finset (Fin (r + 1) → Fin (j + 1))).filter
              (fun s => (∀ a, 1 ≤ (s a).val) ∧ ∑ a : Fin (r + 1), (s a).val = j)).card : ℝ) * q ^ j := by
        let Fset := (Finset.univ : Finset (Fin (r + 1) → Finset E)).filter
          (fun f => (∀ a, f a ≠ ∅) ∧ k < ∑ a : Fin (r + 1), (f a).card)
        let Fj : ℕ → Finset (Fin (r + 1) → Finset E) := fun j =>
          Fset.filter fun f => ∑ a : Fin (r + 1), (f a).card = j
        have hF_part : Fset = (Finset.Ioc k M).biUnion Fj := by
          ext f
          simp only [Finset.mem_biUnion, Finset.mem_Ioc, Fj, Finset.mem_filter, Fset,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hne, hgt⟩
            refine ⟨∑ a : Fin (r + 1), (f a).card, ⟨hgt, ?_⟩, ⟨hne, hgt⟩, rfl⟩
            calc ∑ a : Fin (r + 1), (f a).card
                ≤ ∑ _a : Fin (r + 1), Fintype.card E := Finset.sum_le_sum fun a _ => Finset.card_le_univ (f a)
              _ = (r + 1) * Fintype.card E := by simp
              _ ≤ N_max * Fintype.card E := Nat.mul_le_mul_right _ (by omega)
          · rintro ⟨j, _, ⟨hne, hgt⟩, _⟩; exact ⟨hne, hgt⟩
        have hF_sum : ∑ f ∈ Fset, ∏ a : Fin (r + 1), |b' (f a)| =
            ∑ j ∈ Finset.Ioc k M, ∑ f ∈ Fj j, ∏ a : Fin (r + 1), |b' (f a)| := by
          conv_lhs => rw [hF_part]
          rw [Finset.sum_biUnion]
          intro j₁ _ j₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro f hf1 hf2
          exact hne ((Finset.mem_filter.mp hf1).2.symm.trans (Finset.mem_filter.mp hf2).2)
        rw [hF_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        let Cj := (Finset.univ : Finset (Fin (r + 1) → Fin (j + 1))).filter
          (fun s => (∀ a, 1 ≤ (s a).val) ∧ ∑ a : Fin (r + 1), (s a).val = j)
        let Fs : (Fin (r + 1) → Fin (j + 1)) → Finset (Fin (r + 1) → Finset E) := fun s =>
          Finset.univ.filter fun f => ∀ a : Fin (r + 1), (f a).card = (s a).val
        have hFj_sub : Fj j ⊆ Cj.biUnion Fs := by
          intro f hf
          obtain ⟨hfF, hsumj⟩ := Finset.mem_filter.mp hf
          obtain ⟨hne, _⟩ := (Finset.mem_filter.mp hfF).2
          have hle_a : ∀ a : Fin (r + 1), (f a).card < j + 1 := fun a => by
            have := Finset.single_le_sum (f := fun a : Fin (r + 1) => (f a).card)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
            omega
          let s : Fin (r + 1) → Fin (j + 1) := fun a => ⟨(f a).card, hle_a a⟩
          refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_, hsumj⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ f, fun _ => rfl⟩⟩
          intro a
          exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (hne a))
        have hFs_bound : ∀ s ∈ Cj, ∑ f ∈ Fs s, ∏ a : Fin (r + 1), |b' (f a)| ≤ q ^ j := by
          intro s hs
          obtain ⟨hs_pos, hs_sum⟩ := (Finset.mem_filter.mp hs).2
          have hprod_eq : ∑ f ∈ Fs s, ∏ a : Fin (r + 1), |b' (f a)| =
              ∏ a : Fin (r + 1), ∑ U ∈ (Finset.univ : Finset (Finset E)).filter (fun U => U.card = (s a).val), |b' U| := by
            have h1 : (∏ a : Fin (r + 1),
                ∑ U ∈ (Finset.univ : Finset (Finset E)).filter (fun U => U.card = (s a).val), |b' U|) =
                ∑ f : Fin (r + 1) → Finset E,
                  ∏ a : Fin (r + 1), (if (f a).card = (s a).val then |b' (f a)| else 0) := by
              simp_rw [Finset.sum_filter]
              exact Fintype.prod_sum (fun (a : Fin (r + 1)) (U : Finset E) =>
                if U.card = (s a).val then |b' U| else 0)
            rw [h1]
            symm
            rw [← Finset.sum_filter_of_ne (p := fun f : Fin (r + 1) → Finset E => ∀ a, (f a).card = (s a).val)]
            · refine Finset.sum_congr rfl fun f hf => ?_
              refine Finset.prod_congr rfl fun a _ => by
                rw [ite_eq_left ((Finset.mem_filter.mp hf).2 a)]
            · intro f _ hne
              by_contra hall
              push Not at hall
              obtain ⟨a, ha⟩ := hall
              exact hne (Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha))
          rw [hprod_eq]
          calc ∏ a : Fin (r + 1),
                ∑ U ∈ (Finset.univ : Finset (Finset E)).filter (fun U => U.card = (s a).val), |b' U|
              ≤ ∏ a : Fin (r + 1), q ^ (s a).val := by
                refine Finset.prod_le_prod₀
                  (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) fun a _ => ?_
                have hcongr : ∑ U ∈ (Finset.univ : Finset (Finset E)).filter (fun U => U.card = (s a).val), |b' U| =
                    ∑ U ∈ (Finset.univ : Finset (Finset E)).filter (fun U => U.card = (s a).val), |b U| := by
                  refine Finset.sum_congr rfl fun U hU => ?_
                  have hne : U ≠ ∅ := by
                    intro h0; subst h0
                    have h1 : (∅ : Finset E).card = (s a).val := (Finset.mem_filter.mp hU).2
                    have h2 := hs_pos a
                    simp only [Finset.card_empty] at h1
                    omega
                  simp [b', hne]
                rw [hcongr]
                exact hb (s a).val (hs_pos a)
            _ = q ^ ∑ a : Fin (r + 1), (s a).val := Finset.prod_pow_eq_pow_sum _ _ _
            _ = q ^ j := by rw [hs_sum]
        have hFs_disj : Set.PairwiseDisjoint (Cj : Set (Fin (r + 1) → Fin (j + 1))) Fs := by
          intro s₁ _ s₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro f hf1 hf2
          apply hne; funext a; apply Fin.ext
          exact ((Finset.mem_filter.mp hf1).2 a).symm.trans ((Finset.mem_filter.mp hf2).2 a)
        calc ∑ f ∈ Fj j, ∏ a : Fin (r + 1), |b' (f a)|
            ≤ ∑ f ∈ Cj.biUnion Fs, ∏ a : Fin (r + 1), |b' (f a)| :=
              Finset.sum_le_sum_of_subset_of_nonneg hFj_sub (fun _ _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
          _ = ∑ s ∈ Cj, ∑ f ∈ Fs s, ∏ a : Fin (r + 1), |b' (f a)| :=
              Finset.sum_biUnion hFs_disj
          _ ≤ ∑ _s ∈ Cj, q ^ j := Finset.sum_le_sum hFs_bound
          _ = (Cj.card : ℝ) * q ^ j := by simp
      exact le_trans htri hgroup
    -- Swap sums over `r ∈ range N_max` and `j ∈ Ioc k M`, then inject into `posComps j`!
    have hcomp_sum : ∀ j ∈ Finset.Ioc k M,
        ∑ r ∈ Finset.range N_max,
          ((Finset.univ : Finset (Fin (r + 1) → Fin (j + 1))).filter
            (fun s => (∀ a, 1 ≤ (s a).val) ∧ ∑ a : Fin (r + 1), (s a).val = j)).card ≤
          2 ^ j := by
      intro j hj
      have hj1 : 1 ≤ j := by have := (Finset.mem_Ioc.mp hj).1; omega
      let enc : (r : ℕ) → (Fin (r + 1) → Fin (j + 1)) → List ℕ :=
        fun _ s => List.ofFn (fun a => (s a).val)
      have hcard_sigma : ∑ r ∈ Finset.range N_max,
          ((Finset.univ : Finset (Fin (r + 1) → Fin (j + 1))).filter
            (fun s => (∀ a, 1 ≤ (s a).val) ∧ ∑ a : Fin (r + 1), (s a).val = j)).card ≤
          (posComps j).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_le_card_of_injOn (fun p => enc p.1 p.2) ?_ ?_
        · intro p hp
          rcases Finset.mem_sigma.mp hp with ⟨_, hs⟩
          obtain ⟨hs_pos, hs_sum⟩ := (Finset.mem_filter.mp hs).2
          refine mem_posComps_of_pos_sum j (enc p.1 p.2) ?_ ?_ ?_
          · intro hemp
            have hlen := congrArg List.length hemp
            simp [enc] at hlen
          · intro x hx
            rw [List.mem_ofFn] at hx
            obtain ⟨a, rfl⟩ := hx
            exact hs_pos a
          · rw [List.sum_ofFn]; exact hs_sum
        · intro p₁ _ p₂ _ heq
          have hlen : p₁.1 + 1 = p₂.1 + 1 := by
            have := congrArg List.length heq
            simpa [enc] using this
          have hr_eq : p₁.1 = p₂.1 := by omega
          cases p₁ with
          | mk r₁ s₁ =>
            cases p₂ with
            | mk r₂ s₂ =>
              dsimp only at hr_eq
              subst hr_eq
              congr 1
              funext a
              apply Fin.ext
              have hget := congrArg (fun l : List ℕ => l[a.val]?) heq
              simp only [enc, List.getElem?_ofFn, a.isLt, ↓reduceDIte, Option.some.injEq] at hget
              exact hget
      calc ∑ r ∈ Finset.range N_max,
              ((Finset.univ : Finset (Fin (r + 1) → Fin (j + 1))).filter
                (fun s => (∀ a, 1 ≤ (s a).val) ∧ ∑ a : Fin (r + 1), (s a).val = j)).card
          ≤ (posComps j).card := hcard_sigma
        _ ≤ 2 ^ (j - 1) := card_posComps_le j
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le j 1)
    calc ∑ r ∈ Finset.range N_max, ∑ T ∈ Sk, |c r T|
        ≤ ∑ r ∈ Finset.range N_max, ∑ j ∈ Finset.Ioc k M,
            (((Finset.univ : Finset (Fin (r + 1) → Fin (j + 1))).filter
              (fun s => (∀ a, 1 ≤ (s a).val) ∧ ∑ a : Fin (r + 1), (s a).val = j)).card : ℝ) * q ^ j :=
          Finset.sum_le_sum hr_bound
      _ = ∑ j ∈ Finset.Ioc k M,
            (∑ r ∈ Finset.range N_max,
              (((Finset.univ : Finset (Fin (r + 1) → Fin (j + 1))).filter
                (fun s => (∀ a, 1 ≤ (s a).val) ∧ ∑ a : Fin (r + 1), (s a).val = j)).card : ℝ)) * q ^ j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ j ∈ Finset.Ioc k M, (2 : ℝ) ^ j * q ^ j := by
          refine Finset.sum_le_sum fun j hj => ?_
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 j)
          exact_mod_cast hcomp_sum j hj
      _ = ∑ j ∈ Finset.Ioc k M, (2 * q) ^ j :=
          Finset.sum_congr rfl fun j _ => (mul_pow 2 q j).symm
      _ ≤ (2 * q) ^ (k + 1) / (1 - 2 * q) := by
          by_cases hM : M ≤ k
          · have hemp : Finset.Ioc k M = ∅ := Finset.Ioc_eq_empty (not_lt.mpr hM)
            rw [hemp, Finset.sum_empty]
            exact div_nonneg (pow_nonneg (by linarith) _) (by linarith)
          · have hre : ∑ j ∈ Finset.Ioc k M, (2 * q) ^ j =
                (2 * q) ^ (k + 1) * ∑ m ∈ Finset.range (M - k), (2 * q) ^ m := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun j _ => j - (k + 1)) ?_ ?_ ?_ ?_
              · intro j hj; rw [Finset.mem_range]; have := Finset.mem_Ioc.mp hj; omega
              · intro j₁ hj₁ j₂ hj₂ heq; have := Finset.mem_Ioc.mp hj₁; have := Finset.mem_Ioc.mp hj₂; omega
              · intro m hm; rw [Finset.mem_range] at hm
                exact ⟨m + (k + 1), Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro j hj; have := (Finset.mem_Ioc.mp hj).1
                rw [← pow_add]; congr 1; omega
            rw [hre]
            have hsum_le : ∑ m ∈ Finset.range (M - k), (2 * q) ^ m ≤ (1 - 2 * q)⁻¹ := by
              rw [geom_sum_eq (by linarith : 2 * q ≠ 1)]
              have hpos : 0 < 1 - 2 * q := by linarith
              rw [← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ hpos, inv_mul_cancel₀ hpos.ne']
              linarith [pow_nonneg (by linarith : 0 ≤ 2 * q) (M - k)]
            calc (2 * q) ^ (k + 1) * ∑ m ∈ Finset.range (M - k), (2 * q) ^ m
                ≤ (2 * q) ^ (k + 1) * (1 - 2 * q)⁻¹ :=
                  mul_le_mul_of_nonneg_left hsum_le (pow_nonneg (by linarith) _)
              _ = (2 * q) ^ (k + 1) / (1 - 2 * q) := by rw [div_eq_mul_inv]
  exact le_trans hstep1 (habs_sum_summable.tsum_le_of_sum_range_le hpartial)

/-! ### Low-Energy Mean Approximation (Section 6.5) -/

/-- **Low-Energy Mean Approximation (`low_energy_mean_approx_z0`, Section 6.5)**:
    If `Proj` is an orthogonal projector of trace `d_p = 2^p`, `K` is traceless Hermitian on
    `Fin (2^p)`, `ω` is a unit vector on `α`, and
    `opNormBoundGen (Proj * (H - z₀ • 1) * Proj - K ⊗ₖ |ω⟩⟨ω|) err`, then
    `|(1 / 2^p) * Re Tr(Proj * H) - z₀| ≤ 2 * err`. -/
theorem low_energy_mean_approx_z0 {p : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α]
    {H Proj : Matrix (Fin (2 ^ p) × α) (Fin (2 ^ p) × α) ℂ}
    {K : Matrix (Fin (2 ^ p)) (Fin (2 ^ p)) ℂ}
    (hH : H.IsHermitian) (hProj_herm : Proj.IsHermitian) (hProj_idem : Proj * Proj = Proj)
    (hProj_tr : (Proj.trace).re = (2 ^ p : ℝ))
    (hK_herm : K.IsHermitian) (hK_tr : K.trace = 0)
    {ω : α → ℂ} {z₀ err : ℝ}
    (happrox : opNormBoundGen
      (Proj * (H - ((z₀ : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ p) × α) (Fin (2 ^ p) × α) ℂ)) * Proj -
        K ⊗ₖ ketBra ω ω) err) :
    |(1 / (2 ^ p : ℝ)) * ((Proj * H).trace).re - z₀| ≤ 2 * err := by
  set Y := Proj * (H - ((z₀ : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ p) × α) (Fin (2 ^ p) × α) ℂ)) * Proj
  set D := Y - K ⊗ₖ ketBra ω ω
  have hY_herm : Y.IsHermitian := by
    have hHs : (H - ((z₀ : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ p) × α) (Fin (2 ^ p) × α) ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hH.eq,
        RCLike.star_def, Complex.conj_ofReal]
    dsimp only [Y]
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, hProj_herm.eq, hHs.eq,
      Matrix.mul_assoc]
  have hD_herm : D.IsHermitian := by
    dsimp only [D]
    rw [Matrix.IsHermitian, conjTranspose_sub, hY_herm.eq, Matrix.conjTranspose_kronecker,
      hK_herm.eq, (ketBra_isHermitian ω).eq]
  -- Eigenvalues of projector `Proj` are in `{0, 1}`, and `#{i | λ_i(Proj) = 1} = 2^p`.
  have hProj_eig : ∀ i : Fin (2 ^ p) × α,
      hProj_herm.eigenvalues i = 0 ∨ hProj_herm.eigenvalues i = 1 := by
    intro i
    have hsq : hermFunGen hProj_herm (fun x => x * x) = hermFunGen hProj_herm id := by
      have hid : (fun x : ℝ => x) = id := rfl
      rw [← hermFunGen_mul, hid, hermFunGen_id, hProj_idem]
    set UP : Matrix (Fin (2 ^ p) × α) (Fin (2 ^ p) × α) ℂ :=
      (hProj_herm.eigenvectorUnitary : Matrix (Fin (2 ^ p) × α) (Fin (2 ^ p) × α) ℂ)
    have hUP1 : UP * UPᴴ = 1 := Unitary.coe_mul_star_self hProj_herm.eigenvectorUnitary
    have hUP2 : UPᴴ * UP = 1 := Unitary.coe_star_mul_self hProj_herm.eigenvectorUnitary
    have hdiag : Matrix.diagonal (fun k => ((hProj_herm.eigenvalues k * hProj_herm.eigenvalues k : ℝ) : ℂ)) =
        Matrix.diagonal (fun k => ((hProj_herm.eigenvalues k : ℝ) : ℂ)) := by
      have h1 := congrArg (fun M => UPᴴ * M * UP) hsq
      unfold hermFunGen at h1
      change UPᴴ * (UP * Matrix.diagonal (fun k => ((hProj_herm.eigenvalues k * hProj_herm.eigenvalues k : ℝ) : ℂ)) * UPᴴ) * UP =
        UPᴴ * (UP * Matrix.diagonal (fun k => ((hProj_herm.eigenvalues k : ℝ) : ℂ)) * UPᴴ) * UP at h1
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc UPᴴ UP, hUP2, Matrix.one_mul] at h1
      simpa only [← Matrix.mul_assoc, hUP2, Matrix.mul_one] using h1
    have hi := congr_fun (congr_fun hdiag i) i
    simp only [Matrix.diagonal_apply_eq] at hi
    have hre : hProj_herm.eigenvalues i * hProj_herm.eigenvalues i = hProj_herm.eigenvalues i :=
      Complex.ofReal_inj.mp hi
    have hfac : hProj_herm.eigenvalues i * (hProj_herm.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  set S_Proj := Finset.univ.filter fun i : Fin (2 ^ p) × α => hProj_herm.eigenvalues i = 1
  have hSProj_card : S_Proj.card = 2 ^ p := by
    have htr_sum : (Proj.trace).re = ∑ i : Fin (2 ^ p) × α, hProj_herm.eigenvalues i := by
      have h := hermFunGen_trace_re hProj_herm id
      rwa [hermFunGen_id] at h
    have hsum_card : ∑ i : Fin (2 ^ p) × α, hProj_herm.eigenvalues i = (S_Proj.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => hProj_herm.eigenvalues i = 1)]
      have h1 : ∑ i ∈ S_Proj, hProj_herm.eigenvalues i = (S_Proj.card : ℝ) := by
        calc ∑ i ∈ S_Proj, hProj_herm.eigenvalues i = ∑ _i ∈ S_Proj, (1 : ℝ) :=
              Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
          _ = (S_Proj.card : ℝ) := by simp
      have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ hProj_herm.eigenvalues i = 1),
          hProj_herm.eigenvalues i = 0 :=
        Finset.sum_eq_zero fun i hi => (hProj_eig i).resolve_right (Finset.mem_filter.mp hi).2
      rw [h1, h2, add_zero]
    have heq : (S_Proj.card : ℝ) = (2 ^ p : ℝ) := by linarith
    exact_mod_cast heq
  -- Bound the number of nonzero eigenvalues of `D` by `2 * 2^p`.
  set S_nz := Finset.univ.filter fun i : Fin (2 ^ p) × α => hD_herm.eigenvalues i ≠ 0
  set UP : Matrix (Fin (2 ^ p) × α) (Fin (2 ^ p) × α) ℂ :=
    (hProj_herm.eigenvectorUnitary : Matrix (Fin (2 ^ p) × α) (Fin (2 ^ p) × α) ℂ)
  set UD : Matrix (Fin (2 ^ p) × α) (Fin (2 ^ p) × α) ℂ :=
    (hD_herm.eigenvectorUnitary : Matrix (Fin (2 ^ p) × α) (Fin (2 ^ p) × α) ℂ)
  have hUD2 : UDᴴ * UD = 1 := Unitary.coe_star_mul_self hD_herm.eigenvectorUnitary
  let φ : (Fin (2 ^ p) × α → ℂ) →ₗ[ℂ] ({i // i ∈ S_Proj} → ℂ) × (Fin (2 ^ p) → ℂ) :=
    { toFun := fun v => (fun i => (UPᴴ *ᵥ v) i.1, fun r => star ω ⬝ᵥ fun a => v (r, a))
      map_add' := fun v₁ v₂ => by
        ext
        · simp [mulVec_add]
        · simp [dotProduct, Finset.sum_add_distrib, mul_add]
      map_smul' := fun s v => by
        ext
        · simp [mulVec_smul]
        · simp [dotProduct, Finset.mul_sum, mul_left_comm] }
  let embed : ({i // i ∈ S_nz} → ℂ) →ₗ[ℂ] (Fin (2 ^ p) × α → ℂ) :=
    { toFun := fun c => UD *ᵥ fun k => if hk : k ∈ S_nz then c ⟨k, hk⟩ else 0
      map_add' := fun c₁ c₂ => by
        have hvec : (fun k => if hk : k ∈ S_nz then (c₁ + c₂) ⟨k, hk⟩ else 0) =
            (fun k => if hk : k ∈ S_nz then c₁ ⟨k, hk⟩ else 0) +
            (fun k => if hk : k ∈ S_nz then c₂ ⟨k, hk⟩ else 0) := by
          funext k; by_cases hk : k ∈ S_nz <;> simp [hk]
        rw [hvec, mulVec_add]
      map_smul' := fun s c => by
        have hvec : (fun k => if hk : k ∈ S_nz then (s • c) ⟨k, hk⟩ else 0) =
            s • (fun k => if hk : k ∈ S_nz then c ⟨k, hk⟩ else 0) := by
          funext k; by_cases hk : k ∈ S_nz <;> simp [hk]
        rw [hvec, mulVec_smul]; rfl }
  have hinj : Function.Injective (φ.comp embed) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have hφ0 : φ (embed c) = 0 := LinearMap.mem_ker.mp hc
    set v := embed c
    have hProjv : Proj *ᵥ v = 0 := by
      have hUPv : ∀ i ∈ S_Proj, (UPᴴ *ᵥ v) i = 0 := fun i hi =>
        congr_fun (congrArg Prod.fst hφ0) ⟨i, hi⟩
      rw [herm_spectral_decomp hProj_herm]
      change (UP * Matrix.diagonal (fun i => ((hProj_herm.eigenvalues i : ℝ) : ℂ)) * UPᴴ) *ᵥ v = 0
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hdiag0 : Matrix.diagonal (fun i => ((hProj_herm.eigenvalues i : ℝ) : ℂ)) *ᵥ (UPᴴ *ᵥ v) = 0 := by
        ext i; simp only [mulVec_diagonal, Pi.zero_apply]
        by_cases hi : i ∈ S_Proj
        · rw [hUPv i hi, mul_zero]
        · have h0 := (hProj_eig i).resolve_right (fun h1 => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩))
          rw [h0, Complex.ofReal_zero, zero_mul]
      rw [hdiag0, mulVec_zero]
    have hKkbv : (K ⊗ₖ ketBra ω ω) *ᵥ v = 0 := by
      have hdot0 : ∀ r : Fin (2 ^ p), (star ω ⬝ᵥ fun a => v (r, a)) = 0 := fun r =>
        congr_fun (congrArg Prod.snd hφ0) r
      ext ⟨r, a⟩
      simp only [mulVec, dotProduct, Matrix.kroneckerMap_apply, ketBra, outer, Matrix.of_apply,
        Pi.zero_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun r' _ => ?_
      have h1 : ∑ b : α, K r r' * (ω a * star (ω b)) * v (r', b) =
          (K r r' * ω a) * (star ω ⬝ᵥ fun b => v (r', b)) := by
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [h1, hdot0 r', mul_zero]
    have hDv : D *ᵥ v = 0 := by
      dsimp only [D, Y]
      rw [sub_mulVec, hKkbv, sub_zero, ← Matrix.mulVec_mulVec, hProjv, mulVec_zero]
    have hdiag_w : Matrix.diagonal (fun k => ((hD_herm.eigenvalues k : ℝ) : ℂ)) *ᵥ
        (fun k => if hk : k ∈ S_nz then c ⟨k, hk⟩ else 0) = 0 := by
      have h1 : UDᴴ *ᵥ (D *ᵥ v) = 0 := by rw [hDv, mulVec_zero]
      rw [herm_spectral_decomp hD_herm] at h1
      change UDᴴ *ᵥ ((UD * Matrix.diagonal (fun k => ((hD_herm.eigenvalues k : ℝ) : ℂ)) * UDᴴ) *ᵥ
        (UD *ᵥ fun k => if hk : k ∈ S_nz then c ⟨k, hk⟩ else 0)) = 0 at h1
      simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc UDᴴ UD, hUD2,
        Matrix.one_mul, Matrix.mul_one] using h1
    funext ⟨k, hk⟩
    have hk0 := congr_fun hdiag_w k
    simp only [mulVec_diagonal, hk, ↓reduceDIte, Pi.zero_apply] at hk0
    have hne : ((hD_herm.eigenvalues k : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp hk).2
    exact (mul_eq_zero.mp hk0).resolve_left hne
  have hSnz_le : S_nz.card ≤ 2 * 2 ^ p := by
    have hfr := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_fin, hSProj_card] at hfr
    omega
  -- Bound `|(D.trace).re| ≤ 2 * 2^p * err`.
  have hD_tr_bound : |(D.trace).re| ≤ (2 * (2 ^ p : ℝ)) * err := by
    have htr_sum : (D.trace).re = ∑ i ∈ S_nz, hD_herm.eigenvalues i := by
      have h := hermFunGen_trace_re hD_herm id
      rw [hermFunGen_id] at h
      simp only [id_eq] at h
      rw [h, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => hD_herm.eigenvalues i ≠ 0)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ hD_herm.eigenvalues i ≠ 0),
          hD_herm.eigenvalues i = 0 :=
        Finset.sum_eq_zero fun i hi => not_not.mp (Finset.mem_filter.mp hi).2
      rw [h0, add_zero]
    rw [htr_sum]
    calc |∑ i ∈ S_nz, hD_herm.eigenvalues i|
        ≤ ∑ i ∈ S_nz, |hD_herm.eigenvalues i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S_nz, err := Finset.sum_le_sum fun i _ => opNormBoundGen_herm_eigenvalue_le hD_herm happrox i
      _ = (S_nz.card : ℝ) * err := by simp
      _ ≤ (2 * (2 ^ p : ℝ)) * err := by
          refine mul_le_mul_of_nonneg_right ?_ happrox.1
          exact_mod_cast hSnz_le
  -- Evaluate `(D.trace).re = ((Proj * H).trace).re - z₀ * 2^p`.
  have hD_tr_eq : (D.trace).re = ((Proj * H).trace).re - z₀ * (2 ^ p : ℝ) := by
    dsimp only [D, Y]
    rw [Matrix.trace_sub, trace_kronecker, hK_tr, zero_mul, sub_zero]
    have hcyc : (Proj * (H - ((z₀ : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ p) × α) (Fin (2 ^ p) × α) ℂ)) * Proj).trace =
        (Proj * H).trace - ((z₀ : ℝ) : ℂ) * Proj.trace := by
      rw [Matrix.trace_mul_comm _ Proj, ← Matrix.mul_assoc, hProj_idem, mul_sub, Matrix.trace_sub,
        Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    rw [hcyc, Complex.sub_re, Complex.re_ofReal_mul, hProj_tr]
  rw [hD_tr_eq] at hD_tr_bound
  have h2p_pos : (0 : ℝ) < (2 ^ p : ℝ) := by positivity
  have hdiv : (1 / (2 ^ p : ℝ)) * ((Proj * H).trace).re - z₀ =
      (((Proj * H).trace).re - z₀ * (2 ^ p : ℝ)) / (2 ^ p : ℝ) := by
    field_simp [h2p_pos.ne']
  rw [hdiv, abs_div, abs_of_pos h2p_pos, div_le_iff₀ h2p_pos]
  linarith

/-- Helper: under the Section 6.2 filter approximation (`ε < 1/2`), `lowEnergyProj hH B ε` has
    exact trace `2^N`. -/
lemma lowEnergyProj_trace_re {N : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α]
    {H : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ} (hH : H.IsHermitian)
    {B ε : ℝ} (hB : 0 < B) (hε : ε < 1 / 2)
    {ω : α → ℂ} (hω : normSqG ω = 1)
    (hA_P : opNormBoundGen
      (filterA hH B - (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ ketBra ω ω) ε) :
    ((lowEnergyProj hH B ε).trace).re = (2 ^ N : ℝ) := by
  have hHs := shiftedHam_isHermitian hH B
  have hspec := low_energy_spectrum_of_filter_approx hHs hB hε hω hA_P
  unfold lowEnergyProj
  rw [hermFunGen_trace_re]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  exact_mod_cast hspec.1

end
end QMC.DiamondWires.PauliCluster
