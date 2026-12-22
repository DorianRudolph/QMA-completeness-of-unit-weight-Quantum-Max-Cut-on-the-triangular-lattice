import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic
import QMC.Spin.Operators
import QMC.Reduction.SpectralCalculus
import QMC.QMA.SpectralApprox

/-!
# Diamond Wires Foundation: Spin Cells, Projection Bound, Schur Complement & Spectral Calculus

Core definitions and operator inequalities for the diamond-wires construction :

1. **Spin-units bond operators** (`spinDot`): `s_i · s_j = h_{ij} / 4 = Swap_{ij}/2 - I/4`,
   exact Rayleigh bounds (`-3/4 ≤ ⟨s_i · s_j⟩ ≤ 1/4`) and operator norm bound `3/4`.
2. **Projection bound (`lem_projection`, `lem_projection_isometry`, Section 2, Lemma 1)**:
   For Hermitian `H₀ ≥ 0` with ground projector `P` and gap `g > 0`, and Hermitian `V` with
   `‖V‖ ≤ v < g/2`, `μ - v² / (g - 2v) ≤ E(H₀ + V) ≤ μ`.
3. **Schur-complement operator lower bound** (`schur_complement_lower_bound`):
   `H ≥ P (H - (E_⊥ - μ)⁻¹ V Q V) P + μ Q` whenever `Q H Q ≥ E_⊥ Q` and `μ < E_⊥`.
4. **General-index Hermitian functional calculus, matrix exponential (`hermExp`), partition
   function (`partFn`), unitary invariance, and Courant–Fischer / Weyl trace monotonicity**
   (`partFn_antitone_of_rayleigh_le`).
5. **Spin-1 triplet embedding** (`tripEmb : Matrix (Fin 4) (Fin 3) ℂ`) and the 12-dimensional
   active diamond cell `(a, D, b)` (`cellHam`, `cellSinglet`).
-/

namespace QMC.DiamondWires

open Matrix BigOperators Finset
open scoped ComplexOrder Kronecker
open QMC.Spin QMC.Reduction QMC.Preconditions.BDL QMC.QMA.SpectralApprox

noncomputable section

/-! ## Section 0: Clean Spectral Decomposition Helper -/

lemma herm_spectral_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

lemma herm_rayleigh_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ι → ℂ) :
    let c : ι → ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ x
    (star x ⬝ᵥ (A *ᵥ x)).re = ∑ i : ι, hA.eigenvalues i * Complex.normSq (c i) ∧
    ∑ i : ι, Complex.normSq (x i) = ∑ i : ι, Complex.normSq (c i) := by
  intro c
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hray : (star x ⬝ᵥ (A *ᵥ x)).re = ∑ i : ι, hA.eigenvalues i * Complex.normSq (c i) := by
    have hA_eq : A = U * D * Uᴴ := herm_spectral_decomp hA
    have hstep : star x ⬝ᵥ (A *ᵥ x) = star c ⬝ᵥ (D *ᵥ c) := by
      calc star x ⬝ᵥ (A *ᵥ x)
          = star x ⬝ᵥ ((U * D * Uᴴ) *ᵥ x) := by rw [hA_eq]
        _ = star x ⬝ᵥ (U *ᵥ (D *ᵥ c)) := by
            dsimp only [c, U]
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (star x ᵥ* U) ⬝ᵥ (D *ᵥ c) := by rw [dotProduct_mulVec]
        _ = star c ⬝ᵥ (D *ᵥ c) := by
            dsimp only [c, U]; rw [star_mulVec, conjTranspose_conjTranspose]
    rw [hstep]
    simp only [dotProduct, D, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.star_def, mul_comm ((hA.eigenvalues i : ℝ) : ℂ) (c i), ← mul_assoc,
      Complex.conj_mul', Complex.re_mul_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq, mul_comm]
  have hnorm : ∑ i : ι, Complex.normSq (x i) = ∑ i : ι, Complex.normSq (c i) := by
    have hdot : star c ⬝ᵥ c = star x ⬝ᵥ x := by
      calc star c ⬝ᵥ c
          = star (Uᴴ *ᵥ x) ⬝ᵥ (Uᴴ *ᵥ x) := rfl
        _ = (star x ᵥ* U) ⬝ᵥ (Uᴴ *ᵥ x) := by rw [star_mulVec, conjTranspose_conjTranspose]
        _ = star x ⬝ᵥ ((U * Uᴴ) *ᵥ x) := by rw [← dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = star x ⬝ᵥ x := by rw [hUU, one_mulVec]
    have hre : ∀ v : ι → ℂ, (star v ⬝ᵥ v).re = ∑ i : ι, Complex.normSq (v i) := fun v => by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [← hre x, ← hre c, hdot]
  exact ⟨hray, hnorm⟩

/-! ## Section 1: Spin-Units Bond Operators -/

/-- Spin-units Heisenberg bond interaction `s_i · s_j = (X_i X_j + Y_i Y_j + Z_i Z_j) / 4`. -/
def spinDot (n : ℕ) (i j : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((4 : ℂ)⁻¹) • heisenberg n i j

lemma four_smul_spinDot (n : ℕ) (i j : Fin n) :
    (4 : ℂ) • spinDot n i j = heisenberg n i j := by
  unfold spinDot
  rw [smul_smul]
  norm_num

lemma spinDot_isHermitian (n : ℕ) (i j : Fin n) : (spinDot n i j).IsHermitian := by
  unfold spinDot
  rw [IsHermitian, conjTranspose_smul, (heisenberg_isHermitian n i j).eq]
  have h4 : star ((4 : ℂ)⁻¹) = (4 : ℂ)⁻¹ := by simp
  rw [h4]

lemma spinDot_eq_half_swap_sub_quarter (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    spinDot n i j = ((2 : ℂ)⁻¹) • swapOp n i j - ((4 : ℂ)⁻¹) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  unfold spinDot
  rw [heisenberg_eq_two_swap_sub_one n hij, smul_sub, smul_smul]
  congr 1
  congr 1
  norm_num

lemma singletProj_eq_quarter_sub_spinDot (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    singletProj n i j = ((4 : ℂ)⁻¹) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) - spinDot n i j := by
  rw [spinDot_eq_half_swap_sub_quarter n hij]
  unfold singletProj
  ext r c
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma rayleigh_spinDot_bounds (n : ℕ) {i j : Fin n} (hij : i ≠ j)
    {v : Fin (2 ^ n) → ℂ} (hv : normSq v = 1) :
    -(3 / 4 : ℝ) ≤ rayleigh (spinDot n i j) v ∧ rayleigh (spinDot n i j) v ≤ (1 / 4 : ℝ) := by
  have hP := rayleigh_singletProj_bounds n i j hv
  have heq : spinDot n i j = (((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) -
      singletProj n i j := by
    have h1 := singletProj_eq_quarter_sub_spinDot n hij
    have hc : ((1 / 4 : ℝ) : ℂ) = (4 : ℂ)⁻¹ := by push_cast; ring
    rw [hc]
    exact eq_sub_of_add_eq (by rw [h1]; abel)
  have hray : rayleigh (spinDot n i j) v = (1 / 4 : ℝ) - rayleigh (singletProj n i j) v := by
    rw [heq, rayleigh_sub, rayleigh_real_smul, rayleigh_one hv, mul_one]
  constructor <;> linarith

lemma opNormBound_spinDot (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    opNormBound (spinDot n i j) (3 / 4) := by
  have hH := spinDot_isHermitian n i j
  refine ⟨by norm_num, fun v => ?_⟩
  have h1 : ∀ k : Fin (2 ^ n), |hH.eigenvalues k| ≤ 3 / 4 := fun k => by
    let u : Fin (2 ^ n) → ℂ := ⇑(hH.eigenvectorBasis k)
    have hu : normSq u = 1 := vNormSq_eigenvectorBasis hH k
    have hru : rayleigh (spinDot n i j) u = hH.eigenvalues k := by
      unfold rayleigh
      have heig : spinDot n i j *ᵥ u = ((hH.eigenvalues k : ℝ) : ℂ) • u := by
        simpa [u, RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis k
      rw [heig, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, normSq_eq_dotProduct_re, hu, mul_one]
    have hb := rayleigh_spinDot_bounds n hij hu
    rw [hru] at hb
    rw [abs_le]
    exact ⟨hb.1, by linarith⟩
  have hsq : ∀ k : Fin (2 ^ n), (hH.eigenvalues k) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := fun k => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h1 k) 2
  let U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := (hH.eigenvectorUnitary : Matrix _ _ ℂ)
  let D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
    Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ))
  have hUDU : spinDot n i j = U * D * Uᴴ := herm_spectral_decomp hH
  have hU_star : Uᴴ * U = 1 := eigUnitary_star_mul hH
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  let w : Fin (2 ^ n) → ℂ := Uᴴ *ᵥ v
  have hw_norm : vNormSq w = vNormSq v :=
    normSq_isometry (by rw [conjTranspose_conjTranspose]; exact hU_mul) v
  have hAv : vNormSq (spinDot n i j *ᵥ v) = vNormSq (D *ᵥ w) := by
    have hact : spinDot n i j *ᵥ v = U *ᵥ (D *ᵥ w) := by
      dsimp only [w]
      rw [hUDU, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hact]
    exact normSq_isometry hU_star (D *ᵥ w)
  rw [hAv, ← hw_norm]
  unfold vNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hDw : (D *ᵥ w) k = ((hH.eigenvalues k : ℝ) : ℂ) * w k := by simp [D, mulVec_diagonal]
  rw [hDw, map_mul, Complex.normSq_ofReal, ← sq]
  exact mul_le_mul_of_nonneg_right (hsq k) (Complex.normSq_nonneg _)

/-! ## Section 2: Projection Bound (Lemma 1) -/

/-- Auxiliary real inner-product Cauchy–Schwarz for `Fin d → ℂ`:
    `|Re ⟨u, V w⟩| ≤ M * √(normSq u) * √(normSq w)` whenever `opNormBound V M`. -/
lemma abs_re_dot_mulVec_le {d : ℕ} {V : Matrix (Fin d) (Fin d) ℂ} {M : ℝ}
    (hV : opNormBound V M) (u w : Fin d → ℂ) :
    |(star u ⬝ᵥ (V *ᵥ w)).re| ≤ M * Real.sqrt (normSq u) * Real.sqrt (normSq w) := by
  have hcs := re_dot_sq_le_vNormSq_mul u (V *ᵥ w)
  have hVw := hV.2 w
  have hsq : |(star u ⬝ᵥ (V *ᵥ w)).re| ^ 2 ≤ (M * Real.sqrt (normSq u) * Real.sqrt (normSq w)) ^ 2 := by
    rw [sq_abs]
    have h1 : (M * Real.sqrt (normSq u) * Real.sqrt (normSq w)) ^ 2 =
        M ^ 2 * normSq u * normSq w := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (normSq_nonneg u), Real.sq_sqrt (normSq_nonneg w)]
    rw [h1]
    calc ((star u ⬝ᵥ (V *ᵥ w)).re) ^ 2
        ≤ normSq u * normSq (V *ᵥ w) := hcs
      _ ≤ normSq u * (M ^ 2 * normSq w) := mul_le_mul_of_nonneg_left hVw (normSq_nonneg u)
      _ = M ^ 2 * normSq u * normSq w := by ring
  have hrhs : 0 ≤ M * Real.sqrt (normSq u) * Real.sqrt (normSq w) :=
    mul_nonneg (mul_nonneg hV.1 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  nlinarith [abs_nonneg (star u ⬝ᵥ (V *ᵥ w)).re]

private lemma herm_dot_symm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (u w : Fin d → ℂ) :
    star w ⬝ᵥ (A *ᵥ u) = star (star u ⬝ᵥ (A *ᵥ w)) := by
  calc star w ⬝ᵥ (A *ᵥ u)
      = star (star (A *ᵥ u) ⬝ᵥ w) := by
          simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = star ((star u ᵥ* Aᴴ) ⬝ᵥ w) := by rw [star_mulVec]
    _ = star (star u ⬝ᵥ (A *ᵥ w)) := by rw [hA.eq, ← dotProduct_mulVec]

/-- **Lemma 1 (Projection Bound, `lem:projection`)**:
    Let `H₀` be Hermitian with ground energy `0` on the range of orthogonal projector `P`
    (nonempty range) and gap `g > 0` on `ran (1 - P)`. Let `V` be Hermitian with `opNormBound V v`
    and `2 * v < g`. Letting `μ = inf_{‖u‖=1, P u = u} ⟨u, V u⟩`, we have
    `μ - v² / (g - 2v) ≤ groundEnergy (H₀ + V) ≤ μ`. -/
theorem lem_projection {d : ℕ} (hd : 0 < d)
    {H₀ V P : Matrix (Fin d) (Fin d) ℂ}
    (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian)
    (hPherm : P.IsHermitian) (hPidem : P * P = P)
    (hPne : ∃ u : Fin d → ℂ, normSq u = 1 ∧ P *ᵥ u = u)
    (hH₀P : H₀ * P = 0)
    {g v : ℝ} (_hg : 0 < g) (hv : opNormBound V v) (h2v : 2 * v < g)
    (hgap : ∀ w : Fin d → ℂ, g * normSq ((1 - P) *ᵥ w) ≤ rayleigh H₀ ((1 - P) *ᵥ w)) :
    let μ := sInf { r : ℝ | ∃ u : Fin d → ℂ, normSq u = 1 ∧ P *ᵥ u = u ∧ rayleigh V u = r }
    μ - v ^ 2 / (g - 2 * v) ≤ groundEnergy (H₀ + V) ∧ groundEnergy (H₀ + V) ≤ μ := by
  intro μ
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, Matrix.mul_one, hPidem, sub_self]
  have hPH₀ : P * H₀ = 0 := by
    have h1 := congrArg conjTranspose hH₀P
    rwa [conjTranspose_mul, hPherm.eq, hH₀.eq, conjTranspose_zero] at h1
  let S_P : Set ℝ := { r : ℝ | ∃ u : Fin d → ℂ, normSq u = 1 ∧ P *ᵥ u = u ∧ rayleigh V u = r }
  have hS_ne : S_P.Nonempty := by
    obtain ⟨u, hu1, hPu⟩ := hPne
    exact ⟨rayleigh V u, u, hu1, hPu, rfl⟩
  have hray_V : ∀ w : Fin d → ℂ, |rayleigh V w| ≤ v * normSq w := (rayleighBound_of_opNormBound hv).2
  have hS_bdd : BddBelow S_P := by
    refine ⟨-v, ?_⟩
    rintro _ ⟨u, hu1, _, rfl⟩
    have := hray_V u; rw [hu1, mul_one] at this; exact (abs_le.mp this).1
  have hμ_abs : |μ| ≤ v := by
    rw [abs_le]
    constructor
    · exact le_csInf hS_ne fun r ⟨u, hu1, _, hr⟩ => by
        subst hr; have := hray_V u; rw [hu1, mul_one] at this; exact (abs_le.mp this).1
    · obtain ⟨u, hu1, hPu⟩ := hPne
      have hle : μ ≤ rayleigh V u := csInf_le hS_bdd ⟨u, hu1, hPu, rfl⟩
      have := hray_V u; rw [hu1, mul_one] at this; linarith [(abs_le.mp this).2]
  constructor
  · rw [le_groundEnergy_iff hd]
    intro ψ hψ
    let α : Fin d → ℂ := P *ᵥ ψ
    let β : Fin d → ℂ := (1 - P) *ᵥ ψ
    have hψ_split : ψ = α + β := by dsimp only [α, β]; rw [sub_mulVec, one_mulVec]; abel
    have hα_P : P *ᵥ α = α := by dsimp only [α]; rw [mulVec_mulVec, hPidem]
    have hαβ_orth : star α ⬝ᵥ β = 0 := by
      dsimp only [α, β]
      calc star (P *ᵥ ψ) ⬝ᵥ ((1 - P) *ᵥ ψ)
          = (star ψ ᵥ* Pᴴ) ⬝ᵥ ((1 - P) *ᵥ ψ) := by rw [star_mulVec]
        _ = star ψ ⬝ᵥ (Pᴴ *ᵥ ((1 - P) *ᵥ ψ)) := (dotProduct_mulVec _ _ _).symm
        _ = star ψ ⬝ᵥ ((P * (1 - P)) *ᵥ ψ) := by rw [hPherm.eq, mulVec_mulVec]
        _ = 0 := by rw [hPQ, zero_mulVec, dotProduct_zero]
    have hnorm_split : normSq α + normSq β = 1 := by
      rw [← normSq_add_orth hαβ_orth, ← hψ_split, hψ]
    have hH₀_ray : rayleigh H₀ ψ = rayleigh H₀ β := by
      unfold rayleigh
      have hH₀α : H₀ *ᵥ α = 0 := by dsimp only [α]; rw [mulVec_mulVec, hH₀P, zero_mulVec]
      have hH₀ψ : H₀ *ᵥ ψ = H₀ *ᵥ β := by rw [hψ_split, mulVec_add, hH₀α, zero_add]
      have hαH₀β : star α ⬝ᵥ (H₀ *ᵥ β) = 0 := by
        dsimp only [α]
        calc star (P *ᵥ ψ) ⬝ᵥ (H₀ *ᵥ β)
            = (star ψ ᵥ* Pᴴ) ⬝ᵥ (H₀ *ᵥ β) := by rw [star_mulVec]
          _ = star ψ ⬝ᵥ ((P * H₀) *ᵥ β) := by rw [hPherm.eq, ← dotProduct_mulVec, mulVec_mulVec]
          _ = 0 := by rw [hPH₀, zero_mulVec, dotProduct_zero]
      rw [hH₀ψ]
      conv_lhs => rw [hψ_split]
      rw [star_add, add_dotProduct, hαH₀β, zero_add]
    have hH₀_ge : g * normSq β ≤ rayleigh H₀ ψ := by rw [hH₀_ray]; exact hgap ψ
    have hV_split : rayleigh V ψ = rayleigh V α + rayleigh V β + 2 * (star α ⬝ᵥ (V *ᵥ β)).re := by
      unfold rayleigh
      conv_lhs => rw [hψ_split]
      rw [mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
        herm_dot_symm hV α β, Complex.add_re, Complex.add_re, Complex.add_re,
        RCLike.star_def, Complex.conj_re]
      ring
    have hVα_ge : μ * normSq α ≤ rayleigh V α := by
      by_cases hα0 : normSq α = 0
      · have hαz : α = 0 := by
          ext k
          have hk : Complex.normSq (α k) ≤ 0 := by
            rw [← hα0]
            exact Finset.single_le_sum (fun x _ => Complex.normSq_nonneg _) (Finset.mem_univ k)
          exact Complex.normSq_eq_zero.mp (le_antisymm hk (Complex.normSq_nonneg _))
        rw [hα0, hαz]; simp [rayleigh]
      · have hαpos : 0 < normSq α := lt_of_le_of_ne (normSq_nonneg α) (Ne.symm hα0)
        set c := (Real.sqrt (normSq α))⁻¹
        let u : Fin d → ℂ := (c : ℂ) • α
        have hc_sq : c ^ 2 = (normSq α)⁻¹ := by dsimp only [c]; rw [inv_pow, Real.sq_sqrt hαpos.le]
        have hu1 : normSq u = 1 := by
          dsimp only [u]
          rw [normSq_smul, Complex.normSq_ofReal, ← sq, hc_sq, inv_mul_cancel₀ hα0]
        have hPu : P *ᵥ u = u := by dsimp only [u]; rw [mulVec_smul, hα_P]
        have hμ_le : μ ≤ rayleigh V u := csInf_le hS_bdd ⟨u, hu1, hPu, rfl⟩
        have hru : rayleigh V u = (normSq α)⁻¹ * rayleigh V α := by
          dsimp only [u]; rw [rayleigh_smul_vec, hc_sq]
        rw [hru] at hμ_le
        have hmul := mul_le_mul_of_nonneg_left hμ_le hαpos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hα0, one_mul, mul_comm] at hmul
    set z := Real.sqrt (normSq β)
    have hz_nn : 0 ≤ z := Real.sqrt_nonneg _
    have hz_sq : z ^ 2 = normSq β := Real.sq_sqrt (normSq_nonneg β)
    have hα_le1 : Real.sqrt (normSq α) ≤ 1 := by
      have : normSq α ≤ 1 := by linarith [normSq_nonneg β]
      calc Real.sqrt (normSq α) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt this
        _ = 1 := Real.sqrt_one
    have hcross : |(star α ⬝ᵥ (V *ᵥ β)).re| ≤ v * z := by
      calc |(star α ⬝ᵥ (V *ᵥ β)).re|
          ≤ v * Real.sqrt (normSq α) * z := abs_re_dot_mulVec_le hv α β
        _ ≤ v * 1 * z := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hα_le1 hv.1) hz_nn
        _ = v * z := by ring
    have hVβ : |rayleigh V β| ≤ v * z ^ 2 := by rw [hz_sq]; exact hray_V β
    have hquad : μ + (g - 2 * v) * z ^ 2 - 2 * v * z ≤ rayleigh (H₀ + V) ψ := by
      rw [rayleigh_add, hV_split]
      have hα_eq : normSq α = 1 - z ^ 2 := by linarith
      rw [hα_eq] at hVα_ge
      rw [← hz_sq] at hH₀_ge
      have hμ_ub : μ ≤ v := (abs_le.mp hμ_abs).2
      have h1 : -(v * z ^ 2) ≤ rayleigh V β := (abs_le.mp hVβ).1
      have h2 : -(v * z) ≤ (star α ⬝ᵥ (V *ᵥ β)).re := (abs_le.mp hcross).1
      nlinarith [sq_nonneg z]
    have hg2v_pos : 0 < g - 2 * v := by linarith
    have hcomp : 0 ≤ (g - 2 * v) * (z - v / (g - 2 * v)) ^ 2 :=
      mul_nonneg hg2v_pos.le (sq_nonneg _)
    have halg : (g - 2 * v) * z ^ 2 - 2 * v * z =
        (g - 2 * v) * (z - v / (g - 2 * v)) ^ 2 - v ^ 2 / (g - 2 * v) := by
      have hne : g - 2 * v ≠ 0 := ne_of_gt hg2v_pos
      field_simp [hne]; ring
    linarith
  · refine le_csInf hS_ne ?_
    rintro r ⟨u, hu1, hPu, rfl⟩
    have hH₀u : H₀ *ᵥ u = 0 := by
      calc H₀ *ᵥ u = H₀ *ᵥ (P *ᵥ u) := by rw [hPu]
        _ = (H₀ * P) *ᵥ u := by rw [mulVec_mulVec]
        _ = 0 := by rw [hH₀P, zero_mulVec]
    have hray : rayleigh (H₀ + V) u = rayleigh V u := by
      rw [rayleigh_add]; unfold rayleigh; rw [hH₀u, dotProduct_zero, Complex.zero_re, zero_add]
    rw [← hray]
    exact groundEnergy_le_rayleigh (H₀ + V) hu1

/-- Isometry-packaged form of `lem_projection`: when `P = W * Wᴴ` for an isometry `W` (`Wᴴ * W = 1`),
    `μ = groundEnergy (Wᴴ * V * W)`. -/
theorem lem_projection_isometry {d d₀ : ℕ} (hd : 0 < d) (hd₀ : 0 < d₀)
    {H₀ V : Matrix (Fin d) (Fin d) ℂ} {W : Matrix (Fin d) (Fin d₀) ℂ}
    (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian) (hW : Wᴴ * W = 1)
    (hH₀W : H₀ * W = 0)
    {g v : ℝ} (hg : 0 < g) (hv : opNormBound V v) (h2v : 2 * v < g)
    (hgap : ∀ w : Fin d → ℂ, g * normSq ((1 - W * Wᴴ) *ᵥ w) ≤ rayleigh H₀ ((1 - W * Wᴴ) *ᵥ w)) :
    groundEnergy (Wᴴ * V * W) - v ^ 2 / (g - 2 * v) ≤ groundEnergy (H₀ + V) ∧
    groundEnergy (H₀ + V) ≤ groundEnergy (Wᴴ * V * W) := by
  let P := W * Wᴴ
  have hPherm : P.IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
  have hPidem : P * P = P := by
    dsimp only [P]
    calc W * Wᴴ * (W * Wᴴ) = W * (Wᴴ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * Wᴴ := by rw [hW, Matrix.mul_one]
  have hH₀P : H₀ * P = 0 := by
    dsimp only [P]; rw [← Matrix.mul_assoc, hH₀W, Matrix.zero_mul]
  have hPne : ∃ u : Fin d → ℂ, normSq u = 1 ∧ P *ᵥ u = u := by
    obtain ⟨x, hx⟩ := exists_unit_vec hd₀
    refine ⟨W *ᵥ x, ?_, ?_⟩
    · rw [normSq_isometry hW, hx]
    · dsimp only [P]
      calc (W * Wᴴ) *ᵥ (W *ᵥ x) = (W * (Wᴴ * W)) *ᵥ x := by rw [mulVec_mulVec, Matrix.mul_assoc]
        _ = W *ᵥ x := by rw [hW, Matrix.mul_one]
  have hset_eq : { r : ℝ | ∃ u : Fin d → ℂ, normSq u = 1 ∧ P *ᵥ u = u ∧ rayleigh V u = r } =
      { r : ℝ | ∃ x : Fin d₀ → ℂ, normSq x = 1 ∧ rayleigh (Wᴴ * V * W) x = r } := by
    ext r
    constructor
    · rintro ⟨u, hu1, hPu, rfl⟩
      have hWu : W *ᵥ (Wᴴ *ᵥ u) = u := by rwa [mulVec_mulVec]
      refine ⟨Wᴴ *ᵥ u, ?_, ?_⟩
      · have h1 := normSq_isometry hW (Wᴴ *ᵥ u)
        rw [hWu, hu1] at h1
        exact h1.symm
      · unfold rayleigh
        congr 1
        calc star (Wᴴ *ᵥ u) ⬝ᵥ ((Wᴴ * V * W) *ᵥ (Wᴴ *ᵥ u))
            = (star u ᵥ* W) ⬝ᵥ (Wᴴ *ᵥ (V *ᵥ (W *ᵥ (Wᴴ *ᵥ u)))) := by
                rw [star_mulVec, conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec,
                  ← Matrix.mulVec_mulVec]
          _ = star u ⬝ᵥ ((W * Wᴴ) *ᵥ (V *ᵥ u)) := by
                rw [hWu, ← dotProduct_mulVec, Matrix.mulVec_mulVec]
          _ = (star u ᵥ* Pᴴ) ⬝ᵥ (V *ᵥ u) := by rw [hPherm.eq, dotProduct_mulVec]
          _ = star (P *ᵥ u) ⬝ᵥ (V *ᵥ u) := by rw [star_mulVec]
          _ = star u ⬝ᵥ (V *ᵥ u) := by rw [hPu]
    · rintro ⟨x, hx1, rfl⟩
      refine ⟨W *ᵥ x, ?_, ?_, ?_⟩
      · rw [normSq_isometry hW, hx1]
      · dsimp only [P]
        calc (W * Wᴴ) *ᵥ (W *ᵥ x) = (W * (Wᴴ * W)) *ᵥ x := by rw [mulVec_mulVec, Matrix.mul_assoc]
          _ = W *ᵥ x := by rw [hW, Matrix.mul_one]
      · unfold rayleigh
        congr 1
        calc star (W *ᵥ x) ⬝ᵥ (V *ᵥ (W *ᵥ x))
            = (star x ᵥ* Wᴴ) ⬝ᵥ ((V * W) *ᵥ x) := by rw [star_mulVec, mulVec_mulVec]
          _ = star x ⬝ᵥ ((Wᴴ * V * W) *ᵥ x) := by
                rw [← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hproj := lem_projection hd hH₀ hV hPherm hPidem hPne hH₀P hg hv h2v hgap
  dsimp only at hproj
  rwa [hset_eq] at hproj

/-! ## Section 3: Schur-Complement Operator Lower Bound -/

private lemma dot_conjTranspose_mulVec {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (u v : ι → ℂ) :
    star u ⬝ᵥ (Aᴴ *ᵥ v) = star (A *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, star_mulVec]

/-- **Schur-Complement Operator Lower Bound**:
    Let `H = H₀ + V` be Hermitian on `Fin d`, `P` an orthogonal projector (`Q = 1 - P`) commuting
    with `H₀` (`P * H₀ * Q = 0`). If `Q * H * Q ≥ E_⊥ * Q` in the Rayleigh sense and `μ < E_⊥`,
    then for every vector `x : Fin d → ℂ`:
    `rayleigh (P * (H - ((E_⊥ - μ)⁻¹ : ℂ) • (V * Q * V)) * P + (μ : ℂ) • Q) x ≤ rayleigh H x`. -/
theorem schur_complement_lower_bound {d : ℕ}
    {H₀ V P : Matrix (Fin d) (Fin d) ℂ}
    (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian)
    (hPherm : P.IsHermitian) (hPidem : P * P = P)
    (hH₀_block : P * H₀ * (1 - P) = 0)
    {E_perp μ : ℝ} (hμ : μ < E_perp)
    (hQlb : ∀ w : Fin d → ℂ, E_perp * normSq ((1 - P) *ᵥ w) ≤ rayleigh (H₀ + V) ((1 - P) *ᵥ w)) :
    let Q := 1 - P
    let H := H₀ + V
    let H_lb := P * (H - (((E_perp - μ)⁻¹ : ℝ) : ℂ) • (V * Q * V)) * P + (μ : ℂ) • Q
    ∀ x : Fin d → ℂ, rayleigh H_lb x ≤ rayleigh H x := by
  intro Q H H_lb x
  have hQ_herm : Q.IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hPherm.eq]
  have hQ_idem : Q * Q = Q := by
    dsimp only [Q]; rw [mul_sub, Matrix.mul_one, sub_mul, Matrix.one_mul, hPidem]; abel
  let xP : Fin d → ℂ := P *ᵥ x
  let xQ : Fin d → ℂ := Q *ᵥ x
  have hx : x = xP + xQ := by dsimp only [xP, xQ, Q]; rw [sub_mulVec, one_mulVec]; abel
  have hH_herm : H.IsHermitian := hH₀.add hV
  have hcross_H : star xP ⬝ᵥ (H *ᵥ xQ) = star (Q *ᵥ (V *ᵥ xP)) ⬝ᵥ xQ := by
    have h1 : star xP ⬝ᵥ (H₀ *ᵥ xQ) = 0 := by
      dsimp only [xP, xQ]
      calc star (P *ᵥ x) ⬝ᵥ (H₀ *ᵥ (Q *ᵥ x))
          = star x ⬝ᵥ (Pᴴ *ᵥ (H₀ *ᵥ (Q *ᵥ x))) := (dot_conjTranspose_mulVec P x _).symm
        _ = star x ⬝ᵥ ((P * H₀ * Q) *ᵥ x) := by
            rw [hPherm.eq, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [hH₀_block, zero_mulVec, dotProduct_zero]
    have h2 : star xP ⬝ᵥ (H *ᵥ xQ) = star xP ⬝ᵥ (V *ᵥ xQ) := by
      dsimp only [H]; rw [add_mulVec, dotProduct_add, h1, zero_add]
    rw [h2]
    have hQ_xQ : Q *ᵥ xQ = xQ := by dsimp only [xQ]; rw [mulVec_mulVec, hQ_idem]
    calc star xP ⬝ᵥ (V *ᵥ xQ)
        = star xP ⬝ᵥ (V *ᵥ (Q *ᵥ xQ)) := by rw [hQ_xQ]
      _ = star xP ⬝ᵥ (Vᴴ *ᵥ (Q *ᵥ xQ)) := by rw [hV.eq]
      _ = star (V *ᵥ xP) ⬝ᵥ (Q *ᵥ xQ) := dot_conjTranspose_mulVec V xP _
      _ = star (V *ᵥ xP) ⬝ᵥ (Qᴴ *ᵥ xQ) := by rw [hQ_herm.eq]
      _ = star (Q *ᵥ (V *ᵥ xP)) ⬝ᵥ xQ := dot_conjTranspose_mulVec Q (V *ᵥ xP) xQ
  have hH_exp : rayleigh H x = rayleigh H xP + rayleigh H xQ + 2 * (star (Q *ᵥ (V *ᵥ xP)) ⬝ᵥ xQ).re := by
    unfold rayleigh
    conv_lhs => rw [hx]
    rw [mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
      herm_dot_symm hH_herm xP xQ, hcross_H, Complex.add_re, Complex.add_re, Complex.add_re,
      RCLike.star_def, Complex.conj_re]
    ring
  have hQ_normSq : rayleigh ((μ : ℂ) • Q) x = μ * normSq xQ := by
    rw [rayleigh_real_smul]
    congr 1
    unfold rayleigh
    have : star x ⬝ᵥ (Q *ᵥ x) = star xQ ⬝ᵥ xQ := by
      dsimp only [xQ]
      calc star x ⬝ᵥ (Q *ᵥ x) = star x ⬝ᵥ ((Q * Q) *ᵥ x) := by rw [hQ_idem]
        _ = star x ⬝ᵥ (Qᴴ *ᵥ (Q *ᵥ x)) := by rw [hQ_herm.eq, ← Matrix.mulVec_mulVec]
        _ = star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) := dot_conjTranspose_mulVec Q x _
    rw [this, normSq_eq_dotProduct_re]
  have hVQV_normSq : rayleigh (P * (V * Q * V) * P) x = normSq (Q *ᵥ (V *ᵥ xP)) := by
    unfold rayleigh
    have hact : (P * (V * Q * V) * P) *ᵥ x = Pᴴ *ᵥ (Vᴴ *ᵥ (Qᴴ *ᵥ (Q *ᵥ (V *ᵥ xP)))) := by
      dsimp only [xP]
      rw [hPherm.eq, hV.eq, hQ_herm.eq]
      calc (P * (V * Q * V) * P) *ᵥ x
          = (P * (V * (Q * Q) * V) * P) *ᵥ x := by rw [hQ_idem]
        _ = P *ᵥ (V *ᵥ (Q *ᵥ (Q *ᵥ (V *ᵥ (P *ᵥ x))))) := by
            simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    have h1 : star x ⬝ᵥ ((P * (V * Q * V) * P) *ᵥ x) = star (Q *ᵥ (V *ᵥ xP)) ⬝ᵥ (Q *ᵥ (V *ᵥ xP)) := by
      rw [hact, dot_conjTranspose_mulVec P, dot_conjTranspose_mulVec V, dot_conjTranspose_mulVec Q]
    rw [h1, normSq_eq_dotProduct_re]
  have hPHP : rayleigh (P * H * P) x = rayleigh H xP := by
    unfold rayleigh
    congr 1
    have hact : (P * H * P) *ᵥ x = Pᴴ *ᵥ (H *ᵥ xP) := by
      dsimp only [xP]
      rw [hPherm.eq]
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [hact, dot_conjTranspose_mulVec P]
  have hHlb_exp : rayleigh H_lb x =
      rayleigh H xP - (E_perp - μ)⁻¹ * normSq (Q *ᵥ (V *ᵥ xP)) + μ * normSq xQ := by
    dsimp only [H_lb]
    rw [rayleigh_add, hQ_normSq]
    refine congrArg (· + μ * normSq xQ) ?_
    have hdistr : P * (H - (((E_perp - μ)⁻¹ : ℝ) : ℂ) • (V * Q * V)) * P =
        P * H * P - (((E_perp - μ)⁻¹ : ℝ) : ℂ) • (P * (V * Q * V) * P) := by
      rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hdistr, rayleigh_sub, rayleigh_real_smul, hPHP, hVQV_normSq]
  set Δ := E_perp - μ
  have hΔ_pos : 0 < Δ := sub_pos.mpr hμ
  set s := Real.sqrt Δ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ_pos
  have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  let y : Fin d → ℂ := Q *ᵥ (V *ᵥ xP)
  let z : Fin d → ℂ := ((s : ℝ) : ℂ) • xQ + ((s⁻¹ : ℝ) : ℂ) • y
  have hz_nn : 0 ≤ normSq z := normSq_nonneg z
  have hz_exp : normSq z = Δ * normSq xQ + 2 * (star y ⬝ᵥ xQ).re + Δ⁻¹ * normSq y := by
    rw [← normSq_eq_dotProduct_re]
    dsimp only [z]
    rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add]
    have h1 : (star (((s : ℝ) : ℂ) • xQ) ⬝ᵥ (((s : ℝ) : ℂ) • xQ)).re = Δ * normSq xQ := by
      rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hsC : star ((s : ℝ) : ℂ) = ((s : ℝ) : ℂ) := Complex.conj_ofReal s
      rw [hsC, ← mul_assoc, ← Complex.ofReal_mul, ← sq, hs_sq, Complex.re_ofReal_mul, normSq_eq_dotProduct_re]
    have h2 : (star (((s⁻¹ : ℝ) : ℂ) • y) ⬝ᵥ (((s⁻¹ : ℝ) : ℂ) • y)).re = Δ⁻¹ * normSq y := by
      rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hsC : star ((s⁻¹ : ℝ) : ℂ) = ((s⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal s⁻¹
      rw [hsC, ← mul_assoc, ← Complex.ofReal_mul, ← sq, inv_pow, hs_sq, Complex.re_ofReal_mul,
        normSq_eq_dotProduct_re]
    have h3 : (star (((s : ℝ) : ℂ) • xQ) ⬝ᵥ (((s⁻¹ : ℝ) : ℂ) • y)).re = (star y ⬝ᵥ xQ).re := by
      rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hsC : star ((s : ℝ) : ℂ) = ((s : ℝ) : ℂ) := Complex.conj_ofReal s
      rw [hsC, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one, one_mul]
      have hconj : star xQ ⬝ᵥ y = star (star y ⬝ᵥ xQ) := by
        simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hconj, RCLike.star_def, Complex.conj_re]
    have h4 : (star (((s⁻¹ : ℝ) : ℂ) • y) ⬝ᵥ (((s : ℝ) : ℂ) • xQ)).re = (star y ⬝ᵥ xQ).re := by
      rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hsC : star ((s⁻¹ : ℝ) : ℂ) = ((s⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal s⁻¹
      rw [hsC, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hs_pos.ne', Complex.ofReal_one, one_mul]
    rw [Complex.add_re, Complex.add_re, Complex.add_re, h1, h2, h3, h4]
    ring
  have hQ_ge := hQlb x
  rw [hHlb_exp, hH_exp]
  have hΔ_eq : Δ * normSq xQ = E_perp * normSq xQ - μ * normSq xQ := by dsimp only [Δ]; ring
  linarith

/-! ## Section 4: Hermitian Matrix Exponential, Ordered Eigenvalues & Trace Monotonicity -/

/-- General-index Hermitian functional calculus `f(A) = U diag(f(λ)) Uᴴ`. -/
def hermFunGen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) : Matrix ι ι ℂ :=
  (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
    Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *
    (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ

lemma hermFunGen_eq_hermFun {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    hermFunGen hA f = hermFun hA f := rfl

lemma hermFunGen_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hermFunGen hA f).IsHermitian := by
  unfold hermFunGen
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hdiag : Matrix.diagonal (star fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) =
      Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) := by
    ext i j; simp [Matrix.diagonal_apply]
  rw [hdiag, ← Matrix.mul_assoc]

lemma hermFunGen_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hermFunGen hA f * hermFunGen hA g = hermFunGen hA (fun x => f x * g x) := by
  unfold hermFunGen
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  let Df := Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ))
  let Dg := Matrix.diagonal (fun i => ((g (hA.eigenvalues i) : ℝ) : ℂ))
  calc U * Df * Uᴴ * (U * Dg * Uᴴ)
      = U * Df * (Uᴴ * U) * Dg * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (Df * Dg) * Uᴴ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => ((f (hA.eigenvalues i) * g (hA.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
          dsimp only [Df, Dg]
          rw [diagonal_mul_diagonal]
          congr 2; ext i; push_cast; rfl

lemma hermFunGen_id {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    hermFunGen hA id = A :=
  (herm_spectral_decomp hA).symm

lemma hermFunGen_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    hermFunGen hA (fun _ => 1) = 1 := by
  unfold hermFunGen
  have hdiag : Matrix.diagonal (fun _ : ι => ((1 : ℝ) : ℂ)) = 1 := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag, Matrix.mul_one]
  exact Unitary.coe_mul_star_self hA.eigenvectorUnitary

lemma hermFunGen_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ∀ k : ℕ, (hermFunGen hA f) ^ k = hermFunGen hA (fun x => (f x) ^ k)
  | 0 => by simpa using (hermFunGen_one hA).symm
  | k + 1 => by
      simp_rw [pow_succ]
      rw [hermFunGen_pow hA f k, hermFunGen_mul]

lemma hermFunGen_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hermFunGen hA f).trace = ∑ i : ι, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  unfold hermFunGen
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  calc (U * diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * Uᴴ).trace
      = (Uᴴ * (U * diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)))).trace :=
          Matrix.trace_mul_comm _ _
    _ = ((Uᴴ * U) * diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ))).trace := by
          rw [Matrix.mul_assoc]
    _ = (diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ))).trace := by
          rw [hU, Matrix.one_mul]
    _ = ∑ i : ι, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
          simp [Matrix.trace, Matrix.diag]

lemma hermFunGen_trace_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ((hermFunGen hA f).trace).re = ∑ i : ι, f (hA.eigenvalues i) := by
  rw [hermFunGen_trace, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

/-- Hermitian Gibbs operator `e^{-t H}` via spectral functional calculus. -/
def hermExp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) : Matrix ι ι ℂ :=
  hermFunGen hH (fun x => Real.exp (-t * x))

lemma hermExp_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (hermExp hH t).IsHermitian :=
  hermFunGen_isHermitian hH _

lemma hermExp_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (s t : ℝ) :
    hermExp hH (s + t) = hermExp hH s * hermExp hH t := by
  unfold hermExp
  rw [hermFunGen_mul]
  congr 1; funext x
  rw [← Real.exp_add]; congr 1; ring

lemma hermExp_trace_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    ((hermExp hH t).trace).re = ∑ i : ι, Real.exp (-t * hH.eigenvalues i) :=
  hermFunGen_trace_re hH _

private lemma pi_exp_apply {ι : Type*} (v : ι → ℂ) (i : ι) :
    NormedSpace.exp v i = Complex.exp (v i) := by
  rw [NormedSpace.exp_eq_tsum_rat, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_rat]
  have hs : Summable (fun n : ℕ => ((Nat.factorial n : ℚ)⁻¹) • v ^ n) := by
    rw [Pi.summable]
    intro j
    simpa [Pi.smul_apply, Pi.pow_apply] using
      (NormedSpace.expSeries_summable' (𝕂 := ℚ) (v j))
  exact (Pi.hasSum.mp hs.hasSum i).tsum_eq.symm.trans (by simp [Pi.smul_apply, Pi.pow_apply])

lemma hermExp_eq_matrix_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    hermExp hH t = NormedSpace.exp ((-t : ℂ) • H) := by
  unfold hermExp hermFunGen
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let Uu : (Matrix ι ι ℂ)ˣ := ⟨U, Uᴴ, hU1, hU2⟩
  have hH_eq : ((-t : ℂ) • H) = (Uu : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => ((-t * hH.eigenvalues i : ℝ) : ℂ)) * (↑Uu⁻¹ : Matrix ι ι ℂ) := by
    have hUDU : H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ :=
      herm_spectral_decomp hH
    calc (-t : ℂ) • H
        = (-t : ℂ) • (U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ) :=
            congrArg ((-t : ℂ) • ·) hUDU
      _ = U * ((-t : ℂ) • Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ))) * Uᴴ := by
            rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      _ = (Uu : Matrix ι ι ℂ) *
            Matrix.diagonal (fun i => ((-t * hH.eigenvalues i : ℝ) : ℂ)) * (↑Uu⁻¹ : Matrix ι ι ℂ) := by
            have hdiag : (-t : ℂ) • Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) =
                Matrix.diagonal (fun i => ((-t * hH.eigenvalues i : ℝ) : ℂ)) := by
              ext i j
              simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
              split_ifs <;> simp
            exact congrArg (fun M => U * M * Uᴴ) hdiag
  rw [hH_eq, Matrix.exp_units_conj, Matrix.exp_diagonal]
  have hdiag2 : Matrix.diagonal (fun i => ((Real.exp (-t * hH.eigenvalues i) : ℝ) : ℂ)) =
      Matrix.diagonal (NormedSpace.exp fun i => ((-t * hH.eigenvalues i : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      rw [pi_exp_apply, Complex.ofReal_exp]
    · rfl
  exact congrArg (fun M => U * M * Uᴴ) hdiag2

/-- Partition function `Z_H(t) = Re Tr(e^{-t H}) = ∑_i e^{-t λ_i}`. -/
def partFn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) : ℝ :=
  ∑ i : ι, Real.exp (-t * hH.eigenvalues i)

lemma partFn_eq_trace_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    partFn hH t = ((hermExp hH t).trace).re :=
  (hermExp_trace_re hH t).symm

lemma partFn_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    0 < partFn hH t :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Partition function is invariant under same-index unitary conjugation `U * H * Uᴴ`. -/
lemma partFn_conj_unitary_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {U : Matrix ι ι ℂ} (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (t : ℝ) :
    let H' := U * H * Uᴴ
    have hH' : H'.IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hH.eq, ← Matrix.mul_assoc]
    partFn hH' t = partFn hH t := by
  intro H' hH'
  rw [partFn_eq_trace_re, partFn_eq_trace_re, hermExp_eq_matrix_exp, hermExp_eq_matrix_exp]
  let Uu : (Matrix ι ι ℂ)ˣ := ⟨U, Uᴴ, hU1, hU2⟩
  have hconj : (-t : ℂ) • H' = (Uu : Matrix ι ι ℂ) * ((-t : ℂ) • H) * (↑Uu⁻¹ : Matrix ι ι ℂ) := by
    dsimp only [H', Uu]; rw [← Matrix.smul_mul, ← Matrix.mul_smul]; rfl
  rw [hconj, Matrix.exp_units_conj]
  change ((U * NormedSpace.exp ((-t : ℂ) • H) * Uᴴ).trace).re = _
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]

/-- Partition function is invariant under equality of Hermitian matrices. -/
lemma partFn_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H₁ H₂ : Matrix ι ι ℂ} (h1 : H₁.IsHermitian) (h2 : H₂.IsHermitian)
    (heq : H₁ = H₂) (t : ℝ) :
    partFn h1 t = partFn h2 t := by
  subst heq; rfl

/-- Partition function is invariant under reindexing by an equivalence `e : ι₁ ≃ ι₂`. -/
lemma partFn_reindex {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e : ι₁ ≃ ι₂)
    {H : Matrix ι₁ ι₁ ℂ} (hH : H.IsHermitian) (t : ℝ) :
    let H' := Matrix.reindex e e H
    have hH' : H'.IsHermitian := by
      rw [IsHermitian]; ext i j
      simp only [H', conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact congr_fun (congr_fun hH.eq (e.symm i)) (e.symm j)
    partFn hH' t = partFn hH t := by
  intro H' hH'
  rw [partFn_eq_trace_re, hermExp_eq_matrix_exp]
  set U : Matrix ι₁ ι₁ ℂ := (hH.eigenvectorUnitary : Matrix ι₁ ι₁ ℂ)
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let W : Matrix ι₂ ι₂ ℂ := Matrix.reindex e e U
  have hW1 : W * Wᴴ = 1 := by
    ext i j
    simp only [W, Matrix.mul_apply, conjTranspose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.one_apply]
    rw [e.symm.sum_comp (fun k => U (e.symm i) k * star (U (e.symm j) k))]
    have h := congr_fun (congr_fun hU1 (e.symm i)) (e.symm j)
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, e.symm.injective.eq_iff] using h
  have hW2 : Wᴴ * W = 1 := by
    ext i j
    simp only [W, Matrix.mul_apply, conjTranspose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.one_apply]
    rw [e.symm.sum_comp (fun k => star (U k (e.symm i)) * U k (e.symm j))]
    have h := congr_fun (congr_fun hU2 (e.symm i)) (e.symm j)
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, e.symm.injective.eq_iff] using h
  let Wu : (Matrix ι₂ ι₂ ℂ)ˣ := ⟨W, Wᴴ, hW1, hW2⟩
  have hH'_decomp : (-t : ℂ) • H' = (Wu : Matrix ι₂ ι₂ ℂ) *
      Matrix.diagonal (fun i => ((-t * hH.eigenvalues (e.symm i) : ℝ) : ℂ)) * (↑Wu⁻¹ : Matrix ι₂ ι₂ ℂ) := by
    have hUDU : H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ :=
      herm_spectral_decomp hH
    change (-t : ℂ) • H' = W * Matrix.diagonal (fun i => ((-t * hH.eigenvalues (e.symm i) : ℝ) : ℂ)) * Wᴴ
    ext i j
    simp only [H', W, Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply, smul_eq_mul]
    have h1 := congr_fun (congr_fun hUDU (e.symm i)) (e.symm j)
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.diagonal_apply] at h1
    rw [h1, Finset.mul_sum]
    rw [← e.symm.sum_comp (fun k => (-t : ℂ) * ((∑ x, U (e.symm i) x * if x = k then ((hH.eigenvalues x : ℝ) : ℂ) else 0) * star (U (e.symm j) k)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  rw [hH'_decomp, Matrix.exp_units_conj, Matrix.exp_diagonal]
  change ((W * Matrix.diagonal (NormedSpace.exp fun i => ((-t * hH.eigenvalues (e.symm i) : ℝ) : ℂ)) * Wᴴ).trace).re = _
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW2, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, pi_exp_apply,
    ← Complex.ofReal_exp, Complex.re_sum, Complex.ofReal_re, partFn]
  exact e.symm.sum_comp (fun k => Real.exp (-t * hH.eigenvalues k))

/-- Partition function is invariant under general unitary conjugation `U * H * Uᴴ` (`U : ι₂ × ι₁`). -/
lemma partFn_conj_unitary {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {H : Matrix ι₁ ι₁ ℂ} (hH : H.IsHermitian)
    {U : Matrix ι₂ ι₁ ℂ} (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (t : ℝ) :
    let H' := U * H * Uᴴ
    have hH' : H'.IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hH.eq, ← Matrix.mul_assoc]
    partFn hH' t = partFn hH t := by
  intro H' hH'
  have hcard : Fintype.card ι₁ = Fintype.card ι₂ := by
    have h1 : ((1 : Matrix ι₁ ι₁ ℂ).trace) = (Fintype.card ι₁ : ℂ) := by
      simp [Matrix.trace, Matrix.diag]
    have h2 : ((1 : Matrix ι₂ ι₂ ℂ).trace) = (Fintype.card ι₂ : ℂ) := by
      simp [Matrix.trace, Matrix.diag]
    have htr : ((1 : Matrix ι₁ ι₁ ℂ).trace) = ((1 : Matrix ι₂ ι₂ ℂ).trace) := by
      rw [← hU2, ← hU1, Matrix.trace_mul_comm]
    rw [h1, h2] at htr
    exact_mod_cast htr
  obtain ⟨e⟩ := Fintype.card_eq.mp hcard
  let H1 := Matrix.reindex e e H
  have hH1 : H1.IsHermitian := by
    rw [IsHermitian]; ext i j
    simp only [H1, conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact congr_fun (congr_fun hH.eq (e.symm i)) (e.symm j)
  let V : Matrix ι₂ ι₂ ℂ := Matrix.of fun i j => U i (e.symm j)
  have hV1 : V * Vᴴ = 1 := by
    rw [← hU1]; ext i j
    simp only [Matrix.mul_apply, V, conjTranspose_apply, Matrix.of_apply]
    exact e.symm.sum_comp (fun k => U i k * star (U j k))
  have hV2 : Vᴴ * V = 1 := by
    ext i j
    have h := congr_fun (congr_fun hU2 (e.symm i)) (e.symm j)
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, e.symm.injective.eq_iff] at h
    simpa only [Matrix.mul_apply, V, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply] using h
  have hH'_eq : H' = V * H1 * Vᴴ := by
    ext i j
    simp only [H', H1, V, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact (e.symm.sum_comp (fun l => U i l * H l (e.symm k))).symm
  have hpart1 := partFn_conj_unitary_self hH1 hV1 hV2 t
  have hpart2 := partFn_reindex e hH t
  have hH'_herm2 : (V * H1 * Vᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hH1.eq, ← Matrix.mul_assoc]
  rw [partFn_congr hH' hH'_herm2 hH'_eq t, hpart1, hpart2]

/-- **Courant–Fischer / Weyl Monotonicity for Ordered Eigenvalues & Partition Functions**:
    If `A ≤ B` (`∀ v, rayleigh A v ≤ rayleigh B v`) for Hermitian `A, B` on `Fin d`,
    then the nondecreasingly sorted eigenvalues satisfy `λ_k(A) ≤ λ_k(B)` for every `k : Fin d`,
    and consequently `partFn hB t ≤ partFn hA t` for all `t ≥ 0`. -/
theorem partFn_antitone_of_rayleigh_le {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hle : ∀ v : Fin d → ℂ, rayleigh A v ≤ rayleigh B v)
    {t : ℝ} (ht : 0 ≤ t) :
    partFn hB t ≤ partFn hA t := by
  set σA : Equiv.Perm (Fin d) := Tuple.sort hA.eigenvalues
  set σB : Equiv.Perm (Fin d) := Tuple.sort hB.eigenvalues
  have hmonoA : Monotone (hA.eigenvalues ∘ σA) := Tuple.monotone_sort hA.eigenvalues
  have hmonoB : Monotone (hB.eigenvalues ∘ σB) := Tuple.monotone_sort hB.eigenvalues
  set UA : Matrix (Fin d) (Fin d) ℂ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set UB : Matrix (Fin d) (Fin d) ℂ := (hB.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hweyl : ∀ k : Fin d, hA.eigenvalues (σA k) ≤ hB.eigenvalues (σB k) := by
    intro k
    let f : (Fin d → ℂ) →ₗ[ℂ] ({i : Fin d // i < k} → ℂ) × ({j : Fin d // k < j} → ℂ) :=
      { toFun := fun x => (fun i => (UAᴴ *ᵥ x) (σA i.1), fun j => (UBᴴ *ᵥ x) (σB j.1))
        map_add' := fun x y => by ext <;> simp [mulVec_add]
        map_smul' := fun c x => by ext <;> simp [mulVec_smul] }
    have hcard_lt : Fintype.card {i : Fin d // i < k} + Fintype.card {j : Fin d // k < j} < d := by
      have h1 : Fintype.card {i : Fin d // i < k} = k.val := by
        rw [Fintype.card_subtype]
        have heq : (Finset.univ.filter fun i : Fin d => i < k) = Finset.Iio k := by ext; simp
        rw [heq, Fin.card_Iio]
      have h2 : Fintype.card {j : Fin d // k < j} = d - 1 - k.val := by
        rw [Fintype.card_subtype]
        have heq : (Finset.univ.filter fun j : Fin d => k < j) = Finset.Ioi k := by ext; simp
        rw [heq, Fin.card_Ioi]
      omega
    have hcod : Module.finrank ℂ (({i : Fin d // i < k} → ℂ) × ({j : Fin d // k < j} → ℂ)) <
        Module.finrank ℂ (Fin d → ℂ) := by
      rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Module.finrank_pi,
        Fintype.card_fin]
      exact hcard_lt
    have hker_ne : LinearMap.ker f ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hbot
      have hle_rank := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    obtain ⟨x, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hfx : f x = 0 := LinearMap.mem_ker.mp hx_ker
    have hxA_zero : ∀ i : Fin d, i < k → (UAᴴ *ᵥ x) (σA i) = 0 := fun i hi =>
      congr_fun (congr_arg Prod.fst hfx) ⟨i, hi⟩
    have hxB_zero : ∀ j : Fin d, k < j → (UBᴴ *ᵥ x) (σB j) = 0 := fun j hj =>
      congr_fun (congr_arg Prod.snd hfx) ⟨j, hj⟩
    have hnorm_pos : 0 < normSq x := by
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra hall; push Not at hall; exact hx_ne (funext hall)
      exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
        ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
    obtain ⟨hrayA, hnormA⟩ := herm_rayleigh_eigenvector hA x
    obtain ⟨hrayB, hnormB⟩ := herm_rayleigh_eigenvector hB x
    set cA : Fin d → ℝ := fun i => Complex.normSq ((UAᴴ *ᵥ x) i)
    set cB : Fin d → ℝ := fun j => Complex.normSq ((UBᴴ *ᵥ x) j)
    have hA_lb : hA.eigenvalues (σA k) * normSq x ≤ rayleigh A x := by
      rw [rayleigh, normSq, hrayA, hnormA, Finset.mul_sum]
      rw [← Equiv.sum_comp σA (fun i => hA.eigenvalues (σA k) * cA i)]
      rw [← Equiv.sum_comp σA (fun i => hA.eigenvalues i * cA i)]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hik : k ≤ i
      · exact mul_le_mul_of_nonneg_right (hmonoA hik) (Complex.normSq_nonneg _)
      · have hz : cA (σA i) = 0 := by
          simp only [cA, hxA_zero i (lt_of_not_ge hik), map_zero]
        rw [hz, mul_zero, mul_zero]
    have hB_ub : rayleigh B x ≤ hB.eigenvalues (σB k) * normSq x := by
      rw [rayleigh, normSq, hrayB, hnormB, Finset.mul_sum]
      rw [← Equiv.sum_comp σB (fun j => hB.eigenvalues j * cB j)]
      rw [← Equiv.sum_comp σB (fun j => hB.eigenvalues (σB k) * cB j)]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hjk : j ≤ k
      · exact mul_le_mul_of_nonneg_right (hmonoB hjk) (Complex.normSq_nonneg _)
      · have hz : cB (σB j) = 0 := by
          simp only [cB, hxB_zero j (lt_of_not_ge hjk), map_zero]
        rw [hz, mul_zero, mul_zero]
    exact le_of_mul_le_mul_right (le_trans hA_lb (le_trans (hle x) hB_ub)) hnorm_pos
  unfold partFn
  rw [← Equiv.sum_comp σB (fun i => Real.exp (-t * hB.eigenvalues i)),
      ← Equiv.sum_comp σA (fun i => Real.exp (-t * hA.eigenvalues i))]
  refine Finset.sum_le_sum fun k _ => Real.exp_le_exp.mpr (by nlinarith [hweyl k])

/-! ## Section 5: Spin-1 Triplet Embedding & Active 12-Dimensional Diamond Cell -/

/-- Orthonormal isometric embedding of spin-1 (`Fin 3`, basis `|+1⟩, |0⟩, |-1⟩`) into
    the symmetric triplet subspace of two qubits (`Fin 4`, computational basis `00, 01, 10, 11`):
    `0 ↦ |00⟩`, `1 ↦ (|01⟩ + |10⟩) / √2`, `2 ↦ |11⟩`. -/
def tripEmb : Matrix (Fin 4) (Fin 3) ℂ :=
  Matrix.of fun r c =>
    match r.val, c.val with
    | 0, 0 => 1
    | 1, 1 => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    | 2, 1 => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    | 3, 2 => 1
    | _, _ => 0

private lemma sqrt2_sq_C : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma inv_sqrt2_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← sq, sqrt2_sq_C]

lemma tripEmb_isometry : tripEmbᴴ * tripEmb = 1 := by
  have hhalf : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, tripEmb, Fin.sum_univ_four, inv_sqrt2_mul_self, hhalf]

lemma tripEmb_proj :
    tripEmb * tripEmbᴴ =
      ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + swapOp 2 ⟨0, by omega⟩ ⟨1, by omega⟩) := by
  have hsw : ∀ r c : Fin 4,
      swapOp 2 ⟨0, by omega⟩ ⟨1, by omega⟩ r c =
        if (r.val, c.val) ∈ ([(0, 0), (1, 2), (2, 1), (3, 3)] : List (ℕ × ℕ)) then 1 else 0 := by
    intro r c; fin_cases r <;> fin_cases c <;> simp [swapOp, bitSwap, bitFlip] <;> decide
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, hsw,
    Fin.sum_univ_three, tripEmb, conjTranspose_apply, Matrix.of_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [inv_sqrt2_mul_self] <;> norm_num

/-- Standard spin-1 operators `S^x, S^y, S^z` on `Fin 3` (`|+1⟩, |0⟩, |-1⟩`). -/
def spin1X : Matrix (Fin 3) (Fin 3) ℂ :=
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  !![0, s, 0; s, 0, s; 0, s, 0]

def spin1Y : Matrix (Fin 3) (Fin 3) ℂ :=
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  !![0, -Complex.I * s, 0; Complex.I * s, 0, -Complex.I * s; 0, Complex.I * s, 0]

def spin1Z : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 0, 0; 0, 0, -1]

/-- Standard spin-1/2 operators `s^x, s^y, s^z = σ^α / 2` on `Fin 2` (`|0⟩ = ↑`, `|1⟩ = ↓`). -/
def spinHalfX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (2 : ℂ)⁻¹; (2 : ℂ)⁻¹, 0]

def spinHalfY : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I * (2 : ℂ)⁻¹; Complex.I * (2 : ℂ)⁻¹, 0]

def spinHalfZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(2 : ℂ)⁻¹, 0; 0, -(2 : ℂ)⁻¹]

lemma spin1X_isHermitian : spin1X.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spin1X]

lemma spin1Y_isHermitian : spin1Y.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spin1Y]

lemma spin1Z_isHermitian : spin1Z.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spin1Z]

lemma spinHalfX_isHermitian : spinHalfX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinHalfX]

lemma spinHalfY_isHermitian : spinHalfY.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinHalfY]

lemma spinHalfZ_isHermitian : spinHalfZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinHalfZ]

private lemma testBit_eval_11 : Nat.testBit 1 1 = false := by decide
private lemma testBit_eval_21 : Nat.testBit 2 1 = true := by decide
private lemma testBit_eval_31 : Nat.testBit 3 1 = true := by decide

/-- Exact spin-1 identification under `tripEmb`:
    `tripEmbᴴ * (s_A^α + s_B^α) * tripEmb = spin1^α` for `α ∈ {X, Y, Z}`! -/
lemma tripEmb_conj_spinX :
    tripEmbᴴ * (((2 : ℂ)⁻¹) • (σX 2 ⟨0, by omega⟩ + σX 2 ⟨1, by omega⟩)) * tripEmb = spin1X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, tripEmb, spin1X, σX, bitFlip, Fin.sum_univ_four] <;> ring

lemma tripEmb_conj_spinY :
    tripEmbᴴ * (((2 : ℂ)⁻¹) • (σY 2 ⟨0, by omega⟩ + σY 2 ⟨1, by omega⟩)) * tripEmb = spin1Y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, tripEmb, spin1Y, σY, bitFlip, Fin.sum_univ_four,
      testBit_eval_11, testBit_eval_21, testBit_eval_31] <;> ring

lemma tripEmb_conj_spinZ :
    tripEmbᴴ * (((2 : ℂ)⁻¹) • (σZ 2 ⟨0, by omega⟩ + σZ 2 ⟨1, by omega⟩)) * tripEmb = spin1Z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, tripEmb, spin1Z, σZ, Fin.sum_univ_four,
      testBit_eval_11, testBit_eval_21, testBit_eval_31] <;> ring

/-- Active diamond cell state space: `(a, D, b) ∈ Fin 2 × Fin 3 × Fin 2` (dimension `12`). -/
abbrev CellIdx := Fin 2 × Fin 3 × Fin 2

/-- Single-cell Hamiltonian `h_cell = D · (a + b)` on `CellIdx` (dimension 12). -/
def cellHam : Matrix CellIdx CellIdx ℂ :=
  let I2 : Matrix (Fin 2) (Fin 2) ℂ := 1
  (spinHalfX ⊗ₖ (spin1X ⊗ₖ I2)) + (spinHalfY ⊗ₖ (spin1Y ⊗ₖ I2)) + (spinHalfZ ⊗ₖ (spin1Z ⊗ₖ I2)) +
  ((I2 ⊗ₖ (spin1X ⊗ₖ spinHalfX)) + (I2 ⊗ₖ (spin1Y ⊗ₖ spinHalfY)) + (I2 ⊗ₖ (spin1Z ⊗ₖ spinHalfZ)))

/-- Exact normalized singlet ground state `|ω⟩` of a single active diamond cell `(a, D, b)`:
    `|ω⟩ = (|↑, -1, ↑⟩ - (|↑, 0, ↓⟩ + |↓, 0, ↑⟩)/√2 + |↓, +1, ↓⟩) / √3`. -/
def cellSinglet (x : CellIdx) : ℂ :=
  match x.1.val, x.2.1.val, x.2.2.val with
  | 0, 2, 0 => ((Real.sqrt 3 : ℝ) : ℂ)⁻¹
  | 0, 1, 1 => -((Real.sqrt 6 : ℝ) : ℂ)⁻¹
  | 1, 1, 0 => -((Real.sqrt 6 : ℝ) : ℂ)⁻¹
  | 1, 0, 1 => ((Real.sqrt 3 : ℝ) : ℂ)⁻¹
  | _, _, _ => 0

lemma cellSinglet_normSq : ∑ x : CellIdx, Complex.normSq (cellSinglet x) = 1 := by
  have hs3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3 : ℝ)⁻¹ := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]
  have hs6 : (Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹ = (6 : ℝ)⁻¹ := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, cellSinglet,
    Fin.val_zero, Fin.val_one, Fin.val_two, Complex.normSq_neg, map_inv₀, Complex.normSq_ofReal,
    Complex.normSq_zero, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  norm_num

lemma cellHam_mulVec_cellSinglet : cellHam *ᵥ cellSinglet = (-2 : ℂ) • cellSinglet := by
  have h26 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ =
      ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * (2 : ℂ)⁻¹ := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 6)⁻¹ = (Real.sqrt 3)⁻¹ * (2 : ℝ)⁻¹ := by
      have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      rw [h6, mul_inv, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (by norm_num), mul_comm]
    have hC := congrArg (Complex.ofReal) hr
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] using hC
  have h23 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ =
      ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 3)⁻¹ = (Real.sqrt 6)⁻¹ := by
      rw [← mul_inv, ← Real.sqrt_mul (by norm_num)]; norm_num
    have hC := congrArg (Complex.ofReal) hr
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv] using hC
  have hsupp : ∀ r : CellIdx, (cellHam *ᵥ cellSinglet) r =
      cellHam r (0, 2, 0) * cellSinglet (0, 2, 0) +
      cellHam r (0, 1, 1) * cellSinglet (0, 1, 1) +
      cellHam r (1, 1, 0) * cellSinglet (1, 1, 0) +
      cellHam r (1, 0, 1) * cellSinglet (1, 0, 1) := by
    intro r
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      cellSinglet, Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, add_zero, zero_add]
    ring
  ext ⟨a, d, b⟩
  rw [hsupp (a, d, b)]
  fin_cases a <;> fin_cases d <;> fin_cases b <;>
    simp [cellHam, cellSinglet, spinHalfX, spinHalfY, spinHalfZ, spin1X, spin1Y, spin1Z] <;>
    ring_nf <;>
    simp [Complex.I_sq, h26, h23] <;>
    ring

end

end QMC.DiamondWires
