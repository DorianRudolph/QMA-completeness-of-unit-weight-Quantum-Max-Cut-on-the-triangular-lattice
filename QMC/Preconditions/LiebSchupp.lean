import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Lieb–Schupp Reflection Positivity and Positive Ground States (2000)

Formalizes Sections 3, 4, and 5 of E. H. Lieb and P. Schupp,
*"Singlets and reflection symmetric spin systems"*, Physica A 279, 378–385 (2000),
arXiv:math-ph/9910037 (downloaded and verified against the original LaTeX source):

1. **Positive-semidefinite square root (`psdSqrt`)** via `Matrix.IsHermitian.spectral_theorem`,
   with `psdSqrt_isHermitian`, `psdSqrt_posSemidef`, `psdSqrt_mul_self`, and uniqueness
   of PSD square roots (`psdSqrt_unique`).
2. **Lieb–Schupp Trace Inequality (Section 3, Eq. (8))**:
   For any square matrices `c, M, N ∈ M_n(ℂ)`, with `c_L = √(c cᴴ)` and `c_R = √(cᴴ c)`,
   `‖Tr(cᴴ M c Nᴴ)‖ ≤ (1 / 2) * (Tr(c_L M c_L Mᴴ) + Tr(c_R N c_R Nᴴ)).re`.
3. **Existence of a Positive-Semidefinite Ground State (Section 4)**:
   For any reflection-symmetric spin Hamiltonian energy functional
   `E(c) = Tr(c cᴴ h) + Tr((cᴴ c)ᵀ h) - ∑_k Tr(cᴴ S_k c S_kᴴ)` (Lieb–Schupp Eq. (7))
   with symmetric local Hamiltonian `hᵀ = h` and spin couplings `S_kᵀ = ±S_kᴴ`,
   when `cᵀ = ±c`, `c_L = √(c cᴴ) ⪰ 0` satisfies `Tr(c_L c_Lᴴ) = Tr(c cᴴ)` and
   **`E(c_L) ≤ E(c)`**!
4. **Canonical Spin-Zero Overlap (Section 5)**:
   If `c ≠ 0`, then `c_L = √(c cᴴ)` has strictly positive trace `0 < (Tr c_L).re`, hence
   strictly positive overlap with the canonical spin-0 state `Ξ`!
-/

namespace QMC.Preconditions.LiebSchupp

open Matrix BigOperators
open scoped ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### 1. Positive-semidefinite square root and uniqueness -/

lemma posSemidef_self_mul_conjTranspose (c : Matrix n n ℂ) : (c * cᴴ).PosSemidef := by
  simpa only [conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self cᴴ

private lemma hermitian_unitary_mul_left {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
  (Unitary.mem_iff.mp hA.eigenvectorUnitary.2).1

private lemma hermitian_unitary_mul_right {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 :=
  (Unitary.mem_iff.mp hA.eigenvectorUnitary.2).2

private lemma hermitian_spectral_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

private lemma diagonal_real_isHermitian (d : n → ℝ) :
    (Matrix.diagonal (fun i => (d i : ℂ))).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hne : i ≠ j := Ne.symm hij
    simp [hij, hne]

/-- Positive-semidefinite square root `√A` of a PSD matrix `A : Matrix n n ℂ`. -/
def psdSqrt {A : Matrix n n ℂ} (hA : A.PosSemidef) : Matrix n n ℂ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
  Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
  (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ

lemma psdSqrt_isHermitian {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (psdSqrt hA).IsHermitian := by
  unfold psdSqrt
  have hD := diagonal_real_isHermitian (fun i => Real.sqrt (hA.isHermitian.eigenvalues i))
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD.eq,
      Matrix.mul_assoc]

lemma psdSqrt_mul_self {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    psdSqrt hA * psdSqrt hA = A := by
  unfold psdSqrt
  set U : Matrix n n ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  set D : Matrix n n ℂ := Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ))
  have hU := hermitian_unitary_mul_left hA.isHermitian
  have hD2 : D * D = Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  calc (U * D * Uᴴ) * (U * D * Uᴴ)
      = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (D * D) * Uᴴ := by rw [hU, mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by rw [hD2]
    _ = A := (hermitian_spectral_eq hA.isHermitian).symm

lemma psdSqrt_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (psdSqrt hA).PosSemidef := by
  unfold psdSqrt
  set U : Matrix n n ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  set Dhalf : Matrix n n ℂ := Matrix.diagonal (fun i => ((Real.sqrt (Real.sqrt (hA.isHermitian.eigenvalues i)) : ℝ) : ℂ))
  have hDhalf_h := diagonal_real_isHermitian (fun i => Real.sqrt (Real.sqrt (hA.isHermitian.eigenvalues i)))
  have hDhalf2 : Dhalf * Dhalf = Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have hfac : U * Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) * Uᴴ =
      (Dhalf * Uᴴ)ᴴ * (Dhalf * Uᴴ) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hDhalf_h.eq, ← hDhalf2]
    simp only [Matrix.mul_assoc]; rfl
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- **Uniqueness of positive-semidefinite square roots**:
    If `A, B ⪰ 0` and `A * A = B * B`, then `A = B`. -/
theorem psd_unique_of_sq_eq {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hsq : A * A = B * B) : A = B := by
  set UA : Matrix n n ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  set UB : Matrix n n ℂ := (hB.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  set a : n → ℝ := hA.isHermitian.eigenvalues
  set b : n → ℝ := hB.isHermitian.eigenvalues
  have hUA_l : UAᴴ * UA = 1 := hermitian_unitary_mul_left hA.isHermitian
  have hUA_r : UA * UAᴴ = 1 := hermitian_unitary_mul_right hA.isHermitian
  have hUB_l : UBᴴ * UB = 1 := hermitian_unitary_mul_left hB.isHermitian
  have hUB_r : UB * UBᴴ = 1 := hermitian_unitary_mul_right hB.isHermitian
  have hA_sp : A = UA * Matrix.diagonal (fun i => (a i : ℂ)) * UAᴴ := hermitian_spectral_eq hA.isHermitian
  have hB_sp : B = UB * Matrix.diagonal (fun j => (b j : ℂ)) * UBᴴ := hermitian_spectral_eq hB.isHermitian
  have hA2 : A * A = UA * Matrix.diagonal (fun i => ((a i ^ 2 : ℝ) : ℂ)) * UAᴴ := by
    have hD : Matrix.diagonal (fun i => (a i : ℂ)) * Matrix.diagonal (fun i => (a i : ℂ)) =
        Matrix.diagonal (fun i => ((a i ^ 2 : ℝ) : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; push_cast; ring
    calc A * A = UA * Matrix.diagonal (fun i => (a i : ℂ)) * (UAᴴ * UA) *
          Matrix.diagonal (fun i => (a i : ℂ)) * UAᴴ := by rw [hA_sp]; simp only [Matrix.mul_assoc]
      _ = UA * (Matrix.diagonal (fun i => (a i : ℂ)) * Matrix.diagonal (fun i => (a i : ℂ))) * UAᴴ := by
            rw [hUA_l, mul_one]; simp only [Matrix.mul_assoc]
      _ = UA * Matrix.diagonal (fun i => ((a i ^ 2 : ℝ) : ℂ)) * UAᴴ := by rw [hD]
  have hB2 : B * B = UB * Matrix.diagonal (fun j => ((b j ^ 2 : ℝ) : ℂ)) * UBᴴ := by
    have hD : Matrix.diagonal (fun j => (b j : ℂ)) * Matrix.diagonal (fun j => (b j : ℂ)) =
        Matrix.diagonal (fun j => ((b j ^ 2 : ℝ) : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j; push_cast; ring
    calc B * B = UB * Matrix.diagonal (fun j => (b j : ℂ)) * (UBᴴ * UB) *
          Matrix.diagonal (fun j => (b j : ℂ)) * UBᴴ := by rw [hB_sp]; simp only [Matrix.mul_assoc]
      _ = UB * (Matrix.diagonal (fun j => (b j : ℂ)) * Matrix.diagonal (fun j => (b j : ℂ))) * UBᴴ := by
            rw [hUB_l, mul_one]; simp only [Matrix.mul_assoc]
      _ = UB * Matrix.diagonal (fun j => ((b j ^ 2 : ℝ) : ℂ)) * UBᴴ := by rw [hD]
  set K : Matrix n n ℂ := UAᴴ * UB
  have hK2 : Matrix.diagonal (fun i => ((a i ^ 2 : ℝ) : ℂ)) * K =
      K * Matrix.diagonal (fun j => ((b j ^ 2 : ℝ) : ℂ)) := by
    calc Matrix.diagonal (fun i => ((a i ^ 2 : ℝ) : ℂ)) * K
        = (UAᴴ * UA) * Matrix.diagonal (fun i => ((a i ^ 2 : ℝ) : ℂ)) * (UAᴴ * UB) := by
            rw [hUA_l, one_mul]
      _ = UAᴴ * (UA * Matrix.diagonal (fun i => ((a i ^ 2 : ℝ) : ℂ)) * UAᴴ) * UB := by
            simp only [Matrix.mul_assoc]
      _ = UAᴴ * (A * A) * UB := by rw [← hA2]
      _ = UAᴴ * (B * B) * UB := by rw [hsq]
      _ = UAᴴ * (UB * Matrix.diagonal (fun j => ((b j ^ 2 : ℝ) : ℂ)) * UBᴴ) * UB := by rw [hB2]
      _ = K * Matrix.diagonal (fun j => ((b j ^ 2 : ℝ) : ℂ)) * (UBᴴ * UB) := by
            simp only [K, Matrix.mul_assoc]
      _ = K * Matrix.diagonal (fun j => ((b j ^ 2 : ℝ) : ℂ)) := by rw [hUB_l, mul_one]
  have hK1 : Matrix.diagonal (fun i => (a i : ℂ)) * K =
      K * Matrix.diagonal (fun j => (b j : ℂ)) := by
    ext i j
    have hij := congr_fun (congr_fun hK2 i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hab : a i = b j
    · rw [hab]; ring
    · have hne : ((a i ^ 2 : ℝ) : ℂ) - ((b j ^ 2 : ℝ) : ℂ) ≠ 0 := by
        have hr : a i ^ 2 - b j ^ 2 ≠ 0 := by
          have h1 := hA.eigenvalues_nonneg i
          have h2 := hB.eigenvalues_nonneg j
          have hsum : 0 < a i + b j := by
            rcases lt_or_eq_of_le h1 with h1' | h1'
            · linarith
            · rcases lt_or_eq_of_le h2 with h2' | h2'
              · linarith
              · exact (hab (by linarith)).elim
          intro h0
          have hfac : (a i - b j) * (a i + b j) = 0 := by linarith
          rcases mul_eq_zero.mp hfac with hd | hs
          · exact hab (by linarith)
          · linarith
        exact_mod_cast hr
      have hKij : K i j = 0 := (mul_eq_zero.mp (by linear_combination hij)).resolve_left hne
      simp [hKij]
  calc A = UA * Matrix.diagonal (fun i => (a i : ℂ)) * UAᴴ * (UB * UBᴴ) := by
          rw [hUB_r, mul_one, hA_sp]
    _ = UA * (Matrix.diagonal (fun i => (a i : ℂ)) * K) * UBᴴ := by
          simp only [K, Matrix.mul_assoc]
    _ = UA * (K * Matrix.diagonal (fun j => (b j : ℂ))) * UBᴴ := by rw [hK1]
    _ = (UA * UAᴴ) * (UB * Matrix.diagonal (fun j => (b j : ℂ)) * UBᴴ) := by
          simp only [K, Matrix.mul_assoc]
    _ = B := by rw [hUA_r, one_mul, ← hB_sp]

/-! ### 2. Trace AM–GM and Lieb–Schupp Trace Inequality (`Section 3`, Eq. (8)) -/

lemma trace_conjTranspose_mul_self_eq_sum_normSq (X : Matrix n n ℂ) :
    (Matrix.trace (Xᴴ * X)).re = ∑ i : n, ∑ j : n, Complex.normSq (X j i) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

lemma trace_conjTranspose_mul_self_pos_of_ne_zero {X : Matrix n n ℂ} (hX : X ≠ 0) :
    0 < (Matrix.trace (Xᴴ * X)).re := by
  rw [trace_conjTranspose_mul_self_eq_sum_normSq]
  have hex : ∃ j i : n, X j i ≠ 0 := by
    by_contra h
    push Not at h
    apply hX; ext j i; exact h j i
  rcases hex with ⟨j₀, i₀, hne⟩
  have hpos : 0 < Complex.normSq (X j₀ i₀) := Complex.normSq_pos.mpr hne
  have hinner : Complex.normSq (X j₀ i₀) ≤ ∑ j : n, Complex.normSq (X j i₀) :=
    Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ j₀)
  have houter : (∑ j : n, Complex.normSq (X j i₀)) ≤ ∑ i : n, ∑ j : n, Complex.normSq (X j i) :=
    Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i₀)
  linarith

/-- Matrix AM–GM inequality (Lieb–Schupp Eq. (9)):
    `‖Tr(P Q)‖ ≤ (1 / 2) * (Tr(P Pᴴ) + Tr(Q Qᴴ)).re`. -/
theorem norm_trace_mul_le_am_gm (P Q : Matrix n n ℂ) :
    ‖Matrix.trace (P * Q)‖ ≤
      ((Matrix.trace (P * Pᴴ)).re + (Matrix.trace (Q * Qᴴ)).re) / 2 := by
  have htrP : (Matrix.trace (P * Pᴴ)).re = ∑ i : n, ∑ j : n, Complex.normSq (P i j) := by
    have := trace_conjTranspose_mul_self_eq_sum_normSq Pᴴ
    rw [conjTranspose_conjTranspose] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [conjTranspose_apply, Complex.normSq_conj]
  have htrQ : (Matrix.trace (Q * Qᴴ)).re = ∑ i : n, ∑ j : n, Complex.normSq (Q j i) := by
    rw [Matrix.trace_mul_comm, trace_conjTranspose_mul_self_eq_sum_normSq Q, Finset.sum_comm]
  rw [htrP, htrQ]
  have htr : Matrix.trace (P * Q) = ∑ i : n, ∑ j : n, P i j * Q j i := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [htr]
  calc ‖∑ i : n, ∑ j : n, P i j * Q j i‖
      ≤ ∑ i : n, ‖∑ j : n, P i j * Q j i‖ := norm_sum_le _ _
    _ ≤ ∑ i : n, ∑ j : n, ‖P i j * Q j i‖ := Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ i : n, ∑ j : n, (Complex.normSq (P i j) + Complex.normSq (Q j i)) / 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
        nlinarith [sq_nonneg (‖P i j‖ - ‖Q j i‖)]
    _ = ((∑ i : n, ∑ j : n, Complex.normSq (P i j)) +
         (∑ i : n, ∑ j : n, Complex.normSq (Q j i))) / 2 := by
        simp_rw [← Finset.sum_div, Finset.sum_add_distrib]

private lemma entry_eq_zero_of_gram_diag_zero (W : Matrix n n ℂ) (i : n)
    (hdiag : (Wᴴ * W) i i = 0) (r : n) : W r i = 0 := by
  have hre : (∑ k : n, Complex.normSq (W k i)) = 0 := by
    have h1 := congrArg Complex.re hdiag
    rw [Matrix.mul_apply, Complex.re_sum, Complex.zero_re] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.normSq_apply]
    ring
  have hle : Complex.normSq (W r i) ≤ ∑ k : n, Complex.normSq (W k i) :=
    Finset.single_le_sum (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ r)
  exact Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg (W r i)])

/-- **Lieb–Schupp Trace Inequality (Lieb–Schupp Section 3, Eq. (8))**:
    For ANY square matrices `c, M, N : Matrix n n ℂ`, with `c_L = √(c cᴴ)` and `c_R = √(cᴴ c)`:
    `‖Tr(cᴴ M c Nᴴ)‖ ≤ (1 / 2) * (Tr(c_L M c_L Mᴴ) + Tr(c_R N c_R Nᴴ)).re`. -/
theorem lieb_schupp_trace_ineq (c M N : Matrix n n ℂ) :
    let cL := psdSqrt (posSemidef_self_mul_conjTranspose c)
    let cR := psdSqrt (Matrix.posSemidef_conjTranspose_mul_self c)
    ‖Matrix.trace (cᴴ * M * c * Nᴴ)‖ ≤
      ((Matrix.trace (cL * M * cL * Mᴴ)).re + (Matrix.trace (cR * N * cR * Nᴴ)).re) / 2 := by
  set hR := Matrix.posSemidef_conjTranspose_mul_self c
  set hL := posSemidef_self_mul_conjTranspose c
  set cR := psdSqrt hR
  set cL := psdSqrt hL
  set U : Matrix n n ℂ := (hR.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  set lam : n → ℝ := hR.isHermitian.eigenvalues
  have hlam_nn : ∀ i, 0 ≤ lam i := hR.eigenvalues_nonneg
  have hU_l : Uᴴ * U = 1 := hermitian_unitary_mul_left hR.isHermitian
  have hU_r : U * Uᴴ = 1 := hermitian_unitary_mul_right hR.isHermitian
  have hspecR : cᴴ * c = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ :=
    hermitian_spectral_eq hR.isHermitian
  set W : Matrix n n ℂ := c * U
  have hWW : Wᴴ * W = Matrix.diagonal (fun i => (lam i : ℂ)) := by
    calc Wᴴ * W = Uᴴ * (cᴴ * c) * U := by simp only [W, conjTranspose_mul, Matrix.mul_assoc]
      _ = (Uᴴ * U) * Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * U) := by
          rw [hspecR]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (lam i : ℂ)) := by rw [hU_l, one_mul, mul_one]
  set V : Matrix n n ℂ := Matrix.of fun r i =>
    if lam i = 0 then 0 else ((Real.sqrt (lam i) : ℝ) : ℂ)⁻¹ * W r i
  set Dsqrt : Matrix n n ℂ := Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ))
  have hDsqrt_h : Dsqrt.IsHermitian := diagonal_real_isHermitian (fun i => Real.sqrt (lam i))
  have hW_eq : W = V * Dsqrt := by
    ext r i
    simp only [V, Dsqrt, Matrix.mul_diagonal, of_apply]
    by_cases h0 : lam i = 0
    · simp only [h0, ↓reduceIte, zero_mul]
      have hdiag : (Wᴴ * W) i i = 0 := by
        rw [hWW, Matrix.diagonal_apply_eq, h0, Complex.ofReal_zero]
      exact entry_eq_zero_of_gram_diag_zero W i hdiag r
    · have hpos : 0 < Real.sqrt (lam i) := Real.sqrt_pos.mpr (lt_of_le_of_ne (hlam_nn i) (Ne.symm h0))
      have hne : ((Real.sqrt (lam i) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      simp only [h0, ↓reduceIte]
      field_simp [hne]
  have hc_svd : c = V * Dsqrt * Uᴴ := by
    calc c = c * (U * Uᴴ) := by rw [hU_r, mul_one]
      _ = W * Uᴴ := by simp only [W, Matrix.mul_assoc]
      _ = V * Dsqrt * Uᴴ := by rw [hW_eq]
  have hVV : Vᴴ * V = Matrix.diagonal (fun i => if lam i = 0 then (0 : ℂ) else 1) := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, V, of_apply, Matrix.diagonal_apply]
    by_cases hi : lam i = 0
    · simp [hi]
    · by_cases hj : lam j = 0
      · simp only [hi, hj, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        split_ifs with hij
        · subst hij; exact (hi hj).elim
        · rfl
      · simp only [hi, hj, ↓reduceIte]
        have hsum : ∑ x : n, star (((Real.sqrt (lam i) : ℝ) : ℂ)⁻¹ * W x i) *
            (((Real.sqrt (lam j) : ℝ) : ℂ)⁻¹ * W x j) =
            (((Real.sqrt (lam i) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (lam j) : ℝ) : ℂ)⁻¹) *
            (Wᴴ * W) i j := by
          simp only [Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [star_mul', RCLike.star_def, map_inv₀, Complex.conj_ofReal]
          ring
        rw [hsum, hWW, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          have hpos : 0 < lam i := lt_of_le_of_ne (hlam_nn i) (Ne.symm hi)
          have hsq : ((Real.sqrt (lam i) : ℝ) : ℂ) * ((Real.sqrt (lam i) : ℝ) : ℂ) = (lam i : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
          have hne : ((Real.sqrt (lam i) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
          simp only [↓reduceIte]
          rw [← hsq]; field_simp [hne]
        · simp [hij]
  set Dh : Matrix n n ℂ := Matrix.diagonal (fun i => ((Real.sqrt (Real.sqrt (lam i)) : ℝ) : ℂ))
  have hDh_h : Dh.IsHermitian := diagonal_real_isHermitian (fun i => Real.sqrt (Real.sqrt (lam i)))
  have hDh2 : Dh * Dh = Dsqrt := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have hVDV_eq_cL : V * Dsqrt * Vᴴ = cL := by
    have hA_psd : (V * Dsqrt * Vᴴ).PosSemidef := by
      have hfac : V * Dsqrt * Vᴴ = (Dh * Vᴴ)ᴴ * (Dh * Vᴴ) := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose, hDh_h.eq, ← hDh2]
        simp only [Matrix.mul_assoc]
      rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
    have hD_V : Dsqrt * (Vᴴ * V) = Dsqrt := by
      rw [hVV, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; by_cases hi : lam i = 0 <;> simp [hi]
    have hA_sq : (V * Dsqrt * Vᴴ) * (V * Dsqrt * Vᴴ) = cL * cL := by
      rw [psdSqrt_mul_self hL]
      calc (V * Dsqrt * Vᴴ) * (V * Dsqrt * Vᴴ)
          = V * (Dsqrt * (Vᴴ * V)) * Dsqrt * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * (Dsqrt * Dsqrt) * Vᴴ := by rw [hD_V]; simp only [Matrix.mul_assoc]
        _ = (V * Dsqrt * Uᴴ) * (U * Dsqrt * Vᴴ) := by
            calc V * (Dsqrt * Dsqrt) * Vᴴ
                = V * Dsqrt * ((1 : Matrix n n ℂ) * Dsqrt * Vᴴ) := by simp only [one_mul, Matrix.mul_assoc]
              _ = V * Dsqrt * ((Uᴴ * U) * Dsqrt * Vᴴ) := by rw [hU_l]
              _ = (V * Dsqrt * Uᴴ) * (U * Dsqrt * Vᴴ) := by simp only [Matrix.mul_assoc]
        _ = c * cᴴ := by
            rw [hc_svd, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hDsqrt_h.eq]
            simp only [Matrix.mul_assoc]
    exact psd_unique_of_sq_eq hA_psd (psdSqrt_posSemidef hL) hA_sq
  set P : Matrix n n ℂ := Dh * Vᴴ * M * V * Dh
  set Q : Matrix n n ℂ := Dh * Uᴴ * Nᴴ * U * Dh
  have hPQ : Matrix.trace (cᴴ * M * c * Nᴴ) = Matrix.trace (P * Q) := by
    have hc_dag : cᴴ = U * Dsqrt * Vᴴ := by
      rw [hc_svd, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          hDsqrt_h.eq, Matrix.mul_assoc]
    have h1 : (U * (Dh * Dh) * Vᴴ) * M * (V * (Dh * Dh) * Uᴴ) * Nᴴ =
        (U * Dh) * ((Dh * Vᴴ * M * V * Dh) * (Dh * Uᴴ * Nᴴ)) := by
      simp only [Matrix.mul_assoc]
    rw [hc_dag, hc_svd, ← hDh2, h1, Matrix.trace_mul_comm]
    apply congrArg Matrix.trace; simp only [P, Q, Matrix.mul_assoc]
  have hPP : Matrix.trace (P * Pᴴ) = Matrix.trace (cL * M * cL * Mᴴ) := by
    have hPd : Pᴴ = Dh * Vᴴ * Mᴴ * V * Dh := by
      simp only [P, conjTranspose_mul, conjTranspose_conjTranspose, hDh_h.eq, Matrix.mul_assoc]
    rw [hPd, ← hVDV_eq_cL]
    have h1 : P * (Dh * Vᴴ * Mᴴ * V * Dh) =
        (Dh * Vᴴ * M) * (V * (Dh * Dh) * Vᴴ * Mᴴ * V * Dh) := by
      simp only [P, Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    have h2 : (V * (Dh * Dh) * Vᴴ * Mᴴ * V * Dh) * (Dh * Vᴴ * M) =
        (V * Dsqrt * Vᴴ * Mᴴ) * (V * Dsqrt * Vᴴ * M) := by
      calc (V * (Dh * Dh) * Vᴴ * Mᴴ * V * Dh) * (Dh * Vᴴ * M)
          = V * (Dh * Dh) * Vᴴ * Mᴴ * V * (Dh * Dh) * Vᴴ * M := by simp only [Matrix.mul_assoc]
        _ = (V * Dsqrt * Vᴴ * Mᴴ) * (V * Dsqrt * Vᴴ * M) := by rw [hDh2]; simp only [Matrix.mul_assoc]
    rw [h2, Matrix.trace_mul_comm]
    apply congrArg Matrix.trace; simp only [Matrix.mul_assoc]
  have hQQ : Matrix.trace (Q * Qᴴ) = Matrix.trace (cR * N * cR * Nᴴ) := by
    have hQd : Qᴴ = Dh * Uᴴ * N * U * Dh := by
      simp only [Q, conjTranspose_mul, conjTranspose_conjTranspose, hDh_h.eq, Matrix.mul_assoc]
    have hcR_eq : cR = U * Dsqrt * Uᴴ := rfl
    rw [hQd, hcR_eq]
    have h1 : Q * (Dh * Uᴴ * N * U * Dh) =
        (Dh * Uᴴ * Nᴴ) * (U * (Dh * Dh) * Uᴴ * N * U * Dh) := by
      simp only [Q, Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    have h2 : (U * (Dh * Dh) * Uᴴ * N * U * Dh) * (Dh * Uᴴ * Nᴴ) =
        U * Dsqrt * Uᴴ * N * (U * Dsqrt * Uᴴ) * Nᴴ := by
      calc (U * (Dh * Dh) * Uᴴ * N * U * Dh) * (Dh * Uᴴ * Nᴴ)
          = U * (Dh * Dh) * Uᴴ * N * U * (Dh * Dh) * Uᴴ * Nᴴ := by simp only [Matrix.mul_assoc]
        _ = U * Dsqrt * Uᴴ * N * (U * Dsqrt * Uᴴ) * Nᴴ := by rw [hDh2]; simp only [Matrix.mul_assoc]
    rw [h2]
  dsimp only
  rw [hPQ, ← hPP, ← hQQ]
  exact norm_trace_mul_le_am_gm P Q

/-! ### 3. Section 4 & 5: Positive Ground State & Strict Spin-0 Overlap -/

/-- Reflection-symmetric spin Hamiltonian energy functional (Lieb–Schupp Eq. (7)):
    `E(c) = Re(Tr(c cᴴ h) + Tr((cᴴ c)ᵀ h) - ∑_k Tr(cᴴ S_k c S_kᴴ))`. -/
def reflectionEnergy (h : Matrix n n ℂ) {ι : Type*} (s : Finset ι)
    (S : ι → Matrix n n ℂ) (c : Matrix n n ℂ) : ℝ :=
  (Matrix.trace (c * cᴴ * h) + Matrix.trace ((cᴴ * c)ᵀ * h) -
    ∑ k ∈ s, Matrix.trace (cᴴ * S k * c * (S k)ᴴ)).re

/-- **Lieb–Schupp Sections 4 & 5 (`Existence of a positive ground state` & `Spin-0 overlap`)**:
    For any reflection-symmetric spin Hamiltonian with symmetric half-Hamiltonian `hᵀ = h`
    and spin coupling operators `(S k)ᵀ = ±(S k)ᴴ` (satisfied by all physical Pauli/Heisenberg
    spin operators `S_A^(x), S_A^(y), S_A^(z)`!), if `cᵀ = ±c`, then `c_L = √(c cᴴ) ⪰ 0`
    satisfies:
    1. `c_L.PosSemidef`,
    2. **Same normalization**: `Tr(c_L c_Lᴴ) = Tr(c cᴴ)`,
    3. **Energy inequality**: `reflectionEnergy h s S c_L ≤ reflectionEnergy h s S c`,
    4. **Positive spin-0 overlap (Section 5)**: if `c ≠ 0`, then `0 < (Tr c_L).re`! -/
theorem lieb_schupp_positive_ground_state (h : Matrix n n ℂ) (hh_sym : hᵀ = h)
    {ι : Type*} (s : Finset ι) (S : ι → Matrix n n ℂ)
    (hS_sym : ∀ k ∈ s, (S k)ᵀ = (S k)ᴴ ∨ (S k)ᵀ = -(S k)ᴴ)
    (c : Matrix n n ℂ) (hc_sym : cᵀ = c ∨ cᵀ = -c) :
    let cL := psdSqrt (posSemidef_self_mul_conjTranspose c)
    cL.PosSemidef ∧
    Matrix.trace (cL * cLᴴ) = Matrix.trace (c * cᴴ) ∧
    reflectionEnergy h s S cL ≤ reflectionEnergy h s S c ∧
    (c ≠ 0 → 0 < (Matrix.trace cL).re) := by
  set hL := posSemidef_self_mul_conjTranspose c
  set hR := Matrix.posSemidef_conjTranspose_mul_self c
  set cL := psdSqrt hL
  set cR := psdSqrt hR
  have hcL_h : cL.IsHermitian := psdSqrt_isHermitian hL
  have hcR_h : cR.IsHermitian := psdSqrt_isHermitian hR
  have hcL_psd : cL.PosSemidef := psdSqrt_posSemidef hL
  have hcR_psd : cR.PosSemidef := psdSqrt_posSemidef hR
  have hcL_sq : cL * cL = c * cᴴ := psdSqrt_mul_self hL
  have hcR_sq : cR * cR = cᴴ * c := psdSqrt_mul_self hR
  have hccT : (cᴴ * c)ᵀ = c * cᴴ := by
    rw [Matrix.transpose_mul]
    rcases hc_sym with hsym | hasym
    · have hcd : (cᴴ)ᵀ = cᴴ := by
        ext i j; simp only [transpose_apply, conjTranspose_apply]
        have := congr_fun (congr_fun hsym j) i
        simp only [transpose_apply] at this; rw [this]
      rw [hsym, hcd]
    · have hcd : (cᴴ)ᵀ = -cᴴ := by
        ext i j; simp only [transpose_apply, conjTranspose_apply, Matrix.neg_apply]
        have := congr_fun (congr_fun hasym j) i
        simp only [transpose_apply, Matrix.neg_apply] at this
        rw [this, star_neg]
      rw [hasym, hcd, neg_mul_neg]
  have hcRT_eq : cRᵀ = cL := by
    have hRT_sq : cRᵀ * cRᵀ = cL * cL := by
      rw [← Matrix.transpose_mul, hcR_sq, hccT, hcL_sq]
    have hRT_psd : cRᵀ.PosSemidef := by
      set X := psdSqrt hcR_psd
      have hXh : X.IsHermitian := psdSqrt_isHermitian hcR_psd
      have hX2 : X * X = cR := psdSqrt_mul_self hcR_psd
      have hXTh : Xᵀ.IsHermitian := by
        ext i j; simp only [conjTranspose_apply, transpose_apply]
        have := congr_fun (congr_fun hXh.eq j) i
        simpa [conjTranspose_apply] using this
      have hfac : cRᵀ = (Xᵀ)ᴴ * Xᵀ := by
        rw [hXTh.eq, ← Matrix.transpose_mul, hX2]
      rw [hfac]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    exact psd_unique_of_sq_eq hRT_psd hcL_psd hRT_sq
  refine ⟨hcL_psd, ?_, ?_, ?_⟩
  · rw [hcL_h.eq, hcL_sq]
  · unfold reflectionEnergy
    have hloc1 : Matrix.trace (cL * cLᴴ * h) = Matrix.trace (c * cᴴ * h) := by
      rw [hcL_h.eq, hcL_sq]
    have hloc2 : Matrix.trace ((cLᴴ * cL)ᵀ * h) = Matrix.trace ((cᴴ * c)ᵀ * h) := by
      rw [hcL_h.eq, hcL_sq, hccT]
      calc Matrix.trace ((c * cᴴ)ᵀ * h)
          = Matrix.trace (((c * cᴴ)ᵀ * h)ᵀ) := (Matrix.trace_transpose _).symm
        _ = Matrix.trace (hᵀ * (c * cᴴ)) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = Matrix.trace (h * (c * cᴴ)) := by rw [hh_sym]
        _ = Matrix.trace (c * cᴴ * h) := Matrix.trace_mul_comm _ _
    have hcross : ∀ k ∈ s,
        (Matrix.trace (cᴴ * S k * c * (S k)ᴴ)).re ≤
        (Matrix.trace (cLᴴ * S k * cL * (S k)ᴴ)).re := by
      intro k hk
      have htr := lieb_schupp_trace_ineq c (S k) (S k)
      dsimp only at htr
      have hre_le : (Matrix.trace (cᴴ * S k * c * (S k)ᴴ)).re ≤
          ‖Matrix.trace (cᴴ * S k * c * (S k)ᴴ)‖ := Complex.re_le_norm _
      have hR_eq_L : Matrix.trace (cR * S k * cR * (S k)ᴴ) =
          Matrix.trace (cL * S k * cL * (S k)ᴴ) := by
        have hT : Matrix.trace (cR * S k * cR * (S k)ᴴ) =
            Matrix.trace (((S k)ᴴ)ᵀ * cL * (S k)ᵀ * cL) := by
          rw [← Matrix.trace_transpose]
          simp only [Matrix.transpose_mul, hcRT_eq, Matrix.mul_assoc]
        rw [hT]
        rcases hS_sym k hk with hSk | hSk
        · have hSdT : ((S k)ᴴ)ᵀ = S k := by
            have := congrArg Matrix.transpose hSk
            simpa [Matrix.transpose_transpose] using this.symm
          rw [hSk, hSdT]
          have h1 : S k * cL * (S k)ᴴ * cL = (S k * cL * (S k)ᴴ) * cL := rfl
          rw [h1, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        · have hSdT : ((S k)ᴴ)ᵀ = -(S k) := by
            have h1 : S k = -((S k)ᴴ)ᵀ := by
              have := congrArg Matrix.transpose hSk
              simpa [Matrix.transpose_transpose, Matrix.transpose_neg] using this
            conv_rhs => rw [h1]
            rw [neg_neg]
          rw [hSk, hSdT]
          have h1 : (-S k) * cL * (-(S k)ᴴ) * cL = (S k * cL * (S k)ᴴ) * cL := by
            simp only [neg_mul, mul_neg, neg_neg]
          rw [h1, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      rw [hcL_h.eq]
      rw [hR_eq_L] at htr
      linarith
    have hsum_le : (∑ k ∈ s, Matrix.trace (cᴴ * S k * c * (S k)ᴴ)).re ≤
        (∑ k ∈ s, Matrix.trace (cLᴴ * S k * cL * (S k)ᴴ)).re := by
      simp only [Complex.re_sum]
      exact Finset.sum_le_sum hcross
    simp only [Complex.sub_re, Complex.add_re, hloc1, hloc2]
    linarith
  · intro hc_ne
    have hc_pos : 0 < (Matrix.trace (c * cᴴ)).re := by
      have := trace_conjTranspose_mul_self_pos_of_ne_zero (X := cᴴ) (fun h0 =>
        hc_ne (by rw [← conjTranspose_conjTranspose c, h0, conjTranspose_zero]))
      simpa using this
    set U : Matrix n n ℂ := (hcL_h.eigenvectorUnitary : Matrix n n ℂ)
    set μ : n → ℝ := hcL_h.eigenvalues
    have hμ_nn : ∀ i, 0 ≤ μ i := hcL_psd.eigenvalues_nonneg
    have hU_l : Uᴴ * U = 1 := hermitian_unitary_mul_left hcL_h
    have hsp : cL = U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ := hermitian_spectral_eq hcL_h
    have htr1 : (Matrix.trace cL).re = ∑ i : n, μ i := by
      rw [hsp, Matrix.trace_mul_cycle, hU_l, one_mul, Matrix.trace_diagonal]
      simp [Complex.re_sum]
    have htr2 : (Matrix.trace (c * cᴴ)).re = ∑ i : n, μ i ^ 2 := by
      rw [← hcL_sq]
      have hD : Matrix.diagonal (fun i => (μ i : ℂ)) * Matrix.diagonal (fun i => (μ i : ℂ)) =
          Matrix.diagonal (fun i => ((μ i ^ 2 : ℝ) : ℂ)) := by
        rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; push_cast; ring
      have hsq : cL * cL = U * Matrix.diagonal (fun i => ((μ i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
        calc cL * cL = U * Matrix.diagonal (fun i => (μ i : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ := by rw [hsp]; simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun i => (μ i : ℂ)) * Matrix.diagonal (fun i => (μ i : ℂ))) * Uᴴ := by
                rw [hU_l, mul_one]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i => ((μ i ^ 2 : ℝ) : ℂ)) * Uᴴ := by rw [hD]
      rw [hsq, Matrix.trace_mul_cycle, hU_l, one_mul, Matrix.trace_diagonal]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.ofReal_re]
    rw [htr1]
    rw [htr2] at hc_pos
    have hex : ∃ i : n, 0 < μ i := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : n, μ i ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by
        have : μ i = 0 := le_antisymm (hall i) (hμ_nn i)
        simp [this]
      linarith
    rcases hex with ⟨i₀, hi₀⟩
    have hle : μ i₀ ≤ ∑ i : n, μ i := Finset.single_le_sum (fun i _ => hμ_nn i) (Finset.mem_univ i₀)
    linarith

end
end QMC.Preconditions.LiebSchupp
