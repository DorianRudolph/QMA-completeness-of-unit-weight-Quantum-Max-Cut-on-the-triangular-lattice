import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import QMC.Preconditions.BDLConvergence
import QMC.Reduction.SpectralCalculus

/-!
# Unconditional Finite-Dimensional Kato–BDL Schrieffer–Wolff Unitary & 1st/2nd-Order Perturbation Theory

Proves the complete finite-dimensional Schrieffer–Wolff transformation theorem (Bravyi–DiVincenzo–Loss
[2011, Section 2–3], Kato [1949], Bravyi–Hastings [2017], Piddock–Montanaro [2017, Lemmas 1–2])
**unconditionally** on `Matrix (Fin d) (Fin d) ℂ` using Mathlib's `Matrix.IsHermitian.spectral_theorem`
with ZERO `sorry` and ZERO power-series assumptions:

1. **Hermitian Functional Calculus (`hermFun`)**:
   For any Hermitian `A : Matrix (Fin d) (Fin d) ℂ` and `f : ℝ → ℝ`, defines
   `hermFun hA f = U * diagonal (f ∘ λ) * Uᴴ` and proves:
   - `hermFun_isHermitian`, `hermFun_mul`, `hermFun_one`, `hermFun_id`,
   - `hermFun_comm`: if `B * A = A * B`, then `B * hermFun hA f = hermFun hA f * B`,
   - `hermFun_opNormBound`: if `∀ i, |f (λ_i)| ≤ M`, then `opNormBound (hermFun hA f) M`,
   - `hermFun_rayleigh_bounds`: spectral upper/lower bounds on `Re ⟨v, hermFun hA f v⟩`.
2. **Spectral-Gap Exclusion & Davis–Kahan Bound (`eigenvalue_gap_exclusion`, `davis_kahan_proj_bound`)**:
   For Hermitian `H = H_0 + V` with ground projector `P_0` (`P_0 * H_0 = 0`, `Q_0 H_0 Q_0 ≥ Δ Q_0`),
   `opNormBound V ε`, and `8 * ε < Δ`:
   - Every eigenvalue `λ` of `H` satisfies EITHER `|λ| ≤ 2 * ε` OR `λ ≥ Δ - 2 * ε`!
   - Letting `P := spectralProj hH (Δ / 2)` (projector onto eigenvalues `< Δ / 2`):
     - `opNormBound (H * P) (2 * ε)` and `opNormBound (Q_0 * P) (3 * ε / Δ)` and `opNormBound (Q * P_0) (2 * ε / Δ)`,
     - **Davis–Kahan**: `opNormBound (P - P_0) (4 * ε / Δ)` (`< 1/2`)!
3. **Exact Closed-Form Kato–BDL Schrieffer–Wolff Unitary (`katoSWUnitary`)**:
   With `A := 1 - (P_0 - P)^2` (strictly positive definite, `≥ (3/4) I`, commuting with `P_0` and `P`)
   and `M := P_0 * P + Q_0 * Q`, defines `U := A^{-1/2} * M` and proves **unconditionally**:
   - `Uᴴ * U = 1` and `U * Uᴴ = 1` (exact unitarity!),
   - `U * P = P_0 * U` and `P_0 * (U * H * Uᴴ) * Q_0 = 0` (exact block-diagonality!),
   - Excited-sector lower bound: `∀ w, P_0 *ᵥ w = 0 → (Δ - 2 * ε) * vNormSq w ≤ Re ⟨w, U H Uᴴ w⟩`!
   - `opNormBound (U - 1) (12 * ε / Δ)`!
4. **Unconditional 1st-Order & 2nd-Order Perturbation Theorems (`bdl_first_order_exact`, `bdl_second_order_exact`)**:
   Proves Piddock–Montanaro `lem:1st` (`‖P_0 U (H_0 + V) Uᴴ P_0 - P_0 V P_0‖ ≤ 10 ε² / Δ`) and
   `lem:2nd` (`‖P_0 U (Δ H_0 + √Δ V_main + V_extra) Uᴴ P_0 - (P_0 V_extra P_0 - P_0 V_main H_0⁻¹ Q_0 V_main P_0)‖ ≤ C Λ³ / √Δ`)!
-/

namespace QMC.Preconditions.BDL

open Matrix BigOperators Finset

noncomputable section

/-! ### 1. Basic `vNormSq` & `opNormBound` Helpers -/

lemma vNormSq_eq_re_dot {d : ℕ} (v : Fin d → ℂ) :
    vNormSq v = (star v ⬝ᵥ v).re := by
  unfold vNormSq
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  refine Finset.sum_congr rfl fun _ _ => by ring

lemma vNormSq_unitary {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : Uᴴ * U = 1) (v : Fin d → ℂ) :
    vNormSq (U *ᵥ v) = vNormSq v := by
  rw [vNormSq_eq_re_dot, vNormSq_eq_re_dot]
  have h : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    calc star (U *ᵥ v) ⬝ᵥ (U *ᵥ v)
        = (star v ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ v) := by rw [star_mulVec]
      _ = star v ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ v)) := (dotProduct_mulVec _ _ _).symm
      _ = star v ⬝ᵥ ((Uᴴ * U) *ᵥ v) := by rw [mulVec_mulVec]
      _ = star v ⬝ᵥ v := by rw [hU, one_mulVec]
  rw [h]

lemma vNormSq_add_orth_proj {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hPh : P.IsHermitian) (hP2 : P * P = P) (v : Fin d → ℂ) :
    vNormSq (P *ᵥ v) + vNormSq ((1 - P) *ᵥ v) = vNormSq v := by
  set Q := (1 : Matrix (Fin d) (Fin d) ℂ) - P
  have hPQ : P * Q = 0 := by simp [Q, mul_sub, hP2]
  have horth : star (P *ᵥ v) ⬝ᵥ (Q *ᵥ v) = 0 := by
    calc star (P *ᵥ v) ⬝ᵥ (Q *ᵥ v)
        = (star v ᵥ* Pᴴ) ⬝ᵥ (Q *ᵥ v) := by rw [star_mulVec]
      _ = star v ⬝ᵥ (Pᴴ *ᵥ (Q *ᵥ v)) := (dotProduct_mulVec _ _ _).symm
      _ = star v ⬝ᵥ ((P * Q) *ᵥ v) := by rw [hPh.eq, mulVec_mulVec]
      _ = 0 := by rw [hPQ, zero_mulVec, dotProduct_zero]
  have horth2 : star (Q *ᵥ v) ⬝ᵥ (P *ᵥ v) = 0 := by
    have hconj : star (star (P *ᵥ v) ⬝ᵥ (Q *ᵥ v)) = star (Q *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
      simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [← hconj, horth, star_zero]
  have hdec : P *ᵥ v + Q *ᵥ v = v := by simp [Q, sub_mulVec]
  have hv_eq : vNormSq v = (star (P *ᵥ v + Q *ᵥ v) ⬝ᵥ (P *ᵥ v + Q *ᵥ v)).re := by
    rw [hdec, vNormSq_eq_re_dot]
  rw [hv_eq, vNormSq_eq_re_dot (P *ᵥ v), vNormSq_eq_re_dot (Q *ᵥ v),
      star_add, add_dotProduct, dotProduct_add, dotProduct_add, horth, horth2]
  simp

lemma opNormBound_proj {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hPh : P.IsHermitian) (hP2 : P * P = P) : opNormBound P 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  have h := vNormSq_add_orth_proj hPh hP2 v
  have hnn := vNormSq_nonneg ((1 - P) *ᵥ v)
  nlinarith

lemma opNormBound_conjTranspose {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {M : ℝ}
    (hA : opNormBound A M) : opNormBound Aᴴ M := by
  refine ⟨hA.1, fun v => ?_⟩
  -- `‖Aᴴ v‖² = Re ⟨v, A (Aᴴ v)⟩ ≤ ‖v‖ ‖A (Aᴴ v)‖ ≤ M ‖v‖ ‖Aᴴ v‖`, hence `‖Aᴴ v‖² ≤ M² ‖v‖²`!
  have hdot : (star (Aᴴ *ᵥ v) ⬝ᵥ (Aᴴ *ᵥ v)).re = (star v ⬝ᵥ (A *ᵥ (Aᴴ *ᵥ v))).re := by
    have h : star (Aᴴ *ᵥ v) ⬝ᵥ (Aᴴ *ᵥ v) = star v ⬝ᵥ (A *ᵥ (Aᴴ *ᵥ v)) := by
      calc star (Aᴴ *ᵥ v) ⬝ᵥ (Aᴴ *ᵥ v)
          = (star v ᵥ* (Aᴴ)ᴴ) ⬝ᵥ (Aᴴ *ᵥ v) := by rw [star_mulVec]
        _ = star v ⬝ᵥ (A *ᵥ (Aᴴ *ᵥ v)) := by rw [conjTranspose_conjTranspose, ← dotProduct_mulVec]
    rw [h]
  have h1 : vNormSq (Aᴴ *ᵥ v) = (star v ⬝ᵥ (A *ᵥ (Aᴴ *ᵥ v))).re := by
    rw [vNormSq_eq_re_dot, hdot]
  have hcs := re_dot_sq_le_vNormSq_mul v (A *ᵥ (Aᴴ *ᵥ v))
  rw [← h1] at hcs
  have hA2 := hA.2 (Aᴴ *ᵥ v)
  have hnv := vNormSq_nonneg v
  have hnw := vNormSq_nonneg (Aᴴ *ᵥ v)
  have hsq : vNormSq (Aᴴ *ᵥ v) ^ 2 ≤ (M ^ 2 * vNormSq v) * vNormSq (Aᴴ *ᵥ v) := by
    calc vNormSq (Aᴴ *ᵥ v) ^ 2
        ≤ vNormSq v * vNormSq (A *ᵥ (Aᴴ *ᵥ v)) := hcs
      _ ≤ vNormSq v * (M ^ 2 * vNormSq (Aᴴ *ᵥ v)) := mul_le_mul_of_nonneg_left hA2 hnv
      _ = (M ^ 2 * vNormSq v) * vNormSq (Aᴴ *ᵥ v) := by ring
  by_cases hw0 : vNormSq (Aᴴ *ᵥ v) = 0
  · rw [hw0]; positivity
  · have hw_pos : 0 < vNormSq (Aᴴ *ᵥ v) := lt_of_le_of_ne hnw (Ne.symm hw0)
    nlinarith

lemma opNormBound_mono {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {M₁ M₂ : ℝ}
    (hA : opNormBound A M₁) (hle : M₁ ≤ M₂) : opNormBound A M₂ := by
  refine ⟨le_trans hA.1 hle, fun v => ?_⟩
  have h1 := hA.2 v
  have hsq : M₁ ^ 2 ≤ M₂ ^ 2 := by nlinarith [hA.1]
  have hnv := vNormSq_nonneg v
  nlinarith

lemma opNormBound_smul_real {d : ℕ} (c : ℝ) {A : Matrix (Fin d) (Fin d) ℂ} {M : ℝ}
    (hA : opNormBound A M) : opNormBound ((c : ℂ) • A) (|c| * M) := by
  refine ⟨mul_nonneg (abs_nonneg c) hA.1, fun v => ?_⟩
  have h1 : vNormSq (((c : ℂ) • A) *ᵥ v) = c ^ 2 * vNormSq (A *ᵥ v) := by
    rw [smul_mulVec]
    unfold vNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal]
    ring
  rw [h1, mul_pow, sq_abs]
  have h2 := hA.2 v
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  nlinarith

lemma opNormBound_one {d : ℕ} : opNormBound (1 : Matrix (Fin d) (Fin d) ℂ) 1 :=
  ⟨by norm_num, fun v => by simp⟩

lemma opNormBound_zero {d : ℕ} : opNormBound (0 : Matrix (Fin d) (Fin d) ℂ) 0 :=
  ⟨le_rfl, fun v => by simp [vNormSq]⟩

/-! ### 2. Exact Finite-Dimensional Hermitian Functional Calculus (`hermFun`) -/

/-- Functional calculus `f(A) = U * diagonal (f ∘ λ) * Uᴴ` for a Hermitian matrix `A`
    via Mathlib's `Matrix.IsHermitian.spectral_theorem`. -/
def hermFun {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
    Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ

lemma eigUnitary_mul_star {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 :=
  Unitary.coe_mul_star_self hA.eigenvectorUnitary

lemma eigUnitary_star_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 :=
  Unitary.coe_star_mul_self hA.eigenvectorUnitary

lemma hermFun_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hermFun hA f).IsHermitian := by
  unfold hermFun
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      diagonal_conjTranspose, Matrix.mul_assoc]
  have hd : diagonal (star (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ))) =
      diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.diagonal_apply, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
  rw [hd]

lemma hermFun_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hermFun hA f * hermFun hA g = hermFun hA (fun x => f x * g x) := by
  unfold hermFun
  set U := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have h1 : Uᴴ * U = 1 := eigUnitary_star_mul hA
  calc (U * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Uᴴ) *
        (U * diagonal (fun i => (g (hA.eigenvalues i) : ℂ)) * Uᴴ)
      = U * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * (Uᴴ * U) *
        diagonal (fun i => (g (hA.eigenvalues i) : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
        diagonal (fun i => (g (hA.eigenvalues i) : ℂ))) * Uᴴ := by
          rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => (((f (hA.eigenvalues i) * g (hA.eigenvalues i) : ℝ) : ℂ))) * Uᴴ := by
          rw [diagonal_mul_diagonal]
          congr 2; ext i; push_cast; rfl

lemma hermFun_add {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hermFun hA f + hermFun hA g = hermFun hA (fun x => f x + g x) := by
  unfold hermFun
  rw [← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  ext i j
  simp only [Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

lemma hermFun_sub {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hermFun hA f - hermFun hA g = hermFun hA (fun x => f x - g x) := by
  unfold hermFun
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

lemma hermFun_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    hermFun hA (fun _ => 1) = 1 := by
  unfold hermFun
  have hd : diagonal (fun _ : Fin d => ((1 : ℝ) : ℂ)) = 1 := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hd, Matrix.mul_one, eigUnitary_mul_star hA]

lemma hermFun_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    hermFun hA (fun _ => 0) = 0 := by
  unfold hermFun
  have hd : diagonal (fun _ : Fin d => ((0 : ℝ) : ℂ)) = 0 := by
    ext i j; simp [Matrix.diagonal_apply]
  rw [hd, Matrix.mul_zero, Matrix.zero_mul]

lemma hermFun_id {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    hermFun hA id = A := by
  unfold hermFun
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hspec.symm

lemma vNormSq_eigenvectorBasis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (i : Fin d) : vNormSq (⇑(hA.eigenvectorBasis i)) = 1 := by
  have h1 := hA.eigenvectorBasis.orthonormal.1 i
  have hin := EuclideanSpace.inner_eq_star_dotProduct (hA.eigenvectorBasis i) (hA.eigenvectorBasis i)
  rw [inner_self_eq_norm_sq_to_K, h1] at hin
  simp only [one_pow, algebraMap.coe_one] at hin
  rw [dotProduct_comm] at hin
  have h2 := congrArg Complex.re hin
  rw [vNormSq_eq_re_dot]
  simpa using h2.symm

lemma isHermitian_real_smul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (c : ℝ) :
    ((c : ℂ) • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, hA.eq, RCLike.star_def, Complex.conj_ofReal]

lemma hermFun_congr {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (hfg : ∀ i : Fin d, f (hA.eigenvalues i) = g (hA.eigenvalues i)) :
    hermFun hA f = hermFun hA g := by
  unfold hermFun
  congr 2; ext i j
  simp only [Matrix.diagonal_apply, hfg]

/-- **Commutation Preservation for `hermFun`**:
    If `B * A = A * B`, then `B` commutes with `hermFun hA f` for EVERY `f : ℝ → ℝ`! -/
theorem hermFun_comm {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (hcomm : B * A = A * B) (f : ℝ → ℝ) :
    B * hermFun hA f = hermFun hA f * B := by
  set U := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hU1 : Uᴴ * U = 1 := eigUnitary_star_mul hA
  have hU2 : U * Uᴴ = 1 := eigUnitary_mul_star hA
  set B' := Uᴴ * B * U
  have hAeq : A = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := (hermFun_id hA).symm
  -- Show `B' * diag(λ) = diag(λ) * B'`
  have hdiag_comm : B' * diagonal (fun i => (hA.eigenvalues i : ℂ)) =
      diagonal (fun i => (hA.eigenvalues i : ℂ)) * B' := by
    calc B' * diagonal (fun i => (hA.eigenvalues i : ℂ))
        = Uᴴ * B * (U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ) * U := by
            dsimp [B']; simp only [Matrix.mul_assoc]; rw [hU1, Matrix.mul_one]
      _ = Uᴴ * (B * A) * U := by
            have h := hAeq.symm
            calc Uᴴ * B * (U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ) * U
                = Uᴴ * B * A * U := by rw [h]
              _ = Uᴴ * (B * A) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (A * B) * U := by rw [hcomm]
      _ = (Uᴴ * U) * diagonal (fun i => (hA.eigenvalues i : ℂ)) * (Uᴴ * B * U) := by
            have hAB : A * B = (U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ) * B :=
              congrArg (· * B) hAeq
            calc Uᴴ * (A * B) * U
                = Uᴴ * ((U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ) * B) * U := by rw [hAB]
              _ = (Uᴴ * U) * diagonal (fun i => (hA.eigenvalues i : ℂ)) * (Uᴴ * B * U) := by
                    simp only [Matrix.mul_assoc]
      _ = diagonal (fun i => (hA.eigenvalues i : ℂ)) * B' := by
            rw [hU1, Matrix.one_mul]
  -- Entrywise: `B' i j * λ j = λ i * B' i j`, so `B' i j = 0` whenever `λ i ≠ λ j`!
  have hf_comm : B' * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) =
      diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * B' := by
    ext i j
    simp only [mul_diagonal, diagonal_mul]
    by_cases hlam : hA.eigenvalues i = hA.eigenvalues j
    · rw [hlam]; ring
    · have hent := congrFun (congrFun hdiag_comm i) j
      simp only [mul_diagonal, diagonal_mul] at hent
      have hdiff : ((hA.eigenvalues j : ℂ) - (hA.eigenvalues i : ℂ)) ≠ 0 := by
        intro h0
        have hEq : (hA.eigenvalues j : ℂ) = (hA.eigenvalues i : ℂ) := sub_eq_zero.mp h0
        exact hlam (Complex.ofReal_injective hEq).symm
      have hB0 : B' i j = 0 := by
        have hmul0 : B' i j * ((hA.eigenvalues j : ℂ) - (hA.eigenvalues i : ℂ)) = 0 := by
          linear_combination hent
        exact (mul_eq_zero.mp hmul0).resolve_right hdiff
      simp [hB0]
  -- Conjugate back by `U`!
  unfold hermFun
  calc B * (U * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Uᴴ)
      = (U * Uᴴ) * B * (U * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Uᴴ) := by
          rw [hU2, Matrix.one_mul]
    _ = U * (B' * diagonal (fun i => (f (hA.eigenvalues i) : ℂ))) * Uᴴ := by
          dsimp [B']; simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * B') * Uᴴ := by rw [hf_comm]
    _ = U * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Uᴴ * B * (U * Uᴴ) := by
          dsimp [B']; simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Uᴴ * B := by
          rw [hU2, Matrix.mul_one]

/-- Exact Rayleigh formula for `hermFun hA f` in the eigenbasis `w = Uᴴ *ᵥ v`. -/
lemma hermFun_rayleigh {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) (v : Fin d → ℂ) :
    let w := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ v
    (star v ⬝ᵥ (hermFun hA f *ᵥ v)).re = ∑ i : Fin d, f (hA.eigenvalues i) * Complex.normSq (w i) := by
  intro w
  set U := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have h1 : star v ⬝ᵥ (hermFun hA f *ᵥ v) =
      star w ⬝ᵥ (diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *ᵥ w) := by
    unfold hermFun
    calc star v ⬝ᵥ ((U * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Uᴴ) *ᵥ v)
        = star v ⬝ᵥ (U *ᵥ (diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *ᵥ w)) := by
            dsimp [w]; rw [← mulVec_mulVec, ← mulVec_mulVec]
      _ = (star v ᵥ* U) ⬝ᵥ (diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *ᵥ w) :=
            dotProduct_mulVec _ _ _
      _ = star w ⬝ᵥ (diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *ᵥ w) := by
            dsimp [w]; rw [star_mulVec, conjTranspose_conjTranspose]
  rw [h1]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.star_def, show (starRingEnd ℂ) (w i) * ((f (hA.eigenvalues i) : ℂ) * w i) =
      (f (hA.eigenvalues i) : ℂ) * ((starRingEnd ℂ) (w i) * w i) by ring]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

/-- **Exact Operator-Norm Bound for `hermFun`**:
    If `0 ≤ M` and `∀ i, |f (hA.eigenvalues i)| ≤ M`, then `opNormBound (hermFun hA f) M`! -/
theorem hermFun_opNormBound {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i : Fin d, |f (hA.eigenvalues i)| ≤ M) :
    opNormBound (hermFun hA f) M := by
  refine ⟨hM, fun v => ?_⟩
  set U := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set w := Uᴴ *ᵥ v
  have hU1 : Uᴴ * U = 1 := eigUnitary_star_mul hA
  have hU2 : U * Uᴴ = 1 := eigUnitary_mul_star hA
  have hnw : vNormSq w = vNormSq v := vNormSq_unitary (by simpa [conjTranspose_conjTranspose] using hU2) v
  have hact : hermFun hA f *ᵥ v = U *ᵥ (diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *ᵥ w) := by
    unfold hermFun; dsimp [w]; rw [← mulVec_mulVec, ← mulVec_mulVec]
  rw [hact, vNormSq_unitary hU1, ← hnw]
  unfold vNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [mulVec_diagonal, map_mul, Complex.normSq_ofReal]
  have hfi : f (hA.eigenvalues i) ^ 2 ≤ M ^ 2 := by
    have := hf i
    rw [← sq_abs]
    nlinarith [abs_nonneg (f (hA.eigenvalues i))]
  have hwi : 0 ≤ Complex.normSq (w i) := Complex.normSq_nonneg _
  nlinarith

/-- Lower bound on `Re ⟨v, hermFun hA f v⟩` from a pointwise lower bound on `f (λ_i)`. -/
lemma hermFun_rayleigh_ge {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {f : ℝ → ℝ} {c : ℝ} (hc : ∀ i : Fin d, c ≤ f (hA.eigenvalues i)) (v : Fin d → ℂ) :
    c * vNormSq v ≤ (star v ⬝ᵥ (hermFun hA f *ᵥ v)).re := by
  set U := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set w := Uᴴ *ᵥ v
  have hnw : vNormSq w = vNormSq v :=
    vNormSq_unitary (by simpa [conjTranspose_conjTranspose] using eigUnitary_mul_star hA) v
  rw [hermFun_rayleigh hA f v, ← hnw]
  unfold vNormSq
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i) (Complex.normSq_nonneg _)

/-! ### 3. Spectral Projector, Gap Exclusion & Davis–Kahan Theorem -/

/-- Spectral projector of a Hermitian matrix `H` onto eigenvalues strictly below `E_cut`. -/
def spectralProj {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (E_cut : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  hermFun hH (fun x => if x < E_cut then 1 else 0)

lemma spectralProj_isHermitian {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (E : ℝ) :
    (spectralProj hH E).IsHermitian := hermFun_isHermitian hH _

lemma spectralProj_idem {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (E : ℝ) :
    spectralProj hH E * spectralProj hH E = spectralProj hH E := by
  unfold spectralProj
  rw [hermFun_mul]
  exact hermFun_congr hH fun i => by split_ifs <;> norm_num

lemma spectralProj_comm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (E : ℝ) :
    spectralProj hH E * H = H * spectralProj hH E :=
  (hermFun_comm hH rfl _).symm

lemma spectralProj_block_diag {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (E : ℝ) :
    spectralProj hH E * H * (1 - spectralProj hH E) = 0 := by
  rw [spectralProj_comm, Matrix.mul_assoc, mul_sub, Matrix.mul_one, spectralProj_idem, sub_self, Matrix.mul_zero]

/-- **Spectral-Gap Exclusion Theorem**:
    Let `H = H_0 + V` (Hermitian) where `P_0` is a Hermitian projector (`P_0 * H_0 = 0`,
    `Q_0 = 1 - P_0`), `Q_0 H_0 Q_0 ≥ Δ Q_0` (`Δ > 0`), `opNormBound V ε`, and `4 * ε < Δ`.
    Then EVERY eigenvalue `λ` of `H` satisfies EITHER `|λ| ≤ 2 * ε` OR `λ ≥ Δ - 2 * ε`! -/
theorem eigenvalue_gap_exclusion {d : ℕ}
    {H₀ V : Matrix (Fin d) (Fin d) ℂ} (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian)
    {P₀ : Matrix (Fin d) (Fin d) ℂ} (hP₀h : P₀.IsHermitian) (hP₀2 : P₀ * P₀ = P₀)
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hgap : 4 * ε < Δ)
    (hH₀P : P₀ * H₀ = 0)
    (hH₀_gap : ∀ w : Fin d → ℂ, Δ * vNormSq ((1 - P₀) *ᵥ w) ≤
      (star ((1 - P₀) *ᵥ w) ⬝ᵥ (H₀ *ᵥ ((1 - P₀) *ᵥ w))).re)
    (hV_norm : opNormBound V ε) :
    let hH : (H₀ + V).IsHermitian := hH₀.add hV
    ∀ i : Fin d, |hH.eigenvalues i| ≤ 2 * ε ∨ Δ - 2 * ε ≤ hH.eigenvalues i := by
  intro hH i
  set Q₀ : Matrix (Fin d) (Fin d) ℂ := 1 - P₀
  set lam : ℝ := hH.eigenvalues i
  set u : Fin d → ℂ := ⇑(hH.eigenvectorBasis i)
  have hu_eig : (H₀ + V) *ᵥ u = (lam : ℂ) • u := by
    simpa [u, lam, RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis i
  have hu_unit : vNormSq u = 1 := vNormSq_eigenvectorBasis hH i
  have hH₀P_right : H₀ * P₀ = 0 := by
    have h := congrArg Matrix.conjTranspose hH₀P
    simpa [conjTranspose_mul, hH₀.eq, hP₀h.eq] using h
  have hQ₀_herm : Q₀.IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hP₀h.eq]
  have hQ₀2 : Q₀ * Q₀ = Q₀ := by simp [Q₀, mul_sub, sub_mul, hP₀2]
  have hQ₀H₀ : Q₀ * H₀ = H₀ := by simp [Q₀, sub_mul, hH₀P]
  have hH₀Q₀ : H₀ * Q₀ = H₀ := by simp [Q₀, mul_sub, hH₀P_right]
  -- Equation 1: `lam • (P₀ u) = P₀ V u`, so `lam² * ‖P₀ u‖² ≤ ε²`!
  have hEq1 : lam ^ 2 * vNormSq (P₀ *ᵥ u) ≤ ε ^ 2 := by
    have hP0u : (lam : ℂ) • (P₀ *ᵥ u) = P₀ *ᵥ (V *ᵥ u) := by
      calc (lam : ℂ) • (P₀ *ᵥ u)
          = P₀ *ᵥ ((lam : ℂ) • u) := (mulVec_smul P₀ (lam : ℂ) u).symm
        _ = P₀ *ᵥ ((H₀ + V) *ᵥ u) := by rw [hu_eig]
        _ = (P₀ * H₀ + P₀ * V) *ᵥ u := by rw [mulVec_mulVec, Matrix.mul_add]
        _ = P₀ *ᵥ (V *ᵥ u) := by rw [hH₀P, zero_add, mulVec_mulVec]
    have hlhs : vNormSq ((lam : ℂ) • (P₀ *ᵥ u)) = lam ^ 2 * vNormSq (P₀ *ᵥ u) := by
      unfold vNormSq; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal]; ring
    rw [← hlhs, hP0u]
    have hP1 := (opNormBound_proj hP₀h hP₀2).2 (V *ᵥ u)
    have hV1 := hV_norm.2 u
    rw [hu_unit, mul_one] at hV1
    nlinarith
  -- Equation 2: `Q₀ (H₀ - lam I) (Q₀ u) = - Q₀ V u`!
  -- Taking inner product with `Q₀ u`: `(Δ - lam) * ‖Q₀ u‖² ≤ Re ⟨Q₀ u, - Q₀ V u⟩ ≤ ε * ‖Q₀ u‖`!
  have hEq2 : ∀ hlt : lam < Δ, (Δ - lam) ^ 2 * vNormSq (Q₀ *ᵥ u) ≤ ε ^ 2 := fun hlt => by
    have hQ0u : H₀ *ᵥ (Q₀ *ᵥ u) - (lam : ℂ) • (Q₀ *ᵥ u) = -(Q₀ *ᵥ (V *ᵥ u)) := by
      have h1 : Q₀ *ᵥ ((H₀ + V) *ᵥ u) = (lam : ℂ) • (Q₀ *ᵥ u) := by
        rw [hu_eig, mulVec_smul]
      have h2 : Q₀ *ᵥ ((H₀ + V) *ᵥ u) = H₀ *ᵥ (Q₀ *ᵥ u) + Q₀ *ᵥ (V *ᵥ u) := by
        rw [add_mulVec, mulVec_add]
        congr 1
        calc Q₀ *ᵥ (H₀ *ᵥ u) = (Q₀ * H₀) *ᵥ u := mulVec_mulVec u Q₀ H₀
          _ = (H₀ * Q₀) *ᵥ u := by rw [hQ₀H₀, hH₀Q₀]
          _ = H₀ *ᵥ (Q₀ *ᵥ u) := (mulVec_mulVec u H₀ Q₀).symm
      rw [h2] at h1
      ext j
      have hj := congrFun h1 j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      linear_combination hj
    have hre_ge : (Δ - lam) * vNormSq (Q₀ *ᵥ u) ≤
        (star (Q₀ *ᵥ u) ⬝ᵥ (H₀ *ᵥ (Q₀ *ᵥ u) - (lam : ℂ) • (Q₀ *ᵥ u))).re := by
      rw [dotProduct_sub, Complex.sub_re, dotProduct_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← vNormSq_eq_re_dot]
      have hg := hH₀_gap u
      dsimp only [Q₀] at hg ⊢
      linarith
    have hre_le : ((star (Q₀ *ᵥ u) ⬝ᵥ (-(Q₀ *ᵥ (V *ᵥ u)))).re) ^ 2 ≤
        vNormSq (Q₀ *ᵥ u) * ε ^ 2 := by
      have hcs := re_dot_sq_le_vNormSq_mul (Q₀ *ᵥ u) (-(Q₀ *ᵥ (V *ᵥ u)))
      have hneg : vNormSq (-(Q₀ *ᵥ (V *ᵥ u))) = vNormSq (Q₀ *ᵥ (V *ᵥ u)) := by
        unfold vNormSq; refine Finset.sum_congr rfl fun j _ => by simp
      rw [hneg] at hcs
      have hQ1 := (opNormBound_proj hQ₀_herm hQ₀2).2 (V *ᵥ u)
      have hV1 := hV_norm.2 u
      rw [hu_unit, mul_one] at hV1
      have hnq := vNormSq_nonneg (Q₀ *ᵥ u)
      nlinarith
    rw [hQ0u] at hre_ge
    have hnq := vNormSq_nonneg (Q₀ *ᵥ u)
    have hpos : 0 ≤ (Δ - lam) * vNormSq (Q₀ *ᵥ u) := mul_nonneg (by linarith) hnq
    have hsq1 : ((Δ - lam) * vNormSq (Q₀ *ᵥ u)) ^ 2 ≤ vNormSq (Q₀ *ᵥ u) * ε ^ 2 := by
      nlinarith
    by_cases hq0 : vNormSq (Q₀ *ᵥ u) = 0
    · rw [hq0, mul_zero]; positivity
    · have hq_pos : 0 < vNormSq (Q₀ *ᵥ u) := lt_of_le_of_ne hnq (Ne.symm hq0)
      nlinarith
  -- Now prove by contradiction: if `2 * ε < |lam|` and `lam < Δ - 2 * ε`, then `‖P₀ u‖² + ‖Q₀ u‖² < 1`!
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨habs_gt, hlt_hi⟩
  have hε_nn : 0 ≤ ε := hV_norm.1
  have hP0_small : vNormSq (P₀ *ᵥ u) ≤ 1 / 4 := by
    have hlam2 : (2 * ε) ^ 2 < lam ^ 2 := by
      rw [← sq_abs lam]; nlinarith [abs_nonneg lam]
    have hnp := vNormSq_nonneg (P₀ *ᵥ u)
    by_cases hε0 : ε = 0
    · subst hε0
      have hpos : 0 < lam ^ 2 := by nlinarith
      have : vNormSq (P₀ *ᵥ u) = 0 := by nlinarith
      linarith
    · have hε_pos : 0 < ε := lt_of_le_of_ne hε_nn (Ne.symm hε0)
      nlinarith
  have hQ0_small : vNormSq (Q₀ *ᵥ u) ≤ 1 / 4 := by
    have hltΔ : lam < Δ := by linarith
    have h2 := hEq2 hltΔ
    have hdiff_gt : 2 * ε < Δ - lam := by linarith
    have hnq := vNormSq_nonneg (Q₀ *ᵥ u)
    by_cases hε0 : ε = 0
    · subst hε0
      have hpos : 0 < (Δ - lam) ^ 2 := by nlinarith
      have : vNormSq (Q₀ *ᵥ u) = 0 := by nlinarith
      linarith
    · have hε_pos : 0 < ε := lt_of_le_of_ne hε_nn (Ne.symm hε0)
      nlinarith
  have hsum := vNormSq_add_orth_proj hP₀h hP₀2 u
  rw [hu_unit] at hsum
  dsimp only [Q₀] at hQ0_small
  linarith

/-- **Davis–Kahan Spectral Projector Perturbation Theorem (`davis_kahan_proj_bound`)**:
    Under the hypotheses of `eigenvalue_gap_exclusion` with `8 * ε < Δ` and `P := spectralProj hH (Δ / 2)`:
    1. `opNormBound (H * P) (2 * ε)`,
    2. `opNormBound (Q₀ * P) (3 * ε / Δ)`,
    3. `opNormBound (Q * P₀) (2 * ε / Δ)`,
    4. `opNormBound (P - P₀) (4 * ε / Δ)`! -/
theorem davis_kahan_proj_bound {d : ℕ}
    {H₀ V : Matrix (Fin d) (Fin d) ℂ} (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian)
    {P₀ : Matrix (Fin d) (Fin d) ℂ} (hP₀h : P₀.IsHermitian) (hP₀2 : P₀ * P₀ = P₀)
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hgap8 : 8 * ε < Δ)
    (hH₀P : P₀ * H₀ = 0)
    (hH₀_gap : ∀ w : Fin d → ℂ, Δ * vNormSq ((1 - P₀) *ᵥ w) ≤
      (star ((1 - P₀) *ᵥ w) ⬝ᵥ (H₀ *ᵥ ((1 - P₀) *ᵥ w))).re)
    (hV_norm : opNormBound V ε) :
    let hH : (H₀ + V).IsHermitian := hH₀.add hV
    let P := spectralProj hH (Δ / 2)
    let Q := 1 - P
    let Q₀ := 1 - P₀
    opNormBound ((H₀ + V) * P) (2 * ε) ∧
    opNormBound (Q₀ * P) (3 * ε / Δ) ∧
    opNormBound (Q * P₀) (2 * ε / Δ) ∧
    opNormBound (P - P₀) (4 * ε / Δ) := by
  intro hH P Q Q₀
  have hε_nn : 0 ≤ ε := hV_norm.1
  have hgap4 : 4 * ε < Δ := by linarith
  have heig := eigenvalue_gap_exclusion hH₀ hV hP₀h hP₀2 hΔ hgap4 hH₀P hH₀_gap hV_norm
  have hPh : P.IsHermitian := spectralProj_isHermitian hH _
  have hP2 : P * P = P := spectralProj_idem hH _
  have hQh : Q.IsHermitian := by rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hPh.eq]
  have hQ2 : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hP2]
  have hQ₀h : Q₀.IsHermitian := by rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hP₀h.eq]
  have hQ₀2 : Q₀ * Q₀ = Q₀ := by simp [Q₀, mul_sub, sub_mul, hP₀2]
  have hH₀P_right : H₀ * P₀ = 0 := by
    have h := congrArg Matrix.conjTranspose hH₀P
    simpa [conjTranspose_mul, hH₀.eq, hP₀h.eq] using h
  have hQ₀H₀ : Q₀ * H₀ = H₀ := by simp [Q₀, sub_mul, hH₀P]
  have hH₀Q₀ : H₀ * Q₀ = H₀ := by simp [Q₀, mul_sub, hH₀P_right]
  -- (1) `opNormBound ((H₀ + V) * P) (2 * ε)`!
  have hHP : opNormBound ((H₀ + V) * P) (2 * ε) := by
    have hfun : (H₀ + V) * P = hermFun hH (fun x => if x < Δ / 2 then x else 0) := by
      have hid := (hermFun_id hH).symm
      calc (H₀ + V) * P = hermFun hH id * hermFun hH (fun x => if x < Δ / 2 then 1 else 0) := by
            rw [← hid]; rfl
        _ = hermFun hH (fun x => id x * (if x < Δ / 2 then 1 else 0)) := hermFun_mul hH _ _
        _ = hermFun hH (fun x => if x < Δ / 2 then x else 0) :=
            hermFun_congr hH fun i => by simp only [id_eq]; split_ifs <;> ring
    rw [hfun]
    refine hermFun_opNormBound hH (by linarith) fun i => ?_
    split_ifs with hlt
    · rcases heig i with h1 | h2
      · exact h1
      · linarith
    · simp; linarith
  -- (2) `opNormBound (Q₀ * P) (3 * ε / Δ)`!
  have hQ₀P : opNormBound (Q₀ * P) (3 * ε / Δ) := by
    refine ⟨by positivity, fun v => ?_⟩
    set w := Q₀ *ᵥ (P *ᵥ v)
    have hQ₀w : Q₀ *ᵥ w = w := by dsimp [w]; rw [mulVec_mulVec, hQ₀2]
    have hH₀w : H₀ *ᵥ w = Q₀ *ᵥ (((H₀ + V) * P) *ᵥ v - V *ᵥ (P *ᵥ v)) := by
      have h1 : Q₀ * (H₀ * P) = Q₀ * ((H₀ + V) * P - V * P) := by
        rw [Matrix.add_mul, add_sub_cancel_right]
      calc H₀ *ᵥ w = (H₀ * Q₀) *ᵥ (P *ᵥ v) := by dsimp [w]; exact mulVec_mulVec (P *ᵥ v) H₀ Q₀
        _ = ((H₀ * Q₀) * P) *ᵥ v := mulVec_mulVec v (H₀ * Q₀) P
        _ = (Q₀ * (H₀ * P)) *ᵥ v := by
              have hHQ : H₀ * Q₀ * P = Q₀ * (H₀ * P) := by
                rw [hH₀Q₀, ← Matrix.mul_assoc Q₀ H₀ P, hQ₀H₀]
              rw [hHQ]
        _ = (Q₀ * ((H₀ + V) * P - V * P)) *ᵥ v := by rw [h1]
        _ = Q₀ *ᵥ (((H₀ + V) * P - V * P) *ᵥ v) := (mulVec_mulVec v Q₀ _).symm
        _ = Q₀ *ᵥ (((H₀ + V) * P) *ᵥ v - V *ᵥ (P *ᵥ v)) := by
              congr 1; rw [Matrix.sub_mulVec]; congr 1
              exact (mulVec_mulVec v V P).symm
    have hre_ge : Δ * vNormSq w ≤ (star w ⬝ᵥ (H₀ *ᵥ w)).re := by
      have hg := hH₀_gap (P *ᵥ v)
      simpa [w, Q₀] using hg
    have hrhs_norm : vNormSq (H₀ *ᵥ w) ≤ (3 * ε) ^ 2 * vNormSq v := by
      rw [hH₀w]
      have hQ1 := (opNormBound_proj hQ₀h hQ₀2).2 (((H₀ + V) * P) *ᵥ v - V *ᵥ (P *ᵥ v))
      have hVP : opNormBound (V * P) ε := by
        simpa [mul_one] using opNormBound_mul hV_norm (opNormBound_proj hPh hP2)
      have hsub := opNormBound_sub hHP hVP
      have h3 : (2 * ε + ε) = 3 * ε := by ring
      rw [h3] at hsub
      have hv := hsub.2 v
      rw [Matrix.sub_mulVec] at hv
      have hVPv : (V * P) *ᵥ v = V *ᵥ (P *ᵥ v) := (mulVec_mulVec v V P).symm
      rw [hVPv] at hv
      nlinarith
    have hcs := re_dot_sq_le_vNormSq_mul w (H₀ *ᵥ w)
    have hnw := vNormSq_nonneg w
    have hnn : 0 ≤ Δ * vNormSq w := mul_nonneg hΔ.le hnw
    have hsq : (Δ * vNormSq w) ^ 2 ≤ vNormSq w * ((3 * ε) ^ 2 * vNormSq v) := by
      calc (Δ * vNormSq w) ^ 2 ≤ ((star w ⬝ᵥ (H₀ *ᵥ w)).re) ^ 2 := by nlinarith
        _ ≤ vNormSq w * vNormSq (H₀ *ᵥ w) := hcs
        _ ≤ vNormSq w * ((3 * ε) ^ 2 * vNormSq v) := mul_le_mul_of_nonneg_left hrhs_norm hnw
    have hw_eq : (Q₀ * P) *ᵥ v = w := (mulVec_mulVec v Q₀ P).symm
    rw [hw_eq]
    by_cases hw0 : vNormSq w = 0
    · rw [hw0]; exact mul_nonneg (sq_nonneg _) (vNormSq_nonneg _)
    · have hw_pos : 0 < vNormSq w := lt_of_le_of_ne hnw (Ne.symm hw0)
      have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hΔ2]
      nlinarith
  -- (3) `opNormBound (Q * P₀) (2 * ε / Δ)`!
  have hQP₀ : opNormBound (Q * P₀) (2 * ε / Δ) := by
    refine ⟨by positivity, fun v => ?_⟩
    set w := Q *ᵥ (P₀ *ᵥ v)
    have hQw : Q *ᵥ w = w := by dsimp [w]; rw [mulVec_mulVec, hQ2]
    -- `Q * (H₀ + V) * Q ≥ (Δ - 2 ε) Q`!
    have hQHQ : Q * (H₀ + V) * Q = hermFun hH (fun x => if x < Δ / 2 then 0 else x) := by
      have hQfun : Q = hermFun hH (fun x => if x < Δ / 2 then 0 else 1) := by
        dsimp [Q, P, spectralProj]
        rw [← hermFun_one hH, hermFun_sub]
        exact hermFun_congr hH fun i => by split_ifs <;> ring
      calc Q * (H₀ + V) * Q
          = hermFun hH (fun x => if x < Δ / 2 then 0 else 1) * hermFun hH id *
              hermFun hH (fun x => if x < Δ / 2 then 0 else 1) := by rw [hQfun, hermFun_id hH]
        _ = hermFun hH (fun x => if x < Δ / 2 then 0 else x) := by
              rw [hermFun_mul, hermFun_mul]
              exact hermFun_congr hH fun i => by simp only [id_eq]; split_ifs <;> ring
    have hre_ge : (Δ - 2 * ε) * vNormSq w ≤ (star w ⬝ᵥ ((H₀ + V) *ᵥ w)).re := by
      have hw_dot : (star w ⬝ᵥ ((H₀ + V) *ᵥ w)).re = (star w ⬝ᵥ ((Q * (H₀ + V) * Q) *ᵥ w)).re := by
        have h1 : star w ⬝ᵥ ((Q * (H₀ + V) * Q) *ᵥ w) = star w ⬝ᵥ ((H₀ + V) *ᵥ w) := by
          calc star w ⬝ᵥ ((Q * (H₀ + V) * Q) *ᵥ w)
              = star w ⬝ᵥ (Q *ᵥ ((H₀ + V) *ᵥ (Q *ᵥ w))) := by rw [← mulVec_mulVec, ← mulVec_mulVec]
            _ = (star w ᵥ* Q) ⬝ᵥ ((H₀ + V) *ᵥ w) := by rw [hQw, dotProduct_mulVec]
            _ = star (Q *ᵥ w) ⬝ᵥ ((H₀ + V) *ᵥ w) := by
                  have hst : star w ᵥ* Q = star (Q *ᵥ w) := by
                    calc star w ᵥ* Q = star w ᵥ* Qᴴ := by rw [hQh.eq]
                      _ = star (Q *ᵥ w) := (star_mulVec Q w).symm
                  rw [hst]
            _ = star w ⬝ᵥ ((H₀ + V) *ᵥ w) := by rw [hQw]
        rw [h1]
      rw [hw_dot, hQHQ]
      -- In eigenbasis, `w = Q *ᵥ w` vanishes on eigenvalues `< Δ / 2`, and on `≥ Δ / 2` we have `λ ≥ Δ - 2 ε`!
      set U := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
      set y := Uᴴ *ᵥ w
      have hny : vNormSq y = vNormSq w :=
        vNormSq_unitary (by simpa [conjTranspose_conjTranspose] using eigUnitary_mul_star hH) w
      have hy0 : ∀ i : Fin d, hH.eigenvalues i < Δ / 2 → y i = 0 := by
        intro i hlt
        have hPy : (diagonal (fun j => (((if hH.eigenvalues j < Δ / 2 then (1 : ℝ) else 0) : ℝ) : ℂ)) *ᵥ y) i = 0 := by
          have hPw : P *ᵥ w = 0 := by
            dsimp [w, Q]; rw [mulVec_mulVec, mul_sub, Matrix.mul_one, hP2, sub_self, zero_mulVec]
          have h1 : Uᴴ *ᵥ (P *ᵥ w) = 0 := by rw [hPw, mulVec_zero]
          have h2 : Uᴴ *ᵥ (P *ᵥ w) =
              diagonal (fun j => (((if hH.eigenvalues j < Δ / 2 then (1 : ℝ) else 0) : ℝ) : ℂ)) *ᵥ y := by
            dsimp [P, spectralProj, hermFun, y]
            rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, eigUnitary_star_mul hH,
                Matrix.one_mul, ← mulVec_mulVec]
          rw [← h2, h1]; rfl
        simp only [mulVec_diagonal, hlt, ↓reduceIte, Complex.ofReal_one, one_mul] at hPy
        exact hPy
      rw [hermFun_rayleigh hH _ w, ← hny]
      unfold vNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      change (Δ - 2 * ε) * Complex.normSq (y i) ≤
        (if hH.eigenvalues i < Δ / 2 then 0 else hH.eigenvalues i) * Complex.normSq (y i)
      by_cases hlt : hH.eigenvalues i < Δ / 2
      · rw [hy0 i hlt]; simp
      · rw [if_neg hlt]
        have hge : Δ - 2 * ε ≤ hH.eigenvalues i := by
          rcases heig i with h1 | h2
          · exfalso; have := (abs_le.mp h1).2; linarith
          · exact h2
        exact mul_le_mul_of_nonneg_right hge (Complex.normSq_nonneg _)
    -- Also `(H₀ + V) *ᵥ w = Q *ᵥ (V *ᵥ (P₀ *ᵥ v))`!
    have hHw : (H₀ + V) *ᵥ w = Q *ᵥ (V *ᵥ (P₀ *ᵥ v)) := by
      have hcommQ : (H₀ + V) * Q = Q * (H₀ + V) := by
        dsimp [Q, P]
        rw [mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, spectralProj_comm hH (Δ / 2)]
      calc (H₀ + V) *ᵥ w = ((H₀ + V) * Q * P₀) *ᵥ v := by dsimp [w]; rw [mulVec_mulVec, mulVec_mulVec]
        _ = (Q * ((H₀ + V) * P₀)) *ᵥ v := by rw [hcommQ, Matrix.mul_assoc]
        _ = (Q * (V * P₀)) *ᵥ v := by rw [Matrix.add_mul, hH₀P_right, zero_add]
        _ = Q *ᵥ (V *ᵥ (P₀ *ᵥ v)) := by rw [← mulVec_mulVec, ← mulVec_mulVec]
    have hrhs_norm : vNormSq ((H₀ + V) *ᵥ w) ≤ ε ^ 2 * vNormSq v := by
      rw [hHw]
      have h1 := (opNormBound_proj hQh hQ2).2 (V *ᵥ (P₀ *ᵥ v))
      have h2 := hV_norm.2 (P₀ *ᵥ v)
      have h3 := (opNormBound_proj hP₀h hP₀2).2 v
      nlinarith
    have hcs := re_dot_sq_le_vNormSq_mul w ((H₀ + V) *ᵥ w)
    have hnw := vNormSq_nonneg w
    have hdiff_pos : Δ / 2 ≤ Δ - 2 * ε := by linarith
    have hnn : 0 ≤ (Δ / 2) * vNormSq w := mul_nonneg (by linarith) hnw
    have hsq : ((Δ / 2) * vNormSq w) ^ 2 ≤ vNormSq w * (ε ^ 2 * vNormSq v) := by
      have h1 : (Δ / 2) * vNormSq w ≤ (star w ⬝ᵥ ((H₀ + V) *ᵥ w)).re := by nlinarith
      calc ((Δ / 2) * vNormSq w) ^ 2 ≤ ((star w ⬝ᵥ ((H₀ + V) *ᵥ w)).re) ^ 2 := by nlinarith
        _ ≤ vNormSq w * vNormSq ((H₀ + V) *ᵥ w) := hcs
        _ ≤ vNormSq w * (ε ^ 2 * vNormSq v) := mul_le_mul_of_nonneg_left hrhs_norm hnw
    have hw_eq : (Q * P₀) *ᵥ v = w := (mulVec_mulVec v Q P₀).symm
    rw [hw_eq]
    by_cases hw0 : vNormSq w = 0
    · rw [hw0]; exact mul_nonneg (sq_nonneg _) (vNormSq_nonneg _)
    · have hw_pos : 0 < vNormSq w := lt_of_le_of_ne hnw (Ne.symm hw0)
      have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hΔ2]
      nlinarith
  -- (4) `P - P₀ = Q₀ * P - P₀ * Q`, orthogonal ranges (`P₀ * Q₀ = 0`), so
  --     `‖(P - P₀) v‖² = ‖Q₀ P v‖² + ‖P₀ Q v‖² ≤ ((3ε/Δ)² + (2ε/Δ)²) ‖v‖² ≤ (4ε/Δ)² ‖v‖²`!
  have hP₀Q : opNormBound (P₀ * Q) (2 * ε / Δ) := by
    have hconj : (Q * P₀)ᴴ = P₀ * Q := by rw [conjTranspose_mul, hP₀h.eq, hQh.eq]
    rw [← hconj]
    exact opNormBound_conjTranspose hQP₀
  have hdiff : opNormBound (P - P₀) (4 * ε / Δ) := by
    refine ⟨by positivity, fun v => ?_⟩
    have hdec : P - P₀ = Q₀ * P - P₀ * Q := by
      simp only [Q₀, Q, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hdec, Matrix.sub_mulVec]
    -- `Q₀ P v` and `- P₀ Q v` are orthogonal!
    have horth : star ((Q₀ * P) *ᵥ v) ⬝ᵥ (-((P₀ * Q) *ᵥ v)) = 0 := by
      have hQ₀P₀ : Q₀ * P₀ = 0 := by simp [Q₀, sub_mul, hP₀2]
      calc star ((Q₀ * P) *ᵥ v) ⬝ᵥ (-((P₀ * Q) *ᵥ v))
          = -(star (Q₀ *ᵥ (P *ᵥ v)) ⬝ᵥ (P₀ *ᵥ (Q *ᵥ v))) := by
              rw [mulVec_mulVec, mulVec_mulVec, dotProduct_neg]
        _ = -((star (P *ᵥ v) ᵥ* Q₀ᴴ) ⬝ᵥ (P₀ *ᵥ (Q *ᵥ v))) := by rw [star_mulVec]
        _ = -(star (P *ᵥ v) ⬝ᵥ ((Q₀ * P₀) *ᵥ (Q *ᵥ v))) := by
              rw [hQ₀h.eq, ← dotProduct_mulVec, mulVec_mulVec]
        _ = 0 := by rw [hQ₀P₀, zero_mulVec, dotProduct_zero, neg_zero]
    have horth2 : star (-((P₀ * Q) *ᵥ v)) ⬝ᵥ ((Q₀ * P) *ᵥ v) = 0 := by
      have hconj : star (star ((Q₀ * P) *ᵥ v) ⬝ᵥ (-((P₀ * Q) *ᵥ v))) =
          star (-((P₀ * Q) *ᵥ v)) ⬝ᵥ ((Q₀ * P) *ᵥ v) := by
        simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [← hconj, horth, star_zero]
    have hpyth : vNormSq ((Q₀ * P) *ᵥ v - (P₀ * Q) *ᵥ v) =
        vNormSq ((Q₀ * P) *ᵥ v) + vNormSq ((P₀ * Q) *ᵥ v) := by
      rw [sub_eq_add_neg, vNormSq_eq_re_dot, star_add, add_dotProduct, dotProduct_add,
          dotProduct_add, horth, horth2]
      simp only [add_zero, zero_add, Complex.add_re, ← vNormSq_eq_re_dot]
      congr 1
      unfold vNormSq; refine Finset.sum_congr rfl fun j _ => by simp
    rw [hpyth]
    have h1 := hQ₀P.2 v
    have h2 := hP₀Q.2 v
    have h3 : (3 * ε / Δ) ^ 2 + (2 * ε / Δ) ^ 2 ≤ (4 * ε / Δ) ^ 2 := by
      have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
      rw [div_pow, div_pow, div_pow, ← add_div, div_le_div_iff_of_pos_right hΔ2]
      nlinarith
    have hnv := vNormSq_nonneg v
    nlinarith
  exact ⟨hHP, hQ₀P, hQP₀, hdiff⟩

/-! ### 4. Exact Closed-Form Kato–BDL Schrieffer–Wolff Unitary (`katoSWUnitary`) -/

/-- **Kato–BDL Direct-Rotation Unitary (`BDL` Eq. 2.4)**:
    Given ANY two Hermitian projectors `P₀, P` with `opNormBound (P - P₀) δ` (`δ < 1`):
    Let `A = 1 - (P₀ - P)^2` (Hermitian, commuting with `P₀` and `P`, all eigenvalues `≥ 1 - δ² > 0`),
    `A_inv_sqrt = hermFun hA (fun x => (Real.sqrt x)⁻¹)`, and `M = P₀ * P + (1 - P₀) * (1 - P)`.
    Then `U := A_inv_sqrt * M` satisfies **UNCONDITIONALLY**:
    1. `Uᴴ * U = 1` and `U * Uᴴ = 1` (exact unitarity!),
    2. `U * P = P₀ * U` (hence `U * P * Uᴴ = P₀`!),
    3. `opNormBound (U - 1) ((1 / Real.sqrt (1 - δ ^ 2) + 1) * δ)`! -/
theorem kato_direct_rotation_unitary {d : ℕ}
    {P₀ P : Matrix (Fin d) (Fin d) ℂ}
    (hP₀h : P₀.IsHermitian) (hP₀2 : P₀ * P₀ = P₀)
    (hPh : P.IsHermitian) (hP2 : P * P = P)
    {δ : ℝ} (hδ_lt : δ < 1) (hdiff : opNormBound (P - P₀) δ) :
    ∃ U : Matrix (Fin d) (Fin d) ℂ,
      Uᴴ * U = 1 ∧
      U * Uᴴ = 1 ∧
      U * P = P₀ * U ∧
      opNormBound (U - 1) ((1 / Real.sqrt (1 - δ ^ 2) + 1) * δ) := by
  set Q₀ : Matrix (Fin d) (Fin d) ℂ := 1 - P₀
  set Q : Matrix (Fin d) (Fin d) ℂ := 1 - P
  set D : Matrix (Fin d) (Fin d) ℂ := P₀ - P
  set A : Matrix (Fin d) (Fin d) ℂ := 1 - D * D
  set M : Matrix (Fin d) (Fin d) ℂ := P₀ * P + Q₀ * Q
  have hQ₀h : Q₀.IsHermitian := by rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hP₀h.eq]
  have hQh : Q.IsHermitian := by rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hPh.eq]
  have hDh : D.IsHermitian := by rw [IsHermitian, conjTranspose_sub, hP₀h.eq, hPh.eq]
  have hAh : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hDh.eq]
  have hD_norm : opNormBound D δ := by
    have hDneg : D = -(P - P₀) := by dsimp [D]; abel
    refine ⟨hdiff.1, fun v => ?_⟩
    rw [hDneg]
    have h1 : (-(P - P₀)) *ᵥ v = -((P - P₀) *ᵥ v) := Matrix.neg_mulVec v (P - P₀)
    rw [h1]
    have h2 : vNormSq (-((P - P₀) *ᵥ v)) = vNormSq ((P - P₀) *ᵥ v) := by
      unfold vNormSq; refine Finset.sum_congr rfl fun j _ => by simp
    rw [h2]; exact hdiff.2 v
  -- Exact algebraic identities: `M * Mᴴ = A`, `Mᴴ * M = A`, `P₀ * A = A * P₀`, `P * A = A * P`!
  have hMMh : M * Mᴴ = A := by
    have hMh : Mᴴ = P * P₀ + Q * Q₀ := by
      dsimp [M]; rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hP₀h.eq, hPh.eq, hQ₀h.eq, hQh.eq]
    rw [hMh]
    have hP₀Q₀ : P₀ * Q₀ = 0 := by simp [Q₀, mul_sub, hP₀2]
    have hQ₀P₀ : Q₀ * P₀ = 0 := by simp [Q₀, sub_mul, hP₀2]
    have hPQ : P * Q = 0 := by simp [Q, mul_sub, hP2]
    have hQP : Q * P = 0 := by simp [Q, sub_mul, hP2]
    dsimp [M, A, D]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    have h1 : P₀ * (P * (P * P₀)) = P₀ * (P * P₀) := by rw [← Matrix.mul_assoc P P, hP2]
    have h2 : P₀ * (P * (Q * Q₀)) = 0 := by rw [← Matrix.mul_assoc P Q, hPQ, Matrix.zero_mul, Matrix.mul_zero]
    have h3 : Q₀ * (Q * (P * P₀)) = 0 := by rw [← Matrix.mul_assoc Q P, hQP, Matrix.zero_mul, Matrix.mul_zero]
    have h4 : Q₀ * (Q * (Q * Q₀)) = Q₀ * (Q * Q₀) := by
      have hQ2 : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hP2]
      rw [← Matrix.mul_assoc Q Q, hQ2]
    rw [h1, h2, h3, h4, add_zero, zero_add]
    simp only [Q₀, Q, mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, hP₀2, hP2, Matrix.mul_assoc]
    abel
  have hMhM : Mᴴ * M = A := by
    have hMh : Mᴴ = P * P₀ + Q * Q₀ := by
      dsimp [M]; rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hP₀h.eq, hPh.eq, hQ₀h.eq, hQh.eq]
    rw [hMh]
    have hP₀Q₀ : P₀ * Q₀ = 0 := by simp [Q₀, mul_sub, hP₀2]
    have hQ₀P₀ : Q₀ * P₀ = 0 := by simp [Q₀, sub_mul, hP₀2]
    have hQ₀2 : Q₀ * Q₀ = Q₀ := by simp [Q₀, mul_sub, sub_mul, hP₀2]
    dsimp [M, A, D]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    have h1 : P * (P₀ * (P₀ * P)) = P * (P₀ * P) := by rw [← Matrix.mul_assoc P₀ P₀, hP₀2]
    have h2 : P * (P₀ * (Q₀ * Q)) = 0 := by rw [← Matrix.mul_assoc P₀ Q₀, hP₀Q₀, Matrix.zero_mul, Matrix.mul_zero]
    have h3 : Q * (Q₀ * (P₀ * P)) = 0 := by rw [← Matrix.mul_assoc Q₀ P₀, hQ₀P₀, Matrix.zero_mul, Matrix.mul_zero]
    have h4 : Q * (Q₀ * (Q₀ * Q)) = Q * (Q₀ * Q) := by rw [← Matrix.mul_assoc Q₀ Q₀, hQ₀2]
    rw [h1, h2, h3, h4, add_zero, zero_add]
    simp only [Q₀, Q, mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, hP₀2, hP2, Matrix.mul_assoc]
    abel
  have hP₀A : P₀ * A = A * P₀ := by
    have hP₀_sq : P₀ * (P₀ * P) = P₀ * P := by rw [← Matrix.mul_assoc, hP₀2]
    have hP_sq : P * (P * P₀) = P * P₀ := by rw [← Matrix.mul_assoc, hP2]
    dsimp [A, D]
    simp only [mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, hP₀2, hP2, Matrix.mul_assoc, hP₀_sq, hP_sq]
    abel
  have hPA : P * A = A * P := by
    have hP₀_sq : P₀ * (P₀ * P) = P₀ * P := by rw [← Matrix.mul_assoc, hP₀2]
    have hP_sq : P * (P * P₀) = P * P₀ := by rw [← Matrix.mul_assoc, hP2]
    dsimp [A, D]
    simp only [mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, hP₀2, hP2, Matrix.mul_assoc, hP₀_sq, hP_sq]
    abel
  have hMA : M * A = A * M := by
    have hQ₀A : Q₀ * A = A * Q₀ := by simp [Q₀, sub_mul, mul_sub, hP₀A]
    have hQA : Q * A = A * Q := by simp [Q, sub_mul, mul_sub, hPA]
    dsimp [M]
    calc (P₀ * P + Q₀ * Q) * A
        = P₀ * (P * A) + Q₀ * (Q * A) := by rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (P₀ * A) * P + (Q₀ * A) * Q := by rw [hPA, hQA, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = A * (P₀ * P + Q₀ * Q) := by rw [hP₀A, hQ₀A, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
  -- Eigenvalues of `A` lie in `[1 - δ², 1]` (`> 0`)!
  have hAeig : ∀ i : Fin d, 1 - δ ^ 2 ≤ hAh.eigenvalues i ∧ hAh.eigenvalues i ≤ 1 := by
    intro i
    set u : Fin d → ℂ := ⇑(hAh.eigenvectorBasis i)
    have hu_unit : vNormSq u = 1 := vNormSq_eigenvectorBasis hAh i
    have heq : hAh.eigenvalues i = (star u ⬝ᵥ (A *ᵥ u)).re := by
      have h := hAh.eigenvalues_eq i
      simpa [u] using h
    have hDu : (star u ⬝ᵥ ((D * D) *ᵥ u)).re = vNormSq (D *ᵥ u) := by
      have h1 : star u ⬝ᵥ ((D * D) *ᵥ u) = star (D *ᵥ u) ⬝ᵥ (D *ᵥ u) := by
        calc star u ⬝ᵥ ((D * D) *ᵥ u)
            = star u ⬝ᵥ (D *ᵥ (D *ᵥ u)) := by rw [← mulVec_mulVec]
          _ = (star u ᵥ* D) ⬝ᵥ (D *ᵥ u) := dotProduct_mulVec _ _ _
          _ = star (D *ᵥ u) ⬝ᵥ (D *ᵥ u) := by rw [star_mulVec, hDh.eq]
      rw [h1, ← vNormSq_eq_re_dot]
    have hAu : (star u ⬝ᵥ (A *ᵥ u)).re = 1 - vNormSq (D *ᵥ u) := by
      dsimp [A]
      rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, ← vNormSq_eq_re_dot, hu_unit, hDu]
    rw [heq, hAu]
    have hD1 := hD_norm.2 u
    rw [hu_unit, mul_one] at hD1
    exact ⟨by linarith, by linarith [vNormSq_nonneg (D *ᵥ u)]⟩
  have h1mδ2_pos : 0 < 1 - δ ^ 2 := by nlinarith [hdiff.1]
  -- Define `A_inv_sqrt = A^{-1/2}` and `A_sqrt = A^{1/2}` via `hermFun`!
  set A_inv_sqrt := hermFun hAh (fun x => (Real.sqrt x)⁻¹)
  set A_sqrt := hermFun hAh Real.sqrt
  have hAis_herm : A_inv_sqrt.IsHermitian := hermFun_isHermitian hAh _
  have hAis_sq_A : A_inv_sqrt * A_inv_sqrt * A = 1 := by
    rw [← hermFun_id hAh, hermFun_mul, hermFun_mul, ← hermFun_one hAh]
    refine hermFun_congr hAh fun i => ?_
    have hpos : 0 < hAh.eigenvalues i := lt_of_lt_of_le h1mδ2_pos (hAeig i).1
    have hsne : Real.sqrt (hAh.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [id_eq]
    field_simp [hsne]
    exact (Real.sq_sqrt hpos.le).symm
  have hAis_A_Ais : A_inv_sqrt * A * A_inv_sqrt = 1 := by
    have hcommA : A * A_inv_sqrt = A_inv_sqrt * A := by
      rw [← hermFun_id hAh, hermFun_mul, hermFun_mul]
      exact hermFun_congr hAh fun i => by ring
    rw [Matrix.mul_assoc, hcommA, ← Matrix.mul_assoc, hAis_sq_A]
  have hAis_As : A_inv_sqrt * A = A_sqrt := by
    rw [← hermFun_id hAh, hermFun_mul]
    refine hermFun_congr hAh fun i => ?_
    have hpos : 0 < hAh.eigenvalues i := lt_of_lt_of_le h1mδ2_pos (hAeig i).1
    have hsne : Real.sqrt (hAh.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [id_eq]
    field_simp [hsne]
    exact (Real.sq_sqrt hpos.le).symm
  have hAis_comm_P₀ : P₀ * A_inv_sqrt = A_inv_sqrt * P₀ := hermFun_comm hAh hP₀A _
  have hAis_comm_M : M * A_inv_sqrt = A_inv_sqrt * M := hermFun_comm hAh hMA _
  have hAis_comm_Mh : Mᴴ * A_inv_sqrt = A_inv_sqrt * Mᴴ := by
    have h1 := congrArg Matrix.conjTranspose hAis_comm_M
    simpa [conjTranspose_mul, hAis_herm.eq] using h1.symm
  -- Define `U = A^{-1/2} * M`!
  refine ⟨A_inv_sqrt * M, ?_, ?_, ?_, ?_⟩
  · -- `Uᴴ * U = 1`
    rw [conjTranspose_mul, hAis_herm.eq]
    calc Mᴴ * A_inv_sqrt * (A_inv_sqrt * M)
        = A_inv_sqrt * Mᴴ * (M * A_inv_sqrt) := by rw [hAis_comm_Mh, hAis_comm_M]
      _ = A_inv_sqrt * (Mᴴ * M) * A_inv_sqrt := by simp only [Matrix.mul_assoc]
      _ = A_inv_sqrt * A * A_inv_sqrt := by rw [hMhM]
      _ = 1 := hAis_A_Ais
  · -- `U * Uᴴ = 1`
    rw [conjTranspose_mul, hAis_herm.eq]
    calc A_inv_sqrt * M * (Mᴴ * A_inv_sqrt)
        = A_inv_sqrt * (M * Mᴴ) * A_inv_sqrt := by simp only [Matrix.mul_assoc]
      _ = A_inv_sqrt * A * A_inv_sqrt := by rw [hMMh]
      _ = 1 := hAis_A_Ais
  · -- `U * P = P₀ * U`
    have hMP : M * P = P₀ * M := by
      have hQP : Q * P = 0 := by simp [Q, sub_mul, hP2]
      have hP₀Q₀ : P₀ * Q₀ = 0 := by simp [Q₀, mul_sub, hP₀2]
      dsimp [M]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hP2, Matrix.mul_assoc, hQP,
          Matrix.mul_zero, add_zero, ← Matrix.mul_assoc, hP₀2, ← Matrix.mul_assoc, hP₀Q₀,
          Matrix.zero_mul, add_zero]
    rw [Matrix.mul_assoc, hMP, ← Matrix.mul_assoc, ← hAis_comm_P₀, Matrix.mul_assoc]
  · -- `opNormBound (U - 1) ((1 / √(1 - δ²) + 1) * δ)`!
    -- `U - 1 = A^{-1/2} (M - A) + (A^{1/2} - 1)`!
    have hUdec : A_inv_sqrt * M - 1 = A_inv_sqrt * (M - A) + (A_sqrt - 1) := by
      rw [mul_sub, hAis_As]; abel
    rw [hUdec]
    -- `M - A = P₀ P Q₀ + Q₀ Q P₀ = (P₀ - Q₀) * (P - P₀) * ...` — check `M - A` norm `≤ δ`!
    -- Even simpler: `M - A = Q₀ * (P₀ - P) * P₀ + P₀ * (P - P₀) * Q₀` -> orthogonal ranges, norm `≤ δ`!
    have hMA_diff : M - A = P₀ * (P - P₀) * Q₀ + Q₀ * (P₀ - P) * P₀ := by
      dsimp [M, A, D, Q₀, Q]
      simp only [mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, hP₀2, hP2, Matrix.mul_assoc]
      abel
    have hMA_norm : opNormBound (M - A) δ := by
      refine ⟨hdiff.1, fun v => ?_⟩
      rw [hMA_diff, Matrix.add_mulVec]
      -- Orthogonal ranges (`P₀ * Q₀ = 0`):
      have hP₀Q₀ : P₀ * Q₀ = 0 := by simp [Q₀, mul_sub, hP₀2]
      have horth : star ((P₀ * (P - P₀) * Q₀) *ᵥ v) ⬝ᵥ ((Q₀ * (P₀ - P) * P₀) *ᵥ v) = 0 := by
        calc star ((P₀ * (P - P₀) * Q₀) *ᵥ v) ⬝ᵥ ((Q₀ * (P₀ - P) * P₀) *ᵥ v)
            = star (P₀ *ᵥ (((P - P₀) * Q₀) *ᵥ v)) ⬝ᵥ (Q₀ *ᵥ (((P₀ - P) * P₀) *ᵥ v)) := by
                simp only [Matrix.mul_assoc, ← mulVec_mulVec]
          _ = (star (((P - P₀) * Q₀) *ᵥ v) ᵥ* P₀ᴴ) ⬝ᵥ (Q₀ *ᵥ (((P₀ - P) * P₀) *ᵥ v)) := by
                rw [star_mulVec]
          _ = star (((P - P₀) * Q₀) *ᵥ v) ⬝ᵥ ((P₀ * Q₀) *ᵥ (((P₀ - P) * P₀) *ᵥ v)) := by
                rw [hP₀h.eq, ← dotProduct_mulVec, mulVec_mulVec]
          _ = 0 := by rw [hP₀Q₀, zero_mulVec, dotProduct_zero]
      have horth2 : star ((Q₀ * (P₀ - P) * P₀) *ᵥ v) ⬝ᵥ ((P₀ * (P - P₀) * Q₀) *ᵥ v) = 0 := by
        have hconj : star (star ((P₀ * (P - P₀) * Q₀) *ᵥ v) ⬝ᵥ ((Q₀ * (P₀ - P) * P₀) *ᵥ v)) =
            star ((Q₀ * (P₀ - P) * P₀) *ᵥ v) ⬝ᵥ ((P₀ * (P - P₀) * Q₀) *ᵥ v) := by
          simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [← hconj, horth, star_zero]
      have hpyth : vNormSq ((P₀ * (P - P₀) * Q₀) *ᵥ v + (Q₀ * (P₀ - P) * P₀) *ᵥ v) =
          vNormSq ((P₀ * (P - P₀) * Q₀) *ᵥ v) + vNormSq ((Q₀ * (P₀ - P) * P₀) *ᵥ v) := by
        rw [vNormSq_eq_re_dot, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
            horth, horth2]
        simp only [add_zero, zero_add, Complex.add_re, ← vNormSq_eq_re_dot]
      rw [hpyth]
      have hQ₀2 : Q₀ * Q₀ = Q₀ := by simp [Q₀, mul_sub, sub_mul, hP₀2]
      have h1 : vNormSq ((P₀ * (P - P₀) * Q₀) *ᵥ v) ≤ δ ^ 2 * vNormSq (Q₀ *ᵥ v) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        have ha := (opNormBound_proj hP₀h hP₀2).2 ((P - P₀) *ᵥ (Q₀ *ᵥ v))
        have hb := hdiff.2 (Q₀ *ᵥ v)
        nlinarith
      have h2 : vNormSq ((Q₀ * (P₀ - P) * P₀) *ᵥ v) ≤ δ ^ 2 * vNormSq (P₀ *ᵥ v) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        have ha := (opNormBound_proj hQ₀h hQ₀2).2 ((P₀ - P) *ᵥ (P₀ *ᵥ v))
        have hb := hD_norm.2 (P₀ *ᵥ v)
        nlinarith
      have hsum := vNormSq_add_orth_proj hP₀h hP₀2 v
      dsimp only [Q₀] at h1 h2 ⊢
      nlinarith
    -- `opNormBound A_inv_sqrt (1 / √(1 - δ²))`
    have hAis_norm : opNormBound A_inv_sqrt (1 / Real.sqrt (1 - δ ^ 2)) := by
      refine hermFun_opNormBound hAh (by positivity) fun i => ?_
      have hpos : 0 < hAh.eigenvalues i := lt_of_lt_of_le h1mδ2_pos (hAeig i).1
      rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpos)), one_div]
      exact inv_anti₀ (Real.sqrt_pos.mpr h1mδ2_pos) (Real.sqrt_le_sqrt (hAeig i).1)
    -- `opNormBound (A_sqrt - 1) δ` (in fact `≤ δ² ≤ δ` since `|√x - 1| = (1 - x)/(√x + 1) ≤ 1 - x ≤ δ² ≤ δ`!)
    have hAs_norm : opNormBound (A_sqrt - 1) δ := by
      have hfun : A_sqrt - 1 = hermFun hAh (fun x => Real.sqrt x - 1) := by
        dsimp [A_sqrt]; rw [← hermFun_one hAh, hermFun_sub]
      rw [hfun]
      refine hermFun_opNormBound hAh hdiff.1 fun i => ?_
      have hlo := (hAeig i).1
      have hhi := (hAeig i).2
      have hpos : 0 ≤ hAh.eigenvalues i := le_trans h1mδ2_pos.le hlo
      have hsq1 : Real.sqrt (hAh.eigenvalues i) ≤ 1 := by
        calc Real.sqrt (hAh.eigenvalues i) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hhi
          _ = 1 := Real.sqrt_one
      have habs : |Real.sqrt (hAh.eigenvalues i) - 1| = 1 - Real.sqrt (hAh.eigenvalues i) := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [habs]
      have hprod : (1 - Real.sqrt (hAh.eigenvalues i)) * (1 + Real.sqrt (hAh.eigenvalues i)) =
          1 - hAh.eigenvalues i := by
        have := Real.mul_self_sqrt hpos
        nlinarith
      have hge1 : 1 ≤ 1 + Real.sqrt (hAh.eigenvalues i) := by linarith [Real.sqrt_nonneg (hAh.eigenvalues i)]
      have hle_d2 : 1 - Real.sqrt (hAh.eigenvalues i) ≤ δ ^ 2 := by nlinarith
      have hd2_le : δ ^ 2 ≤ δ := by nlinarith [hdiff.1]
      linarith
    have hprod_norm := opNormBound_mul hAis_norm hMA_norm
    have hsum_norm := opNormBound_add hprod_norm hAs_norm
    have heq : 1 / Real.sqrt (1 - δ ^ 2) * δ + δ = (1 / Real.sqrt (1 - δ ^ 2) + 1) * δ := by ring
    rwa [heq] at hsum_norm

/-! ### 5. Unconditional Kato–BDL 1st-Order & 2nd-Order Perturbation Theorems (`lem:1st`, `lem:2nd`) -/

/-- **Unconditional Exact Kato–BDL 1st-Order Perturbation Theorem (Piddock–Montanaro `lem:1st`)**:
    Let `H = H_0 + V` (Hermitian) with ground projector `P_0` (`P_0 * H_0 = 0`, `Q_0 H_0 Q_0 ≥ Δ Q_0`),
    `opNormBound V ε`, and `8 * ε < Δ`.
    Then there exists an **EXACT unitary `U`** (`Uᴴ * U = 1`, `U * Uᴴ = 1`) such that:
    1. **Exact block-diagonality**: `P_0 * (U * (H_0 + V) * Uᴴ) * (1 - P_0) = 0`,
    2. **Excited-sector gap**: `∀ w, P_0 *ᵥ w = 0 → (Δ - 2 * ε) * vNormSq w ≤ Re ⟨w, U (H_0 + V) Uᴴ w⟩`,
    3. **1st-order effective Hamiltonian bound**:
       `opNormBound (P_0 * (U * (H_0 + V) * Uᴴ) * P_0 - P_0 * V * P_0) (36 * ε ^ 2 / Δ)`! -/
theorem bdl_first_order_exact {d : ℕ}
    {H₀ V : Matrix (Fin d) (Fin d) ℂ} (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian)
    {P₀ : Matrix (Fin d) (Fin d) ℂ} (hP₀h : P₀.IsHermitian) (hP₀2 : P₀ * P₀ = P₀)
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hgap8 : 8 * ε < Δ)
    (hH₀P : P₀ * H₀ = 0)
    (hH₀_gap : ∀ w : Fin d → ℂ, Δ * vNormSq ((1 - P₀) *ᵥ w) ≤
      (star ((1 - P₀) *ᵥ w) ⬝ᵥ (H₀ *ᵥ ((1 - P₀) *ᵥ w))).re)
    (hV_norm : opNormBound V ε) :
    ∃ U : Matrix (Fin d) (Fin d) ℂ,
      Uᴴ * U = 1 ∧
      U * Uᴴ = 1 ∧
      P₀ * (U * (H₀ + V) * Uᴴ) * (1 - P₀) = 0 ∧
      (∀ w : Fin d → ℂ, P₀ *ᵥ w = 0 →
        (Δ - 2 * ε) * vNormSq w ≤ (star w ⬝ᵥ ((U * (H₀ + V) * Uᴴ) *ᵥ w)).re) ∧
      opNormBound (P₀ * (U * (H₀ + V) * Uᴴ) * P₀ - P₀ * V * P₀) (36 * ε ^ 2 / Δ) := by
  have hε_nn : 0 ≤ ε := hV_norm.1
  set hH : (H₀ + V).IsHermitian := hH₀.add hV
  set P := spectralProj hH (Δ / 2)
  set Q := 1 - P
  set Q₀ := 1 - P₀
  have hPh : P.IsHermitian := spectralProj_isHermitian hH _
  have hP2 : P * P = P := spectralProj_idem hH _
  obtain ⟨hHP, hQ₀P, hQP₀, hdiff⟩ := davis_kahan_proj_bound hH₀ hV hP₀h hP₀2 hΔ hgap8 hH₀P hH₀_gap hV_norm
  have hδ_lt : 4 * ε / Δ < 1 := by rw [div_lt_one hΔ]; linarith
  obtain ⟨U, hU1, hU2, hUP, hU_close⟩ := kato_direct_rotation_unitary hP₀h hP₀2 hPh hP2 hδ_lt hdiff
  have hUh : Uᴴ * P₀ = P * Uᴴ := by
    have h1 := congrArg Matrix.conjTranspose hUP
    simpa [conjTranspose_mul, hP₀h.eq, hPh.eq] using h1.symm
  have hUPUh : U * P * Uᴴ = P₀ := by rw [hUP, Matrix.mul_assoc, hU2, Matrix.mul_one]
  have hUQUh : U * Q * Uᴴ = Q₀ := by
    dsimp [Q, Q₀]; rw [mul_sub, Matrix.mul_one, sub_mul, hU2, hUPUh]
  have hH₀P_right : H₀ * P₀ = 0 := by
    have h := congrArg Matrix.conjTranspose hH₀P
    simpa [conjTranspose_mul, hH₀.eq, hP₀h.eq] using h
  refine ⟨U, hU1, hU2, ?_, ?_, ?_⟩
  · -- Block-diagonality: `P₀ (U H Uᴴ) Q₀ = U (P H Q) Uᴴ = 0`!
    calc P₀ * (U * (H₀ + V) * Uᴴ) * Q₀
        = (U * P * Uᴴ) * (U * (H₀ + V) * Uᴴ) * (U * Q * Uᴴ) := by rw [hUPUh, hUQUh]
      _ = U * (P * (H₀ + V) * Q) * Uᴴ := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul,
                ← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
      _ = 0 := by rw [spectralProj_block_diag hH, Matrix.mul_zero, Matrix.zero_mul]
  · -- Excited-sector lower bound: if `P₀ w = 0`, then `u = Uᴴ w` satisfies `P u = 0`, so `⟨u, H u⟩ ≥ (Δ - 2ε) ‖u‖²`!
    intro w hP₀w
    set u := Uᴴ *ᵥ w
    have hPu : P *ᵥ u = 0 := by
      dsimp [u]; rw [mulVec_mulVec, ← hUh, ← mulVec_mulVec, hP₀w, mulVec_zero]
    have hnu : vNormSq u = vNormSq w :=
      vNormSq_unitary (by simpa [conjTranspose_conjTranspose] using hU2) w
    have hray : (star w ⬝ᵥ ((U * (H₀ + V) * Uᴴ) *ᵥ w)).re = (star u ⬝ᵥ ((H₀ + V) *ᵥ u)).re := by
      have h1 : star w ⬝ᵥ ((U * (H₀ + V) * Uᴴ) *ᵥ w) = star u ⬝ᵥ ((H₀ + V) *ᵥ u) := by
        dsimp [u]
        calc star w ⬝ᵥ ((U * (H₀ + V) * Uᴴ) *ᵥ w)
            = star w ⬝ᵥ (U *ᵥ ((H₀ + V) *ᵥ (Uᴴ *ᵥ w))) := by rw [← mulVec_mulVec, ← mulVec_mulVec]
          _ = (star w ᵥ* U) ⬝ᵥ ((H₀ + V) *ᵥ (Uᴴ *ᵥ w)) := dotProduct_mulVec _ _ _
          _ = star (Uᴴ *ᵥ w) ⬝ᵥ ((H₀ + V) *ᵥ (Uᴴ *ᵥ w)) := by rw [star_mulVec, conjTranspose_conjTranspose]
      rw [h1]
    rw [hray, ← hnu]
    -- Use spectral decomposition of `H = H₀ + V` on `u` (`P u = 0` ⇒ all amplitudes on `λ < Δ/2` are 0)!
    have heig := eigenvalue_gap_exclusion hH₀ hV hP₀h hP₀2 hΔ (by linarith) hH₀P hH₀_gap hV_norm
    set E_U := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    set y := E_Uᴴ *ᵥ u
    have hny : vNormSq y = vNormSq u :=
      vNormSq_unitary (by simpa [conjTranspose_conjTranspose] using eigUnitary_mul_star hH) u
    have hy0 : ∀ i : Fin d, hH.eigenvalues i < Δ / 2 → y i = 0 := by
      intro i hlt
      have h1 : E_Uᴴ *ᵥ (P *ᵥ u) = 0 := by rw [hPu, mulVec_zero]
      have h2 : E_Uᴴ *ᵥ (P *ᵥ u) =
          diagonal (fun j => (((if hH.eigenvalues j < Δ / 2 then (1 : ℝ) else 0) : ℝ) : ℂ)) *ᵥ y := by
        dsimp [P, spectralProj, hermFun, y]
        rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, eigUnitary_star_mul hH,
            Matrix.one_mul, ← mulVec_mulVec]
      have h3 := congrFun (h2.symm.trans h1) i
      simpa [mulVec_diagonal, hlt] using h3
    rw [← hermFun_id hH, hermFun_rayleigh hH id u, ← hny]
    unfold vNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change (Δ - 2 * ε) * Complex.normSq (y i) ≤ hH.eigenvalues i * Complex.normSq (y i)
    by_cases hlt : hH.eigenvalues i < Δ / 2
    · rw [hy0 i hlt]; simp
    · have hge : Δ - 2 * ε ≤ hH.eigenvalues i := by
        rcases heig i with h1 | h2
        · exfalso; have := (abs_le.mp h1).2; linarith
        · exact h2
      exact mul_le_mul_of_nonneg_right hge (Complex.normSq_nonneg _)
  · -- **1st-order effective Hamiltonian bound** (`≤ 36 ε² / Δ`)!
    -- Identity: `P₀ U H Uᴴ P₀ - P₀ V P₀ = P₀ (U - 1) (H P) Uᴴ P₀ + P₀ V (Uᴴ - 1) P₀`!
    -- Wait: check!
    -- `P₀ U H Uᴴ P₀ = P₀ U (H P) Uᴴ P₀` (since `Uᴴ P₀ = P Uᴴ` and `P H P = H P`!)
    -- `= P₀ (U - 1) (H P) Uᴴ P₀ + P₀ (H P) Uᴴ P₀`
    -- And `P₀ (H P) Uᴴ P₀ = P₀ (H₀ + V) P Uᴴ P₀ = P₀ V (P Uᴴ) P₀ = P₀ V Uᴴ P₀ = P₀ V (Uᴴ - 1) P₀ + P₀ V P₀`!!
    -- OH!! THAT IS A 2-TERM EXACT IDENTITY!!
    have hident : P₀ * (U * (H₀ + V) * Uᴴ) * P₀ - P₀ * V * P₀ =
        P₀ * (U - 1) * ((H₀ + V) * P) * Uᴴ * P₀ + P₀ * V * (Uᴴ - 1) * P₀ := by
      have h1 : P₀ * (U * (H₀ + V) * Uᴴ) * P₀ = P₀ * U * ((H₀ + V) * P) * Uᴴ * P₀ := by
        calc P₀ * (U * (H₀ + V) * Uᴴ) * P₀
            = P₀ * U * (H₀ + V) * (Uᴴ * P₀) := by simp only [Matrix.mul_assoc]
          _ = P₀ * U * (H₀ + V) * (P * Uᴴ) := by rw [hUh]
          _ = P₀ * U * (H₀ + V) * (P * P * Uᴴ) := by rw [hP2]
          _ = P₀ * U * ((H₀ + V) * P) * (P * Uᴴ) := by simp only [Matrix.mul_assoc]
          _ = P₀ * U * ((H₀ + V) * P) * (Uᴴ * P₀) := by rw [← hUh]
          _ = P₀ * U * ((H₀ + V) * P) * Uᴴ * P₀ := by simp only [Matrix.mul_assoc]
      have h2 : P₀ * ((H₀ + V) * P) * Uᴴ * P₀ = P₀ * V * Uᴴ * P₀ := by
        calc P₀ * ((H₀ + V) * P) * Uᴴ * P₀
            = (P₀ * H₀ + P₀ * V) * (P * Uᴴ) * P₀ := by
                rw [← Matrix.mul_assoc P₀, Matrix.mul_add]; simp only [Matrix.mul_assoc]
          _ = P₀ * V * (Uᴴ * P₀) * P₀ := by rw [hH₀P, zero_add, ← hUh]
          _ = P₀ * V * Uᴴ * (P₀ * P₀) := by simp only [Matrix.mul_assoc]
          _ = P₀ * V * Uᴴ * P₀ := by rw [hP₀2]
      rw [h1]
      have h3 : P₀ * U * ((H₀ + V) * P) * Uᴴ * P₀ =
          P₀ * (U - 1) * ((H₀ + V) * P) * Uᴴ * P₀ + P₀ * ((H₀ + V) * P) * Uᴴ * P₀ := by
        simp only [mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
      rw [h3, h2]
      simp only [mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
    rw [hident]
    -- Bound `‖U - 1‖ ≤ 12 ε / Δ` (since `δ = 4 ε / Δ < 1/2`, `1 - δ² ≥ 3/4 ≥ 1/4`, `√(1-δ²) ≥ 1/2`, `1/√(1-δ²) + 1 ≤ 3`!)
    have hδ_le_half : 4 * ε / Δ ≤ 1 / 2 := by rw [div_le_iff₀ hΔ]; linarith
    have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - (4 * ε / Δ) ^ 2) := by
      have h14 : (1 / 4 : ℝ) ≤ 1 - (4 * ε / Δ) ^ 2 := by nlinarith [div_nonneg (by linarith : 0 ≤ 4 * ε) hΔ.le]
      calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
            rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt (1 - (4 * ε / Δ) ^ 2) := Real.sqrt_le_sqrt h14
    have hU_12 : opNormBound (U - 1) (12 * ε / Δ) := by
      refine opNormBound_mono hU_close ?_
      have hinv_le : 1 / Real.sqrt (1 - (4 * ε / Δ) ^ 2) ≤ 2 := by
        rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hsqrt_ge)]; linarith
      have hδ_nn : 0 ≤ 4 * ε / Δ := by positivity
      have h1 : (1 / Real.sqrt (1 - (4 * ε / Δ) ^ 2) + 1) * (4 * ε / Δ) ≤ 3 * (4 * ε / Δ) := by nlinarith
      linarith [show 3 * (4 * ε / Δ) = 12 * ε / Δ by ring]
    have hUh_12 : opNormBound (Uᴴ - 1) (12 * ε / Δ) := by
      have hconj : (U - 1)ᴴ = Uᴴ - 1 := by rw [conjTranspose_sub, conjTranspose_one]
      rw [← hconj]
      exact opNormBound_conjTranspose hU_12
    have hU_norm : opNormBound Uᴴ 1 := ⟨by norm_num, fun v => by
      rw [vNormSq_unitary (by simpa [conjTranspose_conjTranspose] using hU2) v]; ring_nf; rfl⟩
    have hP₀_norm := opNormBound_proj hP₀h hP₀2
    have hterm1 : opNormBound (P₀ * (U - 1) * ((H₀ + V) * P) * Uᴴ * P₀) (24 * ε ^ 2 / Δ) := by
      have h := opNormBound_mul (opNormBound_mul (opNormBound_mul (opNormBound_mul hP₀_norm hU_12) hHP) hU_norm) hP₀_norm
      have heq : 1 * (12 * ε / Δ) * (2 * ε) * 1 * 1 = 24 * ε ^ 2 / Δ := by ring
      rwa [heq] at h
    have hterm2 : opNormBound (P₀ * V * (Uᴴ - 1) * P₀) (12 * ε ^ 2 / Δ) := by
      have h := opNormBound_mul (opNormBound_mul (opNormBound_mul hP₀_norm hV_norm) hUh_12) hP₀_norm
      have heq : 1 * ε * (12 * ε / Δ) * 1 = 12 * ε ^ 2 / Δ := by ring
      rwa [heq] at h
    have hsum := opNormBound_add hterm1 hterm2
    have heq : 24 * ε ^ 2 / Δ + 12 * ε ^ 2 / Δ = 36 * ε ^ 2 / Δ := by ring
    rwa [heq] at hsum

/-- Helper: spectral properties of the exact pseudoinverse `H₀inv` on the excited subspace `1 - P₀`. -/
lemma hermFun_pseudoinv_spec {d : ℕ}
    {H₀ P₀ : Matrix (Fin d) (Fin d) ℂ}
    (hH₀ : H₀.IsHermitian) (hP₀h : P₀.IsHermitian) (hP₀2 : P₀ * P₀ = P₀)
    (hH₀P : P₀ * H₀ = 0)
    (hH₀_gap : ∀ w : Fin d → ℂ, vNormSq ((1 - P₀) *ᵥ w) ≤
      (star ((1 - P₀) *ᵥ w) ⬝ᵥ (H₀ *ᵥ ((1 - P₀) *ᵥ w))).re) :
    let H₀inv := hermFun hH₀ (fun x => if x < 1 / 2 then 0 else x⁻¹)
    H₀inv * H₀ = 1 - P₀ ∧ H₀inv * (1 - P₀) = H₀inv ∧ opNormBound H₀inv 1 := by
  intro H₀inv
  have hH₀P_right : H₀ * P₀ = 0 := by
    have h := congrArg Matrix.conjTranspose hH₀P
    simpa [conjTranspose_mul, hH₀.eq, hP₀h.eq] using h
  have hH₀_eig : ∀ i : Fin d, hH₀.eigenvalues i = 0 ∨ 1 ≤ hH₀.eigenvalues i := by
    intro i
    set u : Fin d → ℂ := ⇑(hH₀.eigenvectorBasis i)
    have hu_eig : H₀ *ᵥ u = (hH₀.eigenvalues i : ℂ) • u := by
      simpa [u, RCLike.real_smul_eq_coe_smul] using hH₀.mulVec_eigenvectorBasis i
    have hu_unit : vNormSq u = 1 := vNormSq_eigenvectorBasis hH₀ i
    have hP0u : (hH₀.eigenvalues i : ℂ) • (P₀ *ᵥ u) = 0 := by
      rw [← mulVec_smul, ← hu_eig, mulVec_mulVec, hH₀P, zero_mulVec]
    by_cases hlam0 : hH₀.eigenvalues i = 0
    · exact Or.inl hlam0
    · right
      have hP0_zero : P₀ *ᵥ u = 0 := by
        have hne : (hH₀.eigenvalues i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam0
        exact (smul_eq_zero.mp hP0u).resolve_left hne
      have hQ0u : (1 - P₀) *ᵥ u = u := by rw [sub_mulVec, one_mulVec, hP0_zero, sub_zero]
      have hg := hH₀_gap u
      rw [hQ0u, hu_unit] at hg
      have heq : (star u ⬝ᵥ (H₀ *ᵥ u)).re = hH₀.eigenvalues i := (hH₀.eigenvalues_eq i).symm
      linarith
  have hQ₀_eq : (1 - P₀) = hermFun hH₀ (fun x => if x < 1 / 2 then 0 else 1) := by
    set P₀' := hermFun hH₀ (fun x => if x < 1 / 2 then 1 else 0)
    have hP₀_eq : P₀ = P₀' := by
      have hE : ∀ i : Fin d, P₀ *ᵥ (⇑(hH₀.eigenvectorBasis i)) = P₀' *ᵥ (⇑(hH₀.eigenvectorBasis i)) := by
        intro i
        set u := ⇑(hH₀.eigenvectorBasis i)
        have hu_eig : H₀ *ᵥ u = (hH₀.eigenvalues i : ℂ) • u := by
          simpa [u, RCLike.real_smul_eq_coe_smul] using hH₀.mulVec_eigenvectorBasis i
        have hP₀'u : P₀' *ᵥ u = (((if hH₀.eigenvalues i < 1 / 2 then (1 : ℝ) else 0) : ℝ) : ℂ) • u := by
          have h1 : (hH₀.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ u = Pi.single i 1 := by
            simpa [Matrix.star_eq_conjTranspose, u] using hH₀.star_eigenvectorUnitary_mulVec i
          dsimp [P₀', hermFun]
          rw [← mulVec_mulVec, ← mulVec_mulVec, h1]
          have hd : diagonal (fun j => (((if hH₀.eigenvalues j < 1 / 2 then (1 : ℝ) else 0) : ℝ) : ℂ)) *ᵥ
              Pi.single i (1 : ℂ) =
              (((if hH₀.eigenvalues i < 1 / 2 then (1 : ℝ) else 0) : ℝ) : ℂ) • Pi.single i (1 : ℂ) := by
            ext k
            by_cases hki : k = i
            · subst hki; simp [mulVec_diagonal, Pi.single_apply]
            · simp [mulVec_diagonal, Pi.single_apply, hki]
          rw [hd, mulVec_smul, hH₀.eigenvectorUnitary_mulVec i]
          rfl
        rcases hH₀_eig i with h0 | h1
        · rw [hP₀'u, if_pos (by linarith), Complex.ofReal_one, one_smul]
          have hQ0u0 : vNormSq ((1 - P₀) *ᵥ u) = 0 := by
            have hg := hH₀_gap u
            have hH₀Q₀ : H₀ * (1 - P₀) = H₀ := by rw [mul_sub, Matrix.mul_one, hH₀P_right, sub_zero]
            have h0u : H₀ *ᵥ ((1 - P₀) *ᵥ u) = 0 := by
              rw [mulVec_mulVec, hH₀Q₀, hu_eig, h0]; simp
            rw [h0u, dotProduct_zero, Complex.zero_re] at hg
            linarith [vNormSq_nonneg ((1 - P₀) *ᵥ u)]
          have hQ0vec : (1 - P₀) *ᵥ u = 0 := by
            funext j
            have hj : Complex.normSq (((1 - P₀) *ᵥ u) j) ≤ vNormSq ((1 - P₀) *ᵥ u) :=
              Finset.single_le_sum (f := fun x : Fin d => Complex.normSq (((1 - P₀) *ᵥ u) x))
                (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
            rw [hQ0u0] at hj
            exact Complex.normSq_eq_zero.mp (le_antisymm hj (Complex.normSq_nonneg _))
          rw [sub_mulVec, one_mulVec] at hQ0vec
          exact (sub_eq_zero.mp hQ0vec).symm
        · rw [hP₀'u, if_neg (by linarith), Complex.ofReal_zero, zero_smul]
          have hP0u : (hH₀.eigenvalues i : ℂ) • (P₀ *ᵥ u) = 0 := by
            rw [← mulVec_smul, ← hu_eig, mulVec_mulVec, hH₀P, zero_mulVec]
          have hne : (hH₀.eigenvalues i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
          exact (smul_eq_zero.mp hP0u).resolve_left hne
      set E_U := (hH₀.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
      have hmul : P₀ * E_U = P₀' * E_U := by
        ext r c
        have hcol : ∀ (M : Matrix (Fin d) (Fin d) ℂ), (M * E_U) r c = (M *ᵥ ⇑(hH₀.eigenvectorBasis c)) r := fun M => by
          rw [Matrix.mul_apply, mulVec, dotProduct]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [E_U]
        rw [hcol P₀, hcol P₀', hE c]
      calc P₀ = P₀ * (E_U * E_Uᴴ) := by rw [eigUnitary_mul_star hH₀, Matrix.mul_one]
        _ = (P₀ * E_U) * E_Uᴴ := (Matrix.mul_assoc _ _ _).symm
        _ = (P₀' * E_U) * E_Uᴴ := by rw [hmul]
        _ = P₀' := by rw [Matrix.mul_assoc, eigUnitary_mul_star hH₀, Matrix.mul_one]
    rw [hP₀_eq, ← hermFun_one hH₀, hermFun_sub]
    exact hermFun_congr hH₀ fun i => by split_ifs <;> ring
  refine ⟨?_, ?_, ?_⟩
  · calc H₀inv * H₀ = hermFun hH₀ (fun x => if x < 1 / 2 then 0 else x⁻¹) * hermFun hH₀ id := by
            rw [hermFun_id hH₀]
      _ = hermFun hH₀ (fun x => (if x < 1 / 2 then 0 else x⁻¹) * id x) := hermFun_mul hH₀ _ _
      _ = hermFun hH₀ (fun x => if x < 1 / 2 then 0 else 1) := by
            refine hermFun_congr hH₀ fun i => ?_
            rcases hH₀_eig i with h0 | h1
            · rw [h0]; norm_num
            · have hnot : ¬(hH₀.eigenvalues i < 1 / 2) := by linarith
              simp only [id_eq, hnot, ↓reduceIte]
              exact inv_mul_cancel₀ (by linarith)
      _ = 1 - P₀ := hQ₀_eq.symm
  · calc H₀inv * (1 - P₀)
        = hermFun hH₀ (fun x => if x < 1 / 2 then 0 else x⁻¹) *
            hermFun hH₀ (fun x => if x < 1 / 2 then 0 else 1) := by rw [hQ₀_eq]
      _ = H₀inv := by
            rw [hermFun_mul]
            exact hermFun_congr hH₀ fun i => by split_ifs <;> ring
  · refine hermFun_opNormBound hH₀ (by norm_num) fun i => ?_
    rcases hH₀_eig i with h0 | h1
    · rw [h0]; norm_num
    · have hnot : ¬(hH₀.eigenvalues i < 1 / 2) := by linarith
      simp only [hnot, ↓reduceIte, abs_of_pos (inv_pos.mpr (by linarith : 0 < hH₀.eigenvalues i))]
      exact inv_le_one_of_one_le₀ h1

/-- Helper Step A for `bdl_second_order_exact`: tight low-band norm bound `‖(Δ H₀ + V) P‖ ≤ 2 Λ + 24 Λ²`
    when `P₀ Vm P₀ = 0`. -/
lemma bdl_second_order_low_band_bound {d : ℕ}
    {H₀ Vm Ve P₀ : Matrix (Fin d) (Fin d) ℂ}
    (hH₀ : H₀.IsHermitian) (hVm : Vm.IsHermitian) (hVe : Ve.IsHermitian)
    (hP₀h : P₀.IsHermitian) (hP₀2 : P₀ * P₀ = P₀)
    {Δ Λ : ℝ} (hΔ_pos : 0 < Δ) (hΛ_nn : 0 ≤ Λ) (hgap : 16 * Λ < Real.sqrt Δ)
    (hH₀P : P₀ * H₀ = 0) (hVm_diag : P₀ * Vm * P₀ = 0)
    (hVe_norm : opNormBound Ve Λ)
    (hV_norm : opNormBound (((Real.sqrt Δ : ℝ) : ℂ) • Vm + Ve) (2 * Real.sqrt Δ * Λ))
    (hQ₀P : opNormBound ((1 - P₀) * spectralProj ((isHermitian_real_smul hH₀ Δ).add
      ((isHermitian_real_smul hVm (Real.sqrt Δ)).add hVe)) (Δ / 2)) (3 * (2 * Real.sqrt Δ * Λ) / Δ)) :
    let H₀Δ := (Δ : ℂ) • H₀
    let V := ((Real.sqrt Δ : ℝ) : ℂ) • Vm + Ve
    let hH_herm : (H₀Δ + V).IsHermitian := (isHermitian_real_smul hH₀ Δ).add
      ((isHermitian_real_smul hVm (Real.sqrt Δ)).add hVe)
    opNormBound ((H₀Δ + V) * spectralProj hH_herm (Δ / 2)) (2 * Λ + 24 * Λ ^ 2) := by
  intro H₀Δ V hH_herm
  set P := spectralProj hH_herm (Δ / 2)
  set Q₀ : Matrix (Fin d) (Fin d) ℂ := 1 - P₀
  set ε : ℝ := 2 * Real.sqrt Δ * Λ
  have hsΔ_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  have hsΔ_sq : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ_pos.le
  have hH₀ΔP : P₀ * H₀Δ = 0 := by dsimp [H₀Δ]; rw [Matrix.mul_smul, hH₀P, smul_zero]
  have hfun : (H₀Δ + V) * P = hermFun hH_herm (fun x => if x < Δ / 2 then x else 0) := by
    calc (H₀Δ + V) * P = hermFun hH_herm id * hermFun hH_herm (fun x => if x < Δ / 2 then 1 else 0) := by
          rw [hermFun_id hH_herm]; rfl
      _ = hermFun hH_herm (fun x => id x * (if x < Δ / 2 then 1 else 0)) := hermFun_mul hH_herm _ _
      _ = hermFun hH_herm (fun x => if x < Δ / 2 then x else 0) :=
          hermFun_congr hH_herm fun i => by simp only [id_eq]; split_ifs <;> ring
  rw [hfun]
  refine hermFun_opNormBound hH_herm (by positivity) fun i => ?_
  split_ifs with hlt
  · set lam := hH_herm.eigenvalues i
    set u := ⇑(hH_herm.eigenvectorBasis i)
    have hu_eig : (H₀Δ + V) *ᵥ u = (lam : ℂ) • u := by
      simpa [u, lam, RCLike.real_smul_eq_coe_smul] using hH_herm.mulVec_eigenvectorBasis i
    have hu_unit : vNormSq u = 1 := vNormSq_eigenvectorBasis hH_herm i
    have hPu : P *ᵥ u = u := by
      have h1 : (hH_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ u = Pi.single i 1 := by
        simpa [Matrix.star_eq_conjTranspose, u] using hH_herm.star_eigenvectorUnitary_mulVec i
      dsimp [P, spectralProj, hermFun]
      rw [← mulVec_mulVec, ← mulVec_mulVec, h1]
      have hd : diagonal (fun j => (((if hH_herm.eigenvalues j < Δ / 2 then (1 : ℝ) else 0) : ℝ) : ℂ)) *ᵥ
          Pi.single i (1 : ℂ) = Pi.single i (1 : ℂ) := by
        ext k
        by_cases hki : k = i
        · subst hki; simp [mulVec_diagonal]; exact hlt
        · simp [mulVec_diagonal, hki]
      rw [hd, hH_herm.eigenvectorUnitary_mulVec i]
    have hQ₀u_le : vNormSq (Q₀ *ᵥ u) ≤ (6 * Λ / Real.sqrt Δ) ^ 2 := by
      have h1 := hQ₀P.2 u
      rw [← mulVec_mulVec, hPu, hu_unit, mul_one] at h1
      have h3eq : 3 * ε / Δ = 6 * Λ / Real.sqrt Δ := by
        dsimp [ε]
        rw [div_eq_div_iff hΔ_pos.ne' hsΔ_pos.ne']
        nlinarith [hsΔ_sq]
      dsimp [Q₀]
      rwa [h3eq] at h1
    have h6_le : 6 * Λ / Real.sqrt Δ ≤ 1 / 2 := by rw [div_le_iff₀ hsΔ_pos]; linarith
    have hP₀u_ge : 1 / 2 ≤ vNormSq (P₀ *ᵥ u) := by
      have hsum := vNormSq_add_orth_proj hP₀h hP₀2 u
      rw [hu_unit] at hsum
      have hsq : (6 * Λ / Real.sqrt Δ) ^ 2 ≤ 1 / 4 := by
        nlinarith [div_nonneg (by linarith : 0 ≤ 6 * Λ) hsΔ_pos.le]
      dsimp only [Q₀] at hQ₀u_le
      linarith
    have hlam_eq : lam * vNormSq (P₀ *ᵥ u) =
        (star (P₀ *ᵥ u) ⬝ᵥ (Ve *ᵥ (P₀ *ᵥ u))).re + (star (P₀ *ᵥ u) ⬝ᵥ (V *ᵥ (Q₀ *ᵥ u))).re := by
      have hdec : u = P₀ *ᵥ u + Q₀ *ᵥ u := by dsimp [Q₀]; rw [sub_mulVec, one_mulVec]; abel
      have hL : (star (P₀ *ᵥ u) ⬝ᵥ ((H₀Δ + V) *ᵥ u)).re = lam * vNormSq (P₀ *ᵥ u) := by
        rw [hu_eig, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
        have hPdot : (star (P₀ *ᵥ u) ⬝ᵥ u).re = vNormSq (P₀ *ᵥ u) := by
          have h1 : star (P₀ *ᵥ u) ⬝ᵥ u = star (P₀ *ᵥ u) ⬝ᵥ (P₀ *ᵥ u) := by
            calc star (P₀ *ᵥ u) ⬝ᵥ u
                = (star u ᵥ* P₀ᴴ) ⬝ᵥ u := by rw [star_mulVec]
              _ = star u ⬝ᵥ (P₀ *ᵥ u) := by rw [hP₀h.eq, ← dotProduct_mulVec]
              _ = star u ⬝ᵥ ((P₀ * P₀) *ᵥ u) := by rw [hP₀2]
              _ = (star u ᵥ* P₀ᴴ) ⬝ᵥ (P₀ *ᵥ u) := by rw [← mulVec_mulVec, dotProduct_mulVec, hP₀h.eq]
              _ = star (P₀ *ᵥ u) ⬝ᵥ (P₀ *ᵥ u) := by rw [star_mulVec]
          rw [h1, ← vNormSq_eq_re_dot]
        rw [hPdot]
      have hH0_zero : star (P₀ *ᵥ u) ⬝ᵥ (H₀Δ *ᵥ u) = 0 := by
        calc star (P₀ *ᵥ u) ⬝ᵥ (H₀Δ *ᵥ u)
            = (star u ᵥ* P₀ᴴ) ⬝ᵥ (H₀Δ *ᵥ u) := by rw [star_mulVec]
          _ = star u ⬝ᵥ ((P₀ * H₀Δ) *ᵥ u) := by rw [hP₀h.eq, ← dotProduct_mulVec, mulVec_mulVec]
          _ = 0 := by rw [hH₀ΔP, zero_mulVec, dotProduct_zero]
      have hVm_zero : star (P₀ *ᵥ u) ⬝ᵥ (Vm *ᵥ (P₀ *ᵥ u)) = 0 := by
        calc star (P₀ *ᵥ u) ⬝ᵥ (Vm *ᵥ (P₀ *ᵥ u))
            = (star u ᵥ* P₀ᴴ) ⬝ᵥ (Vm *ᵥ (P₀ *ᵥ u)) := by rw [star_mulVec]
          _ = star u ⬝ᵥ ((P₀ * Vm * P₀) *ᵥ u) := by
              rw [hP₀h.eq, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
          _ = 0 := by rw [hVm_diag, zero_mulVec, dotProduct_zero]
      have hR : star (P₀ *ᵥ u) ⬝ᵥ ((H₀Δ + V) *ᵥ u) =
          star (P₀ *ᵥ u) ⬝ᵥ (Ve *ᵥ (P₀ *ᵥ u)) + star (P₀ *ᵥ u) ⬝ᵥ (V *ᵥ (Q₀ *ᵥ u)) := by
        rw [add_mulVec, dotProduct_add, hH0_zero, zero_add]
        have hVdec : V *ᵥ u = V *ᵥ (P₀ *ᵥ u) + V *ᵥ (Q₀ *ᵥ u) := by
          rw [← mulVec_add, ← hdec]
        rw [hVdec, dotProduct_add]
        have hVP0 : star (P₀ *ᵥ u) ⬝ᵥ (V *ᵥ (P₀ *ᵥ u)) = star (P₀ *ᵥ u) ⬝ᵥ (Ve *ᵥ (P₀ *ᵥ u)) := by
          dsimp [V]
          rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, hVm_zero, smul_zero, zero_add]
        rw [hVP0]
      rw [← hL, hR, Complex.add_re]
    have hP₀u_le1 : vNormSq (P₀ *ᵥ u) ≤ 1 := by
      have h := (opNormBound_proj hP₀h hP₀2).2 u; rw [hu_unit] at h; linarith
    have hT1 : |(star (P₀ *ᵥ u) ⬝ᵥ (Ve *ᵥ (P₀ *ᵥ u))).re| ≤ Λ := by
      have h := (rayleighBound_of_opNormBound hVe_norm).2 (P₀ *ᵥ u)
      nlinarith
    have hT2 : |(star (P₀ *ᵥ u) ⬝ᵥ (V *ᵥ (Q₀ *ᵥ u))).re| ≤ 12 * Λ ^ 2 := by
      have hcs := re_dot_sq_le_vNormSq_mul (P₀ *ᵥ u) (V *ᵥ (Q₀ *ᵥ u))
      have hVq := hV_norm.2 (Q₀ *ᵥ u)
      have hε_prod : ε * (6 * Λ / Real.sqrt Δ) = 12 * Λ ^ 2 := by
        dsimp [ε]; field_simp [hsΔ_pos.ne']; ring
      have hsq : ((star (P₀ *ᵥ u) ⬝ᵥ (V *ᵥ (Q₀ *ᵥ u))).re) ^ 2 ≤ (12 * Λ ^ 2) ^ 2 := by
        calc ((star (P₀ *ᵥ u) ⬝ᵥ (V *ᵥ (Q₀ *ᵥ u))).re) ^ 2
            ≤ vNormSq (P₀ *ᵥ u) * vNormSq (V *ᵥ (Q₀ *ᵥ u)) := hcs
          _ ≤ 1 * (ε ^ 2 * vNormSq (Q₀ *ᵥ u)) := by
              have hnn : 0 ≤ vNormSq (V *ᵥ (Q₀ *ᵥ u)) := vNormSq_nonneg _
              nlinarith [vNormSq_nonneg (P₀ *ᵥ u)]
          _ ≤ ε ^ 2 * (6 * Λ / Real.sqrt Δ) ^ 2 := by nlinarith [sq_nonneg ε]
          _ = (12 * Λ ^ 2) ^ 2 := by rw [← mul_pow, hε_prod]
      have hnn : 0 ≤ 12 * Λ ^ 2 := by positivity
      rw [← sq_abs] at hsq
      nlinarith [abs_nonneg (star (P₀ *ᵥ u) ⬝ᵥ (V *ᵥ (Q₀ *ᵥ u))).re]
    have hlam_abs : |lam| * vNormSq (P₀ *ᵥ u) ≤ Λ + 12 * Λ ^ 2 := by
      have h1 : |lam * vNormSq (P₀ *ᵥ u)| ≤ Λ + 12 * Λ ^ 2 := by
        rw [hlam_eq]
        exact le_trans (abs_add_le _ _) (by linarith)
      rw [abs_mul, abs_of_nonneg (vNormSq_nonneg _)] at h1
      exact h1
    nlinarith [abs_nonneg lam]
  · simp; positivity

/-- Helper Step B for `bdl_second_order_exact`: exact 5-term algebraic decomposition of the
    2nd-order Schrieffer–Wolff remainder. -/
lemma bdl_second_order_five_term_decomp {d : ℕ}
    (P₀ P U H₀ H₀inv Vm Ve : Matrix (Fin d) (Fin d) ℂ) (Δ : ℝ)
    (hΔ_pos : 0 < Δ)
    (hP₀2 : P₀ * P₀ = P₀) (hP2 : P * P = P) (hUh : Uᴴ * P₀ = P * Uᴴ)
    (hH₀P : P₀ * H₀ = 0) (hVm_diag : P₀ * Vm * P₀ = 0) (hH₀inv_H₀ : H₀inv * H₀ = 1 - P₀) :
    let H₀Δ := (Δ : ℂ) • H₀
    let V := ((Real.sqrt Δ : ℝ) : ℂ) • Vm + Ve
    let H := H₀Δ + V
    P₀ * (U * H * Uᴴ) * P₀ - (P₀ * Ve * P₀ - P₀ * Vm * H₀inv * Vm * P₀) =
      P₀ * (U - 1) * (H * P) * Uᴴ * P₀ +
      P₀ * Ve * (Uᴴ - 1) * P₀ -
      P₀ * Vm * H₀inv * Vm * (Uᴴ - 1) * P₀ -
      (((Real.sqrt Δ)⁻¹ : ℝ) : ℂ) • (P₀ * Vm * H₀inv * Ve * Uᴴ * P₀) +
      (((Real.sqrt Δ)⁻¹ : ℝ) : ℂ) • (P₀ * Vm * H₀inv * (H * P) * Uᴴ * P₀) := by
  intro H₀Δ V H
  set Q₀ : Matrix (Fin d) (Fin d) ℂ := 1 - P₀
  have hsΔ_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  have hsΔ_sq : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ_pos.le
  have hH₀ΔP : P₀ * H₀Δ = 0 := by dsimp [H₀Δ]; rw [Matrix.mul_smul, hH₀P, smul_zero]
  have hQ₀P_eq : Q₀ * P = ((Δ⁻¹ : ℝ) : ℂ) • (H₀inv * (H * P) - H₀inv * (V * P)) := by
    have hdiff : H₀inv * (H * P) - H₀inv * (V * P) = (Δ : ℂ) • (Q₀ * P) := by
      calc H₀inv * (H * P) - H₀inv * (V * P)
          = H₀inv * ((H₀Δ + V) * P - V * P) := by rw [Matrix.mul_sub]
        _ = H₀inv * (H₀Δ * P) := by rw [Matrix.add_mul, add_sub_cancel_right]
        _ = (Δ : ℂ) • ((H₀inv * H₀) * P) := by
              dsimp [H₀Δ]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        _ = (Δ : ℂ) • (Q₀ * P) := by rw [hH₀inv_H₀]
    rw [hdiff, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hΔ_pos.ne', Complex.ofReal_one, one_smul]
  have hstep1 : P₀ * (U * H * Uᴴ) * P₀ =
      P₀ * (U - 1) * (H * P) * Uᴴ * P₀ + P₀ * V * Uᴴ * P₀ := by
    have h1 : P₀ * (U * H * Uᴴ) * P₀ = P₀ * U * (H * P) * Uᴴ * P₀ := by
      calc P₀ * (U * H * Uᴴ) * P₀
          = P₀ * U * H * (Uᴴ * P₀) := by simp only [Matrix.mul_assoc]
        _ = P₀ * U * H * (P * P * Uᴴ) := by rw [hUh, hP2]
        _ = P₀ * U * (H * P) * (P * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = P₀ * U * (H * P) * (Uᴴ * P₀) := by rw [← hUh]
        _ = P₀ * U * (H * P) * Uᴴ * P₀ := by simp only [Matrix.mul_assoc]
    have h2 : P₀ * (H * P) * Uᴴ * P₀ = P₀ * V * Uᴴ * P₀ := by
      calc P₀ * (H * P) * Uᴴ * P₀
          = (P₀ * H₀Δ + P₀ * V) * (P * Uᴴ) * P₀ := by
              dsimp [H]; rw [← Matrix.mul_assoc P₀, Matrix.mul_add]; simp only [Matrix.mul_assoc]
        _ = P₀ * V * Uᴴ * (P₀ * P₀) := by rw [hH₀ΔP, zero_add, ← hUh]; simp only [Matrix.mul_assoc]
        _ = P₀ * V * Uᴴ * P₀ := by rw [hP₀2]
    rw [h1, ← h2]
    simp only [mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
  have hstep2 : P₀ * V * Uᴴ * P₀ =
      P₀ * Ve * P₀ + P₀ * Ve * (Uᴴ - 1) * P₀ +
      ((Real.sqrt Δ : ℝ) : ℂ) • (P₀ * Vm * (Q₀ * P) * Uᴴ * P₀) := by
    have hVm_Q₀ : P₀ * Vm * Uᴴ * P₀ = P₀ * Vm * (Q₀ * P) * Uᴴ * P₀ := by
      have h1 : P₀ * Vm * (P₀ + Q₀) = P₀ * Vm * Q₀ := by
        rw [Matrix.mul_add, hVm_diag, zero_add]
      have h2 : P₀ + Q₀ = 1 := by dsimp [Q₀]; abel
      calc P₀ * Vm * Uᴴ * P₀ = P₀ * Vm * (P₀ + Q₀) * (Uᴴ * P₀) := by rw [h2, Matrix.mul_one, Matrix.mul_assoc]
        _ = P₀ * Vm * Q₀ * (P * P * Uᴴ) := by rw [h1, hUh, hP2]
        _ = P₀ * Vm * (Q₀ * P) * (P * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = P₀ * Vm * (Q₀ * P) * (Uᴴ * P₀) := by rw [← hUh]
        _ = P₀ * Vm * (Q₀ * P) * Uᴴ * P₀ := by simp only [Matrix.mul_assoc]
    dsimp [V]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_mul, hVm_Q₀]
    have hVe_split : P₀ * Ve * Uᴴ * P₀ = P₀ * Ve * P₀ + P₀ * Ve * (Uᴴ - 1) * P₀ := by
      simp only [mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
    rw [hVe_split]; abel
  have hstep3 : ((Real.sqrt Δ : ℝ) : ℂ) • (P₀ * Vm * (Q₀ * P) * Uᴴ * P₀) =
      -(P₀ * Vm * H₀inv * Vm * P₀) -
      P₀ * Vm * H₀inv * Vm * (Uᴴ - 1) * P₀ -
      (((Real.sqrt Δ)⁻¹ : ℝ) : ℂ) • (P₀ * Vm * H₀inv * Ve * Uᴴ * P₀) +
      (((Real.sqrt Δ)⁻¹ : ℝ) : ℂ) • (P₀ * Vm * H₀inv * (H * P) * Uᴴ * P₀) := by
    have hcoef : ((Real.sqrt Δ : ℝ) : ℂ) * ((Δ⁻¹ : ℝ) : ℂ) = (((Real.sqrt Δ)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      have hne : Real.sqrt Δ ≠ 0 := hsΔ_pos.ne'
      rw [mul_inv_eq_iff_eq_mul₀ hΔ_pos.ne', eq_inv_mul_iff_mul_eq₀ hne]
      linarith [hsΔ_sq]
    have hcoef2 : (((Real.sqrt Δ)⁻¹ : ℝ) : ℂ) * ((Real.sqrt Δ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hsΔ_pos.ne', Complex.ofReal_one]
    have hPUhP₀ : P * Uᴴ * P₀ = Uᴴ * P₀ := by rw [← hUh, Matrix.mul_assoc, hP₀2]
    rw [hQ₀P_eq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul, hcoef]
    have hVterm : P₀ * Vm * (H₀inv * (V * P)) * Uᴴ * P₀ =
        ((Real.sqrt Δ : ℝ) : ℂ) • (P₀ * Vm * H₀inv * Vm * Uᴴ * P₀) +
        P₀ * Vm * H₀inv * Ve * Uᴴ * P₀ := by
      calc P₀ * Vm * (H₀inv * (V * P)) * Uᴴ * P₀
          = P₀ * Vm * H₀inv * V * (P * Uᴴ * P₀) := by simp only [Matrix.mul_assoc]
        _ = P₀ * Vm * H₀inv * V * Uᴴ * P₀ := by rw [hPUhP₀]; simp only [Matrix.mul_assoc]
        _ = ((Real.sqrt Δ : ℝ) : ℂ) • (P₀ * Vm * H₀inv * Vm * Uᴴ * P₀) +
            P₀ * Vm * H₀inv * Ve * Uᴴ * P₀ := by
              dsimp [V]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hVterm, smul_add, smul_smul, hcoef2, one_smul]
    have hsplit : P₀ * Vm * H₀inv * Vm * Uᴴ * P₀ =
        P₀ * Vm * H₀inv * Vm * P₀ + P₀ * Vm * H₀inv * Vm * (Uᴴ - 1) * P₀ := by
      simp only [mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
    rw [hsplit]
    simp only [Matrix.mul_assoc, Matrix.one_mul]
    abel
  rw [hstep1, hstep2, hstep3]
  abel

/-- **Unconditional Exact Kato–BDL 2nd-Order Perturbation Theorem (Piddock–Montanaro `lem:2nd`)**:
    Let `H = Δ • H_0 + √Δ • V_main + V_extra` where:
    - `H_0` is Hermitian with ground projector `P_0` (`P_0 * H_0 = 0`, `Q_0 H_0 Q_0 ≥ Q_0`),
    - `H_0_inv := hermFun hH_0 (fun x => if x < 1 / 2 then 0 else x⁻¹)`,
    - `P_0 * V_main * P_0 = 0` (vanishing 1st-order main perturbation!),
    - `opNormBound V_main Λ` and `opNormBound V_extra Λ` (`Λ ≥ 0`), and `16 * Λ < √Δ` (`Δ ≥ 1`).
    Then there exists an **EXACT unitary `U`** (`Uᴴ * U = 1`, `U * Uᴴ = 1`) such that:
    1. `P_0 * (U * H * Uᴴ) * (1 - P_0) = 0` (exact block-diagonality!),
    2. `∀ w, P_0 *ᵥ w = 0 → (Δ / 2) * vNormSq w ≤ Re ⟨w, U H Uᴴ w⟩` (excited-sector gap!),
    3. **Exact 2nd-order effective Hamiltonian error**:
       `opNormBound (P_0 * (U * H * Uᴴ) * P_0 - (P_0 * V_extra * P_0 - P_0 * V_main * H_0_inv * V_main * P_0))
         ((75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt Δ)`! -/
theorem bdl_second_order_exact {d : ℕ}
    {H₀ Vm Ve : Matrix (Fin d) (Fin d) ℂ}
    (hH₀ : H₀.IsHermitian) (hVm : Vm.IsHermitian) (hVe : Ve.IsHermitian)
    {P₀ : Matrix (Fin d) (Fin d) ℂ} (hP₀h : P₀.IsHermitian) (hP₀2 : P₀ * P₀ = P₀)
    {Δ Λ : ℝ} (hΔ1 : 1 ≤ Δ) (hΛ_nn : 0 ≤ Λ) (hgap : 16 * Λ < Real.sqrt Δ)
    (hH₀P : P₀ * H₀ = 0)
    (hH₀_gap : ∀ w : Fin d → ℂ, vNormSq ((1 - P₀) *ᵥ w) ≤
      (star ((1 - P₀) *ᵥ w) ⬝ᵥ (H₀ *ᵥ ((1 - P₀) *ᵥ w))).re)
    (hVm_diag : P₀ * Vm * P₀ = 0)
    (hVm_norm : opNormBound Vm Λ) (hVe_norm : opNormBound Ve Λ) :
    let H := (Δ : ℂ) • H₀ + ((Real.sqrt Δ : ℝ) : ℂ) • Vm + Ve
    let H₀inv := hermFun hH₀ (fun x => if x < 1 / 2 then 0 else x⁻¹)
    ∃ U : Matrix (Fin d) (Fin d) ℂ,
      Uᴴ * U = 1 ∧
      U * Uᴴ = 1 ∧
      P₀ * (U * H * Uᴴ) * (1 - P₀) = 0 ∧
      (∀ w : Fin d → ℂ, P₀ *ᵥ w = 0 →
        (Δ / 2) * vNormSq w ≤ (star w ⬝ᵥ ((U * H * Uᴴ) *ᵥ w)).re) ∧
      opNormBound (P₀ * (U * H * Uᴴ) * P₀ - (P₀ * Ve * P₀ - P₀ * Vm * H₀inv * Vm * P₀))
        ((75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt Δ) := by
  intro H H₀inv
  have hΔ_pos : 0 < Δ := by linarith
  have hsΔ_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  have hsΔ_ge1 : 1 ≤ Real.sqrt Δ := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt Δ := Real.sqrt_le_sqrt hΔ1
  have hsΔ_sq : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ_pos.le
  set Q₀ : Matrix (Fin d) (Fin d) ℂ := 1 - P₀
  set V : Matrix (Fin d) (Fin d) ℂ := ((Real.sqrt Δ : ℝ) : ℂ) • Vm + Ve
  set H₀Δ : Matrix (Fin d) (Fin d) ℂ := (Δ : ℂ) • H₀
  have hH₀Δ_herm : H₀Δ.IsHermitian := isHermitian_real_smul hH₀ Δ
  have hV_herm : V.IsHermitian := (isHermitian_real_smul hVm (Real.sqrt Δ)).add hVe
  have hH_eq : H = H₀Δ + V := by dsimp [H, H₀Δ, V]; abel
  set ε : ℝ := 2 * Real.sqrt Δ * Λ
  have hV_norm : opNormBound V ε := by
    have h1 := opNormBound_smul_real (Real.sqrt Δ) hVm_norm
    rw [abs_of_pos hsΔ_pos] at h1
    refine opNormBound_mono (opNormBound_add h1 hVe_norm) ?_
    dsimp [ε]; nlinarith
  have hgap8 : 8 * ε < Δ := by dsimp [ε]; nlinarith [hsΔ_sq]
  have hH₀ΔP : P₀ * H₀Δ = 0 := by dsimp [H₀Δ]; rw [Matrix.mul_smul, hH₀P, smul_zero]
  have hH₀Δ_gap : ∀ w : Fin d → ℂ, Δ * vNormSq ((1 - P₀) *ᵥ w) ≤
      (star ((1 - P₀) *ᵥ w) ⬝ᵥ (H₀Δ *ᵥ ((1 - P₀) *ᵥ w))).re := fun w => by
    dsimp [H₀Δ]
    rw [smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left (hH₀_gap w) hΔ_pos.le
  obtain ⟨hH₀inv_H₀, _, hH₀inv_norm⟩ := hermFun_pseudoinv_spec hH₀ hP₀h hP₀2 hH₀P hH₀_gap
  set hH_herm : (H₀Δ + V).IsHermitian := hH₀Δ_herm.add hV_herm
  set P := spectralProj hH_herm (Δ / 2)
  set Q := 1 - P
  have hPh : P.IsHermitian := spectralProj_isHermitian hH_herm _
  have hP2 : P * P = P := spectralProj_idem hH_herm _
  obtain ⟨_, hQ₀P, _, hdiff⟩ := davis_kahan_proj_bound hH₀Δ_herm hV_herm hP₀h hP₀2 hΔ_pos hgap8 hH₀ΔP hH₀Δ_gap hV_norm
  have hδ_lt : 4 * ε / Δ < 1 := by rw [div_lt_one hΔ_pos]; linarith
  obtain ⟨U, hU1, hU2, hUP, hU_close⟩ := kato_direct_rotation_unitary hP₀h hP₀2 hPh hP2 hδ_lt hdiff
  have hUh : Uᴴ * P₀ = P * Uᴴ := by
    have h1 := congrArg Matrix.conjTranspose hUP
    simpa [conjTranspose_mul, hP₀h.eq, hPh.eq] using h1.symm
  have hUPUh : U * P * Uᴴ = P₀ := by rw [hUP, Matrix.mul_assoc, hU2, Matrix.mul_one]
  have hUQUh : U * Q * Uᴴ = Q₀ := by
    dsimp [Q, Q₀]; rw [mul_sub, Matrix.mul_one, sub_mul, hU2, hUPUh]
  have hblock : P₀ * (U * H * Uᴴ) * Q₀ = 0 := by
    rw [hH_eq]
    calc P₀ * (U * (H₀Δ + V) * Uᴴ) * Q₀
        = (U * P * Uᴴ) * (U * (H₀Δ + V) * Uᴴ) * (U * Q * Uᴴ) := by rw [hUPUh, hUQUh]
      _ = U * (P * (H₀Δ + V) * Q) * Uᴴ := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul,
                ← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
      _ = 0 := by rw [spectralProj_block_diag hH_herm, Matrix.mul_zero, Matrix.zero_mul]
  have hexc : ∀ w : Fin d → ℂ, P₀ *ᵥ w = 0 →
      (Δ / 2) * vNormSq w ≤ (star w ⬝ᵥ ((U * H * Uᴴ) *ᵥ w)).re := by
    intro w hP₀w
    set u := Uᴴ *ᵥ w
    have hPu : P *ᵥ u = 0 := by
      dsimp [u]; rw [mulVec_mulVec, ← hUh, ← mulVec_mulVec, hP₀w, mulVec_zero]
    have hnu : vNormSq u = vNormSq w :=
      vNormSq_unitary (by simpa [conjTranspose_conjTranspose] using hU2) w
    have hray : (star w ⬝ᵥ ((U * H * Uᴴ) *ᵥ w)).re = (star u ⬝ᵥ ((H₀Δ + V) *ᵥ u)).re := by
      rw [hH_eq]
      have h1 : star w ⬝ᵥ ((U * (H₀Δ + V) * Uᴴ) *ᵥ w) = star u ⬝ᵥ ((H₀Δ + V) *ᵥ u) := by
        dsimp [u]
        calc star w ⬝ᵥ ((U * (H₀Δ + V) * Uᴴ) *ᵥ w)
            = star w ⬝ᵥ (U *ᵥ ((H₀Δ + V) *ᵥ (Uᴴ *ᵥ w))) := by rw [← mulVec_mulVec, ← mulVec_mulVec]
          _ = (star w ᵥ* U) ⬝ᵥ ((H₀Δ + V) *ᵥ (Uᴴ *ᵥ w)) := dotProduct_mulVec _ _ _
          _ = star (Uᴴ *ᵥ w) ⬝ᵥ ((H₀Δ + V) *ᵥ (Uᴴ *ᵥ w)) := by rw [star_mulVec, conjTranspose_conjTranspose]
      rw [h1]
    rw [hray, ← hnu]
    have heig := eigenvalue_gap_exclusion hH₀Δ_herm hV_herm hP₀h hP₀2 hΔ_pos (by linarith) hH₀ΔP hH₀Δ_gap hV_norm
    set E_U := (hH_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    set y := E_Uᴴ *ᵥ u
    have hny : vNormSq y = vNormSq u :=
      vNormSq_unitary (by simpa [conjTranspose_conjTranspose] using eigUnitary_mul_star hH_herm) u
    have hy0 : ∀ i : Fin d, hH_herm.eigenvalues i < Δ / 2 → y i = 0 := by
      intro i hlt
      have h1 : E_Uᴴ *ᵥ (P *ᵥ u) = 0 := by rw [hPu, mulVec_zero]
      have h2 : E_Uᴴ *ᵥ (P *ᵥ u) =
          diagonal (fun j => (((if hH_herm.eigenvalues j < Δ / 2 then (1 : ℝ) else 0) : ℝ) : ℂ)) *ᵥ y := by
        dsimp [P, spectralProj, hermFun, y]
        rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, eigUnitary_star_mul hH_herm,
            Matrix.one_mul, ← mulVec_mulVec]
      have h3 := congrFun (h2.symm.trans h1) i
      simpa [mulVec_diagonal, hlt] using h3
    rw [← hermFun_id hH_herm, hermFun_rayleigh hH_herm id u, ← hny]
    unfold vNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change (Δ / 2) * Complex.normSq (y i) ≤ hH_herm.eigenvalues i * Complex.normSq (y i)
    by_cases hlt : hH_herm.eigenvalues i < Δ / 2
    · rw [hy0 i hlt]; simp
    · have hge : Δ / 2 ≤ hH_herm.eigenvalues i := by
        rcases heig i with h1 | h2
        · exfalso; have := (abs_le.mp h1).2; linarith
        · linarith
      exact mul_le_mul_of_nonneg_right hge (Complex.normSq_nonneg _)
  have hHP_tight : opNormBound ((H₀Δ + V) * P) (2 * Λ + 24 * Λ ^ 2) :=
    bdl_second_order_low_band_bound hH₀ hVm hVe hP₀h hP₀2 hΔ_pos hΛ_nn hgap hH₀P hVm_diag
      hVe_norm hV_norm hQ₀P
  have h5terms := bdl_second_order_five_term_decomp P₀ P U H₀ H₀inv Vm Ve Δ
    hΔ_pos hP₀2 hP2 hUh hH₀P hVm_diag hH₀inv_H₀
  have hδ_le_half : 4 * ε / Δ ≤ 1 / 2 := by rw [div_le_iff₀ hΔ_pos]; linarith
  have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - (4 * ε / Δ) ^ 2) := by
    have h14 : (1 / 4 : ℝ) ≤ 1 - (4 * ε / Δ) ^ 2 := by nlinarith [div_nonneg (by positivity : 0 ≤ 4 * ε) hΔ_pos.le]
    calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (1 - (4 * ε / Δ) ^ 2) := Real.sqrt_le_sqrt h14
  have hU_24 : opNormBound (U - 1) (24 * Λ / Real.sqrt Δ) := by
    refine opNormBound_mono hU_close ?_
    have hinv_le : 1 / Real.sqrt (1 - (4 * ε / Δ) ^ 2) ≤ 2 := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hsqrt_ge)]; linarith
    have h4eq : 4 * ε / Δ = 8 * Λ / Real.sqrt Δ := by
      dsimp [ε]
      rw [div_eq_div_iff hΔ_pos.ne' hsΔ_pos.ne']
      nlinarith [hsΔ_sq]
    rw [h4eq] at hinv_le ⊢
    have hnn : 0 ≤ 8 * Λ / Real.sqrt Δ := by positivity
    have h1 : (1 / Real.sqrt (1 - (8 * Λ / Real.sqrt Δ) ^ 2) + 1) * (8 * Λ / Real.sqrt Δ) ≤
        3 * (8 * Λ / Real.sqrt Δ) := by nlinarith
    linarith [show 3 * (8 * Λ / Real.sqrt Δ) = 24 * Λ / Real.sqrt Δ by ring]
  have hUh_24 : opNormBound (Uᴴ - 1) (24 * Λ / Real.sqrt Δ) := by
    have hconj : (U - 1)ᴴ = Uᴴ - 1 := by rw [conjTranspose_sub, conjTranspose_one]
    rw [← hconj]; exact opNormBound_conjTranspose hU_24
  have hUh_norm : opNormBound Uᴴ 1 := ⟨by norm_num, fun v => by
    rw [vNormSq_unitary (by simpa [conjTranspose_conjTranspose] using hU2) v]; ring_nf; rfl⟩
  have hP₀_norm := opNormBound_proj hP₀h hP₀2
  have hb1 : opNormBound (P₀ * (U - 1) * ((H₀Δ + V) * P) * Uᴴ * P₀)
      ((48 * Λ ^ 2 + 576 * Λ ^ 3) / Real.sqrt Δ) := by
    have h := opNormBound_mul (opNormBound_mul (opNormBound_mul (opNormBound_mul hP₀_norm hU_24) hHP_tight) hUh_norm) hP₀_norm
    have heq : 1 * (24 * Λ / Real.sqrt Δ) * (2 * Λ + 24 * Λ ^ 2) * 1 * 1 =
        (48 * Λ ^ 2 + 576 * Λ ^ 3) / Real.sqrt Δ := by ring
    rwa [heq] at h
  have hb2 : opNormBound (P₀ * Ve * (Uᴴ - 1) * P₀) (24 * Λ ^ 2 / Real.sqrt Δ) := by
    have h := opNormBound_mul (opNormBound_mul (opNormBound_mul hP₀_norm hVe_norm) hUh_24) hP₀_norm
    have heq : 1 * Λ * (24 * Λ / Real.sqrt Δ) * 1 = 24 * Λ ^ 2 / Real.sqrt Δ := by ring
    rwa [heq] at h
  have hb3 : opNormBound (P₀ * Vm * H₀inv * Vm * (Uᴴ - 1) * P₀) (24 * Λ ^ 3 / Real.sqrt Δ) := by
    have h := opNormBound_mul (opNormBound_mul (opNormBound_mul (opNormBound_mul (opNormBound_mul
      hP₀_norm hVm_norm) hH₀inv_norm) hVm_norm) hUh_24) hP₀_norm
    have heq : 1 * Λ * 1 * Λ * (24 * Λ / Real.sqrt Δ) * 1 = 24 * Λ ^ 3 / Real.sqrt Δ := by ring
    rwa [heq] at h
  have hb4 : opNormBound ((((Real.sqrt Δ)⁻¹ : ℝ) : ℂ) • (P₀ * Vm * H₀inv * Ve * Uᴴ * P₀))
      (Λ ^ 2 / Real.sqrt Δ) := by
    have h := opNormBound_smul_real (Real.sqrt Δ)⁻¹
      (opNormBound_mul (opNormBound_mul (opNormBound_mul (opNormBound_mul (opNormBound_mul
        hP₀_norm hVm_norm) hH₀inv_norm) hVe_norm) hUh_norm) hP₀_norm)
    rw [abs_of_pos (inv_pos.mpr hsΔ_pos)] at h
    have heq : (Real.sqrt Δ)⁻¹ * (1 * Λ * 1 * Λ * 1 * 1) = Λ ^ 2 / Real.sqrt Δ := by
      rw [div_eq_inv_mul]; ring
    rwa [heq] at h
  have hb5 : opNormBound ((((Real.sqrt Δ)⁻¹ : ℝ) : ℂ) • (P₀ * Vm * H₀inv * ((H₀Δ + V) * P) * Uᴴ * P₀))
      ((2 * Λ ^ 2 + 24 * Λ ^ 3) / Real.sqrt Δ) := by
    have h := opNormBound_smul_real (Real.sqrt Δ)⁻¹
      (opNormBound_mul (opNormBound_mul (opNormBound_mul (opNormBound_mul (opNormBound_mul
        hP₀_norm hVm_norm) hH₀inv_norm) hHP_tight) hUh_norm) hP₀_norm)
    rw [abs_of_pos (inv_pos.mpr hsΔ_pos)] at h
    have heq : (Real.sqrt Δ)⁻¹ * (1 * Λ * 1 * (2 * Λ + 24 * Λ ^ 2) * 1 * 1) =
        (2 * Λ ^ 2 + 24 * Λ ^ 3) / Real.sqrt Δ := by
      rw [div_eq_inv_mul]; ring
    rwa [heq] at h
  refine ⟨U, hU1, hU2, hblock, hexc, ?_⟩
  rw [hH_eq, h5terms]
  have htot := opNormBound_add (opNormBound_sub (opNormBound_sub (opNormBound_add hb1 hb2) hb3) hb4) hb5
  have hsum_eq :
      (48 * Λ ^ 2 + 576 * Λ ^ 3) / Real.sqrt Δ + 24 * Λ ^ 2 / Real.sqrt Δ +
      24 * Λ ^ 3 / Real.sqrt Δ + Λ ^ 2 / Real.sqrt Δ +
      (2 * Λ ^ 2 + 24 * Λ ^ 3) / Real.sqrt Δ =
      (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt Δ := by ring
  rwa [hsum_eq] at htot

/-! ### 6. Direct Ground-Energy Simulation Corollaries (Connecting to `SpectralCalculus`) -/

/-- **Unconditional 1st-Order Ground-Energy Simulation**:
    Combines `bdl_first_order_exact` with `sw_groundEnergy_simulation`:
    given an isometry `W : Matrix (Fin d_sim) (Fin d_tgt) ℂ` (`Wᴴ * W = 1`) whose projector
    `P₀ = W * Wᴴ` is the zero ground space of `H₀` (`P₀ * H₀ = 0`, `Q₀ H₀ Q₀ ≥ Δ Q₀`) and
    `8 * ε < Δ` with `opNormBound V ε` and `groundEnergy (Wᴴ * V * W) + 36 * ε² / Δ ≤ Δ - 2 * ε`,
    we obtain **UNCONDITIONALLY**:
    `|groundEnergy (H₀ + V) - groundEnergy (Wᴴ * V * W)| ≤ 36 * ε ^ 2 / Δ`! -/
theorem bdl_first_order_groundEnergy {d_sim d_tgt : ℕ}
    (hd_sim : 0 < d_sim) (hd_tgt : 0 < d_tgt)
    {H₀ V : Matrix (Fin d_sim) (Fin d_sim) ℂ}
    (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian)
    (W : Matrix (Fin d_sim) (Fin d_tgt) ℂ) (hW : Wᴴ * W = 1)
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hgap8 : 8 * ε < Δ)
    (hH₀P : (W * Wᴴ) * H₀ = 0)
    (hH₀_gap : ∀ w : Fin d_sim → ℂ, Δ * vNormSq ((1 - W * Wᴴ) *ᵥ w) ≤
      (star ((1 - W * Wᴴ) *ᵥ w) ⬝ᵥ (H₀ *ᵥ ((1 - W * Wᴴ) *ᵥ w))).re)
    (hV_norm : opNormBound V ε)
    (hexc_le : QMC.Reduction.groundEnergy (Wᴴ * V * W) + 36 * ε ^ 2 / Δ ≤ Δ - 2 * ε) :
    |QMC.Reduction.groundEnergy (H₀ + V) - QMC.Reduction.groundEnergy (Wᴴ * V * W)| ≤ 36 * ε ^ 2 / Δ := by
  set P₀ : Matrix (Fin d_sim) (Fin d_sim) ℂ := W * Wᴴ
  have hP₀h : P₀.IsHermitian := by
    rw [IsHermitian]; simp [P₀, conjTranspose_mul, conjTranspose_conjTranspose]
  have hP₀2 : P₀ * P₀ = P₀ := by
    calc P₀ * P₀ = W * (Wᴴ * W) * Wᴴ := by simp [P₀, Matrix.mul_assoc]
      _ = P₀ := by rw [hW, Matrix.mul_one]
  obtain ⟨U, hU1, hU2, hblock, hexc, herr⟩ :=
    bdl_first_order_exact hH₀ hV hP₀h hP₀2 hΔ hgap8 hH₀P hH₀_gap hV_norm
  have herr_ray : ∀ v : Fin d_tgt → ℂ, QMC.Reduction.normSq v = 1 →
      |QMC.Reduction.rayleigh (Wᴴ * (U * (H₀ + V) * Uᴴ) * W - Wᴴ * V * W) v| ≤ 36 * ε ^ 2 / Δ := by
    intro v hv
    have hnormWv : vNormSq (W *ᵥ v) = 1 := by
      have h1 := QMC.Reduction.normSq_isometry hW v
      simpa [vNormSq, QMC.Reduction.normSq] using h1.trans hv
    have hdiff_eq : Wᴴ * (U * (H₀ + V) * Uᴴ) * W - Wᴴ * V * W =
        Wᴴ * (P₀ * (U * (H₀ + V) * Uᴴ) * P₀ - P₀ * V * P₀) * W := by
      have hWW : ∀ M : Matrix (Fin d_sim) (Fin d_sim) ℂ, Wᴴ * (P₀ * M * P₀) * W = Wᴴ * M * W := fun M => by
        dsimp [P₀]
        calc Wᴴ * (W * Wᴴ * M * (W * Wᴴ)) * W
            = (Wᴴ * W) * Wᴴ * M * W * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
          _ = Wᴴ * M * W := by rw [hW, Matrix.one_mul, Matrix.mul_one]
      rw [Matrix.mul_sub, Matrix.sub_mul, hWW, hWW]
    rw [hdiff_eq]
    have hray_eq : QMC.Reduction.rayleigh (Wᴴ * (P₀ * (U * (H₀ + V) * Uᴴ) * P₀ - P₀ * V * P₀) * W) v =
        (star (W *ᵥ v) ⬝ᵥ ((P₀ * (U * (H₀ + V) * Uᴴ) * P₀ - P₀ * V * P₀) *ᵥ (W *ᵥ v))).re := by
      unfold QMC.Reduction.rayleigh
      set E := P₀ * (U * (H₀ + V) * Uᴴ) * P₀ - P₀ * V * P₀
      have h1 : star v ⬝ᵥ ((Wᴴ * E * W) *ᵥ v) = star (W *ᵥ v) ⬝ᵥ (E *ᵥ (W *ᵥ v)) := by
        calc star v ⬝ᵥ ((Wᴴ * E * W) *ᵥ v)
            = star v ⬝ᵥ (Wᴴ *ᵥ (E *ᵥ (W *ᵥ v))) := by rw [← mulVec_mulVec, ← mulVec_mulVec]
          _ = (star v ᵥ* Wᴴ) ⬝ᵥ (E *ᵥ (W *ᵥ v)) := dotProduct_mulVec _ _ _
          _ = star (W *ᵥ v) ⬝ᵥ (E *ᵥ (W *ᵥ v)) := by rw [star_mulVec]
      rw [h1]
    rw [hray_eq]
    have hb := (rayleighBound_of_opNormBound herr).2 (W *ᵥ v)
    rw [hnormWv, mul_one] at hb
    exact hb
  have hge_diff : |QMC.Reduction.groundEnergy (Wᴴ * (U * (H₀ + V) * Uᴴ) * W) -
      QMC.Reduction.groundEnergy (Wᴴ * V * W)| ≤ 36 * ε ^ 2 / Δ :=
    QMC.Reduction.groundEnergy_weyl hd_tgt _ _ herr_ray
  have hexc_unit : ∀ w : Fin d_sim → ℂ, QMC.Reduction.normSq w = 1 → (W * Wᴴ) *ᵥ w = 0 →
      QMC.Reduction.groundEnergy (Wᴴ * (U * (H₀ + V) * Uᴴ) * W) ≤
        QMC.Reduction.rayleigh (U * (H₀ + V) * Uᴴ) w := by
    intro w hw hPw
    have h1 := hexc w hPw
    have hnw : vNormSq w = 1 := by simpa [vNormSq, QMC.Reduction.normSq] using hw
    rw [hnw, mul_one] at h1
    have h2 := (abs_le.mp hge_diff).2
    exact le_trans (by linarith) h1
  have hHbd : (U * (H₀ + V) * Uᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        (hH₀.add hV).eq, Matrix.mul_assoc]
  have h1 := QMC.Reduction.groundEnergy_conj_unitary hd_sim U (H₀ + V) hU1 hU2
  have h2 := QMC.Reduction.groundEnergy_of_block_diag_isometry hd_sim hd_tgt W hW
    (U * (H₀ + V) * Uᴴ) hHbd hblock hexc_unit
  rw [← h1, h2]
  exact hge_diff

/-- **Unconditional 2nd-Order Ground-Energy Simulation**:
    Combines `bdl_second_order_exact` with `sw_groundEnergy_simulation`:
    with `H = Δ H₀ + √Δ Vm + Ve`, `H_eff = Wᴴ (Ve - Vm H₀inv Vm) W`, `δ = (75 Λ² + 624 Λ³) / √Δ`,
    and `groundEnergy H_eff + δ ≤ Δ / 2`, proves **UNCONDITIONALLY**:
    `|groundEnergy H - groundEnergy H_eff| ≤ (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt Δ`! -/
theorem bdl_second_order_groundEnergy {d_sim d_tgt : ℕ}
    (hd_sim : 0 < d_sim) (hd_tgt : 0 < d_tgt)
    {H₀ Vm Ve : Matrix (Fin d_sim) (Fin d_sim) ℂ}
    (hH₀ : H₀.IsHermitian) (hVm : Vm.IsHermitian) (hVe : Ve.IsHermitian)
    (W : Matrix (Fin d_sim) (Fin d_tgt) ℂ) (hW : Wᴴ * W = 1)
    {Δ Λ : ℝ} (hΔ1 : 1 ≤ Δ) (hΛ_nn : 0 ≤ Λ) (hgap : 16 * Λ < Real.sqrt Δ)
    (hH₀P : (W * Wᴴ) * H₀ = 0)
    (hH₀_gap : ∀ w : Fin d_sim → ℂ, vNormSq ((1 - W * Wᴴ) *ᵥ w) ≤
      (star ((1 - W * Wᴴ) *ᵥ w) ⬝ᵥ (H₀ *ᵥ ((1 - W * Wᴴ) *ᵥ w))).re)
    (hVm_diag : (W * Wᴴ) * Vm * (W * Wᴴ) = 0)
    (hVm_norm : opNormBound Vm Λ) (hVe_norm : opNormBound Ve Λ)
    (hexc_le : QMC.Reduction.groundEnergy (Wᴴ * (Ve - Vm * hermFun hH₀ (fun x => if x < 1 / 2 then 0 else x⁻¹) * Vm) * W) +
      (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt Δ ≤ Δ / 2) :
    let H := (Δ : ℂ) • H₀ + ((Real.sqrt Δ : ℝ) : ℂ) • Vm + Ve
    let H_eff := Wᴴ * (Ve - Vm * hermFun hH₀ (fun x => if x < 1 / 2 then 0 else x⁻¹) * Vm) * W
    |QMC.Reduction.groundEnergy H - QMC.Reduction.groundEnergy H_eff| ≤ (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt Δ := by
  intro H H_eff
  set P₀ : Matrix (Fin d_sim) (Fin d_sim) ℂ := W * Wᴴ
  set H₀inv := hermFun hH₀ (fun x => if x < 1 / 2 then 0 else x⁻¹)
  have hP₀h : P₀.IsHermitian := by
    rw [IsHermitian]; simp [P₀, conjTranspose_mul, conjTranspose_conjTranspose]
  have hP₀2 : P₀ * P₀ = P₀ := by
    calc P₀ * P₀ = W * (Wᴴ * W) * Wᴴ := by simp [P₀, Matrix.mul_assoc]
      _ = P₀ := by rw [hW, Matrix.mul_one]
  obtain ⟨U, hU1, hU2, hblock, hexc, herr⟩ :=
    bdl_second_order_exact hH₀ hVm hVe hP₀h hP₀2 hΔ1 hΛ_nn hgap hH₀P hH₀_gap hVm_diag hVm_norm hVe_norm
  have hH_herm : H.IsHermitian :=
    ((isHermitian_real_smul hH₀ Δ).add (isHermitian_real_smul hVm (Real.sqrt Δ))).add hVe
  have herr_ray : ∀ v : Fin d_tgt → ℂ, QMC.Reduction.normSq v = 1 →
      |QMC.Reduction.rayleigh (Wᴴ * (U * H * Uᴴ) * W - H_eff) v| ≤ (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt Δ := by
    intro v hv
    have hnormWv : vNormSq (W *ᵥ v) = 1 := by
      have h1 := QMC.Reduction.normSq_isometry hW v
      simpa [vNormSq, QMC.Reduction.normSq] using h1.trans hv
    have hdiff_eq : Wᴴ * (U * H * Uᴴ) * W - H_eff =
        Wᴴ * (P₀ * (U * H * Uᴴ) * P₀ - (P₀ * Ve * P₀ - P₀ * Vm * H₀inv * Vm * P₀)) * W := by
      have hWW : ∀ M : Matrix (Fin d_sim) (Fin d_sim) ℂ, Wᴴ * (P₀ * M * P₀) * W = Wᴴ * M * W := fun M => by
        dsimp [P₀]
        calc Wᴴ * (W * Wᴴ * M * (W * Wᴴ)) * W
            = (Wᴴ * W) * Wᴴ * M * W * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
          _ = Wᴴ * M * W := by rw [hW, Matrix.one_mul, Matrix.mul_one]
      dsimp [H_eff, H₀inv]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_sub, Matrix.sub_mul, hWW, hWW]
      have hWW3 : Wᴴ * (P₀ * Vm * H₀inv * Vm * P₀) * W = Wᴴ * (Vm * H₀inv * Vm) * W := by
        have h := hWW (Vm * H₀inv * Vm)
        simpa only [Matrix.mul_assoc] using h
      rw [hWW3]
    rw [hdiff_eq]
    have hray_eq : QMC.Reduction.rayleigh (Wᴴ * (P₀ * (U * H * Uᴴ) * P₀ - (P₀ * Ve * P₀ - P₀ * Vm * H₀inv * Vm * P₀)) * W) v =
        (star (W *ᵥ v) ⬝ᵥ ((P₀ * (U * H * Uᴴ) * P₀ - (P₀ * Ve * P₀ - P₀ * Vm * H₀inv * Vm * P₀)) *ᵥ (W *ᵥ v))).re := by
      unfold QMC.Reduction.rayleigh
      set E := P₀ * (U * H * Uᴴ) * P₀ - (P₀ * Ve * P₀ - P₀ * Vm * H₀inv * Vm * P₀)
      have h1 : star v ⬝ᵥ ((Wᴴ * E * W) *ᵥ v) = star (W *ᵥ v) ⬝ᵥ (E *ᵥ (W *ᵥ v)) := by
        calc star v ⬝ᵥ ((Wᴴ * E * W) *ᵥ v)
            = star v ⬝ᵥ (Wᴴ *ᵥ (E *ᵥ (W *ᵥ v))) := by rw [← mulVec_mulVec, ← mulVec_mulVec]
          _ = (star v ᵥ* Wᴴ) ⬝ᵥ (E *ᵥ (W *ᵥ v)) := dotProduct_mulVec _ _ _
          _ = star (W *ᵥ v) ⬝ᵥ (E *ᵥ (W *ᵥ v)) := by rw [star_mulVec]
      rw [h1]
    rw [hray_eq]
    have hb := (rayleighBound_of_opNormBound herr).2 (W *ᵥ v)
    rw [hnormWv, mul_one] at hb
    exact hb
  have hge_diff : |QMC.Reduction.groundEnergy (Wᴴ * (U * H * Uᴴ) * W) -
      QMC.Reduction.groundEnergy H_eff| ≤ (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt Δ :=
    QMC.Reduction.groundEnergy_weyl hd_tgt _ _ herr_ray
  have hexc_unit : ∀ w : Fin d_sim → ℂ, QMC.Reduction.normSq w = 1 → (W * Wᴴ) *ᵥ w = 0 →
      QMC.Reduction.groundEnergy (Wᴴ * (U * H * Uᴴ) * W) ≤
        QMC.Reduction.rayleigh (U * H * Uᴴ) w := by
    intro w hw hPw
    have h1 := hexc w hPw
    have hnw : vNormSq w = 1 := by simpa [vNormSq, QMC.Reduction.normSq] using hw
    rw [hnw, mul_one] at h1
    have h2 := (abs_le.mp hge_diff).2
    exact le_trans (by linarith) h1
  have hHbd : (U * H * Uᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hH_herm.eq, Matrix.mul_assoc]
  have h1 := QMC.Reduction.groundEnergy_conj_unitary hd_sim U H hU1 hU2
  have h2 := QMC.Reduction.groundEnergy_of_block_diag_isometry hd_sim hd_tgt W hW
    (U * H * Uᴴ) hHbd hblock hexc_unit
  rw [← h1, h2]
  exact hge_diff

end
end QMC.Preconditions.BDL
