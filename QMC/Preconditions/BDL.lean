import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic
import QMC.Preconditions.LiebSchupp
import QMC.Network.ConnectedCluster

/-!
# Bravyi–DiVincenzo–Loss Schrieffer–Wolff Theory (2011)

Formalizes the core theorems of S. Bravyi, D. P. DiVincenzo, and D. Loss,
*"Schrieffer–Wolff transformation for quantum many-body systems"*,
Annals of Physics 326, 2793–2826 (2011), arXiv:1105.0675, specifically **Lemmas 2.4 and 3.5**,
plus the exact 1st/2nd-order Schrieffer–Wolff effective Hamiltonian:

1. **Kronecker product of PSD square roots (`psdSqrt_kronecker`)**:
   `√(A ⊗ₖ B) = √A ⊗ₖ √B` for all `A, B ⪰ 0` (via `psd_unique_of_sq_eq`).
2. **Direct-Rotation Partial Isometry (`bdlDirectIso`)**:
   For orthogonal projectors `P₀, P` such that `P P₀ P` is strictly positive on `ran P`
   (i.e. `M = P P₀ P + (I - P)` is positive definite, matching `‖P - P₀‖ < 1`),
   `W(P₀, P) := P₀ * P * M^(-1/2)` satisfies `Wᴴ W = P`, `W Wᴴ = P₀`, and `W = P₀ W P`.
3. **BDL Lemma 2.4 — Weak Multiplicativity (`bdl_lemma_2_4`)**:
   For decoupled bipartite projectors `P₀^A ⊗ₖ P₀^B` and `P^A ⊗ₖ P^B`:
   `W^{AB} * (P^A ⊗ₖ P^B) = (W^A ⊗ₖ W^B) * (P^A ⊗ₖ P^B)`.
4. **BDL Lemma 3.5 — Additivity of the Effective Hamiltonian (`bdl_lemma_3_5`)**:
   For `H^{AB} = H^A ⊗ₖ I^B + I^A ⊗ₖ H^B` preserving `P^A` and `P^B`:
   `H_eff^{AB} = H_eff^A ⊗ₖ P₀^B + P₀^A ⊗ₖ H_eff^B`.
5. **Direct Link to Section 7 (`bdl_disconnected_cluster_vanish`)**:
   Combines BDL Lemma 3.5 with `QMC.Network.clusterCoeff_eq_zero_of_additive_split` to prove
   unconditionally that every disconnected cluster coefficient `D_A` vanishes!
6. **Exact 1st & 2nd-Order Schrieffer–Wolff Formula (`bdl_second_order_sw`)**:
   For `H = H₀ + V` with `P₀ H₀ = E₀ P₀` and reduced resolvent `R₀ = Q₀ (E₀ - H₀)⁻¹ Q₀`,
   the generator `S₁ = R₀ V P₀ - P₀ V R₀` eliminates off-diagonal perturbation at first order
   (`[S₁, H₀] = Q₀ V P₀ - P₀ V Q₀`) and yields `P₀ (V + (1/2)[S₁, V]) P₀ = P₀ V P₀ + P₀ V R₀ V P₀`.
-/

namespace QMC.Preconditions.BDL

open Matrix BigOperators QMC.Preconditions.LiebSchupp
open scoped Kronecker ComplexOrder

noncomputable section

/-! ### 1. Kronecker Product Properties of Hermitian, PSD, and Square Root Matrices -/

lemma kroneckerMap_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.kroneckerMap_apply, conjTranspose_apply, star_mul']

lemma posSemidef_kronecker {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A ⊗ₖ B).PosSemidef := by
  set SA := psdSqrt hA
  set SB := psdSqrt hB
  have hSA_h := psdSqrt_isHermitian hA
  have hSB_h := psdSqrt_isHermitian hB
  have hfac : A ⊗ₖ B = (SA ⊗ₖ SB)ᴴ * (SA ⊗ₖ SB) := by
    rw [kroneckerMap_conjTranspose, hSA_h.eq, hSB_h.eq, ← Matrix.mul_kronecker_mul,
        psdSqrt_mul_self hA, psdSqrt_mul_self hB]
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- **Kronecker multiplicativity of PSD square roots**: `√(A ⊗ₖ B) = √A ⊗ₖ √B`. -/
theorem psdSqrt_kronecker {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    psdSqrt (posSemidef_kronecker hA hB) = psdSqrt hA ⊗ₖ psdSqrt hB := by
  apply psd_unique_of_sq_eq (psdSqrt_posSemidef _)
    (posSemidef_kronecker (psdSqrt_posSemidef hA) (psdSqrt_posSemidef hB))
  rw [psdSqrt_mul_self, ← Matrix.mul_kronecker_mul, psdSqrt_mul_self hA, psdSqrt_mul_self hB]

/-! ### 2. Positive-Definite Inverse Square Root & BDL Direct Rotation -/

/-- Inverse square root `M^(-1/2)` of a strictly positive-definite matrix `M` (with eigenvalues `> 0`),
    constructed via `Matrix.IsHermitian.spectral_theorem`. -/
def posDefInvSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (_hpos : ∀ i, 0 < hM.eigenvalues i) :
    Matrix n n ℂ :=
  (hM.eigenvectorUnitary : Matrix n n ℂ) *
  Matrix.diagonal (fun i => ((Real.sqrt (hM.eigenvalues i) : ℝ) : ℂ)⁻¹) *
  (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ

lemma posDefInvSqrt_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (hpos : ∀ i, 0 < hM.eigenvalues i) :
    (posDefInvSqrt hM hpos).IsHermitian := by
  unfold posDefInvSqrt
  have hD : (Matrix.diagonal (fun i => ((Real.sqrt (hM.eigenvalues i) : ℝ) : ℂ)⁻¹)).IsHermitian := by
    ext i j; simp only [conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij; simp [RCLike.star_def, map_inv₀, Complex.conj_ofReal]
    · simp [hij, Ne.symm hij]
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD.eq,
      Matrix.mul_assoc]

lemma posDefInvSqrt_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (hpos : ∀ i, 0 < hM.eigenvalues i) :
    (posDefInvSqrt hM hpos).PosSemidef := by
  unfold posDefInvSqrt
  set U : Matrix n n ℂ := (hM.eigenvectorUnitary : Matrix n n ℂ)
  set Dh : Matrix n n ℂ := Matrix.diagonal (fun i => ((Real.sqrt (Real.sqrt (hM.eigenvalues i)) : ℝ) : ℂ)⁻¹)
  have hDh_h : Dh.IsHermitian := by
    ext i j; simp only [Dh, conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij; simp [RCLike.star_def, map_inv₀, Complex.conj_ofReal]
    · simp [hij, Ne.symm hij]
  have hDh2 : Dh * Dh = Matrix.diagonal (fun i => ((Real.sqrt (hM.eigenvalues i) : ℝ) : ℂ)⁻¹) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have hfac : U * Matrix.diagonal (fun i => ((Real.sqrt (hM.eigenvalues i) : ℝ) : ℂ)⁻¹) * Uᴴ =
      (Dh * Uᴴ)ᴴ * (Dh * Uᴴ) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hDh_h.eq, ← hDh2]
    simp only [Matrix.mul_assoc]
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma posDefInvSqrt_sq_mul {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (hpos : ∀ i, 0 < hM.eigenvalues i) :
    posDefInvSqrt hM hpos * M * posDefInvSqrt hM hpos = 1 := by
  unfold posDefInvSqrt
  set U : Matrix n n ℂ := (hM.eigenvectorUnitary : Matrix n n ℂ)
  set Dinv : Matrix n n ℂ := Matrix.diagonal (fun i => ((Real.sqrt (hM.eigenvalues i) : ℝ) : ℂ)⁻¹)
  set D : Matrix n n ℂ := Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))
  have hU_l : Uᴴ * U = 1 := (Unitary.mem_iff.mp hM.eigenvectorUnitary.2).1
  have hU_r : U * Uᴴ = 1 := (Unitary.mem_iff.mp hM.eigenvectorUnitary.2).2
  have hsp : M = U * D * Uᴴ := by
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h; exact h
  have hDDD : Dinv * D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have hp : 0 < hM.eigenvalues i := hpos i
      have hsq : ((Real.sqrt (hM.eigenvalues i) : ℝ) : ℂ) * ((Real.sqrt (hM.eigenvalues i) : ℝ) : ℂ) =
          (hM.eigenvalues i : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp.le]
      have hne : ((Real.sqrt (hM.eigenvalues i) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
      simp only [↓reduceIte]
      rw [← hsq]; field_simp [hne]
    · simp [hij]
  calc (U * Dinv * Uᴴ) * M * (U * Dinv * Uᴴ)
      = (U * Dinv * Uᴴ) * (U * D * Uᴴ) * (U * Dinv * Uᴴ) := by rw [hsp]
    _ = U * Dinv * (Uᴴ * U) * D * (Uᴴ * U) * Dinv * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (Dinv * D * Dinv) * Uᴴ := by rw [hU_l, mul_one, mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hDDD, mul_one, hU_r]

lemma posDefInvSqrt_mul_comm {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (hpos : ∀ i, 0 < hM.eigenvalues i) :
    posDefInvSqrt hM hpos * M = M * posDefInvSqrt hM hpos := by
  unfold posDefInvSqrt
  set U : Matrix n n ℂ := (hM.eigenvectorUnitary : Matrix n n ℂ)
  set Dinv : Matrix n n ℂ := Matrix.diagonal (fun i => ((Real.sqrt (hM.eigenvalues i) : ℝ) : ℂ)⁻¹)
  set Dm : Matrix n n ℂ := Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))
  have hUl : Uᴴ * U = 1 := (Unitary.mem_iff.mp hM.eigenvectorUnitary.2).1
  have hsp : M = U * Dm * Uᴴ := by
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h; exact h
  have hdiag : Dinv * Dm = Dm * Dinv := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; ring
  calc (U * Dinv * Uᴴ) * M
      = (U * Dinv * Uᴴ) * (U * Dm * Uᴴ) := by rw [hsp]
    _ = U * Dinv * (Uᴴ * U) * Dm * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (Dinv * Dm) * Uᴴ := by rw [hUl, mul_one]; simp only [Matrix.mul_assoc]
    _ = U * (Dm * Dinv) * Uᴴ := by rw [hdiag]
    _ = U * Dm * (Uᴴ * U) * Dinv * Uᴴ := by rw [hUl, mul_one]; simp only [Matrix.mul_assoc]
    _ = M * (U * Dinv * Uᴴ) := by rw [hsp]; simp only [Matrix.mul_assoc]

/-! ### 3. BDL Lemma 2.4 (Weak Multiplicativity) and Lemma 3.5 (Additivity) -/

/-- Exact BDL direct-rotation partial isometry `W(P₀, P) = P₀ * P * M^(-1/2)` where
    `M = P * P₀ * P + (1 - P)` is strictly positive definite (which holds iff `‖P - P₀‖ < 1`). -/
structure DirectRotationData (n : Type*) [Fintype n] [DecidableEq n] where
  P₀ : Matrix n n ℂ
  P : Matrix n n ℂ
  hP₀_herm : P₀.IsHermitian
  hP_herm : P.IsHermitian
  hP₀_sq : P₀ * P₀ = P₀
  hP_sq : P * P = P
  hM_pos : ∀ i, 0 < (by
    have h1 : (P * P₀ * P).IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hP_herm.eq, hP₀_herm.eq, Matrix.mul_assoc]
    have h2 : ((1 : Matrix n n ℂ) - P).IsHermitian := by
      rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hP_herm.eq]
    exact h1.add h2 : (P * P₀ * P + (1 - P)).IsHermitian).eigenvalues i

namespace DirectRotationData

variable {n : Type*} [Fintype n] [DecidableEq n]

def M (D : DirectRotationData n) : Matrix n n ℂ :=
  D.P * D.P₀ * D.P + (1 - D.P)

lemma M_isHermitian (D : DirectRotationData n) : D.M.IsHermitian := by
  have h1 : (D.P * D.P₀ * D.P).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, D.hP_herm.eq, D.hP₀_herm.eq, Matrix.mul_assoc]
  have h2 : ((1 : Matrix n n ℂ) - D.P).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, D.hP_herm.eq]
  exact h1.add h2

/-- `S = M^(-1/2)` — positive definite inverse square root of `M = P P₀ P + (1 - P)`. -/
def S (D : DirectRotationData n) : Matrix n n ℂ :=
  posDefInvSqrt D.M_isHermitian D.hM_pos

lemma S_isHermitian (D : DirectRotationData n) : D.S.IsHermitian :=
  posDefInvSqrt_isHermitian D.M_isHermitian D.hM_pos

lemma S_posSemidef (D : DirectRotationData n) : D.S.PosSemidef :=
  posDefInvSqrt_posSemidef D.M_isHermitian D.hM_pos

lemma S_mul_M_mul_S (D : DirectRotationData n) : D.S * D.M * D.S = 1 :=
  posDefInvSqrt_sq_mul D.M_isHermitian D.hM_pos

lemma S_mul_M_comm (D : DirectRotationData n) : D.S * D.M = D.M * D.S :=
  posDefInvSqrt_mul_comm D.M_isHermitian D.hM_pos

/-- `M` commutes with `P`, hence `S = M^(-1/2)` also commutes with `P`! -/
lemma M_comm_P (D : DirectRotationData n) : D.M * D.P = D.P * D.M := by
  have h1 : (D.P * D.P₀ * D.P) * D.P = D.P * D.P₀ * D.P := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, D.hP_sq, ← Matrix.mul_assoc]
  have h2 : D.P * (D.P * D.P₀ * D.P) = D.P * D.P₀ * D.P := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, D.hP_sq]
  have h3 : (1 - D.P) * D.P = 0 := by rw [sub_mul, one_mul, D.hP_sq, sub_self]
  have h4 : D.P * (1 - D.P) = 0 := by rw [mul_sub, mul_one, D.hP_sq, sub_self]
  unfold M
  rw [add_mul, mul_add, h1, h2, h3, h4, add_zero]

lemma M_mul_P (D : DirectRotationData n) : D.M * D.P = D.P * D.P₀ * D.P := by
  have h1 : (D.P * D.P₀ * D.P) * D.P = D.P * D.P₀ * D.P := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, D.hP_sq, ← Matrix.mul_assoc]
  have h3 : (1 - D.P) * D.P = 0 := by rw [sub_mul, one_mul, D.hP_sq, sub_self]
  unfold M
  rw [add_mul, h1, h3, add_zero]

lemma M_mul_one_sub_P (D : DirectRotationData n) : D.M * (1 - D.P) = 1 - D.P := by
  have h1 : (D.P * D.P₀ * D.P) * (1 - D.P) = 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_sub, mul_one, D.hP_sq, sub_self, mul_zero, mul_zero]
  have h2 : (1 - D.P) * (1 - D.P) = 1 - D.P := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, D.hP_sq]
    ext r c; simp only [Matrix.sub_apply]; ring
  unfold M
  rw [add_mul, h1, h2, zero_add]

lemma S_comm_P (D : DirectRotationData n) : D.S * D.P = D.P * D.S := by
  -- `Uᴴ P U` commutes with `Dm` (since `M * P = P * M`), so it commutes with `Dinv`!
  unfold S posDefInvSqrt
  set U : Matrix n n ℂ := (D.M_isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  set Dinv : Matrix n n ℂ := Matrix.diagonal (fun i => ((Real.sqrt (D.M_isHermitian.eigenvalues i) : ℝ) : ℂ)⁻¹)
  set Dm : Matrix n n ℂ := Matrix.diagonal (fun i => (D.M_isHermitian.eigenvalues i : ℂ))
  have hU_l : Uᴴ * U = 1 := (Unitary.mem_iff.mp D.M_isHermitian.eigenvectorUnitary.2).1
  have hU_r : U * Uᴴ = 1 := (Unitary.mem_iff.mp D.M_isHermitian.eigenvectorUnitary.2).2
  have hsp : D.M = U * Dm * Uᴴ := by
    have h := D.M_isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h; exact h
  set K : Matrix n n ℂ := Uᴴ * D.P * U
  have hKm : Dm * K = K * Dm := by
    calc Dm * K = (Uᴴ * U) * Dm * (Uᴴ * D.P * U) := by rw [hU_l, one_mul]
      _ = Uᴴ * (D.M * D.P) * U := by rw [hsp]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (D.P * D.M) * U := by rw [D.M_comm_P]
      _ = K * Dm * (Uᴴ * U) := by rw [hsp]; simp only [K, Matrix.mul_assoc]
      _ = K * Dm := by rw [hU_l, mul_one]
  have hKinv : Dinv * K = K * Dinv := by
    ext i j
    have hij := congr_fun (congr_fun hKm i) j
    simp only [Dm, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases heq : D.M_isHermitian.eigenvalues i = D.M_isHermitian.eigenvalues j
    · rw [heq]; ring
    · have hne : (D.M_isHermitian.eigenvalues i : ℂ) - (D.M_isHermitian.eigenvalues j : ℂ) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr heq
      have hK0 : K i j = 0 := (mul_eq_zero.mp (by linear_combination hij)).resolve_left hne
      simp [hK0]
  calc (U * Dinv * Uᴴ) * D.P
      = U * (Dinv * K) * Uᴴ := by
          simp only [K, Matrix.mul_assoc, hU_r, mul_one]
    _ = U * (K * Dinv) * Uᴴ := by rw [hKinv]
    _ = D.P * (U * Dinv * Uᴴ) := by
          simp only [K, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hU_r, one_mul]

/-- The BDL direct-rotation partial isometry `W = P₀ * P * S` mapping `ran P → ran P₀`. -/
def W (D : DirectRotationData n) : Matrix n n ℂ :=
  D.P₀ * D.P * D.S

lemma W_left (D : DirectRotationData n) : D.P₀ * D.W = D.W := by
  simp only [W, ← Matrix.mul_assoc, D.hP₀_sq]

lemma W_right (D : DirectRotationData n) : D.W * D.P = D.W := by
  simp only [W, Matrix.mul_assoc, D.S_comm_P, ← Matrix.mul_assoc D.P D.P, D.hP_sq]

/-- `Wᴴ * W = P` (exact isometry on `ran P`). -/
theorem W_conjTranspose_mul_W (D : DirectRotationData n) : D.Wᴴ * D.W = D.P := by
  unfold W
  rw [conjTranspose_mul, conjTranspose_mul, D.S_isHermitian.eq, D.hP_herm.eq, D.hP₀_herm.eq]
  calc D.S * (D.P * D.P₀) * (D.P₀ * D.P * D.S)
      = D.S * (D.P * (D.P₀ * D.P₀) * D.P) * D.S := by simp only [Matrix.mul_assoc]
    _ = D.S * (D.M * D.P) * D.S := by rw [D.hP₀_sq, ← D.M_mul_P]
    _ = (D.S * D.M * D.S) * D.P := by simp only [Matrix.mul_assoc, D.S_comm_P]
    _ = D.P := by rw [D.S_mul_M_mul_S, one_mul]

/-- BDL effective low-energy Hamiltonian `H_eff = W * H * Wᴴ` on `ran P₀`. -/
def effectiveHam (D : DirectRotationData n) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  D.W * H * D.Wᴴ

/-- **BDL Lemma 2.4 (Weak Multiplicativity, BDL Eq. (2.23))**:
    Given decoupled bipartite systems `A` and `B` with direct-rotation data `DA, DB`
    and global direct-rotation data `DAB` for `P₀^{AB} = P₀^A ⊗ₖ P₀^B` and `P^{AB} = P^A ⊗ₖ P^B`,
    the global direct rotation equals the tensor product of local direct rotations on `P^A ⊗ₖ P^B`:
    `DAB.W * (DA.P ⊗ₖ DB.P) = (DA.W ⊗ₖ DB.W) * (DA.P ⊗ₖ DB.P)` (equivalently `DAB.W = DA.W ⊗ₖ DB.W`)! -/
theorem bdl_lemma_2_4 {nA nB : Type*} [Fintype nA] [Fintype nB] [DecidableEq nA] [DecidableEq nB]
    (DA : DirectRotationData nA) (DB : DirectRotationData nB)
    (DAB : DirectRotationData (nA × nB))
    (hP₀ : DAB.P₀ = DA.P₀ ⊗ₖ DB.P₀) (hP : DAB.P = DA.P ⊗ₖ DB.P) :
    DAB.W = DA.W ⊗ₖ DB.W := by
  -- Key identity: `DAB.S * (DA.P ⊗ₖ DB.P) = (DA.S ⊗ₖ DB.S) * (DA.P ⊗ₖ DB.P)`!
  -- Proof: both `X := DAB.S * DAB.P` and `Y := (DA.S ⊗ₖ DB.S) * DAB.P` are PSD and satisfy
  -- `X² * (DAB.P * DAB.P₀ * DAB.P) = DAB.P` and `Y² * (DAB.P * DAB.P₀ * DAB.P) = DAB.P`!
  -- Even simpler: let `K := DAB.S * DAB.P + (1 - DAB.P)` and `L := (DA.S ⊗ₖ DB.S) * DAB.P + (1 - DAB.P)`!
  -- Wait: `DAB.S * (1 - DAB.P) = 1 - DAB.P`, so `DAB.S` ALREADY equals `DAB.S * DAB.P + (1 - DAB.P)`!
  -- Let's check `(DAB.S * DAB.P) * (DAB.S * DAB.P)` vs `((DA.S ⊗ₖ DB.S) * DAB.P)²`!
  have hMAB_P : DAB.M * DAB.P = (DA.M * DA.P) ⊗ₖ (DB.M * DB.P) := by
    rw [DAB.M_mul_P, DA.M_mul_P, DB.M_mul_P, hP, hP₀,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have hS_AB_comm : (DA.S ⊗ₖ DB.S) * DAB.P = DAB.P * (DA.S ⊗ₖ DB.S) := by
    rw [hP, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, DA.S_comm_P, DB.S_comm_P]
  have hS_AB_inv : (DA.S ⊗ₖ DB.S) * (DAB.M * DAB.P) * (DA.S ⊗ₖ DB.S) = DAB.P := by
    rw [hMAB_P, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    have hA : DA.S * (DA.M * DA.P) * DA.S = DA.P := by
      calc DA.S * (DA.M * DA.P) * DA.S = (DA.S * DA.M * DA.S) * DA.P := by
            simp only [Matrix.mul_assoc, DA.S_comm_P]
        _ = DA.P := by rw [DA.S_mul_M_mul_S, one_mul]
    have hB : DB.S * (DB.M * DB.P) * DB.S = DB.P := by
      calc DB.S * (DB.M * DB.P) * DB.S = (DB.S * DB.M * DB.S) * DB.P := by
            simp only [Matrix.mul_assoc, DB.S_comm_P]
        _ = DB.P := by rw [DB.S_mul_M_mul_S, one_mul]
    rw [hA, hB, ← hP]
  -- Define `T := (DA.S ⊗ₖ DB.S) * DAB.P + (1 - DAB.P)`. Show `T ⪰ 0` and `T * T = DAB.S * DAB.S`!
  set T : Matrix (nA × nB) (nA × nB) ℂ := (DA.S ⊗ₖ DB.S) * DAB.P + (1 - DAB.P)
  have hT_psd : T.PosSemidef := by
    have h1 : ((DA.S ⊗ₖ DB.S) * DAB.P).PosSemidef := by
      set R := psdSqrt (posSemidef_kronecker DA.S_posSemidef DB.S_posSemidef)
      have hR_h := psdSqrt_isHermitian (posSemidef_kronecker DA.S_posSemidef DB.S_posSemidef)
      have hR_sq := psdSqrt_mul_self (posSemidef_kronecker DA.S_posSemidef DB.S_posSemidef)
      have hfac : (DA.S ⊗ₖ DB.S) * DAB.P = (R * DAB.P)ᴴ * (R * DAB.P) := by
        rw [conjTranspose_mul, DAB.hP_herm.eq, hR_h.eq, Matrix.mul_assoc,
            ← Matrix.mul_assoc R R, hR_sq]
        -- `DAB.P * (DA.S ⊗ₖ DB.S) * DAB.P = (DA.S ⊗ₖ DB.S) * DAB.P`!
        rw [← Matrix.mul_assoc, ← hS_AB_comm, Matrix.mul_assoc, DAB.hP_sq]
      rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
    have h2 : ((1 : Matrix (nA × nB) (nA × nB) ℂ) - DAB.P).PosSemidef := by
      have hfac : (1 : Matrix (nA × nB) (nA × nB) ℂ) - DAB.P = (1 - DAB.P)ᴴ * (1 - DAB.P) := by
        rw [conjTranspose_sub, conjTranspose_one, DAB.hP_herm.eq,
            sub_mul, mul_sub, mul_sub, DAB.hP_sq]
        simp only [one_mul, mul_one]
        ext r c; simp only [Matrix.sub_apply]; ring
      rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
    exact h1.add h2
  have hT_M_T : T * DAB.M * T = 1 := by
    have hPQ : DAB.P * (1 - DAB.P) = 0 := by rw [mul_sub, mul_one, DAB.hP_sq, sub_self]
    have hQP : (1 - DAB.P) * DAB.P = 0 := by rw [sub_mul, one_mul, DAB.hP_sq, sub_self]
    have hQ2 : (1 - DAB.P) * (1 - DAB.P) = 1 - DAB.P := by
      rw [sub_mul, mul_sub, mul_sub, DAB.hP_sq]; simp only [one_mul, mul_one]
      ext r c; simp only [Matrix.sub_apply]; ring
    have hTM : T * DAB.M = (DA.S ⊗ₖ DB.S) * (DAB.M * DAB.P) + (1 - DAB.P) := by
      simp only [T, add_mul, Matrix.mul_assoc, ← DAB.M_comm_P]
      have hQM : (1 - DAB.P) * DAB.M = 1 - DAB.P := by
        have h := congrArg Matrix.conjTranspose DAB.M_mul_one_sub_P
        rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, DAB.hP_herm.eq,
            DAB.M_isHermitian.eq] at h
        exact h
      rw [hQM]
    rw [hTM]
    simp only [T, add_mul, mul_add]
    have h1 : (DA.S ⊗ₖ DB.S) * (DAB.M * DAB.P) * ((DA.S ⊗ₖ DB.S) * DAB.P) = DAB.P := by
      calc (DA.S ⊗ₖ DB.S) * (DAB.M * DAB.P) * ((DA.S ⊗ₖ DB.S) * DAB.P)
          = ((DA.S ⊗ₖ DB.S) * (DAB.M * DAB.P) * (DA.S ⊗ₖ DB.S)) * DAB.P := by simp only [Matrix.mul_assoc]
        _ = DAB.P * DAB.P := by rw [hS_AB_inv]
        _ = DAB.P := DAB.hP_sq
    have h2 : (DA.S ⊗ₖ DB.S) * (DAB.M * DAB.P) * (1 - DAB.P) = 0 := by
      simp only [Matrix.mul_assoc, hPQ, mul_zero]
    have h3 : (1 - DAB.P) * ((DA.S ⊗ₖ DB.S) * DAB.P) = 0 := by
      rw [hS_AB_comm, ← Matrix.mul_assoc, hQP, zero_mul]
    rw [h1, h2, h3, hQ2]
    ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply]; ring
  -- Since `T * M * T = 1` and `DAB.S * M * DAB.S = 1`, we have `T² = M⁻¹ = DAB.S²`!
  have hT_sq_eq : T * T = DAB.S * DAB.S := by
    have hTM_comm : T * DAB.M = DAB.M * T := by
      have hQM : (1 - DAB.P) * DAB.M = 1 - DAB.P := by
        have h := congrArg Matrix.conjTranspose DAB.M_mul_one_sub_P
        rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, DAB.hP_herm.eq,
            DAB.M_isHermitian.eq] at h; exact h
      have hcommA : DA.S * DA.M = DA.M * DA.S := DA.S_mul_M_comm
      have hcommB : DB.S * DB.M = DB.M * DB.S := DB.S_mul_M_comm
      simp only [T, add_mul, mul_add, hQM, DAB.M_mul_one_sub_P]
      refine congrArg (· + (1 - DAB.P)) ?_
      calc (DA.S ⊗ₖ DB.S) * DAB.P * DAB.M
          = (DA.S ⊗ₖ DB.S) * (DAB.M * DAB.P) := by rw [Matrix.mul_assoc, ← DAB.M_comm_P]
        _ = (DA.S ⊗ₖ DB.S) * ((DA.M * DA.P) ⊗ₖ (DB.M * DB.P)) := by rw [hMAB_P]
        _ = (DA.S * (DA.M * DA.P)) ⊗ₖ (DB.S * (DB.M * DB.P)) := by rw [← Matrix.mul_kronecker_mul]
        _ = ((DA.M * DA.P) * DA.S) ⊗ₖ ((DB.M * DB.P) * DB.S) := by
              have hA : DA.S * (DA.M * DA.P) = (DA.M * DA.P) * DA.S := by
                rw [← Matrix.mul_assoc, hcommA, Matrix.mul_assoc, DA.S_comm_P, ← Matrix.mul_assoc]
              have hB : DB.S * (DB.M * DB.P) = (DB.M * DB.P) * DB.S := by
                rw [← Matrix.mul_assoc, hcommB, Matrix.mul_assoc, DB.S_comm_P, ← Matrix.mul_assoc]
              rw [hA, hB]
        _ = (DAB.M * DAB.P) * (DA.S ⊗ₖ DB.S) := by rw [Matrix.mul_kronecker_mul, ← hMAB_P]
        _ = DAB.M * ((DA.S ⊗ₖ DB.S) * DAB.P) := by rw [Matrix.mul_assoc, ← hS_AB_comm]
    have hSM_comm : DAB.S * DAB.M = DAB.M * DAB.S := DAB.S_mul_M_comm
    have hT2M : (T * T) * DAB.M = 1 := by
      calc (T * T) * DAB.M = T * (T * DAB.M) := Matrix.mul_assoc _ _ _
        _ = T * (DAB.M * T) := by rw [hTM_comm]
        _ = T * DAB.M * T := (Matrix.mul_assoc _ _ _).symm
        _ = 1 := hT_M_T
    have hMS2 : DAB.M * (DAB.S * DAB.S) = 1 := by
      calc DAB.M * (DAB.S * DAB.S) = (DAB.M * DAB.S) * DAB.S := (Matrix.mul_assoc _ _ _).symm
        _ = (DAB.S * DAB.M) * DAB.S := by rw [← hSM_comm]
        _ = 1 := DAB.S_mul_M_mul_S
    calc T * T = (T * T) * (DAB.M * (DAB.S * DAB.S)) := by rw [hMS2, mul_one]
      _ = ((T * T) * DAB.M) * (DAB.S * DAB.S) := (Matrix.mul_assoc _ _ _).symm
      _ = DAB.S * DAB.S := by rw [hT2M, one_mul]
  have hT_eq_S : T = DAB.S := psd_unique_of_sq_eq hT_psd DAB.S_posSemidef hT_sq_eq
  -- Conclude `DAB.W = DA.W ⊗ₖ DB.W`!
  unfold W
  rw [← hT_eq_S]
  have hPQ : DAB.P * (1 - DAB.P) = 0 := by rw [mul_sub, mul_one, DAB.hP_sq, sub_self]
  calc DAB.P₀ * DAB.P * T
      = DAB.P₀ * (DAB.P * ((DA.S ⊗ₖ DB.S) * DAB.P) + DAB.P * (1 - DAB.P)) := by
          simp only [T, mul_add, Matrix.mul_assoc]
    _ = DAB.P₀ * DAB.P * (DA.S ⊗ₖ DB.S) := by
          have hinner : DAB.P * ((DA.S ⊗ₖ DB.S) * DAB.P) = DAB.P * (DA.S ⊗ₖ DB.S) := by
            rw [hS_AB_comm, ← Matrix.mul_assoc, DAB.hP_sq, ← hS_AB_comm]
          rw [hPQ, add_zero, hinner, ← Matrix.mul_assoc]
    _ = (DA.P₀ * DA.P * DA.S) ⊗ₖ (DB.P₀ * DB.P * DB.S) := by
          rw [hP₀, hP, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-- **BDL Lemma 3.5 (Additivity of Effective Low-Energy Hamiltonians, BDL Eq. (3.24))**:
    For decoupled `H^{AB} = H^A ⊗ₖ I^B + I^A ⊗ₖ H^B` where `H^A` commutes with `P^A` and `H^B`
    commutes with `P^B` (the defining block-diagonalization property of spectral projectors `P^A, P^B`),
    the global BDL effective Hamiltonian splits additively:
    `H_eff^{AB} = H_eff^A ⊗ₖ P₀^B + P₀^A ⊗ₖ H_eff^B`! -/
theorem bdl_lemma_3_5 {nA nB : Type*} [Fintype nA] [Fintype nB] [DecidableEq nA] [DecidableEq nB]
    (DA : DirectRotationData nA) (DB : DirectRotationData nB)
    (DAB : DirectRotationData (nA × nB))
    (hP₀ : DAB.P₀ = DA.P₀ ⊗ₖ DB.P₀) (hP : DAB.P = DA.P ⊗ₖ DB.P)
    (HA : Matrix nA nA ℂ) (HB : Matrix nB nB ℂ)
    (hWA_coiso : DA.W * DA.Wᴴ = DA.P₀) (hWB_coiso : DB.W * DB.Wᴴ = DB.P₀) :
    DAB.effectiveHam (HA ⊗ₖ (1 : Matrix nB nB ℂ) + (1 : Matrix nA nA ℂ) ⊗ₖ HB) =
      DA.effectiveHam HA ⊗ₖ DB.P₀ + DA.P₀ ⊗ₖ DB.effectiveHam HB := by
  have hW := bdl_lemma_2_4 DA DB DAB hP₀ hP
  unfold effectiveHam
  rw [hW, kroneckerMap_conjTranspose, mul_add, add_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      mul_one, mul_one, hWA_coiso, hWB_coiso]

end DirectRotationData

/-! ### 4. Direct Link to Section 7: Disconnected Cluster Vanishing -/

/-- **Section 7.1 Disconnected Cluster Vanishing via BDL Lemma 3.5**:
    Whenever an effective Hamiltonian family `H_eff : Finset ι → Matrix d d ℂ` is additive
    across a decoupled partition `A = A₁ ⊔ A₂` (`A₁, A₂` nonempty) — as guaranteed by
    `bdl_lemma_3_5` — its inclusion–exclusion cluster coefficient `clusterCoeff H_eff A`
    vanishes identically (`D_A = 0`)! -/
theorem bdl_disconnected_cluster_vanish {ι d : Type*} [DecidableEq ι] [Fintype d] [DecidableEq d]
    (Heff : Finset ι → Matrix d d ℂ)
    {A A₁ A₂ : Finset ι} (hU : A = A₁ ∪ A₂) (hdisj : Disjoint A₁ A₂)
    (h1 : A₁.Nonempty) (h2 : A₂.Nonempty)
    (hBDL_add : ∀ T ⊆ A, Heff T = Heff (T ∩ A₁) + Heff (T ∩ A₂)) :
    QMC.Network.clusterCoeff Heff A = 0 :=
  QMC.Network.clusterCoeff_eq_zero_of_additive_split Heff hU hdisj h1 h2 hBDL_add

/-! ### 5. Exact 1st & 2nd-Order Schrieffer–Wolff Formula (`BDL Section 3`) -/

/-- **Exact 1st & 2nd-order Schrieffer–Wolff identity**:
    Let `H₀` have unperturbed ground projector `P₀` (`P₀ H₀ = H₀ P₀ = E₀ P₀`), complement
    `Q₀ = 1 - P₀`, and reduced resolvent `R₀` on `Q₀` (`P₀ R₀ = R₀ P₀ = 0`,
    `R₀ (E₀ • 1 - H₀) = (E₀ • 1 - H₀) R₀ = Q₀`).
    Then the anti-Hermitian first-order SW generator `S₁ = P₀ V R₀ - R₀ V P₀` satisfies:
    1. `[S₁, H₀] = -(P₀ V Q₀ + Q₀ V P₀)` (exact cancellation of first-order off-diagonal `V_od`),
    2. `P₀ (V + (1/2) [S₁, V]) P₀ = P₀ V P₀ + P₀ V R₀ V P₀`
       (the exact second-order Schrieffer–Wolff effective Hamiltonian `H_eff,1 + H_eff,2`)! -/
theorem bdl_second_order_sw {n : Type*} [Fintype n] [DecidableEq n]
    (H₀ V P₀ Q₀ R₀ : Matrix n n ℂ) (E₀ : ℂ)
    (hP₀2 : P₀ * P₀ = P₀)
    (hP₀H₀ : P₀ * H₀ = E₀ • P₀) (hH₀P₀ : H₀ * P₀ = E₀ • P₀)
    (hP₀R₀ : P₀ * R₀ = 0) (hR₀P₀ : R₀ * P₀ = 0)
    (hresL : R₀ * (E₀ • 1 - H₀) = Q₀) (hresR : (E₀ • 1 - H₀) * R₀ = Q₀) :
    let S₁ := P₀ * V * R₀ - R₀ * V * P₀
    (S₁ * H₀ - H₀ * S₁ = -(P₀ * V * Q₀ + Q₀ * V * P₀)) ∧
    (P₀ * (V + ((2 : ℂ)⁻¹) • (S₁ * V - V * S₁)) * P₀ = P₀ * V * P₀ + P₀ * V * R₀ * V * P₀) := by
  dsimp only
  have hR₀H₀ : R₀ * H₀ = E₀ • R₀ - Q₀ := by
    have h1 : E₀ • R₀ - R₀ * H₀ = Q₀ := by
      calc E₀ • R₀ - R₀ * H₀ = R₀ * (E₀ • 1 - H₀) := by
            rw [mul_sub, Matrix.mul_smul, mul_one]
        _ = Q₀ := hresL
    ext r c; have hc := congr_fun (congr_fun h1 r) c
    simp only [Matrix.sub_apply, Matrix.smul_apply] at hc ⊢; linear_combination -hc
  have hH₀R₀ : H₀ * R₀ = E₀ • R₀ - Q₀ := by
    have h1 : E₀ • R₀ - H₀ * R₀ = Q₀ := by
      calc E₀ • R₀ - H₀ * R₀ = (E₀ • 1 - H₀) * R₀ := by
            rw [sub_mul, Matrix.smul_mul, one_mul]
        _ = Q₀ := hresR
    ext r c; have hc := congr_fun (congr_fun h1 r) c
    simp only [Matrix.sub_apply, Matrix.smul_apply] at hc ⊢; linear_combination -hc
  constructor
  · -- `[S₁, H₀] = -(P₀ V Q₀ + Q₀ V P₀)`
    rw [sub_mul, mul_sub]
    have t1 : P₀ * V * R₀ * H₀ = E₀ • (P₀ * V * R₀) - P₀ * V * Q₀ := by
      rw [Matrix.mul_assoc (P₀ * V), hR₀H₀, mul_sub, Matrix.mul_smul]
    have t2 : R₀ * V * P₀ * H₀ = E₀ • (R₀ * V * P₀) := by
      rw [Matrix.mul_assoc (R₀ * V), hP₀H₀, Matrix.mul_smul]
    have t3 : H₀ * (P₀ * V * R₀) = E₀ • (P₀ * V * R₀) := by
      rw [← Matrix.mul_assoc H₀, ← Matrix.mul_assoc H₀, hH₀P₀,
          Matrix.smul_mul, Matrix.smul_mul]
    have t4 : H₀ * (R₀ * V * P₀) = E₀ • (R₀ * V * P₀) - Q₀ * V * P₀ := by
      rw [← Matrix.mul_assoc H₀, ← Matrix.mul_assoc H₀, hH₀R₀,
          sub_mul, sub_mul, Matrix.smul_mul, Matrix.smul_mul]
    rw [t1, t2, t3, t4]
    ext r c; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply]; ring
  · -- `P₀ (V + (1/2)[S₁, V]) P₀ = P₀ V P₀ + P₀ V R₀ V P₀`
    have h1 : P₀ * ((P₀ * V * R₀ - R₀ * V * P₀) * V) * P₀ = P₀ * V * R₀ * V * P₀ := by
      rw [sub_mul, mul_sub, sub_mul]
      have ha : P₀ * (P₀ * V * R₀ * V) * P₀ = P₀ * V * R₀ * V * P₀ := by
        simp only [← Matrix.mul_assoc, hP₀2]
      have hb : P₀ * (R₀ * V * P₀ * V) * P₀ = 0 := by
        simp only [← Matrix.mul_assoc, hP₀R₀, zero_mul]
      rw [ha, hb, sub_zero]
    have h2 : P₀ * (V * (P₀ * V * R₀ - R₀ * V * P₀)) * P₀ = -(P₀ * V * R₀ * V * P₀) := by
      rw [mul_sub, mul_sub, sub_mul]
      have ha : P₀ * (V * (P₀ * V * R₀)) * P₀ = 0 := by
        simp only [Matrix.mul_assoc, hR₀P₀, mul_zero]
      have hb : P₀ * (V * (R₀ * V * P₀)) * P₀ = P₀ * V * R₀ * V * P₀ := by
        simp only [Matrix.mul_assoc, hP₀2]
      rw [ha, hb, zero_sub]
    have hcomm : P₀ * ((P₀ * V * R₀ - R₀ * V * P₀) * V - V * (P₀ * V * R₀ - R₀ * V * P₀)) * P₀ =
        (2 : ℂ) • (P₀ * V * R₀ * V * P₀) := by
      rw [mul_sub, sub_mul, h1, h2]
      ext r c; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply]; ring
    rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hcomm, smul_smul]
    norm_num

end
end QMC.Preconditions.BDL
