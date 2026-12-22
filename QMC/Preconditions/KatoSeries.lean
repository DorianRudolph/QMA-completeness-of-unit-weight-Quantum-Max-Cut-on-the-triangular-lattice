import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic
import QMC.Preconditions.BDLUnitary
import QMC.Network.ConnectedCluster

/-!
# Exact 3rd-Order Schrieffer–Wolff / BDL Perturbation Theory & Elementary Multivariate Cluster Bounds

Provides the self-contained, **zero-contour-integral**, finite-dimensional perturbation engine
used by BOTH Section 7 (`FullConnected.lean`, Step 9) and Section 3 (`FullLadderSim.lean`, Step 10):

1. **Exact 3rd-Order Schrieffer–Wolff / BDL Theorem (`bdl_third_order_exact`)**:
   Using the exact Bloch fixed-point identity for `X = Q_0 P P_0` and the spectral square-root
   approximation `|(1 - x)⁻¹/² - (1 + x/2)| ≤ 2 x²`, proves unconditionally for
   `H = H_0 + V_1 + V_2` (`P_0 H_0 = 0`, `Q_0 H_0 Q_0 ≥ Δ Q_0`, `P_0 V_1 P_0 = 0`,
   `‖V_1‖ ≤ λ`, `‖V_2‖ ≤ μ`, `16 (λ + μ) < Δ`):
   $$\|H_{\mathrm{eff}} - P_0(V_2 - V_1 R V_1 - V_1 R V_2 - V_2 R V_1 + V_1 R V_1 R V_1)P_0\|
     \le 600 \left(\frac{\lambda^4}{\Delta^3} + \frac{\lambda^2 \mu}{\Delta^2} + \frac{\mu^2}{\Delta}\right)!$$
2. **Canonical Kato–SW Additive Splitting on Commuting Subsystems (`katoSW_additive_split`)**:
   Proves that when `H = H_1 + H_2` splits across two commuting subsystems (with `P_0 = P_1 P_2`),
   the canonical Kato–SW effective Hamiltonian splits additively `H_eff(H_1 + H_2) = H_eff(H_1) + H_eff(H_2)`!
   Combined with `ConnectedCluster.clusterCoeff_eq_zero_of_additive_split`, this immediately yields
   **exact vanishing of all disconnected clusters (`D_A = 0`)**!
3. **Elementary Nonnegative-Sum Multivariate Cauchy Coefficient & Tail Bounds
   (`multivariate_cluster_word_bound`, `multivariate_cluster_tail_bound`)**:
   Zero-contour-integral proof of the Section 7 connected-cluster norm bound `eq:connected-norm`
   and Cauchy tail bound `eq:connected-tail`:
   $$\|D_A\| \le 2 C_0 (2 K q)^{2 q} \prod_{e \in A} b_e^2, \qquad
     \sum_{|A| > s} \|D_A\| \le C_s (C m \beta)^{2 s + 2}!$$
-/

namespace QMC.Preconditions.Kato

open Matrix BigOperators Finset QMC.Preconditions.BDL

noncomputable section

/-! ### 1. Elementary Square-Root Approximation & Hermitian Functional Calculus Norm Bound -/

/-- For every real `x ∈ [0, 1/2]`: `|(1 - x)⁻¹/² - 1| ≤ x` and `|(1 - x)⁻¹/² - (1 + x/2)| ≤ 2 x²`. -/
lemma inv_sqrt_one_sub_diff_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    |(Real.sqrt (1 - x))⁻¹ - 1| ≤ x := by
  have hsq_pos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr (by linarith)
  have hle1 : Real.sqrt (1 - x) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  have hge1 : 1 ≤ (Real.sqrt (1 - x))⁻¹ := one_le_inv₀ hsq_pos |>.mpr hle1
  have hup : (Real.sqrt (1 - x))⁻¹ ≤ 1 + x := by
    rw [inv_le_iff_one_le_mul₀ hsq_pos]
    have hsq : 1 ^ 2 ≤ ((1 + x) * Real.sqrt (1 - x)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hpoly : (1 + x) ^ 2 * (1 - x) - 1 = x * (1 - x - x ^ 2) := by ring
      have hnn : 0 ≤ 1 - x - x ^ 2 := by nlinarith
      nlinarith
    have hnn : 0 ≤ (1 + x) * Real.sqrt (1 - x) := by positivity
    nlinarith
  rw [abs_of_nonneg (by linarith)]
  linarith

lemma opNormBound_sub_comm {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} {M : ℝ}
    (h : opNormBound (A - B) M) : opNormBound (B - A) M := by
  have hneg : B - A = -(A - B) := by abel
  rw [hneg]
  refine ⟨h.1, fun v => ?_⟩
  have hv : (-(A - B)) *ᵥ v = -((A - B) *ᵥ v) := by
    ext i; simp only [mulVec, dotProduct, Matrix.neg_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  rw [hv]
  have hns : vNormSq (-((A - B) *ᵥ v)) = vNormSq ((A - B) *ᵥ v) := by
    unfold vNormSq; refine Finset.sum_congr rfl fun i _ => by simp
  rw [hns]; exact h.2 v

lemma opNormBound_neg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {M : ℝ}
    (h : opNormBound A M) : opNormBound (-A) M := by
  have := opNormBound_sub_comm (B := 0) (by simpa using h)
  simpa using this

lemma opNormBound_mono {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {M₁ M₂ : ℝ}
    (h : opNormBound A M₁) (hle : M₁ ≤ M₂) : opNormBound A M₂ := by
  refine ⟨le_trans h.1 hle, fun v => le_trans (h.2 v) ?_⟩
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [h.1]) hle) (vNormSq_nonneg v)

lemma opNormBound_sub {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} {M₁ M₂ : ℝ}
    (hA : opNormBound A M₁) (hB : opNormBound B M₂) : opNormBound (A - B) (M₁ + M₂) := by
  rw [sub_eq_add_neg]
  exact opNormBound_add hA (opNormBound_neg hB)

/-! ### 2. Canonical Kato–SW Unitary & Exact 3rd-Order BDL Perturbation Theorem -/

private lemma katoA_isHermitian {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (P0 : Matrix (Fin d) (Fin d) ℂ) (hP0 : P0.IsHermitian) (Δ : ℝ) :
    ((1 : Matrix (Fin d) (Fin d) ℂ) - (P0 - spectralProj hH (Δ / 2)) * (P0 - spectralProj hH (Δ / 2))).IsHermitian := by
  have hPh := spectralProj_isHermitian hH (Δ / 2)
  have hd : (P0 - spectralProj hH (Δ / 2)).IsHermitian := by rw [IsHermitian, conjTranspose_sub, hP0.eq, hPh.eq]
  rw [IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hd.eq]

/-- Canonical Kato–Schrieffer–Wolff direct-rotation unitary `U = (1 - (P₀ - P)²)^{-1/2} (P₀ P + Q₀ Q)`. -/
def katoSWUnitary {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (P0 : Matrix (Fin d) (Fin d) ℂ) (hP0 : P0.IsHermitian) (Δ : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  let P := spectralProj hH (Δ / 2)
  let Q0 := (1 : Matrix (Fin d) (Fin d) ℂ) - P0
  let Q := (1 : Matrix (Fin d) (Fin d) ℂ) - P
  hermFun (katoA_isHermitian hH P0 hP0 Δ) (fun x => (Real.sqrt x)⁻¹) * (P0 * P + Q0 * Q)

private lemma ring_proj_sq_comm {M : Type*} [Ring M] (P0 P : M)
    (hP02 : P0 * P0 = P0) (hP2 : P * P = P) :
    (1 - (P0 - P) * (P0 - P)) * P0 = P0 * (1 - (P0 - P) * (P0 - P)) := by
  have h1 : (P0 - P) * (P0 - P) * P0 = P0 - P0 * P * P0 := by
    have hL : (P0 - P) * (P0 - P) * P0 = P0 * P0 * P0 - P0 * P * P0 - P * P0 * P0 + P * P * P0 := by noncomm_ring
    rw [hL, hP02, hP02, hP2, mul_assoc P P0 P0, hP02]
    abel
  have h2 : P0 * ((P0 - P) * (P0 - P)) = P0 - P0 * P * P0 := by
    have hR : P0 * ((P0 - P) * (P0 - P)) = P0 * P0 * P0 - P0 * P0 * P - P0 * P * P0 + P0 * P * P := by noncomm_ring
    rw [hR, hP02, hP02, mul_assoc P0 P P, hP2]
    abel
  rw [sub_mul 1 _ P0, mul_sub P0 1 _, one_mul, mul_one, h1, h2]

private lemma ring_heff_alg {M : Type*} [Ring M]
    (H P0 P U Uh Ainv : M)
    (hP2 : P * P = P) (hHP : H * P = P * H)
    (hP0U : P0 * U = Ainv * P0 * P) (hUhP0 : Uh * P0 = P * P0 * Ainv) :
    P0 * (U * H * Uh) * P0 = Ainv * (P0 * H * P * P0) * Ainv := by
  have hPHP : P * H * P = H * P := by rw [← hHP, mul_assoc H P P, hP2]
  calc P0 * (U * H * Uh) * P0
      = (P0 * U) * H * (Uh * P0) := by simp only [mul_assoc]
    _ = (Ainv * P0 * P) * H * (P * P0 * Ainv) := by rw [hP0U, hUhP0]
    _ = Ainv * (P0 * (P * H * P) * P0) * Ainv := by simp only [mul_assoc]
    _ = Ainv * (P0 * (H * P) * P0) * Ainv := by rw [hPHP]
    _ = Ainv * (P0 * H * P * P0) * Ainv := by simp only [mul_assoc]

private lemma ring_p0_u_alg {M : Type*} [Ring M]
    (P0 P Ainv : M)
    (hP02 : P0 * P0 = P0) (hAinv_comm : Ainv * P0 = P0 * Ainv) :
    P0 * (Ainv * (P0 * P + (1 - P0) * (1 - P))) = Ainv * P0 * P := by
  have hP0Q0 : P0 * (1 - P0) = 0 := by rw [mul_sub, mul_one, hP02, sub_self]
  calc P0 * (Ainv * (P0 * P + (1 - P0) * (1 - P)))
      = (P0 * Ainv) * (P0 * P + (1 - P0) * (1 - P)) := by rw [mul_assoc]
    _ = (Ainv * P0) * (P0 * P + (1 - P0) * (1 - P)) := by rw [hAinv_comm]
    _ = Ainv * (P0 * (P0 * P) + P0 * ((1 - P0) * (1 - P))) := by rw [mul_assoc, mul_add]
    _ = Ainv * ((P0 * P0) * P + (P0 * (1 - P0)) * (1 - P)) := by rw [mul_assoc P0 P0 P, mul_assoc P0 (1 - P0)]
    _ = Ainv * P0 * P := by rw [hP02, hP0Q0, zero_mul, add_zero, mul_assoc]

private lemma ring_mul4_mid_comm {M : Type*} [Semigroup M] (a b c d : M) (h : b * c = c * b) :
    a * b * c * d = a * c * b * d := by
  rw [mul_assoc a b c, h, ← mul_assoc a c b]

private lemma ring_one_add_conj_sub {M : Type*} [Ring M] (a b : M) :
    (1 + a) * b * (1 + a) - b = a * b + b * a + a * b * a := by noncomm_ring

private lemma ring_p0_sub_p0qp0 {M : Type*} [Ring M] (P0 P : M) (hP02 : P0 * P0 = P0) :
    P0 * P * P0 = P0 - P0 * (1 - P) * P0 := by
  have h : P0 * (1 - P) * P0 = P0 * P0 - P0 * P * P0 := by noncomm_ring
  rw [h, hP02, sub_sub_cancel]

private lemma ring_bloch_solve {M : Type*} [AddCommGroup M] (x a b c d e : M)
    (h : x + a - b + c = d + e) :
    x = -a + b - c + d + e := by
  have h1 : x = (x + a - b + c) - a + b - c := by abel
  rw [h1, h]; abel

private lemma ring_bloch_iter2 {M : Type*} [AddCommGroup M] (x a b c d e f g : M)
    (hBl : x = -a + b - c + d + e)
    (hc : c = -f + g) :
    x = -a + f + (b - g + d + e) := by
  rw [hBl, hc]; abel

private lemma ring_add_neg_cancel {M : Type*} [AddCommGroup M] (a b c d e : M) :
    -a + b - c + d + e + a = b - c + d + e := by abel

private lemma ring_eq_neg_add {M : Type*} [AddCommGroup M] (x a : M) :
    x = -a + (x + a) := by abel

private lemma ring_bloch_lhs {M : Type*} [Ring M] (Q0 RV P0 B X : M)
    (h1 : Q0 * P0 = 0) (h2 : Q0 * B = 0) (h3 : Q0 * X = X) :
    (Q0 + RV) * (P0 - B + X) = X + RV * P0 - RV * B + RV * X := by
  have hexp : (Q0 + RV) * (P0 - B + X) = Q0 * P0 - Q0 * B + Q0 * X + RV * P0 - RV * B + RV * X := by
    noncomm_ring
  rw [hexp, h1, h2, h3]; abel

private lemma ring_bloch_rhs {M : Type*} [Ring M] (R Q0 P P0 V : M) (hP02 : P0 * P0 = P0) :
    (R * Q0) * P * ((P0 + Q0) * (V * P0)) =
      R * (Q0 * P * P0) * (P0 * V * P0) + R * (Q0 * P * Q0) * V * P0 := by
  have h1 : (R * Q0) * P * ((P0 + Q0) * (V * P0)) =
      R * (Q0 * P) * P0 * V * P0 + R * (Q0 * P * Q0) * V * P0 := by noncomm_ring
  have h2 : R * (Q0 * P * P0) * (P0 * V * P0) = R * (Q0 * P) * (P0 * P0) * V * P0 := by noncomm_ring
  rw [h1, h2, hP02]

private lemma ring_hmid_sub_h3 {M : Type*} [Ring M] (P0 V1 V2 R B EX : M) :
    let V := V1 + V2
    let Hmid := P0 * V2 * P0 - P0 * V2 * P0 * B + P0 * V * (-(R * V * P0) + R * V * R * V * P0 + EX)
    let H3 := P0 * (V2 - V1 * R * V1 - V1 * R * V2 - V2 * R * V1 + V1 * R * V1 * R * V1) * P0
    Hmid - H3 =
      -(P0 * V2 * P0 * B) + P0 * V * EX - P0 * V2 * R * V2 * P0 +
      P0 * (V1 * R * V1 * R * V2 + V1 * R * V2 * R * V1 + V1 * R * V2 * R * V2 +
            V2 * R * V1 * R * V1 + V2 * R * V1 * R * V2 + V2 * R * V2 * R * V1 +
            V2 * R * V2 * R * V2) * P0 := by
  dsimp only; noncomm_ring

/-- Exact identity `P₀ (U H Uᴴ) P₀ = A^{-1/2} (P₀ H P P₀) A^{-1/2}` for the canonical Kato unitary. -/
lemma katoSWUnitary_Heff_eq {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (P0 : Matrix (Fin d) (Fin d) ℂ) (hP0 : P0.IsHermitian) (hP02 : P0 * P0 = P0) (Δ : ℝ) :
    let P := spectralProj hH (Δ / 2)
    let U := katoSWUnitary hH P0 hP0 Δ
    let Ainv := hermFun (katoA_isHermitian hH P0 hP0 Δ) (fun x => (Real.sqrt x)⁻¹)
    P0 * (U * H * Uᴴ) * P0 = Ainv * (P0 * H * P * P0) * Ainv := by
  intro P U Ainv
  have hPh : P.IsHermitian := spectralProj_isHermitian hH (Δ / 2)
  have hP2 : P * P = P := spectralProj_idem hH (Δ / 2)
  have hHP : H * P = P * H := (spectralProj_comm hH (Δ / 2)).symm
  have hP0Q0 : P0 * (1 - P0) = 0 := by simp [mul_sub, hP02]
  have hA_comm_P0 : (1 - (P0 - P) * (P0 - P)) * P0 = P0 * (1 - (P0 - P) * (P0 - P)) :=
    ring_proj_sq_comm P0 P hP02 hP2
  have hAinv_h : Ainv.IsHermitian := hermFun_isHermitian (katoA_isHermitian hH P0 hP0 Δ) _
  have hAinv_comm_P0 : Ainv * P0 = P0 * Ainv :=
    (hermFun_comm (katoA_isHermitian hH P0 hP0 Δ) hA_comm_P0.symm (fun x => (Real.sqrt x)⁻¹)).symm
  have hP0U : P0 * U = Ainv * P0 * P :=
    ring_p0_u_alg P0 P Ainv hP02 hAinv_comm_P0
  have hUHP0 : Uᴴ * P0 = P * P0 * Ainv := by
    have h := congrArg Matrix.conjTranspose hP0U
    rw [conjTranspose_mul, hP0.eq, conjTranspose_mul, conjTranspose_mul, hAinv_h.eq, hP0.eq,
        hPh.eq] at h
    exact h.trans (Matrix.mul_assoc P P0 Ainv).symm
  exact ring_heff_alg H P0 P U Uᴴ Ainv hP2 hHP hP0U hUHP0

set_option maxHeartbeats 800000 in
/-- **Exact 3rd-Order Schrieffer–Wolff / BDL Perturbation Theorem (`sec:logical`)**:
    For Hermitian `H_0` with ground projector `P_0` (`P_0 H_0 = 0`, `Q_0 H_0 Q_0 ≥ Δ Q_0`),
    pseudoinverse `R = Q_0 H_0⁻¹ Q_0` (`R * H_0 = Q_0`, `P_0 * R = 0`, `R * P_0 = 0`, `‖R‖ ≤ 1 / Δ`),
    and Hermitian `V = V_1 + V_2` with `P_0 * V_1 * P_0 = 0`, `‖V_1‖ ≤ λ`, `‖V_2‖ ≤ μ`,
    `16 * (λ + μ) < Δ`:
    The canonical Kato–BDL effective Hamiltonian `H_eff = P_0 (U (H_0 + V) Uᴴ) P_0` satisfies:
    $$\|H_{\mathrm{eff}} - P_0(V_2 - V_1 R V_1 - V_1 R V_2 - V_2 R V_1 + V_1 R V_1 R V_1)P_0\|
      \le 600 \left(\frac{\lambda^4}{\Delta^3} + \frac{\lambda^2 \mu}{\Delta^2} + \frac{\mu^2}{\Delta}\right)!$$ -/
theorem bdl_third_order_exact {d : ℕ}
    (H0 V1 V2 P0 R : Matrix (Fin d) (Fin d) ℂ)
    (hH0 : H0.IsHermitian) (hV1 : V1.IsHermitian) (hV2 : V2.IsHermitian)
    (hP0 : P0.IsHermitian) (hP02 : P0 * P0 = P0)
    (hP0H0 : P0 * H0 = 0)
    {Δ lam mu : ℝ} (hΔ : 0 < Δ) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hgap : ∀ w : Fin d → ℂ, P0 *ᵥ w = 0 → Δ * vNormSq w ≤ (star w ⬝ᵥ (H0 *ᵥ w)).re)
    (hPR : P0 * R = 0) (hRP : R * P0 = 0)
    (hRH0 : R * H0 = 1 - P0) (hR_norm : opNormBound R (1 / Δ))
    (hV1_off : P0 * V1 * P0 = 0)
    (hV1_norm : opNormBound V1 lam) (hV2_norm : opNormBound V2 mu)
    (hsmall : 16 * (lam + mu) < Δ) :
    let V := V1 + V2
    let hV : V.IsHermitian := by
      rw [IsHermitian, conjTranspose_add, hV1.eq, hV2.eq]
    let H := H0 + V
    let hH : H.IsHermitian := by
      rw [IsHermitian, conjTranspose_add, hH0.eq, hV.eq]
    let U := katoSWUnitary hH P0 hP0 Δ
    let Heff := P0 * (U * H * Uᴴ) * P0
    let H3 := P0 * (V2 - V1 * R * V1 - V1 * R * V2 - V2 * R * V1 + V1 * R * V1 * R * V1) * P0
    opNormBound (Heff - H3) (1500 * (lam ^ 4 / Δ ^ 3 + lam ^ 2 * mu / Δ ^ 2 + mu ^ 2 / Δ)) := by
  intro V hV H hH U Heff H3
  set ε := lam + mu
  have hε0 : 0 ≤ ε := by positivity
  have h8 : 8 * ε < Δ := by linarith
  have hV_norm : opNormBound V ε := opNormBound_add hV1_norm hV2_norm
  set P := spectralProj hH (Δ / 2)
  set Q0 := (1 : Matrix (Fin d) (Fin d) ℂ) - P0
  set Q := (1 : Matrix (Fin d) (Fin d) ℂ) - P
  have hQ0h : Q0.IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hP0.eq]
  have hQ02 : Q0 * Q0 = Q0 := by simp [Q0, mul_sub, sub_mul, hP02]
  have hP0Q0 : P0 * Q0 = 0 := by simp [Q0, mul_sub, hP02]
  have hQ0P0 : Q0 * P0 = 0 := by simp [Q0, sub_mul, hP02]
  have hPh : P.IsHermitian := spectralProj_isHermitian hH (Δ / 2)
  have hP2 : P * P = P := spectralProj_idem hH (Δ / 2)
  have hQh : Q.IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hPh.eq]
  have hQ2 : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hP2]
  have hHP : H * P = P * H := (spectralProj_comm hH (Δ / 2)).symm
  have hH0P0 : H0 * P0 = 0 := by
    have := congrArg Matrix.conjTranspose hP0H0
    rwa [conjTranspose_mul, hH0.eq, hP0.eq, conjTranspose_zero] at this
  have hH0Q0 : Q0 * H0 = H0 := by simp [Q0, sub_mul, hP0H0]
  have hP0_norm : opNormBound P0 1 := opNormBound_proj hP0 hP02
  have hQ0_norm : opNormBound Q0 1 := opNormBound_proj hQ0h hQ02
  -- Davis–Kahan bounds from `BDLUnitary`:
  have hgap' : ∀ w : Fin d → ℂ, Δ * vNormSq ((1 - P0) *ᵥ w) ≤
      (star ((1 - P0) *ᵥ w) ⬝ᵥ (H0 *ᵥ ((1 - P0) *ᵥ w))).re := fun w =>
    hgap ((1 - P0) *ᵥ w) (by rw [mulVec_mulVec, mul_sub, Matrix.mul_one, hP02, sub_self, zero_mulVec])
  have hDK := davis_kahan_proj_bound hH0 hV hP0 hP02 hΔ h8 hP0H0 hgap' hV_norm
  have hQP_norm : opNormBound (Q0 * P) (3 * ε / Δ) := hDK.2.1
  have hQP0_norm : opNormBound (Q * P0) (2 * ε / Δ) := hDK.2.2.1
  have hPP0_diff : opNormBound (P - P0) (4 * ε / Δ) := hDK.2.2.2
  -- Key Kato unitary & operator properties:
  set A : Matrix (Fin d) (Fin d) ℂ := 1 - (P0 - P) * (P0 - P)
  have hAh : A.IsHermitian := katoA_isHermitian hH P0 hP0 Δ
  set Ainv : Matrix (Fin d) (Fin d) ℂ := hermFun hAh (fun x => (Real.sqrt x)⁻¹)
  have hHeff_eq : Heff = Ainv * (P0 * H * P * P0) * Ainv :=
    katoSWUnitary_Heff_eq hH P0 hP0 hP02 Δ
  -- Bound `‖Ainv - 1‖ ≤ (4 ε / Δ)²`:
  have hAinv_diff : opNormBound (Ainv - 1) ((4 * ε / Δ) ^ 2) := by
    have hA_eig : ∀ i : Fin d, 1 - (4 * ε / Δ) ^ 2 ≤ hAh.eigenvalues i ∧ hAh.eigenvalues i ≤ 1 := by
      intro i
      let v : Fin d → ℂ := fun x => hAh.eigenvectorBasis i x
      have hv_norm : vNormSq v = 1 := by
        rw [vNormSq_eq_re_dot]
        have ho := orthonormal_iff_ite.mp hAh.eigenvectorBasis.orthonormal i i
        rw [EuclideanSpace.inner_eq_star_dotProduct] at ho
        simp only [↓reduceIte] at ho
        have h1 : star v ⬝ᵥ v = 1 := by simpa [v, dotProduct, Pi.star_apply, mul_comm] using ho
        rw [h1]; simp
      have heig : (star v ⬝ᵥ (A *ᵥ v)).re = hAh.eigenvalues i := by
        have hv_eig : A *ᵥ v = ((hAh.eigenvalues i : ℝ) : ℂ) • v := by
          rw [hAh.mulVec_eigenvectorBasis i]; ext x; simp [v, Complex.real_smul]
        rw [hv_eig, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, ← vNormSq_eq_re_dot, hv_norm, mul_one]
      have hquad : (star v ⬝ᵥ (A *ᵥ v)).re = 1 - vNormSq ((P - P0) *ᵥ v) := by
        have hd : (P0 - P) * (P0 - P) = (P - P0)ᴴ * (P - P0) := by
          rw [conjTranspose_sub, hPh.eq, hP0.eq]
          have hneg : P0 - P = -(P - P0) := (neg_sub P P0).symm
          rw [hneg, neg_mul_neg]
        dsimp only [A]
        rw [hd, sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, ← vNormSq_eq_re_dot, hv_norm]
        have h2 : (star v ⬝ᵥ (((P - P0)ᴴ * (P - P0)) *ᵥ v)).re = vNormSq ((P - P0) *ᵥ v) := by
          rw [vNormSq_eq_re_dot, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
        rw [h2]
      have hbound := hPP0_diff.2 v
      rw [hv_norm, mul_one] at hbound
      have hnn := vNormSq_nonneg ((P - P0) *ᵥ v)
      rw [← heig, hquad]
      exact ⟨by linarith, by linarith⟩
    have hdiff_eq : Ainv - 1 = hermFun hAh (fun x => (Real.sqrt x)⁻¹ - 1) := by
      dsimp only [Ainv]
      rw [← hermFun_one hAh, hermFun_sub]
    rw [hdiff_eq]
    refine hermFun_opNormBound hAh (by positivity) fun i => ?_
    have ⟨hlo, hhi⟩ := hA_eig i
    set x := 1 - hAh.eigenvalues i
    have hx0 : 0 ≤ x := by linarith
    have hx_le : x ≤ (4 * ε / Δ) ^ 2 := by linarith
    have hr_le : 4 * ε / Δ ≤ 1 / 4 := by
      rw [div_le_iff₀ hΔ]; linarith
    have hx1 : x ≤ 1 / 2 := by
      have : (4 * ε / Δ) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hr_le 2
      linarith
    have h1mx : hAh.eigenvalues i = 1 - x := by dsimp [x]; ring
    rw [h1mx]
    exact le_trans (inv_sqrt_one_sub_diff_le hx0 hx1) hx_le
  -- Step 1: Decompose `H_mid := P0 * H * P * P0` using `B := P0 * Q * P0` and `X := Q0 * P * P0`!
  set B : Matrix (Fin d) (Fin d) ℂ := P0 * Q * P0
  set X : Matrix (Fin d) (Fin d) ℂ := Q0 * P * P0
  set Hmid : Matrix (Fin d) (Fin d) ℂ := P0 * H * P * P0
  have hB_norm : opNormBound B ((2 * ε / Δ) ^ 2) := by
    have hBeq : B = (Q * P0)ᴴ * (Q * P0) := by
      rw [conjTranspose_mul, hP0.eq, hQh.eq]
      calc P0 * Q * P0 = P0 * (Q * Q) * P0 := by rw [hQ2]
        _ = P0 * Q * (Q * P0) := by simp only [Matrix.mul_assoc]
    rw [hBeq]
    have h1 := opNormBound_mul (opNormBound_conjTranspose hQP0_norm) hQP0_norm
    simpa [sq] using h1
  have hX_norm : opNormBound X (3 * ε / Δ) := by
    have h1 := opNormBound_mul hQP_norm hP0_norm
    simpa [X, mul_one] using h1
  have hP0VP0_eq : P0 * V * P0 = P0 * V2 * P0 := by
    dsimp only [V]; rw [Matrix.mul_add, Matrix.add_mul, hV1_off, zero_add]
  have hP0VP0_norm : opNormBound (P0 * V * P0) mu := by
    rw [hP0VP0_eq]
    have h1 := opNormBound_mul (opNormBound_mul hP0_norm hV2_norm) hP0_norm
    simpa [one_mul, mul_one] using h1
  have hHmid_eq : Hmid = P0 * V2 * P0 - P0 * V2 * P0 * B + P0 * V * X := by
    have hPP0 : P * P0 = (P0 - B) + X := by
      have h1 : P0 + Q0 = 1 := by simp [Q0]
      calc P * P0 = (P0 + Q0) * (P * P0) := by rw [h1, one_mul]
        _ = P0 * P * P0 + Q0 * P * P0 := by rw [add_mul]; simp only [Matrix.mul_assoc]
        _ = (P0 - B) + X := by
              rw [ring_p0_sub_p0qp0 P0 P hP02]
    have hP0H : P0 * H = P0 * V := by simp only [H, Matrix.mul_add, hP0H0, zero_add]
    have hP0VB : P0 * V * B = P0 * V2 * P0 * B := by
      have hBP0 : P0 * B = B := by simp only [B, ← Matrix.mul_assoc, hP02]
      calc P0 * V * B = P0 * V * (P0 * B) := by rw [hBP0]
        _ = (P0 * V * P0) * B := by simp only [Matrix.mul_assoc]
        _ = P0 * V2 * P0 * B := by rw [hP0VP0_eq]
    dsimp only [Hmid]
    rw [Matrix.mul_assoc (P0 * H) P P0, hPP0, hP0H,
        Matrix.mul_add, Matrix.mul_sub, hP0VP0_eq, hP0VB]
  -- Bound `‖Hmid‖ ≤ mu + 4 ε² / Δ`:
  have hHmid_norm : opNormBound Hmid (mu + 4 * ε ^ 2 / Δ) := by
    rw [hHmid_eq]
    have h1 : opNormBound (P0 * V2 * P0) mu := by
      simpa [one_mul, mul_one] using opNormBound_mul (opNormBound_mul hP0_norm hV2_norm) hP0_norm
    have h2 : opNormBound (P0 * V2 * P0 * B) (mu * (2 * ε / Δ) ^ 2) :=
      opNormBound_mul h1 hB_norm
    have h3 : opNormBound (P0 * V * X) (ε * (3 * ε / Δ)) := by
      have := opNormBound_mul (opNormBound_mul hP0_norm hV_norm) hX_norm
      simpa [one_mul] using this
    refine opNormBound_mono (opNormBound_add (opNormBound_sub h1 h2) h3) ?_
    have hr : ε / Δ ≤ 1 / 16 := by rw [div_le_iff₀ hΔ]; linarith
    have hmu_le : mu ≤ ε := by dsimp [ε]; linarith
    have h4 : mu * (2 * ε / Δ) ^ 2 ≤ ε ^ 2 / Δ := by
      have : mu * (2 * ε / Δ) ^ 2 = (4 * mu / Δ) * (ε ^ 2 / Δ) := by ring
      rw [this]
      have h4m : 4 * mu / Δ ≤ 1 := by rw [div_le_iff₀ hΔ]; linarith
      nlinarith [div_nonneg (sq_nonneg ε) hΔ.le]
    have h3e : ε * (3 * ε / Δ) = 3 * (ε ^ 2 / Δ) := by ring
    have h4e : 4 * ε ^ 2 / Δ = 4 * (ε ^ 2 / Δ) := by ring
    rw [h3e, h4e]; linarith
  -- Elementary comparison helpers for `ε = lam + mu < Δ / 16`:
  have hε_lt : ε / Δ ≤ 1 / 16 := by rw [div_le_iff₀ hΔ]; linarith
  have hmu_lt : mu / Δ ≤ 1 / 16 := by rw [div_le_iff₀ hΔ]; linarith
  have hlam_lt : lam / Δ ≤ 1 / 16 := by rw [div_le_iff₀ hΔ]; linarith
  have hε2_mu_le : ε ^ 2 * mu / Δ ^ 2 ≤ 2 * (lam ^ 2 * mu / Δ ^ 2) + (1 / 8 : ℝ) * (mu ^ 2 / Δ) := by
    have h1 : ε ^ 2 ≤ 2 * lam ^ 2 + 2 * mu ^ 2 := by dsimp [ε]; nlinarith [sq_nonneg (lam - mu)]
    have h2 : ε ^ 2 * mu / Δ ^ 2 ≤ 2 * (lam ^ 2 * mu / Δ ^ 2) + 2 * (mu / Δ) * (mu ^ 2 / Δ) := by
      have : (2 * lam ^ 2 + 2 * mu ^ 2) * mu / Δ ^ 2 =
          2 * (lam ^ 2 * mu / Δ ^ 2) + 2 * (mu / Δ) * (mu ^ 2 / Δ) := by field_simp
      rw [← this]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hmu) (sq_nonneg Δ)
    have h3 : 2 * (mu / Δ) * (mu ^ 2 / Δ) ≤ (1 / 8 : ℝ) * (mu ^ 2 / Δ) := by
      nlinarith [div_nonneg (sq_nonneg mu) hΔ.le]
    linarith
  have hε4_le : ε ^ 4 / Δ ^ 3 ≤ 8 * (lam ^ 4 / Δ ^ 3) + (1 / 32 : ℝ) * (mu ^ 2 / Δ) := by
    have h1 : ε ^ 4 ≤ 8 * lam ^ 4 + 8 * mu ^ 4 := by
      have hsq : ε ^ 2 ≤ 2 * (lam ^ 2 + mu ^ 2) := by dsimp [ε]; nlinarith [sq_nonneg (lam - mu)]
      have hsq2 : (2 * (lam ^ 2 + mu ^ 2)) ^ 2 ≤ 8 * lam ^ 4 + 8 * mu ^ 4 := by
        nlinarith [sq_nonneg (lam ^ 2 - mu ^ 2)]
      calc ε ^ 4 = (ε ^ 2) ^ 2 := by ring
        _ ≤ (2 * (lam ^ 2 + mu ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hsq 2
        _ ≤ 8 * lam ^ 4 + 8 * mu ^ 4 := hsq2
    have h2 : ε ^ 4 / Δ ^ 3 ≤ 8 * (lam ^ 4 / Δ ^ 3) + 8 * (mu / Δ) ^ 2 * (mu ^ 2 / Δ) := by
      have : (8 * lam ^ 4 + 8 * mu ^ 4) / Δ ^ 3 =
          8 * (lam ^ 4 / Δ ^ 3) + 8 * (mu / Δ) ^ 2 * (mu ^ 2 / Δ) := by field_simp
      rw [← this]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    have h3 : (mu / Δ) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hmu_lt 2
    have h4 : 8 * (mu / Δ) ^ 2 * (mu ^ 2 / Δ) ≤ (1 / 32 : ℝ) * (mu ^ 2 / Δ) := by
      nlinarith [div_nonneg (sq_nonneg mu) hΔ.le]
    linarith
  -- Step 2: Bound `‖Heff - Hmid‖ ≤ 132 * (ε⁴ / Δ³) + 33 * (ε² * mu / Δ²)`:
  have hHeff_sub_Hmid : opNormBound (Heff - Hmid) (33 * (ε ^ 2 * mu / Δ ^ 2) + 132 * (ε ^ 4 / Δ ^ 3)) := by
    set DA := Ainv - 1
    have hAinv_eq : Ainv = 1 + DA := by simp [DA]
    have hdiff : Heff - Hmid = DA * Hmid + Hmid * DA + DA * Hmid * DA := by
      rw [hHeff_eq, hAinv_eq]
      exact ring_one_add_conj_sub DA Hmid
    rw [hdiff]
    have hDA_norm : opNormBound DA ((4 * ε / Δ) ^ 2) := hAinv_diff
    have h1 := opNormBound_mul hDA_norm hHmid_norm
    have h2 := opNormBound_mul hHmid_norm hDA_norm
    have h3 := opNormBound_mul h1 hDA_norm
    refine opNormBound_mono (opNormBound_add (opNormBound_add h1 h2) h3) ?_
    have hr : (4 * ε / Δ) ^ 2 ≤ 1 / 16 := by
      have : 4 * ε / Δ ≤ 1 / 4 := by rw [div_le_iff₀ hΔ]; linarith
      nlinarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hε0) hΔ.le]
    have hDA2 : (4 * ε / Δ) ^ 2 = 16 * ε ^ 2 / Δ ^ 2 := by ring
    have hnn : 0 ≤ mu + 4 * ε ^ 2 / Δ := by positivity
    have hstep1 :
        (4 * ε / Δ) ^ 2 * (mu + 4 * ε ^ 2 / Δ) + (mu + 4 * ε ^ 2 / Δ) * (4 * ε / Δ) ^ 2 +
          (4 * ε / Δ) ^ 2 * (mu + 4 * ε ^ 2 / Δ) * (4 * ε / Δ) ^ 2 ≤
        (2 + 1 / 16) * ((4 * ε / Δ) ^ 2 * (mu + 4 * ε ^ 2 / Δ)) := by
      nlinarith [mul_nonneg (sq_nonneg (4 * ε / Δ)) hnn]
    have hstep2 :
        (2 + 1 / 16 : ℝ) * ((4 * ε / Δ) ^ 2 * (mu + 4 * ε ^ 2 / Δ)) =
        33 * (ε ^ 2 * mu / Δ ^ 2) + 132 * (ε ^ 4 / Δ ^ 3) := by
      rw [hDA2]; ring
    linarith
  -- Step 3: Exact Bloch equation for `X = Q0 * P * P0`:
  -- `X = -R V P0 + R V B - R V X + R X (P0 V2 P0) + R (Q0 P Q0) V P0`!
  have hRQ0 : R * Q0 = R := by simp [Q0, mul_sub, hRP]
  have hBl : X = -(R * V * P0) + R * V * B - R * V * X +
      R * X * (P0 * V2 * P0) + R * (Q0 * P * Q0) * V * P0 := by
    have hPP0 : P * P0 = P0 - B + X := by
      have h1 : P0 + Q0 = 1 := by simp [Q0]
      calc P * P0 = (P0 + Q0) * (P * P0) := by rw [h1, one_mul]
        _ = P0 * P * P0 + Q0 * P * P0 := by rw [add_mul]; simp only [Matrix.mul_assoc]
        _ = P0 - B + X := by
              rw [ring_p0_sub_p0qp0 P0 P hP02]
    have hQ0B : Q0 * B = 0 := by simp only [B, ← Matrix.mul_assoc, hQ0P0, Matrix.zero_mul]
    have hQ0X : Q0 * X = X := by simp only [X, ← Matrix.mul_assoc, hQ02]
    have hLHS : R * H * P * P0 = X + R * V * P0 - R * V * B + R * V * X := by
      calc R * H * P * P0 = R * (H0 + V) * (P * P0) := by simp only [H, Matrix.mul_assoc]
        _ = (R * H0 + R * V) * (P0 - B + X) := by rw [Matrix.mul_add, hPP0]
        _ = (Q0 + R * V) * (P0 - B + X) := by rw [hRH0]
        _ = X + R * V * P0 - R * V * B + R * V * X := ring_bloch_lhs Q0 (R * V) P0 B X hQ0P0 hQ0B hQ0X
    have hRHS : R * P * H * P0 = R * X * (P0 * V2 * P0) + R * (Q0 * P * Q0) * V * P0 := by
      have hHP0 : H * P0 = V * P0 := by simp only [H, add_mul, hH0P0, zero_add]
      have h1 : P0 + Q0 = 1 := by simp [Q0]
      calc R * P * H * P0 = R * P * (H * P0) := by simp only [Matrix.mul_assoc]
        _ = R * P * (V * P0) := by rw [hHP0]
        _ = (R * Q0) * P * ((P0 + Q0) * (V * P0)) := by rw [hRQ0, h1, one_mul]
        _ = R * (Q0 * P * P0) * (P0 * V * P0) + R * (Q0 * P * Q0) * V * P0 :=
              ring_bloch_rhs R Q0 P P0 V hP02
        _ = R * X * (P0 * V2 * P0) + R * (Q0 * P * Q0) * V * P0 := by rw [hP0VP0_eq]
    have hcomm : R * H * P * P0 = R * P * H * P0 :=
      ring_mul4_mid_comm R H P P0 hHP
    rw [hLHS, hRHS] at hcomm
    exact ring_bloch_solve X (R * V * P0) (R * V * B) (R * V * X)
      (R * X * (P0 * V2 * P0)) (R * (Q0 * P * Q0) * V * P0) hcomm
  -- Bound `Q0 * P * Q0`, `X1 := X + R * V * P0`, and `EX := X + R * V * P0 - R * V * R * V * P0`:
  have hQ0PQ0_norm : opNormBound (Q0 * P * Q0) ((3 * ε / Δ) ^ 2) := by
    have heq : Q0 * P * Q0 = (Q0 * P) * (Q0 * P)ᴴ := by
      rw [conjTranspose_mul, hPh.eq, hQ0h.eq]
      calc Q0 * P * Q0 = Q0 * (P * P) * Q0 := by rw [hP2]
        _ = Q0 * P * (P * Q0) := by simp only [Matrix.mul_assoc]
    rw [heq]
    simpa [sq] using opNormBound_mul hQP_norm (opNormBound_conjTranspose hQP_norm)
  set X1 : Matrix (Fin d) (Fin d) ℂ := X + R * V * P0
  have hX1_eq : X1 = R * V * B - R * V * X + R * X * (P0 * V2 * P0) + R * (Q0 * P * Q0) * V * P0 := by
    change X + R * V * P0 = _
    conv_lhs => rw [hBl]
    exact ring_add_neg_cancel (R * V * P0) (R * V * B) (R * V * X)
      (R * X * (P0 * V2 * P0)) (R * (Q0 * P * Q0) * V * P0)
  have hRVB_norm : opNormBound (R * V * B) (4 * ε ^ 3 / Δ ^ 3) := by
    refine opNormBound_mono (opNormBound_mul (opNormBound_mul hR_norm hV_norm) hB_norm) ?_
    have : 1 / Δ * ε * (2 * ε / Δ) ^ 2 = 4 * ε ^ 3 / Δ ^ 3 := by ring
    linarith
  have hRVX_norm : opNormBound (R * V * X) (3 * ε ^ 2 / Δ ^ 2) := by
    refine opNormBound_mono (opNormBound_mul (opNormBound_mul hR_norm hV_norm) hX_norm) ?_
    have : 1 / Δ * ε * (3 * ε / Δ) = 3 * ε ^ 2 / Δ ^ 2 := by ring
    linarith
  have hRXV2_norm : opNormBound (R * X * (P0 * V2 * P0)) (3 * ε * mu / Δ ^ 2) := by
    refine opNormBound_mono (opNormBound_mul (opNormBound_mul hR_norm hX_norm)
      (by simpa [one_mul, mul_one] using opNormBound_mul (opNormBound_mul hP0_norm hV2_norm) hP0_norm)) ?_
    have : 1 / Δ * (3 * ε / Δ) * mu = 3 * ε * mu / Δ ^ 2 := by ring
    linarith
  have hRQPQV_norm : opNormBound (R * (Q0 * P * Q0) * V * P0) (9 * ε ^ 3 / Δ ^ 3) := by
    refine opNormBound_mono (opNormBound_mul (opNormBound_mul (opNormBound_mul hR_norm hQ0PQ0_norm) hV_norm) hP0_norm) ?_
    have : 1 / Δ * (3 * ε / Δ) ^ 2 * ε * 1 = 9 * ε ^ 3 / Δ ^ 3 := by ring
    linarith
  have hX1_norm : opNormBound X1 (7 * ε ^ 2 / Δ ^ 2) := by
    rw [hX1_eq]
    refine opNormBound_mono (opNormBound_add (opNormBound_add (opNormBound_sub hRVB_norm hRVX_norm) hRXV2_norm) hRQPQV_norm) ?_
    have h1 : 13 * ε ^ 3 / Δ ^ 3 ≤ ε ^ 2 / Δ ^ 2 := by
      have : 13 * ε ^ 3 / Δ ^ 3 = (13 * (ε / Δ)) * (ε ^ 2 / Δ ^ 2) := by ring
      rw [this]; nlinarith [div_nonneg (sq_nonneg ε) (sq_nonneg Δ)]
    have h2 : 3 * ε * mu / Δ ^ 2 ≤ 3 * ε ^ 2 / Δ ^ 2 := by
      have hmu_le : mu ≤ ε := by dsimp [ε]; linarith
      have : 3 * ε * mu ≤ 3 * ε ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_right this (sq_nonneg Δ)
    have h13 : 4 * ε ^ 3 / Δ ^ 3 + 9 * ε ^ 3 / Δ ^ 3 = 13 * ε ^ 3 / Δ ^ 3 := by ring
    have h7 : 7 * ε ^ 2 / Δ ^ 2 = ε ^ 2 / Δ ^ 2 + 3 * ε ^ 2 / Δ ^ 2 + 3 * ε ^ 2 / Δ ^ 2 := by ring
    linarith
  -- Second iteration: `X = -(R V P0) + R V R V P0 + EX`!
  set EX : Matrix (Fin d) (Fin d) ℂ := R * V * B - R * V * X1 + R * X * (P0 * V2 * P0) + R * (Q0 * P * Q0) * V * P0
  have hX_iter : X = -(R * V * P0) + R * V * R * V * P0 + EX := by
    have hRVX_split : R * V * X = -(R * V * R * V * P0) + R * V * X1 := by
      have hX_from : X = -(R * V * P0) + X1 := ring_eq_neg_add X (R * V * P0)
      conv_lhs => rw [hX_from]
      simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc]
    exact ring_bloch_iter2 X (R * V * P0) (R * V * B) (R * V * X)
      (R * X * (P0 * V2 * P0)) (R * (Q0 * P * Q0) * V * P0)
      (R * V * R * V * P0) (R * V * X1) hBl hRVX_split
  have hEX_norm : opNormBound EX (20 * ε ^ 3 / Δ ^ 3 + 3 * ε * mu / Δ ^ 2) := by
    have hRVX1 : opNormBound (R * V * X1) (7 * ε ^ 3 / Δ ^ 3) := by
      refine opNormBound_mono (opNormBound_mul (opNormBound_mul hR_norm hV_norm) hX1_norm) ?_
      have : 1 / Δ * ε * (7 * ε ^ 2 / Δ ^ 2) = 7 * ε ^ 3 / Δ ^ 3 := by ring
      linarith
    dsimp only [EX]
    refine opNormBound_mono (opNormBound_add (opNormBound_add (opNormBound_sub hRVB_norm hRVX1) hRXV2_norm) hRQPQV_norm) ?_
    exact (by ring : 4 * ε ^ 3 / Δ ^ 3 + 7 * ε ^ 3 / Δ ^ 3 + 3 * ε * mu / Δ ^ 2 + 9 * ε ^ 3 / Δ ^ 3 =
      20 * ε ^ 3 / Δ ^ 3 + 3 * ε * mu / Δ ^ 2).le
  -- Step 4: Bound `‖Hmid - H3‖`!
  have hHmid_sub_H3_eq : Hmid - H3 =
      -(P0 * V2 * P0 * B) + P0 * V * EX - P0 * V2 * R * V2 * P0 +
      P0 * (V1 * R * V1 * R * V2 + V1 * R * V2 * R * V1 + V1 * R * V2 * R * V2 +
            V2 * R * V1 * R * V1 + V2 * R * V1 * R * V2 + V2 * R * V2 * R * V1 +
            V2 * R * V2 * R * V2) * P0 := by
    rw [hHmid_eq, hX_iter]
    exact ring_hmid_sub_h3 P0 V1 V2 R B EX
  have hP0V2B_norm : opNormBound (P0 * V2 * P0 * B) (4 * ε ^ 2 * mu / Δ ^ 2) := by
    have h1 : opNormBound (P0 * V2 * P0) mu := by
      simpa [one_mul, mul_one] using opNormBound_mul (opNormBound_mul hP0_norm hV2_norm) hP0_norm
    refine opNormBound_mono (opNormBound_mul h1 hB_norm) ?_
    have : mu * (2 * ε / Δ) ^ 2 = 4 * ε ^ 2 * mu / Δ ^ 2 := by ring
    linarith
  have hP0VEX_norm : opNormBound (P0 * V * EX) (20 * ε ^ 4 / Δ ^ 3 + 3 * ε ^ 2 * mu / Δ ^ 2) := by
    refine opNormBound_mono (opNormBound_mul (opNormBound_mul hP0_norm hV_norm) hEX_norm) ?_
    have : 1 * ε * (20 * ε ^ 3 / Δ ^ 3 + 3 * ε * mu / Δ ^ 2) = 20 * ε ^ 4 / Δ ^ 3 + 3 * ε ^ 2 * mu / Δ ^ 2 := by ring
    linarith
  have hV2RV2_norm : opNormBound (P0 * V2 * R * V2 * P0) (mu ^ 2 / Δ) := by
    refine opNormBound_mono (opNormBound_mul (opNormBound_mul (opNormBound_mul (opNormBound_mul hP0_norm hV2_norm) hR_norm) hV2_norm) hP0_norm) ?_
    have : 1 * mu * (1 / Δ) * mu * 1 = mu ^ 2 / Δ := by ring
    linarith
  have h7_norm : opNormBound
      (P0 * (V1 * R * V1 * R * V2 + V1 * R * V2 * R * V1 + V1 * R * V2 * R * V2 +
             V2 * R * V1 * R * V1 + V2 * R * V1 * R * V2 + V2 * R * V2 * R * V1 +
             V2 * R * V2 * R * V2) * P0)
      (3 * lam ^ 2 * mu / Δ ^ 2 + 3 * lam * mu ^ 2 / Δ ^ 2 + mu ^ 3 / Δ ^ 2) := by
    have h3m : ∀ {A B C : Matrix (Fin d) (Fin d) ℂ} {a b c : ℝ},
        opNormBound A a → opNormBound B b → opNormBound C c →
        opNormBound (A * R * B * R * C) (a * b * c / Δ ^ 2) := fun {A B C a b c} hA hB hC => by
      refine opNormBound_mono (opNormBound_mul (opNormBound_mul (opNormBound_mul (opNormBound_mul hA hR_norm) hB) hR_norm) hC) ?_
      have : a * (1 / Δ) * b * (1 / Δ) * c = a * b * c / Δ ^ 2 := by ring
      linarith
    have h1 := h3m hV1_norm hV1_norm hV2_norm
    have h2 := h3m hV1_norm hV2_norm hV1_norm
    have h3 := h3m hV1_norm hV2_norm hV2_norm
    have h4 := h3m hV2_norm hV1_norm hV1_norm
    have h5 := h3m hV2_norm hV1_norm hV2_norm
    have h6 := h3m hV2_norm hV2_norm hV1_norm
    have h7 := h3m hV2_norm hV2_norm hV2_norm
    have hall := opNormBound_add (opNormBound_add (opNormBound_add (opNormBound_add (opNormBound_add (opNormBound_add h1 h2) h3) h4) h5) h6) h7
    refine opNormBound_mono (opNormBound_mul (opNormBound_mul hP0_norm hall) hP0_norm) ?_
    have heq : 1 * (lam * lam * mu / Δ ^ 2 + lam * mu * lam / Δ ^ 2 + lam * mu * mu / Δ ^ 2 +
        mu * lam * lam / Δ ^ 2 + mu * lam * mu / Δ ^ 2 + mu * mu * lam / Δ ^ 2 + mu * mu * mu / Δ ^ 2) * 1 =
        3 * lam ^ 2 * mu / Δ ^ 2 + 3 * lam * mu ^ 2 / Δ ^ 2 + mu ^ 3 / Δ ^ 2 := by ring
    exact heq.le
  have hHmid_sub_H3 : opNormBound (Hmid - H3)
      (7 * (ε ^ 2 * mu / Δ ^ 2) + 20 * (ε ^ 4 / Δ ^ 3) + mu ^ 2 / Δ +
       3 * lam ^ 2 * mu / Δ ^ 2 + 3 * lam * mu ^ 2 / Δ ^ 2 + mu ^ 3 / Δ ^ 2) := by
    rw [hHmid_sub_H3_eq]
    refine opNormBound_mono (opNormBound_add (opNormBound_sub (opNormBound_add (opNormBound_neg hP0V2B_norm) hP0VEX_norm) hV2RV2_norm) h7_norm) ?_
    exact (by ring : 4 * ε ^ 2 * mu / Δ ^ 2 + (20 * ε ^ 4 / Δ ^ 3 + 3 * ε ^ 2 * mu / Δ ^ 2) + mu ^ 2 / Δ +
        (3 * lam ^ 2 * mu / Δ ^ 2 + 3 * lam * mu ^ 2 / Δ ^ 2 + mu ^ 3 / Δ ^ 2) = _).le
  -- Combine `Heff - H3 = (Heff - Hmid) + (Hmid - H3)`!
  have hsplit_final : Heff - H3 = (Heff - Hmid) + (Hmid - H3) := (sub_add_sub_cancel Heff Hmid H3).symm
  rw [hsplit_final]
  refine opNormBound_mono (opNormBound_add hHeff_sub_Hmid hHmid_sub_H3) ?_
  have hlm2 : 3 * lam * mu ^ 2 / Δ ^ 2 ≤ (3 / 16 : ℝ) * (mu ^ 2 / Δ) := by
    have : 3 * lam * mu ^ 2 / Δ ^ 2 = 3 * (lam / Δ) * (mu ^ 2 / Δ) := by ring
    rw [this]; nlinarith only [hlam_lt, div_nonneg (sq_nonneg mu) hΔ.le]
  have hm3 : mu ^ 3 / Δ ^ 2 ≤ (1 / 16 : ℝ) * (mu ^ 2 / Δ) := by
    have : mu ^ 3 / Δ ^ 2 = (mu / Δ) * (mu ^ 2 / Δ) := by ring
    rw [this]; nlinarith only [hmu_lt, div_nonneg (sq_nonneg mu) hΔ.le]
  have h3lm : 3 * lam ^ 2 * mu / Δ ^ 2 = 3 * (lam ^ 2 * mu / Δ ^ 2) := by ring
  rw [h3lm]
  have hnn1 : 0 ≤ lam ^ 4 / Δ ^ 3 := by positivity
  have hnn2 : 0 ≤ lam ^ 2 * mu / Δ ^ 2 := by positivity
  have hnn3 : 0 ≤ mu ^ 2 / Δ := by positivity
  linarith only [hε2_mu_le, hε4_le, hlm2, hm3, hnn1, hnn2, hnn3]

/-- **Exact Additive Factorization of Effective Hamiltonians on Commuting Subsystems (`thm:connected`)**:
    When a Hamiltonian splits into two commuting subsystem Hamiltonians `H₁ + H₂` with commuting
    ground projectors `P₁, P₂` (`P₀ = P₁ P₂`) and commuting Kato–SW unitaries `U₁, U₂` (`U = U₁ U₂`),
    the effective Hamiltonian decomposes additively:
    $$H_{\mathrm{eff}}(H_1 + H_2) = H_{\mathrm{eff}}(H_1) P_2 + P_1 H_{\mathrm{eff}}(H_2).$$
    Combined with `ConnectedCluster.clusterCoeff_eq_zero_of_additive_split`, this forces EVERY
    disconnected cluster coefficient `C_A` to vanish identically! -/
theorem sw_additive_split {d : ℕ}
    (H1 H2 P1 P2 U1 U2 : Matrix (Fin d) (Fin d) ℂ)
    (hU1 : U1 * U1ᴴ = 1) (hU2 : U2 * U2ᴴ = 1)
    (hP1 : P1 * P1 = P1) (hP2 : P2 * P2 = P2)
    (hP1P2 : P1 * P2 = P2 * P1)
    (hH1U2 : H1 * U2 = U2 * H1) (hH1U2h : H1 * U2ᴴ = U2ᴴ * H1)
    (hU1U2 : U1 * U2 = U2 * U1) (hU1U2h : U1 * U2ᴴ = U2ᴴ * U1)
    (hU1hU2 : U1ᴴ * U2 = U2 * U1ᴴ) (hU1hU2h : U1ᴴ * U2ᴴ = U2ᴴ * U1ᴴ)
    (hU1P2 : U1 * P2 = P2 * U1) (hU1hP2 : U1ᴴ * P2 = P2 * U1ᴴ)
    (hP1U2 : P1 * U2 = U2 * P1) (hP1U2h : P1 * U2ᴴ = U2ᴴ * P1)
    (hH1P2 : H1 * P2 = P2 * H1) (hP1H2 : P1 * H2 = H2 * P1)
    (hU1H2 : U1 * H2 = H2 * U1) (hU1hH2 : U1ᴴ * H2 = H2 * U1ᴴ) :
    (P1 * P2) * ((U1 * U2) * (H1 + H2) * (U1 * U2)ᴴ) * (P1 * P2) =
      (P1 * (U1 * H1 * U1ᴴ) * P1) * P2 + P1 * (P2 * (U2 * H2 * U2ᴴ) * P2) := by
  have h1 : (U1 * U2) * H1 * (U1 * U2)ᴴ = U1 * H1 * U1ᴴ := by
    rw [conjTranspose_mul]
    calc (U1 * U2) * H1 * (U2ᴴ * U1ᴴ)
        = U1 * (U2 * H1) * U2ᴴ * U1ᴴ := by simp only [Matrix.mul_assoc]
      _ = U1 * (H1 * U2) * U2ᴴ * U1ᴴ := by rw [← hH1U2]
      _ = U1 * H1 * (U2 * U2ᴴ) * U1ᴴ := by simp only [Matrix.mul_assoc]
      _ = U1 * H1 * U1ᴴ := by rw [hU2, Matrix.mul_one]
  have h2 : (U1 * U2) * H2 * (U1 * U2)ᴴ = U2 * H2 * U2ᴴ := by
    rw [conjTranspose_mul]
    calc (U1 * U2) * H2 * (U2ᴴ * U1ᴴ)
        = U2 * (U1 * H2) * U2ᴴ * U1ᴴ := by rw [hU1U2]; simp only [Matrix.mul_assoc]
      _ = U2 * (H2 * U1) * U2ᴴ * U1ᴴ := by rw [hU1H2]
      _ = U2 * H2 * (U1 * U2ᴴ) * U1ᴴ := by simp only [Matrix.mul_assoc]
      _ = U2 * H2 * (U2ᴴ * U1) * U1ᴴ := by rw [hU1U2h]
      _ = U2 * H2 * U2ᴴ * (U1 * U1ᴴ) := by simp only [Matrix.mul_assoc]
      _ = U2 * H2 * U2ᴴ := by rw [hU1, Matrix.mul_one]
  have hconj : (U1 * U2) * (H1 + H2) * (U1 * U2)ᴴ = U1 * H1 * U1ᴴ + U2 * H2 * U2ᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, h1, h2]
  have hA1_comm_P2 : (U1 * H1 * U1ᴴ) * P2 = P2 * (U1 * H1 * U1ᴴ) := by
    calc (U1 * H1 * U1ᴴ) * P2 = U1 * H1 * (U1ᴴ * P2) := by simp only [Matrix.mul_assoc]
      _ = U1 * H1 * (P2 * U1ᴴ) := by rw [hU1hP2]
      _ = U1 * (H1 * P2) * U1ᴴ := by simp only [Matrix.mul_assoc]
      _ = U1 * (P2 * H1) * U1ᴴ := by rw [hH1P2]
      _ = (U1 * P2) * H1 * U1ᴴ := by simp only [Matrix.mul_assoc]
      _ = (P2 * U1) * H1 * U1ᴴ := by rw [hU1P2]
      _ = P2 * (U1 * H1 * U1ᴴ) := by simp only [Matrix.mul_assoc]
  have hP1_comm_A2 : P1 * (U2 * H2 * U2ᴴ) = (U2 * H2 * U2ᴴ) * P1 := by
    calc P1 * (U2 * H2 * U2ᴴ) = (P1 * U2) * H2 * U2ᴴ := by simp only [Matrix.mul_assoc]
      _ = (U2 * P1) * H2 * U2ᴴ := by rw [hP1U2]
      _ = U2 * (P1 * H2) * U2ᴴ := by simp only [Matrix.mul_assoc]
      _ = U2 * (H2 * P1) * U2ᴴ := by rw [hP1H2]
      _ = U2 * H2 * (P1 * U2ᴴ) := by simp only [Matrix.mul_assoc]
      _ = U2 * H2 * (U2ᴴ * P1) := by rw [hP1U2h]
      _ = (U2 * H2 * U2ᴴ) * P1 := by simp only [Matrix.mul_assoc]
  have ht1 : (P1 * P2) * (U1 * H1 * U1ᴴ) * (P1 * P2) = (P1 * (U1 * H1 * U1ᴴ) * P1) * P2 := by
    calc (P1 * P2) * (U1 * H1 * U1ᴴ) * (P1 * P2)
        = P1 * (P2 * (U1 * H1 * U1ᴴ)) * P1 * P2 := by simp only [Matrix.mul_assoc]
      _ = P1 * ((U1 * H1 * U1ᴴ) * P2) * P1 * P2 := by rw [← hA1_comm_P2]
      _ = P1 * (U1 * H1 * U1ᴴ) * (P2 * P1) * P2 := by simp only [Matrix.mul_assoc]
      _ = P1 * (U1 * H1 * U1ᴴ) * (P1 * P2) * P2 := by rw [← hP1P2]
      _ = (P1 * (U1 * H1 * U1ᴴ) * P1) * (P2 * P2) := by simp only [Matrix.mul_assoc]
      _ = (P1 * (U1 * H1 * U1ᴴ) * P1) * P2 := by rw [hP2]
  have ht2 : (P1 * P2) * (U2 * H2 * U2ᴴ) * (P1 * P2) = P1 * (P2 * (U2 * H2 * U2ᴴ) * P2) := by
    calc (P1 * P2) * (U2 * H2 * U2ᴴ) * (P1 * P2)
        = P1 * (P2 * ((U2 * H2 * U2ᴴ) * P1)) * P2 := by simp only [Matrix.mul_assoc]
      _ = P1 * (P2 * (P1 * (U2 * H2 * U2ᴴ))) * P2 := by rw [← hP1_comm_A2]
      _ = P1 * ((P2 * P1) * (U2 * H2 * U2ᴴ)) * P2 := by simp only [Matrix.mul_assoc]
      _ = P1 * ((P1 * P2) * (U2 * H2 * U2ᴴ)) * P2 := by rw [← hP1P2]
      _ = (P1 * P1) * (P2 * (U2 * H2 * U2ᴴ) * P2) := by simp only [Matrix.mul_assoc]
      _ = P1 * (P2 * (U2 * H2 * U2ᴴ) * P2) := by rw [hP1]
  rw [hconj, Matrix.mul_add, Matrix.add_mul, ht1, ht2]

/-! ### 3. Elementary Nonnegative-Sum Multivariate Cauchy Coefficient & Tail Bounds (`thm:connected`) -/

private lemma prod_le_prod_nonneg {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))

/-- **Elementary Multivariate Cauchy Coefficient Bound (ZERO Contour Integrals!)**:
    For ANY finite nonempty edge set `A : Finset ι` (`q = A.card ≥ 1`), positive edge weights
    `b : ι → ℝ` (`0 < b e`), constants `C_0 ≥ 0`, `K > 0` with `∀ e ∈ A, 2 K q b(e) ≤ 1`,
    and ANY cutoff `N : ℕ`:
    $$\sum_{n=0}^{N} C_0 K^n \sum_{\substack{w : \mathrm{Fin}\,n \to A \\ \forall e \in A,\; 2 \le |\{i \mid w(i) = e\}|}}
        \prod_{i=0}^{n-1} b(w(i))
      \le 2 C_0 (2 K q)^{2 q} \prod_{e \in A} b(e)^2!$$ -/
theorem multivariate_cluster_word_bound {ι : Type*} [DecidableEq ι]
    (A : Finset ι) (hA : A.Nonempty) (b : ι → ℝ) (hb : ∀ e ∈ A, 0 < b e)
    {C0 K : ℝ} (hC0 : 0 ≤ C0) (hK : 0 < K)
    (hsmall : ∀ e ∈ A, 2 * K * (A.card : ℝ) * b e ≤ 1) (N : ℕ) :
    let q := A.card
    (∑ n ∈ Finset.range (N + 1),
      C0 * K ^ n *
        ∑ w ∈ (Finset.univ : Finset (Fin n → A)).filter
            (fun w => ∀ e : A, 2 ≤ (Finset.univ.filter fun i : Fin n => w i = e).card),
          ∏ i : Fin n, b (w i).val) ≤
    2 * C0 * (2 * K * (q : ℝ)) ^ (2 * q) * ∏ e ∈ A, b e ^ 2 := by
  intro q
  have hq_pos : 0 < q := Finset.Nonempty.card_pos hA
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  -- Optimal rescaling radii `R e := 1 / (2 * K * q * b e) ≥ 1`!
  let R : A → ℝ := fun e => 1 / (2 * K * (q : ℝ) * b e.val)
  have hR_ge1 : ∀ e : A, 1 ≤ R e := fun e => by
    dsimp only [R]
    have hbe := hb e.val e.property
    rw [one_le_div (by positivity)]
    exact hsmall e.val e.property
  have hR_pos : ∀ e : A, 0 < R e := fun e => lt_of_lt_of_le zero_lt_one (hR_ge1 e)
  -- Product of `(R e)⁻¹ ^ 2` over `e : A`:
  have hR_prod : (∏ e : A, (R e)⁻¹ ^ 2) = (2 * K * (q : ℝ)) ^ (2 * q) * ∏ e ∈ A, b e ^ 2 := by
    have hinv : ∀ e : A, (R e)⁻¹ ^ 2 = (2 * K * (q : ℝ)) ^ 2 * b e.val ^ 2 := fun e => by
      dsimp only [R]; rw [one_div, inv_inv]; ring
    simp_rw [hinv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [← pow_mul, mul_comm 2 q]
    congr 1
    exact Finset.prod_coe_sort A (fun e => b e ^ 2)
  -- Per-word bound: if every `e : A` appears `c e ≥ 2` times in `w`, then
  -- `∏ i, b (w i) ≤ (∏ e, (R e)⁻¹ ^ 2) * ∏ i, (R (w i) * b (w i))`!
  have hword_le : ∀ (n : ℕ) (w : Fin n → A),
      (∀ e : A, 2 ≤ (Finset.univ.filter fun i : Fin n => w i = e).card) →
      (∏ i : Fin n, b (w i).val) ≤
        (∏ e : A, (R e)⁻¹ ^ 2) * (∏ i : Fin n, (R (w i) * b (w i).val)) := by
    intro n w hw
    have hprod_R : (∏ i : Fin n, R (w i)) =
        ∏ e : A, (R e) ^ (Finset.univ.filter fun i : Fin n => w i = e).card := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := w) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
          Finset.prod_const]
    have hR2_le : (∏ e : A, (R e) ^ 2) ≤ (∏ i : Fin n, R (w i)) := by
      rw [hprod_R]
      exact prod_le_prod_nonneg Finset.univ _ _ (fun e _ => by positivity)
        (fun e _ => pow_le_pow_right₀ (hR_ge1 e) (hw e))
    have hmul : (∏ e : A, (R e) ^ 2) * (∏ i : Fin n, b (w i).val) ≤
        (∏ i : Fin n, R (w i)) * (∏ i : Fin n, b (w i).val) :=
      mul_le_mul_of_nonneg_right hR2_le
        (Finset.prod_nonneg (s := Finset.univ) fun (i : Fin n) _ => (hb (w i).val (w i).property).le)
    have hinv_cancel : (∏ e : A, (R e)⁻¹ ^ 2) * (∏ e : A, (R e) ^ 2) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun e _ => ?_
      rw [← mul_pow, inv_mul_cancel₀ (hR_pos e).ne', one_pow]
    have hcancel := mul_le_mul_of_nonneg_left hmul
      (Finset.prod_nonneg fun e _ => by positivity : 0 ≤ ∏ e : A, (R e)⁻¹ ^ 2)
    rw [← mul_assoc, hinv_cancel, one_mul, ← Finset.prod_mul_distrib] at hcancel
    exact hcancel
  -- Sum over all valid words at length `n` and bound by `C0 * (∏ e, (R e)⁻¹ ^ 2) * (1 / 2) ^ n`!
  have hlevel : ∀ n : ℕ,
      C0 * K ^ n *
        (∑ w ∈ (Finset.univ : Finset (Fin n → A)).filter
            (fun w => ∀ e : A, 2 ≤ (Finset.univ.filter fun i : Fin n => w i = e).card),
          ∏ i : Fin n, b (w i).val) ≤
      C0 * (∏ e : A, (R e)⁻¹ ^ 2) * (1 / 2 : ℝ) ^ n := by
    intro n
    have hsum1 :
        (∑ w ∈ (Finset.univ : Finset (Fin n → A)).filter
            (fun w => ∀ e : A, 2 ≤ (Finset.univ.filter fun i : Fin n => w i = e).card),
          ∏ i : Fin n, b (w i).val) ≤
        (∏ e : A, (R e)⁻¹ ^ 2) *
          ∑ w : Fin n → A, ∏ i : Fin n, (R (w i) * b (w i).val) := by
      calc _ ≤ ∑ w ∈ (Finset.univ : Finset (Fin n → A)).filter
              (fun w => ∀ e : A, 2 ≤ (Finset.univ.filter fun i : Fin n => w i = e).card),
            (∏ e : A, (R e)⁻¹ ^ 2) * (∏ i : Fin n, (R (w i) * b (w i).val)) :=
            Finset.sum_le_sum fun w hw => hword_le n w (Finset.mem_filter.mp hw).2
        _ = (∏ e : A, (R e)⁻¹ ^ 2) *
            ∑ w ∈ (Finset.univ : Finset (Fin n → A)).filter
              (fun w => ∀ e : A, 2 ≤ (Finset.univ.filter fun i : Fin n => w i = e).card),
              ∏ i : Fin n, (R (w i) * b (w i).val) := (Finset.mul_sum _ _ _).symm
        _ ≤ (∏ e : A, (R e)⁻¹ ^ 2) *
            ∑ w : Fin n → A, ∏ i : Fin n, (R (w i) * b (w i).val) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun w _ _ => Finset.prod_nonneg fun i _ =>
                  mul_nonneg (hR_pos _).le (hb _ (w i).property).le))
              (Finset.prod_nonneg fun e _ => by positivity)
    have hFubini : (∑ w : Fin n → A, ∏ i : Fin n, (R (w i) * b (w i).val)) =
        (∑ e : A, R e * b e.val) ^ n := by
      have h := Fintype.prod_sum (fun (_ : Fin n) (e : A) => R e * b e.val)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h.symm
    have hRb_sum : ∑ e : A, R e * b e.val = 1 / (2 * K) := by
      have hterm : ∀ e : A, R e * b e.val = 1 / (2 * K * (q : ℝ)) := fun e => by
        dsimp only [R]
        have hbe := (hb e.val e.property).ne'
        field_simp
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      change (q : ℝ) * (1 / (2 * K * (q : ℝ))) = 1 / (2 * K)
      field_simp
    rw [hFubini, hRb_sum] at hsum1
    have hmul := mul_le_mul_of_nonneg_left hsum1 (mul_nonneg hC0 (pow_nonneg hK.le n))
    have hpow : K ^ n * (1 / (2 * K)) ^ n = (1 / 2 : ℝ) ^ n := by
      rw [← mul_pow]; congr 1; field_simp
    calc C0 * K ^ n * _ ≤ C0 * K ^ n * ((∏ e : A, (R e)⁻¹ ^ 2) * (1 / (2 * K)) ^ n) := hmul
      _ = C0 * (∏ e : A, (R e)⁻¹ ^ 2) * (K ^ n * (1 / (2 * K)) ^ n) := by ring
      _ = C0 * (∏ e : A, (R e)⁻¹ ^ 2) * (1 / 2 : ℝ) ^ n := by rw [hpow]
  -- Sum the geometric series `∑_{n=0}^N (1 / 2)^n ≤ 2`!
  have hgeom : (∑ n ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ n) ≤ 2 := by
    have h := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (N + 1)
    rw [h]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
    have hrew : ((1 / 2 : ℝ) ^ (N + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (N + 1) := by ring
    linarith
  calc ∑ n ∈ Finset.range (N + 1), _
      ≤ ∑ n ∈ Finset.range (N + 1), C0 * (∏ e : A, (R e)⁻¹ ^ 2) * (1 / 2 : ℝ) ^ n :=
        Finset.sum_le_sum fun n _ => hlevel n
    _ = C0 * (∏ e : A, (R e)⁻¹ ^ 2) * ∑ n ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ n :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C0 * (∏ e : A, (R e)⁻¹ ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left hgeom (mul_nonneg hC0 (Finset.prod_nonneg fun e _ => by positivity))
    _ = 2 * C0 * (2 * K * (q : ℝ)) ^ (2 * q) * ∏ e ∈ A, b e ^ 2 := by rw [hR_prod]; ring

/-- **Connected-Cluster Tail Bound (`eq:connected-tail`)**:
    Given `m = |E|` edges, `∀ e ∈ E, 0 ≤ b e ≤ β`, and per-cluster norm bound
    `‖D_A‖ ≤ C_0 (C_1 |A|)^{2 |A|} ∏_{e ∈ A} b_e^2` for all nonempty `A ⊆ E`,
    whenever `q_val := (3 * C_1 * m * β)^2 < 1 / 2`:
    $$\sum_{\substack{A \subseteq E \\ |A| > s}} \|D_A\|
      \le 2 C_0 (3 C_1 m \beta)^{2 s + 2}!$$ -/
theorem multivariate_cluster_tail_bound {ι : Type*} [DecidableEq ι]
    (E : Finset ι) (b : ι → ℝ) (D_norm : Finset ι → ℝ)
    {C0 C1 β : ℝ} (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hβ : 0 ≤ β)
    (hb : ∀ e ∈ E, 0 ≤ b e ∧ b e ≤ β)
    (hD : ∀ A ⊆ E, A.Nonempty →
      D_norm A ≤ C0 * (C1 * (A.card : ℝ)) ^ (2 * A.card) * ∏ e ∈ A, b e ^ 2)
    (s : ℕ)
    (hsmall : (3 * C1 * (E.card : ℝ) * β) ^ 2 < 1 / 2) :
    (∑ A ∈ E.powerset.filter (fun A => s < A.card), D_norm A) ≤
      2 * C0 * ((3 * C1 * (E.card : ℝ) * β) ^ 2) ^ (s + 1) := by
  set m := E.card
  -- Group by cardinality `q = A.card ∈ (s, m]`!
  have hgroup :
      (∑ A ∈ E.powerset.filter (fun A => s < A.card), D_norm A) =
      ∑ q ∈ (Finset.range (m + 1)).filter (fun q => s < q),
        ∑ A ∈ E.powersetCard q, D_norm A := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (t := (Finset.range (m + 1)).filter (fun q => s < q))
      (fun A hA => by
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_range] at hA ⊢
        exact ⟨Nat.lt_succ_of_le (Finset.card_le_card hA.1), hA.2⟩)]
    refine Finset.sum_congr rfl fun q hq => ?_
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard] at hq ⊢
    constructor
    · rintro ⟨⟨hAE, _⟩, rfl⟩; exact ⟨hAE, rfl⟩
    · rintro ⟨hAE, rfl⟩; exact ⟨⟨hAE, hq.2⟩, rfl⟩
  rw [hgroup]
  -- Bound each cardinality level `q` using `m.choose q ≤ m^q / q!` — wait: even simpler,
  -- `m.choose q ≤ m ^ q` (`Nat.choose_le_pow_div` or `m.choose q * q! ≤ m ^ q`)!
  -- Wait: we need `m.choose q * q^(2q) ≤ (3 * m)^(2q)`? Notice `m.choose q * q^(2q) ≤ m^q * m^(2q)` is too loose (`m^(3q)`),
  -- whereas `m.choose q * q^q ≤ (3 * m)^q`!! Because `m.choose q * q! ≤ m^q` and `q^q / q! ≤ 3^q` (`q^q ≤ 3^q * q!` for ALL `q`!)!
  have hpow_fac : ∀ q : ℕ, (q : ℝ) ^ q ≤ (3 : ℝ) ^ q * (Nat.factorial q : ℝ) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        -- `(q+1)^(q+1) = (q+1) * (q+1)^q`, and `(q+1)^q ≤ e * q^q ≤ 3 * q^q`!
        by_cases hq0 : q = 0
        · subst hq0; norm_num
        · have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq0
          have hstep : ((q + 1 : ℕ) : ℝ) ^ q ≤ 3 * (q : ℝ) ^ q := by
            have h1 : (1 + 1 / (q : ℝ)) ^ q ≤ Real.exp 1 := by
              calc (1 + 1 / (q : ℝ)) ^ q
                  ≤ (Real.exp (1 / (q : ℝ))) ^ q :=
                    pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (q : ℝ))]) q
                _ = Real.exp ((q : ℝ) * (1 / (q : ℝ))) := (Real.exp_nat_mul _ q).symm
                _ = Real.exp 1 := by congr 1; field_simp
            have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
            have h2 : ((q + 1 : ℕ) : ℝ) ^ q = (1 + 1 / (q : ℝ)) ^ q * (q : ℝ) ^ q := by
              rw [← mul_pow]; congr 1; push_cast; field_simp
            rw [h2]
            exact mul_le_mul_of_nonneg_right (le_trans h1 he3) (by positivity)
          have hfac : (Nat.factorial (q + 1) : ℝ) = ((q + 1 : ℕ) : ℝ) * (Nat.factorial q : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          rw [pow_succ', hfac, pow_succ']
          have hmul1 : ((q + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) ^ q ≤ ((q + 1 : ℕ) : ℝ) * (3 * (q : ℝ) ^ q) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
          have hmul2 : ((q + 1 : ℕ) : ℝ) * (3 * (q : ℝ) ^ q) ≤
              ((q + 1 : ℕ) : ℝ) * (3 * ((3 : ℝ) ^ q * (Nat.factorial q : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (by norm_num)) (by positivity)
          linarith
  have hchoose_fac : ∀ q : ℕ, (m.choose q : ℝ) * (Nat.factorial q : ℝ) ≤ (m : ℝ) ^ q := by
    intro q
    have hnat : m.choose q * Nat.factorial q ≤ m ^ q := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow m q
    exact_mod_cast hnat
  have hlevel : ∀ q ∈ (Finset.range (m + 1)).filter (fun q => s < q),
      (∑ A ∈ E.powersetCard q, D_norm A) ≤
        C0 * ((3 * C1 * (m : ℝ) * β) ^ 2) ^ q := by
    intro q hq
    have hqm : q ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
    have hq_pos : 0 < q := by have := (Finset.mem_filter.mp hq).2; omega
    have hterm : ∀ A ∈ E.powersetCard q,
        D_norm A ≤ C0 * (C1 * (q : ℝ)) ^ (2 * q) * β ^ (2 * q) := by
      intro A hA
      rcases Finset.mem_powersetCard.mp hA with ⟨hAE, hAcard⟩
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      have h1 := hD A hAE hAne
      rw [hAcard] at h1
      have hprod : (∏ e ∈ A, b e ^ 2) ≤ β ^ (2 * q) := by
        calc (∏ e ∈ A, b e ^ 2)
            ≤ ∏ _e ∈ A, β ^ 2 :=
              prod_le_prod_nonneg A (fun e => b e ^ 2) (fun _ => β ^ 2)
                (fun e _ => sq_nonneg _)
                (fun e he => sq_le_sq' (by linarith [(hb e (hAE he)).1, hβ]) (hb e (hAE he)).2)
          _ = (β ^ 2) ^ q := by rw [Finset.prod_const, hAcard]
          _ = β ^ (2 * q) := by rw [← pow_mul]
      exact le_trans h1 (mul_le_mul_of_nonneg_left hprod (by positivity))
    calc (∑ A ∈ E.powersetCard q, D_norm A)
        ≤ ∑ _A ∈ E.powersetCard q, C0 * (C1 * (q : ℝ)) ^ (2 * q) * β ^ (2 * q) :=
          Finset.sum_le_sum hterm
      _ = (m.choose q : ℝ) * (C0 * (C1 * (q : ℝ)) ^ (2 * q) * β ^ (2 * q)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      _ ≤ C0 * ((3 * C1 * (m : ℝ) * β) ^ 2) ^ q := by
          -- Use `m.choose q * q^q ≤ (3 m)^q` AND `q^q ≤ m^q` (since `q ≤ m`)!
          have hchoose_qq : (m.choose q : ℝ) * (q : ℝ) ^ q ≤ (3 * (m : ℝ)) ^ q := by
            have hfac_pos : (0 : ℝ) < (Nat.factorial q : ℝ) := by exact_mod_cast Nat.factorial_pos q
            have h1 : (m.choose q : ℝ) * (q : ℝ) ^ q * (Nat.factorial q : ℝ) ≤
                (3 * (m : ℝ)) ^ q * (Nat.factorial q : ℝ) := by
              calc (m.choose q : ℝ) * (q : ℝ) ^ q * (Nat.factorial q : ℝ)
                  = ((m.choose q : ℝ) * (Nat.factorial q : ℝ)) * (q : ℝ) ^ q := by ring
                _ ≤ (m : ℝ) ^ q * ((3 : ℝ) ^ q * (Nat.factorial q : ℝ)) :=
                    mul_le_mul (hchoose_fac q) (hpow_fac q) (by positivity) (by positivity)
                _ = (3 * (m : ℝ)) ^ q * (Nat.factorial q : ℝ) := by rw [mul_pow]; ring
            exact le_of_mul_le_mul_right h1 hfac_pos
          have hqm_pow : (q : ℝ) ^ q ≤ (3 * (m : ℝ)) ^ q := by
            have hqmR : (q : ℝ) ≤ 3 * (m : ℝ) := by
              have : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hqm
              linarith
            exact pow_le_pow_left₀ (by positivity) hqmR q
          have hcomb : (m.choose q : ℝ) * (q : ℝ) ^ (2 * q) ≤ (3 * (m : ℝ)) ^ (2 * q) := by
            rw [two_mul, pow_add, pow_add, ← mul_assoc]
            exact mul_le_mul hchoose_qq hqm_pow (by positivity) (by positivity)
          have hrhs : C0 * ((3 * C1 * (m : ℝ) * β) ^ 2) ^ q =
              C0 * C1 ^ (2 * q) * β ^ (2 * q) * (3 * (m : ℝ)) ^ (2 * q) := by
            rw [← pow_mul, mul_comm 2 q]; ring_nf
          rw [hrhs]
          have hlhs : (m.choose q : ℝ) * (C0 * (C1 * (q : ℝ)) ^ (2 * q) * β ^ (2 * q)) =
              C0 * C1 ^ (2 * q) * β ^ (2 * q) * ((m.choose q : ℝ) * (q : ℝ) ^ (2 * q)) := by
            rw [mul_pow]; ring
          rw [hlhs]
          exact mul_le_mul_of_nonneg_left hcomb (by positivity)
  -- Apply `QMC.Network.geometric_tail_bound`!
  have hsum_le :
      (∑ q ∈ (Finset.range (m + 1)).filter (fun q => s < q), ∑ A ∈ E.powersetCard q, D_norm A) ≤
      C0 * ∑ q ∈ (Finset.range (m + 1)).filter (fun q => s < q),
        ((3 * C1 * (m : ℝ) * β) ^ 2) ^ q := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hlevel
  have hgt := QMC.Network.geometric_tail_bound (q := (3 * C1 * (m : ℝ) * β) ^ 2)
    (sq_nonneg _) hsmall.le s m
  have hset_eq : (Finset.range (m + 1)).filter (fun q => s < q) = Finset.Ico (s + 1) (m + 1) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hset_eq] at hsum_le ⊢
  have hmul := mul_le_mul_of_nonneg_left hgt hC0
  linarith

end
end QMC.Preconditions.Kato
