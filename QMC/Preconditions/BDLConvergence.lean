import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import QMC.Preconditions.BDL

/-!
# BDL Schrieffer–Wolff Isospectrality, Weyl Perturbation, and Multi-Scale Error Bounds

Extends `QMC.Preconditions.BDL` (Lemmas 2.4 & 3.5 + 2nd-order SW) with the spectral perturbation
and multi-scale composition theorems required for Sections 6–8 (BDL Sec. 3):

1. **Operator-Norm & Rayleigh-Bound Calculus (`opNormBound`, `rayleighBound`)**:
   - `rayleighBound_of_opNormBound`: `‖A v‖ ≤ M ‖v‖ → |Re ⟨v, A v⟩| ≤ M ‖v‖²` (Cauchy–Schwarz)
   - `opNormBound_mul`, `opNormBound_add`, `opNormBound_sub`, `opNormBound_adPow`:
     `‖ad_S^k(A)‖ ≤ (2 s)^k a` for `‖S‖ ≤ s`, `‖A‖ ≤ a`
2. **Exact BDL Effective-Hamiltonian Isospectrality (`bdl_effectiveHam_isospectral`)**:
   For any `D : DirectRotationData n` with `D.W * D.Wᴴ = D.P₀`, the Rayleigh-quotient image
   of `D.effectiveHam H = D.W * H * D.Wᴴ` on unit vectors in `ran D.P₀` is IDENTICAL to the
   Rayleigh-quotient image of `H` on unit vectors in `ran D.P`.
3. **Weyl's Ground-Energy Perturbation Theorem (`weyl_groundEnergy_perturbation`) &
   Unitary Invariance (`matGroundEnergy_unitary_conj`)**:
   - `|E_0(A) - E_0(B)| ≤ ε` whenever `|Re ⟨v, (A - B) v⟩| ≤ ε ‖v‖²` for all `v`
   - `E_0(U * A * Uᴴ) = E_0(A)` for every unitary `U`
4. **Factorial-Geometric Tail Bound for the Adjoint BCH Series (`adSeries_tail_bound`)**:
   For `0 ≤ r < 1` and any `m, N : ℕ`, `∑_{k=m+1}^{m+N} r^k / k! ≤ r^(m+1) / (1 - r)`
   (controlling the BDL Schrieffer–Wolff truncation remainder `∑_{k ≥ m+1} ad_S^k(H) / k!`).
5. **Multi-Scale Simulation Composition (`multiscale_simulation_chain`, `three_scale_simulation_bound`)**:
   Chains an arbitrary sequence of effective-Hamiltonian reductions
   `|E_j - c_j - s_j E_{j+1}| ≤ ε_j` into a single end-to-end ground-energy approximation
   `|E_0 - C_tot - S_tot E_L| ≤ ∑_j (∏_{i < j} s_i) ε_j`, specializing to 3-tier
   hierarchy (physical → intermediate `Γ` → cubic ladders → source `K`) with total error
   `≤ S δ / 4` ready for `decision_threshold_soundness`!
-/

namespace QMC.Preconditions.BDL

open Matrix BigOperators Finset

noncomputable section

/-! ### 1. Operator-Norm & Rayleigh-Bound Calculus -/

/-- Squared Euclidean norm `‖v‖² = Re ⟨v, v⟩ = ∑_i |v_i|²` on `n → ℂ`. -/
def vNormSq {n : Type*} [Fintype n] (v : n → ℂ) : ℝ :=
  ∑ i : n, Complex.normSq (v i)

lemma vNormSq_eq_dot_re {n : Type*} [Fintype n] (v : n → ℂ) :
    (star v ⬝ᵥ v).re = vNormSq v := by
  simp only [dotProduct, vNormSq, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

lemma vNormSq_nonneg {n : Type*} [Fintype n] (v : n → ℂ) : 0 ≤ vNormSq v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- Cauchy–Schwarz on `n → ℂ`: `(Re ⟨u, v⟩)² ≤ ‖u‖² ‖v‖²`. -/
theorem re_dot_sq_le_vNormSq_mul {n : Type*} [Fintype n] (u v : n → ℂ) :
    ((star u ⬝ᵥ v).re) ^ 2 ≤ vNormSq u * vNormSq v := by
  have hre_le : |(star u ⬝ᵥ v).re| ≤ ∑ i : n, ‖u i‖ * ‖v i‖ := by
    calc |(star u ⬝ᵥ v).re|
        ≤ ‖star u ⬝ᵥ v‖ := Complex.abs_re_le_norm _
      _ = ‖∑ i : n, star (u i) * v i‖ := rfl
      _ ≤ ∑ i : n, ‖star (u i) * v i‖ := norm_sum_le _ _
      _ = ∑ i : n, ‖u i‖ * ‖v i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, RCLike.star_def, Complex.norm_conj]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : n => ‖u i‖) (fun i : n => ‖v i‖)
  have hnu : ∑ i : n, ‖u i‖ ^ 2 = vNormSq u := by
    unfold vNormSq; refine Finset.sum_congr rfl fun i _ => (Complex.normSq_eq_norm_sq (u i)).symm
  have hnv : ∑ i : n, ‖v i‖ ^ 2 = vNormSq v := by
    unfold vNormSq; refine Finset.sum_congr rfl fun i _ => (Complex.normSq_eq_norm_sq (v i)).symm
  rw [hnu, hnv] at hcs
  have h1 : ((star u ⬝ᵥ v).re) ^ 2 = |(star u ⬝ᵥ v).re| ^ 2 := (sq_abs _).symm
  rw [h1]
  exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hre_le 2) hcs

/-- Operator-norm bound `‖A‖_op ≤ M` expressed directly as `∀ v, ‖A v‖² ≤ M² ‖v‖²`. -/
def opNormBound {n : Type*} [Fintype n] (A : Matrix n n ℂ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ v : n → ℂ, vNormSq (A *ᵥ v) ≤ M ^ 2 * vNormSq v

/-- Rayleigh-quotient bound `|Re ⟨v, A v⟩| ≤ M ‖v‖²`. -/
def rayleighBound {n : Type*} [Fintype n] (A : Matrix n n ℂ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ v : n → ℂ, |(star v ⬝ᵥ (A *ᵥ v)).re| ≤ M * vNormSq v

/-- Operator-norm bound implies Rayleigh-quotient bound (`Cauchy–Schwarz`). -/
theorem rayleighBound_of_opNormBound {n : Type*} [Fintype n] {A : Matrix n n ℂ} {M : ℝ}
    (h : opNormBound A M) : rayleighBound A M := by
  refine ⟨h.1, fun v => ?_⟩
  have hcs := re_dot_sq_le_vNormSq_mul v (A *ᵥ v)
  have hv := vNormSq_nonneg v
  have hAv := h.2 v
  have hsq : ((star v ⬝ᵥ (A *ᵥ v)).re) ^ 2 ≤ (M * vNormSq v) ^ 2 := by
    calc ((star v ⬝ᵥ (A *ᵥ v)).re) ^ 2
        ≤ vNormSq v * vNormSq (A *ᵥ v) := hcs
      _ ≤ vNormSq v * (M ^ 2 * vNormSq v) := mul_le_mul_of_nonneg_left hAv hv
      _ = (M * vNormSq v) ^ 2 := by ring
  have hrhs_nn : 0 ≤ M * vNormSq v := mul_nonneg h.1 hv
  have habs_sq : |(star v ⬝ᵥ (A *ᵥ v)).re| ^ 2 ≤ (M * vNormSq v) ^ 2 := by
    rwa [sq_abs]
  nlinarith [abs_nonneg (star v ⬝ᵥ (A *ᵥ v)).re]

/-- Submultiplicativity of `opNormBound`: `‖A B‖ ≤ M_A M_B`. -/
theorem opNormBound_mul {n : Type*} [Fintype n] {A B : Matrix n n ℂ} {MA MB : ℝ}
    (hA : opNormBound A MA) (hB : opNormBound B MB) :
    opNormBound (A * B) (MA * MB) := by
  refine ⟨mul_nonneg hA.1 hB.1, fun v => ?_⟩
  rw [← mulVec_mulVec]
  calc vNormSq (A *ᵥ (B *ᵥ v))
      ≤ MA ^ 2 * vNormSq (B *ᵥ v) := hA.2 (B *ᵥ v)
    _ ≤ MA ^ 2 * (MB ^ 2 * vNormSq v) := mul_le_mul_of_nonneg_left (hB.2 v) (sq_nonneg MA)
    _ = (MA * MB) ^ 2 * vNormSq v := by ring

/-- Triangle inequality for `vNormSq`: `‖u + w‖² ≤ (a + b)²` when `‖u‖ ≤ a`, `‖w‖ ≤ b`
    (proved algebraically without `Real.sqrt`: `‖u + w‖² = ‖u‖² + 2 Re ⟨u, w⟩ + ‖w‖²`). -/
lemma vNormSq_add_le {n : Type*} [Fintype n] (u w : n → ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : vNormSq u ≤ a ^ 2) (hw : vNormSq w ≤ b ^ 2) :
    vNormSq (u + w) ≤ (a + b) ^ 2 := by
  have hexp : vNormSq (u + w) = vNormSq u + 2 * (star u ⬝ᵥ w).re + vNormSq w := by
    rw [← vNormSq_eq_dot_re, ← vNormSq_eq_dot_re, ← vNormSq_eq_dot_re]
    have hdot : star (u + w) ⬝ᵥ (u + w) =
        star u ⬝ᵥ u + star u ⬝ᵥ w + star w ⬝ᵥ u + star w ⬝ᵥ w := by
      simp only [star_add, add_dotProduct, dotProduct_add]; ring
    have hconj : (star w ⬝ᵥ u).re = (star u ⬝ᵥ w).re := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdot, Complex.add_re, Complex.add_re, Complex.add_re, hconj]
    ring
  have hcs := re_dot_sq_le_vNormSq_mul u w
  have hprod : vNormSq u * vNormSq w ≤ (a * b) ^ 2 := by
    calc vNormSq u * vNormSq w
        ≤ a ^ 2 * b ^ 2 := mul_le_mul hu hw (vNormSq_nonneg w) (sq_nonneg a)
      _ = (a * b) ^ 2 := by ring
  have hre : (star u ⬝ᵥ w).re ≤ a * b := by nlinarith [mul_nonneg ha hb]
  rw [hexp]
  nlinarith

theorem opNormBound_add {n : Type*} [Fintype n] {A B : Matrix n n ℂ} {MA MB : ℝ}
    (hA : opNormBound A MA) (hB : opNormBound B MB) :
    opNormBound (A + B) (MA + MB) := by
  refine ⟨add_nonneg hA.1 hB.1, fun v => ?_⟩
  rw [add_mulVec]
  set nv : ℝ := Real.sqrt (vNormSq v)
  have hnv : 0 ≤ nv := Real.sqrt_nonneg _
  have hnv2 : nv ^ 2 = vNormSq v := Real.sq_sqrt (vNormSq_nonneg v)
  have h1 : vNormSq (A *ᵥ v) ≤ (MA * nv) ^ 2 := by rw [mul_pow, hnv2]; exact hA.2 v
  have h2 : vNormSq (B *ᵥ v) ≤ (MB * nv) ^ 2 := by rw [mul_pow, hnv2]; exact hB.2 v
  have hsum := vNormSq_add_le (A *ᵥ v) (B *ᵥ v) (mul_nonneg hA.1 hnv) (mul_nonneg hB.1 hnv) h1 h2
  have hrhs : (MA * nv + MB * nv) ^ 2 = (MA + MB) ^ 2 * vNormSq v := by
    calc (MA * nv + MB * nv) ^ 2 = (MA + MB) ^ 2 * nv ^ 2 := by ring
      _ = (MA + MB) ^ 2 * vNormSq v := by rw [hnv2]
  linarith

theorem opNormBound_neg {n : Type*} [Fintype n] {A : Matrix n n ℂ} {M : ℝ}
    (hA : opNormBound A M) : opNormBound (-A) M := by
  refine ⟨hA.1, fun v => ?_⟩
  have hneg : vNormSq ((-A) *ᵥ v) = vNormSq (A *ᵥ v) := by
    unfold vNormSq; refine Finset.sum_congr rfl fun i _ => ?_
    simp [neg_mulVec, Complex.normSq_neg]
  rw [hneg]; exact hA.2 v

theorem opNormBound_sub {n : Type*} [Fintype n] {A B : Matrix n n ℂ} {MA MB : ℝ}
    (hA : opNormBound A MA) (hB : opNormBound B MB) :
    opNormBound (A - B) (MA + MB) := by
  rw [sub_eq_add_neg]; exact opNormBound_add hA (opNormBound_neg hB)

/-- Adjoint commutator `ad_S(A) = [S, A] = S A - A S` and its `k`-th iterate `ad_S^k(A)`. -/
def adOp {n : Type*} [Fintype n] (S A : Matrix n n ℂ) : Matrix n n ℂ :=
  S * A - A * S

def adPow {n : Type*} [Fintype n] (S : Matrix n n ℂ) : ℕ → Matrix n n ℂ → Matrix n n ℂ
  | 0, A => A
  | k + 1, A => adOp S (adPow S k A)

/-- **Exact commutator-power operator-norm bound**: `‖ad_S^k(A)‖ ≤ (2 s)^k a`. -/
theorem opNormBound_adPow {n : Type*} [Fintype n] {S A : Matrix n n ℂ} {s a : ℝ}
    (hS : opNormBound S s) (hA : opNormBound A a) :
    ∀ k : ℕ, opNormBound (adPow S k A) ((2 * s) ^ k * a)
  | 0 => by simpa [adPow] using hA
  | k + 1 => by
      simp only [adPow, adOp]
      have ih := opNormBound_adPow hS hA k
      have h1 := opNormBound_mul hS ih
      have h2 := opNormBound_mul ih hS
      have hsub := opNormBound_sub h1 h2
      have hval : s * ((2 * s) ^ k * a) + (2 * s) ^ k * a * s = (2 * s) ^ (k + 1) * a := by
        rw [pow_succ]; ring
      rwa [hval] at hsub

/-! ### 2. Exact Isospectrality of the BDL Effective Hamiltonian (`BDL Section 3`) -/

/-- **Exact Isospectrality of `H_eff = W H Wᴴ` (`BDL Section 3.1`)**:
    For any `D : DirectRotationData n` with `D.W * D.Wᴴ = D.P₀` (and `D.Wᴴ * D.W = D.P` proved
    in `W_conjTranspose_mul_W`), the set of Rayleigh quotients of `D.effectiveHam H` on unit
    vectors in `ran D.P₀` equals the set of Rayleigh quotients of `H` on unit vectors in `ran D.P`! -/
theorem bdl_effectiveHam_isospectral {n : Type*} [Fintype n] [DecidableEq n]
    (D : DirectRotationData n) (hcoiso : D.W * D.Wᴴ = D.P₀) (H : Matrix n n ℂ) :
    { r : ℝ | ∃ v : n → ℂ, D.P₀ *ᵥ v = v ∧ vNormSq v = 1 ∧ (star v ⬝ᵥ (D.effectiveHam H *ᵥ v)).re = r } =
    { r : ℝ | ∃ w : n → ℂ, D.P *ᵥ w = w ∧ vNormSq w = 1 ∧ (star w ⬝ᵥ (H *ᵥ w)).re = r } := by
  have hiso : D.Wᴴ * D.W = D.P := D.W_conjTranspose_mul_W
  have hWr : D.W * D.P = D.W := D.W_right
  have hWl : D.P₀ * D.W = D.W := D.W_left
  have hWd_l : D.P * D.Wᴴ = D.Wᴴ := by
    have h := congrArg Matrix.conjTranspose hWr
    rwa [conjTranspose_mul, D.hP_herm.eq] at h
  ext r
  constructor
  · rintro ⟨v, hvP0, hv1, rfl⟩
    refine ⟨D.Wᴴ *ᵥ v, ?_, ?_, ?_⟩
    · rw [mulVec_mulVec, hWd_l]
    · rw [← vNormSq_eq_dot_re]
      have h1 : star (D.Wᴴ *ᵥ v) ⬝ᵥ (D.Wᴴ *ᵥ v) = star v ⬝ᵥ v := by
        calc star (D.Wᴴ *ᵥ v) ⬝ᵥ (D.Wᴴ *ᵥ v)
            = (star v ᵥ* D.W) ⬝ᵥ (D.Wᴴ *ᵥ v) := by rw [star_mulVec, conjTranspose_conjTranspose]
          _ = star v ⬝ᵥ ((D.W * D.Wᴴ) *ᵥ v) := by rw [← dotProduct_mulVec, mulVec_mulVec]
          _ = star v ⬝ᵥ v := by rw [hcoiso, hvP0]
      rw [h1, vNormSq_eq_dot_re, hv1]
    · unfold DirectRotationData.effectiveHam
      have h1 : star (D.Wᴴ *ᵥ v) ⬝ᵥ (H *ᵥ (D.Wᴴ *ᵥ v)) =
          star v ⬝ᵥ ((D.W * H * D.Wᴴ) *ᵥ v) := by
        calc star (D.Wᴴ *ᵥ v) ⬝ᵥ (H *ᵥ (D.Wᴴ *ᵥ v))
            = (star v ᵥ* D.W) ⬝ᵥ ((H * D.Wᴴ) *ᵥ v) := by
                rw [star_mulVec, conjTranspose_conjTranspose, mulVec_mulVec]
          _ = star v ⬝ᵥ ((D.W * (H * D.Wᴴ)) *ᵥ v) := by
                rw [← dotProduct_mulVec, mulVec_mulVec]
          _ = star v ⬝ᵥ ((D.W * H * D.Wᴴ) *ᵥ v) := by rw [Matrix.mul_assoc]
      rw [h1]
  · rintro ⟨w, hwP, hw1, rfl⟩
    refine ⟨D.W *ᵥ w, ?_, ?_, ?_⟩
    · rw [mulVec_mulVec, hWl]
    · rw [← vNormSq_eq_dot_re]
      have h1 : star (D.W *ᵥ w) ⬝ᵥ (D.W *ᵥ w) = star w ⬝ᵥ w := by
        calc star (D.W *ᵥ w) ⬝ᵥ (D.W *ᵥ w)
            = (star w ᵥ* D.Wᴴ) ⬝ᵥ (D.W *ᵥ w) := by rw [star_mulVec]
          _ = star w ⬝ᵥ ((D.Wᴴ * D.W) *ᵥ w) := by rw [← dotProduct_mulVec, mulVec_mulVec]
          _ = star w ⬝ᵥ w := by rw [hiso, hwP]
      rw [h1, vNormSq_eq_dot_re, hw1]
    · unfold DirectRotationData.effectiveHam
      have h1 : star (D.W *ᵥ w) ⬝ᵥ ((D.W * H * D.Wᴴ) *ᵥ (D.W *ᵥ w)) =
          star w ⬝ᵥ (H *ᵥ w) := by
        calc star (D.W *ᵥ w) ⬝ᵥ ((D.W * H * D.Wᴴ) *ᵥ (D.W *ᵥ w))
            = (star w ᵥ* D.Wᴴ) ⬝ᵥ (((D.W * H * D.Wᴴ) * D.W) *ᵥ w) := by
                rw [star_mulVec, mulVec_mulVec]
          _ = star w ⬝ᵥ ((D.Wᴴ * ((D.W * H * D.Wᴴ) * D.W)) *ᵥ w) := by
                rw [← dotProduct_mulVec, mulVec_mulVec]
          _ = star w ⬝ᵥ (((D.Wᴴ * D.W) * H * (D.Wᴴ * D.W)) *ᵥ w) := by
                simp only [Matrix.mul_assoc]
          _ = star w ⬝ᵥ ((D.P * H) *ᵥ (D.P *ᵥ w)) := by
                rw [hiso, ← mulVec_mulVec]
          _ = (star w ᵥ* D.P) ⬝ᵥ (H *ᵥ w) := by
                rw [hwP, ← mulVec_mulVec, dotProduct_mulVec]
          _ = star (D.Pᴴ *ᵥ w) ⬝ᵥ (H *ᵥ w) := by
                rw [star_mulVec, conjTranspose_conjTranspose]
          _ = star w ⬝ᵥ (H *ᵥ w) := by rw [D.hP_herm.eq, hwP]
      rw [h1]

/-! ### 3. Weyl Ground-Energy Perturbation & Unitary Invariance -/

/-- Ground-state energy `E_0(A) = inf_{‖v‖² = 1} Re ⟨v, A v⟩` on any finite index type `n`. -/
def matGroundEnergy {n : Type*} [Fintype n] (A : Matrix n n ℂ) : ℝ :=
  sInf { r : ℝ | ∃ v : n → ℂ, vNormSq v = 1 ∧ (star v ⬝ᵥ (A *ᵥ v)).re = r }

private lemma rayleigh_bddBelow {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    BddBelow { r : ℝ | ∃ v : n → ℂ, vNormSq v = 1 ∧ (star v ⬝ᵥ (A *ᵥ v)).re = r } := by
  -- Use crude Frobenius bound `M = ∑ i j, ‖A i j‖`
  let M : ℝ := ∑ i : n, ∑ j : n, ‖A i j‖
  refine ⟨-M, ?_⟩
  rintro r ⟨v, hv1, rfl⟩
  have hv_le : ∀ i : n, ‖v i‖ ≤ 1 := by
    intro i
    have hsq : ‖v i‖ ^ 2 ≤ 1 := by
      rw [Complex.sq_norm]
      calc Complex.normSq (v i) ≤ ∑ j : n, Complex.normSq (v j) :=
            Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i)
        _ = 1 := hv1
    nlinarith [norm_nonneg (v i)]
  have habs : |(star v ⬝ᵥ (A *ᵥ v)).re| ≤ M := by
    calc |(star v ⬝ᵥ (A *ᵥ v)).re|
        ≤ ‖star v ⬝ᵥ (A *ᵥ v)‖ := Complex.abs_re_le_norm _
      _ = ‖∑ i : n, ∑ j : n, star (v i) * (A i j * v j)‖ := by
            simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
      _ ≤ ∑ i : n, ‖∑ j : n, star (v i) * (A i j * v j)‖ := norm_sum_le _ _
      _ ≤ ∑ i : n, ∑ j : n, ‖star (v i) * (A i j * v j)‖ :=
            Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ ≤ ∑ i : n, ∑ j : n, ‖A i j‖ := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, norm_mul, RCLike.star_def, Complex.norm_conj]
            have h1 : ‖v i‖ * (‖A i j‖ * ‖v j‖) ≤ 1 * (‖A i j‖ * 1) := by
              have hA := norm_nonneg (A i j)
              have hvi := norm_nonneg (v i)
              have hvj := norm_nonneg (v j)
              have hAi : ‖A i j‖ * ‖v j‖ ≤ ‖A i j‖ * 1 := mul_le_mul_of_nonneg_left (hv_le j) hA
              exact mul_le_mul (hv_le i) hAi (mul_nonneg hA hvj) zero_le_one
            linarith
  linarith [(abs_le.mp habs).1]

private lemma exists_unit_vec_of_nonempty {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    ∃ v : n → ℂ, vNormSq v = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine ⟨fun i => if i = i₀ then 1 else 0, ?_⟩
  unfold vNormSq
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro j _ hj; simp [hj]
  · intro hm; exact (hm (Finset.mem_univ i₀)).elim

/-- **Weyl's Ground-Energy Perturbation Theorem**:
    If `|Re ⟨v, (A - B) v⟩| ≤ ε ‖v‖²` for all `v`, then `|E_0(A) - E_0(B)| ≤ ε`! -/
theorem weyl_groundEnergy_perturbation {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℂ} {ε : ℝ} (hε : rayleighBound (A - B) ε) :
    |matGroundEnergy A - matGroundEnergy B| ≤ ε := by
  obtain ⟨v₀, hv₀⟩ := exists_unit_vec_of_nonempty (n := n)
  let SA := { r : ℝ | ∃ v : n → ℂ, vNormSq v = 1 ∧ (star v ⬝ᵥ (A *ᵥ v)).re = r }
  let SB := { r : ℝ | ∃ v : n → ℂ, vNormSq v = 1 ∧ (star v ⬝ᵥ (B *ᵥ v)).re = r }
  have hSA_ne : SA.Nonempty := ⟨_, v₀, hv₀, rfl⟩
  have hSB_ne : SB.Nonempty := ⟨_, v₀, hv₀, rfl⟩
  have hSA_bdd := rayleigh_bddBelow A
  have hSB_bdd := rayleigh_bddBelow B
  have hdiff : ∀ v : n → ℂ,
      (star v ⬝ᵥ ((A - B) *ᵥ v)).re = (star v ⬝ᵥ (A *ᵥ v)).re - (star v ⬝ᵥ (B *ᵥ v)).re := by
    intro v
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re]
  rw [abs_le]
  constructor
  · -- `E_0(B) - ε ≤ E_0(A)`
    have hle : matGroundEnergy B - ε ≤ matGroundEnergy A := by
      refine le_csInf hSA_ne ?_
      rintro r ⟨v, hv1, rfl⟩
      have hB : matGroundEnergy B ≤ (star v ⬝ᵥ (B *ᵥ v)).re := csInf_le hSB_bdd ⟨v, hv1, rfl⟩
      have hAB := hε.2 v
      rw [hv1, mul_one, hdiff v] at hAB
      linarith [(abs_le.mp hAB).1]
    linarith
  · -- `E_0(A) - ε ≤ E_0(B)`
    have hle : matGroundEnergy A - ε ≤ matGroundEnergy B := by
      refine le_csInf hSB_ne ?_
      rintro r ⟨v, hv1, rfl⟩
      have hA : matGroundEnergy A ≤ (star v ⬝ᵥ (A *ᵥ v)).re := csInf_le hSA_bdd ⟨v, hv1, rfl⟩
      have hAB := hε.2 v
      rw [hv1, mul_one, hdiff v] at hAB
      linarith [(abs_le.mp hAB).2]
    linarith

/-- **Unitary Invariance of Ground-State Energy**: `E_0(U A Uᴴ) = E_0(A)`. -/
theorem matGroundEnergy_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    (A U : Matrix n n ℂ) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) :
    matGroundEnergy (U * A * Uᴴ) = matGroundEnergy A := by
  unfold matGroundEnergy
  congr 1
  ext r
  constructor
  · rintro ⟨v, hv1, rfl⟩
    refine ⟨Uᴴ *ᵥ v, ?_, ?_⟩
    · rw [← vNormSq_eq_dot_re]
      have h1 : star (Uᴴ *ᵥ v) ⬝ᵥ (Uᴴ *ᵥ v) = star v ⬝ᵥ v := by
        calc star (Uᴴ *ᵥ v) ⬝ᵥ (Uᴴ *ᵥ v)
            = (star v ᵥ* U) ⬝ᵥ (Uᴴ *ᵥ v) := by rw [star_mulVec, conjTranspose_conjTranspose]
          _ = star v ⬝ᵥ ((U * Uᴴ) *ᵥ v) := by rw [← dotProduct_mulVec, mulVec_mulVec]
          _ = star v ⬝ᵥ v := by rw [hUr, one_mulVec]
      rw [h1, vNormSq_eq_dot_re, hv1]
    · have h1 : star (Uᴴ *ᵥ v) ⬝ᵥ (A *ᵥ (Uᴴ *ᵥ v)) = star v ⬝ᵥ ((U * A * Uᴴ) *ᵥ v) := by
        calc star (Uᴴ *ᵥ v) ⬝ᵥ (A *ᵥ (Uᴴ *ᵥ v))
            = (star v ᵥ* U) ⬝ᵥ ((A * Uᴴ) *ᵥ v) := by
                rw [star_mulVec, conjTranspose_conjTranspose, mulVec_mulVec]
          _ = star v ⬝ᵥ ((U * A * Uᴴ) *ᵥ v) := by
                rw [← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc]
      rw [h1]
  · rintro ⟨w, hw1, rfl⟩
    refine ⟨U *ᵥ w, ?_, ?_⟩
    · rw [← vNormSq_eq_dot_re]
      have h1 : star (U *ᵥ w) ⬝ᵥ (U *ᵥ w) = star w ⬝ᵥ w := by
        calc star (U *ᵥ w) ⬝ᵥ (U *ᵥ w)
            = (star w ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ w) := by rw [star_mulVec]
          _ = star w ⬝ᵥ ((Uᴴ * U) *ᵥ w) := by rw [← dotProduct_mulVec, mulVec_mulVec]
          _ = star w ⬝ᵥ w := by rw [hUl, one_mulVec]
      rw [h1, vNormSq_eq_dot_re, hw1]
    · have h1 : star (U *ᵥ w) ⬝ᵥ ((U * A * Uᴴ) *ᵥ (U *ᵥ w)) = star w ⬝ᵥ (A *ᵥ w) := by
        calc star (U *ᵥ w) ⬝ᵥ ((U * A * Uᴴ) *ᵥ (U *ᵥ w))
            = (star w ᵥ* Uᴴ) ⬝ᵥ (((U * A * Uᴴ) * U) *ᵥ w) := by
                rw [star_mulVec, mulVec_mulVec]
          _ = star w ⬝ᵥ (((Uᴴ * U) * A * (Uᴴ * U)) *ᵥ w) := by
                rw [← dotProduct_mulVec, mulVec_mulVec]; simp only [Matrix.mul_assoc]
          _ = star w ⬝ᵥ (A *ᵥ w) := by rw [hUl, one_mul, mul_one]
      rw [h1]

/-! ### 4. Factorial-Geometric Tail Bound for the BDL Adjoint Series -/

/-- **Factorial-Geometric Tail Bound (`BDL Section 3.2`)**:
    For `0 ≤ r < 1` and any truncation order `m` and horizon `N`,
    `∑_{j=0}^{N-1} r^(m + 1 + j) / (m + 1 + j)! ≤ r^(m + 1) / (1 - r)`! -/
theorem adSeries_tail_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m N : ℕ) :
    ∑ j ∈ Finset.range N, r ^ (m + 1 + j) / ((m + 1 + j).factorial : ℝ) ≤
      r ^ (m + 1) / (1 - r) := by
  have hterm : ∀ j ∈ Finset.range N,
      r ^ (m + 1 + j) / ((m + 1 + j).factorial : ℝ) ≤ r ^ (m + 1) * r ^ j := by
    intro j _
    have hfac : (1 : ℝ) ≤ ((m + 1 + j).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (m + 1 + j)
    rw [pow_add]
    exact div_le_self (mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hr0 _)) hfac
  have hgeom : ∑ j ∈ Finset.range N, r ^ j ≤ 1 / (1 - r) := by
    have h1mr : 0 < 1 - r := sub_pos.mpr hr1
    rw [le_div_iff₀ h1mr]
    have hmul : ∀ k : ℕ, (∑ j ∈ Finset.range k, r ^ j) * (1 - r) = 1 - r ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
          ring
    rw [hmul N]
    linarith [pow_nonneg hr0 N]
  calc ∑ j ∈ Finset.range N, r ^ (m + 1 + j) / ((m + 1 + j).factorial : ℝ)
      ≤ ∑ j ∈ Finset.range N, r ^ (m + 1) * r ^ j := Finset.sum_le_sum hterm
    _ = r ^ (m + 1) * ∑ j ∈ Finset.range N, r ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ r ^ (m + 1) * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom (pow_nonneg hr0 _)
    _ = r ^ (m + 1) / (1 - r) := by ring

/-! ### 5. Multi-Scale Effective-Hamiltonian Simulation Composition (Section 8) -/

/-- **General `L`-Stage Effective-Hamiltonian Simulation Composition**:
    Given energies `E : ℕ → ℝ`, shifts `c : ℕ → ℝ`, positive scales `s : ℕ → ℝ`, and
    per-stage simulation errors `ε : ℕ → ℝ` satisfying `|E j - c j - s j * E (j + 1)| ≤ ε j`,
    composing stages `0 .. L-1` yields an explicit total shift `C_tot`, positive total scale
    `S_tot = ∏_{j < L} s j`, and total simulation error bound `∑_{j < L} (∏_{i < j} s i) ε j`! -/
theorem multiscale_simulation_chain (E c s ε : ℕ → ℝ) (hs : ∀ j, 0 < s j)
    (hstep : ∀ j, |E j - c j - s j * E (j + 1)| ≤ ε j) :
    ∀ L : ℕ,
      let S_tot : ℝ := ∏ j ∈ Finset.range L, s j
      let C_tot : ℝ := ∑ j ∈ Finset.range L, (∏ i ∈ Finset.range j, s i) * c j
      let Err_tot : ℝ := ∑ j ∈ Finset.range L, (∏ i ∈ Finset.range j, s i) * ε j
      0 < S_tot ∧ |E 0 - C_tot - S_tot * E L| ≤ Err_tot := by
  intro L
  induction L with
  | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, Finset.sum_empty, sub_zero, one_mul,
        sub_self, abs_zero, le_refl, and_true]
      norm_num
  | succ L ih =>
      dsimp only at ih ⊢
      obtain ⟨hS_pos, hErr⟩ := ih
      have hSL : 0 < s L := hs L
      have hS_succ : ∏ j ∈ Finset.range (L + 1), s j = (∏ j ∈ Finset.range L, s j) * s L :=
        Finset.prod_range_succ s L
      have hC_succ :
          ∑ j ∈ Finset.range (L + 1), (∏ i ∈ Finset.range j, s i) * c j =
          (∑ j ∈ Finset.range L, (∏ i ∈ Finset.range j, s i) * c j) +
          (∏ i ∈ Finset.range L, s i) * c L :=
        Finset.sum_range_succ _ L
      have hE_succ :
          ∑ j ∈ Finset.range (L + 1), (∏ i ∈ Finset.range j, s i) * ε j =
          (∑ j ∈ Finset.range L, (∏ i ∈ Finset.range j, s i) * ε j) +
          (∏ i ∈ Finset.range L, s i) * ε L :=
        Finset.sum_range_succ _ L
      rw [hS_succ, hC_succ, hE_succ]
      refine ⟨mul_pos hS_pos hSL, ?_⟩
      set S_L := ∏ j ∈ Finset.range L, s j
      set C_L := ∑ j ∈ Finset.range L, (∏ i ∈ Finset.range j, s i) * c j
      have hsplit : E 0 - (C_L + S_L * c L) - (S_L * s L) * E (L + 1) =
          (E 0 - C_L - S_L * E L) + S_L * (E L - c L - s L * E (L + 1)) := by ring
      rw [hsplit]
      calc |(E 0 - C_L - S_L * E L) + S_L * (E L - c L - s L * E (L + 1))|
          ≤ |E 0 - C_L - S_L * E L| + |S_L * (E L - c L - s L * E (L + 1))| := abs_add_le _ _
        _ = |E 0 - C_L - S_L * E L| + S_L * |E L - c L - s L * E (L + 1)| := by
              rw [abs_mul, abs_of_pos hS_pos]
        _ ≤ (∑ j ∈ Finset.range L, (∏ i ∈ Finset.range j, s i) * ε j) + S_L * ε L := by
              linarith [mul_le_mul_of_nonneg_left (hstep L) hS_pos.le]

/-- **3-Tier Simulation Assembly**:
    Composing (1) Physical → Intermediate `Γ` (scale `s₁ = J_s`, error `ε₁`),
    (2) Intermediate `Γ` → Cubic Ladders (scale `s₂ = λ^3`, error `ε₂`), and
    (3) Cubic Ladders → Source `K` (scale `s₃`, error `ε₃`),
    if `ε₁ ≤ S_tot δ / 12`, `s₁ ε₂ ≤ S_tot δ / 12`, and `s₁ s₂ ε₃ ≤ S_tot δ / 12`
    (with `S_tot = s₁ s₂ s₃`), then `|E_phys - C_abs - S_tot E_K| ≤ S_tot δ / 4`! -/
theorem three_scale_simulation_bound
    {E_phys E_Γ E_lad E_K c₁ c₂ c₃ s₁ s₂ s₃ ε₁ ε₂ ε₃ δ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs₃ : 0 < s₃)
    (h1 : |E_phys - c₁ - s₁ * E_Γ| ≤ ε₁)
    (h2 : |E_Γ - c₂ - s₂ * E_lad| ≤ ε₂)
    (h3 : |E_lad - c₃ - s₃ * E_K| ≤ ε₃)
    (hb1 : ε₁ ≤ s₁ * s₂ * s₃ * δ / 12)
    (hb2 : s₁ * ε₂ ≤ s₁ * s₂ * s₃ * δ / 12)
    (hb3 : s₁ * s₂ * ε₃ ≤ s₁ * s₂ * s₃ * δ / 12) :
    let S_tot := s₁ * s₂ * s₃
    let C_abs := c₁ + s₁ * c₂ + s₁ * s₂ * c₃
    0 < S_tot ∧ |E_phys - C_abs - S_tot * E_K| ≤ S_tot * δ / 4 := by
  dsimp only
  refine ⟨by positivity, ?_⟩
  have hdecomp : E_phys - (c₁ + s₁ * c₂ + s₁ * s₂ * c₃) - s₁ * s₂ * s₃ * E_K =
      (E_phys - c₁ - s₁ * E_Γ) + s₁ * (E_Γ - c₂ - s₂ * E_lad) +
      (s₁ * s₂) * (E_lad - c₃ - s₃ * E_K) := by ring
  rw [hdecomp]
  have ha1 := abs_add_le ((E_phys - c₁ - s₁ * E_Γ) + s₁ * (E_Γ - c₂ - s₂ * E_lad))
    ((s₁ * s₂) * (E_lad - c₃ - s₃ * E_K))
  have ha2 := abs_add_le (E_phys - c₁ - s₁ * E_Γ) (s₁ * (E_Γ - c₂ - s₂ * E_lad))
  have hm2 : |s₁ * (E_Γ - c₂ - s₂ * E_lad)| ≤ s₁ * ε₂ := by
    rw [abs_mul, abs_of_pos hs₁]; exact mul_le_mul_of_nonneg_left h2 hs₁.le
  have hm3 : |(s₁ * s₂) * (E_lad - c₃ - s₃ * E_K)| ≤ s₁ * s₂ * ε₃ := by
    rw [abs_mul, abs_of_pos (mul_pos hs₁ hs₂)]
    exact mul_le_mul_of_nonneg_left h3 (mul_pos hs₁ hs₂).le
  linarith

end
end QMC.Preconditions.BDL
