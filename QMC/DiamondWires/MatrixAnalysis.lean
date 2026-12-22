import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Tactic
import QMC.DiamondWires.SpinCell

/-!
# Matrix Norms, Trace Norm, Powers–Størmer, Equivariant Polar Decomposition & Uhlmann

Provides the finite-dimensional operator-norm, Hilbert–Schmidt norm, trace-norm,
partial-trace, Powers–Størmer, equivariant polar decomposition, and rotation-equivariant
Uhlmann purification inequalities needed across Sections 4, 5, and 6 of the paper.
-/

namespace QMC.DiamondWires

open Matrix BigOperators QMC.Spin QMC.Reduction QMC.Preconditions.BDL QMC.QMA.SpectralApprox
open scoped Matrix Kronecker

noncomputable section

/-! ## Section 0: General-Index Norm & Rayleigh Abbreviations -/

/-- General-index squared Euclidean norm (definitionally equal to `normSq` on `Fin d`). -/
def normSqG {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ i : ι, Complex.normSq (v i)

/-- General-index real Rayleigh quotient (definitionally equal to `rayleigh` on `Fin d`). -/
def rayleighG {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) : ℝ :=
  (star v ⬝ᵥ (A *ᵥ v)).re

lemma normSqG_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSqG v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private lemma star_mul_self_eq_normSq (z : ℂ) :
    star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]

lemma normSqG_eq_normSq {d : ℕ} (v : Fin d → ℂ) : normSqG v = normSq v := rfl
lemma rayleighG_eq_rayleigh {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    rayleighG A v = rayleigh A v := rfl

lemma normSqG_eq_dotProduct_re {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (star v ⬝ᵥ v).re = normSqG v := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, normSqG]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul_self_eq_normSq, Complex.ofReal_re]

lemma rayleighG_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : ι → ℂ) :
    rayleighG (A + B) v = rayleighG A v + rayleighG B v := by
  simp [rayleighG, Matrix.add_mulVec, dotProduct_add]

lemma rayleighG_real_smul {ι : Type*} [Fintype ι] (c : ℝ) (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    rayleighG ((c : ℂ) • A) v = c * rayleighG A v := by
  simp [rayleighG, Matrix.smul_mulVec, dotProduct_smul]

/-! ## Section 1: Cauchy–Schwarz and Operator Norm Algebra -/

lemma norm_dotProduct_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖star u ⬝ᵥ v‖ ≤ Real.sqrt (normSqG u) * Real.sqrt (normSqG v) := by
  have hsq : ‖star u ⬝ᵥ v‖ ^ 2 ≤ normSqG u * normSqG v := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i => ‖u i‖) (fun i => ‖v i‖)
    have htri : ‖star u ⬝ᵥ v‖ ≤ ∑ i : ι, ‖u i‖ * ‖v i‖ := by
      calc ‖∑ i : ι, star (u i) * v i‖
          ≤ ∑ i : ι, ‖star (u i) * v i‖ := norm_sum_le _ _
        _ = ∑ i : ι, ‖u i‖ * ‖v i‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_mul, RCLike.star_def, Complex.norm_conj]
    have hns_u : ∑ i : ι, ‖u i‖ ^ 2 = normSqG u := by
      unfold normSqG; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.sq_norm]
    have hns_v : ∑ i : ι, ‖v i‖ ^ 2 = normSqG v := by
      unfold normSqG; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.sq_norm]
    calc ‖star u ⬝ᵥ v‖ ^ 2
        ≤ (∑ i : ι, ‖u i‖ * ‖v i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ i : ι, ‖u i‖ ^ 2) * (∑ i : ι, ‖v i‖ ^ 2) := hcs
      _ = normSqG u * normSqG v := by rw [hns_u, hns_v]
  calc ‖star u ⬝ᵥ v‖ = Real.sqrt (‖star u ⬝ᵥ v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (normSqG u * normSqG v) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (normSqG u) * Real.sqrt (normSqG v) := Real.sqrt_mul (normSqG_nonneg u) _

lemma abs_re_dotProduct_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    |(star u ⬝ᵥ v).re| ≤ Real.sqrt (normSqG u) * Real.sqrt (normSqG v) :=
  le_trans (Complex.abs_re_le_norm _) (norm_dotProduct_le u v)

lemma normSq_eq_zero_iff {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    normSqG u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (u j))).mp h
      i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp hi
  · rintro rfl; simp [normSqG]

lemma normSq_add_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    Real.sqrt (normSqG (u + v)) ≤ Real.sqrt (normSqG u) + Real.sqrt (normSqG v) := by
  have h1 : normSqG (u + v) ≤ (Real.sqrt (normSqG u) + Real.sqrt (normSqG v)) ^ 2 := by
    have hexp : normSqG (u + v) = normSqG u + normSqG v + 2 * (star u ⬝ᵥ v).re := by
      rw [← normSqG_eq_dotProduct_re, ← normSqG_eq_dotProduct_re, ← normSqG_eq_dotProduct_re]
      rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, Complex.add_re,
        Complex.add_re, Complex.add_re]
      have hsym : (star v ⬝ᵥ u).re = (star u ⬝ᵥ v).re := by
        have h : star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
          simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [← h, RCLike.star_def, Complex.conj_re]
      linarith
    have hre : (star u ⬝ᵥ v).re ≤ Real.sqrt (normSqG u) * Real.sqrt (normSqG v) :=
      le_trans (le_abs_self _) (abs_re_dotProduct_le u v)
    rw [hexp]
    have hsq_u : Real.sqrt (normSqG u) ^ 2 = normSqG u := Real.sq_sqrt (normSqG_nonneg u)
    have hsq_v : Real.sqrt (normSqG v) ^ 2 = normSqG v := Real.sq_sqrt (normSqG_nonneg v)
    nlinarith
  calc Real.sqrt (normSqG (u + v))
      ≤ Real.sqrt ((Real.sqrt (normSqG u) + Real.sqrt (normSqG v)) ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt (normSqG u) + Real.sqrt (normSqG v) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma normSq_smul {ι : Type*} [Fintype ι] (c : ℂ) (u : ι → ℂ) :
    normSqG (c • u) = Complex.normSq c * normSqG u := by
  unfold normSqG
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum]

lemma normSq_unitary_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (v : ι → ℂ) :
    normSqG (U *ᵥ v) = normSqG v := by
  rw [← normSqG_eq_dotProduct_re, ← normSqG_eq_dotProduct_re]
  congr 1
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]

/-- Generalized operator norm bound on any finite index types `ι, κ`. -/
def opNormBoundGen {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ v : κ → ℂ, normSqG (A *ᵥ v) ≤ M ^ 2 * normSqG v

lemma opNormBound_iff_gen {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (M : ℝ) :
    opNormBound A M ↔ opNormBoundGen A M := Iff.rfl

lemma opNormBoundGen_zero {ι κ : Type*} [Fintype ι] [Fintype κ] :
    opNormBoundGen (0 : Matrix ι κ ℂ) 0 :=
  ⟨le_refl 0, fun v => by simp [normSqG]⟩

lemma opNormBoundGen_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    opNormBoundGen (1 : Matrix ι ι ℂ) 1 :=
  ⟨by norm_num, fun v => by simp⟩

lemma opNormBoundGen_mono {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℂ} {M₁ M₂ : ℝ} (h : opNormBoundGen A M₁) (hle : M₁ ≤ M₂) :
    opNormBoundGen A M₂ :=
  ⟨le_trans h.1 hle, fun v => le_trans (h.2 v)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 hle 2) (normSqG_nonneg v))⟩

lemma opNormBoundGen_neg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℂ} {M : ℝ} (h : opNormBoundGen A M) : opNormBoundGen (-A) M :=
  ⟨h.1, fun v => by
    have hneg : (-A) *ᵥ v = (-1 : ℂ) • (A *ᵥ v) := by ext i; simp [Matrix.neg_mulVec]
    rw [hneg, normSq_smul, Complex.normSq_neg, Complex.normSq_one, one_mul]
    exact h.2 v⟩

lemma opNormBoundGen_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℂ} {M : ℝ} (c : ℂ) (h : opNormBoundGen A M) :
    opNormBoundGen (c • A) (‖c‖ * M) := by
  refine ⟨mul_nonneg (norm_nonneg c) h.1, fun v => ?_⟩
  rw [Matrix.smul_mulVec, normSq_smul, mul_pow, Complex.sq_norm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 v) (Complex.normSq_nonneg c)

lemma opNormBoundGen_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A B : Matrix ι κ ℂ} {M₁ M₂ : ℝ}
    (hA : opNormBoundGen A M₁) (hB : opNormBoundGen B M₂) :
    opNormBoundGen (A + B) (M₁ + M₂) := by
  refine ⟨add_nonneg hA.1 hB.1, fun v => ?_⟩
  rw [Matrix.add_mulVec]
  have h1 : Real.sqrt (normSqG (A *ᵥ v)) ≤ M₁ * Real.sqrt (normSqG v) := by
    calc Real.sqrt (normSqG (A *ᵥ v))
        ≤ Real.sqrt (M₁ ^ 2 * normSqG v) := Real.sqrt_le_sqrt (hA.2 v)
      _ = M₁ * Real.sqrt (normSqG v) := by
          rw [Real.sqrt_mul (sq_nonneg M₁), Real.sqrt_sq hA.1]
  have h2 : Real.sqrt (normSqG (B *ᵥ v)) ≤ M₂ * Real.sqrt (normSqG v) := by
    calc Real.sqrt (normSqG (B *ᵥ v))
        ≤ Real.sqrt (M₂ ^ 2 * normSqG v) := Real.sqrt_le_sqrt (hB.2 v)
      _ = M₂ * Real.sqrt (normSqG v) := by
          rw [Real.sqrt_mul (sq_nonneg M₂), Real.sqrt_sq hB.1]
  have hsum : Real.sqrt (normSqG (A *ᵥ v + B *ᵥ v)) ≤ (M₁ + M₂) * Real.sqrt (normSqG v) := by
    linarith [normSq_add_le (A *ᵥ v) (B *ᵥ v)]
  calc normSqG (A *ᵥ v + B *ᵥ v)
      = Real.sqrt (normSqG (A *ᵥ v + B *ᵥ v)) ^ 2 := (Real.sq_sqrt (normSqG_nonneg _)).symm
    _ ≤ ((M₁ + M₂) * Real.sqrt (normSqG v)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum 2
    _ = (M₁ + M₂) ^ 2 * normSqG v := by rw [mul_pow, Real.sq_sqrt (normSqG_nonneg v)]

lemma opNormBoundGen_sub {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A B : Matrix ι κ ℂ} {M₁ M₂ : ℝ}
    (hA : opNormBoundGen A M₁) (hB : opNormBoundGen B M₂) :
    opNormBoundGen (A - B) (M₁ + M₂) := by
  rw [sub_eq_add_neg]; exact opNormBoundGen_add hA (opNormBoundGen_neg hB)

lemma opNormBoundGen_mul {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    {A : Matrix ι κ ℂ} {B : Matrix κ μ ℂ} {M₁ M₂ : ℝ}
    (hA : opNormBoundGen A M₁) (hB : opNormBoundGen B M₂) :
    opNormBoundGen (A * B) (M₁ * M₂) := by
  refine ⟨mul_nonneg hA.1 hB.1, fun v => ?_⟩
  rw [← Matrix.mulVec_mulVec]
  calc normSqG (A *ᵥ (B *ᵥ v))
      ≤ M₁ ^ 2 * normSqG (B *ᵥ v) := hA.2 (B *ᵥ v)
    _ ≤ M₁ ^ 2 * (M₂ ^ 2 * normSqG v) := mul_le_mul_of_nonneg_left (hB.2 v) (sq_nonneg M₁)
    _ = (M₁ * M₂) ^ 2 * normSqG v := by ring

lemma opNormBoundGen_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) : opNormBoundGen U 1 :=
  ⟨by norm_num, fun v => by rw [normSq_unitary_mulVec hU]; simp⟩

lemma opNormBoundGen_conjTranspose {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℂ} {M : ℝ} (hA : opNormBoundGen A M) : opNormBoundGen Aᴴ M := by
  refine ⟨hA.1, fun v => ?_⟩
  set w := Aᴴ *ᵥ v
  have h1 : normSqG w = (star v ⬝ᵥ (A *ᵥ w)).re := by
    rw [← normSqG_eq_dotProduct_re]
    congr 1
    calc star w ⬝ᵥ w = star (Aᴴ *ᵥ v) ⬝ᵥ w := rfl
      _ = (star v ᵥ* Aᴴᴴ) ⬝ᵥ w := by rw [star_mulVec]
      _ = star v ⬝ᵥ (A *ᵥ w) := by rw [conjTranspose_conjTranspose, ← dotProduct_mulVec]
  have h2 : normSqG w ≤ Real.sqrt (normSqG v) * Real.sqrt (normSqG (A *ᵥ w)) := by
    rw [h1]; exact le_trans (le_abs_self _) (abs_re_dotProduct_le v (A *ᵥ w))
  have h3 : Real.sqrt (normSqG (A *ᵥ w)) ≤ M * Real.sqrt (normSqG w) := by
    calc Real.sqrt (normSqG (A *ᵥ w))
        ≤ Real.sqrt (M ^ 2 * normSqG w) := Real.sqrt_le_sqrt (hA.2 w)
      _ = M * Real.sqrt (normSqG w) := by
          rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hA.1]
  have h4 : normSqG w ≤ M * Real.sqrt (normSqG v) * Real.sqrt (normSqG w) := by
    calc normSqG w ≤ Real.sqrt (normSqG v) * (M * Real.sqrt (normSqG w)) :=
          le_trans h2 (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))
      _ = M * Real.sqrt (normSqG v) * Real.sqrt (normSqG w) := by ring
  by_cases hw : normSqG w = 0
  · rw [hw]; exact mul_nonneg (sq_nonneg M) (normSqG_nonneg v)
  · have hw_pos : 0 < Real.sqrt (normSqG w) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (normSqG_nonneg w) (Ne.symm hw))
    have hsq : Real.sqrt (normSqG w) * Real.sqrt (normSqG w) ≤
        (M * Real.sqrt (normSqG v)) * Real.sqrt (normSqG w) := by
      rwa [Real.mul_self_sqrt (normSqG_nonneg w)]
    have hrt : Real.sqrt (normSqG w) ≤ M * Real.sqrt (normSqG v) :=
      le_of_mul_le_mul_right hsq hw_pos
    calc normSqG w = Real.sqrt (normSqG w) ^ 2 := (Real.sq_sqrt (normSqG_nonneg w)).symm
      _ ≤ (M * Real.sqrt (normSqG v)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
      _ = M ^ 2 * normSqG v := by rw [mul_pow, Real.sq_sqrt (normSqG_nonneg v)]

lemma norm_dotProduct_mulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℂ} {M : ℝ} (hA : opNormBoundGen A M) (u : ι → ℂ) (v : κ → ℂ) :
    ‖star u ⬝ᵥ (A *ᵥ v)‖ ≤ M * Real.sqrt (normSqG u) * Real.sqrt (normSqG v) := by
  have h1 : Real.sqrt (normSqG (A *ᵥ v)) ≤ M * Real.sqrt (normSqG v) := by
    calc Real.sqrt (normSqG (A *ᵥ v))
        ≤ Real.sqrt (M ^ 2 * normSqG v) := Real.sqrt_le_sqrt (hA.2 v)
      _ = M * Real.sqrt (normSqG v) := by
          rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hA.1]
  calc ‖star u ⬝ᵥ (A *ᵥ v)‖
      ≤ Real.sqrt (normSqG u) * Real.sqrt (normSqG (A *ᵥ v)) := norm_dotProduct_le u (A *ᵥ v)
    _ ≤ Real.sqrt (normSqG u) * (M * Real.sqrt (normSqG v)) :=
        mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = M * Real.sqrt (normSqG u) * Real.sqrt (normSqG v) := by ring

lemma norm_entry_le_opNormBoundGen {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {A : Matrix ι κ ℂ} {M : ℝ} (hA : opNormBoundGen A M) (i : ι) (j : κ) : ‖A i j‖ ≤ M := by
  let ei : ι → ℂ := Pi.single i 1
  let ej : κ → ℂ := Pi.single j 1
  have hns_i : normSqG ei = 1 := by unfold normSqG ei; simp [Pi.single_apply]
  have hns_j : normSqG ej = 1 := by unfold normSqG ej; simp [Pi.single_apply]
  have hdot : star ei ⬝ᵥ (A *ᵥ ej) = A i j := by
    have h1 : A *ᵥ ej = fun r => A r j := by
      ext r; simp [mulVec, dotProduct, ej, Pi.single_apply]
    rw [h1]
    simp [dotProduct, ei, Pi.single_apply]
  have h := norm_dotProduct_mulVec_le hA ei ej
  rw [hdot, hns_i, hns_j, Real.sqrt_one, mul_one, mul_one] at h
  exact h

lemma opNormBoundGen_hermFunGen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i : ι, |f (hA.eigenvalues i)| ≤ M) :
    opNormBoundGen (hermFunGen hA f) M := by
  refine ⟨hM, fun v => ?_⟩
  unfold hermFunGen
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  let w : ι → ℂ := Uᴴ *ᵥ v
  have hnw : normSqG w = normSqG v := by
    have hU' : Uᴴᴴ * Uᴴ = 1 := by rwa [conjTranspose_conjTranspose]
    exact normSq_unitary_mulVec hU' v
  have hact : (U * diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * Uᴴ) *ᵥ v =
      U *ᵥ (diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *ᵥ w) := by
    simp only [w, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [hact, normSq_unitary_mulVec hU1, ← hnw]
  unfold normSqG
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.mulVec_diagonal, map_mul, Complex.normSq_ofReal]
  have hsq : f (hA.eigenvalues i) * f (hA.eigenvalues i) ≤ M ^ 2 := by
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
  exact mul_le_mul_of_nonneg_right hsq (Complex.normSq_nonneg _)

/-! ## Section 2: Hilbert–Schmidt Norm -/

/-- Squared Hilbert–Schmidt (Frobenius) norm `‖A‖_HS^2 = ∑_{i,j} |A_{ij}|^2`. -/
def hsNormSq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : ℝ :=
  ∑ i : ι, ∑ j : κ, Complex.normSq (A i j)

/-- Hilbert–Schmidt (Frobenius) norm `‖A‖_HS = √(∑_{i,j} |A_{ij}|^2)`. -/
def hsNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : ℝ :=
  Real.sqrt (hsNormSq A)

lemma hsNormSq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    0 ≤ hsNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma hsNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    0 ≤ hsNorm A := Real.sqrt_nonneg _

lemma hsNorm_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    hsNorm A ^ 2 = hsNormSq A := Real.sq_sqrt (hsNormSq_nonneg A)

lemma hsNormSq_eq_trace_re {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    hsNormSq A = ((Aᴴ * A).trace).re := by
  unfold hsNormSq
  rw [Matrix.trace, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul_self_eq_normSq, Complex.ofReal_re]

lemma hsNormSq_conjTranspose {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    hsNormSq Aᴴ = hsNormSq A := by
  unfold hsNormSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [conjTranspose_apply, RCLike.star_def, Complex.normSq_conj]

lemma hsNorm_conjTranspose {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    hsNorm Aᴴ = hsNorm A := by
  unfold hsNorm; rw [hsNormSq_conjTranspose]

lemma hsNormSq_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    hsNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : κ, Complex.normSq (A i j') = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        Finset.sum_nonneg fun l _ => Complex.normSq_nonneg _)).mp h i (Finset.mem_univ i)
    have hij : Complex.normSq (A i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => Complex.normSq_nonneg _)).mp hi j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hij
  · rintro rfl; simp [hsNormSq]

lemma hsNormSq_smul {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℂ) (A : Matrix ι κ ℂ) :
    hsNormSq (c • A) = Complex.normSq c * hsNormSq A := by
  unfold hsNormSq
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum]

lemma hsNorm_smul {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℂ) (A : Matrix ι κ ℂ) :
    hsNorm (c • A) = ‖c‖ * hsNorm A := by
  unfold hsNorm
  rw [hsNormSq_smul, Real.sqrt_mul (Complex.normSq_nonneg c), ← Complex.sq_norm,
    Real.sqrt_sq (norm_nonneg c)]

lemma norm_trace_conjTranspose_mul_le_hsNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℂ) :
    ‖(Aᴴ * B).trace‖ ≤ hsNorm A * hsNorm B := by
  let u : ι × κ → ℂ := fun p => A p.1 p.2
  let v : ι × κ → ℂ := fun p => B p.1 p.2
  have htr : (Aᴴ * B).trace = star u ⬝ᵥ v := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, dotProduct,
      Pi.star_apply, u, v]
    rw [Fintype.sum_prod_type_right]
  have hnu : normSqG u = hsNormSq A := by unfold normSqG hsNormSq; exact Fintype.sum_prod_type _
  have hnv : normSqG v = hsNormSq B := by unfold normSqG hsNormSq; exact Fintype.sum_prod_type _
  rw [htr, hsNorm, hsNorm, ← hnu, ← hnv]
  exact norm_dotProduct_le u v

lemma hsNorm_add_le {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℂ) :
    hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  let u : ι × κ → ℂ := fun p => A p.1 p.2
  let v : ι × κ → ℂ := fun p => B p.1 p.2
  have hnu : normSqG u = hsNormSq A := by unfold normSqG hsNormSq; exact Fintype.sum_prod_type _
  have hnv : normSqG v = hsNormSq B := by unfold normSqG hsNormSq; exact Fintype.sum_prod_type _
  have hnuv : normSqG (u + v) = hsNormSq (A + B) := by
    unfold normSqG hsNormSq; rw [Fintype.sum_prod_type]; rfl
  unfold hsNorm
  rw [← hnu, ← hnv, ← hnuv]
  exact normSq_add_le u v

lemma hsNorm_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℂ) :
    hsNorm (A - B) ≤ hsNorm A + hsNorm B := by
  have hneg : hsNorm (-B) = hsNorm B := by unfold hsNorm hsNormSq; simp
  rw [sub_eq_add_neg]
  exact le_trans (hsNorm_add_le A (-B)) (by rw [hneg])

lemma hsNormSq_mul_le_opNorm_left {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    {A : Matrix ι κ ℂ} {M : ℝ} (hA : opNormBoundGen A M) (B : Matrix κ μ ℂ) :
    hsNormSq (A * B) ≤ M ^ 2 * hsNormSq B := by
  unfold hsNormSq
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hcol : ∀ i : ι, (A * B) i j = (A *ᵥ (fun k => B k j)) i := fun _ => rfl
  simp_rw [hcol]
  exact hA.2 (fun k => B k j)

lemma hsNorm_mul_le_opNorm_left {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    {A : Matrix ι κ ℂ} {M : ℝ} (hA : opNormBoundGen A M) (B : Matrix κ μ ℂ) :
    hsNorm (A * B) ≤ M * hsNorm B := by
  unfold hsNorm
  calc Real.sqrt (hsNormSq (A * B))
      ≤ Real.sqrt (M ^ 2 * hsNormSq B) := Real.sqrt_le_sqrt (hsNormSq_mul_le_opNorm_left hA B)
    _ = M * Real.sqrt (hsNormSq B) := by
        rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hA.1]

lemma hsNorm_mul_le_opNorm_right {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (A : Matrix ι κ ℂ) {B : Matrix κ μ ℂ} {M : ℝ} (hB : opNormBoundGen B M) :
    hsNorm (A * B) ≤ hsNorm A * M := by
  rw [← hsNorm_conjTranspose (A * B), conjTranspose_mul, mul_comm]
  calc hsNorm (Bᴴ * Aᴴ) ≤ M * hsNorm Aᴴ :=
        hsNorm_mul_le_opNorm_left (opNormBoundGen_conjTranspose hB) Aᴴ
    _ = M * hsNorm A := by rw [hsNorm_conjTranspose]

lemma opNormBoundGen_of_hsNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    opNormBoundGen A (hsNorm A) := by
  refine ⟨hsNorm_nonneg A, fun v => ?_⟩
  rw [hsNorm_sq]
  unfold normSqG hsNormSq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hrow : (A *ᵥ v) i = star (fun j => star (A i j)) ⬝ᵥ v := by
    simp [mulVec, dotProduct]
  rw [hrow, ← Complex.sq_norm]
  have hcs := norm_dotProduct_le (fun j => star (A i j)) v
  have hns : normSqG (fun j => star (A i j)) = ∑ j, Complex.normSq (A i j) := by
    unfold normSqG; simp [RCLike.star_def, Complex.normSq_conj]
  calc ‖star (fun j => star (A i j)) ⬝ᵥ v‖ ^ 2
      ≤ (Real.sqrt (normSqG (fun j => star (A i j))) * Real.sqrt (normSqG v)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcs 2
    _ = (∑ j, Complex.normSq (A i j)) * ∑ j, Complex.normSq (v j) := by
        rw [mul_pow, Real.sq_sqrt (normSqG_nonneg _), Real.sq_sqrt (normSqG_nonneg _), hns]; rfl

lemma hsNorm_mul_le {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) :
    hsNorm (A * B) ≤ hsNorm A * hsNorm B :=
  hsNorm_mul_le_opNorm_left (opNormBoundGen_of_hsNorm A) B

lemma hsNormSq_unitary_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (A : Matrix ι κ ℂ) :
    hsNormSq (U * A) = hsNormSq A := by
  rw [hsNormSq_eq_trace_re, hsNormSq_eq_trace_re, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ U A, hU, Matrix.one_mul]

lemma hsNormSq_mul_unitary {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) {U : Matrix κ κ ℂ} (hU : U * Uᴴ = 1) :
    hsNormSq (A * U) = hsNormSq A := by
  rw [← hsNormSq_conjTranspose (A * U), conjTranspose_mul]
  have hU' : Uᴴᴴ * Uᴴ = 1 := by rwa [conjTranspose_conjTranspose]
  rw [hsNormSq_unitary_mul hU', hsNormSq_conjTranspose]

lemma hsNormSq_hermFunGen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    hsNormSq (hermFunGen hA f) = ∑ i : ι, (f (hA.eigenvalues i)) ^ 2 := by
  rw [hsNormSq_eq_trace_re, (hermFunGen_isHermitian hA f).eq, hermFunGen_mul, hermFunGen_trace_re]
  refine Finset.sum_congr rfl fun i _ => by ring

/-! ## Section 3: Functional Calculus Commutation, PSD Square Root & Uniqueness -/

lemma hermFunGen_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    {G : Matrix ι ι ℂ} (hcomm : G * A = A * G) :
    G * hermFunGen hA f = hermFunGen hA f * G := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  let D : Matrix ι ι ℂ := diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))
  let Df : Matrix ι ι ℂ := diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ))
  have hUDU : A = U * D * Uᴴ := herm_spectral_decomp hA
  let G' : Matrix ι ι ℂ := Uᴴ * G * U
  have hGD : G' * D = D * G' := by
    calc G' * D = Uᴴ * G * (U * D * (Uᴴ * U)) := by
          simp only [G', hU2, Matrix.mul_one, Matrix.mul_assoc]
      _ = Uᴴ * (G * A) * U := by rw [hUDU]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (A * G) * U := by rw [hcomm]
      _ = (Uᴴ * U) * D * (Uᴴ * G * U) := by rw [hUDU]; simp only [Matrix.mul_assoc]
      _ = D * G' := by rw [hU2, Matrix.one_mul]
  have hGDf : G' * Df = Df * G' := by
    ext i j
    have hij := congr_fun (congr_fun hGD i) j
    simp only [D, Df, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij ⊢
    by_cases heig : hA.eigenvalues i = hA.eigenvalues j
    · rw [heig, mul_comm]
    · have hne : ((hA.eigenvalues j : ℝ) : ℂ) - ((hA.eigenvalues i : ℝ) : ℂ) ≠ 0 := by
        intro hzero
        apply heig
        exact_mod_cast (sub_eq_zero.mp hzero).symm
      have hG0 : G' i j = 0 := by
        have hmul : G' i j * (((hA.eigenvalues j : ℝ) : ℂ) - ((hA.eigenvalues i : ℝ) : ℂ)) = 0 := by
          linear_combination hij
        exact (mul_eq_zero.mp hmul).resolve_right hne
      simp [hG0]
  unfold hermFunGen
  calc G * (U * Df * Uᴴ)
      = (U * Uᴴ) * G * (U * Df * Uᴴ) := by rw [hU1, Matrix.one_mul]
    _ = U * (G' * Df) * Uᴴ := by simp only [G', Matrix.mul_assoc]
    _ = U * (Df * G') * Uᴴ := by rw [hGDf]
    _ = (U * Df * Uᴴ) * (G * (U * Uᴴ)) := by simp only [G', Matrix.mul_assoc]
    _ = (U * Df * Uᴴ) * G := by rw [hU1, Matrix.mul_one]

lemma isHermitian_conjTranspose_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) : (Aᴴ * A).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]

lemma isHermitian_mul_conjTranspose_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) : (A * Aᴴ).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]

lemma rayleigh_conjTranspose_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (v : κ → ℂ) :
    rayleighG (Aᴴ * A) v = normSqG (A *ᵥ v) := by
  unfold rayleighG
  rw [← normSqG_eq_dotProduct_re, ← Matrix.mulVec_mulVec, dotProduct_mulVec, star_mulVec]

lemma herm_eigenvalues_nonneg_of_rayleigh_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hpsd : ∀ v : ι → ℂ, 0 ≤ rayleighG A v) (i : ι) :
    0 ≤ hA.eigenvalues i := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  let v : ι → ℂ := fun r => U r i
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUv : Uᴴ *ᵥ v = Pi.single i 1 := by
    ext k
    have h := congr_fun (congr_fun hU2 k) i
    simpa [Matrix.mul_apply, mulVec, dotProduct, v, Matrix.one_apply, Pi.single_apply] using h
  obtain ⟨hray, _⟩ := herm_rayleigh_eigenvector hA v
  have hnonneg : 0 ≤ rayleighG A v := hpsd v
  unfold rayleighG at hnonneg
  rw [hray] at hnonneg
  have hsum : ∑ k : ι, hA.eigenvalues k * Complex.normSq (((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) k) = hA.eigenvalues i := by
    change ∑ k : ι, hA.eigenvalues k * Complex.normSq ((Uᴴ *ᵥ v) k) = hA.eigenvalues i
    rw [hUv]; simp [Pi.single_apply]
  linarith

lemma hermFunGen_rayleigh_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i : ι, 0 ≤ f (hA.eigenvalues i)) (v : ι → ℂ) :
    0 ≤ rayleighG (hermFunGen hA f) v := by
  unfold hermFunGen rayleighG
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  set w : ι → ℂ := Uᴴ *ᵥ v
  have hact : (U * diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * Uᴴ) *ᵥ v =
      Uᴴᴴ *ᵥ (diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *ᵥ w) := by
    rw [conjTranspose_conjTranspose]; simp only [w, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  have hdot : star v ⬝ᵥ (Uᴴᴴ *ᵥ (diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *ᵥ w)) =
      star w ⬝ᵥ (diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *ᵥ w) := by
    rw [dotProduct_mulVec, ← star_mulVec]
  rw [hact, hdot]
  have h : star w ⬝ᵥ (diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *ᵥ w) =
      ∑ i : ι, ((f (hA.eigenvalues i) : ℝ) : ℂ) * (star (w i) * w i) := by
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [star_mul_self_eq_normSq, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (hf i) (Complex.normSq_nonneg _)

lemma trace_mul_nonneg_of_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (_hB : B.IsHermitian)
    (hA_psd : ∀ v : ι → ℂ, 0 ≤ rayleighG A v)
    (hB_psd : ∀ v : ι → ℂ, 0 ≤ rayleighG B v) :
    0 ≤ ((A * B).trace).re := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUDU : A = U * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ :=
    herm_spectral_decomp hA
  have htr : (A * B).trace = ∑ i : ι, ((hA.eigenvalues i : ℝ) : ℂ) * (Uᴴ * B * U) i i := by
    have hcyc : (A * B).trace = (diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B * U)).trace := by
      conv_lhs => rw [hUDU]
      calc (U * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ * B).trace
          = (U * (diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B) * U).trace :=
              Matrix.trace_mul_comm _ _
        _ = (diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B * U)).trace := by
              simp only [Matrix.mul_assoc]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [htr, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine mul_nonneg (herm_eigenvalues_nonneg_of_rayleigh_nonneg hA hA_psd i) ?_
  have hray : ((Uᴴ * B * U) i i).re = rayleighG B (fun r => U r i) := by
    unfold rayleighG
    congr 1
    simp only [Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, Pi.star_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
  rw [hray]
  exact hB_psd (fun r => U r i)

/-- Positive semidefinite square root `√A` of a Hermitian matrix `A`. -/
def psdSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : Matrix ι ι ℂ :=
  hermFunGen hA (fun x => Real.sqrt (max x 0))

lemma psdSqrt_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (psdSqrt hA).IsHermitian :=
  hermFunGen_isHermitian hA _

lemma psdSqrt_rayleigh_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (v : ι → ℂ) :
    0 ≤ rayleighG (psdSqrt hA) v := by
  unfold psdSqrt
  exact hermFunGen_rayleigh_nonneg hA (f := fun x => Real.sqrt (max x 0)) (fun _ => Real.sqrt_nonneg _) v

lemma psdSqrt_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hpsd : ∀ v : ι → ℂ, 0 ≤ rayleighG A v) :
    psdSqrt hA * psdSqrt hA = A := by
  unfold psdSqrt
  rw [hermFunGen_mul]
  have hfn : ∀ i : ι, Real.sqrt (max (hA.eigenvalues i) 0) * Real.sqrt (max (hA.eigenvalues i) 0) =
      hA.eigenvalues i := fun i => by
    have hnn := herm_eigenvalues_nonneg_of_rayleigh_nonneg hA hpsd i
    rw [max_eq_left hnn, Real.mul_self_sqrt hnn]
  unfold hermFunGen
  have hdiag : diagonal (fun i => ((Real.sqrt (max (hA.eigenvalues i) 0) *
      Real.sqrt (max (hA.eigenvalues i) 0) : ℝ) : ℂ)) =
      diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) := by
    congr 1; funext i; exact congrArg ((↑) : ℝ → ℂ) (hfn i)
  rw [hdiag]
  exact (herm_spectral_decomp hA).symm

lemma psd_mulVec_eq_zero_of_rayleigh_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian)
    (hpsd : ∀ v : ι → ℂ, 0 ≤ rayleighG P v) {u : ι → ℂ} (hu : rayleighG P u = 0) :
    P *ᵥ u = 0 := by
  set S := psdSqrt hP
  have hS_herm : S.IsHermitian := psdSqrt_isHermitian hP
  have hS_sq : S * S = P := psdSqrt_mul_self hP hpsd
  have hns : normSqG (S *ᵥ u) = 0 := by
    rw [← rayleigh_conjTranspose_mul_self, hS_herm.eq, hS_sq, hu]
  have hSu : S *ᵥ u = 0 := (normSq_eq_zero_iff _).mp hns
  rw [← hS_sq, ← Matrix.mulVec_mulVec, hSu, Matrix.mulVec_zero]

/-- Uniqueness of the positive semidefinite square root of a Hermitian PSD matrix. -/
lemma psd_sqrt_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A X : Matrix ι ι ℂ} (hA : A.IsHermitian) (hX : X.IsHermitian)
    (hA_psd : ∀ v : ι → ℂ, 0 ≤ rayleighG A v)
    (hX_psd : ∀ v : ι → ℂ, 0 ≤ rayleighG X v)
    (hsq : X * X = A) :
    X = psdSqrt hA := by
  set Y := psdSqrt hA
  have hY_herm : Y.IsHermitian := psdSqrt_isHermitian hA
  have hY_psd : ∀ v : ι → ℂ, 0 ≤ rayleighG Y v := psdSqrt_rayleigh_nonneg hA
  have hY_sq : Y * Y = A := psdSqrt_mul_self hA hA_psd
  have hcomm_A : X * A = A * X := by rw [← hsq, Matrix.mul_assoc]
  have hcomm : X * Y = Y * X := hermFunGen_commute hA _ hcomm_A
  have hprod : (X + Y) * (X - Y) = 0 := by
    rw [mul_sub, add_mul, add_mul, hsq, hY_sq, hcomm]; abel
  have hvec : ∀ v : ι → ℂ, (X - Y) *ᵥ v = 0 := by
    intro v
    set u := (X - Y) *ᵥ v
    have hu_sum : (X + Y) *ᵥ u = 0 := by
      dsimp only [u]; rw [Matrix.mulVec_mulVec, hprod, zero_mulVec]
    have hray_sum : rayleighG X u + rayleighG Y u = 0 := by
      rw [← rayleighG_add]; unfold rayleighG; rw [hu_sum]; simp
    have hXu : X *ᵥ u = 0 :=
      psd_mulVec_eq_zero_of_rayleigh_eq_zero hX hX_psd (by linarith [hX_psd u, hY_psd u])
    have hYu : Y *ᵥ u = 0 :=
      psd_mulVec_eq_zero_of_rayleigh_eq_zero hY_herm hY_psd (by linarith [hX_psd u, hY_psd u])
    have hdiff_u : (X - Y) *ᵥ u = 0 := by rw [sub_mulVec, hXu, hYu, sub_self]
    have hns : normSqG u = 0 := by
      rw [← normSqG_eq_dotProduct_re]
      have hXY_herm : (X - Y).IsHermitian := by
        rw [IsHermitian, conjTranspose_sub, hX.eq, hY_herm.eq]
      have hdot : star u ⬝ᵥ u = star v ⬝ᵥ ((X - Y) *ᵥ u) := by
        dsimp only [u]; rw [star_mulVec, hXY_herm.eq, ← dotProduct_mulVec]
      rw [hdot, hdiff_u, dotProduct_zero, Complex.zero_re]
    exact (normSq_eq_zero_iff u).mp hns
  have hzero : X - Y = 0 := by
    ext i j
    have h := congr_fun (hvec (Pi.single j 1)) i
    simpa [mulVec, dotProduct, Pi.single_apply] using h
  exact sub_eq_zero.mp hzero

/-- Matrix absolute value `|A| = √(Aᴴ A)`. -/
def absMat {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) : Matrix κ κ ℂ :=
  psdSqrt (isHermitian_conjTranspose_mul_self A)

/-- Trace norm (Schatten 1-norm) `‖A‖₁ = Tr(|A|) = ∑_i σ_i(A)`. -/
def traceNorm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) : ℝ :=
  ((absMat A).trace).re

lemma traceNorm_eq_sum_singvals {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) :
    traceNorm A = ∑ i : κ, Real.sqrt (max ((isHermitian_conjTranspose_mul_self A).eigenvalues i) 0) := by
  unfold traceNorm absMat psdSqrt
  exact hermFunGen_trace_re (isHermitian_conjTranspose_mul_self A) _

lemma traceNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) : 0 ≤ traceNorm A := by
  rw [traceNorm_eq_sum_singvals]
  exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma absMat_isHermitian {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) : (absMat A).IsHermitian :=
  psdSqrt_isHermitian _

lemma absMat_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) : absMat A * absMat A = Aᴴ * A :=
  psdSqrt_mul_self _ fun v => by rw [rayleigh_conjTranspose_mul_self]; exact normSqG_nonneg _

lemma absMat_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    absMat H = hermFunGen hH abs := by
  symm
  refine psd_sqrt_unique (isHermitian_conjTranspose_mul_self H) (hermFunGen_isHermitian hH abs)
    (fun v => by rw [rayleigh_conjTranspose_mul_self]; exact normSqG_nonneg _)
    (hermFunGen_rayleigh_nonneg hH (fun _ => abs_nonneg _)) ?_
  rw [hH.eq, hermFunGen_mul]
  have hfn : (fun x : ℝ => |x| * |x|) = (fun x : ℝ => x * x) := by
    funext x; rw [← sq, sq_abs, sq]
  rw [hfn, ← hermFunGen_mul]; exact congrArg (fun M => M * M) (hermFunGen_id hH)

lemma traceNorm_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    traceNorm H = ∑ i : ι, |hH.eigenvalues i| := by
  unfold traceNorm
  rw [absMat_hermitian hH, hermFunGen_trace_re]

lemma traceNorm_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hpsd : ∀ v : ι → ℂ, 0 ≤ rayleighG H v) :
    traceNorm H = (H.trace).re := by
  rw [traceNorm_hermitian hH]
  have htr : (H.trace).re = ∑ i : ι, hH.eigenvalues i := by
    have := hermFunGen_trace_re hH id
    rwa [hermFunGen_id] at this
  rw [htr]
  refine Finset.sum_congr rfl fun i _ =>
    abs_of_nonneg (herm_eigenvalues_nonneg_of_rayleigh_nonneg hH hpsd i)

lemma norm_trace_mul_le_traceNorm_herm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H B : Matrix ι ι ℂ} (hH : H.IsHermitian) {M : ℝ} (hB : opNormBoundGen B M) :
    ‖(H * B).trace‖ ≤ traceNorm H * M := by
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUDU : H = U * diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ :=
    herm_spectral_decomp hH
  have htr : (H * B).trace = ∑ i : ι, ((hH.eigenvalues i : ℝ) : ℂ) * (Uᴴ * B * U) i i := by
    have hcyc : (H * B).trace = (diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B * U)).trace := by
      conv_lhs => rw [hUDU]
      calc (U * diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ * B).trace
          = (U * (diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B) * U).trace :=
              Matrix.trace_mul_comm _ _
        _ = (diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B * U)).trace := by
              simp only [Matrix.mul_assoc]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hU1 : opNormBoundGen U 1 := opNormBoundGen_unitary (Unitary.coe_star_mul_self hH.eigenvectorUnitary)
  have hU2 : opNormBoundGen Uᴴ 1 := opNormBoundGen_conjTranspose hU1
  have hUBU : opNormBoundGen (Uᴴ * B * U) M := by
    simpa [one_mul, mul_one] using opNormBoundGen_mul (opNormBoundGen_mul hU2 hB) hU1
  rw [htr, traceNorm_hermitian hH, Finset.sum_mul]
  calc ‖∑ i : ι, ((hH.eigenvalues i : ℝ) : ℂ) * (Uᴴ * B * U) i i‖
      ≤ ∑ i : ι, ‖((hH.eigenvalues i : ℝ) : ℂ) * (Uᴴ * B * U) i i‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι, |hH.eigenvalues i| * M := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_entry_le_opNormBoundGen hUBU i i) (abs_nonneg _)

/-! ## Section 4: Powers–Størmer Inequality -/

/-- **Powers–Størmer Inequality**: For any Hermitian positive semidefinite matrices `A, B`,
    `‖√A - √B‖_HS^2 ≤ ‖A - B‖₁`. -/
theorem powers_stormer {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA_psd : ∀ v : ι → ℂ, 0 ≤ rayleighG A v)
    (hB_psd : ∀ v : ι → ℂ, 0 ≤ rayleighG B v) :
    hsNormSq (psdSqrt hA - psdSqrt hB) ≤ traceNorm (A - B) := by
  set SA := psdSqrt hA
  set SB := psdSqrt hB
  have hSA_herm : SA.IsHermitian := psdSqrt_isHermitian hA
  have hSB_herm : SB.IsHermitian := psdSqrt_isHermitian hB
  have hSA_psd : ∀ v : ι → ℂ, 0 ≤ rayleighG SA v := psdSqrt_rayleigh_nonneg hA
  have hSB_psd : ∀ v : ι → ℂ, 0 ≤ rayleighG SB v := psdSqrt_rayleigh_nonneg hB
  have hSA_sq : SA * SA = A := psdSqrt_mul_self hA hA_psd
  have hSB_sq : SB * SB = B := psdSqrt_mul_self hB hB_psd
  set D := SA - SB
  have hD_herm : D.IsHermitian := by rw [IsHermitian, conjTranspose_sub, hSA_herm.eq, hSB_herm.eq]
  set X := hermFunGen hD_herm (fun x => max x 0)
  set Y := hermFunGen hD_herm (fun x => max (-x) 0)
  set S := hermFunGen hD_herm (fun x => if 0 ≤ x then (1 : ℝ) else -1)
  have hX_herm : X.IsHermitian := hermFunGen_isHermitian hD_herm _
  have hY_herm : Y.IsHermitian := hermFunGen_isHermitian hD_herm _
  have hX_psd : ∀ v, 0 ≤ rayleighG X v := hermFunGen_rayleigh_nonneg hD_herm (fun _ => le_max_right _ _)
  have hY_psd : ∀ v, 0 ≤ rayleighG Y v := hermFunGen_rayleigh_nonneg hD_herm (fun _ => le_max_right _ _)
  have hD_eq : D = X - Y := by
    conv_lhs => rw [← hermFunGen_id hD_herm]
    unfold X Y hermFunGen
    rw [← sub_mul, ← mul_sub]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      rw [← Complex.ofReal_sub]; congr 1
      by_cases hx : 0 ≤ hD_herm.eigenvalues i
      · simp only [id_eq, max_eq_left hx, max_eq_right (by linarith : -hD_herm.eigenvalues i ≤ 0)]; ring
      · have hlt : hD_herm.eigenvalues i < 0 := lt_of_not_ge hx
        simp only [id_eq, max_eq_right hlt.le, max_eq_left (by linarith : 0 ≤ -hD_herm.eigenvalues i)]; ring
    · simp
  have hSX : S * D = X + Y := by
    conv_lhs => arg 2; rw [← hermFunGen_id hD_herm]
    unfold S X Y
    rw [hermFunGen_mul]
    unfold hermFunGen
    rw [← add_mul, ← mul_add]
    congr 2
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← Complex.ofReal_add]
      congr 1
      by_cases hx : 0 ≤ hD_herm.eigenvalues i
      · simp only [hx, ↓reduceIte, id_eq, max_eq_left hx, max_eq_right (by linarith : -hD_herm.eigenvalues i ≤ 0)]; ring
      · have hlt : hD_herm.eigenvalues i < 0 := lt_of_not_ge hx
        simp only [hx, ↓reduceIte, id_eq, max_eq_right hlt.le, max_eq_left (by linarith : 0 ≤ -hD_herm.eigenvalues i)]; ring
    · simp [hij]
  have hDS : D * S = X + Y := by
    conv_lhs => arg 1; rw [← hermFunGen_id hD_herm]
    unfold S X Y
    rw [hermFunGen_mul]
    unfold hermFunGen
    rw [← add_mul, ← mul_add]
    congr 2
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← Complex.ofReal_add]
      congr 1
      by_cases hx : 0 ≤ hD_herm.eigenvalues i
      · simp only [hx, ↓reduceIte, id_eq, max_eq_left hx, max_eq_right (by linarith : -hD_herm.eigenvalues i ≤ 0)]; ring
      · have hlt : hD_herm.eigenvalues i < 0 := lt_of_not_ge hx
        simp only [hx, ↓reduceIte, id_eq, max_eq_right hlt.le, max_eq_left (by linarith : 0 ≤ -hD_herm.eigenvalues i)]; ring
    · simp [hij]
  have hXY : X * Y = 0 := by
    unfold X Y; rw [hermFunGen_mul]
    have hfn : (fun x : ℝ => max x 0 * max (-x) 0) = fun _ => 0 := by
      funext x; by_cases hx : 0 ≤ x
      · rw [max_eq_right (by linarith : -x ≤ 0), mul_zero]
      · rw [max_eq_right (by linarith : x ≤ 0), zero_mul]
    rw [hfn]; unfold hermFunGen
    have h0 : diagonal (fun _ : ι => ((0 : ℝ) : ℂ)) = 0 := by ext i j; simp [diagonal_apply]
    rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hYX : Y * X = 0 := by
    unfold X Y; rw [hermFunGen_mul]
    have hfn : (fun x : ℝ => max (-x) 0 * max x 0) = fun _ => 0 := by
      funext x; by_cases hx : 0 ≤ x
      · rw [max_eq_right (by linarith : -x ≤ 0), zero_mul]
      · rw [max_eq_right (by linarith : x ≤ 0), mul_zero]
    rw [hfn]; unfold hermFunGen
    have h0 : diagonal (fun _ : ι => ((0 : ℝ) : ℂ)) = 0 := by ext i j; simp [diagonal_apply]
    rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  -- Core algebraic identity: `2 Tr(S (A - B)) = 2 Tr((X + Y)(SA + SB))`
  have hAB_id : (2 : ℂ) • (A - B) = D * (SA + SB) + (SA + SB) * D := by
    rw [← hSA_sq, ← hSB_sq]
    dsimp only [D]
    rw [two_smul, sub_mul, mul_add, mul_add, add_mul, mul_sub, mul_sub]
    abel
  have htr_id : ((2 : ℂ) • (S * (A - B))).trace = (2 : ℂ) * ((X + Y) * (SA + SB)).trace := by
    rw [← Matrix.mul_smul, hAB_id, mul_add, Matrix.trace_add, ← Matrix.mul_assoc, hSX]
    have h2 : (S * ((SA + SB) * D)).trace = ((X + Y) * (SA + SB)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hDS]
    rw [h2]; ring
  have htr_S : ((S * (A - B)).trace).re = (((X + Y) * (SA + SB)).trace).re := by
    have h1 : (S * (A - B)).trace = ((X + Y) * (SA + SB)).trace := by
      have h2 := htr_id
      rw [Matrix.trace_smul, smul_eq_mul] at h2
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
    exact congrArg Complex.re h1
  -- Expand `(X + Y)(SA + SB) = X (2 SB + X - Y) + Y (2 SA - X + Y) = 2 X SB + 2 Y SA + X^2 + Y^2`
  have hexp : (X + Y) * (SA + SB) =
      (2 : ℂ) • (X * SB) + (2 : ℂ) • (Y * SA) + (X * X + Y * Y) := by
    have hSA_eq : SA + SB = (2 : ℂ) • SB + (X - Y) := by
      rw [← hD_eq]; dsimp only [D]; rw [two_smul]; abel
    have hSB_eq : SA + SB = (2 : ℂ) • SA - (X - Y) := by
      rw [← hD_eq]; dsimp only [D]; rw [two_smul]; abel
    rw [add_mul]
    conv_lhs => arg 1; rw [hSA_eq]
    conv_lhs => arg 2; rw [hSB_eq]
    rw [mul_add, mul_sub, mul_sub, mul_sub, Matrix.mul_smul, Matrix.mul_smul, hXY, hYX]
    abel
  have hD2 : D * D = X * X + Y * Y := by
    rw [hD_eq, mul_sub, sub_mul, sub_mul, hXY, hYX]; abel
  have hhs_eq : hsNormSq D = ((X * X + Y * Y).trace).re := by
    rw [hsNormSq_eq_trace_re, hD_herm.eq, hD2]
  have hXSB_nn : 0 ≤ ((X * SB).trace).re := trace_mul_nonneg_of_psd hX_herm hSB_herm hX_psd hSB_psd
  have hYSA_nn : 0 ≤ ((Y * SA).trace).re := trace_mul_nonneg_of_psd hY_herm hSA_herm hY_psd hSA_psd
  have hlb : hsNormSq D ≤ ((S * (A - B)).trace).re := by
    rw [htr_S, hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Complex.add_re, Complex.add_re, smul_eq_mul, smul_eq_mul]
    have hr1 : ((2 : ℂ) * (X * SB).trace).re = 2 * ((X * SB).trace).re := by simp
    have hr2 : ((2 : ℂ) * (Y * SA).trace).re = 2 * ((Y * SA).trace).re := by simp
    rw [hr1, hr2, ← hhs_eq]
    linarith
  have hS_op : opNormBoundGen S 1 := opNormBoundGen_hermFunGen hD_herm _ (by norm_num) fun i => by
    by_cases h : 0 ≤ hD_herm.eigenvalues i <;> simp [h]
  have hAB_herm : (A - B).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, hA.eq, hB.eq]
  have hub : ((S * (A - B)).trace).re ≤ traceNorm (A - B) := by
    rw [Matrix.trace_mul_comm]
    calc (((A - B) * S).trace).re
        ≤ ‖((A - B) * S).trace‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
      _ ≤ traceNorm (A - B) * 1 := norm_trace_mul_le_traceNorm_herm hAB_herm hS_op
      _ = traceNorm (A - B) := mul_one _
  exact le_trans hlb hub

lemma traceNorm_herm_le_sqrt_card_mul_hsNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    traceNorm H ≤ Real.sqrt (Fintype.card ι) * hsNorm H := by
  rw [traceNorm_hermitian hH]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ => (1 : ℝ)) (fun i => |hH.eigenvalues i|)
  have hhs : hsNormSq H = ∑ i : ι, |hH.eigenvalues i| ^ 2 := by
    have h1 := hsNormSq_hermFunGen hH id
    rw [hermFunGen_id] at h1
    rw [h1]; refine Finset.sum_congr rfl fun i _ => (sq_abs _).symm
  have hsq : (∑ i : ι, |hH.eigenvalues i|) ^ 2 ≤ (Fintype.card ι : ℝ) * hsNormSq H := by
    simpa [hhs] using hcs
  calc ∑ i : ι, |hH.eigenvalues i|
      = Real.sqrt ((∑ i : ι, |hH.eigenvalues i|) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)).symm
    _ ≤ Real.sqrt ((Fintype.card ι : ℝ) * hsNormSq H) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (Fintype.card ι) * hsNorm H := Real.sqrt_mul (Nat.cast_nonneg _) _

/-! ## Section 5: Simultaneous Equivariant Polar Decomposition -/

/-- Polar decomposition for any invertible square matrix `M`, preserving commutation with every
    Hermitian operator `G` that commutes with `M`. -/
lemma polar_decomposition_of_det_ne_zero {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℂ) (hdet : M.det ≠ 0) :
    ∃ U : Matrix (Fin d) (Fin d) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ M = U * absMat M ∧
      ∀ G : Matrix (Fin d) (Fin d) ℂ, G.IsHermitian → G * M = M * G → G * U = U * G := by
  have hMM_herm := isHermitian_conjTranspose_mul_self M
  have heig_pos : ∀ i : Fin d, 0 < hMM_herm.eigenvalues i := by
    intro i
    have hnn := herm_eigenvalues_nonneg_of_rayleigh_nonneg hMM_herm
      (fun v => by rw [rayleigh_conjTranspose_mul_self]; exact normSqG_nonneg _) i
    refine lt_of_le_of_ne hnn fun hzero => ?_
    set V : Matrix (Fin d) (Fin d) ℂ := (hMM_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    let v : Fin d → ℂ := fun r => V r i
    have hV2 : Vᴴ * V = 1 := Unitary.coe_star_mul_self hMM_herm.eigenvectorUnitary
    have hVv : Vᴴ *ᵥ v = Pi.single i 1 := by
      ext k
      have h := congr_fun (congr_fun hV2 k) i
      simpa [Matrix.mul_apply, mulVec, dotProduct, v, Matrix.one_apply, Pi.single_apply] using h
    obtain ⟨hray, hnorm⟩ := herm_rayleigh_eigenvector hMM_herm v
    have hv_norm : normSqG v = 1 := by
      unfold normSqG; rw [hnorm, hVv]; simp [Pi.single_apply]
    have hMv_norm : normSqG (M *ᵥ v) = 0 := by
      rw [← rayleigh_conjTranspose_mul_self, rayleighG, hray, hVv]
      simp [Pi.single_apply, ← hzero]
    have hMv_zero : M *ᵥ v = 0 := (normSq_eq_zero_iff _).mp hMv_norm
    have hv_ne : v ≠ 0 := by
      intro hv0; rw [hv0] at hv_norm; simp [normSqG] at hv_norm
    have hinv : M⁻¹ *ᵥ (M *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
    rw [hMv_zero, mulVec_zero] at hinv
    exact hv_ne hinv.symm
  let invAbs : Matrix (Fin d) (Fin d) ℂ := hermFunGen hMM_herm (fun x => (Real.sqrt (max x 0))⁻¹)
  have hinv_herm : invAbs.IsHermitian := hermFunGen_isHermitian hMM_herm _
  have hinv_mul_abs : invAbs * absMat M = 1 := by
    unfold invAbs absMat psdSqrt
    rw [hermFunGen_mul]
    have h1 : hermFunGen hMM_herm (fun x => (Real.sqrt (max x 0))⁻¹ * Real.sqrt (max x 0)) =
        hermFunGen hMM_herm (fun _ => 1) := by
      unfold hermFunGen; congr 2; ext i j
      simp only [Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij
        have hpos : 0 < Real.sqrt (max (hMM_herm.eigenvalues i) 0) :=
          Real.sqrt_pos.mpr (lt_of_lt_of_le (heig_pos i) (le_max_left _ _))
        rw [inv_mul_cancel₀ hpos.ne']
      · rfl
    rw [h1, hermFunGen_one]
  have habs_mul_inv : absMat M * invAbs = 1 := by
    unfold invAbs absMat psdSqrt
    rw [hermFunGen_mul]
    have h1 : hermFunGen hMM_herm (fun x => Real.sqrt (max x 0) * (Real.sqrt (max x 0))⁻¹) =
        hermFunGen hMM_herm (fun _ => 1) := by
      unfold hermFunGen; congr 2; ext i j
      simp only [Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij
        have hpos : 0 < Real.sqrt (max (hMM_herm.eigenvalues i) 0) :=
          Real.sqrt_pos.mpr (lt_of_lt_of_le (heig_pos i) (le_max_left _ _))
        rw [mul_inv_cancel₀ hpos.ne']
      · rfl
    rw [h1, hermFunGen_one]
  let U : Matrix (Fin d) (Fin d) ℂ := M * invAbs
  have hUM : U * absMat M = M := by
    dsimp only [U]; rw [Matrix.mul_assoc, hinv_mul_abs, Matrix.mul_one]
  have hU2 : Uᴴ * U = 1 := by
    dsimp only [U]
    calc (M * invAbs)ᴴ * (M * invAbs)
        = invAbs * (Mᴴ * M) * invAbs := by rw [conjTranspose_mul, hinv_herm.eq]; simp only [Matrix.mul_assoc]
      _ = (invAbs * absMat M) * (absMat M * invAbs) := by rw [← absMat_mul_self M]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinv_mul_abs, habs_mul_inv, Matrix.one_mul]
  have hU1 : U * Uᴴ = 1 := mul_eq_one_comm.mp hU2
  refine ⟨U, hU1, hU2, hUM.symm, fun G hG hcomm => ?_⟩
  have hcomm_adj : G * Mᴴ = Mᴴ * G := by
    have h := congrArg Matrix.conjTranspose hcomm
    rw [conjTranspose_mul, conjTranspose_mul, hG.eq] at h
    exact h.symm
  have hcomm_MM : G * (Mᴴ * M) = (Mᴴ * M) * G := by
    calc G * (Mᴴ * M) = (G * Mᴴ) * M := (Matrix.mul_assoc _ _ _).symm
      _ = (Mᴴ * G) * M := by rw [hcomm_adj]
      _ = Mᴴ * (G * M) := Matrix.mul_assoc _ _ _
      _ = Mᴴ * (M * G) := by rw [hcomm]
      _ = (Mᴴ * M) * G := (Matrix.mul_assoc _ _ _).symm
  have hcomm_inv : G * invAbs = invAbs * G := hermFunGen_commute hMM_herm _ hcomm_MM
  calc G * U = (G * M) * invAbs := (Matrix.mul_assoc _ _ _).symm
    _ = (M * G) * invAbs := by rw [hcomm]
    _ = M * (G * invAbs) := Matrix.mul_assoc _ _ _
    _ = M * (invAbs * G) := by rw [hcomm_inv]
    _ = U * G := (Matrix.mul_assoc _ _ _).symm

/-- **Simultaneous Equivariant Polar Decomposition**: For ANY square matrix `M` on `Fin d`,
    there exists a unitary `U` such that `M = U * absMat M` AND `U` commutes with EVERY
    Hermitian matrix `G` that commutes with `M`! -/
theorem polar_decomposition_equivariant {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ∃ U : Matrix (Fin d) (Fin d) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ M = U * absMat M ∧
      ∀ G : Matrix (Fin d) (Fin d) ℂ, G.IsHermitian → G * M = M * G → G * U = U * G := by
  -- Step 1: Construct a sequence `ε_n > 0` with `ε_n → 0` and `det (M + ε_n • 1) ≠ 0`.
  have hex_eps : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / (n + 1 : ℝ) ∧
      (M + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det ≠ 0 := by
    intro n
    let p : Polynomial ℂ := M.charpoly
    have hp_ne : p ≠ 0 := (Matrix.charpoly_monic M).ne_zero
    let S : Finset ℂ := (Finset.range (d + 1)).image (fun k : ℕ => ((-((1 : ℝ) / (n + 1 + k : ℝ)) : ℝ) : ℂ))
    have hcard_S : S.card = d + 1 := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range (d + 1)
      · intro a b hab
        have hre : -((1 : ℝ) / (n + 1 + a : ℝ)) = -((1 : ℝ) / (n + 1 + b : ℝ)) :=
          Complex.ofReal_inj.mp hab
        have hpos_a : (0 : ℝ) < n + 1 + a := by positivity
        have hpos_b : (0 : ℝ) < n + 1 + b := by positivity
        have heq : (n + 1 + a : ℝ) = (n + 1 + b : ℝ) := by
          have h1 : (1 : ℝ) / (n + 1 + a : ℝ) = 1 / (n + 1 + b : ℝ) := by linarith
          field_simp at h1; linarith
        exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))
    have hroots_le : p.roots.toFinset.card ≤ d := by
      calc p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
        _ ≤ p.natDegree := Polynomial.card_roots' p
        _ = d := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hnot_sub : ¬ S ⊆ p.roots.toFinset := fun hsub => by
      have := Finset.card_le_card hsub; omega
    obtain ⟨z, hzS, hz_not_root⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hzS
    let ε : ℝ := 1 / (n + 1 + k : ℝ)
    refine ⟨ε, by positivity, ?_, ?_⟩
    · exact one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k] : (n + 1 : ℝ) ≤ n + 1 + k)
    · have hne0 : p.eval ((-ε : ℝ) : ℂ) ≠ 0 := by
        intro hev
        apply hz_not_root
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
        exact hev
      -- Relate `p.eval (-ε)` to `det (M + ε • 1)` via `charpoly_eq_det_sub`!
      have hdet_eq : p.eval ((-ε : ℝ) : ℂ) = (-1 : ℂ) ^ d * (M + (ε : ℂ) • 1).det := by
        have h1 := Matrix.eval_charpoly M ((-ε : ℝ) : ℂ)
        rw [h1]
        have hmat : Matrix.scalar (Fin d) ((-ε : ℝ) : ℂ) - M =
            (-1 : ℂ) • (M + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
          ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> ring
        rw [hmat, Matrix.det_smul, Fintype.card_fin]
      intro hdet0
      apply hne0
      rw [hdet_eq, hdet0, mul_zero]
  choose ε hε_pos hε_le hdet_ne using hex_eps
  let Mseq : ℕ → Matrix (Fin d) (Fin d) ℂ := fun n => M + ((ε n : ℝ) : ℂ) • 1
  have hex_U : ∀ n : ℕ, ∃ U : Matrix (Fin d) (Fin d) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ Mseq n = U * absMat (Mseq n) ∧
      ∀ G : Matrix (Fin d) (Fin d) ℂ, G.IsHermitian → G * Mseq n = Mseq n * G → G * U = U * G :=
    fun n => polar_decomposition_of_det_ne_zero (Mseq n) (hdet_ne n)
  choose Useq hU1 hU2 hUM hUcomm using hex_U
  -- Step 2: Every entry of `Useq n` has norm `≤ 1`, so `Useq` lies in a compact box!
  let K : Set (Matrix (Fin d) (Fin d) ℂ) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_closedBall (0 : ℂ) 1
  have hUseq_mem : ∀ n : ℕ, Useq n ∈ K := fun n _ _ _ _ => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_entry_le_opNormBoundGen (opNormBoundGen_unitary (hU2 n)) _ _
  let _ : FirstCountableTopology (Matrix (Fin d) (Fin d) ℂ) := inferInstanceAs (FirstCountableTopology (Fin d → Fin d → ℂ))
  obtain ⟨U, _, φ, hφ_mono, hφ_tendsto⟩ := hK_compact.tendsto_subseq hUseq_mem
  -- Helper for finite sums of convergent sequences.
  have hsum_tendsto : ∀ {α R : Type} [AddCommMonoid R] [TopologicalSpace R] [ContinuousAdd R]
      (s : Finset α) (f : α → ℕ → R) (g : α → R),
      (∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds (g a))) →
      Filter.Tendsto (fun n => ∑ a ∈ s, f a n) Filter.atTop (nhds (∑ a ∈ s, g a)) := by
    intro α R _ _ _ s f g hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
  have hmat_tendsto_iff : ∀ (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (A₀ : Matrix (Fin d) (Fin d) ℂ),
      Filter.Tendsto A Filter.atTop (nhds A₀) ↔
      ∀ i j : Fin d, Filter.Tendsto (fun n => A n i j) Filter.atTop (nhds (A₀ i j)) := by
    intro A A₀
    exact (tendsto_pi_nhds (f := fun n => (A n : Fin d → Fin d → ℂ)) (g := (A₀ : Fin d → Fin d → ℂ))).trans
      (forall_congr' fun i => tendsto_pi_nhds)
  -- Step 3: Show `Mseq n → M` and `absMat (Mseq n) → absMat M` entrywise (by Powers–Størmer!).
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    squeeze_zero (fun n => (hε_pos n).le) hε_le tendsto_one_div_add_atTop_nhds_zero_nat
  have hMseq_tendsto : Filter.Tendsto Mseq Filter.atTop (nhds M) := by
    rw [hmat_tendsto_iff]; intro i j
    have hεC : Filter.Tendsto (fun n => ((ε n : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
      have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hε_tendsto
      simpa only [Function.comp_def, Complex.ofReal_zero] using h
    have h1 : Filter.Tendsto (fun n => M i j + ((ε n : ℝ) : ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ) i j)
        Filter.atTop (nhds (M i j + 0 * (1 : Matrix (Fin d) (Fin d) ℂ) i j)) :=
      tendsto_const_nhds.add (hεC.mul tendsto_const_nhds)
    simpa [Mseq] using h1
  have habs_tendsto : Filter.Tendsto (fun n => absMat (Mseq n)) Filter.atTop (nhds (absMat M)) := by
    -- By Powers–Størmer: `hsNormSq (absMat (Mseq n) - absMat M) ≤ traceNorm ((Mseq n)ᴴ (Mseq n) - Mᴴ M)`.
    have hhs_zero : Filter.Tendsto (fun n => hsNormSq (absMat (Mseq n) - absMat M)) Filter.atTop (nhds 0) := by
      have hdiff_tendsto : Filter.Tendsto (fun n => hsNorm ((Mseq n)ᴴ * Mseq n - Mᴴ * M)) Filter.atTop (nhds 0) := by
        have hsq_tendsto : Filter.Tendsto (fun n => hsNormSq ((Mseq n)ᴴ * Mseq n - Mᴴ * M)) Filter.atTop (nhds 0) := by
          unfold hsNormSq
          have hzero : (0 : ℝ) = ∑ _i : Fin d, ∑ _j : Fin d, (0 : ℝ) := by simp
          rw [hzero]
          refine hsum_tendsto (R := ℝ) Finset.univ (fun i n => ∑ j : Fin d, Complex.normSq (((Mseq n)ᴴ * Mseq n - Mᴴ * M) i j)) (fun _ => ∑ _j : Fin d, (0 : ℝ)) fun i _ => ?_
          refine hsum_tendsto (R := ℝ) Finset.univ (fun j n => Complex.normSq (((Mseq n)ᴴ * Mseq n - Mᴴ * M) i j)) (fun _ => (0 : ℝ)) fun j _ => ?_
          have hent : Filter.Tendsto (fun n => ((Mseq n)ᴴ * Mseq n - Mᴴ * M) i j) Filter.atTop (nhds 0) := by
            have hA : Filter.Tendsto (fun n => ((Mseq n)ᴴ * Mseq n) i j) Filter.atTop (nhds ((Mᴴ * M) i j)) := by
              simp only [Matrix.mul_apply, conjTranspose_apply]
              refine hsum_tendsto Finset.univ (fun k n => star (Mseq n k i) * Mseq n k j) (fun k => star (M k i) * M k j) fun k _ => ?_
              have h1 := (hmat_tendsto_iff Mseq M).mp hMseq_tendsto k i
              have h2 := (hmat_tendsto_iff Mseq M).mp hMseq_tendsto k j
              exact (continuous_star.continuousAt.tendsto.comp h1).mul h2
            simpa [sub_self] using hA.sub (tendsto_const_nhds (x := (Mᴴ * M) i j))
          have hns := Complex.continuous_normSq.continuousAt.tendsto.comp hent
          simpa only [Function.comp_def, map_zero] using hns
        have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tendsto
        simpa only [Function.comp_def, hsNorm, Real.sqrt_zero] using h
      refine squeeze_zero (fun n => hsNormSq_nonneg _) (fun n => ?_)
        (by simpa [mul_zero] using (tendsto_const_nhds (x := Real.sqrt (Fintype.card (Fin d)))).mul hdiff_tendsto)
      calc hsNormSq (absMat (Mseq n) - absMat M)
          ≤ traceNorm ((Mseq n)ᴴ * Mseq n - Mᴴ * M) :=
            powers_stormer (isHermitian_conjTranspose_mul_self (Mseq n))
              (isHermitian_conjTranspose_mul_self M)
              (fun v => by rw [rayleigh_conjTranspose_mul_self]; exact normSqG_nonneg _)
              (fun v => by rw [rayleigh_conjTranspose_mul_self]; exact normSqG_nonneg _)
        _ ≤ Real.sqrt (Fintype.card (Fin d)) * hsNorm ((Mseq n)ᴴ * Mseq n - Mᴴ * M) := by
            refine traceNorm_herm_le_sqrt_card_mul_hsNorm ?_
            rw [IsHermitian, conjTranspose_sub, (isHermitian_conjTranspose_mul_self _).eq,
              (isHermitian_conjTranspose_mul_self _).eq]
        _ = Real.sqrt (d : ℝ) * hsNorm ((Mseq n)ᴴ * Mseq n - Mᴴ * M) := by
            rw [Fintype.card_fin]
    rw [hmat_tendsto_iff]; intro i j
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hev := (Metric.tendsto_nhds.mp hhs_zero) (δ ^ 2) (sq_pos_of_pos hδ)
    refine hev.mono fun n hn => ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsNormSq_nonneg _)] at hn
    rw [Complex.dist_eq]
    set Dn := absMat (Mseq n) - absMat M
    have hle_ij : ‖Dn i j‖ ^ 2 ≤ hsNormSq Dn := by
      rw [Complex.sq_norm]
      unfold hsNormSq
      have h1 : Complex.normSq (Dn i j) ≤ ∑ j' : Fin d, Complex.normSq (Dn i j') :=
        Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
      exact le_trans h1 (Finset.single_le_sum
        (f := fun r => ∑ j' : Fin d, Complex.normSq (Dn r j'))
        (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i))
    have hsq_lt : ‖absMat (Mseq n) i j - absMat M i j‖ ^ 2 < δ ^ 2 :=
      lt_of_le_of_lt hle_ij hn
    nlinarith [norm_nonneg (absMat (Mseq n) i j - absMat M i j)]
  -- Step 4: Take limits along the subsequence `φ`!
  have hmat_mul_tendsto : ∀ (A B : ℕ → Matrix (Fin d) (Fin d) ℂ) (A₀ B₀ : Matrix (Fin d) (Fin d) ℂ),
      Filter.Tendsto A Filter.atTop (nhds A₀) → Filter.Tendsto B Filter.atTop (nhds B₀) →
      Filter.Tendsto (fun n => A n * B n) Filter.atTop (nhds (A₀ * B₀)) := by
    intro A B A₀ B₀ hA hB
    rw [hmat_tendsto_iff]; intro i j
    simp only [Matrix.mul_apply]
    refine hsum_tendsto Finset.univ (fun k n => A n i k * B n k j) (fun k => A₀ i k * B₀ k j) fun k _ => ?_
    exact ((hmat_tendsto_iff A A₀).mp hA i k).mul ((hmat_tendsto_iff B B₀).mp hB k j)
  have hmat_adj_tendsto : Filter.Tendsto (fun n => (Useq (φ n))ᴴ) Filter.atTop (nhds Uᴴ) := by
    rw [hmat_tendsto_iff]; intro i j
    simp only [conjTranspose_apply]
    exact continuous_star.continuousAt.tendsto.comp
      ((hmat_tendsto_iff (fun n => Useq (φ n)) U).mp hφ_tendsto j i)
  have hU1_lim : U * Uᴴ = 1 := by
    have ht1 := hmat_mul_tendsto (fun n => Useq (φ n)) (fun n => (Useq (φ n))ᴴ) U Uᴴ
      hφ_tendsto hmat_adj_tendsto
    have ht2 : Filter.Tendsto (fun n => Useq (φ n) * (Useq (φ n))ᴴ) Filter.atTop (nhds 1) := by
      simp_rw [hU1]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht1 ht2
  have hU2_lim : Uᴴ * U = 1 := mul_eq_one_comm.mp hU1_lim
  have hUM_lim : M = U * absMat M := by
    have ht1 := hMseq_tendsto.comp hφ_mono.tendsto_atTop
    have ht2 := hmat_mul_tendsto (fun n => Useq (φ n)) (fun n => absMat (Mseq (φ n))) U (absMat M)
      hφ_tendsto (habs_tendsto.comp hφ_mono.tendsto_atTop)
    have ht1' : Filter.Tendsto (fun n => Useq (φ n) * absMat (Mseq (φ n))) Filter.atTop (nhds M) := by
      have heq : (fun n => Useq (φ n) * absMat (Mseq (φ n))) = Mseq ∘ φ := funext fun n => (hUM (φ n)).symm
      rwa [heq]
    exact tendsto_nhds_unique ht1' ht2
  refine ⟨U, hU1_lim, hU2_lim, hUM_lim, fun G hG hcomm => ?_⟩
  have hcomm_seq : ∀ n : ℕ, G * Useq (φ n) = Useq (φ n) * G := fun n => by
    refine hUcomm (φ n) G hG ?_
    dsimp only [Mseq]
    rw [mul_add, add_mul, hcomm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have ht1 := hmat_mul_tendsto (fun _ => G) (fun n => Useq (φ n)) G U tendsto_const_nhds hφ_tendsto
  have ht2 := hmat_mul_tendsto (fun n => Useq (φ n)) (fun _ => G) U G hφ_tendsto tendsto_const_nhds
  have heq : (fun n => G * Useq (φ n)) = (fun n => Useq (φ n) * G) := funext hcomm_seq
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-! ## Section 6: General Trace Norm Duality, Triangle Inequality & Submultiplicativity -/

lemma norm_trace_mul_le_traceNorm {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) {M : ℝ} (hB : opNormBoundGen B M) :
    ‖(A * B).trace‖ ≤ traceNorm A * M := by
  obtain ⟨U, _, hU2, hAU, _⟩ := polar_decomposition_equivariant A
  have hUB : opNormBoundGen (B * U) M := by
    simpa [mul_one] using opNormBoundGen_mul hB (opNormBoundGen_unitary hU2)
  have htr : (A * B).trace = (absMat A * (B * U)).trace := by
    conv_lhs => rw [hAU]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [htr]
  have h := norm_trace_mul_le_traceNorm_herm (absMat_isHermitian A) hUB
  have habs_tn : traceNorm (absMat A) = traceNorm A :=
    traceNorm_psd (absMat_isHermitian A) (psdSqrt_rayleigh_nonneg _)
  rwa [habs_tn] at h

lemma traceNorm_eq_re_trace_polar {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ∃ U : Matrix (Fin d) (Fin d) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ ((Uᴴ * A).trace).re = traceNorm A := by
  obtain ⟨U, hU1, hU2, hAU, _⟩ := polar_decomposition_equivariant A
  refine ⟨U, hU1, hU2, ?_⟩
  conv_lhs => rw [hAU]
  rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]; rfl

lemma traceNorm_add_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  obtain ⟨U, _, hU2, htr⟩ := traceNorm_eq_re_trace_polar (A + B)
  have hU_op : opNormBoundGen Uᴴ 1 := opNormBoundGen_conjTranspose (opNormBoundGen_unitary hU2)
  rw [← htr, mul_add, Matrix.trace_add, Complex.add_re]
  have h1 : ((Uᴴ * A).trace).re ≤ traceNorm A := by
    rw [Matrix.trace_mul_comm]
    calc ((A * Uᴴ).trace).re ≤ ‖(A * Uᴴ).trace‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
      _ ≤ traceNorm A * 1 := norm_trace_mul_le_traceNorm A Uᴴ hU_op
      _ = traceNorm A := mul_one _
  have h2 : ((Uᴴ * B).trace).re ≤ traceNorm B := by
    rw [Matrix.trace_mul_comm]
    calc ((B * Uᴴ).trace).re ≤ ‖(B * Uᴴ).trace‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
      _ ≤ traceNorm B * 1 := norm_trace_mul_le_traceNorm B Uᴴ hU_op
      _ = traceNorm B := mul_one _
  linarith

lemma traceNorm_smul {d : ℕ} (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    traceNorm (c • A) = ‖c‖ * traceNorm A := by
  have habs : absMat (c • A) = (‖c‖ : ℂ) • absMat A := by
    symm
    refine psd_sqrt_unique (isHermitian_conjTranspose_mul_self (c • A)) ?_
      (fun v => by rw [rayleigh_conjTranspose_mul_self]; exact normSqG_nonneg _)
      (fun v => by
        rw [rayleighG_real_smul]; exact mul_nonneg (norm_nonneg c) (psdSqrt_rayleigh_nonneg _ v)) ?_
    · rw [IsHermitian, conjTranspose_smul, (absMat_isHermitian A).eq, RCLike.star_def,
        Complex.conj_ofReal]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, absMat_mul_self, conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, RCLike.star_def, Complex.conj_mul',
        ← Complex.ofReal_mul, ← sq, Complex.ofReal_pow]
  unfold traceNorm
  rw [habs, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

lemma traceNorm_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    traceNorm (-A) = traceNorm A := by
  have h : -A = (-1 : ℂ) • A := by simp
  rw [h, traceNorm_smul, norm_neg, norm_one, one_mul]

lemma traceNorm_sub_comm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    traceNorm (A - B) = traceNorm (B - A) := by
  rw [← traceNorm_neg (B - A), neg_sub]

lemma traceNorm_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    traceNorm Aᴴ = traceNorm A := by
  have hle : ∀ X : Matrix (Fin d) (Fin d) ℂ, traceNorm Xᴴ ≤ traceNorm X := fun X => by
    obtain ⟨U, _, hU2, htr⟩ := traceNorm_eq_re_trace_polar Xᴴ
    have hU_op : opNormBoundGen U 1 := opNormBoundGen_unitary hU2
    have hconj : ((Uᴴ * Xᴴ).trace).re = ((X * U).trace).re := by
      have h : star (Uᴴ * Xᴴ).trace = (X * U).trace := by
        rw [← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
          conjTranspose_conjTranspose]
      rw [← h, RCLike.star_def, Complex.conj_re]
    rw [← htr, hconj]
    calc ((X * U).trace).re ≤ ‖(X * U).trace‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
      _ ≤ traceNorm X * 1 := norm_trace_mul_le_traceNorm X U hU_op
      _ = traceNorm X := mul_one _
  exact le_antisymm (hle A) (by simpa [conjTranspose_conjTranspose] using hle Aᴴ)

lemma traceNorm_mul_le_opNorm_right {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) {M : ℝ} (hB : opNormBoundGen B M) :
    traceNorm (A * B) ≤ traceNorm A * M := by
  obtain ⟨U, _, hU2, htr⟩ := traceNorm_eq_re_trace_polar (A * B)
  have hBU : opNormBoundGen (B * Uᴴ) M := by
    simpa [mul_one] using opNormBoundGen_mul hB (opNormBoundGen_conjTranspose (opNormBoundGen_unitary hU2))
  rw [← htr, Matrix.trace_mul_comm, Matrix.mul_assoc]
  exact le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
    (norm_trace_mul_le_traceNorm A (B * Uᴴ) hBU)

lemma traceNorm_mul_le_opNorm_left {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) {M : ℝ} (hA : opNormBoundGen A M) :
    traceNorm (A * B) ≤ M * traceNorm B := by
  rw [← traceNorm_conjTranspose (A * B), conjTranspose_mul, mul_comm]
  calc traceNorm (Bᴴ * Aᴴ) ≤ traceNorm Bᴴ * M :=
        traceNorm_mul_le_opNorm_right Bᴴ Aᴴ (opNormBoundGen_conjTranspose hA)
    _ = traceNorm B * M := by rw [traceNorm_conjTranspose]

lemma traceNorm_mul_le_hsNorm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    traceNorm (A * B) ≤ hsNorm A * hsNorm B := by
  obtain ⟨U, _, hU2, htr⟩ := traceNorm_eq_re_trace_polar (A * B)
  rw [← htr]
  have htr2 : (Uᴴ * (A * B)).trace = ((Aᴴ * U)ᴴ * B).trace := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [htr2]
  calc (((Aᴴ * U)ᴴ * B).trace).re
      ≤ ‖((Aᴴ * U)ᴴ * B).trace‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
    _ ≤ hsNorm (Aᴴ * U) * hsNorm B := norm_trace_conjTranspose_mul_le_hsNorm (Aᴴ * U) B
    _ = hsNorm A * hsNorm B := by
        have hU1 : U * Uᴴ = 1 := mul_eq_one_comm.mp hU2
        rw [hsNorm, hsNormSq_mul_unitary Aᴴ hU1, hsNormSq_conjTranspose]; rfl

lemma traceNorm_rankOne {d : ℕ} (u v : Fin d → ℂ) :
    traceNorm (Matrix.of fun i j => u i * star (v j)) =
      Real.sqrt (normSqG u) * Real.sqrt (normSqG v) := by
  let R : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => u i * star (v j)
  have h1 : traceNorm R ≤ Real.sqrt (normSqG u) * Real.sqrt (normSqG v) := by
    obtain ⟨U, _, hU2, htr⟩ := traceNorm_eq_re_trace_polar R
    rw [← htr]
    have htr_dot : (Uᴴ * R).trace = star v ⬝ᵥ (Uᴴ *ᵥ u) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, R, Matrix.of_apply, dotProduct,
        mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [htr_dot]
    have hU_op : opNormBoundGen Uᴴ 1 := opNormBoundGen_conjTranspose (opNormBoundGen_unitary hU2)
    have h := norm_dotProduct_mulVec_le hU_op v u
    rw [one_mul, mul_comm] at h
    exact le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)) h
  have h2 : Real.sqrt (normSqG u) * Real.sqrt (normSqG v) ≤ traceNorm R := by
    by_cases hu : normSqG u = 0
    · rw [hu, Real.sqrt_zero, zero_mul]; exact traceNorm_nonneg R
    · by_cases hv : normSqG v = 0
      · rw [hv, Real.sqrt_zero, mul_zero]; exact traceNorm_nonneg R
      · have hu_pos : 0 < Real.sqrt (normSqG u) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (normSqG_nonneg u) (Ne.symm hu))
        have hv_pos : 0 < Real.sqrt (normSqG v) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (normSqG_nonneg v) (Ne.symm hv))
        let B : Matrix (Fin d) (Fin d) ℂ :=
          Matrix.of fun i j => ((Real.sqrt (normSqG u) * Real.sqrt (normSqG v) : ℝ) : ℂ)⁻¹ * (v i * star (u j))
        have hB_op : opNormBoundGen B 1 := by
          refine ⟨by norm_num, fun w => ?_⟩
          have hBw : B *ᵥ w = (((Real.sqrt (normSqG u) * Real.sqrt (normSqG v) : ℝ) : ℂ)⁻¹ *
              (star u ⬝ᵥ w)) • v := by
            ext i; simp only [B, mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
              Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hBw, normSq_smul, map_mul, map_inv₀, Complex.normSq_ofReal, ← Complex.sq_norm]
          have hcs := norm_dotProduct_le u w
          have hcs2 : ‖star u ⬝ᵥ w‖ ^ 2 ≤ normSqG u * normSqG w := by
            calc ‖star u ⬝ᵥ w‖ ^ 2 ≤ (Real.sqrt (normSqG u) * Real.sqrt (normSqG w)) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hcs 2
              _ = normSqG u * normSqG w := by
                  rw [mul_pow, Real.sq_sqrt (normSqG_nonneg u), Real.sq_sqrt (normSqG_nonneg w)]
          have hden : (Real.sqrt (normSqG u) * Real.sqrt (normSqG v)) *
              (Real.sqrt (normSqG u) * Real.sqrt (normSqG v)) = normSqG u * normSqG v := by
            calc (Real.sqrt (normSqG u) * Real.sqrt (normSqG v)) *
                  (Real.sqrt (normSqG u) * Real.sqrt (normSqG v))
                = (Real.sqrt (normSqG u) * Real.sqrt (normSqG u)) *
                  (Real.sqrt (normSqG v) * Real.sqrt (normSqG v)) := by ring
              _ = normSqG u * normSqG v := by
                  rw [Real.mul_self_sqrt (normSqG_nonneg u), Real.mul_self_sqrt (normSqG_nonneg v)]
          rw [hden, one_pow, one_mul]
          have hu_gt : 0 < normSqG u := lt_of_le_of_ne (normSqG_nonneg u) (Ne.symm hu)
          have hv_gt : 0 < normSqG v := lt_of_le_of_ne (normSqG_nonneg v) (Ne.symm hv)
          calc (normSqG u * normSqG v)⁻¹ * ‖star u ⬝ᵥ w‖ ^ 2 * normSqG v
              ≤ (normSqG u * normSqG v)⁻¹ * (normSqG u * normSqG w) * normSqG v := by
                gcongr
            _ = normSqG w := by field_simp [hu, hv]
        have hRB : ((R * B).trace).re = Real.sqrt (normSqG u) * Real.sqrt (normSqG v) := by
          have htr : (R * B).trace =
              ((Real.sqrt (normSqG u) * Real.sqrt (normSqG v) : ℝ) : ℂ)⁻¹ *
              ((normSqG u : ℝ) : ℂ) * ((normSqG v : ℝ) : ℂ) := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, R, B, Matrix.of_apply]
            have h1 : ∑ i : Fin d, ∑ j : Fin d, u i * star (v j) *
                (((Real.sqrt (normSqG u) * Real.sqrt (normSqG v) : ℝ) : ℂ)⁻¹ * (v j * star (u i))) =
                ((Real.sqrt (normSqG u) * Real.sqrt (normSqG v) : ℝ) : ℂ)⁻¹ *
                (∑ i : Fin d, star (u i) * u i) * (∑ j : Fin d, star (v j) * v j) := by
              set c : ℂ := ((Real.sqrt (normSqG u) * Real.sqrt (normSqG v) : ℝ) : ℂ)⁻¹
              symm
              calc c * (∑ i : Fin d, star (u i) * u i) * (∑ j : Fin d, star (v j) * v j)
                  = (∑ i : Fin d, c * (star (u i) * u i)) * (∑ j : Fin d, star (v j) * v j) := by
                      conv_lhs => arg 1; rw [Finset.mul_sum]
                _ = ∑ i : Fin d, (c * (star (u i) * u i)) * (∑ j : Fin d, star (v j) * v j) :=
                      Finset.sum_mul _ _ _
                _ = ∑ i : Fin d, ∑ j : Fin d, u i * star (v j) * (c * (v j * star (u i))) := by
                      refine Finset.sum_congr rfl fun i _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun j _ => ?_
                      ring
            rw [h1]
            have hsu : ∑ i : Fin d, star (u i) * u i = ((normSqG u : ℝ) : ℂ) := by
              unfold normSqG; rw [Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun i _ => star_mul_self_eq_normSq (u i)
            have hsv : ∑ j : Fin d, star (v j) * v j = ((normSqG v : ℝ) : ℂ) := by
              unfold normSqG; rw [Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun j _ => star_mul_self_eq_normSq (v j)
            rw [hsu, hsv]
          rw [htr, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
          set a := Real.sqrt (normSqG u)
          set b := Real.sqrt (normSqG v)
          have hsq_u : normSqG u = a * a := (Real.mul_self_sqrt (normSqG_nonneg u)).symm
          have hsq_v : normSqG v = b * b := (Real.mul_self_sqrt (normSqG_nonneg v)).symm
          have hne : a * b ≠ 0 := mul_ne_zero hu_pos.ne' hv_pos.ne'
          rw [hsq_u, hsq_v]
          calc (a * b)⁻¹ * (a * a) * (b * b) = (a * b)⁻¹ * (a * b) * (a * b) := by ring
            _ = a * b := by rw [inv_mul_cancel₀ hne, one_mul]
        rw [← hRB]
        calc ((R * B).trace).re ≤ ‖(R * B).trace‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
          _ ≤ traceNorm R * 1 := norm_trace_mul_le_traceNorm R B hB_op
          _ = traceNorm R := mul_one _
  exact le_antisymm h1 h2

/-! ## Section 7: Partial Trace, Kronecker Product & Equivariant Uhlmann Theorem -/

/-- Partial trace over the second (right) subsystem `κ`. -/
def ptraceR {ι κ : Type*} [Fintype κ] (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i₁ i₂ => ∑ k : κ, ρ (i₁, k) (i₂, k)

/-- Partial trace over the first (left) subsystem `ι`. -/
def ptraceL {ι κ : Type*} [Fintype ι] (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Matrix κ κ ℂ :=
  Matrix.of fun k₁ k₂ => ∑ i : ι, ρ (i, k₁) (i, k₂)

lemma trace_mul_kron_one {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    ((A ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ).trace = (A * ptraceR ρ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ptraceR, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  have hinner : ∀ k : κ, ∑ p : ι × κ, (A i₁ p.1 * if k = p.2 then 1 else 0) * ρ p (i₁, k) =
      ∑ i₂ : ι, A i₁ i₂ * ρ (i₂, k) (i₁, k) := fun k => by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    simp [mul_ite, ite_mul]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  rw [Finset.mul_sum]

lemma opNormBoundGen_kron_one {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {M : ℝ} (hA : opNormBoundGen A M) :
    opNormBoundGen (A ⊗ₖ (1 : Matrix κ κ ℂ)) M := by
  refine ⟨hA.1, fun v => ?_⟩
  unfold normSqG
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hslice : ∀ i : ι, ((A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ v) (i, k) = (A *ᵥ (fun j => v (j, k))) i := by
    intro i
    simp only [mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_ite, ite_mul]
  simp_rw [hslice]
  exact hA.2 (fun j => v (j, k))

lemma opNormBoundGen_one_kron {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {B : Matrix κ κ ℂ} {M : ℝ} (hB : opNormBoundGen B M) :
    opNormBoundGen ((1 : Matrix ι ι ℂ) ⊗ₖ B) M := by
  refine ⟨hB.1, fun v => ?_⟩
  unfold normSqG
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hslice : ∀ k : κ, (((1 : Matrix ι ι ℂ) ⊗ₖ B) *ᵥ v) (i, k) = (B *ᵥ (fun l => v (i, l))) k := by
    intro k
    simp only [mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [ite_mul]
  simp_rw [hslice]
  exact hB.2 (fun l => v (i, l))

lemma opNormBoundGen_kron {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} {M₁ M₂ : ℝ}
    (hA : opNormBoundGen A M₁) (hB : opNormBoundGen B M₂) :
    opNormBoundGen (A ⊗ₖ B) (M₁ * M₂) := by
  have hfact : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix κ κ ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hfact]
  exact opNormBoundGen_mul (opNormBoundGen_kron_one hA) (opNormBoundGen_one_kron hB)

lemma opNormBoundGen_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℂ} {M : ℝ} (hA : opNormBoundGen A M) :
    opNormBoundGen Aᵀ M := by
  have hAdj := opNormBoundGen_conjTranspose hA
  refine ⟨hA.1, fun v => ?_⟩
  have h1 : normSqG (Aᵀ *ᵥ v) = normSqG (Aᴴ *ᵥ star v) := by
    unfold normSqG
    refine Finset.sum_congr rfl fun j _ => ?_
    have hconj : star ((Aᵀ *ᵥ v) j) = (Aᴴ *ᵥ star v) j := by
      simp only [mulVec, dotProduct, transpose_apply, conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul']
    rw [← Complex.normSq_conj, ← RCLike.star_def, hconj]
  have h2 : normSqG (star v) = normSqG v := by
    unfold normSqG; simp [RCLike.star_def, Complex.normSq_conj]
  rw [h1, ← h2]
  exact hAdj.2 (star v)

lemma traceNorm_ptraceR_le {dA dB : ℕ}
    (X : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    traceNorm (ptraceR X) ≤ traceNorm (Matrix.reindex finProdFinEquiv finProdFinEquiv X) := by
  obtain ⟨U, _, hU2, htr⟩ := traceNorm_eq_re_trace_polar (ptraceR X)
  have hU_op : opNormBoundGen Uᴴ 1 := opNormBoundGen_conjTranspose (opNormBoundGen_unitary hU2)
  have hUk_op : opNormBoundGen (Uᴴ ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) 1 :=
    opNormBoundGen_kron_one hU_op
  let e := finProdFinEquiv (m := dA) (n := dB)
  let X' := Matrix.reindex e e X
  let B' := Matrix.reindex e e (Uᴴ ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ))
  have hB'_op : opNormBoundGen B' 1 := by
    refine ⟨by norm_num, fun v => ?_⟩
    have hact : ∀ p : Fin dA × Fin dB,
        (B' *ᵥ v) (e p) = ((Uᴴ ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) *ᵥ (v ∘ e)) p := by
      intro p
      simp only [B', mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Function.comp_apply]
      simpa [Equiv.symm_apply_apply] using (e.sum_comp (fun q => (Uᴴ ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) p (e.symm q) * v q)).symm
    have hns1 : normSqG (B' *ᵥ v) = normSqG ((Uᴴ ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) *ᵥ (v ∘ e)) := by
      unfold normSqG
      rw [← e.sum_comp (fun q => Complex.normSq ((B' *ᵥ v) q))]
      exact Finset.sum_congr rfl fun p _ => by rw [hact p]
    have hns2 : normSqG (v ∘ e) = normSqG v := by
      unfold normSqG; exact e.sum_comp (fun q => Complex.normSq (v q))
    rw [hns1, ← hns2]
    exact hUk_op.2 (v ∘ e)
  have htr_eq : (Uᴴ * ptraceR X).trace = (X' * B').trace := by
    rw [← trace_mul_kron_one, Matrix.trace_mul_comm]
    simp only [X', B', Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← e.sum_comp]
    simp
  rw [← htr, htr_eq]
  calc ((X' * B').trace).re ≤ ‖(X' * B').trace‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
    _ ≤ traceNorm X' * 1 := norm_trace_mul_le_traceNorm X' B' hB'_op
    _ = traceNorm X' := mul_one _

/-- Outer product `|φ⟩⟨ψ|`. -/
def outer {ι : Type*} (φ ψ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => φ i * star (ψ j)

/-- **Rotation-Equivariant Uhlmann Purification Theorem**:
    Given unit vectors `φ, ψ` on `Fin dA × Fin dB` with reduced states
    `ρ_φ = ptraceR (outer φ φ)`, `ρ_ψ = ptraceR (outer ψ ψ)` on `Fin dA` and cross-operator
    `M = ptraceL (outer φ ψ)` on `Fin dB`, there exists a unitary `W` on `Fin dB` such that:
    1. `W` commutes with EVERY Hermitian operator `G` on `Fin dB` that commutes with `M`, and
    2. `‖(I ⊗ W) φ - ψ‖^2 ≤ ‖ρ_φ - ρ_ψ‖₁`. -/
theorem uhlmann_equivariant_unitary {dA dB : ℕ}
    (φ ψ : Fin dA × Fin dB → ℂ) (hφ : normSqG φ = 1) (hψ : normSqG ψ = 1) :
    let ρφ := ptraceR (outer φ φ)
    let ρψ := ptraceR (outer ψ ψ)
    let M := ptraceL (outer φ ψ)
    ∃ W : Matrix (Fin dB) (Fin dB) ℂ,
      W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧
      (∀ G : Matrix (Fin dB) (Fin dB) ℂ, G.IsHermitian → G * M = M * G → G * W = W * G) ∧
      normSqG (((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ W) *ᵥ φ - ψ) ≤ traceNorm (ρφ - ρψ) := by
  intro ρφ ρψ M
  let Rφ : Matrix (Fin dA) (Fin dB) ℂ := Matrix.of fun a b => φ (a, b)
  let Rψ : Matrix (Fin dA) (Fin dB) ℂ := Matrix.of fun a b => ψ (a, b)
  have hρφ_eq : ρφ = Rφ * Rφᴴ := by
    ext a₁ a₂; simp [ρφ, ptraceR, outer, Rφ, Matrix.mul_apply, conjTranspose_apply]
  have hρψ_eq : ρψ = Rψ * Rψᴴ := by
    ext a₁ a₂; simp [ρψ, ptraceR, outer, Rψ, Matrix.mul_apply, conjTranspose_apply]
  have hM_eq : M = (Rψᴴ * Rφ)ᵀ := by
    ext b₁ b₂
    simp only [M, ptraceL, outer, Rφ, Rψ, transpose_apply, Matrix.mul_apply, conjTranspose_apply,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hρφ_herm : ρφ.IsHermitian := by rw [hρφ_eq]; exact isHermitian_mul_conjTranspose_self Rφ
  have hρψ_herm : ρψ.IsHermitian := by rw [hρψ_eq]; exact isHermitian_mul_conjTranspose_self Rψ
  have hρφ_psd : ∀ v, 0 ≤ rayleighG ρφ v := fun v => by
    rw [hρφ_eq]; have : Rφ * Rφᴴ = (Rφᴴ)ᴴ * Rφᴴ := by rw [conjTranspose_conjTranspose]
    rw [this, rayleigh_conjTranspose_mul_self]; exact normSqG_nonneg _
  have hρψ_psd : ∀ v, 0 ≤ rayleighG ρψ v := fun v => by
    rw [hρψ_eq]; have : Rψ * Rψᴴ = (Rψᴴ)ᴴ * Rψᴴ := by rw [conjTranspose_conjTranspose]
    rw [this, rayleigh_conjTranspose_mul_self]; exact normSqG_nonneg _
  -- Step 1: Equivariant polar decomposition `M = U * |M|`, set `W = Uᴴ`.
  obtain ⟨U, hU1, hU2, hUM, hUcomm⟩ := polar_decomposition_equivariant M
  let W : Matrix (Fin dB) (Fin dB) ℂ := Uᴴ
  have hW1 : W * Wᴴ = 1 := by simpa [W, conjTranspose_conjTranspose] using hU2
  have hW2 : Wᴴ * W = 1 := by simpa [W, conjTranspose_conjTranspose] using hU1
  have hWcomm : ∀ G : Matrix (Fin dB) (Fin dB) ℂ, G.IsHermitian → G * M = M * G → G * W = W * G := by
    intro G hG hcomm
    have hGU := hUcomm G hG hcomm
    have h := congrArg Matrix.conjTranspose hGU
    rw [conjTranspose_mul, conjTranspose_mul, hG.eq] at h
    exact h.symm
  have hWM_tr : ((W * M).trace).re = traceNorm M := by
    dsimp only [W]; conv_lhs => rw [hUM]
    rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]; rfl
  -- Step 2: Lower bound `traceNorm M ≥ Re Tr(√ρφ * √ρψ)` via partial isometries `Pφ, Pψ`.
  let invSφ := hermFunGen hρφ_herm (fun x => if 0 < x then (Real.sqrt x)⁻¹ else 0)
  let invSψ := hermFunGen hρψ_herm (fun x => if 0 < x then (Real.sqrt x)⁻¹ else 0)
  let Pφ : Matrix (Fin dA) (Fin dB) ℂ := invSφ * Rφ
  let Pψ : Matrix (Fin dA) (Fin dB) ℂ := invSψ * Rψ
  have hsupp_eq : ∀ {A : Matrix (Fin dA) (Fin dA) ℂ} (hA : A.IsHermitian)
      (hA_psd : ∀ v, 0 ≤ rayleighG A v),
      let invS := hermFunGen hA (fun x => if 0 < x then (Real.sqrt x)⁻¹ else 0)
      let supp := hermFunGen hA (fun x => if 0 < x then (1 : ℝ) else 0)
      invS * A * invS = supp ∧ psdSqrt hA * supp = psdSqrt hA ∧ supp * psdSqrt hA = psdSqrt hA := by
    intro A hA hA_psd invS supp
    have hA_id : A = hermFunGen hA id := (hermFunGen_id hA).symm
    refine ⟨?_, ?_, ?_⟩
    · conv_lhs => rw [hA_id]
      dsimp only [invS, supp]
      rw [hermFunGen_mul, hermFunGen_mul]
      unfold hermFunGen; congr 2; ext i j
      simp only [Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; congr 1
        by_cases hp : 0 < hA.eigenvalues i
        · simp only [hp, ↓reduceIte, id_eq]
          have hsq : Real.sqrt (hA.eigenvalues i) * Real.sqrt (hA.eigenvalues i) = hA.eigenvalues i :=
            Real.mul_self_sqrt hp.le
          have hne : Real.sqrt (hA.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
          field_simp [hne]; linarith
        · simp [hp]
      · simp [hij]
    · unfold psdSqrt; dsimp only [supp]; rw [hermFunGen_mul]
      unfold hermFunGen; congr 2; ext i j
      simp only [Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; congr 1
        have hnn := herm_eigenvalues_nonneg_of_rayleigh_nonneg hA hA_psd i
        by_cases hp : 0 < hA.eigenvalues i
        · simp [hp]
        · have hz : hA.eigenvalues i = 0 := le_antisymm (not_lt.mp hp) hnn
          simp [hz]
      · simp [hij]
    · unfold psdSqrt; dsimp only [supp]; rw [hermFunGen_mul]
      unfold hermFunGen; congr 2; ext i j
      simp only [Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; congr 1
        have hnn := herm_eigenvalues_nonneg_of_rayleigh_nonneg hA hA_psd i
        by_cases hp : 0 < hA.eigenvalues i
        · simp [hp]
        · have hz : hA.eigenvalues i = 0 := le_antisymm (not_lt.mp hp) hnn
          simp [hz]
      · simp [hij]
  obtain ⟨hPφ_proj, hSφ_supp, hsupp_Sφ⟩ := hsupp_eq hρφ_herm hρφ_psd
  obtain ⟨hPψ_proj, hSψ_supp, hsupp_Sψ⟩ := hsupp_eq hρψ_herm hρψ_psd
  have hPφ_op : opNormBoundGen Pφ 1 := by
    have hAdj : opNormBoundGen Pφᴴ 1 := by
      refine ⟨by norm_num, fun v => ?_⟩
      rw [← rayleigh_conjTranspose_mul_self, conjTranspose_conjTranspose]
      have hprod : Pφ * Pφᴴ = hermFunGen hρφ_herm (fun x => if 0 < x then (1 : ℝ) else 0) := by
        dsimp only [Pφ]
        rw [conjTranspose_mul, (hermFunGen_isHermitian hρφ_herm _).eq, Matrix.mul_assoc,
          ← Matrix.mul_assoc Rφ Rφᴴ _, ← hρφ_eq, ← Matrix.mul_assoc, hPφ_proj]
      rw [hprod, one_pow, one_mul]
      have h1_op := opNormBoundGen_hermFunGen hρφ_herm (fun x => if 0 < x then (1 : ℝ) else 0) (M := 1)
        (by norm_num) (fun i => by by_cases h : 0 < hρφ_herm.eigenvalues i <;> simp [h])
      calc rayleighG (hermFunGen hρφ_herm (fun x => if 0 < x then (1 : ℝ) else 0)) v
          ≤ ‖star v ⬝ᵥ (hermFunGen hρφ_herm (fun x => if 0 < x then (1 : ℝ) else 0) *ᵥ v)‖ :=
            le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
        _ ≤ 1 * Real.sqrt (normSqG v) * Real.sqrt (normSqG v) := norm_dotProduct_mulVec_le h1_op v v
        _ = normSqG v := by rw [one_mul, Real.mul_self_sqrt (normSqG_nonneg v)]
    simpa [conjTranspose_conjTranspose] using opNormBoundGen_conjTranspose hAdj
  have hPψ_op : opNormBoundGen Pψ 1 := by
    have hAdj : opNormBoundGen Pψᴴ 1 := by
      refine ⟨by norm_num, fun v => ?_⟩
      rw [← rayleigh_conjTranspose_mul_self, conjTranspose_conjTranspose]
      have hprod : Pψ * Pψᴴ = hermFunGen hρψ_herm (fun x => if 0 < x then (1 : ℝ) else 0) := by
        dsimp only [Pψ]
        rw [conjTranspose_mul, (hermFunGen_isHermitian hρψ_herm _).eq, Matrix.mul_assoc,
          ← Matrix.mul_assoc Rψ Rψᴴ _, ← hρψ_eq, ← Matrix.mul_assoc, hPψ_proj]
      rw [hprod, one_pow, one_mul]
      have h1_op := opNormBoundGen_hermFunGen hρψ_herm (fun x => if 0 < x then (1 : ℝ) else 0) (M := 1)
        (by norm_num) (fun i => by by_cases h : 0 < hρψ_herm.eigenvalues i <;> simp [h])
      calc rayleighG (hermFunGen hρψ_herm (fun x => if 0 < x then (1 : ℝ) else 0)) v
          ≤ ‖star v ⬝ᵥ (hermFunGen hρψ_herm (fun x => if 0 < x then (1 : ℝ) else 0) *ᵥ v)‖ :=
            le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
        _ ≤ 1 * Real.sqrt (normSqG v) * Real.sqrt (normSqG v) := norm_dotProduct_mulVec_le h1_op v v
        _ = normSqG v := by rw [one_mul, Real.mul_self_sqrt (normSqG_nonneg v)]
    simpa [conjTranspose_conjTranspose] using opNormBoundGen_conjTranspose hAdj
  let V : Matrix (Fin dB) (Fin dB) ℂ := (Pφᴴ * Pψ)ᵀ
  have hV_op : opNormBoundGen V 1 := by
    have h1 := opNormBoundGen_mul (opNormBoundGen_conjTranspose hPφ_op) hPψ_op
    rw [one_mul] at h1
    exact opNormBoundGen_transpose h1
  have hR_prod_invS : ∀ {R : Matrix (Fin dA) (Fin dB) ℂ} {A : Matrix (Fin dA) (Fin dA) ℂ}
      (hA : A.IsHermitian) (hA_eq : A = R * Rᴴ) (hA_psd : ∀ v, 0 ≤ rayleighG A v),
      R * (hermFunGen hA (fun x => if 0 < x then (Real.sqrt x)⁻¹ else 0) * R)ᴴ = psdSqrt hA := by
    intro R A hA hA_eq hA_psd
    rw [conjTranspose_mul, (hermFunGen_isHermitian hA _).eq, ← Matrix.mul_assoc, ← hA_eq]
    conv_lhs => arg 1; rw [← hermFunGen_id hA]
    rw [hermFunGen_mul]; unfold psdSqrt hermFunGen; congr 2; ext i j
    simp only [Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; congr 1
      have hnn := herm_eigenvalues_nonneg_of_rayleigh_nonneg hA hA_psd i
      by_cases hp : 0 < hA.eigenvalues i
      · simp only [hp, ↓reduceIte, id_eq, max_eq_left hnn]
        have hsq : Real.sqrt (hA.eigenvalues i) * Real.sqrt (hA.eigenvalues i) = hA.eigenvalues i :=
          Real.mul_self_sqrt hp.le
        have hne : Real.sqrt (hA.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
        field_simp [hne]; linarith
      · have hz : hA.eigenvalues i = 0 := le_antisymm (not_lt.mp hp) hnn
        simp [hz]
    · simp [hij]
  have hMV_tr : (M * V).trace = (psdSqrt hρφ_herm * psdSqrt hρψ_herm).trace := by
    rw [hM_eq]
    dsimp only [V]
    rw [← Matrix.transpose_mul, Matrix.trace_transpose]
    -- `((Pφᴴ * Pψ) * (Rψᴴ * Rφ)).trace = (Rφ * Pφᴴ * (Pψ * Rψᴴ)).trace`
    have h1 : ((Pφᴴ * Pψ) * (Rψᴴ * Rφ)).trace = ((Rφ * Pφᴴ) * (Pψ * Rψᴴ)).trace := by
      calc ((Pφᴴ * Pψ) * (Rψᴴ * Rφ)).trace
          = (Rφ * (Pφᴴ * Pψ * Rψᴴ)).trace := by
              rw [← Matrix.mul_assoc (Pφᴴ * Pψ) Rψᴴ Rφ, Matrix.trace_mul_comm]
        _ = ((Rφ * Pφᴴ) * (Pψ * Rψᴴ)).trace := by simp only [Matrix.mul_assoc]
    rw [h1]
    have hleft : Rφ * Pφᴴ = psdSqrt hρφ_herm := hR_prod_invS hρφ_herm hρφ_eq hρφ_psd
    have hright : Pψ * Rψᴴ = psdSqrt hρψ_herm := by
      have h := congrArg Matrix.conjTranspose (hR_prod_invS hρψ_herm hρψ_eq hρψ_psd)
      simpa [conjTranspose_mul, conjTranspose_conjTranspose, (psdSqrt_isHermitian hρψ_herm).eq] using h
    rw [hleft, hright]
  have htr_le_tn : ((psdSqrt hρφ_herm * psdSqrt hρψ_herm).trace).re ≤ traceNorm M := by
    rw [← hMV_tr]
    calc ((M * V).trace).re ≤ ‖(M * V).trace‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
      _ ≤ traceNorm M * 1 := norm_trace_mul_le_traceNorm M V hV_op
      _ = traceNorm M := mul_one _
  -- Step 3: Connect `‖(I ⊗ W) φ - ψ‖^2 = 2 - 2 Re Tr(W M)` to `hsNormSq (√ρφ - √ρψ) ≤ traceNorm (ρφ - ρψ)`!
  have hdot_W : star ψ ⬝ᵥ (((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ W) *ᵥ φ) = (W * M).trace := by
    simp only [dotProduct, mulVec, Pi.star_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, M, ptraceL, outer, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin dA, ∀ b : Fin dB,
        ∑ p : Fin dA × Fin dB, (if a = p.1 then (1 : ℂ) else 0) * W b p.2 * φ p =
        ∑ b' : Fin dB, W b b' * φ (a, b') := fun a b => by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun b' _ => ?_
      simp [ite_mul]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    refine Finset.sum_congr rfl fun a _ => by ring
  have hnorm_Wφ : normSqG (((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ W) *ᵥ φ) = 1 := by
    have hU : ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ W)ᴴ * ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ W) = 1 := by
      rw [Matrix.conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, hW2, Matrix.one_kronecker_one]
    rw [normSq_unitary_mulVec hU, hφ]
  have hdiff_normSq : normSqG (((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ W) *ᵥ φ - ψ) =
      2 - 2 * traceNorm M := by
    set u := ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ W) *ᵥ φ
    rw [← normSqG_eq_dotProduct_re, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      Complex.sub_re, Complex.sub_re, Complex.sub_re, normSqG_eq_dotProduct_re,
      normSqG_eq_dotProduct_re, hnorm_Wφ, hψ]
    have hsym : (star u ⬝ᵥ ψ).re = (star ψ ⬝ᵥ u).re := by
      have h : star (star ψ ⬝ᵥ u) = star u ⬝ᵥ ψ := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [← h, RCLike.star_def, Complex.conj_re]
    rw [hsym, hdot_W, hWM_tr]
    ring
  have hhs_sqrt : hsNormSq (psdSqrt hρφ_herm - psdSqrt hρψ_herm) =
      2 - 2 * ((psdSqrt hρφ_herm * psdSqrt hρψ_herm).trace).re := by
    set SA := psdSqrt hρφ_herm
    set SB := psdSqrt hρψ_herm
    have hSA_h : SA.IsHermitian := psdSqrt_isHermitian hρφ_herm
    have hSB_h : SB.IsHermitian := psdSqrt_isHermitian hρψ_herm
    rw [hsNormSq_eq_trace_re, conjTranspose_sub, hSA_h.eq, hSB_h.eq, mul_sub, sub_mul, sub_mul,
      psdSqrt_mul_self hρφ_herm hρφ_psd, psdSqrt_mul_self hρψ_herm hρψ_psd,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm SB SA,
      Complex.sub_re, Complex.sub_re, Complex.sub_re]
    have htrφ : (ρφ.trace).re = 1 := by
      rw [← hφ]; unfold normSqG ρφ ptraceR outer
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Complex.re_sum]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [mul_comm, star_mul_self_eq_normSq, Complex.ofReal_re]
    have htrψ : (ρψ.trace).re = 1 := by
      rw [← hψ]; unfold normSqG ρψ ptraceR outer
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Complex.re_sum]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [mul_comm, star_mul_self_eq_normSq, Complex.ofReal_re]
    linarith
  have hPS := powers_stormer hρφ_herm hρψ_herm hρφ_psd hρψ_psd
  refine ⟨W, hW1, hW2, hWcomm, ?_⟩
  linarith

end
end QMC.DiamondWires
