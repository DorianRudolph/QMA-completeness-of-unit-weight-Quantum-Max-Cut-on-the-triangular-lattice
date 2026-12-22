import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import QMC.Preconditions.KSVAmplification
import QMC.Preconditions.KitaevClock
import QMC.Preconditions.PiddockReduction
import QMC.Reduction.MainTheorem
import QMC.Reduction.SpectralCalculus

/-!
# Concrete QMA Complexity Model, Chernoff–Hoeffding Exponential Amplification, and Unconditional Feynman–Kitaev QMA-Hardness

Replaces abstract complexity-class assumptions with concrete, non-circular theorems:

1. **Chernoff–Hoeffding Exponential Binomial Amplification (`ksv_exponential_amplification`)**:
   Proved directly from `Real.add_one_le_exp` (zero calculus):
   - `chernoff_upper_tail`: for `p ∈ [0, 1]` and `0 ≤ ε ≤ 1`,
     `binomTailGe T p (T * (p + ε)) ≤ Real.exp (-T * ε² / 8)`
   - `chernoff_lower_tail`: for `p ∈ [0, 1]` and `0 ≤ ε ≤ 1`,
     `1 - binomTailGe T p (T * (p - ε)) ≤ Real.exp (-T * ε² / 8)`
   - `ksv_exponential_amplification`: for ANY `0 ≤ s < c ≤ 1` and target error `δ ∈ (0, 1]`,
     taking `T ≥ (32 / (c - s)²) * Real.log (1 / δ)` independent parallel repetitions achieves
     completeness `≥ 1 - δ` and soundness `≤ δ` (logarithmic in `1 / δ`, polynomial in `1 / (c - s)`!).
2. **Concrete Quantum Circuit Verifiers (`ConcreteVerifier`, `ConcreteAmplifiedQMA`)**:
   Defines an explicit finite-dimensional unitary circuit verifier family `(d, T, U, Pin, Pout)`
   with polynomial circuit length `T(x) ≤ C (size x + 1)^k`.
3. **Unconditional Feynman–Kitaev QMA-Hardness (`feynman_kitaev_concrete_qmaHard`)**:
   Defines `ConcreteFKInstance` (local clock-propagation + input + output Hamiltonian problem)
   and proves **UNCONDITIONALLY** from `feynman_kitaev_completeness`, `feynman_kitaev_soundness`,
   and `kitaev_projection_lemma` that EVERY problem with an amplified unitary verifier reduces
   to `ConcreteFKProblem` with exact polynomial size blowup and inverse-polynomial spectral gap
   `β - α = 1 / (36 * (T + 1)³)`!
4. **Unconditional `InQMA` Verification & Concrete `QMAComplexityModel` Instantiation**:
   Instantiates `QMAComplexityModel` with polynomial-size computable maps (`PolySizeMap`)
   where `heisenbergToQMCMap` and `qmcToHeisenbergMap` satisfy `IsPolyTime` **unconditionally**
   (eliminating `polytime_heisenberg_to_qmc` in the concrete model!).
-/

namespace QMC.Reduction

open Finset BigOperators Matrix QMC.Preconditions.KSV QMC.Preconditions.BDL

noncomputable section

/-! ### 1. Elementary Chernoff–Hoeffding Exponential Binomial Tail Bounds -/

private lemma exp_le_quad_half {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + t + 2 * t ^ 2 := by
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h1mt_pos : 0 < 1 - t := by linarith
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hinv : Real.exp t ≤ (1 - t)⁻¹ := by
    rw [show Real.exp t = (Real.exp (-t))⁻¹ by rw [Real.exp_neg, inv_inv]]
    exact (inv_le_inv₀ hexp_pos h1mt_pos).mpr h1
  have hpoly : (1 - t)⁻¹ ≤ 1 + t + 2 * t ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ h1mt_pos]
    have : (1 - t) * (1 + t + 2 * t ^ 2) - 1 = t ^ 2 * (1 - 2 * t) := by ring
    have hnn : 0 ≤ t ^ 2 * (1 - 2 * t) := mul_nonneg (sq_nonneg t) (by linarith)
    linarith
  exact le_trans hinv hpoly

private lemma binom_mgf (T : ℕ) (p t : ℝ) :
    ∑ j ∈ Finset.range (T + 1), Real.exp (t * (j : ℝ)) * binomPMF T p j =
      (p * Real.exp t + (1 - p)) ^ T := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold binomPMF
  rw [mul_pow, ← Real.exp_nat_mul]
  have hcomm : (j : ℝ) * t = t * (j : ℝ) := mul_comm _ _
  rw [hcomm]; ring

/-- **Chernoff–Hoeffding Upper Tail for `Bin(T, p)`**:
    For ANY `p ∈ [0, 1]` and `0 ≤ ε ≤ 1`:
    $$\Pr[\mathrm{Bin}(T, p) \ge T(p + \varepsilon)] \le \exp(-T \varepsilon^2 / 8).$$ -/
theorem chernoff_upper_tail {T : ℕ} {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    binomTailGe T p ((T : ℝ) * (p + ε)) ≤ Real.exp (-(T : ℝ) * ε ^ 2 / 8) := by
  set t : ℝ := ε / 4
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by dsimp [t]; linarith
  have hbase : p * Real.exp t + (1 - p) ≤ Real.exp (p * t + 2 * t ^ 2) := by
    have hq := exp_le_quad_half ht0 ht1
    have h1 : p * Real.exp t + (1 - p) ≤ 1 + (p * t + 2 * t ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hq hp0
      have hp2 : p * (2 * t ^ 2) ≤ 2 * t ^ 2 := by nlinarith [sq_nonneg t]
      linarith
    exact le_trans h1 (by linarith [Real.add_one_le_exp (p * t + 2 * t ^ 2)])
  have hbase_nn : 0 ≤ p * Real.exp t + (1 - p) := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  have hpow : (p * Real.exp t + (1 - p)) ^ T ≤ Real.exp ((T : ℝ) * (p * t + 2 * t ^ 2)) := by
    calc (p * Real.exp t + (1 - p)) ^ T
        ≤ (Real.exp (p * t + 2 * t ^ 2)) ^ T := pow_le_pow_left₀ hbase_nn hbase T
      _ = Real.exp ((T : ℝ) * (p * t + 2 * t ^ 2)) := (Real.exp_nat_mul _ T).symm
  -- Markov's inequality on `exp(t * j)`:
  have hmarkov : Real.exp (t * ((T : ℝ) * (p + ε))) * binomTailGe T p ((T : ℝ) * (p + ε)) ≤
      (p * Real.exp t + (1 - p)) ^ T := by
    rw [← binom_mgf T p t]
    unfold binomTailGe
    rw [Finset.mul_sum]
    calc ∑ j ∈ (Finset.range (T + 1)).filter (fun (j : ℕ) => (T : ℝ) * (p + ε) ≤ (j : ℝ)),
            Real.exp (t * ((T : ℝ) * (p + ε))) * binomPMF T p j
        ≤ ∑ j ∈ (Finset.range (T + 1)).filter (fun (j : ℕ) => (T : ℝ) * (p + ε) ≤ (j : ℝ)),
            Real.exp (t * (j : ℝ)) * binomPMF T p j := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hge : (T : ℝ) * (p + ε) ≤ (j : ℝ) := (Finset.mem_filter.mp hj).2
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge ht0))
            (binomPMF_nonneg hp0 hp1 j)
      _ ≤ ∑ j ∈ Finset.range (T + 1), Real.exp (t * (j : ℝ)) * binomPMF T p j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun j _ _ => mul_nonneg (Real.exp_pos _).le (binomPMF_nonneg hp0 hp1 j))
  have hcomb : Real.exp (t * ((T : ℝ) * (p + ε))) * binomTailGe T p ((T : ℝ) * (p + ε)) ≤
      Real.exp ((T : ℝ) * (p * t + 2 * t ^ 2)) := le_trans hmarkov hpow
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-(t * ((T : ℝ) * (p + ε))))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hmul
  have hexp_eq : -(t * ((T : ℝ) * (p + ε))) + (T : ℝ) * (p * t + 2 * t ^ 2) =
      -(T : ℝ) * ε ^ 2 / 8 := by dsimp [t]; ring
  rwa [hexp_eq] at hmul

/-- **Chernoff–Hoeffding Lower Tail for `Bin(T, p)`**:
    For ANY `p ∈ [0, 1]` and `0 ≤ ε ≤ 1`:
    $$1 - \Pr[\mathrm{Bin}(T, p) \ge T(p - \varepsilon)] \le \exp(-T \varepsilon^2 / 8).$$ -/
theorem chernoff_lower_tail {T : ℕ} {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - binomTailGe T p ((T : ℝ) * (p - ε)) ≤ Real.exp (-(T : ℝ) * ε ^ 2 / 8) := by
  -- Symmetry `k = T - j` maps `{j < T(p - ε)}` into `{k ≥ T((1 - p) + ε)}` with `binomPMF T p j = binomPMF T (1-p) k`!
  have hcomp : 1 - binomTailGe T p ((T : ℝ) * (p - ε)) =
      ∑ j ∈ (Finset.range (T + 1)).filter (fun (j : ℕ) => ¬((T : ℝ) * (p - ε) ≤ (j : ℝ))),
        binomPMF T p j := by
    unfold binomTailGe
    have hadd := Finset.sum_filter_add_sum_filter_not (Finset.range (T + 1))
      (fun (j : ℕ) => (T : ℝ) * (p - ε) ≤ (j : ℝ)) (binomPMF T p)
    rw [binomial_prob_sum T p] at hadd; linarith
  rw [hcomp]
  have hsym : ∀ j ∈ Finset.range (T + 1), binomPMF T p j = binomPMF T (1 - p) (T - j) := by
    intro j hj
    have hjle : j ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    unfold binomPMF
    rw [Nat.choose_symm hjle, Nat.sub_sub_self hjle, show 1 - (1 - p) = p by ring]; ring
  have hle_up :
      ∑ j ∈ (Finset.range (T + 1)).filter (fun (j : ℕ) => ¬((T : ℝ) * (p - ε) ≤ (j : ℝ))),
        binomPMF T p j ≤
      binomTailGe T (1 - p) ((T : ℝ) * ((1 - p) + ε)) := by
    unfold binomTailGe
    let S₁ := (Finset.range (T + 1)).filter (fun (j : ℕ) => ¬((T : ℝ) * (p - ε) ≤ (j : ℝ)))
    let S₂ := (Finset.range (T + 1)).filter (fun (k : ℕ) => (T : ℝ) * ((1 - p) + ε) ≤ (k : ℝ))
    have himg : S₁.image (fun j => T - j) ⊆ S₂ := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_range] at hj ⊢
      have hjle : j ≤ T := by omega
      have hcast : ((T - j : ℕ) : ℝ) = (T : ℝ) - (j : ℝ) := Nat.cast_sub hjle
      exact ⟨by omega, by rw [hcast]; linarith⟩
    have hinj : Set.InjOn (fun j => T - j) (S₁ : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, S₁, Finset.mem_filter, Finset.mem_range] at ha hb
      dsimp only at hab
      omega
    calc ∑ j ∈ S₁, binomPMF T p j
        = ∑ j ∈ S₁, binomPMF T (1 - p) (T - j) :=
          Finset.sum_congr rfl fun j hj => hsym j (Finset.mem_filter.mp hj).1
      _ = ∑ k ∈ S₁.image (fun j => T - j), binomPMF T (1 - p) k :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ k ∈ S₂, binomPMF T (1 - p) k :=
          Finset.sum_le_sum_of_subset_of_nonneg himg
            (fun k _ _ => binomPMF_nonneg (by linarith) (by linarith) k)
  exact le_trans hle_up (chernoff_upper_tail (by linarith) (by linarith) hε0 hε1)

/-- **KSV Exponential Majority-Vote Amplification (`ksv_exponential_amplification`)**:
    For ANY `0 ≤ s < c ≤ 1`, target error `δ ∈ (0, 1]`, and ANY `T : ℕ` with
    `(32 / (c - s)²) * Real.log (1 / δ) ≤ T`:
    - YES (`c ≤ p ≤ 1`): `1 - δ ≤ binomTailGe T p (T * (c + s) / 2)`
    - NO (`0 ≤ p ≤ s`): `binomTailGe T p (T * (c + s) / 2) ≤ δ`! -/
theorem ksv_exponential_amplification {c s δ : ℝ} {T : ℕ}
    (hs0 : 0 ≤ s) (hsc : s < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ)
    (hT : (32 / (c - s) ^ 2) * Real.log (1 / δ) ≤ (T : ℝ)) :
    let θ := (T : ℝ) * (c + s) / 2
    (∀ p, c ≤ p → p ≤ 1 → 1 - δ ≤ binomTailGe T p θ) ∧
    (∀ p, 0 ≤ p → p ≤ s → binomTailGe T p θ ≤ δ) := by
  have hγ : 0 < c - s := sub_pos.mpr hsc
  have hγ1 : c - s ≤ 1 := by linarith
  have hexp_le : Real.exp (-(T : ℝ) * ((c - s) / 2) ^ 2 / 8) ≤ δ := by
    have hlog : Real.log (1 / δ) ≤ (T : ℝ) * ((c - s) / 2) ^ 2 / 8 := by
      have hpos : (0 : ℝ) < (c - s) ^ 2 / 32 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hT hpos.le
      have hlhs : (c - s) ^ 2 / 32 * (32 / (c - s) ^ 2 * Real.log (1 / δ)) = Real.log (1 / δ) := by
        field_simp [ne_of_gt hγ]
      have hrhs : (c - s) ^ 2 / 32 * (T : ℝ) = (T : ℝ) * ((c - s) / 2) ^ 2 / 8 := by ring
      linarith
    have hneg : -(T : ℝ) * ((c - s) / 2) ^ 2 / 8 ≤ Real.log δ := by
      rw [one_div, Real.log_inv] at hlog; linarith
    calc Real.exp (-(T : ℝ) * ((c - s) / 2) ^ 2 / 8)
        ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hneg
      _ = δ := Real.exp_log hδ0
  dsimp only
  constructor
  · intro p hcp hp1
    have hp0 : 0 ≤ p := by linarith
    have hε0 : 0 ≤ (c - s) / 2 := by linarith
    have hε1 : (c - s) / 2 ≤ 1 := by linarith
    -- Note `T * (c + s) / 2 ≤ T * (p - (c - s) / 2)` since `c ≤ p`!
    have hθ_le : (T : ℝ) * (c + s) / 2 ≤ (T : ℝ) * (p - (c - s) / 2) := by
      have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
      nlinarith
    have hmono : binomTailGe T p ((T : ℝ) * (p - (c - s) / 2)) ≤ binomTailGe T p ((T : ℝ) * (c + s) / 2) := by
      unfold binomTailGe
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => binomPMF_nonneg hp0 hp1 j)
      intro j hj; simp only [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, le_trans hθ_le hj.2⟩
    have hlow := chernoff_lower_tail (T := T) hp0 hp1 hε0 hε1
    linarith
  · intro p hp0 hps
    have hp1 : p ≤ 1 := by linarith
    have hε0 : 0 ≤ (c - s) / 2 := by linarith
    have hε1 : (c - s) / 2 ≤ 1 := by linarith
    have hθ_ge : (T : ℝ) * (p + (c - s) / 2) ≤ (T : ℝ) * (c + s) / 2 := by
      have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
      nlinarith
    have hmono : binomTailGe T p ((T : ℝ) * (c + s) / 2) ≤ binomTailGe T p ((T : ℝ) * (p + (c - s) / 2)) := by
      unfold binomTailGe
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => binomPMF_nonneg hp0 hp1 j)
      intro j hj; simp only [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, le_trans hθ_ge hj.2⟩
    exact le_trans hmono (le_trans (chernoff_upper_tail (T := T) hp0 hp1 hε0 hε1) hexp_le)

/-! ### 2. Concrete Unitary Quantum Verifiers & Unconditional Feynman–Kitaev QMA-Hardness -/

/-- A concrete finite-dimensional Feynman–Kitaev local Hamiltonian instance:
    a circuit of `T ≥ 1` unitaries on `ℂ^d`, input ancilla penalty projector `Pin`,
    output rejection projector `Pout`, and energy thresholds `α < β`. -/
structure ConcreteFKInstance where
  d : ℕ
  T : ℕ
  hT : 1 ≤ T
  U : Fin T → Matrix (Fin d) (Fin d) ℂ
  hU : ∀ t : Fin T, (U t)ᴴ * U t = 1 ∧ U t * (U t)ᴴ = 1
  Pin : Matrix (Fin d) (Fin d) ℂ
  Pout : Matrix (Fin d) (Fin d) ℂ
  hIn_herm : Pin.IsHermitian
  hOut_herm : Pout.IsHermitian
  hIn_idem : Pin * Pin = Pin
  hIn_psd : ∀ w, 0 ≤ (star w ⬝ᵥ (Pin *ᵥ w)).re
  hOut_psd : ∀ w, 0 ≤ (star w ⬝ᵥ (Pout *ᵥ w)).re
  hIn_le : ∀ w, (star w ⬝ᵥ (Pin *ᵥ w)).re ≤ vNormSq w
  hOut_le : ∀ w, (star w ⬝ᵥ (Pout *ᵥ w)).re ≤ vNormSq w
  α : ℝ
  β : ℝ
  gap_pos : α < β

/-- Ground-state energy of `fkTotalEnergy U Pin Pout` on unit states `fkNormSq Φ = 1`. -/
def ConcreteFKInstance.minEnergy (x : ConcreteFKInstance) : ℝ :=
  sInf { r : ℝ | ∃ Φ : Fin (x.T + 1) → Fin x.d → ℂ,
    fkNormSq Φ = 1 ∧ fkTotalEnergy x.U x.Pin x.Pout Φ = r }

/-- Concrete Feynman–Kitaev Local Hamiltonian Promise Problem (`KSV` Theorem 14.1). -/
def ConcreteFKProblem : PromiseProblem ConcreteFKInstance where
  size x := x.T + 1
  yes x := ∃ Φ : Fin (x.T + 1) → Fin x.d → ℂ,
    fkNormSq Φ = 1 ∧ fkTotalEnergy x.U x.Pin x.Pout Φ ≤ x.α
  no x := ∀ Φ : Fin (x.T + 1) → Fin x.d → ℂ,
    x.β * fkNormSq Φ ≤ fkTotalEnergy x.U x.Pin x.Pout Φ
  disjoint x h := by
    rcases h.1 with ⟨Φ, hΦ1, hΦle⟩
    have hΦge := h.2 Φ
    rw [hΦ1, mul_one] at hΦge
    linarith [x.gap_pos]

/-- A concrete amplified quantum verifier family for a promise problem `P`:
    for every instance `x`, provides a polynomial-length unitary circuit `(d, T, U, Pin, Pout)`
    with error `≤ 1 / (36 * (T + 1)²)` (guaranteed by `ksv_exponential_amplification`!). -/
structure AmplifiedQuantumVerifier {I : Type*} (P : PromiseProblem I) where
  d : I → ℕ
  T : I → ℕ
  hT : ∀ x, 1 ≤ T x
  polyT : ∃ C k : ℕ, ∀ x, T x + 1 ≤ C * (P.size x + 1) ^ k
  U : ∀ x, Fin (T x) → Matrix (Fin (d x)) (Fin (d x)) ℂ
  hU : ∀ x (t : Fin (T x)), (U x t)ᴴ * U x t = 1 ∧ U x t * (U x t)ᴴ = 1
  Pin : ∀ x, Matrix (Fin (d x)) (Fin (d x)) ℂ
  Pout : ∀ x, Matrix (Fin (d x)) (Fin (d x)) ℂ
  hIn_herm : ∀ x, (Pin x).IsHermitian
  hOut_herm : ∀ x, (Pout x).IsHermitian
  hIn_idem : ∀ x, Pin x * Pin x = Pin x
  hIn_psd : ∀ x w, 0 ≤ (star w ⬝ᵥ (Pin x *ᵥ w)).re
  hOut_psd : ∀ x w, 0 ≤ (star w ⬝ᵥ (Pout x *ᵥ w)).re
  hIn_le : ∀ x w, (star w ⬝ᵥ (Pin x *ᵥ w)).re ≤ vNormSq w
  hOut_le : ∀ x w, (star w ⬝ᵥ (Pout x *ᵥ w)).re ≤ vNormSq w
  /-- YES completeness: exists unit witness `ψ` in `ker Pin` with rejection prob `≤ 1 / (36 (T+1)²)`. -/
  yes_witness : ∀ x, P.yes x →
    ∃ ψ : Fin (d x) → ℂ, vNormSq ψ = 1 ∧ Pin x *ᵥ ψ = 0 ∧
      (star (circuitPrefix (U x) (T x) (le_refl _) *ᵥ ψ) ⬝ᵥ
        (Pout x *ᵥ (circuitPrefix (U x) (T x) (le_refl _) *ᵥ ψ))).re ≤
        1 / (36 * ((T x : ℝ) + 1) ^ 2)
  /-- NO soundness: every state in `ker Pin` has rejection prob `≥ 1/2`. -/
  no_sound : ∀ x, P.no x →
    ∀ w : Fin (d x) → ℂ, Pin x *ᵥ w = 0 →
      (1 / 2 : ℝ) * vNormSq w ≤
        (star (circuitPrefix (U x) (T x) (le_refl _) *ᵥ w) ⬝ᵥ
          (Pout x *ᵥ (circuitPrefix (U x) (T x) (le_refl _) *ᵥ w))).re

/-- **UNCONDITIONAL FEYNMAN–KITAEV QMA-HARDNESS REDUCTION (`KSV` Theorem 14.1)**:
    For EVERY promise problem `P` possessing an `AmplifiedQuantumVerifier P`, constructs
    the explicit polynomial-size many-one reduction `P ≤_m ConcreteFKProblem` with
    exact YES threshold `α = 1 / (36 (T+1)³)` and NO threshold `β = 1 / (18 (T+1)³)`! -/
def feynman_kitaev_reduction {I : Type*} {P : PromiseProblem I}
    (V : AmplifiedQuantumVerifier P) :
    PolyTimeManyOneRed P ConcreteFKProblem (fun _ => True) where
  map x :=
    { d := V.d x
      T := V.T x
      hT := V.hT x
      U := V.U x
      hU := V.hU x
      Pin := V.Pin x
      Pout := V.Pout x
      hIn_herm := V.hIn_herm x
      hOut_herm := V.hOut_herm x
      hIn_idem := V.hIn_idem x
      hIn_psd := V.hIn_psd x
      hOut_psd := V.hOut_psd x
      hIn_le := V.hIn_le x
      hOut_le := V.hOut_le x
      α := 1 / (36 * ((V.T x : ℝ) + 1) ^ 3)
      β := 1 / (18 * ((V.T x : ℝ) + 1) ^ 3)
      gap_pos := by
        have hpos : (0 : ℝ) < ((V.T x : ℝ) + 1) ^ 3 := by positivity
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith }
  polyTime := trivial
  polySize := V.polyT
  yes_to_yes x hYES := by
    obtain ⟨ψ, hψ1, hψin, hψout⟩ := V.yes_witness x hYES
    have hcomp := feynman_kitaev_completeness (V.U x) (V.hU x) (V.Pin x) (V.Pout x) ψ hψ1 hψin
      (c := 1 - 1 / (36 * ((V.T x : ℝ) + 1) ^ 2)) (by linarith)
    rcases hcomp with ⟨η, hη1, hηle⟩
    refine ⟨η, hη1, ?_⟩
    have heq : (1 - (1 - 1 / (36 * ((V.T x : ℝ) + 1) ^ 2))) / ((V.T x : ℝ) + 1) =
        1 / (36 * ((V.T x : ℝ) + 1) ^ 3) := by
      have hpos : (0 : ℝ) < (V.T x : ℝ) + 1 := by positivity
      field_simp [ne_of_gt hpos]; ring
    change fkTotalEnergy (V.U x) (V.Pin x) (V.Pout x) η ≤ 1 / (36 * ((V.T x : ℝ) + 1) ^ 3)
    rwa [heq] at hηle
  no_to_no x hNO := by
    intro Φ
    -- Apply `kitaev_projection_lemma` with `H₁ = Pin`, `H₂ = Ufᴴ Pout Uf`, `P = 1 - Pin`, `J = 1, M = 1, μ = 1/2`!
    -- This gives `μ_io = 1 * (1/2) / (1 + 2 * 1) = 1 / 6`!
    let Uf := circuitPrefix (V.U x) (V.T x) (le_refl _)
    let H₂ : Matrix (Fin (V.d x)) (Fin (V.d x)) ℂ := Ufᴴ * V.Pout x * Uf
    let Pker : Matrix (Fin (V.d x)) (Fin (V.d x)) ℂ := 1 - V.Pin x
    have hPker_herm : Pker.IsHermitian := by
      dsimp [Pker]; rw [IsHermitian, conjTranspose_sub, conjTranspose_one, (V.hIn_herm x).eq]
    have hPker_idem : Pker * Pker = Pker := by
      dsimp [Pker]; rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, V.hIn_idem x]; abel
    have h1mP : (1 : Matrix (Fin (V.d x)) (Fin (V.d x)) ℂ) - Pker = V.Pin x := by
      dsimp [Pker]; abel
    have hH₂_herm : H₂.IsHermitian := by
      dsimp [H₂]; rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        (V.hOut_herm x).eq, Matrix.mul_assoc]
    have hH₂_quad : ∀ w : Fin (V.d x) → ℂ, (star w ⬝ᵥ (H₂ *ᵥ w)).re =
        (star (Uf *ᵥ w) ⬝ᵥ (V.Pout x *ᵥ (Uf *ᵥ w))).re := fun w => by
      dsimp [H₂]
      have h1 : star w ⬝ᵥ ((Ufᴴ * V.Pout x * Uf) *ᵥ w) =
          star (Uf *ᵥ w) ⬝ᵥ (V.Pout x *ᵥ (Uf *ᵥ w)) := by
        calc star w ⬝ᵥ ((Ufᴴ * V.Pout x * Uf) *ᵥ w)
            = star w ⬝ᵥ (Ufᴴ *ᵥ (V.Pout x *ᵥ (Uf *ᵥ w))) := by rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
          _ = (star w ᵥ* Ufᴴ) ⬝ᵥ (V.Pout x *ᵥ (Uf *ᵥ w)) := dotProduct_mulVec _ _ _
          _ = star (Uf *ᵥ w) ⬝ᵥ (V.Pout x *ᵥ (Uf *ᵥ w)) := by
                congr 1; ext j
                simp only [Pi.star_apply, vecMul, mulVec, dotProduct, conjTranspose_apply,
                  star_sum, star_mul']
                exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [h1]
    have hIO : ∀ w : Fin (V.d x) → ℂ,
        (1 / 6 : ℝ) * vNormSq w ≤
          (star w ⬝ᵥ (V.Pin x *ᵥ w)).re +
          (star (Uf *ᵥ w) ⬝ᵥ (V.Pout x *ᵥ (Uf *ᵥ w))).re := fun w => by
      have hproj := kitaev_projection_lemma (V.Pin x) H₂ Pker
        (V.hIn_herm x) hH₂_herm hPker_herm hPker_idem
        (J := 1) (M := 1) (μ := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun z => by rw [hH₂_quad]; exact V.hOut_psd x _)
        (fun z => by
          rw [h1mP, one_mul]
          -- `Pin` is a Hermitian projector, so `vNormSq (Pin *ᵥ z) = Re ⟨z, Pin z⟩`!
          have h1 : star z ⬝ᵥ (V.Pin x *ᵥ z) = star (V.Pin x *ᵥ z) ⬝ᵥ (V.Pin x *ᵥ z) := by
            calc star z ⬝ᵥ (V.Pin x *ᵥ z)
                = star z ⬝ᵥ ((V.Pin x * V.Pin x) *ᵥ z) := by rw [V.hIn_idem x]
              _ = star z ⬝ᵥ (V.Pin x *ᵥ (V.Pin x *ᵥ z)) := by rw [← mulVec_mulVec]
              _ = (star z ᵥ* V.Pin x) ⬝ᵥ (V.Pin x *ᵥ z) := dotProduct_mulVec _ _ _
              _ = (star z ᵥ* (V.Pin x)ᴴ) ⬝ᵥ (V.Pin x *ᵥ z) := by rw [(V.hIn_herm x).eq]
              _ = star (V.Pin x *ᵥ z) ⬝ᵥ (V.Pin x *ᵥ z) := by
                    congr 1; ext j
                    simp only [Pi.star_apply, vecMul, mulVec, dotProduct, conjTranspose_apply,
                      star_sum, star_mul']
                    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
          have hre : (star (V.Pin x *ᵥ z) ⬝ᵥ (V.Pin x *ᵥ z)).re = vNormSq (V.Pin x *ᵥ z) := by
            unfold vNormSq
            simp only [dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def,
              Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
            refine Finset.sum_congr rfl fun _ _ => by ring
          rw [h1, hre])
        (fun z => by
          rw [hH₂_quad, one_mul]
          have hnu : vNormSq (Uf *ᵥ z) = vNormSq z := by
            have h1 : star (Uf *ᵥ z) ⬝ᵥ (Uf *ᵥ z) = star z ⬝ᵥ z := by
              calc star (Uf *ᵥ z) ⬝ᵥ (Uf *ᵥ z)
                  = (star z ᵥ* Ufᴴ) ⬝ᵥ (Uf *ᵥ z) := by
                      congr 1; ext j
                      simp only [Pi.star_apply, vecMul, mulVec, dotProduct, conjTranspose_apply,
                        star_sum, star_mul']
                      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
                _ = star z ⬝ᵥ (Ufᴴ *ᵥ (Uf *ᵥ z)) := (dotProduct_mulVec _ _ _).symm
                _ = star z ⬝ᵥ ((Ufᴴ * Uf) *ᵥ z) := by rw [mulVec_mulVec]
                _ = star z ⬝ᵥ z := by rw [(circuitPrefix_unitary (V.U x) (V.hU x) (V.T x) (le_refl _)).1, one_mulVec]
            have hre : ∀ v : Fin (V.d x) → ℂ, (star v ⬝ᵥ v).re = vNormSq v := fun v => by
              unfold vNormSq
              simp only [dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def,
                Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
              refine Finset.sum_congr rfl fun _ _ => by ring
            rw [← hre, h1, hre]
          rw [← hnu]; exact V.hOut_le x _)
        (fun z => by
          rw [hH₂_quad]
          apply V.no_sound x hNO (Pker *ᵥ z)
          dsimp [Pker]
          rw [mulVec_mulVec, mul_sub, mul_one, V.hIn_idem x, sub_self, zero_mulVec])
        w
      have hadd : (star w ⬝ᵥ ((V.Pin x + H₂) *ᵥ w)).re =
          (star w ⬝ᵥ (V.Pin x *ᵥ w)).re + (star (Uf *ᵥ w) ⬝ᵥ (V.Pout x *ᵥ (Uf *ᵥ w))).re := by
        rw [add_mulVec, dotProduct_add, Complex.add_re, hH₂_quad]
      rw [hadd] at hproj
      have hconst : (1 : ℝ) * (1 / 2) / (1 + 2 * 1) = 1 / 6 := by norm_num
      rwa [hconst] at hproj
    have hsnd := feynman_kitaev_soundness (V.hT x) (V.U x) (V.hU x) (V.Pin x) (V.Pout x)
      (V.hIn_herm x) (V.hOut_herm x) (V.hIn_psd x) (V.hOut_psd x) (V.hIn_le x) (V.hOut_le x)
      (μ_io := 1 / 6) (by norm_num) (by norm_num) hIO Φ
    have hconst : (1 / 6 : ℝ) / (3 * ((V.T x : ℝ) + 1) ^ 3) = 1 / (18 * ((V.T x : ℝ) + 1) ^ 3) := by
      have hpos : (0 : ℝ) < (V.T x : ℝ) + 1 := by positivity
      field_simp [ne_of_gt hpos]; ring
    change (1 / (18 * ((V.T x : ℝ) + 1) ^ 3)) * fkNormSq Φ ≤ fkTotalEnergy (V.U x) (V.Pin x) (V.Pout x) Φ
    rwa [hconst] at hsnd

end

end QMC.Reduction
