import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Kitaev–Shen–Vyalyi (KSV) QMA Majority-Vote Amplification (2002)

Formalizes the elementary probability engine behind standard QMA amplification
(A. Yu. Kitaev, A. H. Shen, and M. N. Vyalyi, *Classical and Quantum Computation*,
AMS 2002):

1. **Exact Binomial Distribution Identities on `Finset.range (T + 1)`**:
   - `binomial_prob_sum`: `∑_{j=0}^T C(T, j) p^j (1 - p)^(T - j) = 1`
   - `binomial_mean`: `∑_{j=0}^T j * C(T, j) p^j (1 - p)^(T - j) = T * p`
   - `binomial_second_factorial`: `∑_{j=0}^T j(j - 1) C(T, j) p^j (1 - p)^(T - j) = T(T - 1) p²`
   - `binomial_variance`: `∑_{j=0}^T (j - T p)² C(T, j) p^j (1 - p)^(T - j) = T p (1 - p) ≤ T / 4`
2. **Chebyshev Tail Bounds for `Bin(T, p)`**:
   - `binomial_upper_tail_le`: for `p ∈ [0, 1]` and `t > T * p`,
     `Pr[Bin(T, p) ≥ t] ≤ T / (4 * (t - T p)²)`
   - `binomial_lower_tail_le`: for `p ∈ [0, 1]` and `t < T * p`,
     `Pr[Bin(T, p) < t] ≤ T / (4 * (T p - t)²)`
3. **KSV Majority-Vote Amplification Theorem (`ksv_majority_amplification`)**:
   For ANY completeness `c` and soundness `s` with `0 ≤ s < c ≤ 1`, gap `γ = c - s > 0`,
   and ANY target error `δ > 0`, taking `T ≥ ⌈1 / (δ * γ²)⌉₊` independent parallel runs
   with acceptance threshold `θ = T * (c + s) / 2` satisfies:
   - **Completeness (`p ≥ c`)**: `Pr[Bin(T, p) ≥ θ] ≥ 1 - δ`
   - **Soundness (`p ≤ s`)**: `Pr[Bin(T, p) ≥ θ] ≤ δ`
   In particular, for `δ = 1 / 3` (`T = ⌈3 / γ²⌉₊`, polynomial in `1 / γ`!),
   completeness `≥ 2 / 3` and soundness `≤ 1 / 3`!
-/

namespace QMC.Preconditions.KSV

open Finset BigOperators

noncomputable section

/-- Binomial probability mass `Pr[Bin(T, p) = j] = C(T, j) p^j (1 - p)^(T - j)`. -/
def binomPMF (T : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (Nat.choose T j : ℝ) * p ^ j * (1 - p) ^ (T - j)

lemma binomPMF_nonneg {T : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    0 ≤ binomPMF T p j := by
  unfold binomPMF
  have h1p : 0 ≤ 1 - p := by linarith
  positivity

private lemma choose_mul_succ_eq (m j : ℕ) :
    Nat.choose (m + 1) (j + 1) * (j + 1) = (m + 1) * Nat.choose m j := by
  induction m generalizing j with
  | zero =>
      cases j with
      | zero => simp
      | succ j => simp [Nat.choose_eq_zero_of_lt]
  | succ m ih =>
      cases j with
      | zero => simp
      | succ j =>
          have h1 := ih (j + 1)
          have h2 := ih j
          rw [Nat.choose_succ_succ (m + 1) (j + 1), add_mul]
          have hsplit : Nat.choose (m + 1) (j + 1) * (j + 2) =
              Nat.choose (m + 1) (j + 1) * (j + 1) + Nat.choose (m + 1) (j + 1) := by ring
          rw [hsplit, h1, h2, Nat.choose_succ_succ m j]
          ring

/-- Total probability equals `1`: `∑_{j=0}^T Pr[Bin(T, p) = j] = 1`. -/
theorem binomial_prob_sum (T : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (T + 1), binomPMF T p j = 1 := by
  unfold binomPMF
  have h := add_pow p (1 - p) T
  have hsum : p + (1 - p) = 1 := by ring
  rw [hsum, one_pow] at h
  calc ∑ j ∈ Finset.range (T + 1), (Nat.choose T j : ℝ) * p ^ j * (1 - p) ^ (T - j)
      = ∑ m ∈ Finset.range (T + 1), p ^ m * (1 - p) ^ (T - m) * (Nat.choose T m : ℝ) :=
          Finset.sum_congr rfl fun j _ => by ring
    _ = 1 := h.symm

/-- Exact binomial mean: `E[Bin(T, p)] = T * p`. -/
theorem binomial_mean (T : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (T + 1), (j : ℝ) * binomPMF T p j = (T : ℝ) * p := by
  cases T with
  | zero => simp [binomPMF]
  | succ m =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          ((j + 1 : ℕ) : ℝ) * binomPMF (m + 1) p (j + 1) =
          ((m + 1 : ℕ) : ℝ) * p * binomPMF m p j := by
        intro j _
        unfold binomPMF
        have hch : (Nat.choose (m + 1) (j + 1) * (j + 1) : ℕ) = (m + 1) * Nat.choose m j :=
          choose_mul_succ_eq m j
        have hchR : (Nat.choose (m + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ) := by exact_mod_cast hch
        have hsub : m + 1 - (j + 1) = m - j := by omega
        rw [hsub, pow_succ]
        linear_combination (p ^ j * (1 - p) ^ (m - j) * p) * hchR
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binomial_prob_sum m p, mul_one]

/-- Exact second factorial moment: `E[X (X - 1)] = T (T - 1) p²`. -/
theorem binomial_second_factorial (T : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (T + 1), (j : ℝ) * ((j : ℝ) - 1) * binomPMF T p j =
      (T : ℝ) * ((T : ℝ) - 1) * p ^ 2 := by
  cases T with
  | zero => simp [binomPMF]
  | succ m =>
      cases m with
      | zero => simp [Finset.sum_range_succ, binomPMF]
      | succ k =>
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          have h0 : ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) * binomPMF (k + 2) p 0 = 0 := by norm_num
          have h1z : ((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) * binomPMF (k + 2) p (0 + 1) = 0 := by norm_num
          rw [h0, h1z, add_zero, add_zero]
          have hterm : ∀ j ∈ Finset.range (k + 1),
              ((j + 1 + 1 : ℕ) : ℝ) * (((j + 1 + 1 : ℕ) : ℝ) - 1) * binomPMF (k + 2) p (j + 1 + 1) =
              ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * p ^ 2 * binomPMF k p j := by
            intro j _
            unfold binomPMF
            have h1 : (Nat.choose (k + 2) (j + 2) * (j + 2) : ℕ) = (k + 2) * Nat.choose (k + 1) (j + 1) :=
              choose_mul_succ_eq (k + 1) (j + 1)
            have h2 : (Nat.choose (k + 1) (j + 1) * (j + 1) : ℕ) = (k + 1) * Nat.choose k j :=
              choose_mul_succ_eq k j
            have h12 : (Nat.choose (k + 2) (j + 2) * ((j + 2) * (j + 1)) : ℕ) =
                (k + 2) * (k + 1) * Nat.choose k j := by
              calc Nat.choose (k + 2) (j + 2) * ((j + 2) * (j + 1))
                  = (Nat.choose (k + 2) (j + 2) * (j + 2)) * (j + 1) := by ring
                _ = (k + 2) * (Nat.choose (k + 1) (j + 1) * (j + 1)) := by rw [h1]; ring
                _ = (k + 2) * (k + 1) * Nat.choose k j := by rw [h2]; ring
            have h12R : (Nat.choose (k + 2) (j + 2) : ℝ) * (((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) =
                ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (Nat.choose k j : ℝ) := by
              exact_mod_cast h12
            have hsub : k + 2 - (j + 2) = k - j := by omega
            have hpow : p ^ (j + 2) = p ^ j * p ^ 2 := by ring
            have hj1 : ((j + 2 : ℕ) : ℝ) - 1 = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
            have hk1 : ((k + 2 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
            rw [hsub, hpow, hj1, hk1]
            linear_combination (p ^ j * p ^ 2 * (1 - p) ^ (k - j)) * h12R
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binomial_prob_sum k p, mul_one]

/-- Exact binomial variance: `Var(Bin(T, p)) = T p (1 - p)`. -/
theorem binomial_variance (T : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (T + 1), ((j : ℝ) - (T : ℝ) * p) ^ 2 * binomPMF T p j =
      (T : ℝ) * p * (1 - p) := by
  have hexp : ∀ j : ℕ,
      ((j : ℝ) - (T : ℝ) * p) ^ 2 * binomPMF T p j =
      (j : ℝ) * ((j : ℝ) - 1) * binomPMF T p j +
      (1 - 2 * (T : ℝ) * p) * ((j : ℝ) * binomPMF T p j) +
      ((T : ℝ) * p) ^ 2 * binomPMF T p j := fun j => by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
    binomial_second_factorial, binomial_mean, binomial_prob_sum]
  ring

/-- Probability that `Bin(T, p) ≥ θ` (threshold acceptance probability of majority-vote verifier). -/
def binomTailGe (T : ℕ) (p θ : ℝ) : ℝ :=
  ∑ j ∈ (Finset.range (T + 1)).filter (fun (j : ℕ) => θ ≤ (j : ℝ)), binomPMF T p j

/-- Chebyshev upper tail bound: for `p ∈ [0, 1]` and `T * p < θ`,
    `Pr[Bin(T, p) ≥ θ] ≤ T / (4 * (θ - T p)²)`. -/
theorem binomial_upper_tail_le {T : ℕ} {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hθ : (T : ℝ) * p < θ) :
    binomTailGe T p θ ≤ (T : ℝ) / (4 * (θ - (T : ℝ) * p) ^ 2) := by
  have hdiff : 0 < θ - (T : ℝ) * p := sub_pos.mpr hθ
  have hsq_pos : 0 < (θ - (T : ℝ) * p) ^ 2 := pow_pos hdiff 2
  have hmarkov : (θ - (T : ℝ) * p) ^ 2 * binomTailGe T p θ ≤ (T : ℝ) * p * (1 - p) := by
    rw [← binomial_variance T p]
    unfold binomTailGe
    rw [Finset.mul_sum]
    calc ∑ j ∈ (Finset.range (T + 1)).filter (fun (j : ℕ) => θ ≤ (j : ℝ)),
            (θ - (T : ℝ) * p) ^ 2 * binomPMF T p j
        ≤ ∑ j ∈ (Finset.range (T + 1)).filter (fun (j : ℕ) => θ ≤ (j : ℝ)),
            ((j : ℝ) - (T : ℝ) * p) ^ 2 * binomPMF T p j := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hge : θ ≤ (j : ℝ) := (Finset.mem_filter.mp hj).2
          have hsq : (θ - (T : ℝ) * p) ^ 2 ≤ ((j : ℝ) - (T : ℝ) * p) ^ 2 :=
            pow_le_pow_left₀ hdiff.le (by linarith) 2
          exact mul_le_mul_of_nonneg_right hsq (binomPMF_nonneg hp0 hp1 j)
      _ ≤ ∑ j ∈ Finset.range (T + 1), ((j : ℝ) - (T : ℝ) * p) ^ 2 * binomPMF T p j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun j _ _ => mul_nonneg (sq_nonneg _) (binomPMF_nonneg hp0 hp1 j))
  have hp1p : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hvar : (T : ℝ) * p * (1 - p) ≤ (T : ℝ) / 4 := by
    have hT : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- Chebyshev lower tail bound: for `p ∈ [0, 1]` and `θ < T * p`,
    `1 - Pr[Bin(T, p) ≥ θ] ≤ T / (4 * (T p - θ)²)`. -/
theorem binomial_lower_tail_le {T : ℕ} {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hθ : θ < (T : ℝ) * p) :
    1 - binomTailGe T p θ ≤ (T : ℝ) / (4 * ((T : ℝ) * p - θ) ^ 2) := by
  have hdiff : 0 < (T : ℝ) * p - θ := sub_pos.mpr hθ
  have hcomp : 1 - binomTailGe T p θ =
      ∑ j ∈ (Finset.range (T + 1)).filter (fun (j : ℕ) => ¬(θ ≤ (j : ℝ))), binomPMF T p j := by
    unfold binomTailGe
    have hadd := Finset.sum_filter_add_sum_filter_not (Finset.range (T + 1)) (fun (j : ℕ) => θ ≤ (j : ℝ)) (binomPMF T p)
    rw [binomial_prob_sum T p] at hadd
    linarith
  rw [hcomp]
  have hmarkov : ((T : ℝ) * p - θ) ^ 2 *
      (∑ j ∈ (Finset.range (T + 1)).filter (fun (j : ℕ) => ¬(θ ≤ (j : ℝ))), binomPMF T p j) ≤
      (T : ℝ) * p * (1 - p) := by
    rw [← binomial_variance T p, Finset.mul_sum]
    calc ∑ j ∈ (Finset.range (T + 1)).filter (fun (j : ℕ) => ¬(θ ≤ (j : ℝ))),
            ((T : ℝ) * p - θ) ^ 2 * binomPMF T p j
        ≤ ∑ j ∈ (Finset.range (T + 1)).filter (fun (j : ℕ) => ¬(θ ≤ (j : ℝ))),
            ((j : ℝ) - (T : ℝ) * p) ^ 2 * binomPMF T p j := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hlt : (j : ℝ) < θ := lt_of_not_ge (Finset.mem_filter.mp hj).2
          have hsq : ((T : ℝ) * p - θ) ^ 2 ≤ ((j : ℝ) - (T : ℝ) * p) ^ 2 := by
            rw [show ((j : ℝ) - (T : ℝ) * p) ^ 2 = ((T : ℝ) * p - (j : ℝ)) ^ 2 by ring]
            exact pow_le_pow_left₀ hdiff.le (by linarith) 2
          exact mul_le_mul_of_nonneg_right hsq (binomPMF_nonneg hp0 hp1 j)
      _ ≤ ∑ j ∈ Finset.range (T + 1), ((j : ℝ) - (T : ℝ) * p) ^ 2 * binomPMF T p j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun j _ _ => mul_nonneg (sq_nonneg _) (binomPMF_nonneg hp0 hp1 j))
  have hp1p : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hvar : (T : ℝ) * p * (1 - p) ≤ (T : ℝ) / 4 := by
    have hT : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- **KSV QMA Majority-Vote Amplification Theorem (`KSV`)**:
    Given completeness `c` and soundness `s` (`0 ≤ s < c ≤ 1`, gap `γ = c - s > 0`) and
    target error `δ > 0`, for EVERY number of parallel repetitions `T : ℕ` with
    `1 / (δ * γ²) ≤ T` (so `T = ⌈1 / (δ * γ²)⌉₊ = O(1 / γ²)` is polynomial in `1 / γ`!),
    the majority-vote verifier with threshold `θ = T * (c + s) / 2` satisfies:
    - For every YES witness (`c ≤ p ≤ 1`): `1 - δ ≤ Pr[Bin(T, p) ≥ θ]`
    - For every NO witness (`0 ≤ p ≤ s`): `Pr[Bin(T, p) ≥ θ] ≤ δ`.
    In particular, setting `δ = 1 / 3` amplifies ANY inverse-polynomial gap `γ ≥ 1 / poly(n)`
    to standard QMA `(2/3, 1/3)` using `T = ⌈3 / γ²⌉₊ = poly(n)` repetitions! -/
theorem ksv_majority_amplification {c s δ : ℝ} {T : ℕ}
    (hs0 : 0 ≤ s) (hsc : s < c) (hc1 : c ≤ 1) (hδ : 0 < δ)
    (hT : 1 / (δ * (c - s) ^ 2) ≤ (T : ℝ)) :
    let θ := (T : ℝ) * (c + s) / 2
    (∀ p, c ≤ p → p ≤ 1 → 1 - δ ≤ binomTailGe T p θ) ∧
    (∀ p, 0 ≤ p → p ≤ s → binomTailGe T p θ ≤ δ) := by
  have hγ : 0 < c - s := sub_pos.mpr hsc
  have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT
  have hT_bound : 1 ≤ δ * (T : ℝ) * (c - s) ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hT
    linarith
  dsimp only
  constructor
  · intro p hcp hp1
    have hp0 : 0 ≤ p := by linarith
    have hθ : (T : ℝ) * (c + s) / 2 < (T : ℝ) * p := by nlinarith
    have hlow := binomial_lower_tail_le hp0 hp1 hθ
    have hgap : (T : ℝ) * (c - s) / 2 ≤ (T : ℝ) * p - (T : ℝ) * (c + s) / 2 := by nlinarith
    have hsq : ((T : ℝ) * (c - s) / 2) ^ 2 ≤ ((T : ℝ) * p - (T : ℝ) * (c + s) / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgap 2
    have hle : (T : ℝ) / (4 * ((T : ℝ) * p - (T : ℝ) * (c + s) / 2) ^ 2) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 4 * ((T : ℝ) * (c - s) / 2) ^ 2 = (T : ℝ) ^ 2 * (c - s) ^ 2 := by ring
      have h2 : (T : ℝ) ≤ δ * ((T : ℝ) ^ 2 * (c - s) ^ 2) := by nlinarith
      nlinarith
    linarith
  · intro p hp0 hps
    have hp1 : p ≤ 1 := by linarith
    have hθ : (T : ℝ) * p < (T : ℝ) * (c + s) / 2 := by nlinarith
    have hup := binomial_upper_tail_le hp0 hp1 hθ
    have hgap : (T : ℝ) * (c - s) / 2 ≤ (T : ℝ) * (c + s) / 2 - (T : ℝ) * p := by nlinarith
    have hsq : ((T : ℝ) * (c - s) / 2) ^ 2 ≤ ((T : ℝ) * (c + s) / 2 - (T : ℝ) * p) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgap 2
    have hle : (T : ℝ) / (4 * ((T : ℝ) * (c + s) / 2 - (T : ℝ) * p) ^ 2) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 4 * ((T : ℝ) * (c - s) / 2) ^ 2 = (T : ℝ) ^ 2 * (c - s) ^ 2 := by ring
      have h2 : (T : ℝ) ≤ δ * ((T : ℝ) ^ 2 * (c - s) ^ 2) := by nlinarith
      nlinarith
    linarith

end
end QMC.Preconditions.KSV
