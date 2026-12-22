import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Topology.Order.Basic

/-!
# Transmission, Substitution 2 (`prop:exchange-lower`), and the Section 6 → Section 8 Bridge

Implements **Substitution 2** from `FORMALIZE.txt`:
- Keeps the 26-page correlation bound `u_k ≥ c β_k^4` and absolute exponential floor `u_k ≥ c_0 16^{-k}`.
- Formalizes the positive Duhamel functional `D(X) = ⟨|v|, X|v|⟩ - ⟨v, Xv⟩` from
  the exchange-bridge bound, its nonnegativity, monotonicity under entrywise comparison,
  and the derivation of `J_k ≥ c' u_k / (k + 1)` (`prop:exchange-lower`).
- Explicitly states and proves the **Section 6 → Section 8 Bridge Theorem**:
  for any fixed `ε > 0`, exponential decay `β_k ≤ C e^{-α k}` (`α > 0`) implies
  `(k + 1) β_k^ε → 0` as `k → ∞`, and hence eventually `β_k^{4 + ε} ≤ J_k`
  (matching `eq:exchange-amplitude-window` in Section 8).
-/

namespace QMC.Transmission

open Filter Topology Matrix

noncomputable section

/-! ### 1. Positive Duhamel functional `D(X)` and monotonicity (Substitution 2) -/

/-- The positive Duhamel functional `D(X) = ⟨|v|, X|v|⟩ - ⟨v, Xv⟩` from
    the exchange-bridge bound (`prop:exchange-lower`). -/
def duhamelFunc {ι : Type*} [Fintype ι] (v : ι → ℝ) (X : Matrix ι ι ℝ) : ℝ :=
  (fun i => |v i|) ⬝ᵥ (X *ᵥ (fun i => |v i|)) - v ⬝ᵥ (X *ᵥ v)

/-- Entrywise expansion `D(X) = ∑_{a,b} X_{ab} (|v_a v_b| - v_a v_b)`. -/
theorem duhamelFunc_eq_sum {ι : Type*} [Fintype ι] (v : ι → ℝ) (X : Matrix ι ι ℝ) :
    duhamelFunc v X = ∑ a : ι, ∑ b : ι, X a b * (|v a * v b| - v a * v b) := by
  unfold duhamelFunc
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [abs_mul]
  ring

/-- Nonnegativity of `D(X)` for every entrywise nonnegative matrix `X`. -/
theorem duhamelFunc_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) (X : Matrix ι ι ℝ)
    (hX : ∀ a b, 0 ≤ X a b) :
    0 ≤ duhamelFunc v X := by
  rw [duhamelFunc_eq_sum]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  exact mul_nonneg (hX a b) (sub_nonneg.mpr (le_abs_self _))

/-- Monotonicity of `D` under entrywise comparison `X ≤ Y`. -/
theorem duhamelFunc_mono {ι : Type*} [Fintype ι] (v : ι → ℝ) (X Y : Matrix ι ι ℝ)
    (hXY : ∀ a b, X a b ≤ Y a b) :
    duhamelFunc v X ≤ duhamelFunc v Y := by
  rw [duhamelFunc_eq_sum, duhamelFunc_eq_sum]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  exact mul_le_mul_of_nonneg_right (hXY a b) (sub_nonneg.mpr (le_abs_self _))

/-- Linearity of `D(X)` in `X`. -/
lemma duhamelFunc_add {ι : Type*} [Fintype ι] (v : ι → ℝ) (X Y : Matrix ι ι ℝ) :
    duhamelFunc v (X + Y) = duhamelFunc v X + duhamelFunc v Y := by
  simp only [duhamelFunc_eq_sum, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma duhamelFunc_smul {ι : Type*} [Fintype ι] (v : ι → ℝ) (c : ℝ) (X : Matrix ι ι ℝ) :
    duhamelFunc v (c • X) = c * duhamelFunc v X := by
  simp only [duhamelFunc_eq_sum, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Perturbation bound: if `|u ⬝ᵥ ((X - Y) *ᵥ u)| ≤ M * (u ⬝ᵥ u)` for all `u`, then
    `|D(X) - D(Y)| ≤ 2 M ‖v‖²`. -/
theorem duhamelFunc_perturbation {ι : Type*} [Fintype ι] (v : ι → ℝ) (X Y : Matrix ι ι ℝ)
    {M : ℝ} (hM : ∀ u : ι → ℝ, |u ⬝ᵥ ((X - Y) *ᵥ u)| ≤ M * (u ⬝ᵥ u)) :
    |duhamelFunc v X - duhamelFunc v Y| ≤ 2 * M * (v ⬝ᵥ v) := by
  have hnorm_abs : (fun i => |v i|) ⬝ᵥ (fun i => |v i|) = v ⬝ᵥ v := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sq, sq_abs, sq]
  have hdiff : duhamelFunc v X - duhamelFunc v Y =
      (fun i => |v i|) ⬝ᵥ ((X - Y) *ᵥ (fun i => |v i|)) - v ⬝ᵥ ((X - Y) *ᵥ v) := by
    simp only [duhamelFunc, sub_mulVec, dotProduct_sub]; ring
  rw [hdiff]
  have h1 := hM (fun i => |v i|)
  rw [hnorm_abs] at h1
  have h2 := hM v
  calc |(fun i => |v i|) ⬝ᵥ ((X - Y) *ᵥ (fun i => |v i|)) - v ⬝ᵥ ((X - Y) *ᵥ v)|
      ≤ |(fun i => |v i|) ⬝ᵥ ((X - Y) *ᵥ (fun i => |v i|))| + |v ⬝ᵥ ((X - Y) *ᵥ v)| :=
        abs_sub _ _
    _ ≤ M * (v ⬝ᵥ v) + M * (v ⬝ᵥ v) := add_le_add h1 h2
    _ = 2 * M * (v ⬝ᵥ v) := by ring

/-- **Equation `eq:absolute-value-gain`**: if `PFP` is entrywise nonnegative and
    `⟨v, PFP v⟩ = -2 γ² u_k ‖Pv‖²` with `‖Pv‖² ≥ 1/2`, then `D(PFP) ≥ γ² u_k`. -/
theorem duhamel_absolute_value_gain {ι : Type*} [Fintype ι] (v : ι → ℝ) (PFP : Matrix ι ι ℝ)
    {γ u_k pv2 : ℝ} (hu : 0 ≤ u_k) (hpv : (1 / 2 : ℝ) ≤ pv2)
    (hPFP_nonneg : ∀ a b, 0 ≤ PFP a b)
    (hquad : v ⬝ᵥ (PFP *ᵥ v) = -2 * γ ^ 2 * u_k * pv2) :
    γ ^ 2 * u_k ≤ duhamelFunc v PFP := by
  have hw_nonneg : 0 ≤ (fun i => |v i|) ⬝ᵥ (PFP *ᵥ (fun i => |v i|)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (abs_nonneg _) (mul_nonneg (hPFP_nonneg a b) (abs_nonneg _))
  unfold duhamelFunc
  rw [hquad]
  have hγ2u : 0 ≤ γ ^ 2 * u_k := mul_nonneg (sq_nonneg γ) hu
  nlinarith

/-- **Substitution 2 (`prop:exchange-lower`) algebraic core**:
    Given the Duhamel box estimate `D(e^{-TH}) ≥ c_box * u_k` (with `T = C_T (k + 1)`),
    `e^{T E} ≥ 1/2`, and `1 - e^{-T (4 J_k)} ≥ e^{T E} D(e^{-TH})`, deduce the exact
    unit-strength exchange lower bound `J_k ≥ (c_box / (8 C_T)) * u_k / (k + 1)`. -/
theorem prop_exchange_lower_from_duhamel {k : ℕ} {J_k u_k E T C_T c_box D_TH : ℝ}
    (hCT : 0 < C_T) (hT_le : T ≤ C_T * (k + 1 : ℝ)) (hT_pos : 0 < T)
    (hcbox : 0 < c_box) (hu : 0 ≤ u_k)
    (hD : c_box * u_k ≤ D_TH)
    (heE : (1 / 2 : ℝ) ≤ Real.exp (T * E))
    (hM : Real.exp (T * E) * D_TH ≤ 1 - Real.exp (-(T * (4 * J_k)))) :
    (c_box / (8 * C_T)) * u_k / (k + 1 : ℝ) ≤ J_k := by
  have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  -- Use `1 - e^{-x} ≤ x` (since `1 - x ≤ e^{-x}` by `Real.add_one_le_exp`)
  have hexp_bound : 1 - Real.exp (-(T * (4 * J_k))) ≤ T * (4 * J_k) := by
    have h := Real.add_one_le_exp (-(T * (4 * J_k)))
    linarith
  have h1 : (c_box / 2) * u_k ≤ T * (4 * J_k) := by
    have hD_nonneg : 0 ≤ D_TH := le_trans (mul_nonneg hcbox.le hu) hD
    calc (c_box / 2) * u_k = (1 / 2 : ℝ) * (c_box * u_k) := by ring
      _ ≤ (1 / 2 : ℝ) * D_TH := mul_le_mul_of_nonneg_left hD (by norm_num)
      _ ≤ Real.exp (T * E) * D_TH := mul_le_mul_of_nonneg_right heE hD_nonneg
      _ ≤ 1 - Real.exp (-(T * (4 * J_k))) := hM
      _ ≤ T * (4 * J_k) := hexp_bound
  have hJ_nonneg : 0 ≤ J_k := by
    have : 0 ≤ T * (4 * J_k) := le_trans (mul_nonneg (by positivity) hu) h1
    nlinarith
  have h2 : (c_box / 2) * u_k ≤ (C_T * (k + 1 : ℝ)) * (4 * J_k) :=
    le_trans h1 (mul_le_mul_of_nonneg_right hT_le (by linarith))
  have hdenom : (0 : ℝ) < 8 * C_T * (k + 1 : ℝ) := by positivity
  rw [div_le_iff₀ hk1]
  have hgoal : (c_box / (8 * C_T)) * u_k = ((c_box / 2) * u_k) / (4 * C_T) := by field_simp; ring
  rw [hgoal, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * C_T)]
  linarith

/-- Evaluating the Duhamel box integral factor:
    for `t = C_t (k + 1)`, `Λ ≤ C_Λ (k + 1)`, the box `[t, 2t] × [0, 1/(k+1)]` gives
    `t * (1/(k+1)) * exp(-Λ/(k+1)) * ((1/2) γ² u_k) ≥ (C_t * exp(-C_Λ) * γ² / 2) * u_k`. -/
theorem duhamel_box_constant {k : ℕ} {t Λ C_t C_Λ γ u_k : ℝ}
    (ht : t = C_t * (k + 1 : ℝ)) (hCt : 0 < C_t)
    (hΛ : Λ ≤ C_Λ * (k + 1 : ℝ)) (hu : 0 ≤ u_k) :
    (C_t * Real.exp (-C_Λ) * γ ^ 2 / 2) * u_k ≤
      t * ((k + 1 : ℝ)⁻¹) * Real.exp (-(Λ / (k + 1 : ℝ))) * ((1 / 2 : ℝ) * γ ^ 2 * u_k) := by
  have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have ht_cancel : t * ((k + 1 : ℝ)⁻¹) = C_t := by
    rw [ht, mul_assoc, mul_inv_cancel₀ hk1.ne', mul_one]
  have hΛ_div : -C_Λ ≤ -(Λ / (k + 1 : ℝ)) := by
    rw [neg_le_neg_iff, div_le_iff₀ hk1]
    exact hΛ
  have hexp : Real.exp (-C_Λ) ≤ Real.exp (-(Λ / (k + 1 : ℝ))) := Real.exp_le_exp.mpr hΛ_div
  rw [ht_cancel]
  have hcoeff : 0 ≤ (1 / 2 : ℝ) * γ ^ 2 * u_k := by positivity
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp hcoeff) hCt.le
  linarith

/-! ### 2. Flat-mass inequality and absolute exponential floor (`lem:flat-mass`) -/

/-- **Lemma `lem:flat-mass` algebraic core**:
    From `4 β² ≤ 4^7 d a²`, `4 m = d a`, `0 ≤ a`, `0 < d ≤ 4`, `0 < δ`,
    `δ v2 ≤ (d + δ) a²`, `v2 ≥ (1/4)^(k-1)`, `m ≤ β`:
    1. `m ≥ (√d / (2 · 2^7)) β` (`eq:flat-mass`);
    2. `β² ≥ (d² δ / (16 (d + δ))) · 4^{-(k-1)}` (giving the absolute exponential floor `β_k ≥ c 2^{-k}`). -/
theorem lem_flat_mass_algebraic {k : ℕ} {β d δ a m v2 : ℝ}
    (hβ : 0 ≤ β) (hd : 0 < d) (hδ : 0 < δ) (ha : 0 ≤ a)
    (h1 : 4 * β ^ 2 ≤ (4 : ℝ) ^ 7 * d * a ^ 2)
    (h2 : 4 * m = d * a)
    (h3 : m ≤ β)
    (h4 : δ * v2 ≤ (d + δ) * a ^ 2)
    (h5 : ((4 : ℝ)⁻¹) ^ (k - 1) ≤ v2) :
    (Real.sqrt d / (2 * 2 ^ 7)) * β ≤ m ∧
    (d ^ 2 * δ / (16 * (d + δ))) * ((4 : ℝ)⁻¹) ^ (k - 1) ≤ β ^ 2 := by
  constructor
  · -- From `4 β² ≤ 4^7 d a²`, take square roots: `2 β ≤ 2^7 √d a`, so `d a / 4 ≥ (√d / (2 · 2^7)) β`
    have hsq : (2 * β) ^ 2 ≤ (2 ^ 7 * Real.sqrt d * a) ^ 2 := by
      have hsd : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
      calc (2 * β) ^ 2 = 4 * β ^ 2 := by ring
        _ ≤ (4 : ℝ) ^ 7 * d * a ^ 2 := h1
        _ = (2 ^ 7 * Real.sqrt d * a) ^ 2 := by
              rw [mul_pow, mul_pow, hsd]; norm_num
    have hlin : 2 * β ≤ 2 ^ 7 * Real.sqrt d * a := by
      nlinarith [sq_nonneg (2 ^ 7 * Real.sqrt d * a - 2 * β),
                 mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ 7 * Real.sqrt d) ha]
    have hda : d * a = Real.sqrt d * (Real.sqrt d * a) := by
      rw [← mul_assoc, Real.mul_self_sqrt hd.le]
    have hm_eq : m = d * a / 4 := by linarith
    rw [hm_eq, hda]
    have hsd_nn : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
    have hmul : Real.sqrt d * (2 * β) ≤ Real.sqrt d * (2 ^ 7 * Real.sqrt d * a) :=
      mul_le_mul_of_nonneg_left hlin hsd_nn
    have h27 : (2 * (2 : ℝ) ^ 7) = 256 := by norm_num
    rw [h27]
    linarith
  · -- From `d a = 4 m ≤ 4 β`, we get `a² ≤ 16 β² / d²`, hence `δ v2 ≤ (d+δ) · 16 β² / d²`
    have hda_le : d * a ≤ 4 * β := by linarith
    have hda_sq : (d * a) ^ 2 ≤ (4 * β) ^ 2 := by
      nlinarith [mul_nonneg hd.le ha]
    have hdd : 0 < d + δ := by linarith
    have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
    have hv_chain : δ * ((4 : ℝ)⁻¹) ^ (k - 1) ≤ (d + δ) * a ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left h5 hδ.le) h4
    have hmul_d2 : d ^ 2 * (δ * ((4 : ℝ)⁻¹) ^ (k - 1)) ≤ (d + δ) * (d * a) ^ 2 := by
      have : (d + δ) * (d * a) ^ 2 = d ^ 2 * ((d + δ) * a ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hv_chain hd2.le
    have hmul_16 : d ^ 2 * (δ * ((4 : ℝ)⁻¹) ^ (k - 1)) ≤ (d + δ) * (16 * β ^ 2) := by
      have h16 : (4 * β) ^ 2 = 16 * β ^ 2 := by ring
      rw [← h16]
      exact le_trans hmul_d2 (mul_le_mul_of_nonneg_left hda_sq hdd.le)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (d + δ))]
    linarith

/-! ### 3. The Substitution 2 → Section 8 Bridge Theorem -/

/-- Helper: for any `α > 0`, `((k + 1 : ℝ) * exp(-α * k)) → 0` as `k → ∞`. -/
lemma tendsto_succ_mul_exp_neg {α : ℝ} (hα : 0 < α) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * Real.exp (-α * (k : ℝ))) atTop (nhds 0) := by
  -- Use `exp(α k) ≥ 1 + α k + (α k)² / 2 ≥ (α k)² / 2`!
  -- Actually `x^2 / 2 ≤ exp x` for `x ≥ 0` follows from `Real.sum_le_exp_of_nonneg`!
  -- Even simpler: `Metric.tendsto_atTop` with explicit `N`!
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- For `k ≥ 1`, `exp(α k) ≥ (α k)² / 2`, so `(k + 1) exp(-α k) ≤ (2 k) / ((α k)² / 2) = 4 / (α² k)`!
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / (α ^ 2 * ε))
  refine ⟨max N 1, fun k hk => ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right N 1) hk
  have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have harg_nn : 0 ≤ α * (k : ℝ) := mul_nonneg hα.le hk_pos.le
  -- `Real.sum_le_exp_of_nonneg`: `1 + x + x^2 / 2 ≤ exp x` for `0 ≤ x`
  have hexp_lb : (α * (k : ℝ)) ^ 2 / 2 ≤ Real.exp (α * (k : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg harg_nn 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at hsum
    linarith
  have hval_nn : 0 ≤ ((k : ℝ) + 1) * Real.exp (-α * (k : ℝ)) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hval_nn]
  have hneg : Real.exp (-α * (k : ℝ)) = (Real.exp (α * (k : ℝ)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hneg]
  have hinv : (Real.exp (α * (k : ℝ)))⁻¹ ≤ ((α * (k : ℝ)) ^ 2 / 2)⁻¹ :=
    inv_anti₀ (by positivity) hexp_lb
  have hk2 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
  have hbound : ((k : ℝ) + 1) * (Real.exp (α * (k : ℝ)))⁻¹ ≤ 4 / (α ^ 2 * (k : ℝ)) := by
    calc ((k : ℝ) + 1) * (Real.exp (α * (k : ℝ)))⁻¹
        ≤ (2 * (k : ℝ)) * ((α * (k : ℝ)) ^ 2 / 2)⁻¹ :=
          mul_le_mul hk2 hinv (by positivity) (by positivity)
      _ = 4 / (α ^ 2 * (k : ℝ)) := by field_simp [hα.ne', hk_pos.ne']; ring
  have hlt : 4 / (α ^ 2 * (k : ℝ)) < ε := by
    rw [div_lt_iff₀ (by positivity : 0 < α ^ 2 * (k : ℝ))]
    have hN' : 4 / (α ^ 2 * ε) < (k : ℝ) := lt_of_lt_of_le hN hkN
    rw [div_lt_iff₀ (by positivity : 0 < α ^ 2 * ε)] at hN'
    linarith
  exact lt_of_le_of_lt hbound hlt

/-- **Bridge Lemma 1**: For any fixed `ε > 0`, exponential decay `0 < β_k ≤ C_β e^{-α k}` (`α > 0`)
    implies `(k + 1) β_k^ε → 0` as `k → ∞`. -/
theorem tendsto_succ_mul_beta_rpow {β : ℕ → ℝ} {C_β α ε : ℝ} {K₁ : ℕ}
    (hC : 0 < C_β) (hα : 0 < α) (hε : 0 < ε)
    (hβ_pos : ∀ k ≥ K₁, 0 < β k)
    (hβ_exp : ∀ k ≥ K₁, β k ≤ C_β * Real.exp (-α * (k : ℝ))) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * (β k) ^ ε) atTop (nhds 0) := by
  have hbase : Tendsto (fun k : ℕ => C_β ^ ε * (((k : ℝ) + 1) * Real.exp (-(α * ε) * (k : ℝ))))
      atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_succ_mul_exp_neg (mul_pos hα hε)).const_mul (C_β ^ ε)
  refine squeeze_zero' ?_ ?_ hbase
  · refine Filter.eventually_atTop.mpr ⟨K₁, fun k hk => ?_⟩
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (hβ_pos k hk).le ε)
  · refine Filter.eventually_atTop.mpr ⟨K₁, fun k hk => ?_⟩
    have hpow : (β k) ^ ε ≤ C_β ^ ε * Real.exp (-(α * ε) * (k : ℝ)) := by
      calc (β k) ^ ε
          ≤ (C_β * Real.exp (-α * (k : ℝ))) ^ ε :=
            Real.rpow_le_rpow (hβ_pos k hk).le (hβ_exp k hk) hε.le
        _ = C_β ^ ε * (Real.exp (-α * (k : ℝ))) ^ ε :=
            Real.mul_rpow hC.le (Real.exp_pos _).le
        _ = C_β ^ ε * Real.exp (-(α * ε) * (k : ℝ)) := by
            rw [← Real.exp_mul]; congr 2; ring
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
    linarith

/-- **Substitution 2 → Section 8 Bridge Theorem (`bridge_exchange_lower_to_section8`)**:
    Given:
    - exponential decay `0 < β_k ≤ C_β e^{-α k}` (`α > 0`) for `k ≥ K₁`,
    - the 26-page correlation lower bound `u_k ≥ c_u β_k^4` (`c_u > 0`), and
    - Substitution 2's Duhamel exchange bound `J_k ≥ c' u_k / (k + 1)` (`c' > 0`),
    for ANY fixed `ε > 0`, there exists `K₀ : ℕ` such that for all `k ≥ K₀`,
    `β_k^{4 + ε} ≤ J_k`!
    This establishes the lower half of `eq:exchange-amplitude-window` in Section 8 using only
    the weaker `1/(k+1)` interface from Substitution 2. -/
theorem bridge_exchange_lower_to_section8
    {β u J : ℕ → ℝ} {C_β α c_u c' ε : ℝ} {K₁ : ℕ}
    (hC : 0 < C_β) (hα : 0 < α) (hcu : 0 < c_u) (hc' : 0 < c') (hε : 0 < ε)
    (hβ_pos : ∀ k ≥ K₁, 0 < β k)
    (hβ_exp : ∀ k ≥ K₁, β k ≤ C_β * Real.exp (-α * (k : ℝ)))
    (hu_lb : ∀ k ≥ K₁, c_u * (β k) ^ (4 : ℝ) ≤ u k)
    (hJ_lb : ∀ k ≥ K₁, c' * u k / ((k : ℝ) + 1) ≤ J k) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, (β k) ^ (4 + ε) ≤ J k := by
  have htend := tendsto_succ_mul_beta_rpow hC hα hε hβ_pos hβ_exp
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K₂, hK₂⟩ := htend (c' * c_u) (mul_pos hc' hcu)
  refine ⟨max K₁ K₂, fun k hk => ?_⟩
  have hk1 : K₁ ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : K₂ ≤ k := le_trans (le_max_right _ _) hk
  have hβk : 0 < β k := hβ_pos k hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsmall : ((k : ℝ) + 1) * (β k) ^ ε < c' * c_u := by
    have hdist := hK₂ k hk2
    have hnn : 0 ≤ ((k : ℝ) + 1) * (β k) ^ ε :=
      mul_nonneg hk_pos.le (Real.rpow_nonneg hβk.le ε)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
  have hβ_split : (β k) ^ (4 + ε) = (β k) ^ (4 : ℝ) * (β k) ^ ε :=
    Real.rpow_add hβk 4 ε
  rw [hβ_split]
  have hstep1 : (β k) ^ (4 : ℝ) * (β k) ^ ε ≤ (c' * c_u / ((k : ℝ) + 1)) * (β k) ^ (4 : ℝ) := by
    have hdiv : (β k) ^ ε ≤ c' * c_u / ((k : ℝ) + 1) := by
      rw [le_div_iff₀ hk_pos]
      linarith
    calc (β k) ^ (4 : ℝ) * (β k) ^ ε
        ≤ (β k) ^ (4 : ℝ) * (c' * c_u / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hβk.le 4)
      _ = (c' * c_u / ((k : ℝ) + 1)) * (β k) ^ (4 : ℝ) := by ring
  have hstep2 : (c' * c_u / ((k : ℝ) + 1)) * (β k) ^ (4 : ℝ) ≤ c' * u k / ((k : ℝ) + 1) := by
    have h1 : c' * (c_u * (β k) ^ (4 : ℝ)) ≤ c' * u k :=
      mul_le_mul_of_nonneg_left (hu_lb k hk1) hc'.le
    have h2 : c' * (c_u * (β k) ^ (4 : ℝ)) / ((k : ℝ) + 1) ≤ c' * u k / ((k : ℝ) + 1) :=
      div_le_div_of_nonneg_right h1 hk_pos.le
    calc (c' * c_u / ((k : ℝ) + 1)) * (β k) ^ (4 : ℝ)
        = c' * (c_u * (β k) ^ (4 : ℝ)) / ((k : ℝ) + 1) := by ring
      _ ≤ c' * u k / ((k : ℝ) + 1) := h2
  exact le_trans (le_trans hstep1 hstep2) (hJ_lb k hk1)

end
end QMC.Transmission
