import Mathlib.Tactic
import QMC.QMA.CslibHardness
import CslibFrontier.Computability.Complexity.Classes.QMA
import CslibFrontier.Computability.Complexity.Classes.QMA.Amplification
import CslibFrontier.Computability.Complexity.Classes.QMA.NP
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Circuit.Quantum.Reversible.Circuit
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# `QMA`-Membership in `cslib-frontier` (`Cslib.Complexity.PromiseQMA (2/3) (1/3)`)

Proves unconditionally (with zero `sorry` and zero custom axioms) that BOTH unit-weight
antiferromagnetic Heisenberg and Quantum Max Cut on vertex-induced subgraphs of the triangular
lattice (max degree ≤ 4) lie in `cslib-frontier`'s human-curated `PromiseQMA (2/3) (1/3)`.
-/

set_option maxHeartbeats 800000

namespace QMC.QMA.CslibMembership

open scoped BigOperators
open Finset
open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM
open QMC.Spin QMC.Routing QMC.Reduction QMC.QMA QMC.QMA.CslibHardness

/-! ## Section 1: Inverse-Polynomial Gap Amplification via `UniformVerifierFamily.amplify` -/

section InversePolyAmplification

/-- Pure algebraic tail bound: for `0 < δ ≤ 1/2` and `R` with `3 ≤ R * δ^2`,
    `((1 + 2 * δ * (1/2 - δ)) ^ (2 * R)) / (1 + 2 * δ) ^ R ≤ 1 / 3`. -/
lemma invPoly_tail_le_one_third {δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    {R : ℕ} (hR : 3 ≤ (R : ℝ) * δ ^ 2) :
    (1 + 2 * δ * (1 / 2 - δ)) ^ (2 * R) / (1 + 2 * δ) ^ R ≤ 1 / 3 := by
  have h1pos : 0 < 1 + 2 * δ := by linarith
  have hstep : (1 + 2 * δ * (1 / 2 - δ)) ^ 2 / (1 + 2 * δ) ≤ 1 - δ ^ 2 := by
    rw [div_le_iff₀ h1pos]
    have hdiff : (1 - δ ^ 2) * (1 + 2 * δ) - (1 + 2 * δ * (1 / 2 - δ)) ^ 2 =
        2 * δ ^ 2 * (1 + δ - 2 * δ ^ 2) := by ring
    have hpos : 0 ≤ 1 + δ - 2 * δ ^ 2 := by nlinarith
    nlinarith [sq_nonneg δ]
  have hratio : (1 + 2 * δ * (1 / 2 - δ)) ^ (2 * R) / (1 + 2 * δ) ^ R ≤ (1 - δ ^ 2) ^ R := by
    rw [pow_mul, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) hstep R
  have h1sub_nn : 0 ≤ 1 - δ ^ 2 := by nlinarith
  have h1sub_pos : 0 < 1 - δ ^ 2 := by nlinarith
  have h1add_pos : 0 < 1 + δ ^ 2 := by positivity
  have h1sub_le : 1 - δ ^ 2 ≤ (1 + δ ^ 2)⁻¹ := by
    have : (1 - δ ^ 2) * (1 + δ ^ 2) ≤ 1 := by nlinarith [sq_nonneg (δ ^ 2)]
    rw [← mul_le_mul_iff_of_pos_right h1add_pos]
    calc (1 - δ ^ 2) * (1 + δ ^ 2) ≤ 1 := this
      _ = (1 + δ ^ 2)⁻¹ * (1 + δ ^ 2) := (inv_mul_cancel₀ h1add_pos.ne').symm
  have hpow_le : (1 - δ ^ 2) ^ R ≤ ((1 + δ ^ 2) ^ R)⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ h1sub_nn h1sub_le R
  have hbern_all : ∀ m : ℕ, 1 + (m : ℝ) * δ ^ 2 ≤ (1 + δ ^ 2) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [pow_succ (1 + δ ^ 2) k]
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hd : (0 : ℝ) ≤ δ ^ 2 := sq_nonneg δ
      calc 1 + ((k : ℝ) + 1) * δ ^ 2
          ≤ (1 + (k : ℝ) * δ ^ 2) * (1 + δ ^ 2) := by nlinarith [mul_nonneg hk hd]
        _ ≤ (1 + δ ^ 2) ^ k * (1 + δ ^ 2) := mul_le_mul_of_nonneg_right ih (by linarith)
  have hbern : 1 + (R : ℝ) * δ ^ 2 ≤ (1 + δ ^ 2) ^ R := hbern_all R
  have hinv : ((1 + δ ^ 2) ^ R)⁻¹ ≤ (1 + (R : ℝ) * δ ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) hbern
  have hfour : (1 + (R : ℝ) * δ ^ 2)⁻¹ ≤ 1 / 3 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  exact hratio.trans (hpow_le.trans (hinv.trans hfour))

/-- **Entangled Soundness under `UniformVerifierFamily.amplify`**:
    if `V` accepts every unit witness on `x` with probability at most `1/2 - 1/q` (`q ≥ 2`),
    and `3 * q^2 ≤ r x.length`, then `V.amplify r hr` accepts every (possibly entangled)
    unit witness with probability at most `1/3`. -/
theorem acceptProb_amplify_le_of_gap (V : UniformVerifierFamily)
    {r : ℕ → ℕ} (hr : ComputableInPolyTime r encUnary encUnary)
    {x : List Bool} {q : ℕ} (hq : 2 ≤ q) (hrq : 3 * q ^ 2 ≤ r x.length)
    (hx : ∀ ψ : Qubits (V.witnessLength x.length), ‖ψ‖ = 1 →
      V.acceptProb x ψ ≤ 1 / 2 - 1 / (q : ℝ))
    (Ψ : Qubits ((V.amplify r hr).witnessLength x.length)) (hΨ : ‖Ψ‖ = 1) :
    (V.amplify r hr).acceptProb x Ψ ≤ 1 / 3 := by
  set R := r x.length
  set δ : ℝ := 1 / (q : ℝ)
  set s : ℝ := 1 / 2 - δ
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδhalf : δ ≤ 1 / 2 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ hqpos (by norm_num)]
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith
  have hA' (φ : (Fin (V.witnessLength x.length) → Bool) → ℂ) :
      ∑ u ∈ accepting (V.width x.length), ‖∑ w, V.amp x u w * φ w‖ ^ 2 ≤
        s * ∑ w, ‖φ w‖ ^ 2 := by
    rw [V.sum_accepting_amp x φ]
    refine (V.acceptProb_le_mul_norm_sq hx _).trans_eq ?_
    rw [EuclideanSpace.norm_sq_eq]
  set t : ℝ := 1 + 2 * δ
  have ht1 : 1 ≤ t := by dsimp only [t]; linarith
  have htpos : 0 < t := by linarith
  set Φ := Ψ.ofLp ∘ Cslib.BitString.blocksEquiv.symm
  set μ : (Fin (2 * R) → Fin (V.width x.length) → Bool) → ℝ :=
    fun u => ‖tensorPowerApply (V.amp x) Φ u‖ ^ 2
  have hB := sum_pow_card_filter_mul_norm_tensorPowerApply_le (V.amp x)
    (accepting (V.width x.length)) s hA' (V.amp_isometry x) hs0 Φ ht1
  have hμsum : ∑ u, μ u = 1 := by
    change ∑ u, ‖tensorPowerApply (V.amp x) Φ u‖ ^ 2 = 1
    rw [sum_norm_tensorPowerApply _ (V.amp_isometry x)]
    have hΨeq : ∑ w, ‖Φ w‖ ^ 2 = ‖Ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv Cslib.BitString.blocksEquiv.symm _ _ fun _ => rfl
    rw [hΨeq, hΨ, one_pow]
  have hlow : t ^ R * ∑ u with R < (univ.filter fun j => u j ∈ accepting (V.width x.length)).card, μ u ≤
      ∑ u, t ^ (univ.filter fun j => u j ∈ accepting (V.width x.length)).card * μ u := by
    rw [mul_sum]
    refine (sum_le_sum fun u hu => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ => by positivity)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ ht1 (mem_filter.mp hu).2.le) (by positivity)
  rw [V.acceptProb_amplify hr x Ψ]
  have hbound : ∑ u with R < (univ.filter fun j => u j ∈ accepting (V.width x.length)).card, μ u ≤
      (1 + (t - 1) * s) ^ (2 * R) / t ^ R := by
    rw [le_div_iff₀ (pow_pos htpos R), mul_comm]
    refine hlow.trans (hB.trans ?_)
    rw [show (∑ u, ‖tensorPowerApply (V.amp x) Φ u‖ ^ 2) = 1 from hμsum, mul_one]
  have hR : 3 ≤ (R : ℝ) * δ ^ 2 := by
    dsimp only [δ]
    have hq2 : (3 : ℝ) * (q : ℝ) ^ 2 ≤ (R : ℝ) := by exact_mod_cast hrq
    have hq2pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hq2pos]
    exact hq2
  change ∑ u with R < (univ.filter fun j => u j ∈ accepting (V.width x.length)).card, μ u ≤ 1 / 3
  refine hbound.trans ?_
  have heq : (1 + (t - 1) * s) ^ (2 * R) / t ^ R =
      (1 + 2 * δ * (1 / 2 - δ)) ^ (2 * R) / (1 + 2 * δ) ^ R := by
    dsimp only [t, s]; ring_nf
  rw [heq]
  exact invPoly_tail_le_one_third hδ0 hδhalf hR

/-- **Product-State Completeness under `UniformVerifierFamily.amplify`**:
    if `V` accepts some unit witness `ψ` on `x` with probability at least `1/2 + 1/q` (`q ≥ 2`),
    and `3 * q^2 ≤ r x.length`, then `V.amplify r hr` accepts `ψ^{⊗ 2 R}` with probability
    at least `2/3`. -/
theorem exists_two_thirds_le_acceptProb_amplify_of_gap (V : UniformVerifierFamily)
    {r : ℕ → ℕ} (hr : ComputableInPolyTime r encUnary encUnary)
    {x : List Bool} {q : ℕ} (hq : 2 ≤ q) (hrq : 3 * q ^ 2 ≤ r x.length)
    {ψ : Qubits (V.witnessLength x.length)} (hψ : ‖ψ‖ = 1)
    (hx : 1 / 2 + 1 / (q : ℝ) ≤ V.acceptProb x ψ) :
    ∃ Ψ : Qubits ((V.amplify r hr).witnessLength x.length), ‖Ψ‖ = 1 ∧
      2 / 3 ≤ (V.amplify r hr).acceptProb x Ψ := by
  set R := r x.length
  set δ : ℝ := 1 / (q : ℝ)
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδhalf : δ ≤ 1 / 2 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ hqpos (by norm_num)]
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  let Ψ : Qubits ((V.amplify r hr).witnessLength x.length) := WithLp.toLp 2 fun Z =>
    ∏ j, ψ.ofLp (Cslib.BitString.blocksEquiv Z j)
  have hψsum : ∑ w, ‖ψ.ofLp w‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  have hΨsq : ‖Ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ Z, ‖Ψ.ofLp Z‖ ^ 2
        = ∑ u : Fin (2 * R) → Fin (V.witnessLength x.length) → Bool,
            ∏ j, ‖ψ.ofLp (u j)‖ ^ 2 :=
          Fintype.sum_equiv Cslib.BitString.blocksEquiv _ _
            fun Z => by rw [prod_pow, ← norm_prod]
      _ = 1 := by rw [← Fintype.sum_pow (fun w => ‖ψ.ofLp w‖ ^ 2), hψsum, one_pow]
  refine ⟨Ψ, (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hΨsq, ?_⟩
  rw [V.acceptProb_amplify hr x Ψ]
  have hprod (u : Fin (2 * R) → Fin (V.width x.length) → Bool) :
      tensorPowerApply (V.amp x) (Ψ.ofLp ∘ Cslib.BitString.blocksEquiv.symm) u =
        ∏ j, ∑ w, V.amp x (u j) w * ψ.ofLp w := by
    rw [tensorPowerApply, Fintype.prod_sum]
    refine sum_congr rfl fun w _ => ?_
    change (∏ j, ψ.ofLp (Cslib.BitString.blocksEquiv (Cslib.BitString.blocksEquiv.symm w) j)) * _ = _
    rw [Equiv.apply_symm_apply, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => mul_comm _ _
  simp only [hprod, norm_prod, ← prod_pow]
  set p : (Fin (V.width x.length) → Bool) → ℝ := fun v => ‖∑ w, V.amp x v w * ψ.ofLp w‖ ^ 2
  have hp0 : ∀ v, 0 ≤ p v := fun _ => by positivity
  have hpsum : ∑ v, p v = 1 := by
    have := V.amp_isometry x ψ.ofLp
    rwa [hψsum] at this
  have hpacc : ∑ v ∈ accepting (V.width x.length), p v = V.acceptProb x ψ := by
    have := V.sum_accepting_amp x ψ.ofLp
    rwa [WithLp.toLp_ofLp] at this
  have hprej : ∑ v ∈ (accepting (V.width x.length))ᶜ, p v ≤ 1 / 2 - δ := by
    have hsplit := Finset.sum_add_sum_compl (accepting (V.width x.length)) p
    rw [hpacc, hpsum] at hsplit
    linarith
  have htotal : (∑ u : Fin (2 * R) → Fin (V.width x.length) → Bool with
        R < (univ.filter fun j => u j ∈ accepting (V.width x.length)).card, ∏ j, p (u j)) +
      (∑ u : Fin (2 * R) → Fin (V.width x.length) → Bool with
        (univ.filter fun j => u j ∈ accepting (V.width x.length)).card ≤ R, ∏ j, p (u j)) = 1 := by
    have h1 := (Fintype.sum_pow p (2 * R)).symm
    rw [hpsum, one_pow, ← sum_filter_add_sum_filter_not univ
      (fun u : Fin (2 * R) → Fin (V.width x.length) → Bool =>
        R < (univ.filter fun j => u j ∈ accepting (V.width x.length)).card)] at h1
    simpa only [not_lt] using h1
  set t : ℝ := 1 + 2 * δ
  have ht1 : 1 ≤ t := by dsimp only [t]; linarith
  have htpos : 0 < t := by linarith
  have hcard_compl (u : Fin (2 * R) → Fin (V.width x.length) → Bool) :
      (univ.filter fun j => u j ∈ accepting (V.width x.length)).card +
      (univ.filter fun j => u j ∉ accepting (V.width x.length)).card = 2 * R := by
    have := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin (2 * R)))) (p := fun j => u j ∈ accepting (V.width x.length))
    simpa using this
  have hmgf : ∑ u : Fin (2 * R) → Fin (V.width x.length) → Bool,
      t ^ (univ.filter fun j => u j ∉ accepting (V.width x.length)).card * ∏ j, p (u j) =
      (∑ v, (if v ∉ accepting (V.width x.length) then t else 1) * p v) ^ (2 * R) := by
    rw [Fintype.sum_pow]
    refine sum_congr rfl fun u _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hsingle : ∑ v, (if v ∉ accepting (V.width x.length) then t else 1) * p v ≤
      1 + (t - 1) * (1 / 2 - δ) := by
    have hrew : ∀ v, (if v ∉ accepting (V.width x.length) then t else 1) * p v =
        p v + (if v ∈ (accepting (V.width x.length))ᶜ then (t - 1) * p v else 0) := by
      intro v
      by_cases hv : v ∈ accepting (V.width x.length)
      · simp [hv]
      · simp [hv]; ring
    simp_rw [hrew, Finset.sum_add_distrib, hpsum, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
    have ht0 : 0 ≤ t - 1 := by linarith
    nlinarith
  have hlow : t ^ R * (∑ u : Fin (2 * R) → Fin (V.width x.length) → Bool with
        (univ.filter fun j => u j ∈ accepting (V.width x.length)).card ≤ R, ∏ j, p (u j)) ≤
      ∑ u : Fin (2 * R) → Fin (V.width x.length) → Bool,
        t ^ (univ.filter fun j => u j ∉ accepting (V.width x.length)).card * ∏ j, p (u j) := by
    rw [mul_sum]
    refine (sum_le_sum fun u hu => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ =>
        mul_nonneg (pow_nonneg htpos.le _) (prod_nonneg fun _ _ => hp0 _))
    have hle := (mem_filter.mp hu).2
    have hge : R ≤ (univ.filter fun j => u j ∉ accepting (V.width x.length)).card := by
      have := hcard_compl u; omega
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht1 hge) (prod_nonneg fun _ _ => hp0 _)
  have hbad : (∑ u : Fin (2 * R) → Fin (V.width x.length) → Bool with
        (univ.filter fun j => u j ∈ accepting (V.width x.length)).card ≤ R, ∏ j, p (u j)) ≤ 1 / 3 := by
    have hbase_nn : 0 ≤ ∑ v, (if v ∉ accepting (V.width x.length) then t else 1) * p v :=
      sum_nonneg fun v _ => mul_nonneg (by split_ifs <;> linarith) (hp0 v)
    have hle1 : (∑ u : Fin (2 * R) → Fin (V.width x.length) → Bool with
        (univ.filter fun j => u j ∈ accepting (V.width x.length)).card ≤ R, ∏ j, p (u j)) ≤
        (1 + (t - 1) * (1 / 2 - δ)) ^ (2 * R) / t ^ R := by
      rw [le_div_iff₀ (pow_pos htpos R), mul_comm]
      exact hlow.trans (hmgf ▸ pow_le_pow_left₀ hbase_nn hsingle (2 * R))
    have hR : 3 ≤ (R : ℝ) * δ ^ 2 := by
      dsimp only [δ]
      have hq2 : (3 : ℝ) * (q : ℝ) ^ 2 ≤ (R : ℝ) := by exact_mod_cast hrq
      have hq2pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hq2pos]
      exact hq2
    refine hle1.trans ?_
    have heq : (1 + (t - 1) * (1 / 2 - δ)) ^ (2 * R) / t ^ R =
        (1 + 2 * δ * (1 / 2 - δ)) ^ (2 * R) / (1 + 2 * δ) ^ R := by
      dsimp only [t]; ring_nf
    rw [heq]
    exact invPoly_tail_le_one_third hδ0 hδhalf hR
  linarith

end InversePolyAmplification

/-! ## Section 2: Polynomial-Time Classical Parser, Edge Enumerator, and Bias Predicates -/

section ClassicalPredicates

/-- Number of random edge-index bits for input length `n`: `hLog n = (n^2 + 2).size`,
    giving `n^2 + 2 < 2^(hLog n) ≤ 2 * (n^2 + 2)`. -/
def hLog (n : ℕ) : ℕ := (n * n + 2).size

/-- Inverse-gap denominator `q(n) = 32 * (n + 1) * (2 * (n^2 + 2))`. -/
def gapDenom (n : ℕ) : ℕ := 32 * (n + 1) * (2 * (n * n + 2))

/-- Number of random coin bits for input length `n`: `kLog n = (gapDenom n).size`. -/
def kLog (n : ℕ) : ℕ := (gapDenom n).size

lemma hLog_le_kLog (n : ℕ) : hLog n ≤ kLog n := by
  unfold hLog kLog gapDenom
  exact Nat.size_le_size (by nlinarith)

lemma lt_two_pow_hLog (n : ℕ) : n * n + 2 < 2 ^ hLog n :=
  Nat.lt_size_self (n * n + 2)

lemma two_pow_hLog_le (n : ℕ) : 2 ^ hLog n ≤ 2 * (n * n + 2) := by
  unfold hLog
  have hpos : 0 < (n * n + 2).size := Nat.size_pos.mpr (by omega)
  have hle : 2 ^ ((n * n + 2).size - 1) ≤ n * n + 2 := by
    by_contra hgt
    push Not at hgt
    have hsz : (n * n + 2).size ≤ (n * n + 2).size - 1 := Nat.size_le.mpr hgt
    omega
  calc 2 ^ (n * n + 2).size
      = 2 * 2 ^ ((n * n + 2).size - 1) := by
        conv_lhs => rw [show (n * n + 2).size = ((n * n + 2).size - 1) + 1 by omega, pow_succ']
    _ ≤ 2 * (n * n + 2) := Nat.mul_le_mul_left 2 hle

lemma lt_two_pow_kLog (n : ℕ) : gapDenom n < 2 ^ kLog n :=
  Nat.lt_size_self (gapDenom n)

lemma two_le_gapDenom (n : ℕ) : 2 ≤ gapDenom n := by
  unfold gapDenom; nlinarith

lemma computableInPolyTime_hLog : ComputableInPolyTime hLog encUnary encUnary := by
  unfold hLog
  have h1 : ComputableInPolyTime (fun n : ℕ => n * n + 2) encUnary encUnary := by fun_prop
  exact ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp h1)

lemma computableInPolyTime_gapDenom : ComputableInPolyTime gapDenom encUnary encUnary := by
  unfold gapDenom; fun_prop

lemma computableInPolyTime_kLog : ComputableInPolyTime kLog encUnary encUnary := by
  unfold kLog
  exact ComputableInPolyTime.binary_size.comp
    (ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_gapDenom)

/-- Helper: `List.getD` on any `encList encA` is computable in polynomial time via drop + headD. -/
theorem computableInPolyTime_listGetD {α : Type} (encA : α ↪ List Bool) (d : α) :
    ComputableInPolyTime (fun p : List α × ℕ => p.1.getD p.2 d)
      (encPair (encList encA) encUnary) encA := by
  have hdrop : ComputableInPolyTime (fun p : List α × ℕ => p.1.drop p.2)
      (encPair (encList encA) encUnary) (encList encA) :=
    ComputableInPolyTime.listDropWithInput
      (ComputableInPolyTime.fst (encList encA) encUnary)
      (ComputableInPolyTime.snd (encList encA) encUnary)
  have hhead : ComputableInPolyTime (fun l : List α => l.headD d) (encList encA) encA :=
    ComputableInPolyTime.headD (encA := encA) (encL := encList encA) d
  refine (hhead.comp hdrop).of_enc_eq fun p => ?_
  simp only [Function.comp_apply, List.headD_eq_head?_getD, List.head?_drop,
    List.getD_eq_getElem?_getD]

/-- Tuple encoding of `RawTriInstance` fields with `sites` on the RIGHT (weight `1` in `encParseState`!):
    `(((aSign, aNum), (bSign, bNum), denom), sites)`. -/
abbrev RawTuple := ((Bool × ℕ) × (Bool × ℕ) × ℕ) × List (ℕ × ℕ)

/-- Single-pass parser state with decreasing left-to-right weights for `foldl_of_bounded_growth`:
    `((((cur, curX), rem), ph), RawTuple)`:
    - `cur` has weight `16`, `curX` has weight `8`, `rem` has weight `4`, `ph` has weight `2`,
      `aNum/bNum/denom` have weight `≤ 4`, `sites` has weight `1`!
    Thus moving `cur` → `rem` / `curX` / `aNum` / `bNum` / `denom` or `(curX, cur)` → `sites`
    NEVER increases encoded state length by more than a constant `≤ 64`! -/
abbrev ParseState := (((ℕ × ℕ) × ℕ) × ℕ) × RawTuple

def encMeta : ((Bool × ℕ) × (Bool × ℕ) × ℕ) ↪ List Bool :=
  encPair (encPair encBool encUnary) (encPair (encPair encBool encUnary) encUnary)

def encRawTuple : RawTuple ↪ List Bool :=
  encPair encMeta (encList (encPair encUnary encUnary))

def encParseState : ParseState ↪ List Bool :=
  encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encRawTuple

def parseInit : ParseState :=
  ((((0, 0), 0), 0), (((false, 0), (false, 0), 0), []))

def parseStep (st : ParseState) (b : Bool) : ParseState :=
  let cur := st.1.1.1.1
  let curX := st.1.1.1.2
  let rem := st.1.1.2
  let ph := st.1.2
  let mData := st.2.1
  let sites := st.2.2
  let aSign := mData.1.1
  let aNum := mData.1.2
  let bSign := mData.2.1.1
  let bNum := mData.2.1.2
  let denom := mData.2.2
  if ph = 0 then
    if b then ((((cur + 1, curX), rem), 0), st.2)
    else if cur = 0 then ((((0, curX), 0), 3), st.2)
    else ((((0, curX), cur), 1), st.2)
  else if ph = 1 then
    if b then ((((cur + 1, curX), rem), 1), st.2)
    else ((((0, cur), rem), 2), st.2)
  else if ph = 2 then
    if b then ((((cur + 1, curX), rem), 2), st.2)
    else
      let sites' := (curX, cur) :: sites
      if rem ≤ 1 then ((((0, 0), 0), 3), (mData, sites'))
      else ((((0, 0), rem - 1), 1), (mData, sites'))
  else if ph = 3 then
    ((((0, 0), 0), 4), (((b, aNum), (bSign, bNum), denom), sites))
  else if ph = 4 then
    if b then ((((cur + 1, 0), 0), 4), st.2)
    else ((((0, 0), 0), 5), (((aSign, cur), (bSign, bNum), denom), sites))
  else if ph = 5 then
    ((((0, 0), 0), 6), (((aSign, aNum), (b, bNum), denom), sites))
  else if ph = 6 then
    if b then ((((cur + 1, 0), 0), 6), st.2)
    else ((((0, 0), 0), 7), (((aSign, aNum), (bSign, cur), denom), sites))
  else if ph = 7 then
    if b then ((((cur + 1, 0), 0), 7), st.2)
    else ((((0, 0), 0), 8), (((aSign, aNum), (bSign, bNum), cur), sites))
  else st

def parseRawTuple (x : List Bool) : RawTuple :=
  let st := x.foldl parseStep parseInit
  (st.2.1, st.2.2.reverse)

private lemma foldl_parseStep_replicate_true (k : ℕ) (cur curX rem ph : ℕ) (t : RawTuple)
    (hph : ph = 0 ∨ ph = 1 ∨ ph = 2 ∨ ph = 4 ∨ ph = 6 ∨ ph = 7) :
    (List.replicate k true).foldl parseStep ((((cur, curX), rem), ph), t) =
      if ph = 4 ∨ ph = 6 ∨ ph = 7 then
        if k = 0 then ((((cur, curX), rem), ph), t)
        else ((((cur + k, 0), 0), ph), t)
      else ((((cur + k, curX), rem), ph), t) := by
  induction k generalizing cur curX rem with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    rcases hph with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [parseStep, ↓reduceIte, ih]
      simp [Nat.add_assoc, Nat.add_comm 1 k]
    · simp only [parseStep, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, ih]
      simp [Nat.add_assoc, Nat.add_comm 1 k]
    · simp only [parseStep, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ih]
      simp [Nat.add_assoc, Nat.add_comm 1 k]
    · simp only [parseStep, ↓reduceIte, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
        show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ih]
      cases k <;> simp [Nat.add_assoc, Nat.add_comm 1]
    · simp only [parseStep, ↓reduceIte, show (6 : ℕ) ≠ 0 by omega, show (6 : ℕ) ≠ 1 by omega,
        show (6 : ℕ) ≠ 2 by omega, show (6 : ℕ) ≠ 3 by omega, show (6 : ℕ) ≠ 4 by omega,
        show (6 : ℕ) ≠ 5 by omega, ih]
      cases k <;> simp [Nat.add_assoc, Nat.add_comm 1]
    · simp only [parseStep, ↓reduceIte, show (7 : ℕ) ≠ 0 by omega, show (7 : ℕ) ≠ 1 by omega,
        show (7 : ℕ) ≠ 2 by omega, show (7 : ℕ) ≠ 3 by omega, show (7 : ℕ) ≠ 4 by omega,
        show (7 : ℕ) ≠ 5 by omega, show (7 : ℕ) ≠ 6 by omega, ih]
      cases k <;> simp [Nat.add_assoc, Nat.add_comm 1]

private lemma foldl_parseStep_encNat_sites (sites : List (ℕ × ℕ)) (acc : List (ℕ × ℕ))
    (hpos : 0 < sites.length) (mData : (Bool × ℕ) × (Bool × ℕ) × ℕ) (curX : ℕ) :
    (sites.flatMap fun p => QAlgorithms.Complexity.encNat p.1 ++ QAlgorithms.Complexity.encNat p.2).foldl
        parseStep ((((0, curX), sites.length), 1), (mData, acc)) =
      ((((0, 0), 0), 3), (mData, sites.reverse ++ acc)) := by
  induction sites generalizing acc curX with
  | nil => simp at hpos
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_cons, QAlgorithms.Complexity.encNat]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [foldl_parseStep_replicate_true p.1 0 curX (ps.length + 1) 1 (mData, acc) (Or.inr (Or.inl rfl))]
    simp only [show ¬(1 = 4 ∨ 1 = 6 ∨ 1 = 7) by omega, ↓reduceIte, Nat.zero_add,
      parseStep, show (1 : ℕ) ≠ 0 by omega, Bool.false_eq_true]
    rw [foldl_parseStep_replicate_true p.2 0 p.1 (ps.length + 1) 2 (mData, acc) (Or.inr (Or.inr (Or.inl rfl)))]
    simp only [show ¬(2 = 4 ∨ 2 = 6 ∨ 2 = 7) by omega, ↓reduceIte, Nat.zero_add,
      parseStep, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, Bool.false_eq_true]
    cases ps with
    | nil => simp
    | cons q qs =>
      simp only [List.length_cons, show ¬(qs.length + 1 + 1 ≤ 1) by omega, ↓reduceIte,
        Nat.add_sub_cancel]
      have hsub := ih ((p.1, p.2) :: acc) (by simp) 0
      simpa [QAlgorithms.Complexity.encNat, List.reverse_cons, List.append_assoc] using hsub

/-- `parseRawTuple` recovers every field of `encodeRawTriInstance inst` identically. -/
theorem parseRawTuple_encode (inst : RawTriInstance) :
    parseRawTuple (encodeRawTriInstance inst) =
      (((inst.aSign, inst.aNum), (inst.bSign, inst.bNum), inst.denom), inst.sites) := by
  have h1 : (QAlgorithms.Complexity.encNat inst.sites.length).foldl parseStep parseInit =
      if inst.sites.length = 0 then ((((0, 0), 0), 3), (((false, 0), (false, 0), 0), []))
      else ((((0, 0), inst.sites.length), 1), (((false, 0), (false, 0), 0), [])) := by
    unfold QAlgorithms.Complexity.encNat parseInit
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_parseStep_replicate_true inst.sites.length 0 0 0 0 _ (Or.inl rfl)]
    simp [parseStep]
  have h2 : (inst.sites.flatMap fun p => QAlgorithms.Complexity.encNat p.1 ++ QAlgorithms.Complexity.encNat p.2).foldl
      parseStep ((QAlgorithms.Complexity.encNat inst.sites.length).foldl parseStep parseInit) =
      ((((0, 0), 0), 3), (((false, 0), (false, 0), 0), inst.sites.reverse)) := by
    rw [h1]
    by_cases h0 : inst.sites.length = 0
    · have hnil : inst.sites = [] := List.eq_nil_of_length_eq_zero h0
      simp [hnil]
    · simp only [h0, ↓reduceIte]
      have h := foldl_parseStep_encNat_sites inst.sites [] (Nat.pos_of_ne_zero h0)
        ((false, 0), (false, 0), 0) 0
      simpa using h
  have h3 : ([inst.aSign]).foldl parseStep
      ((((0, 0), 0), 3), (((false, 0), (false, 0), 0), inst.sites.reverse)) =
      ((((0, 0), 0), 4), (((inst.aSign, 0), (false, 0), 0), inst.sites.reverse)) := by
    simp [parseStep]
  have h4 : (QAlgorithms.Complexity.encNat inst.aNum).foldl parseStep
      ((((0, 0), 0), 4), (((inst.aSign, 0), (false, 0), 0), inst.sites.reverse)) =
      ((((0, 0), 0), 5), (((inst.aSign, inst.aNum), (false, 0), 0), inst.sites.reverse)) := by
    unfold QAlgorithms.Complexity.encNat
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_parseStep_replicate_true inst.aNum 0 0 0 4 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
    by_cases h : inst.aNum = 0 <;> simp [h, parseStep]
  have h5 : ([inst.bSign]).foldl parseStep
      ((((0, 0), 0), 5), (((inst.aSign, inst.aNum), (false, 0), 0), inst.sites.reverse)) =
      ((((0, 0), 0), 6), (((inst.aSign, inst.aNum), (inst.bSign, 0), 0), inst.sites.reverse)) := by
    simp [parseStep]
  have h6 : (QAlgorithms.Complexity.encNat inst.bNum).foldl parseStep
      ((((0, 0), 0), 6), (((inst.aSign, inst.aNum), (inst.bSign, 0), 0), inst.sites.reverse)) =
      ((((0, 0), 0), 7), (((inst.aSign, inst.aNum), (inst.bSign, inst.bNum), 0), inst.sites.reverse)) := by
    unfold QAlgorithms.Complexity.encNat
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_parseStep_replicate_true inst.bNum 0 0 0 6 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]
    by_cases h : inst.bNum = 0 <;> simp [h, parseStep]
  have h7 : (QAlgorithms.Complexity.encNat inst.denom).foldl parseStep
      ((((0, 0), 0), 7), (((inst.aSign, inst.aNum), (inst.bSign, inst.bNum), 0), inst.sites.reverse)) =
      ((((0, 0), 0), 8), (((inst.aSign, inst.aNum), (inst.bSign, inst.bNum), inst.denom), inst.sites.reverse)) := by
    unfold QAlgorithms.Complexity.encNat
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_parseStep_replicate_true inst.denom 0 0 0 7 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]
    by_cases h : inst.denom = 0 <;> simp [h, parseStep]
  have hfinal : (encodeRawTriInstance inst).foldl parseStep parseInit =
      ((((0, 0), 0), 8), (((inst.aSign, inst.aNum), (inst.bSign, inst.bNum), inst.denom), inst.sites.reverse)) := by
    unfold encodeRawTriInstance
    simp only [List.foldl_append]
    rw [h2, h3, h4, h5, h6, h7]
  unfold parseRawTuple
  rw [hfinal]
  simp

/-- Constant step-growth bound on `encParseState`: because `cur` has weight `16`, `curX` has weight
    `8`, `rem` has weight `4`, `aNum/bNum/denom` have weight `≤ 4`, and `sites` has weight `1`,
    every single `parseStep` increases encoded length by at most `32`! -/
private lemma parseStep_encLen_le (st : ParseState) (b : Bool) :
    (encParseState (parseStep st b)).length ≤ (encParseState st).length + 32 := by
  have hpair_len {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) (a : α) (c : β) :
      (encPair e₁ e₂ (a, c)).length = 2 * (e₁ a).length + 1 + (e₂ c).length := by
    simp [encPair_apply, length_frame]
  rcases st with ⟨⟨⟨⟨cur, curX⟩, rem⟩, ph⟩, ⟨⟨⟨aS, aN⟩, ⟨bS, bN⟩, den⟩, sites⟩⟩
  dsimp only [parseStep]
  split_ifs <;>
    simp only [encParseState, encRawTuple, encMeta, hpair_len, encList_cons, List.length_append,
      length_frame, encPair_apply, encUnary_apply, encBool_apply, List.length_replicate,
      List.length_singleton] <;>
    omega

/-- `parseStep` is computable in polynomial time. -/
theorem computableInPolyTime_parseStep :
    ComputableInPolyTime (fun p : ParseState × Bool => parseStep p.1 p.2)
      (encPair encParseState encBool) encParseState := by
  let E := encPair encParseState encBool
  let E1 := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hst : ComputableInPolyTime (fun p : ParseState × Bool => p.1) E encParseState :=
    ComputableInPolyTime.fst encParseState encBool
  have hb : ComputableInPolyTime (fun p : ParseState × Bool => p.2) E encBool :=
    ComputableInPolyTime.snd encParseState encBool
  have h1 : ComputableInPolyTime (fun p : ParseState × Bool => p.1.1) E E1 := hst.fst'
  have h2 : ComputableInPolyTime (fun p : ParseState × Bool => p.1.2) E encRawTuple := hst.snd'
  have hcur : ComputableInPolyTime (fun p : ParseState × Bool => p.1.1.1.1.1) E encUnary :=
    h1.fst'.fst'.fst'
  have hcurX : ComputableInPolyTime (fun p : ParseState × Bool => p.1.1.1.1.2) E encUnary :=
    h1.fst'.fst'.snd'
  have hrem : ComputableInPolyTime (fun p : ParseState × Bool => p.1.1.1.2) E encUnary :=
    h1.fst'.snd'
  have hph : ComputableInPolyTime (fun p : ParseState × Bool => p.1.1.2) E encUnary :=
    h1.snd'
  have hmeta : ComputableInPolyTime (fun p : ParseState × Bool => p.1.2.1) E encMeta := h2.fst'
  have hsites : ComputableInPolyTime (fun p : ParseState × Bool => p.1.2.2) E
      (encList (encPair encUnary encUnary)) := h2.snd'
  have haS : ComputableInPolyTime (fun p : ParseState × Bool => p.1.2.1.1.1) E encBool :=
    hmeta.fst'.fst'
  have haN : ComputableInPolyTime (fun p : ParseState × Bool => p.1.2.1.1.2) E encUnary :=
    hmeta.fst'.snd'
  have hbS : ComputableInPolyTime (fun p : ParseState × Bool => p.1.2.1.2.1.1) E encBool :=
    hmeta.snd'.fst'.fst'
  have hbN : ComputableInPolyTime (fun p : ParseState × Bool => p.1.2.1.2.1.2) E encUnary :=
    hmeta.snd'.fst'.snd'
  have hden : ComputableInPolyTime (fun p : ParseState × Bool => p.1.2.1.2.2) E encUnary :=
    hmeta.snd'.snd'
  have hcur1 : ComputableInPolyTime (fun p : ParseState × Bool => p.1.1.1.1.1 + 1) E encUnary :=
    ComputableInPolyTime.unary_add.comp (hcur.prod (ComputableInPolyTime.const 1))
  have hrem1sub : ComputableInPolyTime (fun p : ParseState × Bool => p.1.1.1.2 - 1) E encUnary :=
    ComputableInPolyTime.unary_sub.comp (hrem.prod (ComputableInPolyTime.const 1))
  have hC0 : ComputableInPolyTime (fun _ : ParseState × Bool => (0 : ℕ)) E encUnary :=
    ComputableInPolyTime.const 0
  have mkSt {fcur fcurX frem fph : ParseState × Bool → ℕ} {f2 : ParseState × Bool → RawTuple}
      (h1' : ComputableInPolyTime fcur E encUnary) (h2' : ComputableInPolyTime fcurX E encUnary)
      (h3' : ComputableInPolyTime frem E encUnary) (h4' : ComputableInPolyTime fph E encUnary)
      (h5' : ComputableInPolyTime f2 E encRawTuple) :
      ComputableInPolyTime (fun p => ((((fcur p, fcurX p), frem p), fph p), f2 p)) E encParseState :=
    (((h1'.prod h2').prod h3').prod h4').prod h5'
  have hc (k : ℕ) : ComputableInPolyTime (fun p : ParseState × Bool => decide (p.1.1.2 = k)) E encBool := by
    have heq : (fun n : ℕ => decide (n = k)) = (fun n : ℕ => decide (n ≤ k) && decide (k ≤ n)) := by
      funext n; by_cases h : n = k <;> simp [h] <;> omega
    exact (by rw [heq]; fun_prop : ComputableInPolyTime (fun n : ℕ => decide (n = k)) encUnary encBool).comp hph
  have hcur0 : ComputableInPolyTime (fun p : ParseState × Bool => decide (p.1.1.1.1.1 = 0)) E encBool := by
    have : (fun p : ParseState × Bool => decide (p.1.1.1.1.1 = 0)) =
        (fun p : ParseState × Bool => decide (p.1.1.1.1.1 ≤ 0)) := by funext p; simp
    rw [this]; exact ComputableInPolyTime.unary_le' hcur hC0
  have hrem1 : ComputableInPolyTime (fun p : ParseState × Bool => decide (p.1.1.1.2 ≤ 1)) E encBool :=
    ComputableInPolyTime.unary_le' hrem (ComputableInPolyTime.const 1)
  have hsites' : ComputableInPolyTime
      (fun p : ParseState × Bool => (p.1.1.1.1.2, p.1.1.1.1.1) :: p.1.2.2) E
      (encList (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.cons (encPair encUnary encUnary)).comp ((hcurX.prod hcur).prod hsites)
  have b0 := ComputableInPolyTime.ite' hb
    (mkSt hcur1 hcurX hrem (ComputableInPolyTime.const 0) h2)
    (ComputableInPolyTime.ite' hcur0
      (mkSt hC0 hcurX hC0 (ComputableInPolyTime.const 3) h2)
      (mkSt hC0 hcurX hcur (ComputableInPolyTime.const 1) h2))
  have b1 := ComputableInPolyTime.ite' hb
    (mkSt hcur1 hcurX hrem (ComputableInPolyTime.const 1) h2)
    (mkSt hC0 hcur hrem (ComputableInPolyTime.const 2) h2)
  have b2 := ComputableInPolyTime.ite' hb
    (mkSt hcur1 hcurX hrem (ComputableInPolyTime.const 2) h2)
    (ComputableInPolyTime.ite' hrem1
      (mkSt hC0 hC0 hC0 (ComputableInPolyTime.const 3) (hmeta.prod hsites'))
      (mkSt hC0 hC0 hrem1sub (ComputableInPolyTime.const 1) (hmeta.prod hsites')))
  have b3 := mkSt hC0 hC0 hC0 (ComputableInPolyTime.const 4)
    (((hb.prod haN).prod ((hbS.prod hbN).prod hden)).prod hsites)
  have b4 := ComputableInPolyTime.ite' hb
    (mkSt hcur1 hC0 hC0 (ComputableInPolyTime.const 4) h2)
    (mkSt hC0 hC0 hC0 (ComputableInPolyTime.const 5)
      (((haS.prod hcur).prod ((hbS.prod hbN).prod hden)).prod hsites))
  have b5 := mkSt hC0 hC0 hC0 (ComputableInPolyTime.const 6)
    (((haS.prod haN).prod ((hb.prod hbN).prod hden)).prod hsites)
  have b6 := ComputableInPolyTime.ite' hb
    (mkSt hcur1 hC0 hC0 (ComputableInPolyTime.const 6) h2)
    (mkSt hC0 hC0 hC0 (ComputableInPolyTime.const 7)
      (((haS.prod haN).prod ((hbS.prod hcur).prod hden)).prod hsites))
  have b7 := ComputableInPolyTime.ite' hb
    (mkSt hcur1 hC0 hC0 (ComputableInPolyTime.const 7) h2)
    (mkSt hC0 hC0 hC0 (ComputableInPolyTime.const 8)
      (((haS.prod haN).prod ((hbS.prod hbN).prod hcur)).prod hsites))
  have hall := ComputableInPolyTime.ite' (hc 0) b0
    (ComputableInPolyTime.ite' (hc 1) b1
      (ComputableInPolyTime.ite' (hc 2) b2
        (ComputableInPolyTime.ite' (hc 3) b3
          (ComputableInPolyTime.ite' (hc 4) b4
            (ComputableInPolyTime.ite' (hc 5) b5
              (ComputableInPolyTime.ite' (hc 6) b6
                (ComputableInPolyTime.ite' (hc 7) b7 hst)))))))
  refine hall.of_enc_eq fun p => congrArg encParseState ?_
  simp only [parseStep, decide_eq_true_eq]

/-- `parseRawTuple` is computable in polynomial time. -/
theorem computableInPolyTime_parseRawTuple :
    ComputableInPolyTime parseRawTuple encBits encRawTuple := by
  have hfold : ComputableInPolyTime (fun x : List Bool => x.foldl parseStep parseInit)
      encBits encParseState :=
    ComputableInPolyTime.foldl_of_bounded_growth (encA := encBool) (encL := encBits)
      (encB := encParseState)
      (list := fun x : List Bool => x) (init := fun _ => parseInit) (step := parseStep)
      ComputableInPolyTime.id' (ComputableInPolyTime.const parseInit)
      computableInPolyTime_parseStep (growth := 32) parseStep_encLen_le
  have hrev : ComputableInPolyTime (fun x : List Bool => (x.foldl parseStep parseInit).2.2.reverse)
      encBits (encList (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.listReverse (encPair encUnary encUnary)).comp hfold.snd'.snd'
  exact hfold.snd'.fst'.prod hrev

/-- `triAdjNat` is computable in polynomial time on unary coordinates. -/
theorem computableInPolyTime_triAdjNat :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => triAdjNat p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encBool := by
  unfold triAdjNat
  fun_prop

/-- `rawEdges` is computable in polynomial time on unary site lists. -/
theorem computableInPolyTime_rawEdges :
    ComputableInPolyTime rawEdges (encList (encPair encUnary encUnary))
      (encList (encPair encUnary encUnary)) := by
  unfold rawEdges
  have hpred : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × ℕ) × ℕ =>
        decide (q.1.2 < q.2) &&
        triAdjNat (q.1.1.getD q.1.2 (0, 0)).1 (q.1.1.getD q.1.2 (0, 0)).2
                  (q.1.1.getD q.2 (0, 0)).1 (q.1.1.getD q.2 (0, 0)).2)
      (encPair (encPair (encList (encPair encUnary encUnary)) encUnary) encUnary) encBool := by
    let E := encPair (encPair (encList (encPair encUnary encUnary)) encUnary) encUnary
    have hl : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => q.1.1) E
        (encList (encPair encUnary encUnary)) := (ComputableInPolyTime.fst _ _).fst'
    have hi : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => q.1.2) E encUnary :=
      (ComputableInPolyTime.fst _ _).snd'
    have hj : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => q.2) E encUnary :=
      ComputableInPolyTime.snd _ _
    have hgi := (computableInPolyTime_listGetD (encPair encUnary encUnary) (0, 0)).comp (hl.prod hi)
    have hgj := (computableInPolyTime_listGetD (encPair encUnary encUnary) (0, 0)).comp (hl.prod hj)
    have hadj := computableInPolyTime_triAdjNat.comp (hgi.prod hgj)
    have hlt := ComputableInPolyTime.unary_lt' hi hj
    exact ComputableInPolyTime.bool_and.comp (hlt.prod hadj)
  fun_prop

/-- Classification of a parsed `RawTuple` for either QMC (`isHeis = false`) or Heisenberg
    (`isHeis = true`): `0` = trivial reject, `1` = trivial accept, `2` = non-trivial spectral test. -/
def classifyMode (isHeis : Bool) (E : ℕ) (aSign : Bool) (aNum : ℕ) (bSign : Bool) (bNum : ℕ)
    (denom : ℕ) : ℕ :=
  if isHeis then
    if !bSign && decide (E * denom < bNum) then 1
    else if aSign && decide (3 * E * denom < aNum) then 0
    else 2
  else
    if (aSign && decide (0 < aNum)) || bSign then 1
    else if decide (E * denom < bNum) then 0
    else 2

def biasNum (isHeis : Bool) (M E : ℕ) (aSign : Bool) (aNum : ℕ) (bSign : Bool) (bNum : ℕ)
    (denom : ℕ) : ℕ :=
  if isHeis then
    let a' := if bSign then E * denom + bNum else E * denom - bNum
    let b' := if aSign then E * denom + aNum else E * denom - aNum
    8 * M * denom - (a' + b')
  else
    2 * M * denom - (aNum + bNum)

def biasDen (isHeis : Bool) (M denom : ℕ) : ℕ :=
  if isHeis then 8 * M * denom else 2 * M * denom

/-- Classical function 1: `doTestFn isHeis (x, c :: r)`. -/
def doTestFn (isHeis : Bool) (p : List Bool × List Bool) : Bool :=
  let t := parseRawTuple p.1
  let edges := rawEdges t.2
  let mode := classifyMode isHeis edges.length t.1.1.1 t.1.1.2 t.1.2.1.1 t.1.2.1.2 t.1.2.2
  let rIdx := ofBits ((p.2.drop 1).take (hLog p.1.length))
  decide (mode = 2) && (!(p.2.getD 0 false)) && decide (rIdx < edges.length)

/-- Classical function 2: `biasAccFn isHeis (x, c :: r)`. -/
def biasAccFn (isHeis : Bool) (p : List Bool × List Bool) : Bool :=
  let t := parseRawTuple p.1
  let edges := rawEdges t.2
  let mode := classifyMode isHeis edges.length t.1.1.1 t.1.1.2 t.1.2.1.1 t.1.2.1.2 t.1.2.2
  if mode = 1 then true
  else if mode = 0 then false
  else
    let M := 2 ^ hLog p.1.length
    let L := 2 ^ kLog p.1.length
    let sIdx := ofBits ((p.2.drop 1).take (kLog p.1.length))
    let num := biasNum isHeis M edges.length t.1.1.1 t.1.1.2 t.1.2.1.1 t.1.2.1.2 t.1.2.2
    let den := biasDen isHeis M t.1.2.2
    p.2.getD 0 false && decide (sIdx * den < L * num)

/-- Classical function 3: `endpointFn isHeis (x, isV :: c :: r ++ padI)`. -/
def endpointFn (isHeis : Bool) (p : List Bool × List Bool) : Bool :=
  let t := parseRawTuple p.1
  let edges := rawEdges t.2
  let mode := classifyMode isHeis edges.length t.1.1.1 t.1.1.2 t.1.2.1.1 t.1.2.1.2 t.1.2.2
  let rest := p.2.drop 2
  let k := kLog p.1.length
  let rIdx := ofBits ((rest.take k).take (hLog p.1.length))
  let i := (rest.drop k).count true
  let e := edges.getD (min edges.length rIdx) (0, 0)
  decide (mode = 2) && (!(p.2.getD 1 false)) && decide (rIdx < edges.length) &&
    decide (i = if p.2.getD 0 false then e.2 else e.1)

private lemma computableInPolyTime_classifyMode_on_pair (isHeis : Bool) :
    ComputableInPolyTime (fun p : List Bool × List Bool =>
      let t := parseRawTuple p.1
      classifyMode isHeis (rawEdges t.2).length t.1.1.1 t.1.1.2 t.1.2.1.1 t.1.2.1.2 t.1.2.2)
      (encPair encBits encBits) encUnary := by
  let E := encPair encBits encBits
  have hx : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) E encBits :=
    ComputableInPolyTime.fst encBits encBits
  have ht : ComputableInPolyTime (fun p : List Bool × List Bool => parseRawTuple p.1) E encRawTuple :=
    computableInPolyTime_parseRawTuple.comp hx
  have hedges : ComputableInPolyTime (fun p : List Bool × List Bool => rawEdges (parseRawTuple p.1).2)
      E (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_rawEdges.comp ht.snd'
  have hE : ComputableInPolyTime (fun p : List Bool × List Bool => (rawEdges (parseRawTuple p.1).2).length)
      E encUnary := (ComputableInPolyTime.length (encPair encUnary encUnary)).comp hedges
  have haS : ComputableInPolyTime (fun p : List Bool × List Bool => (parseRawTuple p.1).1.1.1) E encBool :=
    ht.fst'.fst'.fst'
  have haN : ComputableInPolyTime (fun p : List Bool × List Bool => (parseRawTuple p.1).1.1.2) E encUnary :=
    ht.fst'.fst'.snd'
  have hbS : ComputableInPolyTime (fun p : List Bool × List Bool => (parseRawTuple p.1).1.2.1.1) E encBool :=
    ht.fst'.snd'.fst'.fst'
  have hbN : ComputableInPolyTime (fun p : List Bool × List Bool => (parseRawTuple p.1).1.2.1.2) E encUnary :=
    ht.fst'.snd'.fst'.snd'
  have hden : ComputableInPolyTime (fun p : List Bool × List Bool => (parseRawTuple p.1).1.2.2) E encUnary :=
    ht.fst'.snd'.snd'
  have hEd : ComputableInPolyTime (fun p : List Bool × List Bool =>
      (rawEdges (parseRawTuple p.1).2).length * (parseRawTuple p.1).1.2.2) E encUnary :=
    ComputableInPolyTime.unary_mul.comp (hE.prod hden)
  cases isHeis
  · have hc1 : ComputableInPolyTime (fun p : List Bool × List Bool =>
        ((parseRawTuple p.1).1.1.1 && decide (0 < (parseRawTuple p.1).1.1.2)) ||
        (parseRawTuple p.1).1.2.1.1) E encBool :=
      ComputableInPolyTime.bool_or.comp
        ((ComputableInPolyTime.bool_and.comp
          (haS.prod (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) haN))).prod hbS)
    have hc2 : ComputableInPolyTime (fun p : List Bool × List Bool =>
        decide ((rawEdges (parseRawTuple p.1).2).length * (parseRawTuple p.1).1.2.2 <
          (parseRawTuple p.1).1.2.1.2)) E encBool :=
      ComputableInPolyTime.unary_lt' hEd hbN
    exact (ComputableInPolyTime.ite' hc1 (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.ite' hc2 (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 2))).of_enc_eq
      fun p => congrArg encUnary (by simp [classifyMode])
  · have hc1 : ComputableInPolyTime (fun p : List Bool × List Bool =>
        !(parseRawTuple p.1).1.2.1.1 &&
        decide ((rawEdges (parseRawTuple p.1).2).length * (parseRawTuple p.1).1.2.2 <
          (parseRawTuple p.1).1.2.1.2)) E encBool :=
      ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_not.comp hbS).prod (ComputableInPolyTime.unary_lt' hEd hbN))
    have h3Ed : ComputableInPolyTime (fun p : List Bool × List Bool =>
        3 * ((rawEdges (parseRawTuple p.1).2).length * (parseRawTuple p.1).1.2.2)) E encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hEd)
    have hc2 : ComputableInPolyTime (fun p : List Bool × List Bool =>
        (parseRawTuple p.1).1.1.1 &&
        decide (3 * ((rawEdges (parseRawTuple p.1).2).length * (parseRawTuple p.1).1.2.2) <
          (parseRawTuple p.1).1.1.2)) E encBool :=
      ComputableInPolyTime.bool_and.comp (haS.prod (ComputableInPolyTime.unary_lt' h3Ed haN))
    exact (ComputableInPolyTime.ite' hc1 (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.ite' hc2 (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 2))).of_enc_eq
      fun p => congrArg encUnary (by simp [classifyMode, Nat.mul_assoc])

private lemma computableInPolyTime_eqUnary (k : ℕ) :
    ComputableInPolyTime (fun n : ℕ => decide (n = k)) encUnary encBool := by
  have : (fun n : ℕ => decide (n = k)) = (fun n : ℕ => decide (n ≤ k) && decide (k ≤ n)) := by
    funext n; by_cases h : n = k <;> simp [h] <;> omega
  rw [this]; fun_prop

/-- Polynomial-time computability of `doTestFn`. -/
theorem computableInPolyTime_doTestFn (isHeis : Bool) :
    ComputableInPolyTime (doTestFn isHeis) (encPair encBits encBits) encBool := by
  let E := encPair encBits encBits
  have hx : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) E encBits :=
    ComputableInPolyTime.fst encBits encBits
  have hy : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) E encBits :=
    ComputableInPolyTime.snd encBits encBits
  have hlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length) E encUnary :=
    ComputableInPolyTime.length_bits.comp hx
  have hh : ComputableInPolyTime (fun p : List Bool × List Bool => hLog p.1.length) E encUnary :=
    computableInPolyTime_hLog.comp hlen
  have ht : ComputableInPolyTime (fun p : List Bool × List Bool => parseRawTuple p.1) E encRawTuple :=
    computableInPolyTime_parseRawTuple.comp hx
  have hE : ComputableInPolyTime (fun p : List Bool × List Bool => (rawEdges (parseRawTuple p.1).2).length)
      E encUnary :=
    (ComputableInPolyTime.length (encPair encUnary encUnary)).comp (computableInPolyTime_rawEdges.comp ht.snd')
  have hmode := computableInPolyTime_classifyMode_on_pair isHeis
  have hm2 : ComputableInPolyTime (fun p : List Bool × List Bool =>
      decide (classifyMode isHeis (rawEdges (parseRawTuple p.1).2).length
        (parseRawTuple p.1).1.1.1 (parseRawTuple p.1).1.1.2
        (parseRawTuple p.1).1.2.1.1 (parseRawTuple p.1).1.2.1.2 (parseRawTuple p.1).1.2.2 = 2)) E encBool :=
    (computableInPolyTime_eqUnary 2).comp hmode
  have hc0 : ComputableInPolyTime (fun p : List Bool × List Bool => !(p.2.getD 0 false)) E encBool :=
    ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.bitsGetD false).comp (hy.prod (ComputableInPolyTime.const 0)))
  have hdrop1 : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.drop 1) E encBits :=
    ComputableInPolyTime.bitsDropWithInput hy (ComputableInPolyTime.const 1)
  have hrIdx : ComputableInPolyTime
      (fun p : List Bool × List Bool => ofBits ((p.2.drop 1).take (hLog p.1.length))) E encNat :=
    ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.bitsTakeWithInput hdrop1 hh)
  have hrlt := ComputableInPolyTime.binary_lt' hrIdx (ComputableInPolyTime.unary_to_binary.comp hE)
  exact (ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (hm2.prod hc0)).prod hrlt)).of_enc_eq fun p =>
    congrArg encBool (by rfl)

/-- Polynomial-time computability of `biasAccFn`. -/
theorem computableInPolyTime_biasAccFn (isHeis : Bool) :
    ComputableInPolyTime (biasAccFn isHeis) (encPair encBits encBits) encBool := by
  let E := encPair encBits encBits
  have hx : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) E encBits :=
    ComputableInPolyTime.fst encBits encBits
  have hy : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) E encBits :=
    ComputableInPolyTime.snd encBits encBits
  have hlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length) E encUnary :=
    ComputableInPolyTime.length_bits.comp hx
  have hh : ComputableInPolyTime (fun p : List Bool × List Bool => hLog p.1.length) E encUnary :=
    computableInPolyTime_hLog.comp hlen
  have hk : ComputableInPolyTime (fun p : List Bool × List Bool => kLog p.1.length) E encUnary :=
    computableInPolyTime_kLog.comp hlen
  have ht : ComputableInPolyTime (fun p : List Bool × List Bool => parseRawTuple p.1) E encRawTuple :=
    computableInPolyTime_parseRawTuple.comp hx
  have hE : ComputableInPolyTime (fun p : List Bool × List Bool => (rawEdges (parseRawTuple p.1).2).length)
      E encUnary :=
    (ComputableInPolyTime.length (encPair encUnary encUnary)).comp (computableInPolyTime_rawEdges.comp ht.snd')
  have haS : ComputableInPolyTime (fun p : List Bool × List Bool => (parseRawTuple p.1).1.1.1) E encBool :=
    ht.fst'.fst'.fst'
  have haNbin : ComputableInPolyTime (fun p : List Bool × List Bool => (parseRawTuple p.1).1.1.2) E encNat :=
    ComputableInPolyTime.unary_to_binary.comp ht.fst'.fst'.snd'
  have hbS : ComputableInPolyTime (fun p : List Bool × List Bool => (parseRawTuple p.1).1.2.1.1) E encBool :=
    ht.fst'.snd'.fst'.fst'
  have hbNbin : ComputableInPolyTime (fun p : List Bool × List Bool => (parseRawTuple p.1).1.2.1.2) E encNat :=
    ComputableInPolyTime.unary_to_binary.comp ht.fst'.snd'.fst'.snd'
  have hdenbin : ComputableInPolyTime (fun p : List Bool × List Bool => (parseRawTuple p.1).1.2.2) E encNat :=
    ComputableInPolyTime.unary_to_binary.comp ht.fst'.snd'.snd'
  have hEbin : ComputableInPolyTime (fun p : List Bool × List Bool => (rawEdges (parseRawTuple p.1).2).length)
      E encNat := ComputableInPolyTime.unary_to_binary.comp hE
  have hM : ComputableInPolyTime (fun p : List Bool × List Bool => 2 ^ hLog p.1.length) E encNat :=
    ComputableInPolyTime.binary_two_pow.comp hh
  have hL : ComputableInPolyTime (fun p : List Bool × List Bool => 2 ^ kLog p.1.length) E encNat :=
    ComputableInPolyTime.binary_two_pow.comp hk
  have hdrop1 : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.drop 1) E encBits :=
    ComputableInPolyTime.bitsDropWithInput hy (ComputableInPolyTime.const 1)
  have hsIdx : ComputableInPolyTime
      (fun p : List Bool × List Bool => ofBits ((p.2.drop 1).take (kLog p.1.length))) E encNat :=
    ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.bitsTakeWithInput hdrop1 hk)
  have hEd : ComputableInPolyTime (fun p : List Bool × List Bool =>
      (rawEdges (parseRawTuple p.1).2).length * (parseRawTuple p.1).1.2.2) E encNat :=
    ComputableInPolyTime.binary_mul' hEbin hdenbin
  have hMd : ComputableInPolyTime (fun p : List Bool × List Bool =>
      2 ^ hLog p.1.length * (parseRawTuple p.1).1.2.2) E encNat :=
    ComputableInPolyTime.binary_mul' hM hdenbin
  have hnum : ComputableInPolyTime (fun p : List Bool × List Bool =>
      biasNum isHeis (2 ^ hLog p.1.length) (rawEdges (parseRawTuple p.1).2).length
        (parseRawTuple p.1).1.1.1 (parseRawTuple p.1).1.1.2
        (parseRawTuple p.1).1.2.1.1 (parseRawTuple p.1).1.2.1.2 (parseRawTuple p.1).1.2.2) E encNat := by
    cases isHeis
    · have h2Md := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hMd
      have hab := ComputableInPolyTime.binary_add' haNbin hbNbin
      exact (ComputableInPolyTime.binary_sub' h2Md hab).of_enc_eq fun p =>
        congrArg encNat (by simp [biasNum, Nat.mul_assoc])
    · have h8Md := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 8) hMd
      have ha' := ComputableInPolyTime.ite' hbS
        (ComputableInPolyTime.binary_add' hEd hbNbin)
        (ComputableInPolyTime.binary_sub' hEd hbNbin)
      have hb' := ComputableInPolyTime.ite' haS
        (ComputableInPolyTime.binary_add' hEd haNbin)
        (ComputableInPolyTime.binary_sub' hEd haNbin)
      exact (ComputableInPolyTime.binary_sub' h8Md (ComputableInPolyTime.binary_add' ha' hb')).of_enc_eq
        fun p => congrArg encNat (by simp [biasNum, Nat.mul_assoc])
  have hden' : ComputableInPolyTime (fun p : List Bool × List Bool =>
      biasDen isHeis (2 ^ hLog p.1.length) (parseRawTuple p.1).1.2.2) E encNat := by
    cases isHeis
    · exact (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hMd).of_enc_eq
        fun p => congrArg encNat (by simp [biasDen, Nat.mul_assoc])
    · exact (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 8) hMd).of_enc_eq
        fun p => congrArg encNat (by simp [biasDen, Nat.mul_assoc])
  have hc0 : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.getD 0 false) E encBool :=
    (ComputableInPolyTime.bitsGetD false).comp (hy.prod (ComputableInPolyTime.const 0))
  have hlt := ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.binary_mul' hsIdx hden')
    (ComputableInPolyTime.binary_mul' hL hnum)
  have hcmp := ComputableInPolyTime.bool_and.comp (hc0.prod hlt)
  have hmode := computableInPolyTime_classifyMode_on_pair isHeis
  have hall := ComputableInPolyTime.ite' ((computableInPolyTime_eqUnary 1).comp hmode)
    (ComputableInPolyTime.const true)
    (ComputableInPolyTime.ite' ((computableInPolyTime_eqUnary 0).comp hmode)
      (ComputableInPolyTime.const false) hcmp)
  refine hall.of_enc_eq fun p => congrArg encBool ?_
  simp only [biasAccFn, Function.comp_apply, decide_eq_true_eq]

/-- Polynomial-time computability of `endpointFn`. -/
theorem computableInPolyTime_endpointFn (isHeis : Bool) :
    ComputableInPolyTime (endpointFn isHeis) (encPair encBits encBits) encBool := by
  let E := encPair encBits encBits
  have hx : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) E encBits :=
    ComputableInPolyTime.fst encBits encBits
  have hy : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) E encBits :=
    ComputableInPolyTime.snd encBits encBits
  have hlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length) E encUnary :=
    ComputableInPolyTime.length_bits.comp hx
  have hh : ComputableInPolyTime (fun p : List Bool × List Bool => hLog p.1.length) E encUnary :=
    computableInPolyTime_hLog.comp hlen
  have hk : ComputableInPolyTime (fun p : List Bool × List Bool => kLog p.1.length) E encUnary :=
    computableInPolyTime_kLog.comp hlen
  have ht : ComputableInPolyTime (fun p : List Bool × List Bool => parseRawTuple p.1) E encRawTuple :=
    computableInPolyTime_parseRawTuple.comp hx
  have hedges : ComputableInPolyTime (fun p : List Bool × List Bool => rawEdges (parseRawTuple p.1).2)
      E (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_rawEdges.comp ht.snd'
  have hE : ComputableInPolyTime (fun p : List Bool × List Bool => (rawEdges (parseRawTuple p.1).2).length)
      E encUnary :=
    (ComputableInPolyTime.length (encPair encUnary encUnary)).comp hedges
  have hmode := computableInPolyTime_classifyMode_on_pair isHeis
  have hm2 := (computableInPolyTime_eqUnary 2).comp hmode
  have hisV : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.getD 0 false) E encBool :=
    (ComputableInPolyTime.bitsGetD false).comp (hy.prod (ComputableInPolyTime.const 0))
  have hnc : ComputableInPolyTime (fun p : List Bool × List Bool => !(p.2.getD 1 false)) E encBool :=
    ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.bitsGetD false).comp (hy.prod (ComputableInPolyTime.const 1)))
  have hrest : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.drop 2) E encBits :=
    ComputableInPolyTime.bitsDropWithInput hy (ComputableInPolyTime.const 2)
  have hr : ComputableInPolyTime (fun p : List Bool × List Bool => (p.2.drop 2).take (kLog p.1.length))
      E encBits := ComputableInPolyTime.bitsTakeWithInput hrest hk
  have hpadI : ComputableInPolyTime (fun p : List Bool × List Bool => (p.2.drop 2).drop (kLog p.1.length))
      E encBits := ComputableInPolyTime.bitsDropWithInput hrest hk
  have hi : ComputableInPolyTime
      (fun p : List Bool × List Bool => ((p.2.drop 2).drop (kLog p.1.length)).count true) E encUnary := by
    have hcount : ComputableInPolyTime (fun l : List Bool => l.count true) encBits encUnary := by
      have : (fun l : List Bool => l.count true) = (fun l : List Bool => (l.filter fun b => b).length) := by
        funext l; induction l with
        | nil => simp
        | cons b l ih => cases b <;> simp [ih]
      rw [this]; fun_prop
    exact hcount.comp hpadI
  have hrIdx : ComputableInPolyTime
      (fun p : List Bool × List Bool => ofBits (((p.2.drop 2).take (kLog p.1.length)).take (hLog p.1.length)))
      E encNat :=
    ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.bitsTakeWithInput hr hh)
  have hidxU := ComputableInPolyTime.binary_min_unary' hE hrIdx
  have he := (computableInPolyTime_listGetD (encPair encUnary encUnary) (0, 0)).comp (hedges.prod hidxU)
  have htarget := ComputableInPolyTime.ite' hisV he.snd' he.fst'
  have hrlt := ComputableInPolyTime.binary_lt' hrIdx (ComputableInPolyTime.unary_to_binary.comp hE)
  have hEqU : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.1 = q.2))
      (encPair encUnary encUnary) encBool := by
    have : (fun q : ℕ × ℕ => decide (q.1 = q.2)) =
        (fun q : ℕ × ℕ => decide (q.1 ≤ q.2) && decide (q.2 ≤ q.1)) := by
      funext q; by_cases h : q.1 = q.2 <;> simp [h] <;> omega
    rw [this]; fun_prop
  have hieq := hEqU.comp (hi.prod htarget)
  exact (ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hm2.prod hnc)).prod hrlt)).prod hieq)).of_enc_eq
    fun p => congrArg encBool (by rfl)

end ClassicalPredicates

end QMC.QMA.CslibMembership
