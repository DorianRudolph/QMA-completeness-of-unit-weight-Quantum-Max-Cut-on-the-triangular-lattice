import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import QMC.DiamondWires.SingleWire
import QMC.DiamondWires.Section6Core

/-!
# Section 5.4 of the paper: Singlet–Triplet Splitting & `Sec6Params` Bridge

This file formalizes Section 5.4:
1. **Open-chain thermal & rotation-defect bounds** (`openChain_thermal_and_rot_bounds`):
   combines `TransferParity.openChain_normalized_trace_and_rot` with
   `OpenChainGap.uniform_open_chain_gap`, `StarJoining.openChain_ground_singlet`, and
   `StarJoining.chainRotX_fix_singlet` to bound the open-chain rotation defect by
   `2 * exp(-g_ch * (t - 3 * m))` with ZERO `12^m` entropy factor.
2. **Exact asymptotic `starEnergyOffset` identities**:
   - `starEnergyOffset h (.block d _ _) true = d * bulkEnergy h`,
   - `starEnergyOffset h (.block d _ _) false = openChainGroundEnergy d + 2 * boundaryEnergy h`,
   - `starEnergyOffset h (.qubit d _ _) false = d * boundaryEnergy h`.
3. **Detached partition functions & Eq. `eq:signal-scale`** (`expRZ_empty_eq_mul_openPartFn`,
   `expPZ_empty_eq_mul_openPartFn`, `norm_F_R_eq_signal_scale`, `norm_F_P_eq_signal_scale`,
   `norm_F_P_univ_ge_of_flip`).
4. **All-on Experiment `R` identity & Pair `networkEnergyOffset` identity**:
   - `norm_F_R_all_on_eq`: `‖F_R(..., fun _ => true)‖ = 2 * ρ⁻¹^m * wM h B (m + d) _`,
   - `networkEnergyOffset_pairStarNetwork_eq_E_ref_P` and `pair_groundEnergy_near_E_ref_P`.
5. **Main Exports**:
   - `single_wire_coupling` (Section 5.4): exact sign
     `(-1)^m (E_t - E_s) > 0` and magnitude `ρ^m e^{-C_sw √L} ≤ |E_t - E_s| ≤ ρ^m e^{C_sw √L}`,
     uniform in `d1, d2 ∈ {1, 2, 3}`, `m ∈ [L, 2 L]`, `halfLen ∈ [L / 3, 2 L]`.
   - `odd_rate_agree_B_2B`: agreement of `ρ(B)^k` and `ρ(2 B)^k` up to `exp(C_agree * √L)`
     for all `k ≤ 4 L` by comparing against the same isolated pair splitting `|E_t - E_s|`.
   - `exists_signed_pairCouplingHyp_of_hyp` & `exists_sec6Params_and_signed_pairCouplingHyp`:
     direct adapters producing `Section6Core.Sec6Params` and `Section6Core.PairCouplingHyp`
     with exact parity signs for `DWBridgeOfPair.dwAnalyticalBridge_of_signedPair`.

- ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace QMC.DiamondWires.SingleWireCoupling

noncomputable section

open Matrix BigOperators Finset Filter Topology
open QMC.DiamondWires QMC.DiamondWires.OpenChainGap QMC.DiamondWires.TransferBuffer
open QMC.DiamondWires.DWEvalPure QMC.DiamondWires.WireTrotter
open QMC.DiamondWires.SingleWire QMC.DiamondWires.Section6Core
open scoped ComplexOrder Kronecker

/-! ## Section 1: Open-Chain Thermal & Rotation-Defect Bounds -/

section OpenChainRotBounds

private lemma cellRotX_star_eq_loop : StarJoining.cellRotX = LoopExpansion.cellRotX := by
  have hhalf : StarJoining.rotXHalf = Complex.I • LoopExpansion.pauli2 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [StarJoining.rotXHalf, LoopExpansion.pauli2, Matrix.smul_apply]
  have hone : StarJoining.rotXOne = LoopExpansion.spin1RotX := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [StarJoining.rotXOne, LoopExpansion.spin1RotX]
  simp only [StarJoining.cellRotX, LoopExpansion.cellRotX, hhalf, hone]

private lemma chainRotX_eq_chainGlobalRot (m : ℕ) :
    StarJoining.chainRotX m = LoopExpansion.chainGlobalRot m := by
  ext r c
  simp only [StarJoining.chainRotX, chainKron, LoopExpansion.chainGlobalRot,
    Matrix.of_apply, cellRotX_star_eq_loop]

/-- Spectral trace identity for `(U * hermExp hA t).trace.re`: equals
    `∑ i, (star (v_i) ⬝ᵥ (U *ᵥ v_i)).re * exp(-t * λ_i)` for Hermitian `A` and any `U`. -/
private lemma trace_mul_hermExp_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (U : Matrix ι ι ℂ) (t : ℝ) :
    (U * hermExp hA t).trace =
      ∑ i : ι, (star (fun k => (hA.eigenvectorUnitary : Matrix ι ι ℂ) k i) ⬝ᵥ
          (U *ᵥ (fun k => (hA.eigenvectorUnitary : Matrix ι ι ℂ) k i))) *
        ((Real.exp (-t * hA.eigenvalues i) : ℝ) : ℂ) := by
  unfold hermExp hermFunGen
  set V : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((Real.exp (-t * hA.eigenvalues i) : ℝ) : ℂ))
  have htr : (U * (V * D * Vᴴ)).trace = ((Vᴴ * U * V) * D).trace := by
    calc (U * (V * D * Vᴴ)).trace
        = ((U * V * D) * Vᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Vᴴ * (U * V * D)).trace := Matrix.trace_mul_comm _ _
      _ = ((Vᴴ * U * V) * D).trace := by simp only [Matrix.mul_assoc]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, D, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    congr 1
    simp only [dotProduct, mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · intro j _ hji; simp [hji]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- For a Hermitian involution `U` (`Uᴴ = U`, `U * U = 1`) and unit vector `v`,
    `|(star v ⬝ᵥ (U *ᵥ v)).re| ≤ 1`. -/
private lemma abs_re_dot_involution_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hUh : U.IsHermitian) (hU2 : U * U = 1)
    {v : ι → ℂ} (hv : star v ⬝ᵥ v = 1) :
    |(star v ⬝ᵥ (U *ᵥ v)).re| ≤ 1 := by
  have hquad : ∀ s : ℝ, s = 1 ∨ s = -1 →
      0 ≤ (star (v - ((s : ℝ) : ℂ) • (U *ᵥ v)) ⬝ᵥ (v - ((s : ℝ) : ℂ) • (U *ᵥ v))).re := by
    intro s _
    rw [normSqG_eq_dotProduct_re]
    exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hUv : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = 1 := by
    rw [star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hUh.eq, hU2,
      Matrix.one_mulVec, hv]
  have hsym : star (U *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ (U *ᵥ v) := by
    rw [star_mulVec, ← Matrix.dotProduct_mulVec, hUh.eq]
  have hexp : ∀ s : ℝ, (star (v - ((s : ℝ) : ℂ) • (U *ᵥ v)) ⬝ᵥ
      (v - ((s : ℝ) : ℂ) • (U *ᵥ v))).re =
      1 + s ^ 2 - 2 * s * (star v ⬝ᵥ (U *ᵥ v)).re := fun s => by
    have hstar : star (v - ((s : ℝ) : ℂ) • (U *ᵥ v)) = star v - ((s : ℝ) : ℂ) • star (U *ᵥ v) := by
      ext i; simp [Pi.star_apply, Complex.conj_ofReal]
    rw [hstar, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, hv, hUv, hsym]
    simp only [smul_eq_mul, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have h1 := hquad 1 (Or.inl rfl)
  have h2 := hquad (-1) (Or.inr rfl)
  rw [hexp 1] at h1
  rw [hexp (-1)] at h2
  exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩

/-- **Open-Chain Thermal & Rotation-Defect Bounds**:
    Using `OpenChainGap.uniform_open_chain_gap`, `StarJoining.openChain_ground_singlet`,
    `StarJoining.chainRotX_fix_singlet`, and `TransferParity.openChain_normalized_trace_and_rot`,
    bounds `openPartFn` and the rotation defect `1 - Re Tr(U_X e^{-t B_m}) / Y_m(t)` with
    ZERO `12^m` entropy factor for `m ≥ 4, t ≥ 3 m`, and uniformly for `d ∈ {1, 2}, t ≥ 0`. -/
lemma openChain_thermal_and_rot_bounds (h_base : BaseTraceHyp) :
    ∃ g_ch : ℝ, 0 < g_ch ∧
      (∀ {m : ℕ}, 4 ≤ m → ∀ {t : ℝ}, 3 * (m : ℝ) ≤ t →
        let E₀ := openChainGroundEnergy m
        Real.exp (-t * E₀) ≤ openPartFn m t ∧
        openPartFn m t ≤ Real.exp (-t * E₀) * (1 + Real.exp (-g_ch * (t - 3 * (m : ℝ)))) ∧
        1 - (LoopExpansion.chainGlobalRot m *
            NormedSpace.exp (((-t : ℝ) : ℂ) • openChainHam m)).trace.re / openPartFn m t ≤
          2 * Real.exp (-g_ch * (t - 3 * (m : ℝ)))) ∧
      (∀ {d : ℕ}, 1 ≤ d → d ≤ 2 → ∀ {t : ℝ}, 0 ≤ t →
        let E₀ := openChainGroundEnergy d
        Real.exp (-t * E₀) ≤ openPartFn d t ∧
        openPartFn d t ≤ Real.exp (-t * E₀) * (1 + 144 * Real.exp (-g_ch * t))) := by
  obtain ⟨g_ch, hg_ch, hgap_all⟩ := OpenChainGap.uniform_open_chain_gap h_base
  -- Common spectral decomposition for any `m ≥ 1`: unique ground index `i₀`, gap `≥ g_ch`, `U_X v_{i₀} = v_{i₀}`
  have hspec : ∀ {m : ℕ}, 1 ≤ m →
      let hO := openChainHam_isHermitian m
      let E₀ := openChainGroundEnergy m
      ∃ i₀ : ChainIdx m,
        hO.eigenvalues i₀ = E₀ ∧
        (∀ i : ChainIdx m, i ≠ i₀ → E₀ + g_ch ≤ hO.eigenvalues i) ∧
        ∀ t : ℝ,
          Real.exp (-t * E₀) ≤ openPartFn m t ∧
          openPartFn m t = Real.exp (-t * E₀) +
            ∑ i ∈ Finset.univ.erase i₀, Real.exp (-t * hO.eigenvalues i) ∧
          openPartFn m t -
            (LoopExpansion.chainGlobalRot m *
              NormedSpace.exp (((-t : ℝ) : ℂ) • openChainHam m)).trace.re ≤
            2 * ∑ i ∈ Finset.univ.erase i₀, Real.exp (-t * hO.eigenvalues i) := by
    intro m hm hO E₀
    have hg_m : g_ch ≤ openChainGap m := hgap_all m hm
    obtain ⟨ψ, hψ_n, hψ_H, hψ_gap, _, _, hψ_spin⟩ := StarJoining.openChain_ground_singlet m hm
    have hψ_rot : LoopExpansion.chainGlobalRot m *ᵥ ψ = ψ := by
      rw [← chainRotX_eq_chainGlobalRot m]
      exact StarJoining.chainRotX_fix_singlet m ψ (hψ_spin 0)
    have hE₀_eq : hermGroundEnergy hO = E₀ := hermGroundEnergy_openChainHam m
    have hcard : 2 ≤ Fintype.card (ChainIdx m) := two_le_card_chainIdx hm
    let e := StarJoining.sortedEigEquiv hO
    let i₀ : ChainIdx m := e ⟨0, by omega⟩
    have hi₀_eq : hO.eigenvalues i₀ = E₀ := by
      rw [← hE₀_eq]; exact StarJoining.sortedEig_zero hO
    have hgap_i : ∀ i : ChainIdx m, i ≠ i₀ → E₀ + g_ch ≤ hO.eigenvalues i := by
      intro i hi
      let k : Fin (Fintype.card (ChainIdx m)) := e.symm i
      have hk_ne : k ≠ ⟨0, by omega⟩ := fun h => hi (by
        have := congrArg e h; simpa [k, i₀] using this)
      have hk1 : (⟨1, hcard⟩ : Fin (Fintype.card (ChainIdx m))) ≤ k := by
        change 1 ≤ k.val; have : k.val ≠ 0 := fun h => hk_ne (Fin.ext h); omega
      have hmono := StarJoining.sortedEig_monotone hO hk1
      have hgap_def : openChainGap m = StarJoining.sortedEig hO ⟨1, hcard⟩ - StarJoining.sortedEig hO ⟨0, by omega⟩ := by
        unfold openChainGap openChainSortedEig StarJoining.sortedEig
        rw [dite_eq_left hcard]; rfl
      have h0 := StarJoining.sortedEig_zero hO
      have heik : hO.eigenvalues i = StarJoining.sortedEig hO k := by
        change hO.eigenvalues i = hO.eigenvalues (e k)
        rw [Equiv.apply_symm_apply]
      rw [heik]
      linarith only [hg_m, hgap_def, h0, hE₀_eq, hmono]
    -- Show eigenvector `v_{i₀}` is a scalar multiple of `ψ`, hence fixed by `chainGlobalRot m`
    let U := (hO.eigenvectorUnitary : Matrix (ChainIdx m) (ChainIdx m) ℂ)
    let v : ChainIdx m → (ChainIdx m → ℂ) := fun i k => U k i
    have hv_orth : ∀ i j : ChainIdx m, star (v i) ⬝ᵥ v j = if i = j then 1 else 0 := fun i j => by
      have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hO.eigenvectorUnitary
      have hij := congr_fun (congr_fun hUU i) j
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, dotProduct, v] using hij
    have hv_eig : ∀ i : ChainIdx m, openChainHam m *ᵥ v i = ((hO.eigenvalues i : ℝ) : ℂ) • v i := fun i => by
      have hspec_m : openChainHam m * U = U * Matrix.diagonal (fun j => ((hO.eigenvalues j : ℝ) : ℂ)) := by
        have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hO.eigenvectorUnitary
        calc openChainHam m * U
            = (U * Matrix.diagonal (fun j => ((hO.eigenvalues j : ℝ) : ℂ)) * Uᴴ) * U :=
                congrArg (· * U) (herm_spectral_decomp hO)
          _ = U * Matrix.diagonal (fun j => ((hO.eigenvalues j : ℝ) : ℂ)) * (Uᴴ * U) := by
                simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun j => ((hO.eigenvalues j : ℝ) : ℂ)) := by
                rw [hUU, Matrix.mul_one]
      ext k
      have hk := congr_fun (congr_fun hspec_m k) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, v, Matrix.diagonal_apply, mul_comm] using hk
    have hv0_rot : (star (v i₀) ⬝ᵥ (LoopExpansion.chainGlobalRot m *ᵥ v i₀)).re = 1 := by
      let c : ℂ := star ψ ⬝ᵥ v i₀
      let w : ChainIdx m → ℂ := v i₀ - c • ψ
      have hw_orth : star ψ ⬝ᵥ w = 0 := by
        have hψ1 : star ψ ⬝ᵥ ψ = 1 := by
          have h := normSqG_eq_dotProduct_re ψ; rw [hψ_n] at h
          apply Complex.ext
          · simpa using h
          · simp [dotProduct, Complex.mul_im, mul_comm]
        dsimp only [w, c]
        rw [dotProduct_sub, dotProduct_smul, hψ1, smul_eq_mul, mul_one, sub_self]
      have hw_H : openChainHam m *ᵥ w = ((E₀ : ℝ) : ℂ) • w := by
        dsimp only [w]
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hv_eig i₀, hi₀_eq, hψ_H, smul_sub, smul_comm]
      have hw_zero : normSqG w = 0 := by
        have hgap_w := hψ_gap w hw_orth
        have hray_w : rayleighG (openChainHam m) w = E₀ * normSqG w := by
          unfold rayleighG
          rw [hw_H, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, ← normSqG_eq_dotProduct_re]
        rw [hray_w] at hgap_w
        have hnn : 0 ≤ normSqG w := Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
        nlinarith only [hgap_w, hg_m, hg_ch, hnn]
      have hv0_eq : v i₀ = c • ψ := by
        ext k
        have h0 : Complex.normSq (w k) = 0 :=
          le_antisymm (le_trans (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (w j))
            (Finset.mem_univ k)) (le_of_eq hw_zero)) (Complex.normSq_nonneg _)
        have hwk : w k = 0 := Complex.normSq_eq_zero.mp h0
        exact sub_eq_zero.mp hwk
      rw [hv0_eq, Matrix.mulVec_smul, hψ_rot, ← hv0_eq, hv_orth i₀ i₀]
      simp
    refine ⟨i₀, hi₀_eq, hgap_i, fun t => ?_⟩
    have hZ_sum : openPartFn m t = ∑ i : ChainIdx m, Real.exp (-t * hO.eigenvalues i) := by
      rw [openPartFn_eq_partFn m t, partFn_eq_trace_re hO t, hermExp, hermFunGen_trace]
      rw [← Complex.ofReal_sum, Complex.ofReal_re]
    have hZ_split : openPartFn m t =
        Real.exp (-t * E₀) + ∑ i ∈ Finset.univ.erase i₀, Real.exp (-t * hO.eigenvalues i) := by
      rw [hZ_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi₀_eq]
    have hZ_ge : Real.exp (-t * E₀) ≤ openPartFn m t := by
      rw [hZ_split]
      linarith only [Finset.sum_nonneg (s := Finset.univ.erase i₀)
        (fun i _ => (Real.exp_pos (-t * hO.eigenvalues i)).le)]
    have hR_sum : (LoopExpansion.chainGlobalRot m *
          NormedSpace.exp (((-t : ℝ) : ℂ) • openChainHam m)).trace.re =
        ∑ i : ChainIdx m, (star (v i) ⬝ᵥ (LoopExpansion.chainGlobalRot m *ᵥ v i)).re *
          Real.exp (-t * hO.eigenvalues i) := by
      rw [Complex.ofReal_neg, ← hermExp_eq_matrix_exp hO t, trace_mul_hermExp_eq_sum hO _ t]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rfl
    have hdiff : openPartFn m t -
          (LoopExpansion.chainGlobalRot m *
            NormedSpace.exp (((-t : ℝ) : ℂ) • openChainHam m)).trace.re ≤
        2 * ∑ i ∈ Finset.univ.erase i₀, Real.exp (-t * hO.eigenvalues i) := by
      rw [hZ_sum, hR_sum, ← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hv0_rot, one_mul, sub_self,
        zero_add, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hbd := abs_re_dot_involution_le_one (TransferParity.chainGlobalRot_isHermitian m)
        (TransferParity.chainGlobalRot_mul_self m) (by simpa using hv_orth i i)
      have hlo : -1 ≤ (star (v i) ⬝ᵥ (LoopExpansion.chainGlobalRot m *ᵥ v i)).re := (abs_le.mp hbd).1
      nlinarith only [hlo, Real.exp_pos (-t * hO.eigenvalues i)]
    exact ⟨hZ_ge, hZ_split, hdiff⟩
  refine ⟨g_ch, hg_ch, ?_, ?_⟩
  · intro m hm4 t ht E₀
    obtain ⟨i₀, _, hgap_i, htr⟩ := hspec (by omega : 1 ≤ m)
    obtain ⟨hZ_ge, hZ_split, hdiff⟩ := htr t
    have htr0 := (htr (3 * (m : ℝ))).2.1
    have hnorm0 := (TransferParity.openChain_normalized_trace_and_rot h_base hm4 (le_refl (3 * (m : ℝ)))).1
    rw [hermGroundEnergy_openChainHam m] at hnorm0
    have htail0 : ∑ i ∈ Finset.univ.erase i₀,
        Real.exp (-(3 * (m : ℝ)) * ((openChainHam_isHermitian m).eigenvalues i - E₀)) ≤ 1 := by
      have h1 : Real.exp ((3 * (m : ℝ)) * E₀) * openPartFn m (3 * (m : ℝ)) ≤ 2 := by
        have hhi := (abs_le.mp hnorm0).2
        have hexp1 : Real.exp (-(c_rate h_base / 2) * (m : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith only [c_rate_pos h_base, Nat.cast_nonneg (α := ℝ) m])
        linarith only [hhi, hexp1]
      have hmul : Real.exp ((3 * (m : ℝ)) * E₀) * openPartFn m (3 * (m : ℝ)) =
          1 + ∑ i ∈ Finset.univ.erase i₀,
            Real.exp (-(3 * (m : ℝ)) * ((openChainHam_isHermitian m).eigenvalues i - E₀)) := by
        rw [htr0, mul_add, ← Real.exp_add, show (3 * (m : ℝ)) * E₀ + -(3 * (m : ℝ)) * E₀ = 0 by ring,
          Real.exp_zero, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Real.exp_add]; congr 1; ring
      linarith only [h1, hmul]
    have htail_t : ∑ i ∈ Finset.univ.erase i₀,
        Real.exp (-t * (openChainHam_isHermitian m).eigenvalues i) ≤
        Real.exp (-t * E₀) * Real.exp (-g_ch * (t - 3 * (m : ℝ))) := by
      have hterm : ∀ i ∈ Finset.univ.erase i₀,
          Real.exp (-t * (openChainHam_isHermitian m).eigenvalues i) ≤
            Real.exp (-t * E₀) * Real.exp (-g_ch * (t - 3 * (m : ℝ))) *
              Real.exp (-(3 * (m : ℝ)) * ((openChainHam_isHermitian m).eigenvalues i - E₀)) := by
        intro i hi
        have hgi : g_ch ≤ (openChainHam_isHermitian m).eigenvalues i - E₀ := by
          have := hgap_i i (Finset.ne_of_mem_erase hi); linarith only [this]
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hdt : 0 ≤ t - 3 * (m : ℝ) := by linarith only [ht]
        nlinarith only [hgi, hdt]
      calc ∑ i ∈ Finset.univ.erase i₀, Real.exp (-t * (openChainHam_isHermitian m).eigenvalues i)
          ≤ ∑ i ∈ Finset.univ.erase i₀,
              Real.exp (-t * E₀) * Real.exp (-g_ch * (t - 3 * (m : ℝ))) *
                Real.exp (-(3 * (m : ℝ)) * ((openChainHam_isHermitian m).eigenvalues i - E₀)) :=
            Finset.sum_le_sum hterm
        _ = Real.exp (-t * E₀) * Real.exp (-g_ch * (t - 3 * (m : ℝ))) *
              ∑ i ∈ Finset.univ.erase i₀,
                Real.exp (-(3 * (m : ℝ)) * ((openChainHam_isHermitian m).eigenvalues i - E₀)) := by
            rw [← Finset.mul_sum]
        _ ≤ Real.exp (-t * E₀) * Real.exp (-g_ch * (t - 3 * (m : ℝ))) * 1 :=
            mul_le_mul_of_nonneg_left htail0 (by positivity)
        _ = Real.exp (-t * E₀) * Real.exp (-g_ch * (t - 3 * (m : ℝ))) := mul_one _
    have hZ_ub : openPartFn m t ≤ Real.exp (-t * E₀) * (1 + Real.exp (-g_ch * (t - 3 * (m : ℝ)))) := by
      rw [hZ_split]; linarith only [htail_t]
    have hZ_pos : 0 < openPartFn m t := lt_of_lt_of_le (Real.exp_pos _) hZ_ge
    have hrot_def : 1 - (LoopExpansion.chainGlobalRot m *
          NormedSpace.exp (((-t : ℝ) : ℂ) • openChainHam m)).trace.re / openPartFn m t ≤
        2 * Real.exp (-g_ch * (t - 3 * (m : ℝ))) := by
      rw [one_sub_div hZ_pos.ne', div_le_iff₀ hZ_pos]
      calc openPartFn m t - (LoopExpansion.chainGlobalRot m *
              NormedSpace.exp (((-t : ℝ) : ℂ) • openChainHam m)).trace.re
          ≤ 2 * ∑ i ∈ Finset.univ.erase i₀, Real.exp (-t * (openChainHam_isHermitian m).eigenvalues i) := hdiff
        _ ≤ 2 * (Real.exp (-t * E₀) * Real.exp (-g_ch * (t - 3 * (m : ℝ)))) :=
            mul_le_mul_of_nonneg_left htail_t (by norm_num)
        _ = 2 * Real.exp (-g_ch * (t - 3 * (m : ℝ))) * Real.exp (-t * E₀) := by ring
        _ ≤ 2 * Real.exp (-g_ch * (t - 3 * (m : ℝ))) * openPartFn m t :=
            mul_le_mul_of_nonneg_left hZ_ge (by positivity)
    exact ⟨hZ_ge, hZ_ub, hrot_def⟩
  · intro d hd1 hd2 t ht E₀
    obtain ⟨i₀, _, hgap_i, htr⟩ := hspec hd1
    obtain ⟨hZ_ge, hZ_split, _⟩ := htr t
    have htail : ∑ i ∈ Finset.univ.erase i₀, Real.exp (-t * (openChainHam_isHermitian d).eigenvalues i) ≤
        Real.exp (-t * E₀) * (144 * Real.exp (-g_ch * t)) := by
      have hterm : ∀ i ∈ Finset.univ.erase i₀,
          Real.exp (-t * (openChainHam_isHermitian d).eigenvalues i) ≤
            Real.exp (-t * E₀) * Real.exp (-g_ch * t) := by
        intro i hi
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have := hgap_i i (Finset.ne_of_mem_erase hi)
        nlinarith only [this, ht]
      have hcard_le : ((Finset.univ.erase i₀).card : ℝ) ≤ 144 := by
        have h1 : (Finset.univ.erase i₀).card ≤ Fintype.card (ChainIdx d) := Finset.card_erase_le
        rw [card_chainIdx d] at h1
        have h2 : 12 ^ d ≤ 144 := by
          have : d = 1 ∨ d = 2 := by omega
          rcases this with rfl | rfl <;> norm_num
        exact_mod_cast le_trans h1 h2
      calc ∑ i ∈ Finset.univ.erase i₀, Real.exp (-t * (openChainHam_isHermitian d).eigenvalues i)
          ≤ ∑ _i ∈ Finset.univ.erase i₀, Real.exp (-t * E₀) * Real.exp (-g_ch * t) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.univ.erase i₀).card : ℝ) * (Real.exp (-t * E₀) * Real.exp (-g_ch * t)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 144 * (Real.exp (-t * E₀) * Real.exp (-g_ch * t)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = Real.exp (-t * E₀) * (144 * Real.exp (-g_ch * t)) := by ring
    exact ⟨hZ_ge, by rw [hZ_split]; linarith only [htail]⟩

end OpenChainRotBounds

/-! ## Section 2: Exact `starEnergyOffset` Identities -/

section StarOffsetIdentities

private lemma tendsto_exp_neg_two_pow {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.exp (-c * ((2 ^ n : ℕ) : ℝ))) atTop (nhds 0) := by
  have hpow : Tendsto (fun n : ℕ => ((2 ^ n : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
      tendsto_natCast_atTop_atTop
  exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith only [hc]) hpow)

lemma starEnergyOffset_block_true (h_base : BaseTraceHyp) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) :
    StarJoining.starEnergyOffset h_base (.block d hd1 hd2) true = (d : ℝ) * bulkEnergy h_base := by
  obtain ⟨_, _, _, _, _, hconv⟩ := StarJoining.starOffsetSeq_exp_converge h_base
  have h1 := (hconv (.block d hd1 hd2) true).1
  obtain ⟨C_b, c_b, hCb, hcb, hasymp⟩ := TransferBuffer.openChainGroundEnergy_asymp h_base
  have h2 : Tendsto (StarJoining.starOffsetSeq h_base (.block d hd1 hd2) true) atTop
      (nhds ((d : ℝ) * bulkEnergy h_base)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim0 : Tendsto (fun n : ℕ => C_b * Real.exp (-c_b * ((2 ^ n : ℕ) : ℝ))) atTop (nhds 0) := by
      have h := (tendsto_exp_neg_two_pow hcb).const_mul C_b
      rwa [mul_zero] at h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim0
    have h2n1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hre := StarJoining.blockStarChainEquiv_reindex_starHam hd1 hd2
      (fun _ => 2 ^ n) (fun _ => Nat.one_le_two_pow)
    have hE : hermGroundEnergy (StarJoining.starHam_isHermitian (.block d hd1 hd2) true
          (fun _ => 2 ^ n) (fun _ => Nat.one_le_two_pow)) =
        openChainGroundEnergy (2 ^ n + d + 2 ^ n) := by
      rw [← hermGroundEnergy_openChainHam,
        ← StarJoining.hermGroundEnergy_reindex (StarJoining.blockStarChainEquiv hd1 hd2 (fun _ => 2 ^ n))]
      exact hermGroundEnergy_congr _ _ hre
    have hdeg : (StarJoining.CenterKind.block d hd1 hd2).deg = 2 := rfl
    have hsub : StarJoining.starOffsetSeq h_base (.block d hd1 hd2) true n - (d : ℝ) * bulkEnergy h_base =
        openChainGroundEnergy (2 ^ n + d + 2 ^ n) -
          (((2 ^ n + d + 2 ^ n : ℕ) : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base) := by
      unfold StarJoining.starOffsetSeq
      rw [hE, hdeg]
      set e0 := bulkEnergy h_base; set b0 := boundaryEnergy h_base
      set E0 := openChainGroundEnergy (2 ^ n + d + 2 ^ n)
      push_cast; ring
    rw [Real.norm_eq_abs, hsub]
    refine le_trans (hasymp (2 ^ n + d + 2 ^ n) (by omega))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCb.le)
    have hle : ((2 ^ n : ℕ) : ℝ) ≤ ((2 ^ n + d + 2 ^ n : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ^ n ≤ 2 ^ n + d + 2 ^ n)
    nlinarith only [hcb, hle]
  exact tendsto_nhds_unique h1 h2

private lemma starGroundEnergy_false (c : StarJoining.CenterKind) (L : Fin c.deg → ℕ) (hL : ∀ r, 1 ≤ L r) :
    hermGroundEnergy (StarJoining.starHam_isHermitian c false L hL) =
      hermGroundEnergy c.coreHam_isHermitian + ∑ r : Fin c.deg, openChainGroundEnergy (L r) := by
  have hH_eq : StarJoining.starHam c false L hL =
      kronSum c.coreHam (∑ r : Fin c.deg, StarJoining.segChainHam L r) := by
    unfold StarJoining.starHam; simp
  have hseg : (∑ r : Fin c.deg, StarJoining.segChainHam L r).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun r _ => (StarJoining.segChainHam_isHermitian L r).eq
  have hcongr := hermGroundEnergy_congr (StarJoining.starHam_isHermitian c false L hL)
    (kronSum_isHermitian c.coreHam_isHermitian hseg) hH_eq
  rw [hcongr, hermGroundEnergy_kronSum c.coreHam_isHermitian hseg]
  congr 1
  exact (StarJoining.segSum_spectral_data L hL).1

lemma starEnergyOffset_block_false (h_base : BaseTraceHyp) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) :
    StarJoining.starEnergyOffset h_base (.block d hd1 hd2) false =
      openChainGroundEnergy d + 2 * boundaryEnergy h_base := by
  obtain ⟨_, _, _, _, _, hconv⟩ := StarJoining.starOffsetSeq_exp_converge h_base
  have h1 := (hconv (.block d hd1 hd2) false).1
  obtain ⟨C_b, c_b, hCb, hcb, hasymp⟩ := TransferBuffer.openChainGroundEnergy_asymp h_base
  have h2 : Tendsto (StarJoining.starOffsetSeq h_base (.block d hd1 hd2) false) atTop
      (nhds (openChainGroundEnergy d + 2 * boundaryEnergy h_base)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim0 : Tendsto (fun n : ℕ => 2 * C_b * Real.exp (-c_b * ((2 ^ n : ℕ) : ℝ))) atTop (nhds 0) := by
      have h := (tendsto_exp_neg_two_pow hcb).const_mul (2 * C_b)
      rwa [mul_zero] at h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim0
    have hE := starGroundEnergy_false (.block d hd1 hd2) (fun _ => 2 ^ n) (fun _ => Nat.one_le_two_pow)
    have hcore : hermGroundEnergy (StarJoining.CenterKind.block d hd1 hd2).coreHam_isHermitian =
        openChainGroundEnergy d := hermGroundEnergy_openChainHam d
    have hdeg : (StarJoining.CenterKind.block d hd1 hd2).deg = 2 := rfl
    have hsum : (∑ _r : Fin (StarJoining.CenterKind.block d hd1 hd2).deg,
          openChainGroundEnergy (2 ^ n)) = 2 * openChainGroundEnergy (2 ^ n) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdeg, nsmul_eq_mul]; norm_num
    have hsub : StarJoining.starOffsetSeq h_base (.block d hd1 hd2) false n -
          (openChainGroundEnergy d + 2 * boundaryEnergy h_base) =
        2 * (openChainGroundEnergy (2 ^ n) - (((2 ^ n : ℕ) : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base)) := by
      unfold StarJoining.starOffsetSeq
      rw [hE, hcore, hsum, hdeg]
      set e0 := bulkEnergy h_base; set b0 := boundaryEnergy h_base
      set Ed := openChainGroundEnergy d; set En := openChainGroundEnergy (2 ^ n)
      norm_num; ring
    rw [Real.norm_eq_abs, hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hbd := hasymp (2 ^ n) Nat.one_le_two_pow
    nlinarith only [hbd]
  exact tendsto_nhds_unique h1 h2

lemma starEnergyOffset_qubit_false (h_base : BaseTraceHyp) {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) :
    StarJoining.starEnergyOffset h_base (.qubit d hd1 hd3) false =
      (d : ℝ) * boundaryEnergy h_base := by
  obtain ⟨_, _, _, _, _, hconv⟩ := StarJoining.starOffsetSeq_exp_converge h_base
  have h1 := (hconv (.qubit d hd1 hd3) false).1
  obtain ⟨C_b, c_b, hCb, hcb, hasymp⟩ := TransferBuffer.openChainGroundEnergy_asymp h_base
  have h2 : Tendsto (StarJoining.starOffsetSeq h_base (.qubit d hd1 hd3) false) atTop
      (nhds ((d : ℝ) * boundaryEnergy h_base)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim0 : Tendsto (fun n : ℕ => (d : ℝ) * C_b * Real.exp (-c_b * ((2 ^ n : ℕ) : ℝ))) atTop (nhds 0) := by
      have h := (tendsto_exp_neg_two_pow hcb).const_mul ((d : ℝ) * C_b)
      rwa [mul_zero] at h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim0
    have hE := starGroundEnergy_false (.qubit d hd1 hd3) (fun _ => 2 ^ n) (fun _ => Nat.one_le_two_pow)
    have hcore : hermGroundEnergy (StarJoining.CenterKind.qubit d hd1 hd3).coreHam_isHermitian = 0 :=
      hermGroundEnergy_zero_mat
    have hdeg : (StarJoining.CenterKind.qubit d hd1 hd3).deg = d := rfl
    have hsum : (∑ _r : Fin (StarJoining.CenterKind.qubit d hd1 hd3).deg,
          openChainGroundEnergy (2 ^ n)) = (d : ℝ) * openChainGroundEnergy (2 ^ n) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdeg, nsmul_eq_mul]
    have hsub : StarJoining.starOffsetSeq h_base (.qubit d hd1 hd3) false n -
          (d : ℝ) * boundaryEnergy h_base =
        (d : ℝ) * (openChainGroundEnergy (2 ^ n) -
          (((2 ^ n : ℕ) : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base)) := by
      unfold StarJoining.starOffsetSeq
      rw [hE, hcore, hsum, hdeg]
      set e0 := bulkEnergy h_base; set b0 := boundaryEnergy h_base
      set En := openChainGroundEnergy (2 ^ n)
      ring
    rw [Real.norm_eq_abs, hsub, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    have hbd := hasymp (2 ^ n) Nat.one_le_two_pow
    nlinarith only [hbd, Nat.cast_nonneg (α := ℝ) d]
  exact tendsto_nhds_unique h1 h2

end StarOffsetIdentities

/-! ## Section 3: Detached Partition Functions & Eq. `eq:signal-scale` -/

section SignalScale

private lemma card_openChainEdge_eq (k : ℕ) (hk : 0 < k) :
    Fintype.card (LoopExpansion.openChainEdge k) = 5 * k - 1 := by
  unfold LoopExpansion.openChainEdge
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  omega

private lemma openPartFn_eq_shift_wireQZ (k n : ℕ) (τ : ℝ) :
    openPartFn k ((n : ℝ) * τ) =
      Real.exp (-((n : ℝ) * τ) * (Fintype.card (LoopExpansion.openChainEdge k) : ℝ) / 4) *
        LoopExpansion.wireQZ k n τ := by
  have h1 := congrArg Complex.re (LoopExpansion.openChain_split_trace_eq k ((n : ℝ) * τ))
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at h1
  rw [h1, ← LoopExpansion.wordMatProd_exp_const n τ _]
  rfl

lemma expRZ_empty_eq_mul_openPartFn (m d : ℕ) (hm : 0 < m) (hd : 0 < d) (heven : Even (m + d))
    {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    LoopExpansion.expRZ m d hm hd τ (∅ : Finset (Fin n)) =
      openPartFn m ((n : ℝ) * τ) * openPartFn d ((n : ℝ) * τ) := by
  rw [LoopExpansion.expRZ_eq_shift_Q m d hm hd heven τ ∅,
    LoopExpansion.expRQZ_empty_eq_mul m d hm hd heven hτ,
    openPartFn_eq_shift_wireQZ m n τ, openPartFn_eq_shift_wireQZ d n τ]
  have hact0 : LoopExpansion.activeTime τ (∅ : Finset (Fin n)) = 0 := by
    simp [LoopExpansion.activeTime]
  rw [hact0]
  simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
  have hcm : (Fintype.card (LoopExpansion.openChainEdge m) : ℝ) = 5 * (m : ℝ) - 1 := by
    rw [card_openChainEdge_eq m hm, Nat.cast_sub (by omega : 1 ≤ 5 * m)]; push_cast; ring
  have hcd : (Fintype.card (LoopExpansion.openChainEdge d) : ℝ) = 5 * (d : ℝ) - 1 := by
    rw [card_openChainEdge_eq d hd, Nat.cast_sub (by omega : 1 ≤ 5 * d)]; push_cast; ring
  have hexp : Real.exp (-((n : ℝ) * τ * (5 * ((m + d : ℕ) : ℝ) - 2) / 4)) =
      Real.exp (-((n : ℝ) * τ) * (Fintype.card (LoopExpansion.openChainEdge m) : ℝ) / 4) *
      Real.exp (-((n : ℝ) * τ) * (Fintype.card (LoopExpansion.openChainEdge d) : ℝ) / 4) := by
    rw [← Real.exp_add, hcm, hcd]; congr 1; push_cast; ring
  rw [hexp]; ring

lemma expPZ_empty_eq_mul_openPartFn (m : ℕ) (hm : 0 < m) (kArms : ℕ) (armLen : Fin kArms → ℕ)
    (harm : ∀ r, 0 < armLen r) (armSide : Fin kArms → Bool)
    {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    LoopExpansion.expPZ m hm kArms armLen harm armSide τ (∅ : Finset (Fin n)) =
      4 * openPartFn m ((n : ℝ) * τ) * ∏ r : Fin kArms, openPartFn (armLen r) ((n : ℝ) * τ) := by
  rw [LoopExpansion.expPZ_eq_shift_Q m hm kArms armLen harm armSide τ ∅,
    LoopExpansion.expPQZ_empty_eq_mul m hm kArms armLen harm armSide hτ,
    openPartFn_eq_shift_wireQZ m n τ]
  simp_rw [openPartFn_eq_shift_wireQZ _ n τ]
  have hact0 : LoopExpansion.activeTime τ (∅ : Finset (Fin n)) = 0 := by
    simp [LoopExpansion.activeTime]
  rw [hact0]
  simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one, Finset.prod_mul_distrib,
    ← Real.exp_sum]
  have hexp : Real.exp (-((n : ℝ) * τ * (LoopExpansion.expPFixedEdgeCount m kArms armLen : ℝ) / 4)) =
      Real.exp (-((n : ℝ) * τ) * (Fintype.card (LoopExpansion.openChainEdge m) : ℝ) / 4) *
      Real.exp (∑ r : Fin kArms, -((n : ℝ) * τ) * (Fintype.card (LoopExpansion.openChainEdge (armLen r)) : ℝ) / 4) := by
    rw [← Real.exp_add]
    congr 1
    unfold LoopExpansion.expPFixedEdgeCount
    rw [Nat.cast_add, Nat.cast_sum,
      show ∑ r : Fin kArms, -((n : ℝ) * τ) * (Fintype.card (LoopExpansion.openChainEdge (armLen r)) : ℝ) / 4 =
        (-((n : ℝ) * τ) / 4) * ∑ r : Fin kArms, (Fintype.card (LoopExpansion.openChainEdge (armLen r)) : ℝ) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring]
    ring
  rw [hexp]; ring

private lemma sum_bool_cfg {n : ℕ} (E : Bool → ℝ) (u : Fin n → Bool) :
    ∑ j : Fin n, E (u j) =
      (n : ℝ) * E false + ((cfgToFinset u).card : ℝ) * (E true - E false) := by
  have hterm : ∀ j : Fin n, E (u j) = E false + if u j = true then E true - E false else 0 := fun j => by
    cases u j <;> simp
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- **Eq. `eq:signal-scale` for Experiment `R`**: expresses `‖F_R(u)‖` in terms of `expRA`. -/
lemma norm_F_R_eq_signal_scale (h_base : BaseTraceHyp) (m d : ℕ) (hm : 0 < m)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (heven : Even (m + d))
    {n : ℕ} {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 ≤ τ) (u : Fin n → Bool) :
    let B : ℝ := (n : ℝ) * τ
    let T := cfgToFinset u
    let a_R : ℝ := StarJoining.starEnergyOffset h_base (.block d hd1 hd2) true -
        StarJoining.starEnergyOffset h_base (.block d hd1 hd2) false - 1 / 2
    ‖F_R h_base m d hm hd1 hd2 ρ τ u‖ =
      ρ⁻¹ ^ m *
        (Real.exp (B * E_ref_R h_base m d hd1 hd2 false) *
          LoopExpansion.expRZ m d hm (by omega) τ (∅ : Finset (Fin n))) *
        Real.exp (LoopExpansion.activeTime τ T * a_R) *
        LoopExpansion.expRA m d hm (by omega) τ T := by
  intro B T a_R
  have hZ0_pos : 0 < LoopExpansion.expRZ m d hm (by omega) τ (∅ : Finset (Fin n)) := by
    rw [expRZ_empty_eq_mul_openPartFn m d hm (by omega) heven hτ]
    exact mul_pos (openPartFn_pos m _) (openPartFn_pos d _)
  unfold F_R LoopExpansion.expRA
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (pow_pos (inv_pos.mpr hρ) m), abs_of_pos (Real.exp_pos _)]
  have hsum : τ * ∑ j : Fin n, E_ref_R h_base m d hd1 hd2 (u j) =
      B * E_ref_R h_base m d hd1 hd2 false +
        LoopExpansion.activeTime τ T * (a_R + 2 / 4) := by
    rw [sum_bool_cfg]
    dsimp only [B, T, a_R, E_ref_R, LoopExpansion.activeTime]
    ring
  rw [hsum, Real.exp_add, mul_add, Real.exp_add]
  have hrew : LoopExpansion.activeTime τ T * (2 / 4) = 2 * LoopExpansion.activeTime τ T / 4 := by ring
  rw [hrew]
  dsimp only [T]
  field_simp [hZ0_pos.ne']

/-- **Eq. `eq:signal-scale` for Experiment `P`**: expresses `‖F_P(u)‖` in terms of `expPA`. -/
lemma norm_F_P_eq_signal_scale (h_base : BaseTraceHyp) (d1 d2 m halfLen : ℕ)
    (hd11 : 1 ≤ d1) (hd13 : d1 ≤ 3) (hd21 : 1 ≤ d2) (hd23 : d2 ≤ 3)
    (hm : 0 < m) (hh : 0 < halfLen)
    {n : ℕ} {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 ≤ τ) (u : Fin n → Bool) :
    let B : ℝ := (n : ℝ) * τ
    let T := cfgToFinset u
    let kArms : ℕ := (d1 - 1) + (d2 - 1)
    let a_P : ℝ :=
      (StarJoining.starEnergyOffset h_base (.qubit d1 hd11 hd13) true -
        StarJoining.starEnergyOffset h_base (.qubit d1 hd11 hd13) false) +
      (StarJoining.starEnergyOffset h_base (.qubit d2 hd21 hd23) true -
        StarJoining.starEnergyOffset h_base (.qubit d2 hd21 hd23) false) -
      ((2 + kArms : ℕ) : ℝ) / 4
    ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 hm hh ρ τ u‖ =
      ρ⁻¹ ^ m *
        (Real.exp (B * E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 false) *
          LoopExpansion.expPZ m hm kArms (fun _ => halfLen) (fun _ => hh)
            (pairArmSide d1 d2) τ (∅ : Finset (Fin n))) *
        Real.exp (LoopExpansion.activeTime τ T * a_P) *
        LoopExpansion.expPA m hm kArms (fun _ => halfLen) (fun _ => hh)
          (pairArmSide d1 d2) τ T := by
  intro B T kArms a_P
  have hZ0_pos : 0 < LoopExpansion.expPZ m hm kArms (fun _ => halfLen) (fun _ => hh)
      (pairArmSide d1 d2) τ (∅ : Finset (Fin n)) := by
    rw [expPZ_empty_eq_mul_openPartFn m hm kArms (fun _ => halfLen) (fun _ => hh) (pairArmSide d1 d2) hτ]
    exact mul_pos (mul_pos (by norm_num) (openPartFn_pos m _))
      (Finset.prod_pos fun _ _ => openPartFn_pos halfLen _)
  unfold F_P LoopExpansion.expPA
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos (pow_pos (inv_pos.mpr hρ) m) (Real.exp_pos _))]
  have hsum : τ * ∑ j : Fin n, E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (u j) =
      B * E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 false +
        LoopExpansion.activeTime τ T * (a_P + ((2 + kArms : ℕ) : ℝ) / 4) := by
    rw [sum_bool_cfg]
    dsimp only [B, T, a_P, E_ref_P, kArms, LoopExpansion.activeTime]
    ring
  rw [hsum, Real.exp_add, mul_add, Real.exp_add]
  have hrew : LoopExpansion.activeTime τ T * (((2 + kArms : ℕ) : ℝ) / 4) =
      ((2 + kArms : ℕ) : ℝ) * LoopExpansion.activeTime τ T / 4 := by ring
  rw [hrew]
  dsimp only [kArms, T] at hZ0_pos ⊢
  field_simp [hZ0_pos.ne']

/-- Monotonicity step (`expPA_mono`): `‖F_P(all-on)‖ ≥ exp(-|a_P| * (B - t_T)) * ‖F_P(u)‖`. -/
lemma norm_F_P_all_on_ge_of_cfg (h_base : BaseTraceHyp) (d1 d2 m halfLen : ℕ)
    (hd11 : 1 ≤ d1) (hd13 : d1 ≤ 3) (hd21 : 1 ≤ d2) (hd23 : d2 ≤ 3)
    (hm : 0 < m) (hh : 0 < halfLen)
    {n : ℕ} {ρ τ M_aP : ℝ} (hρ : 0 < ρ) (hτ : 0 ≤ τ)
    (hMaP : |(StarJoining.starEnergyOffset h_base (.qubit d1 hd11 hd13) true -
              StarJoining.starEnergyOffset h_base (.qubit d1 hd11 hd13) false) +
            (StarJoining.starEnergyOffset h_base (.qubit d2 hd21 hd23) true -
              StarJoining.starEnergyOffset h_base (.qubit d2 hd21 hd23) false) -
            ((2 + ((d1 - 1) + (d2 - 1)) : ℕ) : ℝ) / 4| ≤ M_aP)
    (u : Fin n → Bool) :
    Real.exp (-M_aP * ((n : ℝ) * τ - LoopExpansion.activeTime τ (cfgToFinset u))) *
        ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 hm hh ρ τ u‖ ≤
      ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 hm hh ρ τ (fun _ : Fin n => true)‖ := by
  have hall := norm_F_P_eq_signal_scale h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 hm hh hρ hτ (fun _ : Fin n => true)
  have hu := norm_F_P_eq_signal_scale h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 hm hh hρ hτ u
  rw [hall, hu]
  set kArms := (d1 - 1) + (d2 - 1)
  set a_P : ℝ :=
    (StarJoining.starEnergyOffset h_base (.qubit d1 hd11 hd13) true -
      StarJoining.starEnergyOffset h_base (.qubit d1 hd11 hd13) false) +
    (StarJoining.starEnergyOffset h_base (.qubit d2 hd21 hd23) true -
      StarJoining.starEnergyOffset h_base (.qubit d2 hd21 hd23) false) -
    ((2 + kArms : ℕ) : ℝ) / 4
  have hcfg_true : cfgToFinset (fun _ : Fin n => true) = Finset.univ := by
    ext j; simp [cfgToFinset]
  have hact_univ : LoopExpansion.activeTime τ (Finset.univ : Finset (Fin n)) = (n : ℝ) * τ := by
    unfold LoopExpansion.activeTime
    rw [Finset.card_univ, Fintype.card_fin, mul_comm]
  have hmono := LoopExpansion.expPA_mono m hm kArms (fun _ => halfLen) (fun _ => hh)
    (pairArmSide d1 d2) hτ (Finset.subset_univ (cfgToFinset u))
  have hdiff_nn : 0 ≤ (n : ℝ) * τ - LoopExpansion.activeTime τ (cfgToFinset u) := by
    unfold LoopExpansion.activeTime
    have hle : ((cfgToFinset u).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_univ _) (by simp)
    nlinarith only [hle, hτ]
  have hexp_le : Real.exp (-M_aP * ((n : ℝ) * τ - LoopExpansion.activeTime τ (cfgToFinset u))) *
        Real.exp (LoopExpansion.activeTime τ (cfgToFinset u) * a_P) ≤
      Real.exp (((n : ℝ) * τ) * a_P) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have ha_lo : -M_aP ≤ a_P := (abs_le.mp hMaP).1
    nlinarith only [ha_lo, hdiff_nn]
  have hC_nn : 0 ≤ ρ⁻¹ ^ m *
      (Real.exp ((n : ℝ) * τ * E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 false) *
        LoopExpansion.expPZ m hm kArms (fun _ => halfLen) (fun _ => hh) (pairArmSide d1 d2) τ (∅ : Finset (Fin n))) := by
    have hZ0 : 0 ≤ LoopExpansion.expPZ m hm kArms (fun _ => halfLen) (fun _ => hh) (pairArmSide d1 d2) τ (∅ : Finset (Fin n)) := by
      rw [expPZ_empty_eq_mul_openPartFn m hm kArms (fun _ => halfLen) (fun _ => hh) (pairArmSide d1 d2) hτ]
      exact mul_nonneg (mul_nonneg (by norm_num) (openPartFn_pos m _).le)
        (Finset.prod_nonneg fun _ _ => (openPartFn_pos halfLen _).le)
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hρ.le) m) (mul_nonneg (Real.exp_pos _).le hZ0)
  have hPA_nn : 0 ≤ LoopExpansion.expPA m hm kArms (fun _ => halfLen) (fun _ => hh)
      (pairArmSide d1 d2) τ (cfgToFinset u) := by
    unfold LoopExpansion.expPA
    have hZ0 : 0 < LoopExpansion.expPZ m hm kArms (fun _ => halfLen) (fun _ => hh) (pairArmSide d1 d2) τ (∅ : Finset (Fin n)) := by
      rw [expPZ_empty_eq_mul_openPartFn m hm kArms (fun _ => halfLen) (fun _ => hh) (pairArmSide d1 d2) hτ]
      exact mul_pos (mul_pos (by norm_num) (openPartFn_pos m _))
        (Finset.prod_pos fun _ _ => openPartFn_pos halfLen _)
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hZ0.le
  rw [hcfg_true, hact_univ]
  calc Real.exp (-M_aP * ((n : ℝ) * τ - LoopExpansion.activeTime τ (cfgToFinset u))) *
        (ρ⁻¹ ^ m * (Real.exp ((n : ℝ) * τ * E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 false) *
          LoopExpansion.expPZ m hm kArms (fun _ => halfLen) (fun _ => hh) (pairArmSide d1 d2) τ (∅ : Finset (Fin n))) *
          Real.exp (LoopExpansion.activeTime τ (cfgToFinset u) * a_P) *
          LoopExpansion.expPA m hm kArms (fun _ => halfLen) (fun _ => hh) (pairArmSide d1 d2) τ (cfgToFinset u))
      = (ρ⁻¹ ^ m * (Real.exp ((n : ℝ) * τ * E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 false) *
          LoopExpansion.expPZ m hm kArms (fun _ => halfLen) (fun _ => hh) (pairArmSide d1 d2) τ (∅ : Finset (Fin n)))) *
        (Real.exp (-M_aP * ((n : ℝ) * τ - LoopExpansion.activeTime τ (cfgToFinset u))) *
          Real.exp (LoopExpansion.activeTime τ (cfgToFinset u) * a_P)) *
        LoopExpansion.expPA m hm kArms (fun _ => halfLen) (fun _ => hh) (pairArmSide d1 d2) τ (cfgToFinset u) := by ring
    _ ≤ (ρ⁻¹ ^ m * (Real.exp ((n : ℝ) * τ * E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 false) *
          LoopExpansion.expPZ m hm kArms (fun _ => halfLen) (fun _ => hh) (pairArmSide d1 d2) τ (∅ : Finset (Fin n)))) *
        Real.exp (((n : ℝ) * τ) * a_P) *
        LoopExpansion.expPA m hm kArms (fun _ => halfLen) (fun _ => hh) (pairArmSide d1 d2) τ Finset.univ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hC_nn) hmono hPA_nn
          (mul_nonneg hC_nn (Real.exp_pos _).le)

end SignalScale

/-! ## Section 4: All-On Experiment `R` Identity -/

section AllOnR

lemma expRHam_one_eq_ringChainHam (m d : ℕ) (hm : 0 < m) (hd : 0 < d) :
    LoopExpansion.expRHam m d hm hd 1 = ringChainHam (m + d) (by omega) := by
  unfold LoopExpansion.expRHam ringChainHam openChainHam
  have hwt : ∀ i : Fin (m + d), LoopExpansion.expRWeight m d hm hd 1 (i, ⟨4, by omega⟩) = 1 := fun i => by
    unfold LoopExpansion.expRWeight; split_ifs <;> rfl
  simp_rw [hwt]
  simp only [Complex.ofReal_one, one_smul]
  rw [add_assoc]
  congr 1
  have hlast : (⟨m + d - 1, by omega⟩ : Fin (m + d)) ∈ (Finset.univ : Finset (Fin (m + d))) :=
    Finset.mem_univ _
  rw [← Finset.sum_erase_add _ _ hlast]
  refine congrArg₂ (· + ·) ?_ ?_
  · symm
    refine Finset.sum_bij (fun (i : Fin (m + d - 1)) _ => (⟨i.val, by omega⟩ : Fin (m + d)))
      (fun i _ => Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩)
      (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj => ⟨⟨j.val, by have hne := (Finset.mem_erase.mp hj).1; have := j.isLt; have : j.val ≠ m + d - 1 := fun h => hne (Fin.ext h); omega⟩,
        Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ => by
        congr 1
        exact Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]))
  · congr 1
    exact Fin.ext (by simp [show m + d - 1 + 1 = m + d by omega])

lemma expRHamTwist_one_eq_twistedRingChainHam (m d : ℕ) (hm : 0 < m) (hd : 0 < d) :
    LoopExpansion.expRHamTwist m d hm hd 1 = LoopExpansion.twistedRingChainHam (m + d) (by omega) := by
  unfold LoopExpansion.expRHamTwist LoopExpansion.twistedRingChainHam
  rw [expRHam_one_eq_ringChainHam m d hm hd, Complex.ofReal_one, one_smul]
  unfold ringChainHam
  abel

lemma norm_F_R_all_on_eq (h_base : BaseTraceHyp) (m d : ℕ) (hm : 0 < m)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {n : ℕ} {ρ τ B : ℝ} (hρ : 0 < ρ)
    (hnτ : (n : ℝ) * τ = B) (hwM_nn : 0 ≤ TransferParity.wM h_base B (m + d) (by omega)) :
    ‖F_R h_base m d hm hd1 hd2 ρ τ (fun _ : Fin n => true)‖ =
      2 * ρ⁻¹ ^ m * TransferParity.wM h_base B (m + d) (by omega) := by
  have hcfg : cfgToFinset (fun _ : Fin n => true) = Finset.univ := by ext j; simp [cfgToFinset]
  have hsw : ∀ a : Fin n, LoopExpansion.switchInd (Finset.univ : Finset (Fin n)) a = 1 := fun a => by
    simp [LoopExpansion.switchInd]
  have hZ : LoopExpansion.expRZ m d hm (by omega) τ (Finset.univ : Finset (Fin n)) = ringPartFn (m + d) (by omega) B := by
    unfold LoopExpansion.expRZ
    simp_rw [hsw, expRHam_one_eq_ringChainHam m d hm (by omega)]
    rw [LoopExpansion.wordMatProd_exp_const n (-τ), show (n : ℝ) * (-τ) = -B by linarith only [hnτ]]
    rw [ringPartFn_eq_partFn, partFn_eq_trace_re, hermExp_eq_matrix_exp, Complex.ofReal_neg]
  have hZT : LoopExpansion.expRZTwist m d hm (by omega) τ (Finset.univ : Finset (Fin n)) =
      LoopExpansion.twistedRingPartFn (m + d) (by omega) B := by
    unfold LoopExpansion.expRZTwist
    simp_rw [hsw, expRHamTwist_one_eq_twistedRingChainHam m d hm (by omega)]
    rw [LoopExpansion.wordMatProd_exp_const n (-τ), show (n : ℝ) * (-τ) = -B by linarith only [hnτ]]
    unfold LoopExpansion.twistedRingPartFn
    rw [partFn_eq_trace_re, hermExp_eq_matrix_exp, Complex.ofReal_neg]
  have hW : LoopExpansion.expRW m d hm (by omega) τ (Finset.univ : Finset (Fin n)) =
      ringPartFn (m + d) (by omega) B - LoopExpansion.twistedRingPartFn (m + d) (by omega) B := by
    unfold LoopExpansion.expRW; rw [hZ, hZT]
  have hEref : E_ref_R h_base m d hd1 hd2 true = ((m + d : ℕ) : ℝ) * bulkEnergy h_base := by
    unfold E_ref_R
    rw [starEnergyOffset_block_true h_base hd1 hd2]; push_cast; ring
  have hsum : τ * ∑ _j : Fin n, E_ref_R h_base m d hd1 hd2 true =
      B * ((m + d : ℕ) : ℝ) * bulkEnergy h_base := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hEref]
    calc τ * ((n : ℝ) * (((m + d : ℕ) : ℝ) * bulkEnergy h_base))
        = ((n : ℝ) * τ) * ((m + d : ℕ) : ℝ) * bulkEnergy h_base := by ring
      _ = B * ((m + d : ℕ) : ℝ) * bulkEnergy h_base := by rw [hnτ]
  have hval : ρ⁻¹ ^ m * Real.exp (B * ((m + d : ℕ) : ℝ) * bulkEnergy h_base) *
        (ringPartFn (m + d) (by omega) B - LoopExpansion.twistedRingPartFn (m + d) (by omega) B) =
      2 * ρ⁻¹ ^ m * TransferParity.wM h_base B (m + d) (by omega) := by
    unfold TransferParity.wM; ring
  unfold F_R
  rw [hcfg, hW, hsum, hval, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.mpr hρ.le) m)) hwM_nn)]

end AllOnR

/-! ## Section 5: Pair Energy Offset Identity & Near-Offset Bound -/

section PairOffset

lemma networkEnergyOffset_pairStarNetwork_eq_E_ref_P (h_base : BaseTraceHyp)
    (d1 d2 m halfLen : ℕ) (hd11 : 1 ≤ d1) (hd13 : d1 ≤ 3) (hd21 : 1 ≤ d2) (hd23 : d2 ≤ 3)
    (hm2 : 2 ≤ m) (hh1 : 1 ≤ halfLen) :
    let L₁ : Fin d1 → ℕ := fun r => if r.val = 0 then m / 2 else halfLen
    let L₂ : Fin d2 → ℕ := fun r => if r.val = 0 then m - m / 2 else halfLen
    let hL₁ : ∀ r, 1 ≤ L₁ r := fun r => by dsimp [L₁]; split_ifs <;> omega
    let hL₂ : ∀ r, 1 ≤ L₂ r := fun r => by dsimp [L₂]; split_ifs <;> omega
    StarJoining.networkEnergyOffset h_base
      (StarJoining.pairStarNetwork d1 d2 hd11 hd13 hd21 hd23 (fun _ => true) L₁ hL₁ L₂ hL₂) =
    E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 true := by
  intro L₁ L₂ hL₁ hL₂
  have hsumL1 : ∑ r : Fin d1, L₁ r = m / 2 + (d1 - 1) * halfLen := by
    have h0 : (⟨0, by omega⟩ : Fin d1) ∈ (Finset.univ : Finset (Fin d1)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    have hfirst : L₁ ⟨0, by omega⟩ = m / 2 := by simp [L₁]
    have hrest : ∑ r ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d1), L₁ r = (d1 - 1) * halfLen := by
      have hconst : ∀ r ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d1), L₁ r = halfLen := fun r hr => by
        have hne : r.val ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        simp [L₁, hne]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem h0,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hfirst, hrest]
  have hsumL2 : ∑ r : Fin d2, L₂ r = (m - m / 2) + (d2 - 1) * halfLen := by
    have h0 : (⟨0, by omega⟩ : Fin d2) ∈ (Finset.univ : Finset (Fin d2)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    have hfirst : L₂ ⟨0, by omega⟩ = m - m / 2 := by simp [L₂]
    have hrest : ∑ r ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d2), L₂ r = (d2 - 1) * halfLen := by
      have hconst : ∀ r ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d2), L₂ r = halfLen := fun r hr => by
        have hne : r.val ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        simp [L₂, hne]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem h0,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hfirst, hrest]
  have hnet_eq : StarJoining.networkEnergyOffset h_base
        (StarJoining.pairStarNetwork d1 d2 hd11 hd13 hd21 hd23 (fun _ => true) L₁ hL₁ L₂ hL₂) =
      ((((∑ r : Fin d1, L₁ r) + ∑ r : Fin d2, L₂ r) : ℕ) : ℝ) * bulkEnergy h_base +
      ((((d1 + d2 : ℕ) : ℝ) + 0 - 2 * 1)) * boundaryEnergy h_base +
      (StarJoining.starEnergyOffset h_base (.qubit d1 hd11 hd13) true +
        StarJoining.starEnergyOffset h_base (.qubit d2 hd21 hd23) true) := by
    unfold StarJoining.networkEnergyOffset
    simp only [Fin.sum_univ_two, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      StarJoining.pairStarNetwork, Nat.cast_zero, mul_zero]
    rfl
  rw [hnet_eq, hsumL1, hsumL2]
  unfold E_ref_P
  have hcells : m / 2 + (d1 - 1) * halfLen + (m - m / 2 + (d2 - 1) * halfLen) =
      m + ((d1 - 1) + (d2 - 1)) * halfLen := by
    have h1 : m / 2 + (m - m / 2) = m := by omega
    linarith [Nat.add_mul (d1 - 1) (d2 - 1) halfLen]
  have hdeg : (((d1 + d2 : ℕ) : ℝ) + 0 - 2 * 1) = (((d1 - 1) + (d2 - 1) : ℕ) : ℝ) := by
    have h1 : (d1 - 1) + (d2 - 1) + 2 = d1 + d2 := by omega
    have h2 : (((d1 - 1) + (d2 - 1) : ℕ) : ℝ) + 2 = ((d1 + d2 : ℕ) : ℝ) := by exact_mod_cast h1
    linarith only [h2]
  rw [hcells, hdeg]
  set e0 := bulkEnergy h_base; set b0 := boundaryEnergy h_base
  set f1 := StarJoining.starEnergyOffset h_base (.qubit d1 hd11 hd13) true
  set f2 := StarJoining.starEnergyOffset h_base (.qubit d2 hd21 hd23) true
  ring

lemma pair_groundEnergy_near_E_ref_P (h_base : BaseTraceHyp) :
    ∃ (c_off C_off : ℝ) (L_off : ℕ) (hL_off : 24 ≤ L_off), 0 < c_off ∧ 0 < C_off ∧
      ∀ (L d1 d2 m halfLen : ℕ) (hL : L_off ≤ L)
        (hd11 : 1 ≤ d1) (hd13 : d1 ≤ 3) (hd21 : 1 ≤ d2) (hd23 : d2 ≤ 3)
        (hm_lo : L ≤ m) (_hm_hi : m ≤ 2 * L) (hh_lo : L / 3 ≤ halfLen) (_hh_hi : halfLen ≤ 2 * L),
        have hval : ValidSegs 2 (pairSegs m d1 d2 halfLen) := pairSegs_valid (by omega) (by omega)
        |hermGroundEnergy (segsActHam_isHermitian 2 (pairSegs m d1 d2 halfLen) hval) -
          E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 true| ≤
          C_off * Real.exp (-c_off * (L : ℝ)) := by
  obtain ⟨c_o, _, C_o, p_o, hc_o, _, hC_o, _, hoff⟩ :=
    StarJoining.starNetwork_low_energies_near_offset h_base 2 0 1 24 (by norm_num)
  refine ⟨c_o / 16, C_o, max 24 (8 * p_o + 16), le_max_left _ _, by positivity, hC_o, ?_⟩
  intro L d1 d2 m halfLen hL hd11 hd13 hd21 hd23 hm_lo hm_hi hh_lo hh_hi hval
  have hL24 : 24 ≤ L := le_trans (le_max_left _ _) hL
  let p : ℕ := L / 8
  have hp_ge : p_o ≤ p := by dsimp [p]; have := le_trans (le_max_right _ _) hL; omega
  have hp2 : 2 ≤ p := by dsimp [p]; omega
  let L₁ : Fin d1 → ℕ := fun r => if r.val = 0 then m / 2 else halfLen
  let L₂ : Fin d2 → ℕ := fun r => if r.val = 0 then m - m / 2 else halfLen
  have hL₁ : ∀ r, 1 ≤ L₁ r := fun r => by dsimp [L₁]; split_ifs <;> omega
  have hL₂ : ∀ r, 1 ≤ L₂ r := fun r => by dsimp [L₂]; split_ifs <;> omega
  let N := StarJoining.pairStarNetwork d1 d2 hd11 hd13 hd21 hd23 (fun _ => true) L₁ hL₁ L₂ hL₂
  have hsep : N.WellSeparated p :=
    StarJoining.pairStarNetwork_wellSeparated d1 d2 hd11 hd13 hd21 hd23 (fun _ => true) L₁ hL₁ L₂ hL₂
      (by dsimp [L₁, p]; omega) (by dsimp [L₂, p]; omega)
  have hlen : ∀ s : StarJoining.StarNetSeg N.kind 0, p ≤ N.segLen s ∧ (N.segLen s : ℝ) ≤ 24 * (p : ℝ) := by
    rintro (⟨v, r⟩ | w)
    · fin_cases v
      · have h1 : p ≤ L₁ r := by dsimp [L₁, p]; split_ifs <;> omega
        have h2 : L₁ r ≤ 24 * p := by dsimp [L₁, p]; split_ifs <;> omega
        exact ⟨h1, by exact_mod_cast h2⟩
      · have h1 : p ≤ L₂ r := by dsimp [L₂, p]; split_ifs <;> omega
        have h2 : L₂ r ≤ 24 * p := by dsimp [L₂, p]; split_ifs <;> omega
        exact ⟨h1, by exact_mod_cast h2⟩
    · exact Fin.elim0 w
  have hbd := (hoff p hp_ge hp2 N hlen hsep).1
  rw [networkEnergyOffset_pairStarNetwork_eq_E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23
    (by omega) (by omega)] at hbd
  obtain ⟨U_s, hUs1, hUs2, hUs_H, _, _⟩ :=
    pairStarNetwork_unitary_segsActHam d1 d2 m halfLen hd11 hd13 hd21 hd23 (by omega) (by omega)
  have hE_eq : hermGroundEnergy (segsActHam_isHermitian 2 (pairSegs m d1 d2 halfLen) hval) =
      hermGroundEnergy (N.hH₁ hp2 hsep) :=
    WireTrotter.hermGroundEnergy_conj_unitary (N.hH₁ hp2 hsep)
      (segsActHam_isHermitian 2 (pairSegs m d1 d2 halfLen) hval) U_s hUs1 hUs2 hUs_H
  rw [hE_eq]
  refine le_trans hbd (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_o.le)
  have hL16p : (L : ℝ) ≤ 16 * (p : ℝ) := by exact_mod_cast (show L ≤ 16 * p by dsimp [p]; omega)
  nlinarith only [hc_o, hL16p]

end PairOffset

/-! ## Section 6: Deterministic Pair Energies & `single_wire_coupling` (Section 5.4) -/

section SingleWireMain

/-- Intrinsic spectral characterization of the singlet (`Es`) and triplet (`Et`) ground-cluster
    eigenvalues of `segsActHam 2 (pairSegs m d1 d2 halfLen)`, completely independent of `L` and `B`. -/
def pairLowSpec (m d1 d2 halfLen : ℕ) (Es Et : ℝ) : Prop :=
  ∃ hval : ValidSegs 2 (pairSegs m d1 d2 halfLen),
    let hH := segsActHam_isHermitian 2 (pairSegs m d1 d2 halfLen) hval
    Es ≠ Et ∧
    (Finset.univ.filter fun i => hH.eigenvalues i = Es).card = 1 ∧
    (Finset.univ.filter fun i => hH.eigenvalues i = Et).card = 3 ∧
    ∀ i, hH.eigenvalues i = Es ∨ hH.eigenvalues i = Et ∨ max Es Et < hH.eigenvalues i

lemma pairLowSpec_unique {m d1 d2 halfLen : ℕ} {Es₁ Et₁ Es₂ Et₂ : ℝ}
    (h1 : pairLowSpec m d1 d2 halfLen Es₁ Et₁) (h2 : pairLowSpec m d1 d2 halfLen Es₂ Et₂) :
    Es₁ = Es₂ ∧ Et₁ = Et₂ := by
  rcases h1 with ⟨hval, hne1, hc1s, hc1t, hall1⟩
  rcases h2 with ⟨_, hne2, hc2s, hc2t, hall2⟩
  set hH := segsActHam_isHermitian 2 (pairSegs m d1 d2 halfLen) hval
  have hmin_eq : min Es₁ Et₁ = min Es₂ Et₂ := by
    have hmin_of : ∀ {a b : ℝ},
        (Finset.univ.filter fun i => hH.eigenvalues i = a).card = 1 →
        (Finset.univ.filter fun i => hH.eigenvalues i = b).card = 3 →
        (∀ i, hH.eigenvalues i = a ∨ hH.eigenvalues i = b ∨ max a b < hH.eigenvalues i) →
        min a b = hermGroundEnergy hH := by
      intro a b ha hb hall
      apply le_antisymm
      · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ => ?_
        rcases hall i with h | h | h
        · rw [h]; exact min_le_left _ _
        · rw [h]; exact min_le_right _ _
        · exact le_trans (min_le_left _ _) (le_trans (le_max_left _ _) h.le)
      · rcases le_total a b with hab | hba
        · rw [min_eq_left hab]
          obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i => hH.eigenvalues i = a).card)
          rw [← (Finset.mem_filter.mp hi).2]
          exact Finset.inf'_le _ (Finset.mem_univ i)
        · rw [min_eq_right hba]
          obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i => hH.eigenvalues i = b).card)
          rw [← (Finset.mem_filter.mp hi).2]
          exact Finset.inf'_le _ (Finset.mem_univ i)
    rw [hmin_of hc1s hc1t hall1, hmin_of hc2s hc2t hall2]
  have hmax_le : ∀ {a₁ b₁ a₂ b₂ : ℝ}, a₂ ≠ b₂ →
      (Finset.univ.filter fun i => hH.eigenvalues i = a₁).card = 1 →
      (Finset.univ.filter fun i => hH.eigenvalues i = b₁).card = 3 →
      (Finset.univ.filter fun i => hH.eigenvalues i = a₂).card = 1 →
      (Finset.univ.filter fun i => hH.eigenvalues i = b₂).card = 3 →
      (∀ i, hH.eigenvalues i = a₁ ∨ hH.eigenvalues i = b₁ ∨ max a₁ b₁ < hH.eigenvalues i) →
      max a₁ b₁ ≤ max a₂ b₂ := by
    intro a₁ b₁ a₂ b₂ hne2' ha1 hb1 ha2 hb2 hall1'
    by_contra hlt; push Not at hlt
    have hdisj : Disjoint (Finset.univ.filter fun i => hH.eigenvalues i = a₂)
        (Finset.univ.filter fun i => hH.eigenvalues i = b₂) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne2' (h1.symm.trans h2)
    have hsub : (Finset.univ.filter fun i => hH.eigenvalues i = a₂) ∪
        (Finset.univ.filter fun i => hH.eigenvalues i = b₂) ⊆
        (Finset.univ.filter fun i => hH.eigenvalues i = min a₁ b₁) := by
      intro i hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, ?_⟩
      have hle_m2 : hH.eigenvalues i ≤ max a₂ b₂ := by
        rcases Finset.mem_union.mp hi with h | h
        · rw [(Finset.mem_filter.mp h).2]; exact le_max_left _ _
        · rw [(Finset.mem_filter.mp h).2]; exact le_max_right _ _
      have hlt_m1 : hH.eigenvalues i < max a₁ b₁ := lt_of_le_of_lt hle_m2 hlt
      rcases hall1' i with h | h | h
      · rcases le_total a₁ b₁ with h1 | h1
        · rwa [min_eq_left h1]
        · rw [h, max_eq_left h1] at hlt_m1; exact (lt_irrefl _ hlt_m1).elim
      · rcases le_total a₁ b₁ with h1 | h1
        · rw [h, max_eq_right h1] at hlt_m1; exact (lt_irrefl _ hlt_m1).elim
        · rwa [min_eq_right h1]
      · exact (lt_asymm hlt_m1 h).elim
    have hcard4 : 4 ≤ (Finset.univ.filter fun i => hH.eigenvalues i = min a₁ b₁).card := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, ha2, hb2] at hc; exact hc
    rcases le_total a₁ b₁ with h1 | h1
    · rw [min_eq_left h1, ha1] at hcard4; omega
    · rw [min_eq_right h1, hb1] at hcard4; omega
  have hmax_eq : max Es₁ Et₁ = max Es₂ Et₂ :=
    le_antisymm (hmax_le hne2 hc1s hc1t hc2s hc2t hall1) (hmax_le hne1 hc2s hc2t hc1s hc1t hall2)
  have hpair : (Es₁ = Es₂ ∧ Et₁ = Et₂) ∨ (Es₁ = Et₂ ∧ Et₁ = Es₂) := by
    rcases le_total Es₁ Et₁ with h1 | h1 <;> rcases le_total Es₂ Et₂ with h2 | h2
    · left; rw [min_eq_left h1, min_eq_left h2] at hmin_eq; rw [max_eq_right h1, max_eq_right h2] at hmax_eq
      exact ⟨hmin_eq, hmax_eq⟩
    · right; rw [min_eq_left h1, min_eq_right h2] at hmin_eq; rw [max_eq_right h1, max_eq_left h2] at hmax_eq
      exact ⟨hmin_eq, hmax_eq⟩
    · right; rw [min_eq_right h1, min_eq_left h2] at hmin_eq; rw [max_eq_left h1, max_eq_right h2] at hmax_eq
      exact ⟨hmax_eq, hmin_eq⟩
    · left; rw [min_eq_right h1, min_eq_right h2] at hmin_eq; rw [max_eq_left h1, max_eq_left h2] at hmax_eq
      exact ⟨hmax_eq, hmin_eq⟩
  rcases hpair with h | ⟨rfl, _⟩
  · exact h
  · omega

open Classical in
/-- Canonical deterministic singlet energy `pairEs m d1 d2 halfLen` (independent of `L, B`). -/
def pairEs (m d1 d2 halfLen : ℕ) : ℝ :=
  if h : ∃ p : ℝ × ℝ, pairLowSpec m d1 d2 halfLen p.1 p.2 then (Classical.choose h).1 else 0

open Classical in
/-- Canonical deterministic triplet energy `pairEt m d1 d2 halfLen` (independent of `L, B`). -/
def pairEt (m d1 d2 halfLen : ℕ) : ℝ :=
  if h : ∃ p : ℝ × ℝ, pairLowSpec m d1 d2 halfLen p.1 p.2 then (Classical.choose h).2 else 0

lemma pairEs_pairEt_eq_of_spec {m d1 d2 halfLen : ℕ} {Es Et : ℝ}
    (h : pairLowSpec m d1 d2 halfLen Es Et) :
    pairEs m d1 d2 halfLen = Es ∧ pairEt m d1 d2 halfLen = Et := by
  have hex : ∃ p : ℝ × ℝ, pairLowSpec m d1 d2 halfLen p.1 p.2 := ⟨(Es, Et), h⟩
  unfold pairEs pairEt
  rw [dite_eq_left hex, dite_eq_left hex]
  exact pairLowSpec_unique (Classical.choose_spec hex) h

/-- Deduce exact singlet/triplet multiplicities `(1, 3)` from total low-space rank `4`,
    mean energy `(E_s + 3 * E_t) / 4`, and `E_s ≠ E_t`. -/
private lemma pair_mult_of_trace_and_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {E_s E_t g_pair : ℝ}
    (hg : 0 < g_pair) (hsplit : |E_t - E_s| < g_pair / 2) (hne : E_s ≠ E_t)
    (heig : ∀ i, hH.eigenvalues i = E_s ∨ hH.eigenvalues i = E_t ∨
      min E_s E_t + g_pair ≤ hH.eigenvalues i)
    (htrP : ((hermFunGen hH (fun x => if x < min E_s E_t + g_pair / 2 then 1 else 0)).trace).re = 4)
    (htrPH : ((hermFunGen hH (fun x => if x < min E_s E_t + g_pair / 2 then 1 else 0) * H).trace).re / 4 =
      (E_s + 3 * E_t) / 4) :
    (Finset.univ.filter fun i => hH.eigenvalues i = E_s).card = 1 ∧
    (Finset.univ.filter fun i => hH.eigenvalues i = E_t).card = 3 ∧
    ∀ i, hH.eigenvalues i = E_s ∨ hH.eigenvalues i = E_t ∨ max E_s E_t < hH.eigenvalues i := by
  have hEs_lt : E_s < min E_s E_t + g_pair / 2 := by
    have h1 := (abs_lt.mp hsplit).1; rcases le_total E_s E_t with h | h
    · rw [min_eq_left h]; linarith only [hg]
    · rw [min_eq_right h]; linarith only [h1]
  have hEt_lt : E_t < min E_s E_t + g_pair / 2 := by
    have h2 := (abs_lt.mp hsplit).2; rcases le_total E_s E_t with h | h
    · rw [min_eq_left h]; linarith only [h2]
    · rw [min_eq_right h]; linarith only [hg]
  set f : ℝ → ℝ := fun x => if x < min E_s E_t + g_pair / 2 then 1 else 0
  set S_s := Finset.univ.filter fun i : ι => hH.eigenvalues i = E_s
  set S_t := Finset.univ.filter fun i : ι => hH.eigenvalues i = E_t
  have hdisj : Disjoint S_s S_t :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  have hsum_P : ∑ i : ι, f (hH.eigenvalues i) = (S_s.card : ℝ) + (S_t.card : ℝ) := by
    have hterm : ∀ i : ι, f (hH.eigenvalues i) =
        (if hH.eigenvalues i = E_s then (1 : ℝ) else 0) +
        (if hH.eigenvalues i = E_t then (1 : ℝ) else 0) := fun i => by
      dsimp only [f]
      rcases heig i with h | h | h
      · rw [h, ite_eq_left hEs_lt, ite_eq_left rfl, ite_eq_right hne, add_zero]
      · rw [h, ite_eq_left hEt_lt, ite_eq_right hne.symm, ite_eq_left rfl, zero_add]
      · have hnot : ¬ hH.eigenvalues i < min E_s E_t + g_pair / 2 := by linarith only [h, hg]
        have hns : hH.eigenvalues i ≠ E_s := fun he => by linarith only [h, he, hEs_lt, hg]
        have hnt : hH.eigenvalues i ≠ E_t := fun he => by linarith only [h, he, hEt_lt, hg]
        rw [ite_eq_right hnot, ite_eq_right hns, ite_eq_right hnt, add_zero]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  have hsum_PH : ∑ i : ι, f (hH.eigenvalues i) * hH.eigenvalues i =
      (S_s.card : ℝ) * E_s + (S_t.card : ℝ) * E_t := by
    have hterm : ∀ i : ι, f (hH.eigenvalues i) * hH.eigenvalues i =
        (if hH.eigenvalues i = E_s then E_s else 0) +
        (if hH.eigenvalues i = E_t then E_t else 0) := fun i => by
      dsimp only [f]
      rcases heig i with h | h | h
      · rw [h, ite_eq_left hEs_lt, ite_eq_left rfl, ite_eq_right hne, one_mul, add_zero]
      · rw [h, ite_eq_left hEt_lt, ite_eq_right hne.symm, ite_eq_left rfl, one_mul, zero_add]
      · have hnot : ¬ hH.eigenvalues i < min E_s E_t + g_pair / 2 := by linarith only [h, hg]
        have hns : hH.eigenvalues i ≠ E_s := fun he => by linarith only [h, he, hEs_lt, hg]
        have hnt : hH.eigenvalues i ≠ E_t := fun he => by linarith only [h, he, hEt_lt, hg]
        rw [ite_eq_right hnot, ite_eq_right hns, ite_eq_right hnt, zero_mul, add_zero]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero,
      Finset.sum_const_zero, add_zero, add_zero, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
  have htr1 : (S_s.card : ℝ) + (S_t.card : ℝ) = 4 := by
    rw [hermFunGen_trace, ← Complex.ofReal_sum, Complex.ofReal_re] at htrP
    linarith only [htrP, hsum_P]
  have htr2 : (S_s.card : ℝ) * E_s + (S_t.card : ℝ) * E_t = E_s + 3 * E_t := by
    have hmul : hermFunGen hH f * H = hermFunGen hH (fun x => f x * x) := by
      simpa only [id_eq, hermFunGen_id] using hermFunGen_mul hH f id
    rw [hmul, hermFunGen_trace, ← Complex.ofReal_sum, Complex.ofReal_re] at htrPH
    linarith only [htrPH, hsum_PH]
  have hprod : ((S_s.card : ℝ) - 1) * (E_s - E_t) = 0 := by
    linear_combination htr2 - E_t * htr1
  have hSs_r : (S_s.card : ℝ) = 1 := by
    rcases mul_eq_zero.mp hprod with h | h
    · linarith only [h]
    · exact (hne (sub_eq_zero.mp h)).elim
  have hSs : S_s.card = 1 := by exact_mod_cast hSs_r
  have hSt : S_t.card = 3 := by
    have hSt_r : (S_t.card : ℝ) = 3 := by linarith only [htr1, hSs_r]
    exact_mod_cast hSt_r
  refine ⟨hSs, hSt, fun i => ?_⟩
  rcases heig i with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (lt_of_lt_of_le (max_lt hEs_lt hEt_lt) (by linarith only [h, hg])))

/-- Elementary inequality for `0 ≤ y ≤ 1`: `(1 / 2) * y ≤ 1 - exp(-y) ≤ y`. -/
private lemma one_sub_exp_neg_sandwich {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (1 / 2 : ℝ) * y ≤ 1 - Real.exp (-y) ∧ 1 - Real.exp (-y) ≤ y := by
  constructor
  · have h1 : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
    have hpos : 0 < y + 1 := by linarith only [hy0]
    have hinv : Real.exp (-y) ≤ (y + 1)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ hpos h1
    have h2 : (1 / 2 : ℝ) * y ≤ 1 - (y + 1)⁻¹ := by
      rw [show 1 - (y + 1)⁻¹ = y / (y + 1) by field_simp [hpos.ne']; ring]
      rw [le_div_iff₀ hpos]
      nlinarith only [hy0, hy1]
    linarith only [hinv, h2]
  · have h1 : -y + 1 ≤ Real.exp (-y) := Real.add_one_le_exp (-y)
    linarith only [h1]

/-- Elementary decay helper: for any `c > 0`, `A`, `K`, eventually `A * L^2 * exp(K * √L - c * L) ≤ 1`. -/
private lemma eventually_poly_sqrt_exp_neg_le_one (c A K : ℝ) (hc : 0 < c) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      A * (L : ℝ) ^ 2 * Real.exp (K * Real.sqrt (L : ℝ) - c * (L : ℝ)) ≤ 1 := by
  have h1 : Tendsto (fun L : ℕ => A * (L : ℝ) ^ 2 * Real.exp (K * Real.sqrt (L : ℝ) - c * (L : ℝ)))
      atTop (nhds 0) := by
    have h_clean : Tendsto (fun L : ℕ => |A| * ((L : ℝ) ^ 2 * Real.exp (-(c / 2) * (L : ℝ))))
        atTop (nhds 0) := by
      have hpow : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-x)) atTop (nhds 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      have hcomp := hpow.comp (Tendsto.const_mul_atTop (by positivity : 0 < c / 2) tendsto_natCast_atTop_atTop)
      have hmul := hcomp.const_mul (|A| / (c / 2) ^ 2)
      simp only [mul_zero] at hmul
      refine hmul.congr fun L => ?_
      dsimp only [Function.comp_apply]
      field_simp [(by positivity : (c / 2) ≠ 0)]
    refine squeeze_zero_norm' (a := fun L : ℕ => |A| * ((L : ℝ) ^ 2 * Real.exp (-(c / 2) * (L : ℝ)))) ?_ h_clean
    obtain ⟨L₁, hL₁⟩ := exists_nat_gt ((2 * |K| / c) ^ 2 + 1)
    filter_upwards [Filter.eventually_ge_atTop L₁] with L hL
    have hL_gt : (2 * |K| / c) ^ 2 < (L : ℝ) := by
      have : (L₁ : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
      linarith only [hL₁, this]
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have hsqrt_gt : 2 * |K| / c ≤ Real.sqrt (L : ℝ) := by
      calc 2 * |K| / c = Real.sqrt ((2 * |K| / c) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (L : ℝ) := Real.sqrt_le_sqrt hL_gt.le
    have hK_le : K * Real.sqrt (L : ℝ) ≤ (c / 2) * (L : ℝ) := by
      have hsq : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := Real.mul_self_sqrt hL_nn
      have hmul : 2 * |K| ≤ c * Real.sqrt (L : ℝ) := by
        have := mul_le_mul_of_nonneg_left hsqrt_gt hc.le
        rwa [mul_div_cancel₀ _ hc.ne'] at this
      have h1 : |K| * Real.sqrt (L : ℝ) ≤ (c / 2) * (L : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (L : ℝ))
        rw [mul_assoc c, hsq] at h
        linarith only [h]
      nlinarith only [h1, le_abs_self K, Real.sqrt_nonneg (L : ℝ)]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (L : ℝ)),
      abs_of_pos (Real.exp_pos _), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hK_le])) (sq_nonneg _))
      (abs_nonneg _)
  have hev := h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨L₀, hL₀⟩ := hev
  exact ⟨L₀, fun L hL => (hL₀ L hL).le⟩

set_option maxHeartbeats 800000 in
/-- **Core Single-Wire Coupling Proof (`single_wire_coupling_core`)**:
    Given `h_base : BaseTraceHyp`, ANY inverse-temperature slope `C_B ≥ 8` and odd-rate constants
    `(r_minus, r_plus, C_odd)` satisfying the gap thresholds against `openChainGap` and `g_pair`,
    produces uniform `(L_sw, C_sw)` such that for every `L ≥ L_sw` where BOTH `wM` and `wMX`
    obey the odd-rate bounds with `ρ ∈ [r_minus, r_plus]`, every isolated pair
    `pairSegs m d1 d2 halfLen` (`d1, d2 ∈ {1,2,3}`, `m ∈ [L, 2 L]`, `halfLen ∈ [L/3, 2 L]`) has:
    - exact sign `0 < (-1)^m * (E_t - E_s)`,
    - exact magnitude `ρ^m * exp(-C_sw * √L) ≤ |E_t - E_s| ≤ ρ^m * exp(C_sw * √L)`,
    - exact singlet/triplet multiplicities `(1, 3)` and uniform gap `g_pair`,
    - deterministic energies `E_s = pairEs m d1 d2 halfLen`, `E_t = pairEt m d1 d2 halfLen`! -/
theorem single_wire_coupling_core (h_base : BaseTraceHyp) :
    ∃ (g_ch g_pair C_pair c_exp : ℝ),
      0 < g_ch ∧ 0 < g_pair ∧ 0 < C_pair ∧ 0 < c_exp ∧
      ∀ {C_B r_minus r_plus C_odd : ℝ},
        8 ≤ C_B → 0 < r_minus → r_minus < r_plus → r_plus < 1 → 0 < C_odd →
        2 * (-Real.log r_minus) + 4 ≤ (C_B / 4) * g_ch →
        2 * (-Real.log r_minus) + 10 * Real.log 12 + 4 ≤ C_B * g_pair →
        ∃ (L_sw : ℕ) (hL_sw : 24 ≤ L_sw) (C_sw : ℝ), 0 < C_sw ∧
          ∀ (L : ℕ) (hL : L_sw ≤ L),
            let B : ℝ := C_B * (L : ℝ)
            ∀ {ρ : ℝ}, r_minus ≤ ρ → ρ ≤ r_plus →
              (∀ (k : ℕ) (hk : 0 < k), Even k → L / 4 ≤ k → k ≤ 8 * L →
                ρ ^ k * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ TransferParity.wM h_base B k hk ∧
                TransferParity.wM h_base B k hk ≤ ρ ^ k * Real.exp (C_odd * Real.sqrt (L : ℝ)) ∧
                TransferParity.wMX h_base B k hk ≤ ρ ^ k * Real.exp (C_odd * Real.sqrt (L : ℝ))) →
              ∀ (d1 d2 m halfLen : ℕ),
                1 ≤ d1 → d1 ≤ 3 → 1 ≤ d2 → d2 ≤ 3 →
                (hm_lo : L ≤ m) → m ≤ 2 * L → (hh_lo : L / 3 ≤ halfLen) → halfLen ≤ 2 * L →
                let segs := pairSegs m d1 d2 halfLen
                have hval : ValidSegs 2 segs := pairSegs_valid (by omega) (by omega)
                have hH := segsActHam_isHermitian 2 segs hval
                let E_s := pairEs m d1 d2 halfLen
                let E_t := pairEt m d1 d2 halfLen
                hermGroundEnergy hH = min E_s E_t ∧
                (Finset.univ.filter fun i => hH.eigenvalues i = E_s).card = 1 ∧
                (Finset.univ.filter fun i => hH.eigenvalues i = E_t).card = 3 ∧
                (∀ i, hH.eigenvalues i = E_s ∨ hH.eigenvalues i = E_t ∨
                  min E_s E_t + g_pair ≤ hH.eigenvalues i) ∧
                ((hermFunGen hH (fun x => if x < min E_s E_t + g_pair / 2 then 1 else 0)).trace).re = 4 ∧
                ((hermFunGen hH (fun x => if x < min E_s E_t + g_pair / 2 then 1 else 0) *
                  segsActHam 2 segs hval).trace).re / 4 = (E_s + 3 * E_t) / 4 ∧
                0 < (-1 : ℝ) ^ m * (E_t - E_s) ∧
                ρ ^ m * Real.exp (-C_sw * Real.sqrt (L : ℝ)) ≤ |E_t - E_s| ∧
                |E_t - E_s| ≤ ρ ^ m * Real.exp (C_sw * Real.sqrt (L : ℝ)) ∧
                |E_t - E_s| ≤ C_pair * Real.exp (-c_exp * (L : ℝ)) ∧
                (∃ (ψ_s : Fin (2 ^ 2) × (Fin (segsTotalDiamonds segs) → CellIdx) → ℂ)
                   (ψ_t : Fin 3 → Fin (2 ^ 2) × (Fin (segsTotalDiamonds segs) → CellIdx) → ℂ),
                  star ψ_s ⬝ᵥ ψ_s = 1 ∧
                  (∀ a : Fin 3, star ψ_s ⬝ᵥ ψ_t a = 0) ∧
                  (∀ a b : Fin 3, star (ψ_t a) ⬝ᵥ ψ_t b = if a = b then 1 else 0) ∧
                  segsActHam 2 segs hval *ᵥ ψ_s = ((E_s : ℝ) : ℂ) • ψ_s ∧
                  (∀ α : Fin 3, segsTotSpin 2 (segsTotalDiamonds segs) α *ᵥ ψ_s = 0) ∧
                  (∀ a : Fin 3, segsActHam 2 segs hval *ᵥ ψ_t a = ((E_t : ℝ) : ℂ) • ψ_t a ∧
                    segsTotSpinSq 2 (segsTotalDiamonds segs) *ᵥ ψ_t a = (2 : ℂ) • ψ_t a)) := by
  obtain ⟨g_ch, hg_ch, hopen_ge4, hopen_d⟩ := openChain_thermal_and_rot_bounds h_base
  obtain ⟨g_pair, C_pair, c_exp, L_pair, hL_pair24, hg_pair, hC_pair, hc_exp, hpair_spec⟩ :=
    pair_segsActHam_and_expP_low_space
  obtain ⟨C_b, c_b, hC_b, hc_b, hopen_asymp⟩ := TransferBuffer.openChainGroundEnergy_asymp h_base
  obtain ⟨c_off, C_off, L_off, hL_off24, hc_off, hC_off, hpair_off⟩ :=
    pair_groundEnergy_near_E_ref_P h_base
  -- Uniform finite bounds `M_aR` and `M_aP` on `|a_R|` and `|a_P|` over `d ∈ {1,2}`, `d1, d2 ∈ {1,2,3}`
  let aR_val : (d : ℕ) → (1 ≤ d) → (d ≤ 2) → ℝ := fun d h1 h2 =>
    StarJoining.starEnergyOffset h_base (.block d h1 h2) true -
    StarJoining.starEnergyOffset h_base (.block d h1 h2) false - 1 / 2
  let M_aR : ℝ := max |aR_val 1 le_rfl (by omega)| |aR_val 2 (by omega) le_rfl|
  have hM_aR_nn : 0 ≤ M_aR := le_trans (abs_nonneg _) (le_max_left _ _)
  let fQ_diff : (d : ℕ) → (1 ≤ d) → (d ≤ 3) → ℝ := fun d h1 h3 =>
    StarJoining.starEnergyOffset h_base (.qubit d h1 h3) true -
    StarJoining.starEnergyOffset h_base (.qubit d h1 h3) false
  let M_fQ : ℝ := max |fQ_diff 1 le_rfl (by omega)|
    (max |fQ_diff 2 (by omega) (by omega)| |fQ_diff 3 (by omega) le_rfl|)
  let M_aP : ℝ := 2 * M_fQ + 2
  have hM_fQ_nn : 0 ≤ M_fQ := le_trans (abs_nonneg _) (le_max_left _ _)
  have hM_aP_nn : 0 ≤ M_aP := by dsimp [M_aP]; linarith only [hM_fQ_nn]
  have hfQ_le : ∀ (d : ℕ) (h1 : 1 ≤ d) (h3 : d ≤ 3), |fQ_diff d h1 h3| ≤ M_fQ := fun d h1 h3 => by
    have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have haR_le : ∀ (d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ 2), |aR_val d h1 h2| ≤ M_aR := fun d h1 h2 => by
    have : d = 1 ∨ d = 2 := by omega
    rcases this with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have haP_le : ∀ (d1 d2 : ℕ) (h11 : 1 ≤ d1) (h13 : d1 ≤ 3) (h21 : 1 ≤ d2) (h23 : d2 ≤ 3),
      |fQ_diff d1 h11 h13 + fQ_diff d2 h21 h23 - ((2 + ((d1 - 1) + (d2 - 1)) : ℕ) : ℝ) / 4| ≤ M_aP := by
    intro d1 d2 h11 h13 h21 h23
    have h1 := hfQ_le d1 h11 h13
    have h2 := hfQ_le d2 h21 h23
    have h3 : (((2 + ((d1 - 1) + (d2 - 1)) : ℕ) : ℝ) / 4) ≤ 2 := by
      have : 2 + ((d1 - 1) + (d2 - 1)) ≤ 8 := by omega
      have hcast : ((2 + ((d1 - 1) + (d2 - 1)) : ℕ) : ℝ) ≤ 8 := by exact_mod_cast this
      linarith only [hcast]
    have h3nn : 0 ≤ (((2 + ((d1 - 1) + (d2 - 1)) : ℕ) : ℝ) / 4) := by positivity
    have htr := abs_sub_le (fQ_diff d1 h11 h13 + fQ_diff d2 h21 h23) 0
      (((2 + ((d1 - 1) + (d2 - 1)) : ℕ) : ℝ) / 4)
    have htr2 := abs_add_le (fQ_diff d1 h11 h13) (fQ_diff d2 h21 h23)
    rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg h3nn] at htr
    dsimp [M_aP]; linarith only [h1, h2, h3, htr, htr2]
  refine ⟨g_ch, g_pair, C_pair, c_exp, hg_ch, hg_pair, hC_pair, hc_exp, ?_⟩
  intro C_B r_minus r_plus C_odd hCB8 hrm hrmp hrp1 hCodd hCB_ch hCB_pair
  have hCB2 : 2 ≤ C_B := by linarith only [hCB8]
  -- Obtain `lem_move_R` and `lem_move_P`
  obtain ⟨c_R, C_LR, C_αR, b₀_R, K_hiR, L_R, hLR16, _, _, _, _, _, hmove_R⟩ :=
    lem_move_R h_base hCB2 hrm hrmp hrp1 hCodd
  obtain ⟨c_P, C_LP, C_αP, b₀_P, K_hiP, L_P, hLP144, _, _, _, _, hKhiP_pos, hmove_P⟩ :=
    lem_move_P h_base hCB2 hrm hrmp hrp1 hCodd
  -- Chain constants `K_0, k_1, K_1, C_glue, K_2, k_2, K_3, K_4`
  let K_0 : ℝ := 2 * C_odd + |Real.log (2 * r_minus ^ 2)| + 1
  let k_1 : ℕ := TransferParity.moveFlipMax c_R C_LR C_αR b₀_R K_0
  let K_1 : ℝ := max 0 (TransferParity.moveFlipRate b₀_R K_0)
  let C_glue : ℝ := 2 * C_B * (k_1 : ℝ) * (M_aR + 2 + M_aP)
  let K_2 : ℝ := K_1 + C_glue + 10
  let k_2 : ℕ := TransferParity.moveFlipMax c_P C_LP C_αP b₀_P K_2
  let K_3 : ℝ := max 0 (TransferParity.moveFlipRate b₀_P K_2)
  let K_4 : ℝ := K_3 + 2 * C_B * (k_2 : ℝ) * M_aP
  have hK1_nn_base : 0 ≤ K_1 := le_max_left _ _
  have hK3_nn_base : 0 ≤ K_3 := le_max_left _ _
  have hK4_nn_base : 0 ≤ K_4 := add_nonneg hK3_nn_base (by positivity)
  let C_sw : ℝ := max (K_4 + 1) (K_hiP + 1)
  have hC_sw_pos : 0 < C_sw := lt_of_lt_of_le (by linarith only [hKhiP_pos]) (le_max_right _ _)
  -- Collect asymptotic thresholds for `L`:
  -- (1) `C_B * L * C_b * exp(-c_b * (L/3)) ≤ 1/10` (detached open-chain ground energy errors)
  obtain ⟨L_det1, hL_det1⟩ := eventually_poly_sqrt_exp_neg_le_one (c_b / 4) (10 * C_B * C_b) 0 (by positivity)
  -- (2) `144 * exp(-g_ch * C_B * L) ≤ 1` (small `d ∈ {1,2}` thermal tail)
  obtain ⟨L_det2, hL_det2⟩ := eventually_poly_sqrt_exp_neg_le_one (C_B * g_ch) 144 0 (by positivity)
  -- (3) `C_B * L * C_off * exp(-c_off * L) ≤ 1/2` (pair ground energy near `E_ref_P true`)
  obtain ⟨L_offB, hL_offB⟩ := eventually_poly_sqrt_exp_neg_le_one c_off (2 * C_B * C_off) 0 hc_off
  -- (4) `160 * (C_B * L)^2 * exp((C_glue + K_1) * √L - 4 * L) ≤ 1` (glue error term)
  obtain ⟨L_glue, hL_glue⟩ := eventually_poly_sqrt_exp_neg_le_one 4 (160 * C_B ^ 2) (C_glue + K_1) (by norm_num)
  -- (5) `16 * exp(K_4 * √L - 4 * L) ≤ 1` (pair rotated trace excited error)
  obtain ⟨L_exc, hL_exc⟩ := eventually_poly_sqrt_exp_neg_le_one 4 16 K_4 (by norm_num)
  -- (6) `C_B * L * C_pair * exp(-c_exp * L) ≤ 1/2` (`B * |E_t - E_s| ≤ 1/2`)
  obtain ⟨L_small, hL_small⟩ := eventually_poly_sqrt_exp_neg_le_one c_exp (2 * C_B * C_pair) 0 hc_exp
  -- (7) `4 * C_B * L ≤ exp(√L)`: use `x^2/2 ≤ exp x` on `x = √L / 2`? Or `eventually_poly_sqrt_exp_neg_le_one`
  --     on `4 * C_B * L * exp(-√L) ≤ 1`: simply pick `L ≥ (8 * C_B + 1)^2` since `exp(√L) ≥ (√L)^3 / 6`!
  let L_logB : ℕ := Nat.ceil ((24 * C_B + 1) ^ 2) + 1
  let L_sw : ℕ := max (max (max L_pair L_off) (max L_R L_P))
    (max (max L_det1 L_det2) (max (max L_offB L_glue) (max (max L_exc L_small) (max L_logB 144))))
  have hL_sw24 : 24 ≤ L_sw := by dsimp [L_sw]; omega
  refine ⟨L_sw, hL_sw24, C_sw, hC_sw_pos, ?_⟩
  intro L hL B ρ hρ_lo hρ_hi hodd_all d1 d2 m halfLen hd11 hd13 hd21 hd23 hm_lo hm_hi hh_lo hh_hi
    segs hval hH E_s E_t
  have hL_pair : L_pair ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL
  have hL_off : L_off ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL
  have hL_R : L_R ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hL_P : L_P ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hL_r := le_trans (le_max_right _ _) hL
  have hL_d1 : L_det1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_r
  have hL_d2 : L_det2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_r
  have hL_r2 := le_trans (le_max_right _ _) hL_r
  have hL_oB : L_offB ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_r2
  have hL_gl : L_glue ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_r2
  have hL_r3 := le_trans (le_max_right _ _) hL_r2
  have hL_ex : L_exc ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_r3
  have hL_sm : L_small ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_r3
  have hL_lg : L_logB ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_r3
  have hL144 : 144 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_r3
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hrm hρ_lo
  have hρ_lt1 : ρ < 1 := lt_of_le_of_lt hρ_hi hrp1
  -- Basic `n = Nat.sqrt L` and `τ = B / n` inequalities
  let n : ℕ := Nat.sqrt L
  let τ : ℝ := B / (n : ℝ)
  have hn12 : 12 ≤ n := Nat.le_sqrt.mpr (by omega)
  have hn_pos : 0 < n := by omega
  have hsq_le : n * n ≤ L := Nat.sqrt_le L
  have hL_lt : L < (n + 1) * (n + 1) := Nat.lt_succ_sqrt L
  have hn_le_sqrt : (n : ℝ) ≤ Real.sqrt (L : ℝ) := by
    have h1 : (n : ℝ) ^ 2 ≤ (L : ℝ) := by rw [sq]; exact_mod_cast hsq_le
    calc (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg n)).symm
      _ ≤ Real.sqrt (L : ℝ) := Real.sqrt_le_sqrt h1
  have hsqrt_le_2n : Real.sqrt (L : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (L : ℝ) ≤ (2 * (n : ℝ)) ^ 2 := by
      have : L ≤ 4 * (n * n) := by nlinarith only [hL_lt, hn12]
      have hcast : (L : ℝ) ≤ 4 * ((n : ℝ) * (n : ℝ)) := by exact_mod_cast this
      linarith only [hcast]
    calc Real.sqrt (L : ℝ) ≤ Real.sqrt ((2 * (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 2 * (n : ℝ) := Real.sqrt_sq (by positivity)
  have hnτ_eq : (n : ℝ) * τ = B := by
    dsimp only [τ]; field_simp [(Nat.cast_pos.mpr hn_pos).ne']
  have hτ_nn : 0 ≤ τ := by dsimp only [τ]; positivity
  have hτ_le : τ ≤ 2 * C_B * (n : ℝ) := by
    dsimp only [τ, B]
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
    have h1 : L ≤ 2 * (n * n) := by nlinarith only [hL_lt, hn12]
    have hcast : (L : ℝ) ≤ 2 * ((n : ℝ) * (n : ℝ)) := by exact_mod_cast h1
    nlinarith only [hcast, hCB8]
  -- Helper: `ρ⁻¹ ^ m ≤ exp(2 * (-log r_minus) * L)`
  have hρ_inv_m : ρ⁻¹ ^ m ≤ Real.exp (2 * (-Real.log r_minus) * (L : ℝ)) := by
    have h1 : ρ⁻¹ ≤ r_minus⁻¹ := inv_anti₀ hrm hρ_lo
    have h2 : r_minus⁻¹ = Real.exp (-Real.log r_minus) := by
      rw [Real.exp_neg, Real.exp_log hrm]
    have hm_le_2L : (m : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hm_hi
    have hlog_pos : 0 < -Real.log r_minus := neg_pos.mpr (Real.log_neg hrm (lt_trans hrmp hrp1))
    calc ρ⁻¹ ^ m ≤ (r_minus⁻¹) ^ m := pow_le_pow_left₀ (inv_nonneg.mpr hρ_pos.le) h1 m
      _ = Real.exp ((m : ℝ) * (-Real.log r_minus)) := by rw [h2, ← Real.exp_nat_mul]
      _ ≤ Real.exp (2 * (-Real.log r_minus) * (L : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith only [hm_le_2L, hlog_pos])
  -- Helper: detached open-chain normalization for any `k ∈ [L/3, 2L]`
  have hdet_open : ∀ {k : ℕ}, L / 3 ≤ k → k ≤ 2 * L →
      Real.exp (-(1 / 10 : ℝ)) ≤
        Real.exp (B * ((k : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base)) * openPartFn k B ∧
      Real.exp (B * ((k : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base)) * openPartFn k B ≤
        2 * Real.exp (1 / 10 : ℝ) ∧
      1 - (LoopExpansion.chainGlobalRot k *
          NormedSpace.exp (((-B : ℝ) : ℂ) • openChainHam k)).trace.re / openPartFn k B ≤
        2 * Real.exp (-(C_B / 4 * g_ch) * (L : ℝ)) := by
    intro k hk_lo hk_hi
    have hk4 : 4 ≤ k := by omega
    have hB_3k : (C_B / 4) * (L : ℝ) ≤ B - 3 * (k : ℝ) := by
      have hk2L : (k : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hk_hi
      dsimp only [B]; nlinarith only [hCB8, hk2L, hL_pos]
    have h3k_le_B : 3 * (k : ℝ) ≤ B := by
      have : (0 : ℝ) ≤ (C_B / 4) * (L : ℝ) := by positivity
      linarith only [hB_3k, this]
    obtain ⟨hZ_lo, hZ_hi, hrot⟩ := hopen_ge4 hk4 h3k_le_B
    have hE_diff : |B * (((k : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base) -
        openChainGroundEnergy k)| ≤ 1 / 10 := by
      rw [abs_mul, abs_of_pos hB_pos, abs_sub_comm]
      have ha := hopen_asymp k (by omega)
      have hcb_le : -c_b * (k : ℝ) ≤ -(c_b / 4) * (L : ℝ) := by
        have h4k : L ≤ 4 * k := by omega
        have hcast : (L : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast h4k
        nlinarith only [hc_b, hcast]
      have hbd1 : 10 * C_B * C_b * (L : ℝ) ^ 2 * Real.exp (-(c_b / 4) * (L : ℝ)) ≤ 1 := by
        simpa [neg_mul] using hL_det1 L hL_d1
      have hL_le_L2 : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL_ge1]
      calc B * |openChainGroundEnergy k - ((k : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base)|
          ≤ (C_B * (L : ℝ)) * (C_b * Real.exp (-c_b * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left ha hB_pos.le
        _ ≤ (C_B * (L : ℝ) ^ 2) * (C_b * Real.exp (-(c_b / 4) * (L : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL_le_L2 (by linarith only [hCB8]))
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcb_le) hC_b.le)
              (by positivity) (by positivity)
        _ = (1 / 10 : ℝ) * (10 * C_B * C_b * (L : ℝ) ^ 2 * Real.exp (-(c_b / 4) * (L : ℝ))) := by ring
        _ ≤ (1 / 10 : ℝ) * 1 := mul_le_mul_of_nonneg_left hbd1 (by norm_num)
        _ = 1 / 10 := mul_one _
    have hsplit : Real.exp (B * ((k : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base)) * openPartFn k B =
        Real.exp (B * (((k : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base) - openChainGroundEnergy k)) *
          (Real.exp (B * openChainGroundEnergy k) * openPartFn k B) := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hZ_norm_lo : 1 ≤ Real.exp (B * openChainGroundEnergy k) * openPartFn k B := by
      calc (1 : ℝ) = Real.exp (B * openChainGroundEnergy k) * Real.exp (-B * openChainGroundEnergy k) := by
              rw [← Real.exp_add, show B * openChainGroundEnergy k + -B * openChainGroundEnergy k = 0 by ring, Real.exp_zero]
        _ ≤ Real.exp (B * openChainGroundEnergy k) * openPartFn k B :=
              mul_le_mul_of_nonneg_left hZ_lo (Real.exp_pos _).le
    have hZ_norm_hi : Real.exp (B * openChainGroundEnergy k) * openPartFn k B ≤ 2 := by
      have hexp1 : Real.exp (-g_ch * (B - 3 * (k : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith only [hg_ch, h3k_le_B])
      calc Real.exp (B * openChainGroundEnergy k) * openPartFn k B
          ≤ Real.exp (B * openChainGroundEnergy k) *
              (Real.exp (-B * openChainGroundEnergy k) * (1 + Real.exp (-g_ch * (B - 3 * (k : ℝ))))) :=
            mul_le_mul_of_nonneg_left hZ_hi (Real.exp_pos _).le
        _ = 1 + Real.exp (-g_ch * (B - 3 * (k : ℝ))) := by
            rw [← mul_assoc, ← Real.exp_add,
              show B * openChainGroundEnergy k + -B * openChainGroundEnergy k = 0 by ring,
              Real.exp_zero, one_mul]
        _ ≤ 2 := by linarith only [hexp1]
    have hrot_L : 1 - (LoopExpansion.chainGlobalRot k *
          NormedSpace.exp (((-B : ℝ) : ℂ) • openChainHam k)).trace.re / openPartFn k B ≤
        2 * Real.exp (-(C_B / 4 * g_ch) * (L : ℝ)) := by
      refine le_trans hrot (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      nlinarith only [hg_ch, hB_3k]
    refine ⟨?_, ?_, hrot_L⟩
    · rw [hsplit]
      calc Real.exp (-(1 / 10 : ℝ)) = Real.exp (-(1 / 10 : ℝ)) * 1 := (mul_one _).symm
        _ ≤ Real.exp (B * (((k : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base) - openChainGroundEnergy k)) *
              (Real.exp (B * openChainGroundEnergy k) * openPartFn k B) :=
            mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp hE_diff).1) hZ_norm_lo (by norm_num) (Real.exp_pos _).le
    · rw [hsplit]
      calc Real.exp (B * (((k : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base) - openChainGroundEnergy k)) *
              (Real.exp (B * openChainGroundEnergy k) * openPartFn k B)
          ≤ Real.exp (1 / 10 : ℝ) * 2 :=
            mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp hE_diff).2) hZ_norm_hi
              (by positivity) (Real.exp_pos _).le
        _ = 2 * Real.exp (1 / 10 : ℝ) := mul_comm _ _
  -- === STEP 1: All-on Ring → sparse `T` via `lem_move_R` ===
  let d : ℕ := if Even m then 2 else 1
  have hd1 : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
  have hd2 : d ≤ 2 := by dsimp [d]; split_ifs <;> omega
  have heven_md : Even (m + d) := by
    dsimp [d]; split_ifs with h
    · rcases h with ⟨q, rfl⟩; exact ⟨q + 1, by omega⟩
    · rw [Nat.not_even_iff_odd] at h; rcases h with ⟨q, rfl⟩; exact ⟨q + 1, by omega⟩
  have h2n_lt_m : 2 * n < m := by nlinarith only [hsq_le, hn12, hm_lo]
  have h2kw : 0 < 2 * (m - 2 * n) := by omega
  have h2kw_lo : L / 4 ≤ 2 * (m - 2 * n) := by
    have h4n : 4 * n ≤ L := by nlinarith only [hsq_le, hn12]
    omega
  have hwM_2kw : Real.sqrt (TransferParity.wM h_base B (2 * (m - 2 * n)) h2kw) ≤
      ρ ^ (m - 2 * n) * Real.exp (C_odd * Real.sqrt (L : ℝ)) := by
    have hbd := (hodd_all (2 * (m - 2 * n)) h2kw ⟨m - 2 * n, by omega⟩ h2kw_lo (by omega)).2.1
    have hsq : TransferParity.wM h_base B (2 * (m - 2 * n)) h2kw ≤
        (ρ ^ (m - 2 * n) * Real.exp (C_odd * Real.sqrt (L : ℝ))) ^ 2 := by
      calc TransferParity.wM h_base B (2 * (m - 2 * n)) h2kw
          ≤ ρ ^ (2 * (m - 2 * n)) * Real.exp (C_odd * Real.sqrt (L : ℝ)) := hbd
        _ ≤ ρ ^ (2 * (m - 2 * n)) * Real.exp (2 * C_odd * Real.sqrt (L : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hCodd, Real.sqrt_nonneg (L : ℝ)]))
              (pow_nonneg hρ_pos.le _)
        _ = (ρ ^ (m - 2 * n) * Real.exp (C_odd * Real.sqrt (L : ℝ))) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm (m - 2 * n) 2, ← Real.exp_nat_mul]; congr 2; ring
    calc Real.sqrt (TransferParity.wM h_base B (2 * (m - 2 * n)) h2kw)
        ≤ Real.sqrt ((ρ ^ (m - 2 * n) * Real.exp (C_odd * Real.sqrt (L : ℝ))) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ρ ^ (m - 2 * n) * Real.exp (C_odd * Real.sqrt (L : ℝ)) :=
          Real.sqrt_sq (mul_nonneg (pow_nonneg hρ_pos.le _) (Real.exp_pos _).le)
  have hwMX_2kw : Real.sqrt (TransferParity.wMX h_base B (2 * (m - 2 * n)) h2kw) ≤
      ρ ^ (m - 2 * n) * Real.exp (C_odd * Real.sqrt (L : ℝ)) := by
    have hbd := (hodd_all (2 * (m - 2 * n)) h2kw ⟨m - 2 * n, by omega⟩ h2kw_lo (by omega)).2.2
    have hsq : TransferParity.wMX h_base B (2 * (m - 2 * n)) h2kw ≤
        (ρ ^ (m - 2 * n) * Real.exp (C_odd * Real.sqrt (L : ℝ))) ^ 2 := by
      calc TransferParity.wMX h_base B (2 * (m - 2 * n)) h2kw
          ≤ ρ ^ (2 * (m - 2 * n)) * Real.exp (C_odd * Real.sqrt (L : ℝ)) := hbd
        _ ≤ ρ ^ (2 * (m - 2 * n)) * Real.exp (2 * C_odd * Real.sqrt (L : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hCodd, Real.sqrt_nonneg (L : ℝ)]))
              (pow_nonneg hρ_pos.le _)
        _ = (ρ ^ (m - 2 * n) * Real.exp (C_odd * Real.sqrt (L : ℝ))) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm (m - 2 * n) 2, ← Real.exp_nat_mul]; congr 2; ring
    calc Real.sqrt (TransferParity.wMX h_base B (2 * (m - 2 * n)) h2kw)
        ≤ Real.sqrt ((ρ ^ (m - 2 * n) * Real.exp (C_odd * Real.sqrt (L : ℝ))) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ρ ^ (m - 2 * n) * Real.exp (C_odd * Real.sqrt (L : ℝ)) :=
          Real.sqrt_sq (mul_nonneg (pow_nonneg hρ_pos.le _) (Real.exp_pos _).le)
  have hFR_all_lb : Real.exp (-K_0 * (n : ℝ)) ≤
      ‖F_R h_base m d (by omega) hd1 hd2 ρ τ (fun _ : Fin n => true)‖ := by
    have hwM_md := (hodd_all (m + d) (by omega) heven_md (by omega) (by omega)).1
    have hwM_nn : 0 ≤ TransferParity.wM h_base B (m + d) (by omega) :=
      le_trans (mul_nonneg (pow_nonneg hρ_pos.le _) (Real.exp_pos _).le) hwM_md
    rw [norm_F_R_all_on_eq h_base m d (by omega) hd1 hd2 hρ_pos hnτ_eq hwM_nn]
    have hρd : r_minus ^ 2 ≤ ρ ^ d := by
      have h1 : r_minus ^ 2 ≤ r_minus ^ d := by
        have : d = 1 ∨ d = 2 := by omega
        rcases this with hd_eq | hd_eq
        · rw [hd_eq, pow_one, sq]; nlinarith only [hrm, hrmp, hrp1]
        · rw [hd_eq]
      exact le_trans h1 (pow_le_pow_left₀ hrm.le hρ_lo d)
    have h2r_pos : 0 < 2 * r_minus ^ 2 := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h2r_exp : Real.exp (-(|Real.log (2 * r_minus ^ 2)| + 1) * (n : ℝ)) ≤ 2 * r_minus ^ 2 := by
      calc Real.exp (-(|Real.log (2 * r_minus ^ 2)| + 1) * (n : ℝ))
          ≤ Real.exp (Real.log (2 * r_minus ^ 2)) := by
            refine Real.exp_le_exp.mpr ?_
            have hlo : -|Real.log (2 * r_minus ^ 2)| ≤ Real.log (2 * r_minus ^ 2) := neg_abs_le _
            nlinarith only [hlo, hn1, abs_nonneg (Real.log (2 * r_minus ^ 2))]
        _ = 2 * r_minus ^ 2 := Real.exp_log h2r_pos
    have hpow_cancel : ρ⁻¹ ^ m * ρ ^ (m + d) = ρ ^ d := by
      rw [pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ_pos.ne', one_pow, one_mul]
    calc Real.exp (-K_0 * (n : ℝ))
        = Real.exp (-(|Real.log (2 * r_minus ^ 2)| + 1) * (n : ℝ)) *
            Real.exp (-C_odd * (2 * (n : ℝ))) := by
          dsimp only [K_0]; rw [← Real.exp_add]; congr 1; ring
      _ ≤ (2 * r_minus ^ 2) * Real.exp (-C_odd * Real.sqrt (L : ℝ)) :=
          mul_le_mul h2r_exp (Real.exp_le_exp.mpr (by nlinarith only [hCodd, hsqrt_le_2n]))
            (Real.exp_pos _).le h2r_pos.le
      _ ≤ (2 * ρ ^ d) * Real.exp (-C_odd * Real.sqrt (L : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hρd]) (Real.exp_pos _).le
      _ = 2 * ρ⁻¹ ^ m * (ρ ^ (m + d) * Real.exp (-C_odd * Real.sqrt (L : ℝ))) := by
          rw [← hpow_cancel]; ring
      _ ≤ 2 * ρ⁻¹ ^ m * TransferParity.wM h_base B (m + d) (by omega) :=
          mul_le_mul_of_nonneg_left hwM_md (by positivity)
  have hR_res := hmove_R L hL_R m d (by omega) hd1 hd2 hm_lo hm_hi hρ_lo hρ_hi hwM_2kw
  obtain ⟨T, hT_card, hFR_T_raw⟩ := hR_res.2 K_0 (fun _ => false) (fun _ => true) hFR_all_lb
  have hFR_T : Real.exp (-K_1 * (n : ℝ)) ≤
      ‖F_R h_base m d (by omega) hd1 hd2 ρ τ (TransferParity.flipCfg (fun _ => false) T)‖ :=
    le_trans (Real.exp_le_exp.mpr (by
      nlinarith only [le_max_right (0 : ℝ) (TransferParity.moveFlipRate b₀_R K_0), Nat.cast_nonneg (α := ℝ) n]))
      hFR_T_raw
  let u_T : Fin n → Bool := TransferParity.flipCfg (fun _ => false) T
  have hcfg_uT : cfgToFinset u_T = T := by
    ext j; simp [cfgToFinset, u_T, TransferParity.flipCfg]
  -- === STEP 2: `ring_le_pair_glue` transferring `F_R(T)` → `F_P(T)` ===
  let kArms : ℕ := (d1 - 1) + (d2 - 1)
  have hkArms_le4 : kArms ≤ 4 := by dsimp [kArms]; omega
  have hFP_T : Real.exp (-K_2 * (n : ℝ)) ≤
      ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (by omega) (by omega) ρ τ u_T‖ := by
    -- Detached factor upper bound for `R` (`c_R ≤ 8`) and lower bound for `P` (`c_P ≥ 1`)
    have hcR_le : Real.exp (B * E_ref_R h_base m d hd1 hd2 false) *
        LoopExpansion.expRZ m d (by omega) (by omega) τ (∅ : Finset (Fin n)) ≤ 8 := by
      rw [expRZ_empty_eq_mul_openPartFn m d (by omega) (by omega) heven_md hτ_nn, hnτ_eq]
      have hEref0 : E_ref_R h_base m d hd1 hd2 false =
          ((m : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base) + openChainGroundEnergy d := by
        unfold E_ref_R; rw [starEnergyOffset_block_false h_base hd1 hd2]; ring
      rw [hEref0, mul_add, Real.exp_add]
      have hm_bd := (hdet_open (by omega : L / 3 ≤ m) hm_hi).2.1
      have hd_bd := (hopen_d hd1 hd2 hB_pos.le).2
      have h144_le1 : 144 * Real.exp (-g_ch * B) ≤ 1 := by
        have hbd2 := hL_det2 L hL_d2
        simp only [zero_mul, zero_sub] at hbd2
        have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL_ge1]
        have harg : -g_ch * B = -(C_B * g_ch * (L : ℝ)) := by dsimp only [B]; ring
        rw [harg]
        calc 144 * Real.exp (-(C_B * g_ch * (L : ℝ)))
            ≤ 144 * (L : ℝ) ^ 2 * Real.exp (-(C_B * g_ch * (L : ℝ))) := by
              nlinarith only [hL2, Real.exp_pos (-(C_B * g_ch * (L : ℝ)))]
          _ ≤ 1 := hbd2
      have hd_norm : Real.exp (B * openChainGroundEnergy d) * openPartFn d B ≤ 2 := by
        calc Real.exp (B * openChainGroundEnergy d) * openPartFn d B
            ≤ Real.exp (B * openChainGroundEnergy d) *
                (Real.exp (-B * openChainGroundEnergy d) * (1 + 144 * Real.exp (-g_ch * B))) :=
              mul_le_mul_of_nonneg_left hd_bd (Real.exp_pos _).le
          _ = 1 + 144 * Real.exp (-g_ch * B) := by
              rw [← mul_assoc, ← Real.exp_add,
                show B * openChainGroundEnergy d + -B * openChainGroundEnergy d = 0 by ring,
                Real.exp_zero, one_mul]
          _ ≤ 2 := by linarith only [h144_le1]
      have hexp10 : Real.exp (1 / 10 : ℝ) ≤ 2 := by
        have h1 : (1 - (1 / 10 : ℝ)) ≤ Real.exp (-(1 / 10 : ℝ)) := by
          linarith only [Real.add_one_le_exp (-(1 / 10 : ℝ))]
        rw [Real.exp_neg] at h1
        have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 10) (by linarith only [h1] : (9 / 10 : ℝ) ≤ (Real.exp (1 / 10 : ℝ))⁻¹)
        rw [inv_inv] at h2; norm_num at h2; linarith only [h2]
      calc Real.exp (B * ((m : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base)) *
              Real.exp (B * openChainGroundEnergy d) * (openPartFn m B * openPartFn d B)
          = (Real.exp (B * ((m : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base)) * openPartFn m B) *
              (Real.exp (B * openChainGroundEnergy d) * openPartFn d B) := by ring
        _ ≤ (2 * Real.exp (1 / 10 : ℝ)) * 2 :=
            mul_le_mul hm_bd hd_norm (mul_nonneg (Real.exp_pos _).le (openPartFn_pos d B).le) (by positivity)
        _ ≤ (2 * 2) * 2 := by nlinarith only [hexp10]
        _ = 8 := by norm_num
    have hcP_ge : (1 : ℝ) ≤
        Real.exp (B * E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 false) *
          LoopExpansion.expPZ m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
            (pairArmSide d1 d2) τ (∅ : Finset (Fin n)) := by
      rw [expPZ_empty_eq_mul_openPartFn m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
        (pairArmSide d1 d2) hτ_nn, hnτ_eq]
      have hEref0 : E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 false =
          ((m : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base) +
          (kArms : ℝ) * ((halfLen : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base) := by
        unfold E_ref_P
        rw [starEnergyOffset_qubit_false h_base hd11 hd13, starEnergyOffset_qubit_false h_base hd21 hd23]
        have h1 : kArms + d1 + d2 = 2 + 2 * kArms := by dsimp [kArms]; omega
        have hcast : (kArms : ℝ) + (d1 : ℝ) + (d2 : ℝ) = 2 + 2 * (kArms : ℝ) := by exact_mod_cast h1
        dsimp only [kArms] at hcast ⊢; push_cast at hcast ⊢
        linear_combination boundaryEnergy h_base * hcast
      have hm_lo_b := (hdet_open (by omega : L / 3 ≤ m) hm_hi).1
      have hh_lo_b := (hdet_open hh_lo hh_hi).1
      have hprod_eq : Real.exp (B * E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 false) *
            (4 * openPartFn m B * ∏ _r : Fin kArms, openPartFn halfLen B) =
          4 * (Real.exp (B * ((m : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base)) * openPartFn m B) *
            (Real.exp (B * ((halfLen : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base)) *
              openPartFn halfLen B) ^ kArms := by
        rw [hEref0, mul_add, Real.exp_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          mul_pow, ← Real.exp_nat_mul]
        have hrew : B * ((kArms : ℝ) * ((halfLen : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base)) =
            (kArms : ℝ) * (B * ((halfLen : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base)) := by ring
        rw [hrew]; ring
      rw [hprod_eq]
      have hpow_ge : Real.exp (-(4 / 10 : ℝ)) ≤ Real.exp (-(1 / 10 : ℝ)) ^ kArms := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have h4 : (kArms : ℝ) ≤ 4 := by exact_mod_cast hkArms_le4
        linarith only [h4]
      have h4exp : (1 : ℝ) ≤ 4 * Real.exp (-(1 / 2 : ℝ)) := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith only [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        linarith only [h1]
      calc (1 : ℝ) ≤ 4 * Real.exp (-(1 / 2 : ℝ)) := h4exp
        _ = 4 * Real.exp (-(1 / 10 : ℝ)) * Real.exp (-(4 / 10 : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; norm_num
        _ ≤ 4 * (Real.exp (B * ((m : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base)) * openPartFn m B) *
              (Real.exp (B * ((halfLen : ℝ) * bulkEnergy h_base + 2 * boundaryEnergy h_base)) *
                openPartFn halfLen B) ^ kArms :=
            mul_le_mul (mul_le_mul_of_nonneg_left hm_lo_b (by norm_num))
              (le_trans hpow_ge (pow_le_pow_left₀ (Real.exp_pos _).le hh_lo_b kArms))
              (Real.exp_pos _).le
              (mul_nonneg (by norm_num) (mul_nonneg (Real.exp_pos _).le (openPartFn_pos m B).le))
    -- Apply `LoopExpansion.ring_le_pair_glue`
    have hδ_wire := (hdet_open (by omega : L / 3 ≤ m) hm_hi).2.2
    have hδ_arm := (hdet_open hh_lo hh_hi).2.2
    have hglue := LoopExpansion.ring_le_pair_glue m d (by omega) (by omega) heven_md
      kArms (fun _ => halfLen) (fun _ => by omega) (pairArmSide d1 d2) hτ_nn T
      (δ_wire := 2 * Real.exp (-(C_B / 4 * g_ch) * (L : ℝ)))
      (δ_arm := fun _ => 2 * Real.exp (-(C_B / 4 * g_ch) * (L : ℝ)))
      (by positivity) (fun _ => by positivity)
      (by rwa [hnτ_eq]) (fun _ => by rwa [hnτ_eq])
    -- Bound `t_T ≤ 2 * C_B * k_1 * n` and `t_T ≤ B`
    have htT_nn : 0 ≤ LoopExpansion.activeTime τ T :=
      mul_nonneg hτ_nn (Nat.cast_nonneg _)
    have htT_le_n : LoopExpansion.activeTime τ T ≤ 2 * C_B * (k_1 : ℝ) * (n : ℝ) := by
      unfold LoopExpansion.activeTime
      have hcard_r : (T.card : ℝ) ≤ (k_1 : ℝ) := by exact_mod_cast hT_card
      calc τ * (T.card : ℝ) ≤ (2 * C_B * (n : ℝ)) * (k_1 : ℝ) :=
            mul_le_mul hτ_le hcard_r (Nat.cast_nonneg _) (by positivity)
        _ = 2 * C_B * (k_1 : ℝ) * (n : ℝ) := by ring
    have htT_le_B : LoopExpansion.activeTime τ T ≤ B := by
      unfold LoopExpansion.activeTime
      have hcard_r : (T.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (Finset.card_le_univ T) (by simp [n]))
      calc τ * (T.card : ℝ) ≤ τ * (n : ℝ) := mul_le_mul_of_nonneg_left hcard_r hτ_nn
        _ = B := by rw [mul_comm, hnτ_eq]
    -- Convert `hFR_T` and `hglue` using Eq. `eq:signal-scale`
    have hscaleR := norm_F_R_eq_signal_scale h_base m d (by omega) hd1 hd2 heven_md hρ_pos hτ_nn u_T
    have hscaleP := norm_F_P_eq_signal_scale h_base d1 d2 m halfLen hd11 hd13 hd21 hd23
      (by omega) (by omega) hρ_pos hτ_nn u_T
    rw [hcfg_uT, hnτ_eq] at hscaleR hscaleP
    have hFR_ub : ‖F_R h_base m d (by omega) hd1 hd2 ρ τ u_T‖ ≤
        128 * Real.exp (C_glue * (n : ℝ)) *
          ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (by omega) (by omega) ρ τ u_T‖ +
        80 * B ^ 2 * Real.exp (C_glue * (n : ℝ)) * Real.exp (-4 * (L : ℝ)) := by
      have haR_bd := haR_le d hd1 hd2
      have haP_bd := haP_le d1 d2 hd11 hd13 hd21 hd23
      have hsum_δ : 2 * Real.exp (-(C_B / 4 * g_ch) * (L : ℝ)) +
            ∑ _r : Fin kArms, 2 * Real.exp (-(C_B / 4 * g_ch) * (L : ℝ)) ≤
          10 * Real.exp (-(C_B / 4 * g_ch) * (L : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hk4 : (kArms : ℝ) ≤ 4 := by exact_mod_cast hkArms_le4
        nlinarith only [hk4, Real.exp_pos (-(C_B / 4 * g_ch) * (L : ℝ))]
      have hglue' : LoopExpansion.expRA m d (by omega) (by omega) τ T ≤
          Real.exp (2 * LoopExpansion.activeTime τ T) *
            (16 * LoopExpansion.expPA m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
              (pairArmSide d1 d2) τ T +
             B ^ 2 * (10 * Real.exp (-(C_B / 4 * g_ch) * (L : ℝ)))) := by
        refine le_trans hglue (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Real.exp_pos _).le)
        exact mul_le_mul (pow_le_pow_left₀ htT_nn htT_le_B 2) hsum_δ
          (add_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
            (Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (Real.exp_pos _).le))
          (sq_nonneg _)
      have hρ_exp : ρ⁻¹ ^ m * Real.exp (-(C_B / 4 * g_ch) * (L : ℝ)) ≤ Real.exp (-4 * (L : ℝ)) := by
        calc ρ⁻¹ ^ m * Real.exp (-(C_B / 4 * g_ch) * (L : ℝ))
            ≤ Real.exp (2 * (-Real.log r_minus) * (L : ℝ)) * Real.exp (-(C_B / 4 * g_ch) * (L : ℝ)) :=
              mul_le_mul_of_nonneg_right hρ_inv_m (Real.exp_pos _).le
          _ = Real.exp ((2 * (-Real.log r_minus) - (C_B / 4 * g_ch)) * (L : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-4 * (L : ℝ)) := Real.exp_le_exp.mpr (by nlinarith only [hCB_ch, hL_pos])
      have hexp_aR2 : Real.exp (LoopExpansion.activeTime τ T * aR_val d hd1 hd2) *
            Real.exp (2 * LoopExpansion.activeTime τ T) ≤
          Real.exp (C_glue * (n : ℝ)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : aR_val d hd1 hd2 + 2 ≤ M_aR + 2 + M_aP := by
          linarith only [(abs_le.mp haR_bd).2, hM_aP_nn]
        have h2' : LoopExpansion.activeTime τ T * (aR_val d hd1 hd2 + 2) ≤
            LoopExpansion.activeTime τ T * (M_aR + 2 + M_aP) :=
          mul_le_mul_of_nonneg_left h1 htT_nn
        have h3 : LoopExpansion.activeTime τ T * (M_aR + 2 + M_aP) ≤ C_glue * (n : ℝ) := by
          dsimp only [C_glue]; nlinarith only [htT_le_n, hM_aR_nn, hM_aP_nn]
        linarith only [h2', h3]
      have hexp_aR2P : Real.exp (LoopExpansion.activeTime τ T * aR_val d hd1 hd2) *
            Real.exp (2 * LoopExpansion.activeTime τ T) ≤
          Real.exp (C_glue * (n : ℝ)) *
            Real.exp (LoopExpansion.activeTime τ T *
              (fQ_diff d1 hd11 hd13 + fQ_diff d2 hd21 hd23 - ((2 + kArms : ℕ) : ℝ) / 4)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : aR_val d hd1 hd2 + 2 -
              (fQ_diff d1 hd11 hd13 + fQ_diff d2 hd21 hd23 - ((2 + kArms : ℕ) : ℝ) / 4) ≤
            M_aR + 2 + M_aP := by
          linarith only [(abs_le.mp haR_bd).2, (abs_le.mp haP_bd).1]
        have h2 : LoopExpansion.activeTime τ T *
            (aR_val d hd1 hd2 + 2 -
              (fQ_diff d1 hd11 hd13 + fQ_diff d2 hd21 hd23 - ((2 + kArms : ℕ) : ℝ) / 4)) ≤
            C_glue * (n : ℝ) := by
          have h2a := mul_le_mul_of_nonneg_left h1 htT_nn
          have h2b : LoopExpansion.activeTime τ T * (M_aR + 2 + M_aP) ≤ C_glue * (n : ℝ) := by
            dsimp only [C_glue]; nlinarith only [htT_le_n, hM_aR_nn, hM_aP_nn]
          linarith only [h2a, h2b]
        linarith only [h2]
      have hPA_nn : 0 ≤ LoopExpansion.expPA m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
          (pairArmSide d1 d2) τ T := by
        unfold LoopExpansion.expPA
        have hZ0 : 0 < LoopExpansion.expPZ m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
            (pairArmSide d1 d2) τ (∅ : Finset (Fin n)) := by
          rw [expPZ_empty_eq_mul_openPartFn m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
            (pairArmSide d1 d2) hτ_nn]
          exact mul_pos (mul_pos (by norm_num) (openPartFn_pos m _))
            (Finset.prod_pos fun _ _ => openPartFn_pos halfLen _)
        exact div_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hZ0.le
      have hRA_nn : 0 ≤ LoopExpansion.expRA m d (by omega) (by omega) τ T := by
        unfold LoopExpansion.expRA
        have hZ0 : 0 < LoopExpansion.expRZ m d (by omega) (by omega) τ (∅ : Finset (Fin n)) := by
          rw [expRZ_empty_eq_mul_openPartFn m d (by omega) (by omega) heven_md hτ_nn]
          exact mul_pos (openPartFn_pos m _) (openPartFn_pos d _)
        exact div_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hZ0.le
      rw [hscaleR, hscaleP]
      -- Step through the two summands
      have hmul_R : ρ⁻¹ ^ m * (Real.exp (B * E_ref_R h_base m d hd1 hd2 false) *
              LoopExpansion.expRZ m d (by omega) (by omega) τ (∅ : Finset (Fin n))) *
            Real.exp (LoopExpansion.activeTime τ T * aR_val d hd1 hd2) *
            LoopExpansion.expRA m d (by omega) (by omega) τ T ≤
          8 * ρ⁻¹ ^ m *
            (Real.exp (LoopExpansion.activeTime τ T * aR_val d hd1 hd2) *
              Real.exp (2 * LoopExpansion.activeTime τ T)) *
            (16 * LoopExpansion.expPA m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
                (pairArmSide d1 d2) τ T +
             B ^ 2 * (10 * Real.exp (-(C_B / 4 * g_ch) * (L : ℝ)))) := by
        have h1 : ρ⁻¹ ^ m * (Real.exp (B * E_ref_R h_base m d hd1 hd2 false) *
              LoopExpansion.expRZ m d (by omega) (by omega) τ (∅ : Finset (Fin n))) ≤ 8 * ρ⁻¹ ^ m := by
          have := mul_le_mul_of_nonneg_left hcR_le (pow_nonneg (inv_nonneg.mpr hρ_pos.le) m)
          linarith only [this]
        have h2 := mul_le_mul h1 hglue' hRA_nn
          (mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.mpr hρ_pos.le) m))
        have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (LoopExpansion.activeTime τ T * aR_val d hd1 hd2)).le
        calc ρ⁻¹ ^ m * (Real.exp (B * E_ref_R h_base m d hd1 hd2 false) *
                LoopExpansion.expRZ m d (by omega) (by omega) τ (∅ : Finset (Fin n))) *
              Real.exp (LoopExpansion.activeTime τ T * aR_val d hd1 hd2) *
              LoopExpansion.expRA m d (by omega) (by omega) τ T
            = ρ⁻¹ ^ m * (Real.exp (B * E_ref_R h_base m d hd1 hd2 false) *
                LoopExpansion.expRZ m d (by omega) (by omega) τ (∅ : Finset (Fin n))) *
              LoopExpansion.expRA m d (by omega) (by omega) τ T *
              Real.exp (LoopExpansion.activeTime τ T * aR_val d hd1 hd2) := by ring
          _ ≤ 8 * ρ⁻¹ ^ m *
              (Real.exp (2 * LoopExpansion.activeTime τ T) *
                (16 * LoopExpansion.expPA m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
                    (pairArmSide d1 d2) τ T +
                 B ^ 2 * (10 * Real.exp (-(C_B / 4 * g_ch) * (L : ℝ))))) *
              Real.exp (LoopExpansion.activeTime τ T * aR_val d hd1 hd2) := h3
          _ = 8 * ρ⁻¹ ^ m *
              (Real.exp (LoopExpansion.activeTime τ T * aR_val d hd1 hd2) *
                Real.exp (2 * LoopExpansion.activeTime τ T)) *
              (16 * LoopExpansion.expPA m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
                  (pairArmSide d1 d2) τ T +
               B ^ 2 * (10 * Real.exp (-(C_B / 4 * g_ch) * (L : ℝ)))) := by ring
      refine le_trans hmul_R ?_
      rw [mul_add]
      refine add_le_add ?_ ?_
      · have hP1 : ρ⁻¹ ^ m * Real.exp (LoopExpansion.activeTime τ T *
              (fQ_diff d1 hd11 hd13 + fQ_diff d2 hd21 hd23 - ((2 + kArms : ℕ) : ℝ) / 4)) *
            LoopExpansion.expPA m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
              (pairArmSide d1 d2) τ T ≤
            ρ⁻¹ ^ m * (Real.exp (B * E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 false) *
              LoopExpansion.expPZ m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
                (pairArmSide d1 d2) τ (∅ : Finset (Fin n))) *
            Real.exp (LoopExpansion.activeTime τ T *
              (fQ_diff d1 hd11 hd13 + fQ_diff d2 hd21 hd23 - ((2 + kArms : ℕ) : ℝ) / 4)) *
            LoopExpansion.expPA m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
              (pairArmSide d1 d2) τ T := by
          have h := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcP_ge (pow_nonneg (inv_nonneg.mpr hρ_pos.le) m))
            (mul_nonneg (Real.exp_pos (LoopExpansion.activeTime τ T *
              (fQ_diff d1 hd11 hd13 + fQ_diff d2 hd21 hd23 - ((2 + kArms : ℕ) : ℝ) / 4))).le hPA_nn)
          calc ρ⁻¹ ^ m * Real.exp (LoopExpansion.activeTime τ T *
                  (fQ_diff d1 hd11 hd13 + fQ_diff d2 hd21 hd23 - ((2 + kArms : ℕ) : ℝ) / 4)) *
                LoopExpansion.expPA m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
                  (pairArmSide d1 d2) τ T
              = (ρ⁻¹ ^ m * 1) * (Real.exp (LoopExpansion.activeTime τ T *
                  (fQ_diff d1 hd11 hd13 + fQ_diff d2 hd21 hd23 - ((2 + kArms : ℕ) : ℝ) / 4)) *
                LoopExpansion.expPA m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
                  (pairArmSide d1 d2) τ T) := by ring
            _ ≤ _ := h
            _ = _ := by ring
        have hcoef : 8 * ρ⁻¹ ^ m *
            (Real.exp (LoopExpansion.activeTime τ T * aR_val d hd1 hd2) *
              Real.exp (2 * LoopExpansion.activeTime τ T)) *
            (16 * LoopExpansion.expPA m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
              (pairArmSide d1 d2) τ T) ≤
          128 * Real.exp (C_glue * (n : ℝ)) *
            (ρ⁻¹ ^ m * Real.exp (LoopExpansion.activeTime τ T *
              (fQ_diff d1 hd11 hd13 + fQ_diff d2 hd21 hd23 - ((2 + kArms : ℕ) : ℝ) / 4)) *
              LoopExpansion.expPA m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
                (pairArmSide d1 d2) τ T) := by
          have h := mul_le_mul_of_nonneg_left hexp_aR2P
            (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 128) (pow_nonneg (inv_nonneg.mpr hρ_pos.le) m)) hPA_nn)
          calc 8 * ρ⁻¹ ^ m *
                (Real.exp (LoopExpansion.activeTime τ T * aR_val d hd1 hd2) *
                  Real.exp (2 * LoopExpansion.activeTime τ T)) *
                (16 * LoopExpansion.expPA m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
                  (pairArmSide d1 d2) τ T)
              = 128 * ρ⁻¹ ^ m * LoopExpansion.expPA m (by omega) kArms (fun _ => halfLen)
                  (fun _ => by omega) (pairArmSide d1 d2) τ T *
                (Real.exp (LoopExpansion.activeTime τ T * aR_val d hd1 hd2) *
                  Real.exp (2 * LoopExpansion.activeTime τ T)) := by ring
            _ ≤ _ := h
            _ = _ := by ring
        have hstep := mul_le_mul_of_nonneg_left hP1 (show 0 ≤ 128 * Real.exp (C_glue * (n : ℝ)) by positivity)
        exact le_trans hcoef hstep
      · have h1 := mul_le_mul hexp_aR2 hρ_exp (by positivity) (Real.exp_pos _).le
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 80 * B ^ 2 by positivity)
        calc 8 * ρ⁻¹ ^ m *
              (Real.exp (LoopExpansion.activeTime τ T * aR_val d hd1 hd2) *
                Real.exp (2 * LoopExpansion.activeTime τ T)) *
              (B ^ 2 * (10 * Real.exp (-(C_B / 4 * g_ch) * (L : ℝ))))
            = 80 * B ^ 2 *
              ((Real.exp (LoopExpansion.activeTime τ T * aR_val d hd1 hd2) *
                Real.exp (2 * LoopExpansion.activeTime τ T)) *
               (ρ⁻¹ ^ m * Real.exp (-(C_B / 4 * g_ch) * (L : ℝ)))) := by ring
          _ ≤ 80 * B ^ 2 * (Real.exp (C_glue * (n : ℝ)) * Real.exp (-4 * (L : ℝ))) := h2
          _ = 80 * B ^ 2 * Real.exp (C_glue * (n : ℝ)) * Real.exp (-4 * (L : ℝ)) := by ring
    have herr_gl : 80 * B ^ 2 * Real.exp (C_glue * (n : ℝ)) * Real.exp (-4 * (L : ℝ)) ≤
        (1 / 2 : ℝ) * Real.exp (-K_1 * (n : ℝ)) := by
      have hgl := hL_glue L hL_gl
      have hB2 : B ^ 2 = C_B ^ 2 * (L : ℝ) ^ 2 := by dsimp only [B]; ring
      have hK1_nn : 0 ≤ C_glue + K_1 := add_nonneg (by dsimp only [C_glue]; positivity) hK1_nn_base
      have h160 : 160 * B ^ 2 * Real.exp ((C_glue + K_1) * (n : ℝ) - 4 * (L : ℝ)) ≤ 1 := by
        rw [hB2, show 160 * (C_B ^ 2 * (L : ℝ) ^ 2) = 160 * C_B ^ 2 * (L : ℝ) ^ 2 by ring]
        refine le_trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith only [hK1_nn, hn_le_sqrt])) (by positivity)) hgl
      have hmul := mul_le_mul_of_nonneg_right h160 (Real.exp_pos (-K_1 * (n : ℝ))).le
      rw [one_mul, mul_assoc, ← Real.exp_add,
        show (C_glue + K_1) * (n : ℝ) - 4 * (L : ℝ) + -K_1 * (n : ℝ) =
          C_glue * (n : ℝ) + -4 * (L : ℝ) by ring, Real.exp_add, ← mul_assoc] at hmul
      linarith only [hmul]
    have hFP_lb_raw : (1 / 2 : ℝ) * Real.exp (-K_1 * (n : ℝ)) ≤
        128 * Real.exp (C_glue * (n : ℝ)) *
          ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (by omega) (by omega) ρ τ u_T‖ := by
      linarith only [hFR_T, hFR_ub, herr_gl]
    have h256 : (256 : ℝ) ≤ Real.exp (10 * (n : ℝ)) := by
      have h10n : (10 : ℝ) ≤ 10 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        linarith only [this]
      have h256_e10 : (256 : ℝ) ≤ Real.exp 10 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
        have h10 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2 10
        rw [← Real.exp_nat_mul] at h10; norm_num at h10; linarith only [h10]
      exact le_trans h256_e10 (Real.exp_le_exp.mpr h10n)
    have h1 : Real.exp (-K_2 * (n : ℝ)) * (256 * Real.exp (C_glue * (n : ℝ))) ≤
        Real.exp (-K_1 * (n : ℝ)) := by
      calc Real.exp (-K_2 * (n : ℝ)) * (256 * Real.exp (C_glue * (n : ℝ)))
          ≤ Real.exp (-K_2 * (n : ℝ)) * (Real.exp (10 * (n : ℝ)) * Real.exp (C_glue * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h256 (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (-K_1 * (n : ℝ)) := by
            dsimp only [K_2]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2 : (256 * Real.exp (C_glue * (n : ℝ))) * Real.exp (-K_2 * (n : ℝ)) ≤
        (256 * Real.exp (C_glue * (n : ℝ))) *
          ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (by omega) (by omega) ρ τ u_T‖ := by
      linarith only [hFP_lb_raw, h1]
    exact le_of_mul_le_mul_left h2 (by positivity)
  -- === STEP 3: `lem_move_P` from all-on → `T'` missing `≤ k_2` positions, plus upper bound ===
  have hP_res := hmove_P L hL_P d1 d2 m halfLen hd11 hd13 hd21 hd23 (by omega) (by omega)
    hm_lo hm_hi hh_lo hh_hi hρ_lo hρ_hi hwMX_2kw
  have hFP_all_ub : ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (by omega) (by omega) ρ τ
      (fun _ : Fin n => true)‖ ≤ Real.exp (K_hiP * (n : ℝ)) := hP_res.1 (fun _ : Fin n => true)
  obtain ⟨S, hS_card, hFP_S_raw⟩ := hP_res.2 K_2 (fun _ : Fin n => true) u_T hFP_T
  have hFP_S : Real.exp (-K_3 * (n : ℝ)) ≤
      ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (by omega) (by omega) ρ τ
        (TransferParity.flipCfg (fun _ : Fin n => true) S)‖ :=
    le_trans (Real.exp_le_exp.mpr (by
      nlinarith only [le_max_right (0 : ℝ) (TransferParity.moveFlipRate b₀_P K_2), Nat.cast_nonneg (α := ℝ) n]))
      hFP_S_raw
  -- === STEP 4: Monotonicity `expPA_mono` from `flipCfg (fun _ => true) S` → all-on ===
  have hFP_all_lb : Real.exp (-K_4 * (n : ℝ)) ≤
      ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (by omega) (by omega) ρ τ (fun _ : Fin n => true)‖ := by
    have hmono := norm_F_P_all_on_ge_of_cfg h_base d1 d2 m halfLen hd11 hd13 hd21 hd23
      (by omega) (by omega) hρ_pos hτ_nn (haP_le d1 d2 hd11 hd13 hd21 hd23)
      (TransferParity.flipCfg (fun _ : Fin n => true) S)
    have hcfg_S : cfgToFinset (TransferParity.flipCfg (fun _ : Fin n => true) S) = Finset.univ \ S := by
      ext j; simp [cfgToFinset, TransferParity.flipCfg]
    have hdiff_t : (n : ℝ) * τ - LoopExpansion.activeTime τ (cfgToFinset (TransferParity.flipCfg (fun _ : Fin n => true) S)) ≤
        2 * C_B * (k_2 : ℝ) * (n : ℝ) := by
      rw [hcfg_S]
      unfold LoopExpansion.activeTime
      have hcard_sdiff : (Finset.univ \ S).card + S.card = n := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
        simpa using h1
      have hcast : ((Finset.univ \ S).card : ℝ) + (S.card : ℝ) = (n : ℝ) := by exact_mod_cast hcard_sdiff
      have hrew : (n : ℝ) * τ - τ * ((Finset.univ \ S).card : ℝ) = τ * (S.card : ℝ) := by
        linarith only [hcast, show ((Finset.univ \ S).card : ℝ) * τ + (S.card : ℝ) * τ = (n : ℝ) * τ by
          rw [← add_mul, hcast]]
      rw [hrew]
      have hS_r : (S.card : ℝ) ≤ (k_2 : ℝ) := by exact_mod_cast hS_card
      calc τ * (S.card : ℝ) ≤ (2 * C_B * (n : ℝ)) * (k_2 : ℝ) :=
            mul_le_mul hτ_le hS_r (Nat.cast_nonneg _) (by positivity)
        _ = 2 * C_B * (k_2 : ℝ) * (n : ℝ) := by ring
    calc Real.exp (-K_4 * (n : ℝ))
        = Real.exp (-M_aP * (2 * C_B * (k_2 : ℝ) * (n : ℝ))) * Real.exp (-K_3 * (n : ℝ)) := by
          dsimp only [K_4]; rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-M_aP * ((n : ℝ) * τ -
              LoopExpansion.activeTime τ (cfgToFinset (TransferParity.flipCfg (fun _ : Fin n => true) S)))) *
            ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (by omega) (by omega) ρ τ
              (TransferParity.flipCfg (fun _ : Fin n => true) S)‖ :=
          mul_le_mul (Real.exp_le_exp.mpr (by nlinarith only [hM_aP_nn, hdiff_t])) hFP_S
            (Real.exp_pos _).le (Real.exp_pos _).le
      _ ≤ ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (by omega) (by omega) ρ τ (fun _ : Fin n => true)‖ := hmono
  -- === STEP 5: Extract `E_t - E_s` & exact sign `(-1)^m` ===
  obtain ⟨Es_raw, Et_raw, hsplit_raw, hsplit_lt, hgs_raw, heig_raw, htrP_raw, htrPH_raw, hvecs_raw, htrB_raw⟩ :=
    hpair_spec L d1 d2 m halfLen hL_pair hd11 hd13 hd21 hd23 hm_lo hm_hi hh_lo hh_hi
  -- Near-offset factor `s_fac = exp(B * (E_ref_P true - min Es_raw Et_raw)) ∈ [1/2, 2]`
  have hB_off : |B * (E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 true - min Es_raw Et_raw)| ≤ 1 / 2 := by
    have hoff := hpair_off L d1 d2 m halfLen hL_off hd11 hd13 hd21 hd23 hm_lo hm_hi hh_lo hh_hi
    dsimp only at hoff
    rw [hgs_raw] at hoff
    rw [abs_mul, abs_of_pos hB_pos, abs_sub_comm]
    have hbd := hL_offB L hL_oB
    simp only [zero_mul, zero_sub, ← neg_mul] at hbd
    have hL2 : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL_ge1]
    calc B * |min Es_raw Et_raw - E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 true|
        ≤ (C_B * (L : ℝ) ^ 2) * (C_off * Real.exp (-c_off * (L : ℝ))) :=
          mul_le_mul (by dsimp only [B]; nlinarith only [hL2, hCB8]) hoff (abs_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) * (2 * C_B * C_off * (L : ℝ) ^ 2 * Real.exp (-c_off * (L : ℝ))) := by ring
      _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hbd (by norm_num)
      _ = 1 / 2 := mul_one _
  set s_fac : ℝ := Real.exp (B * (E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 true - min Es_raw Et_raw))
  have hs_lo : (1 / 2 : ℝ) ≤ s_fac := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith only [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    exact le_trans h1 (Real.exp_le_exp.mpr (abs_le.mp hB_off).1)
  have hs_hi : s_fac ≤ 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith only [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      rw [Real.exp_neg] at h2
      have h3 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h2
      rw [inv_inv] at h3; norm_num at h3; exact h3
    exact le_trans (Real.exp_le_exp.mpr (abs_le.mp hB_off).2) h1
  -- Compare `F_P(all-on)` against `X := ρ⁻¹^m * exp(B * E_ref_P true) * (exp(-B * Es_raw) - exp(-B * Et_raw))`
  let X : ℝ := ρ⁻¹ ^ m * Real.exp (B * E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 true) *
      (Real.exp (-B * Es_raw) - Real.exp (-B * Et_raw))
  have hFP_eq_X_err : |(-1 : ℝ) ^ m *
        ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (by omega) (by omega) ρ τ (fun _ : Fin n => true)‖ - X| ≤
      (1 / 2 : ℝ) * Real.exp (-K_4 * (n : ℝ)) := by
    have hcfg : cfgToFinset (fun _ : Fin n => true) = Finset.univ := by ext j; simp [cfgToFinset]
    have hsw : ∀ a : Fin n, LoopExpansion.switchInd (Finset.univ : Finset (Fin n)) a = 1 := fun a => by
      simp [LoopExpansion.switchInd]
    let H_P := LoopExpansion.expPHam m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
        (pairArmSide d1 d2) 1
    have hH_P : H_P.IsHermitian :=
      pairExpPHam_isHermitian d1 d2 m halfLen hd11 hd13 hd21 hd23 (by omega) (by omega)
    have hWP_eq : LoopExpansion.expPW m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
          (pairArmSide d1 d2) τ (Finset.univ : Finset (Fin n)) =
        (LoopExpansion.sysGlobalRot (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2 *
          hermExp hH_P B).trace := by
      unfold LoopExpansion.expPW
      simp_rw [hsw]
      rw [LoopExpansion.wordMatProd_exp_const n (-τ), show (n : ℝ) * (-τ) = -B by linarith only [hnτ_eq],
        Complex.ofReal_neg, ← hermExp_eq_matrix_exp hH_P B]
    have hFP_sign : F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (by omega) (by omega) ρ τ (fun _ : Fin n => true) =
        (((-1 : ℝ) ^ m * ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (by omega) (by omega) ρ τ
          (fun _ : Fin n => true)‖ : ℝ) : ℂ) := by
      unfold F_P
      have hsign := LoopExpansion.expPW_sign m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
        (pairArmSide d1 d2) hτ_nn (cfgToFinset (fun _ : Fin n => true))
      set c_sc : ℝ := ρ⁻¹ ^ m * Real.exp (τ * ∑ j : Fin n, E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 true)
      have hc_pos : 0 < c_sc := mul_pos (pow_pos (inv_pos.mpr hρ_pos) m) (Real.exp_pos _)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
      conv_lhs => rw [hsign]
      push_cast; ring
    have hsumE : τ * ∑ _j : Fin n, E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 true =
        B * E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 true := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_comm τ (n : ℝ), hnτ_eq]
    have htr_bd := (htrB_raw B hB_pos.le).2
    have hnorm_sub : |(-1 : ℝ) ^ m *
          ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (by omega) (by omega) ρ τ (fun _ : Fin n => true)‖ - X| ≤
        ρ⁻¹ ^ m * Real.exp (B * E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 true) *
          ((4 : ℝ) * (12 : ℝ) ^ pairTotalCells m d1 d2 halfLen * Real.exp (-B * (min Es_raw Et_raw + g_pair))) := by
      have hrew : ((((-1 : ℝ) ^ m *
            ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (by omega) (by omega) ρ τ (fun _ : Fin n => true)‖ - X) : ℝ) : ℂ) =
          ((ρ⁻¹ ^ m * Real.exp (B * E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 true) : ℝ) : ℂ) *
            ((LoopExpansion.sysGlobalRot (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2 *
                hermExp hH_P B).trace -
              ((Real.exp (-B * Es_raw) - Real.exp (-B * Et_raw) : ℝ) : ℂ)) := by
        rw [Complex.ofReal_sub, ← hFP_sign]
        unfold F_P
        rw [hcfg, hsumE, hWP_eq]
        dsimp only [X]; push_cast; ring
      calc |(-1 : ℝ) ^ m *
              ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (by omega) (by omega) ρ τ (fun _ : Fin n => true)‖ - X|
          = ‖((((-1 : ℝ) ^ m *
              ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (by omega) (by omega) ρ τ (fun _ : Fin n => true)‖ - X) : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs]
        _ = (ρ⁻¹ ^ m * Real.exp (B * E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 true)) *
            ‖(LoopExpansion.sysGlobalRot (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2 *
                hermExp hH_P B).trace -
              ((Real.exp (-B * Es_raw) - Real.exp (-B * Et_raw) : ℝ) : ℂ)‖ := by
            rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (mul_pos (pow_pos (inv_pos.mpr hρ_pos) m) (Real.exp_pos _))]
        _ ≤ _ := mul_le_mul_of_nonneg_left htr_bd (by positivity)
    -- Bound the RHS by `8 * exp(-4 * L) ≤ (1 / 2) * exp(-K_4 * n)`
    have hcells_le : pairTotalCells m d1 d2 halfLen ≤ 10 * L := by
      unfold pairTotalCells
      have h1 : d1 - 1 ≤ 2 := by omega
      have h2 : d2 - 1 ≤ 2 := by omega
      nlinarith only [h1, h2, hm_hi, hh_hi]
    have h12_le : (12 : ℝ) ^ pairTotalCells m d1 d2 halfLen ≤ Real.exp (10 * Real.log 12 * (L : ℝ)) := by
      calc (12 : ℝ) ^ pairTotalCells m d1 d2 halfLen
          ≤ (12 : ℝ) ^ (10 * L) := pow_le_pow_right₀ (by norm_num) hcells_le
        _ = (Real.exp (Real.log 12)) ^ (10 * L) := by rw [Real.exp_log (by norm_num)]
        _ = Real.exp (((10 * L : ℕ) : ℝ) * Real.log 12) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (10 * Real.log 12 * (L : ℝ)) := by push_cast; ring_nf
    have hrhs_8 : ρ⁻¹ ^ m * Real.exp (B * E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 true) *
          ((4 : ℝ) * (12 : ℝ) ^ pairTotalCells m d1 d2 halfLen *
            Real.exp (-B * (min Es_raw Et_raw + g_pair))) ≤
        8 * Real.exp (-4 * (L : ℝ)) := by
      have hfactor : Real.exp (B * E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 true) *
            Real.exp (-B * (min Es_raw Et_raw + g_pair)) =
          s_fac * Real.exp (-B * g_pair) := by
        dsimp only [s_fac]; rw [← Real.exp_add, ← Real.exp_add]
        exact congrArg Real.exp (by ring)
      have hprod_exp : ρ⁻¹ ^ m * (12 : ℝ) ^ pairTotalCells m d1 d2 halfLen * Real.exp (-B * g_pair) ≤
          Real.exp (-4 * (L : ℝ)) := by
        calc ρ⁻¹ ^ m * (12 : ℝ) ^ pairTotalCells m d1 d2 halfLen * Real.exp (-B * g_pair)
            ≤ Real.exp (2 * (-Real.log r_minus) * (L : ℝ)) * Real.exp (10 * Real.log 12 * (L : ℝ)) *
                Real.exp (-B * g_pair) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hρ_inv_m h12_le (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
          _ = Real.exp ((2 * (-Real.log r_minus) + 10 * Real.log 12 - C_B * g_pair) * (L : ℝ)) := by
              dsimp only [B]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-4 * (L : ℝ)) := Real.exp_le_exp.mpr (by nlinarith only [hCB_pair, hL_pos])
      calc ρ⁻¹ ^ m * Real.exp (B * E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 true) *
            ((4 : ℝ) * (12 : ℝ) ^ pairTotalCells m d1 d2 halfLen *
              Real.exp (-B * (min Es_raw Et_raw + g_pair)))
          = 4 * s_fac * (ρ⁻¹ ^ m * (12 : ℝ) ^ pairTotalCells m d1 d2 halfLen * Real.exp (-B * g_pair)) := by
            linear_combination (4 * ρ⁻¹ ^ m * (12 : ℝ) ^ pairTotalCells m d1 d2 halfLen) * hfactor
        _ ≤ 4 * 2 * Real.exp (-4 * (L : ℝ)) :=
            mul_le_mul (by linarith only [hs_hi]) hprod_exp (by positivity) (by norm_num)
        _ = 8 * Real.exp (-4 * (L : ℝ)) := by ring
    have h8_le : 8 * Real.exp (-4 * (L : ℝ)) ≤ (1 / 2 : ℝ) * Real.exp (-K_4 * (n : ℝ)) := by
      have hex := hL_exc L hL_ex
      have hK4_nn : 0 ≤ K_4 := hK4_nn_base
      have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL_ge1]
      have h16 : 16 * Real.exp (K_4 * (n : ℝ) - 4 * (L : ℝ)) ≤ 1 := by
        calc 16 * Real.exp (K_4 * (n : ℝ) - 4 * (L : ℝ))
            ≤ 16 * (L : ℝ) ^ 2 * Real.exp (K_4 * Real.sqrt (L : ℝ) - 4 * (L : ℝ)) :=
              mul_le_mul (by nlinarith only [hL2])
                (Real.exp_le_exp.mpr (by nlinarith only [hK4_nn, hn_le_sqrt]))
                (Real.exp_pos _).le (by positivity)
          _ ≤ 1 := hex
      have hmul := mul_le_mul_of_nonneg_right h16 (Real.exp_pos (-K_4 * (n : ℝ))).le
      rw [one_mul, mul_assoc, ← Real.exp_add,
        show K_4 * (n : ℝ) - 4 * (L : ℝ) + -K_4 * (n : ℝ) = -4 * (L : ℝ) by ring] at hmul
      linarith only [hmul]
    exact le_trans hnorm_sub (le_trans hrhs_8 h8_le)
  -- Deduce sign and magnitude of `X`
  have hX_sign_lo : (1 / 2 : ℝ) * Real.exp (-K_4 * (n : ℝ)) ≤ (-1 : ℝ) ^ m * X := by
    have h1 := (abs_le.mp hFP_eq_X_err).1
    have h2 := (abs_le.mp hFP_eq_X_err).2
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hp : (-1 : ℝ) ^ (q + q) = 1 := by rw [← two_mul, pow_mul]; norm_num
      rw [hp, one_mul] at h1 h2 ⊢; linarith only [h2, hFP_all_lb]
    · have hp : (-1 : ℝ) ^ (2 * q + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hp] at h1 h2 ⊢; linarith only [h1, hFP_all_lb]
  have hX_abs_hi : |X| ≤ 2 * Real.exp (K_hiP * (n : ℝ)) := by
    have hpm : |(-1 : ℝ) ^ m| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
    have hK_le : Real.exp (-K_4 * (n : ℝ)) ≤ Real.exp (K_hiP * (n : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith only [hK4_nn_base, hKhiP_pos, Nat.cast_nonneg (α := ℝ) n]
    have habs_F : |(-1 : ℝ) ^ m *
        ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (by omega) (by omega) ρ τ (fun _ : Fin n => true)‖| ≤
        Real.exp (K_hiP * (n : ℝ)) := by
      rw [abs_mul, hpm, one_mul, abs_of_nonneg (norm_nonneg _)]; exact hFP_all_ub
    have htri := abs_sub_le X ((-1 : ℝ) ^ m *
        ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (by omega) (by omega) ρ τ (fun _ : Fin n => true)‖) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at htri
    linarith only [htri, hFP_eq_X_err, habs_F, hK_le, Real.exp_pos (K_hiP * (n : ℝ))]
  -- Exact sign `0 < (-1)^m * (Et_raw - Es_raw)`
  have hsign_raw : 0 < (-1 : ℝ) ^ m * (Et_raw - Es_raw) := by
    have hX_pos : 0 < (-1 : ℝ) ^ m * X := lt_of_lt_of_le (by positivity) hX_sign_lo
    have hfac_pos : 0 < ρ⁻¹ ^ m * Real.exp (B * E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 true) := by
      positivity
    have hdiff_pos : 0 < (-1 : ℝ) ^ m * (Real.exp (-B * Es_raw) - Real.exp (-B * Et_raw)) := by
      have hrew : (-1 : ℝ) ^ m * X =
          (ρ⁻¹ ^ m * Real.exp (B * E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 true)) *
            ((-1 : ℝ) ^ m * (Real.exp (-B * Es_raw) - Real.exp (-B * Et_raw))) := by
        dsimp only [X]; ring
      rw [hrew] at hX_pos
      exact pos_of_mul_pos_right hX_pos hfac_pos.le
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hp : (-1 : ℝ) ^ (q + q) = 1 := by rw [← two_mul, pow_mul]; norm_num
      rw [hp, one_mul] at hdiff_pos ⊢
      have hlt : -B * Et_raw < -B * Es_raw := Real.exp_lt_exp.mp (by linarith only [hdiff_pos])
      nlinarith only [hlt, hB_pos]
    · have hp : (-1 : ℝ) ^ (2 * q + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hp] at hdiff_pos ⊢
      have hlt : -B * Es_raw < -B * Et_raw := Real.exp_lt_exp.mp (by linarith only [hdiff_pos])
      nlinarith only [hlt, hB_pos]
  have hne_raw : Es_raw ≠ Et_raw := fun h => by rw [h, sub_self, mul_zero] at hsign_raw; exact lt_irrefl 0 hsign_raw
  -- Identify `Es_raw = E_s` and `Et_raw = E_t` via `pairLowSpec`!
  obtain ⟨hcard_s, hcard_t, hmax_raw⟩ :=
    pair_mult_of_trace_and_ne hH hg_pair hsplit_lt hne_raw heig_raw htrP_raw htrPH_raw
  have hspec_raw : pairLowSpec m d1 d2 halfLen Es_raw Et_raw :=
    ⟨hval, hne_raw, hcard_s, hcard_t, hmax_raw⟩
  obtain ⟨hEs_eq, hEt_eq⟩ := pairEs_pairEt_eq_of_spec hspec_raw
  -- Rewrite raw bounds into `E_s, E_t`
  have hB_J_le : B * |Et_raw - Es_raw| ≤ 1 := by
    have hsm := hL_small L hL_sm
    simp only [zero_mul, zero_sub, ← neg_mul] at hsm
    have hL2 : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL_ge1]
    calc B * |Et_raw - Es_raw|
        ≤ (C_B * (L : ℝ) ^ 2) * (C_pair * Real.exp (-c_exp * (L : ℝ))) :=
          mul_le_mul (by dsimp only [B]; nlinarith only [hL2, hCB8]) hsplit_raw (abs_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) * (2 * C_B * C_pair * (L : ℝ) ^ 2 * Real.exp (-c_exp * (L : ℝ))) := by ring
      _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hsm (by norm_num)
      _ ≤ 1 := by norm_num
  have hX_abs_eq : |X| = ρ⁻¹ ^ m * s_fac * (1 - Real.exp (-B * |Et_raw - Es_raw|)) := by
    have hdiff_abs : |Real.exp (-B * Es_raw) - Real.exp (-B * Et_raw)| =
        Real.exp (-B * min Es_raw Et_raw) * (1 - Real.exp (-B * |Et_raw - Es_raw|)) := by
      rcases le_total Es_raw Et_raw with h | h
      · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h),
          abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith only [h, hB_pos])))]
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h),
          abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith only [h, hB_pos])))]
        rw [neg_sub, mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    dsimp only [X, s_fac]
    rw [abs_mul, abs_of_pos (mul_pos (pow_pos (inv_pos.mpr hρ_pos) m) (Real.exp_pos _)), hdiff_abs]
    have hexp : Real.exp (B * E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 true) *
          Real.exp (-B * min Es_raw Et_raw) =
        Real.exp (B * (E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 true - min Es_raw Et_raw)) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination ρ⁻¹ ^ m * (1 - Real.exp (-B * |Et_raw - Es_raw|)) * hexp
  obtain ⟨h1m_lo, h1m_hi⟩ := one_sub_exp_neg_sandwich (by positivity : 0 ≤ B * |Et_raw - Es_raw|) hB_J_le
  have h1m_lo' : (1 / 2 : ℝ) * (B * |Et_raw - Es_raw|) ≤ 1 - Real.exp (-B * |Et_raw - Es_raw|) := by
    simpa [neg_mul] using h1m_lo
  have h1m_hi' : 1 - Real.exp (-B * |Et_raw - Es_raw|) ≤ B * |Et_raw - Es_raw| := by
    simpa [neg_mul] using h1m_hi
  have h4B_le_exp : 4 * B ≤ Real.exp (Real.sqrt (L : ℝ)) := by
    have hcub : (Real.sqrt (L : ℝ)) ^ 3 / 6 ≤ Real.exp (Real.sqrt (L : ℝ)) := by
      have hsum := Real.sum_le_exp_of_nonneg (Real.sqrt_nonneg (L : ℝ)) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      linarith only [hsum, Real.sqrt_nonneg (L : ℝ), hL_pos]
    have hsq_ge : 24 * C_B + 1 ≤ Real.sqrt (L : ℝ) := by
      have h1 : (24 * C_B + 1) ^ 2 ≤ (L : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by dsimp [L_logB] at hL_lg; omega))
      calc 24 * C_B + 1 = Real.sqrt ((24 * C_B + 1) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (L : ℝ) := Real.sqrt_le_sqrt h1
    have hsq : Real.sqrt (L : ℝ) ^ 2 = (L : ℝ) := Real.sq_sqrt (Nat.cast_nonneg L)
    have h3 : 4 * B ≤ (Real.sqrt (L : ℝ)) ^ 3 / 6 := by
      dsimp only [B]
      rw [show (Real.sqrt (L : ℝ)) ^ 3 = (Real.sqrt (L : ℝ)) ^ 2 * Real.sqrt (L : ℝ) by ring, hsq]
      nlinarith only [hsq_ge, hL_pos]
    exact le_trans h3 hcub
  have hB_ge8 : (8 : ℝ) ≤ B := by
    dsimp only [B]; nlinarith only [hCB8, hL_ge1]
  have hJ_lo : ρ ^ m * Real.exp (-C_sw * Real.sqrt (L : ℝ)) ≤ |Et_raw - Es_raw| := by
    have hX_abs_lo : (1 / 2 : ℝ) * Real.exp (-K_4 * (n : ℝ)) ≤ |X| := by
      have hpm : |(-1 : ℝ) ^ m| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
      calc (1 / 2 : ℝ) * Real.exp (-K_4 * (n : ℝ)) ≤ (-1 : ℝ) ^ m * X := hX_sign_lo
        _ ≤ |(-1 : ℝ) ^ m * X| := le_abs_self _
        _ = |X| := by rw [abs_mul, hpm, one_mul]
    have hstep : (1 / 2 : ℝ) * Real.exp (-K_4 * (n : ℝ)) ≤ ρ⁻¹ ^ m * 2 * (B * |Et_raw - Es_raw|) := by
      calc (1 / 2 : ℝ) * Real.exp (-K_4 * (n : ℝ)) ≤ |X| := hX_abs_lo
        _ = ρ⁻¹ ^ m * s_fac * (1 - Real.exp (-B * |Et_raw - Es_raw|)) := hX_abs_eq
        _ ≤ ρ⁻¹ ^ m * 2 * (B * |Et_raw - Es_raw|) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs_hi (pow_nonneg (inv_nonneg.mpr hρ_pos.le) m))
              h1m_hi' (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [hB_pos, abs_nonneg (Et_raw - Es_raw)])))
              (by positivity)
    have hK4_nn : 0 ≤ K_4 := hK4_nn_base
    have hcancel : ρ ^ m * ρ⁻¹ ^ m = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hρ_pos.ne', one_pow]
    have hmul : 4 * B * (ρ ^ m * Real.exp (-C_sw * Real.sqrt (L : ℝ))) ≤ 4 * B * |Et_raw - Es_raw| := by
      have h1 : Real.exp (-(K_4 + 1) * Real.sqrt (L : ℝ)) * (4 * B) ≤ Real.exp (-K_4 * (n : ℝ)) := by
        calc Real.exp (-(K_4 + 1) * Real.sqrt (L : ℝ)) * (4 * B)
            ≤ Real.exp (-(K_4 + 1) * Real.sqrt (L : ℝ)) * Real.exp (Real.sqrt (L : ℝ)) :=
              mul_le_mul_of_nonneg_left h4B_le_exp (Real.exp_pos _).le
          _ = Real.exp (-K_4 * Real.sqrt (L : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-K_4 * (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith only [hK4_nn, hn_le_sqrt])
      have h2 : Real.exp (-C_sw * Real.sqrt (L : ℝ)) ≤ Real.exp (-(K_4 + 1) * Real.sqrt (L : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith only [le_max_left (K_4 + 1) (K_hiP + 1), Real.sqrt_nonneg (L : ℝ)])
      have h3 : ρ ^ m * Real.exp (-K_4 * (n : ℝ)) ≤ 4 * B * |Et_raw - Es_raw| := by
        have := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 2 * ρ ^ m by positivity)
        have hl : 2 * ρ ^ m * (1 / 2 * Real.exp (-K_4 * (n : ℝ))) = ρ ^ m * Real.exp (-K_4 * (n : ℝ)) := by ring
        have hr : 2 * ρ ^ m * (ρ⁻¹ ^ m * 2 * (B * |Et_raw - Es_raw|)) =
            (ρ ^ m * ρ⁻¹ ^ m) * (4 * B * |Et_raw - Es_raw|) := by ring
        rw [hl, hr, hcancel, one_mul] at this; exact this
      calc 4 * B * (ρ ^ m * Real.exp (-C_sw * Real.sqrt (L : ℝ)))
          = ρ ^ m * (Real.exp (-C_sw * Real.sqrt (L : ℝ)) * (4 * B)) := by ring
        _ ≤ ρ ^ m * (Real.exp (-(K_4 + 1) * Real.sqrt (L : ℝ)) * (4 * B)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) (pow_nonneg hρ_pos.le _)
        _ ≤ ρ ^ m * Real.exp (-K_4 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg hρ_pos.le _)
        _ ≤ 4 * B * |Et_raw - Es_raw| := h3
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hJ_hi : |Et_raw - Es_raw| ≤ ρ ^ m * Real.exp (C_sw * Real.sqrt (L : ℝ)) := by
    have hstep : ρ⁻¹ ^ m * (1 / 4 : ℝ) * (B * |Et_raw - Es_raw|) ≤ 2 * Real.exp (K_hiP * (n : ℝ)) := by
      calc ρ⁻¹ ^ m * (1 / 4 : ℝ) * (B * |Et_raw - Es_raw|)
          = ρ⁻¹ ^ m * (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (B * |Et_raw - Es_raw|)) := by ring
        _ ≤ ρ⁻¹ ^ m * s_fac * (1 - Real.exp (-B * |Et_raw - Es_raw|)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs_lo (pow_nonneg (inv_nonneg.mpr hρ_pos.le) m))
              h1m_lo' (by positivity)
              (mul_nonneg (pow_nonneg (inv_nonneg.mpr hρ_pos.le) m) (le_trans (by norm_num) hs_lo))
        _ = |X| := hX_abs_eq.symm
        _ ≤ 2 * Real.exp (K_hiP * (n : ℝ)) := hX_abs_hi
    have hcancel : ρ ^ m * ρ⁻¹ ^ m = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hρ_pos.ne', one_pow]
    have h1 : B * |Et_raw - Es_raw| ≤ 8 * ρ ^ m * Real.exp (K_hiP * (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 4 * ρ ^ m by positivity)
      have hl : 4 * ρ ^ m * (ρ⁻¹ ^ m * (1 / 4) * (B * |Et_raw - Es_raw|)) =
          (ρ ^ m * ρ⁻¹ ^ m) * (B * |Et_raw - Es_raw|) := by ring
      rw [hl, hcancel, one_mul] at this; linarith only [this]
    have h2 : |Et_raw - Es_raw| ≤ ρ ^ m * Real.exp (K_hiP * (n : ℝ)) := by
      have h3 : B * |Et_raw - Es_raw| ≤ B * (ρ ^ m * Real.exp (K_hiP * (n : ℝ))) := by
        have := mul_le_mul_of_nonneg_right hB_ge8 (mul_nonneg (pow_nonneg hρ_pos.le m) (Real.exp_pos (K_hiP * (n : ℝ))).le)
        linarith only [h1, this]
      exact le_of_mul_le_mul_left h3 hB_pos
    have h3 : Real.exp (K_hiP * (n : ℝ)) ≤ Real.exp (C_sw * Real.sqrt (L : ℝ)) :=
      Real.exp_le_exp.mpr (by
        have hK_le : K_hiP ≤ C_sw := le_trans (by linarith) (le_max_right (K_4 + 1) (K_hiP + 1))
        nlinarith only [hK_le, hKhiP_pos, hn_le_sqrt, Real.sqrt_nonneg (L : ℝ)])
    exact le_trans h2 (mul_le_mul_of_nonneg_left h3 (pow_nonneg hρ_pos.le m))
  -- Package all conclusions in terms of `E_s = pairEs ...`, `E_t = pairEt ...`
  dsimp only [E_s, E_t]
  clear hB_off hs_lo hs_hi s_fac hFP_eq_X_err hX_sign_lo hX_abs_hi X hB_J_le hX_abs_eq
    h1m_lo h1m_hi h1m_lo' h1m_hi' hspec_raw hne_raw hsplit_lt htrB_raw
  subst hEs_eq; subst hEt_eq
  exact ⟨hgs_raw, hcard_s, hcard_t, heig_raw, htrP_raw, htrPH_raw, hsign_raw,
    hJ_lo, hJ_hi, hsplit_raw, hvecs_raw⟩

/-- **Master Section 5.4 Theorem (`single_wire_coupling`, Section 5.4)**:
    For ANY `h_base : BaseTraceHyp`, produces universal constants `(C_pow₀, r_minus, r_plus, g_pair, C_odd, c_exp)`
    such that for EVERY `C_pow ≥ C_pow₀` (with `C_B = 8 * C_pow` and `B = C_B * L`), there exist
    `L_sw ≥ 24` and `C_sw > 0` such that for every `L ≥ L_sw`, the odd-parity rate `ρ` satisfies
    `r_minus ≤ ρ ≤ r_plus`, all `wM`/`wMX` bounds hold, and EVERY isolated diamond-wire pair
    `pairSegs m d1 d2 halfLen` (`d1, d2 ∈ {1,2,3}`, `m ∈ [L, 2 L]`, `halfLen ∈ [L / 3, 2 L]`) has
    singlet energy `E_s = pairEs m d1 d2 halfLen` and triplet energy `E_t = pairEt m d1 d2 halfLen`
    with exact sign `(-1)^m (E_t - E_s) > 0`, exact magnitude `ρ^m e^{±C_sw √L}`, exact multiplicities
    `(1, 3)`, uniform gap `g_pair`, and explicit orthonormal singlet/triplet eigenvectors! -/
theorem single_wire_coupling (h_base : BaseTraceHyp) :
    ∃ (C_pow₀ : ℕ) (r_minus r_plus g_pair C_odd C_pair c_exp : ℝ),
      1 ≤ C_pow₀ ∧ 0 < r_minus ∧ r_minus < r_plus ∧ r_plus < 1 ∧
      0 < g_pair ∧ 0 < C_odd ∧ 0 < C_pair ∧ 0 < c_exp ∧
      ∀ (C_pow : ℕ), C_pow₀ ≤ C_pow →
        let C_B : ℝ := 8 * (C_pow : ℝ)
        ∃ (L_sw : ℕ) (hL_sw : 24 ≤ L_sw) (C_sw : ℝ), 0 < C_sw ∧
          ∀ (L : ℕ) (hL : L_sw ≤ L),
            let B : ℝ := C_B * (L : ℝ)
            let k₀ : ℕ := 2 * (L / 2)
            have hk₀ : 0 < k₀ := by dsimp [k₀]; omega
            let ρ : ℝ := (TransferParity.wM h_base B k₀ hk₀) ^ ((k₀ : ℝ)⁻¹)
            r_minus ≤ ρ ∧ ρ ≤ r_plus ∧
            (∀ (k : ℕ) (hk : 0 < k), Even k → L / 4 ≤ k → k ≤ 8 * L →
              ρ ^ k * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ TransferParity.wM h_base B k hk ∧
              TransferParity.wM h_base B k hk ≤ ρ ^ k * Real.exp (C_odd * Real.sqrt (L : ℝ)) ∧
              ρ ^ k * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ TransferParity.wMX h_base B k hk ∧
              TransferParity.wMX h_base B k hk ≤ ρ ^ k * Real.exp (C_odd * Real.sqrt (L : ℝ))) ∧
            (∀ (d1 d2 m halfLen : ℕ),
              1 ≤ d1 → d1 ≤ 3 → 1 ≤ d2 → d2 ≤ 3 →
              (hm_lo : L ≤ m) → m ≤ 2 * L → (hh_lo : L / 3 ≤ halfLen) → halfLen ≤ 2 * L →
              let segs := pairSegs m d1 d2 halfLen
              have hval : ValidSegs 2 segs := pairSegs_valid (by omega) (by omega)
              have hH := segsActHam_isHermitian 2 segs hval
              let E_s := pairEs m d1 d2 halfLen
              let E_t := pairEt m d1 d2 halfLen
              hermGroundEnergy hH = min E_s E_t ∧
              (Finset.univ.filter fun i => hH.eigenvalues i = E_s).card = 1 ∧
              (Finset.univ.filter fun i => hH.eigenvalues i = E_t).card = 3 ∧
              (∀ i, hH.eigenvalues i = E_s ∨ hH.eigenvalues i = E_t ∨
                min E_s E_t + g_pair ≤ hH.eigenvalues i) ∧
              ((hermFunGen hH (fun x => if x < min E_s E_t + g_pair / 2 then 1 else 0)).trace).re = 4 ∧
              ((hermFunGen hH (fun x => if x < min E_s E_t + g_pair / 2 then 1 else 0) *
                segsActHam 2 segs hval).trace).re / 4 = (E_s + 3 * E_t) / 4 ∧
              0 < (-1 : ℝ) ^ m * (E_t - E_s) ∧
              ρ ^ m * Real.exp (-C_sw * Real.sqrt (L : ℝ)) ≤ |E_t - E_s| ∧
              |E_t - E_s| ≤ ρ ^ m * Real.exp (C_sw * Real.sqrt (L : ℝ)) ∧
              |E_t - E_s| ≤ C_pair * Real.exp (-c_exp * (L : ℝ)) ∧
              (∃ (ψ_s : Fin (2 ^ 2) × (Fin (segsTotalDiamonds segs) → CellIdx) → ℂ)
                 (ψ_t : Fin 3 → Fin (2 ^ 2) × (Fin (segsTotalDiamonds segs) → CellIdx) → ℂ),
                star ψ_s ⬝ᵥ ψ_s = 1 ∧
                (∀ a : Fin 3, star ψ_s ⬝ᵥ ψ_t a = 0) ∧
                (∀ a b : Fin 3, star (ψ_t a) ⬝ᵥ ψ_t b = if a = b then 1 else 0) ∧
                segsActHam 2 segs hval *ᵥ ψ_s = ((E_s : ℝ) : ℂ) • ψ_s ∧
                (∀ α : Fin 3, segsTotSpin 2 (segsTotalDiamonds segs) α *ᵥ ψ_s = 0) ∧
                (∀ a : Fin 3, segsActHam 2 segs hval *ᵥ ψ_t a = ((E_t : ℝ) : ℂ) • ψ_t a ∧
                  segsTotSpinSq 2 (segsTotalDiamonds segs) *ᵥ ψ_t a = (2 : ℂ) • ψ_t a))) := by
  obtain ⟨g_ch, g_pair, C_pair, c_exp, hg_ch, hg_pair, hC_pair, hc_exp, hcore⟩ :=
    single_wire_coupling_core h_base
  obtain ⟨C_pow₀_tp, r_minus, r_plus, C_odd, hCpow₀_tp1, hrm, hrmp, hrp1, hCodd, hodd_ge⟩ :=
    TransferParity.common_odd_decay_rate_ge h_base
  let C_pow₀ : ℕ := max C_pow₀_tp
    (max (Nat.ceil ((2 * (-Real.log r_minus) + 4) / (2 * g_ch)) + 1)
         (Nat.ceil ((2 * (-Real.log r_minus) + 10 * Real.log 12 + 4) / (8 * g_pair)) + 1))
  have hCpow₀1 : 1 ≤ C_pow₀ := le_trans hCpow₀_tp1 (le_max_left _ _)
  refine ⟨C_pow₀, r_minus, r_plus, g_pair, C_odd, C_pair, c_exp,
    hCpow₀1, hrm, hrmp, hrp1, hg_pair, hCodd, hC_pair, hc_exp, ?_⟩
  intro C_pow hCpow C_B
  have hCpow_tp : C_pow₀_tp ≤ C_pow := le_trans (le_max_left _ _) hCpow
  have hCB8 : 8 ≤ C_B := by
    have h1 : (1 : ℝ) ≤ (C_pow : ℝ) := by exact_mod_cast le_trans hCpow₀1 hCpow
    dsimp [C_B]; linarith only [h1]
  have hCB_ch : 2 * (-Real.log r_minus) + 4 ≤ (C_B / 4) * g_ch := by
    have h1 : (2 * (-Real.log r_minus) + 4) / (2 * g_ch) ≤ (C_pow : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by
        have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hCpow; omega))
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * g_ch)
    rw [div_mul_cancel₀ _ (by positivity : 2 * g_ch ≠ 0)] at h2
    dsimp [C_B]; linarith only [h2]
  have hCB_pair : 2 * (-Real.log r_minus) + 10 * Real.log 12 + 4 ≤ C_B * g_pair := by
    have h1 : (2 * (-Real.log r_minus) + 10 * Real.log 12 + 4) / (8 * g_pair) ≤ (C_pow : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by
        have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hCpow; omega))
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 8 * g_pair)
    rw [div_mul_cancel₀ _ (by positivity : 8 * g_pair ≠ 0)] at h2
    dsimp [C_B]; linarith only [h2]
  obtain ⟨L_odd, _, hodd_B⟩ := hodd_ge C_pow hCpow_tp
  obtain ⟨L_core, hL_core24, C_sw, hC_sw, hcore_B⟩ :=
    hcore hCB8 hrm hrmp hrp1 hCodd hCB_ch hCB_pair
  refine ⟨max L_odd L_core, le_trans hL_core24 (le_max_right _ _), C_sw, hC_sw, ?_⟩
  intro L hL B k₀ hk₀ ρ
  have hL_odd : L_odd ≤ L := le_trans (le_max_left _ _) hL
  have hL_core : L_core ≤ L := le_trans (le_max_right _ _) hL
  obtain ⟨hρ_lo, hρ_hi, _, _, hodd_k, _⟩ := hodd_B L hL_odd
  refine ⟨hρ_lo, hρ_hi, hodd_k, ?_⟩
  exact hcore_B L hL_core hρ_lo hρ_hi (fun k hk hev h1 h2 =>
    ⟨(hodd_k k hk hev h1 h2).1, (hodd_k k hk hev h1 h2).2.1, (hodd_k k hk hev h1 h2).2.2.2⟩)

end SingleWireMain

/-! ## Section 7: `odd_rate_agree_B_2B` & Direct `Section6Core.Sec6Params` Adapters -/

section AgreementAndAdapters

/-- Elementary comparison: if `ρ₁^L * exp(-C₁ √L) ≤ J ≤ ρ₂^L * exp(C₂ √L)` and symmetrically,
    with `ρ₁, ρ₂ > 0`, `L ≥ 1`, then for every `k ≤ 4 * L`:
    `ρ₂^k ≤ ρ₁^k * exp(4 * (C₁ + C₂) * √L)` and `ρ₁^k ≤ ρ₂^k * exp(4 * (C₁ + C₂) * √L)`. -/
private lemma rate_agree_of_same_J {ρ₁ ρ₂ J C₁ C₂ : ℝ} {L : ℕ}
    (hL : 1 ≤ L) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (h1_lo : ρ₁ ^ L * Real.exp (-C₁ * Real.sqrt (L : ℝ)) ≤ J)
    (h1_hi : J ≤ ρ₁ ^ L * Real.exp (C₁ * Real.sqrt (L : ℝ)))
    (h2_lo : ρ₂ ^ L * Real.exp (-C₂ * Real.sqrt (L : ℝ)) ≤ J)
    (h2_hi : J ≤ ρ₂ ^ L * Real.exp (C₂ * Real.sqrt (L : ℝ)))
    {k : ℕ} (hk : k ≤ 4 * L) :
    ρ₂ ^ k ≤ ρ₁ ^ k * Real.exp (4 * (C₁ + C₂) * Real.sqrt (L : ℝ)) ∧
    ρ₁ ^ k ≤ ρ₂ ^ k * Real.exp (4 * (C₁ + C₂) * Real.sqrt (L : ℝ)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdir : ∀ {a b Ca Cb : ℝ}, 0 < a → 0 < b → 0 < Ca → 0 < Cb →
      b ^ L * Real.exp (-Cb * Real.sqrt (L : ℝ)) ≤ a ^ L * Real.exp (Ca * Real.sqrt (L : ℝ)) →
      b ^ k ≤ a ^ k * Real.exp (4 * (Ca + Cb) * Real.sqrt (L : ℝ)) := by
    intro a b Ca Cb ha hb hCa hCb hcmp
    have hlog := Real.log_le_log (mul_pos (pow_pos hb L) (Real.exp_pos _)) hcmp
    rw [Real.log_mul (pow_pos hb L).ne' (Real.exp_pos _).ne',
      Real.log_mul (pow_pos ha L).ne' (Real.exp_pos _).ne',
      Real.log_pow, Real.log_pow, Real.log_exp, Real.log_exp] at hlog
    have hdiff : (L : ℝ) * (Real.log b - Real.log a) ≤ (Ca + Cb) * Real.sqrt (L : ℝ) := by
      linarith only [hlog]
    have h1 : Real.log b - Real.log a ≤ (Ca + Cb) * Real.sqrt (L : ℝ) / (L : ℝ) :=
      (le_div_iff₀ hL_pos).mpr (by linarith only [hdiff])
    have hk_r : (k : ℝ) ≤ 4 * (L : ℝ) := by exact_mod_cast hk
    have h2 : (k : ℝ) * (Real.log b - Real.log a) ≤ 4 * (Ca + Cb) * Real.sqrt (L : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) k)
      have hrat : (k : ℝ) * ((Ca + Cb) * Real.sqrt (L : ℝ) / (L : ℝ)) ≤
          4 * (Ca + Cb) * Real.sqrt (L : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ hL_pos]
        have hnn : 0 ≤ (Ca + Cb) * Real.sqrt (L : ℝ) := by positivity
        nlinarith only [hk_r, hnn]
      exact le_trans hmul hrat
    have hexp := Real.exp_le_exp.mpr (show (k : ℝ) * Real.log b ≤
        (k : ℝ) * Real.log a + 4 * (Ca + Cb) * Real.sqrt (L : ℝ) by linarith only [h2])
    rw [Real.exp_add, ← Real.log_pow, ← Real.log_pow, Real.exp_log (pow_pos hb k),
      Real.exp_log (pow_pos ha k)] at hexp
    exact hexp
  exact ⟨hdir hρ₁ hρ₂ hC₁ hC₂ (le_trans h2_lo h1_hi),
    by simpa only [add_comm C₂ C₁] using hdir hρ₂ hρ₁ hC₂ hC₁ (le_trans h1_lo h2_hi)⟩

/-- **Section 5.4 Agreement of Odd-Parity Rates at `B` and `2 * B` (`odd_rate_agree_B_2B`)**:
    Comparing `single_wire_coupling` at `B = 8 * C_pow * L` and `2 * B = 8 * (2 * C_pow) * L`
    against the same isolated pair splitting `|pairEt L 1 1 L - pairEs L 1 1 L|` gives
    `ρ(2B)^k ≤ ρ(B)^k * exp(C_agree * √L)` and `ρ(B)^k ≤ ρ(2B)^k * exp(C_agree * √L)`
    for all `k ≤ 4 * L`. -/
theorem odd_rate_agree_B_2B (h_base : BaseTraceHyp) :
    ∃ (C_pow₀ : ℕ), 1 ≤ C_pow₀ ∧
      ∀ (C_pow : ℕ), C_pow₀ ≤ C_pow →
        ∃ (L_ag : ℕ) (hL_ag : 24 ≤ L_ag) (C_agree : ℝ), 0 < C_agree ∧
          ∀ (L : ℕ) (hL : L_ag ≤ L),
            let B : ℝ := 8 * (C_pow : ℝ) * (L : ℝ)
            let k₀ : ℕ := 2 * (L / 2)
            have hk₀ : 0 < k₀ := by dsimp [k₀]; omega
            let ρB : ℝ := (TransferParity.wM h_base B k₀ hk₀) ^ ((k₀ : ℝ)⁻¹)
            let ρ2B : ℝ := (TransferParity.wM h_base (2 * B) k₀ hk₀) ^ ((k₀ : ℝ)⁻¹)
            ∀ (k : ℕ), k ≤ 4 * L →
              ρ2B ^ k ≤ ρB ^ k * Real.exp (C_agree * Real.sqrt (L : ℝ)) ∧
              ρB ^ k ≤ ρ2B ^ k * Real.exp (C_agree * Real.sqrt (L : ℝ)) := by
  obtain ⟨C_pow₀, r_minus, _, _, _, _, _, hC1, hrm, _, _, _, _, _, _, hsw⟩ :=
    single_wire_coupling h_base
  refine ⟨C_pow₀, hC1, fun C_pow hCpow => ?_⟩
  obtain ⟨L₁, hL₁, C₁, hC₁, h1⟩ := hsw C_pow hCpow
  obtain ⟨L₂, hL₂, C₂, hC₂, h2⟩ := hsw (2 * C_pow) (by omega)
  refine ⟨max L₁ L₂, le_trans hL₁ (le_max_left _ _), 4 * (C₁ + C₂), by positivity, ?_⟩
  intro L hL B k₀ hk₀ ρB ρ2B k hk
  have hL1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : L₂ ≤ L := le_trans (le_max_right _ _) hL
  have hL24 : 24 ≤ L := le_trans hL₁ hL1
  obtain ⟨hρ1_lo, _, _, hpair1⟩ := h1 L hL1
  obtain ⟨hρ2_lo, _, _, hpair2⟩ := h2 L hL2
  have hp1 := hpair1 1 1 L L le_rfl (by omega) le_rfl (by omega) le_rfl (by omega) (by omega) (by omega)
  have hp2 := hpair2 1 1 L L le_rfl (by omega) le_rfl (by omega) le_rfl (by omega) (by omega) (by omega)
  have h2B_eq : 8 * ((2 * C_pow : ℕ) : ℝ) * (L : ℝ) = 2 * B := by dsimp only [B]; push_cast; ring
  have hρ2_eq : (TransferParity.wM h_base (8 * ((2 * C_pow : ℕ) : ℝ) * (L : ℝ)) k₀ hk₀) ^ ((k₀ : ℝ)⁻¹) = ρ2B := by
    dsimp only [ρ2B]; rw [h2B_eq]
  rw [hρ2_eq] at hρ2_lo hp2
  exact rate_agree_of_same_J (by omega) (lt_of_lt_of_le hrm hρ1_lo) (lt_of_lt_of_le hrm hρ2_lo)
    hC₁ hC₂ hp1.2.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2.1 hp2.2.2.2.2.2.2.2.1 hp2.2.2.2.2.2.2.2.2.1 hk

/-- Helper turning `0 < (-1)^m * (Et - Es)` into parity-signed strict inequalities. -/
private lemma parity_sign_of_pow_mul_pos {m : ℕ} {Es Et : ℝ}
    (h : 0 < (-1 : ℝ) ^ m * (Et - Es)) :
    (m % 2 = 0 → Es < Et) ∧ (m % 2 = 1 → Et < Es) := by
  constructor
  · intro hev
    have hm : Even m := Nat.even_iff.mpr hev
    rcases hm with ⟨q, rfl⟩
    have hp : (-1 : ℝ) ^ (q + q) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [hp, one_mul] at h; linarith only [h]
  · intro hodd
    have hm : Odd m := Nat.odd_iff.mpr hodd
    rcases hm with ⟨q, rfl⟩
    have hp : (-1 : ℝ) ^ (2 * q + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hp] at h; linarith only [h]

/-- **Parameterized Adapter (`exists_signed_pairCouplingHyp_of_hyp`)**:
    For ANY `P : Section6Core.Sec6Params h_base` whose `C_pow` meets the Section 5.4 gap
    thresholds and whose `wMX` upper bounds hold at `B = P.B L` and `2 * B = 2 * P.B L`,
    constructs `H : Section6Core.PairCouplingHyp h_base P` together with the exact parity sign! -/
theorem exists_signed_pairCouplingHyp_of_hyp (h_base : BaseTraceHyp)
    (P : Section6Core.Sec6Params h_base)
    {g_ch g_pair C_pair c_exp : ℝ}
    (hg_ch : 0 < g_ch) (hg_pair : 0 < g_pair) (hC_pair : 0 < C_pair) (hc_exp : 0 < c_exp)
    (hcore_all : ∀ {C_B r_minus r_plus C_odd : ℝ},
      8 ≤ C_B → 0 < r_minus → r_minus < r_plus → r_plus < 1 → 0 < C_odd →
      2 * (-Real.log r_minus) + 4 ≤ (C_B / 4) * g_ch →
      2 * (-Real.log r_minus) + 10 * Real.log 12 + 4 ≤ C_B * g_pair →
      ∃ (L_sw : ℕ) (hL_sw : 24 ≤ L_sw) (C_sw : ℝ), 0 < C_sw ∧
        ∀ (L : ℕ) (hL : L_sw ≤ L),
          let B : ℝ := C_B * (L : ℝ)
          ∀ {ρ : ℝ}, r_minus ≤ ρ → ρ ≤ r_plus →
            (∀ (k : ℕ) (hk : 0 < k), Even k → L / 4 ≤ k → k ≤ 8 * L →
              ρ ^ k * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ TransferParity.wM h_base B k hk ∧
              TransferParity.wM h_base B k hk ≤ ρ ^ k * Real.exp (C_odd * Real.sqrt (L : ℝ)) ∧
              TransferParity.wMX h_base B k hk ≤ ρ ^ k * Real.exp (C_odd * Real.sqrt (L : ℝ))) →
            ∀ (d1 d2 m halfLen : ℕ),
              1 ≤ d1 → d1 ≤ 3 → 1 ≤ d2 → d2 ≤ 3 →
              (hm_lo : L ≤ m) → m ≤ 2 * L → (hh_lo : L / 3 ≤ halfLen) → halfLen ≤ 2 * L →
              let segs := pairSegs m d1 d2 halfLen
              have hval : ValidSegs 2 segs := pairSegs_valid (by omega) (by omega)
              have hH := segsActHam_isHermitian 2 segs hval
              let E_s := pairEs m d1 d2 halfLen
              let E_t := pairEt m d1 d2 halfLen
              hermGroundEnergy hH = min E_s E_t ∧
              (Finset.univ.filter fun i => hH.eigenvalues i = E_s).card = 1 ∧
              (Finset.univ.filter fun i => hH.eigenvalues i = E_t).card = 3 ∧
              (∀ i, hH.eigenvalues i = E_s ∨ hH.eigenvalues i = E_t ∨
                min E_s E_t + g_pair ≤ hH.eigenvalues i) ∧
              ((hermFunGen hH (fun x => if x < min E_s E_t + g_pair / 2 then 1 else 0)).trace).re = 4 ∧
              ((hermFunGen hH (fun x => if x < min E_s E_t + g_pair / 2 then 1 else 0) *
                segsActHam 2 segs hval).trace).re / 4 = (E_s + 3 * E_t) / 4 ∧
              0 < (-1 : ℝ) ^ m * (E_t - E_s) ∧
              ρ ^ m * Real.exp (-C_sw * Real.sqrt (L : ℝ)) ≤ |E_t - E_s| ∧
              |E_t - E_s| ≤ ρ ^ m * Real.exp (C_sw * Real.sqrt (L : ℝ)) ∧
              |E_t - E_s| ≤ C_pair * Real.exp (-c_exp * (L : ℝ)) ∧
              (∃ (ψ_s : Fin (2 ^ 2) × (Fin (segsTotalDiamonds segs) → CellIdx) → ℂ)
                 (ψ_t : Fin 3 → Fin (2 ^ 2) × (Fin (segsTotalDiamonds segs) → CellIdx) → ℂ),
                star ψ_s ⬝ᵥ ψ_s = 1 ∧
                (∀ a : Fin 3, star ψ_s ⬝ᵥ ψ_t a = 0) ∧
                (∀ a b : Fin 3, star (ψ_t a) ⬝ᵥ ψ_t b = if a = b then 1 else 0) ∧
                segsActHam 2 segs hval *ᵥ ψ_s = ((E_s : ℝ) : ℂ) • ψ_s ∧
                (∀ α : Fin 3, segsTotSpin 2 (segsTotalDiamonds segs) α *ᵥ ψ_s = 0) ∧
                (∀ a : Fin 3, segsActHam 2 segs hval *ᵥ ψ_t a = ((E_t : ℝ) : ℂ) • ψ_t a ∧
                  segsTotSpinSq 2 (segsTotalDiamonds segs) *ᵥ ψ_t a = (2 : ℂ) • ψ_t a)))
    (hCB_ch : 2 * (-Real.log P.r_minus) + 4 ≤ (P.C_B / 4) * g_ch)
    (hCB_pair : 2 * (-Real.log P.r_minus) + 10 * Real.log 12 + 4 ≤ P.C_B * g_pair)
    (hwMX_B : ∀ (L : ℕ) (hL : P.L_odd_B ≤ L),
      have hL2 : 2 ≤ L := by have := P.hL_odd_B; omega
      ∀ (k : ℕ) (hk : 0 < k), Even k → L / 4 ≤ k → k ≤ 8 * L →
        TransferParity.wMX h_base (P.B L) k hk ≤ P.rhoB L hL2 ^ k * Real.exp (P.C_odd * Real.sqrt (L : ℝ)))
    (hwMX_2B : ∀ (L : ℕ) (hL : P.L_odd_2B ≤ L),
      have hL2 : 2 ≤ L := by have := P.hL_odd_2B; omega
      ∀ (k : ℕ) (hk : 0 < k), Even k → L / 4 ≤ k → k ≤ 8 * L →
        TransferParity.wMX h_base (2 * P.B L) k hk ≤ P.rho2B L hL2 ^ k * Real.exp (P.C_odd * Real.sqrt (L : ℝ))) :
    ∃ H : Section6Core.PairCouplingHyp h_base P,
      ∀ (L m d1 d2 halfLen : ℕ) (_hL : H.L_sw0 ≤ L)
        (_hm_lo : L ≤ m) (_hm_hi : m ≤ 2 * L) (_hd1_lo : 1 ≤ d1) (_hd1_hi : d1 ≤ 3)
        (_hd2_lo : 1 ≤ d2) (_hd2_hi : d2 ≤ 3)
        (_hh_lo : L ≤ 2 * halfLen) (_hh_hi : 2 * halfLen ≤ 2 * L),
        (m % 2 = 0 → H.E_s m d1 d2 halfLen < H.E_t m d1 d2 halfLen) ∧
        (m % 2 = 1 → H.E_t m d1 d2 halfLen < H.E_s m d1 d2 halfLen) := by
  have _ := hg_ch; have _ := hC_pair; have _ := hc_exp
  have hCB8 : 8 ≤ P.C_B := P.C_B_ge_8
  have h2CB8 : 8 ≤ 2 * P.C_B := by linarith only [hCB8]
  have h2CB_ch : 2 * (-Real.log P.r_minus) + 4 ≤ ((2 * P.C_B) / 4) * g_ch := by
    nlinarith only [hCB_ch, hCB8, hg_ch]
  have h2CB_pair : 2 * (-Real.log P.r_minus) + 10 * Real.log 12 + 4 ≤ (2 * P.C_B) * g_pair := by
    nlinarith only [hCB_pair, hCB8, hg_pair]
  obtain ⟨L_1, hL1_24, C_1, hC1, hsw1⟩ :=
    hcore_all hCB8 P.hr_minus P.hr_lt P.hr_plus P.hC_odd hCB_ch hCB_pair
  obtain ⟨L_2, hL2_24, C_2, hC2, hsw2⟩ :=
    hcore_all h2CB8 P.hr_minus P.hr_lt P.hr_plus P.hC_odd h2CB_ch h2CB_pair
  let L_sw0 : ℕ := max (max P.L_odd_B P.L_odd_2B) (max L_1 L_2)
  refine ⟨{
    L_sw0 := L_sw0
    hL_sw0 := le_max_left _ _
    C_sw := C_1
    hC_sw := hC1
    C_agree := 4 * (C_1 + C_2)
    hC_agree := by positivity
    g_pair := g_pair
    hg_pair := hg_pair
    hagree := fun L hL k hk => by
      intro hL2
      have hLB : P.L_odd_B ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
      have hL2B : P.L_odd_2B ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
      have hL1 : L_1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
      have hL2' : L_2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
      obtain ⟨hρ1_lo, hρ1_hi, hodd1⟩ := P.hodd_B L hLB
      obtain ⟨hρ2_lo, hρ2_hi, hodd2⟩ := P.hodd_2B L hL2B
      have hB_eq : 8 * (P.C_pow : ℝ) * (L : ℝ) = P.B L := rfl
      have h2B_eq : 8 * ((2 * P.C_pow : ℕ) : ℝ) * (L : ℝ) = 2 * P.B L := by
        unfold Sec6Params.B Sec6Params.C_B; push_cast; ring
      have h2CB_L : 2 * P.C_B * (L : ℝ) = 2 * P.B L := by unfold Sec6Params.B; ring
      rw [hB_eq] at hρ1_lo hρ1_hi hodd1
      rw [h2B_eq] at hρ2_lo hρ2_hi hodd2
      have hpair1 := hsw1 L hL1 hρ1_lo hρ1_hi
        (fun j hj hev h1 h2 => ⟨(hodd1 j hj hev h1 h2).1, (hodd1 j hj hev h1 h2).2,
          hwMX_B L hLB j hj hev h1 h2⟩)
        1 1 L L le_rfl (by omega) le_rfl (by omega) le_rfl (by omega) (by omega) (by omega)
      have hpair2 := hsw2 L hL2' hρ2_lo hρ2_hi
        (fun j hj hev h1 h2 => by
          rw [h2CB_L]
          exact ⟨(hodd2 j hj hev h1 h2).1, (hodd2 j hj hev h1 h2).2,
            hwMX_2B L hL2B j hj hev h1 h2⟩)
        1 1 L L le_rfl (by omega) le_rfl (by omega) le_rfl (by omega) (by omega) (by omega)
      exact rate_agree_of_same_J (by omega) (lt_of_lt_of_le P.hr_minus hρ1_lo)
        (lt_of_lt_of_le P.hr_minus hρ2_lo) hC1 hC2
        hpair1.2.2.2.2.2.2.2.1 hpair1.2.2.2.2.2.2.2.2.1
        hpair2.2.2.2.2.2.2.2.1 hpair2.2.2.2.2.2.2.2.2.1 hk
    E_s := pairEs
    E_t := pairEt
    hpair := fun L m d1 d2 halfLen hL hm_lo hm_hi hd1_lo hd1_hi hd2_lo hd2_hi hh_lo hh_hi => by
      intro hL2 hval
      have hLB : P.L_odd_B ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
      have hL1 : L_1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
      obtain ⟨hρ1_lo, hρ1_hi, hodd1⟩ := P.hodd_B L hLB
      have hB_eq : 8 * (P.C_pow : ℝ) * (L : ℝ) = P.B L := rfl
      rw [hB_eq] at hρ1_lo hρ1_hi hodd1
      have hp := hsw1 L hL1 hρ1_lo hρ1_hi
        (fun j hj hev h1 h2 => ⟨(hodd1 j hj hev h1 h2).1, (hodd1 j hj hev h1 h2).2,
          hwMX_B L hLB j hj hev h1 h2⟩)
        d1 d2 m halfLen hd1_lo hd1_hi hd2_lo hd2_hi hm_lo hm_hi (by omega) (by omega)
      exact ⟨hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  }, ?_⟩
  intro L m d1 d2 halfLen hL hm_lo hm_hi hd1_lo hd1_hi hd2_lo hd2_hi hh_lo hh_hi
  have hLB : P.L_odd_B ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL1 : L_1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  obtain ⟨hρ1_lo, hρ1_hi, hodd1⟩ := P.hodd_B L hLB
  have hB_eq : 8 * (P.C_pow : ℝ) * (L : ℝ) = P.B L := rfl
  rw [hB_eq] at hρ1_lo hρ1_hi hodd1
  have hp := hsw1 L hL1 hρ1_lo hρ1_hi
    (fun j hj hev h1 h2 => ⟨(hodd1 j hj hev h1 h2).1, (hodd1 j hj hev h1 h2).2,
      hwMX_B L hLB j hj hev h1 h2⟩)
    d1 d2 m halfLen hd1_lo hd1_hi hd2_lo hd2_hi hm_lo hm_hi (by omega) (by omega)
  exact parity_sign_of_pow_mul_pos hp.2.2.2.2.2.2.1

/-- **Unconditional Joint Constructor (`exists_sec6Params_and_signed_pairCouplingHyp`)**:
    For ANY `h_base : TransferBuffer.BaseTraceHyp`, constructs BOTH a valid
    `P : Section6Core.Sec6Params h_base` AND a matching `H : Section6Core.PairCouplingHyp h_base P`
    together with the exact parity sign (`m % 2 = 0 → E_s < E_t`, `m % 2 = 1 → E_t < E_s`),
    ready to pass directly to `DWBridgeOfPair.dwAnalyticalBridge_of_signedPair`! -/
theorem exists_sec6Params_and_signed_pairCouplingHyp (h_base : BaseTraceHyp) :
    ∃ (P : Section6Core.Sec6Params h_base) (H : Section6Core.PairCouplingHyp h_base P),
      ∀ (L m d1 d2 halfLen : ℕ) (_hL : H.L_sw0 ≤ L)
        (_hm_lo : L ≤ m) (_hm_hi : m ≤ 2 * L) (_hd1_lo : 1 ≤ d1) (_hd1_hi : d1 ≤ 3)
        (_hd2_lo : 1 ≤ d2) (_hd2_hi : d2 ≤ 3)
        (_hh_lo : L ≤ 2 * halfLen) (_hh_hi : 2 * halfLen ≤ 2 * L),
        (m % 2 = 0 → H.E_s m d1 d2 halfLen < H.E_t m d1 d2 halfLen) ∧
        (m % 2 = 1 → H.E_t m d1 d2 halfLen < H.E_s m d1 d2 halfLen) := by
  obtain ⟨S⟩ := Section6Core.exists_starUnitaryData h_base
  obtain ⟨g_net, c_g, C_Lg, hg_net, hc_g, hCLg_ge, hgap_full⟩ := Section6Core.universal_graph_gap S
  let g_inv : ℕ := Nat.ceil (1 / g_net) + 1
  have hg_inv : 1 ≤ g_inv := by dsimp [g_inv]; omega
  have hginv_le : (1 : ℝ) / (g_inv : ℝ) ≤ g_net := by
    have hceil : 1 / g_net ≤ (g_inv : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by dsimp [g_inv]; omega))
    have hginv_pos : (0 : ℝ) < (g_inv : ℝ) := by exact_mod_cast hg_inv
    rw [div_le_iff₀ hginv_pos]
    have hmul := mul_le_mul_of_nonneg_right hceil hg_net.le
    rw [div_mul_cancel₀ _ hg_net.ne'] at hmul
    linarith only [hmul]
  obtain ⟨g_ch, g_pair, C_pair, c_exp, hg_ch, hg_pair, hC_pair, hc_exp, hcore⟩ :=
    single_wire_coupling_core h_base
  obtain ⟨C_pow₀, r_minus, r_plus, C_odd, hC_pow₀, hr_minus, hr_lt, hr_plus, hC_odd, hodd_all⟩ :=
    TransferParity.common_odd_decay_rate_ge h_base
  obtain ⟨n_pow, hn_pow⟩ := exists_nat_gt ((4 * |Real.log r_minus| + 200) / (2 * g_net))
  let n_ch : ℕ := Nat.ceil ((2 * (-Real.log r_minus) + 4) / (2 * g_ch)) + 1
  let n_pair : ℕ := Nat.ceil ((2 * (-Real.log r_minus) + 10 * Real.log 12 + 4) / (8 * g_pair)) + 1
  let C_pow : ℕ := max C_pow₀ (max n_pow (max n_ch n_pair))
  have hC_pow_ge : C_pow₀ ≤ C_pow := le_max_left _ _
  have hC_pow_gap : 4 * |Real.log r_minus| + 200 ≤ 2 * (C_pow : ℝ) * g_net := by
    have h1 : (4 * |Real.log r_minus| + 200) / (2 * g_net) < (C_pow : ℝ) :=
      lt_of_lt_of_le hn_pow (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _)))
    have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * g_net)).mp h1
    linarith only [h2]
  have hCB_ge8 : (8 : ℝ) ≤ 8 * (C_pow : ℝ) := by
    have h1 : (1 : ℝ) ≤ (C_pow : ℝ) := by exact_mod_cast le_trans hC_pow₀ hC_pow_ge
    linarith only [h1]
  obtain ⟨c₀, C₀, k₀, hc₀, hC₀, hk₀, htm₀⟩ :=
    StarJoining.normTransferMat_dominant_even_bounds h_base (8 * (2 * (8 * (C_pow : ℝ)))) (by linarith only [hCB_ge8])
  obtain ⟨n_K, hn_K⟩ := exists_nat_gt (32 * |Real.log r_minus| / c₀ + 12)
  let K_ξ : ℕ := max 12 n_K
  have hK_ξ : 12 ≤ K_ξ := le_max_left _ _
  have hK_ξ_odd : 2 * |Real.log r_minus| / (K_ξ : ℝ) ≤ c₀ / 16 := by
    have hK_pos : (0 : ℝ) < (K_ξ : ℝ) := by exact_mod_cast (by omega : 0 < K_ξ)
    have h1 : 32 * |Real.log r_minus| / c₀ < (K_ξ : ℝ) := by
      have h2 := lt_of_lt_of_le hn_K (Nat.cast_le.mpr (le_max_right 12 n_K))
      linarith only [h2]
    have h2 : 32 * |Real.log r_minus| < (K_ξ : ℝ) * c₀ := (div_lt_iff₀ hc₀).mp h1
    rw [div_le_div_iff₀ hK_pos (by norm_num)]
    linarith only [h2]
  obtain ⟨n_k, hn_k⟩ := exists_nat_gt ((2 * |Real.log r_minus| + 20) / (c₀ / 8) + 1)
  let k_cut : ℕ := max 1 n_k
  have hk_cut : 1 ≤ k_cut := le_max_left _ _
  have hk_cut_tail : 2 * |Real.log r_minus| + 20 ≤ ((k_cut + 1 : ℕ) : ℝ) * (c₀ / 8) := by
    have h1 : (2 * |Real.log r_minus| + 20) / (c₀ / 8) < ((k_cut + 1 : ℕ) : ℝ) := by
      have h2 := lt_of_lt_of_le hn_k (Nat.cast_le.mpr (le_max_right 1 n_k))
      push_cast; linarith only [h2]
    exact ((div_lt_iff₀ (by positivity : 0 < c₀ / 8)).mp h1).le
  obtain ⟨L_odd_B, hL_odd_B, hodd_B_raw⟩ := hodd_all C_pow hC_pow_ge
  obtain ⟨L_odd_2B, hL_odd_2B, hodd_2B_raw⟩ := hodd_all (2 * C_pow) (by omega)
  let P : Section6Core.Sec6Params h_base :=
    { S := S
      g_net := g_net
      c_g := c_g
      C_Lg := C_Lg
      hg_net := hg_net
      hc_g := hc_g
      hCLg_ge := hCLg_ge
      hgap_full := hgap_full
      g_inv := g_inv
      hg_inv := hg_inv
      hginv_le := hginv_le
      C_pow₀ := C_pow₀
      r_minus := r_minus
      r_plus := r_plus
      C_odd := C_odd
      hC_pow₀ := hC_pow₀
      hr_minus := hr_minus
      hr_lt := hr_lt
      hr_plus := hr_plus
      hC_odd := hC_odd
      C_pow := C_pow
      hC_pow_ge := hC_pow_ge
      hC_pow_gap := hC_pow_gap
      c₀ := c₀
      C₀ := C₀
      k₀ := k₀
      hc₀ := hc₀
      hC₀ := hC₀
      hk₀ := hk₀
      htm₀ := htm₀
      K_ξ := K_ξ
      hK_ξ := hK_ξ
      hK_ξ_odd := hK_ξ_odd
      k_cut := k_cut
      hk_cut := hk_cut
      hk_cut_tail := hk_cut_tail
      L_odd_B := L_odd_B
      hL_odd_B := hL_odd_B
      hodd_B := fun L hL => by
        have h := hodd_B_raw L hL
        exact ⟨h.1, h.2.1, fun k hk hev hk1 hk2 =>
          ⟨(h.2.2.2.2.1 k hk hev hk1 hk2).1, (h.2.2.2.2.1 k hk hev hk1 hk2).2.1⟩⟩
      L_odd_2B := L_odd_2B
      hL_odd_2B := hL_odd_2B
      hodd_2B := fun L hL => by
        have h := hodd_2B_raw L hL
        exact ⟨h.1, h.2.1, fun k hk hev hk1 hk2 =>
          ⟨(h.2.2.2.2.1 k hk hev hk1 hk2).1, (h.2.2.2.2.1 k hk hev hk1 hk2).2.1⟩⟩ }
  have hCB_ch : 2 * (-Real.log P.r_minus) + 4 ≤ (P.C_B / 4) * g_ch := by
    have h1 : (2 * (-Real.log r_minus) + 4) / (2 * g_ch) ≤ (C_pow : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by
        have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right C_pow₀ (max n_pow (max n_ch n_pair)))
        dsimp only [C_pow, n_ch] at *; omega))
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * g_ch)
    rw [div_mul_cancel₀ _ (by positivity : 2 * g_ch ≠ 0)] at h2
    change 2 * (-Real.log r_minus) + 4 ≤ (8 * (C_pow : ℝ) / 4) * g_ch
    linarith only [h2]
  have hCB_pair : 2 * (-Real.log P.r_minus) + 10 * Real.log 12 + 4 ≤ P.C_B * g_pair := by
    have h1 : (2 * (-Real.log r_minus) + 10 * Real.log 12 + 4) / (8 * g_pair) ≤ (C_pow : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by
        dsimp only [C_pow, n_pair]; omega))
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 8 * g_pair)
    rw [div_mul_cancel₀ _ (by positivity : 8 * g_pair ≠ 0)] at h2
    change 2 * (-Real.log r_minus) + 10 * Real.log 12 + 4 ≤ (8 * (C_pow : ℝ)) * g_pair
    linarith only [h2]
  obtain ⟨H, hsign⟩ := exists_signed_pairCouplingHyp_of_hyp h_base P
    hg_ch hg_pair hC_pair hc_exp hcore hCB_ch hCB_pair
    (fun L hL => by
      intro hL2 k hk hev h1 h2
      exact ((hodd_B_raw L hL).2.2.2.2.1 k hk hev h1 h2).2.2.2)
    (fun L hL => by
      intro hL2 k hk hev h1 h2
      have h2B_eq : 8 * ((2 * C_pow : ℕ) : ℝ) * (L : ℝ) = 2 * P.B L := by
        unfold Sec6Params.B Sec6Params.C_B; dsimp only [P]; push_cast; ring
      have hraw := ((hodd_2B_raw L hL).2.2.2.2.1 k hk hev h1 h2).2.2.2
      change TransferParity.wMX h_base (2 * P.B L) k hk ≤
        ((TransferParity.wM h_base (2 * P.B L) (2 * (L / 2)) (by omega)) ^ (((2 * (L / 2) : ℕ) : ℝ)⁻¹)) ^ k *
          Real.exp (C_odd * Real.sqrt (L : ℝ))
      rwa [← h2B_eq])
  exact ⟨P, H, hsign⟩

end AgreementAndAdapters

end

end QMC.DiamondWires.SingleWireCoupling
