import QMC.DiamondWires.Section6Core

/-!
# Section 6.4: Multi-Wire Comparison & Ground-Energy Additivity (`lem:wire` Step 1)

Formalizes Section 6.4 of the paper on top of `QMC.DiamondWires.Section6Core`:
1. `wireRemainder_with_halfLen`: shared dominant eigenvector, simultaneous intact/cut wire
   remainder bounds, and half-wire free-arm bound (reused in Section 6.5 Möbius tail).
2. `multiwire_groundEnergy_and_mean_abstract`: polymorphic readout, ground-energy additivity,
   and low-energy mean approximation on abstract Hermitian Hamiltonians.
3. `multiwire_linearizedOp_and_groundEnergy_approx`: multi-wire linearized Heisenberg
   approximation, low-energy block approximation, ground-energy additivity, and low-energy
   mean approximation for arbitrary max-degree-3 graphs and intact edge masks.

- ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace QMC.DiamondWires.Section6MultiWire

open Matrix BigOperators Finset Filter Topology
open scoped Matrix Kronecker
open QMC.Spin QMC.Reduction QMC.Preconditions.BDL QMC.QMA.SpectralApprox
open QMC.DiamondWires QMC.DiamondWires.OpenChainGap QMC.DiamondWires.OpenChainCert
open QMC.DiamondWires.TransferBuffer QMC.DiamondWires.LoopExpansion
open QMC.DiamondWires.StarJoining QMC.DiamondWires.TransferParity
open QMC.DiamondWires.PauliCluster QMC.DiamondWires.NetworkContraction
open QMC.DiamondWires.WireTrotter
open QMC.DiamondWires.DWCompEval QMC.DiamondWires.DWEvalPure QMC.DiamondWires.DWEvalSpec
open QMC.DiamondWires.Section6Core

noncomputable section


/-! ### Part 5D: Multi-Wire Comparison & Ground-Energy Additivity (`lem:wire` Step 1, Section 6.4) -/

/-- AM-GM helper: `C * √L ≤ c * L + C^2 / (4 * c)` for `C ≥ 0, c > 0, L ≥ 0`. -/
lemma sqrt_mul_le_linear {C c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L) :
    C * Real.sqrt L ≤ c * L + C ^ 2 / (4 * c) := by
  have hsq : 0 ≤ (Real.sqrt c * Real.sqrt L - C / (2 * Real.sqrt c)) ^ 2 := sq_nonneg _
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hmul : (Real.sqrt c * Real.sqrt L - C / (2 * Real.sqrt c)) ^ 2 =
      c * L - C * Real.sqrt L + C ^ 2 / (4 * c) := by
    have h1 : (Real.sqrt c * Real.sqrt L) ^ 2 = c * L := by
      rw [mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hL]
    have h2 : (C / (2 * Real.sqrt c)) ^ 2 = C ^ 2 / (4 * c) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hc.le]; ring
    have h3 : 2 * (Real.sqrt c * Real.sqrt L) * (C / (2 * Real.sqrt c)) = C * Real.sqrt L := by
      field_simp [hsc]
    linarith only [h1, h2, h3, show (Real.sqrt c * Real.sqrt L - C / (2 * Real.sqrt c)) ^ 2 =
      (Real.sqrt c * Real.sqrt L) ^ 2 - 2 * (Real.sqrt c * Real.sqrt L) * (C / (2 * Real.sqrt c)) +
        (C / (2 * Real.sqrt c)) ^ 2 by ring]
  linarith only [hsq, hmul]

/-- Shared dominant eigenvector, cut & intact wire remainders, and half-wire free-arm bound
    simultaneously for ALL edges (reused in both Section 6.4 multi-wire comparison and
    Section 6.5 Möbius tail expansion!). -/
lemma wireRemainder_with_halfLen {h : BaseTraceHyp} (P : Sec6Params h) :
    ∃ (c_tm_a C_tm_a : ℝ) (L_w0 : ℕ), 0 < c_tm_a ∧ 0 < C_tm_a ∧ 24 * P.K_ξ ≤ L_w0 ∧
      ∀ {mE : ℕ} (mLen : Fin mE → ℕ) (L halfLen : ℕ), L_w0 ≤ L →
        (∀ e : Fin mE, L ≤ mLen e ∧ mLen e ≤ 2 * L) →
        L ≤ 2 * halfLen → 2 * halfLen ≤ 2 * L →
        ∀ t : ℝ, (L : ℝ) / (2 * P.C_B) ≤ t → t ≤ 2 * (2 * P.C_B) * (L : ℝ) →
          let a := L / P.K_ξ
          let bL : Fin mE → ℕ := fun e => cutHalfLen (mLen e) true - a
          let bR : Fin mE → ℕ := fun e => cutHalfLen (mLen e) false - a
          ∀ᶠ s : ℕ in atTop,
            ∃ q : HistIdx s → ℝ,
              let A := normTransferMat h s t
              let w_h := Real.exp (t * boundaryEnergy h) • (A ^ (halfLen - a) *ᵥ StarJoining.freeVec s)
              let D_cut : Fin mE → Matrix (HistIdx s) (HistIdx s) ℝ := fun e =>
                NetworkContraction.outerR
                  (Real.exp (t * boundaryEnergy h) • (A ^ bL e *ᵥ StarJoining.freeVec s))
                  (Real.exp (t * boundaryEnergy h) • (A ^ bR e *ᵥ StarJoining.freeVec s)) -
                  NetworkContraction.outerR q q
              let D_intact : Fin mE → Matrix (HistIdx s) (HistIdx s) ℝ := fun e =>
                A ^ (bL e + bR e) - NetworkContraction.outerR q q
              vecNormSqR q = 1 ∧
              StarJoining.parityOp s *ᵥ q = q ∧
              (∀ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 → R.det = 1 → histRotMat s R *ᵥ q = q) ∧
              vecNormR (Real.exp (t * boundaryEnergy h) • (A ^ a *ᵥ StarJoining.freeVec s) - q) ≤
                C_tm_a * Real.exp (-c_tm_a * (a : ℝ)) ∧
              vecNormR (w_h - q) ≤ P.C₀ * Real.exp (-P.c₀ * ((L : ℝ) / 4)) ∧
              (∀ (α : Fin 3) (u : HistIdx s), histHalfTurnSign s α u * (w_h - q) u = (w_h - q) u) ∧
              (∀ e : Fin mE, NetworkContraction.traceNormR (D_cut e) ≤ 3 * P.C₀ * Real.exp (-P.c₀ * ((L : ℝ) / 4))) ∧
              (∀ e : Fin mE, NetworkContraction.traceNormR (D_intact e) ≤ 3 * P.C₀ * Real.exp (-P.c₀ * ((L : ℝ) / 4))) ∧
              (∀ e : Fin mE, ∀ (α : Fin 3) (b : Bool), sideOddProj b (histHalfTurnSign s α) (D_cut e) = 0) ∧
              (∀ e : Fin mE, (A ^ (2 * ((bL e + bR e) / 2))).trace ≤ 2) := by
  have hat : (1 : ℝ) ≤ 2 * P.C_B := by linarith [P.C_B_ge_8]
  have hK12 : (12 : ℝ) ≤ (P.K_ξ : ℝ) := by exact_mod_cast P.hK_ξ
  have hK_pos : (0 : ℝ) < (P.K_ξ : ℝ) := by linarith only [hK12]
  obtain ⟨c_tm_a, C_tm_a, k_tm_a, hc_tm_a, hC_tm_a, _hk_tm_a, htm_a⟩ :=
    normTransferMat_dominant_even_bounds h (4 * (P.K_ξ : ℝ) * (2 * P.C_B)) (by nlinarith only [hat, hK12])
  obtain ⟨L_c0, hL_c0⟩ := exists_nat_gt (8 * Real.log (4 * P.C₀ / (P.c₀ / 8) + 4) / P.c₀ + 16)
  obtain ⟨L_c1, hL_c1⟩ := exists_nat_gt (4 * Real.log (4 * P.C₀ + 2) / P.c₀ + 16)
  obtain ⟨L_ca, hL_ca⟩ := exists_nat_gt (2 * (P.K_ξ : ℝ) * (Real.log (4 * C_tm_a + 2) / c_tm_a + 2))
  let L_w0 : ℕ := max (max (24 * P.K_ξ) (max (4 * P.k₀ + 24) (P.K_ξ * (k_tm_a + 2))))
    (max (max L_c0 L_c1) L_ca)
  refine ⟨c_tm_a, C_tm_a, L_w0, hc_tm_a, hC_tm_a, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro mE mLen L halfLen hL hmLen hh_lo hh_hi t ht_lo ht_hi a bL bR
  have hL24K : 24 * P.K_ξ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLk0 : 4 * P.k₀ + 24 ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hLka : P.K_ξ * (k_tm_a + 2) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by have := P.hK_ξ; omega : 0 < L)
  have ha_ge_ktm : k_tm_a ≤ a := by
    dsimp [a]; exact (Nat.le_div_iff_mul_le (by have := P.hK_ξ; omega : 0 < P.K_ξ)).mpr (by nlinarith)
  have ha_ge_half : (L : ℝ) / (2 * (P.K_ξ : ℝ)) ≤ (a : ℝ) := by
    have hnat : L ≤ 2 * P.K_ξ * a := by
      have hdiv := Nat.div_add_mod L P.K_ξ
      have hmod := Nat.mod_lt L (by have := P.hK_ξ; omega : 0 < P.K_ξ)
      have ha1 : 1 ≤ a := by dsimp [a]; exact (Nat.le_div_iff_mul_le (by have := P.hK_ξ; omega)).mpr (by omega)
      dsimp [a] at ha1 ⊢; nlinarith
    have hr : (L : ℝ) ≤ 2 * (P.K_ξ : ℝ) * (a : ℝ) := by exact_mod_cast hnat
    rw [div_le_iff₀ (by positivity)]; linarith only [hr]
  have ha_le_L : (a : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.div_le_self L P.K_ξ
  have ha_t_lo : (a : ℝ) / (4 * (P.K_ξ : ℝ) * (2 * P.C_B)) ≤ t := by
    have h1 : (a : ℝ) / (4 * (P.K_ξ : ℝ) * (2 * P.C_B)) ≤ (L : ℝ) / (2 * P.C_B) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith only [hat])]
      have hmul : (a : ℝ) * (2 * P.C_B) ≤ (L : ℝ) * (2 * P.C_B) := mul_le_mul_of_nonneg_right ha_le_L (by linarith only [hat])
      have h4K : (L : ℝ) * (2 * P.C_B) ≤ (L : ℝ) * (4 * (P.K_ξ : ℝ) * (2 * P.C_B)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hK12, hat]) hL_pos.le
      linarith only [hmul, h4K]
    exact le_trans h1 ht_lo
  have ha_t_hi : t ≤ (4 * (P.K_ξ : ℝ) * (2 * P.C_B)) * (a : ℝ) := by
    have h1 : 2 * (2 * P.C_B) * (L : ℝ) ≤ (4 * (P.K_ξ : ℝ) * (2 * P.C_B)) * (a : ℝ) := by
      have h2 := (div_le_iff₀ (by positivity : 0 < 2 * (P.K_ξ : ℝ))).mp ha_ge_half
      nlinarith only [h2, hat]
    exact le_trans ht_hi h1
  have hεa_le : C_tm_a * Real.exp (-c_tm_a * (a : ℝ)) ≤ 1 / 4 := by
    have hLgt : 2 * (P.K_ξ : ℝ) * (Real.log (4 * C_tm_a + 2) / c_tm_a + 2) < (L : ℝ) :=
      lt_of_lt_of_le hL_ca (Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL))
    have hagt : Real.log (4 * C_tm_a + 2) / c_tm_a < (a : ℝ) := by
      have h1 : Real.log (4 * C_tm_a + 2) / c_tm_a + 2 < (L : ℝ) / (2 * (P.K_ξ : ℝ)) :=
        (lt_div_iff₀ (by positivity : 0 < 2 * (P.K_ξ : ℝ))).mpr (by linarith only [hLgt])
      linarith only [h1, ha_ge_half]
    have hexp : 4 * C_tm_a ≤ Real.exp (c_tm_a * (a : ℝ)) := by
      have hlt : Real.log (4 * C_tm_a + 2) < c_tm_a * (a : ℝ) := by
        have := (div_lt_iff₀ hc_tm_a).mp hagt; linarith only [this]
      have he := Real.exp_le_exp.mpr hlt.le
      rw [Real.exp_log (by linarith only [hC_tm_a])] at he; linarith only [he]
    rw [neg_mul, Real.exp_neg]
    have hpos := Real.exp_pos (c_tm_a * (a : ℝ))
    have hmul := mul_le_mul_of_nonneg_right hexp (inv_pos.mpr hpos).le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul; linarith only [hmul]
  have hε0_le : P.C₀ * Real.exp (-P.c₀ * ((L : ℝ) / 4)) ≤ 1 / 4 := by
    have hLgt : 4 * Real.log (4 * P.C₀ + 2) / P.c₀ < (L : ℝ) := by
      have h1 : 4 * Real.log (4 * P.C₀ + 2) / P.c₀ + 16 < (L : ℝ) :=
        lt_of_lt_of_le hL_c1 (Nat.cast_le.mpr
          (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL))
      linarith only [h1]
    have hexp : 4 * P.C₀ ≤ Real.exp (P.c₀ * ((L : ℝ) / 4)) := by
      have hlt : Real.log (4 * P.C₀ + 2) < P.c₀ * ((L : ℝ) / 4) := by
        have h1 := (div_lt_iff₀ P.hc₀).mp hLgt; linarith only [h1]
      have he := Real.exp_le_exp.mpr hlt.le
      rw [Real.exp_log (by linarith only [P.hC₀])] at he; linarith only [he]
    rw [neg_mul, Real.exp_neg]
    have hpos := Real.exp_pos (P.c₀ * ((L : ℝ) / 4))
    have hmul := mul_le_mul_of_nonneg_right hexp (inv_pos.mpr hpos).le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul; linarith only [hmul]
  have hLε0_le : (L : ℝ) * (P.C₀ * Real.exp (-P.c₀ * ((L : ℝ) / 4))) ≤ 1 / 4 := by
    have hLgt : 8 * Real.log (4 * P.C₀ / (P.c₀ / 8) + 4) / P.c₀ < (L : ℝ) := by
      have h1 : 8 * Real.log (4 * P.C₀ / (P.c₀ / 8) + 4) / P.c₀ + 16 < (L : ℝ) :=
        lt_of_lt_of_le hL_c0 (Nat.cast_le.mpr
          (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL))
      linarith only [h1]
    have h1 : 4 * P.C₀ / (P.c₀ / 8) ≤ Real.exp (P.c₀ * (L : ℝ) / 8) := by
      have hlt : Real.log (4 * P.C₀ / (P.c₀ / 8) + 4) < P.c₀ * (L : ℝ) / 8 := by
        have h2 := (div_lt_iff₀ P.hc₀).mp hLgt; linarith only [h2]
      have he := Real.exp_le_exp.mpr hlt.le
      rw [Real.exp_log (by have := P.hc₀; have := P.hC₀; positivity)] at he; linarith only [he]
    have h2 : (P.c₀ / 8) * (L : ℝ) ≤ Real.exp (P.c₀ * (L : ℝ) / 8) := by
      have := Real.add_one_le_exp (P.c₀ * (L : ℝ) / 8); linarith only [this]
    have hprod : 4 * P.C₀ * (L : ℝ) ≤ Real.exp (P.c₀ * ((L : ℝ) / 4)) := by
      have hm := mul_le_mul h1 h2 (by have := P.hc₀; positivity) (Real.exp_pos _).le
      rw [← Real.exp_add] at hm
      have hl : (4 * P.C₀ / (P.c₀ / 8)) * ((P.c₀ / 8) * (L : ℝ)) = 4 * P.C₀ * (L : ℝ) := by
        field_simp [P.hc₀.ne']
      have hr : P.c₀ * (L : ℝ) / 8 + P.c₀ * (L : ℝ) / 8 = P.c₀ * ((L : ℝ) / 4) := by ring
      rw [hl, hr] at hm; exact hm
    rw [neg_mul, Real.exp_neg]
    have hpos := Real.exp_pos (P.c₀ * ((L : ℝ) / 4))
    have hmul := mul_le_mul_of_nonneg_right hprod (inv_pos.mpr hpos).le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul; linarith only [hmul]
  have hk_range : ∀ k : ℕ, L / 4 ≤ k → k ≤ 2 * L → (L : ℝ) / 4 ≤ (k : ℝ) →
      P.k₀ ≤ k ∧ (k : ℝ) / (8 * (2 * (8 * (P.C_pow : ℝ)))) ≤ t ∧
      t ≤ (8 * (2 * (8 * (P.C_pow : ℝ)))) * (k : ℝ) := fun k hk_lo hk_hi hk_r => by
    refine ⟨by omega, ?_, ?_⟩
    · have h1 : (k : ℝ) / (8 * (2 * P.C_B)) ≤ (L : ℝ) / (2 * P.C_B) := by
        have hkr : (k : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hk_hi
        rw [div_le_div_iff₀ (by linarith only [hat]) (by linarith only [hat])]
        nlinarith only [hkr, hat, hL_pos]
      exact le_trans (by simpa only [Sec6Params.C_B] using h1) ht_lo
    · have h1 : 2 * (2 * P.C_B) * (L : ℝ) ≤ (8 * (2 * P.C_B)) * (k : ℝ) := by nlinarith only [hk_r, hat]
      exact le_trans ht_hi (by simpa only [Sec6Params.C_B] using h1)
  have ha_le12 : a ≤ L / 12 := by
    dsimp [a]; exact Nat.div_le_div_left P.hK_ξ (by omega : 0 < 12)
  have h4L : ∀ n : ℕ, L / 3 - 2 ≤ n → L / 4 ≤ n ∧ (L : ℝ) / 4 ≤ (n : ℝ) := fun n hn => by
    have hn4 : L ≤ 4 * n := by have := P.hK_ξ; omega
    have hnr : (L : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hn4
    exact ⟨by omega, by linarith only [hnr]⟩
  have hhalf_ge : L / 4 ≤ halfLen - a ∧ halfLen - a ≤ 2 * L ∧ (L : ℝ) / 4 ≤ ((halfLen - a : ℕ) : ℝ) := by
    have h1 : L / 3 - 2 ≤ halfLen - a := by have := P.hK_ξ; omega
    exact ⟨(h4L _ h1).1, by omega, (h4L _ h1).2⟩
  have hlen_ge : ∀ e : Fin mE,
      (L / 4 ≤ bL e ∧ bL e ≤ 2 * L ∧ (L : ℝ) / 4 ≤ (bL e : ℝ)) ∧
      (L / 4 ≤ bR e ∧ bR e ≤ 2 * L ∧ (L : ℝ) / 4 ≤ (bR e : ℝ)) ∧
      (L / 4 ≤ bL e + bR e ∧ bL e + bR e ≤ 2 * L ∧ (L : ℝ) / 4 ≤ ((bL e + bR e : ℕ) : ℝ)) ∧
      (L / 4 ≤ 2 * ((bL e + bR e) / 2) ∧ 2 * ((bL e + bR e) / 2) ≤ 2 * L ∧
        (L : ℝ) / 4 ≤ ((2 * ((bL e + bR e) / 2) : ℕ) : ℝ)) := fun e => by
    obtain ⟨hm1, hm2⟩ := hmLen e
    have hbL_lo : L / 3 ≤ bL e := by dsimp [bL, cutHalfLen]; omega
    have hbR_lo : L / 3 ≤ bR e := by dsimp [bR, cutHalfLen]; omega
    have hbL_hi : bL e ≤ 2 * L := by dsimp [bL, cutHalfLen]; omega
    have hbR_hi : bR e ≤ 2 * L := by dsimp [bR, cutHalfLen]; omega
    have hsum_hi : bL e + bR e ≤ 2 * L := by dsimp [bL, bR, cutHalfLen]; omega
    refine ⟨⟨(h4L _ (by omega)).1, hbL_hi, (h4L _ (by omega)).2⟩,
      ⟨(h4L _ (by omega)).1, hbR_hi, (h4L _ (by omega)).2⟩,
      ⟨(h4L _ (by omega)).1, hsum_hi, (h4L _ (by omega)).2⟩,
      ⟨(h4L _ (by omega)).1, by omega, (h4L _ (by omega)).2⟩⟩
  have hev_a := htm_a a ha_ge_ktm t ha_t_lo ha_t_hi
  have hLh := hk_range (halfLen - a) hhalf_ge.1 hhalf_ge.2.1 hhalf_ge.2.2
  have hev_h := P.htm₀ (halfLen - a) hLh.1 t hLh.2.1 hLh.2.2
  have hev_edges : ∀ᶠ s : ℕ in atTop, ∀ e : Fin mE,
      let A := normTransferMat h s t
      let ε_bL := P.C₀ * Real.exp (-P.c₀ * (bL e : ℝ))
      let ε_bR := P.C₀ * Real.exp (-P.c₀ * (bR e : ℝ))
      let ε_sum := P.C₀ * Real.exp (-P.c₀ * ((bL e + bR e : ℕ) : ℝ))
      let ke := 2 * ((bL e + bR e) / 2)
      let ε_ke := P.C₀ * Real.exp (-P.c₀ * (ke : ℝ))
      |(A ^ ke).trace - 1| ≤ ε_ke ∧
      (∃ (qL : HistIdx s → ℝ) (lamL : ℝ),
        qL ⬝ᵥ qL = 1 ∧ 0 < qL ⬝ᵥ StarJoining.freeVec s ∧ A *ᵥ qL = lamL • qL ∧ |lamL - 1| ≤ ε_bL ∧
        Real.sqrt ((Real.exp (t * boundaryEnergy h) • (A ^ bL e *ᵥ StarJoining.freeVec s) - qL) ⬝ᵥ
          (Real.exp (t * boundaryEnergy h) • (A ^ bL e *ᵥ StarJoining.freeVec s) - qL)) ≤ ε_bL) ∧
      (∃ (qR : HistIdx s → ℝ) (lamR : ℝ),
        qR ⬝ᵥ qR = 1 ∧ 0 < qR ⬝ᵥ StarJoining.freeVec s ∧ A *ᵥ qR = lamR • qR ∧ |lamR - 1| ≤ ε_bR ∧
        Real.sqrt ((Real.exp (t * boundaryEnergy h) • (A ^ bR e *ᵥ StarJoining.freeVec s) - qR) ⬝ᵥ
          (Real.exp (t * boundaryEnergy h) • (A ^ bR e *ᵥ StarJoining.freeVec s) - qR)) ≤ ε_bR) ∧
      (∃ (qS : HistIdx s → ℝ) (lamS : ℝ),
        qS ⬝ᵥ qS = 1 ∧ 0 < qS ⬝ᵥ StarJoining.freeVec s ∧ A *ᵥ qS = lamS • qS ∧ |lamS - 1| ≤ ε_sum ∧
        traceNorm ((A ^ (bL e + bR e)).map Complex.ofReal -
          TransferBuffer.ketBra (fun u => ((qS u : ℝ) : ℂ)) (fun u => ((qS u : ℝ) : ℂ))) ≤ ε_sum) := by
    refine Filter.eventually_all.mpr fun e => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hlen_ge e
    have hL1 := hk_range _ h1.1 h1.2.1 h1.2.2
    have hL2 := hk_range _ h2.1 h2.2.1 h2.2.2
    have hL3 := hk_range _ h3.1 h3.2.1 h3.2.2
    have hL4 := hk_range _ h4.1 h4.2.1 h4.2.2
    filter_upwards [P.htm₀ _ hL1.1 t hL1.2.1 hL1.2.2, P.htm₀ _ hL2.1 t hL2.2.1 hL2.2.2,
      P.htm₀ _ hL3.1 t hL3.2.1 hL3.2.2, P.htm₀ _ hL4.1 t hL4.2.1 hL4.2.2] with s hs1 hs2 hs3 hs4
    obtain ⟨qL, lamL, hqL1, hqL2, hqL3, hqL4, _, _, _, _, hqL9⟩ := hs1.2.2
    obtain ⟨qR, lamR, hqR1, hqR2, hqR3, hqR4, _, _, _, _, hqR9⟩ := hs2.2.2
    obtain ⟨qS, lamS, hqS1, hqS2, hqS3, hqS4, _, _, _, hqS8, _⟩ := hs3.2.2
    exact ⟨hs4.1, ⟨qL, lamL, hqL1, hqL2, hqL3, hqL4, hqL9⟩,
      ⟨qR, lamR, hqR1, hqR2, hqR3, hqR4, hqR9⟩, ⟨qS, lamS, hqS1, hqS2, hqS3, hqS4, hqS8⟩⟩
  filter_upwards [hev_a, hev_h, hev_edges] with s hsa hsh hse
  obtain ⟨q, lam, hq1, hqf, hqeig, _, hquniq, hqpar, hqso3, hqrem, hqw_a⟩ := hsa.2.2
  obtain ⟨qh, lamh, hqh1, hqh2, hqh3, hqh4, _, _, _, _, hqh9⟩ := hsh.2.2
  have hA_symm : (normTransferMat h s t).IsSymm := by
    unfold normTransferMat
    rw [Matrix.IsSymm, Matrix.transpose_smul, (transferMat_isSymm s t).eq]
  have hqrem' : NetworkContraction.traceNormR ((normTransferMat h s t) ^ a - NetworkContraction.outerR q q) ≤ 1 / 4 := by
    rw [traceNormR_sub_outerR_eq_traceNorm]; exact le_trans hqrem hεa_le
  have hq_eq_of : ∀ (q' : HistIdx s → ℝ) (lam' : ℝ),
      q' ⬝ᵥ q' = 1 → 0 < q' ⬝ᵥ StarJoining.freeVec s →
      normTransferMat h s t *ᵥ q' = lam' • q' →
      |lam' - 1| ≤ P.C₀ * Real.exp (-P.c₀ * ((L : ℝ) / 4)) → q' = q := fun q' lam' h1 h2 h3 h4 => by
    have hlam'_ge : (1 / 2 : ℝ) ≤ |lam'| ^ a := by
      have hlam_lo : 1 - P.C₀ * Real.exp (-P.c₀ * ((L : ℝ) / 4)) ≤ |lam'| :=
        le_trans (by linarith [(abs_le.mp h4).1]) (le_abs_self lam')
      have hneg1 : (-2 : ℝ) ≤ -(P.C₀ * Real.exp (-P.c₀ * ((L : ℝ) / 4))) := by linarith only [hε0_le]
      have hbern := one_add_mul_le_pow hneg1 a
      have ha_mul : (a : ℝ) * (P.C₀ * Real.exp (-P.c₀ * ((L : ℝ) / 4))) ≤ 1 / 4 :=
        le_trans (mul_le_mul_of_nonneg_right ha_le_L (by have := P.hC₀; positivity)) hLε0_le
      calc (1 / 2 : ℝ) ≤ 1 + (a : ℝ) * -(P.C₀ * Real.exp (-P.c₀ * ((L : ℝ) / 4))) := by linarith only [ha_mul]
        _ ≤ (1 + -(P.C₀ * Real.exp (-P.c₀ * ((L : ℝ) / 4)))) ^ a := hbern
        _ = (1 - P.C₀ * Real.exp (-P.c₀ * ((L : ℝ) / 4))) ^ a := by ring
        _ ≤ |lam'| ^ a := pow_le_pow_left₀ (by linarith only [hε0_le]) hlam_lo a
    exact normTransferMat_leading_vec_unique hA_symm hq1 h1 hqf h2 hqeig h3 hquniq hqrem' hlam'_ge
  have hε_le : ∀ {r : ℝ}, (L : ℝ) / 4 ≤ r →
      P.C₀ * Real.exp (-P.c₀ * r) ≤ P.C₀ * Real.exp (-P.c₀ * ((L : ℝ) / 4)) := fun hr =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [P.hc₀, hr])) P.hC₀.le
  have hq_ht : ∀ (α : Fin 3) (u : HistIdx s), histHalfTurnSign s α u * q u = q u := fun α u => by
    have hrot := hqso3 (halfTurn3 α) (halfTurn3_so3 α).1 (halfTurn3_so3 α).2
    rw [histRotMat_halfTurn3] at hrot
    simpa [histHalfTurnMat, Matrix.mulVec_diagonal] using congrFun hrot u
  have hqh_eq : qh = q := hq_eq_of qh lamh hqh1 hqh2 hqh3 (le_trans hqh4 (hε_le hhalf_ge.2.2))
  rw [hqh_eq] at hqh9
  refine ⟨q, by rwa [vecNormSqR_eq_dotProduct], hqpar, hqso3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [vecNormR, vecNormSqR_eq_dotProduct] using hqw_a
  · exact le_trans (by simpa [vecNormR, vecNormSqR_eq_dotProduct] using hqh9) (hε_le hhalf_ge.2.2)
  · intro α u
    simp only [Pi.sub_apply]
    linarith [halfTurn_fix_normTransferMat_freeVec h s (halfLen - a) t α u, hq_ht α u]
  · intro e
    obtain ⟨_, ⟨qL, lamL, hqL1, hqL2, hqL3, hqL4, hqL9⟩,
      ⟨qR, lamR, hqR1, hqR2, hqR3, hqR4, hqR9⟩, _⟩ := hse e
    obtain ⟨hl1, hl2, _, _⟩ := hlen_ge e
    have hqL_eq : qL = q := hq_eq_of qL lamL hqL1 hqL2 hqL3 (le_trans hqL4 (hε_le hl1.2.2))
    have hqR_eq : qR = q := hq_eq_of qR lamR hqR1 hqR2 hqR3 (le_trans hqR4 (hε_le hl2.2.2))
    rw [hqL_eq] at hqL9; rw [hqR_eq] at hqR9
    have hwL : vecNormR (Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ bL e *ᵥ StarJoining.freeVec s) - q) ≤
        P.C₀ * Real.exp (-P.c₀ * ((L : ℝ) / 4)) :=
      le_trans (by simpa [vecNormR, vecNormSqR_eq_dotProduct] using hqL9) (hε_le hl1.2.2)
    have hwR : vecNormR (Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ bR e *ᵥ StarJoining.freeVec s) - q) ≤
        P.C₀ * Real.exp (-P.c₀ * ((L : ℝ) / 4)) :=
      le_trans (by simpa [vecNormR, vecNormSqR_eq_dotProduct] using hqR9) (hε_le hl2.2.2)
    have hcut := (wireRemainder_cut_bounds (S := histHalfTurnSign s 0) (by rwa [vecNormSqR_eq_dotProduct])
      (by linarith only [hε0_le]) hwL hwR (hq_ht 0)
      (halfTurn_fix_normTransferMat_freeVec h s (bL e) t 0)
      (halfTurn_fix_normTransferMat_freeVec h s (bR e) t 0)).1
    linarith only [hcut]
  · intro e
    obtain ⟨_, _, _, ⟨qS, lamS, hqS1, hqS2, hqS3, hqS4, hqS8⟩⟩ := hse e
    obtain ⟨_, _, hl3, _⟩ := hlen_ge e
    have hqS_eq : qS = q := hq_eq_of qS lamS hqS1 hqS2 hqS3 (le_trans hqS4 (hε_le hl3.2.2))
    rw [hqS_eq] at hqS8
    rw [traceNormR_sub_outerR_eq_traceNorm]
    have h1 := le_trans hqS8 (hε_le hl3.2.2)
    have hnn : 0 ≤ P.C₀ * Real.exp (-P.c₀ * ((L : ℝ) / 4)) := by have := P.hC₀; positivity
    linarith only [h1, hnn]
  · intro e α b
    have hwL := halfTurn_fix_normTransferMat_freeVec h s (bL e) t α
    have hwR := halfTurn_fix_normTransferMat_freeVec h s (bR e) t α
    dsimp only
    set wL := Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ bL e *ᵥ StarJoining.freeVec s)
    set wR := Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ bR e *ᵥ StarJoining.freeVec s)
    have h1 : wL = q + (wL - q) := by funext u; simp
    have h2 : wR = q + (wR - q) := by funext u; simp
    conv_lhs => rw [h1, h2]
    exact sideOddProj_cutWire_eq_zero b (hq_ht α)
      (fun u => by simp only [Pi.sub_apply]; linarith [hwL u, hq_ht α u])
      (fun u => by simp only [Pi.sub_apply]; linarith [hwR u, hq_ht α u])
  · intro e
    obtain ⟨hke, _, _, _⟩ := hse e
    obtain ⟨_, _, _, hl4⟩ := hlen_ge e
    have h1 := hε_le hl4.2.2
    linarith [(abs_le.mp hke).2, h1, hε0_le]

lemma contractNet_smul_all {N : ℕ} {E H : Type*} [Fintype E] [DecidableEq E] [Fintype H]
    (src dst : E → Fin N) (c : Fin N → ℂ)
    (T : ∀ v : Fin N, (Inc src dst v → H) → ℂ) (W : E → Matrix H H ℝ) :
    NetworkContraction.contractNet src dst (fun v => c v • T v) W =
      (∏ v : Fin N, c v) * NetworkContraction.contractNet src dst T W := by
  unfold NetworkContraction.contractNet
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_assoc]

lemma contractPair_smul_both {H Iu Iw : Type*} [Fintype H]
    [Fintype Iu] [DecidableEq Iu] [Fintype Iw] [DecidableEq Iw]
    (cu cw : ℂ) (Tu : (Iu → H) → ℂ) (Tw : (Iw → H) → ℂ)
    (pu : Iu) (pw : Iw) (W : Matrix H H ℝ) (fu : Iu → H → ℝ) (fw : Iw → H → ℝ) :
    NetworkContraction.contractPair (cu • Tu) (cw • Tw) pu pw W fu fw =
      (cu * cw) * NetworkContraction.contractPair Tu Tw pu pw W fu fw := by
  unfold NetworkContraction.contractPair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun gu _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun gw _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma opNormBoundGen_kron_ketBra {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    {M : Matrix ι ι ℂ} {ω : α → ℂ} {c : ℝ}
    (hM : opNormBoundGen M c) (hω : normSqG ω = 1) :
    opNormBoundGen (M ⊗ₖ PauliCluster.ketBra ω ω) c := by
  have hM1 : opNormBoundGen (M ⊗ₖ (1 : Matrix α α ℂ)) c := by
    refine ⟨hM.1, fun v => ?_⟩
    have hact : ∀ i a, ((M ⊗ₖ (1 : Matrix α α ℂ)) *ᵥ v) (i, a) = (M *ᵥ fun j => v (j, a)) i := fun i a => by
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    unfold normSqG
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 := hM.2 (fun j => v (j, a))
    unfold normSqG at h1
    simpa only [hact] using h1
  have h1ω : opNormBoundGen ((1 : Matrix ι ι ℂ) ⊗ₖ PauliCluster.ketBra ω ω) 1 :=
    opNormBoundGen_one_kron (PauliCluster.opNormBoundGen_ketBra hω)
  have hprod : M ⊗ₖ PauliCluster.ketBra ω ω =
      (M ⊗ₖ (1 : Matrix α α ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ PauliCluster.ketBra ω ω) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hprod]
  simpa only [mul_one] using opNormBoundGen_mul hM1 h1ω

open Classical in
/-- Polymorphic readout, ground-energy additivity, and low-energy mean approximation
    on abstract Hermitian Hamiltonians (avoids unfolding concrete segment types!). -/
lemma multiwire_groundEnergy_and_mean_abstract {N : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α]
    {H_segs H_coord : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ}
    (hH_segs : H_segs.IsHermitian) (hH_coord : H_coord.IsHermitian)
    (V : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ)
    (hV1 : V * Vᴴ = 1) (hV2 : Vᴴ * V = 1) (hVH : V * H_segs * Vᴴ = H_coord)
    {H_heis : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ}
    (hH_heis : H_heis.IsHermitian) (hH_heis_tr : H_heis.trace = 0)
    {B ε M_K η_hi err_KH W g g_inv_r : ℝ}
    (hB : 0 < B) (_hε_nn : 0 ≤ ε) (hε_52 : ε ≤ 1 / 52)
    (hg_inv_pos : 0 < g_inv_r) (hg_le : g_inv_r ≤ g)
    (_hW_nn : 0 ≤ W) (hW_lt : W < g_inv_r / 2)
    {ω : α → ℂ} (hω : normSqG ω = 1)
    (hA_P : opNormBoundGen
      (filterA hH_coord B - (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ PauliCluster.ketBra ω ω) ε)
    (hptrA : opNormBoundGen (partialTraceRight (filterA hH_coord B) - 1) ε)
    (hr : |filterRatio hH_coord B - 1| ≤ ε)
    (hK_M : opNormBoundGen (linearizedOp hH_coord B) M_K)
    (hK_H : opNormBoundGen (linearizedOp hH_coord B - H_heis) err_KH)
    (hη_hi : opNormBoundGen
      (partialTraceRight ((1 - lowEnergyProj hH_coord B ε) *
        (filterA hH_coord B - filterA hH_coord B * filterA hH_coord B))) η_hi)
    (hgap_card : (Finset.univ.filter fun i => hH_segs.eigenvalues i ≤ hermGroundEnergy hH_segs + W).card = 2 ^ N)
    (hgap_dich : ∀ i, hH_segs.eigenvalues i ≤ hermGroundEnergy hH_segs + W ∨
      hermGroundEnergy hH_segs + g ≤ hH_segs.eigenvalues i) :
    let w := 2 * M_K + 4 * η_hi / B
    let err_Y := (26 * ε * w + 2 * η_hi / B) + err_KH
    let P_low_segs := hermFunGen hH_segs (fun lam => if lam < hermGroundEnergy hH_segs + g_inv_r / 2 then 1 else 0)
    opNormBoundGen
      (lowEnergyProj hH_coord B ε * shiftedHam hH_coord B * lowEnergyProj hH_coord B ε -
        H_heis ⊗ₖ PauliCluster.ketBra ω ω) err_Y ∧
    |hermGroundEnergy hH_segs - energyShift hH_segs B - hermGroundEnergy hH_heis| ≤ err_Y ∧
    |((P_low_segs * H_segs).trace).re / ((2 ^ N : ℕ) : ℝ) - energyShift hH_segs B| ≤ 2 * err_Y := by
  intro w err_Y P_low_segs
  set Proj := lowEnergyProj hH_coord B ε
  set Y := Proj * shiftedHam hH_coord B * Proj
  set K := linearizedOp hH_coord B
  have hY_w : opNormBoundGen Y w :=
    PauliCluster.linearization_self_consistent_Y_bound hH_coord hB hε_52 hω hA_P hptrA hr hK_M hη_hi
  obtain ⟨_, hY_K, hE_K⟩ :=
    PauliCluster.linearization_readout_bound hH_coord hB (by linarith only [hε_52]) hω hA_P hptrA hr hY_w hη_hi
  -- (1) `opNormBoundGen (Y - H_heis ⊗ |ω⟩⟨ω|) err_Y`
  have hY_H : opNormBoundGen (Y - H_heis ⊗ₖ PauliCluster.ketBra ω ω) err_Y := by
    have hsplit : Y - H_heis ⊗ₖ PauliCluster.ketBra ω ω =
        (Y - K ⊗ₖ PauliCluster.ketBra ω ω) + (K - H_heis) ⊗ₖ PauliCluster.ketBra ω ω := by
      ext ⟨i1, a1⟩ ⟨i2, a2⟩
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]; ring
    rw [hsplit]
    exact opNormBoundGen_add hY_K (opNormBoundGen_kron_ketBra hK_H hω)
  -- Transport `hermGroundEnergy`, spectral sums, `partFn`, `energyShift`, and gap from `H_segs` to `H_coord`
  obtain ⟨hE_eq, hsum_eq, hcard_c, hdich_c⟩ :=
    conj_unitary_lowCluster_spec hH_segs hH_coord hV1 hV2 hVH hgap_card hgap_dich
  have hZ_eq : ∀ τ : ℝ, partFn hH_coord τ = partFn hH_segs τ := fun τ => by
    unfold partFn; exact hsum_eq (fun x => Real.exp (-τ * x))
  have hz0_eq : energyShift hH_coord B = energyShift hH_segs B := by
    unfold energyShift; rw [hZ_eq B, hZ_eq (2 * B)]
  -- (2) Ground-energy additivity
  have hE_add : |hermGroundEnergy hH_segs - energyShift hH_segs B - hermGroundEnergy hH_heis| ≤ err_Y := by
    have hKH_ge : |matGroundEnergy K - matGroundEnergy H_heis| ≤ err_KH :=
      weyl_groundEnergy_perturbation (A := K) (B := H_heis) (ε := err_KH)
        ⟨hK_H.1, fun v => abs_rayleighG_le_of_opNormBoundGen hK_H v⟩
    rw [← hE_eq, ← hz0_eq, ← matGroundEnergy_eq_hermGroundEnergy_local hH_coord,
      ← matGroundEnergy_eq_hermGroundEnergy_local hH_heis]
    have htri : matGroundEnergy H_coord - energyShift hH_coord B - matGroundEnergy H_heis =
        (matGroundEnergy H_coord - energyShift hH_coord B - matGroundEnergy K) +
        (matGroundEnergy K - matGroundEnergy H_heis) := by ring
    rw [htri]
    exact le_trans (abs_add_le _ _) (add_le_add hE_K hKH_ge)
  -- (3) Low-energy mean approximation: first show `Proj = P_low_coord`, then apply `low_energy_mean_approx_z0`!
  have hmean : |((P_low_segs * H_segs).trace).re / ((2 ^ N : ℕ) : ℝ) - energyShift hH_segs B| ≤ 2 * err_Y := by
    let hHs := PauliCluster.shiftedHam_isHermitian hH_coord B
    set z₀ := energyShift hH_coord B
    set E₀ := hermGroundEnergy hH_coord
    set τ := -(Real.log (1 - ε)) / B
    have hspec := PauliCluster.low_energy_spectrum_of_filter_approx hHs hB (by linarith only [hε_52]) hω hA_P
    obtain ⟨hdich_s_raw, hcard_s⟩ := shifted_spectrum_dich_and_card hH_coord z₀ hHs (E₀ := E₀)
      (by linarith only [hW_lt, hg_le, hg_inv_pos]) hdich_c
    have hdich_s : ∀ i, hHs.eigenvalues i ≤ E₀ - z₀ + W ∨ E₀ - z₀ + g ≤ hHs.eigenvalues i :=
      fun i => hdich_s_raw i
    rw [hcard_c] at hcard_s
    have hcard_s' : (Finset.univ.filter fun i => hHs.eigenvalues i ≤ E₀ - z₀ + W).card = 2 ^ N := by
      have hsame : (Finset.univ.filter fun i => hHs.eigenvalues i ≤ E₀ - z₀ + W) =
          (Finset.univ.filter fun j =>
            (show (H_coord - ((z₀ : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ)).IsHermitian from hHs).eigenvalues j ≤ E₀ - z₀ + W) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      exact (congrArg Finset.card hsame).trans hcard_s
    -- Both `S_tau` and `S_W` are initial segments of `hHs.eigenvalues` of cardinality `2^N`, hence EQUAL!
    have hS_eq : (Finset.univ.filter fun i => hHs.eigenvalues i ≤ τ) =
        (Finset.univ.filter fun i => hHs.eigenvalues i ≤ E₀ - z₀ + W) := by
      rcases le_total τ (E₀ - z₀ + W) with hle | hle
      · exact Finset.eq_of_subset_of_card_le
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_trans (Finset.mem_filter.mp hi).2 hle⟩)
          (by rw [hspec.1, hcard_s'])
      · exact (Finset.eq_of_subset_of_card_le
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_trans (Finset.mem_filter.mp hi).2 hle⟩)
          (by rw [hspec.1, hcard_s'])).symm
    have hiff_s : ∀ i, hHs.eigenvalues i ≤ τ ↔ hHs.eigenvalues i ≤ E₀ - z₀ + W := fun i => by
      have hm : i ∈ Finset.univ.filter (fun j => hHs.eigenvalues j ≤ τ) ↔
          i ∈ Finset.univ.filter (fun j => hHs.eigenvalues j ≤ E₀ - z₀ + W) := by rw [hS_eq]
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hm
    -- Show `Proj = P_low_coord` via action on eigenvectors of `H_coord`!
    let P_low_coord := hermFunGen hH_coord (fun lam => if lam < E₀ + g_inv_r / 2 then 1 else 0)
    have hProj_eq : Proj = P_low_coord := by
      set Uc : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ := hH_coord.eigenvectorUnitary.1
      set Us : Matrix (Fin (2 ^ N) × α) (Fin (2 ^ N) × α) ℂ := hHs.eigenvectorUnitary.1
      have hUc1 : Uc * Ucᴴ = 1 := Unitary.coe_mul_star_self hH_coord.eigenvectorUnitary
      have hUs1 : Us * Usᴴ = 1 := Unitary.coe_mul_star_self hHs.eigenvectorUnitary
      have hUs2 : Usᴴ * Us = 1 := Unitary.coe_star_mul_self hHs.eigenvectorUnitary
      have hact : ∀ j, Proj *ᵥ (fun p => Uc p j) =
          (if hH_coord.eigenvalues j < E₀ + g_inv_r / 2 then (1 : ℂ) else 0) • (fun p => Uc p j) := fun j => by
        let vj : Fin (2 ^ N) × α → ℂ := fun p => Uc p j
        let wv : Fin (2 ^ N) × α → ℂ := Usᴴ *ᵥ vj
        have hHcv : H_coord *ᵥ vj = ((hH_coord.eigenvalues j : ℝ) : ℂ) • vj := by
          have hsp := herm_spectral_decomp hH_coord
          have hUc2 : Ucᴴ * Uc = 1 := Unitary.coe_star_mul_self hH_coord.eigenvectorUnitary
          have hUcv : Ucᴴ *ᵥ vj = Pi.single j 1 := by
            ext k; have h := congrFun (congrFun hUc2 k) j
            simpa [Matrix.mul_apply, mulVec, dotProduct, vj, Matrix.one_apply, Pi.single_apply] using h
          conv_lhs => rw [hsp]
          change (Uc * Matrix.diagonal (fun k => ((hH_coord.eigenvalues k : ℝ) : ℂ)) * Ucᴴ) *ᵥ vj = _
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUcv]
          have hd : Matrix.diagonal (fun k => ((hH_coord.eigenvalues k : ℝ) : ℂ)) *ᵥ Pi.single j 1 =
              ((hH_coord.eigenvalues j : ℝ) : ℂ) • Pi.single j 1 := by
            ext k; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
            by_cases hk : k = j <;> simp [hk]
          rw [hd, Matrix.mulVec_smul, ← hUcv, Matrix.mulVec_mulVec, hUc1, Matrix.one_mulVec]
        have hHsv : shiftedHam hH_coord B *ᵥ vj = (((hH_coord.eigenvalues j - z₀ : ℝ)) : ℂ) • vj := by
          unfold shiftedHam
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hHcv, ← sub_smul, Complex.ofReal_sub]
        have hdw : ∀ k, ((hHs.eigenvalues k : ℝ) : ℂ) * wv k =
            (((hH_coord.eigenvalues j - z₀ : ℝ)) : ℂ) * wv k := fun k => by
          have h1 : Usᴴ *ᵥ (shiftedHam hH_coord B *ᵥ vj) =
              (((hH_coord.eigenvalues j - z₀ : ℝ)) : ℂ) • wv := by
            rw [hHsv, Matrix.mulVec_smul]
          have hsp := herm_spectral_decomp hHs
          rw [hsp] at h1
          change Usᴴ *ᵥ ((Us * Matrix.diagonal (fun k => ((hHs.eigenvalues k : ℝ) : ℂ)) * Usᴴ) *ᵥ vj) =
            (((hH_coord.eigenvalues j - z₀ : ℝ)) : ℂ) • wv at h1
          have h2 : Matrix.diagonal (fun k => ((hHs.eigenvalues k : ℝ) : ℂ)) *ᵥ wv =
              (((hH_coord.eigenvalues j - z₀ : ℝ)) : ℂ) • wv := by
            simpa only [wv, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hUs2, Matrix.one_mul] using h1
          simpa only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using congrFun h2 k
        have hdiag_w : Matrix.diagonal (fun k => ((if hHs.eigenvalues k ≤ τ then (1 : ℝ) else 0 : ℝ) : ℂ)) *ᵥ wv =
            (if hH_coord.eigenvalues j < E₀ + g_inv_r / 2 then (1 : ℂ) else 0) • wv := by
          ext k; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hiff_s]
          rcases hdich_c j with hj1 | hj2 <;> rcases hdich_s k with hk1 | hk2
          · have hjlt : hH_coord.eigenvalues j < E₀ + g_inv_r / 2 := by linarith only [hj1, hW_lt]
            simp only [hk1, hjlt, ↓reduceIte, Complex.ofReal_one]
          · have hkn : ¬ hHs.eigenvalues k ≤ E₀ - z₀ + W := fun ha => by linarith only [ha, hk2, hW_lt, hg_le, hg_inv_pos]
            have hjlt : hH_coord.eigenvalues j < E₀ + g_inv_r / 2 := by linarith only [hj1, hW_lt]
            simp only [hkn, hjlt, ↓reduceIte, Complex.ofReal_zero, zero_mul, one_mul]
            have hne : ((hHs.eigenvalues k : ℝ) : ℂ) ≠ (((hH_coord.eigenvalues j - z₀ : ℝ)) : ℂ) := fun he => by
              have hr := Complex.ofReal_injective he
              linarith only [hr, hk2, hj1, hW_lt, hg_le, hg_inv_pos]
            have hsub : (((hHs.eigenvalues k : ℝ) : ℂ) - (((hH_coord.eigenvalues j - z₀ : ℝ)) : ℂ)) * wv k = 0 := by
              linear_combination hdw k
            exact ((mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)).symm
          · have hjn : ¬ hH_coord.eigenvalues j < E₀ + g_inv_r / 2 := fun ha => by linarith only [ha, hj2, hg_le, hg_inv_pos]
            simp only [hk1, hjn, ↓reduceIte, Complex.ofReal_one, one_mul, zero_mul]
            have hne : ((hHs.eigenvalues k : ℝ) : ℂ) ≠ (((hH_coord.eigenvalues j - z₀ : ℝ)) : ℂ) := fun he => by
              have hr := Complex.ofReal_injective he
              linarith only [hr, hk1, hj2, hW_lt, hg_le, hg_inv_pos]
            have hsub : (((hHs.eigenvalues k : ℝ) : ℂ) - (((hH_coord.eigenvalues j - z₀ : ℝ)) : ℂ)) * wv k = 0 := by
              linear_combination hdw k
            exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
          · have hkn : ¬ hHs.eigenvalues k ≤ E₀ - z₀ + W := fun ha => by linarith only [ha, hk2, hW_lt, hg_le, hg_inv_pos]
            have hjn : ¬ hH_coord.eigenvalues j < E₀ + g_inv_r / 2 := fun ha => by linarith only [ha, hj2, hg_le, hg_inv_pos]
            simp only [hkn, hjn, ↓reduceIte, Complex.ofReal_zero]
        have hProj_def : Proj = Us * Matrix.diagonal (fun k => ((if hHs.eigenvalues k ≤ τ then (1 : ℝ) else 0 : ℝ) : ℂ)) * Usᴴ := by
          dsimp only [Proj, lowEnergyProj, hermFunGen, Us, τ, hHs]
        rw [hProj_def]
        calc (Us * Matrix.diagonal (fun k => ((if hHs.eigenvalues k ≤ τ then (1 : ℝ) else 0 : ℝ) : ℂ)) * Usᴴ) *ᵥ vj
            = Us *ᵥ (Matrix.diagonal (fun k => ((if hHs.eigenvalues k ≤ τ then (1 : ℝ) else 0 : ℝ) : ℂ)) *ᵥ wv) := by
                simp only [wv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          _ = Us *ᵥ ((if hH_coord.eigenvalues j < E₀ + g_inv_r / 2 then (1 : ℂ) else 0) • wv) := by rw [hdiag_w]
          _ = _ := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hUs1, Matrix.one_mulVec]
      have hmul : Proj * Uc = Uc * Matrix.diagonal (fun j => if hH_coord.eigenvalues j < E₀ + g_inv_r / 2 then (1 : ℂ) else 0) := by
        ext p j
        have h1 : (Proj * Uc) p j = (Proj *ᵥ fun r => Uc r j) p := by simp [Matrix.mul_apply, mulVec, dotProduct]
        rw [h1, hact j]; simp [Matrix.mul_diagonal, mul_comm]
      calc Proj = Proj * (Uc * Ucᴴ) := by rw [hUc1, Matrix.mul_one]
        _ = (Proj * Uc) * Ucᴴ := by rw [← Matrix.mul_assoc]
        _ = Uc * Matrix.diagonal (fun j => if hH_coord.eigenvalues j < E₀ + g_inv_r / 2 then (1 : ℂ) else 0) * Ucᴴ := by rw [hmul]
        _ = P_low_coord := by
            dsimp only [P_low_coord, hermFunGen]; refine congrArg (fun D => Uc * D * Ucᴴ) ?_
            ext a b; simp only [Matrix.diagonal_apply]; split_ifs <;> simp
    -- Apply `PauliCluster.low_energy_mean_approx_z0` to `H_coord`!
    have hmean_c := PauliCluster.low_energy_mean_approx_z0 hH_coord
      (PauliCluster.lowEnergyProj_isHermitian hH_coord B ε)
      (PauliCluster.lowEnergyProj_mul_self hH_coord B ε)
      (PauliCluster.lowEnergyProj_trace_re hH_coord hB (by linarith only [hε_52]) hω hA_P)
      hH_heis hH_heis_tr hY_H
    -- Transport `((Proj * H_coord).trace).re = ((P_low_segs * H_segs).trace).re`!
    have htr_eq : ((Proj * H_coord).trace).re = ((P_low_segs * H_segs).trace).re := by
      rw [hProj_eq]
      have hc : P_low_coord * H_coord =
          hermFunGen hH_coord (fun lam => (if lam < E₀ + g_inv_r / 2 then 1 else 0) * lam) := by
        dsimp only [P_low_coord]; conv_lhs => arg 2; rw [← hermFunGen_id hH_coord]
        rw [hermFunGen_mul]; rfl
      have hs : P_low_segs * H_segs =
          hermFunGen hH_segs (fun lam => (if lam < E₀ + g_inv_r / 2 then 1 else 0) * lam) := by
        dsimp only [P_low_segs]; rw [← hE_eq]; conv_lhs => arg 2; rw [← hermFunGen_id hH_segs]
        rw [hermFunGen_mul]; rfl
      rw [hc, hs, hermFunGen_trace_re, hermFunGen_trace_re]
      exact hsum_eq (fun lam => (if lam < E₀ + g_inv_r / 2 then 1 else 0) * lam)
    dsimp only [z₀] at hz0_eq
    rw [htr_eq, hz0_eq] at hmean_c
    have hdiv_eq : ((P_low_segs * H_segs).trace).re / ((2 ^ N : ℕ) : ℝ) =
        (1 / (2 ^ N : ℝ)) * ((P_low_segs * H_segs).trace).re := by
      push_cast; ring
    rwa [hdiv_eq]
  exact ⟨hY_H, hE_add, hmean⟩

private lemma nat_ke_bounds {L a m bL bR : ℕ} (hL24 : 288 ≤ L) (ha : a ≤ L / 12)
    (hm1 : L ≤ m) (hm2 : m ≤ 2 * L) (hbL : bL = m / 2 - a) (hbR : bR = m - m / 2 - a) :
    bL + bR = m - 2 * a ∧
    0 < 2 * ((bL + bR) / 2) ∧
    L / 4 ≤ 2 * ((bL + bR) / 2) ∧
    2 * ((bL + bR) / 2) ≤ 8 * L ∧
    L - (2 * a + 1) ≤ 2 * ((bL + bR) / 2) ∧
    2 * a + 1 ≤ L ∧
    2 ≤ bL + bR ∧
    2 * ((bL + bR) / 2) ≤ 4 * L := by
  omega

open Classical in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Multi-Wire Linearized Heisenberg Approximation & Ground-Energy Additivity (`lem:wire` Step 1, Section 6.4)**:
    Given `P : Sec6Params h` and `H_pair : PairCouplingHyp h P`, there exist universal constants
    `c_add > 0` and `C_L_mw ≥ max P.C_Lg (24 * P.K_ξ * (P.S.a_star0 + 2))` such that for EVERY
    max-degree-3 graph `(N, lenEdges)` (`N ≥ 1`, `m_e ∈ [L, 2 L]`, `L ≥ C_L_mw * (log (N + 2) + 1)`),
    EVERY `halfLen` with `L ≤ 2 * halfLen ≤ 2 * L`, and EVERY intact edge list `intact`:
    letting `segs := subsetSegs lenEdges (List.range N) intact`, `ρ := P.rhoB L`, and
    `H_heis := ∑_{e intact} J_e • spinDot N (src e) (dst e)` (with `J_e = E_t - E_s` from `H_pair`):
    1. There exists a unitary coordinate change `H_coord = V * H_segs * Vᴴ` with filter error `ε ≤ 1 / 52`,
       linearized operator approximation `opNormBoundGen (linearizedOp hH_coord B - H_heis) (ρ^L * e^{-c_add L})`,
       and low-energy block approximation `opNormBoundGen (Y - H_heis ⊗ |ω⟩⟨ω|) (ρ^L * e^{-c_add L})`,
    2. **Ground-energy additivity**:
       `|hermGroundEnergy hH_segs - energyShift hH_segs (P.B L) - hermGroundEnergy hH_heis| ≤ ρ^L * e^{-c_add L}`,
    3. **Low-energy mean vs `z₀` approximation**:
       `|((P_low_segs * H_segs).trace).re / 2^N - energyShift hH_segs (P.B L)| ≤ 2 * ρ^L * e^{-c_add L}`! -/
theorem multiwire_linearizedOp_and_groundEnergy_approx {h : BaseTraceHyp}
    (P : Sec6Params h) (H_pair : PairCouplingHyp h P) :
    ∃ (c_add C_L_mw : ℝ) (_hc_add : 0 < c_add)
      (hCL_ge : max P.C_Lg (24 * (P.K_ξ : ℝ) * ((P.S.a_star0 : ℝ) + 2)) ≤ C_L_mw),
      ∀ {N : ℕ} (hN : 1 ≤ N) (lenEdges : List (ℕ × ℕ × ℕ)) (L halfLen : ℕ)
        (hL_C : C_L_mw * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ))
        (hvalid : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ L ≤ e.2.2 ∧ e.2.2 ≤ 2 * L)
        (_hdeg : ∀ v : Fin N, Fintype.card (Inc
          (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩ : Fin N))
          (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩ : Fin N)) v) ≤ 3)
        (_hh_lo : L ≤ 2 * halfLen) (_hh_hi : 2 * halfLen ≤ 2 * L)
        (intact : List ℕ),
          let mE := lenEdges.length
          let src : Fin mE → Fin N := fun e => ⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩
          let dst : Fin mE → Fin N := fun e => ⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩
          let segs := subsetSegs lenEdges (List.range N) intact
          have hL2 : 2 ≤ L := by
            have hlog : 0 ≤ Real.log ((N : ℝ) + 2) :=
              Real.log_nonneg (by have hNr : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN; linarith only [hNr])
            have hCL2 : (2 : ℝ) ≤ C_L_mw :=
              le_trans (by have hnn : (0 : ℝ) ≤ (P.S.a_star0 : ℝ) := Nat.cast_nonneg _; linarith only [hnn, P.hCLg_ge])
                (le_trans (le_max_left _ _) hCL_ge)
            exact_mod_cast (by nlinarith only [hL_C, hlog, hCL2] : (2 : ℝ) ≤ (L : ℝ))
          have hval_segs : ValidSegs N segs := by
            have h' := subsetSegs_valid (edges := lenEdges) (verts := List.range N) (intact := intact)
              (fun e he => ⟨(hvalid e he).2.2.1, by have := (hvalid e he).2.2.2.1; omega⟩)
            simpa [List.length_range] using h'
          let hH_segs := segsActHam_isHermitian N segs hval_segs
          let ρ := P.rhoB L hL2
          let J_edge : Fin mE → ℝ := fun e =>
            H_pair.E_t (lenEdges[e.val]'e.isLt).2.2 (Fintype.card (Inc src dst (src e)))
              (Fintype.card (Inc src dst (dst e))) halfLen -
            H_pair.E_s (lenEdges[e.val]'e.isLt).2.2 (Fintype.card (Inc src dst (src e)))
              (Fintype.card (Inc src dst (dst e))) halfLen
          let H_heis : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
            ∑ e ∈ (Finset.univ : Finset (Fin mE)).filter (fun e => intact.contains e.val = true),
              ((J_edge e : ℝ) : ℂ) • spinDot N (src e) (dst e)
          have hH_heis : H_heis.IsHermitian := by
            dsimp only [H_heis]
            rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [conjTranspose_smul, (spinDot_isHermitian N (src e) (dst e)).eq,
              RCLike.star_def, Complex.conj_ofReal]
          let P_low_segs := hermFunGen hH_segs
            (fun lam => if lam < hermGroundEnergy hH_segs + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0)
          (∃ (V : Matrix (Fin (2 ^ N) × (Fin (segsTotalDiamonds segs) → CellIdx))
                        (Fin (2 ^ N) × (Fin (segsTotalDiamonds segs) → CellIdx)) ℂ)
             (_ : V * Vᴴ = 1) (_ : Vᴴ * V = 1)
             (hH_coord : (V * segsActHam N segs hval_segs * Vᴴ).IsHermitian)
             (ε : ℝ) (ω : (Fin (segsTotalDiamonds segs) → CellIdx) → ℂ),
               0 ≤ ε ∧ ε ≤ 1 / 52 ∧ normSqG ω = 1 ∧
               opNormBoundGen (filterA hH_coord (P.B L) -
                 (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ PauliCluster.ketBra ω ω) ε ∧
               opNormBoundGen (linearizedOp hH_coord (P.B L) - H_heis)
                 (ρ ^ L * Real.exp (-c_add * (L : ℝ))) ∧
               opNormBoundGen (lowEnergyProj hH_coord (P.B L) ε * shiftedHam hH_coord (P.B L) *
                   lowEnergyProj hH_coord (P.B L) ε - H_heis ⊗ₖ PauliCluster.ketBra ω ω)
                 (ρ ^ L * Real.exp (-c_add * (L : ℝ)))) ∧
          |hermGroundEnergy hH_segs - energyShift hH_segs (P.B L) - hermGroundEnergy hH_heis| ≤
            ρ ^ L * Real.exp (-c_add * (L : ℝ)) ∧
          |((P_low_segs * segsActHam N segs hval_segs).trace).re / ((2 ^ N : ℕ) : ℝ) -
              energyShift hH_segs (P.B L)| ≤
            2 * (ρ ^ L * Real.exp (-c_add * (L : ℝ))) := by
  -- Assemble all universal constants (depending ONLY on `P` and `H_pair`)
  have h2CB : 1 ≤ 2 * P.C_B := by linarith [P.C_B_ge_8]
  have hK12 : (12 : ℝ) ≤ (P.K_ξ : ℝ) := by exact_mod_cast P.hK_ξ
  have hK_pos : (0 : ℝ) < (P.K_ξ : ℝ) := by linarith only [hK12]
  obtain ⟨c_pair, L_pair0, hc_pair, hL0_sw, hL0_K, hpair_K⟩ :=
    isolated_pair_K_readout_and_spec P H_pair
  obtain ⟨c_net, C_Lnet, hc_net, hCLnet_ge, hfilt⟩ :=
    filter_and_log_bounds_of_tendsto P.S (2 * P.C_B) h2CB P.K_ξ P.hK_ξ
  obtain ⟨C_Lsub, hCLsub_ge, hsub_spec⟩ := subset_uniform_gap_and_compSpectralSpec P
  obtain ⟨c_tm_a, C_tm_a, L_w0, hc_tm_a, hC_tm_a, hLw0_24K, hwire⟩ := wireRemainder_with_halfLen P
  obtain ⟨c_loc, C_loc, a_loc0, _ha_loc0_S, hc_loc, hC_loc, hloc⟩ :=
    localStar_allQVal_bounds P.S (2 * (P.K_ξ : ℝ) * (2 * P.C_B)) (by nlinarith only [h2CB, hK12])
      c_tm_a C_tm_a hc_tm_a hC_tm_a
  let c_add : ℝ := min (P.c₀ / 16) (min (c_pair / 2) (min (c_net / 2) 10))
  have hc_add : 0 < c_add :=
    lt_min (by have := P.hc₀; positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  -- Constants for absorbing all polynomial & subexponential `exp(C * √L)` factors into `L ≥ C_L_mw * (log (N + 2) + 1)`
  let C_odd_tot : ℝ := P.C_odd + H_pair.C_agree
  have hC_odd_tot_pos : 0 < C_odd_tot := add_pos P.hC_odd H_pair.hC_agree
  let M_mw : ℝ := 4 * (2 * 33408 * 256 * (3 * P.C₀) * (4 * P.r_minus⁻¹)) + 1
  have hM_mw : 1 ≤ M_mw := by
    have hnn : 0 ≤ 4 * (2 * 33408 * 256 * (3 * P.C₀) * (4 * P.r_minus⁻¹)) := by
      have := P.hC₀; have := P.hr_minus; positivity
    dsimp only [M_mw]; linarith only [hnn]
  let C_L_small : ℝ := (Real.log (3072 * P.C₀ + 2) + 2) / (P.c₀ / 4)
  let C_L_loc : ℝ := 2 * (P.K_ξ : ℝ) * ((Real.log (8 * C_loc + 2) + 2) / c_loc + 1)
  let C_L_mw_err : ℝ := (Real.log M_mw + C_odd_tot ^ 2 / (4 * (P.c₀ / 16)) + 4) / (P.c₀ / 16)
  let C_L_pair : ℝ := (Real.log 16 + H_pair.C_sw ^ 2 / (4 * (c_pair / 4)) + 4) / (c_pair / 4)
  let C_L_eps : ℝ := (Real.log 6400 + 2) / c_net
  let C_L_read : ℝ := (Real.log 200000 + H_pair.C_sw ^ 2 / (4 * (c_net / 4)) + 4) / (c_net / 4)
  let C_L_base : ℝ := max (max (max P.C_Lg C_Lsub) (max C_Lnet (24 * (P.K_ξ : ℝ) * ((P.S.a_star0 : ℝ) + 2))))
    (max (max (L_pair0 : ℝ) (L_w0 : ℝ)) (max ((P.K_ξ : ℝ) * ((a_loc0 : ℝ) + 2)) 10))
  let C_L_mw : ℝ := max C_L_base
    (max (max C_L_small C_L_loc) (max (max C_L_mw_err C_L_pair) (max C_L_eps C_L_read)))
  have hCL_ge : max P.C_Lg (24 * (P.K_ξ : ℝ) * ((P.S.a_star0 : ℝ) + 2)) ≤ C_L_mw :=
    max_le (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) (le_max_left _ _))
      (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) (le_max_left _ _))
  refine ⟨c_add, C_L_mw, hc_add, hCL_ge, ?_⟩
  intro N hN lenEdges L halfLen hL_C hvalid hdeg hh_lo hh_hi intact
    mE src dst segs hL2 hval_segs hH_segs ρ J_edge H_heis hH_heis P_low_segs
  have hlogN_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by have hNr : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN; linarith only [hNr])
  have hCL_mw_nn : 0 ≤ C_L_mw := le_trans (by positivity) (le_trans (le_max_right _ _) hCL_ge)
  have hL_ge_CL : C_L_mw ≤ (L : ℝ) := by nlinarith only [hL_C, hlogN_nn, hCL_mw_nn]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL_pair0 : L_pair0 ≤ L := by
    have h1 : (L_pair0 : ℝ) ≤ (L : ℝ) :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge_CL
    exact_mod_cast h1
  have hL_w0 : L_w0 ≤ L := by
    have h1 : (L_w0 : ℝ) ≤ (L : ℝ) :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge_CL
    exact_mod_cast h1
  have hL_10 : 10 ≤ L := by
    have h1 : (10 : ℝ) ≤ (L : ℝ) :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge_CL
    exact_mod_cast h1
  have hL_sw : H_pair.L_sw0 ≤ L := le_trans hL0_sw hL_pair0
  have hL_oddB : P.L_odd_B ≤ L := le_trans (le_trans (le_max_left _ _) H_pair.hL_sw0) hL_sw
  have hL_odd2B : P.L_odd_2B ≤ L := le_trans (le_trans (le_max_right _ _) H_pair.hL_sw0) hL_sw
  have hL_net : C_Lnet * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) (le_max_left _ _))
      (by linarith only [hlogN_nn])) hL_C
  have hL_sub : C_Lsub * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) (le_max_left _ _))
      (by linarith only [hlogN_nn])) hL_C
  have hL_Lg : P.C_Lg * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) hCL_ge) (by linarith only [hlogN_nn])) hL_C
  let a := L / P.K_ξ
  have haS : P.S.a_star0 ≤ a :=
    (Nat.le_div_iff_mul_le (by have := P.hK_ξ; omega)).mpr (by
      have hK := le_trans hL0_K hL_pair0; nlinarith [P.hK_ξ, P.S.ha_star0])
  have ha1 : 1 ≤ a := le_trans (by have := P.S.ha_star0; omega) haS
  have ha_loc0 : a_loc0 ≤ a := by
    have hr : (P.K_ξ : ℝ) * ((a_loc0 : ℝ) + 2) ≤ (L : ℝ) :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge_CL
    have hnat : P.K_ξ * a_loc0 ≤ L := by
      have hr2 : ((P.K_ξ * a_loc0 : ℕ) : ℝ) ≤ (L : ℝ) := by push_cast; nlinarith only [hr, hK_pos]
      exact_mod_cast hr2
    dsimp [a]; exact (Nat.le_div_iff_mul_le (by have := P.hK_ξ; omega)).mpr (by rw [mul_comm]; exact hnat)
  have ha_ge_half : (L : ℝ) / (2 * (P.K_ξ : ℝ)) ≤ (a : ℝ) := by
    have hL24K : 24 * P.K_ξ ≤ L := le_trans hLw0_24K hL_w0
    have hnat : L ≤ 2 * P.K_ξ * a := by
      have hdiv := Nat.div_add_mod L P.K_ξ
      have hmod := Nat.mod_lt L (by have := P.hK_ξ; omega : 0 < P.K_ξ)
      dsimp [a] at ha1 ⊢; nlinarith
    have hr : (L : ℝ) ≤ 2 * (P.K_ξ : ℝ) * (a : ℝ) := by exact_mod_cast hnat
    rw [div_le_iff₀ (by positivity)]; linarith only [hr]
  have ha_le_div : (a : ℝ) ≤ (L : ℝ) / (P.K_ξ : ℝ) := by
    have hr : (a : ℝ) * (P.K_ξ : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.div_mul_le_self L P.K_ξ
    exact (le_div_iff₀ hK_pos).mpr hr
  have ha_le_L : (a : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.div_le_self L P.K_ξ
  have ha_le12 : a ≤ L / 12 := by dsimp [a]; exact Nat.div_le_div_left P.hK_ξ (by omega : 0 < 12)
  have hL24 : 288 ≤ L := le_trans (by have := P.hK_ξ; omega : 288 ≤ 24 * P.K_ξ) (le_trans hLw0_24K hL_w0)
  let mLen : Fin mE → ℕ := fun e => (lenEdges[e.val]'e.isLt).2.2
  let bL : Fin mE → ℕ := fun e => cutHalfLen (mLen e) true - a
  let bR : Fin mE → ℕ := fun e => cutHalfLen (mLen e) false - a
  let x : Fin mE → Bool := fun e => intact.contains e.val
  have hmE_le : (mE : ℝ) ≤ 2 * (N : ℝ) := by
    have hsum := sum_card_inc_eq_two_mul src dst
    have h3N : ∑ v : Fin N, Fintype.card (Inc src dst v) ≤ 3 * N := by
      calc ∑ v : Fin N, Fintype.card (Inc src dst v)
          ≤ ∑ _v : Fin N, 3 := Finset.sum_le_sum fun v _ => hdeg v
        _ = 3 * N := by simp [mul_comm]
    exact_mod_cast (by omega : mE ≤ 2 * N)
  have hB_pos : 0 < P.B L := by unfold Sec6Params.B; have := P.C_B_ge_8; nlinarith only [this, hL_pos]
  have hB_ge80 : (80 : ℝ) ≤ P.B L := by
    unfold Sec6Params.B; have hL10r : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_10
    nlinarith only [P.C_B_ge_8, hL10r]
  have hvalid_a : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ 2 * a + 2 ≤ e.2.2 := fun e he => by
    have hv := hvalid e he
    exact ⟨hv.1, hv.2.1, hv.2.2.1, by omega⟩
  -- Step 1: Coordinate unitary `V` and exact 1-copy/2-copy Trotter limits!
  obtain ⟨V, hV1, hV2, htend_all⟩ :=
    coordActHam_equiv_and_tendsto P.S lenEdges a haS hvalid_a hdeg x intact (fun _ => rfl)
  set H_coord := V * segsActHam N segs hval_segs * Vᴴ
  set E_star := graphRefOffset h src dst mLen hdeg x
  set H_sh := H_coord - ((E_star : ℝ) : ℂ) • 1
  have hH_coord : H_coord.IsHermitian := by
    dsimp only [H_coord]
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hH_segs.eq, Matrix.mul_assoc]
  have hH_sh : H_sh.IsHermitian := by
    dsimp only [H_sh]
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hH_coord.eq,
      RCLike.star_def, Complex.conj_ofReal]
  -- Step 2: Filter approximation at `t ∈ {B / 2, B, 2 B}` + shifted filter & high-energy bounds!
  have hfilt_at : ∀ t : ℝ, (L : ℝ) / (2 * P.C_B) ≤ t → t ≤ 2 * P.C_B * (L : ℝ) →
      let ε₀ := 24 * Real.exp (-c_net * (L : ℝ))
      ε₀ ≤ 1 / 16 ∧
      |((hermExp hH_sh t).trace).re / (2 ^ N : ℝ) - 1| ≤ ε₀ ∧
      opNormBoundGen (partialTraceRight (hermExp hH_sh t) - 1) ε₀ ∧
      ∃ ω : (Fin (segsTotalDiamonds segs) → CellIdx) → ℂ, normSqG ω = 1 ∧
        opNormBoundGen (hermExp hH_sh t -
          (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) ⊗ₖ PauliCluster.ketBra ω ω) ε₀ := fun t ht1 ht2 => by
    have ht_nn : 0 ≤ t := le_trans (div_nonneg hL_pos.le (by positivity)) ht1
    obtain ⟨h1c, h2c⟩ := htend_all hH_coord hH_sh ht_nn
    exact hfilt hN lenEdges L hL_net hvalid hdeg haS x hH_sh ht1 ht2 h1c h2c
  have ht_half_lo : (L : ℝ) / (2 * P.C_B) ≤ P.B L / 2 := by
    unfold Sec6Params.B
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hcb := P.C_B_ge_8
    have h2 : (2 : ℝ) ≤ 2 * P.C_B ^ 2 := by nlinarith only [hcb]
    nlinarith only [h2, hL_pos]
  have ht_half_hi : P.B L / 2 ≤ 2 * P.C_B * (L : ℝ) := by
    unfold Sec6Params.B; have := P.C_B_ge_8; nlinarith only [this, hL_pos]
  have ht_B_lo : (L : ℝ) / (2 * P.C_B) ≤ P.B L := by linarith only [ht_half_lo, hB_pos]
  have ht_B_hi : P.B L ≤ 2 * P.C_B * (L : ℝ) := by unfold Sec6Params.B; have := P.C_B_ge_8; nlinarith only [this, hL_pos]
  have ht_2B_lo : (L : ℝ) / (2 * P.C_B) ≤ 2 * P.B L := by linarith only [ht_B_lo, hB_pos]
  have ht_2B_hi : 2 * P.B L ≤ 2 * P.C_B * (L : ℝ) := by unfold Sec6Params.B; linarith only [hL_pos]
  obtain ⟨_, _, hptr_half, _⟩ := hfilt_at (P.B L / 2) ht_half_lo ht_half_hi
  obtain ⟨_, htr_B, hptr_B, ω, hω, hfilt_B⟩ := hfilt_at (P.B L) ht_B_lo ht_B_hi
  obtain ⟨_, htr_2B, _, _⟩ := hfilt_at (2 * P.B L) ht_2B_lo ht_2B_hi
  set ε₀ := 24 * Real.exp (-c_net * (L : ℝ))
  set ε := 5 * ε₀
  have hε₀_nn : 0 ≤ ε₀ := by positivity
  have hε_nn : 0 ≤ ε := by positivity
  have hε_52 : ε ≤ 1 / 52 := by
    have hL_eps : C_L_eps * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _)))
        (by linarith only [hlogN_nn])) hL_C
    have hCL_eps_nn : 0 ≤ C_L_eps := div_nonneg (by
      have h := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6400); linarith only [h]) hc_net.le
    have hcL : Real.log 6400 ≤ c_net * (L : ℝ) := by
      have h1 : C_L_eps ≤ (L : ℝ) := by nlinarith only [hL_eps, hlogN_nn, hCL_eps_nn]
      have h2 := mul_le_mul_of_nonneg_left h1 hc_net.le
      dsimp only [C_L_eps] at h2; rw [mul_div_cancel₀ _ hc_net.ne'] at h2; linarith only [h2]
    have hexp : Real.exp (-c_net * (L : ℝ)) ≤ (6400 : ℝ)⁻¹ := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 6400), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith only [hcL])
    dsimp only [ε, ε₀]; linarith only [hexp]
  have hε₀_20 : ε₀ ≤ 1 / 20 := by dsimp only [ε] at hε_52; linarith only [hε_52]
  -- Universal gap on `H_segs` & transported to `H_coord`
  have hgap_segs := P.hgap_full hN lenEdges L hL_Lg hvalid hdeg intact
  have hgap_sub := hsub_spec hN lenEdges L hL_sub hvalid hdeg (List.range N) List.nodup_range
    (fun v hv => List.mem_range.mp hv) intact (fun k hk _ =>
      ⟨List.mem_range.mpr (hvalid _ (List.getElem_mem hk)).1,
       List.mem_range.mpr (hvalid _ (List.getElem_mem hk)).2.1⟩)
  set W_gap := 64 * Real.exp (-P.c_g * (L : ℝ))
  have hW_nn : 0 ≤ W_gap := by positivity
  have hW_ginv : W_gap ≤ (1 : ℝ) / (8 * (P.g_inv : ℝ)) := hgap_sub.1
  have hgap_card_segs : (Finset.univ.filter fun i => hH_segs.eigenvalues i ≤ hermGroundEnergy hH_segs + W_gap).card = 2 ^ N :=
    hgap_segs.2.1
  have hgap_dich_segs : ∀ i, hH_segs.eigenvalues i ≤ hermGroundEnergy hH_segs + W_gap ∨
      hermGroundEnergy hH_segs + P.g_net ≤ hH_segs.eigenvalues i := hgap_segs.2.2
  obtain ⟨_, _, hgap_card_c, hgap_dich_c⟩ :=
    conj_unitary_lowCluster_spec hH_segs hH_coord hV1 hV2 rfl hgap_card_segs hgap_dich_segs
  have hBg4 : 4 ≤ P.B L * P.g_net := by
    have h1 : P.B L * P.g_net = 4 * (2 * (P.C_pow : ℝ) * P.g_net) * (L : ℝ) := by
      unfold Sec6Params.B Sec6Params.C_B; ring
    have h2 : (200 : ℝ) ≤ 2 * (P.C_pow : ℝ) * P.g_net := by
      have := abs_nonneg (Real.log P.r_minus); linarith only [P.hC_pow_gap, this]
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    nlinarith only [h1, h2, hL1]
  obtain ⟨_, _, hr_c, hptr_c, hA_P_c, hη_hi_c⟩ :=
    shifted_filter_and_hi_bounds hH_coord hB_pos hε₀_nn hε₀_20 hW_nn
      (by linarith only [hgap_segs.1, P.hg_net]) hBg4 hH_sh hptr_half htr_B hptr_B hω hfilt_B htr_2B
      hgap_dich_c hgap_card_c
  set η_hi := 2 * Real.exp (-P.B L * P.g_net / 4)
  -- Step 3: Odd-parity decay rate properties (`ρ = P.rhoB L hL2`, `ρ2B`)
  have hoddB := P.hodd_B L hL_oddB
  have hodd2B := P.hodd_2B L hL_odd2B
  have hρ_lo : P.r_minus ≤ ρ := hoddB.1
  have hρ_hi : ρ ≤ P.r_plus := hoddB.2.1
  have hρ_pos : 0 < ρ := lt_of_lt_of_le P.hr_minus hρ_lo
  have hρ_lt1 : ρ < 1 := lt_of_le_of_lt hρ_hi P.hr_plus
  have hrm_lt1 : P.r_minus < 1 := lt_trans P.hr_lt P.hr_plus
  have hlog_rm_neg : Real.log P.r_minus < 0 := Real.log_neg P.hr_minus hrm_lt1
  have habs_log_rm : |Real.log P.r_minus| = -Real.log P.r_minus := abs_of_neg hlog_rm_neg
  have hrminus_pow_le_ρ : Real.exp (-|Real.log P.r_minus| * (L : ℝ)) ≤ ρ ^ L := by
    rw [habs_log_rm, neg_neg]
    calc Real.exp (Real.log P.r_minus * (L : ℝ)) = P.r_minus ^ L := by
          rw [← Real.rpow_def_of_pos P.hr_minus, Real.rpow_natCast]
      _ ≤ ρ ^ L := pow_le_pow_left₀ P.hr_minus.le hρ_lo L
  -- Step 4: Per-pair readout (`isolated_pair_K_readout_and_spec`) for every edge `e`
  have hpair_all : ∀ e : Fin mE,
      let du := Fintype.card (Inc src dst (src e))
      let dw := Fintype.card (Inc src dst (dst e))
      let C_pair : ℝ → ℕ → (Fin 2 → Fin 4) → ℂ := fun t s p =>
        let w_h := Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ (halfLen - a) *ᵥ StarJoining.freeVec s)
        NetworkContraction.contractPair
          (gpVec (starPiece (Inc src dst (src e)) a ha1) (localStarPauliOf P.S (hdeg (src e)) a haS (p 0)) s t)
          (gpVec (starPiece (Inc src dst (dst e)) a ha1) (localStarPauliOf P.S (hdeg (dst e)) a haS (p 1)) s t)
          ⟨(e, false), rfl⟩ ⟨(e, true), rfl⟩ ((normTransferMat h s t) ^ (mLen e - 2 * a))
          (fun _ => w_h) (fun _ => w_h)
      let M_pair_s : ℝ → ℕ → Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := fun t s =>
        (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) +
          (C_pair t s 0)⁻¹ • ∑ p ∈ (Finset.univ : Finset (Fin 2 → Fin 4)).erase 0,
            C_pair t s p • pauliStr 2 p
      ∃ M_pair_B M_pair_2B : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ,
        (∀ i j, Tendsto (fun s => M_pair_s (P.B L) s i j) atTop (nhds (M_pair_B i j))) ∧
        (∀ i j, Tendsto (fun s => M_pair_s (2 * P.B L) s i j) atTop (nhds (M_pair_2B i j))) ∧
        opNormBoundGen
          ((((P.B L : ℝ) : ℂ)⁻¹) • (M_pair_B - M_pair_2B) -
            ((J_edge e : ℝ) : ℂ) • spinDot 2 ⟨0, by omega⟩ ⟨1, by omega⟩)
          (Real.exp (-c_pair * (L : ℝ)) * |J_edge e| +
            Real.exp (-(4 * |Real.log P.r_minus| + 100) * (L : ℝ))) ∧
        |J_edge e| ≤ ρ ^ L * Real.exp (H_pair.C_sw * Real.sqrt (L : ℝ)) := fun e => by
    have hdu1 : 1 ≤ Fintype.card (Inc src dst (src e)) :=
      Fintype.card_pos_iff.mpr ⟨⟨(e, false), rfl⟩⟩
    have hdw1 : 1 ≤ Fintype.card (Inc src dst (dst e)) :=
      Fintype.card_pos_iff.mpr ⟨⟨(e, true), rfl⟩⟩
    have hm_b := (hvalid _ (List.getElem_mem e.isLt)).2.2.2
    have hpk := (hpair_K L (mLen e) (Fintype.card (Inc src dst (src e)))
      (Fintype.card (Inc src dst (dst e))) halfLen hL_pair0 hm_b.1 hm_b.2
      hdu1 (hdeg (src e)) hdw1 (hdeg (dst e)) hh_lo hh_hi).2 rfl rfl ⟨(e, false), rfl⟩ ⟨(e, true), rfl⟩
    obtain ⟨MB, M2B, h1, h2, h3⟩ := hpk
    have hJ_ub : |J_edge e| ≤ ρ ^ L * Real.exp (H_pair.C_sw * Real.sqrt (L : ℝ)) := by
      have hp := (H_pair.hpair L (mLen e) (Fintype.card (Inc src dst (src e)))
        (Fintype.card (Inc src dst (dst e))) halfLen hL_sw hm_b.1 hm_b.2
        hdu1 (hdeg (src e)) hdw1 (hdeg (dst e)) hh_lo hh_hi).2.1
      have hpow : ρ ^ mLen e ≤ ρ ^ L := pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le hm_b.1
      exact le_trans hp (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
    exact ⟨MB, M2B, h1, h2, h3, hJ_ub⟩
  choose M_pair_B M_pair_2B hMP_B_lim hMP_2B_lim hMP_op hJ_ub using hpair_all
  -- Step 5: Multi-wire comparison at `t ∈ {P.B L, 2 * P.B L}` via `multiwire_Mlog_sub_pairSum_bound` + `s → ∞`!
  set δ₀ := 3 * P.C₀ * Real.exp (-P.c₀ * ((L : ℝ) / 4))
  set δ_odd := 4 * P.r_minus⁻¹ * (ρ ^ L * Real.exp ((P.c₀ / 16) * (L : ℝ) + C_odd_tot * Real.sqrt (L : ℝ)))
  have hδ₀_nn : 0 ≤ δ₀ := by have := P.hC₀; positivity
  have hδ_odd_nn : 0 ≤ δ_odd := by have := P.hr_minus; positivity
  have hεloc_14 : C_loc * Real.exp (-c_loc * (a : ℝ)) ≤ 1 / 4 := by
    have hL_loc : C_L_loc * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right
        (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
        (by linarith only [hlogN_nn])) hL_C
    have hCL_loc_nn : 0 ≤ C_L_loc := by
      have h1 : 0 ≤ Real.log (8 * C_loc + 2) := Real.log_nonneg (by linarith only [hC_loc])
      dsimp only [C_L_loc]; positivity
    have h1 : C_L_loc ≤ (L : ℝ) := by nlinarith only [hL_loc, hlogN_nn, hCL_loc_nn]
    have hagt : (Real.log (8 * C_loc + 2) + 2) / c_loc ≤ (a : ℝ) := by
      have h2 : (Real.log (8 * C_loc + 2) + 2) / c_loc + 1 ≤ (L : ℝ) / (2 * (P.K_ξ : ℝ)) :=
        (le_div_iff₀ (by positivity : 0 < 2 * (P.K_ξ : ℝ))).mpr (by dsimp only [C_L_loc] at h1; linarith only [h1])
      linarith only [h2, ha_ge_half]
    have hexp : 8 * C_loc ≤ Real.exp (c_loc * (a : ℝ)) := by
      have hca : Real.log (8 * C_loc + 2) ≤ c_loc * (a : ℝ) := by
        have h2 := mul_le_mul_of_nonneg_left hagt hc_loc.le
        rw [mul_div_cancel₀ _ hc_loc.ne'] at h2; linarith only [h2]
      have he := Real.exp_le_exp.mpr hca
      rw [Real.exp_log (by linarith only [hC_loc])] at he; linarith only [he]
    rw [neg_mul, Real.exp_neg]
    have hpos := Real.exp_pos (c_loc * (a : ℝ))
    have hmul := mul_le_mul_of_nonneg_right hexp (inv_pos.mpr hpos).le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul; linarith only [hmul]
  have hsmall_mw : 16 * max 1 (Fintype.card (Fin mE) : ℝ) * (4 : ℝ) ^ 2 * δ₀ ≤ 1 / 2 := by
    have hL_sm : C_L_small * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
        (by linarith only [hlogN_nn])) hL_C
    have hlog1 : 0 ≤ Real.log (3072 * P.C₀ + 2) := Real.log_nonneg (by linarith only [P.hC₀])
    have hcL : Real.log (3072 * P.C₀ + 2) + Real.log ((N : ℝ) + 2) ≤ P.c₀ * ((L : ℝ) / 4) := by
      have h1 := mul_le_mul_of_nonneg_left hL_sm (by have := P.hc₀; positivity : 0 ≤ P.c₀ / 4)
      dsimp only [C_L_small] at h1
      rw [← mul_assoc, mul_div_cancel₀ _ (by have := P.hc₀; positivity : P.c₀ / 4 ≠ 0)] at h1
      nlinarith only [h1, hlog1, hlogN_nn]
    have hexp : (3072 * P.C₀ + 2) * ((N : ℝ) + 2) ≤ Real.exp (P.c₀ * ((L : ℝ) / 4)) := by
      have he := Real.exp_le_exp.mpr hcL
      rwa [Real.exp_add, Real.exp_log (by linarith only [P.hC₀]), Real.exp_log (by positivity)] at he
    have hmax_le : max 1 (Fintype.card (Fin mE) : ℝ) ≤ 2 * (N : ℝ) := by
      rw [Fintype.card_fin]; exact max_le (by linarith only [hN_pos, show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]) hmE_le
    have hprod_le : 16 * max 1 (Fintype.card (Fin mE) : ℝ) * (4 : ℝ) ^ 2 * (3 * P.C₀) ≤
        (1 / 2) * Real.exp (P.c₀ * ((L : ℝ) / 4)) := by
      have h1 : 16 * max 1 (Fintype.card (Fin mE) : ℝ) * (4 : ℝ) ^ 2 * (3 * P.C₀) ≤
          1536 * P.C₀ * (N : ℝ) := by
        have hnn : 0 ≤ P.C₀ := P.hC₀.le; nlinarith only [hmax_le, hnn]
      have h2 : 1536 * P.C₀ * (N : ℝ) ≤ (1 / 2) * ((3072 * P.C₀ + 2) * ((N : ℝ) + 2)) := by
        have hnn : 0 ≤ P.C₀ := P.hC₀.le; nlinarith only [hN_pos, hnn]
      linarith only [h1, h2, hexp]
    dsimp only [δ₀]; rw [neg_mul, Real.exp_neg]
    have hpos := Real.exp_pos (P.c₀ * ((L : ℝ) / 4))
    have hmul := mul_le_mul_of_nonneg_right hprod_le (inv_pos.mpr hpos).le
    have hrhs : (1 / 2) * Real.exp (P.c₀ * ((L : ℝ) / 4)) * (Real.exp (P.c₀ * ((L : ℝ) / 4)))⁻¹ = 1 / 2 := by
      rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
    rw [hrhs] at hmul
    linarith only [hmul]
  have hmw_at : ∀ (is2B : Bool),
      let t := if is2B then 2 * P.B L else P.B L
      let M_pair_lim := if is2B then M_pair_2B else M_pair_B
      opNormBoundGen
        ((M_log_exact hH_coord t - 1) -
          ∑ e ∈ (Finset.univ : Finset (Fin mE)).filter (fun e => x e = true),
            NetworkContraction.embedPairOp (src e) (dst e) (M_pair_lim e - 1))
        (33408 * (N : ℝ) ^ 2 * (4 : ℝ) ^ 4 * δ₀ * δ_odd) := fun is2B => by
    intro t M_pair_lim
    have ht_lo : (L : ℝ) / (2 * P.C_B) ≤ t := by cases is2B <;> simpa [t] using (by first | exact ht_B_lo | exact ht_2B_lo)
    have ht_hi : t ≤ 2 * (2 * P.C_B) * (L : ℝ) := by
      cases is2B
      · simp only [t, Bool.false_eq_true, ↓reduceIte]; linarith only [ht_B_hi, show (0 : ℝ) ≤ 2 * P.C_B * (L : ℝ) by positivity]
      · simp only [t, ↓reduceIte]; linarith only [ht_2B_hi, show (0 : ℝ) ≤ 2 * P.C_B * (L : ℝ) by positivity]
    have ht_hi_loc : t ≤ 2 * P.C_B * (L : ℝ) := by cases is2B <;> simpa [t] using (by first | exact ht_B_hi | exact ht_2B_hi)
    have ht_nn : 0 ≤ t := le_trans (div_nonneg hL_pos.le (by positivity)) ht_lo
    have h1c := (htend_all hH_coord hH_sh ht_nn).1
    have hMlog_eq : M_log_exact hH_coord t = M_log_exact hH_sh t :=
      (M_log_exact_sub_scalar hH_coord E_star t hH_sh).symm
    have hZsh_pos : 0 < partFn hH_sh t := partFn_pos hH_sh t
    have hZsh_ne : (partFn hH_sh t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZsh_pos.ne'
    -- Define the finite-`s` tensor network & pair-ratio approximants
    let T1 : ∀ (s : ℕ) (v : Fin N), Fin 4 → (Inc src dst v → HistIdx s) → ℂ := fun s v γ =>
      ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
        gpVec (starPiece (Inc src dst v) a ha1) (localStarPauliOf P.S (hdeg v) a haS γ) s t
    let Z_s : ℕ → ℂ := fun s =>
      NetworkContraction.contractNet src dst (fun v => T1 s v 0) (normGraphWireMat h bL bR x s t)
    let M_log_s : ℕ → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ := fun s =>
      (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) +
        (Z_s s)⁻¹ • ∑ Q ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0,
          NetworkContraction.contractNet src dst (fun v => T1 s v (Q v))
            (normGraphWireMat h bL bR x s t) • pauliStr N Q
    let C_pair_s : ℕ → Fin mE → (Fin 2 → Fin 4) → ℂ := fun s e p =>
      let w_h := Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ (halfLen - a) *ᵥ StarJoining.freeVec s)
      NetworkContraction.contractPair
        (gpVec (starPiece (Inc src dst (src e)) a ha1) (localStarPauliOf P.S (hdeg (src e)) a haS (p 0)) s t)
        (gpVec (starPiece (Inc src dst (dst e)) a ha1) (localStarPauliOf P.S (hdeg (dst e)) a haS (p 1)) s t)
        ⟨(e, false), rfl⟩ ⟨(e, true), rfl⟩ ((normTransferMat h s t) ^ (mLen e - 2 * a))
        (fun _ => w_h) (fun _ => w_h)
    let M_pair_s : ℕ → Fin mE → Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := fun s e =>
      (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) +
        (C_pair_s s e 0)⁻¹ • ∑ p ∈ (Finset.univ : Finset (Fin 2 → Fin 4)).erase 0,
          C_pair_s s e p • pauliStr 2 p
    -- Entrywise convergence `M_log_s → M_log_exact hH_coord t` and `M_pair_s → M_pair_lim`!
    have hMlog_lim : ∀ i j, Tendsto (fun s => M_log_s s i j) atTop (nhds (M_log_exact hH_coord t i j)) := by
      intro i j
      rw [hMlog_eq, M_log_exact_eq_pauli_sum hH_sh t]
      have hZ_lim : Tendsto Z_s atTop (nhds (partFn hH_sh t : ℂ)) := by
        have h0 := h1c 0
        have htr0 : ((pauliStr N 0 ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx) _ ℂ)) * hermExp hH_sh t).trace =
            (partFn hH_sh t : ℂ) := by
          rw [pauliStr_zero, Matrix.one_kronecker_one, Matrix.one_mul]
          unfold hermExp partFn; rw [hermFunGen_trace, Complex.ofReal_sum]
        rwa [htr0] at h0
      simp only [M_log_s, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      refine tendsto_const_nhds.add ((hZ_lim.inv₀ hZsh_ne).mul ?_)
      exact tendsto_finset_sum_local _ fun Q _ => (h1c Q).mul_const (pauliStr N Q i j)
    have hMP_lim_e : ∀ (e : Fin mE) (i j), Tendsto (fun s => M_pair_s s e i j) atTop (nhds (M_pair_lim e i j)) := by
      intro e i j
      cases is2B
      · exact hMP_B_lim e i j
      · exact hMP_2B_lim e i j
    have hdiff_lim : ∀ i j,
        Tendsto (fun s => ((M_log_s s - 1) -
            ∑ e ∈ (Finset.univ : Finset (Fin mE)).filter (fun e => x e = true),
              NetworkContraction.embedPairOp (src e) (dst e) (M_pair_s s e - 1)) i j)
          atTop (nhds (((M_log_exact hH_coord t - 1) -
            ∑ e ∈ (Finset.univ : Finset (Fin mE)).filter (fun e => x e = true),
              NetworkContraction.embedPairOp (src e) (dst e) (M_pair_lim e - 1)) i j)) := by
      intro i j
      simp only [Matrix.sub_apply, Matrix.sum_apply]
      refine ((hMlog_lim i j).sub tendsto_const_nhds).sub (tendsto_finset_sum_local _ fun e _ => ?_)
      -- Entrywise continuity of `embedPairOp` (linear map!)
      have hemb_sum : ∀ M : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ,
          NetworkContraction.embedPairOp (src e) (dst e) M i j =
            ∑ p : Fin 2 → Fin 4,
              ((4 : ℂ)⁻¹ * (pauliStr 2 p * M).trace) *
                pauliStr N (NetworkContraction.embedPairPauli (src e) (dst e) (p 0) (p 1)) i j := fun M => by
        unfold NetworkContraction.embedPairOp
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      simp_rw [hemb_sum]
      refine tendsto_finset_sum_local _ fun p _ => Tendsto.mul_const _ (Tendsto.const_mul _ ?_)
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply]
      exact tendsto_finset_sum_local _ fun r _ => tendsto_finset_sum_local _ fun c _ =>
        Tendsto.const_mul _ ((hMP_lim_e e c r).sub tendsto_const_nhds)
    refine opNormBoundGen_of_tendsto (by positivity) hdiff_lim ?_
    -- Show `multiwire_Mlog_sub_pairSum_bound` holds for eventually all `s`!
    have hev_w := hwire mLen L halfLen hL_w0 (fun e => (hvalid _ (List.getElem_mem e.isLt)).2.2.2)
      hh_lo hh_hi t ht_lo ht_hi
    have hev_loc : ∀ᶠ s : ℕ in atTop, ∀ v : Fin N,
        let w1 := Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ a *ᵥ StarJoining.freeVec s)
        (∀ γ : Fin 4, vecNormC (T1 s v γ) ≤ 4) ∧
        (∀ q1 : HistIdx s → ℝ,
          vecNormSqR q1 = 1 →
          (∀ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 → R.det = 1 → histRotMat s R *ᵥ q1 = q1) →
          vecNormR (w1 - q1) ≤ C_tm_a * Real.exp (-c_tm_a * (a : ℝ)) →
          ‖allQVal (T1 s v 0) q1 - 2‖ ≤ 2 * (C_loc * Real.exp (-c_loc * (a : ℝ)))) := by
      refine Filter.eventually_all.mpr fun v => ?_
      have ha_t_lo : (a : ℝ) / (2 * (P.K_ξ : ℝ) * (2 * P.C_B)) ≤ t := by
        have h1 : (a : ℝ) / (2 * (P.K_ξ : ℝ) * (2 * P.C_B)) ≤ (L : ℝ) / (2 * P.C_B) := by
          rw [div_le_div_iff₀ (by positivity) (by linarith only [h2CB])]
          have hmul : (a : ℝ) * (2 * P.C_B) ≤ (L : ℝ) * (2 * P.C_B) := mul_le_mul_of_nonneg_right ha_le_L (by linarith only [h2CB])
          have h2K : (L : ℝ) * (2 * P.C_B) ≤ (L : ℝ) * (2 * (P.K_ξ : ℝ) * (2 * P.C_B)) :=
            mul_le_mul_of_nonneg_left (by nlinarith only [hK12, h2CB]) hL_pos.le
          linarith only [hmul, h2K]
        exact le_trans h1 ht_lo
      have ha_t_hi : t ≤ (2 * (P.K_ξ : ℝ) * (2 * P.C_B)) * (a : ℝ) := by
        have h1 := (div_le_iff₀ (by positivity : 0 < 2 * (P.K_ξ : ℝ))).mp ha_ge_half
        nlinarith only [ht_hi_loc, h1, h2CB]
      filter_upwards [hloc (hdeg v) a ha_loc0 t ha_t_lo ha_t_hi] with s hs
      exact ⟨fun γ => (hs.1 γ).1, fun q1 hq1 hso3 hw1 => (hs.2.1 q1 hq1 hso3 hw1).1⟩
    -- Eventual odd-trace bound for every edge `e`
    have hev_odd : ∀ᶠ s : ℕ in atTop, ∀ e : Fin mE,
        let ke := 2 * ((bL e + bR e) / 2)
        2 * ((((normTransferMat h s t) ^ ke).trace -
            (StarJoining.parityOp s * (normTransferMat h s t) ^ ke).trace) / 2) ≤ δ_odd := by
      refine Filter.eventually_all.mpr fun e => ?_
      set ke := 2 * ((bL e + bR e) / 2)
      have hm_b := (hvalid _ (List.getElem_mem e.isLt)).2.2.2
      obtain ⟨hsum_eq, hke_pos, hke_lo, hke_hi, hke_ge, h2a1_le, _, hke_4L⟩ :=
        nat_ke_bounds hL24 ha_le12 hm_b.1 hm_b.2 rfl rfl
      change 0 < ke at hke_pos
      change L / 4 ≤ ke at hke_lo
      change ke ≤ 8 * L at hke_hi
      change L - (2 * a + 1) ≤ ke at hke_ge
      change ke ≤ 4 * L at hke_4L
      have hke_even : Even ke := ⟨(bL e + bR e) / 2, two_mul _⟩
      have ht_ge2 : 2 ≤ t := by
        cases is2B
        · simp only [t, Bool.false_eq_true, ↓reduceIte]; linarith only [hB_ge80]
        · simp only [t, ↓reduceIte]; linarith only [hB_ge80]
      have hwM_pos : 0 < wM h t ke hke_pos := wM_pos_of_even h ht_ge2 hke_pos hke_even
      -- Bound `4 * wM h t ke hke_pos ≤ δ_odd`!
      have h4wM_le : 4 * wM h t ke hke_pos ≤ δ_odd := by
        have hρ_ke : ρ ^ ke ≤ P.r_minus⁻¹ * (ρ ^ L * Real.exp ((P.c₀ / 16) * (L : ℝ))) := by
          have h1 : ρ ^ ke ≤ ρ ^ (L - (2 * a + 1)) := pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le hke_ge
          have h2 : ρ ^ L = ρ ^ (L - (2 * a + 1)) * ρ ^ (2 * a + 1) := by
            rw [← pow_add, Nat.sub_add_cancel h2a1_le]
          have h3 : ρ ^ (L - (2 * a + 1)) = ρ ^ L * (ρ ^ (2 * a + 1))⁻¹ := by
            rw [h2, mul_inv_cancel_right₀ (pow_ne_zero _ hρ_pos.ne')]
          have h4 : (ρ ^ (2 * a + 1))⁻¹ ≤ (P.r_minus ^ (2 * a + 1))⁻¹ :=
            inv_anti₀ (pow_pos P.hr_minus _) (pow_le_pow_left₀ P.hr_minus.le hρ_lo _)
          have h5 : (P.r_minus ^ (2 * a + 1))⁻¹ = P.r_minus⁻¹ * Real.exp ((2 * (a : ℝ)) * |Real.log P.r_minus|) := by
            rw [pow_succ, mul_inv, mul_comm, habs_log_rm, mul_neg, Real.exp_neg]
            congr 1; congr 1
            rw [mul_comm (2 * (a : ℝ)), ← Real.rpow_def_of_pos P.hr_minus,
              show (2 * (a : ℝ)) = ((2 * a : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
          have h6 : (2 * (a : ℝ)) * |Real.log P.r_minus| ≤ (P.c₀ / 16) * (L : ℝ) := by
            calc (2 * (a : ℝ)) * |Real.log P.r_minus|
                ≤ (2 * ((L : ℝ) / (P.K_ξ : ℝ))) * |Real.log P.r_minus| :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le_div (by norm_num)) (abs_nonneg _)
              _ = (2 * |Real.log P.r_minus| / (P.K_ξ : ℝ)) * (L : ℝ) := by ring
              _ ≤ (P.c₀ / 16) * (L : ℝ) := mul_le_mul_of_nonneg_right P.hK_ξ_odd hL_pos.le
          have h7 : Real.exp ((2 * (a : ℝ)) * |Real.log P.r_minus|) ≤ Real.exp ((P.c₀ / 16) * (L : ℝ)) :=
            Real.exp_le_exp.mpr h6
          calc ρ ^ ke ≤ ρ ^ L * (P.r_minus ^ (2 * a + 1))⁻¹ := by
                rw [h3] at h1; exact le_trans h1 (mul_le_mul_of_nonneg_left h4 (pow_nonneg hρ_pos.le _))
            _ = P.r_minus⁻¹ * (ρ ^ L * Real.exp ((2 * (a : ℝ)) * |Real.log P.r_minus|)) := by rw [h5]; ring
            _ ≤ P.r_minus⁻¹ * (ρ ^ L * Real.exp ((P.c₀ / 16) * (L : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 (pow_nonneg hρ_pos.le _)) (inv_nonneg.mpr P.hr_minus.le)
        have hwM_ub : wM h t ke hke_pos ≤ ρ ^ ke * Real.exp (C_odd_tot * Real.sqrt (L : ℝ)) := by
          cases is2B
          · simp only [t, Bool.false_eq_true, ↓reduceIte]
            have h1 := (hoddB.2.2 ke hke_pos hke_even hke_lo hke_hi).2
            have h2 : Real.exp (P.C_odd * Real.sqrt (L : ℝ)) ≤ Real.exp (C_odd_tot * Real.sqrt (L : ℝ)) :=
              Real.exp_le_exp.mpr (by dsimp only [C_odd_tot]; nlinarith only [H_pair.hC_agree, Real.sqrt_nonneg (L : ℝ)])
            exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (pow_nonneg hρ_pos.le _))
          · simp only [t, ↓reduceIte]
            have ht2 : 2 * P.B L = 8 * ((2 * P.C_pow : ℕ) : ℝ) * (L : ℝ) := by
              unfold Sec6Params.B Sec6Params.C_B; push_cast; ring
            have h1 := (hodd2B.2.2 ke hke_pos hke_even hke_lo hke_hi).2
            have h2 := (H_pair.hagree L hL_sw ke hke_4L).1
            have hk0_pos : 0 < 2 * (L / 2) := Nat.mul_pos (by decide) (Nat.div_pos hL2 (by decide))
            have hρ2_eq : (wM h (8 * ((2 * P.C_pow : ℕ) : ℝ) * (L : ℝ)) (2 * (L / 2)) hk0_pos) ^
                (((2 * (L / 2) : ℕ) : ℝ)⁻¹) = P.rho2B L hL2 := by
              unfold Sec6Params.rho2B; rw [ht2]
            rw [← ht2] at h1
            calc wM h (2 * P.B L) ke hke_pos
                ≤ P.rho2B L hL2 ^ ke * Real.exp (P.C_odd * Real.sqrt (L : ℝ)) := by simpa only [ht2, hρ2_eq] using h1
              _ ≤ (ρ ^ ke * Real.exp (H_pair.C_agree * Real.sqrt (L : ℝ))) * Real.exp (P.C_odd * Real.sqrt (L : ℝ)) :=
                  mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
              _ = ρ ^ ke * Real.exp (C_odd_tot * Real.sqrt (L : ℝ)) := by
                  rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [C_odd_tot]; ring
        calc 4 * wM h t ke hke_pos
            ≤ 4 * (ρ ^ ke * Real.exp (C_odd_tot * Real.sqrt (L : ℝ))) := mul_le_mul_of_nonneg_left hwM_ub (by norm_num)
          _ ≤ 4 * ((P.r_minus⁻¹ * (ρ ^ L * Real.exp ((P.c₀ / 16) * (L : ℝ)))) * Real.exp (C_odd_tot * Real.sqrt (L : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ_ke (Real.exp_pos _).le) (by norm_num)
          _ = δ_odd := by dsimp only [δ_odd]; rw [Real.exp_add]; ring
      have hlim := tendsto_oddProj_normTransferMat_pow_trace h hke_pos ht_nn
      have hev_2w : ∀ᶠ s : ℕ in atTop,
          (((normTransferMat h s t) ^ ke).trace -
            (StarJoining.parityOp s * (normTransferMat h s t) ^ ke).trace) / 2 < 2 * wM h t ke hke_pos :=
        hlim.eventually (gt_mem_nhds (by linarith only [hwM_pos]))
      filter_upwards [hev_2w] with s hs
      linarith only [hs, h4wM_le]
    filter_upwards [hev_w, hev_loc, hev_odd] with s hsw hsloc hsodd
    obtain ⟨q, hq_sq, _hq_par, hq_so3, hw_a, hw_h, hwh_even, hDcut_bd, hDint_bd, hDcut_odd, htr_ke⟩ := hsw
    set A := normTransferMat h s t
    set w_h := Real.exp (t * boundaryEnergy h) • (A ^ (halfLen - a) *ᵥ StarJoining.freeVec s)
    let D_cut : Fin mE → Matrix (HistIdx s) (HistIdx s) ℝ := fun e =>
      NetworkContraction.outerR
        (Real.exp (t * boundaryEnergy h) • (A ^ bL e *ᵥ StarJoining.freeVec s))
        (Real.exp (t * boundaryEnergy h) • (A ^ bR e *ᵥ StarJoining.freeVec s)) -
        NetworkContraction.outerR q q
    let D_intact : Fin mE → Matrix (HistIdx s) (HistIdx s) ℝ := fun e =>
      A ^ (bL e + bR e) - NetworkContraction.outerR q q
    let D : Fin mE → Matrix (HistIdx s) (HistIdx s) ℝ := fun e => if x e then D_intact e else D_cut e
    let c_v : Fin N → ℂ := fun v => (allQVal (T1 s v 0) q)⁻¹
    let Tnorm : ∀ v : Fin N, Fin 4 → (Inc src dst v → HistIdx s) → ℂ := fun v γ => c_v v • T1 s v γ
    have hc_ne : ∀ v : Fin N, allQVal (T1 s v 0) q ≠ 0 := fun v => by
      have hqbd := (hsloc v).2 q hq_sq hq_so3 hw_a
      have hge : (3 / 2 : ℝ) ≤ ‖allQVal (T1 s v 0) q‖ := by
        have htri := norm_sub_norm_le (2 : ℂ) (allQVal (T1 s v 0) q)
        rw [norm_sub_rev] at htri
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        linarith only [htri, h2, hqbd, hεloc_14]
      exact norm_ne_zero_iff.mp (by linarith only [hge])
    have hc_inv_le : ∀ v : Fin N, ‖c_v v‖ ≤ 1 := fun v => by
      have hqbd := (hsloc v).2 q hq_sq hq_so3 hw_a
      have hge : (1 : ℝ) ≤ ‖allQVal (T1 s v 0) q‖ := by
        have htri := norm_sub_norm_le (2 : ℂ) (allQVal (T1 s v 0) q)
        rw [norm_sub_rev] at htri
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        linarith only [htri, h2, hqbd, hεloc_14]
      dsimp only [c_v]; rw [norm_inv]; exact inv_le_one_of_one_le₀ hge
    have hq_ht : ∀ (α : Fin 3) (u : HistIdx s), histHalfTurnSign s α u * q u = q u := fun α u => by
      have hrot := hq_so3 (halfTurn3 α) (halfTurn3_so3 α).1 (halfTurn3_so3 α).2
      rw [histRotMat_halfTurn3] at hrot
      simpa [histHalfTurnMat, Matrix.mulVec_diagonal] using congrFun hrot u
    have hT_odd : ∀ (v : Fin N) (γ : Fin 4), γ ≠ 0 → ∃ α : Fin 3, ∀ g : Inc src dst v → HistIdx s,
        (∏ i : Inc src dst v, ((histHalfTurnSign s α (g i) : ℝ) : ℂ)) * Tnorm v γ g = -Tnorm v γ g := fun v γ hγ => by
      obtain ⟨α, hα⟩ : ∃ α : Fin 3, axisHalfTurnLabelSign α γ = -1 := by
        fin_cases γ
        · exact absurd rfl hγ
        · exact ⟨1, by simp [axisHalfTurnLabelSign]⟩
        · exact ⟨0, by simp [axisHalfTurnLabelSign]⟩
        · exact ⟨0, by simp [axisHalfTurnLabelSign]⟩
      refine ⟨α, fun g => ?_⟩
      have hht := gpVec_localStarPauli_halfTurn a ha1 (localStarUnitary_comm_totSpin P.S (hdeg v) a haS) α γ s t g
      rw [hα] at hht
      dsimp only [Tnorm, T1]; simp only [Pi.smul_apply, smul_eq_mul]
      change (∏ i : Inc src dst v, ((histHalfTurnSign s α (g i) : ℝ) : ℂ)) *
          (c_v v * (((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) *
            gpVec (starPiece (Inc src dst v) a ha1) (localStarPauliOf P.S (hdeg v) a haS γ) s t g)) = _
      have h1 : (∏ i : Inc src dst v, ((histHalfTurnSign s α (g i) : ℝ) : ℂ)) *
          gpVec (starPiece (Inc src dst v) a ha1) (localStarPauliOf P.S (hdeg v) a haS γ) s t g =
          -gpVec (starPiece (Inc src dst v) a ha1) (localStarPauliOf P.S (hdeg v) a haS γ) s t g := by
        simpa only [localStarPauliOf, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] using hht
      calc _ = (c_v v * ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ)) *
              ((∏ i : Inc src dst v, ((histHalfTurnSign s α (g i) : ℝ) : ℂ)) *
                gpVec (starPiece (Inc src dst v) a ha1) (localStarPauliOf P.S (hdeg v) a haS γ) s t g) := by ring
        _ = _ := by rw [h1]; ring
    have hD_odd : ∀ (e : Fin mE) (α : Fin 3) (b : Bool), x e = true →
        NetworkContraction.traceNormR (sideOddProj b (histHalfTurnSign s α) (D e)) ≤ δ_odd := fun e α b hxe => by
      dsimp only [D]; rw [hxe]; simp only [↓reduceIte, D_intact]
      have hk2 : 2 ≤ bL e + bR e :=
        (nat_ke_bounds hL24 ha_le12 (hvalid _ (List.getElem_mem e.isLt)).2.2.2.1
          (hvalid _ (List.getElem_mem e.isLt)).2.2.2.2 rfl rfl).2.2.2.2.2.2.1
      exact le_trans (traceNormR_sideOddProj_normTransferMat_pow_le h s t α b q hq_so3 hk2 (htr_ke e)) (hsodd e)
    have hbd_raw := (NetworkContraction.multiwire_Mlog_sub_pairSum_bound
      (src := src) (dst := dst)
      (fun e => fun heq => (hvalid _ (List.getElem_mem e.isLt)).2.2.1 (congrArg Fin.val heq))
      hdeg Tnorm q hq_sq (histHalfTurnSign s) (fun α u => by rw [sq]; exact TransferParity.histHalfTurnSign_sq s α u) hq_ht
      (fun v => by dsimp only [Tnorm, c_v]; rw [NetworkContraction.allQVal_smul, inv_mul_cancel₀ (hc_ne v)])
      hT_odd x D (fun _ _ => w_h - q) (fun _ _ => w_h - q)
      (by norm_num : (1 : ℝ) ≤ 4) hδ₀_nn hδ_odd_nn
      (fun v γ => by
        dsimp only [Tnorm]; rw [NetworkContraction.vecNormC_smul]
        calc ‖c_v v‖ * vecNormC (T1 s v γ) ≤ 1 * 4 := mul_le_mul (hc_inv_le v) ((hsloc v).1 γ) (NetworkContraction.vecNormC_nonneg _) zero_le_one
          _ = 4 := one_mul 4)
      (fun e => by dsimp only [D]; cases x e <;> [exact hDcut_bd e; exact hDint_bd e])
      hD_odd
      (fun e α b hxe => by dsimp only [D]; rw [hxe]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hDcut_odd e α b)
      (fun _ _ _ => le_trans hw_h (by dsimp only [δ₀]; have := P.hC₀; linarith [Real.exp_pos (-P.c₀ * ((L : ℝ) / 4))]))
      (fun _ _ _ => le_trans hw_h (by dsimp only [δ₀]; have := P.hC₀; linarith [Real.exp_pos (-P.c₀ * ((L : ℝ) / 4))]))
      (fun _ α _ _ u => hwh_even α u)
      (fun _ α _ _ u => hwh_even α u)
      hsmall_mw).2
    -- Identify the normalized `M_log` and `M_pair e` in `hbd_raw` with `M_log_s s` and `M_pair_s s e`!
    have hW_eq : (fun e => NetworkContraction.outerR q q + D e) = normGraphWireMat h bL bR x s t := by
      funext e; dsimp only [D, D_cut, D_intact, A]; unfold normGraphWireMat
      cases x e <;> simp
    have hMlog_ident :
        (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) +
          (NetworkContraction.contractNet src dst (fun v => Tnorm v 0) (fun e => NetworkContraction.outerR q q + D e))⁻¹ •
            ∑ Q ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0,
              NetworkContraction.contractNet src dst (fun v => Tnorm v (Q v))
                (fun e => NetworkContraction.outerR q q + D e) • pauliStr N Q = M_log_s s := by
      rw [hW_eq]
      have hcall_ne : (∏ v : Fin N, c_v v) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun v _ => inv_ne_zero (hc_ne v)
      have hS_sc : NetworkContraction.contractNet src dst (fun v => Tnorm v 0) (normGraphWireMat h bL bR x s t) =
          (∏ v : Fin N, c_v v) * Z_s s := contractNet_smul_all src dst c_v (fun v => T1 s v 0) _
      have hU_sc : ∑ Q ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0,
            NetworkContraction.contractNet src dst (fun v => Tnorm v (Q v))
              (normGraphWireMat h bL bR x s t) • pauliStr N Q =
          (∏ v : Fin N, c_v v) • ∑ Q ∈ (Finset.univ : Finset (Fin N → Fin 4)).erase 0,
            NetworkContraction.contractNet src dst (fun v => T1 s v (Q v))
              (normGraphWireMat h bL bR x s t) • pauliStr N Q := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun Q _ => ?_
        rw [contractNet_smul_all src dst c_v (fun v => T1 s v (Q v)) _, smul_smul]
      have hsc_cancel : ((∏ v : Fin N, c_v v) * Z_s s)⁻¹ * (∏ v : Fin N, c_v v) = (Z_s s)⁻¹ := by
        rw [mul_inv, mul_comm (∏ v : Fin N, c_v v)⁻¹, mul_assoc, inv_mul_cancel₀ hcall_ne, mul_one]
      rw [hS_sc, hU_sc, smul_smul, hsc_cancel]
    have hMpair_ident : ∀ e : Fin mE, x e = true →
        (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) +
          (NetworkContraction.contractPair (Tnorm (src e) 0) (Tnorm (dst e) 0)
            ⟨(e, false), rfl⟩ ⟨(e, true), rfl⟩ (NetworkContraction.outerR q q + D e)
            (fun _ => q + (w_h - q)) (fun _ => q + (w_h - q)))⁻¹ •
          ∑ p ∈ (Finset.univ : Finset (Fin 2 → Fin 4)).erase 0,
            NetworkContraction.contractPair (Tnorm (src e) (p 0)) (Tnorm (dst e) (p 1))
              ⟨(e, false), rfl⟩ ⟨(e, true), rfl⟩ (NetworkContraction.outerR q q + D e)
              (fun _ => q + (w_h - q)) (fun _ => q + (w_h - q)) • pauliStr 2 p =
        M_pair_s s e := fun e hxe => by
      have hqwh : q + (w_h - q) = w_h := by funext u; simp
      have hWe : NetworkContraction.outerR q q + D e = A ^ (mLen e - 2 * a) := by
        dsimp only [D, D_intact]; rw [hxe]; simp only [↓reduceIte, add_sub_cancel]
        have hsum_eq : bL e + bR e = mLen e - 2 * a :=
          (nat_ke_bounds hL24 ha_le12 (hvalid _ (List.getElem_mem e.isLt)).2.2.2.1
            (hvalid _ (List.getElem_mem e.isLt)).2.2.2.2 rfl rfl).1
        rw [hsum_eq]
      let scu : ℂ := c_v (src e) * ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst (src e))) (hdeg (src e)) a) : ℝ) : ℂ)
      let scw : ℂ := c_v (dst e) * ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst (dst e))) (hdeg (dst e)) a) : ℝ) : ℂ)
      have hsc_ne : scu * scw ≠ 0 := mul_ne_zero
        (mul_ne_zero (inv_ne_zero (hc_ne (src e))) (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'))
        (mul_ne_zero (inv_ne_zero (hc_ne (dst e))) (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'))
      have hTn_eq : ∀ v γ, Tnorm v γ =
          (c_v v * ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ)) •
            gpVec (starPiece (Inc src dst v) a ha1) (localStarPauliOf P.S (hdeg v) a haS γ) s t := fun v γ => by
        dsimp only [Tnorm, T1]; rw [smul_smul]
      have hcp_sc : ∀ p : Fin 2 → Fin 4,
          NetworkContraction.contractPair (Tnorm (src e) (p 0)) (Tnorm (dst e) (p 1))
            ⟨(e, false), rfl⟩ ⟨(e, true), rfl⟩ (NetworkContraction.outerR q q + D e)
            (fun _ => q + (w_h - q)) (fun _ => q + (w_h - q)) = (scu * scw) * C_pair_s s e p := fun p => by
        rw [hqwh, hWe, hTn_eq, hTn_eq]
        exact contractPair_smul_both scu scw _ _ _ _ _ _ _
      have hcp0 := hcp_sc 0
      simp only [Pi.zero_apply] at hcp0
      rw [hcp0]
      have hsum_sc : ∑ p ∈ (Finset.univ : Finset (Fin 2 → Fin 4)).erase 0,
            NetworkContraction.contractPair (Tnorm (src e) (p 0)) (Tnorm (dst e) (p 1))
              ⟨(e, false), rfl⟩ ⟨(e, true), rfl⟩ (NetworkContraction.outerR q q + D e)
              (fun _ => q + (w_h - q)) (fun _ => q + (w_h - q)) • pauliStr 2 p =
          (scu * scw) • ∑ p ∈ (Finset.univ : Finset (Fin 2 → Fin 4)).erase 0,
            C_pair_s s e p • pauliStr 2 p := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun p _ => by rw [hcp_sc p, smul_smul]
      have hsc_cancel : (scu * scw * C_pair_s s e 0)⁻¹ * (scu * scw) = (C_pair_s s e 0)⁻¹ := by
        rw [mul_inv, mul_comm (scu * scw)⁻¹, mul_assoc, inv_mul_cancel₀ hsc_ne, mul_one]
      rw [hsum_sc, smul_smul, hsc_cancel]
    have hsum_eq_mp : ∑ e ∈ (Finset.univ : Finset (Fin mE)).filter (fun e => x e = true),
          NetworkContraction.embedPairOp (src e) (dst e)
            (((1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) +
              (NetworkContraction.contractPair (Tnorm (src e) 0) (Tnorm (dst e) 0)
                ⟨(e, false), rfl⟩ ⟨(e, true), rfl⟩ (NetworkContraction.outerR q q + D e)
                (fun _ => q + (w_h - q)) (fun _ => q + (w_h - q)))⁻¹ •
              ∑ p ∈ (Finset.univ : Finset (Fin 2 → Fin 4)).erase 0,
                NetworkContraction.contractPair (Tnorm (src e) (p 0)) (Tnorm (dst e) (p 1))
                  ⟨(e, false), rfl⟩ ⟨(e, true), rfl⟩ (NetworkContraction.outerR q q + D e)
                  (fun _ => q + (w_h - q)) (fun _ => q + (w_h - q)) • pauliStr 2 p) - 1) =
        ∑ e ∈ (Finset.univ : Finset (Fin mE)).filter (fun e => x e = true),
          NetworkContraction.embedPairOp (src e) (dst e) (M_pair_s s e - 1) :=
      Finset.sum_congr rfl fun e he => by rw [hMpair_ident e (Finset.mem_filter.mp he).2]
    dsimp only at hbd_raw
    rw [hMlog_ident, hsum_eq_mp] at hbd_raw
    exact hbd_raw
  -- Step 6: Combine `t = B` and `t = 2B` via `multiwire_linearizedOp_bound` & `multiwire_heisenberg_approx`!
  have hK_lin_sub := NetworkContraction.multiwire_linearizedOp_bound
    (src := src) (dst := dst)
    (fun e => fun heq => (hvalid _ (List.getElem_mem e.isLt)).2.2.1 (congrArg Fin.val heq))
    x hB_pos (M_log_exact hH_coord (P.B L)) (M_log_exact hH_coord (2 * P.B L))
    M_pair_B M_pair_2B (hmw_at false) (hmw_at true)
  rw [← linearizedOp_eq_M_log_exact_sub hH_coord hB_pos] at hK_lin_sub
  have hK_heis_raw := NetworkContraction.multiwire_heisenberg_approx
    (fun e => fun heq => (hvalid _ (List.getElem_mem e.isLt)).2.2.1 (congrArg Fin.val heq))
    x (linearizedOp hH_coord (P.B L))
    (fun e => (((P.B L : ℝ) : ℂ)⁻¹) • (M_pair_B e - M_pair_2B e))
    J_edge (fun e => Real.exp (-c_pair * (L : ℝ)) * |J_edge e| +
      Real.exp (-(4 * |Real.log P.r_minus| + 100) * (L : ℝ)))
    hK_lin_sub (fun e _ => hMP_op e)
  -- Bound the two error terms cleanly by `(1 / 4) * ρ^L * exp(-c_add * L)` each!
  have herr_multi_le :
      (33408 * (N : ℝ) ^ 2 * (4 : ℝ) ^ 4 * δ₀ * δ_odd + 33408 * (N : ℝ) ^ 2 * (4 : ℝ) ^ 4 * δ₀ * δ_odd) / P.B L ≤
        (1 / 4) * (ρ ^ L * Real.exp (-c_add * (L : ℝ))) := by
    have hL_mw : C_L_mw_err * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (le_max_right _ _)))
        (by linarith only [hlogN_nn])) hL_C
    have hlogM_nn : 0 ≤ Real.log M_mw := Real.log_nonneg hM_mw
    have hsq_nn : 0 ≤ C_odd_tot ^ 2 / (4 * (P.c₀ / 16)) := by have := P.hc₀; positivity
    have hmul := mul_le_mul_of_nonneg_left hL_mw (by have := P.hc₀; positivity : 0 ≤ P.c₀ / 16)
    dsimp only [C_L_mw_err] at hmul
    rw [← mul_assoc, mul_div_cancel₀ _ (by have := P.hc₀; positivity : P.c₀ / 16 ≠ 0)] at hmul
    have ham := sqrt_mul_le_linear (C := C_odd_tot) (c := P.c₀ / 16) (L := (L : ℝ)) (by have := P.hc₀; positivity) hL_pos.le
    have hlogN2 : Real.log M_mw + 2 * Real.log ((N : ℝ) + 2) + C_odd_tot ^ 2 / (4 * (P.c₀ / 16)) ≤
        (P.c₀ / 16) * (L : ℝ) := by nlinarith only [hmul, hlogM_nn, hsq_nn, hlogN_nn]
    have hMN2 : M_mw * ((N : ℝ) + 2) ^ 2 ≤
        Real.exp ((P.c₀ / 16) * (L : ℝ) - C_odd_tot ^ 2 / (4 * (P.c₀ / 16))) := by
      have he := Real.exp_le_exp.mpr (by linarith only [hlogN2] :
        Real.log M_mw + 2 * Real.log ((N : ℝ) + 2) ≤ (P.c₀ / 16) * (L : ℝ) - C_odd_tot ^ 2 / (4 * (P.c₀ / 16)))
      rwa [Real.exp_add, Real.exp_log (by linarith only [hM_mw]),
        show (2 : ℝ) * Real.log ((N : ℝ) + 2) = Real.log (((N : ℝ) + 2) ^ 2) by rw [Real.log_pow]; ring,
        Real.exp_log (by positivity)] at he
    have hB1 : 1 ≤ P.B L := by linarith only [hB_ge80]
    have hdiv_le : (33408 * (N : ℝ) ^ 2 * (4 : ℝ) ^ 4 * δ₀ * δ_odd + 33408 * (N : ℝ) ^ 2 * (4 : ℝ) ^ 4 * δ₀ * δ_odd) / P.B L ≤
        (1 / 4) * M_mw * ((N : ℝ) + 2) ^ 2 * (ρ ^ L * Real.exp (-(3 * P.c₀ / 16) * (L : ℝ) + C_odd_tot * Real.sqrt (L : ℝ))) := by
      have hnum_eq : 33408 * (N : ℝ) ^ 2 * (4 : ℝ) ^ 4 * δ₀ * δ_odd + 33408 * (N : ℝ) ^ 2 * (4 : ℝ) ^ 4 * δ₀ * δ_odd =
          (2 * 33408 * 256 * (3 * P.C₀) * (4 * P.r_minus⁻¹)) * (N : ℝ) ^ 2 *
            (ρ ^ L * Real.exp (-(3 * P.c₀ / 16) * (L : ℝ) + C_odd_tot * Real.sqrt (L : ℝ))) := by
        dsimp only [δ₀, δ_odd]
        have hex : Real.exp (-P.c₀ * ((L : ℝ) / 4)) * Real.exp ((P.c₀ / 16) * (L : ℝ) + C_odd_tot * Real.sqrt (L : ℝ)) =
            Real.exp (-(3 * P.c₀ / 16) * (L : ℝ) + C_odd_tot * Real.sqrt (L : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ = (2 * 33408 * 256 * (3 * P.C₀) * (4 * P.r_minus⁻¹)) * (N : ℝ) ^ 2 *
              (ρ ^ L * (Real.exp (-P.c₀ * ((L : ℝ) / 4)) * Real.exp ((P.c₀ / 16) * (L : ℝ) + C_odd_tot * Real.sqrt (L : ℝ)))) := by ring
          _ = _ := by rw [hex]
      have hdiv1 := div_le_self (a := 33408 * (N : ℝ) ^ 2 * (4 : ℝ) ^ 4 * δ₀ * δ_odd + 33408 * (N : ℝ) ^ 2 * (4 : ℝ) ^ 4 * δ₀ * δ_odd) (by positivity) hB1
      refine le_trans hdiv1 ?_
      rw [hnum_eq]
      have hNsq : (N : ℝ) ^ 2 ≤ ((N : ℝ) + 2) ^ 2 := pow_le_pow_left₀ hN_pos.le (by linarith) 2
      have hMle : 2 * 33408 * 256 * (3 * P.C₀) * (4 * P.r_minus⁻¹) ≤ (1 / 4) * M_mw := by dsimp only [M_mw]; linarith
      have hnn1 : 0 ≤ 2 * 33408 * 256 * (3 * P.C₀) * (4 * P.r_minus⁻¹) := by have := P.hC₀; have := P.hr_minus; positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul hMle hNsq (sq_nonneg _) (by positivity)) (by positivity)
    refine le_trans hdiv_le ?_
    have hexp_comb : M_mw * ((N : ℝ) + 2) ^ 2 * Real.exp (-(3 * P.c₀ / 16) * (L : ℝ) + C_odd_tot * Real.sqrt (L : ℝ)) ≤
        Real.exp (-c_add * (L : ℝ)) := by
      calc M_mw * ((N : ℝ) + 2) ^ 2 * Real.exp (-(3 * P.c₀ / 16) * (L : ℝ) + C_odd_tot * Real.sqrt (L : ℝ))
          ≤ Real.exp ((P.c₀ / 16) * (L : ℝ) - C_odd_tot ^ 2 / (4 * (P.c₀ / 16))) *
              Real.exp (-(3 * P.c₀ / 16) * (L : ℝ) + C_odd_tot * Real.sqrt (L : ℝ)) :=
            mul_le_mul_of_nonneg_right hMN2 (Real.exp_pos _).le
        _ = Real.exp (-(2 * P.c₀ / 16) * (L : ℝ) + (C_odd_tot * Real.sqrt (L : ℝ) - C_odd_tot ^ 2 / (4 * (P.c₀ / 16)))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(P.c₀ / 16) * (L : ℝ)) := Real.exp_le_exp.mpr (by linarith only [ham])
        _ ≤ Real.exp (-c_add * (L : ℝ)) := by
            have hca : c_add ≤ P.c₀ / 16 := min_le_left _ _
            exact Real.exp_le_exp.mpr (by nlinarith only [hca, hL_pos])
    calc (1 / 4) * M_mw * ((N : ℝ) + 2) ^ 2 * (ρ ^ L * Real.exp (-(3 * P.c₀ / 16) * (L : ℝ) + C_odd_tot * Real.sqrt (L : ℝ)))
        = (1 / 4) * (ρ ^ L * (M_mw * ((N : ℝ) + 2) ^ 2 * Real.exp (-(3 * P.c₀ / 16) * (L : ℝ) + C_odd_tot * Real.sqrt (L : ℝ)))) := by ring
      _ ≤ (1 / 4) * (ρ ^ L * Real.exp (-c_add * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_comb (pow_nonneg hρ_pos.le _)) (by norm_num)
  have herr_pair_le :
      (∑ e ∈ (Finset.univ : Finset (Fin mE)).filter (fun e => x e = true),
        (Real.exp (-c_pair * (L : ℝ)) * |J_edge e| +
          Real.exp (-(4 * |Real.log P.r_minus| + 100) * (L : ℝ)))) ≤
        (1 / 4) * (ρ ^ L * Real.exp (-c_add * (L : ℝ))) := by
    have hL_p : C_L_pair * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right
        (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (le_max_right _ _)))
        (by linarith only [hlogN_nn])) hL_C
    have hlog16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    have hsq_nn : 0 ≤ H_pair.C_sw ^ 2 / (4 * (c_pair / 4)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hL_p (by positivity : 0 ≤ c_pair / 4)
    dsimp only [C_L_pair] at hmul
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : c_pair / 4 ≠ 0)] at hmul
    have ham := sqrt_mul_le_linear (C := H_pair.C_sw) (c := c_pair / 4) (L := (L : ℝ)) (by positivity) hL_pos.le
    have h16N : 16 * ((N : ℝ) + 2) ≤ Real.exp ((c_pair / 4) * (L : ℝ) - H_pair.C_sw ^ 2 / (4 * (c_pair / 4))) := by
      have he := Real.exp_le_exp.mpr (by nlinarith only [hmul, hlog16, hsq_nn, hlogN_nn] :
        Real.log 16 + Real.log ((N : ℝ) + 2) ≤ (c_pair / 4) * (L : ℝ) - H_pair.C_sw ^ 2 / (4 * (c_pair / 4)))
      rwa [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by positivity)] at he
    have hterm1 : 16 * (N : ℝ) * Real.exp (-c_pair * (L : ℝ) + H_pair.C_sw * Real.sqrt (L : ℝ)) ≤
        Real.exp (-c_add * (L : ℝ)) := by
      calc 16 * (N : ℝ) * Real.exp (-c_pair * (L : ℝ) + H_pair.C_sw * Real.sqrt (L : ℝ))
          ≤ 16 * ((N : ℝ) + 2) * Real.exp (-c_pair * (L : ℝ) + H_pair.C_sw * Real.sqrt (L : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ ≤ Real.exp ((c_pair / 4) * (L : ℝ) - H_pair.C_sw ^ 2 / (4 * (c_pair / 4))) *
              Real.exp (-c_pair * (L : ℝ) + H_pair.C_sw * Real.sqrt (L : ℝ)) :=
            mul_le_mul_of_nonneg_right h16N (Real.exp_pos _).le
        _ = Real.exp (-(3 * c_pair / 4) * (L : ℝ) + (H_pair.C_sw * Real.sqrt (L : ℝ) - H_pair.C_sw ^ 2 / (4 * (c_pair / 4)))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(c_pair / 2) * (L : ℝ)) := Real.exp_le_exp.mpr (by linarith only [ham])
        _ ≤ Real.exp (-c_add * (L : ℝ)) := by
            have hca : c_add ≤ c_pair / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
            exact Real.exp_le_exp.mpr (by nlinarith only [hca, hL_pos])
    have hterm2 : 16 * (N : ℝ) * Real.exp (-(4 * |Real.log P.r_minus| + 100) * (L : ℝ)) ≤
        ρ ^ L * Real.exp (-c_add * (L : ℝ)) := by
      have hN16_le : 16 * (N : ℝ) ≤ Real.exp (90 * (L : ℝ)) := by
        have h1 : Real.log 16 + Real.log ((N : ℝ) + 2) ≤ 90 * (L : ℝ) := by
          have hCL1 : (1 : ℝ) ≤ C_L_mw := by
            have h1' : (1 : ℝ) ≤ P.C_Lg := by
              have hnn : (0 : ℝ) ≤ (P.S.a_star0 : ℝ) := Nat.cast_nonneg _
              linarith only [hnn, P.hCLg_ge]
            exact le_trans h1' (le_trans (le_max_left _ _) hCL_ge)
          have hL10r : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_10
          have hlog16_4 : Real.log 16 ≤ 4 := by
            have := Real.exp_le_exp.mpr (le_refl (4 : ℝ))
            have h16e4 : (16 : ℝ) ≤ Real.exp 4 := by
              have h2 := Real.add_one_le_exp (1 : ℝ)
              calc (16 : ℝ) = 2 ^ 4 := by norm_num
                _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith only [h2]) 4
                _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
            exact (Real.log_le_iff_le_exp (by norm_num)).mpr h16e4
          nlinarith only [hL_C, hCL1, hL10r, hlog16_4, hlogN_nn]
        have he := Real.exp_le_exp.mpr h1
        rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by positivity)] at he
        linarith only [he]
      have hsplit : Real.exp (-(4 * |Real.log P.r_minus| + 100) * (L : ℝ)) ≤
          Real.exp (-|Real.log P.r_minus| * (L : ℝ)) * (Real.exp (-90 * (L : ℝ)) * Real.exp (-10 * (L : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith only [abs_nonneg (Real.log P.r_minus), hL_pos])
      have h10_add : Real.exp (-10 * (L : ℝ)) ≤ Real.exp (-c_add * (L : ℝ)) :=
        Real.exp_le_exp.mpr (by
          have hca : c_add ≤ 10 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
          nlinarith only [hca, hL_pos])
      calc 16 * (N : ℝ) * Real.exp (-(4 * |Real.log P.r_minus| + 100) * (L : ℝ))
          ≤ Real.exp (90 * (L : ℝ)) *
              (Real.exp (-|Real.log P.r_minus| * (L : ℝ)) * (Real.exp (-90 * (L : ℝ)) * Real.exp (-10 * (L : ℝ)))) :=
            mul_le_mul hN16_le hsplit (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (-|Real.log P.r_minus| * (L : ℝ)) * Real.exp (-10 * (L : ℝ)) := by
            have hinv : Real.exp (90 * (L : ℝ)) * Real.exp (-90 * (L : ℝ)) = 1 := by
              rw [← Real.exp_add]; simp
            calc _ = (Real.exp (90 * (L : ℝ)) * Real.exp (-90 * (L : ℝ))) *
                  (Real.exp (-|Real.log P.r_minus| * (L : ℝ)) * Real.exp (-10 * (L : ℝ))) := by ring
              _ = _ := by rw [hinv, one_mul]
        _ ≤ ρ ^ L * Real.exp (-c_add * (L : ℝ)) :=
            mul_le_mul hrminus_pow_le_ρ h10_add (Real.exp_pos _).le (pow_nonneg hρ_pos.le _)
    have hcard_le : (((Finset.univ : Finset (Fin mE)).filter (fun e => x e = true)).card : ℝ) ≤ 2 * (N : ℝ) := by
      have h1 : (((Finset.univ : Finset (Fin mE)).filter (fun e => x e = true)).card : ℝ) ≤ (mE : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_univ _) (by simp)
      exact le_trans h1 hmE_le
    calc ∑ e ∈ (Finset.univ : Finset (Fin mE)).filter (fun e => x e = true),
            (Real.exp (-c_pair * (L : ℝ)) * |J_edge e| + Real.exp (-(4 * |Real.log P.r_minus| + 100) * (L : ℝ)))
        ≤ ∑ _e ∈ (Finset.univ : Finset (Fin mE)).filter (fun e => x e = true),
            (ρ ^ L * Real.exp (-c_pair * (L : ℝ) + H_pair.C_sw * Real.sqrt (L : ℝ)) +
              Real.exp (-(4 * |Real.log P.r_minus| + 100) * (L : ℝ))) := by
          refine Finset.sum_le_sum fun e _ => add_le_add ?_ le_rfl
          calc Real.exp (-c_pair * (L : ℝ)) * |J_edge e|
              ≤ Real.exp (-c_pair * (L : ℝ)) * (ρ ^ L * Real.exp (H_pair.C_sw * Real.sqrt (L : ℝ))) :=
                mul_le_mul_of_nonneg_left (hJ_ub e) (Real.exp_pos _).le
            _ = ρ ^ L * Real.exp (-c_pair * (L : ℝ) + H_pair.C_sw * Real.sqrt (L : ℝ)) := by
                rw [Real.exp_add]; ring
      _ = (((Finset.univ : Finset (Fin mE)).filter (fun e => x e = true)).card : ℝ) *
            (ρ ^ L * Real.exp (-c_pair * (L : ℝ) + H_pair.C_sw * Real.sqrt (L : ℝ)) +
              Real.exp (-(4 * |Real.log P.r_minus| + 100) * (L : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (N : ℝ)) *
            (ρ ^ L * Real.exp (-c_pair * (L : ℝ) + H_pair.C_sw * Real.sqrt (L : ℝ)) +
              Real.exp (-(4 * |Real.log P.r_minus| + 100) * (L : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (1 / 8) * (ρ ^ L * (16 * (N : ℝ) * Real.exp (-c_pair * (L : ℝ) + H_pair.C_sw * Real.sqrt (L : ℝ)))) +
          (1 / 8) * (16 * (N : ℝ) * Real.exp (-(4 * |Real.log P.r_minus| + 100) * (L : ℝ))) := by ring
      _ ≤ (1 / 8) * (ρ ^ L * Real.exp (-c_add * (L : ℝ))) +
          (1 / 8) * (ρ ^ L * Real.exp (-c_add * (L : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterm1 (pow_nonneg hρ_pos.le _)) (by norm_num))
            (mul_le_mul_of_nonneg_left hterm2 (by norm_num))
      _ = (1 / 4) * (ρ ^ L * Real.exp (-c_add * (L : ℝ))) := by ring
  have hK_H_half : opNormBoundGen (linearizedOp hH_coord (P.B L) - H_heis)
      ((1 / 2) * (ρ ^ L * Real.exp (-c_add * (L : ℝ)))) :=
    opNormBoundGen_mono hK_heis_raw (by linarith only [herr_multi_le, herr_pair_le])
  -- Step 7: Operator norm bound on `linearizedOp hH_coord (P.B L)` & readout via `multiwire_groundEnergy_and_mean_abstract`!
  have hH_heis_norm : opNormBoundGen H_heis
      (2 * (N : ℝ) * (ρ ^ L * Real.exp (H_pair.C_sw * Real.sqrt (L : ℝ)))) := by
    have hsum_op := PauliCluster.opNormBoundGen_sum
      ((Finset.univ : Finset (Fin mE)).filter (fun e => x e = true))
      (fun e => ((J_edge e : ℝ) : ℂ) • spinDot N (src e) (dst e))
      (fun e => |J_edge e| * (3 / 4))
      (fun e _ => by
        have hsd := opNormBoundGen_smul ((J_edge e : ℝ) : ℂ)
          (opNormBound_spinDot N (i := src e) (j := dst e)
            (fun heq => (hvalid _ (List.getElem_mem e.isLt)).2.2.1 (congrArg Fin.val heq)))
        rwa [Complex.norm_real, Real.norm_eq_abs] at hsd)
    refine opNormBoundGen_mono hsum_op ?_
    have hcard_le : (((Finset.univ : Finset (Fin mE)).filter (fun e => x e = true)).card : ℝ) ≤ 2 * (N : ℝ) := by
      have h1 : (((Finset.univ : Finset (Fin mE)).filter (fun e => x e = true)).card : ℝ) ≤ (mE : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_univ _) (by simp)
      exact le_trans h1 hmE_le
    calc ∑ e ∈ (Finset.univ : Finset (Fin mE)).filter (fun e => x e = true), |J_edge e| * (3 / 4)
        ≤ ∑ _e ∈ (Finset.univ : Finset (Fin mE)).filter (fun e => x e = true),
            (ρ ^ L * Real.exp (H_pair.C_sw * Real.sqrt (L : ℝ))) :=
          Finset.sum_le_sum fun e _ => by nlinarith only [hJ_ub e, abs_nonneg (J_edge e)]
      _ = (((Finset.univ : Finset (Fin mE)).filter (fun e => x e = true)).card : ℝ) *
            (ρ ^ L * Real.exp (H_pair.C_sw * Real.sqrt (L : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (N : ℝ) * (ρ ^ L * Real.exp (H_pair.C_sw * Real.sqrt (L : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
  set M_K := 3 * (N : ℝ) * (ρ ^ L * Real.exp (H_pair.C_sw * Real.sqrt (L : ℝ)))
  have hK_M : opNormBoundGen (linearizedOp hH_coord (P.B L)) M_K := by
    have hrew : linearizedOp hH_coord (P.B L) = (linearizedOp hH_coord (P.B L) - H_heis) + H_heis := by abel
    rw [hrew]
    refine opNormBoundGen_mono (opNormBoundGen_add hK_H_half hH_heis_norm) ?_
    have h1 : Real.exp (-c_add * (L : ℝ)) ≤ Real.exp (H_pair.C_sw * Real.sqrt (L : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hc_add, hL_pos, H_pair.hC_sw, Real.sqrt_nonneg (L : ℝ)])
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    dsimp only [M_K]
    have h2 : (1 / 2) * (ρ ^ L * Real.exp (-c_add * (L : ℝ))) ≤
        1 * (N : ℝ) * (ρ ^ L * Real.exp (H_pair.C_sw * Real.sqrt (L : ℝ))) := by
      have h3 : ρ ^ L * Real.exp (-c_add * (L : ℝ)) ≤ ρ ^ L * Real.exp (H_pair.C_sw * Real.sqrt (L : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hρ_pos.le _)
      have hpos_r : 0 ≤ ρ ^ L * Real.exp (H_pair.C_sw * Real.sqrt (L : ℝ)) := by positivity
      nlinarith only [h3, hN1, hpos_r]
    linarith only [h2]
  have hH_heis_tr : H_heis.trace = 0 := by
    dsimp only [H_heis]; rw [Matrix.trace_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [Matrix.trace_smul, spinDot_trace_zero (fun heq => (hvalid _ (List.getElem_mem e.isLt)).2.2.1 (congrArg Fin.val heq)),
      smul_zero]
  have hginv_pos : (0 : ℝ) < (1 : ℝ) / (P.g_inv : ℝ) := by
    have : (0 : ℝ) < (P.g_inv : ℝ) := by exact_mod_cast P.hg_inv
    positivity
  have hW_lt_ginv : W_gap < ((1 : ℝ) / (P.g_inv : ℝ)) / 2 := by
    have : (1 : ℝ) / (8 * (P.g_inv : ℝ)) < ((1 : ℝ) / (P.g_inv : ℝ)) / 2 := by
      have h1 : (1 : ℝ) / (8 * (P.g_inv : ℝ)) = ((1 : ℝ) / (P.g_inv : ℝ)) / 8 := by ring
      rw [h1]; linarith only [hginv_pos]
    linarith only [hW_ginv, this]
  obtain ⟨hY_H_raw, hE_add_raw, hmean_raw⟩ :=
    multiwire_groundEnergy_and_mean_abstract hH_segs hH_coord V hV1 hV2 rfl hH_heis hH_heis_tr
      hB_pos hε_nn hε_52 hginv_pos P.hginv_le hW_nn hW_lt_ginv hω hA_P_c hptr_c hr_c hK_M hK_H_half
      hη_hi_c hgap_card_segs hgap_dich_segs
  -- Show `26 * ε * (2 * M_K + 4 * η_hi / B) + 2 * η_hi / B ≤ (1 / 2) * ρ^L * exp(-c_add * L)`!
  have hread_err_le :
      26 * ε * (2 * M_K + 4 * η_hi / P.B L) + 2 * η_hi / P.B L ≤
        (1 / 2) * (ρ ^ L * Real.exp (-c_add * (L : ℝ))) := by
    have hη_div : η_hi / P.B L ≤ (1 / 16) * (ρ ^ L * Real.exp (-c_add * (L : ℝ))) := by
      have hdiv16 : 2 / P.B L ≤ 1 / 16 := by
        rw [div_le_div_iff₀ hB_pos (by norm_num)]; linarith only [hB_ge80]
      have hexp_hi : Real.exp (-P.B L * P.g_net / 4) ≤ Real.exp (-(4 * |Real.log P.r_minus| + 100) * (L : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : P.B L * P.g_net / 4 = (2 * (P.C_pow : ℝ) * P.g_net) * (L : ℝ) := by
          unfold Sec6Params.B Sec6Params.C_B; ring
        nlinarith only [h1, P.hC_pow_gap, hL_pos]
      have hexp_ρ : Real.exp (-(4 * |Real.log P.r_minus| + 100) * (L : ℝ)) ≤
          ρ ^ L * Real.exp (-c_add * (L : ℝ)) := by
        have hsplit : Real.exp (-(4 * |Real.log P.r_minus| + 100) * (L : ℝ)) ≤
            Real.exp (-|Real.log P.r_minus| * (L : ℝ)) * Real.exp (-10 * (L : ℝ)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith only [abs_nonneg (Real.log P.r_minus), hL_pos])
        have hca : c_add ≤ 10 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
        exact le_trans hsplit (mul_le_mul hrminus_pow_le_ρ
          (Real.exp_le_exp.mpr (by nlinarith only [hca, hL_pos])) (Real.exp_pos _).le (pow_nonneg hρ_pos.le _))
      dsimp only [η_hi]; rw [mul_div_right_comm]
      exact mul_le_mul hdiv16 (le_trans hexp_hi hexp_ρ) (Real.exp_pos _).le (by norm_num)
    have hL_rd : C_L_read * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _)))
        (by linarith only [hlogN_nn])) hL_C
    have hlog200 : 0 ≤ Real.log 200000 := Real.log_nonneg (by norm_num)
    have hsq_nn : 0 ≤ H_pair.C_sw ^ 2 / (4 * (c_net / 4)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hL_rd (by positivity : 0 ≤ c_net / 4)
    dsimp only [C_L_read] at hmul
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : c_net / 4 ≠ 0)] at hmul
    have ham := sqrt_mul_le_linear (C := H_pair.C_sw) (c := c_net / 4) (L := (L : ℝ)) (by positivity) hL_pos.le
    have h200N : 200000 * ((N : ℝ) + 2) ≤
        Real.exp ((c_net / 4) * (L : ℝ) - H_pair.C_sw ^ 2 / (4 * (c_net / 4))) := by
      have he := Real.exp_le_exp.mpr (by nlinarith only [hmul, hlog200, hsq_nn, hlogN_nn] :
        Real.log 200000 + Real.log ((N : ℝ) + 2) ≤ (c_net / 4) * (L : ℝ) - H_pair.C_sw ^ 2 / (4 * (c_net / 4)))
      rwa [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by positivity)] at he
    have h1 : 26 * ε * (2 * M_K) ≤ (1 / 4) * (ρ ^ L * Real.exp (-c_add * (L : ℝ))) := by
      have hcoef : 26 * ε * (2 * M_K) =
          (1 / 4) * (ρ ^ L * (74880 * (N : ℝ) * Real.exp (-c_net * (L : ℝ) + H_pair.C_sw * Real.sqrt (L : ℝ)))) := by
        dsimp only [ε, ε₀, M_K]; rw [Real.exp_add]; ring
      rw [hcoef]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ_pos.le _)) (by norm_num)
      calc 74880 * (N : ℝ) * Real.exp (-c_net * (L : ℝ) + H_pair.C_sw * Real.sqrt (L : ℝ))
          ≤ 200000 * ((N : ℝ) + 2) * Real.exp (-c_net * (L : ℝ) + H_pair.C_sw * Real.sqrt (L : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hN_pos]) (Real.exp_pos _).le
        _ ≤ Real.exp ((c_net / 4) * (L : ℝ) - H_pair.C_sw ^ 2 / (4 * (c_net / 4))) *
              Real.exp (-c_net * (L : ℝ) + H_pair.C_sw * Real.sqrt (L : ℝ)) :=
            mul_le_mul_of_nonneg_right h200N (Real.exp_pos _).le
        _ = Real.exp (-(3 * c_net / 4) * (L : ℝ) + (H_pair.C_sw * Real.sqrt (L : ℝ) - H_pair.C_sw ^ 2 / (4 * (c_net / 4)))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(c_net / 2) * (L : ℝ)) := Real.exp_le_exp.mpr (by linarith only [ham])
        _ ≤ Real.exp (-c_add * (L : ℝ)) := by
            have hca : c_add ≤ c_net / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
            exact Real.exp_le_exp.mpr (by nlinarith only [hca, hL_pos])
    have h2 : 26 * ε * (4 * η_hi / P.B L) + 2 * η_hi / P.B L ≤ (1 / 4) * (ρ ^ L * Real.exp (-c_add * (L : ℝ))) := by
      have hrew : 26 * ε * (4 * η_hi / P.B L) + 2 * η_hi / P.B L = (104 * ε + 2) * (η_hi / P.B L) := by ring
      rw [hrew]
      have h104 : 104 * ε + 2 ≤ 4 := by linarith only [hε_52]
      have hη_nn : 0 ≤ η_hi / P.B L := by dsimp only [η_hi]; positivity
      nlinarith only [h104, hη_div, hη_nn]
    linarith only [h1, h2, show 26 * ε * (2 * M_K + 4 * η_hi / P.B L) + 2 * η_hi / P.B L =
      26 * ε * (2 * M_K) + (26 * ε * (4 * η_hi / P.B L) + 2 * η_hi / P.B L) by ring]
  have herr_tot_le :
      (26 * ε * (2 * M_K + 4 * η_hi / P.B L) + 2 * η_hi / P.B L) +
        (1 / 2) * (ρ ^ L * Real.exp (-c_add * (L : ℝ))) ≤
      ρ ^ L * Real.exp (-c_add * (L : ℝ)) := by linarith only [hread_err_le]
  refine ⟨⟨V, hV1, hV2, hH_coord, ε, ω, hε_nn, hε_52, hω, hA_P_c,
      opNormBoundGen_mono hK_H_half (by
        have hnn : 0 ≤ ρ ^ L * Real.exp (-c_add * (L : ℝ)) := by positivity
        linarith only [hnn]),
      opNormBoundGen_mono hY_H_raw herr_tot_le⟩,
    le_trans hE_add_raw herr_tot_le,
    le_trans hmean_raw (by linarith only [herr_tot_le])⟩

end
end QMC.DiamondWires.Section6MultiWire
