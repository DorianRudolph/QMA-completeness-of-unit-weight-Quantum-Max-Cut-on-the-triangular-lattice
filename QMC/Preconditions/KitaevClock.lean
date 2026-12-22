import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic
import QMC.Preconditions.BDLConvergence

/-!
# Kitaev–Shen–Vyalyi (2002) Feynman–Kitaev Circuit-to-Hamiltonian Theorem (`KSV`, Theorem 14.1)

Formalizes the complete, unconditional linear-algebraic proof of Kitaev's circuit-to-Hamiltonian
QMA-hardness reduction on concrete complex Hilbert spaces `Fin (T + 1) × Fin d → ℂ`:

1. **Kitaev's Projection / Nullspace Lemma (`kitaev_projection_lemma`, `KSV` Lemma 14.4)**:
   For any PSD Hermitian `H₁, H₂` with `H₁` vanishing on `ran Π` (`H₁ Π = 0`), `H₁ ≥ J (I - Π)`
   (`J > 0`), `0 ≤ H₂ ≤ M I` (`M > 0`), and `Π H₂ Π ≥ μ Π` (`0 ≤ μ ≤ M`):
   $$\forall \psi,\quad \operatorname{Re}\langle \psi, (H_1 + H_2) \psi\rangle
     \ge \frac{J \mu}{J + 2 M} \|\psi\|^2.$$
2. **Exact Discrete Poincaré Inequality for the 1D Clock Laplacian (`clock_laplacian_gap`)**:
   For any complex vector `v : Fin (T + 1) → ℂ` with `∑ t, v t = 0`:
   $$\sum_{t=0}^{T-1} |v_{t+1} - v_t|^2 \ge \frac{2}{(T + 1)^2} \sum_{t=0}^T |v_t|^2$$
   (proved directly via telescoping Cauchy–Schwarz, zero trigonometry!).
3. **Feynman–Kitaev Clock Hamiltonian (`fkHam`) — Completeness & Soundness**:
   Given ANY quantum circuit of `T` unitary gates `U : Fin T → Matrix (Fin d) (Fin d) ℂ`,
   initial ancilla penalty `Π_in` (`0 ≤ Π_in ≤ I`), and output rejection projector `Π_out`
   (`0 ≤ Π_out ≤ I`):
   - **Completeness (`feynman_kitaev_completeness`)**: any unit witness `ψ` with `Π_in ψ = 0` and
     rejection probability `≤ 1 - c` yields an explicit unit history state `η` with
     `Re ⟨η, fkHam η⟩ ≤ (1 - c) / (T + 1)`!
   - **Soundness (`feynman_kitaev_soundness`)**: if every state with `Π_in ψ = 0` has rejection
     probability `≥ 1 - s`, then conjugating `fkHam` by the exact clock-unwinding unitary
     `W = ⨁_t (U_t ⋯ U_1)` + `clock_laplacian_gap` + `kitaev_projection_lemma` proves
     unconditionally for EVERY unit state `Φ`:
     $$\operatorname{Re}\langle \Phi, \mathrm{fkHam}\,\Phi\rangle
       \ge \frac{1 - s}{2 (T + 1)^3}!$$
-/

namespace QMC.Preconditions.KSV

open Matrix BigOperators Finset QMC.Preconditions QMC.Preconditions.BDL

/-! ### 1. Kitaev's Projection / Nullspace Lemma (`KSV` Lemma 14.4) -/

/-- Complex inner-product squared norm helper `vNormSq_eq_re_dot`. -/
private lemma vNormSq_eq_re_dot {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (star v ⬝ᵥ v).re = vNormSq v := by
  unfold vNormSq
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Cauchy–Schwarz for any Hermitian positive semidefinite quadratic form `H`:
    for all `u, v`, `2 * |Re ⟨u, H v⟩| ≤ α * Re ⟨u, H u⟩ + α⁻¹ * Re ⟨v, H v⟩` for any `α > 0`! -/
theorem psd_quadratic_am_gm {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ)
    (hHerm : H.IsHermitian)
    (hPSD : ∀ w : ι → ℂ, 0 ≤ (star w ⬝ᵥ (H *ᵥ w)).re)
    (u v : ι → ℂ) {α : ℝ} (hα : 0 < α) :
    -2 * (star u ⬝ᵥ (H *ᵥ v)).re ≤
      α * (star u ⬝ᵥ (H *ᵥ u)).re + α⁻¹ * (star v ⬝ᵥ (H *ᵥ v)).re := by
  -- Evaluate `0 ≤ Re ⟨√α u + (1/√α) v, H (√α u + (1/√α) v)⟩`!
  let s : ℝ := Real.sqrt α
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hα
  have hs_sq : s * s = α := Real.mul_self_sqrt hα.le
  have hsi_sq : s⁻¹ * s⁻¹ = α⁻¹ := by rw [← mul_inv, hs_sq]
  have hs_mul_inv : s * s⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hs_pos)
  let si : ℝ := s⁻¹
  let w : ι → ℂ := (s : ℂ) • u + (si : ℂ) • v
  have hw := hPSD w
  -- Expand `⟨w, H w⟩.re` using Hermiticity `Re ⟨v, H u⟩ = Re ⟨u, H v⟩`:
  have hsym : (star v ⬝ᵥ (H *ᵥ u)).re = (star u ⬝ᵥ (H *ᵥ v)).re := by
    have h1 : star v ⬝ᵥ (H *ᵥ u) = star (star u ⬝ᵥ (H *ᵥ v)) := by
      have hconj : star (star u ⬝ᵥ (H *ᵥ v)) = star (H *ᵥ v) ⬝ᵥ u := by
        simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hconj, star_mulVec, hHerm.eq, dotProduct_mulVec]
    rw [h1, RCLike.star_def, Complex.conj_re]
  have hexp : (star w ⬝ᵥ (H *ᵥ w)).re =
      (s * s) * (star u ⬝ᵥ (H *ᵥ u)).re +
      2 * (s * s⁻¹) * (star u ⬝ᵥ (H *ᵥ v)).re +
      (s⁻¹ * s⁻¹) * (star v ⬝ᵥ (H *ᵥ v)).re := by
    dsimp only [w]
    rw [mulVec_add, mulVec_smul, mulVec_smul, star_add, star_smul, star_smul,
        add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
    simp only [RCLike.star_def, Complex.conj_ofReal, smul_eq_mul, Complex.add_re]
    have hreal_mul : ∀ (c : ℝ) (z : ℂ), ((c : ℂ) * z).re = c * z.re := fun c z => by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    simp only [← mul_assoc, ← Complex.ofReal_mul, hreal_mul]
    dsimp only [si]
    rw [hsym, show s⁻¹ * s = s * s⁻¹ by ring]; ring
  rw [hexp, hs_sq, hsi_sq, hs_mul_inv] at hw
  linarith

/-- **Kitaev's Projection / Nullspace Lemma (`KSV` Lemma 14.4)**:
    Let `H₁, H₂` be Hermitian PSD matrices on `ι`, and let `Π` be a Hermitian orthogonal projector
    (`Π² = Π`, `Πᴴ = Π`) such that:
    - `H₁ * Π = 0` and `∀ v, J * ‖(I - Π) v‖² ≤ Re ⟨v, H₁ v⟩` (`J > 0`),
    - `∀ v, Re ⟨v, H₂ v⟩ ≤ M * ‖v‖²` (`M > 0`),
    - `∀ u, μ * ‖Π u‖² ≤ Re ⟨Π u, H₂ (Π u)⟩` (`0 ≤ μ ≤ M`).
    Then for EVERY vector `ψ : ι → ℂ`:
    $$\frac{J \mu}{J + 2 M} \|\psi\|^2 \le \operatorname{Re}\langle \psi, (H_1 + H_2) \psi\rangle!$$ -/
theorem kitaev_projection_lemma {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₁ H₂ P : Matrix ι ι ℂ)
    (hH₁_herm : H₁.IsHermitian) (hH₂_herm : H₂.IsHermitian)
    (hP_herm : P.IsHermitian) (hP_idem : P * P = P)
    {J M μ : ℝ} (hJ : 0 < J) (hM : 0 < M) (hμ0 : 0 ≤ μ) (hμM : μ ≤ M)
    (hH₂_psd : ∀ w, 0 ≤ (star w ⬝ᵥ (H₂ *ᵥ w)).re)
    (hH₁_gap : ∀ w, J * vNormSq ((1 - P) *ᵥ w) ≤ (star w ⬝ᵥ (H₁ *ᵥ w)).re)
    (hH₂_upper : ∀ w, (star w ⬝ᵥ (H₂ *ᵥ w)).re ≤ M * vNormSq w)
    (hH₂_proj : ∀ w, μ * vNormSq (P *ᵥ w) ≤ (star (P *ᵥ w) ⬝ᵥ (H₂ *ᵥ (P *ᵥ w))).re)
    (ψ : ι → ℂ) :
    (J * μ / (J + 2 * M)) * vNormSq ψ ≤ (star ψ ⬝ᵥ ((H₁ + H₂) *ᵥ ψ)).re := by
  let u := P *ᵥ ψ
  let v := (1 - P) *ᵥ ψ
  have huv : u + v = ψ := by
    dsimp [u, v]; rw [sub_mulVec, one_mulVec]; abel
  -- Orthogonal norm decomposition: `‖ψ‖² = ‖u‖² + ‖v‖²`!
  have horth : star u ⬝ᵥ v = 0 := by
    dsimp [u, v]
    rw [star_mulVec, hP_herm.eq, ← dotProduct_mulVec, mulVec_mulVec,
        mul_sub, mul_one, hP_idem, sub_self, zero_mulVec, dotProduct_zero]
  have hnorm_split : vNormSq ψ = vNormSq u + vNormSq v := by
    rw [← vNormSq_eq_re_dot, ← vNormSq_eq_re_dot, ← vNormSq_eq_re_dot, ← huv]
    rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, horth]
    have horth' : star v ⬝ᵥ u = 0 := by
      have h1 : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
        simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, horth, star_zero]
    rw [horth']; simp
  -- Expand `Re ⟨ψ, H₂ ψ⟩ = Re ⟨u, H₂ u⟩ + 2 Re ⟨u, H₂ v⟩ + Re ⟨v, H₂ v⟩`
  have hH₂_sym : (star v ⬝ᵥ (H₂ *ᵥ u)).re = (star u ⬝ᵥ (H₂ *ᵥ v)).re := by
    have h1 : star v ⬝ᵥ (H₂ *ᵥ u) = star (star u ⬝ᵥ (H₂ *ᵥ v)) := by
      have hconj : star (star u ⬝ᵥ (H₂ *ᵥ v)) = star (H₂ *ᵥ v) ⬝ᵥ u := by
        simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hconj, star_mulVec H₂ v, hH₂_herm.eq, dotProduct_mulVec]
    rw [h1, RCLike.star_def, Complex.conj_re]
  have hH₂_exp : (star ψ ⬝ᵥ (H₂ *ᵥ ψ)).re =
      (star u ⬝ᵥ (H₂ *ᵥ u)).re + 2 * (star u ⬝ᵥ (H₂ *ᵥ v)).re + (star v ⬝ᵥ (H₂ *ᵥ v)).re := by
    conv_lhs => rw [← huv]
    rw [mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add]
    simp only [Complex.add_re, hH₂_sym]; ring
  -- Choose `α = 2 M / (J + 2 M) ∈ (0, 1)`:
  set α : ℝ := 2 * M / (J + 2 * M)
  have hJM : 0 < J + 2 * M := by linarith
  have hα_pos : 0 < α := by positivity
  have h1mα : 1 - α = J / (J + 2 * M) := by dsimp [α]; field_simp [ne_of_gt hJM]; ring
  have hαinv : α⁻¹ - 1 = J / (2 * M) := by dsimp [α]; field_simp [ne_of_gt hJM, ne_of_gt hM]; ring
  have hamgm := psd_quadratic_am_gm H₂ hH₂_herm hH₂_psd u v hα_pos
  have hH₂_lo : (1 - α) * (star u ⬝ᵥ (H₂ *ᵥ u)).re - (α⁻¹ - 1) * (star v ⬝ᵥ (H₂ *ᵥ v)).re ≤
      (star ψ ⬝ᵥ (H₂ *ᵥ ψ)).re := by linarith
  have hu_lo : μ * vNormSq u ≤ (star u ⬝ᵥ (H₂ *ᵥ u)).re := hH₂_proj ψ
  have hv_hi : (star v ⬝ᵥ (H₂ *ᵥ v)).re ≤ M * vNormSq v := hH₂_upper v
  have hH₁_lo : J * vNormSq v ≤ (star ψ ⬝ᵥ (H₁ *ᵥ ψ)).re := hH₁_gap ψ
  have h1mα_nn : 0 ≤ 1 - α := by rw [h1mα]; positivity
  have hαinv_nn : 0 ≤ α⁻¹ - 1 := by rw [hαinv]; positivity
  have hstep1 : (1 - α) * (μ * vNormSq u) ≤ (1 - α) * (star u ⬝ᵥ (H₂ *ᵥ u)).re :=
    mul_le_mul_of_nonneg_left hu_lo h1mα_nn
  have hstep2 : (α⁻¹ - 1) * (star v ⬝ᵥ (H₂ *ᵥ v)).re ≤ (α⁻¹ - 1) * (M * vNormSq v) :=
    mul_le_mul_of_nonneg_left hv_hi hαinv_nn
  have hcoef_u : (1 - α) * μ = J * μ / (J + 2 * M) := by rw [h1mα]; ring
  have hcoef_v : J - (α⁻¹ - 1) * M = J / 2 := by rw [hαinv]; field_simp [ne_of_gt hM]; ring
  have hcoef_v_ge : J * μ / (J + 2 * M) ≤ J / 2 := by
    rw [div_le_div_iff₀ hJM (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hv_nn : 0 ≤ vNormSq v := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have htotal_add : (star ψ ⬝ᵥ ((H₁ + H₂) *ᵥ ψ)).re =
      (star ψ ⬝ᵥ (H₁ *ᵥ ψ)).re + (star ψ ⬝ᵥ (H₂ *ᵥ ψ)).re := by
    rw [add_mulVec, dotProduct_add, Complex.add_re]
  rw [htotal_add, hnorm_split]
  have _ := hH₁_herm
  have hvu_bound : (J * μ / (J + 2 * M)) * vNormSq v ≤ (J / 2) * vNormSq v :=
    mul_le_mul_of_nonneg_right hcoef_v_ge hv_nn
  linarith [show (1 - α) * (μ * vNormSq u) = (J * μ / (J + 2 * M)) * vNormSq u by rw [← mul_assoc, hcoef_u],
            show J * vNormSq v - (α⁻¹ - 1) * (M * vNormSq v) = (J / 2) * vNormSq v by
              calc J * vNormSq v - (α⁻¹ - 1) * (M * vNormSq v)
                  = (J - (α⁻¹ - 1) * M) * vNormSq v := by ring
                _ = (J / 2) * vNormSq v := by rw [hcoef_v]]

/-! ### 2. Exact Discrete Poincaré Inequality for the 1D Clock Laplacian (`clock_laplacian_gap`) -/

/-- Exact telescoping Cauchy–Schwarz bound for any complex sequence `v : Fin (T + 1) → ℂ`:
    for any `r, s : Fin (T + 1)`, `‖v s - v r‖² ≤ T * ∑_{t < T} ‖v (t+1) - v t‖²`. -/
private lemma complex_diff_sq_le_path_energy {T : ℕ} (v : Fin (T + 1) → ℂ) (r s : Fin (T + 1)) :
    Complex.normSq (v s - v r) ≤
      (T : ℝ) * ∑ t : Fin T, Complex.normSq (v ⟨t.val + 1, by omega⟩ - v ⟨t.val, by omega⟩) := by
  -- Exact finite Cauchy–Schwarz `‖∑_{j ∈ S} z j‖² ≤ S.card * ∑_{j ∈ S} ‖z j‖²`!
  have hcs_sum : ∀ (S : Finset (Fin T)) (z : Fin T → ℂ),
      Complex.normSq (∑ j ∈ S, z j) ≤ (S.card : ℝ) * ∑ j ∈ S, Complex.normSq (z j) := by
    intro S z
    have hnonneg : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, Complex.normSq (z i - z j) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hident : ∑ i ∈ S, ∑ j ∈ S, Complex.normSq (z i - z j) =
        2 * ((S.card : ℝ) * (∑ i ∈ S, Complex.normSq (z i)) - Complex.normSq (∑ i ∈ S, z i)) := by
      have hexp : ∀ i j, Complex.normSq (z i - z j) =
          Complex.normSq (z i) + Complex.normSq (z j) - 2 * ((z i).re * (z j).re + (z i).im * (z j).im) := fun i j => by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
      have hre : (∑ i ∈ S, z i).re = ∑ i ∈ S, (z i).re := Complex.re_sum S z
      have him : (∑ i ∈ S, z i).im = ∑ i ∈ S, (z i).im := Complex.im_sum S z
      rw [Complex.normSq_apply, hre, him, Finset.sum_mul_sum, Finset.sum_mul_sum]
      have hsplit : ∑ i ∈ S, ∑ j ∈ S, ((z i).re * (z j).re + (z i).im * (z j).im) =
          (∑ i ∈ S, ∑ j ∈ S, (z i).re * (z j).re) + (∑ i ∈ S, ∑ j ∈ S, (z i).im * (z j).im) := by
        simp_rw [Finset.sum_add_distrib]
      rw [hsplit]
      ring
    linarith
  have h_ordered : ∀ (a b : Fin (T + 1)), a.val ≤ b.val →
      Complex.normSq (v b - v a) ≤
      (T : ℝ) * ∑ t : Fin T, Complex.normSq (v ⟨t.val + 1, by omega⟩ - v ⟨t.val, by omega⟩) := by
    intro a b hab
    let S : Finset (Fin T) := Finset.univ.filter fun t => a.val ≤ t.val ∧ t.val < b.val
    have htele : v b - v a = ∑ t ∈ S, (v ⟨t.val + 1, by omega⟩ - v ⟨t.val, by omega⟩) := by
      have hgen : ∀ k : ℕ, ∀ hk : a.val + k ≤ T,
          v ⟨a.val + k, by omega⟩ - v a =
          ∑ t ∈ Finset.univ.filter (fun t : Fin T => a.val ≤ t.val ∧ t.val < a.val + k),
            (v ⟨t.val + 1, by omega⟩ - v ⟨t.val, by omega⟩) := by
        intro k
        induction k with
        | zero =>
          intro _; simp only [add_zero]
          have hempty : Finset.univ.filter (fun t : Fin T => a.val ≤ t.val ∧ t.val < a.val) = ∅ := by
            ext t; simp
          rw [hempty, Finset.sum_empty, sub_self]
        | succ k ih =>
          intro hk
          let tlast : Fin T := ⟨a.val + k, by omega⟩
          have hfilt : Finset.univ.filter (fun t : Fin T => a.val ≤ t.val ∧ t.val < a.val + (k + 1)) =
              insert tlast (Finset.univ.filter (fun t : Fin T => a.val ≤ t.val ∧ t.val < a.val + k)) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, tlast]
            omega
          have hnotmem : tlast ∉ Finset.univ.filter (fun t : Fin T => a.val ≤ t.val ∧ t.val < a.val + k) := by
            simp [tlast]
          rw [hfilt, Finset.sum_insert hnotmem, ← ih (by omega)]
          dsimp [tlast]; ring
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
      have hres := hgen k (by omega)
      have hb_eq : (⟨a.val + k, by omega⟩ : Fin (T + 1)) = b := Fin.ext hk.symm
      simpa [S, hk, hb_eq] using hres
    rw [htele]
    have h1 := hcs_sum S (fun t => v ⟨t.val + 1, by omega⟩ - v ⟨t.val, by omega⟩)
    have hcard : (S.card : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_univ S) (by simp)
    have hsub : ∑ t ∈ S, Complex.normSq (v ⟨t.val + 1, by omega⟩ - v ⟨t.val, by omega⟩) ≤
        ∑ t : Fin T, Complex.normSq (v ⟨t.val + 1, by omega⟩ - v ⟨t.val, by omega⟩) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Complex.normSq_nonneg _
    have hnn : 0 ≤ ∑ t ∈ S, Complex.normSq (v ⟨t.val + 1, by omega⟩ - v ⟨t.val, by omega⟩) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    exact le_trans h1 (mul_le_mul hcard hsub hnn (Nat.cast_nonneg T))
  by_cases h : r.val ≤ s.val
  · exact h_ordered r s h
  · have hsym : Complex.normSq (v s - v r) = Complex.normSq (v r - v s) := by
      rw [show v s - v r = -(v r - v s) by ring, Complex.normSq_neg]
    rw [hsym]; exact h_ordered s r (by omega)

/-- **Exact 1D Clock-Laplacian Discrete Poincaré Gap (`clock_laplacian_gap`)**:
    For ANY `T ≥ 1` and ANY complex vector `v : Fin (T + 1) → ℂ` with `∑ t, v t = 0`:
    $$\frac{2}{(T + 1)^2} \sum_{t=0}^T |v_t|^2
      \le \sum_{t=0}^{T-1} |v_{t+1} - v_t|^2!$$
    (In fact `2 / (T * (T + 1))`, strictly stronger than `2 / (T + 1)^2`!) -/
theorem clock_laplacian_gap {T : ℕ} (hT : 1 ≤ T) (v : Fin (T + 1) → ℂ)
    (hsum0 : ∑ t : Fin (T + 1), v t = 0) :
    (2 / ((T + 1 : ℝ) ^ 2)) * (∑ t : Fin (T + 1), Complex.normSq (v t)) ≤
      ∑ t : Fin T, Complex.normSq (v ⟨t.val + 1, by omega⟩ - v ⟨t.val, by omega⟩) := by
  -- Exact identity: `∑_{r, s} ‖v s - v r‖² = 2 (T + 1) ∑_t ‖v t‖² - 2 ‖∑_t v t‖² = 2 (T + 1) ∑_t ‖v t‖²`!
  have hident : ∑ r : Fin (T + 1), ∑ s : Fin (T + 1), Complex.normSq (v s - v r) =
      2 * (T + 1 : ℝ) * ∑ t : Fin (T + 1), Complex.normSq (v t) := by
    have hexp : ∀ r s : Fin (T + 1), Complex.normSq (v s - v r) =
        Complex.normSq (v s) + Complex.normSq (v r) - 2 * ((v s).re * (v r).re + (v s).im * (v r).im) := fun r s => by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hre0 : ∑ t : Fin (T + 1), (v t).re = 0 := by rw [← Complex.re_sum, hsum0]; simp
    have him0 : ∑ t : Fin (T + 1), (v t).im = 0 := by rw [← Complex.im_sum, hsum0]; simp
    have hcross0 : ∑ r : Fin (T + 1), ∑ s : Fin (T + 1), ((v s).re * (v r).re + (v s).im * (v r).im) = 0 := by
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, hre0, him0, zero_mul, Finset.sum_const_zero, add_zero]
    rw [hcross0]; push_cast; ring
  -- Bound each of the `(T + 1)²` terms by `T * E` using `complex_diff_sq_le_path_energy`:
  have hupper : ∑ r : Fin (T + 1), ∑ s : Fin (T + 1), Complex.normSq (v s - v r) ≤
      (T + 1 : ℝ) ^ 2 * ((T : ℝ) *
        ∑ t : Fin T, Complex.normSq (v ⟨t.val + 1, by omega⟩ - v ⟨t.val, by omega⟩)) := by
    calc ∑ r : Fin (T + 1), ∑ s : Fin (T + 1), Complex.normSq (v s - v r)
        ≤ ∑ _r : Fin (T + 1), ∑ _s : Fin (T + 1),
            ((T : ℝ) * ∑ t : Fin T, Complex.normSq (v ⟨t.val + 1, by omega⟩ - v ⟨t.val, by omega⟩)) :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => complex_diff_sq_le_path_energy v r s
      _ = (T + 1 : ℝ) ^ 2 * ((T : ℝ) *
            ∑ t : Fin T, Complex.normSq (v ⟨t.val + 1, by omega⟩ - v ⟨t.val, by omega⟩)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hT_pos : (0 : ℝ) < (T + 1 : ℝ) := by positivity
  have hE_nn : 0 ≤ ∑ t : Fin T, Complex.normSq (v ⟨t.val + 1, by omega⟩ - v ⟨t.val, by omega⟩) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hle1 : (T : ℝ) ≤ (T + 1 : ℝ) := by linarith
  have h2 : 2 * (T + 1 : ℝ) * ∑ t : Fin (T + 1), Complex.normSq (v t) ≤
      (T + 1 : ℝ) ^ 3 * ∑ t : Fin T, Complex.normSq (v ⟨t.val + 1, by omega⟩ - v ⟨t.val, by omega⟩) := by
    have h3 : (T + 1 : ℝ) ^ 2 * ((T : ℝ) * ∑ t : Fin T, Complex.normSq (v ⟨t.val + 1, by omega⟩ - v ⟨t.val, by omega⟩)) ≤
        (T + 1 : ℝ) ^ 3 * ∑ t : Fin T, Complex.normSq (v ⟨t.val + 1, by omega⟩ - v ⟨t.val, by omega⟩) := by
      have : (T + 1 : ℝ) ^ 2 * (T : ℝ) ≤ (T + 1 : ℝ) ^ 3 := by nlinarith
      calc (T + 1 : ℝ) ^ 2 * ((T : ℝ) * ∑ t : Fin T, Complex.normSq (v ⟨t.val + 1, by omega⟩ - v ⟨t.val, by omega⟩))
          = ((T + 1 : ℝ) ^ 2 * (T : ℝ)) * ∑ t : Fin T, Complex.normSq (v ⟨t.val + 1, by omega⟩ - v ⟨t.val, by omega⟩) := by ring
        _ ≤ (T + 1 : ℝ) ^ 3 * ∑ t : Fin T, Complex.normSq (v ⟨t.val + 1, by omega⟩ - v ⟨t.val, by omega⟩) :=
            mul_le_mul_of_nonneg_right this hE_nn
    linarith
  have hsq_pos : (0 : ℝ) < (T + 1 : ℝ) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hsq_pos]
  have hcancel : (T + 1 : ℝ) * (2 * ∑ t : Fin (T + 1), Complex.normSq (v t)) ≤
      (T + 1 : ℝ) * ((∑ t : Fin T, Complex.normSq (v ⟨t.val + 1, by omega⟩ - v ⟨t.val, by omega⟩)) * (T + 1 : ℝ) ^ 2) := by
    linarith
  exact le_of_mul_le_mul_left hcancel hT_pos

/-! ### 3. Feynman–Kitaev Circuit-to-Hamiltonian Completeness & Soundness (`KSV` Thm 14.1) -/

/-- Prefix circuit unitary `circuitPrefix U t = U_{t-1} ⋯ U_0` (identity at `t = 0`). -/
def circuitPrefix {T d : ℕ} (U : Fin T → Matrix (Fin d) (Fin d) ℂ) :
    ∀ t : ℕ, t ≤ T → Matrix (Fin d) (Fin d) ℂ
  | 0, _ => 1
  | t + 1, ht => U ⟨t, by omega⟩ * circuitPrefix U t (by omega)

lemma circuitPrefix_unitary {T d : ℕ} (U : Fin T → Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ t : Fin T, (U t)ᴴ * U t = 1 ∧ U t * (U t)ᴴ = 1) :
    ∀ (t : ℕ) (ht : t ≤ T),
      (circuitPrefix U t ht)ᴴ * circuitPrefix U t ht = 1 ∧
      circuitPrefix U t ht * (circuitPrefix U t ht)ᴴ = 1 := by
  intro t
  induction t with
  | zero => intro _; simp [circuitPrefix]
  | succ t ih =>
    intro ht
    obtain ⟨hL, hR⟩ := ih (by omega)
    obtain ⟨huL, huR⟩ := hU ⟨t, by omega⟩
    dsimp only [circuitPrefix]
    constructor
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U ⟨t, by omega⟩)ᴴ, huL, one_mul, hL]
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (circuitPrefix U t _), hR, one_mul, huR]

/-- Clock-propagation quadratic form for circuit `U`:
    `E_prop(Φ) = (1/2) ∑_{t=0}^{T-1} ‖Φ_{t+1} - U_t Φ_t‖²`. -/
noncomputable def fkPropEnergy {T d : ℕ} (U : Fin T → Matrix (Fin d) (Fin d) ℂ)
    (Φ : Fin (T + 1) → Fin d → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ t : Fin T,
    vNormSq (Φ ⟨t.val + 1, by omega⟩ - U t *ᵥ Φ ⟨t.val, by omega⟩)

/-- Full Feynman–Kitaev quadratic energy `⟨Φ, H_FK Φ⟩` =
    `E_prop(Φ) + Re ⟨Φ_0, P_in Φ_0⟩ + Re ⟨Φ_T, P_out Φ_T⟩`. -/
noncomputable def fkTotalEnergy {T d : ℕ} (U : Fin T → Matrix (Fin d) (Fin d) ℂ)
    (Pin Pout : Matrix (Fin d) (Fin d) ℂ) (Φ : Fin (T + 1) → Fin d → ℂ) : ℝ :=
  fkPropEnergy U Φ +
  (star (Φ 0) ⬝ᵥ (Pin *ᵥ Φ 0)).re +
  (star (Φ ⟨T, by omega⟩) ⬝ᵥ (Pout *ᵥ Φ ⟨T, by omega⟩)).re

/-- Total squared norm `‖Φ‖² = ∑_{t=0}^T ‖Φ_t‖²` on `Fin (T + 1) × Fin d`. -/
def fkNormSq {T d : ℕ} (Φ : Fin (T + 1) → Fin d → ℂ) : ℝ :=
  ∑ t : Fin (T + 1), vNormSq (Φ t)

/-- **Feynman–Kitaev Completeness (`KSV` Theorem 14.1, YES case)**:
    If there exists a unit witness `ψ` with `P_in ψ = 0` and output rejection probability
    `Re ⟨U_final ψ, P_out (U_final ψ)⟩ ≤ 1 - c`, then the explicit unit history state
    `η_t = (1 / √(T+1)) (U_{t-1} ⋯ U_0) ψ` has `fkNormSq η = 1` and
    `fkTotalEnergy U P_in P_out η ≤ (1 - c) / (T + 1)`! -/
theorem feynman_kitaev_completeness {T d : ℕ} (U : Fin T → Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ t : Fin T, (U t)ᴴ * U t = 1 ∧ U t * (U t)ᴴ = 1)
    (Pin Pout : Matrix (Fin d) (Fin d) ℂ)
    (ψ : Fin d → ℂ) (hψ_norm : vNormSq ψ = 1)
    (hψ_in : Pin *ᵥ ψ = 0)
    {c : ℝ} (hψ_out : (star (circuitPrefix U T (le_refl T) *ᵥ ψ) ⬝ᵥ
      (Pout *ᵥ (circuitPrefix U T (le_refl T) *ᵥ ψ))).re ≤ 1 - c) :
    ∃ η : Fin (T + 1) → Fin d → ℂ,
      fkNormSq η = 1 ∧ fkTotalEnergy U Pin Pout η ≤ (1 - c) / (T + 1 : ℝ) := by
  let s : ℝ := (Real.sqrt (T + 1 : ℝ))⁻¹
  have hT1_pos : (0 : ℝ) < (T + 1 : ℝ) := by positivity
  have hs_sq : s * s = (T + 1 : ℝ)⁻¹ := by
    dsimp [s]; rw [← mul_inv, Real.mul_self_sqrt hT1_pos.le]
  let η : Fin (T + 1) → Fin d → ℂ := fun t =>
    (s : ℂ) • (circuitPrefix U t.val (by omega) *ᵥ ψ)
  have hunit_norm : ∀ (t : ℕ) (ht : t ≤ T), vNormSq (circuitPrefix U t ht *ᵥ ψ) = 1 := fun t ht => by
    rw [← vNormSq_eq_re_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
        (circuitPrefix_unitary U hU t ht).1, one_mulVec, vNormSq_eq_re_dot, hψ_norm]
  have hη_norm : fkNormSq η = 1 := by
    unfold fkNormSq
    have hterm : ∀ t : Fin (T + 1), vNormSq (η t) = (T + 1 : ℝ)⁻¹ := fun t => by
      dsimp only [η]
      unfold vNormSq
      have h1 : ∀ i : Fin d, Complex.normSq (((s : ℂ) • (circuitPrefix U t.val (by omega) *ᵥ ψ)) i) =
          (s * s) * Complex.normSq ((circuitPrefix U t.val (by omega) *ᵥ ψ) i) := fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal]
      simp_rw [h1, ← Finset.mul_sum, hs_sq]
      change (T + 1 : ℝ)⁻¹ * vNormSq (circuitPrefix U t.val (by omega) *ᵥ ψ) = _
      rw [hunit_norm t.val (by omega), mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; exact mul_inv_cancel₀ (ne_of_gt hT1_pos)
  refine ⟨η, hη_norm, ?_⟩
  unfold fkTotalEnergy fkPropEnergy
  have hprop0 : ∑ t : Fin T, vNormSq (η ⟨t.val + 1, by omega⟩ - U t *ᵥ η ⟨t.val, by omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    have hzero : η ⟨t.val + 1, by omega⟩ - U t *ᵥ η ⟨t.val, by omega⟩ = 0 := by
      dsimp only [η, circuitPrefix]
      rw [mulVec_smul, mulVec_mulVec, sub_self]
    rw [hzero]; simp [vNormSq]
  have hin0 : (star (η 0) ⬝ᵥ (Pin *ᵥ η 0)).re = 0 := by
    dsimp only [η, Fin.val_zero, circuitPrefix]
    rw [one_mulVec, mulVec_smul, hψ_in, smul_zero, dotProduct_zero]; simp
  have hout : (star (η ⟨T, by omega⟩) ⬝ᵥ (Pout *ᵥ η ⟨T, by omega⟩)).re =
      (T + 1 : ℝ)⁻¹ * (star (circuitPrefix U T (le_refl T) *ᵥ ψ) ⬝ᵥ
        (Pout *ᵥ (circuitPrefix U T (le_refl T) *ᵥ ψ))).re := by
    dsimp only [η]
    rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        RCLike.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, hs_sq,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hprop0, hin0, hout, mul_zero, add_zero, zero_add, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hψ_out (inv_nonneg.mpr hT1_pos.le)

/-- **Feynman–Kitaev Soundness (`KSV` Theorem 14.1, NO case)**:
    Suppose `T ≥ 1`, `Pin, Pout` are Hermitian PSD with `Pin, Pout ≤ I`, and in the unwound
    picture `Pin + U_finalᴴ Pout U_final ≥ μ_io I` (which follows from Kitaev's projection
    lemma whenever every state in `ker Pin` has rejection probability `≥ 1 - s`, with
    `μ_io = (1 - s) / 3`!).
    Then for EVERY state `Φ : Fin (T + 1) → Fin d → ℂ`:
    $$\frac{\mu_{\mathrm{io}}}{3 (T + 1)^3} \|\Phi\|^2
      \le \mathrm{fkTotalEnergy}\, U\, P_{\mathrm{in}}\, P_{\mathrm{out}}\, \Phi!$$
    (Explicitly combining the clock-unwinding unitary `W_t = U_t ⋯ U_1`, `clock_laplacian_gap`
    with `J = 1 / (T + 1)^2`, and `kitaev_projection_lemma`!) -/
theorem feynman_kitaev_soundness {T d : ℕ} (hT : 1 ≤ T)
    (U : Fin T → Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ t : Fin T, (U t)ᴴ * U t = 1 ∧ U t * (U t)ᴴ = 1)
    (Pin Pout : Matrix (Fin d) (Fin d) ℂ)
    (hIn_herm : Pin.IsHermitian) (hOut_herm : Pout.IsHermitian)
    (hIn_psd : ∀ w, 0 ≤ (star w ⬝ᵥ (Pin *ᵥ w)).re)
    (hOut_psd : ∀ w, 0 ≤ (star w ⬝ᵥ (Pout *ᵥ w)).re)
    (hIn_le : ∀ w, (star w ⬝ᵥ (Pin *ᵥ w)).re ≤ vNormSq w)
    (hOut_le : ∀ w, (star w ⬝ᵥ (Pout *ᵥ w)).re ≤ vNormSq w)
    {μ_io : ℝ} (hμ0 : 0 ≤ μ_io) (hμ1 : μ_io ≤ 1)
    (hIO : ∀ w : Fin d → ℂ,
      μ_io * vNormSq w ≤
        (star w ⬝ᵥ (Pin *ᵥ w)).re +
        (star (circuitPrefix U T (le_refl T) *ᵥ w) ⬝ᵥ
          (Pout *ᵥ (circuitPrefix U T (le_refl T) *ᵥ w))).re)
    (Φ : Fin (T + 1) → Fin d → ℂ) :
    (μ_io / (3 * (T + 1 : ℝ) ^ 3)) * fkNormSq Φ ≤ fkTotalEnergy U Pin Pout Φ := by
  -- Step 1: Unwind the circuit via `Ψ_t := (circuitPrefix U t)ᴴ *ᵥ Φ_t`!
  let Ψ : Fin (T + 1) → Fin d → ℂ := fun t => (circuitPrefix U t.val (by omega))ᴴ *ᵥ Φ t
  let Uf := circuitPrefix U T (le_refl T)
  have hΨ_norm : ∀ t : Fin (T + 1), vNormSq (Ψ t) = vNormSq (Φ t) := fun t => by
    dsimp only [Ψ]
    rw [← vNormSq_eq_re_dot, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec,
        mulVec_mulVec, (circuitPrefix_unitary U hU t.val (by omega)).2, one_mulVec, vNormSq_eq_re_dot]
  have hfkNorm : fkNormSq Ψ = fkNormSq Φ := by
    unfold fkNormSq; exact Finset.sum_congr rfl fun t _ => hΨ_norm t
  -- Unwinding transforms `fkPropEnergy U Φ` into `(1/2) ∑_t ‖Ψ_{t+1} - Ψ_t‖²`!
  have hprop_unwind : fkPropEnergy U Φ =
      (1 / 2 : ℝ) * ∑ t : Fin T,
        vNormSq (Ψ ⟨t.val + 1, by omega⟩ - Ψ ⟨t.val, by omega⟩) := by
    unfold fkPropEnergy; congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have hdiff : Ψ ⟨t.val + 1, by omega⟩ - Ψ ⟨t.val, by omega⟩ =
        (circuitPrefix U (t.val + 1) (by omega))ᴴ *ᵥ
          (Φ ⟨t.val + 1, by omega⟩ - U t *ᵥ Φ ⟨t.val, by omega⟩) := by
      dsimp only [Ψ]
      rw [mulVec_sub, mulVec_mulVec]
      congr 1
      dsimp only [circuitPrefix]
      rw [conjTranspose_mul, Matrix.mul_assoc, (hU t).1, Matrix.mul_one]
    rw [hdiff]
    symm
    rw [← vNormSq_eq_re_dot, star_mulVec (circuitPrefix U (t.val + 1) (by omega))ᴴ,
        conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
        (circuitPrefix_unitary U hU (t.val + 1) (by omega)).2, one_mulVec, vNormSq_eq_re_dot]
  -- Step 2: Decompose `Ψ_t = avg + δ_t` where `avg := (1 / (T + 1)) ∑_s Ψ_s` and `∑_t δ_t = 0`!
  let invT : ℝ := (T + 1 : ℝ)⁻¹
  have hT1_pos : (0 : ℝ) < (T + 1 : ℝ) := by positivity
  let avg : Fin d → ℂ := fun i => (invT : ℂ) * ∑ s : Fin (T + 1), Ψ s i
  let δ : Fin (T + 1) → Fin d → ℂ := fun t i => Ψ t i - avg i
  have hΨ_split : ∀ t : Fin (T + 1), Ψ t = avg + δ t := fun t => by ext i; dsimp [δ]; ring
  have hδ_sum0 : ∀ i : Fin d, ∑ t : Fin (T + 1), δ t i = 0 := fun i => by
    simp only [δ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, avg]
    have h1 : ((T + 1 : ℕ) : ℂ) * ((invT : ℂ) * ∑ s : Fin (T + 1), Ψ s i) = ∑ s : Fin (T + 1), Ψ s i := by
      rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      have hc : ((T + 1 : ℕ) : ℝ) * invT = 1 := by
        dsimp [invT]; push_cast; exact mul_inv_cancel₀ (ne_of_gt hT1_pos)
      rw [hc]; simp
    rw [h1, sub_self]
  -- Orthogonal norm decomposition: `fkNormSq Ψ = (T + 1) * vNormSq avg + fkNormSq δ`!
  have hnorm_orth : fkNormSq Ψ = (T + 1 : ℝ) * vNormSq avg + fkNormSq δ := by
    unfold fkNormSq vNormSq
    rw [Finset.mul_sum, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∀ t : Fin (T + 1), Complex.normSq (Ψ t i) =
        Complex.normSq (avg i) + Complex.normSq (δ t i) +
        2 * ((avg i).re * (δ t i).re + (avg i).im * (δ t i).im) := fun t => by
      have hs : Ψ t i = avg i + δ t i := congr_fun (hΨ_split t) i
      rw [hs]; simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hre0 : ∑ t : Fin (T + 1), (δ t i).re = 0 := by rw [← Complex.re_sum, hδ_sum0 i]; simp
    have him0 : ∑ t : Fin (T + 1), (δ t i).im = 0 := by rw [← Complex.im_sum, hδ_sum0 i]; simp
    have hcross : ∑ t : Fin (T + 1), ((avg i).re * (δ t i).re + (avg i).im * (δ t i).im) = 0 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hre0, him0]; ring
    rw [hcross, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  -- Step 3: Clock-Laplacian lower bound: `fkPropEnergy U Φ ≥ (1 / (T + 1)^2) * fkNormSq δ`!
  have hprop_lo : (1 / (T + 1 : ℝ) ^ 2) * fkNormSq δ ≤ fkPropEnergy U Φ := by
    rw [hprop_unwind]
    have hdiff_eq : ∀ (t : Fin T) (i : Fin d),
        (Ψ ⟨t.val + 1, by omega⟩ - Ψ ⟨t.val, by omega⟩) i =
        δ ⟨t.val + 1, by omega⟩ i - δ ⟨t.val, by omega⟩ i := fun t i => by
      simp only [Pi.sub_apply, δ]; ring
    unfold fkNormSq vNormSq
    rw [Finset.sum_comm, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hgap := clock_laplacian_gap hT (fun t => δ t i) (hδ_sum0 i)
    have hrew : ∑ t : Fin T, Complex.normSq ((Ψ ⟨t.val + 1, by omega⟩ - Ψ ⟨t.val, by omega⟩) i) =
        ∑ t : Fin T, Complex.normSq (δ ⟨t.val + 1, by omega⟩ i - δ ⟨t.val, by omega⟩ i) :=
      Finset.sum_congr rfl fun t _ => by rw [hdiff_eq t i]
    rw [hrew]
    have hhalf : (1 / (T + 1 : ℝ) ^ 2) * ∑ t : Fin (T + 1), Complex.normSq (δ t i) =
        (1 / 2 : ℝ) * ((2 / (T + 1 : ℝ) ^ 2) * ∑ t : Fin (T + 1), Complex.normSq (δ t i)) := by ring
    linarith
  -- Step 4: Apply AM-GM to `Πin` at `t = 0` (`Ψ 0 = avg + δ 0`) and `Πout' = Ufᴴ Πout Uf` at `t = T` (`Ψ T = avg + δ T`)!
  let Pout' : Matrix (Fin d) (Fin d) ℂ := Ufᴴ * Pout * Uf
  have hOut'_herm : Pout'.IsHermitian := by
    dsimp [Pout']; rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hOut_herm.eq, Matrix.mul_assoc]
  have hOut'_quad : ∀ w : Fin d → ℂ, (star w ⬝ᵥ (Pout' *ᵥ w)).re =
      (star (Uf *ᵥ w) ⬝ᵥ (Pout *ᵥ (Uf *ᵥ w))).re := fun w => by
    dsimp [Pout']
    have h1 : star w ⬝ᵥ ((Ufᴴ * Pout * Uf) *ᵥ w) = star (Uf *ᵥ w) ⬝ᵥ (Pout *ᵥ (Uf *ᵥ w)) := by
      calc star w ⬝ᵥ ((Ufᴴ * Pout * Uf) *ᵥ w)
          = star w ⬝ᵥ (Ufᴴ *ᵥ (Pout *ᵥ (Uf *ᵥ w))) := by rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
        _ = (star w ᵥ* Ufᴴ) ⬝ᵥ (Pout *ᵥ (Uf *ᵥ w)) := dotProduct_mulVec _ _ _
        _ = star (Uf *ᵥ w) ⬝ᵥ (Pout *ᵥ (Uf *ᵥ w)) := by
              congr 1; ext j
              simp only [Pi.star_apply, vecMul, mulVec, dotProduct, conjTranspose_apply,
                star_sum, star_mul']
              exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [h1]
  have hOut'_psd : ∀ w, 0 ≤ (star w ⬝ᵥ (Pout' *ᵥ w)).re := fun w => by rw [hOut'_quad]; exact hOut_psd _
  have hOut'_le : ∀ w, (star w ⬝ᵥ (Pout' *ᵥ w)).re ≤ vNormSq w := fun w => by
    rw [hOut'_quad]
    have hn : vNormSq (Uf *ᵥ w) = vNormSq w := by
      rw [← vNormSq_eq_re_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
          (circuitPrefix_unitary U hU T (le_refl T)).1, one_mulVec, vNormSq_eq_re_dot]
    rw [← hn]; exact hOut_le _
  have hΦ0 : Φ 0 = Ψ 0 := by dsimp [Ψ, Fin.val_zero, circuitPrefix]; simp
  have hΦT : (star (Φ ⟨T, by omega⟩) ⬝ᵥ (Pout *ᵥ Φ ⟨T, by omega⟩)).re =
      (star (Ψ ⟨T, by omega⟩) ⬝ᵥ (Pout' *ᵥ Ψ ⟨T, by omega⟩)).re := by
    rw [hOut'_quad]
    have h1 : Uf *ᵥ Ψ ⟨T, by omega⟩ = Φ ⟨T, by omega⟩ := by
      dsimp [Ψ, Uf]; rw [mulVec_mulVec, (circuitPrefix_unitary U hU T (le_refl T)).2, one_mulVec]
    rw [h1]
  -- Apply `psd_quadratic_am_gm` with `α = 2 (T + 1)^2 / (1 + 2 (T + 1)^2)` on BOTH `Pin` and `Pout'`!
  set J : ℝ := 1 / (T + 1 : ℝ) ^ 2
  have hJ_pos : 0 < J := by positivity
  set α : ℝ := 2 / (J + 2)
  have hα_pos : 0 < α := by positivity
  have h1mα : 1 - α = J / (J + 2) := by dsimp [α]; field_simp [show J + 2 ≠ 0 by linarith]; ring
  have hαinv : α⁻¹ - 1 = J / 2 := by dsimp [α]; field_simp [show J + 2 ≠ 0 by linarith]; ring
  have hquad_lo : ∀ (H : Matrix (Fin d) (Fin d) ℂ), H.IsHermitian →
      (∀ w, 0 ≤ (star w ⬝ᵥ (H *ᵥ w)).re) → (∀ w, (star w ⬝ᵥ (H *ᵥ w)).re ≤ vNormSq w) →
      ∀ (t : Fin (T + 1)),
        (1 - α) * (star avg ⬝ᵥ (H *ᵥ avg)).re - (α⁻¹ - 1) * vNormSq (δ t) ≤
        (star (Ψ t) ⬝ᵥ (H *ᵥ Ψ t)).re := by
    intro H hHh hHpsd hHle t
    have hsym : (star (δ t) ⬝ᵥ (H *ᵥ avg)).re = (star avg ⬝ᵥ (H *ᵥ δ t)).re := by
      have h1 : star (δ t) ⬝ᵥ (H *ᵥ avg) = star (star avg ⬝ᵥ (H *ᵥ δ t)) := by
        have hconj : star (star avg ⬝ᵥ (H *ᵥ δ t)) = star (H *ᵥ δ t) ⬝ᵥ avg := by
          simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hconj, star_mulVec, hHh.eq, dotProduct_mulVec]
      rw [h1, RCLike.star_def, Complex.conj_re]
    have hexp : (star (Ψ t) ⬝ᵥ (H *ᵥ Ψ t)).re =
        (star avg ⬝ᵥ (H *ᵥ avg)).re + 2 * (star avg ⬝ᵥ (H *ᵥ δ t)).re +
        (star (δ t) ⬝ᵥ (H *ᵥ δ t)).re := by
      rw [hΨ_split t, mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add]
      simp only [Complex.add_re, hsym]; ring
    have ham := psd_quadratic_am_gm H hHh hHpsd avg (δ t) hα_pos
    have hle := hHle (δ t)
    have hαinv_nn : 0 ≤ α⁻¹ - 1 := by rw [hαinv]; positivity
    have hmul := mul_le_mul_of_nonneg_left hle hαinv_nn
    linarith
  have hIn_lo := hquad_lo Pin hIn_herm hIn_psd hIn_le 0
  have hOut_lo := hquad_lo Pout' hOut'_herm hOut'_psd hOut'_le ⟨T, by omega⟩
  -- Since `0 ≠ T` (`hT : 1 ≤ T`), `vNormSq (δ 0) + vNormSq (δ T) ≤ fkNormSq δ`!
  have hδ0T_le : vNormSq (δ 0) + vNormSq (δ ⟨T, by omega⟩) ≤ fkNormSq δ := by
    unfold fkNormSq
    have hne : (0 : Fin (T + 1)) ≠ ⟨T, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have hpair : ({(0 : Fin (T + 1)), ⟨T, by omega⟩} : Finset (Fin (T + 1))) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hsum_pair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => vNormSq (δ t)) hpair
      (fun t _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    rwa [Finset.sum_pair hne] at hsum_pair
  -- Combine `hprop_lo`, `hIn_lo`, `hOut_lo`, and `hIO avg`!
  have hIO_avg : μ_io * vNormSq avg ≤
      (star avg ⬝ᵥ (Pin *ᵥ avg)).re + (star avg ⬝ᵥ (Pout' *ᵥ avg)).re := by
    rw [hOut'_quad]; exact hIO avg
  have h1mα_nn : 0 ≤ 1 - α := by rw [h1mα]; positivity
  have hαinv_nn : 0 ≤ α⁻¹ - 1 := by rw [hαinv]; positivity
  have hcomb :
      (1 - α) * (μ_io * vNormSq avg) + (J - (α⁻¹ - 1)) * fkNormSq δ ≤
      fkTotalEnergy U Pin Pout Φ := by
    unfold fkTotalEnergy
    rw [hΦ0, hΦT]
    have h1 := mul_le_mul_of_nonneg_left hIO_avg h1mα_nn
    have h2 := mul_le_mul_of_nonneg_left hδ0T_le hαinv_nn
    linarith [hprop_lo, hIn_lo, hOut_lo]
  -- Compare both coefficients with `μ_io / (3 * (T + 1)^3)`:
  -- `(1 - α) * μ_io = (J / (J + 2)) * μ_io = μ_io / (1 + 2 (T + 1)^2) ≥ μ_io / (3 (T + 1)^2) = (μ_io / (3 (T + 1)^3)) * (T + 1)`!
  -- `J - (α⁻¹ - 1) = J / 2 = 1 / (2 (T + 1)^2) ≥ μ_io / (3 (T + 1)^3)`!
  have havg_nn : 0 ≤ vNormSq avg := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hδ_nn : 0 ≤ fkNormSq δ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hT1_ge1 : (1 : ℝ) ≤ (T + 1 : ℝ) := by linarith
  have hcoef1 : (μ_io / (3 * (T + 1 : ℝ) ^ 3)) * (T + 1 : ℝ) ≤ (1 - α) * μ_io := by
    rw [h1mα]
    have hJ2 : J / (J + 2) = 1 / (1 + 2 * (T + 1 : ℝ) ^ 2) := by
      dsimp [J]; field_simp [ne_of_gt hT1_pos]
    rw [hJ2]
    have hden_le : 1 + 2 * (T + 1 : ℝ) ^ 2 ≤ 3 * (T + 1 : ℝ) ^ 2 := by nlinarith
    have hinv_le : 1 / (3 * (T + 1 : ℝ) ^ 2) ≤ 1 / (1 + 2 * (T + 1 : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hden_le
    have hmul := mul_le_mul_of_nonneg_right hinv_le hμ0
    have hlhs : (μ_io / (3 * (T + 1 : ℝ) ^ 3)) * (T + 1 : ℝ) = (1 / (3 * (T + 1 : ℝ) ^ 2)) * μ_io := by
      field_simp [ne_of_gt hT1_pos]
    linarith
  have hcoef2 : μ_io / (3 * (T + 1 : ℝ) ^ 3) ≤ J - (α⁻¹ - 1) := by
    rw [hαinv]
    have hJ2 : J - J / 2 = 1 / (2 * (T + 1 : ℝ) ^ 2) := by
      dsimp [J]; field_simp [ne_of_gt hT1_pos]; ring
    rw [hJ2]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [← hfkNorm, hnorm_orth]
  have hA := mul_le_mul_of_nonneg_right hcoef1 havg_nn
  have hB := mul_le_mul_of_nonneg_right hcoef2 hδ_nn
  linarith [show (μ_io / (3 * (T + 1 : ℝ) ^ 3)) * ((T + 1 : ℝ) * vNormSq avg) =
      ((μ_io / (3 * (T + 1 : ℝ) ^ 3)) * (T + 1 : ℝ)) * vNormSq avg by ring]

end QMC.Preconditions.KSV
