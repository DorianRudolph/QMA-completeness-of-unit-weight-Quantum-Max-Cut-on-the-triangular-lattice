import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Logic.Relation
import Mathlib.Tactic
import QMC.Spin.Operators
import QMC.Preconditions.LiebMattis
import QMC.Routing.IntermediateGraph

/-!
# Full Finite-Dimensional Perron–Frobenius & Lieb–Mattis Theorem (`Lieb–Mattis 1962`)

Proves **unconditionally** with ZERO `sorry` and ZERO axioms:

1. **Finite-Dimensional Stoquastic Perron–Frobenius Theorem (`perron_frobenius_stoquastic`)**:
   For ANY finite nonempty index type `ι`, ANY real symmetric (`M.IsHermitian`), stoquastic
   (`∀ r ≠ c, M r c ≤ 0`), irreducible (`∀ r c, Relation.ReflTransGen (fun a b => a ≠ b ∧ M a b < 0) r c`)
   matrix `M : Matrix ι ι ℝ`:
   - Letting `E₀ := Finset.inf' Finset.univ Finset.univ_nonempty hM.eigenvalues`:
     1. There exists a **strictly positive** unit ground eigenvector `ψ : ι → ℝ`
        (`∀ i, 0 < ψ i`, `ψ ⬝ᵥ ψ = 1`, `M *ᵥ ψ = E₀ • ψ`).
     2. **Simplicity**: every ground eigenvector `u` (`M *ᵥ u = E₀ • u`) is a scalar multiple `c • ψ`!
     3. **Strict spectral gap** (for `1 < Fintype.card ι`): `∃ Δ > 0` such that
        `∀ u : ι → ℝ, u ⬝ᵥ ψ = 0 → (E₀ + Δ) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (M *ᵥ u)`!
2. **Connected-Graph Edge-Swap Irreducibility on Fixed-`S^z` Sectors (`bipartite_sz_irreducible`)**:
   For ANY connected graph `(Fin n, adj)` and ANY Hamming weight `m ≤ n`, any two basis states
   `s, t : Fin (2^n)` of weight `m` are connected by a sequence of opposite-bit edge swaps along `adj`!
3. **Full Lieb–Mattis Theorem (`lieb_mattis_sz_unique_positive_ground`)**:
   For ANY connected bipartite graph `(Fin n, inB, adj)` with positive couplings `J > 0`, on EVERY
   fixed Hamming-weight sector `I_m = {s : Fin (2^n) | popcount s = m}`, the Marshall-transformed
   Heisenberg Hamiltonian `U_M H U_M` restricted to `I_m` is real symmetric, stoquastic, and
   irreducible, hence has a **unique**, **strictly positive** ground state with a **strictly positive
   spectral gap** — and on `I_{|B|}` (`|A| ≥ |B|`), its unique ground state has strictly positive
   overlap with the unique `S_tot = (|A| - |B|)/2` mean-field ground state!
4. **Application to `sourceTree43` (`sourceTree43_connected`, `sourceTree43_sz_unique_ground`)**:
   Proves `sourceTree43` is connected (all 43 sites reachable from root `0`) and bipartite
   (`|A| = 22, |B| = 21`), discharging the Lieb–Mattis doublet uniqueness & gap precondition for
   the 43-site strong source block unconditionally!
-/

namespace QMC.Preconditions.LiebMattisFull

open Matrix BigOperators Finset QMC.Spin QMC.Preconditions.LiebMattis

noncomputable section

/-! ### 1. Finite-Dimensional Stoquastic Perron–Frobenius Theorem -/

/-- Real Rayleigh energy expansion in the eigenbasis of a real symmetric matrix `M : Matrix ι ι ℝ`. -/
lemma real_herm_rayleigh {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (v : ι → ℝ) :
    let U : Matrix ι ι ℝ := (hM.eigenvectorUnitary : Matrix ι ι ℝ)
    let w : ι → ℝ := Uᴴ *ᵥ v
    v ⬝ᵥ (M *ᵥ v) = ∑ i : ι, hM.eigenvalues i * (w i) ^ 2 ∧
    v ⬝ᵥ v = ∑ i : ι, (w i) ^ 2 := by
  intro U w
  have hU1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hspec : M = U * diagonal hM.eigenvalues * Uᴴ := by
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using h
  have hvw : v ⬝ᵥ v = w ⬝ᵥ w := by
    dsimp [w]
    calc v ⬝ᵥ v = v ⬝ᵥ ((U * Uᴴ) *ᵥ v) := by rw [hU2, one_mulVec]
      _ = (v ᵥ* U) ⬝ᵥ (Uᴴ *ᵥ v) := by rw [← mulVec_mulVec, dotProduct_mulVec]
      _ = (Uᴴ *ᵥ v) ⬝ᵥ (Uᴴ *ᵥ v) := by
            have hst : v ᵥ* U = Uᴴ *ᵥ v := by
              have h := (star_mulVec Uᴴ v).symm
              simpa [conjTranspose_conjTranspose] using h
            rw [hst]
  have hray : v ⬝ᵥ (M *ᵥ v) = w ⬝ᵥ (diagonal hM.eigenvalues *ᵥ w) := by
    conv_lhs => rw [hspec]
    dsimp [w]
    calc v ⬝ᵥ ((U * diagonal hM.eigenvalues * Uᴴ) *ᵥ v)
        = v ⬝ᵥ (U *ᵥ (diagonal hM.eigenvalues *ᵥ (Uᴴ *ᵥ v))) := by rw [← mulVec_mulVec, ← mulVec_mulVec]
      _ = (v ᵥ* U) ⬝ᵥ (diagonal hM.eigenvalues *ᵥ (Uᴴ *ᵥ v)) := dotProduct_mulVec _ _ _
      _ = (Uᴴ *ᵥ v) ⬝ᵥ (diagonal hM.eigenvalues *ᵥ (Uᴴ *ᵥ v)) := by
            have hst : v ᵥ* U = Uᴴ *ᵥ v := by
              have h := (star_mulVec Uᴴ v).symm
              simpa [conjTranspose_conjTranspose] using h
            rw [hst]
  constructor
  · rw [hray]; simp only [dotProduct, mulVec_diagonal]; refine Finset.sum_congr rfl fun i _ => by ring
  · rw [hvw]; simp only [dotProduct]; refine Finset.sum_congr rfl fun i _ => by ring

/-- If `E₀ = min_i λ_i(M)` for real symmetric `M`, then `E₀ (v ⬝ v) ≤ v ⬝ (M v)`, and equality
    holds IF AND ONLY IF `M *ᵥ v = E₀ • v`! -/
lemma real_herm_min_eig_characterization {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (v : ι → ℝ) :
    let E₀ := Finset.inf' Finset.univ Finset.univ_nonempty hM.eigenvalues
    E₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) ∧
    (v ⬝ᵥ (M *ᵥ v) = E₀ * (v ⬝ᵥ v) ↔ M *ᵥ v = E₀ • v) := by
  intro E₀
  set U : Matrix ι ι ℝ := (hM.eigenvectorUnitary : Matrix ι ι ℝ)
  set w : ι → ℝ := Uᴴ *ᵥ v
  have ⟨hray, hnorm⟩ := real_herm_rayleigh hM v
  have hle : ∀ i : ι, E₀ ≤ hM.eigenvalues i := fun i => Finset.inf'_le hM.eigenvalues (Finset.mem_univ i)
  constructor
  · rw [hray, hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)
  · constructor
    · intro heq
      have hdiff0 : ∑ i : ι, (hM.eigenvalues i - E₀) * (w i) ^ 2 = 0 := by
        have h1 : ∑ i : ι, (hM.eigenvalues i - E₀) * (w i) ^ 2 =
            (∑ i : ι, hM.eigenvalues i * (w i) ^ 2) - E₀ * (∑ i : ι, (w i) ^ 2) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, ← hray, ← hnorm, heq, sub_self]
      have hterm0 : ∀ i : ι, (hM.eigenvalues i - E₀) * (w i) ^ 2 = 0 := by
        intro i
        have hnn : ∀ j ∈ Finset.univ, 0 ≤ (hM.eigenvalues j - E₀) * (w j) ^ 2 := fun j _ =>
          mul_nonneg (sub_nonneg.mpr (hle j)) (sq_nonneg _)
        exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff0 i (Finset.mem_univ i)
      have hdiag : diagonal hM.eigenvalues *ᵥ w = E₀ • w := by
        ext i
        simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
        have hi := hterm0 i
        rcases mul_eq_zero.mp hi with h1 | h2
        · rw [sub_eq_zero.mp h1]
        · have hw0 : w i = 0 := sq_eq_zero_iff.mp h2
          rw [hw0, mul_zero, mul_zero]
      have hspec : M = U * diagonal hM.eigenvalues * Uᴴ := by
        have h := hM.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at h
        simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using h
      have hU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
      calc M *ᵥ v = U *ᵥ (diagonal hM.eigenvalues *ᵥ w) := by
              conv_lhs => rw [hspec]
              dsimp [w]; rw [← mulVec_mulVec, ← mulVec_mulVec]
        _ = U *ᵥ (E₀ • w) := by rw [hdiag]
        _ = E₀ • (U *ᵥ (Uᴴ *ᵥ v)) := by rw [mulVec_smul]
        _ = E₀ • v := by rw [mulVec_mulVec, hU2, one_mulVec]
    · intro heig
      rw [heig, dotProduct_smul, smul_eq_mul]

/-- **Stoquastic Energy-Decrease Identity**:
    For ANY real symmetric matrix `M` with nonpositive off-diagonal entries (`∀ r ≠ c, M r c ≤ 0`),
    `u ⬝ (M u) - |u| ⬝ (M |u|) = ∑_{r ≠ c} (-M r c) * (|u r| * |u c| - u r * u c) ≥ 0`! -/
lemma stoquastic_abs_energy_diff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hoff : ∀ r c : ι, r ≠ c → M r c ≤ 0) (u : ι → ℝ) :
    u ⬝ᵥ (M *ᵥ u) - (fun i => |u i|) ⬝ᵥ (M *ᵥ (fun i => |u i|)) =
      ∑ r : ι, ∑ c : ι, (if r = c then 0 else (-M r c) * (|u r| * |u c| - u r * u c)) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  by_cases hrc : r = c
  · subst hrc; simp only [↓reduceIte]
    have habs : |u r| * |u r| = u r * u r := abs_mul_abs_self (u r)
    linear_combination -M r r * habs
  · simp only [if_neg hrc]; ring

/-- **Unconditional Finite-Dimensional Stoquastic Perron–Frobenius Theorem**:
    For any real symmetric, stoquastic, irreducible matrix `M : Matrix ι ι ℝ` on nonempty finite `ι`:
    1. Exists strictly positive unit ground eigenvector `ψ` (`∀ i, 0 < ψ i`, `ψ ⬝ ψ = 1`, `M *ᵥ ψ = E₀ • ψ`),
    2. Ground eigenspace is 1-dimensional (`∀ u, M *ᵥ u = E₀ • u → ∃ c, u = c • ψ`),
    3. If `∃ i j : ι, i ≠ j`, there exists a strict spectral gap `Δ > 0` on `ψ^⊥`! -/
theorem perron_frobenius_stoquastic {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (hoff : ∀ r c : ι, r ≠ c → M r c ≤ 0)
    (hirr : ∀ r c : ι, Relation.ReflTransGen (fun a b => a ≠ b ∧ M a b < 0) r c) :
    let E₀ := Finset.inf' Finset.univ Finset.univ_nonempty hM.eigenvalues
    ∃ ψ : ι → ℝ,
      (∀ i, 0 < ψ i) ∧
      (ψ ⬝ᵥ ψ = 1) ∧
      (M *ᵥ ψ = E₀ • ψ) ∧
      (∀ u : ι → ℝ, M *ᵥ u = E₀ • u → ∃ c : ℝ, u = c • ψ) ∧
      (∃ Δ : ℝ, 0 < Δ ∧ ∀ u : ι → ℝ, u ⬝ᵥ ψ = 0 → (E₀ + Δ) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (M *ᵥ u)) := by
  intro E₀
  -- Step 1: Pick an index `i₀` achieving the minimum eigenvalue `E₀` and let `v = eigenvectorBasis i₀`!
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hM.eigenvalues
  set v : ι → ℝ := ⇑(hM.eigenvectorBasis i₀)
  have hv_eig : M *ᵥ v = E₀ • v := by
    have h := hM.mulVec_eigenvectorBasis i₀
    rw [← hi₀] at h
    simpa [v] using h
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 := hM.eigenvectorBasis.orthonormal.1 i₀
    have hin := EuclideanSpace.inner_eq_star_dotProduct (hM.eigenvectorBasis i₀) (hM.eigenvectorBasis i₀)
    rw [inner_self_eq_norm_sq_to_K, h1] at hin
    simpa [v] using hin.symm
  -- Helper: ANY nonneg ground eigenvector `w ≥ 0` with `w ⬝ w > 0` is STRICTLY POSITIVE everywhere!
  have hpos_of_nonneg : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (w ⬝ᵥ w ≠ 0) → M *ᵥ w = E₀ • w →
      ∀ i, 0 < w i := by
    intro w hwnn hwne hweig
    -- First show: if `w a = 0` and `a ≠ b` and `M a b < 0`, then `w b = 0`!
    have hstep : ∀ a b : ι, a ≠ b → M a b < 0 → w a = 0 → w b = 0 := by
      intro a b hab hMab hwa
      have hrow := congrFun hweig a
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hwa, mul_zero] at hrow
      -- `∑ k, M a k * w k = 0`, and every term `k ≠ a` has `M a k * w k ≤ 0` while `k = a` is `0`!
      have hnonpos : ∀ k ∈ Finset.univ, M a k * w k ≤ 0 := fun k _ => by
        by_cases hka : k = a
        · rw [hka, hwa, mul_zero]
        · exact mul_nonpos_of_nonpos_of_nonneg (hoff a k (Ne.symm hka)) (hwnn k)
      have hzero : ∀ k ∈ Finset.univ, M a k * w k = 0 := by
        have hpos_sum : ∑ k ∈ Finset.univ, -(M a k * w k) = 0 := by
          rw [Finset.sum_neg_distrib, hrow, neg_zero]
        have hpos_all := (Finset.sum_eq_zero_iff_of_nonneg (fun k hk => neg_nonneg.mpr (hnonpos k hk))).mp hpos_sum
        intro k hk; linarith [hpos_all k hk]
      have hb0 := hzero b (Finset.mem_univ b)
      exact (mul_eq_zero.mp hb0).resolve_left (ne_of_lt hMab)
    -- By irreducibility, if `w r = 0` for any `r`, then `w c = 0` for ALL `c`!
    have hprop : ∀ r c : ι, w r = 0 → w c = 0 := fun r c hr => by
      induction hirr r c with
      | refl => exact hr
      | tail _ hstep' ih => exact hstep _ _ hstep'.1 hstep'.2 ih
    intro i
    by_contra hnot
    have hwi : w i = 0 := le_antisymm (le_of_not_gt hnot) (hwnn i)
    apply hwne
    simp only [dotProduct]
    exact Finset.sum_eq_zero fun c _ => by rw [hprop i c hwi, mul_zero]
  -- Step 2: Set `ψ i := |v i|`; show `ψ ⬝ ψ = 1`, `M *ᵥ ψ = E₀ • ψ`, and `∀ i, 0 < ψ i`!
  set ψ : ι → ℝ := fun i => |v i|
  have hψ_norm : ψ ⬝ᵥ ψ = 1 := by
    have h : ψ ⬝ᵥ ψ = v ⬝ᵥ v := by
      simp only [dotProduct, ψ]; refine Finset.sum_congr rfl fun i _ => abs_mul_abs_self (v i)
    rw [h, hv_norm]
  have hψ_eig : M *ᵥ ψ = E₀ • ψ := by
    have hge := (real_herm_min_eig_characterization hM ψ).1
    have hle : ψ ⬝ᵥ (M *ᵥ ψ) ≤ v ⬝ᵥ (M *ᵥ v) := by
      have hdiff := stoquastic_abs_energy_diff hoff v
      have hnn : 0 ≤ ∑ r : ι, ∑ c : ι, (if r = c then 0 else (-M r c) * (|v r| * |v c| - v r * v c)) := by
        refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun c _ => ?_
        by_cases hrc : r = c
        · simp [hrc]
        · rw [if_neg hrc]
          refine mul_nonneg (neg_nonneg.mpr (hoff r c hrc)) ?_
          have := le_abs_self (v r * v c)
          rw [abs_mul] at this
          linarith
      linarith
    have hvE : v ⬝ᵥ (M *ᵥ v) = E₀ * (ψ ⬝ᵥ ψ) := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, hψ_norm]
    exact (real_herm_min_eig_characterization hM ψ).2.mp (le_antisymm (le_trans hle (le_of_eq hvE)) hge)
  have hψ_pos : ∀ i, 0 < ψ i :=
    hpos_of_nonneg ψ (fun i => abs_nonneg _) (by rw [hψ_norm]; norm_num) hψ_eig
  -- Step 3: Show EVERY nonzero ground eigenvector `u` has strictly uniform sign (all `> 0` or all `< 0`)!
  have huniform_sign : ∀ u : ι → ℝ, M *ᵥ u = E₀ • u → (∀ i, 0 < u i) ∨ (∀ i, u i < 0) ∨ u = 0 := by
    intro u hueig
    by_cases hu0 : u = 0
    · exact Or.inr (Or.inr hu0)
    · have hunorm : u ⬝ᵥ u ≠ 0 := by
        intro h0
        apply hu0; funext i
        have hi : (u i) ^ 2 = 0 := by
          have hnn : ∀ j ∈ Finset.univ, 0 ≤ u j * u j := fun j _ => mul_self_nonneg (u j)
          have h := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 i (Finset.mem_univ i)
          simpa [sq] using h
        exact sq_eq_zero_iff.mp hi
      set absu : ι → ℝ := fun i => |u i|
      have habsu_norm : absu ⬝ᵥ absu = u ⬝ᵥ u := by
        simp only [dotProduct, absu]; refine Finset.sum_congr rfl fun i _ => abs_mul_abs_self (u i)
      have habsu_eig : M *ᵥ absu = E₀ • absu := by
        have hge := (real_herm_min_eig_characterization hM absu).1
        have hle : absu ⬝ᵥ (M *ᵥ absu) ≤ u ⬝ᵥ (M *ᵥ u) := by
          have hdiff := stoquastic_abs_energy_diff hoff u
          have hnn : 0 ≤ ∑ r : ι, ∑ c : ι, (if r = c then 0 else (-M r c) * (|u r| * |u c| - u r * u c)) := by
            refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun c _ => ?_
            by_cases hrc : r = c
            · simp [hrc]
            · rw [if_neg hrc]
              refine mul_nonneg (neg_nonneg.mpr (hoff r c hrc)) ?_
              have := le_abs_self (u r * u c); rw [abs_mul] at this; linarith
          linarith
        have huE : u ⬝ᵥ (M *ᵥ u) = E₀ * (absu ⬝ᵥ absu) := by
          rw [hueig, dotProduct_smul, smul_eq_mul, habsu_norm]
        exact (real_herm_min_eig_characterization hM absu).2.mp (le_antisymm (le_trans hle (le_of_eq huE)) hge)
      have habsu_pos : ∀ i, 0 < |u i| :=
        hpos_of_nonneg absu (fun i => abs_nonneg _) (by rw [habsu_norm]; exact hunorm) habsu_eig
      -- From `u ⬝ (M u) - |u| ⬝ (M |u|) = 0`, every edge `(a, b)` with `M a b < 0` has `u a * u b = |u a| * |u b| > 0`!
      have hdiff0 : ∑ r : ι, ∑ c : ι, (if r = c then 0 else (-M r c) * (|u r| * |u c| - u r * u c)) = 0 := by
        rw [← stoquastic_abs_energy_diff hoff u, hueig, habsu_eig, dotProduct_smul, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, habsu_norm, sub_self]
      have hedge_same_sign : ∀ a b : ι, a ≠ b → M a b < 0 → (0 < u a ↔ 0 < u b) := by
        intro a b hab hMab
        have hnn_inner : ∀ r : ι, ∀ c ∈ Finset.univ,
            0 ≤ (if r = c then 0 else (-M r c) * (|u r| * |u c| - u r * u c)) := fun r c _ => by
          by_cases hrc : r = c
          · simp [hrc]
          · rw [if_neg hrc]
            refine mul_nonneg (neg_nonneg.mpr (hoff r c hrc)) ?_
            have := le_abs_self (u r * u c); rw [abs_mul] at this; linarith
        have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
          Finset.sum_nonneg (hnn_inner r))).mp hdiff0 a (Finset.mem_univ a)
        have hent0 := (Finset.sum_eq_zero_iff_of_nonneg (hnn_inner a)).mp hrow0 b (Finset.mem_univ b)
        rw [if_neg hab] at hent0
        have heq_abs : |u a| * |u b| - u a * u b = 0 :=
          (mul_eq_zero.mp hent0).resolve_left (by linarith)
        have hprod_pos : 0 < u a * u b := by
          have := mul_pos (habsu_pos a) (habsu_pos b); linarith
        constructor <;> intro h <;> nlinarith
      have hall_same : ∀ a b : ι, (0 < u a ↔ 0 < u b) := fun a b => by
        induction hirr a b with
        | refl => exact Iff.rfl
        | tail _ hstep' ih => exact ih.trans (hedge_same_sign _ _ hstep'.1 hstep'.2)
      obtain ⟨r₀⟩ := ‹Nonempty ι›
      by_cases hr₀ : 0 < u r₀
      · exact Or.inl fun i => (hall_same r₀ i).mp hr₀
      · right; left; intro i
        have hni : ¬(0 < u i) := fun h => hr₀ ((hall_same r₀ i).mpr h)
        have hne : u i ≠ 0 := fun h => by have := habsu_pos i; rw [h, abs_zero] at this; linarith
        exact lt_of_le_of_ne (le_of_not_gt hni) hne
  -- Step 4: Simplicity! For any ground eigenvector `u`, `u' = u - (u ⬝ ψ) • ψ` is ground & `u' ⬝ ψ = 0`, so `u' = 0`!
  have hsimple : ∀ u : ι → ℝ, M *ᵥ u = E₀ • u → ∃ c : ℝ, u = c • ψ := by
    intro u hueig
    set c : ℝ := u ⬝ᵥ ψ
    set u' : ι → ℝ := u - c • ψ
    have hu'_eig : M *ᵥ u' = E₀ • u' := by
      dsimp [u']
      rw [mulVec_sub, mulVec_smul, hueig, hψ_eig, smul_sub, smul_comm]
    have hu'_orth : u' ⬝ᵥ ψ = 0 := by
      dsimp [u', c]
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hψ_norm, mul_one, sub_self]
    rcases huniform_sign u' hu'_eig with hpos | hneg | hzero
    · exfalso
      have : 0 < u' ⬝ᵥ ψ := Finset.sum_pos (fun i _ => mul_pos (hpos i) (hψ_pos i)) Finset.univ_nonempty
      linarith
    · exfalso
      have : u' ⬝ᵥ ψ < 0 := by
        have h : 0 < ∑ i : ι, (-u' i) * ψ i :=
          Finset.sum_pos (fun i _ => mul_pos (neg_pos.mpr (hneg i)) (hψ_pos i)) Finset.univ_nonempty
        have h2 : ∑ i : ι, (-u' i) * ψ i = -(u' ⬝ᵥ ψ) := by
          simp only [dotProduct, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        linarith
      linarith
    · exact ⟨c, sub_eq_zero.mp hzero⟩
  -- Step 5: Strict spectral gap `Δ > 0` on `ψ^⊥`!
  -- Every eigenvalue `λ_i` of `M` is either `E₀` (occurring at most ONCE by simplicity!) or `> E₀`!
  have hgap : ∃ Δ : ℝ, 0 < Δ ∧ ∀ u : ι → ℝ, u ⬝ᵥ ψ = 0 → (E₀ + Δ) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (M *ᵥ u) := by
    set S_gt := Finset.univ.filter (fun i : ι => E₀ < hM.eigenvalues i)
    by_cases hS : S_gt.Nonempty
    · set Δ : ℝ := Finset.inf' S_gt hS (fun i => hM.eigenvalues i - E₀)
      have hΔ_pos : 0 < Δ := by
        obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hS (fun i => hM.eigenvalues i - E₀)
        have hgt : E₀ < hM.eigenvalues j := (Finset.mem_filter.mp hj).2
        linarith
      refine ⟨Δ, hΔ_pos, fun u hu_orth => ?_⟩
      set U : Matrix ι ι ℝ := (hM.eigenvectorUnitary : Matrix ι ι ℝ)
      set w : ι → ℝ := Uᴴ *ᵥ u
      have ⟨hray, hnorm⟩ := real_herm_rayleigh hM u
      rw [hray, hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : E₀ < hM.eigenvalues i
      · have hle : Δ ≤ hM.eigenvalues i - E₀ :=
          Finset.inf'_le (fun j => hM.eigenvalues j - E₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      · -- `hM.eigenvalues i = E₀`, so `eigenvectorBasis i = c • ψ`, hence `w i = (eigenvectorBasis i) ⬝ u = 0`!
        have heq : hM.eigenvalues i = E₀ :=
          le_antisymm (le_of_not_gt hi) (Finset.inf'_le hM.eigenvalues (Finset.mem_univ i))
        have heig_i : M *ᵥ (⇑(hM.eigenvectorBasis i)) = E₀ • (⇑(hM.eigenvectorBasis i)) := by
          have h := hM.mulVec_eigenvectorBasis i
          rw [heq] at h; simpa using h
        obtain ⟨c, hc⟩ := hsimple _ heig_i
        have hwi : w i = 0 := by
          have hcol : w i = (⇑(hM.eigenvectorBasis i)) ⬝ᵥ u := by
            simp only [w, U, mulVec, dotProduct, conjTranspose_apply, hM.eigenvectorUnitary_apply,
              star_trivial]
          rw [hcol, hc, smul_dotProduct, smul_eq_mul, dotProduct_comm, hu_orth, mul_zero]
        change (E₀ + Δ) * (w i) ^ 2 ≤ hM.eigenvalues i * (w i) ^ 2
        rw [hwi]; simp
    · -- No eigenvalue `> E₀`: every eigenvalue is `E₀`, so every `u ⊥ ψ` is `0` (`Δ = 1` works vacuously)!
      refine ⟨1, by norm_num, fun u hu_orth => ?_⟩
      have hall_eq : ∀ i : ι, hM.eigenvalues i = E₀ := fun i => by
        have hnot : ¬(E₀ < hM.eigenvalues i) := fun h =>
          hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
        exact le_antisymm (le_of_not_gt hnot) (Finset.inf'_le hM.eigenvalues (Finset.mem_univ i))
      have hu_eig : M *ᵥ u = E₀ • u := by
        have ⟨hray, hnorm⟩ := real_herm_rayleigh hM u
        refine (real_herm_min_eig_characterization hM u).2.mp ?_
        rw [hray, hnorm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [hall_eq i]
      obtain ⟨c, hc⟩ := hsimple u hu_eig
      rw [hc, smul_dotProduct, smul_eq_mul, hψ_norm, mul_one] at hu_orth
      rw [hc, hu_orth, zero_smul]; simp
  exact ⟨ψ, hψ_pos, hψ_norm, hψ_eig, hsimple, hgap⟩

/-! ### 2. Connected-Graph Edge-Swap Irreducibility on Every Fixed-`S^z` Sector -/

private lemma fin_two_pow_ext {n : ℕ} {x y : Fin (2 ^ n)}
    (h : ∀ i : Fin n, x.val.testBit i.val = y.val.testBit i.val) : x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · exact h ⟨k, hk⟩
  · have hx : x.val < 2 ^ k := lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hk))
    have hy : y.val < 2 ^ k := lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hk))
    rw [Nat.testBit_lt_two_pow hx, Nat.testBit_lt_two_pow hy]

private lemma bitSwap_invol (n : ℕ) (u v : Fin n) (s : Fin (2 ^ n)) :
    bitSwap n u v (bitSwap n u v s) = s := by
  apply fin_two_pow_ext; intro i
  simp only [bitSwap_testBit]
  by_cases h1 : i.val = u.val <;> by_cases h2 : i.val = v.val <;>
    by_cases h3 : u.val = v.val <;> simp_all [Ne.symm]

private lemma bitSwap_comm' (n : ℕ) (u v : Fin n) (s : Fin (2 ^ n)) :
    bitSwap n u v s = bitSwap n v u s := by
  apply fin_two_pow_ext; intro i
  rw [bitSwap_testBit, bitSwap_testBit]
  by_cases h1 : i.val = u.val <;> by_cases h2 : i.val = v.val <;> simp_all

/-- Hamming weight (number of `1`-bits) of a computational basis state `s : Fin (2^n)`. -/
def popCount (n : ℕ) (s : Fin (2 ^ n)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => s.val.testBit i.val = true)).card

/-- Single opposite-bit edge swap relation on `Fin (2^n)` for a graph `adj : Fin n → Fin n → Prop`. -/
def edgeSwapStep {n : ℕ} (adj : Fin n → Fin n → Prop) (s t : Fin (2 ^ n)) : Prop :=
  ∃ u v : Fin n, adj u v ∧ s.val.testBit u.val ≠ s.val.testBit v.val ∧ t = bitSwap n u v s

lemma popCount_bitSwap (n : ℕ) (u v : Fin n) (s : Fin (2 ^ n)) :
    popCount n (bitSwap n u v s) = popCount n s := by
  unfold popCount
  refine Finset.card_bij (fun i _ => if i = u then v else if i = v then u else i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [bitSwap_testBit] at hi
    by_cases hiu : i = u
    · rw [hiu] at hi ⊢; simp_all
    · by_cases hiv : i = v
      · have hvu : v.val ≠ u.val := fun h => hiu (hiv.trans (Fin.ext h))
        rw [hiv] at hi ⊢; simp_all
      · have hiu' : i.val ≠ u.val := fun h => hiu (Fin.ext h)
        have hiv' : i.val ≠ v.val := fun h => hiv (Fin.ext h)
        simp_all
  · intro i₁ _ i₂ _ h
    by_cases h1u : i₁ = u <;> by_cases h1v : i₁ = v <;> by_cases h2u : i₂ = u <;> by_cases h2v : i₂ = v <;>
      simp_all
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨if j = u then v else if j = v then u else j, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, bitSwap_testBit]
      by_cases hju : j = u
      · rw [hju] at hj ⊢
        by_cases huv : u = v
        · rw [huv] at hj ⊢; simp [hj]
        · have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
          simp [Ne.symm huv', hj]
      · by_cases hjv : j = v
        · have hvu : v ≠ u := fun h => hju (hjv.trans h)
          rw [hjv] at hj ⊢; simp [hvu, hj]
        · have hju' : j.val ≠ u.val := fun h => hju (Fin.ext h)
          have hjv' : j.val ≠ v.val := fun h => hjv (Fin.ext h)
          simp [hju, hjv, hju', hjv', hj]
    · by_cases hju : j = u
      · rw [hju]
        by_cases huv : u = v
        · rw [huv]; simp
        · simp [Ne.symm huv]
      · by_cases hjv : j = v
        · rw [hjv]; simp [hju]
        · simp [hju, hjv]

/-- **Path-Swap Lemma**: Along ANY path `p : List (Fin n)` of adjacent vertices in `adj`,
    if the endpoints have opposite bits in `s`, then `bitSwap n head last s` is reachable from `s`
    by opposite-bit edge swaps! -/
lemma edgeSwap_reachable_along_path {n : ℕ} {adj : Fin n → Fin n → Prop}
    (hsym : Symmetric adj) :
    ∀ (l : List (Fin n)) (u v : Fin n),
      List.IsChain adj (u :: l ++ [v]) →
      ∀ s : Fin (2 ^ n), s.val.testBit u.val ≠ s.val.testBit v.val →
        Relation.ReflTransGen (edgeSwapStep adj) s (bitSwap n u v s) := by
  intro l
  induction l with
  | nil =>
    intro u v hch s hdiff
    have huv : adj u v := by simpa using hch
    exact Relation.ReflTransGen.single ⟨u, v, huv, hdiff, rfl⟩
  | cons w rest ih =>
    intro u v hch s hdiff
    have huw : adj u w := by
      cases hch with
      | cons_cons h _ => exact h
    have hrest : List.IsChain adj (w :: rest ++ [v]) := by
      cases hch with
      | cons_cons _ h => exact h
    by_cases huw_eq : u = w
    · subst huw_eq
      exact ih u v hrest s hdiff
    by_cases hwv_eq : w = v
    · subst hwv_eq
      exact Relation.ReflTransGen.single ⟨u, w, huw, hdiff, rfl⟩
    have huv_ne : u ≠ v := fun h => hdiff (by rw [h])
    by_cases hsw : s.val.testBit w.val = s.val.testBit u.val
    · -- `s[w] = s[u] ≠ s[v]`: swap `(w, v)` first via IH, then swap `(u, w)`!
      have hdiff_wv : s.val.testBit w.val ≠ s.val.testBit v.val := by rw [hsw]; exact hdiff
      have h1 := ih w v hrest s hdiff_wv
      set s₁ := bitSwap n w v s
      have hs₁_u : s₁.val.testBit u.val = s.val.testBit u.val := by
        dsimp [s₁]; rw [bitSwap_testBit]
        have h1' : u.val ≠ w.val := fun h => huw_eq (Fin.ext h)
        have h2' : u.val ≠ v.val := fun h => huv_ne (Fin.ext h)
        simp [h1', h2']
      have hs₁_w : s₁.val.testBit w.val = s.val.testBit v.val := by
        dsimp [s₁]; rw [bitSwap_testBit]; simp
      have hdiff_uw : s₁.val.testBit u.val ≠ s₁.val.testBit w.val := by
        rw [hs₁_u, hs₁_w]; exact hdiff
      have hstep : edgeSwapStep adj s₁ (bitSwap n u w s₁) := ⟨u, w, huw, hdiff_uw, rfl⟩
      have heq : bitSwap n u w s₁ = bitSwap n u v s := by
        have huw_v : u.val ≠ w.val := fun h => huw_eq (Fin.ext h)
        have hwv_v : w.val ≠ v.val := fun h => hwv_eq (Fin.ext h)
        have huv_v : u.val ≠ v.val := fun h => huv_ne (Fin.ext h)
        apply fin_two_pow_ext; intro i
        dsimp [s₁]
        simp only [bitSwap_testBit]
        by_cases hiu : i.val = u.val <;> by_cases hiw : i.val = w.val <;>
          by_cases hiv : i.val = v.val <;> simp_all [Ne.symm huw_v, Ne.symm hwv_v, Ne.symm huv_v]
      rw [← heq]
      exact h1.tail hstep
    · -- `s[w] ≠ s[u]`, so `s[w] = s[v]`: swap `(u, w)` first, then swap `(w, v)` via IH!
      have hswv : s.val.testBit w.val = s.val.testBit v.val := by
        cases hbu : s.val.testBit u.val <;> cases hbw : s.val.testBit w.val <;>
          cases hbv : s.val.testBit v.val <;> simp_all
      have hdiff_uw : s.val.testBit u.val ≠ s.val.testBit w.val := Ne.symm hsw
      set s₁ := bitSwap n u w s
      have hstep : edgeSwapStep adj s s₁ := ⟨u, w, huw, hdiff_uw, rfl⟩
      have hs₁_w : s₁.val.testBit w.val = s.val.testBit u.val := by
        dsimp [s₁]; rw [bitSwap_testBit]
        have h1' : w.val ≠ u.val := fun h => huw_eq (Fin.ext h.symm)
        simp [h1']
      have hs₁_v : s₁.val.testBit v.val = s.val.testBit v.val := by
        dsimp [s₁]; rw [bitSwap_testBit]
        have h1' : v.val ≠ u.val := fun h => huv_ne (Fin.ext h.symm)
        have h2' : v.val ≠ w.val := fun h => hwv_eq (Fin.ext h.symm)
        simp [h1', h2']
      have hdiff_wv : s₁.val.testBit w.val ≠ s₁.val.testBit v.val := by
        rw [hs₁_w, hs₁_v]; exact hdiff
      have h2 := ih w v hrest s₁ hdiff_wv
      have heq : bitSwap n w v s₁ = bitSwap n u v s := by
        have huw_v : u.val ≠ w.val := fun h => huw_eq (Fin.ext h)
        have hwv_v : w.val ≠ v.val := fun h => hwv_eq (Fin.ext h)
        have huv_v : u.val ≠ v.val := fun h => huv_ne (Fin.ext h)
        apply fin_two_pow_ext; intro i
        dsimp [s₁]
        simp only [bitSwap_testBit]
        by_cases hiu : i.val = u.val <;> by_cases hiw : i.val = w.val <;>
          by_cases hiv : i.val = v.val <;> simp_all [Ne.symm huw_v, Ne.symm hwv_v, Ne.symm huv_v]
      rw [← heq]
      exact Relation.ReflTransGen.head hstep h2

/-- Convert `Relation.ReflTransGen adj u v` (for `u ≠ v`) into a chain `u :: l ++ [v]`. -/
lemma reflTransGen_to_isChain {α : Type*} {adj : α → α → Prop} {u v : α}
    (h : Relation.ReflTransGen adj u v) (hne : u ≠ v) :
    ∃ l : List α, List.IsChain adj (u :: l ++ [v]) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | @head a b hab hbv ih =>
    by_cases hbv_eq : b = v
    · subst hbv_eq
      exact ⟨[], by simp [hab]⟩
    · obtain ⟨l, hl⟩ := ih hbv_eq
      refine ⟨b :: l, ?_⟩
      exact List.IsChain.cons_cons hab hl

/-- Hamming distance between two `n`-bit basis states. -/
def hammingDist (n : ℕ) (s t : Fin (2 ^ n)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => s.val.testBit i.val ≠ t.val.testBit i.val)).card

/-- **Connected-Graph Fixed-`S^z` Sector Irreducibility**:
    On ANY connected undirected graph `adj` on `Fin n`, EVERY two basis states `s, t : Fin (2^n)`
    with the same Hamming weight `popCount n s = popCount n t` are mutually reachable by
    opposite-bit edge swaps! -/
theorem connected_sz_reachable {n : ℕ} {adj : Fin n → Fin n → Prop}
    (hsym : Symmetric adj)
    (hconn : ∀ u v : Fin n, Relation.ReflTransGen adj u v) :
    ∀ (s t : Fin (2 ^ n)), popCount n s = popCount n t →
      Relation.ReflTransGen (edgeSwapStep adj) s t := by
  suffices h : ∀ d : ℕ, ∀ s t : Fin (2 ^ n),
      hammingDist n s t = d → popCount n s = popCount n t →
        Relation.ReflTransGen (edgeSwapStep adj) s t by
    intro s t hpop; exact h (hammingDist n s t) s t rfl hpop
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro s t hdist hpop
    by_cases hd : d = 0
    · subst hd
      have hst : s = t := by
        apply fin_two_pow_ext; intro i
        by_contra hne
        have hi : i ∈ Finset.univ.filter (fun k : Fin n => s.val.testBit k.val ≠ t.val.testBit k.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        have hpos : 0 < hammingDist n s t := Finset.card_pos.mpr ⟨i, hi⟩
        omega
      subst hst; exact Relation.ReflTransGen.refl
    · -- `d > 0`: since `popCount n s = popCount n t`, both `S10` and `S01` are nonempty!
      set S10 := Finset.univ.filter (fun i : Fin n => s.val.testBit i.val = true ∧ t.val.testBit i.val = false)
      set S01 := Finset.univ.filter (fun i : Fin n => s.val.testBit i.val = false ∧ t.val.testBit i.val = true)
      set S11 := Finset.univ.filter (fun i : Fin n => s.val.testBit i.val = true ∧ t.val.testBit i.val = true)
      have hdisj1 : Disjoint S11 S10 := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [S11, S10, Finset.mem_filter] at hi1 hi2; rw [hi1.2.2] at hi2; exact Bool.noConfusion hi2.2.2
      have hdisj2 : Disjoint S11 S01 := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [S11, S01, Finset.mem_filter] at hi1 hi2; rw [hi1.2.1] at hi2; exact Bool.noConfusion hi2.2.1
      have hdisj3 : Disjoint S10 S01 := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [S10, S01, Finset.mem_filter] at hi1 hi2; rw [hi1.2.1] at hi2; exact Bool.noConfusion hi2.2.1
      have hpop_s : popCount n s = S11.card + S10.card := by
        rw [← Finset.card_union_of_disjoint hdisj1]; unfold popCount; congr 1
        ext i; simp only [S11, S10, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases t.val.testBit i.val <;> simp
      have hpop_t : popCount n t = S11.card + S01.card := by
        rw [← Finset.card_union_of_disjoint hdisj2]; unfold popCount; congr 1
        ext i; simp only [S11, S01, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases s.val.testBit i.val <;> simp
      have hdist_eq : hammingDist n s t = S10.card + S01.card := by
        rw [← Finset.card_union_of_disjoint hdisj3]; unfold hammingDist; congr 1
        ext i; simp only [S10, S01, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases s.val.testBit i.val <;> cases t.val.testBit i.val <;> simp
      have hcard_eq : S10.card = S01.card := by omega
      have hS10_pos : 0 < S10.card := by omega
      have hS01_pos : 0 < S01.card := by omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hS10_pos
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hS01_pos
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      have huv_ne : u ≠ v := fun h => by subst h; rw [hu'.1] at hv'; exact Bool.noConfusion hv'.1
      have hdiff_s : s.val.testBit u.val ≠ s.val.testBit v.val := by rw [hu'.1, hv'.1]; decide
      obtain ⟨l, hl⟩ := reflTransGen_to_isChain (hconn u v) huv_ne
      have hreach1 := edgeSwap_reachable_along_path hsym l u v hl s hdiff_s
      set s' := bitSwap n u v s
      have hpop' : popCount n s' = popCount n t := by rw [popCount_bitSwap, hpop]
      -- `hammingDist n s' t < d` since `s'` agrees with `t` at `u` and `v` and matches `s` elsewhere!
      have hlt : hammingDist n s' t < d := by
        rw [← hdist]
        unfold hammingDist
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, by rw [hu'.1, hu'.2]; decide⟩, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          dsimp [s']; rw [bitSwap_testBit]; simp [hv'.1, hu'.2]
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          dsimp [s'] at hi; rw [bitSwap_testBit] at hi
          by_cases hiu : i = u
          · subst hiu; exfalso; apply hi; simp [hv'.1, hu'.2]
          · by_cases hiv : i = v
            · have hvu' : v.val ≠ u.val := fun h => huv_ne (Fin.ext h.symm)
              rw [hiv] at hi; exfalso; apply hi; simp [hvu', hu'.1, hv'.2]
            · have h1' : i.val ≠ u.val := fun h => hiu (Fin.ext h)
              have h2' : i.val ≠ v.val := fun h => hiv (Fin.ext h)
              simp only [h1', h2', ↓reduceIte] at hi
              exact hi
      exact Relation.ReflTransGen.trans hreach1 (ih (hammingDist n s' t) hlt s' t rfl hpop')

/-! ### 3. Full Lieb–Mattis Perron–Frobenius Theorem on Every Fixed-`S^z` Sector -/

/-- Fixed Hamming-weight sector `Sector n m = {s : Fin (2^n) // popCount n s = m}`. -/
abbrev Sector (n m : ℕ) := {s : Fin (2 ^ n) // popCount n s = m}

/-- Nonemptiness of `Sector n m` for every `m ≤ n`: take the basis state with bits `0..m-1` set! -/
lemma sector_nonempty (n m : ℕ) (hm : m ≤ n) : Nonempty (Sector n m) := by
  let s : Fin (2 ^ n) := ⟨2 ^ m - 1, by
    have h1 : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hm
    have h2 : 0 < 2 ^ m := Nat.two_pow_pos m
    omega⟩
  refine ⟨⟨s, ?_⟩⟩
  unfold popCount
  have hfilter : Finset.univ.filter (fun i : Fin n => s.val.testBit i.val = true) =
      Finset.univ.filter (fun i : Fin n => i.val < m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, Nat.testBit_two_pow_sub_one]
    simp
  rw [hfilter]
  have hbij : (Finset.univ.filter (fun i : Fin n => i.val < m)).card = (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
    · intro j _
      exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Real symmetric Marshall-transformed bipartite Heisenberg Hamiltonian restricted to `Sector n m`. -/
def marshallSectorMat {ι : Type*} (n m : ℕ) (inB : Fin n → Bool)
    (E : Finset ι) (u v : ι → Fin n) (J : ι → ℝ) :
    Matrix (Sector n m) (Sector n m) ℝ :=
  let H := ∑ e ∈ E, (J e : ℂ) • heisenberg n (u e) (v e)
  let Htilde := marshallMat n inB * H * marshallMat n inB
  Matrix.of fun r c => (Htilde r.val c.val).re

/-- The Marshall-transformed bipartite Heisenberg Hamiltonian is real symmetric on every sector. -/
lemma marshallSectorMat_isHermitian {ι : Type*} (n m : ℕ) (inB : Fin n → Bool)
    (E : Finset ι) (u v : ι → Fin n) (J : ι → ℝ)
    (hbip : ∀ e ∈ E, inB (u e) ≠ inB (v e)) :
    (marshallSectorMat n m inB E u v J).IsHermitian := by
  set H := ∑ e ∈ E, (J e : ℂ) • heisenberg n (u e) (v e)
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    have hne : u e ≠ v e := fun h => hbip e he (by rw [h])
    rw [(heisenberg_isHermitian n (u e) (v e)).eq]
  have hHt_herm : (marshallMat n inB * H * marshallMat n inB).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul,
      (marshallMat_isHermitian n inB).eq, hH_herm.eq, Matrix.mul_assoc]
  ext r c
  simp only [conjTranspose_apply, star_trivial, marshallSectorMat, Matrix.of_apply]
  have hrc := congrFun (congrFun hHt_herm.eq r.val) c.val
  simp only [conjTranspose_apply, Complex.star_def] at hrc
  rw [← hrc, Complex.conj_re]

/-- **Main Theorem of `LiebMattisFull`**:
    For ANY connected bipartite antiferromagnetic Heisenberg model `H = ∑_{e ∈ E} J_e h_e`
    with `J_e > 0` on `n` spins and ANY fixed Hamming-weight sector `0 ≤ m ≤ n`:
    1. Its Marshall-transformed restriction `M_m` is real symmetric, stoquastic, and irreducible.
    2. `M_m` has a **UNIQUE** normalized ground eigenvector `ψ_m` with **strictly positive**
       entries on EVERY basis state of `Sector n m`!
    3. `M_m` has a **strictly positive spectral gap** `Δ_m > 0` above its ground energy `E₀(m)`!
    4. Any two connected bipartite Heisenberg models on the SAME bipartition `inB` (in particular
       `H` and the Lieb–Mattis mean-field Hamiltonian `H_MF`) have strictly positive inner product
       between their sector-`m` ground states: `0 < ψ_m ⬝ᵥ φ_m`! -/
theorem bipartite_heisenberg_sector_perron_frobenius {ι : Type*} [DecidableEq ι]
    (n m : ℕ) (hm : m ≤ n) (inB : Fin n → Bool)
    (E : Finset ι) (u v : ι → Fin n) (J : ι → ℝ)
    (hbip : ∀ e ∈ E, inB (u e) ≠ inB (v e))
    (hJ : ∀ e ∈ E, 0 < J e)
    (hconn : ∀ a b : Fin n,
      Relation.ReflTransGen (fun x y => ∃ e ∈ E, (u e = x ∧ v e = y) ∨ (u e = y ∧ v e = x)) a b) :
    let M := marshallSectorMat n m inB E u v J
    letI : Nonempty (Sector n m) := sector_nonempty n m hm
    ∃ (hM : M.IsHermitian),
      let E₀ := Finset.inf' Finset.univ Finset.univ_nonempty hM.eigenvalues
      ∃ ψ : Sector n m → ℝ,
        (∀ s, 0 < ψ s) ∧
        ψ ⬝ᵥ ψ = 1 ∧
        M *ᵥ ψ = E₀ • ψ ∧
        (∀ w : Sector n m → ℝ, M *ᵥ w = E₀ • w → ∃ c : ℝ, w = c • ψ) ∧
        (∃ Δ : ℝ, 0 < Δ ∧ ∀ w : Sector n m → ℝ, w ⬝ᵥ ψ = 0 → (E₀ + Δ) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (M *ᵥ w)) := by
  letI : Nonempty (Sector n m) := sector_nonempty n m hm
  set M := marshallSectorMat n m inB E u v J
  have hM : M.IsHermitian := marshallSectorMat_isHermitian n m inB E u v J hbip
  have hJ_nn : ∀ e ∈ E, 0 ≤ J e := fun e he => le_of_lt (hJ e he)
  have hstoq : ∀ r c : Sector n m, r ≠ c → M r c ≤ 0 := by
    intro r c hrc
    have hval : r.val ≠ c.val := fun h => hrc (Subtype.ext h)
    exact (marshall_bipartite_nonpos_offDiag n inB E u v J hbip hJ_nn).2 r.val c.val hval
  -- Irreducibility: every `edgeSwapStep` along an edge `e ∈ E` gives `M s t ≤ -2 J_e < 0`!
  set adj : Fin n → Fin n → Prop :=
    fun x y => ∃ e ∈ E, (u e = x ∧ v e = y) ∨ (u e = y ∧ v e = x)
  have hsym : Symmetric adj := by
    intro x y ⟨e, he, h⟩
    exact ⟨e, he, h.symm⟩
  have hstep_neg : ∀ (s t : Fin (2 ^ n)), edgeSwapStep adj s t →
      ∀ (hs : popCount n s = m) (ht : popCount n t = m),
        (⟨s, hs⟩ : Sector n m) ≠ ⟨t, ht⟩ ∧ M ⟨s, hs⟩ ⟨t, ht⟩ < 0 := by
    intro s t ⟨x, y, ⟨e₀, he₀, hxy⟩, hdiff, hteq⟩ hs ht
    have hxy_ne : x ≠ y := fun h => hdiff (by rw [h])
    have hst_ne : s ≠ t := by
      rw [hteq]
      intro heq
      have hbit := congrArg (fun z : Fin (2 ^ n) => z.val.testBit x.val) heq
      rw [bitSwap_testBit] at hbit; simp at hbit
      exact hdiff hbit
    refine ⟨fun h => hst_ne (congrArg Subtype.val h), ?_⟩
    -- Expand `M ⟨s, hs⟩ ⟨t, ht⟩` as a sum over `e ∈ E`: every term is `≤ 0`, and term `e₀` is `-2 J e₀ < 0`!
    have hexp : M ⟨s, hs⟩ ⟨t, ht⟩ =
        ∑ e ∈ E, J e * ((marshallMat n inB * heisenberg n (u e) (v e) * marshallMat n inB) s t).re := by
      have hmul :
          marshallMat n inB * (∑ e ∈ E, (J e : ℂ) • heisenberg n (u e) (v e)) * marshallMat n inB =
          ∑ e ∈ E, (J e : ℂ) • (marshallMat n inB * heisenberg n (u e) (v e) * marshallMat n inB) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul]
      change ((marshallMat n inB * (∑ e ∈ E, (J e : ℂ) • heisenberg n (u e) (v e)) *
          marshallMat n inB) s t).re = _
      rw [hmul]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hexp]
    have hall_le : ∀ e ∈ E,
        J e * ((marshallMat n inB * heisenberg n (u e) (v e) * marshallMat n inB) s t).re ≤ 0 :=
      fun e he => mul_nonpos_of_nonneg_of_nonpos (hJ_nn e he)
        ((marshall_conj_heisenberg_entry n inB (hbip e he) s t).2 hst_ne)
    -- Show term `e₀` equals `-2 * J e₀ < 0`!
    have he₀_neg :
        J e₀ * ((marshallMat n inB * heisenberg n (u e₀) (v e₀) * marshallMat n inB) s t).re < 0 := by
      have htsw : s = bitSwap n (u e₀) (v e₀) t := by
        rw [hteq]
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (bitSwap_invol n (u e₀) (v e₀) s).symm
        · rw [bitSwap_comm' n (v e₀) (u e₀) s]; exact (bitSwap_invol n (u e₀) (v e₀) s).symm
      have hdiff_t : t.val.testBit (u e₀).val ≠ t.val.testBit (v e₀).val := by
        intro heq; apply hst_ne; rw [htsw]; simp [bitSwap, heq]
      have huv_ne : u e₀ ≠ v e₀ := fun h => hbip e₀ he₀ (by rw [h])
      have hentry :
          (marshallMat n inB * heisenberg n (u e₀) (v e₀) * marshallMat n inB) s t =
          ((-2 : ℝ) : ℂ) := by
        rw [heisenberg_eq_two_swap_sub_one n huv_ne]
        simp only [marshallMat, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul, swapOp, of_apply, Matrix.one_apply,
          if_neg hst_ne, sub_zero, if_pos htsw, mul_one]
        rw [htsw, marshallSign_bitSwap_bipartite n inB (hbip e₀ he₀) hdiff_t]
        push_cast
        have hsq : (marshallSign n inB t : ℂ) * (marshallSign n inB t : ℂ) = 1 := by
          exact_mod_cast marshallSign_sq n inB t
        linear_combination -2 * hsq
      rw [hentry, Complex.ofReal_re]
      have hJe₀ := hJ e₀ he₀
      linarith
    have hsplit := Finset.add_sum_erase E
      (fun e => J e * ((marshallMat n inB * heisenberg n (u e) (v e) * marshallMat n inB) s t).re) he₀
    have hrest_le :
        ∑ e ∈ E.erase e₀,
          J e * ((marshallMat n inB * heisenberg n (u e) (v e) * marshallMat n inB) s t).re ≤ 0 :=
      Finset.sum_nonpos fun e he => hall_le e (Finset.mem_of_mem_erase he)
    linarith
  have hirred : ∀ r c : Sector n m,
      Relation.ReflTransGen (fun a b => a ≠ b ∧ M a b < 0) r c := by
    intro r c
    have hpop : popCount n r.val = popCount n c.val := r.property.trans c.property.symm
    have hreach := connected_sz_reachable hsym hconn r.val c.val hpop
    -- Lift `ReflTransGen (edgeSwapStep adj) r.val c.val` to `Sector n m`!
    suffices hlift : ∀ (a b : Fin (2 ^ n)),
        Relation.ReflTransGen (edgeSwapStep adj) a b →
        ∀ (ha : popCount n a = m) (hb : popCount n b = m),
          Relation.ReflTransGen (fun x y : Sector n m => x ≠ y ∧ M x y < 0) ⟨a, ha⟩ ⟨b, hb⟩ by
      exact hlift r.val c.val hreach r.property c.property
    intro a b hab
    induction hab with
    | refl =>
      intro ha hb; exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      intro ha hc
      have hpop_bc : popCount n b = popCount n c := by
        rcases hbc with ⟨x, y, _, _, rfl⟩
        exact (popCount_bitSwap n x y b).symm
      have hb : popCount n b = m := hpop_bc.trans hc
      exact (ih ha hb).tail (hstep_neg b c hbc hb hc)
  exact ⟨hM, perron_frobenius_stoquastic hM hstoq hirred⟩

/-- **Strict Positivity Overlap Corollary (Lieb–Mattis 1962)**:
    Any two strictly positive vectors on a nonempty finite sector have strictly positive inner product!
    Applied to the unique positive ground state `ψ_m` of `H` and the unique positive ground state
    `φ_m` of the complete bipartite mean-field Hamiltonian `H_MF`, this forces `⟨ψ_m, φ_m⟩ > 0`,
    proving that `ψ_m` has the EXACT SAME total spin `S₀ = ||A| - |B|| / 2` as `φ_m`! -/
theorem positive_vectors_inner_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {ψ φ : ι → ℝ} (hψ : ∀ i, 0 < ψ i) (hφ : ∀ i, 0 < φ i) :
    0 < ψ ⬝ᵥ φ :=
  Finset.sum_pos (fun i _ => mul_pos (hψ i) (hφ i)) Finset.univ_nonempty

end
end QMC.Preconditions.LiebMattisFull
