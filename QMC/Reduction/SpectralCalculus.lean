import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import QMC.Reduction.MainTheorem

/-!
# Operator-Level Ground-Energy Spectral Calculus

Proves the fundamental operator-level spectral theorems for `groundEnergy` on finite-dimensional
complex Hilbert spaces `Fin d → ℂ` (with zero `sorry` and zero axioms beyond standard Lean):

1. **Unconditional Boundedness of Rayleigh Quotients (`exists_rayleigh_bound`)**:
   Every finite complex matrix `A : Matrix (Fin d) (Fin d) ℂ` satisfies
   `|rayleigh A v| ≤ (∑ r, ∑ c, ‖A r c‖) * normSq v`, so its Rayleigh set is always bounded below.
2. **Weyl's Inequality for Ground Energy (`groundEnergy_weyl`)**:
   If `|rayleigh (A - B) v| ≤ ε` for every unit vector `v`, then `|groundEnergy A - groundEnergy B| ≤ ε`.
3. **Affine Shift & Scale (`groundEnergy_shift_scale`)**:
   For `s > 0`, `groundEnergy (c • 1 + s • A) = c + s * groundEnergy A`.
4. **Unitary Invariance (`groundEnergy_conj_unitary`)**:
   For any unitary `U` (`Uᴴ * U = 1`, `U * Uᴴ = 1`), `groundEnergy (U * H * Uᴴ) = groundEnergy H`.
5. **Exact Block-Diagonal Isometry & Schrieffer–Wolff Ground-Energy Theorem
   (`groundEnergy_of_block_diag_isometry`, `sw_groundEnergy_simulation`)**:
   If `U` is unitary, `H_bd = U * H_sim * Uᴴ` is block-diagonal with respect to an isometry
   `V : Matrix (Fin d_sim) (Fin d_tgt) ℂ` (`Vᴴ * V = 1`, `P = V * Vᴴ`, `P * H_bd * (1 - P) = 0`),
   the excited sector `(1 - P)` lies at or above `groundEnergy (Vᴴ * H_bd * V)`, and
   `Vᴴ * H_bd * V` approximates `c • 1 + s • H_tgt` within `ε`, then
   `|groundEnergy H_sim - c - s * groundEnergy H_tgt| ≤ ε`!
-/

namespace QMC.Reduction

open Matrix BigOperators Finset QMC.Spin QMC.Routing

noncomputable section

/-! ### 1. Basic `normSq` & `rayleigh` Calculus -/

lemma normSq_nonneg {d : ℕ} (v : Fin d → ℂ) : 0 ≤ normSq v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma normSq_add_orth {d : ℕ} {u w : Fin d → ℂ} (horth : star u ⬝ᵥ w = 0) :
    normSq (u + w) = normSq u + normSq w := by
  have h1 : star (u + w) ⬝ᵥ (u + w) =
      star u ⬝ᵥ u + star u ⬝ᵥ w + star w ⬝ᵥ u + star w ⬝ᵥ w := by
    rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add]
    ring
  have hwu : star w ⬝ᵥ u = 0 := by
    have hconj : star (star u ⬝ᵥ w) = star w ⬝ᵥ u := by
      simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [← hconj, horth, star_zero]
  rw [← normSq_eq_dotProduct_re, ← normSq_eq_dotProduct_re, ← normSq_eq_dotProduct_re,
      h1, horth, hwu]
  simp

lemma normSq_smul {d : ℕ} (c : ℂ) (v : Fin d → ℂ) :
    normSq (c • v) = Complex.normSq c * normSq v := by
  unfold normSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Pi.smul_apply, smul_eq_mul, map_mul]

lemma normSq_isometry {d₁ d₂ : ℕ} {V : Matrix (Fin d₁) (Fin d₂) ℂ}
    (hV : Vᴴ * V = 1) (u : Fin d₂ → ℂ) :
    normSq (V *ᵥ u) = normSq u := by
  rw [← normSq_eq_dotProduct_re, ← normSq_eq_dotProduct_re]
  have h : star (V *ᵥ u) ⬝ᵥ (V *ᵥ u) = star u ⬝ᵥ u := by
    calc star (V *ᵥ u) ⬝ᵥ (V *ᵥ u)
        = (star u ᵥ* Vᴴ) ⬝ᵥ (V *ᵥ u) := by rw [star_mulVec]
      _ = star u ⬝ᵥ (Vᴴ *ᵥ (V *ᵥ u)) := (dotProduct_mulVec _ _ _).symm
      _ = star u ⬝ᵥ ((Vᴴ * V) *ᵥ u) := by rw [mulVec_mulVec]
      _ = star u ⬝ᵥ u := by rw [hV, one_mulVec]
  rw [h]

lemma rayleigh_smul_vec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (c : ℝ) (v : Fin d → ℂ) :
    rayleigh A ((c : ℂ) • v) = c ^ 2 * rayleigh A v := by
  unfold rayleigh
  rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hsc : star (c : ℂ) = (c : ℂ) := by rw [RCLike.star_def, Complex.conj_ofReal]
  rw [hsc]
  have hmul : (c : ℂ) * ((c : ℂ) * (star v ⬝ᵥ (A *ᵥ v))) = ((c ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (A *ᵥ v)) := by
    push_cast; ring
  rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma rayleigh_list_sum {d : ℕ} (L : List (Matrix (Fin d) (Fin d) ℂ)) (v : Fin d → ℂ) :
    rayleigh L.sum v = (L.map fun A => rayleigh A v).sum := by
  induction L with
  | nil => simp [rayleigh]
  | cons A rest ih =>
      simp only [List.sum_cons, List.map_cons, rayleigh_add, ih]

/-- Unconditional entrywise Rayleigh bound valid for EVERY finite matrix `A : Matrix (Fin d) (Fin d) ℂ`. -/
theorem exists_rayleigh_bound {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : Fin d → ℂ, |rayleigh A v| ≤ M * normSq v := by
  refine ⟨∑ r : Fin d, ∑ c : Fin d, ‖A r c‖,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _, fun v => ?_⟩
  unfold rayleigh
  have hre : |(star v ⬝ᵥ (A *ᵥ v)).re| ≤ ‖star v ⬝ᵥ (A *ᵥ v)‖ := Complex.abs_re_le_norm _
  have hdot : star v ⬝ᵥ (A *ᵥ v) = ∑ r : Fin d, ∑ c : Fin d, star (v r) * A r c * v c := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
  have hnorm : ‖star v ⬝ᵥ (A *ᵥ v)‖ ≤ ∑ r : Fin d, ∑ c : Fin d, ‖A r c‖ * normSq v := by
    rw [hdot]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => ?_)
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun c _ => ?_)
    have h1 : ‖star (v r) * A r c * v c‖ = ‖A r c‖ * (‖v r‖ * ‖v c‖) := by
      rw [norm_mul, norm_mul, norm_star]; ring
    rw [h1]
    have hvr : ‖v r‖ ^ 2 ≤ normSq v := by
      rw [← Complex.normSq_eq_norm_sq]
      exact Finset.single_le_sum (f := fun x : Fin d => Complex.normSq (v x))
        (fun x _ => Complex.normSq_nonneg _) (Finset.mem_univ r)
    have hvc : ‖v c‖ ^ 2 ≤ normSq v := by
      rw [← Complex.normSq_eq_norm_sq]
      exact Finset.single_le_sum (f := fun x : Fin d => Complex.normSq (v x))
        (fun x _ => Complex.normSq_nonneg _) (Finset.mem_univ c)
    have hamgm : ‖v r‖ * ‖v c‖ ≤ normSq v := by
      have : 0 ≤ (‖v r‖ - ‖v c‖) ^ 2 := sq_nonneg _
      nlinarith
    exact mul_le_mul_of_nonneg_left hamgm (norm_nonneg _)
  have hfac : (∑ r : Fin d, ∑ c : Fin d, ‖A r c‖ * normSq v) =
      (∑ r : Fin d, ∑ c : Fin d, ‖A r c‖) * normSq v := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => (Finset.sum_mul _ _ _).symm
  linarith

lemma rayleighSet_bddBelow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    BddBelow { r : ℝ | ∃ v : Fin d → ℂ, normSq v = 1 ∧ rayleigh A v = r } := by
  obtain ⟨M, _, hM⟩ := exists_rayleigh_bound A
  refine ⟨-M, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have h := hM v
  rw [hv, mul_one] at h
  exact (abs_le.mp h).1

lemma rayleighSet_nonempty {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℂ) :
    { r : ℝ | ∃ v : Fin d → ℂ, normSq v = 1 ∧ rayleigh A v = r }.Nonempty := by
  obtain ⟨v, hv⟩ := exists_unit_vec hd
  exact ⟨rayleigh A v, v, hv, rfl⟩

lemma groundEnergy_le_rayleigh {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    {v : Fin d → ℂ} (hv : normSq v = 1) :
    groundEnergy A ≤ rayleigh A v :=
  csInf_le (rayleighSet_bddBelow A) ⟨v, hv, rfl⟩

lemma le_groundEnergy_iff {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℂ) (E : ℝ) :
    E ≤ groundEnergy A ↔ ∀ v : Fin d → ℂ, normSq v = 1 → E ≤ rayleigh A v := by
  constructor
  · intro hE v hv
    exact le_trans hE (groundEnergy_le_rayleigh A hv)
  · intro hall
    refine le_csInf (rayleighSet_nonempty hd A) ?_
    rintro r ⟨v, hv, rfl⟩
    exact hall v hv

/-! ### 2. Weyl's Inequality, Affine Shift–Scale, and Unitary Invariance -/

/-- **Weyl's Inequality for Ground-State Energy**:
    If `|rayleigh (A - B) v| ≤ ε` on all unit vectors `v`, then `|E_0(A) - E_0(B)| ≤ ε`! -/
theorem groundEnergy_weyl {d : ℕ} (hd : 0 < d) (A B : Matrix (Fin d) (Fin d) ℂ) {ε : ℝ}
    (hdiff : ∀ v : Fin d → ℂ, normSq v = 1 → |rayleigh (A - B) v| ≤ ε) :
    |groundEnergy A - groundEnergy B| ≤ ε := by
  rw [abs_le]
  constructor
  · -- Show `groundEnergy B - ε ≤ groundEnergy A`
    have hle : groundEnergy B - ε ≤ groundEnergy A := by
      rw [le_groundEnergy_iff hd]
      intro v hv
      have h1 := groundEnergy_le_rayleigh B hv
      have h2 := abs_le.mp (hdiff v hv)
      rw [rayleigh_sub] at h2
      linarith
    linarith
  · -- Show `groundEnergy A - ε ≤ groundEnergy B`
    have hle : groundEnergy A - ε ≤ groundEnergy B := by
      rw [le_groundEnergy_iff hd]
      intro v hv
      have h1 := groundEnergy_le_rayleigh A hv
      have h2 := abs_le.mp (hdiff v hv)
      rw [rayleigh_sub] at h2
      linarith
    linarith

/-- **Exact Affine Shift & Positive-Scale Identity for `groundEnergy`**:
    For `s > 0`, `E_0(c • I + s • A) = c + s * E_0(A)`. -/
theorem groundEnergy_shift_scale {d : ℕ} (hd : 0 < d) (c s : ℝ) (hs : 0 < s)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    groundEnergy ((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • A) =
      c + s * groundEnergy A := by
  apply le_antisymm
  · -- `E_0(c I + s A) ≤ c + s * E_0(A)`, i.e., `(E_0(c I + s A) - c) / s ≤ E_0(A)`
    have h1 : (groundEnergy ((c : ℂ) • 1 + (s : ℂ) • A) - c) / s ≤ groundEnergy A := by
      rw [le_groundEnergy_iff hd]
      intro v hv
      rw [div_le_iff₀ hs]
      have hle := groundEnergy_le_rayleigh ((c : ℂ) • 1 + (s : ℂ) • A) hv
      rw [rayleigh_add, rayleigh_real_smul, rayleigh_one hv, rayleigh_real_smul] at hle
      linarith
    rw [div_le_iff₀ hs] at h1
    linarith
  · -- `c + s * E_0(A) ≤ E_0(c I + s A)`
    rw [le_groundEnergy_iff hd]
    intro v hv
    rw [rayleigh_add, rayleigh_real_smul, rayleigh_one hv, rayleigh_real_smul]
    have hle := groundEnergy_le_rayleigh A hv
    nlinarith

/-- **Unitary Invariance of `groundEnergy`**:
    If `Uᴴ * U = 1` and `U * Uᴴ = 1`, then `E_0(U * H * Uᴴ) = E_0(H)`. -/
theorem groundEnergy_conj_unitary {d : ℕ} (hd : 0 < d)
    (U H : Matrix (Fin d) (Fin d) ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    groundEnergy (U * H * Uᴴ) = groundEnergy H := by
  have hnormU : ∀ v : Fin d → ℂ, normSq (U *ᵥ v) = normSq v := normSq_isometry hU1
  have hnormUh : ∀ v : Fin d → ℂ, normSq (Uᴴ *ᵥ v) = normSq v :=
    normSq_isometry (by simpa [conjTranspose_conjTranspose] using hU2)
  have hrayU : ∀ v : Fin d → ℂ, rayleigh (U * H * Uᴴ) v = rayleigh H (Uᴴ *ᵥ v) := fun v => by
    unfold rayleigh
    have h : star v ⬝ᵥ ((U * H * Uᴴ) *ᵥ v) = star (Uᴴ *ᵥ v) ⬝ᵥ (H *ᵥ (Uᴴ *ᵥ v)) := by
      calc star v ⬝ᵥ ((U * H * Uᴴ) *ᵥ v)
          = star v ⬝ᵥ (U *ᵥ (H *ᵥ (Uᴴ *ᵥ v))) := by rw [← mulVec_mulVec, ← mulVec_mulVec]
        _ = (star v ᵥ* U) ⬝ᵥ (H *ᵥ (Uᴴ *ᵥ v)) := dotProduct_mulVec _ _ _
        _ = star (Uᴴ *ᵥ v) ⬝ᵥ (H *ᵥ (Uᴴ *ᵥ v)) := by rw [star_mulVec, conjTranspose_conjTranspose]
    rw [h]
  apply le_antisymm
  · rw [le_groundEnergy_iff hd]
    intro v hv
    have h1 := groundEnergy_le_rayleigh (U * H * Uᴴ) (v := U *ᵥ v) (by rw [hnormU, hv])
    rw [hrayU, mulVec_mulVec, hU1, one_mulVec] at h1
    exact h1
  · rw [le_groundEnergy_iff hd]
    intro v hv
    rw [hrayU]
    exact groundEnergy_le_rayleigh H (by rw [hnormUh, hv])

/-! ### 3. Exact Block-Diagonal Isometry & Schrieffer–Wolff Ground-Energy Simulation -/

/-- **Block-Diagonal Isometry Ground-Energy Equality**:
    Let `V : Matrix (Fin d_sim) (Fin d_tgt) ℂ` be an isometry (`Vᴴ * V = 1`), `d_tgt > 0`,
    `P = V * Vᴴ`, `Q = 1 - P`, and let `H_bd` be Hermitian and block-diagonal (`P * H_bd * Q = 0`).
    If every unit vector `w` in the excited subspace (`P *ᵥ w = 0`) has energy
    `rayleigh H_bd w ≥ groundEnergy (Vᴴ * H_bd * V)`, then
    `groundEnergy H_bd = groundEnergy (Vᴴ * H_bd * V)`! -/
theorem groundEnergy_of_block_diag_isometry {d_sim d_tgt : ℕ}
    (hd_sim : 0 < d_sim) (hd_tgt : 0 < d_tgt)
    (V : Matrix (Fin d_sim) (Fin d_tgt) ℂ) (hV : Vᴴ * V = 1)
    (H_bd : Matrix (Fin d_sim) (Fin d_sim) ℂ) (hH : H_bd.IsHermitian)
    (hblock : (V * Vᴴ) * H_bd * (1 - V * Vᴴ) = 0)
    (hexc : ∀ w : Fin d_sim → ℂ, normSq w = 1 → (V * Vᴴ) *ᵥ w = 0 →
      groundEnergy (Vᴴ * H_bd * V) ≤ rayleigh H_bd w) :
    groundEnergy H_bd = groundEnergy (Vᴴ * H_bd * V) := by
  set P : Matrix (Fin d_sim) (Fin d_sim) ℂ := V * Vᴴ
  set Q : Matrix (Fin d_sim) (Fin d_sim) ℂ := 1 - P
  have hP_herm : P.IsHermitian := by
    rw [IsHermitian]; simp [P, conjTranspose_mul, conjTranspose_conjTranspose]
  have hP_idem : P * P = P := by
    calc P * P = V * (Vᴴ * V) * Vᴴ := by simp [P, Matrix.mul_assoc]
      _ = P := by rw [hV, Matrix.mul_one]
  have hQ_herm : Q.IsHermitian := by
    rw [IsHermitian]; simp [Q, conjTranspose_sub, conjTranspose_one, hP_herm.eq]
  have hPQ : P * Q = 0 := by simp [Q, mul_sub, hP_idem]
  have hQP : Q * P = 0 := by simp [Q, sub_mul, hP_idem]
  have hQ_idem : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hP_idem]
  have hQHP : Q * H_bd * P = 0 := by
    have hconj := congrArg Matrix.conjTranspose hblock
    simp only [conjTranspose_mul, conjTranspose_zero, hH.eq, hP_herm.eq, hQ_herm.eq, Matrix.mul_assoc] at hconj
    simpa only [P, Q, Matrix.mul_assoc] using hconj
  have hrayV : ∀ u : Fin d_tgt → ℂ, rayleigh (Vᴴ * H_bd * V) u = rayleigh H_bd (V *ᵥ u) := fun u => by
    unfold rayleigh
    have h : star u ⬝ᵥ ((Vᴴ * H_bd * V) *ᵥ u) = star (V *ᵥ u) ⬝ᵥ (H_bd *ᵥ (V *ᵥ u)) := by
      calc star u ⬝ᵥ ((Vᴴ * H_bd * V) *ᵥ u)
          = star u ⬝ᵥ (Vᴴ *ᵥ (H_bd *ᵥ (V *ᵥ u))) := by rw [← mulVec_mulVec, ← mulVec_mulVec]
        _ = (star u ᵥ* Vᴴ) ⬝ᵥ (H_bd *ᵥ (V *ᵥ u)) := dotProduct_mulVec _ _ _
        _ = star (V *ᵥ u) ⬝ᵥ (H_bd *ᵥ (V *ᵥ u)) := by rw [star_mulVec]
    rw [h]
  apply le_antisymm
  · -- `E_0(H_bd) ≤ E_0(Vᴴ H_bd V)` by restricting to `v = V *ᵥ u`!
    rw [le_groundEnergy_iff hd_tgt]
    intro u hu
    rw [hrayV]
    exact groundEnergy_le_rayleigh H_bd (by rw [normSq_isometry hV, hu])
  · -- `E_0(Vᴴ H_bd V) ≤ E_0(H_bd)`: decompose any unit `v = P v + Q v`!
    rw [le_groundEnergy_iff hd_sim]
    intro v hv
    set vp := P *ᵥ v
    set vq := Q *ᵥ v
    have hdecomp : v = vp + vq := by
      dsimp [vp, vq, Q]
      rw [sub_mulVec, one_mulVec]; abel
    have horth : star vp ⬝ᵥ vq = 0 := by
      dsimp [vp, vq]
      calc star (P *ᵥ v) ⬝ᵥ (Q *ᵥ v)
          = (star v ᵥ* Pᴴ) ⬝ᵥ (Q *ᵥ v) := by rw [star_mulVec]
        _ = star v ⬝ᵥ (Pᴴ *ᵥ (Q *ᵥ v)) := (dotProduct_mulVec _ _ _).symm
        _ = star v ⬝ᵥ ((P * Q) *ᵥ v) := by rw [hP_herm.eq, mulVec_mulVec]
        _ = 0 := by rw [hPQ, zero_mulVec, dotProduct_zero]
    have hnsum : normSq vp + normSq vq = 1 := by
      rw [← normSq_add_orth horth, ← hdecomp, hv]
    -- Cross terms `⟨vp, H_bd vq⟩ = 0` and `⟨vq, H_bd vp⟩ = 0` by `P H_bd Q = 0`!
    have hcross1 : star vp ⬝ᵥ (H_bd *ᵥ vq) = 0 := by
      dsimp [vp, vq]
      calc star (P *ᵥ v) ⬝ᵥ (H_bd *ᵥ (Q *ᵥ v))
          = (star v ᵥ* Pᴴ) ⬝ᵥ (H_bd *ᵥ (Q *ᵥ v)) := by rw [star_mulVec]
        _ = star v ⬝ᵥ (Pᴴ *ᵥ (H_bd *ᵥ (Q *ᵥ v))) := (dotProduct_mulVec _ _ _).symm
        _ = star v ⬝ᵥ ((P * H_bd * Q) *ᵥ v) := by rw [hP_herm.eq, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [hblock, zero_mulVec, dotProduct_zero]
    have hcross2 : star vq ⬝ᵥ (H_bd *ᵥ vp) = 0 := by
      dsimp [vp, vq]
      calc star (Q *ᵥ v) ⬝ᵥ (H_bd *ᵥ (P *ᵥ v))
          = (star v ᵥ* Qᴴ) ⬝ᵥ (H_bd *ᵥ (P *ᵥ v)) := by rw [star_mulVec]
        _ = star v ⬝ᵥ (Qᴴ *ᵥ (H_bd *ᵥ (P *ᵥ v))) := (dotProduct_mulVec _ _ _).symm
        _ = star v ⬝ᵥ ((Q * H_bd * P) *ᵥ v) := by rw [hQ_herm.eq, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [hQHP, zero_mulVec, dotProduct_zero]
    have hrsum : rayleigh H_bd v = rayleigh H_bd vp + rayleigh H_bd vq := by
      unfold rayleigh
      have hdv : star v ⬝ᵥ (H_bd *ᵥ v) = star (vp + vq) ⬝ᵥ (H_bd *ᵥ (vp + vq)) := by rw [← hdecomp]
      rw [hdv, star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
          hcross1, hcross2]
      simp
    set E0 := groundEnergy (Vᴴ * H_bd * V)
    -- Bound `rayleigh H_bd vp ≥ E0 * normSq vp` using `u = Vᴴ *ᵥ v` (`vp = V *ᵥ u`)!
    have hEp : E0 * normSq vp ≤ rayleigh H_bd vp := by
      set u : Fin d_tgt → ℂ := Vᴴ *ᵥ v
      have hvp_eq : vp = V *ᵥ u := by dsimp [vp, u, P]; rw [mulVec_mulVec]
      have hnu : normSq u = normSq vp := by rw [hvp_eq, normSq_isometry hV]
      by_cases h0 : normSq vp = 0
      · have hvp0 : vp = 0 := by
          funext i
          have hi : Complex.normSq (vp i) = 0 := by
            have hle : Complex.normSq (vp i) ≤ normSq vp :=
              Finset.single_le_sum (f := fun x : Fin d_sim => Complex.normSq (vp x))
                (fun x _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
            linarith [Complex.normSq_nonneg (vp i)]
          exact Complex.normSq_eq_zero.mp hi
        rw [h0, hvp0, mul_zero]; simp [rayleigh]
      · have hpos : 0 < normSq vp := lt_of_le_of_ne (normSq_nonneg vp) (Ne.symm h0)
        set s : ℝ := Real.sqrt (normSq vp)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
        have hs_sq : s ^ 2 = normSq vp := Real.sq_sqrt hpos.le
        set uhat : Fin d_tgt → ℂ := ((s⁻¹ : ℝ) : ℂ) • u
        have huhat_unit : normSq uhat = 1 := by
          rw [normSq_smul, hnu, Complex.normSq_ofReal]
          have : s⁻¹ * s⁻¹ * normSq vp = (s ^ 2)⁻¹ * normSq vp := by ring
          rw [this, hs_sq, inv_mul_cancel₀ hpos.ne']
        have hle := groundEnergy_le_rayleigh (Vᴴ * H_bd * V) huhat_unit
        rw [rayleigh_smul_vec, hrayV, ← hvp_eq] at hle
        have hinv_sq : (s⁻¹) ^ 2 = (normSq vp)⁻¹ := by
          rw [inv_pow, hs_sq]
        rw [hinv_sq] at hle
        have := mul_le_mul_of_nonneg_left hle hpos.le
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
        linarith
    -- Bound `rayleigh H_bd vq ≥ E0 * normSq vq` using `hexc`!
    have hEq : E0 * normSq vq ≤ rayleigh H_bd vq := by
      by_cases h0 : normSq vq = 0
      · have hvq0 : vq = 0 := by
          funext i
          have hi : Complex.normSq (vq i) = 0 := by
            have hle : Complex.normSq (vq i) ≤ normSq vq :=
              Finset.single_le_sum (f := fun x : Fin d_sim => Complex.normSq (vq x))
                (fun x _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
            linarith [Complex.normSq_nonneg (vq i)]
          exact Complex.normSq_eq_zero.mp hi
        rw [h0, hvq0, mul_zero]; simp [rayleigh]
      · have hpos : 0 < normSq vq := lt_of_le_of_ne (normSq_nonneg vq) (Ne.symm h0)
        set s : ℝ := Real.sqrt (normSq vq)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
        have hs_sq : s ^ 2 = normSq vq := Real.sq_sqrt hpos.le
        set what : Fin d_sim → ℂ := ((s⁻¹ : ℝ) : ℂ) • vq
        have hwhat_unit : normSq what = 1 := by
          rw [normSq_smul, Complex.normSq_ofReal]
          have : s⁻¹ * s⁻¹ * normSq vq = (s ^ 2)⁻¹ * normSq vq := by ring
          rw [this, hs_sq, inv_mul_cancel₀ hpos.ne']
        have hPwhat : P *ᵥ what = 0 := by
          dsimp [what, vq]
          rw [mulVec_smul, mulVec_mulVec, hPQ, zero_mulVec, smul_zero]
        have hle := hexc what hwhat_unit hPwhat
        rw [rayleigh_smul_vec] at hle
        have hinv_sq : (s⁻¹) ^ 2 = (normSq vq)⁻¹ := by
          rw [inv_pow, hs_sq]
        rw [hinv_sq] at hle
        have := mul_le_mul_of_nonneg_left hle hpos.le
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
        linarith
    rw [hrsum]
    have hlin : E0 = E0 * normSq vp + E0 * normSq vq := by
      rw [← mul_add, hnsum, mul_one]
    linarith

/-- **Schrieffer–Wolff Ground-Energy Simulation Theorem (`sw_groundEnergy_simulation`)**:
    Combines `groundEnergy_conj_unitary`, `groundEnergy_of_block_diag_isometry`, `groundEnergy_weyl`,
    and `groundEnergy_shift_scale` into a single end-to-end operator theorem:
    if a unitary `U` block-diagonalizes `H_sim` with respect to an isometry `V` (`Vᴴ V = 1`),
    excited states lie at or above `E_0(Vᴴ U H_sim Uᴴ V)`, and the projected block approximates
    `c • I + s • H_tgt` within `ε` (`s > 0`), then
    `|E_0(H_sim) - c - s * E_0(H_tgt)| ≤ ε`! -/
theorem sw_groundEnergy_simulation {d_sim d_tgt : ℕ}
    (hd_sim : 0 < d_sim) (hd_tgt : 0 < d_tgt)
    (U : Matrix (Fin d_sim) (Fin d_sim) ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (V : Matrix (Fin d_sim) (Fin d_tgt) ℂ) (hV : Vᴴ * V = 1)
    (H_sim : Matrix (Fin d_sim) (Fin d_sim) ℂ) (hH : H_sim.IsHermitian)
    (H_tgt : Matrix (Fin d_tgt) (Fin d_tgt) ℂ)
    (c s ε : ℝ) (hs : 0 < s)
    (hblock : (V * Vᴴ) * (U * H_sim * Uᴴ) * (1 - V * Vᴴ) = 0)
    (hexc : ∀ w : Fin d_sim → ℂ, normSq w = 1 → (V * Vᴴ) *ᵥ w = 0 →
      groundEnergy (Vᴴ * (U * H_sim * Uᴴ) * V) ≤ rayleigh (U * H_sim * Uᴴ) w)
    (happrox : ∀ u : Fin d_tgt → ℂ, normSq u = 1 →
      |rayleigh (Vᴴ * (U * H_sim * Uᴴ) * V - ((c : ℂ) • 1 + (s : ℂ) • H_tgt)) u| ≤ ε) :
    |groundEnergy H_sim - c - s * groundEnergy H_tgt| ≤ ε := by
  have hHbd : (U * H_sim * Uᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
  have h1 : groundEnergy H_sim = groundEnergy (U * H_sim * Uᴴ) :=
    (groundEnergy_conj_unitary hd_sim U H_sim hU1 hU2).symm
  have h2 : groundEnergy (U * H_sim * Uᴴ) = groundEnergy (Vᴴ * (U * H_sim * Uᴴ) * V) :=
    groundEnergy_of_block_diag_isometry hd_sim hd_tgt V hV (U * H_sim * Uᴴ) hHbd hblock hexc
  have h3 := groundEnergy_weyl hd_tgt (Vᴴ * (U * H_sim * Uᴴ) * V) ((c : ℂ) • 1 + (s : ℂ) • H_tgt) happrox
  have h4 := groundEnergy_shift_scale hd_tgt c s hs H_tgt
  rw [h1, h2]
  rw [h4] at h3
  have heq : groundEnergy (Vᴴ * (U * H_sim * Uᴴ) * V) - c - s * groundEnergy H_tgt =
      groundEnergy (Vᴴ * (U * H_sim * Uᴴ) * V) - (c + s * groundEnergy H_tgt) := by ring
  rwa [heq]

/-! ### 4. Operator-Level Heisenberg Norm Bound -/

/-- For every distinct pair `i ≠ j` and unit vector `v`, `-3 ≤ ⟨v, h_{ij} v⟩ ≤ 1`,
    so `|⟨v, h_{ij} v⟩| ≤ 3`! -/
theorem rayleigh_heisenberg_abs_le (n : ℕ) {i j : Fin n} (hij : i ≠ j)
    {v : Fin (2 ^ n) → ℂ} (hv : normSq v = 1) :
    |rayleigh (heisenberg n i j) v| ≤ 3 := by
  have hP := rayleigh_singletProj_bounds n i j hv
  have hrel : heisenberg n i j = (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) - ((4 : ℝ) : ℂ) • singletProj n i j := by
    rw [InducedTriangularGraph.singletProj_eq_quarter_one_sub_heisenberg n hij, smul_smul]
    norm_num
  rw [hrel, rayleigh_sub, rayleigh_one hv, rayleigh_real_smul]
  rw [abs_le]
  constructor <;> linarith

end
end QMC.Reduction
