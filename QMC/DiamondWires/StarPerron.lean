import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import QMC.DiamondWires.SpinCell
import QMC.DiamondWires.MatrixAnalysis
import QMC.DiamondWires.ChainDefs
import QMC.Preconditions.LiebMattisFull

/-!
# Star Perron–Frobenius, Heat-Kernel Positivity & Gap/Overlap Bounds (Section 4.3, Steps 4, 5, 7)

Formalizes the stoquastic Perron–Frobenius, heat-kernel entrywise domination, and positivity-to-gap
machinery of Section 4.3 (`sec:star`, Steps 4, 5, and 7) of the paper:

1. **Entrywise matrix order & heat-kernel domination (Step 7)**:
   - `EntryLe`, `EntryNonneg`, `EntryPos`, `OffDiagNonneg` and closure under `+`, `•`, `*`, `^ k`,
     and `NormedSpace.exp ℝ`.
   - `entryLe_exp_of_offDiagNonneg`: for real matrices `A, B` with `OffDiagNonneg A` and
     `EntryLe A B`, `EntryLe (exp A) (exp B)`.
   - `exp_kronecker_sum`: `exp (A ⊗ₖ 1 + 1 ⊗ₖ B) = exp A ⊗ₖ exp B`.
   - `exp_neg_pos_of_stoquastic_irreducible`: for stoquastic irreducible `H` and `τ > 0`, every entry
     of `exp (-τ • H)` is strictly positive.
   - `heat_kernel_block_domination`: for `H = H_C ⊗ₖ 1 + 1 ⊗ₖ H_R + V_bd` with `-V_bd` having nonnegative
     off-diagonal entries, `exp (-τ • A) ≥_ent e^{-τ M} • (exp (-τ • H_C) ⊗ₖ exp (-τ • A_R))`.
   - `central_overlap_lb` (Eq. `eq:positive-link`): from localized central operator `O` with
     `‖O‖ ≤ 1`, `|⟨x, (O ⊗ 1) y⟩| ≥ 9/10`, and `exp (-τ • H_C) ≥_ent μ |O|`, proves
     `⟨x, exp (-τ • A) y⟩ ≥ (4 / 5) * μ * exp (-τ * M) > 0`.
2. **Positivity-to-gap & positivity-to-overlap (Step 5)**:
   - `positivity_implies_overlap`: `A x₀ = 0` and `⟨x₀, exp (-τ • A) y⟩ ≥ β` imply `⟨x₀, y⟩ ≥ β`.
   - `positivity_implies_gap`: for stoquastic PSD `A` with strictly positive ground vector `x₀`,
     the positivity bound `⟨x, exp (-τ • A) y⟩ ≥ β` on low-energy nonnegative unit vectors implies
     spectral gap `Δ ≥ min (g / 100) (β / τ)`.
3. **Bipartite spin-(1/2, 1) tree Perron–Frobenius & ground spin selection (Step 4)**.
-/

namespace QMC.DiamondWires.StarPerron

open Matrix BigOperators Finset
open scoped Kronecker
open QMC.DiamondWires QMC.Preconditions.LiebMattisFull

noncomputable section

/-! ## Section 1: Entrywise Matrix Order, Exponentials & Heat-Kernel Domination (Step 7) -/

section EntrywiseExp

/-- Entrywise inequality `A i j ≤ B i j` for real matrices. -/
def EntryLe {ι κ : Type*} (A B : Matrix ι κ ℝ) : Prop :=
  ∀ i j, A i j ≤ B i j

/-- Entrywise nonnegativity `0 ≤ A i j`. -/
def EntryNonneg {ι κ : Type*} (A : Matrix ι κ ℝ) : Prop :=
  ∀ i j, 0 ≤ A i j

/-- Entrywise strict positivity `0 < A i j`. -/
def EntryPos {ι κ : Type*} (A : Matrix ι κ ℝ) : Prop :=
  ∀ i j, 0 < A i j

/-- Off-diagonal nonnegativity (Metzler / `-stoquastic` property). -/
def OffDiagNonneg {ι : Type*} (A : Matrix ι ι ℝ) : Prop :=
  ∀ i j, i ≠ j → 0 ≤ A i j

lemma entryLe_refl {ι κ : Type*} (A : Matrix ι κ ℝ) : EntryLe A A :=
  fun _ _ => le_rfl

lemma entryLe_trans {ι κ : Type*} {A B C : Matrix ι κ ℝ}
    (h1 : EntryLe A B) (h2 : EntryLe B C) : EntryLe A C :=
  fun i j => (h1 i j).trans (h2 i j)

lemma entryLe_add {ι κ : Type*} {A₁ B₁ A₂ B₂ : Matrix ι κ ℝ}
    (h1 : EntryLe A₁ B₁) (h2 : EntryLe A₂ B₂) : EntryLe (A₁ + A₂) (B₁ + B₂) :=
  fun i j => add_le_add (h1 i j) (h2 i j)

lemma entryLe_smul {ι κ : Type*} {c : ℝ} (hc : 0 ≤ c) {A B : Matrix ι κ ℝ}
    (h : EntryLe A B) : EntryLe (c • A) (c • B) :=
  fun i j => mul_le_mul_of_nonneg_left (h i j) hc

lemma entryNonneg_of_entryLe {ι κ : Type*} {A B : Matrix ι κ ℝ}
    (hA : EntryNonneg A) (hAB : EntryLe A B) : EntryNonneg B :=
  fun i j => (hA i j).trans (hAB i j)

lemma entryNonneg_one {ι : Type*} [DecidableEq ι] : EntryNonneg (1 : Matrix ι ι ℝ) := by
  intro i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

lemma entryLe_mul {ι κ μ : Type*} [Fintype κ]
    {A₁ B₁ : Matrix ι κ ℝ} {A₂ B₂ : Matrix κ μ ℝ}
    (hA₁ : EntryNonneg A₁) (hA₂ : EntryNonneg A₂)
    (h1 : EntryLe A₁ B₁) (h2 : EntryLe A₂ B₂) :
    EntryLe (A₁ * A₂) (B₁ * B₂) := by
  intro i j
  simp only [Matrix.mul_apply]
  refine Finset.sum_le_sum fun k _ => ?_
  exact mul_le_mul (h1 i k) (h2 k j) (hA₂ k j) (entryNonneg_of_entryLe hA₁ h1 i k)

lemma entryNonneg_mul {ι κ μ : Type*} [Fintype κ]
    {A : Matrix ι κ ℝ} {B : Matrix κ μ ℝ}
    (hA : EntryNonneg A) (hB : EntryNonneg B) : EntryNonneg (A * B) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hB k j)

lemma entryNonneg_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : EntryNonneg A) (k : ℕ) : EntryNonneg (A ^ k) := by
  induction k with
  | zero => simpa using entryNonneg_one (ι := ι)
  | succ k ih => rw [pow_succ]; exact entryNonneg_mul ih hA

lemma entryLe_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : EntryNonneg A) (hAB : EntryLe A B) (k : ℕ) :
    EntryLe (A ^ k) (B ^ k) := by
  induction k with
  | zero => simp [entryLe_refl]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact entryLe_mul (entryNonneg_pow hA k) hA ih hAB

lemma entryNonneg_kronecker {ι₁ ι₂ κ₁ κ₂ : Type*}
    {A : Matrix ι₁ κ₁ ℝ} {B : Matrix ι₂ κ₂ ℝ}
    (hA : EntryNonneg A) (hB : EntryNonneg B) : EntryNonneg (A ⊗ₖ B) :=
  fun i j => mul_nonneg (hA i.1 j.1) (hB i.2 j.2)

lemma offDiagNonneg_smul {ι : Type*} {c : ℝ} (hc : 0 ≤ c) {A : Matrix ι ι ℝ}
    (hA : OffDiagNonneg A) : OffDiagNonneg (c • A) :=
  fun i j hij => mul_nonneg hc (hA i j hij)

lemma offDiagNonneg_add {ι : Type*} {A B : Matrix ι ι ℝ}
    (hA : OffDiagNonneg A) (hB : OffDiagNonneg B) : OffDiagNonneg (A + B) :=
  fun i j hij => add_nonneg (hA i j hij) (hB i j hij)

lemma offDiagNonneg_smul_one {ι : Type*} [DecidableEq ι] (c : ℝ) :
    OffDiagNonneg (c • (1 : Matrix ι ι ℝ)) := by
  intro i j hij
  simp [hij]

lemma offDiagNonneg_kronecker_left {ι₁ ι₂ : Type*} [DecidableEq ι₂]
    {A : Matrix ι₁ ι₁ ℝ} (hA : OffDiagNonneg A) :
    OffDiagNonneg (A ⊗ₖ (1 : Matrix ι₂ ι₂ ℝ)) := by
  intro i j hij
  by_cases h2 : i.2 = j.2
  · have h1 : i.1 ≠ j.1 := fun h => hij (Prod.ext h h2)
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_eq_left h2, mul_one]
    exact hA i.1 j.1 h1
  · simp [Matrix.kroneckerMap_apply, h2]

lemma offDiagNonneg_kronecker_right {ι₁ ι₂ : Type*} [DecidableEq ι₁]
    {B : Matrix ι₂ ι₂ ℝ} (hB : OffDiagNonneg B) :
    OffDiagNonneg ((1 : Matrix ι₁ ι₁ ℝ) ⊗ₖ B) := by
  intro i j hij
  by_cases h1 : i.1 = j.1
  · have h2 : i.2 ≠ j.2 := fun h => hij (Prod.ext h1 h)
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_eq_left h1, one_mul]
    exact hB i.2 j.2 h2
  · simp [Matrix.kroneckerMap_apply, h1]

/-- Crude entrywise norm bound `|(A^k) i j| ≤ (∑ r c, |A r c|)^k`. -/
private lemma abs_pow_apply_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (k : ℕ) (i j : ι) :
    |(A ^ k) i j| ≤ (∑ r : ι, ∑ c : ι, |A r c|) ^ k := by
  set M : ℝ := ∑ r : ι, ∑ c : ι, |A r c|
  have hM : 0 ≤ M := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun c _ => abs_nonneg _
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply]
    calc |∑ m : ι, (A ^ k) i m * A m j|
        ≤ ∑ m : ι, |(A ^ k) i m * A m j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m : ι, |(A ^ k) i m| * |A m j| := by
            refine Finset.sum_congr rfl fun m _ => abs_mul _ _
      _ ≤ ∑ m : ι, M ^ k * |A m j| := by
            refine Finset.sum_le_sum fun m _ =>
              mul_le_mul_of_nonneg_right (ih i m) (abs_nonneg _)
      _ = M ^ k * ∑ m : ι, |A m j| := (Finset.mul_sum _ _ _).symm
      _ ≤ M ^ k * M := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM k)
            calc ∑ m : ι, |A m j|
                ≤ ∑ m : ι, ∑ c : ι, |A m c| :=
                  Finset.sum_le_sum fun m _ =>
                    Finset.single_le_sum (fun c _ => abs_nonneg (A m c)) (Finset.mem_univ j)
              _ = M := rfl

/-- Entrywise evaluation of `NormedSpace.exp A` as a `HasSum` over `k : ℕ`. -/
lemma hasSum_exp_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i j : ι) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ * (A ^ k) i j))
      (NormedSpace.exp A i j) := by
  set M : ℝ := ∑ r : ι, ∑ c : ι, |A r c|
  have hsumm_ij : ∀ r c : ι, Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹ * (A ^ k) r c)) := by
    intro r c
    have hdom : Summable (fun k : ℕ => M ^ k / (k.factorial : ℝ)) :=
      Real.summable_pow_div_factorial M
    refine Summable.of_norm_bounded hdom fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg _), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (abs_pow_apply_le A k r c) (by positivity)
  have hs : Summable (fun k : ℕ => ((k.factorial : ℚ)⁻¹) • (A ^ k)) := by
    change Summable (fun k : ℕ => (fun r c => ((k.factorial : ℚ)⁻¹) • (A ^ k) r c))
    rw [Pi.summable]
    intro r
    rw [Pi.summable]
    intro c
    simpa [Rat.smul_def] using hsumm_ij r c
  have hsum_mat : HasSum (fun k : ℕ => ((k.factorial : ℚ)⁻¹) • (A ^ k)) (NormedSpace.exp A) := by
    rw [NormedSpace.exp_eq_tsum_rat]
    exact hs.hasSum
  have h1 := Pi.hasSum.mp hsum_mat i
  have h2 := Pi.hasSum.mp h1 j
  simpa [Matrix.smul_apply, Rat.smul_def] using h2

lemma exp_apply_eq_tsum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i j : ι) :
    NormedSpace.exp A i j = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ * (A ^ k) i j) :=
  (hasSum_exp_apply A i j).tsum_eq.symm

lemma entryNonneg_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : EntryNonneg A) : EntryNonneg (NormedSpace.exp A) := by
  intro i j
  rw [exp_apply_eq_tsum]
  exact tsum_nonneg fun k => mul_nonneg (by positivity) (entryNonneg_pow hA k i j)

lemma entryLe_exp_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : EntryNonneg A) (hAB : EntryLe A B) :
    EntryLe (NormedSpace.exp A) (NormedSpace.exp B) := by
  intro i j
  rw [exp_apply_eq_tsum, exp_apply_eq_tsum]
  exact (hasSum_exp_apply A i j).summable.tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_left (entryLe_pow hA hAB k i j) (by positivity))
    (hasSum_exp_apply B i j).summable

/-- Scalar shift of real matrix exponential: `exp (A + c • 1) = Real.exp c • exp A`. -/
lemma exp_add_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (c : ℝ) :
    NormedSpace.exp (A + c • (1 : Matrix ι ι ℝ)) = Real.exp c • NormedSpace.exp A := by
  have hcomm : Commute A (c • (1 : Matrix ι ι ℝ)) := by
    simp [Commute, SemiconjBy]
  rw [Matrix.exp_add_of_commute A (c • 1) hcomm]
  have hdiag : c • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ => c) := by
    ext i j; by_cases h : i = j <;> simp [h]
  have hexp_c : NormedSpace.exp (c • (1 : Matrix ι ι ℝ)) =
      Real.exp c • (1 : Matrix ι ι ℝ) := by
    rw [hdiag, Matrix.exp_diagonal]
    have hpi : NormedSpace.exp (fun _ : ι => c) = fun _ : ι => Real.exp c := by
      funext i
      rw [NormedSpace.exp_eq_tsum_rat, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_rat]
      have hs : Summable (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • (fun _ : ι => c) ^ n) := by
        rw [Pi.summable]
        intro j
        simpa [Pi.smul_apply, Pi.pow_apply, Rat.smul_def, div_eq_inv_mul] using
          (Real.summable_pow_div_factorial c)
      exact (Pi.hasSum.mp hs.hasSum i).tsum_eq.symm.trans (by simp [Pi.smul_apply, Pi.pow_apply])
    rw [hpi]
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hexp_c, Matrix.mul_smul, Matrix.mul_one]

/-- **Metzler Entrywise Exponential Monotonicity**:
    If `A` has nonnegative off-diagonal entries (`OffDiagNonneg A`) and `A ≤_ent B`,
    then `exp A ≤_ent exp B` entrywise! -/
theorem entryLe_exp_of_offDiagNonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : OffDiagNonneg A) (hAB : EntryLe A B) :
    EntryLe (NormedSpace.exp A) (NormedSpace.exp B) := by
  let c : ℝ := ∑ i : ι, |A i i|
  have hA_shift : EntryNonneg (A + c • (1 : Matrix ι ι ℝ)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have hle : |A i i| ≤ c :=
        Finset.single_le_sum (fun r _ => abs_nonneg (A r r)) (Finset.mem_univ i)
      linarith [neg_abs_le (A i i)]
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero,
        add_zero]
      exact hA i j hij
  have hle_shift : EntryLe (A + c • (1 : Matrix ι ι ℝ)) (B + c • (1 : Matrix ι ι ℝ)) :=
    entryLe_add hAB (entryLe_refl _)
  have hexp := entryLe_exp_of_nonneg hA_shift hle_shift
  rw [exp_add_smul_one, exp_add_smul_one] at hexp
  intro i j
  have h := hexp i j
  simp only [Matrix.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_left h (Real.exp_pos c)

lemma entryNonneg_exp_of_offDiagNonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : OffDiagNonneg A) : EntryNonneg (NormedSpace.exp A) := by
  let c : ℝ := ∑ i : ι, |A i i|
  have hA_shift : EntryNonneg (A + c • (1 : Matrix ι ι ℝ)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have hle : |A i i| ≤ c :=
        Finset.single_le_sum (fun r _ => abs_nonneg (A r r)) (Finset.mem_univ i)
      linarith [neg_abs_le (A i i)]
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero,
        add_zero]
      exact hA i j hij
  have hexp := entryNonneg_exp hA_shift
  rw [exp_add_smul_one] at hexp
  intro i j
  have h := hexp i j
  simp only [Matrix.smul_apply, smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h (Real.exp_pos c)

/-- Powers of `A ⊗ₖ 1` and `1 ⊗ₖ B`. -/
lemma kronecker_one_pow {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (k : ℕ) :
    (A ⊗ₖ (1 : Matrix κ κ ℝ)) ^ k = (A ^ k) ⊗ₖ (1 : Matrix κ κ ℝ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

lemma one_kronecker_pow {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (k : ℕ) :
    ((1 : Matrix ι ι ℝ) ⊗ₖ B) ^ k = (1 : Matrix ι ι ℝ) ⊗ₖ (B ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

lemma exp_kronecker_one {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix κ κ ℝ)) = NormedSpace.exp A ⊗ₖ (1 : Matrix κ κ ℝ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [exp_apply_eq_tsum, Matrix.kroneckerMap_apply, exp_apply_eq_tsum]
  by_cases h2 : i₂ = j₂
  · subst h2
    simp only [Matrix.one_apply_eq, mul_one]
    congr 1; funext k
    rw [kronecker_one_pow, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
  · simp only [Matrix.one_apply_ne h2, mul_zero]
    have hz : (fun k : ℕ => ((k.factorial : ℝ)⁻¹ * ((A ⊗ₖ (1 : Matrix κ κ ℝ)) ^ k) (i₁, i₂) (j₁, j₂))) = fun _ => 0 := by
      funext k
      rw [kronecker_one_pow, Matrix.kroneckerMap_apply, Matrix.one_apply_ne h2, mul_zero, mul_zero]
    rw [hz, tsum_zero]

lemma exp_one_kronecker {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) :
    NormedSpace.exp ((1 : Matrix ι ι ℝ) ⊗ₖ B) = (1 : Matrix ι ι ℝ) ⊗ₖ NormedSpace.exp B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [exp_apply_eq_tsum, Matrix.kroneckerMap_apply, exp_apply_eq_tsum]
  by_cases h1 : i₁ = j₁
  · subst h1
    simp only [Matrix.one_apply_eq, one_mul]
    congr 1; funext k
    rw [one_kronecker_pow, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
  · simp only [Matrix.one_apply_ne h1, zero_mul]
    have hz : (fun k : ℕ => ((k.factorial : ℝ)⁻¹ * (((1 : Matrix ι ι ℝ) ⊗ₖ B) ^ k) (i₁, i₂) (j₁, j₂))) = fun _ => 0 := by
      funext k
      rw [one_kronecker_pow, Matrix.kroneckerMap_apply, Matrix.one_apply_ne h1, zero_mul, mul_zero]
    rw [hz, tsum_zero]

/-- **Kronecker Exponential Splitting**: `exp (A ⊗ₖ 1 + 1 ⊗ₖ B) = exp A ⊗ₖ exp B`. -/
theorem exp_kronecker_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix κ κ ℝ) + (1 : Matrix ι ι ℝ) ⊗ₖ B) =
      NormedSpace.exp A ⊗ₖ NormedSpace.exp B := by
  have hcomm : Commute (A ⊗ₖ (1 : Matrix κ κ ℝ)) ((1 : Matrix ι ι ℝ) ⊗ₖ B) := by
    show (A ⊗ₖ (1 : Matrix κ κ ℝ)) * ((1 : Matrix ι ι ℝ) ⊗ₖ B) =
      ((1 : Matrix ι ι ℝ) ⊗ₖ B) * (A ⊗ₖ (1 : Matrix κ κ ℝ))
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.exp_add_of_commute _ _ hcomm, exp_kronecker_one, exp_one_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **Strict Entrywise Positivity of Heat Kernel on a Connected Stoquastic System (Step 7)**:
    If `H : Matrix ι ι ℝ` has nonpositive off-diagonal entries (`∀ r ≠ c, H r c ≤ 0`) and is
    irreducible under negative off-diagonal transitions (`a ≠ b ∧ H a b < 0`), then for EVERY
    `τ > 0`, every entry of `exp (-τ • H)` is strictly positive! -/
theorem exp_neg_pos_of_stoquastic_irreducible {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ}
    (hoff : ∀ r c : ι, r ≠ c → H r c ≤ 0)
    (hirr : ∀ r c : ι, Relation.ReflTransGen (fun a b => a ≠ b ∧ H a b < 0) r c)
    {τ : ℝ} (hτ : 0 < τ) :
    EntryPos (NormedSpace.exp (-τ • H)) := by
  let c : ℝ := 1 + τ * ∑ i : ι, |H i i|
  let P : Matrix ι ι ℝ := -τ • H + c • (1 : Matrix ι ι ℝ)
  have hP_nn : EntryNonneg P := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [P, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have hle : |H i i| ≤ ∑ r : ι, |H r r| :=
        Finset.single_le_sum (fun r _ => abs_nonneg (H r r)) (Finset.mem_univ i)
      have h1 : -τ * H i i ≥ -τ * |H i i| := by
        have := le_abs_self (H i i); nlinarith
      dsimp only [c]; nlinarith
    · simp only [P, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
        mul_zero, add_zero]
      have := hoff i j hij
      nlinarith
  have hP_pos_step : ∀ a b : ι, a ≠ b → H a b < 0 → 0 < P a b := by
    intro a b hab hH
    simp only [P, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hab, smul_eq_mul,
      mul_zero, add_zero]
    nlinarith
  have hP_pow_pos : ∀ i j : ι, ∃ k : ℕ, 0 < (P ^ k) i j := by
    intro i j
    induction hirr i j with
    | refl =>
      refine ⟨0, ?_⟩
      simp
    | tail _ hstep ih =>
      rcases ih with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      rename_i b d _
      have hsingle : (P ^ k) i b * P b d ≤ ∑ m : ι, (P ^ k) i m * P m d :=
        Finset.single_le_sum (fun m _ => mul_nonneg (entryNonneg_pow hP_nn k i m) (hP_nn m d))
          (Finset.mem_univ b)
      exact lt_of_lt_of_le (mul_pos hk (hP_pos_step b d hstep.1 hstep.2)) hsingle
  have hexp_eq : NormedSpace.exp P = Real.exp c • NormedSpace.exp (-τ • H) :=
    exp_add_smul_one (-τ • H) c
  intro i j
  obtain ⟨k, hk⟩ := hP_pow_pos i j
  have hsum := hasSum_exp_apply P i j
  have hterm_le : ((k.factorial : ℝ)⁻¹ * (P ^ k) i j) ≤ NormedSpace.exp P i j := by
    rw [← hsum.tsum_eq]
    have hnn : ∀ m : ℕ, 0 ≤ ((m.factorial : ℝ)⁻¹ * (P ^ m) i j) := fun m =>
      mul_nonneg (by positivity) (entryNonneg_pow hP_nn m i j)
    exact Summable.le_tsum hsum.summable k (fun m _ => hnn m)
  have hpos_P : 0 < NormedSpace.exp P i j :=
    lt_of_lt_of_le (mul_pos (by positivity) hk) hterm_le
  rw [hexp_eq, Matrix.smul_apply, smul_eq_mul] at hpos_P
  exact pos_of_mul_pos_right hpos_P (Real.exp_pos c).le

/-- **Step 7 Block Heat-Kernel Domination (Section 4.3)**:
    On `ι_C × ι_R`, let `H = H_C ⊗ₖ 1 + 1 ⊗ₖ H_R + V_bd` where `H_C`, `H_R`, and `V_bd` have
    nonpositive off-diagonal entries, `A = H - E_H • 1`, `A_R = H_R - E_R • 1`, and
    `∀ p, V_bd p p - E_H + E_R ≤ M`. Then for every `τ ≥ 0`:
    `exp (-τ • A) ≥_ent e^{-τ M} • (exp (-τ • H_C) ⊗ₖ exp (-τ • A_R))`. -/
theorem heat_kernel_block_domination
    {ι_C ι_R : Type*} [Fintype ι_C] [DecidableEq ι_C] [Fintype ι_R] [DecidableEq ι_R]
    (H_C : Matrix ι_C ι_C ℝ) (H_R : Matrix ι_R ι_R ℝ) (V_bd : Matrix (ι_C × ι_R) (ι_C × ι_R) ℝ)
    (hHC_off : ∀ i j, i ≠ j → H_C i j ≤ 0)
    (hHR_off : ∀ i j, i ≠ j → H_R i j ≤ 0)
    (hV_off : ∀ p q, p ≠ q → V_bd p q ≤ 0)
    (E_H E_R M : ℝ)
    (hM : ∀ p : ι_C × ι_R, V_bd p p - E_H + E_R ≤ M)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    let H := H_C ⊗ₖ (1 : Matrix ι_R ι_R ℝ) + (1 : Matrix ι_C ι_C ℝ) ⊗ₖ H_R + V_bd
    let A := H - E_H • (1 : Matrix (ι_C × ι_R) (ι_C × ι_R) ℝ)
    let A_R := H_R - E_R • (1 : Matrix ι_R ι_R ℝ)
    EntryLe (Real.exp (-τ * M) • (NormedSpace.exp (-τ • H_C) ⊗ₖ NormedSpace.exp (-τ • A_R)))
      (NormedSpace.exp (-τ • A)) := by
  intro H A A_R
  let B : Matrix (ι_C × ι_R) (ι_C × ι_R) ℝ :=
    (-τ • H_C) ⊗ₖ (1 : Matrix ι_R ι_R ℝ) + (1 : Matrix ι_C ι_C ℝ) ⊗ₖ (-τ • A_R)
  have hB_exp : NormedSpace.exp (B + (-τ * M) • (1 : Matrix (ι_C × ι_R) (ι_C × ι_R) ℝ)) =
      Real.exp (-τ * M) • (NormedSpace.exp (-τ • H_C) ⊗ₖ NormedSpace.exp (-τ • A_R)) := by
    rw [exp_add_smul_one, exp_kronecker_sum]
  rw [← hB_exp]
  have hB_off : OffDiagNonneg (B + (-τ * M) • (1 : Matrix (ι_C × ι_R) (ι_C × ι_R) ℝ)) := by
    refine offDiagNonneg_add (offDiagNonneg_add ?_ ?_) (offDiagNonneg_smul_one _)
    · refine offDiagNonneg_kronecker_left (fun i j hij => ?_)
      simp only [Matrix.smul_apply, smul_eq_mul]
      have := hHC_off i j hij; nlinarith
    · refine offDiagNonneg_kronecker_right (fun i j hij => ?_)
      simp only [A_R, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hij,
        smul_eq_mul, mul_zero, sub_zero]
      have := hHR_off i j hij; nlinarith
  refine entryLe_exp_of_offDiagNonneg hB_off ?_
  intro p q
  by_cases hpq : p = q
  · subst hpq
    simp only [B, A, H, A_R, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, one_mul]
    have hp := hM p
    nlinarith
  · simp only [B, A, H, A_R, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply_ne hpq, smul_eq_mul, mul_zero, add_zero, sub_zero]
    have hV := hV_off p q hpq
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h => hpq (Prod.ext h1 h)
      simp only [h1, Matrix.one_apply_ne h2, mul_zero, zero_add, sub_zero]
      nlinarith
    · simp only [Matrix.one_apply_ne h1, zero_mul, add_zero]
      by_cases h2 : p.2 = q.2
      · rw [h2]; simp only [Matrix.one_apply_eq, mul_one]
        nlinarith
      · simp only [Matrix.one_apply_ne h2, mul_zero]
        nlinarith

end EntrywiseExp

/-! ## Section 2: Real Spectral Calculus for `NormedSpace.exp ℝ`, Step 5 & Step 7 Bounds -/

section RealSpectralPositivity

/-- Action of `NormedSpace.exp A` on a real eigenvector `A *ᵥ v = μ • v`. -/
lemma exp_mulVec_of_eig {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {v : ι → ℝ} {μ : ℝ} (hv : A *ᵥ v = μ • v) :
    NormedSpace.exp A *ᵥ v = Real.exp μ • v := by
  have hpow : ∀ k : ℕ, (A ^ k) *ᵥ v = (μ ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ', mul_comm]
  ext i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ j : ι, HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ * (A ^ k) i j) * v j)
      (NormedSpace.exp A i j * v j) :=
    fun j => (hasSum_exp_apply A i j).mul_right (v j)
  have hsum : HasSum (fun k : ℕ => ∑ j : ι, ((k.factorial : ℝ)⁻¹ * (A ^ k) i j) * v j)
      (∑ j : ι, NormedSpace.exp A i j * v j) :=
    hasSum_sum fun j _ => hterm j
  have hsimp : (fun k : ℕ => ∑ j : ι, ((k.factorial : ℝ)⁻¹ * (A ^ k) i j) * v j) =
      fun k : ℕ => ((k.factorial : ℝ)⁻¹ * μ ^ k) * v i := by
    funext k
    have h1 : (∑ j : ι, ((k.factorial : ℝ)⁻¹ * (A ^ k) i j) * v j) =
        (k.factorial : ℝ)⁻¹ * ((A ^ k) *ᵥ v) i := by
      simp only [mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hpow k, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsimp] at hsum
  have hexp_mu : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ * μ ^ k) * v i) (Real.exp μ * v i) := by
    have h0 : HasSum (fun k : ℕ => μ ^ k / (k.factorial : ℝ)) (Real.exp μ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]
      exact (Real.summable_pow_div_factorial μ).hasSum
    have h1 := h0.mul_right (v i)
    simpa [div_eq_inv_mul, mul_comm] using h1
  exact hsum.unique hexp_mu

/-- Real symmetric matrix exponential is symmetric (`IsHermitian`). -/
lemma exp_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : (NormedSpace.exp A).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, exp_apply_eq_tsum]
  congr 1; funext k
  have hpow : (A ^ k).IsHermitian := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.IsHermitian, conjTranspose_mul, hA.eq, ih.eq,
        ← pow_succ', pow_succ]
  have hsym := congrFun (congrFun hpow.eq i) j
  simp only [conjTranspose_apply, star_trivial] at hsym
  rw [hsym]

/-- Real eigenbasis expansion of `v ⬝ᵥ (A *ᵥ v)`, `v ⬝ᵥ (exp (t • A) *ᵥ v)`, and
    `‖(1 - exp (t • A)) *ᵥ v‖²` for any real symmetric matrix `A`. -/
lemma real_herm_exp_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (t : ℝ) (v : ι → ℝ) :
    let b := hA.eigenvectorBasis
    let c : ι → ℝ := fun k => (b k : ι → ℝ) ⬝ᵥ v
    v ⬝ᵥ v = ∑ k : ι, (c k) ^ 2 ∧
    v ⬝ᵥ (A *ᵥ v) = ∑ k : ι, hA.eigenvalues k * (c k) ^ 2 ∧
    v ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ v) = ∑ k : ι, Real.exp (t * hA.eigenvalues k) * (c k) ^ 2 ∧
    ((1 - NormedSpace.exp (t • A)) *ᵥ v) ⬝ᵥ ((1 - NormedSpace.exp (t • A)) *ᵥ v) =
      ∑ k : ι, (1 - Real.exp (t * hA.eigenvalues k)) ^ 2 * (c k) ^ 2 := by
  intro b c
  have horth : ∀ j k : ι, (b j : ι → ℝ) ⬝ᵥ (b k : ι → ℝ) = if j = k then 1 else 0 := by
    intro j k
    have h1 := b.orthonormal
    have hin := EuclideanSpace.inner_eq_star_dotProduct (b j) (b k)
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl]
      rw [inner_self_eq_norm_sq_to_K, h1.1 j] at hin
      simpa using hin.symm
    · rw [ite_eq_right hjk]
      rw [h1.2 hjk] at hin
      simpa [dotProduct_comm] using hin.symm
  have hrep : v = ∑ k : ι, c k • (b k : ι → ℝ) := by
    let vE : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have hsum := b.sum_repr' vE
    ext i
    have hi := congr_arg (fun w : EuclideanSpace ℝ ι => w.ofLp i) hsum
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hi
    change vE.ofLp i = _
    rw [← hi]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hin := EuclideanSpace.inner_eq_star_dotProduct (b k) vE
    simpa [c, vE, dotProduct_comm] using congrArg (· * (b k : ι → ℝ) i) hin
  have hquad_of_eig : ∀ (M : Matrix ι ι ℝ) (f : ι → ℝ),
      (∀ k, M *ᵥ (b k : ι → ℝ) = f k • (b k : ι → ℝ)) →
      v ⬝ᵥ (M *ᵥ v) = ∑ k : ι, f k * (c k) ^ 2 := by
    intro M f hM
    have hMv : M *ᵥ v = ∑ k : ι, (c k * f k) • (b k : ι → ℝ) := by
      conv_lhs => rw [hrep]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVec_smul, hM k, smul_smul]
    conv_lhs => rw [hMv, hrep]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dotProduct_sum, Finset.sum_eq_single j]
    · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, horth j j, ↓reduceIte]; ring
    · intro k _ hkj
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, horth j k,
        ite_eq_right (Ne.symm hkj), mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hA_eig : ∀ k : ι, A *ᵥ (b k : ι → ℝ) = hA.eigenvalues k • (b k : ι → ℝ) :=
    fun k => hA.mulVec_eigenvectorBasis k
  have htA_eig : ∀ k : ι, (t • A) *ᵥ (b k : ι → ℝ) = (t * hA.eigenvalues k) • (b k : ι → ℝ) :=
    fun k => by rw [Matrix.smul_mulVec, hA_eig k, smul_smul]
  have hexp_eig : ∀ k : ι,
      NormedSpace.exp (t • A) *ᵥ (b k : ι → ℝ) = Real.exp (t * hA.eigenvalues k) • (b k : ι → ℝ) :=
    fun k => exp_mulVec_of_eig (htA_eig k)
  refine ⟨?_, hquad_of_eig A hA.eigenvalues hA_eig,
    hquad_of_eig (NormedSpace.exp (t • A)) (fun k => Real.exp (t * hA.eigenvalues k)) hexp_eig, ?_⟩
  · have h1 := hquad_of_eig 1 (fun _ => 1) (fun k => by simp)
    simpa using h1
  · let D := (1 : Matrix ι ι ℝ) - NormedSpace.exp (t • A)
    have hDH : D.IsHermitian := by
      have htA : (t • A).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_smul, hA.eq]; simp
      rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one, (exp_isHermitian htA).eq]
    have hD_eig : ∀ k : ι, D *ᵥ (b k : ι → ℝ) = (1 - Real.exp (t * hA.eigenvalues k)) • (b k : ι → ℝ) :=
      fun k => by
        dsimp only [D]
        rw [Matrix.sub_mulVec, one_mulVec, hexp_eig k, sub_smul, one_smul]
    have hD2_eig : ∀ k : ι, (D * D) *ᵥ (b k : ι → ℝ) =
        (1 - Real.exp (t * hA.eigenvalues k)) ^ 2 • (b k : ι → ℝ) := fun k => by
      rw [← Matrix.mulVec_mulVec, hD_eig k, Matrix.mulVec_smul, hD_eig k, smul_smul, sq]
    have hdot : (D *ᵥ v) ⬝ᵥ (D *ᵥ v) = v ⬝ᵥ ((D * D) *ᵥ v) := by
      have hDt : Dᵀ = D := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hDH.eq
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hDt,
        dotProduct_comm, Matrix.mulVec_mulVec]
    rw [hdot]
    exact hquad_of_eig (D * D) (fun k => (1 - Real.exp (t * hA.eigenvalues k)) ^ 2) hD2_eig

/-- Elementary scalar inequality `(1 - e^{-z})^2 ≤ 1 - e^{-z} ≤ z` for `z ≥ 0`. -/
lemma one_sub_exp_neg_sq_le {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ 1 - Real.exp (-z) ∧ 1 - Real.exp (-z) ≤ z ∧ (1 - Real.exp (-z)) ^ 2 ≤ z := by
  have hexp_le1 : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-z) := Real.exp_pos (-z)
  have hlin : 1 - z ≤ Real.exp (-z) := by
    have := Real.add_one_le_exp (-z); linarith
  have h0 : 0 ≤ 1 - Real.exp (-z) := by linarith
  have h1 : 1 - Real.exp (-z) ≤ 1 := by linarith
  have h2 : 1 - Real.exp (-z) ≤ z := by linarith
  have hsq : (1 - Real.exp (-z)) ^ 2 ≤ 1 - Real.exp (-z) := by nlinarith
  exact ⟨h0, h2, hsq.trans h2⟩

/-- For PSD real symmetric `A` (`∀ v, 0 ≤ v ⬝ (A v)`) and `τ ≥ 0`:
    1. `0 ≤ v ⬝ ((1 - exp (-τ • A)) v) ≤ τ * (v ⬝ (A v))`,
    2. `‖(1 - exp (-τ • A)) v‖² ≤ τ * (v ⬝ (A v))`,
    3. `|x ⬝ ((1 - exp (-τ • A)) y)| ≤ √(τ * (x ⬝ (A x))) * √(τ * (y ⬝ (A y)))` (Cauchy–Schwarz for `D`). -/
lemma real_psd_heat_diff_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (hpsd : ∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ (A *ᵥ u))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    let D := (1 : Matrix ι ι ℝ) - NormedSpace.exp (-τ • A)
    (∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ (D *ᵥ u) ∧ u ⬝ᵥ (D *ᵥ u) ≤ τ * (u ⬝ᵥ (A *ᵥ u))) ∧
    (∀ u : ι → ℝ, (D *ᵥ u) ⬝ᵥ (D *ᵥ u) ≤ τ * (u ⬝ᵥ (A *ᵥ u))) ∧
    (∀ x y : ι → ℝ, |x ⬝ᵥ (D *ᵥ y)| ≤
      Real.sqrt (x ⬝ᵥ (D *ᵥ x)) * Real.sqrt (y ⬝ᵥ (D *ᵥ y))) := by
  intro D
  have heig_nn : ∀ k : ι, 0 ≤ hA.eigenvalues k := by
    intro k
    have h1 := hpsd (hA.eigenvectorBasis k : ι → ℝ)
    rw [hA.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul] at h1
    have hnorm : (hA.eigenvectorBasis k : ι → ℝ) ⬝ᵥ (hA.eigenvectorBasis k : ι → ℝ) = 1 := by
      have hin := EuclideanSpace.inner_eq_star_dotProduct (hA.eigenvectorBasis k) (hA.eigenvectorBasis k)
      rw [inner_self_eq_norm_sq_to_K, hA.eigenvectorBasis.orthonormal.1 k] at hin
      simpa using hin.symm
    rw [hnorm, mul_one] at h1
    exact h1
  have hD_quad : ∀ u : ι → ℝ,
      u ⬝ᵥ (D *ᵥ u) = ∑ k : ι, (1 - Real.exp (-τ * hA.eigenvalues k)) *
        ((hA.eigenvectorBasis k : ι → ℝ) ⬝ᵥ u) ^ 2 := by
    intro u
    obtain ⟨h1, _, h3, _⟩ := real_herm_exp_quad hA (-τ) u
    dsimp only [D]
    rw [Matrix.sub_mulVec, one_mulVec, dotProduct_sub, h1, h3, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hbounds : ∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ (D *ᵥ u) ∧ u ⬝ᵥ (D *ᵥ u) ≤ τ * (u ⬝ᵥ (A *ᵥ u)) := by
    intro u
    obtain ⟨_, h2, _, _⟩ := real_herm_exp_quad hA (-τ) u
    rw [hD_quad u, h2, Finset.mul_sum]
    constructor
    · refine Finset.sum_nonneg fun k _ => ?_
      have hsc := one_sub_exp_neg_sq_le (mul_nonneg hτ (heig_nn k))
      have hneg : -(τ * hA.eigenvalues k) = -τ * hA.eigenvalues k := by ring
      rw [hneg] at hsc
      exact mul_nonneg hsc.1 (sq_nonneg _)
    · refine Finset.sum_le_sum fun k _ => ?_
      have hsc := one_sub_exp_neg_sq_le (mul_nonneg hτ (heig_nn k))
      have hneg : -(τ * hA.eigenvalues k) = -τ * hA.eigenvalues k := by ring
      rw [hneg] at hsc
      have hmul := mul_le_mul_of_nonneg_right hsc.2.1 (sq_nonneg ((hA.eigenvectorBasis k : ι → ℝ) ⬝ᵥ u))
      linarith
  refine ⟨hbounds, fun u => ?_, fun x y => ?_⟩
  · obtain ⟨_, h2, _, h4⟩ := real_herm_exp_quad hA (-τ) u
    rw [h4, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hsc := one_sub_exp_neg_sq_le (mul_nonneg hτ (heig_nn k))
    have hneg : -(τ * hA.eigenvalues k) = -τ * hA.eigenvalues k := by ring
    rw [hneg] at hsc
    have hmul := mul_le_mul_of_nonneg_right hsc.2.2 (sq_nonneg ((hA.eigenvectorBasis k : ι → ℝ) ⬝ᵥ u))
    linarith
  · -- Real PSD Cauchy–Schwarz: `∀ s : ℝ, 0 ≤ (x + s • y) ⬝ (D (x + s • y))`!
    have hDH : D.IsHermitian := by
      have htA : (-τ • A).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_smul, hA.eq]; simp
      rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one, (exp_isHermitian htA).eq]
    have hsym : y ⬝ᵥ (D *ᵥ x) = x ⬝ᵥ (D *ᵥ y) := by
      have hDt : Dᵀ = D := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hDH.eq
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hDt, dotProduct_comm]
    have hquad_nn : ∀ s : ℝ, 0 ≤ x ⬝ᵥ (D *ᵥ x) + 2 * s * (x ⬝ᵥ (D *ᵥ y)) + s ^ 2 * (y ⬝ᵥ (D *ᵥ y)) := by
      intro s
      have h := (hbounds (x + s • y)).1
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hsym] at h
      simp only [smul_eq_mul] at h
      linarith
    have hdisc : (x ⬝ᵥ (D *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (D *ᵥ x)) * (y ⬝ᵥ (D *ᵥ y)) := by
      by_cases hy0 : y ⬝ᵥ (D *ᵥ y) = 0
      · have hlin : ∀ s : ℝ, 0 ≤ x ⬝ᵥ (D *ᵥ x) + 2 * s * (x ⬝ᵥ (D *ᵥ y)) := by
          intro s; have := hquad_nn s; rw [hy0, mul_zero, add_zero] at this; exact this
        have hxy0 : x ⬝ᵥ (D *ᵥ y) = 0 := by
          by_contra hne
          have h := hlin (-(x ⬝ᵥ (D *ᵥ x) + 1) / (2 * (x ⬝ᵥ (D *ᵥ y))))
          have hmul : 2 * (-(x ⬝ᵥ (D *ᵥ x) + 1) / (2 * (x ⬝ᵥ (D *ᵥ y)))) * (x ⬝ᵥ (D *ᵥ y)) =
              -(x ⬝ᵥ (D *ᵥ x) + 1) := by field_simp [hne]
          linarith
        rw [hxy0, hy0]; norm_num
      · have hy_pos : 0 < y ⬝ᵥ (D *ᵥ y) := lt_of_le_of_ne (hbounds y).1 (Ne.symm hy0)
        have h := hquad_nn (-(x ⬝ᵥ (D *ᵥ y)) / (y ⬝ᵥ (D *ᵥ y)))
        have hmul := mul_nonneg h hy_pos.le
        have hsimp : (x ⬝ᵥ (D *ᵥ x) + 2 * (-(x ⬝ᵥ (D *ᵥ y)) / (y ⬝ᵥ (D *ᵥ y))) * (x ⬝ᵥ (D *ᵥ y)) +
            (-(x ⬝ᵥ (D *ᵥ y)) / (y ⬝ᵥ (D *ᵥ y))) ^ 2 * (y ⬝ᵥ (D *ᵥ y))) * (y ⬝ᵥ (D *ᵥ y)) =
            (x ⬝ᵥ (D *ᵥ x)) * (y ⬝ᵥ (D *ᵥ y)) - (x ⬝ᵥ (D *ᵥ y)) ^ 2 := by
          field_simp [hy_pos.ne']; ring
        linarith
    rw [← Real.sqrt_mul (hbounds x).1, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hdisc

/-- **Step 5A (Positivity Implies Overlap)**:
    If `A *ᵥ x₀ = 0` and `x₀ ⬝ᵥ (exp (-τ • A) *ᵥ y) ≥ β`, then `x₀ ⬝ᵥ y ≥ β`. -/
theorem positivity_implies_overlap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {x₀ y : ι → ℝ} {τ β : ℝ}
    (hx₀ : A *ᵥ x₀ = 0)
    (hpos : β ≤ x₀ ⬝ᵥ (NormedSpace.exp (-τ • A) *ᵥ y)) :
    β ≤ x₀ ⬝ᵥ y := by
  have hexp_x₀ : NormedSpace.exp (-τ • A) *ᵥ x₀ = x₀ := by
    have h0 : (-τ • A) *ᵥ x₀ = (0 : ℝ) • x₀ := by rw [Matrix.smul_mulVec, hx₀, smul_zero, zero_smul]
    simpa [Real.exp_zero] using exp_mulVec_of_eig h0
  have hsym : x₀ ⬝ᵥ (NormedSpace.exp (-τ • A) *ᵥ y) = x₀ ⬝ᵥ y := by
    have htA : (-τ • A).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_smul, hA.eq]; simp
    have hEH := exp_isHermitian htA
    have hEt : (NormedSpace.exp (-τ • A))ᵀ = NormedSpace.exp (-τ • A) := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hEH.eq
    calc x₀ ⬝ᵥ (NormedSpace.exp (-τ • A) *ᵥ y)
        = (NormedSpace.exp (-τ • A) *ᵥ x₀) ⬝ᵥ y := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hEt]
      _ = x₀ ⬝ᵥ y := by rw [hexp_x₀]
  linarith

/-- **Step 5B (Positivity Implies Spectral Gap, Section 4.3)**:
    Let `A : Matrix ι ι ℝ` be real symmetric PSD with nonpositive off-diagonals (`∀ r ≠ c, A r c ≤ 0`)
    and strictly positive unit ground vector `x₀` (`A *ᵥ x₀ = 0`, `∀ i, 0 < x₀ i`).
    Suppose for every two nonnegative unit vectors `x, y` with `x ⬝ (A x) ≤ g / 100` and
    `y ⬝ (A y) ≤ g / 100`, we have `x ⬝ (exp (-τ • A) y) ≥ β` (for `g, τ, β > 0`).
    Then EVERY eigenvector `v` of `A` orthogonal to `x₀` has eigenvalue `Δ ≥ min (g / 100) (β / τ)`,
    and consequently EVERY vector `u ⊥ x₀` satisfies `min (g / 100) (β / τ) * (u ⬝ u) ≤ u ⬝ (A u)`! -/
theorem positivity_implies_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hpsd : ∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ (A *ᵥ u))
    (hoff : ∀ r c : ι, r ≠ c → A r c ≤ 0)
    {x₀ : ι → ℝ} (hx₀_pos : ∀ i, 0 < x₀ i)
    {g τ β : ℝ} (hτ : 0 < τ)
    (hlink : ∀ x y : ι → ℝ,
      (∀ i, 0 ≤ x i) → x ⬝ᵥ x = 1 → x ⬝ᵥ (A *ᵥ x) ≤ g / 100 →
      (∀ i, 0 ≤ y i) → y ⬝ᵥ y = 1 → y ⬝ᵥ (A *ᵥ y) ≤ g / 100 →
      β ≤ x ⬝ᵥ (NormedSpace.exp (-τ • A) *ᵥ y)) :
    ∀ {v : ι → ℝ} {Δ : ℝ}, v ⬝ᵥ v ≠ 0 → v ⬝ᵥ x₀ = 0 → A *ᵥ v = Δ • v →
      min (g / 100) (β / τ) ≤ Δ := by
  intro v Δ hv_ne hv_orth hv_eig
  by_cases hbig : g / 100 ≤ Δ
  · exact le_trans (min_le_left _ _) hbig
  · push Not at hbig
    -- Decompose `v = pPos - pNeg` with disjoint nonnegative parts:
    let pPos : ι → ℝ := fun i => max (v i) 0
    let pNeg : ι → ℝ := fun i => max (-v i) 0
    have hv_decomp : v = pPos - pNeg := by
      ext i; simp only [pPos, pNeg, Pi.sub_apply]
      by_cases h : 0 ≤ v i
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_sub, neg_neg]
    have hp_nn : ∀ i, 0 ≤ pPos i := fun i => le_max_right _ _
    have hm_nn : ∀ i, 0 ≤ pNeg i := fun i => le_max_right _ _
    have hdisj : ∀ i, pPos i * pNeg i = 0 := fun i => by
      dsimp only [pPos, pNeg]
      by_cases h : 0 ≤ v i
      · rw [max_eq_right (by linarith : -v i ≤ 0), mul_zero]
      · rw [max_eq_right (by linarith : v i ≤ 0), zero_mul]
    have hp_orth_m : pPos ⬝ᵥ pNeg = 0 :=
      Finset.sum_eq_zero fun i _ => hdisj i
    -- Both `pPos` and `pNeg` are nonzero because `v ⬝ x₀ = 0`, `v ≠ 0`, and `x₀ > 0`!
    have hp_pos_norm : 0 < pPos ⬝ᵥ pPos := by
      have hnn : 0 ≤ pPos ⬝ᵥ pPos := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      refine lt_of_le_of_ne hnn (Ne.symm fun hz => ?_)
      have hp0 : ∀ i, pPos i = 0 := fun i => by
        have hle : pPos i * pPos i ≤ ∑ j, pPos j * pPos j :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
        have hsq0 : pPos i * pPos i = 0 := le_antisymm (hle.trans_eq hz) (mul_self_nonneg _)
        exact mul_self_eq_zero.mp hsq0
      have hv_le0 : ∀ i, v i ≤ 0 := fun i => by
        have := hp0 i; dsimp [pPos] at this; exact le_trans (le_max_left (v i) 0) this.le
      have hv0 : ∀ i, v i = 0 := fun i => by
        have hsum0 : ∑ j, (-v j) * x₀ j = 0 := by
          have : ∑ j, (-v j) * x₀ j = -(v ⬝ᵥ x₀) := by
            simp only [dotProduct, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [this, hv_orth, neg_zero]
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
          mul_nonneg (by linarith [hv_le0 j]) (hx₀_pos j).le)).mp hsum0 i (Finset.mem_univ i)
        have := (mul_eq_zero.mp hterm0).resolve_right (hx₀_pos i).ne'
        linarith
      exact hv_ne (Finset.sum_eq_zero fun i _ => by rw [hv0 i, zero_mul])
    have hm_pos_norm : 0 < pNeg ⬝ᵥ pNeg := by
      have hnn : 0 ≤ pNeg ⬝ᵥ pNeg := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      refine lt_of_le_of_ne hnn (Ne.symm fun hz => ?_)
      have hm0 : ∀ i, pNeg i = 0 := fun i => by
        have hle : pNeg i * pNeg i ≤ ∑ j, pNeg j * pNeg j :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
        have hsq0 : pNeg i * pNeg i = 0 := le_antisymm (hle.trans_eq hz) (mul_self_nonneg _)
        exact mul_self_eq_zero.mp hsq0
      have hv_ge0 : ∀ i, 0 ≤ v i := fun i => by
        have := hm0 i; dsimp [pNeg] at this; linarith [le_max_left (-v i) 0]
      have hv0 : ∀ i, v i = 0 := fun i => by
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
          mul_nonneg (hv_ge0 j) (hx₀_pos j).le)).mp hv_orth i (Finset.mem_univ i)
        exact (mul_eq_zero.mp hterm0).resolve_right (hx₀_pos i).ne'
      exact hv_ne (Finset.sum_eq_zero fun i _ => by rw [hv0 i, zero_mul])
    -- Cross term `pPos ⬝ (A pNeg) ≤ 0` and `pNeg ⬝ (A pPos) ≤ 0` by stoquasticity & disjoint support:
    have hcross_pm : pPos ⬝ᵥ (A *ᵥ pNeg) ≤ 0 := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        have : pPos i * (A i i * pNeg i) = A i i * (pPos i * pNeg i) := by ring
        rw [this, hdisj i, mul_zero]
      · have : pPos i * (A i j * pNeg j) = A i j * (pPos i * pNeg j) := by ring
        rw [this]
        exact mul_nonpos_of_nonpos_of_nonneg (hoff i j hij) (mul_nonneg (hp_nn i) (hm_nn j))
    have hcross_mp : pNeg ⬝ᵥ (A *ᵥ pPos) ≤ 0 := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        have : pNeg i * (A i i * pPos i) = A i i * (pPos i * pNeg i) := by ring
        rw [this, hdisj i, mul_zero]
      · have : pNeg i * (A i j * pPos j) = A i j * (pNeg i * pPos j) := by ring
        rw [this]
        exact mul_nonpos_of_nonpos_of_nonneg (hoff i j hij) (mul_nonneg (hm_nn i) (hp_nn j))
    -- Energy of each part is `≤ Δ * ‖p_±‖²`:
    have hp_en : pPos ⬝ᵥ (A *ᵥ pPos) ≤ Δ * (pPos ⬝ᵥ pPos) := by
      have h1 : pPos ⬝ᵥ (A *ᵥ v) = Δ * (pPos ⬝ᵥ v) := by
        rw [hv_eig, dotProduct_smul, smul_eq_mul]
      rw [hv_decomp, Matrix.mulVec_sub, dotProduct_sub, dotProduct_sub, hp_orth_m, sub_zero] at h1
      linarith
    have hm_en : pNeg ⬝ᵥ (A *ᵥ pNeg) ≤ Δ * (pNeg ⬝ᵥ pNeg) := by
      have h1 : pNeg ⬝ᵥ (A *ᵥ v) = Δ * (pNeg ⬝ᵥ v) := by
        rw [hv_eig, dotProduct_smul, smul_eq_mul]
      rw [hv_decomp, Matrix.mulVec_sub, dotProduct_sub, dotProduct_sub,
        dotProduct_comm pNeg pPos, hp_orth_m, zero_sub] at h1
      linarith
    -- Normalize `x = pPos / √(pPos ⬝ pPos)`, `y = pNeg / √(pNeg ⬝ pNeg)`:
    let np := Real.sqrt (pPos ⬝ᵥ pPos)
    let nm := Real.sqrt (pNeg ⬝ᵥ pNeg)
    have hnp_pos : 0 < np := Real.sqrt_pos.mpr hp_pos_norm
    have hnm_pos : 0 < nm := Real.sqrt_pos.mpr hm_pos_norm
    let x : ι → ℝ := np⁻¹ • pPos
    let y : ι → ℝ := nm⁻¹ • pNeg
    have hx_nn : ∀ i, 0 ≤ x i := fun i => mul_nonneg (inv_nonneg.mpr hnp_pos.le) (hp_nn i)
    have hy_nn : ∀ i, 0 ≤ y i := fun i => mul_nonneg (inv_nonneg.mpr hnm_pos.le) (hm_nn i)
    have hx_unit : x ⬝ᵥ x = 1 := by
      dsimp only [x]
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt hp_pos_norm.le, inv_mul_cancel₀ hp_pos_norm.ne']
    have hy_unit : y ⬝ᵥ y = 1 := by
      dsimp only [y]
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt hm_pos_norm.le, inv_mul_cancel₀ hm_pos_norm.ne']
    have hxy_orth : x ⬝ᵥ y = 0 := by
      dsimp only [x, y]
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hp_orth_m, mul_zero, mul_zero]
    have hx_en : x ⬝ᵥ (A *ᵥ x) ≤ Δ := by
      dsimp only [x]
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt hp_pos_norm.le]
      have hmul := mul_le_mul_of_nonneg_left hp_en (inv_nonneg.mpr hp_pos_norm.le)
      have hsimp : (pPos ⬝ᵥ pPos)⁻¹ * (Δ * (pPos ⬝ᵥ pPos)) = Δ := by field_simp [hp_pos_norm.ne']
      linarith
    have hy_en : y ⬝ᵥ (A *ᵥ y) ≤ Δ := by
      dsimp only [y]
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt hm_pos_norm.le]
      have hmul := mul_le_mul_of_nonneg_left hm_en (inv_nonneg.mpr hm_pos_norm.le)
      have hsimp : (pNeg ⬝ᵥ pNeg)⁻¹ * (Δ * (pNeg ⬝ᵥ pNeg)) = Δ := by field_simp [hm_pos_norm.ne']
      linarith
    -- Apply positivity link and Cauchy–Schwarz for `D = 1 - exp (-τ • A) ≤ τ • A`:
    have hβ := hlink x y hx_nn hx_unit (hx_en.trans hbig.le) hy_nn hy_unit (hy_en.trans hbig.le)
    obtain ⟨hD_b, _, hD_cs⟩ := real_psd_heat_diff_bounds hA hpsd hτ.le
    let D := (1 : Matrix ι ι ℝ) - NormedSpace.exp (-τ • A)
    have hDxy : x ⬝ᵥ (D *ᵥ y) = -(x ⬝ᵥ (NormedSpace.exp (-τ • A) *ᵥ y)) := by
      dsimp only [D]
      rw [Matrix.sub_mulVec, one_mulVec, dotProduct_sub, hxy_orth, zero_sub]
    have hβ_le_abs : β ≤ |x ⬝ᵥ (D *ᵥ y)| := by
      rw [hDxy, abs_neg]
      exact hβ.trans (le_abs_self _)
    have hDx : x ⬝ᵥ (D *ᵥ x) ≤ τ * Δ := (hD_b x).2.trans (mul_le_mul_of_nonneg_left hx_en hτ.le)
    have hDy : y ⬝ᵥ (D *ᵥ y) ≤ τ * Δ := (hD_b y).2.trans (mul_le_mul_of_nonneg_left hy_en hτ.le)
    have hΔ_nn : 0 ≤ Δ := by
      have h1 := hpsd x; linarith
    have hcs_le : Real.sqrt (x ⬝ᵥ (D *ᵥ x)) * Real.sqrt (y ⬝ᵥ (D *ᵥ y)) ≤ τ * Δ := by
      calc Real.sqrt (x ⬝ᵥ (D *ᵥ x)) * Real.sqrt (y ⬝ᵥ (D *ᵥ y))
          ≤ Real.sqrt (τ * Δ) * Real.sqrt (τ * Δ) :=
            mul_le_mul (Real.sqrt_le_sqrt hDx) (Real.sqrt_le_sqrt hDy)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = τ * Δ := Real.mul_self_sqrt (mul_nonneg hτ.le hΔ_nn)
    have hβ_le_τΔ : β ≤ τ * Δ := hβ_le_abs.trans ((hD_cs x y).trans hcs_le)
    have hdiv : β / τ ≤ Δ := (div_le_iff₀ hτ).mpr (by linarith)
    exact le_trans (min_le_right _ _) hdiv

/-- **Step 7 Central Overlap Lower Bound (Eq. `eq:positive-link`)**:
    On `ι_C × ι_R`, let `A = H_C ⊗ 1 + 1 ⊗ H_R + V_bd - E_H • 1`, `A_R = H_R - E_R • 1 ≥ 0`,
    and suppose:
    - `H_C`, `H_R`, `V_bd` have nonpositive off-diagonals and `∀ p, V_bd p p - E_H + E_R ≤ M` (`M ≥ 1`),
    - `τ = 1 / (100 * M)`,
    - `x, y : ι_C × ι_R → ℝ` are nonnegative unit vectors with `y ⬝ ((1 ⊗ A_R) y) ≤ M`,
    - `O : Matrix ι_C ι_C ℝ` satisfies `‖(O ⊗ 1) z‖ ≤ ‖z‖` (`opNorm ≤ 1`), `|x ⬝ ((O ⊗ 1) y)| ≥ 9 / 10`,
      and `μ * |O i j| ≤ exp (-τ • H_C) i j` for all `i, j` (with `μ > 0`).
    Then `x ⬝ (exp (-τ • A) y) ≥ (4 / 5) * μ * exp (-τ * M) > 0`! -/
theorem central_overlap_lb
    {ι_C ι_R : Type*} [Fintype ι_C] [DecidableEq ι_C] [Fintype ι_R] [DecidableEq ι_R]
    (H_C : Matrix ι_C ι_C ℝ) (H_R : Matrix ι_R ι_R ℝ) (V_bd : Matrix (ι_C × ι_R) (ι_C × ι_R) ℝ)
    (hHR_herm : H_R.IsHermitian)
    (hHC_off : ∀ i j, i ≠ j → H_C i j ≤ 0)
    (hHR_off : ∀ i j, i ≠ j → H_R i j ≤ 0)
    (hV_off : ∀ p q, p ≠ q → V_bd p q ≤ 0)
    (E_H E_R M : ℝ) (hM1 : 1 ≤ M)
    (hM_diag : ∀ p : ι_C × ι_R, V_bd p p - E_H + E_R ≤ M)
    (hAR_psd : ∀ u : ι_R → ℝ, 0 ≤ u ⬝ᵥ ((H_R - E_R • 1) *ᵥ u))
    (O : Matrix ι_C ι_C ℝ)
    (hO_norm : ∀ u : ι_C → ℝ, (O *ᵥ u) ⬝ᵥ (O *ᵥ u) ≤ u ⬝ᵥ u)
    (μ : ℝ) (hμ : 0 < μ)
    (hHC_dom : ∀ i j : ι_C, μ * |O i j| ≤ NormedSpace.exp (-(1 / (100 * M)) • H_C) i j)
    (x y : ι_C × ι_R → ℝ)
    (hx_nn : ∀ p, 0 ≤ x p) (hy_nn : ∀ p, 0 ≤ y p)
    (hx_unit : x ⬝ᵥ x = 1)
    (hy_en : y ⬝ᵥ (((1 : Matrix ι_C ι_C ℝ) ⊗ₖ (H_R - E_R • 1)) *ᵥ y) ≤ M)
    (hO_ov : (9 / 10 : ℝ) ≤ |x ⬝ᵥ ((O ⊗ₖ (1 : Matrix ι_R ι_R ℝ)) *ᵥ y)|) :
    let H := H_C ⊗ₖ (1 : Matrix ι_R ι_R ℝ) + (1 : Matrix ι_C ι_C ℝ) ⊗ₖ H_R + V_bd
    let A := H - E_H • (1 : Matrix (ι_C × ι_R) (ι_C × ι_R) ℝ)
    let τ := (1 : ℝ) / (100 * M)
    (4 / 5 : ℝ) * μ * Real.exp (-τ * M) ≤ x ⬝ᵥ (NormedSpace.exp (-τ • A) *ᵥ y) := by
  intro H A τ
  have hM_pos : 0 < M := by linarith
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  let A_R := H_R - E_R • (1 : Matrix ι_R ι_R ℝ)
  have hAR_herm : A_R.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, hHR_herm.eq, conjTranspose_smul, conjTranspose_one]
    simp [A_R]
  -- Step 1: Bound `|x ⬝ ((O ⊗ (1 - exp (-τ A_R))) y)| ≤ √(τ * M) = 1/10`:
  let D_R := (1 : Matrix ι_R ι_R ℝ) - NormedSpace.exp (-τ • A_R)
  have hD_R_norm : ((O ⊗ₖ D_R) *ᵥ y) ⬝ᵥ ((O ⊗ₖ D_R) *ᵥ y) ≤ τ * M := by
    -- Factor `O ⊗ D_R = (O ⊗ 1) * (1 ⊗ D_R)`:
    have hfac : (O ⊗ₖ D_R) = (O ⊗ₖ (1 : Matrix ι_R ι_R ℝ)) * ((1 : Matrix ι_C ι_C ℝ) ⊗ₖ D_R) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hfac, ← Matrix.mulVec_mulVec]
    set z : ι_C × ι_R → ℝ := ((1 : Matrix ι_C ι_C ℝ) ⊗ₖ D_R) *ᵥ y
    -- `‖(O ⊗ 1) z‖² ≤ ‖z‖²`:
    have hOz : ((O ⊗ₖ (1 : Matrix ι_R ι_R ℝ)) *ᵥ z) ⬝ᵥ ((O ⊗ₖ (1 : Matrix ι_R ι_R ℝ)) *ᵥ z) ≤ z ⬝ᵥ z := by
      have hslice : ∀ r : ι_R,
          (fun c : ι_C => ((O ⊗ₖ (1 : Matrix ι_R ι_R ℝ)) *ᵥ z) (c, r)) = O *ᵥ (fun c => z (c, r)) := by
        intro r; ext c
        simp only [mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single r]
        · refine Finset.sum_congr rfl fun c' _ => by simp
        · intro r' _ hr'; refine Finset.sum_eq_zero fun c' _ => by simp [Matrix.one_apply_ne (Ne.symm hr')]
        · intro h; exact absurd (Finset.mem_univ r) h
      simp only [dotProduct, Fintype.sum_prod_type]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun r _ => ?_
      have h1 := hO_norm (fun c => z (c, r))
      simpa only [dotProduct, ← hslice r] using h1
    -- `‖(1 ⊗ D_R) y‖² ≤ τ * (y ⬝ ((1 ⊗ A_R) y)) ≤ τ * M`:
    have hz_le : z ⬝ᵥ z ≤ τ * (y ⬝ᵥ (((1 : Matrix ι_C ι_C ℝ) ⊗ₖ A_R) *ᵥ y)) := by
      have hslice_z : ∀ c : ι_C, (fun r : ι_R => z (c, r)) = D_R *ᵥ (fun r => y (c, r)) := by
        intro c; ext r
        simp only [z, mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single c]
        · refine Finset.sum_congr rfl fun r' _ => by simp
        · intro c' _ hc'; refine Finset.sum_eq_zero fun r' _ => by simp [Matrix.one_apply_ne (Ne.symm hc')]
        · intro h; exact absurd (Finset.mem_univ c) h
      have hslice_A : ∀ c : ι_C,
          (fun r : ι_R => (((1 : Matrix ι_C ι_C ℝ) ⊗ₖ A_R) *ᵥ y) (c, r)) = A_R *ᵥ (fun r => y (c, r)) := by
        intro c; ext r
        simp only [mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single c]
        · refine Finset.sum_congr rfl fun r' _ => by simp
        · intro c' _ hc'; refine Finset.sum_eq_zero fun r' _ => by simp [Matrix.one_apply_ne (Ne.symm hc')]
        · intro h; exact absurd (Finset.mem_univ c) h
      obtain ⟨_, hD_sq, _⟩ := real_psd_heat_diff_bounds hAR_herm hAR_psd hτ_pos.le
      simp only [dotProduct, Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      have h1 := hD_sq (fun r => y (c, r))
      dsimp only [D_R] at hslice_z
      simpa only [dotProduct, ← hslice_z c, ← hslice_A c] using h1
    exact hOz.trans (hz_le.trans (mul_le_mul_of_nonneg_left hy_en hτ_pos.le))
  -- Real Cauchy–Schwarz `|x ⬝ w| ≤ √(x ⬝ x) * √(w ⬝ w)`:
  have hcs_real : ∀ u w : ι_C × ι_R → ℝ, |u ⬝ᵥ w| ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (w ⬝ᵥ w) := by
    intro u w
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι_C × ι_R)) u w
    have h1 : (u ⬝ᵥ w) ^ 2 ≤ (u ⬝ᵥ u) * (w ⬝ᵥ w) := by
      simpa only [dotProduct, sq] using hsq
    have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun p _ => mul_self_nonneg _
    rw [← Real.sqrt_mul hu_nn, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h1
  have hdiff_le : |x ⬝ᵥ ((O ⊗ₖ D_R) *ᵥ y)| ≤ 1 / 10 := by
    have h1 := hcs_real x ((O ⊗ₖ D_R) *ᵥ y)
    rw [hx_unit, Real.sqrt_one, one_mul] at h1
    have hτM : τ * M = (1 / 100 : ℝ) := by dsimp only [τ]; field_simp [hM_pos.ne']
    have h2 : Real.sqrt (((O ⊗ₖ D_R) *ᵥ y) ⬝ᵥ ((O ⊗ₖ D_R) *ᵥ y)) ≤ Real.sqrt (1 / 100) :=
      Real.sqrt_le_sqrt (by linarith)
    have h3 : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by norm_num
    linarith
  -- Step 2: Triangle inequality gives `|x ⬝ ((O ⊗ exp (-τ A_R)) y)| ≥ 4 / 5`:
  have hO_exp_ov : (4 / 5 : ℝ) ≤ |x ⬝ᵥ ((O ⊗ₖ NormedSpace.exp (-τ • A_R)) *ᵥ y)| := by
    have hsplit : O ⊗ₖ (1 : Matrix ι_R ι_R ℝ) = O ⊗ₖ NormedSpace.exp (-τ • A_R) + O ⊗ₖ D_R := by
      ext ⟨c₁, r₁⟩ ⟨c₂, r₂⟩
      simp only [D_R, Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply]; ring
    have h1 : x ⬝ᵥ ((O ⊗ₖ (1 : Matrix ι_R ι_R ℝ)) *ᵥ y) =
        x ⬝ᵥ ((O ⊗ₖ NormedSpace.exp (-τ • A_R)) *ᵥ y) + x ⬝ᵥ ((O ⊗ₖ D_R) *ᵥ y) := by
      rw [hsplit, Matrix.add_mulVec, dotProduct_add]
    have htri := abs_add_le (x ⬝ᵥ ((O ⊗ₖ NormedSpace.exp (-τ • A_R)) *ᵥ y))
      (x ⬝ᵥ ((O ⊗ₖ D_R) *ᵥ y))
    rw [← h1] at htri
    linarith
  -- Step 3: Entrywise domination `exp (-τ H_C) ⊗ exp (-τ A_R) ≥_ent μ |O ⊗ exp (-τ A_R)|`:
  have hexp_AR_nn : EntryNonneg (NormedSpace.exp (-τ • A_R)) := by
    refine entryNonneg_exp_of_offDiagNonneg (fun i j hij => ?_)
    simp only [A_R, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hij,
      smul_eq_mul, mul_zero, sub_zero]
    have := hHR_off i j hij; nlinarith
  have hmid : (4 / 5 : ℝ) * μ ≤
      x ⬝ᵥ ((NormedSpace.exp (-τ • H_C) ⊗ₖ NormedSpace.exp (-τ • A_R)) *ᵥ y) := by
    have hmul_abs : μ * |x ⬝ᵥ ((O ⊗ₖ NormedSpace.exp (-τ • A_R)) *ᵥ y)| ≤
        x ⬝ᵥ ((NormedSpace.exp (-τ • H_C) ⊗ₖ NormedSpace.exp (-τ • A_R)) *ᵥ y) := by
      have habs_sum : |x ⬝ᵥ ((O ⊗ₖ NormedSpace.exp (-τ • A_R)) *ᵥ y)| ≤
          ∑ p : ι_C × ι_R, ∑ q : ι_C × ι_R,
            x p * (|O p.1 q.1| * NormedSpace.exp (-τ • A_R) p.2 q.2) * y q := by
        simp only [dotProduct, mulVec, Finset.mul_sum, Matrix.kroneckerMap_apply]
        calc |∑ p, ∑ q, x p * (O p.1 q.1 * NormedSpace.exp (-τ • A_R) p.2 q.2 * y q)|
            ≤ ∑ p, |∑ q, x p * (O p.1 q.1 * NormedSpace.exp (-τ • A_R) p.2 q.2 * y q)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p, ∑ q, |x p * (O p.1 q.1 * NormedSpace.exp (-τ • A_R) p.2 q.2 * y q)| :=
              Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _
          _ = ∑ p, ∑ q, x p * (|O p.1 q.1| * NormedSpace.exp (-τ • A_R) p.2 q.2) * y q := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hx_nn p), abs_of_nonneg (hy_nn q),
                abs_of_nonneg (hexp_AR_nn p.2 q.2)]; ring
      calc μ * |x ⬝ᵥ ((O ⊗ₖ NormedSpace.exp (-τ • A_R)) *ᵥ y)|
          ≤ μ * ∑ p, ∑ q, x p * (|O p.1 q.1| * NormedSpace.exp (-τ • A_R) p.2 q.2) * y q :=
            mul_le_mul_of_nonneg_left habs_sum hμ.le
        _ = ∑ p, ∑ q, x p * ((μ * |O p.1 q.1|) * NormedSpace.exp (-τ • A_R) p.2 q.2 * y q) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
        _ ≤ ∑ p, ∑ q, x p * (NormedSpace.exp (-τ • H_C) p.1 q.1 *
              NormedSpace.exp (-τ • A_R) p.2 q.2 * y q) := by
            refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (hx_nn p)
            refine mul_le_mul_of_nonneg_right ?_ (hy_nn q)
            refine mul_le_mul_of_nonneg_right (hHC_dom p.1 q.1) (hexp_AR_nn p.2 q.2)
        _ = x ⬝ᵥ ((NormedSpace.exp (-τ • H_C) ⊗ₖ NormedSpace.exp (-τ • A_R)) *ᵥ y) := by
            simp only [dotProduct, mulVec, Finset.mul_sum, Matrix.kroneckerMap_apply]
    have h1 := mul_le_mul_of_nonneg_left hO_exp_ov hμ.le
    linarith
  -- Step 4: Multiply by `e^{-τ M}` and apply `heat_kernel_block_domination`!
  have hdom := heat_kernel_block_domination H_C H_R V_bd hHC_off hHR_off hV_off
    E_H E_R M hM_diag hτ_pos.le
  have hquad_dom :
      Real.exp (-τ * M) * (x ⬝ᵥ ((NormedSpace.exp (-τ • H_C) ⊗ₖ NormedSpace.exp (-τ • A_R)) *ᵥ y)) ≤
        x ⬝ᵥ (NormedSpace.exp (-τ • A) *ᵥ y) := by
    have hsm : Real.exp (-τ * M) *
        (x ⬝ᵥ ((NormedSpace.exp (-τ • H_C) ⊗ₖ NormedSpace.exp (-τ • A_R)) *ᵥ y)) =
        x ⬝ᵥ ((Real.exp (-τ * M) • (NormedSpace.exp (-τ • H_C) ⊗ₖ NormedSpace.exp (-τ • A_R))) *ᵥ y) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hsm]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hdom p q) (hy_nn q)) (hx_nn p)
  have hscaled := mul_le_mul_of_nonneg_left hmid (Real.exp_pos (-τ * M)).le
  linarith

end RealSpectralPositivity

/-! ## Section 3: Bipartite Mixed-Spin `(1/2, 1)` Perron–Frobenius & Ground Spin (Step 4) -/

section BipartiteMixedSpin

/-- Basis configuration on `V` sites where site `v` has spin `twoS v / 2`
    (`twoS v = 1` for spin-1/2, `twoS v = 2` for spin-1). Index `j : Fin (twoS v + 1)`
    encodes `S_v^z = twoS v / 2 - j`. -/
abbrev SpinCfg {V : ℕ} (twoS : Fin V → ℕ) := (v : Fin V) → Fin (twoS v + 1)

/-- Eigenvalue of `S^z` at level `j : Fin (d + 1)` for spin `d / 2`: `d / 2 - j`. -/
def szVal (d : ℕ) (j : Fin (d + 1)) : ℝ :=
  (d : ℝ) / 2 - (j.val : ℝ)

/-- Total downward-index sum `∑_v (x v).val` (equivalently `∑_v (twoS v / 2 - S_v^z)`).
    Conserved by every Heisenberg bond `S_u · S_v`. -/
def totalIdx {V : ℕ} {twoS : Fin V → ℕ} (x : SpinCfg twoS) : ℕ :=
  ∑ v : Fin V, (x v).val

/-- Fixed-magnetization sector `{ x : SpinCfg twoS // totalIdx x = K }`. -/
abbrev MagSector {V : ℕ} (twoS : Fin V → ℕ) (K : ℕ) :=
  { x : SpinCfg twoS // totalIdx x = K }

/-- Ladder matrix element `√((j + 1) * (d - j))` for raising `j + 1 → j` (or lowering `j → j + 1`)
    in spin `d / 2`. Strictly positive whenever `j < d`. -/
def ladderCoeff (d j : ℕ) : ℝ :=
  Real.sqrt (((j + 1 : ℕ) : ℝ) * ((d - j : ℕ) : ℝ))

lemma ladderCoeff_pos {d j : ℕ} (hj : j < d) : 0 < ladderCoeff d j := by
  unfold ladderCoeff
  refine Real.sqrt_pos.mpr (mul_pos ?_ ?_)
  · exact_mod_cast Nat.succ_pos j
  · exact_mod_cast Nat.sub_pos_of_lt hj

/-- Single-site `S^x`, `S^y`, `S^z` matrices on `Fin (d + 1)` matching `spinHalfX/Y/Z` (`d = 1`)
    and `spin1X/Y/Z` (`d = 2`). -/
def spinOpX (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.of fun i j =>
    if j.val = i.val + 1 then ((ladderCoeff d i.val / 2 : ℝ) : ℂ)
    else if i.val = j.val + 1 then ((ladderCoeff d j.val / 2 : ℝ) : ℂ)
    else 0

def spinOpY (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.of fun i j =>
    if j.val = i.val + 1 then -Complex.I * ((ladderCoeff d i.val / 2 : ℝ) : ℂ)
    else if i.val = j.val + 1 then Complex.I * ((ladderCoeff d j.val / 2 : ℝ) : ℂ)
    else 0

def spinOpZ (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.of fun i j => if i = j then ((szVal d i : ℝ) : ℂ) else 0

lemma spinOpX_one : spinOpX 1 = spinHalfX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinOpX, spinHalfX, ladderCoeff]

lemma spinOpY_one : spinOpY 1 = spinHalfY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinOpY, spinHalfY, ladderCoeff]

lemma spinOpZ_one : spinOpZ 1 = spinHalfZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spinOpZ, spinHalfZ, szVal]

lemma spinOpX_two : spinOpX 2 = spin1X := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) / 2 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    have hr : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hp : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hp]; linarith
    exact_mod_cast hr
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinOpX, spin1X, ladderCoeff, h11, hs]

lemma spinOpY_two : spinOpY 2 = spin1Y := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) / 2 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    have hr : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hp : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hp]; linarith
    exact_mod_cast hr
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinOpY, spin1Y, ladderCoeff, h11, hs]

lemma spinOpZ_two : spinOpZ 2 = spin1Z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spinOpZ, spin1Z, szVal]

/-- Exact real matrix of the Heisenberg bond `S_u · S_v` (`u ≠ v`) on `SpinCfg twoS`.
    Equals `S_u^z S_v^z + (1/2) (S_u^+ S_v^- + S_u^- S_v^+)`. -/
def mixedBond {V : ℕ} (twoS : Fin V → ℕ) (u v : Fin V) :
    Matrix (SpinCfg twoS) (SpinCfg twoS) ℝ :=
  Matrix.of fun x y =>
    if x = y then szVal (twoS u) (x u) * szVal (twoS v) (x v)
    else if (∀ w : Fin V, w ≠ u → w ≠ v → x w = y w) then
      if (y u).val = (x u).val + 1 ∧ (x v).val = (y v).val + 1 then
        (1 / 2 : ℝ) * ladderCoeff (twoS u) (x u).val * ladderCoeff (twoS v) (y v).val
      else if (x u).val = (y u).val + 1 ∧ (y v).val = (x v).val + 1 then
        (1 / 2 : ℝ) * ladderCoeff (twoS u) (y u).val * ladderCoeff (twoS v) (x v).val
      else 0
    else 0

lemma mixedBond_symm {V : ℕ} (twoS : Fin V → ℕ) (u v : Fin V) :
    (mixedBond twoS u v).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, star_trivial, mixedBond, Matrix.of_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : y ≠ x := Ne.symm hxy
    rw [ite_eq_right hyx, ite_eq_right hxy]
    have hall : (∀ w : Fin V, w ≠ u → w ≠ v → y w = x w) ↔
        (∀ w : Fin V, w ≠ u → w ≠ v → x w = y w) :=
      ⟨fun h w hu hv => (h w hu hv).symm, fun h w hu hv => (h w hu hv).symm⟩
    by_cases hother : ∀ w : Fin V, w ≠ u → w ≠ v → x w = y w
    · rw [ite_eq_left (hall.mpr hother), ite_eq_left hother]
      by_cases h1 : (y u).val = (x u).val + 1 ∧ (x v).val = (y v).val + 1
      · have hnot : ¬ ((x u).val = (y u).val + 1 ∧ (y v).val = (x v).val + 1) := by omega
        rw [ite_eq_left h1, ite_eq_right hnot, ite_eq_left h1]
      · rw [ite_eq_right h1]
        by_cases h2 : (x u).val = (y u).val + 1 ∧ (y v).val = (x v).val + 1
        · rw [ite_eq_left h2, ite_eq_right h1]
        · rw [ite_eq_right h2, ite_eq_right h1]
    · rw [ite_eq_right (fun h => hother (hall.mp h)), ite_eq_right hother]

/-- Every Heisenberg bond `mixedBond twoS u v` (`u ≠ v`) conserves `totalIdx`. -/
lemma mixedBond_eq_zero_of_totalIdx_ne {V : ℕ} (twoS : Fin V → ℕ) {u v : Fin V} (huv : u ≠ v)
    {x y : SpinCfg twoS} (hne : totalIdx x ≠ totalIdx y) :
    mixedBond twoS u v x y = 0 := by
  unfold mixedBond
  rw [Matrix.of_apply]
  have hxy : x ≠ y := fun h => hne (by rw [h])
  rw [ite_eq_right hxy]
  split_ifs with hother h1 h2
  · exfalso; apply hne; unfold totalIdx
    have hsum_eq : ∀ f : SpinCfg twoS,
        ∑ w : Fin V, (f w).val =
          (f u).val + (f v).val + ∑ w ∈ (Finset.univ.erase u).erase v, (f w).val := fun f => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
      ring
    rw [hsum_eq x, hsum_eq y]
    have hrest : ∑ w ∈ (Finset.univ.erase u).erase v, (x w).val =
        ∑ w ∈ (Finset.univ.erase u).erase v, (y w).val :=
      Finset.sum_congr rfl fun w hw => by
        rw [hother w (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw))
          (Finset.ne_of_mem_erase hw)]
    omega
  · exfalso; apply hne; unfold totalIdx
    have hsum_eq : ∀ f : SpinCfg twoS,
        ∑ w : Fin V, (f w).val =
          (f u).val + (f v).val + ∑ w ∈ (Finset.univ.erase u).erase v, (f w).val := fun f => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
      ring
    rw [hsum_eq x, hsum_eq y]
    have hrest : ∑ w ∈ (Finset.univ.erase u).erase v, (x w).val =
        ∑ w ∈ (Finset.univ.erase u).erase v, (y w).val :=
      Finset.sum_congr rfl fun w hw => by
        rw [hother w (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw))
          (Finset.ne_of_mem_erase hw)]
    omega
  · rfl
  · rfl

/-- Exact complex equality: `mixedBond twoS u v` equals `∑_α S_u^α S_v^α`! -/
lemma mixedBond_eq_complex_dot {V : ℕ} (twoS : Fin V → ℕ) {u v : Fin V} (huv : u ≠ v)
    (x y : SpinCfg twoS) :
    ((mixedBond twoS u v x y : ℝ) : ℂ) =
      if ∀ w : Fin V, w ≠ u → w ≠ v → x w = y w then
        spinOpX (twoS u) (x u) (y u) * spinOpX (twoS v) (x v) (y v) +
        spinOpY (twoS u) (x u) (y u) * spinOpY (twoS v) (x v) (y v) +
        spinOpZ (twoS u) (x u) (y u) * spinOpZ (twoS v) (x v) (y v)
      else 0 := by
  by_cases hother : ∀ w : Fin V, w ≠ u → w ≠ v → x w = y w
  · rw [ite_eq_left hother]
    unfold mixedBond spinOpX spinOpY spinOpZ
    simp only [Matrix.of_apply]
    by_cases hxy : x = y
    · subst hxy
      simp
    · rw [ite_eq_right hxy, ite_eq_left hother]
      by_cases h1 : (y u).val = (x u).val + 1 ∧ (x v).val = (y v).val + 1
      · have hu_ne : x u ≠ y u := fun h => by have := congrArg Fin.val h; omega
        have hv_ne : x v ≠ y v := fun h => by have := congrArg Fin.val h; omega
        have hv_n : ¬ (y v).val = (x v).val + 1 := by omega
        simp only [ite_eq_left h1, ite_eq_left h1.1, ite_eq_right hv_n, ite_eq_left h1.2,
          ite_eq_right hu_ne, ite_eq_right hv_ne]
        push_cast
        have hI : (-Complex.I) * Complex.I = (1 : ℂ) := by
          rw [neg_mul, Complex.I_mul_I, neg_neg]
        have hre : (-Complex.I * ((ladderCoeff (twoS u) (x u).val : ℂ) / 2)) *
            (Complex.I * ((ladderCoeff (twoS v) (y v).val : ℂ) / 2)) =
            ((-Complex.I) * Complex.I) * (((ladderCoeff (twoS u) (x u).val : ℂ) / 2) *
              ((ladderCoeff (twoS v) (y v).val : ℂ) / 2)) := by ring
        rw [hre, hI]; ring
      · rw [ite_eq_right h1]
        by_cases h2 : (x u).val = (y u).val + 1 ∧ (y v).val = (x v).val + 1
        · have hu_ne : x u ≠ y u := fun h => by have := congrArg Fin.val h; omega
          have hv_ne : x v ≠ y v := fun h => by have := congrArg Fin.val h; omega
          have hu_n : ¬ (y u).val = (x u).val + 1 := by omega
          simp only [ite_eq_left h2, ite_eq_right hu_n, ite_eq_left h2.1, ite_eq_left h2.2,
            ite_eq_right hu_ne, ite_eq_right hv_ne]
          push_cast
          have hI : Complex.I * (-Complex.I) = (1 : ℂ) := by
            rw [mul_neg, Complex.I_mul_I, neg_neg]
          have : (Complex.I * ((ladderCoeff (twoS u) (y u).val : ℂ) / 2)) *
              (-Complex.I * ((ladderCoeff (twoS v) (x v).val : ℂ) / 2)) =
              (Complex.I * (-Complex.I)) * (((ladderCoeff (twoS u) (y u).val : ℂ) / 2) *
                ((ladderCoeff (twoS v) (x v).val : ℂ) / 2)) := by ring
          rw [this, hI]; ring
        · rw [ite_eq_right h2, Complex.ofReal_zero]
          -- Neither `h1` nor `h2`, and `x ≠ y`, so either `x u ≠ y u` or `x v ≠ y v`:
          have hor : x u ≠ y u ∨ x v ≠ y v := by
            by_contra hall; push Not at hall
            apply hxy; funext w
            by_cases hwu : w = u
            · subst hwu; exact hall.1
            · by_cases hwv : w = v
              · subst hwv; exact hall.2
              · exact hother w hwu hwv
          have hz0 : (if x u = y u then (szVal (twoS u) (x u) : ℂ) else 0) *
              (if x v = y v then (szVal (twoS v) (x v) : ℂ) else 0) = 0 := by
            rcases hor with hu | hv
            · rw [ite_eq_right hu, zero_mul]
            · rw [ite_eq_right hv, mul_zero]
          rw [hz0, add_zero]
          -- Check the remaining off-diagonal cases (`h1` and `h2` both false):
          have hI2 : Complex.I * Complex.I = (-1 : ℂ) := Complex.I_mul_I
          split_ifs <;> try omega
          · -- `y u = x u + 1` and `y v = x v + 1`: `X` term `+`, `Y` term `(-i)(-i) = -1` cancels!
            push_cast
            have : (-Complex.I * ((ladderCoeff (twoS u) (x u).val : ℂ) / 2)) *
                (-Complex.I * ((ladderCoeff (twoS v) (x v).val : ℂ) / 2)) =
                (Complex.I * Complex.I) * (((ladderCoeff (twoS u) (x u).val : ℂ) / 2) *
                  ((ladderCoeff (twoS v) (x v).val : ℂ) / 2)) := by ring
            rw [this, hI2]; ring
          · simp
          · -- `x u = y u + 1` and `x v = y v + 1`: `X` term `+`, `Y` term `i * i = -1` cancels!
            push_cast
            have : (Complex.I * ((ladderCoeff (twoS u) (y u).val : ℂ) / 2)) *
                (Complex.I * ((ladderCoeff (twoS v) (y v).val : ℂ) / 2)) =
                (Complex.I * Complex.I) * (((ladderCoeff (twoS u) (y u).val : ℂ) / 2) *
                  ((ladderCoeff (twoS v) (y v).val : ℂ) / 2)) := by ring
            rw [this, hI2]; ring
          · simp
          · simp
          · simp
          · simp
  · rw [ite_eq_right hother]
    have hxy : x ≠ y := fun h => hother (fun w _ _ => by rw [h])
    unfold mixedBond
    rw [Matrix.of_apply, ite_eq_right hxy, ite_eq_right hother, Complex.ofReal_zero]

/-- Marshall sign `(-1)^(∑_{color v = true} (x v).val)` on a bipartite mixed-spin graph. -/
def marshallPhase {V : ℕ} {twoS : Fin V → ℕ} (color : Fin V → Bool) (x : SpinCfg twoS) : ℝ :=
  (-1 : ℝ) ^ (∑ v : Fin V, if color v then (x v).val else 0)

lemma marshallPhase_sq {V : ℕ} {twoS : Fin V → ℕ} (color : Fin V → Bool) (x : SpinCfg twoS) :
    marshallPhase color x * marshallPhase color x = 1 := by
  unfold marshallPhase
  rw [← sq, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- On a bipartite bond (`color u ≠ color v`), any single-unit transfer flips `marshallPhase`! -/
lemma marshallPhase_mul_transfer {V : ℕ} {twoS : Fin V → ℕ} (color : Fin V → Bool)
    {u v : Fin V} (hcol : color u ≠ color v)
    {x y : SpinCfg twoS}
    (hother : ∀ w : Fin V, w ≠ u → w ≠ v → x w = y w)
    (htrans : ((y u).val = (x u).val + 1 ∧ (x v).val = (y v).val + 1) ∨
              ((x u).val = (y u).val + 1 ∧ (y v).val = (x v).val + 1)) :
    marshallPhase color x * marshallPhase color y = -1 := by
  have huv : u ≠ v := fun h => hcol (by rw [h])
  unfold marshallPhase
  rw [← pow_add]
  have hsum : ∀ f : SpinCfg twoS,
      (∑ w : Fin V, if color w then (f w).val else 0) =
        (if color u then (f u).val else 0) + (if color v then (f v).val else 0) +
        ∑ w ∈ (Finset.univ.erase u).erase v, if color w then (f w).val else 0 := fun f => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
    ring
  have hrest : (∑ w ∈ (Finset.univ.erase u).erase v, if color w then (x w).val else 0) =
      ∑ w ∈ (Finset.univ.erase u).erase v, if color w then (y w).val else 0 :=
    Finset.sum_congr rfl fun w hw => by
      rw [hother w (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw))
        (Finset.ne_of_mem_erase hw)]
  rw [hsum x, hsum y, hrest]
  set R := ∑ w ∈ (Finset.univ.erase u).erase v, if color w then (y w).val else 0
  have hodd : Odd ((if color u then (x u).val else 0) + (if color v then (x v).val else 0) + R +
      ((if color u then (y u).val else 0) + (if color v then (y v).val else 0) + R)) := by
    cases hcu : color u <;> cases hcv : color v
    · exact absurd (hcu.trans hcv.symm) hcol
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rcases htrans with ⟨_, hv⟩ | ⟨_, hv⟩
      · refine ⟨(y v).val + R, by omega⟩
      · refine ⟨(x v).val + R, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rcases htrans with ⟨hu, _⟩ | ⟨hu, _⟩
      · refine ⟨(x u).val + R, by omega⟩
      · refine ⟨(y u).val + R, by omega⟩
    · exact absurd (hcu.trans hcv.symm) hcol
  exact hodd.neg_one_pow

/-- Marshall-signed mixed-spin Hamiltonian on a bipartite edge list with positive weights. -/
def signedMixedHam {V : ℕ} (twoS : Fin V → ℕ) (color : Fin V → Bool)
    (edges : List (Fin V × Fin V)) :
    Matrix (SpinCfg twoS) (SpinCfg twoS) ℝ :=
  Matrix.of fun x y =>
    marshallPhase color x *
      (edges.map fun e => mixedBond twoS e.1 e.2 x y).sum *
    marshallPhase color y

/-- Restriction of `signedMixedHam` to a fixed magnetization sector `MagSector twoS K`. -/
def signedSectorHam {V : ℕ} (twoS : Fin V → ℕ) (color : Fin V → Bool)
    (edges : List (Fin V × Fin V)) (K : ℕ) :
    Matrix (MagSector twoS K) (MagSector twoS K) ℝ :=
  Matrix.of fun x y => signedMixedHam twoS color edges x.1 y.1

lemma signedMixedHam_isHermitian {V : ℕ} (twoS : Fin V → ℕ) (color : Fin V → Bool)
    (edges : List (Fin V × Fin V)) :
    (signedMixedHam twoS color edges).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, star_trivial, signedMixedHam, Matrix.of_apply]
  have hsum : (edges.map fun e => mixedBond twoS e.1 e.2 y x).sum =
      (edges.map fun e => mixedBond twoS e.1 e.2 x y).sum := by
    congr 1; refine List.map_congr_left fun e _ => ?_
    have h := congrFun (congrFun (mixedBond_symm twoS e.1 e.2).eq x) y
    simpa [conjTranspose_apply] using h
  rw [hsum]; ring

lemma signedSectorHam_isHermitian {V : ℕ} (twoS : Fin V → ℕ) (color : Fin V → Bool)
    (edges : List (Fin V × Fin V)) (K : ℕ) :
    (signedSectorHam twoS color edges K).IsHermitian := by
  ext x y
  have h := congrFun (congrFun (signedMixedHam_isHermitian twoS color edges).eq x.1) y.1
  simpa [signedSectorHam, conjTranspose_apply] using h

/-- **Stoquasticity of Bipartite Mixed-Spin Heisenberg Hamiltonians**:
    Every off-diagonal entry of `signedMixedHam` is `≤ 0`! -/
lemma signedMixedHam_stoquastic {V : ℕ} (twoS : Fin V → ℕ) (color : Fin V → Bool)
    (edges : List (Fin V × Fin V))
    (hbip : ∀ e ∈ edges, color e.1 ≠ color e.2) :
    ∀ x y : SpinCfg twoS, x ≠ y → signedMixedHam twoS color edges x y ≤ 0 := by
  intro x y hxy
  unfold signedMixedHam
  rw [Matrix.of_apply]
  have hterm : ∀ e ∈ edges,
      marshallPhase color x * mixedBond twoS e.1 e.2 x y * marshallPhase color y ≤ 0 := by
    intro e he
    have hcol := hbip e he
    unfold mixedBond
    rw [Matrix.of_apply, ite_eq_right hxy]
    split_ifs with hother h1 h2
    · have hph := marshallPhase_mul_transfer color hcol hother (Or.inl h1)
      have hre : marshallPhase color x *
          ((1 / 2 : ℝ) * ladderCoeff (twoS e.1) (x e.1).val * ladderCoeff (twoS e.2) (y e.2).val) *
          marshallPhase color y =
          (marshallPhase color x * marshallPhase color y) *
          ((1 / 2 : ℝ) * ladderCoeff (twoS e.1) (x e.1).val * ladderCoeff (twoS e.2) (y e.2).val) := by ring
      rw [hre, hph]
      have hnn : 0 ≤ (1 / 2 : ℝ) * ladderCoeff (twoS e.1) (x e.1).val * ladderCoeff (twoS e.2) (y e.2).val := by
        unfold ladderCoeff; positivity
      linarith
    · have hph := marshallPhase_mul_transfer color hcol hother (Or.inr h2)
      have hre : marshallPhase color x *
          ((1 / 2 : ℝ) * ladderCoeff (twoS e.1) (y e.1).val * ladderCoeff (twoS e.2) (x e.2).val) *
          marshallPhase color y =
          (marshallPhase color x * marshallPhase color y) *
          ((1 / 2 : ℝ) * ladderCoeff (twoS e.1) (y e.1).val * ladderCoeff (twoS e.2) (x e.2).val) := by ring
      rw [hre, hph]
      have hnn : 0 ≤ (1 / 2 : ℝ) * ladderCoeff (twoS e.1) (y e.1).val * ladderCoeff (twoS e.2) (x e.2).val := by
        unfold ladderCoeff; positivity
      linarith
    · simp
    · simp
  -- Pull `marshallPhase` into the list sum and apply termwise `≤ 0`:
  have hlist : ∀ l : List (Fin V × Fin V),
      (∀ e ∈ l, marshallPhase color x * mixedBond twoS e.1 e.2 x y * marshallPhase color y ≤ 0) →
      marshallPhase color x * (l.map fun e => mixedBond twoS e.1 e.2 x y).sum * marshallPhase color y ≤ 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hl e List.mem_cons_self
      have h2 := ih fun e' he' => hl e' (List.mem_cons_of_mem _ he')
      have hdist : marshallPhase color x *
          (mixedBond twoS e.1 e.2 x y + (rest.map fun e => mixedBond twoS e.1 e.2 x y).sum) *
          marshallPhase color y =
          marshallPhase color x * mixedBond twoS e.1 e.2 x y * marshallPhase color y +
          marshallPhase color x * (rest.map fun e => mixedBond twoS e.1 e.2 x y).sum *
          marshallPhase color y := by ring
      linarith
  exact hlist edges hterm

/-- Single-step strict negativity along an edge `(u, v)` with `color u ≠ color v` when transferring
    1 unit of downward index from `u` to `v` (decreasing `x u` by 1 and increasing `x v` by 1). -/
lemma signedMixedHam_neg_of_edge_transfer {V : ℕ} (twoS : Fin V → ℕ) (color : Fin V → Bool)
    (edges : List (Fin V × Fin V))
    (hbip : ∀ e ∈ edges, color e.1 ≠ color e.2)
    {u v : Fin V} (hedge : (u, v) ∈ edges ∨ (v, u) ∈ edges)
    {x y : SpinCfg twoS}
    (hother : ∀ w : Fin V, w ≠ u → w ≠ v → x w = y w)
    (hu : (x u).val = (y u).val + 1)
    (hv : (y v).val = (x v).val + 1) :
    x ≠ y ∧ signedMixedHam twoS color edges x y < 0 := by
  have hxy : x ≠ y := fun h => by have := congrArg (fun f : SpinCfg twoS => (f u).val) h; omega
  refine ⟨hxy, ?_⟩
  have hterm_nonpos : ∀ e ∈ edges,
      marshallPhase color x * mixedBond twoS e.1 e.2 x y * marshallPhase color y ≤ 0 := by
    intro e he
    have h1 := signedMixedHam_stoquastic twoS color [e] (fun e' he' => by
      simp only [List.mem_singleton] at he'; rw [he']; exact hbip e he) x y hxy
    simpa [signedMixedHam] using h1
  have hterm_neg : ∀ e : Fin V × Fin V, (e = (u, v) ∨ e = (v, u)) → e ∈ edges →
      marshallPhase color x * mixedBond twoS e.1 e.2 x y * marshallPhase color y < 0 := by
    intro e he_uv he
    have hcol := hbip e he
    rcases he_uv with rfl | rfl
    · have hph := marshallPhase_mul_transfer color hcol hother (Or.inr ⟨hu, hv⟩)
      have hnot1 : ¬ ((y u).val = (x u).val + 1 ∧ (x v).val = (y v).val + 1) := by omega
      unfold mixedBond
      rw [Matrix.of_apply, ite_eq_right hxy, ite_eq_left hother, ite_eq_right hnot1,
        ite_eq_left ⟨hu, hv⟩]
      have hre : marshallPhase color x *
          ((1 / 2 : ℝ) * ladderCoeff (twoS u) (y u).val * ladderCoeff (twoS v) (x v).val) *
          marshallPhase color y =
          (marshallPhase color x * marshallPhase color y) *
          ((1 / 2 : ℝ) * ladderCoeff (twoS u) (y u).val * ladderCoeff (twoS v) (x v).val) := by ring
      rw [hre, hph]
      have hl1 : 0 < ladderCoeff (twoS u) (y u).val := ladderCoeff_pos (by have := (x u).isLt; omega)
      have hl2 : 0 < ladderCoeff (twoS v) (x v).val := ladderCoeff_pos (by have := (y v).isLt; omega)
      nlinarith
    · have hother' : ∀ w : Fin V, w ≠ v → w ≠ u → x w = y w := fun w h1 h2 => hother w h2 h1
      have hph := marshallPhase_mul_transfer color hcol hother' (Or.inl ⟨hv, hu⟩)
      unfold mixedBond
      rw [Matrix.of_apply, ite_eq_right hxy, ite_eq_left hother', ite_eq_left ⟨hv, hu⟩]
      have hre : marshallPhase color x *
          ((1 / 2 : ℝ) * ladderCoeff (twoS v) (x v).val * ladderCoeff (twoS u) (y u).val) *
          marshallPhase color y =
          (marshallPhase color x * marshallPhase color y) *
          ((1 / 2 : ℝ) * ladderCoeff (twoS v) (x v).val * ladderCoeff (twoS u) (y u).val) := by ring
      rw [hre, hph]
      have hl1 : 0 < ladderCoeff (twoS v) (x v).val := ladderCoeff_pos (by have := (y v).isLt; omega)
      have hl2 : 0 < ladderCoeff (twoS u) (y u).val := ladderCoeff_pos (by have := (x u).isLt; omega)
      nlinarith
  have hsum_neg : ∀ l : List (Fin V × Fin V),
      (∀ e ∈ l, marshallPhase color x * mixedBond twoS e.1 e.2 x y * marshallPhase color y ≤ 0) →
      (∃ e ∈ l, marshallPhase color x * mixedBond twoS e.1 e.2 x y * marshallPhase color y < 0) →
      marshallPhase color x * (l.map fun e => mixedBond twoS e.1 e.2 x y).sum * marshallPhase color y < 0 := by
    intro l hl hex
    induction l with
    | nil => rcases hex with ⟨_, h, _⟩; simp at h
    | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hdist : marshallPhase color x *
          (mixedBond twoS e.1 e.2 x y + (rest.map fun e => mixedBond twoS e.1 e.2 x y).sum) *
          marshallPhase color y =
          marshallPhase color x * mixedBond twoS e.1 e.2 x y * marshallPhase color y +
          marshallPhase color x * (rest.map fun e => mixedBond twoS e.1 e.2 x y).sum *
          marshallPhase color y := by ring
      rw [hdist]
      rcases hex with ⟨e₀, he₀, hlt₀⟩
      rcases List.mem_cons.mp he₀ with rfl | hrest
      · have hrest_le : marshallPhase color x * (rest.map fun e => mixedBond twoS e.1 e.2 x y).sum *
            marshallPhase color y ≤ 0 := by
          have hsub : ∀ rs : List (Fin V × Fin V),
              (∀ e' ∈ rs, marshallPhase color x * mixedBond twoS e'.1 e'.2 x y * marshallPhase color y ≤ 0) →
              marshallPhase color x * (rs.map fun e => mixedBond twoS e.1 e.2 x y).sum *
                marshallPhase color y ≤ 0 := by
            intro rs hrs
            induction rs with
            | nil => simp
            | cons e' tl ih' =>
              simp only [List.map_cons, List.sum_cons]
              have ha := hrs e' List.mem_cons_self
              have hb := ih' fun e'' he'' => hrs e'' (List.mem_cons_of_mem _ he'')
              have hd : marshallPhase color x *
                  (mixedBond twoS e'.1 e'.2 x y + (tl.map fun e'' => mixedBond twoS e''.1 e''.2 x y).sum) *
                  marshallPhase color y =
                  marshallPhase color x * mixedBond twoS e'.1 e'.2 x y * marshallPhase color y +
                  marshallPhase color x * (tl.map fun e'' => mixedBond twoS e''.1 e''.2 x y).sum *
                  marshallPhase color y := by ring
              linarith
          exact hsub rest fun e' he' => hl e' (List.mem_cons_of_mem _ he')
        linarith
      · have h1 := hl e List.mem_cons_self
        have h2 := ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) ⟨e₀, hrest, hlt₀⟩
        linarith
  unfold signedMixedHam; rw [Matrix.of_apply]
  refine hsum_neg edges hterm_nonpos ?_
  rcases hedge with h1 | h2
  · exact ⟨(u, v), h1, hterm_neg (u, v) (Or.inl rfl) h1⟩
  · exact ⟨(v, u), h2, hterm_neg (v, u) (Or.inr rfl) h2⟩

/-- Transfer 1 unit of downward index from site `a` to site `b` (`a ≠ b`) in `SpinCfg twoS`. -/
def transferCfg {V : ℕ} {twoS : Fin V → ℕ} (x : SpinCfg twoS)
    {a b : Fin V} (hab : a ≠ b) (ha : 0 < (x a).val) (hb : (x b).val < twoS b) :
    SpinCfg twoS := fun w =>
  if hw_a : w = a then ⟨(x a).val - 1, by subst hw_a; have := (x w).isLt; omega⟩
  else if hw_b : w = b then ⟨(x b).val + 1, by subst hw_b; omega⟩
  else x w

lemma totalIdx_transferCfg {V : ℕ} {twoS : Fin V → ℕ} (x : SpinCfg twoS)
    {a b : Fin V} (hab : a ≠ b) (ha : 0 < (x a).val) (hb : (x b).val < twoS b) :
    totalIdx (transferCfg x hab ha hb) = totalIdx x := by
  unfold totalIdx
  have hsplit : ∀ f : SpinCfg twoS,
      ∑ w : Fin V, (f w).val =
        (f a).val + (f b).val + ∑ w ∈ (Finset.univ.erase a).erase b, (f w).val := fun f => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    ring
  rw [hsplit, hsplit]
  have ha' : (transferCfg x hab ha hb a).val = (x a).val - 1 := by simp [transferCfg]
  have hb' : (transferCfg x hab ha hb b).val = (x b).val + 1 := by simp [transferCfg, hab.symm]
  have hrest : ∑ w ∈ (Finset.univ.erase a).erase b, (transferCfg x hab ha hb w).val =
      ∑ w ∈ (Finset.univ.erase a).erase b, (x w).val :=
    Finset.sum_congr rfl fun w hw => by
      have hwb : w ≠ b := Finset.ne_of_mem_erase hw
      have hwa : w ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
      simp [transferCfg, hwa, hwb]
  rw [ha', hb', hrest]; omega

/-- Single-step reachability on `MagSector twoS K` via negative off-diagonal entries of `signedSectorHam`. -/
private def SectorStep {V : ℕ} (twoS : Fin V → ℕ) (color : Fin V → Bool)
    (edges : List (Fin V × Fin V)) (K : ℕ) (x y : MagSector twoS K) : Prop :=
  x ≠ y ∧ signedSectorHam twoS color edges K x y < 0

/-- Extract a duplicate-free simple path `q` from `a` to `b` in any connected graph! -/
private lemma strip_dup_path {α : Type*} [DecidableEq α] {adj : α → α → Prop} :
    ∀ (n : ℕ) (p : List α), p.length ≤ n → List.IsChain adj p →
      ∀ a b : α, p.head? = some a → p.getLast? = some b →
        ∃ q : List α, q.Nodup ∧ q.head? = some a ∧ q.getLast? = some b ∧
          List.IsChain adj q ∧ ∀ z ∈ q, z ∈ p := by
  intro n
  induction n with
  | zero =>
    intro p hp _ a _ hh
    cases p with
    | nil => simp at hh
    | cons _ _ => simp at hp
  | succ n ih =>
    intro p hp hch a b hh hl
    cases p with
    | nil => simp at hh
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      cases xs with
      | nil => exact ⟨[x], by simp, rfl, hl, by simp, fun _ hz => hz⟩
      | cons y ys =>
        have hxy : adj x y := (List.isChain_cons_cons.mp hch).1
        have hch_xs : List.IsChain adj (y :: ys) := (List.isChain_cons_cons.mp hch).2
        have hl_xs : (y :: ys).getLast? = some b := by simpa [List.getLast?_cons_cons] using hl
        by_cases hx : x ∈ y :: ys
        · obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hx
          have hlen_sub : (x :: l₂).length ≤ n := by
            have h1 : (y :: ys).length ≤ n := by simp only [List.length_cons] at hp ⊢; omega
            have h2 := congrArg List.length heq
            simp only [List.length_append, List.length_cons] at h1 h2 ⊢
            omega
          have hch_sub : List.IsChain adj (x :: l₂) := by
            rw [heq] at hch_xs
            exact (List.isChain_append.mp hch_xs).2.1
          have hl_sub : (x :: l₂).getLast? = some b := by
            rw [heq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hl_xs
            exact hl_xs
          obtain ⟨q, hq_nd, hq_h, hq_l, hq_c, hq_sub⟩ :=
            ih (x :: l₂) hlen_sub hch_sub x b rfl hl_sub
          refine ⟨q, hq_nd, hq_h, hq_l, hq_c, fun z hz => ?_⟩
          have hz2 : z ∈ x :: l₂ := hq_sub z hz
          have hz_ys : z ∈ y :: ys := by rw [heq]; exact List.mem_append_right l₁ hz2
          exact List.mem_cons_of_mem x hz_ys
        · have hlen_xs : (y :: ys).length ≤ n := by simp only [List.length_cons] at hp ⊢; omega
          obtain ⟨q, hq_nd, hq_h, hq_l, hq_c, hq_sub⟩ :=
            ih (y :: ys) hlen_xs hch_xs y b rfl hl_xs
          cases q with
          | nil => simp at hq_h
          | cons q0 qs =>
            simp only [List.head?_cons, Option.some.injEq] at hq_h
            rw [hq_h] at hq_nd hq_l hq_c hq_sub
            refine ⟨x :: y :: qs, List.nodup_cons.mpr ⟨fun hmem => hx (hq_sub x hmem), hq_nd⟩,
              rfl, by simpa [List.getLast?_cons_cons] using hq_l,
              List.isChain_cons_cons.mpr ⟨hxy, hq_c⟩, fun z hz => ?_⟩
            rcases List.mem_cons.mp hz with rfl | hrest
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem x (hq_sub z hrest)

private lemma exists_nodup_path {α : Type*} [DecidableEq α] {adj : α → α → Prop}
    {a b : α} (hreach : Relation.ReflTransGen adj a b) :
    ∃ p : List α, p.Nodup ∧ p.head? = some a ∧ p.getLast? = some b ∧ List.IsChain adj p := by
  by_cases hab : a = b
  · subst hab; exact ⟨[a], by simp⟩
  obtain ⟨mid, hchain⟩ := reflTransGen_to_isChain hreach hab
  have hlast : ((a :: mid) ++ [b]).getLast? = some b := by
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
  obtain ⟨q, hq_nd, hq_h, hq_l, hq_c, _⟩ :=
    strip_dup_path ((a :: mid) ++ [b]).length ((a :: mid) ++ [b]) le_rfl hchain a b rfl hlast
  exact ⟨q, hq_nd, hq_h, hq_l, hq_c⟩

/-- **15-Line Unit Transport Along Any Simple Path** (`twoS v ≥ 1` on every site!):
    Moves 1 unit of downward index from the start `a` (`0 < (x a).val`) to the end `b`
    (`(x b).val < twoS b`) of any duplicate-free path `p` in `edges`, preserving every other site! -/
private lemma transport_unit_along_path {V : ℕ} {twoS : Fin V → ℕ} (htwoS : ∀ v, 1 ≤ twoS v)
    (color : Fin V → Bool) (edges : List (Fin V × Fin V))
    (hbip : ∀ e ∈ edges, color e.1 ≠ color e.2)
    (K : ℕ) :
    ∀ (p : List (Fin V)), p.Nodup →
      List.IsChain (fun u v => (u, v) ∈ edges ∨ (v, u) ∈ edges) p →
      ∀ (a b : Fin V) (hab : a ≠ b), p.head? = some a → p.getLast? = some b →
      ∀ (x : MagSector twoS K) (ha : 0 < (x.1 a).val) (hb : (x.1 b).val < twoS b),
        Relation.ReflTransGen (SectorStep twoS color edges K) x
          ⟨transferCfg x.1 hab ha hb, (totalIdx_transferCfg x.1 hab ha hb).trans x.2⟩ := by
  intro p
  induction p with
  | nil => intro _ _ _ _ _ hh; simp at hh
  | cons u rest ih =>
    intro hnd hchain a b hab hh hl x ha hb
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      exact absurd hl hab
    | cons v tl =>
      have hnd_uv : u ∉ v :: tl := (List.nodup_cons.mp hnd).1
      have hnd_rest : (v :: tl).Nodup := (List.nodup_cons.mp hnd).2
      have hchain_uv : (u, v) ∈ edges ∨ (v, u) ∈ edges :=
        (List.isChain_cons_cons.mp hchain).1
      have hchain_rest : List.IsChain (fun p q => (p, q) ∈ edges ∨ (q, p) ∈ edges) (v :: tl) :=
        (List.isChain_cons_cons.mp hchain).2
      have huv : u ≠ v := fun h => hnd_uv (by rw [h]; exact List.mem_cons_self ..)
      have hl_rest : (v :: tl).getLast? = some b := by
        simpa [List.getLast?_cons_cons] using hl
      cases tl with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl_rest
        subst hl_rest
        -- Direct 1-edge step `u → v`!
        refine Relation.ReflTransGen.single ?_
        have hneg := signedMixedHam_neg_of_edge_transfer twoS color edges hbip hchain_uv
          (x := x.1) (y := transferCfg x.1 hab ha hb)
          (fun w hwu hwv => by simp [transferCfg, hwu, hwv])
          (by simp [transferCfg]; omega)
          (by simp [transferCfg, hab.symm])
        exact ⟨fun h => hneg.1 (congrArg Subtype.val h), hneg.2⟩
      | cons w tl' =>
        have hvb : v ≠ b := by
          intro h; subst h
          have hb_tl : v ∈ w :: tl' := by
            have hl2 : (w :: tl').getLast? = some v := by simpa [List.getLast?_cons_cons] using hl_rest
            exact List.mem_of_getLast? hl2
          exact (List.nodup_cons.mp hnd_rest).1 hb_tl
        by_cases hv_lt : (x.1 v).val < twoS v
        · -- Case 1: `x v < twoS v`. First step `u → v`, then IH from `v` to `b`!
          let x1 : MagSector twoS K :=
            ⟨transferCfg x.1 huv ha hv_lt, (totalIdx_transferCfg x.1 huv ha hv_lt).trans x.2⟩
          have hstep1 : SectorStep twoS color edges K x x1 := by
            have hneg := signedMixedHam_neg_of_edge_transfer twoS color edges hbip hchain_uv
              (x := x.1) (y := x1.1)
              (fun z hzu hzv => by simp [x1, transferCfg, hzu, hzv])
              (by simp [x1, transferCfg]; omega)
              (by simp [x1, transferCfg, huv.symm])
            exact ⟨fun h => hneg.1 (congrArg Subtype.val h), hneg.2⟩
          have hx1_v : 0 < (x1.1 v).val := by simp [x1, transferCfg, huv.symm]
          have hx1_b : (x1.1 b).val < twoS b := by
            have hbu : b ≠ u := hab.symm
            have hbv : b ≠ v := hvb.symm
            simpa [x1, transferCfg, hbu, hbv] using hb
          have hreach2 := ih hnd_rest hchain_rest v b hvb rfl hl_rest x1 hx1_v hx1_b
          have heq_end : (⟨transferCfg x1.1 hvb hx1_v hx1_b,
              (totalIdx_transferCfg x1.1 hvb hx1_v hx1_b).trans x1.2⟩ : MagSector twoS K) =
              ⟨transferCfg x.1 hab ha hb, (totalIdx_transferCfg x.1 hab ha hb).trans x.2⟩ := by
            apply Subtype.ext; funext z; apply Fin.ext
            by_cases hzu : z = u
            · subst hzu; simp [x1, transferCfg, huv, hab]
            · by_cases hzv : z = v
              · subst hzv; simp [x1, transferCfg, hzu, hvb]
              · by_cases hzb : z = b
                · subst hzb; simp [x1, transferCfg, hzu, hzv]
                · simp [x1, transferCfg, hzu, hzv, hzb]
          rw [heq_end] at hreach2
          exact Relation.ReflTransGen.head hstep1 hreach2
        · -- Case 2: `x v = twoS v ≥ 1 > 0`. First IH from `v` to `b`, then step `u → v`!
          have hv_pos : 0 < (x.1 v).val := by have := htwoS v; omega
          let x1 : MagSector twoS K :=
            ⟨transferCfg x.1 hvb hv_pos hb, (totalIdx_transferCfg x.1 hvb hv_pos hb).trans x.2⟩
          have hreach1 := ih hnd_rest hchain_rest v b hvb rfl hl_rest x hv_pos hb
          have hx1_u : 0 < (x1.1 u).val := by
            simpa [x1, transferCfg, huv, hab] using ha
          have hx1_v : (x1.1 v).val < twoS v := by
            simp [x1, transferCfg]; have := (x.1 v).isLt; omega
          have hstep2 : SectorStep twoS color edges K x1
              ⟨transferCfg x.1 hab ha hb, (totalIdx_transferCfg x.1 hab ha hb).trans x.2⟩ := by
            have hneg := signedMixedHam_neg_of_edge_transfer twoS color edges hbip hchain_uv
              (x := x1.1) (y := transferCfg x.1 hab ha hb)
              (fun z hzu hzv => by
                by_cases hzb : z = b
                · subst hzb; simp [x1, transferCfg, hzu, hzv]
                · simp [x1, transferCfg, hzu, hzv, hzb])
              (by simp [x1, transferCfg, huv, hab]; omega)
              (by simp [x1, transferCfg, huv.symm, hvb]; omega)
            exact ⟨fun h => hneg.1 (congrArg Subtype.val h), hneg.2⟩
          exact Relation.ReflTransGen.tail hreach1 hstep2

/-- **Irreducibility of Every Fixed-Magnetization Sector on Any Connected Bipartite Mixed-Spin Graph**:
    Every pair `x, y : MagSector twoS K` is connected by negative off-diagonal transitions of
    `signedSectorHam`! -/
theorem signedSectorHam_irreducible {V : ℕ} {twoS : Fin V → ℕ} (htwoS : ∀ v, 1 ≤ twoS v)
    (color : Fin V → Bool) (edges : List (Fin V × Fin V))
    (hbip : ∀ e ∈ edges, color e.1 ≠ color e.2)
    (hconn : ∀ u v : Fin V, Relation.ReflTransGen (fun p q => (p, q) ∈ edges ∨ (q, p) ∈ edges) u v)
    (K : ℕ) :
    ∀ x y : MagSector twoS K, Relation.ReflTransGen (SectorStep twoS color edges K) x y := by
  let l1 : SpinCfg twoS → SpinCfg twoS → ℕ := fun x y =>
    ∑ w : Fin V, ((x w).val - (y w).val) + ∑ w : Fin V, ((y w).val - (x w).val)
  suffices h : ∀ d : ℕ, ∀ x y : MagSector twoS K, l1 x.1 y.1 ≤ d →
      Relation.ReflTransGen (SectorStep twoS color edges K) x y from
    fun x y => h (l1 x.1 y.1) x y le_rfl
  intro d
  induction d with
  | zero =>
    intro x y hd
    have heq : x = y := by
      apply Subtype.ext; funext w; apply Fin.ext
      have h1 : (x.1 w).val - (y.1 w).val = 0 := by
        have hle : (x.1 w).val - (y.1 w).val ≤ ∑ v : Fin V, ((x.1 v).val - (y.1 v).val) :=
          Finset.single_le_sum (f := fun v : Fin V => (x.1 v).val - (y.1 v).val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
        dsimp only [l1] at hd; omega
      have h2 : (y.1 w).val - (x.1 w).val = 0 := by
        have hle : (y.1 w).val - (x.1 w).val ≤ ∑ v : Fin V, ((y.1 v).val - (x.1 v).val) :=
          Finset.single_le_sum (f := fun v : Fin V => (y.1 v).val - (x.1 v).val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
        dsimp only [l1] at hd; omega
      omega
    subst heq; exact Relation.ReflTransGen.refl
  | succ d ih =>
    intro x y hd
    by_cases hxy : x = y
    · subst hxy; exact Relation.ReflTransGen.refl
    · -- Since `x ≠ y` and `totalIdx x = totalIdx y`, there exist `a, b` with `x a > y a` and `x b < y b`!
      have hne_val : ∃ w : Fin V, (x.1 w).val ≠ (y.1 w).val := by
        by_contra hall; push Not at hall
        exact hxy (Subtype.ext (funext fun w => Fin.ext (hall w)))
      have hex_a : ∃ a : Fin V, (y.1 a).val < (x.1 a).val := by
        by_contra hall; push Not at hall
        have hle : ∀ w : Fin V, (x.1 w).val ≤ (y.1 w).val := hall
        have hsum_eq : ∑ w : Fin V, (x.1 w).val = ∑ w : Fin V, (y.1 w).val := x.2.trans y.2.symm
        obtain ⟨w₀, hw₀⟩ := hne_val
        have hlt : (x.1 w₀).val < (y.1 w₀).val := lt_of_le_of_ne (hle w₀) hw₀
        have hsum_lt : ∑ w : Fin V, (x.1 w).val < ∑ w : Fin V, (y.1 w).val :=
          Finset.sum_lt_sum (fun w _ => hle w) ⟨w₀, Finset.mem_univ w₀, hlt⟩
        omega
      have hex_b : ∃ b : Fin V, (x.1 b).val < (y.1 b).val := by
        by_contra hall; push Not at hall
        have hle : ∀ w : Fin V, (y.1 w).val ≤ (x.1 w).val := hall
        have hsum_eq : ∑ w : Fin V, (y.1 w).val = ∑ w : Fin V, (x.1 w).val := y.2.trans x.2.symm
        obtain ⟨w₀, hw₀⟩ := hne_val
        have hlt : (y.1 w₀).val < (x.1 w₀).val := lt_of_le_of_ne (hle w₀) hw₀.symm
        have hsum_lt : ∑ w : Fin V, (y.1 w).val < ∑ w : Fin V, (x.1 w).val :=
          Finset.sum_lt_sum (fun w _ => hle w) ⟨w₀, Finset.mem_univ w₀, hlt⟩
        omega
      obtain ⟨a, ha_gt⟩ := hex_a
      obtain ⟨b, hb_lt⟩ := hex_b
      have hab : a ≠ b := fun h => by subst h; omega
      have ha0 : 0 < (x.1 a).val := by omega
      have hb_cap : (x.1 b).val < twoS b := by have := (y.1 b).isLt; omega
      obtain ⟨p, hp_nd, hp_h, hp_l, hp_c⟩ := exists_nodup_path (hconn a b)
      let x' : MagSector twoS K :=
        ⟨transferCfg x.1 hab ha0 hb_cap, (totalIdx_transferCfg x.1 hab ha0 hb_cap).trans x.2⟩
      have hstep := transport_unit_along_path htwoS color edges hbip K p hp_nd hp_c a b hab hp_h hp_l x ha0 hb_cap
      have hl1_drop : l1 x'.1 y.1 + 2 = l1 x.1 y.1 := by
        dsimp only [l1]
        have hsplit : ∀ f : Fin V → ℕ,
            ∑ w : Fin V, f w = f a + f b + ∑ w ∈ (Finset.univ.erase a).erase b, f w := fun f => by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
          ring
        rw [hsplit (fun w => (x'.1 w).val - (y.1 w).val),
          hsplit (fun w => (y.1 w).val - (x'.1 w).val),
          hsplit (fun w => (x.1 w).val - (y.1 w).val),
          hsplit (fun w => (y.1 w).val - (x.1 w).val)]
        have hr1 : ∑ w ∈ (Finset.univ.erase a).erase b, ((x'.1 w).val - (y.1 w).val) =
            ∑ w ∈ (Finset.univ.erase a).erase b, ((x.1 w).val - (y.1 w).val) :=
          Finset.sum_congr rfl fun w hw => by
            have hwb := Finset.ne_of_mem_erase hw
            have hwa := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
            simp [x', transferCfg, hwa, hwb]
        have hr2 : ∑ w ∈ (Finset.univ.erase a).erase b, ((y.1 w).val - (x'.1 w).val) =
            ∑ w ∈ (Finset.univ.erase a).erase b, ((y.1 w).val - (x.1 w).val) :=
          Finset.sum_congr rfl fun w hw => by
            have hwb := Finset.ne_of_mem_erase hw
            have hwa := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
            simp [x', transferCfg, hwa, hwb]
        have hxa : (x'.1 a).val = (x.1 a).val - 1 := by simp [x', transferCfg]
        have hxb : (x'.1 b).val = (x.1 b).val + 1 := by simp [x', transferCfg, hab.symm]
        rw [hr1, hr2, hxa, hxb]; omega
      exact hstep.trans (ih x' y (by omega))

/-- **Step 4 Main Theorem (`mixed_bipartite_perron_frobenius`, Section 4.3)**:
    On ANY connected bipartite mixed-spin graph `(V, twoS, color, edges)` with `twoS v ≥ 1`,
    in every nonempty magnetization sector `K`:
    1. `signedSectorHam` has a unique strictly positive unit ground state `ψ_K`,
    2. `ψ_K` has strictly positive inner product with every nonzero nonnegative vector `φ` in sector `K`,
    3. `signedSectorHam` has a strict positive spectral gap `Δ_K > 0` on `ψ_K^⊥`,
    4. For every `τ > 0`, every entry of `NormedSpace.exp (-τ • signedSectorHam)` is strictly positive! -/
theorem mixed_bipartite_perron_frobenius {V : ℕ} {twoS : Fin V → ℕ} (htwoS : ∀ v, 1 ≤ twoS v)
    (color : Fin V → Bool) (edges : List (Fin V × Fin V))
    (hbip : ∀ e ∈ edges, color e.1 ≠ color e.2)
    (hconn : ∀ u v : Fin V, Relation.ReflTransGen (fun p q => (p, q) ∈ edges ∨ (q, p) ∈ edges) u v)
    (K : ℕ) [Nonempty (MagSector twoS K)] :
    let H_K := signedSectorHam twoS color edges K
    let hH_K := signedSectorHam_isHermitian twoS color edges K
    let E₀ := Finset.inf' Finset.univ Finset.univ_nonempty hH_K.eigenvalues
    (∃ ψ : MagSector twoS K → ℝ,
      (∀ x, 0 < ψ x) ∧
      (ψ ⬝ᵥ ψ = 1) ∧
      (H_K *ᵥ ψ = E₀ • ψ) ∧
      (∀ u, H_K *ᵥ u = E₀ • u → ∃ c : ℝ, u = c • ψ) ∧
      (∃ Δ : ℝ, 0 < Δ ∧ ∀ u, u ⬝ᵥ ψ = 0 → (E₀ + Δ) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (H_K *ᵥ u)) ∧
      (∀ φ : MagSector twoS K → ℝ, (∀ x, 0 ≤ φ x) → (∃ x, 0 < φ x) → 0 < ψ ⬝ᵥ φ)) ∧
    (∀ τ : ℝ, 0 < τ → EntryPos (NormedSpace.exp (-τ • H_K))) := by
  intro H_K hH_K E₀
  have hoff : ∀ x y : MagSector twoS K, x ≠ y → H_K x y ≤ 0 := fun x y hxy =>
    signedMixedHam_stoquastic twoS color edges hbip x.1 y.1 (fun h => hxy (Subtype.ext h))
  have hirr : ∀ x y : MagSector twoS K, Relation.ReflTransGen (fun a b => a ≠ b ∧ H_K a b < 0) x y :=
    signedSectorHam_irreducible htwoS color edges hbip hconn K
  obtain ⟨ψ, hψ_pos, hψ_unit, hψ_eig, hψ_uniq, hψ_gap⟩ :=
    perron_frobenius_stoquastic hH_K hoff hirr
  refine ⟨⟨ψ, hψ_pos, hψ_unit, hψ_eig, hψ_uniq, hψ_gap, ?_⟩, fun τ hτ => ?_⟩
  · intro φ hφ_nn ⟨x₀, hx₀⟩
    have hterm : ψ x₀ * φ x₀ ≤ ∑ x : MagSector twoS K, ψ x * φ x :=
      Finset.single_le_sum (fun x _ => mul_nonneg (hψ_pos x).le (hφ_nn x)) (Finset.mem_univ x₀)
    exact lt_of_lt_of_le (mul_pos (hψ_pos x₀) hx₀) hterm
  · exact exp_neg_pos_of_stoquastic_irreducible hoff hirr hτ

/-- **Single-Cell Singlet Positivity in the Marshall-Signed Basis**:
    On a diamond cell `(a, D, b) ∈ CellIdx = Fin 2 × Fin 3 × Fin 2` with `color a = color b ≠ color D`,
    the Marshall-signed `cellSinglet` is real, nonnegative, supported exclusively on `a + D + b = 2`
    (`S^z = 0`), and strictly positive on `(0, 2, 0), (0, 1, 1), (1, 1, 0), (1, 0, 1)`! -/
lemma cellSinglet_marshall_nonneg (cTips : Bool) (x : CellIdx) :
    let sign : ℝ := (-1 : ℝ) ^ ((if cTips then x.1.val + x.2.2.val else x.2.1.val))
    (cellSinglet x).im = 0 ∧
    0 ≤ sign * (cellSinglet x).re ∧
    (x = (0, 2, 0) → 0 < sign * (cellSinglet x).re) ∧
    (cellSinglet x ≠ 0 → x.1.val + x.2.1.val + x.2.2.val = 2) := by
  intro sign
  rcases x with ⟨a, D, b⟩
  fin_cases a <;> fin_cases D <;> fin_cases b <;> cases cTips <;>
    simp [sign, cellSinglet] <;> positivity

end BipartiteMixedSpin

end

end QMC.DiamondWires.StarPerron
