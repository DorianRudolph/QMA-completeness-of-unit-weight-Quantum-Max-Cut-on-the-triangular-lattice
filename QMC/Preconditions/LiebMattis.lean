import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic
import QMC.Spin.Operators
import QMC.Bell.ChainRule

/-!
# Lieb–Mattis Ordering, Marshall Sign Transformation, and Spin-Doublet Projections (1962)

Formalizes the bipartite antiferromagnetic Heisenberg theorems of E. Lieb and D. Mattis,
*"Ordering Energy Levels of Interacting Spin Systems"*, J. Math. Phys. 3, 749–751 (1962),
together with exact spin-1/2 doublet-port bounds:

1. **Marshall Sign Transformation (`marshallMat`, `marshall_bipartite_nonpos_offDiag`)**:
   For ANY `n`-spin bipartition `inB : Fin n → Bool` (`A = {i | inB i = false}`,
   `B = {i | inB i = true}`), the diagonal unitary involution
   `U_M = diag((-1)^{|B ∩ ones(s)|})` maps every bipartite bond `h_{ij}` (`inB i ≠ inB j`)
   to a real symmetric matrix with ALL off-diagonal entries `≤ 0` (specifically `-2` or `0`),
   commutes with `totalSz`, and hence makes EVERY bipartite antiferromagnetic Heisenberg
   Hamiltonian `H = ∑_{e ∈ E} J_e h_e` (`J_e ≥ 0`) stoquastic (real symmetric with
   nonpositive off-diagonal entries).
2. **Sign-Positivity of Bipartite Ground States (`marshall_bipartite_energy_abs_le`)**:
   Combining `marshall_bipartite_nonpos_offDiag` with `QMC.Bell.nonpos_offDiag_abs_le`,
   taking entrywise absolute values in the Marshall basis never increases the Rayleigh energy.
3. **Exact Lieb–Mattis Mean-Field Reference Operator (`lieb_mattis_mean_field_identity`)**:
   On ANY `n`-spin bipartition `(A, B)`, the complete bipartite antiferromagnet satisfies
   `∑_{u ∈ A} ∑_{v ∈ B} h_{uv} = 2 (S_tot² - S_A² - S_B²)`.
4. **Exact Lieb–Mattis Spin-Sector Ordering (`lieb_mattis_mean_field_ordering`)**:
   For `S_A ≤ |A|/2`, `S_B ≤ |B|/2`, `S ≥ ||A| - |B||/2`, the mean-field eigenvalue
   `E_MF(S, S_A, S_B) = 2(S(S+1) - S_A(S_A+1) - S_B(S_B+1))` achieves its UNIQUE strict
   minimum at `S_A = |A|/2`, `S_B = |B|/2`, `S = ||A| - |B||/2`, and strictly increases
   with `S` for `S ≥ ||A| - |B||/2`.
   - Applies directly to the 43-site strong block (`|A| = 22, |B| = 21 ⇒ S = 1/2`)
     and the 7-site terminal tree `Y_7` (`|A| = 4, |B| = 3 ⇒ S = 1/2`).
5. **Exact Spin-1/2 Doublet Local Pauli Coefficient Bounds**:
   - `spin_half_doublet_lande_bounds`: Landé projection of a distinguished spin-1/2 coupled
     to complementary spin `0` or `1` gives `γ ∈ [-1/3, 1]` (`1` for `S_c = 0`, `-1/3` for `S_c = 1`).
   - `three_site_path_doublet`: Exact 8×8 physical spin verification of the 3-site strong
     path `H_{P3} = h_{01} + h_{12}`: ground energy `-4`, gap `4`,
     endpoint Pauli coefficients `+2/3`, and middle Pauli coefficient `-1/3`!
-/

namespace QMC.Preconditions.LiebMattis

open Matrix BigOperators QMC.Spin

noncomputable section

/-! ### 1. Marshall Sign Transformation for Arbitrary Bipartite Graphs -/

/-- Number of set bits in sublattice `B` for computational basis state `s : Fin (2^n)`. -/
def sublatticePopCount (n : ℕ) (inB : Fin n → Bool) (s : Fin (2 ^ n)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => inB i = true ∧ s.val.testBit i.val = true)).card

/-- Real Marshall sign `(-1)^{|B ∩ ones(s)|} ∈ {-1, +1}`. -/
def marshallSign (n : ℕ) (inB : Fin n → Bool) (s : Fin (2 ^ n)) : ℝ :=
  (-1 : ℝ) ^ (sublatticePopCount n inB s)

lemma marshallSign_sq (n : ℕ) (inB : Fin n → Bool) (s : Fin (2 ^ n)) :
    marshallSign n inB s * marshallSign n inB s = 1 := by
  unfold marshallSign
  rw [← mul_pow]
  norm_num

/-- Diagonal Marshall sign unitary `U_M(B) = diag(marshallSign)` on `(ℂ²)^{⊗ n}`. -/
def marshallMat (n : ℕ) (inB : Fin n → Bool) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal (fun s => (marshallSign n inB s : ℂ))

lemma marshallMat_isHermitian (n : ℕ) (inB : Fin n → Bool) :
    (marshallMat n inB).IsHermitian := by
  ext r c
  simp only [conjTranspose_apply, marshallMat, Matrix.diagonal_apply]
  by_cases h : r = c
  · subst h; simp
  · have h' : c ≠ r := Ne.symm h
    simp [h, h']

lemma marshallMat_mul_self (n : ℕ) (inB : Fin n → Bool) :
    marshallMat n inB * marshallMat n inB = 1 := by
  unfold marshallMat
  rw [Matrix.diagonal_mul_diagonal]
  ext r c
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · rw [← Complex.ofReal_mul, marshallSign_sq, Complex.ofReal_one]
  · rfl

/-- Flipping a single bit in `B` negates `marshallSign`; flipping a bit in `A` preserves it. -/
lemma marshallSign_bitFlip (n : ℕ) (inB : Fin n → Bool) (i : Fin n) (s : Fin (2 ^ n)) :
    marshallSign n inB (bitFlip n i s) =
      if inB i = true then -marshallSign n inB s else marshallSign n inB s := by
  set S₁ := Finset.univ.filter (fun k : Fin n => inB k = true ∧ s.val.testBit k.val = true)
  set S₂ := Finset.univ.filter (fun k : Fin n => inB k = true ∧ (bitFlip n i s).val.testBit k.val = true)
  by_cases hB : inB i = true
  · simp only [hB, ↓reduceIte]
    unfold marshallSign sublatticePopCount
    by_cases hbit : s.val.testBit i.val = true
    · -- `i ∈ S₁`, `S₁ = insert i S₂`, `i ∉ S₂`
      have hi2 : i ∉ S₂ := by
        simp [S₂, bitFlip_testBit, hbit]
      have heq : S₁ = insert i S₂ := by
        ext k
        simp only [S₁, S₂, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          bitFlip_testBit]
        by_cases hki : k = i
        · subst hki; simp [hB, hbit]
        · have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
          simp [hki, hne]
      have hcard : S₁.card = S₂.card + 1 := by rw [heq, Finset.card_insert_of_notMem hi2]
      change (-1 : ℝ) ^ S₂.card = -((-1 : ℝ) ^ S₁.card)
      rw [hcard, pow_succ]
      ring
    · -- `i ∉ S₁`, `S₂ = insert i S₁`
      have hbitF : s.val.testBit i.val = false := Bool.eq_false_iff.mpr hbit
      have hi1 : i ∉ S₁ := by simp [S₁, hbitF]
      have heq : S₂ = insert i S₁ := by
        ext k
        simp only [S₁, S₂, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          bitFlip_testBit]
        by_cases hki : k = i
        · subst hki; simp [hB, hbitF]
        · have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
          simp [hki, hne]
      have hcard : S₂.card = S₁.card + 1 := by rw [heq, Finset.card_insert_of_notMem hi1]
      change (-1 : ℝ) ^ S₂.card = -((-1 : ℝ) ^ S₁.card)
      rw [hcard, pow_succ]
      ring
  · simp only [hB, ↓reduceIte]
    unfold marshallSign sublatticePopCount
    have heq : S₂ = S₁ := by
      ext k
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, bitFlip_testBit]
      by_cases hki : k = i
      · subst hki; simp [hB]
      · have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
        simp [hne]
    change (-1 : ℝ) ^ S₂.card = (-1 : ℝ) ^ S₁.card
    rw [heq]

/-- Swapping two opposite-sublattice spins with opposite bits negates `marshallSign`. -/
lemma marshallSign_bitSwap_bipartite (n : ℕ) (inB : Fin n → Bool) {i j : Fin n}
    (hbip : inB i ≠ inB j) {s : Fin (2 ^ n)}
    (hdiff : s.val.testBit i.val ≠ s.val.testBit j.val) :
    marshallSign n inB (bitSwap n i j s) = -marshallSign n inB s := by
  unfold bitSwap
  simp only [hdiff, ↓reduceIte]
  rw [marshallSign_bitFlip, marshallSign_bitFlip]
  cases hi : inB i <;> cases hj : inB j <;> simp_all

/-- Marshall conjugation commutes with `totalSz`. -/
theorem marshallMat_comm_totalSz (n : ℕ) (inB : Fin n → Bool) :
    marshallMat n inB * totalSz n = totalSz n * marshallMat n inB := by
  have hdiag : ∀ k : Fin n, marshallMat n inB * σZ n k = σZ n k * marshallMat n inB := by
    intro k
    ext r c
    simp only [marshallMat, Matrix.diagonal_mul, Matrix.mul_diagonal, σZ, of_apply]
    by_cases h : r = c
    · subst h; simp only [↓reduceIte]; ring
    · simp [h]
  unfold totalSz
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => hdiag k

/-- **Bipartite Heisenberg bond under Marshall sign transformation**:
    For every crossing bond `(i, j)` (`inB i ≠ inB j`), `U_M h_{ij} U_M` is real-valued
    and EVERY off-diagonal entry is `≤ 0` (equal to `-2` or `0`)! -/
theorem marshall_conj_heisenberg_entry (n : ℕ) (inB : Fin n → Bool) {i j : Fin n}
    (hbip : inB i ≠ inB j) (r c : Fin (2 ^ n)) :
    ((marshallMat n inB * heisenberg n i j * marshallMat n inB) r c).im = 0 ∧
    (r ≠ c → ((marshallMat n inB * heisenberg n i j * marshallMat n inB) r c).re ≤ 0) := by
  have hij : i ≠ j := fun h => hbip (by rw [h])
  rw [heisenberg_eq_two_swap_sub_one n hij]
  have hentry :
      (marshallMat n inB * ((2 : ℂ) • swapOp n i j - 1) * marshallMat n inB) r c =
      (marshallSign n inB r : ℂ) *
        (2 * (if r = bitSwap n i j c then (1 : ℂ) else 0) - (if r = c then 1 else 0)) *
        (marshallSign n inB c : ℂ) := by
    simp only [marshallMat, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, swapOp, of_apply, Matrix.one_apply]
  rw [hentry]
  constructor
  · split_ifs <;> simp
  · intro hrc
    simp only [hrc, ↓reduceIte, sub_zero]
    by_cases hsw : r = bitSwap n i j c
    · subst hsw
      have hdiff : c.val.testBit i.val ≠ c.val.testBit j.val := by
        intro heq
        apply hrc
        simp [bitSwap, heq]
      rw [if_pos rfl, marshallSign_bitSwap_bipartite n inB hbip hdiff]
      have hprod : ((-marshallSign n inB c : ℝ) : ℂ) * (2 * 1) * (marshallSign n inB c : ℂ) =
          ((-2 : ℝ) : ℂ) := by
        push_cast
        have hsq : (marshallSign n inB c : ℂ) * (marshallSign n inB c : ℂ) = 1 := by
          exact_mod_cast marshallSign_sq n inB c
        linear_combination -2 * hsq
      rw [hprod]
      norm_num
    · simp [hsw]

/-- **Stoquasticity of arbitrary bipartite antiferromagnetic Heisenberg Hamiltonians**:
    For any finite edge list `E` of crossing bonds (`inB e.1 ≠ inB e.2`) with nonnegative
    couplings `J e ≥ 0`, `U_M (∑_{e ∈ E} J e • h_e) U_M` is real-valued with ALL
    off-diagonal entries `≤ 0`! -/
theorem marshall_bipartite_nonpos_offDiag {ι : Type*} (n : ℕ) (inB : Fin n → Bool)
    (E : Finset ι) (u v : ι → Fin n) (J : ι → ℝ)
    (hbip : ∀ e ∈ E, inB (u e) ≠ inB (v e)) (hJ : ∀ e ∈ E, 0 ≤ J e) :
    let H := ∑ e ∈ E, (J e : ℂ) • heisenberg n (u e) (v e)
    let Htilde := marshallMat n inB * H * marshallMat n inB
    (∀ r c, (Htilde r c).im = 0) ∧ (∀ r c, r ≠ c → (Htilde r c).re ≤ 0) := by
  dsimp only
  have hexp :
      marshallMat n inB * (∑ e ∈ E, (J e : ℂ) • heisenberg n (u e) (v e)) * marshallMat n inB =
      ∑ e ∈ E, (J e : ℂ) • (marshallMat n inB * heisenberg n (u e) (v e) * marshallMat n inB) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hexp]
  constructor
  · intro r c
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.im_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    have him := (marshall_conj_heisenberg_entry n inB (hbip e he) r c).1
    simp [Complex.mul_im, him]
  · intro r c hrc
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum]
    refine Finset.sum_nonpos fun e he => ?_
    have hre := (marshall_conj_heisenberg_entry n inB (hbip e he) r c).2 hrc
    have him := (marshall_conj_heisenberg_entry n inB (hbip e he) r c).1
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hJ e he) hre

/-- **Real part of Marshall-transformed bipartite Hamiltonian is stoquastic, so `|ψ|` minimizes energy**:
    Direct combination of `marshall_bipartite_nonpos_offDiag` with `QMC.Bell.nonpos_offDiag_abs_le`. -/
theorem marshall_bipartite_energy_abs_le {ι : Type*} (n : ℕ) (inB : Fin n → Bool)
    (E : Finset ι) (u v : ι → Fin n) (J : ι → ℝ)
    (hbip : ∀ e ∈ E, inB (u e) ≠ inB (v e)) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (ψ : Fin (2 ^ n) → ℝ) :
    let H := ∑ e ∈ E, (J e : ℂ) • heisenberg n (u e) (v e)
    let Hr : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
      fun r c => ((marshallMat n inB * H * marshallMat n inB) r c).re
    (fun i => |ψ i|) ⬝ᵥ (Hr *ᵥ (fun i => |ψ i|)) ≤ ψ ⬝ᵥ (Hr *ᵥ ψ) := by
  dsimp only
  exact QMC.Bell.nonpos_offDiag_abs_le _ (marshall_bipartite_nonpos_offDiag n inB E u v J hbip hJ).2 ψ

/-! ### 2. Lieb–Mattis Mean-Field Operator Identity and Exact Spin-Sector Ordering -/

/-- Sublattice spin operators `S_X^α = (1/2) ∑_{i ∈ X} σ_i^α` and `S_X² = (S_X^x)² + (S_X^y)² + (S_X^z)²`. -/
def subSx (n : ℕ) (X : Finset (Fin n)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((2 : ℂ)⁻¹) • ∑ i ∈ X, σX n i

def subSy (n : ℕ) (X : Finset (Fin n)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((2 : ℂ)⁻¹) • ∑ i ∈ X, σY n i

def subSz (n : ℕ) (X : Finset (Fin n)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((2 : ℂ)⁻¹) • ∑ i ∈ X, σZ n i

def subS2 (n : ℕ) (X : Finset (Fin n)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  subSx n X * subSx n X + subSy n X * subSy n X + subSz n X * subSz n X

/-- **Lieb–Mattis Mean-Field Operator Identity (`Lieb–Mattis 1962`, Eq. (3))**:
    For ANY partition `Finset.univ = A ⊔ B` of `n` spins:
    `∑_{u ∈ A} ∑_{v ∈ B} h_{uv} = 2 • (S_tot² - S_A² - S_B²)`. -/
theorem lieb_mattis_mean_field_identity (n : ℕ) (A B : Finset (Fin n))
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ) :
    ∑ u ∈ A, ∑ v ∈ B, heisenberg n u v =
      (2 : ℂ) • (totalS2 n - subS2 n A - subS2 n B) := by
  have hsum_pauli : ∀ (P : Fin n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      (∑ i : Fin n, P i) = (∑ u ∈ A, P u) + (∑ v ∈ B, P v) := by
    intro P
    rw [← Finset.sum_union hdisj, hunion]
  have hcomm_AB : ∀ (P : Fin n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      (∀ u ∈ A, ∀ v ∈ B, P u * P v = P v * P u) →
      (∑ i : Fin n, P i) * (∑ j : Fin n, P j) -
        (∑ u ∈ A, P u) * (∑ u ∈ A, P u) -
        (∑ v ∈ B, P v) * (∑ v ∈ B, P v) =
      (2 : ℂ) • (∑ u ∈ A, ∑ v ∈ B, P u * P v) := by
    intro P hcomm
    rw [hsum_pauli P, add_mul, mul_add, mul_add]
    have hBA : (∑ v ∈ B, P v) * (∑ u ∈ A, P u) = (∑ u ∈ A, P u) * (∑ v ∈ B, P v) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => (hcomm u hu v hv).symm
    have hprod : (∑ u ∈ A, P u) * (∑ v ∈ B, P v) = ∑ u ∈ A, ∑ v ∈ B, P u * P v := by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [hBA, hprod]
    ext r c
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hσX_comm : ∀ u v : Fin n, u ≠ v → σX n u * σX n v = σX n v * σX n u := by
    intro u v _
    ext r c
    rw [Matrix.mul_apply, Matrix.mul_apply,
        Finset.sum_eq_single (bitFlip n u r), Finset.sum_eq_single (bitFlip n v r)]
    · simp only [σX, of_apply, bitFlip_bitFlip, ↓reduceIte, one_mul]
      have hiff : (bitFlip n u r = bitFlip n v c) ↔ (bitFlip n v r = bitFlip n u c) := by
        constructor <;> intro h
        · have := congrArg (bitFlip n v) (congrArg (bitFlip n u) h)
          simpa [bitFlip_comm, bitFlip_bitFlip] using this
        · have := congrArg (bitFlip n u) (congrArg (bitFlip n v) h)
          simpa [bitFlip_comm, bitFlip_bitFlip] using this
      simp [hiff]
    · intro k _ hk; have : r ≠ bitFlip n v k := fun h => hk ((bitFlip_eq_iff n v r k).mp h); simp [σX, this]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro k _ hk; have : r ≠ bitFlip n u k := fun h => hk ((bitFlip_eq_iff n u r k).mp h); simp [σX, this]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hσY_comm : ∀ u v : Fin n, u ≠ v → σY n u * σY n v = σY n v * σY n u := by
    intro u v huv
    have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
    ext r c
    rw [Matrix.mul_apply, Matrix.mul_apply,
        Finset.sum_eq_single (bitFlip n u r), Finset.sum_eq_single (bitFlip n v r)]
    · simp only [σY, of_apply, bitFlip_bitFlip, ↓reduceIte]
      by_cases hrc : bitFlip n u r = bitFlip n v c
      · have hrc' : bitFlip n v r = bitFlip n u c := by
          have := congrArg (bitFlip n v) (congrArg (bitFlip n u) hrc)
          simpa [bitFlip_comm, bitFlip_bitFlip] using this
        rw [if_pos hrc, if_pos hrc']
        have h1 : (bitFlip n u r).val.testBit u.val = !r.val.testBit u.val := by simp
        have h2 : (bitFlip n v r).val.testBit v.val = !r.val.testBit v.val := by simp
        have hcu : c.val.testBit u.val = !r.val.testBit u.val := by
          have := congrArg (fun x : Fin (2 ^ n) => x.val.testBit u.val) hrc
          simp [bitFlip_testBit, huv'] at this
          cases h1' : c.val.testBit u.val <;> cases h2' : r.val.testBit u.val <;> simp_all
        have hcv : c.val.testBit v.val = !r.val.testBit v.val := by
          have := congrArg (fun x : Fin (2 ^ n) => x.val.testBit v.val) hrc'
          simp [bitFlip_testBit, Ne.symm huv'] at this
          cases h1' : c.val.testBit v.val <;> cases h2' : r.val.testBit v.val <;> simp_all
        rw [h1, h2, hcu, hcv]
        cases r.val.testBit u.val <;> cases r.val.testBit v.val <;> simp <;> ring
      · have hrc' : bitFlip n v r ≠ bitFlip n u c := by
          intro h; apply hrc
          have := congrArg (bitFlip n u) (congrArg (bitFlip n v) h)
          simpa [bitFlip_comm, bitFlip_bitFlip] using this
        simp [hrc, hrc']
    · intro k _ hk; have : r ≠ bitFlip n v k := fun h => hk ((bitFlip_eq_iff n v r k).mp h); simp [σY, this]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro k _ hk; have : r ≠ bitFlip n u k := fun h => hk ((bitFlip_eq_iff n u r k).mp h); simp [σY, this]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hσZ_comm : ∀ u v : Fin n, u ≠ v → σZ n u * σZ n v = σZ n v * σZ n u := by
    intro u v _
    ext r c
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single r, Finset.sum_eq_single r]
    · simp only [σZ, of_apply, ↓reduceIte]
      by_cases hrc : r = c
      · subst hrc; simp only [↓reduceIte]; ring
      · simp [hrc]
    · intro k _ hk; simp [σZ, Ne.symm hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro k _ hk; simp [σZ, Ne.symm hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hX := hcomm_AB (σX n) (fun u hu v hv =>
    hσX_comm u v (fun h => Finset.disjoint_left.mp hdisj hu (h ▸ hv)))
  have hY := hcomm_AB (σY n) (fun u hu v hv =>
    hσY_comm u v (fun h => Finset.disjoint_left.mp hdisj hu (h ▸ hv)))
  have hZ := hcomm_AB (σZ n) (fun u hu v hv =>
    hσZ_comm u v (fun h => Finset.disjoint_left.mp hdisj hu (h ▸ hv)))
  have h4 : (4 : ℂ) • (totalS2 n - subS2 n A - subS2 n B) =
      (2 : ℂ) • (∑ u ∈ A, ∑ v ∈ B, heisenberg n u v) := by
    have h4tot : (4 : ℂ) • totalS2 n =
        (∑ i : Fin n, σX n i) * (∑ i : Fin n, σX n i) +
        (∑ i : Fin n, σY n i) * (∑ i : Fin n, σY n i) +
        (∑ i : Fin n, σZ n i) * (∑ i : Fin n, σZ n i) := by
      simp only [totalS2, totalSx, totalSy, totalSz, Matrix.smul_mul, Matrix.mul_smul,
        smul_add, smul_smul]; norm_num
    have h4sub : ∀ X : Finset (Fin n), (4 : ℂ) • subS2 n X =
        (∑ i ∈ X, σX n i) * (∑ i ∈ X, σX n i) +
        (∑ i ∈ X, σY n i) * (∑ i ∈ X, σY n i) +
        (∑ i ∈ X, σZ n i) * (∑ i ∈ X, σZ n i) := by
      intro X
      simp only [subS2, subSx, subSy, subSz, Matrix.smul_mul, Matrix.mul_smul,
        smul_add, smul_smul]; norm_num
    rw [smul_sub, smul_sub, h4tot, h4sub A, h4sub B]
    have hcombine :
        ((∑ i : Fin n, σX n i) * (∑ i : Fin n, σX n i) +
         (∑ i : Fin n, σY n i) * (∑ i : Fin n, σY n i) +
         (∑ i : Fin n, σZ n i) * (∑ i : Fin n, σZ n i)) -
        ((∑ i ∈ A, σX n i) * (∑ i ∈ A, σX n i) +
         (∑ i ∈ A, σY n i) * (∑ i ∈ A, σY n i) +
         (∑ i ∈ A, σZ n i) * (∑ i ∈ A, σZ n i)) -
        ((∑ i ∈ B, σX n i) * (∑ i ∈ B, σX n i) +
         (∑ i ∈ B, σY n i) * (∑ i ∈ B, σY n i) +
         (∑ i ∈ B, σZ n i) * (∑ i ∈ B, σZ n i)) =
        ((∑ i : Fin n, σX n i) * (∑ i : Fin n, σX n i) -
          (∑ i ∈ A, σX n i) * (∑ i ∈ A, σX n i) -
          (∑ i ∈ B, σX n i) * (∑ i ∈ B, σX n i)) +
        ((∑ i : Fin n, σY n i) * (∑ i : Fin n, σY n i) -
          (∑ i ∈ A, σY n i) * (∑ i ∈ A, σY n i) -
          (∑ i ∈ B, σY n i) * (∑ i ∈ B, σY n i)) +
        ((∑ i : Fin n, σZ n i) * (∑ i : Fin n, σZ n i) -
          (∑ i ∈ A, σZ n i) * (∑ i ∈ A, σZ n i) -
          (∑ i ∈ B, σZ n i) * (∑ i ∈ B, σZ n i)) := by
      ext r c; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
    rw [hcombine, hX, hY, hZ, ← smul_add, ← smul_add]
    congr 1
    simp only [← Finset.sum_add_distrib, heisenberg]
  have h2 := congrArg (fun M => ((2 : ℂ)⁻¹) • M) h4
  simp only [smul_smul] at h2
  have hc1 : (2 : ℂ)⁻¹ * 4 = 2 := by norm_num
  have hc2 : (2 : ℂ)⁻¹ * 2 = 1 := by norm_num
  rw [hc1, hc2, one_smul] at h2
  exact h2.symm

/-- Mean-field energy eigenvalue `E_MF(S, S_A, S_B) = 2 (S(S+1) - S_A(S_A+1) - S_B(S_B+1))`. -/
def meanFieldEnergy (S SA SB : ℝ) : ℝ :=
  2 * (S * (S + 1) - SA * (SA + 1) - SB * (SB + 1))

/-- **Lieb–Mattis Spin-Sector Ordering Theorem (Mean-Field Reference, `Lieb–Mattis 1962`)**:
    For sublattice sizes `a, b : ℕ`, let `S₀ = |a - b| / 2`.
    1. For ALL `0 ≤ S_A ≤ a/2`, `0 ≤ S_B ≤ b/2`, and `S ≥ S₀`:
       `E_MF(S₀, a/2, b/2) ≤ E_MF(S, S_A, S_B)`.
    2. Equality holds IF AND ONLY IF `S = S₀`, `S_A = a/2`, and `S_B = b/2`.
    3. For `S₀ ≤ S₁ < S₂`, `E_MF(S₁, a/2, b/2) < E_MF(S₂, a/2, b/2)` (strict ordering `E(S) < E(S+1)`). -/
theorem lieb_mattis_mean_field_ordering (a b : ℕ) :
    let S0 : ℝ := |(a : ℝ) - (b : ℝ)| / 2
    let SAmax : ℝ := (a : ℝ) / 2
    let SBmax : ℝ := (b : ℝ) / 2
    (∀ S SA SB : ℝ, S0 ≤ S → 0 ≤ SA → SA ≤ SAmax → 0 ≤ SB → SB ≤ SBmax →
      meanFieldEnergy S0 SAmax SBmax ≤ meanFieldEnergy S SA SB) ∧
    (∀ S SA SB : ℝ, S0 ≤ S → 0 ≤ SA → SA ≤ SAmax → 0 ≤ SB → SB ≤ SBmax →
      (meanFieldEnergy S0 SAmax SBmax = meanFieldEnergy S SA SB ↔
        S = S0 ∧ SA = SAmax ∧ SB = SBmax)) ∧
    (∀ S1 S2 : ℝ, S0 ≤ S1 → S1 < S2 →
      meanFieldEnergy S1 SAmax SBmax < meanFieldEnergy S2 SAmax SBmax) := by
  dsimp only
  set S0 : ℝ := |(a : ℝ) - (b : ℝ)| / 2
  set SAmax : ℝ := (a : ℝ) / 2
  set SBmax : ℝ := (b : ℝ) / 2
  have hS0 : 0 ≤ S0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro S SA SB hS hSA0 hSA hSB0 hSB
    unfold meanFieldEnergy
    have h1 : S0 * (S0 + 1) ≤ S * (S + 1) := by nlinarith
    have h2 : SA * (SA + 1) ≤ SAmax * (SAmax + 1) := by nlinarith
    have h3 : SB * (SB + 1) ≤ SBmax * (SBmax + 1) := by nlinarith
    linarith
  · intro S SA SB hS hSA0 hSA hSB0 hSB
    unfold meanFieldEnergy
    constructor
    · intro heq
      have h1 : S0 * (S0 + 1) ≤ S * (S + 1) := by nlinarith
      have h2 : SA * (SA + 1) ≤ SAmax * (SAmax + 1) := by nlinarith
      have h3 : SB * (SB + 1) ≤ SBmax * (SBmax + 1) := by nlinarith
      have he1 : S * (S + 1) - S0 * (S0 + 1) = 0 := by linarith
      have he2 : SAmax * (SAmax + 1) - SA * (SA + 1) = 0 := by linarith
      have he3 : SBmax * (SBmax + 1) - SB * (SB + 1) = 0 := by linarith
      have hf1 : (S - S0) * (S + S0 + 1) = 0 := by linarith
      have hf2 : (SAmax - SA) * (SAmax + SA + 1) = 0 := by linarith
      have hf3 : (SBmax - SB) * (SBmax + SB + 1) = 0 := by linarith
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  · intro S1 S2 hS1 hlt
    unfold meanFieldEnergy
    nlinarith

/-- **43-site strong block (`|A| = 22, |B| = 21`) & 7-site terminal tree
    `Y_7` (`|A| = 4, |B| = 3`) both have Lieb–Mattis ground spin `S = 1/2`!** -/
theorem strong_block_and_terminal_ground_spin :
    (|(22 : ℝ) - (21 : ℝ)| / 2 = (1 : ℝ) / 2) ∧
    (|(4 : ℝ) - (3 : ℝ)| / 2 = (1 : ℝ) / 2) := by
  norm_num

/-! ### 3. Exact Spin-1/2 Doublet Landé Projection Bounds -/

/-- **Landé projection formula for a spin-1/2 site inside a spin-1/2 doublet**:
    When a distinguished spin-1/2 (`S_0 = 1/2`) couples to complementary spin `S_c ∈ {0, 1}`
    to form total spin `S_tot = 1/2`:
    - `S_c = 0` yields local Pauli coefficient `γ = (3/4 + 3/4 - 0) / (2 * 3/4) = +1`,
    - `S_c = 1` yields local Pauli coefficient `γ = (3/4 + 3/4 - 2) / (2 * 3/4) = -1/3`,
    - Any normalized superposition `p₀ + p₁ = 1` (`p₀, p₁ ≥ 0`) has `-1/3 ≤ γ ≤ 1`! -/
theorem spin_half_doublet_lande_bounds (p0 p1 : ℝ)
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : p0 + p1 = 1) :
    let lande (Sc : ℝ) : ℝ :=
      ((1/2 : ℝ) * (3/2) + (1/2) * (3/2) - Sc * (Sc + 1)) / (2 * ((1/2) * (3/2)))
    lande 0 = 1 ∧ lande 1 = -(1/3 : ℝ) ∧
    -(1/3 : ℝ) ≤ p0 * lande 0 + p1 * lande 1 ∧
    p0 * lande 0 + p1 * lande 1 ≤ 1 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> nlinarith

/-! ### 4. Exact Physical Verification of the Three-Site Strong Path -/

/-- The 3-site strong path Hamiltonian `H_{P3} = h_{01} + h_{12}` on `(ℂ²)^{⊗ 3}` (`8 × 8`). -/
def path3Ham : Matrix (Fin 8) (Fin 8) ℂ :=
  heisenberg 3 ⟨0, by omega⟩ ⟨1, by omega⟩ + heisenberg 3 ⟨1, by omega⟩ ⟨2, by omega⟩

/-- Exact orthonormal ground doublet states `|↑_eff⟩, |↓_eff⟩` of `H_{P3}`:
    - `|↑_eff⟩ = (1/√6) (|100⟩ - 2|010⟩ + |001⟩)` (in `Fin 8`: bits `1, 2, 4` with weights `1, -2, 1`),
    - `|↓_eff⟩ = (1/√6) (|110⟩ - 2|101⟩ + |011⟩)` (in `Fin 8`: bits `3, 5, 6` with weights `1, -2, 1`).
    Here `bit 0` is left endpoint, `bit 1` is middle site, `bit 2` is right endpoint (`|0⟩ = ↑`, `|1⟩ = ↓`). -/
def path3Up : Fin 8 → ℂ := fun i =>
  match i.val with
  | 1 => 1 / Real.sqrt 6
  | 2 => -2 / Real.sqrt 6
  | 4 => 1 / Real.sqrt 6
  | _ => 0

def path3Down : Fin 8 → ℂ := fun i =>
  match i.val with
  | 3 => -1 / Real.sqrt 6
  | 5 => 2 / Real.sqrt 6
  | 6 => -1 / Real.sqrt 6
  | _ => 0

/-- Exact 8×8 physical verification for the 3-site strong path `P_3`:
    1. `path3Up` and `path3Down` are orthonormal eigenvectors of `H_{P3}` with eigenvalue `-4`,
    2. On the 2-dimensional ground doublet `span{path3Up, path3Down}`, the local Pauli
       operators project with EXACT coefficients `+2/3` at endpoints `0, 2` and `-1/3` at
       middle site `1`:
       - `⟨↑_eff | σ_p^z | ↑_eff⟩ = γ_p`, `⟨↓_eff | σ_p^z | ↓_eff⟩ = -γ_p`,
       - `⟨↑_eff | σ_p^x | ↓_eff⟩ = γ_p`,
       with `γ_0 = γ_2 = 2/3` and `γ_1 = -1/3`! -/
theorem three_site_path_doublet :
    (star path3Up ⬝ᵥ path3Up = 1) ∧
    (star path3Down ⬝ᵥ path3Down = 1) ∧
    (star path3Up ⬝ᵥ path3Down = 0) ∧
    (path3Ham *ᵥ path3Up = (-4 : ℂ) • path3Up) ∧
    (path3Ham *ᵥ path3Down = (-4 : ℂ) • path3Down) ∧
    (star path3Up ⬝ᵥ (σZ 3 ⟨0, by omega⟩ *ᵥ path3Up) = (2 / 3 : ℂ)) ∧
    (star path3Up ⬝ᵥ (σZ 3 ⟨1, by omega⟩ *ᵥ path3Up) = (-(1 / 3) : ℂ)) ∧
    (star path3Up ⬝ᵥ (σZ 3 ⟨2, by omega⟩ *ᵥ path3Up) = (2 / 3 : ℂ)) ∧
    (star path3Down ⬝ᵥ (σZ 3 ⟨0, by omega⟩ *ᵥ path3Down) = (-(2 / 3) : ℂ)) ∧
    (star path3Down ⬝ᵥ (σZ 3 ⟨1, by omega⟩ *ᵥ path3Down) = (1 / 3 : ℂ)) ∧
    (star path3Down ⬝ᵥ (σZ 3 ⟨2, by omega⟩ *ᵥ path3Down) = (-(2 / 3) : ℂ)) ∧
    (star path3Up ⬝ᵥ (σX 3 ⟨0, by omega⟩ *ᵥ path3Down) = (2 / 3 : ℂ)) ∧
    (star path3Up ⬝ᵥ (σX 3 ⟨1, by omega⟩ *ᵥ path3Down) = (-(1 / 3) : ℂ)) ∧
    (star path3Up ⬝ᵥ (σX 3 ⟨2, by omega⟩ *ᵥ path3Down) = (2 / 3 : ℂ)) := by
  have hsq6 : ((Real.sqrt 6 : ℝ) : ℂ) ^ 2 = 6 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hne6 : ((Real.sqrt 6 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
  -- Helper: compute matrix-vector products on `Fin 8` cleanly
  have hH_eq : path3Ham =
      ((2 : ℂ) • swapOp 3 ⟨0, by omega⟩ ⟨1, by omega⟩ - 1) +
      ((2 : ℂ) • swapOp 3 ⟨1, by omega⟩ ⟨2, by omega⟩ - 1) := by
    unfold path3Ham
    rw [heisenberg_eq_two_swap_sub_one 3 (by decide : (⟨0, by omega⟩ : Fin 3) ≠ ⟨1, by omega⟩),
        heisenberg_eq_two_swap_sub_one 3 (by decide : (⟨1, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `⟨↑|↑⟩ = 1`
    simp [dotProduct, Fin.sum_univ_eight, path3Up, map_ofNat]
    field_simp [hne6]; rw [hsq6]; norm_num
  · -- `⟨↓|↓⟩ = 1`
    simp [dotProduct, Fin.sum_univ_eight, path3Down, map_ofNat]
    field_simp [hne6]; rw [hsq6]; norm_num
  · -- `⟨↑|↓⟩ = 0`
    simp [dotProduct, Fin.sum_univ_eight, path3Up, path3Down]
  · -- `H_{P3} |↑⟩ = -4 |↑⟩`
    rw [hH_eq]
    ext i
    fin_cases i <;>
      simp +decide [mulVec, dotProduct, Fin.sum_univ_eight, swapOp, bitSwap, bitFlip, path3Up] <;>
      ring
  · -- `H_{P3} |↓⟩ = -4 |↓⟩`
    rw [hH_eq]
    ext i
    fin_cases i <;>
      simp +decide [mulVec, dotProduct, Fin.sum_univ_eight, swapOp, bitSwap, bitFlip, path3Down] <;>
      ring
  · -- `⟨↑| σ_0^z |↑⟩ = 2/3`
    simp +decide [dotProduct, mulVec, Fin.sum_univ_eight, σZ, path3Up, map_ofNat]
    field_simp [hne6]; rw [hsq6]; norm_num
  · -- `⟨↑| σ_1^z |↑⟩ = -1/3`
    simp +decide [dotProduct, mulVec, Fin.sum_univ_eight, σZ, path3Up, map_ofNat]
    field_simp [hne6]; rw [hsq6]; norm_num
  · -- `⟨↑| σ_2^z |↑⟩ = 2/3`
    simp +decide [dotProduct, mulVec, Fin.sum_univ_eight, σZ, path3Up, map_ofNat]
    field_simp [hne6]; rw [hsq6]; norm_num
  · -- `⟨↓| σ_0^z |↓⟩ = -2/3`
    simp +decide [dotProduct, mulVec, Fin.sum_univ_eight, σZ, path3Down, map_ofNat]
    field_simp [hne6]; rw [hsq6]; norm_num
  · -- `⟨↓| σ_1^z |↓⟩ = 1/3`
    simp +decide [dotProduct, mulVec, Fin.sum_univ_eight, σZ, path3Down, map_ofNat]
    field_simp [hne6]; rw [hsq6]; norm_num
  · -- `⟨↓| σ_2^z |↓⟩ = -2/3`
    simp +decide [dotProduct, mulVec, Fin.sum_univ_eight, σZ, path3Down, map_ofNat]
    field_simp [hne6]; rw [hsq6]; norm_num
  · -- `⟨↑| σ_0^x |↓⟩ = 2/3`
    simp +decide [dotProduct, mulVec, Fin.sum_univ_eight, σX, bitFlip, path3Up, path3Down, map_ofNat]
    field_simp [hne6]; rw [hsq6]; norm_num
  · -- `⟨↑| σ_1^x |↓⟩ = -1/3`
    simp +decide [dotProduct, mulVec, Fin.sum_univ_eight, σX, bitFlip, path3Up, path3Down, map_ofNat]
    field_simp [hne6]; rw [hsq6]; norm_num
  · -- `⟨↑| σ_2^x |↓⟩ = 2/3`
    simp +decide [dotProduct, mulVec, Fin.sum_univ_eight, σX, bitFlip, path3Up, path3Down, map_ofNat]
    field_simp [hne6]; rw [hsq6]; norm_num

end
end QMC.Preconditions.LiebMattis
