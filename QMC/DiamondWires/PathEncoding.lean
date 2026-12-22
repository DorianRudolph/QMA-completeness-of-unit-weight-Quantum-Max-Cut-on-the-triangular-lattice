import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
import QMC.Spin.Operators
import QMC.Spin.SymmetryReduction
import QMC.Reduction.SpectralCalculus
import QMC.Preconditions.TensorEmbed
import QMC.DiamondWires.SpinCell

/-!
# Diamond Wires Section 3: Encoding of Weighted Edges on Nested Paths

Formalizes **Section 3 (`sec:construction`: Encoding of weighted edges on nested paths)**
of the paper:

1. **Generic multi-factor tensor lifting (`factorOp`, `tensorIso`)**:
   Lifts single-tile operators, isometries, operator-norm bounds, and spectral gaps across
   arbitrary `n`-tile tensor products `Fin d ≃ (Fin n → α)` (used uniformly for both Stage 1
   and Stage 2 projections, allowing tile-varying path couplings `F_f`).
2. **Symmetric subspace of a ferromagnetic path (`s` qubits, `s ≥ 2`)**:
   - Path Hamiltonian `H_path`, shifted positive form `H_path_shift = (1/2) ∑ f, F_f (1 - SWAP_f)`.
   - Permutation operators `permOp s π`, symmetric projector `P_sym s`, and explicit orthonormal
     Dicke-basis isometry `W_sym s : Matrix (Fin (2^s)) (Fin (s + 1)) ℂ`.
   - Exact equivalence `W_sym s * (W_sym s)ᴴ = P_sym s` and zero-energy condition `H_path_shift * W_sym = 0`.
   - Exact **path spectral gap** `g_1 = F_min / (4 * s^4)` via adjacent-swap telescoping (`l ≤ s^2`).
   - Exact site-independent single-site spin projection `(W_sym s)ᴴ * spin_α(i) * W_sym s = (1/s) • S_sym^α(s)`.
3. **One logical qubit per pair of paths (`s` qubits + `(s - 1)` qubits, `s ≥ 2`)**:
   - Spin-`s/2` × spin-`(s-1)/2` link Hamiltonian `H_link = (J / (s (s - 1))) • (A · B)`.
   - Explicit 2-dimensional Clebsch–Gordan isometry `W_log s hs : Matrix (Fin (s + 1) × Fin s) (Fin 2) ℂ`.
   - Exact ground energy `E_{1/2} = -J (s + 2) / (4 s)` and exact **link spectral gap**
     `g_2 = 3 J / (2 s (s - 1))`.
   - Exact projected longer-path spin operator `W_logᴴ * A_α * W_log = ((s + 2) / 3) • spinHalf_α`,
     yielding contact coupling `Λ = W ((s + 2) / (3 s))^2 ≥ W / 9`.
4. **Multi-tile assembly, two-stage projection bound (`section3_encoding_bound`), and decision
   threshold soundness (`section3_decision_thresholds`)**.
-/

namespace QMC.DiamondWires.PathEncoding

open Matrix BigOperators Finset
open scoped ComplexOrder Kronecker
open QMC.Spin QMC.Reduction QMC.Preconditions.BDL QMC.Preconditions.Tensor QMC.DiamondWires

noncomputable section

/-! ## Section 0: Euclidean Norm, Operator-Norm & Generic Multi-Factor Tensor Lifting -/

private lemma star_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    star (∏ i ∈ s, f i) = ∏ i ∈ s, star (f i) :=
  map_prod (starRingEnd ℂ) f s

private lemma normSq_eq_vNormSq {d : ℕ} (v : Fin d → ℂ) : normSq v = vNormSq v := rfl

/-- Euclidean 2-norm `‖v‖₂ = √(vNormSq v)` on `n → ℂ`. -/
def eucNorm {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  Real.sqrt (vNormSq v)

lemma eucNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ eucNorm v :=
  Real.sqrt_nonneg _

lemma eucNorm_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) : (eucNorm v) ^ 2 = vNormSq v :=
  Real.sq_sqrt (vNormSq_nonneg v)

lemma eucNorm_zero {ι : Type*} [Fintype ι] : eucNorm (0 : ι → ℂ) = 0 := by
  simp [eucNorm, vNormSq]

lemma eucNorm_add_le {ι : Type*} [Fintype ι] (u w : ι → ℂ) :
    eucNorm (u + w) ≤ eucNorm u + eucNorm w := by
  have h1 : vNormSq u ≤ (eucNorm u) ^ 2 := le_of_eq (eucNorm_sq u).symm
  have h2 : vNormSq w ≤ (eucNorm w) ^ 2 := le_of_eq (eucNorm_sq w).symm
  have hsq : vNormSq (u + w) ≤ (eucNorm u + eucNorm w) ^ 2 :=
    vNormSq_add_le u w (eucNorm_nonneg u) (eucNorm_nonneg w) h1 h2
  calc eucNorm (u + w)
      ≤ Real.sqrt ((eucNorm u + eucNorm w) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = eucNorm u + eucNorm w := Real.sqrt_sq (add_nonneg (eucNorm_nonneg u) (eucNorm_nonneg w))

lemma eucNorm_sum_le {ι κ : Type*} [Fintype ι] (s : Finset κ) (f : κ → ι → ℂ) :
    eucNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, eucNorm (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eucNorm_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (eucNorm_add_le (f a) (∑ k ∈ s, f k)).trans (add_le_add le_rfl ih)

private lemma sum_mulVec_eq {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (f : κ → Matrix ι ι ℂ) (v : ι → ℂ) :
    (∑ k ∈ s, f k) *ᵥ v = ∑ k ∈ s, f k *ᵥ v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, ih]

lemma eucNorm_smul_real {ι : Type*} [Fintype ι] (c : ℝ) (v : ι → ℂ) :
    eucNorm ((c : ℂ) • v) = |c| * eucNorm v := by
  unfold eucNorm
  have hns : vNormSq ((c : ℂ) • v) = c ^ 2 * vNormSq v := by
    unfold vNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal, sq]
  rw [hns, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma opNormBound_zero {ι : Type*} [Fintype ι] :
    opNormBound (0 : Matrix ι ι ℂ) 0 := by
  refine ⟨le_rfl, fun v => ?_⟩
  simp [vNormSq]

lemma opNormBound_sum {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (f : κ → Matrix ι ι ℂ) (M : κ → ℝ) (hf : ∀ k ∈ s, opNormBound (f k) (M k)) :
    opNormBound (∑ k ∈ s, f k) (∑ k ∈ s, M k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (opNormBound_zero (ι := ι))
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact opNormBound_add (hf a (Finset.mem_insert_self a s))
        (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

lemma opNormBound_smul_real_nonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} {M c : ℝ}
    (hc : 0 ≤ c) (hA : opNormBound A M) : opNormBound ((c : ℂ) • A) (c * M) := by
  refine ⟨mul_nonneg hc hA.1, fun v => ?_⟩
  have hact : ((c : ℂ) • A) *ᵥ v = (c : ℂ) • (A *ᵥ v) := by
    ext i; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hact]
  have hns : vNormSq ((c : ℂ) • (A *ᵥ v)) = c ^ 2 * vNormSq (A *ᵥ v) := by
    unfold vNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal, sq]
  rw [hns, mul_pow]
  nlinarith [hA.2 v, sq_nonneg c]

lemma opNormBound_one_gen {ι : Type*} [Fintype ι] [DecidableEq ι] :
    opNormBound (1 : Matrix ι ι ℂ) 1 :=
  ⟨by norm_num, fun v => by simp⟩

lemma opNormBound_proj_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hPh : P.IsHermitian) (hPi : P * P = P) :
    opNormBound P 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  rw [one_pow, one_mul]
  let Q : Matrix ι ι ℂ := 1 - P
  have hPQ : P * Q = 0 := by dsimp [Q]; rw [mul_sub, Matrix.mul_one, hPi, sub_self]
  have horth : star (P *ᵥ v) ⬝ᵥ (Q *ᵥ v) = 0 := by
    calc star (P *ᵥ v) ⬝ᵥ (Q *ᵥ v)
        = (star v ᵥ* Pᴴ) ⬝ᵥ (Q *ᵥ v) := by rw [star_mulVec]
      _ = star v ⬝ᵥ ((P * Q) *ᵥ v) := by rw [hPh.eq, ← dotProduct_mulVec, mulVec_mulVec]
      _ = 0 := by rw [hPQ, zero_mulVec, dotProduct_zero]
  have hsplit : v = P *ᵥ v + Q *ᵥ v := by
    dsimp [Q]; rw [sub_mulVec, one_mulVec]; abel
  have hdot : star v ⬝ᵥ v = star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) + star (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) := by
    have hconj : star (Q *ᵥ v) ⬝ᵥ (P *ᵥ v) = 0 := by
      have h : star (star (P *ᵥ v) ⬝ᵥ (Q *ᵥ v)) = star (Q *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
        simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [← h, horth, star_zero]
    conv_lhs => rw [hsplit]
    rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, horth, hconj]
    ring
  have hsum : vNormSq v = vNormSq (P *ᵥ v) + vNormSq (Q *ᵥ v) := by
    rw [← vNormSq_eq_dot_re, ← vNormSq_eq_dot_re, ← vNormSq_eq_dot_re, hdot, Complex.add_re]
  linarith [vNormSq_nonneg (Q *ᵥ v)]

lemma vNormSq_isometry_gen {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {W : Matrix ι₁ ι₂ ℂ} (hW : Wᴴ * W = 1) (u : ι₂ → ℂ) :
    vNormSq (W *ᵥ u) = vNormSq u := by
  rw [← vNormSq_eq_dot_re, ← vNormSq_eq_dot_re]
  have h : star (W *ᵥ u) ⬝ᵥ (W *ᵥ u) = star u ⬝ᵥ u := by
    calc star (W *ᵥ u) ⬝ᵥ (W *ᵥ u)
        = (star u ᵥ* Wᴴ) ⬝ᵥ (W *ᵥ u) := by rw [star_mulVec]
      _ = star u ⬝ᵥ ((Wᴴ * W) *ᵥ u) := by rw [← dotProduct_mulVec, mulVec_mulVec]
      _ = star u ⬝ᵥ u := by rw [hW, one_mulVec]
  rw [h]

/-- Conjugating an operator by an isometry `W` (`Wᴴ * W = 1`) does not increase its operator norm. -/
lemma opNormBound_conj_isometry {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    {W : Matrix ι₁ ι₂ ℂ} (hW : Wᴴ * W = 1)
    {A : Matrix ι₁ ι₁ ℂ} {M : ℝ} (hA : opNormBound A M) :
    opNormBound (Wᴴ * A * W) M := by
  refine ⟨hA.1, fun u => ?_⟩
  let P : Matrix ι₁ ι₁ ℂ := W * Wᴴ
  have hPh : P.IsHermitian := by
    rw [IsHermitian]; simp [P, conjTranspose_mul, conjTranspose_conjTranspose]
  have hPi : P * P = P := by
    calc P * P = W * (Wᴴ * W) * Wᴴ := by simp [P, Matrix.mul_assoc]
      _ = P := by rw [hW, Matrix.mul_one]
  have hPnorm : opNormBound P 1 := opNormBound_proj_gen hPh hPi
  set x : ι₁ → ℂ := A *ᵥ (W *ᵥ u)
  have h1 : vNormSq ((Wᴴ * A * W) *ᵥ u) = vNormSq (P *ᵥ x) := by
    have hact : (Wᴴ * A * W) *ᵥ u = Wᴴ *ᵥ x := by
      dsimp [x]; rw [← mulVec_mulVec, ← mulVec_mulVec]
    rw [hact]
    have hPx : P *ᵥ x = W *ᵥ (Wᴴ *ᵥ x) := by dsimp [P]; rw [← mulVec_mulVec]
    rw [hPx, vNormSq_isometry_gen hW]
  rw [h1]
  calc vNormSq (P *ᵥ x)
      ≤ 1 ^ 2 * vNormSq x := hPnorm.2 x
    _ = vNormSq (A *ᵥ (W *ᵥ u)) := by simp [x]
    _ ≤ M ^ 2 * vNormSq (W *ᵥ u) := hA.2 (W *ᵥ u)
    _ = M ^ 2 * vNormSq u := by rw [vNormSq_isometry_gen hW]

/-! ### Generic Multi-Factor Tensor Lifting (`factorOp` and `tensorIso`) -/

/-- Embed a local operator `A : Matrix α α ℂ` onto factor `b₀ : Fin N` of a product space
    `Fin dA ≃ (Fin N → α)` (acting as identity on all other factors `b ≠ b₀`). -/
def factorOp {dA N : ℕ} {α : Type*} [DecidableEq α]
    (eA : Fin dA ≃ (Fin N → α)) (b₀ : Fin N) (A : Matrix α α ℂ) :
    Matrix (Fin dA) (Fin dA) ℂ :=
  Matrix.of fun r c =>
    if ∀ b : Fin N, b ≠ b₀ → eA r b = eA c b then A (eA r b₀) (eA c b₀) else 0

/-- Multi-factor tensor product isometry `W^{⊗ N} : Matrix (Fin dA) (Fin dB) ℂ` built from
    a single-factor matrix `W : Matrix α β ℂ` along `eA : Fin dA ≃ (Fin N → α)` and
    `eB : Fin dB ≃ (Fin N → β)`. -/
def tensorIso {dA dB N : ℕ} {α β : Type*}
    (eA : Fin dA ≃ (Fin N → α)) (eB : Fin dB ≃ (Fin N → β))
    (W : Matrix α β ℂ) : Matrix (Fin dA) (Fin dB) ℂ :=
  Matrix.of fun r c => ∏ b : Fin N, W (eA r b) (eB c b)

lemma factorOp_zero {dA N : ℕ} {α : Type*} [DecidableEq α]
    (eA : Fin dA ≃ (Fin N → α)) (b₀ : Fin N) :
    factorOp eA b₀ (0 : Matrix α α ℂ) = 0 := by
  ext r c; simp [factorOp]

lemma factorOp_one {dA N : ℕ} {α : Type*} [DecidableEq α]
    (eA : Fin dA ≃ (Fin N → α)) (b₀ : Fin N) :
    factorOp eA b₀ (1 : Matrix α α ℂ) = 1 := by
  ext r c
  simp only [factorOp, Matrix.of_apply, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc; simp
  · rw [ite_eq_right hrc]
    split_ifs with h1 h2
    · exfalso; apply hrc
      apply eA.injective; funext b
      by_cases hb : b = b₀
      · subst hb; exact h2
      · exact h1 b hb
    · rfl
    · rfl

lemma factorOp_add {dA N : ℕ} {α : Type*} [DecidableEq α]
    (eA : Fin dA ≃ (Fin N → α)) (b₀ : Fin N) (A B : Matrix α α ℂ) :
    factorOp eA b₀ (A + B) = factorOp eA b₀ A + factorOp eA b₀ B := by
  ext r c; simp only [factorOp, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

lemma factorOp_sub {dA N : ℕ} {α : Type*} [DecidableEq α]
    (eA : Fin dA ≃ (Fin N → α)) (b₀ : Fin N) (A B : Matrix α α ℂ) :
    factorOp eA b₀ (A - B) = factorOp eA b₀ A - factorOp eA b₀ B := by
  ext r c; simp only [factorOp, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

lemma factorOp_smul {dA N : ℕ} {α : Type*} [DecidableEq α]
    (eA : Fin dA ≃ (Fin N → α)) (b₀ : Fin N) (c : ℂ) (A : Matrix α α ℂ) :
    factorOp eA b₀ (c • A) = c • factorOp eA b₀ A := by
  ext r x; simp only [factorOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma factorOp_conjTranspose {dA N : ℕ} {α : Type*} [DecidableEq α]
    (eA : Fin dA ≃ (Fin N → α)) (b₀ : Fin N) (A : Matrix α α ℂ) :
    (factorOp eA b₀ A)ᴴ = factorOp eA b₀ Aᴴ := by
  ext r c
  simp only [factorOp, conjTranspose_apply, Matrix.of_apply]
  by_cases h : ∀ b : Fin N, b ≠ b₀ → eA r b = eA c b
  · have h' : ∀ b : Fin N, b ≠ b₀ → eA c b = eA r b := fun b hb => (h b hb).symm
    rw [ite_eq_left h', ite_eq_left h]
  · have h' : ¬∀ b : Fin N, b ≠ b₀ → eA c b = eA r b := fun hc => h fun b hb => (hc b hb).symm
    rw [ite_eq_right h', ite_eq_right h, star_zero]

lemma factorOp_isHermitian {dA N : ℕ} {α : Type*} [DecidableEq α]
    (eA : Fin dA ≃ (Fin N → α)) (b₀ : Fin N) {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    (factorOp eA b₀ A).IsHermitian := by
  rw [IsHermitian, factorOp_conjTranspose, hA.eq]

/-- Helper: sum over `x : Fin dA` supported where `∀ b ≠ b₀, eA r b = eA x b` reduces to `α`. -/
private lemma sum_factor_fiber {dA N : ℕ} {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] (eA : Fin dA ≃ (Fin N → α)) (b₀ : Fin N) (r : Fin dA)
    (f : Fin dA → M) (hf : ∀ x : Fin dA, ¬(∀ b, b ≠ b₀ → eA r b = eA x b) → f x = 0) :
    ∑ x : Fin dA, f x = ∑ a : α, f (eA.symm (Function.update (eA r) b₀ a)) := by
  have hfilt : ∑ x : Fin dA, f x =
      ∑ x ∈ Finset.univ.filter (fun x => ∀ b, b ≠ b₀ → eA r b = eA x b), f x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : ∀ b, b ≠ b₀ → eA r b = eA x b
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, hf x h]
  rw [hfilt]
  symm
  refine Finset.sum_nbij (fun a => eA.symm (Function.update (eA r) b₀ a)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb => ?_⟩
    simp [hb]
  · intro a₁ _ a₂ _ h
    have h1 := congrArg (fun x => eA x b₀) h
    simpa using h1
  · intro x hx
    have hso : ∀ b, b ≠ b₀ → eA r b = eA x b := (Finset.mem_filter.mp hx).2
    refine ⟨eA x b₀, Finset.mem_univ _, ?_⟩
    apply eA.injective
    simp only [Equiv.apply_symm_apply]
    funext b
    by_cases hb : b = b₀
    · subst hb; simp
    · simp [hb, hso b hb]

lemma factorOp_mul {dA N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (eA : Fin dA ≃ (Fin N → α)) (b₀ : Fin N) (A B : Matrix α α ℂ) :
    factorOp eA b₀ (A * B) = factorOp eA b₀ A * factorOp eA b₀ B := by
  ext r c
  rw [Matrix.mul_apply]
  simp only [factorOp, Matrix.of_apply]
  by_cases hrc : ∀ b, b ≠ b₀ → eA r b = eA c b
  · rw [ite_eq_left hrc, Matrix.mul_apply]
    rw [sum_factor_fiber eA b₀ r _ (fun x hx => by rw [ite_eq_right hx, zero_mul])]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ∀ b, b ≠ b₀ → eA r b = eA (eA.symm (Function.update (eA r) b₀ a)) b :=
      fun b hb => by simp [hb]
    have h2 : ∀ b, b ≠ b₀ → eA (eA.symm (Function.update (eA r) b₀ a)) b = eA c b :=
      fun b hb => by simp [hb, hrc b hb]
    rw [ite_eq_left h1, ite_eq_left h2]
    simp
  · rw [ite_eq_right hrc]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hrx : ∀ b, b ≠ b₀ → eA r b = eA x b
    · have hxc : ¬∀ b, b ≠ b₀ → eA x b = eA c b :=
        fun h => hrc fun b hb => (hrx b hb).trans (h b hb)
      rw [ite_eq_right hxc, mul_zero]
    · rw [ite_eq_right hrx, zero_mul]

lemma factorOp_comm_ne {dA N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (eA : Fin dA ≃ (Fin N → α)) {b₁ b₂ : Fin N} (hne : b₁ ≠ b₂)
    (A B : Matrix α α ℂ) :
    factorOp eA b₁ A * factorOp eA b₂ B = factorOp eA b₂ B * factorOp eA b₁ A := by
  ext r c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [factorOp, Matrix.of_apply]
  set x₁ := eA.symm (Function.update (eA r) b₁ (eA c b₁))
  set x₂ := eA.symm (Function.update (eA r) b₂ (eA c b₂))
  rw [Finset.sum_eq_single x₁, Finset.sum_eq_single x₂]
  · by_cases hboth : ∀ b : Fin N, b ≠ b₁ → b ≠ b₂ → eA r b = eA c b
    · have h1a : ∀ b, b ≠ b₁ → eA r b = eA x₁ b := fun b hb => by simp [x₁, hb]
      have h1b : ∀ b, b ≠ b₂ → eA x₁ b = eA c b := fun b hb => by
        by_cases h : b = b₁
        · subst h; simp [x₁]
        · simp [x₁, h, hboth b h hb]
      have h2a : ∀ b, b ≠ b₂ → eA r b = eA x₂ b := fun b hb => by simp [x₂, hb]
      have h2b : ∀ b, b ≠ b₁ → eA x₂ b = eA c b := fun b hb => by
        by_cases h : b = b₂
        · subst h; simp [x₂]
        · simp [x₂, h, hboth b hb h]
      rw [ite_eq_left h1a, ite_eq_left h1b, ite_eq_left h2a, ite_eq_left h2b]
      simp [x₁, x₂, hne, hne.symm, mul_comm]
    · push Not at hboth
      rcases hboth with ⟨b, hb1, hb2, hneq⟩
      have hn1 : ¬∀ b', b' ≠ b₂ → eA x₁ b' = eA c b' := fun h =>
        hneq (by have := h b hb2; simpa [x₁, hb1] using this)
      have hn2 : ¬∀ b', b' ≠ b₁ → eA x₂ b' = eA c b' := fun h =>
        hneq (by have := h b hb1; simpa [x₂, hb2] using this)
      rw [ite_eq_right hn1, ite_eq_right hn2, mul_zero, mul_zero]
  · intro x _ hx
    by_cases h1 : ∀ b, b ≠ b₂ → eA r b = eA x b
    · by_cases h2 : ∀ b, b ≠ b₁ → eA x b = eA c b
      · exfalso; apply hx; apply eA.injective; simp only [x₂, Equiv.apply_symm_apply]
        funext b
        by_cases hb : b = b₂
        · rw [hb]; simp [(h2 b₂ hne.symm).symm]
        · simp [hb, (h1 b hb).symm]
      · simp only [h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro x _ hx
    by_cases h1 : ∀ b, b ≠ b₁ → eA r b = eA x b
    · by_cases h2 : ∀ b, b ≠ b₂ → eA x b = eA c b
      · exfalso; apply hx; apply eA.injective; simp only [x₁, Equiv.apply_symm_apply]
        funext b
        by_cases hb : b = b₁
        · rw [hb]; simp [(h2 b₁ hne).symm]
        · simp [hb, (h1 b hb).symm]
      · simp only [h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma factorOp_mulVec {dA N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (eA : Fin dA ≃ (Fin N → α)) (b₀ : Fin N) (A : Matrix α α ℂ) (v : Fin dA → ℂ) (r : Fin dA) :
    (factorOp eA b₀ A *ᵥ v) r =
      (A *ᵥ (fun a => v (eA.symm (Function.update (eA r) b₀ a)))) (eA r b₀) := by
  simp only [mulVec, dotProduct, factorOp, Matrix.of_apply]
  rw [sum_factor_fiber eA b₀ r _ (fun x hx => by rw [ite_eq_right hx, zero_mul])]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ b, b ≠ b₀ → eA r b = eA (eA.symm (Function.update (eA r) b₀ a)) b :=
    fun b hb => by simp [hb]
  rw [ite_eq_left h1]
  simp

/-- Fiber splitting of a sum over `Fin dA ≃ (Fin N → α)` along coordinate `b₀`. -/
private lemma sum_split_factor {dA N : ℕ} {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] (eA : Fin dA ≃ (Fin N → α)) (b₀ : Fin N) (f : Fin dA → M) :
    ∑ r : Fin dA, f r =
      ∑ g : ({b : Fin N // b ≠ b₀} → α),
        ∑ a : α, f (eA.symm (fun b => if h : b = b₀ then a else g ⟨b, h⟩)) := by
  let splitEq : Fin dA ≃ (({b : Fin N // b ≠ b₀} → α) × α) :=
    eA.trans
      { toFun := fun t => (fun b => t b.1, t b₀)
        invFun := fun p b => if h : b = b₀ then p.2 else p.1 ⟨b, h⟩
        left_inv := fun t => by funext b; dsimp only; split_ifs with h <;> simp [h]
        right_inv := fun p => by
          ext b
          · simp [b.2]
          · simp }
  rw [Fintype.sum_equiv splitEq _ (fun p => f (splitEq.symm p)) (fun r => by simp)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => ?_
  rfl

/-- Lifting a Rayleigh lower bound across `factorOp`. -/
theorem factorOp_rayleigh_ge {dA N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (eA : Fin dA ≃ (Fin N → α)) (b₀ : Fin N)
    {A : Matrix α α ℂ} {c : ℝ}
    (hA : ∀ u : α → ℂ, c * vNormSq u ≤ (star u ⬝ᵥ (A *ᵥ u)).re)
    (v : Fin dA → ℂ) :
    c * vNormSq v ≤ (star v ⬝ᵥ (factorOp eA b₀ A *ᵥ v)).re := by
  let slice : ({b : Fin N // b ≠ b₀} → α) → α → ℂ :=
    fun g a => v (eA.symm (fun b => if h : b = b₀ then a else g ⟨b, h⟩))
  have h1 : vNormSq v = ∑ g : ({b : Fin N // b ≠ b₀} → α), vNormSq (slice g) := by
    unfold vNormSq slice
    exact sum_split_factor eA b₀ (fun r => Complex.normSq (v r))
  have h2 : (star v ⬝ᵥ (factorOp eA b₀ A *ᵥ v)).re =
      ∑ g : ({b : Fin N // b ≠ b₀} → α), (star (slice g) ⬝ᵥ (A *ᵥ slice g)).re := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply]
    rw [sum_split_factor eA b₀ (fun r => (star (v r) * (factorOp eA b₀ A *ᵥ v) r).re)]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => ?_
    rw [factorOp_mulVec]
    have hupd : (fun a' => v (eA.symm (Function.update
        (eA (eA.symm (fun b => if h : b = b₀ then a else g ⟨b, h⟩))) b₀ a'))) = slice g := by
      funext a'
      dsimp only [slice]
      congr 2
      funext b
      by_cases hb : b = b₀
      · subst hb; simp
      · simp [hb]
    have hev : eA (eA.symm (fun b => if h : b = b₀ then a else g ⟨b, h⟩)) b₀ = a := by simp
    rw [hupd, hev]
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun g _ => hA (slice g)

/-- Lifting an operator-norm bound across `factorOp`. -/
theorem factorOp_opNormBound {dA N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (eA : Fin dA ≃ (Fin N → α)) (b₀ : Fin N)
    {A : Matrix α α ℂ} {M : ℝ} (hA : opNormBound A M) :
    opNormBound (factorOp eA b₀ A) M := by
  refine ⟨hA.1, fun v => ?_⟩
  let slice : ({b : Fin N // b ≠ b₀} → α) → α → ℂ :=
    fun g a => v (eA.symm (fun b => if h : b = b₀ then a else g ⟨b, h⟩))
  have h1 : vNormSq (factorOp eA b₀ A *ᵥ v) =
      ∑ g : ({b : Fin N // b ≠ b₀} → α), vNormSq (A *ᵥ slice g) := by
    unfold vNormSq
    rw [sum_split_factor eA b₀ (fun r => Complex.normSq ((factorOp eA b₀ A *ᵥ v) r))]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => ?_
    rw [factorOp_mulVec]
    have hupd : (fun a' => v (eA.symm (Function.update
        (eA (eA.symm (fun b => if h : b = b₀ then a else g ⟨b, h⟩))) b₀ a'))) = slice g := by
      funext a'; dsimp only [slice]; congr 2; funext b
      by_cases hb : b = b₀ <;> simp [hb]
    have hev : eA (eA.symm (fun b => if h : b = b₀ then a else g ⟨b, h⟩)) b₀ = a := by simp
    rw [hupd, hev]
  have h2 : vNormSq v = ∑ g : ({b : Fin N // b ≠ b₀} → α), vNormSq (slice g) :=
    sum_split_factor eA b₀ (fun r => Complex.normSq (v r))
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun g _ => hA.2 (slice g)

/-- Exact multi-factor isometry preservation for `tensorIso`. -/
theorem tensorIso_isometry {dA dB N : ℕ} {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (eA : Fin dA ≃ (Fin N → α)) (eB : Fin dB ≃ (Fin N → β))
    {W : Matrix α β ℂ} (hW : Wᴴ * W = 1) :
    (tensorIso eA eB W)ᴴ * tensorIso eA eB W = 1 := by
  ext a c
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [tensorIso, conjTranspose_apply, Matrix.of_apply]
  have hre : ∑ r : Fin dA,
      star (∏ b : Fin N, W (eA r b) (eB a b)) * (∏ b : Fin N, W (eA r b) (eB c b)) =
      ∑ f : Fin N → α, ∏ b : Fin N, (star (W (f b) (eB a b)) * W (f b) (eB c b)) :=
    Fintype.sum_equiv eA _ _ fun r => by rw [star_finset_prod, ← Finset.prod_mul_distrib]
  rw [hre, ← Fintype.prod_sum (fun b x => star (W x (eB a b)) * W x (eB c b))]
  have hfac : ∀ b : Fin N,
      (∑ x : α, star (W x (eB a b)) * W x (eB c b)) = if eB a b = eB c b then 1 else 0 := fun b => by
    have h := congrFun (congrFun hW (eB a b)) (eB c b)
    simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h
  simp_rw [hfac]
  by_cases hac : a = c
  · subst hac; simp
  · rw [ite_eq_right hac]
    have hex : ∃ b : Fin N, eB a b ≠ eB c b := by
      by_contra hall; push Not at hall
      exact hac (eB.injective (funext hall))
    rcases hex with ⟨b₀, hb₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ b₀) (by simp [hb₀])

/-- Entrywise product formula for `tensorIso * (tensorIso)ᴴ`. -/
lemma tensorIso_mul_conjTranspose_apply {dA dB N : ℕ} {α β : Type*}
    [Fintype β] [DecidableEq β]
    (eA : Fin dA ≃ (Fin N → α)) (eB : Fin dB ≃ (Fin N → β))
    (W : Matrix α β ℂ) (r c : Fin dA) :
    (tensorIso eA eB W * (tensorIso eA eB W)ᴴ) r c =
      ∏ b : Fin N, (W * Wᴴ) (eA r b) (eA c b) := by
  rw [Matrix.mul_apply]
  simp only [tensorIso, conjTranspose_apply, Matrix.of_apply]
  have hre : ∑ x : Fin dB,
      (∏ b : Fin N, W (eA r b) (eB x b)) * star (∏ b : Fin N, W (eA c b) (eB x b)) =
      ∑ f : Fin N → β, ∏ b : Fin N, (W (eA r b) (f b) * star (W (eA c b) (f b))) :=
    Fintype.sum_equiv eB _ _ fun x => by rw [star_finset_prod, ← Finset.prod_mul_distrib]
  rw [hre, ← Fintype.prod_sum (fun b u => W (eA r b) u * star (W (eA c b) u))]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply]; simp only [conjTranspose_apply]

/-- Helper: action of `(tensorIso)ᴴ * factorOp b₀ A` on entries. -/
private lemma tensorIso_conjTranspose_mul_factorOp_apply {dA dB N : ℕ} {α β : Type*}
    [Fintype α] [DecidableEq α]
    (eA : Fin dA ≃ (Fin N → α)) (eB : Fin dB ≃ (Fin N → β))
    (W : Matrix α β ℂ) (b₀ : Fin N) (A : Matrix α α ℂ) (a : Fin dB) (x : Fin dA) :
    ((tensorIso eA eB W)ᴴ * factorOp eA b₀ A) a x =
      (∏ b ∈ Finset.univ.erase b₀, star (W (eA x b) (eB a b))) *
        (Wᴴ * A) (eB a b₀) (eA x b₀) := by
  rw [Matrix.mul_apply]
  simp only [tensorIso, conjTranspose_apply, factorOp, Matrix.of_apply]
  rw [sum_factor_fiber eA b₀ x _ (fun y hy => by
    have hy' : ¬∀ b, b ≠ b₀ → eA y b = eA x b := fun h => hy fun b hb => (h b hb).symm
    rw [ite_eq_right hy', mul_zero])]
  have hterm : ∀ u : α,
      star (∏ b : Fin N, W (eA (eA.symm (Function.update (eA x) b₀ u)) b) (eB a b)) *
        (if ∀ b, b ≠ b₀ → eA (eA.symm (Function.update (eA x) b₀ u)) b = eA x b then
          A (eA (eA.symm (Function.update (eA x) b₀ u)) b₀) (eA x b₀) else 0) =
      (∏ b ∈ Finset.univ.erase b₀, star (W (eA x b) (eB a b))) *
        (star (W u (eB a b₀)) * A u (eA x b₀)) := fun u => by
    have hso : ∀ b, b ≠ b₀ → eA (eA.symm (Function.update (eA x) b₀ u)) b = eA x b :=
      fun b hb => by simp [hb]
    rw [ite_eq_left hso, star_finset_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b₀)]
    have hprod : ∏ b ∈ Finset.univ.erase b₀,
        star (W (eA (eA.symm (Function.update (eA x) b₀ u)) b) (eB a b)) =
        ∏ b ∈ Finset.univ.erase b₀, star (W (eA x b) (eB a b)) := by
      refine Finset.prod_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1]
    rw [hprod]
    simp only [Equiv.apply_symm_apply, Function.update_self]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Matrix.mul_apply, conjTranspose_apply]

/-- Helper: action of `factorOp b₀ B * tensorIso` on entries. -/
private lemma factorOp_mul_tensorIso_apply {dA dB N : ℕ} {α β : Type*}
    [Fintype α] [DecidableEq α]
    (eA : Fin dA ≃ (Fin N → α)) (eB : Fin dB ≃ (Fin N → β))
    (W : Matrix α β ℂ) (b₀ : Fin N) (B : Matrix α α ℂ) (x : Fin dA) (c : Fin dB) :
    (factorOp eA b₀ B * tensorIso eA eB W) x c =
      (∏ b ∈ Finset.univ.erase b₀, W (eA x b) (eB c b)) *
        (B * W) (eA x b₀) (eB c b₀) := by
  rw [Matrix.mul_apply]
  simp only [tensorIso, factorOp, Matrix.of_apply]
  rw [sum_factor_fiber eA b₀ x _ (fun y hy => by rw [ite_eq_right hy, zero_mul])]
  have hterm : ∀ u : α,
      (if ∀ b, b ≠ b₀ → eA x b = eA (eA.symm (Function.update (eA x) b₀ u)) b then
        B (eA x b₀) (eA (eA.symm (Function.update (eA x) b₀ u)) b₀) else 0) *
      (∏ b : Fin N, W (eA (eA.symm (Function.update (eA x) b₀ u)) b) (eB c b)) =
      (∏ b ∈ Finset.univ.erase b₀, W (eA x b) (eB c b)) *
        (B (eA x b₀) u * W u (eB c b₀)) := fun u => by
    have hso : ∀ b, b ≠ b₀ → eA x b = eA (eA.symm (Function.update (eA x) b₀ u)) b :=
      fun b hb => by simp [hb]
    rw [ite_eq_left hso, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b₀)]
    have hprod : ∏ b ∈ Finset.univ.erase b₀,
        W (eA (eA.symm (Function.update (eA x) b₀ u)) b) (eB c b) =
        ∏ b ∈ Finset.univ.erase b₀, W (eA x b) (eB c b) := by
      refine Finset.prod_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1]
    rw [hprod]
    simp only [Equiv.apply_symm_apply, Function.update_self]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Matrix.mul_apply]

/-- Exact single-factor conjugation by `tensorIso`. -/
theorem tensorIso_proj_single {dA dB N : ℕ} {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (eA : Fin dA ≃ (Fin N → α)) (eB : Fin dB ≃ (Fin N → β))
    {W : Matrix α β ℂ} (hW : Wᴴ * W = 1) (b₀ : Fin N) (A : Matrix α α ℂ) :
    (tensorIso eA eB W)ᴴ * factorOp eA b₀ A * tensorIso eA eB W =
      factorOp eB b₀ (Wᴴ * A * W) := by
  ext a c
  rw [Matrix.mul_apply]
  simp_rw [tensorIso_conjTranspose_mul_factorOp_apply]
  simp only [tensorIso, factorOp, Matrix.of_apply]
  have hsum : ∑ x : Fin dA,
      (∏ b ∈ Finset.univ.erase b₀, star (W (eA x b) (eB a b))) *
        (Wᴴ * A) (eB a b₀) (eA x b₀) *
      (∏ b : Fin N, W (eA x b) (eB c b)) =
      ∑ f : Fin N → α,
        ∏ b : Fin N,
          if b = b₀ then (Wᴴ * A) (eB a b₀) (f b) * W (f b) (eB c b₀)
          else star (W (f b) (eB a b)) * W (f b) (eB c b) := by
    refine Fintype.sum_equiv eA _ _ fun x => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀)]
    simp only [↓reduceIte]
    have herase : ∏ b ∈ Finset.univ.erase b₀,
        (if b = b₀ then (Wᴴ * A) (eB a b₀) (eA x b) * W (eA x b) (eB c b₀)
         else star (W (eA x b) (eB a b)) * W (eA x b) (eB c b)) =
        (∏ b ∈ Finset.univ.erase b₀, star (W (eA x b) (eB a b))) *
        (∏ b ∈ Finset.univ.erase b₀, W (eA x b) (eB c b)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun b hb => by rw [ite_eq_right (Finset.mem_erase.mp hb).1]
    rw [herase]; ring
  rw [hsum, ← Fintype.prod_sum (fun b u =>
        if b = b₀ then (Wᴴ * A) (eB a b₀) u * W u (eB c b₀)
        else star (W u (eB a b)) * W u (eB c b)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀)]
  have hb0 : (∑ u : α, if b₀ = b₀ then (Wᴴ * A) (eB a b₀) u * W u (eB c b₀)
      else star (W u (eB a b₀)) * W u (eB c b₀)) = (Wᴴ * A * W) (eB a b₀) (eB c b₀) := by
    simp only [↓reduceIte, Matrix.mul_apply]
  rw [hb0]
  have hother : ∏ b ∈ Finset.univ.erase b₀,
      (∑ u : α, if b = b₀ then (Wᴴ * A) (eB a b₀) u * W u (eB c b₀)
       else star (W u (eB a b)) * W u (eB c b)) =
      if ∀ b, b ≠ b₀ → eB a b = eB c b then 1 else 0 := by
    have hfac : ∀ b ∈ Finset.univ.erase b₀,
        (∑ u : α, if b = b₀ then (Wᴴ * A) (eB a b₀) u * W u (eB c b₀)
         else star (W u (eB a b)) * W u (eB c b)) =
        if eB a b = eB c b then 1 else 0 := fun b hb => by
      rw [Finset.sum_congr rfl fun u _ => ite_eq_right (Finset.mem_erase.mp hb).1]
      have h := congrFun (congrFun hW (eB a b)) (eB c b)
      simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h
    rw [Finset.prod_congr rfl hfac]
    by_cases hso : ∀ b, b ≠ b₀ → eB a b = eB c b
    · rw [ite_eq_left hso]
      exact Finset.prod_eq_one fun b hb => by rw [ite_eq_left (hso b (Finset.mem_erase.mp hb).1)]
    · rw [ite_eq_right hso]
      push Not at hso; rcases hso with ⟨b, hb, hneq⟩
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩) (ite_eq_right hneq)
  rw [hother]
  split_ifs <;> simp

/-- Exact two-factor product conjugation by `tensorIso` on distinct tiles `b₁ ≠ b₂`. -/
theorem tensorIso_proj_pair {dA dB N : ℕ} {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (eA : Fin dA ≃ (Fin N → α)) (eB : Fin dB ≃ (Fin N → β))
    {W : Matrix α β ℂ} (hW : Wᴴ * W = 1) {b₁ b₂ : Fin N} (hne : b₁ ≠ b₂)
    (A B : Matrix α α ℂ) :
    (tensorIso eA eB W)ᴴ * (factorOp eA b₁ A * factorOp eA b₂ B) * tensorIso eA eB W =
      factorOp eB b₁ (Wᴴ * A * W) * factorOp eB b₂ (Wᴴ * B * W) := by
  ext a c
  have hassoc : (tensorIso eA eB W)ᴴ * (factorOp eA b₁ A * factorOp eA b₂ B) * tensorIso eA eB W =
      ((tensorIso eA eB W)ᴴ * factorOp eA b₁ A) * (factorOp eA b₂ B * tensorIso eA eB W) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply]
  simp_rw [tensorIso_conjTranspose_mul_factorOp_apply, factorOp_mul_tensorIso_apply]
  have hb2_mem : b₂ ∈ Finset.univ.erase b₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b₂⟩
  have hb1_mem : b₁ ∈ Finset.univ.erase b₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ b₁⟩
  have hsum : ∑ x : Fin dA,
      ((∏ b ∈ Finset.univ.erase b₁, star (W (eA x b) (eB a b))) *
        (Wᴴ * A) (eB a b₁) (eA x b₁)) *
      ((∏ b ∈ Finset.univ.erase b₂, W (eA x b) (eB c b)) *
        (B * W) (eA x b₂) (eB c b₂)) =
      ∑ f : Fin N → α,
        ∏ b : Fin N,
          if b = b₁ then (Wᴴ * A) (eB a b₁) (f b) * W (f b) (eB c b₁)
          else if b = b₂ then star (W (f b) (eB a b₂)) * (B * W) (f b) (eB c b₂)
          else star (W (f b) (eB a b)) * W (f b) (eB c b) := by
    refine Fintype.sum_equiv eA _ _ fun x => ?_
    rw [← Finset.mul_prod_erase (Finset.univ.erase b₁) _ hb2_mem,
        ← Finset.mul_prod_erase (Finset.univ.erase b₂) _ hb1_mem,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₁),
        ← Finset.mul_prod_erase (Finset.univ.erase b₁) _ hb2_mem]
    simp only [↓reduceIte, hne.symm]
    rw [Finset.erase_right_comm (s := Finset.univ) (a := b₂) (b := b₁)]
    have hrest : ∏ b ∈ (Finset.univ.erase b₁).erase b₂,
        (if b = b₁ then (Wᴴ * A) (eB a b₁) (eA x b) * W (eA x b) (eB c b₁)
         else if b = b₂ then star (W (eA x b) (eB a b₂)) * (B * W) (eA x b) (eB c b₂)
         else star (W (eA x b) (eB a b)) * W (eA x b) (eB c b)) =
        (∏ b ∈ (Finset.univ.erase b₁).erase b₂, star (W (eA x b) (eB a b))) *
        (∏ b ∈ (Finset.univ.erase b₁).erase b₂, W (eA x b) (eB c b)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b hb => ?_
      have h2 : b ≠ b₂ := (Finset.mem_erase.mp hb).1
      have h1 : b ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      rw [ite_eq_right h1, ite_eq_right h2]
    rw [hrest]; ring
  rw [hsum, ← Fintype.prod_sum (fun b u =>
        if b = b₁ then (Wᴴ * A) (eB a b₁) u * W u (eB c b₁)
        else if b = b₂ then star (W u (eB a b₂)) * (B * W) u (eB c b₂)
        else star (W u (eB a b)) * W u (eB c b)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₁),
      ← Finset.mul_prod_erase (Finset.univ.erase b₁) _ hb2_mem]
  have hf1 : (∑ u : α,
      if b₁ = b₁ then (Wᴴ * A) (eB a b₁) u * W u (eB c b₁)
      else if b₁ = b₂ then star (W u (eB a b₂)) * (B * W) u (eB c b₂)
      else star (W u (eB a b₁)) * W u (eB c b₁)) = (Wᴴ * A * W) (eB a b₁) (eB c b₁) := by
    simp only [↓reduceIte, Matrix.mul_apply]
  have hf2 : (∑ u : α,
      if b₂ = b₁ then (Wᴴ * A) (eB a b₁) u * W u (eB c b₁)
      else if b₂ = b₂ then star (W u (eB a b₂)) * (B * W) u (eB c b₂)
      else star (W u (eB a b₂)) * W u (eB c b₂)) = (Wᴴ * B * W) (eB a b₂) (eB c b₂) := by
    simp only [hne.symm, ↓reduceIte]
    have h : Wᴴ * B * W = Wᴴ * (B * W) := Matrix.mul_assoc _ _ _
    rw [h, Matrix.mul_apply]; simp only [conjTranspose_apply]
  rw [hf1, hf2]
  -- Evaluate RHS at the unique intermediate state `m = eB.symm (update (eB a) b₁ (eB c b₁))`
  conv_rhs => rw [Matrix.mul_apply]
  set m := eB.symm (Function.update (eB a) b₁ (eB c b₁))
  rw [Finset.sum_eq_single m]
  · simp only [factorOp, Matrix.of_apply]
    have h1a : ∀ b, b ≠ b₁ → eB a b = eB m b := fun b hb => by simp [m, hb]
    have hother : ∏ b ∈ (Finset.univ.erase b₁).erase b₂,
        (∑ u : α,
          if b = b₁ then (Wᴴ * A) (eB a b₁) u * W u (eB c b₁)
          else if b = b₂ then star (W u (eB a b₂)) * (B * W) u (eB c b₂)
          else star (W u (eB a b)) * W u (eB c b)) =
        if ∀ b, b ≠ b₂ → eB m b = eB c b then 1 else 0 := by
      have hfac : ∀ b ∈ (Finset.univ.erase b₁).erase b₂,
          (∑ u : α,
            if b = b₁ then (Wᴴ * A) (eB a b₁) u * W u (eB c b₁)
            else if b = b₂ then star (W u (eB a b₂)) * (B * W) u (eB c b₂)
            else star (W u (eB a b)) * W u (eB c b)) =
          if eB a b = eB c b then 1 else 0 := fun b hb => by
        have h2 : b ≠ b₂ := (Finset.mem_erase.mp hb).1
        have h1 : b ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        rw [Finset.sum_congr rfl fun u _ => by rw [ite_eq_right h1, ite_eq_right h2]]
        have h := congrFun (congrFun hW (eB a b)) (eB c b)
        simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h
      rw [Finset.prod_congr rfl hfac]
      by_cases hso : ∀ b, b ≠ b₂ → eB m b = eB c b
      · rw [ite_eq_left hso]
        refine Finset.prod_eq_one fun b hb => ?_
        have h2 : b ≠ b₂ := (Finset.mem_erase.mp hb).1
        have h1 : b ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        rw [ite_eq_left ((h1a b h1).trans (hso b h2))]
      · rw [ite_eq_right hso]
        push Not at hso; rcases hso with ⟨b, hb2, hneq⟩
        have hb1 : b ≠ b₁ := fun h => by subst h; simp [m] at hneq
        have hmb : eB m b = eB a b := (h1a b hb1).symm
        rw [hmb] at hneq
        exact Finset.prod_eq_zero
          (Finset.mem_erase.mpr ⟨hb2, Finset.mem_erase.mpr ⟨hb1, Finset.mem_univ b⟩⟩) (ite_eq_right hneq)
    rw [hother, ite_eq_left h1a]
    simp only [m, Equiv.apply_symm_apply, Function.update_self, Function.update_of_ne hne.symm]
    split_ifs <;> ring
  · intro x _ hx
    simp only [factorOp, Matrix.of_apply]
    by_cases h1 : ∀ b, b ≠ b₁ → eB a b = eB x b
    · by_cases h2 : ∀ b, b ≠ b₂ → eB x b = eB c b
      · exfalso; apply hx; apply eB.injective; simp only [m, Equiv.apply_symm_apply]
        funext b
        by_cases hb : b = b₁
        · rw [hb]; simp [(h2 b₁ hne).symm]
        · simp [hb, (h1 b hb).symm]
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- **Generic Multi-Tile Spectral Gap Lifting (`tensorIso_sum_gap`)**:
    Allows tile-dependent unperturbed Hamiltonians `H_loc b` sharing the same local ground
    isometry `W` (`Wᴴ * W = 1`, `H_loc b * W = 0`) and a uniform local gap `Δ ≥ 0`. -/
theorem tensorIso_sum_gap {dA dB N : ℕ} {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (eA : Fin dA ≃ (Fin N → α)) (eB : Fin dB ≃ (Fin N → β))
    (H_loc : Fin N → Matrix α α ℂ) (hHerm : ∀ b, (H_loc b).IsHermitian)
    {W : Matrix α β ℂ} (hW : Wᴴ * W = 1)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hHW : ∀ b, H_loc b * W = 0)
    (hgap : ∀ (b : Fin N) (u : α → ℂ),
      Δ * vNormSq ((1 - W * Wᴴ) *ᵥ u) ≤
        (star ((1 - W * Wᴴ) *ᵥ u) ⬝ᵥ (H_loc b *ᵥ ((1 - W * Wᴴ) *ᵥ u))).re) :
    let H₀tot : Matrix (Fin dA) (Fin dA) ℂ := ∑ b : Fin N, factorOp eA b (H_loc b)
    let Wtot : Matrix (Fin dA) (Fin dB) ℂ := tensorIso eA eB W
    H₀tot * Wtot = 0 ∧
    ∀ w : Fin dA → ℂ,
      Δ * normSq ((1 - Wtot * Wtotᴴ) *ᵥ w) ≤
        rayleigh H₀tot ((1 - Wtot * Wtotᴴ) *ᵥ w) := by
  intro H₀tot Wtot
  set P_loc : Matrix α α ℂ := W * Wᴴ
  set Q_loc : Matrix α α ℂ := 1 - P_loc
  have hP_herm : P_loc.IsHermitian := by
    rw [IsHermitian]; simp [P_loc, conjTranspose_mul, conjTranspose_conjTranspose]
  have hP_idem : P_loc * P_loc = P_loc := by
    calc P_loc * P_loc = W * (Wᴴ * W) * Wᴴ := by simp [P_loc, Matrix.mul_assoc]
      _ = P_loc := by rw [hW, Matrix.mul_one]
  have hQ_herm : Q_loc.IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hP_herm.eq]
  have hQ_idem : Q_loc * Q_loc = Q_loc := by
    simp [Q_loc, mul_sub, sub_mul, hP_idem]
  have hH_P : ∀ b, H_loc b * P_loc = 0 := fun b => by
    dsimp [P_loc]; rw [← Matrix.mul_assoc, hHW b, Matrix.zero_mul]
  have hP_H : ∀ b, P_loc * H_loc b = 0 := fun b => by
    have h := congrArg Matrix.conjTranspose (hH_P b)
    simpa [conjTranspose_mul, (hHerm b).eq, hP_herm.eq] using h
  -- First prove `H₀tot * Wtot = 0`
  have hkill : H₀tot * Wtot = 0 := by
    dsimp [H₀tot, Wtot]
    rw [Matrix.sum_mul]
    refine Finset.sum_eq_zero fun b _ => ?_
    ext x c
    rw [factorOp_mul_tensorIso_apply, hHW b]
    simp
  refine ⟨hkill, ?_⟩
  -- For each tile `b`, `H_loc b - Δ • Q_loc ≥ 0` on all vectors `u : α → ℂ`
  have hH_ge_Q : ∀ (b : Fin N) (u : α → ℂ),
      0 ≤ (star u ⬝ᵥ ((H_loc b - (Δ : ℂ) • Q_loc) *ᵥ u)).re := fun b u => by
    have hQHQ : Q_loc * H_loc b * Q_loc = H_loc b := by
      simp [Q_loc, sub_mul, mul_sub, hP_H b, hH_P b]
    have h1 : (star u ⬝ᵥ (H_loc b *ᵥ u)).re =
        (star (Q_loc *ᵥ u) ⬝ᵥ (H_loc b *ᵥ (Q_loc *ᵥ u))).re := by
      have h : star u ⬝ᵥ (H_loc b *ᵥ u) = star (Q_loc *ᵥ u) ⬝ᵥ (H_loc b *ᵥ (Q_loc *ᵥ u)) := by
        calc star u ⬝ᵥ (H_loc b *ᵥ u)
            = star u ⬝ᵥ ((Q_loc * H_loc b * Q_loc) *ᵥ u) := by rw [hQHQ]
          _ = star u ⬝ᵥ (Q_locᴴ *ᵥ (H_loc b *ᵥ (Q_loc *ᵥ u))) := by
                rw [hQ_herm.eq, ← mulVec_mulVec, ← mulVec_mulVec]
          _ = star (Q_loc *ᵥ u) ⬝ᵥ (H_loc b *ᵥ (Q_loc *ᵥ u)) := by
                rw [dotProduct_mulVec, star_mulVec]
      rw [h]
    have h2 : (star u ⬝ᵥ (Q_loc *ᵥ u)).re = vNormSq (Q_loc *ᵥ u) := by
      have h : star u ⬝ᵥ (Q_loc *ᵥ u) = star (Q_loc *ᵥ u) ⬝ᵥ (Q_loc *ᵥ u) := by
        calc star u ⬝ᵥ (Q_loc *ᵥ u)
            = star u ⬝ᵥ ((Q_loc * Q_loc) *ᵥ u) := by rw [hQ_idem]
          _ = star u ⬝ᵥ (Q_locᴴ *ᵥ (Q_loc *ᵥ u)) := by rw [hQ_herm.eq, ← mulVec_mulVec]
          _ = star (Q_loc *ᵥ u) ⬝ᵥ (Q_loc *ᵥ u) := by rw [dotProduct_mulVec, star_mulVec]
      rw [h, vNormSq_eq_dot_re]
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h1, h2]
    linarith [hgap b u]
  -- Define tile projectors `P_b`, `Q_b = 1 - P_b`, and prefix products `pref m`
  let P_b : Fin N → Matrix (Fin dA) (Fin dA) ℂ := fun b => factorOp eA b P_loc
  let Q_b : Fin N → Matrix (Fin dA) (Fin dA) ℂ := fun b => factorOp eA b Q_loc
  have hQ_b_eq : ∀ b, Q_b b = 1 - P_b b := fun b => by
    dsimp [Q_b, P_b, Q_loc]; rw [factorOp_sub, factorOp_one]
  have hP_b_herm : ∀ b, (P_b b).IsHermitian := fun b => factorOp_isHermitian eA b hP_herm
  have hP_b_idem : ∀ b, P_b b * P_b b = P_b b := fun b => by
    dsimp [P_b]; rw [← factorOp_mul, hP_idem]
  have hP_b_comm : ∀ b₁ b₂, P_b b₁ * P_b b₂ = P_b b₂ * P_b b₁ := fun b₁ b₂ => by
    by_cases h : b₁ = b₂
    · rw [h]
    · exact factorOp_comm_ne eA h _ _
  have hQ_b_herm : ∀ b, (Q_b b).IsHermitian := fun b => factorOp_isHermitian eA b hQ_herm
  have hQ_b_idem : ∀ b, Q_b b * Q_b b = Q_b b := fun b => by
    dsimp [Q_b]; rw [← factorOp_mul, hQ_idem]
  let pref : ∀ m : ℕ, m ≤ N → Matrix (Fin dA) (Fin dA) ℂ := fun m _ =>
    ((List.finRange N).take m).foldl (fun acc b => acc * P_b b) 1
  have hpref_norm : ∀ m (hm : m ≤ N), opNormBound (pref m hm) 1 := by
    intro m hm; dsimp [pref]
    generalize ((List.finRange N).take m) = l
    induction l using List.reverseRecOn with
    | nil => simpa using opNormBound_one_gen
    | append_singleton l b ih =>
        rw [List.foldl_concat]
        simpa [mul_one] using opNormBound_mul ih (opNormBound_proj_gen (hP_b_herm b) (hP_b_idem b))
  have hpref_comm : ∀ m (hm : m ≤ N) (b : Fin N), pref m hm * P_b b = P_b b * pref m hm := by
    intro m hm b; dsimp [pref]
    generalize ((List.finRange N).take m) = l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l b' ih =>
        rw [List.foldl_concat, Matrix.mul_assoc, hP_b_comm b' b, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have hpref_herm : ∀ m (hm : m ≤ N), (pref m hm).IsHermitian := by
    intro m hm
    have haux : ∀ l : List (Fin N),
        (l.foldl (fun acc b => acc * P_b b) 1).IsHermitian ∧
        ∀ b, l.foldl (fun acc b => acc * P_b b) 1 * P_b b =
             P_b b * l.foldl (fun acc b => acc * P_b b) 1 := by
      intro l
      induction l using List.reverseRecOn with
      | nil => exact ⟨isHermitian_one, fun _ => by simp⟩
      | append_singleton l b ih =>
          rw [List.foldl_concat]
          refine ⟨?_, fun b' => ?_⟩
          · rw [IsHermitian, conjTranspose_mul, (hP_b_herm b).eq, ih.1.eq, ← ih.2 b]
          · rw [Matrix.mul_assoc, hP_b_comm b b', ← Matrix.mul_assoc, ih.2 b', Matrix.mul_assoc]
    exact (haux ((List.finRange N).take m)).1
  have hpref_idem : ∀ m (hm : m ≤ N), pref m hm * pref m hm = pref m hm := by
    intro m hm
    have haux : ∀ l : List (Fin N),
        l.foldl (fun acc b => acc * P_b b) 1 * l.foldl (fun acc b => acc * P_b b) 1 =
        l.foldl (fun acc b => acc * P_b b) 1 ∧
        ∀ b, l.foldl (fun acc b => acc * P_b b) 1 * P_b b =
             P_b b * l.foldl (fun acc b => acc * P_b b) 1 := by
      intro l
      induction l using List.reverseRecOn with
      | nil => exact ⟨by simp, fun _ => by simp⟩
      | append_singleton l b ih =>
          rw [List.foldl_concat]
          set M := l.foldl (fun acc b => acc * P_b b) 1
          refine ⟨?_, fun b' => ?_⟩
          · calc (M * P_b b) * (M * P_b b)
                = M * (P_b b * M) * P_b b := by simp only [Matrix.mul_assoc]
              _ = (M * M) * (P_b b * P_b b) := by rw [← ih.2 b]; simp only [Matrix.mul_assoc]
              _ = M * P_b b := by rw [ih.1, hP_b_idem b]
          · rw [Matrix.mul_assoc, hP_b_comm b b', ← Matrix.mul_assoc, ih.2 b', Matrix.mul_assoc]
    exact (haux ((List.finRange N).take m)).1
  have hpref_succ : ∀ m (hm : m < N), pref (m + 1) hm = pref m hm.le * P_b ⟨m, hm⟩ := by
    intro m hm; dsimp [pref]
    have htake : (List.finRange N).take (m + 1) = (List.finRange N).take m ++ [⟨m, hm⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp [hm])]; simp
    rw [htake, List.foldl_concat]
  -- Entrywise formula for `pref m`
  have hpref_ent : ∀ m (hm : m ≤ N) (r c : Fin dA),
      (pref m hm) r c =
        if ∀ b : Fin N, m ≤ b.val → eA r b = eA c b
        then ∏ b ∈ Finset.univ.filter (fun b : Fin N => b.val < m), P_loc (eA r b) (eA c b)
        else 0 := by
    intro m
    induction m with
    | zero =>
        intro _ r c
        have hp0 : pref 0 (Nat.zero_le N) = 1 := by simp [pref]
        rw [hp0, Matrix.one_apply]
        have hfilt : Finset.univ.filter (fun b : Fin N => b.val < 0) = ∅ := by ext b; simp
        rw [hfilt, Finset.prod_empty]
        by_cases hrc : r = c
        · subst hrc; simp
        · rw [ite_eq_right hrc, ite_eq_right]
          intro hall; exact hrc (eA.injective (funext fun b => hall b (Nat.zero_le _)))
    | succ m ih =>
        intro hm r c
        have hm_le : m ≤ N := Nat.le_of_succ_le hm
        rw [hpref_succ m hm, Matrix.mul_apply]
        set bm : Fin N := ⟨m, hm⟩
        have hsum_m : ∑ x : Fin dA, pref m hm_le r x * P_b bm x c =
            ∑ u : α, pref m hm_le r (eA.symm (Function.update (eA c) bm u)) *
              P_loc u (eA c bm) := by
          rw [sum_factor_fiber eA bm c _ (fun x hx => by
            dsimp [P_b, factorOp]
            rw [ite_eq_right (fun h => hx fun b hb => (h b hb).symm), mul_zero])]
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp [P_b, factorOp]
          rw [ite_eq_left (fun b hb => by simp [hb])]
          simp
        rw [hsum_m, Finset.sum_eq_single (eA r bm)]
        · rw [ih hm_le]
          have hcond : (∀ b : Fin N, m ≤ b.val → eA r b =
              eA (eA.symm (Function.update (eA c) bm (eA r bm))) b) ↔
              (∀ b : Fin N, m + 1 ≤ b.val → eA r b = eA c b) := by
            constructor
            · intro h b hb
              have hne : b ≠ bm := fun heq => by have := congrArg Fin.val heq; dsimp [bm] at this; omega
              simpa [hne] using h b (by omega)
            · intro h b hb
              by_cases hbm : b = bm
              · subst hbm; simp
              · have hgt : m + 1 ≤ b.val := by
                  have : b.val ≠ m := fun heq => hbm (Fin.ext heq); omega
                simpa [hbm] using h b hgt
          by_cases hge : ∀ b : Fin N, m + 1 ≤ b.val → eA r b = eA c b
          · rw [ite_eq_left (hcond.mpr hge), ite_eq_left hge]
            have hfilt : Finset.univ.filter (fun b : Fin N => b.val < m + 1) =
                insert bm (Finset.univ.filter (fun b : Fin N => b.val < m)) := by
              ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, bm]; omega
            have hnotmem : bm ∉ Finset.univ.filter (fun b : Fin N => b.val < m) := by simp [bm]
            rw [hfilt, Finset.prod_insert hnotmem, mul_comm]
            congr 1
            refine Finset.prod_congr rfl fun b hb => ?_
            have hblt : b.val < m := (Finset.mem_filter.mp hb).2
            have hne : b ≠ bm := fun heq => by have := congrArg Fin.val heq; dsimp [bm] at this; omega
            simp [hne]
          · rw [ite_eq_right (fun h => hge (hcond.mp h)), ite_eq_right hge, zero_mul]
        · intro u _ hu
          rw [ih hm_le]
          rw [ite_eq_right, zero_mul]
          intro hall
          have := hall bm le_rfl
          simp at this
          exact hu this.symm
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hpref_full : pref N le_rfl = Wtot * Wtotᴴ := by
    ext r c
    rw [hpref_ent N le_rfl r c, tensorIso_mul_conjTranspose_apply]
    have hvac : ∀ b : Fin N, N ≤ b.val → eA r b = eA c b := fun b hb => absurd hb (not_le_of_gt b.isLt)
    have hfilt : Finset.univ.filter (fun b : Fin N => b.val < N) = Finset.univ := by
      ext b; simp
    rw [ite_eq_left hvac, hfilt]
  -- Telescoping: `1 - Wtot * Wtotᴴ = ∑ m : Fin N, pref m * Q_b m`
  have htelescope : (1 : Matrix (Fin dA) (Fin dA) ℂ) - Wtot * Wtotᴴ =
      ∑ m : Fin N, pref m.val m.isLt.le * Q_b m := by
    have haux : ∀ k (hk : k ≤ N), (1 : Matrix (Fin dA) (Fin dA) ℂ) - pref k hk =
        ∑ m ∈ Finset.univ.filter (fun m : Fin N => m.val < k), pref m.val m.isLt.le * Q_b m := by
      intro k
      induction k with
      | zero =>
          intro _
          have hp0 : pref 0 (Nat.zero_le N) = 1 := by simp [pref]
          have hfilt : Finset.univ.filter (fun m : Fin N => m.val < 0) = ∅ := by ext m; simp
          rw [hp0, hfilt, sub_self, Finset.sum_empty]
      | succ k ih =>
          intro hk
          have hk_le : k ≤ N := Nat.le_of_succ_le hk
          let km : Fin N := ⟨k, hk⟩
          have hfilt : Finset.univ.filter (fun m : Fin N => m.val < k + 1) =
              insert km (Finset.univ.filter (fun m : Fin N => m.val < k)) := by
            ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, km]; omega
          have hnm : km ∉ Finset.univ.filter (fun m : Fin N => m.val < k) := by simp [km]
          rw [hfilt, Finset.sum_insert hnm, ← ih hk_le, hpref_succ k hk, hQ_b_eq km, mul_sub, Matrix.mul_one]
          abel
    have hfiltN : Finset.univ.filter (fun m : Fin N => m.val < N) = Finset.univ := by
      ext m; simp
    rw [← hpref_full, haux N le_rfl, hfiltN]
  -- Now prove the Rayleigh gap bound!
  intro w
  set u : Fin dA → ℂ := (1 - Wtot * Wtotᴴ) *ᵥ w
  have hPtot_herm : (Wtot * Wtotᴴ).IsHermitian := by
    rw [IsHermitian]; simp [conjTranspose_mul, conjTranspose_conjTranspose]
  have hPtot_idem : (Wtot * Wtotᴴ) * (Wtot * Wtotᴴ) = Wtot * Wtotᴴ := by
    calc (Wtot * Wtotᴴ) * (Wtot * Wtotᴴ)
        = Wtot * (Wtotᴴ * Wtot) * Wtotᴴ := by simp only [Matrix.mul_assoc]
      _ = Wtot * Wtotᴴ := by rw [tensorIso_isometry eA eB hW, Matrix.mul_one]
  have hQu : (1 - Wtot * Wtotᴴ) *ᵥ u = u := by
    dsimp [u]; rw [mulVec_mulVec]; simp [mul_sub, sub_mul, hPtot_idem]
  have hnorm_le_sum : normSq u ≤ ∑ m : Fin N, (star u ⬝ᵥ (Q_b m *ᵥ u)).re := by
    have h1 : normSq u = (star u ⬝ᵥ ((1 - Wtot * Wtotᴴ) *ᵥ u)).re := by
      rw [hQu, normSq_eq_dotProduct_re]
    rw [h1, htelescope, sum_mulVec_eq, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have hcomm_Q : pref m.val m.isLt.le * Q_b m = Q_b m * pref m.val m.isLt.le := by
      rw [hQ_b_eq m, mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, hpref_comm m.val m.isLt.le m]
    have hPQ_herm : (pref m.val m.isLt.le * Q_b m).IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, (hQ_b_herm m).eq, (hpref_herm m.val m.isLt.le).eq, hcomm_Q]
    have hPQ_idem : (pref m.val m.isLt.le * Q_b m) * (pref m.val m.isLt.le * Q_b m) =
        pref m.val m.isLt.le * Q_b m := by
      calc (pref m.val m.isLt.le * Q_b m) * (pref m.val m.isLt.le * Q_b m)
          = pref m.val m.isLt.le * (Q_b m * pref m.val m.isLt.le) * Q_b m := by simp only [Matrix.mul_assoc]
        _ = (pref m.val m.isLt.le * pref m.val m.isLt.le) * (Q_b m * Q_b m) := by
              rw [← hcomm_Q]; simp only [Matrix.mul_assoc]
        _ = pref m.val m.isLt.le * Q_b m := by rw [hpref_idem m.val m.isLt.le, hQ_b_idem]
    have hlhs : (star u ⬝ᵥ ((pref m.val m.isLt.le * Q_b m) *ᵥ u)).re =
        vNormSq (pref m.val m.isLt.le *ᵥ (Q_b m *ᵥ u)) := by
      have h : star u ⬝ᵥ ((pref m.val m.isLt.le * Q_b m) *ᵥ u) =
          star ((pref m.val m.isLt.le * Q_b m) *ᵥ u) ⬝ᵥ ((pref m.val m.isLt.le * Q_b m) *ᵥ u) := by
        calc star u ⬝ᵥ ((pref m.val m.isLt.le * Q_b m) *ᵥ u)
            = star u ⬝ᵥ (((pref m.val m.isLt.le * Q_b m) * (pref m.val m.isLt.le * Q_b m)) *ᵥ u) := by
                rw [hPQ_idem]
          _ = star u ⬝ᵥ ((pref m.val m.isLt.le * Q_b m)ᴴ *ᵥ ((pref m.val m.isLt.le * Q_b m) *ᵥ u)) := by
                rw [hPQ_herm.eq, ← mulVec_mulVec]
          _ = star ((pref m.val m.isLt.le * Q_b m) *ᵥ u) ⬝ᵥ ((pref m.val m.isLt.le * Q_b m) *ᵥ u) := by
                rw [dotProduct_mulVec, ← star_mulVec (pref m.val m.isLt.le * Q_b m) u]
      rw [h, vNormSq_eq_dot_re, ← mulVec_mulVec]
    have hrhs : (star u ⬝ᵥ (Q_b m *ᵥ u)).re = vNormSq (Q_b m *ᵥ u) := by
      have h : star u ⬝ᵥ (Q_b m *ᵥ u) = star (Q_b m *ᵥ u) ⬝ᵥ (Q_b m *ᵥ u) := by
        calc star u ⬝ᵥ (Q_b m *ᵥ u)
            = star u ⬝ᵥ ((Q_b m * Q_b m) *ᵥ u) := by rw [hQ_b_idem]
          _ = star u ⬝ᵥ ((Q_b m)ᴴ *ᵥ (Q_b m *ᵥ u)) := by rw [(hQ_b_herm m).eq, ← mulVec_mulVec]
          _ = star (Q_b m *ᵥ u) ⬝ᵥ (Q_b m *ᵥ u) := by rw [dotProduct_mulVec, ← star_mulVec (Q_b m) u]
      rw [h, vNormSq_eq_dot_re]
    rw [hlhs, hrhs]
    have hpn := (hpref_norm m.val m.isLt.le).2 (Q_b m *ᵥ u)
    simpa only [one_pow, one_mul] using hpn
  have hsum_H : Δ * ∑ b : Fin N, (star u ⬝ᵥ (Q_b b *ᵥ u)).re ≤ rayleigh H₀tot u := by
    dsimp [H₀tot, rayleigh]
    rw [Finset.mul_sum, sum_mulVec_eq, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have h0 : ∀ v : α → ℂ, (0 : ℝ) * vNormSq v ≤
        (star v ⬝ᵥ ((H_loc b - (Δ : ℂ) • Q_loc) *ᵥ v)).re := fun v => by rw [zero_mul]; exact hH_ge_Q b v
    have hlift := factorOp_rayleigh_ge eA b h0 u
    rw [zero_mul, factorOp_sub, factorOp_smul, sub_mulVec, smul_mulVec,
        dotProduct_sub, dotProduct_smul, Complex.sub_re, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hlift
    linarith
  exact (mul_le_mul_of_nonneg_left hnorm_le_sum hΔ).trans hsum_H

/-! ### Compatibility of `factorOp` with `blockSplitEquiv` and `bitSplitEquiv` -/

/-- Canonical bit-splitting equivalence `Fin (2^n) ≃ (Fin n → Fin 2)`. -/
def bitSplitEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Fin 2) where
  toFun x b := if x.val.testBit b.val then 1 else 0
  invFun f := packBits (fun b => f b = 1)
  left_inv x := by
    apply fin_two_pow_ext; intro b
    simp only [packBits_testBit, b.isLt, ↓reduceDIte]
    change decide ((if x.val.testBit b.val = true then (1 : Fin 2) else 0) = 1) = x.val.testBit b.val
    cases x.val.testBit b.val <;> rfl
  right_inv f := by
    funext b
    simp only [packBits_testBit, b.isLt, ↓reduceDIte]
    have h01 : (f b).val = 0 ∨ (f b).val = 1 := by have := (f b).isLt; omega
    rcases h01 with h | h <;> (apply Fin.ext; simp [Fin.ext_iff, h])

lemma factorOp_blockSplitEquiv_eq_embedOp (k N : ℕ) (b₀ : Fin N)
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    factorOp (blockSplitEquiv k N) b₀ A = embedOp (blockEmb k N b₀) A := by
  ext r c
  simp only [factorOp, embedOp, blockSplitEquiv, Equiv.coe_fn_mk, Matrix.of_apply]
  have hiff : (∀ b : Fin N, b ≠ b₀ → extractBits (blockEmb k N b) r = extractBits (blockEmb k N b) c) ↔
      sameOutside (blockEmb k N b₀) r c := by
    constructor
    · intro h q hq
      have hk : 0 < k := by
        by_contra h0; push Not at h0
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero h0
        have := q.isLt; simp [hk0] at this
      have hdiv : q.val / k < N := Nat.div_lt_of_lt_mul q.isLt
      have hmod : q.val % k < k := Nat.mod_lt q.val hk
      let b : Fin N := ⟨q.val / k, hdiv⟩
      let j : Fin k := ⟨q.val % k, hmod⟩
      have hbj : blockEmb k N b j = q := Fin.ext (by
        dsimp only [blockEmb, b, j]; exact Nat.div_add_mod q.val k)
      have hne : b ≠ b₀ := fun heq => hq j (by rw [← heq, hbj])
      have hex := congrArg (fun x : Fin (2 ^ k) => x.val.testBit j.val) (h b hne)
      simpa [extractBits_testBit, hbj] using hex
    · intro h b hne
      apply fin_two_pow_ext; intro j
      rw [extractBits_testBit, extractBits_testBit]
      exact h (blockEmb k N b j) (fun i hi => blockEmb_disjoint k N hne.symm i j hi)
  by_cases h : sameOutside (blockEmb k N b₀) r c
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

private lemma bitSplitEquiv_eq_iff (n : ℕ) (r c : Fin (2 ^ n)) (b : Fin n) :
    bitSplitEquiv n r b = bitSplitEquiv n c b ↔ r.val.testBit b.val = c.val.testBit b.val := by
  simp only [bitSplitEquiv, Equiv.coe_fn_mk]
  cases r.val.testBit b.val <;> cases c.val.testBit b.val <;> simp

lemma factorOp_bitSplitEquiv_spinHalfX (n : ℕ) (b₀ : Fin n) :
    factorOp (bitSplitEquiv n) b₀ spinHalfX = ((2 : ℂ)⁻¹) • σX n b₀ := by
  ext r c
  simp only [factorOp, Matrix.of_apply, Matrix.smul_apply, σX, smul_eq_mul]
  by_cases hrc : r = bitFlip n b₀ c
  · subst hrc
    have hall : ∀ b : Fin n, b ≠ b₀ → bitSplitEquiv n (bitFlip n b₀ c) b = bitSplitEquiv n c b :=
      fun b hb => (bitSplitEquiv_eq_iff n _ _ b).mpr (by
        have hne : b.val ≠ b₀.val := fun h => hb (Fin.ext h)
        simp [bitFlip_testBit, hne])
    rw [ite_eq_left hall]
    simp only [↓reduceIte, mul_one, bitSplitEquiv, Equiv.coe_fn_mk, bitFlip_testBit]
    cases c.val.testBit b₀.val <;> simp [spinHalfX]
  · simp only [hrc, ↓reduceIte, mul_zero]
    by_cases hall : ∀ b : Fin n, b ≠ b₀ → bitSplitEquiv n r b = bitSplitEquiv n c b
    · rw [ite_eq_left hall]
      by_cases hbit : r.val.testBit b₀.val = c.val.testBit b₀.val
      · simp only [bitSplitEquiv, Equiv.coe_fn_mk, hbit]
        cases c.val.testBit b₀.val <;> simp [spinHalfX]
      · exfalso; apply hrc
        apply fin_two_pow_ext; intro b
        rw [bitFlip_testBit]
        by_cases hb : b = b₀
        · subst hb; simp only [↓reduceIte]
          cases hr : r.val.testBit b.val <;> cases hc : c.val.testBit b.val <;> simp_all
        · have hne : b.val ≠ b₀.val := fun h => hb (Fin.ext h)
          simp only [hne, ↓reduceIte]
          exact (bitSplitEquiv_eq_iff n r c b).mp (hall b hb)
    · rw [ite_eq_right hall]

lemma factorOp_bitSplitEquiv_spinHalfY (n : ℕ) (b₀ : Fin n) :
    factorOp (bitSplitEquiv n) b₀ spinHalfY = ((2 : ℂ)⁻¹) • σY n b₀ := by
  ext r c
  simp only [factorOp, Matrix.of_apply, Matrix.smul_apply, σY, smul_eq_mul]
  by_cases hrc : r = bitFlip n b₀ c
  · subst hrc
    have hall : ∀ b : Fin n, b ≠ b₀ → bitSplitEquiv n (bitFlip n b₀ c) b = bitSplitEquiv n c b :=
      fun b hb => (bitSplitEquiv_eq_iff n _ _ b).mpr (by
        have hne : b.val ≠ b₀.val := fun h => hb (Fin.ext h)
        simp [bitFlip_testBit, hne])
    rw [ite_eq_left hall]
    simp only [↓reduceIte, bitSplitEquiv, Equiv.coe_fn_mk, bitFlip_testBit]
    cases c.val.testBit b₀.val <;> simp [spinHalfY] <;> ring
  · simp only [hrc, ↓reduceIte, mul_zero]
    by_cases hall : ∀ b : Fin n, b ≠ b₀ → bitSplitEquiv n r b = bitSplitEquiv n c b
    · rw [ite_eq_left hall]
      by_cases hbit : r.val.testBit b₀.val = c.val.testBit b₀.val
      · simp only [bitSplitEquiv, Equiv.coe_fn_mk, hbit]
        cases c.val.testBit b₀.val <;> simp [spinHalfY]
      · exfalso; apply hrc
        apply fin_two_pow_ext; intro b
        rw [bitFlip_testBit]
        by_cases hb : b = b₀
        · subst hb; simp only [↓reduceIte]
          cases hr : r.val.testBit b.val <;> cases hc : c.val.testBit b.val <;> simp_all
        · have hne : b.val ≠ b₀.val := fun h => hb (Fin.ext h)
          simp only [hne, ↓reduceIte]
          exact (bitSplitEquiv_eq_iff n r c b).mp (hall b hb)
    · rw [ite_eq_right hall]

lemma factorOp_bitSplitEquiv_spinHalfZ (n : ℕ) (b₀ : Fin n) :
    factorOp (bitSplitEquiv n) b₀ spinHalfZ = ((2 : ℂ)⁻¹) • σZ n b₀ := by
  ext r c
  simp only [factorOp, Matrix.of_apply, Matrix.smul_apply, σZ, smul_eq_mul]
  by_cases hrc : r = c
  · subst hrc
    rw [ite_eq_left (fun _ _ => rfl)]
    simp only [↓reduceIte, bitSplitEquiv, Equiv.coe_fn_mk]
    cases r.val.testBit b₀.val <;> simp [spinHalfZ]
  · simp only [hrc, ↓reduceIte, mul_zero]
    by_cases hall : ∀ b : Fin n, b ≠ b₀ → bitSplitEquiv n r b = bitSplitEquiv n c b
    · rw [ite_eq_left hall]
      by_cases hbit : r.val.testBit b₀.val = c.val.testBit b₀.val
      · exfalso; apply hrc
        apply fin_two_pow_ext; intro b
        by_cases hb : b = b₀
        · subst hb; exact hbit
        · exact (bitSplitEquiv_eq_iff n r c b).mp (hall b hb)
      · simp only [bitSplitEquiv, Equiv.coe_fn_mk]
        cases hr : r.val.testBit b₀.val <;> cases hc : c.val.testBit b₀.val <;> simp_all [spinHalfZ]
    · rw [ite_eq_right hall]

lemma factorOp_bitSplitEquiv_spinDot (n : ℕ) (u v : Fin n) :
    factorOp (bitSplitEquiv n) u spinHalfX * factorOp (bitSplitEquiv n) v spinHalfX +
    factorOp (bitSplitEquiv n) u spinHalfY * factorOp (bitSplitEquiv n) v spinHalfY +
    factorOp (bitSplitEquiv n) u spinHalfZ * factorOp (bitSplitEquiv n) v spinHalfZ =
      spinDot n u v := by
  rw [factorOp_bitSplitEquiv_spinHalfX, factorOp_bitSplitEquiv_spinHalfX,
      factorOp_bitSplitEquiv_spinHalfY, factorOp_bitSplitEquiv_spinHalfY,
      factorOp_bitSplitEquiv_spinHalfZ, factorOp_bitSplitEquiv_spinHalfZ]
  unfold spinDot heisenberg
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add]
  congr 1
  norm_num

/-! ## Section 1: Symmetric Subspace of a Ferromagnetic Path (`s` qubits) -/

/-- Left endpoint `f` of edge `f : Fin (s - 1)` on a path of `s` qubits. -/
def pathLeft (s : ℕ) (f : Fin (s - 1)) : Fin s := ⟨f.val, by omega⟩

/-- Right endpoint `f + 1` of edge `f : Fin (s - 1)` on a path of `s` qubits. -/
def pathRight (s : ℕ) (f : Fin (s - 1)) : Fin s := ⟨f.val + 1, by omega⟩

lemma pathLeft_ne_pathRight (s : ℕ) (f : Fin (s - 1)) : pathLeft s f ≠ pathRight s f := by
  intro h; have := congrArg Fin.val h; simp [pathLeft, pathRight] at this

/-- Ferromagnetic path Hamiltonian `H_path = ∑_{f=0}^{s-2} (-F_f) • (s_f · s_{f+1})`. -/
def H_path (s : ℕ) (F : Fin (s - 1) → ℝ) : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ :=
  ∑ f : Fin (s - 1), ((-F f : ℝ) : ℂ) • spinDot s (pathLeft s f) (pathRight s f)

/-- Shifted positive ferromagnetic path Hamiltonian
    `H_path_shift = (1/2) ∑_{f=0}^{s-2} F_f • (I - SWAP_{f, f+1})`. -/
def H_path_shift (s : ℕ) (F : Fin (s - 1) → ℝ) : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ :=
  ∑ f : Fin (s - 1), ((F f / 2 : ℝ) : ℂ) •
    ((1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ) - swapOp s (pathLeft s f) (pathRight s f))

lemma H_path_shift_eq (s : ℕ) (F : Fin (s - 1) → ℝ) :
    H_path_shift s F =
      H_path s F + (((∑ f : Fin (s - 1), F f / 4 : ℝ) : ℂ)) •
        (1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ) := by
  unfold H_path_shift H_path
  have hsum : (((∑ f : Fin (s - 1), F f / 4 : ℝ) : ℂ)) •
      (1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ) =
      ∑ f : Fin (s - 1), ((F f / 4 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ) := by
    rw [Complex.ofReal_sum, Finset.sum_smul]
  rw [hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [spinDot_eq_half_swap_sub_quarter s (pathLeft_ne_pathRight s f)]
  ext r c
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring

lemma H_path_isHermitian (s : ℕ) (F : Fin (s - 1) → ℝ) : (H_path s F).IsHermitian := by
  unfold H_path
  rw [IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [conjTranspose_smul, (spinDot_isHermitian s _ _).eq, RCLike.star_def, Complex.conj_ofReal]

lemma H_path_shift_isHermitian (s : ℕ) (F : Fin (s - 1) → ℝ) : (H_path_shift s F).IsHermitian := by
  unfold H_path_shift
  rw [IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_one, (swapOp_isHermitian s _ _).eq,
      RCLike.star_def, Complex.conj_ofReal]

/-! ### Permutation Action on `s` Qubits & Symmetric Projector `P_sym` -/

/-- Permute bits of `x : Fin (2^s)` by `π : Equiv.Perm (Fin s)`:
    bit `i` of `bitPerm s π x` is bit `π⁻¹ i` of `x`. -/
def bitPerm (s : ℕ) (π : Equiv.Perm (Fin s)) (x : Fin (2 ^ s)) : Fin (2 ^ s) :=
  packBits (fun i : Fin s => x.val.testBit (π⁻¹ i).val)

@[simp]
lemma bitPerm_testBit (s : ℕ) (π : Equiv.Perm (Fin s)) (x : Fin (2 ^ s)) (i : Fin s) :
    (bitPerm s π x).val.testBit i.val = x.val.testBit (π⁻¹ i).val := by
  simp [bitPerm, packBits_testBit, i.isLt]

lemma bitPerm_one (s : ℕ) (x : Fin (2 ^ s)) : bitPerm s 1 x = x := by
  apply fin_two_pow_ext; intro i; simp

lemma bitPerm_mul (s : ℕ) (π₁ π₂ : Equiv.Perm (Fin s)) (x : Fin (2 ^ s)) :
    bitPerm s (π₁ * π₂) x = bitPerm s π₁ (bitPerm s π₂ x) := by
  apply fin_two_pow_ext; intro i
  simp [Equiv.Perm.mul_apply]

lemma bitPerm_inv_self (s : ℕ) (π : Equiv.Perm (Fin s)) (x : Fin (2 ^ s)) :
    bitPerm s π⁻¹ (bitPerm s π x) = x := by
  rw [← bitPerm_mul, inv_mul_cancel, bitPerm_one]

lemma bitPerm_self_inv (s : ℕ) (π : Equiv.Perm (Fin s)) (x : Fin (2 ^ s)) :
    bitPerm s π (bitPerm s π⁻¹ x) = x := by
  rw [← bitPerm_mul, mul_inv_cancel, bitPerm_one]

lemma bitPerm_eq_iff (s : ℕ) (π : Equiv.Perm (Fin s)) (r c : Fin (2 ^ s)) :
    r = bitPerm s π c ↔ c = bitPerm s π⁻¹ r := by
  constructor <;> intro h <;> subst h
  · exact (bitPerm_inv_self s π c).symm
  · exact (bitPerm_self_inv s π r).symm

lemma bitPerm_swap (s : ℕ) (i j : Fin s) (x : Fin (2 ^ s)) :
    bitPerm s (Equiv.swap i j) x = bitSwap s i j x := by
  apply fin_two_pow_ext; intro k
  rw [bitPerm_testBit, bitSwap_testBit, Equiv.swap_inv]
  by_cases hki : k = i
  · subst hki; simp [Equiv.swap_apply_left]
  · have hki' : k.val ≠ i.val := fun h => hki (Fin.ext h)
    by_cases hkj : k = j
    · subst hkj; simp [hki', Equiv.swap_apply_right]
    · have hkj' : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      simp [hki', hkj', Equiv.swap_apply_of_ne_of_ne hki hkj]

lemma popcount_bitPerm (s : ℕ) (π : Equiv.Perm (Fin s)) (x : Fin (2 ^ s)) :
    popcount s (bitPerm s π x) = popcount s x := by
  unfold popcount
  refine Finset.card_bij (fun i _ => π⁻¹ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bitPerm_testBit] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h; exact π⁻¹.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨π j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bitPerm_testBit]
    simpa [Equiv.symm_apply_apply] using hj

/-- Unitary permutation matrix `permOp s π` permuting `s` qubits according to `π`. -/
def permOp (s : ℕ) (π : Equiv.Perm (Fin s)) : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ :=
  Matrix.of fun r c => if r = bitPerm s π c then 1 else 0

lemma permOp_one (s : ℕ) : permOp s 1 = 1 := by
  ext r c; simp [permOp, bitPerm_one, Matrix.one_apply]

lemma permOp_mul (s : ℕ) (π₁ π₂ : Equiv.Perm (Fin s)) :
    permOp s (π₁ * π₂) = permOp s π₁ * permOp s π₂ := by
  ext r c
  rw [Matrix.mul_apply]
  simp only [permOp, Matrix.of_apply]
  rw [Finset.sum_eq_single (bitPerm s π₂ c)]
  · simp [bitPerm_mul]
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma permOp_swap (s : ℕ) (i j : Fin s) :
    permOp s (Equiv.swap i j) = swapOp s i j := by
  ext r c; simp [permOp, swapOp, bitPerm_swap]

lemma permOp_conjTranspose (s : ℕ) (π : Equiv.Perm (Fin s)) :
    (permOp s π)ᴴ = permOp s π⁻¹ := by
  ext r c
  simp only [permOp, conjTranspose_apply, Matrix.of_apply]
  by_cases h : c = bitPerm s π r
  · rw [ite_eq_left h, ite_eq_left ((bitPerm_eq_iff s π c r).mp h), star_one]
  · have h' : r ≠ bitPerm s π⁻¹ c := fun hr => h ((bitPerm_eq_iff s π c r).mpr hr)
    rw [ite_eq_right h, ite_eq_right h', star_zero]

lemma permOp_unitary_left (s : ℕ) (π : Equiv.Perm (Fin s)) :
    (permOp s π)ᴴ * permOp s π = 1 := by
  rw [permOp_conjTranspose, ← permOp_mul, inv_mul_cancel, permOp_one]

lemma permOp_normSq (s : ℕ) (π : Equiv.Perm (Fin s)) (v : Fin (2 ^ s) → ℂ) :
    vNormSq (permOp s π *ᵥ v) = vNormSq v :=
  vNormSq_isometry_gen (permOp_unitary_left s π) v

lemma permOp_eucNorm (s : ℕ) (π : Equiv.Perm (Fin s)) (v : Fin (2 ^ s) → ℂ) :
    eucNorm (permOp s π *ᵥ v) = eucNorm v := by
  simp [eucNorm, permOp_normSq]

/-- Symmetric-subspace projector `P_sym s = (1 / s!) ∑_{π ∈ S_s} permOp s π`. -/
def P_sym (s : ℕ) : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ :=
  (((Nat.factorial s : ℝ)⁻¹ : ℝ) : ℂ) • ∑ π : Equiv.Perm (Fin s), permOp s π

/-- Explicit orthonormal Dicke-basis isometry `W_sym s : Matrix (Fin (2^s)) (Fin (s + 1)) ℂ`:
    column `k : Fin (s + 1)` is the uniform superposition of all `s`-bit strings of Hamming
    weight `k`, normalized by `1 / √(Nat.choose s k)`. -/
def W_sym (s : ℕ) : Matrix (Fin (2 ^ s)) (Fin (s + 1)) ℂ :=
  Matrix.of fun x k =>
    if popcount s x = k.val then ((Real.sqrt (Nat.choose s k.val) : ℝ) : ℂ)⁻¹ else 0

/-! ### Combinatorial Counting Lemmas for `W_sym` and `P_sym` -/

lemma card_popcount_eq_choose (s k : ℕ) :
    (Finset.univ.filter (fun x : Fin (2 ^ s) => popcount s x = k)).card = Nat.choose s k := by
  have h1 : (Finset.univ.filter (fun x : Fin (2 ^ s) => popcount s x = k)).card =
      ((Finset.univ : Finset (Fin s)).powersetCard k).card := by
    refine Finset.card_bij
      (fun x _ => Finset.univ.filter (fun i : Fin s => x.val.testBit i.val)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ heq
      apply fin_two_pow_ext; intro i
      have hi := Finset.ext_iff.mp heq i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases h1 : x₁.val.testBit i.val <;> cases h2 : x₂.val.testBit i.val <;> simp_all
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨packBits (fun i : Fin s => decide (i ∈ S)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold popcount
        have hflt : (Finset.univ.filter fun i : Fin s => (packBits (fun j : Fin s => decide (j ∈ S))).val.testBit i.val) = S := by
          ext i; simp [packBits_testBit]
        rw [hflt, hS.2]
      · ext i; simp [packBits_testBit]
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma W_sym_isometry (s : ℕ) : (W_sym s)ᴴ * W_sym s = 1 := by
  ext k₁ k₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [W_sym, conjTranspose_apply, Matrix.of_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    rw [ite_eq_left rfl]
    have hpos : (0 : ℝ) < (Nat.choose s k₁.val : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp k₁.isLt)
    have hinv_sq :
        star (((Real.sqrt (Nat.choose s k₁.val) : ℝ) : ℂ)⁻¹) *
        ((Real.sqrt (Nat.choose s k₁.val) : ℝ) : ℂ)⁻¹ = ((Nat.choose s k₁.val : ℝ) : ℂ)⁻¹ := by
      rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt hpos.le]
    have hsum : ∑ x : Fin (2 ^ s),
        star (if popcount s x = k₁.val then ((Real.sqrt (Nat.choose s k₁.val) : ℝ) : ℂ)⁻¹ else 0) *
        (if popcount s x = k₁.val then ((Real.sqrt (Nat.choose s k₁.val) : ℝ) : ℂ)⁻¹ else 0) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ s) => popcount s x = k₁.val),
          ((Nat.choose s k₁.val : ℝ) : ℂ)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : popcount s x = k₁.val
      · simp only [hx, ↓reduceIte, hinv_sq]
      · simp only [hx, ↓reduceIte, star_zero, mul_zero]
    rw [hsum, Finset.sum_const, card_popcount_eq_choose, nsmul_eq_mul]
    have hne : ((Nat.choose s k₁.val : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    simpa only [Complex.ofReal_natCast] using mul_inv_cancel₀ hne
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : popcount s x = k₁.val
    · have h2 : k₁.val ≠ k₂.val := fun h => hk (Fin.ext h)
      simp only [h1, h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, star_zero, zero_mul]

private lemma card_perm_bitPerm_eq (s : ℕ) (r c : Fin (2 ^ s)) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin s) => r = bitPerm s π c)).card =
      if popcount s r = popcount s c then
        Nat.factorial (popcount s r) * Nat.factorial (s - popcount s r)
      else 0 := by
  by_cases hpop : popcount s r = popcount s c
  · rw [ite_eq_left hpop]
    let Sr : Finset (Fin s) := Finset.univ.filter (fun i : Fin s => r.val.testBit i.val)
    let Sc : Finset (Fin s) := Finset.univ.filter (fun i : Fin s => c.val.testBit i.val)
    have hSr_card : Sr.card = popcount s r := rfl
    have hSc_card : Sc.card = popcount s r := hpop.symm
    have hSrn_card : (Finset.univ.filter (fun i : Fin s => i ∉ Sr)).card = s - popcount s r := by
      have heq : Finset.univ.filter (fun i : Fin s => i ∉ Sr) = Srᶜ := by ext i; simp
      rw [heq, Finset.card_compl, Fintype.card_fin, hSr_card]
    have hScn_card : (Finset.univ.filter (fun i : Fin s => i ∉ Sc)).card = s - popcount s r := by
      have heq : Finset.univ.filter (fun i : Fin s => i ∉ Sc) = Scᶜ := by ext i; simp
      rw [heq, Finset.card_compl, Fintype.card_fin, hSc_card]
    have hiff : ∀ π : Equiv.Perm (Fin s),
        r = bitPerm s π c ↔ ∀ j : Fin s, π j ∈ Sr ↔ j ∈ Sc := fun π => by
      constructor
      · intro h j
        simp only [Sr, Sc, Finset.mem_filter, Finset.mem_univ, true_and]
        have htb := congrArg (fun x : Fin (2 ^ s) => x.val.testBit (π j).val) h
        simp only [bitPerm_testBit] at htb
        have hinv : π⁻¹ (π j) = j := π.symm_apply_apply j
        rw [hinv] at htb
        rw [htb]
      · intro h
        apply fin_two_pow_ext; intro i
        rw [bitPerm_testBit]
        have hi := h (π⁻¹ i)
        have hinv : π (π⁻¹ i) = i := π.apply_symm_apply i
        simp only [hinv, Sr, Sc, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases hr : r.val.testBit i.val <;> cases hc : c.val.testBit (π⁻¹ i).val <;> simp_all
    -- Equiv between valid permutations and pairs of bijections `(Sc ≃ Sr) × (Scᶜ ≃ Srᶜ)`
    let ePerm : { π : Equiv.Perm (Fin s) // r = bitPerm s π c } ≃
        ({j : Fin s // j ∈ Sc} ≃ {i : Fin s // i ∈ Sr}) ×
        ({j : Fin s // j ∉ Sc} ≃ {i : Fin s // i ∉ Sr}) :=
      { toFun := fun ⟨π, hπ⟩ =>
          have h := (hiff π).mp hπ
          ({ toFun := fun j => ⟨π j.1, (h j.1).mpr j.2⟩
             invFun := fun i => ⟨π⁻¹ i.1, (h (π⁻¹ i.1)).mp (by simp)⟩
             left_inv := fun j => Subtype.ext (π.symm_apply_apply j.1)
             right_inv := fun i => Subtype.ext (π.apply_symm_apply i.1) },
           { toFun := fun j => ⟨π j.1, fun hi => j.2 ((h j.1).mp hi)⟩
             invFun := fun i => ⟨π⁻¹ i.1, fun hj => i.2 (by simpa using (h (π⁻¹ i.1)).mpr hj)⟩
             left_inv := fun j => Subtype.ext (π.symm_apply_apply j.1)
             right_inv := fun i => Subtype.ext (π.apply_symm_apply i.1) })
        invFun := fun ⟨e1, e2⟩ =>
          ⟨{ toFun := fun j => if hj : j ∈ Sc then (e1 ⟨j, hj⟩).1 else (e2 ⟨j, hj⟩).1
             invFun := fun i => if hi : i ∈ Sr then (e1.symm ⟨i, hi⟩).1 else (e2.symm ⟨i, hi⟩).1
             left_inv := fun j => by
               by_cases hj : j ∈ Sc
               · simp only [hj, ↓reduceDIte, (e1 ⟨j, hj⟩).2]
                 exact congrArg Subtype.val (e1.symm_apply_apply ⟨j, hj⟩)
               · simp only [hj, ↓reduceDIte, (e2 ⟨j, hj⟩).2]
                 exact congrArg Subtype.val (e2.symm_apply_apply ⟨j, hj⟩)
             right_inv := fun i => by
               by_cases hi : i ∈ Sr
               · simp only [hi, ↓reduceDIte, (e1.symm ⟨i, hi⟩).2]
                 exact congrArg Subtype.val (e1.apply_symm_apply ⟨i, hi⟩)
               · simp only [hi, ↓reduceDIte, (e2.symm ⟨i, hi⟩).2]
                 exact congrArg Subtype.val (e2.apply_symm_apply ⟨i, hi⟩) },
           (hiff _).mpr fun j => by
             by_cases hj : j ∈ Sc
             · simp [hj, (e1 ⟨j, hj⟩).2]
             · simp [hj, (e2 ⟨j, hj⟩).2]⟩
        left_inv := fun ⟨π, hπ⟩ => by
          apply Subtype.ext; ext j; by_cases hj : j ∈ Sc <;> simp
        right_inv := fun ⟨e1, e2⟩ => by
          ext ⟨j, hj⟩
          · simp
          · simp [hj] }
    have hcard1 : Fintype.card {j : Fin s // j ∈ Sc} = popcount s r := by
      rw [Fintype.card_coe]; exact hSc_card
    have hcard2 : Fintype.card {i : Fin s // i ∈ Sr} = popcount s r := by
      rw [Fintype.card_coe]; exact hSr_card
    have hcard3 : Fintype.card {j : Fin s // j ∉ Sc} = s - popcount s r := by
      rw [Fintype.card_subtype]; exact hScn_card
    have hcard4 : Fintype.card {i : Fin s // i ∉ Sr} = s - popcount s r := by
      rw [Fintype.card_subtype]; exact hSrn_card
    obtain ⟨eq1⟩ := Fintype.card_eq.mp (hcard1.trans hcard2.symm)
    obtain ⟨eq2⟩ := Fintype.card_eq.mp (hcard3.trans hcard4.symm)
    have hce1 : Fintype.card ({j : Fin s // j ∈ Sc} ≃ {i : Fin s // i ∈ Sr}) = Nat.factorial (popcount s r) := by
      have htr : ({j : Fin s // j ∈ Sc} ≃ {i : Fin s // i ∈ Sr}) ≃ Equiv.Perm {j : Fin s // j ∈ Sc} :=
        Equiv.equivCongr (Equiv.refl _) eq1.symm
      rw [Fintype.card_congr htr, Fintype.card_perm, hcard1]
    have hce2 : Fintype.card ({j : Fin s // j ∉ Sc} ≃ {i : Fin s // i ∉ Sr}) = Nat.factorial (s - popcount s r) := by
      have htr : ({j : Fin s // j ∉ Sc} ≃ {i : Fin s // i ∉ Sr}) ≃ Equiv.Perm {j : Fin s // j ∉ Sc} :=
        Equiv.equivCongr (Equiv.refl _) eq2.symm
      rw [Fintype.card_congr htr, Fintype.card_perm, hcard3]
    rw [← Fintype.card_subtype, Fintype.card_congr ePerm, Fintype.card_prod, hce1, hce2]
  · rw [ite_eq_right hpop]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun π _ h => hpop ?_)
    rw [h, popcount_bitPerm]

/-- Exact equivalence between the Dicke projector `W_sym s * (W_sym s)ᴴ` and the
    permutation-averaged symmetric projector `P_sym s`. -/
theorem W_sym_proj_eq_P_sym (s : ℕ) : W_sym s * (W_sym s)ᴴ = P_sym s := by
  ext r c
  rw [Matrix.mul_apply]
  simp only [W_sym, P_sym, permOp, conjTranspose_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.of_apply, smul_eq_mul]
  have hrhs : (∑ π : Equiv.Perm (Fin s), if r = bitPerm s π c then (1 : ℂ) else 0) =
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin s) => r = bitPerm s π c)).card : ℂ) := by
    rw [Finset.sum_boole]
  rw [hrhs, card_perm_bitPerm_eq]
  have hpop_lt : popcount s r < s + 1 := Nat.lt_succ_of_le (popcount_le s r)
  rw [Finset.sum_eq_single ⟨popcount s r, hpop_lt⟩]
  · by_cases hpop : popcount s r = popcount s c
    · rw [ite_eq_left rfl, ite_eq_left hpop.symm, ite_eq_left hpop]
      have hch_pos : (0 : ℝ) < (Nat.choose s (popcount s r) : ℝ) := by
        exact_mod_cast Nat.choose_pos (popcount_le s r)
      have hlhs : ((Real.sqrt (Nat.choose s (popcount s r)) : ℝ) : ℂ)⁻¹ *
          star (((Real.sqrt (Nat.choose s (popcount s r)) : ℝ) : ℂ)⁻¹) =
          ((Nat.choose s (popcount s r) : ℝ) : ℂ)⁻¹ := by
        rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
            Real.mul_self_sqrt hch_pos.le]
      rw [hlhs]
      have hfac := Nat.choose_mul_factorial_mul_factorial (popcount_le s r)
      have hfacC : (Nat.choose s (popcount s r) : ℂ) *
          ((Nat.factorial (popcount s r) * Nat.factorial (s - popcount s r) : ℕ) : ℂ) =
          (Nat.factorial s : ℂ) := by
        exact_mod_cast (by simpa [Nat.mul_assoc] using hfac)
      have hs_ne : (Nat.factorial s : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos s).ne'
      have hc_ne : (Nat.choose s (popcount s r) : ℂ) ≠ 0 := by exact_mod_cast hch_pos.ne'
      simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
      field_simp [hs_ne, hc_ne]
      linear_combination -hfacC
    · rw [ite_eq_left rfl, ite_eq_right (Ne.symm hpop), ite_eq_right hpop]
      simp
  · intro k _ hk
    have hne : popcount s r ≠ k.val := fun h => hk (Fin.ext h.symm)
    simp [hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

lemma permOp_mul_W_sym (s : ℕ) (π : Equiv.Perm (Fin s)) :
    permOp s π * W_sym s = W_sym s := by
  ext r k
  rw [Matrix.mul_apply]
  simp only [permOp, W_sym, Matrix.of_apply]
  rw [Finset.sum_eq_single (bitPerm s π⁻¹ r)]
  · rw [bitPerm_self_inv, ite_eq_left rfl, one_mul, popcount_bitPerm]
  · intro x _ hx
    have hne : r ≠ bitPerm s π x := fun h => hx ((bitPerm_eq_iff s π r x).mp h)
    simp only [hne, ↓reduceIte, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

lemma swapOp_mul_W_sym (s : ℕ) (i j : Fin s) :
    swapOp s i j * W_sym s = W_sym s := by
  rw [← permOp_swap, permOp_mul_W_sym]

lemma W_sym_conjTranspose_mul_swapOp (s : ℕ) (i j : Fin s) :
    (W_sym s)ᴴ * swapOp s i j = (W_sym s)ᴴ := by
  have h := congrArg Matrix.conjTranspose (swapOp_mul_W_sym s i j)
  simpa [conjTranspose_mul, (swapOp_isHermitian s i j).eq] using h

lemma H_path_shift_mul_W_sym (s : ℕ) (F : Fin (s - 1) → ℝ) :
    H_path_shift s F * W_sym s = 0 := by
  unfold H_path_shift
  rw [Matrix.sum_mul]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, swapOp_mul_W_sym, sub_self, smul_zero]

/-! ### Path Spectral Gap `g_1 = F_min / (4 * s^4)` via Adjacent-Swap Telescoping -/

/-- Lift an adjacent swap index `f : Fin (m - 1)` to `Fin m` (`m + 1 - 1`). -/
private def adjSwapPerm (s : ℕ) (f : Fin (s - 1)) : Equiv.Perm (Fin s) :=
  Equiv.swap (pathLeft s f) (pathRight s f)

/-- Every permutation of `Fin s` is a product of at most `s^2` adjacent transpositions. -/
lemma exists_adj_swap_list : ∀ (s : ℕ) (π : Equiv.Perm (Fin s)),
    ∃ l : List (Fin (s - 1)), l.length ≤ s ^ 2 ∧ π = (l.map (adjSwapPerm s)).prod
  | 0, π => ⟨[], by simp, Subsingleton.elim _ _⟩
  | 1, π => ⟨[], by simp, Subsingleton.elim _ _⟩
  | m + 2, π => by
      -- Let `k = (π (Fin.last (m + 1))).val ≤ m + 1`.
      -- Move `k` up to `m + 1` via `τ_list = [k, k+1, ..., m]` (reversed for left-application):
      -- first prove helper: for any `k ≤ m + 1`, there is a list `ls` of length `(m + 1) - k`
      -- whose product `τ` maps `⟨k, _⟩` to `Fin.last (m + 1)`.
      have hmove : ∀ k (hk : k ≤ m + 1),
          ∃ ls : List (Fin (m + 1)), ls.length = m + 1 - k ∧
            (ls.map (adjSwapPerm (m + 2))).prod ⟨k, by omega⟩ = Fin.last (m + 1) := by
        intro k hk
        -- Induction on `d = m + 1 - k`
        obtain ⟨d, hd⟩ : ∃ d, m + 1 - k = d := ⟨m + 1 - k, rfl⟩
        induction d generalizing k with
        | zero =>
            refine ⟨[], by simp; omega, ?_⟩
            simp only [List.map_nil, List.prod_nil, Equiv.Perm.coe_one, id_eq]
            apply Fin.ext; simp [Fin.last]; omega
        | succ d ih =>
            have hk' : k + 1 ≤ m + 1 := by omega
            have hd' : m + 1 - (k + 1) = d := by omega
            obtain ⟨ls, hlen, hprod⟩ := ih (k + 1) hk' hd'
            let fk : Fin (m + 1) := ⟨k, by omega⟩
            refine ⟨ls ++ [fk], by simp [hlen]; omega, ?_⟩
            rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
                Equiv.Perm.mul_apply]
            have hsw : adjSwapPerm (m + 2) fk ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by
              unfold adjSwapPerm
              have hL : (⟨k, by omega⟩ : Fin (m + 2)) = pathLeft (m + 2) fk := by
                ext; simp [pathLeft, fk]
              rw [hL, Equiv.swap_apply_left]; rfl
            rw [hsw, hprod]
      let k := (π (Fin.last (m + 1))).val
      have hk : k ≤ m + 1 := Nat.lt_succ_iff.mp (π (Fin.last (m + 1))).isLt
      obtain ⟨ls, hls_len, hls_hit⟩ := hmove k hk
      set τ : Equiv.Perm (Fin (m + 2)) := (ls.map (adjSwapPerm (m + 2))).prod
      set π' : Equiv.Perm (Fin (m + 2)) := τ * π
      have hfix : π' (Fin.last (m + 1)) = Fin.last (m + 1) := by
        dsimp [π']
        have heq : π (Fin.last (m + 1)) = ⟨k, by omega⟩ := Fin.ext rfl
        rw [heq, hls_hit]
      -- Restrict `π'` to `Fin (m + 1)`
      let π_sub : Equiv.Perm (Fin (m + 1)) :=
        { toFun := fun i => ⟨(π' i.castSucc).val, by
            have hne : π' i.castSucc ≠ Fin.last (m + 1) := by
              rw [← hfix]; intro h; exact Fin.castSucc_ne_last i (π'.injective h)
            have hlt := (π' i.castSucc).isLt
            have hnv : (π' i.castSucc).val ≠ m + 1 := fun hv => hne (Fin.ext hv)
            omega⟩
          invFun := fun i => ⟨(π'.symm i.castSucc).val, by
            have hfix_inv : π'.symm (Fin.last (m + 1)) = Fin.last (m + 1) := by
              have h := congrArg π'.symm hfix; simpa using h.symm
            have hne : π'.symm i.castSucc ≠ Fin.last (m + 1) := by
              rw [← hfix_inv]; intro h; exact Fin.castSucc_ne_last i (π'.symm.injective h)
            have hlt := (π'.symm i.castSucc).isLt
            have hnv : (π'.symm i.castSucc).val ≠ m + 1 := fun hv => hne (Fin.ext hv)
            omega⟩
          left_inv := fun i => Fin.ext (by
            have hcs : (⟨(π' i.castSucc).val, by
              have hne : π' i.castSucc ≠ Fin.last (m + 1) := by
                rw [← hfix]; intro h; exact Fin.castSucc_ne_last i (π'.injective h)
              have hlt := (π' i.castSucc).isLt
              have hnv : (π' i.castSucc).val ≠ m + 1 := fun hv => hne (Fin.ext hv)
              omega⟩ : Fin (m + 1)).castSucc = π' i.castSucc := Fin.ext rfl
            change (π'.symm ((⟨(π' i.castSucc).val, _⟩ : Fin (m + 1)).castSucc)).val = i.val
            rw [hcs]
            exact congrArg Fin.val (π'.symm_apply_apply i.castSucc))
          right_inv := fun i => Fin.ext (by
            have hcs : (⟨(π'.symm i.castSucc).val, by
              have hfix_inv : π'.symm (Fin.last (m + 1)) = Fin.last (m + 1) := by
                have h := congrArg π'.symm hfix; simpa using h.symm
              have hne : π'.symm i.castSucc ≠ Fin.last (m + 1) := by
                rw [← hfix_inv]; intro h; exact Fin.castSucc_ne_last i (π'.symm.injective h)
              have hlt := (π'.symm i.castSucc).isLt
              have hnv : (π'.symm i.castSucc).val ≠ m + 1 := fun hv => hne (Fin.ext hv)
              omega⟩ : Fin (m + 1)).castSucc = π'.symm i.castSucc := Fin.ext rfl
            change (π' ((⟨(π'.symm i.castSucc).val, _⟩ : Fin (m + 1)).castSucc)).val = i.val
            rw [hcs]
            exact congrArg Fin.val (π'.apply_symm_apply i.castSucc)) }
      obtain ⟨l_sub, hl_sub_len, hl_sub_eq⟩ := exists_adj_swap_list (m + 1) π_sub
      -- Embed `l_sub : List (Fin m)` into `List (Fin (m + 1))` via `Fin.castSucc`
      let liftIdx : Fin m → Fin (m + 1) := Fin.castSucc
      let l_lift : List (Fin (m + 1)) := l_sub.map liftIdx
      have hlift_prod : (l_lift.map (adjSwapPerm (m + 2))).prod = π' := by
        -- Prove that lifting a list of swaps in `Fin (m + 1)` acts as `π_sub` on `castSucc` and fixes `last`
        have hlift_act : ∀ (l : List (Fin m)),
            (∀ i : Fin (m + 1), ((l.map liftIdx).map (adjSwapPerm (m + 2))).prod i.castSucc =
              ((l.map (adjSwapPerm (m + 1))).prod i).castSucc) ∧
            ((l.map liftIdx).map (adjSwapPerm (m + 2))).prod (Fin.last (m + 1)) = Fin.last (m + 1) := by
          intro l
          induction l with
          | nil => exact ⟨fun i => by simp, by simp⟩
          | cons f rest ih =>
              simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
              refine ⟨fun i => ?_, ?_⟩
              · rw [ih.1 i]
                unfold adjSwapPerm
                generalize (rest.map (fun g => Equiv.swap (pathLeft (m + 1) g) (pathRight (m + 1) g))).prod i = j
                by_cases h1 : j = pathLeft (m + 1) f
                · rw [h1]
                  have hL : (pathLeft (m + 1) f).castSucc = pathLeft (m + 2) (liftIdx f) := by
                    ext; simp [pathLeft, liftIdx]
                  rw [hL, Equiv.swap_apply_left, Equiv.swap_apply_left]
                  ext; simp [pathRight, liftIdx]
                · by_cases h2 : j = pathRight (m + 1) f
                  · rw [h2]
                    have hR : (pathRight (m + 1) f).castSucc = pathRight (m + 2) (liftIdx f) := by
                      ext; simp [pathRight, liftIdx]
                    rw [hR, Equiv.swap_apply_right, Equiv.swap_apply_right]
                    ext; simp [pathLeft, liftIdx]
                  · have h1' : j.castSucc ≠ pathLeft (m + 2) (liftIdx f) := fun h => h1 (by
                      ext; have := congrArg Fin.val h; simpa [pathLeft, liftIdx] using this)
                    have h2' : j.castSucc ≠ pathRight (m + 2) (liftIdx f) := fun h => h2 (by
                      ext; have := congrArg Fin.val h; simpa [pathRight, liftIdx] using this)
                    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
              · rw [ih.2]
                unfold adjSwapPerm
                have h1 : Fin.last (m + 1) ≠ pathLeft (m + 2) (liftIdx f) := fun h => by
                  have := congrArg Fin.val h; simp [Fin.last, pathLeft, liftIdx] at this; omega
                have h2 : Fin.last (m + 1) ≠ pathRight (m + 2) (liftIdx f) := fun h => by
                  have := congrArg Fin.val h; simp [Fin.last, pathRight, liftIdx] at this; omega
                exact Equiv.swap_apply_of_ne_of_ne h1 h2
        ext i
        by_cases hi : i.val < m + 1
        · have hi_eq : i = (⟨i.val, hi⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
          rw [hi_eq, (hlift_act l_sub).1 ⟨i.val, hi⟩, ← hl_sub_eq]
          rfl
        · have hi_eq : i = Fin.last (m + 1) := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
          rw [hi_eq, (hlift_act l_sub).2, hfix]
      -- Now `τ⁻¹ = (ls.reverse.map (adjSwapPerm (m+2))).prod` since each swap is self-inverse!
      have hrev_inv : ∀ l : List (Fin (m + 1)),
          (l.reverse.map (adjSwapPerm (m + 2))).prod = ((l.map (adjSwapPerm (m + 2))).prod)⁻¹ := by
        intro l
        induction l with
        | nil => simp
        | cons f rest ih =>
            simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
              List.prod_append, List.prod_cons, List.prod_nil, mul_one, _root_.mul_inv_rev, ih,
              adjSwapPerm, Equiv.swap_inv]
      refine ⟨ls.reverse ++ l_lift, ?_, ?_⟩
      · simp only [List.length_append, List.length_reverse, l_lift, List.length_map, hls_len]
        have hlen_le : m + 1 - k ≤ m + 1 := Nat.sub_le _ _
        nlinarith
      · rw [List.map_append, List.prod_append, hrev_inv ls, hlift_prod]
        dsimp [π', τ]
        rw [← mul_assoc, inv_mul_cancel, one_mul]

/-- Telescoping norm bound for `1 - permOp s π` on any state `ψ` of shifted path energy `a`. -/
lemma eucNorm_one_sub_permOp_le (s : ℕ) {F : Fin (s - 1) → ℝ} {F_min : ℝ}
    (hFmin_pos : 0 < F_min) (hF : ∀ f, F_min ≤ F f)
    (π : Equiv.Perm (Fin s)) (ψ : Fin (2 ^ s) → ℂ) :
    eucNorm ((1 - permOp s π) *ᵥ ψ) ≤
      2 * (s : ℝ) ^ 2 * Real.sqrt (rayleigh (H_path_shift s F) ψ / F_min) := by
  -- Step 1: Each adjacent swap term `T_f = 1 - swapOp s (pathLeft s f) (pathRight s f)` satisfies
  -- `normSq (T_f *ᵥ ψ) = 2 * rayleigh T_f ψ ≤ 4 * a / F_min`.
  let T : Fin (s - 1) → Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ :=
    fun f => 1 - swapOp s (pathLeft s f) (pathRight s f)
  have hT_norm : ∀ f, vNormSq (T f *ᵥ ψ) = 2 * rayleigh (T f) ψ := fun f => by
    have hTh : (T f).IsHermitian := by
      dsimp [T]; rw [IsHermitian, conjTranspose_sub, conjTranspose_one, (swapOp_isHermitian s _ _).eq]
    have hT2 : T f * T f = (2 : ℂ) • T f := by
      dsimp [T]
      simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, swapOp_mul_self]
      ext r c; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [← vNormSq_eq_dot_re]
    have hdot : star (T f *ᵥ ψ) ⬝ᵥ (T f *ᵥ ψ) = (2 : ℂ) * (star ψ ⬝ᵥ (T f *ᵥ ψ)) := by
      calc star (T f *ᵥ ψ) ⬝ᵥ (T f *ᵥ ψ)
          = (star ψ ᵥ* (T f)ᴴ) ⬝ᵥ (T f *ᵥ ψ) := by rw [star_mulVec]
        _ = star ψ ⬝ᵥ ((T f * T f) *ᵥ ψ) := by rw [hTh.eq, ← dotProduct_mulVec, mulVec_mulVec]
        _ = star ψ ⬝ᵥ (((2 : ℂ) • T f) *ᵥ ψ) := by rw [hT2]
        _ = (2 : ℂ) * (star ψ ⬝ᵥ (T f *ᵥ ψ)) := by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hdot, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    rfl
  have hT_nonneg : ∀ f, 0 ≤ rayleigh (T f) ψ := fun f => by
    have := vNormSq_nonneg (T f *ᵥ ψ); linarith [hT_norm f]
  have hH_ray : rayleigh (H_path_shift s F) ψ = ∑ f : Fin (s - 1), (F f / 2) * rayleigh (T f) ψ := by
    unfold H_path_shift
    rw [rayleigh_sum]
    exact Finset.sum_congr rfl fun f _ => rayleigh_real_smul (F f / 2) (T f) ψ
  have hT_euc : ∀ f : Fin (s - 1),
      eucNorm (T f *ᵥ ψ) ≤ 2 * Real.sqrt (rayleigh (H_path_shift s F) ψ / F_min) := fun f => by
    have hterm_le : (F_min / 2) * rayleigh (T f) ψ ≤ rayleigh (H_path_shift s F) ψ := by
      rw [hH_ray]
      have h1 : (F_min / 2) * rayleigh (T f) ψ ≤ (F f / 2) * rayleigh (T f) ψ :=
        mul_le_mul_of_nonneg_right (by linarith [hF f]) (hT_nonneg f)
      have h2 : (F f / 2) * rayleigh (T f) ψ ≤ ∑ g : Fin (s - 1), (F g / 2) * rayleigh (T g) ψ :=
        Finset.single_le_sum (fun g _ => mul_nonneg (by linarith [hF g]) (hT_nonneg g)) (Finset.mem_univ f)
      exact h1.trans h2
    have hns_le : vNormSq (T f *ᵥ ψ) ≤ 4 * (rayleigh (H_path_shift s F) ψ / F_min) := by
      rw [hT_norm f, mul_div_assoc', le_div_iff₀ hFmin_pos]
      linarith
    have ha_nn : 0 ≤ rayleigh (H_path_shift s F) ψ / F_min :=
      div_nonneg (le_trans (mul_nonneg (by linarith) (hT_nonneg f)) hterm_le) hFmin_pos.le
    calc eucNorm (T f *ᵥ ψ)
        ≤ Real.sqrt (4 * (rayleigh (H_path_shift s F) ψ / F_min)) := Real.sqrt_le_sqrt hns_le
      _ = Real.sqrt (2 ^ 2) * Real.sqrt (rayleigh (H_path_shift s F) ψ / F_min) := by
            rw [← Real.sqrt_mul (by norm_num)]; norm_num
      _ = 2 * Real.sqrt (rayleigh (H_path_shift s F) ψ / F_min) := by
            rw [Real.sqrt_sq (by norm_num)]
  -- Step 2: Telescope along the list `l` of `≤ s^2` adjacent swaps
  obtain ⟨l, hl_len, hl_eq⟩ := exists_adj_swap_list s π
  have hlist_bound : ∀ ls : List (Fin (s - 1)),
      eucNorm ((1 - permOp s (ls.map (adjSwapPerm s)).prod) *ᵥ ψ) ≤
        (ls.length : ℝ) * (2 * Real.sqrt (rayleigh (H_path_shift s F) ψ / F_min)) := by
    intro ls
    induction ls with
    | nil =>
        simp only [List.map_nil, List.prod_nil, permOp_one, sub_self, zero_mulVec, eucNorm_zero,
          List.length_nil, Nat.cast_zero, zero_mul, le_refl]
    | cons f rest ih =>
        simp only [List.map_cons, List.prod_cons, permOp_mul, List.length_cons, Nat.cast_add,
          Nat.cast_one]
        set U := permOp s (adjSwapPerm s f)
        set V := permOp s (rest.map (adjSwapPerm s)).prod
        have hdecomp : (1 - U * V) *ᵥ ψ = (1 - U) *ᵥ ψ + U *ᵥ ((1 - V) *ᵥ ψ) := by
          rw [sub_mulVec, sub_mulVec, sub_mulVec, one_mulVec, mulVec_sub, ← mulVec_mulVec]
          abel
        have hU_eq : 1 - U = T f := by dsimp [U, T, adjSwapPerm]; rw [permOp_swap]
        rw [hdecomp]
        calc eucNorm ((1 - U) *ᵥ ψ + U *ᵥ ((1 - V) *ᵥ ψ))
            ≤ eucNorm ((1 - U) *ᵥ ψ) + eucNorm (U *ᵥ ((1 - V) *ᵥ ψ)) := eucNorm_add_le _ _
          _ = eucNorm (T f *ᵥ ψ) + eucNorm ((1 - V) *ᵥ ψ) := by rw [hU_eq, permOp_eucNorm]
          _ ≤ 2 * Real.sqrt (rayleigh (H_path_shift s F) ψ / F_min) +
              (rest.length : ℝ) * (2 * Real.sqrt (rayleigh (H_path_shift s F) ψ / F_min)) :=
              add_le_add (hT_euc f) ih
          _ = ((rest.length : ℝ) + 1) * (2 * Real.sqrt (rayleigh (H_path_shift s F) ψ / F_min)) := by
              ring
  rw [hl_eq]
  have hl_r : (l.length : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast hl_len
  have hsqrt_nn : 0 ≤ 2 * Real.sqrt (rayleigh (H_path_shift s F) ψ / F_min) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  calc eucNorm ((1 - permOp s (l.map (adjSwapPerm s)).prod) *ᵥ ψ)
      ≤ (l.length : ℝ) * (2 * Real.sqrt (rayleigh (H_path_shift s F) ψ / F_min)) := hlist_bound l
    _ ≤ (s : ℝ) ^ 2 * (2 * Real.sqrt (rayleigh (H_path_shift s F) ψ / F_min)) :=
        mul_le_mul_of_nonneg_right hl_r hsqrt_nn
    _ = 2 * (s : ℝ) ^ 2 * Real.sqrt (rayleigh (H_path_shift s F) ψ / F_min) := by ring

/-- **Ferromagnetic Path Spectral Gap**:
    For every `s ≥ 1`, positive path couplings `F_f ≥ F_min > 0`, and every vector `w`,
    `(F_min / (4 * s^4)) * ‖(1 - P_sym) w‖² ≤ ⟨(1 - P_sym) w, H_path_shift (1 - P_sym) w⟩`. -/
theorem path_sym_gap (s : ℕ) (hs : 1 ≤ s) {F : Fin (s - 1) → ℝ} {F_min : ℝ}
    (hFmin_pos : 0 < F_min) (hF : ∀ f, F_min ≤ F f) (w : Fin (2 ^ s) → ℂ) :
    (F_min / (4 * (s : ℝ) ^ 4)) * normSq ((1 - W_sym s * (W_sym s)ᴴ) *ᵥ w) ≤
      rayleigh (H_path_shift s F) ((1 - W_sym s * (W_sym s)ᴴ) *ᵥ w) := by
  rw [W_sym_proj_eq_P_sym]
  set ψ : Fin (2 ^ s) → ℂ := (1 - P_sym s) *ᵥ w
  have hP_idem : P_sym s * P_sym s = P_sym s := by
    rw [← W_sym_proj_eq_P_sym]
    calc W_sym s * (W_sym s)ᴴ * (W_sym s * (W_sym s)ᴴ)
        = W_sym s * ((W_sym s)ᴴ * W_sym s) * (W_sym s)ᴴ := by simp only [Matrix.mul_assoc]
      _ = W_sym s * (W_sym s)ᴴ := by rw [W_sym_isometry, Matrix.mul_one]
  have hQψ : (1 - P_sym s) *ᵥ ψ = ψ := by
    dsimp [ψ]; rw [mulVec_mulVec]; simp [mul_sub, sub_mul, hP_idem]
  have hcard : (Fintype.card (Equiv.Perm (Fin s)) : ℝ) = (Nat.factorial s : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hfac_pos : (0 : ℝ) < (Nat.factorial s : ℝ) := by exact_mod_cast Nat.factorial_pos s
  have havg : (1 - P_sym s) *ᵥ ψ =
      (((Nat.factorial s : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ π : Equiv.Perm (Fin s), (1 - permOp s π) *ᵥ ψ := by
    have hmat : (1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ) - P_sym s =
        (((Nat.factorial s : ℝ)⁻¹ : ℝ) : ℂ) •
          ∑ π : Equiv.Perm (Fin s), (1 - permOp s π) := by
      unfold P_sym
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin, smul_sub]
      congr 1
      have hne : ((Nat.factorial s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hfac_pos.ne'
      have hns : (Nat.factorial s) • (1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ) =
          ((Nat.factorial s : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ) := by
        ext r c; simp [Matrix.smul_apply]
      rw [hns, smul_smul]
      have hinv : (((Nat.factorial s : ℝ)⁻¹ : ℝ) : ℂ) * ((Nat.factorial s : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hfac_pos.ne', Complex.ofReal_one]
      rw [hinv, one_smul]
    rw [hmat, smul_mulVec, sum_mulVec_eq]
  have hbound : eucNorm ψ ≤ 2 * (s : ℝ) ^ 2 * Real.sqrt (rayleigh (H_path_shift s F) ψ / F_min) := by
    conv_lhs => rw [← hQψ, havg]
    rw [eucNorm_smul_real, abs_of_pos (inv_pos.mpr hfac_pos)]
    calc (Nat.factorial s : ℝ)⁻¹ * eucNorm (∑ π : Equiv.Perm (Fin s), (1 - permOp s π) *ᵥ ψ)
        ≤ (Nat.factorial s : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin s), eucNorm ((1 - permOp s π) *ᵥ ψ) :=
          mul_le_mul_of_nonneg_left (eucNorm_sum_le _ _) (inv_pos.mpr hfac_pos).le
      _ ≤ (Nat.factorial s : ℝ)⁻¹ * ∑ _π : Equiv.Perm (Fin s),
            (2 * (s : ℝ) ^ 2 * Real.sqrt (rayleigh (H_path_shift s F) ψ / F_min)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun π _ => eucNorm_one_sub_permOp_le s hFmin_pos hF π ψ)
            (inv_pos.mpr hfac_pos).le
      _ = 2 * (s : ℝ) ^ 2 * Real.sqrt (rayleigh (H_path_shift s F) ψ / F_min) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← mul_assoc,
              inv_mul_cancel₀ hfac_pos.ne', one_mul]
  have ha_nn : 0 ≤ rayleigh (H_path_shift s F) ψ := by
    unfold H_path_shift
    rw [rayleigh_sum]
    refine Finset.sum_nonneg fun f _ => ?_
    rw [rayleigh_real_smul]
    refine mul_nonneg (by linarith [hF f]) ?_
    -- `rayleigh (1 - swapOp) ψ = (1/2) normSq ((1 - swapOp) *ᵥ ψ) ≥ 0`
    let T := (1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ) - swapOp s (pathLeft s f) (pathRight s f)
    have hTh : T.IsHermitian := by
      dsimp [T]; rw [IsHermitian, conjTranspose_sub, conjTranspose_one, (swapOp_isHermitian s _ _).eq]
    have hT2 : T * T = (2 : ℂ) • T := by
      dsimp [T]; simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, swapOp_mul_self]
      ext r c; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hns : vNormSq (T *ᵥ ψ) = 2 * rayleigh T ψ := by
      rw [← vNormSq_eq_dot_re]
      have hdot : star (T *ᵥ ψ) ⬝ᵥ (T *ᵥ ψ) = (2 : ℂ) * (star ψ ⬝ᵥ (T *ᵥ ψ)) := by
        calc star (T *ᵥ ψ) ⬝ᵥ (T *ᵥ ψ)
            = (star ψ ᵥ* Tᴴ) ⬝ᵥ (T *ᵥ ψ) := by rw [star_mulVec]
          _ = star ψ ⬝ᵥ ((T * T) *ᵥ ψ) := by rw [hTh.eq, ← dotProduct_mulVec, mulVec_mulVec]
          _ = (2 : ℂ) * (star ψ ⬝ᵥ (T *ᵥ ψ)) := by rw [hT2, smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hdot, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]; rfl
    linarith [vNormSq_nonneg (T *ᵥ ψ)]
  have hsq : normSq ψ ≤ 4 * (s : ℝ) ^ 4 * (rayleigh (H_path_shift s F) ψ / F_min) := by
    have h1 := pow_le_pow_left₀ (eucNorm_nonneg ψ) hbound 2
    rw [eucNorm_sq, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg ha_nn hFmin_pos.le)] at h1
    have hpow : ((2 : ℝ) ^ 2 * ((s : ℝ) ^ 2) ^ 2) = 4 * (s : ℝ) ^ 4 := by ring
    simpa only [normSq_eq_vNormSq, hpow] using h1
  have hs4_pos : (0 : ℝ) < 4 * (s : ℝ) ^ 4 := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hs4_pos]
  have hmul := mul_le_mul_of_nonneg_left hsq hFmin_pos.le
  have hcancel : F_min * (4 * (s : ℝ) ^ 4 * (rayleigh (H_path_shift s F) ψ / F_min)) =
      rayleigh (H_path_shift s F) ψ * (4 * (s : ℝ) ^ 4) := by
    field_simp [hFmin_pos.ne']
  linarith

/-! ### Spin-`s/2` Angular Momentum Operators on `Fin (s + 1)` & Single-Site Projections -/

/-- Spin-`s/2` raising operator `S_sym^+` on `Fin (s + 1)` (`|k⟩` has `m_z = s/2 - k`). -/
def S_symP (s : ℕ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ :=
  Matrix.of fun k₁ k₂ =>
    if k₁.val + 1 = k₂.val then ((Real.sqrt (((k₁.val + 1) * (s - k₁.val) : ℕ) : ℝ) : ℝ) : ℂ)
    else 0

/-- Spin-`s/2` lowering operator `S_sym^- = (S_sym^+)ᴴ` on `Fin (s + 1)`. -/
def S_symM (s : ℕ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ := (S_symP s)ᴴ

/-- Spin-`s/2` `z`-operator `S_sym^z = diag(s/2 - k)` on `Fin (s + 1)`. -/
def S_symZ (s : ℕ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ :=
  Matrix.diagonal fun k : Fin (s + 1) => (s : ℂ) / 2 - (k.val : ℂ)

/-- Spin-`s/2` `x`-operator `S_sym^x = (S_sym^+ + S_sym^-) / 2`. -/
def S_symX (s : ℕ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ :=
  ((2 : ℂ)⁻¹) • (S_symP s + S_symM s)

/-- Spin-`s/2` `y`-operator `S_sym^y = -(i / 2) (S_sym^+ - S_sym^-)`. -/
def S_symY (s : ℕ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ :=
  (-(Complex.I / 2)) • (S_symP s - S_symM s)

lemma S_symP_conjTranspose (s : ℕ) : (S_symP s)ᴴ = S_symM s := rfl

lemma S_symM_conjTranspose (s : ℕ) : (S_symM s)ᴴ = S_symP s := by
  unfold S_symM; rw [conjTranspose_conjTranspose]

lemma S_symM_apply (s : ℕ) (k₁ k₂ : Fin (s + 1)) :
    S_symM s k₁ k₂ =
      if k₂.val + 1 = k₁.val then ((Real.sqrt (((k₂.val + 1) * (s - k₂.val) : ℕ) : ℝ) : ℝ) : ℂ)
      else 0 := by
  simp only [S_symM, S_symP, conjTranspose_apply, Matrix.of_apply]
  split_ifs <;> simp [RCLike.star_def, Complex.conj_ofReal]

lemma S_symZ_isHermitian (s : ℕ) : (S_symZ s).IsHermitian := by
  ext i j
  simp only [S_symZ, conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

lemma S_symX_isHermitian (s : ℕ) : (S_symX s).IsHermitian := by
  rw [IsHermitian, S_symX, conjTranspose_smul, conjTranspose_add, S_symP_conjTranspose,
      S_symM_conjTranspose]
  rw [add_comm (S_symM s) (S_symP s)]
  have : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
  rw [this]

lemma S_symY_isHermitian (s : ℕ) : (S_symY s).IsHermitian := by
  rw [IsHermitian, S_symY, conjTranspose_smul, conjTranspose_sub, S_symP_conjTranspose,
      S_symM_conjTranspose]
  ext r c
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, RCLike.star_def, map_neg, map_div₀,
    Complex.conj_I, map_ofNat]
  ring

lemma W_sym_conj_totalSz (s : ℕ) : (W_sym s)ᴴ * totalSz s * W_sym s = S_symZ s := by
  ext k₁ k₂
  rw [Matrix.mul_apply, S_symZ, Matrix.diagonal_apply]
  have h1 : ∀ x : Fin (2 ^ s), ((W_sym s)ᴴ * totalSz s) k₁ x =
      star (W_sym s x k₁) * ((s : ℂ) / 2 - (popcount s x : ℂ)) := fun x => by
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, totalSz_apply]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [h1]
  by_cases hk : k₁ = k₂
  · subst hk
    rw [ite_eq_left rfl]
    have hsum : ∑ x : Fin (2 ^ s),
        star (W_sym s x k₁) * ((s : ℂ) / 2 - (popcount s x : ℂ)) * W_sym s x k₁ =
        ((s : ℂ) / 2 - (k₁.val : ℂ)) * ∑ x : Fin (2 ^ s), star (W_sym s x k₁) * W_sym s x k₁ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [W_sym, Matrix.of_apply]
      by_cases hx : popcount s x = k₁.val
      · rw [ite_eq_left hx, hx]; ring
      · rw [ite_eq_right hx]; simp
    have horth := congrFun (congrFun (W_sym_isometry s) k₁) k₁
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at horth
    rw [hsum, horth, mul_one]
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [W_sym, Matrix.of_apply]
    by_cases h1 : popcount s x = k₁.val
    · have h2 : k₁.val ≠ k₂.val := fun h => hk (Fin.ext h)
      simp only [h1, h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, star_zero, zero_mul]

lemma W_sym_conj_totalSp (s : ℕ) : (W_sym s)ᴴ * totalSp s * W_sym s = S_symP s := by
  ext k₁ k₂
  rw [Matrix.mul_apply, S_symP, Matrix.of_apply]
  have h1 : ∀ y : Fin (2 ^ s), ((W_sym s)ᴴ * totalSp s) k₁ y =
      ∑ i : Fin s, if y.val.testBit i.val = true then star (W_sym s (bitFlip s i y) k₁) else 0 := fun y => by
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, totalSp, Matrix.sum_apply, σPlus, Matrix.of_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (bitFlip s i y)]
    · by_cases hy : y.val.testBit i.val = true <;> simp [hy]
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [h1]
  by_cases hstep : k₁.val + 1 = k₂.val
  · rw [ite_eq_left hstep]
    have hsum : ∑ y : Fin (2 ^ s),
        (∑ i : Fin s, if y.val.testBit i.val = true then star (W_sym s (bitFlip s i y) k₁) else 0) *
          W_sym s y k₂ =
        ∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ s) => popcount s y = k₂.val),
          (k₂.val : ℂ) * (((Real.sqrt (Nat.choose s k₁.val) : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt (Nat.choose s k₂.val) : ℝ) : ℂ)⁻¹) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : popcount s y = k₂.val
      · rw [ite_eq_left hy]
        have hWy : W_sym s y k₂ = ((Real.sqrt (Nat.choose s k₂.val) : ℝ) : ℂ)⁻¹ := by
          simp [W_sym, hy]
        rw [hWy]
        have hinner : (∑ i : Fin s, if y.val.testBit i.val = true then star (W_sym s (bitFlip s i y) k₁) else 0) =
            (k₂.val : ℂ) * ((Real.sqrt (Nat.choose s k₁.val) : ℝ) : ℂ)⁻¹ := by
          have hterm : ∀ i : Fin s,
              (if y.val.testBit i.val = true then star (W_sym s (bitFlip s i y) k₁) else 0) =
              if y.val.testBit i.val = true then ((Real.sqrt (Nat.choose s k₁.val) : ℝ) : ℂ)⁻¹ else 0 := fun i => by
            by_cases hi : y.val.testBit i.val = true
            · rw [ite_eq_left hi, ite_eq_left hi]
              have hpop := popcount_bitFlip_of_true s i y hi
              have hpk : popcount s (bitFlip s i y) = k₁.val := by omega
              simp [W_sym, hpk, RCLike.star_def, Complex.conj_ofReal]
            · simp [hi]
          simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          exact_mod_cast hy
        rw [hinner]; ring
      · rw [ite_eq_right hy]
        have hWy : W_sym s y k₂ = 0 := by simp [W_sym, hy]
        rw [hWy, mul_zero]
    rw [hsum, Finset.sum_const, card_popcount_eq_choose, nsmul_eq_mul]
    -- Algebra: `C(s, k₂) * k₂ / (√C(s, k₁) * √C(s, k₂)) = √(k₂ * (s - k₁))`!
    have habsorb : Nat.choose s k₂.val * k₂.val = Nat.choose s k₁.val * (s - k₁.val) := by
      have hk1 : k₁.val + 1 ≤ s := by omega
      have h1 := Nat.choose_mul_succ_eq s k₁.val
      -- `C(s, k₁) * (s - k₁) = C(s, k₁ + 1) * (k₁ + 1)` (Wait: `Nat.choose_succ_right_eq`!)
      have h2 := Nat.choose_succ_right_eq s k₁.val
      rw [← hstep]
      linarith
    have hc1_pos : (0 : ℝ) < (Nat.choose s k₁.val : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k₁.val ≤ s)
    have hc2_pos : (0 : ℝ) < (Nat.choose s k₂.val : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k₂.val ≤ s)
    have hreal : (Nat.choose s k₂.val : ℝ) *
        ((k₂.val : ℝ) * ((Real.sqrt (Nat.choose s k₁.val))⁻¹ * (Real.sqrt (Nat.choose s k₂.val))⁻¹)) =
        Real.sqrt (((k₁.val + 1) * (s - k₁.val) : ℕ) : ℝ) := by
      have hs1_pos : 0 < Real.sqrt (Nat.choose s k₁.val) := Real.sqrt_pos.mpr hc1_pos
      have hs2_pos : 0 < Real.sqrt (Nat.choose s k₂.val) := Real.sqrt_pos.mpr hc2_pos
      have hlhs_nn : 0 ≤ (Nat.choose s k₂.val : ℝ) *
          ((k₂.val : ℝ) * ((Real.sqrt (Nat.choose s k₁.val))⁻¹ * (Real.sqrt (Nat.choose s k₂.val))⁻¹)) := by
        positivity
      rw [← Real.sqrt_sq hlhs_nn]
      congr 1
      have hsq : ((Nat.choose s k₂.val : ℝ) *
          ((k₂.val : ℝ) * ((Real.sqrt (Nat.choose s k₁.val))⁻¹ * (Real.sqrt (Nat.choose s k₂.val))⁻¹))) ^ 2 =
          ((Nat.choose s k₂.val : ℝ) * (k₂.val : ℝ)) * ((Nat.choose s k₂.val : ℝ) * (k₂.val : ℝ)) /
            ((Nat.choose s k₁.val : ℝ) * (Nat.choose s k₂.val : ℝ)) := by
        rw [mul_pow, mul_pow, mul_pow, inv_pow, inv_pow,
            Real.sq_sqrt hc1_pos.le, Real.sq_sqrt hc2_pos.le]
        ring
      have habR : (Nat.choose s k₂.val : ℝ) * (k₂.val : ℝ) =
          (Nat.choose s k₁.val : ℝ) * ((s - k₁.val : ℕ) : ℝ) := by
        exact_mod_cast habsorb
      have hk2R : (k₂.val : ℝ) = ((k₁.val + 1 : ℕ) : ℝ) := by exact_mod_cast hstep.symm
      rw [hsq, Nat.cast_mul, ← hk2R]
      calc ((Nat.choose s k₂.val : ℝ) * (k₂.val : ℝ)) * ((Nat.choose s k₂.val : ℝ) * (k₂.val : ℝ)) /
            ((Nat.choose s k₁.val : ℝ) * (Nat.choose s k₂.val : ℝ))
          = ((Nat.choose s k₁.val : ℝ) * ((s - k₁.val : ℕ) : ℝ)) * ((Nat.choose s k₂.val : ℝ) * (k₂.val : ℝ)) /
            ((Nat.choose s k₁.val : ℝ) * (Nat.choose s k₂.val : ℝ)) := by rw [habR]
        _ = (k₂.val : ℝ) * ((s - k₁.val : ℕ) : ℝ) := by
            field_simp [hc1_pos.ne', hc2_pos.ne']
    have hC := congrArg Complex.ofReal hreal
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using hC
  · rw [ite_eq_right hstep]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : popcount s y = k₂.val
    · have hinner : (∑ i : Fin s, if y.val.testBit i.val = true then star (W_sym s (bitFlip s i y) k₁) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : y.val.testBit i.val = true
        · rw [ite_eq_left hi]
          have hpop := popcount_bitFlip_of_true s i y hi
          have hne : popcount s (bitFlip s i y) ≠ k₁.val := by omega
          simp [W_sym, hne]
        · rw [ite_eq_right hi]
      rw [hinner, zero_mul]
    · have hWy : W_sym s y k₂ = 0 := by simp [W_sym, hy]
      rw [hWy, mul_zero]

lemma W_sym_conj_totalSm (s : ℕ) : (W_sym s)ᴴ * totalSm s * W_sym s = S_symM s := by
  have h := congrArg Matrix.conjTranspose (W_sym_conj_totalSp s)
  simpa [conjTranspose_mul, conjTranspose_conjTranspose, totalSp_conjTranspose,
         S_symP_conjTranspose, Matrix.mul_assoc] using h

lemma W_sym_conj_totalSx (s : ℕ) : (W_sym s)ᴴ * totalSx s * W_sym s = S_symX s := by
  have hSx : totalSx s = ((2 : ℂ)⁻¹) • (totalSp s + totalSm s) := by
    simp only [totalSx, totalSp, totalSm, σPlus_eq, σMinus_eq, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hSx, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      W_sym_conj_totalSp, W_sym_conj_totalSm, S_symX]

lemma W_sym_conj_totalSy (s : ℕ) : (W_sym s)ᴴ * totalSy s * W_sym s = S_symY s := by
  have hSy : totalSy s = (-(Complex.I / 2)) • (totalSp s - totalSm s) := by
    simp only [totalSy, totalSp, totalSm, σPlus_eq, σMinus_eq, ← Finset.sum_sub_distrib,
      Finset.smul_sum]
    ext r c
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.sub_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring_nf; simp [Complex.I_sq]; ring
  rw [hSy, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      W_sym_conj_totalSp, W_sym_conj_totalSm, S_symY]

/-! ### Site Independence & Exact Single-Site Spin Projection on `W_sym s` -/

private lemma swapOp_conj_σZ (s : ℕ) (i j : Fin s) :
    swapOp s i j * σZ s i * swapOp s i j = σZ s j := by
  ext r c
  rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
  simp only [swapOp, σZ, Matrix.of_apply]
  rw [Finset.sum_eq_single (bitSwap s i j c)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (bitSwap s i j c)]
    · simp only [↓reduceIte, bitSwap_bitSwap, bitSwap_testBit]
      by_cases hrc : r = c <;> simp [hrc]
    · intro y _ hy; simp only [hy, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro x _ hx; simp only [hx, ↓reduceIte, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma swapOp_conj_σPlus (s : ℕ) (i j : Fin s) :
    swapOp s i j * σPlus s i * swapOp s i j = σPlus s j := by
  simpa using swapOp_mul_σPlus_mul_swapOp s i j i

private lemma swapOp_conj_σMinus (s : ℕ) (i j : Fin s) :
    swapOp s i j * σMinus s i * swapOp s i j = σMinus s j := by
  have h := congrArg Matrix.conjTranspose (swapOp_conj_σPlus s i j)
  simpa [conjTranspose_mul, (swapOp_isHermitian s i j).eq, σPlus_conjTranspose,
         Matrix.mul_assoc] using h

private lemma swapOp_conj_σX (s : ℕ) (i j : Fin s) :
    swapOp s i j * σX s i * swapOp s i j = σX s j := by
  have hX : ∀ k : Fin s, σX s k = σPlus s k + σMinus s k := fun k => by
    rw [σPlus_eq, σMinus_eq]
    ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hX i, hX j, Matrix.mul_add, Matrix.add_mul, swapOp_conj_σPlus, swapOp_conj_σMinus]

private lemma swapOp_conj_σY (s : ℕ) (i j : Fin s) :
    swapOp s i j * σY s i * swapOp s i j = σY s j := by
  have hY : ∀ k : Fin s, σY s k = (-Complex.I) • (σPlus s k - σMinus s k) := fun k => by
    rw [σPlus_eq, σMinus_eq]
    ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf; simp [Complex.I_sq]
  rw [hY i, hY j, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      swapOp_conj_σPlus, swapOp_conj_σMinus]

/-- Every site `i : Fin s` projects onto the symmetric subspace as `(1 / s) • S_sym^X(s)`. -/
theorem W_sym_conj_spinX (s : ℕ) (hs : 1 ≤ s) (i : Fin s) :
    (W_sym s)ᴴ * (((2 : ℂ)⁻¹) • σX s i) * W_sym s = ((s : ℂ)⁻¹) • S_symX s := by
  have hsite : ∀ j : Fin s,
      (W_sym s)ᴴ * σX s j * W_sym s = (W_sym s)ᴴ * σX s i * W_sym s := fun j => by
    calc (W_sym s)ᴴ * σX s j * W_sym s
        = (W_sym s)ᴴ * (swapOp s i j * σX s i * swapOp s i j) * W_sym s := by
            rw [swapOp_conj_σX]
      _ = ((W_sym s)ᴴ * swapOp s i j) * σX s i * (swapOp s i j * W_sym s) := by
            simp only [Matrix.mul_assoc]
      _ = (W_sym s)ᴴ * σX s i * W_sym s := by
            rw [W_sym_conjTranspose_mul_swapOp, swapOp_mul_W_sym]
  have hsum : (s : ℂ) • ((W_sym s)ᴴ * (((2 : ℂ)⁻¹) • σX s i) * W_sym s) = S_symX s := by
    rw [← W_sym_conj_totalSx, totalSx, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_sum, Matrix.smul_mul, Matrix.sum_mul, Finset.smul_sum]
    have hconst : ∑ j : Fin s, ((2 : ℂ)⁻¹) • ((W_sym s)ᴴ * σX s j * W_sym s) =
        (s : ℂ) • (((2 : ℂ)⁻¹) • ((W_sym s)ᴴ * σX s i * W_sym s)) := by
      rw [Finset.sum_congr rfl fun j _ => by rw [hsite j], Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
      ext r c; simp only [Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul]
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using hconst.symm
  have hs_ne : (s : ℂ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  rw [← hsum, smul_smul, inv_mul_cancel₀ hs_ne, one_smul]

/-- Every site `i : Fin s` projects onto the symmetric subspace as `(1 / s) • S_sym^Y(s)`. -/
theorem W_sym_conj_spinY (s : ℕ) (hs : 1 ≤ s) (i : Fin s) :
    (W_sym s)ᴴ * (((2 : ℂ)⁻¹) • σY s i) * W_sym s = ((s : ℂ)⁻¹) • S_symY s := by
  have hsite : ∀ j : Fin s,
      (W_sym s)ᴴ * σY s j * W_sym s = (W_sym s)ᴴ * σY s i * W_sym s := fun j => by
    calc (W_sym s)ᴴ * σY s j * W_sym s
        = (W_sym s)ᴴ * (swapOp s i j * σY s i * swapOp s i j) * W_sym s := by
            rw [swapOp_conj_σY]
      _ = ((W_sym s)ᴴ * swapOp s i j) * σY s i * (swapOp s i j * W_sym s) := by
            simp only [Matrix.mul_assoc]
      _ = (W_sym s)ᴴ * σY s i * W_sym s := by
            rw [W_sym_conjTranspose_mul_swapOp, swapOp_mul_W_sym]
  have hsum : (s : ℂ) • ((W_sym s)ᴴ * (((2 : ℂ)⁻¹) • σY s i) * W_sym s) = S_symY s := by
    rw [← W_sym_conj_totalSy, totalSy, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_sum, Matrix.smul_mul, Matrix.sum_mul, Finset.smul_sum]
    have hconst : ∑ j : Fin s, ((2 : ℂ)⁻¹) • ((W_sym s)ᴴ * σY s j * W_sym s) =
        (s : ℂ) • (((2 : ℂ)⁻¹) • ((W_sym s)ᴴ * σY s i * W_sym s)) := by
      rw [Finset.sum_congr rfl fun j _ => by rw [hsite j], Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
      ext r c; simp only [Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul]
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using hconst.symm
  have hs_ne : (s : ℂ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  rw [← hsum, smul_smul, inv_mul_cancel₀ hs_ne, one_smul]

/-- Every site `i : Fin s` projects onto the symmetric subspace as `(1 / s) • S_sym^Z(s)`. -/
theorem W_sym_conj_spinZ (s : ℕ) (hs : 1 ≤ s) (i : Fin s) :
    (W_sym s)ᴴ * (((2 : ℂ)⁻¹) • σZ s i) * W_sym s = ((s : ℂ)⁻¹) • S_symZ s := by
  have hsite : ∀ j : Fin s,
      (W_sym s)ᴴ * σZ s j * W_sym s = (W_sym s)ᴴ * σZ s i * W_sym s := fun j => by
    calc (W_sym s)ᴴ * σZ s j * W_sym s
        = (W_sym s)ᴴ * (swapOp s i j * σZ s i * swapOp s i j) * W_sym s := by
            rw [swapOp_conj_σZ]
      _ = ((W_sym s)ᴴ * swapOp s i j) * σZ s i * (swapOp s i j * W_sym s) := by
            simp only [Matrix.mul_assoc]
      _ = (W_sym s)ᴴ * σZ s i * W_sym s := by
            rw [W_sym_conjTranspose_mul_swapOp, swapOp_mul_W_sym]
  have hsum : (s : ℂ) • ((W_sym s)ᴴ * (((2 : ℂ)⁻¹) • σZ s i) * W_sym s) = S_symZ s := by
    rw [← W_sym_conj_totalSz, totalSz, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_sum, Matrix.smul_mul, Matrix.sum_mul, Finset.smul_sum]
    have hconst : ∑ j : Fin s, ((2 : ℂ)⁻¹) • ((W_sym s)ᴴ * σZ s j * W_sym s) =
        (s : ℂ) • (((2 : ℂ)⁻¹) • ((W_sym s)ᴴ * σZ s i * W_sym s)) := by
      rw [Finset.sum_congr rfl fun j _ => by rw [hsite j], Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
      ext r c; simp only [Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul]
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using hconst.symm
  have hs_ne : (s : ℂ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  rw [← hsum, smul_smul, inv_mul_cancel₀ hs_ne, one_smul]

/-! ### `su(2)` Algebra & Casimir Identity for `S_sym` on `Fin (s + 1)` -/

lemma S_symP_mul_S_symM_apply (s : ℕ) (k₁ k₂ : Fin (s + 1)) :
    (S_symP s * S_symM s) k₁ k₂ =
      if k₁ = k₂ then (((k₁.val + 1) * (s - k₁.val) : ℕ) : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [S_symP, S_symM_apply, Matrix.of_apply]
  by_cases hlt : k₁.val + 1 < s + 1
  · rw [Finset.sum_eq_single ⟨k₁.val + 1, hlt⟩]
    · by_cases hk : k₁ = k₂
      · subst hk
        simp only [↓reduceIte, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
          Complex.ofReal_natCast]
      · have hne : k₂.val + 1 ≠ k₁.val + 1 := fun h => hk (Fin.ext (by omega))
        simp only [hk, hne, ↓reduceIte, mul_zero]
    · intro m _ hm
      have hne : k₁.val + 1 ≠ m.val := fun h => hm (Fin.ext h.symm)
      simp only [hne, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hks : k₁.val = s := by have := k₁.isLt; omega
    have hsum0 : ∑ m : Fin (s + 1),
        (if k₁.val + 1 = m.val then ((Real.sqrt (((k₁.val + 1) * (s - k₁.val) : ℕ) : ℝ) : ℝ) : ℂ) else 0) *
        (if k₂.val + 1 = m.val then ((Real.sqrt (((k₂.val + 1) * (s - k₂.val) : ℕ) : ℝ) : ℝ) : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      have hne : k₁.val + 1 ≠ m.val := by have := m.isLt; omega
      simp only [hne, ↓reduceIte, zero_mul]
    rw [hsum0]
    by_cases hk : k₁ = k₂
    · subst hk; simp [hks]
    · simp only [hk, ↓reduceIte]

lemma S_symM_mul_S_symP_apply (s : ℕ) (k₁ k₂ : Fin (s + 1)) :
    (S_symM s * S_symP s) k₁ k₂ =
      if k₁ = k₂ then ((k₁.val * (s + 1 - k₁.val) : ℕ) : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [S_symP, S_symM_apply, Matrix.of_apply]
  by_cases hpos : 0 < k₁.val
  · rw [Finset.sum_eq_single ⟨k₁.val - 1, by omega⟩]
    · have h1 : k₁.val - 1 + 1 = k₁.val := by omega
      have hsub : s - (k₁.val - 1) = s + 1 - k₁.val := by omega
      by_cases hk : k₁ = k₂
      · subst hk
        simp only [h1, hsub, ↓reduceIte, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
          Complex.ofReal_natCast]
      · have hne : k₁.val - 1 + 1 ≠ k₂.val := fun h => hk (Fin.ext (by omega))
        simp only [hk, hne, ↓reduceIte, mul_zero]
    · intro m _ hm
      have hne : m.val + 1 ≠ k₁.val := fun h => hm (Fin.ext (by dsimp; omega))
      simp only [hne, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hk0 : k₁.val = 0 := by omega
    have hsum0 : ∑ m : Fin (s + 1),
        (if m.val + 1 = k₁.val then ((Real.sqrt (((m.val + 1) * (s - m.val) : ℕ) : ℝ) : ℝ) : ℂ) else 0) *
        (if m.val + 1 = k₂.val then ((Real.sqrt (((m.val + 1) * (s - m.val) : ℕ) : ℝ) : ℝ) : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      have hne : m.val + 1 ≠ k₁.val := by omega
      simp only [hne, ↓reduceIte, zero_mul]
    rw [hsum0]
    by_cases hk : k₁ = k₂
    · subst hk; simp [hk0]
    · simp only [hk, ↓reduceIte]

lemma comm_S_symP_S_symM (s : ℕ) :
    S_symP s * S_symM s - S_symM s * S_symP s = (2 : ℂ) • S_symZ s := by
  ext k₁ k₂
  simp only [Matrix.sub_apply, Matrix.smul_apply, S_symP_mul_S_symM_apply, S_symM_mul_S_symP_apply,
    S_symZ, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [↓reduceIte]
    have hle : k₁.val ≤ s := Nat.lt_succ_iff.mp k₁.isLt
    have hle1 : k₁.val ≤ s + 1 := by omega
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hle, Nat.cast_sub hle1]
    ring
  · simp [hk]

lemma S_sym_casimir (s : ℕ) :
    S_symX s * S_symX s + S_symY s * S_symY s + S_symZ s * S_symZ s =
      ((s : ℂ) / 2 * ((s : ℂ) / 2 + 1)) • (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ) := by
  have hXY : S_symX s * S_symX s + S_symY s * S_symY s =
      ((2 : ℂ)⁻¹) • (S_symP s * S_symM s + S_symM s * S_symP s) := by
    unfold S_symX S_symY
    simp only [Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul, mul_sub, sub_mul]
    ext r c
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf; simp [Complex.I_sq]; ring
  rw [hXY]
  ext k₁ k₂
  simp only [Matrix.add_apply, Matrix.smul_apply, S_symP_mul_S_symM_apply, S_symM_mul_S_symP_apply,
    S_symZ, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [↓reduceIte]
    have hle : k₁.val ≤ s := Nat.lt_succ_iff.mp k₁.isLt
    have hle1 : k₁.val ≤ s + 1 := by omega
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hle, Nat.cast_sub hle1]
    ring
  · simp [hk]

/-! ## Section 2: One Logical Qubit per Pair of Paths (`s` qubits + `(s - 1)` qubits, `s ≥ 2`) -/

/-- Joint symmetric-subspace index type for one tile: outer path (`s + 1` states, spin `s/2`)
    paired with inner path (`s` states, spin `(s - 1)/2`). -/
abbrev TileSym (s : ℕ) := Fin (s + 1) × Fin s

/-- Canonical index cast `Fin ((s - 1) + 1) ≃ Fin s` for `s ≥ 2`. -/
def innerEquiv (s : ℕ) (hs : 2 ≤ s) : Fin (s - 1 + 1) ≃ Fin s :=
  finCongr (by omega)

/-- Spin-`(s - 1)/2` operators reindexed onto `Fin s` for `s ≥ 2`. -/
def S_sym_innerP (s : ℕ) (hs : 2 ≤ s) : Matrix (Fin s) (Fin s) ℂ :=
  Matrix.reindex (innerEquiv s hs) (innerEquiv s hs) (S_symP (s - 1))

def S_sym_innerM (s : ℕ) (hs : 2 ≤ s) : Matrix (Fin s) (Fin s) ℂ :=
  Matrix.reindex (innerEquiv s hs) (innerEquiv s hs) (S_symM (s - 1))

def S_sym_innerZ (s : ℕ) (hs : 2 ≤ s) : Matrix (Fin s) (Fin s) ℂ :=
  Matrix.reindex (innerEquiv s hs) (innerEquiv s hs) (S_symZ (s - 1))

def S_sym_innerX (s : ℕ) (hs : 2 ≤ s) : Matrix (Fin s) (Fin s) ℂ :=
  Matrix.reindex (innerEquiv s hs) (innerEquiv s hs) (S_symX (s - 1))

def S_sym_innerY (s : ℕ) (hs : 2 ≤ s) : Matrix (Fin s) (Fin s) ℂ :=
  Matrix.reindex (innerEquiv s hs) (innerEquiv s hs) (S_symY (s - 1))

lemma S_sym_innerP_apply (s : ℕ) (hs : 2 ≤ s) (l₁ l₂ : Fin s) :
    S_sym_innerP s hs l₁ l₂ =
      if l₁.val + 1 = l₂.val then ((Real.sqrt (((l₁.val + 1) * (s - 1 - l₁.val) : ℕ) : ℝ) : ℝ) : ℂ)
      else 0 := by
  simp [S_sym_innerP, S_symP, innerEquiv]

lemma S_sym_innerM_apply (s : ℕ) (hs : 2 ≤ s) (l₁ l₂ : Fin s) :
    S_sym_innerM s hs l₁ l₂ =
      if l₂.val + 1 = l₁.val then ((Real.sqrt (((l₂.val + 1) * (s - 1 - l₂.val) : ℕ) : ℝ) : ℝ) : ℂ)
      else 0 := by
  simp [S_sym_innerM, S_symM_apply, innerEquiv]

lemma S_sym_innerZ_apply (s : ℕ) (hs : 2 ≤ s) (l₁ l₂ : Fin s) :
    S_sym_innerZ s hs l₁ l₂ =
      if l₁ = l₂ then ((s - 1 : ℕ) : ℂ) / 2 - (l₁.val : ℂ) else 0 := by
  simp only [S_sym_innerZ, S_symZ, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.diagonal_apply, innerEquiv, finCongr_symm, Fin.ext_iff,
    finCongr_apply, Fin.val_cast]

lemma S_sym_innerP_conjTranspose (s : ℕ) (hs : 2 ≤ s) :
    (S_sym_innerP s hs)ᴴ = S_sym_innerM s hs := by
  ext l₁ l₂
  simp only [conjTranspose_apply, S_sym_innerP_apply, S_sym_innerM_apply]
  split_ifs <;> simp [RCLike.star_def, Complex.conj_ofReal]

lemma S_sym_innerZ_isHermitian (s : ℕ) (hs : 2 ≤ s) : (S_sym_innerZ s hs).IsHermitian := by
  ext l₁ l₂
  simp only [conjTranspose_apply, S_sym_innerZ_apply]
  by_cases h : l₂ = l₁
  · subst h; simp
  · simp [h, Ne.symm h]

lemma S_sym_innerX_eq (s : ℕ) (hs : 2 ≤ s) :
    S_sym_innerX s hs = ((2 : ℂ)⁻¹) • (S_sym_innerP s hs + S_sym_innerM s hs) := by
  ext l₁ l₂; simp [S_sym_innerX, S_sym_innerP, S_sym_innerM, S_symX]; ring

lemma S_sym_innerY_eq (s : ℕ) (hs : 2 ≤ s) :
    S_sym_innerY s hs = (-(Complex.I / 2)) • (S_sym_innerP s hs - S_sym_innerM s hs) := by
  ext l₁ l₂; simp [S_sym_innerY, S_sym_innerP, S_sym_innerM, S_symY]

lemma S_sym_innerX_isHermitian (s : ℕ) (hs : 2 ≤ s) : (S_sym_innerX s hs).IsHermitian := by
  rw [S_sym_innerX_eq, IsHermitian, conjTranspose_smul, conjTranspose_add,
      S_sym_innerP_conjTranspose]
  have hM : (S_sym_innerM s hs)ᴴ = S_sym_innerP s hs := by
    rw [← S_sym_innerP_conjTranspose, conjTranspose_conjTranspose]
  rw [hM, add_comm (S_sym_innerM s hs) (S_sym_innerP s hs)]
  have : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
  rw [this]

lemma S_sym_innerY_isHermitian (s : ℕ) (hs : 2 ≤ s) : (S_sym_innerY s hs).IsHermitian := by
  rw [S_sym_innerY_eq, IsHermitian, conjTranspose_smul, conjTranspose_sub,
      S_sym_innerP_conjTranspose]
  have hM : (S_sym_innerM s hs)ᴴ = S_sym_innerP s hs := by
    rw [← S_sym_innerP_conjTranspose, conjTranspose_conjTranspose]
  rw [hM]
  ext r c
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, RCLike.star_def, map_neg, map_div₀,
    Complex.conj_I, map_ofNat]
  ring

private lemma reindex_mul_self {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e : ι₁ ≃ ι₂) (M N : Matrix ι₁ ι₁ ℂ) :
    Matrix.reindex e e M * Matrix.reindex e e N = Matrix.reindex e e (M * N) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun k => M (e.symm i) k * N k (e.symm j))

lemma comm_S_sym_innerP_M (s : ℕ) (hs : 2 ≤ s) :
    S_sym_innerP s hs * S_sym_innerM s hs - S_sym_innerM s hs * S_sym_innerP s hs =
      (2 : ℂ) • S_sym_innerZ s hs := by
  unfold S_sym_innerP S_sym_innerM S_sym_innerZ
  rw [reindex_mul_self, reindex_mul_self]
  ext l₁ l₂
  have h := congrFun (congrFun (comm_S_symP_S_symM (s - 1)) ((innerEquiv s hs).symm l₁))
    ((innerEquiv s hs).symm l₂)
  simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using h

lemma S_sym_inner_casimir (s : ℕ) (hs : 2 ≤ s) :
    S_sym_innerX s hs * S_sym_innerX s hs +
    S_sym_innerY s hs * S_sym_innerY s hs +
    S_sym_innerZ s hs * S_sym_innerZ s hs =
      (((s - 1 : ℕ) : ℂ) / 2 * (((s - 1 : ℕ) : ℂ) / 2 + 1)) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
  unfold S_sym_innerX S_sym_innerY S_sym_innerZ
  rw [reindex_mul_self, reindex_mul_self, reindex_mul_self]
  ext l₁ l₂
  have h := congrFun (congrFun (S_sym_casimir (s - 1)) ((innerEquiv s hs).symm l₁))
    ((innerEquiv s hs).symm l₂)
  simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
         (innerEquiv s hs).symm.injective.eq_iff] using h

/-! ### Coupled Spin-`s/2` × Spin-`(s - 1)/2` Operators on `TileSym s` -/

def A_P (s : ℕ) : Matrix (TileSym s) (TileSym s) ℂ := S_symP s ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ)
def A_M (s : ℕ) : Matrix (TileSym s) (TileSym s) ℂ := S_symM s ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ)
def A_Z (s : ℕ) : Matrix (TileSym s) (TileSym s) ℂ := S_symZ s ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ)
def A_X (s : ℕ) : Matrix (TileSym s) (TileSym s) ℂ := S_symX s ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ)
def A_Y (s : ℕ) : Matrix (TileSym s) (TileSym s) ℂ := S_symY s ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ)

def B_P (s : ℕ) (hs : 2 ≤ s) : Matrix (TileSym s) (TileSym s) ℂ :=
  (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ) ⊗ₖ S_sym_innerP s hs
def B_M (s : ℕ) (hs : 2 ≤ s) : Matrix (TileSym s) (TileSym s) ℂ :=
  (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ) ⊗ₖ S_sym_innerM s hs
def B_Z (s : ℕ) (hs : 2 ≤ s) : Matrix (TileSym s) (TileSym s) ℂ :=
  (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ) ⊗ₖ S_sym_innerZ s hs
def B_X (s : ℕ) (hs : 2 ≤ s) : Matrix (TileSym s) (TileSym s) ℂ :=
  (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ) ⊗ₖ S_sym_innerX s hs
def B_Y (s : ℕ) (hs : 2 ≤ s) : Matrix (TileSym s) (TileSym s) ℂ :=
  (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ) ⊗ₖ S_sym_innerY s hs

def S_P (s : ℕ) (hs : 2 ≤ s) : Matrix (TileSym s) (TileSym s) ℂ := A_P s + B_P s hs
def S_M (s : ℕ) (hs : 2 ≤ s) : Matrix (TileSym s) (TileSym s) ℂ := A_M s + B_M s hs
def S_Z (s : ℕ) (hs : 2 ≤ s) : Matrix (TileSym s) (TileSym s) ℂ := A_Z s + B_Z s hs
def S_X (s : ℕ) (hs : 2 ≤ s) : Matrix (TileSym s) (TileSym s) ℂ := A_X s + B_X s hs
def S_Y (s : ℕ) (hs : 2 ≤ s) : Matrix (TileSym s) (TileSym s) ℂ := A_Y s + B_Y s hs

/-- Total spin squared `S² = S_x² + S_y² + S_z²` on `TileSym s = Fin (s + 1) × Fin s`. -/
def S_sq (s : ℕ) (hs : 2 ≤ s) : Matrix (TileSym s) (TileSym s) ℂ :=
  S_X s hs * S_X s hs + S_Y s hs * S_Y s hs + S_Z s hs * S_Z s hs

/-- Projected first-site antiferromagnetic link Hamiltonian on `TileSym s`:
    `H_link = (J / (s * (s - 1))) • (A · B)`. -/
def H_link (s : ℕ) (hs : 2 ≤ s) (J : ℝ) : Matrix (TileSym s) (TileSym s) ℂ :=
  ((J / ((s : ℝ) * ((s : ℝ) - 1)) : ℝ) : ℂ) •
    (A_X s * B_X s hs + A_Y s * B_Y s hs + A_Z s * B_Z s hs)

/-- Shifted link Hamiltonian with ground energy `0` on the spin-`1/2` subspace:
    `H_link_shift = H_link + (J * (s + 2) / (4 * s)) • 1`. -/
def H_link_shift (s : ℕ) (hs : 2 ≤ s) (J : ℝ) : Matrix (TileSym s) (TileSym s) ℂ :=
  H_link s hs J + ((J * ((s : ℝ) + 2) / (4 * (s : ℝ)) : ℝ) : ℂ) • (1 : Matrix (TileSym s) (TileSym s) ℂ)

private lemma kron_one_comm {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m m ℂ) (N : Matrix n n ℂ) :
    (M ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ N) =
      ((1 : Matrix m m ℂ) ⊗ₖ N) * (M ⊗ₖ (1 : Matrix n n ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

lemma A_X_isHermitian (s : ℕ) : (A_X s).IsHermitian := by
  rw [IsHermitian, A_X, kroneckerMap_conjTranspose, (S_symX_isHermitian s).eq, conjTranspose_one]

lemma A_Y_isHermitian (s : ℕ) : (A_Y s).IsHermitian := by
  rw [IsHermitian, A_Y, kroneckerMap_conjTranspose, (S_symY_isHermitian s).eq, conjTranspose_one]

lemma A_Z_isHermitian (s : ℕ) : (A_Z s).IsHermitian := by
  rw [IsHermitian, A_Z, kroneckerMap_conjTranspose, (S_symZ_isHermitian s).eq, conjTranspose_one]

lemma B_X_isHermitian (s : ℕ) (hs : 2 ≤ s) : (B_X s hs).IsHermitian := by
  rw [IsHermitian, B_X, kroneckerMap_conjTranspose, (S_sym_innerX_isHermitian s hs).eq, conjTranspose_one]

lemma B_Y_isHermitian (s : ℕ) (hs : 2 ≤ s) : (B_Y s hs).IsHermitian := by
  rw [IsHermitian, B_Y, kroneckerMap_conjTranspose, (S_sym_innerY_isHermitian s hs).eq, conjTranspose_one]

lemma B_Z_isHermitian (s : ℕ) (hs : 2 ≤ s) : (B_Z s hs).IsHermitian := by
  rw [IsHermitian, B_Z, kroneckerMap_conjTranspose, (S_sym_innerZ_isHermitian s hs).eq, conjTranspose_one]

lemma S_P_conjTranspose (s : ℕ) (hs : 2 ≤ s) : (S_P s hs)ᴴ = S_M s hs := by
  unfold S_P S_M A_P A_M B_P B_M
  rw [conjTranspose_add, kroneckerMap_conjTranspose, kroneckerMap_conjTranspose,
      conjTranspose_one, conjTranspose_one, S_symP_conjTranspose, S_sym_innerP_conjTranspose]

lemma S_M_conjTranspose (s : ℕ) (hs : 2 ≤ s) : (S_M s hs)ᴴ = S_P s hs := by
  rw [← S_P_conjTranspose, conjTranspose_conjTranspose]

lemma S_Z_isHermitian (s : ℕ) (hs : 2 ≤ s) : (S_Z s hs).IsHermitian :=
  (A_Z_isHermitian s).add (B_Z_isHermitian s hs)

lemma S_X_isHermitian (s : ℕ) (hs : 2 ≤ s) : (S_X s hs).IsHermitian :=
  (A_X_isHermitian s).add (B_X_isHermitian s hs)

lemma S_Y_isHermitian (s : ℕ) (hs : 2 ≤ s) : (S_Y s hs).IsHermitian :=
  (A_Y_isHermitian s).add (B_Y_isHermitian s hs)

lemma S_sq_isHermitian (s : ℕ) (hs : 2 ≤ s) : (S_sq s hs).IsHermitian := by
  unfold S_sq
  have h1 : (S_X s hs * S_X s hs).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, (S_X_isHermitian s hs).eq]
  have h2 : (S_Y s hs * S_Y s hs).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, (S_Y_isHermitian s hs).eq]
  have h3 : (S_Z s hs * S_Z s hs).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, (S_Z_isHermitian s hs).eq]
  exact (h1.add h2).add h3

lemma H_link_isHermitian (s : ℕ) (hs : 2 ≤ s) (J : ℝ) : (H_link s hs J).IsHermitian := by
  unfold H_link
  have hAB : ∀ (M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ) (N : Matrix (Fin s) (Fin s) ℂ),
      M.IsHermitian → N.IsHermitian →
      ((M ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ)) * ((1 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ) ⊗ₖ N)).IsHermitian := by
    intro M N hM hN
    rw [IsHermitian, conjTranspose_mul, kroneckerMap_conjTranspose, kroneckerMap_conjTranspose,
        conjTranspose_one, conjTranspose_one, hM.eq, hN.eq, kron_one_comm]
  have hdot : (A_X s * B_X s hs + A_Y s * B_Y s hs + A_Z s * B_Z s hs).IsHermitian :=
    ((hAB _ _ (S_symX_isHermitian s) (S_sym_innerX_isHermitian s hs)).add
     (hAB _ _ (S_symY_isHermitian s) (S_sym_innerY_isHermitian s hs))).add
    (hAB _ _ (S_symZ_isHermitian s) (S_sym_innerZ_isHermitian s hs))
  rw [IsHermitian, conjTranspose_smul, hdot.eq, RCLike.star_def, Complex.conj_ofReal]

lemma H_link_shift_isHermitian (s : ℕ) (hs : 2 ≤ s) (J : ℝ) : (H_link_shift s hs J).IsHermitian := by
  unfold H_link_shift
  refine (H_link_isHermitian s hs J).add ?_
  rw [IsHermitian, conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]

lemma S_Z_apply (s : ℕ) (hs : 2 ≤ s) (p q : TileSym s) :
    S_Z s hs p q =
      if p = q then ((2 * s - 1 : ℕ) : ℂ) / 2 - ((p.1.val + p.2.val : ℕ) : ℂ) else 0 := by
  simp only [S_Z, A_Z, B_Z, Matrix.add_apply, Matrix.kroneckerMap_apply, S_symZ,
    Matrix.diagonal_apply, S_sym_innerZ_apply, Matrix.one_apply]
  rcases p with ⟨k₁, l₁⟩; rcases q with ⟨k₂, l₂⟩
  by_cases hk : k₁ = k₂
  · subst hk
    by_cases hl : l₁ = l₂
    · subst hl
      simp only [↓reduceIte, mul_one, one_mul]
      have h1 : 1 ≤ s := by omega
      have h2 : 1 ≤ 2 * s := by omega
      simp only [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
        Nat.cast_one]
      ring
    · have hne : (k₁, l₁) ≠ (k₁, l₂) := fun h => hl (Prod.mk.inj h).2
      simp only [hl, hne, ↓reduceIte, mul_zero, add_zero]
  · have hne : (k₁, l₁) ≠ (k₂, l₂) := fun h => hk (Prod.mk.inj h).1
    simp only [hk, hne, ↓reduceIte, zero_mul, add_zero]

lemma S_X_eq (s : ℕ) (hs : 2 ≤ s) : S_X s hs = ((2 : ℂ)⁻¹) • (S_P s hs + S_M s hs) := by
  ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
  simp only [S_X, A_X, B_X, S_P, A_P, B_P, S_M, A_M, B_M, S_symX, S_sym_innerX_eq,
    Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
  ring

lemma S_Y_eq (s : ℕ) (hs : 2 ≤ s) : S_Y s hs = (-(Complex.I / 2)) • (S_P s hs - S_M s hs) := by
  ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
  simp only [S_Y, A_Y, B_Y, S_P, A_P, B_P, S_M, A_M, B_M, S_symY, S_sym_innerY_eq,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
  ring

lemma comm_S_P_S_M (s : ℕ) (hs : 2 ≤ s) :
    S_P s hs * S_M s hs - S_M s hs * S_P s hs = (2 : ℂ) • S_Z s hs := by
  have h1 : A_P s * B_M s hs = B_M s hs * A_P s := kron_one_comm _ _
  have h2 : B_P s hs * A_M s = A_M s * B_P s hs := (kron_one_comm _ _).symm
  have hA : A_P s * A_M s - A_M s * A_P s = (2 : ℂ) • A_Z s := by
    unfold A_P A_M A_Z
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
    have h := congrFun (congrFun (comm_S_symP_S_symM s) k₁) k₂
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul] at h ⊢
    linear_combination h * (1 : Matrix (Fin s) (Fin s) ℂ) l₁ l₂
  have hB : B_P s hs * B_M s hs - B_M s hs * B_P s hs = (2 : ℂ) • B_Z s hs := by
    unfold B_P B_M B_Z
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
    have h := congrFun (congrFun (comm_S_sym_innerP_M s hs) l₁) l₂
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul] at h ⊢
    linear_combination (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ) k₁ k₂ * h
  unfold S_P S_M S_Z
  rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, h1, h2]
  have hstep : A_P s * A_M s + B_M s hs * A_P s + (A_M s * B_P s hs + B_P s hs * B_M s hs) -
      (A_M s * A_P s + A_M s * B_P s hs + (B_M s hs * A_P s + B_M s hs * B_P s hs)) =
      (A_P s * A_M s - A_M s * A_P s) + (B_P s hs * B_M s hs - B_M s hs * B_P s hs) := by
    ext r c; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
  rw [hstep, hA, hB, ← smul_add]

lemma S_sq_eq_SM_SP (s : ℕ) (hs : 2 ≤ s) :
    S_sq s hs = S_M s hs * S_P s hs + S_Z s hs * S_Z s hs + S_Z s hs := by
  have hXY : S_X s hs * S_X s hs + S_Y s hs * S_Y s hs =
      ((2 : ℂ)⁻¹) • (S_P s hs * S_M s hs + S_M s hs * S_P s hs) := by
    rw [S_X_eq, S_Y_eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul, mul_sub, sub_mul]
    ext r c
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf; simp [Complex.I_sq]; ring
  have hPM : S_P s hs * S_M s hs = S_M s hs * S_P s hs + (2 : ℂ) • S_Z s hs :=
    eq_add_of_sub_eq' (comm_S_P_S_M s hs)
  unfold S_sq
  rw [hXY, hPM]
  ext r c
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma S_sq_eq_SP_SM (s : ℕ) (hs : 2 ≤ s) :
    S_sq s hs = S_P s hs * S_M s hs + S_Z s hs * S_Z s hs - S_Z s hs := by
  have hcomm := comm_S_P_S_M s hs
  rw [S_sq_eq_SM_SP]
  ext r c
  have h := congrFun (congrFun hcomm r) c
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
  linear_combination -h

/-- Exact relation between `H_link_shift` and `S² - 3/4`:
    `H_link_shift = (J / (2 s (s - 1))) • (S² - (3/4) I)`. -/
theorem H_link_shift_eq_S_sq (s : ℕ) (hs : 2 ≤ s) (J : ℝ) :
    H_link_shift s hs J =
      ((J / (2 * (s : ℝ) * ((s : ℝ) - 1)) : ℝ) : ℂ) •
        (S_sq s hs - ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (TileSym s) (TileSym s) ℂ)) := by
  have hA2 : A_X s * A_X s + A_Y s * A_Y s + A_Z s * A_Z s =
      ((s : ℂ) / 2 * ((s : ℂ) / 2 + 1)) • (1 : Matrix (TileSym s) (TileSym s) ℂ) := by
    unfold A_X A_Y A_Z
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
    have h := congrFun (congrFun (S_sym_casimir s) k₁) k₂
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      smul_eq_mul] at h ⊢
    by_cases hk : k₁ = k₂ <;> by_cases hl : l₁ = l₂ <;> simp_all
  have hB2 : B_X s hs * B_X s hs + B_Y s hs * B_Y s hs + B_Z s hs * B_Z s hs =
      (((s - 1 : ℕ) : ℂ) / 2 * (((s - 1 : ℕ) : ℂ) / 2 + 1)) • (1 : Matrix (TileSym s) (TileSym s) ℂ) := by
    unfold B_X B_Y B_Z
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
    have h := congrFun (congrFun (S_sym_inner_casimir s hs) l₁) l₂
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      smul_eq_mul] at h ⊢
    by_cases hk : k₁ = k₂ <;> by_cases hl : l₁ = l₂ <;> simp_all
  have hSsq : S_sq s hs =
      ((s : ℂ) / 2 * ((s : ℂ) / 2 + 1) + ((s - 1 : ℕ) : ℂ) / 2 * (((s - 1 : ℕ) : ℂ) / 2 + 1)) •
        (1 : Matrix (TileSym s) (TileSym s) ℂ) +
      (2 : ℂ) • (A_X s * B_X s hs + A_Y s * B_Y s hs + A_Z s * B_Z s hs) := by
    unfold S_sq S_X S_Y S_Z
    have hcX : B_X s hs * A_X s = A_X s * B_X s hs := (kron_one_comm _ _).symm
    have hcY : B_Y s hs * A_Y s = A_Y s * B_Y s hs := (kron_one_comm _ _).symm
    have hcZ : B_Z s hs * A_Z s = A_Z s * B_Z s hs := (kron_one_comm _ _).symm
    have hexp :
        (A_X s + B_X s hs) * (A_X s + B_X s hs) +
        (A_Y s + B_Y s hs) * (A_Y s + B_Y s hs) +
        (A_Z s + B_Z s hs) * (A_Z s + B_Z s hs) =
        (A_X s * A_X s + A_Y s * A_Y s + A_Z s * A_Z s) +
        (B_X s hs * B_X s hs + B_Y s hs * B_Y s hs + B_Z s hs * B_Z s hs) +
        (2 : ℂ) • (A_X s * B_X s hs + A_Y s * B_Y s hs + A_Z s * B_Z s hs) := by
      simp only [add_mul, mul_add, hcX, hcY, hcZ]
      ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hexp, hA2, hB2, ← add_smul]
  rw [hSsq]
  unfold H_link_shift H_link
  have hs_ne : (s : ℂ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hs1_ne : ((s : ℂ) - 1) ≠ 0 := by
    have : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
    intro h
    have hR : (s : ℝ) - 1 = 0 := by exact_mod_cast h
    linarith
  have h1le : 1 ≤ s := by omega
  ext r c
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one, Nat.cast_sub h1le,
    Nat.cast_one]
  field_simp [hs_ne, hs1_ne]
  ring

/-! ### Explicit 2-Dimensional Clebsch–Gordan Isometry `W_log` -/

/-- Normalization factor `√(s (s + 1) / 2)` for the spin-`1/2` Clebsch–Gordan states. -/
def cgNorm (s : ℕ) : ℝ := Real.sqrt (((s : ℝ) * ((s : ℝ) + 1)) / 2)

lemma cgNorm_sq (s : ℕ) : (cgNorm s) ^ 2 = ((s : ℝ) * ((s : ℝ) + 1)) / 2 :=
  Real.sq_sqrt (by positivity)

lemma cgNorm_pos {s : ℕ} (hs : 1 ≤ s) : 0 < cgNorm s := by
  unfold cgNorm
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  exact Real.sqrt_pos.mpr (by positivity)

private lemma sum_fin_succ_R : ∀ n : ℕ,
    ∑ k : Fin n, ((k.val + 1 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2
  | 0 => by simp
  | n + 1 => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [sum_fin_succ_R n]
      push_cast; ring

private lemma sum_fin_sub_R (n : ℕ) :
    ∑ k : Fin n, ((n - k.val : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  have hbij : ∑ k : Fin n, ((n - k.val : ℕ) : ℝ) = ∑ k : Fin n, ((k.val + 1 : ℕ) : ℝ) := by
    refine Fintype.sum_equiv (Fin.revPerm) _ _ fun k => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    congr 1; omega
  rw [hbij, sum_fin_succ_R]

private lemma sum_fin_succ_sq_R : ∀ n : ℕ,
    ∑ k : Fin n, ((k.val + 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6
  | 0 => by simp
  | n + 1 => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [sum_fin_succ_sq_R n]
      push_cast; ring

/-- Logical `|0_L⟩` (`m = +1/2`) state in `TileSym s = Fin (s + 1) × Fin s`:
    supported on `k + l = s - 1` with amplitude `(-1)^k √(s - k) / √(s(s+1)/2)`. -/
def ket0L (s : ℕ) (_hs : 2 ≤ s) (p : TileSym s) : ℂ :=
  if p.1.val + p.2.val = s - 1 then
    ((-1 : ℂ) ^ p.1.val) * ((Real.sqrt ((s - p.1.val : ℕ) : ℝ) / cgNorm s : ℝ) : ℂ)
  else 0

/-- Logical `|1_L⟩` (`m = -1/2`) state in `TileSym s = Fin (s + 1) × Fin s`:
    supported on `k + l = s` with amplitude `(-1)^(k - 1) √k / √(s(s+1)/2)`. -/
def ket1L (s : ℕ) (_hs : 2 ≤ s) (p : TileSym s) : ℂ :=
  if p.1.val + p.2.val = s then
    ((-1 : ℂ) ^ (p.1.val - 1)) * ((Real.sqrt (p.1.val : ℝ) / cgNorm s : ℝ) : ℂ)
  else 0

/-- Explicit 2-dimensional Clebsch–Gordan isometry `W_log : Matrix (TileSym s) (Fin 2) ℂ`. -/
def W_log (s : ℕ) (hs : 2 ≤ s) : Matrix (TileSym s) (Fin 2) ℂ :=
  Matrix.of fun p j => if j = 0 then ket0L s hs p else ket1L s hs p

lemma ket0L_normSq (s : ℕ) (hs : 2 ≤ s) : vNormSq (ket0L s hs) = 1 := by
  unfold vNormSq ket0L
  rw [Fintype.sum_prod_type]
  have hinner : ∀ k : Fin (s + 1),
      (∑ l : Fin s, Complex.normSq
        (if k.val + l.val = s - 1 then
          ((-1 : ℂ) ^ k.val) * ((Real.sqrt ((s - k.val : ℕ) : ℝ) / cgNorm s : ℝ) : ℂ) else 0)) =
      if h : k.val < s then ((s - k.val : ℕ) : ℝ) / ((s : ℝ) * ((s : ℝ) + 1) / 2) else 0 := fun k => by
    by_cases hk : k.val < s
    · rw [dite_eq_left hk]
      rw [Finset.sum_eq_single ⟨s - 1 - k.val, by omega⟩]
      · have hsum : k.val + (s - 1 - k.val) = s - 1 := by omega
        simp only [hsum, ↓reduceIte, map_mul, map_pow, Complex.normSq_neg, Complex.normSq_one,
          one_pow, one_mul, Complex.normSq_ofReal, ← sq, div_pow,
          Real.sq_sqrt (Nat.cast_nonneg _), cgNorm_sq]
      · intro l _ hl
        have hne : k.val + l.val ≠ s - 1 := fun h => hl (Fin.ext (by dsimp; omega))
        simp only [hne, ↓reduceIte, Complex.normSq_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [dite_eq_right hk]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hne : k.val + l.val ≠ s - 1 := by omega
      simp only [hne, ↓reduceIte, Complex.normSq_zero]
  simp_rw [hinner]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
  have hlt : ∀ k : Fin s, (if h : k.val < s then ((s - k.val : ℕ) : ℝ) / ((s : ℝ) * ((s : ℝ) + 1) / 2) else 0) =
      ((s - k.val : ℕ) : ℝ) / ((s : ℝ) * ((s : ℝ) + 1) / 2) := fun k => dite_eq_left k.isLt
  simp_rw [hlt, ← Finset.sum_div, sum_fin_sub_R]
  have hpos : (0 : ℝ) < (s : ℝ) * ((s : ℝ) + 1) / 2 := by
    have : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    positivity
  exact div_self hpos.ne'

lemma ket1L_normSq (s : ℕ) (hs : 2 ≤ s) : vNormSq (ket1L s hs) = 1 := by
  unfold vNormSq ket1L
  rw [Fintype.sum_prod_type]
  have hinner : ∀ k : Fin (s + 1),
      (∑ l : Fin s, Complex.normSq
        (if k.val + l.val = s then
          ((-1 : ℂ) ^ (k.val - 1)) * ((Real.sqrt (k.val : ℝ) / cgNorm s : ℝ) : ℂ) else 0)) =
      if 0 < k.val then (k.val : ℝ) / ((s : ℝ) * ((s : ℝ) + 1) / 2) else 0 := fun k => by
    by_cases hk : 0 < k.val
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨s - k.val, by omega⟩]
      · have hsum : k.val + (s - k.val) = s := by omega
        simp only [hsum, ↓reduceIte, map_mul, map_pow, Complex.normSq_neg, Complex.normSq_one,
          one_pow, one_mul, Complex.normSq_ofReal, ← sq, div_pow,
          Real.sq_sqrt (Nat.cast_nonneg _), cgNorm_sq]
      · intro l _ hl
        have hne : k.val + l.val ≠ s := fun h => hl (Fin.ext (by dsimp; omega))
        simp only [hne, ↓reduceIte, Complex.normSq_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hne : k.val + l.val ≠ s := by have := l.isLt; omega
      simp only [hne, ↓reduceIte, Complex.normSq_zero]
  simp_rw [hinner]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, Fin.val_succ,
    Nat.succ_pos, ← Finset.sum_div]
  have hcast : ∑ k : Fin s, ((k.val + 1 : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) + 1) / 2 := sum_fin_succ_R s
  have heq : (∑ k : Fin s, ((k.val : ℝ) + 1)) = ∑ k : Fin s, ((k.val + 1 : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun k _ => by push_cast; rfl
  rw [show (∑ x : Fin s, ((x.val + 1 : ℕ) : ℝ)) = (s : ℝ) * ((s : ℝ) + 1) / 2 from hcast]
  have hpos : (0 : ℝ) < (s : ℝ) * ((s : ℝ) + 1) / 2 := by
    have : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    positivity
  exact div_self hpos.ne'

lemma ket0L_orth_ket1L (s : ℕ) (hs : 2 ≤ s) : star (ket0L s hs) ⬝ᵥ ket1L s hs = 0 := by
  simp only [dotProduct, Pi.star_apply, ket0L, ket1L]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases h1 : p.1.val + p.2.val = s - 1
  · have h2 : s - 1 ≠ s := by omega
    simp only [h1, h2, ↓reduceIte, mul_zero]
  · simp only [h1, ↓reduceIte, star_zero, zero_mul]

theorem W_log_isometry (s : ℕ) (hs : 2 ≤ s) : (W_log s hs)ᴴ * W_log s hs = 1 := by
  have hdot0 : star (ket0L s hs) ⬝ᵥ ket0L s hs = 1 := by
    have hre : (star (ket0L s hs) ⬝ᵥ ket0L s hs).re = 1 := by
      rw [vNormSq_eq_dot_re, ket0L_normSq]
    have him : (star (ket0L s hs) ⬝ᵥ ket0L s hs).im = 0 := by
      simp only [dotProduct, Pi.star_apply, Complex.im_sum, RCLike.star_def,
        Complex.mul_im, Complex.conj_re, Complex.conj_im]
      exact Finset.sum_eq_zero fun _ _ => by ring
    exact Complex.ext hre him
  have hdot1 : star (ket1L s hs) ⬝ᵥ ket1L s hs = 1 := by
    have hre : (star (ket1L s hs) ⬝ᵥ ket1L s hs).re = 1 := by
      rw [vNormSq_eq_dot_re, ket1L_normSq]
    have him : (star (ket1L s hs) ⬝ᵥ ket1L s hs).im = 0 := by
      simp only [dotProduct, Pi.star_apply, Complex.im_sum, RCLike.star_def,
        Complex.mul_im, Complex.conj_re, Complex.conj_im]
      exact Finset.sum_eq_zero fun _ _ => by ring
    exact Complex.ext hre him
  have hdot10 : star (ket1L s hs) ⬝ᵥ ket0L s hs = 0 := by
    have hconj : star (star (ket0L s hs) ⬝ᵥ ket1L s hs) = star (ket1L s hs) ⬝ᵥ ket0L s hs := by
      simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [← hconj, ket0L_orth_ket1L, star_zero]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp [W_log, conjTranspose_apply, Matrix.of_apply, dotProduct, Pi.star_apply] at hdot0 hdot1 hdot10 ⊢
  · exact hdot0
  · exact ket0L_orth_ket1L s hs
  · exact hdot10
  · exact hdot1

/-! ### Exact Action of `S_P`, `S_M`, `S_Z`, `S_sq`, `H_link` on `ket0L`, `ket1L` -/

lemma S_P_mulVec_apply (s : ℕ) (hs : 2 ≤ s) (v : TileSym s → ℂ) (k : Fin (s + 1)) (l : Fin s) :
    (S_P s hs *ᵥ v) (k, l) =
      (if h : k.val + 1 < s + 1 then
        ((Real.sqrt (((k.val + 1) * (s - k.val) : ℕ) : ℝ) : ℝ) : ℂ) * v (⟨k.val + 1, h⟩, l)
       else 0) +
      (if h : l.val + 1 < s then
        ((Real.sqrt (((l.val + 1) * (s - 1 - l.val) : ℕ) : ℝ) : ℝ) : ℂ) * v (k, ⟨l.val + 1, h⟩)
       else 0) := by
  simp only [mulVec, dotProduct, S_P, A_P, B_P, Matrix.add_apply, Matrix.kroneckerMap_apply,
    S_symP, S_sym_innerP_apply, Matrix.of_apply, Matrix.one_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    by_cases hk : k.val + 1 < s + 1
    · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k.val + 1, hk⟩]
      · rw [Finset.sum_eq_single l]
        · simp
        · intro l' _ hl'; simp [hl'.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun l' _ => ?_
        have hne : k.val + 1 ≠ k'.val := fun h => hk' (Fin.ext h.symm)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [dite_eq_right hk]
      refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun l' _ => ?_
      have hne : k.val + 1 ≠ k'.val := by have := k'.isLt; omega
      simp [hne]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
    · by_cases hl : l.val + 1 < s
      · rw [dite_eq_left hl, Finset.sum_eq_single ⟨l.val + 1, hl⟩]
        · simp
        · intro l' _ hl'
          have hne : l.val + 1 ≠ l'.val := fun h => hl' (Fin.ext h.symm)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [dite_eq_right hl]
        refine Finset.sum_eq_zero fun l' _ => ?_
        have hne : l.val + 1 ≠ l'.val := by have := l'.isLt; omega
        simp [hne]
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun l' _ => ?_
      simp [hk'.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim

lemma S_M_mulVec_apply (s : ℕ) (hs : 2 ≤ s) (v : TileSym s → ℂ) (k : Fin (s + 1)) (l : Fin s) :
    (S_M s hs *ᵥ v) (k, l) =
      (if h : 0 < k.val then
        ((Real.sqrt ((k.val * (s + 1 - k.val) : ℕ) : ℝ) : ℝ) : ℂ) * v (⟨k.val - 1, by omega⟩, l)
       else 0) +
      (if h : 0 < l.val then
        ((Real.sqrt ((l.val * (s - l.val) : ℕ) : ℝ) : ℝ) : ℂ) * v (k, ⟨l.val - 1, by omega⟩)
       else 0) := by
  simp only [mulVec, dotProduct, S_M, A_M, B_M, Matrix.add_apply, Matrix.kroneckerMap_apply,
    S_symM_apply, S_sym_innerM_apply, Matrix.one_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    by_cases hk : 0 < k.val
    · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k.val - 1, by omega⟩]
      · rw [Finset.sum_eq_single l]
        · have h1 : k.val - 1 + 1 = k.val := by omega
          have h2 : s - (k.val - 1) = s + 1 - k.val := by omega
          have hprod : (k.val - 1) * (s + 1 - k.val) + 1 * (s + 1 - k.val) = k.val * (s + 1 - k.val) := by
            rw [← Nat.add_mul, h1]
          simp only [h1, h2, hprod, ↓reduceIte, mul_one]
        · intro l' _ hl'; simp [hl'.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun l' _ => ?_
        have hne : k'.val + 1 ≠ k.val := fun h => hk' (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [dite_eq_right hk]
      refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun l' _ => ?_
      have hne : k'.val + 1 ≠ k.val := by omega
      simp [hne]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
    · by_cases hl : 0 < l.val
      · rw [dite_eq_left hl, Finset.sum_eq_single ⟨l.val - 1, by omega⟩]
        · have h1 : l.val - 1 + 1 = l.val := by omega
          have h2 : s - 1 - (l.val - 1) = s - l.val := by omega
          have hprod : (l.val - 1) * (s - l.val) + (s - l.val) = l.val * (s - l.val) := by
            calc (l.val - 1) * (s - l.val) + (s - l.val)
                = (l.val - 1 + 1) * (s - l.val) := by ring
              _ = l.val * (s - l.val) := by rw [h1]
          simp only [h1, h2, ↓reduceIte, one_mul, hprod]
        · intro l' _ hl'
          have hne : l'.val + 1 ≠ l.val := fun h => hl' (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [dite_eq_right hl]
        refine Finset.sum_eq_zero fun l' _ => ?_
        have hne : l'.val + 1 ≠ l.val := by omega
        simp [hne]
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun l' _ => ?_
      simp [hk'.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim

lemma S_P_mulVec_ket0L (s : ℕ) (hs : 2 ≤ s) : S_P s hs *ᵥ ket0L s hs = 0 := by
  funext ⟨k, l⟩
  rw [S_P_mulVec_apply, Pi.zero_apply]
  by_cases hsum : k.val + l.val = s - 2
  · have hk : k.val + 1 < s + 1 := by omega
    have hl : l.val + 1 < s := by omega
    rw [dite_eq_left hk, dite_eq_left hl]
    simp only [ket0L]
    have h1 : k.val + 1 + l.val = s - 1 := by omega
    have h2 : k.val + (l.val + 1) = s - 1 := by omega
    simp only [h1, h2, ↓reduceIte]
    have hsub1 : s - (k.val + 1) = s - 1 - k.val := by omega
    have hsub2 : s - 1 - l.val = k.val + 1 := by omega
    have hsub3 : l.val + 1 = s - 1 - k.val := by omega
    have hreal : Real.sqrt (((k.val + 1) * (s - k.val) : ℕ) : ℝ) *
        (Real.sqrt ((s - (k.val + 1) : ℕ) : ℝ) / cgNorm s) =
        Real.sqrt (((l.val + 1) * (s - 1 - l.val) : ℕ) : ℝ) *
        (Real.sqrt ((s - k.val : ℕ) : ℝ) / cgNorm s) := by
      rw [hsub1, hsub2, hsub3, mul_div_assoc', mul_div_assoc',
          ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg _)]
      congr 2; push_cast; ring
    have hC := congrArg Complex.ofReal hreal
    simp only [Complex.ofReal_mul] at hC
    rw [pow_succ]
    linear_combination (-((-1 : ℂ) ^ k.val)) * hC
  · have h1 : (if h : k.val + 1 < s + 1 then
        ((Real.sqrt (((k.val + 1) * (s - k.val) : ℕ) : ℝ) : ℝ) : ℂ) * ket0L s hs (⟨k.val + 1, h⟩, l)
        else 0) = 0 := by
      split_ifs with hk
      · have hne : k.val + 1 + l.val ≠ s - 1 := by omega
        simp [ket0L, hne]
      · rfl
    have h2 : (if h : l.val + 1 < s then
        ((Real.sqrt (((l.val + 1) * (s - 1 - l.val) : ℕ) : ℝ) : ℝ) : ℂ) * ket0L s hs (k, ⟨l.val + 1, h⟩)
        else 0) = 0 := by
      split_ifs with hl
      · have hne : k.val + (l.val + 1) ≠ s - 1 := by omega
        simp [ket0L, hne]
      · rfl
    rw [h1, h2, add_zero]

lemma S_M_mulVec_ket1L (s : ℕ) (hs : 2 ≤ s) : S_M s hs *ᵥ ket1L s hs = 0 := by
  funext ⟨k, l⟩
  rw [S_M_mulVec_apply, Pi.zero_apply]
  by_cases hsum : k.val + l.val = s + 1
  · have hk : 0 < k.val := by have := l.isLt; omega
    have hl : 0 < l.val := by have := k.isLt; omega
    rw [dite_eq_left hk, dite_eq_left hl]
    simp only [ket1L]
    have h1 : k.val - 1 + l.val = s := by omega
    have h2 : k.val + (l.val - 1) = s := by omega
    simp only [h1, h2, ↓reduceIte]
    have hsub1 : s - l.val = k.val - 1 := by omega
    have hsub2 : l.val = s + 1 - k.val := by omega
    have hk2 : 2 ≤ k.val := by have := l.isLt; omega
    have hpow : k.val - 1 = (k.val - 1 - 1) + 1 := by omega
    have hreal : Real.sqrt ((k.val * (s + 1 - k.val) : ℕ) : ℝ) *
        (Real.sqrt ((k.val - 1 : ℕ) : ℝ) / cgNorm s) =
        Real.sqrt ((l.val * (s - l.val) : ℕ) : ℝ) *
        (Real.sqrt (k.val : ℝ) / cgNorm s) := by
      rw [hsub1, hsub2, mul_div_assoc', mul_div_assoc',
          ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg _)]
      congr 2; push_cast; ring
    have hC := congrArg Complex.ofReal hreal
    simp only [Complex.ofReal_mul] at hC
    conv_lhs => arg 2; arg 2; rw [hpow, pow_succ]
    linear_combination ((-1 : ℂ) ^ (k.val - 1 - 1)) * hC
  · have h1 : (if h : 0 < k.val then
        ((Real.sqrt ((k.val * (s + 1 - k.val) : ℕ) : ℝ) : ℝ) : ℂ) * ket1L s hs (⟨k.val - 1, by omega⟩, l)
        else 0) = 0 := by
      split_ifs with hk
      · have hne : k.val - 1 + l.val ≠ s := by omega
        simp [ket1L, hne]
      · rfl
    have h2 : (if h : 0 < l.val then
        ((Real.sqrt ((l.val * (s - l.val) : ℕ) : ℝ) : ℝ) : ℂ) * ket1L s hs (k, ⟨l.val - 1, by omega⟩)
        else 0) = 0 := by
      split_ifs with hl
      · have hne : k.val + (l.val - 1) ≠ s := by omega
        simp [ket1L, hne]
      · rfl
    rw [h1, h2, add_zero]

lemma S_Z_mulVec_sector (s : ℕ) (hs : 2 ≤ s) (M : ℕ) (v : TileSym s → ℂ)
    (hv : ∀ p : TileSym s, p.1.val + p.2.val ≠ M → v p = 0) :
    S_Z s hs *ᵥ v = ((((2 * s - 1 : ℕ) : ℝ) / 2 - (M : ℝ) : ℝ) : ℂ) • v := by
  funext p
  simp only [mulVec, dotProduct, S_Z_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single p]
  · simp only [↓reduceIte]
    by_cases hM : p.1.val + p.2.val = M
    · rw [hM]; push_cast; rfl
    · rw [hv p hM, mul_zero, mul_zero]
  · intro q _ hq; simp [hq.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma S_sq_mulVec_ket0L (s : ℕ) (hs : 2 ≤ s) :
    S_sq s hs *ᵥ ket0L s hs = ((3 / 4 : ℝ) : ℂ) • ket0L s hs := by
  have hZ : S_Z s hs *ᵥ ket0L s hs = ((1 / 2 : ℝ) : ℂ) • ket0L s hs := by
    have h := S_Z_mulVec_sector s hs (s - 1) (ket0L s hs) (fun p hp => by simp [ket0L, hp])
    have hc : (((2 * s - 1 : ℕ) : ℝ) / 2 - ((s - 1 : ℕ) : ℝ)) = 1 / 2 := by
      have h1 : 1 ≤ s := by omega
      have h2 : 1 ≤ 2 * s := by omega
      simp only [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
    rwa [hc] at h
  rw [S_sq_eq_SM_SP, add_mulVec, add_mulVec, ← mulVec_mulVec, S_P_mulVec_ket0L, mulVec_zero,
      zero_add, ← mulVec_mulVec, hZ, mulVec_smul, hZ, smul_smul, ← add_smul]
  congr 1; push_cast; ring

lemma S_sq_mulVec_ket1L (s : ℕ) (hs : 2 ≤ s) :
    S_sq s hs *ᵥ ket1L s hs = ((3 / 4 : ℝ) : ℂ) • ket1L s hs := by
  have hZ : S_Z s hs *ᵥ ket1L s hs = ((-(1 / 2) : ℝ) : ℂ) • ket1L s hs := by
    have h := S_Z_mulVec_sector s hs s (ket1L s hs) (fun p hp => by simp [ket1L, hp])
    have hc : (((2 * s - 1 : ℕ) : ℝ) / 2 - (s : ℝ)) = -(1 / 2) := by
      have h2 : 1 ≤ 2 * s := by omega
      simp only [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
    rwa [hc] at h
  rw [S_sq_eq_SP_SM, sub_mulVec, add_mulVec, ← mulVec_mulVec, S_M_mulVec_ket1L, mulVec_zero,
      zero_add, ← mulVec_mulVec, hZ, mulVec_smul, hZ, smul_smul, ← sub_smul]
  congr 1; push_cast; ring

theorem S_sq_mul_W_log (s : ℕ) (hs : 2 ≤ s) :
    S_sq s hs * W_log s hs = ((3 / 4 : ℝ) : ℂ) • W_log s hs := by
  ext p j
  have hcol : (S_sq s hs * W_log s hs) p j = (S_sq s hs *ᵥ (fun q => W_log s hs q j)) p := rfl
  rw [hcol]
  fin_cases j
  · change (S_sq s hs *ᵥ (fun q => W_log s hs q 0)) p = _
    have hvec : (fun q => W_log s hs q 0) = ket0L s hs := by funext q; simp [W_log]
    rw [hvec, S_sq_mulVec_ket0L]
    simp [W_log]
  · change (S_sq s hs *ᵥ (fun q => W_log s hs q 1)) p = _
    have hvec : (fun q => W_log s hs q 1) = ket1L s hs := by funext q; simp [W_log]
    rw [hvec, S_sq_mulVec_ket1L]
    simp [W_log]

theorem H_link_shift_mul_W_log (s : ℕ) (hs : 2 ≤ s) (J : ℝ) :
    H_link_shift s hs J * W_log s hs = 0 := by
  rw [H_link_shift_eq_S_sq, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      S_sq_mul_W_log, sub_self, smul_zero]

theorem H_link_mul_W_log (s : ℕ) (hs : 2 ≤ s) (J : ℝ) :
    H_link s hs J * W_log s hs =
      ((-(J * ((s : ℝ) + 2) / (4 * (s : ℝ))) : ℝ) : ℂ) • W_log s hs := by
  have h := H_link_shift_mul_W_log s hs J
  unfold H_link_shift at h
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h
  have h2 := eq_neg_of_add_eq_zero_left h
  rw [h2, Complex.ofReal_neg, neg_smul]

/-! ### Elementary Spectral Gap `g_2 = 3 J / (2 s (s - 1))` -/

/-- General singular-value duality lemma: if `Tᴴ` is bounded below by `c > 0` (`c ‖y‖² ≤ ‖Tᴴ y‖²`)
    and `ker(T)` is spanned by a single nonzero vector `k₀`, then for every `v ⊥ k₀`,
    `c ‖v‖² ≤ ‖T v‖²`. -/
private lemma lower_bound_of_adjoint_bound {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (T : Matrix ι₂ ι₁ ℂ) {c : ℝ} (hc : 0 < c)
    (hadj : ∀ y : ι₂ → ℂ, c * vNormSq y ≤ vNormSq (Tᴴ *ᵥ y))
    (k₀ : ι₁ → ℂ) (hk₀_ne : vNormSq k₀ ≠ 0) (hk₀_ker : T *ᵥ k₀ = 0)
    (hker_1d : ∀ r : ι₁ → ℂ, T *ᵥ r = 0 → ∃ α : ℂ, r = α • k₀)
    (v : ι₁ → ℂ) (horth : star k₀ ⬝ᵥ v = 0) :
    c * vNormSq v ≤ vNormSq (T *ᵥ v) := by
  let G : Matrix ι₂ ι₂ ℂ := T * Tᴴ
  have hG : G.IsHermitian := by
    rw [IsHermitian]; simp [G, conjTranspose_mul, conjTranspose_conjTranspose]
  have hG_lb : ∀ y : ι₂ → ℂ, c * vNormSq y ≤ (star y ⬝ᵥ (G *ᵥ y)).re := fun y => by
    have hdot : star y ⬝ᵥ (G *ᵥ y) = star (Tᴴ *ᵥ y) ⬝ᵥ (Tᴴ *ᵥ y) := by
      dsimp [G]; rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
    rw [hdot, vNormSq_eq_dot_re]
    exact hadj y
  have heig_ge : ∀ i : ι₂, c ≤ hG.eigenvalues i := fun i => by
    let U : Matrix ι₂ ι₂ ℂ := (hG.eigenvectorUnitary : Matrix ι₂ ι₂ ℂ)
    have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hG.eigenvectorUnitary
    let u : ι₂ → ℂ := fun j => U j i
    have hu1 : vNormSq u = 1 := by
      have h := congrFun (congrFun hUhU i) i
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at h
      rw [← vNormSq_eq_dot_re]
      change (∑ j : ι₂, star (U j i) * U j i).re = 1
      rw [h, Complex.one_re]
    have hray : (star u ⬝ᵥ (G *ᵥ u)).re = hG.eigenvalues i := by
      have hsp := herm_spectral_decomp hG
      have heig : G *ᵥ u = ((hG.eigenvalues i : ℝ) : ℂ) • u := by
        let ei : ι₂ → ℂ := fun k => if k = i then 1 else 0
        have hu_eq : u = U *ᵥ ei := by
          funext j; simp only [u, mulVec, dotProduct, ei]
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk; simp [hk]
          · intro h; exact (h (Finset.mem_univ _)).elim
        conv_lhs => rw [hu_eq, hsp]
        have hUhU_v : (hG.eigenvectorUnitary : Matrix ι₂ ι₂ ℂ)ᴴ *ᵥ (U *ᵥ ei) = ei := by
          rw [mulVec_mulVec]
          change (Uᴴ * U) *ᵥ ei = ei
          rw [hUhU, one_mulVec]
        rw [← mulVec_mulVec, ← mulVec_mulVec, hUhU_v]
        have hDei : Matrix.diagonal (fun k => ((hG.eigenvalues k : ℝ) : ℂ)) *ᵥ ei =
            ((hG.eigenvalues i : ℝ) : ℂ) • ei := by
          funext k; simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, ei]
          split_ifs with hk
          · subst hk; ring
          · ring
        rw [hDei, mulVec_smul, ← hu_eq]
      rw [heig, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, vNormSq_eq_dot_re, hu1, mul_one]
    have h := hG_lb u
    rw [hu1, mul_one, hray] at h
    exact h
  let Ginv : Matrix ι₂ ι₂ ℂ := hermFunGen hG (fun x => x⁻¹)
  have hGinv_herm : Ginv.IsHermitian := hermFunGen_isHermitian hG _
  have hG_mul_Ginv : G * Ginv = 1 := by
    have h1 : G * Ginv = hermFunGen hG (fun x => x * x⁻¹) := by
      calc G * Ginv = hermFunGen hG id * hermFunGen hG (fun x => x⁻¹) := by rw [hermFunGen_id hG]
        _ = hermFunGen hG (fun x => x * x⁻¹) := hermFunGen_mul hG _ _
    rw [h1]
    have heq : hermFunGen hG (fun x => x * x⁻¹) = hermFunGen hG (fun _ => 1) := by
      unfold hermFunGen
      congr 2; ext i j
      simp only [Matrix.diagonal_apply]
      split_ifs with hij
      · have hpos : 0 < hG.eigenvalues i := lt_of_lt_of_le hc (heig_ge i)
        rw [mul_inv_cancel₀ hpos.ne']
      · rfl
    rw [heq, hermFunGen_one hG]
  have hGinv_ub : ∀ z : ι₂ → ℂ, (star z ⬝ᵥ (Ginv *ᵥ z)).re ≤ c⁻¹ * vNormSq z := fun z => by
    let U : Matrix ι₂ ι₂ ℂ := (hG.eigenvectorUnitary : Matrix ι₂ ι₂ ℂ)
    let D : Matrix ι₂ ι₂ ℂ := Matrix.diagonal (fun i => (((hG.eigenvalues i)⁻¹ : ℝ) : ℂ))
    have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hG.eigenvectorUnitary
    let w : ι₂ → ℂ := Uᴴ *ᵥ z
    have hw_norm : vNormSq z = vNormSq w := by
      rw [← vNormSq_eq_dot_re, ← vNormSq_eq_dot_re]
      have hdot : star w ⬝ᵥ w = star z ⬝ᵥ z := by
        dsimp [w]
        calc star (Uᴴ *ᵥ z) ⬝ᵥ (Uᴴ *ᵥ z)
            = (star z ᵥ* U) ⬝ᵥ (Uᴴ *ᵥ z) := by rw [star_mulVec, conjTranspose_conjTranspose]
          _ = star z ⬝ᵥ ((U * Uᴴ) *ᵥ z) := by rw [← dotProduct_mulVec, mulVec_mulVec]
          _ = star z ⬝ᵥ z := by rw [hUU, one_mulVec]
      rw [hdot]
    have hray : (star z ⬝ᵥ (Ginv *ᵥ z)).re = ∑ i : ι₂, (hG.eigenvalues i)⁻¹ * Complex.normSq (w i) := by
      have hstep : star z ⬝ᵥ (Ginv *ᵥ z) = star w ⬝ᵥ (D *ᵥ w) := by
        calc star z ⬝ᵥ (Ginv *ᵥ z)
            = star z ⬝ᵥ ((U * D * Uᴴ) *ᵥ z) := rfl
          _ = star z ⬝ᵥ (U *ᵥ (D *ᵥ w)) := by dsimp [w]; rw [← mulVec_mulVec, ← mulVec_mulVec]
          _ = (star z ᵥ* U) ⬝ᵥ (D *ᵥ w) := dotProduct_mulVec _ _ _
          _ = star w ⬝ᵥ (D *ᵥ w) := by dsimp [w]; rw [star_mulVec, conjTranspose_conjTranspose]
      rw [hstep]
      simp only [dotProduct, D, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RCLike.star_def, mul_comm (((hG.eigenvalues i)⁻¹ : ℝ) : ℂ) (w i), ← mul_assoc,
          Complex.conj_mul', Complex.re_mul_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq, mul_comm]
    rw [hray, hw_norm, vNormSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hinv_le : (hG.eigenvalues i)⁻¹ ≤ c⁻¹ := inv_anti₀ hc (heig_ge i)
    exact mul_le_mul_of_nonneg_right hinv_le (Complex.normSq_nonneg _)
  -- Decompose `v = Tᴴ y + r` with `T r = 0`, prove `r = 0` via `horth`!
  let y : ι₂ → ℂ := Ginv *ᵥ (T *ᵥ v)
  let r : ι₁ → ℂ := v - Tᴴ *ᵥ y
  have hTr : T *ᵥ r = 0 := by
    dsimp [r, y]
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec]
    change T *ᵥ v - (G * Ginv) *ᵥ (T *ᵥ v) = 0
    rw [hG_mul_Ginv, one_mulVec, sub_self]
  obtain ⟨α, hα⟩ := hker_1d r hTr
  have hk₀_r : star k₀ ⬝ᵥ r = 0 := by
    dsimp [r]
    rw [dotProduct_sub, horth, zero_sub, neg_eq_zero, dotProduct_mulVec, ← star_mulVec,
        hk₀_ker, star_zero, zero_dotProduct]
  have hα0 : α = 0 := by
    rw [hα, dotProduct_smul, smul_eq_mul] at hk₀_r
    have hdot_ne : star k₀ ⬝ᵥ k₀ ≠ 0 := fun h => hk₀_ne (by rw [← vNormSq_eq_dot_re, h, Complex.zero_re])
    exact (mul_eq_zero.mp hk₀_r).resolve_right hdot_ne
  have hv_eq : v = Tᴴ *ᵥ y := by
    have hr0 : r = 0 := by rw [hα, hα0, zero_smul]
    exact sub_eq_zero.mp hr0
  have hnorm_v : vNormSq v = (star (T *ᵥ v) ⬝ᵥ (Ginv *ᵥ (T *ᵥ v))).re := by
    have h1 : star v ⬝ᵥ v = star (T *ᵥ v) ⬝ᵥ (Ginv *ᵥ (T *ᵥ v)) := by
      calc star v ⬝ᵥ v
          = star (Tᴴ *ᵥ y) ⬝ᵥ (Tᴴ *ᵥ y) := by rw [hv_eq]
        _ = (star y ᵥ* T) ⬝ᵥ (Tᴴ *ᵥ y) := by rw [star_mulVec, conjTranspose_conjTranspose]
        _ = star y ⬝ᵥ (G *ᵥ y) := by dsimp [G]; rw [← dotProduct_mulVec, mulVec_mulVec]
        _ = star y ⬝ᵥ (T *ᵥ v) := by
              have hGy : G *ᵥ y = T *ᵥ v := by dsimp [y]; rw [mulVec_mulVec, hG_mul_Ginv, one_mulVec]
              rw [hGy]
        _ = (star (T *ᵥ v) ᵥ* Ginvᴴ) ⬝ᵥ (T *ᵥ v) := by dsimp [y]; rw [star_mulVec]
        _ = star (T *ᵥ v) ⬝ᵥ (Ginv *ᵥ (T *ᵥ v)) := by rw [hGinv_herm.eq, ← dotProduct_mulVec]
    rw [← vNormSq_eq_dot_re, h1]
  have hle := hGinv_ub (T *ᵥ v)
  rw [← hnorm_v] at hle
  have hmul := mul_le_mul_of_nonneg_left hle hc.le
  rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul

/-- Sector projection of a vector `u : TileSym s → ℂ` onto `k + l = M`. -/
private def projSec (s M : ℕ) (u : TileSym s → ℂ) (p : TileSym s) : ℂ :=
  if p.1.val + p.2.val = M then u p else 0

private lemma S_P_maps_sector (s : ℕ) (hs : 2 ≤ s) (M : ℕ) (v : TileSym s → ℂ)
    (hv : ∀ p : TileSym s, p.1.val + p.2.val ≠ M → v p = 0)
    (p : TileSym s) (hp : p.1.val + p.2.val + 1 ≠ M) :
    (S_P s hs *ᵥ v) p = 0 := by
  rcases p with ⟨k, l⟩
  rw [S_P_mulVec_apply]
  have h1 : (if h : k.val + 1 < s + 1 then
      ((Real.sqrt (((k.val + 1) * (s - k.val) : ℕ) : ℝ) : ℝ) : ℂ) * v (⟨k.val + 1, h⟩, l)
      else 0) = 0 := by
    split_ifs with hk
    · rw [hv (⟨k.val + 1, hk⟩, l) (by dsimp at hp ⊢; omega), mul_zero]
    · rfl
  have h2 : (if h : l.val + 1 < s then
      ((Real.sqrt (((l.val + 1) * (s - 1 - l.val) : ℕ) : ℝ) : ℝ) : ℂ) * v (k, ⟨l.val + 1, h⟩)
      else 0) = 0 := by
    split_ifs with hl
    · rw [hv (k, ⟨l.val + 1, hl⟩) (by dsimp at hp ⊢; omega), mul_zero]
    · rfl
  rw [h1, h2, add_zero]

private lemma S_M_maps_sector (s : ℕ) (hs : 2 ≤ s) (M : ℕ) (v : TileSym s → ℂ)
    (hv : ∀ p : TileSym s, p.1.val + p.2.val ≠ M → v p = 0)
    (p : TileSym s) (hp : p.1.val + p.2.val ≠ M + 1) :
    (S_M s hs *ᵥ v) p = 0 := by
  rcases p with ⟨k, l⟩
  rw [S_M_mulVec_apply]
  have h1 : (if h : 0 < k.val then
      ((Real.sqrt ((k.val * (s + 1 - k.val) : ℕ) : ℝ) : ℝ) : ℂ) * v (⟨k.val - 1, by omega⟩, l)
      else 0) = 0 := by
    split_ifs with hk
    · rw [hv (⟨k.val - 1, by omega⟩, l) (by dsimp at hp ⊢; omega), mul_zero]
    · rfl
  have h2 : (if h : 0 < l.val then
      ((Real.sqrt ((l.val * (s - l.val) : ℕ) : ℝ) : ℝ) : ℂ) * v (k, ⟨l.val - 1, by omega⟩)
      else 0) = 0 := by
    split_ifs with hl
    · rw [hv (k, ⟨l.val - 1, by omega⟩) (by dsimp at hp ⊢; omega), mul_zero]
    · rfl
  rw [h1, h2, add_zero]

private lemma S_sq_preserves_sector (s : ℕ) (hs : 2 ≤ s) (M : ℕ) (v : TileSym s → ℂ)
    (hv : ∀ p : TileSym s, p.1.val + p.2.val ≠ M → v p = 0)
    (p : TileSym s) (hp : p.1.val + p.2.val ≠ M) :
    (S_sq s hs *ᵥ v) p = 0 := by
  rw [S_sq_eq_SM_SP, add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  have hZ := S_Z_mulVec_sector s hs M v hv
  have h1 : (S_M s hs *ᵥ (S_P s hs *ᵥ v)) p = 0 := by
    cases M with
    | zero =>
        have hP0 : S_P s hs *ᵥ v = 0 := by
          funext q; exact S_P_maps_sector s hs 0 v hv q (by omega)
        rw [hP0, mulVec_zero, Pi.zero_apply]
    | succ M' =>
        exact S_M_maps_sector s hs M' (S_P s hs *ᵥ v)
          (fun q hq => S_P_maps_sector s hs (M' + 1) v hv q (by omega)) p hp
  have h2 : (S_Z s hs *ᵥ (S_Z s hs *ᵥ v)) p = 0 := by
    rw [hZ, mulVec_smul, hZ, Pi.smul_apply, Pi.smul_apply, hv p hp, smul_zero, smul_zero]
  have h3 : (S_Z s hs *ᵥ v) p = 0 := by
    rw [hZ, Pi.smul_apply, hv p hp, smul_zero]
  simp only [Pi.add_apply, h1, h2, h3, add_zero]

/-- Sector-wise lower bound `(15/4) ‖v‖² ≤ ⟨v, S² v⟩` for all vectors `v` in sector `M`
    (with `v ⊥ ket0L` if `M = s - 1` and `v ⊥ ket1L` if `M = s`). -/
private lemma S_sq_sector_ge (s : ℕ) (hs : 2 ≤ s) (M : ℕ) (v : TileSym s → ℂ)
    (hv : ∀ p : TileSym s, p.1.val + p.2.val ≠ M → v p = 0)
    (h0 : M = s - 1 → star (ket0L s hs) ⬝ᵥ v = 0)
    (h1 : M = s → star (ket1L s hs) ⬝ᵥ v = 0) :
    (15 / 4 : ℝ) * vNormSq v ≤ (star v ⬝ᵥ (S_sq s hs *ᵥ v)).re := by
  set m : ℝ := ((2 * s - 1 : ℕ) : ℝ) / 2 - (M : ℝ)
  have hZ : S_Z s hs *ᵥ v = (m : ℂ) • v := S_Z_mulVec_sector s hs M v hv
  have hray_SM_SP : (star v ⬝ᵥ (S_sq s hs *ᵥ v)).re =
      vNormSq (S_P s hs *ᵥ v) + m * (m + 1) * vNormSq v := by
    rw [S_sq_eq_SM_SP, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
        Complex.add_re, Complex.add_re]
    have ht1 : (star v ⬝ᵥ ((S_M s hs * S_P s hs) *ᵥ v)).re = vNormSq (S_P s hs *ᵥ v) := by
      rw [← mulVec_mulVec, ← S_P_conjTranspose, dotProduct_mulVec, ← star_mulVec, vNormSq_eq_dot_re]
    have ht2 : (star v ⬝ᵥ ((S_Z s hs * S_Z s hs) *ᵥ v)).re = m ^ 2 * vNormSq v := by
      rw [← mulVec_mulVec, hZ, mulVec_smul, hZ, smul_smul, dotProduct_smul, smul_eq_mul,
          ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul, vNormSq_eq_dot_re]
    have ht3 : (star v ⬝ᵥ (S_Z s hs *ᵥ v)).re = m * vNormSq v := by
      rw [hZ, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, vNormSq_eq_dot_re]
    rw [ht1, ht2, ht3]; ring
  have hray_SP_SM : (star v ⬝ᵥ (S_sq s hs *ᵥ v)).re =
      vNormSq (S_M s hs *ᵥ v) + m * (m - 1) * vNormSq v := by
    rw [S_sq_eq_SP_SM, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add,
        Complex.sub_re, Complex.add_re]
    have ht1 : (star v ⬝ᵥ ((S_P s hs * S_M s hs) *ᵥ v)).re = vNormSq (S_M s hs *ᵥ v) := by
      rw [← mulVec_mulVec, ← S_M_conjTranspose, dotProduct_mulVec, ← star_mulVec, vNormSq_eq_dot_re]
    have ht2 : (star v ⬝ᵥ ((S_Z s hs * S_Z s hs) *ᵥ v)).re = m ^ 2 * vNormSq v := by
      rw [← mulVec_mulVec, hZ, mulVec_smul, hZ, smul_smul, dotProduct_smul, smul_eq_mul,
          ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul, vNormSq_eq_dot_re]
    have ht3 : (star v ⬝ᵥ (S_Z s hs *ᵥ v)).re = m * vNormSq v := by
      rw [hZ, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, vNormSq_eq_dot_re]
    rw [ht1, ht2, ht3]; ring
  have h2s : 1 ≤ 2 * s := by omega
  by_cases hle : M + 2 ≤ s
  · -- Case 1: `M ≤ s - 2` (`m ≥ 3/2`)
    have hm : (3 / 2 : ℝ) ≤ m := by
      dsimp [m]; rw [Nat.cast_sub h2s, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hMR : (M : ℝ) + 2 ≤ (s : ℝ) := by exact_mod_cast hle
      linarith
    have hquad : (15 / 4 : ℝ) ≤ m * (m + 1) := by nlinarith
    rw [hray_SM_SP]
    nlinarith [vNormSq_nonneg v, vNormSq_nonneg (S_P s hs *ᵥ v)]
  · by_cases hge : s + 1 ≤ M
    · -- Case 2: `M ≥ s + 1` (`m ≤ -3/2`)
      have hm : m ≤ -(3 / 2 : ℝ) := by
        dsimp [m]; rw [Nat.cast_sub h2s, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        have hMR : (s : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hge
        linarith
      have hquad : (15 / 4 : ℝ) ≤ m * (m - 1) := by nlinarith
      rw [hray_SP_SM]
      nlinarith [vNormSq_nonneg v, vNormSq_nonneg (S_M s hs *ᵥ v)]
    · -- Now `M = s - 1` or `M = s`!
      have hcases : M = s - 1 ∨ M = s := by omega
      rcases hcases with hM | hM
      · subst M
        -- Case 3: `M = s - 1` (`m = +1/2`, `v ⊥ ket0L`)
        have hm : m = 1 / 2 := by
          dsimp [m]; have h1s : 1 ≤ s := by omega
          rw [Nat.cast_sub h2s, Nat.cast_sub h1s, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          ring
        rw [hray_SM_SP, hm]
        -- Apply `lower_bound_of_adjoint_bound` on `T = S_P|_{Sec(s-1) → Sec(s-2)}`!
        let Sec1 := { p : TileSym s // p.1.val + p.2.val = s - 1 }
        let Sec2 := { p : TileSym s // p.1.val + p.2.val = s - 2 }
        let T : Matrix Sec2 Sec1 ℂ := Matrix.of fun p q => S_P s hs p.1 q.1
        have hTh_act : ∀ y : Sec2 → ℂ,
            vNormSq (Tᴴ *ᵥ y) = vNormSq (S_M s hs *ᵥ (fun p => if h : p.1.val + p.2.val = s - 2 then y ⟨p, h⟩ else 0)) := fun y => by
          let yext : TileSym s → ℂ := fun p => if h : p.1.val + p.2.val = s - 2 then y ⟨p, h⟩ else 0
          have hyext : ∀ p : TileSym s, p.1.val + p.2.val ≠ s - 2 → yext p = 0 := fun p hp => dite_eq_right hp
          have hsupp : ∀ p : TileSym s, p.1.val + p.2.val ≠ s - 1 → (S_M s hs *ᵥ yext) p = 0 := fun p hp =>
            S_M_maps_sector s hs (s - 2) yext hyext p (by omega)
          have hent : ∀ q : Sec1, (Tᴴ *ᵥ y) q = (S_M s hs *ᵥ yext) q.1 := fun q => by
            simp only [mulVec, dotProduct, conjTranspose_apply, T, Matrix.of_apply, yext]
            rw [← S_P_conjTranspose]
            have hfilt : ∑ p : TileSym s, (S_P s hs)ᴴ q.1 p *
                (if h : p.1.val + p.2.val = s - 2 then y ⟨p, h⟩ else 0) =
                ∑ p ∈ Finset.univ.filter (fun p : TileSym s => p.1.val + p.2.val = s - 2),
                  (S_P s hs)ᴴ q.1 p * (if h : p.1.val + p.2.val = s - 2 then y ⟨p, h⟩ else 0) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun p _ => ?_
              by_cases hp : p.1.val + p.2.val = s - 2 <;> simp [hp]
            rw [hfilt]
            refine Finset.sum_bij (fun p _ => p.1)
              (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
              (fun p₁ _ p₂ _ h => Subtype.ext h)
              (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
              (fun p _ => by simp [p.2])
          unfold vNormSq
          have hsum_eq : ∑ p : TileSym s, Complex.normSq ((S_M s hs *ᵥ yext) p) =
              ∑ p ∈ Finset.univ.filter (fun p : TileSym s => p.1.val + p.2.val = s - 1),
                Complex.normSq ((S_M s hs *ᵥ yext) p) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hp : p.1.val + p.2.val = s - 1
            · simp [hp]
            · simp [hp, hsupp p hp]
          rw [hsum_eq]
          refine Finset.sum_bij (fun q _ => q.1)
            (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
            (fun q₁ _ q₂ _ h => Subtype.ext h)
            (fun q hq => ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
            (fun q _ => by rw [hent q])
        have hadj : ∀ y : Sec2 → ℂ, (3 : ℝ) * vNormSq y ≤ vNormSq (Tᴴ *ᵥ y) := fun y => by
          let yext : TileSym s → ℂ := fun p => if h : p.1.val + p.2.val = s - 2 then y ⟨p, h⟩ else 0
          have hyext_supp : ∀ p : TileSym s, p.1.val + p.2.val ≠ s - 2 → yext p = 0 := fun p hp => dite_eq_right hp
          have hyext_norm : vNormSq yext = vNormSq y := by
            unfold vNormSq yext
            have hfilt : ∑ p : TileSym s, Complex.normSq (if h : p.1.val + p.2.val = s - 2 then y ⟨p, h⟩ else 0) =
                ∑ p ∈ Finset.univ.filter (fun p : TileSym s => p.1.val + p.2.val = s - 2),
                  Complex.normSq (if h : p.1.val + p.2.val = s - 2 then y ⟨p, h⟩ else 0) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun p _ => ?_
              by_cases hp : p.1.val + p.2.val = s - 2 <;> simp [hp]
            rw [hfilt]
            symm
            refine Finset.sum_bij (fun p _ => p.1)
              (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
              (fun p₁ _ p₂ _ h => Subtype.ext h)
              (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
              (fun p _ => by simp [p.2])
          have hZy : S_Z s hs *ᵥ yext = ((3 / 2 : ℝ) : ℂ) • yext := by
            have h := S_Z_mulVec_sector s hs (s - 2) yext hyext_supp
            have hc : (((2 * s - 1 : ℕ) : ℝ) / 2 - ((s - 2 : ℕ) : ℝ)) = 3 / 2 := by
              rw [Nat.cast_sub h2s, Nat.cast_sub hs, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
              ring
            rwa [hc] at h
          have hray_ge : (15 / 4 : ℝ) * vNormSq yext ≤ (star yext ⬝ᵥ (S_sq s hs *ᵥ yext)).re := by
            rw [S_sq_eq_SM_SP, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
                Complex.add_re, Complex.add_re]
            have ht1 : (star yext ⬝ᵥ ((S_M s hs * S_P s hs) *ᵥ yext)).re = vNormSq (S_P s hs *ᵥ yext) := by
              rw [← mulVec_mulVec, ← S_P_conjTranspose, dotProduct_mulVec, ← star_mulVec, vNormSq_eq_dot_re]
            have ht2 : (star yext ⬝ᵥ ((S_Z s hs * S_Z s hs) *ᵥ yext)).re = (3 / 2 : ℝ) ^ 2 * vNormSq yext := by
              rw [← mulVec_mulVec, hZy, mulVec_smul, hZy, smul_smul, dotProduct_smul, smul_eq_mul,
                  ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul, vNormSq_eq_dot_re]
            have ht3 : (star yext ⬝ᵥ (S_Z s hs *ᵥ yext)).re = (3 / 2 : ℝ) * vNormSq yext := by
              rw [hZy, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, vNormSq_eq_dot_re]
            rw [ht1, ht2, ht3]
            nlinarith [vNormSq_nonneg (S_P s hs *ᵥ yext)]
          have hray_eq : (star yext ⬝ᵥ (S_sq s hs *ᵥ yext)).re =
              vNormSq (S_M s hs *ᵥ yext) + (3 / 4 : ℝ) * vNormSq yext := by
            rw [S_sq_eq_SP_SM, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add,
                Complex.sub_re, Complex.add_re]
            have ht1 : (star yext ⬝ᵥ ((S_P s hs * S_M s hs) *ᵥ yext)).re = vNormSq (S_M s hs *ᵥ yext) := by
              rw [← mulVec_mulVec, ← S_M_conjTranspose, dotProduct_mulVec, ← star_mulVec, vNormSq_eq_dot_re]
            have ht2 : (star yext ⬝ᵥ ((S_Z s hs * S_Z s hs) *ᵥ yext)).re = (3 / 2 : ℝ) ^ 2 * vNormSq yext := by
              rw [← mulVec_mulVec, hZy, mulVec_smul, hZy, smul_smul, dotProduct_smul, smul_eq_mul,
                  ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul, vNormSq_eq_dot_re]
            have ht3 : (star yext ⬝ᵥ (S_Z s hs *ᵥ yext)).re = (3 / 2 : ℝ) * vNormSq yext := by
              rw [hZy, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, vNormSq_eq_dot_re]
            rw [ht1, ht2, ht3]; ring
          rw [hTh_act y, ← hyext_norm]
          linarith
        -- Restrict `v` and `ket0L` to `Sec1`
        let vr : Sec1 → ℂ := fun q => v q.1
        let k0r : Sec1 → ℂ := fun q => ket0L s hs q.1
        have hT_act : ∀ u : TileSym s → ℂ, (∀ p : TileSym s, p.1.val + p.2.val ≠ s - 1 → u p = 0) →
            ∀ p : Sec2, (T *ᵥ (fun q : Sec1 => u q.1)) p = (S_P s hs *ᵥ u) p.1 := fun u hu p => by
          simp only [mulVec, dotProduct, T, Matrix.of_apply]
          have hfilt : ∑ q : TileSym s, S_P s hs p.1 q * u q =
              ∑ q ∈ Finset.univ.filter (fun q : TileSym s => q.1.val + q.2.val = s - 1),
                S_P s hs p.1 q * u q := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hq : q.1.val + q.2.val = s - 1
            · simp [hq]
            · simp [hq, hu q hq]
          rw [hfilt]
          refine Finset.sum_bij (fun q _ => q.1)
            (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
            (fun q₁ _ q₂ _ h => Subtype.ext h)
            (fun q hq => ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        have hnorm_sec1 : ∀ u : TileSym s → ℂ, (∀ p : TileSym s, p.1.val + p.2.val ≠ s - 1 → u p = 0) →
            vNormSq (fun q : Sec1 => u q.1) = vNormSq u := fun u hu => by
          unfold vNormSq
          have hfilt : ∑ p : TileSym s, Complex.normSq (u p) =
              ∑ p ∈ Finset.univ.filter (fun p : TileSym s => p.1.val + p.2.val = s - 1),
                Complex.normSq (u p) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hp : p.1.val + p.2.val = s - 1 <;> simp [hp, hu p]
          rw [hfilt]
          refine Finset.sum_bij (fun q _ => q.1)
            (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
            (fun q₁ _ q₂ _ h => Subtype.ext h)
            (fun q hq => ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        have hk0r_norm : vNormSq k0r ≠ 0 := by
          rw [hnorm_sec1 (ket0L s hs) (fun p hp => by simp [ket0L, hp]), ket0L_normSq]; norm_num
        have hk0r_ker : T *ᵥ k0r = 0 := by
          funext p
          rw [hT_act (ket0L s hs) (fun q hq => by simp [ket0L, hq]) p, S_P_mulVec_ket0L]
          rfl
        have hker_1d : ∀ r : Sec1 → ℂ, T *ᵥ r = 0 → ∃ α : ℂ, r = α • k0r := by
          intro r hr
          let rext : TileSym s → ℂ := fun p => if h : p.1.val + p.2.val = s - 1 then r ⟨p, h⟩ else 0
          have hrext_supp : ∀ p : TileSym s, p.1.val + p.2.val ≠ s - 1 → rext p = 0 := fun p hp => dite_eq_right hp
          let p0 : Sec1 := ⟨(⟨0, by omega⟩, ⟨s - 1, by omega⟩), by simp⟩
          have hk0_p0_ne : k0r p0 ≠ 0 := by
            simp only [k0r, p0, ket0L, Nat.zero_add, ↓reduceIte, pow_zero, one_mul, Nat.sub_zero]
            have h1 : (0 : ℝ) < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < s))
            have h2 : (0 : ℝ) < cgNorm s := cgNorm_pos (by omega)
            exact_mod_cast (div_pos h1 h2).ne'
          refine ⟨r p0 / k0r p0, ?_⟩
          -- Prove by induction on `k < s` that `r (k, s - 1 - k) = (r p0 / k0r p0) * k0r (k, s - 1 - k)`!
          have hind : ∀ k : ℕ, (hk : k < s) →
              r ⟨(⟨k, by omega⟩, ⟨s - 1 - k, by omega⟩), by dsimp; omega⟩ =
                (r p0 / k0r p0) * k0r ⟨(⟨k, by omega⟩, ⟨s - 1 - k, by omega⟩), by dsimp; omega⟩ := by
            intro k
            induction k with
            | zero =>
                intro _
                have heq : (⟨(⟨0, by omega⟩, ⟨s - 1 - 0, by omega⟩), by dsimp; omega⟩ : Sec1) = p0 := by
                  apply Subtype.ext; ext <;> simp [p0]
                rw [heq, div_mul_cancel₀ _ hk0_p0_ne]
            | succ k ih =>
                intro hk
                have hk' : k < s := by omega
                have hih := ih hk'
                -- Evaluate `(T *ᵥ r) (k, s - 2 - k) = 0` and `(T *ᵥ k0r) (k, s - 2 - k) = 0`!
                let q : Sec2 := ⟨(⟨k, by omega⟩, ⟨s - 2 - k, by omega⟩), by dsimp; omega⟩
                have hTr_q : (S_P s hs *ᵥ rext) q.1 = 0 := by
                  have h1 := congrFun hr q
                  have hre : r = (fun x : Sec1 => rext x.1) := by funext x; simp [rext, x.2]
                  rw [hre, hT_act rext hrext_supp q] at h1
                  exact h1
                have hTk_q : (S_P s hs *ᵥ ket0L s hs) q.1 = 0 := by rw [S_P_mulVec_ket0L]; rfl
                rw [S_P_mulVec_apply] at hTr_q hTk_q
                have hka : k + 1 < s + 1 := by omega
                have hla : s - 2 - k + 1 < s := by omega
                simp only [hka, hla, ↓reduceDIte] at hTr_q hTk_q
                have hq1 : ((⟨k + 1, hka⟩, ⟨s - 2 - k, by omega⟩) : TileSym s) =
                    (⟨k + 1, by omega⟩, ⟨s - 1 - (k + 1), by omega⟩) := by
                  apply Prod.ext
                  · rfl
                  · apply Fin.ext; dsimp; omega
                have hq2 : ((⟨k, by omega⟩, ⟨s - 2 - k + 1, hla⟩) : TileSym s) =
                    (⟨k, by omega⟩, ⟨s - 1 - k, by omega⟩) := by
                  apply Prod.ext
                  · rfl
                  · apply Fin.ext; dsimp; omega
                have hre1 : rext (⟨k + 1, hka⟩, ⟨s - 2 - k, by omega⟩) =
                    r ⟨(⟨k + 1, by omega⟩, ⟨s - 1 - (k + 1), by omega⟩), by dsimp; omega⟩ := by
                  rw [hq1]; simp [rext, show k + 1 + (s - 1 - (k + 1)) = s - 1 by omega]
                have hre2 : rext (⟨k, by omega⟩, ⟨s - 2 - k + 1, hla⟩) =
                    r ⟨(⟨k, by omega⟩, ⟨s - 1 - k, by omega⟩), by dsimp; omega⟩ := by
                  rw [hq2]; simp [rext, show k + (s - 1 - k) = s - 1 by omega]
                rw [hre1, hre2, hih] at hTr_q
                rw [hq1, hq2] at hTk_q
                have hc_ne : ((Real.sqrt (((k + 1) * (s - k) : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
                  have hpos : (0 : ℝ) < (((k + 1) * (s - k) : ℕ) : ℝ) := by
                    exact_mod_cast Nat.mul_pos (Nat.succ_pos k) (by omega : 0 < s - k)
                  exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
                have hdiff : ((Real.sqrt (((k + 1) * (s - k) : ℕ) : ℝ) : ℝ) : ℂ) *
                    (r ⟨(⟨k + 1, by omega⟩, ⟨s - 1 - (k + 1), by omega⟩), by dsimp; omega⟩ -
                     (r p0 / k0r p0) * k0r ⟨(⟨k + 1, by omega⟩, ⟨s - 1 - (k + 1), by omega⟩), by dsimp; omega⟩) = 0 := by
                  dsimp [k0r] at hTr_q ⊢
                  linear_combination hTr_q - (r p0 / k0r p0) * hTk_q
                exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hc_ne)
          funext ⟨⟨k, l⟩, hkl⟩
          dsimp at hkl
          have hk : k.val < s := by omega
          have heq : (⟨(k, l), hkl⟩ : Sec1) = ⟨(⟨k.val, by omega⟩, ⟨s - 1 - k.val, by omega⟩), by dsimp; omega⟩ := by
            apply Subtype.ext; ext
            · rfl
            · dsimp; omega
          rw [heq]; exact hind k.val hk
        have horth_r : star k0r ⬝ᵥ vr = 0 := by
          have h := h0 rfl
          have hfilt : star (ket0L s hs) ⬝ᵥ v =
              ∑ q ∈ Finset.univ.filter (fun q : TileSym s => q.1.val + q.2.val = s - 1),
                star (ket0L s hs q) * v q := by
            simp only [dotProduct, Pi.star_apply, Finset.sum_filter]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hq : q.1.val + q.2.val = s - 1 <;> simp [hq, hv q]
          rw [hfilt] at h
          rw [← h]
          refine Finset.sum_bij (fun q _ => q.1)
            (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
            (fun q₁ _ q₂ _ heq => Subtype.ext heq)
            (fun q hq => ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        have hdual := lower_bound_of_adjoint_bound T (by norm_num : (0 : ℝ) < 3) hadj k0r hk0r_norm
          hk0r_ker hker_1d vr horth_r
        have hvr_norm : vNormSq vr = vNormSq v := hnorm_sec1 v hv
        have hTvr_norm : vNormSq (T *ᵥ vr) = vNormSq (S_P s hs *ᵥ v) := by
          unfold vNormSq
          have hsupp : ∀ p : TileSym s, p.1.val + p.2.val ≠ s - 2 → (S_P s hs *ᵥ v) p = 0 := fun p hp =>
            S_P_maps_sector s hs (s - 1) v hv p (by omega)
          have hfilt : ∑ p : TileSym s, Complex.normSq ((S_P s hs *ᵥ v) p) =
              ∑ p ∈ Finset.univ.filter (fun p : TileSym s => p.1.val + p.2.val = s - 2),
                Complex.normSq ((S_P s hs *ᵥ v) p) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hp : p.1.val + p.2.val = s - 2 <;> simp [hp, hsupp p]
          rw [hfilt]
          refine Finset.sum_bij (fun p _ => p.1)
            (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
            (fun p₁ _ p₂ _ heq => Subtype.ext heq)
            (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
            (fun p _ => by rw [hT_act v hv p])
        rw [hvr_norm, hTvr_norm] at hdual
        linarith
      · subst M
        -- Case 4: `M = s` (`m = -1/2`, `v ⊥ ket1L`)
        have hm : m = -(1 / 2 : ℝ) := by
          dsimp [m]
          rw [Nat.cast_sub h2s, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          ring
        rw [hray_SP_SM, hm]
        -- Apply `lower_bound_of_adjoint_bound` on `T = S_M|_{Sec(s) → Sec(s+1)}`!
        let Sec1 := { p : TileSym s // p.1.val + p.2.val = s }
        let Sec2 := { p : TileSym s // p.1.val + p.2.val = s + 1 }
        let T : Matrix Sec2 Sec1 ℂ := Matrix.of fun p q => S_M s hs p.1 q.1
        have hTh_act : ∀ y : Sec2 → ℂ,
            vNormSq (Tᴴ *ᵥ y) = vNormSq (S_P s hs *ᵥ (fun p => if h : p.1.val + p.2.val = s + 1 then y ⟨p, h⟩ else 0)) := fun y => by
          let yext : TileSym s → ℂ := fun p => if h : p.1.val + p.2.val = s + 1 then y ⟨p, h⟩ else 0
          have hyext : ∀ p : TileSym s, p.1.val + p.2.val ≠ s + 1 → yext p = 0 := fun p hp => dite_eq_right hp
          have hsupp : ∀ p : TileSym s, p.1.val + p.2.val ≠ s → (S_P s hs *ᵥ yext) p = 0 := fun p hp =>
            S_P_maps_sector s hs (s + 1) yext hyext p (by omega)
          have hent : ∀ q : Sec1, (Tᴴ *ᵥ y) q = (S_P s hs *ᵥ yext) q.1 := fun q => by
            simp only [mulVec, dotProduct, conjTranspose_apply, T, Matrix.of_apply, yext]
            rw [← S_M_conjTranspose]
            have hfilt : ∑ p : TileSym s, (S_M s hs)ᴴ q.1 p *
                (if h : p.1.val + p.2.val = s + 1 then y ⟨p, h⟩ else 0) =
                ∑ p ∈ Finset.univ.filter (fun p : TileSym s => p.1.val + p.2.val = s + 1),
                  (S_M s hs)ᴴ q.1 p * (if h : p.1.val + p.2.val = s + 1 then y ⟨p, h⟩ else 0) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun p _ => ?_
              by_cases hp : p.1.val + p.2.val = s + 1 <;> simp [hp]
            rw [hfilt]
            refine Finset.sum_bij (fun p _ => p.1)
              (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
              (fun p₁ _ p₂ _ h => Subtype.ext h)
              (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
              (fun p _ => by simp [p.2])
          unfold vNormSq
          have hsum_eq : ∑ p : TileSym s, Complex.normSq ((S_P s hs *ᵥ yext) p) =
              ∑ p ∈ Finset.univ.filter (fun p : TileSym s => p.1.val + p.2.val = s),
                Complex.normSq ((S_P s hs *ᵥ yext) p) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hp : p.1.val + p.2.val = s <;> simp [hp, hsupp p]
          rw [hsum_eq]
          refine Finset.sum_bij (fun q _ => q.1)
            (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
            (fun q₁ _ q₂ _ h => Subtype.ext h)
            (fun q hq => ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
            (fun q _ => by rw [hent q])
        have hadj : ∀ y : Sec2 → ℂ, (3 : ℝ) * vNormSq y ≤ vNormSq (Tᴴ *ᵥ y) := fun y => by
          let yext : TileSym s → ℂ := fun p => if h : p.1.val + p.2.val = s + 1 then y ⟨p, h⟩ else 0
          have hyext_supp : ∀ p : TileSym s, p.1.val + p.2.val ≠ s + 1 → yext p = 0 := fun p hp => dite_eq_right hp
          have hyext_norm : vNormSq yext = vNormSq y := by
            unfold vNormSq yext
            have hfilt : ∑ p : TileSym s, Complex.normSq (if h : p.1.val + p.2.val = s + 1 then y ⟨p, h⟩ else 0) =
                ∑ p ∈ Finset.univ.filter (fun p : TileSym s => p.1.val + p.2.val = s + 1),
                  Complex.normSq (if h : p.1.val + p.2.val = s + 1 then y ⟨p, h⟩ else 0) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun p _ => ?_
              by_cases hp : p.1.val + p.2.val = s + 1 <;> simp [hp]
            rw [hfilt]
            symm
            refine Finset.sum_bij (fun p _ => p.1)
              (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
              (fun p₁ _ p₂ _ h => Subtype.ext h)
              (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
              (fun p _ => by simp [p.2])
          have hZy : S_Z s hs *ᵥ yext = ((-(3 / 2) : ℝ) : ℂ) • yext := by
            have h := S_Z_mulVec_sector s hs (s + 1) yext hyext_supp
            have hc : (((2 * s - 1 : ℕ) : ℝ) / 2 - ((s + 1 : ℕ) : ℝ)) = -(3 / 2) := by
              rw [Nat.cast_sub h2s, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
              ring
            rwa [hc] at h
          have hray_ge : (15 / 4 : ℝ) * vNormSq yext ≤ (star yext ⬝ᵥ (S_sq s hs *ᵥ yext)).re := by
            rw [S_sq_eq_SP_SM, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add,
                Complex.sub_re, Complex.add_re]
            have ht1 : (star yext ⬝ᵥ ((S_P s hs * S_M s hs) *ᵥ yext)).re = vNormSq (S_M s hs *ᵥ yext) := by
              rw [← mulVec_mulVec, ← S_M_conjTranspose, dotProduct_mulVec, ← star_mulVec, vNormSq_eq_dot_re]
            have ht2 : (star yext ⬝ᵥ ((S_Z s hs * S_Z s hs) *ᵥ yext)).re = (-(3 / 2 : ℝ)) ^ 2 * vNormSq yext := by
              rw [← mulVec_mulVec, hZy, mulVec_smul, hZy, smul_smul, dotProduct_smul, smul_eq_mul,
                  ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul, vNormSq_eq_dot_re]
            have ht3 : (star yext ⬝ᵥ (S_Z s hs *ᵥ yext)).re = (-(3 / 2 : ℝ)) * vNormSq yext := by
              rw [hZy, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, vNormSq_eq_dot_re]
            rw [ht1, ht2, ht3]
            nlinarith [vNormSq_nonneg (S_M s hs *ᵥ yext)]
          have hray_eq : (star yext ⬝ᵥ (S_sq s hs *ᵥ yext)).re =
              vNormSq (S_P s hs *ᵥ yext) + (3 / 4 : ℝ) * vNormSq yext := by
            rw [S_sq_eq_SM_SP, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
                Complex.add_re, Complex.add_re]
            have ht1 : (star yext ⬝ᵥ ((S_M s hs * S_P s hs) *ᵥ yext)).re = vNormSq (S_P s hs *ᵥ yext) := by
              rw [← mulVec_mulVec, ← S_P_conjTranspose, dotProduct_mulVec, ← star_mulVec, vNormSq_eq_dot_re]
            have ht2 : (star yext ⬝ᵥ ((S_Z s hs * S_Z s hs) *ᵥ yext)).re = (-(3 / 2 : ℝ)) ^ 2 * vNormSq yext := by
              rw [← mulVec_mulVec, hZy, mulVec_smul, hZy, smul_smul, dotProduct_smul, smul_eq_mul,
                  ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul, vNormSq_eq_dot_re]
            have ht3 : (star yext ⬝ᵥ (S_Z s hs *ᵥ yext)).re = (-(3 / 2 : ℝ)) * vNormSq yext := by
              rw [hZy, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, vNormSq_eq_dot_re]
            rw [ht1, ht2, ht3]; ring
          rw [hTh_act y, ← hyext_norm]
          linarith
        let vr : Sec1 → ℂ := fun q => v q.1
        let k1r : Sec1 → ℂ := fun q => ket1L s hs q.1
        have hT_act : ∀ u : TileSym s → ℂ, (∀ p : TileSym s, p.1.val + p.2.val ≠ s → u p = 0) →
            ∀ p : Sec2, (T *ᵥ (fun q : Sec1 => u q.1)) p = (S_M s hs *ᵥ u) p.1 := fun u hu p => by
          simp only [mulVec, dotProduct, T, Matrix.of_apply]
          have hfilt : ∑ q : TileSym s, S_M s hs p.1 q * u q =
              ∑ q ∈ Finset.univ.filter (fun q : TileSym s => q.1.val + q.2.val = s),
                S_M s hs p.1 q * u q := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hq : q.1.val + q.2.val = s <;> simp [hq, hu q]
          rw [hfilt]
          refine Finset.sum_bij (fun q _ => q.1)
            (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
            (fun q₁ _ q₂ _ h => Subtype.ext h)
            (fun q hq => ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        have hnorm_sec1 : ∀ u : TileSym s → ℂ, (∀ p : TileSym s, p.1.val + p.2.val ≠ s → u p = 0) →
            vNormSq (fun q : Sec1 => u q.1) = vNormSq u := fun u hu => by
          unfold vNormSq
          have hfilt : ∑ p : TileSym s, Complex.normSq (u p) =
              ∑ p ∈ Finset.univ.filter (fun p : TileSym s => p.1.val + p.2.val = s),
                Complex.normSq (u p) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hp : p.1.val + p.2.val = s <;> simp [hp, hu p]
          rw [hfilt]
          refine Finset.sum_bij (fun q _ => q.1)
            (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
            (fun q₁ _ q₂ _ h => Subtype.ext h)
            (fun q hq => ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        have hk1r_norm : vNormSq k1r ≠ 0 := by
          rw [hnorm_sec1 (ket1L s hs) (fun p hp => by simp [ket1L, hp]), ket1L_normSq]; norm_num
        have hk1r_ker : T *ᵥ k1r = 0 := by
          funext p
          rw [hT_act (ket1L s hs) (fun q hq => by simp [ket1L, hq]) p, S_M_mulVec_ket1L]
          rfl
        have hker_1d : ∀ r : Sec1 → ℂ, T *ᵥ r = 0 → ∃ α : ℂ, r = α • k1r := by
          intro r hr
          let rext : TileSym s → ℂ := fun p => if h : p.1.val + p.2.val = s then r ⟨p, h⟩ else 0
          have hrext_supp : ∀ p : TileSym s, p.1.val + p.2.val ≠ s → rext p = 0 := fun p hp => dite_eq_right hp
          let p1 : Sec1 := ⟨(⟨1, by omega⟩, ⟨s - 1, by omega⟩), by dsimp; omega⟩
          have hk1_p1_ne : k1r p1 ≠ 0 := by
            simp only [k1r, p1, ket1L, show 1 + (s - 1) = s by omega, ↓reduceIte, Nat.sub_self,
              pow_zero, one_mul, Nat.cast_one, Real.sqrt_one]
            have h2 : (0 : ℝ) < cgNorm s := cgNorm_pos (by omega)
            exact_mod_cast (div_pos one_pos h2).ne'
          refine ⟨r p1 / k1r p1, ?_⟩
          -- Prove by induction on `k` (`0 ≤ k < s`) for `(k + 1, s - 1 - k)`!
          have hind : ∀ k : ℕ, (hk : k < s) →
              r ⟨(⟨k + 1, by omega⟩, ⟨s - 1 - k, by omega⟩), by dsimp; omega⟩ =
                (r p1 / k1r p1) * k1r ⟨(⟨k + 1, by omega⟩, ⟨s - 1 - k, by omega⟩), by dsimp; omega⟩ := by
            intro k
            induction k with
            | zero =>
                intro _
                have heq : (⟨(⟨0 + 1, by omega⟩, ⟨s - 1 - 0, by omega⟩), by dsimp; omega⟩ : Sec1) = p1 := by
                  apply Subtype.ext; ext <;> simp [p1]
                rw [heq, div_mul_cancel₀ _ hk1_p1_ne]
            | succ k ih =>
                intro hk
                have hk' : k < s := by omega
                have hih := ih hk'
                -- Evaluate `(T *ᵥ r) (k + 2, s - 1 - k) = 0` and `(T *ᵥ k1r) (k + 2, s - 1 - k) = 0`!
                let q : Sec2 := ⟨(⟨k + 2, by omega⟩, ⟨s - 1 - k, by omega⟩), by dsimp; omega⟩
                have hTr_q : (S_M s hs *ᵥ rext) q.1 = 0 := by
                  have h1 := congrFun hr q
                  have hre : r = (fun x : Sec1 => rext x.1) := by funext x; simp [rext, x.2]
                  rw [hre, hT_act rext hrext_supp q] at h1
                  exact h1
                have hTk_q : (S_M s hs *ᵥ ket1L s hs) q.1 = 0 := by rw [S_M_mulVec_ket1L]; rfl
                rw [S_M_mulVec_apply] at hTr_q hTk_q
                have hka : 0 < k + 2 := by omega
                have hla : 0 < s - 1 - k := by omega
                simp only [hka, hla, ↓reduceDIte] at hTr_q hTk_q
                have hq1 : ((⟨k + 2 - 1, by omega⟩, ⟨s - 1 - k, by omega⟩) : TileSym s) =
                    (⟨k + 1, by omega⟩, ⟨s - 1 - k, by omega⟩) := by
                  apply Prod.ext
                  · apply Fin.ext; rfl
                  · rfl
                have hq2 : ((⟨k + 2, by omega⟩, ⟨s - 1 - k - 1, by omega⟩) : TileSym s) =
                    (⟨k + 1 + 1, by omega⟩, ⟨s - 1 - (k + 1), by omega⟩) := by
                  apply Prod.ext
                  · apply Fin.ext; rfl
                  · apply Fin.ext; dsimp; omega
                have hre1 : rext (⟨k + 2 - 1, by omega⟩, ⟨s - 1 - k, by omega⟩) =
                    r ⟨(⟨k + 1, by omega⟩, ⟨s - 1 - k, by omega⟩), by dsimp; omega⟩ := by
                  rw [hq1]; simp [rext, show k + 1 + (s - 1 - k) = s by omega]
                have hre2 : rext (⟨k + 2, by omega⟩, ⟨s - 1 - k - 1, by omega⟩) =
                    r ⟨(⟨k + 1 + 1, by omega⟩, ⟨s - 1 - (k + 1), by omega⟩), by dsimp; omega⟩ := by
                  rw [hq2]; simp [rext, show k + 1 + 1 + (s - 1 - (k + 1)) = s by omega]
                rw [hre1, hre2, hih] at hTr_q
                rw [hq1, hq2] at hTk_q
                have hc_ne : ((Real.sqrt (((s - 1 - k) * (s - (s - 1 - k)) : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
                  have hpos : (0 : ℝ) < (((s - 1 - k) * (s - (s - 1 - k)) : ℕ) : ℝ) := by
                    exact_mod_cast Nat.mul_pos (by omega : 0 < s - 1 - k) (by omega : 0 < s - (s - 1 - k))
                  exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
                have hdiff : ((Real.sqrt (((s - 1 - k) * (s - (s - 1 - k)) : ℕ) : ℝ) : ℝ) : ℂ) *
                    (r ⟨(⟨k + 1 + 1, by omega⟩, ⟨s - 1 - (k + 1), by omega⟩), by dsimp; omega⟩ -
                     (r p1 / k1r p1) * k1r ⟨(⟨k + 1 + 1, by omega⟩, ⟨s - 1 - (k + 1), by omega⟩), by dsimp; omega⟩) = 0 := by
                  dsimp [k1r] at hTr_q ⊢
                  linear_combination hTr_q - (r p1 / k1r p1) * hTk_q
                exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hc_ne)
          funext ⟨⟨k, l⟩, hkl⟩
          dsimp at hkl
          have hk_pos : 1 ≤ k.val := by have := l.isLt; omega
          have hk_lt : k.val - 1 < s := by have := k.isLt; omega
          have heq : (⟨(k, l), hkl⟩ : Sec1) =
              ⟨(⟨(k.val - 1) + 1, by omega⟩, ⟨s - 1 - (k.val - 1), by omega⟩), by dsimp; omega⟩ := by
            apply Subtype.ext; ext <;> dsimp <;> omega
          rw [heq]; exact hind (k.val - 1) hk_lt
        have horth_r : star k1r ⬝ᵥ vr = 0 := by
          have h := h1 rfl
          have hfilt : star (ket1L s hs) ⬝ᵥ v =
              ∑ q ∈ Finset.univ.filter (fun q : TileSym s => q.1.val + q.2.val = s),
                star (ket1L s hs q) * v q := by
            simp only [dotProduct, Pi.star_apply, Finset.sum_filter]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hq : q.1.val + q.2.val = s <;> simp [hq, hv q]
          rw [hfilt] at h
          rw [← h]
          refine Finset.sum_bij (fun q _ => q.1)
            (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
            (fun q₁ _ q₂ _ heq => Subtype.ext heq)
            (fun q hq => ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        have hdual := lower_bound_of_adjoint_bound T (by norm_num : (0 : ℝ) < 3) hadj k1r hk1r_norm
          hk1r_ker hker_1d vr horth_r
        have hvr_norm : vNormSq vr = vNormSq v := hnorm_sec1 v hv
        have hTvr_norm : vNormSq (T *ᵥ vr) = vNormSq (S_M s hs *ᵥ v) := by
          unfold vNormSq
          have hsupp : ∀ p : TileSym s, p.1.val + p.2.val ≠ s + 1 → (S_M s hs *ᵥ v) p = 0 := fun p hp =>
            S_M_maps_sector s hs s v hv p hp
          have hfilt : ∑ p : TileSym s, Complex.normSq ((S_M s hs *ᵥ v) p) =
              ∑ p ∈ Finset.univ.filter (fun p : TileSym s => p.1.val + p.2.val = s + 1),
                Complex.normSq ((S_M s hs *ᵥ v) p) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hp : p.1.val + p.2.val = s + 1 <;> simp [hp, hsupp p]
          rw [hfilt]
          refine Finset.sum_bij (fun p _ => p.1)
            (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
            (fun p₁ _ p₂ _ heq => Subtype.ext heq)
            (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
            (fun p _ => by rw [hT_act v hv p])
        rw [hvr_norm, hTvr_norm] at hdual
        linarith

/-- Exact `S²` gap `≥ 3` above the spin-`1/2` subspace `ran W_log`. -/
theorem S_sq_gap_three (s : ℕ) (hs : 2 ≤ s) (w : TileSym s → ℂ) :
    (3 : ℝ) * vNormSq ((1 - W_log s hs * (W_log s hs)ᴴ) *ᵥ w) ≤
      (star ((1 - W_log s hs * (W_log s hs)ᴴ) *ᵥ w) ⬝ᵥ
        ((S_sq s hs - ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (TileSym s) (TileSym s) ℂ)) *ᵥ
          ((1 - W_log s hs * (W_log s hs)ᴴ) *ᵥ w))).re := by
  set u : TileSym s → ℂ := (1 - W_log s hs * (W_log s hs)ᴴ) *ᵥ w
  have hWh_u : (W_log s hs)ᴴ *ᵥ u = 0 := by
    dsimp [u]
    rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        W_log_isometry, Matrix.one_mul, sub_self, zero_mulVec]
  have horth0 : star (ket0L s hs) ⬝ᵥ u = 0 := by
    have h := congrFun hWh_u 0
    simpa [mulVec, dotProduct, conjTranspose_apply, W_log, Matrix.of_apply, Pi.star_apply] using h
  have horth1 : star (ket1L s hs) ⬝ᵥ u = 0 := by
    have h := congrFun hWh_u 1
    simpa [mulVec, dotProduct, conjTranspose_apply, W_log, Matrix.of_apply, Pi.star_apply] using h
  -- Split `u = ∑ M < 2 s, projSec s M u`
  have hu_split : u = ∑ M ∈ Finset.range (2 * s), projSec s M u := by
    funext p
    rw [Finset.sum_apply, Finset.sum_eq_single (p.1.val + p.2.val)]
    · simp [projSec]
    · intro M _ hM; simp [projSec, hM.symm]
    · intro hmem
      exfalso; apply hmem
      rw [Finset.mem_range]
      have := p.1.isLt; have := p.2.isLt; omega
  have hnorm_sum : vNormSq u = ∑ M ∈ Finset.range (2 * s), vNormSq (projSec s M u) := by
    unfold vNormSq
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single (p.1.val + p.2.val)]
    · simp [projSec]
    · intro M _ hM; simp [projSec, hM.symm]
    · intro hmem; exfalso; apply hmem; rw [Finset.mem_range]
      have := p.1.isLt; have := p.2.isLt; omega
  have hmulVec_sum : ∀ (S : Finset ℕ) (f : ℕ → TileSym s → ℂ),
      S_sq s hs *ᵥ (∑ M ∈ S, f M) = ∑ M ∈ S, S_sq s hs *ᵥ f M := by
    intro S f; classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mulVec_add, ih]
  have hray_sum : (star u ⬝ᵥ (S_sq s hs *ᵥ u)).re =
      ∑ M ∈ Finset.range (2 * s), (star (projSec s M u) ⬝ᵥ (S_sq s hs *ᵥ projSec s M u)).re := by
    conv_lhs => rw [hu_split]
    rw [star_sum, hmulVec_sum, sum_dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [dotProduct_sum, Complex.re_sum, Finset.sum_eq_single M]
    · intro M' _ hne
      have hzero : star (projSec s M u) ⬝ᵥ (S_sq s hs *ᵥ projSec s M' u) = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hp : p.1.val + p.2.val = M
        · have hne' : p.1.val + p.2.val ≠ M' := by omega
          rw [S_sq_preserves_sector s hs M' (projSec s M' u) (fun q hq => by simp [projSec, hq]) p hne',
              mul_zero]
        · simp [projSec, hp]
      rw [hzero, Complex.zero_re]
    · intro h; exact (h hM).elim
  have h15 : (15 / 4 : ℝ) * vNormSq u ≤ (star u ⬝ᵥ (S_sq s hs *ᵥ u)).re := by
    rw [hnorm_sum, hray_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun M _ => ?_
    refine S_sq_sector_ge s hs M (projSec s M u) (fun p hp => by simp [projSec, hp]) ?_ ?_
    · intro hM; rw [hM, ← horth0]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p.1.val + p.2.val = s - 1 <;> simp [ket0L, projSec, hp]
    · intro hM; rw [hM, ← horth1]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p.1.val + p.2.val = s <;> simp [ket1L, projSec, hp]
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
      smul_eq_mul, Complex.re_ofReal_mul, vNormSq_eq_dot_re]
  linarith

/-- **Exact Link Spectral Gap `g_2 = 3 J / (2 s (s - 1))`**. -/
theorem H_link_shift_gap (s : ℕ) (hs : 2 ≤ s) {J : ℝ} (hJ : 0 < J) (w : TileSym s → ℂ) :
    (3 * J / (2 * (s : ℝ) * ((s : ℝ) - 1))) * vNormSq ((1 - W_log s hs * (W_log s hs)ᴴ) *ᵥ w) ≤
      (star ((1 - W_log s hs * (W_log s hs)ᴴ) *ᵥ w) ⬝ᵥ
        (H_link_shift s hs J *ᵥ ((1 - W_log s hs * (W_log s hs)ᴴ) *ᵥ w))).re := by
  rw [H_link_shift_eq_S_sq, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hc_pos : 0 < J / (2 * (s : ℝ) * ((s : ℝ) - 1)) := by
    have hs1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
    positivity
  have h3 := S_sq_gap_three s hs w
  have hmul := mul_le_mul_of_nonneg_left h3 hc_pos.le
  have hcoef : J / (2 * (s : ℝ) * ((s : ℝ) - 1)) * 3 = 3 * J / (2 * (s : ℝ) * ((s : ℝ) - 1)) := by ring
  rw [← mul_assoc, hcoef] at hmul
  exact hmul

/-! ### Exact Projected Longer-Path Spin Operator `W_logᴴ * A_α * W_log = ((s + 2) / 3) • spinHalf_α` -/

theorem W_log_conj_A_Z (s : ℕ) (hs : 2 ≤ s) :
    (W_log s hs)ᴴ * A_Z s * W_log s hs = ((((s : ℝ) + 2) / 3 : ℝ) : ℂ) • spinHalfZ := by
  have hdiag0 : star (ket0L s hs) ⬝ᵥ (A_Z s *ᵥ ket0L s hs) = ((((s : ℝ) + 2) / 6 : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, Pi.star_apply, A_Z, Matrix.kroneckerMap_apply, S_symZ,
      Matrix.diagonal_apply, Matrix.one_apply]
    have hact : ∀ p : TileSym s,
        (∑ q : TileSym s, ((if p.1 = q.1 then (s : ℂ) / 2 - (p.1.val : ℂ) else 0) *
          if p.2 = q.2 then 1 else 0) * ket0L s hs q) =
        ((s : ℂ) / 2 - (p.1.val : ℂ)) * ket0L s hs p := fun p => by
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hq
        rcases p with ⟨k₁, l₁⟩; rcases q with ⟨k₂, l₂⟩
        by_cases hk : k₁ = k₂
        · subst hk; have hl : l₁ ≠ l₂ := fun h => hq (by rw [h])
          simp [hl]
        · simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hact]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ k : Fin (s + 1),
        (∑ l : Fin s, star (ket0L s hs (k, l)) * (((s : ℂ) / 2 - (k.val : ℂ)) * ket0L s hs (k, l))) =
        if k.val < s then
          ((((s - k.val : ℕ) : ℝ) * ((s : ℝ) / 2 - (k.val : ℝ)) / ((s : ℝ) * ((s : ℝ) + 1) / 2) : ℝ) : ℂ)
        else 0 := fun k => by
      by_cases hk : k.val < s
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨s - 1 - k.val, by omega⟩]
        · simp only [ket0L, show k.val + (s - 1 - k.val) = s - 1 by omega, ↓reduceIte]
          have h1 : star ((-1 : ℂ) ^ k.val) * (-1 : ℂ) ^ k.val = 1 := by
            rw [star_pow, show star (-1 : ℂ) = (-1 : ℂ) by simp, ← mul_pow]; norm_num
          have h2 : star ((Real.sqrt ((s - k.val : ℕ) : ℝ) / cgNorm s : ℝ) : ℂ) *
              ((Real.sqrt ((s - k.val : ℕ) : ℝ) / cgNorm s : ℝ) : ℂ) =
              (((s - k.val : ℕ) : ℝ) / ((s : ℝ) * ((s : ℝ) + 1) / 2) : ℂ) := by
            rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, div_pow,
                Real.sq_sqrt (Nat.cast_nonneg _), cgNorm_sq]
            push_cast; rfl
          calc star ((-1 : ℂ) ^ k.val * ((Real.sqrt ((s - k.val : ℕ) : ℝ) / cgNorm s : ℝ) : ℂ)) *
                (((s : ℂ) / 2 - (k.val : ℂ)) * ((-1 : ℂ) ^ k.val * ((Real.sqrt ((s - k.val : ℕ) : ℝ) / cgNorm s : ℝ) : ℂ)))
              = (star ((-1 : ℂ) ^ k.val) * (-1 : ℂ) ^ k.val) *
                (star ((Real.sqrt ((s - k.val : ℕ) : ℝ) / cgNorm s : ℝ) : ℂ) *
                  ((Real.sqrt ((s - k.val : ℕ) : ℝ) / cgNorm s : ℝ) : ℂ)) *
                ((s : ℂ) / 2 - (k.val : ℂ)) := by rw [star_mul']; ring
            _ = (((s - k.val : ℕ) : ℝ) / ((s : ℝ) * ((s : ℝ) + 1) / 2) : ℂ) * ((s : ℂ) / 2 - (k.val : ℂ)) := by
                rw [h1, h2, one_mul]
            _ = _ := by push_cast; ring
        · intro l _ hl
          have hne : k.val + l.val ≠ s - 1 := fun h => hl (Fin.ext (by dsimp; omega))
          simp [ket0L, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero fun l _ => ?_
        have hne : k.val + l.val ≠ s - 1 := by omega
        simp [ket0L, hne]
    simp_rw [hinner]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceIte, add_zero]
    have hlt : ∀ k : Fin s, (if k.val < s then
        ((((s - k.val : ℕ) : ℝ) * ((s : ℝ) / 2 - (k.val : ℝ)) / ((s : ℝ) * ((s : ℝ) + 1) / 2) : ℝ) : ℂ) else 0) =
        ((((s - k.val : ℕ) : ℝ) * ((s : ℝ) / 2 - (k.val : ℝ)) / ((s : ℝ) * ((s : ℝ) + 1) / 2) : ℝ) : ℂ) :=
      fun k => ite_eq_left k.isLt
    simp_rw [hlt, ← Complex.ofReal_sum]
    congr 1
    rw [← Finset.sum_div]
    -- Change variable `j = s - k` (`j = k'.val + 1`) via `Fin.revPerm`
    have hnum : ∑ k : Fin s, ((s - k.val : ℕ) : ℝ) * ((s : ℝ) / 2 - (k.val : ℝ)) =
        (s : ℝ) * ((s : ℝ) + 1) * ((s : ℝ) + 2) / 12 := by
      have hbij : ∑ k : Fin s, ((s - k.val : ℕ) : ℝ) * ((s : ℝ) / 2 - (k.val : ℝ)) =
          ∑ j : Fin s, ((j.val + 1 : ℕ) : ℝ) * (((j.val + 1 : ℕ) : ℝ) - (s : ℝ) / 2) := by
        refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
        simp only [Fin.revPerm_apply, Fin.val_rev]
        have h1 : s - k.val = s - (k.val + 1) + 1 := by omega
        have hle : k.val + 1 ≤ s := by omega
        rw [h1]
        simp only [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one]
        ring
      rw [hbij]
      have hexp : ∑ j : Fin s, ((j.val + 1 : ℕ) : ℝ) * (((j.val + 1 : ℕ) : ℝ) - (s : ℝ) / 2) =
          (∑ j : Fin s, ((j.val + 1 : ℕ) : ℝ) ^ 2) - ((s : ℝ) / 2) * (∑ j : Fin s, ((j.val + 1 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hexp, sum_fin_succ_sq_R, sum_fin_succ_R]
      ring
    rw [hnum]
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    field_simp [hs_pos.ne', (show (s : ℝ) + 1 ≠ 0 by linarith)]
    ring
  have hdiag1 : star (ket1L s hs) ⬝ᵥ (A_Z s *ᵥ ket1L s hs) = ((-(((s : ℝ) + 2) / 6) : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, Pi.star_apply, A_Z, Matrix.kroneckerMap_apply, S_symZ,
      Matrix.diagonal_apply, Matrix.one_apply]
    have hact : ∀ p : TileSym s,
        (∑ q : TileSym s, ((if p.1 = q.1 then (s : ℂ) / 2 - (p.1.val : ℂ) else 0) *
          if p.2 = q.2 then 1 else 0) * ket1L s hs q) =
        ((s : ℂ) / 2 - (p.1.val : ℂ)) * ket1L s hs p := fun p => by
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hq
        rcases p with ⟨k₁, l₁⟩; rcases q with ⟨k₂, l₂⟩
        by_cases hk : k₁ = k₂
        · subst hk; have hl : l₁ ≠ l₂ := fun h => hq (by rw [h])
          simp [hl]
        · simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hact]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ k : Fin (s + 1),
        (∑ l : Fin s, star (ket1L s hs (k, l)) * (((s : ℂ) / 2 - (k.val : ℂ)) * ket1L s hs (k, l))) =
        if 0 < k.val then
          (((k.val : ℝ) * ((s : ℝ) / 2 - (k.val : ℝ)) / ((s : ℝ) * ((s : ℝ) + 1) / 2) : ℝ) : ℂ)
        else 0 := fun k => by
      by_cases hk : 0 < k.val
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨s - k.val, by omega⟩]
        · simp only [ket1L, show k.val + (s - k.val) = s by omega, ↓reduceIte]
          have h1 : star ((-1 : ℂ) ^ (k.val - 1)) * (-1 : ℂ) ^ (k.val - 1) = 1 := by
            rw [star_pow, show star (-1 : ℂ) = (-1 : ℂ) by simp, ← mul_pow]; norm_num
          have h2 : star ((Real.sqrt (k.val : ℝ) / cgNorm s : ℝ) : ℂ) *
              ((Real.sqrt (k.val : ℝ) / cgNorm s : ℝ) : ℂ) =
              ((k.val : ℝ) / ((s : ℝ) * ((s : ℝ) + 1) / 2) : ℂ) := by
            rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, div_pow,
                Real.sq_sqrt (Nat.cast_nonneg _), cgNorm_sq]
            push_cast; rfl
          calc star ((-1 : ℂ) ^ (k.val - 1) * ((Real.sqrt (k.val : ℝ) / cgNorm s : ℝ) : ℂ)) *
                (((s : ℂ) / 2 - (k.val : ℂ)) * ((-1 : ℂ) ^ (k.val - 1) * ((Real.sqrt (k.val : ℝ) / cgNorm s : ℝ) : ℂ)))
              = (star ((-1 : ℂ) ^ (k.val - 1)) * (-1 : ℂ) ^ (k.val - 1)) *
                (star ((Real.sqrt (k.val : ℝ) / cgNorm s : ℝ) : ℂ) *
                  ((Real.sqrt (k.val : ℝ) / cgNorm s : ℝ) : ℂ)) *
                ((s : ℂ) / 2 - (k.val : ℂ)) := by rw [star_mul']; ring
            _ = ((k.val : ℝ) / ((s : ℝ) * ((s : ℝ) + 1) / 2) : ℂ) * ((s : ℂ) / 2 - (k.val : ℂ)) := by
                rw [h1, h2, one_mul]
            _ = _ := by push_cast; ring
        · intro l _ hl
          have hne : k.val + l.val ≠ s := fun h => hl (Fin.ext (by dsimp; omega))
          simp [ket1L, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero fun l _ => ?_
        have hne : k.val + l.val ≠ s := by have := l.isLt; omega
        simp [ket1L, hne]
    simp_rw [hinner]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, Fin.val_succ, Nat.succ_pos,
      ← Complex.ofReal_sum]
    congr 1
    rw [← Finset.sum_div]
    have hnum : ∑ k : Fin s, ((k.val + 1 : ℕ) : ℝ) * ((s : ℝ) / 2 - ((k.val + 1 : ℕ) : ℝ)) =
        -((s : ℝ) * ((s : ℝ) + 1) * ((s : ℝ) + 2) / 12) := by
      have hexp : ∑ k : Fin s, ((k.val + 1 : ℕ) : ℝ) * ((s : ℝ) / 2 - ((k.val + 1 : ℕ) : ℝ)) =
          ((s : ℝ) / 2) * (∑ k : Fin s, ((k.val + 1 : ℕ) : ℝ)) -
          (∑ k : Fin s, ((k.val + 1 : ℕ) : ℝ) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hexp, sum_fin_succ_R, sum_fin_succ_sq_R]; ring
    rw [hnum]
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    field_simp [hs_pos.ne', (show (s : ℝ) + 1 ≠ 0 by linarith)]
    ring
  have hoff : star (ket0L s hs) ⬝ᵥ (A_Z s *ᵥ ket1L s hs) = 0 := by
    simp only [dotProduct, mulVec, Pi.star_apply, A_Z, Matrix.kroneckerMap_apply, S_symZ,
      Matrix.diagonal_apply, Matrix.one_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : p.1.val + p.2.val = s - 1
    · have hinner : (∑ q : TileSym s, ((if p.1 = q.1 then (s : ℂ) / 2 - (p.1.val : ℂ) else 0) *
          if p.2 = q.2 then 1 else 0) * ket1L s hs q) = 0 := by
        rw [Finset.sum_eq_single p]
        · have hne : p.1.val + p.2.val ≠ s := by omega
          simp [ket1L, hne]
        · intro q _ hq
          rcases p with ⟨k₁, l₁⟩; rcases q with ⟨k₂, l₂⟩
          by_cases hk : k₁ = k₂
          · subst hk; have hl : l₁ ≠ l₂ := fun h => hq (by rw [h])
            simp [hl]
          · simp [hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hinner, mul_zero]
    · simp [ket0L, hp]
  have hoff' : star (ket1L s hs) ⬝ᵥ (A_Z s *ᵥ ket0L s hs) = 0 := by
    have hconj : star (star (ket0L s hs) ⬝ᵥ (A_Z s *ᵥ ket1L s hs)) =
        star (ket1L s hs) ⬝ᵥ (A_Z s *ᵥ ket0L s hs) := by
      have h1 : star (star (ket0L s hs) ⬝ᵥ (A_Z s *ᵥ ket1L s hs)) =
          star (A_Z s *ᵥ ket1L s hs) ⬝ᵥ ket0L s hs := by
        simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [h1, star_mulVec, (A_Z_isHermitian s).eq, ← dotProduct_mulVec]
    rw [← hconj, hoff, star_zero]
  ext i j
  have hent : ((W_log s hs)ᴴ * A_Z s * W_log s hs) i j =
      star (fun p => W_log s hs p i) ⬝ᵥ (A_Z s *ᵥ (fun p => W_log s hs p j)) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [conjTranspose_apply, dotProduct, mulVec, Pi.star_apply]
    rfl
  rw [hent]
  fin_cases i <;> fin_cases j <;>
    simp only [W_log, Matrix.of_apply, spinHalfZ, Matrix.smul_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, one_ne_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · change star (ket0L s hs) ⬝ᵥ (A_Z s *ᵥ ket0L s hs) = _
    rw [hdiag0]; push_cast; ring
  · change star (ket0L s hs) ⬝ᵥ (A_Z s *ᵥ ket1L s hs) = _
    rw [hoff]; ring
  · change star (ket1L s hs) ⬝ᵥ (A_Z s *ᵥ ket0L s hs) = _
    rw [hoff']; ring
  · change star (ket1L s hs) ⬝ᵥ (A_Z s *ᵥ ket1L s hs) = _
    rw [hdiag1]; push_cast; ring

theorem W_log_conj_A_P (s : ℕ) (hs : 2 ≤ s) :
    (W_log s hs)ᴴ * A_P s * W_log s hs =
      ((((s : ℝ) + 2) / 3 : ℝ) : ℂ) • (!![0, (1 : ℂ); 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hA_P_act : ∀ v : TileSym s → ℂ, ∀ k : Fin (s + 1), ∀ l : Fin s,
      (A_P s *ᵥ v) (k, l) =
        if h : k.val + 1 < s + 1 then
          ((Real.sqrt (((k.val + 1) * (s - k.val) : ℕ) : ℝ) : ℝ) : ℂ) * v (⟨k.val + 1, h⟩, l)
        else 0 := fun v k l => by
    simp only [mulVec, dotProduct, A_P, Matrix.kroneckerMap_apply, S_symP, Matrix.of_apply,
      Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    by_cases hk : k.val + 1 < s + 1
    · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k.val + 1, hk⟩]
      · rw [Finset.sum_eq_single l]
        · simp
        · intro l' _ hl'; simp [hl'.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun l' _ => ?_
        have hne : k.val + 1 ≠ k'.val := fun h => hk' (Fin.ext h.symm)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [dite_eq_right hk]
      refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun l' _ => ?_
      have hne : k.val + 1 ≠ k'.val := by have := k'.isLt; omega
      simp [hne]
  have h01 : star (ket0L s hs) ⬝ᵥ (A_P s *ᵥ ket1L s hs) = ((((s : ℝ) + 2) / 3 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ k : Fin (s + 1),
        (∑ l : Fin s, star (ket0L s hs (k, l)) * (A_P s *ᵥ ket1L s hs) (k, l)) =
        if k.val < s then
          ((((k.val + 1 : ℕ) * (s - k.val) : ℕ) : ℝ) / ((s : ℝ) * ((s : ℝ) + 1) / 2) : ℂ)
        else 0 := fun k => by
      by_cases hk : k.val < s
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨s - 1 - k.val, by omega⟩]
        · rw [hA_P_act, dite_eq_left (by omega : k.val + 1 < s + 1)]
          simp only [ket0L, ket1L, show k.val + (s - 1 - k.val) = s - 1 by omega,
            show k.val + 1 + (s - 1 - k.val) = s by omega, ↓reduceIte, Nat.add_sub_cancel]
          have h1 : star ((-1 : ℂ) ^ k.val) * (-1 : ℂ) ^ k.val = 1 := by
            rw [star_pow, show star (-1 : ℂ) = (-1 : ℂ) by simp, ← mul_pow]; norm_num
          have hreal : (Real.sqrt ((s - k.val : ℕ) : ℝ) / cgNorm s) *
              (Real.sqrt (((k.val + 1) * (s - k.val) : ℕ) : ℝ) *
                (Real.sqrt ((k.val + 1 : ℕ) : ℝ) / cgNorm s)) =
              (((k.val + 1) * (s - k.val) : ℕ) : ℝ) / ((s : ℝ) * ((s : ℝ) + 1) / 2) := by
            have hprod : Real.sqrt ((s - k.val : ℕ) : ℝ) *
                Real.sqrt (((k.val + 1) * (s - k.val) : ℕ) : ℝ) *
                Real.sqrt ((k.val + 1 : ℕ) : ℝ) = (((k.val + 1) * (s - k.val) : ℕ) : ℝ) := by
              rw [mul_comm (Real.sqrt ((s - k.val : ℕ) : ℝ)), mul_assoc,
                  ← Real.sqrt_mul (Nat.cast_nonneg _), mul_comm ((s - k.val : ℕ) : ℝ),
                  ← Nat.cast_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
            calc (Real.sqrt ((s - k.val : ℕ) : ℝ) / cgNorm s) *
                  (Real.sqrt (((k.val + 1) * (s - k.val) : ℕ) : ℝ) *
                    (Real.sqrt ((k.val + 1 : ℕ) : ℝ) / cgNorm s))
                = (Real.sqrt ((s - k.val : ℕ) : ℝ) *
                    Real.sqrt (((k.val + 1) * (s - k.val) : ℕ) : ℝ) *
                    Real.sqrt ((k.val + 1 : ℕ) : ℝ)) / (cgNorm s) ^ 2 := by ring
              _ = (((k.val + 1) * (s - k.val) : ℕ) : ℝ) / ((s : ℝ) * ((s : ℝ) + 1) / 2) := by
                    rw [hprod, cgNorm_sq]
          have hC := congrArg Complex.ofReal hreal
          simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
            Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat] at hC
          have hconj : star ((Real.sqrt ((s - k.val : ℕ) : ℝ) / cgNorm s : ℝ) : ℂ) =
              ((Real.sqrt ((s - k.val : ℕ) : ℝ) / cgNorm s : ℝ) : ℂ) := by
            rw [RCLike.star_def, Complex.conj_ofReal]
          rw [star_mul', hconj]
          calc (star ((-1 : ℂ) ^ k.val) * ((Real.sqrt ((s - k.val : ℕ) : ℝ) / cgNorm s : ℝ) : ℂ)) *
                (((Real.sqrt (((k.val + 1) * (s - k.val) : ℕ) : ℝ) : ℝ) : ℂ) *
                  ((-1 : ℂ) ^ k.val * ((Real.sqrt ((k.val + 1 : ℕ) : ℝ) / cgNorm s : ℝ) : ℂ)))
              = (star ((-1 : ℂ) ^ k.val) * (-1 : ℂ) ^ k.val) *
                (((Real.sqrt ((s - k.val : ℕ) : ℝ) / cgNorm s : ℝ) : ℂ) *
                  (((Real.sqrt (((k.val + 1) * (s - k.val) : ℕ) : ℝ) : ℝ) : ℂ) *
                    ((Real.sqrt ((k.val + 1 : ℕ) : ℝ) / cgNorm s : ℝ) : ℂ))) := by ring
            _ = _ := by rw [h1, one_mul]; simpa [Complex.ofReal_div] using hC
        · intro l _ hl
          have hne : k.val + l.val ≠ s - 1 := fun h => hl (Fin.ext (by dsimp; omega))
          simp [ket0L, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero fun l _ => ?_
        have hne : k.val + l.val ≠ s - 1 := by omega
        simp [ket0L, hne]
    simp_rw [hinner]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceIte, add_zero]
    have hlt : ∀ k : Fin s, (if k.val < s then
        ((((k.val + 1 : ℕ) * (s - k.val) : ℕ) : ℝ) / ((s : ℝ) * ((s : ℝ) + 1) / 2) : ℂ) else 0) =
        (((((k.val + 1 : ℕ) * (s - k.val) : ℕ) : ℝ) / ((s : ℝ) * ((s : ℝ) + 1) / 2) : ℝ) : ℂ) :=
      fun k => by rw [ite_eq_left k.isLt]; push_cast; rfl
    simp_rw [hlt, ← Complex.ofReal_sum]
    congr 1
    rw [← Finset.sum_div]
    have hnum : ∑ k : Fin s, (((k.val + 1) * (s - k.val) : ℕ) : ℝ) =
        (s : ℝ) * ((s : ℝ) + 1) * ((s : ℝ) + 2) / 6 := by
      have hexp : ∑ k : Fin s, (((k.val + 1) * (s - k.val) : ℕ) : ℝ) =
          ((s : ℝ) + 1) * (∑ k : Fin s, ((k.val + 1 : ℕ) : ℝ)) -
          (∑ k : Fin s, ((k.val + 1 : ℕ) : ℝ) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hle : k.val ≤ s := k.isLt.le
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hle]
        ring
      rw [hexp, sum_fin_succ_R, sum_fin_succ_sq_R]; ring
    rw [hnum]
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    field_simp [hs_pos.ne', (show (s : ℝ) + 1 ≠ 0 by linarith)]
    ring
  have h00 : star (ket0L s hs) ⬝ᵥ (A_P s *ᵥ ket0L s hs) = 0 := by
    refine Finset.sum_eq_zero fun ⟨k, l⟩ _ => ?_
    by_cases h1 : k.val + l.val = s - 1
    · rw [hA_P_act]
      split_ifs with hk
      · have hne : k.val + 1 + l.val ≠ s - 1 := by omega
        simp [ket0L, hne]
      · simp
    · simp [ket0L, h1]
  have h10 : star (ket1L s hs) ⬝ᵥ (A_P s *ᵥ ket0L s hs) = 0 := by
    refine Finset.sum_eq_zero fun ⟨k, l⟩ _ => ?_
    by_cases h1 : k.val + l.val = s
    · rw [hA_P_act]
      split_ifs with hk
      · have hne : k.val + 1 + l.val ≠ s - 1 := by omega
        simp [ket0L, hne]
      · simp
    · simp [ket1L, h1]
  have h11 : star (ket1L s hs) ⬝ᵥ (A_P s *ᵥ ket1L s hs) = 0 := by
    refine Finset.sum_eq_zero fun ⟨k, l⟩ _ => ?_
    by_cases h1 : k.val + l.val = s
    · rw [hA_P_act]
      split_ifs with hk
      · have hne : k.val + 1 + l.val ≠ s := by omega
        simp [ket1L, hne]
      · simp
    · simp [ket1L, h1]
  ext i j
  have hent : ((W_log s hs)ᴴ * A_P s * W_log s hs) i j =
      star (fun p => W_log s hs p i) ⬝ᵥ (A_P s *ᵥ (fun p => W_log s hs p j)) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]; rfl
  rw [hent]
  fin_cases i <;> fin_cases j <;>
    simp only [W_log, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, one_ne_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · change star (ket0L s hs) ⬝ᵥ (A_P s *ᵥ ket0L s hs) = _; rw [h00]; ring
  · change star (ket0L s hs) ⬝ᵥ (A_P s *ᵥ ket1L s hs) = _; rw [h01]; ring
  · change star (ket1L s hs) ⬝ᵥ (A_P s *ᵥ ket0L s hs) = _; rw [h10]; ring
  · change star (ket1L s hs) ⬝ᵥ (A_P s *ᵥ ket1L s hs) = _; rw [h11]; ring

lemma W_log_conj_A_M (s : ℕ) (hs : 2 ≤ s) :
    (W_log s hs)ᴴ * A_M s * W_log s hs =
      ((((s : ℝ) + 2) / 3 : ℝ) : ℂ) • (!![0, (0 : ℂ); 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := congrArg Matrix.conjTranspose (W_log_conj_A_P s hs)
  have hAM : (A_P s)ᴴ = A_M s := by
    unfold A_P A_M; rw [kroneckerMap_conjTranspose, conjTranspose_one, S_symP_conjTranspose]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hAM, conjTranspose_smul,
    RCLike.star_def, Complex.conj_ofReal, Matrix.mul_assoc] at h
  rw [Matrix.mul_assoc, h]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem W_log_conj_A_X (s : ℕ) (hs : 2 ≤ s) :
    (W_log s hs)ᴴ * A_X s * W_log s hs = ((((s : ℝ) + 2) / 3 : ℝ) : ℂ) • spinHalfX := by
  have hAX : A_X s = ((2 : ℂ)⁻¹) • (A_P s + A_M s) := by
    ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
    simp only [A_X, A_P, A_M, S_symX, Matrix.smul_apply, Matrix.add_apply,
      Matrix.kroneckerMap_apply, smul_eq_mul]; ring
  rw [hAX, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      W_log_conj_A_P, W_log_conj_A_M]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinHalfX] <;> ring

theorem W_log_conj_A_Y (s : ℕ) (hs : 2 ≤ s) :
    (W_log s hs)ᴴ * A_Y s * W_log s hs = ((((s : ℝ) + 2) / 3 : ℝ) : ℂ) • spinHalfY := by
  have hAY : A_Y s = (-(Complex.I / 2)) • (A_P s - A_M s) := by
    ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
    simp only [A_Y, A_P, A_M, S_symY, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.kroneckerMap_apply, smul_eq_mul]; ring
  rw [hAY, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      W_log_conj_A_P, W_log_conj_A_M]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinHalfY] <;> ring

/-- Single-site logical spin rescaling factor `α = (s + 2) / (3 s)` on the longer path. -/
def alphaScale (s : ℕ) : ℝ := ((s : ℝ) + 2) / (3 * (s : ℝ))

/-- Effective logical contact coupling `Λ = W * ((s + 2) / (3 s))^2`. -/
def lambdaScale (s : ℕ) (W : ℝ) : ℝ := W * (alphaScale s) ^ 2

lemma alphaScale_ge_third {s : ℕ} (hs : 1 ≤ s) : (1 / 3 : ℝ) ≤ alphaScale s := by
  unfold alphaScale
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (s : ℝ))]
  linarith

lemma lambdaScale_pos {s : ℕ} (hs : 1 ≤ s) {W : ℝ} (hW : 0 < W) : 0 < lambdaScale s W := by
  unfold lambdaScale
  have h1 : (0 : ℝ) < alphaScale s := lt_of_lt_of_le (by norm_num) (alphaScale_ge_third hs)
  positivity

/-- Lower bound `Λ ≥ W / 9`. -/
theorem lambdaScale_ge_div_nine {s : ℕ} (hs : 1 ≤ s) {W : ℝ} (hW : 0 ≤ W) :
    W / 9 ≤ lambdaScale s W := by
  unfold lambdaScale
  have hα := alphaScale_ge_third hs
  have hsq : (1 / 9 : ℝ) ≤ (alphaScale s) ^ 2 := by nlinarith
  nlinarith

/-! ## Section 3: Single-Tile Assembly, Multi-Tile Projection & Decision Thresholds -/

/-! ### 3A. Single-Tile Assembly (`2 * s - 1` Qubits = Outer Path `s` + Inner Path `s - 1`) -/

/-- Embedding of the outer path (`s` qubits, indices `0, ..., s - 1`) into a tile of `2 * s - 1` qubits. -/
def outerEmb (s : ℕ) (hs : 2 ≤ s) : Fin s ↪ Fin (2 * s - 1) where
  toFun j := ⟨j.val, by omega⟩
  inj' a b h := Fin.ext (by simpa using congrArg Fin.val h)

/-- Embedding of the inner path (`s - 1` qubits, indices `s, ..., 2 * s - 2`) into a tile of `2 * s - 1` qubits. -/
def innerEmb (s : ℕ) (hs : 2 ≤ s) : Fin (s - 1) ↪ Fin (2 * s - 1) where
  toFun j := ⟨s + j.val, by omega⟩
  inj' a b h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

@[simp] lemma outerEmb_val (s : ℕ) (hs : 2 ≤ s) (i : Fin s) :
    (outerEmb s hs i).val = i.val := rfl

@[simp] lemma innerEmb_val (s : ℕ) (hs : 2 ≤ s) (j : Fin (s - 1)) :
    (innerEmb s hs j).val = s + j.val := rfl

lemma outerEmb_disjoint_innerEmb (s : ℕ) (hs : 2 ≤ s) (i : Fin s) (j : Fin (s - 1)) :
    outerEmb s hs i ≠ innerEmb s hs j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [outerEmb_val, innerEmb_val] at hv
  omega

/-- Canonical splitting equivalence `Fin (2^(2*s-1)) ≃ Fin (2^s) × Fin (2^(s-1))`
    into outer-path and inner-path computational basis states. -/
def tileSplitEquiv (s : ℕ) (hs : 2 ≤ s) :
    Fin (2 ^ (2 * s - 1)) ≃ Fin (2 ^ s) × Fin (2 ^ (s - 1)) where
  toFun x := (extractBits (outerEmb s hs) x, extractBits (innerEmb s hs) x)
  invFun p := packBits (fun q : Fin (2 * s - 1) =>
    if q.val < s then p.1.val.testBit q.val else p.2.val.testBit (q.val - s))
  left_inv x := by
    apply fin_two_pow_ext; intro q
    rw [packBits_testBit]
    simp only [q.isLt, ↓reduceDIte]
    by_cases hq : q.val < s
    · rw [ite_eq_left hq]
      have h1 := extractBits_testBit (outerEmb s hs) x ⟨q.val, hq⟩
      have hqeq : outerEmb s hs ⟨q.val, hq⟩ = q := Fin.ext (by simp)
      rw [hqeq] at h1
      exact h1
    · rw [ite_eq_right hq]
      have h1 := extractBits_testBit (innerEmb s hs) x ⟨q.val - s, by omega⟩
      have hqeq : innerEmb s hs ⟨q.val - s, by omega⟩ = q := Fin.ext (by simp; omega)
      rw [hqeq] at h1
      exact h1
  right_inv p := by
    rcases p with ⟨a, b⟩
    apply Prod.ext
    · apply fin_two_pow_ext; intro i
      rw [extractBits_testBit, packBits_testBit]
      have hi : i.val < 2 * s - 1 := by omega
      simp only [outerEmb_val, hi, ↓reduceDIte, i.isLt, ↓reduceIte]
    · apply fin_two_pow_ext; intro j
      rw [extractBits_testBit, packBits_testBit]
      have hj : s + j.val < 2 * s - 1 := by omega
      have hge : ¬(s + j.val < s) := by omega
      simp only [innerEmb_val, hj, ↓reduceDIte, hge, ↓reduceIte, Nat.add_sub_cancel_left]

/-- Exact entrywise product formula for outer × inner embedded operators on a single tile. -/
lemma embedOp_outer_mul_inner (s : ℕ) (hs : 2 ≤ s)
    (M : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ)
    (N : Matrix (Fin (2 ^ (s - 1))) (Fin (2 ^ (s - 1))) ℂ)
    (r c : Fin (2 ^ (2 * s - 1))) :
    (embedOp (outerEmb s hs) M * embedOp (innerEmb s hs) N) r c =
      M (extractBits (outerEmb s hs) r) (extractBits (outerEmb s hs) c) *
      N (extractBits (innerEmb s hs) r) (extractBits (innerEmb s hs) c) := by
  rw [Matrix.mul_apply]
  let m : Fin (2 ^ (2 * s - 1)) :=
    (tileSplitEquiv s hs).symm (extractBits (outerEmb s hs) c, extractBits (innerEmb s hs) r)
  have hm_out : extractBits (outerEmb s hs) m = extractBits (outerEmb s hs) c := by
    have h := (tileSplitEquiv s hs).apply_symm_apply
      (extractBits (outerEmb s hs) c, extractBits (innerEmb s hs) r)
    exact congrArg Prod.fst h
  have hm_in : extractBits (innerEmb s hs) m = extractBits (innerEmb s hs) r := by
    have h := (tileSplitEquiv s hs).apply_symm_apply
      (extractBits (outerEmb s hs) c, extractBits (innerEmb s hs) r)
    exact congrArg Prod.snd h
  have hsame_out_iff : ∀ x y : Fin (2 ^ (2 * s - 1)),
      sameOutside (outerEmb s hs) x y ↔
        extractBits (innerEmb s hs) x = extractBits (innerEmb s hs) y := fun x y => by
    constructor
    · intro h
      apply fin_two_pow_ext; intro j
      rw [extractBits_testBit, extractBits_testBit]
      exact h (innerEmb s hs j) (fun i hi => outerEmb_disjoint_innerEmb s hs i j hi)
    · intro h q hq
      have hge : s ≤ q.val := by
        by_contra hlt; push Not at hlt
        exact hq ⟨q.val, hlt⟩ (Fin.ext rfl)
      let j : Fin (s - 1) := ⟨q.val - s, by omega⟩
      have hj : innerEmb s hs j = q := Fin.ext (by simp [j]; omega)
      have ht := congrArg (fun a : Fin (2 ^ (s - 1)) => a.val.testBit j.val) h
      simpa [extractBits_testBit, hj] using ht
  have hsame_in_iff : ∀ x y : Fin (2 ^ (2 * s - 1)),
      sameOutside (innerEmb s hs) x y ↔
        extractBits (outerEmb s hs) x = extractBits (outerEmb s hs) y := fun x y => by
    constructor
    · intro h
      apply fin_two_pow_ext; intro i
      rw [extractBits_testBit, extractBits_testBit]
      exact h (outerEmb s hs i) (fun j hj => (outerEmb_disjoint_innerEmb s hs i j).symm hj)
    · intro h q hq
      have hlt : q.val < s := by
        by_contra hge; push Not at hge
        exact hq ⟨q.val - s, by omega⟩ (Fin.ext (by simp; omega))
      let i : Fin s := ⟨q.val, hlt⟩
      have hi : outerEmb s hs i = q := Fin.ext rfl
      have ht := congrArg (fun a : Fin (2 ^ s) => a.val.testBit i.val) h
      simpa [extractBits_testBit, hi] using ht
  rw [Finset.sum_eq_single m]
  · simp only [embedOp, Matrix.of_apply]
    rw [ite_eq_left ((hsame_out_iff r m).mpr hm_in.symm),
        ite_eq_left ((hsame_in_iff m c).mpr hm_out), hm_out, hm_in]
  · intro x _ hx
    simp only [embedOp, Matrix.of_apply]
    by_cases h1 : sameOutside (outerEmb s hs) r x
    · by_cases h2 : sameOutside (innerEmb s hs) x c
      · exfalso; apply hx
        apply (tileSplitEquiv s hs).injective
        apply Prod.ext
        · exact ((hsame_in_iff x c).mp h2).trans hm_out.symm
        · exact ((hsame_out_iff r x).mp h1).symm.trans hm_in.symm
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Single-tile symmetric-subspace isometry `W_tile : (ℂ²)^{⊗(2s-1)} ← ℂ^{s+1} ⊗ ℂ^s`
    mapping each Dicke basis pair `(k, l) : TileSym s` to `|D_k^(s)⟩ ⊗ |D_l^(s-1)⟩`. -/
def W_tile (s : ℕ) (hs : 2 ≤ s) : Matrix (Fin (2 ^ (2 * s - 1))) (TileSym s) ℂ :=
  Matrix.of fun x p =>
    W_sym s (extractBits (outerEmb s hs) x) p.1 *
    W_sym (s - 1) (extractBits (innerEmb s hs) x) ((innerEquiv s hs).symm p.2)

theorem W_tile_isometry (s : ℕ) (hs : 2 ≤ s) :
    (W_tile s hs)ᴴ * W_tile s hs = 1 := by
  ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [W_tile, conjTranspose_apply, Matrix.of_apply, star_mul']
  have hsum : ∑ x : Fin (2 ^ (2 * s - 1)),
      star (W_sym s (extractBits (outerEmb s hs) x) k₁) *
      star (W_sym (s - 1) (extractBits (innerEmb s hs) x) ((innerEquiv s hs).symm l₁)) *
      (W_sym s (extractBits (outerEmb s hs) x) k₂ *
        W_sym (s - 1) (extractBits (innerEmb s hs) x) ((innerEquiv s hs).symm l₂)) =
      ∑ p : Fin (2 ^ s) × Fin (2 ^ (s - 1)),
        (star (W_sym s p.1 k₁) * W_sym s p.1 k₂) *
        (star (W_sym (s - 1) p.2 ((innerEquiv s hs).symm l₁)) *
          W_sym (s - 1) p.2 ((innerEquiv s hs).symm l₂)) := by
    refine Fintype.sum_equiv (tileSplitEquiv s hs) _ _ fun x => ?_
    simp only [tileSplitEquiv, Equiv.coe_fn_mk]; ring
  rw [hsum, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  have h1 := congrFun (congrFun (W_sym_isometry s) k₁) k₂
  have h2 := congrFun (congrFun (W_sym_isometry (s - 1)) ((innerEquiv s hs).symm l₁)) ((innerEquiv s hs).symm l₂)
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h1 h2
  rw [h1, h2]
  have heq_iff : (innerEquiv s hs).symm l₁ = (innerEquiv s hs).symm l₂ ↔ l₁ = l₂ :=
    (innerEquiv s hs).symm.injective.eq_iff
  simp only [heq_iff, Prod.mk.injEq]
  by_cases hk : k₁ = k₂ <;> by_cases hl : l₁ = l₂ <;> simp [hk, hl]

lemma W_tile_proj_eq (s : ℕ) (hs : 2 ≤ s) :
    W_tile s hs * (W_tile s hs)ᴴ =
      embedOp (outerEmb s hs) (W_sym s * (W_sym s)ᴴ) *
      embedOp (innerEmb s hs) (W_sym (s - 1) * (W_sym (s - 1))ᴴ) := by
  ext r c
  rw [embedOp_outer_mul_inner, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fintype.sum_prod_type]
  simp only [W_tile, conjTranspose_apply, Matrix.of_apply, star_mul']
  have hre : ∑ k : Fin (s + 1), ∑ l : Fin s,
      W_sym s (extractBits (outerEmb s hs) r) k *
      W_sym (s - 1) (extractBits (innerEmb s hs) r) ((innerEquiv s hs).symm l) *
      (star (W_sym s (extractBits (outerEmb s hs) c) k) *
        star (W_sym (s - 1) (extractBits (innerEmb s hs) c) ((innerEquiv s hs).symm l))) =
      (∑ k : Fin (s + 1),
        W_sym s (extractBits (outerEmb s hs) r) k *
          star (W_sym s (extractBits (outerEmb s hs) c) k)) *
      (∑ l : Fin s,
        W_sym (s - 1) (extractBits (innerEmb s hs) r) ((innerEquiv s hs).symm l) *
          star (W_sym (s - 1) (extractBits (innerEmb s hs) c) ((innerEquiv s hs).symm l))) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hre]
  congr 1
  exact Fintype.sum_equiv (innerEquiv s hs).symm _ _ fun _ => rfl

/-- Exact single-tile projection of an outer × inner product operator onto `TileSym s`. -/
theorem W_tile_conj_outer_inner (s : ℕ) (hs : 2 ≤ s)
    (M : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ)
    (N : Matrix (Fin (2 ^ (s - 1))) (Fin (2 ^ (s - 1))) ℂ) :
    (W_tile s hs)ᴴ * (embedOp (outerEmb s hs) M * embedOp (innerEmb s hs) N) * W_tile s hs =
      ((W_sym s)ᴴ * M * W_sym s) ⊗ₖ
        Matrix.reindex (innerEquiv s hs) (innerEquiv s hs) ((W_sym (s - 1))ᴴ * N * W_sym (s - 1)) := by
  ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  let P : Matrix (Fin (2 ^ (2 * s - 1))) (Fin (2 ^ (2 * s - 1))) ℂ :=
    embedOp (outerEmb s hs) M * embedOp (innerEmb s hs) N
  change ((W_tile s hs)ᴴ * P * W_tile s hs) (k₁, l₁) (k₂, l₂) = _
  rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  have hP : ∀ y x, P y x =
      M (extractBits (outerEmb s hs) y) (extractBits (outerEmb s hs) x) *
      N (extractBits (innerEmb s hs) y) (extractBits (innerEmb s hs) x) :=
    fun y x => embedOp_outer_mul_inner s hs M N y x
  simp_rw [hP]
  simp only [W_tile, conjTranspose_apply, Matrix.of_apply, star_mul']
  -- Reindex outer `x` and inner `y` via `tileSplitEquiv s hs`
  have hlhs : ∑ x : Fin (2 ^ (2 * s - 1)),
      (∑ y : Fin (2 ^ (2 * s - 1)),
        star (W_sym s (extractBits (outerEmb s hs) y) k₁) *
        star (W_sym (s - 1) (extractBits (innerEmb s hs) y) ((innerEquiv s hs).symm l₁)) *
        (M (extractBits (outerEmb s hs) y) (extractBits (outerEmb s hs) x) *
          N (extractBits (innerEmb s hs) y) (extractBits (innerEmb s hs) x))) *
      (W_sym s (extractBits (outerEmb s hs) x) k₂ *
        W_sym (s - 1) (extractBits (innerEmb s hs) x) ((innerEquiv s hs).symm l₂)) =
      ∑ p : Fin (2 ^ s) × Fin (2 ^ (s - 1)),
        ∑ q : Fin (2 ^ s) × Fin (2 ^ (s - 1)),
          (star (W_sym s q.1 k₁) * M q.1 p.1 * W_sym s p.1 k₂) *
          (star (W_sym (s - 1) q.2 ((innerEquiv s hs).symm l₁)) *
            N q.2 p.2 * W_sym (s - 1) p.2 ((innerEquiv s hs).symm l₂)) := by
    refine Fintype.sum_equiv (tileSplitEquiv s hs) _ _ fun x => ?_
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv (tileSplitEquiv s hs) _ _ fun y => ?_
    simp only [tileSplitEquiv, Equiv.coe_fn_mk]; ring
  rw [hlhs, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hfact : ∑ a : Fin (2 ^ s), ∑ b : Fin (2 ^ (s - 1)),
      ∑ c : Fin (2 ^ s), ∑ d : Fin (2 ^ (s - 1)),
        (star (W_sym s c k₁) * M c a * W_sym s a k₂) *
        (star (W_sym (s - 1) d ((innerEquiv s hs).symm l₁)) *
          N d b * W_sym (s - 1) b ((innerEquiv s hs).symm l₂)) =
      (∑ a : Fin (2 ^ s), (∑ c : Fin (2 ^ s), star (W_sym s c k₁) * M c a) * W_sym s a k₂) *
      (∑ b : Fin (2 ^ (s - 1)),
        (∑ d : Fin (2 ^ (s - 1)), star (W_sym (s - 1) d ((innerEquiv s hs).symm l₁)) * N d b) *
          W_sym (s - 1) b ((innerEquiv s hs).symm l₂)) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  rw [hfact]

lemma W_tile_conj_outer (s : ℕ) (hs : 2 ≤ s) (M : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ) :
    (W_tile s hs)ᴴ * embedOp (outerEmb s hs) M * W_tile s hs =
      ((W_sym s)ᴴ * M * W_sym s) ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ) := by
  have h := W_tile_conj_outer_inner s hs M 1
  rw [embedOp_one, Matrix.mul_one, Matrix.mul_one, W_sym_isometry (s - 1)] at h
  have hre : Matrix.reindex (innerEquiv s hs) (innerEquiv s hs)
      (1 : Matrix (Fin (s - 1 + 1)) (Fin (s - 1 + 1)) ℂ) = (1 : Matrix (Fin s) (Fin s) ℂ) := by
    ext l₁ l₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
      (innerEquiv s hs).symm.injective.eq_iff]
  rwa [hre] at h

/-- Helper: `embedOp S` preserves `spinDot`. -/
lemma embedOp_spinDot {k n : ℕ} (S : Fin k ↪ Fin n) (i j : Fin k) :
    embedOp S (spinDot k i j) = spinDot n (S i) (S j) := by
  unfold spinDot heisenberg
  rw [embedOp_smul, embedOp_add, embedOp_add, embedOp_mul, embedOp_mul, embedOp_mul,
      embedOp_σX, embedOp_σX, embedOp_σY, embedOp_σY, embedOp_σZ, embedOp_σZ]

/-- Helper: `spinDot` splits as sum of products of single-site spin-`1/2` operators. -/
lemma spinDot_eq_spin_sum (n : ℕ) (i j : Fin n) :
    spinDot n i j =
      (((2 : ℂ)⁻¹) • σX n i) * (((2 : ℂ)⁻¹) • σX n j) +
      (((2 : ℂ)⁻¹) • σY n i) * (((2 : ℂ)⁻¹) • σY n j) +
      (((2 : ℂ)⁻¹) • σZ n i) * (((2 : ℂ)⁻¹) • σZ n j) := by
  unfold spinDot heisenberg
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
  have h4 : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by norm_num
  rw [h4]

/-- Site-independent projection of an outer-path site spin onto `TileSym s` (`A_α / s`). -/
theorem W_tile_conj_outer_spinX (s : ℕ) (hs : 2 ≤ s) (i : Fin s) :
    (W_tile s hs)ᴴ * (((2 : ℂ)⁻¹) • σX (2 * s - 1) (outerEmb s hs i)) * W_tile s hs =
      ((s : ℂ)⁻¹) • A_X s := by
  rw [← embedOp_σX, ← embedOp_smul, W_tile_conj_outer, W_sym_conj_spinX s (by omega) i]
  ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
  simp [A_X, Matrix.kroneckerMap_apply, smul_eq_mul, mul_assoc]

theorem W_tile_conj_outer_spinY (s : ℕ) (hs : 2 ≤ s) (i : Fin s) :
    (W_tile s hs)ᴴ * (((2 : ℂ)⁻¹) • σY (2 * s - 1) (outerEmb s hs i)) * W_tile s hs =
      ((s : ℂ)⁻¹) • A_Y s := by
  rw [← embedOp_σY, ← embedOp_smul, W_tile_conj_outer, W_sym_conj_spinY s (by omega) i]
  ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
  simp [A_Y, Matrix.kroneckerMap_apply, smul_eq_mul, mul_assoc]

theorem W_tile_conj_outer_spinZ (s : ℕ) (hs : 2 ≤ s) (i : Fin s) :
    (W_tile s hs)ᴴ * (((2 : ℂ)⁻¹) • σZ (2 * s - 1) (outerEmb s hs i)) * W_tile s hs =
      ((s : ℂ)⁻¹) • A_Z s := by
  rw [← embedOp_σZ, ← embedOp_smul, W_tile_conj_outer, W_sym_conj_spinZ s (by omega) i]
  ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
  simp [A_Z, Matrix.kroneckerMap_apply, smul_eq_mul, mul_assoc]

/-- Exact projection of the single-tile antiferromagnetic link onto `TileSym s` equals `H_link`. -/
theorem W_tile_conj_link (s : ℕ) (hs : 2 ≤ s) (J : ℝ) :
    (W_tile s hs)ᴴ *
      (((J : ℝ) : ℂ) • spinDot (2 * s - 1) (outerEmb s hs ⟨0, by omega⟩) (innerEmb s hs ⟨0, by omega⟩)) *
      W_tile s hs = H_link s hs J := by
  rw [Matrix.mul_smul, Matrix.smul_mul, spinDot_eq_spin_sum,
      Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  have hterm : ∀ (O₁ : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ)
      (O₂ : Matrix (Fin (2 ^ (s - 1))) (Fin (2 ^ (s - 1))) ℂ)
      (A_op B_op : Matrix (TileSym s) (TileSym s) ℂ)
      (S_out : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ)
      (S_in : Matrix (Fin (s - 1 + 1)) (Fin (s - 1 + 1)) ℂ),
      (W_sym s)ᴴ * O₁ * W_sym s = ((s : ℂ)⁻¹) • S_out →
      (W_sym (s - 1))ᴴ * O₂ * W_sym (s - 1) = (((s - 1 : ℕ) : ℂ)⁻¹) • S_in →
      A_op = S_out ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ) →
      B_op = (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ) ⊗ₖ
        Matrix.reindex (innerEquiv s hs) (innerEquiv s hs) S_in →
      (W_tile s hs)ᴴ * (embedOp (outerEmb s hs) O₁ * embedOp (innerEmb s hs) O₂) * W_tile s hs =
        (((s : ℂ) * ((s - 1 : ℕ) : ℂ))⁻¹) • (A_op * B_op) := by
    intro O₁ O₂ A_op B_op S_out S_in h1 h2 hA hB
    rw [W_tile_conj_outer_inner, h1, h2, hA, hB, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, smul_eq_mul, mul_inv]
    ring
  have hX : (W_tile s hs)ᴴ *
      ((((2 : ℂ)⁻¹) • σX (2 * s - 1) (outerEmb s hs ⟨0, by omega⟩)) *
       (((2 : ℂ)⁻¹) • σX (2 * s - 1) (innerEmb s hs ⟨0, by omega⟩))) * W_tile s hs =
      (((s : ℂ) * ((s - 1 : ℕ) : ℂ))⁻¹) • (A_X s * B_X s hs) := by
    rw [← embedOp_σX, ← embedOp_σX, ← embedOp_smul, ← embedOp_smul]
    exact hterm _ _ _ _ _ _ (W_sym_conj_spinX s (by omega) ⟨0, by omega⟩)
      (W_sym_conj_spinX (s - 1) (by omega) ⟨0, by omega⟩) rfl rfl
  have hY : (W_tile s hs)ᴴ *
      ((((2 : ℂ)⁻¹) • σY (2 * s - 1) (outerEmb s hs ⟨0, by omega⟩)) *
       (((2 : ℂ)⁻¹) • σY (2 * s - 1) (innerEmb s hs ⟨0, by omega⟩))) * W_tile s hs =
      (((s : ℂ) * ((s - 1 : ℕ) : ℂ))⁻¹) • (A_Y s * B_Y s hs) := by
    rw [← embedOp_σY, ← embedOp_σY, ← embedOp_smul, ← embedOp_smul]
    exact hterm _ _ _ _ _ _ (W_sym_conj_spinY s (by omega) ⟨0, by omega⟩)
      (W_sym_conj_spinY (s - 1) (by omega) ⟨0, by omega⟩) rfl rfl
  have hZ : (W_tile s hs)ᴴ *
      ((((2 : ℂ)⁻¹) • σZ (2 * s - 1) (outerEmb s hs ⟨0, by omega⟩)) *
       (((2 : ℂ)⁻¹) • σZ (2 * s - 1) (innerEmb s hs ⟨0, by omega⟩))) * W_tile s hs =
      (((s : ℂ) * ((s - 1 : ℕ) : ℂ))⁻¹) • (A_Z s * B_Z s hs) := by
    rw [← embedOp_σZ, ← embedOp_σZ, ← embedOp_smul, ← embedOp_smul]
    exact hterm _ _ _ _ _ _ (W_sym_conj_spinZ s (by omega) ⟨0, by omega⟩)
      (W_sym_conj_spinZ (s - 1) (by omega) ⟨0, by omega⟩) rfl rfl
  rw [hX, hY, hZ, ← smul_add, ← smul_add, smul_smul]
  unfold H_link
  congr 1
  have h1s : 1 ≤ s := by omega
  push_cast [Nat.cast_sub h1s]
  ring

/-- Single-tile unshifted path Hamiltonian `H_path(outer) + H_path(inner)`. -/
def H_tile_path (s : ℕ) (hs : 2 ≤ s) (F_out : Fin (s - 1) → ℝ) (F_in : Fin (s - 2) → ℝ) :
    Matrix (Fin (2 ^ (2 * s - 1))) (Fin (2 ^ (2 * s - 1))) ℂ :=
  embedOp (outerEmb s hs) (H_path s F_out) + embedOp (innerEmb s hs) (H_path (s - 1) F_in)

/-- Single-tile ferromagnetic path energy shift `∑ F_out / 4 + ∑ F_in / 4`. -/
def E_tile_shift (s : ℕ) (F_out : Fin (s - 1) → ℝ) (F_in : Fin (s - 2) → ℝ) : ℝ :=
  (∑ f : Fin (s - 1), F_out f / 4) + (∑ f : Fin (s - 2), F_in f / 4)

/-- Single-tile shifted (PSD) path Hamiltonian `H_path_shift(outer) + H_path_shift(inner)`. -/
def H_tile_path_shift (s : ℕ) (hs : 2 ≤ s) (F_out : Fin (s - 1) → ℝ) (F_in : Fin (s - 2) → ℝ) :
    Matrix (Fin (2 ^ (2 * s - 1))) (Fin (2 ^ (2 * s - 1))) ℂ :=
  embedOp (outerEmb s hs) (H_path_shift s F_out) +
  embedOp (innerEmb s hs) (H_path_shift (s - 1) F_in)

lemma H_tile_path_shift_eq (s : ℕ) (hs : 2 ≤ s)
    (F_out : Fin (s - 1) → ℝ) (F_in : Fin (s - 2) → ℝ) :
    H_tile_path_shift s hs F_out F_in =
      H_tile_path s hs F_out F_in +
        ((E_tile_shift s F_out F_in : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (2 * s - 1))) (Fin (2 ^ (2 * s - 1))) ℂ) := by
  unfold H_tile_path_shift H_tile_path E_tile_shift
  rw [H_path_shift_eq s F_out, H_path_shift_eq (s - 1) F_in]
  rw [embedOp_add, embedOp_add, embedOp_smul, embedOp_smul, embedOp_one, embedOp_one,
      Complex.ofReal_add, add_smul]
  abel

lemma H_tile_path_isHermitian (s : ℕ) (hs : 2 ≤ s)
    (F_out : Fin (s - 1) → ℝ) (F_in : Fin (s - 2) → ℝ) :
    (H_tile_path s hs F_out F_in).IsHermitian :=
  (embedOp_isHermitian _ (H_path_isHermitian s F_out)).add
    (embedOp_isHermitian _ (H_path_isHermitian (s - 1) F_in))

lemma H_tile_path_shift_isHermitian (s : ℕ) (hs : 2 ≤ s)
    (F_out : Fin (s - 1) → ℝ) (F_in : Fin (s - 2) → ℝ) :
    (H_tile_path_shift s hs F_out F_in).IsHermitian :=
  (embedOp_isHermitian _ (H_path_shift_isHermitian s F_out)).add
    (embedOp_isHermitian _ (H_path_shift_isHermitian (s - 1) F_in))

theorem H_tile_path_shift_mul_W_tile (s : ℕ) (hs : 2 ≤ s)
    (F_out : Fin (s - 1) → ℝ) (F_in : Fin (s - 2) → ℝ) :
    H_tile_path_shift s hs F_out F_in * W_tile s hs = 0 := by
  have hproj : H_tile_path_shift s hs F_out F_in * (W_tile s hs * (W_tile s hs)ᴴ) = 0 := by
    rw [W_tile_proj_eq]
    unfold H_tile_path_shift
    rw [add_mul]
    have h1 : embedOp (outerEmb s hs) (H_path_shift s F_out) *
        (embedOp (outerEmb s hs) (W_sym s * (W_sym s)ᴴ) *
         embedOp (innerEmb s hs) (W_sym (s - 1) * (W_sym (s - 1))ᴴ)) = 0 := by
      rw [← Matrix.mul_assoc, ← embedOp_mul, ← Matrix.mul_assoc, H_path_shift_mul_W_sym,
          Matrix.zero_mul, embedOp_zero, Matrix.zero_mul]
    have h2 : embedOp (innerEmb s hs) (H_path_shift (s - 1) F_in) *
        (embedOp (outerEmb s hs) (W_sym s * (W_sym s)ᴴ) *
         embedOp (innerEmb s hs) (W_sym (s - 1) * (W_sym (s - 1))ᴴ)) = 0 := by
      rw [← Matrix.mul_assoc,
          embedOp_comm_disjoint (innerEmb s hs) (outerEmb s hs)
            (fun j i => (outerEmb_disjoint_innerEmb s hs i j).symm),
          Matrix.mul_assoc, ← embedOp_mul, ← Matrix.mul_assoc, H_path_shift_mul_W_sym,
          Matrix.zero_mul, embedOp_zero, Matrix.mul_zero]
    rw [h1, h2, add_zero]
  calc H_tile_path_shift s hs F_out F_in * W_tile s hs
      = H_tile_path_shift s hs F_out F_in * (W_tile s hs * ((W_tile s hs)ᴴ * W_tile s hs)) := by
          rw [W_tile_isometry, Matrix.mul_one]
    _ = (H_tile_path_shift s hs F_out F_in * (W_tile s hs * (W_tile s hs)ᴴ)) * W_tile s hs := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hproj, Matrix.zero_mul]

/-- Single-tile path spectral gap `g_1 = F_min / (4 * s^4)` above `ran W_tile` for all `s ≥ 2`. -/
theorem H_tile_path_shift_gap (s : ℕ) (hs : 2 ≤ s)
    {F_min : ℝ} (hF_min : 0 < F_min)
    {F_out : Fin (s - 1) → ℝ} (hF_out : ∀ f, F_min ≤ F_out f)
    {F_in : Fin (s - 2) → ℝ} (hF_in : ∀ f, F_min ≤ F_in f)
    (w : Fin (2 ^ (2 * s - 1)) → ℂ) :
    (F_min / (4 * (s : ℝ) ^ 4)) * vNormSq ((1 - W_tile s hs * (W_tile s hs)ᴴ) *ᵥ w) ≤
      (star ((1 - W_tile s hs * (W_tile s hs)ᴴ) *ᵥ w) ⬝ᵥ
        (H_tile_path_shift s hs F_out F_in *ᵥ
          ((1 - W_tile s hs * (W_tile s hs)ᴴ) *ᵥ w))).re := by
  set g1 : ℝ := F_min / (4 * (s : ℝ) ^ 4)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hg1_pos : 0 < g1 := by dsimp [g1]; positivity
  set P_out_loc : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ := W_sym s * (W_sym s)ᴴ
  set P_in_loc : Matrix (Fin (2 ^ (s - 1))) (Fin (2 ^ (s - 1))) ℂ := W_sym (s - 1) * (W_sym (s - 1))ᴴ
  set P_out := embedOp (outerEmb s hs) P_out_loc
  set P_in := embedOp (innerEmb s hs) P_in_loc
  set Q_out := (1 : Matrix (Fin (2 ^ (2 * s - 1))) (Fin (2 ^ (2 * s - 1))) ℂ) - P_out
  set Q_in := (1 : Matrix (Fin (2 ^ (2 * s - 1))) (Fin (2 ^ (2 * s - 1))) ℂ) - P_in
  have hP_out_loc_h : P_out_loc.IsHermitian := by
    rw [IsHermitian]; simp [P_out_loc, conjTranspose_mul, conjTranspose_conjTranspose]
  have hP_in_loc_h : P_in_loc.IsHermitian := by
    rw [IsHermitian]; simp [P_in_loc, conjTranspose_mul, conjTranspose_conjTranspose]
  have hP_out_loc_i : P_out_loc * P_out_loc = P_out_loc := by
    dsimp [P_out_loc]
    calc W_sym s * (W_sym s)ᴴ * (W_sym s * (W_sym s)ᴴ)
        = W_sym s * ((W_sym s)ᴴ * W_sym s) * (W_sym s)ᴴ := by simp only [Matrix.mul_assoc]
      _ = W_sym s * (W_sym s)ᴴ := by rw [W_sym_isometry, Matrix.mul_one]
  have hP_in_loc_i : P_in_loc * P_in_loc = P_in_loc := by
    dsimp [P_in_loc]
    calc W_sym (s - 1) * (W_sym (s - 1))ᴴ * (W_sym (s - 1) * (W_sym (s - 1))ᴴ)
        = W_sym (s - 1) * ((W_sym (s - 1))ᴴ * W_sym (s - 1)) * (W_sym (s - 1))ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = W_sym (s - 1) * (W_sym (s - 1))ᴴ := by rw [W_sym_isometry, Matrix.mul_one]
  have hP_out_h : P_out.IsHermitian := embedOp_isHermitian _ hP_out_loc_h
  have hP_in_h : P_in.IsHermitian := embedOp_isHermitian _ hP_in_loc_h
  have hP_out_i : P_out * P_out = P_out := by dsimp [P_out]; rw [← embedOp_mul, hP_out_loc_i]
  have hP_in_i : P_in * P_in = P_in := by dsimp [P_in]; rw [← embedOp_mul, hP_in_loc_i]
  have hQ_out_h : Q_out.IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hP_out_h.eq]
  have hQ_in_h : Q_in.IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hP_in_h.eq]
  have hQ_out_i : Q_out * Q_out = Q_out := by simp [Q_out, mul_sub, sub_mul, hP_out_i]
  have hQ_in_i : Q_in * Q_in = Q_in := by simp [Q_in, mul_sub, sub_mul, hP_in_i]
  have hcomm_P : P_out * P_in = P_in * P_out :=
    embedOp_comm_disjoint _ _ (outerEmb_disjoint_innerEmb s hs) _ _
  have hcomm_PQ : P_out * Q_in = Q_in * P_out := by
    simp only [Q_in, mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, hcomm_P]
  set u : Fin (2 ^ (2 * s - 1)) → ℂ := (1 - W_tile s hs * (W_tile s hs)ᴴ) *ᵥ w
  have hWproj : W_tile s hs * (W_tile s hs)ᴴ = P_out * P_in := W_tile_proj_eq s hs
  have hQu : (1 - W_tile s hs * (W_tile s hs)ᴴ) *ᵥ u = u := by
    have hPi : (W_tile s hs * (W_tile s hs)ᴴ) * (W_tile s hs * (W_tile s hs)ᴴ) =
        W_tile s hs * (W_tile s hs)ᴴ := by
      calc W_tile s hs * (W_tile s hs)ᴴ * (W_tile s hs * (W_tile s hs)ᴴ)
          = W_tile s hs * ((W_tile s hs)ᴴ * W_tile s hs) * (W_tile s hs)ᴴ := by
              simp only [Matrix.mul_assoc]
        _ = W_tile s hs * (W_tile s hs)ᴴ := by rw [W_tile_isometry, Matrix.mul_one]
    dsimp [u]; rw [mulVec_mulVec]; simp [mul_sub, sub_mul, hPi]
  have hsplit : (1 : Matrix _ _ ℂ) - W_tile s hs * (W_tile s hs)ᴴ = Q_out + P_out * Q_in := by
    rw [hWproj]; dsimp [Q_out, Q_in]; rw [mul_sub, Matrix.mul_one]; abel
  have hnorm_le : vNormSq u ≤ (star u ⬝ᵥ (Q_out *ᵥ u)).re + (star u ⬝ᵥ (Q_in *ᵥ u)).re := by
    have h1 : vNormSq u = (star u ⬝ᵥ ((1 - W_tile s hs * (W_tile s hs)ᴴ) *ᵥ u)).re := by
      rw [hQu, vNormSq_eq_dot_re]
    rw [h1, hsplit, add_mulVec, dotProduct_add, Complex.add_re]
    refine add_le_add le_rfl ?_
    have hPQ_h : (P_out * Q_in).IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, hQ_in_h.eq, hP_out_h.eq, hcomm_PQ]
    have hPQ_i : (P_out * Q_in) * (P_out * Q_in) = P_out * Q_in := by
      calc (P_out * Q_in) * (P_out * Q_in)
          = P_out * (Q_in * P_out) * Q_in := by simp only [Matrix.mul_assoc]
        _ = (P_out * P_out) * (Q_in * Q_in) := by rw [← hcomm_PQ]; simp only [Matrix.mul_assoc]
        _ = P_out * Q_in := by rw [hP_out_i, hQ_in_i]
    have hlhs : (star u ⬝ᵥ ((P_out * Q_in) *ᵥ u)).re = vNormSq (P_out *ᵥ (Q_in *ᵥ u)) := by
      have h : star u ⬝ᵥ ((P_out * Q_in) *ᵥ u) =
          star ((P_out * Q_in) *ᵥ u) ⬝ᵥ ((P_out * Q_in) *ᵥ u) := by
        calc star u ⬝ᵥ ((P_out * Q_in) *ᵥ u)
            = star u ⬝ᵥ (((P_out * Q_in) * (P_out * Q_in)) *ᵥ u) := by rw [hPQ_i]
          _ = star u ⬝ᵥ ((P_out * Q_in)ᴴ *ᵥ ((P_out * Q_in) *ᵥ u)) := by
                rw [hPQ_h.eq, ← mulVec_mulVec]
          _ = star ((P_out * Q_in) *ᵥ u) ⬝ᵥ ((P_out * Q_in) *ᵥ u) := by
                rw [dotProduct_mulVec, ← star_mulVec (P_out * Q_in) u]
      rw [h, vNormSq_eq_dot_re, ← mulVec_mulVec]
    have hrhs : (star u ⬝ᵥ (Q_in *ᵥ u)).re = vNormSq (Q_in *ᵥ u) := by
      have h : star u ⬝ᵥ (Q_in *ᵥ u) = star (Q_in *ᵥ u) ⬝ᵥ (Q_in *ᵥ u) := by
        calc star u ⬝ᵥ (Q_in *ᵥ u)
            = star u ⬝ᵥ ((Q_in * Q_in) *ᵥ u) := by rw [hQ_in_i]
          _ = star u ⬝ᵥ (Q_inᴴ *ᵥ (Q_in *ᵥ u)) := by rw [hQ_in_h.eq, ← mulVec_mulVec]
          _ = star (Q_in *ᵥ u) ⬝ᵥ (Q_in *ᵥ u) := by rw [dotProduct_mulVec, ← star_mulVec Q_in u]
      rw [h, vNormSq_eq_dot_re]
    rw [hlhs, hrhs]
    have hpn := (opNormBound_proj_gen hP_out_h hP_out_i).2 (Q_in *ᵥ u)
    simpa only [one_pow, one_mul] using hpn
  -- Local PSD inequalities on outer path (`s`) and inner path (`s - 1`)
  have hloc_out : ∀ v : Fin (2 ^ s) → ℂ,
      (0 : ℝ) * vNormSq v ≤
        (star v ⬝ᵥ ((H_path_shift s F_out - (g1 : ℂ) • (1 - P_out_loc)) *ᵥ v)).re := fun v => by
    rw [zero_mul]
    set Ql := (1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ) - P_out_loc
    have hQl_h : Ql.IsHermitian := by
      rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hP_out_loc_h.eq]
    have hQl_i : Ql * Ql = Ql := by simp [Ql, mul_sub, sub_mul, hP_out_loc_i]
    have hHP : H_path_shift s F_out * P_out_loc = 0 := by
      dsimp [P_out_loc]; rw [← Matrix.mul_assoc, H_path_shift_mul_W_sym, Matrix.zero_mul]
    have hPH : P_out_loc * H_path_shift s F_out = 0 := by
      have h := congrArg Matrix.conjTranspose hHP
      simpa [conjTranspose_mul, (H_path_shift_isHermitian s F_out).eq, hP_out_loc_h.eq] using h
    have hQHQ : Ql * H_path_shift s F_out * Ql = H_path_shift s F_out := by
      simp [Ql, sub_mul, mul_sub, hHP, hPH]
    have h1 : (star v ⬝ᵥ (H_path_shift s F_out *ᵥ v)).re =
        (star (Ql *ᵥ v) ⬝ᵥ (H_path_shift s F_out *ᵥ (Ql *ᵥ v))).re := by
      have h : star v ⬝ᵥ (H_path_shift s F_out *ᵥ v) =
          star (Ql *ᵥ v) ⬝ᵥ (H_path_shift s F_out *ᵥ (Ql *ᵥ v)) := by
        calc star v ⬝ᵥ (H_path_shift s F_out *ᵥ v)
            = star v ⬝ᵥ ((Ql * H_path_shift s F_out * Ql) *ᵥ v) := by rw [hQHQ]
          _ = star v ⬝ᵥ (Qlᴴ *ᵥ (H_path_shift s F_out *ᵥ (Ql *ᵥ v))) := by
                rw [hQl_h.eq, ← mulVec_mulVec, ← mulVec_mulVec]
          _ = star (Ql *ᵥ v) ⬝ᵥ (H_path_shift s F_out *ᵥ (Ql *ᵥ v)) := by
                rw [dotProduct_mulVec, star_mulVec]
      rw [h]
    have h2 : (star v ⬝ᵥ (Ql *ᵥ v)).re = vNormSq (Ql *ᵥ v) := by
      have h : star v ⬝ᵥ (Ql *ᵥ v) = star (Ql *ᵥ v) ⬝ᵥ (Ql *ᵥ v) := by
        calc star v ⬝ᵥ (Ql *ᵥ v)
            = star v ⬝ᵥ ((Ql * Ql) *ᵥ v) := by rw [hQl_i]
          _ = star v ⬝ᵥ (Qlᴴ *ᵥ (Ql *ᵥ v)) := by rw [hQl_h.eq, ← mulVec_mulVec]
          _ = star (Ql *ᵥ v) ⬝ᵥ (Ql *ᵥ v) := by rw [dotProduct_mulVec, star_mulVec]
      rw [h, vNormSq_eq_dot_re]
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
        smul_eq_mul, Complex.re_ofReal_mul, h1, h2]
    have hgap := path_sym_gap s (by omega) hF_min hF_out v
    change g1 * vNormSq (Ql *ᵥ v) ≤ (star (Ql *ᵥ v) ⬝ᵥ (H_path_shift s F_out *ᵥ (Ql *ᵥ v))).re at hgap
    linarith
  have hloc_in : ∀ v : Fin (2 ^ (s - 1)) → ℂ,
      (0 : ℝ) * vNormSq v ≤
        (star v ⬝ᵥ ((H_path_shift (s - 1) F_in - (g1 : ℂ) • (1 - P_in_loc)) *ᵥ v)).re := fun v => by
    rw [zero_mul]
    set Ql := (1 : Matrix (Fin (2 ^ (s - 1))) (Fin (2 ^ (s - 1))) ℂ) - P_in_loc
    have hQl_h : Ql.IsHermitian := by
      rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hP_in_loc_h.eq]
    have hQl_i : Ql * Ql = Ql := by simp [Ql, mul_sub, sub_mul, hP_in_loc_i]
    have hHP : H_path_shift (s - 1) F_in * P_in_loc = 0 := by
      dsimp [P_in_loc]; rw [← Matrix.mul_assoc, H_path_shift_mul_W_sym, Matrix.zero_mul]
    have hPH : P_in_loc * H_path_shift (s - 1) F_in = 0 := by
      have h := congrArg Matrix.conjTranspose hHP
      simpa [conjTranspose_mul, (H_path_shift_isHermitian (s - 1) F_in).eq, hP_in_loc_h.eq] using h
    have hQHQ : Ql * H_path_shift (s - 1) F_in * Ql = H_path_shift (s - 1) F_in := by
      simp [Ql, sub_mul, mul_sub, hHP, hPH]
    have h1 : (star v ⬝ᵥ (H_path_shift (s - 1) F_in *ᵥ v)).re =
        (star (Ql *ᵥ v) ⬝ᵥ (H_path_shift (s - 1) F_in *ᵥ (Ql *ᵥ v))).re := by
      have h : star v ⬝ᵥ (H_path_shift (s - 1) F_in *ᵥ v) =
          star (Ql *ᵥ v) ⬝ᵥ (H_path_shift (s - 1) F_in *ᵥ (Ql *ᵥ v)) := by
        calc star v ⬝ᵥ (H_path_shift (s - 1) F_in *ᵥ v)
            = star v ⬝ᵥ ((Ql * H_path_shift (s - 1) F_in * Ql) *ᵥ v) := by rw [hQHQ]
          _ = star v ⬝ᵥ (Qlᴴ *ᵥ (H_path_shift (s - 1) F_in *ᵥ (Ql *ᵥ v))) := by
                rw [hQl_h.eq, ← mulVec_mulVec, ← mulVec_mulVec]
          _ = star (Ql *ᵥ v) ⬝ᵥ (H_path_shift (s - 1) F_in *ᵥ (Ql *ᵥ v)) := by
                rw [dotProduct_mulVec, star_mulVec]
      rw [h]
    have h2 : (star v ⬝ᵥ (Ql *ᵥ v)).re = vNormSq (Ql *ᵥ v) := by
      have h : star v ⬝ᵥ (Ql *ᵥ v) = star (Ql *ᵥ v) ⬝ᵥ (Ql *ᵥ v) := by
        calc star v ⬝ᵥ (Ql *ᵥ v)
            = star v ⬝ᵥ ((Ql * Ql) *ᵥ v) := by rw [hQl_i]
          _ = star v ⬝ᵥ (Qlᴴ *ᵥ (Ql *ᵥ v)) := by rw [hQl_h.eq, ← mulVec_mulVec]
          _ = star (Ql *ᵥ v) ⬝ᵥ (Ql *ᵥ v) := by rw [dotProduct_mulVec, star_mulVec]
      rw [h, vNormSq_eq_dot_re]
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
        smul_eq_mul, Complex.re_ofReal_mul, h1, h2]
    have hgap := path_sym_gap (s - 1) (by omega) hF_min hF_in v
    change (F_min / (4 * ((s - 1 : ℕ) : ℝ) ^ 4)) * vNormSq (Ql *ᵥ v) ≤
      (star (Ql *ᵥ v) ⬝ᵥ (H_path_shift (s - 1) F_in *ᵥ (Ql *ᵥ v))).re at hgap
    have hg_le : g1 ≤ F_min / (4 * ((s - 1 : ℕ) : ℝ) ^ 4) := by
      dsimp [g1]
      have hsm1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - 1)
      have hsm1_le : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Nat.sub_le s 1)
      have hpow : (4 : ℝ) * ((s - 1 : ℕ) : ℝ) ^ 4 ≤ 4 * (s : ℝ) ^ 4 := by
        have := pow_le_pow_left₀ hsm1_pos.le hsm1_le 4
        linarith
      exact div_le_div_of_nonneg_left hF_min.le (by positivity) hpow
    have hmul := mul_le_mul_of_nonneg_right hg_le (vNormSq_nonneg (Ql *ᵥ v))
    linarith
  have hl_out := embedOp_rayleigh_ge (outerEmb s hs) hloc_out u
  have hl_in := embedOp_rayleigh_ge (innerEmb s hs) hloc_in u
  rw [zero_mul, embedOp_sub, embedOp_smul, embedOp_sub, embedOp_one,
      sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
      smul_eq_mul, Complex.re_ofReal_mul] at hl_out hl_in
  unfold H_tile_path_shift
  rw [add_mulVec, dotProduct_add, Complex.add_re]
  have hstep : g1 * vNormSq u ≤ g1 * ((star u ⬝ᵥ (Q_out *ᵥ u)).re + (star u ⬝ᵥ (Q_in *ᵥ u)).re) :=
    mul_le_mul_of_nonneg_left hnorm_le hg1_pos.le
  linarith

/-! ### 3B. Multi-Tile Assembly & Two-Stage Projection Theorem -/

/-- Dimension of the intermediate symmetric-subspace Hilbert space for `n` tiles: `((s + 1) * s)^n`. -/
def midDim (s n : ℕ) : ℕ := ((s + 1) * s) ^ n

lemma midDim_pos {s : ℕ} (hs : 2 ≤ s) (n : ℕ) : 0 < midDim s n := by
  unfold midDim; positivity

/-- Canonical bijection `Fin (midDim s n) ≃ (Fin n → TileSym s)`. -/
noncomputable def midSplitEquiv (s n : ℕ) : Fin (midDim s n) ≃ (Fin n → TileSym s) :=
  (Fintype.equivFinOfCardEq (by simp [midDim, TileSym])).symm

/-- Stage-1 isometry `W_stage1 = W_tile^{⊗ n}` mapping the `n`-tile symmetric subspace
    into `(ℂ²)^{⊗ ((2*s-1)*n)}`. -/
noncomputable def W_stage1 (s : ℕ) (hs : 2 ≤ s) (n : ℕ) :
    Matrix (Fin (2 ^ ((2 * s - 1) * n))) (Fin (midDim s n)) ℂ :=
  tensorIso (blockSplitEquiv (2 * s - 1) n) (midSplitEquiv s n) (W_tile s hs)

/-- Stage-2 isometry `W_stage2 = W_log^{⊗ n}` mapping `n` logical qubits
    into the `n`-tile symmetric subspace. -/
noncomputable def W_stage2 (s : ℕ) (hs : 2 ≤ s) (n : ℕ) :
    Matrix (Fin (midDim s n)) (Fin (2 ^ n)) ℂ :=
  tensorIso (midSplitEquiv s n) (bitSplitEquiv n) (W_log s hs)

theorem W_stage1_isometry (s : ℕ) (hs : 2 ≤ s) (n : ℕ) :
    (W_stage1 s hs n)ᴴ * W_stage1 s hs n = 1 :=
  tensorIso_isometry _ _ (W_tile_isometry s hs)

theorem W_stage2_isometry (s : ℕ) (hs : 2 ≤ s) (n : ℕ) :
    (W_stage2 s hs n)ᴴ * W_stage2 s hs n = 1 :=
  tensorIso_isometry _ _ (W_log_isometry s hs)

/-- Global qubit index of site `i : Fin s` on the outer path of tile `b : Fin n`. -/
def tileOuterSite (s : ℕ) (hs : 2 ≤ s) (n : ℕ) (b : Fin n) (i : Fin s) :
    Fin ((2 * s - 1) * n) :=
  blockEmb (2 * s - 1) n b (outerEmb s hs i)

/-- Global qubit index of site `i : Fin (s - 1)` on the inner path of tile `b : Fin n`. -/
def tileInnerSite (s : ℕ) (hs : 2 ≤ s) (n : ℕ) (b : Fin n) (i : Fin (s - 1)) :
    Fin ((2 * s - 1) * n) :=
  blockEmb (2 * s - 1) n b (innerEmb s hs i)

lemma tileOuterSite_ne_tileInnerSite (s : ℕ) (hs : 2 ≤ s) (n : ℕ)
    (b : Fin n) (i : Fin s) (j : Fin (s - 1)) :
    tileOuterSite s hs n b i ≠ tileInnerSite s hs n b j := fun h =>
  outerEmb_disjoint_innerEmb s hs i j ((blockEmb (2 * s - 1) n b).injective h)

lemma tileOuterSite_ne_of_tile_ne (s : ℕ) (hs : 2 ≤ s) (n : ℕ)
    {b₁ b₂ : Fin n} (h : b₁ ≠ b₂) (i j : Fin s) :
    tileOuterSite s hs n b₁ i ≠ tileOuterSite s hs n b₂ j :=
  blockEmb_disjoint (2 * s - 1) n h (outerEmb s hs i) (outerEmb s hs j)

/-- Unshifted ferromagnetic path Hamiltonian across all `n` tiles. -/
def H_paths_all (s : ℕ) (hs : 2 ≤ s) (n : ℕ)
    (F_out : Fin n → Fin (s - 1) → ℝ) (F_in : Fin n → Fin (s - 2) → ℝ) :
    Matrix (Fin (2 ^ ((2 * s - 1) * n))) (Fin (2 ^ ((2 * s - 1) * n))) ℂ :=
  ∑ b : Fin n, embedOp (blockEmb (2 * s - 1) n b) (H_tile_path s hs (F_out b) (F_in b))

/-- Total ferromagnetic path energy shift `∑_f F_f / 4` across all `n` tiles. -/
def E_paths_shift (s n : ℕ)
    (F_out : Fin n → Fin (s - 1) → ℝ) (F_in : Fin n → Fin (s - 2) → ℝ) : ℝ :=
  ∑ b : Fin n, E_tile_shift s (F_out b) (F_in b)

/-- Shifted (PSD) ferromagnetic path Hamiltonian across all `n` tiles. -/
def H_paths_all_shift (s : ℕ) (hs : 2 ≤ s) (n : ℕ)
    (F_out : Fin n → Fin (s - 1) → ℝ) (F_in : Fin n → Fin (s - 2) → ℝ) :
    Matrix (Fin (2 ^ ((2 * s - 1) * n))) (Fin (2 ^ ((2 * s - 1) * n))) ℂ :=
  ∑ b : Fin n, embedOp (blockEmb (2 * s - 1) n b) (H_tile_path_shift s hs (F_out b) (F_in b))

/-- Antiferromagnetic link Hamiltonian across all `n` tiles (first outer site to first inner site). -/
def H_links_all (s : ℕ) (hs : 2 ≤ s) (n : ℕ) (J : ℝ) :
    Matrix (Fin (2 ^ ((2 * s - 1) * n))) (Fin (2 ^ ((2 * s - 1) * n))) ℂ :=
  ∑ b : Fin n,
    ((J : ℝ) : ℂ) • spinDot ((2 * s - 1) * n)
      (tileOuterSite s hs n b ⟨0, by omega⟩) (tileInnerSite s hs n b ⟨0, by omega⟩)

/-- Contact interaction Hamiltonian across `K_tot` outer-path contacts of strength `W`. -/
def H_contact_all (s : ℕ) (hs : 2 ≤ s) (n K_tot : ℕ) (W : ℝ)
    (u v : Fin K_tot → Fin n) (pos_u pos_v : Fin K_tot → Fin s) :
    Matrix (Fin (2 ^ ((2 * s - 1) * n))) (Fin (2 ^ ((2 * s - 1) * n))) ℂ :=
  ∑ c : Fin K_tot,
    ((W : ℝ) : ℂ) • spinDot ((2 * s - 1) * n)
      (tileOuterSite s hs n (u c) (pos_u c)) (tileOuterSite s hs n (v c) (pos_v c))

/-- Full center-qubit effective Hamiltonian `H_centers = H_paths + H_links + H_contact`. -/
def H_centers (s : ℕ) (hs : 2 ≤ s) (n K_tot : ℕ)
    (F_out : Fin n → Fin (s - 1) → ℝ) (F_in : Fin n → Fin (s - 2) → ℝ)
    (J W : ℝ) (u v : Fin K_tot → Fin n) (pos_u pos_v : Fin K_tot → Fin s) :
    Matrix (Fin (2 ^ ((2 * s - 1) * n))) (Fin (2 ^ ((2 * s - 1) * n))) ℂ :=
  H_paths_all s hs n F_out F_in + H_links_all s hs n J + H_contact_all s hs n K_tot W u v pos_u pos_v

/-- Source-graph spin-`1/2` Heisenberg Hamiltonian `H_* = ∑_c (s_{u_c} · s_{v_c})`. -/
def H_source (n K_tot : ℕ) (u v : Fin K_tot → Fin n) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ∑ c : Fin K_tot, spinDot n (u c) (v c)

private lemma isHermitian_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset α) (f : α → Matrix ι ι ℂ) (hf : ∀ a ∈ S, (f a).IsHermitian) :
    (∑ a ∈ S, f a).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun a ha => (hf a ha).eq

private lemma isHermitian_real_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (((c : ℝ) : ℂ) • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, hA.eq]; simp

private lemma isHermitian_conj_iso {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (W : Matrix ι₁ ι₂ ℂ) {A : Matrix ι₁ ι₁ ℂ} (hA : A.IsHermitian) :
    (Wᴴ * A * W).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hA.eq, Matrix.mul_assoc]

lemma H_paths_all_shift_eq (s : ℕ) (hs : 2 ≤ s) (n : ℕ)
    (F_out : Fin n → Fin (s - 1) → ℝ) (F_in : Fin n → Fin (s - 2) → ℝ) :
    H_paths_all_shift s hs n F_out F_in =
      H_paths_all s hs n F_out F_in +
        ((E_paths_shift s n F_out F_in : ℝ) : ℂ) •
          (1 : Matrix (Fin (2 ^ ((2 * s - 1) * n))) (Fin (2 ^ ((2 * s - 1) * n))) ℂ) := by
  unfold H_paths_all_shift H_paths_all E_paths_shift
  simp_rw [H_tile_path_shift_eq, embedOp_add, embedOp_smul, embedOp_one]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, Complex.ofReal_sum]

lemma H_paths_all_shift_eq_factorOp (s : ℕ) (hs : 2 ≤ s) (n : ℕ)
    (F_out : Fin n → Fin (s - 1) → ℝ) (F_in : Fin n → Fin (s - 2) → ℝ) :
    H_paths_all_shift s hs n F_out F_in =
      ∑ b : Fin n, factorOp (blockSplitEquiv (2 * s - 1) n) b
        (H_tile_path_shift s hs (F_out b) (F_in b)) := by
  unfold H_paths_all_shift
  refine Finset.sum_congr rfl fun b _ => (factorOp_blockSplitEquiv_eq_embedOp _ _ _ _).symm

lemma H_links_all_proj_stage1 (s : ℕ) (hs : 2 ≤ s) (n : ℕ) (J : ℝ) :
    (W_stage1 s hs n)ᴴ * H_links_all s hs n J * W_stage1 s hs n =
      ∑ b : Fin n, factorOp (midSplitEquiv s n) b (H_link s hs J) := by
  unfold H_links_all W_stage1
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hfac : ((J : ℝ) : ℂ) • spinDot ((2 * s - 1) * n)
      (tileOuterSite s hs n b ⟨0, by omega⟩) (tileInnerSite s hs n b ⟨0, by omega⟩) =
      factorOp (blockSplitEquiv (2 * s - 1) n) b
        (((J : ℝ) : ℂ) • spinDot (2 * s - 1) (outerEmb s hs ⟨0, by omega⟩) (innerEmb s hs ⟨0, by omega⟩)) := by
    rw [factorOp_blockSplitEquiv_eq_embedOp, embedOp_smul, embedOp_spinDot]; rfl
  rw [hfac, tensorIso_proj_single _ _ (W_tile_isometry s hs), W_tile_conj_link]

lemma H_contact_all_proj_two_stage (s : ℕ) (hs : 2 ≤ s) (n K_tot : ℕ) (W : ℝ)
    (u v : Fin K_tot → Fin n) (pos_u pos_v : Fin K_tot → Fin s)
    (huv : ∀ c : Fin K_tot, u c ≠ v c) :
    (W_stage2 s hs n)ᴴ * ((W_stage1 s hs n)ᴴ * H_contact_all s hs n K_tot W u v pos_u pos_v * W_stage1 s hs n) *
      W_stage2 s hs n = ((lambdaScale s W : ℝ) : ℂ) • H_source n K_tot u v := by
  unfold H_contact_all H_source W_stage1 W_stage2
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : ∀ (Op : ∀ k, Fin k → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
      (A_op : Matrix (TileSym s) (TileSym s) ℂ) (S_half : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ k m (S : Fin k ↪ Fin m) i, embedOp S (Op k i) = Op m (S i)) →
      (∀ i : Fin s, (W_tile s hs)ᴴ * (((2 : ℂ)⁻¹) • Op (2 * s - 1) (outerEmb s hs i)) * W_tile s hs =
        ((s : ℂ)⁻¹) • A_op) →
      (W_log s hs)ᴴ * A_op * W_log s hs = ((((s : ℝ) + 2) / 3 : ℝ) : ℂ) • S_half →
      (tensorIso (midSplitEquiv s n) (bitSplitEquiv n) (W_log s hs))ᴴ *
        ((tensorIso (blockSplitEquiv (2 * s - 1) n) (midSplitEquiv s n) (W_tile s hs))ᴴ *
          ((((2 : ℂ)⁻¹) • Op ((2 * s - 1) * n) (tileOuterSite s hs n (u c) (pos_u c))) *
           (((2 : ℂ)⁻¹) • Op ((2 * s - 1) * n) (tileOuterSite s hs n (v c) (pos_v c)))) *
          tensorIso (blockSplitEquiv (2 * s - 1) n) (midSplitEquiv s n) (W_tile s hs)) *
        tensorIso (midSplitEquiv s n) (bitSplitEquiv n) (W_log s hs) =
        (((alphaScale s) ^ 2 : ℝ) : ℂ) •
          (factorOp (bitSplitEquiv n) (u c) S_half * factorOp (bitSplitEquiv n) (v c) S_half) := by
    intro Op A_op S_half hemb htile hlog
    have hf1 : ((2 : ℂ)⁻¹) • Op ((2 * s - 1) * n) (tileOuterSite s hs n (u c) (pos_u c)) =
        factorOp (blockSplitEquiv (2 * s - 1) n) (u c)
          (((2 : ℂ)⁻¹) • Op (2 * s - 1) (outerEmb s hs (pos_u c))) := by
      rw [factorOp_blockSplitEquiv_eq_embedOp, embedOp_smul, hemb]; rfl
    have hf2 : ((2 : ℂ)⁻¹) • Op ((2 * s - 1) * n) (tileOuterSite s hs n (v c) (pos_v c)) =
        factorOp (blockSplitEquiv (2 * s - 1) n) (v c)
          (((2 : ℂ)⁻¹) • Op (2 * s - 1) (outerEmb s hs (pos_v c))) := by
      rw [factorOp_blockSplitEquiv_eq_embedOp, embedOp_smul, hemb]; rfl
    rw [hf1, hf2,
        tensorIso_proj_pair _ _ (W_tile_isometry s hs) (huv c),
        htile (pos_u c), htile (pos_v c),
        factorOp_smul, factorOp_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        tensorIso_proj_pair _ _ (W_log_isometry s hs) (huv c),
        hlog, factorOp_smul, factorOp_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, smul_smul, smul_smul]
    congr 1
    unfold alphaScale
    push_cast; ring
  have hX := h1 σX (A_X s) spinHalfX (fun _ _ S i => embedOp_σX S i)
    (W_tile_conj_outer_spinX s hs) (W_log_conj_A_X s hs)
  have hY := h1 σY (A_Y s) spinHalfY (fun _ _ S i => embedOp_σY S i)
    (W_tile_conj_outer_spinY s hs) (W_log_conj_A_Y s hs)
  have hZ := h1 σZ (A_Z s) spinHalfZ (fun _ _ S i => embedOp_σZ S i)
    (W_tile_conj_outer_spinZ s hs) (W_log_conj_A_Z s hs)
  rw [spinDot_eq_spin_sum,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      hX, hY, hZ, ← smul_add, ← smul_add, smul_smul, factorOp_bitSplitEquiv_spinDot]
  congr 1
  unfold lambdaScale
  push_cast; ring

lemma opNormBound_H_links_all (s : ℕ) (hs : 2 ≤ s) (n : ℕ) {J : ℝ} (hJ : 0 ≤ J) :
    opNormBound (H_links_all s hs n J) ((3 / 4 : ℝ) * (n : ℝ) * J) := by
  unfold H_links_all
  have hsum := opNormBound_sum (Finset.univ : Finset (Fin n))
    (fun b => ((J : ℝ) : ℂ) • spinDot ((2 * s - 1) * n)
      (tileOuterSite s hs n b ⟨0, by omega⟩) (tileInnerSite s hs n b ⟨0, by omega⟩))
    (fun _ => J * (3 / 4 : ℝ))
    (fun b _ => opNormBound_smul_real_nonneg hJ
      (opNormBound_spinDot ((2 * s - 1) * n) (tileOuterSite_ne_tileInnerSite s hs n b _ _)))
  have hM : (∑ _b : Fin n, J * (3 / 4 : ℝ)) = (3 / 4 : ℝ) * (n : ℝ) * J := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rwa [hM] at hsum

lemma opNormBound_H_contact_all (s : ℕ) (hs : 2 ≤ s) (n K_tot : ℕ) {W : ℝ} (hW : 0 ≤ W)
    (u v : Fin K_tot → Fin n) (pos_u pos_v : Fin K_tot → Fin s)
    (huv : ∀ c : Fin K_tot, u c ≠ v c) :
    opNormBound (H_contact_all s hs n K_tot W u v pos_u pos_v) ((3 / 4 : ℝ) * (K_tot : ℝ) * W) := by
  unfold H_contact_all
  have hsum := opNormBound_sum (Finset.univ : Finset (Fin K_tot))
    (fun c => ((W : ℝ) : ℂ) • spinDot ((2 * s - 1) * n)
      (tileOuterSite s hs n (u c) (pos_u c)) (tileOuterSite s hs n (v c) (pos_v c)))
    (fun _ => W * (3 / 4 : ℝ))
    (fun c _ => opNormBound_smul_real_nonneg hW
      (opNormBound_spinDot ((2 * s - 1) * n) (tileOuterSite_ne_of_tile_ne s hs n (huv c) _ _)))
  have hM : (∑ _c : Fin K_tot, W * (3 / 4 : ℝ)) = (3 / 4 : ℝ) * (K_tot : ℝ) * W := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rwa [hM] at hsum

/-- **Section 3 Main Two-Stage Projection Theorem (`section3_encoding_bound`)**:
    For `n ≥ 1` tiles of path lengths `(s, s - 1)` (`s ≥ 2`), ferromagnetic path couplings
    `F_f ≥ F_min > 0`, antiferromagnetic link strength `J > 0`, and `K_tot` outer-path contacts
    of strength `W > 0` between distinct tiles (`u c ≠ v c`), letting
    `g_1 = F_min / (4 s^4)`, `v_1 = (3/4)(n J + K_tot W)`,
    `g_2 = 3 J / (2 s (s - 1))`, `v_2 = (3/4) K_tot W`,
    `Λ = W ((s + 2) / (3 s))^2`, if `2 v_1 < g_1` and `2 v_2 < g_2`, then:
    `|groundEnergy H_centers - (-∑ F_f / 4 - n J (s + 2) / (4 s)) - Λ * groundEnergy H_source|
      ≤ v_1^2 / (g_1 - 2 v_1) + v_2^2 / (g_2 - 2 v_2)`. -/
theorem section3_encoding_bound
    (s : ℕ) (hs : 2 ≤ s) (n : ℕ) (K_tot : ℕ)
    (F_out : Fin n → Fin (s - 1) → ℝ) (F_in : Fin n → Fin (s - 2) → ℝ)
    (F_min J W : ℝ)
    (hF_min : 0 < F_min)
    (hF_out : ∀ b f, F_min ≤ F_out b f)
    (hF_in : ∀ b f, F_min ≤ F_in b f)
    (hJ : 0 < J) (hW : 0 < W)
    (u v : Fin K_tot → Fin n) (pos_u pos_v : Fin K_tot → Fin s)
    (huv : ∀ c : Fin K_tot, u c ≠ v c)
    (hv1 : 2 * ((3 / 4 : ℝ) * ((n : ℝ) * J + (K_tot : ℝ) * W)) < F_min / (4 * (s : ℝ) ^ 4))
    (hv2 : 2 * ((3 / 4 : ℝ) * ((K_tot : ℝ) * W)) < 3 * J / (2 * (s : ℝ) * ((s : ℝ) - 1))) :
    let g₁ : ℝ := F_min / (4 * (s : ℝ) ^ 4)
    let v₁ : ℝ := (3 / 4 : ℝ) * ((n : ℝ) * J + (K_tot : ℝ) * W)
    let g₂ : ℝ := 3 * J / (2 * (s : ℝ) * ((s : ℝ) - 1))
    let v₂ : ℝ := (3 / 4 : ℝ) * ((K_tot : ℝ) * W)
    |groundEnergy (H_centers s hs n K_tot F_out F_in J W u v pos_u pos_v) -
      (-E_paths_shift s n F_out F_in - (n : ℝ) * J * ((s : ℝ) + 2) / (4 * (s : ℝ))) -
      lambdaScale s W * groundEnergy (H_source n K_tot u v)| ≤
      v₁ ^ 2 / (g₁ - 2 * v₁) + v₂ ^ 2 / (g₂ - 2 * v₂) := by
  intro g₁ v₁ g₂ v₂
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hsm1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hg₁_pos : 0 < g₁ := by dsimp [g₁]; positivity
  have hg₂_pos : 0 < g₂ := by dsimp [g₂]; positivity
  have hd_phys : 0 < 2 ^ ((2 * s - 1) * n) := Nat.two_pow_pos _
  have hd_mid : 0 < midDim s n := midDim_pos hs n
  have hd_log : 0 < 2 ^ n := Nat.two_pow_pos _
  -- Stage 1: Project out the ferromagnetic paths via `W_stage1`
  set H₀₁ := H_paths_all_shift s hs n F_out F_in
  set V₁ := H_links_all s hs n J + H_contact_all s hs n K_tot W u v pos_u pos_v
  have hH₀₁_herm : H₀₁.IsHermitian :=
    isHermitian_sum _ _ fun b _ => embedOp_isHermitian _ (H_tile_path_shift_isHermitian s hs _ _)
  have hLinks_herm : (H_links_all s hs n J).IsHermitian :=
    isHermitian_sum _ _ fun b _ => isHermitian_real_smul J (spinDot_isHermitian _ _ _)
  have hContact_herm : (H_contact_all s hs n K_tot W u v pos_u pos_v).IsHermitian :=
    isHermitian_sum _ _ fun c _ => isHermitian_real_smul W (spinDot_isHermitian _ _ _)
  have hV₁_herm : V₁.IsHermitian := hLinks_herm.add hContact_herm
  have hV₁_norm : opNormBound V₁ v₁ := by
    have hadd := opNormBound_add (opNormBound_H_links_all s hs n hJ.le)
      (opNormBound_H_contact_all s hs n K_tot hW.le u v pos_u pos_v huv)
    have hM : (3 / 4 : ℝ) * (n : ℝ) * J + (3 / 4 : ℝ) * (K_tot : ℝ) * W = v₁ := by dsimp [v₁]; ring
    rwa [hM] at hadd
  have hgap₁ := tensorIso_sum_gap
    (blockSplitEquiv (2 * s - 1) n) (midSplitEquiv s n)
    (fun b => H_tile_path_shift s hs (F_out b) (F_in b))
    (fun b => H_tile_path_shift_isHermitian s hs (F_out b) (F_in b))
    (W_tile_isometry s hs) hg₁_pos.le
    (fun b => H_tile_path_shift_mul_W_tile s hs (F_out b) (F_in b))
    (fun b u => H_tile_path_shift_gap s hs hF_min (hF_out b) (hF_in b) u)
  rw [← H_paths_all_shift_eq_factorOp] at hgap₁
  have hproj₁ := lem_projection_isometry hd_phys hd_mid hH₀₁_herm hV₁_herm
    (W_stage1_isometry s hs n) hgap₁.1 hg₁_pos hV₁_norm hv1 hgap₁.2
  have hshift₁ : H₀₁ + V₁ =
      ((E_paths_shift s n F_out F_in : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) +
      ((1 : ℝ) : ℂ) • H_centers s hs n K_tot F_out F_in J W u v pos_u pos_v := by
    rw [Complex.ofReal_one, one_smul]
    unfold H_centers
    dsimp only [H₀₁, V₁]
    rw [H_paths_all_shift_eq]
    abel
  have hE₁ : groundEnergy (H₀₁ + V₁) =
      E_paths_shift s n F_out F_in +
      groundEnergy (H_centers s hs n K_tot F_out F_in J W u v pos_u pos_v) := by
    rw [hshift₁, groundEnergy_shift_scale hd_phys _ 1 one_pos, one_mul]
  rw [hE₁] at hproj₁
  -- Stage 2: Project out the antiferromagnetic links via `W_stage2`
  set E_link_tot : ℝ := (n : ℝ) * (J * ((s : ℝ) + 2) / (4 * (s : ℝ)))
  set H₀₂ : Matrix (Fin (midDim s n)) (Fin (midDim s n)) ℂ :=
    ∑ b : Fin n, factorOp (midSplitEquiv s n) b (H_link_shift s hs J)
  set V₂ : Matrix (Fin (midDim s n)) (Fin (midDim s n)) ℂ :=
    (W_stage1 s hs n)ᴴ * H_contact_all s hs n K_tot W u v pos_u pos_v * W_stage1 s hs n
  have hH₀₂_herm : H₀₂.IsHermitian :=
    isHermitian_sum _ _ fun b _ => factorOp_isHermitian _ b (H_link_shift_isHermitian s hs J)
  have hV₂_herm : V₂.IsHermitian := isHermitian_conj_iso _ hContact_herm
  have hV₂_norm : opNormBound V₂ v₂ := by
    have h := opNormBound_conj_isometry (W_stage1_isometry s hs n)
      (opNormBound_H_contact_all s hs n K_tot hW.le u v pos_u pos_v huv)
    have hM : (3 / 4 : ℝ) * (K_tot : ℝ) * W = v₂ := by dsimp [v₂]; ring
    rwa [hM] at h
  have hgap₂ := tensorIso_sum_gap
    (midSplitEquiv s n) (bitSplitEquiv n)
    (fun _ => H_link_shift s hs J)
    (fun _ => H_link_shift_isHermitian s hs J)
    (W_log_isometry s hs) hg₂_pos.le
    (fun _ => H_link_shift_mul_W_log s hs J)
    (fun _ u => H_link_shift_gap s hs hJ u)
  have hproj₂ := lem_projection_isometry hd_mid hd_log hH₀₂_herm hV₂_herm
    (W_stage2_isometry s hs n) hgap₂.1 hg₂_pos hV₂_norm hv2 hgap₂.2
  have hmid_eq : H₀₂ + V₂ =
      ((E_link_tot : ℝ) : ℂ) • (1 : Matrix (Fin (midDim s n)) (Fin (midDim s n)) ℂ) +
      ((1 : ℝ) : ℂ) • ((W_stage1 s hs n)ᴴ * V₁ * W_stage1 s hs n) := by
    have hlink_sum : H₀₂ =
        (∑ b : Fin n, factorOp (midSplitEquiv s n) b (H_link s hs J)) +
        ((E_link_tot : ℝ) : ℂ) • (1 : Matrix (Fin (midDim s n)) (Fin (midDim s n)) ℂ) := by
      dsimp only [H₀₂, E_link_tot]
      unfold H_link_shift
      simp_rw [factorOp_add, factorOp_smul, factorOp_one]
      rw [Finset.sum_add_distrib, ← Finset.sum_smul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      push_cast; rfl
    rw [Complex.ofReal_one, one_smul]
    dsimp only [V₁, V₂]
    rw [hlink_sum, Matrix.mul_add, Matrix.add_mul, H_links_all_proj_stage1]
    abel
  have hE₂ : groundEnergy (H₀₂ + V₂) =
      E_link_tot + groundEnergy ((W_stage1 s hs n)ᴴ * V₁ * W_stage1 s hs n) := by
    rw [hmid_eq, groundEnergy_shift_scale hd_mid _ 1 one_pos, one_mul]
  have hE_log : groundEnergy ((W_stage2 s hs n)ᴴ * V₂ * W_stage2 s hs n) =
      lambdaScale s W * groundEnergy (H_source n K_tot u v) := by
    dsimp only [V₂]
    rw [H_contact_all_proj_two_stage s hs n K_tot W u v pos_u pos_v huv]
    have hzero : ((lambdaScale s W : ℝ) : ℂ) • H_source n K_tot u v =
        ((0 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) +
        ((lambdaScale s W : ℝ) : ℂ) • H_source n K_tot u v := by simp
    rw [hzero, groundEnergy_shift_scale hd_log 0 (lambdaScale s W) (lambdaScale_pos (by omega) hW),
        zero_add]
  rw [hE₂, hE_log] at hproj₂
  -- Combine Stage 1 and Stage 2 bounds
  have hElink_eq : E_link_tot = (n : ℝ) * J * ((s : ℝ) + 2) / (4 * (s : ℝ)) := by
    dsimp only [E_link_tot]; ring
  have hnonneg1 : 0 ≤ v₁ ^ 2 / (g₁ - 2 * v₁) := div_nonneg (sq_nonneg _) (sub_nonneg.mpr hv1.le)
  have hnonneg2 : 0 ≤ v₂ ^ 2 / (g₂ - 2 * v₂) := div_nonneg (sq_nonneg _) (sub_nonneg.mpr hv2.le)
  rw [abs_le]
  constructor <;> linarith

/-! ### 3C. Weighted-Edge Source Hamiltonian Corollary -/

/-- Weighted-edge source Hamiltonian `∑_{e : Fin m} k_e • (s_{src_u e} · s_{src_v e})`. -/
def H_source_weighted (n m : ℕ) (src_u src_v : Fin m → Fin n) (k : Fin m → ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ∑ e : Fin m, ((k e : ℝ) : ℂ) • spinDot n (src_u e) (src_v e)

lemma H_source_eq_weighted {n m K_tot : ℕ}
    (src_u src_v : Fin m → Fin n) (k : Fin m → ℕ)
    (edgeOf : Fin K_tot → Fin m)
    (hcount : ∀ e : Fin m, (Finset.univ.filter (fun c : Fin K_tot => edgeOf c = e)).card = k e) :
    H_source n K_tot (fun c => src_u (edgeOf c)) (fun c => src_v (edgeOf c)) =
      H_source_weighted n m src_u src_v k := by
  unfold H_source H_source_weighted
  rw [← Finset.sum_fiberwise_of_maps_to (g := edgeOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hcongr : ∑ c ∈ Finset.univ.filter (fun c => edgeOf c = e),
      spinDot n (src_u (edgeOf c)) (src_v (edgeOf c)) =
      ∑ _c ∈ Finset.univ.filter (fun c => edgeOf c = e), spinDot n (src_u e) (src_v e) :=
    Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
  rw [hcongr, Finset.sum_const, hcount e]
  ext r c; simp [Matrix.smul_apply, smul_eq_mul]

/-- Weighted-edge specialization of `section3_encoding_bound`: `k_e` contacts per source edge `e`
    implement `Λ • H_source_weighted` with `Λ = W * ((s + 2) / (3 s))^2 ≥ W / 9`. -/
theorem section3_encoding_bound_weighted
    (s : ℕ) (hs : 2 ≤ s) (n : ℕ) (m K_tot : ℕ)
    (F_out : Fin n → Fin (s - 1) → ℝ) (F_in : Fin n → Fin (s - 2) → ℝ)
    (F_min J W : ℝ)
    (hF_min : 0 < F_min)
    (hF_out : ∀ b f, F_min ≤ F_out b f)
    (hF_in : ∀ b f, F_min ≤ F_in b f)
    (hJ : 0 < J) (hW : 0 < W)
    (src_u src_v : Fin m → Fin n) (hsrc : ∀ e : Fin m, src_u e ≠ src_v e)
    (k : Fin m → ℕ) (edgeOf : Fin K_tot → Fin m)
    (hcount : ∀ e : Fin m, (Finset.univ.filter (fun c : Fin K_tot => edgeOf c = e)).card = k e)
    (pos_u pos_v : Fin K_tot → Fin s)
    (hv1 : 2 * ((3 / 4 : ℝ) * ((n : ℝ) * J + (K_tot : ℝ) * W)) < F_min / (4 * (s : ℝ) ^ 4))
    (hv2 : 2 * ((3 / 4 : ℝ) * ((K_tot : ℝ) * W)) < 3 * J / (2 * (s : ℝ) * ((s : ℝ) - 1))) :
    let g₁ : ℝ := F_min / (4 * (s : ℝ) ^ 4)
    let v₁ : ℝ := (3 / 4 : ℝ) * ((n : ℝ) * J + (K_tot : ℝ) * W)
    let g₂ : ℝ := 3 * J / (2 * (s : ℝ) * ((s : ℝ) - 1))
    let v₂ : ℝ := (3 / 4 : ℝ) * ((K_tot : ℝ) * W)
    |groundEnergy (H_centers s hs n K_tot F_out F_in J W
        (fun c => src_u (edgeOf c)) (fun c => src_v (edgeOf c)) pos_u pos_v) -
      (-E_paths_shift s n F_out F_in - (n : ℝ) * J * ((s : ℝ) + 2) / (4 * (s : ℝ))) -
      lambdaScale s W * groundEnergy (H_source_weighted n m src_u src_v k)| ≤
      v₁ ^ 2 / (g₁ - 2 * v₁) + v₂ ^ 2 / (g₂ - 2 * v₂) := by
  rw [← H_source_eq_weighted src_u src_v k edgeOf hcount]
  exact section3_encoding_bound s hs n K_tot F_out F_in F_min J W
    hF_min hF_out hF_in hJ hW
    (fun c => src_u (edgeOf c)) (fun c => src_v (edgeOf c)) pos_u pos_v
    (fun c => hsrc (edgeOf c)) hv1 hv2

/-! ### 3D. Decision Threshold Soundness -/

/-- **Decision Threshold Soundness Lemma (`section3_decision_thresholds`)**:
    Suppose `Λ > 0`, `|E(H) - z' - Λ * E(H_*)| ≤ Λ / 8`, `b_* - a_* ≥ 1`, and rational thresholds
    `a_hat, b_hat` approximate `z' + Λ * (a_* + 1/4)` and `z' + Λ * (b_* - 1/4)` within `Λ / 16`.
    Then:
    1. YES (`E(H_*) ≤ a_*`) implies `E(H) ≤ a_hat - Λ / 16` (and `4 * E(H) ≤ 4 * a_hat - Λ / 4`),
    2. NO (`b_* ≤ E(H_*)`) implies `b_hat + Λ / 16 ≤ E(H)` (and `4 * b_hat + Λ / 4 ≤ 4 * E(H)`),
    3. Threshold gap: `3 * Λ / 8 ≤ b_hat - a_hat` (and `3 * Λ / 2 ≤ 4 * b_hat - 4 * a_hat`). -/
theorem section3_decision_thresholds
    {Λ z' E_H E_src a_src b_src a_hat b_hat : ℝ}
    (hΛ : 0 < Λ)
    (herr : |E_H - z' - Λ * E_src| ≤ Λ / 8)
    (hgap_src : 1 ≤ b_src - a_src)
    (ha_hat : |a_hat - (z' + Λ * (a_src + 1 / 4))| ≤ Λ / 16)
    (hb_hat : |b_hat - (z' + Λ * (b_src - 1 / 4))| ≤ Λ / 16) :
    (E_src ≤ a_src → E_H ≤ a_hat - Λ / 16 ∧ 4 * E_H ≤ 4 * a_hat - Λ / 4) ∧
    (b_src ≤ E_src → b_hat + Λ / 16 ≤ E_H ∧ 4 * b_hat + Λ / 4 ≤ 4 * E_H) ∧
    (3 * Λ / 8 ≤ b_hat - a_hat ∧ 3 * Λ / 2 ≤ 4 * b_hat - 4 * a_hat) := by
  have he := abs_le.mp herr
  have ha := abs_le.mp ha_hat
  have hb := abs_le.mp hb_hat
  refine ⟨fun hYES => ?_, fun hNO => ?_, ?_⟩
  · have h1 : Λ * E_src ≤ Λ * a_src := mul_le_mul_of_nonneg_left hYES hΛ.le
    constructor <;> linarith
  · have h1 : Λ * b_src ≤ Λ * E_src := mul_le_mul_of_nonneg_left hNO hΛ.le
    constructor <;> linarith
  · have h1 : Λ * 1 ≤ Λ * (b_src - a_src) := mul_le_mul_of_nonneg_left hgap_src hΛ.le
    constructor <;> linarith

end

end QMC.DiamondWires.PathEncoding
