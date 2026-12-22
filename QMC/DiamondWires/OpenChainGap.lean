import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import QMC.DiamondWires.SpinCell
import QMC.DiamondWires.MatrixAnalysis
import QMC.DiamondWires.ChainDefs
import QMC.Preconditions.LiebMattisFull

/-!
# Spatial Transfer Matrix, Doubling Bootstrap & Uniform Open-Chain Spectral Gap

Formalizes Step 2 of Section 4.2 and Sections A.2–A.3 of Appendix A (`sec:boot`) of
the paper:

1. **Spatial Trotter transfer matrix `T_t^{(s)}`** (`transferMatC`, `transferMat`):
   Real symmetric `4^s × 4^s` transfer matrix on `HistIdx s := Fin s → Fin 4`, exact
   open-chain and ring contraction identities (`transferMat_pow_freeHist`, `transferMat_pow_trace`),
   and the Trotter product formula limit as `s → ∞` (`tendsto_transferMat_pow_freeHist`,
   `tendsto_transferMat_pow_trace`).
2. **Limiting transfer spectral norm `transferLambda t`** (`transferNorm`, `transferLambda`):
   Existence and uniqueness of `lim_{s → ∞} ‖T_t^{(s)}‖ = λ_t > 0`, submultiplicativity
   `λ_{2t} ≤ λ_t^2`, partition function moment bounds, and limit eigenbasis inequalities.
3. **Doubling bootstrap (`doubling_bootstrap`, Appendix A.2, `eq:square-boot`)**:
   Parameterized by any `BaseTraceHyp` (`x₀ ∈ (0, 1)`), proving for all `j : ℕ`, `n = 4 · 2^j`,
   `t = 3 n`, `x = x₀^{2^j}`:
   `λ_{2t}^n / Z_n(t)^2 ≥ 1 - x^2 / 16` and `Y_n(2t) / (Y_{n/2}(t)^2 Z_n(t)) ≥ 1 - x / 16`.
4. **Every wire length & uniform open-chain spectral gap (`uniform_open_chain_gap`, Appendix A.3)**:
   Uniqueness of the singlet ground state (`0 < openChainGap m`) for every `m ≥ 1` via
   bipartite Marshall-sign Perron–Frobenius and `su(2)` ladder operators; extension to all
   `m ≥ 4`; uniform spectral gap `∃ g > 0, ∀ m ≥ 1, g ≤ openChainGap m`; and exported
   finite-`s` leading-eigenvalue gap bounds for `TransferBuffer.lean`.
-/

namespace QMC.DiamondWires.OpenChainGap

open Matrix BigOperators Finset Filter Topology
open scoped Kronecker
open QMC.DiamondWires QMC.Preconditions.LiebMattisFull

noncomputable section

/-! ## Section 1: Ordered Products, Chain Kronecker Products & Spatial Transfer Matrix -/

/-- Ordered product `f 0 * f 1 * ... * f (s - 1)` in a monoid. -/
def finProd {α : Type*} [Monoid α] {s : ℕ} (f : Fin s → α) : α :=
  ((List.finRange s).map f).prod

lemma finProd_zero {α : Type*} [Monoid α] (f : Fin 0 → α) : finProd f = 1 := by
  simp [finProd]

lemma finProd_succ {α : Type*} [Monoid α] {s : ℕ} (f : Fin (s + 1) → α) :
    finProd f = f 0 * finProd (fun i : Fin s => f i.succ) := by
  simp only [finProd, List.finRange_succ, List.map_cons, List.map_map, List.prod_cons,
    Function.comp_def]

lemma finProd_const {α : Type*} [Monoid α] (s : ℕ) (x : α) :
    finProd (fun _ : Fin s => x) = x ^ s := by
  induction s with
  | zero => simp [finProd_zero]
  | succ s ih => rw [finProd_succ, ih, pow_succ']

lemma finProd_congr {α : Type*} [Monoid α] {s : ℕ} {f g : Fin s → α} (h : ∀ i, f i = g i) :
    finProd f = finProd g := by
  unfold finProd
  congr 1
  exact List.map_congr_left fun i _ => h i

lemma finProd_conj {α : Type*} [Monoid α] {s : ℕ} (U V : α)
    (hUV : U * V = 1) (hVU : V * U = 1) (f : Fin s → α) :
    U * finProd f * V = finProd (fun i => U * f i * V) := by
  induction s with
  | zero => simp [finProd_zero, hUV]
  | succ s ih =>
    rw [finProd_succ, finProd_succ, ← ih (fun i => f i.succ)]
    calc U * (f 0 * finProd (fun i : Fin s => f i.succ)) * V
        = U * f 0 * 1 * finProd (fun i : Fin s => f i.succ) * V := by simp [mul_assoc]
      _ = U * f 0 * (V * U) * finProd (fun i : Fin s => f i.succ) * V := by rw [hVU]
      _ = (U * f 0 * V) * (U * finProd (fun i : Fin s => f i.succ) * V) := by simp [mul_assoc]

lemma sum_finProd {κ M : Type*} [Fintype κ] [Semiring M] :
    ∀ {s : ℕ} (F : Fin s → κ → M),
      ∑ u : Fin s → κ, finProd (fun ℓ => F ℓ (u ℓ)) = finProd (fun ℓ => ∑ a : κ, F ℓ a)
  | 0, F => by
    have : Unique (Fin 0 → κ) := inferInstance
    rw [Fintype.sum_unique, finProd_zero, finProd_zero]
  | s + 1, F => by
    let e : (Fin (s + 1) → κ) ≃ κ × (Fin s → κ) :=
      { toFun := fun u => (u 0, fun i => u i.succ)
        invFun := fun p => Fin.cases p.1 p.2
        left_inv := fun u => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, v⟩ => by
          ext
          · simp
          · simp }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp only [e, Equiv.coe_fn_symm_mk, finProd_succ, Fin.cases_zero, Fin.cases_succ]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_finProd (fun ℓ a => F ℓ.succ a)]

/-- Matrix-valued Kronecker product over an `m`-cell chain `ChainIdx m = Fin m → CellIdx`. -/
def chainKron (m : ℕ) (M : Fin m → Matrix CellIdx CellIdx ℂ) :
    Matrix (ChainIdx m) (ChainIdx m) ℂ :=
  Matrix.of fun r c => ∏ i : Fin m, M i (r i) (c i)

lemma chainKron_one (m : ℕ) :
    chainKron m (fun _ => (1 : Matrix CellIdx CellIdx ℂ)) = 1 := by
  ext r c
  simp only [chainKron, Matrix.of_apply, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc; simp
  · rw [ite_eq_right hrc]
    obtain ⟨i, hi⟩ : ∃ i : Fin m, r i ≠ c i := by
      by_contra hall; push Not at hall; exact hrc (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

lemma chainKron_mul (m : ℕ) (M N : Fin m → Matrix CellIdx CellIdx ℂ) :
    chainKron m M * chainKron m N = chainKron m (fun i => M i * N i) := by
  ext r c
  simp only [Matrix.mul_apply, chainKron, Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => M i (r i) x * N i x (c i))).symm

lemma chainKron_trace (m : ℕ) (M : Fin m → Matrix CellIdx CellIdx ℂ) :
    (chainKron m M).trace = ∏ i : Fin m, (M i).trace := by
  simp only [Matrix.trace, Matrix.diag, chainKron, Matrix.of_apply]
  exact (Fintype.prod_sum (fun i x => M i x x)).symm

lemma chainKron_conjTranspose (m : ℕ) (M : Fin m → Matrix CellIdx CellIdx ℂ) :
    (chainKron m M)ᴴ = chainKron m (fun i => (M i)ᴴ) := by
  ext r c
  simp only [conjTranspose_apply, chainKron, Matrix.of_apply, star_prod]

lemma chainKron_finProd (m : ℕ) :
    ∀ {s : ℕ} (F : Fin s → Fin m → Matrix CellIdx CellIdx ℂ),
      finProd (fun ℓ => chainKron m (F ℓ)) = chainKron m (fun i => finProd (fun ℓ => F ℓ i))
  | 0, F => by
    simp only [finProd_zero, chainKron_one]
  | s + 1, F => by
    simp only [finProd_succ]
    rw [chainKron_finProd m (fun ℓ => F ℓ.succ), chainKron_mul]

lemma cellOpAt_eq_chainKron (m : ℕ) (i : Fin m) (A : Matrix CellIdx CellIdx ℂ) :
    cellOpAt m i A = chainKron m (Function.update (fun _ => 1) i A) := by
  ext r c
  simp only [cellOpAt, chainKron, Matrix.of_apply]
  by_cases hall : ∀ j : Fin m, j ≠ i → r j = c j
  · rw [ite_eq_left hall]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [Function.update, hji, Matrix.one_apply, hall j hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨j, hji, hne⟩ := hall
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [Function.update, hji, hne]

/-! ### History Index, Tip Operators, and Transfer Matrix -/

/-- Trotter history index of length `s` (`4^s` configurations). -/
abbrev HistIdx (s : ℕ) := Fin s → Fin 4

/-- Free-end all-zero history `f_s`. -/
def freeHist (s : ℕ) : HistIdx s := fun _ => 0

/-- Single-cell imaginary-time propagator `G(τ) = exp(-τ cellHam)`. -/
def cellProp (τ : ℝ) : Matrix CellIdx CellIdx ℂ :=
  hermExp cellHam_isHermitian τ

/-- Left-tip expansion operator `A_0 = 1`, `A_α(a) = i √τ a^α` (`α = 1, 2, 3`). -/
def leftTipA (τ : ℝ) : Fin 4 → Matrix CellIdx CellIdx ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • leftTipOp 0
  | ⟨2, _⟩ => (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • leftTipOp 1
  | ⟨3, _⟩ => (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • leftTipOp 2

/-- Right-tip expansion operator `A_0 = 1`, `A_α(b) = i √τ b^α` (`α = 1, 2, 3`). -/
def rightTipA (τ : ℝ) : Fin 4 → Matrix CellIdx CellIdx ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • rightTipOp 0
  | ⟨2, _⟩ => (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • rightTipOp 1
  | ⟨3, _⟩ => (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • rightTipOp 2

lemma rightTipA_comm_leftTipA (τ : ℝ) (α β : Fin 4) :
    rightTipA τ α * leftTipA τ β = leftTipA τ β * rightTipA τ α := by
  fin_cases α <;> fin_cases β <;>
    simp [rightTipA, leftTipA, rightTipOp_comm_leftTipOp]

lemma sum_connector_tipA (m : ℕ) (i j : Fin m) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ α : Fin 4, cellOpAt m i (rightTipA τ α) * cellOpAt m j (leftTipA τ α) =
      (1 : Matrix (ChainIdx m) (ChainIdx m) ℂ) - (τ : ℂ) • chainConnector m i j := by
  have hsq : (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) * (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) =
      -(τ : ℂ) := by
    have hr : ((Real.sqrt τ : ℝ) : ℂ) * ((Real.sqrt τ : ℝ) : ℂ) = (τ : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hτ]
    calc (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) * (Complex.I * ((Real.sqrt τ : ℝ) : ℂ))
        = (Complex.I * Complex.I) * (((Real.sqrt τ : ℝ) : ℂ) * ((Real.sqrt τ : ℝ) : ℂ)) := by ring
      _ = (-1) * (τ : ℂ) := by rw [Complex.I_mul_I, hr]
      _ = -(τ : ℂ) := by ring
  have hsmul : ∀ (k : Fin m) (c : ℂ) (M : Matrix CellIdx CellIdx ℂ),
      cellOpAt m k (c • M) = c • cellOpAt m k M := by
    intro k c M; ext r c'; simp only [cellOpAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, leftTipA, rightTipA, chainConnector,
    cellOpAt_one, Matrix.one_mul, hsmul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  ext r c
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Complex spatial transfer matrix `(T_t^{(s)})_{u,v} = Tr(∏_{ℓ=0}^{s-1} [G(t/s) A_{u_ℓ}(a) A_{v_ℓ}(b)])`. -/
def transferMatC (s : ℕ) (t : ℝ) : Matrix (HistIdx s) (HistIdx s) ℂ :=
  let τ := t / (s : ℝ)
  Matrix.of fun u v =>
    (finProd (fun ℓ : Fin s => cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ))).trace

/-! ### Symmetry of `transferMatC` via Tip-Exchange Involution -/

/-- Tip-exchange involution `(a, D, b) ↦ (b, D, a)` on `CellIdx`. -/
def tipSwapEquiv : CellIdx ≃ CellIdx where
  toFun := fun x => (x.2.2, x.2.1, x.1)
  invFun := fun x => (x.2.2, x.2.1, x.1)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

/-- Permutation matrix implementing tip exchange on `CellIdx`. -/
def tipSwapMat : Matrix CellIdx CellIdx ℂ :=
  Matrix.of fun r c => if c = tipSwapEquiv r then 1 else 0

lemma tipSwapMat_mul_self : tipSwapMat * tipSwapMat = 1 := by
  ext r c
  simp only [Matrix.mul_apply, tipSwapMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (tipSwapEquiv r)]
  · simp only [↓reduceIte, one_mul]
    have hinv : tipSwapEquiv (tipSwapEquiv r) = r := by rcases r with ⟨_, _, _⟩; rfl
    rw [hinv]
    by_cases hrc : r = c <;> simp [hrc, eq_comm]
  · intro k _ hk; rw [ite_eq_right hk, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma tipSwapMat_conj_kron (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ)
    (C : Matrix (Fin 2) (Fin 2) ℂ) :
    tipSwapMat * (A ⊗ₖ (B ⊗ₖ C)) * tipSwapMat = C ⊗ₖ (B ⊗ₖ A) := by
  ext ⟨a, d, b⟩ ⟨a', d', b'⟩
  simp only [Matrix.mul_apply, tipSwapMat, Matrix.of_apply, Matrix.kroneckerMap_apply]
  rw [Finset.sum_eq_single (tipSwapEquiv (a', d', b'))]
  · have h1 : (a', d', b') = tipSwapEquiv (tipSwapEquiv (a', d', b')) := rfl
    rw [ite_eq_left h1, mul_one]
    rw [Finset.sum_eq_single (tipSwapEquiv (a, d, b))]
    · simp only [↓reduceIte, one_mul, tipSwapEquiv, Equiv.coe_fn_mk]; ring
    · intro k _ hk; rw [ite_eq_right hk, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    have hk' : (a', d', b') ≠ tipSwapEquiv k := by
      intro h; apply hk; rw [h]; rcases k with ⟨_, _, _⟩; rfl
    rw [ite_eq_right hk', mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma tipSwapMat_conj_cellHam : tipSwapMat * cellHam * tipSwapMat = cellHam := by
  unfold cellHam
  simp only [Matrix.mul_add, Matrix.add_mul, tipSwapMat_conj_kron]
  abel

lemma tipSwapMat_comm_cellProp (τ : ℝ) : tipSwapMat * cellProp τ = cellProp τ * tipSwapMat := by
  have hcomm : tipSwapMat * cellHam = cellHam * tipSwapMat := by
    calc tipSwapMat * cellHam = tipSwapMat * cellHam * (tipSwapMat * tipSwapMat) := by
          rw [tipSwapMat_mul_self, Matrix.mul_one]
      _ = (tipSwapMat * cellHam * tipSwapMat) * tipSwapMat := by rw [← Matrix.mul_assoc]
      _ = cellHam * tipSwapMat := by rw [tipSwapMat_conj_cellHam]
  unfold cellProp hermExp
  exact hermFunGen_commute cellHam_isHermitian _ hcomm

lemma tipSwapMat_conj_cellProp (τ : ℝ) : tipSwapMat * cellProp τ * tipSwapMat = cellProp τ := by
  rw [tipSwapMat_comm_cellProp, Matrix.mul_assoc, tipSwapMat_mul_self, Matrix.mul_one]

lemma tipSwapMat_conj_leftTipOp (α : Fin 3) :
    tipSwapMat * leftTipOp α * tipSwapMat = rightTipOp α :=
  tipSwapMat_conj_kron _ _ _

lemma tipSwapMat_conj_rightTipOp (α : Fin 3) :
    tipSwapMat * rightTipOp α * tipSwapMat = leftTipOp α :=
  tipSwapMat_conj_kron _ _ _

lemma tipSwapMat_conj_leftTipA (τ : ℝ) (α : Fin 4) :
    tipSwapMat * leftTipA τ α * tipSwapMat = rightTipA τ α := by
  fin_cases α
  · simp [leftTipA, rightTipA, tipSwapMat_mul_self]
  · simp [leftTipA, rightTipA, tipSwapMat_conj_leftTipOp]
  · simp [leftTipA, rightTipA, tipSwapMat_conj_leftTipOp]
  · simp [leftTipA, rightTipA, tipSwapMat_conj_leftTipOp]

lemma tipSwapMat_conj_rightTipA (τ : ℝ) (α : Fin 4) :
    tipSwapMat * rightTipA τ α * tipSwapMat = leftTipA τ α := by
  fin_cases α
  · simp [leftTipA, rightTipA, tipSwapMat_mul_self]
  · simp [leftTipA, rightTipA, tipSwapMat_conj_rightTipOp]
  · simp [leftTipA, rightTipA, tipSwapMat_conj_rightTipOp]
  · simp [leftTipA, rightTipA, tipSwapMat_conj_rightTipOp]

theorem transferMatC_transpose (s : ℕ) (t : ℝ) :
    (transferMatC s t)ᵀ = transferMatC s t := by
  ext u v
  simp only [Matrix.transpose_apply, transferMatC, Matrix.of_apply]
  set τ := t / (s : ℝ)
  have hstep : ∀ ℓ : Fin s,
      tipSwapMat * (cellProp τ * leftTipA τ (v ℓ) * rightTipA τ (u ℓ)) * tipSwapMat =
      cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ) := fun ℓ => by
    have hS : tipSwapMat * tipSwapMat = 1 := tipSwapMat_mul_self
    calc tipSwapMat * (cellProp τ * leftTipA τ (v ℓ) * rightTipA τ (u ℓ)) * tipSwapMat
        = (tipSwapMat * cellProp τ * tipSwapMat) *
          (tipSwapMat * leftTipA τ (v ℓ) * tipSwapMat) *
          (tipSwapMat * rightTipA τ (u ℓ) * tipSwapMat) := by
            calc tipSwapMat * (cellProp τ * leftTipA τ (v ℓ) * rightTipA τ (u ℓ)) * tipSwapMat
                = tipSwapMat * cellProp τ * 1 * leftTipA τ (v ℓ) * 1 * rightTipA τ (u ℓ) * tipSwapMat := by
                    simp [Matrix.mul_assoc]
              _ = tipSwapMat * cellProp τ * (tipSwapMat * tipSwapMat) * leftTipA τ (v ℓ) *
                    (tipSwapMat * tipSwapMat) * rightTipA τ (u ℓ) * tipSwapMat := by rw [hS]
              _ = _ := by simp [Matrix.mul_assoc]
      _ = cellProp τ * rightTipA τ (v ℓ) * leftTipA τ (u ℓ) := by
            rw [tipSwapMat_conj_cellProp, tipSwapMat_conj_leftTipA, tipSwapMat_conj_rightTipA]
      _ = cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ) := by
            rw [Matrix.mul_assoc, rightTipA_comm_leftTipA, ← Matrix.mul_assoc]
  have hprod : tipSwapMat * finProd (fun ℓ => cellProp τ * leftTipA τ (v ℓ) * rightTipA τ (u ℓ)) *
      tipSwapMat = finProd (fun ℓ => cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ)) := by
    rw [finProd_conj tipSwapMat tipSwapMat tipSwapMat_mul_self tipSwapMat_mul_self]
    exact finProd_congr hstep
  rw [← hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, tipSwapMat_mul_self, Matrix.one_mul]

/-! ### Reality of `transferMatC` via Time-Reversal Conjugation -/

/-- Spin-1/2 time-reversal matrix `iY = !![0, 1; -1, 0]`. -/
def trHalfMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- Spin-1 time-reversal matrix `R₁ = !![0, 0, 1; 0, -1, 0; 1, 0, 0]`. -/
def trOneMat : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, -1, 0; 1, 0, 0]

/-- Cell time-reversal unitary `U_TR = (iY) ⊗ R₁ ⊗ (iY)`. -/
def trCellMat : Matrix CellIdx CellIdx ℂ := trHalfMat ⊗ₖ (trOneMat ⊗ₖ trHalfMat)

private lemma trHalfMat_mul_conjTranspose : trHalfMat * trHalfMatᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [trHalfMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma trHalfMat_conjTranspose_mul : trHalfMatᴴ * trHalfMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [trHalfMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma trOneMat_mul_conjTranspose : trOneMat * trOneMatᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [trOneMat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma trOneMat_conjTranspose_mul : trOneMatᴴ * trOneMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [trOneMat, Matrix.mul_apply, Fin.sum_univ_three]

lemma trCellMat_mul_conjTranspose : trCellMat * trCellMatᴴ = 1 := by
  unfold trCellMat
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    trHalfMat_mul_conjTranspose, trOneMat_mul_conjTranspose,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one]

lemma trCellMat_conjTranspose_mul : trCellMatᴴ * trCellMat = 1 := by
  unfold trCellMat
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    trHalfMat_conjTranspose_mul, trOneMat_conjTranspose_mul,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one]

private lemma trHalfMat_conj_spinHalf (α : Fin 3) :
    trHalfMat * (spinHalfComp α).map (starRingEnd ℂ) * trHalfMatᴴ = -spinHalfComp α := by
  fin_cases α <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [trHalfMat, spinHalfComp, spinHalfX, spinHalfY, spinHalfZ, Matrix.mul_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat])

private lemma trOneMat_conj_spin1X :
    trOneMat * spin1X.map (starRingEnd ℂ) * trOneMatᴴ = -spin1X := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [trOneMat, spin1X, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

private lemma trOneMat_conj_spin1Y :
    trOneMat * spin1Y.map (starRingEnd ℂ) * trOneMatᴴ = -spin1Y := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [trOneMat, spin1Y, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

private lemma trOneMat_conj_spin1Z :
    trOneMat * spin1Z.map (starRingEnd ℂ) * trOneMatᴴ = -spin1Z := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [trOneMat, spin1Z, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

private lemma map_star_kronecker {ι₁ ι₂ κ₁ κ₂ : Type*}
    (A : Matrix ι₁ κ₁ ℂ) (B : Matrix ι₂ κ₂ ℂ) :
    (A ⊗ₖ B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) ⊗ₖ B.map (starRingEnd ℂ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

private lemma map_star_mul {ι κ μ : Type*} [Fintype κ]
    (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_star_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℂ).map (starRingEnd ℂ) = 1 := by
  ext i j; simp [Matrix.one_apply]

private lemma map_star_add {ι κ : Type*} (A B : Matrix ι κ ℂ) :
    (A + B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) + B.map (starRingEnd ℂ) := by
  ext i j; simp

private lemma map_star_smul {ι κ : Type*} (c : ℂ) (A : Matrix ι κ ℂ) :
    (c • A).map (starRingEnd ℂ) = star c • A.map (starRingEnd ℂ) := by
  ext i j; simp

private lemma map_star_conjTranspose {ι κ : Type*} (A : Matrix ι κ ℂ) :
    Aᴴ.map (starRingEnd ℂ) = (A.map (starRingEnd ℂ))ᴴ := by
  ext i j; simp

private lemma map_star_finProd {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (f : Fin s → Matrix ι ι ℂ) :
    (finProd f).map (starRingEnd ℂ) = finProd (fun ℓ => (f ℓ).map (starRingEnd ℂ)) := by
  induction s with
  | zero => simp [finProd_zero]
  | succ s ih => rw [finProd_succ, finProd_succ, map_star_mul, ih]

private lemma trCellMat_conj_kron (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ)
    (C : Matrix (Fin 2) (Fin 2) ℂ) :
    trCellMat * (A ⊗ₖ (B ⊗ₖ C)).map (starRingEnd ℂ) * trCellMatᴴ =
      (trHalfMat * A.map (starRingEnd ℂ) * trHalfMatᴴ) ⊗ₖ
        ((trOneMat * B.map (starRingEnd ℂ) * trOneMatᴴ) ⊗ₖ
          (trHalfMat * C.map (starRingEnd ℂ) * trHalfMatᴴ)) := by
  unfold trCellMat
  rw [map_star_kronecker, map_star_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

lemma trCellMat_conj_cellHam :
    trCellMat * cellHam.map (starRingEnd ℂ) * trCellMatᴴ = cellHam := by
  have h1 : trHalfMat * (1 : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) * trHalfMatᴴ = 1 := by
    rw [map_star_one, Matrix.mul_one, trHalfMat_mul_conjTranspose]
  unfold cellHam
  simp only [map_star_add, Matrix.mul_add, Matrix.add_mul, trCellMat_conj_kron, h1]
  have hX := trHalfMat_conj_spinHalf 0
  have hY := trHalfMat_conj_spinHalf 1
  have hZ := trHalfMat_conj_spinHalf 2
  simp only [spinHalfComp] at hX hY hZ
  rw [hX, hY, hZ, trOneMat_conj_spin1X, trOneMat_conj_spin1Y, trOneMat_conj_spin1Z]
  ext ⟨a, d, b⟩ ⟨a', d', b'⟩
  simp [Matrix.kroneckerMap_apply]

/-- Functional calculus `hermFunGen` is independent of the choice of diagonalizing unitary. -/
lemma hermFunGen_eq_of_unitary_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {V : Matrix ι ι ℂ}
    (hV1 : V * Vᴴ = 1) (hV2 : Vᴴ * V = 1)
    (hdiag : V * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Vᴴ = A)
    (f : ℝ → ℝ) :
    V * Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * Vᴴ = hermFunGen hA f := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  set D : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))
  set Df : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ))
  set W : Matrix ι ι ℂ := Uᴴ * V
  have hW1 : W * Wᴴ = 1 := by
    calc Uᴴ * V * (Uᴴ * V)ᴴ = Uᴴ * (V * Vᴴ) * U := by
          rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp [Matrix.mul_assoc]
      _ = Uᴴ * U := by rw [hV1, Matrix.mul_one]
      _ = 1 := hU2
  have hWD : W * D = D * W := by
    have hUDU : U * D * Uᴴ = A := (herm_spectral_decomp hA).symm
    calc W * D = Uᴴ * (V * D * (Vᴴ * V)) := by simp [W, hV2, Matrix.mul_assoc]
      _ = Uᴴ * (V * D * Vᴴ) * V := by simp [Matrix.mul_assoc]
      _ = Uᴴ * (U * D * Uᴴ) * V := by rw [hdiag, hUDU]
      _ = (Uᴴ * U) * D * (Uᴴ * V) := by simp [Matrix.mul_assoc]
      _ = D * W := by rw [hU2, Matrix.one_mul]
  have hWDf : W * Df = Df * W := by
    ext i j
    have hij := congr_fun (congr_fun hWD i) j
    simp only [D, Df, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij ⊢
    by_cases heig : hA.eigenvalues i = hA.eigenvalues j
    · rw [heig, mul_comm]
    · have hne : ((hA.eigenvalues j : ℝ) : ℂ) - ((hA.eigenvalues i : ℝ) : ℂ) ≠ 0 := by
        intro hzero; apply heig; exact_mod_cast (sub_eq_zero.mp hzero).symm
      have hW0 : W i j = 0 :=
        (mul_eq_zero.mp (by linear_combination hij)).resolve_right hne
      simp [hW0]
  have hUW : U * W = V := by
    calc U * (Uᴴ * V) = (U * Uᴴ) * V := by rw [Matrix.mul_assoc]
      _ = V := by rw [hU1, Matrix.one_mul]
  unfold hermFunGen
  calc V * Df * Vᴴ = (U * W) * Df * (U * W)ᴴ := by rw [hUW]
    _ = U * (W * Df) * Wᴴ * Uᴴ := by rw [conjTranspose_mul]; simp [Matrix.mul_assoc]
    _ = U * (Df * W) * Wᴴ * Uᴴ := by rw [hWDf]
    _ = U * Df * (W * Wᴴ) * Uᴴ := by simp [Matrix.mul_assoc]
    _ = U * Df * Uᴴ := by rw [hW1, Matrix.mul_one]

/-- Conjugation of `hermFunGen` under anti-unitary symmetry `T * A.map star * Tᴴ = A`. -/
lemma hermFunGen_conj_antiunitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A T : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hT1 : T * Tᴴ = 1) (hT2 : Tᴴ * T = 1)
    (hconj : T * A.map (starRingEnd ℂ) * Tᴴ = A) (f : ℝ → ℝ) :
    T * (hermFunGen hA f).map (starRingEnd ℂ) * Tᴴ = hermFunGen hA f := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  set V : Matrix ι ι ℂ := T * U.map (starRingEnd ℂ)
  have hV1 : V * Vᴴ = 1 := by
    calc V * Vᴴ = T * (U.map (starRingEnd ℂ) * (U.map (starRingEnd ℂ))ᴴ) * Tᴴ := by
          dsimp only [V]; rw [conjTranspose_mul]; simp [Matrix.mul_assoc]
      _ = T * (U * Uᴴ).map (starRingEnd ℂ) * Tᴴ := by
          rw [← map_star_conjTranspose, ← map_star_mul]
      _ = T * Tᴴ := by rw [hU1, map_star_one, Matrix.mul_one]
      _ = 1 := hT1
  have hV2 : Vᴴ * V = 1 := by
    calc Vᴴ * V = (U.map (starRingEnd ℂ))ᴴ * (Tᴴ * T) * U.map (starRingEnd ℂ) := by
          dsimp only [V]; rw [conjTranspose_mul]; simp [Matrix.mul_assoc]
      _ = (Uᴴ * U).map (starRingEnd ℂ) := by
          rw [hT2, Matrix.mul_one, ← map_star_conjTranspose, ← map_star_mul]
      _ = 1 := by rw [hU2, map_star_one]
  have hmap_diag : ∀ d : ι → ℝ,
      (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ))).map (starRingEnd ℂ) =
      Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) := by
    intro d; ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp
  have hVdiag : V * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Vᴴ = A := by
    calc V * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Vᴴ
        = T * (U * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) *
            Uᴴ).map (starRingEnd ℂ) * Tᴴ := by
            dsimp only [V]
            rw [map_star_mul, map_star_mul, map_star_conjTranspose, hmap_diag hA.eigenvalues,
              conjTranspose_mul]
            simp [Matrix.mul_assoc]
      _ = T * A.map (starRingEnd ℂ) * Tᴴ := by
            rw [← herm_spectral_decomp hA]
      _ = A := hconj
  have hstep : T * (hermFunGen hA f).map (starRingEnd ℂ) * Tᴴ =
      V * Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * Vᴴ := by
    unfold hermFunGen
    dsimp only [V, U]
    rw [map_star_mul, map_star_mul, map_star_conjTranspose,
      hmap_diag (fun i => f (hA.eigenvalues i)), conjTranspose_mul]
    simp [Matrix.mul_assoc]
  rw [hstep]
  exact hermFunGen_eq_of_unitary_diag hA hV1 hV2 hVdiag f

lemma trCellMat_conj_cellProp (τ : ℝ) :
    trCellMat * (cellProp τ).map (starRingEnd ℂ) * trCellMatᴴ = cellProp τ := by
  unfold cellProp hermExp
  exact hermFunGen_conj_antiunitary cellHam_isHermitian trCellMat_mul_conjTranspose
    trCellMat_conjTranspose_mul trCellMat_conj_cellHam _

lemma trCellMat_conj_leftTipA (τ : ℝ) (α : Fin 4) :
    trCellMat * (leftTipA τ α).map (starRingEnd ℂ) * trCellMatᴴ = leftTipA τ α := by
  have h1 : trHalfMat * (1 : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) * trHalfMatᴴ = 1 := by
    rw [map_star_one, Matrix.mul_one, trHalfMat_mul_conjTranspose]
  have h13 : trOneMat * (1 : Matrix (Fin 3) (Fin 3) ℂ).map (starRingEnd ℂ) * trOneMatᴴ = 1 := by
    rw [map_star_one, Matrix.mul_one, trOneMat_mul_conjTranspose]
  have hL : ∀ β : Fin 3, trCellMat * (leftTipOp β).map (starRingEnd ℂ) * trCellMatᴴ = -leftTipOp β := by
    intro β
    unfold leftTipOp
    rw [trCellMat_conj_kron, trHalfMat_conj_spinHalf β, h13, h1]
    ext ⟨a, d, b⟩ ⟨a', d', b'⟩; simp [Matrix.kroneckerMap_apply]
  have hc : star (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) = -(Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) := by
    simp
  fin_cases α
  · simp [leftTipA, trCellMat_mul_conjTranspose]
  · simp [leftTipA, map_star_smul, hL, hc]
  · simp [leftTipA, map_star_smul, hL, hc]
  · simp [leftTipA, map_star_smul, hL, hc]

lemma trCellMat_conj_rightTipA (τ : ℝ) (α : Fin 4) :
    trCellMat * (rightTipA τ α).map (starRingEnd ℂ) * trCellMatᴴ = rightTipA τ α := by
  have h1 : trHalfMat * (1 : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) * trHalfMatᴴ = 1 := by
    rw [map_star_one, Matrix.mul_one, trHalfMat_mul_conjTranspose]
  have h13 : trOneMat * (1 : Matrix (Fin 3) (Fin 3) ℂ).map (starRingEnd ℂ) * trOneMatᴴ = 1 := by
    rw [map_star_one, Matrix.mul_one, trOneMat_mul_conjTranspose]
  have hR : ∀ β : Fin 3, trCellMat * (rightTipOp β).map (starRingEnd ℂ) * trCellMatᴴ = -rightTipOp β := by
    intro β
    unfold rightTipOp
    rw [trCellMat_conj_kron, trHalfMat_conj_spinHalf β, h13, h1]
    ext ⟨a, d, b⟩ ⟨a', d', b'⟩; simp [Matrix.kroneckerMap_apply]
  have hc : star (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) = -(Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) := by
    simp
  fin_cases α
  · simp [rightTipA, trCellMat_mul_conjTranspose]
  · simp [rightTipA, map_star_smul, hR, hc]
  · simp [rightTipA, map_star_smul, hR, hc]
  · simp [rightTipA, map_star_smul, hR, hc]

theorem transferMatC_im_eq_zero (s : ℕ) (t : ℝ) (u v : HistIdx s) :
    (transferMatC s t u v).im = 0 := by
  set τ := t / (s : ℝ)
  set P := finProd (fun ℓ : Fin s => cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ))
  have hstep : ∀ ℓ : Fin s,
      trCellMat * (cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ)).map (starRingEnd ℂ) *
        trCellMatᴴ = cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ) := fun ℓ => by
    rw [map_star_mul, map_star_mul]
    have hTR : trCellMatᴴ * trCellMat = 1 := trCellMat_conjTranspose_mul
    calc trCellMat * ((cellProp τ).map (starRingEnd ℂ) * (leftTipA τ (u ℓ)).map (starRingEnd ℂ) *
          (rightTipA τ (v ℓ)).map (starRingEnd ℂ)) * trCellMatᴴ
        = (trCellMat * (cellProp τ).map (starRingEnd ℂ) * trCellMatᴴ) *
          (trCellMat * (leftTipA τ (u ℓ)).map (starRingEnd ℂ) * trCellMatᴴ) *
          (trCellMat * (rightTipA τ (v ℓ)).map (starRingEnd ℂ) * trCellMatᴴ) := by
            calc trCellMat * ((cellProp τ).map (starRingEnd ℂ) * (leftTipA τ (u ℓ)).map (starRingEnd ℂ) *
                  (rightTipA τ (v ℓ)).map (starRingEnd ℂ)) * trCellMatᴴ
                = trCellMat * (cellProp τ).map (starRingEnd ℂ) * 1 *
                    (leftTipA τ (u ℓ)).map (starRingEnd ℂ) * 1 *
                    (rightTipA τ (v ℓ)).map (starRingEnd ℂ) * trCellMatᴴ := by simp [Matrix.mul_assoc]
              _ = trCellMat * (cellProp τ).map (starRingEnd ℂ) * (trCellMatᴴ * trCellMat) *
                    (leftTipA τ (u ℓ)).map (starRingEnd ℂ) * (trCellMatᴴ * trCellMat) *
                    (rightTipA τ (v ℓ)).map (starRingEnd ℂ) * trCellMatᴴ := by rw [hTR]
              _ = _ := by simp [Matrix.mul_assoc]
      _ = cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ) := by
            rw [trCellMat_conj_cellProp, trCellMat_conj_leftTipA, trCellMat_conj_rightTipA]
  have hP : trCellMat * P.map (starRingEnd ℂ) * trCellMatᴴ = P := by
    dsimp only [P]
    rw [map_star_finProd,
      finProd_conj trCellMat trCellMatᴴ trCellMat_mul_conjTranspose trCellMat_conjTranspose_mul]
    exact finProd_congr hstep
  have hconj : star P.trace = P.trace := by
    have htr_star : star P.trace = (P.map (starRingEnd ℂ)).trace := by
      simp [Matrix.trace, Matrix.diag]
    rw [htr_star]
    conv_rhs => rw [← hP]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, trCellMat_conjTranspose_mul, Matrix.one_mul]
  have him := congrArg Complex.im hconj
  simp only [RCLike.star_def, Complex.conj_im] at him
  change P.trace.im = 0
  linarith

/-! ### Real Symmetric Transfer Matrix & Exact Contraction Identities -/

/-- Real symmetric spatial transfer matrix `T_t^{(s)} : Matrix (HistIdx s) (HistIdx s) ℝ`. -/
def transferMat (s : ℕ) (t : ℝ) : Matrix (HistIdx s) (HistIdx s) ℝ :=
  (transferMatC s t).map Complex.re

lemma transferMat_coe (s : ℕ) (t : ℝ) (u v : HistIdx s) :
    ((transferMat s t u v : ℝ) : ℂ) = transferMatC s t u v := by
  apply Complex.ext
  · simp [transferMat]
  · simp [transferMatC_im_eq_zero]

lemma transferMat_isSymm (s : ℕ) (t : ℝ) : (transferMat s t).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, transferMat, Matrix.map_apply]
  have h := congr_fun (congr_fun (transferMatC_transpose s t) u) v
  simp only [Matrix.transpose_apply] at h
  rw [h]

lemma transferMat_isHermitian (s : ℕ) (t : ℝ) : (transferMat s t).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (transferMat_isSymm s t).eq

lemma transferMat_pow_coe (s : ℕ) (t : ℝ) :
    ∀ m : ℕ, ((transferMat s t) ^ m).map ((↑) : ℝ → ℂ) = (transferMatC s t) ^ m
  | 0 => by ext u v; simp [Matrix.one_apply]; split_ifs <;> simp
  | m + 1 => by
    rw [pow_succ, pow_succ, ← transferMat_pow_coe s t m]
    ext u v
    simp only [Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun k _ => by rw [transferMat_coe]

lemma transferMat_pow_apply_eq_re (s : ℕ) (t : ℝ) (m : ℕ) (u v : HistIdx s) :
    ((transferMat s t) ^ m) u v = (((transferMatC s t) ^ m) u v).re := by
  have h := congr_fun (congr_fun (transferMat_pow_coe s t m) u) v
  simp only [Matrix.map_apply] at h
  rw [← h, Complex.ofReal_re]

lemma transferMat_pow_trace_eq_re (s : ℕ) (t : ℝ) (m : ℕ) :
    ((transferMat s t) ^ m).trace = (((transferMatC s t) ^ m).trace).re := by
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  exact Finset.sum_congr rfl fun u _ => transferMat_pow_apply_eq_re s t m u u

/-- Single Trotter step `P_open(τ) = (∏_i G_i(τ)) · ∏_{j=0}^{m-2} (I - τ b_j · a_{j+1})`. -/
def openTrotterStep (m : ℕ) (τ : ℝ) : Matrix (ChainIdx m) (ChainIdx m) ℂ :=
  chainKron m (fun _ => cellProp τ) *
    finProd (fun j : Fin (m - 1) =>
      (1 : Matrix (ChainIdx m) (ChainIdx m) ℂ) -
        (τ : ℂ) • chainConnector m ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩)

/-- Single Trotter step `P_ring(τ) = (∏_i G_i(τ)) · ∏_{j=0}^{m-1} (I - τ b_j · a_{(j+1) mod m})`. -/
def ringTrotterStep (m : ℕ) (hm : 0 < m) (τ : ℝ) : Matrix (ChainIdx m) (ChainIdx m) ℂ :=
  chainKron m (fun _ => cellProp τ) *
    finProd (fun j : Fin m =>
      (1 : Matrix (ChainIdx m) (ChainIdx m) ℂ) -
        (τ : ℂ) • chainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩)

private lemma matrix_pow_apply_succ {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (T : Matrix ι ι R) :
    ∀ (k : ℕ) (a b : ι),
      (T ^ (k + 1)) a b =
        ∑ u : Fin k → ι, ∏ i : Fin (k + 1),
          T (if h : i.val = 0 then a else u ⟨i.val - 1, by omega⟩)
            (if h : i.val < k then u ⟨i.val, h⟩ else b)
  | 0, a, b => by
    have : Unique (Fin 0 → ι) := inferInstance
    rw [pow_one, Fintype.sum_unique]
    simp
  | k + 1, a, b => by
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [matrix_pow_apply_succ T k]
    let e : (Fin (k + 1) → ι) ≃ ι × (Fin k → ι) :=
      { toFun := fun u => (u 0, fun j => u j.succ)
        invFun := fun p => Fin.cases p.1 p.2
        left_inv := fun u => by funext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨c, v⟩ => by ext <;> simp }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    conv_rhs => rw [Fin.prod_univ_succ]
    refine congrArg (T a c * ·) ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Fin.val_succ, Nat.add_sub_cancel, e, Equiv.coe_fn_symm_mk]
    congr 1
    · refine Fin.cases (by simp) (fun j => by simp) i
    · by_cases hik : i.val < k
      · have hik' : i.val + 1 < k + 1 := by omega
        rw [dite_eq_left hik, dite_eq_left hik']
        have : (⟨i.val + 1, hik'⟩ : Fin (k + 1)) = (⟨i.val, hik⟩ : Fin k).succ := by ext; simp
        rw [this, Fin.cases_succ]
      · have hik' : ¬ (i.val + 1 < k + 1) := by omega
        rw [dite_eq_right hik, dite_eq_right hik']

private lemma matrix_pow_trace_succ {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (T : Matrix ι ι R) (k : ℕ) :
    (T ^ (k + 1)).trace =
      ∑ u : Fin (k + 1) → ι, ∏ i : Fin (k + 1),
        T (u ⟨(i.val + k) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) (u i) := by
  simp only [Matrix.trace, Matrix.diag]
  simp_rw [matrix_pow_apply_succ T k]
  let e : (Fin (k + 1) → ι) ≃ ι × (Fin k → ι) :=
    { toFun := fun u => (u ⟨k, Nat.lt_succ_self k⟩, fun j => u ⟨j.val, by omega⟩)
      invFun := fun p i => if h : i.val < k then p.2 ⟨i.val, h⟩ else p.1
      left_inv := fun u => by
        funext i
        by_cases h : i.val < k
        · simp [h]
        · have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; simp; omega)
          simp [hik]
      right_inv := fun ⟨a, v⟩ => by
        ext
        · simp
        · simp }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun v _ => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [e, Equiv.coe_fn_symm_mk]
  congr 1
  · by_cases hi0 : i.val = 0
    · rw [dite_eq_left hi0]
      have hmod : (i.val + k) % (k + 1) = k := by rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
      simp [hmod]
    · rw [dite_eq_right hi0]
      have hmod : (i.val + k) % (k + 1) = i.val - 1 := by
        have h1 : i.val + k = (i.val - 1) + (k + 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hlt : i.val - 1 < k := by omega
      simp [hmod, hlt]

private lemma finProd_single_update {α : Type*} [Monoid α] {n : ℕ}
    (j0 : Fin n) (x : α) :
    finProd (fun j : Fin n => if j = j0 then x else 1) = x := by
  induction n with
  | zero => exact Fin.elim0 j0
  | succ n ih =>
    rw [finProd_succ]
    refine Fin.cases ?_ ?_ j0
    · simp only [↓reduceIte]
      have hrest : finProd (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then x else 1) = 1 := by
        have h1 : (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then x else 1) = fun _ => 1 := by
          funext i; simp [Fin.succ_ne_zero]
        rw [h1, finProd_const, one_pow]
      rw [hrest, mul_one]
    · intro j0'
      have h0 : (0 : Fin (n + 1)) ≠ j0'.succ := (Fin.succ_ne_zero j0').symm
      rw [ite_eq_right h0, one_mul]
      have hsub : (fun i : Fin n => if i.succ = j0'.succ then x else 1) =
          (fun i : Fin n => if i = j0' then x else 1) := by
        funext i; simp [Fin.succ_inj]
      rw [hsub, ih j0']

private lemma finProd_mul_of_comm {α : Type*} [Monoid α] {n : ℕ} (f g : Fin n → α)
    (hcomm : ∀ i j, f i * g j = g j * f i) :
    finProd (fun i => f i * g i) = finProd f * finProd g := by
  induction n with
  | zero => simp [finProd_zero]
  | succ n ih =>
    rw [finProd_succ, finProd_succ, finProd_succ,
      ih (fun i => f i.succ) (fun i => g i.succ) (fun i j => hcomm i.succ j.succ)]
    have hcomm_prod : ∀ {k : ℕ} (x : α) (h : Fin k → α), (∀ i, h i * x = x * h i) →
        finProd h * x = x * finProd h := by
      intro k x h hh
      induction k with
      | zero => simp [finProd_zero]
      | succ k ihk =>
        rw [finProd_succ, mul_assoc, ihk (fun i => h i.succ) (fun i => hh i.succ),
          ← mul_assoc, hh 0, mul_assoc]
    have hg0 : finProd (fun i : Fin n => f i.succ) * g 0 =
        g 0 * finProd (fun i : Fin n => f i.succ) :=
      hcomm_prod (g 0) (fun i => f i.succ) (fun i => hcomm i.succ 0)
    calc f 0 * g 0 * (finProd (fun i : Fin n => f i.succ) * finProd (fun i : Fin n => g i.succ))
        = f 0 * (g 0 * finProd (fun i : Fin n => f i.succ)) *
            finProd (fun i : Fin n => g i.succ) := by simp [mul_assoc]
      _ = f 0 * (finProd (fun i : Fin n => f i.succ) * g 0) *
            finProd (fun i : Fin n => g i.succ) := by rw [← hg0]
      _ = f 0 * finProd (fun i : Fin n => f i.succ) *
            (g 0 * finProd (fun i : Fin n => g i.succ)) := by simp [mul_assoc]

private lemma open_connectors_chainKron (m : ℕ) (hm : 0 < m) (τ : ℝ)
    (α : Fin (m - 1) → Fin 4) :
    finProd (fun j : Fin (m - 1) =>
      cellOpAt m ⟨j.val, by omega⟩ (rightTipA τ (α j)) *
        cellOpAt m ⟨j.val + 1, by omega⟩ (leftTipA τ (α j))) =
    chainKron m (fun i =>
      leftTipA τ (if h : i.val = 0 then 0 else α ⟨i.val - 1, by omega⟩) *
        rightTipA τ (if h : i.val < m - 1 then α ⟨i.val, h⟩ else 0)) := by
  simp_rw [cellOpAt_eq_chainKron, chainKron_mul]
  rw [chainKron_finProd]
  congr 1; funext i
  rw [finProd_mul_of_comm]
  · have hR : finProd (fun j : Fin (m - 1) =>
        Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ))
          ⟨j.val, by omega⟩ (rightTipA τ (α j)) i) =
        rightTipA τ (if h : i.val < m - 1 then α ⟨i.val, h⟩ else 0) := by
      by_cases hi : i.val < m - 1
      · let j0 : Fin (m - 1) := ⟨i.val, hi⟩
        have heq : (fun j : Fin (m - 1) =>
            Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ))
              ⟨j.val, by omega⟩ (rightTipA τ (α j)) i) =
            (fun j : Fin (m - 1) => if j = j0 then rightTipA τ (α j0) else 1) := by
          funext j
          by_cases hj : j = j0
          · subst hj; simp [j0]
          · have hne : i ≠ ⟨j.val, by omega⟩ := fun h => hj (Fin.ext (by simp [j0, h]))
            simp [hj, Function.update, hne]
        rw [heq, finProd_single_update, dite_eq_left hi]
      · have h1 : (fun j : Fin (m - 1) =>
            Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ))
              ⟨j.val, by omega⟩ (rightTipA τ (α j)) i) = fun _ => 1 := by
          funext j
          have hne : i ≠ ⟨j.val, by omega⟩ := fun h =>
            hi (by have := congrArg Fin.val h; exact lt_of_eq_of_lt this j.isLt)
          simp [Function.update, hne]
        rw [h1, finProd_const, one_pow, dite_eq_right hi]; rfl
    have hL : finProd (fun j : Fin (m - 1) =>
        Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ))
          ⟨j.val + 1, by omega⟩ (leftTipA τ (α j)) i) =
        leftTipA τ (if h : i.val = 0 then 0 else α ⟨i.val - 1, by omega⟩) := by
      by_cases hi0 : i.val = 0
      · have h1 : (fun j : Fin (m - 1) =>
            Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ))
              ⟨j.val + 1, by omega⟩ (leftTipA τ (α j)) i) = fun _ => 1 := by
          funext j
          have hne : i ≠ ⟨j.val + 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          simp [Function.update, hne]
        rw [h1, finProd_const, one_pow, dite_eq_left hi0]; rfl
      · let j0 : Fin (m - 1) := ⟨i.val - 1, by omega⟩
        have heq : (fun j : Fin (m - 1) =>
            Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ))
              ⟨j.val + 1, by omega⟩ (leftTipA τ (α j)) i) =
            (fun j : Fin (m - 1) => if j = j0 then leftTipA τ (α j0) else 1) := by
          funext j
          by_cases hj : j = j0
          · subst hj
            have hEq : i = ⟨j0.val + 1, by omega⟩ := Fin.ext (by simp [j0]; omega)
            rw [ite_eq_left rfl, hEq, Function.update_self]
          · have hne : i ≠ ⟨j.val + 1, by omega⟩ := fun h => hj (Fin.ext (by
              have := congrArg Fin.val h; simp [j0] at this ⊢; omega))
            simp [hj, Function.update, hne]
        rw [heq, finProd_single_update, dite_eq_right hi0]
    rw [hR, hL, rightTipA_comm_leftTipA]
  · intro j1 j2
    simp only [Function.update_apply]
    split_ifs <;> simp [rightTipA_comm_leftTipA]

private lemma ring_connectors_chainKron (m : ℕ) (hm : 0 < m) (τ : ℝ)
    (α : Fin m → Fin 4) :
    finProd (fun j : Fin m =>
      cellOpAt m j (rightTipA τ (α j)) *
        cellOpAt m ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩ (leftTipA τ (α j))) =
    chainKron m (fun i =>
      leftTipA τ (α ⟨(i.val + (m - 1)) % m, Nat.mod_lt _ hm⟩) * rightTipA τ (α i)) := by
  simp_rw [cellOpAt_eq_chainKron, chainKron_mul]
  rw [chainKron_finProd]
  congr 1; funext i
  rw [finProd_mul_of_comm]
  · have hR : finProd (fun j : Fin m =>
        Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ)) j (rightTipA τ (α j)) i) =
        rightTipA τ (α i) := by
      have heq : (fun j : Fin m =>
          Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ)) j (rightTipA τ (α j)) i) =
          (fun j : Fin m => if j = i then rightTipA τ (α i) else 1) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, Function.update, Ne.symm hj]
      rw [heq, finProd_single_update]
    have hL : finProd (fun j : Fin m =>
        Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ))
          ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩ (leftTipA τ (α j)) i) =
        leftTipA τ (α ⟨(i.val + (m - 1)) % m, Nat.mod_lt _ hm⟩) := by
      let j0 : Fin m := ⟨(i.val + (m - 1)) % m, Nat.mod_lt _ hm⟩
      have hj0_succ : (j0.val + 1) % m = i.val := by
        dsimp only [j0]
        rw [Nat.mod_add_mod, show i.val + (m - 1) + 1 = i.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      have heq : (fun j : Fin m =>
          Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ))
            ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩ (leftTipA τ (α j)) i) =
          (fun j : Fin m => if j = j0 then leftTipA τ (α j0) else 1) := by
        funext j
        by_cases hj : j = j0
        · subst hj
          have hEq : i = ⟨(j0.val + 1) % m, Nat.mod_lt _ hm⟩ := Fin.ext hj0_succ.symm
          rw [ite_eq_left rfl, hEq, Function.update_self]
        · have hne : i ≠ ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩ := by
            intro h; apply hj
            have hval : (j.val + 1) % m = i.val := (congrArg Fin.val h).symm
            ext
            dsimp only [j0]
            rw [← hval, Nat.mod_add_mod, show j.val + 1 + (m - 1) = j.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          simp [hj, Function.update, hne]
      rw [heq, finProd_single_update]
    rw [hR, hL, rightTipA_comm_leftTipA]
  · intro j1 j2
    simp only [Function.update_apply]
    split_ifs <;> simp [rightTipA_comm_leftTipA]

theorem transferMat_pow_freeHist (s : ℕ) (m : ℕ) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    ((transferMat s t) ^ m) (freeHist s) (freeHist s) =
      (((openTrotterStep m (t / (s : ℝ))) ^ s).trace).re := by
  rw [transferMat_pow_apply_eq_re]
  congr 1
  set τ := t / (s : ℝ)
  have hτ : 0 ≤ τ := div_nonneg ht (Nat.cast_nonneg s)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  rw [matrix_pow_apply_succ (transferMatC s t) k]
  simp only [transferMatC, Matrix.of_apply]
  have h1 : ∀ u : Fin k → HistIdx s,
      (∏ i : Fin (k + 1),
        (finProd fun ℓ : Fin s =>
          cellProp τ *
            leftTipA τ ((if h : i.val = 0 then freeHist s else u ⟨i.val - 1, by omega⟩) ℓ) *
            rightTipA τ ((if h : i.val < k then u ⟨i.val, h⟩ else freeHist s) ℓ)).trace) =
      (finProd fun ℓ : Fin s =>
        chainKron (k + 1) fun i =>
          cellProp τ *
            leftTipA τ (if h : i.val = 0 then 0 else u ⟨i.val - 1, by omega⟩ ℓ) *
            rightTipA τ (if h : i.val < k then u ⟨i.val, h⟩ ℓ else 0)).trace := by
    intro u
    rw [← chainKron_trace, ← chainKron_finProd]
    refine congrArg Matrix.trace (finProd_congr fun ℓ =>
      congrArg (chainKron (k + 1)) (funext fun i => ?_))
    by_cases h0 : i.val = 0 <;> by_cases hk : i.val < k
    · rw [dite_eq_left h0, dite_eq_left h0, dite_eq_left hk, dite_eq_left hk]; rfl
    · rw [dite_eq_left h0, dite_eq_left h0, dite_eq_right hk, dite_eq_right hk]; rfl
    · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_left hk, dite_eq_left hk]
    · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right hk, dite_eq_right hk]; rfl
  rw [Finset.sum_congr rfl fun u _ => h1 u]
  rw [← Matrix.trace_sum]
  congr 1
  let e : (Fin k → Fin s → Fin 4) ≃ (Fin s → Fin k → Fin 4) := Equiv.piComm _
  have hflip : ∀ v : Fin s → Fin k → Fin 4,
      (finProd fun ℓ : Fin s =>
        chainKron (k + 1) fun i =>
          cellProp τ *
            leftTipA τ (if h : i.val = 0 then 0 else e.symm v ⟨i.val - 1, by omega⟩ ℓ) *
            rightTipA τ (if h : i.val < k then e.symm v ⟨i.val, h⟩ ℓ else 0)) =
      finProd fun ℓ : Fin s =>
        chainKron (k + 1) (fun _ => cellProp τ) *
          finProd (fun j : Fin k =>
            cellOpAt (k + 1) ⟨j.val, by omega⟩ (rightTipA τ (v ℓ j)) *
              cellOpAt (k + 1) ⟨j.val + 1, by omega⟩ (leftTipA τ (v ℓ j))) := by
    intro v
    refine finProd_congr fun ℓ => ?_
    have hconn : finProd (fun j : Fin k =>
        cellOpAt (k + 1) ⟨j.val, by omega⟩ (rightTipA τ (v ℓ j)) *
          cellOpAt (k + 1) ⟨j.val + 1, by omega⟩ (leftTipA τ (v ℓ j))) =
        chainKron (k + 1) (fun i =>
          leftTipA τ (if h : i.val = 0 then 0 else v ℓ ⟨i.val - 1, by omega⟩) *
            rightTipA τ (if h : i.val < k then v ℓ ⟨i.val, h⟩ else 0)) :=
      open_connectors_chainKron (k + 1) (Nat.succ_pos k) τ (v ℓ)
    rw [hconn, chainKron_mul]
    exact congrArg (chainKron (k + 1)) (funext fun i => by
      simp only [e, Equiv.piComm_symm, Equiv.piComm_apply, Matrix.mul_assoc])
  have hsum_flip : (∑ u : Fin k → Fin s → Fin 4,
      finProd fun ℓ : Fin s =>
        chainKron (k + 1) fun i =>
          cellProp τ *
            leftTipA τ (if h : i.val = 0 then 0 else u ⟨i.val - 1, by omega⟩ ℓ) *
            rightTipA τ (if h : i.val < k then u ⟨i.val, h⟩ ℓ else 0)) =
      ∑ v : Fin s → Fin k → Fin 4,
        finProd fun ℓ : Fin s =>
          chainKron (k + 1) (fun _ => cellProp τ) *
            finProd (fun j : Fin k =>
              cellOpAt (k + 1) ⟨j.val, by omega⟩ (rightTipA τ (v ℓ j)) *
                cellOpAt (k + 1) ⟨j.val + 1, by omega⟩ (leftTipA τ (v ℓ j))) := by
    rw [← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun v _ => hflip v
  rw [hsum_flip,
    sum_finProd (F := fun (_ : Fin s) (α : Fin k → Fin 4) =>
      chainKron (k + 1) (fun _ => cellProp τ) *
        finProd (fun j : Fin k =>
          cellOpAt (k + 1) ⟨j.val, by omega⟩ (rightTipA τ (α j)) *
            cellOpAt (k + 1) ⟨j.val + 1, by omega⟩ (leftTipA τ (α j))))]
  have hstep : ∀ ℓ : Fin s,
      (∑ α : Fin k → Fin 4,
        chainKron (k + 1) (fun _ => cellProp τ) *
          finProd (fun j : Fin k =>
            cellOpAt (k + 1) ⟨j.val, by omega⟩ (rightTipA τ (α j)) *
              cellOpAt (k + 1) ⟨j.val + 1, by omega⟩ (leftTipA τ (α j)))) =
      openTrotterStep (k + 1) τ := by
    intro ℓ
    rw [← Finset.mul_sum,
      sum_finProd (F := fun (j : Fin k) (a : Fin 4) =>
        cellOpAt (k + 1) ⟨j.val, by omega⟩ (rightTipA τ a) *
          cellOpAt (k + 1) ⟨j.val + 1, by omega⟩ (leftTipA τ a))]
    unfold openTrotterStep
    congr 1
    refine finProd_congr fun j => sum_connector_tipA (k + 1) _ _ hτ
  rw [finProd_congr hstep, finProd_const]

theorem transferMat_pow_trace (s : ℕ) (m : ℕ) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    ((transferMat s t) ^ m).trace =
      (((ringTrotterStep m hm (t / (s : ℝ))) ^ s).trace).re := by
  rw [transferMat_pow_trace_eq_re]
  congr 1
  set τ := t / (s : ℝ)
  have hτ : 0 ≤ τ := div_nonneg ht (Nat.cast_nonneg s)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  rw [matrix_pow_trace_succ (transferMatC s t) k]
  simp only [transferMatC, Matrix.of_apply]
  have h1 : ∀ u : Fin (k + 1) → HistIdx s,
      (∏ i : Fin (k + 1),
        (finProd fun ℓ : Fin s =>
          cellProp τ *
            leftTipA τ (u ⟨(i.val + k) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ ℓ) *
            rightTipA τ (u i ℓ)).trace) =
      (finProd fun ℓ : Fin s =>
        chainKron (k + 1) fun i =>
          cellProp τ *
            leftTipA τ (u ⟨(i.val + k) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ ℓ) *
            rightTipA τ (u i ℓ)).trace := by
    intro u
    rw [← chainKron_trace, ← chainKron_finProd]
  rw [Finset.sum_congr rfl fun u _ => h1 u]
  rw [← Matrix.trace_sum]
  congr 1
  let e : (Fin (k + 1) → Fin s → Fin 4) ≃ (Fin s → Fin (k + 1) → Fin 4) := Equiv.piComm _
  rw [← e.symm.sum_comp]
  have hflip : ∀ v : Fin s → Fin (k + 1) → Fin 4,
      (finProd fun ℓ : Fin s =>
        chainKron (k + 1) fun i =>
          cellProp τ *
            leftTipA τ (e.symm v ⟨(i.val + k) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ ℓ) *
            rightTipA τ (e.symm v i ℓ)) =
      finProd fun ℓ : Fin s =>
        chainKron (k + 1) (fun _ => cellProp τ) *
          finProd (fun j : Fin (k + 1) =>
            cellOpAt (k + 1) j (rightTipA τ (v ℓ j)) *
              cellOpAt (k + 1) ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
                (leftTipA τ (v ℓ j))) := by
    intro v
    refine finProd_congr fun ℓ => ?_
    have hconn := ring_connectors_chainKron (k + 1) (Nat.succ_pos k) τ (v ℓ)
    simp only [Nat.add_sub_cancel] at hconn
    rw [hconn, chainKron_mul]
    exact congrArg (chainKron (k + 1)) (funext fun i => by
      simp only [e, Equiv.piComm_symm, Equiv.piComm_apply, Matrix.mul_assoc])
  simp_rw [hflip]
  rw [sum_finProd (F := fun (_ : Fin s) (α : Fin (k + 1) → Fin 4) =>
      chainKron (k + 1) (fun _ => cellProp τ) *
        finProd (fun j : Fin (k + 1) =>
          cellOpAt (k + 1) j (rightTipA τ (α j)) *
            cellOpAt (k + 1) ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
              (leftTipA τ (α j))))]
  have hstep : ∀ ℓ : Fin s,
      (∑ α : Fin (k + 1) → Fin 4,
        chainKron (k + 1) (fun _ => cellProp τ) *
          finProd (fun j : Fin (k + 1) =>
            cellOpAt (k + 1) j (rightTipA τ (α j)) *
              cellOpAt (k + 1) ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
                (leftTipA τ (α j)))) =
      ringTrotterStep (k + 1) (Nat.succ_pos k) τ := by
    intro ℓ
    rw [← Finset.mul_sum,
      sum_finProd (F := fun (j : Fin (k + 1)) (a : Fin 4) =>
        cellOpAt (k + 1) j (rightTipA τ a) *
          cellOpAt (k + 1) ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
            (leftTipA τ a))]
    unfold ringTrotterStep
    congr 1
    refine finProd_congr fun j => sum_connector_tipA (k + 1) _ _ hτ
  rw [finProd_congr hstep, finProd_const]

/-! ## Section 1b: Trotter Product Formula Limit (`s → ∞`) -/

private lemma ring_pow_sub_pow {R : Type*} [Ring R] (A B : R) :
    ∀ s : ℕ, A ^ s - B ^ s = ∑ k : Fin s, A ^ k.val * (A - B) * B ^ (s - 1 - k.val)
  | 0 => by simp
  | s + 1 => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
    have hsub_eq : ∀ k : Fin s, s - (k.val + 1) = s - 1 - k.val := fun k => by omega
    simp_rw [hsub_eq]
    have hpull : (∑ k : Fin s, A ^ (k.val + 1) * (A - B) * B ^ (s - 1 - k.val)) =
        A * ∑ k : Fin s, A ^ k.val * (A - B) * B ^ (s - 1 - k.val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [pow_succ', mul_assoc, mul_assoc, mul_assoc]
    rw [hpull, ← ring_pow_sub_pow A B s]
    rw [pow_succ', pow_succ', sub_mul, mul_sub]
    abel

private lemma opNormBoundGen_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {M : ℝ} (hA : opNormBoundGen A M) :
    ∀ k : ℕ, opNormBoundGen (A ^ k) (M ^ k)
  | 0 => by simpa using opNormBoundGen_one
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact opNormBoundGen_mul (opNormBoundGen_pow hA k) hA

private lemma opNormBoundGen_sum {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (s : Finset α) (f : α → Matrix ι κ ℂ) (M : α → ℝ)
    (hf : ∀ i ∈ s, opNormBoundGen (f i) (M i)) :
    opNormBoundGen (∑ i ∈ s, f i) (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using opNormBoundGen_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact opNormBoundGen_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma opNormBoundGen_finProd {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {r : ℕ} (f : Fin r → Matrix ι ι ℂ) (M : Fin r → ℝ),
      (∀ j, opNormBoundGen (f j) (M j)) → opNormBoundGen (finProd f) (∏ j, M j)
  | 0, _, _, _ => by simpa [finProd_zero] using opNormBoundGen_one
  | r + 1, f, M, hf => by
    rw [finProd_succ, Fin.prod_univ_succ]
    exact opNormBoundGen_mul (hf 0) (opNormBoundGen_finProd (fun j => f j.succ)
      (fun j => M j.succ) (fun j => hf j.succ))

private lemma abs_re_trace_le_of_opNormBoundGen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {M : ℝ} (hA : opNormBoundGen A M) :
    |(A.trace).re| ≤ (Fintype.card ι : ℝ) * M := by
  calc |(A.trace).re| ≤ ‖A.trace‖ := Complex.abs_re_le_norm _
    _ = ‖∑ i : ι, A i i‖ := rfl
    _ ≤ ∑ i : ι, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, M := Finset.sum_le_sum fun i _ => norm_entry_le_opNormBoundGen hA i i
    _ = (Fintype.card ι : ℝ) * M := by simp

private lemma herm_abs_eig_le_of_opNormBoundGen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {K : ℝ} (hK : opNormBoundGen H K) (i : ι) :
    |hH.eigenvalues i| ≤ K := by
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let v : ι → ℂ := fun r => U r i
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hnv : normSqG v = 1 := by
    rw [← normSqG_eq_dotProduct_re]
    have hdot : star v ⬝ᵥ v = (Uᴴ * U) i i := by
      simp [Matrix.mul_apply, dotProduct, v]
    rw [hdot, hU2]; simp
  have hHv : H *ᵥ v = ((hH.eigenvalues i : ℝ) : ℂ) • v := by
    have hUDU : H = U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ :=
      herm_spectral_decomp hH
    have hUv : Uᴴ *ᵥ v = Pi.single i 1 := by
      ext k
      have h := congr_fun (congr_fun hU2 k) i
      simpa [Matrix.mul_apply, mulVec, dotProduct, v, Matrix.one_apply, Pi.single_apply] using h
    calc H *ᵥ v = (U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ) *ᵥ v := by
            conv_lhs => rw [hUDU]
      _ = U *ᵥ (Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) *ᵥ (Uᴴ *ᵥ v)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = U *ᵥ (Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) *ᵥ Pi.single i 1) := by
            rw [hUv]
      _ = U *ᵥ (((hH.eigenvalues i : ℝ) : ℂ) • Pi.single i 1) := by
            congr 1; ext k; by_cases hki : k = i <;> simp [Matrix.mulVec_diagonal, hki]
      _ = ((hH.eigenvalues i : ℝ) : ℂ) • (U *ᵥ Pi.single i 1) := by rw [Matrix.mulVec_smul]
      _ = ((hH.eigenvalues i : ℝ) : ℂ) • v :=
            congrArg (((hH.eigenvalues i : ℝ) : ℂ) • ·) (funext fun r => by
              simp [mulVec, dotProduct, Pi.single_apply, v])
  have hbound := hK.2 v
  rw [hHv, normSq_smul, hnv, mul_one, mul_one, Complex.normSq_ofReal, ← sq, ← sq_abs] at hbound
  nlinarith [abs_nonneg (hH.eigenvalues i), hK.1]

private lemma hermFunGen_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f g : ℝ → ℝ) :
    hermFunGen hH f - hermFunGen hH g = hermFunGen hH (fun x => f x - g x) := by
  unfold hermFunGen
  rw [← sub_mul, ← mul_sub]
  congr 2
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

private lemma hermFunGen_real_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    (c : ℂ) • hermFunGen hH f = hermFunGen hH (fun x => c * f x) := by
  unfold hermFunGen
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma opNormBoundGen_hermExp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {K : ℝ} (hK : opNormBoundGen H K)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    opNormBoundGen (hermExp hH τ) (Real.exp (K * τ)) := by
  unfold hermExp
  refine opNormBoundGen_hermFunGen hH _ (Real.exp_pos _).le fun i => ?_
  rw [abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have habs := herm_abs_eig_le_of_opNormBoundGen hH hK i
  have h1 : -(hH.eigenvalues i) ≤ K := by linarith [(abs_le.mp habs).1]
  nlinarith

private lemma opNormBoundGen_hermExp_sub_lin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {K : ℝ} (hK : opNormBoundGen H K)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτK : τ * K ≤ 1) :
    opNormBoundGen (hermExp hH τ - (1 - (τ : ℂ) • H)) ((3 / 2 * K ^ 2) * τ ^ 2) := by
  have hfun : hermExp hH τ - (1 - (τ : ℂ) • H) =
      hermFunGen hH (fun x => Real.exp (-τ * x) - (1 - τ * x)) := by
    have hlin : (1 : Matrix ι ι ℂ) - (τ : ℂ) • H = hermFunGen hH (fun x => 1 - τ * x) := by
      have hid := (hermFunGen_id hH).symm
      have hone := (hermFunGen_one hH).symm
      calc (1 : Matrix ι ι ℂ) - (τ : ℂ) • H
          = hermFunGen hH (fun _ => 1) - (τ : ℂ) • hermFunGen hH id := by rw [← hone, ← hid]
        _ = hermFunGen hH (fun _ => 1) - hermFunGen hH (fun x => τ * id x) := by
              rw [hermFunGen_real_smul]
        _ = hermFunGen hH (fun x => 1 - τ * x) := by rw [hermFunGen_sub]; rfl
    rw [hlin, hermExp, hermFunGen_sub]
  rw [hfun]
  refine opNormBoundGen_hermFunGen hH _ (by positivity) fun i => ?_
  set u := -τ * hH.eigenvalues i
  have hu : |u| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hτ]
    exact le_trans (mul_le_mul_of_nonneg_left (herm_abs_eig_le_of_opNormBoundGen hH hK i) hτ) hτK
  have hb := Real.exp_bound hu (n := 2) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at hb
  have hrew : 1 - τ * hH.eigenvalues i = 1 + u := by dsimp [u]; ring
  rw [hrew]
  refine le_trans hb ?_
  have hsq : |u| ^ 2 ≤ K ^ 2 * τ ^ 2 := by
    rw [sq_abs]
    have habs := herm_abs_eig_le_of_opNormBoundGen hH hK i
    have h2 : (hH.eigenvalues i) ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc (-τ * hH.eigenvalues i) ^ 2 = (hH.eigenvalues i) ^ 2 * τ ^ 2 := by ring
      _ ≤ K ^ 2 * τ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg τ)
  have hc : ((Nat.succ 2 : ℕ) : ℝ) / ((2 : ℝ) * 2) = 3 / 4 := by norm_num
  nlinarith

private lemma opNormBoundGen_finProd_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (B : Fin r → Matrix ι ι ℂ) {K : ℝ} (_hK : 0 ≤ K)
    (hB : ∀ j, opNormBoundGen (B j) K) {τ : ℝ} (hτ : 0 ≤ τ) :
    opNormBoundGen (finProd fun j => (1 : Matrix ι ι ℂ) - (τ : ℂ) • B j)
      (Real.exp ((r : ℝ) * K * τ)) := by
  have hfac : ∀ j : Fin r, opNormBoundGen ((1 : Matrix ι ι ℂ) - (τ : ℂ) • B j) (Real.exp (K * τ)) := by
    intro j
    have h1 : opNormBoundGen ((τ : ℂ) • B j) (τ * K) := by
      have h := opNormBoundGen_smul (τ : ℂ) (hB j)
      rwa [Complex.norm_real, Real.norm_of_nonneg hτ] at h
    refine opNormBoundGen_mono (opNormBoundGen_sub opNormBoundGen_one h1) ?_
    have hexp := Real.add_one_le_exp (K * τ)
    linarith
  have hprod := opNormBoundGen_finProd _ _ hfac
  have hpeq : (∏ _j : Fin r, Real.exp (K * τ)) = Real.exp ((r : ℝ) * K * τ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    congr 1; ring
  rwa [hpeq] at hprod

private lemma exists_finProd_one_sub_approx {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {r : ℕ} (B : Fin r → Matrix ι ι ℂ) {K : ℝ} (_hK : 0 ≤ K)
      (_hB : ∀ j, opNormBoundGen (B j) K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
        opNormBoundGen
          (finProd (fun j => (1 : Matrix ι ι ℂ) - (τ : ℂ) • B j) -
            ((1 : Matrix ι ι ℂ) - (τ : ℂ) • ∑ j, B j))
          (C * τ ^ 2)
  | 0, _, _, _, _ => ⟨0, le_refl 0, fun τ _ _ => by
      simp only [finProd_zero, Finset.univ_eq_empty, Finset.sum_empty, smul_zero, sub_zero,
        sub_self, zero_mul]
      exact opNormBoundGen_zero⟩
  | r + 1, B, K, hK, hB => by
    obtain ⟨C', hC'0, hC'⟩ := exists_finProd_one_sub_approx (fun j : Fin r => B j.succ) hK
      (fun j => hB j.succ)
    refine ⟨(1 + K) * C' + (r : ℝ) * K ^ 2, by positivity, fun τ hτ0 hτ1 => ?_⟩
    set P' := finProd (fun j : Fin r => (1 : Matrix ι ι ℂ) - (τ : ℂ) • B j.succ)
    set S' := ∑ j : Fin r, B j.succ
    set R' := P' - (1 - (τ : ℂ) • S')
    have hP'_eq : P' = (1 - (τ : ℂ) • S') + R' := by dsimp [R']; abel
    have hsplit : finProd (fun j : Fin (r + 1) => (1 : Matrix ι ι ℂ) - (τ : ℂ) • B j) -
        ((1 : Matrix ι ι ℂ) - (τ : ℂ) • ∑ j : Fin (r + 1), B j) =
        ((1 : Matrix ι ι ℂ) - (τ : ℂ) • B 0) * R' + ((τ ^ 2 : ℝ) : ℂ) • (B 0 * S') := by
      rw [finProd_succ, Fin.sum_univ_succ]
      change ((1 : Matrix ι ι ℂ) - (τ : ℂ) • B 0) * P' -
          (1 - (τ : ℂ) • (B 0 + S')) = _
      rw [hP'_eq]
      simp only [mul_add, mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, sq, Complex.ofReal_mul]
      abel
    rw [hsplit]
    have h1B0 : opNormBoundGen ((1 : Matrix ι ι ℂ) - (τ : ℂ) • B 0) (1 + K) := by
      have h0 := opNormBoundGen_smul (τ : ℂ) (hB 0)
      rw [Complex.norm_real, Real.norm_of_nonneg hτ0] at h0
      refine opNormBoundGen_mono (opNormBoundGen_sub opNormBoundGen_one h0) ?_
      nlinarith
    have hR' : opNormBoundGen R' (C' * τ ^ 2) := hC' τ hτ0 hτ1
    have hS' : opNormBoundGen S' ((r : ℝ) * K) := by
      have h := opNormBoundGen_sum Finset.univ (fun j : Fin r => B j.succ) (fun _ => K)
        (fun j _ => hB j.succ)
      simpa using h
    have hterm1 := opNormBoundGen_mul h1B0 hR'
    have hterm2 : opNormBoundGen (((τ ^ 2 : ℝ) : ℂ) • (B 0 * S')) ((r : ℝ) * K ^ 2 * τ ^ 2) := by
      have h := opNormBoundGen_smul ((τ ^ 2 : ℝ) : ℂ) (opNormBoundGen_mul (hB 0) hS')
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg τ)] at h
      exact opNormBoundGen_mono h (by nlinarith)
    exact opNormBoundGen_mono (opNormBoundGen_add hterm1 hterm2) (by ring_nf; exact le_rfl)

/-- Sum of single-cell Hamiltonians on an `m`-cell chain. -/
def cellSumHam (m : ℕ) : Matrix (ChainIdx m) (ChainIdx m) ℂ :=
  ∑ i : Fin m, cellOpAt m i cellHam

lemma cellSumHam_isHermitian (m : ℕ) : (cellSumHam m).IsHermitian := by
  unfold cellSumHam
  ext r c
  simp only [conjTranspose_apply, Matrix.sum_apply, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congr_fun (congr_fun (cellOpAt_isHermitian cellHam_isHermitian).eq r) c

private lemma chainKron_cellProp_eq_hermExp (m : ℕ) (τ : ℝ) :
    chainKron m (fun _ => cellProp τ) = hermExp (cellSumHam_isHermitian m) τ := by
  set U0 : Matrix CellIdx CellIdx ℂ :=
    (cellHam_isHermitian.eigenvectorUnitary : Matrix CellIdx CellIdx ℂ)
  have hU0_1 : U0 * U0ᴴ = 1 := Unitary.coe_mul_star_self cellHam_isHermitian.eigenvectorUnitary
  have hU0_2 : U0ᴴ * U0 = 1 := Unitary.coe_star_mul_self cellHam_isHermitian.eigenvectorUnitary
  set U : Matrix (ChainIdx m) (ChainIdx m) ℂ := chainKron m (fun _ => U0)
  have hU1 : U * Uᴴ = 1 := by
    dsimp only [U]; rw [chainKron_conjTranspose, chainKron_mul]
    simp_rw [hU0_1]; exact chainKron_one m
  have hU2 : Uᴴ * U = 1 := by
    dsimp only [U]; rw [chainKron_conjTranspose, chainKron_mul]
    simp_rw [hU0_2]; exact chainKron_one m
  let lam : CellIdx → ℝ := cellHam_isHermitian.eigenvalues
  let D0 : Matrix CellIdx CellIdx ℂ := Matrix.diagonal (fun x => ((lam x : ℝ) : ℂ))
  let D : Matrix (ChainIdx m) (ChainIdx m) ℂ :=
    Matrix.diagonal (fun c => ∑ i : Fin m, ((lam (c i) : ℝ) : ℂ))
  have hD_eq : D = ∑ i : Fin m, cellOpAt m i D0 := by
    ext r c
    simp only [D, D0, Matrix.diagonal_apply, Matrix.sum_apply, cellOpAt, Matrix.of_apply]
    by_cases hrc : r = c
    · subst hrc
      rw [ite_eq_left rfl]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    · rw [ite_eq_right hrc]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hall : ∀ j : Fin m, j ≠ i → r j = c j
      · rw [ite_eq_left hall]
        have hri : r i ≠ c i := fun h => hrc (funext fun j =>
          if hj : j = i then hj ▸ h else hall j hj)
        rw [ite_eq_right hri]
      · rw [ite_eq_right hall]
  have hH_diag : cellSumHam m = U * D * Uᴴ := by
    rw [hD_eq, Finset.mul_sum, Finset.sum_mul]
    unfold cellSumHam
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cellOpAt_eq_chainKron, cellOpAt_eq_chainKron]
    dsimp only [U]
    rw [chainKron_conjTranspose, chainKron_mul, chainKron_mul]
    congr 1; funext j
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self]
      exact herm_spectral_decomp cellHam_isHermitian
    · simp only [Function.update_of_ne hji, Matrix.mul_one, hU0_1]
  rw [hermExp_eq_matrix_exp]
  let Uu : (Matrix (ChainIdx m) (ChainIdx m) ℂ)ˣ := ⟨U, Uᴴ, hU1, hU2⟩
  have hscale : (-τ : ℂ) • cellSumHam m =
      (Uu : Matrix (ChainIdx m) (ChainIdx m) ℂ) *
        Matrix.diagonal (fun c => ∑ i : Fin m, ((-τ * lam (c i) : ℝ) : ℂ)) *
        (↑Uu⁻¹ : Matrix (ChainIdx m) (ChainIdx m) ℂ) := by
    rw [hH_diag, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext r c
    simp only [D, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hrc
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    · simp
  rw [hscale, Matrix.exp_units_conj, Matrix.exp_diagonal]
  have hpi_exp : ∀ (v : ChainIdx m → ℂ) (c : ChainIdx m), NormedSpace.exp v c = Complex.exp (v c) := by
    intro v c
    rw [NormedSpace.exp_eq_tsum_rat, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_rat]
    have hs : Summable (fun n : ℕ => ((Nat.factorial n : ℚ)⁻¹) • v ^ n) := by
      rw [Pi.summable]
      intro k
      simpa [Pi.smul_apply, Pi.pow_apply] using (NormedSpace.expSeries_summable' (𝕂 := ℚ) (v k))
    exact (Pi.hasSum.mp hs.hasSum c).tsum_eq.symm.trans (by simp [Pi.smul_apply, Pi.pow_apply])
  have hdiag_exp : Matrix.diagonal (NormedSpace.exp fun c : ChainIdx m =>
      ∑ i : Fin m, ((-τ * lam (c i) : ℝ) : ℂ)) =
      chainKron m (fun _ => Matrix.diagonal (fun x => ((Real.exp (-τ * lam x) : ℝ) : ℂ))) := by
    ext r c
    simp only [Matrix.diagonal_apply, chainKron, Matrix.of_apply]
    by_cases hrc : r = c
    · subst hrc
      rw [ite_eq_left rfl, hpi_exp, Complex.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ite_eq_left rfl, Complex.ofReal_exp]
    · rw [ite_eq_right hrc]
      obtain ⟨i, hi⟩ : ∃ i : Fin m, r i ≠ c i := by
        by_contra hall; push Not at hall; exact hrc (funext hall)
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  change chainKron m (fun _ => cellProp τ) = U * Matrix.diagonal _ * Uᴴ
  rw [hdiag_exp]
  dsimp only [U]
  rw [chainKron_conjTranspose, chainKron_mul, chainKron_mul]
  rfl

private lemma hermExp_pow_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) {s : ℕ} (hs : 0 < s) :
    (hermExp hH (t / (s : ℝ))) ^ s = hermExp hH t := by
  unfold hermExp
  rw [hermFunGen_pow]
  congr 1; funext x
  rw [← Real.exp_nat_mul]
  congr 1
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hs)
  field_simp [hs0]

/-- General Trotter product formula convergence in trace for `P_τ = e^{-τ H₀} ∏_j (I - τ B_j)`. -/
lemma tendsto_trotter_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H₀ : Matrix ι ι ℂ} (hH₀ : H₀.IsHermitian)
    {r : ℕ} (B : Fin r → Matrix ι ι ℂ)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hsplit : H = H₀ + ∑ j : Fin r, B j)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s : ℕ =>
      (((hermExp hH₀ (t / (s : ℝ)) *
          finProd (fun j : Fin r => (1 : Matrix ι ι ℂ) - ((t / (s : ℝ) : ℝ) : ℂ) • B j)) ^ s).trace).re)
      atTop (nhds (partFn hH t)) := by
  set K₀ := hsNorm H₀
  set K := hsNorm H
  set K_B := ∑ j : Fin r, hsNorm (B j)
  have hK₀ : opNormBoundGen H₀ K₀ := opNormBoundGen_of_hsNorm H₀
  have hK : opNormBoundGen H K := opNormBoundGen_of_hsNorm H
  have hK_B0 : 0 ≤ K_B := Finset.sum_nonneg fun j _ => hsNorm_nonneg (B j)
  have hB : ∀ j : Fin r, opNormBoundGen (B j) K_B := fun j =>
    opNormBoundGen_mono (opNormBoundGen_of_hsNorm (B j))
      (Finset.single_le_sum (fun k _ => hsNorm_nonneg (B k)) (Finset.mem_univ j))
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_finProd_one_sub_approx B hK_B0 hB
  set M := max K (K₀ + (r : ℝ) * K_B)
  have hM0 : 0 ≤ M := le_trans hK.1 (le_max_left _ _)
  set S_B := ∑ j : Fin r, B j
  have hSB : opNormBoundGen S_B ((r : ℝ) * K_B) := by
    have h := opNormBoundGen_sum Finset.univ B (fun _ => K_B) (fun j _ => hB j)
    simpa using h
  set K_max := max (max K₀ K) 1
  have hKmax_pos : 0 < K_max := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  set C₀ := 3 / 2 * K₀ ^ 2
  set C_H := 3 / 2 * K ^ 2
  set C_step := (1 + K₀) * C₁ + C₀ * (1 + (r : ℝ) * K_B) + C₀ * C₁ + K₀ * ((r : ℝ) * K_B) + C_H
  have hCstep0 : 0 ≤ C_step := by
    have h1 : 0 ≤ K₀ := hK₀.1
    have h2 : 0 ≤ K := hK.1
    dsimp only [C_step, C₀, C_H]
    positivity
  -- For `0 ≤ τ ≤ 1 / K_max`, `opNormBoundGen (P τ - hermExp hH τ) (C_step * τ^2)`
  have hstep_err : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 / K_max →
      opNormBoundGen
        (hermExp hH₀ τ * finProd (fun j : Fin r => (1 : Matrix ι ι ℂ) - (τ : ℂ) • B j) -
          hermExp hH τ)
        (C_step * τ ^ 2) := by
    intro τ hτ0 hτ1
    have hτ_le1 : τ ≤ 1 := le_trans hτ1 (by
      rw [div_le_one hKmax_pos]; exact le_max_right _ _)
    have hτK₀ : τ * K₀ ≤ 1 := by
      have hle : K₀ ≤ K_max := le_trans (le_max_left _ _) (le_max_left _ _)
      calc τ * K₀ ≤ (1 / K_max) * K_max := mul_le_mul hτ1 hle hK₀.1 (by positivity)
        _ = 1 := one_div_mul_cancel hKmax_pos.ne'
    have hτK : τ * K ≤ 1 := by
      have hle : K ≤ K_max := le_trans (le_max_right _ _) (le_max_left _ _)
      calc τ * K ≤ (1 / K_max) * K_max := mul_le_mul hτ1 hle hK.1 (by positivity)
        _ = 1 := one_div_mul_cancel hKmax_pos.ne'
    set R₀ := hermExp hH₀ τ - (1 - (τ : ℂ) • H₀)
    set R₁ := finProd (fun j : Fin r => (1 : Matrix ι ι ℂ) - (τ : ℂ) • B j) - (1 - (τ : ℂ) • S_B)
    set R_H := hermExp hH τ - (1 - (τ : ℂ) • H)
    have hR₀ : opNormBoundGen R₀ (C₀ * τ ^ 2) := opNormBoundGen_hermExp_sub_lin hH₀ hK₀ hτ0 hτK₀
    have hR₁ : opNormBoundGen R₁ (C₁ * τ ^ 2) := hC₁ τ hτ0 hτ_le1
    have hRH : opNormBoundGen R_H (C_H * τ ^ 2) := opNormBoundGen_hermExp_sub_lin hH hK hτ0 hτK
    have halg : hermExp hH₀ τ * finProd (fun j : Fin r => (1 : Matrix ι ι ℂ) - (τ : ℂ) • B j) -
        hermExp hH τ =
        (1 - (τ : ℂ) • H₀) * R₁ + R₀ * (1 - (τ : ℂ) • S_B) + R₀ * R₁ +
          ((τ ^ 2 : ℝ) : ℂ) • (H₀ * S_B) - R_H := by
      have hE0 : hermExp hH₀ τ = (1 - (τ : ℂ) • H₀) + R₀ := by dsimp [R₀]; abel
      have hP1 : finProd (fun j : Fin r => (1 : Matrix ι ι ℂ) - (τ : ℂ) • B j) =
          (1 - (τ : ℂ) • S_B) + R₁ := by dsimp [R₁]; abel
      have hEH : hermExp hH τ = (1 - (τ : ℂ) • H) + R_H := by dsimp [R_H]; abel
      rw [hE0, hP1, hEH, hsplit]
      change ((1 - (τ : ℂ) • H₀) + R₀) * ((1 - (τ : ℂ) • S_B) + R₁) -
          ((1 - (τ : ℂ) • (H₀ + S_B)) + R_H) = _
      simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, sq, Complex.ofReal_mul]
      abel
    rw [halg]
    have h1H₀ : opNormBoundGen ((1 : Matrix ι ι ℂ) - (τ : ℂ) • H₀) (1 + K₀) := by
      have h := opNormBoundGen_smul (τ : ℂ) hK₀
      rw [Complex.norm_real, Real.norm_of_nonneg hτ0] at h
      exact opNormBoundGen_mono (opNormBoundGen_sub opNormBoundGen_one h) (by nlinarith [hK₀.1])
    have h1SB : opNormBoundGen ((1 : Matrix ι ι ℂ) - (τ : ℂ) • S_B) (1 + (r : ℝ) * K_B) := by
      have h := opNormBoundGen_smul (τ : ℂ) hSB
      rw [Complex.norm_real, Real.norm_of_nonneg hτ0] at h
      exact opNormBoundGen_mono (opNormBoundGen_sub opNormBoundGen_one h)
        (by nlinarith [mul_nonneg (Nat.cast_nonneg r) hK_B0])
    have hτ2_le1 : τ ^ 2 ≤ 1 := by nlinarith
    have hb1 := opNormBoundGen_mul h1H₀ hR₁
    have hb2 := opNormBoundGen_mul hR₀ h1SB
    have hb3 : opNormBoundGen (R₀ * R₁) (C₀ * C₁ * τ ^ 2) := by
      refine opNormBoundGen_mono (opNormBoundGen_mul hR₀ hR₁) ?_
      have hC0 : 0 ≤ C₀ := by dsimp [C₀]; positivity
      calc C₀ * τ ^ 2 * (C₁ * τ ^ 2) = C₀ * C₁ * τ ^ 2 * τ ^ 2 := by ring
        _ ≤ C₀ * C₁ * τ ^ 2 * 1 := mul_le_mul_of_nonneg_left hτ2_le1 (by positivity)
        _ = C₀ * C₁ * τ ^ 2 := mul_one _
    have hb4 : opNormBoundGen (((τ ^ 2 : ℝ) : ℂ) • (H₀ * S_B)) (K₀ * ((r : ℝ) * K_B) * τ ^ 2) := by
      have h := opNormBoundGen_smul ((τ ^ 2 : ℝ) : ℂ) (opNormBoundGen_mul hK₀ hSB)
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg τ)] at h
      exact opNormBoundGen_mono h (by nlinarith)
    exact opNormBoundGen_mono
      (opNormBoundGen_sub (opNormBoundGen_add (opNormBoundGen_add (opNormBoundGen_add hb1 hb2) hb3) hb4) hRH)
      (by dsimp [C_step]; ring_nf; exact le_rfl)
  -- Now bound `|(((P(t/s))^s).trace).re - partFn hH t| ≤ const / s` for large `s`!
  set D_const := (Fintype.card ι : ℝ) * (Real.exp (M * t) * C_step * t ^ 2)
  have hmain : ∀ᶠ s : ℕ in atTop,
      |(((hermExp hH₀ (t / (s : ℝ)) *
          finProd (fun j : Fin r => (1 : Matrix ι ι ℂ) - ((t / (s : ℝ) : ℝ) : ℂ) • B j)) ^ s).trace).re -
        partFn hH t| ≤ D_const / (s : ℝ) := by
    obtain ⟨S₀, hS₀⟩ := exists_nat_gt (t * K_max)
    refine Filter.eventually_atTop.mpr ⟨max S₀ 1, fun s hs => ?_⟩
    have hs1 : 0 < s := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hs)
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
    set τ := t / (s : ℝ)
    have hτ0 : 0 ≤ τ := div_nonneg ht hs_pos.le
    have hτ1 : τ ≤ 1 / K_max := by
      have hsS : t * K_max < (s : ℝ) := lt_of_lt_of_le hS₀
        (Nat.cast_le.mpr (le_trans (le_max_left _ _) hs))
      rw [div_le_div_iff₀ hs_pos hKmax_pos, one_mul]
      exact hsS.le
    set A := hermExp hH₀ τ * finProd (fun j : Fin r => (1 : Matrix ι ι ℂ) - (τ : ℂ) • B j)
    set E := hermExp hH τ
    have hA_norm : opNormBoundGen A (Real.exp (M * τ)) := by
      have h1 := opNormBoundGen_hermExp hH₀ hK₀ hτ0
      have h2 := opNormBoundGen_finProd_one_sub B hK_B0 hB hτ0
      refine opNormBoundGen_mono (opNormBoundGen_mul h1 h2) ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hM : K₀ + (r : ℝ) * K_B ≤ M := le_max_right _ _
      nlinarith
    have hE_norm : opNormBoundGen E (Real.exp (M * τ)) := by
      refine opNormBoundGen_mono (opNormBoundGen_hermExp hH hK hτ0) ?_
      refine Real.exp_le_exp.mpr ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hτ0
    have hdiff_norm : opNormBoundGen (A ^ s - E ^ s) (Real.exp (M * t) * C_step * t ^ 2 / (s : ℝ)) := by
      rw [ring_pow_sub_pow A E s]
      have hterm : ∀ k : Fin s,
          opNormBoundGen (A ^ k.val * (A - E) * E ^ (s - 1 - k.val))
            (Real.exp (M * t) * C_step * τ ^ 2) := fun k => by
        have h1 := opNormBoundGen_pow hA_norm k.val
        have h2 := hstep_err τ hτ0 hτ1
        have h3 := opNormBoundGen_pow hE_norm (s - 1 - k.val)
        refine opNormBoundGen_mono (opNormBoundGen_mul (opNormBoundGen_mul h1 h2) h3) ?_
        have hpow : (Real.exp (M * τ)) ^ k.val * (Real.exp (M * τ)) ^ (s - 1 - k.val) ≤
            Real.exp (M * t) := by
          rw [← pow_add, ← Real.exp_nat_mul]
          refine Real.exp_le_exp.mpr ?_
          have hadd : k.val + (s - 1 - k.val) = s - 1 := by omega
          rw [hadd]
          have hle : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (Nat.sub_le s 1)
          have hst : (s : ℝ) * (M * τ) = M * t := by
            dsimp [τ]; field_simp [hs_pos.ne']
          calc ((s - 1 : ℕ) : ℝ) * (M * τ) ≤ (s : ℝ) * (M * τ) :=
                mul_le_mul_of_nonneg_right hle (mul_nonneg hM0 hτ0)
            _ = M * t := hst
        calc (Real.exp (M * τ)) ^ k.val * (C_step * τ ^ 2) * (Real.exp (M * τ)) ^ (s - 1 - k.val)
            = ((Real.exp (M * τ)) ^ k.val * (Real.exp (M * τ)) ^ (s - 1 - k.val)) * (C_step * τ ^ 2) := by
                ring
          _ ≤ Real.exp (M * t) * (C_step * τ ^ 2) :=
                mul_le_mul_of_nonneg_right hpow (by positivity)
          _ = Real.exp (M * t) * C_step * τ ^ 2 := by ring
      have hsum := opNormBoundGen_sum Finset.univ
        (fun k : Fin s => A ^ k.val * (A - E) * E ^ (s - 1 - k.val))
        (fun _ => Real.exp (M * t) * C_step * τ ^ 2)
        (fun k _ => hterm k)
      refine opNormBoundGen_mono hsum ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [τ]
      field_simp [hs_pos.ne']
      exact le_rfl
    have hEs : E ^ s = hermExp hH t := hermExp_pow_div hH t hs1
    rw [partFn_eq_trace_re, ← hEs]
    have htr_sub : ((A ^ s).trace).re - ((E ^ s).trace).re = (((A ^ s - E ^ s).trace).re) := by
      rw [Matrix.trace_sub, Complex.sub_re]
    rw [htr_sub]
    calc |(((A ^ s - E ^ s).trace).re)|
        ≤ (Fintype.card ι : ℝ) * (Real.exp (M * t) * C_step * t ^ 2 / (s : ℝ)) :=
          abs_re_trace_le_of_opNormBoundGen hdiff_norm
      _ = D_const / (s : ℝ) := by dsimp [D_const]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Tendsto (fun s : ℕ => D_const / (s : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := D_const)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hev_lt : ∀ᶠ s : ℕ in atTop, D_const / (s : ℝ) < ε :=
    hlim.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hmain.and hev_lt)
  refine ⟨N, fun s hs => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hN s hs).1 (hN s hs).2

/-- **Trotter Limit for Open Chain**: `(T_t^{(s)})^m_{f_s, f_s} → Y_m(t)` as `s → ∞`. -/
theorem tendsto_transferMat_pow_freeHist (m : ℕ) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s : ℕ => ((transferMat s t) ^ m) (freeHist s) (freeHist s))
      atTop (nhds (openPartFn m t)) := by
  have heq : (fun s : ℕ => ((transferMat s t) ^ m) (freeHist s) (freeHist s)) =
      (fun s : ℕ =>
        (((hermExp (cellSumHam_isHermitian m) (t / (s : ℝ)) *
            finProd (fun j : Fin (m - 1) =>
              (1 : Matrix (ChainIdx m) (ChainIdx m) ℂ) -
                ((t / (s : ℝ) : ℝ) : ℂ) •
                  chainConnector m ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩)) ^ s).trace).re) := by
    funext s
    rw [transferMat_pow_freeHist s m hm ht]
    unfold openTrotterStep
    rw [chainKron_cellProp_eq_hermExp]
  rw [heq]
  exact tendsto_trotter_trace (cellSumHam_isHermitian m)
    (fun j : Fin (m - 1) => chainConnector m ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩)
    (openChainHam_isHermitian m) rfl ht

/-- **Trotter Limit for Closed Ring**: `Tr((T_t^{(s)})^m) → Z_m(t)` as `s → ∞`. -/
theorem tendsto_transferMat_pow_trace (m : ℕ) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s : ℕ => ((transferMat s t) ^ m).trace)
      atTop (nhds (ringPartFn m hm t)) := by
  have heq : (fun s : ℕ => ((transferMat s t) ^ m).trace) =
      (fun s : ℕ =>
        (((hermExp (cellSumHam_isHermitian m) (t / (s : ℝ)) *
            finProd (fun j : Fin m =>
              (1 : Matrix (ChainIdx m) (ChainIdx m) ℂ) -
                ((t / (s : ℝ) : ℝ) : ℂ) •
                  chainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩)) ^ s).trace).re) := by
    funext s
    rw [transferMat_pow_trace s m hm ht]
    unfold ringTrotterStep
    rw [chainKron_cellProp_eq_hermExp]
  rw [heq]
  have hsplit : ringChainHam m hm = cellSumHam m +
      ∑ j : Fin m, chainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩ := by
    cases m with
    | zero => omega
    | succ k =>
      unfold ringChainHam openChainHam cellSumHam
      rw [add_assoc]
      congr 1
      rw [Fin.sum_univ_castSucc]
      have hsum_eq :
          (∑ j : Fin k, chainConnector (k + 1) ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩) =
          ∑ j : Fin k, chainConnector (k + 1) j.castSucc
            ⟨(j.castSucc.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ :=
        Finset.sum_congr rfl fun j _ =>
          congrArg (chainConnector (k + 1) j.castSucc)
            (Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : j.val + 1 < k + 1)]))
      have hlast_eq :
          chainConnector (k + 1) ⟨k, by omega⟩ ⟨0, Nat.succ_pos k⟩ =
          chainConnector (k + 1) (Fin.last k)
            ⟨((Fin.last k).val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ :=
        congrArg (chainConnector (k + 1) (Fin.last k)) (Fin.ext (by simp))
      exact congrArg₂ (· + ·) hsum_eq hlast_eq
  exact tendsto_trotter_trace (cellSumHam_isHermitian m)
    (fun j : Fin m => chainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩)
    (ringChainHam_isHermitian m hm) hsplit ht

/-! ## Section 2: Limiting Transfer Spectral Norm `transferLambda t` & Eigenbasis Inequalities -/

/-- Spectral norm `‖T_t^{(s)}‖ = max_i |θ_i|` of the real symmetric transfer matrix `T_t^{(s)}`. -/
def transferNorm (s : ℕ) (t : ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty
    (fun i : HistIdx s => |(transferMat_isHermitian s t).eigenvalues i|)

lemma transferNorm_nonneg (s : ℕ) (t : ℝ) : 0 ≤ transferNorm s t :=
  le_trans (abs_nonneg _)
    (Finset.le_sup' (fun i : HistIdx s => |(transferMat_isHermitian s t).eigenvalues i|)
      (Finset.mem_univ (freeHist s)))

lemma abs_eig_le_transferNorm (s : ℕ) (t : ℝ) (i : HistIdx s) :
    |(transferMat_isHermitian s t).eigenvalues i| ≤ transferNorm s t :=
  Finset.le_sup' (fun j : HistIdx s => |(transferMat_isHermitian s t).eigenvalues j|)
    (Finset.mem_univ i)

lemma exists_eig_abs_eq_transferNorm (s : ℕ) (t : ℝ) :
    ∃ i₀ : HistIdx s, |(transferMat_isHermitian s t).eigenvalues i₀| = transferNorm s t := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : HistIdx s => |(transferMat_isHermitian s t).eigenvalues i|)
  exact ⟨i₀, hi₀.symm⟩

private lemma real_herm_pow_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : T.IsHermitian) :
    ∀ m : ℕ,
      T ^ m = (hT.eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal (fun i => (hT.eigenvalues i) ^ m) *
        (hT.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ
  | 0 => by
    have hdiag : Matrix.diagonal (fun _ : ι => (1 : ℝ)) = 1 := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    simp only [pow_zero, hdiag, Matrix.mul_one]
    exact (Unitary.coe_mul_star_self hT.eigenvectorUnitary).symm
  | m + 1 => by
    set U : Matrix ι ι ℝ := (hT.eigenvectorUnitary : Matrix ι ι ℝ)
    have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hT.eigenvectorUnitary
    have hspec : T = U * Matrix.diagonal hT.eigenvalues * Uᴴ := by
      have h := hT.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using h
    rw [pow_succ, real_herm_pow_decomp hT m]
    conv_lhs => arg 2; rw [hspec]
    calc U * Matrix.diagonal (fun i => hT.eigenvalues i ^ m) * Uᴴ *
          (U * Matrix.diagonal hT.eigenvalues * Uᴴ)
        = U * Matrix.diagonal (fun i => hT.eigenvalues i ^ m) * (Uᴴ * U) *
            Matrix.diagonal hT.eigenvalues * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => hT.eigenvalues i ^ m) *
            Matrix.diagonal hT.eigenvalues) * Uᴴ := by
            rw [hU2, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => hT.eigenvalues i ^ (m + 1)) * Uᴴ := by
            rw [diagonal_mul_diagonal]
            exact congrArg (fun M => U * M * Uᴴ) (congrArg Matrix.diagonal (funext fun i => (pow_succ _ _).symm))

lemma transferMat_pow_trace_eq_sum_eig (s : ℕ) (t : ℝ) (m : ℕ) :
    ((transferMat s t) ^ m).trace =
      ∑ i : HistIdx s, ((transferMat_isHermitian s t).eigenvalues i) ^ m := by
  set hT := transferMat_isHermitian s t
  set U : Matrix (HistIdx s) (HistIdx s) ℝ := (hT.eigenvectorUnitary : Matrix (HistIdx s) (HistIdx s) ℝ)
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hT.eigenvectorUnitary
  rw [real_herm_pow_decomp hT m, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag]

/-- Squared coordinate weights `w_i = (U_{f_s, i})^2 ≥ 0` of `f_s` in the eigenbasis of `T_t^{(s)}`. -/
def freeHistWeight (s : ℕ) (t : ℝ) (i : HistIdx s) : ℝ :=
  ((transferMat_isHermitian s t).eigenvectorUnitary : Matrix (HistIdx s) (HistIdx s) ℝ)
    (freeHist s) i ^ 2

lemma freeHistWeight_nonneg (s : ℕ) (t : ℝ) (i : HistIdx s) : 0 ≤ freeHistWeight s t i :=
  sq_nonneg _

lemma sum_freeHistWeight (s : ℕ) (t : ℝ) : ∑ i : HistIdx s, freeHistWeight s t i = 1 := by
  set hT := transferMat_isHermitian s t
  set U : Matrix (HistIdx s) (HistIdx s) ℝ := (hT.eigenvectorUnitary : Matrix (HistIdx s) (HistIdx s) ℝ)
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hT.eigenvectorUnitary
  have h := congr_fun (congr_fun hU1 (freeHist s)) (freeHist s)
  simpa [Matrix.mul_apply, freeHistWeight, sq, U] using h

lemma transferMat_pow_freeHist_eq_sum_eig (s : ℕ) (t : ℝ) (m : ℕ) :
    ((transferMat s t) ^ m) (freeHist s) (freeHist s) =
      ∑ i : HistIdx s, freeHistWeight s t i * ((transferMat_isHermitian s t).eigenvalues i) ^ m := by
  set hT := transferMat_isHermitian s t
  set U : Matrix (HistIdx s) (HistIdx s) ℝ := (hT.eigenvectorUnitary : Matrix (HistIdx s) (HistIdx s) ℝ)
  rw [real_herm_pow_decomp hT m, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, conjTranspose_apply, star_trivial, freeHistWeight]
  refine Finset.sum_congr rfl fun i _ => by ring

/-! ### Finite-`s` Transfer-Matrix Moment Inequalities -/

private lemma transferNorm_pow_even_le_trace (s : ℕ) (t : ℝ) {k : ℕ} (_hk : 1 ≤ k) :
    (transferNorm s t) ^ (2 * k) ≤ ((transferMat s t) ^ (2 * k)).trace := by
  obtain ⟨i₀, hi₀⟩ := exists_eig_abs_eq_transferNorm s t
  rw [transferMat_pow_trace_eq_sum_eig]
  have hnn : ∀ i : HistIdx s, 0 ≤ ((transferMat_isHermitian s t).eigenvalues i) ^ (2 * k) := fun i => by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hle := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i₀)
  have heq : ((transferMat_isHermitian s t).eigenvalues i₀) ^ (2 * k) =
      (transferNorm s t) ^ (2 * k) := by
    rw [← hi₀, pow_mul, pow_mul, sq_abs]
  linarith

private lemma trace_even_le_transferNorm_mul_trace2 (s : ℕ) (t : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((transferMat s t) ^ (2 * k)).trace ≤
      (transferNorm s t) ^ (2 * k - 2) * ((transferMat s t) ^ 2).trace := by
  rw [transferMat_pow_trace_eq_sum_eig, transferMat_pow_trace_eq_sum_eig, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hsplit : 2 * k = (2 * k - 2) + 2 := by omega
  have heven : Even (2 * k - 2) := ⟨k - 1, by omega⟩
  rw [hsplit, pow_add]
  have h1 : ((transferMat_isHermitian s t).eigenvalues i) ^ (2 * k - 2) ≤
      (transferNorm s t) ^ (2 * k - 2) := by
    rw [← heven.pow_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_eig_le_transferNorm s t i) _
  exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

private lemma trace_add_le_transferNorm_mul (s : ℕ) (t : ℝ) {k : ℕ} (hk : Even k) (m : ℕ) :
    ((transferMat s t) ^ (k + m)).trace ≤
      (transferNorm s t) ^ m * ((transferMat s t) ^ k).trace := by
  rw [transferMat_pow_trace_eq_sum_eig, transferMat_pow_trace_eq_sum_eig, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [pow_add]
  have hki : 0 ≤ ((transferMat_isHermitian s t).eigenvalues i) ^ k := by
    rw [← hk.pow_abs]; exact pow_nonneg (abs_nonneg _) k
  have hmi : ((transferMat_isHermitian s t).eigenvalues i) ^ m ≤ (transferNorm s t) ^ m := by
    calc ((transferMat_isHermitian s t).eigenvalues i) ^ m
        ≤ |((transferMat_isHermitian s t).eigenvalues i) ^ m| := le_abs_self _
      _ = |(transferMat_isHermitian s t).eigenvalues i| ^ m := abs_pow _ _
      _ ≤ (transferNorm s t) ^ m :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_eig_le_transferNorm s t i) m
  calc ((transferMat_isHermitian s t).eigenvalues i) ^ k *
        ((transferMat_isHermitian s t).eigenvalues i) ^ m
      ≤ ((transferMat_isHermitian s t).eigenvalues i) ^ k * (transferNorm s t) ^ m :=
        mul_le_mul_of_nonneg_left hmi hki
    _ = (transferNorm s t) ^ m * ((transferMat_isHermitian s t).eigenvalues i) ^ k := mul_comm _ _

private lemma sum_pow_le_pow_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) :
    ∀ b : ℕ, 1 ≤ b → ∑ i ∈ S, (f i) ^ b ≤ (∑ i ∈ S, f i) ^ b
  | 0, hb => by omega
  | 1, _ => by simp
  | b + 2, _ => by
    have hih := sum_pow_le_pow_sum S f hf (b + 1) (by omega)
    have hsum_nn : 0 ≤ ∑ i ∈ S, f i := Finset.sum_nonneg hf
    calc ∑ i ∈ S, (f i) ^ (b + 2)
        = ∑ i ∈ S, f i * (f i) ^ (b + 1) := by
          refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']
      _ ≤ ∑ i ∈ S, (∑ j ∈ S, f j) * (f i) ^ (b + 1) := by
          refine Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_right (Finset.single_le_sum hf hi) (pow_nonneg (hf i hi) _)
      _ = (∑ j ∈ S, f j) * ∑ i ∈ S, (f i) ^ (b + 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ (∑ j ∈ S, f j) * (∑ i ∈ S, f i) ^ (b + 1) := mul_le_mul_of_nonneg_left hih hsum_nn
      _ = (∑ i ∈ S, f i) ^ (b + 2) := (pow_succ' _ _).symm

private lemma trace_mul_le_pow_trace (s : ℕ) (t : ℝ) {a b : ℕ} (ha : Even a) (hb : 1 ≤ b) :
    ((transferMat s t) ^ (a * b)).trace ≤ (((transferMat s t) ^ a).trace) ^ b := by
  rw [transferMat_pow_trace_eq_sum_eig, transferMat_pow_trace_eq_sum_eig]
  simp_rw [pow_mul]
  refine sum_pow_le_pow_sum Finset.univ (fun i => ((transferMat_isHermitian s t).eigenvalues i) ^ a)
    (fun i _ => by rw [← ha.pow_abs]; exact pow_nonneg (abs_nonneg _) a) b hb

private lemma freeHist_le_transferNorm_mul (s : ℕ) (t : ℝ) {k m : ℕ} (hkm : k ≤ m) (hk : Even k) :
    ((transferMat s t) ^ m) (freeHist s) (freeHist s) ≤
      (transferNorm s t) ^ (m - k) * ((transferMat s t) ^ k) (freeHist s) (freeHist s) := by
  rw [transferMat_pow_freeHist_eq_sum_eig, transferMat_pow_freeHist_eq_sum_eig, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hsplit : m = k + (m - k) := by omega
  conv_lhs => rw [hsplit, pow_add]
  have hki : 0 ≤ ((transferMat_isHermitian s t).eigenvalues i) ^ k := by
    rw [← hk.pow_abs]; exact pow_nonneg (abs_nonneg _) k
  have hmi : ((transferMat_isHermitian s t).eigenvalues i) ^ (m - k) ≤
      (transferNorm s t) ^ (m - k) := by
    calc ((transferMat_isHermitian s t).eigenvalues i) ^ (m - k)
        ≤ |((transferMat_isHermitian s t).eigenvalues i) ^ (m - k)| := le_abs_self _
      _ = |(transferMat_isHermitian s t).eigenvalues i| ^ (m - k) := abs_pow _ _
      _ ≤ (transferNorm s t) ^ (m - k) :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_eig_le_transferNorm s t i) _
  have hwi : 0 ≤ freeHistWeight s t i := freeHistWeight_nonneg s t i
  calc freeHistWeight s t i *
        (((transferMat_isHermitian s t).eigenvalues i) ^ k *
          ((transferMat_isHermitian s t).eigenvalues i) ^ (m - k))
      ≤ freeHistWeight s t i *
        (((transferMat_isHermitian s t).eigenvalues i) ^ k * (transferNorm s t) ^ (m - k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmi hki) hwi
    _ = (transferNorm s t) ^ (m - k) *
        (freeHistWeight s t i * ((transferMat_isHermitian s t).eigenvalues i) ^ k) := by ring

private lemma trace_double_le_sq_sub (s : ℕ) (t : ℝ) {n : ℕ} (hn : Even n) :
    ((transferMat s t) ^ (2 * n)).trace ≤
      (transferNorm s t) ^ (2 * n) + (((transferMat s t) ^ n).trace - (transferNorm s t) ^ n) ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := exists_eig_abs_eq_transferNorm s t
  set θ := (transferMat_isHermitian s t).eigenvalues
  have hnn : ∀ i : HistIdx s, 0 ≤ (θ i) ^ n := fun i => by
    rw [← hn.pow_abs]; exact pow_nonneg (abs_nonneg _) n
  have hi₀_pow : (θ i₀) ^ n = (transferNorm s t) ^ n := by
    rw [← hn.pow_abs, hi₀]
  have htr_n : ((transferMat s t) ^ n).trace =
      (transferNorm s t) ^ n + ∑ i ∈ Finset.univ.erase i₀, (θ i) ^ n := by
    rw [transferMat_pow_trace_eq_sum_eig, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀_pow]
  have htr_2n : ((transferMat s t) ^ (2 * n)).trace =
      (transferNorm s t) ^ (2 * n) + ∑ i ∈ Finset.univ.erase i₀, ((θ i) ^ n) ^ 2 := by
    rw [transferMat_pow_trace_eq_sum_eig, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h2 : ∀ x : ℝ, x ^ (2 * n) = (x ^ n) ^ 2 := fun x => by rw [mul_comm, pow_mul]
    simp only [h2]
    rw [hi₀_pow]
  have hrest : ∑ i ∈ Finset.univ.erase i₀, ((θ i) ^ n) ^ 2 ≤
      (∑ i ∈ Finset.univ.erase i₀, (θ i) ^ n) ^ 2 :=
    sum_pow_le_pow_sum (Finset.univ.erase i₀) (fun i => (θ i) ^ n) (fun i _ => hnn i) 2 (by omega)
  have hsub : ((transferMat s t) ^ n).trace - (transferNorm s t) ^ n =
      ∑ i ∈ Finset.univ.erase i₀, (θ i) ^ n := by linarith
  rw [← hsub] at hrest
  linarith

/-! ### Existence and Uniqueness of the Limiting Transfer Spectral Norm `transferLambda t` -/

lemma openPartFn_eq_partFn (m : ℕ) (t : ℝ) :
    openPartFn m t = partFn (openChainHam_isHermitian m) t := rfl

lemma ringPartFn_eq_partFn (m : ℕ) (hm : 0 < m) (t : ℝ) :
    ringPartFn m hm t = partFn (ringChainHam_isHermitian m hm) t := rfl

lemma openPartFn_pos (m : ℕ) (t : ℝ) : 0 < openPartFn m t :=
  partFn_pos (openChainHam_isHermitian m) t

lemma ringPartFn_pos (m : ℕ) (hm : 0 < m) (t : ℝ) : 0 < ringPartFn m hm t :=
  partFn_pos (ringChainHam_isHermitian m hm) t

lemma ringPartFn_proof_irrel {m : ℕ} (h1 h2 : 0 < m) (t : ℝ) :
    ringPartFn m h1 t = ringPartFn m h2 t := rfl

lemma ringPartFn_congr_m {m₁ m₂ : ℕ} (hm : m₁ = m₂) (h1 : 0 < m₁) (h2 : 0 < m₂) (t : ℝ) :
    ringPartFn m₁ h1 t = ringPartFn m₂ h2 t := by subst hm; rfl

lemma partFn_two_mul_le_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    partFn hH (2 * t) ≤ (partFn hH t) ^ 2 := by
  unfold partFn
  have hsq : ∀ i : ι, Real.exp (-(2 * t) * hH.eigenvalues i) =
      (Real.exp (-t * hH.eigenvalues i)) ^ 2 := fun i => by
    rw [sq, ← Real.exp_add]; congr 1; ring
  simp_rw [hsq]
  exact sum_pow_le_pow_sum Finset.univ (fun i => Real.exp (-t * hH.eigenvalues i))
    (fun i _ => (Real.exp_pos _).le) 2 (by omega)

lemma openPartFn_two_mul_le_sq (m : ℕ) (t : ℝ) :
    openPartFn m (2 * t) ≤ (openPartFn m t) ^ 2 :=
  partFn_two_mul_le_sq (openChainHam_isHermitian m) t

lemma ringPartFn_two_mul_le_sq (m : ℕ) (hm : 0 < m) (t : ℝ) :
    ringPartFn m hm (2 * t) ≤ (ringPartFn m hm t) ^ 2 :=
  partFn_two_mul_le_sq (ringChainHam_isHermitian m hm) t

attribute [local irreducible] openPartFn ringPartFn

theorem existsUnique_transferLambda {t : ℝ} (ht : 0 ≤ t) :
    ∃! lam : ℝ, 0 < lam ∧ Tendsto (fun s : ℕ => transferNorm s t) atTop (nhds lam) := by
  let Z : ∀ k : ℕ, 1 ≤ k → ℝ := fun k hk => ringPartFn (2 * k) (by omega) t
  have hZpos : ∀ (k : ℕ) (hk : 1 ≤ k), 0 < Z k hk := fun k hk => ringPartFn_pos (2 * k) (by omega) t
  have hZlim : ∀ (k : ℕ) (hk : 1 ≤ k),
      Tendsto (fun s : ℕ => ((transferMat s t) ^ (2 * k)).trace) atTop (nhds (Z k hk)) :=
    fun k hk => tendsto_transferMat_pow_trace (2 * k) (by omega) ht
  set Z2 : ℝ := ringPartFn 2 Nat.two_pos t
  have hZ2_pos : 0 < Z2 := ringPartFn_pos 2 Nat.two_pos t
  have hZ2_lim : Tendsto (fun s : ℕ => ((transferMat s t) ^ 2).trace) atTop (nhds Z2) :=
    tendsto_transferMat_pow_trace 2 Nat.two_pos ht
  let U : ℕ → ℝ := fun k => if hk : 2 ≤ k then (Z k (by omega)) ^ ((2 * (k : ℝ))⁻¹) else 0
  let L : ℕ → ℝ := fun k => if hk : 2 ≤ k then (Z k (by omega) / Z2) ^ ((2 * (k : ℝ) - 2)⁻¹) else 0
  -- Finite-`s` sandwich: for `k ≥ 2`, eventually `(T^{2k}/T^2)^(1/(2k-2)) ≤ transferNorm s t ≤ (T^{2k})^(1/(2k))`
  have hL_ev : ∀ (k : ℕ) (hk : 2 ≤ k), ∀ᶠ s : ℕ in atTop,
      (((transferMat s t) ^ (2 * k)).trace / ((transferMat s t) ^ 2).trace) ^ ((2 * (k : ℝ) - 2)⁻¹) ≤
        transferNorm s t := by
    intro k hk
    have hev2 : ∀ᶠ s : ℕ in atTop, 0 < ((transferMat s t) ^ 2).trace :=
      hZ2_lim.eventually (lt_mem_nhds hZ2_pos)
    have hevk : ∀ᶠ s : ℕ in atTop, 0 < ((transferMat s t) ^ (2 * k)).trace :=
      (hZlim k (by omega)).eventually (lt_mem_nhds (hZpos k (by omega)))
    filter_upwards [hev2, hevk] with s hs2 hsk
    have hbound := trace_even_le_transferNorm_mul_trace2 s t (k := k) (by omega)
    have hdiv : ((transferMat s t) ^ (2 * k)).trace / ((transferMat s t) ^ 2).trace ≤
        (transferNorm s t) ^ (2 * k - 2) := (div_le_iff₀ hs2).mpr hbound
    have hcast : ((2 * k - 2 : ℕ) : ℝ) = (2 * (k : ℝ) - 2 : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * k)]; push_cast; rfl
    have hpos_exp : (0 : ℝ) < (2 * (k : ℝ) - 2 : ℝ) := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk; linarith
    calc (((transferMat s t) ^ (2 * k)).trace / ((transferMat s t) ^ 2).trace) ^ ((2 * (k : ℝ) - 2)⁻¹)
        ≤ ((transferNorm s t) ^ (2 * k - 2)) ^ ((2 * (k : ℝ) - 2)⁻¹) :=
          Real.rpow_le_rpow (div_nonneg hsk.le hs2.le) hdiv (inv_nonneg.mpr hpos_exp.le)
      _ = ((transferNorm s t) ^ (2 * (k : ℝ) - 2 : ℝ)) ^ ((2 * (k : ℝ) - 2)⁻¹) := by
          rw [← Real.rpow_natCast, hcast]
      _ = transferNorm s t := by
          rw [← Real.rpow_mul (transferNorm_nonneg s t), mul_inv_cancel₀ hpos_exp.ne', Real.rpow_one]
  have hU_ev : ∀ (k : ℕ) (hk : 2 ≤ k), ∀ᶠ s : ℕ in atTop,
      transferNorm s t ≤ (((transferMat s t) ^ (2 * k)).trace) ^ ((2 * (k : ℝ))⁻¹) := by
    intro k hk
    have hevk : ∀ᶠ s : ℕ in atTop, 0 < ((transferMat s t) ^ (2 * k)).trace :=
      (hZlim k (by omega)).eventually (lt_mem_nhds (hZpos k (by omega)))
    filter_upwards [hevk] with s hsk
    have hbound := transferNorm_pow_even_le_trace s t (k := k) (by omega)
    have hpos_exp : (0 : ℝ) < (2 * (k : ℝ)) := by positivity
    calc transferNorm s t
        = ((transferNorm s t) ^ (2 * (k : ℝ))) ^ ((2 * (k : ℝ))⁻¹) := by
            rw [← Real.rpow_mul (transferNorm_nonneg s t), mul_inv_cancel₀ hpos_exp.ne', Real.rpow_one]
      _ = ((transferNorm s t) ^ (2 * k)) ^ ((2 * (k : ℝ))⁻¹) := by
            rw [← Real.rpow_natCast]; push_cast; rfl
      _ ≤ (((transferMat s t) ^ (2 * k)).trace) ^ ((2 * (k : ℝ))⁻¹) :=
            Real.rpow_le_rpow (pow_nonneg (transferNorm_nonneg s t) _) hbound
              (inv_nonneg.mpr hpos_exp.le)
  have hL_tendsto : ∀ (k : ℕ) (hk : 2 ≤ k),
      Tendsto (fun s : ℕ =>
        (((transferMat s t) ^ (2 * k)).trace / ((transferMat s t) ^ 2).trace) ^ ((2 * (k : ℝ) - 2)⁻¹))
        atTop (nhds (L k)) := by
    intro k hk
    simp only [L, dite_eq_left hk]
    have hdiv := (hZlim k (by omega)).div hZ2_lim hZ2_pos.ne'
    exact hdiv.rpow_const (Or.inl (div_pos (hZpos k (by omega)) hZ2_pos).ne')
  have hU_tendsto : ∀ (k : ℕ) (hk : 2 ≤ k),
      Tendsto (fun s : ℕ => (((transferMat s t) ^ (2 * k)).trace) ^ ((2 * (k : ℝ))⁻¹))
        atTop (nhds (U k)) := by
    intro k hk
    simp only [U, dite_eq_left hk]
    exact (hZlim k (by omega)).rpow_const (Or.inl (hZpos k (by omega)).ne')
  -- `L j ≤ U k` for all `j, k ≥ 2`
  have hLU : ∀ j k, 2 ≤ j → 2 ≤ k → L j ≤ U k := by
    intro j k hj hk
    refine le_of_tendsto_of_tendsto (hL_tendsto j hj) (hU_tendsto k hk) ?_
    filter_upwards [hL_ev j hj, hU_ev k hk] with s h1 h2
    exact le_trans h1 h2
  have hU_pos : ∀ k (hk : 2 ≤ k), 0 < U k := fun k hk => by
    simp only [U, dite_eq_left hk]
    exact Real.rpow_pos_of_pos (hZpos k (by omega)) _
  have hL_pos : ∀ k (hk : 2 ≤ k), 0 < L k := fun k hk => by
    simp only [L, dite_eq_left hk]
    exact Real.rpow_pos_of_pos (div_pos (hZpos k (by omega)) hZ2_pos) _
  -- `U k ^ 2 ≤ Z2` for all `k ≥ 2`
  have hU_sq_le : ∀ k (hk : 2 ≤ k), (U k) ^ 2 ≤ Z2 := by
    intro k hk
    have hZk_le : Z k (by omega) ≤ Z2 ^ k := by
      refine le_of_tendsto_of_tendsto' (hZlim k (by omega)) (hZ2_lim.pow k) fun s => ?_
      exact trace_mul_le_pow_trace s t (a := 2) (b := k) (by exact ⟨1, rfl⟩) (by omega)
    have hUk_le : U k ≤ Z2 ^ ((2 : ℝ)⁻¹) := by
      simp only [U, dite_eq_left hk]
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      calc (Z k (by omega)) ^ ((2 * k : ℝ)⁻¹)
          ≤ (Z2 ^ k) ^ ((2 * k : ℝ)⁻¹) :=
            Real.rpow_le_rpow (hZpos k (by omega)).le hZk_le (by positivity)
        _ = (Z2 ^ (k : ℝ)) ^ ((2 * k : ℝ)⁻¹) := by rw [Real.rpow_natCast]
        _ = Z2 ^ ((k : ℝ) * (2 * k : ℝ)⁻¹) := by rw [← Real.rpow_mul hZ2_pos.le]
        _ = Z2 ^ ((2 : ℝ)⁻¹) := by congr 1; field_simp [hkpos.ne']
    calc (U k) ^ 2 ≤ (Z2 ^ ((2 : ℝ)⁻¹)) ^ 2 :=
          pow_le_pow_left₀ (hU_pos k hk).le hUk_le 2
      _ = (Z2 ^ ((2 : ℝ)⁻¹)) ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      _ = Z2 := by rw [← Real.rpow_mul hZ2_pos.le]; norm_num
  -- Exact identity `L k = U k * (U k ^ 2 / Z2) ^ ((2k - 2)⁻¹)`
  have hL_eq : ∀ k (hk : 2 ≤ k),
      L k = U k * ((U k) ^ 2 / Z2) ^ ((2 * (k : ℝ) - 2)⁻¹) := by
    intro k hk
    have hpos_exp : (0 : ℝ) < 2 * (k : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk; linarith
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have hUk_pos : 0 < U k := hU_pos k hk
    have hZk_eq : Z k (by omega) = (U k) ^ (2 * (k : ℝ)) := by
      simp only [U, dite_eq_left hk]
      rw [← Real.rpow_mul (hZpos k (by omega)).le, inv_mul_cancel₀ h2k_pos.ne', Real.rpow_one]
    have hdiv_eq : Z k (by omega) / Z2 = (U k) ^ (2 * (k : ℝ) - 2) * ((U k) ^ 2 / Z2) := by
      rw [hZk_eq]
      have hsplit : (U k) ^ (2 * (k : ℝ)) = (U k) ^ (2 * (k : ℝ) - 2) * (U k) ^ 2 := by
        rw [← Real.rpow_natCast (U k) 2, ← Real.rpow_add hUk_pos]
        congr 1; push_cast; ring
      rw [hsplit, mul_div_assoc]
    simp only [L, dite_eq_left hk]
    rw [hdiv_eq, Real.mul_rpow (Real.rpow_nonneg hUk_pos.le _) (div_nonneg (sq_nonneg _) hZ2_pos.le),
      ← Real.rpow_mul hUk_pos.le, mul_inv_cancel₀ hpos_exp.ne', Real.rpow_one]
  set c_min := L 2
  set c_max := Real.sqrt Z2
  have hcmin_pos : 0 < c_min := hL_pos 2 (by omega)
  have hcmax_pos : 0 < c_max := Real.sqrt_pos.mpr hZ2_pos
  set q := c_min ^ 2 / Z2
  have hq_pos : 0 < q := div_pos (sq_pos_of_pos hcmin_pos) hZ2_pos
  have hU_ge_cmin : ∀ k (hk : 2 ≤ k), c_min ≤ U k := fun k hk => hLU 2 k (by omega) hk
  have hU_le_cmax : ∀ k (hk : 2 ≤ k), U k ≤ c_max := fun k hk => by
    rw [← Real.sqrt_sq (hU_pos k hk).le]
    exact Real.sqrt_le_sqrt (hU_sq_le k hk)
  have hU_sub_L : ∀ k (hk : 2 ≤ k),
      U k - L k ≤ c_max * (1 - q ^ ((2 * (k : ℝ) - 2)⁻¹)) := by
    intro k hk
    have hpos_exp : (0 : ℝ) < 2 * (k : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk; linarith
    have hq_le : q ≤ (U k) ^ 2 / Z2 := by
      refine div_le_div_of_nonneg_right ?_ hZ2_pos.le
      exact pow_le_pow_left₀ hcmin_pos.le (hU_ge_cmin k hk) 2
    have hpow_le : q ^ ((2 * (k : ℝ) - 2)⁻¹) ≤ ((U k) ^ 2 / Z2) ^ ((2 * (k : ℝ) - 2)⁻¹) :=
      Real.rpow_le_rpow hq_pos.le hq_le (inv_nonneg.mpr hpos_exp.le)
    have hq_le1 : q ≤ 1 := by
      have h1 : (U k) ^ 2 / Z2 ≤ 1 := (div_le_one hZ2_pos).mpr (hU_sq_le k hk)
      exact le_trans hq_le h1
    have h1_sub : 0 ≤ 1 - q ^ ((2 * (k : ℝ) - 2)⁻¹) := by
      have : q ^ ((2 * (k : ℝ) - 2)⁻¹) ≤ 1 :=
        Real.rpow_le_one hq_pos.le hq_le1 (inv_nonneg.mpr hpos_exp.le)
      linarith
    rw [hL_eq k hk]
    calc U k - U k * ((U k) ^ 2 / Z2) ^ ((2 * (k : ℝ) - 2)⁻¹)
        = U k * (1 - ((U k) ^ 2 / Z2) ^ ((2 * (k : ℝ) - 2)⁻¹)) := by ring
      _ ≤ U k * (1 - q ^ ((2 * (k : ℝ) - 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left (by linarith) (hU_pos k hk).le
      _ ≤ c_max * (1 - q ^ ((2 * (k : ℝ) - 2)⁻¹)) :=
          mul_le_mul_of_nonneg_right (hU_le_cmax k hk) h1_sub
  -- `c_max * (1 - q ^ ((2k - 2)⁻¹)) → 0` as `k → ∞`
  have hgap_zero : Tendsto (fun k : ℕ => c_max * (1 - q ^ ((2 * (k : ℝ) - 2)⁻¹))) atTop (nhds 0) := by
    have hexp_zero : Tendsto (fun k : ℕ => (2 * (k : ℝ) - 2)⁻¹) atTop (nhds 0) := by
      have hlin : Tendsto (fun k : ℕ => 2 * (k : ℝ) - 2) atTop atTop :=
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
          tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
      exact tendsto_inv_atTop_zero.comp hlin
    have hq_one : Tendsto (fun k : ℕ => q ^ ((2 * (k : ℝ) - 2)⁻¹)) atTop (nhds 1) := by
      have h := (Real.continuousAt_const_rpow hq_pos.ne').tendsto.comp hexp_zero
      simpa [Function.comp_def] using h
    have hsub : Tendsto (fun k : ℕ => 1 - q ^ ((2 * (k : ℝ) - 2)⁻¹)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hq_one
    simpa using (tendsto_const_nhds (x := c_max)).mul hsub
  let S_L : Set ℝ := { r : ℝ | ∃ k : ℕ, 2 ≤ k ∧ L k = r }
  have hSL_ne : S_L.Nonempty := ⟨L 2, 2, by omega, rfl⟩
  have hSL_bdd : BddAbove S_L := ⟨U 2, fun r ⟨j, hj, hr⟩ => hr ▸ hLU j 2 hj (by omega)⟩
  set lam := sSup S_L
  have hL_le_lam : ∀ k, 2 ≤ k → L k ≤ lam := fun k hk => le_csSup hSL_bdd ⟨k, hk, rfl⟩
  have hlam_le_U : ∀ k, 2 ≤ k → lam ≤ U k := fun k hk =>
    csSup_le hSL_ne fun r ⟨j, hj, hr⟩ => hr ▸ hLU j k hj hk
  have hlam_pos : 0 < lam := lt_of_lt_of_le hcmin_pos (hL_le_lam 2 (by omega))
  have htend : Tendsto (fun s : ℕ => transferNorm s t) atTop (nhds lam) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev_k : ∀ᶠ k : ℕ in atTop, c_max * (1 - q ^ ((2 * (k : ℝ) - 2)⁻¹)) < ε / 2 :=
      hgap_zero.eventually (gt_mem_nhds (half_pos hε))
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev_k
    let k := max K 2
    have hk2 : 2 ≤ k := le_max_right _ _
    have hUL_lt : U k - L k < ε / 2 :=
      lt_of_le_of_lt (hU_sub_L k hk2) (hK k (le_max_left _ _))
    have hL_gt : lam - ε < L k := by linarith [hlam_le_U k hk2]
    have hU_lt : U k < lam + ε := by linarith [hL_le_lam k hk2]
    have hevL : ∀ᶠ s : ℕ in atTop,
        lam - ε < (((transferMat s t) ^ (2 * k)).trace / ((transferMat s t) ^ 2).trace) ^
          ((2 * (k : ℝ) - 2)⁻¹) :=
      (hL_tendsto k hk2).eventually (lt_mem_nhds hL_gt)
    have hevU : ∀ᶠ s : ℕ in atTop,
        (((transferMat s t) ^ (2 * k)).trace) ^ ((2 * (k : ℝ))⁻¹) < lam + ε :=
      (hU_tendsto k hk2).eventually (gt_mem_nhds hU_lt)
    have hev := ((hevL.and (hL_ev k hk2)).and ((hU_ev k hk2).and hevU))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    refine ⟨N, fun s hs => ?_⟩
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hN s hs
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ⟨lam, ⟨hlam_pos, htend⟩, fun lam' ⟨_, htend'⟩ => tendsto_nhds_unique htend' htend⟩

/-- Limiting transfer-matrix spectral norm `λ_t = lim_{s → ∞} ‖T_t^{(s)}‖`. -/
def transferLambda (t : ℝ) : ℝ :=
  if h : 0 ≤ t then (existsUnique_transferLambda h).choose else 0

lemma transferLambda_pos {t : ℝ} (ht : 0 ≤ t) : 0 < transferLambda t := by
  simp only [transferLambda, dite_eq_left ht]
  exact (existsUnique_transferLambda ht).choose_spec.1.1

lemma tendsto_transferNorm {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s : ℕ => transferNorm s t) atTop (nhds (transferLambda t)) := by
  simp only [transferLambda, dite_eq_left ht]
  exact (existsUnique_transferLambda ht).choose_spec.1.2

/-! ### Limit Transfer-Matrix & Partition-Function Inequalities -/

lemma transferLambda_pow_le_ringPartFn {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    (transferLambda t) ^ (2 * k) ≤ ringPartFn (2 * k) (by omega) t :=
  le_of_tendsto_of_tendsto' ((tendsto_transferNorm ht).pow (2 * k))
    (tendsto_transferMat_pow_trace (2 * k) (by omega) ht)
    (fun s => transferNorm_pow_even_le_trace s t hk)

lemma ringPartFn_le_transferLambda_pow {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    ringPartFn (2 * k) (by omega) t ≤
      (transferLambda t) ^ (2 * k - 2) * ringPartFn 2 Nat.two_pos t :=
  le_of_tendsto_of_tendsto' (tendsto_transferMat_pow_trace (2 * k) (by omega) ht)
    (((tendsto_transferNorm ht).pow (2 * k - 2)).mul
      (tendsto_transferMat_pow_trace 2 Nat.two_pos ht))
    (fun s => trace_even_le_transferNorm_mul_trace2 s t hk)

lemma transferLambda_two_mul_le_sq {t : ℝ} (ht : 0 ≤ t) :
    transferLambda (2 * t) ≤ (transferLambda t) ^ 2 := by
  have ht2 : 0 ≤ 2 * t := by linarith
  have hlt_pos : 0 < transferLambda t := transferLambda_pos ht
  have hlt2_pos : 0 < transferLambda (2 * t) := transferLambda_pos ht2
  have hZ2_pos := ringPartFn_pos 2 Nat.two_pos t
  have hbound : ∀ k : ℕ, 1 ≤ k →
      transferLambda (2 * t) ≤
        (transferLambda t) ^ ((2 * (k : ℝ) - 2) / (k : ℝ)) *
          (ringPartFn 2 Nat.two_pos t) ^ ((k : ℝ)⁻¹) := by
    intro k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2kpos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have h1 : (transferLambda (2 * t)) ^ (2 * k) ≤
        ((transferLambda t) ^ (2 * k - 2) * ringPartFn 2 Nat.two_pos t) ^ 2 :=
      calc (transferLambda (2 * t)) ^ (2 * k)
          ≤ ringPartFn (2 * k) (by omega) (2 * t) := transferLambda_pow_le_ringPartFn hk ht2
        _ ≤ (ringPartFn (2 * k) (by omega) t) ^ 2 := ringPartFn_two_mul_le_sq (2 * k) (by omega) t
        _ ≤ ((transferLambda t) ^ (2 * k - 2) * ringPartFn 2 Nat.two_pos t) ^ 2 :=
            pow_le_pow_left₀ (ringPartFn_pos _ _ _).le (ringPartFn_le_transferLambda_pow hk ht) 2
    have h2' := Real.rpow_le_rpow (pow_nonneg hlt2_pos.le _) h1 (inv_nonneg.mpr h2kpos.le)
    have hlhs : ((transferLambda (2 * t)) ^ (2 * k)) ^ ((2 * (k : ℝ))⁻¹) = transferLambda (2 * t) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlt2_pos.le]
      push_cast; rw [mul_inv_cancel₀ h2kpos.ne', Real.rpow_one]
    have hrhs : (((transferLambda t) ^ (2 * k - 2) * ringPartFn 2 Nat.two_pos t) ^ 2) ^
          ((2 * (k : ℝ))⁻¹) =
        (transferLambda t) ^ ((2 * (k : ℝ) - 2) / (k : ℝ)) *
          (ringPartFn 2 Nat.two_pos t) ^ ((k : ℝ)⁻¹) := by
      rw [mul_pow, Real.mul_rpow (pow_nonneg (pow_nonneg hlt_pos.le _) _) (sq_nonneg _)]
      congr 1
      · rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hlt_pos.le]
        congr 1
        have hsub : ((2 * k - 2 : ℕ) : ℝ) = 2 * (k : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ 2 * k)]; push_cast; rfl
        push_cast; rw [hsub]; field_simp [hkpos.ne']
      · rw [← Real.rpow_natCast, ← Real.rpow_mul hZ2_pos.le]
        congr 1; push_cast; field_simp [hkpos.ne']
    rw [hlhs, hrhs] at h2'
    exact h2'
  have hexp_lim : Tendsto (fun k : ℕ => (2 * (k : ℝ) - 2) / (k : ℝ)) atTop (nhds 2) := by
    have heq : ∀ᶠ k : ℕ in atTop, (2 * (k : ℝ) - 2) / (k : ℝ) = 2 - 2 * (k : ℝ)⁻¹ := by
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk0]
    refine Filter.Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
    have h0 : Tendsto (fun k : ℕ => 2 * (k : ℝ)⁻¹) atTop (nhds 0) := by
      simpa [Function.comp_def] using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub h0
  have hrhs_lim : Tendsto
      (fun k : ℕ => (transferLambda t) ^ ((2 * (k : ℝ) - 2) / (k : ℝ)) *
        (ringPartFn 2 Nat.two_pos t) ^ ((k : ℝ)⁻¹))
      atTop (nhds ((transferLambda t) ^ 2)) := by
    have h1 : Tendsto (fun k : ℕ => (transferLambda t) ^ ((2 * (k : ℝ) - 2) / (k : ℝ)))
        atTop (nhds ((transferLambda t) ^ (2 : ℝ))) :=
      (Real.continuousAt_const_rpow hlt_pos.ne').tendsto.comp hexp_lim
    have h2lim : Tendsto (fun k : ℕ => (ringPartFn 2 Nat.two_pos t) ^ ((k : ℝ)⁻¹))
        atTop (nhds 1) := by
      have h := (Real.continuousAt_const_rpow hZ2_pos.ne').tendsto.comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      simpa [Function.comp_def] using h
    have hprod := h1.mul h2lim
    simpa [Real.rpow_two] using hprod
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  exact hbound k hk

lemma ringPartFn_add_le {k : ℕ} (hk0 : 0 < k) (hk : Even k) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ringPartFn (k + m) (by omega) t ≤ (transferLambda t) ^ m * ringPartFn k hk0 t :=
  le_of_tendsto_of_tendsto' (tendsto_transferMat_pow_trace (k + m) (by omega) ht)
    (((tendsto_transferNorm ht).pow m).mul (tendsto_transferMat_pow_trace k hk0 ht))
    (fun s => trace_add_le_transferNorm_mul s t hk m)

lemma ringPartFn_mul_le_pow {a b : ℕ} (ha0 : 0 < a) (ha : Even a) (hb : 1 ≤ b)
    {t : ℝ} (ht : 0 ≤ t) :
    ringPartFn (a * b) (Nat.mul_pos ha0 (by omega)) t ≤ (ringPartFn a ha0 t) ^ b :=
  le_of_tendsto_of_tendsto'
    (tendsto_transferMat_pow_trace (a * b) (Nat.mul_pos ha0 (by omega)) ht)
    ((tendsto_transferMat_pow_trace a ha0 ht).pow b)
    (fun s => trace_mul_le_pow_trace s t ha hb)

lemma openPartFn_le_transferLambda_mul {k m : ℕ} (hk0 : 0 < k) (hkm : k ≤ m) (hk : Even k)
    {t : ℝ} (ht : 0 ≤ t) :
    openPartFn m t ≤ (transferLambda t) ^ (m - k) * openPartFn k t :=
  le_of_tendsto_of_tendsto' (tendsto_transferMat_pow_freeHist m (by omega) ht)
    (((tendsto_transferNorm ht).pow (m - k)).mul (tendsto_transferMat_pow_freeHist k hk0 ht))
    (fun s => freeHist_le_transferNorm_mul s t hkm hk)

lemma openPartFn_two_mul_le_transferLambda {n : ℕ} (hn0 : 0 < n) (hn : Even n)
    {t : ℝ} (ht : 0 ≤ t) :
    openPartFn (2 * n) t ≤ (transferLambda t) ^ n * openPartFn n t := by
  simpa [two_mul] using openPartFn_le_transferLambda_mul hn0 (by omega : n ≤ 2 * n) hn ht

lemma ringPartFn_double_le {n : ℕ} (hn0 : 0 < n) (hn : Even n) {t : ℝ} (ht : 0 ≤ t) :
    ringPartFn (2 * n) (by omega) t ≤
      (transferLambda t) ^ (2 * n) + (ringPartFn n hn0 t - (transferLambda t) ^ n) ^ 2 :=
  le_of_tendsto_of_tendsto' (tendsto_transferMat_pow_trace (2 * n) (by omega) ht)
    (((tendsto_transferNorm ht).pow (2 * n)).add
      (((tendsto_transferMat_pow_trace n hn0 ht).sub ((tendsto_transferNorm ht).pow n)).pow 2))
    (fun s => trace_double_le_sq_sub s t hn)

/-! ### Finite-`s` Leading-Eigenvalue Positivity & Limit Eigenbasis Inequalities -/

/-- **A.2 Limit Eigenbasis Inequality**:
    For any `n ≥ 4` divisible by 4 and `t ≥ 0`, with `L = λ_t^n` and `R = √((Z_n(t) - L) / L)`,
    `Y_n(t)/L - Y_{2n}(t)/L^2 ≤ (R + R^2) * (Y_{n/2}(t)/√L - Y_n(t)/L)`. -/
lemma openPartFn_quartic_diff_le {n : ℕ} (hn4 : 4 ≤ n) (h4 : 4 ∣ n) {t : ℝ} (ht : 0 ≤ t) :
    let L := (transferLambda t) ^ n
    let R := Real.sqrt ((ringPartFn n (by omega) t - L) / L)
    openPartFn n t / L - openPartFn (2 * n) t / L ^ 2 ≤
      (R + R ^ 2) * (openPartFn (n / 2) t / Real.sqrt L - openPartFn n t / L) := by
  intro L R
  obtain ⟨q, hnq⟩ := h4
  have hn_even : Even n := ⟨2 * q, by omega⟩
  have hhalf_even : Even (n / 2) := ⟨q, by omega⟩
  have hL_pos : 0 < L := pow_pos (transferLambda_pos ht) n
  have hsqrtL_eq : Real.sqrt L = (transferLambda t) ^ (n / 2) := by
    have hsq : L = ((transferLambda t) ^ (n / 2)) ^ 2 := by
      dsimp [L]; rw [← pow_mul]; congr 1; omega
    rw [hsq, Real.sqrt_sq (pow_nonneg (transferLambda_pos ht).le _)]
  -- Finite-`s` inequality
  have hfin : ∀ᶠ s : ℕ in atTop,
      let μ := transferNorm s t
      let Ls := μ ^ n
      let Rs := Real.sqrt ((((transferMat s t) ^ n).trace - Ls) / Ls)
      ((transferMat s t) ^ n) (freeHist s) (freeHist s) / Ls -
        ((transferMat s t) ^ (2 * n)) (freeHist s) (freeHist s) / Ls ^ 2 ≤
      (Rs + Rs ^ 2) *
        (((transferMat s t) ^ (n / 2)) (freeHist s) (freeHist s) / μ ^ (n / 2) -
          ((transferMat s t) ^ n) (freeHist s) (freeHist s) / Ls) := by
    have hev_pos : ∀ᶠ s : ℕ in atTop, 0 < transferNorm s t :=
      (tendsto_transferNorm ht).eventually (lt_mem_nhds (transferLambda_pos ht))
    filter_upwards [hev_pos] with s hμ_pos
    dsimp only
    set μ := transferNorm s t
    set Ls := μ ^ n
    set Rs := Real.sqrt ((((transferMat s t) ^ n).trace - Ls) / Ls)
    have hLs_pos : 0 < Ls := pow_pos hμ_pos n
    have hμh_pos : 0 < μ ^ (n / 2) := pow_pos hμ_pos (n / 2)
    have hLs_eq : Ls = (μ ^ (n / 2)) ^ 2 := by dsimp [Ls]; rw [← pow_mul]; congr 1; omega
    obtain ⟨i₀, hi₀⟩ := exists_eig_abs_eq_transferNorm s t
    set θ := (transferMat_isHermitian s t).eigenvalues
    let y : HistIdx s → ℝ := fun i => (θ i / μ) ^ (n / 2)
    have hy_nn : ∀ i, 0 ≤ y i := fun i => by
      dsimp only [y]; rw [← hhalf_even.pow_abs]; exact pow_nonneg (abs_nonneg _) _
    have hy_le1 : ∀ i, y i ≤ 1 := fun i => by
      dsimp only [y]; rw [← hhalf_even.pow_abs, abs_div, abs_of_pos hμ_pos]
      exact pow_le_one₀ (div_nonneg (abs_nonneg _) hμ_pos.le)
        ((div_le_one hμ_pos).mpr (abs_eig_le_transferNorm s t i))
    have hy_i0 : y i₀ = 1 := by
      dsimp only [y]; rw [← hhalf_even.pow_abs, abs_div, abs_of_pos hμ_pos, hi₀,
        div_self hμ_pos.ne', one_pow]
    have hrest_eq : (((transferMat s t) ^ n).trace - Ls) / Ls =
        ∑ i ∈ Finset.univ.erase i₀, (y i) ^ 2 := by
      have hi₀_pow : (θ i₀) ^ n = Ls := by rw [← hn_even.pow_abs, hi₀]
      rw [transferMat_pow_trace_eq_sum_eig, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        hi₀_pow, add_sub_cancel_left, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [y, Ls]
      rw [← pow_mul, show n / 2 * 2 = n by omega, div_pow]
    have hy_le_Rs : ∀ i, i ≠ i₀ → y i ≤ Rs := fun i hi => by
      have hsq : (y i) ^ 2 ≤ (((transferMat s t) ^ n).trace - Ls) / Ls := by
        rw [hrest_eq]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (y j))
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      rw [← Real.sqrt_sq (hy_nn i)]
      exact Real.sqrt_le_sqrt hsq
    have hpt : ∀ i : HistIdx s,
        (y i) ^ 2 - (y i) ^ 4 ≤ (Rs + Rs ^ 2) * (y i - (y i) ^ 2) := fun i => by
      by_cases hi : i = i₀
      · subst hi; rw [hy_i0]; ring_nf; exact le_rfl
      · have hle : y i ≤ Rs := hy_le_Rs i hi
        have h1 : y i + (y i) ^ 2 ≤ Rs + Rs ^ 2 := by
          have := pow_le_pow_left₀ (hy_nn i) hle 2; linarith
        have h2 : 0 ≤ y i - (y i) ^ 2 := by nlinarith [hy_nn i, hy_le1 i]
        have hid : (y i) ^ 2 - (y i) ^ 4 = (y i + (y i) ^ 2) * (y i - (y i) ^ 2) := by ring
        rw [hid]
        exact mul_le_mul_of_nonneg_right h1 h2
    have hsum_ineq :
        ∑ i : HistIdx s, freeHistWeight s t i * ((y i) ^ 2 - (y i) ^ 4) ≤
          ∑ i : HistIdx s, freeHistWeight s t i * ((Rs + Rs ^ 2) * (y i - (y i) ^ 2)) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hpt i) (freeHistWeight_nonneg s t i)
    have hM1 : ∑ i : HistIdx s, freeHistWeight s t i * y i =
        ((transferMat s t) ^ (n / 2)) (freeHist s) (freeHist s) / μ ^ (n / 2) := by
      rw [transferMat_pow_freeHist_eq_sum_eig, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [y]; rw [div_pow, mul_div_assoc]
    have hM2 : ∑ i : HistIdx s, freeHistWeight s t i * (y i) ^ 2 =
        ((transferMat s t) ^ n) (freeHist s) (freeHist s) / Ls := by
      rw [transferMat_pow_freeHist_eq_sum_eig, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [y, Ls]; rw [← pow_mul, show n / 2 * 2 = n by omega, div_pow, mul_div_assoc]
    have hM4 : ∑ i : HistIdx s, freeHistWeight s t i * (y i) ^ 4 =
        ((transferMat s t) ^ (2 * n)) (freeHist s) (freeHist s) / Ls ^ 2 := by
      rw [transferMat_pow_freeHist_eq_sum_eig, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [y, Ls]
      rw [← pow_mul, ← pow_mul, show n / 2 * 4 = 2 * n by omega, show n * 2 = 2 * n by omega,
        div_pow, mul_div_assoc]
    have hlhs_eq : ∑ i : HistIdx s, freeHistWeight s t i * ((y i) ^ 2 - (y i) ^ 4) =
        ((transferMat s t) ^ n) (freeHist s) (freeHist s) / Ls -
          ((transferMat s t) ^ (2 * n)) (freeHist s) (freeHist s) / Ls ^ 2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hM2, hM4]
    have hrhs_eq : ∑ i : HistIdx s, freeHistWeight s t i * ((Rs + Rs ^ 2) * (y i - (y i) ^ 2)) =
        (Rs + Rs ^ 2) *
          (((transferMat s t) ^ (n / 2)) (freeHist s) (freeHist s) / μ ^ (n / 2) -
            ((transferMat s t) ^ n) (freeHist s) (freeHist s) / Ls) := by
      have hre : ∀ i, freeHistWeight s t i * ((Rs + Rs ^ 2) * (y i - (y i) ^ 2)) =
          (Rs + Rs ^ 2) * (freeHistWeight s t i * y i - freeHistWeight s t i * (y i) ^ 2) :=
        fun i => by ring
      simp_rw [hre, ← Finset.mul_sum, Finset.sum_sub_distrib, hM1, hM2]
    rw [← hlhs_eq, ← hrhs_eq]
    exact hsum_ineq
  -- Pass `s → ∞`!
  have hLs_lim : Tendsto (fun s : ℕ => (transferNorm s t) ^ n) atTop (nhds L) :=
    (tendsto_transferNorm ht).pow n
  have hRs_lim : Tendsto
      (fun s : ℕ => Real.sqrt ((((transferMat s t) ^ n).trace - (transferNorm s t) ^ n) /
        (transferNorm s t) ^ n)) atTop (nhds R) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (((tendsto_transferMat_pow_trace n (by omega) ht).sub hLs_lim).div hLs_lim hL_pos.ne')
  have hlhs_lim : Tendsto (fun s : ℕ =>
      ((transferMat s t) ^ n) (freeHist s) (freeHist s) / (transferNorm s t) ^ n -
        ((transferMat s t) ^ (2 * n)) (freeHist s) (freeHist s) / ((transferNorm s t) ^ n) ^ 2)
      atTop (nhds (openPartFn n t / L - openPartFn (2 * n) t / L ^ 2)) :=
    ((tendsto_transferMat_pow_freeHist n (by omega) ht).div hLs_lim hL_pos.ne').sub
      ((tendsto_transferMat_pow_freeHist (2 * n) (by omega) ht).div (hLs_lim.pow 2)
        (pow_ne_zero 2 hL_pos.ne'))
  have hrhs_lim : Tendsto (fun s : ℕ =>
      (Real.sqrt ((((transferMat s t) ^ n).trace - (transferNorm s t) ^ n) /
          (transferNorm s t) ^ n) +
        (Real.sqrt ((((transferMat s t) ^ n).trace - (transferNorm s t) ^ n) /
          (transferNorm s t) ^ n)) ^ 2) *
      (((transferMat s t) ^ (n / 2)) (freeHist s) (freeHist s) / (transferNorm s t) ^ (n / 2) -
        ((transferMat s t) ^ n) (freeHist s) (freeHist s) / (transferNorm s t) ^ n))
      atTop (nhds ((R + R ^ 2) * (openPartFn (n / 2) t / Real.sqrt L - openPartFn n t / L))) := by
    rw [hsqrtL_eq]
    exact (hRs_lim.add (hRs_lim.pow 2)).mul
      (((tendsto_transferMat_pow_freeHist (n / 2) (by omega) ht).div
          ((tendsto_transferNorm ht).pow (n / 2)) (pow_ne_zero _ (transferLambda_pos ht).ne')).sub
        ((tendsto_transferMat_pow_freeHist n (by omega) ht).div hLs_lim hL_pos.ne'))
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hfin

/-- **Finite-`s` Leading-Eigenvalue Positivity**:
    Whenever `Z_n(t) < 2 λ_t^n` (for even `n ≥ 2`), for all sufficiently large `s`,
    `0 < ‖T_t^{(s)}‖` and the leading eigenvalue achieving `‖T_t^{(s)}‖` is strictly positive
    (`θ_{i₀} = +‖T_t^{(s)}‖`). -/
theorem eventually_leading_eig_pos {n : ℕ} (hn2 : 2 ≤ n) (hn : Even n) {t : ℝ} (ht : 0 ≤ t)
    (hgap : ringPartFn n (by omega) t < 2 * (transferLambda t) ^ n) :
    ∀ᶠ s : ℕ in atTop,
      0 < transferNorm s t ∧
        ∃ i₀ : HistIdx s, (transferMat_isHermitian s t).eigenvalues i₀ = transferNorm s t := by
  have hL_pos : 0 < (transferLambda t) ^ n := pow_pos (transferLambda_pos ht) n
  have hrat_lt : (ringPartFn n (by omega) t - (transferLambda t) ^ n) / (transferLambda t) ^ n < 1 := by
    rw [div_lt_one hL_pos]; linarith
  have hLs_lim : Tendsto (fun s : ℕ => (transferNorm s t) ^ n) atTop (nhds ((transferLambda t) ^ n)) :=
    (tendsto_transferNorm ht).pow n
  have hev_pos : ∀ᶠ s : ℕ in atTop, 0 < transferNorm s t :=
    (tendsto_transferNorm ht).eventually (lt_mem_nhds (transferLambda_pos ht))
  have hev_rat : ∀ᶠ s : ℕ in atTop,
      (((transferMat s t) ^ n).trace - (transferNorm s t) ^ n) / (transferNorm s t) ^ n < 1 :=
    (((tendsto_transferMat_pow_trace n (by omega) ht).sub hLs_lim).div hLs_lim hL_pos.ne').eventually
      (gt_mem_nhds hrat_lt)
  have hev_odd : ∀ᶠ s : ℕ in atTop, 0 < ((transferMat s t) ^ (n + 1)).trace :=
    (tendsto_transferMat_pow_trace (n + 1) (by omega) ht).eventually
      (lt_mem_nhds (ringPartFn_pos (n + 1) (by omega) t))
  filter_upwards [hev_pos, hev_rat, hev_odd] with s hμ_pos hrat hodd
  refine ⟨hμ_pos, ?_⟩
  obtain ⟨i₀, hi₀⟩ := exists_eig_abs_eq_transferNorm s t
  refine ⟨i₀, ?_⟩
  set θ := (transferMat_isHermitian s t).eigenvalues
  set μ := transferNorm s t
  rcases eq_or_eq_neg_of_abs_eq hi₀ with hpos | hneg
  · exact hpos
  · exfalso
    have hμn_pos : 0 < μ ^ n := pow_pos hμ_pos n
    have hμm_pos : 0 < μ ^ (n + 1) := pow_pos hμ_pos (n + 1)
    have hi₀_n : (θ i₀) ^ n = μ ^ n := by rw [← hn.pow_abs, hi₀]
    have hodd_n1 : Odd (n + 1) := hn.add_one
    have hi₀_n1 : (θ i₀) ^ (n + 1) = -(μ ^ (n + 1)) := by
      rw [hneg, hodd_n1.neg_pow]
    have htr_n : ∑ i ∈ Finset.univ.erase i₀, |θ i / μ| ^ n =
        (((transferMat s t) ^ n).trace - μ ^ n) / μ ^ n := by
      rw [transferMat_pow_trace_eq_sum_eig, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        hi₀_n, add_sub_cancel_left, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_div, abs_of_pos hμ_pos, div_pow, hn.pow_abs]
    have htr_n1 : ((transferMat s t) ^ (n + 1)).trace / μ ^ (n + 1) ≤
        -1 + ∑ i ∈ Finset.univ.erase i₀, |θ i / μ| ^ n := by
      rw [transferMat_pow_trace_eq_sum_eig, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        hi₀_n1, add_div, neg_div, div_self hμm_pos.ne', Finset.sum_div]
      refine add_le_add (le_refl (-1)) (Finset.sum_le_sum fun i _ => ?_)
      have habs_le1 : |θ i / μ| ≤ 1 := by
        rw [abs_div, abs_of_pos hμ_pos]
        exact (div_le_one hμ_pos).mpr (abs_eig_le_transferNorm s t i)
      calc (θ i) ^ (n + 1) / μ ^ (n + 1)
          = (θ i / μ) ^ (n + 1) := (div_pow _ _ _).symm
        _ ≤ |(θ i / μ) ^ (n + 1)| := le_abs_self _
        _ = |θ i / μ| ^ (n + 1) := abs_pow _ _
        _ = |θ i / μ| ^ n * |θ i / μ| := pow_succ _ _
        _ ≤ |θ i / μ| ^ n * 1 := mul_le_mul_of_nonneg_left habs_le1 (pow_nonneg (abs_nonneg _) _)
        _ = |θ i / μ| ^ n := mul_one _
    rw [htr_n] at htr_n1
    have hdiv_pos : 0 < ((transferMat s t) ^ (n + 1)).trace / μ ^ (n + 1) := div_pos hodd hμm_pos
    linarith

/-- **A.3 Limit Eigenbasis Inequality**:
    For any `n ≥ 4` divisible by 4, `m ≥ n`, `t ≥ 0`, with `L = λ_t^n` and
    `R = √((Z_n(t) - L) / L) < 1`,
    `|Y_m(t) / (λ_t^{m-n} Y_n(t)) - 1| ≤ 2 (R / (1 - R)) (√L Y_{n/2}(t) / Y_n(t) - 1)`. -/
lemma abs_openPartFn_ratio_sub_one_le {n m : ℕ} (hn4 : 4 ≤ n) (h4 : 4 ∣ n) (hnm : n ≤ m)
    {t : ℝ} (ht : 0 ≤ t)
    (hR_lt1 : Real.sqrt ((ringPartFn n (by omega) t - (transferLambda t) ^ n) /
      (transferLambda t) ^ n) < 1) :
    let L := (transferLambda t) ^ n
    let R := Real.sqrt ((ringPartFn n (by omega) t - L) / L)
    |openPartFn m t / ((transferLambda t) ^ (m - n) * openPartFn n t) - 1| ≤
      2 * (R / (1 - R)) * (Real.sqrt L * openPartFn (n / 2) t / openPartFn n t - 1) := by
  intro L R
  obtain ⟨q, hnq⟩ := h4
  have hn_even : Even n := ⟨2 * q, by omega⟩
  have hhalf_even : Even (n / 2) := ⟨q, by omega⟩
  have hL_pos : 0 < L := pow_pos (transferLambda_pos ht) n
  have hlam_pos : 0 < transferLambda t := transferLambda_pos ht
  have hYn_pos : 0 < openPartFn n t := openPartFn_pos n t
  have hsqrtL_eq : Real.sqrt L = (transferLambda t) ^ (n / 2) := by
    have hsq : L = ((transferLambda t) ^ (n / 2)) ^ 2 := by
      dsimp [L]; rw [← pow_mul]; congr 1; omega
    rw [hsq, Real.sqrt_sq (pow_nonneg hlam_pos.le _)]
  have hZ_lt : ringPartFn n (by omega) t < 2 * L := by
    have hnn : 0 ≤ (ringPartFn n (by omega) t - L) / L := by
      have hle : L ≤ ringPartFn n (by omega) t := by
        dsimp only [L]
        simpa [hnq, show 2 * (2 * q) = 4 * q by omega] using
          transferLambda_pow_le_ringPartFn (k := 2 * q) (by omega) ht
      exact div_nonneg (by linarith) hL_pos.le
    have hsq : (ringPartFn n (by omega) t - L) / L < 1 := by
      have h1 : R ^ 2 < 1 ^ 2 := by nlinarith [Real.sqrt_nonneg ((ringPartFn n (by omega) t - L) / L)]
      rwa [Real.sq_sqrt hnn, one_pow] at h1
    rw [div_lt_one hL_pos] at hsq
    linarith
  -- Finite-`s` unnormalized bound:
  -- `|(T^m)_ff / μ^m - (T^n)_ff / μ^n| ≤ 2 (R_s / (1 - R_s)) ((T^{n/2})_ff / μ^{n/2} - (T^n)_ff / μ^n)`
  have hLs_lim : Tendsto (fun s : ℕ => (transferNorm s t) ^ n) atTop (nhds L) :=
    (tendsto_transferNorm ht).pow n
  have hRs_lim : Tendsto
      (fun s : ℕ => Real.sqrt ((((transferMat s t) ^ n).trace - (transferNorm s t) ^ n) /
        (transferNorm s t) ^ n)) atTop (nhds R) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (((tendsto_transferMat_pow_trace n (by omega) ht).sub hLs_lim).div hLs_lim hL_pos.ne')
  have hfin : ∀ᶠ s : ℕ in atTop,
      let μ := transferNorm s t
      let Ls := μ ^ n
      let Rs := Real.sqrt ((((transferMat s t) ^ n).trace - Ls) / Ls)
      |((transferMat s t) ^ m) (freeHist s) (freeHist s) / μ ^ m -
          ((transferMat s t) ^ n) (freeHist s) (freeHist s) / Ls| ≤
      2 * (Rs / (1 - Rs)) *
        (((transferMat s t) ^ (n / 2)) (freeHist s) (freeHist s) / μ ^ (n / 2) -
          ((transferMat s t) ^ n) (freeHist s) (freeHist s) / Ls) := by
    have hev_lead := eventually_leading_eig_pos (n := n) (by omega) hn_even ht hZ_lt
    have hev_Rs : ∀ᶠ s : ℕ in atTop,
        Real.sqrt ((((transferMat s t) ^ n).trace - (transferNorm s t) ^ n) /
          (transferNorm s t) ^ n) < 1 :=
      hRs_lim.eventually (gt_mem_nhds hR_lt1)
    filter_upwards [hev_lead, hev_Rs] with s ⟨hμ_pos, i₀, hi₀⟩ hRs_lt1
    dsimp only
    set μ := transferNorm s t
    set Ls := μ ^ n
    set Rs := Real.sqrt ((((transferMat s t) ^ n).trace - Ls) / Ls)
    set θ := (transferMat_isHermitian s t).eigenvalues
    let y : HistIdx s → ℝ := fun i => (θ i / μ) ^ (n / 2)
    have hy_nn : ∀ i, 0 ≤ y i := fun i => by
      dsimp only [y]; rw [← hhalf_even.pow_abs]; exact pow_nonneg (abs_nonneg _) _
    have hy_i0 : y i₀ = 1 := by
      dsimp only [y]; rw [hi₀, div_self hμ_pos.ne', one_pow]
    have hrest_eq : (((transferMat s t) ^ n).trace - Ls) / Ls =
        ∑ i ∈ Finset.univ.erase i₀, (y i) ^ 2 := by
      have hi₀_pow : (θ i₀) ^ n = Ls := by rw [hi₀]
      rw [transferMat_pow_trace_eq_sum_eig, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        hi₀_pow, add_sub_cancel_left, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [y, Ls]; rw [← pow_mul, show n / 2 * 2 = n by omega, div_pow]
    have hy_le_Rs : ∀ i, i ≠ i₀ → y i ≤ Rs := fun i hi => by
      have hsq : (y i) ^ 2 ≤ (((transferMat s t) ^ n).trace - Ls) / Ls := by
        rw [hrest_eq]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (y j))
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      rw [← Real.sqrt_sq (hy_nn i)]
      exact Real.sqrt_le_sqrt hsq
    have hdiff_eq :
        ((transferMat s t) ^ m) (freeHist s) (freeHist s) / μ ^ m -
          ((transferMat s t) ^ n) (freeHist s) (freeHist s) / Ls =
        ∑ i ∈ Finset.univ.erase i₀,
          freeHistWeight s t i * ((θ i / μ) ^ m - (θ i / μ) ^ n) := by
      rw [transferMat_pow_freeHist_eq_sum_eig, transferMat_pow_freeHist_eq_sum_eig,
        Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h0 : freeHistWeight s t i₀ * (θ i₀) ^ m / μ ^ m -
          freeHistWeight s t i₀ * (θ i₀) ^ n / Ls = 0 := by
        dsimp only [Ls]
        rw [hi₀, mul_div_cancel_right₀ _ (pow_ne_zero m hμ_pos.ne'),
          mul_div_cancel_right₀ _ (pow_ne_zero n hμ_pos.ne'), sub_self]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Ls]; rw [div_pow, div_pow]; ring
    have h1mRs_pos : 0 < 1 - Rs := sub_pos.mpr hRs_lt1
    have hM_sub :
        ((transferMat s t) ^ (n / 2)) (freeHist s) (freeHist s) / μ ^ (n / 2) -
          ((transferMat s t) ^ n) (freeHist s) (freeHist s) / Ls =
        ∑ i ∈ Finset.univ.erase i₀, freeHistWeight s t i * (y i - (y i) ^ 2) := by
      rw [transferMat_pow_freeHist_eq_sum_eig, transferMat_pow_freeHist_eq_sum_eig,
        Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h0 : freeHistWeight s t i₀ * (θ i₀) ^ (n / 2) / μ ^ (n / 2) -
          freeHistWeight s t i₀ * (θ i₀) ^ n / Ls = 0 := by
        dsimp only [Ls]
        rw [hi₀, mul_div_cancel_right₀ _ (pow_ne_zero _ hμ_pos.ne'),
          mul_div_cancel_right₀ _ (pow_ne_zero n hμ_pos.ne'), sub_self]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [y, Ls]
      rw [← pow_mul, show n / 2 * 2 = n by omega, div_pow, div_pow]; ring
    rw [hdiff_eq, hM_sub, Finset.mul_sum]
    calc |∑ i ∈ Finset.univ.erase i₀, freeHistWeight s t i * ((θ i / μ) ^ m - (θ i / μ) ^ n)|
        ≤ ∑ i ∈ Finset.univ.erase i₀, |freeHistWeight s t i * ((θ i / μ) ^ m - (θ i / μ) ^ n)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.univ.erase i₀, 2 * (Rs / (1 - Rs)) * (freeHistWeight s t i * (y i - (y i) ^ 2)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          have hwi := freeHistWeight_nonneg s t i
          rw [abs_mul, abs_of_nonneg hwi]
          have hyi_le : y i ≤ Rs := hy_le_Rs i hne
          have hyi_lt1 : y i < 1 := lt_of_le_of_lt hyi_le hRs_lt1
          have hratio_le : |θ i / μ| ≤ 1 := by
            rw [abs_div, abs_of_pos hμ_pos]
            exact (div_le_one hμ_pos).mpr (abs_eig_le_transferNorm s t i)
          have hpow_le : |θ i / μ| ^ m ≤ (y i) ^ 2 := by
            have hy2 : (y i) ^ 2 = |θ i / μ| ^ n := by
              dsimp only [y]; rw [← pow_mul, show n / 2 * 2 = n by omega, hn_even.pow_abs]
            rw [hy2]
            exact pow_le_pow_of_le_one (abs_nonneg _) hratio_le hnm
          have hdiff_abs : |(θ i / μ) ^ m - (θ i / μ) ^ n| ≤ 2 * (y i) ^ 2 := by
            have hy2 : (y i) ^ 2 = |θ i / μ| ^ n := by
              dsimp only [y]; rw [← pow_mul, show n / 2 * 2 = n by omega, hn_even.pow_abs]
            calc |(θ i / μ) ^ m - (θ i / μ) ^ n|
                ≤ |(θ i / μ) ^ m| + |(θ i / μ) ^ n| := abs_sub _ _
              _ = |θ i / μ| ^ m + |θ i / μ| ^ n := by rw [abs_pow, abs_pow]
              _ ≤ (y i) ^ 2 + (y i) ^ 2 := add_le_add hpow_le (le_of_eq hy2.symm)
              _ = 2 * (y i) ^ 2 := by ring
          have hy2_le : (y i) ^ 2 ≤ (Rs / (1 - Rs)) * (y i - (y i) ^ 2) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ h1mRs_pos]
            have h1 : (y i) ^ 2 * (1 - Rs) ≤ (y i) ^ 2 * (1 - y i) :=
              mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
            have h2 : (y i) ^ 2 * (1 - y i) ≤ Rs * (y i * (1 - y i)) := by
              have hnn : 0 ≤ y i * (1 - y i) := mul_nonneg (hy_nn i) (by linarith)
              calc (y i) ^ 2 * (1 - y i) = y i * (y i * (1 - y i)) := by ring
                _ ≤ Rs * (y i * (1 - y i)) := mul_le_mul_of_nonneg_right hyi_le hnn
            nlinarith
          calc freeHistWeight s t i * |(θ i / μ) ^ m - (θ i / μ) ^ n|
              ≤ freeHistWeight s t i * (2 * (y i) ^ 2) := mul_le_mul_of_nonneg_left hdiff_abs hwi
            _ ≤ freeHistWeight s t i * (2 * ((Rs / (1 - Rs)) * (y i - (y i) ^ 2))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy2_le (by norm_num)) hwi
            _ = 2 * (Rs / (1 - Rs)) * (freeHistWeight s t i * (y i - (y i) ^ 2)) := by ring
  -- Pass `s → ∞`!
  have h1mR_ne : 1 - R ≠ 0 := (sub_pos.mpr hR_lt1).ne'
  have hlhs_lim : Tendsto (fun s : ℕ =>
      |((transferMat s t) ^ m) (freeHist s) (freeHist s) / (transferNorm s t) ^ m -
        ((transferMat s t) ^ n) (freeHist s) (freeHist s) / (transferNorm s t) ^ n|)
      atTop (nhds (|openPartFn m t / (transferLambda t) ^ m - openPartFn n t / L|)) :=
    (((tendsto_transferMat_pow_freeHist m (by omega) ht).div
        ((tendsto_transferNorm ht).pow m) (pow_ne_zero m hlam_pos.ne')).sub
      ((tendsto_transferMat_pow_freeHist n (by omega) ht).div hLs_lim hL_pos.ne')).abs
  have hrhs_lim : Tendsto (fun s : ℕ =>
      2 * (Real.sqrt ((((transferMat s t) ^ n).trace - (transferNorm s t) ^ n) /
          (transferNorm s t) ^ n) /
        (1 - Real.sqrt ((((transferMat s t) ^ n).trace - (transferNorm s t) ^ n) /
          (transferNorm s t) ^ n))) *
      (((transferMat s t) ^ (n / 2)) (freeHist s) (freeHist s) / (transferNorm s t) ^ (n / 2) -
        ((transferMat s t) ^ n) (freeHist s) (freeHist s) / (transferNorm s t) ^ n))
      atTop (nhds (2 * (R / (1 - R)) * (openPartFn (n / 2) t / Real.sqrt L - openPartFn n t / L))) := by
    rw [hsqrtL_eq]
    exact (tendsto_const_nhds.mul (hRs_lim.div (tendsto_const_nhds.sub hRs_lim) h1mR_ne)).mul
      (((tendsto_transferMat_pow_freeHist (n / 2) (by omega) ht).div
          ((tendsto_transferNorm ht).pow (n / 2)) (pow_ne_zero _ hlam_pos.ne')).sub
        ((tendsto_transferMat_pow_freeHist n (by omega) ht).div hLs_lim hL_pos.ne'))
  have hlim := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hfin
  -- Multiply by `L / openPartFn n t > 0`!
  have hfac_pos : 0 < L / openPartFn n t := div_pos hL_pos hYn_pos
  have hmul := mul_le_mul_of_nonneg_left hlim hfac_pos.le
  have hlhs_rew : L / openPartFn n t *
      |openPartFn m t / (transferLambda t) ^ m - openPartFn n t / L| =
      |openPartFn m t / ((transferLambda t) ^ (m - n) * openPartFn n t) - 1| := by
    rw [← abs_of_pos hfac_pos, ← abs_mul]
    congr 1
    have hpow : (transferLambda t) ^ m = (transferLambda t) ^ (m - n) * L := by
      dsimp only [L]; rw [← pow_add]; congr 1; omega
    rw [hpow]
    have hmn_ne : (transferLambda t) ^ (m - n) ≠ 0 := pow_ne_zero _ hlam_pos.ne'
    field_simp [hL_pos.ne', hYn_pos.ne', hmn_ne]
  have hrhs_rew : L / openPartFn n t *
      (2 * (R / (1 - R)) * (openPartFn (n / 2) t / Real.sqrt L - openPartFn n t / L)) =
      2 * (R / (1 - R)) * (Real.sqrt L * openPartFn (n / 2) t / openPartFn n t - 1) := by
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
    have hsqrt_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
    field_simp [hL_pos.ne', hYn_pos.ne', hsqrt_ne, h1mR_ne]
    linear_combination -R * openPartFn (n / 2) t * hsq
  rw [hlhs_rew, hrhs_rew] at hmul
  exact hmul

/-! ## Section 3: Doubling Bootstrap (`eq:square-boot`, Appendix A.2) -/

/-- **Gibbs Squaring Rule** (Appendix A.2):
    For any Hermitian `H` on nonempty finite `ι` and any `t : ℝ`,
    `1 - Z(4t) / Z(2t)^2 ≤ (1/2) * (Z(t)^2 / Z(2t) - 1)^2`. -/
lemma partFn_squaring_rule {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    1 - partFn hH (4 * t) / (partFn hH (2 * t)) ^ 2 ≤
      (1 / 2 : ℝ) * ((partFn hH t) ^ 2 / partFn hH (2 * t) - 1) ^ 2 := by
  let w : ι → ℝ := fun i => Real.exp (-t * hH.eigenvalues i)
  have hw_nn : ∀ i, 0 ≤ w i := fun i => (Real.exp_pos _).le
  set S1 := ∑ i : ι, w i
  set S2 := ∑ i : ι, (w i) ^ 2
  set S4 := ∑ i : ι, (w i) ^ 4
  have hS1 : partFn hH t = S1 := rfl
  have hS2 : partFn hH (2 * t) = S2 := by
    unfold partFn; refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [w]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hS4 : partFn hH (4 * t) = S4 := by
    unfold partFn; refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [w]; rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hS2_pos : 0 < S2 := by rw [← hS2]; exact partFn_pos hH (2 * t)
  rw [hS1, hS2, hS4]
  let P : Finset (ι × ι) := Finset.univ.filter fun p => p.1 ≠ p.2
  have h1_sub : S1 ^ 2 - S2 = ∑ p ∈ P, w p.1 * w p.2 := by
    have hsq : S1 ^ 2 = ∑ p : ι × ι, w p.1 * w p.2 := by
      dsimp only [S1]; rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
    have hdiag : ∑ p ∈ Finset.univ.filter (fun p : ι × ι => p.1 = p.2), w p.1 * w p.2 = S2 := by
      let e : ι → ι × ι := fun i => (i, i)
      have heq : Finset.univ.filter (fun p : ι × ι => p.1 = p.2) = Finset.univ.image e := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, e, Prod.mk.injEq]
        constructor
        · intro h; exact ⟨a, rfl, h⟩
        · rintro ⟨i, rfl, rfl⟩; rfl
      rw [heq, Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).1)]
      dsimp only [S2, e]; refine Finset.sum_congr rfl fun i _ => (sq (w i)).symm
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ι × ι))
      (fun p : ι × ι => p.1 = p.2) (fun p => w p.1 * w p.2))
    rw [hdiag, ← hsq] at hpart
    have hP : Finset.univ.filter (fun p : ι × ι => ¬ p.1 = p.2) = P := rfl
    rw [hP] at hpart
    linarith
  have h2_sub : S2 ^ 2 - S4 = ∑ p ∈ P, (w p.1 * w p.2) ^ 2 := by
    have hsq : S2 ^ 2 = ∑ p : ι × ι, (w p.1 * w p.2) ^ 2 := by
      dsimp only [S2]; rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hdiag : ∑ p ∈ Finset.univ.filter (fun p : ι × ι => p.1 = p.2), (w p.1 * w p.2) ^ 2 = S4 := by
      let e : ι → ι × ι := fun i => (i, i)
      have heq : Finset.univ.filter (fun p : ι × ι => p.1 = p.2) = Finset.univ.image e := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, e, Prod.mk.injEq]
        constructor
        · intro h; exact ⟨a, rfl, h⟩
        · rintro ⟨i, rfl, rfl⟩; rfl
      rw [heq, Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).1)]
      dsimp only [S4, e]; refine Finset.sum_congr rfl fun i _ => by ring
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ι × ι))
      (fun p : ι × ι => p.1 = p.2) (fun p => (w p.1 * w p.2) ^ 2))
    rw [hdiag, ← hsq] at hpart
    have hP : Finset.univ.filter (fun p : ι × ι => ¬ p.1 = p.2) = P := rfl
    rw [hP] at hpart
    linarith
  have hkey : 2 * (S2 ^ 2 - S4) ≤ (S1 ^ 2 - S2) ^ 2 := by
    rw [h1_sub, h2_sub, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    let p' : ι × ι := (p.2, p.1)
    have hp' : p' ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩
    have hpp' : p ≠ p' := fun h => hne (congrArg Prod.fst h)
    have hsub : ({p, p'} : Finset (ι × ι)) ⊆ P := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ =>
      mul_nonneg (mul_nonneg (hw_nn p.1) (hw_nn p.2)) (mul_nonneg (hw_nn q.1) (hw_nn q.2))
    rw [Finset.sum_pair hpp'] at hle
    have heq : (w p.1 * w p.2) * (w p.1 * w p.2) + (w p.1 * w p.2) * (w p'.1 * w p'.2) =
        2 * (w p.1 * w p.2) ^ 2 := by dsimp [p']; ring
    linarith
  have hS2sq_pos : 0 < 2 * S2 ^ 2 := by positivity
  have hdiv := div_le_div_of_nonneg_right hkey hS2sq_pos.le
  have hlhs : 2 * (S2 ^ 2 - S4) / (2 * S2 ^ 2) = 1 - S4 / S2 ^ 2 := by
    field_simp [hS2_pos.ne']
  have hrhs : (S1 ^ 2 - S2) ^ 2 / (2 * S2 ^ 2) = (1 / 2 : ℝ) * (S1 ^ 2 / S2 - 1) ^ 2 := by
    field_simp [hS2_pos.ne']
  linarith

lemma openPartFn_squaring_rule (m : ℕ) (t : ℝ) :
    1 - openPartFn m (4 * t) / (openPartFn m (2 * t)) ^ 2 ≤
      (1 / 2 : ℝ) * ((openPartFn m t) ^ 2 / openPartFn m (2 * t) - 1) ^ 2 := by
  simp only [openPartFn_eq_partFn]
  exact partFn_squaring_rule (openChainHam_isHermitian m) t

lemma ringPartFn_squaring_rule (m : ℕ) (hm : 0 < m) (t : ℝ) :
    1 - ringPartFn m hm (4 * t) / (ringPartFn m hm (2 * t)) ^ 2 ≤
      (1 / 2 : ℝ) * ((ringPartFn m hm t) ^ 2 / ringPartFn m hm (2 * t) - 1) ^ 2 := by
  simp only [ringPartFn_eq_partFn]
  exact partFn_squaring_rule (ringChainHam_isHermitian m hm) t

/-- Energy-shift invariance of the two bootstrap ratios (`eq:square-boot`):
    scaling `λ_t ↦ e^{-c t} λ_t`, `Z_m(t) ↦ e^{-c m t} Z_m(t)`, `Y_m(t) ↦ e^{-c m t} Y_m(t)`
    leaves both ratios identically unchanged. -/
lemma bootstrap_ratios_shift_invariant (c t lam2t Zn Yn Yh : ℝ) (n : ℕ) (hn : Even n) :
    ((Real.exp (-c * (2 * t)) * lam2t) ^ n / (Real.exp (-c * (n : ℝ) * t) * Zn) ^ 2 =
      lam2t ^ n / Zn ^ 2) ∧
    (Real.exp (-c * (n : ℝ) * (2 * t)) * Yn /
      ((Real.exp (-c * ((n / 2 : ℕ) : ℝ) * t) * Yh) ^ 2 * (Real.exp (-c * (n : ℝ) * t) * Zn)) =
      Yn / (Yh ^ 2 * Zn)) := by
  obtain ⟨k, rfl⟩ := hn
  have he1 : (Real.exp (-c * (2 * t))) ^ (k + k) = (Real.exp (-c * ((k + k : ℕ) : ℝ) * t)) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have he2 : Real.exp (-c * ((k + k : ℕ) : ℝ) * (2 * t)) =
      (Real.exp (-c * (((k + k) / 2 : ℕ) : ℝ) * t)) ^ 2 *
        Real.exp (-c * ((k + k : ℕ) : ℝ) * t) := by
    rw [show (k + k) / 2 = k by omega, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  constructor
  · rw [mul_pow, mul_pow, he1]
    exact mul_div_mul_left _ _ (pow_ne_zero 2 (Real.exp_pos _).ne')
  · rw [mul_pow, he2]
    have hre : (Real.exp (-c * (((k + k) / 2 : ℕ) : ℝ) * t)) ^ 2 * Yh ^ 2 *
        (Real.exp (-c * ((k + k : ℕ) : ℝ) * t) * Zn) =
        ((Real.exp (-c * (((k + k) / 2 : ℕ) : ℝ) * t)) ^ 2 *
          Real.exp (-c * ((k + k : ℕ) : ℝ) * t)) * (Yh ^ 2 * Zn) := by ring
    rw [hre]
    exact mul_div_mul_left _ _
      (mul_ne_zero (pow_ne_zero 2 (Real.exp_pos _).ne') (Real.exp_pos _).ne')

/-! ### Elementary Numerical Chord Bounds (Valid for ALL `x ∈ (0, 1]`) -/

private lemma ring_chord_bound {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (1 / 2 : ℝ) * (1 / (1 - z / 16) ^ 4 - 1) ^ 2 ≤ (44 / 1000 : ℝ) * z ^ 2 := by
  have h16z : 15 ≤ 16 - z := by linarith
  have h16z_pos : 0 < 16 - z := by linarith
  set u := z / (16 - z)
  have hu0 : 0 ≤ u := div_nonneg hz0 h16z_pos.le
  have hu_le_z15 : u ≤ z / 15 := by
    dsimp only [u]; rw [div_le_div_iff₀ h16z_pos (by norm_num : (0 : ℝ) < 15)]; nlinarith
  have hu_le_15 : u ≤ 1 / 15 := le_trans hu_le_z15 (by linarith)
  have hfrac : 1 / (1 - z / 16) = 1 + u := by
    dsimp only [u]; field_simp [h16z_pos.ne']; ring
  have hpow : 1 / (1 - z / 16) ^ 4 - 1 = u * (4 + 6 * u + 4 * u ^ 2 + u ^ 3) := by
    have h1 : 1 / (1 - z / 16) ^ 4 = (1 / (1 - z / 16)) ^ 4 := by rw [one_div, ← inv_pow, ← one_div]
    rw [h1, hfrac]; ring
  have hpoly : 4 + 6 * u + 4 * u ^ 2 + u ^ 3 ≤ 14911 / 3375 := by
    have hu2 : u ^ 2 ≤ (1 / 15 : ℝ) ^ 2 := pow_le_pow_left₀ hu0 hu_le_15 2
    have hu3 : u ^ 3 ≤ (1 / 15 : ℝ) ^ 3 := pow_le_pow_left₀ hu0 hu_le_15 3
    linarith
  have hdiff_nn : 0 ≤ 1 / (1 - z / 16) ^ 4 - 1 := by
    rw [hpow]; exact mul_nonneg hu0 (by positivity)
  have hdiff_le : 1 / (1 - z / 16) ^ 4 - 1 ≤ (14911 / 50625 : ℝ) * z := by
    rw [hpow]
    calc u * (4 + 6 * u + 4 * u ^ 2 + u ^ 3)
        ≤ (z / 15) * (14911 / 3375) := mul_le_mul hu_le_z15 hpoly (by positivity) (by positivity)
      _ = (14911 / 50625 : ℝ) * z := by ring
  have hsq : (1 / (1 - z / 16) ^ 4 - 1) ^ 2 ≤ ((14911 / 50625 : ℝ) * z) ^ 2 :=
    pow_le_pow_left₀ hdiff_nn hdiff_le 2
  have hnum : (1 / 2 : ℝ) * (14911 / 50625 : ℝ) ^ 2 ≤ 44 / 1000 := by norm_num
  calc (1 / 2 : ℝ) * (1 / (1 - z / 16) ^ 4 - 1) ^ 2
      ≤ (1 / 2 : ℝ) * ((14911 / 50625 : ℝ) * z) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = ((1 / 2 : ℝ) * (14911 / 50625 : ℝ) ^ 2) * z ^ 2 := by ring
    _ ≤ (44 / 1000 : ℝ) * z ^ 2 := mul_le_mul_of_nonneg_right hnum (sq_nonneg z)

private lemma ring_step_bound {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    1 - w / 16 ≤ (1 - (44 / 1000 : ℝ) * w) / (1 + w / 225) ^ 4 := by
  have hden : 0 < (1 + w / 225) ^ 4 := by positivity
  rw [le_div_iff₀ hden]
  have hw2 : w ^ 2 ≤ w := by nlinarith
  have hw3 : w ^ 3 ≤ w := by nlinarith
  have hw4 : w ^ 4 ≤ w := by nlinarith
  have hpow : (1 + w / 225) ^ 4 ≤ 1 + (18 / 1000 : ℝ) * w := by
    have hexp : (1 + w / 225) ^ 4 =
        1 + 4 / 225 * w + 6 / 225 ^ 2 * w ^ 2 + 4 / 225 ^ 3 * w ^ 3 + 1 / 225 ^ 4 * w ^ 4 := by
      ring
    rw [hexp]; nlinarith
  have h1m : 0 ≤ 1 - w / 16 := by linarith
  calc (1 - w / 16) * (1 + w / 225) ^ 4
      ≤ (1 - w / 16) * (1 + (18 / 1000 : ℝ) * w) := mul_le_mul_of_nonneg_left hpow h1m
    _ ≤ 1 - (44 / 1000 : ℝ) * w := by nlinarith [sq_nonneg w]

private lemma open_quartic_const {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (x / Real.sqrt 15 + x ^ 2 / 15) * (x / 15) ≤ (22 / 1000 : ℝ) * x ^ 2 := by
  have hs15_gt : (387 / 100 : ℝ) ≤ Real.sqrt 15 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 387 / 100)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs15_pos : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have hinv : 1 / Real.sqrt 15 ≤ 100 / 387 := by
    rw [div_le_div_iff₀ hs15_pos (by norm_num : (0 : ℝ) < 387)]; linarith
  have hx2 : x ^ 2 ≤ x := by nlinarith
  have hsum : x / Real.sqrt 15 + x ^ 2 / 15 ≤ (100 / 387 + 1 / 15) * x := by
    have h1 : x / Real.sqrt 15 ≤ (100 / 387) * x := by
      rw [div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_right hinv hx0
    linarith
  calc (x / Real.sqrt 15 + x ^ 2 / 15) * (x / 15)
      ≤ ((100 / 387 + 1 / 15) * x) * (x / 15) := mul_le_mul_of_nonneg_right hsum (by linarith)
    _ = ((100 / 387 + 1 / 15) / 15) * x ^ 2 := by ring
    _ ≤ (22 / 1000 : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg x)

private lemma open_chord_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 / 2 : ℝ) *
        (1 / ((1 - x ^ 2 / 16) * (1 - (22 / 1000 : ℝ) * x ^ 2) * (1 - x / 16)) - 1) ^ 2 ≤
      (14 / 1000 : ℝ) * x ^ 2 := by
  have hx2_le_x : x ^ 2 ≤ x := by nlinarith
  have hx2_le1 : x ^ 2 ≤ 1 := by nlinarith
  have h1_pos : 0 < 1 - x / 16 := by linarith
  have h2_pos : 0 < 1 - x ^ 2 / 16 := by linarith
  have h3_pos : 0 < 1 - (22 / 1000 : ℝ) * x ^ 2 := by linarith
  have hf1 : (1 - x / 16)⁻¹ ≤ 1 + (1 / 15 : ℝ) * x := by
    rw [inv_le_iff_one_le_mul₀ h1_pos]; nlinarith
  have hf2 : (1 - x ^ 2 / 16)⁻¹ ≤ 1 + (1 / 15 : ℝ) * x := by
    rw [inv_le_iff_one_le_mul₀ h2_pos]; nlinarith
  have hf3 : (1 - (22 / 1000 : ℝ) * x ^ 2)⁻¹ ≤ 1 + (22 / 978 : ℝ) * x := by
    rw [inv_le_iff_one_le_mul₀ h3_pos]; nlinarith
  have hprod_le :
      1 / ((1 - x ^ 2 / 16) * (1 - (22 / 1000 : ℝ) * x ^ 2) * (1 - x / 16)) ≤
        (1 + (1 / 15 : ℝ) * x) * (1 + (22 / 978 : ℝ) * x) * (1 + (1 / 15 : ℝ) * x) := by
    rw [one_div, mul_inv, mul_inv]
    refine mul_le_mul (mul_le_mul hf2 hf3 (inv_nonneg.mpr h3_pos.le) (by positivity)) hf1
      (inv_nonneg.mpr h1_pos.le) (by positivity)
  have hpoly :
      (1 + (1 / 15 : ℝ) * x) * (1 + (22 / 978 : ℝ) * x) * (1 + (1 / 15 : ℝ) * x) - 1 ≤
        (719 / 4401 : ℝ) * x := by
    have hx3 : x ^ 3 ≤ x := by nlinarith [sq_nonneg x]
    have hexp :
        (1 + (1 / 15 : ℝ) * x) * (1 + (22 / 978 : ℝ) * x) * (1 + (1 / 15 : ℝ) * x) - 1 =
          (2 / 15 + 22 / 978) * x + (1 / 225 + 44 / (15 * 978)) * x ^ 2 +
            (22 / (225 * 978)) * x ^ 3 := by ring
    rw [hexp]; nlinarith
  have hdiff_nn : 0 ≤ 1 / ((1 - x ^ 2 / 16) * (1 - (22 / 1000 : ℝ) * x ^ 2) * (1 - x / 16)) - 1 := by
    have hle1 : (1 - x ^ 2 / 16) * (1 - (22 / 1000 : ℝ) * x ^ 2) * (1 - x / 16) ≤ 1 := by
      have h12 : (1 - x ^ 2 / 16) * (1 - (22 / 1000 : ℝ) * x ^ 2) ≤ 1 := by nlinarith [sq_nonneg x]
      nlinarith
    have hpos : 0 < (1 - x ^ 2 / 16) * (1 - (22 / 1000 : ℝ) * x ^ 2) * (1 - x / 16) := by positivity
    have hge1 : 1 ≤ 1 / ((1 - x ^ 2 / 16) * (1 - (22 / 1000 : ℝ) * x ^ 2) * (1 - x / 16)) :=
      (le_div_iff₀ hpos).mpr (by linarith)
    linarith
  have hdiff_le :
      1 / ((1 - x ^ 2 / 16) * (1 - (22 / 1000 : ℝ) * x ^ 2) * (1 - x / 16)) - 1 ≤
        (719 / 4401 : ℝ) * x := by linarith
  have hsq :
      (1 / ((1 - x ^ 2 / 16) * (1 - (22 / 1000 : ℝ) * x ^ 2) * (1 - x / 16)) - 1) ^ 2 ≤
        ((719 / 4401 : ℝ) * x) ^ 2 := pow_le_pow_left₀ hdiff_nn hdiff_le 2
  have hnum : (1 / 2 : ℝ) * (719 / 4401 : ℝ) ^ 2 ≤ 14 / 1000 := by norm_num
  calc (1 / 2 : ℝ) *
          (1 / ((1 - x ^ 2 / 16) * (1 - (22 / 1000 : ℝ) * x ^ 2) * (1 - x / 16)) - 1) ^ 2
      ≤ (1 / 2 : ℝ) * ((719 / 4401 : ℝ) * x) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = ((1 / 2 : ℝ) * (719 / 4401 : ℝ) ^ 2) * x ^ 2 := by ring
    _ ≤ (14 / 1000 : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_right hnum (sq_nonneg x)

private lemma open_step_bound {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - u / 16 ≤ (1 - (14 / 1000 : ℝ) * u) * (1 - (22 / 1000 : ℝ) * u) ^ 2 / (1 + u ^ 2 / 225) := by
  have hden : 0 < 1 + u ^ 2 / 225 := by positivity
  rw [le_div_iff₀ hden]
  have hu2 : u ^ 2 ≤ u := by nlinarith
  have hu3_nn : 0 ≤ u ^ 3 := pow_nonneg hu0 3
  have hu3_le : u ^ 3 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
  nlinarith [sq_nonneg u]

/-! ### Base Trace Hypothesis & Doubling Bootstrap Theorem (`eq:square-boot`) -/

/-- Base trace ratio hypothesis at `n = 4, t = 12` parameterized by any `x₀ ∈ (0, 1)`. -/
structure BaseTraceHyp where
  x0 : ℝ
  hx0_pos : 0 < x0
  hx0_lt : x0 < 1
  hbase : openPartFn 4 24 / ((openPartFn 2 12) ^ 2 * ringPartFn 4 (by omega) 12) ≥
    max (Real.sqrt (1 - x0 ^ 2 / 16)) (1 - x0 / 16)

/-- Ring step of the doubling bootstrap (`eq:square-boot`, first inequality). -/
private lemma doubling_step_ring {n : ℕ} (hn_pos : 0 < n) (hn_even : Even n)
    {t x : ℝ} (ht_nn : 0 ≤ t) (hx_pos : 0 < x) (hx_le1 : x ≤ 1)
    (hboot_ring : (transferLambda (2 * t)) ^ n / (ringPartFn n hn_pos t) ^ 2 ≥ 1 - x ^ 2 / 16) :
    (transferLambda (4 * t)) ^ (2 * n) / (ringPartFn (2 * n) (by omega) (2 * t)) ^ 2 ≥
      1 - (x ^ 2) ^ 2 / 16 ∧
    ringPartFn (2 * n) (by omega) (2 * t) ≤
      ((transferLambda (2 * t)) ^ n) ^ 2 * (1 + x ^ 4 / 225) := by
  have ht2_nn : 0 ≤ 2 * t := by linarith
  have ht4_nn : 0 ≤ 4 * t := by linarith
  have hx2_nn : 0 ≤ x ^ 2 := sq_nonneg x
  have hx2_le1 : x ^ 2 ≤ 1 := by nlinarith
  have hx4_nn : 0 ≤ x ^ 4 := by positivity
  have hx4_le1 : x ^ 4 ≤ 1 := by nlinarith
  obtain ⟨k, hnk⟩ := hn_even
  have hk_pos : 1 ≤ k := by omega
  set Z := ringPartFn n hn_pos t
  set L := (transferLambda (2 * t)) ^ n
  set ℓ := L / Z ^ 2
  have hZ_pos : 0 < Z := ringPartFn_pos n hn_pos t
  have hL_pos : 0 < L := pow_pos (transferLambda_pos ht2_nn) n
  have hℓ_ge : 1 - x ^ 2 / 16 ≤ ℓ := hboot_ring
  have hlam_t_le_Z : (transferLambda t) ^ n ≤ Z := by
    have h := transferLambda_pow_le_ringPartFn hk_pos ht_nn
    have hmul : 2 * k = n := by omega
    rw [ringPartFn_congr_m hmul _ hn_pos t] at h
    simpa only [hmul] using h
  have hL_le_Z2 : L ≤ Z ^ 2 := by
    calc (transferLambda (2 * t)) ^ n
        ≤ ((transferLambda t) ^ 2) ^ n :=
          pow_le_pow_left₀ (transferLambda_pos ht2_nn).le (transferLambda_two_mul_le_sq ht_nn) n
      _ = ((transferLambda t) ^ n) ^ 2 := by rw [← pow_mul, mul_comm 2 n, pow_mul]
      _ ≤ Z ^ 2 := pow_le_pow_left₀ (pow_nonneg (transferLambda_pos ht_nn).le _) hlam_t_le_Z 2
  have hZn2t_le_Z2 : ringPartFn n hn_pos (2 * t) ≤ Z ^ 2 := ringPartFn_two_mul_le_sq n hn_pos t
  have hL_le_Zn2t : L ≤ ringPartFn n hn_pos (2 * t) := by
    have h := transferLambda_pow_le_ringPartFn hk_pos ht2_nn
    have hmul : 2 * k = n := by omega
    rw [ringPartFn_congr_m hmul _ hn_pos (2 * t)] at h
    simpa only [hmul] using h
  -- Eq. `eq:ring-sq`: `Z_{2n}(2t) ≤ L^2 (1 + x^4 / 225)`
  have hZ2n_ub : ringPartFn (2 * n) (by omega) (2 * t) ≤ L ^ 2 * (1 + x ^ 4 / 225) := by
    have h1 := ringPartFn_double_le hn_pos ⟨k, hnk⟩ ht2_nn
    have h2 : (ringPartFn n hn_pos (2 * t) - L) ^ 2 ≤ (Z ^ 2 - L) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h3 : (Z ^ 2 - L) ^ 2 ≤ L ^ 2 * (x ^ 4 / 225) := by
      have hrat : (Z ^ 2 - L) / L ≤ x ^ 2 / 15 := by
        have hsub : (Z ^ 2 - L) / L = 1 / ℓ - 1 := by
          dsimp only [ℓ]; field_simp [hZ_pos.ne', hL_pos.ne']
        rw [hsub]
        have h15 : (1 - x ^ 2 / 16)⁻¹ ≤ 1 + x ^ 2 / 15 := by
          rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - x ^ 2 / 16)]; nlinarith
        have hinv : 1 / ℓ ≤ (1 - x ^ 2 / 16)⁻¹ := by
          rw [one_div]; exact inv_anti₀ (by linarith) hℓ_ge
        linarith
      have hsq := pow_le_pow_left₀ (div_nonneg (by linarith) hL_pos.le) hrat 2
      rw [div_pow] at hsq
      have hpow4 : (x ^ 2 / 15) ^ 2 = x ^ 4 / 225 := by ring
      rw [hpow4, div_le_iff₀ (sq_pos_of_pos hL_pos)] at hsq
      linarith
    have hL2 : (transferLambda (2 * t)) ^ (2 * n) = L ^ 2 := by
      dsimp only [L]; rw [mul_comm 2 n, pow_mul]
    linarith
  have hZ2n_pos : 0 < ringPartFn (2 * n) (by omega) (2 * t) := ringPartFn_pos _ _ _
  have hZ4n_pos : 0 < ringPartFn (4 * n) (by omega) (2 * t) := ringPartFn_pos _ _ _
  have hZ4n_t : ringPartFn (4 * n) (by omega) t ≤ Z ^ 4 := by
    have h := ringPartFn_mul_le_pow hn_pos ⟨k, hnk⟩ (b := 4) (by omega) ht_nn
    rw [ringPartFn_congr_m (mul_comm n 4) _ (by omega : 0 < 4 * n) t] at h
    exact h
  have hZ4n_2t : L ^ 4 ≤ ringPartFn (4 * n) (by omega) (2 * t) := by
    have h := transferLambda_pow_le_ringPartFn (k := 2 * n) (by omega) ht2_nn
    have hmul : 2 * (2 * n) = 4 * n := by ring
    have hL4 : (transferLambda (2 * t)) ^ (2 * (2 * n)) = L ^ 4 := by
      dsimp only [L]; rw [show 2 * (2 * n) = n * 4 by omega, pow_mul]
    rw [hL4, ringPartFn_congr_m hmul _ (by omega : 0 < 4 * n) (2 * t)] at h
    exact h
  have hFZ_ge : (1 - x ^ 2 / 16) ^ 4 ≤
      ringPartFn (4 * n) (by omega) (2 * t) / (ringPartFn (4 * n) (by omega) t) ^ 2 := by
    have hZ4nt_pos : 0 < ringPartFn (4 * n) (by omega) t := ringPartFn_pos _ _ _
    have hℓ4 : (1 - x ^ 2 / 16) ^ 4 ≤ ℓ ^ 4 := pow_le_pow_left₀ (by linarith) hℓ_ge 4
    have hℓ4_eq : ℓ ^ 4 = L ^ 4 / (Z ^ 4) ^ 2 := by dsimp only [ℓ]; ring
    have hden : (ringPartFn (4 * n) (by omega) t) ^ 2 ≤ (Z ^ 4) ^ 2 :=
      pow_le_pow_left₀ hZ4nt_pos.le hZ4n_t 2
    calc (1 - x ^ 2 / 16) ^ 4 ≤ L ^ 4 / (Z ^ 4) ^ 2 := by rwa [← hℓ4_eq]
      _ ≤ ringPartFn (4 * n) (by omega) (2 * t) / (ringPartFn (4 * n) (by omega) t) ^ 2 :=
          div_le_div₀ hZ4n_pos.le hZ4n_2t (sq_pos_of_pos hZ4nt_pos) hden
  have hFZ2t : 1 - (44 / 1000 : ℝ) * x ^ 4 ≤
      ringPartFn (4 * n) (by omega) (4 * t) / (ringPartFn (4 * n) (by omega) (2 * t)) ^ 2 := by
    have hsq := ringPartFn_squaring_rule (4 * n) (by omega) t
    have hinv_le : (ringPartFn (4 * n) (by omega) t) ^ 2 /
        ringPartFn (4 * n) (by omega) (2 * t) ≤ 1 / (1 - x ^ 2 / 16) ^ 4 := by
      rw [one_div]
      have h1 := inv_anti₀ (pow_pos (by linarith : 0 < 1 - x ^ 2 / 16) 4) hFZ_ge
      rwa [inv_div] at h1
    have hsub_nn : 0 ≤ (ringPartFn (4 * n) (by omega) t) ^ 2 /
        ringPartFn (4 * n) (by omega) (2 * t) - 1 := by
      have hle1 := ringPartFn_two_mul_le_sq (4 * n) (by omega) t
      have hge1 : 1 ≤ (ringPartFn (4 * n) (by omega) t) ^ 2 /
          ringPartFn (4 * n) (by omega) (2 * t) := (le_div_iff₀ hZ4n_pos).mpr (by linarith)
      linarith
    have hsq2 : ((ringPartFn (4 * n) (by omega) t) ^ 2 /
        ringPartFn (4 * n) (by omega) (2 * t) - 1) ^ 2 ≤
        (1 / (1 - x ^ 2 / 16) ^ 4 - 1) ^ 2 :=
      pow_le_pow_left₀ hsub_nn (by linarith) 2
    have hchord := ring_chord_bound hx2_nn hx2_le1
    have hx4_eq : (x ^ 2) ^ 2 = x ^ 4 := by ring
    rw [hx4_eq] at hchord
    linarith
  have hZ4n_4t_ub : ringPartFn (4 * n) (by omega) (4 * t) ≤
      (transferLambda (4 * t)) ^ (2 * n) * (ringPartFn (2 * n) (by omega) (2 * t)) ^ 2 := by
    have h1 := ringPartFn_add_le (k := 2 * n) (by omega) ⟨n, by ring⟩ (2 * n) ht4_nn
    have h2 := ringPartFn_two_mul_le_sq (2 * n) (by omega) (2 * t)
    have h4eq : 2 * n + 2 * n = 4 * n := by ring
    have h4teq : 2 * (2 * t) = 4 * t := by ring
    rw [ringPartFn_congr_m h4eq _ (by omega : 0 < 4 * n) (4 * t)] at h1
    rw [h4teq] at h2
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (pow_nonneg (transferLambda_pos ht4_nn).le _))
  have hZ4n_4t_lb : (1 - (44 / 1000 : ℝ) * x ^ 4) * L ^ 8 ≤
      ringPartFn (4 * n) (by omega) (4 * t) := by
    have h1 : (1 - (44 / 1000 : ℝ) * x ^ 4) * (ringPartFn (4 * n) (by omega) (2 * t)) ^ 2 ≤
        ringPartFn (4 * n) (by omega) (4 * t) := (le_div_iff₀ (sq_pos_of_pos hZ4n_pos)).mp hFZ2t
    have h2 : L ^ 8 ≤ (ringPartFn (4 * n) (by omega) (2 * t)) ^ 2 := by
      have := pow_le_pow_left₀ (pow_nonneg hL_pos.le 4) hZ4n_2t 2
      rwa [← pow_mul] at this
    exact le_trans (mul_le_mul_of_nonneg_left h2 (by nlinarith)) h1
  have hZ2n4_ub : (ringPartFn (2 * n) (by omega) (2 * t)) ^ 4 ≤
      L ^ 8 * (1 + x ^ 4 / 225) ^ 4 := by
    have h1 := pow_le_pow_left₀ hZ2n_pos.le hZ2n_ub 4
    rwa [mul_pow, ← pow_mul] at h1
  have hrat_ge : (1 - (44 / 1000 : ℝ) * x ^ 4) / (1 + x ^ 4 / 225) ^ 4 ≤
      (transferLambda (4 * t)) ^ (2 * n) / (ringPartFn (2 * n) (by omega) (2 * t)) ^ 2 := by
    have h1 : ringPartFn (4 * n) (by omega) (4 * t) /
        (ringPartFn (2 * n) (by omega) (2 * t)) ^ 4 ≤
        (transferLambda (4 * t)) ^ (2 * n) / (ringPartFn (2 * n) (by omega) (2 * t)) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hZ2n_pos 4) (sq_pos_of_pos hZ2n_pos)]
      calc ringPartFn (4 * n) (by omega) (4 * t) * (ringPartFn (2 * n) (by omega) (2 * t)) ^ 2
          ≤ ((transferLambda (4 * t)) ^ (2 * n) * (ringPartFn (2 * n) (by omega) (2 * t)) ^ 2) *
              (ringPartFn (2 * n) (by omega) (2 * t)) ^ 2 :=
            mul_le_mul_of_nonneg_right hZ4n_4t_ub (sq_nonneg _)
        _ = (transferLambda (4 * t)) ^ (2 * n) *
              (ringPartFn (2 * n) (by omega) (2 * t)) ^ 4 := by ring
    have h2 : (1 - (44 / 1000 : ℝ) * x ^ 4) / (1 + x ^ 4 / 225) ^ 4 ≤
        ringPartFn (4 * n) (by omega) (4 * t) / (ringPartFn (2 * n) (by omega) (2 * t)) ^ 4 := by
      have hL8_pos : 0 < L ^ 8 := pow_pos hL_pos 8
      have heq : (1 - (44 / 1000 : ℝ) * x ^ 4) / (1 + x ^ 4 / 225) ^ 4 =
          ((1 - (44 / 1000 : ℝ) * x ^ 4) * L ^ 8) / (L ^ 8 * (1 + x ^ 4 / 225) ^ 4) := by
        field_simp [hL8_pos.ne']
      rw [heq]
      exact div_le_div₀ (ringPartFn_pos _ _ _).le hZ4n_4t_lb (pow_pos hZ2n_pos 4) hZ2n4_ub
    exact le_trans h2 h1
  refine ⟨?_, hZ2n_ub⟩
  have hstep := ring_step_bound hx4_nn hx4_le1
  have hx4_eq : (x ^ 2) ^ 2 = x ^ 4 := by ring
  rw [hx4_eq]
  exact le_trans hstep hrat_ge

/-- Open-wire step of the doubling bootstrap (`eq:square-boot`, second inequality). -/
private lemma doubling_step_open {n : ℕ} (hn4 : 4 ≤ n) (h4n : 4 ∣ n)
    {t x : ℝ} (ht_nn : 0 ≤ t) (hx_pos : 0 < x) (hx_le1 : x ≤ 1)
    (hboot_ring : (transferLambda (2 * t)) ^ n / (ringPartFn n (by omega) t) ^ 2 ≥ 1 - x ^ 2 / 16)
    (hboot_open : openPartFn n (2 * t) /
      ((openPartFn (n / 2) t) ^ 2 * ringPartFn n (by omega) t) ≥ 1 - x / 16)
    (hZ2n_ub : ringPartFn (2 * n) (by omega) (2 * t) ≤
      ((transferLambda (2 * t)) ^ n) ^ 2 * (1 + x ^ 4 / 225)) :
    openPartFn (2 * n) (4 * t) /
      ((openPartFn n (2 * t)) ^ 2 * ringPartFn (2 * n) (by omega) (2 * t)) ≥ 1 - x ^ 2 / 16 := by
  obtain ⟨q, hnq⟩ := h4n
  have hn_pos : 0 < n := by omega
  have hhalf_even : Even (n / 2) := ⟨q, by omega⟩
  have ht2_nn : 0 ≤ 2 * t := by linarith
  have hx2_nn : 0 ≤ x ^ 2 := sq_nonneg x
  have hx2_le1 : x ^ 2 ≤ 1 := by nlinarith
  set Z := ringPartFn n hn_pos t
  set L := (transferLambda (2 * t)) ^ n
  set ℓ := L / Z ^ 2
  have hZ_pos : 0 < Z := ringPartFn_pos n hn_pos t
  have hL_pos : 0 < L := pow_pos (transferLambda_pos ht2_nn) n
  have hℓ_ge : 1 - x ^ 2 / 16 ≤ ℓ := hboot_ring
  have hlam_t_le_Z : (transferLambda t) ^ n ≤ Z := by
    have h := transferLambda_pow_le_ringPartFn (k := 2 * q) (by omega) ht_nn
    have hmul : 2 * (2 * q) = n := by omega
    rw [ringPartFn_congr_m hmul _ hn_pos t] at h
    simpa only [hmul] using h
  have hL_le_Z2 : L ≤ Z ^ 2 := by
    calc (transferLambda (2 * t)) ^ n
        ≤ ((transferLambda t) ^ 2) ^ n :=
          pow_le_pow_left₀ (transferLambda_pos ht2_nn).le (transferLambda_two_mul_le_sq ht_nn) n
      _ = ((transferLambda t) ^ n) ^ 2 := by rw [← pow_mul, mul_comm 2 n, pow_mul]
      _ ≤ Z ^ 2 := pow_le_pow_left₀ (pow_nonneg (transferLambda_pos ht_nn).le _) hlam_t_le_Z 2
  have hZn2t_le_Z2 : ringPartFn n hn_pos (2 * t) ≤ Z ^ 2 := ringPartFn_two_mul_le_sq n hn_pos t
  have hYn_pos : 0 < openPartFn n (2 * t) := openPartFn_pos n (2 * t)
  have hYh_pos : 0 < openPartFn (n / 2) t := openPartFn_pos (n / 2) t
  have hY2n_2t_pos : 0 < openPartFn (2 * n) (2 * t) := openPartFn_pos (2 * n) (2 * t)
  have hY2n_t_pos : 0 < openPartFn (2 * n) t := openPartFn_pos (2 * n) t
  have hZ2n_pos : 0 < ringPartFn (2 * n) (by omega) (2 * t) := ringPartFn_pos _ _ _
  -- `R ≤ x / √15`
  set R := Real.sqrt ((ringPartFn n hn_pos (2 * t) - L) / L)
  have hR_le : R ≤ x / Real.sqrt 15 := by
    have hrat : (ringPartFn n hn_pos (2 * t) - L) / L ≤ x ^ 2 / 15 := by
      have h1 : (ringPartFn n hn_pos (2 * t) - L) / L ≤ (Z ^ 2 - L) / L :=
        div_le_div_of_nonneg_right (by linarith) hL_pos.le
      have hsub : (Z ^ 2 - L) / L = 1 / ℓ - 1 := by
        dsimp only [ℓ]; field_simp [hZ_pos.ne', hL_pos.ne']
      have h15 : (1 - x ^ 2 / 16)⁻¹ ≤ 1 + x ^ 2 / 15 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - x ^ 2 / 16)]; nlinarith
      have hinv : 1 / ℓ ≤ (1 - x ^ 2 / 16)⁻¹ := by
        rw [one_div]; exact inv_anti₀ (by linarith) hℓ_ge
      linarith
    have hsq : x / Real.sqrt 15 = Real.sqrt (x ^ 2 / 15) := by
      rw [Real.sqrt_div hx2_nn, Real.sqrt_sq hx_pos.le]
    rw [hsq]
    exact Real.sqrt_le_sqrt hrat
  -- `√L * Y_{n/2}(2t) / Y_n(2t) - 1 ≤ x / 15`
  have hYn_lb : (1 - x / 16) * ((openPartFn (n / 2) t) ^ 2 * Z) ≤ openPartFn n (2 * t) :=
    (le_div_iff₀ (mul_pos (sq_pos_of_pos hYh_pos) hZ_pos)).mp hboot_open
  have hEs_ratio : Real.sqrt L * openPartFn (n / 2) (2 * t) / openPartFn n (2 * t) - 1 ≤ x / 15 := by
    have hsqrtL_le_Z : Real.sqrt L ≤ Z := by
      rw [← Real.sqrt_sq hZ_pos.le]; exact Real.sqrt_le_sqrt hL_le_Z2
    have hYh2t : openPartFn (n / 2) (2 * t) ≤ (openPartFn (n / 2) t) ^ 2 :=
      openPartFn_two_mul_le_sq (n / 2) t
    have hnum : Real.sqrt L * openPartFn (n / 2) (2 * t) ≤ Z * (openPartFn (n / 2) t) ^ 2 :=
      mul_le_mul hsqrtL_le_Z hYh2t (openPartFn_pos _ _).le hZ_pos.le
    have hdiv : Real.sqrt L * openPartFn (n / 2) (2 * t) / openPartFn n (2 * t) ≤
        (1 - x / 16)⁻¹ := by
      rw [div_le_iff₀ hYn_pos, inv_mul_eq_div, le_div_iff₀ (by linarith : 0 < 1 - x / 16)]
      nlinarith
    have h15 : (1 - x / 16)⁻¹ ≤ 1 + x / 15 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - x / 16)]; nlinarith
    linarith
  -- `Y_{2n}(2t) ≥ L (1 - 0.022 x^2) Y_n(2t)`
  have hY2n_2t_lb : L * (1 - (22 / 1000 : ℝ) * x ^ 2) * openPartFn n (2 * t) ≤
      openPartFn (2 * n) (2 * t) := by
    have hq := openPartFn_quartic_diff_le hn4 ⟨q, hnq⟩ ht2_nn
    dsimp only at hq
    have hRR2 : R + R ^ 2 ≤ x / Real.sqrt 15 + x ^ 2 / 15 := by
      have hR2 : R ^ 2 ≤ x ^ 2 / 15 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hR_le 2
        rwa [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)] at this
      linarith
    have hdiff_nn : 0 ≤ openPartFn (n / 2) (2 * t) / Real.sqrt L - openPartFn n (2 * t) / L := by
      have h1 : openPartFn n (2 * t) ≤
          (transferLambda (2 * t)) ^ (n / 2) * openPartFn (n / 2) (2 * t) := by
        have hle := openPartFn_le_transferLambda_mul (k := n / 2) (m := n) (by omega) (by omega)
          hhalf_even ht2_nn
        have hsub : n - n / 2 = n / 2 := by omega
        rwa [hsub] at hle
      have hsqrtL_eq : Real.sqrt L = (transferLambda (2 * t)) ^ (n / 2) := by
        have hsq : L = ((transferLambda (2 * t)) ^ (n / 2)) ^ 2 := by
          dsimp [L]; rw [← pow_mul]; congr 1; omega
        rw [hsq, Real.sqrt_sq (pow_nonneg (transferLambda_pos ht2_nn).le _)]
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
      have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
      rw [sub_nonneg, div_le_div_iff₀ hL_pos hsqrt_pos]
      rw [← hsqrtL_eq] at h1
      calc openPartFn n (2 * t) * Real.sqrt L
          ≤ (Real.sqrt L * openPartFn (n / 2) (2 * t)) * Real.sqrt L :=
            mul_le_mul_of_nonneg_right h1 hsqrt_pos.le
        _ = openPartFn (n / 2) (2 * t) * (Real.sqrt L * Real.sqrt L) := by ring
        _ = openPartFn (n / 2) (2 * t) * L := by rw [hsq]
    have hrew : openPartFn (n / 2) (2 * t) / Real.sqrt L - openPartFn n (2 * t) / L =
        (openPartFn n (2 * t) / L) *
          (Real.sqrt L * openPartFn (n / 2) (2 * t) / openPartFn n (2 * t) - 1) := by
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
      have hsqrt_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
      field_simp [hL_pos.ne', hYn_pos.ne', hsqrt_ne]
      linear_combination -openPartFn (n / 2) (2 * t) * hsq
    have hbound1 :
        openPartFn n (2 * t) / L - openPartFn (2 * n) (2 * t) / L ^ 2 ≤
          (22 / 1000 : ℝ) * x ^ 2 * (openPartFn n (2 * t) / L) := by
      calc openPartFn n (2 * t) / L - openPartFn (2 * n) (2 * t) / L ^ 2
          ≤ (R + R ^ 2) * (openPartFn (n / 2) (2 * t) / Real.sqrt L - openPartFn n (2 * t) / L) := hq
        _ ≤ (x / Real.sqrt 15 + x ^ 2 / 15) *
              (openPartFn (n / 2) (2 * t) / Real.sqrt L - openPartFn n (2 * t) / L) :=
            mul_le_mul_of_nonneg_right hRR2 hdiff_nn
        _ = (x / Real.sqrt 15 + x ^ 2 / 15) *
              (Real.sqrt L * openPartFn (n / 2) (2 * t) / openPartFn n (2 * t) - 1) *
              (openPartFn n (2 * t) / L) := by rw [hrew]; ring
        _ ≤ ((x / Real.sqrt 15 + x ^ 2 / 15) * (x / 15)) * (openPartFn n (2 * t) / L) := by
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hYn_pos.le hL_pos.le)
            exact mul_le_mul_of_nonneg_left hEs_ratio (by positivity)
        _ ≤ ((22 / 1000 : ℝ) * x ^ 2) * (openPartFn n (2 * t) / L) :=
            mul_le_mul_of_nonneg_right (open_quartic_const hx_pos.le hx_le1)
              (div_nonneg hYn_pos.le hL_pos.le)
    have hmul := mul_le_mul_of_nonneg_left hbound1 (sq_pos_of_pos hL_pos).le
    have h1 : L ^ 2 * (openPartFn n (2 * t) / L - openPartFn (2 * n) (2 * t) / L ^ 2) =
        L * openPartFn n (2 * t) - openPartFn (2 * n) (2 * t) := by
      field_simp [hL_pos.ne']
    have h2 : L ^ 2 * ((22 / 1000 : ℝ) * x ^ 2 * (openPartFn n (2 * t) / L)) =
        (22 / 1000 : ℝ) * x ^ 2 * (L * openPartFn n (2 * t)) := by
      field_simp [hL_pos.ne']
    linarith
  -- `Y_{2n}(t)^2 ≤ Z^3 * Y_{n/2}(t)^2`
  have hY2n_t_sq : (openPartFn (2 * n) t) ^ 2 ≤ Z ^ 3 * (openPartFn (n / 2) t) ^ 2 := by
    have h1 := openPartFn_le_transferLambda_mul (k := n / 2) (m := 2 * n) (by omega) (by omega)
      hhalf_even ht_nn
    have hsq := pow_le_pow_left₀ hY2n_t_pos.le h1 2
    rw [mul_pow, ← pow_mul] at hsq
    have hexp : (2 * n - n / 2) * 2 = n * 3 := by omega
    rw [hexp, pow_mul] at hsq
    have hZ3 : ((transferLambda t) ^ n) ^ 3 ≤ Z ^ 3 :=
      pow_le_pow_left₀ (pow_nonneg (transferLambda_pos ht_nn).le _) hlam_t_le_Z 3
    exact le_trans hsq (mul_le_mul_of_nonneg_right hZ3 (sq_nonneg _))
  -- `F_Y(2n, t) ≥ b(x)`
  set bx := (1 - x ^ 2 / 16) * (1 - (22 / 1000 : ℝ) * x ^ 2) * (1 - x / 16)
  have h1m22 : 0 < 1 - (22 / 1000 : ℝ) * x ^ 2 := by nlinarith
  have hbx_pos : 0 < bx := mul_pos (mul_pos (by nlinarith) h1m22) (by linarith)
  have hFY_ge : bx ≤ openPartFn (2 * n) (2 * t) / (openPartFn (2 * n) t) ^ 2 := by
    have hL_lb : (1 - x ^ 2 / 16) * Z ^ 2 ≤ L := (le_div_iff₀ (sq_pos_of_pos hZ_pos)).mp hℓ_ge
    have hnum : bx * (Z ^ 3 * (openPartFn (n / 2) t) ^ 2) ≤ openPartFn (2 * n) (2 * t) := by
      calc bx * (Z ^ 3 * (openPartFn (n / 2) t) ^ 2)
          = ((1 - x ^ 2 / 16) * Z ^ 2) * (1 - (22 / 1000 : ℝ) * x ^ 2) *
              ((1 - x / 16) * ((openPartFn (n / 2) t) ^ 2 * Z)) := by dsimp [bx]; ring
        _ ≤ L * (1 - (22 / 1000 : ℝ) * x ^ 2) * openPartFn n (2 * t) := by
            have h12 : ((1 - x ^ 2 / 16) * Z ^ 2) * (1 - (22 / 1000 : ℝ) * x ^ 2) ≤
                L * (1 - (22 / 1000 : ℝ) * x ^ 2) := mul_le_mul_of_nonneg_right hL_lb h1m22.le
            have hnn1 : 0 ≤ (1 - x / 16) * ((openPartFn (n / 2) t) ^ 2 * Z) :=
              mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) hZ_pos.le)
            have hnn2 : 0 ≤ L * (1 - (22 / 1000 : ℝ) * x ^ 2) := mul_nonneg hL_pos.le h1m22.le
            exact mul_le_mul h12 hYn_lb hnn1 hnn2
        _ ≤ openPartFn (2 * n) (2 * t) := hY2n_2t_lb
    rw [le_div_iff₀ (sq_pos_of_pos hY2n_t_pos)]
    exact le_trans (mul_le_mul_of_nonneg_left hY2n_t_sq hbx_pos.le) hnum
  -- Squaring rule: `F_Y(2n, 2t) ≥ 1 - 0.014 x^2`
  have hFY2t : 1 - (14 / 1000 : ℝ) * x ^ 2 ≤
      openPartFn (2 * n) (4 * t) / (openPartFn (2 * n) (2 * t)) ^ 2 := by
    have hsq := openPartFn_squaring_rule (2 * n) t
    have hinv_le : (openPartFn (2 * n) t) ^ 2 / openPartFn (2 * n) (2 * t) ≤ 1 / bx := by
      rw [one_div]
      have h1 := inv_anti₀ hbx_pos hFY_ge
      rwa [inv_div] at h1
    have hsub_nn : 0 ≤ (openPartFn (2 * n) t) ^ 2 / openPartFn (2 * n) (2 * t) - 1 := by
      have hle1 := openPartFn_two_mul_le_sq (2 * n) t
      have hge1 : 1 ≤ (openPartFn (2 * n) t) ^ 2 / openPartFn (2 * n) (2 * t) :=
        (le_div_iff₀ hY2n_2t_pos).mpr (by linarith)
      linarith
    have hsq2 : ((openPartFn (2 * n) t) ^ 2 / openPartFn (2 * n) (2 * t) - 1) ^ 2 ≤
        (1 / bx - 1) ^ 2 := pow_le_pow_left₀ hsub_nn (by linarith) 2
    have hchord : (1 / 2 : ℝ) * (1 / bx - 1) ^ 2 ≤ (14 / 1000 : ℝ) * x ^ 2 :=
      open_chord_bound hx_pos.le hx_le1
    linarith
  have h1m14 : 0 ≤ 1 - (14 / 1000 : ℝ) * x ^ 2 := by nlinarith
  have hY2n_4t_lb :
      (1 - (14 / 1000 : ℝ) * x ^ 2) * (1 - (22 / 1000 : ℝ) * x ^ 2) ^ 2 *
        (L ^ 2 * (openPartFn n (2 * t)) ^ 2) ≤ openPartFn (2 * n) (4 * t) := by
    have h1 : (1 - (14 / 1000 : ℝ) * x ^ 2) * (openPartFn (2 * n) (2 * t)) ^ 2 ≤
        openPartFn (2 * n) (4 * t) := (le_div_iff₀ (sq_pos_of_pos hY2n_2t_pos)).mp hFY2t
    have h2 : (L * (1 - (22 / 1000 : ℝ) * x ^ 2) * openPartFn n (2 * t)) ^ 2 ≤
        (openPartFn (2 * n) (2 * t)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg hL_pos.le h1m22.le) hYn_pos.le) hY2n_2t_lb 2
    calc (1 - (14 / 1000 : ℝ) * x ^ 2) * (1 - (22 / 1000 : ℝ) * x ^ 2) ^ 2 *
          (L ^ 2 * (openPartFn n (2 * t)) ^ 2)
        = (1 - (14 / 1000 : ℝ) * x ^ 2) *
            (L * (1 - (22 / 1000 : ℝ) * x ^ 2) * openPartFn n (2 * t)) ^ 2 := by ring
      _ ≤ (1 - (14 / 1000 : ℝ) * x ^ 2) * (openPartFn (2 * n) (2 * t)) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 h1m14
      _ ≤ openPartFn (2 * n) (4 * t) := h1
  have hden_ub : (openPartFn n (2 * t)) ^ 2 * ringPartFn (2 * n) (by omega) (2 * t) ≤
      (1 + (x ^ 2) ^ 2 / 225) * (L ^ 2 * (openPartFn n (2 * t)) ^ 2) := by
    have hx4_eq : (x ^ 2) ^ 2 = x ^ 4 := by ring
    rw [hx4_eq]
    calc (openPartFn n (2 * t)) ^ 2 * ringPartFn (2 * n) (by omega) (2 * t)
        ≤ (openPartFn n (2 * t)) ^ 2 * (L ^ 2 * (1 + x ^ 4 / 225)) :=
          mul_le_mul_of_nonneg_left hZ2n_ub (sq_nonneg _)
      _ = (1 + x ^ 4 / 225) * (L ^ 2 * (openPartFn n (2 * t)) ^ 2) := by ring
  have hrat_ge :
      (1 - (14 / 1000 : ℝ) * x ^ 2) * (1 - (22 / 1000 : ℝ) * x ^ 2) ^ 2 /
          (1 + (x ^ 2) ^ 2 / 225) ≤
        openPartFn (2 * n) (4 * t) /
          ((openPartFn n (2 * t)) ^ 2 * ringPartFn (2 * n) (by omega) (2 * t)) := by
    have hfac_pos : 0 < L ^ 2 * (openPartFn n (2 * t)) ^ 2 :=
      mul_pos (sq_pos_of_pos hL_pos) (sq_pos_of_pos hYn_pos)
    have heq : (1 - (14 / 1000 : ℝ) * x ^ 2) * (1 - (22 / 1000 : ℝ) * x ^ 2) ^ 2 /
          (1 + (x ^ 2) ^ 2 / 225) =
        ((1 - (14 / 1000 : ℝ) * x ^ 2) * (1 - (22 / 1000 : ℝ) * x ^ 2) ^ 2 *
          (L ^ 2 * (openPartFn n (2 * t)) ^ 2)) /
        ((1 + (x ^ 2) ^ 2 / 225) * (L ^ 2 * (openPartFn n (2 * t)) ^ 2)) := by
      field_simp [hfac_pos.ne']
    rw [heq]
    exact div_le_div₀ (openPartFn_pos _ _).le hY2n_4t_lb
      (mul_pos (sq_pos_of_pos hYn_pos) hZ2n_pos) hden_ub
  exact le_trans (open_step_bound hx2_nn hx2_le1) hrat_ge

/-- **Doubling Bootstrap (`eq:square-boot`, Appendix A.2)**:
    For every `j : ℕ`, with `n = 4 · 2^j`, `t = 3 n`, `x = x₀^{2^j}`:
    1. `λ_{2t}^n / Z_n(t)^2 ≥ 1 - x^2 / 16`
    2. `Y_n(2t) / (Y_{n/2}(t)^2 · Z_n(t)) ≥ 1 - x / 16`. -/
theorem doubling_bootstrap (h : BaseTraceHyp) :
    ∀ j : ℕ,
      let n : ℕ := 4 * 2 ^ j
      let t : ℝ := 3 * (n : ℝ)
      let x := h.x0 ^ (2 ^ j)
      (transferLambda (2 * t)) ^ n / (ringPartFn n (by positivity) t) ^ 2 ≥ 1 - x ^ 2 / 16 ∧
      openPartFn n (2 * t) / ((openPartFn (n / 2) t) ^ 2 * ringPartFn n (by positivity) t) ≥
        1 - x / 16 := by
  intro j
  induction j with
  | zero =>
    dsimp only
    have h4 : 4 * 2 ^ 0 = 4 := by norm_num
    have h12 : (3 : ℝ) * ((4 : ℕ) : ℝ) = 12 := by norm_num
    have h24 : (2 : ℝ) * 12 = 24 := by norm_num
    have h2 : (4 : ℕ) / 2 = 2 := by norm_num
    have hx : h.x0 ^ (2 ^ 0) = h.x0 := by simp
    simp only [h4, h12, h24, h2, hx]
    have hbase := h.hbase
    have hsecond : openPartFn 4 24 / ((openPartFn 2 12) ^ 2 * ringPartFn 4 (by omega) 12) ≥
        1 - h.x0 / 16 := le_trans (le_max_right _ _) hbase
    have hfirst_rt : openPartFn 4 24 / ((openPartFn 2 12) ^ 2 * ringPartFn 4 (by omega) 12) ≥
        Real.sqrt (1 - h.x0 ^ 2 / 16) := le_trans (le_max_left _ _) hbase
    refine ⟨?_, hsecond⟩
    have hY4 : openPartFn 4 24 ≤ (transferLambda 24) ^ 2 * (openPartFn 2 12) ^ 2 :=
      calc openPartFn 4 24
          ≤ (transferLambda 24) ^ 2 * openPartFn 2 24 :=
            openPartFn_two_mul_le_transferLambda (n := 2) (by omega) ⟨1, rfl⟩ (by norm_num)
        _ ≤ (transferLambda 24) ^ 2 * (openPartFn 2 12) ^ 2 := by
            rw [← h24]
            exact mul_le_mul_of_nonneg_left (openPartFn_two_mul_le_sq 2 12)
              (sq_nonneg (transferLambda (2 * 12)))
    have hY2_pos : 0 < openPartFn 2 12 := openPartFn_pos 2 12
    have hZ4_pos : 0 < ringPartFn 4 (by omega) 12 := ringPartFn_pos 4 (by omega) 12
    have hden_pos : 0 < (openPartFn 2 12) ^ 2 * ringPartFn 4 (by omega) 12 :=
      mul_pos (sq_pos_of_pos hY2_pos) hZ4_pos
    have ha_le : openPartFn 4 24 / ((openPartFn 2 12) ^ 2 * ringPartFn 4 (by omega) 12) ≤
        (transferLambda 24) ^ 2 / ringPartFn 4 (by omega) 12 := by
      rw [div_le_div_iff₀ hden_pos hZ4_pos]
      calc openPartFn 4 24 * ringPartFn 4 (by omega) 12
          ≤ ((transferLambda 24) ^ 2 * (openPartFn 2 12) ^ 2) * ringPartFn 4 (by omega) 12 :=
            mul_le_mul_of_nonneg_right hY4 hZ4_pos.le
        _ = (transferLambda 24) ^ 2 * ((openPartFn 2 12) ^ 2 * ringPartFn 4 (by omega) 12) := by
            ring
    have hrt_le : Real.sqrt (1 - h.x0 ^ 2 / 16) ≤
        (transferLambda 24) ^ 2 / ringPartFn 4 (by omega) 12 := le_trans hfirst_rt ha_le
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_le 2
    have h1mx : 0 ≤ 1 - h.x0 ^ 2 / 16 := by nlinarith [h.hx0_pos, h.hx0_lt]
    rw [Real.sq_sqrt h1mx, div_pow, ← pow_mul] at hsq
    exact hsq
  | succ j ih =>
    dsimp only at ih ⊢
    set n : ℕ := 4 * 2 ^ j
    set t : ℝ := 3 * (n : ℝ)
    set x := h.x0 ^ (2 ^ j)
    have hn4 : 4 ≤ n := by
      have := Nat.one_le_pow j 2 (by omega); dsimp [n]; omega
    have h4n : 4 ∣ n := ⟨2 ^ j, rfl⟩
    have hn_even : Even n := ⟨2 * 2 ^ j, by dsimp [n]; ring⟩
    have ht_nn : 0 ≤ t := by dsimp [t]; positivity
    have hx_pos : 0 < x := pow_pos h.hx0_pos _
    have hx_le1 : x ≤ 1 := (pow_lt_one₀ h.hx0_pos.le h.hx0_lt (by positivity)).le
    have h2n_eq : 4 * 2 ^ (j + 1) = 2 * n := by dsimp [n]; ring
    have h2t_eq : (3 : ℝ) * ((2 * n : ℕ) : ℝ) = 2 * t := by dsimp [t]; push_cast; ring
    have h4t_eq : (2 : ℝ) * (2 * t) = 4 * t := by ring
    have hhalf2n_eq : (2 * n) / 2 = n := by omega
    have hx_sq_eq : h.x0 ^ (2 ^ (j + 1)) = x ^ 2 := by dsimp [x]; rw [pow_succ, pow_mul]
    obtain ⟨ih_ring, ih_open⟩ := ih
    obtain ⟨hpart1, hZ2n_ub⟩ := doubling_step_ring (by omega) hn_even ht_nn hx_pos hx_le1 ih_ring
    have hpart2 := doubling_step_open hn4 h4n ht_nn hx_pos hx_le1 ih_ring ih_open hZ2n_ub
    simp only [h2n_eq, h2t_eq, h4t_eq, hhalf2n_eq, hx_sq_eq]
    exact ⟨hpart1, hpart2⟩

/-- **Exported Finite-`s` Leading-Eigenvalue Gap Bound at Doubling Scale** (for Section 4.2 Step 3 /
    `TransferBuffer.lean`):
    At `n = 4 · 2^j`, `t = 3 n`, `x = h.x0 ^ (2^j)`, for all sufficiently large `s`,
    the leading eigenvalue `θ_{i₀}` of `T_t^{(s)}` is strictly positive (`= ‖T_t^{(s)}‖`) and
    `∑_{i ≠ i₀} |θ_i / θ_{i₀}|^n ≤ x^2 / 14`. -/
theorem transferMat_leading_gap_at_doubling (h : BaseTraceHyp) (j : ℕ) :
    let n : ℕ := 4 * 2 ^ j
    let t : ℝ := 3 * (n : ℝ)
    let x := h.x0 ^ (2 ^ j)
    ∀ᶠ s : ℕ in atTop,
      0 < transferNorm s t ∧
      ∃ i₀ : HistIdx s,
        (transferMat_isHermitian s t).eigenvalues i₀ = transferNorm s t ∧
        ∑ i ∈ Finset.univ.erase i₀,
          |(transferMat_isHermitian s t).eigenvalues i / transferNorm s t| ^ n ≤ x ^ 2 / 14 := by
  intro n t x
  have hn_pos : 0 < n := by dsimp [n]; positivity
  have hn_even : Even n := ⟨2 * 2 ^ j, by dsimp [n]; ring⟩
  have ht_nn : 0 ≤ t := by dsimp [t]; positivity
  have hx_pos : 0 < x := pow_pos h.hx0_pos _
  have hx_lt1 : x < 1 := pow_lt_one₀ h.hx0_pos.le h.hx0_lt (by positivity)
  have hx2_le1 : x ^ 2 ≤ 1 := by nlinarith
  have hboot := (doubling_bootstrap h j).1
  set Z := ringPartFn n hn_pos t
  have hZ_pos : 0 < Z := ringPartFn_pos n hn_pos t
  have hlam_pos : 0 < transferLambda t := transferLambda_pos ht_nn
  have hlamn_pos : 0 < (transferLambda t) ^ n := pow_pos hlam_pos n
  -- `(λ_t^n / Z)^2 ≥ λ_{2t}^n / Z^2 ≥ 1 - x^2 / 16`, hence `λ_t^n / Z ≥ 1 - x^2 / 16`
  have hlam_sq : 1 - x ^ 2 / 16 ≤ ((transferLambda t) ^ n / Z) ^ 2 := by
    have h1 : (transferLambda (2 * t)) ^ n ≤ ((transferLambda t) ^ n) ^ 2 := by
      calc (transferLambda (2 * t)) ^ n
          ≤ ((transferLambda t) ^ 2) ^ n :=
            pow_le_pow_left₀ (transferLambda_pos (by linarith)).le (transferLambda_two_mul_le_sq ht_nn) n
        _ = ((transferLambda t) ^ n) ^ 2 := by rw [← pow_mul, mul_comm 2 n, pow_mul]
    rw [div_pow]
    exact le_trans hboot (div_le_div_of_nonneg_right h1 (sq_nonneg Z))
  have hlam_le_Z : (transferLambda t) ^ n ≤ Z := by
    have h := transferLambda_pow_le_ringPartFn (k := 2 * 2 ^ j)
      (by have := Nat.one_le_pow j 2 (by omega); omega) ht_nn
    have hmul : 2 * (2 * 2 ^ j) = n := by dsimp [n]; ring
    rw [ringPartFn_congr_m hmul _ hn_pos t] at h
    simpa only [hmul] using h
  have hrat_ge : 1 - x ^ 2 / 16 ≤ (transferLambda t) ^ n / Z := by
    have hle1 : (transferLambda t) ^ n / Z ≤ 1 := (div_le_one hZ_pos).mpr hlam_le_Z
    nlinarith [div_nonneg hlamn_pos.le hZ_pos.le]
  have hlim_lt : (Z - (transferLambda t) ^ n) / (transferLambda t) ^ n < x ^ 2 / 14 := by
    have h1 : (Z - (transferLambda t) ^ n) / (transferLambda t) ^ n ≤ x ^ 2 / 15 := by
      have hrew : (Z - (transferLambda t) ^ n) / (transferLambda t) ^ n =
          ((transferLambda t) ^ n / Z)⁻¹ - 1 := by field_simp [hZ_pos.ne', hlamn_pos.ne']
      rw [hrew]
      have hinv : ((transferLambda t) ^ n / Z)⁻¹ ≤ (1 - x ^ 2 / 16)⁻¹ :=
        inv_anti₀ (by nlinarith) hrat_ge
      have h15 : (1 - x ^ 2 / 16)⁻¹ ≤ 1 + x ^ 2 / 15 := by
        rw [inv_le_iff_one_le_mul₀ (by nlinarith : 0 < 1 - x ^ 2 / 16)]; nlinarith [sq_nonneg x]
      linarith
    have hstrict : x ^ 2 / 15 < x ^ 2 / 14 := by nlinarith [sq_pos_of_pos hx_pos]
    exact lt_of_le_of_lt h1 hstrict
  have hZ_lt : Z < 2 * (transferLambda t) ^ n := by
    have hlt1 : (Z - (transferLambda t) ^ n) / (transferLambda t) ^ n < 1 :=
      lt_trans hlim_lt (by nlinarith)
    rw [div_lt_one hlamn_pos] at hlt1
    linarith
  have hev_lead := eventually_leading_eig_pos (n := n)
    (by dsimp [n]; have := Nat.one_le_pow j 2 (by omega); omega) hn_even ht_nn hZ_lt
  have hLs_lim : Tendsto (fun s : ℕ => (transferNorm s t) ^ n) atTop (nhds ((transferLambda t) ^ n)) :=
    (tendsto_transferNorm ht_nn).pow n
  have hev_rat : ∀ᶠ s : ℕ in atTop,
      (((transferMat s t) ^ n).trace - (transferNorm s t) ^ n) / (transferNorm s t) ^ n <
        x ^ 2 / 14 :=
    (((tendsto_transferMat_pow_trace n hn_pos ht_nn).sub hLs_lim).div hLs_lim hlamn_pos.ne').eventually
      (gt_mem_nhds hlim_lt)
  filter_upwards [hev_lead, hev_rat] with s ⟨hμ_pos, i₀, hi₀⟩ hrat
  refine ⟨hμ_pos, i₀, hi₀, ?_⟩
  have hsum_eq : ∑ i ∈ Finset.univ.erase i₀,
      |(transferMat_isHermitian s t).eigenvalues i / transferNorm s t| ^ n =
      (((transferMat s t) ^ n).trace - (transferNorm s t) ^ n) / (transferNorm s t) ^ n := by
    rw [transferMat_pow_trace_eq_sum_eig, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      hi₀, add_sub_cancel_left, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_div, abs_of_pos hμ_pos, div_pow, hn_even.pow_abs]
  rw [hsum_eq]
  exact hrat.le

/-! ## Section 4: Open-Chain Ground Energy, Spectral Gap & Ground-State Uniqueness -/

/-- Ground-state energy `E(B_m) = min_i λ_i(B_m)` of the `m`-cell open chain. -/
def openChainGroundEnergy (m : ℕ) : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty (openChainHam_isHermitian m).eigenvalues

/-- Nondecreasingly sorted eigenvalues of `openChainHam m`. -/
def openChainSortedEig (m : ℕ) : Fin (Fintype.card (ChainIdx m)) → ℝ :=
  let eig := (openChainHam_isHermitian m).eigenvalues ∘ (Fintype.equivFin (ChainIdx m)).symm
  eig ∘ Tuple.sort eig

/-- Spectral gap `Δ_m = λ_1(B_m) - λ_0(B_m)` of the `m`-cell open chain. -/
def openChainGap (m : ℕ) : ℝ :=
  if h : 2 ≤ Fintype.card (ChainIdx m) then
    openChainSortedEig m ⟨1, h⟩ - openChainSortedEig m ⟨0, by omega⟩
  else 0

lemma card_chainIdx (m : ℕ) : Fintype.card (ChainIdx m) = 12 ^ m := by
  simp [ChainIdx, CellIdx]

lemma two_le_card_chainIdx {m : ℕ} (hm : 1 ≤ m) : 2 ≤ Fintype.card (ChainIdx m) := by
  rw [card_chainIdx]
  calc 2 ≤ 12 ^ 1 := by norm_num
    _ ≤ 12 ^ m := Nat.pow_le_pow_right (by norm_num) hm

lemma openChainSortedEig_monotone (m : ℕ) : Monotone (openChainSortedEig m) :=
  Tuple.monotone_sort _

lemma openChainGap_nonneg (m : ℕ) : 0 ≤ openChainGap m := by
  unfold openChainGap
  split_ifs with h
  · have hle : openChainSortedEig m ⟨0, by omega⟩ ≤ openChainSortedEig m ⟨1, h⟩ :=
      openChainSortedEig_monotone m (Fin.mk_le_mk.mpr (by omega))
    linarith
  · exact le_refl 0

lemma openChainSortedEig_zero {m : ℕ} (h0 : 0 < Fintype.card (ChainIdx m)) :
    openChainSortedEig m ⟨0, h0⟩ = openChainGroundEnergy m := by
  let e := (Fintype.equivFin (ChainIdx m)).symm
  let eig := (openChainHam_isHermitian m).eigenvalues ∘ e
  let σ := Tuple.sort eig
  apply le_antisymm
  · unfold openChainGroundEnergy
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (openChainHam_isHermitian m).eigenvalues
    let k : Fin (Fintype.card (ChainIdx m)) := σ.symm (e.symm c)
    have hle : openChainSortedEig m ⟨0, h0⟩ ≤ openChainSortedEig m k :=
      openChainSortedEig_monotone m (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hk : openChainSortedEig m k = (openChainHam_isHermitian m).eigenvalues c := by
      simp [openChainSortedEig, eig, σ, e, k]
    linarith
  · unfold openChainGroundEnergy
    exact Finset.inf'_le (openChainHam_isHermitian m).eigenvalues (Finset.mem_univ _)

/-- **Gibbs Ratio Bound for Open-Chain Spectral Gap**:
    For every `m ≥ 1` and `t ≥ 0`, with `F = Y_m(2t) / Y_m(t)^2`,
    `exp(-t Δ_m) ≤ (1 - F) / F`. -/
lemma exp_neg_mul_openChainGap_le {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    let F := openPartFn m (2 * t) / (openPartFn m t) ^ 2
    Real.exp (-t * openChainGap m) ≤ (1 - F) / F := by
  intro F
  have hcard : 2 ≤ Fintype.card (ChainIdx m) := two_le_card_chainIdx hm
  have hY_pos : 0 < openPartFn m t := openPartFn_pos m t
  have hY2_pos : 0 < openPartFn m (2 * t) := openPartFn_pos m (2 * t)
  have hF_pos : 0 < F := div_pos hY2_pos (sq_pos_of_pos hY_pos)
  let e := (Fintype.equivFin (ChainIdx m)).symm
  let eig := (openChainHam_isHermitian m).eigenvalues ∘ e
  let σ := Tuple.sort eig
  have hsum_t : openPartFn m t =
      ∑ k : Fin (Fintype.card (ChainIdx m)), Real.exp (-t * openChainSortedEig m k) := by
    rw [openPartFn_eq_partFn]
    unfold partFn
    rw [← e.sum_comp, ← Equiv.sum_comp σ]
    rfl
  have hsum_2t : openPartFn m (2 * t) =
      ∑ k : Fin (Fintype.card (ChainIdx m)), (Real.exp (-t * openChainSortedEig m k)) ^ 2 := by
    rw [openPartFn_eq_partFn]
    unfold partFn
    rw [← e.sum_comp, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sq, ← Real.exp_add]; congr 1; simp [openChainSortedEig, eig, σ, e]; ring
  let p : Fin (Fintype.card (ChainIdx m)) → ℝ :=
    fun k => Real.exp (-t * openChainSortedEig m k) / openPartFn m t
  have hp_pos : ∀ k, 0 < p k := fun k => div_pos (Real.exp_pos _) hY_pos
  have hp_sum : ∑ k, p k = 1 := by
    simp only [p, ← Finset.sum_div, ← hsum_t, div_self hY_pos.ne']
  have hp_sq_sum : ∑ k, (p k) ^ 2 = F := by
    dsimp only [F, p]
    simp_rw [div_pow, ← Finset.sum_div, ← hsum_2t]
  let k0 : Fin (Fintype.card (ChainIdx m)) := ⟨0, by omega⟩
  let k1 : Fin (Fintype.card (ChainIdx m)) := ⟨1, hcard⟩
  have hp_le_p0 : ∀ k, p k ≤ p k0 := fun k => by
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hY_pos.le
    have hle : openChainSortedEig m k0 ≤ openChainSortedEig m k :=
      openChainSortedEig_monotone m (Fin.mk_le_mk.mpr (Nat.zero_le _))
    nlinarith
  have hF_le_p0 : F ≤ p k0 := by
    rw [← hp_sq_sum]
    calc ∑ k, (p k) ^ 2 = ∑ k, p k * p k := Finset.sum_congr rfl fun k _ => sq _
      _ ≤ ∑ k, p k0 * p k := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (hp_le_p0 k) (hp_pos k).le
      _ = p k0 * ∑ k, p k := (Finset.mul_sum _ _ _).symm
      _ = p k0 := by rw [hp_sum, mul_one]
  have hp01_le1 : p k0 + p k1 ≤ 1 := by
    have hk01 : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; simp [k0, k1] at this
    have hsub : ({k0, k1} : Finset (Fin (Fintype.card (ChainIdx m)))) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => (hp_pos k).le
    rw [Finset.sum_pair hk01, hp_sum] at hle
    exact hle
  have hgap_eq : openChainGap m = openChainSortedEig m k1 - openChainSortedEig m k0 := by
    unfold openChainGap; rw [dite_eq_left hcard]
  have hratio : Real.exp (-t * openChainGap m) = p k1 / p k0 := by
    dsimp only [p]
    rw [div_div_div_cancel_right₀ hY_pos.ne', ← Real.exp_sub, hgap_eq]
    congr 1; ring
  rw [hratio]
  calc p k1 / p k0 ≤ (1 - p k0) / p k0 := div_le_div_of_nonneg_right (by linarith) (hp_pos k0).le
    _ = (p k0)⁻¹ - 1 := by field_simp [(hp_pos k0).ne']
    _ ≤ F⁻¹ - 1 := sub_le_sub_right (inv_anti₀ hF_pos hF_le_p0) 1
    _ = (1 - F) / F := by field_simp [hF_pos.ne']

/-- If the ground eigenspace of `openChainHam m` is 1-dimensional (`m ≥ 1`), then `0 < openChainGap m`. -/
lemma openChainGap_pos_of_unique_ground {m : ℕ} (hm : 1 ≤ m)
    {ψ₀ : ChainIdx m → ℂ} (hψ₀_ne : ψ₀ ≠ 0)
    (huniq : ∀ v : ChainIdx m → ℂ,
      openChainHam m *ᵥ v = ((openChainGroundEnergy m : ℝ) : ℂ) • v → ∃ c : ℂ, v = c • ψ₀) :
    0 < openChainGap m := by
  have hcard : 2 ≤ Fintype.card (ChainIdx m) := two_le_card_chainIdx hm
  have hnn : 0 ≤ openChainGap m := openChainGap_nonneg m
  refine lt_of_le_of_ne hnn ?_
  intro hzero
  have hgap_def : openChainGap m =
      openChainSortedEig m ⟨1, hcard⟩ - openChainSortedEig m ⟨0, by omega⟩ := by
    unfold openChainGap; rw [dite_eq_left hcard]
  have heq01 : openChainSortedEig m ⟨1, hcard⟩ = openChainSortedEig m ⟨0, by omega⟩ := by linarith
  have hE0 : openChainSortedEig m ⟨0, by omega⟩ = openChainGroundEnergy m :=
    openChainSortedEig_zero (by omega)
  let e := (Fintype.equivFin (ChainIdx m)).symm
  let eig := (openChainHam_isHermitian m).eigenvalues ∘ e
  let σ := Tuple.sort eig
  let i0 : ChainIdx m := e (σ ⟨0, by omega⟩)
  let i1 : ChainIdx m := e (σ ⟨1, hcard⟩)
  have hi01 : i0 ≠ i1 := by
    intro h
    have h1 := σ.injective (e.injective h)
    have h2 := congrArg Fin.val h1
    simp at h2
  have hH := openChainHam_isHermitian m
  set U : Matrix (ChainIdx m) (ChainIdx m) ℂ := hH.eigenvectorUnitary.1
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let v0 : ChainIdx m → ℂ := fun r => U r i0
  let v1 : ChainIdx m → ℂ := fun r => U r i1
  have heig_vec : ∀ i : ChainIdx m,
      openChainHam m *ᵥ (fun r => U r i) = ((hH.eigenvalues i : ℝ) : ℂ) • (fun r => U r i) := by
    intro i
    have hUDU := herm_spectral_decomp hH
    have hUv : Uᴴ *ᵥ (fun r => U r i) = Pi.single i 1 := by
      ext k
      have h := congr_fun (congr_fun hU2 k) i
      simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply, Pi.single_apply] using h
    calc openChainHam m *ᵥ (fun r => U r i)
        = (U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ) *ᵥ
            (fun r => U r i) := by conv_lhs => rw [hUDU]
      _ = U *ᵥ (Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) *ᵥ
            (Uᴴ *ᵥ (fun r => U r i))) := by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = U *ᵥ (Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) *ᵥ Pi.single i 1) := by
            rw [hUv]
      _ = U *ᵥ (((hH.eigenvalues i : ℝ) : ℂ) • Pi.single i 1) := by
            congr 1; ext k; by_cases hki : k = i <;> simp [Matrix.mulVec_diagonal, hki]
      _ = ((hH.eigenvalues i : ℝ) : ℂ) • (U *ᵥ Pi.single i 1) := by rw [Matrix.mulVec_smul]
      _ = ((hH.eigenvalues i : ℝ) : ℂ) • (fun r => U r i) :=
            congrArg (((hH.eigenvalues i : ℝ) : ℂ) • ·) (funext fun r => by
              simp [mulVec, dotProduct, Pi.single_apply])
  have hv0_eig : openChainHam m *ᵥ v0 = ((openChainGroundEnergy m : ℝ) : ℂ) • v0 := by
    have h := heig_vec i0
    have hl : hH.eigenvalues i0 = openChainGroundEnergy m := by
      rw [← hE0]; rfl
    rwa [hl] at h
  have hv1_eig : openChainHam m *ᵥ v1 = ((openChainGroundEnergy m : ℝ) : ℂ) • v1 := by
    have h := heig_vec i1
    have hl : hH.eigenvalues i1 = openChainGroundEnergy m := by
      rw [← hE0, ← heq01]; rfl
    rwa [hl] at h
  obtain ⟨c0, hc0⟩ := huniq v0 hv0_eig
  obtain ⟨c1, hc1⟩ := huniq v1 hv1_eig
  have hv0_norm : star v0 ⬝ᵥ v0 = 1 := by
    have h := congr_fun (congr_fun hU2 i0) i0
    simpa [Matrix.mul_apply, dotProduct, v0] using h
  have hv1_norm : star v1 ⬝ᵥ v1 = 1 := by
    have h := congr_fun (congr_fun hU2 i1) i1
    simpa [Matrix.mul_apply, dotProduct, v1] using h
  have hv01_orth : star v0 ⬝ᵥ v1 = 0 := by
    have h := congr_fun (congr_fun hU2 i0) i1
    simpa [Matrix.mul_apply, dotProduct, v0, v1, Matrix.one_apply, hi01] using h
  have hc0_ne : c0 ≠ 0 := by
    intro h; rw [h, zero_smul] at hc0; rw [hc0] at hv0_norm; simp at hv0_norm
  have hc1_ne : c1 ≠ 0 := by
    intro h; rw [h, zero_smul] at hc1; rw [hc1] at hv1_norm; simp at hv1_norm
  have hψ_dot_ne : star ψ₀ ⬝ᵥ ψ₀ ≠ 0 := by
    intro h0
    have hre : normSqG ψ₀ = 0 := by rw [← normSqG_eq_dotProduct_re, h0, Complex.zero_re]
    exact hψ₀_ne ((normSq_eq_zero_iff ψ₀).mp hre)
  rw [hc0, hc1, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hv01_orth
  have hne : star c0 * (c1 * (star ψ₀ ⬝ᵥ ψ₀)) ≠ 0 :=
    mul_ne_zero (star_ne_zero.mpr hc0_ne) (mul_ne_zero hc1_ne hψ_dot_ne)
  exact hne hv01_orth

/-! ### Section 4b: `su(2)` Ladder Operators, Marshall Basis & Uniqueness of Open-Chain Ground State -/

/-- Spin-1/2 raising/lowering operators `s^+ = s^x + i s^y`, `s^- = (s^+)ᴴ`. -/
def spinHalfSp : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def spinHalfSm : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- Spin-1 raising/lowering operators `S^+ = S^x + i S^y`, `S^- = (S^+)ᴴ`. -/
def spin1Sp : Matrix (Fin 3) (Fin 3) ℂ :=
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  !![0, r, 0; 0, 0, r; 0, 0, 0]

def spin1Sm : Matrix (Fin 3) (Fin 3) ℂ :=
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  !![0, 0, 0; r, 0, 0; 0, r, 0]

private lemma sqrt2_C_mul_self : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma inv_sqrt2_C_mul_sqrt2 :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  exact inv_mul_cancel₀ hne

private lemma two_mul_inv_sqrt2_C :
    (2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ) := by
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  calc (2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
        rw [sqrt2_C_mul_self]
    _ = ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by ring
    _ = ((Real.sqrt 2 : ℝ) : ℂ) := by rw [mul_inv_cancel₀ hne, mul_one]

private lemma spinHalfSm_conjTranspose : spinHalfSmᴴ = spinHalfSp := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinHalfSm, spinHalfSp]

private lemma spin1Sm_conjTranspose : spin1Smᴴ = spin1Sp := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spin1Sm, spin1Sp]

private lemma spinHalf_sp_eq : spinHalfX + Complex.I • spinHalfY = spinHalfSp := by
  have hII : ∀ z : ℂ, Complex.I * (Complex.I * z) = -z := fun z => by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinHalfX, spinHalfY, spinHalfSp, hII]
  norm_num

private lemma spin1_sp_eq : spin1X + Complex.I • spin1Y = spin1Sp := by
  have hII : ∀ z : ℂ, Complex.I * (Complex.I * z) = -z := fun z => by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spin1X, spin1Y, spin1Sp, hII, ← two_mul, two_mul_inv_sqrt2_C]

private lemma spinHalf_comm_Sp_Sm :
    spinHalfSp * spinHalfSm - spinHalfSm * spinHalfSp = (2 : ℂ) • spinHalfZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinHalfSp, spinHalfSm, spinHalfZ]

private lemma spin1_comm_Sp_Sm :
    spin1Sp * spin1Sm - spin1Sm * spin1Sp = (2 : ℂ) • spin1Z := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spin1Sp, spin1Sm, spin1Z, sqrt2_C_mul_self]

private lemma spinHalf_comm_X_Sp :
    spinHalfX * spinHalfSp - spinHalfSp * spinHalfX = -spinHalfZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinHalfX, spinHalfSp, spinHalfZ]

private lemma spinHalf_comm_Y_Sp :
    spinHalfY * spinHalfSp - spinHalfSp * spinHalfY = -Complex.I • spinHalfZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinHalfY, spinHalfSp, spinHalfZ]

private lemma spinHalf_comm_Z_Sp :
    spinHalfZ * spinHalfSp - spinHalfSp * spinHalfZ = spinHalfSp := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinHalfZ, spinHalfSp]
  norm_num

private lemma spin1_comm_X_Sp :
    spin1X * spin1Sp - spin1Sp * spin1X = -spin1Z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spin1X, spin1Sp, spin1Z]

private lemma spin1_comm_Y_Sp :
    spin1Y * spin1Sp - spin1Sp * spin1Y = -Complex.I • spin1Z := by
  have hmul : ((Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = Complex.I := by
    rw [mul_left_comm, mul_comm ((Real.sqrt 2 : ℝ) : ℂ), inv_sqrt2_C_mul_sqrt2, mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spin1Y, spin1Sp, spin1Z, hmul]

private lemma spin1_comm_Z_Sp :
    spin1Z * spin1Sp - spin1Sp * spin1Z = spin1Sp := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spin1Z, spin1Sp]

/-- Universal algebraic `su(2)` invariance of a Heisenberg dot product `A · B` under `A^+ + B^+`
    for any two commuting spin representations `A, B`. -/
private lemma heis_dot_comm_sum_sp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ax Ay Az Ap Bx By Bz Bp : Matrix ι ι ℂ)
    (hAp : Ax + Complex.I • Ay = Ap) (hBp : Bx + Complex.I • By = Bp)
    (hAX : Ax * Ap - Ap * Ax = -Az) (hAY : Ay * Ap - Ap * Ay = -Complex.I • Az)
    (hAZ : Az * Ap - Ap * Az = Ap)
    (hBX : Bx * Bp - Bp * Bx = -Bz) (hBY : By * Bp - Bp * By = -Complex.I • Bz)
    (hBZ : Bz * Bp - Bp * Bz = Bp)
    (hX_Bp : Ax * Bp = Bp * Ax) (hY_Bp : Ay * Bp = Bp * Ay) (hZ_Bp : Az * Bp = Bp * Az)
    (hAp_X : Ap * Bx = Bx * Ap) (hAp_Y : Ap * By = By * Ap) (hAp_Z : Ap * Bz = Bz * Ap) :
    (Ax * Bx + Ay * By + Az * Bz) * (Ap + Bp) = (Ap + Bp) * (Ax * Bx + Ay * By + Az * Bz) := by
  apply sub_eq_zero.mp
  have h1 : (Ax * Bx) * (Ap + Bp) - (Ap + Bp) * (Ax * Bx) = -Az * Bx - Ax * Bz := by
    calc (Ax * Bx) * (Ap + Bp) - (Ap + Bp) * (Ax * Bx)
        = (Ax * Ap - Ap * Ax) * Bx + Ax * (Bx * Bp - Bp * Bx) := by
            simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_assoc]
            rw [← hAp_X, ← Matrix.mul_assoc Ax Bx Bp, ← Matrix.mul_assoc Bp Ax Bx, ← hX_Bp]
            simp only [Matrix.mul_assoc]; abel
      _ = (-Az) * Bx + Ax * (-Bz) := by rw [hAX, hBX]
      _ = -Az * Bx - Ax * Bz := by simp [sub_eq_add_neg]
  have h2 : (Ay * By) * (Ap + Bp) - (Ap + Bp) * (Ay * By) =
      -(Complex.I • (Az * By)) - Complex.I • (Ay * Bz) := by
    calc (Ay * By) * (Ap + Bp) - (Ap + Bp) * (Ay * By)
        = (Ay * Ap - Ap * Ay) * By + Ay * (By * Bp - Bp * By) := by
            simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_assoc]
            rw [← hAp_Y, ← Matrix.mul_assoc Ay By Bp, ← Matrix.mul_assoc Bp Ay By, ← hY_Bp]
            simp only [Matrix.mul_assoc]; abel
      _ = (-Complex.I • Az) * By + Ay * (-Complex.I • Bz) := by rw [hAY, hBY]
      _ = -(Complex.I • (Az * By)) - Complex.I • (Ay * Bz) := by
            simp [sub_eq_add_neg]
  have h3 : (Az * Bz) * (Ap + Bp) - (Ap + Bp) * (Az * Bz) = Ap * Bz + Az * Bp := by
    calc (Az * Bz) * (Ap + Bp) - (Ap + Bp) * (Az * Bz)
        = (Az * Ap - Ap * Az) * Bz + Az * (Bz * Bp - Bp * Bz) := by
            simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_assoc]
            rw [← hAp_Z, ← Matrix.mul_assoc Az Bz Bp, ← Matrix.mul_assoc Bp Az Bz, ← hZ_Bp]
            simp only [Matrix.mul_assoc]; abel
      _ = Ap * Bz + Az * Bp := by rw [hAZ, hBZ]
  have htot : (Ax * Bx + Ay * By + Az * Bz) * (Ap + Bp) -
      (Ap + Bp) * (Ax * Bx + Ay * By + Az * Bz) =
      ((Ax * Bx) * (Ap + Bp) - (Ap + Bp) * (Ax * Bx)) +
      ((Ay * By) * (Ap + Bp) - (Ap + Bp) * (Ay * By)) +
      ((Az * Bz) * (Ap + Bp) - (Ap + Bp) * (Az * Bz)) := by
    simp only [add_mul, mul_add]; abel
  rw [htot, h1, h2, h3, ← hAp, ← hBp]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, neg_mul]
  abel

private lemma matrix_sub_kronecker {α β γ δ : Type*} (A B : Matrix α β ℂ) (C : Matrix γ δ ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [sub_mul]

private lemma matrix_kronecker_sub {α β γ δ : Type*} (A : Matrix α β ℂ) (B C : Matrix γ δ ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [mul_sub]

private lemma matrix_neg_kronecker {α β γ δ : Type*} (A : Matrix α β ℂ) (B : Matrix γ δ ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp

private lemma matrix_kronecker_neg {α β γ δ : Type*} (A : Matrix α β ℂ) (B : Matrix γ δ ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp

/-- Single-cell spin ladder & `S^z` operators on `CellIdx`. -/
def cellSp : Matrix CellIdx CellIdx ℂ :=
  (spinHalfSp ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) +
  ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (spin1Sp ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) +
  ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ spinHalfSp))

def cellSm : Matrix CellIdx CellIdx ℂ :=
  (spinHalfSm ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) +
  ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (spin1Sm ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) +
  ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ spinHalfSm))

def cellSz : Matrix CellIdx CellIdx ℂ :=
  (spinHalfZ ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) +
  ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (spin1Z ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) +
  ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ spinHalfZ))

lemma cellSm_conjTranspose : cellSmᴴ = cellSp := by
  unfold cellSm cellSp
  simp only [conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    spinHalfSm_conjTranspose, spin1Sm_conjTranspose]

lemma cellSp_conjTranspose : cellSpᴴ = cellSm := by
  rw [← cellSm_conjTranspose, conjTranspose_conjTranspose]

lemma cell_comm_Sp_Sm : cellSp * cellSm - cellSm * cellSp = (2 : ℂ) • cellSz := by
  unfold cellSp cellSm cellSz
  simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    smul_add]
  have h1 : (spinHalfSp * spinHalfSm) ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
      (spinHalfSm * spinHalfSp) ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (2 : ℂ) • (spinHalfZ ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
    rw [← matrix_sub_kronecker, spinHalf_comm_Sp_Sm, Matrix.smul_kronecker]
  have h2 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((spin1Sp * spin1Sm) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((spin1Sm * spin1Sp) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (spin1Z ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
    rw [← matrix_kronecker_sub, ← matrix_sub_kronecker, spin1_comm_Sp_Sm,
      Matrix.smul_kronecker, Matrix.kronecker_smul]
  have h3 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (spinHalfSp * spinHalfSm)) -
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (spinHalfSm * spinHalfSp)) =
      (2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ spinHalfZ)) := by
    rw [← matrix_kronecker_sub, ← matrix_kronecker_sub, spinHalf_comm_Sp_Sm,
      Matrix.kronecker_smul, Matrix.kronecker_smul]
  rw [← h1, ← h2, ← h3]; abel

lemma cellHam_comm_cellSp : cellHam * cellSp = cellSp * cellHam := by
  let I2 : Matrix (Fin 2) (Fin 2) ℂ := 1
  let I3 : Matrix (Fin 3) (Fin 3) ℂ := 1
  let aX := spinHalfX ⊗ₖ (I3 ⊗ₖ I2)
  let aY := spinHalfY ⊗ₖ (I3 ⊗ₖ I2)
  let aZ := spinHalfZ ⊗ₖ (I3 ⊗ₖ I2)
  let aP := spinHalfSp ⊗ₖ (I3 ⊗ₖ I2)
  let dX := I2 ⊗ₖ (spin1X ⊗ₖ I2)
  let dY := I2 ⊗ₖ (spin1Y ⊗ₖ I2)
  let dZ := I2 ⊗ₖ (spin1Z ⊗ₖ I2)
  let dP := I2 ⊗ₖ (spin1Sp ⊗ₖ I2)
  let bX := I2 ⊗ₖ (I3 ⊗ₖ spinHalfX)
  let bY := I2 ⊗ₖ (I3 ⊗ₖ spinHalfY)
  let bZ := I2 ⊗ₖ (I3 ⊗ₖ spinHalfZ)
  let bP := I2 ⊗ₖ (I3 ⊗ₖ spinHalfSp)
  have hleft : (aX * dX + aY * dY + aZ * dZ) * (aP + dP) =
      (aP + dP) * (aX * dX + aY * dY + aZ * dZ) := by
    refine heis_dot_comm_sum_sp aX aY aZ aP dX dY dZ dP ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [aX, aY, aP, ← Matrix.smul_kronecker, ← Matrix.add_kronecker, spinHalf_sp_eq]
    · dsimp only [dX, dY, dP]
      rw [← Matrix.kronecker_smul, ← Matrix.smul_kronecker, ← Matrix.kronecker_add,
        ← Matrix.add_kronecker, spin1_sp_eq]
    · simp only [aX, aP, aZ, I2, I3, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        ← matrix_sub_kronecker, spinHalf_comm_X_Sp, matrix_neg_kronecker]
    · simp only [aY, aP, aZ, I2, I3, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        ← matrix_sub_kronecker, spinHalf_comm_Y_Sp, Matrix.smul_kronecker]
    · simp only [aZ, aP, I2, I3, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        ← matrix_sub_kronecker, spinHalf_comm_Z_Sp]
    · simp only [dX, dP, dZ, I2, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        ← matrix_kronecker_sub, ← matrix_sub_kronecker, spin1_comm_X_Sp,
        matrix_neg_kronecker, matrix_kronecker_neg]
    · simp only [dY, dP, dZ, I2, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        ← matrix_kronecker_sub, ← matrix_sub_kronecker, spin1_comm_Y_Sp,
        Matrix.smul_kronecker, Matrix.kronecker_smul]
    · simp only [dZ, dP, I2, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        ← matrix_kronecker_sub, ← matrix_sub_kronecker, spin1_comm_Z_Sp]
    all_goals simp only [aX, aY, aZ, aP, dX, dY, dZ, dP, I2, I3,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hright : (dX * bX + dY * bY + dZ * bZ) * (dP + bP) =
      (dP + bP) * (dX * bX + dY * bY + dZ * bZ) := by
    refine heis_dot_comm_sum_sp dX dY dZ dP bX bY bZ bP ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only [dX, dY, dP]
      rw [← Matrix.kronecker_smul, ← Matrix.smul_kronecker, ← Matrix.kronecker_add,
        ← Matrix.add_kronecker, spin1_sp_eq]
    · simp only [bX, bY, bP, ← Matrix.kronecker_smul, ← Matrix.kronecker_add, spinHalf_sp_eq]
    · simp only [dX, dP, dZ, I2, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        ← matrix_kronecker_sub, ← matrix_sub_kronecker, spin1_comm_X_Sp,
        matrix_neg_kronecker, matrix_kronecker_neg]
    · simp only [dY, dP, dZ, I2, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        ← matrix_kronecker_sub, ← matrix_sub_kronecker, spin1_comm_Y_Sp,
        Matrix.smul_kronecker, Matrix.kronecker_smul]
    · simp only [dZ, dP, I2, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        ← matrix_kronecker_sub, ← matrix_sub_kronecker, spin1_comm_Z_Sp]
    · simp only [bX, bP, bZ, I2, I3, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        ← matrix_kronecker_sub, spinHalf_comm_X_Sp, matrix_kronecker_neg]
    · simp only [bY, bP, bZ, I2, I3, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        ← matrix_kronecker_sub, spinHalf_comm_Y_Sp, Matrix.kronecker_smul]
    · simp only [bZ, bP, I2, I3, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        ← matrix_kronecker_sub, spinHalf_comm_Z_Sp]
    all_goals simp only [dX, dY, dZ, dP, bX, bY, bZ, bP, I2, I3,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have h1 : (aX * dX + aY * dY + aZ * dZ) * bP = bP * (aX * dX + aY * dY + aZ * dZ) := by
    simp only [aX, aY, aZ, dX, dY, dZ, bP, I2, I3, add_mul, mul_add,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have h2 : (dX * bX + dY * bY + dZ * bZ) * aP = aP * (dX * bX + dY * bY + dZ * bZ) := by
    simp only [dX, dY, dZ, bX, bY, bZ, aP, I2, I3, add_mul, mul_add,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hcell : cellHam = (aX * dX + aY * dY + aZ * dZ) + (dX * bX + dY * bY + dZ * bZ) := by
    unfold cellHam
    simp only [aX, aY, aZ, dX, dY, dZ, bX, bY, bZ, I2, I3,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hsp : cellSp = (aP + dP) + bP := rfl
  have hsp2 : cellSp = aP + (dP + bP) := by
    unfold cellSp; simp only [aP, dP, bP, I2, I3, add_assoc]
  rw [hcell, add_mul, mul_add]
  have hA : (aX * dX + aY * dY + aZ * dZ) * cellSp = cellSp * (aX * dX + aY * dY + aZ * dZ) := by
    conv_lhs => rw [hsp, mul_add, hleft, h1]
    conv_rhs => rw [hsp, add_mul]
  have hB : (dX * bX + dY * bY + dZ * bZ) * cellSp = cellSp * (dX * bX + dY * bY + dZ * bZ) := by
    conv_lhs => rw [hsp2, mul_add, hright, h2]
    conv_rhs => rw [hsp2, add_mul]
  rw [hA, hB]

private lemma sqrt2_mul_inv_sqrt6_C :
    ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by
  have hr : Real.sqrt 2 * (Real.sqrt 6)⁻¹ = (Real.sqrt 3)⁻¹ := by
    have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [h6, mul_inv, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
  exact_mod_cast hr

private lemma sqrt2_mul_inv_sqrt3_C :
    ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ =
      (2 : ℂ) * ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ := by
  have hr : Real.sqrt 2 * (Real.sqrt 3)⁻¹ = 2 * (Real.sqrt 6)⁻¹ := by
    have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [h6]; field_simp [h2ne, h3ne]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact_mod_cast hr

lemma cellSp_mulVec_cellSinglet : cellSp *ᵥ cellSinglet = 0 := by
  have hsupp : ∀ r : CellIdx, (cellSp *ᵥ cellSinglet) r =
      cellSp r (0, 2, 0) * cellSinglet (0, 2, 0) +
      cellSp r (0, 1, 1) * cellSinglet (0, 1, 1) +
      cellSp r (1, 1, 0) * cellSinglet (1, 1, 0) +
      cellSp r (1, 0, 1) * cellSinglet (1, 0, 1) := by
    intro r
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      cellSinglet, Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, add_zero, zero_add]
    ring
  ext ⟨a, d, b⟩
  rw [hsupp (a, d, b)]
  fin_cases a <;> fin_cases d <;> fin_cases b <;>
    simp [cellSp, cellSinglet, spinHalfSp, spin1Sp, sqrt2_mul_inv_sqrt6_C, sqrt2_mul_inv_sqrt3_C]
  ring

lemma cellSm_mulVec_cellSinglet : cellSm *ᵥ cellSinglet = 0 := by
  have hsupp : ∀ r : CellIdx, (cellSm *ᵥ cellSinglet) r =
      cellSm r (0, 2, 0) * cellSinglet (0, 2, 0) +
      cellSm r (0, 1, 1) * cellSinglet (0, 1, 1) +
      cellSm r (1, 1, 0) * cellSinglet (1, 1, 0) +
      cellSm r (1, 0, 1) * cellSinglet (1, 0, 1) := by
    intro r
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      cellSinglet, Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, add_zero, zero_add]
    ring
  ext ⟨a, d, b⟩
  rw [hsupp (a, d, b)]
  fin_cases a <;> fin_cases d <;> fin_cases b <;>
    simp [cellSm, cellSinglet, spinHalfSm, spin1Sm, sqrt2_mul_inv_sqrt6_C, sqrt2_mul_inv_sqrt3_C]
  ring

/-- Integer magnetization weight `k(a, D, b) = a + D + b ∈ {0, ..., 4}` (`S^z = 2 - k`). -/
def cellWeight (x : CellIdx) : ℕ := x.1.val + x.2.1.val + x.2.2.val

/-- Total chain magnetization weight `∑_i k(c_i) ∈ {0, ..., 4m}` (`S^z = 2m - chainWeight c`). -/
def chainWeight {m : ℕ} (c : ChainIdx m) : ℕ := ∑ i : Fin m, cellWeight (c i)

/-- Total chain spin ladder and `S^z` operators. -/
def chainSp (m : ℕ) : Matrix (ChainIdx m) (ChainIdx m) ℂ := ∑ i : Fin m, cellOpAt m i cellSp
def chainSm (m : ℕ) : Matrix (ChainIdx m) (ChainIdx m) ℂ := ∑ i : Fin m, cellOpAt m i cellSm
def chainSz (m : ℕ) : Matrix (ChainIdx m) (ChainIdx m) ℂ := ∑ i : Fin m, cellOpAt m i cellSz

lemma chainSm_conjTranspose (m : ℕ) : (chainSm m)ᴴ = chainSp m := by
  unfold chainSm chainSp
  ext r c
  simp only [conjTranspose_apply, Matrix.sum_apply, star_sum, cellOpAt, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : (∀ j : Fin m, j ≠ i → c j = r j) ↔ (∀ j : Fin m, j ≠ i → r j = c j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  split_ifs with h1 h2 h2
  · exact congr_fun (congr_fun cellSm_conjTranspose (r i)) (c i)
  · exact absurd (heq.mp h1) h2
  · exact absurd (heq.mpr h2) h1
  · exact star_zero ℂ

lemma chainSp_conjTranspose (m : ℕ) : (chainSp m)ᴴ = chainSm m := by
  rw [← chainSm_conjTranspose, conjTranspose_conjTranspose]

lemma chain_comm_Sp_Sm (m : ℕ) :
    chainSp m * chainSm m - chainSm m * chainSp m = (2 : ℂ) • chainSz m := by
  unfold chainSp chainSm chainSz
  rw [Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
  simp_rw [Finset.mul_sum]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [cellOpAt_mul_same, cellOpAt_mul_same]
    have hsub : cellOpAt m i (cellSp * cellSm) - cellOpAt m i (cellSm * cellSp) =
        cellOpAt m i (cellSp * cellSm - cellSm * cellSp) := by
      ext r c; simp only [Matrix.sub_apply, cellOpAt, Matrix.of_apply]; split_ifs <;> simp
    rw [hsub, cell_comm_Sp_Sm]
    ext r c; simp only [cellOpAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
  · intro j _ hji
    rw [cellOpAt_comm_ne (Ne.symm hji), sub_self]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma cellOpAt_add (m : ℕ) (i : Fin m) (A B : Matrix CellIdx CellIdx ℂ) :
    cellOpAt m i (A + B) = cellOpAt m i A + cellOpAt m i B := by
  ext r c; simp only [cellOpAt, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

private lemma cellOpAt_sub (m : ℕ) (i : Fin m) (A B : Matrix CellIdx CellIdx ℂ) :
    cellOpAt m i (A - B) = cellOpAt m i A - cellOpAt m i B := by
  ext r c; simp only [cellOpAt, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

private lemma cellOpAt_smul (m : ℕ) (i : Fin m) (c : ℂ) (A : Matrix CellIdx CellIdx ℂ) :
    cellOpAt m i (c • A) = c • cellOpAt m i A := by
  ext r c'; simp only [cellOpAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma cellOpAt_neg (m : ℕ) (i : Fin m) (A : Matrix CellIdx CellIdx ℂ) :
    cellOpAt m i (-A) = -cellOpAt m i A := by
  ext r c; simp only [cellOpAt, Matrix.of_apply, Matrix.neg_apply]; split_ifs <;> simp

private lemma chainConnector_comm_chainSp (m : ℕ) {p q : Fin m} (hpq : p ≠ q) :
    chainConnector m p q * chainSp m = chainSp m * chainConnector m p q := by
  -- Split `chainSp m` into `{p, q}` and `j ∉ {p, q}`
  have hcomm_other : ∀ k : Fin m, k ≠ p → k ≠ q →
      chainConnector m p q * cellOpAt m k cellSp = cellOpAt m k cellSp * chainConnector m p q := by
    intro k hkp hkq
    unfold chainConnector
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    calc cellOpAt m p (rightTipOp α) * cellOpAt m q (leftTipOp α) * cellOpAt m k cellSp
        = cellOpAt m p (rightTipOp α) * (cellOpAt m q (leftTipOp α) * cellOpAt m k cellSp) := by
            rw [Matrix.mul_assoc]
      _ = cellOpAt m p (rightTipOp α) * (cellOpAt m k cellSp * cellOpAt m q (leftTipOp α)) := by
            rw [cellOpAt_comm_ne hkq.symm]
      _ = (cellOpAt m p (rightTipOp α) * cellOpAt m k cellSp) * cellOpAt m q (leftTipOp α) := by
            rw [Matrix.mul_assoc]
      _ = (cellOpAt m k cellSp * cellOpAt m p (rightTipOp α)) * cellOpAt m q (leftTipOp α) := by
            rw [cellOpAt_comm_ne hkp.symm]
      _ = cellOpAt m k cellSp * (cellOpAt m p (rightTipOp α) * cellOpAt m q (leftTipOp α)) := by
            rw [Matrix.mul_assoc]
  -- On `{p, q}`, split `cellSp` into tip + rest
  let I2 : Matrix (Fin 2) (Fin 2) ℂ := 1
  let I3 : Matrix (Fin 3) (Fin 3) ℂ := 1
  let leftSp : Matrix CellIdx CellIdx ℂ := spinHalfSp ⊗ₖ (I3 ⊗ₖ I2)
  let midSp : Matrix CellIdx CellIdx ℂ := I2 ⊗ₖ (spin1Sp ⊗ₖ I2)
  let rightSp : Matrix CellIdx CellIdx ℂ := I2 ⊗ₖ (I3 ⊗ₖ spinHalfSp)
  have hR_comm_LM : ∀ α : Fin 3, rightTipOp α * (leftSp + midSp) = (leftSp + midSp) * rightTipOp α := by
    intro α
    unfold rightTipOp
    simp only [leftSp, midSp, I2, I3, mul_add, add_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hL_comm_MR : ∀ α : Fin 3, leftTipOp α * (midSp + rightSp) = (midSp + rightSp) * leftTipOp α := by
    intro α
    unfold leftTipOp
    simp only [midSp, rightSp, I2, I3, mul_add, add_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hconn_rest :
      chainConnector m p q * (cellOpAt m p (leftSp + midSp) + cellOpAt m q (midSp + rightSp)) =
      (cellOpAt m p (leftSp + midSp) + cellOpAt m q (midSp + rightSp)) * chainConnector m p q := by
    rw [mul_add, add_mul]
    congr 1
    · unfold chainConnector
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      calc cellOpAt m p (rightTipOp α) * cellOpAt m q (leftTipOp α) * cellOpAt m p (leftSp + midSp)
          = cellOpAt m p (rightTipOp α) * (cellOpAt m p (leftSp + midSp) * cellOpAt m q (leftTipOp α)) := by
              rw [Matrix.mul_assoc, cellOpAt_comm_ne hpq.symm]
        _ = cellOpAt m p (rightTipOp α * (leftSp + midSp)) * cellOpAt m q (leftTipOp α) := by
              rw [← Matrix.mul_assoc, cellOpAt_mul_same]
        _ = cellOpAt m p ((leftSp + midSp) * rightTipOp α) * cellOpAt m q (leftTipOp α) := by
              rw [hR_comm_LM]
        _ = cellOpAt m p (leftSp + midSp) * (cellOpAt m p (rightTipOp α) * cellOpAt m q (leftTipOp α)) := by
              rw [← cellOpAt_mul_same, Matrix.mul_assoc]
    · unfold chainConnector
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      calc cellOpAt m p (rightTipOp α) * cellOpAt m q (leftTipOp α) * cellOpAt m q (midSp + rightSp)
          = cellOpAt m p (rightTipOp α) * cellOpAt m q (leftTipOp α * (midSp + rightSp)) := by
              rw [Matrix.mul_assoc, cellOpAt_mul_same]
        _ = cellOpAt m p (rightTipOp α) * cellOpAt m q ((midSp + rightSp) * leftTipOp α) := by
              rw [hL_comm_MR]
        _ = (cellOpAt m p (rightTipOp α) * cellOpAt m q (midSp + rightSp)) * cellOpAt m q (leftTipOp α) := by
              rw [← cellOpAt_mul_same, Matrix.mul_assoc]
        _ = cellOpAt m q (midSp + rightSp) * (cellOpAt m p (rightTipOp α) * cellOpAt m q (leftTipOp α)) := by
              rw [cellOpAt_comm_ne hpq, Matrix.mul_assoc]
  have hconn_pair :
      chainConnector m p q * (cellOpAt m p rightSp + cellOpAt m q leftSp) =
      (cellOpAt m p rightSp + cellOpAt m q leftSp) * chainConnector m p q := by
    let Ax := cellOpAt m p (rightTipOp 0)
    let Ay := cellOpAt m p (rightTipOp 1)
    let Az := cellOpAt m p (rightTipOp 2)
    let Ap := cellOpAt m p rightSp
    let Bx := cellOpAt m q (leftTipOp 0)
    let By := cellOpAt m q (leftTipOp 1)
    let Bz := cellOpAt m q (leftTipOp 2)
    let Bp := cellOpAt m q leftSp
    have hconn_eq : chainConnector m p q = Ax * Bx + Ay * By + Az * Bz := by
      unfold chainConnector; simp [Fin.sum_univ_three, Ax, Ay, Az, Bx, By, Bz]
    rw [hconn_eq]
    refine heis_dot_comm_sum_sp Ax Ay Az Ap Bx By Bz Bp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [← cellOpAt_smul, ← cellOpAt_add]
      apply congrArg (cellOpAt m p); unfold rightTipOp spinHalfComp
      simp only [rightSp, I2, I3, ← Matrix.kronecker_smul, ← Matrix.kronecker_add, spinHalf_sp_eq]
    · rw [← cellOpAt_smul, ← cellOpAt_add]
      apply congrArg (cellOpAt m q); unfold leftTipOp spinHalfComp
      simp only [leftSp, I2, I3, ← Matrix.smul_kronecker, ← Matrix.add_kronecker, spinHalf_sp_eq]
    · rw [cellOpAt_mul_same, cellOpAt_mul_same, ← cellOpAt_sub, ← cellOpAt_neg]
      apply congrArg (cellOpAt m p); unfold rightTipOp spinHalfComp
      simp only [rightSp, I2, I3, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← matrix_kronecker_sub,
        spinHalf_comm_X_Sp, matrix_kronecker_neg]
    · rw [cellOpAt_mul_same, cellOpAt_mul_same, ← cellOpAt_sub, ← cellOpAt_smul]
      apply congrArg (cellOpAt m p); unfold rightTipOp spinHalfComp
      simp only [rightSp, I2, I3, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← matrix_kronecker_sub,
        spinHalf_comm_Y_Sp, Matrix.kronecker_smul]
    · rw [cellOpAt_mul_same, cellOpAt_mul_same, ← cellOpAt_sub]
      apply congrArg (cellOpAt m p); unfold rightTipOp spinHalfComp
      simp only [rightSp, I2, I3, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← matrix_kronecker_sub,
        spinHalf_comm_Z_Sp]
    · rw [cellOpAt_mul_same, cellOpAt_mul_same, ← cellOpAt_sub, ← cellOpAt_neg]
      apply congrArg (cellOpAt m q); unfold leftTipOp spinHalfComp
      simp only [leftSp, I2, I3, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← matrix_sub_kronecker,
        spinHalf_comm_X_Sp, matrix_neg_kronecker]
    · rw [cellOpAt_mul_same, cellOpAt_mul_same, ← cellOpAt_sub, ← cellOpAt_smul]
      apply congrArg (cellOpAt m q); unfold leftTipOp spinHalfComp
      simp only [leftSp, I2, I3, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← matrix_sub_kronecker,
        spinHalf_comm_Y_Sp, Matrix.smul_kronecker]
    · rw [cellOpAt_mul_same, cellOpAt_mul_same, ← cellOpAt_sub]
      apply congrArg (cellOpAt m q); unfold leftTipOp spinHalfComp
      simp only [leftSp, I2, I3, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← matrix_sub_kronecker,
        spinHalf_comm_Z_Sp]
    all_goals exact cellOpAt_comm_ne hpq _ _
  have hsp_split : cellOpAt m p cellSp + cellOpAt m q cellSp =
      (cellOpAt m p (leftSp + midSp) + cellOpAt m q (midSp + rightSp)) +
      (cellOpAt m p rightSp + cellOpAt m q leftSp) := by
    have hp_sp : cellSp = (leftSp + midSp) + rightSp := rfl
    have hq_sp : cellSp = leftSp + (midSp + rightSp) := by
      unfold cellSp; simp only [leftSp, midSp, rightSp, I2, I3, add_assoc]
    conv_lhs => arg 1; rw [hp_sp, cellOpAt_add]
    conv_lhs => arg 2; rw [hq_sp, cellOpAt_add]
    abel
  have hchain_split : chainSp m = (cellOpAt m p cellSp + cellOpAt m q cellSp) +
      ∑ k ∈ (Finset.univ.erase p).erase q, cellOpAt m k cellSp := by
    unfold chainSp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
    rw [← Finset.add_sum_erase _ _ hq_mem, add_assoc]
  rw [hchain_split, mul_add, add_mul]
  have hpart1 : chainConnector m p q * (cellOpAt m p cellSp + cellOpAt m q cellSp) =
      (cellOpAt m p cellSp + cellOpAt m q cellSp) * chainConnector m p q := by
    rw [hsp_split, mul_add, add_mul, hconn_rest, hconn_pair]
  have hpart2 : chainConnector m p q * (∑ k ∈ (Finset.univ.erase p).erase q, cellOpAt m k cellSp) =
      (∑ k ∈ (Finset.univ.erase p).erase q, cellOpAt m k cellSp) * chainConnector m p q := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkq : k ≠ q := (Finset.mem_erase.mp hk).1
    have hkp : k ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    exact hcomm_other k hkp hkq
  rw [hpart1, hpart2]

lemma openChainHam_comm_chainSp (m : ℕ) :
    openChainHam m * chainSp m = chainSp m * openChainHam m := by
  unfold openChainHam
  rw [add_mul, mul_add]
  have h1 : (∑ i : Fin m, cellOpAt m i cellHam) * chainSp m =
      chainSp m * (∑ i : Fin m, cellOpAt m i cellHam) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold chainSp
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; rw [cellOpAt_mul_same, cellOpAt_mul_same, cellHam_comm_cellSp]
    · exact cellOpAt_comm_ne hij _ _
  have h2 : (∑ j : Fin (m - 1), chainConnector m ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩) * chainSp m =
      chainSp m * (∑ j : Fin (m - 1), chainConnector m ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ =>
      chainConnector_comm_chainSp m (by intro h; have := congrArg Fin.val h; simp at this)
  rw [h1, h2]

lemma openChainHam_comm_chainSm (m : ℕ) :
    openChainHam m * chainSm m = chainSm m * openChainHam m := by
  have h := congrArg Matrix.conjTranspose (openChainHam_comm_chainSp m)
  rw [conjTranspose_mul, conjTranspose_mul, (openChainHam_isHermitian m).eq,
    chainSp_conjTranspose] at h
  exact h.symm

lemma cellSz_apply (x y : CellIdx) :
    cellSz x y = if x = y then ((2 - (cellWeight x : ℤ) : ℤ) : ℂ) else 0 := by
  rcases x with ⟨a, d, b⟩; rcases y with ⟨a', d', b'⟩
  fin_cases a <;> fin_cases d <;> fin_cases b <;>
    fin_cases a' <;> fin_cases d' <;> fin_cases b' <;>
    simp [cellSz, cellWeight, spinHalfZ, spin1Z] <;> norm_num

lemma chainSz_apply (m : ℕ) (r c : ChainIdx m) :
    chainSz m r c = if r = c then ((2 * (m : ℤ) - (chainWeight r : ℤ) : ℤ) : ℂ) else 0 := by
  unfold chainSz
  simp only [Matrix.sum_apply, cellOpAt, Matrix.of_apply, cellSz_apply]
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte, imp_true_iff, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold chainWeight
    simp only [Nat.cast_sum]; ring
  · rw [ite_eq_right hrc]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hall : ∀ j : Fin m, j ≠ i → r j = c j
    · rw [ite_eq_left hall]
      have hne : r i ≠ c i := fun h => hrc (funext fun j => if hj : j = i then hj ▸ h else hall j hj)
      rw [ite_eq_right hne]
    · rw [ite_eq_right hall]

private lemma cellSp_weight_shift (x y : CellIdx) (h : cellSp x y ≠ 0) :
    cellWeight x + 1 = cellWeight y := by
  rcases x with ⟨a, d, b⟩; rcases y with ⟨a', d', b'⟩
  fin_cases a <;> fin_cases d <;> fin_cases b <;>
    fin_cases a' <;> fin_cases d' <;> fin_cases b' <;>
    simp [cellSp, cellWeight, spinHalfSp, spin1Sp] at h ⊢

private lemma cellSm_weight_shift (x y : CellIdx) (h : cellSm x y ≠ 0) :
    cellWeight x = cellWeight y + 1 := by
  rcases x with ⟨a, d, b⟩; rcases y with ⟨a', d', b'⟩
  fin_cases a <;> fin_cases d <;> fin_cases b <;>
    fin_cases a' <;> fin_cases d' <;> fin_cases b' <;>
    simp [cellSm, cellWeight, spinHalfSm, spin1Sm] at h ⊢

private lemma cellHam_weight_preserve (x y : CellIdx) (h : cellHam x y ≠ 0) :
    cellWeight x = cellWeight y := by
  rcases x with ⟨a, d, b⟩; rcases y with ⟨a', d', b'⟩
  fin_cases a <;> fin_cases d <;> fin_cases b <;>
    fin_cases a' <;> fin_cases d' <;> fin_cases b' <;>
    simp [cellHam, cellWeight, spinHalfX, spinHalfY, spinHalfZ, spin1X, spin1Y, spin1Z] at h ⊢ <;>
    (exfalso; apply h; ring_nf; simp [Complex.I_sq])

private lemma sum_two_spinHalf_weight_preserve (a b a' b' : Fin 2)
    (h : spinHalfX a a' * spinHalfX b b' + spinHalfY a a' * spinHalfY b b' +
      spinHalfZ a a' * spinHalfZ b b' ≠ 0) :
    a.val + b.val = a'.val + b'.val := by
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [spinHalfX, spinHalfY, spinHalfZ] at h ⊢ <;>
    (exfalso; apply h; ring_nf; simp [Complex.I_sq])

lemma chainSp_weight_shift (m : ℕ) (r c : ChainIdx m) (h : chainSp m r c ≠ 0) :
    chainWeight r + 1 = chainWeight c := by
  unfold chainSp at h
  rw [Matrix.sum_apply] at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [cellOpAt, Matrix.of_apply] at hi
  by_cases hall : ∀ j : Fin m, j ≠ i → r j = c j
  · rw [ite_eq_left hall] at hi
    have hw := cellSp_weight_shift (r i) (c i) hi
    unfold chainWeight
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, cellWeight (r j) =
        ∑ j ∈ Finset.univ.erase i, cellWeight (c j) :=
      Finset.sum_congr rfl fun j hj => by rw [hall j (Finset.mem_erase.mp hj).1]
    omega
  · rw [ite_eq_right hall] at hi; exact absurd rfl hi

lemma chainSm_weight_shift (m : ℕ) (r c : ChainIdx m) (h : chainSm m r c ≠ 0) :
    chainWeight r = chainWeight c + 1 := by
  unfold chainSm at h
  rw [Matrix.sum_apply] at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [cellOpAt, Matrix.of_apply] at hi
  by_cases hall : ∀ j : Fin m, j ≠ i → r j = c j
  · rw [ite_eq_left hall] at hi
    have hw := cellSm_weight_shift (r i) (c i) hi
    unfold chainWeight
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, cellWeight (r j) =
        ∑ j ∈ Finset.univ.erase i, cellWeight (c j) :=
      Finset.sum_congr rfl fun j hj => by rw [hall j (Finset.mem_erase.mp hj).1]
    omega
  · rw [ite_eq_right hall] at hi; exact absurd rfl hi

private lemma chainConnector_entry_of_ne (m : ℕ) {p q : Fin m} (hpq : p ≠ q) (r c : ChainIdx m) :
    chainConnector m p q r c =
      if (∀ j : Fin m, j ≠ p → j ≠ q → r j = c j) ∧
          (r p).1 = (c p).1 ∧ (r p).2.1 = (c p).2.1 ∧
          (r q).2.1 = (c q).2.1 ∧ (r q).2.2 = (c q).2.2 then
        spinHalfX (r p).2.2 (c p).2.2 * spinHalfX (r q).1 (c q).1 +
        spinHalfY (r p).2.2 (c p).2.2 * spinHalfY (r q).1 (c q).1 +
        spinHalfZ (r p).2.2 (c p).2.2 * spinHalfZ (r q).1 (c q).1
      else 0 := by
  have hprod : ∀ α : Fin 3,
      (cellOpAt m p (rightTipOp α) * cellOpAt m q (leftTipOp α)) r c =
        if ∀ j : Fin m, j ≠ p → j ≠ q → r j = c j then
          rightTipOp α (r p) (c p) * leftTipOp α (r q) (c q)
        else 0 := by
    intro α
    simp only [Matrix.mul_apply, cellOpAt, Matrix.of_apply]
    let k0 : ChainIdx m := Function.update r p (c p)
    by_cases hall : ∀ j : Fin m, j ≠ p → j ≠ q → r j = c j
    · rw [ite_eq_left hall, Finset.sum_eq_single k0]
      · have h1 : ∀ j, j ≠ p → r j = k0 j := fun j hj => by simp [k0, hj]
        have h2 : ∀ j, j ≠ q → k0 j = c j := fun j hj => by
          by_cases hjp : j = p
          · subst hjp; simp [k0]
          · simp [k0, hjp, hall j hjp hj]
        rw [ite_eq_left h1, ite_eq_left h2]
        simp [k0, hpq.symm]
      · intro k _ hkne
        by_cases h1 : ∀ j, j ≠ p → r j = k j
        · have h2 : ¬ ∀ j, j ≠ q → k j = c j := by
            intro h2; apply hkne; funext j
            by_cases hjp : j = p
            · subst hjp; simp [k0]; exact h2 j hpq
            · simp [k0, hjp, h1 j hjp]
          rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hall]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : ∀ j, j ≠ p → r j = k j
      · have h2 : ¬ ∀ j, j ≠ q → k j = c j :=
          fun h2 => hall fun j hjp hjq => (h1 j hjp).trans (h2 j hjq)
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  unfold chainConnector
  rw [Matrix.sum_apply, Fin.sum_univ_three, hprod 0, hprod 1, hprod 2]
  by_cases hall : ∀ j : Fin m, j ≠ p → j ≠ q → r j = c j
  · rw [ite_eq_left hall, ite_eq_left hall, ite_eq_left hall]
    by_cases hfix : (r p).1 = (c p).1 ∧ (r p).2.1 = (c p).2.1 ∧
        (r q).2.1 = (c q).2.1 ∧ (r q).2.2 = (c q).2.2
    · rw [ite_eq_left ⟨hall, hfix⟩]
      rcases hfix with ⟨h1, h2, h3, h4⟩
      have h34 : (r q).2 = (c q).2 := Prod.ext h3 h4
      simp [rightTipOp, leftTipOp, spinHalfComp, Matrix.one_apply, h1, h2, h34]
    · rw [ite_eq_right (fun h => hfix h.2)]
      simp only [rightTipOp, leftTipOp, spinHalfComp, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases h1 : (r p).1 = (c p).1 <;> by_cases h2 : (r p).2.1 = (c p).2.1 <;>
        by_cases h3 : (r q).2.1 = (c q).2.1 <;> by_cases h4 : (r q).2.2 = (c q).2.2
      · exact absurd ⟨h1, h2, h3, h4⟩ hfix
      all_goals simp [h1, h2, h3, h4]
  · rw [ite_eq_right hall, ite_eq_right hall, ite_eq_right hall,
      ite_eq_right (fun h => hall h.1)]; simp

lemma openChainHam_weight_preserve (m : ℕ) (r c : ChainIdx m) (h : openChainHam m r c ≠ 0) :
    chainWeight r = chainWeight c := by
  unfold openChainHam at h
  rw [Matrix.add_apply] at h
  by_cases h1 : (∑ i : Fin m, cellOpAt m i cellHam) r c ≠ 0
  · rw [Matrix.sum_apply] at h1
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    simp only [cellOpAt, Matrix.of_apply] at hi
    by_cases hall : ∀ j : Fin m, j ≠ i → r j = c j
    · rw [ite_eq_left hall] at hi
      have hw := cellHam_weight_preserve (r i) (c i) hi
      unfold chainWeight
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hw]
      congr 1; exact Finset.sum_congr rfl fun j hj => by rw [hall j (Finset.mem_erase.mp hj).1]
    · rw [ite_eq_right hall] at hi; exact absurd rfl hi
  · push Not at h1
    rw [h1, zero_add, Matrix.sum_apply] at h
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    set p : Fin m := ⟨j.val, by omega⟩
    set q : Fin m := ⟨j.val + 1, by omega⟩
    have hpq : p ≠ q := by intro heq; have := congrArg Fin.val heq; simp [p, q] at this
    rw [chainConnector_entry_of_ne m hpq] at hj
    by_cases hcond : (∀ k : Fin m, k ≠ p → k ≠ q → r k = c k) ∧
        (r p).1 = (c p).1 ∧ (r p).2.1 = (c p).2.1 ∧
        (r q).2.1 = (c q).2.1 ∧ (r q).2.2 = (c q).2.2
    · rw [ite_eq_left hcond] at hj
      have hw := sum_two_spinHalf_weight_preserve _ _ _ _ hj
      rcases hcond with ⟨hall, h1, h2, h3, h4⟩
      unfold chainWeight
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
      rw [← Finset.add_sum_erase _ _ hq_mem, ← Finset.add_sum_erase _ _ hq_mem]
      have hrest : ∑ k ∈ (Finset.univ.erase p).erase q, cellWeight (r k) =
          ∑ k ∈ (Finset.univ.erase p).erase q, cellWeight (c k) :=
        Finset.sum_congr rfl fun k hk => by
          rw [hall k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1]
      have hsum_pq : cellWeight (r p) + cellWeight (r q) = cellWeight (c p) + cellWeight (c q) := by
        unfold cellWeight; rw [h1, h2, h3, h4]; omega
      omega
    · rw [ite_eq_right hcond] at hj; exact absurd rfl hj

/-- Product of single-cell singlets `|ω⟩^{⊗ m}` on `ChainIdx m`. -/
def chainSinglet (m : ℕ) (c : ChainIdx m) : ℂ := ∏ i : Fin m, cellSinglet (c i)

private lemma cellOpAt_mulVec_prod (m : ℕ) (i : Fin m) (A : Matrix CellIdx CellIdx ℂ)
    (v : CellIdx → ℂ) (hv : A *ᵥ v = 0) :
    cellOpAt m i A *ᵥ (fun c : ChainIdx m => ∏ j : Fin m, v (c j)) = 0 := by
  ext r
  simp only [mulVec, dotProduct, cellOpAt, Matrix.of_apply, Pi.zero_apply]
  let emb : CellIdx → ChainIdx m := fun x => Function.update r i x
  have hinj : Function.Injective emb := fun x y hxy => by
    have := congr_fun hxy i; simpa [emb] using this
  have hsub : ∑ c : ChainIdx m,
      (if ∀ j : Fin m, j ≠ i → r j = c j then A (r i) (c i) else 0) * ∏ j : Fin m, v (c j) =
      ∑ c ∈ Finset.univ.image emb,
        (if ∀ j : Fin m, j ≠ i → r j = c j then A (r i) (c i) else 0) * ∏ j : Fin m, v (c j) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
    by_cases hall : ∀ j : Fin m, j ≠ i → r j = c j
    · exfalso; apply hc
      refine Finset.mem_image.mpr ⟨c i, Finset.mem_univ _, ?_⟩
      funext j; by_cases hj : j = i
      · subst hj; simp [emb]
      · simp [emb, hj, hall j hj]
    · rw [ite_eq_right hall, zero_mul]
  rw [hsub, Finset.sum_image (by intro a _ b _ h; exact hinj h)]
  have hterm : ∀ x : CellIdx,
      (if ∀ j : Fin m, j ≠ i → r j = emb x j then A (r i) (emb x i) else 0) *
        ∏ j : Fin m, v (emb x j) =
      (∏ j ∈ Finset.univ.erase i, v (r j)) * (A (r i) x * v x) := by
    intro x
    have hall : ∀ j : Fin m, j ≠ i → r j = emb x j := fun j hj => by simp [emb, hj]
    rw [ite_eq_left hall]
    simp only [emb, Function.update_self]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, v (Function.update r i x j) =
        ∏ j ∈ Finset.univ.erase i, v (r j) :=
      Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
    rw [Function.update_self, hrest]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hzero : ∑ x : CellIdx, A (r i) x * v x = 0 := congr_fun hv (r i)
  rw [hzero, mul_zero]

lemma chainSp_mulVec_chainSinglet (m : ℕ) : chainSp m *ᵥ chainSinglet m = 0 := by
  unfold chainSp chainSinglet
  rw [Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun i _ => cellOpAt_mulVec_prod m i cellSp cellSinglet cellSp_mulVec_cellSinglet

lemma chainSm_mulVec_chainSinglet (m : ℕ) : chainSm m *ᵥ chainSinglet m = 0 := by
  unfold chainSm chainSinglet
  rw [Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun i _ => cellOpAt_mulVec_prod m i cellSm cellSinglet cellSm_mulVec_cellSinglet

/-! ### Marshall Signed Basis, Stoquasticity, Irreducibility & Perron–Frobenius -/

/-- Bipartition exponent `∑_{i even} d_i + ∑_{i odd} (a_i + b_i)`. -/
def marshallExp {m : ℕ} (c : ChainIdx m) : ℕ :=
  ∑ i : Fin m, if i.val % 2 = 0 then (c i).2.1.val else (c i).1.val + (c i).2.2.val

/-- Bipartite Marshall sign `(-1)^{marshallExp c} ∈ {±1}`. -/
def marshallSign {m : ℕ} (c : ChainIdx m) : ℝ := (-1 : ℝ) ^ marshallExp c

lemma marshallSign_mul_self {m : ℕ} (c : ChainIdx m) : marshallSign c * marshallSign c = 1 := by
  unfold marshallSign; rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num

/-- Magnetization-zero (`S^z = 0`, i.e., `chainWeight c = 2m`) sector of an `m`-cell open chain. -/
abbrev ZeroSector (m : ℕ) := { c : ChainIdx m // chainWeight c = 2 * m }

instance (m : ℕ) : Nonempty (ZeroSector m) :=
  ⟨⟨fun _ => ((0 : Fin 2), (2 : Fin 3), (0 : Fin 2)), by
    unfold chainWeight cellWeight; simp; ring⟩⟩

/-- Marshall-transformed Hamiltonian `H_M = U_M B_m U_M` (complex entries). -/
def marshallHamC (m : ℕ) : Matrix (ChainIdx m) (ChainIdx m) ℂ :=
  Matrix.of fun r c => ((marshallSign r * marshallSign c : ℝ) : ℂ) * openChainHam m r c

/-- Real restriction of `H_M` to the `S^z = 0` sector `ZeroSector m`. -/
def marshallZeroMat (m : ℕ) : Matrix (ZeroSector m) (ZeroSector m) ℝ :=
  Matrix.of fun r c => (marshallHamC m r.1 c.1).re

private lemma cellHam_im_eq_zero (x y : CellIdx) : (cellHam x y).im = 0 := by
  rcases x with ⟨a, d, b⟩; rcases y with ⟨a', d', b'⟩
  fin_cases a <;> fin_cases d <;> fin_cases b <;>
    fin_cases a' <;> fin_cases d' <;> fin_cases b' <;>
    simp [cellHam, spinHalfX, spinHalfY, spinHalfZ, spin1X, spin1Y, spin1Z]

private lemma two_spinHalf_im_eq_zero (a b a' b' : Fin 2) :
    (spinHalfX a a' * spinHalfX b b' + spinHalfY a a' * spinHalfY b b' +
      spinHalfZ a a' * spinHalfZ b b').im = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [spinHalfX, spinHalfY, spinHalfZ]

lemma openChainHam_im_eq_zero (m : ℕ) (r c : ChainIdx m) : (openChainHam m r c).im = 0 := by
  unfold openChainHam
  rw [Matrix.add_apply, Complex.add_im, Matrix.sum_apply, Matrix.sum_apply,
    Complex.im_sum, Complex.im_sum]
  have h1 : ∑ i : Fin m, (cellOpAt m i cellHam r c).im = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [cellOpAt, Matrix.of_apply]
    split_ifs
    · exact cellHam_im_eq_zero _ _
    · rfl
  have h2 : ∑ j : Fin (m - 1),
      (chainConnector m ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ r c).im = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hpq : (⟨j.val, by omega⟩ : Fin m) ≠ ⟨j.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [chainConnector_entry_of_ne m hpq]
    split_ifs
    · exact two_spinHalf_im_eq_zero _ _ _ _
    · rfl
  rw [h1, h2, add_zero]

lemma marshallHamC_im_eq_zero (m : ℕ) (r c : ChainIdx m) : (marshallHamC m r c).im = 0 := by
  simp only [marshallHamC, Matrix.of_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    openChainHam_im_eq_zero, mul_zero, zero_mul, add_zero]

lemma marshallZeroMat_isHermitian (m : ℕ) : (marshallZeroMat m).IsHermitian := by
  ext r c
  simp only [conjTranspose_apply, star_trivial, marshallZeroMat, Matrix.of_apply,
    marshallHamC, Complex.re_ofReal_mul]
  have hh := congr_fun (congr_fun (openChainHam_isHermitian m).eq c.1) r.1
  simp only [conjTranspose_apply] at hh
  have hre : (openChainHam m c.1 r.1).re = (openChainHam m r.1 c.1).re := by
    have := congrArg Complex.re hh
    simpa [RCLike.star_def, Complex.conj_re] using this.symm
  rw [hre, mul_comm (marshallSign c.1)]

private lemma cellHam_offdiag_props (x y : CellIdx) (hne : x ≠ y) :
    0 ≤ (cellHam x y).re ∧
    ((cellHam x y).re ≠ 0 →
      (x.2.1.val + y.2.1.val) % 2 = 1 ∧ (x.1.val + x.2.2.val + y.1.val + y.2.2.val) % 2 = 1) := by
  rcases x with ⟨a, d, b⟩; rcases y with ⟨a', d', b'⟩
  fin_cases a <;> fin_cases d <;> fin_cases b <;>
    fin_cases a' <;> fin_cases d' <;> fin_cases b' <;>
    (try exact absurd rfl hne) <;>
    simp [cellHam, spinHalfX, spinHalfY, spinHalfZ, spin1X, spin1Y, spin1Z]
  all_goals positivity

private lemma two_spinHalf_offdiag_props (a b a' b' : Fin 2) (hne : (a, b) ≠ (a', b')) :
    0 ≤ (spinHalfX a a' * spinHalfX b b' + spinHalfY a a' * spinHalfY b b' +
      spinHalfZ a a' * spinHalfZ b b').re ∧
    ((spinHalfX a a' * spinHalfX b b' + spinHalfY a a' * spinHalfY b b' +
      spinHalfZ a a' * spinHalfZ b b').re ≠ 0 →
      (a.val + a'.val) % 2 = 1 ∧ (b.val + b'.val) % 2 = 1) := by
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    (try exact absurd rfl hne) <;>
    simp [spinHalfX, spinHalfY, spinHalfZ]

private lemma neg_one_pow_mul_eq_neg_one {a b : ℕ} (h : (a + b) % 2 = 1) :
    (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = -1 := by
  rw [← pow_add]
  have hodd : Odd (a + b) := Nat.odd_iff.mpr h
  exact hodd.neg_one_pow

private lemma marshallSign_mul_cell_flip {m : ℕ} {i : Fin m} {r c : ChainIdx m}
    (hall : ∀ j : Fin m, j ≠ i → r j = c j)
    (hd : ((r i).2.1.val + (c i).2.1.val) % 2 = 1)
    (hab : ((r i).1.val + (r i).2.2.val + (c i).1.val + (c i).2.2.val) % 2 = 1) :
    marshallSign r * marshallSign c = -1 := by
  unfold marshallSign
  refine neg_one_pow_mul_eq_neg_one ?_
  unfold marshallExp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i,
      (if j.val % 2 = 0 then (r j).2.1.val else (r j).1.val + (r j).2.2.val) =
      ∑ j ∈ Finset.univ.erase i,
      (if j.val % 2 = 0 then (c j).2.1.val else (c j).1.val + (c j).2.2.val) :=
    Finset.sum_congr rfl fun j hj => by rw [hall j (Finset.mem_erase.mp hj).1]
  rw [hrest]
  split_ifs <;> omega

private lemma marshallSign_mul_conn_flip {m : ℕ} {j : Fin (m - 1)} {r c : ChainIdx m}
    (hall : ∀ k : Fin m, k ≠ ⟨j.val, by omega⟩ → k ≠ ⟨j.val + 1, by omega⟩ → r k = c k)
    (hp1 : (r ⟨j.val, by omega⟩).1 = (c ⟨j.val, by omega⟩).1)
    (hp2 : (r ⟨j.val, by omega⟩).2.1 = (c ⟨j.val, by omega⟩).2.1)
    (hq2 : (r ⟨j.val + 1, by omega⟩).2.1 = (c ⟨j.val + 1, by omega⟩).2.1)
    (hq3 : (r ⟨j.val + 1, by omega⟩).2.2 = (c ⟨j.val + 1, by omega⟩).2.2)
    (hb : ((r ⟨j.val, by omega⟩).2.2.val + (c ⟨j.val, by omega⟩).2.2.val) % 2 = 1)
    (ha : ((r ⟨j.val + 1, by omega⟩).1.val + (c ⟨j.val + 1, by omega⟩).1.val) % 2 = 1) :
    marshallSign r * marshallSign c = -1 := by
  set p : Fin m := ⟨j.val, by omega⟩
  set q : Fin m := ⟨j.val + 1, by omega⟩
  have hpq : p ≠ q := by intro h; have := congrArg Fin.val h; simp [p, q] at this
  unfold marshallSign
  refine neg_one_pow_mul_eq_neg_one ?_
  unfold marshallExp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
  rw [← Finset.add_sum_erase _ _ hq_mem, ← Finset.add_sum_erase _ _ hq_mem]
  have hrest : ∑ k ∈ (Finset.univ.erase p).erase q,
      (if k.val % 2 = 0 then (r k).2.1.val else (r k).1.val + (r k).2.2.val) =
      ∑ k ∈ (Finset.univ.erase p).erase q,
      (if k.val % 2 = 0 then (c k).2.1.val else (c k).1.val + (c k).2.2.val) :=
    Finset.sum_congr rfl fun k hk => by
      rw [hall k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1]
  rw [hrest]
  by_cases hpar : j.val % 2 = 0
  · have hp0 : p.val % 2 = 0 := hpar
    have hq1 : q.val % 2 ≠ 0 := by dsimp [q]; omega
    simp only [hp0, hq1, ↓reduceIte, hp2, hq3]
    omega
  · have hp1' : p.val % 2 ≠ 0 := hpar
    have hq0 : q.val % 2 = 0 := by dsimp [q]; omega
    simp only [hp1', hq0, ↓reduceIte, hp1, hq2]
    omega

private lemma marshall_cellTerm_nonpos (m : ℕ) (i : Fin m) {r c : ChainIdx m} (hne : r ≠ c) :
    (marshallSign r * marshallSign c) * (cellOpAt m i cellHam r c).re ≤ 0 := by
  simp only [cellOpAt, Matrix.of_apply]
  by_cases hall : ∀ j : Fin m, j ≠ i → r j = c j
  · rw [ite_eq_left hall]
    have hri : r i ≠ c i := fun h => hne (funext fun j => if hj : j = i then hj ▸ h else hall j hj)
    obtain ⟨hnn, hpar⟩ := cellHam_offdiag_props (r i) (c i) hri
    by_cases h0 : (cellHam (r i) (c i)).re = 0
    · rw [h0, mul_zero]
    · obtain ⟨hd, hab⟩ := hpar h0
      rw [marshallSign_mul_cell_flip hall hd hab]; linarith
  · rw [ite_eq_right hall, Complex.zero_re, mul_zero]

private lemma marshall_connTerm_nonpos (m : ℕ) (j : Fin (m - 1)) {r c : ChainIdx m} (hne : r ≠ c) :
    (marshallSign r * marshallSign c) *
      (chainConnector m ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ r c).re ≤ 0 := by
  set p : Fin m := ⟨j.val, by omega⟩
  set q : Fin m := ⟨j.val + 1, by omega⟩
  have hpq : p ≠ q := by intro h; have := congrArg Fin.val h; simp [p, q] at this
  rw [chainConnector_entry_of_ne m hpq]
  by_cases hcond : (∀ k : Fin m, k ≠ p → k ≠ q → r k = c k) ∧
      (r p).1 = (c p).1 ∧ (r p).2.1 = (c p).2.1 ∧
      (r q).2.1 = (c q).2.1 ∧ (r q).2.2 = (c q).2.2
  · rw [ite_eq_left hcond]
    rcases hcond with ⟨hall, hp1, hp2, hq2, hq3⟩
    have hpair_ne : ((r p).2.2, (r q).1) ≠ ((c p).2.2, (c q).1) := by
      intro heq; apply hne; funext k
      by_cases hkp : k = p
      · subst hkp; exact Prod.ext hp1 (Prod.ext hp2 (Prod.mk.inj heq).1)
      · by_cases hkq : k = q
        · subst hkq; exact Prod.ext (Prod.mk.inj heq).2 (Prod.ext hq2 hq3)
        · exact hall k hkp hkq
    obtain ⟨hnn, hpar⟩ := two_spinHalf_offdiag_props _ _ _ _ hpair_ne
    by_cases h0 : (spinHalfX (r p).2.2 (c p).2.2 * spinHalfX (r q).1 (c q).1 +
        spinHalfY (r p).2.2 (c p).2.2 * spinHalfY (r q).1 (c q).1 +
        spinHalfZ (r p).2.2 (c p).2.2 * spinHalfZ (r q).1 (c q).1).re = 0
    · rw [h0, mul_zero]
    · obtain ⟨hb, ha⟩ := hpar h0
      rw [marshallSign_mul_conn_flip hall hp1 hp2 hq2 hq3 hb ha]; linarith
  · rw [ite_eq_right hcond, Complex.zero_re, mul_zero]

lemma marshallHamC_offdiag_nonpos (m : ℕ) {r c : ChainIdx m} (hne : r ≠ c) :
    (marshallHamC m r c).re ≤ 0 := by
  simp only [marshallHamC, Matrix.of_apply, Complex.re_ofReal_mul]
  unfold openChainHam
  rw [Matrix.add_apply, Complex.add_re, mul_add, Matrix.sum_apply, Matrix.sum_apply,
    Complex.re_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
  exact add_nonpos
    (Finset.sum_nonpos fun i _ => marshall_cellTerm_nonpos m i hne)
    (Finset.sum_nonpos fun j _ => marshall_connTerm_nonpos m j hne)

lemma marshallZeroMat_stoquastic (m : ℕ) (r c : ZeroSector m) (hne : r ≠ c) :
    marshallZeroMat m r c ≤ 0 :=
  marshallHamC_offdiag_nonpos m (fun h => hne (Subtype.ext h))

/-! ### Path Representation & Irreducibility of `marshallZeroMat m` -/

/-- Value at site `p ∈ Fin (3 * m)` along the `3m`-site path `(a_0, D_0, b_0, a_1, ...)`. -/
def siteVal {m : ℕ} (c : ChainIdx m) (p : Fin (3 * m)) : ℕ :=
  let i : Fin m := ⟨p.val / 3, by omega⟩
  match p.val % 3 with
  | 0 => (c i).1.val
  | 1 => (c i).2.1.val
  | _ => (c i).2.2.val

/-- Maximum capacity (`1` for qubit tips, `2` for spin-1 middle sites) at site `p`. -/
def siteCap {m : ℕ} (p : Fin (3 * m)) : ℕ :=
  if p.val % 3 = 1 then 2 else 1

private lemma siteVal_le_cap {m : ℕ} (c : ChainIdx m) (p : Fin (3 * m)) :
    siteVal c p ≤ siteCap p := by
  unfold siteVal siteCap
  have h1 := (c ⟨p.val / 3, by omega⟩).1.isLt
  have h2 := (c ⟨p.val / 3, by omega⟩).2.1.isLt
  have h3 := (c ⟨p.val / 3, by omega⟩).2.2.isLt
  have hmod : p.val % 3 = 0 ∨ p.val % 3 = 1 ∨ p.val % 3 = 2 := by omega
  rcases hmod with h | h | h <;> simp [h] <;> omega

private lemma siteVal_injective {m : ℕ} {c₁ c₂ : ChainIdx m}
    (h : ∀ p : Fin (3 * m), siteVal c₁ p = siteVal c₂ p) : c₁ = c₂ := by
  funext i
  have h0 := h ⟨3 * i.val, by omega⟩
  have h1 := h ⟨3 * i.val + 1, by omega⟩
  have h2 := h ⟨3 * i.val + 2, by omega⟩
  simp only [siteVal] at h0 h1 h2
  have hd0 : (3 * i.val) / 3 = i.val := by omega
  have hd1 : (3 * i.val + 1) / 3 = i.val := by omega
  have hd2 : (3 * i.val + 2) / 3 = i.val := by omega
  have hm0 : (3 * i.val) % 3 = 0 := by omega
  have hm1 : (3 * i.val + 1) % 3 = 1 := by omega
  have hm2 : (3 * i.val + 2) % 3 = 2 := by omega
  simp only [hd0, hd1, hd2, hm0, hm1, hm2] at h0 h1 h2
  exact Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Fin.ext h2))

private lemma sum_siteVal_eq_chainWeight {m : ℕ} (c : ChainIdx m) :
    ∑ p : Fin (3 * m), siteVal c p = chainWeight c := by
  let e : Fin m × Fin 3 ≃ Fin (3 * m) :=
    { toFun := fun q => ⟨3 * q.1.val + q.2.val, by omega⟩
      invFun := fun p => (⟨p.val / 3, by omega⟩, ⟨p.val % 3, by omega⟩)
      left_inv := fun ⟨i, r⟩ => by
        ext
        · simp; omega
        · simp
      right_inv := fun p => by ext; simp; omega }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  unfold chainWeight cellWeight
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three]
  simp only [e, Equiv.coe_fn_mk, siteVal]
  have hd0 : (3 * i.val + 0) / 3 = i.val := by omega
  have hd1 : (3 * i.val + 1) / 3 = i.val := by omega
  have hd2 : (3 * i.val + 2) / 3 = i.val := by omega
  have hm0 : (3 * i.val + 0) % 3 = 0 := by omega
  have hm1 : (3 * i.val + 1) % 3 = 1 := by omega
  have hm2 : (3 * i.val + 2) % 3 = 2 := by omega
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hd0, hd1, hd2, hm0, hm1, hm2]

/-- Left-packing potential `Φ(c) = ∑_p p · siteVal c p`. -/
def pathPotential {m : ℕ} (c : ChainIdx m) : ℕ :=
  ∑ p : Fin (3 * m), p.val * siteVal c p

private lemma cellHam_adj_pos_aD (d : Fin 3) (hd : 0 < d.val) (b : Fin 2) :
    0 < (cellHam (0, d, b) (1, ⟨d.val - 1, by omega⟩, b)).re := by
  have hd_cases : d = 1 ∨ d = 2 := by
    have := d.isLt
    rcases (show d.val = 1 ∨ d.val = 2 by omega) with h | h
    · left; exact Fin.ext h
    · right; exact Fin.ext h
  rcases hd_cases with rfl | rfl <;> fin_cases b <;>
    simp [cellHam, spinHalfX, spinHalfY, spinHalfZ, spin1X, spin1Y, spin1Z]

private lemma cellHam_adj_pos_Db (a : Fin 2) (d : Fin 3) (hd : d.val < 2) :
    0 < (cellHam (a, d, 1) (a, ⟨d.val + 1, by omega⟩, 0)).re := by
  have hd_cases : d = 0 ∨ d = 1 := by
    rcases (show d.val = 0 ∨ d.val = 1 by omega) with h | h
    · left; exact Fin.ext h
    · right; exact Fin.ext h
  rcases hd_cases with rfl | rfl <;> fin_cases a <;>
    simp [cellHam, spinHalfX, spinHalfY, spinHalfZ, spin1X, spin1Y, spin1Z]

private lemma two_spinHalf_adj_pos :
    0 < (spinHalfX 0 1 * spinHalfX 1 0 + spinHalfY 0 1 * spinHalfY 1 0 +
      spinHalfZ 0 1 * spinHalfZ 1 0).re := by
  simp [spinHalfX, spinHalfY, spinHalfZ]

/-- Moving 1 unit of weight left from adjacent site `p + 1` to `p` gives a strictly negative
    off-diagonal entry of `marshallZeroMat m` and decreases `pathPotential` by 1. -/
private lemma exists_left_step {m : ℕ} (r : ZeroSector m) (p : ℕ) (hp : p + 1 < 3 * m)
    (hlt : siteVal r.1 ⟨p, by omega⟩ < siteCap (m := m) ⟨p, by omega⟩)
    (hgt : 0 < siteVal r.1 ⟨p + 1, hp⟩) :
    ∃ c : ZeroSector m, r ≠ c ∧ marshallZeroMat m r c < 0 ∧
      pathPotential c.1 < pathPotential r.1 := by
  have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  let i : Fin m := ⟨p / 3, by omega⟩
  have hi_eq : (⟨p / 3, by omega⟩ : Fin m) = i := rfl
  -- Helper: strictly negative sum when one summand is strictly negative and all are `≤ 0`
  have hneg_from_cell : ∀ (c : ChainIdx m) (hne : r.1 ≠ c),
      (marshallSign r.1 * marshallSign c) * (cellOpAt m i cellHam r.1 c).re < 0 →
      (marshallHamC m r.1 c).re < 0 := by
    intro c hne hlt_term
    simp only [marshallHamC, Matrix.of_apply, Complex.re_ofReal_mul]
    unfold openChainHam
    rw [Matrix.add_apply, Complex.add_re, mul_add, Matrix.sum_apply, Matrix.sum_apply,
      Complex.re_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
    have hcell_lt : ∑ k : Fin m, (marshallSign r.1 * marshallSign c) * (cellOpAt m k cellHam r.1 c).re < 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest := Finset.sum_nonpos (s := Finset.univ.erase i)
        fun k _ => marshall_cellTerm_nonpos m k hne
      linarith
    have hconn_le := Finset.sum_nonpos (s := Finset.univ)
      fun j _ => marshall_connTerm_nonpos m j hne
    linarith
  have hpot_drop : ∀ (c : ChainIdx m),
      (∀ q : Fin (3 * m), q.val ≠ p → q.val ≠ p + 1 → siteVal c q = siteVal r.1 q) →
      siteVal c ⟨p, by omega⟩ = siteVal r.1 ⟨p, by omega⟩ + 1 →
      siteVal c ⟨p + 1, hp⟩ + 1 = siteVal r.1 ⟨p + 1, hp⟩ →
      chainWeight c = chainWeight r.1 ∧ pathPotential c < pathPotential r.1 := by
    intro c hsame hp0 hp1
    let fp : Fin (3 * m) := ⟨p, by omega⟩
    let fq : Fin (3 * m) := ⟨p + 1, hp⟩
    have hfpq : fp ≠ fq := by intro h; have := congrArg Fin.val h; simp [fp, fq] at this
    have hq_mem : fq ∈ Finset.univ.erase fp := Finset.mem_erase.mpr ⟨hfpq.symm, Finset.mem_univ fq⟩
    have hp0' : siteVal c fp = siteVal r.1 fp + 1 := hp0
    have hp1' : siteVal c fq + 1 = siteVal r.1 fq := hp1
    constructor
    · rw [← sum_siteVal_eq_chainWeight, ← sum_siteVal_eq_chainWeight,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ fp), ← Finset.add_sum_erase _ _ (Finset.mem_univ fp),
        ← Finset.add_sum_erase _ _ hq_mem, ← Finset.add_sum_erase _ _ hq_mem]
      have hrest : ∑ q ∈ (Finset.univ.erase fp).erase fq, siteVal c q =
          ∑ q ∈ (Finset.univ.erase fp).erase fq, siteVal r.1 q :=
        Finset.sum_congr rfl fun q hq => hsame q
          (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1 (Fin.ext h))
          (fun h => (Finset.mem_erase.mp hq).1 (Fin.ext h))
      omega
    · unfold pathPotential
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fp), ← Finset.add_sum_erase _ _ (Finset.mem_univ fp),
        ← Finset.add_sum_erase _ _ hq_mem, ← Finset.add_sum_erase _ _ hq_mem]
      have hrest : ∑ q ∈ (Finset.univ.erase fp).erase fq, q.val * siteVal c q =
          ∑ q ∈ (Finset.univ.erase fp).erase fq, q.val * siteVal r.1 q :=
        Finset.sum_congr rfl fun q hq => by
          rw [hsame q
            (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1 (Fin.ext h))
            (fun h => (Finset.mem_erase.mp hq).1 (Fin.ext h))]
      have hfpv : fp.val = p := rfl
      have hfqv : fq.val = p + 1 := rfl
      rw [hfpv, hfqv]
      have hstep : p * siteVal c fp + (p + 1) * siteVal c fq <
          p * siteVal r.1 fp + (p + 1) * siteVal r.1 fq := by
        rw [hp0', ← hp1']; nlinarith
      omega
  rcases hmod with h0 | h1 | h2
  · -- Case `p % 3 = 0`: `a_i` (0 -> 1) and `D_i` (d -> d - 1)
    have ha0 : (r.1 i).1 = 0 := by
      simp only [siteVal, siteCap, h0, hi_eq] at hlt
      norm_num at hlt
      exact Fin.ext (by omega)
    have hd_pos : 0 < (r.1 i).2.1.val := by
      have hp1m : (p + 1) % 3 = 1 := by omega
      have hp1d : (⟨(p + 1) / 3, by omega⟩ : Fin m) = i := Fin.ext (by dsimp [i]; omega)
      simp only [siteVal, hp1m, hp1d] at hgt
      exact hgt
    let ci : CellIdx := (1, ⟨(r.1 i).2.1.val - 1, by omega⟩, (r.1 i).2.2)
    let c : ChainIdx m := Function.update r.1 i ci
    have hci_eq : c i = ci := Function.update_self i ci r.1
    have hall : ∀ k : Fin m, k ≠ i → r.1 k = c k := fun k hk => by simp [c, hk]
    have hne : r.1 ≠ c := by
      intro h; have hi := congr_fun h i; rw [hci_eq] at hi
      have hfst : (r.1 i).1 = 1 := congrArg Prod.fst hi
      rw [ha0] at hfst; simp at hfst
    have hcell_pos : 0 < (cellHam (r.1 i) (c i)).re := by
      have hri : r.1 i = (0, (r.1 i).2.1, (r.1 i).2.2) := Prod.ext ha0 rfl
      rw [hri, hci_eq]; exact cellHam_adj_pos_aD _ hd_pos _
    have hsign : marshallSign r.1 * marshallSign c = -1 := by
      refine marshallSign_mul_cell_flip hall ?_ ?_
      · rw [hci_eq]; dsimp [ci]; omega
      · rw [hci_eq, ha0]; dsimp [ci]; omega
    have hlt_mat : (marshallHamC m r.1 c).re < 0 := by
      refine hneg_from_cell c hne ?_
      simp only [cellOpAt, Matrix.of_apply, ite_eq_left hall, hsign]; linarith
    have ⟨hw, hpot⟩ := hpot_drop c
      (fun q hqp hqp1 => by
        unfold siteVal
        by_cases hqi : (⟨q.val / 3, by omega⟩ : Fin m) = i
        · have hqm2 : q.val % 3 = 2 := by
            have := congrArg Fin.val hqi; simp [i] at this; omega
          simp [hqi, hqm2, hci_eq, ci]
        · simp [c, hqi])
      (by simp only [siteVal, h0, hi_eq, hci_eq, ci, ha0]; rfl)
      (by
        have hp1m : (p + 1) % 3 = 1 := by omega
        have hp1d : (⟨(p + 1) / 3, by omega⟩ : Fin m) = i := Fin.ext (by simp [i]; omega)
        simp only [siteVal, hp1m, hp1d, hci_eq, ci]; omega)
    exact ⟨⟨c, hw.trans r.2⟩, fun h => hne (congrArg Subtype.val h), hlt_mat, hpot⟩
  · -- Case `p % 3 = 1`: `D_i` (d -> d + 1) and `b_i` (1 -> 0)
    have hd_lt : (r.1 i).2.1.val < 2 := by
      simp only [siteVal, siteCap, h1, hi_eq] at hlt
      norm_num at hlt; omega
    have hb1 : (r.1 i).2.2 = 1 := by
      have hp1m : (p + 1) % 3 = 2 := by omega
      have hp1d : (⟨(p + 1) / 3, by omega⟩ : Fin m) = i := Fin.ext (by dsimp [i]; omega)
      simp only [siteVal, hp1m, hp1d] at hgt
      have := (r.1 i).2.2.isLt; exact Fin.ext (by omega)
    let ci : CellIdx := ((r.1 i).1, ⟨(r.1 i).2.1.val + 1, by omega⟩, 0)
    let c : ChainIdx m := Function.update r.1 i ci
    have hci_eq : c i = ci := Function.update_self i ci r.1
    have hall : ∀ k : Fin m, k ≠ i → r.1 k = c k := fun k hk => by simp [c, hk]
    have hne : r.1 ≠ c := by
      intro h; have hi := congr_fun h i; rw [hci_eq] at hi
      have hlst : (r.1 i).2.2 = 0 := congrArg (fun x : CellIdx => x.2.2) hi
      rw [hb1] at hlst; simp at hlst
    have hcell_pos : 0 < (cellHam (r.1 i) (c i)).re := by
      have hri : r.1 i = ((r.1 i).1, (r.1 i).2.1, 1) := Prod.ext rfl (Prod.ext rfl hb1)
      rw [hri, hci_eq]; exact cellHam_adj_pos_Db _ _ hd_lt
    have hsign : marshallSign r.1 * marshallSign c = -1 := by
      refine marshallSign_mul_cell_flip hall ?_ ?_
      · rw [hci_eq]; dsimp [ci]; omega
      · rw [hci_eq, hb1]; dsimp [ci]; omega
    have hlt_mat : (marshallHamC m r.1 c).re < 0 := by
      refine hneg_from_cell c hne ?_
      simp only [cellOpAt, Matrix.of_apply, ite_eq_left hall, hsign]; linarith
    have ⟨hw, hpot⟩ := hpot_drop c
      (fun q hqp hqp1 => by
        unfold siteVal
        by_cases hqi : (⟨q.val / 3, by omega⟩ : Fin m) = i
        · have hqm0 : q.val % 3 = 0 := by
            have := congrArg Fin.val hqi; simp [i] at this; omega
          simp [hqi, hqm0, hci_eq, ci]
        · simp [c, hqi])
      (by simp only [siteVal, h1, hi_eq, hci_eq, ci])
      (by
        have hp1m : (p + 1) % 3 = 2 := by omega
        have hp1d : (⟨(p + 1) / 3, by omega⟩ : Fin m) = i := Fin.ext (by simp [i]; omega)
        simp only [siteVal, hp1m, hp1d, hci_eq, ci, hb1]; rfl)
    exact ⟨⟨c, hw.trans r.2⟩, fun h => hne (congrArg Subtype.val h), hlt_mat, hpot⟩
  · -- Case `p % 3 = 2`: `b_i` (0 -> 1) and `a_{i+1}` (1 -> 0)
    have hi_lt : i.val < m - 1 := by dsimp [i]; omega
    let j0 : Fin (m - 1) := ⟨i.val, hi_lt⟩
    let i1 : Fin m := ⟨i.val + 1, by omega⟩
    have hii1 : i ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i, i1] at this
    have hb0 : (r.1 i).2.2 = 0 := by
      simp only [siteVal, siteCap, h2, hi_eq] at hlt
      norm_num at hlt; exact Fin.ext (by omega)
    have ha1 : (r.1 i1).1 = 1 := by
      have hp1m : (p + 1) % 3 = 0 := by omega
      have hp1d : (⟨(p + 1) / 3, by omega⟩ : Fin m) = i1 := Fin.ext (by simp [i, i1]; omega)
      simp only [siteVal, hp1m, hp1d] at hgt
      have := (r.1 i1).1.isLt; exact Fin.ext (by omega)
    let ci : CellIdx := ((r.1 i).1, (r.1 i).2.1, 1)
    let ci1 : CellIdx := (0, (r.1 i1).2.1, (r.1 i1).2.2)
    let c : ChainIdx m := Function.update (Function.update r.1 i ci) i1 ci1
    have hci : c i = ci := by simp [c, hii1]
    have hci1 : c i1 = ci1 := by simp [c]
    have hall : ∀ k : Fin m, k ≠ i → k ≠ i1 → r.1 k = c k := fun k hk1 hk2 => by
      simp [c, hk1, hk2]
    have hne : r.1 ≠ c := by
      intro h; have hi := congr_fun h i; rw [hci] at hi
      have hlst : (r.1 i).2.2 = 1 := congrArg (fun x : CellIdx => x.2.2) hi
      rw [hb0] at hlst; simp at hlst
    have hj0p : (⟨j0.val, by omega⟩ : Fin m) = i := rfl
    have hj0q : (⟨j0.val + 1, by omega⟩ : Fin m) = i1 := rfl
    have hsign : marshallSign r.1 * marshallSign c = -1 :=
      marshallSign_mul_conn_flip (j := j0) hall
        (by rw [hj0p, hci]) (by rw [hj0p, hci]) (by rw [hj0q, hci1]) (by rw [hj0q, hci1])
        (by rw [hj0p, hci, hb0]; rfl) (by rw [hj0q, hci1, ha1]; rfl)
    have hconn_lt : (marshallSign r.1 * marshallSign c) *
        (chainConnector m ⟨j0.val, by omega⟩ ⟨j0.val + 1, by omega⟩ r.1 c).re < 0 := by
      rw [hj0p, hj0q, chainConnector_entry_of_ne m hii1]
      have hcond : (∀ k : Fin m, k ≠ i → k ≠ i1 → r.1 k = c k) ∧
          (r.1 i).1 = (c i).1 ∧ (r.1 i).2.1 = (c i).2.1 ∧
          (r.1 i1).2.1 = (c i1).2.1 ∧ (r.1 i1).2.2 = (c i1).2.2 :=
        ⟨hall, by rw [hci], by rw [hci], by rw [hci1], by rw [hci1]⟩
      rw [ite_eq_left hcond, hsign, hb0, ha1, hci, hci1]
      dsimp only [ci, ci1]
      linarith [two_spinHalf_adj_pos]
    have hlt_mat : (marshallHamC m r.1 c).re < 0 := by
      simp only [marshallHamC, Matrix.of_apply, Complex.re_ofReal_mul]
      unfold openChainHam
      rw [Matrix.add_apply, Complex.add_re, mul_add, Matrix.sum_apply, Matrix.sum_apply,
        Complex.re_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
      have hcell_le := Finset.sum_nonpos (s := Finset.univ)
        fun k _ => marshall_cellTerm_nonpos m k hne
      have hconn_sum : ∑ j : Fin (m - 1), (marshallSign r.1 * marshallSign c) *
          (chainConnector m ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ r.1 c).re < 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        have hrest := Finset.sum_nonpos (s := Finset.univ.erase j0)
          fun j _ => marshall_connTerm_nonpos m j hne
        linarith
      linarith
    have ⟨hw, hpot⟩ := hpot_drop c
      (fun q hqp hqp1 => by
        unfold siteVal
        by_cases hqi : (⟨q.val / 3, by omega⟩ : Fin m) = i
        · have hqm : q.val % 3 = 0 ∨ q.val % 3 = 1 := by
            have := congrArg Fin.val hqi; simp [i] at this; omega
          rcases hqm with hqm | hqm <;> simp [hqi, hqm, hci, ci]
        · by_cases hqi1 : (⟨q.val / 3, by omega⟩ : Fin m) = i1
          · have hqm : q.val % 3 = 1 ∨ q.val % 3 = 2 := by
              have := congrArg Fin.val hqi1; simp [i, i1] at this; omega
            rcases hqm with hqm | hqm <;> simp [hqi1, hqm, hci1, ci1]
          · simp [c, hqi, hqi1])
      (by simp only [siteVal, h2, hi_eq, hci, ci, hb0]; rfl)
      (by
        have hp1m : (p + 1) % 3 = 0 := by omega
        have hp1d : (⟨(p + 1) / 3, by omega⟩ : Fin m) = i1 := Fin.ext (by simp [i, i1]; omega)
        simp only [siteVal, hp1m, hp1d, hci1, ci1, ha1]; rfl)
    exact ⟨⟨c, hw.trans r.2⟩, fun h => hne (congrArg Subtype.val h), hlt_mat, hpot⟩

/-- Irreducibility of `marshallZeroMat m` on `ZeroSector m`. -/
lemma marshallZeroMat_irreducible (m : ℕ) :
    ∀ r c : ZeroSector m,
      Relation.ReflTransGen (fun a b => a ≠ b ∧ marshallZeroMat m a b < 0) r c := by
  let step : ZeroSector m → ZeroSector m → Prop := fun a b => a ≠ b ∧ marshallZeroMat m a b < 0
  have hsymm : ∀ a b, step a b → step b a := by
    rintro a b ⟨hne, hlt⟩
    refine ⟨hne.symm, ?_⟩
    have h := congr_fun (congr_fun (marshallZeroMat_isHermitian m).eq a) b
    simp only [conjTranspose_apply, star_trivial] at h
    linarith
  have hrev : ∀ a b, Relation.ReflTransGen step a b → Relation.ReflTransGen step b a := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hbc ih => exact .trans (.single (hsymm _ _ hbc)) ih
  -- Every `r` reaches a left-packed configuration (no `p < q` with `val p < cap p` and `0 < val q`)
  let isPacked (x : ZeroSector m) : Prop :=
    ∀ p q : Fin (3 * m), p.val < q.val → siteVal x.1 p < siteCap p → siteVal x.1 q = 0
  have hreach_packed : ∀ x : ZeroSector m, ∃ y : ZeroSector m, isPacked y ∧ Relation.ReflTransGen step x y := by
    intro x
    induction hφ : pathPotential x.1 using Nat.strong_induction_on generalizing x with
    | ind φ ih =>
      by_cases hpack : isPacked x
      · exact ⟨x, hpack, .refl⟩
      · -- Find adjacent `(p, p + 1)` with `val p < cap p` and `0 < val (p + 1)`
        have hex_pair : ∃ p : ℕ, ∃ hp : p + 1 < 3 * m,
            siteVal x.1 ⟨p, by omega⟩ < siteCap (m := m) ⟨p, by omega⟩ ∧
            0 < siteVal x.1 ⟨p + 1, hp⟩ := by
          by_contra hnone
          push Not at hnone
          apply hpack
          intro p q hpq hlt
          suffices ∀ d : ℕ, ∀ p' q' : Fin (3 * m), q'.val - p'.val = d →
              p'.val < q'.val → siteVal x.1 p' < siteCap p' → siteVal x.1 q' = 0 from
            this (q.val - p.val) p q rfl hpq hlt
          intro d
          induction d using Nat.strong_induction_on with
          | ind d ihd =>
            intro p' q' hd hlt_pq hcap_p
            by_cases hadj : p'.val + 1 = q'.val
            · have hle0 := hnone p'.val (by omega) hcap_p
              have hq' : (⟨p'.val + 1, by omega⟩ : Fin (3 * m)) = q' := Fin.ext hadj
              rw [hq'] at hle0; omega
            · let r' : Fin (3 * m) := ⟨p'.val + 1, by omega⟩
              have hr0 : siteVal x.1 r' = 0 := by
                have hle0 : siteVal x.1 r' ≤ 0 := hnone p'.val (by omega) hcap_p
                omega
              have hrcap : siteVal x.1 r' < siteCap r' := by
                rw [hr0]; unfold siteCap; split_ifs <;> omega
              exact ihd (q'.val - r'.val) (by simp [r']; omega) r' q' rfl (by simp [r']; omega) hrcap
        obtain ⟨p, hp, hlt, hgt⟩ := hex_pair
        obtain ⟨x', hne, hmat_lt, hpot_lt⟩ := exists_left_step x p hp hlt hgt
        obtain ⟨y, hy_pack, hxy⟩ := ih (pathPotential x'.1) (by omega) x' rfl
        exact ⟨y, hy_pack, .head ⟨hne, hmat_lt⟩ hxy⟩
  -- Any two packed elements of `ZeroSector m` are equal!
  have hpacked_uniq : ∀ x y : ZeroSector m, isPacked x → isPacked y → x = y := by
    intro x y hx hy
    apply Subtype.ext
    apply siteVal_injective
    by_contra hne
    push Not at hne
    have hex : ∃ k : ℕ, ∃ hk : k < 3 * m, siteVal x.1 ⟨k, hk⟩ ≠ siteVal y.1 ⟨k, hk⟩ := by
      obtain ⟨p, hp⟩ := hne; exact ⟨p.val, p.isLt, hp⟩
    let p0 := Nat.find hex
    obtain ⟨hp0_lt, hp0_ne⟩ := Nat.find_spec hex
    have hlt_eq : ∀ q : Fin (3 * m), q.val < p0 → siteVal x.1 q = siteVal y.1 q := by
      intro q hq
      by_contra hqne
      exact Nat.find_min hex hq ⟨q.isLt, hqne⟩
    have hsum_eq : ∑ q : Fin (3 * m), siteVal x.1 q = ∑ q : Fin (3 * m), siteVal y.1 q := by
      rw [sum_siteVal_eq_chainWeight, sum_siteVal_eq_chainWeight, x.2, y.2]
    rcases lt_or_gt_of_ne hp0_ne with hxy_lt | hyx_lt
    · have hx_cap : siteVal x.1 ⟨p0, hp0_lt⟩ < siteCap ⟨p0, hp0_lt⟩ :=
        lt_of_lt_of_le hxy_lt (siteVal_le_cap y.1 ⟨p0, hp0_lt⟩)
      have hx_tail : ∀ q : Fin (3 * m), p0 < q.val → siteVal x.1 q = 0 := fun q hq =>
        hx ⟨p0, hp0_lt⟩ q hq hx_cap
      have hle_all : ∀ q : Fin (3 * m), siteVal x.1 q ≤ siteVal y.1 q := fun q => by
        rcases lt_trichotomy q.val p0 with hq | hq | hq
        · exact (hlt_eq q hq).le
        · have : q = ⟨p0, hp0_lt⟩ := Fin.ext hq; rw [this]; exact hxy_lt.le
        · rw [hx_tail q hq]; exact Nat.zero_le _
      have hstrict := Finset.sum_lt_sum (fun q _ => hle_all q)
        ⟨⟨p0, hp0_lt⟩, Finset.mem_univ _, hxy_lt⟩
      omega
    · have hy_cap : siteVal y.1 ⟨p0, hp0_lt⟩ < siteCap ⟨p0, hp0_lt⟩ :=
        lt_of_lt_of_le hyx_lt (siteVal_le_cap x.1 ⟨p0, hp0_lt⟩)
      have hy_tail : ∀ q : Fin (3 * m), p0 < q.val → siteVal y.1 q = 0 := fun q hq =>
        hy ⟨p0, hp0_lt⟩ q hq hy_cap
      have hle_all : ∀ q : Fin (3 * m), siteVal y.1 q ≤ siteVal x.1 q := fun q => by
        rcases lt_trichotomy q.val p0 with hq | hq | hq
        · exact (hlt_eq q hq).symm.le
        · have : q = ⟨p0, hp0_lt⟩ := Fin.ext hq; rw [this]; exact hyx_lt.le
        · rw [hy_tail q hq]; exact Nat.zero_le _
      have hstrict := Finset.sum_lt_sum (fun q _ => hle_all q)
        ⟨⟨p0, hp0_lt⟩, Finset.mem_univ _, hyx_lt⟩
      omega
  intro r c
  obtain ⟨rstar, hr_pack, hrr⟩ := hreach_packed r
  obtain ⟨cstar, hc_pack, hcc⟩ := hreach_packed c
  have heq := hpacked_uniq rstar cstar hr_pack hc_pack
  rw [heq] at hrr
  exact hrr.trans (hrev c cstar hcc)

private lemma cellSinglet_marshall_nonneg (x : CellIdx) (b : Bool) :
    let sign : ℝ := if b then (-1 : ℝ) ^ x.2.1.val else (-1 : ℝ) ^ (x.1.val + x.2.2.val)
    (sign * (cellSinglet x).re ≥ 0) ∧ (cellSinglet x).im = 0 := by
  rcases x with ⟨a, d, b'⟩
  fin_cases a <;> fin_cases d <;> fin_cases b' <;> cases b <;>
    simp [cellSinglet] <;> positivity

private lemma openChain_act_zeroSector (m : ℕ) (v : ChainIdx m → ℂ)
    (hv : ∀ c, chainWeight c ≠ 2 * m → v c = 0) (r : ChainIdx m) :
    (openChainHam m *ᵥ v) r =
      if h : chainWeight r = 2 * m then
        ((marshallSign r : ℝ) : ℂ) *
          ∑ c : ZeroSector m, ((marshallZeroMat m ⟨r, h⟩ c : ℝ) : ℂ) *
            (((marshallSign c.1 : ℝ) : ℂ) * v c.1)
      else 0 := by
  simp only [mulVec, dotProduct]
  by_cases hr : chainWeight r = 2 * m
  · rw [dite_eq_left hr, Finset.mul_sum]
    have hsub : ∑ c : ChainIdx m, openChainHam m r c * v c =
        ∑ c ∈ Finset.univ.filter (fun c : ChainIdx m => chainWeight c = 2 * m),
          openChainHam m r c * v c := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rw [hv c hc, mul_zero]
    rw [hsub, Finset.sum_subtype (p := fun c : ChainIdx m => chainWeight c = 2 * m)
      (Finset.univ.filter fun c : ChainIdx m => chainWeight c = 2 * m)
      (fun c => by simp) (fun c => openChainHam m r c * v c)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hreal : ((marshallZeroMat m ⟨r, hr⟩ c : ℝ) : ℂ) = marshallHamC m r c.1 := by
      apply Complex.ext
      · simp [marshallZeroMat]
      · simp [marshallHamC_im_eq_zero]
    rw [hreal]
    simp only [marshallHamC, Matrix.of_apply]
    have hms_r : ((marshallSign r : ℝ) : ℂ) * ((marshallSign r : ℝ) : ℂ) = 1 := by
      exact_mod_cast marshallSign_mul_self r
    have hms_c : ((marshallSign c.1 : ℝ) : ℂ) * ((marshallSign c.1 : ℝ) : ℂ) = 1 := by
      exact_mod_cast marshallSign_mul_self c.1
    push_cast
    calc openChainHam m r c.1 * v c.1
        = (((marshallSign r : ℝ) : ℂ) * ((marshallSign r : ℝ) : ℂ)) *
          ((((marshallSign c.1 : ℝ) : ℂ) * ((marshallSign c.1 : ℝ) : ℂ)) *
            (openChainHam m r c.1 * v c.1)) := by rw [hms_r, hms_c, one_mul, one_mul]
      _ = ((marshallSign r : ℝ) : ℂ) *
          ((((marshallSign r : ℝ) : ℂ) * ((marshallSign c.1 : ℝ) : ℂ) * openChainHam m r c.1) *
            (((marshallSign c.1 : ℝ) : ℂ) * v c.1)) := by ring
  · rw [dite_eq_right hr]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : chainWeight c = 2 * m
    · have h0 : openChainHam m r c = 0 := by
        by_contra hne; exact hr ((openChainHam_weight_preserve m r c hne).trans hc)
      rw [h0, zero_mul]
    · rw [hv c hc, mul_zero]

private lemma chainSm_normSq_eq (m W : ℕ) (v : ChainIdx m → ℂ)
    (hv : ∀ c, chainWeight c ≠ W → v c = 0) :
    normSqG (chainSm m *ᵥ v) =
      normSqG (chainSp m *ᵥ v) + 2 * (2 * (m : ℝ) - (W : ℝ)) * normSqG v := by
  have hSz_v : chainSz m *ᵥ v = (((2 * (m : ℤ) - (W : ℤ) : ℤ) : ℝ) : ℂ) • v := by
    ext r
    simp only [mulVec, dotProduct, chainSz_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    by_cases hr : chainWeight r = W
    · rw [hr]; push_cast; ring
    · rw [hv r hr, mul_zero, mul_zero]
  have h1 : normSqG (chainSm m *ᵥ v) = rayleighG (chainSp m * chainSm m) v := by
    rw [← chainSm_conjTranspose m, rayleigh_conjTranspose_mul_self]
  have h2 : normSqG (chainSp m *ᵥ v) = rayleighG (chainSm m * chainSp m) v := by
    rw [← chainSp_conjTranspose m, rayleigh_conjTranspose_mul_self]
  have hdiff : rayleighG (chainSp m * chainSm m) v - rayleighG (chainSm m * chainSp m) v =
      2 * (2 * (m : ℝ) - (W : ℝ)) * normSqG v := by
    unfold rayleighG
    rw [← Complex.sub_re, ← dotProduct_sub, ← Matrix.sub_mulVec, chain_comm_Sp_Sm,
      Matrix.smul_mulVec, hSz_v, smul_smul, dotProduct_smul, smul_eq_mul]
    have hcast : (2 : ℂ) * (((2 * (m : ℤ) - (W : ℤ) : ℤ) : ℝ) : ℂ) =
        ((2 * (2 * (m : ℝ) - (W : ℝ)) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.re_ofReal_mul, normSqG_eq_dotProduct_re]
  linarith

private lemma chainSm_supp_shift (m W : ℕ) (v : ChainIdx m → ℂ)
    (hv : ∀ c, chainWeight c ≠ W → v c = 0) :
    ∀ c, chainWeight c ≠ W + 1 → (chainSm m *ᵥ v) c = 0 := by
  intro c hc
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : chainWeight k = W
  · have h0 : chainSm m c k = 0 := by
      by_contra hne; exact hc ((chainSm_weight_shift m c k hne).trans (by omega))
    rw [h0, zero_mul]
  · rw [hv k hk, mul_zero]

private lemma chainSp_supp_shift (m W : ℕ) (v : ChainIdx m → ℂ)
    (hv : ∀ c, chainWeight c ≠ W → v c = 0) :
    ∀ c, chainWeight c + 1 ≠ W → (chainSp m *ᵥ v) c = 0 := by
  intro c hc
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : chainWeight k = W
  · have h0 : chainSp m c k = 0 := by
      by_contra hne; exact hc ((chainSp_weight_shift m c k hne).trans hk)
    rw [h0, zero_mul]
  · rw [hv k hk, mul_zero]

private lemma openChain_ladder_below (m d W : ℕ) (v : ChainIdx m → ℂ) (E : ℝ)
    (hW : W + d = 2 * m) (hv : ∀ c, chainWeight c ≠ W → v c = 0) (hne : v ≠ 0)
    (heig : openChainHam m *ᵥ v = ((E : ℝ) : ℂ) • v) :
    ∃ u : ChainIdx m → ℂ, (∀ c, chainWeight c ≠ 2 * m → u c = 0) ∧ u ≠ 0 ∧
      openChainHam m *ᵥ u = ((E : ℝ) : ℂ) • u ∧
      (0 < d → ∃ w : ChainIdx m → ℂ, u = chainSm m *ᵥ w) := by
  induction d generalizing W v with
  | zero =>
    have hWeq : W = 2 * m := by omega
    subst hWeq
    exact ⟨v, hv, hne, heig, fun h0 => absurd h0 (by omega)⟩
  | succ d ih =>
    have hv_pos : 0 < normSqG v :=
      lt_of_le_of_ne (normSqG_nonneg v) (Ne.symm fun h0 => hne ((normSq_eq_zero_iff v).mp h0))
    have hSm_pos : 0 < normSqG (chainSm m *ᵥ v) := by
      rw [chainSm_normSq_eq m W v hv]
      have hlt : (W : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (show W < 2 * m by omega)
      nlinarith [normSqG_nonneg (chainSp m *ᵥ v)]
    have hSm_ne : chainSm m *ᵥ v ≠ 0 := fun h0 => by
      rw [h0] at hSm_pos; simp [normSqG] at hSm_pos
    have hSm_eig : openChainHam m *ᵥ (chainSm m *ᵥ v) = ((E : ℝ) : ℂ) • (chainSm m *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, openChainHam_comm_chainSm, ← Matrix.mulVec_mulVec, heig,
        Matrix.mulVec_smul]
    by_cases hd0 : d = 0
    · subst hd0
      refine ⟨chainSm m *ᵥ v, fun c hc => chainSm_supp_shift m W v hv c (by omega), hSm_ne, hSm_eig,
        fun _ => ⟨v, rfl⟩⟩
    · obtain ⟨u, hu_supp, hu_ne, hu_eig, hu_img⟩ :=
        ih (W + 1) (chainSm m *ᵥ v) (by omega) (chainSm_supp_shift m W v hv) hSm_ne hSm_eig
      exact ⟨u, hu_supp, hu_ne, hu_eig, fun _ => hu_img (by omega)⟩

private lemma openChain_ladder_above (m d W : ℕ) (v : ChainIdx m → ℂ) (E : ℝ)
    (hW : 2 * m + d = W) (hv : ∀ c, chainWeight c ≠ W → v c = 0) (hne : v ≠ 0)
    (heig : openChainHam m *ᵥ v = ((E : ℝ) : ℂ) • v) :
    ∃ u : ChainIdx m → ℂ, (∀ c, chainWeight c ≠ 2 * m → u c = 0) ∧ u ≠ 0 ∧
      openChainHam m *ᵥ u = ((E : ℝ) : ℂ) • u ∧
      (0 < d → ∃ w : ChainIdx m → ℂ, u = chainSp m *ᵥ w) := by
  induction d generalizing W v with
  | zero =>
    have hWeq : W = 2 * m := by omega
    subst hWeq
    exact ⟨v, hv, hne, heig, fun h0 => absurd h0 (by omega)⟩
  | succ d ih =>
    have hv_pos : 0 < normSqG v :=
      lt_of_le_of_ne (normSqG_nonneg v) (Ne.symm fun h0 => hne ((normSq_eq_zero_iff v).mp h0))
    have hSp_pos : 0 < normSqG (chainSp m *ᵥ v) := by
      have hn := chainSm_normSq_eq m W v hv
      have hgt : 2 * (m : ℝ) < (W : ℝ) := by exact_mod_cast (show 2 * m < W by omega)
      nlinarith [normSqG_nonneg (chainSm m *ᵥ v)]
    have hSp_ne : chainSp m *ᵥ v ≠ 0 := fun h0 => by
      rw [h0] at hSp_pos; simp [normSqG] at hSp_pos
    have hSp_eig : openChainHam m *ᵥ (chainSp m *ᵥ v) = ((E : ℝ) : ℂ) • (chainSp m *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, openChainHam_comm_chainSp, ← Matrix.mulVec_mulVec, heig,
        Matrix.mulVec_smul]
    by_cases hd0 : d = 0
    · subst hd0
      refine ⟨chainSp m *ᵥ v, fun c hc => chainSp_supp_shift m W v hv c (by omega), hSp_ne, hSp_eig,
        fun _ => ⟨v, rfl⟩⟩
    · obtain ⟨u, hu_supp, hu_ne, hu_eig, hu_img⟩ :=
        ih (W - 1) (chainSp m *ᵥ v) (by omega) (fun c hc => chainSp_supp_shift m W v hv c (by omega))
          hSp_ne hSp_eig
      exact ⟨u, hu_supp, hu_ne, hu_eig, fun _ => hu_img (by omega)⟩

private lemma openChain_singlet_overlap_ne_zero (m : ℕ) (ψM : ZeroSector m → ℝ)
    (hψM_pos : ∀ i : ZeroSector m, 0 < ψM i) :
    let ψ₀ : ChainIdx m → ℂ := fun c =>
      if h : chainWeight c = 2 * m then ((marshallSign c * ψM ⟨c, h⟩ : ℝ) : ℂ) else 0
    star (chainSinglet m) ⬝ᵥ ψ₀ ≠ 0 := by
  intro ψ₀
  have hre_pos : 0 < (star (chainSinglet m) ⬝ᵥ ψ₀).re := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    have hterm_nn : ∀ c : ChainIdx m, 0 ≤ (star (chainSinglet m c) * ψ₀ c).re := fun c => by
      by_cases hc : chainWeight c = 2 * m
      · simp only [ψ₀, dite_eq_left hc, RCLike.star_def]
        have hreal_prod : ((marshallSign c : ℝ) : ℂ) * chainSinglet m c =
            ((∏ i : Fin m, (if i.val % 2 = 0 then (-1 : ℝ) ^ (c i).2.1.val
              else (-1 : ℝ) ^ ((c i).1.val + (c i).2.2.val)) * (cellSinglet (c i)).re : ℝ) : ℂ) := by
          unfold marshallSign marshallExp chainSinglet
          have hpow_sum : ∀ (s : Finset (Fin m)) (f : Fin m → ℕ),
              (-1 : ℝ) ^ (∑ i ∈ s, f i) = ∏ i ∈ s, (-1 : ℝ) ^ f i := fun s f => by
            induction s using Finset.induction with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, ih]
          rw [hpow_sum]
          push_cast
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have him := (cellSinglet_marshall_nonneg (c i) (decide (i.val % 2 = 0))).2
          have hcell : cellSinglet (c i) = ((cellSinglet (c i)).re : ℂ) := by
            apply Complex.ext <;> simp [him]
          rw [hcell]
          split_ifs <;> push_cast <;> rfl
        have hnn_prod : 0 ≤ ∏ i : Fin m,
            (if i.val % 2 = 0 then (-1 : ℝ) ^ (c i).2.1.val
              else (-1 : ℝ) ^ ((c i).1.val + (c i).2.2.val)) * (cellSinglet (c i)).re := by
          refine Finset.prod_nonneg fun i _ => ?_
          have h := (cellSinglet_marshall_nonneg (c i) (decide (i.val % 2 = 0))).1
          by_cases hp : i.val % 2 = 0 <;> simpa [hp] using h
        have hrew : (starRingEnd ℂ) (chainSinglet m c) * ((marshallSign c * ψM ⟨c, hc⟩ : ℝ) : ℂ) =
            ((ψM ⟨c, hc⟩ * ∏ i : Fin m,
              (if i.val % 2 = 0 then (-1 : ℝ) ^ (c i).2.1.val
                else (-1 : ℝ) ^ ((c i).1.val + (c i).2.2.val)) * (cellSinglet (c i)).re : ℝ) : ℂ) := by
          have hconj := congrArg (starRingEnd ℂ) hreal_prod
          simp only [map_mul, Complex.conj_ofReal] at hconj
          calc (starRingEnd ℂ) (chainSinglet m c) * ((marshallSign c * ψM ⟨c, hc⟩ : ℝ) : ℂ)
              = ((ψM ⟨c, hc⟩ : ℝ) : ℂ) * (((marshallSign c : ℝ) : ℂ) *
                  (starRingEnd ℂ) (chainSinglet m c)) := by push_cast; ring
            _ = _ := by rw [hconj]; push_cast; ring
        rw [hrew, Complex.ofReal_re]
        exact mul_nonneg (hψM_pos ⟨c, hc⟩).le hnn_prod
      · simp [ψ₀, hc]
    let c0 : ChainIdx m := fun _ => ((0 : Fin 2), (2 : Fin 3), (0 : Fin 2))
    have hc0_w : chainWeight c0 = 2 * m := by unfold chainWeight cellWeight c0; simp; ring
    have hc0_pos : 0 < (star (chainSinglet m c0) * ψ₀ c0).re := by
      have hsign0 : marshallSign c0 = 1 := by
        unfold marshallSign marshallExp c0
        have heven : Even (∑ i : Fin m, if i.val % 2 = 0 then 2 else 0 + 0) := by
          refine ⟨∑ i : Fin m, if i.val % 2 = 0 then 1 else 0, ?_⟩
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> omega
        exact heven.neg_one_pow
      have hsing0 : chainSinglet m c0 = ((((Real.sqrt 3)⁻¹ : ℝ) ^ m : ℝ) : ℂ) := by
        unfold chainSinglet c0; simp [cellSinglet]
      simp only [ψ₀, dite_eq_left hc0_w, hsign0, one_mul, hsing0, RCLike.star_def,
        Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) m) (hψM_pos ⟨c0, hc0_w⟩)
    exact Finset.sum_pos' (fun c _ => hterm_nn c) ⟨c0, Finset.mem_univ c0, hc0_pos⟩
  intro h0; rw [h0, Complex.zero_re] at hre_pos; linarith

private lemma openChain_sector_eig_of_eig (m W : ℕ) (v : ChainIdx m → ℂ) (E : ℝ)
    (hv_eig : openChainHam m *ᵥ v = ((E : ℝ) : ℂ) • v) :
    let vW : ChainIdx m → ℂ := fun c => if chainWeight c = W then v c else 0
    openChainHam m *ᵥ vW = ((E : ℝ) : ℂ) • vW := by
  intro vW
  ext r
  by_cases hr : chainWeight r = W
  · have h1 : (openChainHam m *ᵥ vW) r = (openChainHam m *ᵥ v) r := by
      simp only [mulVec, dotProduct]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : chainWeight c = W
      · simp [vW, hc]
      · have h0 : openChainHam m r c = 0 := by
          by_contra hne; exact hc ((openChainHam_weight_preserve m r c hne).symm.trans hr)
        simp [vW, hc, h0]
    rw [h1, hv_eig]; simp [vW, hr]
  · have h1 : (openChainHam m *ᵥ vW) r = 0 := by
      simp only [mulVec, dotProduct]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : chainWeight c = W
      · have h0 : openChainHam m r c = 0 := by
          by_contra hne; exact hr ((openChainHam_weight_preserve m r c hne).trans hc)
        rw [h0, zero_mul]
      · simp [vW, hc]
    rw [h1]; simp [vW, hr]

private lemma openChain_zeroSector_real_eig (m : ℕ) (v : ChainIdx m → ℂ)
    (hv : ∀ c, chainWeight c ≠ 2 * m → v c = 0) (E : ℝ)
    (hveig : openChainHam m *ᵥ v = ((E : ℝ) : ℂ) • v) :
    let wRe : ZeroSector m → ℝ := fun c => marshallSign c.1 * (v c.1).re
    let wIm : ZeroSector m → ℝ := fun c => marshallSign c.1 * (v c.1).im
    marshallZeroMat m *ᵥ wRe = E • wRe ∧ marshallZeroMat m *ᵥ wIm = E • wIm := by
  intro wRe wIm
  have hact := fun c : ZeroSector m => congr_fun hveig c.1
  constructor <;> ext r
  · have hr := hact r
    rw [openChain_act_zeroSector m v hv r.1, dite_eq_left r.2] at hr
    have hmul := congrArg (fun z => ((marshallSign r.1 : ℝ) : ℂ) * z) hr
    have hms : ((marshallSign r.1 : ℝ) : ℂ) * ((marshallSign r.1 : ℝ) : ℂ) = 1 := by
      exact_mod_cast marshallSign_mul_self r.1
    have hre := congrArg Complex.re hmul
    simp only [← mul_assoc, hms, one_mul, Pi.smul_apply, smul_eq_mul, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    simpa [mulVec, dotProduct, wRe, mul_comm, mul_left_comm, mul_assoc] using hre
  · have hr := hact r
    rw [openChain_act_zeroSector m v hv r.1, dite_eq_left r.2] at hr
    have hmul := congrArg (fun z => ((marshallSign r.1 : ℝ) : ℂ) * z) hr
    have hms : ((marshallSign r.1 : ℝ) : ℂ) * ((marshallSign r.1 : ℝ) : ℂ) = 1 := by
      exact_mod_cast marshallSign_mul_self r.1
    have him := congrArg Complex.im hmul
    simp only [← mul_assoc, hms, one_mul, Pi.smul_apply, smul_eq_mul, Complex.im_sum,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
    simpa [mulVec, dotProduct, wIm, mul_comm, mul_left_comm, mul_assoc] using him

/-- **Uniqueness of the Singlet Ground State & Positive Spectral Gap** for EVERY `m ≥ 1`
    (Section 4.3 Step 4 / Appendix A.3). -/
theorem openChainGap_pos (m : ℕ) (hm : 1 ≤ m) : 0 < openChainGap m := by
  -- Step 1: Perron–Frobenius on `marshallZeroMat m`
  have hM_herm := marshallZeroMat_isHermitian m
  obtain ⟨ψM, hψM_pos, hψM_norm, hψM_eig, hψM_uniq, _⟩ :=
    perron_frobenius_stoquastic hM_herm (marshallZeroMat_stoquastic m) (marshallZeroMat_irreducible m)
  set E_zero : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty hM_herm.eigenvalues
  let ψ₀ : ChainIdx m → ℂ := fun c =>
    if h : chainWeight c = 2 * m then ((marshallSign c * ψM ⟨c, h⟩ : ℝ) : ℂ) else 0
  have hψ₀_norm : normSqG ψ₀ = 1 := by
    unfold normSqG
    have hsplit : ∑ c : ChainIdx m, Complex.normSq (ψ₀ c) =
        ∑ c : ZeroSector m, (ψM c) ^ 2 := by
      have hsub : ∑ c : ChainIdx m, Complex.normSq (ψ₀ c) =
          ∑ c ∈ Finset.univ.filter (fun c : ChainIdx m => chainWeight c = 2 * m),
            Complex.normSq (ψ₀ c) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp [ψ₀, hc]
      rw [hsub, Finset.sum_subtype (p := fun c : ChainIdx m => chainWeight c = 2 * m)
        (Finset.univ.filter fun c : ChainIdx m => chainWeight c = 2 * m)
        (fun c => by simp) (fun c => Complex.normSq (ψ₀ c))]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [ψ₀, dite_eq_left c.2, Complex.normSq_ofReal]
      have hms := marshallSign_mul_self c.1
      nlinarith
    rw [hsplit]
    simpa [dotProduct, sq] using hψM_norm
  have hψ₀_ne : ψ₀ ≠ 0 := fun h0 => by
    have := hψ₀_norm; rw [h0] at this; simp [normSqG] at this
  have hψ₀_eig : openChainHam m *ᵥ ψ₀ = ((E_zero : ℝ) : ℂ) • ψ₀ := by
    ext r
    rw [openChain_act_zeroSector m ψ₀ (fun c hc => by simp [ψ₀, hc])]
    by_cases hr : chainWeight r = 2 * m
    · simp only [dite_eq_left hr, Pi.smul_apply, smul_eq_mul]
      have hψx : ∀ x : ZeroSector m, ψ₀ x.1 = ((marshallSign x.1 * ψM x : ℝ) : ℂ) :=
        fun x => by simp only [ψ₀, dite_eq_left x.2]
      have hψr : ψ₀ r = ((marshallSign r * ψM ⟨r, hr⟩ : ℝ) : ℂ) := by
        simp only [ψ₀, dite_eq_left hr]
      simp_rw [hψx, hψr]
      have hsum : ∑ c : ZeroSector m, ((marshallZeroMat m ⟨r, hr⟩ c : ℝ) : ℂ) *
          (((marshallSign c.1 : ℝ) : ℂ) * ((marshallSign c.1 * ψM c : ℝ) : ℂ)) =
          ((E_zero * ψM ⟨r, hr⟩ : ℝ) : ℂ) := by
        have h1 : ∀ c : ZeroSector m,
            ((marshallZeroMat m ⟨r, hr⟩ c : ℝ) : ℂ) *
              (((marshallSign c.1 : ℝ) : ℂ) * ((marshallSign c.1 * ψM c : ℝ) : ℂ)) =
            ((marshallZeroMat m ⟨r, hr⟩ c * ψM c : ℝ) : ℂ) := fun c => by
          have hms : ((marshallSign c.1 : ℝ) : ℂ) * ((marshallSign c.1 : ℝ) : ℂ) = 1 := by
            exact_mod_cast marshallSign_mul_self c.1
          push_cast
          calc ((marshallZeroMat m ⟨r, hr⟩ c : ℝ) : ℂ) *
                (((marshallSign c.1 : ℝ) : ℂ) * (((marshallSign c.1 : ℝ) : ℂ) * ((ψM c : ℝ) : ℂ)))
              = ((marshallZeroMat m ⟨r, hr⟩ c : ℝ) : ℂ) *
                ((((marshallSign c.1 : ℝ) : ℂ) * ((marshallSign c.1 : ℝ) : ℂ)) * ((ψM c : ℝ) : ℂ)) := by ring
            _ = ((marshallZeroMat m ⟨r, hr⟩ c : ℝ) : ℂ) * ((ψM c : ℝ) : ℂ) := by rw [hms, one_mul]
        simp_rw [h1, ← Complex.ofReal_sum]
        exact congrArg Complex.ofReal (congr_fun hψM_eig ⟨r, hr⟩)
      rw [hsum]; push_cast; ring
    · simp [hr, ψ₀]
  have hzero_eig_ge : ∀ (v : ChainIdx m → ℂ) (hv : ∀ c, chainWeight c ≠ 2 * m → v c = 0)
      (E : ℝ), v ≠ 0 → openChainHam m *ᵥ v = ((E : ℝ) : ℂ) • v → E_zero ≤ E := by
    intro v hv E hv_ne hveig
    obtain ⟨hwRe, hwIm⟩ := openChain_zeroSector_real_eig m v hv E hveig
    set wRe : ZeroSector m → ℝ := fun c => marshallSign c.1 * (v c.1).re
    set wIm : ZeroSector m → ℝ := fun c => marshallSign c.1 * (v c.1).im
    have hne_or : wRe ⬝ᵥ wRe ≠ 0 ∨ wIm ⬝ᵥ wIm ≠ 0 := by
      by_contra hboth; push Not at hboth
      apply hv_ne; funext c
      by_cases hc : chainWeight c = 2 * m
      · have hre0 : wRe ⟨c, hc⟩ = 0 :=
          mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (wRe j))).mp
            hboth.1 ⟨c, hc⟩ (Finset.mem_univ _))
        have him0 : wIm ⟨c, hc⟩ = 0 :=
          mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (wIm j))).mp
            hboth.2 ⟨c, hc⟩ (Finset.mem_univ _))
        have hms_ne : marshallSign c ≠ 0 := fun h0 => by
          have := marshallSign_mul_self c; rw [h0, zero_mul] at this; norm_num at this
        exact Complex.ext ((mul_eq_zero.mp hre0).resolve_left hms_ne)
          ((mul_eq_zero.mp him0).resolve_left hms_ne)
      · exact hv c hc
    rcases hne_or with hre_ne | him_ne
    · have hpos : 0 < wRe ⬝ᵥ wRe :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm hre_ne)
      have hge := (real_herm_min_eig_characterization hM_herm wRe).1
      rw [hwRe, dotProduct_smul, smul_eq_mul] at hge
      exact le_of_mul_le_mul_right hge hpos
    · have hpos : 0 < wIm ⬝ᵥ wIm :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm him_ne)
      have hge := (real_herm_min_eig_characterization hM_herm wIm).1
      rw [hwIm, dotProduct_smul, smul_eq_mul] at hge
      exact le_of_mul_le_mul_right hge hpos
  have hzero_uniq : ∀ (v : ChainIdx m → ℂ) (hv : ∀ c, chainWeight c ≠ 2 * m → v c = 0),
      openChainHam m *ᵥ v = ((E_zero : ℝ) : ℂ) • v → ∃ a : ℂ, v = a • ψ₀ := by
    intro v hv hveig
    obtain ⟨hwRe, hwIm⟩ := openChain_zeroSector_real_eig m v hv E_zero hveig
    obtain ⟨aRe, haRe⟩ := hψM_uniq _ hwRe
    obtain ⟨aIm, haIm⟩ := hψM_uniq _ hwIm
    refine ⟨⟨aRe, aIm⟩, ?_⟩
    funext c
    by_cases hc : chainWeight c = 2 * m
    · have h1 := congr_fun haRe ⟨c, hc⟩
      have h2 := congr_fun haIm ⟨c, hc⟩
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      have hms := marshallSign_mul_self c
      apply Complex.ext
      · simp only [Pi.smul_apply, smul_eq_mul, ψ₀, dite_eq_left hc, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        calc (v c).re = (marshallSign c * marshallSign c) * (v c).re := by rw [hms, one_mul]
          _ = marshallSign c * (marshallSign c * (v c).re) := by ring
          _ = marshallSign c * (aRe * ψM ⟨c, hc⟩) := by rw [h1]
          _ = aRe * (marshallSign c * ψM ⟨c, hc⟩) := by ring
      · simp only [Pi.smul_apply, smul_eq_mul, ψ₀, dite_eq_left hc, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
        calc (v c).im = (marshallSign c * marshallSign c) * (v c).im := by rw [hms, one_mul]
          _ = marshallSign c * (marshallSign c * (v c).im) := by ring
          _ = marshallSign c * (aIm * ψM ⟨c, hc⟩) := by rw [h2]
          _ = aIm * (marshallSign c * ψM ⟨c, hc⟩) := by ring
    · simp [ψ₀, hc, hv c hc]
  -- Step 2: `openChainGroundEnergy m = E_zero`
  have hE0_eq : openChainGroundEnergy m = E_zero := by
    apply le_antisymm
    · obtain ⟨hray, hnorm⟩ := herm_rayleigh_eigenvector (openChainHam_isHermitian m) ψ₀
      have hray_eq : (star ψ₀ ⬝ᵥ (openChainHam m *ᵥ ψ₀)).re = E_zero := by
        rw [hψ₀_eig, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, normSqG_eq_dotProduct_re,
          hψ₀_norm, mul_one]
      have hle_sum : openChainGroundEnergy m * normSqG ψ₀ ≤ (star ψ₀ ⬝ᵥ (openChainHam m *ᵥ ψ₀)).re := by
        rw [hray]; unfold normSqG; rw [hnorm, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
          (Finset.inf'_le (openChainHam_isHermitian m).eigenvalues (Finset.mem_univ i))
          (Complex.normSq_nonneg _)
      rw [hψ₀_norm, mul_one, hray_eq] at hle_sum
      exact hle_sum
    · have hH := openChainHam_isHermitian m
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
      set U : Matrix (ChainIdx m) (ChainIdx m) ℂ := hH.eigenvectorUnitary.1
      have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      let v : ChainIdx m → ℂ := fun r => U r i₀
      have hv_ne : v ≠ 0 := fun h0 => by
        have hdot : star v ⬝ᵥ v = 1 := by
          have h := congr_fun (congr_fun hU2 i₀) i₀; simpa [Matrix.mul_apply, dotProduct, v] using h
        rw [h0] at hdot; simp at hdot
      have hv_eig : openChainHam m *ᵥ v = ((openChainGroundEnergy m : ℝ) : ℂ) • v := by
        have hUDU := herm_spectral_decomp hH
        have hUv : Uᴴ *ᵥ v = Pi.single i₀ 1 := by
          ext k; have h := congr_fun (congr_fun hU2 k) i₀
          simpa [Matrix.mul_apply, mulVec, dotProduct, v, Matrix.one_apply, Pi.single_apply] using h
        have hl : hH.eigenvalues i₀ = openChainGroundEnergy m := hi₀.symm
        calc openChainHam m *ᵥ v
            = (U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ) *ᵥ v := by
                conv_lhs => rw [hUDU]
          _ = U *ᵥ (Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) *ᵥ Pi.single i₀ 1) := by
                rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUv]
          _ = U *ᵥ (((hH.eigenvalues i₀ : ℝ) : ℂ) • Pi.single i₀ 1) :=
                congrArg (U *ᵥ ·) (funext fun k => by
                  by_cases hki : k = i₀ <;> simp [Matrix.mulVec_diagonal, hki])
          _ = ((hH.eigenvalues i₀ : ℝ) : ℂ) • v := by
                rw [Matrix.mulVec_smul]
                exact congrArg (((hH.eigenvalues i₀ : ℝ) : ℂ) • ·) (funext fun r => by
                  simp [mulVec, dotProduct, Pi.single_apply, v])
          _ = ((openChainGroundEnergy m : ℝ) : ℂ) • v := by rw [hl]
      obtain ⟨c0, hc0⟩ : ∃ c0 : ChainIdx m, v c0 ≠ 0 := by
        by_contra hall; push Not at hall; exact hv_ne (funext hall)
      let W := chainWeight c0
      let vW : ChainIdx m → ℂ := fun c => if chainWeight c = W then v c else 0
      have hvW_supp : ∀ c, chainWeight c ≠ W → vW c = 0 := fun c hc => by simp [vW, hc]
      have hvW_ne : vW ≠ 0 := fun h0 => hc0 (by have := congr_fun h0 c0; simpa [vW, W] using this)
      have hvW_eig := openChain_sector_eig_of_eig m W v (openChainGroundEnergy m) hv_eig
      rcases le_or_gt W (2 * m) with hle | hgt
      · obtain ⟨u, hu_supp, hu_ne, hu_eig, _⟩ :=
          openChain_ladder_below m (2 * m - W) W vW (openChainGroundEnergy m) (by omega)
            hvW_supp hvW_ne hvW_eig
        exact hzero_eig_ge u hu_supp (openChainGroundEnergy m) hu_ne hu_eig
      · obtain ⟨u, hu_supp, hu_ne, hu_eig, _⟩ :=
          openChain_ladder_above m (W - 2 * m) W vW (openChainGroundEnergy m) (by omega)
            hvW_supp hvW_ne hvW_eig
        exact hzero_eig_ge u hu_supp (openChainGroundEnergy m) hu_ne hu_eig
  -- Step 3: `chainSp *ᵥ ψ₀ = 0` and `chainSm *ᵥ ψ₀ = 0` via overlap with `chainSinglet m`
  have hoverlap_ne : star (chainSinglet m) ⬝ᵥ ψ₀ ≠ 0 :=
    openChain_singlet_overlap_ne_zero m ψM hψM_pos
  have hSp_ψ₀ : chainSp m *ᵥ ψ₀ = 0 := by
    let w := chainSm m *ᵥ (chainSp m *ᵥ ψ₀)
    have hw_supp : ∀ c, chainWeight c ≠ 2 * m → w c = 0 := fun c hc => by
      have h1 := chainSp_supp_shift m (2 * m) ψ₀ (fun k hk => by simp [ψ₀, hk])
      exact chainSm_supp_shift m (2 * m - 1) (chainSp m *ᵥ ψ₀) (fun k hk => h1 k (by omega)) c (by omega)
    have hw_eig : openChainHam m *ᵥ w = ((E_zero : ℝ) : ℂ) • w := by
      have hstep1 : openChainHam m *ᵥ (chainSp m *ᵥ ψ₀) = ((E_zero : ℝ) : ℂ) • (chainSp m *ᵥ ψ₀) := by
        rw [Matrix.mulVec_mulVec, openChainHam_comm_chainSp, ← Matrix.mulVec_mulVec, hψ₀_eig,
          Matrix.mulVec_smul]
      calc openChainHam m *ᵥ (chainSm m *ᵥ (chainSp m *ᵥ ψ₀))
          = chainSm m *ᵥ (openChainHam m *ᵥ (chainSp m *ᵥ ψ₀)) := by
              rw [Matrix.mulVec_mulVec, openChainHam_comm_chainSm, ← Matrix.mulVec_mulVec]
        _ = ((E_zero : ℝ) : ℂ) • w := by rw [hstep1, Matrix.mulVec_smul]
    obtain ⟨a, ha⟩ := hzero_uniq w hw_supp hw_eig
    have ha0 : a = 0 := by
      have hdot : star (chainSinglet m) ⬝ᵥ w = 0 := by
        calc star (chainSinglet m) ⬝ᵥ (chainSm m *ᵥ (chainSp m *ᵥ ψ₀))
            = star ((chainSm m)ᴴ *ᵥ chainSinglet m) ⬝ᵥ (chainSp m *ᵥ ψ₀) := by
                rw [dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
          _ = star (chainSp m *ᵥ chainSinglet m) ⬝ᵥ (chainSp m *ᵥ ψ₀) := by
                rw [chainSm_conjTranspose]
          _ = 0 := by rw [chainSp_mulVec_chainSinglet, star_zero, zero_dotProduct]
      rw [ha, dotProduct_smul, smul_eq_mul] at hdot
      exact (mul_eq_zero.mp hdot).resolve_right hoverlap_ne
    have hnorm0 : normSqG (chainSp m *ᵥ ψ₀) = 0 := by
      calc normSqG (chainSp m *ᵥ ψ₀) = rayleighG ((chainSp m)ᴴ * chainSp m) ψ₀ :=
            (rayleigh_conjTranspose_mul_self _ _).symm
        _ = (star ψ₀ ⬝ᵥ w).re := by
            unfold rayleighG; rw [chainSp_conjTranspose, ← Matrix.mulVec_mulVec]
        _ = 0 := by rw [ha, ha0, zero_smul, dotProduct_zero, Complex.zero_re]
    exact (normSq_eq_zero_iff _).mp hnorm0
  have hSm_ψ₀ : chainSm m *ᵥ ψ₀ = 0 := by
    have h := chainSm_normSq_eq m (2 * m) ψ₀ (fun c hc => by simp [ψ₀, hc])
    rw [hSp_ψ₀] at h
    have h0 : normSqG (chainSm m *ᵥ ψ₀) = 0 := by
      have hz : normSqG (0 : ChainIdx m → ℂ) = 0 := by simp [normSqG]
      rw [hz] at h; push_cast at h; linarith
    exact (normSq_eq_zero_iff _).mp h0
  -- Step 4: Full-space uniqueness of ground state `ψ₀`
  refine openChainGap_pos_of_unique_ground hm hψ₀_ne ?_
  intro v hv_eig
  rw [hE0_eq] at hv_eig
  have hψ_dot_ne : star ψ₀ ⬝ᵥ ψ₀ ≠ 0 := fun h0 => by
    have := normSqG_eq_dotProduct_re ψ₀; rw [h0, Complex.zero_re, hψ₀_norm] at this; norm_num at this
  have hv_zero_outside : ∀ c : ChainIdx m, chainWeight c ≠ 2 * m → v c = 0 := by
    intro c0 hc0
    by_contra hvc0
    let W := chainWeight c0
    let vW : ChainIdx m → ℂ := fun c => if chainWeight c = W then v c else 0
    have hvW_supp : ∀ c, chainWeight c ≠ W → vW c = 0 := fun c hc => by simp [vW, hc]
    have hvW_ne : vW ≠ 0 := fun h0 => hvc0 (by have := congr_fun h0 c0; simpa [vW, W] using this)
    have hvW_eig := openChain_sector_eig_of_eig m W v E_zero hv_eig
    rcases lt_or_gt_of_ne hc0 with hlt | hgt
    · obtain ⟨u, hu_supp, hu_ne, hu_eig, hu_img⟩ :=
        openChain_ladder_below m (2 * m - W) W vW E_zero (by omega) hvW_supp hvW_ne hvW_eig
      obtain ⟨w, rfl⟩ := hu_img (by omega)
      obtain ⟨a, ha⟩ := hzero_uniq (chainSm m *ᵥ w) hu_supp hu_eig
      have hdot : star ψ₀ ⬝ᵥ (chainSm m *ᵥ w) = 0 := by
        calc star ψ₀ ⬝ᵥ (chainSm m *ᵥ w)
            = star ((chainSm m)ᴴ *ᵥ ψ₀) ⬝ᵥ w := by
                rw [dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
          _ = star (chainSp m *ᵥ ψ₀) ⬝ᵥ w := by rw [chainSm_conjTranspose]
          _ = 0 := by rw [hSp_ψ₀, star_zero, zero_dotProduct]
      rw [ha, dotProduct_smul, smul_eq_mul] at hdot
      have ha0 : a = 0 := (mul_eq_zero.mp hdot).resolve_right hψ_dot_ne
      rw [ha0, zero_smul] at ha; exact hu_ne ha
    · obtain ⟨u, hu_supp, hu_ne, hu_eig, hu_img⟩ :=
        openChain_ladder_above m (W - 2 * m) W vW E_zero (by omega) hvW_supp hvW_ne hvW_eig
      obtain ⟨w, rfl⟩ := hu_img (by omega)
      obtain ⟨a, ha⟩ := hzero_uniq (chainSp m *ᵥ w) hu_supp hu_eig
      have hdot : star ψ₀ ⬝ᵥ (chainSp m *ᵥ w) = 0 := by
        calc star ψ₀ ⬝ᵥ (chainSp m *ᵥ w)
            = star ((chainSp m)ᴴ *ᵥ ψ₀) ⬝ᵥ w := by
                rw [dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
          _ = star (chainSm m *ᵥ ψ₀) ⬝ᵥ w := by rw [chainSp_conjTranspose]
          _ = 0 := by rw [hSm_ψ₀, star_zero, zero_dotProduct]
      rw [ha, dotProduct_smul, smul_eq_mul] at hdot
      have ha0 : a = 0 := (mul_eq_zero.mp hdot).resolve_right hψ_dot_ne
      rw [ha0, zero_smul] at ha; exact hu_ne ha
  exact hzero_uniq v hv_zero_outside hv_eig

attribute [local irreducible] openChainGap

/-! ### Section 4c: Extension to Every Wire Length & Uniform Open-Chain Spectral Gap (Appendix A.3) -/

/-- **Length Extension Ratio Bound (Appendix A.3 / Section 4.2 Step 4)**:
    For any `h : BaseTraceHyp`, any doubling scale `j : ℕ` (`n = 4 · 2^j`, `t = 3 n`, `x = x₀^{2^j}`),
    and any `m ≥ n`,
    `|Y_m(2t) / (λ_{2t}^{m - n} · Y_n(2t)) - 1| ≤ x^2 / 10`. -/
theorem openPartFn_ratio_at_length (h : BaseTraceHyp) (j : ℕ) {m : ℕ}
    (hnm : 4 * 2 ^ j ≤ m) :
    let n : ℕ := 4 * 2 ^ j
    let t : ℝ := 3 * (n : ℝ)
    let x := h.x0 ^ (2 ^ j)
    |openPartFn m (2 * t) / ((transferLambda (2 * t)) ^ (m - n) * openPartFn n (2 * t)) - 1| ≤
      x ^ 2 / 10 := by
  intro n t x
  have hn_pos : 0 < n := by dsimp [n]; positivity
  have hn4 : 4 ≤ n := by have := Nat.one_le_pow j 2 (by omega); dsimp [n]; omega
  have h4n : 4 ∣ n := ⟨2 ^ j, rfl⟩
  have ht_nn : 0 ≤ t := by dsimp [t]; positivity
  have ht2_nn : 0 ≤ 2 * t := by linarith
  have hx_pos : 0 < x := pow_pos h.hx0_pos _
  have hx_lt1 : x < 1 := pow_lt_one₀ h.hx0_pos.le h.hx0_lt (by positivity)
  have hx2_nn : 0 ≤ x ^ 2 := sq_nonneg x
  have hx2_le1 : x ^ 2 ≤ 1 := by nlinarith
  obtain ⟨hboot_ring, hboot_open⟩ := doubling_bootstrap h j
  set Z := ringPartFn n hn_pos t
  set L := (transferLambda (2 * t)) ^ n
  set ℓ := L / Z ^ 2
  have hZ_pos : 0 < Z := ringPartFn_pos n hn_pos t
  have hL_pos : 0 < L := pow_pos (transferLambda_pos ht2_nn) n
  have hYn_pos : 0 < openPartFn n (2 * t) := openPartFn_pos n (2 * t)
  have hYh_pos : 0 < openPartFn (n / 2) t := openPartFn_pos (n / 2) t
  have hlam_t_le_Z : (transferLambda t) ^ n ≤ Z := by
    have h1 := transferLambda_pow_le_ringPartFn (k := 2 * 2 ^ j)
      (by have := Nat.one_le_pow j 2 (by omega); omega) ht_nn
    have hmul : 2 * (2 * 2 ^ j) = n := by dsimp [n]; ring
    rw [ringPartFn_congr_m hmul _ hn_pos t] at h1
    simpa only [hmul] using h1
  have hL_le_Z2 : L ≤ Z ^ 2 := by
    calc (transferLambda (2 * t)) ^ n
        ≤ ((transferLambda t) ^ 2) ^ n :=
          pow_le_pow_left₀ (transferLambda_pos ht2_nn).le (transferLambda_two_mul_le_sq ht_nn) n
      _ = ((transferLambda t) ^ n) ^ 2 := by rw [← pow_mul, mul_comm 2 n, pow_mul]
      _ ≤ Z ^ 2 := pow_le_pow_left₀ (pow_nonneg (transferLambda_pos ht_nn).le _) hlam_t_le_Z 2
  have hZn2t_le_Z2 : ringPartFn n hn_pos (2 * t) ≤ Z ^ 2 := ringPartFn_two_mul_le_sq n hn_pos t
  set R := Real.sqrt ((ringPartFn n hn_pos (2 * t) - L) / L)
  have hR_le : R ≤ x / Real.sqrt 15 := by
    have hrat : (ringPartFn n hn_pos (2 * t) - L) / L ≤ x ^ 2 / 15 := by
      have h1 : (ringPartFn n hn_pos (2 * t) - L) / L ≤ (Z ^ 2 - L) / L :=
        div_le_div_of_nonneg_right (by linarith) hL_pos.le
      have hsub : (Z ^ 2 - L) / L = 1 / ℓ - 1 := by
        dsimp only [ℓ]; field_simp [hZ_pos.ne', hL_pos.ne']
      have h15 : (1 - x ^ 2 / 16)⁻¹ ≤ 1 + x ^ 2 / 15 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - x ^ 2 / 16)]; nlinarith
      have hinv : 1 / ℓ ≤ (1 - x ^ 2 / 16)⁻¹ := by
        rw [one_div]; exact inv_anti₀ (by linarith) hboot_ring
      linarith
    have hsq : x / Real.sqrt 15 = Real.sqrt (x ^ 2 / 15) := by
      rw [Real.sqrt_div hx2_nn, Real.sqrt_sq hx_pos.le]
    rw [hsq]
    exact Real.sqrt_le_sqrt hrat
  have hs15_ge3 : (3 : ℝ) ≤ Real.sqrt 15 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs15_pos : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have hR_le_x3 : R ≤ x / 3 := by
    refine le_trans hR_le ?_
    exact div_le_div_of_nonneg_left hx_pos.le (by norm_num) hs15_ge3
  have hR_lt1 : R < 1 := by linarith
  have hEs_ratio : Real.sqrt L * openPartFn (n / 2) (2 * t) / openPartFn n (2 * t) - 1 ≤ x / 15 := by
    have hsqrtL_le_Z : Real.sqrt L ≤ Z := by
      rw [← Real.sqrt_sq hZ_pos.le]; exact Real.sqrt_le_sqrt hL_le_Z2
    have hYh2t := openPartFn_two_mul_le_sq (n / 2) t
    have hYn_lb : (1 - x / 16) * ((openPartFn (n / 2) t) ^ 2 * Z) ≤ openPartFn n (2 * t) :=
      (le_div_iff₀ (mul_pos (sq_pos_of_pos hYh_pos) hZ_pos)).mp hboot_open
    have hnum : Real.sqrt L * openPartFn (n / 2) (2 * t) ≤ Z * (openPartFn (n / 2) t) ^ 2 :=
      mul_le_mul hsqrtL_le_Z hYh2t (openPartFn_pos _ _).le hZ_pos.le
    have hdiv : Real.sqrt L * openPartFn (n / 2) (2 * t) / openPartFn n (2 * t) ≤
        (1 - x / 16)⁻¹ := by
      rw [div_le_iff₀ hYn_pos, inv_mul_eq_div, le_div_iff₀ (by linarith : 0 < 1 - x / 16)]
      nlinarith
    have h15 : (1 - x / 16)⁻¹ ≤ 1 + x / 15 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - x / 16)]; nlinarith
    linarith
  have hmain := abs_openPartFn_ratio_sub_one_le hn4 h4n hnm ht2_nn hR_lt1
  dsimp only at hmain
  have hR_div : R / (1 - R) ≤ x / 2 := by
    have h1mR : 2 / 3 ≤ 1 - R := by linarith
    have h1mR_pos : 0 < 1 - R := by linarith
    rw [div_le_iff₀ h1mR_pos]
    nlinarith [Real.sqrt_nonneg ((ringPartFn n hn_pos (2 * t) - L) / L)]
  have hR_nn : 0 ≤ R / (1 - R) := div_nonneg (Real.sqrt_nonneg _) (by linarith)
  calc |openPartFn m (2 * t) / ((transferLambda (2 * t)) ^ (m - n) * openPartFn n (2 * t)) - 1|
      ≤ 2 * (R / (1 - R)) * (Real.sqrt L * openPartFn (n / 2) (2 * t) / openPartFn n (2 * t) - 1) := hmain
    _ ≤ 2 * (R / (1 - R)) * (x / 15) := mul_le_mul_of_nonneg_left hEs_ratio (by linarith)
    _ ≤ 2 * (x / 2) * (x / 15) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ x ^ 2 / 10 := by nlinarith [sq_nonneg x]

/-- **Open-Chain Squaring Ratio at Arbitrary Length `m ∈ [n, 2n]` (Appendix A.3)**:
    For any `h : BaseTraceHyp`, `j : ℕ`, `n = 4 · 2^j ≤ m ≤ 2 n`, `t = 3 n`, `x = x₀^{2^j}`,
    `Y_m(2t) / Y_m(t)^2 ≥ 1 - (9 / 40) x`. -/
theorem openPartFn_squaring_at_length (h : BaseTraceHyp) (j : ℕ) {m : ℕ}
    (hnm : 4 * 2 ^ j ≤ m) (hm2n : m ≤ 2 * (4 * 2 ^ j)) :
    let n : ℕ := 4 * 2 ^ j
    let t : ℝ := 3 * (n : ℝ)
    let x := h.x0 ^ (2 ^ j)
    openPartFn m (2 * t) / (openPartFn m t) ^ 2 ≥ 1 - (9 / 40 : ℝ) * x := by
  intro n t x
  have hn_pos : 0 < n := by dsimp [n]; positivity
  have hhalf_even : Even (n / 2) := ⟨2 ^ j, by dsimp [n]; omega⟩
  have ht_nn : 0 ≤ t := by dsimp [t]; positivity
  have ht2_nn : 0 ≤ 2 * t := by linarith
  have hx_pos : 0 < x := pow_pos h.hx0_pos _
  have hx_lt1 : x < 1 := pow_lt_one₀ h.hx0_pos.le h.hx0_lt (by positivity)
  have hx2_le_x : x ^ 2 ≤ x := by nlinarith
  obtain ⟨hboot_ring, hboot_open⟩ := doubling_bootstrap h j
  have hrat := openPartFn_ratio_at_length h j hnm
  dsimp only at hrat
  set Z := ringPartFn n hn_pos t
  have hZ_pos : 0 < Z := ringPartFn_pos n hn_pos t
  have hlam_t_pos : 0 < transferLambda t := transferLambda_pos ht_nn
  have hlam_2t_pos : 0 < transferLambda (2 * t) := transferLambda_pos ht2_nn
  have hYn_pos : 0 < openPartFn n (2 * t) := openPartFn_pos n (2 * t)
  have hYh_pos : 0 < openPartFn (n / 2) t := openPartFn_pos (n / 2) t
  have hYm_pos : 0 < openPartFn m t := openPartFn_pos m t
  -- Scale factor `α = Z ^ (1/n) > 0` with `α ^ n = Z`
  set α := Z ^ ((n : ℝ)⁻¹)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hZ_pos _
  have hαn : α ^ n = Z := by
    dsimp only [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ_pos.le, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne'),
      Real.rpow_one]
  have hlam_t_le_Z : (transferLambda t) ^ n ≤ Z := by
    have h1 := transferLambda_pow_le_ringPartFn (k := 2 * 2 ^ j)
      (by have := Nat.one_le_pow j 2 (by omega); omega) ht_nn
    have hmul : 2 * (2 * 2 ^ j) = n := by dsimp [n]; ring
    rw [ringPartFn_congr_m hmul _ hn_pos t] at h1
    simpa only [hmul] using h1
  have hlam_t_le_α : transferLambda t ≤ α := by
    have h1 : (transferLambda t) ^ n ≤ α ^ n := by rwa [hαn]
    by_contra hlt; push Not at hlt
    have h2 : α ^ n < (transferLambda t) ^ n := pow_lt_pow_left₀ hlt hα_pos.le hn_pos.ne'
    linarith
  have hlam_2t_le_α2 : transferLambda (2 * t) ≤ α ^ 2 :=
    le_trans (transferLambda_two_mul_le_sq ht_nn) (pow_le_pow_left₀ hlam_t_pos.le hlam_t_le_α 2)
  -- `(λ_{2t} / α^2)^{m - n} ≥ (λ_{2t} / α^2)^n = λ_{2t}^n / Z^2 ≥ 1 - x^2 / 16`
  have hlam_mn_lb : (1 - x ^ 2 / 16) * (α ^ 2) ^ (m - n) ≤ (transferLambda (2 * t)) ^ (m - n) := by
    have hle1 : transferLambda (2 * t) / α ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos hα_pos)).mpr hlam_2t_le_α2
    have hpow_ge : (transferLambda (2 * t) / α ^ 2) ^ n ≤ (transferLambda (2 * t) / α ^ 2) ^ (m - n) :=
      pow_le_pow_of_le_one (div_nonneg hlam_2t_pos.le (sq_nonneg α)) hle1 (by omega)
    have hpow_n : (transferLambda (2 * t) / α ^ 2) ^ n = (transferLambda (2 * t)) ^ n / Z ^ 2 := by
      have hden : (α ^ 2) ^ n = Z ^ 2 := by rw [← pow_mul, mul_comm 2 n, pow_mul, hαn]
      rw [div_pow, hden]
    rw [hpow_n, div_pow] at hpow_ge
    exact (le_div_iff₀ (pow_pos (sq_pos_of_pos hα_pos) _)).mp (le_trans hboot_ring hpow_ge)
  -- `Y_m(2t) ≥ (1 - x^2/10) * λ_{2t}^{m-n} * Y_n(2t)`
  have hYm2t_lb1 : (1 - x ^ 2 / 10) * ((transferLambda (2 * t)) ^ (m - n) * openPartFn n (2 * t)) ≤
      openPartFn m (2 * t) := by
    have h1 := (abs_le.mp hrat).1
    have hge : 1 - x ^ 2 / 10 ≤
        openPartFn m (2 * t) / ((transferLambda (2 * t)) ^ (m - n) * openPartFn n (2 * t)) := by linarith
    exact (le_div_iff₀ (mul_pos (pow_pos hlam_2t_pos _) hYn_pos)).mp hge
  have hYn_lb : (1 - x / 16) * ((openPartFn (n / 2) t) ^ 2 * α ^ n) ≤ openPartFn n (2 * t) := by
    rw [hαn]; exact (le_div_iff₀ (mul_pos (sq_pos_of_pos hYh_pos) hZ_pos)).mp hboot_open
  -- `Y_m(t)^2 ≤ α^{2m - n} * Y_{n/2}(t)^2`
  have hYm_t_sq : (openPartFn m t) ^ 2 ≤ α ^ (2 * m - n) * (openPartFn (n / 2) t) ^ 2 := by
    have h1 := openPartFn_le_transferLambda_mul (k := n / 2) (m := m)
      (by dsimp [n]; have := Nat.one_le_pow j 2 (by omega); omega) (by omega) hhalf_even ht_nn
    have h2 : openPartFn m t ≤ α ^ (m - n / 2) * openPartFn (n / 2) t :=
      le_trans h1 (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hlam_t_pos.le hlam_t_le_α _) hYh_pos.le)
    have hsq := pow_le_pow_left₀ hYm_pos.le h2 2
    rw [mul_pow, ← pow_mul] at hsq
    have hexp : (m - n / 2) * 2 = 2 * m - n := by dsimp [n]; omega
    rwa [hexp] at hsq
  -- Exponent match: `(α^2)^(m - n) * α^n = α^(2m - n)`
  have hα_exp : (α ^ 2) ^ (m - n) * α ^ n = α ^ (2 * m - n) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have hprod_lb : 1 - (9 / 40 : ℝ) * x ≤ (1 - x ^ 2 / 10) * (1 - x ^ 2 / 16) * (1 - x / 16) := by
    have h1 : 1 - x / 10 ≤ 1 - x ^ 2 / 10 := by linarith
    have h2 : 1 - x / 16 ≤ 1 - x ^ 2 / 16 := by linarith
    have h3 : (1 - x / 10) * (1 - x / 16) ≤ (1 - x ^ 2 / 10) * (1 - x ^ 2 / 16) :=
      mul_le_mul h1 h2 (by linarith) (by linarith)
    have h4 : (1 - x / 10) * (1 - x / 16) * (1 - x / 16) ≤
        (1 - x ^ 2 / 10) * (1 - x ^ 2 / 16) * (1 - x / 16) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    nlinarith [sq_nonneg x]
  have hnum_lb : (1 - (9 / 40 : ℝ) * x) * (α ^ (2 * m - n) * (openPartFn (n / 2) t) ^ 2) ≤
      openPartFn m (2 * t) := by
    have hstep :
        (1 - x ^ 2 / 10) * (1 - x ^ 2 / 16) * (1 - x / 16) *
          (α ^ (2 * m - n) * (openPartFn (n / 2) t) ^ 2) ≤ openPartFn m (2 * t) := by
      have hre : (1 - x ^ 2 / 10) * (1 - x ^ 2 / 16) * (1 - x / 16) *
            (α ^ (2 * m - n) * (openPartFn (n / 2) t) ^ 2) =
          (1 - x ^ 2 / 10) * (((1 - x ^ 2 / 16) * (α ^ 2) ^ (m - n)) *
            ((1 - x / 16) * ((openPartFn (n / 2) t) ^ 2 * α ^ n))) := by
        rw [← hα_exp]; ring
      rw [hre]
      have hmul2 : ((1 - x ^ 2 / 16) * (α ^ 2) ^ (m - n)) *
            ((1 - x / 16) * ((openPartFn (n / 2) t) ^ 2 * α ^ n)) ≤
          (transferLambda (2 * t)) ^ (m - n) * openPartFn n (2 * t) :=
        mul_le_mul hlam_mn_lb hYn_lb
          (mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (pow_nonneg hα_pos.le _)))
          (pow_nonneg hlam_2t_pos.le _)
      exact le_trans (mul_le_mul_of_nonneg_left hmul2 (by nlinarith)) hYm2t_lb1
    exact le_trans (mul_le_mul_of_nonneg_right hprod_lb
      (mul_nonneg (pow_nonneg hα_pos.le _) (sq_nonneg _))) hstep
  rw [ge_iff_le, le_div_iff₀ (sq_pos_of_pos hYm_pos)]
  exact le_trans (mul_le_mul_of_nonneg_left hYm_t_sq (by linarith)) hnum_lb

/-- Explicit uniform spectral gap lower bound `Δ_m ≥ -log(x₀) / 12 > 0` for EVERY `m ≥ 4`
    (Appendix A.3). -/
theorem openChainGap_ge_of_four_le (h : BaseTraceHyp) {m : ℕ} (hm4 : 4 ≤ m) :
    -Real.log h.x0 / 12 ≤ openChainGap m := by
  let j : ℕ := Nat.log 2 (m / 4)
  let n : ℕ := 4 * 2 ^ j
  have hm4_ne : m / 4 ≠ 0 := by omega
  have h2j_le : 2 ^ j ≤ m / 4 := Nat.pow_log_le_self 2 hm4_ne
  have hlt_2j1 : m / 4 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m / 4)
  have hnm : n ≤ m := by dsimp [n]; omega
  have hm2n : m ≤ 2 * n := by dsimp [n]; rw [pow_succ] at hlt_2j1; omega
  set t : ℝ := 3 * (n : ℝ)
  set x := h.x0 ^ (2 ^ j)
  have ht_nn : 0 ≤ t := by dsimp [t, n]; positivity
  have hx_pos : 0 < x := pow_pos h.hx0_pos _
  have hx_lt1 : x < 1 := pow_lt_one₀ h.hx0_pos.le h.hx0_lt (by positivity)
  have hF_ge := openPartFn_squaring_at_length h j hnm hm2n
  dsimp only at hF_ge
  set F := openPartFn m (2 * t) / (openPartFn m t) ^ 2
  have hF_gt : (31 / 40 : ℝ) < F := by linarith
  have hF_pos : 0 < F := by linarith
  have hexp_le := exp_neg_mul_openChainGap_le (m := m) (by omega) ht_nn
  dsimp only at hexp_le
  have hrat_lt_x : (1 - F) / F < x := by
    have h1mF : 1 - F ≤ (9 / 40 : ℝ) * x := by linarith
    have hdiv1 : (1 - F) / F ≤ ((9 / 40 : ℝ) * x) / (31 / 40) :=
      div_le_div₀ (by positivity) h1mF (by norm_num) hF_gt.le
    have h931 : ((9 / 40 : ℝ) * x) / (31 / 40) < x := by linarith
    exact lt_of_le_of_lt hdiv1 h931
  have hexp_lt : Real.exp (-t * openChainGap m) < x := lt_of_le_of_lt hexp_le hrat_lt_x
  have hlog_lt := Real.log_lt_log (Real.exp_pos _) hexp_lt
  rw [Real.log_exp] at hlog_lt
  have hlog_x : Real.log x = ((2 ^ j : ℕ) : ℝ) * Real.log h.x0 := by
    dsimp only [x]; rw [Real.log_pow]
  have ht_eq : t = 12 * ((2 ^ j : ℕ) : ℝ) := by dsimp [t, n]; push_cast; ring
  rw [hlog_x, ht_eq] at hlog_lt
  have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
  have h12_pos : (0 : ℝ) < 12 * ((2 ^ j : ℕ) : ℝ) := by positivity
  have hmul : -Real.log h.x0 * ((2 ^ j : ℕ) : ℝ) < (12 * ((2 ^ j : ℕ) : ℝ)) * openChainGap m := by
    linarith
  have hdiv : -Real.log h.x0 / 12 < openChainGap m := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 12)]
    nlinarith
  exact hdiv.le

/-- **Uniform Open-Chain Spectral Gap (Appendix A, Theorem)**:
    Under `BaseTraceHyp`, there exists a uniform constant `g > 0` such that
    `g ≤ openChainGap m` for EVERY wire length `m ≥ 1`. -/
theorem uniform_open_chain_gap (h : BaseTraceHyp) :
    ∃ g : ℝ, 0 < g ∧ ∀ m : ℕ, 1 ≤ m → g ≤ openChainGap m := by
  let g0 : ℝ := -Real.log h.x0 / 12
  have hg0_pos : 0 < g0 := by
    have hlog_neg : Real.log h.x0 < 0 := Real.log_neg h.hx0_pos h.hx0_lt
    dsimp [g0]; linarith
  have hg1 : 0 < openChainGap 1 := openChainGap_pos 1 (by omega)
  have hg2 : 0 < openChainGap 2 := openChainGap_pos 2 (by omega)
  have hg3 : 0 < openChainGap 3 := openChainGap_pos 3 (by omega)
  refine ⟨min g0 (min (openChainGap 1) (min (openChainGap 2) (openChainGap 3))), ?_, ?_⟩
  · exact lt_min hg0_pos (lt_min hg1 (lt_min hg2 hg3))
  · intro m hm
    by_cases hm4 : 4 ≤ m
    · exact le_trans (min_le_left _ _) (openChainGap_ge_of_four_le h hm4)
    · have hcases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))

end

end QMC.DiamondWires.OpenChainGap
