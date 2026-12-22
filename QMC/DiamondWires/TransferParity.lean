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
import QMC.DiamondWires.OpenChainGap
import QMC.DiamondWires.OpenChainCert
import QMC.DiamondWires.TransferBuffer
import QMC.DiamondWires.LoopExpansion

/-!
# Transfer-Matrix Parity, Rotated Transfer Matrix `M_X`, Common Odd Decay Rate `ρ`,
  and Abstract Inclusion-Exclusion Flip Engine

Formalizes Sections 4.4, 5.1, and 5.3 (`lem:move` Steps 4–5) of the paper:

1. **Section 4.4 — Parity, Axis Half-Turns & Rotated Transfer Matrix `M_X`**:
   - Half-turn parity involution `histParityMat s` and axis half-turns `histHalfTurnMat s α`,
     odd projector `oddProj s = (1 / 2) • (1 - histParityMat s)`, and free-end vector `freeEndVec s`.
   - Rotated transfer matrix `rotTransferMat s t` (inserting `LoopExpansion.cellRotX` in each cell
     trace), reality, symmetry, parity/half-turn commutation, and exact Trotter contractions &
     `s → ∞` limits for ordinary/rotated × ring/twisted-ring/open-chain traces.
   - Real-symmetric spectral rank-one & even-leading-vector theorem, including
     orthogonal-symmetry invariance (`R *ᵥ q = q` for all `histHalfTurnMat s α`) and odd-sector
     trace / Hilbert–Schmidt identities.
2. **Section 5.1 — Rotation Error & Common Exponential Rate `ρ`**:
   - Abstract rotation-error powering inequality (`tr_sub_rot_pow_le`).
   - Ring spectral gap, ground-energy asymptotic, and singlet `+1` eigenvalue of `chainGlobalRot`
     on even rings and open chains.
   - Existence of uniform constants `C_B, L_0, r_-, r_+, C_odd` and common decay rate `ρ` such that
     both `wM` and `wMX` satisfy `ρ^k e^{-C_odd √L} ≤ w_A(k) ≤ ρ^k e^{C_odd √L}` for even `k`,
     and `√(w_A(2m)) ∈ [ρ^m e^{-C_odd √L}, ρ^m e^{C_odd √L}]` for arbitrary-parity `m`.
3. **Section 5.3 — Abstract Inclusion-Exclusion Engine (`abstract_lem_move`)**:
   - First norm bound `normSqG (Γ u) ≤ |α| (1 + δ)^n`.
   - Cyclic projection-run collapse and inclusion-exclusion norm bound on `Δ_S G`.
   - Quantitative bounded-flip corollary producing `T ⊆ Fin n` with `T.card ≤ k_max` independent of `n`.
-/

namespace QMC.DiamondWires.TransferParity

open Matrix BigOperators Finset Filter Topology
open scoped Kronecker
open QMC.DiamondWires QMC.DiamondWires.OpenChainGap QMC.DiamondWires.TransferBuffer
open QMC.DiamondWires.LoopExpansion

noncomputable section

/-! ## Section 0: Unconditional Canonical `BaseTraceHyp` from `OpenChainCert` -/

/-- Unconditional `BaseTraceHyp` obtained from the kernel-checked `OpenChainCert.base_trace_inequality`. -/
def canonicalBaseTraceHyp : BaseTraceHyp where
  x0 := 999 / 1000
  hx0_pos := by norm_num
  hx0_lt := by norm_num
  hbase := by
    refine le_trans ?_ OpenChainCert.base_trace_inequality
    refine max_le ?_ (by norm_num)
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num

/-! ## Section 1: Parity, Axis Half-Turns, `rotTransferMat`, and Trotter Contractions -/

section ParityAndRotTransfer

/-- Sign factor of a single history label `a : Fin 4` under a half-turn about axis `α : Fin 3`:
    `+1` on `0` (identity) and `α + 1` (the fixed axis), `-1` on the other two axes. -/
def axisHalfTurnLabelSign (α : Fin 3) (a : Fin 4) : ℝ :=
  if a ≠ 0 ∧ a ≠ ⟨α.val + 1, by omega⟩ then -1 else 1

/-- Axis half-turn sign on a history `v : HistIdx s = Fin s → Fin 4`. -/
def histHalfTurnSign (s : ℕ) (α : Fin 3) (v : HistIdx s) : ℝ :=
  (-1 : ℝ) ^ (Finset.univ.filter fun ℓ : Fin s => v ℓ ≠ 0 ∧ v ℓ ≠ ⟨α.val + 1, by omega⟩).card

/-- Diagonal axis half-turn matrix on `HistIdx s`. -/
def histHalfTurnMat (s : ℕ) (α : Fin 3) : Matrix (HistIdx s) (HistIdx s) ℝ :=
  Matrix.diagonal (histHalfTurnSign s α)

/-- Half-turn about the `z`-axis parity sign on a history `v : HistIdx s`. -/
def histParitySign (s : ℕ) (v : HistIdx s) : ℝ :=
  (-1 : ℝ) ^ (Finset.univ.filter fun ℓ : Fin s => v ℓ = 1 ∨ v ℓ = 2).card

/-- Diagonal `z`-half-turn parity matrix `S` on `HistIdx s`. -/
def histParityMat (s : ℕ) : Matrix (HistIdx s) (HistIdx s) ℝ :=
  Matrix.diagonal (histParitySign s)

/-- Odd-parity orthogonal projector `P_- = (1 / 2) • (1 - S)` on `HistIdx s`. -/
def oddProj (s : ℕ) : Matrix (HistIdx s) (HistIdx s) ℝ :=
  (1 / 2 : ℝ) • (1 - histParityMat s)

/-- Free-end history vector `f_s : HistIdx s → ℝ` supported on the all-zero history `freeHist s`. -/
def freeEndVec (s : ℕ) : HistIdx s → ℝ :=
  fun v => if v = freeHist s then 1 else 0

lemma histHalfTurnSign_eq_prod (s : ℕ) (α : Fin 3) (v : HistIdx s) :
    histHalfTurnSign s α v = ∏ ℓ : Fin s, axisHalfTurnLabelSign α (v ℓ) := by
  unfold histHalfTurnSign axisHalfTurnLabelSign
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

lemma histHalfTurnSign_two (s : ℕ) : histHalfTurnSign s 2 = histParitySign s := by
  funext v
  unfold histHalfTurnSign histParitySign
  congr 2
  ext ℓ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  generalize v ℓ = x
  fin_cases x <;> decide

lemma histHalfTurnMat_two (s : ℕ) : histHalfTurnMat s 2 = histParityMat s := by
  unfold histHalfTurnMat histParityMat
  rw [histHalfTurnSign_two]

lemma histHalfTurnSign_sq (s : ℕ) (α : Fin 3) (v : HistIdx s) :
    histHalfTurnSign s α v * histHalfTurnSign s α v = 1 := by
  unfold histHalfTurnSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

lemma histParitySign_sq (s : ℕ) (v : HistIdx s) :
    histParitySign s v * histParitySign s v = 1 := by
  rw [← histHalfTurnSign_two]; exact histHalfTurnSign_sq s 2 v

lemma histHalfTurnMat_isSymm (s : ℕ) (α : Fin 3) : (histHalfTurnMat s α).IsSymm := by
  unfold histHalfTurnMat; exact Matrix.diagonal_transpose _

lemma histHalfTurnMat_isHermitian (s : ℕ) (α : Fin 3) : (histHalfTurnMat s α).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (histHalfTurnMat_isSymm s α).eq

lemma histHalfTurnMat_mul_self (s : ℕ) (α : Fin 3) :
    histHalfTurnMat s α * histHalfTurnMat s α = 1 := by
  unfold histHalfTurnMat
  rw [Matrix.diagonal_mul_diagonal]
  ext u v
  simp only [Matrix.diagonal_apply, Matrix.one_apply, histHalfTurnSign_sq]

lemma histParityMat_isSymm (s : ℕ) : (histParityMat s).IsSymm := by
  rw [← histHalfTurnMat_two]; exact histHalfTurnMat_isSymm s 2

lemma histParityMat_isHermitian (s : ℕ) : (histParityMat s).IsHermitian := by
  rw [← histHalfTurnMat_two]; exact histHalfTurnMat_isHermitian s 2

lemma histParityMat_mul_self (s : ℕ) : histParityMat s * histParityMat s = 1 := by
  rw [← histHalfTurnMat_two]; exact histHalfTurnMat_mul_self s 2

lemma oddProj_isSymm (s : ℕ) : (oddProj s).IsSymm := by
  unfold oddProj
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one,
    (histParityMat_isSymm s).eq]

lemma oddProj_mul_self (s : ℕ) : oddProj s * oddProj s = oddProj s := by
  unfold oddProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_sub, sub_mul, sub_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, histParityMat_mul_self]
  ext u v
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

lemma histHalfTurnMat_mulVec_freeEndVec (s : ℕ) (α : Fin 3) :
    histHalfTurnMat s α *ᵥ freeEndVec s = freeEndVec s := by
  ext v
  simp only [histHalfTurnMat, Matrix.mulVec_diagonal, freeEndVec]
  by_cases hv : v = freeHist s
  · subst hv
    have hcard : (Finset.univ.filter fun ℓ : Fin s =>
        freeHist s ℓ ≠ 0 ∧ freeHist s ℓ ≠ ⟨α.val + 1, by omega⟩).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ℓ _; simp [freeHist]
    simp [histHalfTurnSign, hcard]
  · simp [hv]

lemma histParityMat_mulVec_freeEndVec (s : ℕ) :
    histParityMat s *ᵥ freeEndVec s = freeEndVec s := by
  rw [← histHalfTurnMat_two]; exact histHalfTurnMat_mulVec_freeEndVec s 2

lemma dotProduct_freeEndVec_mulVec (s : ℕ) (A : Matrix (HistIdx s) (HistIdx s) ℝ) :
    freeEndVec s ⬝ᵥ (A *ᵥ freeEndVec s) = A (freeHist s) (freeHist s) := by
  simp only [dotProduct, mulVec, freeEndVec]
  rw [Finset.sum_eq_single (freeHist s)]
  · simp only [↓reduceIte, one_mul]
    rw [Finset.sum_eq_single (freeHist s)]
    · simp
    · intro v _ hv; simp [hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu; simp [hu]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Single-Cell Half-Turn Operators & Properties of `cellRotX` -/

/-- Spin-1 half-turn matrices about `X, Y, Z` on `Fin 3`. -/
def spin1HalfTurn : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ
  | ⟨0, _⟩ => spin1RotX
  | ⟨1, _⟩ => !![0, 0, 1; 0, -1, 0; 1, 0, 0]
  | ⟨2, _⟩ => !![-1, 0, 0; 0, 1, 0; 0, 0, -1]

/-- Single-cell half-turn involution `(2 s^α) ⊗ R_1^α ⊗ (2 s^α)` about axis `α : Fin 3`. -/
def cellHalfTurn (α : Fin 3) : Matrix CellIdx CellIdx ℂ :=
  ((2 : ℂ) • spinHalfComp α) ⊗ₖ (spin1HalfTurn α ⊗ₖ ((2 : ℂ) • spinHalfComp α))

private lemma pauliHalf_mul_self (α : Fin 3) :
    ((2 : ℂ) • spinHalfComp α) * ((2 : ℂ) • spinHalfComp α) = 1 := by
  fin_cases α <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [spinHalfComp, spinHalfX, spinHalfY, spinHalfZ, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq])

private lemma spin1HalfTurn_mul_self (α : Fin 3) :
    spin1HalfTurn α * spin1HalfTurn α = 1 := by
  fin_cases α <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [spin1HalfTurn, spin1RotX, Matrix.mul_apply, Fin.sum_univ_three])

private lemma cellHalfTurn_mul_self (α : Fin 3) :
    cellHalfTurn α * cellHalfTurn α = 1 := by
  unfold cellHalfTurn
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    pauliHalf_mul_self, spin1HalfTurn_mul_self,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one]

private lemma pauliHalf_conj_spinHalf (α β : Fin 3) :
    ((2 : ℂ) • spinHalfComp α) * spinHalfComp β * ((2 : ℂ) • spinHalfComp α) =
      (if α = β then (1 : ℂ) else -1) • spinHalfComp β := by
  fin_cases α <;> fin_cases β <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [spinHalfComp, spinHalfX, spinHalfY, spinHalfZ, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring)

private lemma spin1HalfTurn_conj_spin1 (α : Fin 3) :
    spin1HalfTurn α * spin1X * spin1HalfTurn α = (if α = 0 then (1 : ℂ) else -1) • spin1X ∧
    spin1HalfTurn α * spin1Y * spin1HalfTurn α = (if α = 1 then (1 : ℂ) else -1) • spin1Y ∧
    spin1HalfTurn α * spin1Z * spin1HalfTurn α = (if α = 2 then (1 : ℂ) else -1) • spin1Z := by
  fin_cases α <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [spin1HalfTurn, spin1RotX, spin1X, spin1Y, spin1Z, Matrix.mul_apply, Fin.sum_univ_three])

private lemma cellHalfTurn_conj_kron (α : Fin 3)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    cellHalfTurn α * (A ⊗ₖ (B ⊗ₖ C)) * cellHalfTurn α =
      (((2 : ℂ) • spinHalfComp α) * A * ((2 : ℂ) • spinHalfComp α)) ⊗ₖ
        ((spin1HalfTurn α * B * spin1HalfTurn α) ⊗ₖ
          (((2 : ℂ) • spinHalfComp α) * C * ((2 : ℂ) • spinHalfComp α))) := by
  unfold cellHalfTurn
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

private lemma cellHalfTurn_conj_cellHam (α : Fin 3) :
    cellHalfTurn α * cellHam * cellHalfTurn α = cellHam := by
  obtain ⟨hX1, hY1, hZ1⟩ := spin1HalfTurn_conj_spin1 α
  have hX2 : ((2 : ℂ) • spinHalfComp α) * spinHalfX * ((2 : ℂ) • spinHalfComp α) =
      (if α = 0 then (1 : ℂ) else -1) • spinHalfX := pauliHalf_conj_spinHalf α 0
  have hY2 : ((2 : ℂ) • spinHalfComp α) * spinHalfY * ((2 : ℂ) • spinHalfComp α) =
      (if α = 1 then (1 : ℂ) else -1) • spinHalfY := pauliHalf_conj_spinHalf α 1
  have hZ2 : ((2 : ℂ) • spinHalfComp α) * spinHalfZ * ((2 : ℂ) • spinHalfComp α) =
      (if α = 2 then (1 : ℂ) else -1) • spinHalfZ := pauliHalf_conj_spinHalf α 2
  have h1 : ((2 : ℂ) • spinHalfComp α) * (1 : Matrix (Fin 2) (Fin 2) ℂ) * ((2 : ℂ) • spinHalfComp α) = 1 := by
    rw [Matrix.mul_one, pauliHalf_mul_self]
  have hsq : ∀ c : ℂ, (c = 1 ∨ c = -1) → c * c = 1 := by rintro c (rfl | rfl) <;> norm_num
  have hterm : ∀ (c : ℂ), (c = 1 ∨ c = -1) →
      ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ),
        (c • A) ⊗ₖ ((c • B) ⊗ₖ C) = A ⊗ₖ (B ⊗ₖ C) ∧
        A ⊗ₖ ((c • B) ⊗ₖ (c • C)) = A ⊗ₖ (B ⊗ₖ C) := by
    intro c hc A B C
    constructor <;>
      (ext ⟨a, d, b⟩ ⟨a', d', b'⟩; simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul];
       have hc2 := hsq c hc; linear_combination (A a a' * B d d' * C b b') * hc2)
  have hcond : ∀ β : Fin 3, (if α = β then (1 : ℂ) else -1) = 1 ∨ (if α = β then (1 : ℂ) else -1) = -1 := by
    intro β; by_cases h : α = β <;> simp [h]
  unfold cellHam
  simp only [Matrix.mul_add, Matrix.add_mul, cellHalfTurn_conj_kron, hX1, hY1, hZ1, hX2, hY2, hZ2, h1]
  rw [(hterm _ (hcond 0) _ _ _).1, (hterm _ (hcond 1) _ _ _).1, (hterm _ (hcond 2) _ _ _).1,
    (hterm _ (hcond 0) _ _ _).2, (hterm _ (hcond 1) _ _ _).2, (hterm _ (hcond 2) _ _ _).2]

private lemma cellHalfTurn_conj_cellProp (α : Fin 3) (τ : ℝ) :
    cellHalfTurn α * cellProp τ * cellHalfTurn α = cellProp τ := by
  have hcomm : cellHalfTurn α * cellHam = cellHam * cellHalfTurn α := by
    calc cellHalfTurn α * cellHam
        = cellHalfTurn α * cellHam * (cellHalfTurn α * cellHalfTurn α) := by
            rw [cellHalfTurn_mul_self, Matrix.mul_one]
      _ = (cellHalfTurn α * cellHam * cellHalfTurn α) * cellHalfTurn α := by rw [← Matrix.mul_assoc]
      _ = cellHam * cellHalfTurn α := by rw [cellHalfTurn_conj_cellHam]
  have hc : cellHalfTurn α * cellProp τ = cellProp τ * cellHalfTurn α := by
    unfold cellProp hermExp
    exact hermFunGen_commute cellHam_isHermitian _ hcomm
  rw [hc, Matrix.mul_assoc, cellHalfTurn_mul_self, Matrix.mul_one]

private lemma cellHalfTurn_conj_leftTipOp (α β : Fin 3) :
    cellHalfTurn α * leftTipOp β * cellHalfTurn α =
      (if α = β then (1 : ℂ) else -1) • leftTipOp β := by
  have h1 : ((2 : ℂ) • spinHalfComp α) * (1 : Matrix (Fin 2) (Fin 2) ℂ) * ((2 : ℂ) • spinHalfComp α) = 1 := by
    rw [Matrix.mul_one, pauliHalf_mul_self]
  have h13 : spin1HalfTurn α * (1 : Matrix (Fin 3) (Fin 3) ℂ) * spin1HalfTurn α = 1 := by
    rw [Matrix.mul_one, spin1HalfTurn_mul_self]
  unfold leftTipOp
  rw [cellHalfTurn_conj_kron, pauliHalf_conj_spinHalf α β, h13, h1]
  ext ⟨x, d, y⟩ ⟨x', d', y'⟩
  by_cases h : α = β <;> simp [h, Matrix.kroneckerMap_apply]

private lemma cellHalfTurn_conj_rightTipOp (α β : Fin 3) :
    cellHalfTurn α * rightTipOp β * cellHalfTurn α =
      (if α = β then (1 : ℂ) else -1) • rightTipOp β := by
  have h1 : ((2 : ℂ) • spinHalfComp α) * (1 : Matrix (Fin 2) (Fin 2) ℂ) * ((2 : ℂ) • spinHalfComp α) = 1 := by
    rw [Matrix.mul_one, pauliHalf_mul_self]
  have h13 : spin1HalfTurn α * (1 : Matrix (Fin 3) (Fin 3) ℂ) * spin1HalfTurn α = 1 := by
    rw [Matrix.mul_one, spin1HalfTurn_mul_self]
  unfold rightTipOp
  rw [cellHalfTurn_conj_kron, pauliHalf_conj_spinHalf α β, h13, h1]
  ext ⟨x, d, y⟩ ⟨x', d', y'⟩
  by_cases h : α = β <;> simp [h, Matrix.kroneckerMap_apply]

private lemma cellHalfTurn_conj_leftTipA (α : Fin 3) (τ : ℝ) (a : Fin 4) :
    cellHalfTurn α * leftTipA τ a * cellHalfTurn α =
      ((axisHalfTurnLabelSign α a : ℝ) : ℂ) • leftTipA τ a := by
  fin_cases α <;> fin_cases a <;>
    simp [leftTipA, axisHalfTurnLabelSign, cellHalfTurn_mul_self, cellHalfTurn_conj_leftTipOp]

private lemma cellHalfTurn_conj_rightTipA (α : Fin 3) (τ : ℝ) (a : Fin 4) :
    cellHalfTurn α * rightTipA τ a * cellHalfTurn α =
      ((axisHalfTurnLabelSign α a : ℝ) : ℂ) • rightTipA τ a := by
  fin_cases α <;> fin_cases a <;>
    simp [rightTipA, axisHalfTurnLabelSign, cellHalfTurn_mul_self, cellHalfTurn_conj_rightTipOp]

lemma cellRotX_eq_neg_cellHalfTurn_zero : cellRotX = -(cellHalfTurn 0) := by
  unfold cellRotX cellHalfTurn spin1HalfTurn spinHalfComp spinHalfX
  ext ⟨a, d, b⟩ ⟨a', d', b'⟩
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    simp [Matrix.kroneckerMap_apply, pauli2] <;> ring_nf <;> simp [Complex.I_sq]

lemma cellRotX_mul_self : cellRotX * cellRotX = 1 := by
  rw [cellRotX_eq_neg_cellHalfTurn_zero, neg_mul_neg, cellHalfTurn_mul_self]

lemma cellRotX_isHermitian : cellRotX.IsHermitian := by
  have hpauli : (Complex.I • pauli2 0)ᴴ = -(Complex.I • pauli2 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli2]
  have h1 : spin1RotXᴴ = spin1RotX := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [spin1RotX]
  unfold cellRotX
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, hpauli, h1]
  ext ⟨a, d, b⟩ ⟨a', d', b'⟩; simp [Matrix.kroneckerMap_apply]

lemma tipSwapMat_conj_cellRotX : tipSwapMat * cellRotX * tipSwapMat = cellRotX :=
  tipSwapMat_conj_kron _ _ _

lemma cellHalfTurn_two_conj_cellRotX : cellHalfTurn 2 * cellRotX * cellHalfTurn 2 = cellRotX := by
  have hZ_X : ((2 : ℂ) • spinHalfComp 2) * (Complex.I • pauli2 0) * ((2 : ℂ) • spinHalfComp 2) =
      -(Complex.I • pauli2 0) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [spinHalfComp, spinHalfZ, pauli2, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : spin1HalfTurn 2 * spin1RotX * spin1HalfTurn 2 = spin1RotX := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [spin1HalfTurn, spin1RotX, Matrix.mul_apply, Fin.sum_univ_three]
  unfold cellRotX
  rw [cellHalfTurn_conj_kron, hZ_X, h1]
  ext ⟨a, d, b⟩ ⟨a', d', b'⟩; simp [Matrix.kroneckerMap_apply]

lemma trCellMat_conj_cellRotX :
    trCellMat * cellRotX.map (starRingEnd ℂ) * trCellMatᴴ = cellRotX := by
  have h2m : (Complex.I • pauli2 0).map (starRingEnd ℂ) = -(Complex.I • pauli2 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli2]
  have h2 : trHalfMat * (Complex.I • pauli2 0).map (starRingEnd ℂ) * trHalfMatᴴ =
      Complex.I • pauli2 0 := by
    rw [h2m]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [trHalfMat, pauli2, Matrix.mul_apply, Fin.sum_univ_two]
  have h1m : spin1RotX.map (starRingEnd ℂ) = spin1RotX := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [spin1RotX]
  have h1 : trOneMat * spin1RotX.map (starRingEnd ℂ) * trOneMatᴴ = spin1RotX := by
    rw [h1m]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [trOneMat, spin1RotX, Matrix.mul_apply, Fin.sum_univ_three]
  have hkron : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ),
      trCellMat * (A ⊗ₖ (B ⊗ₖ C)).map (starRingEnd ℂ) * trCellMatᴴ =
        (trHalfMat * A.map (starRingEnd ℂ) * trHalfMatᴴ) ⊗ₖ
          ((trOneMat * B.map (starRingEnd ℂ) * trOneMatᴴ) ⊗ₖ
            (trHalfMat * C.map (starRingEnd ℂ) * trHalfMatᴴ)) := fun A B C => by
    have hmap : (A ⊗ₖ (B ⊗ₖ C)).map (starRingEnd ℂ) =
        A.map (starRingEnd ℂ) ⊗ₖ (B.map (starRingEnd ℂ) ⊗ₖ C.map (starRingEnd ℂ)) := by
      ext ⟨a, d, b⟩ ⟨a', d', b'⟩; simp [Matrix.kroneckerMap_apply]
    rw [hmap]
    unfold trCellMat
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  unfold cellRotX
  rw [hkron, h2, h1]

/-! ### Rotated Transfer Matrix `M_X` (`rotTransferMatC`, `rotTransferMat`) -/

/-- General complex spatial transfer matrix with an inserted single-cell operator `R` at the end
    of each cell trace (`R = 1` gives `transferMatC`; `R = cellRotX` gives `rotTransferMatC`). -/
def genTransferMatC (R : Matrix CellIdx CellIdx ℂ) (s : ℕ) (t : ℝ) :
    Matrix (HistIdx s) (HistIdx s) ℂ :=
  let τ := t / (s : ℝ)
  Matrix.of fun u v =>
    (finProd (fun ℓ : Fin s => cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ)) * R).trace

lemma genTransferMatC_one (s : ℕ) (t : ℝ) : genTransferMatC 1 s t = transferMatC s t := by
  ext u v; simp [genTransferMatC, transferMatC]

/-- Complex rotated spatial transfer matrix `(T_{X,t}^{(s)})_{u,v}` with `cellRotX` inserted. -/
def rotTransferMatC (s : ℕ) (t : ℝ) : Matrix (HistIdx s) (HistIdx s) ℂ :=
  genTransferMatC cellRotX s t

/-- Real rotated spatial transfer matrix `T_{X,t}^{(s)}`. -/
def rotTransferMat (s : ℕ) (t : ℝ) : Matrix (HistIdx s) (HistIdx s) ℝ :=
  (rotTransferMatC s t).map Complex.re

private lemma map_star_mul_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma map_star_finProd_aux {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {s : ℕ} (f : Fin s → Matrix ι ι ℂ),
      (finProd f).map (starRingEnd ℂ) = finProd (fun ℓ => (f ℓ).map (starRingEnd ℂ))
  | 0, f => by
      rw [finProd_zero, finProd_zero]; ext i j; simp [Matrix.one_apply]
  | s + 1, f => by
      rw [finProd_succ, finProd_succ, map_star_mul_aux, map_star_finProd_aux (fun ℓ => f ℓ.succ)]

theorem rotTransferMatC_transpose (s : ℕ) (t : ℝ) :
    (rotTransferMatC s t)ᵀ = rotTransferMatC s t := by
  ext u v
  simp only [Matrix.transpose_apply, rotTransferMatC, genTransferMatC, Matrix.of_apply]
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
  have hprod : tipSwapMat *
      (finProd (fun ℓ => cellProp τ * leftTipA τ (v ℓ) * rightTipA τ (u ℓ)) * cellRotX) * tipSwapMat =
      finProd (fun ℓ => cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ)) * cellRotX := by
    calc tipSwapMat * (finProd (fun ℓ => cellProp τ * leftTipA τ (v ℓ) * rightTipA τ (u ℓ)) * cellRotX) * tipSwapMat
        = (tipSwapMat * finProd (fun ℓ => cellProp τ * leftTipA τ (v ℓ) * rightTipA τ (u ℓ)) * tipSwapMat) *
            (tipSwapMat * cellRotX * tipSwapMat) := by
          calc tipSwapMat * (finProd (fun ℓ => cellProp τ * leftTipA τ (v ℓ) * rightTipA τ (u ℓ)) * cellRotX) * tipSwapMat
              = tipSwapMat * finProd (fun ℓ => cellProp τ * leftTipA τ (v ℓ) * rightTipA τ (u ℓ)) *
                  1 * cellRotX * tipSwapMat := by simp [Matrix.mul_assoc]
            _ = tipSwapMat * finProd (fun ℓ => cellProp τ * leftTipA τ (v ℓ) * rightTipA τ (u ℓ)) *
                  (tipSwapMat * tipSwapMat) * cellRotX * tipSwapMat := by rw [tipSwapMat_mul_self]
            _ = _ := by simp [Matrix.mul_assoc]
      _ = finProd (fun ℓ => cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ)) * cellRotX := by
          rw [finProd_conj tipSwapMat tipSwapMat tipSwapMat_mul_self tipSwapMat_mul_self,
            finProd_congr hstep, tipSwapMat_conj_cellRotX]
  calc (finProd (fun ℓ => cellProp τ * leftTipA τ (v ℓ) * rightTipA τ (u ℓ)) * cellRotX).trace
      = (tipSwapMat * (finProd (fun ℓ => cellProp τ * leftTipA τ (v ℓ) * rightTipA τ (u ℓ)) * cellRotX) * tipSwapMat).trace := by
          symm
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, tipSwapMat_mul_self, Matrix.one_mul]
    _ = (finProd (fun ℓ => cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ)) * cellRotX).trace := by
          rw [hprod]

theorem rotTransferMatC_im_eq_zero (s : ℕ) (t : ℝ) (u v : HistIdx s) :
    (rotTransferMatC s t u v).im = 0 := by
  set τ := t / (s : ℝ)
  set P := finProd (fun ℓ : Fin s => cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ))
  have hstep : ∀ ℓ : Fin s,
      trCellMat * (cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ)).map (starRingEnd ℂ) *
        trCellMatᴴ = cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ) := fun ℓ => by
    rw [map_star_mul_aux, map_star_mul_aux]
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
    rw [map_star_finProd_aux,
      finProd_conj trCellMat trCellMatᴴ trCellMat_mul_conjTranspose trCellMat_conjTranspose_mul]
    exact finProd_congr hstep
  have hPR : trCellMat * (P * cellRotX).map (starRingEnd ℂ) * trCellMatᴴ = P * cellRotX := by
    rw [map_star_mul_aux]
    calc trCellMat * (P.map (starRingEnd ℂ) * cellRotX.map (starRingEnd ℂ)) * trCellMatᴴ
        = trCellMat * P.map (starRingEnd ℂ) * 1 * cellRotX.map (starRingEnd ℂ) * trCellMatᴴ := by
            simp [Matrix.mul_assoc]
      _ = trCellMat * P.map (starRingEnd ℂ) * (trCellMatᴴ * trCellMat) *
            cellRotX.map (starRingEnd ℂ) * trCellMatᴴ := by rw [trCellMat_conjTranspose_mul]
      _ = (trCellMat * P.map (starRingEnd ℂ) * trCellMatᴴ) *
            (trCellMat * cellRotX.map (starRingEnd ℂ) * trCellMatᴴ) := by simp [Matrix.mul_assoc]
      _ = P * cellRotX := by rw [hP, trCellMat_conj_cellRotX]
  have hconj : star (P * cellRotX).trace = (P * cellRotX).trace := by
    have htr_star : star (P * cellRotX).trace = ((P * cellRotX).map (starRingEnd ℂ)).trace := by
      simp [Matrix.trace, Matrix.diag]
    rw [htr_star]
    conv_rhs => rw [← hPR]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, trCellMat_conjTranspose_mul, Matrix.one_mul]
  have him := congrArg Complex.im hconj
  simp only [RCLike.star_def, Complex.conj_im] at him
  change (P * cellRotX).trace.im = 0
  linarith

lemma rotTransferMat_coe (s : ℕ) (t : ℝ) (u v : HistIdx s) :
    ((rotTransferMat s t u v : ℝ) : ℂ) = rotTransferMatC s t u v := by
  apply Complex.ext
  · simp [rotTransferMat]
  · simp [rotTransferMatC_im_eq_zero]

lemma rotTransferMat_isSymm (s : ℕ) (t : ℝ) : (rotTransferMat s t).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, rotTransferMat, Matrix.map_apply]
  have h := congr_fun (congr_fun (rotTransferMatC_transpose s t) u) v
  simp only [Matrix.transpose_apply] at h
  rw [h]

lemma rotTransferMat_isHermitian (s : ℕ) (t : ℝ) : (rotTransferMat s t).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (rotTransferMat_isSymm s t).eq

lemma rotTransferMat_pow_coe (s : ℕ) (t : ℝ) :
    ∀ m : ℕ, ((rotTransferMat s t) ^ m).map ((↑) : ℝ → ℂ) = (rotTransferMatC s t) ^ m
  | 0 => by ext u v; simp [Matrix.one_apply]; split_ifs <;> simp
  | m + 1 => by
    rw [pow_succ, pow_succ, ← rotTransferMat_pow_coe s t m]
    ext u v
    simp only [Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun k _ => by rw [rotTransferMat_coe]

lemma rotTransferMat_pow_apply_eq_re (s : ℕ) (t : ℝ) (m : ℕ) (u v : HistIdx s) :
    ((rotTransferMat s t) ^ m) u v = (((rotTransferMatC s t) ^ m) u v).re := by
  have h := congr_fun (congr_fun (rotTransferMat_pow_coe s t m) u) v
  simp only [Matrix.map_apply] at h
  rw [← h, Complex.ofReal_re]

lemma rotTransferMat_pow_trace_eq_re (s : ℕ) (t : ℝ) (m : ℕ) :
    ((rotTransferMat s t) ^ m).trace = (((rotTransferMatC s t) ^ m).trace).re := by
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  exact Finset.sum_congr rfl fun u _ => rotTransferMat_pow_apply_eq_re s t m u u

/-! ### Parity and Axis Half-Turn Commutation -/

private lemma finProd_smul_aux {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {s : ℕ} (c : Fin s → ℂ) (f : Fin s → Matrix ι ι ℂ),
      finProd (fun ℓ => c ℓ • f ℓ) = (∏ ℓ : Fin s, c ℓ) • finProd f
  | 0, c, f => by simp [finProd_zero]
  | s + 1, c, f => by
      rw [finProd_succ, finProd_succ, Fin.prod_univ_succ, finProd_smul_aux (fun ℓ => c ℓ.succ),
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private lemma genTransferMatC_halfTurn_conj (R : Matrix CellIdx CellIdx ℂ) (α : Fin 3)
    (hR : cellHalfTurn α * R * cellHalfTurn α = R) (s : ℕ) (t : ℝ) (u v : HistIdx s) :
    ((histHalfTurnSign s α u * histHalfTurnSign s α v : ℝ) : ℂ) * genTransferMatC R s t u v =
      genTransferMatC R s t u v := by
  set τ := t / (s : ℝ)
  have hstep : ∀ ℓ : Fin s,
      cellHalfTurn α * (cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ)) * cellHalfTurn α =
        (((axisHalfTurnLabelSign α (u ℓ) * axisHalfTurnLabelSign α (v ℓ) : ℝ) : ℂ)) •
          (cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ)) := fun ℓ => by
    have hH := cellHalfTurn_mul_self α
    calc cellHalfTurn α * (cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ)) * cellHalfTurn α
        = (cellHalfTurn α * cellProp τ * cellHalfTurn α) *
          (cellHalfTurn α * leftTipA τ (u ℓ) * cellHalfTurn α) *
          (cellHalfTurn α * rightTipA τ (v ℓ) * cellHalfTurn α) := by
            calc cellHalfTurn α * (cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ)) * cellHalfTurn α
                = cellHalfTurn α * cellProp τ * 1 * leftTipA τ (u ℓ) * 1 * rightTipA τ (v ℓ) * cellHalfTurn α := by
                    simp [Matrix.mul_assoc]
              _ = cellHalfTurn α * cellProp τ * (cellHalfTurn α * cellHalfTurn α) * leftTipA τ (u ℓ) *
                    (cellHalfTurn α * cellHalfTurn α) * rightTipA τ (v ℓ) * cellHalfTurn α := by rw [hH]
              _ = _ := by simp [Matrix.mul_assoc]
      _ = cellProp τ * (((axisHalfTurnLabelSign α (u ℓ) : ℝ) : ℂ) • leftTipA τ (u ℓ)) *
            (((axisHalfTurnLabelSign α (v ℓ) : ℝ) : ℂ) • rightTipA τ (v ℓ)) := by
            rw [cellHalfTurn_conj_cellProp, cellHalfTurn_conj_leftTipA, cellHalfTurn_conj_rightTipA]
      _ = (((axisHalfTurnLabelSign α (u ℓ) * axisHalfTurnLabelSign α (v ℓ) : ℝ) : ℂ)) •
            (cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.ofReal_mul, mul_comm]
  have hprod : cellHalfTurn α *
      (finProd (fun ℓ => cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ)) * R) * cellHalfTurn α =
      ((histHalfTurnSign s α u * histHalfTurnSign s α v : ℝ) : ℂ) •
        (finProd (fun ℓ => cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ)) * R) := by
    calc cellHalfTurn α * (finProd (fun ℓ => cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ)) * R) * cellHalfTurn α
        = (cellHalfTurn α * finProd (fun ℓ => cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ)) * cellHalfTurn α) *
            (cellHalfTurn α * R * cellHalfTurn α) := by
            calc cellHalfTurn α * (finProd (fun ℓ => cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ)) * R) * cellHalfTurn α
                = cellHalfTurn α * finProd (fun ℓ => cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ)) *
                    1 * R * cellHalfTurn α := by simp [Matrix.mul_assoc]
              _ = cellHalfTurn α * finProd (fun ℓ => cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ)) *
                    (cellHalfTurn α * cellHalfTurn α) * R * cellHalfTurn α := by rw [cellHalfTurn_mul_self]
              _ = _ := by simp [Matrix.mul_assoc]
      _ = (((∏ ℓ : Fin s, ((axisHalfTurnLabelSign α (u ℓ) * axisHalfTurnLabelSign α (v ℓ) : ℝ) : ℂ))) •
            finProd (fun ℓ => cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ))) * R := by
            rw [finProd_conj _ _ (cellHalfTurn_mul_self α) (cellHalfTurn_mul_self α),
              finProd_congr hstep, finProd_smul_aux, hR]
      _ = ((histHalfTurnSign s α u * histHalfTurnSign s α v : ℝ) : ℂ) •
            (finProd (fun ℓ => cellProp τ * leftTipA τ (u ℓ) * rightTipA τ (v ℓ)) * R) := by
            rw [Matrix.smul_mul]
            congr 1
            rw [histHalfTurnSign_eq_prod, histHalfTurnSign_eq_prod, ← Finset.prod_mul_distrib,
              Complex.ofReal_prod]
  simp only [genTransferMatC, Matrix.of_apply]
  have htr := congrArg Matrix.trace hprod
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, cellHalfTurn_mul_self, Matrix.one_mul,
    Matrix.trace_smul, smul_eq_mul] at htr
  exact htr.symm

/-- Every axis half-turn `histHalfTurnMat s α` commutes with `transferMat s t` (for all `α : Fin 3`). -/
theorem histHalfTurnMat_conj_transferMat (s : ℕ) (α : Fin 3) (t : ℝ) :
    histHalfTurnMat s α * transferMat s t * histHalfTurnMat s α = transferMat s t := by
  ext u v
  simp only [histHalfTurnMat, Matrix.diagonal_mul, Matrix.mul_diagonal, transferMat, Matrix.map_apply]
  have h := congrArg Complex.re
    (genTransferMatC_halfTurn_conj 1 α (by rw [Matrix.mul_one, cellHalfTurn_mul_self]) s t u v)
  rw [genTransferMatC_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at h
  linarith

theorem histHalfTurnMat_comm_transferMat (s : ℕ) (α : Fin 3) (t : ℝ) :
    histHalfTurnMat s α * transferMat s t = transferMat s t * histHalfTurnMat s α := by
  calc histHalfTurnMat s α * transferMat s t
      = histHalfTurnMat s α * transferMat s t * (histHalfTurnMat s α * histHalfTurnMat s α) := by
          rw [histHalfTurnMat_mul_self, Matrix.mul_one]
    _ = (histHalfTurnMat s α * transferMat s t * histHalfTurnMat s α) * histHalfTurnMat s α := by
          rw [← Matrix.mul_assoc]
    _ = transferMat s t * histHalfTurnMat s α := by rw [histHalfTurnMat_conj_transferMat]

theorem histParityMat_conj_transferMat (s : ℕ) (t : ℝ) :
    histParityMat s * transferMat s t * histParityMat s = transferMat s t := by
  rw [← histHalfTurnMat_two]; exact histHalfTurnMat_conj_transferMat s 2 t

theorem histParityMat_comm_transferMat (s : ℕ) (t : ℝ) :
    histParityMat s * transferMat s t = transferMat s t * histParityMat s := by
  rw [← histHalfTurnMat_two]; exact histHalfTurnMat_comm_transferMat s 2 t

theorem histParityMat_conj_rotTransferMat (s : ℕ) (t : ℝ) :
    histParityMat s * rotTransferMat s t * histParityMat s = rotTransferMat s t := by
  rw [← histHalfTurnMat_two]
  ext u v
  simp only [histHalfTurnMat, Matrix.diagonal_mul, Matrix.mul_diagonal, rotTransferMat, Matrix.map_apply]
  have h := congrArg Complex.re
    (genTransferMatC_halfTurn_conj cellRotX 2 cellHalfTurn_two_conj_cellRotX s t u v)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  change histHalfTurnSign s 2 u * (genTransferMatC cellRotX s t u v).re * histHalfTurnSign s 2 v =
    (genTransferMatC cellRotX s t u v).re
  linarith

theorem histParityMat_comm_rotTransferMat (s : ℕ) (t : ℝ) :
    histParityMat s * rotTransferMat s t = rotTransferMat s t * histParityMat s := by
  calc histParityMat s * rotTransferMat s t
      = histParityMat s * rotTransferMat s t * (histParityMat s * histParityMat s) := by
          rw [histParityMat_mul_self, Matrix.mul_one]
    _ = (histParityMat s * rotTransferMat s t * histParityMat s) * histParityMat s := by
          rw [← Matrix.mul_assoc]
    _ = rotTransferMat s t * histParityMat s := by rw [histParityMat_conj_rotTransferMat]

/-! ### Exact Trotter Contractions & `s → ∞` Limits for Twisted and Rotated Transfer Matrices -/

private lemma matrix_pow_apply_succ_local {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (T : Matrix ι ι R) :
    ∀ (k : ℕ) (a b : ι),
      (T ^ (k + 1)) a b =
        ∑ u : Fin k → ι, ∏ i : Fin (k + 1),
          T (if h : i.val = 0 then a else u ⟨i.val - 1, by omega⟩)
            (if h : i.val < k then u ⟨i.val, h⟩ else b)
  | 0, a, b => by
    have : Unique (Fin 0 → ι) := inferInstance
    rw [pow_one, Fintype.sum_unique]; simp
  | k + 1, a, b => by
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [matrix_pow_apply_succ_local T k]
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
        rw [dite_eq_left hik, dite_eq_left hik']; rfl
      · have hik' : ¬ (i.val + 1 < k + 1) := by omega
        rw [dite_eq_right hik, dite_eq_right hik']

private lemma matrix_diag_mul_pow_trace_succ {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (d : ι → R) (T : Matrix ι ι R) (k : ℕ) :
    (Matrix.diagonal d * T ^ (k + 1)).trace =
      ∑ u : Fin (k + 1) → ι, d (u ⟨k, Nat.lt_succ_self k⟩) *
        ∏ i : Fin (k + 1),
          T (u ⟨(i.val + k) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) (u i) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  simp_rw [matrix_pow_apply_succ_local T k]
  let e : (Fin (k + 1) → ι) ≃ ι × (Fin k → ι) :=
    { toFun := fun u => (u ⟨k, Nat.lt_succ_self k⟩, fun j => u ⟨j.val, by omega⟩)
      invFun := fun p i => if h : i.val < k then p.2 ⟨i.val, h⟩ else p.1
      left_inv := fun u => by
        funext i
        by_cases h : i.val < k
        · simp [h]
        · have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; simp; omega)
          simp [hik]
      right_inv := fun ⟨a, v⟩ => by ext <;> simp }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [e, Equiv.coe_fn_symm_mk, lt_irrefl, ↓reduceDIte]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  by_cases hi0 : i.val = 0
  · rw [dite_eq_left hi0]
    have hmod : (i.val + k) % (k + 1) = k := by rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
    simp [hmod]
  · rw [dite_eq_right hi0]
    have hmod : (i.val + k) % (k + 1) = i.val - 1 := by
      have h1 : i.val + k = (i.val - 1) + (k + 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hlt : i.val - 1 < k := by omega
    simp [hmod, hlt]

private lemma finProd_single_update_local {α : Type*} [Monoid α] {n : ℕ}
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

private lemma finProd_mul_of_comm_local {α : Type*} [Monoid α] {n : ℕ} (f g : Fin n → α)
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

private lemma open_connectors_chainKron_local (m : ℕ) (hm : 0 < m) (τ : ℝ)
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
  rw [finProd_mul_of_comm_local]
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
        rw [heq, finProd_single_update_local, dite_eq_left hi]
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
        rw [heq, finProd_single_update_local, dite_eq_right hi0]
    rw [hR, hL, rightTipA_comm_leftTipA]
  · intro j1 j2
    simp only [Function.update_apply]
    split_ifs <;> simp [rightTipA_comm_leftTipA]

private lemma ring_connectors_chainKron_local (m : ℕ) (hm : 0 < m) (τ : ℝ)
    (α : Fin m → Fin 4) :
    finProd (fun j : Fin m =>
      cellOpAt m j (rightTipA τ (α j)) *
        cellOpAt m ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩ (leftTipA τ (α j))) =
    chainKron m (fun i =>
      leftTipA τ (α ⟨(i.val + (m - 1)) % m, Nat.mod_lt _ hm⟩) * rightTipA τ (α i)) := by
  simp_rw [cellOpAt_eq_chainKron, chainKron_mul]
  rw [chainKron_finProd]
  congr 1; funext i
  rw [finProd_mul_of_comm_local]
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
      rw [heq, finProd_single_update_local]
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
      rw [heq, finProd_single_update_local]
    rw [hR, hL, rightTipA_comm_leftTipA]
  · intro j1 j2
    simp only [Function.update_apply]
    split_ifs <;> simp [rightTipA_comm_leftTipA]

private lemma chainKron_cellProp_eq_hermExp_local (m : ℕ) (τ : ℝ) :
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
    · subst hrc; rw [ite_eq_left rfl]; exact Finset.sum_congr rfl fun i _ => by simp
    · rw [ite_eq_right hrc]; symm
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
    · subst hji; simp only [Function.update_self]; exact herm_spectral_decomp cellHam_isHermitian
    · simp only [Function.update_of_ne hji, Matrix.mul_one, hU0_1]
  rw [hermExp_eq_matrix_exp]
  let Uu : (Matrix (ChainIdx m) (ChainIdx m) ℂ)ˣ := ⟨U, Uᴴ, hU1, hU2⟩
  have hscale : (-τ : ℂ) • cellSumHam m =
      (Uu : Matrix (ChainIdx m) (ChainIdx m) ℂ) *
        Matrix.diagonal (fun c => ∑ i : Fin m, ((-τ * lam (c i) : ℝ) : ℂ)) *
        (↑Uu⁻¹ : Matrix (ChainIdx m) (ChainIdx m) ℂ) := by
    rw [hH_diag, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext r c
    simp only [D, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hrc
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    · simp
  rw [hscale, Matrix.exp_units_conj, Matrix.exp_diagonal]
  have hpi_exp : ∀ (v : ChainIdx m → ℂ) (c : ChainIdx m), NormedSpace.exp v c = Complex.exp (v c) := by
    intro v c
    rw [NormedSpace.exp_eq_tsum_rat, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_rat]
    have hs : Summable (fun n : ℕ => ((Nat.factorial n : ℚ)⁻¹) • v ^ n) := by
      rw [Pi.summable]; intro k
      simpa [Pi.smul_apply, Pi.pow_apply] using (NormedSpace.expSeries_summable' (𝕂 := ℚ) (v k))
    exact (Pi.hasSum.mp hs.hasSum c).tsum_eq.symm.trans (by simp [Pi.smul_apply, Pi.pow_apply])
  have hdiag_exp : Matrix.diagonal (NormedSpace.exp fun c : ChainIdx m =>
      ∑ i : Fin m, ((-τ * lam (c i) : ℝ) : ℂ)) =
      chainKron m (fun _ => Matrix.diagonal (fun x => ((Real.exp (-τ * lam x) : ℝ) : ℂ))) := by
    ext r c
    simp only [Matrix.diagonal_apply, chainKron, Matrix.of_apply]
    by_cases hrc : r = c
    · subst hrc; rw [ite_eq_left rfl, hpi_exp, Complex.exp_sum]
      refine Finset.prod_congr rfl fun i _ => by rw [ite_eq_left rfl, Complex.ofReal_exp]
    · rw [ite_eq_right hrc]
      obtain ⟨i, hi⟩ : ∃ i : Fin m, r i ≠ c i := by
        by_contra hall; push Not at hall; exact hrc (funext hall)
      symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  change chainKron m (fun _ => cellProp τ) = U * Matrix.diagonal _ * Uᴴ
  rw [hdiag_exp]
  dsimp only [U]
  rw [chainKron_conjTranspose, chainKron_mul, chainKron_mul]; rfl

private lemma finProd_eq_list_map_prod {α : Type*} [Monoid α] :
    ∀ {n : ℕ} (f : Fin n → α), finProd f = ((List.finRange n).map f).prod
  | 0, f => by simp [finProd_zero]
  | n + 1, f => by
      rw [finProd_succ, List.finRange_succ, List.map_cons, List.prod_cons,
        List.map_map, finProd_eq_list_map_prod (fun i => f i.succ)]
      rfl

private lemma sum_twisted_connector_tipA (m : ℕ) (i j : Fin m) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ a : Fin 4, ((axisHalfTurnLabelSign 2 a : ℝ) : ℂ) •
      (cellOpAt m i (rightTipA τ a) * cellOpAt m j (leftTipA τ a)) =
    (1 : Matrix (ChainIdx m) (ChainIdx m) ℂ) - (τ : ℂ) • twistedChainConnector m i j := by
  have htw_eq : twistedChainConnector m i j =
      -(cellOpAt m i (rightTipOp 0) * cellOpAt m j (leftTipOp 0)) -
      cellOpAt m i (rightTipOp 1) * cellOpAt m j (leftTipOp 1) +
      cellOpAt m i (rightTipOp 2) * cellOpAt m j (leftTipOp 2) := by
    have hZ_conj : ∀ β : Fin 3,
        (2 • rightTipOp 2) * rightTipOp β * (2 • rightTipOp 2) =
          (if (2 : Fin 3) = β then (1 : ℂ) else -1) • rightTipOp β := fun β => by
      have h2 : (2 : ℕ) • rightTipOp 2 =
          (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ ((2 : ℂ) • spinHalfComp 2)) := by
        unfold rightTipOp
        ext ⟨a, d, b⟩ ⟨a', d', b'⟩
        simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, nsmul_eq_mul, smul_eq_mul]
        push_cast; ring
      rw [h2]
      unfold rightTipOp
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.one_mul, Matrix.one_mul, Matrix.one_mul,
        pauliHalf_conj_spinHalf 2 β]
      ext ⟨a, d, b⟩ ⟨a', d', b'⟩
      by_cases h : (2 : Fin 3) = β <;> simp [h, Matrix.kroneckerMap_apply]
    have hcomm_L : ∀ β : Fin 3,
        cellOpAt m j (leftTipOp β) * cellOpAt m i (2 • rightTipOp 2) =
          cellOpAt m i (2 • rightTipOp 2) * cellOpAt m j (leftTipOp β) := fun β => by
      by_cases hij : i = j
      · subst hij
        rw [cellOpAt_mul_same, cellOpAt_mul_same, Matrix.mul_smul, Matrix.smul_mul, rightTipOp_comm_leftTipOp]
      · exact cellOpAt_comm_ne (Ne.symm hij) _ _
    have hterm : ∀ β : Fin 3,
        cellOpAt m i (2 • rightTipOp 2) *
          (cellOpAt m i (rightTipOp β) * cellOpAt m j (leftTipOp β)) *
          cellOpAt m i (2 • rightTipOp 2) =
        (if (2 : Fin 3) = β then (1 : ℂ) else -1) •
          (cellOpAt m i (rightTipOp β) * cellOpAt m j (leftTipOp β)) := fun β => by
      calc cellOpAt m i (2 • rightTipOp 2) *
            (cellOpAt m i (rightTipOp β) * cellOpAt m j (leftTipOp β)) *
            cellOpAt m i (2 • rightTipOp 2)
          = cellOpAt m i (2 • rightTipOp 2) * cellOpAt m i (rightTipOp β) *
              (cellOpAt m j (leftTipOp β) * cellOpAt m i (2 • rightTipOp 2)) := by
              simp [Matrix.mul_assoc]
        _ = cellOpAt m i (2 • rightTipOp 2) * cellOpAt m i (rightTipOp β) *
              (cellOpAt m i (2 • rightTipOp 2) * cellOpAt m j (leftTipOp β)) := by
              rw [hcomm_L]
        _ = (cellOpAt m i (2 • rightTipOp 2) * cellOpAt m i (rightTipOp β) *
              cellOpAt m i (2 • rightTipOp 2)) * cellOpAt m j (leftTipOp β) := by
              simp [Matrix.mul_assoc]
        _ = cellOpAt m i ((2 • rightTipOp 2) * rightTipOp β * (2 • rightTipOp 2)) *
              cellOpAt m j (leftTipOp β) := by rw [cellOpAt_mul_same, cellOpAt_mul_same]
        _ = (if (2 : Fin 3) = β then (1 : ℂ) else -1) •
              (cellOpAt m i (rightTipOp β) * cellOpAt m j (leftTipOp β)) := by
              rw [hZ_conj]
              have hsm : ∀ (c : ℂ) (M : Matrix CellIdx CellIdx ℂ),
                  cellOpAt m i (c • M) = c • cellOpAt m i M := fun c M => by
                ext r c'; simp only [cellOpAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
                split_ifs <;> simp
              rw [hsm, Matrix.smul_mul]
    unfold twistedChainConnector chainConnector
    rw [Finset.mul_sum, Finset.sum_mul, Fin.sum_univ_three]
    simp only [hterm]
    norm_num
    abel
  have hsq : (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) * (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) = -(τ : ℂ) := by
    have h1 : ((Real.sqrt τ : ℝ) : ℂ) * ((Real.sqrt τ : ℝ) : ℂ) = (τ : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hτ]
    calc (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) * (Complex.I * ((Real.sqrt τ : ℝ) : ℂ))
        = (Complex.I * Complex.I) * (((Real.sqrt τ : ℝ) : ℂ) * ((Real.sqrt τ : ℝ) : ℂ)) := by ring
      _ = -(τ : ℂ) := by rw [Complex.I_mul_I, h1]; ring
  have hsm : ∀ (c : ℂ) (idx : Fin m) (M : Matrix CellIdx CellIdx ℂ),
      cellOpAt m idx (c • M) = c • cellOpAt m idx M := fun c idx M => by
    ext r c'; simp only [cellOpAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [Fin.sum_univ_four, htw_eq]
  simp only [axisHalfTurnLabelSign, rightTipA, leftTipA, cellOpAt_one, Matrix.one_mul, hsm,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  norm_num [smul_add, smul_sub, sub_eq_add_neg]
  abel

/-- Unified exact Trotter contraction for weighted traces of `genTransferMatC R`:
    covers ordinary/rotated × untwisted/twisted ring traces simultaneously! -/
theorem genTransferMatC_weighted_pow_trace (R : Matrix CellIdx CellIdx ℂ)
    (w : Fin 4 → ℂ) (s : ℕ) (m : ℕ) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    (Matrix.diagonal (fun u : HistIdx s => ∏ ℓ : Fin s, w (u ℓ)) *
      (genTransferMatC R s t) ^ m).trace =
    (chainKron m (fun _ => R) *
      (chainKron m (fun _ => cellProp (t / (s : ℝ))) *
        finProd (fun j : Fin m =>
          if j.val = m - 1 then
            ∑ a : Fin 4, w a •
              (cellOpAt m j (rightTipA (t / (s : ℝ)) a) *
                cellOpAt m ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩ (leftTipA (t / (s : ℝ)) a))
          else
            (1 : Matrix (ChainIdx m) (ChainIdx m) ℂ) -
              ((t / (s : ℝ) : ℝ) : ℂ) • chainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩)) ^ s).trace := by
  set τ : ℝ := t / (s : ℝ)
  have hτ : 0 ≤ τ := div_nonneg ht (Nat.cast_nonneg s)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  rw [matrix_diag_mul_pow_trace_succ]
  simp only [genTransferMatC, Matrix.of_apply]
  have h1 : ∀ u : Fin (k + 1) → HistIdx s,
      (∏ ℓ : Fin s, w (u ⟨k, Nat.lt_succ_self k⟩ ℓ)) *
        (∏ i : Fin (k + 1),
          (finProd (fun ℓ : Fin s =>
            cellProp τ *
              leftTipA τ (u ⟨(i.val + k) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ ℓ) *
              rightTipA τ (u i ℓ)) * R).trace) =
      (chainKron (k + 1) (fun _ => R) *
        finProd fun ℓ : Fin s =>
          w (u ⟨k, Nat.lt_succ_self k⟩ ℓ) •
            chainKron (k + 1) fun i =>
              cellProp τ *
                leftTipA τ (u ⟨(i.val + k) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ ℓ) *
                rightTipA τ (u i ℓ)).trace := by
    intro u
    set A : Fin (k + 1) → Matrix CellIdx CellIdx ℂ := fun i =>
      finProd (fun ℓ : Fin s =>
        cellProp τ *
          leftTipA τ (u ⟨(i.val + k) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ ℓ) *
          rightTipA τ (u i ℓ))
    have hprod_tr : (∏ i : Fin (k + 1), (A i * R).trace) =
        (chainKron (k + 1) A * chainKron (k + 1) (fun _ => R)).trace := by
      rw [← chainKron_trace, chainKron_mul]
    have hA_eq : chainKron (k + 1) A =
        finProd (fun ℓ : Fin s =>
          chainKron (k + 1) fun i =>
            cellProp τ *
              leftTipA τ (u ⟨(i.val + k) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ ℓ) *
              rightTipA τ (u i ℓ)) :=
      (chainKron_finProd (k + 1) _).symm
    calc (∏ ℓ : Fin s, w (u ⟨k, Nat.lt_succ_self k⟩ ℓ)) * (∏ i : Fin (k + 1), (A i * R).trace)
        = (∏ ℓ : Fin s, w (u ⟨k, Nat.lt_succ_self k⟩ ℓ)) *
            (chainKron (k + 1) (fun _ => R) * chainKron (k + 1) A).trace := by
          rw [hprod_tr, Matrix.trace_mul_comm]
      _ = (chainKron (k + 1) (fun _ => R) *
            ((∏ ℓ : Fin s, w (u ⟨k, Nat.lt_succ_self k⟩ ℓ)) • chainKron (k + 1) A)).trace := by
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      _ = _ := by rw [hA_eq, ← finProd_smul_aux]
  rw [Finset.sum_congr rfl fun u _ => h1 u]
  rw [← Matrix.trace_sum, ← Finset.mul_sum]
  congr 2
  let e : (Fin (k + 1) → Fin s → Fin 4) ≃ (Fin s → Fin (k + 1) → Fin 4) := Equiv.piComm _
  rw [← e.symm.sum_comp]
  have hflip : ∀ v : Fin s → Fin (k + 1) → Fin 4,
      (finProd fun ℓ : Fin s =>
        w (e.symm v ⟨k, Nat.lt_succ_self k⟩ ℓ) •
          chainKron (k + 1) fun i =>
            cellProp τ *
              leftTipA τ (e.symm v ⟨(i.val + k) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ ℓ) *
              rightTipA τ (e.symm v i ℓ)) =
      finProd fun ℓ : Fin s =>
        chainKron (k + 1) (fun _ => cellProp τ) *
          finProd (fun j : Fin (k + 1) =>
            (if j.val = k then w (v ℓ j) else 1) •
              (cellOpAt (k + 1) j (rightTipA τ (v ℓ j)) *
                cellOpAt (k + 1) ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
                  (leftTipA τ (v ℓ j)))) := by
    intro v
    refine finProd_congr fun ℓ => ?_
    symm
    rw [finProd_smul_aux, Matrix.mul_smul]
    have hprod_w : (∏ j : Fin (k + 1), if j.val = k then w (v ℓ j) else 1) = w (v ℓ ⟨k, Nat.lt_succ_self k⟩) := by
      rw [Finset.prod_eq_single ⟨k, Nat.lt_succ_self k⟩]
      · simp
      · intro j _ hj
        have hne : j.val ≠ k := fun h => hj (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hprod_w]
    have hconn := ring_connectors_chainKron_local (k + 1) (Nat.succ_pos k) τ (v ℓ)
    simp only [Nat.add_sub_cancel] at hconn
    rw [hconn, chainKron_mul]
    refine congrArg₂ (· • ·) rfl (congrArg (chainKron (k + 1)) (funext fun i => ?_))
    simp only [e, Equiv.piComm_symm, Equiv.piComm_apply, Matrix.mul_assoc]
  simp_rw [hflip]
  rw [sum_finProd (F := fun (_ : Fin s) (α : Fin (k + 1) → Fin 4) =>
      chainKron (k + 1) (fun _ => cellProp τ) *
        finProd (fun j : Fin (k + 1) =>
          (if j.val = k then w (α j) else 1) •
            (cellOpAt (k + 1) j (rightTipA τ (α j)) *
              cellOpAt (k + 1) ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
                (leftTipA τ (α j)))))]
  have hstep : ∀ ℓ : Fin s,
      (∑ α : Fin (k + 1) → Fin 4,
        chainKron (k + 1) (fun _ => cellProp τ) *
          finProd (fun j : Fin (k + 1) =>
            (if j.val = k then w (α j) else 1) •
              (cellOpAt (k + 1) j (rightTipA τ (α j)) *
                cellOpAt (k + 1) ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
                  (leftTipA τ (α j))))) =
      chainKron (k + 1) (fun _ => cellProp τ) *
        finProd (fun j : Fin (k + 1) =>
          if j.val = k then
            ∑ a : Fin 4, w a •
              (cellOpAt (k + 1) j (rightTipA τ a) *
                cellOpAt (k + 1) ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ (leftTipA τ a))
          else
            (1 : Matrix (ChainIdx (k + 1)) (ChainIdx (k + 1)) ℂ) -
              (τ : ℂ) • chainConnector (k + 1) j ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) := by
    intro ℓ
    rw [← Finset.mul_sum,
      sum_finProd (F := fun (j : Fin (k + 1)) (a : Fin 4) =>
        (if j.val = k then w a else 1) •
          (cellOpAt (k + 1) j (rightTipA τ a) *
            cellOpAt (k + 1) ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
              (leftTipA τ a)))]
    congr 1
    refine finProd_congr fun j => ?_
    by_cases hjk : j.val = k
    · simp only [hjk, ↓reduceIte]
    · simp only [hjk, ↓reduceIte, one_smul]
      exact sum_connector_tipA (k + 1) _ _ hτ
  rw [finProd_congr hstep, finProd_const]
  rfl

/-- Unified exact Trotter contraction for open chains with `genTransferMatC R`. -/
theorem genTransferMatC_pow_freeHist (R : Matrix CellIdx CellIdx ℂ)
    (s : ℕ) (m : ℕ) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    ((genTransferMatC R s t) ^ m) (freeHist s) (freeHist s) =
      (chainKron m (fun _ => R) * (openTrotterStep m (t / (s : ℝ))) ^ s).trace := by
  set τ := t / (s : ℝ)
  have hτ : 0 ≤ τ := div_nonneg ht (Nat.cast_nonneg s)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  rw [matrix_pow_apply_succ_local (genTransferMatC R s t) k]
  simp only [genTransferMatC, Matrix.of_apply]
  have h1 : ∀ u : Fin k → HistIdx s,
      (∏ i : Fin (k + 1),
        (finProd (fun ℓ : Fin s =>
          cellProp τ *
            leftTipA τ ((if h : i.val = 0 then freeHist s else u ⟨i.val - 1, by omega⟩) ℓ) *
            rightTipA τ ((if h : i.val < k then u ⟨i.val, h⟩ else freeHist s) ℓ)) * R).trace) =
      (chainKron (k + 1) (fun _ => R) *
        finProd fun ℓ : Fin s =>
          chainKron (k + 1) fun i =>
            cellProp τ *
              leftTipA τ (if h : i.val = 0 then 0 else u ⟨i.val - 1, by omega⟩ ℓ) *
              rightTipA τ (if h : i.val < k then u ⟨i.val, h⟩ ℓ else 0)).trace := by
    intro u
    rw [← chainKron_trace, ← chainKron_mul, ← chainKron_finProd,
      Matrix.trace_mul_comm (chainKron _ (fun _ => R))]
    refine congrArg (fun M => (M * chainKron (k + 1) (fun _ => R)).trace)
      (finProd_congr fun ℓ => congrArg (chainKron (k + 1)) (funext fun i => ?_))
    by_cases h0 : i.val = 0 <;> by_cases hk : i.val < k
    · rw [dite_eq_left h0, dite_eq_left h0, dite_eq_left hk, dite_eq_left hk]; rfl
    · rw [dite_eq_left h0, dite_eq_left h0, dite_eq_right hk, dite_eq_right hk]; rfl
    · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_left hk, dite_eq_left hk]
    · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right hk, dite_eq_right hk]; rfl
  rw [Finset.sum_congr rfl fun u _ => h1 u]
  rw [← Matrix.trace_sum, ← Finset.mul_sum]
  congr 2
  let e : (Fin k → Fin s → Fin 4) ≃ (Fin s → Fin k → Fin 4) := Equiv.piComm _
  rw [← e.symm.sum_comp]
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
    symm
    have hconn : finProd (fun j : Fin k =>
        cellOpAt (k + 1) ⟨j.val, by omega⟩ (rightTipA τ (v ℓ j)) *
          cellOpAt (k + 1) ⟨j.val + 1, by omega⟩ (leftTipA τ (v ℓ j))) =
        chainKron (k + 1) (fun i =>
          leftTipA τ (if h : i.val = 0 then 0 else v ℓ ⟨i.val - 1, by omega⟩) *
            rightTipA τ (if h : i.val < k then v ℓ ⟨i.val, h⟩ else 0)) :=
      open_connectors_chainKron_local (k + 1) (Nat.succ_pos k) τ (v ℓ)
    rw [hconn, chainKron_mul]
    exact congrArg (chainKron (k + 1)) (funext fun i => by
      simp only [e, Equiv.piComm_symm, Equiv.piComm_apply, Matrix.mul_assoc])
  simp_rw [hflip]
  rw [sum_finProd (F := fun (_ : Fin s) (α : Fin k → Fin 4) =>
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

lemma chainKron_cellRotX_eq_chainGlobalRot (m : ℕ) :
    chainKron m (fun _ => cellRotX) = chainGlobalRot m := rfl

private lemma ring_bonds_split (m : ℕ) (hm : 0 < m) :
    ringChainHam m hm = cellSumHam m +
      ((List.finRange m).map fun j : Fin m =>
        chainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩).sum := by
  have hsum : ((List.finRange m).map fun j : Fin m =>
      chainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩).sum =
      ∑ j : Fin m, chainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩ := by
    rw [Fin.sum_univ_def]
  rw [hsum]
  cases m with
  | zero => omega
  | succ k =>
    unfold ringChainHam openChainHam cellSumHam
    rw [add_assoc]; congr 1
    rw [Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) ?_
    · exact congrArg (chainConnector (k + 1) j.castSucc)
        (Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : j.val + 1 < k + 1)]))
    · exact congrArg (chainConnector (k + 1) (Fin.last k)) (Fin.ext (by simp))

private lemma twistedRing_bonds_split (m : ℕ) (hm : 0 < m) :
    twistedRingChainHam m hm = cellSumHam m +
      ((List.finRange m).map fun j : Fin m =>
        if j.val = m - 1 then
          twistedChainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩
        else
          chainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩).sum := by
  have hsum : ((List.finRange m).map fun j : Fin m =>
      if j.val = m - 1 then
        twistedChainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩
      else
        chainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩).sum =
      ∑ j : Fin m,
        if j.val = m - 1 then
          twistedChainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩
        else
          chainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩ := by
    rw [Fin.sum_univ_def]
  rw [hsum]
  cases m with
  | zero => omega
  | succ k =>
    unfold twistedRingChainHam openChainHam cellSumHam
    rw [add_assoc]; congr 1
    rw [Fin.sum_univ_castSucc]
    simp only [Nat.add_sub_cancel]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) ?_
    · have hne : j.castSucc.val ≠ k := by simp; omega
      rw [ite_eq_right hne]
      exact congrArg (chainConnector (k + 1) j.castSucc)
        (Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : j.val + 1 < k + 1)]))
    · simp only [Fin.val_last, ↓reduceIte]
      exact congrArg (twistedChainConnector (k + 1) (Fin.last k)) (Fin.ext (by simp))

private lemma open_bonds_split (m : ℕ) :
    openChainHam m = cellSumHam m +
      ((List.finRange (m - 1)).map fun j : Fin (m - 1) =>
        chainConnector m ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩).sum := by
  have hsum : ((List.finRange (m - 1)).map fun j : Fin (m - 1) =>
      chainConnector m ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩).sum =
      ∑ j : Fin (m - 1), chainConnector m ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ := by
    rw [Fin.sum_univ_def]
  rw [hsum]; rfl

/-- **Trotter Limit (Twisted Ring)**: `Tr(S · (T_t^{(s)})^m) → Ẑ_m(t)` as `s → ∞`. -/
theorem tendsto_histParityMat_mul_transferMat_pow_trace (m : ℕ) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s : ℕ => (histParityMat s * (transferMat s t) ^ m).trace)
      atTop (nhds (twistedRingPartFn m hm t)) := by
  let Bs : List (Matrix (ChainIdx m) (ChainIdx m) ℂ) :=
    (List.finRange m).map fun j : Fin m =>
      if j.val = m - 1 then twistedChainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩
      else chainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩
  have hlimC := tendsto_trotter_list_mul_trace (cellSumHam_isHermitian m) Bs
    (twistedRingChainHam_isHermitian m hm) (twistedRing_bonds_split m hm) 1 ht
  have hlimR := Complex.continuous_re.continuousAt.tendsto.comp hlimC
  have hlim_val : ((1 * hermExp (twistedRingChainHam_isHermitian m hm) t).trace).re =
      twistedRingPartFn m hm t := by
    rw [Matrix.one_mul, ← partFn_eq_trace_re]; rfl
  rw [hlim_val] at hlimR
  refine hlimR.congr fun s => ?_
  dsimp only [Function.comp_apply]
  have hτ : 0 ≤ t / (s : ℝ) := div_nonneg ht (Nat.cast_nonneg s)
  have htr : ((histParityMat s * (transferMat s t) ^ m).trace : ℝ) =
      ((Matrix.diagonal (fun u : HistIdx s => ∏ ℓ : Fin s, ((axisHalfTurnLabelSign 2 (u ℓ) : ℝ) : ℂ)) *
        (genTransferMatC 1 s t) ^ m).trace).re := by
    rw [genTransferMatC_one]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, histParityMat,
      ← histHalfTurnSign_two, histHalfTurnSign_eq_prod, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Complex.ofReal_prod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, transferMat_pow_apply_eq_re]
  rw [htr, genTransferMatC_weighted_pow_trace 1 (fun a => ((axisHalfTurnLabelSign 2 a : ℝ) : ℂ)) s m hm ht,
    chainKron_one, Matrix.one_mul,
    Matrix.one_mul, chainKron_cellProp_eq_hermExp_local, finProd_eq_list_map_prod]
  refine congrArg (fun L : List (Matrix (ChainIdx m) (ChainIdx m) ℂ) =>
    (((hermExp (cellSumHam_isHermitian m) (t / (s : ℝ)) * L.prod) ^ s).trace).re) ?_
  dsimp only [Bs]
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  change (1 - ((t / (s : ℝ) : ℝ) : ℂ) •
      (if j.val = m - 1 then twistedChainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩
        else chainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩)) = _
  by_cases hj : j.val = m - 1
  · simp only [hj, ↓reduceIte]
    exact (sum_twisted_connector_tipA m j _ hτ).symm
  · simp only [hj, ↓reduceIte]

/-- **Trotter Limit (Rotated Ring)**:
    `Tr((T_{X,t}^{(s)})^m) → Re Tr(U_X · exp(-t B_m^ring))` as `s → ∞`. -/
theorem tendsto_rotTransferMat_pow_trace (m : ℕ) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s : ℕ => ((rotTransferMat s t) ^ m).trace)
      atTop (nhds ((chainGlobalRot m * NormedSpace.exp (((-t : ℝ) : ℂ) • ringChainHam m hm)).trace.re)) := by
  let Bs : List (Matrix (ChainIdx m) (ChainIdx m) ℂ) :=
    (List.finRange m).map fun j : Fin m =>
      chainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩
  have hlimC := tendsto_trotter_list_mul_trace (cellSumHam_isHermitian m) Bs
    (ringChainHam_isHermitian m hm) (ring_bonds_split m hm) (chainGlobalRot m) ht
  have hlimR := Complex.continuous_re.continuousAt.tendsto.comp hlimC
  rw [hermExp_eq_matrix_exp (ringChainHam_isHermitian m hm) t, ← Complex.ofReal_neg] at hlimR
  refine hlimR.congr fun s => ?_
  dsimp only [Function.comp_apply]
  have hτ : 0 ≤ t / (s : ℝ) := div_nonneg ht (Nat.cast_nonneg s)
  have htr : ((rotTransferMat s t) ^ m).trace =
      ((Matrix.diagonal (fun u : HistIdx s => ∏ ℓ : Fin s, (1 : ℂ)) *
        (genTransferMatC cellRotX s t) ^ m).trace).re := by
    rw [rotTransferMat_pow_trace_eq_re]
    have h1 : Matrix.diagonal (fun _ : HistIdx s => ∏ _ : Fin s, (1 : ℂ)) = 1 := by
      simp [Matrix.diagonal_one]
    rw [h1, Matrix.one_mul]; rfl
  rw [htr, genTransferMatC_weighted_pow_trace cellRotX (fun _ => (1 : ℂ)) s m hm ht,
    chainKron_cellRotX_eq_chainGlobalRot, chainKron_cellProp_eq_hermExp_local,
    finProd_eq_list_map_prod]
  refine congrArg (fun L : List (Matrix (ChainIdx m) (ChainIdx m) ℂ) =>
    ((chainGlobalRot m * (hermExp (cellSumHam_isHermitian m) (t / (s : ℝ)) * L.prod) ^ s).trace).re) ?_
  dsimp only [Bs]
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  change (1 - ((t / (s : ℝ) : ℝ) : ℂ) •
      chainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩) = _
  by_cases hj : j.val = m - 1
  · simp only [hj, ↓reduceIte, one_smul]
    exact (sum_connector_tipA m j _ hτ).symm
  · simp only [hj, ↓reduceIte]

/-- **Trotter Limit (Twisted Rotated Ring)**:
    `Tr(S · (T_{X,t}^{(s)})^m) → Re Tr(U_X · exp(-t B_m^{ring, twist}))` as `s → ∞`. -/
theorem tendsto_histParityMat_mul_rotTransferMat_pow_trace (m : ℕ) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s : ℕ => (histParityMat s * (rotTransferMat s t) ^ m).trace)
      atTop (nhds ((chainGlobalRot m * NormedSpace.exp (((-t : ℝ) : ℂ) • twistedRingChainHam m hm)).trace.re)) := by
  let Bs : List (Matrix (ChainIdx m) (ChainIdx m) ℂ) :=
    (List.finRange m).map fun j : Fin m =>
      if j.val = m - 1 then twistedChainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩
      else chainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩
  have hlimC := tendsto_trotter_list_mul_trace (cellSumHam_isHermitian m) Bs
    (twistedRingChainHam_isHermitian m hm) (twistedRing_bonds_split m hm) (chainGlobalRot m) ht
  have hlimR := Complex.continuous_re.continuousAt.tendsto.comp hlimC
  rw [hermExp_eq_matrix_exp (twistedRingChainHam_isHermitian m hm) t, ← Complex.ofReal_neg] at hlimR
  refine hlimR.congr fun s => ?_
  dsimp only [Function.comp_apply]
  have hτ : 0 ≤ t / (s : ℝ) := div_nonneg ht (Nat.cast_nonneg s)
  have htr : ((histParityMat s * (rotTransferMat s t) ^ m).trace : ℝ) =
      ((Matrix.diagonal (fun u : HistIdx s => ∏ ℓ : Fin s, ((axisHalfTurnLabelSign 2 (u ℓ) : ℝ) : ℂ)) *
        (genTransferMatC cellRotX s t) ^ m).trace).re := by
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, histParityMat,
      ← histHalfTurnSign_two, histHalfTurnSign_eq_prod, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Complex.ofReal_prod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, rotTransferMat_pow_apply_eq_re]; rfl
  rw [htr, genTransferMatC_weighted_pow_trace cellRotX (fun a => ((axisHalfTurnLabelSign 2 a : ℝ) : ℂ)) s m hm ht,
    chainKron_cellRotX_eq_chainGlobalRot, chainKron_cellProp_eq_hermExp_local,
    finProd_eq_list_map_prod]
  refine congrArg (fun L : List (Matrix (ChainIdx m) (ChainIdx m) ℂ) =>
    ((chainGlobalRot m * (hermExp (cellSumHam_isHermitian m) (t / (s : ℝ)) * L.prod) ^ s).trace).re) ?_
  dsimp only [Bs]
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  change (1 - ((t / (s : ℝ) : ℝ) : ℂ) •
      (if j.val = m - 1 then twistedChainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩
        else chainConnector m j ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩)) = _
  by_cases hj : j.val = m - 1
  · simp only [hj, ↓reduceIte]
    exact (sum_twisted_connector_tipA m j _ hτ).symm
  · simp only [hj, ↓reduceIte]

/-- **Trotter Limit (Open Chain with `freeEndVec`)**:
    `f_s^T (T_t^{(s)})^m f_s → Y_m(t)` as `s → ∞`. -/
theorem tendsto_freeEndVec_transferMat_pow (m : ℕ) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s : ℕ => freeEndVec s ⬝ᵥ ((transferMat s t) ^ m *ᵥ freeEndVec s))
      atTop (nhds (openPartFn m t)) := by
  simp_rw [dotProduct_freeEndVec_mulVec]
  exact tendsto_transferMat_pow_freeHist m hm ht

/-- **Trotter Limit (Rotated Open Chain with `freeEndVec`)**:
    `f_s^T (T_{X,t}^{(s)})^m f_s → Re Tr(U_X · exp(-t B_m))` as `s → ∞`. -/
theorem tendsto_freeEndVec_rotTransferMat_pow (m : ℕ) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s : ℕ => freeEndVec s ⬝ᵥ ((rotTransferMat s t) ^ m *ᵥ freeEndVec s))
      atTop (nhds ((chainGlobalRot m * NormedSpace.exp (((-t : ℝ) : ℂ) • openChainHam m)).trace.re)) := by
  let Bs : List (Matrix (ChainIdx m) (ChainIdx m) ℂ) :=
    (List.finRange (m - 1)).map fun j : Fin (m - 1) =>
      chainConnector m ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩
  have hlimC := tendsto_trotter_list_mul_trace (cellSumHam_isHermitian m) Bs
    (openChainHam_isHermitian m) (open_bonds_split m) (chainGlobalRot m) ht
  have hlimR := Complex.continuous_re.continuousAt.tendsto.comp hlimC
  rw [hermExp_eq_matrix_exp (openChainHam_isHermitian m) t, ← Complex.ofReal_neg] at hlimR
  refine hlimR.congr fun s => ?_
  dsimp only [Function.comp_apply]
  rw [dotProduct_freeEndVec_mulVec, rotTransferMat_pow_apply_eq_re]
  change ((chainGlobalRot m * _).trace).re = (((genTransferMatC cellRotX s t) ^ m) (freeHist s) (freeHist s)).re
  rw [genTransferMatC_pow_freeHist cellRotX s m hm ht, chainKron_cellRotX_eq_chainGlobalRot]
  unfold openTrotterStep
  rw [chainKron_cellProp_eq_hermExp_local, finProd_eq_list_map_prod]
  dsimp only [Bs]; rw [List.map_map]; rfl

end ParityAndRotTransfer

/-! ## Section 2: Section 4.4 Spectral Rank-One, Even Leading Vector & Odd-Sector Identities -/

section RealSymmSpectral

/-- Real rank-one outer product `u v^T`. -/
def outerR {ι : Type*} (u v : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => u i * v j

/-- Trace norm of a real matrix (via embedding into `ℂ`). -/
def traceNormR {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : ℝ :=
  traceNorm (A.map ((↑) : ℝ → ℂ))

/-- Squared Hilbert–Schmidt (Frobenius) norm of a real matrix. -/
def hsNormSqR {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, (A i j) ^ 2

lemma hsNormSqR_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : 0 ≤ hsNormSqR A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma hsNormSqR_eq_trace_transpose_mul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    hsNormSqR A = (Aᵀ * A).trace := by
  unfold hsNormSqR
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _

lemma real_herm_eigUnitary_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℝ) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 ∧
    (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * (hA.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
  have h1 : (hA.eigenvectorUnitary : Matrix ι ι ℝ) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ = 1 :=
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have h2 : (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ * (hA.eigenvectorUnitary : Matrix ι ι ℝ) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h2
  exact ⟨h1, h2⟩

lemma real_herm_spectral_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h
  simpa using h

lemma real_herm_pow_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∀ m : ℕ,
      A ^ m = (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal (fun i => (hA.eigenvalues i) ^ m) *
        (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ
  | 0 => by
      obtain ⟨hU1, _⟩ := real_herm_eigUnitary_mul_transpose hA
      simp [pow_zero, Matrix.diagonal_one, hU1]
  | m + 1 => by
      obtain ⟨_, hU2⟩ := real_herm_eigUnitary_mul_transpose hA
      set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
      rw [pow_succ, real_herm_pow_spectral hA m]
      conv_lhs => arg 2; rw [real_herm_spectral_decomp hA]
      calc U * Matrix.diagonal (fun i => hA.eigenvalues i ^ m) * Uᵀ *
            (U * Matrix.diagonal hA.eigenvalues * Uᵀ)
          = U * (Matrix.diagonal (fun i => hA.eigenvalues i ^ m) * (Uᵀ * U) *
              Matrix.diagonal hA.eigenvalues) * Uᵀ := by simp [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => hA.eigenvalues i ^ m) *
              Matrix.diagonal hA.eigenvalues) * Uᵀ := by rw [hU2, Matrix.mul_one]
        _ = U * Matrix.diagonal (fun i => hA.eigenvalues i ^ (m + 1)) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              rfl

lemma real_herm_pow_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (m : ℕ) :
    (A ^ m).trace = ∑ i : ι, (hA.eigenvalues i) ^ m := by
  obtain ⟨_, hU2⟩ := real_herm_eigUnitary_mul_transpose hA
  rw [real_herm_pow_spectral hA m, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag]

lemma real_herm_pow_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (m : ℕ) (f : ι → ℝ) :
    f ⬝ᵥ (A ^ m *ᵥ f) =
      ∑ i : ι, (hA.eigenvalues i) ^ m *
        (((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ f) i) ^ 2 := by
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  rw [real_herm_pow_spectral hA m]
  have hact : (U * Matrix.diagonal (fun i => hA.eigenvalues i ^ m) * Uᵀ) *ᵥ f =
      U *ᵥ (Matrix.diagonal (fun i => hA.eigenvalues i ^ m) *ᵥ (Uᵀ *ᵥ f)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hact, Matrix.dotProduct_mulVec]
  have hvec : f ᵥ* U = Uᵀ *ᵥ f := by
    ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [hvec]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma traceNormR_orth_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1) (d : ι → ℝ) :
    traceNormR (U * Matrix.diagonal d * Uᵀ) = ∑ i : ι, |d i| := by
  set Uc : Matrix ι ι ℂ := U.map ((↑) : ℝ → ℂ)
  have hUc_conj : Ucᴴ = Uᵀ.map ((↑) : ℝ → ℂ) := by
    ext i j; simp [Uc]
  have hmap_mul : ∀ X Y : Matrix ι ι ℝ,
      (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) := fun X Y => by
    ext i j; simp [Matrix.mul_apply]
  have hUc1 : Uc * Ucᴴ = 1 := by
    rw [hUc_conj, ← hmap_mul, hU1]; ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  have hUc2 : Ucᴴ * Uc = 1 := by
    rw [hUc_conj, ← hmap_mul, hU2]; ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  have hdiag : (Matrix.diagonal d).map ((↑) : ℝ → ℂ) = Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) := by
    ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp
  unfold traceNormR
  rw [hmap_mul, hmap_mul, ← hUc_conj, hdiag]
  exact traceNorm_unitary_diag hUc1 hUc2 d

lemma abs_trace_orth_mul_le_traceNormR {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R B : Matrix ι ι ℝ} (hR : Rᵀ * R = 1) (hB : B.IsHermitian) :
    |(R * B).trace| ≤ traceNormR B := by
  set Rc : Matrix ι ι ℂ := R.map ((↑) : ℝ → ℂ)
  set Bc : Matrix ι ι ℂ := B.map ((↑) : ℝ → ℂ)
  have hRc_unit : Rcᴴ * Rc = 1 := by
    ext i j
    have h := congr_fun (congr_fun hR i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Matrix.one_apply, Rc, RCLike.star_def, Complex.conj_ofReal]
    simp_rw [← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum, h]
    split_ifs <;> simp
  have hRc_op : opNormBoundGen Rc 1 := ⟨by norm_num, fun v => by
    rw [normSq_unitary_mulVec hRc_unit v]; simp⟩
  have hBc_herm : Bc.IsHermitian := by
    ext i j
    have h := congr_fun (congr_fun hB.eq i) j
    simpa [Bc, Matrix.conjTranspose_apply] using congrArg ((↑) : ℝ → ℂ) h
  have htr : ((R * B).trace : ℂ) = (Rc * Bc).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Rc, Bc, Matrix.map_apply,
      Complex.ofReal_sum, Complex.ofReal_mul]
  calc |(R * B).trace|
      = ‖((R * B).trace : ℂ)‖ := (Complex.norm_real _).symm
    _ = ‖(Rc * Bc).trace‖ := by rw [htr]
    _ = ‖(Bc * Rc).trace‖ := by rw [Matrix.trace_mul_comm]
    _ ≤ traceNorm Bc * 1 := norm_trace_mul_le_traceNorm_herm hBc_herm hRc_op
    _ = traceNormR B := by rw [mul_one]; rfl

/-- Standalone simple-eigenvalue orthogonal-symmetry invariance lemma:
    if `q` is a unit eigenvector of a real symmetric matrix `A` for a simple eigenvalue `λ₀`,
    then every orthogonal matrix `R` commuting with `A` maps `q` to `± q`; if additionally
    `R *ᵥ f = f` and `q ⬝ᵥ f > 0`, then `R *ᵥ q = q`. -/
theorem symm_simple_eig_orth_invariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {i₀ : ι}
    (hsimple : ∀ i : ι, i ≠ i₀ → hA.eigenvalues i ≠ hA.eigenvalues i₀)
    {q : ι → ℝ} (hq_norm : q ⬝ᵥ q = 1) (hq_eig : A *ᵥ q = hA.eigenvalues i₀ • q)
    {R : Matrix ι ι ℝ} (hR_orth : Rᵀ * R = 1) (hR_comm : R * A = A * R) :
    (R *ᵥ q = q ∨ R *ᵥ q = -q) ∧
    (∀ f : ι → ℝ, R *ᵥ f = f → 0 < q ⬝ᵥ f → R *ᵥ q = q) := by
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  obtain ⟨hU1, hU2⟩ := real_herm_eigUnitary_mul_transpose hA
  have hchar : ∀ w : ι → ℝ, A *ᵥ w = hA.eigenvalues i₀ • w →
      ∃ α : ℝ, w = α • (fun r => U r i₀) := by
    intro w hw
    let c : ι → ℝ := Uᵀ *ᵥ w
    have hDc : Matrix.diagonal hA.eigenvalues *ᵥ c = hA.eigenvalues i₀ • c := by
      have h1 : Uᵀ *ᵥ (A *ᵥ w) = Uᵀ *ᵥ (hA.eigenvalues i₀ • w) := congrArg (Uᵀ *ᵥ ·) hw
      have hLHS : Uᵀ *ᵥ (A *ᵥ w) = Matrix.diagonal hA.eigenvalues *ᵥ c := by
        conv_lhs => rw [real_herm_spectral_decomp hA]
        change Uᵀ *ᵥ ((U * Matrix.diagonal hA.eigenvalues * Uᵀ) *ᵥ w) = _
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU2, Matrix.one_mul,
          ← Matrix.mulVec_mulVec]
      rw [hLHS, Matrix.mulVec_smul] at h1
      exact h1
    have hc_zero : ∀ i : ι, i ≠ i₀ → c i = 0 := fun i hi => by
      have hi_eq := congr_fun hDc i
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi_eq
      have hsub : (hA.eigenvalues i - hA.eigenvalues i₀) * c i = 0 := by linarith
      rcases mul_eq_zero.mp hsub with hne | h0
      · exact absurd (sub_eq_zero.mp hne) (hsimple i hi)
      · exact h0
    refine ⟨c i₀, ?_⟩
    have hw_eq : w = U *ᵥ c := by
      dsimp only [c]; rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
    rw [hw_eq]
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i₀]
    · ring
    · intro i _ hi; rw [hc_zero i hi, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨αq, hq_eq⟩ := hchar q hq_eig
  have hRq_eig : A *ᵥ (R *ᵥ q) = hA.eigenvalues i₀ • (R *ᵥ q) := by
    rw [Matrix.mulVec_mulVec, ← hR_comm, ← Matrix.mulVec_mulVec, hq_eig, Matrix.mulVec_smul]
  obtain ⟨αr, hRq_eq⟩ := hchar (R *ᵥ q) hRq_eig
  have hαq_ne : αq ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hq_eq; simp [hq_eq] at hq_norm
  let β : ℝ := αr / αq
  have hRq_β : R *ᵥ q = β • q := by
    rw [hRq_eq, hq_eq, smul_smul]; congr 1; dsimp [β]; field_simp [hαq_ne]
  have hnorm_R : (R *ᵥ q) ⬝ᵥ (R *ᵥ q) = q ⬝ᵥ q := by
    have h1 : ∀ u v : ι → ℝ, (R *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Rᵀ *ᵥ v) := fun u v => by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, Matrix.mulVec_mulVec, hR_orth, Matrix.one_mulVec]
  have hβ2 : β ^ 2 = 1 := by
    have h := hnorm_R
    rw [hRq_β, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hq_norm] at h
    nlinarith
  have hβ_pm : β = 1 ∨ β = -1 := sq_eq_one_iff.mp hβ2
  have hpm : R *ᵥ q = q ∨ R *ᵥ q = -q := by
    rcases hβ_pm with h1 | h1
    · left; rw [hRq_β, h1, one_smul]
    · right; rw [hRq_β, h1, neg_one_smul]
  refine ⟨hpm, fun f hRf hqf => ?_⟩
  have hdot : (R *ᵥ q) ⬝ᵥ (R *ᵥ f) = q ⬝ᵥ f := by
    have h1 : ∀ u v : ι → ℝ, (R *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Rᵀ *ᵥ v) := fun u v => by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, Matrix.mulVec_mulVec, hR_orth, Matrix.one_mulVec]
  rcases hpm with hpos | hneg
  · exact hpos
  · rw [hneg, hRf, neg_dotProduct] at hdot
    linarith

/-- **Section 4.4 Spectral Rank-One & Even Leading Vector Theorem**:
    If a real symmetric matrix `A` has `Tr(A^k), Tr(A^{2k}), c^2 f^T A^k f, c^2 f^T A^{2k} f`
    within `ε ≤ 1/16` of `1` for an even `k ≥ 2`, then `A` has a strictly simple leading
    eigenvalue `λ_{i₀}` with unit eigenvector `q` (`q ⬝ᵥ f > 0`) such that:
    - `traceNormR (A^k - outerR q q) ≤ 5 ε`,
    - `‖c • (A^k *ᵥ f) - q‖_2 ≤ 6 ε`,
    - every orthogonal symmetry `R` commuting with `A` and fixing `f` fixes `q` (`R *ᵥ q = q`),
    - every symmetric involution `S` commuting with `A` and fixing `f` satisfies `|Tr(S A^k) - 1| ≤ 5 ε`. -/
theorem symm_even_pow_rankOne_and_even_vec {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {f : ι → ℝ} {c : ℝ} (hc : 0 < c)
    {k : ℕ} (hk_pos : 0 < k) (hk_even : Even k)
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 16)
    (hTk : |(A ^ k).trace - 1| ≤ ε)
    (hT2k : |(A ^ (2 * k)).trace - 1| ≤ ε)
    (hfk : |c ^ 2 * (f ⬝ᵥ (A ^ k *ᵥ f)) - 1| ≤ ε)
    (hf2k : |c ^ 2 * (f ⬝ᵥ (A ^ (2 * k) *ᵥ f)) - 1| ≤ ε) :
    ∃ (i₀ : ι) (q : ι → ℝ),
      q ⬝ᵥ q = 1 ∧
      A *ᵥ q = hA.eigenvalues i₀ • q ∧
      0 < q ⬝ᵥ f ∧
      |hA.eigenvalues i₀ ^ k - 1| ≤ 2 * ε ∧
      (∑ i ∈ Finset.univ.erase i₀, |hA.eigenvalues i| ^ k ≤ 3 * ε) ∧
      (∀ i : ι, i ≠ i₀ → |hA.eigenvalues i| < |hA.eigenvalues i₀|) ∧
      traceNormR (A ^ k - outerR q q) ≤ 5 * ε ∧
      Real.sqrt ((c • (A ^ k *ᵥ f) - q) ⬝ᵥ (c • (A ^ k *ᵥ f) - q)) ≤ 6 * ε ∧
      (∀ R : Matrix ι ι ℝ, Rᵀ * R = 1 → R * A = A * R → R *ᵥ f = f → R *ᵥ q = q) ∧
      (∀ S : Matrix ι ι ℝ, S.IsSymm → S * S = 1 → S * A = A * S → S *ᵥ f = f →
        |(S * A ^ k).trace - 1| ≤ 5 * ε) := by
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  obtain ⟨hU1, hU2⟩ := real_herm_eigUnitary_mul_transpose hA
  let μ : ι → ℝ := fun i => (hA.eigenvalues i) ^ k
  have hμ_eq_abs : ∀ i : ι, μ i = |hA.eigenvalues i| ^ k := fun i => by
    obtain ⟨m, rfl⟩ := hk_even
    dsimp only [μ]
    rw [← two_mul, pow_mul, pow_mul, sq_abs]
  have hμ_nn : ∀ i : ι, 0 ≤ μ i := fun i => by rw [hμ_eq_abs]; positivity
  have hT1_eq : (A ^ k).trace = ∑ i : ι, μ i := real_herm_pow_trace hA k
  have hT2_eq : (A ^ (2 * k)).trace = ∑ i : ι, (μ i) ^ 2 := by
    rw [real_herm_pow_trace hA (2 * k)]
    refine Finset.sum_congr rfl fun i _ => by dsimp [μ]; rw [mul_comm, pow_mul]
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ μ Finset.univ_nonempty
  set M : ℝ := μ i₀
  have hT1_lo : 1 - ε ≤ ∑ i : ι, μ i := by linarith [(abs_le.mp hTk).1, hT1_eq]
  have hT1_hi : ∑ i : ι, μ i ≤ 1 + ε := by linarith [(abs_le.mp hTk).2, hT1_eq]
  have hT2_lo : 1 - ε ≤ ∑ i : ι, (μ i) ^ 2 := by linarith [(abs_le.mp hT2k).1, hT2_eq]
  have hT2_le_MT1 : ∑ i : ι, (μ i) ^ 2 ≤ M * ∑ i : ι, μ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hi₀_max i (Finset.mem_univ i)) (hμ_nn i)
  have hM_lo : 1 - 2 * ε ≤ M := by nlinarith
  have hM_hi : M ≤ 1 + ε :=
    le_trans (Finset.single_le_sum (fun i _ => hμ_nn i) (Finset.mem_univ i₀)) hT1_hi
  have hM_pos : 0 < M := by linarith
  have hM_abs : |M - 1| ≤ 2 * ε := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrest_sum : ∑ i ∈ Finset.univ.erase i₀, μ i ≤ 3 * ε := by
    have hsplit := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ i₀)
    linarith
  have hrest_abs : ∑ i ∈ Finset.univ.erase i₀, |hA.eigenvalues i| ^ k ≤ 3 * ε := by
    simpa [hμ_eq_abs] using hrest_sum
  have hμ_other_le : ∀ i : ι, i ≠ i₀ → μ i ≤ 3 * ε := fun i hi =>
    le_trans (Finset.single_le_sum (fun j _ => hμ_nn j) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))
      hrest_sum
  have hstrict : ∀ i : ι, i ≠ i₀ → |hA.eigenvalues i| < |hA.eigenvalues i₀| := by
    intro i hi
    have hlt_pow : |hA.eigenvalues i| ^ k < |hA.eigenvalues i₀| ^ k := by
      rw [← hμ_eq_abs, ← hμ_eq_abs]
      have h1 := hμ_other_le i hi
      linarith
    by_contra hge
    push Not at hge
    have hle_pow : |hA.eigenvalues i₀| ^ k ≤ |hA.eigenvalues i| ^ k :=
      pow_le_pow_left₀ (abs_nonneg _) hge k
    linarith
  -- Construct unit eigenvector `q` with `q ⬝ᵥ f ≥ 0`
  let e0 : ι → ℝ := fun r => U r i₀
  let sgn : ℝ := if 0 ≤ e0 ⬝ᵥ f then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  let q : ι → ℝ := sgn • e0
  have he0_norm : e0 ⬝ᵥ e0 = 1 := by
    have h := congr_fun (congr_fun hU2 i₀) i₀
    change (Uᵀ * U) i₀ i₀ = (1 : Matrix ι ι ℝ) i₀ i₀ at h
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
      dotProduct, e0] using h
  have hq_norm : q ⬝ᵥ q = 1 := by
    dsimp [q]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, he0_norm]
    linarith [hsgn_sq]
  have hU_e0 : Uᵀ *ᵥ e0 = Pi.single i₀ 1 := by
    ext i
    have h := congr_fun (congr_fun hU2 i) i₀
    change (Uᵀ * U) i i₀ = (1 : Matrix ι ι ℝ) i i₀ at h
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, e0,
      Matrix.one_apply, Pi.single_apply] using h
  have he0_eig : A *ᵥ e0 = hA.eigenvalues i₀ • e0 := by
    conv_lhs => rw [real_herm_spectral_decomp hA]
    change (U * Matrix.diagonal hA.eigenvalues * Uᵀ) *ᵥ e0 = hA.eigenvalues i₀ • e0
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_e0]
    have hD : Matrix.diagonal hA.eigenvalues *ᵥ Pi.single i₀ 1 =
        hA.eigenvalues i₀ • Pi.single i₀ 1 := by
      ext i; by_cases hi : i = i₀ <;> simp [Matrix.mulVec_diagonal, hi]
    rw [hD, Matrix.mulVec_smul]
    exact congrArg (hA.eigenvalues i₀ • ·) (funext fun r => by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, e0])
  have hq_eig : A *ᵥ q = hA.eigenvalues i₀ • q := by
    dsimp [q]; rw [Matrix.mulVec_smul, he0_eig, smul_comm]
  have hqf_nn : 0 ≤ q ⬝ᵥ f := by
    dsimp [q, sgn]; rw [smul_dotProduct, smul_eq_mul]
    split_ifs with h <;> linarith
  -- Trace norm of `A^k - outerR q q`
  have houter : outerR q q = U * Matrix.diagonal (fun i : ι => if i = i₀ then (1 : ℝ) else 0) * Uᵀ := by
    ext r s
    simp only [outerR, Matrix.of_apply, q, Pi.smul_apply, smul_eq_mul, e0,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
    rw [Finset.sum_eq_single i₀]
    · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linear_combination (U r i₀ * U s i₀) * hsgn_sq
    · intro j _ hj
      have h0 : ∑ x : ι, U r x * (if x = j then if x = i₀ then (1 : ℝ) else 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hxj : x = j
        · subst hxj; simp [hj]
        · simp [hxj]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htrNorm : traceNormR (A ^ k - outerR q q) ≤ 5 * ε := by
    let d : ι → ℝ := fun i => if i = i₀ then M - 1 else μ i
    have hdiff : A ^ k - outerR q q = U * Matrix.diagonal d * Uᵀ := by
      rw [real_herm_pow_spectral hA k, houter, ← sub_mul, ← mul_sub]
      congr 2; ext i j
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, d, M, μ]
      by_cases hij : i = j
      · subst hij; by_cases hi : i = i₀ <;> simp [hi]
      · simp [hij]
    rw [hdiff, traceNormR_orth_diag hU1 hU2 d, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hd0 : |d i₀| = |M - 1| := by simp [d]
    have hd_rest : ∑ i ∈ Finset.univ.erase i₀, |d i| = ∑ i ∈ Finset.univ.erase i₀, μ i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne := (Finset.mem_erase.mp hi).1
      simp only [d, ite_eq_right hne, abs_of_nonneg (hμ_nn i)]
    rw [hd0, hd_rest]
    linarith
  -- Vector approximation `v = c • (A^k *ᵥ f)`
  let α : ι → ℝ := Uᵀ *ᵥ f
  have hα_i0 : e0 ⬝ᵥ f = α i₀ := by
    simp [α, Matrix.mulVec, dotProduct, Matrix.transpose_apply, e0]
  have hqf_eq : q ⬝ᵥ f = |α i₀| := by
    dsimp [q, sgn]; rw [smul_dotProduct, smul_eq_mul, hα_i0]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  let a0 : ℝ := c ^ 2 * (α i₀) ^ 2
  let S1 : ℝ := c ^ 2 * ∑ i ∈ Finset.univ.erase i₀, μ i * (α i) ^ 2
  let S2 : ℝ := c ^ 2 * ∑ i ∈ Finset.univ.erase i₀, (μ i) ^ 2 * (α i) ^ 2
  have hS1_nn : 0 ≤ S1 := by
    dsimp [S1]; exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => mul_nonneg (hμ_nn i) (sq_nonneg _))
  have hS2_nn : 0 ≤ S2 := by
    dsimp [S2]; exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hX1 : c ^ 2 * (f ⬝ᵥ (A ^ k *ᵥ f)) = M * a0 + S1 := by
    rw [real_herm_pow_quad hA k f, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    dsimp only [a0, S1, M, μ, α]; ring
  have hX2 : c ^ 2 * (f ⬝ᵥ (A ^ (2 * k) *ᵥ f)) = M ^ 2 * a0 + S2 := by
    rw [real_herm_pow_quad hA (2 * k) f, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hsq_pow : ∀ i : ι, (hA.eigenvalues i) ^ (2 * k) = (μ i) ^ 2 := fun i => by
      dsimp [μ]; rw [mul_comm, pow_mul]
    simp_rw [hsq_pow]
    dsimp only [a0, S2, M, μ, α]; ring
  have hS2_le : S2 ≤ (3 * ε) * S1 := by
    calc S2
        = c ^ 2 * ∑ i ∈ Finset.univ.erase i₀, (μ i) ^ 2 * (α i) ^ 2 := rfl
      _ ≤ c ^ 2 * ∑ i ∈ Finset.univ.erase i₀, (3 * ε) * (μ i * (α i) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (sq_nonneg c)
            have hne := (Finset.mem_erase.mp hi).1
            have hle := hμ_other_le i hne
            have hnn := hμ_nn i
            have h1 : μ i ^ 2 ≤ 3 * ε * μ i := by nlinarith only [hle, hnn]
            nlinarith only [h1, sq_nonneg (α i)]
      _ = (3 * ε) * S1 := by rw [← Finset.mul_sum]; dsimp only [S1]; ring
  have hMS1_sub : M * S1 - S2 ≤ 4 * ε := by
    have h1 : M * a0 + S1 ≤ 1 + ε := by linarith [(abs_le.mp hfk).2, hX1]
    have h2 : 1 - ε ≤ M ^ 2 * a0 + S2 := by linarith [(abs_le.mp hf2k).1, hX2]
    have hmul : M * (M * a0 + S1) ≤ (1 + ε) * (1 + ε) :=
      mul_le_mul hM_hi h1 (by linarith [mul_nonneg hM_pos.le (mul_nonneg (sq_nonneg c) (sq_nonneg (α i₀))), hS1_nn])
        (by linarith)
    nlinarith
  have hS1_le : S1 ≤ 8 * ε := by nlinarith
  have hS2_le24 : S2 ≤ 24 * ε ^ 2 := by nlinarith
  -- Compute `q ⬝ᵥ v` and `(v - q) ⬝ᵥ (v - q)`
  let v : ι → ℝ := c • (A ^ k *ᵥ f)
  have hqv_eq : q ⬝ᵥ v = c * M * |α i₀| := by
    have hAq : A ^ k *ᵥ q = M • q := by
      have hpow : ∀ m : ℕ, A ^ m *ᵥ q = (hA.eigenvalues i₀) ^ m • q := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
            rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hq_eig, smul_smul,
              mul_comm, ← pow_succ']
      exact hpow k
    have hsym : q ⬝ᵥ (A ^ k *ᵥ f) = (A ^ k *ᵥ q) ⬝ᵥ f := by
      have hAk_T : (A ^ k)ᵀ = A ^ k := by
        have hAT : Aᵀ = A := by
          have := hA.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
        rw [Matrix.transpose_pow, hAT]
      rw [Matrix.dotProduct_mulVec]
      have h1 : q ᵥ* A ^ k = A ^ k *ᵥ q := by
        ext i; simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hji := congr_fun (congr_fun hAk_T j) i
        simp only [Matrix.transpose_apply] at hji
        rw [← hji, mul_comm]
      rw [h1]
    dsimp only [v]
    rw [dotProduct_smul, smul_eq_mul, hsym, hAq, smul_dotProduct, smul_eq_mul, hqf_eq]
    ring
  have hqv_sq : (q ⬝ᵥ v) ^ 2 = M ^ 2 * a0 := by
    rw [hqv_eq]; dsimp [a0]; rw [mul_pow, mul_pow, sq_abs]; ring
  have hqv_nn : 0 ≤ q ⬝ᵥ v := by rw [hqv_eq]; positivity
  have hqv_sq_lo : 1 - ε - 24 * ε ^ 2 ≤ (q ⬝ᵥ v) ^ 2 := by
    have h2 : 1 - ε ≤ M ^ 2 * a0 + S2 := by linarith [(abs_le.mp hf2k).1, hX2]
    linarith
  have hqv_sq_hi : (q ⬝ᵥ v) ^ 2 ≤ 1 + ε := by
    have h2 : M ^ 2 * a0 + S2 ≤ 1 + ε := by linarith [(abs_le.mp hf2k).2, hX2]
    linarith
  have hqv_pos : 0 < q ⬝ᵥ v := by
    have hε2 : ε ^ 2 ≤ ε / 16 := by nlinarith only [hε_nn, hε_le]
    have hpos_sq : 0 < (q ⬝ᵥ v) ^ 2 := by linarith only [hqv_sq_lo, hε_le, hε2]
    rcases lt_or_eq_of_le hqv_nn with hlt | heq
    · exact hlt
    · rw [← heq] at hpos_sq; norm_num at hpos_sq
  have hqf_pos : 0 < q ⬝ᵥ f := by
    rw [hqf_eq]
    have h1 : 0 < c * M * |α i₀| := by rwa [← hqv_eq]
    have hcM : 0 < c * M := mul_pos hc hM_pos
    nlinarith only [h1, hcM]
  have hqv_sub1 : |q ⬝ᵥ v - 1| ≤ 3 * ε := by
    have hprod : |q ⬝ᵥ v - 1| * (q ⬝ᵥ v + 1) = |(q ⬝ᵥ v) ^ 2 - 1| := by
      rw [← abs_of_pos (by linarith only [hqv_pos] : 0 < q ⬝ᵥ v + 1), ← abs_mul]; congr 1; ring
    have hε2 : ε ^ 2 ≤ ε / 16 := by nlinarith only [hε_nn, hε_le]
    have hsq_diff : |(q ⬝ᵥ v) ^ 2 - 1| ≤ 3 * ε :=
      abs_le.mpr ⟨by linarith only [hqv_sq_lo, hε2, hε_nn], by linarith only [hqv_sq_hi, hε_nn]⟩
    nlinarith only [hprod, hsq_diff, hqv_pos, abs_nonneg (q ⬝ᵥ v - 1)]
  have hvv : v ⬝ᵥ v = M ^ 2 * a0 + S2 := by
    dsimp only [v]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hAk_T : (A ^ k)ᵀ = A ^ k := by
      have hAT : Aᵀ = A := by
        have := hA.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
      rw [Matrix.transpose_pow, hAT]
    have hdot : (A ^ k *ᵥ f) ⬝ᵥ (A ^ k *ᵥ f) = f ⬝ᵥ (A ^ (2 * k) *ᵥ f) := by
      rw [Matrix.dotProduct_mulVec]
      have h1 : (A ^ k *ᵥ f) ᵥ* A ^ k = (A ^ (2 * k)) *ᵥ f := by
        have h2k : A ^ (2 * k) = A ^ k * A ^ k := by rw [two_mul, pow_add]
        rw [h2k, ← Matrix.mulVec_mulVec]
        ext i; simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hji := congr_fun (congr_fun hAk_T j) i
        simp only [Matrix.transpose_apply] at hji
        rw [← hji, mul_comm]
      rw [h1, dotProduct_comm]
    rw [hdot, ← mul_assoc, ← sq, hX2]
  have hvec_dist : Real.sqrt ((v - q) ⬝ᵥ (v - q)) ≤ 6 * ε := by
    have hexp : (v - q) ⬝ᵥ (v - q) = (q ⬝ᵥ v - 1) ^ 2 + S2 := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hvv, hq_norm,
        dotProduct_comm v q, ← hqv_sq]
      ring
    have hsq_le : (v - q) ⬝ᵥ (v - q) ≤ (6 * ε) ^ 2 := by
      rw [hexp]
      have h1 : (q ⬝ᵥ v - 1) ^ 2 ≤ (3 * ε) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hqv_sub1 2
      nlinarith only [h1, hS2_le24, hε_nn]
    calc Real.sqrt ((v - q) ⬝ᵥ (v - q))
        ≤ Real.sqrt ((6 * ε) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = 6 * ε := Real.sqrt_sq (by linarith)
  -- Symmetry invariance & `|(S * A^k).trace - 1| ≤ 5 ε`
  have hsimple : ∀ i : ι, i ≠ i₀ → hA.eigenvalues i ≠ hA.eigenvalues i₀ := fun i hi heq => by
    have := hstrict i hi; rw [heq] at this; exact lt_irrefl _ this
  have hR_fix : ∀ R : Matrix ι ι ℝ, Rᵀ * R = 1 → R * A = A * R → R *ᵥ f = f → R *ᵥ q = q :=
    fun R hR1 hR2 hRf =>
      (symm_simple_eig_orth_invariance hA hsimple hq_norm hq_eig hR1 hR2).2 f hRf hqf_pos
  have hS_trace : ∀ S : Matrix ι ι ℝ, S.IsSymm → S * S = 1 → S * A = A * S → S *ᵥ f = f →
      |(S * A ^ k).trace - 1| ≤ 5 * ε := by
    intro S hSs hS2 hSA hSf
    have hS_orth : Sᵀ * S = 1 := by rw [hSs.eq, hS2]
    have hSq : S *ᵥ q = q := hR_fix S hS_orth hSA hSf
    have htr_outer : (S * outerR q q).trace = 1 := by
      have h1 : S * outerR q q = outerR (S *ᵥ q) q := by
        ext r s
        simp only [Matrix.mul_apply, outerR, Matrix.of_apply, Matrix.mulVec, dotProduct,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hSq]
      simp only [Matrix.trace, Matrix.diag, outerR, Matrix.of_apply]
      exact hq_norm
    have hsub : (S * A ^ k).trace - 1 = (S * (A ^ k - outerR q q)).trace := by
      rw [mul_sub, Matrix.trace_sub, htr_outer]
    have hdiff_herm : (A ^ k - outerR q q).IsHermitian := by
      have hAT : Aᵀ = A := by
        have := hA.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
      have hAk : (A ^ k).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_pow, hAT]
      have ho : (outerR q q).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        ext i j; simp [outerR, mul_comm]
      exact hAk.sub ho
    rw [hsub]
    exact le_trans (abs_trace_orth_mul_le_traceNormR hS_orth hdiff_herm) htrNorm
  exact ⟨i₀, q, hq_norm, hq_eig, hqf_pos, hM_abs, hrest_abs, hstrict, htrNorm, hvec_dist, hR_fix, hS_trace⟩

/-- Positive sign of the leading eigenvalue from the `(k + 1)`-th trace. -/
theorem symm_leading_eig_pos_of_succ_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {i₀ : ι}
    {k : ℕ} (hk_pos : 0 < k) (hk_even : Even k)
    {ε : ℝ} (_hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 16)
    (hM_abs : |hA.eigenvalues i₀ ^ k - 1| ≤ 2 * ε)
    (hrest : ∑ i ∈ Finset.univ.erase i₀, |hA.eigenvalues i| ^ k ≤ 3 * ε)
    (hstrict : ∀ i : ι, i ≠ i₀ → |hA.eigenvalues i| < |hA.eigenvalues i₀|)
    (hTsucc : |(A ^ (k + 1)).trace - 1| ≤ ε) :
    0 < hA.eigenvalues i₀ := by
  have hk2 : 2 ≤ k := by obtain ⟨m, rfl⟩ := hk_even; omega
  have hM_eq : hA.eigenvalues i₀ ^ k = |hA.eigenvalues i₀| ^ k := by
    obtain ⟨m, rfl⟩ := hk_even; rw [← two_mul, pow_mul, pow_mul, sq_abs]
  have hM_hi : |hA.eigenvalues i₀| ^ k ≤ 2 := by
    rw [← hM_eq]; linarith [(abs_le.mp hM_abs).2]
  have hM_lo : 1 - 2 * ε ≤ |hA.eigenvalues i₀| ^ k := by
    rw [← hM_eq]; linarith [(abs_le.mp hM_abs).1]
  have hlam_le2 : |hA.eigenvalues i₀| ≤ 2 := by
    by_contra hgt; push Not at hgt
    have h1 : (2 : ℝ) ^ k < |hA.eigenvalues i₀| ^ k := pow_lt_pow_left₀ hgt (by norm_num) hk_pos.ne'
    have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk2
      linarith
    linarith
  have hsplit : (A ^ (k + 1)).trace =
      hA.eigenvalues i₀ * hA.eigenvalues i₀ ^ k +
      ∑ i ∈ Finset.univ.erase i₀, hA.eigenvalues i ^ (k + 1) := by
    rw [real_herm_pow_trace hA (k + 1), ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), pow_succ']
  have htail : |∑ i ∈ Finset.univ.erase i₀, hA.eigenvalues i ^ (k + 1)| ≤ 6 * ε := by
    calc |∑ i ∈ Finset.univ.erase i₀, hA.eigenvalues i ^ (k + 1)|
        ≤ ∑ i ∈ Finset.univ.erase i₀, |hA.eigenvalues i ^ (k + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.univ.erase i₀, |hA.eigenvalues i| * |hA.eigenvalues i| ^ k := by
            refine Finset.sum_congr rfl fun i _ => by rw [abs_pow, pow_succ']
      _ ≤ ∑ i ∈ Finset.univ.erase i₀, 2 * |hA.eigenvalues i| ^ k := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hne := (Finset.mem_erase.mp hi).1
            exact mul_le_mul_of_nonneg_right (le_trans (hstrict i hne).le hlam_le2) (pow_nonneg (abs_nonneg _) _)
      _ = 2 * ∑ i ∈ Finset.univ.erase i₀, |hA.eigenvalues i| ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (3 * ε) := by linarith
      _ = 6 * ε := by ring
  have hprod_pos : 0 < hA.eigenvalues i₀ * hA.eigenvalues i₀ ^ k := by
    have h1 := (abs_le.mp hTsucc).1
    have h2 := (abs_le.mp htail).2
    linarith
  have hM_pos : 0 < hA.eigenvalues i₀ ^ k := by rw [hM_eq]; linarith
  nlinarith

/-! ### Odd-Sector Spectral Decomposition, Trace Difference, HS-Norm & Finite-`s` Sandwich -/

lemma oddPart_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A S : Matrix ι ι ℝ} (hA : A.IsHermitian) (hS : S.IsSymm) (hSA : S * A = A * S) :
    (((1 / 2 : ℝ) • (1 - S)) * A).IsHermitian := by
  have hAT : Aᵀ = A := by have := hA.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hPT : ((1 / 2 : ℝ) • (1 - S))ᵀ = (1 / 2 : ℝ) • (1 - S) := by
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, hS.eq]
  have hPA : ((1 / 2 : ℝ) • (1 - S)) * A = A * ((1 / 2 : ℝ) • (1 - S)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hSA]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    hAT, hPT, ← hPA]

lemma evenPart_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A S : Matrix ι ι ℝ} (hA : A.IsHermitian) (hS : S.IsSymm) (hSA : S * A = A * S) :
    (((1 / 2 : ℝ) • (1 + S)) * A).IsHermitian := by
  have hAT : Aᵀ = A := by have := hA.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hPT : ((1 / 2 : ℝ) • (1 + S))ᵀ = (1 / 2 : ℝ) • (1 + S) := by
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, hS.eq]
  have hPA : ((1 / 2 : ℝ) • (1 + S)) * A = A * ((1 / 2 : ℝ) • (1 + S)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hSA]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    hAT, hPT, ← hPA]

lemma proj_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P A : Matrix ι ι ℝ} (hP2 : P * P = P) (hPA : P * A = A * P) :
    ∀ m : ℕ, 1 ≤ m → (P * A) ^ m = P * A ^ m
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
      rw [pow_succ', proj_mul_pow hP2 hPA (m + 1) (by omega), ← Matrix.mul_assoc,
        Matrix.mul_assoc P A P, ← hPA, ← Matrix.mul_assoc P P A, hP2,
        Matrix.mul_assoc P A (A ^ (m + 1)), ← pow_succ']

lemma oddProj_comm_of_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A S : Matrix ι ι ℝ} (hSA : S * A = A * S) :
    ((1 / 2 : ℝ) • (1 - S)) * A = A * ((1 / 2 : ℝ) • (1 - S)) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hSA]

lemma oddProj_idemp_of_involution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS2 : S * S = 1) :
    ((1 / 2 : ℝ) • (1 - S)) * ((1 / 2 : ℝ) • (1 - S)) = (1 / 2 : ℝ) • (1 - S) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_sub, sub_mul, sub_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hS2]
  ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring

lemma evenProj_idemp_of_involution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS2 : S * S = 1) :
    ((1 / 2 : ℝ) • (1 + S)) * ((1 / 2 : ℝ) • (1 + S)) = (1 / 2 : ℝ) • (1 + S) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_add, add_mul, add_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hS2]
  ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring

lemma trace_sub_involution_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A S : Matrix ι ι ℝ) (m : ℕ) :
    (A ^ m).trace - (S * A ^ m).trace = 2 * (((1 / 2 : ℝ) • (1 - S)) * A ^ m).trace := by
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, sub_mul, Matrix.one_mul, Matrix.trace_sub]
  ring

lemma oddPart_hsNormSqR {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A S : Matrix ι ι ℝ} (hA : A.IsHermitian) (hS : S.IsSymm) (hS2 : S * S = 1) (hSA : S * A = A * S)
    (m : ℕ) :
    hsNormSqR (((1 / 2 : ℝ) • (1 - S)) * A ^ m) = (((1 / 2 : ℝ) • (1 - S)) * A ^ (2 * m)).trace := by
  have hAT : Aᵀ = A := by have := hA.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hPT : ((1 / 2 : ℝ) • (1 - S))ᵀ = (1 / 2 : ℝ) • (1 - S) := by
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, hS.eq]
  have hP2 := oddProj_idemp_of_involution hS2
  have hPA := oddProj_comm_of_comm hSA
  have hPAm : ((1 / 2 : ℝ) • (1 - S)) * A ^ m = A ^ m * ((1 / 2 : ℝ) • (1 - S)) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', ← Matrix.mul_assoc, hPA, Matrix.mul_assoc, ih, ← Matrix.mul_assoc]
  rw [hsNormSqR_eq_trace_transpose_mul, Matrix.transpose_mul, Matrix.transpose_pow, hAT, hPT]
  calc (A ^ m * ((1 / 2 : ℝ) • (1 - S)) * (((1 / 2 : ℝ) • (1 - S)) * A ^ m)).trace
      = (A ^ m * (((1 / 2 : ℝ) • (1 - S)) * ((1 / 2 : ℝ) • (1 - S))) * A ^ m).trace := by
          simp [Matrix.mul_assoc]
    _ = (A ^ m * ((1 / 2 : ℝ) • (1 - S)) * A ^ m).trace := by rw [hP2]
    _ = (((1 / 2 : ℝ) • (1 - S)) * A ^ m * A ^ m).trace := by rw [← hPAm]
    _ = (((1 / 2 : ℝ) • (1 - S)) * A ^ (2 * m)).trace := by rw [Matrix.mul_assoc, ← pow_add, ← two_mul]

/-- **Odd-Sector Eigenvalue Sandwich (Section 5.1)**:
    For any real symmetric `A` commuting with real symmetric involution `S`, letting
    `P_- = (1 / 2) • (1 - S)` and `r = max_i |λ_i(P_- A)|`:
    for all even `k ≥ j ≥ 2`,
    `0 ≤ Tr(P_- A^k) ≤ Tr(A^k)` and `r ^ k ≤ Tr(P_- A^k) ≤ r ^ (k - j) * Tr(A^j)`. -/
theorem oddPart_pow_trace_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A S : Matrix ι ι ℝ} (hA : A.IsHermitian) (hS : S.IsSymm) (hS2 : S * S = 1) (hSA : S * A = A * S) :
    let Pminus : Matrix ι ι ℝ := (1 / 2 : ℝ) • (1 - S)
    let hOdd := oddPart_isHermitian hA hS hSA
    let r : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty (fun i : ι => |hOdd.eigenvalues i|)
    0 ≤ r ∧
    (∀ m : ℕ, 0 < m → Even m →
      (Pminus * A ^ m).trace = ∑ i : ι, |hOdd.eigenvalues i| ^ m ∧
      0 ≤ (Pminus * A ^ m).trace ∧
      (Pminus * A ^ m).trace ≤ (A ^ m).trace) ∧
    (∀ k j : ℕ, 0 < j → Even j → Even k → j ≤ k →
      r ^ k ≤ (Pminus * A ^ k).trace ∧
      (Pminus * A ^ k).trace ≤ r ^ (k - j) * (A ^ j).trace) := by
  intro Pminus hOdd r
  let Pplus : Matrix ι ι ℝ := (1 / 2 : ℝ) • (1 + S)
  have hEven := evenPart_isHermitian hA hS hSA
  have hPm2 : Pminus * Pminus = Pminus := oddProj_idemp_of_involution hS2
  have hPp2 : Pplus * Pplus = Pplus := evenProj_idemp_of_involution hS2
  have hPmA : Pminus * A = A * Pminus := oddProj_comm_of_comm hSA
  have hPpA : Pplus * A = A * Pplus := by
    dsimp [Pplus]; rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hSA]
  have hsumP : Pplus + Pminus = 1 := by
    dsimp [Pplus, Pminus]; ext i j; simp [Matrix.add_apply, Matrix.sub_apply]; ring
  have hr_nn : 0 ≤ r := le_trans (abs_nonneg (hOdd.eigenvalues (Classical.arbitrary ι)))
    (Finset.le_sup' (fun i : ι => |hOdd.eigenvalues i|) (Finset.mem_univ (Classical.arbitrary ι)))
  have hpow_even : ∀ m : ℕ, 0 < m → Even m →
      (Pminus * A ^ m).trace = ∑ i : ι, |hOdd.eigenvalues i| ^ m ∧
      0 ≤ (Pminus * A ^ m).trace ∧
      (Pminus * A ^ m).trace ≤ (A ^ m).trace := by
    intro m hm hme
    have htr_odd : (Pminus * A ^ m).trace = ∑ i : ι, |hOdd.eigenvalues i| ^ m := by
      rw [← proj_mul_pow hPm2 hPmA m hm, real_herm_pow_trace hOdd m]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨d, rfl⟩ := hme; rw [← two_mul, pow_mul, pow_mul, sq_abs]
    have htr_even : 0 ≤ (Pplus * A ^ m).trace := by
      rw [← proj_mul_pow hPp2 hPpA m hm, real_herm_pow_trace hEven m]
      refine Finset.sum_nonneg fun i _ => ?_
      obtain ⟨d, rfl⟩ := hme; rw [← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg _) d
    have hsplit : (A ^ m).trace = (Pplus * A ^ m).trace + (Pminus * A ^ m).trace := by
      rw [← Matrix.trace_add, ← add_mul, hsumP, Matrix.one_mul]
    refine ⟨htr_odd, ?_, ?_⟩
    · rw [htr_odd]; exact Finset.sum_nonneg fun i _ => pow_nonneg (abs_nonneg _) _
    · linarith
  refine ⟨hr_nn, hpow_even, fun k j hj_pos hj_even hk_even hjk => ?_⟩
  have hk_pos : 0 < k := lt_of_lt_of_le hj_pos hjk
  obtain ⟨htrk, _, _⟩ := hpow_even k hk_pos hk_even
  obtain ⟨htrj, _, htrj_le⟩ := hpow_even j hj_pos hj_even
  constructor
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : ι => |hOdd.eigenvalues i|)
    dsimp only [r]
    rw [htrk, hi₀]
    exact Finset.single_le_sum (f := fun i : ι => |hOdd.eigenvalues i| ^ k)
      (fun i _ => pow_nonneg (abs_nonneg _) k) (Finset.mem_univ i₀)
  · have hstep : (Pminus * A ^ k).trace ≤ r ^ (k - j) * (Pminus * A ^ j).trace := by
      rw [htrk, htrj, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hle : |hOdd.eigenvalues i| ≤ r :=
        Finset.le_sup' (fun x : ι => |hOdd.eigenvalues x|) (Finset.mem_univ i)
      calc |hOdd.eigenvalues i| ^ k
          = |hOdd.eigenvalues i| ^ (k - j) * |hOdd.eigenvalues i| ^ j := by
              rw [← pow_add, Nat.sub_add_cancel hjk]
        _ ≤ r ^ (k - j) * |hOdd.eigenvalues i| ^ j :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hle _)
                (pow_nonneg (abs_nonneg _) _)
    exact le_trans hstep (mul_le_mul_of_nonneg_left htrj_le (pow_nonneg hr_nn _))

end RealSymmSpectral

/-! ## Section 3: Section 5.1 Rotation Error, Ring Gap & Common Exponential Decay Rate `ρ` -/

section RotationErrorAndCommonRate

/-! ### 3.1 Abstract Rotation Error Powering Lemma (`tr_sub_rot_pow_le`) -/

private lemma hermExp_pow_nat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (L : ℝ) (C : ℕ) :
    (hermExp hH L) ^ C = hermExp hH ((C : ℝ) * L) := by
  unfold hermExp
  rw [hermFunGen_pow]
  congr 1; funext x
  rw [← Real.exp_nat_mul]; congr 1; ring

private lemma hermExp_half_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (L : ℝ) :
    hermExp hH (L / 2) * hermExp hH (L / 2) = hermExp hH L := by
  unfold hermExp
  rw [hermFunGen_mul]
  congr 1; funext x
  rw [← Real.exp_add]; congr 1; ring

private lemma sum_pow_le_pow_sum_of_nonneg {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {C : ℕ} (hC : 1 ≤ C) :
    ∑ i ∈ s, a i ^ C ≤ (∑ i ∈ s, a i) ^ C := by
  have hS_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  calc ∑ i ∈ s, a i ^ C
      = ∑ i ∈ s, a i * a i ^ (C - 1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← pow_succ', Nat.sub_add_cancel hC]
    _ ≤ ∑ i ∈ s, a i * (∑ j ∈ s, a j) ^ (C - 1) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (ha i hi)
          exact pow_le_pow_left₀ (ha i hi) (Finset.single_le_sum ha hi) (C - 1)
    _ = (∑ i ∈ s, a i) * (∑ j ∈ s, a j) ^ (C - 1) := (Finset.sum_mul _ _ _).symm
    _ = (∑ i ∈ s, a i) ^ C := by rw [← pow_succ', Nat.sub_add_cancel hC]

/-- **Section 5.1 Rotation Error Inequality**:
    For any finite Hermitian `H`, commuting Hermitian involution `U` (`Uᴴ = U`, `U^2 = 1`,
    `U * H = H * U`), `Q_- = (1 / 2) • (1 - U)`, `G = exp(-L (H - E_ref • 1))`, and `C ≥ 1`:
    - `0 ≤ Re Tr(Q_- G)`,
    - `Re Tr(G^C - U G^C) = 2 Re Tr((Q_- G)^C) ≤ 2 (Re Tr(Q_- G))^C`. -/
theorem tr_sub_rot_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H U : Matrix ι ι ℂ} (hH : H.IsHermitian) (hU : U.IsHermitian)
    (hU2 : U * U = 1) (hUH : U * H = H * U)
    (L E_ref : ℝ) {C : ℕ} (hC : 1 ≤ C) :
    let Qminus : Matrix ι ι ℂ := (1 / 2 : ℂ) • (1 - U)
    let G : Matrix ι ι ℂ := ((Real.exp (L * E_ref) : ℝ) : ℂ) • hermExp hH L
    0 ≤ ((Qminus * G).trace).re ∧
    ((G ^ C).trace - (U * G ^ C).trace).re = 2 * (((Qminus * G) ^ C).trace).re ∧
    (((Qminus * G) ^ C).trace).re ≤ (((Qminus * G).trace).re) ^ C ∧
    0 ≤ Real.exp ((C : ℝ) * L * E_ref) *
      ((hermExp hH ((C : ℝ) * L)).trace.re - (U * hermExp hH ((C : ℝ) * L)).trace.re) ∧
    Real.exp ((C : ℝ) * L * E_ref) *
      ((hermExp hH ((C : ℝ) * L)).trace.re - (U * hermExp hH ((C : ℝ) * L)).trace.re) ≤
      2 * (((Qminus * G).trace).re) ^ C := by
  intro Qminus G
  have hQ_herm : Qminus.IsHermitian := by
    dsimp [Qminus]
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_one, hU.eq]
    simp
  have hQ2 : Qminus * Qminus = Qminus := by
    dsimp [Qminus]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_sub, sub_mul, sub_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hU2]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hQ_comm_exp : ∀ τ : ℝ, Qminus * hermExp hH τ = hermExp hH τ * Qminus := fun τ => by
    have hUc : U * hermExp hH τ = hermExp hH τ * U := hermFunGen_commute hH _ hUH
    dsimp [Qminus]
    rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hUc]
  have hQG_comm : Qminus * G = G * Qminus := by
    calc Qminus * G
        = ((Real.exp (L * E_ref) : ℝ) : ℂ) • (Qminus * hermExp hH L) := Matrix.mul_smul _ _ _
      _ = ((Real.exp (L * E_ref) : ℝ) : ℂ) • (hermExp hH L * Qminus) := by rw [hQ_comm_exp]
      _ = G * Qminus := (Matrix.smul_mul _ _ _).symm
  let G_half : Matrix ι ι ℂ := ((Real.exp (L / 2 * E_ref) : ℝ) : ℂ) • hermExp hH (L / 2)
  have hGh_herm : G_half.IsHermitian := by
    dsimp [G_half]
    rw [Matrix.IsHermitian, conjTranspose_smul, (hermExp_isHermitian hH _).eq]; simp
  have hGh_sq : G_half * G_half = G := by
    dsimp [G_half, G]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hermExp_half_sq, ← Real.exp_add]
    congr 2; ring
  have hQGh_comm : Qminus * G_half = G_half * Qminus := by
    calc Qminus * G_half
        = ((Real.exp (L / 2 * E_ref) : ℝ) : ℂ) • (Qminus * hermExp hH (L / 2)) := Matrix.mul_smul _ _ _
      _ = ((Real.exp (L / 2 * E_ref) : ℝ) : ℂ) • (hermExp hH (L / 2) * Qminus) := by rw [hQ_comm_exp]
      _ = G_half * Qminus := (Matrix.smul_mul _ _ _).symm
  have hQG_factor : Qminus * G = (Qminus * G_half)ᴴ * (Qminus * G_half) := by
    rw [conjTranspose_mul, hGh_herm.eq, hQ_herm.eq, ← Matrix.mul_assoc, Matrix.mul_assoc G_half,
      hQ2, ← hQGh_comm, Matrix.mul_assoc, hGh_sq]
  have hQG_herm : (Qminus * G).IsHermitian := by
    rw [hQG_factor]; exact isHermitian_conjTranspose_mul_self _
  have hQG_eig_nn : ∀ i : ι, 0 ≤ hQG_herm.eigenvalues i := fun i => by
    set V : Matrix ι ι ℂ := (hQG_herm.eigenvectorUnitary : Matrix ι ι ℂ)
    have hV2 : Vᴴ * V = 1 := Unitary.coe_star_mul_self hQG_herm.eigenvectorUnitary
    let w : ι → ℂ := fun r => V r i
    have hVw : Vᴴ *ᵥ w = Pi.single i 1 := by
      ext k; have h := congr_fun (congr_fun hV2 k) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, w, Matrix.one_apply, Pi.single_apply] using h
    have hray := (herm_rayleigh_eigenvector hQG_herm w).1
    change rayleighG (Qminus * G) w = ∑ k : ι, hQG_herm.eigenvalues k * Complex.normSq ((Vᴴ *ᵥ w) k) at hray
    rw [hVw] at hray
    have hsum : ∑ k : ι, hQG_herm.eigenvalues k * Complex.normSq ((Pi.single i (1 : ℂ) : ι → ℂ) k) =
        hQG_herm.eigenvalues i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at hray
    rw [← hray, hQG_factor, rayleigh_conjTranspose_mul_self]
    exact normSqG_nonneg _
  have hQG_pow_trace : ∀ n : ℕ, (((Qminus * G) ^ n).trace).re = ∑ i : ι, (hQG_herm.eigenvalues i) ^ n := by
    intro n
    have hpow_eq : (Qminus * G) ^ n = hermFunGen hQG_herm (fun x => x ^ n) := by
      have hid := hermFunGen_id hQG_herm
      have hp := congrArg (· ^ n) hid.symm
      rw [hermFunGen_pow] at hp
      exact hp
    rw [hpow_eq, hermFunGen_trace_re]
  have hQG_pow_eq : (Qminus * G) ^ C = Qminus * G ^ C := by
    have hgen : ∀ n : ℕ, 1 ≤ n → (Qminus * G) ^ n = Qminus * G ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => simp
        | succ m =>
          rw [pow_succ', ih (by omega), ← Matrix.mul_assoc, Matrix.mul_assoc Qminus G Qminus,
            ← hQG_comm, ← Matrix.mul_assoc Qminus Qminus G, hQ2,
            Matrix.mul_assoc Qminus G (G ^ (m + 1)), ← pow_succ']
    exact hgen C hC
  have htr1 : ((Qminus * G).trace).re = ∑ i : ι, hQG_herm.eigenvalues i := by
    simpa [pow_one] using hQG_pow_trace 1
  have hnn1 : 0 ≤ ((Qminus * G).trace).re := by
    rw [htr1]; exact Finset.sum_nonneg fun i _ => hQG_eig_nn i
  have htr_diff : ((G ^ C).trace - (U * G ^ C).trace).re = 2 * (((Qminus * G) ^ C).trace).re := by
    have hmat : G ^ C - U * G ^ C = (2 : ℂ) • ((Qminus * G) ^ C) := by
      rw [hQG_pow_eq]; dsimp [Qminus]
      rw [Matrix.smul_mul, smul_smul]; norm_num; rw [sub_mul, Matrix.one_mul]
    rw [← Matrix.trace_sub, hmat, Matrix.trace_smul, smul_eq_mul]
    simp
  have hpow_le : (((Qminus * G) ^ C).trace).re ≤ (((Qminus * G).trace).re) ^ C := by
    rw [hQG_pow_trace C, htr1]
    exact sum_pow_le_pow_sum_of_nonneg Finset.univ hQG_herm.eigenvalues (fun i _ => hQG_eig_nn i) hC
  have hGC_eq : G ^ C = ((Real.exp ((C : ℝ) * L * E_ref) : ℝ) : ℂ) • hermExp hH ((C : ℝ) * L) := by
    dsimp [G]
    rw [smul_pow, hermExp_pow_nat, ← Real.exp_nat_mul]
    congr 2; ring
  have hGC_diff : ((G ^ C).trace - (U * G ^ C).trace).re =
      Real.exp ((C : ℝ) * L * E_ref) *
        ((hermExp hH ((C : ℝ) * L)).trace.re - (U * hermExp hH ((C : ℝ) * L)).trace.re) := by
    rw [hGC_eq, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      ← mul_sub, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re]
  have hpow_nn : 0 ≤ (((Qminus * G) ^ C).trace).re := by
    rw [hQG_pow_trace C]; exact Finset.sum_nonneg fun i _ => pow_nonneg (hQG_eig_nn i) C
  exact ⟨hnn1, htr_diff, hpow_le, by linarith, by linarith⟩

/-! ### 3.2 `chainGlobalRot` Symmetry & Loop-Expansion Positivity -/

lemma chainGlobalRot_isHermitian (m : ℕ) : (chainGlobalRot m).IsHermitian := by
  rw [← chainKron_cellRotX_eq_chainGlobalRot, Matrix.IsHermitian, chainKron_conjTranspose]
  simp_rw [cellRotX_isHermitian.eq]

lemma chainGlobalRot_mul_self (m : ℕ) : chainGlobalRot m * chainGlobalRot m = 1 := by
  rw [← chainKron_cellRotX_eq_chainGlobalRot, chainKron_mul]
  simp_rw [cellRotX_mul_self]
  exact chainKron_one m

lemma chainGlobalRot_conj_cellOpAt (m : ℕ) (i : Fin m) (A : Matrix CellIdx CellIdx ℂ) :
    chainGlobalRot m * cellOpAt m i A * chainGlobalRot m =
      cellOpAt m i (cellRotX * A * cellRotX) := by
  rw [← chainKron_cellRotX_eq_chainGlobalRot, cellOpAt_eq_chainKron, cellOpAt_eq_chainKron,
    chainKron_mul, chainKron_mul]
  congr 1; funext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, cellRotX_mul_self]

lemma cellRotX_conj_cellHam : cellRotX * cellHam * cellRotX = cellHam := by
  rw [cellRotX_eq_neg_cellHalfTurn_zero, neg_mul, neg_mul, mul_neg, neg_neg]
  exact cellHalfTurn_conj_cellHam 0

lemma chainGlobalRot_conj_chainConnector (m : ℕ) (i j : Fin m) :
    chainGlobalRot m * chainConnector m i j * chainGlobalRot m = chainConnector m i j := by
  have hL : ∀ α : Fin 3, cellRotX * leftTipOp α * cellRotX =
      (if (0 : Fin 3) = α then (1 : ℂ) else -1) • leftTipOp α := fun α => by
    rw [cellRotX_eq_neg_cellHalfTurn_zero, neg_mul, neg_mul, mul_neg, neg_neg]
    exact cellHalfTurn_conj_leftTipOp 0 α
  have hR : ∀ α : Fin 3, cellRotX * rightTipOp α * cellRotX =
      (if (0 : Fin 3) = α then (1 : ℂ) else -1) • rightTipOp α := fun α => by
    rw [cellRotX_eq_neg_cellHalfTurn_zero, neg_mul, neg_mul, mul_neg, neg_neg]
    exact cellHalfTurn_conj_rightTipOp 0 α
  have hsm : ∀ (c : ℂ) (idx : Fin m) (M : Matrix CellIdx CellIdx ℂ),
      cellOpAt m idx (c • M) = c • cellOpAt m idx M := fun c idx M => by
    ext r c'; simp only [cellOpAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  unfold chainConnector
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  calc chainGlobalRot m * (cellOpAt m i (rightTipOp α) * cellOpAt m j (leftTipOp α)) * chainGlobalRot m
      = (chainGlobalRot m * cellOpAt m i (rightTipOp α) * chainGlobalRot m) *
        (chainGlobalRot m * cellOpAt m j (leftTipOp α) * chainGlobalRot m) := by
          calc chainGlobalRot m * (cellOpAt m i (rightTipOp α) * cellOpAt m j (leftTipOp α)) * chainGlobalRot m
              = chainGlobalRot m * cellOpAt m i (rightTipOp α) * 1 *
                  cellOpAt m j (leftTipOp α) * chainGlobalRot m := by simp [Matrix.mul_assoc]
            _ = chainGlobalRot m * cellOpAt m i (rightTipOp α) * (chainGlobalRot m * chainGlobalRot m) *
                  cellOpAt m j (leftTipOp α) * chainGlobalRot m := by rw [chainGlobalRot_mul_self]
            _ = _ := by simp [Matrix.mul_assoc]
    _ = cellOpAt m i (cellRotX * rightTipOp α * cellRotX) *
        cellOpAt m j (cellRotX * leftTipOp α * cellRotX) := by
          rw [chainGlobalRot_conj_cellOpAt, chainGlobalRot_conj_cellOpAt]
    _ = ((if (0 : Fin 3) = α then (1 : ℂ) else -1) * (if (0 : Fin 3) = α then (1 : ℂ) else -1)) •
          (cellOpAt m i (rightTipOp α) * cellOpAt m j (leftTipOp α)) := by
          rw [hR, hL, hsm, hsm, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = cellOpAt m i (rightTipOp α) * cellOpAt m j (leftTipOp α) := by
          by_cases h0 : (0 : Fin 3) = α <;> simp [h0]

lemma chainGlobalRot_conj_twistedChainConnector (m : ℕ) (i j : Fin m) :
    chainGlobalRot m * twistedChainConnector m i j * chainGlobalRot m =
      twistedChainConnector m i j := by
  have hZ : cellRotX * ((2 : ℕ) • rightTipOp 2) * cellRotX = -((2 : ℕ) • rightTipOp 2) := by
    rw [cellRotX_eq_neg_cellHalfTurn_zero, neg_mul, neg_mul, mul_neg, neg_neg, Matrix.mul_smul,
      Matrix.smul_mul, cellHalfTurn_conj_rightTipOp 0 2]
    simp
  have hU2 := chainGlobalRot_mul_self m
  unfold twistedChainConnector
  calc chainGlobalRot m * (cellOpAt m i (2 • rightTipOp 2) * chainConnector m i j *
          cellOpAt m i (2 • rightTipOp 2)) * chainGlobalRot m
      = (chainGlobalRot m * cellOpAt m i (2 • rightTipOp 2) * chainGlobalRot m) *
        (chainGlobalRot m * chainConnector m i j * chainGlobalRot m) *
        (chainGlobalRot m * cellOpAt m i (2 • rightTipOp 2) * chainGlobalRot m) := by
          calc chainGlobalRot m * (cellOpAt m i (2 • rightTipOp 2) * chainConnector m i j *
                  cellOpAt m i (2 • rightTipOp 2)) * chainGlobalRot m
              = chainGlobalRot m * cellOpAt m i (2 • rightTipOp 2) * 1 * chainConnector m i j *
                  1 * cellOpAt m i (2 • rightTipOp 2) * chainGlobalRot m := by simp [Matrix.mul_assoc]
            _ = chainGlobalRot m * cellOpAt m i (2 • rightTipOp 2) * (chainGlobalRot m * chainGlobalRot m) *
                  chainConnector m i j * (chainGlobalRot m * chainGlobalRot m) *
                  cellOpAt m i (2 • rightTipOp 2) * chainGlobalRot m := by rw [hU2]
            _ = _ := by simp [Matrix.mul_assoc]
    _ = cellOpAt m i (-(2 • rightTipOp 2)) * chainConnector m i j * cellOpAt m i (-(2 • rightTipOp 2)) := by
          rw [chainGlobalRot_conj_cellOpAt, chainGlobalRot_conj_chainConnector, hZ]
    _ = cellOpAt m i (2 • rightTipOp 2) * chainConnector m i j * cellOpAt m i (2 • rightTipOp 2) := by
          have hneg : ∀ M : Matrix CellIdx CellIdx ℂ, cellOpAt m i (-M) = -cellOpAt m i M := fun M => by
            ext r c; simp only [cellOpAt, Matrix.of_apply, Matrix.neg_apply]; split_ifs <;> simp
          rw [hneg]; simp

lemma chainGlobalRot_comm_openChainHam (m : ℕ) :
    chainGlobalRot m * openChainHam m = openChainHam m * chainGlobalRot m := by
  have hconj : chainGlobalRot m * openChainHam m * chainGlobalRot m = openChainHam m := by
    unfold openChainHam
    rw [Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
    · rw [chainGlobalRot_conj_cellOpAt, cellRotX_conj_cellHam]
    · exact chainGlobalRot_conj_chainConnector m _ _
  calc chainGlobalRot m * openChainHam m
      = chainGlobalRot m * openChainHam m * (chainGlobalRot m * chainGlobalRot m) := by
          rw [chainGlobalRot_mul_self, Matrix.mul_one]
    _ = (chainGlobalRot m * openChainHam m * chainGlobalRot m) * chainGlobalRot m := by
          rw [← Matrix.mul_assoc]
    _ = openChainHam m * chainGlobalRot m := by rw [hconj]

lemma chainGlobalRot_comm_ringChainHam (m : ℕ) (hm : 0 < m) :
    chainGlobalRot m * ringChainHam m hm = ringChainHam m hm * chainGlobalRot m := by
  have hconn : chainGlobalRot m * chainConnector m ⟨m - 1, by omega⟩ ⟨0, hm⟩ =
      chainConnector m ⟨m - 1, by omega⟩ ⟨0, hm⟩ * chainGlobalRot m := by
    calc chainGlobalRot m * chainConnector m ⟨m - 1, by omega⟩ ⟨0, hm⟩
        = (chainGlobalRot m * chainConnector m ⟨m - 1, by omega⟩ ⟨0, hm⟩ * chainGlobalRot m) *
            chainGlobalRot m := by
            rw [Matrix.mul_assoc, chainGlobalRot_mul_self, Matrix.mul_one]
      _ = chainConnector m ⟨m - 1, by omega⟩ ⟨0, hm⟩ * chainGlobalRot m := by
            rw [chainGlobalRot_conj_chainConnector]
  unfold ringChainHam
  rw [Matrix.mul_add, Matrix.add_mul, chainGlobalRot_comm_openChainHam, hconn]

lemma chainGlobalRot_comm_twistedRingChainHam (m : ℕ) (hm : 0 < m) :
    chainGlobalRot m * twistedRingChainHam m hm = twistedRingChainHam m hm * chainGlobalRot m := by
  have hconn : chainGlobalRot m * twistedChainConnector m ⟨m - 1, by omega⟩ ⟨0, hm⟩ =
      twistedChainConnector m ⟨m - 1, by omega⟩ ⟨0, hm⟩ * chainGlobalRot m := by
    calc chainGlobalRot m * twistedChainConnector m ⟨m - 1, by omega⟩ ⟨0, hm⟩
        = (chainGlobalRot m * twistedChainConnector m ⟨m - 1, by omega⟩ ⟨0, hm⟩ * chainGlobalRot m) *
            chainGlobalRot m := by
            rw [Matrix.mul_assoc, chainGlobalRot_mul_self, Matrix.mul_one]
      _ = twistedChainConnector m ⟨m - 1, by omega⟩ ⟨0, hm⟩ * chainGlobalRot m := by
            rw [chainGlobalRot_conj_twistedChainConnector]
  unfold twistedRingChainHam
  rw [Matrix.mul_add, Matrix.add_mul, chainGlobalRot_comm_openChainHam, hconn]

/-- Exact split-spin-1 global-rotation trace identity for the even `m`-cell ring. -/
theorem ringChain_split_rot_trace_eq (m : ℕ) (hm : 0 < m) (heven : Even m) (t : ℝ) :
    (chainGlobalRot m * NormedSpace.exp (((-t : ℝ) : ℂ) • ringChainHam m hm)).trace =
      ((Real.exp (-t * (5 * m : ℝ) / 4) : ℝ) : ℂ) *
        (symProj (ringChainGraph m hm heven) * globalRot (ringChainGraph m hm heven).n *
          NormedSpace.exp (((t : ℝ) : ℂ) •
            QMat (ringChainGraph m hm heven) (ringChainGraph m hm heven).weight)).trace := by
  have hrot_conj : (chainEmb m)ᴴ * globalRot (4 * m) * chainEmb m = chainGlobalRot m := by
    apply chainEmb_conj_of_sysEmb m
    have h0 : (sysEmb m 0)ᴴ * globalRot (4 * m) * sysEmb m 0 = sysGlobalRot m 0 :=
      sysEmb_conj_globalRot m 0
    rw [h0]
    ext p₁ p₂
    have hp : p₁.2 = p₂.2 := funext fun x => Fin.elim0 x
    simp [sysGlobalRot, chainGlobalRot, hp]
  have h := trace_isometry_exp_prod (chainEmb m) (chainEmb_isometry m) (globalRot (4 * m))
    (N := 1) (fun _ => t) (fun _ => ringSplitHam m hm heven)
    (fun _ => chainProj_comm_ringSplitHam m hm heven)
  simp only [wordMatProd, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, Matrix.mul_one, hrot_conj] at h
  rw [chainEmb_conj_ringSplitHam] at h
  rw [h, chainEmb_proj]
  change (symProj (ringChainGraph m hm heven) * globalRot (ringChainGraph m hm heven).n *
    NormedSpace.exp (((-t : ℝ) : ℂ) •
      splitHam (ringChainGraph m hm heven) (ringChainGraph m hm heven).weight)).trace = _
  rw [exp_neg_splitHam, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hsumw : ∑ e : Fin m × Fin 5, (ringChainGraph m hm heven).weight e = (5 * m : ℝ) := by
    simp [ringChainGraph]; ring
  rw [hsumw]

lemma openChain_rot_trace_nonneg (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (chainGlobalRot m * NormedSpace.exp (((-t : ℝ) : ℂ) • openChainHam m)).trace.re := by
  have hrat := openChain_rot_ratio_eq_Q m 1 t
  simp only [Nat.cast_one, one_mul] at hrat
  have hY : 0 < openPartFn m t := openPartFn_pos m t
  have hW : 0 ≤ wireQW m 1 t := wireQW_nonneg m 1 ht
  have hZ : 0 < wireQZ m 1 t := wireQZ_pos m 1 ht
  have hdiv : 0 ≤ (chainGlobalRot m * NormedSpace.exp (((-t : ℝ) : ℂ) • openChainHam m)).trace.re /
      openPartFn m t := by
    rw [hrat]; exact div_nonneg hW hZ.le
  exact (div_nonneg_iff.mp hdiv).elim (fun h => h.1) (fun h => by linarith)

lemma ringChain_rot_trace_nonneg (m : ℕ) (hm : 0 < m) (heven : Even m) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (chainGlobalRot m * NormedSpace.exp (((-t : ℝ) : ℂ) • ringChainHam m hm)).trace.re := by
  have hsplit := congrArg Complex.re (ringChain_split_rot_trace_eq m hm heven t)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hsplit
  rw [hsplit]
  refine mul_nonneg (Real.exp_pos _).le ?_
  have hnn := blockExpEvenSum_nonneg (ringChainGraph m hm heven) (N := 1)
    (τ := fun _ => t) (fun _ => ht)
    (w := fun _ => (ringChainGraph m hm heven).weight) (fun _ _ => by simp [ringChainGraph])
  have hbp : bipPhase (ringChainGraph m hm heven).n (ringChainGraph m hm heven).color = 1 :=
    bipPhase_openChainGraph m
  unfold blockExpEvenSum at hnn
  rw [hbp, inv_one, one_mul] at hnn
  simpa [wordMatProd] using hnn

lemma abs_rot_trace_le_partFn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H U : Matrix ι ι ℂ} (hH : H.IsHermitian) (hU : U.IsHermitian) (hU2 : U * U = 1) (t : ℝ) :
    |(U * hermExp hH t).trace.re| ≤ partFn hH t := by
  have hU_op : opNormBoundGen U 1 := ⟨by norm_num, fun v => by
    have hUU : Uᴴ * U = 1 := by rw [hU.eq, hU2]
    rw [normSq_unitary_mulVec hUU v]; simp⟩
  have hE_herm : (hermExp hH t).IsHermitian := hermExp_isHermitian hH t
  have hE_psd : ∀ v : ι → ℂ, 0 ≤ rayleighG (hermExp hH t) v := fun v =>
    hermFunGen_rayleigh_nonneg hH (f := fun x => Real.exp (-t * x))
      (fun _ => (Real.exp_pos _).le) v
  calc |(U * hermExp hH t).trace.re|
      ≤ ‖(U * hermExp hH t).trace‖ := Complex.abs_re_le_norm _
    _ = ‖(hermExp hH t * U).trace‖ := by rw [Matrix.trace_mul_comm]
    _ ≤ traceNorm (hermExp hH t) * 1 := norm_trace_mul_le_traceNorm_herm hE_herm hU_op
    _ = partFn hH t := by
          rw [mul_one, traceNorm_psd hE_herm hE_psd, ← partFn_eq_trace_re]

/-! ### 3.3 General Hermitian Squaring-Ratio Tail Bound & Unique Singlet Sign -/

/-- From a partition-function squaring ratio `F = Z(2t) / Z(t)^2 > 1 / 2`:
    1. `∑_{i ≠ i₀} exp(-t (E_i - E₀)) ≤ (1 - F) / F`,
    2. `exp(-t E₀) ≤ Z(t) ≤ F⁻¹ exp(-t E₀)`,
    3. For every `t' ≥ t`, `1 ≤ exp(t' E₀) Z(t') ≤ 1 + (1 - F) / F`,
    4. If a Hermitian involution `U` commutes with `H` and `0 ≤ Re Tr(U e^{-t H})`,
       then `U` acts as `+1` on the unique ground state, and for all `t' ≥ t`:
       `|exp(t' E₀) Re Tr(U e^{-t' H}) - 1| ≤ (1 - F) / F`. -/
theorem herm_unique_ground_and_rot_of_squaring {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {t : ℝ} (ht : 0 ≤ t)
    (hF_gt : (1 / 2 : ℝ) < partFn hH (2 * t) / (partFn hH t) ^ 2) :
    let E₀ := hermGroundEnergy hH
    let F := partFn hH (2 * t) / (partFn hH t) ^ 2
    ∃ i₀ : ι,
      hH.eigenvalues i₀ = E₀ ∧
      (∑ i ∈ Finset.univ.erase i₀, Real.exp (-t * (hH.eigenvalues i - E₀)) ≤ (1 - F) / F) ∧
      Real.exp (-t * E₀) ≤ partFn hH t ∧
      partFn hH t ≤ F⁻¹ * Real.exp (-t * E₀) ∧
      (∀ t' : ℝ, t ≤ t' →
        1 ≤ Real.exp (t' * E₀) * partFn hH t' ∧
        Real.exp (t' * E₀) * partFn hH t' ≤ 1 + (1 - F) / F) ∧
      (∀ (U : Matrix ι ι ℂ), U.IsHermitian → U * U = 1 → U * H = H * U →
        0 ≤ (U * hermExp hH t).trace.re →
        ∀ t' : ℝ, t ≤ t' →
          |Real.exp (t' * E₀) * (U * hermExp hH t').trace.re - 1| ≤ (1 - F) / F) := by
  intro E₀ F
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_hermGroundEnergy hH
  have hZt_pos : 0 < partFn hH t := partFn_pos hH t
  have hF_pos : 0 < F := by linarith
  have hS_def : ∀ τ : ℝ, Real.exp (τ * E₀) * partFn hH τ =
      1 + ∑ i ∈ Finset.univ.erase i₀, Real.exp (-τ * (hH.eigenvalues i - E₀)) := fun τ => by
    unfold partFn
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀, ← Real.exp_add]
    have h0 : τ * E₀ + -τ * E₀ = 0 := by ring
    rw [h0, Real.exp_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [← Real.exp_add]; congr 1; ring
  have hZ2_le : partFn hH (2 * t) ≤ Real.exp (-t * E₀) * partFn hH t := by
    unfold partFn
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hge : E₀ ≤ hH.eigenvalues i := hermGroundEnergy_le_eigenvalues hH i
    nlinarith
  have hF_le : F ≤ Real.exp (-t * E₀) / partFn hH t := by
    dsimp only [F]
    rw [div_le_div_iff₀ (sq_pos_of_pos hZt_pos) hZt_pos]
    calc partFn hH (2 * t) * partFn hH t
        ≤ (Real.exp (-t * E₀) * partFn hH t) * partFn hH t :=
          mul_le_mul_of_nonneg_right hZ2_le hZt_pos.le
      _ = Real.exp (-t * E₀) * partFn hH t ^ 2 := by ring
  have hZt_ub : partFn hH t ≤ F⁻¹ * Real.exp (-t * E₀) := by
    have h1 : F * partFn hH t ≤ Real.exp (-t * E₀) := (le_div_iff₀ hZt_pos).mp hF_le
    calc partFn hH t = F⁻¹ * (F * partFn hH t) := by field_simp [hF_pos.ne']
      _ ≤ F⁻¹ * Real.exp (-t * E₀) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hF_pos.le)
  have hZt_lb : Real.exp (-t * E₀) ≤ partFn hH t := partFn_ge_exp_neg_ground hH t
  have hS_le : ∑ i ∈ Finset.univ.erase i₀, Real.exp (-t * (hH.eigenvalues i - E₀)) ≤ (1 - F) / F := by
    have h1 : 1 + ∑ i ∈ Finset.univ.erase i₀, Real.exp (-t * (hH.eigenvalues i - E₀)) ≤ F⁻¹ := by
      rw [← hS_def t]
      calc Real.exp (t * E₀) * partFn hH t
          ≤ Real.exp (t * E₀) * (F⁻¹ * Real.exp (-t * E₀)) :=
            mul_le_mul_of_nonneg_left hZt_ub (Real.exp_pos _).le
        _ = F⁻¹ * (Real.exp (t * E₀) * Real.exp (-t * E₀)) := by ring
        _ = F⁻¹ := by rw [← Real.exp_add, show t * E₀ + -t * E₀ = 0 by ring, Real.exp_zero, mul_one]
    have hinv : F⁻¹ - 1 = (1 - F) / F := by field_simp [hF_pos.ne']
    linarith
  have hS_mono : ∀ t' : ℝ, t ≤ t' →
      ∑ i ∈ Finset.univ.erase i₀, Real.exp (-t' * (hH.eigenvalues i - E₀)) ≤ (1 - F) / F := by
    intro t' ht'
    refine le_trans (Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr ?_) hS_le
    have hge : 0 ≤ hH.eigenvalues i - E₀ := sub_nonneg.mpr (hermGroundEnergy_le_eigenvalues hH i)
    nlinarith
  have hnorm_bounds : ∀ t' : ℝ, t ≤ t' →
      1 ≤ Real.exp (t' * E₀) * partFn hH t' ∧
      Real.exp (t' * E₀) * partFn hH t' ≤ 1 + (1 - F) / F := by
    intro t' ht'
    rw [hS_def t']
    refine ⟨?_, by linarith [hS_mono t' ht']⟩
    linarith [Finset.sum_nonneg (s := Finset.univ.erase i₀)
      (f := fun i => Real.exp (-t' * (hH.eigenvalues i - E₀))) fun i _ => (Real.exp_pos _).le]
  have hS_lt1 : (1 - F) / F < 1 := by
    rw [div_lt_one hF_pos]; linarith
  have hstrict : ∀ i : ι, i ≠ i₀ → E₀ < hH.eigenvalues i := by
    intro i hi
    have hterm : Real.exp (-t * (hH.eigenvalues i - E₀)) ≤ (1 - F) / F :=
      le_trans (Finset.single_le_sum (f := fun j : ι => Real.exp (-t * (hH.eigenvalues j - E₀)))
        (fun j _ => (Real.exp_pos _).le)
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)) hS_le
    have hlt : Real.exp (-t * (hH.eigenvalues i - E₀)) < 1 := lt_of_le_of_lt hterm hS_lt1
    have hneg : -t * (hH.eigenvalues i - E₀) < 0 := by rwa [Real.exp_lt_one_iff] at hlt
    nlinarith
  refine ⟨i₀, hi₀, hS_le, hZt_lb, hZt_ub, hnorm_bounds, ?_⟩
  intro U hU hU2 hUH hU_nn
  -- Decompose `hermExp hH τ = exp(-τ E₀) |ψ₀⟩⟨ψ₀| + E_⊥(τ)` and prove `U *ᵥ ψ₀ = ψ₀`
  set V : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hV1 : V * Vᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hV2 : Vᴴ * V = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let ψ₀ : ι → ℂ := fun r => V r i₀
  have hVψ₀ : Vᴴ *ᵥ ψ₀ = Pi.single i₀ 1 := by
    ext k; have h := congr_fun (congr_fun hV2 k) i₀
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, ψ₀, Matrix.one_apply, Pi.single_apply] using h
  have hHψ₀ : H *ᵥ ψ₀ = ((E₀ : ℝ) : ℂ) • ψ₀ := by
    conv_lhs => rw [herm_spectral_decomp hH]
    change (V * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Vᴴ) *ᵥ ψ₀ = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVψ₀]
    have hD : Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *ᵥ Pi.single i₀ 1 =
        ((E₀ : ℝ) : ℂ) • Pi.single i₀ 1 := by
      ext k; by_cases hk : k = i₀
      · subst hk; simp [Matrix.mulVec_diagonal, hi₀, E₀]
      · simp [Matrix.mulVec_diagonal, hk]
    rw [hD, Matrix.mulVec_smul]
    exact congrArg (((E₀ : ℝ) : ℂ) • ·) (funext fun r => by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, ψ₀])
  have hUψ₀_eig : H *ᵥ (U *ᵥ ψ₀) = ((E₀ : ℝ) : ℂ) • (U *ᵥ ψ₀) := by
    rw [Matrix.mulVec_mulVec, ← hUH, ← Matrix.mulVec_mulVec, hHψ₀, Matrix.mulVec_smul]
  -- Uniqueness of `E₀`-eigenspace gives `U *ᵥ ψ₀ = α • ψ₀`
  have hUψ₀_col : ∃ α : ℂ, U *ᵥ ψ₀ = α • ψ₀ := by
    let c : ι → ℂ := Vᴴ *ᵥ (U *ᵥ ψ₀)
    have hDc : Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *ᵥ c = ((E₀ : ℝ) : ℂ) • c := by
      have h1 : Vᴴ *ᵥ (H *ᵥ (U *ᵥ ψ₀)) = Vᴴ *ᵥ (((E₀ : ℝ) : ℂ) • (U *ᵥ ψ₀)) :=
        congrArg (Vᴴ *ᵥ ·) hUψ₀_eig
      have hLHS : Vᴴ *ᵥ (H *ᵥ (U *ᵥ ψ₀)) =
          Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *ᵥ c := by
        conv_lhs => rw [herm_spectral_decomp hH]
        change Vᴴ *ᵥ ((V * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Vᴴ) *ᵥ (U *ᵥ ψ₀)) = _
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV2, Matrix.one_mul,
          ← Matrix.mulVec_mulVec]
      rw [hLHS, Matrix.mulVec_smul] at h1
      exact h1
    have hc0 : ∀ i : ι, i ≠ i₀ → c i = 0 := fun i hi => by
      have hi_eq := congr_fun hDc i
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi_eq
      have hsub : (((hH.eigenvalues i - E₀ : ℝ) : ℂ)) * c i = 0 := by push_cast; linear_combination hi_eq
      rcases mul_eq_zero.mp hsub with hne | h0
      · exfalso
        have : hH.eigenvalues i - E₀ = 0 := by exact_mod_cast hne
        linarith [hstrict i hi]
      · exact h0
    refine ⟨c i₀, ?_⟩
    have hrec : U *ᵥ ψ₀ = V *ᵥ c := by
      dsimp only [c]; rw [Matrix.mulVec_mulVec, hV1, Matrix.one_mulVec]
    rw [hrec]; ext r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ψ₀]
    rw [Finset.sum_eq_single i₀]
    · ring
    · intro i _ hi; rw [hc0 i hi, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨α, hα_eq⟩ := hUψ₀_col
  have hψ₀_norm : star ψ₀ ⬝ᵥ ψ₀ = 1 := by
    have h := congr_fun (congr_fun hV2 i₀) i₀
    simpa [Matrix.mul_apply, dotProduct, ψ₀, Matrix.one_apply] using h
  have hα_sq : α ^ 2 = 1 := by
    have h2 : U *ᵥ (U *ᵥ ψ₀) = ψ₀ := by rw [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
    rw [hα_eq, Matrix.mulVec_smul, hα_eq, smul_smul] at h2
    have hdot := congrArg (star ψ₀ ⬝ᵥ ·) h2
    rw [dotProduct_smul, smul_eq_mul, hψ₀_norm, mul_one] at hdot
    simpa [sq] using hdot
  have hα_pm : α = 1 ∨ α = -1 := sq_eq_one_iff.mp hα_sq
  -- Split `hermExp hH τ` into leading rank-one + tail
  have hsplit_rot : ∀ τ : ℝ, t ≤ τ →
      |Real.exp (τ * E₀) * (U * hermExp hH τ).trace.re - α.re| ≤ (1 - F) / F := by
    intro τ hτ
    let d_tail : ι → ℝ := fun i => if i = i₀ then 0 else Real.exp (-τ * (hH.eigenvalues i - E₀))
    let E_tail : Matrix ι ι ℂ := V * Matrix.diagonal (fun i => ((d_tail i : ℝ) : ℂ)) * Vᴴ
    let P₀ : Matrix ι ι ℂ := V * Matrix.diagonal (fun i => if i = i₀ then (1 : ℂ) else 0) * Vᴴ
    have hscale : ((Real.exp (τ * E₀) : ℝ) : ℂ) • hermExp hH τ = P₀ + E_tail := by
      unfold hermExp hermFunGen
      dsimp only [P₀, E_tail]
      rw [← add_mul, ← mul_add, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.add_apply, smul_eq_mul, d_tail]
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = i₀
        · subst hi; simp only [↓reduceIte, hi₀]
          rw [← Complex.ofReal_mul, ← Real.exp_add, show τ * E₀ + -τ * E₀ = 0 by ring, Real.exp_zero]
          simp
        · simp only [↓reduceIte, hi, zero_add]
          rw [← Complex.ofReal_mul, ← Real.exp_add]
          congr 2; ring
      · simp [hij]
    have hUP₀ : (U * P₀).trace = α := by
      have hP₀_eq : P₀ = ketBra ψ₀ ψ₀ := by
        ext r s
        simp only [P₀, ketBra, outer, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
          conjTranspose_apply, ψ₀]
        rw [Finset.sum_eq_single i₀]
        · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        · intro k _ hk
          have h0 : ∑ x : ι, V r x * (if x = k then if x = i₀ then (1 : ℂ) else 0 else 0) = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            by_cases hxk : x = k
            · subst hxk; simp [hk]
            · simp [hxk]
          rw [h0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hUkb : U * ketBra ψ₀ ψ₀ = ketBra (U *ᵥ ψ₀) ψ₀ := by
        ext r s
        simp only [Matrix.mul_apply, ketBra, outer, Matrix.of_apply, Matrix.mulVec, dotProduct,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hP₀_eq, hUkb, hα_eq]
      simp only [Matrix.trace, Matrix.diag, ketBra, outer, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul]
      have htr : ∑ i : ι, α * ψ₀ i * star (ψ₀ i) = α * (star ψ₀ ⬝ᵥ ψ₀) := by
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [htr, hψ₀_norm, mul_one]
    have hE_herm : E_tail.IsHermitian := by
      dsimp only [E_tail]
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      have hdiag : Matrix.diagonal (star fun i : ι => ((d_tail i : ℝ) : ℂ)) =
          Matrix.diagonal (fun i : ι => ((d_tail i : ℝ) : ℂ)) := by
        ext i j; simp [Matrix.diagonal_apply]
      rw [hdiag, ← Matrix.mul_assoc]
    have hU_op : opNormBoundGen U 1 := ⟨by norm_num, fun v => by
      have hUU : Uᴴ * U = 1 := by rw [hU.eq, hU2]
      rw [normSq_unitary_mulVec hUU v]; simp⟩
    have hE_tn : traceNorm E_tail = ∑ i ∈ Finset.univ.erase i₀, Real.exp (-τ * (hH.eigenvalues i - E₀)) := by
      dsimp only [E_tail]
      rw [traceNorm_unitary_diag hV1 hV2 d_tail, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp only [d_tail, ↓reduceIte, abs_zero, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ite_eq_right (Finset.mem_erase.mp hi).1, abs_of_pos (Real.exp_pos _)]
    have htr_eq : Real.exp (τ * E₀) * (U * hermExp hH τ).trace.re - α.re = ((U * E_tail).trace).re := by
      have h1 : (((Real.exp (τ * E₀) : ℝ) : ℂ) * (U * hermExp hH τ).trace) = α + (U * E_tail).trace := by
        rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, hscale, Matrix.mul_add,
          Matrix.trace_add, hUP₀]
      have hre := congrArg Complex.re h1
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.add_re] at hre
      linarith
    rw [htr_eq]
    calc |((U * E_tail).trace).re|
        ≤ ‖(U * E_tail).trace‖ := Complex.abs_re_le_norm _
      _ = ‖(E_tail * U).trace‖ := by rw [Matrix.trace_mul_comm]
      _ ≤ traceNorm E_tail * 1 := norm_trace_mul_le_traceNorm_herm hE_herm hU_op
      _ = ∑ i ∈ Finset.univ.erase i₀, Real.exp (-τ * (hH.eigenvalues i - E₀)) := by rw [mul_one, hE_tn]
      _ ≤ (1 - F) / F := hS_mono τ hτ
  have hα_eq1 : α = 1 := by
    rcases hα_pm with rfl | rfl
    · rfl
    · exfalso
      have h := hsplit_rot t le_rfl
      simp only [Complex.neg_re, Complex.one_re] at h
      have hle : Real.exp (t * E₀) * (U * hermExp hH t).trace.re ≤ -1 + (1 - F) / F := by
        linarith [(abs_le.mp h).2]
      have hnn : 0 ≤ Real.exp (t * E₀) * (U * hermExp hH t).trace.re :=
        mul_nonneg (Real.exp_pos _).le hU_nn
      linarith
  intro t' ht'
  simpa [hα_eq1] using hsplit_rot t' ht'

/-! ### 3.4 Ring Spectral Gap, Ring Ground-Energy Asymptotic & Linear-Scale Normalized Traces -/

lemma ringPartFn_div_transferLambda_pow_at_doubling (h : BaseTraceHyp) (j : ℕ)
    {m : ℕ} (hm : doublingLen j ≤ m) :
    let t : ℝ := doublingTime j
    let x : ℝ := h.x0 ^ (2 ^ j)
    |ringPartFn m (by have := doublingLen_pos j; omega) t / (transferLambda t) ^ m - 1| ≤
      x ^ 2 / 14 := by
  intro t x
  have hm_pos : 0 < m := lt_of_lt_of_le (doublingLen_pos j) hm
  have ht_nn : 0 ≤ t := doublingTime_nonneg j
  have hlam_pos : 0 < transferLambda t := transferLambda_pos ht_nn
  have hlim_ratio : Tendsto
      (fun s : ℕ => ((transferMat s t) ^ m).trace / (transferNorm s t) ^ m)
      atTop (nhds (ringPartFn m hm_pos t / (transferLambda t) ^ m)) :=
    (tendsto_transferMat_pow_trace m hm_pos ht_nn).div
      ((tendsto_transferNorm ht_nn).pow m) (pow_ne_zero m hlam_pos.ne')
  have hlim_abs : Tendsto
      (fun s : ℕ => |((transferMat s t) ^ m).trace / (transferNorm s t) ^ m - 1|)
      atTop (nhds |ringPartFn m hm_pos t / (transferLambda t) ^ m - 1|) :=
    (hlim_ratio.sub tendsto_const_nhds).abs
  refine le_of_tendsto hlim_abs ?_
  filter_upwards [transferMat_pow_rankOne_bound h j] with s ⟨hμ_pos, i₀, _, _, hi₀, hbound⟩
  obtain ⟨hsum_m, _, _⟩ := hbound m hm
  have hT := transferMat_isHermitian s t
  have htr : ((transferMat s t) ^ m).trace / (transferNorm s t) ^ m - 1 =
      ∑ i ∈ Finset.univ.erase i₀, (hT.eigenvalues i / transferNorm s t) ^ m := by
    rw [real_herm_pow_trace hT m, Finset.sum_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h0 : hT.eigenvalues i₀ ^ m / transferNorm s t ^ m = 1 := by
      rw [← div_pow, hi₀, div_self hμ_pos.ne', one_pow]
    rw [h0, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun i _ => (div_pow _ _ _).symm
  rw [htr]
  have hexp_le1 : Real.exp (-(2 * c_rate h) * ((m - doublingLen j : ℕ) : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have hc := c_rate_pos h
      have hnn : (0 : ℝ) ≤ ((m - doublingLen j : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith)
  calc |∑ i ∈ Finset.univ.erase i₀, (hT.eigenvalues i / transferNorm s t) ^ m|
      ≤ ∑ i ∈ Finset.univ.erase i₀, |(hT.eigenvalues i / transferNorm s t) ^ m| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.univ.erase i₀, |hT.eigenvalues i / transferNorm s t| ^ m :=
        Finset.sum_congr rfl fun i _ => abs_pow _ _
    _ ≤ (x ^ 2 / 14) * Real.exp (-(2 * c_rate h) * ((m - doublingLen j : ℕ) : ℝ)) := hsum_m
    _ ≤ (x ^ 2 / 14) * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
    _ = x ^ 2 / 14 := mul_one _

/-- **Even-Ring Squaring Ratio at Arbitrary Even Length `m ≥ 4`**:
    At doubling scale `j = Nat.log 2 (m / 4)`, `t = doublingTime j`, `x = x₀^{2^j}`,
    `Z_m(2t) / Z_m(t)^2 ≥ 1 - (3 / 10) x^2`. -/
theorem ringPartFn_squaring_even (h : BaseTraceHyp) {m : ℕ} (hm4 : 4 ≤ m) (heven : Even m) :
    let j : ℕ := Nat.log 2 (m / 4)
    let t : ℝ := doublingTime j
    let x : ℝ := h.x0 ^ (2 ^ j)
    ringPartFn m (by omega) (2 * t) / (ringPartFn m (by omega) t) ^ 2 ≥
      1 - (3 / 10 : ℝ) * x ^ 2 := by
  intro j t x
  let n : ℕ := doublingLen j
  have hm4_ne : m / 4 ≠ 0 := by omega
  have h2j_le : 2 ^ j ≤ m / 4 := Nat.pow_log_le_self 2 hm4_ne
  have hlt_2j1 : m / 4 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m / 4)
  have hnm : n ≤ m := by dsimp [n, doublingLen]; omega
  have hm2n : m ≤ 2 * n := by dsimp [n, doublingLen]; rw [pow_succ] at hlt_2j1; omega
  have hn_pos : 0 < n := doublingLen_pos j
  have ht_nn : 0 ≤ t := doublingTime_nonneg j
  have ht2_nn : 0 ≤ 2 * t := by linarith
  have hx_pos : 0 < x := pow_pos h.hx0_pos _
  have hx_lt1 : x < 1 := pow_lt_one₀ h.hx0_pos.le h.hx0_lt (by positivity)
  have hlam_t_pos : 0 < transferLambda t := transferLambda_pos ht_nn
  have hlam_2t_pos : 0 < transferLambda (2 * t) := transferLambda_pos ht2_nn
  -- Ratio `q = λ_{2t} / λ_t^2 ∈ (0, 1]` satisfies `q^n ≥ 1 - x^2 / 16`
  let q : ℝ := transferLambda (2 * t) / (transferLambda t) ^ 2
  have hq_pos : 0 < q := div_pos hlam_2t_pos (sq_pos_of_pos hlam_t_pos)
  have hq_le1 : q ≤ 1 := (div_le_one (sq_pos_of_pos hlam_t_pos)).mpr (transferLambda_two_mul_le_sq ht_nn)
  have hboot_ring := (doubling_bootstrap h j).1
  have hlam_n_le_Z : (transferLambda t) ^ n ≤ ringPartFn n hn_pos t := by
    have h1 := transferLambda_pow_le_ringPartFn (k := 2 * 2 ^ j)
      (by have := Nat.one_le_pow j 2 (by omega); omega) ht_nn
    have hmul : 2 * (2 * 2 ^ j) = n := by dsimp [n, doublingLen]; ring
    rw [ringPartFn_congr_m hmul _ hn_pos t] at h1
    simpa only [hmul] using h1
  have hqn_ge : 1 - x ^ 2 / 16 ≤ q ^ n := by
    have hZ_pos : 0 < ringPartFn n hn_pos t := ringPartFn_pos n hn_pos t
    have hpow_eq : q ^ n = (transferLambda (2 * t)) ^ n / ((transferLambda t) ^ n) ^ 2 := by
      dsimp only [q]; rw [div_pow, ← pow_mul, mul_comm 2 n, pow_mul]
    rw [hpow_eq]
    have hsq_le : ((transferLambda t) ^ n) ^ 2 ≤ (ringPartFn n hn_pos t) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg hlam_t_pos.le _) hlam_n_le_Z 2
    exact le_trans hboot_ring (div_le_div_of_nonneg_left (pow_nonneg hlam_2t_pos.le _)
      (sq_pos_of_pos (pow_pos hlam_t_pos _)) hsq_le)
  have hqm_ge : 1 - x ^ 2 / 8 ≤ q ^ m := by
    have h1 : q ^ (2 * n) ≤ q ^ m := pow_le_pow_of_le_one hq_pos.le hq_le1 hm2n
    have h2 : (1 - x ^ 2 / 16) ^ 2 ≤ q ^ (2 * n) := by
      rw [mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by nlinarith) hqn_ge 2
    have h3 : 1 - x ^ 2 / 8 ≤ (1 - x ^ 2 / 16) ^ 2 := by nlinarith [sq_nonneg x]
    linarith
  -- Lower bound `Z_m(2t) ≥ λ_{2t}^m` (since `m` is even)
  have hZ2t_ge : (transferLambda (2 * t)) ^ m ≤ ringPartFn m (by omega) (2 * t) := by
    obtain ⟨k, hk⟩ := heven
    have h1 := transferLambda_pow_le_ringPartFn (k := k) (by omega) ht2_nn
    have hmul : 2 * k = m := by omega
    rw [ringPartFn_congr_m hmul _ (by omega) (2 * t)] at h1
    simpa only [hmul] using h1
  -- Upper bound `Z_m(t) ≤ (1 + x^2 / 14) λ_t^m`
  have hZt_ub : ringPartFn m (by omega) t ≤ (1 + x ^ 2 / 14) * (transferLambda t) ^ m := by
    have hrat := ringPartFn_div_transferLambda_pow_at_doubling h j hnm
    have hhi : ringPartFn m (by omega) t / (transferLambda t) ^ m ≤ 1 + x ^ 2 / 14 := by
      linarith [(abs_le.mp hrat).2]
    exact (div_le_iff₀ (pow_pos hlam_t_pos m)).mp hhi
  have hZt_pos : 0 < ringPartFn m (by omega) t := ringPartFn_pos m (by omega) t
  have hqm_rew : q ^ m * ((transferLambda t) ^ m) ^ 2 = (transferLambda (2 * t)) ^ m := by
    dsimp only [q]
    rw [div_pow, ← pow_mul, mul_comm 2 m, pow_mul]
    field_simp [(pow_pos hlam_t_pos m).ne']
  have hnum_ge : (1 - x ^ 2 / 8) * ((transferLambda t) ^ m) ^ 2 ≤ ringPartFn m (by omega) (2 * t) := by
    calc (1 - x ^ 2 / 8) * ((transferLambda t) ^ m) ^ 2
        ≤ q ^ m * ((transferLambda t) ^ m) ^ 2 :=
          mul_le_mul_of_nonneg_right hqm_ge (sq_nonneg _)
      _ = (transferLambda (2 * t)) ^ m := hqm_rew
      _ ≤ ringPartFn m (by omega) (2 * t) := hZ2t_ge
  have hden_le : (ringPartFn m (by omega) t) ^ 2 ≤
      (1 + x ^ 2 / 14) ^ 2 * ((transferLambda t) ^ m) ^ 2 := by
    have := pow_le_pow_left₀ hZt_pos.le hZt_ub 2
    rwa [mul_pow] at this
  have halg : (1 - (3 / 10 : ℝ) * x ^ 2) * (1 + x ^ 2 / 14) ^ 2 ≤ 1 - x ^ 2 / 8 := by
    have hu_nn : 0 ≤ x ^ 2 := sq_nonneg x
    have hu_le1 : x ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (x ^ 2)]
  rw [ge_iff_le, le_div_iff₀ (sq_pos_of_pos hZt_pos)]
  calc (1 - (3 / 10 : ℝ) * x ^ 2) * (ringPartFn m (by omega) t) ^ 2
      ≤ (1 - (3 / 10 : ℝ) * x ^ 2) * ((1 + x ^ 2 / 14) ^ 2 * ((transferLambda t) ^ m) ^ 2) :=
        mul_le_mul_of_nonneg_left hden_le (by nlinarith)
    _ = ((1 - (3 / 10 : ℝ) * x ^ 2) * (1 + x ^ 2 / 14) ^ 2) * ((transferLambda t) ^ m) ^ 2 := by ring
    _ ≤ (1 - x ^ 2 / 8) * ((transferLambda t) ^ m) ^ 2 :=
        mul_le_mul_of_nonneg_right halg (sq_nonneg _)
    _ ≤ ringPartFn m (by omega) (2 * t) := hnum_ge

/-- Elementary helper: `x * exp(-a * x) ≤ (2 / a) * exp(-(a / 2) * x)` for `a > 0, x ≥ 0`. -/
lemma mul_exp_neg_le_half {a x : ℝ} (ha : 0 < a) (_hx : 0 ≤ x) :
    x * Real.exp (-a * x) ≤ (2 / a) * Real.exp (-(a / 2) * x) := by
  have h1 : (a / 2) * x ≤ Real.exp ((a / 2) * x) := by linarith [Real.add_one_le_exp ((a / 2) * x)]
  have h2 : x * Real.exp (-(a / 2) * x) ≤ 2 / a := by
    have hmul : (a / 2) * (x * Real.exp (-(a / 2) * x)) ≤ 1 := by
      calc (a / 2) * (x * Real.exp (-(a / 2) * x))
          = ((a / 2) * x) * Real.exp (-(a / 2) * x) := by ring
        _ ≤ Real.exp ((a / 2) * x) * Real.exp (-(a / 2) * x) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, show (a / 2) * x + -(a / 2) * x = 0 by ring, Real.exp_zero]
    rw [le_div_iff₀ ha]; linarith
  calc x * Real.exp (-a * x)
      = (x * Real.exp (-(a / 2) * x)) * Real.exp (-(a / 2) * x) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (2 / a) * Real.exp (-(a / 2) * x) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

/-- Elementary helper: `|exp u - 1| ≤ 2 * |u|` whenever `|u| ≤ 1 / 2`. -/
lemma abs_exp_sub_one_le_two_mul {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.exp u - 1| ≤ 2 * |u| := by
  have hlo : -1 / 2 ≤ u := by linarith [(abs_le.mp hu).1]
  have hhi : u ≤ 1 / 2 := by linarith [(abs_le.mp hu).2]
  by_cases h0 : 0 ≤ u
  · have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have hpos : 0 < 1 - u := by linarith
    have hexp_le : Real.exp u ≤ (1 - u)⁻¹ := by
      rw [le_inv_comm₀ (Real.exp_pos u) hpos, ← Real.exp_neg]; exact h1
    have hinv_le : (1 - u)⁻¹ ≤ 1 + 2 * u := by
      rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith
    have hge1 : 1 ≤ Real.exp u := Real.one_le_exp h0
    rw [abs_of_nonneg (by linarith), abs_of_nonneg h0]; linarith
  · push Not at h0
    have hge : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hle1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr h0.le
    rw [abs_of_nonpos (by linarith), abs_of_neg h0]; linarith

/-- Elementary helper: `exp (-2 * u) ≤ 1 - u` for `0 ≤ u ≤ 1 / 2`. -/
lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1 : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have hpos : 0 < 1 + 2 * u := by linarith
  have h2 : Real.exp (-2 * u) ≤ (1 + 2 * u)⁻¹ := by
    have : Real.exp (-2 * u) = (Real.exp (2 * u))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [this]; exact inv_anti₀ hpos h1
  have h3 : (1 + 2 * u)⁻¹ ≤ 1 - u := by
    rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith
  exact le_trans h2 h3

/-- **Even-Ring Uniform Spectral Gap, Ground-Energy Asymptotic & Singlet Rotation Bounds**:
    For every even `m ≥ 4`:
    1. `ringChainHam m` has a unique ground state with uniform gap `≥ (2 / 3) * c_rate h > 0`,
    2. `|E₀(ring_m) - m * bulkEnergy h| ≤ C_ring * exp(-(c_rate h / 2) * m)`,
    3. For every `t ≥ 3 * m`:
       `|exp(t E₀) Z_m(t) - 1| ≤ (3 / 7) * exp(-c_rate h * m)` and
       `|exp(t E₀) Re Tr(U_X e^{-t H_ring}) - 1| ≤ (3 / 7) * exp(-c_rate h * m)`. -/
theorem even_ring_gap_and_ground_asymp (h : BaseTraceHyp) :
    ∃ C_ring : ℝ, 0 < C_ring ∧
      ∀ (m : ℕ) (hm4 : 4 ≤ m), Even m →
        let hm : 0 < m := by omega
        let hR := ringChainHam_isHermitian m hm
        let E₀ := hermGroundEnergy hR
        (∃ i₀ : ChainIdx m, hR.eigenvalues i₀ = E₀ ∧
          ∀ i : ChainIdx m, i ≠ i₀ → E₀ + (2 / 3 : ℝ) * c_rate h ≤ hR.eigenvalues i) ∧
        |E₀ - (m : ℝ) * bulkEnergy h| ≤ C_ring * Real.exp (-(c_rate h / 2) * (m : ℝ)) ∧
        ∀ t : ℝ, 3 * (m : ℝ) ≤ t →
          |Real.exp (t * E₀) * ringPartFn m hm t - 1| ≤
            (3 / 7 : ℝ) * Real.exp (-c_rate h * (m : ℝ)) ∧
          |Real.exp (t * E₀) *
              (chainGlobalRot m * NormedSpace.exp (((-t : ℝ) : ℂ) • ringChainHam m hm)).trace.re - 1| ≤
            (3 / 7 : ℝ) * Real.exp (-c_rate h * (m : ℝ)) := by
  let C_ring : ℝ := 1 + (1 / (16 * (1 - h.x0))) * (2 / c_rate h)
  have h1mx : 0 < 1 - h.x0 := sub_pos.mpr h.hx0_lt
  have hcr : 0 < c_rate h := c_rate_pos h
  have hCr_pos : 0 < C_ring := by dsimp [C_ring]; positivity
  refine ⟨C_ring, hCr_pos, fun m hm4 heven => ?_⟩
  intro hm hR E₀
  let j : ℕ := Nat.log 2 (m / 4)
  let n : ℕ := doublingLen j
  let t_j : ℝ := doublingTime j
  let x : ℝ := h.x0 ^ (2 ^ j)
  have hm4_ne : m / 4 ≠ 0 := by omega
  have h2j_le : 2 ^ j ≤ m / 4 := Nat.pow_log_le_self 2 hm4_ne
  have hlt_2j1 : m / 4 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m / 4)
  have hnm : n ≤ m := by dsimp [n, doublingLen]; omega
  have hm2n : m ≤ 2 * n := by dsimp [n, doublingLen]; rw [pow_succ] at hlt_2j1; omega
  have ht_pos : 0 < t_j := doublingTime_pos j
  have ht_le_3m : t_j ≤ 3 * (m : ℝ) := by
    dsimp [t_j, doublingTime]
    have : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
    linarith
  have hx_pos : 0 < x := pow_pos h.hx0_pos _
  have hx_lt1 : x < 1 := pow_lt_one₀ h.hx0_pos.le h.hx0_lt (by positivity)
  have hx2_eq : x ^ 2 = Real.exp (-(2 * c_rate h) * (n : ℝ)) := x0_pow_sq_eq_exp h j
  have hx2_le_m : x ^ 2 ≤ Real.exp (-c_rate h * (m : ℝ)) := by
    rw [hx2_eq]; refine Real.exp_le_exp.mpr ?_
    have : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hm2n
    nlinarith
  have hF_ge := ringPartFn_squaring_even h hm4 heven
  dsimp only at hF_ge
  set F : ℝ := ringPartFn m hm (2 * t_j) / (ringPartFn m hm t_j) ^ 2
  have hF_gt : (1 / 2 : ℝ) < F := by nlinarith [sq_nonneg x]
  have hF_ge710 : (7 / 10 : ℝ) ≤ F := by nlinarith [sq_nonneg x]
  have h1mF_div : (1 - F) / F ≤ (3 / 7 : ℝ) * x ^ 2 := by
    rw [div_le_iff₀ (by linarith : 0 < F)]
    nlinarith [sq_nonneg x]
  obtain ⟨i₀, hi₀, hS_le, hZt_lb, hZt_ub, hnorm_t, hrot_t⟩ :=
    herm_unique_ground_and_rot_of_squaring hR ht_pos.le hF_gt
  -- (1) Uniform spectral gap
  have hgap : ∀ i : ChainIdx m, i ≠ i₀ → E₀ + (2 / 3 : ℝ) * c_rate h ≤ hR.eigenvalues i := by
    intro i hi
    have hterm : Real.exp (-t_j * (hR.eigenvalues i - E₀)) ≤ (1 - F) / F :=
      le_trans (Finset.single_le_sum (f := fun k : ChainIdx m => Real.exp (-t_j * (hR.eigenvalues k - E₀)))
        (fun k _ => (Real.exp_pos _).le)
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)) hS_le
    have hlt : Real.exp (-t_j * (hR.eigenvalues i - E₀)) < x ^ 2 := by
      have : (3 / 7 : ℝ) * x ^ 2 < x ^ 2 := by nlinarith [sq_pos_of_pos hx_pos]
      linarith
    rw [hx2_eq, Real.exp_lt_exp] at hlt
    have ht_eq : t_j = 3 * (n : ℝ) := rfl
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (doublingLen_pos j)
    rw [ht_eq] at hlt
    nlinarith
  -- (2) Ground-energy asymptotic
  have hrat := ringPartFn_div_transferLambda_pow_at_doubling h j hnm
  dsimp only at hrat
  have hlam_pow : (transferLambda t_j) ^ m = Real.exp (-t_j * (m : ℝ) * eOfTime t_j) :=
    transferLambda_pow_eq_exp_eOfTime ht_pos m
  have hZt_lo2 : (1 - x ^ 2 / 14) * Real.exp (-t_j * (m : ℝ) * eOfTime t_j) ≤ ringPartFn m hm t_j := by
    rw [← hlam_pow]
    have h1 := (abs_le.mp hrat).1
    exact (le_div_iff₀ (pow_pos (transferLambda_pos ht_pos.le) m)).mp (by linarith)
  have hZt_hi2 : ringPartFn m hm t_j ≤ (1 + x ^ 2 / 14) * Real.exp (-t_j * (m : ℝ) * eOfTime t_j) := by
    rw [← hlam_pow]
    have h1 := (abs_le.mp hrat).2
    exact (div_le_iff₀ (pow_pos (transferLambda_pos ht_pos.le) m)).mp (by linarith)
  have hE_diff_et : |E₀ - (m : ℝ) * eOfTime t_j| ≤ x ^ 2 := by
    have hup : (m : ℝ) * eOfTime t_j - E₀ ≤ x ^ 2 := by
      have h1 : Real.exp (-t_j * E₀) ≤ Real.exp (x ^ 2 / 14 - t_j * (m : ℝ) * eOfTime t_j) := by
        calc Real.exp (-t_j * E₀)
            ≤ ringPartFn m hm t_j := hZt_lb
          _ ≤ (1 + x ^ 2 / 14) * Real.exp (-t_j * (m : ℝ) * eOfTime t_j) := hZt_hi2
          _ ≤ Real.exp (x ^ 2 / 14) * Real.exp (-t_j * (m : ℝ) * eOfTime t_j) :=
              mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (x ^ 2 / 14)]) (Real.exp_pos _).le
          _ = Real.exp (x ^ 2 / 14 - t_j * (m : ℝ) * eOfTime t_j) := by
              rw [← Real.exp_add]; congr 1; ring
      have h2 := Real.exp_le_exp.mp h1
      have ht12 : (12 : ℝ) ≤ t_j := doublingTime_ge_twelve j
      nlinarith [sq_nonneg x]
    have hlo : E₀ - (m : ℝ) * eOfTime t_j ≤ x ^ 2 := by
      have hFinv_le : F⁻¹ ≤ 1 + (3 / 7 : ℝ) * x ^ 2 := by
        have h1 : F⁻¹ - 1 = (1 - F) / F := by field_simp [(by linarith : F ≠ 0)]
        linarith
      have h1 : Real.exp (-(x ^ 2 / 7) - t_j * (m : ℝ) * eOfTime t_j) ≤
          Real.exp ((3 / 7 : ℝ) * x ^ 2 - t_j * E₀) := by
        calc Real.exp (-(x ^ 2 / 7) - t_j * (m : ℝ) * eOfTime t_j)
            = Real.exp (-2 * (x ^ 2 / 14)) * Real.exp (-t_j * (m : ℝ) * eOfTime t_j) := by
                rw [← Real.exp_add]; congr 1; ring
          _ ≤ (1 - x ^ 2 / 14) * Real.exp (-t_j * (m : ℝ) * eOfTime t_j) :=
                mul_le_mul_of_nonneg_right
                  (exp_neg_two_mul_le_one_sub (by positivity) (by nlinarith)) (Real.exp_pos _).le
          _ ≤ ringPartFn m hm t_j := hZt_lo2
          _ ≤ F⁻¹ * Real.exp (-t_j * E₀) := hZt_ub
          _ ≤ (1 + (3 / 7 : ℝ) * x ^ 2) * Real.exp (-t_j * E₀) :=
                mul_le_mul_of_nonneg_right hFinv_le (Real.exp_pos _).le
          _ ≤ Real.exp ((3 / 7 : ℝ) * x ^ 2) * Real.exp (-t_j * E₀) :=
                mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ((3 / 7 : ℝ) * x ^ 2)]) (Real.exp_pos _).le
          _ = Real.exp ((3 / 7 : ℝ) * x ^ 2 - t_j * E₀) := by
                rw [← Real.exp_add]; congr 1; ring
      have h2 := Real.exp_le_exp.mp h1
      have ht12 : (12 : ℝ) ≤ t_j := doublingTime_ge_twelve j
      nlinarith only [h2, ht12, sq_nonneg x]
    exact abs_le.mpr ⟨by linarith only [hup], by linarith only [hlo]⟩
  have hbulk := bulkEnergy_sub_eOfTime_bounds h j
  have hE_asymp : |E₀ - (m : ℝ) * bulkEnergy h| ≤ C_ring * Real.exp (-(c_rate h / 2) * (m : ℝ)) := by
    have hsplit : E₀ - (m : ℝ) * bulkEnergy h =
        (E₀ - (m : ℝ) * eOfTime t_j) - (m : ℝ) * (bulkEnergy h - eOfTime t_j) := by ring
    have hexp_le_half : Real.exp (-c_rate h * (m : ℝ)) ≤ Real.exp (-(c_rate h / 2) * (m : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hcr, Nat.cast_nonneg (α := ℝ) m])
    have hm_exp : (m : ℝ) * Real.exp (-c_rate h * (m : ℝ)) ≤
        (2 / c_rate h) * Real.exp (-(c_rate h / 2) * (m : ℝ)) :=
      mul_exp_neg_le_half hcr (Nat.cast_nonneg m)
    have h2 : |(m : ℝ) * (bulkEnergy h - eOfTime t_j)| ≤
        (1 / (16 * (1 - h.x0))) * (2 / c_rate h) * Real.exp (-(c_rate h / 2) * (m : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonneg hbulk.1]
      calc (m : ℝ) * (bulkEnergy h - eOfTime t_j)
          ≤ (m : ℝ) * ((1 / (16 * (1 - h.x0))) * Real.exp (-(2 * c_rate h) * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hbulk.2 (Nat.cast_nonneg m)
        _ = (1 / (16 * (1 - h.x0))) * ((m : ℝ) * x ^ 2) := by rw [← hx2_eq]; ring
        _ ≤ (1 / (16 * (1 - h.x0))) * ((m : ℝ) * Real.exp (-c_rate h * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx2_le_m (Nat.cast_nonneg m)) (by positivity)
        _ ≤ (1 / (16 * (1 - h.x0))) * ((2 / c_rate h) * Real.exp (-(c_rate h / 2) * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hm_exp (by positivity)
        _ = (1 / (16 * (1 - h.x0))) * (2 / c_rate h) * Real.exp (-(c_rate h / 2) * (m : ℝ)) := by ring
    calc |E₀ - (m : ℝ) * bulkEnergy h|
        ≤ |E₀ - (m : ℝ) * eOfTime t_j| + |(m : ℝ) * (bulkEnergy h - eOfTime t_j)| := by
          rw [hsplit]; exact abs_sub _ _
      _ ≤ Real.exp (-(c_rate h / 2) * (m : ℝ)) +
            (1 / (16 * (1 - h.x0))) * (2 / c_rate h) * Real.exp (-(c_rate h / 2) * (m : ℝ)) :=
          add_le_add (le_trans hE_diff_et (le_trans hx2_le_m hexp_le_half)) h2
      _ = C_ring * Real.exp (-(c_rate h / 2) * (m : ℝ)) := by dsimp [C_ring]; ring
  -- (3) Normalized trace and rotation trace at all `t ≥ 3 * m`
  refine ⟨⟨i₀, hi₀, hgap⟩, hE_asymp, fun t ht => ?_⟩
  have httj : t_j ≤ t := le_trans ht_le_3m ht
  have h1mF_m : (1 - F) / F ≤ (3 / 7 : ℝ) * Real.exp (-c_rate h * (m : ℝ)) :=
    le_trans h1mF_div (mul_le_mul_of_nonneg_left hx2_le_m (by norm_num))
  have hZ_b := hnorm_t t httj
  rw [← ringPartFn_eq_partFn] at hZ_b
  have hU_nn : 0 ≤ (chainGlobalRot m * hermExp hR t_j).trace.re := by
    rw [hermExp_eq_matrix_exp hR t_j, ← Complex.ofReal_neg]
    exact ringChain_rot_trace_nonneg m hm heven ht_pos.le
  have hU_b := hrot_t (chainGlobalRot m) (chainGlobalRot_isHermitian m) (chainGlobalRot_mul_self m)
    (chainGlobalRot_comm_ringChainHam m hm) hU_nn t httj
  rw [hermExp_eq_matrix_exp hR t, ← Complex.ofReal_neg] at hU_b
  have hU_b' : |Real.exp (t * E₀) *
      (chainGlobalRot m * NormedSpace.exp (((-t : ℝ) : ℂ) • ringChainHam m hm)).trace.re - 1| ≤
      (1 - F) / F := hU_b
  have hZ_b1 : 1 ≤ Real.exp (t * E₀) * ringPartFn m hm t := hZ_b.1
  have hZ_b2 : Real.exp (t * E₀) * ringPartFn m hm t ≤ 1 + (1 - F) / F := hZ_b.2
  exact ⟨abs_le.mpr ⟨by linarith only [hZ_b1, Real.exp_pos (-c_rate h * (m : ℝ))],
      by linarith only [hZ_b2, h1mF_m]⟩,
    le_trans hU_b' h1mF_m⟩

/-- **Open-Chain Normalized Trace and Singlet Rotation Bounds at `t ≥ 3 * m`**:
    For every `m ≥ 4` and `t ≥ 3 * m`,
    `|exp(t E(B_m)) Y_m(t) - 1| ≤ exp(-(c_rate h / 2) * m)` and
    `|exp(t E(B_m)) Re Tr(U_X e^{-t B_m}) - 1| ≤ exp(-(c_rate h / 2) * m)`. -/
theorem openChain_normalized_trace_and_rot (h : BaseTraceHyp) {m : ℕ} (hm4 : 4 ≤ m)
    {t : ℝ} (ht : 3 * (m : ℝ) ≤ t) :
    let hO := openChainHam_isHermitian m
    let E₀ := hermGroundEnergy hO
    |Real.exp (t * E₀) * openPartFn m t - 1| ≤ Real.exp (-(c_rate h / 2) * (m : ℝ)) ∧
    |Real.exp (t * E₀) *
        (chainGlobalRot m * NormedSpace.exp (((-t : ℝ) : ℂ) • openChainHam m)).trace.re - 1| ≤
      Real.exp (-(c_rate h / 2) * (m : ℝ)) := by
  intro hO E₀
  let j : ℕ := Nat.log 2 (m / 4)
  let n : ℕ := doublingLen j
  let t_j : ℝ := doublingTime j
  let x : ℝ := h.x0 ^ (2 ^ j)
  have hm4_ne : m / 4 ≠ 0 := by omega
  have h2j_le : 2 ^ j ≤ m / 4 := Nat.pow_log_le_self 2 hm4_ne
  have hlt_2j1 : m / 4 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m / 4)
  have hnm : n ≤ m := by dsimp [n, doublingLen]; omega
  have hm2n : m ≤ 2 * n := by dsimp [n, doublingLen]; rw [pow_succ] at hlt_2j1; omega
  have ht_pos : 0 < t_j := doublingTime_pos j
  have httj : t_j ≤ t := by
    have : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
    have : t_j ≤ 3 * (m : ℝ) := by dsimp [t_j, doublingTime]; linarith
    linarith
  have hx_pos : 0 < x := pow_pos h.hx0_pos _
  have hx_lt1 : x < 1 := pow_lt_one₀ h.hx0_pos.le h.hx0_lt (by positivity)
  have hF_ge := openPartFn_squaring_at_length h j (by dsimp [n, doublingLen] at hnm; exact hnm)
    (by dsimp [n, doublingLen] at hm2n; exact hm2n)
  dsimp only at hF_ge
  set F : ℝ := openPartFn m (2 * t_j) / (openPartFn m t_j) ^ 2
  have hF_ge' : 1 - (9 / 40 : ℝ) * x ≤ F := hF_ge
  have hF_gt : (1 / 2 : ℝ) < F := by linarith only [hF_ge', hx_lt1]
  have h1mF_le_x : (1 - F) / F ≤ x := by
    rw [div_le_iff₀ (by linarith only [hF_gt] : 0 < F)]
    have hF31 : (31 / 40 : ℝ) ≤ F := by linarith only [hF_ge', hx_lt1]
    nlinarith only [hF_ge', hF31, hx_pos]
  have hx_le_exp : x ≤ Real.exp (-(c_rate h / 2) * (m : ℝ)) := by
    have hx_eq : x = Real.exp (-c_rate h * (n : ℝ)) := x0_pow_eq_exp h j
    rw [hx_eq]; refine Real.exp_le_exp.mpr ?_
    have : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hm2n
    have hcr := c_rate_pos h
    nlinarith only [this, hcr]
  obtain ⟨_, _, _, _, _, hnorm_t, hrot_t⟩ :=
    herm_unique_ground_and_rot_of_squaring hO ht_pos.le
      (by dsimp only [F] at hF_gt; simpa only [openPartFn_eq_partFn] using hF_gt)
  have hZ_b := hnorm_t t httj
  rw [← openPartFn_eq_partFn] at hZ_b
  have hU_nn : 0 ≤ (chainGlobalRot m * hermExp hO t_j).trace.re := by
    rw [hermExp_eq_matrix_exp hO t_j, ← Complex.ofReal_neg]
    exact openChain_rot_trace_nonneg m ht_pos.le
  have hU_b := hrot_t (chainGlobalRot m) (chainGlobalRot_isHermitian m) (chainGlobalRot_mul_self m)
    (chainGlobalRot_comm_openChainHam m) hU_nn t httj
  rw [hermExp_eq_matrix_exp hO t, ← Complex.ofReal_neg, ← openPartFn_eq_partFn, ← openPartFn_eq_partFn] at hU_b
  change |Real.exp (t * E₀) *
      (chainGlobalRot m * NormedSpace.exp (((-t : ℝ) : ℂ) • openChainHam m)).trace.re - 1| ≤
    (1 - F) / F at hU_b
  change 1 ≤ Real.exp (t * E₀) * openPartFn m t ∧
    Real.exp (t * E₀) * openPartFn m t ≤ 1 + (1 - F) / F at hZ_b
  exact ⟨abs_le.mpr ⟨by linarith only [hZ_b.1, Real.exp_pos (-(c_rate h / 2) * (m : ℝ))],
      by linarith only [hZ_b.2, h1mF_le_x, hx_le_exp]⟩,
    le_trans hU_b (le_trans h1mF_le_x hx_le_exp)⟩

/-- Helper combining `|exp(t * E₀) * X - 1| ≤ δ₁` and `t * |E₀ - E_ref| ≤ δ₂` (`δ₂ ≤ 1/2`):
    `|exp(t * E_ref) * X - 1| ≤ δ₁ + 2 * δ₂ * (1 + δ₁)`. -/
private lemma abs_exp_shift_mul_sub_one {t E₀ E_ref X δ₁ δ₂ : ℝ}
    (h1 : |Real.exp (t * E₀) * X - 1| ≤ δ₁)
    (h2 : |t * (E_ref - E₀)| ≤ δ₂) (hδ₂ : δ₂ ≤ 1 / 2) :
    |Real.exp (t * E_ref) * X - 1| ≤ δ₁ + 2 * δ₂ * (1 + δ₁) := by
  have hrew : Real.exp (t * E_ref) * X - 1 =
      (Real.exp (t * E₀) * X - 1) +
      (Real.exp (t * (E_ref - E₀)) - 1) * (Real.exp (t * E₀) * X) := by
    have hexp : Real.exp (t * (E_ref - E₀)) * Real.exp (t * E₀) = Real.exp (t * E_ref) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination -X * hexp
  have hδ₁_nn : 0 ≤ δ₁ := le_trans (abs_nonneg _) h1
  have hX_abs : |Real.exp (t * E₀) * X| ≤ 1 + δ₁ := by
    have htr := abs_add_le (Real.exp (t * E₀) * X - 1) 1
    have hsub : Real.exp (t * E₀) * X - 1 + 1 = Real.exp (t * E₀) * X := by ring
    rw [hsub, abs_one] at htr
    linarith only [htr, h1]
  have hexp_diff : |Real.exp (t * (E_ref - E₀)) - 1| ≤ 2 * δ₂ :=
    le_trans (abs_exp_sub_one_le_two_mul (le_trans h2 hδ₂)) (by linarith)
  calc |Real.exp (t * E_ref) * X - 1|
      ≤ |Real.exp (t * E₀) * X - 1| +
          |(Real.exp (t * (E_ref - E₀)) - 1) * (Real.exp (t * E₀) * X)| := by
        rw [hrew]; exact abs_add_le _ _
    _ = |Real.exp (t * E₀) * X - 1| +
          |Real.exp (t * (E_ref - E₀)) - 1| * |Real.exp (t * E₀) * X| := by rw [abs_mul]
    _ ≤ δ₁ + (2 * δ₂) * (1 + δ₁) :=
        add_le_add h1 (mul_le_mul hexp_diff hX_abs (abs_nonneg _) (by linarith [abs_nonneg (t * (E_ref - E₀))]))

/-- **Linear-Scale Normalized Trace Bounds (Ordinary, Rotated, Twisted & Twisted-Rotated)**:
    There is a uniform decay rate `c_dec > 0` (depending only on `h : BaseTraceHyp`) such that
    for ANY fixed time ratio `α ≥ 6`, there exists `L_α ≥ 8` such that for ALL `L ≥ L_α`,
    setting `t = α * L` and `k₀ = 2 * (L / 2)`:
    - `|exp(t k₀ e) Z_{k₀}(t) - 1| ≤ exp(-c_dec L)`,
    - `|exp(t k₀ e) Re Tr(U_X e^{-t H_ring}) - 1| ≤ exp(-c_dec L)`,
    - `|exp(t k₀ e) Ẑ_{k₀}(t) - 1| ≤ 5 exp(-c_dec L)`,
    - `|exp(t k₀ e) Re Tr(U_X e^{-t H_twist}) - 1| ≤ 5 exp(-c_dec L)`. -/
theorem linear_scale_ring_and_twist_traces (h : BaseTraceHyp) :
    ∃ c_dec : ℝ, 0 < c_dec ∧
      ∀ α : ℝ, 6 ≤ α →
        ∃ (L_α : ℕ) (_hL_α : 8 ≤ L_α),
          ∀ (L : ℕ) (_hL : L_α ≤ L),
            let t : ℝ := α * (L : ℝ)
            let k₀ : ℕ := 2 * (L / 2)
            have hk₀ : 0 < k₀ := by dsimp [k₀]; omega
            |Real.exp (t * (k₀ : ℝ) * bulkEnergy h) * ringPartFn k₀ hk₀ t - 1| ≤
              Real.exp (-c_dec * (L : ℝ)) ∧
            |Real.exp (t * (k₀ : ℝ) * bulkEnergy h) *
                (chainGlobalRot k₀ * NormedSpace.exp (((-t : ℝ) : ℂ) • ringChainHam k₀ hk₀)).trace.re - 1| ≤
              Real.exp (-c_dec * (L : ℝ)) ∧
            |Real.exp (t * (k₀ : ℝ) * bulkEnergy h) * twistedRingPartFn k₀ hk₀ t - 1| ≤
              5 * Real.exp (-c_dec * (L : ℝ)) ∧
            |Real.exp (t * (k₀ : ℝ) * bulkEnergy h) *
                (chainGlobalRot k₀ * NormedSpace.exp (((-t : ℝ) : ℂ) • twistedRingChainHam k₀ hk₀)).trace.re - 1| ≤
              5 * Real.exp (-c_dec * (L : ℝ)) := by
  obtain ⟨C_ring, hCr_pos, hring⟩ := even_ring_gap_and_ground_asymp h
  obtain ⟨C_b, c_b, hCb_pos, hcb_pos, hopen_asymp⟩ := openChainGroundEnergy_asymp h
  let c_dec : ℝ := min (c_rate h / 12) (c_b / 6)
  have hc_dec_pos : 0 < c_dec := lt_min (by linarith [c_rate_pos h]) (by linarith)
  refine ⟨c_dec, hc_dec_pos, fun α hα => ?_⟩
  let C_tot : ℝ := max C_ring C_b
  have hCtot_pos : 0 < C_tot := lt_of_lt_of_le hCr_pos (le_max_left _ _)
  let M_α : ℝ := max 32 (4 + 8 * α * C_tot / c_dec)
  have hMα_pos : 0 < M_α := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let L_α : ℕ := max 8 (Nat.ceil (Real.log M_α / c_dec) + 1)
  refine ⟨L_α, le_max_left _ _, fun L hL => ?_⟩
  intro t k₀ hk₀
  have hL8 : 8 ≤ L := le_trans (le_max_left _ _) hL
  have hk₀_even : Even k₀ := ⟨L / 2, by dsimp [k₀]; omega⟩
  have hk₀_ge4 : 4 ≤ k₀ := by dsimp [k₀]; omega
  have hk₀_ge_half : (L : ℝ) / 2 ≤ (k₀ : ℝ) := by
    have : L ≤ 2 * k₀ := by dsimp [k₀]; omega
    have : (L : ℝ) ≤ 2 * (k₀ : ℝ) := by exact_mod_cast this
    linarith
  have hk₀_le_L : (k₀ : ℝ) ≤ (L : ℝ) := by
    have : k₀ ≤ L := by dsimp [k₀]; omega
    exact_mod_cast this
  have ht_pos : 0 < t := mul_pos (by linarith) (Nat.cast_pos.mpr (by omega))
  have hL_ge_log : Real.log M_α / c_dec ≤ (L : ℝ) := by
    have h1 : Nat.ceil (Real.log M_α / c_dec) ≤ L := le_trans (by omega) (le_trans (le_max_right _ _) hL)
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
  have hM_exp : M_α * Real.exp (-c_dec * (L : ℝ)) ≤ 1 := by
    have hle : Real.exp (-c_dec * (L : ℝ)) ≤ M_α⁻¹ := by
      have harg : -c_dec * (L : ℝ) ≤ -Real.log M_α := by
        have := mul_le_mul_of_nonneg_left hL_ge_log hc_dec_pos.le
        rw [mul_div_cancel₀ _ hc_dec_pos.ne'] at this; linarith
      calc Real.exp (-c_dec * (L : ℝ))
          ≤ Real.exp (-Real.log M_α) := Real.exp_le_exp.mpr harg
        _ = M_α⁻¹ := by rw [Real.exp_neg, Real.exp_log hMα_pos]
    calc M_α * Real.exp (-c_dec * (L : ℝ)) ≤ M_α * M_α⁻¹ := mul_le_mul_of_nonneg_left hle hMα_pos.le
      _ = 1 := mul_inv_cancel₀ hMα_pos.ne'
  set ε : ℝ := Real.exp (-c_dec * (L : ℝ))
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_le32 : ε ≤ 1 / 32 := by
    have h32 : (32 : ℝ) * ε ≤ 1 := le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε_pos.le) hM_exp
    linarith
  have hL_exp3 : (L : ℝ) * Real.exp (-(3 * c_dec) * (L : ℝ)) ≤ (1 / c_dec) * ε ^ 2 := by
    have hlin : c_dec * (L : ℝ) ≤ Real.exp (c_dec * (L : ℝ)) := by
      linarith [Real.add_one_le_exp (c_dec * (L : ℝ))]
    have hbound1 : (L : ℝ) * Real.exp (-c_dec * (L : ℝ)) ≤ 1 / c_dec := by
      have hmul : c_dec * ((L : ℝ) * Real.exp (-c_dec * (L : ℝ))) ≤ 1 := by
        calc c_dec * ((L : ℝ) * Real.exp (-c_dec * (L : ℝ)))
            = (c_dec * (L : ℝ)) * Real.exp (-c_dec * (L : ℝ)) := by ring
          _ ≤ Real.exp (c_dec * (L : ℝ)) * Real.exp (-c_dec * (L : ℝ)) :=
              mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, show c_dec * (L : ℝ) + -c_dec * (L : ℝ) = 0 by ring, Real.exp_zero]
      rw [le_div_iff₀ hc_dec_pos]; linarith
    calc (L : ℝ) * Real.exp (-(3 * c_dec) * (L : ℝ))
        = ((L : ℝ) * Real.exp (-c_dec * (L : ℝ))) * ε ^ 2 := by
            dsimp [ε]; rw [sq, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ (1 / c_dec) * ε ^ 2 := mul_le_mul_of_nonneg_right hbound1 (sq_nonneg _)
  have hM_comb : (1 + 4 * α * C_tot / c_dec) * ε ^ 2 ≤ (1 / 2 : ℝ) * ε := by
    have hleM : 2 * (1 + 4 * α * C_tot / c_dec) ≤ M_α := by
      have h1 : 4 + 8 * α * C_tot / c_dec ≤ M_α := le_max_right _ _
      have h2 : 2 * (1 + 4 * α * C_tot / c_dec) = 2 + 8 * α * C_tot / c_dec := by ring
      linarith only [h1, h2]
    have h1 : (2 * (1 + 4 * α * C_tot / c_dec)) * ε ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right hleM hε_pos.le) hM_exp
    nlinarith only [h1, hε_pos]
  have hfour : ∀ (m : ℕ) (hm4 : 4 ≤ m), Even m → (L : ℝ) / 2 ≤ (m : ℝ) → (m : ℝ) ≤ 2 * (L : ℝ) →
      let hm : 0 < m := by omega
      |Real.exp (t * (m : ℝ) * bulkEnergy h) * ringPartFn m hm t - 1| ≤ (1 / 2 : ℝ) * ε ∧
      |Real.exp (t * (m : ℝ) * bulkEnergy h) *
          (chainGlobalRot m * NormedSpace.exp (((-t : ℝ) : ℂ) • ringChainHam m hm)).trace.re - 1| ≤
        (1 / 2 : ℝ) * ε ∧
      |Real.exp (t * ((m : ℝ) * bulkEnergy h + 2 * boundaryEnergy h)) * openPartFn m t - 1| ≤
        (1 / 2 : ℝ) * ε ∧
      |Real.exp (t * ((m : ℝ) * bulkEnergy h + 2 * boundaryEnergy h)) *
          (chainGlobalRot m * NormedSpace.exp (((-t : ℝ) : ℂ) • openChainHam m)).trace.re - 1| ≤
        (1 / 2 : ℝ) * ε := by
    intro m hm4 hmeven hm_lo hm_hi hm
    have ht_ge3m : 3 * (m : ℝ) ≤ t := by dsimp [t]; nlinarith only [hα, hm_hi]
    have h3c_cr : 3 * c_dec * (L : ℝ) ≤ (c_rate h / 2) * (m : ℝ) := by
      have : c_dec ≤ c_rate h / 12 := min_le_left _ _
      nlinarith only [this, hm_lo, hc_dec_pos]
    have h3c_cb : 3 * c_dec * (L : ℝ) ≤ c_b * (m : ℝ) := by
      have : c_dec ≤ c_b / 6 := min_le_right _ _
      nlinarith only [this, hm_lo, hc_dec_pos]
    have hexp_cr : Real.exp (-(c_rate h / 2) * (m : ℝ)) ≤ Real.exp (-(3 * c_dec) * (L : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith only [h3c_cr])
    have hexp_cb : Real.exp (-c_b * (m : ℝ)) ≤ Real.exp (-(3 * c_dec) * (L : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith only [h3c_cb])
    have hexp_3_le_2 : Real.exp (-(3 * c_dec) * (L : ℝ)) ≤ ε ^ 2 := by
      dsimp [ε]; rw [sq, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      nlinarith only [hc_dec_pos, this]
    have hδ₂_val : α * C_tot * (1 / c_dec) * ε ^ 2 ≤ 1 / 2 := by
      have h1 : (4 * α * C_tot / c_dec) * ε ^ 2 ≤ (1 / 2 : ℝ) * ε := by
        nlinarith only [hM_comb, sq_nonneg ε]
      have hrew : α * C_tot * (1 / c_dec) * ε ^ 2 = (1 / 4 : ℝ) * ((4 * α * C_tot / c_dec) * ε ^ 2) := by
        ring
      rw [hrew]; linarith only [h1, hε_le32]
    have hcomb_bound : ε ^ 2 + 2 * (α * C_tot * (1 / c_dec) * ε ^ 2) * (1 + ε ^ 2) ≤ (1 / 2 : ℝ) * ε := by
      have h1p : 1 + ε ^ 2 ≤ 2 := by nlinarith only [hε_pos, hε_le32]
      have hrew : ε ^ 2 + 2 * (α * C_tot * (1 / c_dec) * ε ^ 2) * 2 =
          (1 + 4 * α * C_tot / c_dec) * ε ^ 2 := by ring
      have hnn : 0 ≤ 2 * (α * C_tot * (1 / c_dec) * ε ^ 2) := by positivity
      calc ε ^ 2 + 2 * (α * C_tot * (1 / c_dec) * ε ^ 2) * (1 + ε ^ 2)
          ≤ ε ^ 2 + 2 * (α * C_tot * (1 / c_dec) * ε ^ 2) * 2 :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left h1p hnn)
        _ = (1 + 4 * α * C_tot / c_dec) * ε ^ 2 := hrew
        _ ≤ (1 / 2 : ℝ) * ε := hM_comb
    -- Ring bounds
    obtain ⟨_, hE_ring, hring_t⟩ := hring m hm4 hmeven
    obtain ⟨hR1, hR2⟩ := hring_t t ht_ge3m
    have hR_tail : (3 / 7 : ℝ) * Real.exp (-c_rate h * (m : ℝ)) ≤ ε ^ 2 := by
      have hle : Real.exp (-c_rate h * (m : ℝ)) ≤ Real.exp (-(c_rate h / 2) * (m : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith only [c_rate_pos h, Nat.cast_nonneg (α := ℝ) m])
      have htr := le_trans hle (le_trans hexp_cr hexp_3_le_2)
      linarith only [htr, Real.exp_pos (-c_rate h * (m : ℝ))]
    have hR_shift : |t * ((m : ℝ) * bulkEnergy h - hermGroundEnergy (ringChainHam_isHermitian m hm))| ≤
        α * C_tot * (1 / c_dec) * ε ^ 2 := by
      rw [abs_mul, abs_of_pos ht_pos, abs_sub_comm]
      calc t * |hermGroundEnergy (ringChainHam_isHermitian m hm) - (m : ℝ) * bulkEnergy h|
          ≤ (α * (L : ℝ)) * (C_ring * Real.exp (-(c_rate h / 2) * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hE_ring ht_pos.le
        _ ≤ (α * (L : ℝ)) * (C_tot * Real.exp (-(3 * c_dec) * (L : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (le_max_left _ _) hexp_cr (Real.exp_pos _).le hCtot_pos.le) ht_pos.le
        _ = α * C_tot * ((L : ℝ) * Real.exp (-(3 * c_dec) * (L : ℝ))) := by ring
        _ ≤ α * C_tot * ((1 / c_dec) * ε ^ 2) :=
            mul_le_mul_of_nonneg_left hL_exp3 (by positivity)
        _ = α * C_tot * (1 / c_dec) * ε ^ 2 := by ring
    have hring_norm1 : |Real.exp (t * (m : ℝ) * bulkEnergy h) * ringPartFn m hm t - 1| ≤ (1 / 2 : ℝ) * ε := by
      have := abs_exp_shift_mul_sub_one (le_trans hR1 hR_tail) hR_shift hδ₂_val
      simpa only [mul_assoc] using le_trans this hcomb_bound
    have hring_norm2 : |Real.exp (t * (m : ℝ) * bulkEnergy h) *
        (chainGlobalRot m * NormedSpace.exp (((-t : ℝ) : ℂ) • ringChainHam m hm)).trace.re - 1| ≤
        (1 / 2 : ℝ) * ε := by
      have := abs_exp_shift_mul_sub_one (le_trans hR2 hR_tail) hR_shift hδ₂_val
      simpa only [mul_assoc] using le_trans this hcomb_bound
    -- Open-chain bounds
    obtain ⟨hO1, hO2⟩ := openChain_normalized_trace_and_rot h hm4 ht_ge3m
    have hO_tail : Real.exp (-(c_rate h / 2) * (m : ℝ)) ≤ ε ^ 2 := le_trans hexp_cr hexp_3_le_2
    have hE_open := hopen_asymp m (by omega)
    rw [← hermGroundEnergy_openChainHam m] at hE_open
    have hO_shift : |t * (((m : ℝ) * bulkEnergy h + 2 * boundaryEnergy h) -
        hermGroundEnergy (openChainHam_isHermitian m))| ≤ α * C_tot * (1 / c_dec) * ε ^ 2 := by
      rw [abs_mul, abs_of_pos ht_pos, abs_sub_comm]
      calc t * |hermGroundEnergy (openChainHam_isHermitian m) - ((m : ℝ) * bulkEnergy h + 2 * boundaryEnergy h)|
          ≤ (α * (L : ℝ)) * (C_b * Real.exp (-c_b * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hE_open ht_pos.le
        _ ≤ (α * (L : ℝ)) * (C_tot * Real.exp (-(3 * c_dec) * (L : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (le_max_right _ _) hexp_cb (Real.exp_pos _).le hCtot_pos.le) ht_pos.le
        _ = α * C_tot * ((L : ℝ) * Real.exp (-(3 * c_dec) * (L : ℝ))) := by ring
        _ ≤ α * C_tot * ((1 / c_dec) * ε ^ 2) :=
            mul_le_mul_of_nonneg_left hL_exp3 (by positivity)
        _ = α * C_tot * (1 / c_dec) * ε ^ 2 := by ring
    have hopen_norm1 : |Real.exp (t * ((m : ℝ) * bulkEnergy h + 2 * boundaryEnergy h)) * openPartFn m t - 1| ≤
        (1 / 2 : ℝ) * ε :=
      le_trans (abs_exp_shift_mul_sub_one (le_trans hO1 hO_tail) hO_shift hδ₂_val) hcomb_bound
    have hopen_norm2 : |Real.exp (t * ((m : ℝ) * bulkEnergy h + 2 * boundaryEnergy h)) *
        (chainGlobalRot m * NormedSpace.exp (((-t : ℝ) : ℂ) • openChainHam m)).trace.re - 1| ≤
        (1 / 2 : ℝ) * ε :=
      le_trans (abs_exp_shift_mul_sub_one (le_trans hO2 hO_tail) hO_shift hδ₂_val) hcomb_bound
    exact ⟨hring_norm1, hring_norm2, hopen_norm1, hopen_norm2⟩
  obtain ⟨hR1_k, hR2_k, hO1_k, hO2_k⟩ := hfour k₀ hk₀_ge4 hk₀_even hk₀_ge_half (by linarith)
  obtain ⟨hR1_2k, hR2_2k, hO1_2k, hO2_2k⟩ :=
    hfour (2 * k₀) (by omega) ⟨k₀, by omega⟩ (by push_cast; linarith) (by push_cast; linarith)
  -- Helper: pass from finite-`s` `symm_even_pow_rankOne_and_even_vec` to twisted trace bound
  have hε_le16 : ε ≤ 1 / 16 := by linarith
  have htw_M : |Real.exp (t * (k₀ : ℝ) * bulkEnergy h) * twistedRingPartFn k₀ hk₀ t - 1| ≤ 5 * ε := by
    let scal : ℝ := Real.exp (t * bulkEnergy h)
    have hscal_pow : ∀ m : ℕ, scal ^ m = Real.exp (t * (m : ℝ) * bulkEnergy h) := fun m => by
      dsimp [scal]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hlim_tr : ∀ m : ℕ, (hm : 0 < m) →
        Tendsto (fun s : ℕ => ((scal • transferMat s t) ^ m).trace) atTop
          (nhds (Real.exp (t * (m : ℝ) * bulkEnergy h) * ringPartFn m hm t)) := fun m hm => by
      have h1 := (tendsto_transferMat_pow_trace m hm ht_pos.le).const_mul (scal ^ m)
      rw [hscal_pow m] at h1
      refine h1.congr fun s => ?_
      rw [smul_pow, Matrix.trace_smul, smul_eq_mul, hscal_pow m]
    have hlim_op : ∀ m : ℕ, (hm : 0 < m) →
        Tendsto (fun s : ℕ => Real.exp (t * boundaryEnergy h) ^ 2 *
            (freeEndVec s ⬝ᵥ ((scal • transferMat s t) ^ m *ᵥ freeEndVec s))) atTop
          (nhds (Real.exp (t * ((m : ℝ) * bulkEnergy h + 2 * boundaryEnergy h)) * openPartFn m t)) := fun m hm => by
      have h1 := (tendsto_freeEndVec_transferMat_pow m hm ht_pos.le).const_mul
        (Real.exp (t * boundaryEnergy h) ^ 2 * scal ^ m)
      have hcoef : Real.exp (t * boundaryEnergy h) ^ 2 * scal ^ m =
          Real.exp (t * ((m : ℝ) * bulkEnergy h + 2 * boundaryEnergy h)) := by
        rw [hscal_pow m, sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hcoef] at h1
      refine h1.congr fun s => ?_
      rw [smul_pow, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc, hcoef]
    have hlim_tw : Tendsto (fun s : ℕ => |((histParityMat s * (scal • transferMat s t) ^ k₀).trace) - 1|)
        atTop (nhds |Real.exp (t * (k₀ : ℝ) * bulkEnergy h) * twistedRingPartFn k₀ hk₀ t - 1|) := by
      have h1 := (tendsto_histParityMat_mul_transferMat_pow_trace k₀ hk₀ ht_pos.le).const_mul (scal ^ k₀)
      rw [hscal_pow k₀] at h1
      refine ((h1.congr fun s => ?_).sub tendsto_const_nhds).abs
      rw [smul_pow, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hscal_pow k₀]
    have hev : ∀ᶠ s : ℕ in atTop,
        |((scal • transferMat s t) ^ k₀).trace - 1| ≤ ε ∧
        |((scal • transferMat s t) ^ (2 * k₀)).trace - 1| ≤ ε ∧
        |Real.exp (t * boundaryEnergy h) ^ 2 *
          (freeEndVec s ⬝ᵥ ((scal • transferMat s t) ^ k₀ *ᵥ freeEndVec s)) - 1| ≤ ε ∧
        |Real.exp (t * boundaryEnergy h) ^ 2 *
          (freeEndVec s ⬝ᵥ ((scal • transferMat s t) ^ (2 * k₀) *ᵥ freeEndVec s)) - 1| ≤ ε := by
      have hlt : ∀ {g : ℕ → ℝ} {Lval : ℝ}, Tendsto g atTop (nhds Lval) → |Lval - 1| ≤ (1 / 2 : ℝ) * ε →
          ∀ᶠ s : ℕ in atTop, |g s - 1| ≤ ε := by
        intro g Lval hg hLval
        have hball := (hg.sub tendsto_const_nhds).abs.eventually
          (gt_mem_nhds (by linarith only [hLval, hε_pos] : |Lval - 1| < ε))
        exact hball.mono fun s hs => hs.le
      exact (hlt (hlim_tr k₀ hk₀) hR1_k).and
        ((hlt (hlim_tr (2 * k₀) (by omega)) (by simpa [Nat.cast_mul] using hR1_2k)).and
        ((hlt (hlim_op k₀ hk₀) hO1_k).and
          (hlt (hlim_op (2 * k₀) (by omega)) (by simpa [Nat.cast_mul] using hO1_2k))))
    refine le_of_tendsto hlim_tw (hev.mono fun s ⟨h1, h2, h3, h4⟩ => ?_)
    have hA_herm : (scal • transferMat s t).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (transferMat_isHermitian s t).eq]; simp
    have hSA : histParityMat s * (scal • transferMat s t) = (scal • transferMat s t) * histParityMat s := by
      rw [Matrix.mul_smul, Matrix.smul_mul, histParityMat_comm_transferMat]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hS_tr⟩ :=
      symm_even_pow_rankOne_and_even_vec hA_herm (Real.exp_pos (t * boundaryEnergy h)) hk₀ hk₀_even
        hε_pos.le hε_le16 h1 h2 h3 h4
    exact hS_tr (histParityMat s) (histParityMat_isSymm s) (histParityMat_mul_self s) hSA
      (histParityMat_mulVec_freeEndVec s)
  have htw_MX : |Real.exp (t * (k₀ : ℝ) * bulkEnergy h) *
      (chainGlobalRot k₀ * NormedSpace.exp (((-t : ℝ) : ℂ) • twistedRingChainHam k₀ hk₀)).trace.re - 1| ≤
      5 * ε := by
    let scal : ℝ := Real.exp (t * bulkEnergy h)
    have hscal_pow : ∀ m : ℕ, scal ^ m = Real.exp (t * (m : ℝ) * bulkEnergy h) := fun m => by
      dsimp [scal]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hlim_tr : ∀ m : ℕ, (hm : 0 < m) →
        Tendsto (fun s : ℕ => ((scal • rotTransferMat s t) ^ m).trace) atTop
          (nhds (Real.exp (t * (m : ℝ) * bulkEnergy h) *
            (chainGlobalRot m * NormedSpace.exp (((-t : ℝ) : ℂ) • ringChainHam m hm)).trace.re)) := fun m hm => by
      have h1 := (tendsto_rotTransferMat_pow_trace m hm ht_pos.le).const_mul (scal ^ m)
      rw [hscal_pow m] at h1
      refine h1.congr fun s => ?_
      rw [smul_pow, Matrix.trace_smul, smul_eq_mul, hscal_pow m]
    have hlim_op : ∀ m : ℕ, (hm : 0 < m) →
        Tendsto (fun s : ℕ => Real.exp (t * boundaryEnergy h) ^ 2 *
            (freeEndVec s ⬝ᵥ ((scal • rotTransferMat s t) ^ m *ᵥ freeEndVec s))) atTop
          (nhds (Real.exp (t * ((m : ℝ) * bulkEnergy h + 2 * boundaryEnergy h)) *
            (chainGlobalRot m * NormedSpace.exp (((-t : ℝ) : ℂ) • openChainHam m)).trace.re)) := fun m hm => by
      have h1 := (tendsto_freeEndVec_rotTransferMat_pow m hm ht_pos.le).const_mul
        (Real.exp (t * boundaryEnergy h) ^ 2 * scal ^ m)
      have hcoef : Real.exp (t * boundaryEnergy h) ^ 2 * scal ^ m =
          Real.exp (t * ((m : ℝ) * bulkEnergy h + 2 * boundaryEnergy h)) := by
        rw [hscal_pow m, sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hcoef] at h1
      refine h1.congr fun s => ?_
      rw [smul_pow, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc, hcoef]
    have hlim_tw : Tendsto (fun s : ℕ => |((histParityMat s * (scal • rotTransferMat s t) ^ k₀).trace) - 1|)
        atTop (nhds |Real.exp (t * (k₀ : ℝ) * bulkEnergy h) *
          (chainGlobalRot k₀ * NormedSpace.exp (((-t : ℝ) : ℂ) • twistedRingChainHam k₀ hk₀)).trace.re - 1|) := by
      have h1 := (tendsto_histParityMat_mul_rotTransferMat_pow_trace k₀ hk₀ ht_pos.le).const_mul (scal ^ k₀)
      rw [hscal_pow k₀] at h1
      refine ((h1.congr fun s => ?_).sub tendsto_const_nhds).abs
      rw [smul_pow, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hscal_pow k₀]
    have hev : ∀ᶠ s : ℕ in atTop,
        |((scal • rotTransferMat s t) ^ k₀).trace - 1| ≤ ε ∧
        |((scal • rotTransferMat s t) ^ (2 * k₀)).trace - 1| ≤ ε ∧
        |Real.exp (t * boundaryEnergy h) ^ 2 *
          (freeEndVec s ⬝ᵥ ((scal • rotTransferMat s t) ^ k₀ *ᵥ freeEndVec s)) - 1| ≤ ε ∧
        |Real.exp (t * boundaryEnergy h) ^ 2 *
          (freeEndVec s ⬝ᵥ ((scal • rotTransferMat s t) ^ (2 * k₀) *ᵥ freeEndVec s)) - 1| ≤ ε := by
      have hlt : ∀ {g : ℕ → ℝ} {Lval : ℝ}, Tendsto g atTop (nhds Lval) → |Lval - 1| ≤ (1 / 2 : ℝ) * ε →
          ∀ᶠ s : ℕ in atTop, |g s - 1| ≤ ε := by
        intro g Lval hg hLval
        have hball := (hg.sub tendsto_const_nhds).abs.eventually
          (gt_mem_nhds (by linarith only [hLval, hε_pos] : |Lval - 1| < ε))
        exact hball.mono fun s hs => hs.le
      exact (hlt (hlim_tr k₀ hk₀) hR2_k).and
        ((hlt (hlim_tr (2 * k₀) (by omega)) (by simpa [Nat.cast_mul] using hR2_2k)).and
        ((hlt (hlim_op k₀ hk₀) hO2_k).and
          (hlt (hlim_op (2 * k₀) (by omega)) (by simpa [Nat.cast_mul] using hO2_2k))))
    refine le_of_tendsto hlim_tw (hev.mono fun s ⟨h1, h2, h3, h4⟩ => ?_)
    have hA_herm : (scal • rotTransferMat s t).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (rotTransferMat_isHermitian s t).eq]; simp
    have hSA : histParityMat s * (scal • rotTransferMat s t) = (scal • rotTransferMat s t) * histParityMat s := by
      rw [Matrix.mul_smul, Matrix.smul_mul, histParityMat_comm_rotTransferMat]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hS_tr⟩ :=
      symm_even_pow_rankOne_and_even_vec hA_herm (Real.exp_pos (t * boundaryEnergy h)) hk₀ hk₀_even
        hε_pos.le hε_le16 h1 h2 h3 h4
    exact hS_tr (histParityMat s) (histParityMat_isSymm s) (histParityMat_mul_self s) hSA
      (histParityMat_mulVec_freeEndVec s)
  exact ⟨by linarith, by linarith, htw_M, htw_MX⟩

/-! ### 3.5 Common Exponential Rate `ρ` (Section 5.1, Eq. `eq:odd`) -/

/-- Odd-sector normalized trace weight `w_M(k) = e^{B k e} (Z_k(B) - Ẑ_k(B)) / 2`. -/
def wM (h : BaseTraceHyp) (B : ℝ) (k : ℕ) (hk : 0 < k) : ℝ :=
  Real.exp (B * (k : ℝ) * bulkEnergy h) * (ringPartFn k hk B - twistedRingPartFn k hk B) / 2

/-- Odd-sector rotated normalized trace weight
    `w_{M_X}(k) = e^{B k e} (Re Tr(U_X e^{-B H_ring}) - Re Tr(U_X e^{-B H_twist})) / 2`. -/
def wMX (h : BaseTraceHyp) (B : ℝ) (k : ℕ) (hk : 0 < k) : ℝ :=
  Real.exp (B * (k : ℝ) * bulkEnergy h) *
    ((chainGlobalRot k * NormedSpace.exp (((-B : ℝ) : ℂ) • ringChainHam k hk)).trace.re -
     (chainGlobalRot k * NormedSpace.exp (((-B : ℝ) : ℂ) • twistedRingChainHam k hk)).trace.re) / 2

/-- Finite-`s` limit comparison lemma: if `w_s(m) = Tr(P_- A_s^m)` tends to `w(m)` for `m ∈ {k, k₀}`
    and `Tr(A_s^j)` tends to `T_j ≤ 2`, with `exp(-24 k₀) ≤ w(k₀)` and `j ≤ k₀ / 2`, `k ≤ 16 k₀`,
    then `w(k) ∈ [w(k₀)^{k/k₀} e^{-16(54 j + 2)}, w(k₀)^{k/k₀} e^{54 j + 2}]`. -/
private lemma odd_weight_ratio_from_trotter_limit
    {A : ℕ → Σ s : ℕ, Matrix (HistIdx s) (HistIdx s) ℝ}
    (hA_herm : ∀ s, (A s).2.IsHermitian)
    (hA_comm : ∀ s, histParityMat (A s).1 * (A s).2 = (A s).2 * histParityMat (A s).1)
    {k k₀ j : ℕ} (hj_pos : 0 < j) (hj_even : Even j) (hk_even : Even k) (hk₀_even : Even k₀)
    (hjk : j ≤ k) (hjk₀ : 2 * j ≤ k₀) (hk_le : k ≤ 16 * k₀)
    {wk wk₀ Tj : ℝ}
    (hlim_k : Tendsto (fun s => (oddProj (A s).1 * (A s).2 ^ k).trace) atTop (nhds wk))
    (hlim_k₀ : Tendsto (fun s => (oddProj (A s).1 * (A s).2 ^ k₀).trace) atTop (nhds wk₀))
    (hlim_j : Tendsto (fun s => ((A s).2 ^ j).trace) atTop (nhds Tj))
    (hTj_le : Tj ≤ 2) (hwk₀_lb : Real.exp (-24 * (k₀ : ℝ)) ≤ wk₀) :
    wk₀ ^ ((k : ℝ) / (k₀ : ℝ)) * Real.exp (-(16 * (54 * (j : ℝ) + 2))) ≤ wk ∧
    wk ≤ wk₀ ^ ((k : ℝ) / (k₀ : ℝ)) * Real.exp (54 * (j : ℝ) + 2) := by
  have hk₀_pos : 0 < k₀ := by omega
  have hwk₀_pos : 0 < wk₀ := lt_of_lt_of_le (Real.exp_pos _) hwk₀_lb
  have hev_j : ∀ᶠ s : ℕ in atTop, ((A s).2 ^ j).trace ≤ 3 :=
    (hlim_j.eventually (gt_mem_nhds (by linarith : Tj < 3))).mono fun _ hs => hs.le
  have hev_k₀ : ∀ᶠ s : ℕ in atTop, (1 / 2 : ℝ) * wk₀ ≤ (oddProj (A s).1 * (A s).2 ^ k₀).trace :=
    (hlim_k₀.eventually (lt_mem_nhds (by linarith : (1 / 2 : ℝ) * wk₀ < wk₀))).mono fun _ hs => hs.le
  have hfinite : ∀ᶠ s : ℕ in atTop,
      ((oddProj (A s).1 * (A s).2 ^ k₀).trace) ^ ((k : ℝ) / (k₀ : ℝ)) *
          Real.exp (-(16 * (54 * (j : ℝ) + 2))) ≤
        (oddProj (A s).1 * (A s).2 ^ k).trace ∧
      (oddProj (A s).1 * (A s).2 ^ k).trace ≤
        ((oddProj (A s).1 * (A s).2 ^ k₀).trace) ^ ((k : ℝ) / (k₀ : ℝ)) *
          Real.exp (54 * (j : ℝ) + 2) := by
    filter_upwards [hev_j, hev_k₀] with s hsj hsk₀
    have hs_sand := oddPart_pow_trace_sandwich (hA_herm s) (histParityMat_isSymm (A s).1)
      (histParityMat_mul_self (A s).1) (hA_comm s)
    set r : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty
      (fun i : HistIdx (A s).1 => |(oddPart_isHermitian (hA_herm s) (histParityMat_isSymm (A s).1) (hA_comm s)).eigenvalues i|)
    have hr_nn : 0 ≤ r := hs_sand.1
    obtain ⟨hrk_lo, hrk_hi⟩ := hs_sand.2.2 k j hj_pos hj_even hk_even hjk
    obtain ⟨hrk₀_lo, hrk₀_hi⟩ := hs_sand.2.2 k₀ j hj_pos hj_even hk₀_even (by omega)
    obtain ⟨hrj_lo, _⟩ := hs_sand.2.2 j j hj_pos hj_even hj_even le_rfl
    have hwj_le : (oddProj (A s).1 * (A s).2 ^ j).trace ≤ ((A s).2 ^ j).trace :=
      (hs_sand.2.1 j hj_pos hj_even).2.2
    set Wk := (oddProj (A s).1 * (A s).2 ^ k).trace
    set Wk₀ := (oddProj (A s).1 * (A s).2 ^ k₀).trace
    have hrk_lo' : r ^ k ≤ Wk := hrk_lo
    have hrk_hi' : Wk ≤ r ^ (k - j) * ((A s).2 ^ j).trace := hrk_hi
    have hrk₀_lo' : r ^ k₀ ≤ Wk₀ := hrk₀_lo
    have hrk₀_hi' : Wk₀ ≤ r ^ (k₀ - j) * ((A s).2 ^ j).trace := hrk₀_hi
    have hWk₀_pos : 0 < Wk₀ := lt_of_lt_of_le (by positivity) hsk₀
    have hr_pos : 0 < r := by
      rcases lt_or_eq_of_le hr_nn with hlt | heq
      · exact hlt
      · exfalso
        have hsub_pos : 0 < k₀ - j := by omega
        have h0 : r ^ (k₀ - j) = 0 := by rw [← heq, zero_pow hsub_pos.ne']
        rw [h0, zero_mul] at hrk₀_hi'
        linarith only [hWk₀_pos, hrk₀_hi']
    have hWk_pos : 0 < Wk := lt_of_lt_of_le (pow_pos hr_pos k) hrk_lo'
    have hWk₀_le3 : Wk₀ ≤ 3 * r ^ (k₀ - j) := by
      have h1 := le_trans hrk₀_hi' (mul_le_mul_of_nonneg_left hsj (pow_nonneg hr_pos.le _))
      linarith only [h1]
    have hWk_le3 : Wk ≤ 3 * r ^ (k - j) := by
      have h1 := le_trans hrk_hi' (mul_le_mul_of_nonneg_left hsj (pow_nonneg hr_pos.le _))
      linarith only [h1]
    -- Bounds on `log r`: `-54 ≤ log r ≤ 2`
    have hlog3_le2 : Real.log 3 ≤ 2 := by
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) + 1 ≤ Real.exp 2 := Real.add_one_le_exp 2
        linarith
      calc Real.log 3 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h3
        _ = 2 := Real.log_exp 2
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2
        _ = 1 := Real.log_exp 1
    have hlogr_lo : -54 ≤ Real.log r := by
      have hlb : Real.exp (-27 * (k₀ : ℝ)) ≤ r ^ (k₀ - j) := by
        have h32 : Real.exp (-3 * (k₀ : ℝ)) ≤ (1 / 6 : ℝ) := by
          have hk₀1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_pos
          have h6 : (6 : ℝ) ≤ Real.exp 3 := by
            have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
            have h8 : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
            rw [← Real.exp_nat_mul] at h8; norm_num at h8; linarith
          calc Real.exp (-3 * (k₀ : ℝ)) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
            _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
            _ ≤ (6 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h6
            _ = 1 / 6 := by norm_num
        have h1 : Real.exp (-27 * (k₀ : ℝ)) ≤ (1 / 6 : ℝ) * Real.exp (-24 * (k₀ : ℝ)) := by
          have : Real.exp (-27 * (k₀ : ℝ)) = Real.exp (-3 * (k₀ : ℝ)) * Real.exp (-24 * (k₀ : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [this]; exact mul_le_mul_of_nonneg_right h32 (Real.exp_pos _).le
        linarith
      have hlog := Real.log_le_log (Real.exp_pos _) hlb
      rw [Real.log_exp, Real.log_pow] at hlog
      have hhalf : (k₀ : ℝ) / 2 ≤ ((k₀ - j : ℕ) : ℝ) := by
        have : k₀ ≤ 2 * (k₀ - j) := by omega
        have : (k₀ : ℝ) ≤ 2 * ((k₀ - j : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hk₀_rpos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk₀_pos
      by_cases hneg : Real.log r ≤ 0
      · nlinarith only [hlog, hhalf, hneg, hk₀_rpos]
      · linarith only [hneg]
    -- Sandwich in logs: `0 ≤ log W_m - m log r ≤ -j log r + log 3 ≤ 54 j + 2`
    have hlog_k₀_lo : (k₀ : ℝ) * Real.log r ≤ Real.log Wk₀ := by
      have := Real.log_le_log (pow_pos hr_pos k₀) hrk₀_lo'
      rwa [Real.log_pow] at this
    have hlog_k₀_hi : Real.log Wk₀ ≤ ((k₀ : ℝ) - (j : ℝ)) * Real.log r + Real.log 3 := by
      have := Real.log_le_log hWk₀_pos hWk₀_le3
      rw [Real.log_mul (by norm_num) (pow_pos hr_pos _).ne', Real.log_pow,
        Nat.cast_sub (by omega : j ≤ k₀)] at this
      linarith only [this]
    have hlog_k_lo : (k : ℝ) * Real.log r ≤ Real.log Wk := by
      have := Real.log_le_log (pow_pos hr_pos k) hrk_lo'
      rwa [Real.log_pow] at this
    have hlog_k_hi : Real.log Wk ≤ ((k : ℝ) - (j : ℝ)) * Real.log r + Real.log 3 := by
      have := Real.log_le_log hWk_pos hWk_le3
      rw [Real.log_mul (by norm_num) (pow_pos hr_pos _).ne', Real.log_pow,
        Nat.cast_sub hjk] at this
      linarith
    have hband : -(j : ℝ) * Real.log r + Real.log 3 ≤ 54 * (j : ℝ) + 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hrat_le16 : (k : ℝ) / (k₀ : ℝ) ≤ 16 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hk₀_pos)]
      exact_mod_cast hk_le
    have hrat_nn : 0 ≤ (k : ℝ) / (k₀ : ℝ) := by positivity
    have hdiff_hi : Real.log Wk - ((k : ℝ) / (k₀ : ℝ)) * Real.log Wk₀ ≤ 54 * (j : ℝ) + 2 := by
      have h1 : (k : ℝ) * Real.log r ≤ ((k : ℝ) / (k₀ : ℝ)) * Real.log Wk₀ := by
        have hm := mul_le_mul_of_nonneg_left hlog_k₀_lo hrat_nn
        have heq : (k : ℝ) / (k₀ : ℝ) * ((k₀ : ℝ) * Real.log r) = (k : ℝ) * Real.log r := by
          field_simp [(Nat.cast_pos.mpr hk₀_pos).ne']
        linarith
      linarith
    have hdiff_lo : -(16 * (54 * (j : ℝ) + 2)) ≤ Real.log Wk - ((k : ℝ) / (k₀ : ℝ)) * Real.log Wk₀ := by
      have h1 : ((k : ℝ) / (k₀ : ℝ)) * (Real.log Wk₀ - (k₀ : ℝ) * Real.log r) ≤
          16 * (54 * (j : ℝ) + 2) := by
        have hnn : 0 ≤ Real.log Wk₀ - (k₀ : ℝ) * Real.log r := by linarith
        have hle : Real.log Wk₀ - (k₀ : ℝ) * Real.log r ≤ 54 * (j : ℝ) + 2 := by linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have heq : ((k : ℝ) / (k₀ : ℝ)) * (Real.log Wk₀ - (k₀ : ℝ) * Real.log r) =
          ((k : ℝ) / (k₀ : ℝ)) * Real.log Wk₀ - (k : ℝ) * Real.log r := by
        field_simp [(Nat.cast_pos.mpr hk₀_pos).ne']
      linarith
    -- Exponentiate both sides
    have hrpow_eq : Wk₀ ^ ((k : ℝ) / (k₀ : ℝ)) = Real.exp (((k : ℝ) / (k₀ : ℝ)) * Real.log Wk₀) := by
      rw [Real.rpow_def_of_pos hWk₀_pos, mul_comm]
    constructor
    · rw [hrpow_eq, ← Real.exp_add, ← Real.exp_log hWk_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [hrpow_eq, ← Real.exp_add, ← Real.exp_log hWk_pos]
      exact Real.exp_le_exp.mpr (by linarith)
  have hlim_pow : Tendsto (fun s => ((oddProj (A s).1 * (A s).2 ^ k₀).trace) ^ ((k : ℝ) / (k₀ : ℝ)))
      atTop (nhds (wk₀ ^ ((k : ℝ) / (k₀ : ℝ)))) :=
    hlim_k₀.rpow_const (Or.inl hwk₀_pos.ne')
  constructor
  · exact le_of_tendsto_of_tendsto (hlim_pow.mul tendsto_const_nhds) hlim_k
      (hfinite.mono fun _ h => h.1)
  · exact le_of_tendsto_of_tendsto hlim_k (hlim_pow.mul tendsto_const_nhds)
      (hfinite.mono fun _ h => h.2)

private lemma short_ring_trace_le_two (h : BaseTraceHyp)
    {C_B C_ring a_r : ℝ} (hCB : 0 < C_B) (hCr : 0 < C_ring) (ha : 0 < a_r)
    {L j : ℕ} (hj_pos : 0 < j)
    (hj_gt_sqrt : Real.sqrt (L : ℝ) < (j : ℝ))
    (hsqrt_lb : 24 * C_B * C_ring / a_r ^ 3 ≤ Real.sqrt (L : ℝ))
    (hEj : |hermGroundEnergy (ringChainHam_isHermitian j hj_pos) - (j : ℝ) * bulkEnergy h| ≤
      C_ring * Real.exp (-a_r * (j : ℝ)))
    (hRj : |Real.exp ((C_B * (L : ℝ)) * hermGroundEnergy (ringChainHam_isHermitian j hj_pos)) *
      ringPartFn j hj_pos (C_B * (L : ℝ)) - 1| ≤ (3 / 7 : ℝ) * Real.exp (-c_rate h * (j : ℝ))) :
    Real.exp ((C_B * (L : ℝ)) * (j : ℝ) * bulkEnergy h) * ringPartFn j hj_pos (C_B * (L : ℝ)) ≤ 2 := by
  set B : ℝ := C_B * (L : ℝ)
  have hB_nn : 0 ≤ B := mul_nonneg hCB.le (Nat.cast_nonneg L)
  have hZ_le_32 : Real.exp (B * hermGroundEnergy (ringChainHam_isHermitian j hj_pos)) * ringPartFn j hj_pos B ≤ 3 / 2 := by
    have h1 := (abs_le.mp hRj).2
    have hexp1 : Real.exp (-c_rate h * (j : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [c_rate_pos h, Nat.cast_nonneg (α := ℝ) j])
    linarith only [h1, hexp1]
  have hshift_le : B * ((j : ℝ) * bulkEnergy h - hermGroundEnergy (ringChainHam_isHermitian j hj_pos)) ≤ 1 / 4 := by
    have hcub : (a_r * Real.sqrt (L : ℝ)) ^ 3 / 6 ≤ Real.exp (a_r * Real.sqrt (L : ℝ)) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := a_r * Real.sqrt (L : ℝ)) (by positivity) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      have hnn1 : 0 ≤ (a_r * Real.sqrt (L : ℝ)) ^ 0 / 1 := by positivity
      have hnn2 : 0 ≤ (a_r * Real.sqrt (L : ℝ)) ^ 1 / 1 := by positivity
      have hnn3 : 0 ≤ (a_r * Real.sqrt (L : ℝ)) ^ 2 / 2 := by positivity
      norm_num at hsum ⊢
      linarith only [hsum, hnn1, hnn2, hnn3]
    have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := lt_of_lt_of_le (by positivity) hsqrt_lb
    have hL_exp : (L : ℝ) * Real.exp (-a_r * Real.sqrt (L : ℝ)) ≤ 6 / (a_r ^ 3 * Real.sqrt (L : ℝ)) := by
      have hsq : Real.sqrt (L : ℝ) ^ 2 = (L : ℝ) := Real.sq_sqrt (Nat.cast_nonneg L)
      have hmul : (a_r ^ 3 * Real.sqrt (L : ℝ) / 6) * ((L : ℝ) * Real.exp (-a_r * Real.sqrt (L : ℝ))) ≤ 1 := by
        calc (a_r ^ 3 * Real.sqrt (L : ℝ) / 6) * ((L : ℝ) * Real.exp (-a_r * Real.sqrt (L : ℝ)))
            = ((a_r * Real.sqrt (L : ℝ)) ^ 3 / 6) * Real.exp (-a_r * Real.sqrt (L : ℝ)) := by
                rw [mul_pow, show Real.sqrt (L : ℝ) ^ 3 = Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) ^ 2 by ring, hsq]; ring
          _ ≤ Real.exp (a_r * Real.sqrt (L : ℝ)) * Real.exp (-a_r * Real.sqrt (L : ℝ)) :=
                mul_le_mul_of_nonneg_right hcub (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, show a_r * Real.sqrt (L : ℝ) + -a_r * Real.sqrt (L : ℝ) = 0 by ring, Real.exp_zero]
      rw [le_div_iff₀ (by positivity)]
      linarith only [hmul]
    have hdiff_le : (j : ℝ) * bulkEnergy h - hermGroundEnergy (ringChainHam_isHermitian j hj_pos) ≤
        C_ring * Real.exp (-a_r * Real.sqrt (L : ℝ)) := by
      have h1 := (abs_le.mp hEj).1
      have hexp_j : Real.exp (-a_r * (j : ℝ)) ≤ Real.exp (-a_r * Real.sqrt (L : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith only [ha, hj_gt_sqrt])
      calc (j : ℝ) * bulkEnergy h - hermGroundEnergy (ringChainHam_isHermitian j hj_pos)
          ≤ C_ring * Real.exp (-a_r * (j : ℝ)) := by linarith only [h1]
        _ ≤ C_ring * Real.exp (-a_r * Real.sqrt (L : ℝ)) := mul_le_mul_of_nonneg_left hexp_j hCr.le
    calc B * ((j : ℝ) * bulkEnergy h - hermGroundEnergy (ringChainHam_isHermitian j hj_pos))
        ≤ (C_B * (L : ℝ)) * (C_ring * Real.exp (-a_r * Real.sqrt (L : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiff_le hB_nn
      _ = C_B * C_ring * ((L : ℝ) * Real.exp (-a_r * Real.sqrt (L : ℝ))) := by ring
      _ ≤ C_B * C_ring * (6 / (a_r ^ 3 * Real.sqrt (L : ℝ))) :=
          mul_le_mul_of_nonneg_left hL_exp (by positivity)
      _ ≤ 1 / 4 := by
          have hden_pos : 0 < a_r ^ 3 * Real.sqrt (L : ℝ) := by positivity
          rw [← mul_div_assoc, div_le_iff₀ hden_pos]
          have h2 := mul_le_mul_of_nonneg_left hsqrt_lb (pow_pos ha 3).le
          rw [mul_div_cancel₀ _ (pow_pos ha 3).ne'] at h2
          linarith only [h2]
  have hexp_43 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have h1 : 1 - (1 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by linarith only [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    rw [Real.exp_neg] at h1
    have hpos : (0 : ℝ) < 3 / 4 := by norm_num
    have := inv_anti₀ hpos (by linarith only [h1] : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4 : ℝ))⁻¹)
    rw [inv_inv] at this; norm_num at this; exact this
  calc Real.exp (B * (j : ℝ) * bulkEnergy h) * ringPartFn j hj_pos B
      = Real.exp (B * ((j : ℝ) * bulkEnergy h - hermGroundEnergy (ringChainHam_isHermitian j hj_pos))) *
          (Real.exp (B * hermGroundEnergy (ringChainHam_isHermitian j hj_pos)) * ringPartFn j hj_pos B) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (1 / 4 : ℝ) * (3 / 2) :=
        mul_le_mul (Real.exp_le_exp.mpr hshift_le) hZ_le_32
          (mul_nonneg (Real.exp_pos _).le (ringPartFn_pos j hj_pos B).le) (Real.exp_pos _).le
    _ ≤ (4 / 3 : ℝ) * (3 / 2) := mul_le_mul_of_nonneg_right hexp_43 (by norm_num)
    _ = 2 := by norm_num

/-- **Generalized Section 5.1 Theorem (Arbitrary Large `C_B = 8 * C_pow`)**:
    Same uniform constants `r_minus, r_plus, C_odd` (independent of `C_pow`) hold for EVERY
    `C_pow ≥ C_pow₀`, enabling arbitrarily large `B = 8 * C_pow * L` and paired scales `(B, 2 B)`
    in Sections 5.4 and 6.3–6.5! -/
theorem common_odd_decay_rate_ge (h : BaseTraceHyp) :
    ∃ (C_pow₀ : ℕ) (r_minus r_plus C_odd : ℝ),
      1 ≤ C_pow₀ ∧ 0 < r_minus ∧ r_minus < r_plus ∧ r_plus < 1 ∧ 0 < C_odd ∧
      ∀ (C_pow : ℕ), C_pow₀ ≤ C_pow →
        let C_B : ℝ := 8 * (C_pow : ℝ)
        ∃ (L₀ : ℕ) (_hL₀ : 4 ≤ L₀),
          ∀ (L : ℕ) (_hL : L₀ ≤ L),
            let B : ℝ := C_B * (L : ℝ)
            let k₀ : ℕ := 2 * (L / 2)
            have hk₀ : 0 < k₀ := by dsimp [k₀]; omega
            let ρ : ℝ := (wM h B k₀ hk₀) ^ ((k₀ : ℝ)⁻¹)
            r_minus ≤ ρ ∧ ρ ≤ r_plus ∧
            (1 / 2 : ℝ) * wM h B k₀ hk₀ ≤ wMX h B k₀ hk₀ ∧
            wMX h B k₀ hk₀ ≤ (3 / 2 : ℝ) * wM h B k₀ hk₀ ∧
            (∀ (k : ℕ) (hk : 0 < k), Even k → L / 4 ≤ k → k ≤ 8 * L →
              ρ ^ k * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ wM h B k hk ∧
              wM h B k hk ≤ ρ ^ k * Real.exp (C_odd * Real.sqrt (L : ℝ)) ∧
              ρ ^ k * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ wMX h B k hk ∧
              wMX h B k hk ≤ ρ ^ k * Real.exp (C_odd * Real.sqrt (L : ℝ))) ∧
            (∀ (m : ℕ) (_hm_lo : L / 4 ≤ m) (_hm_hi : m ≤ 4 * L),
              have h2m : 0 < 2 * m := by omega
              ρ ^ m * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ Real.sqrt (wM h B (2 * m) h2m) ∧
              Real.sqrt (wM h B (2 * m) h2m) ≤ ρ ^ m * Real.exp (C_odd * Real.sqrt (L : ℝ)) ∧
              ρ ^ m * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ Real.sqrt (wMX h B (2 * m) h2m) ∧
              Real.sqrt (wMX h B (2 * m) h2m) ≤ ρ ^ m * Real.exp (C_odd * Real.sqrt (L : ℝ))) := by
  obtain ⟨c_dec, hc_dec_pos, hlin⟩ := linear_scale_ring_and_twist_traces h
  obtain ⟨C_ring, hCr_pos, hring⟩ := even_ring_gap_and_ground_asymp h
  let C_pow₀ : ℕ := Nat.ceil (20 / c_dec) + 1
  have hCpow₀1 : 1 ≤ C_pow₀ := by dsimp [C_pow₀]; omega
  obtain ⟨L_8, hL8_ge, hlin_8⟩ := hlin 8 (by norm_num)
  let r_plus : ℝ := Real.exp (-(c_dec / 2))
  have hrp_pos : 0 < r_plus := Real.exp_pos _
  have hrp_lt1 : r_plus < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hc_dec_pos])
  let r_minus : ℝ := min (Real.exp (-20)) (r_plus / 2)
  have hrm_pos : 0 < r_minus := lt_min (Real.exp_pos _) (half_pos hrp_pos)
  have hrm_lt_rp : r_minus < r_plus := lt_of_le_of_lt (min_le_right _ _) (by linarith only [hrp_pos])
  let a_r : ℝ := c_rate h / 2
  have ha_pos : 0 < a_r := half_pos (c_rate_pos h)
  let L_ub : ℕ := Nat.ceil (2 * Real.log 3 / c_dec) + 1
  refine ⟨C_pow₀, r_minus, r_plus, 2000, hCpow₀1, hrm_pos, hrm_lt_rp, hrp_lt1, by norm_num,
    fun C_pow hCpow_le => ?_⟩
  have hCpow1 : 1 ≤ C_pow := le_trans hCpow₀1 hCpow_le
  have hCpow_ge : 20 ≤ c_dec * (C_pow : ℝ) := by
    have h1 : 20 / c_dec ≤ (C_pow : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by dsimp [C_pow₀] at hCpow_le; omega))
    have := mul_le_mul_of_nonneg_left h1 hc_dec_pos.le
    rwa [mul_div_cancel₀ _ hc_dec_pos.ne'] at this
  let C_B : ℝ := 8 * (C_pow : ℝ)
  have hCB_ge8 : 8 ≤ C_B := by
    have h1 : (1 : ℝ) ≤ (C_pow : ℝ) := by exact_mod_cast hCpow1
    dsimp [C_B]; linarith only [h1]
  obtain ⟨L_B, hLB_ge, hlin_B⟩ := hlin C_B (by linarith only [hCB_ge8])
  let L_rot : ℕ := Nat.ceil (Real.log (16 * (5 : ℝ) ^ C_pow) / 5) + 1
  let L_short : ℕ := Nat.ceil ((24 * C_B * C_ring / a_r ^ 3) ^ 2) + 1
  let L₀ : ℕ := max 64 (max L_8 (max L_B (max L_rot (max L_ub L_short))))
  refine ⟨L₀, by dsimp [L₀]; omega, fun L hL => ?_⟩
  intro B k₀ hk₀ ρ
  have hL64 : 64 ≤ L := le_trans (le_max_left _ _) hL
  have hL_8 : L_8 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_B : L_B ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hL_rot : L_rot ≤ L := le_trans
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL
  have hL_ub : L_ub ≤ L := le_trans
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hL
  have hL_short : L_short ≤ L := le_trans
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hL
  have hk₀_even : Even k₀ := ⟨L / 2, by dsimp [k₀]; omega⟩
  have hk₀_le_L : (k₀ : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show k₀ ≤ L by dsimp [k₀]; omega)
  have hk₀_ge_half : (L : ℝ) / 2 ≤ (k₀ : ℝ) := by
    have h1 : L ≤ 2 * k₀ := by dsimp [k₀]; omega
    have h2 : (L : ℝ) ≤ 2 * (k₀ : ℝ) := by exact_mod_cast h1
    linarith only [h2]
  have hB_ge2 : 2 ≤ B := by
    have h1 : (64 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL64
    dsimp [B]; nlinarith only [hCB_ge8, h1]
  have hB_pos : 0 < B := by linarith only [hB_ge2]
  -- Linear-scale bounds at `t = 8 L` and `t = B = C_B L`
  obtain ⟨h8_R, h8_RX, h8_T, h8_TX⟩ := hlin_8 L hL_8
  obtain ⟨hB_R, hB_RX, hB_T, hB_TX⟩ := hlin_B L hL_B
  -- Lower bound on `wM h B k₀ hk₀` from `ring_twist_two_matching_lb`
  have htw_lb := ring_twist_two_matching_lb k₀ hk₀ hk₀_even B hB_ge2
  have hZB_ge_half : (1 / 2 : ℝ) ≤ Real.exp (B * (k₀ : ℝ) * bulkEnergy h) * ringPartFn k₀ hk₀ B := by
    have h1 := (abs_le.mp hB_R).1
    have hexp_le : Real.exp (-c_dec * (L : ℝ)) ≤ 1 / 2 := by
      have h3 : (3 : ℝ) * Real.exp (-c_dec * (L : ℝ)) ≤ 1 := by
        have hlog : 2 * Real.log 3 / c_dec ≤ (L : ℝ) :=
          le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by dsimp [L_ub] at hL_ub; omega))
        have harg : c_dec * (L : ℝ) ≥ Real.log 3 := by
          have hm := mul_le_mul_of_nonneg_left hlog hc_dec_pos.le
          rw [mul_div_cancel₀ _ hc_dec_pos.ne'] at hm
          have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
          linarith only [hm, hlog3]
        have hle : Real.exp (-c_dec * (L : ℝ)) ≤ (3 : ℝ)⁻¹ := by
          calc Real.exp (-c_dec * (L : ℝ)) ≤ Real.exp (-Real.log 3) := Real.exp_le_exp.mpr (by linarith only [harg])
            _ = (3 : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]
        linarith only [hle]
      linarith only [h3]
    linarith only [h1, hexp_le]
  have hwM_lb : (1 / 4 : ℝ) * Real.exp (-15 * (k₀ : ℝ)) ≤ wM h B k₀ hk₀ := by
    have hZ_pos : 0 < ringPartFn k₀ hk₀ B := ringPartFn_pos k₀ hk₀ B
    have hdiff : Real.exp (-15 * (k₀ : ℝ)) * ringPartFn k₀ hk₀ B ≤
        ringPartFn k₀ hk₀ B - twistedRingPartFn k₀ hk₀ B :=
      (le_div_iff₀ hZ_pos).mp htw_lb
    unfold wM
    have hmul := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos (B * (k₀ : ℝ) * bulkEnergy h)).le
    have hstep : (1 / 2 : ℝ) * Real.exp (-15 * (k₀ : ℝ)) ≤
        Real.exp (B * (k₀ : ℝ) * bulkEnergy h) * (ringPartFn k₀ hk₀ B - twistedRingPartFn k₀ hk₀ B) := by
      calc (1 / 2 : ℝ) * Real.exp (-15 * (k₀ : ℝ))
          ≤ (Real.exp (B * (k₀ : ℝ) * bulkEnergy h) * ringPartFn k₀ hk₀ B) * Real.exp (-15 * (k₀ : ℝ)) :=
            mul_le_mul_of_nonneg_right hZB_ge_half (Real.exp_pos _).le
        _ = Real.exp (B * (k₀ : ℝ) * bulkEnergy h) * (Real.exp (-15 * (k₀ : ℝ)) * ringPartFn k₀ hk₀ B) := by ring
        _ ≤ Real.exp (B * (k₀ : ℝ) * bulkEnergy h) * (ringPartFn k₀ hk₀ B - twistedRingPartFn k₀ hk₀ B) := hmul
    linarith only [hstep]
  have hwM_lb_20 : Real.exp (-20 * (k₀ : ℝ)) ≤ wM h B k₀ hk₀ := by
    have h5 : Real.exp (-5 * (k₀ : ℝ)) ≤ 1 / 4 := by
      have hk1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀
      have h4 : (4 : ℝ) ≤ Real.exp 5 := by linarith only [Real.add_one_le_exp 5]
      calc Real.exp (-5 * (k₀ : ℝ)) ≤ Real.exp (-5) := Real.exp_le_exp.mpr (by linarith only [hk1])
        _ = (Real.exp 5)⁻¹ := Real.exp_neg 5
        _ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
        _ = 1 / 4 := by norm_num
    calc Real.exp (-20 * (k₀ : ℝ))
        = Real.exp (-5 * (k₀ : ℝ)) * Real.exp (-15 * (k₀ : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (1 / 4 : ℝ) * Real.exp (-15 * (k₀ : ℝ)) := mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      _ ≤ wM h B k₀ hk₀ := hwM_lb
  have hwM_pos : 0 < wM h B k₀ hk₀ := lt_of_lt_of_le (Real.exp_pos _) hwM_lb_20
  -- Upper bound on `wM h B k₀ hk₀`
  have hwM_ub : wM h B k₀ hk₀ ≤ Real.exp (-(c_dec / 2) * (k₀ : ℝ)) := by
    have hdiff : wM h B k₀ hk₀ ≤ 3 * Real.exp (-c_dec * (L : ℝ)) := by
      unfold wM
      have h1 := (abs_le.mp hB_R).2
      have h2 := (abs_le.mp hB_T).1
      linarith only [h1, h2]
    have h3_le : 3 * Real.exp (-c_dec * (L : ℝ)) ≤ Real.exp (-(c_dec / 2) * (L : ℝ)) := by
      have hlog : 2 * Real.log 3 / c_dec ≤ (L : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by dsimp [L_ub] at hL_ub; omega))
      have h3 : (3 : ℝ) ≤ Real.exp ((c_dec / 2) * (L : ℝ)) := by
        have harg : Real.log 3 ≤ (c_dec / 2) * (L : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hlog hc_dec_pos.le
          rw [mul_div_cancel₀ _ hc_dec_pos.ne'] at hm; linarith only [hm]
        calc (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp ((c_dec / 2) * (L : ℝ)) := Real.exp_le_exp.mpr harg
      calc 3 * Real.exp (-c_dec * (L : ℝ))
          ≤ Real.exp ((c_dec / 2) * (L : ℝ)) * Real.exp (-c_dec * (L : ℝ)) :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ = Real.exp (-(c_dec / 2) * (L : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hL_to_k₀ : Real.exp (-(c_dec / 2) * (L : ℝ)) ≤ Real.exp (-(c_dec / 2) * (k₀ : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hc_dec_pos, hk₀_le_L])
    exact le_trans hdiff (le_trans h3_le hL_to_k₀)
  -- Bounds on `ρ = wM(B, k₀)^{1/k₀}`: `r_minus ≤ ρ ≤ r_plus`
  have hρ_lo : r_minus ≤ ρ := by
    have hk₀_cast_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk₀
    have h1 : Real.exp (-20) ≤ ρ := by
      have hexp : Real.exp (-20) = (Real.exp (-20 * (k₀ : ℝ))) ^ ((k₀ : ℝ)⁻¹) := by
        rw [← Real.exp_mul]; congr 1; field_simp [hk₀_cast_pos.ne']
      rw [hexp]
      exact Real.rpow_le_rpow (Real.exp_pos _).le hwM_lb_20 (inv_nonneg.mpr hk₀_cast_pos.le)
    exact le_trans (min_le_left _ _) h1
  have hρ_hi : ρ ≤ r_plus := by
    have hk₀_cast_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk₀
    have hexp : r_plus = (Real.exp (-(c_dec / 2) * (k₀ : ℝ))) ^ ((k₀ : ℝ)⁻¹) := by
      dsimp [r_plus]; rw [← Real.exp_mul]; congr 1; field_simp [hk₀_cast_pos.ne']
    rw [hexp]
    exact Real.rpow_le_rpow hwM_pos.le hwM_ub (inv_nonneg.mpr hk₀_cast_pos.le)
  -- Rotation error at `B = C_pow * (8 L)` comparing `wMX` and `wM` at `k₀`
  have hrot_err : |wM h B k₀ hk₀ - wMX h B k₀ hk₀| ≤ (1 / 2 : ℝ) * wM h B k₀ hk₀ := by
    have hB_eq : B = (C_pow : ℝ) * (8 * (L : ℝ)) := by dsimp [B, C_B]; ring
    have herr_H : ∀ {H : Matrix (ChainIdx k₀) (ChainIdx k₀) ℂ} (hH : H.IsHermitian),
        chainGlobalRot k₀ * H = H * chainGlobalRot k₀ →
        |Real.exp ((8 * (L : ℝ)) * (k₀ : ℝ) * bulkEnergy h) * partFn hH (8 * (L : ℝ)) - 1| ≤
          5 * Real.exp (-c_dec * (L : ℝ)) →
        |Real.exp ((8 * (L : ℝ)) * (k₀ : ℝ) * bulkEnergy h) *
            (chainGlobalRot k₀ * NormedSpace.exp (((-(8 * (L : ℝ)) : ℝ) : ℂ) • H)).trace.re - 1| ≤
          5 * Real.exp (-c_dec * (L : ℝ)) →
        0 ≤ Real.exp (B * (k₀ : ℝ) * bulkEnergy h) *
            (partFn hH B - (chainGlobalRot k₀ * NormedSpace.exp (((-B : ℝ) : ℂ) • H)).trace.re) ∧
        Real.exp (B * (k₀ : ℝ) * bulkEnergy h) *
            (partFn hH B - (chainGlobalRot k₀ * NormedSpace.exp (((-B : ℝ) : ℂ) • H)).trace.re) ≤
          2 * (5 * Real.exp (-c_dec * (L : ℝ))) ^ C_pow := by
      intro H hH hcomm h1 h2
      have hpow := tr_sub_rot_pow_le hH (chainGlobalRot_isHermitian k₀)
        (chainGlobalRot_mul_self k₀) hcomm (8 * (L : ℝ)) ((k₀ : ℝ) * bulkEnergy h) hCpow1
      dsimp only at hpow
      have hQ_eq : (((1 / 2 : ℂ) • (1 - chainGlobalRot k₀) *
          (((Real.exp ((8 * (L : ℝ)) * ((k₀ : ℝ) * bulkEnergy h)) : ℝ) : ℂ) •
            hermExp hH (8 * (L : ℝ)))).trace).re =
          Real.exp ((8 * (L : ℝ)) * (k₀ : ℝ) * bulkEnergy h) *
            (partFn hH (8 * (L : ℝ)) -
              (chainGlobalRot k₀ * NormedSpace.exp (((-(8 * (L : ℝ)) : ℝ) : ℂ) • H)).trace.re) / 2 := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
          smul_eq_mul, sub_mul, Matrix.one_mul, Matrix.trace_sub]
        rw [hermExp_eq_matrix_exp hH (8 * (L : ℝ)), ← Complex.ofReal_neg]
        have htr1 : (NormedSpace.exp (((-(8 * (L : ℝ)) : ℝ) : ℂ) • H)).trace = ((partFn hH (8 * (L : ℝ)) : ℝ) : ℂ) :=
          trace_exp_eq_ofReal_partFn hH (8 * (L : ℝ))
        rw [htr1]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
          Complex.sub_im, one_div, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat,
          Complex.inv_im, Complex.im_ofNat]
        ring_nf
      have hQ_le : (((1 / 2 : ℂ) • (1 - chainGlobalRot k₀) *
          (((Real.exp ((8 * (L : ℝ)) * ((k₀ : ℝ) * bulkEnergy h)) : ℝ) : ℂ) •
            hermExp hH (8 * (L : ℝ)))).trace).re ≤ 5 * Real.exp (-c_dec * (L : ℝ)) := by
        rw [hQ_eq]
        have h1hi := (abs_le.mp h1).2
        have h2lo := (abs_le.mp h2).1
        linarith only [h1hi, h2lo]
      have hB_rew : (C_pow : ℝ) * (8 * (L : ℝ)) * ((k₀ : ℝ) * bulkEnergy h) =
          B * (k₀ : ℝ) * bulkEnergy h := by rw [hB_eq]; ring
      have hCL_eq : (C_pow : ℝ) * (8 * (L : ℝ)) = B := hB_eq.symm
      have hLHS_eq : Real.exp ((C_pow : ℝ) * (8 * (L : ℝ)) * ((k₀ : ℝ) * bulkEnergy h)) *
          ((hermExp hH ((C_pow : ℝ) * (8 * (L : ℝ)))).trace.re -
            (chainGlobalRot k₀ * hermExp hH ((C_pow : ℝ) * (8 * (L : ℝ)))).trace.re) =
          Real.exp (B * (k₀ : ℝ) * bulkEnergy h) *
            (partFn hH B - (chainGlobalRot k₀ * NormedSpace.exp (((-B : ℝ) : ℂ) • H)).trace.re) := by
        rw [hB_rew, hCL_eq, ← partFn_eq_trace_re, hermExp_eq_matrix_exp hH B, ← Complex.ofReal_neg]
      rw [← hLHS_eq]
      refine ⟨hpow.2.2.2.1, le_trans hpow.2.2.2.2 ?_⟩
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpow.1 hQ_le C_pow) (by norm_num)
    have hE_ring := herr_H (ringChainHam_isHermitian k₀ hk₀) (chainGlobalRot_comm_ringChainHam k₀ hk₀)
      (by
        change |Real.exp (8 * (L : ℝ) * (k₀ : ℝ) * bulkEnergy h) * ringPartFn k₀ hk₀ (8 * (L : ℝ)) - 1| ≤
          5 * Real.exp (-c_dec * (L : ℝ))
        linarith only [h8_R, Real.exp_pos (-c_dec * (L : ℝ))])
      (by linarith only [h8_RX, Real.exp_pos (-c_dec * (L : ℝ))])
    have hE_tw := herr_H (twistedRingChainHam_isHermitian k₀ hk₀)
      (chainGlobalRot_comm_twistedRingChainHam k₀ hk₀) h8_T h8_TX
    have hE_ring1 : 0 ≤ Real.exp (B * (k₀ : ℝ) * bulkEnergy h) *
        (ringPartFn k₀ hk₀ B -
          (chainGlobalRot k₀ * NormedSpace.exp (((-B : ℝ) : ℂ) • ringChainHam k₀ hk₀)).trace.re) := hE_ring.1
    have hE_ring2 : Real.exp (B * (k₀ : ℝ) * bulkEnergy h) *
        (ringPartFn k₀ hk₀ B -
          (chainGlobalRot k₀ * NormedSpace.exp (((-B : ℝ) : ℂ) • ringChainHam k₀ hk₀)).trace.re) ≤
        2 * (5 * Real.exp (-c_dec * (L : ℝ))) ^ C_pow := hE_ring.2
    have hE_tw1 : 0 ≤ Real.exp (B * (k₀ : ℝ) * bulkEnergy h) *
        (twistedRingPartFn k₀ hk₀ B -
          (chainGlobalRot k₀ * NormedSpace.exp (((-B : ℝ) : ℂ) • twistedRingChainHam k₀ hk₀)).trace.re) := hE_tw.1
    have hE_tw2 : Real.exp (B * (k₀ : ℝ) * bulkEnergy h) *
        (twistedRingPartFn k₀ hk₀ B -
          (chainGlobalRot k₀ * NormedSpace.exp (((-B : ℝ) : ℂ) • twistedRingChainHam k₀ hk₀)).trace.re) ≤
        2 * (5 * Real.exp (-c_dec * (L : ℝ))) ^ C_pow := hE_tw.2
    have hsub_eq : wM h B k₀ hk₀ - wMX h B k₀ hk₀ =
        (Real.exp (B * (k₀ : ℝ) * bulkEnergy h) *
          (ringPartFn k₀ hk₀ B -
            (chainGlobalRot k₀ * NormedSpace.exp (((-B : ℝ) : ℂ) • ringChainHam k₀ hk₀)).trace.re) -
        Real.exp (B * (k₀ : ℝ) * bulkEnergy h) *
          (twistedRingPartFn k₀ hk₀ B -
            (chainGlobalRot k₀ * NormedSpace.exp (((-B : ℝ) : ℂ) • twistedRingChainHam k₀ hk₀)).trace.re)) / 2 := by
      unfold wM wMX; ring
    have habs_le : |wM h B k₀ hk₀ - wMX h B k₀ hk₀| ≤ (5 * Real.exp (-c_dec * (L : ℝ))) ^ C_pow := by
      rw [hsub_eq]
      exact abs_le.mpr ⟨by linarith only [hE_ring1, hE_tw2], by linarith only [hE_tw1, hE_ring2]⟩
    have hpow_bound : (5 * Real.exp (-c_dec * (L : ℝ))) ^ C_pow ≤ (1 / 8 : ℝ) * Real.exp (-15 * (L : ℝ)) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have hexp20 : Real.exp ((C_pow : ℝ) * (-c_dec * (L : ℝ))) ≤ Real.exp (-20 * (L : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith only [hCpow_ge, Nat.cast_nonneg (α := ℝ) L])
      have h5_exp : (5 : ℝ) ^ C_pow * Real.exp (-5 * (L : ℝ)) ≤ 1 / 8 := by
        have hlog : Real.log (16 * (5 : ℝ) ^ C_pow) / 5 ≤ (L : ℝ) :=
          le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by dsimp [L_rot] at hL_rot; omega))
        have h16 : 16 * (5 : ℝ) ^ C_pow ≤ Real.exp (5 * (L : ℝ)) := by
          have harg : Real.log (16 * (5 : ℝ) ^ C_pow) ≤ 5 * (L : ℝ) := by linarith only [hlog]
          calc 16 * (5 : ℝ) ^ C_pow = Real.exp (Real.log (16 * (5 : ℝ) ^ C_pow)) :=
                (Real.exp_log (by positivity)).symm
            _ ≤ Real.exp (5 * (L : ℝ)) := Real.exp_le_exp.mpr harg
        have hmul : (16 * (5 : ℝ) ^ C_pow) * Real.exp (-5 * (L : ℝ)) ≤ 1 := by
          calc (16 * (5 : ℝ) ^ C_pow) * Real.exp (-5 * (L : ℝ))
              ≤ Real.exp (5 * (L : ℝ)) * Real.exp (-5 * (L : ℝ)) :=
                mul_le_mul_of_nonneg_right h16 (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, show 5 * (L : ℝ) + -5 * (L : ℝ) = 0 by ring, Real.exp_zero]
        linarith only [hmul]
      calc (5 : ℝ) ^ C_pow * Real.exp ((C_pow : ℝ) * (-c_dec * (L : ℝ)))
          ≤ (5 : ℝ) ^ C_pow * Real.exp (-20 * (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp20 (by positivity)
        _ = ((5 : ℝ) ^ C_pow * Real.exp (-5 * (L : ℝ))) * Real.exp (-15 * (L : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (1 / 8 : ℝ) * Real.exp (-15 * (L : ℝ)) :=
            mul_le_mul_of_nonneg_right h5_exp (Real.exp_pos _).le
    have hL_k0 : Real.exp (-15 * (L : ℝ)) ≤ Real.exp (-15 * (k₀ : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith only [hk₀_le_L])
    calc |wM h B k₀ hk₀ - wMX h B k₀ hk₀|
        ≤ (1 / 8 : ℝ) * Real.exp (-15 * (L : ℝ)) := le_trans habs_le hpow_bound
      _ ≤ (1 / 8 : ℝ) * Real.exp (-15 * (k₀ : ℝ)) := mul_le_mul_of_nonneg_left hL_k0 (by norm_num)
      _ ≤ (1 / 2 : ℝ) * wM h B k₀ hk₀ := by linarith only [hwM_lb]
  have hwMX_lo : (1 / 2 : ℝ) * wM h B k₀ hk₀ ≤ wMX h B k₀ hk₀ := by linarith only [(abs_le.mp hrot_err).2]
  have hwMX_hi : wMX h B k₀ hk₀ ≤ (3 / 2 : ℝ) * wM h B k₀ hk₀ := by linarith only [(abs_le.mp hrot_err).1]
  -- Short length `j = 2 * (⌊√L⌋ / 2 + 1)`
  let j : ℕ := 2 * (Nat.floor (Real.sqrt (L : ℝ)) / 2 + 1)
  have hj_even : Even j := ⟨Nat.floor (Real.sqrt (L : ℝ)) / 2 + 1, by dsimp [j]; omega⟩
  have hsqrt_ge8 : (8 : ℝ) ≤ Real.sqrt (L : ℝ) := by
    have h64 : (64 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL64
    calc (8 : ℝ) = Real.sqrt (8 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (L : ℝ) := Real.sqrt_le_sqrt (by linarith only [h64])
  have hfl_ge8 : 8 ≤ Nat.floor (Real.sqrt (L : ℝ)) :=
    Nat.le_floor (by exact_mod_cast hsqrt_ge8)
  have hj_ge4 : 4 ≤ j := by dsimp [j]; omega
  have hj_pos : 0 < j := by omega
  have hj_gt_sqrt : Real.sqrt (L : ℝ) < (j : ℝ) := by
    have hlt : Real.sqrt (L : ℝ) < (Nat.floor (Real.sqrt (L : ℝ)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hle : Nat.floor (Real.sqrt (L : ℝ)) + 1 ≤ j := by dsimp [j]; omega
    have hle' : (Nat.floor (Real.sqrt (L : ℝ)) : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hle
    linarith only [hlt, hle']
  have hj_le_sqrt2 : (j : ℝ) ≤ Real.sqrt (L : ℝ) + 2 := by
    have hle1 : (Nat.floor (Real.sqrt (L : ℝ)) : ℝ) ≤ Real.sqrt (L : ℝ) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hle2 : j ≤ Nat.floor (Real.sqrt (L : ℝ)) + 2 := by dsimp [j]; omega
    have hle2' : (j : ℝ) ≤ (Nat.floor (Real.sqrt (L : ℝ)) : ℝ) + 2 := by exact_mod_cast hle2
    linarith only [hle1, hle2']
  have hj_le_2sqrt : (j : ℝ) ≤ 2 * Real.sqrt (L : ℝ) := by linarith only [hj_le_sqrt2, hsqrt_ge8]
  have hj_le_L4 : j ≤ L / 4 := by
    have hsq : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg L)
    have h1 : (j : ℝ) ≤ (L : ℝ) / 4 := by nlinarith only [hj_le_2sqrt, hsqrt_ge8, hsq]
    have h2 : (4 * j : ℝ) ≤ (L : ℝ) := by linarith only [h1]
    have h3 : 4 * j ≤ L := by exact_mod_cast h2
    omega
  have hj_le_half_k₀ : 2 * j ≤ k₀ := by dsimp [k₀]; omega
  -- Short-length trace upper bound `exp(B j e) * ringPartFn j _ B ≤ 2`
  have hTj_M : Real.exp (B * (j : ℝ) * bulkEnergy h) * ringPartFn j hj_pos B ≤ 2 := by
    have hB_ge3j : 3 * (j : ℝ) ≤ B := by
      have hjl : (j : ℝ) ≤ (L : ℝ) := by
        have hle : j ≤ L := by omega
        exact_mod_cast hle
      dsimp [B]; nlinarith only [hCB_ge8, hjl, Nat.cast_nonneg (α := ℝ) j]
    obtain ⟨_, hEj, hj_t⟩ := hring j hj_ge4 hj_even
    obtain ⟨hRj, _⟩ := hj_t B hB_ge3j
    have hsqrt_lb : 24 * C_B * C_ring / a_r ^ 3 ≤ Real.sqrt (L : ℝ) := by
      have h1 : (24 * C_B * C_ring / a_r ^ 3) ^ 2 ≤ (L : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by dsimp [L_short] at hL_short; omega))
      calc 24 * C_B * C_ring / a_r ^ 3
          = Real.sqrt ((24 * C_B * C_ring / a_r ^ 3) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (L : ℝ) := Real.sqrt_le_sqrt h1
    exact short_ring_trace_le_two h (by linarith only [hCB_ge8]) hCr_pos ha_pos
      hj_pos hj_gt_sqrt hsqrt_lb hEj hRj
  have hTj_MX : Real.exp (B * (j : ℝ) * bulkEnergy h) *
      (chainGlobalRot j * NormedSpace.exp (((-B : ℝ) : ℂ) • ringChainHam j hj_pos)).trace.re ≤ 2 := by
    have habs := abs_rot_trace_le_partFn (ringChainHam_isHermitian j hj_pos)
      (chainGlobalRot_isHermitian j) (chainGlobalRot_mul_self j) B
    rw [hermExp_eq_matrix_exp (ringChainHam_isHermitian j hj_pos) B, ← Complex.ofReal_neg] at habs
    have hle : (chainGlobalRot j * NormedSpace.exp (((-B : ℝ) : ℂ) • ringChainHam j hj_pos)).trace.re ≤
        ringPartFn j hj_pos B := (abs_le.mp habs).2
    exact le_trans (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le) hTj_M
  -- Now prove the `wM` and `wMX` bounds for all even `k ∈ [L / 4, 8 * L]`
  have hρ_pow : ∀ k : ℕ, ρ ^ k = wM h B k₀ hk₀ ^ ((k : ℝ) / (k₀ : ℝ)) := fun k => by
    dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hwM_pos.le, div_eq_inv_mul, mul_comm]
  have hodd_k : ∀ (k : ℕ) (hk : 0 < k), Even k → L / 4 ≤ k → k ≤ 8 * L →
      ρ ^ k * Real.exp (-2000 * Real.sqrt (L : ℝ)) ≤ wM h B k hk ∧
      wM h B k hk ≤ ρ ^ k * Real.exp (2000 * Real.sqrt (L : ℝ)) ∧
      ρ ^ k * Real.exp (-2000 * Real.sqrt (L : ℝ)) ≤ wMX h B k hk ∧
      wMX h B k hk ≤ ρ ^ k * Real.exp (2000 * Real.sqrt (L : ℝ)) := by
    intro k hk hk_even hk_lo hk_hi
    have hjk : j ≤ k := le_trans hj_le_L4 hk_lo
    have hk_le16 : k ≤ 16 * k₀ := by dsimp [k₀]; omega
    let scal : ℝ := Real.exp (B * bulkEnergy h)
    have hscal_pow : ∀ m : ℕ, scal ^ m = Real.exp (B * (m : ℝ) * bulkEnergy h) := fun m => by
      dsimp [scal]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hlim_M_odd : ∀ m : ℕ, (hm : 0 < m) →
        Tendsto (fun s : ℕ => (oddProj s * (scal • transferMat s B) ^ m).trace) atTop (nhds (wM h B m hm)) := fun m hm => by
      have h1 := ((tendsto_transferMat_pow_trace m hm hB_pos.le).sub
        (tendsto_histParityMat_mul_transferMat_pow_trace m hm hB_pos.le)).const_mul (scal ^ m / 2)
      have hval : scal ^ m / 2 * (ringPartFn m hm B - twistedRingPartFn m hm B) = wM h B m hm := by
        unfold wM; rw [hscal_pow m]; ring
      rw [hval] at h1
      refine h1.congr fun s => ?_
      have htr := trace_sub_involution_mul_pow (scal • transferMat s B) (histParityMat s) m
      rw [smul_pow, Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at htr
      change scal ^ m / 2 * (((transferMat s B) ^ m).trace - (histParityMat s * (transferMat s B) ^ m).trace) =
        (((1 / 2 : ℝ) • (1 - histParityMat s)) * (scal • transferMat s B) ^ m).trace
      rw [smul_pow]
      linarith only [htr, show scal ^ m / 2 * (((transferMat s B) ^ m).trace -
        (histParityMat s * (transferMat s B) ^ m).trace) =
        (scal ^ m * ((transferMat s B) ^ m).trace -
          scal ^ m * (histParityMat s * (transferMat s B) ^ m).trace) / 2 by ring]
    have hlim_MX_odd : ∀ m : ℕ, (hm : 0 < m) →
        Tendsto (fun s : ℕ => (oddProj s * (scal • rotTransferMat s B) ^ m).trace) atTop (nhds (wMX h B m hm)) := fun m hm => by
      have h1 := ((tendsto_rotTransferMat_pow_trace m hm hB_pos.le).sub
        (tendsto_histParityMat_mul_rotTransferMat_pow_trace m hm hB_pos.le)).const_mul (scal ^ m / 2)
      have hval : scal ^ m / 2 *
          ((chainGlobalRot m * NormedSpace.exp (((-B : ℝ) : ℂ) • ringChainHam m hm)).trace.re -
           (chainGlobalRot m * NormedSpace.exp (((-B : ℝ) : ℂ) • twistedRingChainHam m hm)).trace.re) =
          wMX h B m hm := by
        unfold wMX; rw [hscal_pow m]; ring
      rw [hval] at h1
      refine h1.congr fun s => ?_
      have htr := trace_sub_involution_mul_pow (scal • rotTransferMat s B) (histParityMat s) m
      rw [smul_pow, Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at htr
      change scal ^ m / 2 * (((rotTransferMat s B) ^ m).trace - (histParityMat s * (rotTransferMat s B) ^ m).trace) =
        (((1 / 2 : ℝ) • (1 - histParityMat s)) * (scal • rotTransferMat s B) ^ m).trace
      rw [smul_pow]
      linarith only [htr, show scal ^ m / 2 * (((rotTransferMat s B) ^ m).trace -
        (histParityMat s * (rotTransferMat s B) ^ m).trace) =
        (scal ^ m * ((rotTransferMat s B) ^ m).trace -
          scal ^ m * (histParityMat s * (rotTransferMat s B) ^ m).trace) / 2 by ring]
    have hlim_M_j : Tendsto (fun s : ℕ => ((scal • transferMat s B) ^ j).trace) atTop
        (nhds (Real.exp (B * (j : ℝ) * bulkEnergy h) * ringPartFn j hj_pos B)) := by
      have h1 := (tendsto_transferMat_pow_trace j hj_pos hB_pos.le).const_mul (scal ^ j)
      rw [hscal_pow j] at h1
      refine h1.congr fun s => by rw [smul_pow, Matrix.trace_smul, smul_eq_mul, hscal_pow j]
    have hlim_MX_j : Tendsto (fun s : ℕ => ((scal • rotTransferMat s B) ^ j).trace) atTop
        (nhds (Real.exp (B * (j : ℝ) * bulkEnergy h) *
          (chainGlobalRot j * NormedSpace.exp (((-B : ℝ) : ℂ) • ringChainHam j hj_pos)).trace.re)) := by
      have h1 := (tendsto_rotTransferMat_pow_trace j hj_pos hB_pos.le).const_mul (scal ^ j)
      rw [hscal_pow j] at h1
      refine h1.congr fun s => by rw [smul_pow, Matrix.trace_smul, smul_eq_mul, hscal_pow j]
    have hM_sand := odd_weight_ratio_from_trotter_limit
      (A := fun s => ⟨s, scal • transferMat s B⟩)
      (fun s => by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (transferMat_isHermitian s B).eq]; simp)
      (fun s => by rw [Matrix.mul_smul, Matrix.smul_mul, histParityMat_comm_transferMat])
      hj_pos hj_even hk_even hk₀_even hjk hj_le_half_k₀ hk_le16
      (hlim_M_odd k hk) (hlim_M_odd k₀ hk₀) hlim_M_j hTj_M
      (le_trans (Real.exp_le_exp.mpr (by nlinarith only [Nat.cast_nonneg (α := ℝ) k₀])) hwM_lb_20)
    have hwMX_lb24 : Real.exp (-24 * (k₀ : ℝ)) ≤ wMX h B k₀ hk₀ := by
      have h1 : Real.exp (-4 * (k₀ : ℝ)) ≤ 1 / 2 := by
        have hk1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀
        have h2 : (2 : ℝ) ≤ Real.exp 4 := by linarith only [Real.add_one_le_exp 4]
        calc Real.exp (-4 * (k₀ : ℝ)) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith only [hk1])
          _ = (Real.exp 4)⁻¹ := Real.exp_neg 4
          _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
          _ = 1 / 2 := by norm_num
      calc Real.exp (-24 * (k₀ : ℝ))
          = Real.exp (-4 * (k₀ : ℝ)) * Real.exp (-20 * (k₀ : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ (1 / 2 : ℝ) * wM h B k₀ hk₀ := mul_le_mul h1 hwM_lb_20 (Real.exp_pos _).le (by norm_num)
        _ ≤ wMX h B k₀ hk₀ := hwMX_lo
    have hMX_sand := odd_weight_ratio_from_trotter_limit
      (A := fun s => ⟨s, scal • rotTransferMat s B⟩)
      (fun s => by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (rotTransferMat_isHermitian s B).eq]; simp)
      (fun s => by rw [Matrix.mul_smul, Matrix.smul_mul, histParityMat_comm_rotTransferMat])
      hj_pos hj_even hk_even hk₀_even hjk hj_le_half_k₀ hk_le16
      (hlim_MX_odd k hk) (hlim_MX_odd k₀ hk₀) hlim_MX_j hTj_MX hwMX_lb24
    have hC_bound1 : 16 * (54 * (j : ℝ) + 2) + 16 ≤ 2000 * Real.sqrt (L : ℝ) := by
      linarith only [hj_le_2sqrt, hsqrt_ge8]
    have hC_bound2 : 54 * (j : ℝ) + 2 + 16 ≤ 2000 * Real.sqrt (L : ℝ) := by
      linarith only [hj_le_2sqrt, hsqrt_ge8]
    have hM_lo : ρ ^ k * Real.exp (-2000 * Real.sqrt (L : ℝ)) ≤ wM h B k hk := by
      rw [hρ_pow k]
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hC_bound1]))
        (Real.rpow_nonneg hwM_pos.le _)) hM_sand.1
    have hM_hi : wM h B k hk ≤ ρ ^ k * Real.exp (2000 * Real.sqrt (L : ℝ)) := by
      rw [hρ_pow k]
      refine le_trans hM_sand.2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hC_bound2]))
        (Real.rpow_nonneg hwM_pos.le _))
    -- Relate `wMX(k₀)^{k/k₀}` to `ρ^k = wM(k₀)^{k/k₀}`
    have hrat_nn : 0 ≤ (k : ℝ) / (k₀ : ℝ) := by positivity
    have hrat_le16 : (k : ℝ) / (k₀ : ℝ) ≤ 16 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hk₀)]; exact_mod_cast hk_le16
    have hMX_pow_lo : Real.exp (-16) * ρ ^ k ≤ wMX h B k₀ hk₀ ^ ((k : ℝ) / (k₀ : ℝ)) := by
      rw [hρ_pow k]
      have h1 : ((1 / 2 : ℝ) * wM h B k₀ hk₀) ^ ((k : ℝ) / (k₀ : ℝ)) ≤
          wMX h B k₀ hk₀ ^ ((k : ℝ) / (k₀ : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hwMX_lo hrat_nn
      rw [Real.mul_rpow (by norm_num) hwM_pos.le] at h1
      have hhalf : Real.exp (-16) ≤ (1 / 2 : ℝ) ^ ((k : ℝ) / (k₀ : ℝ)) := by
        have h2e : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
          have h2e1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
          rw [Real.exp_neg]; exact le_trans (inv_anti₀ (by norm_num) h2e1) (by norm_num)
        calc Real.exp (-16) ≤ Real.exp (-((k : ℝ) / (k₀ : ℝ))) := Real.exp_le_exp.mpr (by linarith only [hrat_le16])
          _ = (Real.exp (-1)) ^ ((k : ℝ) / (k₀ : ℝ)) := by
                rw [← Real.exp_mul]; congr 1; ring
          _ ≤ (1 / 2 : ℝ) ^ ((k : ℝ) / (k₀ : ℝ)) :=
                Real.rpow_le_rpow (Real.exp_pos _).le h2e hrat_nn
      exact le_trans (mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hwM_pos.le _)) h1
    have hMX_pow_hi : wMX h B k₀ hk₀ ^ ((k : ℝ) / (k₀ : ℝ)) ≤ Real.exp 16 * ρ ^ k := by
      rw [hρ_pow k]
      have h1 : wMX h B k₀ hk₀ ^ ((k : ℝ) / (k₀ : ℝ)) ≤
          ((3 / 2 : ℝ) * wM h B k₀ hk₀) ^ ((k : ℝ) / (k₀ : ℝ)) :=
        Real.rpow_le_rpow (by linarith only [hwMX_lo, hwM_pos]) hwMX_hi hrat_nn
      rw [Real.mul_rpow (by norm_num) hwM_pos.le] at h1
      have h32 : (3 / 2 : ℝ) ^ ((k : ℝ) / (k₀ : ℝ)) ≤ Real.exp 16 := by
        have hle : (3 / 2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
        calc (3 / 2 : ℝ) ^ ((k : ℝ) / (k₀ : ℝ))
            ≤ (Real.exp 1) ^ ((k : ℝ) / (k₀ : ℝ)) := Real.rpow_le_rpow (by norm_num) hle hrat_nn
          _ = Real.exp ((k : ℝ) / (k₀ : ℝ)) := by rw [← Real.exp_mul, one_mul]
          _ ≤ Real.exp 16 := Real.exp_le_exp.mpr hrat_le16
      exact le_trans h1 (mul_le_mul_of_nonneg_right h32 (Real.rpow_nonneg hwM_pos.le _))
    have hρ_nn : 0 ≤ ρ := le_trans hrm_pos.le hρ_lo
    have hMX_lo : ρ ^ k * Real.exp (-2000 * Real.sqrt (L : ℝ)) ≤ wMX h B k hk := by
      calc ρ ^ k * Real.exp (-2000 * Real.sqrt (L : ℝ))
          ≤ ρ ^ k * Real.exp (-16 + -(16 * (54 * (j : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hC_bound1])) (pow_nonneg hρ_nn _)
        _ = (Real.exp (-16) * ρ ^ k) * Real.exp (-(16 * (54 * (j : ℝ) + 2))) := by
            rw [Real.exp_add]; ring
        _ ≤ wMX h B k₀ hk₀ ^ ((k : ℝ) / (k₀ : ℝ)) * Real.exp (-(16 * (54 * (j : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_right hMX_pow_lo (Real.exp_pos _).le
        _ ≤ wMX h B k hk := hMX_sand.1
    have hMX_hi : wMX h B k hk ≤ ρ ^ k * Real.exp (2000 * Real.sqrt (L : ℝ)) := by
      calc wMX h B k hk
          ≤ wMX h B k₀ hk₀ ^ ((k : ℝ) / (k₀ : ℝ)) * Real.exp (54 * (j : ℝ) + 2) := hMX_sand.2
        _ ≤ (Real.exp 16 * ρ ^ k) * Real.exp (54 * (j : ℝ) + 2) :=
            mul_le_mul_of_nonneg_right hMX_pow_hi (Real.exp_pos _).le
        _ = ρ ^ k * Real.exp (16 + (54 * (j : ℝ) + 2)) := by rw [Real.exp_add 16]; ring
        _ ≤ ρ ^ k * Real.exp (2000 * Real.sqrt (L : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hC_bound2])) (pow_nonneg hρ_nn _)
    exact ⟨hM_lo, hM_hi, hMX_lo, hMX_hi⟩
  -- Arbitrary-parity `m ∈ [L / 4, 4 * L]` via `2 * m`
  refine ⟨hρ_lo, hρ_hi, hwMX_lo, hwMX_hi, hodd_k, ?_⟩
  intro m hm_lo hm_hi h2m
  obtain ⟨hM1, hM2, hMX1, hMX2⟩ := hodd_k (2 * m) h2m ⟨m, by omega⟩ (by omega) (by omega)
  have hρ_nn : 0 ≤ ρ := le_trans hrm_pos.le hρ_lo
  have hsqrt_lo : ∀ w : ℝ, ρ ^ (2 * m) * Real.exp (-2000 * Real.sqrt (L : ℝ)) ≤ w →
      ρ ^ m * Real.exp (-2000 * Real.sqrt (L : ℝ)) ≤ Real.sqrt w := fun w hw => by
    have hsq : (ρ ^ m * Real.exp (-2000 * Real.sqrt (L : ℝ))) ^ 2 ≤ w := by
      calc (ρ ^ m * Real.exp (-2000 * Real.sqrt (L : ℝ))) ^ 2
          = ρ ^ (2 * m) * Real.exp (-4000 * Real.sqrt (L : ℝ)) := by
            rw [mul_pow, ← pow_mul, mul_comm m 2, ← Real.exp_nat_mul]; congr 2; ring
        _ ≤ ρ ^ (2 * m) * Real.exp (-2000 * Real.sqrt (L : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [Real.sqrt_nonneg (L : ℝ)]))
              (pow_nonneg hρ_nn _)
        _ ≤ w := hw
    calc ρ ^ m * Real.exp (-2000 * Real.sqrt (L : ℝ))
        = Real.sqrt ((ρ ^ m * Real.exp (-2000 * Real.sqrt (L : ℝ))) ^ 2) :=
          (Real.sqrt_sq (mul_nonneg (pow_nonneg hρ_nn _) (Real.exp_pos _).le)).symm
      _ ≤ Real.sqrt w := Real.sqrt_le_sqrt hsq
  have hsqrt_hi : ∀ w : ℝ, w ≤ ρ ^ (2 * m) * Real.exp (2000 * Real.sqrt (L : ℝ)) →
      Real.sqrt w ≤ ρ ^ m * Real.exp (2000 * Real.sqrt (L : ℝ)) := fun w hw => by
    have hsq : w ≤ (ρ ^ m * Real.exp (2000 * Real.sqrt (L : ℝ))) ^ 2 := by
      calc w ≤ ρ ^ (2 * m) * Real.exp (2000 * Real.sqrt (L : ℝ)) := hw
        _ ≤ ρ ^ (2 * m) * Real.exp (4000 * Real.sqrt (L : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [Real.sqrt_nonneg (L : ℝ)]))
              (pow_nonneg hρ_nn _)
        _ = (ρ ^ m * Real.exp (2000 * Real.sqrt (L : ℝ))) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm m 2, ← Real.exp_nat_mul]; congr 2; ring
    calc Real.sqrt w ≤ Real.sqrt ((ρ ^ m * Real.exp (2000 * Real.sqrt (L : ℝ))) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = ρ ^ m * Real.exp (2000 * Real.sqrt (L : ℝ)) :=
          Real.sqrt_sq (mul_nonneg (pow_nonneg hρ_nn _) (Real.exp_pos _).le)
  exact ⟨hsqrt_lo _ hM1, hsqrt_hi _ hM2, hsqrt_lo _ hMX1, hsqrt_hi _ hMX2⟩

/-- **Section 5.1 Main Theorem (Eq. `eq:odd`)**:
    Instantiation of `common_odd_decay_rate_ge` at `C_pow = C_pow₀`. -/
theorem common_odd_decay_rate (h : BaseTraceHyp) :
    ∃ (C_B : ℝ) (L₀ : ℕ) (_hL₀ : 4 ≤ L₀) (r_minus r_plus C_odd : ℝ),
      2 ≤ C_B ∧ 0 < r_minus ∧ r_minus < r_plus ∧ r_plus < 1 ∧ 0 < C_odd ∧
      ∀ (L : ℕ) (_hL : L₀ ≤ L),
        let B : ℝ := C_B * (L : ℝ)
        let k₀ : ℕ := 2 * (L / 2)
        have hk₀ : 0 < k₀ := by dsimp [k₀]; omega
        let ρ : ℝ := (wM h B k₀ hk₀) ^ ((k₀ : ℝ)⁻¹)
        r_minus ≤ ρ ∧ ρ ≤ r_plus ∧
        (1 / 2 : ℝ) * wM h B k₀ hk₀ ≤ wMX h B k₀ hk₀ ∧
        wMX h B k₀ hk₀ ≤ (3 / 2 : ℝ) * wM h B k₀ hk₀ ∧
        (∀ (k : ℕ) (hk : 0 < k), Even k → L / 4 ≤ k → k ≤ 8 * L →
          ρ ^ k * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ wM h B k hk ∧
          wM h B k hk ≤ ρ ^ k * Real.exp (C_odd * Real.sqrt (L : ℝ)) ∧
          ρ ^ k * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ wMX h B k hk ∧
          wMX h B k hk ≤ ρ ^ k * Real.exp (C_odd * Real.sqrt (L : ℝ))) ∧
        (∀ (m : ℕ) (_hm_lo : L / 4 ≤ m) (_hm_hi : m ≤ 4 * L),
          have h2m : 0 < 2 * m := by omega
          ρ ^ m * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ Real.sqrt (wM h B (2 * m) h2m) ∧
          Real.sqrt (wM h B (2 * m) h2m) ≤ ρ ^ m * Real.exp (C_odd * Real.sqrt (L : ℝ)) ∧
          ρ ^ m * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ Real.sqrt (wMX h B (2 * m) h2m) ∧
          Real.sqrt (wMX h B (2 * m) h2m) ≤ ρ ^ m * Real.exp (C_odd * Real.sqrt (L : ℝ))) := by
  obtain ⟨C_pow₀, r_minus, r_plus, C_odd, hC1, hrm, hrmp, hrp1, hCodd, hall⟩ :=
    common_odd_decay_rate_ge h
  obtain ⟨L₀, hL₀, hL⟩ := hall C_pow₀ le_rfl
  have hCB2 : 2 ≤ 8 * (C_pow₀ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (C_pow₀ : ℝ) := by exact_mod_cast hC1
    linarith
  exact ⟨8 * (C_pow₀ : ℝ), L₀, hL₀, r_minus, r_plus, C_odd, hCB2, hrm, hrmp, hrp1, hCodd, hL⟩

/-- Unconditional specialization of `common_odd_decay_rate_ge` using `OpenChainCert`. -/
theorem common_odd_decay_rate_ge_uncond :
    ∃ (C_pow₀ : ℕ) (r_minus r_plus C_odd : ℝ),
      1 ≤ C_pow₀ ∧ 0 < r_minus ∧ r_minus < r_plus ∧ r_plus < 1 ∧ 0 < C_odd ∧
      ∀ (C_pow : ℕ), C_pow₀ ≤ C_pow →
        let C_B : ℝ := 8 * (C_pow : ℝ)
        ∃ (L₀ : ℕ) (_hL₀ : 4 ≤ L₀),
          ∀ (L : ℕ) (_hL : L₀ ≤ L),
            let B : ℝ := C_B * (L : ℝ)
            let k₀ : ℕ := 2 * (L / 2)
            have hk₀ : 0 < k₀ := by dsimp [k₀]; omega
            let ρ : ℝ := (wM canonicalBaseTraceHyp B k₀ hk₀) ^ ((k₀ : ℝ)⁻¹)
            r_minus ≤ ρ ∧ ρ ≤ r_plus ∧
            (1 / 2 : ℝ) * wM canonicalBaseTraceHyp B k₀ hk₀ ≤ wMX canonicalBaseTraceHyp B k₀ hk₀ ∧
            wMX canonicalBaseTraceHyp B k₀ hk₀ ≤ (3 / 2 : ℝ) * wM canonicalBaseTraceHyp B k₀ hk₀ ∧
            (∀ (k : ℕ) (hk : 0 < k), Even k → L / 4 ≤ k → k ≤ 8 * L →
              ρ ^ k * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ wM canonicalBaseTraceHyp B k hk ∧
              wM canonicalBaseTraceHyp B k hk ≤ ρ ^ k * Real.exp (C_odd * Real.sqrt (L : ℝ)) ∧
              ρ ^ k * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ wMX canonicalBaseTraceHyp B k hk ∧
              wMX canonicalBaseTraceHyp B k hk ≤ ρ ^ k * Real.exp (C_odd * Real.sqrt (L : ℝ))) ∧
            (∀ (m : ℕ) (_hm_lo : L / 4 ≤ m) (_hm_hi : m ≤ 4 * L),
              have h2m : 0 < 2 * m := by omega
              ρ ^ m * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ Real.sqrt (wM canonicalBaseTraceHyp B (2 * m) h2m) ∧
              Real.sqrt (wM canonicalBaseTraceHyp B (2 * m) h2m) ≤ ρ ^ m * Real.exp (C_odd * Real.sqrt (L : ℝ)) ∧
              ρ ^ m * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ Real.sqrt (wMX canonicalBaseTraceHyp B (2 * m) h2m) ∧
              Real.sqrt (wMX canonicalBaseTraceHyp B (2 * m) h2m) ≤ ρ ^ m * Real.exp (C_odd * Real.sqrt (L : ℝ))) :=
  common_odd_decay_rate_ge canonicalBaseTraceHyp

/-- Unconditional specialization of `common_odd_decay_rate` using `OpenChainCert`. -/
theorem common_odd_decay_rate_uncond :
    ∃ (C_B : ℝ) (L₀ : ℕ) (_hL₀ : 4 ≤ L₀) (r_minus r_plus C_odd : ℝ),
      2 ≤ C_B ∧ 0 < r_minus ∧ r_minus < r_plus ∧ r_plus < 1 ∧ 0 < C_odd ∧
      ∀ (L : ℕ) (_hL : L₀ ≤ L),
        let B : ℝ := C_B * (L : ℝ)
        let k₀ : ℕ := 2 * (L / 2)
        have hk₀ : 0 < k₀ := by dsimp [k₀]; omega
        let ρ : ℝ := (wM canonicalBaseTraceHyp B k₀ hk₀) ^ ((k₀ : ℝ)⁻¹)
        r_minus ≤ ρ ∧ ρ ≤ r_plus ∧
        (1 / 2 : ℝ) * wM canonicalBaseTraceHyp B k₀ hk₀ ≤ wMX canonicalBaseTraceHyp B k₀ hk₀ ∧
        wMX canonicalBaseTraceHyp B k₀ hk₀ ≤ (3 / 2 : ℝ) * wM canonicalBaseTraceHyp B k₀ hk₀ ∧
        (∀ (k : ℕ) (hk : 0 < k), Even k → L / 4 ≤ k → k ≤ 8 * L →
          ρ ^ k * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ wM canonicalBaseTraceHyp B k hk ∧
          wM canonicalBaseTraceHyp B k hk ≤ ρ ^ k * Real.exp (C_odd * Real.sqrt (L : ℝ)) ∧
          ρ ^ k * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ wMX canonicalBaseTraceHyp B k hk ∧
          wMX canonicalBaseTraceHyp B k hk ≤ ρ ^ k * Real.exp (C_odd * Real.sqrt (L : ℝ))) ∧
        (∀ (m : ℕ) (_hm_lo : L / 4 ≤ m) (_hm_hi : m ≤ 4 * L),
          have h2m : 0 < 2 * m := by omega
          ρ ^ m * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ Real.sqrt (wM canonicalBaseTraceHyp B (2 * m) h2m) ∧
          Real.sqrt (wM canonicalBaseTraceHyp B (2 * m) h2m) ≤ ρ ^ m * Real.exp (C_odd * Real.sqrt (L : ℝ)) ∧
          ρ ^ m * Real.exp (-C_odd * Real.sqrt (L : ℝ)) ≤ Real.sqrt (wMX canonicalBaseTraceHyp B (2 * m) h2m) ∧
          Real.sqrt (wMX canonicalBaseTraceHyp B (2 * m) h2m) ≤ ρ ^ m * Real.exp (C_odd * Real.sqrt (L : ℝ))) :=
  common_odd_decay_rate canonicalBaseTraceHyp

end RotationErrorAndCommonRate

/-! ## Section 4: Section 5.3 — Abstract Inclusion–Exclusion Engine (`lem:move` Steps 4–5) -/

section AbstractInclusionExclusion

/-- Cyclic successor on `Fin n` (for `n > 0`). -/
def cycNext (n : ℕ) (hn : 0 < n) (j : Fin n) : Fin n :=
  ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩

/-- Cyclic predecessor on `Fin n` (for `n > 0`). -/
def cycPrev (n : ℕ) (hn : 0 < n) (j : Fin n) : Fin n :=
  ⟨(j.val + n - 1) % n, Nat.mod_lt _ hn⟩

/-- Cyclic shift by `r : ℕ` on `Fin n` (for `n > 0`). -/
def cycShiftNat (n : ℕ) (hn : 0 < n) (r : ℕ) (j : Fin n) : Fin n :=
  ⟨(r + j.val) % n, Nat.mod_lt _ hn⟩

/-- Cyclic shift by `r : Fin n` on `Fin n` (for `n > 0`). -/
def cycShift (n : ℕ) (hn : 0 < n) (r j : Fin n) : Fin n :=
  cycShiftNat n hn r.val j

/-- Cyclic 1-neighborhood `E ∪ cycPrev(E) ∪ cycNext(E)` on `Fin n`. -/
def cycNbhd (n : ℕ) (hn : 0 < n) (E : Finset (Fin n)) : Finset (Fin n) :=
  E ∪ E.image (cycPrev n hn) ∪ E.image (cycNext n hn)

/-- Cyclic product of adjacent overlaps `∏ j : Fin n, b (u j) (u (cycNext j))`. -/
def ovProd {n : ℕ} (hn : 0 < n) (b : Bool → Bool → ℝ) (u : Fin n → Bool) : ℝ :=
  ∏ j : Fin n, b (u j) (u (cycNext n hn j))

/-- Flip the Boolean settings at positions `T ⊆ Fin n` starting from `u₀`. -/
def flipCfg {n : ℕ} (u₀ : Fin n → Bool) (T : Finset (Fin n)) : Fin n → Bool :=
  fun j => if j ∈ T then !(u₀ j) else u₀ j

/-- Overlap-normalized vector `G(u) = (∏_j b(u_j, u_{j+1}))⁻¹ • Γ(u)`. -/
def normVec {n : ℕ} {ι : Type*} (hn : 0 < n) (b : Bool → Bool → ℝ)
    (Γ : (Fin n → Bool) → (ι → ℂ)) (u : Fin n → Bool) : ι → ℂ :=
  (((ovProd hn b u)⁻¹ : ℝ) : ℂ) • Γ u

/-- Inclusion–exclusion difference `Δ_S G = ∑_{T ⊆ S} (-1)^{|S| - |T|} G(flip u₀ T)`. -/
def incExcVec {n : ℕ} {ι : Type*} (hn : 0 < n) (b : Bool → Bool → ℝ)
    (Γ : (Fin n → Bool) → (ι → ℂ)) (u₀ : Fin n → Bool) (S : Finset (Fin n)) : ι → ℂ :=
  ∑ T ∈ S.powerset, ((((-1 : ℝ) ^ (S.card - T.card)) : ℝ) : ℂ) • normVec hn b Γ (flipCfg u₀ T)

/-- Explicit flip-count bound (independent of `n`) for `abstract_lem_move_flip`. -/
def moveFlipMax (c C_L C_α b₀ K : ℝ) : ℕ :=
  Nat.floor (6 / c * (K + Real.log 2 + C_L + (Real.log 8 + C_α + 2 * Real.log (b₀⁻¹)) / 2))

/-- Explicit decay rate (independent of `n`) for `abstract_lem_move_flip`. -/
def moveFlipRate (b₀ K : ℝ) : ℝ :=
  K + Real.log 4 + Real.log (b₀⁻¹)

private lemma cycPrev_cycNext (n : ℕ) (hn : 0 < n) (j : Fin n) :
    cycPrev n hn (cycNext n hn j) = j := by
  ext
  dsimp only [cycPrev, cycNext]
  by_cases hlt : j.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt, show j.val + 1 + n - 1 = j.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  · have heq : j.val + 1 = n := by omega
    rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma cycNext_cycPrev (n : ℕ) (hn : 0 < n) (j : Fin n) :
    cycNext n hn (cycPrev n hn j) = j := by
  ext
  dsimp only [cycPrev, cycNext]
  by_cases hj : j.val = 0
  · rw [hj, zero_add, Nat.mod_eq_of_lt (show n - 1 < n by omega),
      show n - 1 + 1 = n by omega, Nat.mod_self]
  · rw [show j.val + n - 1 = (j.val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show j.val - 1 < n by omega),
      show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]

private lemma cycShiftNat_zero (n : ℕ) (hn : 0 < n) (j : Fin n) :
    cycShiftNat n hn 0 j = j := by
  ext; simp [cycShiftNat, Nat.mod_eq_of_lt j.isLt]

private lemma cycShiftNat_succ (n : ℕ) (hn : 0 < n) (r : ℕ) (j : Fin n) :
    cycShiftNat n hn (r + 1) j = cycNext n hn (cycShiftNat n hn r j) := by
  ext
  dsimp only [cycShiftNat, cycNext]
  rw [Nat.add_mod ((r + j.val) % n) 1 n, Nat.mod_mod, ← Nat.add_mod,
    show r + 1 + j.val = r + j.val + 1 by omega]

private lemma cycShift_cycNext (n : ℕ) (hn : 0 < n) (r j : Fin n) :
    cycShift n hn r (cycNext n hn j) = cycNext n hn (cycShift n hn r j) := by
  ext
  dsimp only [cycShift, cycShiftNat, cycNext]
  rw [Nat.add_mod r.val ((j.val + 1) % n) n, Nat.mod_mod, ← Nat.add_mod,
    Nat.add_mod ((r.val + j.val) % n) 1 n, Nat.mod_mod, ← Nat.add_mod,
    show r.val + (j.val + 1) = r.val + j.val + 1 by omega]

private lemma cycShift_cycPrev (n : ℕ) (hn : 0 < n) (r j : Fin n) :
    cycShift n hn r (cycPrev n hn j) = cycPrev n hn (cycShift n hn r j) := by
  have h1 := cycShift_cycNext n hn r (cycPrev n hn j)
  rw [cycNext_cycPrev] at h1
  calc cycShift n hn r (cycPrev n hn j)
      = cycPrev n hn (cycNext n hn (cycShift n hn r (cycPrev n hn j))) := (cycPrev_cycNext n hn _).symm
    _ = cycPrev n hn (cycShift n hn r j) := by rw [← h1]

private def cycShiftEquiv (n : ℕ) (hn : 0 < n) (r : Fin n) : Fin n ≃ Fin n where
  toFun := cycShift n hn r
  invFun := fun j => ⟨(j.val + n - r.val) % n, Nat.mod_lt _ hn⟩
  left_inv := fun j => by
    ext
    dsimp only [cycShift, cycShiftNat]
    by_cases hlt : r.val + j.val < n
    · rw [Nat.mod_eq_of_lt hlt, show r.val + j.val + n - r.val = j.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · have hmod : (r.val + j.val) % n = r.val + j.val - n := by
        have h1 : r.val + j.val = (r.val + j.val - n) + n := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show r.val + j.val - n + n - r.val = j.val by omega, Nat.mod_eq_of_lt j.isLt]
  right_inv := fun j => by
    ext
    dsimp only [cycShift, cycShiftNat]
    by_cases hle : r.val ≤ j.val
    · rw [show j.val + n - r.val = (j.val - r.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show j.val - r.val < n by omega),
        show r.val + (j.val - r.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
    · rw [Nat.mod_eq_of_lt (show j.val + n - r.val < n by omega),
        show r.val + (j.val + n - r.val) = j.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private lemma cycShift_zero (n : ℕ) (hn : 0 < n) (r : Fin n) :
    cycShift n hn r ⟨0, hn⟩ = r := by
  ext; simp [cycShift, cycShiftNat, Nat.mod_eq_of_lt r.isLt]

private lemma cycNbhd_card_le (n : ℕ) (hn : 0 < n) (E : Finset (Fin n)) :
    (cycNbhd n hn E).card ≤ 3 * E.card := by
  unfold cycNbhd
  calc (E ∪ E.image (cycPrev n hn) ∪ E.image (cycNext n hn)).card
      ≤ (E ∪ E.image (cycPrev n hn)).card + (E.image (cycNext n hn)).card :=
        Finset.card_union_le _ _
    _ ≤ (E.card + (E.image (cycPrev n hn)).card) + (E.image (cycNext n hn)).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (E.card + E.card) + E.card :=
        Nat.add_le_add (Nat.add_le_add_left Finset.card_image_le _) Finset.card_image_le
    _ = 3 * E.card := by omega

private lemma mem_cycNbhd_of_shift {n : ℕ} (hn : 0 < n) (r : Fin n)
    (E : Finset (Fin n)) (j : Fin n) :
    j ∈ cycNbhd n hn (Finset.univ.filter (fun i => cycShift n hn r i ∈ E)) ↔
      cycShift n hn r j ∈ cycNbhd n hn E := by
  set E' := Finset.univ.filter (fun i => cycShift n hn r i ∈ E)
  simp only [cycNbhd, Finset.mem_union, Finset.mem_image, E', Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ((hj | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · exact Or.inl (Or.inl hj)
    · exact Or.inl (Or.inr ⟨cycShift n hn r i, hi, (cycShift_cycPrev n hn r i).symm⟩)
    · exact Or.inr ⟨cycShift n hn r i, hi, (cycShift_cycNext n hn r i).symm⟩
  · rintro ((hj | ⟨x, hx, hEq⟩) | ⟨x, hx, hEq⟩)
    · exact Or.inl (Or.inl hj)
    · refine Or.inl (Or.inr ⟨(cycShiftEquiv n hn r).symm x, ?_, ?_⟩)
      · have hrx : cycShift n hn r ((cycShiftEquiv n hn r).symm x) = x :=
          (cycShiftEquiv n hn r).apply_symm_apply x
        rwa [hrx]
      · apply (cycShiftEquiv n hn r).injective
        change cycShift n hn r (cycPrev n hn ((cycShiftEquiv n hn r).symm x)) = cycShift n hn r j
        rw [cycShift_cycPrev]
        have hrx : cycShift n hn r ((cycShiftEquiv n hn r).symm x) = x :=
          (cycShiftEquiv n hn r).apply_symm_apply x
        rw [hrx, hEq]
    · refine Or.inr ⟨(cycShiftEquiv n hn r).symm x, ?_, ?_⟩
      · have hrx : cycShift n hn r ((cycShiftEquiv n hn r).symm x) = x :=
          (cycShiftEquiv n hn r).apply_symm_apply x
        rwa [hrx]
      · apply (cycShiftEquiv n hn r).injective
        change cycShift n hn r (cycNext n hn ((cycShiftEquiv n hn r).symm x)) = cycShift n hn r j
        rw [cycShift_cycNext]
        have hrx : cycShift n hn r ((cycShiftEquiv n hn r).symm x) = x :=
          (cycShiftEquiv n hn r).apply_symm_apply x
        rw [hrx, hEq]

private lemma finProd_snoc {M : Type*} [Monoid M] :
    ∀ {m : ℕ} (f : Fin (m + 1) → M),
      finProd f = finProd (fun i : Fin m => f i.castSucc) * f (Fin.last m)
  | 0, f => by
    rw [finProd_succ, finProd_zero, finProd_zero, mul_one, one_mul]
    rfl
  | m + 1, f => by
    rw [finProd_succ, finProd_snoc (fun i : Fin (m + 1) => f i.succ),
      finProd_succ (fun i : Fin (m + 1) => f i.castSucc), mul_assoc]
    rfl

private lemma finProd_add_eq_sum_finset {M : Type*} [Ring M] {n : ℕ} (A B : Fin n → M) :
    finProd (fun j : Fin n => A j + B j) =
      ∑ E : Finset (Fin n), finProd (fun j : Fin n => if j ∈ E then B j else A j) := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun f => Finset.univ.filter (fun j => f j = true)
      invFun := fun E j => decide (j ∈ E)
      left_inv := fun f => by
        funext j; simp
      right_inv := fun E => by
        ext j; simp }
  have h1 : finProd (fun j : Fin n => A j + B j) =
      finProd (fun j : Fin n => ∑ flag : Bool, if flag = true then B j else A j) := by
    refine finProd_congr fun j => ?_
    simp [add_comm]
  rw [h1, ← sum_finProd, ← e.sum_comp]
  refine Finset.sum_congr rfl fun f _ => finProd_congr fun j => ?_
  simp [e]

private lemma trace_mul_finProd_shift_one {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 0 < n) (U : Matrix α α ℂ) (F : Fin n → Matrix α α ℂ)
    (hU : ∀ j, U * F j = F j * U) :
    (U * finProd F).trace = (U * finProd (fun j => F (cycNext n hn j))).trace := by
  cases n with
  | zero => omega
  | succ m =>
    have hF' : finProd (fun j : Fin (m + 1) => F (cycNext (m + 1) hn j)) =
        finProd (fun i : Fin m => F i.succ) * F 0 := by
      rw [finProd_snoc]
      congr 1
      · refine finProd_congr fun i => ?_
        congr 1
        ext
        simp only [cycNext, Fin.val_castSucc, Fin.val_succ]
        exact Nat.mod_eq_of_lt (by omega)
      · congr 1
        ext
        simp [cycNext]
    rw [finProd_succ, hF']
    calc (U * (F 0 * finProd (fun i : Fin m => F i.succ))).trace
        = ((U * F 0) * finProd (fun i : Fin m => F i.succ)).trace := by rw [Matrix.mul_assoc]
      _ = ((F 0 * U) * finProd (fun i : Fin m => F i.succ)).trace := by rw [hU 0]
      _ = (F 0 * (U * finProd (fun i : Fin m => F i.succ))).trace := by rw [Matrix.mul_assoc]
      _ = ((U * finProd (fun i : Fin m => F i.succ)) * F 0).trace := Matrix.trace_mul_comm _ _
      _ = (U * (finProd (fun i : Fin m => F i.succ) * F 0)).trace := by rw [Matrix.mul_assoc]

private lemma trace_mul_finProd_shift {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 0 < n) (U : Matrix α α ℂ) (F : Fin n → Matrix α α ℂ)
    (hU : ∀ j, U * F j = F j * U) (r : Fin n) :
    (U * finProd F).trace = (U * finProd (fun j => F (cycShift n hn r j))).trace := by
  have hnat : ∀ k : ℕ, (U * finProd F).trace =
      (U * finProd (fun j => F (cycShiftNat n hn k j))).trace := by
    intro k
    induction k with
    | zero =>
      congr 2; exact finProd_congr fun j => by rw [cycShiftNat_zero]
    | succ k ih =>
      rw [ih, trace_mul_finProd_shift_one hn U (fun j => F (cycShiftNat n hn k j))
        (fun j => hU (cycShiftNat n hn k j))]
      congr 2
      refine finProd_congr fun j => ?_
      rw [cycShiftNat_succ]
      congr 1
      ext
      dsimp only [cycShiftNat, cycNext]
      rw [Nat.add_mod k ((j.val + 1) % n) n, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((k + j.val) % n) 1 n, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  exact hnat r.val

private lemma opNormBoundGen_finProd_const {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (F : Fin n → Matrix α α ℂ) {M : ℝ}
    (hF : ∀ j, opNormBoundGen (F j) M) :
    opNormBoundGen (finProd F) (M ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, finProd_zero]; exact opNormBoundGen_one
  | succ m ih =>
    rw [finProd_succ, pow_succ']
    exact opNormBoundGen_mul (hF 0) (ih (fun i => F i.succ) (fun i => hF i.succ))

private lemma norm_trace_le_of_opNormBoundGen {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} {M : ℝ} (hA : opNormBoundGen A M) :
    ‖A.trace‖ ≤ (Fintype.card α : ℝ) * M := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  calc ‖∑ i : α, A i i‖
      ≤ ∑ i : α, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : α, M := Finset.sum_le_sum fun i _ => norm_entry_le_opNormBoundGen hA i i
    _ = (Fintype.card α : ℝ) * M := by simp

private lemma isometry_and_b_bounds {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    {b : Bool → Bool → ℝ} {b₀ : ℝ}
    (hb_diag : ∀ x : Bool, b x x = 1) (hb_symm : b false true = b true false)
    (hb_ge : b₀ ≤ b false true)
    {D : Bool → Bool → Matrix α β ℂ}
    (hD_ov : ∀ u v u' v', (D u v)ᴴ * D u' v' = (((b u u' * b v v' : ℝ) : ℂ)) • (1 : Matrix β β ℂ)) :
    (∀ u v, opNormBoundGen (D u v) 1) ∧
    (∀ u v, opNormBoundGen (D u v)ᴴ 1) ∧
    (∀ u v, opNormBoundGen (D u v * (D u v)ᴴ) 1) ∧
    (∀ x y : Bool, b₀ ≤ b x y ∧ b x y ≤ 1) ∧
    b₀ ≤ 1 := by
  have hD_iso : ∀ u v, (D u v)ᴴ * D u v = 1 := fun u v => by
    rw [hD_ov, hb_diag u, hb_diag v, mul_one, Complex.ofReal_one, one_smul]
  have hD_norm : ∀ u v, opNormBoundGen (D u v) 1 := fun u v => by
    refine ⟨by norm_num, fun w => ?_⟩
    have hns : normSqG (D u v *ᵥ w) = normSqG w := by
      rw [← normSqG_eq_dotProduct_re, ← normSqG_eq_dotProduct_re]
      congr 1
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hD_iso u v, one_mulVec]
    rw [hns, one_pow, one_mul]
  have hDh_norm : ∀ u v, opNormBoundGen (D u v)ᴴ 1 := fun u v =>
    opNormBoundGen_conjTranspose (hD_norm u v)
  have hP_norm : ∀ u v, opNormBoundGen (D u v * (D u v)ᴴ) 1 := fun u v => by
    have h := opNormBoundGen_mul (hD_norm u v) (hDh_norm u v)
    simpa only [mul_one] using h
  have hb_ft_le : b false true ≤ 1 := by
    obtain ⟨β₀⟩ := ‹Nonempty β›
    have hprod_norm : opNormBoundGen ((D false false)ᴴ * D true false) 1 := by
      have h := opNormBoundGen_mul (hDh_norm false false) (hD_norm true false)
      simpa only [mul_one] using h
    have hent := norm_entry_le_opNormBoundGen hprod_norm β₀ β₀
    rw [hD_ov, hb_diag false, mul_one] at hent
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.norm_real, Real.norm_eq_abs] at hent
    exact le_trans (le_abs_self _) hent
  have hb₀_le1 : b₀ ≤ 1 := le_trans hb_ge hb_ft_le
  have hb_all : ∀ x y : Bool, b₀ ≤ b x y ∧ b x y ≤ 1 := fun x y => by
    cases x <;> cases y
    · rw [hb_diag false]; exact ⟨hb₀_le1, le_rfl⟩
    · exact ⟨hb_ge, hb_ft_le⟩
    · rw [← hb_symm]; exact ⟨hb_ge, hb_ft_le⟩
    · rw [hb_diag true]; exact ⟨hb₀_le1, le_rfl⟩
  exact ⟨hD_norm, hDh_norm, hP_norm, hb_all, hb₀_le1⟩

private lemma ovProd_bounds {n : ℕ} (hn : 0 < n) {b : Bool → Bool → ℝ} {b₀ : ℝ}
    (hb₀_pos : 0 < b₀) (hb_all : ∀ x y : Bool, b₀ ≤ b x y ∧ b x y ≤ 1)
    (u : Fin n → Bool) :
    b₀ ^ n ≤ ovProd hn b u ∧ ovProd hn b u ≤ 1 ∧ 0 < ovProd hn b u := by
  unfold ovProd
  have hlo : b₀ ^ n ≤ ∏ j : Fin n, b (u j) (u (cycNext n hn j)) := by
    calc b₀ ^ n = ∏ _j : Fin n, b₀ := by simp
      _ ≤ ∏ j : Fin n, b (u j) (u (cycNext n hn j)) :=
          Finset.prod_le_prod₀ (fun _ _ => hb₀_pos.le) (fun j _ => (hb_all _ _).1)
  have hhi : ∏ j : Fin n, b (u j) (u (cycNext n hn j)) ≤ 1 := by
    calc ∏ j : Fin n, b (u j) (u (cycNext n hn j))
        ≤ ∏ _j : Fin n, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun j _ => le_trans hb₀_pos.le (hb_all _ _).1)
            (fun j _ => (hb_all _ _).2)
      _ = 1 := by simp
  exact ⟨hlo, hhi, lt_of_lt_of_le (pow_pos hb₀_pos n) hlo⟩

/-- **Section 5.3 Part (a) — First Norm Bound**:
    `normSqG (Γ u) ≤ |α| * (1 + δ)^n`. -/
theorem abstract_lem_move_norm_bound {n : ℕ} {ι α β : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]
    {U : Matrix α α ℂ} {b : Bool → Bool → ℝ} {b₀ δ : ℝ}
    {D : Bool → Bool → Matrix α β ℂ} {R : Bool → Bool → Matrix α α ℂ}
    {Γ : (Fin n → Bool) → (ι → ℂ)}
    (hb_diag : ∀ x : Bool, b x x = 1) (hb_symm : b false true = b true false)
    (_hb₀_pos : 0 < b₀) (hb_ge : b₀ ≤ b false true)
    (hU_unit : Uᴴ * U = 1)
    (hD_ov : ∀ u v u' v', (D u v)ᴴ * D u' v' = (((b u u' * b v v' : ℝ) : ℂ)) • (1 : Matrix β β ℂ))
    (hR_norm : ∀ u v, opNormBoundGen (R u v) δ)
    (hgram : ∀ u v : Fin n → Bool,
      star (Γ u) ⬝ᵥ Γ v = (U * finProd (fun j : Fin n => D (u j) (v j) * (D (u j) (v j))ᴴ + R (u j) (v j))).trace)
    (u : Fin n → Bool) :
    normSqG (Γ u) ≤ (Fintype.card α : ℝ) * (1 + δ) ^ n := by
  obtain ⟨_, _, hP_norm, _, _⟩ := isometry_and_b_bounds hb_diag hb_symm hb_ge hD_ov
  have hK_norm : ∀ j : Fin n, opNormBoundGen (D (u j) (u j) * (D (u j) (u j))ᴴ + R (u j) (u j)) (1 + δ) :=
    fun j => opNormBoundGen_add (hP_norm (u j) (u j)) (hR_norm (u j) (u j))
  have hprod_norm := opNormBoundGen_finProd_const
    (fun j : Fin n => D (u j) (u j) * (D (u j) (u j))ᴴ + R (u j) (u j)) hK_norm
  have hU_prod := opNormBoundGen_mul (opNormBoundGen_unitary hU_unit) hprod_norm
  rw [one_mul] at hU_prod
  calc normSqG (Γ u)
      = (star (Γ u) ⬝ᵥ Γ u).re := (normSqG_eq_dotProduct_re (Γ u)).symm
    _ ≤ ‖star (Γ u) ⬝ᵥ Γ u‖ := Complex.re_le_norm _
    _ = ‖(U * finProd (fun j : Fin n => D (u j) (u j) * (D (u j) (u j))ᴴ + R (u j) (u j))).trace‖ := by
          rw [hgram u u]
    _ ≤ (Fintype.card α : ℝ) * (1 + δ) ^ n := norm_trace_le_of_opNormBoundGen hU_prod

private lemma finProd_proj_collapse {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {b : Bool → Bool → ℝ} {D : Bool → Bool → Matrix α β ℂ}
    (hD_ov : ∀ u v u' v', (D u v)ᴴ * D u' v' = (((b u u' * b v v' : ℝ) : ℂ)) • (1 : Matrix β β ℂ)) :
    ∀ {m : ℕ} (f : Fin (m + 1) → Bool × Bool),
      finProd (fun i : Fin (m + 1) => D (f i).1 (f i).2 * (D (f i).1 (f i).2)ᴴ) =
        (((∏ i : Fin m, b (f i.castSucc).1 (f i.succ).1 * b (f i.castSucc).2 (f i.succ).2 : ℝ) : ℂ)) •
          (D (f 0).1 (f 0).2 * (D (f (Fin.last m)).1 (f (Fin.last m)).2)ᴴ)
  | 0, f => by
    rw [finProd_succ, finProd_zero, mul_one]
    simp
  | m + 1, f => by
    rw [finProd_snoc, finProd_proj_collapse hD_ov (fun i : Fin (m + 1) => f i.castSucc)]
    rw [Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (D _ _)ᴴ,
      hD_ov, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, Fin.prod_univ_castSucc]
    congr 1

private lemma term_empty_eq_const {n : ℕ} (hn : 0 < n)
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {U : Matrix α α ℂ} {b : Bool → Bool → ℝ} {b₀ : ℝ}
    {D : Bool → Bool → Matrix α β ℂ}
    (hb_diag : ∀ x : Bool, b x x = 1) (hb_symm : b false true = b true false)
    (hb₀_pos : 0 < b₀) (hb_ge : b₀ ≤ b false true)
    (hU_P : ∀ u v, U * (D u v * (D u v)ᴴ) = (D u v * (D u v)ᴴ) * U)
    (hD_ov : ∀ u v u' v', (D u v)ᴴ * D u' v' = (((b u u' * b v v' : ℝ) : ℂ)) • (1 : Matrix β β ℂ))
    (u v : Fin n → Bool) :
    (((ovProd hn b u * ovProd hn b v)⁻¹ : ℝ) : ℂ) *
      (U * finProd (fun j : Fin n => D (u j) (v j) * (D (u j) (v j))ᴴ)).trace =
      ((D false false)ᴴ * U * D false false).trace := by
  -- Auxiliary: `W(x) = D(x)ᴴ U D(x)` is independent of `x : Bool × Bool` and satisfies `U D(x) = D(x) W₀`
  let W : Bool × Bool → Matrix β β ℂ := fun x => (D x.1 x.2)ᴴ * U * D x.1 x.2
  have hD_iso : ∀ x : Bool × Bool, (D x.1 x.2)ᴴ * D x.1 x.2 = 1 := fun x => by
    rw [hD_ov, hb_diag, hb_diag, mul_one, Complex.ofReal_one, one_smul]
  have hUD : ∀ x : Bool × Bool, U * D x.1 x.2 = D x.1 x.2 * W x := fun x => by
    calc U * D x.1 x.2 = U * (D x.1 x.2 * ((D x.1 x.2)ᴴ * D x.1 x.2)) := by rw [hD_iso x, Matrix.mul_one]
      _ = (U * (D x.1 x.2 * (D x.1 x.2)ᴴ)) * D x.1 x.2 := by simp [Matrix.mul_assoc]
      _ = ((D x.1 x.2 * (D x.1 x.2)ᴴ) * U) * D x.1 x.2 := by rw [hU_P]
      _ = D x.1 x.2 * W x := by simp [W, Matrix.mul_assoc]
  have hDhU : ∀ x : Bool × Bool, (D x.1 x.2)ᴴ * U = W x * (D x.1 x.2)ᴴ := fun x => by
    calc (D x.1 x.2)ᴴ * U = (((D x.1 x.2)ᴴ * D x.1 x.2) * (D x.1 x.2)ᴴ) * U := by rw [hD_iso x, Matrix.one_mul]
      _ = (D x.1 x.2)ᴴ * ((D x.1 x.2 * (D x.1 x.2)ᴴ) * U) := by simp [Matrix.mul_assoc]
      _ = (D x.1 x.2)ᴴ * (U * (D x.1 x.2 * (D x.1 x.2)ᴴ)) := by rw [hU_P]
      _ = W x * (D x.1 x.2)ᴴ := by simp [W, Matrix.mul_assoc]
  have hb_pos : ∀ x y : Bool, 0 < b x y := fun x y => by
    cases x <;> cases y
    · rw [hb_diag]; norm_num
    · linarith
    · rw [← hb_symm]; linarith
    · rw [hb_diag]; norm_num
  have hW_const : ∀ x : Bool × Bool, W x = W (false, false) := fun x => by
    have hsm : (((b x.1 false * b x.2 false : ℝ) : ℂ)) • W (false, false) =
        (((b x.1 false * b x.2 false : ℝ) : ℂ)) • W x := by
      calc (((b x.1 false * b x.2 false : ℝ) : ℂ)) • W (false, false)
          = (((b x.1 false * b x.2 false : ℝ) : ℂ) • (1 : Matrix β β ℂ)) * W (false, false) := by
              rw [Matrix.smul_mul, Matrix.one_mul]
        _ = ((D x.1 x.2)ᴴ * D false false) * W (false, false) := by rw [hD_ov]
        _ = (D x.1 x.2)ᴴ * (D false false * W (false, false)) := by rw [Matrix.mul_assoc]
        _ = (D x.1 x.2)ᴴ * (U * D false false) := by rw [← hUD (false, false)]
        _ = ((D x.1 x.2)ᴴ * U) * D false false := by rw [Matrix.mul_assoc]
        _ = (W x * (D x.1 x.2)ᴴ) * D false false := by rw [hDhU x]
        _ = W x * ((D x.1 x.2)ᴴ * D false false) := by rw [Matrix.mul_assoc]
        _ = W x * (((b x.1 false * b x.2 false : ℝ) : ℂ) • (1 : Matrix β β ℂ)) := by rw [hD_ov]
        _ = (((b x.1 false * b x.2 false : ℝ) : ℂ)) • W x := by rw [Matrix.mul_smul, Matrix.mul_one]
    have hc_ne : (((b x.1 false * b x.2 false : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos (hb_pos _ _) (hb_pos _ _)).ne'
    exact (smul_right_injective _ hc_ne hsm).symm
  cases n with
  | zero => omega
  | succ m =>
    let a : Fin (m + 1) → Bool × Bool := fun j => (u j, v j)
    have hcol := finProd_proj_collapse hD_ov a
    have htr : (U * finProd (fun j : Fin (m + 1) => D (u j) (v j) * (D (u j) (v j))ᴴ)).trace =
        (((∏ i : Fin m, b (a i.castSucc).1 (a i.succ).1 * b (a i.castSucc).2 (a i.succ).2) *
          (b (a (Fin.last m)).1 (a 0).1 * b (a (Fin.last m)).2 (a 0).2) : ℝ) : ℂ) *
          (W (false, false)).trace := by
      rw [show (fun j : Fin (m + 1) => D (u j) (v j) * (D (u j) (v j))ᴴ) =
          (fun j : Fin (m + 1) => D (a j).1 (a j).2 * (D (a j).1 (a j).2)ᴴ) from rfl,
        hcol, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hinner : (U * (D (a 0).1 (a 0).2 * (D (a (Fin.last m)).1 (a (Fin.last m)).2)ᴴ)).trace =
          (((b (a (Fin.last m)).1 (a 0).1 * b (a (Fin.last m)).2 (a 0).2 : ℝ) : ℂ)) *
            (W (false, false)).trace := by
        calc (U * (D (a 0).1 (a 0).2 * (D (a (Fin.last m)).1 (a (Fin.last m)).2)ᴴ)).trace
            = ((U * D (a 0).1 (a 0).2) * (D (a (Fin.last m)).1 (a (Fin.last m)).2)ᴴ).trace := by
                rw [Matrix.mul_assoc]
          _ = ((D (a 0).1 (a 0).2 * W (false, false)) * (D (a (Fin.last m)).1 (a (Fin.last m)).2)ᴴ).trace := by
                rw [hUD (a 0), hW_const (a 0)]
          _ = ((D (a (Fin.last m)).1 (a (Fin.last m)).2)ᴴ * (D (a 0).1 (a 0).2 * W (false, false))).trace :=
                Matrix.trace_mul_comm _ _
          _ = (((D (a (Fin.last m)).1 (a (Fin.last m)).2)ᴴ * D (a 0).1 (a 0).2) * W (false, false)).trace := by
                rw [Matrix.mul_assoc]
          _ = ((((b (a (Fin.last m)).1 (a 0).1 * b (a (Fin.last m)).2 (a 0).2 : ℝ) : ℂ) • 1) *
                W (false, false)).trace := by rw [hD_ov]
          _ = (((b (a (Fin.last m)).1 (a 0).1 * b (a (Fin.last m)).2 (a 0).2 : ℝ) : ℂ)) *
                (W (false, false)).trace := by
                rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
      rw [hinner, ← mul_assoc, ← Complex.ofReal_mul]
    have hov_eq : ovProd hn b u * ovProd hn b v =
        (∏ i : Fin m, b (a i.castSucc).1 (a i.succ).1 * b (a i.castSucc).2 (a i.succ).2) *
          (b (a (Fin.last m)).1 (a 0).1 * b (a (Fin.last m)).2 (a 0).2) := by
      unfold ovProd
      rw [← Finset.prod_mul_distrib, Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hnxt : cycNext (m + 1) hn i.castSucc = i.succ := by
          ext; simp only [cycNext, Fin.val_castSucc, Fin.val_succ]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hnxt]
      · have hnxt : cycNext (m + 1) hn (Fin.last m) = 0 := by
          ext; simp [cycNext]
        rw [hnxt]
    have hov_pos : 0 < ovProd hn b u * ovProd hn b v :=
      mul_pos (Finset.prod_pos fun _ _ => hb_pos _ _) (Finset.prod_pos fun _ _ => hb_pos _ _)
    rw [htr, ← hov_eq, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hov_pos.ne',
      Complex.ofReal_one, one_mul]

/-- Recursive two-state prefix collapse matrix pair for `E'` containing `0`. -/
private def collapsePair {n : ℕ} (hn : 0 < n) {α β : Type*} [Fintype α] [Fintype β]
    (D : Bool → Bool → Matrix α β ℂ) (R : Bool → Bool → Matrix α α ℂ)
    (E' : Finset (Fin n)) (a : Fin n → Bool × Bool) : ℕ → Matrix α α ℂ × Matrix α β ℂ
  | 0 => (0, 0)
  | 1 => (R (a ⟨0, hn⟩).1 (a ⟨0, hn⟩).2, 0)
  | k + 2 =>
    if hk1 : k + 1 < n then
      let j : Fin n := ⟨k + 1, hk1⟩
      let jp : Fin n := ⟨k, by omega⟩
      let prev := collapsePair hn D R E' a (k + 1)
      if j ∈ E' then
        if jp ∈ E' then (prev.1 * R (a j).1 (a j).2, 0)
        else ((prev.2 * (D (a jp).1 (a jp).2)ᴴ) * R (a j).1 (a j).2, 0)
      else
        if jp ∈ E' then (0, prev.1 * D (a j).1 (a j).2)
        else (0, prev.2)
    else (0, 0)

private lemma collapsePair_props {n : ℕ} (hn : 0 < n)
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]
    {b : Bool → Bool → ℝ} {b₀ δ : ℝ}
    {D : Bool → Bool → Matrix α β ℂ} {R : Bool → Bool → Matrix α α ℂ}
    (hb_diag : ∀ x : Bool, b x x = 1) (hb_symm : b false true = b true false)
    (_hb₀_pos : 0 < b₀) (hb_ge : b₀ ≤ b false true)
    (hD_ov : ∀ u v u' v', (D u v)ᴴ * D u' v' = (((b u u' * b v v' : ℝ) : ℂ)) • (1 : Matrix β β ℂ))
    (hR_norm : ∀ u v, opNormBoundGen (R u v) δ)
    (E' : Finset (Fin n)) (h0E : ⟨0, hn⟩ ∈ E') :
    ∀ (k : ℕ) (hk : k < n) (a : Fin n → Bool × Bool),
      let intOv : ℝ := ∏ j ∈ Finset.univ.filter (fun j : Fin n =>
          j.val < k ∧ j ∉ E' ∧ cycNext n hn j ∉ E'),
        b (a j).1 (a (cycNext n hn j)).1 * b (a j).2 (a (cycNext n hn j)).2
      let errCnt : ℕ := (Finset.univ.filter (fun j : Fin n => j.val ≤ k ∧ j ∈ E')).card
      let pref : Matrix α α ℂ := finProd (fun i : Fin (k + 1) =>
        let j : Fin n := ⟨i.val, by omega⟩
        if j ∈ E' then R (a j).1 (a j).2 else D (a j).1 (a j).2 * (D (a j).1 (a j).2)ᴴ)
      let st := collapsePair hn D R E' a (k + 1)
      ((⟨k, hk⟩ ∈ E' → pref = ((intOv : ℝ) : ℂ) • st.1 ∧ opNormBoundGen st.1 (δ ^ errCnt)) ∧
       (⟨k, hk⟩ ∉ E' → pref = ((intOv : ℝ) : ℂ) • (st.2 * (D (a ⟨k, hk⟩).1 (a ⟨k, hk⟩).2)ᴴ) ∧
          opNormBoundGen st.2 (δ ^ errCnt)) ∧
       (∀ a' : Fin n → Bool × Bool, (∀ j ∈ cycNbhd n hn E', a j = a' j) →
          collapsePair hn D R E' a (k + 1) = collapsePair hn D R E' a' (k + 1))) := by
  obtain ⟨hD_norm, hDh_norm, _, _, _⟩ := isometry_and_b_bounds hb_diag hb_symm hb_ge hD_ov
  intro k
  induction k with
  | zero =>
    intro hk a
    dsimp only
    have hflt_ov : Finset.univ.filter (fun j : Fin n => j.val < 0 ∧ j ∉ E' ∧ cycNext n hn j ∉ E') = ∅ := by
      ext j; simp
    have hflt_err : Finset.univ.filter (fun j : Fin n => j.val ≤ 0 ∧ j ∈ E') = {⟨0, hn⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hj0, _⟩; exact Fin.ext (by dsimp only; omega)
      · rintro rfl; exact ⟨le_rfl, h0E⟩
    refine ⟨fun _ => ?_, fun hnot => absurd h0E hnot, fun a' hag => ?_⟩
    · rw [hflt_ov, Finset.prod_empty, hflt_err, Finset.card_singleton, pow_one,
        Complex.ofReal_one, one_smul]
      simp only [collapsePair, finProd_succ, finProd_zero, mul_one]
      have h0eq : (⟨(0 : Fin 1).val, by omega⟩ : Fin n) = ⟨0, hn⟩ := rfl
      rw [h0eq]
      simp only [h0E, ↓reduceIte, true_and]
      exact hR_norm _ _
    · simp only [collapsePair]
      have h0nb : (⟨0, hn⟩ : Fin n) ∈ cycNbhd n hn E' := by
        simp [cycNbhd, h0E]
      rw [hag ⟨0, hn⟩ h0nb]
  | succ k ih =>
    intro hk a
    have hkp : k < n := by omega
    obtain ⟨ih_in, ih_out, ih_loc⟩ := ih hkp a
    set j : Fin n := ⟨k + 1, hk⟩
    set jp : Fin n := ⟨k, hkp⟩
    have hnxt_jp : cycNext n hn jp = j := by
      ext; simp only [cycNext, jp, j]; exact Nat.mod_eq_of_lt hk
    have hprev_j : cycPrev n hn j = jp := by
      rw [← hnxt_jp, cycPrev_cycNext]
    -- Relate `pref(k+1)` to `pref(k) * F(j)`
    have hpref_snoc :
        finProd (fun i : Fin (k + 2) =>
          let r : Fin n := ⟨i.val, by omega⟩
          if r ∈ E' then R (a r).1 (a r).2 else D (a r).1 (a r).2 * (D (a r).1 (a r).2)ᴴ) =
        finProd (fun i : Fin (k + 1) =>
          let r : Fin n := ⟨i.val, by omega⟩
          if r ∈ E' then R (a r).1 (a r).2 else D (a r).1 (a r).2 * (D (a r).1 (a r).2)ᴴ) *
        (if j ∈ E' then R (a j).1 (a j).2 else D (a j).1 (a j).2 * (D (a j).1 (a j).2)ᴴ) := by
      rw [finProd_snoc]
      rfl
    -- Relate `errCnt(k+1)` to `errCnt(k)`
    have herr_step :
        (Finset.univ.filter (fun r : Fin n => r.val ≤ k + 1 ∧ r ∈ E')).card =
        (Finset.univ.filter (fun r : Fin n => r.val ≤ k ∧ r ∈ E')).card + if j ∈ E' then 1 else 0 := by
      by_cases hjE : j ∈ E'
      · have hset : Finset.univ.filter (fun r : Fin n => r.val ≤ k + 1 ∧ r ∈ E') =
            insert j (Finset.univ.filter (fun r : Fin n => r.val ≤ k ∧ r ∈ E')) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hr, hrE⟩
            by_cases hre : r.val = k + 1
            · left; ext; exact hre
            · right; exact ⟨by omega, hrE⟩
          · rintro (rfl | ⟨hr, hrE⟩)
            · exact ⟨le_rfl, hjE⟩
            · exact ⟨by omega, hrE⟩
        have hnot : j ∉ Finset.univ.filter (fun r : Fin n => r.val ≤ k ∧ r ∈ E') := by
          simp [j]
        rw [hset, Finset.card_insert_of_notMem hnot]; simp only [hjE, ↓reduceIte]
      · have hset : Finset.univ.filter (fun r : Fin n => r.val ≤ k + 1 ∧ r ∈ E') =
            Finset.univ.filter (fun r : Fin n => r.val ≤ k ∧ r ∈ E') := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hr, hrE⟩
            refine ⟨?_, hrE⟩
            by_contra hlt
            have hre : r = j := by ext; simp only [j]; omega
            exact hjE (hre ▸ hrE)
          · rintro ⟨hr, hrE⟩; exact ⟨by omega, hrE⟩
        rw [hset]; simp only [hjE, ↓reduceIte, add_zero]
    -- Relate `intOv(k+1)` to `intOv(k)`
    have hov_eq_unchanged : (j ∈ E' ∨ jp ∈ E') →
        Finset.univ.filter (fun r : Fin n => r.val < k + 1 ∧ r ∉ E' ∧ cycNext n hn r ∉ E') =
        Finset.univ.filter (fun r : Fin n => r.val < k ∧ r ∉ E' ∧ cycNext n hn r ∉ E') := by
      intro hor
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hr, hr1, hr2⟩
        refine ⟨?_, hr1, hr2⟩
        by_contra hge
        have hreq : r = jp := by ext; simp only [jp]; omega
        subst hreq
        rw [hnxt_jp] at hr2
        rcases hor with hjE | hjpE
        · exact hr2 hjE
        · exact hr1 hjpE
      · rintro ⟨hr, hr1, hr2⟩; exact ⟨by omega, hr1, hr2⟩
    have hov_eq_ins : j ∉ E' → jp ∉ E' →
        Finset.univ.filter (fun r : Fin n => r.val < k + 1 ∧ r ∉ E' ∧ cycNext n hn r ∉ E') =
        insert jp (Finset.univ.filter (fun r : Fin n => r.val < k ∧ r ∉ E' ∧ cycNext n hn r ∉ E')) := by
      intro hjE hjpE
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hr, hr1, hr2⟩
        by_cases hre : r.val = k
        · left; ext; exact hre
        · right; exact ⟨by omega, hr1, hr2⟩
      · rintro (rfl | ⟨hr, hr1, hr2⟩)
        · rw [hnxt_jp]; exact ⟨by simp [jp], hjpE, hjE⟩
        · exact ⟨by omega, hr1, hr2⟩
    have hjp_not_in : jp ∉ Finset.univ.filter (fun r : Fin n => r.val < k ∧ r ∉ E' ∧ cycNext n hn r ∉ E') := by
      simp [jp]
    -- Prove all 3 conjuncts
    dsimp only
    refine ⟨fun hjE => ?_, fun hjE => ?_, fun a' hag => ?_⟩
    · -- Case `j ∈ E'`
      have hst : collapsePair hn D R E' a (k + 2) =
          if jp ∈ E' then ((collapsePair hn D R E' a (k + 1)).1 * R (a j).1 (a j).2, 0)
          else (((collapsePair hn D R E' a (k + 1)).2 * (D (a jp).1 (a jp).2)ᴴ) * R (a j).1 (a j).2, 0) := by
        simp only [collapsePair, hk, ↓reduceDIte]
        change (if j ∈ E' then
            if jp ∈ E' then ((collapsePair hn D R E' a (k + 1)).1 * R (a j).1 (a j).2, 0)
            else (((collapsePair hn D R E' a (k + 1)).2 * (D (a jp).1 (a jp).2)ᴴ) * R (a j).1 (a j).2, 0)
          else
            if jp ∈ E' then (0, (collapsePair hn D R E' a (k + 1)).1 * D (a j).1 (a j).2)
            else (0, (collapsePair hn D R E' a (k + 1)).2)) = _
        simp only [hjE, ↓reduceIte]
      rw [hst, hpref_snoc, hov_eq_unchanged (Or.inl hjE), herr_step]
      simp only [hjE, ↓reduceIte, pow_succ]
      by_cases hjpE : jp ∈ E'
      · simp only [hjpE, ↓reduceIte]
        obtain ⟨hfac, hnorm⟩ := ih_in hjpE
        rw [hfac, Matrix.smul_mul]
        exact ⟨rfl, opNormBoundGen_mul hnorm (hR_norm _ _)⟩
      · simp only [hjpE, ↓reduceIte]
        obtain ⟨hfac, hnorm⟩ := ih_out hjpE
        rw [hfac, Matrix.smul_mul]
        have hnorm' : opNormBoundGen ((collapsePair hn D R E' a (k + 1)).2 * (D (a jp).1 (a jp).2)ᴴ)
            (δ ^ (Finset.univ.filter (fun r : Fin n => r.val ≤ k ∧ r ∈ E')).card) := by
          have h := opNormBoundGen_mul hnorm (hDh_norm (a jp).1 (a jp).2)
          simpa only [mul_one] using h
        exact ⟨rfl, opNormBoundGen_mul hnorm' (hR_norm _ _)⟩
    · -- Case `j ∉ E'`
      have hst : collapsePair hn D R E' a (k + 2) =
          if jp ∈ E' then (0, (collapsePair hn D R E' a (k + 1)).1 * D (a j).1 (a j).2)
          else (0, (collapsePair hn D R E' a (k + 1)).2) := by
        simp only [collapsePair, hk, ↓reduceDIte]
        change (if j ∈ E' then
            if jp ∈ E' then ((collapsePair hn D R E' a (k + 1)).1 * R (a j).1 (a j).2, 0)
            else (((collapsePair hn D R E' a (k + 1)).2 * (D (a jp).1 (a jp).2)ᴴ) * R (a j).1 (a j).2, 0)
          else
            if jp ∈ E' then (0, (collapsePair hn D R E' a (k + 1)).1 * D (a j).1 (a j).2)
            else (0, (collapsePair hn D R E' a (k + 1)).2)) = _
        simp only [hjE, ↓reduceIte]
      rw [hst, hpref_snoc, herr_step]
      simp only [hjE, ↓reduceIte, add_zero]
      by_cases hjpE : jp ∈ E'
      · simp only [hjpE, ↓reduceIte]
        rw [hov_eq_unchanged (Or.inr hjpE)]
        obtain ⟨hfac, hnorm⟩ := ih_in hjpE
        rw [hfac, Matrix.smul_mul, Matrix.mul_assoc]
        refine ⟨rfl, ?_⟩
        have h := opNormBoundGen_mul hnorm (hD_norm (a j).1 (a j).2)
        simpa only [mul_one] using h
      · simp only [hjpE, ↓reduceIte]
        rw [hov_eq_ins hjE hjpE, Finset.prod_insert hjp_not_in, hnxt_jp]
        obtain ⟨hfac, hnorm⟩ := ih_out hjpE
        rw [hfac, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (D _ _)ᴴ,
          hD_ov, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul,
          ← Complex.ofReal_mul, mul_comm (b (a jp).1 (a j).1 * b (a jp).2 (a j).2)]
        exact ⟨rfl, hnorm⟩
    · -- Locality: `collapsePair a (k + 2) = collapsePair a' (k + 2)`
      have hprev_eq := ih_loc a' hag
      simp only [collapsePair, hk, ↓reduceDIte]
      change (if j ∈ E' then
          if jp ∈ E' then ((collapsePair hn D R E' a (k + 1)).1 * R (a j).1 (a j).2, 0)
          else (((collapsePair hn D R E' a (k + 1)).2 * (D (a jp).1 (a jp).2)ᴴ) * R (a j).1 (a j).2, 0)
        else
          if jp ∈ E' then (0, (collapsePair hn D R E' a (k + 1)).1 * D (a j).1 (a j).2)
          else (0, (collapsePair hn D R E' a (k + 1)).2)) =
        (if j ∈ E' then
          if jp ∈ E' then ((collapsePair hn D R E' a' (k + 1)).1 * R (a' j).1 (a' j).2, 0)
          else (((collapsePair hn D R E' a' (k + 1)).2 * (D (a' jp).1 (a' jp).2)ᴴ) * R (a' j).1 (a' j).2, 0)
        else
          if jp ∈ E' then (0, (collapsePair hn D R E' a' (k + 1)).1 * D (a' j).1 (a' j).2)
          else (0, (collapsePair hn D R E' a' (k + 1)).2))
      rw [hprev_eq]
      by_cases hjE : j ∈ E'
      · have hj_nb : j ∈ cycNbhd n hn E' := by simp [cycNbhd, hjE]
        have hjp_nb : jp ∈ cycNbhd n hn E' := by
          rw [← hprev_j]; simp only [cycNbhd, Finset.mem_union, Finset.mem_image]
          exact Or.inl (Or.inr ⟨j, hjE, rfl⟩)
        simp only [hjE, ↓reduceIte, hag j hj_nb, hag jp hjp_nb]
      · simp only [hjE, ↓reduceIte]
        by_cases hjpE : jp ∈ E'
        · have hj_nb : j ∈ cycNbhd n hn E' := by
            rw [← hnxt_jp]; simp only [cycNbhd, Finset.mem_union, Finset.mem_image]
            exact Or.inr ⟨jp, hjpE, rfl⟩
          simp only [hjpE, ↓reduceIte, hag j hj_nb]
        · simp only [hjpE, ↓reduceIte]

private lemma term_nonempty_local_and_bound {n : ℕ} (hn : 0 < n)
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]
    {U : Matrix α α ℂ} {b : Bool → Bool → ℝ} {b₀ δ : ℝ}
    {D : Bool → Bool → Matrix α β ℂ} {R : Bool → Bool → Matrix α α ℂ}
    (hb_diag : ∀ x : Bool, b x x = 1) (hb_symm : b false true = b true false)
    (hb₀_pos : 0 < b₀) (hb_ge : b₀ ≤ b false true)
    (hU_unit : Uᴴ * U = 1)
    (hU_P : ∀ u v, U * (D u v * (D u v)ᴴ) = (D u v * (D u v)ᴴ) * U)
    (hU_R : ∀ u v, U * R u v = R u v * U)
    (hD_ov : ∀ u v u' v', (D u v)ᴴ * D u' v' = (((b u u' * b v v' : ℝ) : ℂ)) • (1 : Matrix β β ℂ))
    (hR_norm : ∀ u v, opNormBoundGen (R u v) δ)
    (E : Finset (Fin n)) (hE : E.Nonempty) :
    let term : (Fin n → Bool) → (Fin n → Bool) → ℂ := fun u v =>
      (((ovProd hn b u * ovProd hn b v)⁻¹ : ℝ) : ℂ) *
        (U * finProd (fun j : Fin n =>
          if j ∈ E then R (u j) (v j) else D (u j) (v j) * (D (u j) (v j))ᴴ)).trace
    (∀ u₁ v₁ u₂ v₂ : Fin n → Bool,
      (∀ j ∈ cycNbhd n hn E, u₁ j = u₂ j ∧ v₁ j = v₂ j) →
      term u₁ v₁ = term u₂ v₂) ∧
    (∀ u v : Fin n → Bool,
      ‖term u v‖ ≤ (Fintype.card α : ℝ) * (b₀⁻¹) ^ (2 * n) * δ ^ E.card) := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨_, hDh_norm, _, hb_all, hb₀_le1⟩ := isometry_and_b_bounds hb_diag hb_symm hb_ge hD_ov
    obtain ⟨j₀, hj₀E⟩ := hE
    set σ := cycShiftEquiv (m + 1) hn j₀
    set E' : Finset (Fin (m + 1)) := Finset.univ.filter (fun j => cycShift (m + 1) hn j₀ j ∈ E)
    have h0E' : ⟨0, hn⟩ ∈ E' := by
      simp only [E', Finset.mem_filter, Finset.mem_univ, true_and, cycShift_zero]; exact hj₀E
    have hE'_card : E'.card = E.card := by
      have hbij : E' = E.image σ.symm := by
        ext j; simp only [E', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h; exact ⟨cycShift (m + 1) hn j₀ j, h, σ.symm_apply_apply j⟩
        · rintro ⟨x, hx, rfl⟩
          have hrx : cycShift (m + 1) hn j₀ (σ.symm x) = x := σ.apply_symm_apply x
          rwa [hrx]
      rw [hbij, Finset.card_image_of_injective _ σ.symm.injective]
    have hm_lt : m < m + 1 := Nat.lt_succ_self m
    set jlast : Fin (m + 1) := ⟨m, hm_lt⟩
    have hlast_prev0 : jlast = cycPrev (m + 1) hn ⟨0, hn⟩ := by
      ext; simp [jlast, cycPrev, Nat.mod_eq_of_lt hm_lt]
    have hlast_nxt : cycNext (m + 1) hn jlast = ⟨0, hn⟩ := by
      rw [hlast_prev0, cycNext_cycPrev]
    have hlast_nb : jlast ∈ cycNbhd (m + 1) hn E' := by
      rw [hlast_prev0]; simp only [cycNbhd, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨⟨0, hn⟩, h0E', rfl⟩)
    -- Express `term u v` in shifted coordinates `a j = (u (σ j), v (σ j))`
    let S_int : Finset (Fin (m + 1)) := Finset.univ.filter (fun j : Fin (m + 1) => j ∉ E' ∧ cycNext (m + 1) hn j ∉ E')
    let S_ext : Finset (Fin (m + 1)) := Finset.univ \ S_int
    have hSint_eq : Finset.univ.filter (fun j : Fin (m + 1) => j.val < m ∧ j ∉ E' ∧ cycNext (m + 1) hn j ∉ E') = S_int := by
      ext j; simp only [S_int, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1, h2⟩
        by_contra hge
        have hjlast : j = jlast := by ext; simp only [jlast]; omega
        subst hjlast; rw [hlast_nxt] at h2; exact h2 h0E'
    have herr_all : (Finset.univ.filter (fun j : Fin (m + 1) => j.val ≤ m ∧ j ∈ E')).card = E'.card := by
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    let Mfin : (Fin (m + 1) → Bool × Bool) → Matrix α α ℂ := fun a =>
      if jlast ∈ E' then (collapsePair hn D R E' a (m + 1)).1
      else (collapsePair hn D R E' a (m + 1)).2 * (D (a jlast).1 (a jlast).2)ᴴ
    have hterm_rew : ∀ u v : Fin (m + 1) → Bool,
        let a : Fin (m + 1) → Bool × Bool := fun j => (u (cycShift (m + 1) hn j₀ j), v (cycShift (m + 1) hn j₀ j))
        (((ovProd hn b u * ovProd hn b v)⁻¹ : ℝ) : ℂ) *
          (U * finProd (fun j : Fin (m + 1) =>
            if j ∈ E then R (u j) (v j) else D (u j) (v j) * (D (u j) (v j))ᴴ)).trace =
        ((((∏ j ∈ S_ext, b (a j).1 (a (cycNext (m + 1) hn j)).1 * b (a j).2 (a (cycNext (m + 1) hn j)).2)⁻¹ : ℝ) : ℂ)) *
          (U * Mfin a).trace := by
      intro u v a
      have hshift_tr := trace_mul_finProd_shift hn U
        (fun j => if j ∈ E then R (u j) (v j) else D (u j) (v j) * (D (u j) (v j))ᴴ)
        (fun j => by by_cases hj : j ∈ E <;> simp [hj, hU_R, hU_P]) j₀
      rw [hshift_tr]
      have hfin_eq : finProd (fun j : Fin (m + 1) =>
          if cycShift (m + 1) hn j₀ j ∈ E then R (u (cycShift (m + 1) hn j₀ j)) (v (cycShift (m + 1) hn j₀ j))
          else D (u (cycShift (m + 1) hn j₀ j)) (v (cycShift (m + 1) hn j₀ j)) *
               (D (u (cycShift (m + 1) hn j₀ j)) (v (cycShift (m + 1) hn j₀ j)))ᴴ) =
        finProd (fun i : Fin (m + 1) =>
          let r : Fin (m + 1) := ⟨i.val, i.isLt⟩
          if r ∈ E' then R (a r).1 (a r).2 else D (a r).1 (a r).2 * (D (a r).1 (a r).2)ᴴ) := by
        refine finProd_congr fun j => ?_
        simp only [E', Finset.mem_filter, Finset.mem_univ, true_and, a]
      rw [hfin_eq]
      obtain ⟨h_in, h_out, _⟩ := collapsePair_props hn hb_diag hb_symm hb₀_pos hb_ge hD_ov hR_norm E' h0E' m hm_lt a
      have hfac : finProd (fun i : Fin (m + 1) =>
          let r : Fin (m + 1) := ⟨i.val, i.isLt⟩
          if r ∈ E' then R (a r).1 (a r).2 else D (a r).1 (a r).2 * (D (a r).1 (a r).2)ᴴ) =
        (((∏ j ∈ S_int, b (a j).1 (a (cycNext (m + 1) hn j)).1 * b (a j).2 (a (cycNext (m + 1) hn j)).2 : ℝ) : ℂ)) •
          Mfin a := by
        rw [← hSint_eq]
        by_cases hlastE : jlast ∈ E'
        · dsimp only [Mfin]; simp only [hlastE, ↓reduceIte]; exact (h_in hlastE).1
        · dsimp only [Mfin]; simp only [hlastE, ↓reduceIte]; exact (h_out hlastE).1
      rw [hfac, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      have hov_shift : ovProd hn b u * ovProd hn b v =
          ∏ j : Fin (m + 1), b (a j).1 (a (cycNext (m + 1) hn j)).1 * b (a j).2 (a (cycNext (m + 1) hn j)).2 := by
        unfold ovProd
        rw [← Finset.prod_mul_distrib]
        symm
        refine Fintype.prod_equiv σ _ _ fun j => ?_
        simp only [a, σ, cycShiftEquiv, Equiv.coe_fn_mk, cycShift_cycNext]
      have hsplit : ∏ j : Fin (m + 1), b (a j).1 (a (cycNext (m + 1) hn j)).1 * b (a j).2 (a (cycNext (m + 1) hn j)).2 =
          (∏ j ∈ S_int, b (a j).1 (a (cycNext (m + 1) hn j)).1 * b (a j).2 (a (cycNext (m + 1) hn j)).2) *
          (∏ j ∈ S_ext, b (a j).1 (a (cycNext (m + 1) hn j)).1 * b (a j).2 (a (cycNext (m + 1) hn j)).2) := by
        rw [← Finset.prod_union (Finset.disjoint_sdiff)]
        have hun : S_int ∪ S_ext = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
        rw [hun]
      have hpos_int : 0 < ∏ j ∈ S_int, b (a j).1 (a (cycNext (m + 1) hn j)).1 * b (a j).2 (a (cycNext (m + 1) hn j)).2 :=
        Finset.prod_pos fun j _ => mul_pos (lt_of_lt_of_le hb₀_pos (hb_all _ _).1) (lt_of_lt_of_le hb₀_pos (hb_all _ _).1)
      rw [hov_shift, hsplit, mul_inv, mul_comm (∏ j ∈ S_int, _)⁻¹, mul_assoc,
        inv_mul_cancel₀ hpos_int.ne', mul_one]
    refine ⟨fun u₁ v₁ u₂ v₂ hag => ?_, fun u v => ?_⟩
    · -- Locality
      dsimp only
      rw [hterm_rew u₁ v₁, hterm_rew u₂ v₂]
      set a₁ : Fin (m + 1) → Bool × Bool := fun j => (u₁ (cycShift (m + 1) hn j₀ j), v₁ (cycShift (m + 1) hn j₀ j))
      set a₂ : Fin (m + 1) → Bool × Bool := fun j => (u₂ (cycShift (m + 1) hn j₀ j), v₂ (cycShift (m + 1) hn j₀ j))
      have hag' : ∀ j ∈ cycNbhd (m + 1) hn E', a₁ j = a₂ j := fun j hj => by
        have hjE : cycShift (m + 1) hn j₀ j ∈ cycNbhd (m + 1) hn E := (mem_cycNbhd_of_shift hn j₀ E j).mp hj
        have ⟨hu, hv⟩ := hag _ hjE
        exact Prod.ext hu hv
      have hSext_eq : ∏ j ∈ S_ext, b (a₁ j).1 (a₁ (cycNext (m + 1) hn j)).1 * b (a₁ j).2 (a₁ (cycNext (m + 1) hn j)).2 =
          ∏ j ∈ S_ext, b (a₂ j).1 (a₂ (cycNext (m + 1) hn j)).1 * b (a₂ j).2 (a₂ (cycNext (m + 1) hn j)).2 := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hj_or : j ∈ E' ∨ cycNext (m + 1) hn j ∈ E' := by
          simp only [S_ext, S_int, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hj
          tauto
        have hj_nb : j ∈ cycNbhd (m + 1) hn E' := by
          rcases hj_or with h1 | h2
          · simp [cycNbhd, h1]
          · have : j = cycPrev (m + 1) hn (cycNext (m + 1) hn j) := (cycPrev_cycNext (m + 1) hn j).symm
            rw [this]; simp only [cycNbhd, Finset.mem_union, Finset.mem_image]
            exact Or.inl (Or.inr ⟨cycNext (m + 1) hn j, h2, rfl⟩)
        have hjn_nb : cycNext (m + 1) hn j ∈ cycNbhd (m + 1) hn E' := by
          rcases hj_or with h1 | h2
          · simp only [cycNbhd, Finset.mem_union, Finset.mem_image]
            exact Or.inr ⟨j, h1, rfl⟩
          · simp [cycNbhd, h2]
        rw [hag' j hj_nb, hag' (cycNext (m + 1) hn j) hjn_nb]
      have hMfin_eq : Mfin a₁ = Mfin a₂ := by
        obtain ⟨_, _, hloc⟩ := collapsePair_props hn hb_diag hb_symm hb₀_pos hb_ge hD_ov hR_norm E' h0E' m hm_lt a₁
        have hcol_eq : collapsePair hn D R E' a₁ (m + 1) = collapsePair hn D R E' a₂ (m + 1) :=
          hloc a₂ hag'
        dsimp only [Mfin]
        rw [hcol_eq, hag' jlast hlast_nb]
      rw [hSext_eq, hMfin_eq]
    · -- Norm bound
      dsimp only
      rw [hterm_rew u v]
      set a : Fin (m + 1) → Bool × Bool := fun j => (u (cycShift (m + 1) hn j₀ j), v (cycShift (m + 1) hn j₀ j))
      obtain ⟨h_in, h_out, _⟩ := collapsePair_props hn hb_diag hb_symm hb₀_pos hb_ge hD_ov hR_norm E' h0E' m hm_lt a
      have hM_norm : opNormBoundGen (Mfin a) (δ ^ E.card) := by
        rw [← hE'_card, ← herr_all]
        dsimp only [Mfin]
        by_cases hlastE : jlast ∈ E'
        · simp only [hlastE, ↓reduceIte]; exact (h_in hlastE).2
        · simp only [hlastE, ↓reduceIte]
          have h := opNormBoundGen_mul (h_out hlastE).2 (hDh_norm (a jlast).1 (a jlast).2)
          simpa only [mul_one] using h
      have hUM_norm : opNormBoundGen (U * Mfin a) (δ ^ E.card) := by
        have h := opNormBoundGen_mul (opNormBoundGen_unitary hU_unit) hM_norm
        simpa only [one_mul] using h
      have htr_norm : ‖(U * Mfin a).trace‖ ≤ (Fintype.card α : ℝ) * δ ^ E.card :=
        norm_trace_le_of_opNormBoundGen hUM_norm
      have hprod_lb : (b₀ ^ 2) ^ S_ext.card ≤
          ∏ j ∈ S_ext, b (a j).1 (a (cycNext (m + 1) hn j)).1 * b (a j).2 (a (cycNext (m + 1) hn j)).2 := by
        calc (b₀ ^ 2) ^ S_ext.card
            = ∏ _j ∈ S_ext, (b₀ * b₀) := by rw [Finset.prod_const, sq]
          _ ≤ ∏ j ∈ S_ext, b (a j).1 (a (cycNext (m + 1) hn j)).1 * b (a j).2 (a (cycNext (m + 1) hn j)).2 :=
              Finset.prod_le_prod₀ (fun _ _ => by positivity)
                (fun j _ => mul_le_mul (hb_all _ _).1 (hb_all _ _).1 hb₀_pos.le
                  (le_trans hb₀_pos.le (hb_all _ _).1))
      have hinv_le : (∏ j ∈ S_ext, b (a j).1 (a (cycNext (m + 1) hn j)).1 * b (a j).2 (a (cycNext (m + 1) hn j)).2)⁻¹ ≤
          (b₀⁻¹) ^ (2 * (m + 1)) := by
        have hcard_le : S_ext.card ≤ m + 1 := by
          calc S_ext.card ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_le_univ _
            _ = m + 1 := Fintype.card_fin (m + 1)
        have h1le : (1 : ℝ) ≤ b₀⁻¹ := one_le_inv₀ hb₀_pos |>.mpr hb₀_le1
        calc (∏ j ∈ S_ext, b (a j).1 (a (cycNext (m + 1) hn j)).1 * b (a j).2 (a (cycNext (m + 1) hn j)).2)⁻¹
            ≤ ((b₀ ^ 2) ^ S_ext.card)⁻¹ := inv_anti₀ (by positivity) hprod_lb
          _ = (b₀⁻¹) ^ (2 * S_ext.card) := by rw [← pow_mul, inv_pow]
          _ ≤ (b₀⁻¹) ^ (2 * (m + 1)) := pow_le_pow_right₀ h1le (by omega)
      have hinv_nn : 0 ≤ (∏ j ∈ S_ext, b (a j).1 (a (cycNext (m + 1) hn j)).1 * b (a j).2 (a (cycNext (m + 1) hn j)).2)⁻¹ :=
        inv_nonneg.mpr (Finset.prod_nonneg fun j _ =>
          mul_nonneg (le_trans hb₀_pos.le (hb_all _ _).1) (le_trans hb₀_pos.le (hb_all _ _).1))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hinv_nn]
      calc (∏ j ∈ S_ext, b (a j).1 (a (cycNext (m + 1) hn j)).1 * b (a j).2 (a (cycNext (m + 1) hn j)).2)⁻¹ *
            ‖(U * Mfin a).trace‖
          ≤ (b₀⁻¹) ^ (2 * (m + 1)) * ((Fintype.card α : ℝ) * δ ^ E.card) :=
            mul_le_mul hinv_le htr_norm (norm_nonneg _) (by positivity)
        _ = (Fintype.card α : ℝ) * (b₀⁻¹) ^ (2 * (m + 1)) * δ ^ E.card := by ring

private lemma sum_powerset_neg_one_cancel {ι : Type*} [DecidableEq ι]
    (S : Finset ι) {j₀ : ι} (hj₀ : j₀ ∈ S) (g : Finset ι → ℂ)
    (hg : ∀ T ∈ S.powerset, j₀ ∉ T → g (insert j₀ T) = g T) :
    ∑ T ∈ S.powerset, ((((-1 : ℝ) ^ (S.card - T.card)) : ℝ) : ℂ) * g T = 0 := by
  set S' := S.erase j₀
  have hdisj : Disjoint S'.powerset (S'.powerset.image (insert j₀)) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    rw [Finset.mem_powerset] at hT1
    rw [Finset.mem_image] at hT2
    obtain ⟨T', _, rfl⟩ := hT2
    have hmem : j₀ ∈ S' := hT1 (Finset.mem_insert_self j₀ T')
    exact (Finset.notMem_erase j₀ S) hmem
  have hunion : S.powerset = S'.powerset ∪ S'.powerset.image (insert j₀) := by
    ext T
    simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image, S']
    constructor
    · intro hTS
      by_cases hmem : j₀ ∈ T
      · right
        refine ⟨T.erase j₀, ?_, Finset.insert_erase hmem⟩
        intro x hx
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hTS (Finset.mem_erase.mp hx).2⟩
      · left
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hmem (h ▸ hx), hTS hx⟩
    · rintro (h1 | ⟨T', hT', rfl⟩)
      · exact h1.trans (Finset.erase_subset j₀ S)
      · exact Finset.insert_subset hj₀ (hT'.trans (Finset.erase_subset j₀ S))
  have hinj : Set.InjOn (insert j₀) (S'.powerset : Set (Finset ι)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    have h1 : j₀ ∉ T₁ := fun h => Finset.notMem_erase j₀ S (Finset.mem_powerset.mp hT₁ h)
    have h2 : j₀ ∉ T₂ := fun h => Finset.notMem_erase j₀ S (Finset.mem_powerset.mp hT₂ h)
    have := congrArg (fun X => X.erase j₀) heq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hT_sub : T ⊆ S' := Finset.mem_powerset.mp hT
  have hT_not : j₀ ∉ T := fun h => Finset.notMem_erase j₀ S (hT_sub h)
  have hT_S : T ∈ S.powerset := Finset.mem_powerset.mpr (hT_sub.trans (Finset.erase_subset j₀ S))
  have hcard_ins : (insert j₀ T).card = T.card + 1 := Finset.card_insert_of_notMem hT_not
  have hcard_le : T.card + 1 ≤ S.card := by
    have h1 : (insert j₀ T).card ≤ S.card :=
      Finset.card_le_card (Finset.insert_subset hj₀ (hT_sub.trans (Finset.erase_subset j₀ S)))
    omega
  have hsub_eq : S.card - T.card = (S.card - (T.card + 1)) + 1 := by omega
  rw [hcard_ins, hsub_eq, pow_succ, mul_neg_one, Complex.ofReal_neg, hg T hT_S hT_not]
  ring

private lemma incExc_reconstruct {n : ℕ} {ι : Type*} (hn : 0 < n) (b : Bool → Bool → ℝ)
    (Γ : (Fin n → Bool) → (ι → ℂ)) (u₀ : Fin n → Bool) (R : Finset (Fin n)) :
    ∑ S ∈ R.powerset, incExcVec hn b Γ u₀ S = normVec hn b Γ (flipCfg u₀ R) := by
  let v : Finset (Fin n) → (ι → ℂ) := fun T => normVec hn b Γ (flipCfg u₀ T)
  change ∑ S ∈ R.powerset, ∑ T ∈ S.powerset, ((((-1 : ℝ) ^ (S.card - T.card)) : ℝ) : ℂ) • v T = v R
  have hswap : ∑ S ∈ R.powerset, ∑ T ∈ S.powerset, ((((-1 : ℝ) ^ (S.card - T.card)) : ℝ) : ℂ) • v T =
      ∑ T ∈ R.powerset, (∑ S ∈ R.powerset.filter (fun S => T ⊆ S),
        ((((-1 : ℝ) ^ (S.card - T.card)) : ℝ) : ℂ)) • v T := by
    have h1 : ∀ S ∈ R.powerset,
        ∑ T ∈ S.powerset, ((((-1 : ℝ) ^ (S.card - T.card)) : ℝ) : ℂ) • v T =
        ∑ T ∈ R.powerset, if T ⊆ S then ((((-1 : ℝ) ^ (S.card - T.card)) : ℝ) : ℂ) • v T else 0 := by
      intro S hS
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext T; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.trans (Finset.mem_powerset.mp hS), h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.sum_filter, Finset.sum_smul]
  rw [hswap]
  have hsingle : ∀ T ∈ R.powerset,
      (∑ S ∈ R.powerset.filter (fun S => T ⊆ S), ((((-1 : ℝ) ^ (S.card - T.card)) : ℝ) : ℂ)) • v T =
      if T = R then v R else 0 := by
    intro T hT
    have hTR : T ⊆ R := Finset.mem_powerset.mp hT
    by_cases heq : T = R
    · subst heq
      have hflt : (T.powerset).filter (fun S => T ⊆ S) = {T} := by
        ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => h ▸ ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩⟩
      rw [hflt, Finset.sum_singleton, Nat.sub_self, pow_zero, Complex.ofReal_one, one_smul]
      simp only [↓reduceIte]
    · simp only [heq, ↓reduceIte]
      -- Pick `j₀ ∈ R \ T`
      have hdiff_ne : (R \ T).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hRT; exact heq (Finset.Subset.antisymm hTR hRT)
      obtain ⟨j₀, hj₀⟩ := hdiff_ne
      set D := R \ T
      have hbij : ∑ S ∈ R.powerset.filter (fun S => T ⊆ S), ((((-1 : ℝ) ^ (S.card - T.card)) : ℝ) : ℂ) =
          ∑ A ∈ D.powerset, ((((-1 : ℝ) ^ (D.card - A.card)) : ℝ) : ℂ) * ((((-1 : ℝ) ^ D.card) : ℝ) : ℂ) := by
        have hmap : R.powerset.filter (fun S => T ⊆ S) = D.powerset.image (fun A => T ∪ A) := by
          ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, D]
          constructor
          · rintro ⟨hSR, hTS⟩
            exact ⟨S \ T, Finset.sdiff_subset_sdiff hSR (Finset.Subset.refl T), Finset.union_sdiff_of_subset hTS⟩
          · rintro ⟨A, hAD, rfl⟩
            exact ⟨Finset.union_subset hTR (hAD.trans Finset.sdiff_subset), Finset.subset_union_left⟩
        have hinj : Set.InjOn (fun A => T ∪ A) (D.powerset : Set (Finset (Fin n))) := by
          intro A₁ hA₁ A₂ hA₂ hEq
          have hd1 : Disjoint T A₁ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hA₁)
          have hd2 : Disjoint T A₂ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hA₂)
          have := congrArg (fun X => X \ T) hEq
          simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
        rw [hmap, Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hd : Disjoint T A := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hA)
        have hcard : (T ∪ A).card - T.card = A.card := by
          rw [Finset.card_union_of_disjoint hd]; omega
        have hAD_card : A.card ≤ D.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
        rw [hcard, ← Complex.ofReal_mul, ← pow_add,
          show D.card - A.card + D.card = A.card + 2 * (D.card - A.card) by omega,
          pow_add, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, mul_one]
      rw [hbij, sum_powerset_neg_one_cancel D hj₀ (fun _ => ((((-1 : ℝ) ^ D.card) : ℝ) : ℂ)) (fun _ _ _ => rfl),
        zero_smul]
  rw [Finset.sum_congr rfl hsingle]
  simp

/-- **Section 5.3 Part (b) — Inclusion–Exclusion Norm Bound (`lem:move` Steps 4–5)**:
    For ANY base setting `u₀ : Fin n → Bool` (including all-off `fun _ => false` and
    all-on `fun _ => true`) and ANY subset `S : Finset (Fin n)`:
    `normSqG (incExcVec hn b Γ u₀ S) ≤ 8^n * |α| * (b₀⁻¹)^(2n) * δ^((|S| + 2) / 3)`. -/
theorem abstract_lem_move_incExc_bound {n : ℕ} (hn : 0 < n) {ι α β : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]
    {U : Matrix α α ℂ} {b : Bool → Bool → ℝ} {b₀ δ : ℝ}
    {D : Bool → Bool → Matrix α β ℂ} {R : Bool → Bool → Matrix α α ℂ}
    {Γ : (Fin n → Bool) → (ι → ℂ)}
    (hb_diag : ∀ x : Bool, b x x = 1) (hb_symm : b false true = b true false)
    (hb₀_pos : 0 < b₀) (hb_ge : b₀ ≤ b false true)
    (hU_unit : Uᴴ * U = 1)
    (hU_P : ∀ u v, U * (D u v * (D u v)ᴴ) = (D u v * (D u v)ᴴ) * U)
    (hU_R : ∀ u v, U * R u v = R u v * U)
    (hD_ov : ∀ u v u' v', (D u v)ᴴ * D u' v' = (((b u u' * b v v' : ℝ) : ℂ)) • (1 : Matrix β β ℂ))
    (hR_norm : ∀ u v, opNormBoundGen (R u v) δ)
    (hδ_le1 : δ ≤ 1)
    (hgram : ∀ u v : Fin n → Bool,
      star (Γ u) ⬝ᵥ Γ v = (U * finProd (fun j : Fin n => D (u j) (v j) * (D (u j) (v j))ᴴ + R (u j) (v j))).trace)
    (u₀ : Fin n → Bool) (S : Finset (Fin n)) :
    normSqG (incExcVec hn b Γ u₀ S) ≤
      (8 : ℝ) ^ n * (Fintype.card α : ℝ) * (b₀⁻¹) ^ (2 * n) * δ ^ ((S.card + 2) / 3) := by
  obtain ⟨_, _, _, hb_all, _⟩ := isometry_and_b_bounds hb_diag hb_symm hb_ge hD_ov
  have hδ_nn : 0 ≤ δ := (hR_norm false false).1
  by_cases hS : S = ∅
  · subst hS
    simp only [incExcVec, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
      Nat.sub_self, pow_zero, Complex.ofReal_one, one_smul, zero_add, Nat.reduceDiv]
    unfold normVec
    rw [normSq_smul, Complex.normSq_ofReal]
    have hov := ovProd_bounds hn hb₀_pos hb_all (flipCfg u₀ ∅)
    have hinv_sq : (ovProd hn b (flipCfg u₀ ∅))⁻¹ * (ovProd hn b (flipCfg u₀ ∅))⁻¹ ≤ (b₀⁻¹) ^ (2 * n) := by
      have h1 : (ovProd hn b (flipCfg u₀ ∅))⁻¹ ≤ (b₀⁻¹) ^ n := by
        rw [inv_pow]; exact inv_anti₀ (pow_pos hb₀_pos n) hov.1
      calc (ovProd hn b (flipCfg u₀ ∅))⁻¹ * (ovProd hn b (flipCfg u₀ ∅))⁻¹
          ≤ (b₀⁻¹) ^ n * (b₀⁻¹) ^ n :=
            mul_le_mul h1 h1 (inv_nonneg.mpr hov.2.2.le) (by positivity)
        _ = (b₀⁻¹) ^ (2 * n) := by rw [← pow_add, two_mul]
    have hnorm := abstract_lem_move_norm_bound hb_diag hb_symm hb₀_pos hb_ge hU_unit hD_ov hR_norm hgram (flipCfg u₀ ∅)
    have h1d : (1 + δ) ^ n ≤ (8 : ℝ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    calc (ovProd hn b (flipCfg u₀ ∅))⁻¹ * (ovProd hn b (flipCfg u₀ ∅))⁻¹ * normSqG (Γ (flipCfg u₀ ∅))
        ≤ (b₀⁻¹) ^ (2 * n) * ((Fintype.card α : ℝ) * (1 + δ) ^ n) :=
          mul_le_mul hinv_sq hnorm (normSqG_nonneg _) (by positivity)
      _ ≤ (b₀⁻¹) ^ (2 * n) * ((Fintype.card α : ℝ) * (8 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1d (Nat.cast_nonneg _)) (by positivity)
      _ = (8 : ℝ) ^ n * (Fintype.card α : ℝ) * (b₀⁻¹) ^ (2 * n) * 1 := by ring
  · -- Nonempty `S`: expand `star (incExcVec S) ⬝ᵥ incExcVec S` over `(E, T₁, T₂)`
    let term : Finset (Fin n) → (Fin n → Bool) → (Fin n → Bool) → ℂ := fun E u v =>
      (((ovProd hn b u * ovProd hn b v)⁻¹ : ℝ) : ℂ) *
        (U * finProd (fun j : Fin n =>
          if j ∈ E then R (u j) (v j) else D (u j) (v j) * (D (u j) (v j))ᴴ)).trace
    let sgn : Finset (Fin n) → ℂ := fun T => ((((-1 : ℝ) ^ (S.card - T.card)) : ℝ) : ℂ)
    have hgram_norm : ∀ u v : Fin n → Bool,
        star (normVec hn b Γ u) ⬝ᵥ normVec hn b Γ v = ∑ E : Finset (Fin n), term E u v := fun u v => by
      unfold normVec
      rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        RCLike.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
        hgram u v, finProd_add_eq_sum_finset, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    have hexpand : star (incExcVec hn b Γ u₀ S) ⬝ᵥ incExcVec hn b Γ u₀ S =
        ∑ E : Finset (Fin n),
          ∑ T₂ ∈ S.powerset, sgn T₂ *
            ∑ T₁ ∈ S.powerset, sgn T₁ * term E (flipCfg u₀ T₁) (flipCfg u₀ T₂) := by
      unfold incExcVec
      rw [star_sum, sum_dotProduct]
      have h1 : ∑ T₁ ∈ S.powerset, star (sgn T₁ • normVec hn b Γ (flipCfg u₀ T₁)) ⬝ᵥ
            (∑ T₂ ∈ S.powerset, sgn T₂ • normVec hn b Γ (flipCfg u₀ T₂)) =
          ∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset,
            sgn T₁ * sgn T₂ * ∑ E : Finset (Fin n), term E (flipCfg u₀ T₁) (flipCfg u₀ T₂) := by
        refine Finset.sum_congr rfl fun T₁ _ => ?_
        rw [dotProduct_sum]
        refine Finset.sum_congr rfl fun T₂ _ => ?_
        rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          RCLike.star_def, show starRingEnd ℂ (sgn T₁) = sgn T₁ from Complex.conj_ofReal _,
          ← mul_assoc, hgram_norm]
      rw [h1]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ T₂ ∈ S.powerset, ∑ E : Finset (Fin n), ∑ T₁ ∈ S.powerset,
          sgn T₁ * sgn T₂ * term E (flipCfg u₀ T₁) (flipCfg u₀ T₂)
      · refine Finset.sum_congr rfl fun T₂ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun T₂ _ => ?_
        refine Finset.sum_congr rfl fun T₁ _ => by ring
    -- Bound each `E : Finset (Fin n)` term
    have hE_bound : ∀ E : Finset (Fin n),
        ‖∑ T₂ ∈ S.powerset, sgn T₂ *
          ∑ T₁ ∈ S.powerset, sgn T₁ * term E (flipCfg u₀ T₁) (flipCfg u₀ T₂)‖ ≤
        (4 : ℝ) ^ n * (Fintype.card α : ℝ) * (b₀⁻¹) ^ (2 * n) * δ ^ ((S.card + 2) / 3) := by
      intro E
      by_cases hsub : S ⊆ cycNbhd n hn E
      · -- Surviving `E`: `S.card ≤ 3 * E.card`, hence `(S.card + 2) / 3 ≤ E.card`, and `E.Nonempty`
        have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
        have hE_ne : E.Nonempty := by
          by_contra hE0
          rw [Finset.not_nonempty_iff_eq_empty] at hE0
          subst hE0
          obtain ⟨j, hj⟩ := hS_ne
          have := hsub hj
          simp [cycNbhd] at this
        have hcard_ge : (S.card + 2) / 3 ≤ E.card := by
          have h1 : S.card ≤ (cycNbhd n hn E).card := Finset.card_le_card hsub
          have h2 : (cycNbhd n hn E).card ≤ 3 * E.card := cycNbhd_card_le n hn E
          omega
        have hδ_le : δ ^ E.card ≤ δ ^ ((S.card + 2) / 3) :=
          pow_le_pow_of_le_one hδ_nn hδ_le1 hcard_ge
        have hterm_le := (term_nonempty_local_and_bound hn hb_diag hb_symm hb₀_pos hb_ge
          hU_unit hU_P hU_R hD_ov hR_norm E hE_ne).2
        have hpow_card : (S.powerset.card : ℝ) ≤ (2 : ℝ) ^ n := by
          rw [Finset.card_powerset]
          exact_mod_cast Nat.pow_le_pow_right (by norm_num)
            (le_trans (Finset.card_le_univ S) (by rw [Fintype.card_fin]))
        have hsgn_norm : ∀ T, ‖sgn T‖ = 1 := fun T => by
          simp [sgn]
        calc ‖∑ T₂ ∈ S.powerset, sgn T₂ *
                ∑ T₁ ∈ S.powerset, sgn T₁ * term E (flipCfg u₀ T₁) (flipCfg u₀ T₂)‖
            ≤ ∑ T₂ ∈ S.powerset, ‖sgn T₂ *
                ∑ T₁ ∈ S.powerset, sgn T₁ * term E (flipCfg u₀ T₁) (flipCfg u₀ T₂)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _T₂ ∈ S.powerset, (2 : ℝ) ^ n *
                ((Fintype.card α : ℝ) * (b₀⁻¹) ^ (2 * n) * δ ^ ((S.card + 2) / 3)) := by
              refine Finset.sum_le_sum fun T₂ _ => ?_
              rw [norm_mul, hsgn_norm, one_mul]
              calc ‖∑ T₁ ∈ S.powerset, sgn T₁ * term E (flipCfg u₀ T₁) (flipCfg u₀ T₂)‖
                  ≤ ∑ T₁ ∈ S.powerset, ‖sgn T₁ * term E (flipCfg u₀ T₁) (flipCfg u₀ T₂)‖ :=
                    norm_sum_le _ _
                _ ≤ ∑ _T₁ ∈ S.powerset, ((Fintype.card α : ℝ) * (b₀⁻¹) ^ (2 * n) * δ ^ ((S.card + 2) / 3)) := by
                    refine Finset.sum_le_sum fun T₁ _ => ?_
                    rw [norm_mul, hsgn_norm, one_mul]
                    exact le_trans (hterm_le _ _)
                      (mul_le_mul_of_nonneg_left hδ_le (by positivity))
                _ = (S.powerset.card : ℝ) * ((Fintype.card α : ℝ) * (b₀⁻¹) ^ (2 * n) * δ ^ ((S.card + 2) / 3)) := by
                    simp
                _ ≤ (2 : ℝ) ^ n * ((Fintype.card α : ℝ) * (b₀⁻¹) ^ (2 * n) * δ ^ ((S.card + 2) / 3)) :=
                    mul_le_mul_of_nonneg_right hpow_card (by positivity)
          _ = (S.powerset.card : ℝ) * ((2 : ℝ) ^ n *
                ((Fintype.card α : ℝ) * (b₀⁻¹) ^ (2 * n) * δ ^ ((S.card + 2) / 3))) := by simp
          _ ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ n *
                ((Fintype.card α : ℝ) * (b₀⁻¹) ^ (2 * n) * δ ^ ((S.card + 2) / 3))) :=
              mul_le_mul_of_nonneg_right hpow_card (by positivity)
          _ = (4 : ℝ) ^ n * (Fintype.card α : ℝ) * (b₀⁻¹) ^ (2 * n) * δ ^ ((S.card + 2) / 3) := by
              rw [show (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← mul_pow]; norm_num]; ring
      · -- Cancelled `E`: some `j* ∈ S \ cycNbhd n hn E` kills the inner sum over `T₁`
        obtain ⟨jstar, hjstarS, hjstarNot⟩ := Finset.not_subset.mp hsub
        have hzero : ∀ T₂ ∈ S.powerset,
            ∑ T₁ ∈ S.powerset, sgn T₁ * term E (flipCfg u₀ T₁) (flipCfg u₀ T₂) = 0 := fun T₂ _ => by
          refine sum_powerset_neg_one_cancel S hjstarS (fun T₁ => term E (flipCfg u₀ T₁) (flipCfg u₀ T₂)) ?_
          intro T₁ _ _
          by_cases hE0 : E = ∅
          · subst hE0
            have hc1 := term_empty_eq_const hn hb_diag hb_symm hb₀_pos hb_ge hU_P hD_ov
              (flipCfg u₀ (insert jstar T₁)) (flipCfg u₀ T₂)
            have hc2 := term_empty_eq_const hn hb_diag hb_symm hb₀_pos hb_ge hU_P hD_ov
              (flipCfg u₀ T₁) (flipCfg u₀ T₂)
            dsimp only [term]
            simp only [Finset.notMem_empty, ↓reduceIte]
            rw [hc1, hc2]
          · have hloc := (term_nonempty_local_and_bound hn hb_diag hb_symm hb₀_pos hb_ge
              hU_unit hU_P hU_R hD_ov hR_norm E (Finset.nonempty_iff_ne_empty.mpr hE0)).1
            refine hloc _ _ _ _ fun j hj => ⟨?_, rfl⟩
            have hne : j ≠ jstar := fun h => hjstarNot (h ▸ hj)
            simp [flipCfg, Finset.mem_insert, hne]
        have hsum0 : ∑ T₂ ∈ S.powerset, sgn T₂ *
            ∑ T₁ ∈ S.powerset, sgn T₁ * term E (flipCfg u₀ T₁) (flipCfg u₀ T₂) = 0 :=
          Finset.sum_eq_zero fun T₂ hT₂ => by rw [hzero T₂ hT₂, mul_zero]
        rw [hsum0, norm_zero]
        positivity
    -- Sum over all `2^n` subsets `E : Finset (Fin n)`
    calc normSqG (incExcVec hn b Γ u₀ S)
        = (star (incExcVec hn b Γ u₀ S) ⬝ᵥ incExcVec hn b Γ u₀ S).re :=
          (normSqG_eq_dotProduct_re _).symm
      _ ≤ ‖star (incExcVec hn b Γ u₀ S) ⬝ᵥ incExcVec hn b Γ u₀ S‖ := Complex.re_le_norm _
      _ = ‖∑ E : Finset (Fin n), ∑ T₂ ∈ S.powerset, sgn T₂ *
            ∑ T₁ ∈ S.powerset, sgn T₁ * term E (flipCfg u₀ T₁) (flipCfg u₀ T₂)‖ := by rw [hexpand]
      _ ≤ ∑ E : Finset (Fin n), ‖∑ T₂ ∈ S.powerset, sgn T₂ *
            ∑ T₁ ∈ S.powerset, sgn T₁ * term E (flipCfg u₀ T₁) (flipCfg u₀ T₂)‖ := norm_sum_le _ _
      _ ≤ ∑ _E : Finset (Fin n),
            (4 : ℝ) ^ n * (Fintype.card α : ℝ) * (b₀⁻¹) ^ (2 * n) * δ ^ ((S.card + 2) / 3) :=
          Finset.sum_le_sum fun E _ => hE_bound E
      _ = (Fintype.card (Finset (Fin n)) : ℝ) *
            ((4 : ℝ) ^ n * (Fintype.card α : ℝ) * (b₀⁻¹) ^ (2 * n) * δ ^ ((S.card + 2) / 3)) := by
          simp
      _ = (8 : ℝ) ^ n * (Fintype.card α : ℝ) * (b₀⁻¹) ^ (2 * n) * δ ^ ((S.card + 2) / 3) := by
          rw [Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
          rw [show (8 : ℝ) ^ n = (2 : ℝ) ^ n * (4 : ℝ) ^ n by rw [← mul_pow]; norm_num]; ring

/-- Variant of `abstract_lem_move_incExc_bound` carrying the optional `(Fintype.card β : ℝ)` factor. -/
theorem abstract_lem_move_incExc_bound_with_spin {n : ℕ} (hn : 0 < n) {ι α β : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]
    {U : Matrix α α ℂ} {b : Bool → Bool → ℝ} {b₀ δ : ℝ}
    {D : Bool → Bool → Matrix α β ℂ} {R : Bool → Bool → Matrix α α ℂ}
    {Γ : (Fin n → Bool) → (ι → ℂ)}
    (hb_diag : ∀ x : Bool, b x x = 1) (hb_symm : b false true = b true false)
    (hb₀_pos : 0 < b₀) (hb_ge : b₀ ≤ b false true)
    (hU_unit : Uᴴ * U = 1)
    (hU_P : ∀ u v, U * (D u v * (D u v)ᴴ) = (D u v * (D u v)ᴴ) * U)
    (hU_R : ∀ u v, U * R u v = R u v * U)
    (hD_ov : ∀ u v u' v', (D u v)ᴴ * D u' v' = (((b u u' * b v v' : ℝ) : ℂ)) • (1 : Matrix β β ℂ))
    (hR_norm : ∀ u v, opNormBoundGen (R u v) δ)
    (hδ_le1 : δ ≤ 1)
    (hgram : ∀ u v : Fin n → Bool,
      star (Γ u) ⬝ᵥ Γ v = (U * finProd (fun j : Fin n => D (u j) (v j) * (D (u j) (v j))ᴴ + R (u j) (v j))).trace)
    (u₀ : Fin n → Bool) (S : Finset (Fin n)) :
    normSqG (incExcVec hn b Γ u₀ S) ≤
      (8 : ℝ) ^ n * (Fintype.card α : ℝ) * (b₀⁻¹) ^ (2 * n) * (Fintype.card β : ℝ) * δ ^ ((S.card + 2) / 3) := by
  have h1 := abstract_lem_move_incExc_bound hn hb_diag hb_symm hb₀_pos hb_ge
    hU_unit hU_P hU_R hD_ov hR_norm hδ_le1 hgram u₀ S
  have hβ : (1 : ℝ) ≤ (Fintype.card β : ℝ) := by exact_mod_cast Fintype.card_pos (α := β)
  have hδ_nn : 0 ≤ δ := (hR_norm false false).1
  calc normSqG (incExcVec hn b Γ u₀ S)
      ≤ (8 : ℝ) ^ n * (Fintype.card α : ℝ) * (b₀⁻¹) ^ (2 * n) * 1 * δ ^ ((S.card + 2) / 3) := by
          linarith only [h1]
    _ ≤ (8 : ℝ) ^ n * (Fintype.card α : ℝ) * (b₀⁻¹) ^ (2 * n) * (Fintype.card β : ℝ) * δ ^ ((S.card + 2) / 3) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hβ (by positivity))
            (pow_nonneg hδ_nn _)

/-- **Section 5.3 Part (c) — Quantitative Bounded-Flip Corollary (`lem:move`)**:
    Given `δ ≤ exp(-c * n)`, `M_L ≤ exp(C_L * n)`, `|α| ≤ exp(C_α * n)`, and some setting
    `u_star` with `‖L (Γ u_star)‖ ≥ exp(-K * n)`, starting from ANY base setting `u₀`
    (in particular all-off `fun _ => false` or all-on `fun _ => true`), there exists
    `T : Finset (Fin n)` with `T.card ≤ moveFlipMax c C_L C_α b₀ K` (independent of `n`)
    such that `‖L (Γ (flipCfg u₀ T))‖ ≥ exp(-moveFlipRate b₀ K * n)`. -/
theorem abstract_lem_move_flip {n : ℕ} (hn : 0 < n) {ι α β : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]
    {U : Matrix α α ℂ} {b : Bool → Bool → ℝ} {b₀ δ M_L c C_L C_α K : ℝ}
    {D : Bool → Bool → Matrix α β ℂ} {R : Bool → Bool → Matrix α α ℂ}
    {Γ : (Fin n → Bool) → (ι → ℂ)}
    (L : (ι → ℂ) →ₗ[ℂ] ℂ)
    (hb_diag : ∀ x : Bool, b x x = 1) (hb_symm : b false true = b true false)
    (hb₀_pos : 0 < b₀) (hb_ge : b₀ ≤ b false true)
    (hU_unit : Uᴴ * U = 1)
    (hU_P : ∀ u v, U * (D u v * (D u v)ᴴ) = (D u v * (D u v)ᴴ) * U)
    (hU_R : ∀ u v, U * R u v = R u v * U)
    (hD_ov : ∀ u v u' v', (D u v)ᴴ * D u' v' = (((b u u' * b v v' : ℝ) : ℂ)) • (1 : Matrix β β ℂ))
    (hR_norm : ∀ u v, opNormBoundGen (R u v) δ)
    (hgram : ∀ u v : Fin n → Bool,
      star (Γ u) ⬝ᵥ Γ v = (U * finProd (fun j : Fin n => D (u j) (v j) * (D (u j) (v j))ᴴ + R (u j) (v j))).trace)
    (hL_bound : ∀ v : ι → ℂ, ‖L v‖ ≤ M_L * Real.sqrt (normSqG v))
    (hc_pos : 0 < c)
    (hδ_exp : δ ≤ Real.exp (-c * (n : ℝ)))
    (hML_exp : M_L ≤ Real.exp (C_L * (n : ℝ)))
    (hα_exp : (Fintype.card α : ℝ) ≤ Real.exp (C_α * (n : ℝ)))
    (u₀ u_star : Fin n → Bool)
    (hu_star : Real.exp (-K * (n : ℝ)) ≤ ‖L (Γ u_star)‖) :
    ∃ T : Finset (Fin n),
      T.card ≤ moveFlipMax c C_L C_α b₀ K ∧
      Real.exp (-moveFlipRate b₀ K * (n : ℝ)) ≤ ‖L (Γ (flipCfg u₀ T))‖ := by
  obtain ⟨_, _, _, hb_all, _⟩ := isometry_and_b_bounds hb_diag hb_symm hb_ge hD_ov
  have hδ_nn : 0 ≤ δ := (hR_norm false false).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ_le1 : δ ≤ 1 := le_trans hδ_exp (Real.exp_le_one_iff.mpr (by nlinarith only [hc_pos, hn_pos]))
  -- Express `u_star = flipCfg u₀ R_star`
  set R_star : Finset (Fin n) := Finset.univ.filter (fun j => u_star j ≠ u₀ j)
  have hflip_star : flipCfg u₀ R_star = u_star := by
    funext j
    simp only [flipCfg, R_star, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h1 : u_star j <;> cases h2 : u₀ j <;> simp
  -- Lower bound `‖L (normVec u_star)‖ ≥ exp(-K n)`
  have hL_norm_star : Real.exp (-K * (n : ℝ)) ≤ ‖L (normVec hn b Γ (flipCfg u₀ R_star))‖ := by
    rw [hflip_star]
    unfold normVec
    rw [map_smul, smul_eq_mul, norm_mul, Complex.norm_real]
    have hov := ovProd_bounds hn hb₀_pos hb_all u_star
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hov.2.2.le)]
    have h1le : (1 : ℝ) ≤ (ovProd hn b u_star)⁻¹ := (one_le_inv₀ hov.2.2).mpr hov.2.1
    calc Real.exp (-K * (n : ℝ)) = 1 * Real.exp (-K * (n : ℝ)) := (one_mul _).symm
      _ ≤ (ovProd hn b u_star)⁻¹ * ‖L (Γ u_star)‖ :=
          mul_le_mul h1le hu_star (Real.exp_pos _).le (by positivity)
  -- Reconstruct via inclusion–exclusion and pigeonhole over `S ⊆ R_star`
  have hsum_ge : Real.exp (-K * (n : ℝ)) ≤ ∑ S ∈ R_star.powerset, ‖L (incExcVec hn b Γ u₀ S)‖ := by
    calc Real.exp (-K * (n : ℝ))
        ≤ ‖L (normVec hn b Γ (flipCfg u₀ R_star))‖ := hL_norm_star
      _ = ‖L (∑ S ∈ R_star.powerset, incExcVec hn b Γ u₀ S)‖ := by rw [incExc_reconstruct]
      _ = ‖∑ S ∈ R_star.powerset, L (incExcVec hn b Γ u₀ S)‖ := by rw [map_sum]
      _ ≤ ∑ S ∈ R_star.powerset, ‖L (incExcVec hn b Γ u₀ S)‖ := norm_sum_le _ _
  have hRpow_card : (R_star.powerset.card : ℝ) ≤ (2 : ℝ) ^ n := by
    rw [Finset.card_powerset]
    exact_mod_cast Nat.pow_le_pow_right (by norm_num)
      (le_trans (Finset.card_le_univ R_star) (by rw [Fintype.card_fin]))
  have hexists_S : ∃ S ∈ R_star.powerset,
      Real.exp (-K * (n : ℝ)) / (2 : ℝ) ^ n ≤ ‖L (incExcVec hn b Γ u₀ S)‖ := by
    by_contra hnone
    push Not at hnone
    have hne : R_star.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
    have hlt : ∑ S ∈ R_star.powerset, ‖L (incExcVec hn b Γ u₀ S)‖ <
        ∑ _S ∈ R_star.powerset, (Real.exp (-K * (n : ℝ)) / (2 : ℝ) ^ n) :=
      Finset.sum_lt_sum_of_nonempty hne hnone
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hle : (R_star.powerset.card : ℝ) * (Real.exp (-K * (n : ℝ)) / (2 : ℝ) ^ n) ≤
        Real.exp (-K * (n : ℝ)) := by
      calc (R_star.powerset.card : ℝ) * (Real.exp (-K * (n : ℝ)) / (2 : ℝ) ^ n)
          ≤ (2 : ℝ) ^ n * (Real.exp (-K * (n : ℝ)) / (2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_right hRpow_card (by positivity)
        _ = Real.exp (-K * (n : ℝ)) := mul_div_cancel₀ _ (by positivity)
    linarith only [hsum_ge, hlt, hle]
  obtain ⟨S, _, hS_lb⟩ := hexists_S
  -- Upper bound `‖L (incExcVec S)‖` to force `S.card ≤ moveFlipMax`
  have hS_ub : ‖L (incExcVec hn b Γ u₀ S)‖ ≤
      Real.exp ((C_L + (Real.log 8 + C_α + 2 * Real.log (b₀⁻¹)) / 2 -
        c / 2 * (((S.card + 2) / 3 : ℕ) : ℝ)) * (n : ℝ)) := by
    have hns := abstract_lem_move_incExc_bound hn hb_diag hb_symm hb₀_pos hb_ge
      hU_unit hU_P hU_R hD_ov hR_norm hδ_le1 hgram u₀ S
    have h8_eq : (8 : ℝ) ^ n = Real.exp (Real.log 8 * (n : ℝ)) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hb0_eq : (b₀⁻¹) ^ (2 * n) = Real.exp (2 * Real.log (b₀⁻¹) * (n : ℝ)) := by
      rw [show 2 * Real.log (b₀⁻¹) * (n : ℝ) = ((2 * n : ℕ) : ℝ) * Real.log (b₀⁻¹) by
          push_cast; ring,
        Real.exp_nat_mul, Real.exp_log (inv_pos.mpr hb₀_pos)]
    have hδ_pow : δ ^ ((S.card + 2) / 3) ≤
        Real.exp (-(c * (((S.card + 2) / 3 : ℕ) : ℝ)) * (n : ℝ)) := by
      calc δ ^ ((S.card + 2) / 3)
          ≤ (Real.exp (-c * (n : ℝ))) ^ ((S.card + 2) / 3) :=
            pow_le_pow_left₀ hδ_nn hδ_exp _
        _ = Real.exp ((((S.card + 2) / 3 : ℕ) : ℝ) * (-c * (n : ℝ))) :=
            (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(c * (((S.card + 2) / 3 : ℕ) : ℝ)) * (n : ℝ)) := by congr 1; ring
    have hns_exp : normSqG (incExcVec hn b Γ u₀ S) ≤
        Real.exp (((Real.log 8 + C_α + 2 * Real.log (b₀⁻¹)) -
          c * (((S.card + 2) / 3 : ℕ) : ℝ)) * (n : ℝ)) := by
      calc normSqG (incExcVec hn b Γ u₀ S)
          ≤ (8 : ℝ) ^ n * (Fintype.card α : ℝ) * (b₀⁻¹) ^ (2 * n) * δ ^ ((S.card + 2) / 3) := hns
        _ ≤ Real.exp (Real.log 8 * (n : ℝ)) * Real.exp (C_α * (n : ℝ)) *
              Real.exp (2 * Real.log (b₀⁻¹) * (n : ℝ)) *
              Real.exp (-(c * (((S.card + 2) / 3 : ℕ) : ℝ)) * (n : ℝ)) := by
            rw [← h8_eq, ← hb0_eq]
            refine mul_le_mul
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hα_exp (by positivity))
                (by positivity))
              hδ_pow (pow_nonneg hδ_nn _) (by positivity)
        _ = Real.exp (((Real.log 8 + C_α + 2 * Real.log (b₀⁻¹)) -
              c * (((S.card + 2) / 3 : ℕ) : ℝ)) * (n : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hsqrt_le : Real.sqrt (normSqG (incExcVec hn b Γ u₀ S)) ≤
        Real.exp (((Real.log 8 + C_α + 2 * Real.log (b₀⁻¹)) / 2 -
          c / 2 * (((S.card + 2) / 3 : ℕ) : ℝ)) * (n : ℝ)) := by
      calc Real.sqrt (normSqG (incExcVec hn b Γ u₀ S))
          ≤ Real.sqrt (Real.exp (((Real.log 8 + C_α + 2 * Real.log (b₀⁻¹)) -
              c * (((S.card + 2) / 3 : ℕ) : ℝ)) * (n : ℝ))) := Real.sqrt_le_sqrt hns_exp
        _ = Real.exp (((Real.log 8 + C_α + 2 * Real.log (b₀⁻¹)) / 2 -
              c / 2 * (((S.card + 2) / 3 : ℕ) : ℝ)) * (n : ℝ)) := by
            rw [← Real.exp_half]; congr 1; ring
    calc ‖L (incExcVec hn b Γ u₀ S)‖
        ≤ M_L * Real.sqrt (normSqG (incExcVec hn b Γ u₀ S)) := hL_bound _
      _ ≤ Real.exp (C_L * (n : ℝ)) * Real.exp (((Real.log 8 + C_α + 2 * Real.log (b₀⁻¹)) / 2 -
            c / 2 * (((S.card + 2) / 3 : ℕ) : ℝ)) * (n : ℝ)) :=
          mul_le_mul hML_exp hsqrt_le (Real.sqrt_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((C_L + (Real.log 8 + C_α + 2 * Real.log (b₀⁻¹)) / 2 -
            c / 2 * (((S.card + 2) / 3 : ℕ) : ℝ)) * (n : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
  have hS_card_le : S.card ≤ moveFlipMax c C_L C_α b₀ K := by
    have h2_eq : (2 : ℝ) ^ n = Real.exp (Real.log 2 * (n : ℝ)) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hexp_cmp : Real.exp (-(K + Real.log 2) * (n : ℝ)) ≤
        Real.exp ((C_L + (Real.log 8 + C_α + 2 * Real.log (b₀⁻¹)) / 2 -
          c / 2 * (((S.card + 2) / 3 : ℕ) : ℝ)) * (n : ℝ)) := by
      calc Real.exp (-(K + Real.log 2) * (n : ℝ))
          = Real.exp (-K * (n : ℝ)) / (2 : ℝ) ^ n := by
              rw [h2_eq, ← Real.exp_sub]; congr 1; ring
        _ ≤ ‖L (incExcVec hn b Γ u₀ S)‖ := hS_lb
        _ ≤ _ := hS_ub
    have harg_le := Real.exp_le_exp.mp hexp_cmp
    have hdiv_n : -(K + Real.log 2) ≤
        C_L + (Real.log 8 + C_α + 2 * Real.log (b₀⁻¹)) / 2 -
          c / 2 * (((S.card + 2) / 3 : ℕ) : ℝ) :=
      le_of_mul_le_mul_right harg_le hn_pos
    have hS3 : (S.card : ℝ) ≤ 3 * (((S.card + 2) / 3 : ℕ) : ℝ) := by
      exact_mod_cast (show S.card ≤ 3 * ((S.card + 2) / 3) by omega)
    have hSc : c / 6 * (S.card : ℝ) ≤
        K + Real.log 2 + C_L + (Real.log 8 + C_α + 2 * Real.log (b₀⁻¹)) / 2 := by
      nlinarith only [hdiv_n, hS3, hc_pos]
    have hS_real : (S.card : ℝ) ≤
        6 / c * (K + Real.log 2 + C_L + (Real.log 8 + C_α + 2 * Real.log (b₀⁻¹)) / 2) := by
      have hm := mul_le_mul_of_nonneg_left hSc (show (0 : ℝ) ≤ 6 / c by positivity)
      have hsimp : 6 / c * (c / 6 * (S.card : ℝ)) = (S.card : ℝ) := by field_simp [hc_pos.ne']
      linarith only [hm, hsimp]
    exact Nat.le_floor hS_real
  -- Now expand `incExcVec S` and pick a surviving `T ⊆ S`
  have hsum_T : Real.exp (-K * (n : ℝ)) / (2 : ℝ) ^ n ≤
      ∑ T ∈ S.powerset, ‖L (normVec hn b Γ (flipCfg u₀ T))‖ := by
    calc Real.exp (-K * (n : ℝ)) / (2 : ℝ) ^ n
        ≤ ‖L (incExcVec hn b Γ u₀ S)‖ := hS_lb
      _ = ‖∑ T ∈ S.powerset, ((((-1 : ℝ) ^ (S.card - T.card)) : ℝ) : ℂ) *
            L (normVec hn b Γ (flipCfg u₀ T))‖ := by
          unfold incExcVec; rw [map_sum]
          congr 1; refine Finset.sum_congr rfl fun T _ => by rw [map_smul, smul_eq_mul]
      _ ≤ ∑ T ∈ S.powerset, ‖((((-1 : ℝ) ^ (S.card - T.card)) : ℝ) : ℂ) *
            L (normVec hn b Γ (flipCfg u₀ T))‖ := norm_sum_le _ _
      _ = ∑ T ∈ S.powerset, ‖L (normVec hn b Γ (flipCfg u₀ T))‖ := by
          refine Finset.sum_congr rfl fun T _ => by rw [norm_mul, Complex.norm_real]; simp
  have hSpow_card : (S.powerset.card : ℝ) ≤ (2 : ℝ) ^ n := by
    rw [Finset.card_powerset]
    exact_mod_cast Nat.pow_le_pow_right (by norm_num)
      (le_trans (Finset.card_le_univ S) (by rw [Fintype.card_fin]))
  have hexists_T : ∃ T ∈ S.powerset,
      Real.exp (-K * (n : ℝ)) / (4 : ℝ) ^ n ≤ ‖L (normVec hn b Γ (flipCfg u₀ T))‖ := by
    by_contra hnone
    push Not at hnone
    have hne : S.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
    have hlt : ∑ T ∈ S.powerset, ‖L (normVec hn b Γ (flipCfg u₀ T))‖ <
        ∑ _T ∈ S.powerset, (Real.exp (-K * (n : ℝ)) / (4 : ℝ) ^ n) :=
      Finset.sum_lt_sum_of_nonempty hne hnone
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hle : (S.powerset.card : ℝ) * (Real.exp (-K * (n : ℝ)) / (4 : ℝ) ^ n) ≤
        Real.exp (-K * (n : ℝ)) / (2 : ℝ) ^ n := by
      calc (S.powerset.card : ℝ) * (Real.exp (-K * (n : ℝ)) / (4 : ℝ) ^ n)
          ≤ (2 : ℝ) ^ n * (Real.exp (-K * (n : ℝ)) / (4 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_right hSpow_card (by positivity)
        _ = Real.exp (-K * (n : ℝ)) / (2 : ℝ) ^ n := by
            rw [show (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← mul_pow]; norm_num]
            field_simp
    linarith only [hsum_T, hlt, hle]
  obtain ⟨T, hTS, hT_lb⟩ := hexists_T
  refine ⟨T, le_trans (Finset.card_le_card (Finset.mem_powerset.mp hTS)) hS_card_le, ?_⟩
  -- Restore overlap factor `ovProd (flipCfg u₀ T) ≥ b₀^n`
  have hovT := ovProd_bounds hn hb₀_pos hb_all (flipCfg u₀ T)
  have hL_rel : ‖L (Γ (flipCfg u₀ T))‖ =
      ovProd hn b (flipCfg u₀ T) * ‖L (normVec hn b Γ (flipCfg u₀ T))‖ := by
    unfold normVec
    rw [map_smul, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hovT.2.2.le), ← mul_assoc,
      mul_inv_cancel₀ hovT.2.2.ne', one_mul]
  rw [hL_rel]
  have h4_eq : (4 : ℝ) ^ n = Real.exp (Real.log 4 * (n : ℝ)) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hb0_eq : b₀ ^ n = Real.exp (-Real.log (b₀⁻¹) * (n : ℝ)) := by
    rw [show -Real.log (b₀⁻¹) * (n : ℝ) = (n : ℝ) * (-Real.log (b₀⁻¹)) by ring,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log (inv_pos.mpr hb₀_pos), inv_inv]
  calc Real.exp (-moveFlipRate b₀ K * (n : ℝ))
      = b₀ ^ n * (Real.exp (-K * (n : ℝ)) / (4 : ℝ) ^ n) := by
          unfold moveFlipRate
          rw [hb0_eq, h4_eq, ← Real.exp_sub, ← Real.exp_add]; congr 1; ring
    _ ≤ ovProd hn b (flipCfg u₀ T) * ‖L (normVec hn b Γ (flipCfg u₀ T))‖ :=
        mul_le_mul hovT.1 hT_lb (by positivity) hovT.2.2.le

end AbstractInclusionExclusion

end

end QMC.DiamondWires.TransferParity
