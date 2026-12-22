import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import QMC.Preconditions.BDLUnitary
import QMC.Preconditions.TensorEmbed
import QMC.Preconditions.CMPGlobal
import QMC.Preconditions.MediatorReduce
import QMC.Preconditions.KitaevClock
import QMC.Reduction.MainTheorem
import QMC.Reduction.ConcreteQMA

/-!
# Universal Real-Gate `{H, CZ, CCZ}` Local Quantum Circuits & Unary-Clock `≤ 6`-Local `{I, X, Z}` Reduction

Formalizes the honest, non-circular universal local-gate QMA starting point (`RealLocalCircuitFKProblem`)
and reduces it unconditionally in polynomial size to a `≤ 6`-local real `{I, X, Z}` Pauli Hamiltonian,
to a 2-local 1-term-per-edge `CMPGlobal.RealXZHam`, and to a signed-weight sparse Heisenberg Hamiltonian:

1. **Universal Real Symmetric Gate Set `{H, CZ, CCZ}` (`RealGate n`)**:
   - Every gate is a Hermitian involution (`Uᴴ = U`, `U² = I`, hence unitary `Uᴴ U = U Uᴴ = I`)
     expressible as an exact `≤ 3`-local `PauliXZHam n` (at most 8 Pauli terms, ZERO `Y` terms!).
2. **Concrete Local-Gate Quantum Verifier (`RealLocalCircuitVerifier`) & `RealLocalCircuitFKProblem`**:
   - `n` data qubits, `T ≥ 1` local gates from `{H, CZ, CCZ}`, ancilla list `anc` initialized to `|0⟩`,
     output qubit `out` (rejected if `|1⟩`), promise thresholds `α < β`.
   - Proves unconditionally via `KitaevClock.feynman_kitaev_completeness` and `feynman_kitaev_soundness`
     that EVERY promise problem with an amplified `RealLocalCircuitVerifier` reduces in polynomial size
     to `RealLocalCircuitFKProblem` with exact gap `1 / (36 (T + 1)³)`!
3. **Unary-Clock `≤ 6`-Local `{I, X, Z}` Reduction (`realLocalCircuit_to_pauli6`)**:
   - Uses `T` unary clock qubits `n, ..., n + T - 1` with valid states `|c_t⟩ = |1^t 0^{T-t}⟩`
     (`2^t - 1`), 2-local clock penalty `H_clock = ∑_{k=0}^{T-2} |0⟩⟨0|_{n+k} |1⟩⟨1|_{n+k+1}`,
     and exact isometric embedding `clockEnc n T : ℂ^{(T+1) 2^n} → ℂ^{2^{n+T}}`.
   - Applies `BDL.bdl_first_order_groundEnergy` (1st order!) to prove unconditionally for ANY `ε > 0`:
     `|E_0(Δ • H_clock + H_FK_pauli) - E_0(fkLocalMat)| ≤ ε` with `≤ 6`-local `PauliXZHam (n + T)`!
4. **Immediate End-to-End Composition**:
   - Composes with `MediatorReduce.pauliXZHam6_to_realXZHam` and `CMPGlobal.cmp_global_heisenberg_simulation`
     to simulate EVERY `RealLocalCircuitInstance` by a `2`-local `RealXZHam` and by a signed-weight
     Heisenberg Hamiltonian on `O(n + T)` qubits!
-/

namespace QMC.Preconditions.RealCircuit

open Matrix BigOperators Finset QMC.Spin QMC.Preconditions.BDL QMC.Preconditions.Tensor
  QMC.Preconditions.CMP QMC.Preconditions.CMPGlobal QMC.Preconditions.Mediator QMC.Preconditions.KSV
  QMC.Reduction

noncomputable section

/-! ### 1. Universal Real Symmetric Gate Set `{H, CZ, CCZ}` -/

/-- Local gates from the universal real symmetric gate set `{H, CZ, CCZ}` on `n` qubits. -/
inductive RealGate (n : ℕ) where
  | H (q : Fin n)
  | CZ (q₀ q₁ : Fin n) (h01 : q₀ ≠ q₁)
  | CCZ (q₀ q₁ q₂ : Fin n) (h01 : q₀ ≠ q₁) (h02 : q₀ ≠ q₂) (h12 : q₁ ≠ q₂)

/-- Exact `≤ 3`-local `{I, X, Z}` Pauli-string decomposition of a `RealGate n` (at most 8 terms!). -/
def RealGate.pauliTerms {n : ℕ} : RealGate n → PauliXZHam n
  | .H q =>
      [ ⟨(Real.sqrt 2)⁻¹, [(q, PauliXZ.X)], by simp⟩,
        ⟨(Real.sqrt 2)⁻¹, [(q, PauliXZ.Z)], by simp⟩ ]
  | .CZ q₀ q₁ h01 =>
      [ ⟨1 / 2, [], by simp⟩,
        ⟨1 / 2, [(q₀, PauliXZ.Z)], by simp⟩,
        ⟨1 / 2, [(q₁, PauliXZ.Z)], by simp⟩,
        ⟨-(1 / 2), [(q₀, PauliXZ.Z), (q₁, PauliXZ.Z)], by simp [h01]⟩ ]
  | .CCZ q₀ q₁ q₂ h01 h02 h12 =>
      [ ⟨3 / 4, [], by simp⟩,
        ⟨1 / 4, [(q₀, PauliXZ.Z)], by simp⟩,
        ⟨1 / 4, [(q₁, PauliXZ.Z)], by simp⟩,
        ⟨1 / 4, [(q₂, PauliXZ.Z)], by simp⟩,
        ⟨-(1 / 4), [(q₀, PauliXZ.Z), (q₁, PauliXZ.Z)], by simp [h01]⟩,
        ⟨-(1 / 4), [(q₀, PauliXZ.Z), (q₂, PauliXZ.Z)], by simp [h02]⟩,
        ⟨-(1 / 4), [(q₁, PauliXZ.Z), (q₂, PauliXZ.Z)], by simp [h12]⟩,
        ⟨1 / 4, [(q₀, PauliXZ.Z), (q₁, PauliXZ.Z), (q₂, PauliXZ.Z)], by simp [h01, h02, h12]⟩ ]

/-- `2^n × 2^n` matrix of a `RealGate n`. -/
def RealGate.mat {n : ℕ} (g : RealGate n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  pauliXZHamMat g.pauliTerms

lemma RealGate.pauliTerms_length_le {n : ℕ} (g : RealGate n) : g.pauliTerms.length ≤ 8 := by
  cases g <;> simp [RealGate.pauliTerms]

lemma RealGate.pauliTerms_ops_le {n : ℕ} (g : RealGate n) :
    ∀ t ∈ g.pauliTerms, t.ops.length ≤ 3 := by
  cases g <;> intro t ht <;> simp only [RealGate.pauliTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  · rcases ht with rfl | rfl <;> simp
  · rcases ht with rfl | rfl | rfl | rfl <;> simp
  · rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma RealGate.mat_isHermitian {n : ℕ} (g : RealGate n) : g.mat.IsHermitian :=
  pauliXZHamMat_isHermitian g.pauliTerms

private lemma σX_mul_σZ_add {n : ℕ} (q : Fin n) :
    σX n q * σZ n q + σZ n q * σX n q = 0 := by
  have h1 : embedOp (singleEmb n q) CMP.matX2 * embedOp (singleEmb n q) CMP.matZ2 +
      embedOp (singleEmb n q) CMP.matZ2 * embedOp (singleEmb n q) CMP.matX2 = 0 := by
    rw [← embedOp_mul, ← embedOp_mul, ← embedOp_add]
    have h0 : CMP.matX2 * CMP.matZ2 + CMP.matZ2 * CMP.matX2 = 0 := by
      ext r c; rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases r <;> fin_cases c <;> simp [CMP.matX2, CMP.matZ2]
    rw [h0, embedOp_zero]
  simpa only [embedOp_singleEmb_matX2_eq_σX, embedOp_singleEmb_matZ2_eq_σZ] using h1

private lemma σX_sq' {n : ℕ} (q : Fin n) : σX n q * σX n q = 1 := by
  rw [← embedOp_singleEmb_matX2_eq_σX, ← embedOp_mul,
      show CMP.matX2 * CMP.matX2 = 1 by ext r c; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases r <;> fin_cases c <;> simp [CMP.matX2],
      embedOp_one]

private lemma σZ_sq' {n : ℕ} (q : Fin n) : σZ n q * σZ n q = 1 := by
  rw [← embedOp_singleEmb_matZ2_eq_σZ, ← embedOp_mul,
      show CMP.matZ2 * CMP.matZ2 = 1 by ext r c; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases r <;> fin_cases c <;> simp [CMP.matZ2],
      embedOp_one]

private lemma σZ_mul_σZ_apply {n : ℕ} (q₀ q₁ : Fin n) (r c : Fin (2 ^ n)) :
    (σZ n q₀ * σZ n q₁) r c =
      if r = c then (if r.val.testBit q₀.val then -1 else 1) * (if r.val.testBit q₁.val then -1 else 1) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · by_cases hrc : r = c
    · subst hrc; simp [σZ]
    · simp [σZ, hrc]
  · intro k _ hk; simp [σZ, Ne.symm hk]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Every `RealGate n` is an exact involution: `g.mat * g.mat = 1`! -/
theorem RealGate.mat_sq {n : ℕ} (g : RealGate n) : g.mat * g.mat = 1 := by
  cases g with
  | H q =>
      have hmat : (RealGate.H q).mat =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • σX n q + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • σZ n q := by
        simp [RealGate.mat, RealGate.pauliTerms, pauliXZHamMat, PauliXZTerm.toMatrix,
          pauliOpsMat, pauliXZMat, embedOp_singleEmb_matX2_eq_σX, embedOp_singleEmb_matZ2_eq_σZ]
      rw [hmat, add_mul, mul_add, mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, σX_sq', σZ_sq']
      have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast; rfl
      rw [hsq]
      have hanti := σX_mul_σZ_add q
      calc ((2 : ℂ)⁻¹ • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) + (2 : ℂ)⁻¹ • (σX n q * σZ n q)) +
            ((2 : ℂ)⁻¹ • (σZ n q * σX n q) + (2 : ℂ)⁻¹ • 1)
          = ((2 : ℂ)⁻¹ • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) + (2 : ℂ)⁻¹ • 1) +
            (2 : ℂ)⁻¹ • (σX n q * σZ n q + σZ n q * σX n q) := by
              rw [smul_add]; abel
        _ = 1 := by
              rw [hanti, smul_zero, add_zero, ← add_smul]; norm_num
  | CZ q₀ q₁ h01 =>
      have hdiag : ∀ r c : Fin (2 ^ n), (RealGate.CZ q₀ q₁ h01).mat r c =
          if r = c then (if r.val.testBit q₀.val && r.val.testBit q₁.val then -1 else 1) else 0 := by
        intro r c
        have hmat : (RealGate.CZ q₀ q₁ h01).mat =
            ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) +
            ((1 / 2 : ℝ) : ℂ) • σZ n q₀ + ((1 / 2 : ℝ) : ℂ) • σZ n q₁ +
            ((-(1 / 2) : ℝ) : ℂ) • (σZ n q₀ * σZ n q₁) := by
          simp only [RealGate.mat, RealGate.pauliTerms, pauliXZHamMat, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, PauliXZTerm.toMatrix, pauliOpsMat, pauliXZMat,
            Matrix.mul_one, embedOp_singleEmb_matZ2_eq_σZ]
          abel
        rw [hmat]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, σZ_mul_σZ_apply]
        by_cases hrc : r = c
        · subst hrc
          simp only [↓reduceIte, σZ, Matrix.diagonal_apply]
          cases h0 : r.val.testBit q₀.val <;> cases h1 : r.val.testBit q₁.val <;> simp [h0, h1] <;> norm_num
        · simp [hrc, σZ]
      ext r c
      rw [Matrix.mul_apply, Finset.sum_eq_single r, hdiag r r, hdiag r c, Matrix.one_apply]
      · by_cases hrc : r = c
        · subst hrc; cases r.val.testBit q₀.val <;> cases r.val.testBit q₁.val <;> norm_num
        · simp [hrc]
      · intro k _ hk; rw [hdiag r k]; simp [Ne.symm hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  | CCZ q₀ q₁ q₂ h01 h02 h12 =>
      have hdiag : ∀ r c : Fin (2 ^ n), (RealGate.CCZ q₀ q₁ q₂ h01 h02 h12).mat r c =
          if r = c then (if r.val.testBit q₀.val && r.val.testBit q₁.val && r.val.testBit q₂.val then -1 else 1) else 0 := by
        intro r c
        have hmat : (RealGate.CCZ q₀ q₁ q₂ h01 h02 h12).mat =
            ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) +
            ((1 / 4 : ℝ) : ℂ) • σZ n q₀ + ((1 / 4 : ℝ) : ℂ) • σZ n q₁ + ((1 / 4 : ℝ) : ℂ) • σZ n q₂ +
            ((-(1 / 4) : ℝ) : ℂ) • (σZ n q₀ * σZ n q₁) +
            ((-(1 / 4) : ℝ) : ℂ) • (σZ n q₀ * σZ n q₂) +
            ((-(1 / 4) : ℝ) : ℂ) • (σZ n q₁ * σZ n q₂) +
            ((1 / 4 : ℝ) : ℂ) • (σZ n q₀ * (σZ n q₁ * σZ n q₂)) := by
          simp only [RealGate.mat, RealGate.pauliTerms, pauliXZHamMat, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, PauliXZTerm.toMatrix, pauliOpsMat, pauliXZMat,
            Matrix.mul_one, embedOp_singleEmb_matZ2_eq_σZ]
          abel
        have hZ3 : (σZ n q₀ * (σZ n q₁ * σZ n q₂)) r c =
            if r = c then (if r.val.testBit q₀.val then -1 else 1) *
              ((if r.val.testBit q₁.val then -1 else 1) * (if r.val.testBit q₂.val then -1 else 1)) else 0 := by
          rw [Matrix.mul_apply, Finset.sum_eq_single r]
          · rw [σZ_mul_σZ_apply]; simp [σZ]
          · intro k _ hk; simp [σZ, Ne.symm hk]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hmat]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          σZ_mul_σZ_apply, hZ3]
        by_cases hrc : r = c
        · subst hrc
          simp only [↓reduceIte, σZ, Matrix.diagonal_apply]
          cases h0 : r.val.testBit q₀.val <;> cases h1 : r.val.testBit q₁.val <;>
            cases h2 : r.val.testBit q₂.val <;> simp [h0, h1, h2] <;> norm_num
        · simp [hrc, σZ]
      ext r c
      rw [Matrix.mul_apply, Finset.sum_eq_single r, hdiag r r, hdiag r c, Matrix.one_apply]
      · by_cases hrc : r = c
        · subst hrc
          cases r.val.testBit q₀.val <;> cases r.val.testBit q₁.val <;> cases r.val.testBit q₂.val <;> norm_num
        · simp [hrc]
      · intro k _ hk; rw [hdiag r k]; simp [Ne.symm hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim

theorem RealGate.mat_unitary {n : ℕ} (g : RealGate n) :
    g.matᴴ * g.mat = 1 ∧ g.mat * g.matᴴ = 1 := by
  rw [g.mat_isHermitian.eq]; exact ⟨g.mat_sq, g.mat_sq⟩

/-! ### 2. Honest Local-Gate Real-Circuit QMA (`RealLocalCircuitInstance` & `RealLocalCircuitFKProblem`) -/

/-- Local ancilla penalty `H_in_local = ∑_{a ∈ anc} |1⟩⟨1|_a` on `n` qubits. -/
def localAncPenalty {n : ℕ} (anc : List (Fin n)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (anc.map fun a => embedOp (singleEmb n a) matP1).sum

/-- Exact projector `P_in = 1 - ∏_{a ∈ anc} |0⟩⟨0|_a` onto states with at least one ancilla `|1⟩`. -/
def ancProjector {n : ℕ} (anc : List (Fin n)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun x : Fin (2 ^ n) => if ∃ a ∈ anc, x.val.testBit a.val = true then 1 else 0

/-- Output rejection projector `P_out = |1⟩⟨1|_{out}` on `n` qubits. -/
def outProjector {n : ℕ} (out : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  embedOp (singleEmb n out) matP1

lemma localAncPenalty_apply {n : ℕ} (anc : List (Fin n)) (r c : Fin (2 ^ n)) :
    localAncPenalty anc r c =
      if r = c then ((anc.filter fun a => r.val.testBit a.val).length : ℂ) else 0 := by
  induction anc with
  | nil => simp [localAncPenalty]
  | cons a tl ih =>
      simp only [localAncPenalty, List.map_cons, List.sum_cons, Matrix.add_apply,
        embedOp_singleEmb_matP1_apply, List.filter_cons]
      change (if r = c ∧ r.val.testBit a.val = true then (1 : ℂ) else 0) + localAncPenalty tl r c = _
      rw [ih]
      by_cases hrc : r = c
      · subst hrc
        cases ha : r.val.testBit a.val <;> simp [ha, add_comm]
      · simp [hrc]

lemma localAncPenalty_isHermitian {n : ℕ} (anc : List (Fin n)) : (localAncPenalty anc).IsHermitian := by
  rw [IsHermitian]; ext r c
  simp only [conjTranspose_apply, localAncPenalty_apply]
  by_cases hrc : r = c
  · subst hrc; simp
  · simp [hrc, Ne.symm hrc]

lemma localAncPenalty_ge_ancProjector {n : ℕ} (anc : List (Fin n)) (w : Fin (2 ^ n) → ℂ) :
    (star w ⬝ᵥ (ancProjector anc *ᵥ w)).re ≤ (star w ⬝ᵥ (localAncPenalty anc *ᵥ w)).re := by
  have h1 : (star w ⬝ᵥ (ancProjector anc *ᵥ w)).re =
      ∑ x : Fin (2 ^ n), (if ∃ a ∈ anc, x.val.testBit a.val = true then (1 : ℝ) else 0) * Complex.normSq (w x) := by
    simp only [ancProjector, dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp [RCLike.star_def, Complex.mul_re, Complex.normSq_apply] <;> ring
  have h2 : (star w ⬝ᵥ (localAncPenalty anc *ᵥ w)).re =
      ∑ x : Fin (2 ^ n), ((anc.filter fun a => x.val.testBit a.val).length : ℝ) * Complex.normSq (w x) := by
    have hmv : ∀ x : Fin (2 ^ n), (localAncPenalty anc *ᵥ w) x =
        ((anc.filter fun a => x.val.testBit a.val).length : ℂ) * w x := fun x => by
      rw [mulVec, dotProduct, Finset.sum_eq_single x]
      · rw [localAncPenalty_apply]; simp
      · intro k _ hk; rw [localAncPenalty_apply]; simp [Ne.symm hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp only [dotProduct, hmv, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [RCLike.star_def, ← mul_assoc, mul_comm (starRingEnd ℂ (w x)), mul_assoc]
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  rw [h1, h2]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
  split_ifs with hex
  · rcases hex with ⟨a, ha, htb⟩
    have hmem : a ∈ anc.filter (fun a => x.val.testBit a.val) := List.mem_filter.mpr ⟨ha, htb⟩
    have hpos : 1 ≤ (anc.filter (fun a => x.val.testBit a.val)).length :=
      List.length_pos_of_mem hmem
    exact_mod_cast hpos
  · exact Nat.cast_nonneg _

lemma localAncPenalty_zero_of_ancProjector_zero {n : ℕ} (anc : List (Fin n)) {w : Fin (2 ^ n) → ℂ}
    (hw : ancProjector anc *ᵥ w = 0) : localAncPenalty anc *ᵥ w = 0 := by
  ext x
  rw [mulVec, dotProduct, Finset.sum_eq_single x, localAncPenalty_apply]
  · simp only [↓reduceIte, Pi.zero_apply]
    by_cases hex : ∃ a ∈ anc, x.val.testBit a.val = true
    · have hwx : w x = 0 := by
        have := congr_fun hw x
        simpa [ancProjector, mulVec_diagonal, hex] using this
      simp [hwx]
    · have hnil : anc.filter (fun a => x.val.testBit a.val) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha htb; exact hex ⟨a, ha, htb⟩
      simp [hnil]
  · intro k _ hk; rw [localAncPenalty_apply]; simp [Ne.symm hk]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Concrete local-gate real quantum circuit instance (`n` qubits, `T` gates from `{H, CZ, CCZ}`). -/
structure RealLocalCircuitInstance where
  n : ℕ
  hn : 1 ≤ n
  T : ℕ
  hT : 1 ≤ T
  gates : Fin T → RealGate n
  anc : List (Fin n)
  anc_nodup : anc.Nodup
  out : Fin n
  α : ℝ
  β : ℝ
  gap_pos : α < β

/-- Local-penalty Feynman–Kitaev energy on `(T + 1) × 2^n` history space. -/
def RealLocalCircuitInstance.fkLocalEnergy (x : RealLocalCircuitInstance)
    (Φ : Fin (x.T + 1) → Fin (2 ^ x.n) → ℂ) : ℝ :=
  fkTotalEnergy (fun t => (x.gates t).mat) (localAncPenalty x.anc) (outProjector x.out) Φ

/-- **Honest Local-Gate Real-Circuit Feynman–Kitaev Promise Problem (`RealLocalCircuitFKProblem`)**:
    instance size `n + T + 1` (true polynomial description of `n` qubits and `T` local gates!). -/
def RealLocalCircuitFKProblem : PromiseProblem RealLocalCircuitInstance where
  size x := x.n + x.T + 1
  yes x := ∃ Φ : Fin (x.T + 1) → Fin (2 ^ x.n) → ℂ,
    fkNormSq Φ = 1 ∧ x.fkLocalEnergy Φ ≤ x.α
  no x := ∀ Φ : Fin (x.T + 1) → Fin (2 ^ x.n) → ℂ,
    x.β * fkNormSq Φ ≤ x.fkLocalEnergy Φ
  disjoint x h := by
    rcases h.1 with ⟨Φ, hΦ1, hΦle⟩
    have hΦge := h.2 Φ
    rw [hΦ1, mul_one] at hΦge
    linarith [x.gap_pos]

/-- An honest amplified local-gate `{H, CZ, CCZ}` quantum verifier family for a promise problem `P`. -/
structure RealLocalCircuitVerifier {I : Type*} (P : PromiseProblem I) where
  n : I → ℕ
  hn : ∀ x, 1 ≤ n x
  T : I → ℕ
  hT : ∀ x, 1 ≤ T x
  polySize : ∃ C k : ℕ, ∀ x, n x + T x + 1 ≤ C * (P.size x + 1) ^ k
  gates : ∀ x, Fin (T x) → RealGate (n x)
  anc : ∀ x, List (Fin (n x))
  anc_nodup : ∀ x, (anc x).Nodup
  out : ∀ x, Fin (n x)
  yes_witness : ∀ x, P.yes x →
    ∃ ψ : Fin (2 ^ n x) → ℂ, vNormSq ψ = 1 ∧ ancProjector (anc x) *ᵥ ψ = 0 ∧
      (star (circuitPrefix (fun t => (gates x t).mat) (T x) (le_refl _) *ᵥ ψ) ⬝ᵥ
        (outProjector (out x) *ᵥ (circuitPrefix (fun t => (gates x t).mat) (T x) (le_refl _) *ᵥ ψ))).re ≤
        1 / (36 * ((T x : ℝ) + 1) ^ 2)
  no_sound : ∀ x, P.no x →
    ∀ w : Fin (2 ^ n x) → ℂ, ancProjector (anc x) *ᵥ w = 0 →
      (1 / 2 : ℝ) * vNormSq w ≤
        (star (circuitPrefix (fun t => (gates x t).mat) (T x) (le_refl _) *ᵥ w) ⬝ᵥ
          (outProjector (out x) *ᵥ (circuitPrefix (fun t => (gates x t).mat) (T x) (le_refl _) *ᵥ w))).re

lemma ancProjector_props {n : ℕ} (anc : List (Fin n)) :
    (ancProjector anc).IsHermitian ∧
    ancProjector anc * ancProjector anc = ancProjector anc ∧
    (∀ w, 0 ≤ (star w ⬝ᵥ (ancProjector anc *ᵥ w)).re) ∧
    (∀ w, (star w ⬝ᵥ (ancProjector anc *ᵥ w)).re ≤ vNormSq w) := by
  have hre : ∀ w : Fin (2 ^ n) → ℂ, (star w ⬝ᵥ (ancProjector anc *ᵥ w)).re =
      ∑ x : Fin (2 ^ n), (if ∃ a ∈ anc, x.val.testBit a.val = true then (1 : ℝ) else 0) * Complex.normSq (w x) := by
    intro w
    simp only [ancProjector, dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp [RCLike.star_def, Complex.mul_re, Complex.normSq_apply] <;> ring
  refine ⟨?_, ?_, fun w => ?_, fun w => ?_⟩
  · rw [IsHermitian]; ext r c; simp only [conjTranspose_apply, ancProjector, Matrix.diagonal_apply]
    by_cases hrc : r = c
    · subst hrc; split_ifs <;> simp
    · simp [hrc, Ne.symm hrc]
  · ext r c; simp only [ancProjector, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hrc : r = c
    · subst hrc; split_ifs <;> simp
    · simp [hrc]
  · rw [hre]; exact Finset.sum_nonneg fun x _ => mul_nonneg (by split_ifs <;> norm_num) (Complex.normSq_nonneg _)
  · rw [hre]; unfold vNormSq
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs <;> linarith [Complex.normSq_nonneg (w x)]

lemma outProjector_props {n : ℕ} (out : Fin n) :
    (outProjector out).IsHermitian ∧
    (∀ w, 0 ≤ (star w ⬝ᵥ (outProjector out *ᵥ w)).re) ∧
    (∀ w, (star w ⬝ᵥ (outProjector out *ᵥ w)).re ≤ vNormSq w) := by
  have hre : ∀ w : Fin (2 ^ n) → ℂ, (star w ⬝ᵥ (outProjector out *ᵥ w)).re =
      ∑ x : Fin (2 ^ n), (if x.val.testBit out.val = true then (1 : ℝ) else 0) * Complex.normSq (w x) := by
    intro w
    have hmv : ∀ x : Fin (2 ^ n), (outProjector out *ᵥ w) x =
        (if x.val.testBit out.val = true then (1 : ℂ) else 0) * w x := fun x => by
      rw [mulVec, dotProduct, Finset.sum_eq_single x]
      · simp [outProjector, embedOp_singleEmb_matP1_apply]
      · intro k _ hk; simp [outProjector, embedOp_singleEmb_matP1_apply, Ne.symm hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp only [dotProduct, hmv, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp [RCLike.star_def, Complex.mul_re, Complex.normSq_apply] <;> ring
  refine ⟨embedOp_isHermitian _ matP1_isHermitian, fun w => ?_, fun w => ?_⟩
  · rw [hre]; exact Finset.sum_nonneg fun x _ => mul_nonneg (by split_ifs <;> norm_num) (Complex.normSq_nonneg _)
  · rw [hre]; unfold vNormSq
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs <;> linarith [Complex.normSq_nonneg (w x)]

/-- **UNCONDITIONAL FEYNMAN–KITAEV REDUCTION FOR REAL LOCAL CIRCUITS**:
    EVERY promise problem `P` with an amplified `RealLocalCircuitVerifier P` reduces unconditionally
    in polynomial size to `RealLocalCircuitFKProblem`! -/
def realLocalCircuit_feynman_kitaev_red {I : Type*} {P : PromiseProblem I}
    (V : RealLocalCircuitVerifier P) :
    QMC.Reduction.PolyTimeManyOneRed P RealLocalCircuitFKProblem (fun _ => True) where
  map x :=
    { n := V.n x
      hn := V.hn x
      T := V.T x
      hT := V.hT x
      gates := V.gates x
      anc := V.anc x
      anc_nodup := V.anc_nodup x
      out := V.out x
      α := 1 / (36 * ((V.T x : ℝ) + 1) ^ 3)
      β := 1 / (18 * ((V.T x : ℝ) + 1) ^ 3)
      gap_pos := by
        have hpos : (0 : ℝ) < ((V.T x : ℝ) + 1) ^ 3 := by positivity
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith }
  polyTime := trivial
  polySize := V.polySize
  yes_to_yes x hYES := by
    obtain ⟨ψ, hψ1, hψin, hψout⟩ := V.yes_witness x hYES
    have hψloc : localAncPenalty (V.anc x) *ᵥ ψ = 0 :=
      localAncPenalty_zero_of_ancProjector_zero (V.anc x) hψin
    have hcomp := feynman_kitaev_completeness (fun t => (V.gates x t).mat)
      (fun t => (V.gates x t).mat_unitary) (localAncPenalty (V.anc x)) (outProjector (V.out x))
      ψ hψ1 hψloc (c := 1 - 1 / (36 * ((V.T x : ℝ) + 1) ^ 2)) (by linarith)
    rcases hcomp with ⟨η, hη1, hηle⟩
    refine ⟨η, hη1, ?_⟩
    have heq : (1 - (1 - 1 / (36 * ((V.T x : ℝ) + 1) ^ 2))) / ((V.T x : ℝ) + 1) =
        1 / (36 * ((V.T x : ℝ) + 1) ^ 3) := by
      have hpos : (0 : ℝ) < (V.T x : ℝ) + 1 := by positivity
      field_simp [ne_of_gt hpos]; ring
    change fkTotalEnergy (fun t => (V.gates x t).mat) (localAncPenalty (V.anc x))
      (outProjector (V.out x)) η ≤ 1 / (36 * ((V.T x : ℝ) + 1) ^ 3)
    rwa [heq] at hηle
  no_to_no x hNO := by
    intro Φ
    -- Use `feynman_kitaev_reduction` on `ancProjector`, then lift `ancProjector ≤ localAncPenalty`!
    let Vabs : QMC.Reduction.AmplifiedQuantumVerifier P :=
      { d := fun y => 2 ^ V.n y
        T := V.T
        hT := V.hT
        polyT := by
          obtain ⟨C, k, hCk⟩ := V.polySize
          exact ⟨C, k, fun y => le_trans (by omega) (hCk y)⟩
        U := fun y t => (V.gates y t).mat
        hU := fun y t => (V.gates y t).mat_unitary
        Pin := fun y => ancProjector (V.anc y)
        Pout := fun y => outProjector (V.out y)
        hIn_herm := fun y => (ancProjector_props (V.anc y)).1
        hOut_herm := fun y => (outProjector_props (V.out y)).1
        hIn_idem := fun y => (ancProjector_props (V.anc y)).2.1
        hIn_psd := fun y => (ancProjector_props (V.anc y)).2.2.1
        hOut_psd := fun y => (outProjector_props (V.out y)).2.1
        hIn_le := fun y => (ancProjector_props (V.anc y)).2.2.2
        hOut_le := fun y => (outProjector_props (V.out y)).2.2
        yes_witness := V.yes_witness
        no_sound := V.no_sound }
    have hproj := (QMC.Reduction.feynman_kitaev_reduction Vabs).no_to_no x hNO Φ
    have hge : fkTotalEnergy (fun t => (V.gates x t).mat) (ancProjector (V.anc x))
        (outProjector (V.out x)) Φ ≤
        fkTotalEnergy (fun t => (V.gates x t).mat) (localAncPenalty (V.anc x))
        (outProjector (V.out x)) Φ := by
      unfold fkTotalEnergy
      linarith [localAncPenalty_ge_ancProjector (V.anc x) (Φ 0)]
    exact le_trans hproj hge

/-! ### 3. Unary-Clock Isometric Encoding & Exact `≤ 6`-Local `{I, X, Z}` Pauli Hamiltonian -/

/-- Exact unary clock encoding `W : ℂ^{(T+1) * 2^n} → ℂ^{2^{n+T}}`:
    maps index `idx = t * 2^n + d` (`t : Fin (T+1)`, `d : Fin (2^n)`) to computational basis state
    `d + 2^n * (2^t - 1)` (data register `d` on bits `0..n-1`, unary clock `1^t 0^{T-t}` on bits `n..n+T-1`). -/
def clockEnc (n T : ℕ) : Matrix (Fin (2 ^ (n + T))) (Fin ((T + 1) * 2 ^ n)) ℂ :=
  Matrix.of fun r c =>
    let t := c.val / 2 ^ n
    let d := c.val % 2 ^ n
    if r.val = d + 2 ^ n * (2 ^ t - 1) then 1 else 0

lemma unary_code_lt (n T : ℕ) (c : Fin ((T + 1) * 2 ^ n)) :
    (c.val % 2 ^ n) + 2 ^ n * (2 ^ (c.val / 2 ^ n) - 1) < 2 ^ (n + T) := by
  have ht : c.val / 2 ^ n ≤ T := by
    have hlt : c.val / 2 ^ n < T + 1 := Nat.div_lt_of_lt_mul (by have := c.isLt; nlinarith)
    omega
  have hd : c.val % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  have h2t : 2 ^ (c.val / 2 ^ n) ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) ht
  have h2t_pos : 1 ≤ 2 ^ (c.val / 2 ^ n) := Nat.one_le_two_pow
  rw [pow_add]
  have h1 : (c.val % 2 ^ n) + 2 ^ n * (2 ^ (c.val / 2 ^ n) - 1) < 2 ^ n * 2 ^ (c.val / 2 ^ n) := by
    have : 2 ^ n * (2 ^ (c.val / 2 ^ n) - 1) + 2 ^ n = 2 ^ n * 2 ^ (c.val / 2 ^ n) := by
      rw [← mul_add_one, Nat.sub_add_cancel h2t_pos]
    omega
  exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ h2t)

lemma unary_code_inj (n T : ℕ) {c₁ c₂ : Fin ((T + 1) * 2 ^ n)}
    (heq : (c₁.val % 2 ^ n) + 2 ^ n * (2 ^ (c₁.val / 2 ^ n) - 1) =
           (c₂.val % 2 ^ n) + 2 ^ n * (2 ^ (c₂.val / 2 ^ n) - 1)) : c₁ = c₂ := by
  have hd1 : c₁.val % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  have hd2 : c₂.val % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  have hmod : c₁.val % 2 ^ n = c₂.val % 2 ^ n := by
    have h1 := congrArg (· % 2 ^ n) heq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2] at h1
    exact h1
  have hdiv : 2 ^ (c₁.val / 2 ^ n) - 1 = 2 ^ (c₂.val / 2 ^ n) - 1 := by
    have h2 : 2 ^ n * (2 ^ (c₁.val / 2 ^ n) - 1) = 2 ^ n * (2 ^ (c₂.val / 2 ^ n) - 1) := by omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos n) h2
  have hpow : 2 ^ (c₁.val / 2 ^ n) = 2 ^ (c₂.val / 2 ^ n) := by
    have hp1 : 1 ≤ 2 ^ (c₁.val / 2 ^ n) := Nat.one_le_two_pow
    have hp2 : 1 ≤ 2 ^ (c₂.val / 2 ^ n) := Nat.one_le_two_pow
    omega
  have ht : c₁.val / 2 ^ n = c₂.val / 2 ^ n :=
    Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow
  apply Fin.ext
  have h1 := Nat.div_add_mod c₁.val (2 ^ n)
  have h2 := Nat.div_add_mod c₂.val (2 ^ n)
  rw [← h1, ← h2, ht, hmod]

/-- `clockEnc n T` is an exact isometry: `(clockEnc n T)ᴴ * clockEnc n T = 1`. -/
theorem clockEnc_isometry (n T : ℕ) : (clockEnc n T)ᴴ * clockEnc n T = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  let r0 : Fin (2 ^ (n + T)) := ⟨(a.val % 2 ^ n) + 2 ^ n * (2 ^ (a.val / 2 ^ n) - 1), unary_code_lt n T a⟩
  rw [Finset.sum_eq_single r0]
  · simp only [conjTranspose_apply, clockEnc, Matrix.of_apply, r0, ↓reduceIte, star_one, one_mul]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (a.val % 2 ^ n) + 2 ^ n * (2 ^ (a.val / 2 ^ n) - 1) ≠
          (b.val % 2 ^ n) + 2 ^ n * (2 ^ (b.val / 2 ^ n) - 1) := fun h => hab (unary_code_inj n T h)
      simp [hab, hne]
  · intro r _ hr
    have hne : r.val ≠ (a.val % 2 ^ n) + 2 ^ n * (2 ^ (a.val / 2 ^ n) - 1) := fun h => hr (Fin.ext h)
    simp [clockEnc, hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Exact `2`-local pure `{I, Z}` clock-validity penalty Hamiltonian:
    `H_clock = ∑_{k=0}^{T-2} |0⟩⟨0|_{n+k} * |1⟩⟨1|_{n+k+1}`
    where `|0⟩⟨0|_a * |1⟩⟨1|_b = (1/4)(I + Z_a - Z_b - Z_a Z_b)`! -/
def clockPenaltyPauli (n T : ℕ) : PauliXZHam (n + T) :=
  (List.finRange (T - 1)).flatMap fun k =>
    let q₀ : Fin (n + T) := ⟨n + k.val, by omega⟩
    let q₁ : Fin (n + T) := ⟨n + k.val + 1, by omega⟩
    have hne : q₀ ≠ q₁ := fun h => by have := congrArg Fin.val h; simp [q₀, q₁] at this
    [ ⟨1 / 4, [], by simp⟩,
      ⟨1 / 4, [(q₀, PauliXZ.Z)], by simp⟩,
      ⟨-(1 / 4), [(q₁, PauliXZ.Z)], by simp⟩,
      ⟨-(1 / 4), [(q₀, PauliXZ.Z), (q₁, PauliXZ.Z)], by simp [hne]⟩ ]

lemma clockPenaltyPauli_ops_le (n T : ℕ) :
    ∀ t ∈ clockPenaltyPauli n T, t.ops.length ≤ 2 := by
  intro t ht
  rcases List.mem_flatMap.mp ht with ⟨k, _, htk⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at htk
  rcases htk with rfl | rfl | rfl | rfl <;> simp

lemma testBit_two_pow_sub_one (t k : ℕ) : (2 ^ t - 1).testBit k = decide (k < t) := by
  induction t generalizing k with
  | zero => simp
  | succ t ih =>
      have hval : 2 ^ (t + 1) - 1 = 2 * (2 ^ t - 1) + 1 := by
        have hpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
        rw [pow_succ]; omega
      rw [hval]
      cases k with
      | zero => simp [Nat.testBit_zero]
      | succ k =>
          rw [Nat.testBit_succ]
          have hdiv : (2 * (2 ^ t - 1) + 1) / 2 = 2 ^ t - 1 := by omega
          rw [hdiv, ih k]
          simp

lemma unary_testBit (n T : ℕ) (r : Fin (2 ^ (n + T))) (k : ℕ) (hk : k < T) :
    r.val.testBit (n + k) = (r.val / 2 ^ n).testBit k := by
  rw [Nat.testBit_div_two_pow]
  have : n + k = k + n := Nat.add_comm n k
  rw [this]

lemma clockPenalty_apply (n T : ℕ) (r c : Fin (2 ^ (n + T))) :
    pauliXZHamMat (clockPenaltyPauli n T) r c =
      if r = c then
        (((List.finRange (T - 1)).filter fun k =>
          !r.val.testBit (n + k.val) && r.val.testBit (n + k.val + 1)).length : ℂ)
      else 0 := by
  have hterm : ∀ k : Fin (T - 1),
      let q₀ : Fin (n + T) := ⟨n + k.val, by omega⟩
      let q₁ : Fin (n + T) := ⟨n + k.val + 1, by omega⟩
      have hne : q₀ ≠ q₁ := fun h => by have := congrArg Fin.val h; simp [q₀, q₁] at this
      pauliXZHamMat
        [ ⟨1 / 4, [], by simp⟩,
          ⟨1 / 4, [(q₀, PauliXZ.Z)], by simp⟩,
          ⟨-(1 / 4), [(q₁, PauliXZ.Z)], by simp⟩,
          ⟨-(1 / 4), [(q₀, PauliXZ.Z), (q₁, PauliXZ.Z)], by simp [hne]⟩ ] r c =
      if r = c ∧ !r.val.testBit (n + k.val) && r.val.testBit (n + k.val + 1) then 1 else 0 := by
    intro k
    simp only [pauliXZHamMat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      PauliXZTerm.toMatrix, pauliOpsMat, pauliXZMat, Matrix.mul_one, embedOp_singleEmb_matZ2_eq_σZ,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, σZ_mul_σZ_apply]
    by_cases hrc : r = c
    · subst hrc
      simp only [↓reduceIte, true_and, σZ, Matrix.diagonal_apply]
      cases h0 : r.val.testBit (n + k.val) <;> cases h1 : r.val.testBit (n + k.val + 1) <;>
        simp [h0, h1] <;> norm_num
    · simp [hrc, σZ]
  let mkTerm : Fin (T - 1) → PauliXZHam (n + T) := fun k =>
    let q₀ : Fin (n + T) := ⟨n + k.val, by omega⟩
    let q₁ : Fin (n + T) := ⟨n + k.val + 1, by omega⟩
    have hne : q₀ ≠ q₁ := fun h => by have := congrArg Fin.val h; simp [q₀, q₁] at this
    [ ⟨1 / 4, [], by simp⟩,
      ⟨1 / 4, [(q₀, PauliXZ.Z)], by simp⟩,
      ⟨-(1 / 4), [(q₁, PauliXZ.Z)], by simp⟩,
      ⟨-(1 / 4), [(q₀, PauliXZ.Z), (q₁, PauliXZ.Z)], by simp [hne]⟩ ]
  have hflat : ∀ (l : List (Fin (T - 1))),
      pauliXZHamMat (l.flatMap mkTerm) r c =
      if r = c then
        ((l.filter fun k => !r.val.testBit (n + k.val) && r.val.testBit (n + k.val + 1)).length : ℂ)
      else 0 := by
    intro l; induction l with
    | nil => simp [pauliXZHamMat]
    | cons k tl ih =>
        have hstep : pauliXZHamMat ((k :: tl).flatMap mkTerm) r c =
            pauliXZHamMat (mkTerm k) r c + pauliXZHamMat (tl.flatMap mkTerm) r c := by
          simp [pauliXZHamMat, List.flatMap_cons, List.map_append, List.sum_append]
        rw [hstep, hterm k, ih, List.filter_cons]
        by_cases hrc : r = c
        · subst hrc
          cases hcond : (!r.val.testBit (n + k.val) && r.val.testBit (n + k.val + 1)) <;>
            simp [hcond, add_comm]
        · simp [hrc]
  exact hflat (List.finRange (T - 1))

/-- Every valid unary state is annihilated by `clockPenaltyPauli n T`, and every invalid basis state
    has diagonal penalty `≥ 1`! -/
theorem clockPenalty_ground_and_gap (n T : ℕ) :
    (clockEnc n T * (clockEnc n T)ᴴ) * pauliXZHamMat (clockPenaltyPauli n T) = 0 ∧
    ∀ w : Fin (2 ^ (n + T)) → ℂ,
      vNormSq ((1 - clockEnc n T * (clockEnc n T)ᴴ) *ᵥ w) ≤
        (star ((1 - clockEnc n T * (clockEnc n T)ᴴ) *ᵥ w) ⬝ᵥ
          (pauliXZHamMat (clockPenaltyPauli n T) *ᵥ ((1 - clockEnc n T * (clockEnc n T)ᴴ) *ᵥ w))).re := by
  -- Helper: a number `y < 2^T` has no `(0, 1)` adjacent bit pair iff `y = 2^t - 1` for some `t ≤ T`!
  have hunary_iff : ∀ y : ℕ, y < 2 ^ T →
      ((∀ k : Fin (T - 1), ¬(y.testBit k.val = false ∧ y.testBit (k.val + 1) = true)) ↔
       ∃ t ≤ T, y = 2 ^ t - 1) := by
    intro y hy
    constructor
    · intro hno
      -- Define `t` as the least `k ≤ T` with `y.testBit k = false` (always exists since `y < 2^T` → bit `T` is `false`!).
      have hex : ∃ k, k ≤ T ∧ y.testBit k = false :=
        ⟨T, le_refl T, testBit_lt_two_pow hy (le_refl T)⟩
      let t := Nat.find hex
      have ht_spec : t ≤ T ∧ y.testBit t = false := Nat.find_spec hex
      have ht_min : ∀ k < t, y.testBit k = true := fun k hk => by
        have hnot := Nat.find_min hex hk
        cases htb : y.testBit k
        · exfalso; exact hnot ⟨by omega, htb⟩
        · rfl
      -- By induction on `j ≥ t`, `y.testBit j = false` for ALL `j ≥ t`!
      have ht_ge : ∀ j, t ≤ j → y.testBit j = false := by
        intro j hj
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
        induction m with
        | zero => simpa using ht_spec.2
        | succ m ih =>
            by_cases hlt : t + m + 1 < T
            · have hk : t + m < T - 1 := by omega
              have hstep := hno ⟨t + m, hk⟩
              cases htb : y.testBit (t + m + 1)
              · rfl
              · exfalso; exact hstep ⟨ih (by omega), htb⟩
            · exact testBit_lt_two_pow hy (by omega)
      refine ⟨t, ht_spec.1, ?_⟩
      apply Nat.eq_of_testBit_eq; intro k
      rw [testBit_two_pow_sub_one]
      by_cases hk : k < t
      · simp [hk, ht_min k hk]
      · simp [hk, ht_ge k (by omega)]
    · rintro ⟨t, _, rfl⟩ k ⟨h0, h1⟩
      rw [testBit_two_pow_sub_one] at h0 h1
      simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h0 h1
      omega
  -- Part 1: `(clockEnc n T * (clockEnc n T)ᴴ) * H_clock = 0`!
  have hH0W : pauliXZHamMat (clockPenaltyPauli n T) * clockEnc n T = 0 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_eq_single r, clockPenalty_apply]
    · simp only [↓reduceIte, clockEnc, Matrix.of_apply]
      split_ifs with hr
      · have hdiv : r.val / 2 ^ n = 2 ^ (c.val / 2 ^ n) - 1 := by
          rw [hr, Nat.add_mul_div_left _ _ (Nat.two_pow_pos n),
              Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos n)), zero_add]
        have hlt : r.val / 2 ^ n < 2 ^ T := by
          have hrlt : r.val < 2 ^ n * 2 ^ T := by rw [← pow_add]; exact r.isLt
          exact Nat.div_lt_of_lt_mul hrlt
        have ht : c.val / 2 ^ n ≤ T := by
          have hc' : c.val < 2 ^ n * (T + 1) := lt_of_lt_of_eq c.isLt (Nat.mul_comm _ _)
          have := Nat.div_lt_of_lt_mul hc'; omega
        have hno := (hunary_iff (r.val / 2 ^ n) hlt).mpr ⟨c.val / 2 ^ n, ht, hdiv⟩
        have hnil : (List.finRange (T - 1)).filter
            (fun k => !r.val.testBit (n + k.val) && r.val.testBit (n + k.val + 1)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro k _ hcond
          have h1 : r.val.testBit (n + k.val) = false := by
            cases hb : r.val.testBit (n + k.val) <;> simp [hb] at hcond ⊢
          have h2 : r.val.testBit (n + k.val + 1) = true := by
            cases hb : r.val.testBit (n + k.val + 1) <;> simp [hb] at hcond ⊢
          rw [unary_testBit n T r k.val (by omega)] at h1
          rw [show n + k.val + 1 = n + (k.val + 1) by omega,
              unary_testBit n T r (k.val + 1) (by omega)] at h2
          exact hno k ⟨h1, h2⟩
        simp [hnil]
      · simp
    · intro k _ hk; rw [clockPenalty_apply]; simp [Ne.symm hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hpart1 : (clockEnc n T * (clockEnc n T)ᴴ) * pauliXZHamMat (clockPenaltyPauli n T) = 0 := by
    have hWH0 : (clockEnc n T)ᴴ * pauliXZHamMat (clockPenaltyPauli n T) = 0 := by
      have h := congrArg Matrix.conjTranspose hH0W
      rwa [conjTranspose_mul, (pauliXZHamMat_isHermitian _).eq, conjTranspose_zero] at h
    rw [Matrix.mul_assoc, hWH0, Matrix.mul_zero]
  refine ⟨hpart1, fun w => ?_⟩
  set u := (1 - clockEnc n T * (clockEnc n T)ᴴ) *ᵥ w
  -- Show `u r = 0` whenever `r.val / 2^n = 2^t - 1` for some `t ≤ T`!
  have hu_valid : ∀ r : Fin (2 ^ (n + T)), (∃ t ≤ T, r.val / 2 ^ n = 2 ^ t - 1) → u r = 0 := by
    rintro r ⟨t, ht, hdiv⟩
    let c0 : Fin ((T + 1) * 2 ^ n) := ⟨t * 2 ^ n + r.val % 2 ^ n, by
      have hd := Nat.mod_lt r.val (Nat.two_pow_pos n)
      calc t * 2 ^ n + r.val % 2 ^ n < t * 2 ^ n + 2 ^ n := by omega
        _ = (t + 1) * 2 ^ n := by ring
        _ ≤ (T + 1) * 2 ^ n := Nat.mul_le_mul_right _ (by omega)⟩
    have hr_eq : r.val = (c0.val % 2 ^ n) + 2 ^ n * (2 ^ (c0.val / 2 ^ n) - 1) := by
      have hc0_div : c0.val / 2 ^ n = t := by
        dsimp only [c0]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos n),
            Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos n)), zero_add]
      have hc0_mod : c0.val % 2 ^ n = r.val % 2 ^ n := by
        dsimp only [c0]
        rw [Nat.mul_add_mod_self_right, Nat.mod_mod]
      rw [hc0_div, hc0_mod, ← hdiv]
      have := Nat.div_add_mod r.val (2 ^ n)
      omega
    dsimp only [u]; rw [sub_mulVec, one_mulVec, Pi.sub_apply]
    have hproj : ((clockEnc n T * (clockEnc n T)ᴴ) *ᵥ w) r = w r := by
      rw [mulVec, dotProduct, Finset.sum_eq_single r]
      · have hdiag : (clockEnc n T * (clockEnc n T)ᴴ) r r = 1 := by
          rw [Matrix.mul_apply, Finset.sum_eq_single c0]
          · simp [clockEnc, hr_eq]
          · intro c _ hc
            have hne : r.val ≠ (c.val % 2 ^ n) + 2 ^ n * (2 ^ (c.val / 2 ^ n) - 1) := fun h =>
              hc (unary_code_inj n T (h.symm.trans hr_eq))
            simp [clockEnc, hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hdiag, one_mul]
      · intro s _ hs
        have hoff : (clockEnc n T * (clockEnc n T)ᴴ) r s = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun c _ => ?_
          simp only [clockEnc, conjTranspose_apply, Matrix.of_apply]
          split_ifs with h1 h2
          · exfalso; exact hs (Fin.ext (by omega))
          · simp
          · simp
          · simp
        rw [hoff, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hproj, sub_self]
  -- Evaluate `(star u ⬝ᵥ (H_clock *ᵥ u)).re` directly on diagonal!
  have hre : (star u ⬝ᵥ (pauliXZHamMat (clockPenaltyPauli n T) *ᵥ u)).re =
      ∑ r : Fin (2 ^ (n + T)),
        (((List.finRange (T - 1)).filter fun k =>
          !r.val.testBit (n + k.val) && r.val.testBit (n + k.val + 1)).length : ℝ) * Complex.normSq (u r) := by
    have hmv : ∀ r : Fin (2 ^ (n + T)), (pauliXZHamMat (clockPenaltyPauli n T) *ᵥ u) r =
        (((List.finRange (T - 1)).filter fun k =>
          !r.val.testBit (n + k.val) && r.val.testBit (n + k.val + 1)).length : ℂ) * u r := fun r => by
      rw [mulVec, dotProduct, Finset.sum_eq_single r, clockPenalty_apply]
      · simp
      · intro k _ hk; rw [clockPenalty_apply]; simp [Ne.symm hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp only [dotProduct, hmv, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [RCLike.star_def, ← mul_assoc, mul_comm (starRingEnd ℂ (u r)), mul_assoc]
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  rw [hre]; unfold vNormSq
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hval : ∃ t ≤ T, r.val / 2 ^ n = 2 ^ t - 1
  · rw [hu_valid r hval, map_zero, mul_zero]
  · have hlt : r.val / 2 ^ n < 2 ^ T := by
      have hrlt : r.val < 2 ^ n * 2 ^ T := by rw [← pow_add]; exact r.isLt
      exact Nat.div_lt_of_lt_mul hrlt
    have hex : ∃ k : Fin (T - 1), (r.val / 2 ^ n).testBit k.val = false ∧
        (r.val / 2 ^ n).testBit (k.val + 1) = true := by
      by_contra hno
      have hno' : ∀ k : Fin (T - 1), ¬((r.val / 2 ^ n).testBit k.val = false ∧
          (r.val / 2 ^ n).testBit (k.val + 1) = true) := fun k hk => hno ⟨k, hk⟩
      exact hval ((hunary_iff (r.val / 2 ^ n) hlt).mp hno')
    obtain ⟨k0, hk0_0, hk0_1⟩ := hex
    have hmem : k0 ∈ (List.finRange (T - 1)).filter
        (fun k => !r.val.testBit (n + k.val) && r.val.testBit (n + k.val + 1)) := by
      rw [List.mem_filter]
      refine ⟨List.mem_finRange k0, ?_⟩
      rw [unary_testBit n T r k0.val (by omega),
          show n + k0.val + 1 = n + (k0.val + 1) by omega,
          unary_testBit n T r (k0.val + 1) (by omega), hk0_0, hk0_1]
      rfl
    have hlen1 : (1 : ℝ) ≤ (((List.finRange (T - 1)).filter fun k =>
        !r.val.testBit (n + k.val) && r.val.testBit (n + k.val + 1)).length : ℝ) := by
      exact_mod_cast List.length_pos_of_mem hmem
    nlinarith [Complex.normSq_nonneg (u r)]

/-! ### 4. Full `≤ 6`-Local `{I, X, Z}` Unary-Clock Feynman–Kitaev Hamiltonian -/

/-- Multiply a `PauliXZHam N` by a real scalar `c`. -/
def scalePauliHam {N : ℕ} (c : ℝ) (H : PauliXZHam N) : PauliXZHam N :=
  H.map fun t => { t with coeff := c * t.coeff }

lemma scalePauliHam_mat {N : ℕ} (c : ℝ) (H : PauliXZHam N) :
    pauliXZHamMat (scalePauliHam c H) = (c : ℂ) • pauliXZHamMat H := by
  induction H with
  | nil => simp [scalePauliHam, pauliXZHamMat]
  | cons hd tl ih =>
      simp only [scalePauliHam, pauliXZHamMat, List.map_cons, List.sum_cons, smul_add] at ih ⊢
      rw [ih]; congr 1
      simp only [PauliXZTerm.toMatrix, Complex.ofReal_mul, smul_smul]

/-- Prepend a single clock Pauli `(q, p)` (disjoint from all qubits in `H`) to every term of `H`. -/
def prependClockPauli {N : ℕ} (q : Fin N) (p : PauliXZ) (H : PauliXZHam N)
    (hdisj : ∀ t ∈ H, q ∉ t.ops.map Prod.fst) : PauliXZHam N :=
  H.attach.map fun ⟨t, ht⟩ =>
    { coeff := t.coeff
      ops := (q, p) :: t.ops
      nodup := by rw [List.map_cons, List.nodup_cons]; exact ⟨hdisj t ht, t.nodup⟩ }

lemma prependClockPauli_mat {N : ℕ} (q : Fin N) (p : PauliXZ) (H : PauliXZHam N)
    (hdisj : ∀ t ∈ H, q ∉ t.ops.map Prod.fst) :
    pauliXZHamMat (prependClockPauli q p H hdisj) =
      embedOp (singleEmb N q) (pauliXZMat p) * pauliXZHamMat H := by
  induction H with
  | nil => simp [prependClockPauli, pauliXZHamMat]
  | cons hd tl ih =>
      have hhd := hdisj hd (List.mem_cons_self ..)
      have htl : ∀ t ∈ tl, q ∉ t.ops.map Prod.fst := fun t ht => hdisj t (List.mem_cons_of_mem _ ht)
      have h1 : prependClockPauli q p (hd :: tl) hdisj =
          ⟨hd.coeff, (q, p) :: hd.ops, by rw [List.map_cons, List.nodup_cons]; exact ⟨hhd, hd.nodup⟩⟩ ::
          prependClockPauli q p tl htl := by
        simp [prependClockPauli]
      rw [h1]
      simp only [pauliXZHamMat, List.map_cons, List.sum_cons, mul_add]
      change _ + pauliXZHamMat (prependClockPauli q p tl htl) = _ + _ * pauliXZHamMat tl
      rw [ih htl]; congr 1
      simp only [PauliXZTerm.toMatrix, pauliOpsMat, Matrix.mul_smul]

/-- Multiply `H` by a single-qubit clock projector `|0⟩⟨0|_q = (I + Z_q)/2` (`bit = false`) or
    `|1⟩⟨1|_q = (I - Z_q)/2` (`bit = true`), increasing locality by at most `1` and term count by `2x`! -/
def mulClockProj {N : ℕ} (q : Fin N) (bit : Bool) (H : PauliXZHam N)
    (hdisj : ∀ t ∈ H, q ∉ t.ops.map Prod.fst) : PauliXZHam N :=
  scalePauliHam (1 / 2) H ++
  scalePauliHam (if bit then -(1 / 2) else 1 / 2) (prependClockPauli q PauliXZ.Z H hdisj)

lemma mulClockProj_mat {N : ℕ} (q : Fin N) (bit : Bool) (H : PauliXZHam N)
    (hdisj : ∀ t ∈ H, q ∉ t.ops.map Prod.fst) :
    pauliXZHamMat (mulClockProj q bit H hdisj) =
      (if bit then embedOp (singleEmb N q) matP1 else 1 - embedOp (singleEmb N q) matP1) *
        pauliXZHamMat H := by
  unfold mulClockProj
  have happ : ∀ L₁ L₂ : PauliXZHam N, pauliXZHamMat (L₁ ++ L₂) = pauliXZHamMat L₁ + pauliXZHamMat L₂ :=
    fun L₁ L₂ => by simp [pauliXZHamMat, List.map_append, List.sum_append]
  rw [happ, scalePauliHam_mat, scalePauliHam_mat, prependClockPauli_mat]
  have hP1 : embedOp (singleEmb N q) matP1 = ((2 : ℂ)⁻¹) • (1 - embedOp (singleEmb N q) CMP.matZ2) := by
    rw [matP1_eq_half_sub, embedOp_smul, embedOp_sub, embedOp_one]
  have hZ : pauliXZMat PauliXZ.Z = CMP.matZ2 := rfl
  rw [hZ, hP1]
  cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · ext r c
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_mul,
      Matrix.one_mul, Matrix.smul_mul, smul_eq_mul]
    push_cast; ring
  · ext r c
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_mul,
      Matrix.one_mul, Matrix.smul_mul, smul_eq_mul]
    push_cast; ring

lemma mulClockProj_length {N : ℕ} (q : Fin N) (bit : Bool) (H : PauliXZHam N)
    (hdisj : ∀ t ∈ H, q ∉ t.ops.map Prod.fst) :
    (mulClockProj q bit H hdisj).length = 2 * H.length := by
  simp [mulClockProj, scalePauliHam, prependClockPauli]; omega

lemma mulClockProj_ops_le {N : ℕ} (q : Fin N) (bit : Bool) (H : PauliXZHam N)
    (hdisj : ∀ t ∈ H, q ∉ t.ops.map Prod.fst) {k : ℕ} (hk : ∀ t ∈ H, t.ops.length ≤ k) :
    ∀ t ∈ mulClockProj q bit H hdisj, t.ops.length ≤ k + 1 := by
  intro t ht
  simp only [mulClockProj, List.mem_append, scalePauliHam, prependClockPauli, List.mem_map] at ht
  rcases ht with ⟨t0, ht0, rfl⟩ | ⟨t1, ⟨⟨t0, ht0⟩, _, rfl⟩, rfl⟩
  · exact le_trans (hk t0 ht0) (Nat.le_succ _)
  · simp only [List.length_cons]; exact Nat.succ_le_succ (hk t0 ht0)

lemma mulClockProj_disjoint {N : ℕ} (q q' : Fin N) (hqq : q' ≠ q) (bit : Bool) (H : PauliXZHam N)
    (hdisj : ∀ t ∈ H, q ∉ t.ops.map Prod.fst) (hdisj' : ∀ t ∈ H, q' ∉ t.ops.map Prod.fst) :
    ∀ t ∈ mulClockProj q bit H hdisj, q' ∉ t.ops.map Prod.fst := by
  intro t ht
  simp only [mulClockProj, List.mem_append, scalePauliHam, prependClockPauli, List.mem_map] at ht
  rcases ht with ⟨t0, ht0, rfl⟩ | ⟨t1, ⟨⟨t0, ht0⟩, _, rfl⟩, rfl⟩
  · exact hdisj' t0 ht0
  · simp only [List.map_cons, List.mem_cons, not_or]
    exact ⟨hqq, hdisj' t0 ht0⟩

/-- Lift a `RealGate n`'s Pauli terms to `n + T` qubits (all qubits `< n`). -/
def liftGatePauli (n T : ℕ) (g : RealGate n) : PauliXZHam (n + T) :=
  g.pauliTerms.map (PauliXZTerm.liftOrig (M := T))

lemma liftGatePauli_disjoint (n T : ℕ) (g : RealGate n) (q : Fin (n + T)) (hq : n ≤ q.val) :
    ∀ t ∈ liftGatePauli n T g, q ∉ t.ops.map Prod.fst := by
  intro t ht hmem
  rcases List.mem_map.mp ht with ⟨t0, _, rfl⟩
  simp only [PauliXZTerm.liftOrig, List.map_map] at hmem
  rcases List.mem_map.mp hmem with ⟨qp, _, heq⟩
  have hv := congrArg Fin.val heq
  simp only [Function.comp_apply, origEmb_val] at hv
  omega

/-- Single-step propagation `≤ 6`-local Pauli Hamiltonian for gate `t : Fin T`:
    `H_prop^{(t)} = (1/2) * P_valid_t * (I - X_{n+t} * U_t)`
    where `P_valid_t` enforces `c_{t-1} = 1` (if `t > 0`) and `c_{t+1} = 0` (if `t + 1 < T`)! -/
def fkPropStepPauli (x : RealLocalCircuitInstance) (t : Fin x.T) : PauliXZHam (x.n + x.T) :=
  let qt : Fin (x.n + x.T) := ⟨x.n + t.val, by omega⟩
  let gLifted : PauliXZHam (x.n + x.T) := liftGatePauli x.n x.T (x.gates t)
  have hqt_disj : ∀ term ∈ gLifted, qt ∉ term.ops.map Prod.fst :=
    liftGatePauli_disjoint x.n x.T (x.gates t) qt (by simp [qt])
  -- `base = (1/2) * (I - X_{n+t} * U_t)` (weight ≤ 4!)
  let base : PauliXZHam (x.n + x.T) :=
    ⟨1 / 2, [], by simp⟩ :: scalePauliHam (-(1 / 2)) (prependClockPauli qt PauliXZ.X gLifted hqt_disj)
  have hbase_disj : ∀ q : Fin (x.n + x.T), x.n ≤ q.val → q ≠ qt → ∀ term ∈ base, q ∉ term.ops.map Prod.fst := by
    intro q hq hqne term hterm
    simp only [base, List.mem_cons, scalePauliHam, prependClockPauli, List.mem_map] at hterm
    rcases hterm with rfl | ⟨t1, ⟨⟨t0, ht0⟩, _, rfl⟩, rfl⟩
    · simp
    · simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨hqne, liftGatePauli_disjoint x.n x.T (x.gates t) q hq t0 ht0⟩
  -- Condition on `c_{t-1} = 1` if `0 < t.val`
  let step1 : PauliXZHam (x.n + x.T) :=
    if h0 : 0 < t.val then
      let qprev : Fin (x.n + x.T) := ⟨x.n + t.val - 1, by omega⟩
      mulClockProj qprev true base (hbase_disj qprev (by simp [qprev]; omega) (by
        intro h; have := congrArg Fin.val h; simp [qprev, qt] at this; omega))
    else base
  -- Condition on `c_{t+1} = 0` if `t.val + 1 < x.T`
  if h1 : t.val + 1 < x.T then
    let qnext : Fin (x.n + x.T) := ⟨x.n + t.val + 1, by omega⟩
    have hqn_disj : ∀ term ∈ step1, qnext ∉ term.ops.map Prod.fst := by
      dsimp only [step1]
      split_ifs with h0
      · exact mulClockProj_disjoint _ qnext (by
          intro h; have := congrArg Fin.val h; simp [qnext] at this; omega) true base _
          (hbase_disj qnext (by simp [qnext]; omega) (by
            intro h; have := congrArg Fin.val h; simp [qnext, qt] at this))
      · exact hbase_disj qnext (by simp [qnext]; omega) (by
          intro h; have := congrArg Fin.val h; simp [qnext, qt] at this)
    mulClockProj qnext false step1 hqn_disj
  else step1

lemma fkPropStepPauli_ops_le (x : RealLocalCircuitInstance) (t : Fin x.T) :
    ∀ term ∈ fkPropStepPauli x t, term.ops.length ≤ 6 := by
  unfold fkPropStepPauli
  dsimp only
  intro term hterm
  have hbase4 : ∀ tm ∈ (⟨1 / 2, [], by simp⟩ :: scalePauliHam (-(1 / 2))
      (prependClockPauli ⟨x.n + t.val, by omega⟩ PauliXZ.X (liftGatePauli x.n x.T (x.gates t))
        (liftGatePauli_disjoint x.n x.T (x.gates t) ⟨x.n + t.val, by omega⟩ (by simp)))),
      tm.ops.length ≤ 4 := by
    intro tm htm
    simp only [List.mem_cons, scalePauliHam, prependClockPauli, List.mem_map] at htm
    rcases htm with rfl | ⟨t1, ⟨⟨t0, ht0⟩, _, rfl⟩, rfl⟩
    · simp
    · rcases List.mem_map.mp ht0 with ⟨g0, hg0, rfl⟩
      simp only [List.length_cons, PauliXZTerm.liftOrig, List.length_map]
      have := (x.gates t).pauliTerms_ops_le g0 hg0
      omega
  split_ifs at hterm with h1 h0 h0
  · refine mulClockProj_ops_le _ false _ _ (fun tm htm => mulClockProj_ops_le _ true _ _ hbase4 tm htm) term hterm
  · refine le_trans (mulClockProj_ops_le _ false _ _ hbase4 term hterm) (by omega)
  · refine le_trans (mulClockProj_ops_le _ true _ _ hbase4 term hterm) (by omega)
  · exact le_trans (hbase4 term hterm) (by omega)

lemma fkPropStepPauli_length_le (x : RealLocalCircuitInstance) (t : Fin x.T) :
    (fkPropStepPauli x t).length ≤ 36 := by
  unfold fkPropStepPauli; dsimp only
  have hbase_le : (⟨1 / 2, [], by simp⟩ :: scalePauliHam (-(1 / 2))
      (prependClockPauli ⟨x.n + t.val, by omega⟩ PauliXZ.X (liftGatePauli x.n x.T (x.gates t))
        (liftGatePauli_disjoint x.n x.T (x.gates t) ⟨x.n + t.val, by omega⟩ (by simp)))).length ≤ 9 := by
    simp only [List.length_cons, scalePauliHam, prependClockPauli, liftGatePauli,
      List.length_map, List.length_attach]
    have := (x.gates t).pauliTerms_length_le
    omega
  split_ifs with h1 h0 h0
  · rw [mulClockProj_length, mulClockProj_length]; omega
  · rw [mulClockProj_length]; omega
  · rw [mulClockProj_length]; omega
  · omega

/-- Complete `≤ 6`-local pure `{I, X, Z}` unary-clock Feynman–Kitaev Hamiltonian `H_FK_pauli`
    (WITHOUT `Δ • H_clock`, which is added in `realLocalCircuit_to_pauli6`). -/
def fkLocalPauliHam (x : RealLocalCircuitInstance) : PauliXZHam (x.n + x.T) :=
  -- 1. Input ancilla penalty `|0⟩⟨0|_{n} * ∑_{a ∈ anc} |1⟩⟨1|_a` (2-local!)
  let q0 : Fin (x.n + x.T) := ⟨x.n, by have := x.hT; omega⟩
  let hIn : PauliXZHam (x.n + x.T) :=
    x.anc.flatMap fun a =>
      let qa : Fin (x.n + x.T) := origEmb x.n x.T a
      have hne : q0 ≠ qa := fun h => by have := congrArg Fin.val h; simp [q0, qa] at this; omega
      [ ⟨1 / 4, [], by simp⟩,
        ⟨1 / 4, [(q0, PauliXZ.Z)], by simp⟩,
        ⟨-(1 / 4), [(qa, PauliXZ.Z)], by simp⟩,
        ⟨-(1 / 4), [(q0, PauliXZ.Z), (qa, PauliXZ.Z)], by simp [hne]⟩ ]
  -- 2. Output rejection penalty `|1⟩⟨1|_{n+T-1} * |1⟩⟨1|_{out}` (2-local!)
  let qLast : Fin (x.n + x.T) := ⟨x.n + x.T - 1, by have := x.hT; omega⟩
  let qOut : Fin (x.n + x.T) := origEmb x.n x.T x.out
  have hneOut : qLast ≠ qOut := fun h => by
    have := congrArg Fin.val h; simp [qLast, qOut] at this; have := x.hT; omega
  let hOut : PauliXZHam (x.n + x.T) :=
    [ ⟨1 / 4, [], by simp⟩,
      ⟨-(1 / 4), [(qLast, PauliXZ.Z)], by simp⟩,
      ⟨-(1 / 4), [(qOut, PauliXZ.Z)], by simp⟩,
      ⟨1 / 4, [(qLast, PauliXZ.Z), (qOut, PauliXZ.Z)], by simp [hneOut]⟩ ]
  -- 3. Propagation terms `∑_{t : Fin T} H_prop^{(t)}` (≤ 6-local!)
  let hProp : PauliXZHam (x.n + x.T) := (List.finRange x.T).flatMap (fkPropStepPauli x)
  hIn ++ hOut ++ hProp

lemma fkLocalPauliHam_ops_le (x : RealLocalCircuitInstance) :
    ∀ term ∈ fkLocalPauliHam x, term.ops.length ≤ 6 := by
  intro term hterm
  unfold fkLocalPauliHam at hterm
  dsimp only at hterm
  simp only [List.mem_append] at hterm
  rcases hterm with (h1 | h2) | h3
  · rcases List.mem_flatMap.mp h1 with ⟨a, _, ha⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl | rfl <;> simp
  · rcases List.mem_flatMap.mp h3 with ⟨t, _, ht⟩
    exact fkPropStepPauli_ops_le x t term ht

lemma fkLocalPauliHam_length_le (x : RealLocalCircuitInstance) :
    (fkLocalPauliHam x).length ≤ 4 * x.n + 36 * x.T + 4 := by
  unfold fkLocalPauliHam; dsimp only
  simp only [List.length_append]
  have hanc_le : x.anc.length ≤ x.n := by
    have h1 := x.anc_nodup.length_le_card
    simpa using h1
  have hin : (x.anc.flatMap fun a =>
      let q0 : Fin (x.n + x.T) := ⟨x.n, by have := x.hT; omega⟩
      let qa : Fin (x.n + x.T) := origEmb x.n x.T a
      have hne : q0 ≠ qa := fun h => by have := congrArg Fin.val h; simp [q0, qa] at this; omega
      ([ ⟨1 / 4, [], by simp⟩, ⟨1 / 4, [(q0, PauliXZ.Z)], by simp⟩,
        ⟨-(1 / 4), [(qa, PauliXZ.Z)], by simp⟩,
        ⟨-(1 / 4), [(q0, PauliXZ.Z), (qa, PauliXZ.Z)], by simp [hne]⟩ ] : PauliXZHam (x.n + x.T))).length ≤ 4 * x.n := by
    have hflat : ∀ (l : List (Fin x.n)) (f : Fin x.n → PauliXZHam (x.n + x.T)),
        (∀ a, (f a).length = 4) → (l.flatMap f).length = 4 * l.length := by
      intro l f hf; induction l with
      | nil => simp
      | cons a tl ih => simp [List.flatMap_cons, hf a, ih]; omega
    rw [hflat x.anc _ (fun _ => rfl)]; omega
  have hprop : ((List.finRange x.T).flatMap (fkPropStepPauli x)).length ≤ 36 * x.T := by
    have hflat : ∀ (l : List (Fin x.T)),
        (l.flatMap (fkPropStepPauli x)).length ≤ 36 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons t tl ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have := fkPropStepPauli_length_le x t; omega
    simpa using hflat (List.finRange x.T)
  have hout : (4 : ℕ) = 4 := rfl
  simp only [List.length_cons, List.length_nil] at *
  omega

/-- Flatten a history-space vector `Φ : Fin (T + 1) → Fin (2^n) → ℂ` to `Fin ((T + 1) * 2^n) → ℂ`. -/
def flattenHist {n T : ℕ} (Φ : Fin (T + 1) → Fin (2 ^ n) → ℂ) : Fin ((T + 1) * 2 ^ n) → ℂ :=
  fun idx => Φ ⟨idx.val / 2 ^ n, Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩
               ⟨idx.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩

/-- Unflatten `v : Fin ((T + 1) * 2^n) → ℂ` back to `Fin (T + 1) → Fin (2^n) → ℂ`. -/
def unflattenHist {n T : ℕ} (v : Fin ((T + 1) * 2 ^ n) → ℂ) : Fin (T + 1) → Fin (2 ^ n) → ℂ :=
  fun t d => v ⟨t.val * 2 ^ n + d.val, by
    calc t.val * 2 ^ n + d.val < t.val * 2 ^ n + 2 ^ n := by omega
      _ = (t.val + 1) * 2 ^ n := by ring
      _ ≤ (T + 1) * 2 ^ n := Nat.mul_le_mul_right _ (by omega)⟩

lemma flatten_unflatten {n T : ℕ} (v : Fin ((T + 1) * 2 ^ n) → ℂ) :
    flattenHist (unflattenHist v) = v := by
  ext idx; unfold flattenHist unflattenHist
  congr 1; apply Fin.ext; dsimp only
  have := Nat.div_add_mod idx.val (2 ^ n)
  linarith

lemma unflatten_flatten {n T : ℕ} (Φ : Fin (T + 1) → Fin (2 ^ n) → ℂ) :
    unflattenHist (flattenHist Φ) = Φ := by
  ext t d; unfold unflattenHist flattenHist
  have hdiv : (t.val * 2 ^ n + d.val) / 2 ^ n = t.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt d.isLt, zero_add]
  have hmod : (t.val * 2 ^ n + d.val) % 2 ^ n = d.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt d.isLt]
  simp only [hdiv, hmod]

lemma vNormSq_flattenHist {n T : ℕ} (Φ : Fin (T + 1) → Fin (2 ^ n) → ℂ) :
    vNormSq (flattenHist Φ) = fkNormSq Φ := by
  unfold vNormSq fkNormSq vNormSq
  let e : Fin (T + 1) × Fin (2 ^ n) ≃ Fin ((T + 1) * 2 ^ n) :=
    { toFun := fun ⟨t, d⟩ => ⟨t.val * 2 ^ n + d.val, by
        calc t.val * 2 ^ n + d.val < t.val * 2 ^ n + 2 ^ n := by omega
          _ = (t.val + 1) * 2 ^ n := by ring
          _ ≤ (T + 1) * 2 ^ n := Nat.mul_le_mul_right _ (by omega)⟩
      invFun := fun idx =>
        (⟨idx.val / 2 ^ n, Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩,
         ⟨idx.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩)
      left_inv := fun ⟨t, d⟩ => by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only
        · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt d.isLt, zero_add]
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt d.isLt]
      right_inv := fun idx => by
        apply Fin.ext; dsimp only; have := Nat.div_add_mod idx.val (2 ^ n); linarith }
  rw [← Fintype.sum_equiv e (fun p => Complex.normSq (Φ p.1 p.2)) (fun idx => Complex.normSq (flattenHist Φ idx))]
  · rw [Fintype.sum_prod_type]
  · intro ⟨t, d⟩
    simp only [e, Equiv.coe_fn_mk, flattenHist]
    have hdiv : (t.val * 2 ^ n + d.val) / 2 ^ n = t.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt d.isLt, zero_add]
    have hmod : (t.val * 2 ^ n + d.val) % 2 ^ n = d.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt d.isLt]
    simp only [hdiv, hmod]

/-- **EXACT QUADRATIC-FORM IDENTITY ON THE VALID UNARY-CLOCK SUBSPACE**:
    For EVERY `x : RealLocalCircuitInstance` and EVERY flattened history state `v : Fin ((T+1) * 2^n) → ℂ`,
    the Rayleigh quotient of `(clockEnc x.n x.T)ᴴ * pauliXZHamMat (fkLocalPauliHam x) * clockEnc x.n x.T`
    at `v` EQUALS `x.fkLocalEnergy (unflattenHist v)`! -/
theorem clockEnc_fkLocalPauliHam_rayleigh (x : RealLocalCircuitInstance)
    (v : Fin ((x.T + 1) * 2 ^ x.n) → ℂ) :
    QMC.Reduction.rayleigh
      ((clockEnc x.n x.T)ᴴ * pauliXZHamMat (fkLocalPauliHam x) * clockEnc x.n x.T) v =
    x.fkLocalEnergy (unflattenHist v) := by
  set W := clockEnc x.n x.T
  set ψ : Fin (2 ^ (x.n + x.T)) → ℂ := W *ᵥ v
  set Φ := unflattenHist v
  -- Exact value of `ψ r`: `Φ t d` if `r = d + 2^n * (2^t - 1)`, else `0`!
  have hψ_at : ∀ (t : Fin (x.T + 1)) (d : Fin (2 ^ x.n)),
      ψ ⟨d.val + 2 ^ x.n * (2 ^ t.val - 1), by
        have h := unary_code_lt x.n x.T ⟨t.val * 2 ^ x.n + d.val, by
          calc t.val * 2 ^ x.n + d.val < t.val * 2 ^ x.n + 2 ^ x.n := by omega
            _ = (t.val + 1) * 2 ^ x.n := by ring
            _ ≤ (x.T + 1) * 2 ^ x.n := Nat.mul_le_mul_right _ (by omega)⟩
        have hdiv : (t.val * 2 ^ x.n + d.val) / 2 ^ x.n = t.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos x.n), Nat.div_eq_of_lt d.isLt, zero_add]
        have hmod : (t.val * 2 ^ x.n + d.val) % 2 ^ x.n = d.val := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt d.isLt]
        simpa [hdiv, hmod] using h⟩ = Φ t d := by
    intro t d
    let c0 : Fin ((x.T + 1) * 2 ^ x.n) := ⟨t.val * 2 ^ x.n + d.val, by
      calc t.val * 2 ^ x.n + d.val < t.val * 2 ^ x.n + 2 ^ x.n := by omega
        _ = (t.val + 1) * 2 ^ x.n := by ring
        _ ≤ (x.T + 1) * 2 ^ x.n := Nat.mul_le_mul_right _ (by omega)⟩
    have hc0_div : c0.val / 2 ^ x.n = t.val := by
      dsimp only [c0]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos x.n), Nat.div_eq_of_lt d.isLt, zero_add]
    have hc0_mod : c0.val % 2 ^ x.n = d.val := by
      dsimp only [c0]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt d.isLt]
    dsimp only [ψ, W]
    rw [mulVec, dotProduct, Finset.sum_eq_single c0]
    · simp only [clockEnc, Matrix.of_apply, hc0_div, hc0_mod, ↓reduceIte, one_mul]; rfl
    · intro c _ hc
      have hne : d.val + 2 ^ x.n * (2 ^ t.val - 1) ≠
          (c.val % 2 ^ x.n) + 2 ^ x.n * (2 ^ (c.val / 2 ^ x.n) - 1) := fun h => by
        apply hc; apply unary_code_inj x.n x.T
        rw [hc0_div, hc0_mod]; exact h.symm
      simp [clockEnc, hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hψ_zero : ∀ r : Fin (2 ^ (x.n + x.T)),
      (∀ t : Fin (x.T + 1), r.val / 2 ^ x.n ≠ 2 ^ t.val - 1) → ψ r = 0 := by
    intro r hnot
    dsimp only [ψ, W]
    rw [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hne : r.val ≠ (c.val % 2 ^ x.n) + 2 ^ x.n * (2 ^ (c.val / 2 ^ x.n) - 1) := fun h => by
      have ht : c.val / 2 ^ x.n < x.T + 1 :=
        Nat.div_lt_of_lt_mul (by have := c.isLt; nlinarith)
      have hdiv : r.val / 2 ^ x.n = 2 ^ (c.val / 2 ^ x.n) - 1 := by
        rw [h, Nat.add_mul_div_left _ _ (Nat.two_pow_pos x.n),
            Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos x.n)), zero_add]
      exact hnot ⟨c.val / 2 ^ x.n, ht⟩ hdiv
    simp [clockEnc, hne]
  -- Helper: `rayleigh (Wᴴ * M * W) v = (star ψ ⬝ᵥ (M *ᵥ ψ)).re`!
  have hray_W : ∀ M : Matrix (Fin (2 ^ (x.n + x.T))) (Fin (2 ^ (x.n + x.T))) ℂ,
      QMC.Reduction.rayleigh (Wᴴ * M * W) v = (star ψ ⬝ᵥ (M *ᵥ ψ)).re := fun M => by
    unfold QMC.Reduction.rayleigh
    have h1 : star v ⬝ᵥ ((Wᴴ * M * W) *ᵥ v) = star ψ ⬝ᵥ (M *ᵥ ψ) := by
      calc star v ⬝ᵥ ((Wᴴ * M * W) *ᵥ v)
          = star v ⬝ᵥ (Wᴴ *ᵥ (M *ᵥ ψ)) := by dsimp [ψ]; rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
        _ = (star v ᵥ* Wᴴ) ⬝ᵥ (M *ᵥ ψ) := dotProduct_mulVec _ _ _
        _ = star ψ ⬝ᵥ (M *ᵥ ψ) := by
              congr 1; ext j
              simp only [ψ, Pi.star_apply, vecMul, mulVec, dotProduct, conjTranspose_apply,
                star_sum, star_mul']
              exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [h1]
  rw [hray_W]
  -- Split `fkLocalPauliHam x` into `hIn + hOut + hProp`!
  unfold fkLocalPauliHam
  dsimp only
  have happ : ∀ L₁ L₂ : PauliXZHam (x.n + x.T),
      pauliXZHamMat (L₁ ++ L₂) = pauliXZHamMat L₁ + pauliXZHamMat L₂ :=
    fun L₁ L₂ => by simp [pauliXZHamMat, List.map_append, List.sum_append]
  rw [happ, happ, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
      Complex.add_re, Complex.add_re]
  unfold RealLocalCircuitInstance.fkLocalEnergy fkTotalEnergy
  -- Helper: reindex a sum over `Fin (2 ^ (x.n + x.T))` where terms vanish off `im(W)` as `∑ t, ∑ d`!
  let codeIdx : Fin (x.T + 1) → Fin (2 ^ x.n) → Fin (2 ^ (x.n + x.T)) := fun t d =>
    ⟨d.val + 2 ^ x.n * (2 ^ t.val - 1), by
      have h := unary_code_lt x.n x.T ⟨t.val * 2 ^ x.n + d.val, by
        calc t.val * 2 ^ x.n + d.val < t.val * 2 ^ x.n + 2 ^ x.n := by omega
          _ = (t.val + 1) * 2 ^ x.n := by ring
          _ ≤ (x.T + 1) * 2 ^ x.n := Nat.mul_le_mul_right _ (by omega)⟩
      have hdiv : (t.val * 2 ^ x.n + d.val) / 2 ^ x.n = t.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos x.n), Nat.div_eq_of_lt d.isLt, zero_add]
      have hmod : (t.val * 2 ^ x.n + d.val) % 2 ^ x.n = d.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt d.isLt]
      simpa [hdiv, hmod] using h⟩
  have hcode_bit : ∀ (t : Fin (x.T + 1)) (d : Fin (2 ^ x.n)) (k : ℕ),
      (codeIdx t d).val.testBit (x.n + k) = decide (k < t.val) := by
    intro t d k
    have h1 : (codeIdx t d).val / 2 ^ x.n = 2 ^ t.val - 1 := by
      dsimp only [codeIdx]
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos x.n), Nat.div_eq_of_lt d.isLt, zero_add]
    have h2 : (codeIdx t d).val.testBit (x.n + k) = ((codeIdx t d).val / 2 ^ x.n).testBit k := by
      rw [Nat.testBit_div_two_pow, show x.n + k = k + x.n from Nat.add_comm _ _]
    rw [h2, h1, testBit_two_pow_sub_one]
  have hcode_data_bit : ∀ (t : Fin (x.T + 1)) (d : Fin (2 ^ x.n)) (q : Fin x.n),
      (codeIdx t d).val.testBit q.val = d.val.testBit q.val := by
    intro t d q
    dsimp only [codeIdx]
    have h1 : (d.val + 2 ^ x.n * (2 ^ t.val - 1)) % 2 ^ x.n = d.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]
    have h2 := congrArg (fun m => m.testBit q.val) h1
    rw [Nat.testBit_mod_two_pow] at h2
    simpa [q.isLt] using h2
  have hsum_valid : ∀ (f : Fin (2 ^ (x.n + x.T)) → ℝ),
      (∀ r, (∀ t : Fin (x.T + 1), r.val / 2 ^ x.n ≠ 2 ^ t.val - 1) → f r = 0) →
      ∑ r : Fin (2 ^ (x.n + x.T)), f r = ∑ t : Fin (x.T + 1), ∑ d : Fin (2 ^ x.n), f (codeIdx t d) := by
    intro f hf0
    let img : Finset (Fin (2 ^ (x.n + x.T))) :=
      (Finset.univ : Finset (Fin (x.T + 1) × Fin (2 ^ x.n))).image fun p => codeIdx p.1 p.2
    have h1 : ∑ r : Fin (2 ^ (x.n + x.T)), f r = ∑ r ∈ img, f r := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
      refine hf0 r fun t ht => hr ?_
      refine Finset.mem_image.mpr ⟨(t, ⟨r.val % 2 ^ x.n, Nat.mod_lt _ (Nat.two_pow_pos x.n)⟩),
        Finset.mem_univ _, ?_⟩
      apply Fin.ext; dsimp only [codeIdx]
      have := Nat.div_add_mod r.val (2 ^ x.n); rw [ht] at this; omega
    rw [h1, Finset.sum_image]
    · rw [Fintype.sum_prod_type]
    · intro ⟨t1, d1⟩ _ ⟨t2, d2⟩ _ heq
      have hv := congrArg Fin.val heq
      dsimp only [codeIdx] at hv
      have hd : d1.val = d2.val := by
        have hm := congrArg (· % 2 ^ x.n) hv
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt d1.isLt, Nat.mod_eq_of_lt d2.isLt] at hm
        exact hm
      have hpow : 2 ^ t1.val = 2 ^ t2.val := by
        have hmul : 2 ^ x.n * (2 ^ t1.val - 1) = 2 ^ x.n * (2 ^ t2.val - 1) := by omega
        have hsub := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos x.n) hmul
        have hp1 : 1 ≤ 2 ^ t1.val := Nat.one_le_two_pow
        have hp2 : 1 ≤ 2 ^ t2.val := Nat.one_le_two_pow
        omega
      exact Prod.ext (Fin.ext (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow)) (Fin.ext hd)
  -- Helper for 2-local `|bit0⟩⟨bit0|_{q0} * |bit1⟩⟨bit1|_{q1}` matrix entries!
  have hproj2_entry : ∀ (q0 q1 : Fin (x.n + x.T)) (hne : q0 ≠ q1) (b0 b1 : Bool)
      (r c : Fin (2 ^ (x.n + x.T))),
      pauliXZHamMat
        [ ⟨1 / 4, [], by simp⟩,
          ⟨if b0 then -(1 / 4) else 1 / 4, [(q0, PauliXZ.Z)], by simp⟩,
          ⟨if b1 then -(1 / 4) else 1 / 4, [(q1, PauliXZ.Z)], by simp⟩,
          ⟨if b0 = b1 then 1 / 4 else -(1 / 4), [(q0, PauliXZ.Z), (q1, PauliXZ.Z)], by simp [hne]⟩ ] r c =
      if r = c ∧ r.val.testBit q0.val = b0 ∧ r.val.testBit q1.val = b1 then 1 else 0 := by
    intro q0 q1 hne b0 b1 r c
    simp only [pauliXZHamMat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      PauliXZTerm.toMatrix, pauliOpsMat, pauliXZMat, Matrix.mul_one, embedOp_singleEmb_matZ2_eq_σZ,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, σZ_mul_σZ_apply]
    by_cases hrc : r = c
    · subst hrc
      simp only [↓reduceIte, true_and, σZ, Matrix.diagonal_apply]
      cases b0 <;> cases b1 <;> cases h0 : r.val.testBit q0.val <;> cases h1 : r.val.testBit q1.val <;>
        simp [h0, h1] <;> norm_num
    · simp [hrc, σZ]
  -- 1. Evaluate `hIn` term!
  have hIn_eq : (star ψ ⬝ᵥ (pauliXZHamMat (x.anc.flatMap fun a =>
      let q0 : Fin (x.n + x.T) := ⟨x.n, by have := x.hT; omega⟩
      let qa : Fin (x.n + x.T) := origEmb x.n x.T a
      have hne : q0 ≠ qa := fun h => by have := congrArg Fin.val h; simp [q0, qa] at this; omega
      [ ⟨1 / 4, [], by simp⟩, ⟨1 / 4, [(q0, PauliXZ.Z)], by simp⟩,
        ⟨-(1 / 4), [(qa, PauliXZ.Z)], by simp⟩,
        ⟨-(1 / 4), [(q0, PauliXZ.Z), (qa, PauliXZ.Z)], by simp [hne]⟩ ]) *ᵥ ψ)).re =
      (star (Φ 0) ⬝ᵥ (localAncPenalty x.anc *ᵥ Φ 0)).re := by
    let mkIn : Fin x.n → PauliXZHam (x.n + x.T) := fun a =>
      let q0 : Fin (x.n + x.T) := ⟨x.n, by have := x.hT; omega⟩
      let qa : Fin (x.n + x.T) := origEmb x.n x.T a
      have hne : q0 ≠ qa := fun h => by have := congrArg Fin.val h; simp [q0, qa] at this; omega
      [ ⟨1 / 4, [], by simp⟩, ⟨1 / 4, [(q0, PauliXZ.Z)], by simp⟩,
        ⟨-(1 / 4), [(qa, PauliXZ.Z)], by simp⟩,
        ⟨-(1 / 4), [(q0, PauliXZ.Z), (qa, PauliXZ.Z)], by simp [hne]⟩ ]
    have hdiag : ∀ r c : Fin (2 ^ (x.n + x.T)),
        pauliXZHamMat (x.anc.flatMap mkIn) r c =
        if r = c ∧ r.val.testBit x.n = false then
          ((x.anc.filter fun a => r.val.testBit a.val).length : ℂ) else 0 := by
      intro r c
      have hgen : ∀ l : List (Fin x.n),
          pauliXZHamMat (l.flatMap mkIn) r c =
          if r = c ∧ r.val.testBit x.n = false then
            ((l.filter fun a => r.val.testBit a.val).length : ℂ) else 0 := by
        intro l; induction l with
        | nil => simp [pauliXZHamMat]
        | cons a tl ih =>
            have hstep : pauliXZHamMat ((a :: tl).flatMap mkIn) r c =
                pauliXZHamMat (mkIn a) r c + pauliXZHamMat (tl.flatMap mkIn) r c := by
              simp [pauliXZHamMat, List.flatMap_cons, List.map_append, List.sum_append]
            rw [hstep, ih, List.filter_cons]
            have ha := hproj2_entry ⟨x.n, by have := x.hT; omega⟩ (origEmb x.n x.T a)
              (fun h => by have := congrArg Fin.val h; simp at this; omega) false true r c
            simp only [Bool.false_eq_true, ↓reduceIte, origEmb_val] at ha
            change pauliXZHamMat _ r c + _ = _
            rw [ha]
            by_cases hcond : r = c ∧ r.val.testBit x.n = false
            · rcases hcond with ⟨rfl, h0⟩
              by_cases hta : r.val.testBit a.val = true <;> simp [h0, hta, add_comm]
            · have hnot : ¬(r = c ∧ r.val.testBit x.n = false ∧ r.val.testBit a.val = true) :=
                fun h => hcond ⟨h.1, h.2.1⟩
              simp [hcond, hnot]
      exact hgen x.anc
    have hL : (star ψ ⬝ᵥ (pauliXZHamMat (x.anc.flatMap mkIn) *ᵥ ψ)).re =
        ∑ r : Fin (2 ^ (x.n + x.T)),
          (if r.val.testBit x.n = false then ((x.anc.filter fun a => r.val.testBit a.val).length : ℝ) else 0) *
            Complex.normSq (ψ r) := by
      have hmv : ∀ r, (pauliXZHamMat (x.anc.flatMap mkIn) *ᵥ ψ) r =
          (if r.val.testBit x.n = false then ((x.anc.filter fun a => r.val.testBit a.val).length : ℂ) else 0) * ψ r := fun r => by
        rw [mulVec, dotProduct, Finset.sum_eq_single r, hdiag]
        · simp
        · intro k _ hk; rw [hdiag]; simp [Ne.symm hk]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp only [dotProduct, hmv, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs
      · rw [RCLike.star_def, ← mul_assoc, mul_comm (starRingEnd ℂ (ψ r)), mul_assoc]
        simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
          Complex.conj_re, Complex.conj_im, Complex.normSq_apply]; ring
      · simp
    rw [hL, hsum_valid _ (fun r hr => by rw [hψ_zero r hr, map_zero, mul_zero])]
    rw [Finset.sum_eq_single (0 : Fin (x.T + 1))]
    · have hR : (star (Φ 0) ⬝ᵥ (localAncPenalty x.anc *ᵥ Φ 0)).re =
          ∑ d : Fin (2 ^ x.n), ((x.anc.filter fun a => d.val.testBit a.val).length : ℝ) * Complex.normSq (Φ 0 d) := by
        have hmv : ∀ d, (localAncPenalty x.anc *ᵥ Φ 0) d =
            ((x.anc.filter fun a => d.val.testBit a.val).length : ℂ) * Φ 0 d := fun d => by
          rw [mulVec, dotProduct, Finset.sum_eq_single d, localAncPenalty_apply]
          · simp
          · intro k _ hk; rw [localAncPenalty_apply]; simp [Ne.symm hk]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        simp only [dotProduct, hmv, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [RCLike.star_def, ← mul_assoc, mul_comm (starRingEnd ℂ (Φ 0 d)), mul_assoc]
        simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
          Complex.conj_re, Complex.conj_im, Complex.normSq_apply]; ring
      rw [hR]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hb0 : (codeIdx 0 d).val.testBit x.n = false := by
        simpa using hcode_bit 0 d 0
      have hfilt : (x.anc.filter fun a => (codeIdx 0 d).val.testBit a.val) =
          (x.anc.filter fun a => d.val.testBit a.val) :=
        List.filter_congr fun a _ => by rw [hcode_data_bit 0 d a]
      rw [hb0, if_pos rfl, hfilt, hψ_at 0 d]
    · intro t _ ht
      refine Finset.sum_eq_zero fun d _ => ?_
      have hb1 : (codeIdx t d).val.testBit x.n = true := by
        have hpos : 0 < t.val := Nat.pos_of_ne_zero (fun h => ht (Fin.ext h))
        simpa [hpos] using hcode_bit t d 0
      simp [hb1]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  -- 2. Evaluate `hOut` term!
  have hOut_eq : (star ψ ⬝ᵥ (pauliXZHamMat
      [ ⟨1 / 4, [], by simp⟩,
        ⟨-(1 / 4), [(⟨x.n + x.T - 1, by have := x.hT; omega⟩, PauliXZ.Z)], by simp⟩,
        ⟨-(1 / 4), [(origEmb x.n x.T x.out, PauliXZ.Z)], by simp⟩,
        ⟨1 / 4, [(⟨x.n + x.T - 1, by have := x.hT; omega⟩, PauliXZ.Z), (origEmb x.n x.T x.out, PauliXZ.Z)],
          by simp [show (⟨x.n + x.T - 1, by have := x.hT; omega⟩ : Fin (x.n + x.T)) ≠ origEmb x.n x.T x.out from
            fun h => by have := congrArg Fin.val h; simp at this; have := x.hT; omega]⟩ ] *ᵥ ψ)).re =
      (star (Φ ⟨x.T, by omega⟩) ⬝ᵥ (outProjector x.out *ᵥ Φ ⟨x.T, by omega⟩)).re := by
    let hOutList : PauliXZHam (x.n + x.T) :=
      [ ⟨1 / 4, [], by simp⟩,
        ⟨-(1 / 4), [(⟨x.n + x.T - 1, by have := x.hT; omega⟩, PauliXZ.Z)], by simp⟩,
        ⟨-(1 / 4), [(origEmb x.n x.T x.out, PauliXZ.Z)], by simp⟩,
        ⟨1 / 4, [(⟨x.n + x.T - 1, by have := x.hT; omega⟩, PauliXZ.Z), (origEmb x.n x.T x.out, PauliXZ.Z)],
          by simp [show (⟨x.n + x.T - 1, by have := x.hT; omega⟩ : Fin (x.n + x.T)) ≠ origEmb x.n x.T x.out from
            fun h => by have := congrArg Fin.val h; simp at this; have := x.hT; omega]⟩ ]
    have hdiag : ∀ r c, pauliXZHamMat hOutList r c =
        if r = c ∧ r.val.testBit (x.n + x.T - 1) = true ∧ r.val.testBit x.out.val = true then 1 else 0 := by
      intro r c
      have h1 := hproj2_entry ⟨x.n + x.T - 1, by have := x.hT; omega⟩ (origEmb x.n x.T x.out)
        (fun h => by have := congrArg Fin.val h; simp at this; have := x.hT; omega) true true r c
      simp only [↓reduceIte, origEmb_val] at h1
      dsimp only [hOutList]
      rw [h1]
      by_cases h : r = c ∧ r.val.testBit (x.n + x.T - 1) = true ∧ r.val.testBit x.out.val = true <;> simp [h]
    have hL : (star ψ ⬝ᵥ (pauliXZHamMat hOutList *ᵥ ψ)).re =
        ∑ r : Fin (2 ^ (x.n + x.T)),
          (if r.val.testBit (x.n + x.T - 1) = true ∧ r.val.testBit x.out.val = true then (1 : ℝ) else 0) *
            Complex.normSq (ψ r) := by
      have hmv : ∀ r, (pauliXZHamMat hOutList *ᵥ ψ) r =
          (if r.val.testBit (x.n + x.T - 1) = true ∧ r.val.testBit x.out.val = true then (1 : ℂ) else 0) * ψ r := fun r => by
        rw [mulVec, dotProduct, Finset.sum_eq_single r, hdiag]
        · simp
        · intro k _ hk; rw [hdiag]; simp [Ne.symm hk]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp only [dotProduct, hmv, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp [RCLike.star_def, Complex.mul_re, Complex.normSq_apply] <;> ring
    rw [hL, hsum_valid _ (fun r hr => by rw [hψ_zero r hr, map_zero, mul_zero])]
    rw [Finset.sum_eq_single (⟨x.T, by omega⟩ : Fin (x.T + 1))]
    · have hR : (star (Φ ⟨x.T, by omega⟩) ⬝ᵥ (outProjector x.out *ᵥ Φ ⟨x.T, by omega⟩)).re =
          ∑ d : Fin (2 ^ x.n),
            (if d.val.testBit x.out.val = true then (1 : ℝ) else 0) * Complex.normSq (Φ ⟨x.T, by omega⟩ d) := by
        have hmv : ∀ d, (outProjector x.out *ᵥ Φ ⟨x.T, by omega⟩) d =
            (if d.val.testBit x.out.val = true then (1 : ℂ) else 0) * Φ ⟨x.T, by omega⟩ d := fun d => by
          rw [mulVec, dotProduct, Finset.sum_eq_single d]
          · simp [outProjector, embedOp_singleEmb_matP1_apply]
          · intro k _ hk; simp [outProjector, embedOp_singleEmb_matP1_apply, Ne.symm hk]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        simp only [dotProduct, hmv, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        split_ifs <;> simp [RCLike.star_def, Complex.mul_re, Complex.normSq_apply] <;> ring
      rw [hR]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hlast : (codeIdx ⟨x.T, by omega⟩ d).val.testBit (x.n + x.T - 1) = true := by
        have heq : x.n + x.T - 1 = x.n + (x.T - 1) := by have := x.hT; omega
        rw [heq, hcode_bit ⟨x.T, by omega⟩ d (x.T - 1)]
        have : x.T - 1 < x.T := by have := x.hT; omega
        simp [this]
      rw [hlast, hcode_data_bit ⟨x.T, by omega⟩ d x.out, hψ_at ⟨x.T, by omega⟩ d]
      simp
    · intro t _ ht
      refine Finset.sum_eq_zero fun d _ => ?_
      have hlast : (codeIdx t d).val.testBit (x.n + x.T - 1) = false := by
        have heq : x.n + x.T - 1 = x.n + (x.T - 1) := by have := x.hT; omega
        rw [heq, hcode_bit t d (x.T - 1)]
        have hlt : t.val < x.T := by have := t.isLt; have hne : t.val ≠ x.T := fun h => ht (Fin.ext h); omega
        have : ¬(x.T - 1 < t.val) := by omega
        simp [this]
      simp [hlast]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  -- 3. Evaluate `hProp` term!
  have hProp_eq : (star ψ ⬝ᵥ (pauliXZHamMat ((List.finRange x.T).flatMap (fkPropStepPauli x)) *ᵥ ψ)).re =
      fkPropEnergy (fun t => (x.gates t).mat) Φ := by
    have hflat : pauliXZHamMat ((List.finRange x.T).flatMap (fkPropStepPauli x)) =
        ∑ t : Fin x.T, pauliXZHamMat (fkPropStepPauli x t) := by
      have h1 : ∀ l : List (Fin x.T),
          pauliXZHamMat (l.flatMap (fkPropStepPauli x)) =
            (l.map fun t => pauliXZHamMat (fkPropStepPauli x t)).sum := by
        intro l; induction l with
        | nil => simp [pauliXZHamMat]
        | cons a tl ih =>
            simp only [List.flatMap_cons, List.map_cons, List.sum_cons, happ, ih]
      rw [h1 (List.finRange x.T), ← List.sum_ofFn]
      congr 1; apply List.ext_getElem (by simp)
      intro i hi _; simp [List.getElem_ofFn]
    rw [hflat]
    have hsum_re : (star ψ ⬝ᵥ ((∑ t : Fin x.T, pauliXZHamMat (fkPropStepPauli x t)) *ᵥ ψ)).re =
        ∑ t : Fin x.T, (star ψ ⬝ᵥ (pauliXZHamMat (fkPropStepPauli x t) *ᵥ ψ)).re := by
      have hgen : ∀ (s : Finset (Fin x.T)) (f : Fin x.T → Matrix (Fin (2 ^ (x.n + x.T))) (Fin (2 ^ (x.n + x.T))) ℂ),
          (star ψ ⬝ᵥ ((∑ t ∈ s, f t) *ᵥ ψ)).re = ∑ t ∈ s, (star ψ ⬝ᵥ (f t *ᵥ ψ)).re := by
        intro s f; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, dotProduct_add, Complex.add_re, ih]
      exact hgen Finset.univ _
    rw [hsum_re]
    unfold fkPropEnergy; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    -- Compute `(star ψ ⬝ᵥ (pauliXZHamMat (fkPropStepPauli x t) *ᵥ ψ)).re = (1/2) ‖Φ_{t+1} - U_t Φ_t‖²`!
    -- Factor `pauliXZHamMat (fkPropStepPauli x t) = P_valid_t * ((1/2) I - (1/2) X_{n+t} * embed(U_t))`!
    let qt : Fin (x.n + x.T) := ⟨x.n + t.val, by omega⟩
    have hlift_mat : pauliXZHamMat (liftGatePauli x.n x.T (x.gates t)) =
        embedOp (origEmb x.n x.T) (x.gates t).mat := by
      unfold liftGatePauli RealGate.mat
      have hgen : ∀ L : PauliXZHam x.n,
          pauliXZHamMat (L.map (PauliXZTerm.liftOrig (M := x.T))) =
            embedOp (origEmb x.n x.T) (pauliXZHamMat L) := by
        intro L; induction L with
        | nil => simp [pauliXZHamMat, embedOp_zero]
        | cons hd tl ih =>
            simp only [pauliXZHamMat, List.map_cons, List.sum_cons, embedOp_add,
              PauliXZTerm.liftOrig_toMatrix] at ih ⊢
            rw [ih]
      exact hgen _
    let P_prev : Matrix (Fin (2 ^ (x.n + x.T))) (Fin (2 ^ (x.n + x.T))) ℂ :=
      if h0 : 0 < t.val then embedOp (singleEmb (x.n + x.T) ⟨x.n + t.val - 1, by omega⟩) matP1 else 1
    let P_next : Matrix (Fin (2 ^ (x.n + x.T))) (Fin (2 ^ (x.n + x.T))) ℂ :=
      if h1 : t.val + 1 < x.T then 1 - embedOp (singleEmb (x.n + x.T) ⟨x.n + t.val + 1, by omega⟩) matP1 else 1
    have hstep_mat : pauliXZHamMat (fkPropStepPauli x t) =
        P_next * (P_prev * (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (x.n + x.T))) (Fin (2 ^ (x.n + x.T))) ℂ) -
          ((1 / 2 : ℝ) : ℂ) • (σX (x.n + x.T) qt * embedOp (origEmb x.n x.T) (x.gates t).mat))) := by
      unfold fkPropStepPauli; dsimp only [P_next, P_prev]
      have hbase_mat : pauliXZHamMat (⟨1 / 2, [], by simp⟩ :: scalePauliHam (-(1 / 2))
          (prependClockPauli qt PauliXZ.X (liftGatePauli x.n x.T (x.gates t))
            (liftGatePauli_disjoint x.n x.T (x.gates t) qt (by simp [qt])))) =
          ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (x.n + x.T))) (Fin (2 ^ (x.n + x.T))) ℂ) -
          ((1 / 2 : ℝ) : ℂ) • (σX (x.n + x.T) qt * embedOp (origEmb x.n x.T) (x.gates t).mat) := by
        simp only [pauliXZHamMat, List.map_cons, List.sum_cons, PauliXZTerm.toMatrix, pauliOpsMat]
        change ((1 / 2 : ℝ) : ℂ) • 1 + pauliXZHamMat (scalePauliHam (-(1 / 2)) _) = _
        rw [scalePauliHam_mat, prependClockPauli_mat, hlift_mat]
        have hX : pauliXZMat PauliXZ.X = CMP.matX2 := rfl
        rw [hX, embedOp_singleEmb_matX2_eq_σX]
        ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      split_ifs with h1 h0 h0
      · rw [mulClockProj_mat, mulClockProj_mat, hbase_mat]; simp
      · rw [mulClockProj_mat, hbase_mat, Matrix.one_mul]; simp
      · rw [mulClockProj_mat, hbase_mat, Matrix.one_mul]; simp
      · rw [hbase_mat, Matrix.one_mul, Matrix.one_mul]
    rw [hstep_mat]
    -- Compute the action of `P_next * P_prev * ((1/2) I - (1/2) X_{n+t} embed(U_t))` on `ψ` at valid states `codeIdx s d`!
    -- Notice: for valid `s : Fin (x.T + 1)`, `(P_next * P_prev)` is `1` iff `s = t` or `s = t + 1`, else `0`!
    have hPN_diag : ∀ r c, (P_next * P_prev) r c =
        if r = c ∧ (∀ h0 : 0 < t.val, r.val.testBit (x.n + t.val - 1) = true) ∧
                   (∀ h1 : t.val + 1 < x.T, r.val.testBit (x.n + t.val + 1) = false) then 1 else 0 := by
      intro r c
      have hP1d : ∀ (q : Fin (x.n + x.T)) (r c),
          (1 - embedOp (singleEmb (x.n + x.T) q) matP1) r c =
            if r = c ∧ r.val.testBit q.val = false then 1 else 0 := fun q r c => by
        rw [Matrix.sub_apply, Matrix.one_apply, embedOp_singleEmb_matP1_apply]
        by_cases hrc : r = c
        · subst hrc; cases r.val.testBit q.val <;> simp
        · simp [hrc]
      rw [Matrix.mul_apply, Finset.sum_eq_single r]
      · dsimp only [P_next, P_prev]
        by_cases h1 : t.val + 1 < x.T <;> by_cases h0 : 0 < t.val <;>
          simp only [h1, h0, ↓reduceDIte, hP1d, embedOp_singleEmb_matP1_apply, Matrix.one_apply, true_and]
        · by_cases hrc : r = c
          · subst hrc
            by_cases hb0 : r.val.testBit (x.n + t.val - 1) = true <;>
              by_cases hb1 : r.val.testBit (x.n + t.val + 1) = false <;>
              simp [hb0, hb1, h0, h1]
          · simp [hrc]
        · by_cases hrc : r = c
          · subst hrc
            by_cases hb1 : r.val.testBit (x.n + t.val + 1) = false <;>
              simp [hb1, h0, h1]
          · simp [hrc]
        · by_cases hrc : r = c
          · subst hrc
            by_cases hb0 : r.val.testBit (x.n + t.val - 1) = true <;>
              simp [hb0, h0, h1]
          · simp [hrc]
        · by_cases hrc : r = c
          · subst hrc; simp [h0, h1]
          · simp [hrc]
      · intro k _ hk
        dsimp only [P_next]
        split_ifs with h1
        · rw [hP1d]; simp [Ne.symm hk]
        · rw [Matrix.one_apply]; simp [Ne.symm hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    -- Action of `σX qt * embedOp (origEmb) U` on `ψ` at `codeIdx t d` and `codeIdx (t+1) d`!
    let t0 : Fin (x.T + 1) := ⟨t.val, by omega⟩
    let t1 : Fin (x.T + 1) := ⟨t.val + 1, by omega⟩
    have hflip_t0 : ∀ d : Fin (2 ^ x.n),
        (codeIdx t0 d).val ^^^ (1 <<< (x.n + t.val)) = (codeIdx t1 d).val := by
      intro d
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
      by_cases hk : k < x.n
      · rw [hcode_data_bit t0 d ⟨k, hk⟩, hcode_data_bit t1 d ⟨k, hk⟩]
        have hnot : ¬(x.n + t.val ≤ k) := by omega
        simp [hnot]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : x.n ≤ k)
        rw [hcode_bit t0 d j, hcode_bit t1 d j]
        by_cases hjt : j = t.val
        · subst hjt; simp [t0, t1]
        · by_cases hge : x.n + t.val ≤ x.n + j
          · have h10 : Nat.testBit 1 (x.n + j - (x.n + t.val)) = false :=
              testBit_lt_two_pow (x := 1) (N := 1) (k := x.n + j - (x.n + t.val)) (by norm_num) (by omega)
            have hiff : (j < t.val) ↔ (j < t.val + 1) := by omega
            simp [t0, t1, hge, h10, hiff]
          · have hiff : (j < t.val) ↔ (j < t.val + 1) := by omega
            simp [t0, t1, hge, hiff]
    have hflip_t1 : ∀ d : Fin (2 ^ x.n),
        (codeIdx t1 d).val ^^^ (1 <<< (x.n + t.val)) = (codeIdx t0 d).val := by
      intro d
      rw [← hflip_t0 d, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hXU_at : ∀ (s s' : Fin (x.T + 1)) (hfl : ∀ d, (codeIdx s d).val ^^^ (1 <<< (x.n + t.val)) = (codeIdx s' d).val)
        (d : Fin (2 ^ x.n)),
        ((σX (x.n + x.T) qt * embedOp (origEmb x.n x.T) (x.gates t).mat) *ᵥ ψ) (codeIdx s d) =
        ((x.gates t).mat *ᵥ Φ s') d := by
      intro s s' hfl d
      rw [← mulVec_mulVec]
      have hX_mv : ∀ (v' : Fin (2 ^ (x.n + x.T)) → ℂ),
          (σX (x.n + x.T) qt *ᵥ v') (codeIdx s d) = v' (codeIdx s' d) := fun v' => by
        rw [mulVec, dotProduct, Finset.sum_eq_single (codeIdx s' d)]
        · simp only [σX, bitFlip, Matrix.of_apply, qt, Fin.ext_iff]
          have hrev : (codeIdx s' d).val ^^^ (1 <<< (x.n + t.val)) = (codeIdx s d).val := by
            rw [← hfl d, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          simp [hrev]
        · intro k _ hk
          simp only [σX, bitFlip, Matrix.of_apply, qt, Fin.ext_iff]
          have hne : (codeIdx s d).val ≠ k.val ^^^ (1 <<< (x.n + t.val)) := fun h => by
            apply hk; apply Fin.ext
            have := congrArg (· ^^^ (1 <<< (x.n + t.val))) h
            rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, hfl d] at this
            exact this.symm
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hX_mv]
      -- Now evaluate `(embedOp (origEmb x.n x.T) U *ᵥ ψ) (codeIdx s' d) = (U *ᵥ Φ s') d`!
      rw [mulVec, dotProduct, mulVec, dotProduct]
      have hsum_d : ∑ k : Fin (2 ^ (x.n + x.T)),
          embedOp (origEmb x.n x.T) (x.gates t).mat (codeIdx s' d) k * ψ k =
          ∑ d' : Fin (2 ^ x.n), (x.gates t).mat d d' * Φ s' d' := by
        let sub : Finset (Fin (2 ^ (x.n + x.T))) :=
          (Finset.univ : Finset (Fin (2 ^ x.n))).image fun d' => codeIdx s' d'
        have h1 : ∑ k : Fin (2 ^ (x.n + x.T)),
            embedOp (origEmb x.n x.T) (x.gates t).mat (codeIdx s' d) k * ψ k =
            ∑ k ∈ sub, embedOp (origEmb x.n x.T) (x.gates t).mat (codeIdx s' d) k * ψ k := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
          have hnout : ¬sameOutside (origEmb x.n x.T) (codeIdx s' d) k := by
            rw [origEmb_eq_outside_iff]
            intro hdiv
            apply hk
            refine Finset.mem_image.mpr ⟨⟨k.val % 2 ^ x.n, Nat.mod_lt _ (Nat.two_pow_pos x.n)⟩,
              Finset.mem_univ _, ?_⟩
            apply Fin.ext; dsimp only [codeIdx]
            have hcdiv : (codeIdx s' d).val / 2 ^ x.n = 2 ^ s'.val - 1 := by
              dsimp only [codeIdx]
              rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos x.n), Nat.div_eq_of_lt d.isLt, zero_add]
            have hkdiv : k.val / 2 ^ x.n = 2 ^ s'.val - 1 := hdiv.symm.trans hcdiv
            have := Nat.div_add_mod k.val (2 ^ x.n); rw [hkdiv] at this; omega
          simp [embedOp, hnout]
        rw [h1, Finset.sum_image]
        · refine Finset.sum_congr rfl fun d' _ => ?_
          have hout : sameOutside (origEmb x.n x.T) (codeIdx s' d) (codeIdx s' d') := by
            rw [origEmb_eq_outside_iff]; dsimp only [codeIdx]
            rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos x.n), Nat.div_eq_of_lt d.isLt,
                Nat.add_mul_div_left _ _ (Nat.two_pow_pos x.n), Nat.div_eq_of_lt d'.isLt]
          have hed : extractBits (origEmb x.n x.T) (codeIdx s' d) = d := by
            apply Fin.ext; rw [extractBits_origEmb]; dsimp only [codeIdx]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]
          have hed' : extractBits (origEmb x.n x.T) (codeIdx s' d') = d' := by
            apply Fin.ext; rw [extractBits_origEmb]; dsimp only [codeIdx]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d'.isLt]
          simp only [embedOp, Matrix.of_apply, hout, ↓reduceIte, hed, hed']
          dsimp only [codeIdx]; rw [hψ_at s' d']
        · intro d1 _ d2 _ heq
          have hv := congrArg Fin.val heq; dsimp only [codeIdx] at hv
          exact Fin.ext (by omega)
      exact hsum_d
    -- Now expand `star ψ ⬝ᵥ ((P_next * P_prev * M_t) *ᵥ ψ)` using `hsum_valid`!
    set Mt := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (x.n + x.T))) (Fin (2 ^ (x.n + x.T))) ℂ) -
        ((1 / 2 : ℝ) : ℂ) • (σX (x.n + x.T) qt * embedOp (origEmb x.n x.T) (x.gates t).mat)
    have hL : (star ψ ⬝ᵥ ((P_next * (P_prev * Mt)) *ᵥ ψ)).re =
        ∑ r : Fin (2 ^ (x.n + x.T)),
          (star (ψ r) * ((if (∀ h0 : 0 < t.val, r.val.testBit (x.n + t.val - 1) = true) ∧
                             (∀ h1 : t.val + 1 < x.T, r.val.testBit (x.n + t.val + 1) = false)
                          then (1 : ℂ) else 0) * (Mt *ᵥ ψ) r)).re := by
      rw [← Matrix.mul_assoc, ← mulVec_mulVec]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 2
      rw [mulVec, dotProduct, Finset.sum_eq_single r, hPN_diag]
      · simp
      · intro k _ hk; rw [hPN_diag]; simp [Ne.symm hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hL, hsum_valid _ (fun r hr => by rw [hψ_zero r hr, star_zero, zero_mul, Complex.zero_re])]
    -- Only `s = t0` and `s = t1` survive in `∑ s : Fin (x.T + 1)`!
    have hne01 : t0 ≠ t1 := fun h => by have := congrArg Fin.val h; simp [t0, t1] at this
    have hkeep01 : ∑ s : Fin (x.T + 1), ∑ d : Fin (2 ^ x.n),
        (star (ψ (codeIdx s d)) * ((if (∀ h0 : 0 < t.val, (codeIdx s d).val.testBit (x.n + t.val - 1) = true) ∧
           (∀ h1 : t.val + 1 < x.T, (codeIdx s d).val.testBit (x.n + t.val + 1) = false)
           then (1 : ℂ) else 0) * (Mt *ᵥ ψ) (codeIdx s d))).re =
        (∑ d : Fin (2 ^ x.n), (star (Φ t0 d) * (Mt *ᵥ ψ) (codeIdx t0 d)).re) +
        (∑ d : Fin (2 ^ x.n), (star (Φ t1 d) * (Mt *ᵥ ψ) (codeIdx t1 d)).re) := by
      have hsub : ({t0, t1} : Finset (Fin (x.T + 1))) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne01]
        congr 1 <;> (refine Finset.sum_congr rfl fun d _ => ?_)
        · have hcond : (∀ h0 : 0 < t.val, (codeIdx t0 d).val.testBit (x.n + t.val - 1) = true) ∧
              (∀ h1 : t.val + 1 < x.T, (codeIdx t0 d).val.testBit (x.n + t.val + 1) = false) := by
            refine ⟨fun h0 => ?_, fun h1 => ?_⟩
            · rw [show x.n + t.val - 1 = x.n + (t.val - 1) by omega, hcode_bit t0 d]; simp [t0]; omega
            · rw [show x.n + t.val + 1 = x.n + (t.val + 1) by omega, hcode_bit t0 d]; simp [t0]
          rw [if_pos hcond, one_mul, hψ_at t0 d]
        · have hcond : (∀ h0 : 0 < t.val, (codeIdx t1 d).val.testBit (x.n + t.val - 1) = true) ∧
              (∀ h1 : t.val + 1 < x.T, (codeIdx t1 d).val.testBit (x.n + t.val + 1) = false) := by
            refine ⟨fun h0 => ?_, fun h1 => ?_⟩
            · rw [show x.n + t.val - 1 = x.n + (t.val - 1) by omega, hcode_bit t1 d]; simp [t1]; try omega
            · rw [show x.n + t.val + 1 = x.n + (t.val + 1) by omega, hcode_bit t1 d]; simp [t1]
          rw [if_pos hcond, one_mul]; dsimp only [codeIdx]; rw [hψ_at t1 d]
      · intro s _ hs
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        have hne0 : s.val ≠ t.val := fun h => hs.1 (Fin.ext h)
        have hne1 : s.val ≠ t.val + 1 := fun h => hs.2 (Fin.ext h)
        refine Finset.sum_eq_zero fun d _ => ?_
        have hfalse : ¬((∀ h0 : 0 < t.val, (codeIdx s d).val.testBit (x.n + t.val - 1) = true) ∧
            (∀ h1 : t.val + 1 < x.T, (codeIdx s d).val.testBit (x.n + t.val + 1) = false)) := by
          rintro ⟨h0, h1⟩
          rcases lt_or_gt_of_ne hne0 with hlt | hgt
          · have hb := h0 (by omega)
            rw [show x.n + t.val - 1 = x.n + (t.val - 1) by omega, hcode_bit s d] at hb
            simp only [decide_eq_true_eq] at hb; omega
          · have hb := h1 (by have := s.isLt; omega)
            rw [show x.n + t.val + 1 = x.n + (t.val + 1) by omega, hcode_bit s d] at hb
            simp only [decide_eq_false_iff_not] at hb; omega
        rw [if_neg hfalse, zero_mul, mul_zero, Complex.zero_re]
    rw [hkeep01]
    -- Now compute `(Mt *ᵥ ψ) (codeIdx t0 d) = (1/2) (Φ t0 d - (U_t *ᵥ Φ t1) d)` and
    -- `(Mt *ᵥ ψ) (codeIdx t1 d) = (1/2) (Φ t1 d - (U_t *ᵥ Φ t0) d)`!
    have hMt0 : ∀ d, (Mt *ᵥ ψ) (codeIdx t0 d) =
        ((1 / 2 : ℝ) : ℂ) * Φ t0 d - ((1 / 2 : ℝ) : ℂ) * ((x.gates t).mat *ᵥ Φ t1) d := fun d => by
      dsimp only [Mt]; rw [sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hψ_at t0 d, hXU_at t0 t1 hflip_t0 d]
    have hMt1 : ∀ d, (Mt *ᵥ ψ) (codeIdx t1 d) =
        ((1 / 2 : ℝ) : ℂ) * Φ t1 d - ((1 / 2 : ℝ) : ℂ) * ((x.gates t).mat *ᵥ Φ t0) d := fun d => by
      dsimp only [Mt]; rw [sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hψ_at t1 d, hXU_at t1 t0 hflip_t1 d]
    -- Express both sides in terms of `⟨Φ t0, Φ t0⟩, ⟨Φ t1, Φ t1⟩, ⟨Φ t1, U_t Φ t0⟩` (using `U_tᴴ = U_t` and `U_t² = 1`)!
    have hsym_U : (star (Φ t0) ⬝ᵥ ((x.gates t).mat *ᵥ Φ t1)).re =
        (star (Φ t1) ⬝ᵥ ((x.gates t).mat *ᵥ Φ t0)).re := by
      have h1 : star (Φ t0) ⬝ᵥ ((x.gates t).mat *ᵥ Φ t1) =
          star (star (Φ t1) ⬝ᵥ ((x.gates t).mat *ᵥ Φ t0)) := by
        have hconj : star (star (Φ t1) ⬝ᵥ ((x.gates t).mat *ᵥ Φ t0)) =
            star ((x.gates t).mat *ᵥ Φ t0) ⬝ᵥ Φ t1 := by
          simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hconj, star_mulVec, (x.gates t).mat_isHermitian.eq, dotProduct_mulVec]
      rw [h1, RCLike.star_def, Complex.conj_re]
    have hnorm_U : vNormSq ((x.gates t).mat *ᵥ Φ t0) = vNormSq (Φ t0) := by
      have h1 : star ((x.gates t).mat *ᵥ Φ t0) ⬝ᵥ ((x.gates t).mat *ᵥ Φ t0) = star (Φ t0) ⬝ᵥ Φ t0 := by
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, (x.gates t).mat_unitary.1, one_mulVec]
      have hre : ∀ z : Fin (2 ^ x.n) → ℂ, (star z ⬝ᵥ z).re = vNormSq z := fun z => by
        unfold vNormSq; simp only [dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def,
          Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [← hre, h1, hre]
    have hLHS_exp :
        (∑ d : Fin (2 ^ x.n), (star (Φ t0 d) * (Mt *ᵥ ψ) (codeIdx t0 d)).re) +
        (∑ d : Fin (2 ^ x.n), (star (Φ t1 d) * (Mt *ᵥ ψ) (codeIdx t1 d)).re) =
        (1 / 2 : ℝ) * (vNormSq (Φ t0) + vNormSq (Φ t1) - 2 * (star (Φ t1) ⬝ᵥ ((x.gates t).mat *ᵥ Φ t0)).re) := by
      have hre_dot : ∀ (a b : Fin (2 ^ x.n) → ℂ),
          ∑ d : Fin (2 ^ x.n), (star (a d) * (((1 / 2 : ℝ) : ℂ) * a d - ((1 / 2 : ℝ) : ℂ) * b d)).re =
          (1 / 2 : ℝ) * vNormSq a - (1 / 2 : ℝ) * (star a ⬝ᵥ b).re := by
        intro a b
        have h1 : ∀ d, (star (a d) * (((1 / 2 : ℝ) : ℂ) * a d - ((1 / 2 : ℝ) : ℂ) * b d)).re =
            (1 / 2 : ℝ) * Complex.normSq (a d) - (1 / 2 : ℝ) * (star (a d) * b d).re := fun d => by
          rw [mul_sub, Complex.sub_re]
          have hA : (star (a d) * (((1 / 2 : ℝ) : ℂ) * a d)).re = (1 / 2 : ℝ) * Complex.normSq (a d) := by
            rw [← mul_assoc, mul_comm (star (a d)), mul_assoc]
            simp only [RCLike.star_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]; ring
          have hB : (star (a d) * (((1 / 2 : ℝ) : ℂ) * b d)).re = (1 / 2 : ℝ) * (star (a d) * b d).re := by
            rw [← mul_assoc, mul_comm (star (a d)), mul_assoc]
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          rw [hA, hB]
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
        unfold vNormSq dotProduct; simp only [Pi.star_apply, Complex.re_sum]
      simp_rw [hMt0, hMt1]
      rw [hre_dot (Φ t0) ((x.gates t).mat *ᵥ Φ t1), hre_dot (Φ t1) ((x.gates t).mat *ᵥ Φ t0), hsym_U]
      ring
    have hRHS_exp :
        (1 / 2 : ℝ) * vNormSq (Φ t1 - (x.gates t).mat *ᵥ Φ t0) =
        (1 / 2 : ℝ) * (vNormSq (Φ t0) + vNormSq (Φ t1) - 2 * (star (Φ t1) ⬝ᵥ ((x.gates t).mat *ᵥ Φ t0)).re) := by
      have hre : ∀ z : Fin (2 ^ x.n) → ℂ, (star z ⬝ᵥ z).re = vNormSq z := fun z => by
        unfold vNormSq; simp only [dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def,
          Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hsym_sub : (star ((x.gates t).mat *ᵥ Φ t0) ⬝ᵥ Φ t1).re =
          (star (Φ t1) ⬝ᵥ ((x.gates t).mat *ᵥ Φ t0)).re := by
        have h1 : star ((x.gates t).mat *ᵥ Φ t0) ⬝ᵥ Φ t1 =
            star (star (Φ t1) ⬝ᵥ ((x.gates t).mat *ᵥ Φ t0)) := by
          simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, RCLike.star_def, Complex.conj_re]
      rw [← hre (Φ t1 - (x.gates t).mat *ᵥ Φ t0), star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
          Complex.sub_re, Complex.sub_re, Complex.sub_re, hre, hre, hnorm_U, hsym_sub]
      ring
    rw [hLHS_exp, ← hRHS_exp]
  rw [hIn_eq, hOut_eq, hProp_eq]; ring

/-- **UNCONDITIONAL 1ST-ORDER UNARY-CLOCK REDUCTION (`RealLocalCircuitInstance` → `≤ 6`-Local `PauliXZHam`)**:
    For EVERY `x : RealLocalCircuitInstance` and ANY `ε > 0`, constructs an explicit `≤ 6`-local
    `PauliXZHam (x.n + x.T)` of length `≤ 4 n + 40 T + 4` whose ground-state energy approximates
    the ground-state energy of `x.fkLocalEnergy` to within `ε`! -/
theorem realLocalCircuit_to_pauli6 (x : RealLocalCircuitInstance) {ε : ℝ} (hε : 0 < ε) :
    ∃ (H6 : PauliXZHam (x.n + x.T)),
      H6.length ≤ 4 * x.n + 40 * x.T + 4 ∧
      (∀ t ∈ H6, t.ops.length ≤ 6) ∧
      |QMC.Reduction.groundEnergy (pauliXZHamMat H6) -
       QMC.Reduction.groundEnergy ((clockEnc x.n x.T)ᴴ * pauliXZHamMat (fkLocalPauliHam x) * clockEnc x.n x.T)| ≤ ε := by
  let V := pauliXZHamMat (fkLocalPauliHam x)
  let K : ℝ := ((fkLocalPauliHam x).map fun t => |t.coeff|).sum + 1
  have hK_pos : 0 < K := by
    have hnn : 0 ≤ ((fkLocalPauliHam x).map fun t => |t.coeff|).sum := by
      have : ∀ l : List ℝ, (∀ r ∈ l, 0 ≤ r) → 0 ≤ l.sum := by
        intro l hl; induction l with
        | nil => simp
        | cons a tl ih => simp only [List.sum_cons]; linarith [hl a (List.mem_cons_self ..), ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))]
      exact this _ fun r hr => by rcases List.mem_map.mp hr with ⟨t, _, rfl⟩; exact abs_nonneg _
    dsimp only [K]; linarith
  have hV_norm : opNormBound V K := by
    have h0 := pauliXZHamMat_opNormBound (fkLocalPauliHam x)
    refine ⟨hK_pos.le, fun v => le_trans (h0.2 v) (mul_le_mul_of_nonneg_right ?_ (vNormSq_nonneg v))⟩
    exact pow_le_pow_left₀ h0.1 (by dsimp only [K]; linarith) 2
  let Δ : ℝ := 36 * K ^ 2 / ε + 10 * K + 2
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hgap8 : 8 * K < Δ := by
    have h1 : 0 < 36 * K ^ 2 / ε := by positivity
    dsimp only [Δ]; linarith
  let H0 : Matrix (Fin (2 ^ (x.n + x.T))) (Fin (2 ^ (x.n + x.T))) ℂ :=
    (Δ : ℂ) • pauliXZHamMat (clockPenaltyPauli x.n x.T)
  have hH0_herm : H0.IsHermitian := isHermitian_real_smul (pauliXZHamMat_isHermitian _) Δ
  have hH0_P : (clockEnc x.n x.T * (clockEnc x.n x.T)ᴴ) * H0 = 0 := by
    dsimp only [H0]; rw [Matrix.mul_smul, (clockPenalty_ground_and_gap x.n x.T).1, smul_zero]
  have hH0_gap : ∀ w : Fin (2 ^ (x.n + x.T)) → ℂ,
      Δ * vNormSq ((1 - clockEnc x.n x.T * (clockEnc x.n x.T)ᴴ) *ᵥ w) ≤
      (star ((1 - clockEnc x.n x.T * (clockEnc x.n x.T)ᴴ) *ᵥ w) ⬝ᵥ
        (H0 *ᵥ ((1 - clockEnc x.n x.T * (clockEnc x.n x.T)ᴴ) *ᵥ w))).re := by
    intro w
    dsimp only [H0]
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left ((clockPenalty_ground_and_gap x.n x.T).2 w) hΔ_pos.le
  -- Bound `groundEnergy (Wᴴ * V * W) ≤ K`!
  have hd_tgt : 0 < (x.T + 1) * 2 ^ x.n := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  have hE_le : QMC.Reduction.groundEnergy ((clockEnc x.n x.T)ᴴ * V * clockEnc x.n x.T) ≤ K := by
    have hWVW_norm : opNormBound ((clockEnc x.n x.T)ᴴ * V * clockEnc x.n x.T) K := by
      refine ⟨hK_pos.le, fun u => ?_⟩
      have hWu : vNormSq (clockEnc x.n x.T *ᵥ u) = vNormSq u := by
        have h1 := QMC.Reduction.normSq_isometry (clockEnc_isometry x.n x.T) u
        simpa [vNormSq, QMC.Reduction.normSq] using h1
      have hWh : ∀ z : Fin (2 ^ (x.n + x.T)) → ℂ, vNormSq ((clockEnc x.n x.T)ᴴ *ᵥ z) ≤ vNormSq z := fun z => by
        -- `W * Wᴴ` is an orthogonal projector, so `‖Wᴴ z‖² = ‖W Wᴴ z‖² ≤ ‖z‖²`!
        set P := clockEnc x.n x.T * (clockEnc x.n x.T)ᴴ
        have hP2 : P * P = P := by
          dsimp only [P]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (clockEnc x.n x.T)ᴴ,
            clockEnc_isometry, Matrix.one_mul]
        have hPh : P.IsHermitian := by
          rw [IsHermitian]; dsimp only [P]; rw [conjTranspose_mul, conjTranspose_conjTranspose]
        have hnormP : vNormSq (P *ᵥ z) = vNormSq ((clockEnc x.n x.T)ᴴ *ᵥ z) := by
          dsimp only [P]; rw [← mulVec_mulVec]
          have h1 := QMC.Reduction.normSq_isometry (clockEnc_isometry x.n x.T) ((clockEnc x.n x.T)ᴴ *ᵥ z)
          simpa [vNormSq, QMC.Reduction.normSq] using h1
        rw [← hnormP]
        have hsplit : z = P *ᵥ z + (1 - P) *ᵥ z := by rw [sub_mulVec, one_mulVec]; abel
        have horth : star (P *ᵥ z) ⬝ᵥ ((1 - P) *ᵥ z) = 0 := by
          rw [star_mulVec, hPh.eq, ← dotProduct_mulVec, mulVec_mulVec, mul_sub, mul_one,
              hP2, sub_self, zero_mulVec, dotProduct_zero]
        have hre : ∀ y : Fin (2 ^ (x.n + x.T)) → ℂ, (star y ⬝ᵥ y).re = vNormSq y := fun y => by
          unfold vNormSq; simp only [dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def,
            Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
          exact Finset.sum_congr rfl fun _ _ => by ring
        have hpyth : vNormSq z = vNormSq (P *ᵥ z) + vNormSq ((1 - P) *ᵥ z) := by
          conv_lhs => rw [← hre, hsplit]
          rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, horth,
              show star ((1 - P) *ᵥ z) ⬝ᵥ (P *ᵥ z) = star (star (P *ᵥ z) ⬝ᵥ ((1 - P) *ᵥ z)) by
                simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
                exact Finset.sum_congr rfl fun _ _ => by ring,
              horth, star_zero, add_zero, zero_add, Complex.add_re, hre, hre]
        linarith [vNormSq_nonneg ((1 - P) *ᵥ z)]
      calc vNormSq (((clockEnc x.n x.T)ᴴ * V * clockEnc x.n x.T) *ᵥ u)
          = vNormSq ((clockEnc x.n x.T)ᴴ *ᵥ (V *ᵥ (clockEnc x.n x.T *ᵥ u))) := by
              rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
        _ ≤ vNormSq (V *ᵥ (clockEnc x.n x.T *ᵥ u)) := hWh _
        _ ≤ K ^ 2 * vNormSq (clockEnc x.n x.T *ᵥ u) := hV_norm.2 _
        _ = K ^ 2 * vNormSq u := by rw [hWu]
    have hray := (rayleighBound_of_opNormBound hWVW_norm).2
    obtain ⟨u0, hu0⟩ := QMC.Reduction.exists_unit_vec hd_tgt
    have hbdd : BddBelow { r : ℝ | ∃ u : Fin ((x.T + 1) * 2 ^ x.n) → ℂ,
        QMC.Reduction.normSq u = 1 ∧
        QMC.Reduction.rayleigh ((clockEnc x.n x.T)ᴴ * V * clockEnc x.n x.T) u = r } := by
      refine ⟨-K, ?_⟩
      rintro r ⟨u, hu1, rfl⟩
      have h1 := hray u
      rw [show vNormSq u = 1 from hu1, mul_one] at h1
      have hge := (abs_le.mp h1).1
      simpa [QMC.Reduction.rayleigh] using hge
    have h1 := hray u0
    rw [show vNormSq u0 = 1 from hu0, mul_one] at h1
    exact le_trans (csInf_le hbdd ⟨u0, hu0, rfl⟩) (by simpa [QMC.Reduction.rayleigh] using (abs_le.mp h1).2)
  have herr_le : 36 * K ^ 2 / Δ ≤ ε := by
    rw [div_le_iff₀ hΔ_pos]
    have hΔ_ge : 36 * K ^ 2 / ε ≤ Δ := by dsimp only [Δ]; linarith
    have hmul := mul_le_mul_of_nonneg_left hΔ_ge hε.le
    rw [mul_div_cancel₀ _ (ne_of_gt hε)] at hmul; linarith
  have hexc_le : QMC.Reduction.groundEnergy ((clockEnc x.n x.T)ᴴ * V * clockEnc x.n x.T) +
      36 * K ^ 2 / Δ ≤ Δ - 2 * K := by
    have h10 : 10 * K ≤ Δ := by
      have hpos : (0 : ℝ) ≤ 36 * K ^ 2 / ε := by positivity
      dsimp only [Δ]; linarith
    have h36 : 36 * K ^ 2 / Δ ≤ 4 * K := by
      rw [div_le_iff₀ hΔ_pos]
      nlinarith
    linarith
  have hbdl := bdl_first_order_groundEnergy (Nat.two_pow_pos (x.n + x.T)) hd_tgt
    hH0_herm (pauliXZHamMat_isHermitian _) (clockEnc x.n x.T) (clockEnc_isometry x.n x.T)
    hΔ_pos hgap8 hH0_P hH0_gap hV_norm hexc_le
  let H6 : PauliXZHam (x.n + x.T) := scalePauliHam Δ (clockPenaltyPauli x.n x.T) ++ fkLocalPauliHam x
  have hH6_mat : pauliXZHamMat H6 = H0 + V := by
    dsimp only [H6, H0, V]
    simp only [pauliXZHamMat, List.map_append, List.sum_append]
    change pauliXZHamMat (scalePauliHam Δ (clockPenaltyPauli x.n x.T)) + pauliXZHamMat (fkLocalPauliHam x) = _
    rw [scalePauliHam_mat]; rfl
  have hH6_len : H6.length ≤ 4 * x.n + 40 * x.T + 4 := by
    dsimp only [H6]; rw [List.length_append]
    have hcp : (scalePauliHam Δ (clockPenaltyPauli x.n x.T)).length ≤ 4 * x.T := by
      simp only [scalePauliHam, clockPenaltyPauli, List.length_map]
      have hflat : ∀ l : List (Fin (x.T - 1)),
          (l.flatMap fun k =>
            let q₀ : Fin (x.n + x.T) := ⟨x.n + k.val, by omega⟩
            let q₁ : Fin (x.n + x.T) := ⟨x.n + k.val + 1, by omega⟩
            have hne : q₀ ≠ q₁ := fun h => by have := congrArg Fin.val h; simp [q₀, q₁] at this
            ([ ⟨1 / 4, [], by simp⟩, ⟨1 / 4, [(q₀, PauliXZ.Z)], by simp⟩,
              ⟨-(1 / 4), [(q₁, PauliXZ.Z)], by simp⟩,
              ⟨-(1 / 4), [(q₀, PauliXZ.Z), (q₁, PauliXZ.Z)], by simp [hne]⟩ ] : PauliXZHam (x.n + x.T))).length = 4 * l.length := by
        intro l; induction l with
        | nil => simp
        | cons a tl ih => simp [List.flatMap_cons]; omega
      rw [hflat]; simp
    have hfk := fkLocalPauliHam_length_le x
    omega
  have hH6_ops : ∀ t ∈ H6, t.ops.length ≤ 6 := by
    intro t ht
    dsimp only [H6] at ht
    rcases List.mem_append.mp ht with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨t0, ht0, rfl⟩
      exact le_trans (clockPenaltyPauli_ops_le x.n x.T t0 ht0) (by omega)
    · exact fkLocalPauliHam_ops_le x t h2
  refine ⟨H6, hH6_len, hH6_ops, ?_⟩
  rw [hH6_mat]
  exact le_trans hbdl herr_le

/-- **UNCONDITIONAL END-TO-END REDUCTION: `RealLocalCircuitInstance` → `CMPGlobal.RealXZHam` + Signed Heisenberg**:
    Composes `realLocalCircuit_to_pauli6`, `MediatorReduce.pauliXZHam6_to_realXZHam`, and
    `CMPGlobal.cmp_global_heisenberg_simulation` unconditionally! -/
theorem realLocalCircuit_to_signedHeisenberg (x : RealLocalCircuitInstance) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N' : ℕ) (H_real : RealXZHam N'),
      N' ≤ 44441 * (x.n + x.T) + 4444 ∧
      let Λ : ℝ := cmpPertNorm H_real
      let Δ : ℝ := ((75 * Λ ^ 2 + 624 * Λ ^ 3) / (ε / 3) + 16 * Λ + 2 * (ε / 3) + 2) ^ 2
      let H_heis := (Δ : ℂ) • cmpGlobalH0 N' + ((Real.sqrt Δ : ℝ) : ℂ) • cmpGlobalVm H_real + cmpGlobalVe H_real
      |QMC.Reduction.groundEnergy H_heis -
       QMC.Reduction.groundEnergy ((clockEnc x.n x.T)ᴴ * pauliXZHamMat (fkLocalPauliHam x) * clockEnc x.n x.T)| ≤ ε := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨H6, hH6_len, hH6_ops, he1⟩ := realLocalCircuit_to_pauli6 x hε3
  obtain ⟨N', H_real, hN'_le, he2⟩ := pauliXZHam6_to_realXZHam H6 hH6_ops hε3
  have he3 := cmp_global_heisenberg_simulation H_real hε3
  refine ⟨N', H_real, by omega, ?_⟩
  dsimp only at he3 ⊢
  set E_heis := QMC.Reduction.groundEnergy
    ((((((75 * cmpPertNorm H_real ^ 2 + 624 * cmpPertNorm H_real ^ 3) / (ε / 3) +
        16 * cmpPertNorm H_real + 2 * (ε / 3) + 2) ^ 2 : ℝ) : ℂ) • cmpGlobalH0 N') +
     ((Real.sqrt (((75 * cmpPertNorm H_real ^ 2 + 624 * cmpPertNorm H_real ^ 3) / (ε / 3) +
        16 * cmpPertNorm H_real + 2 * (ε / 3) + 2) ^ 2) : ℝ) : ℂ) • cmpGlobalVm H_real +
     cmpGlobalVe H_real)
  set E_real := QMC.Reduction.groundEnergy H_real.toMatrix
  set E_6 := QMC.Reduction.groundEnergy (pauliXZHamMat H6)
  set E_fk := QMC.Reduction.groundEnergy
    ((clockEnc x.n x.T)ᴴ * pauliXZHamMat (fkLocalPauliHam x) * clockEnc x.n x.T)
  have hsub : E_heis - E_fk = (E_heis - E_real) + ((E_real - E_6) + (E_6 - E_fk)) := by ring
  rw [hsub]
  have t1 := abs_add_le (E_heis - E_real) ((E_real - E_6) + (E_6 - E_fk))
  have t2 := abs_add_le (E_real - E_6) (E_6 - E_fk)
  linarith

end
end QMC.Preconditions.RealCircuit
