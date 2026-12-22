import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.UnitaryGroup
import QMC.QMA.Complexity

open Matrix

/-!
# Gates, Gate Sets, and Circuits

Verbatim definitions from Prove2Me (`Definitions.Def_QMAPerfectCompleteness_Main_Gates`),
from Sabee Grewal, Dorian Rudolph, *QMA has perfect completeness* (`https://prove2.me/missions/QMA_has_perfect_completeness`).
-/

namespace QMAPerfectCompleteness.Main

open QAlgorithms.Complexity (Str encNat)

/-- The computational basis of `n` qubits. -/
abbrev Basis (n : ℕ) := Fin n → Bool

/-- A gate: a unitary matrix on `arity` qubits (row index first: `matrix y x = ⟨y|U|x⟩`). -/
structure Gate where
  /-- The number of qubits the gate acts on. -/
  arity : ℕ
  /-- The exact matrix of the gate. -/
  matrix : Matrix (Basis arity) (Basis arity) ℂ
  /-- Gates are unitary. -/
  unitary : matrix ∈ Matrix.unitaryGroup (Basis arity) ℂ

/-- A finite gate set, as a list; a gate is named by its position in the list. -/
abbrev GateSet := List Gate

/-- One gate of `G` placed on pairwise distinct wires of an `n`-qubit register. -/
structure Instr (G : GateSet) (n : ℕ) where
  /-- Which gate of `G`. -/
  gate : Fin G.length
  /-- The wires it acts on: `targets a` carries the gate's `a`-th qubit. -/
  targets : Fin (G.get gate).arity ↪ Fin n

/-- The matrix of an instruction on the whole register: the gate on the target wires tensored with
the identity on all other wires. -/
noncomputable def Instr.matrix {G : GateSet} {n : ℕ} (i : Instr G n) :
    Matrix (Basis n) (Basis n) ℂ :=
  Matrix.of fun y x =>
    if ∀ w, (∀ a, i.targets a ≠ w) → y w = x w then
      (G.get i.gate).matrix (y ∘ i.targets) (x ∘ i.targets)
    else 0

/-- Relabel the wires of an instruction along an injection of registers. -/
def Instr.mapWires {G : GateSet} {n n' : ℕ} (e : Fin n ↪ Fin n') (i : Instr G n) : Instr G n' :=
  ⟨i.gate, i.targets.trans e⟩

/-- The unitary of a circuit: the ordered product of its instructions, the head of the list acting
first, so `[g₁, …, g_r]` is `g_r ⋯ g₁`. -/
noncomputable def circuitMatrix {G : GateSet} {n : ℕ} : List (Instr G n) → Matrix (Basis n) (Basis n) ℂ
  | [] => 1
  | g :: gs => circuitMatrix gs * g.matrix

/-- Self-delimiting binary code of an instruction: the gate's position and each target wire, all
in unary. (The gate determines how many target wires follow.) -/
def Instr.encode {G : GateSet} {n : ℕ} (i : Instr G n) : Str :=
  encNat i.gate.val ++ (List.ofFn fun a => encNat (i.targets a).val).flatten

/-- Self-delimiting binary code of a list of instructions: its length, then the instructions. -/
def encodeGates {G : GateSet} {n : ℕ} (gs : List (Instr G n)) : Str :=
  encNat gs.length ++ gs.flatMap Instr.encode

/-! ### Concrete gates -/

/-- The matrix of a classical reversible map on basis states: `⟨y|M|x⟩ = 1` iff `y = σ x`. -/
def classicalMatrix {n : ℕ} (σ : Basis n → Basis n) : Matrix (Basis n) (Basis n) ℂ :=
  Matrix.of fun y x => if y = σ x then 1 else 0

theorem classicalMatrix_mem_unitaryGroup {n : ℕ} (σ : Basis n → Basis n)
    (hσ : Function.Involutive σ) : classicalMatrix σ ∈ Matrix.unitaryGroup (Basis n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y y'
  simp only [Matrix.mul_apply, Matrix.star_apply, classicalMatrix, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ y)]
  · simp only [hσ y, if_true]
    by_cases h : y = y' <;> simp [h, eq_comm]
  · intro x _ hx
    have : y ≠ σ x := fun h => hx (by rw [h, hσ x])
    simp [this]
  · simp

/-- The Pauli `X` gate: `|u⟩ ↦ |¬u⟩`. -/
def gateX : Gate :=
  ⟨1, classicalMatrix fun x => ![!x 0], classicalMatrix_mem_unitaryGroup _ (by
    intro x; funext i; fin_cases i; simp)⟩

/-- The `CNOT` gate, control on qubit `0`, target qubit `1`: `|u,v⟩ ↦ |u, v ⊕ u⟩`. -/
def gateCNOT : Gate :=
  ⟨2, classicalMatrix fun x => ![x 0, xor (x 1) (x 0)], classicalMatrix_mem_unitaryGroup _ (by
    intro x; funext i; fin_cases i <;> simp)⟩

/-- The Toffoli gate, controls on qubits `0, 1`, target qubit `2`: `|u,v,w⟩ ↦ |u,v,w ⊕ (u ∧ v)⟩`. -/
def gateToffoli : Gate :=
  ⟨3, classicalMatrix fun x => ![x 0, x 1, xor (x 2) (x 0 && x 1)],
    classicalMatrix_mem_unitaryGroup _ (by intro x; funext i; fin_cases i <;> simp)⟩

/-- The matrix of the Hadamard gate, `2^{-1/2} [[1, 1], [1, -1]]`. -/
noncomputable def hadamardMatrix : Matrix (Basis 1) (Basis 1) ℂ :=
  Matrix.of fun y x =>
    if y 0 && x 0 then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- The matrix of `H ⊗ H`: `⟨y|H ⊗ H|x⟩ = (-1)^{y₀x₀ + y₁x₁} / 2`. -/
noncomputable def hadamardTwoMatrix : Matrix (Basis 2) (Basis 2) ℂ :=
  Matrix.of fun y x => if xor (y 0 && x 0) (y 1 && x 1) then -(1 / 2) else 1 / 2

/-- The matrix of the controlled phase `Λ(P)` with `P = diag(1, i)`: `diag(1, 1, 1, i)`. -/
noncomputable def controlledPhaseMatrix : Matrix (Basis 2) (Basis 2) ℂ :=
  Matrix.of fun y x => if y = x then (if x 0 && x 1 then Complex.I else 1) else 0

private theorem sum_basis_one (f : Basis 1 → ℂ) :
    ∑ x, f x = f ![false] + f ![true] := by
  have : (Finset.univ : Finset (Basis 1)) = {![false], ![true]} := by decide
  rw [this, Finset.sum_pair (by decide)]

private theorem sum_basis_two (f : Basis 2 → ℂ) :
    ∑ x, f x = f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  have : (Finset.univ : Finset (Basis 2)) =
      {![false, false], ![false, true], ![true, false], ![true, true]} := by decide
  rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  ring

theorem hadamardMatrix_mem_unitaryGroup : hadamardMatrix ∈ Matrix.unitaryGroup (Basis 1) ℂ := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [Matrix.mem_unitaryGroup_iff]
  ext y y'
  simp only [Matrix.mul_apply, Matrix.star_apply, hadamardMatrix, Matrix.of_apply, sum_basis_one]
  obtain ⟨a, rfl⟩ : ∃ a, y = ![a] := ⟨y 0, by funext i; fin_cases i; rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b, y' = ![b] := ⟨y' 0, by funext i; fin_cases i; rfl⟩
  cases a <;> cases b <;>
    simp [hs, Complex.conj_ofReal, -one_div]

theorem hadamardTwoMatrix_mem_unitaryGroup :
    hadamardTwoMatrix ∈ Matrix.unitaryGroup (Basis 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y y'
  simp only [Matrix.mul_apply, Matrix.star_apply, hadamardTwoMatrix, Matrix.of_apply, sum_basis_two]
  obtain ⟨a, b, rfl⟩ : ∃ a b, y = ![a, b] := ⟨y 0, y 1, by funext i; fin_cases i <;> rfl⟩
  obtain ⟨c, d, rfl⟩ : ∃ c d, y' = ![c, d] := ⟨y' 0, y' 1, by funext i; fin_cases i <;> rfl⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp <;> norm_num

theorem controlledPhaseMatrix_mem_unitaryGroup :
    controlledPhaseMatrix ∈ Matrix.unitaryGroup (Basis 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y y'
  simp only [Matrix.mul_apply, Matrix.star_apply, controlledPhaseMatrix, Matrix.of_apply,
    sum_basis_two]
  obtain ⟨a, b, rfl⟩ : ∃ a b, y = ![a, b] := ⟨y 0, y 1, by funext i; fin_cases i <;> rfl⟩
  obtain ⟨c, d, rfl⟩ : ∃ c d, y' = ![c, d] := ⟨y' 0, y' 1, by funext i; fin_cases i <;> rfl⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Complex.conj_I]

/-- The Hadamard gate `H`. -/
noncomputable def gateH : Gate := ⟨1, hadamardMatrix, hadamardMatrix_mem_unitaryGroup⟩

/-- The two-qubit gate `H ⊗ H`. -/
noncomputable def gateHH : Gate := ⟨2, hadamardTwoMatrix, hadamardTwoMatrix_mem_unitaryGroup⟩

/-- The controlled-phase gate `Λ(P)`, `P = diag(1, i)`. -/
noncomputable def gateControlledPhase : Gate :=
  ⟨2, controlledPhaseMatrix, controlledPhaseMatrix_mem_unitaryGroup⟩

/-- The universal gate set `{H, Λ(P)}` with which the source's Lemma 3.1 starts (p. 7). -/
noncomputable def gatesHP : GateSet := [gateH, gateControlledPhase]

/-- The gate set `𝒢₂ = {X, CNOT, Toffoli, H ⊗ H}` (p. 2). Position `3` is `H ⊗ H`. -/
noncomputable def gatesG2 : GateSet := [gateX, gateCNOT, gateToffoli, gateHH]

/-- The gate set `𝐻𝑇 = {H, Toffoli}` (p. 2). -/
noncomputable def gatesHT : GateSet := [gateH, gateToffoli]

end QMAPerfectCompleteness.Main
