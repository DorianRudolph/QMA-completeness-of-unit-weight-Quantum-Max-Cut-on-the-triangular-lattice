import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import QMC.QMA.Gates

open Matrix
open scoped ComplexOrder

/-!
# Verifiers, Acceptance Operators, and the Classes `QMA_𝒢(c, s)`, `QMA`, `QMA₁^𝒢`

Verbatim definitions from Prove2Me (`Definitions.Def_QMAPerfectCompleteness_Main_Classes`),
from Sabee Grewal, Dorian Rudolph, *QMA has perfect completeness* (`https://prove2.me/missions/QMA_has_perfect_completeness`),
together with standard `QMAHard` and `QMAComplete` via polynomial-time Karp reductions (`PromiseReduces`).
-/

namespace QMAPerfectCompleteness.Main

open QAlgorithms.Complexity (Str encNat PolyTimeComputable PromiseProblem PromiseReduces)

/-- A verifier over the gate set `G` (§2, p. 6): a circuit on a proof register of `proofQubits`
qubits and an ancilla register of `ancillaQubits` qubits, with a designated output wire. Wires
`0, …, proofQubits - 1` are the proof register, the remaining wires the ancilla register. -/
structure Verifier (G : GateSet) where
  /-- The number `m` of proof qubits; `m = 0` is allowed. -/
  proofQubits : ℕ
  /-- The number of ancilla qubits. -/
  ancillaQubits : ℕ
  /-- The gate list; the head acts first. -/
  gates : List (Instr G (proofQubits + ancillaQubits))
  /-- The output qubit; value `1` (`true`) means acceptance. -/
  output : Fin (proofQubits + ancillaQubits)

namespace Verifier

variable {G : GateSet} (V : Verifier G)

/-- The computational basis of the whole verifier register (proof and ancilla). -/
abbrev Wire := Basis (V.proofQubits + V.ancillaQubits)

/-- The computational basis of the proof register. -/
abbrev Proof := Basis V.proofQubits

/-- The unitary of the verifier circuit. -/
noncomputable def unitary : Matrix V.Wire V.Wire ℂ := circuitMatrix V.gates

/-- The restriction of a register basis state to the proof wires. -/
def proofPart (w : V.Wire) : V.Proof := fun i => w (Fin.castAdd V.ancillaQubits i)

/-- The register basis state `|p⟩_X |0⟩_Y`: proof `p`, all ancillas zero. -/
def initialState (p : V.Proof) : V.Wire := Fin.append p fun _ => false

/-- The isometry `I_X ⊗ |0⟩_Y`. -/
def ancillaZero : Matrix V.Wire V.Proof ℂ :=
  Matrix.of fun w p => if w = V.initialState p then 1 else 0

/-- The projector `Π_acc` onto output value `1`. -/
def acceptProjector : Matrix V.Wire V.Wire ℂ :=
  Matrix.diagonal fun w => if w V.output then 1 else 0

/-- The acceptance operator, Eq. (1): `E = (I ⊗ ⟨0|_Y) V† Π_acc V (I ⊗ |0⟩_Y)`. -/
noncomputable def acceptanceOperator : Matrix V.Proof V.Proof ℂ :=
  V.ancillaZeroᴴ * V.unitaryᴴ * V.acceptProjector * V.unitary * V.ancillaZero

/-- A proof state: a positive semidefinite complex matrix of trace one. -/
def IsProofState (ρ : Matrix V.Proof V.Proof ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- The acceptance probability `Tr(Eρ)` of the proof `ρ`. -/
noncomputable def acceptProb (ρ : Matrix V.Proof V.Proof ℂ) : ℝ :=
  (V.acceptanceOperator * ρ).trace.re

/-- Definition 2.1(i): `λ_max(E) ≥ c`, that is, some proof is accepted with probability at
least `c`. -/
def AcceptsSomeProof (c : ℝ) : Prop := ∃ ρ, V.IsProofState ρ ∧ c ≤ V.acceptProb ρ

/-- Definition 2.1(ii): `E ⪯ sI`, that is, every proof is accepted with probability at most `s`. -/
def AcceptsAllProofsAtMost (s : ℝ) : Prop := ∀ ρ, V.IsProofState ρ → V.acceptProb ρ ≤ s

/-- Self-delimiting binary code of a verifier: `m`, the ancilla count, the output wire and the gate
list, every number in unary. -/
def encode : Str :=
  encNat V.proofQubits ++ encNat V.ancillaQubits ++ encNat V.output.val ++ encodeGates V.gates

end Verifier

/-- Definition 2.1: `QMA_G(c, s)`. There is a polynomial-time algorithm mapping **every** input `x`
(also outside the promise) to the code of a verifier `V_x` over `G` such that every YES input has a
proof accepted with probability at least `c` and on every NO input every proof is accepted with
probability at most `s`. -/
def QMAClass (G : GateSet) (c s : ℝ) : Set PromiseProblem :=
  {L | ∃ (gen : Str → Str) (V : Str → Verifier G),
    PolyTimeComputable gen ∧ (∀ x, gen x = (V x).encode) ∧
    (∀ x ∈ L.yes, (V x).AcceptsSomeProof c) ∧ (∀ x ∈ L.no, (V x).AcceptsAllProofsAtMost s)}

/-- `QMA = QMA_𝒢(2/3, 1/3)` for the universal gate set `{H, Λ(P)}`. -/
noncomputable def QMA : Set PromiseProblem := QMAClass gatesHP (2 / 3) (1 / 3)

/-- `QMA₁^G = QMA_G(1, 1/2)`. -/
noncomputable def QMA1 (G : GateSet) : Set PromiseProblem := QMAClass G 1 (1 / 2)

/-- A promise problem `L` is `QMA`-hard if every `L' ∈ QMA` Karp-reduces to `L` in polynomial time. -/
def QMAHard (L : PromiseProblem) : Prop :=
  ∀ L' ∈ QMA, PromiseReduces L' L

/-- A promise problem `L` is `QMA`-complete if `L ∈ QMA` and `L` is `QMA`-hard. -/
def QMAComplete (L : PromiseProblem) : Prop :=
  L ∈ QMA ∧ QMAHard L

end QMAPerfectCompleteness.Main
