import CslibFrontier.Computability.Complexity.Classes.QMA
import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
import CslibFrontier.Foundations.Quantum.PauliTwirl
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

/-!
# Standalone Statement: QMA-Completeness of Unit-Weight Triangular-Lattice Quantum Max Cut

This file imports **only** `cslib-frontier` (zero imports from `QMC.*`) and defines the exact
promise problem `triangularQMC` whose `PromiseQMA (2/3) (1/3)`-completeness is proved
unconditionally in `QMC/Main.lean`.
-/

namespace QMC.Statement

open Matrix Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

/-- Triangular-lattice adjacency on `ℤ²`. -/
def triAdj (u v : ℤ × ℤ) : Bool :=
  (v.1 - u.1, v.2 - u.2) ∈ ([(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)] : List (ℤ × ℤ))

/-- Unit-weight Quantum Max Cut Hamiltonian on an `n`-site vertex-induced subgraph `V` of the
    triangular lattice: `Q(V) = ∑_{i < j, V_i ~ V_j} (I - X_i X_j - Y_i Y_j - Z_i Z_j) / 4`. -/
noncomputable def qmcHam (V : List (ℤ × ℤ)) :
    Matrix (Fin V.length → Bool) (Fin V.length → Bool) ℂ :=
  let X (i : Fin V.length) := pauliXPow (Pi.single i true)
  let Z (i : Fin V.length) := pauliZPow (Pi.single i true)
  let Y (i : Fin V.length) := Complex.I • (X i * Z i)
  ∑ i : Fin V.length, ∑ j : Fin V.length,
    if i < j ∧ triAdj V[i] V[j] then (4 : ℂ)⁻¹ • (1 - X i * X j - Y i * Y j - Z i * Z j) else 0

/-- Standard `cslib-frontier` encoding of `(V, a, b, k)`: binary `ℤ²` coordinates, binary rationals
    `a, b : ℚ`, and unary inverse-gap parameter `k : ℕ`. -/
def encTriQMC : List (ℤ × ℤ) × ℚ × ℚ × ℕ ↪ List Bool :=
  encPair (encList (encPair encIntBin encIntBin)) (encPair encRat (encPair encRat encUnary))

/-- Unit-weight Quantum Max Cut promise problem on vertex-induced subgraphs of the triangular
    lattice (max degree ≤ 3): given `(V, a, b, k)` with `b - a ≥ 1 / k`, decide whether
    `λ_max(Q(V)) ≥ b` (YES) or `λ_max(Q(V)) ≤ a` (NO). -/
noncomputable def triangularQMC : PromiseProblem (List (ℤ × ℤ) × ℚ × ℚ × ℕ) where
  yes := { ⟨V, a, b, k⟩ | V.Nodup ∧ (∀ u ∈ V, (V.filter (triAdj u)).length ≤ 3) ∧
    0 < k ∧ (a : ℝ) + (k : ℝ)⁻¹ ≤ b ∧
    ∃ ψ : Qubits V.length, ‖ψ‖ = 1 ∧ (b : ℝ) ≤ (star ψ.ofLp ⬝ᵥ (qmcHam V *ᵥ ψ.ofLp)).re }
  no  := { ⟨V, a, b, k⟩ | V.Nodup ∧ (∀ u ∈ V, (V.filter (triAdj u)).length ≤ 3) ∧
    0 < k ∧ (a : ℝ) + (k : ℝ)⁻¹ ≤ b ∧
    ∀ ψ : Qubits V.length, ‖ψ‖ = 1 → (star ψ.ofLp ⬝ᵥ (qmcHam V *ᵥ ψ.ofLp)).re ≤ (a : ℝ) }
  disjoint := by
    rw [Set.disjoint_left]
    rintro ⟨V, a, b, k⟩ ⟨_, _, hk, hgap, ψ, hψ, hge⟩ ⟨_, _, _, _, hle⟩
    exact not_lt.mpr (hge.trans (hle ψ hψ))
      (lt_of_lt_of_le (lt_add_of_pos_right _ (inv_pos.mpr (Nat.cast_pos.mpr hk))) hgap)

/-- Statement of `PromiseQMA (2/3) (1/3)`-completeness in `cslib-frontier`. -/
def TriangularQMCIsQMAComplete : Prop :=
  triangularQMC ∈ PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) encTriQMC ∧
  ∀ {α : Type} (enc : α ↪ List Bool) (P : PromiseProblem α),
    P ∈ PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) enc →
      PromiseProblem.PolyTimeReducible enc encTriQMC P triangularQMC

end QMC.Statement
