import QMC.QMA.CslibHardness
import QMC.QMA.CslibVerifier

/-!
# Main Theorems: `PromiseQMA`-Completeness directly in `cslib-frontier`

This is the top-level audit entry point restating and unconditionally proving our main
`QMA`-completeness theorems directly against the human-curated complexity and quantum
verification definitions of `cslib-frontier` (`Cslib.Complexity.PromiseQMA`,
`Cslib.Complexity.PromiseProblem.PolyTimeReducible`, and `Cslib.Quantum.UniformVerifierFamily`
over `{Hadamard, NOT, CNOT, Toffoli}`):

1. `unitInducedHeisenbergCslib_PromiseQMAComplete`:
   The unit-weight antiferromagnetic Heisenberg ground-energy promise problem on
   vertex-induced subgraphs of the triangular lattice (max degree ≤ 3) is
   `PromiseQMA (2/3) (1/3)`-complete (typed `RawTriInstance` / `encRawTriInstance` formulation).
2. `unitInducedQMCCslib_PromiseQMAComplete`:
   The unit-weight Quantum Max Cut promise problem on vertex-induced subgraphs of the
   triangular lattice (max degree ≤ 3) is `PromiseQMA (2/3) (1/3)`-complete
   (typed `RawTriInstance` / `encRawTriInstance` formulation).
3. `unitInducedHeisenbergBits_PromiseQMAComplete` and `unitInducedQMCBits_PromiseQMAComplete`:
   The equivalent bitstring-level (`List Bool` / `encBits`) `PromiseQMA (2/3) (1/3)`-completeness
   theorems.

All four theorems are proved unconditionally with zero `sorry`, zero `admit`, zero `native_decide`,
and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace QMC.Reduction.CslibMain

open Cslib.Complexity Turing.MultiTapeTM
open QMC.QMA.CslibHardness QMC.QMA.CslibVerifier

/-- A promise problem `Q` (with encoding `encQ`) is `PromiseQMA`-hard in `cslib-frontier` if
    every promise problem `P ∈ Cslib.Complexity.PromiseQMA (fun _ => 2/3) (fun _ => 1/3) enc`
    (over any type `α` and encoding `enc : α ↪ List Bool`) reduces to `Q` in polynomial time
    via `Cslib.Complexity.PromiseProblem.PolyTimeReducible`. -/
def CslibPromiseQMAHard {β : Type} (encQ : β ↪ List Bool)
    (Q : Cslib.Complexity.PromiseProblem β) : Prop :=
  ∀ {α : Type} (enc : α ↪ List Bool) (P : Cslib.Complexity.PromiseProblem α),
    P ∈ Cslib.Complexity.PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) enc →
      Cslib.Complexity.PromiseProblem.PolyTimeReducible enc encQ P Q

/-- A promise problem `Q` (with encoding `encQ`) is `PromiseQMA`-complete in `cslib-frontier`
    if it lies in `Cslib.Complexity.PromiseQMA (fun _ => 2/3) (fun _ => 1/3) encQ` and is
    `CslibPromiseQMAHard encQ Q`. -/
def CslibPromiseQMAComplete {β : Type} (encQ : β ↪ List Bool)
    (Q : Cslib.Complexity.PromiseProblem β) : Prop :=
  Q ∈ Cslib.Complexity.PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) encQ ∧
    CslibPromiseQMAHard encQ Q

/-- **Main Theorem 1 (`cslib-frontier`, typed `RawTriInstance` formulation, Heisenberg)**:
    Unit-weight antiferromagnetic Heisenberg on vertex-induced subgraphs of the triangular
    lattice (max degree ≤ 3) is `PromiseQMA`-complete directly under `cslib-frontier`'s
    `Cslib.Complexity.PromiseQMA (fun _ => 2/3) (fun _ => 1/3)` and `PolyTimeReducible`. -/
theorem unitInducedHeisenbergCslib_PromiseQMAComplete :
    CslibPromiseQMAComplete encRawTriInstance unitInducedHeisenbergCslib :=
  ⟨unitInducedHeisenbergCslib_mem_cslib_PromiseQMA,
   fun enc P hP => unitInducedHeisenbergCslib_QMAHard enc P hP⟩

/-- **Main Theorem 2 (`cslib-frontier`, typed `RawTriInstance` formulation, Quantum Max Cut)**:
    Unit-weight Quantum Max Cut on vertex-induced subgraphs of the triangular lattice
    (max degree ≤ 3) is `PromiseQMA`-complete directly under `cslib-frontier`'s
    `Cslib.Complexity.PromiseQMA (fun _ => 2/3) (fun _ => 1/3)` and `PolyTimeReducible`. -/
theorem unitInducedQMCCslib_PromiseQMAComplete :
    CslibPromiseQMAComplete encRawTriInstance unitInducedQMCCslib :=
  ⟨unitInducedQMCCslib_mem_cslib_PromiseQMA,
   fun enc P hP => unitInducedQMCCslib_QMAHard enc P hP⟩

/-- **Main Theorem 3 (`cslib-frontier`, bitstring `List Bool` formulation, Heisenberg)**. -/
theorem unitInducedHeisenbergBits_PromiseQMAComplete :
    CslibPromiseQMAComplete encBits unitInducedHeisenbergBits :=
  ⟨unitInducedHeisenbergBits_mem_cslib_PromiseQMA,
   fun enc P hP => unitInducedHeisenbergBits_cslib_QMAHard enc P hP⟩

/-- **Main Theorem 4 (`cslib-frontier`, bitstring `List Bool` formulation, Quantum Max Cut)**. -/
theorem unitInducedQMCBits_PromiseQMAComplete :
    CslibPromiseQMAComplete encBits unitInducedQMCBits :=
  ⟨unitInducedQMCBits_mem_cslib_PromiseQMA,
   fun enc P hP => unitInducedQMCBits_cslib_QMAHard enc P hP⟩

end QMC.Reduction.CslibMain
