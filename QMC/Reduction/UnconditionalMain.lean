import QMC.QMA.QMCMembership
import QMC.DiamondWires.ComputableReduction

/-!
# Unconditional, Non-Vacuous `QMA`-Completeness of Unit-Weight Induced Triangular-Lattice Antiferromagnetic Heisenberg & Quantum Max Cut (`UnconditionalMain.lean`)

Proves unconditionally — with **ZERO** extra hypotheses, **ZERO** `sorry`, **ZERO** `admit`,
**ZERO** `native_decide`, and **ZERO** custom axioms — the main `QMA`-completeness theorem for:
1. `QMC.QMA.UnitInducedHeisenbergProblem`: unit-weight antiferromagnetic Heisenberg model on
   vertex-induced subgraphs `G = 𝕋[V]` of the triangular lattice of maximum degree ≤ 3.
2. `QMC.QMA.UnitInducedQMCProblem`: unit-weight Quantum Max Cut on vertex-induced subgraphs
   `G = 𝕋[V]` of the triangular lattice of maximum degree ≤ 3.

Both theorems use the exact, non-vacuous `QMA` / `QMAHard` / `QMAComplete` definitions from
`https://prove2.me/missions/QMA_has_perfect_completeness` (`QMAPerfectCompleteness.Main.QMA`,
`QMAPerfectCompleteness.Main.QMAComplete`) with genuine Mathlib Turing-machine polynomial-time
computability (`QAlgorithms.Complexity.PolyTimeComputable`, i.e., `Turing.TM2ComputableInPolyTime`)
for both verifier generators and Karp reductions.
-/

namespace QMC.Reduction.UnconditionalMain

open QMAPerfectCompleteness.Main QMC.QMA QMC.DiamondWires.ComputableReduction

/-- **Main Theorem 1 (Unconditional Non-Vacuous `QMA`-Completeness of Induced Triangular-Lattice Heisenberg)**:
    The unit-weight antiferromagnetic Heisenberg ground-energy problem on vertex-induced subgraphs
    of the triangular lattice of maximum degree ≤ 3 is `QMA`-complete. -/
theorem unitInducedHeisenberg_QMAComplete :
    QMAPerfectCompleteness.Main.QMAComplete QMC.QMA.UnitInducedHeisenbergProblem :=
  ⟨unitInducedHeisenberg_mem_QMA, unitInducedHeisenberg_QMAHard⟩

/-- **Main Theorem 2 (Unconditional Non-Vacuous `QMA`-Completeness of Induced Triangular-Lattice Quantum Max Cut)**:
    The unit-weight Quantum Max Cut problem on vertex-induced subgraphs of the triangular lattice
    of maximum degree ≤ 3 is `QMA`-complete. -/
theorem unitInducedQMC_QMAComplete :
    QMAPerfectCompleteness.Main.QMAComplete QMC.QMA.UnitInducedQMCProblem :=
  ⟨unitInducedQMC_mem_QMA, unitInducedQMC_QMAHard⟩

end QMC.Reduction.UnconditionalMain
