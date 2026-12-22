# Unit-Weight Triangular-Lattice Quantum Max Cut is QMA-Complete

Lean 4 formalization of the following theorem:

> **Main Theorem.** Unit-weight Quantum Max Cut on vertex-induced subgraphs of the triangular lattice with maximum degree at most 3 is $\mathrm{QMA}$-complete (specifically, `PromiseQMA (2/3) (1/3)`-complete under deterministic polynomial-time many-one reductions in `cslib-frontier`).

## Where to find it in Lean

- **Standalone statement:** [`QMC/Statement.lean`](QMC/Statement.lean) — imports only `cslib-frontier` and defines `QMC.Statement.triangularQMC` and `QMC.Statement.TriangularQMCIsQMAComplete`.
- **Proof:** [`QMC/Main.lean`](QMC/Main.lean) — proves `QMC.Main.triangularQMC_QMAComplete : QMC.Statement.TriangularQMCIsQMAComplete` unconditionally (no `sorry`s, standard axioms only).

## Building and Verifying

### Prerequisites

Install [elan](https://github.com/leanprover/elan) (the Lean 4 toolchain manager). The repository pins the exact toolchain (`leanprover/lean4:v4.36.0`) in [`lean-toolchain`](lean-toolchain) and all dependency revisions in [`lake-manifest.json`](lake-manifest.json).

### Compile

```bash
# Download prebuilt Mathlib oleans (recommended to avoid building Mathlib from source)
lake exe cache get

# Build the entire formalization
lake build
```

To build only the standalone statement or the main theorem target:

```bash
lake build QMC.Statement
lake build QMC.Main
```

### Verify Axioms

After building, you can confirm that the main theorem depends only on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake env lean --stdin <<'EOF'
import QMC.Main
#print axioms QMC.Main.triangularQMC_QMAComplete
EOF
```
