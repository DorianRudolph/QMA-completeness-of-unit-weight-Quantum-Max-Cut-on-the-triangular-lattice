import Mathlib.Tactic
import QMC.QMA.Classes
import QMC.Reduction.MainTheorem

/-!
# Non-Vacuous `PromiseProblem` Definitions for Unit-Weight Induced Triangular-Lattice Heisenberg & Quantum Max Cut

Defines `UnitInducedHeisenbergProblem` and `UnitInducedQMCProblem` directly as concrete
`QAlgorithms.Complexity.PromiseProblem`s over `Str := List Bool`, compatible with the exact
non-vacuous `QMA` definition (`QMAPerfectCompleteness.Main.QMA`) from
`https://prove2.me/missions/QMA_has_perfect_completeness`.

## Canonical Unary Instance Encoding (`encodeTriInstance`)
An instance `(sites, aSign, aNum, bSign, bNum, denom)` encodes:
- `sites : List (ℕ × ℕ)` — occupied sites `(x, y)` in the nonnegative quadrant of the triangular
  lattice `𝕋 = (ℤ², D)` (translation-invariant!), encoded as `encNat sites.length` followed by
  `encNat p.1 ++ encNat p.2` for each `p ∈ sites`.
- `aSign, bSign : Bool` — signs of the rational thresholds (`false` = nonnegative, `true` = negative),
  encoded as single bits `[aSign]`, `[bSign]`.
- `aNum, bNum, denom : ℕ` — numerator magnitudes and positive denominator `denom ≥ 1`, encoded via
  `encNat`, representing `α = signedRat aSign aNum denom`, `β = signedRat bSign bNum denom`.

Because every integer field is encoded in unary (`encNat`), every valid instance string `w`
automatically satisfies `|V| ≤ |w|`, `maxCoord ≤ |w|`, `denom ≤ |w|`, `|α|, |β| ≤ |w|`, and
whenever `α < β`, the promise gap satisfies `β - α ≥ 1 / denom ≥ 1 / |w|` (inverse-polynomial in
input length — no exponentially small precision loophole!). Malformed strings or instances outside
the spectral promise lie in neither `yes` nor `no`.
-/

namespace QMC.QMA

open QAlgorithms.Complexity QMAPerfectCompleteness.Main QMC.Routing QMC.Reduction

/-- Raw syntactic representation of a unit-weight induced triangular-lattice promise instance. -/
structure RawTriInstance where
  sites : List (ℕ × ℕ)
  aSign : Bool
  aNum : ℕ
  bSign : Bool
  bNum : ℕ
  denom : ℕ
deriving DecidableEq

/-- Signed rational value `(if sign then -num else num) / denom` in `ℝ`. -/
noncomputable def signedRatR (sign : Bool) (num denom : ℕ) : ℝ :=
  (if sign then -(num : ℝ) else (num : ℝ)) / (denom : ℝ)

/-- Convert raw nonnegative coordinates `ℕ × ℕ` into triangular lattice `Point` (`ℤ × ℤ`). -/
def rawSitesToPoints (sites : List (ℕ × ℕ)) : List Point :=
  sites.map fun p => ((p.1 : ℤ), (p.2 : ℤ))

/-- Self-delimiting unary binary encoding of a `RawTriInstance`. -/
def encodeRawTriInstance (inst : RawTriInstance) : Str :=
  encNat inst.sites.length ++
  (inst.sites.flatMap fun p => encNat p.1 ++ encNat p.2) ++
  [inst.aSign] ++ encNat inst.aNum ++
  [inst.bSign] ++ encNat inst.bNum ++
  encNat inst.denom

/-- Parse one `encNat` prefix from `Str`, returning `some (k, rest)` on success. -/
def decNat : Str → Option (ℕ × Str)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
    match decNat rest with
    | none => none
    | some (k, tail) => some (k + 1, tail)

lemma decNat_encNat (k : ℕ) (rest : Str) : decNat (encNat k ++ rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [encNat, List.replicate_succ, List.cons_append, decNat]
    change (match decNat (encNat k ++ rest) with | none => none | some (k, tail) => some (k + 1, tail)) = _
    rw [ih]

/-- Parse `n` pairs of unary natural numbers. -/
def decSites : ℕ → Str → Option (List (ℕ × ℕ) × Str)
  | 0, s => some ([], s)
  | n + 1, s =>
    match decNat s with
    | none => none
    | some (x, s1) =>
      match decNat s1 with
      | none => none
      | some (y, s2) =>
        match decSites n s2 with
        | none => none
        | some (ps, s3) => some ((x, y) :: ps, s3)

lemma decSites_encode (sites : List (ℕ × ℕ)) (rest : Str) :
    decSites sites.length ((sites.flatMap fun p => encNat p.1 ++ encNat p.2) ++ rest) =
    some (sites, rest) := by
  induction sites with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decSites, decNat_encNat, ih]

/-- Canonical decoder for `RawTriInstance` (strict: requires exact consumption of the string). -/
def decodeRawTriInstance (s : Str) : Option RawTriInstance :=
  match decNat s with
  | none => none
  | some (n, s1) =>
    match decSites n s1 with
    | none => none
    | some (sites, s2) =>
      match s2 with
      | aSign :: s3 =>
        match decNat s3 with
        | none => none
        | some (aNum, s4) =>
          match s4 with
          | bSign :: s5 =>
            match decNat s5 with
            | none => none
            | some (bNum, s6) =>
              match decNat s6 with
              | some (denom, []) => some ⟨sites, aSign, aNum, bSign, bNum, denom⟩
              | _ => none
          | [] => none
      | [] => none

theorem decode_encodeRawTriInstance (inst : RawTriInstance) :
    decodeRawTriInstance (encodeRawTriInstance inst) = some inst := by
  unfold encodeRawTriInstance decodeRawTriInstance
  have hlast : decNat (encNat inst.denom) = some (inst.denom, []) := by
    simpa using decNat_encNat inst.denom []
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    decNat_encNat, decSites_encode, hlast]

/-- Well-formedness predicate for a physical induced triangular-lattice instance:
    distinct lattice sites, max degree ≤ 3, positive denominator `denom ≥ 1`, and `α < β`. -/
def RawTriInstance.WellFormed (inst : RawTriInstance) : Prop :=
  (rawSitesToPoints inst.sites).Nodup ∧
  (∀ hnd : (rawSitesToPoints inst.sites).Nodup,
    (InducedTriangularGraph.mk (rawSitesToPoints inst.sites) hnd).MaxDegLeThree) ∧
  0 < inst.denom ∧
  signedRatR inst.aSign inst.aNum inst.denom < signedRatR inst.bSign inst.bNum inst.denom

/-- Build the `InducedTriangularGraph` from a well-formed `RawTriInstance`. -/
def RawTriInstance.toGraph (inst : RawTriInstance) (hwf : inst.WellFormed) :
    InducedTriangularGraph :=
  ⟨rawSitesToPoints inst.sites, hwf.1⟩

/-- **Non-vacuous `UnitInducedHeisenbergProblem` (`QAlgorithms.Complexity.PromiseProblem`)**:
    Given a binary string encoding `(G, α, β)` where `G = 𝕋[V]` is a vertex-induced subgraph of the
    triangular lattice with max degree ≤ 3 and `α < β` are unary-precision rationals:
    - YES: `E_0(H(G)) ≤ α`
    - NO:  `E_0(H(G)) ≥ β` -/
noncomputable def UnitInducedHeisenbergProblem : PromiseProblem where
  yes := {w | ∃ (inst : RawTriInstance) (hwf : inst.WellFormed),
    w = encodeRawTriInstance inst ∧
    groundEnergy (inst.toGraph hwf).heisenbergHam ≤ signedRatR inst.aSign inst.aNum inst.denom}
  no := {w | ∃ (inst : RawTriInstance) (hwf : inst.WellFormed),
    w = encodeRawTriInstance inst ∧
    signedRatR inst.bSign inst.bNum inst.denom ≤ groundEnergy (inst.toGraph hwf).heisenbergHam}
  disjoint := by
    rw [Set.disjoint_left]
    rintro w ⟨inst1, hwf1, rfl, hle⟩ ⟨inst2, hwf2, heq, hge⟩
    have hdec := congrArg decodeRawTriInstance heq
    rw [decode_encodeRawTriInstance, decode_encodeRawTriInstance] at hdec
    have hinst : inst1 = inst2 := Option.some.inj hdec
    subst hinst
    have hlt := hwf1.2.2.2
    linarith

/-- **Non-vacuous `UnitInducedQMCProblem` (`QAlgorithms.Complexity.PromiseProblem`)**:
    Given a binary string encoding `(G, α, β)` where `G = 𝕋[V]` is a vertex-induced subgraph of the
    triangular lattice with max degree ≤ 3 and `α < β` are unary-precision rationals:
    - YES: `λ_max(Q(G)) ≥ β`  (high Quantum Max Cut value)
    - NO:  `λ_max(Q(G)) ≤ α`  (low Quantum Max Cut value) -/
noncomputable def UnitInducedQMCProblem : PromiseProblem where
  yes := {w | ∃ (inst : RawTriInstance) (hwf : inst.WellFormed),
    w = encodeRawTriInstance inst ∧
    signedRatR inst.bSign inst.bNum inst.denom ≤ maxEigenvalue (inst.toGraph hwf).qmcOp}
  no := {w | ∃ (inst : RawTriInstance) (hwf : inst.WellFormed),
    w = encodeRawTriInstance inst ∧
    maxEigenvalue (inst.toGraph hwf).qmcOp ≤ signedRatR inst.aSign inst.aNum inst.denom}
  disjoint := by
    rw [Set.disjoint_left]
    rintro w ⟨inst1, hwf1, rfl, hge⟩ ⟨inst2, hwf2, heq, hle⟩
    have hdec := congrArg decodeRawTriInstance heq
    rw [decode_encodeRawTriInstance, decode_encodeRawTriInstance] at hdec
    have hinst : inst1 = inst2 := Option.some.inj hdec
    subst hinst
    have hlt := hwf1.2.2.2
    linarith

end QMC.QMA
