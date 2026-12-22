import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Set.Basic

/-!
# Classical String Computability, Promise Problems, and Karp Reductions

Verbatim definitions from Prove2Me (`Definitions.Def_QAlgorithms_ClassicalStringComputability` and
`Definitions.Def_QAlgorithms_Defs_Complexity`, authored by Dorian Rudolph / prove2quantum),
providing the non-vacuous polynomial-time Turing machine model (`Turing.TM2ComputableInPolyTime`)
used by `https://prove2.me/missions/QMA_has_perfect_completeness`.
-/

namespace QAlgorithms.Complexity

open Computability Turing

/-- Binary string `w ∈ {0, 1}*`. -/
abbrev Str := List Bool

/-- A function `f : {0, 1}* → {0, 1}*` is polynomial-time computable: a multi-stack machine
started with `w` on its input stack halts within `p(|w|)` steps with `f w` on its output stack,
for some polynomial `p`. -/
def PolyTimeComputable (f : Str → Str) : Prop :=
  Nonempty (TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) f)

/-- A natural number encoded in unary, terminated by `false`. -/
def encNat (k : ℕ) : Str := List.replicate k true ++ [false]

/-- A promise problem `L = (L_yes, L_no)`: two disjoint sets of binary strings; inputs in neither
set carry no acceptance requirement. -/
structure PromiseProblem where
  /-- `L_yes` (`L_1`). -/
  yes : Set Str
  /-- `L_no` (`L_0`). -/
  no : Set Str
  /-- `L_yes ∩ L_no = ∅`. -/
  disjoint : Disjoint yes no

/-- A polynomial-time Karp (many-one) reduction between promise problems: a polynomial-time
computable function `r : Str → Str` mapping YES-instances to YES-instances and NO-instances to
NO-instances. -/
def PromiseReduces (L' L : PromiseProblem) : Prop :=
  ∃ r : Str → Str, PolyTimeComputable r ∧ (∀ x ∈ L'.yes, r x ∈ L.yes) ∧ (∀ x ∈ L'.no, r x ∈ L.no)

end QAlgorithms.Complexity
