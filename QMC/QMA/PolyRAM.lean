import Mathlib.Tactic
import QMC.QMA.TM2Core

/-!
# Reusable Polynomial-Time Register & Tape-Array Compiler (`PolyRAM`) to `TM2ComputableInPolyTime`

Builds a clean, general-purpose polynomial-time imperative language (`RAMProg`) on top of
Dorian Rudolph's `QMAPerfectCompleteness.Uniformity.StructuredStack.Code` and compiles any
polynomially bounded `RAMProg` directly to `QAlgorithms.Complexity.PolyTimeComputable`
(`Nonempty (Turing.TM2ComputableInPolyTime id id f)`).

Architecture:
1. **Stack utilities (`StructuredStack.Code`)**:
   - `clear k`: empties stack `k` in `|s| + 1` steps.
   - `revInto src dst`: pops all of `src` onto `dst` (`dst' = src.reverse ++ dst`) in `3 * |src| + 1` steps.
   - `copyVia src dst tmp`: copies `src` to `dst` preserving `src`, assuming `dst = tmp = []`, in `O(|src|)` steps.
2. **Binary natural-number representation (`bitsOfNat` / `natOfBits`)**:
   - Canonical LSB-first `List Bool` without trailing `false` (`0 ↔ []`, `n > 0 ↔ (n % 2 == 1) :: bitsOfNat (n / 2)`).
   - Bit-length `|bitsOfNat n| ≤ Nat.log2 n + 1`.
   - Verified `StructuredStack.Code` subroutines for `zero`, `const`, `copy`, `inc`, `dec`, `shr`, `shl`,
     `add`, `sub`, `cmp` (`<`, `=`), `mul`, `divMod` in `O(B^2)` steps where `B` is bit-length.
3. **2-Stack Delimited Tape Memory (`memL`, `memR`)**:
   - Prefix-free 2-bit-per-bit cell encoding `encCell : List Bool → List Bool`.
   - `seekAddr`, `loadCell`, `storeCell` in `O(totalTapeBits)` steps.
4. **Master Theorem (`RAMProg.polyTimeComputable`)**:
   - Any `RAMProg` halting in `≤ p(|x|)` RAM steps with register/cell bit-lengths `≤ b(|x|)` and
     addressed memory size `≤ m(|x|)` compiles directly to `PolyTimeComputable`.
-/

namespace QMC.QMA.PolyRAM

open Turing QAlgorithms.Complexity QMAPerfectCompleteness.Uniformity
open QMAPerfectCompleteness.Uniformity.StructuredStack

/-! ### Part 0: `PolyTimeComputable` Closure under Identity and Composition -/

theorem polyTimeComputable_id : PolyTimeComputable id := by
  refine ⟨{
    tm := Code.toMachine (Code.atomic .halt : Code Unit) () ()
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun s => by
      have h : (Code.atomic .halt : Code Unit).Exec
          (none, Function.update (fun _ => []) () s)
          (none, Function.update (fun _ => []) () s) 1 :=
        Code.atomic_exec .halt _ rfl
      simpa using Code.outputs (Code.atomic .halt) () () s s 1 h
  }⟩

theorem polyTimeComputable_comp {f g : Str → Str}
    (hf : PolyTimeComputable f) (hg : PolyTimeComputable g) :
    PolyTimeComputable (g ∘ f) := by
  obtain ⟨h₁⟩ := hf
  obtain ⟨h₂⟩ := hg
  exact ⟨BinaryComposition.computableContinuation h₁ h₂.tm h₂.inputAlphabet h₂.outputAlphabet
    h₂.time (fun s => h₂.outputsFun (f s))⟩

/-! ### Part 1: Fundamental Stack Subroutines on `StructuredStack.Code` -/

section StackOps

variable {K : Type} [DecidableEq K]

/-- General congruence + monotonicity helper for `Code.Exec`. -/
lemma exec_congr {P : Code K} {d e e' : Data K} {m n : ℕ}
    (h : P.Exec d e m) (he : e = e') (hm : m ≤ n) : P.Exec d e' n := by
  subst he
  exact Code.exec_mono P h hm

/-- No-op resetting internal register to `none` (1 global step). -/
def noop : Code K := Code.load none

theorem noop_exec (v : Option Bool) (S : K → List Bool) :
    (noop : Code K).Exec (v, S) (none, S) 1 :=
  Code.load_exec none (v, S)

/-- Pop and push the top bit of `src` onto `dst` (assumes `src` non-empty; 1 global step). -/
def moveBit (src dst : K) : Code K :=
  Code.atomic (.pop src (fun _ b => b) (.push dst (fun v => v.getD false) (.load (fun _ => none) .halt)))

theorem moveBit_exec (src dst : K) (hne : src ≠ dst) (b : Bool) (bs : List Bool)
    (v : Option Bool) (S : K → List Bool) (hsrc : S src = b :: bs) :
    (moveBit src dst).Exec (v, S)
      (none, Function.update (Function.update S src bs) dst (b :: S dst)) 1 := by
  have h := Code.atomic_exec
    (.pop src (fun _ b => b) (.push dst (fun v => v.getD false) (.load (fun _ => none) .halt)))
    (v, S) rfl
  refine Eq.mp ?_ h
  congr 1
  dsimp only [Code.effect, TM2.stepAux]
  rw [hsrc]
  simp only [List.head?_cons, List.tail_cons, Option.getD_some, Function.update_of_ne hne.symm]

/-- Pop one bit from `src` and push it onto BOTH `dst1` and `dst2` (1 global step). -/
def dupBit (src dst1 dst2 : K) : Code K :=
  Code.atomic (.pop src (fun _ b => b)
    (.push dst1 (fun v => v.getD false)
      (.push dst2 (fun v => v.getD false) (.load (fun _ => none) .halt))))

theorem dupBit_exec (src dst1 dst2 : K) (h1 : src ≠ dst1) (h2 : src ≠ dst2) (h12 : dst1 ≠ dst2)
    (b : Bool) (bs : List Bool) (v : Option Bool) (S : K → List Bool) (hsrc : S src = b :: bs) :
    (dupBit src dst1 dst2).Exec (v, S)
      (none, Function.update (Function.update (Function.update S src bs) dst1 (b :: S dst1))
        dst2 (b :: S dst2)) 1 := by
  have h := Code.atomic_exec
    (.pop src (fun _ b => b)
      (.push dst1 (fun v => v.getD false)
        (.push dst2 (fun v => v.getD false) (.load (fun _ => none) .halt))))
    (v, S) rfl
  refine Eq.mp ?_ h
  congr 1
  dsimp only [Code.effect, TM2.stepAux]
  rw [hsrc]
  simp only [List.head?_cons, List.tail_cons, Option.getD_some,
    Function.update_of_ne h1.symm, Function.update_of_ne h2.symm, Function.update_of_ne h12.symm]

/-- Discard the top bit of `k` and reset internal register to `none` (1 global step). -/
def dropBit (k : K) : Code K :=
  Code.atomic (.pop k (fun _ _ => none) .halt)

theorem dropBit_exec (k : K) (v : Option Bool) (S : K → List Bool) :
    (dropBit k).Exec (v, S) (none, Function.update S k (S k).tail) 1 := by
  exact Code.atomic_exec (.pop k (fun _ _ => none) .halt) (v, S) rfl

/-- Push a constant bit `b` onto `k` and reset internal register to `none` (1 global step). -/
def pushBit (k : K) (b : Bool) : Code K :=
  Code.atomic (.push k (fun _ => b) (.load (fun _ => none) .halt))

theorem pushBit_exec (k : K) (b : Bool) (v : Option Bool) (S : K → List Bool) :
    (pushBit k b).Exec (v, S) (none, Function.update S k (b :: S k)) 1 := by
  exact Code.atomic_exec _ (v, S) rfl

/-- Push a constant list of bits `bs` onto `k` head-first (`k' = bs.reverse ++ k`). -/
def pushBits (k : K) : List Bool → Code K
  | [] => noop
  | b :: bs => Code.seq (pushBit k b) (pushBits k bs)

theorem pushBits_exec (k : K) (bs : List Bool) (v : Option Bool) (S : K → List Bool) :
    (pushBits k bs).Exec (v, S) (none, Function.update S k (bs.reverse ++ S k)) (bs.length + 1) := by
  induction bs generalizing v S with
  | nil =>
    refine exec_congr (noop_exec v S) ?_ le_rfl
    ext <;> simp
  | cons b bs ih =>
    have h1 := pushBit_exec k b v S
    have h2 := ih none (Function.update S k (b :: S k))
    refine exec_congr (Code.seq_exec _ _ h1 h2) ?_ (by simp; omega)
    congr 1
    funext j
    simp only [Function.update_apply, List.reverse_cons, List.append_assoc, List.singleton_append]
    split_ifs <;> rfl

/-- Clear stack `k` completely in `2 * (S k).length + 1` steps. -/
def clearStack (k : K) : Code K :=
  Code.whilePeek k Option.isSome (dropBit k)

theorem clearStack_exec (k : K) (v : Option Bool) (S : K → List Bool) :
    (clearStack k).Exec (v, S) (none, Function.update S k []) (2 * (S k).length + 1) := by
  generalize hxs : S k = xs
  induction xs generalizing v S with
  | nil =>
    have h := Code.while_false k Option.isSome (dropBit k) (v, S) (by simp [hxs])
    refine exec_congr h ?_ (by omega)
    congr 1
    · simp [hxs]
    · funext j; simp only [Function.update_apply]; split_ifs with hj
      · subst hj; exact hxs
      · rfl
  | cons b bs ih =>
    have hbody := dropBit_exec k (S k).head? S
    have htail := ih none (Function.update S k (S k).tail) (by simp [hxs])
    have h := Code.while_true k Option.isSome (dropBit k) (d := (v, S))
      (by simp [hxs]) hbody htail
    refine exec_congr h ?_ (by simp; omega)
    congr 1
    funext j
    simp only [Function.update_apply]
    split_ifs <;> rfl

/-- Reverse `src` onto `dst` (`src' = []`, `dst' = src.reverse ++ dst`) in `2 * |src| + 1` steps. -/
def revInto (src dst : K) : Code K :=
  Code.whilePeek src Option.isSome (moveBit src dst)

theorem revInto_exec (src dst : K) (hne : src ≠ dst) (v : Option Bool) (S : K → List Bool) :
    (revInto src dst).Exec (v, S)
      (none, Function.update (Function.update S src []) dst ((S src).reverse ++ S dst))
      (2 * (S src).length + 1) := by
  generalize hxs : S src = xs
  induction xs generalizing v S with
  | nil =>
    have h := Code.while_false src Option.isSome (moveBit src dst) (v, S) (by simp [hxs])
    refine exec_congr h ?_ (by omega)
    congr 1
    · simp [hxs]
    · funext j; simp only [Function.update_apply]; split_ifs <;> simp_all
  | cons b bs ih =>
    have hbody := moveBit_exec src dst hne b bs (S src).head? S hxs
    let S1 := Function.update (Function.update S src bs) dst (b :: S dst)
    have hS1_src : S1 src = bs := by simp [S1, hne]
    have htail := ih none S1 hS1_src
    have h := Code.while_true src Option.isSome (moveBit src dst) (d := (v, S))
      (by simp [hxs]) hbody htail
    refine exec_congr h ?_ (by simp; omega)
    congr 1
    funext j
    simp only [S1, Function.update_apply, List.reverse_cons, List.append_assoc, List.singleton_append]
    split_ifs with h1 h2 <;> simp_all

/-- Duplicate `src` onto BOTH `dst1` and `dst2` (reversed), emptying `src`. -/
def dupRevInto (src dst1 dst2 : K) : Code K :=
  Code.whilePeek src Option.isSome (dupBit src dst1 dst2)

theorem dupRevInto_exec (src dst1 dst2 : K) (h1 : src ≠ dst1) (h2 : src ≠ dst2) (h12 : dst1 ≠ dst2)
    (v : Option Bool) (S : K → List Bool) :
    (dupRevInto src dst1 dst2).Exec (v, S)
      (none, Function.update (Function.update (Function.update S src [])
        dst1 ((S src).reverse ++ S dst1)) dst2 ((S src).reverse ++ S dst2))
      (2 * (S src).length + 1) := by
  generalize hxs : S src = xs
  induction xs generalizing v S with
  | nil =>
    have h := Code.while_false src Option.isSome (dupBit src dst1 dst2) (v, S) (by simp [hxs])
    refine exec_congr h ?_ (by omega)
    congr 1
    · simp [hxs]
    · funext j; simp only [Function.update_apply]; split_ifs <;> simp_all
  | cons b bs ih =>
    have hbody := dupBit_exec src dst1 dst2 h1 h2 h12 b bs (S src).head? S hxs
    let S1 := Function.update (Function.update (Function.update S src bs)
      dst1 (b :: S dst1)) dst2 (b :: S dst2)
    have hS1_src : S1 src = bs := by simp [S1, h1, h2]
    have htail := ih none S1 hS1_src
    have h := Code.while_true src Option.isSome (dupBit src dst1 dst2) (d := (v, S))
      (by simp [hxs]) hbody htail
    refine exec_congr h ?_ (by simp; omega)
    congr 1
    funext j
    simp only [S1, Function.update_apply, List.reverse_cons, List.append_assoc, List.singleton_append]
    split_ifs <;> simp_all

/-- Append `src` onto the top of `dst` (`dst' = src ++ dst`), preserving `src`, assuming `tmp = []`. -/
def appendStack (src dst tmp : K) : Code K :=
  Code.seq (revInto src tmp) (dupRevInto tmp src dst)

theorem appendStack_exec (src dst tmp : K) (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp)
    (v : Option Bool) (S : K → List Bool) (htmp : S tmp = []) :
    (appendStack src dst tmp).Exec (v, S)
      (none, Function.update S dst (S src ++ S dst))
      (4 * (S src).length + 2) := by
  have p1 := revInto_exec src tmp h2 v S
  let S1 := Function.update (Function.update S src []) tmp ((S src).reverse ++ S tmp)
  have p2 := dupRevInto_exec tmp src dst h2.symm h3.symm h1 none S1
  refine exec_congr (Code.seq_exec _ _ p1 p2) ?_ ?_
  · congr 1
    funext j
    simp only [S1, Function.update_apply, htmp, List.append_nil]
    split_ifs <;> simp_all
  · have hlen : (S1 tmp).length = (S src).length := by simp [S1, htmp]
    omega

/-- Copy `src` to `dst` (preserving `src`, overwriting `dst`), assuming `tmp = []`. -/
def copyStack (src dst tmp : K) : Code K :=
  Code.seq (clearStack dst) (appendStack src dst tmp)

theorem copyStack_exec (src dst tmp : K) (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp)
    (v : Option Bool) (S : K → List Bool) (htmp : S tmp = []) :
    (copyStack src dst tmp).Exec (v, S)
      (none, Function.update S dst (S src))
      (2 * (S dst).length + 4 * (S src).length + 3) := by
  have p1 := clearStack_exec dst v S
  let S1 := Function.update S dst []
  have p2 := appendStack_exec src dst tmp h1 h2 h3 none S1 (by simp [S1, h3.symm, htmp])
  refine exec_congr (Code.seq_exec _ _ p1 p2) ?_ ?_
  · congr 1
    funext j
    simp only [S1, Function.update_apply]
    split_ifs <;> simp_all
  · have hlen : (S1 src).length = (S src).length := by simp [S1, h1]
    omega

/-- Move `src` in-order to overwrite `dst` (emptying `src`), assuming `tmp = []`. -/
def moveStack (src dst tmp : K) : Code K :=
  Code.seq (clearStack dst) (Code.seq (revInto src tmp) (revInto tmp dst))

theorem moveStack_exec (src dst tmp : K) (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp)
    (v : Option Bool) (S : K → List Bool) (htmp : S tmp = []) :
    (moveStack src dst tmp).Exec (v, S)
      (none, Function.update (Function.update S src []) dst (S src))
      (2 * (S dst).length + 4 * (S src).length + 3) := by
  have p1 := clearStack_exec dst v S
  let S1 := Function.update S dst []
  have p2 := revInto_exec src tmp h2 none S1
  let S2 := Function.update (Function.update S1 src []) tmp ((S1 src).reverse ++ S1 tmp)
  have p3 := revInto_exec tmp dst h3.symm none S2
  refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2 p3)) ?_ ?_
  · congr 1
    funext j
    simp only [S2, S1, Function.update_apply, htmp]
    split_ifs <;> simp_all
  · have hlen1 : (S1 src).length = (S src).length := by simp [S1, h1]
    have hlen2 : (S2 tmp).length = (S src).length := by simp [S2, S1, h1, h3.symm, htmp]
    omega

/-- Pure helper: drop leading `false`s from a bit list. -/
def dropLeadingFalse : List Bool → List Bool
  | false :: xs => dropLeadingFalse xs
  | xs => xs

lemma dropLeadingFalse_length_le (xs : List Bool) : (dropLeadingFalse xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [dropLeadingFalse]
  | cons b bs ih => cases b <;> simp [dropLeadingFalse]; omega

/-- Strip leading `false`s from stack `k`. -/
def stripLeadingFalse (k : K) : Code K :=
  Code.whilePeek k (fun o => o == some false) (dropBit k)

theorem stripLeadingFalse_exec (k : K) (v : Option Bool) (S : K → List Bool) :
    (stripLeadingFalse k).Exec (v, S)
      ((dropLeadingFalse (S k)).head?, Function.update S k (dropLeadingFalse (S k)))
      (2 * (S k).length + 1) := by
  generalize hxs : S k = xs
  induction xs generalizing v S with
  | nil =>
    have h := Code.while_false k (fun o => o == some false) (dropBit k) (v, S) (by simp [hxs])
    refine exec_congr h ?_ (by omega)
    congr 1
    · simp [hxs, dropLeadingFalse]
    · funext j; simp only [Function.update_apply]; split_ifs with hj
      · subst hj; simp [hxs, dropLeadingFalse]
      · rfl
  | cons b bs ih =>
    cases b with
    | true =>
      have h := Code.while_false k (fun o => o == some false) (dropBit k) (v, S) (by simp [hxs])
      refine exec_congr h ?_ (by simp)
      congr 1
      · simp [hxs, dropLeadingFalse]
      · funext j; simp only [Function.update_apply]; split_ifs with hj
        · subst hj; simp [hxs, dropLeadingFalse]
        · rfl
    | false =>
      have hbody := dropBit_exec k (S k).head? S
      have htail := ih none (Function.update S k (S k).tail) (by simp [hxs])
      have h := Code.while_true k (fun o => o == some false) (dropBit k) (d := (v, S))
        (by simp [hxs]) hbody htail
      refine exec_congr h ?_ (by simp; omega)
      simp only [hxs, dropLeadingFalse, List.tail_cons]
      congr 1
      funext j; simp only [Function.update_apply]; split_ifs <;> simp_all

/-- Trim trailing `false`s from an LSB-first bit list on `k`, using empty scratch `tmp`. -/
def trimZeros (k tmp : K) : Code K :=
  Code.seq (revInto k tmp) (Code.seq (stripLeadingFalse tmp) (revInto tmp k))

theorem trimZeros_exec (k tmp : K) (hne : k ≠ tmp) (v : Option Bool) (S : K → List Bool)
    (htmp : S tmp = []) :
    (trimZeros k tmp).Exec (v, S)
      (none, Function.update S k (dropLeadingFalse (S k).reverse).reverse)
      (6 * (S k).length + 3) := by
  have p1 := revInto_exec k tmp hne v S
  let S1 := Function.update (Function.update S k []) tmp ((S k).reverse ++ S tmp)
  have p2 := stripLeadingFalse_exec tmp none S1
  let S2 := Function.update S1 tmp (dropLeadingFalse (S1 tmp))
  have p3 := revInto_exec tmp k hne.symm (dropLeadingFalse (S1 tmp)).head? S2
  refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2 p3)) ?_ ?_
  · congr 1
    funext j
    simp only [S2, S1, Function.update_apply, htmp, List.append_nil]
    split_ifs <;> simp_all
  · have hlen1 : (S1 tmp).length = (S k).length := by simp [S1, htmp]
    have hlen2 : (S2 tmp).length ≤ (S k).length := by
      simp only [S2, Function.update_self]
      exact (dropLeadingFalse_length_le _).trans (by omega)
    omega

/-- Pure helper for prefix-by-prefix stack equality check. -/
def listEqPrefix : List Bool → List Bool → Bool → Bool × List Bool
  | [], ys, ok => (ok, ys)
  | _ :: _, [], _ => (false, [])
  | x :: xs, y :: ys, ok => listEqPrefix xs ys (ok && (x == y))

lemma listEqPrefix_spec (xs ys : List Bool) (ok : Bool) :
    ((listEqPrefix xs ys ok).1 && (listEqPrefix xs ys ok).2.isEmpty) = (ok && (xs == ys)) := by
  induction xs generalizing ys ok with
  | nil => cases ys <;> simp [listEqPrefix]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listEqPrefix]
    | cons y ys =>
      simp only [listEqPrefix, ih]
      cases ok <;> cases x <;> cases y <;> simp

lemma listEqPrefix_snd_length (xs ys : List Bool) (ok : Bool) :
    (listEqPrefix xs ys ok).2.length ≤ ys.length := by
  induction xs generalizing ys ok with
  | nil => simp [listEqPrefix]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listEqPrefix]
    | cons y ys =>
      simp only [listEqPrefix]
      exact (ih ys _).trans (Nat.le_succ _)

lemma listEqPrefix_nil_false (xs : List Bool) : listEqPrefix xs [] false = (false, []) := by
  cases xs <;> rfl

/-- One atomic step of stack equality comparison: pops top of `a` and `b`; clears `res` on mismatch. -/
def eqStepStmt (a b res : K) : TM2.Stmt (fun _ : K => Bool) Unit (Option Bool) :=
  .pop a (fun _ ba => ba)
    (.branch (fun v => v == some true)
      (.pop b (fun _ bb => bb)
        (.branch (fun v => v == some true)
          (.load (fun _ => none) .halt)
          (.pop res (fun _ _ => none) .halt)))
      (.pop b (fun _ bb => bb)
        (.branch (fun v => v == some false)
          (.load (fun _ => none) .halt)
          (.pop res (fun _ _ => none) .halt))))

def eqStep (a b res : K) : Code K := Code.atomic (eqStepStmt a b res)

theorem eqStep_exec (a b res : K) (hab : a ≠ b) (har : a ≠ res) (hbr : b ≠ res)
    (x : Bool) (xs : List Bool) (ok : Bool) (v : Option Bool) (S : K → List Bool)
    (ha : S a = x :: xs) (hres : S res = if ok then [true] else []) :
    (eqStep a b res).Exec (v, S)
      (none, Function.update (Function.update (Function.update S a xs) b (S b).tail) res
        (if (match S b with | [] => false | y :: _ => ok && (x == y)) then [true] else [])) 1 := by
  have hl : (TM2.stepAux (eqStepStmt a b res) v S).l = none := by
    cases x <;> cases hb : S b with
    | nil => simp [eqStepStmt, TM2.stepAux, ha, hb, Function.update_of_ne hab.symm]
    | cons y ys =>
      cases y <;> simp [eqStepStmt, TM2.stepAux, ha, hb, Function.update_of_ne hab.symm]
  have h := Code.atomic_exec (eqStepStmt a b res) (v, S) hl
  refine exec_congr h ?_ le_rfl
  dsimp only [Code.effect, eqStepStmt, TM2.stepAux]
  rw [ha]
  cases hb : S b with
  | nil =>
    cases x <;> cases ok <;>
      simp [Function.update_of_ne hab.symm, Function.update_of_ne har.symm,
        Function.update_of_ne hbr.symm, hb, hres]
  | cons y ys =>
    cases x <;> cases y <;> cases ok <;>
      simp [Function.update_of_ne hab.symm, Function.update_of_ne har.symm,
        Function.update_of_ne hbr.symm, hb, hres]

/-- Compare stacks `a` and `b` for exact equality, consuming both and writing `[true]` (equal)
or `[]` (unequal) to `res` (assumes `res = []`). -/
def stackEqCore (a b res : K) : Code K :=
  Code.seq (pushBit res true)
    (Code.seq (Code.whilePeek a Option.isSome (eqStep a b res))
      (Code.seq (Code.ifPeek b Option.isSome (dropBit res) noop) (clearStack b)))

lemma stackEqLoop_exec (a b res : K) (hab : a ≠ b) (har : a ≠ res) (hbr : b ≠ res)
    (ok : Bool) (v : Option Bool) (S : K → List Bool)
    (hres : S res = if ok then [true] else []) :
    (Code.whilePeek a Option.isSome (eqStep a b res)).Exec (v, S)
      (none, Function.update (Function.update (Function.update S a []) b
        (listEqPrefix (S a) (S b) ok).2) res
        (if (listEqPrefix (S a) (S b) ok).1 then [true] else []))
      (2 * (S a).length + 1) := by
  generalize hxs : S a = xs
  induction xs generalizing ok v S with
  | nil =>
    have h := Code.while_false a Option.isSome (eqStep a b res) (v, S) (by simp [hxs])
    refine exec_congr h ?_ (by omega)
    congr 1
    · simp [hxs]
    · funext j; simp only [Function.update_apply, listEqPrefix]
      split_ifs <;> simp_all
  | cons x xs ih =>
    have hbody := eqStep_exec a b res hab har hbr x xs ok (S a).head? S hxs hres
    let ok' := match S b with | [] => false | y :: _ => ok && (x == y)
    let S1 := Function.update (Function.update (Function.update S a xs) b (S b).tail) res
      (if ok' then [true] else [])
    have hS1_a : S1 a = xs := by simp [S1, hab, har]
    have hS1_res : S1 res = if ok' then [true] else [] := by simp [S1]
    have htail := ih ok' none S1 hS1_res hS1_a
    have h := Code.while_true a Option.isSome (eqStep a b res) (d := (v, S))
      (by simp [hxs]) hbody htail
    refine exec_congr h ?_ (by simp; omega)
    congr 1
    funext j
    cases hb : S b with
    | nil =>
      have hS1_b : S1 b = [] := by simp [S1, hbr, hb]
      have hok' : ok' = false := by simp [ok', hb]
      rw [hS1_b, hok', listEqPrefix_nil_false]
      simp only [listEqPrefix, Function.update_apply, S1]
      split_ifs <;> simp_all
    | cons y ys =>
      have hS1_b : S1 b = ys := by simp [S1, hbr, hb]
      have hok' : ok' = (ok && (x == y)) := by simp [ok', hb]
      rw [hS1_b, hok']
      simp only [listEqPrefix, Function.update_apply, S1]
      split_ifs <;> simp_all

theorem stackEqCore_exec (a b res : K) (hab : a ≠ b) (har : a ≠ res) (hbr : b ≠ res)
    (v : Option Bool) (S : K → List Bool) (hres : S res = []) :
    (stackEqCore a b res).Exec (v, S)
      (none, Function.update (Function.update (Function.update S a []) b []) res
        (if S a == S b then [true] else []))
      (2 * (S a).length + 2 * (S b).length + 5) := by
  have p1 := pushBit_exec res true v S
  let S1 := Function.update S res (true :: S res)
  have hS1_res : S1 res = if true then [true] else [] := by simp [S1, hres]
  have p2 := stackEqLoop_exec a b res hab har hbr true none S1 hS1_res
  let pr := listEqPrefix (S1 a) (S1 b) true
  let S2 := Function.update (Function.update (Function.update S1 a []) b pr.2) res
    (if pr.1 then [true] else [])
  have hS1_a : S1 a = S a := by simp [S1, har]
  have hS1_b : S1 b = S b := by simp [S1, hbr]
  have p3 : (Code.ifPeek b Option.isSome (dropBit res) noop).Exec (none, S2)
      (none, Function.update S2 res (if pr.1 && pr.2.isEmpty then [true] else [])) 2 := by
    cases hpr2 : pr.2 with
    | nil =>
      have hf := Code.ifPeek_false b Option.isSome (dropBit res) noop (d := (none, S2))
        (by simp [S2, hbr, hpr2]) (noop_exec _ S2)
      refine exec_congr hf ?_ le_rfl
      congr 1; funext j; by_cases hj : j = res
      · subst hj; simp [S2, hpr2]
      · simp [Function.update_of_ne hj]
    | cons y ys =>
      have ht := Code.ifPeek_true b Option.isSome (dropBit res) noop (d := (none, S2))
        (by simp [S2, hbr, hpr2]) (dropBit_exec res _ S2)
      refine exec_congr ht ?_ le_rfl
      congr 1; funext j; by_cases hj : j = res
      · subst hj; cases hpr1 : pr.1 <;> simp [S2, hpr1, hpr2]
      · simp [Function.update_of_ne hj]
  let S3 := Function.update S2 res (if pr.1 && pr.2.isEmpty then [true] else [])
  have p4 := clearStack_exec b none S3
  refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2 (Code.seq_exec _ _ p3 p4))) ?_ ?_
  · have hspec : (pr.1 && pr.2.isEmpty) = (S a == S b) := by
      simpa [pr, hS1_a, hS1_b] using listEqPrefix_spec (S a) (S b) true
    congr 1
    funext j
    simp only [S3, S2, S1, Function.update_apply, hspec]
    split_ifs <;> simp_all
  · have hlen : (S3 b).length ≤ (S b).length := by
      simp only [S3, S2, Function.update_apply, hbr]
      simpa [pr, hS1_a, hS1_b] using listEqPrefix_snd_length (S a) (S b) true
    simp only [hS1_a]
    omega

end StackOps

/-! ### Part 2: Canonical Binary Natural Numbers (`bitsOfNat` / `natOfBits`) -/

/-- Canonical LSB-first binary encoding of `n : ℕ` without trailing `false` (`0 ↦ []`). -/
def bitsOfNat : ℕ → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: bitsOfNat ((n + 1) / 2)

/-- Decode an LSB-first bit list to `ℕ`. -/
def natOfBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs

lemma natOfBits_bitsOfNat (n : ℕ) : natOfBits (bitsOfNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [bitsOfNat, natOfBits]
    | succ m =>
      unfold bitsOfNat natOfBits
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [ih _ hlt]
      have hmod : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one (m + 1)
      rcases hmod with h | h <;> simp [h] <;> omega

lemma bitsOfNat_length_le (n : ℕ) : (bitsOfNat n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [bitsOfNat]
    | succ m =>
      unfold bitsOfNat
      simp only [List.length_cons]
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have h1 := ih _ hlt
      omega

lemma bitsOfNat_length_le_log (n : ℕ) : (bitsOfNat n).length ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [bitsOfNat]
    | succ m =>
      unfold bitsOfNat
      simp only [List.length_cons]
      by_cases hm : m = 0
      · subst hm; simp [bitsOfNat]
      · have h2 : 2 ≤ m + 1 := by omega
        have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by decide)
        have h1 := ih _ hlt
        have hlog : Nat.log 2 (m + 1) = Nat.log 2 ((m + 1) / 2) + 1 := by
          rw [Nat.log_of_one_lt_of_le (by decide) h2]
        omega

/-- Prefix-free 2-bit-per-bit cell encoding for delimited 2-stack tape memory. -/
def encCell : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: encCell bs

/-- Decode one cell from the head of a tape stack, returning `(cell, rest)`. -/
def decCell : List Bool → List Bool × List Bool
  | true :: b :: rest =>
    let (bs, tail) := decCell rest
    (b :: bs, tail)
  | false :: rest => ([], rest)
  | _ => ([], [])

lemma decCell_encCell (bs rest : List Bool) : decCell (encCell bs ++ rest) = (bs, rest) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [encCell, List.cons_append, decCell, ih]

lemma encCell_length (bs : List Bool) : (encCell bs).length = 2 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [encCell, List.length_cons, ih]; omega

lemma bitsOfNat_eq_nil_iff (n : ℕ) : bitsOfNat n = [] ↔ n = 0 := by
  cases n <;> simp [bitsOfNat]

lemma bitsOfNat_injective : Function.Injective bitsOfNat := by
  intro a b h
  have := congrArg natOfBits h
  simpa [natOfBits_bitsOfNat] using this

lemma bitsOfNat_head?_isSome (n : ℕ) : (bitsOfNat n).head?.isSome = decide (n ≠ 0) := by
  cases n <;> simp [bitsOfNat]

lemma natOfBits_append (xs ys : List Bool) :
    natOfBits (xs ++ ys) = natOfBits xs + 2 ^ xs.length * natOfBits ys := by
  induction xs with
  | nil => simp [natOfBits]
  | cons b xs ih =>
    simp only [List.cons_append, natOfBits, ih, List.length_cons, pow_succ]
    ring

lemma natOfBits_append_singleton (xs : List Bool) (b : Bool) :
    natOfBits (xs ++ [b]) = natOfBits xs + 2 ^ xs.length * (if b then 1 else 0) := by
  rw [natOfBits_append]
  simp [natOfBits]

lemma natOfBits_lt_two_pow (xs : List Bool) : natOfBits xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [natOfBits]
  | cons b xs ih =>
    cases b <;> simp [natOfBits, pow_succ] <;> omega

lemma lt_two_pow_of_bitsOfNat_length_le {n k : ℕ} (h : (bitsOfNat n).length ≤ k) :
    n < 2 ^ k := by
  have h1 : n < 2 ^ (bitsOfNat n).length := by
    simpa [natOfBits_bitsOfNat] using natOfBits_lt_two_pow (bitsOfNat n)
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h)

lemma bitsOfNat_length_le_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) :
    (bitsOfNat n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst this; simp [bitsOfNat]
  | succ k ih =>
    cases n with
    | zero => simp [bitsOfNat]
    | succ m =>
      unfold bitsOfNat
      simp only [List.length_cons]
      have hdiv : (m + 1) / 2 < 2 ^ k := by
        rw [pow_succ] at h; omega
      have := ih hdiv
      omega

lemma bitsOfNat_length_mono {m n : ℕ} (h : m ≤ n) :
    (bitsOfNat m).length ≤ (bitsOfNat n).length := by
  apply bitsOfNat_length_le_of_lt_two_pow
  calc m ≤ n := h
    _ = natOfBits (bitsOfNat n) := (natOfBits_bitsOfNat n).symm
    _ < 2 ^ (bitsOfNat n).length := natOfBits_lt_two_pow _

lemma bitsOfNat_tail (n : ℕ) : (bitsOfNat n).tail = bitsOfNat (n / 2) := by
  cases n <;> simp [bitsOfNat]

lemma bitsOfNat_two_mul (n : ℕ) (hn : n ≠ 0) : bitsOfNat (2 * n) = false :: bitsOfNat n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [h, bitsOfNat]
  have h1 : ((2 * m + 1) + 1) % 2 = 0 := by omega
  have h2 : ((2 * m + 1) + 1) / 2 = m + 1 := by omega
  simp [h1, h2]

lemma bitsOfNat_two_mul_add_one (n : ℕ) : bitsOfNat (2 * n + 1) = true :: bitsOfNat n := by
  rw [bitsOfNat]
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [h1, h2]

lemma dropLeadingFalse_append_singleton (ys : List Bool) (b : Bool) :
    dropLeadingFalse (ys ++ [b]) =
      if dropLeadingFalse ys = [] then (if b then [true] else [])
      else dropLeadingFalse ys ++ [b] := by
  induction ys with
  | nil => cases b <;> simp [dropLeadingFalse]
  | cons y ys ih =>
    cases y with
    | false => rw [List.cons_append, dropLeadingFalse, dropLeadingFalse, ih]
    | true => simp [dropLeadingFalse]

lemma trimZerosList_eq_bitsOfNat (xs : List Bool) :
    (dropLeadingFalse xs.reverse).reverse = bitsOfNat (natOfBits xs) := by
  induction xs with
  | nil => simp [dropLeadingFalse, natOfBits, bitsOfNat]
  | cons b xs ih =>
    simp only [List.reverse_cons, dropLeadingFalse_append_singleton]
    by_cases h : dropLeadingFalse xs.reverse = []
    · have h0 : natOfBits xs = 0 := by
        rw [h, List.reverse_nil] at ih
        exact (bitsOfNat_eq_nil_iff _).mp ih.symm
      cases b <;> simp [h, h0, natOfBits, bitsOfNat]
    · have hne : natOfBits xs ≠ 0 := by
        intro hz
        rw [hz, bitsOfNat] at ih
        exact h (by simpa using congrArg List.reverse ih)
      simp only [h, ↓reduceIte, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, ih]
      cases b with
      | false =>
        simp only [natOfBits, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact (bitsOfNat_two_mul _ hne).symm
      | true =>
        simp only [natOfBits, ↓reduceIte]
        rw [Nat.add_comm]
        exact (bitsOfNat_two_mul_add_one _).symm

lemma dropLeadingFalse_rev_eq_bitsOfNat (rs : List Bool) :
    (dropLeadingFalse rs).reverse = bitsOfNat (natOfBits rs.reverse) := by
  simpa using trimZerosList_eq_bitsOfNat rs.reverse

/-! ### Part 3: Verified Binary `ℕ` Register Arithmetic on `StructuredStack.Code` -/

section BinaryArith

variable {K : Type} [DecidableEq K]

/-- Set register `dst` to `0` (`[]`). -/
def setZero (dst : K) : Code K := clearStack dst

theorem setZero_exec (dst : K) (v : Option Bool) (S : K → List Bool) :
    (setZero dst).Exec (v, S) (none, Function.update S dst (bitsOfNat 0))
      (2 * (S dst).length + 1) := by
  simpa [setZero, bitsOfNat] using clearStack_exec dst v S

/-- Set register `dst` to constant `n : ℕ`. -/
def setConst (dst : K) (n : ℕ) : Code K :=
  Code.seq (clearStack dst) (pushBits dst (bitsOfNat n).reverse)

theorem setConst_exec (dst : K) (n : ℕ) (v : Option Bool) (S : K → List Bool) :
    (setConst dst n).Exec (v, S) (none, Function.update S dst (bitsOfNat n))
      (2 * (S dst).length + (bitsOfNat n).length + 2) := by
  have p1 := clearStack_exec dst v S
  let S1 := Function.update S dst []
  have p2 := pushBits_exec dst (bitsOfNat n).reverse none S1
  refine exec_congr (Code.seq_exec _ _ p1 p2) ?_ (by simp; omega)
  congr 1
  funext j
  simp only [S1, Function.update_apply, List.reverse_reverse]
  split_ifs <;> simp

/-- Copy register `src` to `dst`, preserving `src` (requires `tmp = []`). -/
def copyReg (src dst tmp : K) : Code K := copyStack src dst tmp

theorem copyReg_exec (src dst tmp : K) (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp)
    (v : Option Bool) (S : K → List Bool) (htmp : S tmp = []) :
    (copyReg src dst tmp).Exec (v, S) (none, Function.update S dst (S src))
      (2 * (S dst).length + 4 * (S src).length + 3) :=
  copyStack_exec src dst tmp h1 h2 h3 v S htmp

/-- Shift register `k` right (`n ↦ n / 2`; 1 step). -/
def shrReg (k : K) : Code K := dropBit k

theorem shrReg_exec (k : K) (n : ℕ) (v : Option Bool) (S : K → List Bool)
    (hk : S k = bitsOfNat n) :
    (shrReg k).Exec (v, S) (none, Function.update S k (bitsOfNat (n / 2))) 1 := by
  refine exec_congr (dropBit_exec k v S) ?_ le_rfl
  congr 1; funext j; simp only [Function.update_apply]
  split_ifs with hj
  · subst hj; rw [hk, bitsOfNat_tail]
  · rfl

/-- Shift register `k` left (`n ↦ 2 * n`; 2 steps). -/
def shlReg (k : K) : Code K :=
  Code.ifPeek k Option.isSome (pushBit k false) noop

theorem shlReg_exec (k : K) (n : ℕ) (v : Option Bool) (S : K → List Bool)
    (hk : S k = bitsOfNat n) :
    (shlReg k).Exec (v, S) (none, Function.update S k (bitsOfNat (2 * n))) 2 := by
  cases n with
  | zero =>
    have hf := Code.ifPeek_false k Option.isSome (pushBit k false) noop (d := (v, S))
      (by simp [hk, bitsOfNat]) (noop_exec _ S)
    refine exec_congr hf ?_ le_rfl
    congr 1; funext j; simp only [Function.update_apply]; split_ifs with hj
    · subst hj; simpa [bitsOfNat] using hk
    · rfl
  | succ m =>
    have ht := Code.ifPeek_true k Option.isSome (pushBit k false) noop (d := (v, S))
      (by simp [hk, bitsOfNat]) (pushBit_exec k false _ S)
    refine exec_congr ht ?_ le_rfl
    congr 1; funext j; simp only [Function.update_apply]; split_ifs with hj
    · subst hj; rw [hk, bitsOfNat_two_mul (m + 1) (Nat.succ_ne_zero m)]
    · rfl

/-- Pure binary increment on LSB-first bit lists. -/
def incBits : List Bool → List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: incBits bs

lemma incBits_bitsOfNat (n : ℕ) : incBits (bitsOfNat n) = bitsOfNat (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [bitsOfNat, incBits]
    | succ m =>
      conv_lhs => rw [bitsOfNat]
      have hmod : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one (m + 1)
      rcases hmod with h | h
      · have h1 : (m + 2) % 2 = 1 := by omega
        have h2 : (m + 2) / 2 = (m + 1) / 2 := by omega
        have hfalse : ((m + 1) % 2 == 1) = false := by simp [h]
        rw [hfalse, incBits]
        rw [show m + 1 + 1 = m + 2 by omega]
        conv_rhs => rw [bitsOfNat]
        simp [h1, h2]
      · have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
        have h1 : (m + 2) % 2 = 0 := by omega
        have h2 : (m + 2) / 2 = (m + 1) / 2 + 1 := by omega
        have htrue : ((m + 1) % 2 == 1) = true := by simp [h]
        rw [htrue, incBits, ih _ hlt]
        rw [show m + 1 + 1 = m + 2 by omega]
        conv_rhs => rw [bitsOfNat]
        simp [h1, h2]

/-- Increment register `k` (`n ↦ n + 1`), using empty scratch `tmp`. -/
def incStep (k tmp : K) : Code K :=
  Code.atomic (.pop k (fun _ _ => none) (.push tmp (fun _ => false) .halt))

def incFlip (k : K) : Code K :=
  Code.atomic (.pop k (fun _ _ => none) (.push k (fun _ => true) .halt))

def incReg (k tmp : K) : Code K :=
  Code.seq
    (Code.whilePeek k (fun o => o == some true) (incStep k tmp))
    (Code.seq (incFlip k) (revInto tmp k))

lemma incStep_exec (k tmp : K) (hne : k ≠ tmp) (v : Option Bool) (S : K → List Bool) :
    (incStep k tmp).Exec (v, S)
      (none, Function.update (Function.update S k (S k).tail) tmp (false :: S tmp)) 1 := by
  have h := Code.atomic_exec (.pop k (fun _ _ => none) (.push tmp (fun _ => false) .halt)) (v, S) rfl
  refine exec_congr h ?_ le_rfl
  dsimp only [Code.effect, TM2.stepAux]
  simp only [Function.update_of_ne hne.symm]

lemma incFlip_exec (k : K) (v : Option Bool) (S : K → List Bool) :
    (incFlip k).Exec (v, S) (none, Function.update S k (true :: (S k).tail)) 1 := by
  have h := Code.atomic_exec (.pop k (fun _ _ => none) (.push k (fun _ => true) .halt)) (v, S) rfl
  refine exec_congr h ?_ le_rfl
  dsimp only [Code.effect, TM2.stepAux]
  simp only [Function.update_self, Function.update_idem]

lemma incLoop_exec (k tmp : K) (hne : k ≠ tmp) (v : Option Bool) (S : K → List Bool) :
    ∃ (m : ℕ) (rest : List Bool),
      (S k = List.replicate m true ++ rest) ∧
      (rest.head? ≠ some true) ∧
      (Code.whilePeek k (fun o => o == some true) (incStep k tmp)).Exec (v, S)
        (rest.head?, Function.update (Function.update S k rest) tmp (List.replicate m false ++ S tmp))
        (2 * m + 1) := by
  generalize hxs : S k = xs
  induction xs generalizing v S with
  | nil =>
    refine ⟨0, [], by simp [hxs], by simp, ?_⟩
    have h := Code.while_false k (fun o => o == some true) (incStep k tmp) (v, S) (by simp [hxs])
    refine exec_congr h ?_ le_rfl
    congr 1
    · simp [hxs]
    · funext j; simp only [Function.update_apply]; split_ifs <;> simp_all
  | cons b bs ih =>
    cases b with
    | false =>
      refine ⟨0, false :: bs, by simp [hxs], by simp, ?_⟩
      have h := Code.while_false k (fun o => o == some true) (incStep k tmp) (v, S) (by simp [hxs])
      refine exec_congr h ?_ le_rfl
      congr 1
      · simp [hxs]
      · funext j; simp only [Function.update_apply]; split_ifs <;> simp_all
    | true =>
      have hbody := incStep_exec k tmp hne (S k).head? S
      let S1 := Function.update (Function.update S k (S k).tail) tmp (false :: S tmp)
      have hS1_k : S1 k = bs := by simp [S1, hne, hxs]
      obtain ⟨m, rest, hrest, hhd, htail⟩ := ih none S1 hS1_k
      refine ⟨m + 1, rest, ?_, hhd, ?_⟩
      · rw [List.replicate_succ, List.cons_append, hrest]
      · have h := Code.while_true k (fun o => o == some true) (incStep k tmp) (d := (v, S))
          (by simp [hxs]) hbody htail
        refine exec_congr h ?_ (by omega)
        congr 1
        funext j
        by_cases hj1 : j = tmp
        · subst hj1
          simp [S1, List.replicate_succ', List.append_assoc]
        · by_cases hj2 : j = k
          · subst hj2; simp [S1, hj1]
          · simp [S1, hj1, hj2]

lemma incBits_replicate_true (m : ℕ) (rest : List Bool) (hhd : rest.head? ≠ some true) :
    incBits (List.replicate m true ++ rest) = List.replicate m false ++ (true :: rest.tail) := by
  induction m with
  | zero =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      cases b with
      | true => exact (hhd rfl).elim
      | false => rfl
  | succ m ih =>
    simp [List.replicate_succ, incBits, ih]

theorem incReg_exec (k tmp : K) (hne : k ≠ tmp) (n : ℕ) (v : Option Bool) (S : K → List Bool)
    (hk : S k = bitsOfNat n) (htmp : S tmp = []) :
    (incReg k tmp).Exec (v, S) (none, Function.update S k (bitsOfNat (n + 1)))
      (4 * (bitsOfNat n).length + 4) := by
  obtain ⟨m, rest, hsplit, hhd, p1⟩ := incLoop_exec k tmp hne v S
  let S1 := Function.update (Function.update S k rest) tmp (List.replicate m false ++ S tmp)
  have p2 := incFlip_exec k rest.head? S1
  let S2 := Function.update S1 k (true :: (S1 k).tail)
  have p3 := revInto_exec tmp k hne.symm none S2
  have hm_le : m ≤ (bitsOfNat n).length := by
    have := congrArg List.length hsplit
    simp only [hk, List.length_append, List.length_replicate] at this
    omega
  refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2 p3)) ?_ ?_
  · congr 1
    funext j
    by_cases hj1 : j = k
    · subst hj1
      simp only [S2, S1, Function.update_apply, ↓reduceIte, hne, hne.symm, htmp, List.append_nil,
        List.reverse_replicate]
      rw [← incBits_bitsOfNat, ← hk, hsplit, incBits_replicate_true m rest hhd]
    · by_cases hj2 : j = tmp
      · subst hj2; simp [S2, S1, hj1, htmp]
      · simp [S2, S1, hj1, hj2]
  · have hlen : (S2 tmp).length = m := by simp [S2, S1, hne.symm, htmp]
    omega

/-- Pure decrement on canonical binary bit lists (`n ↦ n - 1`). -/
def decBits : List Bool → List Bool
  | [] => []
  | [true] => []
  | true :: b :: bs => false :: b :: bs
  | false :: bs => true :: decBits bs

lemma decBits_bitsOfNat (n : ℕ) : decBits (bitsOfNat n) = bitsOfNat (n - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [bitsOfNat, decBits]
    | succ m =>
      cases m with
      | zero => simp [bitsOfNat, decBits]
      | succ m =>
        have hmod : (m + 2) % 2 = 0 ∨ (m + 2) % 2 = 1 := Nat.mod_two_eq_zero_or_one (m + 2)
        rcases hmod with h | h
        · have hlt : (m + 2) / 2 < m + 2 := Nat.div_lt_self (by omega) (by decide)
          have h1 : (m + 1) % 2 = 1 := by omega
          have h2 : (m + 1) / 2 = (m + 2) / 2 - 1 := by omega
          have hfalse : ((m + 2) % 2 == 1) = false := by simp [h]
          rw [show m + 2 - 1 = m + 1 by omega]
          conv_lhs => rw [bitsOfNat]
          rw [hfalse, decBits, ih _ hlt]
          conv_rhs => rw [bitsOfNat]
          simp [h1, h2]
        · have hdiv_pos : (m + 2) / 2 ≠ 0 := by omega
          have h1 : (m + 1) % 2 = 0 := by omega
          have h2 : (m + 1) / 2 = (m + 2) / 2 := by omega
          have htrue : ((m + 2) % 2 == 1) = true := by simp [h]
          rw [show m + 2 - 1 = m + 1 by omega]
          conv_lhs => rw [bitsOfNat]
          rw [htrue]
          cases hb : bitsOfNat ((m + 2) / 2) with
          | nil => exact (hdiv_pos ((bitsOfNat_eq_nil_iff _).mp hb)).elim
          | cons b bs =>
            simp only [decBits]
            conv_rhs => rw [bitsOfNat]
            have hfalse : ((m + 1) % 2 == 1) = false := by simp [h1]
            rw [hfalse, h2, hb]

lemma bitsOfNat_has_true (n : ℕ) (hn : n ≠ 0) : true ∈ bitsOfNat n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [bitsOfNat]
    have hmod : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one (m + 1)
    rcases hmod with h | h
    · have hfalse : ((m + 1) % 2 == 1) = false := by simp [h]
      rw [hfalse, List.mem_cons]
      right
      exact ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide)) (by omega)
    · simp [h]

/-- Decrement register `k` (`n ↦ n - 1`), using empty scratch `tmp`. -/
def decStep (k tmp : K) : Code K :=
  Code.atomic (.pop k (fun _ _ => none) (.push tmp (fun _ => true) .halt))

def decPos (k tmp : K) : Code K :=
  Code.seq
    (Code.whilePeek k (fun o => o == some false) (decStep k tmp))
    (Code.seq (dropBit k)
      (Code.seq (Code.ifPeek k Option.isSome (pushBit k false) noop) (revInto tmp k)))

def decReg (k tmp : K) : Code K :=
  Code.ifPeek k Option.isSome (decPos k tmp) noop

lemma decStep_exec (k tmp : K) (hne : k ≠ tmp) (v : Option Bool) (S : K → List Bool) :
    (decStep k tmp).Exec (v, S)
      (none, Function.update (Function.update S k (S k).tail) tmp (true :: S tmp)) 1 := by
  have h := Code.atomic_exec (.pop k (fun _ _ => none) (.push tmp (fun _ => true) .halt)) (v, S) rfl
  refine exec_congr h ?_ le_rfl
  dsimp only [Code.effect, TM2.stepAux]
  simp only [Function.update_of_ne hne.symm]

lemma decLoop_exec (k tmp : K) (hne : k ≠ tmp) (v : Option Bool) (S : K → List Bool)
    (htrue : true ∈ S k) :
    ∃ (m : ℕ) (rest : List Bool),
      (S k = List.replicate m false ++ (true :: rest)) ∧
      (Code.whilePeek k (fun o => o == some false) (decStep k tmp)).Exec (v, S)
        (some true, Function.update (Function.update S k (true :: rest)) tmp
          (List.replicate m true ++ S tmp))
        (2 * m + 1) := by
  generalize hxs : S k = xs
  rw [hxs] at htrue
  induction xs generalizing v S with
  | nil => simp at htrue
  | cons b bs ih =>
    cases b with
    | true =>
      refine ⟨0, bs, by simp [hxs], ?_⟩
      have h := Code.while_false k (fun o => o == some false) (decStep k tmp) (v, S) (by simp [hxs])
      refine exec_congr h ?_ le_rfl
      congr 1
      · simp [hxs]
      · funext j; simp only [Function.update_apply]; split_ifs <;> simp_all
    | false =>
      have htrue' : true ∈ bs := by simpa using htrue
      have hbody := decStep_exec k tmp hne (S k).head? S
      let S1 := Function.update (Function.update S k (S k).tail) tmp (true :: S tmp)
      have hS1_k : S1 k = bs := by simp [S1, hne, hxs]
      obtain ⟨m, rest, hrest, htail⟩ := ih none S1 htrue' hS1_k
      refine ⟨m + 1, rest, ?_, ?_⟩
      · rw [List.replicate_succ, List.cons_append, hrest]
      · have h := Code.while_true k (fun o => o == some false) (decStep k tmp) (d := (v, S))
          (by simp [hxs]) hbody htail
        refine exec_congr h ?_ (by omega)
        congr 1
        funext j
        by_cases hj1 : j = tmp
        · subst hj1
          simp [S1, List.replicate_succ', List.append_assoc]
        · by_cases hj2 : j = k
          · subst hj2; simp [S1, hj1]
          · simp [S1, hj1, hj2]

lemma decBits_replicate_false (m : ℕ) (rest : List Bool) :
    decBits (List.replicate m false ++ (true :: rest)) =
      List.replicate m true ++ (if rest = [] then [] else false :: rest) := by
  induction m with
  | zero =>
    cases rest with
    | nil => rfl
    | cons b bs => rfl
  | succ m ih =>
    simp [List.replicate_succ, decBits, ih]

theorem decReg_exec (k tmp : K) (hne : k ≠ tmp) (n : ℕ) (v : Option Bool) (S : K → List Bool)
    (hk : S k = bitsOfNat n) (htmp : S tmp = []) :
    (decReg k tmp).Exec (v, S) (none, Function.update S k (bitsOfNat (n - 1)))
      (4 * (bitsOfNat n).length + 6) := by
  cases n with
  | zero =>
    have hf := Code.ifPeek_false k Option.isSome (decPos k tmp) noop (d := (v, S))
      (by simp [hk, bitsOfNat]) (noop_exec _ S)
    refine exec_congr hf ?_ (by omega)
    congr 1; funext j; simp only [Function.update_apply]; split_ifs with hj
    · subst hj; simpa [bitsOfNat] using hk
    · rfl
  | succ n =>
    have htrue : true ∈ S k := by rw [hk]; exact bitsOfNat_has_true (n + 1) (Nat.succ_ne_zero n)
    obtain ⟨m, rest, hsplit, p1⟩ := decLoop_exec k tmp hne (S k).head? S htrue
    let S1 := Function.update (Function.update S k (true :: rest)) tmp (List.replicate m true ++ S tmp)
    have p2 := dropBit_exec k (some true) S1
    let S2 := Function.update S1 k (S1 k).tail
    have hS2_k : S2 k = rest := by simp [S2, S1, hne]
    have p3 : (Code.ifPeek k Option.isSome (pushBit k false) noop).Exec (none, S2)
        (none, Function.update S2 k (if rest = [] then [] else false :: rest)) 2 := by
      cases rest with
      | nil =>
        have hf := Code.ifPeek_false k Option.isSome (pushBit k false) noop (d := (none, S2))
          (by simp [hS2_k]) (noop_exec _ S2)
        refine exec_congr hf ?_ le_rfl
        congr 1; funext j; simp only [Function.update_apply]; split_ifs with hj
        · subst hj; simp [hS2_k]
        · rfl
      | cons b bs =>
        have ht := Code.ifPeek_true k Option.isSome (pushBit k false) noop (d := (none, S2))
          (by simp [hS2_k]) (pushBit_exec k false _ S2)
        refine exec_congr ht ?_ le_rfl
        congr 1; funext j; by_cases hj : j = k
        · subst hj; simp [hS2_k]
        · simp [Function.update_of_ne hj]
    let S3 := Function.update S2 k (if rest = [] then [] else false :: rest)
    have p4 := revInto_exec tmp k hne.symm none S3
    have hpos := Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2 (Code.seq_exec _ _ p3 p4))
    have ht := Code.ifPeek_true k Option.isSome (decPos k tmp) noop (d := (v, S))
      (by simp [hk, bitsOfNat]) hpos
    have hm_le : m ≤ (bitsOfNat (n + 1)).length := by
      have := congrArg List.length hsplit
      simp only [hk, List.length_append, List.length_replicate, List.length_cons] at this
      omega
    refine exec_congr ht ?_ ?_
    · congr 1
      funext j
      by_cases hj1 : j = k
      · subst hj1
        simp only [S3, S2, S1, Function.update_apply, ↓reduceIte, hne.symm, htmp, List.append_nil,
          List.reverse_replicate]
        rw [← decBits_bitsOfNat, ← hk, hsplit, decBits_replicate_false]
      · by_cases hj2 : j = tmp
        · subst hj2; simp [S3, S2, S1, hj1, htmp]
        · simp [S3, S2, S1, hj1, hj2]
    · have hlen : (S3 tmp).length = m := by simp [S3, S2, S1, hne.symm, htmp]
      omega

/-! #### Binary Addition (`addCore`) -/

def faSum (x y c : Bool) : Bool := xor x (xor y c)
def faCarry (x y c : Bool) : Bool := (x && y) || (c && (x || y))

lemma fa_arith (x y c : Bool) :
    (if faSum x y c then 1 else 0) + 2 * (if faCarry x y c then 1 else 0) =
    (if x then 1 else 0) + (if y then 1 else 0) + (if c then 1 else 0) := by
  cases x <;> cases y <;> cases c <;> decide

def fullAddLeaf (res carry : K) (s c' : Bool) : TM2.Stmt (fun _ : K => Bool) Unit (Option Bool) :=
  if c' then
    .push res (fun _ => s) (.push carry (fun _ => true) (.load (fun _ => none) .halt))
  else
    .push res (fun _ => s) (.load (fun _ => none) .halt)

def fullAddStepStmt (a b res carry : K) : TM2.Stmt (fun _ : K => Bool) Unit (Option Bool) :=
  .pop a (fun _ ba => ba)
    (.branch (fun v => v == some true)
      (.pop b (fun _ bb => bb)
        (.branch (fun v => v == some true)
          (.pop carry (fun _ bc => bc)
            (.branch (fun v => v == some true)
              (fullAddLeaf res carry true true)
              (fullAddLeaf res carry false true)))
          (.pop carry (fun _ bc => bc)
            (.branch (fun v => v == some true)
              (fullAddLeaf res carry false true)
              (fullAddLeaf res carry true false)))))
      (.pop b (fun _ bb => bb)
        (.branch (fun v => v == some true)
          (.pop carry (fun _ bc => bc)
            (.branch (fun v => v == some true)
              (fullAddLeaf res carry false true)
              (fullAddLeaf res carry true false)))
          (.pop carry (fun _ bc => bc)
            (.branch (fun v => v == some true)
              (fullAddLeaf res carry true false)
              (fullAddLeaf res carry false false))))))

def fullAddStep (a b res carry : K) : Code K := Code.atomic (fullAddStepStmt a b res carry)

lemma fullAddLeaf_stepAux (res carry : K) (s c' : Bool) (hrc : res ≠ carry)
    (v : Option Bool) (S : K → List Bool) :
    TM2.stepAux (fullAddLeaf res carry s c') v (Function.update S carry []) =
      ⟨none, none, Function.update (Function.update S res (s :: S res)) carry
        (if c' then [true] else [])⟩ := by
  cases c' with
  | false =>
    simp only [fullAddLeaf, Bool.false_eq_true, ↓reduceIte, TM2.stepAux]
    congr 1; funext j
    simp only [Function.update_apply, hrc]
    split_ifs <;> simp_all
  | true =>
    simp only [fullAddLeaf, ↓reduceIte, TM2.stepAux]
    congr 1; funext j
    simp only [Function.update_apply, hrc, hrc.symm]
    split_ifs <;> simp_all

theorem fullAddStep_exec (a b res carry : K)
    (hab : a ≠ b) (har : a ≠ res) (hac : a ≠ carry)
    (hbr : b ≠ res) (hbc : b ≠ carry) (hrc : res ≠ carry)
    (c : Bool) (v : Option Bool) (S : K → List Bool)
    (hcarry : S carry = if c then [true] else []) :
    (fullAddStep a b res carry).Exec (v, S)
      (none, Function.update (Function.update (Function.update (Function.update S
        a (S a).tail) b (S b).tail)
        res (faSum ((S a).headD false) ((S b).headD false) c :: S res))
        carry (if faCarry ((S a).headD false) ((S b).headD false) c then [true] else [])) 1 := by
  have hstep : TM2.stepAux (fullAddStepStmt a b res carry) v S =
      ⟨none, none, Function.update (Function.update (Function.update (Function.update S
        a (S a).tail) b (S b).tail)
        res (faSum ((S a).headD false) ((S b).headD false) c :: S res))
        carry (if faCarry ((S a).headD false) ((S b).headD false) c then [true] else [])⟩ := by
    dsimp only [fullAddStepStmt, TM2.stepAux]
    cases ha : S a with
    | nil =>
      cases hb : S b with
      | nil =>
        cases c <;>
          simp [TM2.stepAux, Function.update_of_ne hab.symm, Function.update_of_ne hac.symm,
            Function.update_of_ne hbc.symm, Function.update_of_ne har.symm,
            Function.update_of_ne hbr.symm, Function.update_of_ne hrc.symm,
            ha, hb, hcarry, fullAddLeaf_stepAux _ _ _ _ hrc, faSum, faCarry]
      | cons y ys =>
        cases y <;> cases c <;>
          simp [TM2.stepAux, Function.update_of_ne hab.symm, Function.update_of_ne hac.symm,
            Function.update_of_ne hbc.symm, Function.update_of_ne har.symm,
            Function.update_of_ne hbr.symm, Function.update_of_ne hrc.symm,
            ha, hb, hcarry, fullAddLeaf_stepAux _ _ _ _ hrc, faSum, faCarry]
    | cons x xs =>
      cases hb : S b with
      | nil =>
        cases x <;> cases c <;>
          simp [TM2.stepAux, Function.update_of_ne hab.symm, Function.update_of_ne hac.symm,
            Function.update_of_ne hbc.symm, Function.update_of_ne har.symm,
            Function.update_of_ne hbr.symm, Function.update_of_ne hrc.symm,
            ha, hb, hcarry, fullAddLeaf_stepAux _ _ _ _ hrc, faSum, faCarry]
      | cons y ys =>
        cases x <;> cases y <;> cases c <;>
          simp [TM2.stepAux, Function.update_of_ne hab.symm, Function.update_of_ne hac.symm,
            Function.update_of_ne hbc.symm, Function.update_of_ne har.symm,
            Function.update_of_ne hbr.symm, Function.update_of_ne hrc.symm,
            ha, hb, hcarry, fullAddLeaf_stepAux _ _ _ _ hrc, faSum, faCarry]
  have h := Code.atomic_exec (fullAddStepStmt a b res carry) (v, S) (by rw [hstep])
  refine exec_congr h ?_ le_rfl
  simp [Code.effect, hstep]

lemma addLoop1_exec (a b res carry : K)
    (hab : a ≠ b) (har : a ≠ res) (hac : a ≠ carry)
    (hbr : b ≠ res) (hbc : b ≠ carry) (hrc : res ≠ carry)
    (c : Bool) (v : Option Bool) (S : K → List Bool)
    (hcarry : S carry = if c then [true] else []) :
    ∃ (res' : List Bool) (c' : Bool),
      res'.length = (S res).length + (S a).length ∧
      natOfBits res'.reverse + 2 ^ res'.length *
        (natOfBits ((S b).drop (S a).length) + if c' then (1 : ℕ) else 0) =
      natOfBits (S res).reverse + 2 ^ (S res).length *
        (natOfBits (S a) + natOfBits (S b) + if c then (1 : ℕ) else 0) ∧
      (Code.whilePeek a Option.isSome (fullAddStep a b res carry)).Exec (v, S)
        (none, Function.update (Function.update (Function.update (Function.update S
          a []) b ((S b).drop (S a).length)) res res') carry (if c' then [true] else []))
        (2 * (S a).length + 1) := by
  generalize hxs : S a = xs
  induction xs generalizing c v S with
  | nil =>
    refine ⟨S res, c, by simp [hxs], by simp [hxs, natOfBits], ?_⟩
    have h := Code.while_false a Option.isSome (fullAddStep a b res carry) (v, S) (by simp [hxs])
    refine exec_congr h ?_ (by omega)
    congr 1
    · simp [hxs]
    · funext j; simp only [Function.update_apply]; split_ifs <;> simp_all
  | cons x xs ih =>
    have hbody := fullAddStep_exec a b res carry hab har hac hbr hbc hrc c (S a).head? S hcarry
    let y := (S b).headD false
    let s := faSum x y c
    let c1 := faCarry x y c
    let S1 := Function.update (Function.update (Function.update (Function.update S
      a xs) b (S b).tail) res (s :: S res)) carry (if c1 then [true] else [])
    have hbody' : (fullAddStep a b res carry).Exec ((S a).head?, S) (none, S1) 1 := by
      refine exec_congr hbody ?_ le_rfl
      simp only [S1, s, c1, y, hxs, List.tail_cons, List.headD_cons]
    have hS1_a : S1 a = xs := by simp [S1, hab, har, hac]
    have hS1_b : S1 b = (S b).tail := by simp [S1, hbr, hbc]
    have hS1_res : S1 res = s :: S res := by simp [S1, hrc]
    have hS1_carry : S1 carry = if c1 then [true] else [] := by simp [S1]
    obtain ⟨res', c', hlen', hinv', htail⟩ := ih c1 none S1 hS1_carry hS1_a
    have hdrop : (S b).tail.drop xs.length = (S b).drop (xs.length + 1) := by
      cases S b <;> simp
    refine ⟨res', c', ?_, ?_, ?_⟩
    · rw [hlen', hS1_res, List.length_cons, List.length_cons]; omega
    · have hfa := fa_arith x y c
      have hb_eq : natOfBits (S b) = (if y then 1 else 0) + 2 * natOfBits (S b).tail := by
        cases hSb : S b <;> simp [y, hSb, natOfBits]
      rw [hS1_b, hS1_res, hdrop] at hinv'
      simp only [List.reverse_cons, natOfBits_append_singleton, List.length_reverse,
        List.length_cons, pow_succ] at hinv'
      simp only [List.length_cons]
      rw [hinv']
      simp only [natOfBits, hb_eq]
      have hmul : (if s then 1 else 0) + 2 * (if c1 then 1 else 0) =
          (if x then 1 else 0) + (if y then 1 else 0) + (if c then 1 else 0) := hfa
      have : 2 ^ (S res).length * ((if s then 1 else 0) + 2 * (if c1 then 1 else 0)) =
          2 ^ (S res).length * ((if x then 1 else 0) + (if y then 1 else 0) + (if c then 1 else 0)) := by
        rw [hmul]
      linarith
    · have h := Code.while_true a Option.isSome (fullAddStep a b res carry) (d := (v, S))
        (by simp [hxs]) hbody' htail
      refine exec_congr h ?_ (by simp; omega)
      congr 1
      funext j
      simp only [S1, hS1_b, hdrop, Function.update_apply]
      split_ifs <;> simp_all

lemma addLoop2_exec (a b res carry : K)
    (hab : a ≠ b) (har : a ≠ res) (hac : a ≠ carry)
    (hbr : b ≠ res) (hbc : b ≠ carry) (hrc : res ≠ carry)
    (c : Bool) (v : Option Bool) (S : K → List Bool)
    (ha : S a = []) (hcarry : S carry = if c then [true] else []) :
    ∃ (res' : List Bool) (c' : Bool),
      res'.length = (S res).length + (S b).length ∧
      natOfBits res'.reverse + 2 ^ res'.length * (if c' then (1 : ℕ) else 0) =
      natOfBits (S res).reverse + 2 ^ (S res).length * (natOfBits (S b) + if c then (1 : ℕ) else 0) ∧
      (Code.whilePeek b Option.isSome (fullAddStep a b res carry)).Exec (v, S)
        (none, Function.update (Function.update (Function.update S
          b []) res res') carry (if c' then [true] else []))
        (2 * (S b).length + 1) := by
  generalize hys : S b = ys
  induction ys generalizing c v S with
  | nil =>
    refine ⟨S res, c, by simp [hys], by simp [hys, natOfBits], ?_⟩
    have h := Code.while_false b Option.isSome (fullAddStep a b res carry) (v, S) (by simp [hys])
    refine exec_congr h ?_ (by omega)
    congr 1
    · simp [hys]
    · funext j; simp only [Function.update_apply]; split_ifs <;> simp_all
  | cons y ys ih =>
    have hbody := fullAddStep_exec a b res carry hab har hac hbr hbc hrc c (S b).head? S hcarry
    let s := faSum false y c
    let c1 := faCarry false y c
    let S1 := Function.update (Function.update (Function.update S
      b ys) res (s :: S res)) carry (if c1 then [true] else [])
    have hbody' : (fullAddStep a b res carry).Exec ((S b).head?, S) (none, S1) 1 := by
      refine exec_congr hbody ?_ le_rfl
      congr 1; funext j
      simp only [S1, s, c1, ha, hys, List.tail_nil, List.tail_cons, List.headD_nil,
        List.headD_cons, Function.update_apply]
      split_ifs <;> simp_all
    have hS1_a : S1 a = [] := by simp [S1, hab, har, hac, ha]
    have hS1_b : S1 b = ys := by simp [S1, hbr, hbc]
    have hS1_res : S1 res = s :: S res := by simp [S1, hrc]
    have hS1_carry : S1 carry = if c1 then [true] else [] := by simp [S1]
    obtain ⟨res', c', hlen', hinv', htail⟩ := ih c1 none S1 hS1_a hS1_carry hS1_b
    refine ⟨res', c', ?_, ?_, ?_⟩
    · rw [hlen', hS1_res, List.length_cons, List.length_cons]; omega
    · have hfa := fa_arith false y c
      rw [hS1_res] at hinv'
      simp only [List.reverse_cons, natOfBits_append_singleton, List.length_reverse,
        List.length_cons, pow_succ] at hinv'
      rw [hinv']
      simp only [natOfBits]
      have hmul : (if s then 1 else 0) + 2 * (if c1 then 1 else 0) =
          (if y then 1 else 0) + (if c then 1 else 0) := by simpa using hfa
      have : 2 ^ (S res).length * ((if s then 1 else 0) + 2 * (if c1 then 1 else 0)) =
          2 ^ (S res).length * ((if y then 1 else 0) + (if c then 1 else 0)) := by
        rw [hmul]
      linarith
    · have h := Code.while_true b Option.isSome (fullAddStep a b res carry) (d := (v, S))
        (by simp [hys]) hbody' htail
      refine exec_congr h ?_ (by simp; omega)
      congr 1
      funext j
      simp only [S1, Function.update_apply]
      split_ifs <;> simp_all

/-- In-place binary addition `a := bitsOfNat (natOfBits a + natOfBits b)`, consuming `b`
(requires `res = []`, `carry = []`). -/
def addCore (a b res carry : K) : Code K :=
  Code.seq (Code.whilePeek a Option.isSome (fullAddStep a b res carry))
    (Code.seq (Code.whilePeek b Option.isSome (fullAddStep a b res carry))
      (Code.seq (Code.ifPeek carry Option.isSome (moveBit carry res) noop)
        (Code.seq (stripLeadingFalse res) (revInto res a))))

theorem addCore_exec (a b res carry : K)
    (hab : a ≠ b) (har : a ≠ res) (hac : a ≠ carry)
    (hbr : b ≠ res) (hbc : b ≠ carry) (hrc : res ≠ carry)
    (v : Option Bool) (S : K → List Bool)
    (hres : S res = []) (hcarry : S carry = []) :
    (addCore a b res carry).Exec (v, S)
      (none, Function.update (Function.update S a (bitsOfNat (natOfBits (S a) + natOfBits (S b)))) b [])
      (6 * (S a).length + 6 * (S b).length + 10) := by
  obtain ⟨res1, c1, hlen1, hinv1, p1⟩ := addLoop1_exec a b res carry hab har hac hbr hbc hrc
    false v S (by simp [hcarry])
  let S1 := Function.update (Function.update (Function.update (Function.update S
    a []) b ((S b).drop (S a).length)) res res1) carry (if c1 then [true] else [])
  have hS1_a : S1 a = [] := by simp [S1, hab, har, hac]
  have hS1_b : S1 b = (S b).drop (S a).length := by simp [S1, hbr, hbc]
  have hS1_res : S1 res = res1 := by simp [S1, hrc]
  have hS1_carry : S1 carry = if c1 then [true] else [] := by simp [S1]
  obtain ⟨res2, c2, hlen2, hinv2, p2⟩ := addLoop2_exec a b res carry hab har hac hbr hbc hrc
    c1 none S1 hS1_a hS1_carry
  let S2 := Function.update (Function.update (Function.update S1
    b []) res res2) carry (if c2 then [true] else [])
  let res3 := if c2 then true :: res2 else res2
  have p3 : (Code.ifPeek carry Option.isSome (moveBit carry res) noop).Exec (none, S2)
      (none, Function.update (Function.update S2 carry []) res res3) 2 := by
    cases c2 with
    | false =>
      have hf := Code.ifPeek_false carry Option.isSome (moveBit carry res) noop (d := (none, S2))
        (by simp [S2]) (noop_exec _ S2)
      refine exec_congr hf ?_ le_rfl
      congr 1; funext j; simp only [S2, res3, Function.update_apply]; split_ifs <;> simp_all
    | true =>
      have ht := Code.ifPeek_true carry Option.isSome (moveBit carry res) noop (d := (none, S2))
        (by simp [S2]) (moveBit_exec carry res hrc.symm true [] _ S2 (by simp [S2]))
      refine exec_congr ht ?_ le_rfl
      congr 1; funext j; simp only [S2, res3, Function.update_apply, hrc]; split_ifs <;> simp_all
  let S3 := Function.update (Function.update S2 carry []) res res3
  have p4 := stripLeadingFalse_exec res none S3
  let S4 := Function.update S3 res (dropLeadingFalse (S3 res))
  have p5 := revInto_exec res a har.symm (dropLeadingFalse (S3 res)).head? S4
  have hval : natOfBits res3.reverse = natOfBits (S a) + natOfBits (S b) := by
    rw [hS1_res, hS1_b] at hinv2
    simp only [hres, List.reverse_nil, natOfBits, List.length_nil, pow_zero, one_mul, zero_add,
      Bool.false_eq_true, ↓reduceIte, add_zero] at hinv1
    cases c2 with
    | false =>
      simp only [res3, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hinv2 ⊢
      linarith
    | true =>
      simp only [res3, ↓reduceIte, List.reverse_cons, natOfBits_append_singleton, List.length_reverse,
        mul_one] at hinv2 ⊢
      linarith
  have hlen3 : res3.length ≤ (S a).length + (S b).length + 1 := by
    rw [hS1_res, hS1_b] at hlen2
    rw [hres, List.length_nil, zero_add] at hlen1
    have hdrop : ((S b).drop (S a).length).length ≤ (S b).length := by simp
    cases c2 <;> simp only [res3, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2
    (Code.seq_exec _ _ p3 (Code.seq_exec _ _ p4 p5)))) ?_ ?_
  · congr 1
    funext j
    simp only [S4, S3, S2, S1, Function.update_apply, har, har.symm, hbr, hrc, hrc.symm,
      hac, hbc, hab]
    split_ifs <;> simp_all [dropLeadingFalse_rev_eq_bitsOfNat, hval]
  · have hlen_S1b : (S1 b).length ≤ (S b).length := by simp [S1, hbr, hbc]
    have hlen_S3 : (S3 res).length = res3.length := by simp [S3]
    have hlen_S4 : (S4 res).length ≤ res3.length :=
      calc (S4 res).length = (dropLeadingFalse (S3 res)).length := by simp [S4]
        _ ≤ (S3 res).length := dropLeadingFalse_length_le _
        _ = res3.length := hlen_S3
    omega

/-! #### Binary Subtraction (`subCore`) and Less-Than (`ltCore`) -/

def fsDiff (x y br : Bool) : Bool := xor x (xor y br)
def fsBorrow (x y br : Bool) : Bool := (!x && (y || br)) || (y && br)

lemma fs_arith (x y br : Bool) :
    2 * (if fsBorrow x y br then 1 else 0) + (if x then 1 else 0) =
    (if fsDiff x y br then 1 else 0) + (if y then 1 else 0) + (if br then 1 else 0) := by
  cases x <;> cases y <;> cases br <;> decide

def fullSubStepStmt (a b res borrow : K) : TM2.Stmt (fun _ : K => Bool) Unit (Option Bool) :=
  .pop a (fun _ ba => ba)
    (.branch (fun v => v == some true)
      (.pop b (fun _ bb => bb)
        (.branch (fun v => v == some true)
          (.pop borrow (fun _ br => br)
            (.branch (fun v => v == some true)
              (fullAddLeaf res borrow true true)
              (fullAddLeaf res borrow false false)))
          (.pop borrow (fun _ br => br)
            (.branch (fun v => v == some true)
              (fullAddLeaf res borrow false false)
              (fullAddLeaf res borrow true false)))))
      (.pop b (fun _ bb => bb)
        (.branch (fun v => v == some true)
          (.pop borrow (fun _ br => br)
            (.branch (fun v => v == some true)
              (fullAddLeaf res borrow false true)
              (fullAddLeaf res borrow true true)))
          (.pop borrow (fun _ br => br)
            (.branch (fun v => v == some true)
              (fullAddLeaf res borrow true true)
              (fullAddLeaf res borrow false false))))))

def fullSubStep (a b res borrow : K) : Code K := Code.atomic (fullSubStepStmt a b res borrow)

theorem fullSubStep_exec (a b res borrow : K)
    (hab : a ≠ b) (har : a ≠ res) (hac : a ≠ borrow)
    (hbr : b ≠ res) (hbc : b ≠ borrow) (hrc : res ≠ borrow)
    (br : Bool) (v : Option Bool) (S : K → List Bool)
    (hborrow : S borrow = if br then [true] else []) :
    (fullSubStep a b res borrow).Exec (v, S)
      (none, Function.update (Function.update (Function.update (Function.update S
        a (S a).tail) b (S b).tail)
        res (fsDiff ((S a).headD false) ((S b).headD false) br :: S res))
        borrow (if fsBorrow ((S a).headD false) ((S b).headD false) br then [true] else [])) 1 := by
  have hstep : TM2.stepAux (fullSubStepStmt a b res borrow) v S =
      ⟨none, none, Function.update (Function.update (Function.update (Function.update S
        a (S a).tail) b (S b).tail)
        res (fsDiff ((S a).headD false) ((S b).headD false) br :: S res))
        borrow (if fsBorrow ((S a).headD false) ((S b).headD false) br then [true] else [])⟩ := by
    dsimp only [fullSubStepStmt, TM2.stepAux]
    cases ha : S a with
    | nil =>
      cases hb : S b with
      | nil =>
        cases br <;>
          simp [TM2.stepAux, Function.update_of_ne hab.symm, Function.update_of_ne hac.symm,
            Function.update_of_ne hbc.symm, Function.update_of_ne har.symm,
            Function.update_of_ne hbr.symm, Function.update_of_ne hrc.symm,
            ha, hb, hborrow, fullAddLeaf_stepAux _ _ _ _ hrc, fsDiff, fsBorrow]
      | cons y ys =>
        cases y <;> cases br <;>
          simp [TM2.stepAux, Function.update_of_ne hab.symm, Function.update_of_ne hac.symm,
            Function.update_of_ne hbc.symm, Function.update_of_ne har.symm,
            Function.update_of_ne hbr.symm, Function.update_of_ne hrc.symm,
            ha, hb, hborrow, fullAddLeaf_stepAux _ _ _ _ hrc, fsDiff, fsBorrow]
    | cons x xs =>
      cases hb : S b with
      | nil =>
        cases x <;> cases br <;>
          simp [TM2.stepAux, Function.update_of_ne hab.symm, Function.update_of_ne hac.symm,
            Function.update_of_ne hbc.symm, Function.update_of_ne har.symm,
            Function.update_of_ne hbr.symm, Function.update_of_ne hrc.symm,
            ha, hb, hborrow, fullAddLeaf_stepAux _ _ _ _ hrc, fsDiff, fsBorrow]
      | cons y ys =>
        cases x <;> cases y <;> cases br <;>
          simp [TM2.stepAux, Function.update_of_ne hab.symm, Function.update_of_ne hac.symm,
            Function.update_of_ne hbc.symm, Function.update_of_ne har.symm,
            Function.update_of_ne hbr.symm, Function.update_of_ne hrc.symm,
            ha, hb, hborrow, fullAddLeaf_stepAux _ _ _ _ hrc, fsDiff, fsBorrow]
  have h := Code.atomic_exec (fullSubStepStmt a b res borrow) (v, S) (by rw [hstep])
  refine exec_congr h ?_ le_rfl
  simp [Code.effect, hstep]

lemma subLoop1_exec (a b res borrow : K)
    (hab : a ≠ b) (har : a ≠ res) (hac : a ≠ borrow)
    (hbr : b ≠ res) (hbc : b ≠ borrow) (hrc : res ≠ borrow)
    (br : Bool) (v : Option Bool) (S : K → List Bool)
    (hborrow : S borrow = if br then [true] else []) :
    ∃ (res' : List Bool) (br' : Bool),
      res'.length = (S res).length + (S a).length ∧
      natOfBits res'.reverse + 2 ^ (S res).length * (natOfBits (S b) + if br then (1 : ℕ) else 0) =
      natOfBits (S res).reverse + 2 ^ (S res).length * natOfBits (S a) +
        2 ^ res'.length * (natOfBits ((S b).drop (S a).length) + if br' then (1 : ℕ) else 0) ∧
      (Code.whilePeek a Option.isSome (fullSubStep a b res borrow)).Exec (v, S)
        (none, Function.update (Function.update (Function.update (Function.update S
          a []) b ((S b).drop (S a).length)) res res') borrow (if br' then [true] else []))
        (2 * (S a).length + 1) := by
  generalize hxs : S a = xs
  induction xs generalizing br v S with
  | nil =>
    refine ⟨S res, br, by simp [hxs], by simp [hxs, natOfBits], ?_⟩
    have h := Code.while_false a Option.isSome (fullSubStep a b res borrow) (v, S) (by simp [hxs])
    refine exec_congr h ?_ (by omega)
    congr 1
    · simp [hxs]
    · funext j; simp only [Function.update_apply]; split_ifs <;> simp_all
  | cons x xs ih =>
    have hbody := fullSubStep_exec a b res borrow hab har hac hbr hbc hrc br (S a).head? S hborrow
    let y := (S b).headD false
    let d := fsDiff x y br
    let br1 := fsBorrow x y br
    let S1 := Function.update (Function.update (Function.update (Function.update S
      a xs) b (S b).tail) res (d :: S res)) borrow (if br1 then [true] else [])
    have hbody' : (fullSubStep a b res borrow).Exec ((S a).head?, S) (none, S1) 1 := by
      refine exec_congr hbody ?_ le_rfl
      simp only [S1, d, br1, y, hxs, List.tail_cons, List.headD_cons]
    have hS1_a : S1 a = xs := by simp [S1, hab, har, hac]
    have hS1_b : S1 b = (S b).tail := by simp [S1, hbr, hbc]
    have hS1_res : S1 res = d :: S res := by simp [S1, hrc]
    have hS1_borrow : S1 borrow = if br1 then [true] else [] := by simp [S1]
    obtain ⟨res', br', hlen', hinv', htail⟩ := ih br1 none S1 hS1_borrow hS1_a
    have hdrop : (S b).tail.drop xs.length = (S b).drop (xs.length + 1) := by
      cases S b <;> simp
    refine ⟨res', br', ?_, ?_, ?_⟩
    · rw [hlen', hS1_res, List.length_cons, List.length_cons]; omega
    · have hfs := fs_arith x y br
      have hb_eq : natOfBits (S b) = (if y then 1 else 0) + 2 * natOfBits (S b).tail := by
        cases hSb : S b <;> simp [y, hSb, natOfBits]
      rw [hS1_b, hS1_res, hdrop] at hinv'
      simp only [List.reverse_cons, natOfBits_append_singleton, List.length_reverse,
        List.length_cons, pow_succ] at hinv'
      simp only [List.length_cons, natOfBits, hb_eq]
      have hmul : 2 ^ (S res).length * (2 * (if br1 then 1 else 0) + (if x then 1 else 0)) =
          2 ^ (S res).length * ((if d then 1 else 0) + (if y then 1 else 0) + (if br then 1 else 0)) := by
        rw [hfs]
      linarith
    · have h := Code.while_true a Option.isSome (fullSubStep a b res borrow) (d := (v, S))
        (by simp [hxs]) hbody' htail
      refine exec_congr h ?_ (by simp; omega)
      congr 1
      funext j
      simp only [S1, hS1_b, hdrop, Function.update_apply]
      split_ifs <;> simp_all

lemma subLoop2_exec (a b res borrow : K)
    (hab : a ≠ b) (har : a ≠ res) (hac : a ≠ borrow)
    (hbr : b ≠ res) (hbc : b ≠ borrow) (hrc : res ≠ borrow)
    (br : Bool) (v : Option Bool) (S : K → List Bool)
    (ha : S a = []) (hborrow : S borrow = if br then [true] else []) :
    ∃ (res' : List Bool) (br' : Bool),
      res'.length = (S res).length + (S b).length ∧
      natOfBits res'.reverse + 2 ^ (S res).length * (natOfBits (S b) + if br then (1 : ℕ) else 0) =
      natOfBits (S res).reverse + 2 ^ res'.length * (if br' then (1 : ℕ) else 0) ∧
      (Code.whilePeek b Option.isSome (fullSubStep a b res borrow)).Exec (v, S)
        (none, Function.update (Function.update (Function.update S
          b []) res res') borrow (if br' then [true] else []))
        (2 * (S b).length + 1) := by
  generalize hys : S b = ys
  induction ys generalizing br v S with
  | nil =>
    refine ⟨S res, br, by simp [hys], by simp [hys, natOfBits], ?_⟩
    have h := Code.while_false b Option.isSome (fullSubStep a b res borrow) (v, S) (by simp [hys])
    refine exec_congr h ?_ (by omega)
    congr 1
    · simp [hys]
    · funext j; simp only [Function.update_apply]; split_ifs <;> simp_all
  | cons y ys ih =>
    have hbody := fullSubStep_exec a b res borrow hab har hac hbr hbc hrc br (S b).head? S hborrow
    let d := fsDiff false y br
    let br1 := fsBorrow false y br
    let S1 := Function.update (Function.update (Function.update S
      b ys) res (d :: S res)) borrow (if br1 then [true] else [])
    have hbody' : (fullSubStep a b res borrow).Exec ((S b).head?, S) (none, S1) 1 := by
      refine exec_congr hbody ?_ le_rfl
      congr 1; funext j
      simp only [S1, d, br1, ha, hys, List.tail_nil, List.tail_cons, List.headD_nil,
        List.headD_cons, Function.update_apply]
      split_ifs <;> simp_all
    have hS1_a : S1 a = [] := by simp [S1, hab, har, hac, ha]
    have hS1_b : S1 b = ys := by simp [S1, hbr, hbc]
    have hS1_res : S1 res = d :: S res := by simp [S1, hrc]
    have hS1_borrow : S1 borrow = if br1 then [true] else [] := by simp [S1]
    obtain ⟨res', br', hlen', hinv', htail⟩ := ih br1 none S1 hS1_a hS1_borrow hS1_b
    refine ⟨res', br', ?_, ?_, ?_⟩
    · rw [hlen', hS1_res, List.length_cons, List.length_cons]; omega
    · have hfs := fs_arith false y br
      rw [hS1_res] at hinv'
      simp only [List.reverse_cons, natOfBits_append_singleton, List.length_reverse,
        List.length_cons, pow_succ] at hinv'
      simp only [natOfBits]
      have hmul : 2 ^ (S res).length * (2 * (if br1 then 1 else 0)) =
          2 ^ (S res).length * ((if d then 1 else 0) + (if y then 1 else 0) + (if br then 1 else 0)) := by
        have : 2 * (if br1 then 1 else 0) = (if d then 1 else 0) + (if y then 1 else 0) + (if br then 1 else 0) := by
          simpa using hfs
        rw [this]
      linarith
    · have h := Code.while_true b Option.isSome (fullSubStep a b res borrow) (d := (v, S))
        (by simp [hys]) hbody' htail
      refine exec_congr h ?_ (by simp; omega)
      congr 1
      funext j
      simp only [S1, Function.update_apply]
      split_ifs <;> simp_all

/-- Shared subtraction/comparison engine. -/
def subEngine (a b res borrow : K) : Code K :=
  Code.seq (Code.whilePeek a Option.isSome (fullSubStep a b res borrow))
    (Code.whilePeek b Option.isSome (fullSubStep a b res borrow))

lemma subEngine_exec (a b res borrow : K)
    (hab : a ≠ b) (har : a ≠ res) (hac : a ≠ borrow)
    (hbr : b ≠ res) (hbc : b ≠ borrow) (hrc : res ≠ borrow)
    (v : Option Bool) (S : K → List Bool)
    (hres : S res = []) (hborrow : S borrow = []) :
    ∃ (res' : List Bool) (br' : Bool),
      res'.length ≤ (S a).length + (S b).length ∧
      (br' = decide (natOfBits (S a) < natOfBits (S b))) ∧
      (br' = false → natOfBits res'.reverse = natOfBits (S a) - natOfBits (S b)) ∧
      (subEngine a b res borrow).Exec (v, S)
        (none, Function.update (Function.update (Function.update (Function.update S
          a []) b []) res res') borrow (if br' then [true] else []))
        (2 * (S a).length + 2 * (S b).length + 2) := by
  obtain ⟨res1, br1, hlen1, hinv1, p1⟩ := subLoop1_exec a b res borrow hab har hac hbr hbc hrc
    false v S (by simp [hborrow])
  let S1 := Function.update (Function.update (Function.update (Function.update S
    a []) b ((S b).drop (S a).length)) res res1) borrow (if br1 then [true] else [])
  have hS1_a : S1 a = [] := by simp [S1, hab, har, hac]
  have hS1_b : S1 b = (S b).drop (S a).length := by simp [S1, hbr, hbc]
  have hS1_res : S1 res = res1 := by simp [S1, hrc]
  have hS1_borrow : S1 borrow = if br1 then [true] else [] := by simp [S1]
  obtain ⟨res2, br2, hlen2, hinv2, p2⟩ := subLoop2_exec a b res borrow hab har hac hbr hbc hrc
    br1 none S1 hS1_a hS1_borrow
  rw [hS1_res, hS1_b] at hlen2 hinv2
  simp only [hres, List.reverse_nil, natOfBits, List.length_nil, pow_zero, one_mul, zero_add,
    Bool.false_eq_true, ↓reduceIte, add_zero] at hinv1 hlen1
  have hcomb : natOfBits res2.reverse + natOfBits (S b) =
      natOfBits (S a) + 2 ^ res2.length * (if br2 then (1 : ℕ) else 0) := by linarith
  have hlt_pow : natOfBits res2.reverse < 2 ^ res2.length := by
    simpa [List.length_reverse] using natOfBits_lt_two_pow res2.reverse
  have hbr2 : br2 = decide (natOfBits (S a) < natOfBits (S b)) := by
    cases br2 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hcomb
      have : ¬ (natOfBits (S a) < natOfBits (S b)) := by omega
      simp [this]
    | true =>
      simp only [↓reduceIte, mul_one] at hcomb
      have : natOfBits (S a) < natOfBits (S b) := by omega
      simp [this]
  have hdiff : br2 = false → natOfBits res2.reverse = natOfBits (S a) - natOfBits (S b) := by
    intro hf; subst hf
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hcomb
    omega
  have hlen_le : res2.length ≤ (S a).length + (S b).length := by
    have hdrop : ((S b).drop (S a).length).length ≤ (S b).length := by simp
    omega
  refine ⟨res2, br2, hlen_le, hbr2, hdiff, ?_⟩
  refine exec_congr (Code.seq_exec _ _ p1 p2) ?_ ?_
  · congr 1; funext j; simp only [S1, Function.update_apply]; split_ifs <;> simp_all
  · have : (S1 b).length ≤ (S b).length := by simp [S1, hbr, hbc]
    omega

/-- Less-than comparison: consumes `a` and `b`, leaves `res = []`, writes
`bitsOfNat (if natOfBits a < natOfBits b then 1 else 0)` into `borrow` (requires `res = borrow = []`). -/
def ltCore (a b res borrow : K) : Code K :=
  Code.seq (subEngine a b res borrow) (clearStack res)

theorem ltCore_exec (a b res borrow : K)
    (hab : a ≠ b) (har : a ≠ res) (hac : a ≠ borrow)
    (hbr : b ≠ res) (hbc : b ≠ borrow) (hrc : res ≠ borrow)
    (v : Option Bool) (S : K → List Bool)
    (hres : S res = []) (hborrow : S borrow = []) :
    (ltCore a b res borrow).Exec (v, S)
      (none, Function.update (Function.update (Function.update S a []) b []) borrow
        (bitsOfNat (if natOfBits (S a) < natOfBits (S b) then 1 else 0)))
      (4 * (S a).length + 4 * (S b).length + 3) := by
  obtain ⟨res', br', hlen, hbr', _, p1⟩ := subEngine_exec a b res borrow
    hab har hac hbr hbc hrc v S hres hborrow
  let S1 := Function.update (Function.update (Function.update (Function.update S
    a []) b []) res res') borrow (if br' then [true] else [])
  have p2 := clearStack_exec res none S1
  refine exec_congr (Code.seq_exec _ _ p1 p2) ?_ ?_
  · congr 1; funext j
    simp only [S1, Function.update_apply, hbr']
    split_ifs <;> simp_all [bitsOfNat]
  · have : (S1 res).length = res'.length := by simp [S1, hrc]
    omega

/-- Truncating subtraction `a := bitsOfNat (natOfBits a - natOfBits b)`, consuming `b`
(requires `res = borrow = []`). -/
def subCore (a b res borrow : K) : Code K :=
  Code.seq (subEngine a b res borrow)
    (Code.ifPeek borrow Option.isSome
      (Code.seq (clearStack borrow) (clearStack res))
      (Code.seq (stripLeadingFalse res) (revInto res a)))

theorem subCore_exec (a b res borrow : K)
    (hab : a ≠ b) (har : a ≠ res) (hac : a ≠ borrow)
    (hbr : b ≠ res) (hbc : b ≠ borrow) (hrc : res ≠ borrow)
    (v : Option Bool) (S : K → List Bool)
    (hres : S res = []) (hborrow : S borrow = []) :
    (subCore a b res borrow).Exec (v, S)
      (none, Function.update (Function.update S a (bitsOfNat (natOfBits (S a) - natOfBits (S b)))) b [])
      (6 * (S a).length + 6 * (S b).length + 7) := by
  obtain ⟨res', br', hlen, hbr', hdiff, p1⟩ := subEngine_exec a b res borrow
    hab har hac hbr hbc hrc v S hres hborrow
  let S1 := Function.update (Function.update (Function.update (Function.update S
    a []) b []) res res') borrow (if br' then [true] else [])
  cases br' with
  | true =>
    have hlt : natOfBits (S a) < natOfBits (S b) := by
      have := hbr'.symm; simpa using this
    have hsub : natOfBits (S a) - natOfBits (S b) = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
    have q1 := clearStack_exec borrow (S1 borrow).head? S1
    let S2 := Function.update S1 borrow []
    have q2 := clearStack_exec res none S2
    have p2 := Code.ifPeek_true borrow Option.isSome
      (Code.seq (clearStack borrow) (clearStack res))
      (Code.seq (stripLeadingFalse res) (revInto res a))
      (d := (none, S1)) (by simp [S1]) (Code.seq_exec _ _ q1 q2)
    refine exec_congr (Code.seq_exec _ _ p1 p2) ?_ ?_
    · congr 1; funext j
      simp only [S2, S1, hsub, bitsOfNat, Function.update_apply]
      split_ifs <;> simp_all
    · have hb1 : (S1 borrow).length = 1 := by simp [S1]
      have hr2 : (S2 res).length = res'.length := by simp [S2, S1, hrc]
      omega
  | false =>
    have hval := hdiff rfl
    have q1 := stripLeadingFalse_exec res (S1 borrow).head? S1
    let S2 := Function.update S1 res (dropLeadingFalse (S1 res))
    have q2 := revInto_exec res a har.symm (dropLeadingFalse (S1 res)).head? S2
    have p2 := Code.ifPeek_false borrow Option.isSome
      (Code.seq (clearStack borrow) (clearStack res))
      (Code.seq (stripLeadingFalse res) (revInto res a))
      (d := (none, S1)) (by simp [S1]) (Code.seq_exec _ _ q1 q2)
    refine exec_congr (Code.seq_exec _ _ p1 p2) ?_ ?_
    · congr 1; funext j
      simp only [S2, S1, Function.update_apply, hrc, har, har.symm, hab, hbr, hac, hbc]
      split_ifs <;> simp_all [dropLeadingFalse_rev_eq_bitsOfNat, hval]
    · have hr1 : (S1 res).length = res'.length := by simp [S1, hrc]
      have hr2 : (S2 res).length ≤ res'.length :=
        calc (S2 res).length = (dropLeadingFalse (S1 res)).length := by simp [S2]
          _ ≤ (S1 res).length := dropLeadingFalse_length_le _
          _ = res'.length := hr1
      omega

/-- Equality on canonical binary numbers: consumes `a` and `b`, writes
`bitsOfNat (if m = n then 1 else 0)` into `res` (requires `res = []`). -/
def eqCore (a b res : K) : Code K := stackEqCore a b res

theorem eqCore_exec (a b res : K) (hab : a ≠ b) (har : a ≠ res) (hbr : b ≠ res)
    (m n : ℕ) (v : Option Bool) (S : K → List Bool)
    (ha : S a = bitsOfNat m) (hb : S b = bitsOfNat n) (hres : S res = []) :
    (eqCore a b res).Exec (v, S)
      (none, Function.update (Function.update (Function.update S a []) b []) res
        (bitsOfNat (if m = n then 1 else 0)))
      (2 * (bitsOfNat m).length + 2 * (bitsOfNat n).length + 5) := by
  have h := stackEqCore_exec a b res hab har hbr v S hres
  refine exec_congr h ?_ (by rw [ha, hb])
  congr 1; funext j
  by_cases hj : j = res
  · subst hj
    simp only [Function.update_self, ha, hb]
    by_cases hmn : m = n
    · subst hmn; simp [bitsOfNat]
    · have hne : bitsOfNat m ≠ bitsOfNat n := fun heq => hmn (bitsOfNat_injective heq)
      simp [hmn, hne, bitsOfNat]
  · simp [Function.update_of_ne hj]

/-! #### Binary Multiplication (`mulCore`) -/

/-- One iteration body of binary shift-and-add multiplication. -/
def mulBody (a b acc t1 t2 carry : K) : Code K :=
  Code.seq
    (Code.ifPeek a (fun o => o == some true)
      (Code.seq (copyStack b t1 t2) (addCore acc t1 t2 carry))
      noop)
    (Code.seq (dropBit a) (shlReg b))

/-- Binary multiplication: consumes `a` and `b`, writes `bitsOfNat (m * n)` into `acc`
(requires `acc = t1 = t2 = carry = []`). -/
def mulCore (a b acc t1 t2 carry : K) : Code K :=
  Code.seq (Code.whilePeek a Option.isSome (mulBody a b acc t1 t2 carry)) (clearStack b)

lemma mulLoop_exec (a b acc t1 t2 carry : K)
    (hab : a ≠ b) (haacc : a ≠ acc) (hat1 : a ≠ t1) (hat2 : a ≠ t2) (hac : a ≠ carry)
    (hbacc : b ≠ acc) (hbt1 : b ≠ t1) (hbt2 : b ≠ t2) (hbc : b ≠ carry)
    (hacct1 : acc ≠ t1) (hacct2 : acc ≠ t2) (haccc : acc ≠ carry)
    (ht12 : t1 ≠ t2) (ht1c : t1 ≠ carry) (ht2c : t2 ≠ carry)
    (k W : ℕ) (m n acc₀ : ℕ) (v : Option Bool) (S : K → List Bool)
    (ha : S a = bitsOfNat m) (hb : S b = bitsOfNat n) (hacc : S acc = bitsOfNat acc₀)
    (ht1 : S t1 = []) (ht2 : S t2 = []) (hcarry : S carry = [])
    (hka : (bitsOfNat m).length = k)
    (hWb : (bitsOfNat n).length ≤ W) (hWacc : (bitsOfNat acc₀).length ≤ W) :
    ∃ n_end, (bitsOfNat n_end).length ≤ W + k ∧
      (Code.whilePeek a Option.isSome (mulBody a b acc t1 t2 carry)).Exec (v, S)
        (none, Function.update (Function.update (Function.update S
          a []) b (bitsOfNat n_end)) acc (bitsOfNat (acc₀ + m * n)))
        (k * (16 * (W + k) + 18) + 1) := by
  induction k generalizing W m n acc₀ v S with
  | zero =>
    have hm0 : m = 0 := (bitsOfNat_eq_nil_iff m).mp (List.eq_nil_of_length_eq_zero hka)
    subst hm0
    refine ⟨n, by omega, ?_⟩
    have h := Code.while_false a Option.isSome (mulBody a b acc t1 t2 carry) (v, S)
      (by simp [ha, bitsOfNat])
    refine exec_congr h ?_ (by omega)
    congr 1
    · simp [ha, bitsOfNat]
    · funext j; simp only [Function.update_apply]; split_ifs <;> simp_all [bitsOfNat]
  | succ k ih =>
    have hm_pos : m ≠ 0 := by
      intro h0; subst h0; simp [bitsOfNat] at hka
    obtain ⟨m0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos
    have hlen_div : (bitsOfNat ((m0 + 1) / 2)).length = k := by
      unfold bitsOfNat at hka; simp only [List.length_cons] at hka; omega
    let bit := ((m0 + 1) % 2 == 1)
    let acc1 := if bit then acc₀ + n else acc₀
    have hp1 : (Code.ifPeek a (fun o => o == some true)
        (Code.seq (copyStack b t1 t2) (addCore acc t1 t2 carry)) noop).Exec
        ((S a).head?, S) (none, Function.update S acc (bitsOfNat acc1)) (16 * W + 14) := by
      cases hbit : bit with
      | false =>
        have hf := Code.ifPeek_false a (fun o => o == some true)
          (Code.seq (copyStack b t1 t2) (addCore acc t1 t2 carry)) noop (d := ((S a).head?, S))
          (by dsimp; rw [ha, bitsOfNat]; simp [bit, hbit]) (noop_exec _ S)
        refine exec_congr hf ?_ (by omega)
        congr 1; funext j; simp only [acc1, hbit, Bool.false_eq_true, ↓reduceIte,
          Function.update_apply]; split_ifs with hj
        · subst hj; exact hacc
        · rfl
      | true =>
        have q1 := copyStack_exec b t1 t2 hbt1 hbt2 ht12 ((S a).head?) S ht2
        let S1 := Function.update S t1 (S b)
        have q2 := addCore_exec acc t1 t2 carry hacct1 hacct2 haccc ht12 ht1c ht2c none S1
          (by simp [S1, ht12.symm, ht2]) (by simp [S1, ht1c.symm, hcarry])
        have ht := Code.ifPeek_true a (fun o => o == some true)
          (Code.seq (copyStack b t1 t2) (addCore acc t1 t2 carry)) noop (d := ((S a).head?, S))
          (by dsimp; rw [ha, bitsOfNat]; simp [bit, hbit]) (Code.seq_exec _ _ q1 q2)
        refine exec_congr ht ?_ ?_
        · congr 1; funext j
          simp only [S1, acc1, hbit, ↓reduceIte, Function.update_apply, hacct1,
            hacc, hb, natOfBits_bitsOfNat]
          split_ifs <;> simp_all
        · have h1 : (S1 acc).length = (bitsOfNat acc₀).length := by simp [S1, hacct1, hacc]
          have h2 : (S1 t1).length = (bitsOfNat n).length := by simp [S1, hb]
          rw [ht1, List.length_nil, hb]
          omega
    let S_acc := Function.update S acc (bitsOfNat acc1)
    have hp2 := shrReg_exec a (m0 + 1) none S_acc (by simp [S_acc, haacc, ha])
    let S_shr := Function.update S_acc a (bitsOfNat ((m0 + 1) / 2))
    have hp3 := shlReg_exec b n none S_shr (by simp [S_shr, S_acc, hab.symm, hbacc, hb])
    let S_next := Function.update S_shr b (bitsOfNat (2 * n))
    have hbody := Code.seq_exec _ _ hp1 (Code.seq_exec _ _ hp2 hp3)
    have hW_n' : (bitsOfNat (2 * n)).length ≤ W + 1 := by
      apply bitsOfNat_length_le_of_lt_two_pow
      have h1 : n < 2 ^ W := lt_two_pow_of_bitsOfNat_length_le hWb
      rw [pow_succ]; omega
    have hW_acc' : (bitsOfNat acc1).length ≤ W + 1 := by
      apply bitsOfNat_length_le_of_lt_two_pow
      have h1 : n < 2 ^ W := lt_two_pow_of_bitsOfNat_length_le hWb
      have h2 : acc₀ < 2 ^ W := lt_two_pow_of_bitsOfNat_length_le hWacc
      rw [pow_succ]; cases hbit : bit <;> simp [acc1, hbit] <;> omega
    obtain ⟨n_end, hn_end, htail⟩ := ih (W + 1) ((m0 + 1) / 2) (2 * n) acc1 none S_next
      (by simp [S_next, S_shr, hab])
      (by simp [S_next])
      (by simp [S_next, S_shr, S_acc, hbacc.symm, haacc.symm])
      (by simp [S_next, S_shr, S_acc, hbt1.symm, hat1.symm, hacct1.symm, ht1])
      (by simp [S_next, S_shr, S_acc, hbt2.symm, hat2.symm, hacct2.symm, ht2])
      (by simp [S_next, S_shr, S_acc, hbc.symm, hac.symm, haccc.symm, hcarry])
      hlen_div hW_n' hW_acc'
    have harith : acc1 + (m0 + 1) / 2 * (2 * n) = acc₀ + (m0 + 1) * n := by
      have hmod : (m0 + 1) % 2 = 0 ∨ (m0 + 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one (m0 + 1)
      rcases hmod with hm | hm
      · have hdiv : (m0 + 1) = 2 * ((m0 + 1) / 2) := by omega
        simp only [acc1, bit, hm, beq_iff_eq, zero_ne_one, ↓reduceIte]
        calc acc₀ + (m0 + 1) / 2 * (2 * n) = acc₀ + 2 * ((m0 + 1) / 2) * n := by ring
          _ = acc₀ + (m0 + 1) * n := by rw [← hdiv]
      · have hdiv : (m0 + 1) = 2 * ((m0 + 1) / 2) + 1 := by omega
        simp only [acc1, bit, hm, beq_self_eq_true, ↓reduceIte]
        calc acc₀ + n + (m0 + 1) / 2 * (2 * n) = acc₀ + (2 * ((m0 + 1) / 2) + 1) * n := by ring
          _ = acc₀ + (m0 + 1) * n := by rw [← hdiv]
    refine ⟨n_end, by omega, ?_⟩
    have h := Code.while_true a Option.isSome (mulBody a b acc t1 t2 carry) (d := (v, S))
      (by simp [ha, bitsOfNat]) hbody htail
    refine exec_congr h ?_ ?_
    · congr 1; funext j
      simp only [S_next, S_shr, S_acc, harith, Function.update_apply]
      split_ifs <;> simp_all
    · nlinarith

theorem mulCore_exec (a b acc t1 t2 carry : K)
    (hab : a ≠ b) (haacc : a ≠ acc) (hat1 : a ≠ t1) (hat2 : a ≠ t2) (hac : a ≠ carry)
    (hbacc : b ≠ acc) (hbt1 : b ≠ t1) (hbt2 : b ≠ t2) (hbc : b ≠ carry)
    (hacct1 : acc ≠ t1) (hacct2 : acc ≠ t2) (haccc : acc ≠ carry)
    (ht12 : t1 ≠ t2) (ht1c : t1 ≠ carry) (ht2c : t2 ≠ carry)
    (B m n : ℕ) (v : Option Bool) (S : K → List Bool)
    (ha : S a = bitsOfNat m) (hb : S b = bitsOfNat n)
    (hacc : S acc = []) (ht1 : S t1 = []) (ht2 : S t2 = []) (hcarry : S carry = [])
    (hBa : (bitsOfNat m).length ≤ B) (hBb : (bitsOfNat n).length ≤ B) :
    (mulCore a b acc t1 t2 carry).Exec (v, S)
      (none, Function.update (Function.update (Function.update S
        a []) b []) acc (bitsOfNat (m * n)))
      (36 * (B + 1) ^ 2) := by
  obtain ⟨n_end, hn_end, p1⟩ := mulLoop_exec a b acc t1 t2 carry
    hab haacc hat1 hat2 hac hbacc hbt1 hbt2 hbc hacct1 hacct2 haccc ht12 ht1c ht2c
    (bitsOfNat m).length B m n 0 v S ha hb (by simpa [bitsOfNat] using hacc) ht1 ht2 hcarry rfl hBb (by simp [bitsOfNat])
  let S1 := Function.update (Function.update (Function.update S
    a []) b (bitsOfNat n_end)) acc (bitsOfNat (0 + m * n))
  have p2 := clearStack_exec b none S1
  refine exec_congr (Code.seq_exec _ _ p1 p2) ?_ ?_
  · congr 1; funext j
    simp only [S1, zero_add, Function.update_apply]
    split_ifs <;> simp_all
  · have hlen : (S1 b).length ≤ B + (bitsOfNat m).length := by
      simp only [S1, Function.update_apply, hbacc, ↓reduceIte]; exact hn_end
    nlinarith

/-! #### Binary Division and Modulo (`divModCore`) -/

/-- One iteration body of restoring binary long division. -/
def divModBody (b q r aRev t1 t2 t3 t4 : K) : Code K :=
  Code.seq
    (Code.ifPeek aRev (fun o => o == some true)
      (Code.seq (dropBit aRev) (pushBit r true))
      (Code.seq (dropBit aRev) (shlReg r)))
    (Code.seq (copyStack r t1 t4)
      (Code.seq (copyStack b t2 t4)
        (Code.seq (ltCore t1 t2 t3 t4)
          (Code.ifPeek t4 Option.isSome
            (Code.seq (clearStack t4) (shlReg q))
            (Code.seq (copyStack b t1 t3)
              (Code.seq (subCore r t1 t2 t3) (pushBit q true)))))))

/-- Binary Euclidean division & modulo: consumes `a` and `b`, writes
`q = bitsOfNat (m / n)`, `r = bitsOfNat (m % n)` (with `m / 0 = 0`, `m % 0 = m`),
requiring all other 7 scratch stacks `= []`. -/
def divModCore (a b q r aRev t1 t2 t3 t4 : K) : Code K :=
  Code.ifPeek b Option.isSome
    (Code.seq (revInto a aRev)
      (Code.seq (Code.whilePeek aRev Option.isSome (divModBody b q r aRev t1 t2 t3 t4))
        (clearStack b)))
    (Code.seq (revInto a t1) (revInto t1 r))

lemma divModLoop_exec (b q r aRev t1 t2 t3 t4 : K)
    (hbq : b ≠ q) (hbr : b ≠ r) (hba : b ≠ aRev) (hbt1 : b ≠ t1) (hbt2 : b ≠ t2) (hbt3 : b ≠ t3) (hbt4 : b ≠ t4)
    (hqr : q ≠ r) (hqa : q ≠ aRev) (hqt1 : q ≠ t1) (hqt2 : q ≠ t2) (hqt3 : q ≠ t3) (hqt4 : q ≠ t4)
    (hra : r ≠ aRev) (hrt1 : r ≠ t1) (hrt2 : r ≠ t2) (hrt3 : r ≠ t3) (hrt4 : r ≠ t4)
    (hat1 : aRev ≠ t1) (hat2 : aRev ≠ t2) (hat3 : aRev ≠ t3) (hat4 : aRev ≠ t4)
    (ht12 : t1 ≠ t2) (ht13 : t1 ≠ t3) (ht14 : t1 ≠ t4)
    (ht23 : t2 ≠ t3) (ht24 : t2 ≠ t4) (ht34 : t3 ≠ t4)
    (B m n : ℕ) (hn : 0 < n) (hBn : (bitsOfNat n).length ≤ B)
    (rem : List Bool) (q₀ r₀ : ℕ) (v : Option Bool) (S : K → List Bool)
    (hb : S b = bitsOfNat n) (hq : S q = bitsOfNat q₀) (hr : S r = bitsOfNat r₀)
    (haRev : S aRev = rem)
    (ht1 : S t1 = []) (ht2 : S t2 = []) (ht3 : S t3 = []) (ht4 : S t4 = [])
    (hr_lt : r₀ < n)
    (hinv : (q₀ * n + r₀) * 2 ^ rem.length + natOfBits rem.reverse = m) :
    (Code.whilePeek aRev Option.isSome (divModBody b q r aRev t1 t2 t3 t4)).Exec (v, S)
      (none, Function.update (Function.update (Function.update S
        aRev []) q (bitsOfNat (m / n))) r (bitsOfNat (m % n)))
      (rem.length * (36 * B + 60) + 1) := by
  induction rem generalizing q₀ r₀ v S with
  | nil =>
    simp only [List.length_nil, pow_zero, mul_one, List.reverse_nil, natOfBits, add_zero] at hinv
    have hq_eq : q₀ = m / n := by
      have h1 : (q₀ * n + r₀) / n = q₀ := by
        rw [Nat.mul_comm q₀ n, Nat.mul_add_div hn, Nat.div_eq_of_lt hr_lt, add_zero]
      rw [← hinv, h1]
    have hr_eq : r₀ = m % n := by
      have h1 : (q₀ * n + r₀) % n = r₀ := Nat.mul_add_mod_of_lt hr_lt
      rw [← hinv, h1]
    have h := Code.while_false aRev Option.isSome (divModBody b q r aRev t1 t2 t3 t4) (v, S)
      (by simp [haRev])
    refine exec_congr h ?_ (by omega)
    congr 1
    · simp [haRev]
    · funext j; simp only [Function.update_apply]; split_ifs <;> simp_all
  | cons bit rem ih =>
    let r1 := 2 * r₀ + if bit then 1 else 0
    have hr0_len : (bitsOfNat r₀).length ≤ B :=
      (bitsOfNat_length_mono (Nat.le_of_lt hr_lt)).trans hBn
    have hr1_len : (bitsOfNat r1).length ≤ B + 1 := by
      apply bitsOfNat_length_le_of_lt_two_pow
      have hn_lt : n < 2 ^ B := lt_two_pow_of_bitsOfNat_length_le hBn
      rw [pow_succ]; cases bit <;> simp only [r1, Bool.false_eq_true, ↓reduceIte] <;> omega
    -- Step 1: shift bit from aRev into r
    have p1 : (Code.ifPeek aRev (fun o => o == some true)
        (Code.seq (dropBit aRev) (pushBit r true))
        (Code.seq (dropBit aRev) (shlReg r))).Exec ((S aRev).head?, S)
        (none, Function.update (Function.update S aRev rem) r (bitsOfNat r1)) 4 := by
      cases bit with
      | true =>
        have d1 := dropBit_exec aRev (S aRev).head? S
        let Sa := Function.update S aRev (S aRev).tail
        have d2 := pushBit_exec r true none Sa
        have ht := Code.ifPeek_true aRev (fun o => o == some true)
          (Code.seq (dropBit aRev) (pushBit r true))
          (Code.seq (dropBit aRev) (shlReg r))
          (d := ((S aRev).head?, S))
          (by simp [haRev]) (Code.seq_exec _ _ d1 d2)
        refine exec_congr ht ?_ (by omega)
        congr 1; funext j; simp only [Sa, r1, ↓reduceIte, Function.update_apply]
        split_ifs with h1 h2
        · subst h1; rw [hr, bitsOfNat_two_mul_add_one]
        · subst h2; simp [haRev]
        · rfl
      | false =>
        have d1 := dropBit_exec aRev (S aRev).head? S
        let Sa := Function.update S aRev (S aRev).tail
        have d2 := shlReg_exec r r₀ none Sa (by simp [Sa, hra, hr])
        have hf := Code.ifPeek_false aRev (fun o => o == some true)
          (Code.seq (dropBit aRev) (pushBit r true))
          (Code.seq (dropBit aRev) (shlReg r))
          (d := ((S aRev).head?, S))
          (by simp [haRev]) (Code.seq_exec _ _ d1 d2)
        refine exec_congr hf ?_ (by omega)
        congr 1; funext j; simp only [Sa, r1, Bool.false_eq_true, ↓reduceIte, add_zero, Function.update_apply]
        split_ifs with h1 h2
        · subst h1; rfl
        · subst h2; simp [haRev]
        · rfl
    let S1 := Function.update (Function.update S aRev rem) r (bitsOfNat r1)
    -- Step 2: copy r to t1
    have p2 := copyStack_exec r t1 t4 hrt1 hrt4 ht14 none S1
      (by simp [S1, hrt4.symm, hat4.symm, ht4])
    let S2 := Function.update S1 t1 (S1 r)
    -- Step 3: copy b to t2
    have p3 := copyStack_exec b t2 t4 hbt2 hbt4 ht24 none S2
      (by simp [S2, S1, ht14.symm, hrt4.symm, hat4.symm, ht4])
    let S3 := Function.update S2 t2 (S2 b)
    -- Step 4: ltCore t1 t2 t3 t4
    have p4 := ltCore_exec t1 t2 t3 t4 ht12 ht13 ht14 ht23 ht24 ht34 none S3
      (by simp [S3, S2, S1, ht23.symm, ht13.symm, hrt3.symm, hat3.symm, ht3])
      (by simp [S3, S2, S1, ht24.symm, ht14.symm, hrt4.symm, hat4.symm, ht4])
    have hS3_t1 : S3 t1 = bitsOfNat r1 := by simp [S3, S2, S1, ht12]
    have hS3_t2 : S3 t2 = bitsOfNat n := by simp [S3, S2, S1, hbt1, hbr, hba, hb]
    let S4 := Function.update (Function.update (Function.update S3 t1 []) t2 []) t4
      (bitsOfNat (if natOfBits (S3 t1) < natOfBits (S3 t2) then 1 else 0))
    -- Step 5: branch on t4 (r1 < n)
    let q' := if r1 < n then 2 * q₀ else 2 * q₀ + 1
    let r' := if r1 < n then r1 else r1 - n
    have p5 : (Code.ifPeek t4 Option.isSome
        (Code.seq (clearStack t4) (shlReg q))
        (Code.seq (copyStack b t1 t3)
          (Code.seq (subCore r t1 t2 t3) (pushBit q true)))).Exec (none, S4)
        (none, Function.update (Function.update (Function.update S4 t4 []) q (bitsOfNat q'))
          r (bitsOfNat r')) (16 * B + 25) := by
      by_cases hlt : r1 < n
      · have hS4_t4 : S4 t4 = [true] := by
          simp [S4, hS3_t1, hS3_t2, natOfBits_bitsOfNat, hlt, bitsOfNat]
        have q1 := clearStack_exec t4 (S4 t4).head? S4
        let S5 := Function.update S4 t4 []
        have q2 := shlReg_exec q q₀ none S5
          (by simp [S5, S4, S3, S2, S1, hqt4, hqt2, hqt1, hqr, hqa, hq])
        have ht := Code.ifPeek_true t4 Option.isSome
          (Code.seq (clearStack t4) (shlReg q))
          (Code.seq (copyStack b t1 t3)
            (Code.seq (subCore r t1 t2 t3) (pushBit q true)))
          (d := (none, S4)) (by simp [hS4_t4]) (Code.seq_exec _ _ q1 q2)
        refine exec_congr ht ?_ (by rw [hS4_t4]; simp)
        congr 1; funext j
        by_cases hj1 : j = r
        · subst hj1
          simp [S5, S4, S3, S2, S1, hqr.symm, hrt4, hrt2, hrt1, r', hlt]
        · by_cases hj2 : j = q
          · subst hj2; simp [S5, q', hlt, hqr]
          · by_cases hj3 : j = t4
            · subst hj3; simp [S5, hj1, hj2]
            · simp [S5, hj1, hj2, hj3]
      · have hS4_t4 : S4 t4 = [] := by
          simp [S4, hS3_t1, hS3_t2, natOfBits_bitsOfNat, hlt, bitsOfNat]
        have q1 := copyStack_exec b t1 t3 hbt1 hbt3 ht13 (S4 t4).head? S4
          (by simp [S4, S3, S2, S1, ht34, ht23.symm, ht13.symm, hrt3.symm, hat3.symm, ht3])
        let S5 := Function.update S4 t1 (S4 b)
        have hS5_r : S5 r = bitsOfNat r1 := by simp [S5, S4, S3, S2, S1, hrt1, hrt4, hrt2]
        have hS5_t1 : S5 t1 = bitsOfNat n := by simp [S5, S4, S3, S2, S1, hbt4, hbt2, hbt1, hbr, hba, hb]
        have q2 := subCore_exec r t1 t2 t3 hrt1 hrt2 hrt3 ht12 ht13 ht23 none S5
          (by simp [S5, S4, ht12.symm, ht24])
          (by simp [S5, S4, S3, S2, S1, ht13.symm, ht34, ht23.symm, hrt3.symm, hat3.symm, ht3])
        let S6 := Function.update (Function.update S5 r
          (bitsOfNat (natOfBits (S5 r) - natOfBits (S5 t1)))) t1 []
        have q3 := pushBit_exec q true none S6
        have hf := Code.ifPeek_false t4 Option.isSome
          (Code.seq (clearStack t4) (shlReg q))
          (Code.seq (copyStack b t1 t3)
            (Code.seq (subCore r t1 t2 t3) (pushBit q true)))
          (d := (none, S4)) (by simp [hS4_t4]) (Code.seq_exec _ _ q1 (Code.seq_exec _ _ q2 q3))
        refine exec_congr hf ?_ ?_
        · congr 1; funext j
          by_cases hj1 : j = r
          · subst hj1
            simp only [S6, Function.update_apply, hqr.symm, hrt1, ↓reduceIte, hS5_r, hS5_t1,
              natOfBits_bitsOfNat, r', hlt]
          · by_cases hj2 : j = q
            · subst hj2
              have hS6_q : S6 j = bitsOfNat q₀ := by
                simp [S6, S5, S4, S3, S2, S1, hqt1, hqr, hqt4, hqt2, hqa, hq]
              simp only [Function.update_apply, hj1, ↓reduceIte, hS6_q, q', hlt]
              exact (bitsOfNat_two_mul_add_one q₀).symm
            · by_cases hj3 : j = t4
              · subst hj3; simp [S6, S5, hqt4.symm, ht14.symm, hrt4.symm, hS4_t4]
              · by_cases hj4 : j = t1
                · subst hj4; simp [S6, S4, hj1, hj2, hj3, ht12]
                · simp [S6, S5, hj1, hj2, hj3, hj4]
        · have h1 : (S4 t1).length = 0 := by simp [S4, ht14, ht12]
          have h2 : (S4 b).length ≤ B := by
            simp only [S4, S3, S2, S1, Function.update_apply, hbt4, hbt2, hbt1, hbr, hba,
              ↓reduceIte, hb]; exact hBn
          have h3 : (S5 r).length ≤ B + 1 := by rw [hS5_r]; exact hr1_len
          have h4 : (S5 t1).length ≤ B := by rw [hS5_t1]; exact hBn
          omega
    let S_next := Function.update (Function.update (Function.update S4 t4 []) q (bitsOfNat q'))
      r (bitsOfNat r')
    have hbody := Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2
      (Code.seq_exec _ _ p3 (Code.seq_exec _ _ p4 p5)))
    have hr'_lt : r' < n := by
      by_cases hlt : r1 < n
      · simp [r', hlt]
      · simp only [r', hlt, ↓reduceIte]
        cases bit <;> simp [r1] at hlt ⊢ <;> omega
    have hinv' : (q' * n + r') * 2 ^ rem.length + natOfBits rem.reverse = m := by
      simp only [List.length_cons, pow_succ, List.reverse_cons, natOfBits_append_singleton,
        List.length_reverse] at hinv
      by_cases hlt : r1 < n
      · simp only [q', r', hlt, ↓reduceIte]
        have : (2 * q₀ * n + r1) * 2 ^ rem.length + natOfBits rem.reverse =
            (q₀ * n + r₀) * (2 ^ rem.length * 2) +
              (natOfBits rem.reverse + 2 ^ rem.length * (if bit then 1 else 0)) := by
          simp only [r1]; ring
        linarith
      · simp only [q', r', hlt, ↓reduceIte]
        have hle : n ≤ r1 := Nat.le_of_not_lt hlt
        have hstep_eq : (2 * q₀ + 1) * n + (r1 - n) = 2 * q₀ * n + r1 := by
          have : (2 * q₀ + 1) * n = 2 * q₀ * n + n := by ring
          omega
        rw [hstep_eq]
        have : (2 * q₀ * n + r1) * 2 ^ rem.length + natOfBits rem.reverse =
            (q₀ * n + r₀) * (2 ^ rem.length * 2) +
              (natOfBits rem.reverse + 2 ^ rem.length * (if bit then 1 else 0)) := by
          simp only [r1]; ring
        linarith
    have htail := ih q' r' none S_next
      (by simp [S_next, S4, S3, S2, S1, hbr, hbq, hbt4, hbt2, hbt1, hba, hb])
      (by simp [S_next, hqr])
      (by simp [S_next])
      (by simp [S_next, S4, S3, S2, S1, hra.symm, hqa.symm, hat4, hat2, hat1])
      (by simp [S_next, S4, hrt1.symm, hqt1.symm, ht14, ht12])
      (by simp [S_next, S4, hrt2.symm, hqt2.symm, ht24])
      (by simp [S_next, S4, S3, S2, S1, hrt3.symm, hqt3.symm, ht34, ht23.symm, ht13.symm, hat3.symm, ht3])
      (by simp [S_next, hrt4.symm, hqt4.symm])
      hr'_lt hinv'
    have h := Code.while_true aRev Option.isSome (divModBody b q r aRev t1 t2 t3 t4) (d := (v, S))
      (by simp [haRev]) hbody htail
    refine exec_congr h ?_ ?_
    · congr 1; funext j
      simp only [S_next, S4, S3, S2, S1, Function.update_apply]
      split_ifs <;> simp_all
    · have h1 : (S1 t1).length = 0 := by simp [S1, hrt1.symm, hat1.symm, ht1]
      have h2 : (S1 r).length ≤ B + 1 := by simp only [S1, Function.update_self]; exact hr1_len
      have h3 : (S2 t2).length = 0 := by simp [S2, S1, ht12.symm, hrt2.symm, hat2.symm, ht2]
      have h4 : (S2 b).length ≤ B := by simp only [S2, S1, Function.update_apply, hbt1, hbr, hba, ↓reduceIte, hb]; exact hBn
      have h5 : (S3 t1).length ≤ B + 1 := by rw [hS3_t1]; exact hr1_len
      have h6 : (S3 t2).length ≤ B := by rw [hS3_t2]; exact hBn
      simp only [List.length_cons]
      nlinarith

theorem divModCore_exec (a b q r aRev t1 t2 t3 t4 : K)
    (hab : a ≠ b) (haq : a ≠ q) (har : a ≠ r) (haa : a ≠ aRev)
    (hat1 : a ≠ t1) (hat2 : a ≠ t2) (hat3 : a ≠ t3) (hat4 : a ≠ t4)
    (hbq : b ≠ q) (hbr : b ≠ r) (hba : b ≠ aRev)
    (hbt1 : b ≠ t1) (hbt2 : b ≠ t2) (hbt3 : b ≠ t3) (hbt4 : b ≠ t4)
    (hqr : q ≠ r) (hqa : q ≠ aRev) (hqt1 : q ≠ t1) (hqt2 : q ≠ t2) (hqt3 : q ≠ t3) (hqt4 : q ≠ t4)
    (hra : r ≠ aRev) (hrt1 : r ≠ t1) (hrt2 : r ≠ t2) (hrt3 : r ≠ t3) (hrt4 : r ≠ t4)
    (haat1 : aRev ≠ t1) (haat2 : aRev ≠ t2) (haat3 : aRev ≠ t3) (haat4 : aRev ≠ t4)
    (ht12 : t1 ≠ t2) (ht13 : t1 ≠ t3) (ht14 : t1 ≠ t4)
    (ht23 : t2 ≠ t3) (ht24 : t2 ≠ t4) (ht34 : t3 ≠ t4)
    (B m n : ℕ) (v : Option Bool) (S : K → List Bool)
    (ha : S a = bitsOfNat m) (hb : S b = bitsOfNat n)
    (hq : S q = []) (hr : S r = []) (haRev : S aRev = [])
    (ht1 : S t1 = []) (ht2 : S t2 = []) (ht3 : S t3 = []) (ht4 : S t4 = [])
    (hBa : (bitsOfNat m).length ≤ B) (hBn : (bitsOfNat n).length ≤ B) :
    (divModCore a b q r aRev t1 t2 t3 t4).Exec (v, S)
      (none, Function.update (Function.update (Function.update (Function.update S
        a []) b []) q (bitsOfNat (m / n))) r (bitsOfNat (m % n)))
      (60 * (B + 1) ^ 2) := by
  cases n with
  | zero =>
    have q1 := revInto_exec a t1 hat1 (S b).head? S
    let S1 := Function.update (Function.update S a []) t1 ((S a).reverse ++ S t1)
    have q2 := revInto_exec t1 r hrt1.symm none S1
    have hf := Code.ifPeek_false b Option.isSome
      (Code.seq (revInto a aRev)
        (Code.seq (Code.whilePeek aRev Option.isSome (divModBody b q r aRev t1 t2 t3 t4))
          (clearStack b)))
      (Code.seq (revInto a t1) (revInto t1 r))
      (d := (v, S)) (by simp [hb, bitsOfNat]) (Code.seq_exec _ _ q1 q2)
    refine exec_congr hf ?_ ?_
    · congr 1; funext j
      simp only [S1, Nat.div_zero, Nat.mod_zero, Function.update_apply,
        ht1, hr, List.append_nil]
      split_ifs <;> simp_all [bitsOfNat]
    · have h1 : (S1 t1).length = (bitsOfNat m).length := by simp [S1, ha, ht1]
      rw [ha]; nlinarith
  | succ n =>
    have p1 := revInto_exec a aRev haa (S b).head? S
    let S1 := Function.update (Function.update S a []) aRev ((S a).reverse ++ S aRev)
    have p2 := divModLoop_exec b q r aRev t1 t2 t3 t4
      hbq hbr hba hbt1 hbt2 hbt3 hbt4
      hqr hqa hqt1 hqt2 hqt3 hqt4
      hra hrt1 hrt2 hrt3 hrt4
      haat1 haat2 haat3 haat4
      ht12 ht13 ht14 ht23 ht24 ht34
      B m (n + 1) (Nat.succ_pos n) hBn (bitsOfNat m).reverse 0 0 none S1
      (by simp [S1, hba, hab.symm, hb])
      (by simp [S1, hqa, haq.symm, hq, bitsOfNat])
      (by simp [S1, hra, har.symm, hr, bitsOfNat])
      (by simp [S1, ha, haRev])
      (by simp [S1, haat1.symm, hat1.symm, ht1])
      (by simp [S1, haat2.symm, hat2.symm, ht2])
      (by simp [S1, haat3.symm, hat3.symm, ht3])
      (by simp [S1, haat4.symm, hat4.symm, ht4])
      (Nat.succ_pos n)
      (by simp [natOfBits_bitsOfNat])
    let S2 := Function.update (Function.update (Function.update S1
      aRev []) q (bitsOfNat (m / (n + 1)))) r (bitsOfNat (m % (n + 1)))
    have p3 := clearStack_exec b none S2
    have ht := Code.ifPeek_true b Option.isSome
      (Code.seq (revInto a aRev)
        (Code.seq (Code.whilePeek aRev Option.isSome (divModBody b q r aRev t1 t2 t3 t4))
          (clearStack b)))
      (Code.seq (revInto a t1) (revInto t1 r))
      (d := (v, S)) (by simp [hb, bitsOfNat]) (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2 p3))
    refine exec_congr ht ?_ ?_
    · congr 1; funext j
      simp only [S2, S1, Function.update_apply]
      split_ifs <;> simp_all
    · have h2 : (S2 b).length ≤ B := by
        simp only [S2, S1, Function.update_apply, hbr, hbq, hba, hab.symm, ↓reduceIte, hb]
        exact hBn
      rw [ha, List.length_reverse]
      nlinarith

end BinaryArith

/-! ### Part 4: Verified 2-Stack Delimited Tape Memory & I/O -/

/-- Encode a `List ℕ` memory array as concatenated prefix-free binary cells. -/
def encMem : List ℕ → List Bool
  | [] => []
  | v :: vs => encCell (bitsOfNat v) ++ encMem vs

/-- Abstract memory read (default `0` out of bounds). -/
def memRead (mem : List ℕ) (i : ℕ) : ℕ := mem.getD i 0

/-- Abstract memory write (zero-extends when writing past current length). -/
def memWrite (mem : List ℕ) (i v : ℕ) : List ℕ :=
  if i < mem.length then mem.set i v
  else mem ++ List.replicate (i - mem.length) 0 ++ [v]

lemma encMem_append (l1 l2 : List ℕ) : encMem (l1 ++ l2) = encMem l1 ++ encMem l2 := by
  induction l1 with
  | nil => rfl
  | cons x xs ih => simp [encMem, ih, List.append_assoc]

lemma encMem_length_le (mem : List ℕ) (B : ℕ) (hB : ∀ v ∈ mem, (bitsOfNat v).length ≤ B) :
    (encMem mem).length ≤ mem.length * (2 * B + 1) := by
  induction mem with
  | nil => simp [encMem]
  | cons v vs ih =>
    simp only [encMem, List.length_append, encCell_length, List.length_cons]
    have hv : (bitsOfNat v).length ≤ B := hB v (List.mem_cons_self ..)
    have hvs : (encMem vs).length ≤ vs.length * (2 * B + 1) :=
      ih (fun u hu => hB u (List.mem_cons_of_mem _ hu))
    nlinarith

lemma memRead_nil (i : ℕ) : memRead [] i = 0 := by simp [memRead]
lemma memRead_zero_cons (u : ℕ) (us : List ℕ) : memRead (u :: us) 0 = u := by simp [memRead]
lemma memRead_succ_cons (u : ℕ) (us : List ℕ) (i : ℕ) :
    memRead (u :: us) (i + 1) = memRead us i := by simp [memRead]

lemma memWrite_zero_nil (v : ℕ) : memWrite [] 0 v = [v] := by simp [memWrite]
lemma memWrite_succ_nil (i v : ℕ) : memWrite [] (i + 1) v = 0 :: memWrite [] i v := by
  simp [memWrite, List.replicate_succ]
lemma memWrite_zero_cons (u v : ℕ) (us : List ℕ) : memWrite (u :: us) 0 v = v :: us := by
  simp [memWrite]
lemma memWrite_succ_cons (u v : ℕ) (us : List ℕ) (i : ℕ) :
    memWrite (u :: us) (i + 1) v = u :: memWrite us i v := by
  unfold memWrite
  by_cases h : i < us.length
  · have h' : i + 1 < (u :: us).length := by simp; omega
    simp [h, h']
  · have h' : ¬ (i + 1 < (u :: us).length) := by simp; omega
    simp [h, h']

lemma memWrite_length (mem : List ℕ) (i v : ℕ) :
    (memWrite mem i v).length = max mem.length (i + 1) := by
  unfold memWrite
  split_ifs with h
  · simp; omega
  · simp; omega

section TapeMem

variable {K : Type} [DecidableEq K]

/-- Move one delimited cell from `memR` to `memL` (reversing its bits onto `memL`). -/
def moveOneCell (memR memL : K) : Code K :=
  Code.seq
    (Code.whilePeek memR (fun o => o == some true) (Code.seq (moveBit memR memL) (moveBit memR memL)))
    (moveBit memR memL)

lemma moveOneCellLoop_exec (memR memL : K) (hne : memR ≠ memL) (bs rest : List Bool)
    (v : Option Bool) (S : K → List Bool) (hR : S memR = encCell bs ++ rest) :
    (Code.whilePeek memR (fun o => o == some true)
      (Code.seq (moveBit memR memL) (moveBit memR memL))).Exec (v, S)
      (some false, Function.update (Function.update S memR (false :: rest))
        memL ((encCell bs).reverse.tail ++ S memL))
      (3 * bs.length + 1) := by
  induction bs generalizing v S with
  | nil =>
    have h := Code.while_false memR (fun o => o == some true)
      (Code.seq (moveBit memR memL) (moveBit memR memL)) (v, S) (by simp [hR, encCell])
    refine exec_congr h ?_ (by omega)
    congr 1
    · simp [hR, encCell]
    · funext j; simp only [encCell, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.tail_cons, Function.update_apply]
      split_ifs <;> simp_all [encCell]
  | cons b bs ih =>
    have m1 := moveBit_exec memR memL hne true (b :: encCell bs ++ rest) (S memR).head? S
      (by simpa [encCell] using hR)
    let S1 := Function.update (Function.update S memR (b :: encCell bs ++ rest)) memL (true :: S memL)
    have m2 := moveBit_exec memR memL hne b (encCell bs ++ rest) none S1 (by simp [S1, hne])
    let S2 := Function.update (Function.update S1 memR (encCell bs ++ rest)) memL (b :: S1 memL)
    have hbody := Code.seq_exec _ _ m1 m2
    have htail := ih none S2 (by simp [S2, hne])
    have h := Code.while_true memR (fun o => o == some true)
      (Code.seq (moveBit memR memL) (moveBit memR memL)) (d := (v, S))
      (by simp [hR, encCell]) hbody htail
    have hrev_tail : (encCell (b :: bs)).reverse.tail = (encCell bs).reverse.tail ++ [b, true] := by
      have hne_rev : (encCell bs).reverse ≠ [] := by
        cases bs <;> simp [encCell]
      simp only [encCell, List.reverse_cons, List.append_assoc]
      cases hcr : (encCell bs).reverse with
      | nil => exact (hne_rev hcr).elim
      | cons c cs => simp [List.cons_append]
    refine exec_congr h ?_ (by simp; omega)
    congr 1
    funext j
    by_cases hj1 : j = memL
    · subst hj1
      simp only [S2, S1, Function.update_apply, ↓reduceIte, hrev_tail, List.append_assoc,
        List.cons_append, List.nil_append]
    · by_cases hj2 : j = memR
      · subst hj2; simp [S2, S1, hj1]
      · simp [S2, S1, hj1, hj2]

lemma encCell_rev_head_tail (bs : List Bool) :
    false :: (encCell bs).reverse.tail = (encCell bs).reverse := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [encCell, List.reverse_cons, List.append_assoc]
    cases hcr : (encCell bs).reverse with
    | nil => cases bs <;> simp [encCell] at hcr
    | cons c cs =>
      rw [hcr] at ih
      simp only [List.tail_cons] at ih
      have hc : c = false := (List.cons.inj ih).1.symm
      subst hc
      rfl

theorem moveOneCell_exec (memR memL : K) (hne : memR ≠ memL) (bs rest : List Bool)
    (v : Option Bool) (S : K → List Bool) (hR : S memR = encCell bs ++ rest) :
    (moveOneCell memR memL).Exec (v, S)
      (none, Function.update (Function.update S memR rest) memL ((encCell bs).reverse ++ S memL))
      (3 * bs.length + 2) := by
  have p1 := moveOneCellLoop_exec memR memL hne bs rest v S hR
  let S1 := Function.update (Function.update S memR (false :: rest))
    memL ((encCell bs).reverse.tail ++ S memL)
  have p2 := moveBit_exec memR memL hne false rest (some false) S1 (by simp [S1, hne])
  refine exec_congr (Code.seq_exec _ _ p1 p2) ?_ (by omega)
  congr 1
  funext j
  by_cases hj1 : j = memL
  · subst hj1
    simp only [S1, Function.update_apply, ↓reduceIte, ← List.cons_append, encCell_rev_head_tail]
  · by_cases hj2 : j = memR
    · subst hj2; simp [S1, hj1]
    · simp [S1, hj1, hj2]

/-- Read the head cell of `memR` into `dst` (moving the cell onto `memL`), or leave `dst = []`
if `memR = []` (requires `dst = tmp = []`). -/
def readCellAtHead (memR memL dst tmp : K) : Code K :=
  Code.seq
    (Code.whilePeek memR (fun o => o == some true)
      (Code.seq (moveBit memR memL) (dupBit memR memL tmp)))
    (Code.seq
      (Code.ifPeek memR Option.isSome (moveBit memR memL) noop)
      (revInto tmp dst))

lemma readCellLoop_exec (memR memL tmp : K) (hRL : memR ≠ memL) (hRt : memR ≠ tmp) (hLt : memL ≠ tmp)
    (bs rest : List Bool) (v : Option Bool) (S : K → List Bool) (hR : S memR = encCell bs ++ rest) :
    (Code.whilePeek memR (fun o => o == some true)
      (Code.seq (moveBit memR memL) (dupBit memR memL tmp))).Exec (v, S)
      (some false, Function.update (Function.update (Function.update S
        memR (false :: rest)) memL ((encCell bs).reverse.tail ++ S memL))
        tmp (bs.reverse ++ S tmp))
      (3 * bs.length + 1) := by
  induction bs generalizing v S with
  | nil =>
    have h := Code.while_false memR (fun o => o == some true)
      (Code.seq (moveBit memR memL) (dupBit memR memL tmp)) (v, S) (by simp [hR, encCell])
    refine exec_congr h ?_ (by omega)
    congr 1
    · simp [hR, encCell]
    · funext j; simp only [encCell, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.tail_cons, Function.update_apply]
      split_ifs <;> simp_all [encCell]
  | cons b bs ih =>
    have m1 := moveBit_exec memR memL hRL true (b :: encCell bs ++ rest) (S memR).head? S
      (by simpa [encCell] using hR)
    let S1 := Function.update (Function.update S memR (b :: encCell bs ++ rest)) memL (true :: S memL)
    have m2 := dupBit_exec memR memL tmp hRL hRt hLt b (encCell bs ++ rest) none S1 (by simp [S1, hRL])
    let S2 := Function.update (Function.update (Function.update S1
      memR (encCell bs ++ rest)) memL (b :: S1 memL)) tmp (b :: S1 tmp)
    have hbody := Code.seq_exec _ _ m1 m2
    have htail := ih none S2 (by simp [S2, hRL, hRt])
    have h := Code.while_true memR (fun o => o == some true)
      (Code.seq (moveBit memR memL) (dupBit memR memL tmp)) (d := (v, S))
      (by simp [hR, encCell]) hbody htail
    have hrev_tail : (encCell (b :: bs)).reverse.tail = (encCell bs).reverse.tail ++ [b, true] := by
      have hne_rev : (encCell bs).reverse ≠ [] := by cases bs <;> simp [encCell]
      simp only [encCell, List.reverse_cons, List.append_assoc]
      cases hcr : (encCell bs).reverse with
      | nil => exact (hne_rev hcr).elim
      | cons c cs => simp [List.cons_append]
    refine exec_congr h ?_ (by simp; omega)
    congr 1; funext j
    by_cases hj1 : j = tmp
    · subst hj1
      simp only [S2, S1, Function.update_apply, ↓reduceIte, hRt.symm, hLt.symm,
        List.reverse_cons, List.append_assoc, List.singleton_append]
    · by_cases hj2 : j = memL
      · subst hj2
        simp only [S2, S1, Function.update_apply, ↓reduceIte, hj1, hrev_tail,
          List.append_assoc, List.cons_append, List.nil_append]
      · by_cases hj3 : j = memR
        · subst hj3; simp [S2, S1, hj1, hj2]
        · simp [S2, S1, hj1, hj2, hj3]

theorem readCellAtHead_cons_exec (memR memL dst tmp : K)
    (hRL : memR ≠ memL) (hRd : memR ≠ dst) (hRt : memR ≠ tmp)
    (hLd : memL ≠ dst) (hLt : memL ≠ tmp) (hdt : dst ≠ tmp)
    (bs rest : List Bool) (v : Option Bool) (S : K → List Bool)
    (hR : S memR = encCell bs ++ rest) (hdst : S dst = []) (htmp : S tmp = []) :
    (readCellAtHead memR memL dst tmp).Exec (v, S)
      (none, Function.update (Function.update (Function.update S
        memR rest) memL ((encCell bs).reverse ++ S memL)) dst bs)
      (5 * bs.length + 4) := by
  have p1 := readCellLoop_exec memR memL tmp hRL hRt hLt bs rest v S hR
  let S1 := Function.update (Function.update (Function.update S
    memR (false :: rest)) memL ((encCell bs).reverse.tail ++ S memL)) tmp (bs.reverse ++ S tmp)
  have m1 := moveBit_exec memR memL hRL false rest (S1 memR).head? S1 (by simp [S1, hRL, hRt])
  have p2 := Code.ifPeek_true memR Option.isSome (moveBit memR memL) noop (d := (some false, S1))
    (by simp [S1, hRL, hRt]) m1
  let S2 := Function.update (Function.update S1 memR rest) memL (false :: S1 memL)
  have p3 := revInto_exec tmp dst hdt.symm none S2
  refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2 p3)) ?_ ?_
  · congr 1; funext j
    by_cases hj1 : j = dst
    · subst hj1
      simp only [S2, S1, Function.update_apply, ↓reduceIte, hdt, hLt.symm, hRt.symm,
        hLd.symm, hRd.symm, htmp, hdst, List.append_nil, List.reverse_reverse]
    · by_cases hj2 : j = memL
      · subst hj2
        simp only [S2, S1, Function.update_apply, ↓reduceIte, hj1, hLt, hRL.symm,
          ← List.cons_append, encCell_rev_head_tail]
      · by_cases hj3 : j = memR
        · subst hj3; simp [S2, S1, hj1, hj2, hRt]
        · by_cases hj4 : j = tmp
          · subst hj4; simp [S2, S1, hj1, hj2, hj3, htmp]
          · simp [S2, S1, hj1, hj2, hj3, hj4]
  · have hlen : (S2 tmp).length = bs.length := by simp [S2, S1, hLt.symm, hRt.symm, htmp]
    omega

theorem readCellAtHead_nil_exec (memR memL dst tmp : K)
    (hdt : dst ≠ tmp) (v : Option Bool) (S : K → List Bool)
    (hR : S memR = []) (hdst : S dst = []) (htmp : S tmp = []) :
    (readCellAtHead memR memL dst tmp).Exec (v, S) (none, S) 4 := by
  have p1 := Code.while_false memR (fun o => o == some true)
    (Code.seq (moveBit memR memL) (dupBit memR memL tmp)) (v, S) (by simp [hR])
  have p2 := Code.ifPeek_false memR Option.isSome (moveBit memR memL) noop (d := ((S memR).head?, S))
    (by simp [hR]) (noop_exec _ S)
  have p3 := revInto_exec tmp dst hdt.symm none S
  refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2 p3)) ?_ (by simp [htmp])
  congr 1; funext j; simp only [Function.update_apply, htmp, hdst]
  split_ifs <;> simp_all

/-- Drop the head cell of `memR` (no-op if `memR = []`). -/
def dropHeadCell (memR : K) : Code K :=
  Code.seq
    (Code.whilePeek memR (fun o => o == some true) (Code.seq (dropBit memR) (dropBit memR)))
    (Code.ifPeek memR Option.isSome (dropBit memR) noop)

theorem dropHeadCell_cons_exec (memR : K) (bs rest : List Bool) (v : Option Bool) (S : K → List Bool)
    (hR : S memR = encCell bs ++ rest) :
    (dropHeadCell memR).Exec (v, S) (none, Function.update S memR rest) (3 * bs.length + 3) := by
  have hloop : ∀ (bs : List Bool) (v : Option Bool) (S : K → List Bool),
      S memR = encCell bs ++ rest →
      (Code.whilePeek memR (fun o => o == some true) (Code.seq (dropBit memR) (dropBit memR))).Exec
        (v, S) (some false, Function.update S memR (false :: rest)) (3 * bs.length + 1) := by
    intro bs; induction bs with
    | nil =>
      intro v S hR
      have h := Code.while_false memR (fun o => o == some true)
        (Code.seq (dropBit memR) (dropBit memR)) (v, S) (by simp [hR, encCell])
      refine exec_congr h ?_ (by omega)
      congr 1
      · simp [hR, encCell]
      · funext j; simp only [Function.update_apply]; split_ifs with hj
        · subst hj; simpa [encCell] using hR
        · rfl
    | cons b bs ih =>
      intro v S hR
      have d1 := dropBit_exec memR (S memR).head? S
      let S1 := Function.update S memR (S memR).tail
      have d2 := dropBit_exec memR none S1
      let S2 := Function.update S1 memR (S1 memR).tail
      have hS2 : S2 memR = encCell bs ++ rest := by simp [S2, S1, hR, encCell]
      have htail := ih none S2 hS2
      have h := Code.while_true memR (fun o => o == some true)
        (Code.seq (dropBit memR) (dropBit memR)) (d := (v, S))
        (by simp [hR, encCell]) (Code.seq_exec _ _ d1 d2) htail
      refine exec_congr h ?_ (by simp; omega)
      congr 1; funext j; simp only [S2, S1, Function.update_apply]; split_ifs <;> rfl
  have p1 := hloop bs v S hR
  let S1 := Function.update S memR (false :: rest)
  have p2 := Code.ifPeek_true memR Option.isSome (dropBit memR) noop (d := (some false, S1))
    (by simp [S1]) (dropBit_exec memR _ S1)
  refine exec_congr (Code.seq_exec _ _ p1 p2) ?_ (by omega)
  congr 1; funext j; simp only [S1, Function.update_apply]; split_ifs <;> simp

theorem dropHeadCell_nil_exec (memR : K) (v : Option Bool) (S : K → List Bool) (hR : S memR = []) :
    (dropHeadCell memR).Exec (v, S) (none, S) 3 := by
  have p1 := Code.while_false memR (fun o => o == some true)
    (Code.seq (dropBit memR) (dropBit memR)) (v, S) (by simp [hR])
  have p2 := Code.ifPeek_false memR Option.isSome (dropBit memR) noop (d := ((S memR).head?, S))
    (by simp [hR]) (noop_exec _ S)
  exact exec_congr (Code.seq_exec _ _ p1 p2) rfl le_rfl

/-- Encode `val` and push `encCell (S val)` onto `memR` (consuming `val`; requires `tmp = []`). -/
def pushEncCell (val memR tmp : K) : Code K :=
  Code.seq (revInto val tmp)
    (Code.seq (pushBit memR false)
      (Code.whilePeek tmp Option.isSome (Code.seq (moveBit tmp memR) (pushBit memR true))))

lemma pushEncLoop_exec (tmp memR : K) (hne : tmp ≠ memR) (xs acc rest : List Bool)
    (v : Option Bool) (S : K → List Bool)
    (htmp : S tmp = xs) (hR : S memR = encCell acc ++ rest) :
    (Code.whilePeek tmp Option.isSome (Code.seq (moveBit tmp memR) (pushBit memR true))).Exec (v, S)
      (none, Function.update (Function.update S tmp []) memR (encCell (xs.reverse ++ acc) ++ rest))
      (3 * xs.length + 1) := by
  induction xs generalizing acc v S with
  | nil =>
    have h := Code.while_false tmp Option.isSome
      (Code.seq (moveBit tmp memR) (pushBit memR true)) (v, S) (by simp [htmp])
    refine exec_congr h ?_ (by omega)
    congr 1
    · simp [htmp]
    · funext j; simp only [Function.update_apply]; split_ifs <;> simp_all
  | cons b xs ih =>
    have m1 := moveBit_exec tmp memR hne b xs (S tmp).head? S htmp
    let S1 := Function.update (Function.update S tmp xs) memR (b :: S memR)
    have m2 := pushBit_exec memR true none S1
    let S2 := Function.update S1 memR (true :: S1 memR)
    have hbody := Code.seq_exec _ _ m1 m2
    have hS2_R : S2 memR = encCell (b :: acc) ++ rest := by simp [S2, S1, hR, encCell]
    have htail := ih (b :: acc) none S2 (by simp [S2, S1, hne]) hS2_R
    have h := Code.while_true tmp Option.isSome
      (Code.seq (moveBit tmp memR) (pushBit memR true)) (d := (v, S))
      (by simp [htmp]) hbody htail
    refine exec_congr h ?_ (by simp; omega)
    congr 1; funext j
    simp only [S2, S1, Function.update_apply, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    split_ifs <;> simp_all

theorem pushEncCell_exec (val memR tmp : K) (h1 : val ≠ memR) (h2 : val ≠ tmp) (h3 : tmp ≠ memR)
    (v : Option Bool) (S : K → List Bool) (htmp : S tmp = []) :
    (pushEncCell val memR tmp).Exec (v, S)
      (none, Function.update (Function.update S val []) memR (encCell (S val) ++ S memR))
      (5 * (S val).length + 3) := by
  have p1 := revInto_exec val tmp h2 v S
  let S1 := Function.update (Function.update S val []) tmp ((S val).reverse ++ S tmp)
  have p2 := pushBit_exec memR false none S1
  let S2 := Function.update S1 memR (false :: S1 memR)
  have hS2_tmp : S2 tmp = (S val).reverse := by simp [S2, S1, h3, htmp]
  have hS2_R : S2 memR = encCell [] ++ S memR := by simp [S2, S1, h3.symm, h1.symm, encCell]
  have p3 := pushEncLoop_exec tmp memR h3 (S val).reverse [] (S memR) none S2 hS2_tmp hS2_R
  refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2 p3)) ?_ (by simp; omega)
  congr 1; funext j
  by_cases hj1 : j = memR
  · subst hj1; simp [S2, S1, h3, h1]
  · by_cases hj2 : j = val
    · subst hj2; simp [S2, S1, hj1, h2]
    · by_cases hj3 : j = tmp
      · subst hj3; simp [S2, S1, hj1, hj2, htmp]
      · simp [S2, S1, hj1, hj2, hj3]

/-- Load `mem[addr]` into `dst` (consuming `addr`, preserving `memL = []`, `memR = encMem mem`,
requiring `dst = tmp = []`). Runs in `O((M + 1) * (B + 1))` steps regardless of `addr`! -/
def loadSeekBody (memL memR addr tmp : K) : Code K :=
  Code.ifPeek memR Option.isSome
    (Code.seq (decReg addr tmp) (moveOneCell memR memL))
    (clearStack addr)

def loadArrCore (memL memR addr dst tmp : K) : Code K :=
  Code.seq
    (Code.whilePeek addr Option.isSome (loadSeekBody memL memR addr tmp))
    (Code.seq (readCellAtHead memR memL dst tmp) (revInto memL memR))

lemma loadSeekLoop_exec (memL memR addr tmp : K)
    (hLR : memL ≠ memR) (hLa : memL ≠ addr) (hLt : memL ≠ tmp)
    (hRa : memR ≠ addr) (hRt : memR ≠ tmp) (hat : addr ≠ tmp)
    (B : ℕ) (mem : List ℕ) (idx : ℕ) (v : Option Bool) (S : K → List Bool)
    (hR : S memR = encMem mem) (haddr : S addr = bitsOfNat idx) (htmp : S tmp = [])
    (hBidx : (bitsOfNat idx).length ≤ B) (hBmem : ∀ u ∈ mem, (bitsOfNat u).length ≤ B) :
    ∃ k, k ≤ mem.length ∧
      (mem.drop k).headD 0 = memRead mem idx ∧
      (Code.whilePeek addr Option.isSome (loadSeekBody memL memR addr tmp)).Exec (v, S)
        (none, Function.update (Function.update (Function.update S
          addr []) memR (encMem (mem.drop k))) memL ((encMem (mem.take k)).reverse ++ S memL))
        (mem.length * (7 * B + 11) + (2 * B + 4)) := by
  induction mem generalizing idx v S with
  | nil =>
    cases idx with
    | zero =>
      refine ⟨0, le_rfl, rfl, ?_⟩
      have h := Code.while_false addr Option.isSome (loadSeekBody memL memR addr tmp) (v, S)
        (by simp [haddr, bitsOfNat])
      refine exec_congr h ?_ (by omega)
      congr 1
      · simp [haddr, bitsOfNat]
      · funext j; simp only [Function.update_apply]; split_ifs <;> simp_all [encMem, bitsOfNat]
    | succ idx =>
      refine ⟨0, le_rfl, rfl, ?_⟩
      have c1 := clearStack_exec addr (S memR).head? S
      have hbody := Code.ifPeek_false memR Option.isSome
        (Code.seq (decReg addr tmp) (moveOneCell memR memL)) (clearStack addr)
        (d := ((S addr).head?, S)) (by simp [hR, encMem]) c1
      let S1 := Function.update S addr []
      have htail := Code.while_false addr Option.isSome (loadSeekBody memL memR addr tmp) (none, S1)
        (by simp [S1])
      have h := Code.while_true addr Option.isSome (loadSeekBody memL memR addr tmp) (d := (v, S))
        (by simp [haddr, bitsOfNat]) hbody htail
      refine exec_congr h ?_ (by rw [haddr]; omega)
      congr 1
      · simp [S1]
      · funext j; simp only [S1, Function.update_apply]; split_ifs <;> simp_all [encMem]
  | cons u us ih =>
    cases idx with
    | zero =>
      refine ⟨0, Nat.zero_le _, by simp [memRead], ?_⟩
      have h := Code.while_false addr Option.isSome (loadSeekBody memL memR addr tmp) (v, S)
        (by simp [haddr, bitsOfNat])
      refine exec_congr h ?_ (by omega)
      congr 1
      · simp [haddr, bitsOfNat]
      · funext j; simp only [Function.update_apply]; split_ifs <;> simp_all [encMem, bitsOfNat]
    | succ idx =>
      have huB : (bitsOfNat u).length ≤ B := hBmem u (List.mem_cons_self ..)
      have husB : ∀ w ∈ us, (bitsOfNat w).length ≤ B := fun w hw => hBmem w (List.mem_cons_of_mem _ hw)
      have hidxB : (bitsOfNat idx).length ≤ B :=
        (bitsOfNat_length_mono (Nat.le_succ idx)).trans hBidx
      have d1 := decReg_exec addr tmp hat (idx + 1) (S memR).head? S haddr htmp
      let S1 := Function.update S addr (bitsOfNat idx)
      have d2 := moveOneCell_exec memR memL hLR.symm (bitsOfNat u) (encMem us) none S1
        (by simp [S1, hRa, hR, encMem])
      have hR_ne : (S memR).head?.isSome = true := by
        rw [hR, encMem]; cases bitsOfNat u <;> simp [encCell]
      have hbody := Code.ifPeek_true memR Option.isSome
        (Code.seq (decReg addr tmp) (moveOneCell memR memL)) (clearStack addr)
        (d := ((S addr).head?, S)) hR_ne (Code.seq_exec _ _ d1 d2)
      let S2 := Function.update (Function.update S1 memR (encMem us)) memL
        ((encCell (bitsOfNat u)).reverse ++ S1 memL)
      obtain ⟨k, hk_le, hhead, htail⟩ := ih idx none S2
        (by simp [S2, hLR.symm])
        (by simp [S2, S1, hLa.symm, hRa.symm])
        (by simp [S2, S1, hLt.symm, hRt.symm, hat.symm, htmp])
        hidxB husB
      refine ⟨k + 1, Nat.succ_le_succ hk_le, ?_, ?_⟩
      · simpa [memRead_succ_cons] using hhead
      · have h := Code.while_true addr Option.isSome (loadSeekBody memL memR addr tmp) (d := (v, S))
          (by simp [haddr, bitsOfNat]) hbody htail
        refine exec_congr h ?_ (by simp only [List.length_cons]; nlinarith)
        congr 1; funext j
        by_cases hj1 : j = memL
        · subst hj1
          simp only [S2, S1, Function.update_apply, ↓reduceIte, hLa,
            List.take_succ_cons, encMem, List.reverse_append, List.append_assoc]
        · by_cases hj2 : j = memR
          · subst hj2; simp [S2, S1, hj1]
          · by_cases hj3 : j = addr
            · subst hj3; simp [S2, S1, hj1, hj2]
            · simp [S2, S1, hj1, hj2, hj3]

theorem loadArrCore_exec (memL memR addr dst tmp : K)
    (hLR : memL ≠ memR) (hLa : memL ≠ addr) (hLd : memL ≠ dst) (hLt : memL ≠ tmp)
    (hRa : memR ≠ addr) (hRd : memR ≠ dst) (hRt : memR ≠ tmp)
    (had : addr ≠ dst) (hat : addr ≠ tmp) (hdt : dst ≠ tmp)
    (B M : ℕ) (mem : List ℕ) (idx : ℕ) (v : Option Bool) (S : K → List Bool)
    (hL : S memL = []) (hR : S memR = encMem mem)
    (haddr : S addr = bitsOfNat idx) (hdst : S dst = []) (htmp : S tmp = [])
    (hM : mem.length ≤ M) (hBidx : (bitsOfNat idx).length ≤ B)
    (hBmem : ∀ u ∈ mem, (bitsOfNat u).length ≤ B) :
    (loadArrCore memL memR addr dst tmp).Exec (v, S)
      (none, Function.update (Function.update S addr []) dst (bitsOfNat (memRead mem idx)))
      (20 * (M + 1) * (B + 1)) := by
  obtain ⟨k, hk_le, hhead, p1⟩ := loadSeekLoop_exec memL memR addr tmp
    hLR hLa hLt hRa hRt hat B mem idx v S hR haddr htmp hBidx hBmem
  let S1 := Function.update (Function.update (Function.update S
    addr []) memR (encMem (mem.drop k))) memL ((encMem (mem.take k)).reverse ++ S memL)
  cases hdrop : mem.drop k with
  | nil =>
    have hread : memRead mem idx = 0 := by rw [← hhead, hdrop]; rfl
    have p2 := readCellAtHead_nil_exec memR memL dst tmp hdt none S1
      (by simp [S1, hLR.symm, hdrop, encMem])
      (by simp [S1, hLd.symm, hRd.symm, had.symm, hdst])
      (by simp [S1, hLt.symm, hRt.symm, hat.symm, htmp])
    have p3 := revInto_exec memL memR hLR none S1
    have htake : mem.take k = mem := by
      have := List.take_append_drop k mem
      rw [hdrop, List.append_nil] at this; exact this
    refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2 p3)) ?_ ?_
    · congr 1; funext j
      by_cases hj1 : j = memR
      · subst hj1
        simp only [S1, Function.update_apply, ↓reduceIte, hLR.symm, hRd, hRa, hL,
          List.append_nil, hdrop, encMem, List.reverse_reverse, htake, hR]
      · by_cases hj2 : j = memL
        · subst hj2; simp [S1, hj1, hLd, hLa, hL]
        · by_cases hj3 : j = dst
          · subst hj3; simp [S1, hj1, hj2, hLd.symm, hRd.symm, had.symm, hdst, hread, bitsOfNat]
          · by_cases hj4 : j = addr
            · subst hj4; simp [S1, hj1, hj2, hj3]
            · simp [S1, hj1, hj2, hj3, hj4]
    · have hlen_mem : (encMem mem).length ≤ M * (2 * B + 1) :=
        (encMem_length_le mem B hBmem).trans (Nat.mul_le_mul_right _ hM)
      have hlen_S1L : (S1 memL).length ≤ M * (2 * B + 1) := by
        simp only [S1, Function.update_self, hL, List.append_nil, List.length_reverse, htake]
        exact hlen_mem
      nlinarith
  | cons u us =>
    have hread : memRead mem idx = u := by rw [← hhead, hdrop]; rfl
    have hu_mem : u ∈ mem := by
      have : u ∈ mem.drop k := by rw [hdrop]; exact List.mem_cons_self ..
      exact List.mem_of_mem_drop this
    have huB : (bitsOfNat u).length ≤ B := hBmem u hu_mem
    have p2 := readCellAtHead_cons_exec memR memL dst tmp
      hLR.symm hRd hRt hLd hLt hdt (bitsOfNat u) (encMem us) none S1
      (by simp [S1, hLR.symm, hdrop, encMem])
      (by simp [S1, hLd.symm, hRd.symm, had.symm, hdst])
      (by simp [S1, hLt.symm, hRt.symm, hat.symm, htmp])
    let S2 := Function.update (Function.update (Function.update S1
      memR (encMem us)) memL ((encCell (bitsOfNat u)).reverse ++ S1 memL)) dst (bitsOfNat u)
    have p3 := revInto_exec memL memR hLR none S2
    have hrecomb : encMem (mem.take k) ++ encCell (bitsOfNat u) ++ encMem us = encMem mem := by
      rw [List.append_assoc]
      change encMem (mem.take k) ++ encMem (u :: us) = encMem mem
      rw [← encMem_append, ← hdrop, List.take_append_drop]
    refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2 p3)) ?_ ?_
    · congr 1; funext j
      by_cases hj1 : j = memR
      · subst hj1
        simp only [S2, S1, Function.update_apply, ↓reduceIte, hLR.symm, hRd, hRa, hLd, hL,
          List.append_nil, List.reverse_append, List.reverse_reverse, hrecomb, hR]
      · by_cases hj2 : j = memL
        · subst hj2; simp [S2, S1, hj1, hLd, hLa, hL]
        · by_cases hj3 : j = dst
          · subst hj3; simp [S2, hj1, hj2, hread]
          · by_cases hj4 : j = addr
            · subst hj4; simp [S2, S1, hj1, hj2, hj3]
            · simp [S2, S1, hj1, hj2, hj3, hj4]
    · have hlen_mem : (encMem mem).length ≤ M * (2 * B + 1) :=
        (encMem_length_le mem B hBmem).trans (Nat.mul_le_mul_right _ hM)
      have hlen_S2L : (S2 memL).length ≤ (encMem mem).length := by
        simp only [S2, S1, Function.update_apply, hLd, ↓reduceIte, hL, List.append_nil,
          List.length_append, List.length_reverse]
        have := congrArg List.length hrecomb
        simp only [List.length_append] at this
        omega
      nlinarith

/-- Store `val` into `mem[addr]` (consuming `addr` and `val`, zero-extending `mem` if needed,
preserving `memL = []`, `memR = encMem (memWrite mem addr val)`, requiring `tmp = []`). -/
def storeSeekBody (memL memR addr tmp : K) : Code K :=
  Code.seq (decReg addr tmp)
    (Code.ifPeek memR Option.isSome (moveOneCell memR memL) (pushBit memL false))

def storeArrCore (memL memR addr val tmp : K) : Code K :=
  Code.seq
    (Code.whilePeek addr Option.isSome (storeSeekBody memL memR addr tmp))
    (Code.seq (dropHeadCell memR)
      (Code.seq (pushEncCell val memR tmp) (revInto memL memR)))

lemma storeSeekLoop_exec (memL memR addr tmp : K)
    (hLR : memL ≠ memR) (hLa : memL ≠ addr) (hLt : memL ≠ tmp)
    (hRa : memR ≠ addr) (hRt : memR ≠ tmp) (hat : addr ≠ tmp)
    (B : ℕ) (idx : ℕ) (pref mem : List ℕ) (v : Option Bool) (S : K → List Bool)
    (hL : S memL = (encMem pref).reverse) (hR : S memR = encMem mem)
    (haddr : S addr = bitsOfNat idx) (htmp : S tmp = [])
    (hBidx : (bitsOfNat idx).length ≤ B) (hBmem : ∀ u ∈ mem, (bitsOfNat u).length ≤ B) :
    ∃ pref' rest',
      pref'.length = pref.length + idx ∧
      (∀ u ∈ pref', u ∈ pref ∨ u ∈ mem ∨ u = 0) ∧
      (∀ w, pref' ++ memWrite rest' 0 w = pref ++ memWrite mem idx w) ∧
      (∀ u ∈ rest', u ∈ mem) ∧
      (Code.whilePeek addr Option.isSome (storeSeekBody memL memR addr tmp)).Exec (v, S)
        (none, Function.update (Function.update (Function.update S
          addr []) memR (encMem rest')) memL (encMem pref').reverse)
        (idx * (7 * B + 11) + 1) := by
  induction idx generalizing pref mem v S with
  | zero =>
    refine ⟨pref, mem, by omega, fun u hu => Or.inl hu, fun _ => rfl, fun _ h => h, ?_⟩
    have h := Code.while_false addr Option.isSome (storeSeekBody memL memR addr tmp) (v, S)
      (by simp [haddr, bitsOfNat])
    refine exec_congr h ?_ (by omega)
    congr 1
    · simp [haddr, bitsOfNat]
    · funext j; simp only [Function.update_apply]; split_ifs <;> simp_all [bitsOfNat]
  | succ idx ih =>
    have hidxB : (bitsOfNat idx).length ≤ B :=
      (bitsOfNat_length_mono (Nat.le_succ idx)).trans hBidx
    have d1 := decReg_exec addr tmp hat (idx + 1) (S addr).head? S haddr htmp
    let S1 := Function.update S addr (bitsOfNat idx)
    cases mem with
    | nil =>
      have d2 := Code.ifPeek_false memR Option.isSome (moveOneCell memR memL) (pushBit memL false)
        (d := (none, S1)) (by simp [S1, hRa, hR, encMem]) (pushBit_exec memL false _ S1)
      let S2 := Function.update S1 memL (false :: S1 memL)
      have hS2_L : S2 memL = (encMem (pref ++ [0])).reverse := by
        simp [S2, S1, hLa, hL, encMem_append, encMem, bitsOfNat, encCell]
      obtain ⟨pref', rest', hlen, hmem_p, hwrite, hmem_r, htail⟩ := ih (pref ++ [0]) [] none S2
        hS2_L (by simp [S2, S1, hLR.symm, hRa, hR, encMem])
        (by simp [S2, S1, hLa.symm]) (by simp [S2, S1, hLt.symm, hat.symm, htmp])
        hidxB (by simp)
      refine ⟨pref', rest', by simp [hlen]; omega, ?_, ?_, fun u hu => by simp at hmem_r; exact (hmem_r u hu).elim, ?_⟩
      · intro u hu
        rcases hmem_p u hu with h1 | h2 | h3
        · simp only [List.mem_append, List.mem_singleton] at h1
          rcases h1 with h1 | rfl
          · exact Or.inl h1
          · exact Or.inr (Or.inr rfl)
        · simp at h2
        · exact Or.inr (Or.inr h3)
      · intro w; rw [hwrite w, memWrite_succ_nil, List.append_assoc, List.singleton_append]
      · have h := Code.while_true addr Option.isSome (storeSeekBody memL memR addr tmp) (d := (v, S))
          (by simp [haddr, bitsOfNat]) (Code.seq_exec _ _ d1 d2) htail
        refine exec_congr h ?_ (by nlinarith)
        congr 1; funext j; simp only [S2, S1, Function.update_apply]; split_ifs <;> simp_all
    | cons u us =>
      have huB : (bitsOfNat u).length ≤ B := hBmem u (List.mem_cons_self ..)
      have husB : ∀ w ∈ us, (bitsOfNat w).length ≤ B := fun w hw => hBmem w (List.mem_cons_of_mem _ hw)
      have hR_ne : (S1 memR).head?.isSome = true := by
        rw [show S1 memR = encMem (u :: us) by simp [S1, hRa, hR], encMem]
        cases bitsOfNat u <;> simp [encCell]
      have m1 := moveOneCell_exec memR memL hLR.symm (bitsOfNat u) (encMem us) (S1 memR).head? S1
        (by simp [S1, hRa, hR, encMem])
      have d2 := Code.ifPeek_true memR Option.isSome (moveOneCell memR memL) (pushBit memL false)
        (d := (none, S1)) hR_ne m1
      let S2 := Function.update (Function.update S1 memR (encMem us)) memL
        ((encCell (bitsOfNat u)).reverse ++ S1 memL)
      have hS2_L : S2 memL = (encMem (pref ++ [u])).reverse := by
        simp [S2, S1, hLa, hL, encMem_append, encMem]
      obtain ⟨pref', rest', hlen, hmem_p, hwrite, hmem_r, htail⟩ := ih (pref ++ [u]) us none S2
        hS2_L (by simp [S2, hLR.symm])
        (by simp [S2, S1, hLa.symm, hRa.symm]) (by simp [S2, S1, hLt.symm, hRt.symm, hat.symm, htmp])
        hidxB husB
      refine ⟨pref', rest', by simp [hlen]; omega, ?_, ?_,
        fun x hx => List.mem_cons_of_mem _ (hmem_r x hx), ?_⟩
      · intro x hx
        rcases hmem_p x hx with h1 | h2 | h3
        · simp only [List.mem_append, List.mem_singleton] at h1
          rcases h1 with h1 | rfl
          · exact Or.inl h1
          · exact Or.inr (Or.inl (List.mem_cons_self ..))
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h2))
        · exact Or.inr (Or.inr h3)
      · intro w; rw [hwrite w, memWrite_succ_cons, List.append_assoc, List.singleton_append]
      · have h := Code.while_true addr Option.isSome (storeSeekBody memL memR addr tmp) (d := (v, S))
          (by simp [haddr, bitsOfNat]) (Code.seq_exec _ _ d1 d2) htail
        refine exec_congr h ?_ (by nlinarith)
        congr 1; funext j; simp only [S2, S1, Function.update_apply]; split_ifs <;> simp_all

theorem storeArrCore_exec (memL memR addr val tmp : K)
    (hLR : memL ≠ memR) (hLa : memL ≠ addr) (hLv : memL ≠ val) (hLt : memL ≠ tmp)
    (hRa : memR ≠ addr) (hRv : memR ≠ val) (hRt : memR ≠ tmp)
    (hav : addr ≠ val) (hat : addr ≠ tmp) (hvt : val ≠ tmp)
    (B M : ℕ) (mem : List ℕ) (idx w : ℕ) (v : Option Bool) (S : K → List Bool)
    (hL : S memL = []) (hR : S memR = encMem mem)
    (haddr : S addr = bitsOfNat idx) (hval : S val = bitsOfNat w) (htmp : S tmp = [])
    (hidxM : idx < M) (hBidx : (bitsOfNat idx).length ≤ B) (hBw : (bitsOfNat w).length ≤ B)
    (hBmem : ∀ u ∈ mem, (bitsOfNat u).length ≤ B) :
    (storeArrCore memL memR addr val tmp).Exec (v, S)
      (none, Function.update (Function.update (Function.update S
        addr []) val []) memR (encMem (memWrite mem idx w)))
      (20 * (M + 1) * (B + 1)) := by
  obtain ⟨pref', rest', hlen, hmem_p, hwrite, hmem_r, p1⟩ := storeSeekLoop_exec memL memR addr tmp
    hLR hLa hLt hRa hRt hat B idx [] mem v S (by simp [hL, encMem]) hR haddr htmp hBidx hBmem
  let S1 := Function.update (Function.update (Function.update S
    addr []) memR (encMem rest')) memL (encMem pref').reverse
  have hBpref : ∀ u ∈ pref', (bitsOfNat u).length ≤ B := by
    intro u hu
    rcases hmem_p u hu with h1 | h2 | rfl
    · simp at h1
    · exact hBmem u h2
    · simp [bitsOfNat]
  have hlen_pref : (encMem pref').length ≤ M * (2 * B + 1) := by
    have h1 := encMem_length_le pref' B hBpref
    have h2 : pref'.length ≤ M := by simp at hlen; omega
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  cases rest' with
  | nil =>
    have p2 := dropHeadCell_nil_exec memR none S1 (by simp [S1, hLR.symm, encMem])
    have p3 := pushEncCell_exec val memR tmp hRv.symm hvt hRt.symm none S1
      (by simp [S1, hLt.symm, hRt.symm, hat.symm, htmp])
    let S2 := Function.update (Function.update S1 val []) memR (encCell (S1 val) ++ S1 memR)
    have p4 := revInto_exec memL memR hLR none S2
    have hS1_val : S1 val = bitsOfNat w := by simp [S1, hLv.symm, hRv.symm, hav.symm, hval]
    have hS1_R : S1 memR = [] := by simp [S1, hLR.symm, encMem]
    have hS2_L : S2 memL = (encMem pref').reverse := by simp [S2, S1, hLR, hLv]
    have hS2_R : S2 memR = encCell (bitsOfNat w) ++ [] := by simp [S2, hS1_val, hS1_R]
    have hrecomb : encMem pref' ++ (encCell (bitsOfNat w) ++ []) = encMem (memWrite mem idx w) := by
      have hw := hwrite w
      simp only [memWrite_zero_nil, List.nil_append] at hw
      rw [← hw, encMem_append, encMem, encMem]
    refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2 (Code.seq_exec _ _ p3 p4))) ?_ ?_
    · congr 1; funext j
      by_cases hj1 : j = memR
      · subst hj1
        simp only [Function.update_apply, ↓reduceIte, hS2_L, hS2_R, List.reverse_reverse, hrecomb]
      · by_cases hj2 : j = memL
        · subst hj2; simp [S2, S1, hj1, hLv, hLa, hL]
        · by_cases hj3 : j = val
          · subst hj3; simp [S2, S1, hj1, hj2]
          · by_cases hj4 : j = addr
            · subst hj4; simp [S2, S1, hj1, hj2, hj3]
            · simp [S2, S1, hj1, hj2, hj3, hj4]
    · have h1 : (S1 val).length ≤ B := by rw [hS1_val]; exact hBw
      have h2 : (S2 memL).length ≤ M * (2 * B + 1) := by
        rw [hS2_L, List.length_reverse]; exact hlen_pref
      nlinarith
  | cons u us =>
    have huB : (bitsOfNat u).length ≤ B := hBmem u (hmem_r u (List.mem_cons_self ..))
    have p2 := dropHeadCell_cons_exec memR (bitsOfNat u) (encMem us) none S1
      (by simp [S1, hLR.symm, encMem])
    let S1' := Function.update S1 memR (encMem us)
    have p3 := pushEncCell_exec val memR tmp hRv.symm hvt hRt.symm none S1'
      (by simp [S1', S1, hRt.symm, hLt.symm, hat.symm, htmp])
    let S2 := Function.update (Function.update S1' val []) memR (encCell (S1' val) ++ S1' memR)
    have p4 := revInto_exec memL memR hLR none S2
    have hS1'_val : S1' val = bitsOfNat w := by
      simp [S1', S1, hRv.symm, hLv.symm, hav.symm, hval]
    have hS1'_R : S1' memR = encMem us := by simp [S1']
    have hS2_L : S2 memL = (encMem pref').reverse := by simp [S2, S1', S1, hLR, hLv]
    have hS2_R : S2 memR = encCell (bitsOfNat w) ++ encMem us := by simp [S2, hS1'_val, hS1'_R]
    have hrecomb : encMem pref' ++ (encCell (bitsOfNat w) ++ encMem us) =
        encMem (memWrite mem idx w) := by
      have hw := hwrite w
      simp only [memWrite_zero_cons, List.nil_append] at hw
      rw [← hw, encMem_append, encMem]
    refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2 (Code.seq_exec _ _ p3 p4))) ?_ ?_
    · congr 1; funext j
      by_cases hj1 : j = memR
      · subst hj1
        simp only [Function.update_apply, ↓reduceIte, hS2_L, hS2_R, List.reverse_reverse, hrecomb]
      · by_cases hj2 : j = memL
        · subst hj2; simp [S2, S1', S1, hj1, hLv, hLa, hL]
        · by_cases hj3 : j = val
          · subst hj3; simp [S2, S1', S1, hj1, hj2]
          · by_cases hj4 : j = addr
            · subst hj4; simp [S2, S1', S1, hj1, hj2, hj3]
            · simp [S2, S1', S1, hj1, hj2, hj3, hj4]
    · have h1 : (S1' val).length ≤ B := by rw [hS1'_val]; exact hBw
      have h2 : (S2 memL).length ≤ M * (2 * B + 1) := by
        rw [hS2_L, List.length_reverse]; exact hlen_pref
      nlinarith

/-- Read one bit from `inp` into `dst`: sets `dst` to `0` if empty, `1` if `false`, `2` if `true`. -/
def readInputBitStmt (inp dst : K) : TM2.Stmt (fun _ : K => Bool) Unit (Option Bool) :=
  .pop inp (fun _ b => b)
    (.branch (fun v => v.isSome)
      (.branch (fun v => v == some true)
        (.push dst (fun _ => true) (.push dst (fun _ => false) (.load (fun _ => none) .halt)))
        (.push dst (fun _ => true) (.load (fun _ => none) .halt)))
      (.load (fun _ => none) .halt))

def readInputBit (inp dst : K) : Code K :=
  Code.seq (clearStack dst) (Code.atomic (readInputBitStmt inp dst))

/-- Pure semantics of `readInputBit`. -/
def readInpVal : List Bool → ℕ
  | [] => 0
  | false :: _ => 1
  | true :: _ => 2

theorem readInputBit_exec (inp dst : K) (hne : inp ≠ dst) (v : Option Bool) (S : K → List Bool) :
    (readInputBit inp dst).Exec (v, S)
      (none, Function.update (Function.update S inp (S inp).tail) dst (bitsOfNat (readInpVal (S inp))))
      (2 * (S dst).length + 2) := by
  have p1 := clearStack_exec dst v S
  let S1 := Function.update S dst []
  have hS1_inp : S1 inp = S inp := by simp [S1, hne]
  have hS1_dst : S1 dst = [] := by simp [S1]
  have hstep : TM2.stepAux (readInputBitStmt inp dst) none S1 =
      ⟨none, none, Function.update (Function.update S1 inp (S1 inp).tail) dst
        (bitsOfNat (readInpVal (S1 inp)))⟩ := by
    dsimp only [readInputBitStmt, TM2.stepAux]
    cases hi : S1 inp with
    | nil =>
      simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false, readInpVal, bitsOfNat]
      congr 1; funext j; simp only [Function.update_apply]; split_ifs <;> simp_all
    | cons b bs =>
      cases b with
      | false =>
        have h1 : bitsOfNat 1 = [true] := by simp [bitsOfNat]
        simp [TM2.stepAux, readInpVal, h1, Function.update_of_ne hne.symm, hS1_dst]
      | true =>
        have h2 : bitsOfNat 2 = [false, true] := by simp [bitsOfNat]
        simp [TM2.stepAux, readInpVal, h2, Function.update_of_ne hne.symm, hS1_dst,
          Function.update_idem]
  have p2 := Code.atomic_exec (readInputBitStmt inp dst) (none, S1) (by rw [hstep])
  refine exec_congr (Code.seq_exec _ _ p1 p2) ?_ (by omega)
  simp only [Code.effect, hstep, hS1_inp]
  congr 1; funext j; simp only [S1, Function.update_apply]; split_ifs <;> simp_all

/-- Write `valReg ≠ 0` onto `outBuf` (2 global steps). -/
def writeOutputBit (src outBuf : K) : Code K :=
  Code.ifPeek src Option.isSome (pushBit outBuf true) (pushBit outBuf false)

theorem writeOutputBit_exec (src outBuf : K) (n : ℕ) (v : Option Bool) (S : K → List Bool)
    (hsrc : S src = bitsOfNat n) :
    (writeOutputBit src outBuf).Exec (v, S)
      (none, Function.update S outBuf (decide (n ≠ 0) :: S outBuf)) 2 := by
  cases n with
  | zero =>
    have hf := Code.ifPeek_false src Option.isSome (pushBit outBuf true) (pushBit outBuf false)
      (d := (v, S)) (by simp [hsrc, bitsOfNat]) (pushBit_exec outBuf false _ S)
    simpa [writeOutputBit] using hf
  | succ m =>
    have ht := Code.ifPeek_true src Option.isSome (pushBit outBuf true) (pushBit outBuf false)
      (d := (v, S)) (by simp [hsrc, bitsOfNat]) (pushBit_exec outBuf true _ S)
    simpa [writeOutputBit] using ht

end TapeMem

/-! ### Part 5: Imperative `RAMProg R` AST, Abstract Semantics, and Master Compiler Theorem -/

/-- Imperative RAM language with `R` natural-number registers, a dynamically zero-extended
`List ℕ` array, a binary input stream, and a binary output stream. -/
inductive RAMProg (R : ℕ) where
  | skip : RAMProg R
  | seq : RAMProg R → RAMProg R → RAMProg R
  | setConst (dst : Fin R) (val : ℕ) : RAMProg R
  | copy (src dst : Fin R) : RAMProg R
  | add (a b dst : Fin R) : RAMProg R
  | sub (a b dst : Fin R) : RAMProg R
  | mul (a b dst : Fin R) : RAMProg R
  | div (a b dst : Fin R) : RAMProg R
  | mod (a b dst : Fin R) : RAMProg R
  | lt (a b dst : Fin R) : RAMProg R
  | eq (a b dst : Fin R) : RAMProg R
  | loadArr (addr dst : Fin R) : RAMProg R
  | storeArr (addr val : Fin R) : RAMProg R
  | readInp (dst : Fin R) : RAMProg R
  | writeOut (src : Fin R) : RAMProg R
  | ifNz (cond : Fin R) (thn els : RAMProg R) : RAMProg R
  | whileNz (cond : Fin R) (body : RAMProg R) : RAMProg R

/-- Abstract state of an `R`-register RAM program. -/
structure RAMState (R : ℕ) where
  regs : Fin R → ℕ
  mem : List ℕ
  inp : Str
  out : Str

/-- Initial RAM state for input string `x : Str`: all registers `0`, empty memory and output. -/
def RAMState.init {R : ℕ} (x : Str) : RAMState R :=
  ⟨fun _ => 0, [], x, []⟩

/-- Update register `r` to `v`. -/
def RAMState.setReg {R : ℕ} (s : RAMState R) (r : Fin R) (v : ℕ) : RAMState R :=
  { s with regs := Function.update s.regs r v }

/-- Resource bound invariant on a `RAMState`: all register and array cell values have canonical
bit-length `≤ maxBits`, and the array length is `≤ maxMem`. -/
def RAMState.Bounded {R : ℕ} (s : RAMState R) (maxBits maxMem : ℕ) : Prop :=
  (∀ i, (bitsOfNat (s.regs i)).length ≤ maxBits) ∧
  s.mem.length ≤ maxMem ∧
  (∀ v ∈ s.mem, (bitsOfNat v).length ≤ maxBits)

lemma RAMState.init_bounded {R : ℕ} (x : Str) (B M : ℕ) :
    (RAMState.init (R := R) x).Bounded B M := by
  refine ⟨fun _ => by simp [RAMState.init, bitsOfNat], by simp [RAMState.init], by simp [RAMState.init]⟩

lemma RAMState.Bounded.mono {R : ℕ} {s : RAMState R} {B1 B2 M1 M2 : ℕ}
    (h : s.Bounded B1 M1) (hB : B1 ≤ B2) (hM : M1 ≤ M2) : s.Bounded B2 M2 :=
  ⟨fun i => (h.1 i).trans hB, h.2.1.trans hM, fun v hv => (h.2.2 v hv).trans hB⟩

lemma RAMState.Bounded.setReg {R : ℕ} {s : RAMState R} {r : Fin R} {v B M : ℕ}
    (h : s.Bounded B M) (hv : (bitsOfNat v).length ≤ B) : (s.setReg r v).Bounded B M := by
  refine ⟨fun i => ?_, h.2.1, h.2.2⟩
  dsimp only [RAMState.setReg]
  by_cases hi : i = r
  · subst hi; simp [hv]
  · simp [Function.update_of_ne hi, h.1 i]

lemma memRead_bitsOfNat_length_le {mem : List ℕ} {i B : ℕ}
    (hmem : ∀ v ∈ mem, (bitsOfNat v).length ≤ B) :
    (bitsOfNat (memRead mem i)).length ≤ B := by
  unfold memRead
  by_cases h : i < mem.length
  · rw [List.getD_eq_getElem _ _ h]
    exact hmem _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
    simp [bitsOfNat]

/-- Exact-step resource-bounded big-step semantics for `RAMProg R`. -/
inductive RAMProg.ExecExact {R : ℕ} :
    RAMProg R → RAMState R → RAMState R → ℕ → ℕ → ℕ → Prop
  | skip {s B M} :
      s.Bounded B M →
      ExecExact .skip s s 1 B M
  | seq {P Q s sMid s' k1 k2 B M} :
      ExecExact P s sMid k1 B M →
      ExecExact Q sMid s' k2 B M →
      ExecExact (.seq P Q) s s' (k1 + k2) B M
  | setConst {s dst val B M} :
      s.Bounded B M →
      (s.setReg dst val).Bounded B M →
      ExecExact (.setConst dst val) s (s.setReg dst val) 1 B M
  | copy {s src dst B M} :
      s.Bounded B M →
      ExecExact (.copy src dst) s (s.setReg dst (s.regs src)) 1 B M
  | add {s a b dst B M} :
      s.Bounded B M →
      (s.setReg dst (s.regs a + s.regs b)).Bounded B M →
      ExecExact (.add a b dst) s (s.setReg dst (s.regs a + s.regs b)) 1 B M
  | sub {s a b dst B M} :
      s.Bounded B M →
      (s.setReg dst (s.regs a - s.regs b)).Bounded B M →
      ExecExact (.sub a b dst) s (s.setReg dst (s.regs a - s.regs b)) 1 B M
  | mul {s a b dst B M} :
      s.Bounded B M →
      (s.setReg dst (s.regs a * s.regs b)).Bounded B M →
      ExecExact (.mul a b dst) s (s.setReg dst (s.regs a * s.regs b)) 1 B M
  | div {s a b dst B M} :
      s.Bounded B M →
      (s.setReg dst (s.regs a / s.regs b)).Bounded B M →
      ExecExact (.div a b dst) s (s.setReg dst (s.regs a / s.regs b)) 1 B M
  | mod {s a b dst B M} :
      s.Bounded B M →
      (s.setReg dst (s.regs a % s.regs b)).Bounded B M →
      ExecExact (.mod a b dst) s (s.setReg dst (s.regs a % s.regs b)) 1 B M
  | lt {s a b dst B M} :
      s.Bounded B M →
      (s.setReg dst (if s.regs a < s.regs b then 1 else 0)).Bounded B M →
      ExecExact (.lt a b dst) s (s.setReg dst (if s.regs a < s.regs b then 1 else 0)) 1 B M
  | eq {s a b dst B M} :
      s.Bounded B M →
      (s.setReg dst (if s.regs a = s.regs b then 1 else 0)).Bounded B M →
      ExecExact (.eq a b dst) s (s.setReg dst (if s.regs a = s.regs b then 1 else 0)) 1 B M
  | loadArr {s addr dst B M} :
      s.Bounded B M →
      ExecExact (.loadArr addr dst) s (s.setReg dst (memRead s.mem (s.regs addr))) 1 B M
  | storeArr {s addr val B M} :
      s.Bounded B M →
      ({ s with mem := memWrite s.mem (s.regs addr) (s.regs val) }).Bounded B M →
      ExecExact (.storeArr addr val) s
        { s with mem := memWrite s.mem (s.regs addr) (s.regs val) } 1 B M
  | readInp {s dst B M} :
      s.Bounded B M →
      ({ s with regs := Function.update s.regs dst (readInpVal s.inp), inp := s.inp.tail }).Bounded B M →
      ExecExact (.readInp dst) s
        { s with regs := Function.update s.regs dst (readInpVal s.inp), inp := s.inp.tail } 1 B M
  | writeOut {s src B M} :
      s.Bounded B M →
      ExecExact (.writeOut src) s { s with out := s.out ++ [decide (s.regs src ≠ 0)] } 1 B M
  | ifNz_true {s s' cond thn els k B M} :
      s.regs cond ≠ 0 →
      ExecExact thn s s' k B M →
      ExecExact (.ifNz cond thn els) s s' (k + 1) B M
  | ifNz_false {s s' cond thn els k B M} :
      s.regs cond = 0 →
      ExecExact els s s' k B M →
      ExecExact (.ifNz cond thn els) s s' (k + 1) B M
  | whileNz_false {s cond body B M} :
      s.Bounded B M →
      s.regs cond = 0 →
      ExecExact (.whileNz cond body) s s 1 B M
  | whileNz_true {s sMid s' cond body k1 k2 B M} :
      s.regs cond ≠ 0 →
      ExecExact body s sMid k1 B M →
      ExecExact (.whileNz cond body) sMid s' k2 B M →
      ExecExact (.whileNz cond body) s s' (1 + k1 + k2) B M

/-- Step-bounded and resource-bounded evaluation relation for `RAMProg R`. -/
def RAMProg.ExecIn {R : ℕ} (P : RAMProg R) (s s' : RAMState R) (steps maxBits maxMem : ℕ) : Prop :=
  ∃ k ≤ steps, P.ExecExact s s' k maxBits maxMem

lemma RAMProg.ExecExact.mono {R : ℕ} {P : RAMProg R} {s s' : RAMState R} {k B1 B2 M1 M2 : ℕ}
    (h : P.ExecExact s s' k B1 M1) (hB : B1 ≤ B2) (hM : M1 ≤ M2) :
    P.ExecExact s s' k B2 M2 := by
  induction h with
  | skip hb => exact .skip (hb.mono hB hM)
  | seq _ _ ih1 ih2 => exact .seq (ih1 hB hM) (ih2 hB hM)
  | setConst hb1 hb2 => exact .setConst (hb1.mono hB hM) (hb2.mono hB hM)
  | copy hb => exact .copy (hb.mono hB hM)
  | add hb1 hb2 => exact .add (hb1.mono hB hM) (hb2.mono hB hM)
  | sub hb1 hb2 => exact .sub (hb1.mono hB hM) (hb2.mono hB hM)
  | mul hb1 hb2 => exact .mul (hb1.mono hB hM) (hb2.mono hB hM)
  | div hb1 hb2 => exact .div (hb1.mono hB hM) (hb2.mono hB hM)
  | mod hb1 hb2 => exact .mod (hb1.mono hB hM) (hb2.mono hB hM)
  | lt hb1 hb2 => exact .lt (hb1.mono hB hM) (hb2.mono hB hM)
  | eq hb1 hb2 => exact .eq (hb1.mono hB hM) (hb2.mono hB hM)
  | loadArr hb => exact .loadArr (hb.mono hB hM)
  | storeArr hb1 hb2 => exact .storeArr (hb1.mono hB hM) (hb2.mono hB hM)
  | readInp hb1 hb2 => exact .readInp (hb1.mono hB hM) (hb2.mono hB hM)
  | writeOut hb => exact .writeOut (hb.mono hB hM)
  | ifNz_true hc _ ih => exact .ifNz_true hc (ih hB hM)
  | ifNz_false hc _ ih => exact .ifNz_false hc (ih hB hM)
  | whileNz_false hb hc => exact .whileNz_false (hb.mono hB hM) hc
  | whileNz_true hc _ _ ih1 ih2 => exact .whileNz_true hc (ih1 hB hM) (ih2 hB hM)

lemma RAMProg.ExecIn.mono {R : ℕ} {P : RAMProg R} {s s' : RAMState R}
    {k1 k2 B1 B2 M1 M2 : ℕ}
    (h : P.ExecIn s s' k1 B1 M1) (hk : k1 ≤ k2) (hB : B1 ≤ B2) (hM : M1 ≤ M2) :
    P.ExecIn s s' k2 B2 M2 := by
  obtain ⟨k, hkle, hex⟩ := h
  exact ⟨k, hkle.trans hk, hex.mono hB hM⟩

lemma RAMProg.ExecIn.seq {R : ℕ} {P Q : RAMProg R} {s sMid s' : RAMState R}
    {k1 k2 B M : ℕ} (h1 : P.ExecIn s sMid k1 B M) (h2 : Q.ExecIn sMid s' k2 B M) :
    (RAMProg.seq P Q).ExecIn s s' (k1 + k2) B M := by
  obtain ⟨m1, hm1, e1⟩ := h1
  obtain ⟨m2, hm2, e2⟩ := h2
  exact ⟨m1 + m2, Nat.add_le_add hm1 hm2, .seq e1 e2⟩

lemma RAMProg.ExecExact.invariants {R : ℕ} {P : RAMProg R} {s s' : RAMState R} {k B M : ℕ}
    (h : P.ExecExact s s' k B M) :
    s.Bounded B M ∧ s'.Bounded B M ∧ s'.inp.length ≤ s.inp.length ∧ s'.out.length ≤ s.out.length + k := by
  induction h with
  | skip hb => exact ⟨hb, hb, le_rfl, by omega⟩
  | seq _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2.1, ih2.2.2.1.trans ih1.2.2.1, by omega⟩
  | setConst hb1 hb2 => exact ⟨hb1, hb2, le_rfl, by simp [RAMState.setReg]⟩
  | copy hb => exact ⟨hb, hb.setReg (hb.1 _), le_rfl, by simp [RAMState.setReg]⟩
  | add hb1 hb2 => exact ⟨hb1, hb2, le_rfl, by simp [RAMState.setReg]⟩
  | sub hb1 hb2 => exact ⟨hb1, hb2, le_rfl, by simp [RAMState.setReg]⟩
  | mul hb1 hb2 => exact ⟨hb1, hb2, le_rfl, by simp [RAMState.setReg]⟩
  | div hb1 hb2 => exact ⟨hb1, hb2, le_rfl, by simp [RAMState.setReg]⟩
  | mod hb1 hb2 => exact ⟨hb1, hb2, le_rfl, by simp [RAMState.setReg]⟩
  | lt hb1 hb2 => exact ⟨hb1, hb2, le_rfl, by simp [RAMState.setReg]⟩
  | eq hb1 hb2 => exact ⟨hb1, hb2, le_rfl, by simp [RAMState.setReg]⟩
  | loadArr hb => exact ⟨hb, hb.setReg (memRead_bitsOfNat_length_le hb.2.2), le_rfl, by simp [RAMState.setReg]⟩
  | storeArr hb1 hb2 => exact ⟨hb1, hb2, le_rfl, by simp⟩
  | readInp hb1 hb2 => exact ⟨hb1, hb2, by simp, by simp⟩
  | writeOut hb => exact ⟨hb, hb, le_rfl, by simp⟩
  | ifNz_true _ _ ih => exact ⟨ih.1, ih.2.1, ih.2.2.1, by omega⟩
  | ifNz_false _ _ ih => exact ⟨ih.1, ih.2.1, ih.2.2.1, by omega⟩
  | whileNz_false hb _ => exact ⟨hb, hb, le_rfl, by omega⟩
  | whileNz_true _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2.1, ih2.2.2.1.trans ih1.2.2.1, by omega⟩

/-! #### Compilation of `RAMProg R` to `StructuredStack.Code (RAMKey R)` -/

/-- Stack key type for the compiled `R`-register RAM machine. -/
inductive RAMKey (R : ℕ) where
  | inp
  | out
  | outBuf
  | memL
  | memR
  | reg (i : Fin R)
  | t0 | t1 | t2 | t3 | t4 | t5 | t6 | t7 | t8
  deriving DecidableEq

/-- Explicit equivalence `RAMKey R ≃ Fin 14 ⊕ Fin R` yielding `Fintype (RAMKey R)`. -/
def ramKeyEquiv (R : ℕ) : RAMKey R ≃ Fin 14 ⊕ Fin R where
  toFun
    | .inp => .inl 0
    | .out => .inl 1
    | .outBuf => .inl 2
    | .memL => .inl 3
    | .memR => .inl 4
    | .t0 => .inl 5
    | .t1 => .inl 6
    | .t2 => .inl 7
    | .t3 => .inl 8
    | .t4 => .inl 9
    | .t5 => .inl 10
    | .t6 => .inl 11
    | .t7 => .inl 12
    | .t8 => .inl 13
    | .reg i => .inr i
  invFun
    | .inl ⟨0, _⟩ => .inp
    | .inl ⟨1, _⟩ => .out
    | .inl ⟨2, _⟩ => .outBuf
    | .inl ⟨3, _⟩ => .memL
    | .inl ⟨4, _⟩ => .memR
    | .inl ⟨5, _⟩ => .t0
    | .inl ⟨6, _⟩ => .t1
    | .inl ⟨7, _⟩ => .t2
    | .inl ⟨8, _⟩ => .t3
    | .inl ⟨9, _⟩ => .t4
    | .inl ⟨10, _⟩ => .t5
    | .inl ⟨11, _⟩ => .t6
    | .inl ⟨12, _⟩ => .t7
    | .inl ⟨13, _⟩ => .t8
    | .inr i => .reg i
  left_inv k := by cases k <;> rfl
  right_inv x := by
    rcases x with ⟨n, hn⟩ | i
    · interval_cases n <;> rfl
    · rfl

instance instFintypeRAMKey (R : ℕ) : Fintype (RAMKey R) :=
  Fintype.ofEquiv (Fin 14 ⊕ Fin R) (ramKeyEquiv R).symm

/-- Canonical stack encoding of a `RAMState R`. -/
def encodeState {R : ℕ} (s : RAMState R) : RAMKey R → List Bool
  | .inp => s.inp
  | .out => []
  | .outBuf => s.out.reverse
  | .memL => []
  | .memR => encMem s.mem
  | .reg i => bitsOfNat (s.regs i)
  | .t0 | .t1 | .t2 | .t3 | .t4 | .t5 | .t6 | .t7 | .t8 => []

lemma encodeState_init {R : ℕ} (x : Str) :
    encodeState (RAMState.init (R := R) x) = Function.update (fun _ => []) .inp x := by
  funext k
  cases k <;> simp [encodeState, RAMState.init, bitsOfNat, encMem]

/-- Compile a `RAMProg R` into `StructuredStack.Code (RAMKey R)`. -/
def compileProg {R : ℕ} : RAMProg R → Code (RAMKey R)
  | .skip => noop
  | .seq P Q => Code.seq (compileProg P) (compileProg Q)
  | .setConst dst val => setConst (.reg dst) val
  | .copy src dst =>
      Code.seq (copyStack (.reg src) .t0 .t1) (moveStack .t0 (.reg dst) .t1)
  | .add a b dst =>
      Code.seq (copyStack (.reg a) .t0 .t2)
        (Code.seq (copyStack (.reg b) .t1 .t2)
          (Code.seq (addCore .t0 .t1 .t2 .t3) (moveStack .t0 (.reg dst) .t1)))
  | .sub a b dst =>
      Code.seq (copyStack (.reg a) .t0 .t2)
        (Code.seq (copyStack (.reg b) .t1 .t2)
          (Code.seq (subCore .t0 .t1 .t2 .t3) (moveStack .t0 (.reg dst) .t1)))
  | .mul a b dst =>
      Code.seq (copyStack (.reg a) .t0 .t2)
        (Code.seq (copyStack (.reg b) .t1 .t2)
          (Code.seq (mulCore .t0 .t1 .t2 .t3 .t4 .t5) (moveStack .t2 (.reg dst) .t0)))
  | .div a b dst =>
      Code.seq (copyStack (.reg a) .t0 .t2)
        (Code.seq (copyStack (.reg b) .t1 .t2)
          (Code.seq (divModCore .t0 .t1 .t2 .t3 .t4 .t5 .t6 .t7 .t8)
            (Code.seq (clearStack .t3) (moveStack .t2 (.reg dst) .t0))))
  | .mod a b dst =>
      Code.seq (copyStack (.reg a) .t0 .t2)
        (Code.seq (copyStack (.reg b) .t1 .t2)
          (Code.seq (divModCore .t0 .t1 .t2 .t3 .t4 .t5 .t6 .t7 .t8)
            (Code.seq (clearStack .t2) (moveStack .t3 (.reg dst) .t0))))
  | .lt a b dst =>
      Code.seq (copyStack (.reg a) .t0 .t2)
        (Code.seq (copyStack (.reg b) .t1 .t2)
          (Code.seq (ltCore .t0 .t1 .t2 .t3) (moveStack .t3 (.reg dst) .t0)))
  | .eq a b dst =>
      Code.seq (copyStack (.reg a) .t0 .t2)
        (Code.seq (copyStack (.reg b) .t1 .t2)
          (Code.seq (eqCore .t0 .t1 .t2) (moveStack .t2 (.reg dst) .t0)))
  | .loadArr addr dst =>
      Code.seq (copyStack (.reg addr) .t0 .t2)
        (Code.seq (loadArrCore .memL .memR .t0 .t1 .t2) (moveStack .t1 (.reg dst) .t0))
  | .storeArr addr val =>
      Code.seq (copyStack (.reg addr) .t0 .t2)
        (Code.seq (copyStack (.reg val) .t1 .t2) (storeArrCore .memL .memR .t0 .t1 .t2))
  | .readInp dst => readInputBit .inp (.reg dst)
  | .writeOut src => writeOutputBit (.reg src) .outBuf
  | .ifNz cond thn els =>
      Code.ifPeek (.reg cond) Option.isSome (compileProg thn) (compileProg els)
  | .whileNz cond body =>
      Code.whilePeek (.reg cond) Option.isSome (compileProg body)

/-- Uniform upper bound on TM2 steps per 1 abstract RAM step. -/
def ramStepCost (B M : ℕ) : ℕ :=
  80 * (B + 1) ^ 2 + 40 * (M + 1) * (B + 1)

lemma one_le_ramStepCost (B M : ℕ) : 1 ≤ ramStepCost B M := by
  unfold ramStepCost; nlinarith

/-- Core simulation theorem: every `RAMProg.ExecExact` compiles cleanly to `Code.Exec`
within `k * ramStepCost B M` global TM2 steps. -/
theorem compileProg_exec {R : ℕ} {P : RAMProg R} {s s' : RAMState R} {k B M : ℕ}
    (h : P.ExecExact s s' k B M) (v : Option Bool) :
    (compileProg P).Exec (v, encodeState s) (none, encodeState s') (k * ramStepCost B M) := by
  induction h generalizing v with
  | skip hb =>
    exact exec_congr (noop_exec v (encodeState _)) rfl (by simp [one_le_ramStepCost])
  | seq _ _ ih1 ih2 =>
    have p1 := ih1 v
    have p2 := ih2 none
    exact exec_congr (Code.seq_exec _ _ p1 p2) rfl (by rw [Nat.add_mul])
  | @setConst s dst val B M hb1 hb2 =>
    have hval : (bitsOfNat val).length ≤ B := by
      have := hb2.1 dst; simpa [RAMState.setReg] using this
    have hdst : (bitsOfNat (s.regs dst)).length ≤ B := hb1.1 dst
    have p := setConst_exec (.reg dst) val v (encodeState s)
    refine exec_congr p ?_ ?_
    · congr 1; funext j; cases j <;> simp [encodeState, RAMState.setReg, Function.update_apply]
      split_ifs <;> rfl
    · simp only [encodeState, one_mul, ramStepCost]; nlinarith
  | @copy s src dst B M hb =>
    have hsrc : (bitsOfNat (s.regs src)).length ≤ B := hb.1 src
    have hdst : (bitsOfNat (s.regs dst)).length ≤ B := hb.1 dst
    have p1 := copyStack_exec (.reg src) .t0 .t1 (by simp) (by simp) (by simp) v (encodeState s) rfl
    let S1 := Function.update (encodeState s) .t0 (encodeState s (.reg src))
    have p2 := moveStack_exec .t0 (.reg dst) .t1 (by simp) (by simp) (by simp) none S1
      (by simp [S1, encodeState])
    refine exec_congr (Code.seq_exec _ _ p1 p2) ?_ ?_
    · congr 1; funext j; cases j <;> simp [S1, encodeState, RAMState.setReg, Function.update_apply]
      split_ifs <;> rfl
    · simp only [S1, encodeState, Function.update_apply, reduceCtorEq, ↓reduceIte,
        List.length_nil, one_mul, ramStepCost]; nlinarith
  | @add s a b dst B M hb1 hb2 =>
    have ha : (bitsOfNat (s.regs a)).length ≤ B := hb1.1 a
    have hb : (bitsOfNat (s.regs b)).length ≤ B := hb1.1 b
    have hdst : (bitsOfNat (s.regs dst)).length ≤ B := hb1.1 dst
    have hres : (bitsOfNat (s.regs a + s.regs b)).length ≤ B := by
      have := hb2.1 dst; simpa [RAMState.setReg] using this
    have p1 := copyStack_exec (.reg a) .t0 .t2 (by simp) (by simp) (by simp) v (encodeState s) rfl
    let S1 := Function.update (encodeState s) .t0 (encodeState s (.reg a))
    have p2 := copyStack_exec (.reg b) .t1 .t2 (by simp) (by simp) (by simp) none S1
      (by simp [S1, encodeState])
    let S2 := Function.update S1 .t1 (S1 (.reg b))
    have p3 := addCore_exec .t0 .t1 .t2 .t3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      none S2 (by simp [S2, S1, encodeState]) (by simp [S2, S1, encodeState])
    let S3 := Function.update (Function.update S2 .t0
      (bitsOfNat (natOfBits (S2 .t0) + natOfBits (S2 .t1)))) .t1 []
    have p4 := moveStack_exec .t0 (.reg dst) .t1 (by simp) (by simp) (by simp) none S3
      (by simp [S3])
    refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2 (Code.seq_exec _ _ p3 p4))) ?_ ?_
    · congr 1; funext j
      cases j <;> simp [S3, S2, S1, encodeState, RAMState.setReg, Function.update_apply,
        natOfBits_bitsOfNat]
      split_ifs <;> rfl
    · simp only [S3, S2, S1, encodeState, Function.update_apply, reduceCtorEq, ↓reduceIte,
        natOfBits_bitsOfNat, List.length_nil, one_mul, ramStepCost]; nlinarith
  | @sub s a b dst B M hb1 hb2 =>
    have ha : (bitsOfNat (s.regs a)).length ≤ B := hb1.1 a
    have hb : (bitsOfNat (s.regs b)).length ≤ B := hb1.1 b
    have hdst : (bitsOfNat (s.regs dst)).length ≤ B := hb1.1 dst
    have hres : (bitsOfNat (s.regs a - s.regs b)).length ≤ B := by
      have := hb2.1 dst; simpa [RAMState.setReg] using this
    have p1 := copyStack_exec (.reg a) .t0 .t2 (by simp) (by simp) (by simp) v (encodeState s) rfl
    let S1 := Function.update (encodeState s) .t0 (encodeState s (.reg a))
    have p2 := copyStack_exec (.reg b) .t1 .t2 (by simp) (by simp) (by simp) none S1
      (by simp [S1, encodeState])
    let S2 := Function.update S1 .t1 (S1 (.reg b))
    have p3 := subCore_exec .t0 .t1 .t2 .t3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      none S2 (by simp [S2, S1, encodeState]) (by simp [S2, S1, encodeState])
    let S3 := Function.update (Function.update S2 .t0
      (bitsOfNat (natOfBits (S2 .t0) - natOfBits (S2 .t1)))) .t1 []
    have p4 := moveStack_exec .t0 (.reg dst) .t1 (by simp) (by simp) (by simp) none S3
      (by simp [S3])
    refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2 (Code.seq_exec _ _ p3 p4))) ?_ ?_
    · congr 1; funext j
      cases j <;> simp [S3, S2, S1, encodeState, RAMState.setReg, Function.update_apply,
        natOfBits_bitsOfNat]
      split_ifs <;> rfl
    · simp only [S3, S2, S1, encodeState, Function.update_apply, reduceCtorEq, ↓reduceIte,
        natOfBits_bitsOfNat, List.length_nil, one_mul, ramStepCost]; nlinarith
  | @mul s a b dst B M hb1 hb2 =>
    have ha : (bitsOfNat (s.regs a)).length ≤ B := hb1.1 a
    have hb : (bitsOfNat (s.regs b)).length ≤ B := hb1.1 b
    have hdst : (bitsOfNat (s.regs dst)).length ≤ B := hb1.1 dst
    have hres : (bitsOfNat (s.regs a * s.regs b)).length ≤ B := by
      have := hb2.1 dst; simpa [RAMState.setReg] using this
    have p1 := copyStack_exec (.reg a) .t0 .t2 (by simp) (by simp) (by simp) v (encodeState s) rfl
    let S1 := Function.update (encodeState s) .t0 (encodeState s (.reg a))
    have p2 := copyStack_exec (.reg b) .t1 .t2 (by simp) (by simp) (by simp) none S1
      (by simp [S1, encodeState])
    let S2 := Function.update S1 .t1 (S1 (.reg b))
    have p3 := mulCore_exec .t0 .t1 .t2 .t3 .t4 .t5
      (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
      B (s.regs a) (s.regs b) none S2
      (by simp [S2, S1, encodeState]) (by simp [S2, S1, encodeState])
      (by simp [S2, S1, encodeState]) (by simp [S2, S1, encodeState])
      (by simp [S2, S1, encodeState]) (by simp [S2, S1, encodeState]) ha hb
    let S3 := Function.update (Function.update (Function.update S2 .t0 []) .t1 []) .t2
      (bitsOfNat (s.regs a * s.regs b))
    have p4 := moveStack_exec .t2 (.reg dst) .t0 (by simp) (by simp) (by simp) none S3
      (by simp [S3])
    refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2 (Code.seq_exec _ _ p3 p4))) ?_ ?_
    · congr 1; funext j
      cases j <;> simp [S3, S2, S1, encodeState, RAMState.setReg, Function.update_apply]
      split_ifs <;> rfl
    · simp only [S3, S2, S1, encodeState, Function.update_apply, reduceCtorEq, ↓reduceIte,
        List.length_nil, one_mul, ramStepCost]; nlinarith
  | @div s a b dst B M hb1 hb2 =>
    have ha : (bitsOfNat (s.regs a)).length ≤ B := hb1.1 a
    have hb : (bitsOfNat (s.regs b)).length ≤ B := hb1.1 b
    have hdst : (bitsOfNat (s.regs dst)).length ≤ B := hb1.1 dst
    have hq : (bitsOfNat (s.regs a / s.regs b)).length ≤ B := by
      have := hb2.1 dst; simpa [RAMState.setReg] using this
    have hr : (bitsOfNat (s.regs a % s.regs b)).length ≤ B :=
      (bitsOfNat_length_mono (Nat.mod_le _ _)).trans ha
    have p1 := copyStack_exec (.reg a) .t0 .t2 (by simp) (by simp) (by simp) v (encodeState s) rfl
    let S1 := Function.update (encodeState s) .t0 (encodeState s (.reg a))
    have p2 := copyStack_exec (.reg b) .t1 .t2 (by simp) (by simp) (by simp) none S1
      (by simp [S1, encodeState])
    let S2 := Function.update S1 .t1 (S1 (.reg b))
    have p3 := divModCore_exec .t0 .t1 .t2 .t3 .t4 .t5 .t6 .t7 .t8
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      B (s.regs a) (s.regs b) none S2
      (by simp [S2, S1, encodeState]) (by simp [S2, S1, encodeState])
      (by simp [S2, S1, encodeState]) (by simp [S2, S1, encodeState])
      (by simp [S2, S1, encodeState]) (by simp [S2, S1, encodeState])
      (by simp [S2, S1, encodeState]) (by simp [S2, S1, encodeState])
      (by simp [S2, S1, encodeState]) ha hb
    let S3 := Function.update (Function.update (Function.update (Function.update S2
      .t0 []) .t1 []) .t2 (bitsOfNat (s.regs a / s.regs b))) .t3 (bitsOfNat (s.regs a % s.regs b))
    have p4 := clearStack_exec .t3 none S3
    let S4 := Function.update S3 .t3 []
    have p5 := moveStack_exec .t2 (.reg dst) .t0 (by simp) (by simp) (by simp) none S4
      (by simp [S4, S3])
    refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2
      (Code.seq_exec _ _ p3 (Code.seq_exec _ _ p4 p5)))) ?_ ?_
    · congr 1; funext j
      cases j <;> simp [S4, S3, S2, S1, encodeState, RAMState.setReg, Function.update_apply]
      split_ifs <;> rfl
    · simp only [S4, S3, S2, S1, encodeState, Function.update_apply, reduceCtorEq, ↓reduceIte,
        List.length_nil, one_mul, ramStepCost]; nlinarith
  | @mod s a b dst B M hb1 hb2 =>
    have ha : (bitsOfNat (s.regs a)).length ≤ B := hb1.1 a
    have hb : (bitsOfNat (s.regs b)).length ≤ B := hb1.1 b
    have hdst : (bitsOfNat (s.regs dst)).length ≤ B := hb1.1 dst
    have hq : (bitsOfNat (s.regs a / s.regs b)).length ≤ B :=
      (bitsOfNat_length_mono (Nat.div_le_self _ _)).trans ha
    have hr : (bitsOfNat (s.regs a % s.regs b)).length ≤ B := by
      have := hb2.1 dst; simpa [RAMState.setReg] using this
    have p1 := copyStack_exec (.reg a) .t0 .t2 (by simp) (by simp) (by simp) v (encodeState s) rfl
    let S1 := Function.update (encodeState s) .t0 (encodeState s (.reg a))
    have p2 := copyStack_exec (.reg b) .t1 .t2 (by simp) (by simp) (by simp) none S1
      (by simp [S1, encodeState])
    let S2 := Function.update S1 .t1 (S1 (.reg b))
    have p3 := divModCore_exec .t0 .t1 .t2 .t3 .t4 .t5 .t6 .t7 .t8
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      B (s.regs a) (s.regs b) none S2
      (by simp [S2, S1, encodeState]) (by simp [S2, S1, encodeState])
      (by simp [S2, S1, encodeState]) (by simp [S2, S1, encodeState])
      (by simp [S2, S1, encodeState]) (by simp [S2, S1, encodeState])
      (by simp [S2, S1, encodeState]) (by simp [S2, S1, encodeState])
      (by simp [S2, S1, encodeState]) ha hb
    let S3 := Function.update (Function.update (Function.update (Function.update S2
      .t0 []) .t1 []) .t2 (bitsOfNat (s.regs a / s.regs b))) .t3 (bitsOfNat (s.regs a % s.regs b))
    have p4 := clearStack_exec .t2 none S3
    let S4 := Function.update S3 .t2 []
    have p5 := moveStack_exec .t3 (.reg dst) .t0 (by simp) (by simp) (by simp) none S4
      (by simp [S4, S3])
    refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2
      (Code.seq_exec _ _ p3 (Code.seq_exec _ _ p4 p5)))) ?_ ?_
    · congr 1; funext j
      cases j <;> simp [S4, S3, S2, S1, encodeState, RAMState.setReg, Function.update_apply]
      split_ifs <;> rfl
    · simp only [S4, S3, S2, S1, encodeState, Function.update_apply, reduceCtorEq, ↓reduceIte,
        List.length_nil, one_mul, ramStepCost]; nlinarith
  | @lt s a b dst B M hb1 hb2 =>
    have ha : (bitsOfNat (s.regs a)).length ≤ B := hb1.1 a
    have hb : (bitsOfNat (s.regs b)).length ≤ B := hb1.1 b
    have hdst : (bitsOfNat (s.regs dst)).length ≤ B := hb1.1 dst
    have hres : (bitsOfNat (if s.regs a < s.regs b then 1 else 0)).length ≤ B := by
      have := hb2.1 dst; simpa [RAMState.setReg] using this
    have p1 := copyStack_exec (.reg a) .t0 .t2 (by simp) (by simp) (by simp) v (encodeState s) rfl
    let S1 := Function.update (encodeState s) .t0 (encodeState s (.reg a))
    have p2 := copyStack_exec (.reg b) .t1 .t2 (by simp) (by simp) (by simp) none S1
      (by simp [S1, encodeState])
    let S2 := Function.update S1 .t1 (S1 (.reg b))
    have p3 := ltCore_exec .t0 .t1 .t2 .t3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      none S2 (by simp [S2, S1, encodeState]) (by simp [S2, S1, encodeState])
    let S3 := Function.update (Function.update (Function.update S2 .t0 []) .t1 []) .t3
      (bitsOfNat (if natOfBits (S2 .t0) < natOfBits (S2 .t1) then 1 else 0))
    have p4 := moveStack_exec .t3 (.reg dst) .t0 (by simp) (by simp) (by simp) none S3
      (by simp [S3])
    refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2 (Code.seq_exec _ _ p3 p4))) ?_ ?_
    · congr 1; funext j
      cases j <;> simp [S3, S2, S1, encodeState, RAMState.setReg, Function.update_apply,
        natOfBits_bitsOfNat]
      split_ifs <;> rfl
    · simp only [S3, S2, S1, encodeState, Function.update_apply, reduceCtorEq, ↓reduceIte,
        natOfBits_bitsOfNat, List.length_nil, one_mul, ramStepCost]; nlinarith
  | @eq s a b dst B M hb1 hb2 =>
    have ha : (bitsOfNat (s.regs a)).length ≤ B := hb1.1 a
    have hb : (bitsOfNat (s.regs b)).length ≤ B := hb1.1 b
    have hdst : (bitsOfNat (s.regs dst)).length ≤ B := hb1.1 dst
    have hres : (bitsOfNat (if s.regs a = s.regs b then 1 else 0)).length ≤ B := by
      have := hb2.1 dst; simpa [RAMState.setReg] using this
    have p1 := copyStack_exec (.reg a) .t0 .t2 (by simp) (by simp) (by simp) v (encodeState s) rfl
    let S1 := Function.update (encodeState s) .t0 (encodeState s (.reg a))
    have p2 := copyStack_exec (.reg b) .t1 .t2 (by simp) (by simp) (by simp) none S1
      (by simp [S1, encodeState])
    let S2 := Function.update S1 .t1 (S1 (.reg b))
    have p3 := eqCore_exec .t0 .t1 .t2 (by simp) (by simp) (by simp) (s.regs a) (s.regs b) none S2
      (by simp [S2, S1, encodeState]) (by simp [S2, S1, encodeState]) (by simp [S2, S1, encodeState])
    let S3 := Function.update (Function.update (Function.update S2 .t0 []) .t1 []) .t2
      (bitsOfNat (if s.regs a = s.regs b then 1 else 0))
    have p4 := moveStack_exec .t2 (.reg dst) .t0 (by simp) (by simp) (by simp) none S3
      (by simp [S3])
    refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2 (Code.seq_exec _ _ p3 p4))) ?_ ?_
    · congr 1; funext j
      cases j <;> simp [S3, S2, S1, encodeState, RAMState.setReg, Function.update_apply]
      split_ifs <;> rfl
    · simp only [S3, S2, S1, encodeState, Function.update_apply, reduceCtorEq, ↓reduceIte,
        List.length_nil, one_mul, ramStepCost]; nlinarith
  | @loadArr s addr dst B M hb =>
    have haddr : (bitsOfNat (s.regs addr)).length ≤ B := hb.1 addr
    have hdst : (bitsOfNat (s.regs dst)).length ≤ B := hb.1 dst
    have hread : (bitsOfNat (memRead s.mem (s.regs addr))).length ≤ B :=
      memRead_bitsOfNat_length_le hb.2.2
    have p1 := copyStack_exec (.reg addr) .t0 .t2 (by simp) (by simp) (by simp) v (encodeState s) rfl
    let S1 := Function.update (encodeState s) .t0 (encodeState s (.reg addr))
    have p2 := loadArrCore_exec .memL .memR .t0 .t1 .t2
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
      B M s.mem (s.regs addr) none S1
      (by simp [S1, encodeState]) (by simp [S1, encodeState])
      (by simp [S1, encodeState]) (by simp [S1, encodeState]) (by simp [S1, encodeState])
      hb.2.1 haddr hb.2.2
    let S2 := Function.update (Function.update S1 .t0 []) .t1 (bitsOfNat (memRead s.mem (s.regs addr)))
    have p3 := moveStack_exec .t1 (.reg dst) .t0 (by simp) (by simp) (by simp) none S2
      (by simp [S2])
    refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2 p3)) ?_ ?_
    · congr 1; funext j
      cases j <;> simp [S2, S1, encodeState, RAMState.setReg, Function.update_apply]
      split_ifs <;> rfl
    · simp only [S2, S1, encodeState, Function.update_apply, reduceCtorEq, ↓reduceIte,
        List.length_nil, one_mul, ramStepCost]; nlinarith
  | @storeArr s addr val B M hb1 hb2 =>
    have haddr : (bitsOfNat (s.regs addr)).length ≤ B := hb1.1 addr
    have hval : (bitsOfNat (s.regs val)).length ≤ B := hb1.1 val
    have hidxM : s.regs addr < M := by
      have hlen := hb2.2.1
      dsimp only at hlen
      rw [memWrite_length] at hlen
      omega
    have p1 := copyStack_exec (.reg addr) .t0 .t2 (by simp) (by simp) (by simp) v (encodeState s) rfl
    let S1 := Function.update (encodeState s) .t0 (encodeState s (.reg addr))
    have p2 := copyStack_exec (.reg val) .t1 .t2 (by simp) (by simp) (by simp) none S1
      (by simp [S1, encodeState])
    let S2 := Function.update S1 .t1 (S1 (.reg val))
    have p3 := storeArrCore_exec .memL .memR .t0 .t1 .t2
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
      B M s.mem (s.regs addr) (s.regs val) none S2
      (by simp [S2, S1, encodeState]) (by simp [S2, S1, encodeState])
      (by simp [S2, S1, encodeState]) (by simp [S2, S1, encodeState]) (by simp [S2, S1, encodeState])
      hidxM haddr hval hb1.2.2
    refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2 p3)) ?_ ?_
    · congr 1; funext j
      cases j <;> simp [S2, S1, encodeState]
    · simp only [S1, encodeState, Function.update_apply, reduceCtorEq, ↓reduceIte,
        List.length_nil, one_mul, ramStepCost]; nlinarith
  | @readInp s dst B M hb1 _ =>
    have hdst : (bitsOfNat (s.regs dst)).length ≤ B := hb1.1 dst
    have p := readInputBit_exec .inp (.reg dst) (by simp) v (encodeState s)
    refine exec_congr p ?_ ?_
    · congr 1; funext j; cases j <;> simp [encodeState, Function.update_apply]
      split_ifs <;> rfl
    · simp only [encodeState, one_mul, ramStepCost]; nlinarith
  | @writeOut s src B M _ =>
    have p := writeOutputBit_exec (.reg src) .outBuf (s.regs src) v (encodeState s) rfl
    refine exec_congr p ?_ ?_
    · congr 1; funext j; cases j <;> simp [encodeState]
    · simp only [one_mul, ramStepCost]; nlinarith
  | @ifNz_true s s' cond thn els k B M hc _ ih =>
    have hp : Option.isSome (encodeState s (.reg cond)).head? = true := by
      simp [encodeState, bitsOfNat_head?_isSome, hc]
    have h := Code.ifPeek_true (.reg cond) Option.isSome (compileProg thn) (compileProg els)
      (d := (v, encodeState s)) hp (ih _)
    refine exec_congr h rfl ?_
    have h1 := one_le_ramStepCost B M
    rw [Nat.add_mul, one_mul]; omega
  | @ifNz_false s s' cond thn els k B M hc _ ih =>
    have hp : Option.isSome (encodeState s (.reg cond)).head? = false := by
      simp [encodeState, bitsOfNat_head?_isSome, hc]
    have h := Code.ifPeek_false (.reg cond) Option.isSome (compileProg thn) (compileProg els)
      (d := (v, encodeState s)) hp (ih _)
    refine exec_congr h rfl ?_
    have h1 := one_le_ramStepCost B M
    rw [Nat.add_mul, one_mul]; omega
  | @whileNz_false s cond body B M _ hc =>
    have hp : Option.isSome (encodeState s (.reg cond)).head? = false := by
      simp [encodeState, bitsOfNat_head?_isSome, hc]
    have h := Code.while_false (.reg cond) Option.isSome (compileProg body) (v, encodeState s) hp
    refine exec_congr h ?_ (by simp [one_le_ramStepCost])
    congr 1
    simp [encodeState, hc, bitsOfNat]
  | @whileNz_true s sMid s' cond body k1 k2 B M hc _ _ ih1 ih2 =>
    have hp : Option.isSome (encodeState s (.reg cond)).head? = true := by
      simp [encodeState, bitsOfNat_head?_isSome, hc]
    have htail : (Code.whilePeek (.reg cond) Option.isSome (compileProg body)).Exec
        (none, encodeState sMid) (none, encodeState s') (k2 * ramStepCost B M) := ih2 none
    have h := Code.while_true (.reg cond) Option.isSome (compileProg body)
      (d := (v, encodeState s)) hp (ih1 _) htail
    refine exec_congr h rfl ?_
    have h1 := one_le_ramStepCost B M
    nlinarith

/-- Clear registers `0 .. n-1`. -/
def clearRegsAux {R : ℕ} : (n : ℕ) → n ≤ R → Code (RAMKey R)
  | 0, _ => noop
  | n + 1, hn => Code.seq (clearStack (.reg ⟨n, hn⟩)) (clearRegsAux n (Nat.le_of_succ_le hn))

/-- Clear all `R` registers. -/
def clearAllRegs (R : ℕ) : Code (RAMKey R) := clearRegsAux R le_rfl

lemma clearRegsAux_exec {R : ℕ} (n : ℕ) (hn : n ≤ R) (B : ℕ)
    (v : Option Bool) (S : RAMKey R → List Bool)
    (hB : ∀ (i : Fin R), i.val < n → (S (.reg i)).length ≤ B) :
    (clearRegsAux n hn).Exec (v, S)
      (none, fun k => match k with
        | .reg i => if i.val < n then [] else S (.reg i)
        | k => S k)
      (n * (2 * B + 1) + 1) := by
  induction n generalizing v S with
  | zero =>
    refine exec_congr (noop_exec v S) ?_ (by omega)
    congr 1; funext k; cases k <;> simp
  | succ n ih =>
    have p1 := clearStack_exec (.reg ⟨n, hn⟩) v S
    let S1 := Function.update S (.reg ⟨n, hn⟩) []
    have hB1 : ∀ (i : Fin R), i.val < n → (S1 (.reg i)).length ≤ B := by
      intro i hi
      have hne : (RAMKey.reg i : RAMKey R) ≠ .reg ⟨n, hn⟩ := by
        intro h; injection h with h'; have := congrArg Fin.val h'; simp at this; omega
      simp only [S1, Function.update_of_ne hne]
      exact hB i (Nat.lt_succ_of_lt hi)
    have p2 := ih (Nat.le_of_succ_le hn) none S1 hB1
    refine exec_congr (Code.seq_exec _ _ p1 p2) ?_ ?_
    · congr 1; funext k
      cases k with
      | reg i =>
        dsimp only
        by_cases hlt : i.val < n
        · have hlt' : i.val < n + 1 := Nat.lt_succ_of_lt hlt
          simp [hlt, hlt']
        · by_cases heq : i.val = n
          · have hlt' : i.val < n + 1 := by omega
            have hi_eq : i = ⟨n, hn⟩ := Fin.ext heq
            simp [S1, hlt, hlt', hi_eq]
          · have hlt' : ¬ i.val < n + 1 := by omega
            have hne : (RAMKey.reg i : RAMKey R) ≠ .reg ⟨n, hn⟩ := by
              intro h; injection h with h'; exact heq (congrArg Fin.val h')
            simp [S1, hlt, hlt', Function.update_of_ne hne]
      | inp | out | outBuf | memL | memR | t0 | t1 | t2 | t3 | t4 | t5 | t6 | t7 | t8 =>
        simp [S1]
    · have hlen : (S (.reg ⟨n, hn⟩)).length ≤ B := hB ⟨n, hn⟩ (Nat.lt_succ_self n)
      nlinarith

/-- Full compiled TM2 program: runs `compileProg P`, clears all auxiliary stacks, and
reverses `outBuf` onto `out` in FIFO order. -/
def compileFull {R : ℕ} (P : RAMProg R) : Code (RAMKey R) :=
  Code.seq (compileProg P)
    (Code.seq (clearAllRegs R)
      (Code.seq (clearStack .inp)
        (Code.seq (clearStack .memR) (revInto .outBuf .out))))

theorem compileFull_exec {R : ℕ} (P : RAMProg R) (x : Str) (s' : RAMState R) (k B M : ℕ)
    (h : P.ExecExact (RAMState.init x) s' k B M) :
    (compileFull P).Exec
      (none, Function.update (fun _ => []) .inp x)
      (none, Function.update (fun _ => []) .out s'.out)
      (k * ramStepCost B M + R * (2 * B + 1) + 2 * x.length + 2 * M * (2 * B + 1) + 2 * k + 5) := by
  have hinv := h.invariants
  have hb' := hinv.2.1
  have hinp : s'.inp.length ≤ x.length := hinv.2.2.1
  have hout : s'.out.length ≤ k := by simpa [RAMState.init] using hinv.2.2.2
  have p1 : (compileProg P).Exec (none, Function.update (fun _ => []) .inp x)
      (none, encodeState s') (k * ramStepCost B M) := by
    rw [← encodeState_init x]
    exact compileProg_exec h none
  have p2 := clearRegsAux_exec R le_rfl B none (encodeState s') (fun i _ => hb'.1 i)
  let S2 : RAMKey R → List Bool := fun j => match j with
    | .reg i => if i.val < R then [] else encodeState s' (.reg i)
    | j => encodeState s' j
  have p3 := clearStack_exec .inp none S2
  let S3 := Function.update S2 .inp []
  have p4 := clearStack_exec .memR none S3
  let S4 := Function.update S3 .memR []
  have p5 := revInto_exec .outBuf .out (by simp) none S4
  refine exec_congr (Code.seq_exec _ _ p1 (Code.seq_exec _ _ p2
    (Code.seq_exec _ _ p3 (Code.seq_exec _ _ p4 p5)))) ?_ ?_
  · congr 1; funext j
    cases j with
    | reg i => simp [S4, S3, S2, i.isLt]
    | inp | out | outBuf | memL | memR | t0 | t1 | t2 | t3 | t4 | t5 | t6 | t7 | t8 =>
      simp [S4, S3, S2, encodeState]
  · have hmem : (S3 .memR).length ≤ M * (2 * B + 1) := by
      simp only [S3, S2, Function.update_apply, reduceCtorEq, ↓reduceIte, encodeState]
      exact (encMem_length_le s'.mem B hb'.2.2).trans (Nat.mul_le_mul_right _ hb'.2.1)
    have hinp_len : (S2 .inp).length ≤ x.length := by simpa [S2, encodeState] using hinp
    have hout_len : (S4 .outBuf).length ≤ k := by
      simpa [S4, S3, S2, encodeState] using hout
    nlinarith

/-- **Master Theorem (`RAMProg.polyTimeComputable`)**:
Any imperative `RAMProg R` computing `f : Str → Str` within polynomially bounded RAM steps,
bit-lengths, and memory size yields `QAlgorithms.Complexity.PolyTimeComputable f`. -/
theorem RAMProg.polyTimeComputable {R : ℕ} (P : RAMProg R) (f : Str → Str)
    (pSteps pBits pMem : Polynomial ℕ)
    (hspec : ∀ x : Str, ∃ s' : RAMState R,
      s'.out = f x ∧
      P.ExecIn (RAMState.init x) s'
        (pSteps.eval x.length) (pBits.eval x.length) (pMem.eval x.length)) :
    PolyTimeComputable f := by
  let pB : Polynomial ℕ := pBits + 1
  let pM : Polynomial ℕ := pMem + 1
  let pTime : Polynomial ℕ :=
    pSteps * (Polynomial.C 80 * pB ^ 2 + Polynomial.C 40 * pM * pB) +
      Polynomial.C R * (Polynomial.C 2 * pB) +
      Polynomial.C 2 * Polynomial.X +
      Polynomial.C 4 * pM * pB +
      Polynomial.C 2 * pSteps +
      Polynomial.C 10
  refine ⟨{
    tm := Code.toMachine (compileFull P) .inp .out
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := pTime
    outputsFun := fun x => by
      have hexec : (compileFull P).Exec
          (none, Function.update (fun _ => []) .inp x)
          (none, Function.update (fun _ => []) .out (f x))
          (pTime.eval x.length) := by
        obtain ⟨s', hout, k, hk, hex⟩ := hspec x
        have hfull := compileFull_exec P x s' k (pBits.eval x.length) (pMem.eval x.length) hex
        rw [hout] at hfull
        have hbound :
            k * ramStepCost (pBits.eval x.length) (pMem.eval x.length) +
              R * (2 * pBits.eval x.length + 1) + 2 * x.length +
              2 * pMem.eval x.length * (2 * pBits.eval x.length + 1) + 2 * k + 5 ≤
            pTime.eval x.length := by
          have hk_mul : k * ramStepCost (pBits.eval x.length) (pMem.eval x.length) ≤
              pSteps.eval x.length * ramStepCost (pBits.eval x.length) (pMem.eval x.length) :=
            Nat.mul_le_mul_right _ hk
          simp only [pTime, pB, pM, ramStepCost, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] at hk_mul ⊢
          nlinarith
        exact Code.exec_mono (compileFull P) hfull hbound
      simpa using Code.outputs (compileFull P) .inp .out x (f x) (pTime.eval x.length) hexec
  }⟩

end QMC.QMA.PolyRAM
