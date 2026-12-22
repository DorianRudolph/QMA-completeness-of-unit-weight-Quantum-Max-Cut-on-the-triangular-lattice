import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import QMC.QMA.PolyRAM
import QMC.QMA.GateCompilers
import QMC.QMA.QMCProblem
import QMC.Preconditions.PiddockFull
import QMC.Preconditions.PiddockGadgets
import QMC.Reduction.MainTheorem


set_option backward.isDefEq.respectTransparency false

namespace QMC.QMA

open QAlgorithms.Complexity QMAPerfectCompleteness.Main QMAPerfectCompleteness.Uniformity
open QMC.QMA.PolyRAM QMC.QMA.GateCompilers
open QMC.Spin QMC.Routing QMC.Reduction
open QMC.Preconditions.BDL QMC.Preconditions.Tensor QMC.Preconditions.CMP
open QMC.Preconditions.CMPGlobal QMC.Preconditions.Mediator QMC.Preconditions.KSV
open QMC.Preconditions.RealCircuit QMC.Preconditions.SnakeCircuit
open QMC.Preconditions.SingletDimer QMC.Preconditions.SignedToPosTri
open QMC.Preconditions.SubdivideGrid QMC.Preconditions.CrossBoxTri
open QMC.Preconditions.OrthoRoute13 QMC.Preconditions.GridToSignedTri
open QMC.Preconditions.GridPauliToHeis QMC.Preconditions.PiddockFull


/-! ## Section 1: Verified `Imp` DSL → `RAMProg 24`, Binary/Signed Encoding, and `RawWeightedTriInstance` -/

section ImpRAM

/-- Iterated composition preserves `PolyTimeComputable` for any fixed constant `k : ℕ`. -/
theorem polyTimeComputable_iterate {f : Str → Str} (hf : PolyTimeComputable f) (k : ℕ) :
    PolyTimeComputable (f^[k]) := by
  induction k with
  | zero => exact polyTimeComputable_id
  | succ k ih =>
    have hcomp : f^[k + 1] = f ∘ f^[k] := by
      funext x; exact Function.iterate_succ_apply' f k x
    rw [hcomp]
    exact polyTimeComputable_comp ih hf

/-- Any value `v ≤ C * (n + 1) ^ D` has binary bit-length bounded by the linear polynomial
    `C + D * (n + 1) + 1`! -/
lemma bitsOfNat_length_le_of_poly {v C D n : ℕ} (hv : v ≤ C * (n + 1) ^ D) :
    (bitsOfNat v).length ≤ C + D * (n + 1) + 1 := by
  have hlt_pow : ∀ m : ℕ, m < 2 ^ m := fun m => Nat.lt_two_pow_self
  have h1 : C < 2 ^ C := hlt_pow C
  have h2 : (n + 1) ^ D ≤ (2 ^ (n + 1)) ^ D := Nat.pow_le_pow_left (Nat.le_of_lt (hlt_pow (n + 1))) D
  have h3 : v < 2 ^ (C + D * (n + 1) + 1) := by
    calc v ≤ C * (n + 1) ^ D := hv
      _ ≤ C * (2 ^ (n + 1)) ^ D := Nat.mul_le_mul_left C h2
      _ = C * 2 ^ (D * (n + 1)) := by rw [← pow_mul, mul_comm (n + 1) D]
      _ < 2 ^ C * 2 ^ (D * (n + 1)) :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
      _ = 2 ^ (C + D * (n + 1)) := (pow_add 2 C (D * (n + 1))).symm
      _ ≤ 2 ^ (C + D * (n + 1) + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  exact bitsOfNat_length_le_of_lt_two_pow h3

/-- Value-bounded predicate on `RAMState R`: every register and memory cell is `≤ V`,
    and memory length is `≤ M`. -/
def RAMValBounded {R : ℕ} (s : RAMState R) (V M : ℕ) : Prop :=
  (∀ i, s.regs i ≤ V) ∧ s.mem.length ≤ M ∧ (∀ v ∈ s.mem, v ≤ V)

lemma RAMValBounded.toBounded {R : ℕ} {s : RAMState R} {V B M : ℕ}
    (h : RAMValBounded s V M) (hVB : ∀ v ≤ V, (bitsOfNat v).length ≤ B) :
    s.Bounded B M :=
  ⟨fun i => hVB _ (h.1 i), h.2.1, fun v hv => hVB _ (h.2.2 v hv)⟩

/-- Pure expression AST over 16 user registers and RAM memory. -/
inductive RExpr where
  | reg (i : Fin 16)
  | const (n : ℕ)
  | add (a b : RExpr)
  | sub (a b : RExpr)
  | mul (a b : RExpr)
  | div (a b : RExpr)
  | mod (a b : RExpr)
  | lt (a b : RExpr)
  | eq (a b : RExpr)
  | load (a : RExpr)

/-- Pure semantics of `RExpr`. -/
def RExpr.eval (regs : Fin 16 → ℕ) (mem : List ℕ) : RExpr → ℕ
  | .reg i => regs i
  | .const n => n
  | .add a b => a.eval regs mem + b.eval regs mem
  | .sub a b => a.eval regs mem - b.eval regs mem
  | .mul a b => a.eval regs mem * b.eval regs mem
  | .div a b => a.eval regs mem / b.eval regs mem
  | .mod a b => a.eval regs mem % b.eval regs mem
  | .lt a b => if a.eval regs mem < b.eval regs mem then 1 else 0
  | .eq a b => if a.eval regs mem = b.eval regs mem then 1 else 0
  | .load a => memRead mem (a.eval regs mem)

/-- Scratch-register depth needed to compile `RExpr`. -/
def RExpr.depth : RExpr → ℕ
  | .reg _ => 1
  | .const _ => 1
  | .add a b => max a.depth (b.depth + 1)
  | .sub a b => max a.depth (b.depth + 1)
  | .mul a b => max a.depth (b.depth + 1)
  | .div a b => max a.depth (b.depth + 1)
  | .mod a b => max a.depth (b.depth + 1)
  | .lt a b => max a.depth (b.depth + 1)
  | .eq a b => max a.depth (b.depth + 1)
  | .load a => a.depth

/-- Exact RAM step count of `RExpr.compile`. -/
def RExpr.steps : RExpr → ℕ
  | .reg _ => 1
  | .const _ => 1
  | .add a b => a.steps + b.steps + 1
  | .sub a b => a.steps + b.steps + 1
  | .mul a b => a.steps + b.steps + 1
  | .div a b => a.steps + b.steps + 1
  | .mod a b => a.steps + b.steps + 1
  | .lt a b => a.steps + b.steps + 1
  | .eq a b => a.steps + b.steps + 1
  | .load a => a.steps + 1

/-- Maximum intermediate value produced while evaluating `RExpr`. -/
def RExpr.maxVal (regs : Fin 16 → ℕ) (mem : List ℕ) : RExpr → ℕ
  | .reg i => regs i
  | .const n => n
  | .add a b => max (max (a.maxVal regs mem) (b.maxVal regs mem)) (a.eval regs mem + b.eval regs mem)
  | .sub a b => max (max (a.maxVal regs mem) (b.maxVal regs mem)) (a.eval regs mem - b.eval regs mem)
  | .mul a b => max (max (a.maxVal regs mem) (b.maxVal regs mem)) (a.eval regs mem * b.eval regs mem)
  | .div a b => max (max (a.maxVal regs mem) (b.maxVal regs mem)) (a.eval regs mem / b.eval regs mem)
  | .mod a b => max (max (a.maxVal regs mem) (b.maxVal regs mem)) (a.eval regs mem % b.eval regs mem)
  | .lt a b => max (max (a.maxVal regs mem) (b.maxVal regs mem)) 1
  | .eq a b => max (max (a.maxVal regs mem) (b.maxVal regs mem)) 1
  | .load a => max (a.maxVal regs mem) (memRead mem (a.eval regs mem))

lemma RExpr.eval_le_maxVal (regs : Fin 16 → ℕ) (mem : List ℕ) (e : RExpr) :
    e.eval regs mem ≤ e.maxVal regs mem := by
  cases e <;> simp only [RExpr.eval, RExpr.maxVal]
  all_goals first | exact le_rfl | exact le_max_right _ _ | (split_ifs <;> omega)

/-- User register `i : Fin 16` inside `Fin 24`. -/
def uReg (i : Fin 16) : Fin 24 := ⟨i.val, by omega⟩

/-- Scratch register `d : Fin 8` (`16 + d`) inside `Fin 24`. -/
def sReg (d : ℕ) : Fin 24 := ⟨16 + d % 8, by omega⟩

/-- Compile `RExpr` into `RAMProg 24`, placing the result in `sReg d` and only modifying
    scratch registers `sReg k` with `d ≤ k < d + e.depth` (assuming `d + e.depth ≤ 8`). -/
def RExpr.compile (d : ℕ) : RExpr → RAMProg 24
  | .reg i => .copy (uReg i) (sReg d)
  | .const n => .setConst (sReg d) n
  | .add a b => .seq (a.compile d) (.seq (b.compile (d + 1)) (.add (sReg d) (sReg (d + 1)) (sReg d)))
  | .sub a b => .seq (a.compile d) (.seq (b.compile (d + 1)) (.sub (sReg d) (sReg (d + 1)) (sReg d)))
  | .mul a b => .seq (a.compile d) (.seq (b.compile (d + 1)) (.mul (sReg d) (sReg (d + 1)) (sReg d)))
  | .div a b => .seq (a.compile d) (.seq (b.compile (d + 1)) (.div (sReg d) (sReg (d + 1)) (sReg d)))
  | .mod a b => .seq (a.compile d) (.seq (b.compile (d + 1)) (.mod (sReg d) (sReg (d + 1)) (sReg d)))
  | .lt a b => .seq (a.compile d) (.seq (b.compile (d + 1)) (.lt (sReg d) (sReg (d + 1)) (sReg d)))
  | .eq a b => .seq (a.compile d) (.seq (b.compile (d + 1)) (.eq (sReg d) (sReg (d + 1)) (sReg d)))
  | .load a => .seq (a.compile d) (.loadArr (sReg d) (sReg d))

/-- High-level structured imperative language over 16 registers + dynamic `ℕ` array + bit streams. -/
inductive Imp where
  | skip : Imp
  | seq : Imp → Imp → Imp
  | assign (dst : Fin 16) (e : RExpr) : Imp
  | store (addr val : RExpr) : Imp
  | readInp (dst : Fin 16) : Imp
  | writeOut (e : RExpr) : Imp
  | ifNz (cond : RExpr) (thn els : Imp) : Imp
  | whileNz (cond : RExpr) (body : Imp) : Imp

/-- Depth well-formedness for `Imp` (all expressions fit in the 8 scratch registers). -/
def Imp.depthOk : Imp → Prop
  | .skip => True
  | .seq p q => p.depthOk ∧ q.depthOk
  | .assign _ e => e.depth ≤ 8
  | .store a v => a.depth ≤ 8 ∧ v.depth ≤ 7
  | .readInp _ => True
  | .writeOut e => e.depth ≤ 8
  | .ifNz c t e => c.depth ≤ 8 ∧ t.depthOk ∧ e.depthOk
  | .whileNz c b => c.depth ≤ 8 ∧ b.depthOk

/-- Compile `Imp` to `RAMProg 24`. -/
def Imp.compile : Imp → RAMProg 24
  | .skip => .skip
  | .seq p q => .seq p.compile q.compile
  | .assign dst e => .seq (e.compile 0) (.copy (sReg 0) (uReg dst))
  | .store a v => .seq (a.compile 0) (.seq (v.compile 1) (.storeArr (sReg 0) (sReg 1)))
  | .readInp dst => .readInp (uReg dst)
  | .writeOut e => .seq (e.compile 0) (.writeOut (sReg 0))
  | .ifNz c t e => .seq (c.compile 0) (.ifNz (sReg 0) t.compile e.compile)
  | .whileNz c b =>
      .seq (c.compile 0) (.whileNz (sReg 0) (.seq b.compile (c.compile 0)))

/-- Abstract state of an `Imp` program (16 user registers + memory + I/O streams). -/
structure ImpState where
  regs : Fin 16 → ℕ
  mem : List ℕ
  inp : Str
  out : Str

def ImpState.init (x : Str) : ImpState := ⟨fun _ => 0, [], x, []⟩

def ImpState.setReg (s : ImpState) (r : Fin 16) (v : ℕ) : ImpState :=
  { s with regs := Function.update s.regs r v }

def ImpState.ValBounded (s : ImpState) (V M : ℕ) : Prop :=
  (∀ i, s.regs i ≤ V) ∧ s.mem.length ≤ M ∧ (∀ v ∈ s.mem, v ≤ V)

lemma ImpState.init_valBounded (x : Str) (V M : ℕ) :
    (ImpState.init x).ValBounded V M :=
  ⟨fun _ => Nat.zero_le V, Nat.zero_le M, fun _ h => by simp [ImpState.init] at h⟩

lemma ImpState.ValBounded.mono {s : ImpState} {V1 V2 M1 M2 : ℕ}
    (h : s.ValBounded V1 M1) (hV : V1 ≤ V2) (hM : M1 ≤ M2) : s.ValBounded V2 M2 :=
  ⟨fun i => (h.1 i).trans hV, h.2.1.trans hM, fun v hv => (h.2.2 v hv).trans hV⟩

lemma ImpState.ValBounded.setReg {s : ImpState} {r : Fin 16} {v V M : ℕ}
    (h : s.ValBounded V M) (hv : v ≤ V) : (s.setReg r v).ValBounded V M := by
  refine ⟨fun i => ?_, h.2.1, h.2.2⟩
  dsimp only [ImpState.setReg]
  by_cases hi : i = r
  · subst hi; simp [hv]
  · simp [Function.update_of_ne hi, h.1 i]

/-- Value-bounded big-step semantics for `Imp` (cleanly tracks RAM step budget, max value `V`,
    and max memory size `M`). -/
inductive Imp.ExecV : Imp → ImpState → ImpState → ℕ → ℕ → ℕ → Prop
  | skip {s V M} :
      s.ValBounded V M →
      ExecV .skip s s 1 V M
  | seq {p q s sMid s' k1 k2 V M} :
      ExecV p s sMid k1 V M →
      ExecV q sMid s' k2 V M →
      ExecV (.seq p q) s s' (k1 + k2) V M
  | assign {s dst e V M} :
      s.ValBounded V M →
      e.maxVal s.regs s.mem ≤ V →
      ExecV (.assign dst e) s (s.setReg dst (e.eval s.regs s.mem)) (e.steps + 1) V M
  | store {s a v V M} :
      s.ValBounded V M →
      a.maxVal s.regs s.mem ≤ V →
      v.maxVal s.regs s.mem ≤ V →
      a.eval s.regs s.mem < M →
      ExecV (.store a v) s { s with mem := memWrite s.mem (a.eval s.regs s.mem) (v.eval s.regs s.mem) }
        (a.steps + v.steps + 1) V M
  | readInp {s dst V M} :
      s.ValBounded V M →
      2 ≤ V →
      ExecV (.readInp dst) s
        { s with regs := Function.update s.regs dst (readInpVal s.inp), inp := s.inp.tail } 1 V M
  | writeOut {s e V M} :
      s.ValBounded V M →
      e.maxVal s.regs s.mem ≤ V →
      ExecV (.writeOut e) s
        { s with out := s.out ++ [decide (e.eval s.regs s.mem ≠ 0)] } (e.steps + 1) V M
  | ifNz_true {s s' c t e k V M} :
      s.ValBounded V M →
      c.maxVal s.regs s.mem ≤ V →
      c.eval s.regs s.mem ≠ 0 →
      ExecV t s s' k V M →
      ExecV (.ifNz c t e) s s' (c.steps + k + 1) V M
  | ifNz_false {s s' c t e k V M} :
      s.ValBounded V M →
      c.maxVal s.regs s.mem ≤ V →
      c.eval s.regs s.mem = 0 →
      ExecV e s s' k V M →
      ExecV (.ifNz c t e) s s' (c.steps + k + 1) V M
  | whileNz_false {s c b V M} :
      s.ValBounded V M →
      c.maxVal s.regs s.mem ≤ V →
      c.eval s.regs s.mem = 0 →
      ExecV (.whileNz c b) s s (c.steps + 1) V M
  | whileNz_true {s sMid s' c b k1 k2 V M} :
      s.ValBounded V M →
      c.maxVal s.regs s.mem ≤ V →
      c.eval s.regs s.mem ≠ 0 →
      ExecV b s sMid k1 V M →
      ExecV (.whileNz c b) sMid s' k2 V M →
      ExecV (.whileNz c b) s s' (1 + c.steps + k1 + k2) V M

/-- Step-bounded `Imp` execution relation. -/
def Imp.ExecInV (P : Imp) (s s' : ImpState) (steps V M : ℕ) : Prop :=
  ∃ k ≤ steps, P.ExecV s s' k V M

lemma Imp.ExecV.mono {P : Imp} {s s' : ImpState} {k V1 V2 M1 M2 : ℕ}
    (h : P.ExecV s s' k V1 M1) (hV : V1 ≤ V2) (hM : M1 ≤ M2) :
    P.ExecV s s' k V2 M2 := by
  induction h with
  | skip hb => exact .skip (hb.mono hV hM)
  | seq _ _ ih1 ih2 => exact .seq (ih1 hV hM) (ih2 hV hM)
  | assign hb he => exact .assign (hb.mono hV hM) (he.trans hV)
  | store hb ha hv hm => exact .store (hb.mono hV hM) (ha.trans hV) (hv.trans hV) (lt_of_lt_of_le hm hM)
  | readInp hb h2 => exact .readInp (hb.mono hV hM) (h2.trans hV)
  | writeOut hb he => exact .writeOut (hb.mono hV hM) (he.trans hV)
  | ifNz_true hb hc hnz _ ih => exact .ifNz_true (hb.mono hV hM) (hc.trans hV) hnz (ih hV hM)
  | ifNz_false hb hc hz _ ih => exact .ifNz_false (hb.mono hV hM) (hc.trans hV) hz (ih hV hM)
  | whileNz_false hb hc hz => exact .whileNz_false (hb.mono hV hM) (hc.trans hV) hz
  | whileNz_true hb hc hnz _ _ ih1 ih2 =>
      exact .whileNz_true (hb.mono hV hM) (hc.trans hV) hnz (ih1 hV hM) (ih2 hV hM)

lemma Imp.ExecInV.mono {P : Imp} {s s' : ImpState} {k1 k2 V1 V2 M1 M2 : ℕ}
    (h : P.ExecInV s s' k1 V1 M1) (hk : k1 ≤ k2) (hV : V1 ≤ V2) (hM : M1 ≤ M2) :
    P.ExecInV s s' k2 V2 M2 := by
  rcases h with ⟨k, hle, hex⟩
  exact ⟨k, hle.trans hk, hex.mono hV hM⟩

lemma Imp.ExecInV.seq {p q : Imp} {s sMid s' : ImpState} {k1 k2 V M : ℕ}
    (h1 : p.ExecInV s sMid k1 V M) (h2 : q.ExecInV sMid s' k2 V M) :
    (Imp.seq p q).ExecInV s s' (k1 + k2) V M := by
  rcases h1 with ⟨j1, hj1, hx1⟩
  rcases h2 with ⟨j2, hj2, hx2⟩
  exact ⟨j1 + j2, Nat.add_le_add hj1 hj2, .seq hx1 hx2⟩

/-- Lift `ImpState` to `RAMState 24` with an arbitrary scratch register assignment `sc : Fin 8 → ℕ`. -/
def liftState (s : ImpState) (sc : Fin 8 → ℕ) : RAMState 24 where
  regs i := if h : i.val < 16 then s.regs ⟨i.val, h⟩ else sc ⟨i.val - 16, by omega⟩
  mem := s.mem
  inp := s.inp
  out := s.out

lemma liftState_uReg (s : ImpState) (sc : Fin 8 → ℕ) (i : Fin 16) :
    (liftState s sc).regs (uReg i) = s.regs i := by
  simp [liftState, uReg, i.isLt]

lemma liftState_sReg (s : ImpState) (sc : Fin 8 → ℕ) {d : ℕ} (hd : d < 8) :
    (liftState s sc).regs (sReg d) = sc ⟨d, hd⟩ := by
  have h1 : ¬(16 + d % 8 < 16) := by omega
  have h2 : d % 8 = d := Nat.mod_eq_of_lt hd
  simp only [liftState, sReg, h1, ↓reduceDIte]
  congr 1; apply Fin.ext; simp [h2]

lemma liftState_valBounded {s : ImpState} {sc : Fin 8 → ℕ} {V M : ℕ}
    (hs : s.ValBounded V M) (hsc : ∀ k, sc k ≤ V) :
    RAMValBounded (liftState s sc) V M := by
  refine ⟨fun i => ?_, hs.2.1, hs.2.2⟩
  dsimp only [liftState]; split_ifs with h
  · exact hs.1 ⟨i.val, h⟩
  · exact hsc ⟨i.val - 16, by omega⟩

lemma liftState_setReg_uReg (s : ImpState) (sc : Fin 8 → ℕ) (i : Fin 16) (v : ℕ) :
    (liftState s sc).setReg (uReg i) v = liftState (s.setReg i v) sc := by
  cases s; simp only [RAMState.setReg, ImpState.setReg, liftState]
  congr 1; funext j
  by_cases hj : j = uReg i
  · subst hj; simp [uReg, i.isLt]
  · rw [Function.update_of_ne hj]
    split_ifs with hlt
    · have hne : (⟨j.val, hlt⟩ : Fin 16) ≠ i := fun h => hj (Fin.ext (by simpa [uReg] using congrArg Fin.val h))
      rw [Function.update_of_ne hne]
    · rfl

lemma liftState_setReg_sReg (s : ImpState) (sc : Fin 8 → ℕ) {d : ℕ} (hd : d < 8) (v : ℕ) :
    (liftState s sc).setReg (sReg d) v = liftState s (Function.update sc ⟨d, hd⟩ v) := by
  cases s; simp only [RAMState.setReg, liftState]
  congr 1; funext j
  have hmod : d % 8 = d := Nat.mod_eq_of_lt hd
  by_cases hj : j = sReg d
  · subst hj
    have hnot : ¬(16 + d % 8 < 16) := by omega
    simp only [sReg, Function.update_self, hnot, ↓reduceDIte]
    have hidx : (⟨16 + d % 8 - 16, by omega⟩ : Fin 8) = ⟨d, hd⟩ := Fin.ext (by simp [hmod])
    rw [hidx, Function.update_self]
  · rw [Function.update_of_ne hj]
    split_ifs with hlt
    · rfl
    · have hne : (⟨j.val - 16, by omega⟩ : Fin 8) ≠ ⟨d, hd⟩ := by
        intro h; apply hj; apply Fin.ext
        have hv := congrArg Fin.val h; simp [sReg, hmod] at hv ⊢; omega
      rw [Function.update_of_ne hne]

lemma RExpr.one_le_depth (e : RExpr) : 1 ≤ e.depth := by
  cases e with
  | reg _ | const _ => simp [RExpr.depth]
  | load a => exact a.one_le_depth
  | add _ b | sub _ b | mul _ b | div _ b | mod _ b | lt _ b | eq _ b =>
      simp only [RExpr.depth]; omega

lemma memWrite_mem_or (mem : List ℕ) (idx w u : ℕ) (hu : u ∈ memWrite mem idx w) :
    u ∈ mem ∨ u = w ∨ u = 0 := by
  unfold memWrite at hu
  split_ifs at hu with hlt
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    rw [List.length_set] at hi
    rw [List.getElem_set]
    split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (List.getElem_mem hi)
  · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hu
    rcases hu with (h1 | ⟨_, rfl⟩) | rfl
    · exact Or.inl h1
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

lemma compile_expr_exec (e : RExpr) :
    ∀ (d : ℕ) (hd : d + e.depth ≤ 8) (s : ImpState) (sc : Fin 8 → ℕ) (V B M : ℕ)
      (_hs : s.ValBounded V M) (_hsc : ∀ k, sc k ≤ V)
      (_he : e.maxVal s.regs s.mem ≤ V)
      (_hVB : ∀ v ≤ V, (bitsOfNat v).length ≤ B),
    ∃ sc' : Fin 8 → ℕ,
      (∀ k : Fin 8, k.val < d → sc' k = sc k) ∧
      sc' ⟨d, by have := e.one_le_depth; omega⟩ = e.eval s.regs s.mem ∧
      (∀ k, sc' k ≤ V) ∧
      (e.compile d).ExecExact (liftState s sc) (liftState s sc') e.steps B M := by
  have hbin : ∀ (a b : RExpr) (op : ℕ → ℕ → ℕ) (ramOp : Fin 24 → Fin 24 → Fin 24 → RAMProg 24)
      (d : ℕ) (hd : d + max a.depth (b.depth + 1) ≤ 8) (s : ImpState) (sc : Fin 8 → ℕ) (V B M : ℕ)
      (hram : ∀ (st : RAMState 24) (r1 r2 dst : Fin 24),
        st.Bounded B M → (st.setReg dst (op (st.regs r1) (st.regs r2))).Bounded B M →
        (ramOp r1 r2 dst).ExecExact st (st.setReg dst (op (st.regs r1) (st.regs r2))) 1 B M)
      (hs : s.ValBounded V M) (hsc : ∀ k, sc k ≤ V)
      (ha_le : a.maxVal s.regs s.mem ≤ V) (hb_le : b.maxVal s.regs s.mem ≤ V)
      (hr_le : op (a.eval s.regs s.mem) (b.eval s.regs s.mem) ≤ V)
      (hVB : ∀ v ≤ V, (bitsOfNat v).length ≤ B)
      (iha : ∃ sc1 : Fin 8 → ℕ,
        (∀ k : Fin 8, k.val < d → sc1 k = sc k) ∧
        sc1 ⟨d, by have := a.one_le_depth; omega⟩ = a.eval s.regs s.mem ∧
        (∀ k, sc1 k ≤ V) ∧
        (a.compile d).ExecExact (liftState s sc) (liftState s sc1) a.steps B M)
      (ihb : ∀ sc1 : Fin 8 → ℕ, (∀ k, sc1 k ≤ V) →
        ∃ sc2 : Fin 8 → ℕ,
          (∀ k : Fin 8, k.val < d + 1 → sc2 k = sc1 k) ∧
          sc2 ⟨d + 1, by have := b.one_le_depth; omega⟩ = b.eval s.regs s.mem ∧
          (∀ k, sc2 k ≤ V) ∧
          (b.compile (d + 1)).ExecExact (liftState s sc1) (liftState s sc2) b.steps B M),
      ∃ sc' : Fin 8 → ℕ,
        (∀ k : Fin 8, k.val < d → sc' k = sc k) ∧
        sc' ⟨d, by have := a.one_le_depth; omega⟩ = op (a.eval s.regs s.mem) (b.eval s.regs s.mem) ∧
        (∀ k, sc' k ≤ V) ∧
        (RAMProg.seq (a.compile d) (.seq (b.compile (d + 1)) (ramOp (sReg d) (sReg (d + 1)) (sReg d)))).ExecExact
          (liftState s sc) (liftState s sc') (a.steps + b.steps + 1) B M := by
    intro a b op ramOp d hd s sc V B M hram hs hsc ha_le hb_le hr_le hVB iha ihb
    have hda_pos := a.one_le_depth
    have hdb_pos := b.one_le_depth
    have hd8 : d < 8 := by omega
    have hd18 : d + 1 < 8 := by omega
    obtain ⟨sc1, hpres1, hval1, hbd1, hex1⟩ := iha
    obtain ⟨sc2, hpres2, hval2, hbd2, hex2⟩ := ihb sc1 hbd1
    have hsc2_d : sc2 ⟨d, hd8⟩ = a.eval s.regs s.mem := (hpres2 ⟨d, hd8⟩ (Nat.lt_succ_self d)).trans hval1
    let sc3 := Function.update sc2 ⟨d, hd8⟩ (op (a.eval s.regs s.mem) (b.eval s.regs s.mem))
    have hbd3 : ∀ k, sc3 k ≤ V := fun k => by
      by_cases hk : k = ⟨d, hd8⟩
      · subst hk; simp [sc3, hr_le]
      · simp [sc3, Function.update_of_ne hk, hbd2 k]
    have hex3 := hram (liftState s sc2) (sReg d) (sReg (d + 1)) (sReg d)
      ((liftState_valBounded hs hbd2).toBounded hVB) (by
        rw [liftState_sReg s sc2 hd8, liftState_sReg s sc2 hd18, hsc2_d, hval2, liftState_setReg_sReg s sc2 hd8]
        exact (liftState_valBounded hs hbd3).toBounded hVB)
    rw [liftState_sReg s sc2 hd8, liftState_sReg s sc2 hd18, hsc2_d, hval2, liftState_setReg_sReg s sc2 hd8] at hex3
    refine ⟨sc3, fun k hk => ?_, by simp [sc3], hbd3, ?_⟩
    · have hne : k ≠ ⟨d, hd8⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
      simp [sc3, Function.update_of_ne hne, hpres2 k (by omega), hpres1 k hk]
    · have hstep : a.steps + (b.steps + 1) = a.steps + b.steps + 1 := by omega
      rw [← hstep]; exact .seq hex1 (.seq hex2 hex3)
  induction e with
  | reg i =>
    intro d hd s sc V B M hs hsc he hVB
    have hd8 : d < 8 := by simp [RExpr.depth] at hd; omega
    let sc' := Function.update sc ⟨d, hd8⟩ (s.regs i)
    refine ⟨sc', fun k hk => by
        have hne : k ≠ ⟨d, hd8⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
        simp [sc', Function.update_of_ne hne],
      by simp [sc', RExpr.eval], fun k => ?_, ?_⟩
    · by_cases hk : k = ⟨d, hd8⟩
      · subst hk; simp [sc', hs.1 i]
      · simp [sc', Function.update_of_ne hk, hsc k]
    · have h := RAMProg.ExecExact.copy (s := liftState s sc) (src := uReg i) (dst := sReg d)
        ((liftState_valBounded hs hsc).toBounded hVB)
      rw [liftState_uReg, liftState_setReg_sReg s sc hd8] at h
      exact h
  | const n =>
    intro d hd s sc V B M hs hsc he hVB
    have hd8 : d < 8 := by simp [RExpr.depth] at hd; omega
    let sc' := Function.update sc ⟨d, hd8⟩ n
    have hsc' : ∀ k, sc' k ≤ V := fun k => by
      by_cases hk : k = ⟨d, hd8⟩
      · subst hk; simp [sc']; exact he
      · simp [sc', Function.update_of_ne hk, hsc k]
    refine ⟨sc', fun k hk => by
        have hne : k ≠ ⟨d, hd8⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
        simp [sc', Function.update_of_ne hne],
      by simp [sc', RExpr.eval], hsc', ?_⟩
    have hb2 : ((liftState s sc).setReg (sReg d) n).Bounded B M := by
      rw [liftState_setReg_sReg s sc hd8]
      exact (liftState_valBounded hs hsc').toBounded hVB
    have h := RAMProg.ExecExact.setConst (s := liftState s sc) (dst := sReg d) (val := n)
      ((liftState_valBounded hs hsc).toBounded hVB) hb2
    rw [liftState_setReg_sReg s sc hd8] at h
    exact h
  | load a ih =>
    intro d hd s sc V B M hs hsc he hVB
    have hda := a.one_le_depth
    have hd8 : d < 8 := by simp [RExpr.depth] at hd; omega
    have ha_le : a.maxVal s.regs s.mem ≤ V := le_trans (le_max_left _ _) he
    have hres_le : memRead s.mem (a.eval s.regs s.mem) ≤ V := le_trans (le_max_right _ _) he
    obtain ⟨sc1, hpres1, hval1, hbd1, hex1⟩ := ih d hd s sc V B M hs hsc ha_le hVB
    let sc2 := Function.update sc1 ⟨d, hd8⟩ (memRead s.mem (a.eval s.regs s.mem))
    have hbd2 : ∀ k, sc2 k ≤ V := fun k => by
      by_cases hk : k = ⟨d, hd8⟩
      · subst hk; simp [sc2, hres_le]
      · simp [sc2, Function.update_of_ne hk, hbd1 k]
    have hex2 := RAMProg.ExecExact.loadArr (s := liftState s sc1) (addr := sReg d) (dst := sReg d)
      ((liftState_valBounded hs hbd1).toBounded hVB)
    rw [liftState_sReg s sc1 hd8, hval1, liftState_setReg_sReg s sc1 hd8] at hex2
    refine ⟨sc2, fun k hk => ?_, by simp [sc2, RExpr.eval], hbd2, .seq hex1 hex2⟩
    have hne : k ≠ ⟨d, hd8⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
    simp [sc2, Function.update_of_ne hne, hpres1 k hk]
  | add a b iha ihb =>
    intro d hd s sc V B M hs hsc he hVB
    have hda : d + a.depth ≤ 8 := by simp [RExpr.depth] at hd; omega
    have hdb : (d + 1) + b.depth ≤ 8 := by simp [RExpr.depth] at hd; omega
    have ha_le : a.maxVal s.regs s.mem ≤ V := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) he)
    have hb_le : b.maxVal s.regs s.mem ≤ V := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) he)
    have hr_le : a.eval s.regs s.mem + b.eval s.regs s.mem ≤ V := le_trans (le_max_right _ _) he
    exact hbin a b (· + ·) RAMProg.add d hd s sc V B M (fun _ _ _ _ h1 h2 => .add h1 h2) hs hsc ha_le hb_le hr_le hVB
      (iha d hda s sc V B M hs hsc ha_le hVB) (fun sc1 h1 => ihb (d + 1) hdb s sc1 V B M hs h1 hb_le hVB)
  | sub a b iha ihb =>
    intro d hd s sc V B M hs hsc he hVB
    have hda : d + a.depth ≤ 8 := by simp [RExpr.depth] at hd; omega
    have hdb : (d + 1) + b.depth ≤ 8 := by simp [RExpr.depth] at hd; omega
    have ha_le : a.maxVal s.regs s.mem ≤ V := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) he)
    have hb_le : b.maxVal s.regs s.mem ≤ V := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) he)
    have hr_le : a.eval s.regs s.mem - b.eval s.regs s.mem ≤ V := le_trans (le_max_right _ _) he
    exact hbin a b (· - ·) RAMProg.sub d hd s sc V B M (fun _ _ _ _ h1 h2 => .sub h1 h2) hs hsc ha_le hb_le hr_le hVB
      (iha d hda s sc V B M hs hsc ha_le hVB) (fun sc1 h1 => ihb (d + 1) hdb s sc1 V B M hs h1 hb_le hVB)
  | mul a b iha ihb =>
    intro d hd s sc V B M hs hsc he hVB
    have hda : d + a.depth ≤ 8 := by simp [RExpr.depth] at hd; omega
    have hdb : (d + 1) + b.depth ≤ 8 := by simp [RExpr.depth] at hd; omega
    have ha_le : a.maxVal s.regs s.mem ≤ V := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) he)
    have hb_le : b.maxVal s.regs s.mem ≤ V := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) he)
    have hr_le : a.eval s.regs s.mem * b.eval s.regs s.mem ≤ V := le_trans (le_max_right _ _) he
    exact hbin a b (· * ·) RAMProg.mul d hd s sc V B M (fun _ _ _ _ h1 h2 => .mul h1 h2) hs hsc ha_le hb_le hr_le hVB
      (iha d hda s sc V B M hs hsc ha_le hVB) (fun sc1 h1 => ihb (d + 1) hdb s sc1 V B M hs h1 hb_le hVB)
  | div a b iha ihb =>
    intro d hd s sc V B M hs hsc he hVB
    have hda : d + a.depth ≤ 8 := by simp [RExpr.depth] at hd; omega
    have hdb : (d + 1) + b.depth ≤ 8 := by simp [RExpr.depth] at hd; omega
    have ha_le : a.maxVal s.regs s.mem ≤ V := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) he)
    have hb_le : b.maxVal s.regs s.mem ≤ V := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) he)
    have hr_le : a.eval s.regs s.mem / b.eval s.regs s.mem ≤ V := le_trans (le_max_right _ _) he
    exact hbin a b (· / ·) RAMProg.div d hd s sc V B M (fun _ _ _ _ h1 h2 => .div h1 h2) hs hsc ha_le hb_le hr_le hVB
      (iha d hda s sc V B M hs hsc ha_le hVB) (fun sc1 h1 => ihb (d + 1) hdb s sc1 V B M hs h1 hb_le hVB)
  | mod a b iha ihb =>
    intro d hd s sc V B M hs hsc he hVB
    have hda : d + a.depth ≤ 8 := by simp [RExpr.depth] at hd; omega
    have hdb : (d + 1) + b.depth ≤ 8 := by simp [RExpr.depth] at hd; omega
    have ha_le : a.maxVal s.regs s.mem ≤ V := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) he)
    have hb_le : b.maxVal s.regs s.mem ≤ V := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) he)
    have hr_le : a.eval s.regs s.mem % b.eval s.regs s.mem ≤ V := le_trans (le_max_right _ _) he
    exact hbin a b (· % ·) RAMProg.mod d hd s sc V B M (fun _ _ _ _ h1 h2 => .mod h1 h2) hs hsc ha_le hb_le hr_le hVB
      (iha d hda s sc V B M hs hsc ha_le hVB) (fun sc1 h1 => ihb (d + 1) hdb s sc1 V B M hs h1 hb_le hVB)
  | lt a b iha ihb =>
    intro d hd s sc V B M hs hsc he hVB
    have hda : d + a.depth ≤ 8 := by simp [RExpr.depth] at hd; omega
    have hdb : (d + 1) + b.depth ≤ 8 := by simp [RExpr.depth] at hd; omega
    have ha_le : a.maxVal s.regs s.mem ≤ V := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) he)
    have hb_le : b.maxVal s.regs s.mem ≤ V := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) he)
    have h1_le : 1 ≤ V := le_trans (le_max_right _ _) he
    have hr_le : (if a.eval s.regs s.mem < b.eval s.regs s.mem then 1 else 0) ≤ V := by split_ifs <;> omega
    exact hbin a b (fun x y => if x < y then 1 else 0) RAMProg.lt d hd s sc V B M (fun _ _ _ _ h1 h2 => .lt h1 h2)
      hs hsc ha_le hb_le hr_le hVB
      (iha d hda s sc V B M hs hsc ha_le hVB) (fun sc1 h1 => ihb (d + 1) hdb s sc1 V B M hs h1 hb_le hVB)
  | eq a b iha ihb =>
    intro d hd s sc V B M hs hsc he hVB
    have hda : d + a.depth ≤ 8 := by simp [RExpr.depth] at hd; omega
    have hdb : (d + 1) + b.depth ≤ 8 := by simp [RExpr.depth] at hd; omega
    have ha_le : a.maxVal s.regs s.mem ≤ V := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) he)
    have hb_le : b.maxVal s.regs s.mem ≤ V := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) he)
    have h1_le : 1 ≤ V := le_trans (le_max_right _ _) he
    have hr_le : (if a.eval s.regs s.mem = b.eval s.regs s.mem then 1 else 0) ≤ V := by split_ifs <;> omega
    exact hbin a b (fun x y => if x = y then 1 else 0) RAMProg.eq d hd s sc V B M (fun _ _ _ _ h1 h2 => .eq h1 h2)
      hs hsc ha_le hb_le hr_le hVB
      (iha d hda s sc V B M hs hsc ha_le hVB) (fun sc1 h1 => ihb (d + 1) hdb s sc1 V B M hs h1 hb_le hVB)

lemma Imp.compile_execExact_aux :
    ∀ {P : Imp} {s s' : ImpState} {k V M : ℕ},
    P.ExecV s s' k V M → P.depthOk → ∀ {B : ℕ},
    (∀ v ≤ V, (bitsOfNat v).length ≤ B) →
    (∀ sc : Fin 8 → ℕ, (∀ i, sc i ≤ V) →
      ∃ sc' : Fin 8 → ℕ, (∀ i, sc' i ≤ V) ∧
        P.compile.ExecExact (liftState s sc) (liftState s' sc') k B M) ∧
    (∀ c b, P = Imp.whileNz c b →
      ∀ sc : Fin 8 → ℕ, (∀ i, sc i ≤ V) → sc ⟨0, by decide⟩ = c.eval s.regs s.mem →
        ∃ sc' : Fin 8 → ℕ, (∀ i, sc' i ≤ V) ∧
          (RAMProg.whileNz (sReg 0) (.seq b.compile (c.compile 0))).ExecExact
            (liftState s sc) (liftState s' sc') (k - c.steps) B M ∧ c.steps ≤ k) := by
  intro P s s' k V M hex
  induction hex with
  | @skip s V M hb =>
    intro _ B hVB
    exact ⟨fun sc hsc => ⟨sc, hsc, .skip ((liftState_valBounded hb hsc).toBounded hVB)⟩,
      fun _ _ h => by cases h⟩
  | @seq p q s sMid s' k1 k2 V M _ _ ih1 ih2 =>
    intro hdok B hVB
    refine ⟨fun sc hsc => ?_, fun _ _ h => by cases h⟩
    obtain ⟨sc1, hsc1, hx1⟩ := (ih1 hdok.1 hVB).1 sc hsc
    obtain ⟨sc2, hsc2, hx2⟩ := (ih2 hdok.2 hVB).1 sc1 hsc1
    exact ⟨sc2, hsc2, .seq hx1 hx2⟩
  | @assign s dst e V M hb he =>
    intro hdok B hVB
    refine ⟨fun sc hsc => ?_, fun _ _ h => by cases h⟩
    obtain ⟨sc1, _, hval1, hbd1, hx1⟩ := compile_expr_exec e 0 (by simpa [Imp.depthOk] using hdok) s sc V B M hb hsc he hVB
    have hx2 := RAMProg.ExecExact.copy (s := liftState s sc1) (src := sReg 0) (dst := uReg dst)
      ((liftState_valBounded hb hbd1).toBounded hVB)
    rw [liftState_sReg s sc1 (by decide), hval1, liftState_setReg_uReg] at hx2
    exact ⟨sc1, hbd1, .seq hx1 hx2⟩
  | @store s a v V M hb ha hv hm =>
    intro hdok B hVB
    refine ⟨fun sc hsc => ?_, fun _ _ h => by cases h⟩
    obtain ⟨sc1, _, hval1, hbd1, hx1⟩ := compile_expr_exec a 0 (by simpa using hdok.1) s sc V B M hb hsc ha hVB
    obtain ⟨sc2, hpres2, hval2, hbd2, hx2⟩ := compile_expr_exec v 1 (by have := hdok.2; omega) s sc1 V B M hb hbd1 hv hVB
    have hsc2_0 : sc2 ⟨0, by decide⟩ = a.eval s.regs s.mem := (hpres2 ⟨0, by decide⟩ (by decide)).trans hval1
    have hmem_bd : ({ s with mem := memWrite s.mem (a.eval s.regs s.mem) (v.eval s.regs s.mem) } : ImpState).ValBounded V M := by
      refine ⟨hb.1, ?_, fun u hu => ?_⟩
      · simp only [memWrite_length]; exact max_le hb.2.1 (Nat.succ_le_of_lt hm)
      · have hv_le : v.eval s.regs s.mem ≤ V := (v.eval_le_maxVal s.regs s.mem).trans hv
        rcases memWrite_mem_or s.mem (a.eval s.regs s.mem) (v.eval s.regs s.mem) u hu with h1 | h2 | rfl
        · exact hb.2.2 u h1
        · exact h2 ▸ hv_le
        · exact Nat.zero_le V
    have hst_eq : ({ liftState s sc2 with
        mem := memWrite (liftState s sc2).mem ((liftState s sc2).regs (sReg 0)) ((liftState s sc2).regs (sReg 1)) } : RAMState 24) =
        liftState { s with mem := memWrite s.mem (a.eval s.regs s.mem) (v.eval s.regs s.mem) } sc2 := by
      rw [liftState_sReg s sc2 (by decide), liftState_sReg s sc2 (by decide), hsc2_0, hval2]
      rfl
    have hx3 := RAMProg.ExecExact.storeArr (s := liftState s sc2) (addr := sReg 0) (val := sReg 1)
      ((liftState_valBounded hb hbd2).toBounded hVB) (by
        rw [hst_eq]; exact (liftState_valBounded hmem_bd hbd2).toBounded hVB)
    rw [hst_eq] at hx3
    refine ⟨sc2, hbd2, ?_⟩
    have hstep : a.steps + (v.steps + 1) = a.steps + v.steps + 1 := by omega
    rw [← hstep]; exact .seq hx1 (.seq hx2 hx3)
  | @readInp s dst V M hb h2 =>
    intro _ B hVB
    refine ⟨fun sc hsc => ?_, fun _ _ h => by cases h⟩
    have hrv : readInpVal s.inp ≤ V := by
      cases s.inp with
      | nil => simp [readInpVal]
      | cons b bs => cases b <;> simp [readInpVal] <;> omega
    have hst : ({ s with regs := Function.update s.regs dst (readInpVal s.inp), inp := s.inp.tail } : ImpState).ValBounded V M := by
      refine ⟨fun i => ?_, hb.2.1, hb.2.2⟩
      by_cases hi : i = dst
      · subst hi; simp [hrv]
      · simp [Function.update_of_ne hi, hb.1 i]
    have hEq : ({ liftState s sc with
        regs := Function.update (liftState s sc).regs (uReg dst) (readInpVal (liftState s sc).inp),
        inp := (liftState s sc).inp.tail } : RAMState 24) =
        liftState { s with regs := Function.update s.regs dst (readInpVal s.inp), inp := s.inp.tail } sc := by
      have := liftState_setReg_uReg s sc dst (readInpVal s.inp)
      cases s; simp only [RAMState.setReg, ImpState.setReg, liftState] at this ⊢
      have hfn := congrArg RAMState.regs this
      exact congrArg (fun r => RAMState.mk r _ _ _) hfn
    have hx := RAMProg.ExecExact.readInp (s := liftState s sc) (dst := uReg dst)
      ((liftState_valBounded hb hsc).toBounded hVB) (by
        rw [hEq]; exact (liftState_valBounded hst hsc).toBounded hVB)
    rw [hEq] at hx
    exact ⟨sc, hsc, hx⟩
  | @writeOut s e V M hb he =>
    intro hdok B hVB
    refine ⟨fun sc hsc => ?_, fun _ _ h => by cases h⟩
    obtain ⟨sc1, _, hval1, hbd1, hx1⟩ := compile_expr_exec e 0 (by simpa [Imp.depthOk] using hdok) s sc V B M hb hsc he hVB
    have hEq : ({ liftState s sc1 with
        out := (liftState s sc1).out ++ [decide ((liftState s sc1).regs (sReg 0) ≠ 0)] } : RAMState 24) =
        liftState { s with out := s.out ++ [decide (e.eval s.regs s.mem ≠ 0)] } sc1 := by
      rw [liftState_sReg s sc1 (by decide), hval1]; rfl
    have hx2 := RAMProg.ExecExact.writeOut (s := liftState s sc1) (src := sReg 0)
      ((liftState_valBounded hb hbd1).toBounded hVB)
    rw [hEq] at hx2
    exact ⟨sc1, hbd1, .seq hx1 hx2⟩
  | @ifNz_true s s' c t e k V M hb hc hnz _ ih =>
    intro hdok B hVB
    refine ⟨fun sc hsc => ?_, fun _ _ h => by cases h⟩
    obtain ⟨sc1, _, hval1, hbd1, hx1⟩ := compile_expr_exec c 0 (by simpa using hdok.1) s sc V B M hb hsc hc hVB
    obtain ⟨sc2, hbd2, hx2⟩ := (ih hdok.2.1 hVB).1 sc1 hbd1
    have hx3 := RAMProg.ExecExact.ifNz_true (cond := sReg 0) (thn := t.compile) (els := e.compile)
      (by rw [liftState_sReg s sc1 (by decide), hval1]; exact hnz) hx2
    refine ⟨sc2, hbd2, ?_⟩
    have hstep : c.steps + (k + 1) = c.steps + k + 1 := by omega
    rw [← hstep]; exact .seq hx1 hx3
  | @ifNz_false s s' c t e k V M hb hc hz _ ih =>
    intro hdok B hVB
    refine ⟨fun sc hsc => ?_, fun _ _ h => by cases h⟩
    obtain ⟨sc1, _, hval1, hbd1, hx1⟩ := compile_expr_exec c 0 (by simpa using hdok.1) s sc V B M hb hsc hc hVB
    obtain ⟨sc2, hbd2, hx2⟩ := (ih hdok.2.2 hVB).1 sc1 hbd1
    have hx3 := RAMProg.ExecExact.ifNz_false (cond := sReg 0) (thn := t.compile) (els := e.compile)
      (by rw [liftState_sReg s sc1 (by decide), hval1]; exact hz) hx2
    refine ⟨sc2, hbd2, ?_⟩
    have hstep : c.steps + (k + 1) = c.steps + k + 1 := by omega
    rw [← hstep]; exact .seq hx1 hx3
  | @whileNz_false s c b V M hb hc hz =>
    intro hdok B hVB
    constructor
    · intro sc hsc
      obtain ⟨sc1, _, hval1, hbd1, hx1⟩ := compile_expr_exec c 0 (by simpa using hdok.1) s sc V B M hb hsc hc hVB
      have hx2 := RAMProg.ExecExact.whileNz_false (cond := sReg 0) (body := .seq b.compile (c.compile 0))
        ((liftState_valBounded hb hbd1).toBounded hVB) (by rw [liftState_sReg s sc1 (by decide), hval1]; exact hz)
      exact ⟨sc1, hbd1, .seq hx1 hx2⟩
    · intro c' b' heq sc hsc hcond
      cases heq
      have hx := RAMProg.ExecExact.whileNz_false (cond := sReg 0) (body := .seq b.compile (c.compile 0))
        ((liftState_valBounded hb hsc).toBounded hVB) (by rw [liftState_sReg s sc (by decide), hcond]; exact hz)
      exact ⟨sc, hsc, by simpa using hx, by omega⟩
  | @whileNz_true s sMid s' c b k1 k2 V M hb hc hnz _ htail ihb iht =>
    intro hdok B hVB
    have hloop : ∀ sc : Fin 8 → ℕ, (∀ i, sc i ≤ V) → sc ⟨0, by decide⟩ = c.eval s.regs s.mem →
        ∃ sc' : Fin 8 → ℕ, (∀ i, sc' i ≤ V) ∧
          (RAMProg.whileNz (sReg 0) (.seq b.compile (c.compile 0))).ExecExact
            (liftState s sc) (liftState s' sc') (1 + c.steps + k1 + k2 - c.steps) B M ∧
          c.steps ≤ 1 + c.steps + k1 + k2 := by
      intro sc hsc hcond
      obtain ⟨sc1, hbd1, hx1⟩ := (ihb hdok.2 hVB).1 sc hsc
      have hmid_bd : sMid.ValBounded V M ∧ c.maxVal sMid.regs sMid.mem ≤ V := by
        cases htail with
        | whileNz_false hm hcm _ => exact ⟨hm, hcm⟩
        | whileNz_true hm hcm _ _ _ => exact ⟨hm, hcm⟩
      obtain ⟨sc2, _, hval2, hbd2, hx2⟩ :=
        compile_expr_exec c 0 (by simpa using hdok.1) sMid sc1 V B M hmid_bd.1 hbd1 hmid_bd.2 hVB
      obtain ⟨sc3, hbd3, hx3, hk2⟩ := (iht hdok hVB).2 c b rfl sc2 hbd2 hval2
      have hx := RAMProg.ExecExact.whileNz_true (cond := sReg 0) (body := .seq b.compile (c.compile 0))
        (by rw [liftState_sReg s sc (by decide), hcond]; exact hnz) (.seq hx1 hx2) hx3
      have hstep : 1 + (k1 + c.steps) + (k2 - c.steps) = 1 + c.steps + k1 + k2 - c.steps := by omega
      rw [hstep] at hx
      exact ⟨sc3, hbd3, hx, by omega⟩
    constructor
    · intro sc hsc
      obtain ⟨sc1, _, hval1, hbd1, hx1⟩ := compile_expr_exec c 0 (by simpa using hdok.1) s sc V B M hb hsc hc hVB
      obtain ⟨sc2, hbd2, hx2, _⟩ := hloop sc1 hbd1 hval1
      have hstep : c.steps + (1 + c.steps + k1 + k2 - c.steps) = 1 + c.steps + k1 + k2 := by omega
      refine ⟨sc2, hbd2, ?_⟩
      rw [← hstep]; exact .seq hx1 hx2
    · intro c' b' heq sc hsc hcond
      cases heq
      exact hloop sc hsc hcond

/-- Core simulation theorem: `Imp.ExecV` compiles directly to `RAMProg.ExecExact`! -/
theorem Imp.compile_execExact {P : Imp} {s s' : ImpState} {k V M : ℕ}
    (hex : P.ExecV s s' k V M) (hdok : P.depthOk) {B : ℕ}
    (hVB : ∀ v ≤ V, (bitsOfNat v).length ≤ B) :
    ∀ sc : Fin 8 → ℕ, (∀ i, sc i ≤ V) →
    ∃ sc' : Fin 8 → ℕ, (∀ i, sc' i ≤ V) ∧
      P.compile.ExecExact (liftState s sc) (liftState s' sc') k B M :=
  (Imp.compile_execExact_aux hex hdok hVB).1

/-- **Master `Imp` Compiler Theorem**: Any `Imp` program with polynomial steps, polynomial memory,
    and polynomial bit-length bound `pBits` compiles to `PolyTimeComputable f`! -/
theorem Imp.polyTimeComputable_bits (P : Imp) (hdok : P.depthOk) (f : Str → Str)
    (pSteps pBits pMem : Polynomial ℕ) (valBound : ℕ → ℕ)
    (hVB : ∀ n v, v ≤ valBound n → (bitsOfNat v).length ≤ pBits.eval n)
    (hspec : ∀ x : Str, ∃ s' : ImpState,
      s'.out = f x ∧
      P.ExecInV (ImpState.init x) s'
        (pSteps.eval x.length) (valBound x.length) (pMem.eval x.length)) :
    PolyTimeComputable f := by
  refine RAMProg.polyTimeComputable P.compile f pSteps pBits pMem (fun x => ?_)
  obtain ⟨s', hout, k, hk, hex⟩ := hspec x
  obtain ⟨sc', _, hram⟩ := Imp.compile_execExact hex hdok (hVB x.length) (fun _ => 0) (fun _ => Nat.zero_le _)
  have hinit : liftState (ImpState.init x) (fun _ => 0) = RAMState.init x := by
    simp only [liftState, ImpState.init, RAMState.init]
    congr 1; funext i; split_ifs <;> rfl
  rw [hinit] at hram
  exact ⟨liftState s' sc', hout, k, hk, hram⟩

/-- Polynomial value-bound specialization of `Imp.polyTimeComputable_bits`. -/
theorem Imp.polyTimeComputable (P : Imp) (hdok : P.depthOk) (f : Str → Str)
    (pSteps pMem : Polynomial ℕ) (C_V D_V : ℕ)
    (hspec : ∀ x : Str, ∃ s' : ImpState,
      s'.out = f x ∧
      P.ExecInV (ImpState.init x) s'
        (pSteps.eval x.length) (C_V * (x.length + 1) ^ D_V) (pMem.eval x.length)) :
    PolyTimeComputable f := by
  let pBits : Polynomial ℕ :=
    Polynomial.C C_V + Polynomial.C D_V * (Polynomial.X + 1) + 1
  exact Imp.polyTimeComputable_bits P hdok f pSteps pBits pMem (fun n => C_V * (n + 1) ^ D_V)
    (fun n v hv => by
      have h := bitsOfNat_length_le_of_poly hv
      simpa only [pBits, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one] using h) hspec

/-! ### Canonical Binary & Signed Encodings (`encBinNat`, `encNatList`, `encZ`) -/

/-- Self-delimiting binary encoding of `n : ℕ` (2 bits per binary digit + `false` terminator).
    Equals `PolyRAM.encCell (bitsOfNat n)`! -/
def encBinNat (n : ℕ) : Str := encCell (bitsOfNat n)

lemma encBinNat_length (n : ℕ) : (encBinNat n).length = 2 * (bitsOfNat n).length + 1 :=
  encCell_length (bitsOfNat n)

/-- Decode a prefix `encBinNat n ++ rest`, returning `some (n, rest)`. -/
def decBinNatAux : Str → ℕ → ℕ → Option (ℕ × Str)
  | false :: rest, acc, _ => some (acc, rest)
  | true :: b :: rest, acc, pow =>
      decBinNatAux rest (if b then acc + pow else acc) (2 * pow)
  | _, _, _ => none

def decBinNat (s : Str) : Option (ℕ × Str) := decBinNatAux s 0 1

lemma decBinNatAux_encCell (bs rest : Str) (acc pow : ℕ) :
    decBinNatAux (encCell bs ++ rest) acc pow = some (acc + pow * natOfBits bs, rest) := by
  induction bs generalizing acc pow with
  | nil => simp [encCell, decBinNatAux, natOfBits]
  | cons b bs ih =>
    simp only [encCell, List.cons_append, decBinNatAux, ih, natOfBits]
    cases b <;> simp <;> ring_nf

theorem decBinNat_encBinNat (n : ℕ) (rest : Str) :
    decBinNat (encBinNat n ++ rest) = some (n, rest) := by
  unfold decBinNat encBinNat
  rw [decBinNatAux_encCell, natOfBits_bitsOfNat]
  simp

/-- Self-delimiting binary encoding of a list of natural numbers `xs : List ℕ`. -/
def encNatList (xs : List ℕ) : Str :=
  encBinNat xs.length ++ xs.flatMap encBinNat

def decNatListAux : ℕ → Str → Option (List ℕ × Str)
  | 0, s => some ([], s)
  | n + 1, s =>
      match decBinNat s with
      | none => none
      | some (v, s1) =>
        match decNatListAux n s1 with
        | none => none
        | some (vs, s2) => some (v :: vs, s2)

def decNatList (s : Str) : Option (List ℕ) :=
  match decBinNat s with
  | none => none
  | some (n, s1) =>
    match decNatListAux n s1 with
    | some (vs, []) => some vs
    | _ => none

lemma decNatListAux_encode (xs : List ℕ) (rest : Str) :
    decNatListAux xs.length (xs.flatMap encBinNat ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decNatListAux,
      decBinNat_encBinNat, ih]

theorem decNatList_encNatList (xs : List ℕ) :
    decNatList (encNatList xs) = some xs := by
  unfold decNatList encNatList
  rw [decBinNat_encBinNat]
  dsimp only
  have h := decNatListAux_encode xs []
  simp only [List.append_nil] at h
  rw [h]

/-- Sign-magnitude encoding of `ℤ` into `ℕ`: `z ≥ 0 ↦ 2 * |z|`, `z < 0 ↦ 2 * |z| + 1`. -/
def encZ (z : ℤ) : ℕ :=
  if z < 0 then 2 * z.natAbs + 1 else 2 * z.natAbs

/-- Inverse of `encZ`: odd `2k + 1 ↦ -k`, even `2k ↦ k`. -/
def decZ (n : ℕ) : ℤ :=
  if n % 2 = 1 then -((n / 2 : ℕ) : ℤ) else ((n / 2 : ℕ) : ℤ)

@[simp] theorem decZ_encZ (z : ℤ) : decZ (encZ z) = z := by
  unfold encZ decZ
  split_ifs with h1 h2 h3
  · omega
  · omega
  · omega
  · omega

/-! ### Canonical Serialized Positive-Weight Triangular-Lattice Instance (`RawWeightedTriInstance`) -/

/-- Constructive, serialized positive-integer-weight triangular-lattice Heisenberg instance
    with exact integer decision thresholds `alpha < beta`! -/
structure RawWeightedTriInstance where
  sites : List Point
  weights : List (ℕ × ℕ × ℕ)
  alpha : ℤ
  beta : ℤ
deriving DecidableEq

/-- Flatten `RawWeightedTriInstance` to a `List ℕ` for canonical binary serialization. -/
def rawWeightedTriToNatList (inst : RawWeightedTriInstance) : List ℕ :=
  [inst.sites.length, inst.weights.length, encZ inst.alpha, encZ inst.beta] ++
  (inst.sites.flatMap fun p => [encZ p.1, encZ p.2]) ++
  (inst.weights.flatMap fun e => [e.1, e.2.1, e.2.2])

/-- Canonical binary serialization of `RawWeightedTriInstance`. -/
def encodeWeightedTri (inst : RawWeightedTriInstance) : Str :=
  encNatList (rawWeightedTriToNatList inst)

def parsePairsZ : ℕ → List ℕ → Option (List Point × List ℕ)
  | 0, xs => some ([], xs)
  | n + 1, x :: y :: rest =>
      (parsePairsZ n rest).map fun (ps, tl) => ((decZ x, decZ y) :: ps, tl)
  | _ + 1, _ => none

def parseTriplesN : ℕ → List ℕ → Option (List (ℕ × ℕ × ℕ) × List ℕ)
  | 0, xs => some ([], xs)
  | n + 1, u :: v :: w :: rest =>
      (parseTriplesN n rest).map fun (es, tl) => ((u, v, w) :: es, tl)
  | _ + 1, _ => none

lemma parsePairsZ_encode (ps : List Point) (rest : List ℕ) :
    parsePairsZ ps.length ((ps.flatMap fun p => [encZ p.1, encZ p.2]) ++ rest) = some (ps, rest) := by
  induction ps with
  | nil => rfl
  | cons p tl ih =>
    simp only [List.length_cons, List.flatMap_cons, List.cons_append, List.nil_append,
      parsePairsZ, ih, Option.map_some, decZ_encZ, Prod.mk.eta]

lemma parseTriplesN_encode (es : List (ℕ × ℕ × ℕ)) (rest : List ℕ) :
    parseTriplesN es.length ((es.flatMap fun e => [e.1, e.2.1, e.2.2]) ++ rest) = some (es, rest) := by
  induction es with
  | nil => rfl
  | cons e tl ih =>
    simp only [List.length_cons, List.flatMap_cons, List.cons_append, List.nil_append,
      parseTriplesN, ih, Option.map_some, Prod.mk.eta]

/-- Canonical decoder for `RawWeightedTriInstance`. -/
def decodeWeightedTri (s : Str) : Option RawWeightedTriInstance :=
  match decNatList s with
  | some (nS :: nW :: aZ :: bZ :: rest) =>
    match parsePairsZ nS rest with
    | some (sites, rest2) =>
      match parseTriplesN nW rest2 with
      | some (weights, []) => some ⟨sites, weights, decZ aZ, decZ bZ⟩
      | _ => none
    | none => none
  | _ => none

theorem decode_encodeWeightedTri (inst : RawWeightedTriInstance) :
    decodeWeightedTri (encodeWeightedTri inst) = some inst := by
  unfold decodeWeightedTri encodeWeightedTri rawWeightedTriToNatList
  rw [decNatList_encNatList]
  simp only [List.cons_append, List.nil_append, parsePairsZ_encode]
  have h := parseTriplesN_encode inst.weights []
  simp only [List.append_nil] at h
  rw [h, decZ_encZ, decZ_encZ]

/-- Well-formedness predicate for `RawWeightedTriInstance`. -/
def RawWeightedTriInstance.WellFormed (inst : RawWeightedTriInstance) : Prop :=
  inst.sites.Nodup ∧
  (∀ e ∈ inst.weights, e.1 < inst.sites.length ∧ e.2.1 < inst.sites.length ∧ 0 < e.2.2 ∧
    ∀ (hu : e.1 < inst.sites.length) (hv : e.2.1 < inst.sites.length),
      triAdj (inst.sites[e.1]'hu) (inst.sites[e.2.1]'hv)) ∧
  inst.alpha < inst.beta

/-- Constructive conversion of a well-formed `RawWeightedTriInstance` into a
    `TriangularWeightedHeisenbergInstance` (exact positive integer weights & integer thresholds!). -/
def RawWeightedTriInstance.toInstance (inst : RawWeightedTriInstance) (hwf : inst.WellFormed) :
    TriangularWeightedHeisenbergInstance where
  sites := inst.sites
  nodup := hwf.1
  weights := inst.weights.attach.map fun ⟨e, he⟩ =>
    (⟨e.1, (hwf.2.1 e he).1⟩, ⟨e.2.1, (hwf.2.1 e he).2.1⟩, (e.2.2 : ℚ))
  weights_pos := by
    intro e he
    rcases List.mem_map.mp he with ⟨⟨e0, he0⟩, _, rfl⟩
    dsimp only
    exact_mod_cast (hwf.2.1 e0 he0).2.2.1
  weights_adj := by
    intro e he
    rcases List.mem_map.mp he with ⟨⟨e0, he0⟩, _, rfl⟩
    exact (hwf.2.1 e0 he0).2.2.2 (hwf.2.1 e0 he0).1 (hwf.2.1 e0 he0).2.1
  α := (inst.alpha : ℚ)
  β := (inst.beta : ℚ)
  gap_pos := by exact_mod_cast hwf.2.2

/-! ### Reusable Verified `Imp` Subroutines (`impSeq`, `impFor`, Unary/Binary I/O, `impSqrt`) -/

/-- Sequence a list of `Imp` statements. -/
def impSeq : List Imp → Imp
  | [] => .skip
  | p :: ps => .seq p (impSeq ps)

lemma impSeq_depthOk (ps : List Imp) (h : ∀ p ∈ ps, p.depthOk) : (impSeq ps).depthOk := by
  induction ps with
  | nil => trivial
  | cons p tl ih => exact ⟨h p (List.mem_cons_self ..), ih fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

/-- Counted `for i = 0 .. lim - 1 do body` loop in `Imp`. -/
def impFor (i : Fin 16) (lim : RExpr) (body : Imp) : Imp :=
  .seq (.assign i (.const 0))
    (.whileNz (.lt (.reg i) lim)
      (.seq body (.assign i (.add (.reg i) (.const 1)))))

lemma impFor_depthOk (i : Fin 16) (lim : RExpr) (body : Imp)
    (hlim : lim.depth ≤ 7) (hbody : body.depthOk) : (impFor i lim body).depthOk := by
  simp only [impFor, Imp.depthOk, RExpr.depth]
  refine ⟨by omega, ⟨by omega, hbody, by omega⟩⟩

lemma impFor_execInV {i : Fin 16} {lim : RExpr} {body : Imp} {N K V M : ℕ}
    (inv : ℕ → ImpState → Prop)
    (h1 : 1 ≤ V) (hN : N ≤ V)
    (hstep : ∀ j < N, ∀ st, inv j st →
      st.regs i = j ∧ st.ValBounded V M ∧
      lim.eval st.regs st.mem = N ∧ lim.maxVal st.regs st.mem ≤ V ∧
      ∃ st', body.ExecInV st st' K V M ∧ st'.regs i = j ∧ st'.ValBounded V M ∧
        inv (j + 1) (st'.setReg i (j + 1)))
    (hend : ∀ st, inv N st →
      st.regs i = N ∧ st.ValBounded V M ∧
      lim.eval st.regs st.mem = N ∧ lim.maxVal st.regs st.mem ≤ V)
    {s : ImpState} (hs : s.ValBounded V M) (h0 : inv 0 (s.setReg i 0)) :
    ∃ s', inv N s' ∧
      (impFor i lim body).ExecInV s s' (2 + N * (K + lim.steps + 7) + lim.steps + 3) V M := by
  have hloop : ∀ d st, d ≤ N → inv (N - d) st →
      ∃ s', inv N s' ∧
        (Imp.whileNz (.lt (.reg i) lim) (.seq body (.assign i (.add (.reg i) (.const 1))))).ExecInV
          st s' (d * (K + lim.steps + 7) + lim.steps + 3) V M := by
    intro d
    induction d with
    | zero =>
      intro st _ hinv
      simp only [Nat.sub_zero] at hinv
      obtain ⟨hri, hbd, hlimE, hlimM⟩ := hend st hinv
      refine ⟨st, hinv, (RExpr.lt (.reg i) lim).steps + 1, by simp [RExpr.steps]; omega, ?_⟩
      refine .whileNz_false hbd ?_ (by simp [RExpr.eval, hri, hlimE])
      simp only [RExpr.maxVal, hri, max_le_iff]; exact ⟨⟨hN, hlimM⟩, h1⟩
    | succ d ih =>
      intro st hd hinv
      set j := N - (d + 1)
      have hjN : j < N := by omega
      obtain ⟨hri, hbd, hlimE, hlimM, st', hbody, hri', hbd', hinv'⟩ := hstep j hjN st hinv
      have hj1 : j + 1 = N - d := by omega
      have hinv'' : inv (N - d) (st'.setReg i (j + 1)) := hj1 ▸ hinv'
      obtain ⟨s', hs'inv, htail⟩ := ih (st'.setReg i (j + 1)) (by omega) hinv''
      have hinc : (Imp.assign i (.add (.reg i) (.const 1))).ExecV st' (st'.setReg i (j + 1)) 4 V M := by
        have h := Imp.ExecV.assign (dst := i) (e := .add (.reg i) (.const 1)) hbd' (by
          simp only [RExpr.maxVal, RExpr.eval, hri', max_le_iff]; omega)
        simpa [RExpr.eval, RExpr.steps, hri'] using h
      rcases hbody with ⟨kb, hkb, hxb⟩
      rcases htail with ⟨kt, hkt, hxt⟩
      refine ⟨s', hs'inv, 1 + (RExpr.lt (.reg i) lim).steps + (kb + 4) + kt, ?_, ?_⟩
      · simp only [RExpr.steps] at hkt ⊢
        have : (d + 1) * (K + lim.steps + 7) = d * (K + lim.steps + 7) + (K + lim.steps + 7) := by ring
        omega
      · refine .whileNz_true hbd ?_ (by simp [RExpr.eval, hri, hlimE, hjN]) (.seq hxb hinc) hxt
        simp only [RExpr.maxVal, hri, max_le_iff]; exact ⟨⟨by omega, hlimM⟩, h1⟩
  have hinit : (Imp.assign i (.const 0)).ExecV s (s.setReg i 0) 2 V M := by
    have h := Imp.ExecV.assign (dst := i) (e := .const 0) hs (by simp [RExpr.maxVal])
    simpa [RExpr.eval, RExpr.steps] using h
  obtain ⟨s', hs'inv, hres⟩ := hloop N (s.setReg i 0) le_rfl (by simpa using h0)
  rcases hres with ⟨kr, hkr, hxr⟩
  exact ⟨s', hs'inv, 2 + kr, by omega, .seq hinit hxr⟩

/-- Write `encNat (regs src)` to `out` using scratch register `cnt` (`cnt ≠ src`). -/
def impWriteUnaryNat (src cnt : Fin 16) : Imp :=
  .seq (impFor cnt (.reg src) (.writeOut (.const 1))) (.writeOut (.const 0))

lemma impWriteUnaryNat_depthOk (src cnt : Fin 16) : (impWriteUnaryNat src cnt).depthOk := by
  simp [impWriteUnaryNat, impFor, Imp.depthOk, RExpr.depth]

lemma impWriteUnaryNat_execInV {src cnt : Fin 16} (hne : cnt ≠ src) {s : ImpState} {V M : ℕ}
    (hs : s.ValBounded V M) (h1 : 1 ≤ V) :
    (impWriteUnaryNat src cnt).ExecInV s
      { s.setReg cnt (s.regs src) with out := s.out ++ encNat (s.regs src) }
      (10 * s.regs src + 8) V M := by
  let N := s.regs src
  let inv : ℕ → ImpState → Prop := fun j st =>
    st = { s.setReg cnt j with out := s.out ++ List.replicate j true }
  have hNV : N ≤ V := hs.1 src
  have hfor := impFor_execInV (i := cnt) (lim := .reg src) (body := .writeOut (.const 1))
    (N := N) (K := 2) (V := V) (M := M) inv h1 hNV
    (fun j hj st hst => by
      subst hst
      have hbd : ({ s.setReg cnt j with out := s.out ++ List.replicate j true } : ImpState).ValBounded V M :=
        hs.setReg (by omega)
      have hsrc : (s.setReg cnt j).regs src = N := by simp [ImpState.setReg, Function.update_of_ne hne.symm, N]
      have hw1 : (Imp.writeOut (.const 1)).ExecInV
          { s.setReg cnt j with out := s.out ++ List.replicate j true }
          { s.setReg cnt j with out := s.out ++ List.replicate j true ++ [true] } 2 V M :=
        ⟨2, le_rfl, by simpa [RExpr.eval, RExpr.steps] using
          Imp.ExecV.writeOut (e := .const 1) hbd (by simp [RExpr.maxVal, h1])⟩
      refine ⟨by simp [ImpState.setReg], hbd, by simpa [RExpr.eval] using hsrc,
        by simp [RExpr.maxVal, hsrc, hNV],
        { s.setReg cnt j with out := s.out ++ List.replicate j true ++ [true] }, hw1,
        by simp [ImpState.setReg], hbd, ?_⟩
      simp only [inv, ImpState.setReg, Function.update_idem, List.replicate_succ', List.append_assoc])
    (fun st hst => by
      subst hst
      have hsrc : (s.setReg cnt N).regs src = N := by simp [ImpState.setReg, Function.update_of_ne hne.symm, N]
      exact ⟨by simp [ImpState.setReg], hs.setReg hNV, by simpa [RExpr.eval] using hsrc,
        by simp [RExpr.maxVal, hsrc, hNV]⟩)
    hs (by simp [inv, ImpState.setReg])
  obtain ⟨s1, hs1, hrun1⟩ := hfor
  subst hs1
  have hbd1 : ({ s.setReg cnt N with out := s.out ++ List.replicate N true } : ImpState).ValBounded V M :=
    hs.setReg (hs.1 src)
  have hw0 : (Imp.writeOut (.const 0)).ExecInV
      { s.setReg cnt N with out := s.out ++ List.replicate N true }
      { s.setReg cnt N with out := s.out ++ encNat N } 2 V M := by
    refine ⟨2, le_rfl, ?_⟩
    have h := Imp.ExecV.writeOut (e := .const 0) hbd1 (by simp [RExpr.maxVal])
    simpa [RExpr.eval, RExpr.steps, encNat, List.append_assoc] using h
  exact (hrun1.seq hw0).mono (by simp [RExpr.steps, N]; omega) le_rfl le_rfl

/-- Write `encBinNat (regs src)` to `out`, using scratch register `tmp` (`tmp ≠ src`). -/
def impWriteBinNat (src tmp : Fin 16) : Imp :=
  .seq (.assign tmp (.reg src))
    (.seq (.whileNz (.reg tmp)
      (.seq (.writeOut (.const 1))
        (.seq (.writeOut (.mod (.reg tmp) (.const 2)))
          (.assign tmp (.div (.reg tmp) (.const 2))))))
      (.writeOut (.const 0)))

lemma impWriteBinNat_depthOk (src tmp : Fin 16) : (impWriteBinNat src tmp).depthOk := by
  simp [impWriteBinNat, Imp.depthOk, RExpr.depth]

/-- Prefix of `encCell` without the trailing `false` terminator. -/
def encCellBody : List Bool → Str
  | [] => []
  | b :: bs => true :: b :: encCellBody bs

lemma encCell_eq_body_append (bs : List Bool) : encCell bs = encCellBody bs ++ [false] := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [encCell, encCellBody, ih]

lemma impWriteBinNat_execInV {src tmp : Fin 16} {s : ImpState} {V M : ℕ}
    (hs : s.ValBounded V M) (h2 : 2 ≤ V) :
    (impWriteBinNat src tmp).ExecInV s
      { s.setReg tmp 0 with out := s.out ++ encBinNat (s.regs src) }
      (15 * (bitsOfNat (s.regs src)).length + 8) V M := by
  have hloop : ∀ (n : ℕ) (st : ImpState), st.regs tmp = n → st.ValBounded V M →
      (Imp.whileNz (.reg tmp)
        (.seq (.writeOut (.const 1))
          (.seq (.writeOut (.mod (.reg tmp) (.const 2)))
            (.assign tmp (.div (.reg tmp) (.const 2)))))).ExecInV
        st { st.setReg tmp 0 with out := st.out ++ encCellBody (bitsOfNat n) }
        (15 * (bitsOfNat n).length + 2) V M := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro st hrt hbd
      by_cases hn : n = 0
      · subst hn
        have hst0 : st.setReg tmp 0 = st := by
          cases st; simp only [ImpState.setReg]; congr 1; funext j
          by_cases hj : j = tmp
          · subst hj; simpa using hrt.symm
          · simp [Function.update_of_ne hj]
        refine ⟨2, by simp [bitsOfNat], ?_⟩
        rw [hst0, show bitsOfNat 0 = [] by simp [bitsOfNat], encCellBody, List.append_nil]
        have h := Imp.ExecV.whileNz_false (c := .reg tmp) (b := .seq (.writeOut (.const 1))
          (.seq (.writeOut (.mod (.reg tmp) (.const 2))) (.assign tmp (.div (.reg tmp) (.const 2)))))
          hbd (by simp [RExpr.maxVal, hbd.1 tmp]) (by simp [RExpr.eval, hrt])
        simpa [RExpr.steps] using h
      · have hbits : bitsOfNat n = (decide (n % 2 = 1)) :: bitsOfNat (n / 2) := by
          cases n with
          | zero => exact absurd rfl hn
          | succ m =>
            rw [bitsOfNat.eq_def]
            rcases Nat.mod_two_eq_zero_or_one (m + 1) with hm | hm <;> simp [hm]
        have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
        have h1 : (Imp.writeOut (.const 1)).ExecV st { st with out := st.out ++ [true] } 2 V M := by
          have h := Imp.ExecV.writeOut (e := .const 1) hbd (by simp [RExpr.maxVal]; omega)
          simpa [RExpr.eval, RExpr.steps] using h
        let st1 : ImpState := { st with out := st.out ++ [true] }
        have hbd1 : st1.ValBounded V M := hbd
        have hnV : n ≤ V := hrt ▸ hbd.1 tmp
        have hmod_le : n % 2 ≤ V := le_trans (Nat.le_of_lt (Nat.mod_lt n (by decide))) h2
        have h2e : (Imp.writeOut (.mod (.reg tmp) (.const 2))).ExecV st1
            { st1 with out := st1.out ++ [decide (n % 2 = 1)] } 4 V M := by
          have h := Imp.ExecV.writeOut (e := .mod (.reg tmp) (.const 2)) hbd1 (by
            simp only [RExpr.maxVal, RExpr.eval, st1, hrt, max_le_iff]
            exact ⟨⟨hnV, h2⟩, hmod_le⟩)
          have hdec : decide (n % 2 ≠ 0) = decide (n % 2 = 1) := by
            rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;> simp [hm]
          simpa [RExpr.eval, RExpr.steps, st1, hrt, hdec] using h
        let st2 : ImpState := { st1 with out := st1.out ++ [decide (n % 2 = 1)] }
        have hbd2 : st2.ValBounded V M := hbd
        have hdiv_le : n / 2 ≤ V := le_trans (Nat.div_le_self n 2) hnV
        have h3e : (Imp.assign tmp (.div (.reg tmp) (.const 2))).ExecV st2 (st2.setReg tmp (n / 2)) 4 V M := by
          have h := Imp.ExecV.assign (dst := tmp) (e := .div (.reg tmp) (.const 2)) hbd2 (by
            simp only [RExpr.maxVal, RExpr.eval, st2, st1, hrt, max_le_iff]
            exact ⟨⟨hnV, h2⟩, hdiv_le⟩)
          simpa [RExpr.eval, RExpr.steps, st2, st1, hrt] using h
        have htail := ih (n / 2) hlt (st2.setReg tmp (n / 2)) (by simp [ImpState.setReg]) (hbd2.setReg hdiv_le)
        rcases htail with ⟨kt, hkt, hxt⟩
        have hfin_eq :
            ({ (st2.setReg tmp (n / 2)).setReg tmp 0 with
               out := (st2.setReg tmp (n / 2)).out ++ encCellBody (bitsOfNat (n / 2)) } : ImpState) =
            { st.setReg tmp 0 with out := st.out ++ encCellBody (bitsOfNat n) } := by
          rw [hbits]
          simp [st2, st1, ImpState.setReg, Function.update_idem, encCellBody, List.append_assoc]
        rw [hfin_eq] at hxt
        refine ⟨1 + (RExpr.reg tmp).steps + (2 + (4 + 4)) + kt, ?_, ?_⟩
        · rw [hbits]; simp only [RExpr.steps, List.length_cons]; omega
        · exact .whileNz_true hbd (by simp [RExpr.maxVal, hbd.1 tmp]) (by simp [RExpr.eval, hrt, hn])
            (.seq h1 (.seq h2e h3e)) hxt
  have hinit : (Imp.assign tmp (.reg src)).ExecInV s (s.setReg tmp (s.regs src)) 2 V M :=
    ⟨2, le_rfl, by simpa [RExpr.eval, RExpr.steps] using
      Imp.ExecV.assign (dst := tmp) (e := .reg src) hs (by simp [RExpr.maxVal, hs.1 src])⟩
  have hrun := hloop (s.regs src) (s.setReg tmp (s.regs src)) (by simp [ImpState.setReg]) (hs.setReg (hs.1 src))
  have hmid_eq :
      ({ (s.setReg tmp (s.regs src)).setReg tmp 0 with
         out := (s.setReg tmp (s.regs src)).out ++ encCellBody (bitsOfNat (s.regs src)) } : ImpState) =
      { s.setReg tmp 0 with out := s.out ++ encCellBody (bitsOfNat (s.regs src)) } := by
    simp [ImpState.setReg, Function.update_idem]
  rw [hmid_eq] at hrun
  have hbd1 : ({ s.setReg tmp 0 with out := s.out ++ encCellBody (bitsOfNat (s.regs src)) } : ImpState).ValBounded V M :=
    hs.setReg (Nat.zero_le V)
  have hw0 : (Imp.writeOut (.const 0)).ExecInV
      { s.setReg tmp 0 with out := s.out ++ encCellBody (bitsOfNat (s.regs src)) }
      { s.setReg tmp 0 with out := s.out ++ encBinNat (s.regs src) } 2 V M := by
    refine ⟨2, le_rfl, ?_⟩
    have h := Imp.ExecV.writeOut (e := .const 0) hbd1 (by simp [RExpr.maxVal])
    simpa [RExpr.eval, RExpr.steps, encBinNat, encCell_eq_body_append, List.append_assoc] using h
  exact (hinit.seq (hrun.seq hw0)).mono (by omega) le_rfl le_rfl

/-- Read one `encNat n` prefix from `inp` into `dst` (using `tmp` and `ok`: sets `ok = 0` on EOF). -/
def impReadUnaryNat (dst tmp ok : Fin 16) : Imp :=
  .seq (.assign dst (.const 0))
    (.seq (.readInp tmp)
      (.seq (.whileNz (.eq (.reg tmp) (.const 2))
        (.seq (.assign dst (.add (.reg dst) (.const 1))) (.readInp tmp)))
        (.ifNz (.eq (.reg tmp) (.const 1)) .skip (.assign ok (.const 0)))))

lemma impReadUnaryNat_depthOk (dst tmp ok : Fin 16) : (impReadUnaryNat dst tmp ok).depthOk := by
  simp [impReadUnaryNat, Imp.depthOk, RExpr.depth]

/-- Read one `encBinNat n` prefix from `inp` into `dst` (using distinct `pow, c, b, ok`;
    sets `ok = 0` on malformed input). -/
def impReadBinNat (dst pow c b ok : Fin 16) : Imp :=
  impSeq [
    .assign dst (.const 0),
    .assign pow (.const 1),
    .readInp c,
    .whileNz (.eq (.reg c) (.const 2)) (impSeq [
      .readInp b,
      .ifNz (.eq (.reg b) (.const 2))
        (.assign dst (.add (.reg dst) (.reg pow)))
        (.ifNz (.eq (.reg b) (.const 1)) .skip (.assign ok (.const 0))),
      .assign pow (.mul (.const 2) (.reg pow)),
      .readInp c
    ]),
    .ifNz (.eq (.reg c) (.const 1)) .skip (.assign ok (.const 0))
  ]

lemma impReadBinNat_depthOk (dst pow c b ok : Fin 16) : (impReadBinNat dst pow c b ok).depthOk := by
  simp [impReadBinNat, impSeq, Imp.depthOk, RExpr.depth]

/-- Integer square root `Nat.sqrt (regs xReg)` into `loReg` via binary search on `[0, x + 1]`. -/
def impSqrt (xReg loReg hiReg midReg : Fin 16) : Imp :=
  .seq (.assign loReg (.const 0))
    (.seq (.assign hiReg (.add (.reg xReg) (.const 1)))
      (.whileNz (.lt (.add (.reg loReg) (.const 1)) (.reg hiReg))
        (.seq (.assign midReg (.div (.add (.reg loReg) (.reg hiReg)) (.const 2)))
          (.ifNz (.lt (.reg xReg) (.mul (.reg midReg) (.reg midReg)))
            (.assign hiReg (.reg midReg))
            (.assign loReg (.reg midReg))))))

lemma impSqrt_depthOk (xReg loReg hiReg midReg : Fin 16) :
    (impSqrt xReg loReg hiReg midReg).depthOk := by
  simp [impSqrt, Imp.depthOk, RExpr.depth]

/-- Exact specification of `impSqrt`: computes `Nat.sqrt (s.regs xReg)` into `loReg` in
    `O(log₂(x + 1))` steps, using values `≤ (x + 1)^2 + 1`. -/
lemma impSqrt_execInV {xReg loReg hiReg midReg : Fin 16}
    (hxl : xReg ≠ loReg) (hxh : xReg ≠ hiReg) (hxm : xReg ≠ midReg)
    (hlh : loReg ≠ hiReg) (hlm : loReg ≠ midReg) (hhm : hiReg ≠ midReg)
    {s : ImpState} {V M : ℕ} (hs : s.ValBounded V M)
    (hV : (s.regs xReg + 1) ^ 2 + 2 ≤ V) :
    ∃ hi_fin mid_fin : ℕ, hi_fin ≤ V ∧ mid_fin ≤ V ∧
      (impSqrt xReg loReg hiReg midReg).ExecInV s
        (((s.setReg loReg (Nat.sqrt (s.regs xReg))).setReg hiReg hi_fin).setReg midReg mid_fin)
        (40 * (Nat.log 2 (s.regs xReg + 1) + 2)) V M := by
  set x := s.regs xReg
  have hx1 : x + 1 ≤ V := by nlinarith
  have hloop : ∀ (k : ℕ) (lo hi mid : ℕ),
      lo < hi → hi ≤ x + 1 → lo ^ 2 ≤ x → x < hi ^ 2 → hi - lo ≤ 2 ^ k →
      let st := ((s.setReg loReg lo).setReg hiReg hi).setReg midReg mid
      mid ≤ V →
      ∃ hi' mid' : ℕ, hi' ≤ V ∧ mid' ≤ V ∧
        (Imp.whileNz (.lt (.add (.reg loReg) (.const 1)) (.reg hiReg))
          (.seq (.assign midReg (.div (.add (.reg loReg) (.reg hiReg)) (.const 2)))
            (.ifNz (.lt (.reg xReg) (.mul (.reg midReg) (.reg midReg)))
              (.assign hiReg (.reg midReg))
              (.assign loReg (.reg midReg))))).ExecInV
          st (((s.setReg loReg (Nat.sqrt x)).setReg hiReg hi').setReg midReg mid')
          (40 * k + 10) V M := by
    intro k
    induction k with
    | zero =>
      intro lo hi mid hlt hhi hlo2 hhi2 hdiff st hmidV
      have hhi_eq : hi = lo + 1 := by simp at hdiff; omega
      have hsq : lo = Nat.sqrt x := by
        apply le_antisymm
        · exact Nat.le_sqrt.mpr (by simpa [sq] using hlo2)
        · have h1 : Nat.sqrt x < lo + 1 := by
            rw [Nat.sqrt_lt]; rw [hhi_eq] at hhi2; simpa [sq] using hhi2
          omega
      have hbd : st.ValBounded V M := ((hs.setReg (by omega)).setReg (by omega)).setReg hmidV
      have hreg_lo : st.regs loReg = lo := by simp [st, ImpState.setReg, Function.update_of_ne, hlh, hlm]
      have hreg_hi : st.regs hiReg = hi := by simp [st, ImpState.setReg, Function.update_of_ne, hhm]
      have hfin_eq : st = ((s.setReg loReg (Nat.sqrt x)).setReg hiReg hi).setReg midReg mid := by
        rw [← hsq]
      refine ⟨hi, mid, by omega, hmidV, 6, by omega, ?_⟩
      rw [← hfin_eq]
      have h := Imp.ExecV.whileNz_false (c := .lt (.add (.reg loReg) (.const 1)) (.reg hiReg))
        (b := .seq (.assign midReg (.div (.add (.reg loReg) (.reg hiReg)) (.const 2)))
          (.ifNz (.lt (.reg xReg) (.mul (.reg midReg) (.reg midReg)))
            (.assign hiReg (.reg midReg)) (.assign loReg (.reg midReg))))
        hbd (by simp only [RExpr.maxVal, RExpr.eval, hreg_lo, hreg_hi, max_le_iff]; omega)
        (by simp [RExpr.eval, hreg_lo, hreg_hi, hhi_eq])
      simpa [RExpr.steps] using h
    | succ k ih =>
      intro lo hi mid hlt hhi hlo2 hhi2 hdiff st hmidV
      have hbd : st.ValBounded V M := ((hs.setReg (by omega)).setReg (by omega)).setReg hmidV
      have hreg_x : st.regs xReg = x := by simp [st, ImpState.setReg, Function.update_of_ne, hxl, hxh, hxm, x]
      have hreg_lo : st.regs loReg = lo := by simp [st, ImpState.setReg, Function.update_of_ne, hlh, hlm]
      have hreg_hi : st.regs hiReg = hi := by simp [st, ImpState.setReg, Function.update_of_ne, hhm]
      by_cases hdone : lo + 1 < hi
      · set m := (lo + hi) / 2
        have hlo_m : lo < m := by omega
        have hm_hi : m < hi := by omega
        have hmV : m ≤ V := by omega
        have hlh_sum : lo + hi ≤ V := by nlinarith
        have hstep1 : (Imp.assign midReg (.div (.add (.reg loReg) (.reg hiReg)) (.const 2))).ExecV
            st (st.setReg midReg m) 6 V M := by
          have h := Imp.ExecV.assign (dst := midReg)
            (e := .div (.add (.reg loReg) (.reg hiReg)) (.const 2)) hbd (by
              simp only [RExpr.maxVal, RExpr.eval, hreg_lo, hreg_hi, max_le_iff]; omega)
          simpa [RExpr.eval, RExpr.steps, hreg_lo, hreg_hi, m] using h
        let st1 := st.setReg midReg m
        have hbd1 : st1.ValBounded V M := hbd.setReg hmV
        have hst1_x : st1.regs xReg = x := by simp [st1, ImpState.setReg, Function.update_of_ne hxm, hreg_x]
        have hst1_m : st1.regs midReg = m := by simp [st1, ImpState.setReg]
        have hm2_le : m * m ≤ V := by nlinarith
        have hcond_max : (RExpr.lt (.reg xReg) (.mul (.reg midReg) (.reg midReg))).maxVal st1.regs st1.mem ≤ V := by
          simp only [RExpr.maxVal, RExpr.eval, hst1_x, hst1_m, max_le_iff]; omega
        by_cases hcmp : x < m * m
        · have hstep2 : (Imp.assign hiReg (.reg midReg)).ExecV st1 (st1.setReg hiReg m) 2 V M := by
            have h := Imp.ExecV.assign (dst := hiReg) (e := .reg midReg) hbd1 (by simp [RExpr.maxVal, hst1_m, hmV])
            simpa [RExpr.eval, RExpr.steps, hst1_m] using h
          have hst2_eq : st1.setReg hiReg m = ((s.setReg loReg lo).setReg hiReg m).setReg midReg m := by
            cases s; simp only [st1, st, ImpState.setReg]
            congr 1; funext j
            by_cases hj1 : j = midReg
            · subst hj1; simp [Function.update_of_ne hhm.symm]
            · by_cases hj2 : j = hiReg
              · subst hj2; simp [Function.update_of_ne hj1]
              · simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
          have hdiff' : m - lo ≤ 2 ^ k := by rw [pow_succ'] at hdiff; omega
          obtain ⟨hi', mid', hhi'V, hmid'V, kt, hkt, hxt⟩ :=
            ih lo m m hlo_m (by omega) hlo2 (by simpa [sq] using hcmp) hdiff' hmV
          rw [← hst2_eq] at hxt
          have hif := Imp.ExecV.ifNz_true (e := .assign loReg (.reg midReg)) hbd1 hcond_max
            (by simp [RExpr.eval, hst1_x, hst1_m, hcmp]) hstep2
          refine ⟨hi', mid', hhi'V, hmid'V, 1 + 5 + (6 + (5 + 2 + 1)) + kt, by omega, ?_⟩
          have hfull := Imp.ExecV.whileNz_true (c := .lt (.add (.reg loReg) (.const 1)) (.reg hiReg))
            hbd (by simp only [RExpr.maxVal, RExpr.eval, hreg_lo, hreg_hi, max_le_iff]; omega)
            (by simp [RExpr.eval, hreg_lo, hreg_hi, hdone]) (.seq hstep1 hif) hxt
          simpa [RExpr.steps] using hfull
        · have hstep2 : (Imp.assign loReg (.reg midReg)).ExecV st1 (st1.setReg loReg m) 2 V M := by
            have h := Imp.ExecV.assign (dst := loReg) (e := .reg midReg) hbd1 (by simp [RExpr.maxVal, hst1_m, hmV])
            simpa [RExpr.eval, RExpr.steps, hst1_m] using h
          have hst2_eq : st1.setReg loReg m = ((s.setReg loReg m).setReg hiReg hi).setReg midReg m := by
            cases s; simp only [st1, st, ImpState.setReg]
            congr 1; funext j
            by_cases hj1 : j = midReg
            · subst hj1; simp [Function.update_of_ne hlm.symm]
            · by_cases hj2 : j = hiReg
              · subst hj2; simp [Function.update_of_ne hj1, Function.update_of_ne hlh.symm]
              · by_cases hj3 : j = loReg
                · subst hj3; simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
                · simp [Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_of_ne hj3]
          have hdiff' : hi - m ≤ 2 ^ k := by rw [pow_succ'] at hdiff; omega
          obtain ⟨hi', mid', hhi'V, hmid'V, kt, hkt, hxt⟩ :=
            ih m hi m hm_hi hhi (by rw [sq]; omega) hhi2 hdiff' hmV
          rw [← hst2_eq] at hxt
          have hif := Imp.ExecV.ifNz_false (t := .assign hiReg (.reg midReg)) hbd1 hcond_max
            (by simp [RExpr.eval, hst1_x, hst1_m, hcmp]) hstep2
          refine ⟨hi', mid', hhi'V, hmid'V, 1 + 5 + (6 + (5 + 2 + 1)) + kt, by omega, ?_⟩
          have hfull := Imp.ExecV.whileNz_true (c := .lt (.add (.reg loReg) (.const 1)) (.reg hiReg))
            hbd (by simp only [RExpr.maxVal, RExpr.eval, hreg_lo, hreg_hi, max_le_iff]; omega)
            (by simp [RExpr.eval, hreg_lo, hreg_hi, hdone]) (.seq hstep1 hif) hxt
          simpa [RExpr.steps] using hfull
      · have hhi_eq : hi = lo + 1 := by omega
        have hsq : lo = Nat.sqrt x := by
          apply le_antisymm
          · exact Nat.le_sqrt.mpr (by simpa [sq] using hlo2)
          · have h1 : Nat.sqrt x < lo + 1 := by
              rw [Nat.sqrt_lt]; rw [hhi_eq] at hhi2; simpa [sq] using hhi2
            omega
        have hfin_eq : st = ((s.setReg loReg (Nat.sqrt x)).setReg hiReg hi).setReg midReg mid := by
          rw [← hsq]
        refine ⟨hi, mid, by omega, hmidV, 6, by omega, ?_⟩
        rw [← hfin_eq]
        have h := Imp.ExecV.whileNz_false (c := .lt (.add (.reg loReg) (.const 1)) (.reg hiReg))
          (b := .seq (.assign midReg (.div (.add (.reg loReg) (.reg hiReg)) (.const 2)))
            (.ifNz (.lt (.reg xReg) (.mul (.reg midReg) (.reg midReg)))
              (.assign hiReg (.reg midReg)) (.assign loReg (.reg midReg))))
          hbd (by simp only [RExpr.maxVal, RExpr.eval, hreg_lo, hreg_hi, max_le_iff]; omega)
          (by simp [RExpr.eval, hreg_lo, hreg_hi, hdone])
        simpa [RExpr.steps] using h
  have h1 : (Imp.assign loReg (.const 0)).ExecInV s (s.setReg loReg 0) 2 V M :=
    ⟨2, le_rfl, by simpa [RExpr.eval, RExpr.steps] using
      Imp.ExecV.assign (dst := loReg) (e := .const 0) hs (by simp [RExpr.maxVal])⟩
  have hbd1 : (s.setReg loReg 0).ValBounded V M := hs.setReg (Nat.zero_le V)
  have h2 : (Imp.assign hiReg (.add (.reg xReg) (.const 1))).ExecInV
      (s.setReg loReg 0) ((s.setReg loReg 0).setReg hiReg (x + 1)) 4 V M := by
    have hrx : (s.setReg loReg 0).regs xReg = x := by simp [ImpState.setReg, Function.update_of_ne hxl, x]
    refine ⟨4, le_rfl, ?_⟩
    have h := Imp.ExecV.assign (dst := hiReg) (e := .add (.reg xReg) (.const 1)) hbd1 (by
      simp only [RExpr.maxVal, RExpr.eval, hrx, max_le_iff]; omega)
    simpa [RExpr.eval, RExpr.steps, hrx] using h
  have hst0_eq : ((s.setReg loReg 0).setReg hiReg (x + 1)).setReg midReg (s.regs midReg) =
      (s.setReg loReg 0).setReg hiReg (x + 1) := by
    cases s; simp only [ImpState.setReg]; congr 1; funext j
    by_cases hj : j = midReg
    · subst hj; simp [Function.update_of_ne hhm.symm, Function.update_of_ne hlm.symm]
    · simp [Function.update_of_ne hj]
  have hpow : x + 1 ≤ 2 ^ (Nat.log 2 (x + 1) + 1) :=
    Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) (x + 1))
  obtain ⟨hi', mid', hhi'V, hmid'V, hrun⟩ :=
    hloop (Nat.log 2 (x + 1) + 1) 0 (x + 1) (s.regs midReg) (Nat.succ_pos x) le_rfl (by simp)
      (by nlinarith) (by omega) (hs.1 midReg)
  rw [hst0_eq] at hrun
  exact ⟨hi', mid', hhi'V, hmid'V, (h1.seq (h2.seq hrun)).mono (by omega) le_rfl le_rfl⟩

/-! ### Verified `Imp` Subroutines for Unary/Binary Readers, Nat-List I/O, and Stage Lifting -/

@[simp] lemma memRead_memWrite_self (mem : List ℕ) (i v : ℕ) :
    memRead (memWrite mem i v) i = v := by
  induction i generalizing mem with
  | zero => cases mem <;> simp [memWrite_zero_nil, memWrite_zero_cons, memRead_zero_cons]
  | succ i ih => cases mem <;> simp [memWrite_succ_nil, memWrite_succ_cons, memRead_succ_cons, ih]

lemma memRead_memWrite_ne (mem : List ℕ) {i j : ℕ} (h : j ≠ i) (v : ℕ) :
    memRead (memWrite mem i v) j = memRead mem j := by
  induction i generalizing mem j with
  | zero =>
    cases j with
    | zero => exact absurd rfl h
    | succ j => cases mem <;> simp [memWrite_zero_nil, memWrite_zero_cons, memRead_succ_cons, memRead_nil]
  | succ i ih =>
    cases j with
    | zero => cases mem <;> simp [memWrite_succ_nil, memWrite_succ_cons, memRead_zero_cons, memRead_nil]
    | succ j =>
      have h' : j ≠ i := fun heq => h (congrArg Nat.succ heq)
      cases mem <;> simp [memWrite_succ_nil, memWrite_succ_cons, memRead_succ_cons, memRead_nil, ih _ h']

lemma ImpState.ValBounded.memRead_le {s : ImpState} {V M : ℕ}
    (h : s.ValBounded V M) (i : ℕ) : memRead s.mem i ≤ V := by
  unfold memRead
  rw [List.getD_eq_getElem?_getD]
  cases hget : s.mem[i]? with
  | none => exact Nat.zero_le V
  | some v => exact h.2.2 v (List.mem_of_getElem? hget)

lemma ImpState.ValBounded.setMem {s : ImpState} {i v V M : ℕ}
    (h : s.ValBounded V M) (hi : i < M) (hv : v ≤ V) :
    ({ s with mem := memWrite s.mem i v } : ImpState).ValBounded V M := by
  refine ⟨h.1, ?_, ?_⟩
  · rw [memWrite_length]; exact max_le h.2.1 hi
  · intro w hw
    rcases memWrite_mem_or s.mem i v w hw with hmem | rfl | rfl
    · exact h.2.2 w hmem
    · exact hv
    · exact Nat.zero_le V

lemma Imp.ExecV.readInp_nil {s : ImpState} {dst : Fin 16} {V M : ℕ}
    (hbd : s.ValBounded V M) (hinp : s.inp = []) (h2 : 2 ≤ V) :
    (Imp.readInp dst).ExecV s { s.setReg dst 0 with inp := [] } 1 V M := by
  have h := Imp.ExecV.readInp (dst := dst) hbd h2
  simpa [ImpState.setReg, readInpVal, hinp] using h

lemma Imp.ExecV.readInp_cons {s : ImpState} {dst : Fin 16} {b : Bool} {rest : Str} {V M : ℕ}
    (hbd : s.ValBounded V M) (hinp : s.inp = b :: rest) (h2 : 2 ≤ V) :
    (Imp.readInp dst).ExecV s { s.setReg dst (if b then 2 else 1) with inp := rest } 1 V M := by
  have h := Imp.ExecV.readInp (dst := dst) hbd h2
  cases b <;> simpa [ImpState.setReg, readInpVal, hinp] using h

/-- Convenience lemma for sequencing a list `impSeq`. -/
lemma impSeq_nil_execInV {s : ImpState} {K V M : ℕ} (hs : s.ValBounded V M) (hK : 1 ≤ K) :
    (impSeq []).ExecInV s s K V M :=
  ⟨1, hK, .skip hs⟩

lemma impSeq_cons_execInV {p : Imp} {ps : List Imp} {s s1 s2 : ImpState} {K1 K2 V M : ℕ}
    (h1 : p.ExecInV s s1 K1 V M) (h2 : (impSeq ps).ExecInV s1 s2 K2 V M) :
    (impSeq (p :: ps)).ExecInV s s2 (K1 + K2) V M :=
  h1.seq h2

/-- Specification of `impReadUnaryNat` matching `RawEncoding.parseNat` on ALL inputs! -/
lemma impReadUnaryNat_execInV {dst tmp ok : Fin 16}
    (hdt : dst ≠ tmp) (hdo : dst ≠ ok) (hto : tmp ≠ ok)
    {s : ImpState} {V M : ℕ} (hs : s.ValBounded V M)
    (hV : s.inp.length + 2 ≤ V) :
    match GateCompilers.RawEncoding.parseNat s.inp with
    | some (n, rest) =>
      rest.length + n + 1 = s.inp.length ∧
      (impReadUnaryNat dst tmp ok).ExecInV s
        { (s.setReg dst n).setReg tmp 1 with inp := rest }
        (14 * (n + 1) + 12) V M
    | none =>
      ∃ k ≤ s.inp.length,
        (impReadUnaryNat dst tmp ok).ExecInV s
          { ((s.setReg dst k).setReg tmp 0).setReg ok 0 with inp := [] }
          (14 * (s.inp.length + 1) + 12) V M := by
  have hloop : ∀ (inp : Str) (acc : ℕ) (st : ImpState),
      st.inp = inp → st.regs dst = acc → st.regs tmp = 2 →
      st.ValBounded V M → acc + inp.length + 2 ≤ V →
      match GateCompilers.RawEncoding.parseNat inp with
      | some (n, rest) =>
        rest.length + n + 1 = inp.length ∧
        (Imp.whileNz (.eq (.reg tmp) (.const 2))
          (.seq (.assign dst (.add (.reg dst) (.const 1))) (.readInp tmp))).ExecInV st
          { (st.setReg dst (acc + n + 1)).setReg tmp 1 with inp := rest }
          (14 * (n + 1) + 5) V M
      | none =>
        (Imp.whileNz (.eq (.reg tmp) (.const 2))
          (.seq (.assign dst (.add (.reg dst) (.const 1))) (.readInp tmp))).ExecInV st
          { (st.setReg dst (acc + inp.length + 1)).setReg tmp 0 with inp := [] }
          (14 * (inp.length + 1) + 5) V M := by
    intro inp
    induction inp with
    | nil =>
      intro acc st hinp hdst htmp hbd haccV
      simp only [GateCompilers.RawEncoding.parseNat, List.length_nil, Nat.add_zero]
      have hinc : (Imp.assign dst (.add (.reg dst) (.const 1))).ExecV st (st.setReg dst (acc + 1)) 4 V M := by
        have h := Imp.ExecV.assign (dst := dst) (e := .add (.reg dst) (.const 1)) hbd (by
          simp only [RExpr.maxVal, RExpr.eval, hdst, max_le_iff]; omega)
        simpa [RExpr.eval, RExpr.steps, hdst] using h
      have hbd1 : (st.setReg dst (acc + 1)).ValBounded V M := hbd.setReg (by omega)
      have hrd : (Imp.readInp tmp).ExecV (st.setReg dst (acc + 1))
          { (st.setReg dst (acc + 1)).setReg tmp 0 with inp := [] } 1 V M := by
        simpa [ImpState.setReg, hinp] using Imp.ExecV.readInp_nil (dst := tmp) hbd1 (by simp [ImpState.setReg, hinp]) (by omega)
      have hbd2 : ({ (st.setReg dst (acc + 1)).setReg tmp 0 with inp := [] } : ImpState).ValBounded V M :=
        hbd1.setReg (Nat.zero_le V)
      have hexit : (Imp.whileNz (.eq (.reg tmp) (.const 2))
          (.seq (.assign dst (.add (.reg dst) (.const 1))) (.readInp tmp))).ExecV
          { (st.setReg dst (acc + 1)).setReg tmp 0 with inp := [] }
          { (st.setReg dst (acc + 1)).setReg tmp 0 with inp := [] } 4 V M := by
        have h := Imp.ExecV.whileNz_false (c := .eq (.reg tmp) (.const 2))
          (b := .seq (.assign dst (.add (.reg dst) (.const 1))) (.readInp tmp))
          hbd2 (by simp only [RExpr.maxVal, ImpState.setReg, Function.update_self, max_le_iff]; omega)
          (by simp [RExpr.eval, ImpState.setReg])
        simpa [RExpr.steps] using h
      refine ⟨1 + 3 + (4 + 1) + 4, by omega, ?_⟩
      have h := Imp.ExecV.whileNz_true (c := .eq (.reg tmp) (.const 2)) hbd
        (by simp only [RExpr.maxVal, htmp, max_le_iff]; omega)
        (by simp [RExpr.eval, htmp]) (.seq hinc hrd) hexit
      simpa [RExpr.steps] using h
    | cons b tl ih =>
      intro acc st hinp hdst htmp hbd haccV
      have hinc : (Imp.assign dst (.add (.reg dst) (.const 1))).ExecV st (st.setReg dst (acc + 1)) 4 V M := by
        have h := Imp.ExecV.assign (dst := dst) (e := .add (.reg dst) (.const 1)) hbd (by
          simp only [RExpr.maxVal, RExpr.eval, hdst, max_le_iff]; omega)
        simpa [RExpr.eval, RExpr.steps, hdst] using h
      have hbd1 : (st.setReg dst (acc + 1)).ValBounded V M := hbd.setReg (by omega)
      cases b with
      | false =>
        dsimp only [GateCompilers.RawEncoding.parseNat]
        simp only [List.length_cons] at haccV ⊢
        refine ⟨by simp, ?_⟩
        have hrd : (Imp.readInp tmp).ExecV (st.setReg dst (acc + 1))
            { (st.setReg dst (acc + 1)).setReg tmp 1 with inp := tl } 1 V M := by
          simpa [ImpState.setReg, hinp] using
            Imp.ExecV.readInp_cons (dst := tmp) (b := false) (rest := tl) hbd1
              (by simp [ImpState.setReg, hinp]) (by omega)
        have hbd2 : ({ (st.setReg dst (acc + 1)).setReg tmp 1 with inp := tl } : ImpState).ValBounded V M :=
          hbd1.setReg (by omega)
        have hexit : (Imp.whileNz (.eq (.reg tmp) (.const 2))
            (.seq (.assign dst (.add (.reg dst) (.const 1))) (.readInp tmp))).ExecV
            { (st.setReg dst (acc + 1)).setReg tmp 1 with inp := tl }
            { (st.setReg dst (acc + 1)).setReg tmp 1 with inp := tl } 4 V M := by
          have h := Imp.ExecV.whileNz_false (c := .eq (.reg tmp) (.const 2))
            (b := .seq (.assign dst (.add (.reg dst) (.const 1))) (.readInp tmp))
            hbd2 (by simp only [RExpr.maxVal, ImpState.setReg, Function.update_self, max_le_iff]; omega)
            (by simp [RExpr.eval, ImpState.setReg])
          simpa [RExpr.steps] using h
        refine ⟨1 + 3 + (4 + 1) + 4, by omega, ?_⟩
        have h := Imp.ExecV.whileNz_true (c := .eq (.reg tmp) (.const 2)) hbd
          (by simp only [RExpr.maxVal, htmp, max_le_iff]; omega)
          (by simp [RExpr.eval, htmp]) (.seq hinc hrd) hexit
        simpa [RExpr.steps, Nat.add_zero] using h
      | true =>
        have hrd : (Imp.readInp tmp).ExecV (st.setReg dst (acc + 1))
            { (st.setReg dst (acc + 1)).setReg tmp 2 with inp := tl } 1 V M := by
          simpa [ImpState.setReg, hinp] using
            Imp.ExecV.readInp_cons (dst := tmp) (b := true) (rest := tl) hbd1
              (by simp [ImpState.setReg, hinp]) (by omega)
        let st2 : ImpState := { (st.setReg dst (acc + 1)).setReg tmp 2 with inp := tl }
        have hbd2 : st2.ValBounded V M := hbd1.setReg (by omega)
        have hst2_dst : st2.regs dst = acc + 1 := by simp [st2, ImpState.setReg, Function.update_of_ne hdt]
        have hrec := ih (acc + 1) st2 rfl hst2_dst (by simp [st2, ImpState.setReg]) hbd2 (by simp at haccV; omega)
        have hst2_set : ∀ v t (inp' : Str),
            ({ (st2.setReg dst v).setReg tmp t with inp := inp' } : ImpState) =
            { (st.setReg dst v).setReg tmp t with inp := inp' } := by
          intro v t inp'
          cases st; simp only [st2, ImpState.setReg]; congr 1; funext j
          by_cases hj1 : j = tmp
          · subst hj1; simp
          · by_cases hj2 : j = dst
            · subst hj2; simp [Function.update_of_ne hj1]
            · simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
        simp only [GateCompilers.RawEncoding.parseNat, List.length_cons]
        cases hpt : GateCompilers.RawEncoding.parseNat tl with
        | none =>
          rw [hpt] at hrec
          rcases hrec with ⟨kt, hkt, hxt⟩
          rw [hst2_set] at hxt
          refine ⟨1 + 3 + (4 + 1) + kt, by omega, ?_⟩
          have h := Imp.ExecV.whileNz_true (c := .eq (.reg tmp) (.const 2)) hbd
            (by simp only [RExpr.maxVal, htmp, max_le_iff]; omega)
            (by simp [RExpr.eval, htmp]) (.seq hinc hrd) hxt
          simpa [RExpr.steps, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
        | some p =>
          rcases p with ⟨n, rest⟩
          rw [hpt] at hrec
          simp only [Option.map_some, List.length_cons]
          rcases hrec with ⟨hlen, kt, hkt, hxt⟩
          rw [hst2_set] at hxt
          refine ⟨by omega, _, ?_, Imp.ExecV.whileNz_true (c := .eq (.reg tmp) (.const 2)) hbd
            (by simp only [RExpr.maxVal, htmp, max_le_iff]; omega)
            (by simp [RExpr.eval, htmp]) (.seq hinc hrd) (by
              have hadd : acc + 1 + n + 1 = acc + (n + 1) + 1 := by omega
              simpa [hadd] using hxt)⟩
          simp only [RExpr.steps]; omega
  -- Initial assign dst := 0, readInp tmp
  have h0 : (Imp.assign dst (.const 0)).ExecInV s (s.setReg dst 0) 2 V M := by
    refine ⟨2, le_rfl, ?_⟩
    simpa [RExpr.eval, RExpr.steps] using
      Imp.ExecV.assign (dst := dst) (e := .const 0) hs (by simp [RExpr.maxVal])
  have hbd0 : (s.setReg dst 0).ValBounded V M := hs.setReg (Nat.zero_le V)
  cases hinp : s.inp with
  | nil =>
    simp only [GateCompilers.RawEncoding.parseNat, List.length_nil]
    refine ⟨0, le_rfl, ?_⟩
    have hrd : (Imp.readInp tmp).ExecInV (s.setReg dst 0)
        { (s.setReg dst 0).setReg tmp 0 with inp := [] } 1 V M := by
      refine ⟨1, le_rfl, ?_⟩
      simpa [ImpState.setReg, hinp] using
        Imp.ExecV.readInp_nil (dst := tmp) hbd0 (by simp [ImpState.setReg, hinp]) (by omega)
    let st1 : ImpState := { (s.setReg dst 0).setReg tmp 0 with inp := [] }
    have hbd1 : st1.ValBounded V M := hbd0.setReg (Nat.zero_le V)
    have hw : (Imp.whileNz (.eq (.reg tmp) (.const 2))
        (.seq (.assign dst (.add (.reg dst) (.const 1))) (.readInp tmp))).ExecInV st1 st1 4 V M := by
      refine ⟨4, le_rfl, ?_⟩
      simpa [RExpr.steps] using
        Imp.ExecV.whileNz_false (c := .eq (.reg tmp) (.const 2))
          (b := .seq (.assign dst (.add (.reg dst) (.const 1))) (.readInp tmp))
          hbd1 (by simp only [RExpr.maxVal, st1, ImpState.setReg, Function.update_self, max_le_iff]; omega)
          (by simp [RExpr.eval, st1, ImpState.setReg])
    have hif : (Imp.ifNz (.eq (.reg tmp) (.const 1)) .skip (.assign ok (.const 0))).ExecInV
        st1 (st1.setReg ok 0) 6 V M := by
      refine ⟨3 + 2 + 1, le_rfl, ?_⟩
      have ha : (Imp.assign ok (.const 0)).ExecV st1 (st1.setReg ok 0) 2 V M := by
        simpa [RExpr.eval, RExpr.steps] using Imp.ExecV.assign (dst := ok) (e := .const 0) hbd1 (by simp [RExpr.maxVal])
      have h := Imp.ExecV.ifNz_false (c := .eq (.reg tmp) (.const 1)) (t := .skip) hbd1
        (by simp only [RExpr.maxVal, st1, ImpState.setReg, Function.update_self, max_le_iff]; omega)
        (by simp [RExpr.eval, st1, ImpState.setReg]) ha
      simpa [RExpr.steps] using h
    exact (h0.seq (hrd.seq (hw.seq hif))).mono (by omega) le_rfl le_rfl
  | cons b tl =>
    have hV' : tl.length + 3 ≤ V := by rw [hinp] at hV; simp only [List.length_cons] at hV; omega
    cases b with
    | false =>
      simp only [GateCompilers.RawEncoding.parseNat, List.length_cons]
      refine ⟨by simp [hinp], ?_⟩
      have hrd : (Imp.readInp tmp).ExecInV (s.setReg dst 0)
          { (s.setReg dst 0).setReg tmp 1 with inp := tl } 1 V M := by
        refine ⟨1, le_rfl, ?_⟩
        simpa [ImpState.setReg, hinp] using
          Imp.ExecV.readInp_cons (dst := tmp) (b := false) (rest := tl) hbd0
            (by simp [ImpState.setReg, hinp]) (by omega)
      let st1 : ImpState := { (s.setReg dst 0).setReg tmp 1 with inp := tl }
      have hbd1 : st1.ValBounded V M := hbd0.setReg (by omega)
      have hw : (Imp.whileNz (.eq (.reg tmp) (.const 2))
          (.seq (.assign dst (.add (.reg dst) (.const 1))) (.readInp tmp))).ExecInV st1 st1 4 V M := by
        refine ⟨4, le_rfl, ?_⟩
        simpa [RExpr.steps] using
          Imp.ExecV.whileNz_false (c := .eq (.reg tmp) (.const 2))
            (b := .seq (.assign dst (.add (.reg dst) (.const 1))) (.readInp tmp))
            hbd1 (by simp only [RExpr.maxVal, st1, ImpState.setReg, Function.update_self, max_le_iff]; omega)
            (by simp [RExpr.eval, st1, ImpState.setReg])
      have hif : (Imp.ifNz (.eq (.reg tmp) (.const 1)) .skip (.assign ok (.const 0))).ExecInV st1 st1 5 V M := by
        refine ⟨3 + 1 + 1, le_rfl, ?_⟩
        simpa [RExpr.steps] using
          Imp.ExecV.ifNz_true (c := .eq (.reg tmp) (.const 1)) (e := .assign ok (.const 0)) hbd1
            (by simp only [RExpr.maxVal, st1, ImpState.setReg, Function.update_self, max_le_iff]; omega)
            (by simp [RExpr.eval, st1, ImpState.setReg]) (.skip hbd1)
      exact (h0.seq (hrd.seq (hw.seq hif))).mono (by omega) le_rfl le_rfl
    | true =>
      have hrd : (Imp.readInp tmp).ExecInV (s.setReg dst 0)
          { (s.setReg dst 0).setReg tmp 2 with inp := tl } 1 V M := by
        refine ⟨1, le_rfl, ?_⟩
        simpa [ImpState.setReg, hinp] using
          Imp.ExecV.readInp_cons (dst := tmp) (b := true) (rest := tl) hbd0
            (by simp [ImpState.setReg, hinp]) (by omega)
      let st1 : ImpState := { (s.setReg dst 0).setReg tmp 2 with inp := tl }
      have hbd1 : st1.ValBounded V M := hbd0.setReg (by omega)
      have hst1_dst : st1.regs dst = 0 := by simp [st1, ImpState.setReg, Function.update_of_ne hdt]
      have hrec := hloop tl 0 st1 rfl hst1_dst (by simp [st1, ImpState.setReg]) hbd1 (by rw [hinp] at hV; simp at hV; omega)
      have hst1_set : ∀ v t (inp' : Str),
          ({ (st1.setReg dst v).setReg tmp t with inp := inp' } : ImpState) =
          { (s.setReg dst v).setReg tmp t with inp := inp' } := by
        intro v t inp'
        cases s; simp only [st1, ImpState.setReg]; congr 1; funext j
        by_cases hj1 : j = tmp
        · subst hj1; simp
        · by_cases hj2 : j = dst
          · subst hj2; simp [Function.update_of_ne hj1]
          · simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
      simp only [GateCompilers.RawEncoding.parseNat, List.length_cons]
      cases hpt : GateCompilers.RawEncoding.parseNat tl with
      | none =>
        rw [hpt] at hrec
        rw [hst1_set] at hrec
        let st2 : ImpState := { (s.setReg dst (0 + tl.length + 1)).setReg tmp 0 with inp := [] }
        have hbd2 : st2.ValBounded V M := (hs.setReg (by rw [hinp] at hV; simp at hV; omega)).setReg (Nat.zero_le V)
        have hif : (Imp.ifNz (.eq (.reg tmp) (.const 1)) .skip (.assign ok (.const 0))).ExecInV
            st2 (st2.setReg ok 0) 6 V M := by
          refine ⟨3 + 2 + 1, le_rfl, ?_⟩
          have ha : (Imp.assign ok (.const 0)).ExecV st2 (st2.setReg ok 0) 2 V M := by
            simpa [RExpr.eval, RExpr.steps] using Imp.ExecV.assign (dst := ok) (e := .const 0) hbd2 (by simp [RExpr.maxVal])
          have h := Imp.ExecV.ifNz_false (c := .eq (.reg tmp) (.const 1)) (t := .skip) hbd2
            (by simp only [RExpr.maxVal, st2, ImpState.setReg, Function.update_self, max_le_iff]; omega)
            (by simp [RExpr.eval, st2, ImpState.setReg]) ha
          simpa [RExpr.steps] using h
        refine ⟨tl.length + 1, by simp [hinp], ?_⟩
        have hres := (h0.seq (hrd.seq (hrec.seq hif))).mono (k2 := 14 * (tl.length + 1 + 1) + 12)
          (by omega) le_rfl le_rfl
        simpa only [st2, ImpState.setReg, Nat.zero_add, impReadUnaryNat] using hres
      | some p =>
        rcases p with ⟨n, rest⟩
        rw [hpt] at hrec
        simp only [Option.map_some]
        rcases hrec with ⟨hlen, hrun⟩
        rw [hst1_set] at hrun
        simp only [Nat.zero_add] at hrun
        let st2 : ImpState := { (s.setReg dst (n + 1)).setReg tmp 1 with inp := rest }
        have hbd2 : st2.ValBounded V M := (hs.setReg (by rw [hinp] at hV; simp at hV; omega)).setReg (by omega)
        have hif : (Imp.ifNz (.eq (.reg tmp) (.const 1)) .skip (.assign ok (.const 0))).ExecInV st2 st2 5 V M := by
          refine ⟨3 + 1 + 1, le_rfl, ?_⟩
          simpa [RExpr.steps] using
            Imp.ExecV.ifNz_true (c := .eq (.reg tmp) (.const 1)) (e := .assign ok (.const 0)) hbd2
              (by simp only [RExpr.maxVal, st2, ImpState.setReg, Function.update_self, max_le_iff]; omega)
              (by simp [RExpr.eval, st2, ImpState.setReg]) (.skip hbd2)
        refine ⟨by omega, ?_⟩
        have hres := (h0.seq (hrd.seq (hrun.seq hif))).mono (k2 := 14 * (n + 1 + 1) + 12) (by omega) le_rfl le_rfl
        simpa only [st2, Nat.zero_add, impReadUnaryNat] using hres

/-- Exact specification of `impReadBinNat` matching `decBinNat` on ALL inputs! -/
lemma impReadBinNat_execInV {dst pow c b ok : Fin 16}
    (hdp : dst ≠ pow) (hdc : dst ≠ c) (hdb : dst ≠ b) (hdo : dst ≠ ok)
    (hpc : pow ≠ c) (hpb : pow ≠ b) (hpo : pow ≠ ok)
    (hcb : c ≠ b) (hco : c ≠ ok) (hbo : b ≠ ok)
    {s : ImpState} {V M : ℕ} (hs : s.ValBounded V M)
    (hV : 2 ^ (s.inp.length + 1) + 2 ≤ V) :
    match decBinNat s.inp with
    | some (n, rest) =>
      n < 2 ^ s.inp.length ∧ rest.length < s.inp.length ∧
      ∃ pow' b' : ℕ, pow' ≤ 2 ^ (s.inp.length + 1) ∧ b' ≤ V ∧
        (impReadBinNat dst pow c b ok).ExecInV s
          { ((((s.setReg dst n).setReg pow pow').setReg c 1).setReg b b') with inp := rest }
          (30 * (s.inp.length + 1)) V M
    | none =>
      ∃ dst' pow' b' : ℕ, dst' ≤ V ∧ pow' ≤ V ∧ b' ≤ V ∧
        (impReadBinNat dst pow c b ok).ExecInV s
          { (((((s.setReg dst dst').setReg pow pow').setReg c 0).setReg b b').setReg ok 0) with inp := [] }
          (30 * (s.inp.length + 1)) V M := by
  -- Helper: set registers `(dst, pow, c, b)` canonically on `s`
  have h2V : 2 ≤ V := by
    have := Nat.one_le_pow (s.inp.length + 1) 2 (by decide)
    omega
  let mkSt (d p cv bv okv : ℕ) (inp' : Str) : ImpState :=
    { (((((s.setReg dst d).setReg pow p).setReg c cv).setReg b bv).setReg ok okv) with inp := inp' }
  have hmk_same (d p cv bv : ℕ) (inp' : Str) :
      mkSt d p cv bv (s.regs ok) inp' =
      { ((((s.setReg dst d).setReg pow p).setReg c cv).setReg b bv) with inp := inp' } := by
    cases s; simp only [mkSt, ImpState.setReg]; congr 1; funext j
    by_cases hj : j = ok
    · subst hj; simp [Function.update_of_ne, hbo.symm, hco.symm, hpo.symm, hdo.symm]
    · simp [Function.update_of_ne hj]
  have hmk_set_dst (d p cv bv okv d' : ℕ) (inp' : Str) :
      (mkSt d p cv bv okv inp').setReg dst d' = mkSt d' p cv bv okv inp' := by
    cases s; simp only [mkSt, ImpState.setReg]; congr 1; funext j
    by_cases h1 : j = ok
    · subst h1; simp [Function.update_of_ne hdo.symm]
    · by_cases h2 : j = b
      · subst h2; simp [Function.update_of_ne h1, Function.update_of_ne hdb.symm]
      · by_cases h3 : j = c
        · subst h3; simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne hdc.symm]
        · by_cases h4 : j = pow
          · subst h4; simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne hdp.symm]
          · by_cases h5 : j = dst
            · subst h5; simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h4]
            · simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h4, Function.update_of_ne h5]
  have hmk_set_pow (d p cv bv okv p' : ℕ) (inp' : Str) :
      (mkSt d p cv bv okv inp').setReg pow p' = mkSt d p' cv bv okv inp' := by
    cases s; simp only [mkSt, ImpState.setReg]; congr 1; funext j
    by_cases h1 : j = ok
    · subst h1; simp [Function.update_of_ne hpo.symm]
    · by_cases h2 : j = b
      · subst h2; simp [Function.update_of_ne h1, Function.update_of_ne hpb.symm]
      · by_cases h3 : j = c
        · subst h3; simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne hpc.symm]
        · by_cases h4 : j = pow
          · subst h4; simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
          · simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h4]
  have hmk_set_c (d p cv bv okv c' : ℕ) (inp' : Str) :
      (mkSt d p cv bv okv inp').setReg c c' = mkSt d p c' bv okv inp' := by
    cases s; simp only [mkSt, ImpState.setReg]; congr 1; funext j
    by_cases h1 : j = ok
    · subst h1; simp [Function.update_of_ne hco.symm]
    · by_cases h2 : j = b
      · subst h2; simp [Function.update_of_ne h1, Function.update_of_ne hcb.symm]
      · by_cases h3 : j = c
        · subst h3; simp [Function.update_of_ne h1, Function.update_of_ne h2]
        · simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
  have hmk_set_b (d p cv bv okv b' : ℕ) (inp' : Str) :
      (mkSt d p cv bv okv inp').setReg b b' = mkSt d p cv b' okv inp' := by
    cases s; simp only [mkSt, ImpState.setReg]; congr 1; funext j
    by_cases h1 : j = ok
    · subst h1; simp [Function.update_of_ne hbo.symm]
    · by_cases h2 : j = b
      · subst h2; simp [Function.update_of_ne h1]
      · simp [Function.update_of_ne h1, Function.update_of_ne h2]
  have hmk_set_ok (d p cv bv okv ok' : ℕ) (inp' : Str) :
      (mkSt d p cv bv okv inp').setReg ok ok' = mkSt d p cv bv ok' inp' := by
    cases s; simp only [mkSt, ImpState.setReg, Function.update_idem]
  have hmk_bd (d p cv bv okv : ℕ) (inp' : Str) (hd : d ≤ V) (hp : p ≤ V) (hc : cv ≤ V)
      (hb : bv ≤ V) (hok : okv ≤ V) : (mkSt d p cv bv okv inp').ValBounded V M :=
    ((((hs.setReg hd).setReg hp).setReg hc).setReg hb).setReg hok
  have hmk_rdst (d p cv bv okv : ℕ) (inp' : Str) : (mkSt d p cv bv okv inp').regs dst = d := by
    simp [mkSt, ImpState.setReg, Function.update_of_ne, hdo, hdb, hdc, hdp]
  have hmk_rpow (d p cv bv okv : ℕ) (inp' : Str) : (mkSt d p cv bv okv inp').regs pow = p := by
    simp [mkSt, ImpState.setReg, Function.update_of_ne, hpo, hpb, hpc]
  have hmk_rc (d p cv bv okv : ℕ) (inp' : Str) : (mkSt d p cv bv okv inp').regs c = cv := by
    simp [mkSt, ImpState.setReg, Function.update_of_ne, hco, hcb]
  have hmk_rb (d p cv bv okv : ℕ) (inp' : Str) : (mkSt d p cv bv okv inp').regs b = bv := by
    simp [mkSt, ImpState.setReg, Function.update_of_ne, hbo]
  -- Loop body and loop statement
  let body := impSeq [
    .readInp b,
    .ifNz (.eq (.reg b) (.const 2))
      (.assign dst (.add (.reg dst) (.reg pow)))
      (.ifNz (.eq (.reg b) (.const 1)) .skip (.assign ok (.const 0))),
    .assign pow (.mul (.const 2) (.reg pow)),
    .readInp c
  ]
  let loop := Imp.whileNz (.eq (.reg c) (.const 2)) body
  have hloop : ∀ (nLen : ℕ) (inp : Str) (d p bv okv : ℕ),
      inp.length ≤ nLen → d < p → 2 * p * 2 ^ inp.length ≤ 2 ^ (s.inp.length + 1) →
      bv ≤ V → okv ≤ V →
      match decBinNatAux (true :: inp) d p with
      | some (res, rest) =>
        res < p * 2 ^ inp.length ∧ rest.length < inp.length ∧
        ∃ p' b' : ℕ, p' ≤ 2 * p * 2 ^ inp.length ∧ b' ≤ V ∧
          loop.ExecInV (mkSt d p 2 bv okv inp) (mkSt res p' 1 b' okv rest) (28 * (inp.length + 1) + 5) V M
      | none =>
        ∃ d' p' b' ok' : ℕ, d' ≤ V ∧ p' ≤ V ∧ b' ≤ V ∧ ok' ≤ V ∧
          loop.ExecInV (mkSt d p 2 bv okv inp) (mkSt d' p' 0 b' ok' []) (28 * (inp.length + 1) + 5) V M := by
    intro nLen
    induction nLen with
    | zero =>
      intro inp d p bv okv hlen hdp_lt hp_le hbv hokv
      have hinp : inp = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hinp
      simp only [decBinNatAux, List.length_nil, pow_zero, mul_one] at hp_le ⊢
      have hdV : d ≤ V := by omega
      have hpV : p ≤ V := by omega
      have h2pV : 2 * p ≤ V := by omega
      have hbd0 := hmk_bd d p 2 bv okv [] hdV hpV (by omega) (by omega) hokv
      have h1 : (Imp.readInp b).ExecInV (mkSt d p 2 bv okv []) (mkSt d p 2 0 okv []) 1 V M := by
        refine ⟨1, le_rfl, ?_⟩
        simpa [hmk_set_b] using Imp.ExecV.readInp_nil (dst := b) hbd0 rfl (by omega)
      have hbd1 := hmk_bd d p 2 0 okv [] hdV hpV (by omega) (by omega) hokv
      have h2 : (Imp.ifNz (.eq (.reg b) (.const 2))
          (.assign dst (.add (.reg dst) (.reg pow)))
          (.ifNz (.eq (.reg b) (.const 1)) .skip (.assign ok (.const 0)))).ExecInV
          (mkSt d p 2 0 okv []) (mkSt d p 2 0 0 []) 10 V M := by
        have ha : (Imp.assign ok (.const 0)).ExecV (mkSt d p 2 0 okv []) (mkSt d p 2 0 0 []) 2 V M := by
          simpa [RExpr.eval, RExpr.steps, hmk_set_ok] using
            Imp.ExecV.assign (dst := ok) (e := .const 0) hbd1 (by simp [RExpr.maxVal])
        have hinner := Imp.ExecV.ifNz_false (c := .eq (.reg b) (.const 1)) (t := .skip) hbd1
          (by simp only [RExpr.maxVal, hmk_rb, max_le_iff]; omega) (by simp [RExpr.eval, hmk_rb]) ha
        have houter := Imp.ExecV.ifNz_false (c := .eq (.reg b) (.const 2))
          (t := .assign dst (.add (.reg dst) (.reg pow))) hbd1
          (by simp only [RExpr.maxVal, hmk_rb, max_le_iff]; omega) (by simp [RExpr.eval, hmk_rb]) hinner
        exact ⟨_, by simp [RExpr.steps], houter⟩
      have hbd2 := hmk_bd d p 2 0 0 [] hdV hpV (by omega) (by omega) (Nat.zero_le V)
      have h3 : (Imp.assign pow (.mul (.const 2) (.reg pow))).ExecInV
          (mkSt d p 2 0 0 []) (mkSt d (2 * p) 2 0 0 []) 4 V M := by
        refine ⟨4, le_rfl, ?_⟩
        simpa [RExpr.eval, RExpr.steps, hmk_rpow, hmk_set_pow] using
          Imp.ExecV.assign (dst := pow) (e := .mul (.const 2) (.reg pow)) hbd2
            (by simp only [RExpr.maxVal, RExpr.eval, hmk_rpow, max_le_iff]; omega)
      have hbd3 := hmk_bd d (2 * p) 2 0 0 [] hdV h2pV (by omega) (by omega) (Nat.zero_le V)
      have h4 : (Imp.readInp c).ExecInV (mkSt d (2 * p) 2 0 0 []) (mkSt d (2 * p) 0 0 0 []) 1 V M := by
        refine ⟨1, le_rfl, ?_⟩
        simpa [hmk_set_c] using Imp.ExecV.readInp_nil (dst := c) hbd3 rfl (by omega)
      have hbd4 := hmk_bd d (2 * p) 0 0 0 [] hdV h2pV (Nat.zero_le V) (by omega) (Nat.zero_le V)
      rcases h1.seq (h2.seq (h3.seq (h4.seq (impSeq_nil_execInV hbd4 le_rfl)))) with ⟨kb, hkb, hxb⟩
      have hexit : loop.ExecV (mkSt d (2 * p) 0 0 0 []) (mkSt d (2 * p) 0 0 0 []) 4 V M := by
        simpa [RExpr.steps] using Imp.ExecV.whileNz_false (c := .eq (.reg c) (.const 2)) (b := body) hbd4
          (by simp only [RExpr.maxVal, hmk_rc, max_le_iff]; omega) (by simp [RExpr.eval, hmk_rc])
      refine ⟨d, 2 * p, 0, 0, hdV, h2pV, by omega, Nat.zero_le V, _, ?_,
        Imp.ExecV.whileNz_true (c := .eq (.reg c) (.const 2)) hbd0
          (by simp only [RExpr.maxVal, hmk_rc, max_le_iff]; omega) (by simp [RExpr.eval, hmk_rc]) hxb hexit⟩
      simp only [RExpr.steps]; omega
    | succ nLen ih =>
      intro inp d p bv okv hlen hdp_lt hp_le hbv hokv
      cases inp with
      | nil =>
        simp only [decBinNatAux, List.length_nil, pow_zero, mul_one] at hp_le ⊢
        have hdV : d ≤ V := by omega
        have hpV : p ≤ V := by omega
        have h2pV : 2 * p ≤ V := by omega
        have hbd0 := hmk_bd d p 2 bv okv [] hdV hpV (by omega) (by omega) hokv
        have h1 : (Imp.readInp b).ExecInV (mkSt d p 2 bv okv []) (mkSt d p 2 0 okv []) 1 V M := by
          refine ⟨1, le_rfl, ?_⟩; simpa [hmk_set_b] using Imp.ExecV.readInp_nil (dst := b) hbd0 rfl (by omega)
        have hbd1 := hmk_bd d p 2 0 okv [] hdV hpV (by omega) (by omega) hokv
        have h2 : (Imp.ifNz (.eq (.reg b) (.const 2))
            (.assign dst (.add (.reg dst) (.reg pow)))
            (.ifNz (.eq (.reg b) (.const 1)) .skip (.assign ok (.const 0)))).ExecInV
            (mkSt d p 2 0 okv []) (mkSt d p 2 0 0 []) 10 V M := by
          have ha : (Imp.assign ok (.const 0)).ExecV (mkSt d p 2 0 okv []) (mkSt d p 2 0 0 []) 2 V M := by
            simpa [RExpr.eval, RExpr.steps, hmk_set_ok] using
              Imp.ExecV.assign (dst := ok) (e := .const 0) hbd1 (by simp [RExpr.maxVal])
          have hinner := Imp.ExecV.ifNz_false (c := .eq (.reg b) (.const 1)) (t := .skip) hbd1
            (by simp only [RExpr.maxVal, hmk_rb, max_le_iff]; omega) (by simp [RExpr.eval, hmk_rb]) ha
          have houter := Imp.ExecV.ifNz_false (c := .eq (.reg b) (.const 2))
            (t := .assign dst (.add (.reg dst) (.reg pow))) hbd1
            (by simp only [RExpr.maxVal, hmk_rb, max_le_iff]; omega) (by simp [RExpr.eval, hmk_rb]) hinner
          exact ⟨_, by simp [RExpr.steps], houter⟩
        have hbd2 := hmk_bd d p 2 0 0 [] hdV hpV (by omega) (by omega) (Nat.zero_le V)
        have h3 : (Imp.assign pow (.mul (.const 2) (.reg pow))).ExecInV
            (mkSt d p 2 0 0 []) (mkSt d (2 * p) 2 0 0 []) 4 V M := by
          refine ⟨4, le_rfl, ?_⟩
          simpa [RExpr.eval, RExpr.steps, hmk_rpow, hmk_set_pow] using
            Imp.ExecV.assign (dst := pow) (e := .mul (.const 2) (.reg pow)) hbd2
              (by simp only [RExpr.maxVal, RExpr.eval, hmk_rpow, max_le_iff]; omega)
        have hbd3 := hmk_bd d (2 * p) 2 0 0 [] hdV h2pV (by omega) (by omega) (Nat.zero_le V)
        have h4 : (Imp.readInp c).ExecInV (mkSt d (2 * p) 2 0 0 []) (mkSt d (2 * p) 0 0 0 []) 1 V M := by
          refine ⟨1, le_rfl, ?_⟩; simpa [hmk_set_c] using Imp.ExecV.readInp_nil (dst := c) hbd3 rfl (by omega)
        have hbd4 := hmk_bd d (2 * p) 0 0 0 [] hdV h2pV (Nat.zero_le V) (by omega) (Nat.zero_le V)
        rcases h1.seq (h2.seq (h3.seq (h4.seq (impSeq_nil_execInV hbd4 le_rfl)))) with ⟨kb, hkb, hxb⟩
        have hexit : loop.ExecV (mkSt d (2 * p) 0 0 0 []) (mkSt d (2 * p) 0 0 0 []) 4 V M := by
          simpa [loop, RExpr.steps] using Imp.ExecV.whileNz_false (c := .eq (.reg c) (.const 2)) (b := body) hbd4
            (by simp only [RExpr.maxVal, hmk_rc, max_le_iff]; omega) (by simp [RExpr.eval, hmk_rc])
        refine ⟨d, 2 * p, 0, 0, hdV, h2pV, by omega, Nat.zero_le V, _, ?_,
          Imp.ExecV.whileNz_true (c := .eq (.reg c) (.const 2)) hbd0
            (by simp only [RExpr.maxVal, hmk_rc, max_le_iff]; omega) (by simp [RExpr.eval, hmk_rc]) hxb hexit⟩
        simp only [RExpr.steps]; omega
      | cons bit tl =>
        have hpow_ge1 : 1 ≤ 2 ^ tl.length := Nat.one_le_pow _ _ (by decide)
        have hp_le' : 2 * p * 2 ^ (tl.length + 1) ≤ 2 ^ (s.inp.length + 1) := by simpa using hp_le
        have h2p_le : 2 * p ≤ 2 ^ (s.inp.length + 1) := by
          have : 2 * p * 1 ≤ 2 * p * 2 ^ (tl.length + 1) := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))
          omega
        have hdV : d ≤ V := by omega
        have hpV : p ≤ V := by omega
        have h2pV : 2 * p ≤ V := by omega
        let d1 := if bit then d + p else d
        let bv1 := if bit then 2 else 1
        have hbv1 : bv1 ≤ 2 := by cases bit <;> simp [bv1]
        have hbv1V : bv1 ≤ V := hbv1.trans h2V
        have hd1_lt : d1 < 2 * p := by cases bit <;> simp [d1] <;> omega
        have hd1V : d1 ≤ V := by omega
        have hbd0 := hmk_bd d p 2 bv okv (bit :: tl) hdV hpV (by omega) hbv hokv
        have h1 : (Imp.readInp b).ExecInV (mkSt d p 2 bv okv (bit :: tl)) (mkSt d p 2 bv1 okv tl) 1 V M := by
          refine ⟨1, le_rfl, ?_⟩
          have h := Imp.ExecV.readInp_cons (dst := b) (b := bit) (rest := tl) hbd0 rfl (by omega)
          cases bit <;> simpa [bv1, hmk_set_b] using h
        have hbd1 := hmk_bd d p 2 bv1 okv tl hdV hpV (by omega) hbv1V hokv
        have h2 : (Imp.ifNz (.eq (.reg b) (.const 2))
            (.assign dst (.add (.reg dst) (.reg pow)))
            (.ifNz (.eq (.reg b) (.const 1)) .skip (.assign ok (.const 0)))).ExecInV
            (mkSt d p 2 bv1 okv tl) (mkSt d1 p 2 bv1 okv tl) 10 V M := by
          cases bit with
          | true =>
            dsimp only [d1, bv1] at hbd1 ⊢
            have ha : (Imp.assign dst (.add (.reg dst) (.reg pow))).ExecV
                (mkSt d p 2 2 okv tl) (mkSt (d + p) p 2 2 okv tl) 4 V M := by
              simpa [RExpr.eval, RExpr.steps, hmk_rdst, hmk_rpow, hmk_set_dst] using
                Imp.ExecV.assign (dst := dst) (e := .add (.reg dst) (.reg pow)) hbd1
                  (by simp only [RExpr.maxVal, RExpr.eval, hmk_rdst, hmk_rpow, max_le_iff]; omega)
            have h := Imp.ExecV.ifNz_true (c := .eq (.reg b) (.const 2))
              (e := .ifNz (.eq (.reg b) (.const 1)) .skip (.assign ok (.const 0))) hbd1
              (by simp [RExpr.maxVal, hmk_rb]; omega) (by simp [RExpr.eval, hmk_rb]) ha
            exact ⟨_, by simp [RExpr.steps], h⟩
          | false =>
            dsimp only [d1, bv1] at hbd1 ⊢
            have hinner := Imp.ExecV.ifNz_true (c := .eq (.reg b) (.const 1)) (e := .assign ok (.const 0)) hbd1
              (by simp only [RExpr.maxVal, hmk_rb, ↓reduceIte, max_le_iff]; exact ⟨⟨by omega, by omega⟩, by norm_num; omega⟩)
              (by simp [RExpr.eval, hmk_rb]) (.skip hbd1)
            have houter := Imp.ExecV.ifNz_false (c := .eq (.reg b) (.const 2))
              (t := .assign dst (.add (.reg dst) (.reg pow))) hbd1
              (by simp only [RExpr.maxVal, hmk_rb, ↓reduceIte, max_le_iff]; exact ⟨⟨by omega, by omega⟩, by norm_num; omega⟩)
              (by simp [RExpr.eval, hmk_rb]) hinner
            exact ⟨_, by simp [RExpr.steps], houter⟩
        have hbd2 := hmk_bd d1 p 2 bv1 okv tl hd1V hpV (by omega) hbv1V hokv
        have h3 : (Imp.assign pow (.mul (.const 2) (.reg pow))).ExecInV
            (mkSt d1 p 2 bv1 okv tl) (mkSt d1 (2 * p) 2 bv1 okv tl) 4 V M := by
          refine ⟨4, le_rfl, ?_⟩
          simpa [RExpr.eval, RExpr.steps, hmk_rpow, hmk_set_pow] using
            Imp.ExecV.assign (dst := pow) (e := .mul (.const 2) (.reg pow)) hbd2
              (by simp only [RExpr.maxVal, RExpr.eval, hmk_rpow, max_le_iff]; omega)
        have hbd3 := hmk_bd d1 (2 * p) 2 bv1 okv tl hd1V h2pV (by omega) hbv1V hokv
        cases tl with
        | nil =>
          simp only [decBinNatAux, List.length_cons, List.length_nil]
          have h4 : (Imp.readInp c).ExecInV (mkSt d1 (2 * p) 2 bv1 okv []) (mkSt d1 (2 * p) 0 bv1 okv []) 1 V M := by
            refine ⟨1, le_rfl, ?_⟩; simpa [hmk_set_c] using Imp.ExecV.readInp_nil (dst := c) hbd3 rfl (by omega)
          have hbd4 := hmk_bd d1 (2 * p) 0 bv1 okv [] hd1V h2pV (Nat.zero_le V) hbv1V hokv
          rcases h1.seq (h2.seq (h3.seq (h4.seq (impSeq_nil_execInV hbd4 le_rfl)))) with ⟨kb, hkb, hxb⟩
          have hexit : loop.ExecV (mkSt d1 (2 * p) 0 bv1 okv []) (mkSt d1 (2 * p) 0 bv1 okv []) 4 V M := by
            simpa [loop, RExpr.steps] using Imp.ExecV.whileNz_false (c := .eq (.reg c) (.const 2)) (b := body) hbd4
              (by simp only [RExpr.maxVal, hmk_rc, max_le_iff]; omega) (by simp [RExpr.eval, hmk_rc])
          refine ⟨d1, 2 * p, bv1, okv, hd1V, h2pV, hbv1V, hokv, _, ?_,
            Imp.ExecV.whileNz_true (c := .eq (.reg c) (.const 2)) hbd0
              (by simp only [RExpr.maxVal, hmk_rc, max_le_iff]; omega) (by simp [RExpr.eval, hmk_rc]) hxb hexit⟩
          simp only [RExpr.steps]; omega
        | cons cbit tl2 =>
          cases cbit with
          | false =>
            simp only [decBinNatAux, List.length_cons]
            have h4 : (Imp.readInp c).ExecInV (mkSt d1 (2 * p) 2 bv1 okv (false :: tl2))
                (mkSt d1 (2 * p) 1 bv1 okv tl2) 1 V M := by
              refine ⟨1, le_rfl, ?_⟩
              simpa [hmk_set_c] using
                Imp.ExecV.readInp_cons (dst := c) (b := false) (rest := tl2) hbd3 rfl (by omega)
            have hbd4 := hmk_bd d1 (2 * p) 1 bv1 okv tl2 hd1V h2pV (by omega) hbv1V hokv
            rcases h1.seq (h2.seq (h3.seq (h4.seq (impSeq_nil_execInV hbd4 le_rfl)))) with ⟨kb, hkb, hxb⟩
            have hexit : loop.ExecV (mkSt d1 (2 * p) 1 bv1 okv tl2) (mkSt d1 (2 * p) 1 bv1 okv tl2) 4 V M := by
              simpa [loop, RExpr.steps] using Imp.ExecV.whileNz_false (c := .eq (.reg c) (.const 2)) (b := body) hbd4
                (by simp only [RExpr.maxVal, hmk_rc, max_le_iff]; omega) (by simp [RExpr.eval, hmk_rc])
            have hpow_bd : 2 * p ≤ p * 2 ^ (tl2.length + 1 + 1) := by
              have h1' : 2 ≤ 2 ^ (tl2.length + 1 + 1) := by
                have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ tl2.length + 1 + 1 by omega)
                simpa using this
              calc 2 * p = p * 2 := by ring
                _ ≤ p * 2 ^ (tl2.length + 1 + 1) := Nat.mul_le_mul_left p h1'
            refine ⟨by omega, by omega, 2 * p, bv1, by nlinarith, hbv1V, _, ?_,
              Imp.ExecV.whileNz_true (c := .eq (.reg c) (.const 2)) hbd0
                (by simp only [RExpr.maxVal, hmk_rc, max_le_iff]; omega) (by simp [RExpr.eval, hmk_rc]) hxb hexit⟩
            simp only [RExpr.steps]; omega
          | true =>
            have h4 : (Imp.readInp c).ExecInV (mkSt d1 (2 * p) 2 bv1 okv (true :: tl2))
                (mkSt d1 (2 * p) 2 bv1 okv tl2) 1 V M := by
              refine ⟨1, le_rfl, ?_⟩
              simpa [hmk_set_c] using
                Imp.ExecV.readInp_cons (dst := c) (b := true) (rest := tl2) hbd3 rfl (by omega)
            have hbd4 := hmk_bd d1 (2 * p) 2 bv1 okv tl2 hd1V h2pV (by omega) hbv1V hokv
            rcases h1.seq (h2.seq (h3.seq (h4.seq (impSeq_nil_execInV hbd4 le_rfl)))) with ⟨kb, hkb, hxb⟩
            have hlen2 : tl2.length ≤ nLen := by simp at hlen; omega
            have hp_le2 : 2 * (2 * p) * 2 ^ tl2.length ≤ 2 ^ (s.inp.length + 1) := by
              have heq : 2 * (2 * p) * 2 ^ tl2.length = 2 * p * 2 ^ (tl2.length + 1) := by
                rw [pow_succ]; ring
              have hle : 2 * p * 2 ^ (tl2.length + 1) ≤ 2 * p * 2 ^ (tl2.length + 2) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
              simpa [List.length_cons] using le_trans (le_of_eq heq) (le_trans hle hp_le')
            have hrec := ih tl2 d1 (2 * p) bv1 okv hlen2 hd1_lt hp_le2 hbv1V hokv
            simp only [decBinNatAux, List.length_cons]
            cases hd2 : decBinNatAux (true :: tl2) d1 (2 * p) with
            | none =>
              rw [hd2] at hrec
              rcases hrec with ⟨d', p', b', ok', hd'V, hp'V, hb'2, hok'V, kt, hkt, hxt⟩
              refine ⟨d', p', b', ok', hd'V, hp'V, hb'2, hok'V, _, ?_,
                Imp.ExecV.whileNz_true (c := .eq (.reg c) (.const 2)) hbd0
                  (by simp only [RExpr.maxVal, hmk_rc, max_le_iff]; omega) (by simp [RExpr.eval, hmk_rc]) hxb hxt⟩
              simp only [RExpr.steps]; omega
            | some resP =>
              rcases resP with ⟨res, rest⟩
              rw [hd2] at hrec
              rcases hrec with ⟨hres_lt, hrest_lt, p', b', hp'_le, hb'2, kt, hkt, hxt⟩
              have hpow1 : 2 * p * 2 ^ tl2.length ≤ p * 2 ^ (tl2.length + 1 + 1) := by
                rw [pow_succ, pow_succ]; nlinarith
              have hpow2 : 2 * (2 * p) * 2 ^ tl2.length ≤ 2 * p * 2 ^ (tl2.length + 1 + 1) := by
                rw [pow_succ, pow_succ]; nlinarith
              refine ⟨by omega, by omega, p', b', by omega, hb'2, _, ?_,
                Imp.ExecV.whileNz_true (c := .eq (.reg c) (.const 2)) hbd0
                  (by simp only [RExpr.maxVal, hmk_rc, max_le_iff]; omega) (by simp [RExpr.eval, hmk_rc]) hxb hxt⟩
              simp only [RExpr.steps]; omega
  -- Prefix setup: dst := 0, pow := 1, readInp c
  have h01 : (Imp.assign dst (.const 0)).ExecInV s (s.setReg dst 0) 2 V M := by
    refine ⟨2, le_rfl, ?_⟩
    simpa [RExpr.eval, RExpr.steps] using
      Imp.ExecV.assign (dst := dst) (e := .const 0) hs (by simp [RExpr.maxVal])
  have hbd01 : (s.setReg dst 0).ValBounded V M := hs.setReg (Nat.zero_le V)
  have h02 : (Imp.assign pow (.const 1)).ExecInV (s.setReg dst 0) ((s.setReg dst 0).setReg pow 1) 2 V M := by
    refine ⟨2, le_rfl, ?_⟩
    simpa [RExpr.eval, RExpr.steps] using
      Imp.ExecV.assign (dst := pow) (e := .const 1) hbd01 (by simp [RExpr.maxVal]; omega)
  have hbd02 : ((s.setReg dst 0).setReg pow 1).ValBounded V M := hbd01.setReg (by omega)
  have hinit_mk : ∀ cv inp',
      ({ (((s.setReg dst 0).setReg pow 1).setReg c cv) with inp := inp' } : ImpState) =
      mkSt 0 1 cv (s.regs b) (s.regs ok) inp' := by
    intro cv inp'
    cases s; simp only [mkSt, ImpState.setReg]; congr 1; funext j
    by_cases h1 : j = ok
    · subst h1; simp [Function.update_of_ne, hco.symm, hpo.symm, hdo.symm]
    · by_cases h2 : j = b
      · subst h2; simp [Function.update_of_ne h1, Function.update_of_ne hcb.symm,
          Function.update_of_ne hpb.symm, Function.update_of_ne hdb.symm]
      · simp [Function.update_of_ne h1, Function.update_of_ne h2]
  unfold decBinNat
  cases hinp : s.inp with
  | nil =>
    simp only [decBinNatAux, List.length_nil]
    have h03 : (Imp.readInp c).ExecInV ((s.setReg dst 0).setReg pow 1)
        (mkSt 0 1 0 (s.regs b) (s.regs ok) []) 1 V M := by
      rw [← hinit_mk 0 []]
      refine ⟨1, le_rfl, ?_⟩
      simpa [ImpState.setReg, hinp] using Imp.ExecV.readInp_nil (dst := c) hbd02 (by simp [ImpState.setReg, hinp]) h2V
    have hbd03 := hmk_bd 0 1 0 (s.regs b) (s.regs ok) [] (Nat.zero_le V) (by omega) (Nat.zero_le V) (hs.1 b) (hs.1 ok)
    have hw : loop.ExecInV (mkSt 0 1 0 (s.regs b) (s.regs ok) []) (mkSt 0 1 0 (s.regs b) (s.regs ok) []) 4 V M := by
      refine ⟨4, le_rfl, ?_⟩
      simpa [loop, RExpr.steps] using
        Imp.ExecV.whileNz_false (c := .eq (.reg c) (.const 2)) (b := body) hbd03
          (by simp only [RExpr.maxVal, hmk_rc, max_le_iff]; omega) (by simp [RExpr.eval, hmk_rc])
    have hpost : (Imp.ifNz (.eq (.reg c) (.const 1)) .skip (.assign ok (.const 0))).ExecInV
        (mkSt 0 1 0 (s.regs b) (s.regs ok) []) (mkSt 0 1 0 (s.regs b) 0 []) 6 V M := by
      have ha : (Imp.assign ok (.const 0)).ExecV (mkSt 0 1 0 (s.regs b) (s.regs ok) [])
          (mkSt 0 1 0 (s.regs b) 0 []) 2 V M := by
        simpa [RExpr.eval, RExpr.steps, hmk_set_ok] using
          Imp.ExecV.assign (dst := ok) (e := .const 0) hbd03 (by simp [RExpr.maxVal])
      have h := Imp.ExecV.ifNz_false (c := .eq (.reg c) (.const 1)) (t := .skip) hbd03
        (by simp only [RExpr.maxVal, hmk_rc, max_le_iff]; omega) (by simp [RExpr.eval, hmk_rc]) ha
      exact ⟨_, by simp [RExpr.steps], h⟩
    have hbd_fin := hmk_bd 0 1 0 (s.regs b) 0 [] (Nat.zero_le V) (by omega) (Nat.zero_le V) (hs.1 b) (Nat.zero_le V)
    refine ⟨0, 1, s.regs b, Nat.zero_le V, by omega, hs.1 b, ?_⟩
    exact (h01.seq (h02.seq (h03.seq (hw.seq (hpost.seq (impSeq_nil_execInV hbd_fin le_rfl)))))).mono
      (by omega) le_rfl le_rfl
  | cons c0 tl =>
    cases c0 with
    | false =>
      simp only [decBinNatAux, List.length_cons]
      have h03 : (Imp.readInp c).ExecInV ((s.setReg dst 0).setReg pow 1)
          (mkSt 0 1 1 (s.regs b) (s.regs ok) tl) 1 V M := by
        rw [← hinit_mk 1 tl]
        refine ⟨1, le_rfl, ?_⟩
        simpa [ImpState.setReg, hinp] using
          Imp.ExecV.readInp_cons (dst := c) (b := false) (rest := tl) hbd02
            (by simp [ImpState.setReg, hinp]) (by omega)
      have hbd03 := hmk_bd 0 1 1 (s.regs b) (s.regs ok) tl (Nat.zero_le V) (by omega) (by omega) (hs.1 b) (hs.1 ok)
      have hw : loop.ExecInV (mkSt 0 1 1 (s.regs b) (s.regs ok) tl) (mkSt 0 1 1 (s.regs b) (s.regs ok) tl) 4 V M := by
        refine ⟨4, le_rfl, ?_⟩
        simpa [loop, RExpr.steps] using
          Imp.ExecV.whileNz_false (c := .eq (.reg c) (.const 2)) (b := body) hbd03
            (by simp only [RExpr.maxVal, hmk_rc, max_le_iff]; omega) (by simp [RExpr.eval, hmk_rc])
      have hpost : (Imp.ifNz (.eq (.reg c) (.const 1)) .skip (.assign ok (.const 0))).ExecInV
          (mkSt 0 1 1 (s.regs b) (s.regs ok) tl) (mkSt 0 1 1 (s.regs b) (s.regs ok) tl) 6 V M :=
        ⟨_, by simp [RExpr.steps], Imp.ExecV.ifNz_true (c := .eq (.reg c) (.const 1)) (e := .assign ok (.const 0)) hbd03
          (by simp only [RExpr.maxVal, hmk_rc, max_le_iff]; omega) (by simp [RExpr.eval, hmk_rc]) (.skip hbd03)⟩
      refine ⟨Nat.pow_pos (by decide), by omega, 1, s.regs b, by exact Nat.one_le_pow _ _ (by decide), hs.1 b, ?_⟩
      rw [← hmk_same]
      exact (h01.seq (h02.seq (h03.seq (hw.seq (hpost.seq (impSeq_nil_execInV hbd03 le_rfl)))))).mono
        (by omega) le_rfl le_rfl
    | true =>
      have h03 : (Imp.readInp c).ExecInV ((s.setReg dst 0).setReg pow 1)
          (mkSt 0 1 2 (s.regs b) (s.regs ok) tl) 1 V M := by
        rw [← hinit_mk 2 tl]
        refine ⟨1, le_rfl, ?_⟩
        simpa [ImpState.setReg, hinp] using
          Imp.ExecV.readInp_cons (dst := c) (b := true) (rest := tl) hbd02
            (by simp [ImpState.setReg, hinp]) (by omega)
      have hlen_eq : s.inp.length = tl.length + 1 := by simp [hinp]
      have hrec := hloop tl.length tl 0 1 (s.regs b) (s.regs ok) le_rfl (by omega)
        (by rw [hlen_eq, pow_succ, pow_succ]; omega) (hs.1 b) (hs.1 ok)
      cases hdec : decBinNatAux (true :: tl) 0 1 with
      | none =>
        rw [hdec] at hrec
        rcases hrec with ⟨d', p', b', ok', hd'V, hp'V, hb'V, hok'V, hrun⟩
        have hbd_end := hmk_bd d' p' 0 b' ok' [] hd'V hp'V (Nat.zero_le V) hb'V hok'V
        have hpost : (Imp.ifNz (.eq (.reg c) (.const 1)) .skip (.assign ok (.const 0))).ExecInV
            (mkSt d' p' 0 b' ok' []) (mkSt d' p' 0 b' 0 []) 6 V M := by
          have ha : (Imp.assign ok (.const 0)).ExecV (mkSt d' p' 0 b' ok' []) (mkSt d' p' 0 b' 0 []) 2 V M := by
            simpa [RExpr.eval, RExpr.steps, hmk_set_ok] using
              Imp.ExecV.assign (dst := ok) (e := .const 0) hbd_end (by simp [RExpr.maxVal])
          exact ⟨_, by simp [RExpr.steps], Imp.ExecV.ifNz_false (c := .eq (.reg c) (.const 1)) (t := .skip) hbd_end
            (by simp only [RExpr.maxVal, hmk_rc, max_le_iff]; omega) (by simp [RExpr.eval, hmk_rc]) ha⟩
        have hbd_fin := hmk_bd d' p' 0 b' 0 [] hd'V hp'V (Nat.zero_le V) hb'V (Nat.zero_le V)
        refine ⟨d', p', b', hd'V, hp'V, hb'V, ?_⟩
        exact (h01.seq (h02.seq (h03.seq (hrun.seq (hpost.seq (impSeq_nil_execInV hbd_fin le_rfl)))))).mono
          (by simp only [List.length_cons]; omega) le_rfl le_rfl
      | some resP =>
        rcases resP with ⟨n, rest⟩
        rw [hdec] at hrec
        rcases hrec with ⟨hn_lt, hrest_lt, p', b', hp'_le, hb'V, hrun⟩
        have hn_lt' : n < 2 ^ (tl.length + 1) := by
          have : 1 * 2 ^ tl.length ≤ 2 ^ (tl.length + 1) := by rw [pow_succ]; omega
          omega
        have hp'_le' : p' ≤ 2 ^ (tl.length + 1 + 1) := by
          have : 2 * 1 * 2 ^ tl.length ≤ 2 ^ (tl.length + 1 + 1) := by rw [pow_succ, pow_succ]; omega
          omega
        have hbd_end := hmk_bd n p' 1 b' (s.regs ok) rest (by rw [hlen_eq] at hV; omega)
          (by rw [hlen_eq] at hV; omega) (by omega) hb'V (hs.1 ok)
        have hpost : (Imp.ifNz (.eq (.reg c) (.const 1)) .skip (.assign ok (.const 0))).ExecInV
            (mkSt n p' 1 b' (s.regs ok) rest) (mkSt n p' 1 b' (s.regs ok) rest) 6 V M :=
          ⟨_, by simp [RExpr.steps], Imp.ExecV.ifNz_true (c := .eq (.reg c) (.const 1)) (e := .assign ok (.const 0)) hbd_end
            (by simp only [RExpr.maxVal, hmk_rc, max_le_iff]; omega) (by simp [RExpr.eval, hmk_rc]) (.skip hbd_end)⟩
        refine ⟨by simpa [List.length_cons] using hn_lt', by simp [List.length_cons]; omega,
          p', b', by simpa [List.length_cons] using hp'_le', hb'V, ?_⟩
        rw [← hmk_same]
        exact (h01.seq (h02.seq (h03.seq (hrun.seq (hpost.seq (impSeq_nil_execInV hbd_end le_rfl)))))).mono
          (by simp only [List.length_cons]; omega) le_rfl le_rfl

/-- Helper: every element of a `decNatListAux` result is `< 2^s.length`, and `n ≤ s.length`. -/
lemma decNatListAux_bounds {n : ℕ} {s : Str} {vs : List ℕ} {rest : Str}
    (h : decNatListAux n s = some (vs, rest)) :
    vs.length = n ∧ rest.length + n ≤ s.length ∧ ∀ x ∈ vs, x < 2 ^ s.length := by
  induction n generalizing s vs rest with
  | zero =>
    simp only [decNatListAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, by simp, fun _ hx => nomatch hx⟩
  | succ n ih =>
    simp only [decNatListAux] at h
    cases h1 : decBinNat s with
    | none => rw [h1] at h; contradiction
    | some p =>
      rcases p with ⟨v, s1⟩
      rw [h1] at h
      dsimp only at h
      cases h2 : decNatListAux n s1 with
      | none => rw [h2] at h; contradiction
      | some p2 =>
        rcases p2 with ⟨tl, s2⟩
        rw [h2] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hlen1 : v < 2 ^ s.length ∧ s1.length < s.length := by
          have haux : ∀ (nLen : ℕ) (str : Str) (acc pow : ℕ) (res : ℕ) (tail : Str),
              str.length ≤ nLen → decBinNatAux str acc pow = some (res, tail) → acc < pow →
              res < pow * 2 ^ str.length ∧ tail.length < str.length := by
            intro nLen
            induction nLen with
            | zero =>
              intro str _ _ _ _ hle h' _
              have hnil : str = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
              subst hnil; simp [decBinNatAux] at h'
            | succ nLen ih1 =>
              intro str acc pow res tail hle h' hlt
              cases str with
              | nil => simp [decBinNatAux] at h'
              | cons b1 rest1 =>
                cases b1 with
                | false =>
                  simp only [decBinNatAux, Option.some.injEq, Prod.mk.injEq] at h'
                  rcases h' with ⟨rfl, rfl⟩
                  have h1p : pow * 1 ≤ pow * 2 ^ (rest1.length + 1) :=
                    Nat.mul_le_mul_left pow (Nat.one_le_pow _ _ (by decide))
                  exact ⟨by simpa [List.length_cons] using lt_of_lt_of_le (by omega) h1p, by simp⟩
                | true =>
                  cases rest1 with
                  | nil => simp [decBinNatAux] at h'
                  | cons b2 rest2 =>
                    simp only [decBinNatAux] at h'
                    have hlt2 : (if b2 then acc + pow else acc) < 2 * pow := by cases b2 <;> simp <;> omega
                    obtain ⟨hr, ht⟩ := ih1 rest2 _ (2 * pow) res tail (by simp at hle; omega) h' hlt2
                    have hpow : 2 * pow * 2 ^ rest2.length ≤ pow * 2 ^ (rest2.length + 2) := by
                      rw [pow_succ, pow_succ]; nlinarith
                    exact ⟨by simpa [List.length_cons] using lt_of_lt_of_le hr hpow,
                      by simp only [List.length_cons]; omega⟩
          have ⟨h1a, h1b⟩ := haux s.length s 0 1 v s1 le_rfl h1 (by omega)
          exact ⟨by simpa using h1a, h1b⟩
        obtain ⟨hlen2, hrest2, hall2⟩ := ih h2
        refine ⟨by simp [hlen2], by omega, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact hlen1.1
        · exact lt_of_lt_of_le (hall2 x hxtl) (Nat.pow_le_pow_right (by decide) (le_of_lt hlen1.2))

/-- Read an `encNatList xs` from `inp` into `mem[0 .. xs.length - 1]`, storing `xs.length` in
    `rLen` and setting `rOk = 1` iff `decNatList inp = some xs` (otherwise `rOk = 0`).
    Uses scratch registers `rIdx, rVal, rPow, rC, rB` (all 7 registers distinct!). -/
def impReadNatList (rLen rOk rIdx rVal rPow rC rB : Fin 16) : Imp :=
  impSeq [
    .assign rOk (.const 1),
    impReadBinNat rLen rPow rC rB rOk,
    .assign rIdx (.const 0),
    .whileNz (.mul (.lt (.reg rIdx) (.reg rLen)) (.reg rOk)) (impSeq [
      impReadBinNat rVal rPow rC rB rOk,
      .ifNz (.reg rOk)
        (impSeq [
          .store (.reg rIdx) (.reg rVal),
          .assign rIdx (.add (.reg rIdx) (.const 1))
        ])
        .skip
    ]),
    .ifNz (.reg rOk)
      (impSeq [
        .readInp rC,
        .ifNz (.reg rC) (.assign rOk (.const 0)) .skip
      ])
      .skip
  ]

lemma impReadNatList_depthOk (rLen rOk rIdx rVal rPow rC rB : Fin 16) :
    (impReadNatList rLen rOk rIdx rVal rPow rC rB).depthOk := by
  simp [impReadNatList, impReadBinNat, impSeq, Imp.depthOk, RExpr.depth]

/-- Write `encNatList (mem[base .. base + len - 1])` to `out`.
    Uses scratch registers `rIdx, rVal, rTmp` (all 5 registers `rBase, rLen, rIdx, rVal, rTmp` distinct). -/
def impWriteNatList (rBase rLen rIdx rVal rTmp : Fin 16) : Imp :=
  impSeq [
    impWriteBinNat rLen rTmp,
    impFor rIdx (.reg rLen) (impSeq [
      .assign rVal (.load (.add (.reg rBase) (.reg rIdx))),
      impWriteBinNat rVal rTmp
    ])
  ]

lemma impWriteNatList_depthOk (rBase rLen rIdx rVal rTmp : Fin 16) :
    (impWriteNatList rBase rLen rIdx rVal rTmp).depthOk := by
  simp [impWriteNatList, impWriteBinNat, impFor, impSeq, Imp.depthOk, RExpr.depth]

/-- Exact specification of `impWriteNatList`: appends `encNatList xs` to `s.out`! -/
lemma impWriteNatList_execInV {rBase rLen rIdx rVal rTmp : Fin 16}
    (hbl : rBase ≠ rLen) (hbi : rBase ≠ rIdx) (hbv : rBase ≠ rVal) (hbt : rBase ≠ rTmp)
    (hli : rLen ≠ rIdx) (hlv : rLen ≠ rVal) (hlt : rLen ≠ rTmp)
    (hiv : rIdx ≠ rVal) (hit : rIdx ≠ rTmp) (hvt : rVal ≠ rTmp)
    {s : ImpState} {xs : List ℕ} {V M B : ℕ}
    (hs : s.ValBounded V M) (h2 : 2 ≤ V)
    (hBase : s.regs rBase = B) (hLen : s.regs rLen = xs.length)
    (hMem : ∀ j (hj : j < xs.length), memRead s.mem (B + j) = xs[j])
    (hBM : B + xs.length ≤ V) (hM : B + xs.length ≤ M) :
    ∃ val' ≤ V,
      (impWriteNatList rBase rLen rIdx rVal rTmp).ExecInV s
        { ((s.setReg rIdx xs.length).setReg rVal val').setReg rTmp 0 with
          out := s.out ++ encNatList xs }
        ((xs.length + 1) * (15 * (bitsOfNat V).length + 30) + 20) V M := by
  have hbits_eq : ∀ k : ℕ, k ≠ 0 → (bitsOfNat k).length = Nat.log 2 k + 1 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk0
      by_cases hk1 : k < 2
      · have hk : k = 1 := by omega
        subst hk; simp [bitsOfNat]
      · have hk2 : 2 ≤ k := by omega
        have hdiv0 : k / 2 ≠ 0 := by omega
        have hbits : bitsOfNat k = (decide (k % 2 = 1)) :: bitsOfNat (k / 2) := by
          cases k with
          | zero => omega
          | succ m =>
            rw [bitsOfNat.eq_def]
            rcases Nat.mod_two_eq_zero_or_one (m + 1) with hm | hm <;> simp [hm]
        rw [hbits, List.length_cons, ih (k / 2) (Nat.div_lt_self (by omega) (by decide)) hdiv0,
          Nat.log_of_one_lt_of_le (by decide) hk2]
  have hbits_le : ∀ v ≤ V, (bitsOfNat v).length ≤ (bitsOfNat V).length := by
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0; simp [bitsOfNat]
    · rw [hbits_eq v hv0, hbits_eq V (by omega)]
      exact Nat.add_le_add_right (Nat.log_mono_right hv) 1
  have hlenV : xs.length ≤ V := hLen ▸ hs.1 rLen
  have h1 := impWriteBinNat_execInV (src := rLen) (tmp := rTmp) hs h2
  rw [hLen] at h1
  let s1 : ImpState := { s.setReg rTmp 0 with out := s.out ++ encBinNat xs.length }
  have hbd1 : s1.ValBounded V M := hs.setReg (Nat.zero_le V)
  let inv : ℕ → ImpState → Prop := fun j st =>
    ∃ val' ≤ V, st = { ((s.setReg rIdx j).setReg rVal val').setReg rTmp 0 with
      out := s.out ++ encBinNat xs.length ++ (xs.take j).flatMap encBinNat }
  have hfor := impFor_execInV (i := rIdx) (lim := .reg rLen)
    (body := impSeq [.assign rVal (.load (.add (.reg rBase) (.reg rIdx))), impWriteBinNat rVal rTmp])
    (N := xs.length) (K := 15 * (bitsOfNat V).length + 20) (V := V) (M := M) inv (by omega)
    hlenV
    (fun j hj st hinv => by
      rcases hinv with ⟨val', hval'V, rfl⟩
      let st0 : ImpState := { ((s.setReg rIdx j).setReg rVal val').setReg rTmp 0 with
        out := s.out ++ encBinNat xs.length ++ (xs.take j).flatMap encBinNat }
      have hbd0 : st0.ValBounded V M := ((hs.setReg (by omega)).setReg hval'V).setReg (Nat.zero_le V)
      have hrBase : st0.regs rBase = B := by
        simp [st0, ImpState.setReg, Function.update_of_ne, hbt, hbv, hbi, hBase]
      have hrLen : st0.regs rLen = xs.length := by
        simp [st0, ImpState.setReg, Function.update_of_ne, hlt, hlv, hli, hLen]
      have hrIdx : st0.regs rIdx = j := by
        simp [st0, ImpState.setReg, Function.update_of_ne, hit, hiv]
      have hval_le : xs[j] ≤ V := by
        have hm := hMem j hj
        rw [← hm]
        exact hbd0.memRead_le (B + j)
      have hload : (Imp.assign rVal (.load (.add (.reg rBase) (.reg rIdx)))).ExecInV st0
          (st0.setReg rVal xs[j]) 6 V M := by
        refine ⟨5, by omega, ?_⟩
        have hmem_st0 : memRead st0.mem (B + j) = xs[j] := hMem j hj
        have h := Imp.ExecV.assign (dst := rVal) (e := .load (.add (.reg rBase) (.reg rIdx))) hbd0 (by
          simp only [RExpr.maxVal, RExpr.eval, hrBase, hrIdx, hmem_st0, max_le_iff]; omega)
        simpa [RExpr.eval, RExpr.steps, hrBase, hrIdx, hmem_st0] using h
      have hbd_load : (st0.setReg rVal xs[j]).ValBounded V M := hbd0.setReg hval_le
      have hwb := impWriteBinNat_execInV (src := rVal) (tmp := rTmp) hbd_load h2
      have hwb_reg : (st0.setReg rVal xs[j]).regs rVal = xs[j] := by simp [ImpState.setReg]
      rw [hwb_reg] at hwb
      have hwb_len : (bitsOfNat xs[j]).length ≤ (bitsOfNat V).length := hbits_le xs[j] hval_le
      have hbd_fin : ({ (st0.setReg rVal xs[j]).setReg rTmp 0 with
          out := (st0.setReg rVal xs[j]).out ++ encBinNat xs[j] } : ImpState).ValBounded V M :=
        hbd_load.setReg (Nat.zero_le V)
      have hbody := (hload.seq (hwb.seq (impSeq_nil_execInV hbd_fin le_rfl))).mono
        (k2 := 15 * (bitsOfNat V).length + 20)
        (by have := Nat.mul_le_mul_left 15 hwb_len; omega) le_rfl le_rfl
      refine ⟨hrIdx, hbd0, by simpa [RExpr.eval] using hrLen,
        by change st0.regs rLen ≤ V; rw [hrLen]; exact hlenV, _, hbody,
        by simp [ImpState.setReg, Function.update_of_ne, hit, hiv, hrIdx], hbd_fin, xs[j], hval_le, ?_⟩
      have htake : xs.take (j + 1) = xs.take j ++ [xs[j]] := List.take_succ_eq_append_getElem hj
      rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      cases s
      simp only [st0, ImpState.setReg, Function.update_self, List.append_assoc]
      congr 1; funext k
      by_cases h1k : k = rTmp
      · subst h1k; simp [Function.update_of_ne hit.symm]
      · by_cases h2k : k = rVal
        · subst h2k; simp [Function.update_of_ne h1k, Function.update_of_ne hiv.symm]
        · by_cases h3k : k = rIdx
          · subst h3k; simp [Function.update_of_ne h1k, Function.update_of_ne h2k]
          · simp [Function.update_of_ne h1k, Function.update_of_ne h2k, Function.update_of_ne h3k])
    (fun st hinv => by
      rcases hinv with ⟨val', hval'V, rfl⟩
      have hrLen : ({ ((s.setReg rIdx xs.length).setReg rVal val').setReg rTmp 0 with
          out := s.out ++ encBinNat xs.length ++ (xs.take xs.length).flatMap encBinNat } : ImpState).regs rLen = xs.length := by
        simp [ImpState.setReg, Function.update_of_ne, hlt, hlv, hli, hLen]
      exact ⟨by simp [ImpState.setReg, Function.update_of_ne, hit, hiv],
        ((hs.setReg hlenV).setReg hval'V).setReg (Nat.zero_le V),
        by simpa [RExpr.eval] using hrLen,
        by simp only [RExpr.maxVal, ImpState.setReg, Function.update_of_ne hlt, Function.update_of_ne hlv,
             Function.update_of_ne hli, hLen]; exact hlenV⟩)
    hbd1 ⟨s.regs rVal, hs.1 rVal, by
      cases s; simp only [s1, ImpState.setReg, List.take_zero, List.flatMap_nil, List.append_nil]
      congr 1; funext k
      by_cases h1k : k = rTmp
      · subst h1k; simp [Function.update_of_ne hit.symm]
      · by_cases h2k : k = rVal
        · subst h2k; simp [Function.update_of_ne h1k, Function.update_of_ne hiv.symm]
        · by_cases h3k : k = rIdx
          · subst h3k; simp [Function.update_of_ne h1k, Function.update_of_ne h2k]
          · simp [Function.update_of_ne h1k, Function.update_of_ne h2k, Function.update_of_ne h3k]⟩
  obtain ⟨s2, ⟨val', hval'V, hs2eq⟩, hfor_run⟩ := hfor
  subst hs2eq
  have hbd2 : ({ ((s.setReg rIdx xs.length).setReg rVal val').setReg rTmp 0 with
      out := s.out ++ encBinNat xs.length ++ (xs.take xs.length).flatMap encBinNat } : ImpState).ValBounded V M :=
    ((hs.setReg hlenV).setReg hval'V).setReg (Nat.zero_le V)
  have hbits_len : (bitsOfNat xs.length).length ≤ (bitsOfNat V).length := hbits_le xs.length hlenV
  refine ⟨val', hval'V, ?_⟩
  have hfull := (h1.seq (hfor_run.seq (impSeq_nil_execInV hbd2 le_rfl))).mono
    (k2 := (xs.length + 1) * (15 * (bitsOfNat V).length + 30) + 20) (by
    simp only [RExpr.steps]
    have hbits15 : 15 * (bitsOfNat xs.length).length ≤ 15 * (bitsOfNat V).length :=
      Nat.mul_le_mul_left 15 hbits_len
    have hmul : xs.length * (15 * (bitsOfNat V).length + 20 + 1 + 7) ≤
        xs.length * (15 * (bitsOfNat V).length + 30) :=
      Nat.mul_le_mul_left _ (by omega)
    have hlin : (xs.length + 1) * (15 * (bitsOfNat V).length + 30) =
        xs.length * (15 * (bitsOfNat V).length + 30) + (15 * (bitsOfNat V).length + 30) := by ring
    omega) le_rfl le_rfl
  simpa only [impWriteNatList, impSeq, List.take_length, encNatList, List.append_assoc] using hfull

/-- Exact specification of `impReadNatList`: reads `encNatList xs` into `mem[0..xs.length-1]` on
    valid inputs (`rOk = 1`), and sets `rOk = 0` on ALL malformed inputs in `O(inp.length)` steps! -/
lemma impReadNatList_execInV {rLen rOk rIdx rVal rPow rC rB : Fin 16}
    (hLO : rLen ≠ rOk) (hLI : rLen ≠ rIdx) (hLV : rLen ≠ rVal) (hLP : rLen ≠ rPow) (hLC : rLen ≠ rC) (hLB : rLen ≠ rB)
    (hOI : rOk ≠ rIdx) (hOV : rOk ≠ rVal) (hOP : rOk ≠ rPow) (hOC : rOk ≠ rC) (hOB : rOk ≠ rB)
    (hIV : rIdx ≠ rVal) (hIP : rIdx ≠ rPow) (hIC : rIdx ≠ rC) (hIB : rIdx ≠ rB)
    (hVP : rVal ≠ rPow) (hVC : rVal ≠ rC) (hVB : rVal ≠ rB)
    (hPC : rPow ≠ rC) (hPB : rPow ≠ rB) (hCB : rC ≠ rB)
    {s : ImpState} {V M : ℕ} (hs : s.ValBounded V M)
    (hV : 2 ^ (s.inp.length + 1) + 2 ≤ V) (hM : s.inp.length ≤ M) :
    ∃ s' : ImpState,
      s'.out = s.out ∧ s'.ValBounded V M ∧
      (∀ r, r ≠ rLen → r ≠ rOk → r ≠ rIdx → r ≠ rVal → r ≠ rPow → r ≠ rC → r ≠ rB → s'.regs r = s.regs r) ∧
      (impReadNatList rLen rOk rIdx rVal rPow rC rB).ExecInV s s' (70 * (s.inp.length + 1) ^ 2 + 80) V M ∧
      match decNatList s.inp with
      | some xs =>
        s'.regs rOk = 1 ∧ s'.regs rLen = xs.length ∧ xs.length ≤ s.inp.length ∧
        (∀ x ∈ xs, x < 2 ^ s.inp.length) ∧
        (∀ j (hj : j < xs.length), memRead s'.mem j = xs[j]) ∧
        (∀ j, xs.length ≤ j → memRead s'.mem j = memRead s.mem j)
      | none =>
        s'.regs rOk = 0 := by
  have h2V : 2 ≤ V := by have := Nat.one_le_pow (s.inp.length + 1) 2 (by decide); omega
  have h1 : (Imp.assign rOk (.const 1)).ExecInV s (s.setReg rOk 1) 2 V M :=
    ⟨2, le_rfl, by simpa [RExpr.eval, RExpr.steps] using
      Imp.ExecV.assign (dst := rOk) (e := .const 1) hs (by simp [RExpr.maxVal]; omega)⟩
  have hbd1 : (s.setReg rOk 1).ValBounded V M := hs.setReg (by omega)
  have hrb := impReadBinNat_execInV hLP hLC hLB hLO hPC hPB hOP.symm hCB hOC.symm hOB.symm hbd1 hV
  -- First check decBinNat s.inp
  have hloop_body_ok0 : ∀ st : ImpState, st.ValBounded V M → st.regs rOk = 0 →
      (Imp.whileNz (.mul (.lt (.reg rIdx) (.reg rLen)) (.reg rOk)) (impSeq [
        impReadBinNat rVal rPow rC rB rOk,
        .ifNz (.reg rOk) (impSeq [.store (.reg rIdx) (.reg rVal), .assign rIdx (.add (.reg rIdx) (.const 1))]) .skip
      ])).ExecInV st st 8 V M := by
    intro st hbd hok0
    refine ⟨_, by simp [RExpr.steps], Imp.ExecV.whileNz_false hbd (by
      simp only [RExpr.maxVal, RExpr.eval, hok0, max_le_iff]
      exact ⟨⟨⟨⟨hbd.1 rIdx, hbd.1 rLen⟩, by omega⟩, by omega⟩, by omega⟩) (by simp [RExpr.eval, hok0])⟩
  have hpost_ok0 : ∀ st : ImpState, st.ValBounded V M → st.regs rOk = 0 →
      (Imp.ifNz (.reg rOk) (impSeq [.readInp rC, .ifNz (.reg rC) (.assign rOk (.const 0)) .skip]) .skip).ExecInV
        st st 4 V M := by
    intro st hbd hok0
    exact ⟨_, by simp [RExpr.steps], Imp.ExecV.ifNz_false hbd (by simp [RExpr.maxVal, hok0])
      (by simp [RExpr.eval, hok0]) (.skip hbd)⟩
  unfold decNatList
  cases hdec0 : decBinNat s.inp with
  | none =>
    simp only [ImpState.setReg, hdec0] at hrb ⊢
    rcases hrb with ⟨d', p', b', hd'V, hp'V, hb'V, hrun0⟩
    let st1 : ImpState :=
      { ((((((s.setReg rOk 1).setReg rLen d').setReg rPow p').setReg rC 0).setReg rB b').setReg rOk 0) with inp := [] }
    have hbd_st1 : st1.ValBounded V M :=
      (((((hbd1.setReg hd'V).setReg hp'V).setReg (Nat.zero_le V)).setReg hb'V).setReg (Nat.zero_le V))
    have hidx0 : (Imp.assign rIdx (.const 0)).ExecInV st1 (st1.setReg rIdx 0) 2 V M :=
      ⟨2, le_rfl, by simpa [RExpr.eval, RExpr.steps] using
        Imp.ExecV.assign (dst := rIdx) (e := .const 0) hbd_st1 (by simp [RExpr.maxVal])⟩
    let st2 := st1.setReg rIdx 0
    have hbd_st2 : st2.ValBounded V M := hbd_st1.setReg (Nat.zero_le V)
    have hok0 : st2.regs rOk = 0 := by simp [st2, st1, ImpState.setReg, Function.update_of_ne hOI]
    refine ⟨st2, rfl, hbd_st2, ?_, ?_, hok0⟩
    · intro r h1' h2' h3' h4' h5' h6' h7'
      simp [st2, st1, ImpState.setReg, Function.update_of_ne, h1', h2', h3', h5', h6', h7']
    · exact (h1.seq (hrun0.seq (hidx0.seq ((hloop_body_ok0 st2 hbd_st2 hok0).seq
        ((hpost_ok0 st2 hbd_st2 hok0).seq (impSeq_nil_execInV hbd_st2 le_rfl)))))).mono
        (by nlinarith) le_rfl le_rfl
  | some p0 =>
    rcases p0 with ⟨n, s1⟩
    simp only [ImpState.setReg, hdec0] at hrb ⊢
    rcases hrb with ⟨hn_lt, hs1_lt, p', b', hp'_le, hb'V, hrun0⟩
    let st1 : ImpState :=
      { (((((s.setReg rOk 1).setReg rLen n).setReg rPow p').setReg rC 1).setReg rB b') with inp := s1 }
    have hbd_st1 : st1.ValBounded V M :=
      ((((hbd1.setReg (by omega)).setReg (by omega)).setReg (by omega)).setReg hb'V)
    have hidx0 : (Imp.assign rIdx (.const 0)).ExecInV st1 (st1.setReg rIdx 0) 2 V M :=
      ⟨2, le_rfl, by simpa [RExpr.eval, RExpr.steps] using
        Imp.ExecV.assign (dst := rIdx) (e := .const 0) hbd_st1 (by simp [RExpr.maxVal])⟩
    let st2 := st1.setReg rIdx 0
    have hbd_st2 : st2.ValBounded V M := hbd_st1.setReg (Nat.zero_le V)
    -- Loop invariant by induction on remaining count `rem` AND bounded by `st.inp.length`!
    let loop := Imp.whileNz (.mul (.lt (.reg rIdx) (.reg rLen)) (.reg rOk)) (impSeq [
      impReadBinNat rVal rPow rC rB rOk,
      .ifNz (.reg rOk)
        (impSeq [.store (.reg rIdx) (.reg rVal), .assign rIdx (.add (.reg rIdx) (.const 1))])
        .skip
    ])
    have hloop : ∀ (rem : ℕ) (st : ImpState),
        st.ValBounded V M → st.regs rOk = 1 → st.regs rLen = n → st.regs rIdx + rem = n →
        st.regs rIdx + st.inp.length ≤ s.inp.length →
        ∃ st' : ImpState,
          st'.out = st.out ∧ st'.ValBounded V M ∧ st'.regs rLen = n ∧
          (∀ r, r ≠ rLen → r ≠ rOk → r ≠ rIdx → r ≠ rVal → r ≠ rPow → r ≠ rC → r ≠ rB → st'.regs r = st.regs r) ∧
          loop.ExecInV st st' ((st.inp.length + 1) * (30 * (s.inp.length + 1) + 40) + 10) V M ∧
          match decNatListAux rem st.inp with
          | some (vs, rest) =>
            st'.regs rOk = 1 ∧ st'.inp = rest ∧
            (∀ j (hj : j < vs.length), memRead st'.mem (st.regs rIdx + j) = vs[j]) ∧
            (∀ j, j < st.regs rIdx ∨ st.regs rIdx + vs.length ≤ j → memRead st'.mem j = memRead st.mem j)
          | none =>
            st'.regs rOk = 0 := by
      intro rem
      induction rem with
      | zero =>
        intro st hbd hok1 hlen hidx hlen_bd
        simp only [decNatListAux]
        have hidx_eq : st.regs rIdx = n := by omega
        have hnV : n ≤ V := hlen ▸ hbd.1 rLen
        have hexit : loop.ExecInV st st 8 V M :=
          ⟨_, by simp [RExpr.steps], Imp.ExecV.whileNz_false hbd (by
            simp only [RExpr.maxVal, RExpr.eval, hidx_eq, hlen, hok1, lt_irrefl, ↓reduceIte, mul_one, mul_zero, max_le_iff]
            exact ⟨⟨⟨⟨hnV, hnV⟩, by omega⟩, by omega⟩, by omega⟩)
            (by simp [RExpr.eval, hidx_eq, hlen, hok1])⟩
        exact ⟨st, rfl, hbd, hlen, fun _ _ _ _ _ _ _ _ => rfl, hexit.mono (by omega) le_rfl le_rfl,
          hok1, rfl, (fun _ hj => nomatch hj), fun _ _ => rfl⟩
      | succ rem ih =>
        intro st hbd hok1 hlen hidx hlen_bd
        have hlt_rn : st.regs rIdx < st.regs rLen := by omega
        have hpow_bd : 2 ^ (st.inp.length + 1) + 2 ≤ V := by
          have : 2 ^ (st.inp.length + 1) ≤ 2 ^ (s.inp.length + 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hrb_step := impReadBinNat_execInV hVP hVC hVB hOV.symm hPC hPB hOP.symm hCB hOC.symm hOB.symm hbd hpow_bd
        simp only [decNatListAux]
        cases hdb : decBinNat st.inp with
        | none =>
          rw [hdb] at hrb_step
          rcases hrb_step with ⟨v', p'', b'', hv'V, hp''V, hb''V, hrun_b⟩
          let stA : ImpState :=
            { (((((st.setReg rVal v').setReg rPow p'').setReg rC 0).setReg rB b'').setReg rOk 0) with inp := [] }
          have hbdA : stA.ValBounded V M :=
            ((((hbd.setReg hv'V).setReg hp''V).setReg (Nat.zero_le V)).setReg hb''V).setReg (Nat.zero_le V)
          have hokA : stA.regs rOk = 0 := by simp [stA, ImpState.setReg]
          have hifA : (Imp.ifNz (.reg rOk)
              (impSeq [.store (.reg rIdx) (.reg rVal), .assign rIdx (.add (.reg rIdx) (.const 1))]) .skip).ExecInV
              stA stA 4 V M :=
            ⟨_, by simp [RExpr.steps], Imp.ExecV.ifNz_false hbdA (by simp [RExpr.maxVal, hokA])
              (by simp [RExpr.eval, hokA]) (.skip hbdA)⟩
          have hbodyA := hrun_b.seq (hifA.seq (impSeq_nil_execInV hbdA le_rfl))
          rcases hbodyA with ⟨kb, hkb, hxb⟩
          rcases hloop_body_ok0 stA hbdA hokA with ⟨kt, hkt, hxt⟩
          refine ⟨stA, rfl, hbdA, by simp [stA, ImpState.setReg, Function.update_of_ne, hLO, hLB, hLC, hLP, hLV, hlen],
            fun r h1' h2' h3' h4' h5' h6' h7' => by simp [stA, ImpState.setReg, Function.update_of_ne, h2', h4', h5', h6', h7'],
            ⟨_, ?_, Imp.ExecV.whileNz_true hbd (by
              simp only [RExpr.maxVal, RExpr.eval, hok1, hlt_rn, ↓reduceIte, mul_one, max_le_iff]
              exact ⟨⟨⟨⟨hbd.1 rIdx, hbd.1 rLen⟩, by omega⟩, by omega⟩, by omega⟩)
              (by simp [RExpr.eval, hok1, hlt_rn]) hxb hxt⟩, hokA⟩
          simp only [RExpr.steps]
          have : st.inp.length ≤ s.inp.length := by omega
          nlinarith
        | some p1 =>
          rcases p1 with ⟨v, s2⟩
          rw [hdb] at hrb_step
          rcases hrb_step with ⟨hv_lt, hs2_lt, p'', b'', hp''_le, hb''V, hrun_b⟩
          let stA : ImpState :=
            { ((((st.setReg rVal v).setReg rPow p'').setReg rC 1).setReg rB b'') with inp := s2 }
          have hbdA : stA.ValBounded V M :=
            (((hbd.setReg (by omega)).setReg (by omega)).setReg (by omega)).setReg hb''V
          have hokA : stA.regs rOk = 1 := by
            simp [stA, ImpState.setReg, Function.update_of_ne, hOB, hOC, hOP, hOV, hok1]
          have hidxA : stA.regs rIdx = st.regs rIdx := by
            simp [stA, ImpState.setReg, Function.update_of_ne, hIB, hIC, hIP, hIV]
          have hvalA : stA.regs rVal = v := by
            simp [stA, ImpState.setReg, Function.update_of_ne, hVB, hVC, hVP]
          have hlenA : stA.regs rLen = n := by
            simp [stA, ImpState.setReg, Function.update_of_ne, hLB, hLC, hLP, hLV, hlen]
          have hidx_leM : st.regs rIdx < M := by omega
          have hstore : (Imp.store (.reg rIdx) (.reg rVal)).ExecInV stA
              { stA with mem := memWrite stA.mem (st.regs rIdx) v } 4 V M := by
            refine ⟨3, by omega, ?_⟩
            have h := Imp.ExecV.store (a := .reg rIdx) (v := .reg rVal) hbdA
              (by simp only [RExpr.maxVal, hidxA]; exact hbd.1 rIdx)
              (by simp only [RExpr.maxVal, hvalA]; omega)
              (by simp only [RExpr.eval, hidxA]; omega)
            simpa [RExpr.eval, RExpr.steps, hidxA, hvalA] using h
          let stB : ImpState := { stA with mem := memWrite stA.mem (st.regs rIdx) v }
          have hbdB : stB.ValBounded V M := hbdA.setMem (by omega) (by omega)
          have hinc : (Imp.assign rIdx (.add (.reg rIdx) (.const 1))).ExecInV stB
              (stB.setReg rIdx (st.regs rIdx + 1)) 4 V M := by
            refine ⟨4, le_rfl, ?_⟩
            have h := Imp.ExecV.assign (dst := rIdx) (e := .add (.reg rIdx) (.const 1)) hbdB
              (by simp only [RExpr.maxVal, RExpr.eval, stB, hidxA, max_le_iff]; omega)
            simpa [RExpr.eval, RExpr.steps, stB, hidxA] using h
          let stC := stB.setReg rIdx (st.regs rIdx + 1)
          have hbdC : stC.ValBounded V M := hbdB.setReg (by omega)
          have hif_inner := hstore.seq (hinc.seq (impSeq_nil_execInV hbdC le_rfl))
          rcases hif_inner with ⟨ki, hki, hxi⟩
          have hifA : (Imp.ifNz (.reg rOk)
              (impSeq [.store (.reg rIdx) (.reg rVal), .assign rIdx (.add (.reg rIdx) (.const 1))]) .skip).ExecInV
              stA stC 12 V M :=
            ⟨_, by simp [RExpr.steps]; omega, Imp.ExecV.ifNz_true hbdA (by simp [RExpr.maxVal, hokA]; omega)
              (by simp [RExpr.eval, hokA]) hxi⟩
          rcases hrun_b.seq (hifA.seq (impSeq_nil_execInV hbdC le_rfl)) with ⟨kb, hkb, hxb⟩
          have hrec := ih stC hbdC
            (by simp [stC, stB, ImpState.setReg, Function.update_of_ne hOI, hokA])
            (by simp [stC, stB, ImpState.setReg, Function.update_of_ne hLI, hlenA])
            (by simp [stC, stB, ImpState.setReg]; omega)
            (by simp only [stC, stB, stA, ImpState.setReg, Function.update_self]; omega)
          rcases hrec with ⟨st', hout', hbd', hlen', hregs', ⟨kt, hkt, hxt⟩, hmatch⟩
          have hsteps_bd : 1 + (RExpr.mul (.lt (.reg rIdx) (.reg rLen)) (.reg rOk)).steps + kb + kt ≤
              (st.inp.length + 1) * (30 * (s.inp.length + 1) + 40) + 10 := by
            simp only [RExpr.steps]
            have hstC_inp : stC.inp.length = s2.length := rfl
            rw [hstC_inp] at hkt
            have h1' : s2.length + 1 ≤ st.inp.length := hs2_lt
            have h2' : st.inp.length ≤ s.inp.length := by omega
            nlinarith
          have hfull : loop.ExecInV st st' ((st.inp.length + 1) * (30 * (s.inp.length + 1) + 40) + 10) V M :=
            ⟨_, hsteps_bd, Imp.ExecV.whileNz_true hbd (by
              simp only [RExpr.maxVal, RExpr.eval, hok1, hlt_rn, ↓reduceIte, mul_one, max_le_iff]
              exact ⟨⟨⟨⟨hbd.1 rIdx, hbd.1 rLen⟩, by omega⟩, by omega⟩, by omega⟩)
              (by simp [RExpr.eval, hok1, hlt_rn]) hxb hxt⟩
          have hregs_fin : ∀ r, r ≠ rLen → r ≠ rOk → r ≠ rIdx → r ≠ rVal → r ≠ rPow → r ≠ rC → r ≠ rB →
              st'.regs r = st.regs r := by
            intro r h1' h2' h3' h4' h5' h6' h7'
            rw [hregs' r h1' h2' h3' h4' h5' h6' h7']
            simp [stC, stB, stA, ImpState.setReg, Function.update_of_ne, h3', h4', h5', h6', h7']
          cases hd2 : decNatListAux rem s2 with
          | none =>
            simp only [stC, stB, stA, ImpState.setReg] at hmatch
            dsimp only
            rw [hd2] at hmatch ⊢
            dsimp only at hmatch ⊢
            exact ⟨st', hout', hbd', hlen', hregs_fin, hfull, hmatch⟩
          | some p2 =>
            rcases p2 with ⟨vs, rest⟩
            simp only [stC, stB, stA, ImpState.setReg, Function.update_self] at hmatch
            dsimp only
            rw [hd2] at hmatch ⊢
            dsimp only at hmatch ⊢
            rcases hmatch with ⟨hok', hinp', hmem_vs, hmem_out⟩
            refine ⟨st', hout', hbd', hlen', hregs_fin, hfull, hok', hinp', ?_, ?_⟩
            · intro j hj
              cases j with
              | zero =>
                simp only [Nat.add_zero, List.getElem_cons_zero]
                rw [hmem_out (st.regs rIdx) (Or.inl (by omega))]
                exact memRead_memWrite_self st.mem (st.regs rIdx) v
              | succ j =>
                have hj' : j < vs.length := by simpa using hj
                simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmem_vs j hj'
            · intro j hj
              rw [hmem_out j (by simp only [List.length_cons] at hj; omega)]
              exact memRead_memWrite_ne st.mem (by simp only [List.length_cons] at hj; omega) v
    have hrun_loop := hloop n st2 hbd_st2
      (by simp [st2, st1, ImpState.setReg, Function.update_of_ne, hOI, hOB, hOC, hOP, hLO.symm])
      (by simp [st2, st1, ImpState.setReg, Function.update_of_ne, hLI, hLB, hLC, hLP])
      (by simp [st2, ImpState.setReg])
      (by simp only [st2, st1, ImpState.setReg, Function.update_self, Nat.zero_add]; omega)
    rcases hrun_loop with ⟨st3, hout3, hbd3, hlen3, hregs3, hloop_exec, hmatch3⟩
    have hst2_inp : st2.inp.length = s1.length := rfl
    rw [hst2_inp] at hloop_exec
    have hregs3_s : ∀ r, r ≠ rLen → r ≠ rOk → r ≠ rIdx → r ≠ rVal → r ≠ rPow → r ≠ rC → r ≠ rB →
        st3.regs r = s.regs r := by
      intro r h1' h2' h3' h4' h5' h6' h7'
      rw [hregs3 r h1' h2' h3' h4' h5' h6' h7']
      simp [st2, st1, ImpState.setReg, Function.update_of_ne, h1', h2', h3', h5', h6', h7']
    have hmem_st2 : st2.mem = s.mem := rfl
    cases hd1 : decNatListAux n s1 with
    | none =>
      simp only [st2, st1, ImpState.setReg] at hmatch3
      rw [hd1] at hmatch3
      dsimp only at hmatch3
      refine ⟨st3, hout3, hbd3, hregs3_s, ?_, hmatch3⟩
      exact (h1.seq (hrun0.seq (hidx0.seq (hloop_exec.seq ((hpost_ok0 st3 hbd3 hmatch3).seq
        (impSeq_nil_execInV hbd3 le_rfl)))))).mono (by nlinarith) le_rfl le_rfl
    | some p2 =>
      rcases p2 with ⟨vs, rest⟩
      simp only [st2, st1, ImpState.setReg, Function.update_self, Nat.zero_add] at hmatch3
      rw [hd1] at hmatch3
      dsimp only at hmatch3
      rcases hmatch3 with ⟨hok3, hinp3, hmem3, hmem3_out⟩
      obtain ⟨hvs_len, hrest_len, hvs_lt⟩ := decNatListAux_bounds hd1
      cases rest with
      | nil =>
        -- Check inp empty: readInp rC gives 0, so rOk stays 1!
        have hrd_eof : (Imp.readInp rC).ExecInV st3 (st3.setReg rC 0) 1 V M := by
          refine ⟨1, le_rfl, ?_⟩
          have h := Imp.ExecV.readInp_nil (dst := rC) hbd3 hinp3 h2V
          have hst3_eq : ({ st3.setReg rC 0 with inp := [] } : ImpState) = st3.setReg rC 0 := by
            cases st3; simp only [ImpState.setReg] at hinp3 ⊢; subst hinp3; rfl
          rwa [hst3_eq] at h
        have hbd4 : (st3.setReg rC 0).ValBounded V M := hbd3.setReg (Nat.zero_le V)
        have hif_c : (Imp.ifNz (.reg rC) (.assign rOk (.const 0)) .skip).ExecInV
            (st3.setReg rC 0) (st3.setReg rC 0) 4 V M :=
          ⟨_, by simp [RExpr.steps], Imp.ExecV.ifNz_false hbd4 (by simp [RExpr.maxVal, ImpState.setReg])
            (by simp [RExpr.eval, ImpState.setReg]) (.skip hbd4)⟩
        rcases hrd_eof.seq (hif_c.seq (impSeq_nil_execInV hbd4 le_rfl)) with ⟨kp, hkp, hxp⟩
        have hpost : (Imp.ifNz (.reg rOk)
            (impSeq [.readInp rC, .ifNz (.reg rC) (.assign rOk (.const 0)) .skip]) .skip).ExecInV
            st3 (st3.setReg rC 0) 10 V M :=
          ⟨_, by simp [RExpr.steps]; omega, Imp.ExecV.ifNz_true hbd3 (by simp [RExpr.maxVal, hok3]; omega)
            (by simp [RExpr.eval, hok3]) hxp⟩
        refine ⟨st3.setReg rC 0, hout3, hbd4,
          fun r h1' h2' h3' h4' h5' h6' h7' => by
            simp only [ImpState.setReg, Function.update_of_ne h6']; exact hregs3_s r h1' h2' h3' h4' h5' h6' h7',
          (h1.seq (hrun0.seq (hidx0.seq (hloop_exec.seq (hpost.seq (impSeq_nil_execInV hbd4 le_rfl)))))).mono
            (by nlinarith) le_rfl le_rfl,
          by simp [ImpState.setReg, Function.update_of_ne hOC, hok3],
          by simp [ImpState.setReg, Function.update_of_ne hLC, hlen3, hvs_len],
          by omega,
          fun x hx => lt_of_lt_of_le (hvs_lt x hx) (Nat.pow_le_pow_right (by decide) (le_of_lt hs1_lt)),
          fun j hj => hmem3 j hj,
          fun j hj => hmem3_out j (Or.inr hj)⟩
      | cons b_extra rest' =>
        -- Non-empty trailing bits: readInp rC gives 1 or 2 (nonzero!), so rOk becomes 0!
        let cv := if b_extra then 2 else 1
        have hrd_ne : (Imp.readInp rC).ExecInV st3 { st3.setReg rC cv with inp := rest' } 1 V M := by
          refine ⟨1, le_rfl, ?_⟩
          have h := Imp.ExecV.readInp_cons (dst := rC) (b := b_extra) (rest := rest') hbd3 hinp3 (by omega)
          cases b_extra <;> simpa [cv] using h
        let st4 : ImpState := { st3.setReg rC cv with inp := rest' }
        have hbd4 : st4.ValBounded V M := hbd3.setReg (by cases b_extra <;> simp [cv] <;> omega)
        have hcv_nz : cv ≠ 0 := by cases b_extra <;> simp [cv]
        have hok_zero : (Imp.assign rOk (.const 0)).ExecV st4 (st4.setReg rOk 0) 2 V M := by
          simpa [RExpr.eval, RExpr.steps] using Imp.ExecV.assign (dst := rOk) (e := .const 0) hbd4 (by simp [RExpr.maxVal])
        have hif_c : (Imp.ifNz (.reg rC) (.assign rOk (.const 0)) .skip).ExecInV st4 (st4.setReg rOk 0) 5 V M :=
          ⟨_, by simp [RExpr.steps], Imp.ExecV.ifNz_true hbd4
            (by simp [RExpr.maxVal, st4, ImpState.setReg]; cases b_extra <;> simp [cv] <;> omega)
            (by simp [RExpr.eval, st4, ImpState.setReg, hcv_nz]) hok_zero⟩
        have hbd5 : (st4.setReg rOk 0).ValBounded V M := hbd4.setReg (Nat.zero_le V)
        rcases hrd_ne.seq (hif_c.seq (impSeq_nil_execInV hbd5 le_rfl)) with ⟨kp, hkp, hxp⟩
        have hpost : (Imp.ifNz (.reg rOk)
            (impSeq [.readInp rC, .ifNz (.reg rC) (.assign rOk (.const 0)) .skip]) .skip).ExecInV
            st3 (st4.setReg rOk 0) 10 V M :=
          ⟨_, by simp [RExpr.steps]; omega, Imp.ExecV.ifNz_true hbd3 (by simp [RExpr.maxVal, hok3]; omega)
            (by simp [RExpr.eval, hok3]) hxp⟩
        refine ⟨st4.setReg rOk 0, hout3, hbd5,
          fun r h1' h2' h3' h4' h5' h6' h7' => by
            simp only [st4, ImpState.setReg, Function.update_of_ne h2', Function.update_of_ne h6']
            exact hregs3_s r h1' h2' h3' h4' h5' h6' h7',
          (h1.seq (hrun0.seq (hidx0.seq (hloop_exec.seq (hpost.seq (impSeq_nil_execInV hbd5 le_rfl)))))).mono
            (by nlinarith) le_rfl le_rfl,
          by simp [ImpState.setReg]⟩

/-- Lift a pure `List ℕ → List ℕ` transformation to `Str → Str` via `decNatList` / `encNatList`. -/
def liftNatListFn (f : List ℕ → List ℕ) (s : Str) : Str :=
  match decNatList s with
  | some xs => encNatList (f xs)
  | none => []

/-- Master wrapper turning ANY memory-to-memory `Imp` program `body` into a `PolyTimeComputable`
    proof for `liftNatListFn f`!
    Convention: `impReadNatList` places `xs` in `mem[0..xs.length-1]` and `xs.length` in `reg 0`.
    If `decNatList s = some xs`, `body` writes `f xs` to `mem[outBase .. outBase + (f xs).length - 1]`,
    putting `outBase` in `reg 13` and `(f xs).length` in `reg 14` (all other regs arbitrary). -/
theorem impNatListStage_polyTimeComputable (f : List ℕ → List ℕ) (body : Imp)
    (hdok : body.depthOk) (pSteps pBits pMem : Polynomial ℕ) (valBound : ℕ → ℕ)
    (hV_ge : ∀ L, 2 ^ (L + 1) + 2 ≤ valBound L)
    (hM_ge : ∀ L, L ≤ pMem.eval L)
    (hbits : ∀ L v, v ≤ valBound L → (bitsOfNat v).length ≤ pBits.eval L)
    (hbody : ∀ (L : ℕ) (xs : List ℕ) (st : ImpState),
      xs.length ≤ L → (∀ x ∈ xs, x < 2 ^ L) →
      st.regs 0 = xs.length → st.regs 1 = 1 → st.out = [] →
      (∀ j (hj : j < xs.length), memRead st.mem j = xs[j]) →
      st.ValBounded (valBound L) (pMem.eval L) →
      ∃ st' : ImpState, ∃ B : ℕ,
        st'.out = [] ∧ st'.ValBounded (valBound L) (pMem.eval L) ∧
        st'.regs 13 = B ∧ st'.regs 14 = (f xs).length ∧
        B + (f xs).length ≤ valBound L ∧ B + (f xs).length ≤ pMem.eval L ∧
        (f xs).length ≤ pSteps.eval L ∧
        (∀ j (hj : j < (f xs).length), memRead st'.mem (B + j) = (f xs)[j]) ∧
        body.ExecInV st st' (pSteps.eval L) (valBound L) (pMem.eval L)) :
    PolyTimeComputable (liftNatListFn f) := by
  -- Registers for impReadNatList: rLen=0, rOk=1, rIdx=2, rVal=3, rPow=4, rC=5, rB=6
  -- Registers for impWriteNatList: rBase=13, rLen=14, rIdx=2, rVal=3, rTmp=4
  let prog : Imp := impSeq [
    impReadNatList 0 1 2 3 4 5 6,
    .ifNz (.reg 1) (impSeq [
      body,
      impWriteNatList 13 14 2 3 4
    ]) .skip
  ]
  have hprog_dok : prog.depthOk := by
    refine ⟨impReadNatList_depthOk .., ?_, trivial⟩
    refine ⟨by simp [RExpr.depth], ⟨hdok, impWriteNatList_depthOk .., trivial⟩, trivial⟩
  let pTotal : Polynomial ℕ :=
    Polynomial.C 70 * (Polynomial.X + 1) ^ 2 + Polynomial.C 120 +
      pSteps + (pSteps + 1) * (Polynomial.C 15 * pBits + Polynomial.C 30) + Polynomial.C 40
  refine Imp.polyTimeComputable_bits prog hprog_dok (liftNatListFn f) pTotal pBits pMem valBound hbits ?_
  intro s
  set L := s.length
  have hinit_bd : (ImpState.init s).ValBounded (valBound L) (pMem.eval L) :=
    ImpState.init_valBounded s (valBound L) (pMem.eval L)
  have hrd := impReadNatList_execInV
    (rLen := 0) (rOk := 1) (rIdx := 2) (rVal := 3) (rPow := 4) (rC := 5) (rB := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    hinit_bd (hV_ge L) (hM_ge L)
  rcases hrd with ⟨s1, hout1, hbd1, _, hrun1, hmatch1⟩
  have hout1' : s1.out = [] := hout1
  unfold liftNatListFn
  cases hdec : decNatList s with
  | none =>
    simp only [ImpState.init, hdec] at hmatch1
    have hif : (Imp.ifNz (.reg 1) (impSeq [body, impWriteNatList 13 14 2 3 4]) .skip).ExecInV
        s1 s1 4 (valBound L) (pMem.eval L) :=
      ⟨_, by simp [RExpr.steps], Imp.ExecV.ifNz_false hbd1 (by simp [RExpr.maxVal, hmatch1])
        (by simp [RExpr.eval, hmatch1]) (.skip hbd1)⟩
    refine ⟨s1, hout1', (hrun1.seq (hif.seq (impSeq_nil_execInV hbd1 le_rfl))).mono ?_ le_rfl le_rfl⟩
    simp only [pTotal, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, ImpState.init, L]
    omega
  | some xs =>
    simp only [ImpState.init, hdec] at hmatch1
    rcases hmatch1 with ⟨hok1, hlen1, hxs_len, hxs_lt, hmem1, _⟩
    obtain ⟨s2, B, hout2, hbd2, hB, hfLen, hBV, hBM, hfLen_steps, hmem2, hrun_body⟩ :=
      hbody L xs s1 hxs_len hxs_lt hlen1 hok1 hout1' hmem1 hbd1
    have h2V : 2 ≤ valBound L := by
      have := hV_ge L
      have := Nat.one_le_pow (L + 1) 2 (by decide)
      omega
    obtain ⟨val', hval'V, hrun_wr⟩ := impWriteNatList_execInV
      (rBase := 13) (rLen := 14) (rIdx := 2) (rVal := 3) (rTmp := 4)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      hbd2 h2V hB hfLen hmem2 hBV hBM
    let s3 : ImpState :=
      { ((s2.setReg 2 (f xs).length).setReg 3 val').setReg 4 0 with out := s2.out ++ encNatList (f xs) }
    have hbd3 : s3.ValBounded (valBound L) (pMem.eval L) :=
      ((hbd2.setReg (by omega)).setReg hval'V).setReg (Nat.zero_le _)
    have hinner := hrun_body.seq (hrun_wr.seq (impSeq_nil_execInV hbd3 le_rfl))
    rcases hinner with ⟨ki, hki, hxi⟩
    have hif : (Imp.ifNz (.reg 1) (impSeq [body, impWriteNatList 13 14 2 3 4]) .skip).ExecInV
        s1 s3 (ki + 5) (valBound L) (pMem.eval L) :=
      ⟨_, by simp [RExpr.steps]; omega, Imp.ExecV.ifNz_true hbd1
        (by simp [RExpr.maxVal, hok1]; omega) (by simp [RExpr.eval, hok1]) hxi⟩
    have hbitsV : (bitsOfNat (valBound L)).length ≤ pBits.eval L := hbits L (valBound L) le_rfl
    refine ⟨s3, by simp [s3, hout2], (hrun1.seq (hif.seq (impSeq_nil_execInV hbd3 le_rfl))).mono ?_ le_rfl le_rfl⟩
    simp only [pTotal, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, ImpState.init]
    have hmul : ((f xs).length + 1) * (15 * (bitsOfNat (valBound L)).length + 30) ≤
        (pSteps.eval L + 1) * (15 * pBits.eval L + 30) :=
      Nat.mul_le_mul (by omega) (by omega)
    dsimp only [L] at hmul hki hbitsV ⊢
    omega

/-! ### Bounded-Loop Total Imperative DSL (`BImp`) with Automatic `Imp.ExecInV` Soundness -/

/-- Total, bounded-loop imperative language compiling directly to `Imp`.
    Every `BImp` program has a total, deterministic evaluator `BImp.exec` and an automatic
    `Imp.ExecInV` soundness theorem (`BImp.toImp_execInV`), eliminating low-level `ExecV`
    proof boilerplate across all reduction stages! -/
inductive BImp where
  | skip
  | seq (p q : BImp)
  | assign (dst : Fin 16) (e : RExpr)
  | store (addr val : RExpr)
  | ifNz (cond : RExpr) (thn els : BImp)
  | sqrt (x lo hi mid : Fin 16)
  | writeUnary (src cnt : Fin 16)
  | forLoop (i limReg : Fin 16) (lim : RExpr) (body : BImp)

/-- Sequence a list of `BImp` statements. -/
def bSeq : List BImp → BImp
  | [] => .skip
  | p :: ps => .seq p (bSeq ps)

/-- Syntactic check: does `P` ever write to register `r`? -/
def BImp.writesReg (r : Fin 16) : BImp → Bool
  | .skip => false
  | .seq p q => p.writesReg r || q.writesReg r
  | .assign dst _ => dst == r
  | .store _ _ => false
  | .ifNz _ t e => t.writesReg r || e.writesReg r
  | .sqrt _ lo hi mid => lo == r || hi == r || mid == r
  | .writeUnary _ cnt => cnt == r
  | .forLoop i limReg _ body => i == r || limReg == r || body.writesReg r

/-- Decidable syntactic well-formedness check for `BImp` (discharged by `by decide`!). -/
def BImp.ok : BImp → Bool
  | .skip => true
  | .seq p q => p.ok && q.ok
  | .assign _ e => decide (e.depth ≤ 8)
  | .store a v => decide (a.depth ≤ 8 ∧ v.depth ≤ 7)
  | .ifNz c t e => decide (c.depth ≤ 8) && t.ok && e.ok
  | .sqrt x lo hi mid =>
      x != lo && x != hi && x != mid && lo != hi && lo != mid && hi != mid
  | .writeUnary src cnt => cnt != src
  | .forLoop i limReg lim body =>
      i != limReg && decide (lim.depth ≤ 8) && !body.writesReg i && !body.writesReg limReg && body.ok

/-- Compile `BImp` to `Imp`. -/
def BImp.toImp : BImp → Imp
  | .skip => .skip
  | .seq p q => .seq p.toImp q.toImp
  | .assign dst e => .assign dst e
  | .store a v => .store a v
  | .ifNz c t e => .ifNz c t.toImp e.toImp
  | .sqrt x lo hi mid => impSeq [impSqrt x lo hi mid, .assign hi (.const 0), .assign mid (.const 0)]
  | .writeUnary src cnt => impWriteUnaryNat src cnt
  | .forLoop i limReg lim body => .seq (.assign limReg lim) (impFor i (.reg limReg) body.toImp)

lemma BImp.toImp_depthOk : ∀ (P : BImp), P.ok = true → P.toImp.depthOk
  | .skip, _ => trivial
  | .seq p q, h => by
      simp only [BImp.ok, Bool.and_eq_true] at h
      exact ⟨p.toImp_depthOk h.1, q.toImp_depthOk h.2⟩
  | .assign _ e, h => by simpa [BImp.ok, BImp.toImp, Imp.depthOk] using h
  | .store a v, h => by simpa [BImp.ok, BImp.toImp, Imp.depthOk] using h
  | .ifNz c t e, h => by
      simp only [BImp.ok, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, t.toImp_depthOk h.1.2, e.toImp_depthOk h.2⟩
  | .sqrt x lo hi mid, _ => by
      refine ⟨impSqrt_depthOk x lo hi mid, ?_, ?_, trivial⟩ <;> simp [Imp.depthOk, RExpr.depth]
  | .writeUnary src cnt, _ => impWriteUnaryNat_depthOk src cnt
  | .forLoop i limReg lim body, h => by
      simp only [BImp.ok, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1.1.2, impFor_depthOk i (.reg limReg) body.toImp (by simp [RExpr.depth]) (body.toImp_depthOk h.2)⟩

/-- Helper executing a counted loop `k` times starting at index `j`. -/
def forLoopExec (i : Fin 16) (f : ImpState → ImpState) : ℕ → ℕ → ImpState → ImpState
  | 0, _, st => st
  | k + 1, j, st => forLoopExec i f k (j + 1) ((f st).setReg i (j + 1))

lemma forLoopExec_add (i : Fin 16) (f : ImpState → ImpState) (a b j : ℕ) (st : ImpState) :
    forLoopExec i f (a + b) j st = forLoopExec i f b (j + a) (forLoopExec i f a j st) := by
  induction a generalizing j st with
  | zero => simp [forLoopExec]
  | succ a ih =>
    rw [Nat.succ_add, forLoopExec, forLoopExec, ih (j + 1)]
    congr 1; omega

/-- Total deterministic denotational semantics of `BImp`. -/
def BImp.exec : BImp → ImpState → ImpState
  | .skip, s => s
  | .seq p q, s => q.exec (p.exec s)
  | .assign dst e, s => s.setReg dst (e.eval s.regs s.mem)
  | .store a v, s => { s with mem := memWrite s.mem (a.eval s.regs s.mem) (v.eval s.regs s.mem) }
  | .ifNz c t e, s => if c.eval s.regs s.mem ≠ 0 then t.exec s else e.exec s
  | .sqrt x lo hi mid, s => ((s.setReg lo (Nat.sqrt (s.regs x))).setReg hi 0).setReg mid 0
  | .writeUnary src cnt, s => { s.setReg cnt (s.regs src) with out := s.out ++ encNat (s.regs src) }
  | .forLoop i limReg lim body, s =>
      let N := lim.eval s.regs s.mem
      forLoopExec i body.exec N 0 ((s.setReg limReg N).setReg i 0)

lemma BImp.writesReg_false_eq : ∀ (P : BImp) (r : Fin 16), P.writesReg r = false →
    ∀ s : ImpState, (P.exec s).regs r = s.regs r
  | .skip, _, _, _ => rfl
  | .seq p q, r, h, s => by
      simp only [BImp.writesReg, Bool.or_eq_false_iff] at h
      rw [BImp.exec, q.writesReg_false_eq r h.2, p.writesReg_false_eq r h.1]
  | .assign dst e, r, h, s => by
      have hne : r ≠ dst := by simp only [BImp.writesReg, beq_eq_false_iff_ne] at h; exact h.symm
      simp [BImp.exec, ImpState.setReg, Function.update_of_ne hne]
  | .store _ _, _, _, _ => rfl
  | .ifNz c t e, r, h, s => by
      simp only [BImp.writesReg, Bool.or_eq_false_iff] at h
      dsimp only [BImp.exec]; split_ifs
      · exact t.writesReg_false_eq r h.1 s
      · exact e.writesReg_false_eq r h.2 s
  | .sqrt _ lo hi mid, r, h, s => by
      simp only [BImp.writesReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      simp [BImp.exec, ImpState.setReg, Function.update_of_ne h.1.1.symm,
        Function.update_of_ne h.1.2.symm, Function.update_of_ne h.2.symm]
  | .writeUnary _ cnt, r, h, s => by
      have hne : r ≠ cnt := by simp only [BImp.writesReg, beq_eq_false_iff_ne] at h; exact h.symm
      simp [BImp.exec, ImpState.setReg, Function.update_of_ne hne]
  | .forLoop i limReg lim body, r, h, s => by
      simp only [BImp.writesReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      have hloop : ∀ k j st, (forLoopExec i body.exec k j st).regs r = st.regs r := by
        intro k
        induction k with
        | zero => intro _ _; rfl
        | succ k ih =>
          intro j st
          rw [forLoopExec, ih]
          simp [ImpState.setReg, Function.update_of_ne h.1.1.symm, body.writesReg_false_eq r h.2]
      dsimp only [BImp.exec]
      rw [hloop]
      simp [ImpState.setReg, Function.update_of_ne h.1.1.symm, Function.update_of_ne h.1.2.symm]

/-- Loop helper returning `(maxPerIterStep, maxVal, maxMem)` over `k` iterations. -/
def forLoopBounds (i : Fin 16) (exec : ImpState → ImpState) (metrics : ImpState → ℕ × ℕ × ℕ) :
    ℕ → ℕ → ImpState → ℕ × ℕ × ℕ
  | 0, _, _ => (0, 0, 0)
  | k + 1, j, st =>
      let (s1, v1, m1) := metrics st
      let (s2, v2, m2) := forLoopBounds i exec metrics k (j + 1) ((exec st).setReg i (j + 1))
      (max s1 s2, max v1 v2, max m1 m2)

/-- Exact resource bounds `(steps, maxVal, maxMem)` for any `BImp` program on input state `s`. -/
def BImp.metrics : BImp → ImpState → ℕ × ℕ × ℕ
  | .skip, _ => (1, 0, 0)
  | .seq p q, s =>
      let (sp, vp, mp) := p.metrics s
      let (sq, vq, mq) := q.metrics (p.exec s)
      (sp + sq, max vp vq, max mp mq)
  | .assign _ e, s => (e.steps + 1, e.maxVal s.regs s.mem, 0)
  | .store a v, s =>
      (a.steps + v.steps + 1, max (a.maxVal s.regs s.mem) (v.maxVal s.regs s.mem), a.eval s.regs s.mem + 1)
  | .ifNz c t e, s =>
      let (sb, vb, mb) := if c.eval s.regs s.mem ≠ 0 then t.metrics s else e.metrics s
      (c.steps + sb + 1, max (c.maxVal s.regs s.mem) vb, mb)
  | .sqrt x _ _ _, s =>
      (40 * (Nat.log 2 (s.regs x + 1) + 2) + 5, (s.regs x + 1) ^ 2 + 2, 0)
  | .writeUnary src _, s => (10 * s.regs src + 8, 1, 0)
  | .forLoop i limReg lim body, s =>
      let N := lim.eval s.regs s.mem
      let (K, vL, mL) := forLoopBounds i body.exec body.metrics N 0 ((s.setReg limReg N).setReg i 0)
      (lim.steps + 1 + (2 + N * (K + 8) + 4), max (max (lim.maxVal s.regs s.mem) (N + 1)) vL, mL)

def BImp.steps (P : BImp) (s : ImpState) : ℕ := (P.metrics s).1
def BImp.maxVal (P : BImp) (s : ImpState) : ℕ := (P.metrics s).2.1
def BImp.maxMem (P : BImp) (s : ImpState) : ℕ := (P.metrics s).2.2

/-- **Automatic Soundness Theorem for `BImp`**:
    Every well-formed `BImp` program compiles to `Imp` and executes `P.exec s` within
    `(P.steps s, V, M)` whenever `P.maxVal s ≤ V` and `P.maxMem s ≤ M`! -/
theorem BImp.toImp_execInV : ∀ (P : BImp), P.ok = true → ∀ (s : ImpState) (V M : ℕ),
    s.ValBounded V M → 2 ≤ V → P.maxVal s ≤ V → P.maxMem s ≤ M →
    (P.exec s).ValBounded V M ∧ P.toImp.ExecInV s (P.exec s) (P.steps s) V M
  | .skip, _, s, V, M, hs, _, _, _ => ⟨hs, 1, le_rfl, .skip hs⟩
  | .seq p q, hok, s, V, M, hs, h2, hV, hM => by
      simp only [BImp.ok, Bool.and_eq_true] at hok
      simp only [BImp.maxVal, BImp.maxMem, BImp.steps, BImp.metrics, max_le_iff] at hV hM ⊢
      obtain ⟨hbd1, hex1⟩ := p.toImp_execInV hok.1 s V M hs h2 hV.1 hM.1
      obtain ⟨hbd2, hex2⟩ := q.toImp_execInV hok.2 (p.exec s) V M hbd1 h2 hV.2 hM.2
      exact ⟨hbd2, hex1.seq hex2⟩
  | .assign dst e, _, s, V, M, hs, _, hV, _ => by
      simp only [BImp.maxVal, BImp.steps, BImp.metrics] at hV ⊢
      have hev : e.eval s.regs s.mem ≤ V := le_trans (e.eval_le_maxVal s.regs s.mem) hV
      exact ⟨hs.setReg hev, e.steps + 1, le_rfl, .assign hs hV⟩
  | .store a v, _, s, V, M, hs, _, hV, hM => by
      simp only [BImp.maxVal, BImp.maxMem, BImp.steps, BImp.metrics, max_le_iff] at hV hM ⊢
      have hv : v.eval s.regs s.mem ≤ V := le_trans (v.eval_le_maxVal s.regs s.mem) hV.2
      exact ⟨hs.setMem (by omega) hv, a.steps + v.steps + 1, le_rfl, .store hs hV.1 hV.2 (by omega)⟩
  | .ifNz c t e, hok, s, V, M, hs, h2, hV, hM => by
      simp only [BImp.ok, Bool.and_eq_true] at hok
      simp only [BImp.maxVal, BImp.maxMem, BImp.steps, BImp.metrics, BImp.exec, max_le_iff] at hV hM ⊢
      split_ifs at hV hM ⊢ with hc
      · obtain ⟨hbd, k, hk, hx⟩ := t.toImp_execInV hok.1.2 s V M hs h2 hV.2 hM
        dsimp only [BImp.steps] at hk
        exact ⟨hbd, c.steps + k + 1, by omega, .ifNz_true hs hV.1 hc hx⟩
      · have hc0 : c.eval s.regs s.mem = 0 := not_not.mp hc
        obtain ⟨hbd, k, hk, hx⟩ := e.toImp_execInV hok.2 s V M hs h2 hV.2 hM
        dsimp only [BImp.steps] at hk
        exact ⟨hbd, c.steps + k + 1, by omega, .ifNz_false hs hV.1 hc0 hx⟩
  | .sqrt x lo hi mid, hok, s, V, M, hs, h2, hV, _ => by
      simp only [BImp.ok, Bool.and_eq_true, bne_iff_ne] at hok
      rcases hok with ⟨⟨⟨⟨⟨hxl, hxh⟩, hxm⟩, hlh⟩, hlm⟩, hhm⟩
      simp only [BImp.maxVal, BImp.steps, BImp.metrics] at hV ⊢
      obtain ⟨hi', mid', hhi'V, hmid'V, hsq⟩ := impSqrt_execInV hxl hxh hxm hlh hlm hhm hs hV
      have hsq_le : Nat.sqrt (s.regs x) ≤ V := le_trans (Nat.sqrt_le_self _) (hs.1 x)
      let st1 := ((s.setReg lo (Nat.sqrt (s.regs x))).setReg hi hi').setReg mid mid'
      have hbd1 : st1.ValBounded V M := ((hs.setReg hsq_le).setReg hhi'V).setReg hmid'V
      have h1 : (Imp.assign hi (.const 0)).ExecInV st1 (st1.setReg hi 0) 2 V M := by
        refine ⟨2, le_rfl, ?_⟩
        simpa [RExpr.eval, RExpr.steps] using Imp.ExecV.assign (dst := hi) (e := .const 0) hbd1 (by simp [RExpr.maxVal])
      have hbd2 : (st1.setReg hi 0).ValBounded V M := hbd1.setReg (Nat.zero_le V)
      have h2' : (Imp.assign mid (.const 0)).ExecInV (st1.setReg hi 0) ((st1.setReg hi 0).setReg mid 0) 2 V M := by
        refine ⟨2, le_rfl, ?_⟩
        simpa [RExpr.eval, RExpr.steps] using Imp.ExecV.assign (dst := mid) (e := .const 0) hbd2 (by simp [RExpr.maxVal])
      have hfin_eq : (st1.setReg hi 0).setReg mid 0 = ((s.setReg lo (Nat.sqrt (s.regs x))).setReg hi 0).setReg mid 0 := by
        cases s; simp only [st1, ImpState.setReg]; congr 1; funext j
        by_cases h1j : j = mid
        · subst h1j; simp
        · by_cases h2j : j = hi
          · subst h2j; simp [Function.update_of_ne h1j]
          · simp [Function.update_of_ne h1j, Function.update_of_ne h2j]
      have hbd_fin : (((s.setReg lo (Nat.sqrt (s.regs x))).setReg hi 0).setReg mid 0).ValBounded V M :=
        ((hs.setReg hsq_le).setReg (Nat.zero_le V)).setReg (Nat.zero_le V)
      rw [hfin_eq] at h2'
      exact ⟨hbd_fin, (hsq.seq (h1.seq (h2'.seq (impSeq_nil_execInV hbd_fin le_rfl)))).mono (by omega) le_rfl le_rfl⟩
  | .writeUnary src cnt, hok, s, V, M, hs, h2, _, _ => by
      simp only [BImp.ok, bne_iff_ne] at hok
      simp only [BImp.steps, BImp.metrics, BImp.exec, BImp.toImp]
      exact ⟨hs.setReg (hs.1 src), impWriteUnaryNat_execInV hok hs (by omega)⟩
  | .forLoop i limReg lim body, hok, s, V, M, hs, h2, hV, hM => by
      simp only [BImp.ok, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hok
      rcases hok with ⟨⟨⟨⟨hne, _⟩, hwi⟩, hwlim⟩, hbody_ok⟩
      simp only [BImp.maxVal, BImp.maxMem, BImp.steps, BImp.metrics, max_le_iff] at hV hM ⊢
      set N := lim.eval s.regs s.mem
      let s0 := s.setReg limReg N
      have hNV : N ≤ V := le_trans (lim.eval_le_maxVal s.regs s.mem) hV.1.1
      have hN1V : N + 1 ≤ V := hV.1.2
      have hassign : (Imp.assign limReg lim).ExecInV s s0 (lim.steps + 1) V M :=
        ⟨lim.steps + 1, le_rfl, .assign hs hV.1.1⟩
      have hbds0 : s0.ValBounded V M := hs.setReg hNV
      let fb := forLoopBounds i body.exec body.metrics N 0 (s0.setReg i 0)
      set K := fb.1
      -- Prove every iteration `j < N` has `body.steps ≤ K`, `body.maxVal ≤ fb.2.1`, `body.maxMem ≤ fb.2.2`
      have hfb_prop : ∀ (k j : ℕ) (st : ImpState) (r : ℕ), r < k →
          let st_r := forLoopExec i body.exec r j st
          let b := forLoopBounds i body.exec body.metrics k j st
          body.steps st_r ≤ b.1 ∧ body.maxVal st_r ≤ b.2.1 ∧ body.maxMem st_r ≤ b.2.2 := by
        intro k
        induction k with
        | zero => intro _ _ _ hr; omega
        | succ k ih =>
          intro j st r hr
          cases r with
          | zero =>
            simp only [forLoopExec, forLoopBounds, BImp.steps, BImp.maxVal, BImp.maxMem]
            exact ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
          | succ r =>
            have hrec := ih (j + 1) ((body.exec st).setReg i (j + 1)) r (by omega)
            simp only [forLoopExec, forLoopBounds] at hrec ⊢
            exact ⟨le_trans hrec.1 (le_max_right _ _), le_trans hrec.2.1 (le_max_right _ _),
              le_trans hrec.2.2 (le_max_right _ _)⟩
      have hreg_inv : ∀ (r : ℕ),
          let st_r := forLoopExec i body.exec r 0 (s0.setReg i 0)
          st_r.regs i = r ∧ st_r.regs limReg = N := by
        intro r
        induction r with
        | zero =>
          simp [forLoopExec, s0, ImpState.setReg, Function.update_of_ne hne.symm]
        | succ r ih =>
          rw [forLoopExec_add i body.exec r 1 0 (s0.setReg i 0), forLoopExec, forLoopExec]
          simp only [Nat.zero_add, ImpState.setReg, Function.update_self, Function.update_of_ne hne.symm,
            body.writesReg_false_eq limReg hwlim]
          exact ⟨trivial, ih.2⟩
      let inv : ℕ → ImpState → Prop := fun j st =>
        st = forLoopExec i body.exec j 0 (s0.setReg i 0) ∧ st.ValBounded V M
      have hfor := impFor_execInV (i := i) (lim := .reg limReg) (body := body.toImp)
        (N := N) (K := K) (V := V) (M := M) inv (by omega) hNV
        (fun j hj st hinv => by
          rcases hinv with ⟨rfl, hbd⟩
          obtain ⟨hri, hrlim⟩ := hreg_inv j
          obtain ⟨hK_j, hV_j, hM_j⟩ := hfb_prop N 0 (s0.setReg i 0) j hj
          obtain ⟨hbd', hex'⟩ := body.toImp_execInV hbody_ok _ V M hbd h2 (le_trans hV_j hV.2) (le_trans hM_j hM)
          refine ⟨hri, hbd, by simpa [RExpr.eval] using hrlim,
            by simpa [RExpr.maxVal, hrlim] using hNV, _, hex'.mono hK_j le_rfl le_rfl,
            by rw [body.writesReg_false_eq i hwi, hri], hbd', ?_, hbd'.setReg (by omega)⟩
          rw [forLoopExec_add i body.exec j 1 0 (s0.setReg i 0), forLoopExec, forLoopExec]
          simp)
        (fun st hinv => by
          rcases hinv with ⟨rfl, hbd⟩
          obtain ⟨hri, hrlim⟩ := hreg_inv N
          exact ⟨hri, hbd, by simpa [RExpr.eval] using hrlim, by simpa [RExpr.maxVal, hrlim] using hNV⟩)
        hbds0 ⟨rfl, hbds0.setReg (Nat.zero_le V)⟩
      obtain ⟨s', ⟨hs'eq, hbd'⟩, hfor_run⟩ := hfor
      subst hs'eq
      refine ⟨hbd', (hassign.seq hfor_run).mono ?_ le_rfl le_rfl⟩
      simp only [RExpr.steps, K, fb]
      have hK8 : (forLoopBounds i body.exec body.metrics N 0 (s0.setReg i 0)).1 + 1 + 7 =
          (forLoopBounds i body.exec body.metrics N 0 (s0.setReg i 0)).1 + 8 := by omega
      rw [hK8]

/-- Master `BImp` wrapper for `liftNatListFn`: ZERO manual `Imp.ExecV` proofs needed for any stage! -/
theorem bimpNatListStage_polyTimeComputable (f : List ℕ → List ℕ) (P : BImp)
    (hok : P.ok = true) (pSteps pBits pMem : Polynomial ℕ) (valBound : ℕ → ℕ)
    (hV_ge : ∀ L, 2 ^ (L + 1) + 2 ≤ valBound L)
    (hM_ge : ∀ L, L ≤ pMem.eval L)
    (hbits : ∀ L v, v ≤ valBound L → (bitsOfNat v).length ≤ pBits.eval L)
    (hP : ∀ (L : ℕ) (xs : List ℕ) (st : ImpState),
      xs.length ≤ L → (∀ x ∈ xs, x < 2 ^ L) →
      st.regs 0 = xs.length → st.regs 1 = 1 → st.out = [] →
      (∀ j (hj : j < xs.length), memRead st.mem j = xs[j]) →
      st.ValBounded (valBound L) (pMem.eval L) →
      let st' := P.exec st
      st'.out = [] ∧
      P.steps st ≤ pSteps.eval L ∧ P.maxVal st ≤ valBound L ∧ P.maxMem st ≤ pMem.eval L ∧
      st'.regs 14 = (f xs).length ∧
      st'.regs 13 + (f xs).length ≤ valBound L ∧ st'.regs 13 + (f xs).length ≤ pMem.eval L ∧
      (f xs).length ≤ pSteps.eval L ∧
      ∀ j (hj : j < (f xs).length), memRead st'.mem (st'.regs 13 + j) = (f xs)[j]) :
    PolyTimeComputable (liftNatListFn f) := by
  refine impNatListStage_polyTimeComputable f P.toImp (P.toImp_depthOk hok) pSteps pBits pMem
    valBound hV_ge hM_ge hbits ?_
  intro L xs st hlen hlt hr0 hr1 hout hmem hbd
  obtain ⟨hout', hst, hmv, hmm, hr14, hBV, hBM, hfL, hmem'⟩ := hP L xs st hlen hlt hr0 hr1 hout hmem hbd
  have h2V : 2 ≤ valBound L := by
    have := hV_ge L; have := Nat.one_le_pow (L + 1) 2 (by decide); omega
  obtain ⟨hbd', hex'⟩ := P.toImp_execInV hok st (valBound L) (pMem.eval L) hbd h2V hmv hmm
  exact ⟨P.exec st, (P.exec st).regs 13, hout', hbd', rfl, hr14, hBV, hBM, hfL, hmem',
    hex'.mono hst le_rfl le_rfl⟩

/-! ### Reusable `BImp` Loop Helpers & Unary Stream Reader (`impReadAllUnary`, `unaryToNatList`) -/

lemma forLoopExec_all (i : Fin 16) (f : ImpState → ImpState) (Inv : ℕ → ImpState → Prop)
    (k j : ℕ) (st : ImpState) (h0 : Inv j st)
    (hstep : ∀ r < k, ∀ s, Inv (j + r) s → Inv (j + r + 1) ((f s).setReg i (j + r + 1))) :
    ∀ r ≤ k, Inv (j + r) (forLoopExec i f r j st) := by
  induction k generalizing j st with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0; simpa [forLoopExec] using h0
  | succ k ih =>
    intro r hr
    cases r with
    | zero => simpa [forLoopExec] using h0
    | succ r =>
      have h1 : Inv (j + 1) ((f st).setReg i (j + 1)) := hstep 0 (by omega) st (by simpa using h0)
      have hrec := ih (j + 1) ((f st).setReg i (j + 1)) h1
        (fun m hm s hs => by
          have := hstep (m + 1) (by omega) s (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
        r (by omega)
      simpa [forLoopExec, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

lemma forLoopBounds_le (i : Fin 16) (exec : ImpState → ImpState) (metrics : ImpState → ℕ × ℕ × ℕ)
    (k j : ℕ) (st : ImpState) (S V M : ℕ)
    (h : ∀ r < k,
      let st_r := forLoopExec i exec r j st
      (metrics st_r).1 ≤ S ∧ (metrics st_r).2.1 ≤ V ∧ (metrics st_r).2.2 ≤ M) :
    let b := forLoopBounds i exec metrics k j st
    b.1 ≤ S ∧ b.2.1 ≤ V ∧ b.2.2 ≤ M := by
  induction k generalizing j st with
  | zero => simp [forLoopBounds]
  | succ k ih =>
    have h0 := h 0 (by omega)
    simp only [forLoopExec] at h0
    have hrec := ih (j + 1) ((exec st).setReg i (j + 1)) (fun r hr => by
      simpa [forLoopExec] using h (r + 1) (by omega))
    simp only [forLoopBounds, max_le_iff]
    exact ⟨⟨h0.1, hrec.1⟩, ⟨h0.2.1, hrec.2.1⟩, ⟨h0.2.2, hrec.2.2⟩⟩

/-- Accumulator parser splitting a unary-encoded string `xs.flatMap encNat` into `some xs`,
    returning `none` iff trailing `true` bits remain without a terminating `false`. -/
def parseUnaryAcc : Str → ℕ → List ℕ → Option (List ℕ)
  | [], 0, acc => some acc.reverse
  | [], _ + 1, _ => none
  | true :: rest, cnt, acc => parseUnaryAcc rest (cnt + 1) acc
  | false :: rest, cnt, acc => parseUnaryAcc rest 0 (cnt :: acc)

def parseAllUnary (s : Str) : Option (List ℕ) := parseUnaryAcc s 0 []

lemma parseUnaryAcc_encNat (k : ℕ) (rest : Str) (cnt : ℕ) (acc : List ℕ) :
    parseUnaryAcc (encNat k ++ rest) cnt acc = parseUnaryAcc rest 0 ((cnt + k) :: acc) := by
  induction k generalizing cnt with
  | zero => simp [encNat, parseUnaryAcc]
  | succ k ih =>
    simp only [encNat, List.replicate_succ, List.cons_append, parseUnaryAcc]
    have := ih (cnt + 1)
    simpa [encNat, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

lemma parseUnaryAcc_flatMap_encNat (xs : List ℕ) (acc : List ℕ) :
    parseUnaryAcc (xs.flatMap encNat) 0 acc = some (acc.reverse ++ xs) := by
  induction xs generalizing acc with
  | nil => simp [parseUnaryAcc]
  | cons x xs ih =>
    rw [List.flatMap_cons, parseUnaryAcc_encNat, Nat.zero_add, ih]
    simp [List.append_assoc]

lemma parseAllUnary_flatMap_encNat (xs : List ℕ) :
    parseAllUnary (xs.flatMap encNat) = some xs := by
  simpa [parseAllUnary] using parseUnaryAcc_flatMap_encNat xs []

lemma parseUnaryAcc_bounds : ∀ (s : Str) (cnt : ℕ) (acc : List ℕ) (xs : List ℕ),
    parseUnaryAcc s cnt acc = some xs →
    xs.length ≤ acc.length + s.length ∧
    (∀ x ∈ xs, x ≤ max (acc.foldl max 0) (cnt + s.length))
  | [], 0, acc, xs, h => by
      simp only [parseUnaryAcc, Option.some.injEq] at h
      subst h
      refine ⟨by simp, fun x hx => ?_⟩
      have hx' : x ∈ acc := by simpa using hx
      have hfold : ∀ (l : List ℕ) (b : ℕ), (∀ y ∈ l, y ≤ l.foldl max b) ∧ b ≤ l.foldl max b := by
        intro l; induction l with
        | nil => intro b; simp
        | cons a tl ih =>
          intro b
          have h1 := ih (max b a)
          refine ⟨fun y hy => ?_, le_trans (le_max_left b a) h1.2⟩
          rcases List.mem_cons.mp hy with rfl | htl
          · exact le_trans (le_max_right b y) h1.2
          · exact h1.1 y htl
      exact le_trans ((hfold acc 0).1 x hx') (le_max_left _ _)
  | [], _ + 1, _, _, h => by simp [parseUnaryAcc] at h
  | true :: rest, cnt, acc, xs, h => by
      have ⟨h1, h2⟩ := parseUnaryAcc_bounds rest (cnt + 1) acc xs h
      refine ⟨by simp only [List.length_cons]; omega, fun x hx => ?_⟩
      have hx' := h2 x hx
      simp only [List.length_cons]
      have : cnt + 1 + rest.length = cnt + (rest.length + 1) := by omega
      rwa [← this]
  | false :: rest, cnt, acc, xs, h => by
      have ⟨h1, h2⟩ := parseUnaryAcc_bounds rest 0 (cnt :: acc) xs h
      refine ⟨by simp only [List.length_cons] at h1 ⊢; omega, fun x hx => ?_⟩
      have hx' := h2 x hx
      have hfold_cons : ∀ (l : List ℕ) (a b : ℕ), l.foldl max (max a b) = max (l.foldl max a) b := by
        intro l; induction l with
        | nil => intro a b; rfl
        | cons hd tl ih =>
          intro a b
          simp only [List.foldl_cons]
          have hcomm : max (max a b) hd = max (max a hd) b := by omega
          rw [hcomm, ih]
      simp only [List.foldl_cons, Nat.zero_max] at hx'
      have hfold_eq : acc.foldl max cnt = max (acc.foldl max 0) cnt := by
        simpa [Nat.zero_max] using hfold_cons acc 0 cnt
      rw [hfold_eq] at hx'
      simp only [List.length_cons, Nat.zero_add] at hx' ⊢
      omega

lemma parseAllUnary_bounds {s : Str} {xs : List ℕ} (h : parseAllUnary s = some xs) :
    xs.length ≤ s.length ∧ ∀ x ∈ xs, x ≤ s.length := by
  obtain ⟨h1, h2⟩ := parseUnaryAcc_bounds s 0 [] xs h
  refine ⟨by simpa using h1, fun x hx => by simpa using h2 x hx⟩

/-- `Imp` program reading an entire unary-encoded stream into `mem[0..rLen-1]`, setting `rOk = 1`
    iff `parseAllUnary s.inp = some xs` (with `rLen = xs.length`), else `rOk = 0`. -/
def impReadAllUnary (rLen rOk rCnt rC : Fin 16) : Imp :=
  impSeq [
    .assign rLen (.const 0),
    .assign rCnt (.const 0),
    .readInp rC,
    .whileNz (.reg rC) (
      impSeq [
        .ifNz (.eq (.reg rC) (.const 2))
          (.assign rCnt (.add (.reg rCnt) (.const 1)))
          (impSeq [
            .store (.reg rLen) (.reg rCnt),
            .assign rLen (.add (.reg rLen) (.const 1)),
            .assign rCnt (.const 0)
          ]),
        .readInp rC
      ]
    ),
    .ifNz (.reg rCnt) (.assign rOk (.const 0)) (.assign rOk (.const 1))
  ]

lemma impReadAllUnary_depthOk (rLen rOk rCnt rC : Fin 16) :
    (impReadAllUnary rLen rOk rCnt rC).depthOk := by
  simp [impReadAllUnary, impSeq, Imp.depthOk, RExpr.depth]

lemma impReadAllUnary_execInV {rLen rOk rCnt rC : Fin 16}
    (hLO : rLen ≠ rOk) (hLC : rLen ≠ rCnt) (hLB : rLen ≠ rC)
    (hOC : rOk ≠ rCnt) (hOB : rOk ≠ rC) (hCB : rCnt ≠ rC)
    {s : ImpState} {V M : ℕ} (hs : s.ValBounded V M)
    (hV : s.inp.length + 2 ≤ V) (hM : s.inp.length ≤ M) :
    ∃ s' : ImpState,
      s'.out = s.out ∧ s'.ValBounded V M ∧
      (impReadAllUnary rLen rOk rCnt rC).ExecInV s s' (25 * s.inp.length + 25) V M ∧
      match parseAllUnary s.inp with
      | some xs =>
        s'.regs rOk = 1 ∧ s'.regs rLen = xs.length ∧
        (∀ j (hj : j < xs.length), memRead s'.mem j = xs[j]) ∧
        (∀ j, xs.length ≤ j → memRead s'.mem j = memRead s.mem j)
      | none =>
        s'.regs rOk = 0 := by
  have h2V : 2 ≤ V := by omega
  let body : Imp := impSeq [
    .ifNz (.eq (.reg rC) (.const 2))
      (.assign rCnt (.add (.reg rCnt) (.const 1)))
      (impSeq [
        .store (.reg rLen) (.reg rCnt),
        .assign rLen (.add (.reg rLen) (.const 1)),
        .assign rCnt (.const 0)
      ]),
    .readInp rC
  ]
  let loop : Imp := .whileNz (.reg rC) body
  -- Loop induction over remaining input `rem` (with first character already read into `rC`)
  have hloop : ∀ (rem : Str) (cur : ℕ) (cnt : ℕ) (acc : List ℕ) (st : ImpState),
      st.out = s.out → st.inp = rem → st.ValBounded V M →
      st.regs rLen = acc.length → st.regs rCnt = cnt → st.regs rC = cur →
      (cur = 0 → rem = []) →
      (cur = 0 ∨ cur = 1 ∨ cur = 2) →
      acc.length + (if cur = 0 then 0 else rem.length + 1) ≤ M →
      cnt + (if cur = 0 then 0 else rem.length + 1) + 1 ≤ V →
      acc.length + (if cur = 0 then 0 else rem.length + 1) + 1 ≤ V →
      (∀ j (hj : j < acc.length), memRead st.mem j = acc.reverse[j]'(by simpa using hj)) →
      (∀ j, acc.length ≤ j → memRead st.mem j = memRead s.mem j) →
      ∃ st' : ImpState,
        st'.out = s.out ∧ st'.ValBounded V M ∧
        loop.ExecInV st st' (25 * (if cur = 0 then 0 else rem.length + 1) + 4) V M ∧
        match parseUnaryAcc (match cur with | 0 => [] | 1 => false :: rem | _ => true :: rem) cnt acc with
        | some xs =>
          st'.regs rCnt = 0 ∧ st'.regs rLen = xs.length ∧
          (∀ j (hj : j < xs.length), memRead st'.mem j = xs[j]) ∧
          (∀ j, xs.length ≤ j → memRead st'.mem j = memRead s.mem j)
        | none =>
          st'.regs rCnt ≠ 0 := by
    intro rem
    induction rem with
    | nil =>
      intro cur cnt acc st hout hinp hbd hlen hcnt hrc h0 hcur hMm hVc hVl hmem_lo hmem_hi
      rcases hcur with rfl | rfl | rfl
      · -- cur = 0: loop exits immediately
        have hex0 : loop.ExecV st st 2 V M := by
          simpa [loop, RExpr.steps] using Imp.ExecV.whileNz_false (c := .reg rC) (b := body) hbd
            (by simp [RExpr.maxVal, hrc]) (by simp [RExpr.eval, hrc])
        refine ⟨st, hout, hbd, ⟨2, by omega, hex0⟩, ?_⟩
        cases cnt with
        | zero =>
          simp only [parseUnaryAcc, List.length_reverse]
          exact ⟨hcnt, hlen, hmem_lo, hmem_hi⟩
        | succ c =>
          simp only [parseUnaryAcc]; omega
      · -- cur = 1 (false), rem = []
        simp only [one_ne_zero, ↓reduceIte, List.length_nil] at hMm hVc hVl
        have hstore : (Imp.store (.reg rLen) (.reg rCnt)).ExecInV st
            { st with mem := memWrite st.mem acc.length cnt } 3 V M := by
          refine ⟨3, le_rfl, ?_⟩
          have h := Imp.ExecV.store (a := .reg rLen) (v := .reg rCnt) hbd
            (by simp [RExpr.maxVal, hlen]; omega) (by simp [RExpr.maxVal, hcnt]; omega)
            (by simp [RExpr.eval, hlen]; omega)
          simpa [RExpr.eval, RExpr.steps, hlen, hcnt] using h
        let st1 : ImpState := { st with mem := memWrite st.mem acc.length cnt }
        have hbd1 : st1.ValBounded V M := hbd.setMem (by omega) (by omega)
        have hinc : (Imp.assign rLen (.add (.reg rLen) (.const 1))).ExecInV st1
            (st1.setReg rLen (acc.length + 1)) 4 V M := by
          refine ⟨4, le_rfl, ?_⟩
          have h := Imp.ExecV.assign (dst := rLen) (e := .add (.reg rLen) (.const 1)) hbd1
            (by simp [RExpr.maxVal, RExpr.eval, st1, hlen]; omega)
          simpa [RExpr.eval, RExpr.steps, st1, hlen] using h
        let st2 := st1.setReg rLen (acc.length + 1)
        have hbd2 : st2.ValBounded V M := hbd1.setReg (by omega)
        have hzer : (Imp.assign rCnt (.const 0)).ExecInV st2 (st2.setReg rCnt 0) 2 V M :=
          ⟨2, le_rfl, by simpa [RExpr.eval, RExpr.steps] using
            Imp.ExecV.assign (dst := rCnt) (e := .const 0) hbd2 (by simp [RExpr.maxVal])⟩
        let st3 := st2.setReg rCnt 0
        have hbd3 : st3.ValBounded V M := hbd2.setReg (Nat.zero_le V)
        rcases hstore.seq (hinc.seq (hzer.seq (impSeq_nil_execInV hbd3 le_rfl))) with ⟨kels, hkels, hxels⟩
        have hif : (Imp.ifNz (.eq (.reg rC) (.const 2))
            (.assign rCnt (.add (.reg rCnt) (.const 1)))
            (impSeq [.store (.reg rLen) (.reg rCnt), .assign rLen (.add (.reg rLen) (.const 1)), .assign rCnt (.const 0)])).ExecInV
            st st3 15 V M :=
          ⟨_, by simp [RExpr.steps]; omega, Imp.ExecV.ifNz_false hbd
            (by simp [RExpr.maxVal, hrc]; omega) (by simp [RExpr.eval, hrc]) hxels⟩
        have hrd : (Imp.readInp rC).ExecInV st3 { st3.setReg rC 0 with inp := [] } 1 V M :=
          ⟨1, le_rfl, Imp.ExecV.readInp_nil hbd3 (by simp [st3, st2, st1, ImpState.setReg, hinp]) h2V⟩
        let st4 : ImpState := { st3.setReg rC 0 with inp := [] }
        have hbd4 : st4.ValBounded V M := hbd3.setReg (Nat.zero_le V)
        rcases hif.seq (hrd.seq (impSeq_nil_execInV hbd4 le_rfl)) with ⟨kb, hkb, hxb⟩
        have hexit : loop.ExecV st4 st4 2 V M := by
          simpa [loop, RExpr.steps] using Imp.ExecV.whileNz_false (c := .reg rC) (b := body) hbd4
            (by simp [RExpr.maxVal, st4, ImpState.setReg]) (by simp [RExpr.eval, st4, ImpState.setReg])
        have hstep : loop.ExecInV st st4 (25 * 1 + 4) V M :=
          ⟨_, by simp [RExpr.steps]; omega, Imp.ExecV.whileNz_true hbd
            (by simp [RExpr.maxVal, hrc]; omega) (by simp [RExpr.eval, hrc]) hxb hexit⟩
        refine ⟨st4, by simp [st4, st3, st2, st1, ImpState.setReg, hout], hbd4, hstep, ?_⟩
        simp only [parseUnaryAcc, List.length_reverse, List.length_cons]
        refine ⟨by simp [st4, st3, ImpState.setReg, Function.update_of_ne hCB],
          by simp [st4, st3, st2, ImpState.setReg, Function.update_of_ne hLB, Function.update_of_ne hLC], ?_, ?_⟩
        · intro j hj
          have hmem_eq : st4.mem = memWrite st.mem acc.length cnt := rfl
          rw [hmem_eq]
          by_cases hlt : j < acc.length
          · rw [memRead_memWrite_ne st.mem (by omega) cnt, hmem_lo j hlt]
            simp [List.reverse_cons, List.getElem_append_left, hlt]
          · have hjeq : j = acc.length := by omega
            subst hjeq
            rw [memRead_memWrite_self]
            simp [List.reverse_cons]
        · intro j hj
          have hmem_eq : st4.mem = memWrite st.mem acc.length cnt := rfl
          rw [hmem_eq, memRead_memWrite_ne st.mem (by omega) cnt]
          exact hmem_hi j (by omega)
      · -- cur = 2 (true), rem = []
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, List.length_nil] at hMm hVc hVl
        have hinc : (Imp.assign rCnt (.add (.reg rCnt) (.const 1))).ExecInV st
            (st.setReg rCnt (cnt + 1)) 4 V M := by
          refine ⟨4, le_rfl, ?_⟩
          have h := Imp.ExecV.assign (dst := rCnt) (e := .add (.reg rCnt) (.const 1)) hbd
            (by simp [RExpr.maxVal, RExpr.eval, hcnt]; omega)
          simpa [RExpr.eval, RExpr.steps, hcnt] using h
        let st1 := st.setReg rCnt (cnt + 1)
        have hbd1 : st1.ValBounded V M := hbd.setReg (by omega)
        rcases hinc with ⟨kt, hkt, hxt⟩
        have hif : (Imp.ifNz (.eq (.reg rC) (.const 2))
            (.assign rCnt (.add (.reg rCnt) (.const 1)))
            (impSeq [.store (.reg rLen) (.reg rCnt), .assign rLen (.add (.reg rLen) (.const 1)), .assign rCnt (.const 0)])).ExecInV
            st st1 10 V M :=
          ⟨_, by simp [RExpr.steps]; omega, Imp.ExecV.ifNz_true hbd
            (by simp [RExpr.maxVal, hrc]; omega) (by simp [RExpr.eval, hrc]) hxt⟩
        have hrd : (Imp.readInp rC).ExecInV st1 { st1.setReg rC 0 with inp := [] } 1 V M :=
          ⟨1, le_rfl, Imp.ExecV.readInp_nil hbd1 (by simp [st1, ImpState.setReg, hinp]) h2V⟩
        let st2 : ImpState := { st1.setReg rC 0 with inp := [] }
        have hbd2 : st2.ValBounded V M := hbd1.setReg (Nat.zero_le V)
        rcases hif.seq (hrd.seq (impSeq_nil_execInV hbd2 le_rfl)) with ⟨kb, hkb, hxb⟩
        have hexit : loop.ExecV st2 st2 2 V M := by
          simpa [loop, RExpr.steps] using Imp.ExecV.whileNz_false (c := .reg rC) (b := body) hbd2
            (by simp [RExpr.maxVal, st2, ImpState.setReg]) (by simp [RExpr.eval, st2, ImpState.setReg])
        have hstep : loop.ExecInV st st2 (25 * 1 + 4) V M :=
          ⟨_, by simp [RExpr.steps]; omega, Imp.ExecV.whileNz_true hbd
            (by simp [RExpr.maxVal, hrc]; omega) (by simp [RExpr.eval, hrc]) hxb hexit⟩
        refine ⟨st2, by simp [st2, st1, ImpState.setReg, hout], hbd2, hstep, ?_⟩
        simp only [parseUnaryAcc]
        simp [st2, st1, ImpState.setReg, Function.update_of_ne hCB]
    | cons b tl ih =>
      intro cur cnt acc st hout hinp hbd hlen hcnt hrc h0 hcur hMm hVc hVl hmem_lo hmem_hi
      have hcur_ne0 : cur ≠ 0 := by intro h; have := h0 h; cases this
      let nextCur : ℕ := if b then 2 else 1
      have hnextCur : nextCur = 0 ∨ nextCur = 1 ∨ nextCur = 2 := by cases b <;> simp [nextCur]
      have hnextCur_ne0 : nextCur ≠ 0 := by cases b <;> simp [nextCur]
      have hnext_match : (match nextCur with | 0 => [] | 1 => false :: tl | _ => true :: tl) = b :: tl := by
        cases b <;> rfl
      rcases hcur with rfl | rfl | rfl
      · exact absurd rfl hcur_ne0
      · -- cur = 1 (false), rem = b :: tl
        simp only [one_ne_zero, ↓reduceIte, List.length_cons] at hMm hVc hVl
        have hstore : (Imp.store (.reg rLen) (.reg rCnt)).ExecInV st
            { st with mem := memWrite st.mem acc.length cnt } 3 V M := by
          refine ⟨3, le_rfl, ?_⟩
          have h := Imp.ExecV.store (a := .reg rLen) (v := .reg rCnt) hbd
            (by simp [RExpr.maxVal, hlen]; omega) (by simp [RExpr.maxVal, hcnt]; omega)
            (by simp [RExpr.eval, hlen]; omega)
          simpa [RExpr.eval, RExpr.steps, hlen, hcnt] using h
        let st1 : ImpState := { st with mem := memWrite st.mem acc.length cnt }
        have hbd1 : st1.ValBounded V M := hbd.setMem (by omega) (by omega)
        have hinc : (Imp.assign rLen (.add (.reg rLen) (.const 1))).ExecInV st1
            (st1.setReg rLen (acc.length + 1)) 4 V M := by
          refine ⟨4, le_rfl, ?_⟩
          have h := Imp.ExecV.assign (dst := rLen) (e := .add (.reg rLen) (.const 1)) hbd1
            (by simp [RExpr.maxVal, RExpr.eval, st1, hlen]; omega)
          simpa [RExpr.eval, RExpr.steps, st1, hlen] using h
        let st2 := st1.setReg rLen (acc.length + 1)
        have hbd2 : st2.ValBounded V M := hbd1.setReg (by omega)
        have hzer : (Imp.assign rCnt (.const 0)).ExecInV st2 (st2.setReg rCnt 0) 2 V M :=
          ⟨2, le_rfl, by simpa [RExpr.eval, RExpr.steps] using
            Imp.ExecV.assign (dst := rCnt) (e := .const 0) hbd2 (by simp [RExpr.maxVal])⟩
        let st3 := st2.setReg rCnt 0
        have hbd3 : st3.ValBounded V M := hbd2.setReg (Nat.zero_le V)
        rcases hstore.seq (hinc.seq (hzer.seq (impSeq_nil_execInV hbd3 le_rfl))) with ⟨kels, hkels, hxels⟩
        have hif : (Imp.ifNz (.eq (.reg rC) (.const 2))
            (.assign rCnt (.add (.reg rCnt) (.const 1)))
            (impSeq [.store (.reg rLen) (.reg rCnt), .assign rLen (.add (.reg rLen) (.const 1)), .assign rCnt (.const 0)])).ExecInV
            st st3 15 V M :=
          ⟨_, by simp [RExpr.steps]; omega, Imp.ExecV.ifNz_false hbd
            (by simp [RExpr.maxVal, hrc]; omega) (by simp [RExpr.eval, hrc]) hxels⟩
        have hrd : (Imp.readInp rC).ExecInV st3 { st3.setReg rC nextCur with inp := tl } 1 V M :=
          ⟨1, le_rfl, Imp.ExecV.readInp_cons hbd3 (by simp [st3, st2, st1, ImpState.setReg, hinp]) h2V⟩
        let st4 : ImpState := { st3.setReg rC nextCur with inp := tl }
        have hbd4 : st4.ValBounded V M := hbd3.setReg (by cases b <;> simp [nextCur] <;> omega)
        rcases hif.seq (hrd.seq (impSeq_nil_execInV hbd4 le_rfl)) with ⟨kb, hkb, hxb⟩
        have hrec := ih nextCur 0 (cnt :: acc) st4
          (by simp [st4, st3, st2, st1, ImpState.setReg, hout]) rfl hbd4
          (by simp [st4, st3, st2, ImpState.setReg, Function.update_of_ne hLB, Function.update_of_ne hLC])
          (by simp [st4, st3, ImpState.setReg, Function.update_of_ne hCB])
          (by simp [st4, ImpState.setReg])
          (fun h => absurd h hnextCur_ne0) hnextCur
          (by simp only [hnextCur_ne0, ↓reduceIte, List.length_cons]; omega)
          (by simp only [hnextCur_ne0, ↓reduceIte]; omega)
          (by simp only [hnextCur_ne0, ↓reduceIte, List.length_cons]; omega)
          (fun j hj => by
            have hmem_eq : st4.mem = memWrite st.mem acc.length cnt := rfl
            rw [hmem_eq]
            simp only [List.length_cons] at hj
            by_cases hlt : j < acc.length
            · rw [memRead_memWrite_ne st.mem (by omega) cnt, hmem_lo j hlt]
              simp [List.reverse_cons, List.getElem_append_left, hlt]
            · have hjeq : j = acc.length := by omega
              subst hjeq; rw [memRead_memWrite_self]; simp [List.reverse_cons])
          (fun j hj => by
            have hmem_eq : st4.mem = memWrite st.mem acc.length cnt := rfl
            simp only [List.length_cons] at hj
            rw [hmem_eq, memRead_memWrite_ne st.mem (by omega) cnt]
            exact hmem_hi j (by omega))
        rcases hrec with ⟨st', hout', hbd', ⟨kl, hkl, hxl⟩, hmatch⟩
        have hmatch' : match parseUnaryAcc (b :: tl) 0 (cnt :: acc) with
            | some xs =>
              st'.regs rCnt = 0 ∧ st'.regs rLen = xs.length ∧
              (∀ j (hj : j < xs.length), memRead st'.mem j = xs[j]) ∧
              (∀ j, xs.length ≤ j → memRead st'.mem j = memRead s.mem j)
            | none => st'.regs rCnt ≠ 0 := by
          cases b <;> simpa [nextCur] using hmatch
        refine ⟨st', hout', hbd', ⟨_, ?_, Imp.ExecV.whileNz_true hbd
          (by simp [RExpr.maxVal, hrc]; omega) (by simp [RExpr.eval, hrc]) hxb hxl⟩, hmatch'⟩
        simp only [one_ne_zero, OfNat.ofNat_ne_zero, hnextCur_ne0, ↓reduceIte, List.length_cons, RExpr.steps] at hkl ⊢
        omega
      · -- cur = 2 (true), rem = b :: tl
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, List.length_cons] at hMm hVc hVl
        have hinc : (Imp.assign rCnt (.add (.reg rCnt) (.const 1))).ExecInV st
            (st.setReg rCnt (cnt + 1)) 4 V M := by
          refine ⟨4, le_rfl, ?_⟩
          have h := Imp.ExecV.assign (dst := rCnt) (e := .add (.reg rCnt) (.const 1)) hbd
            (by simp [RExpr.maxVal, RExpr.eval, hcnt]; omega)
          simpa [RExpr.eval, RExpr.steps, hcnt] using h
        let st1 := st.setReg rCnt (cnt + 1)
        have hbd1 : st1.ValBounded V M := hbd.setReg (by omega)
        rcases hinc with ⟨kt, hkt, hxt⟩
        have hif : (Imp.ifNz (.eq (.reg rC) (.const 2))
            (.assign rCnt (.add (.reg rCnt) (.const 1)))
            (impSeq [.store (.reg rLen) (.reg rCnt), .assign rLen (.add (.reg rLen) (.const 1)), .assign rCnt (.const 0)])).ExecInV
            st st1 10 V M :=
          ⟨_, by simp [RExpr.steps]; omega, Imp.ExecV.ifNz_true hbd
            (by simp [RExpr.maxVal, hrc]; omega) (by simp [RExpr.eval, hrc]) hxt⟩
        have hrd : (Imp.readInp rC).ExecInV st1 { st1.setReg rC nextCur with inp := tl } 1 V M :=
          ⟨1, le_rfl, Imp.ExecV.readInp_cons hbd1 (by simp [st1, ImpState.setReg, hinp]) h2V⟩
        let st2 : ImpState := { st1.setReg rC nextCur with inp := tl }
        have hbd2 : st2.ValBounded V M := hbd1.setReg (by cases b <;> simp [nextCur] <;> omega)
        rcases hif.seq (hrd.seq (impSeq_nil_execInV hbd2 le_rfl)) with ⟨kb, hkb, hxb⟩
        have hrec := ih nextCur (cnt + 1) acc st2
          (by simp [st2, st1, ImpState.setReg, hout]) rfl hbd2
          (by simp [st2, st1, ImpState.setReg, Function.update_of_ne hLB, Function.update_of_ne hLC, hlen])
          (by simp [st2, st1, ImpState.setReg, Function.update_of_ne hCB])
          (by simp [st2, ImpState.setReg])
          (fun h => absurd h hnextCur_ne0) hnextCur
          (by simp only [hnextCur_ne0, ↓reduceIte]; omega)
          (by simp only [hnextCur_ne0, ↓reduceIte]; omega)
          (by simp only [hnextCur_ne0, ↓reduceIte]; omega)
          hmem_lo hmem_hi
        rcases hrec with ⟨st', hout', hbd', ⟨kl, hkl, hxl⟩, hmatch⟩
        have hmatch' : match parseUnaryAcc (b :: tl) (cnt + 1) acc with
            | some xs =>
              st'.regs rCnt = 0 ∧ st'.regs rLen = xs.length ∧
              (∀ j (hj : j < xs.length), memRead st'.mem j = xs[j]) ∧
              (∀ j, xs.length ≤ j → memRead st'.mem j = memRead s.mem j)
            | none => st'.regs rCnt ≠ 0 := by
          cases b <;> simpa [nextCur] using hmatch
        refine ⟨st', hout', hbd', ⟨_, ?_, Imp.ExecV.whileNz_true hbd
          (by simp [RExpr.maxVal, hrc]; omega) (by simp [RExpr.eval, hrc]) hxb hxl⟩, hmatch'⟩
        simp only [one_ne_zero, OfNat.ofNat_ne_zero, hnextCur_ne0, ↓reduceIte, List.length_cons, RExpr.steps] at hkl ⊢
        omega
  -- Prologue: rLen := 0; rCnt := 0; readInp rC; loop; ifNz rCnt (rOk := 0) (rOk := 1)
  have h1 : (Imp.assign rLen (.const 0)).ExecInV s (s.setReg rLen 0) 2 V M :=
    ⟨2, le_rfl, by simpa [RExpr.eval, RExpr.steps] using
      Imp.ExecV.assign (dst := rLen) (e := .const 0) hs (by simp [RExpr.maxVal])⟩
  have hbd1 : (s.setReg rLen 0).ValBounded V M := hs.setReg (Nat.zero_le V)
  have h2 : (Imp.assign rCnt (.const 0)).ExecInV (s.setReg rLen 0) ((s.setReg rLen 0).setReg rCnt 0) 2 V M :=
    ⟨2, le_rfl, by simpa [RExpr.eval, RExpr.steps] using
      Imp.ExecV.assign (dst := rCnt) (e := .const 0) hbd1 (by simp [RExpr.maxVal])⟩
  let s0 := (s.setReg rLen 0).setReg rCnt 0
  have hbd0 : s0.ValBounded V M := hbd1.setReg (Nat.zero_le V)
  cases hinp : s.inp with
  | nil =>
    have hrd : (Imp.readInp rC).ExecInV s0 { s0.setReg rC 0 with inp := [] } 1 V M :=
      ⟨1, le_rfl, Imp.ExecV.readInp_nil hbd0 (by simp [s0, ImpState.setReg, hinp]) h2V⟩
    let s1 : ImpState := { s0.setReg rC 0 with inp := [] }
    have hbd1' : s1.ValBounded V M := hbd0.setReg (Nat.zero_le V)
    have ⟨st', hout', hbd', hlp, hmatch⟩ := hloop [] 0 0 [] s1
      (by simp [s1, s0, ImpState.setReg]) rfl hbd1'
      (by simp [s1, s0, ImpState.setReg, Function.update_of_ne hLB, Function.update_of_ne hLC])
      (by simp [s1, s0, ImpState.setReg, Function.update_of_ne hCB])
      (by simp [s1, ImpState.setReg]) (fun _ => rfl) (Or.inl rfl)
      (by simp) (by simp; omega) (by simp; omega) (fun _ hj => by simp at hj) (fun _ _ => rfl)
    simp only [parseUnaryAcc] at hmatch
    rcases hmatch with ⟨hcnt0, hlen0, hmlo, hmhi⟩
    have ha1 : (Imp.assign rOk (.const 1)).ExecV st' (st'.setReg rOk 1) 2 V M := by
      simpa [RExpr.eval, RExpr.steps] using
        Imp.ExecV.assign (dst := rOk) (e := .const 1) hbd' (by simp [RExpr.maxVal]; omega)
    have hok1 : (Imp.ifNz (.reg rCnt) (.assign rOk (.const 0)) (.assign rOk (.const 1))).ExecInV
        st' (st'.setReg rOk 1) 6 V M :=
      ⟨_, by simp [RExpr.steps], Imp.ExecV.ifNz_false hbd' (by simp [RExpr.maxVal, hcnt0])
        (by simp [RExpr.eval, hcnt0]) ha1⟩
    have hbd_fin : (st'.setReg rOk 1).ValBounded V M := hbd'.setReg (by omega)
    refine ⟨st'.setReg rOk 1, hout', hbd_fin,
      (h1.seq (h2.seq (hrd.seq (hlp.seq (hok1.seq (impSeq_nil_execInV hbd_fin le_rfl)))))).mono
        (by simp [hinp]) le_rfl le_rfl, ?_⟩
    simp only [parseAllUnary, parseUnaryAcc]
    exact ⟨by simp [ImpState.setReg], by simp [ImpState.setReg, Function.update_of_ne hLO, hlen0], hmlo, hmhi⟩
  | cons b tl =>
    let cur0 : ℕ := if b then 2 else 1
    have hcur0 : cur0 = 0 ∨ cur0 = 1 ∨ cur0 = 2 := by cases b <;> simp [cur0]
    have hcur0_ne : cur0 ≠ 0 := by cases b <;> simp [cur0]
    have hrd : (Imp.readInp rC).ExecInV s0 { s0.setReg rC cur0 with inp := tl } 1 V M :=
      ⟨1, le_rfl, Imp.ExecV.readInp_cons hbd0 (by simp [s0, ImpState.setReg, hinp]) h2V⟩
    let s1 : ImpState := { s0.setReg rC cur0 with inp := tl }
    have hbd1' : s1.ValBounded V M := hbd0.setReg (by cases b <;> simp [cur0] <;> omega)
    have hmatch_eq : (match cur0 with | 0 => [] | 1 => false :: tl | _ => true :: tl) = b :: tl := by
      cases b <;> rfl
    have ⟨st', hout', hbd', hlp, hmatch⟩ := hloop tl cur0 0 [] s1
      (by simp [s1, s0, ImpState.setReg]) rfl hbd1'
      (by simp [s1, s0, ImpState.setReg, Function.update_of_ne hLB, Function.update_of_ne hLC])
      (by simp [s1, s0, ImpState.setReg, Function.update_of_ne hCB])
      (by simp [s1, ImpState.setReg]) (fun h => absurd h hcur0_ne) hcur0
      (by simp only [hcur0_ne, ↓reduceIte, List.length_nil, Nat.zero_add]; simp only [hinp, List.length_cons] at hM; exact hM)
      (by simp only [hcur0_ne, ↓reduceIte, Nat.zero_add]; simp only [hinp, List.length_cons] at hV; omega)
      (by simp only [hcur0_ne, ↓reduceIte, List.length_nil, Nat.zero_add]; simp only [hinp, List.length_cons] at hV; omega)
      (fun _ hj => by simp at hj) (fun _ _ => rfl)
    have hmatch' : match parseUnaryAcc (b :: tl) 0 [] with
        | some xs =>
          st'.regs rCnt = 0 ∧ st'.regs rLen = xs.length ∧
          (∀ j (hj : j < xs.length), memRead st'.mem j = xs[j]) ∧
          (∀ j, xs.length ≤ j → memRead st'.mem j = memRead s.mem j)
        | none => st'.regs rCnt ≠ 0 := by
      cases b <;> simpa [cur0] using hmatch
    simp only [parseAllUnary]
    cases hpa : parseUnaryAcc (b :: tl) 0 [] with
    | none =>
      rw [hpa] at hmatch'
      have ha0 : (Imp.assign rOk (.const 0)).ExecV st' (st'.setReg rOk 0) 2 V M := by
        simpa [RExpr.eval, RExpr.steps] using
          Imp.ExecV.assign (dst := rOk) (e := .const 0) hbd' (by simp [RExpr.maxVal])
      have hok0 : (Imp.ifNz (.reg rCnt) (.assign rOk (.const 0)) (.assign rOk (.const 1))).ExecInV
          st' (st'.setReg rOk 0) 6 V M :=
        ⟨_, by simp [RExpr.steps], Imp.ExecV.ifNz_true hbd' (by simp [RExpr.maxVal]; exact hbd'.1 rCnt)
          (by simp [RExpr.eval, hmatch']) ha0⟩
      have hbd_fin : (st'.setReg rOk 0).ValBounded V M := hbd'.setReg (Nat.zero_le V)
      refine ⟨st'.setReg rOk 0, hout', hbd_fin,
        (h1.seq (h2.seq (hrd.seq (hlp.seq (hok0.seq (impSeq_nil_execInV hbd_fin le_rfl)))))).mono ?_ le_rfl le_rfl,
        by simp [ImpState.setReg]⟩
      simp only [hcur0_ne, ↓reduceIte, List.length_cons] at hlp ⊢
      omega
    | some xs =>
      rw [hpa] at hmatch'
      rcases hmatch' with ⟨hcnt0, hlen0, hmlo, hmhi⟩
      have ha1 : (Imp.assign rOk (.const 1)).ExecV st' (st'.setReg rOk 1) 2 V M := by
        simpa [RExpr.eval, RExpr.steps] using
          Imp.ExecV.assign (dst := rOk) (e := .const 1) hbd' (by simp [RExpr.maxVal]; omega)
      have hok1 : (Imp.ifNz (.reg rCnt) (.assign rOk (.const 0)) (.assign rOk (.const 1))).ExecInV
          st' (st'.setReg rOk 1) 6 V M :=
        ⟨_, by simp [RExpr.steps], Imp.ExecV.ifNz_false hbd' (by simp [RExpr.maxVal, hcnt0])
          (by simp [RExpr.eval, hcnt0]) ha1⟩
      have hbd_fin : (st'.setReg rOk 1).ValBounded V M := hbd'.setReg (by omega)
      refine ⟨st'.setReg rOk 1, hout', hbd_fin,
        (h1.seq (h2.seq (hrd.seq (hlp.seq (hok1.seq (impSeq_nil_execInV hbd_fin le_rfl)))))).mono ?_ le_rfl le_rfl,
        ⟨by simp [ImpState.setReg], by simp [ImpState.setReg, Function.update_of_ne hLO, hlen0], hmlo, hmhi⟩⟩
      simp only [hcur0_ne, ↓reduceIte, List.length_cons] at hlp ⊢
      omega

/-- Converts a unary-encoded natural list stream `xs.flatMap encNat` into binary `encNatList xs`. -/
def unaryToNatList (s : Str) : Str :=
  match parseAllUnary s with
  | some xs => encNatList xs
  | none => []

lemma unaryToNatList_flatMap_encNat (xs : List ℕ) :
    unaryToNatList (xs.flatMap encNat) = encNatList xs := by
  simp [unaryToNatList, parseAllUnary_flatMap_encNat]

theorem unaryToNatList_polyTimeComputable : PolyTimeComputable unaryToNatList := by
  let prog : Imp := impSeq [
    impReadAllUnary 0 1 2 3,
    .ifNz (.reg 1) (impSeq [.assign 13 (.const 0), impWriteNatList 13 0 2 3 4]) .skip
  ]
  have hdok : prog.depthOk := by
    refine ⟨impReadAllUnary_depthOk 0 1 2 3, ⟨by simp [RExpr.depth],
      ⟨by simp [Imp.depthOk, RExpr.depth], impWriteNatList_depthOk 13 0 2 3 4, trivial⟩, trivial⟩, trivial⟩
  let pSteps : Polynomial ℕ :=
    Polynomial.C 40 * Polynomial.X ^ 2 + Polynomial.C 200 * Polynomial.X + Polynomial.C 200
  let pBits : Polynomial ℕ := Polynomial.X + Polynomial.C 10
  let pMem : Polynomial ℕ := Polynomial.X + Polynomial.C 2
  refine prog.polyTimeComputable_bits hdok unaryToNatList pSteps pBits pMem (fun L => L + 2)
    (fun L v hv => by
      have h1 := bitsOfNat_length_le_of_poly (C := 2) (D := 1) (n := L) (v := v) (by simp only [pow_one]; omega)
      simp only [pBits, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega)
    (fun s => ?_)
  set L := s.length
  have hbd0 : (ImpState.init s).ValBounded (L + 2) (pMem.eval L) :=
    ⟨fun _ => Nat.zero_le _, by simp [ImpState.init], fun _ h => nomatch h⟩
  have hM : L ≤ pMem.eval L := by simp [pMem]
  obtain ⟨s1, hout1, hbd1, hrun1, hparse⟩ := impReadAllUnary_execInV
    (rLen := 0) (rOk := 1) (rCnt := 2) (rC := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hbd0 le_rfl hM
  simp only [ImpState.init] at hparse
  unfold unaryToNatList
  cases hpa : parseAllUnary s with
  | none =>
    rw [hpa] at hparse
    have hif : (Imp.ifNz (.reg 1) (impSeq [.assign 13 (.const 0), impWriteNatList 13 0 2 3 4]) .skip).ExecInV
        s1 s1 4 (L + 2) (pMem.eval L) :=
      ⟨_, by simp [RExpr.steps], Imp.ExecV.ifNz_false hbd1 (by simp [RExpr.maxVal, hparse])
        (by simp [RExpr.eval, hparse]) (.skip hbd1)⟩
    refine ⟨s1, hout1, (hrun1.seq (hif.seq (impSeq_nil_execInV hbd1 le_rfl))).mono ?_ le_rfl le_rfl⟩
    simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, ImpState.init]
    nlinarith
  | some xs =>
    rw [hpa] at hparse
    rcases hparse with ⟨hok1, hlen1, hmem1, _⟩
    obtain ⟨hxs_len, _⟩ := parseAllUnary_bounds hpa
    have hass : (Imp.assign 13 (.const 0)).ExecInV s1 (s1.setReg 13 0) 2 (L + 2) (pMem.eval L) :=
      ⟨2, le_rfl, by simpa [RExpr.eval, RExpr.steps] using
        Imp.ExecV.assign (dst := 13) (e := .const 0) hbd1 (by simp [RExpr.maxVal])⟩
    let s2 := s1.setReg 13 0
    have hbd2 : s2.ValBounded (L + 2) (pMem.eval L) := hbd1.setReg (Nat.zero_le _)
    obtain ⟨val', hval'V, hwr⟩ := impWriteNatList_execInV
      (rBase := 13) (rLen := 0) (rIdx := 2) (rVal := 3) (rTmp := 4) (B := 0) (xs := xs)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      hbd2 (by omega) (by simp [s2, ImpState.setReg])
      (by simp [s2, ImpState.setReg, hlen1])
      (fun j hj => by simpa [s2, ImpState.setReg] using hmem1 j hj)
      (by omega) (by omega)
    let s3 : ImpState :=
      { ((s2.setReg 2 xs.length).setReg 3 val').setReg 4 0 with out := s2.out ++ encNatList xs }
    have hbd3 : s3.ValBounded (L + 2) (pMem.eval L) :=
      ((hbd2.setReg (by omega)).setReg hval'V).setReg (Nat.zero_le _)
    rcases hass.seq (hwr.seq (impSeq_nil_execInV hbd3 le_rfl)) with ⟨ki, hki, hxi⟩
    have hif : (Imp.ifNz (.reg 1) (impSeq [.assign 13 (.const 0), impWriteNatList 13 0 2 3 4]) .skip).ExecInV
        s1 s3 (ki + 5) (L + 2) (pMem.eval L) :=
      ⟨_, by simp [RExpr.steps]; omega, Imp.ExecV.ifNz_true hbd1
        (by simp [RExpr.maxVal, hok1]) (by simp [RExpr.eval, hok1]) hxi⟩
    have hbits : (bitsOfNat (L + 2)).length ≤ L + 4 := by
      have := bitsOfNat_length_le_of_poly (C := 2) (D := 1) (n := L) (v := L + 2) (by simp only [pow_one]; omega)
      omega
    refine ⟨s3, by simp [s3, s2, ImpState.setReg, hout1, ImpState.init],
      (hrun1.seq (hif.seq (impSeq_nil_execInV hbd3 le_rfl))).mono ?_ le_rfl le_rfl⟩
    simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, ImpState.init]
    have hmul : (xs.length + 1) * (15 * (bitsOfNat (L + 2)).length + 30) ≤
        (L + 1) * (15 * (L + 4) + 30) := Nat.mul_le_mul (by omega) (by omega)
    dsimp only [L] at hmul hki hxs_len ⊢
    nlinarith

/-- Master `BImp` wrapper for a unary-input, direct-output stage (`s ↦ f s`):
    reads `parseAllUnary s` into `mem[0..xs.length-1]` with `r0 = xs.length`, `r1 = 1`,
    runs `P : BImp` (which directly writes its output bits to `st.out` via `.writeUnary`!),
    and returns `[]` on malformed unary inputs. -/
theorem bimpUnaryOutStage_polyTimeComputable (f : List ℕ → Str) (P : BImp)
    (hok : P.ok = true) (pSteps pBits pMem : Polynomial ℕ) (valBound : ℕ → ℕ)
    (hV_ge : ∀ L, L + 2 ≤ valBound L)
    (hM_ge : ∀ L, L ≤ pMem.eval L)
    (hbits : ∀ L v, v ≤ valBound L → (bitsOfNat v).length ≤ pBits.eval L)
    (hP : ∀ (L : ℕ) (xs : List ℕ) (st : ImpState),
      xs.length ≤ L → (∀ x ∈ xs, x ≤ L) →
      st.regs 0 = xs.length → st.regs 1 = 1 → st.out = [] →
      (∀ j (hj : j < xs.length), memRead st.mem j = xs[j]) →
      st.ValBounded (valBound L) (pMem.eval L) →
      (P.exec st).out = f xs ∧
      P.steps st ≤ pSteps.eval L ∧ P.maxVal st ≤ valBound L ∧ P.maxMem st ≤ pMem.eval L) :
    PolyTimeComputable (fun s : Str => match parseAllUnary s with | some xs => f xs | none => []) := by
  let prog : Imp := impSeq [
    impReadAllUnary 0 1 2 3,
    .ifNz (.reg 1) P.toImp .skip
  ]
  have hdok : prog.depthOk :=
    ⟨impReadAllUnary_depthOk 0 1 2 3, ⟨by simp [RExpr.depth], P.toImp_depthOk hok, trivial⟩, trivial⟩
  let pTotal : Polynomial ℕ := pSteps + Polynomial.C 25 * Polynomial.X + Polynomial.C 40
  refine prog.polyTimeComputable_bits hdok _ pTotal pBits pMem valBound hbits (fun s => ?_)
  set L := s.length
  have hbd0 : (ImpState.init s).ValBounded (valBound L) (pMem.eval L) :=
    ⟨fun _ => Nat.zero_le _, by simp [ImpState.init], fun _ h => nomatch h⟩
  obtain ⟨s1, hout1, hbd1, hrun1, hparse⟩ := impReadAllUnary_execInV
    (rLen := 0) (rOk := 1) (rCnt := 2) (rC := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hbd0 (hV_ge L) (hM_ge L)
  simp only [ImpState.init] at hparse
  cases hpa : parseAllUnary s with
  | none =>
    rw [hpa] at hparse
    have hif : (Imp.ifNz (.reg 1) P.toImp .skip).ExecInV s1 s1 4 (valBound L) (pMem.eval L) :=
      ⟨_, by simp [RExpr.steps], Imp.ExecV.ifNz_false hbd1 (by simp [RExpr.maxVal, hparse])
        (by simp [RExpr.eval, hparse]) (.skip hbd1)⟩
    refine ⟨s1, hout1, (hrun1.seq (hif.seq (impSeq_nil_execInV hbd1 le_rfl))).mono ?_ le_rfl le_rfl⟩
    simp only [pTotal, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ImpState.init]
    omega
  | some xs =>
    rw [hpa] at hparse
    rcases hparse with ⟨hok1, hlen1, hmem1, _⟩
    obtain ⟨hxs_len, hxs_le⟩ := parseAllUnary_bounds hpa
    have hout1' : s1.out = [] := hout1
    obtain ⟨hout', hst, hmv, hmm⟩ := hP L xs s1 hxs_len hxs_le hlen1 hok1 hout1' hmem1 hbd1
    have h2V : 2 ≤ valBound L := by have := hV_ge L; omega
    obtain ⟨hbd', kP, hkP, hxP⟩ := P.toImp_execInV hok s1 (valBound L) (pMem.eval L) hbd1 h2V hmv hmm
    have hif : (Imp.ifNz (.reg 1) P.toImp .skip).ExecInV s1 (P.exec s1) (pSteps.eval L + 5) (valBound L) (pMem.eval L) :=
      ⟨_, by simp [RExpr.steps]; dsimp only [BImp.steps] at hkP hst; omega,
        Imp.ExecV.ifNz_true hbd1 (by simp [RExpr.maxVal, hok1]; omega) (by simp [RExpr.eval, hok1]) hxP⟩
    refine ⟨P.exec s1, hout', (hrun1.seq (hif.seq (impSeq_nil_execInV hbd' le_rfl))).mono ?_ le_rfl le_rfl⟩
    simp only [pTotal, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ImpState.init]
    omega

/-! ### Compositional Hoare-Style Execution Judgement `BImp.Run` (Zero `metrics` Unfolding!) -/

/-- `P.Run s s' S V M` packages `P.exec s = s'` with exact resource bounds `(S, V, M)`.
    Composing via `Run.seq` / `Run.forLoop` keeps intermediate states opaque and completely
    eliminates exponential `BImp.metrics` unfolding across all reduction stages! -/
structure BImp.Run (P : BImp) (s s' : ImpState) (S V M : ℕ) : Prop where
  exec_eq : P.exec s = s'
  steps_le : P.steps s ≤ S
  maxVal_le : P.maxVal s ≤ V
  maxMem_le : P.maxMem s ≤ M

lemma BImp.Run.mono {P : BImp} {s s' : ImpState} {S1 V1 M1 S2 V2 M2 : ℕ}
    (h : P.Run s s' S1 V1 M1) (hS : S1 ≤ S2) (hV : V1 ≤ V2) (hM : M1 ≤ M2) :
    P.Run s s' S2 V2 M2 :=
  ⟨h.exec_eq, le_trans h.steps_le hS, le_trans h.maxVal_le hV, le_trans h.maxMem_le hM⟩

lemma BImp.Run.of_exists_le {P : BImp} {s s' : ImpState} {S V M : ℕ}
    (h : ∃ k, P.Run s s' k V M ∧ k ≤ S) : P.Run s s' S V M :=
  let ⟨_, hk, hle⟩ := h; hk.mono hle le_rfl le_rfl

lemma BImp.Run.skip (s : ImpState) (V M : ℕ) :
    BImp.skip.Run s s 1 V M :=
  ⟨rfl, le_rfl, Nat.zero_le V, Nat.zero_le M⟩

lemma BImp.Run.seq {p q : BImp} {s s1 s2 : ImpState} {S1 S2 V M : ℕ}
    (hp : p.Run s s1 S1 V M) (hq : q.Run s1 s2 S2 V M) :
    (BImp.seq p q).Run s s2 (S1 + S2) V M := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change q.exec (p.exec s) = s2; rw [hp.exec_eq, hq.exec_eq]
  · change p.steps s + q.steps (p.exec s) ≤ S1 + S2; rw [hp.exec_eq]; exact Nat.add_le_add hp.steps_le hq.steps_le
  · change max (p.maxVal s) (q.maxVal (p.exec s)) ≤ V; rw [hp.exec_eq]; exact max_le hp.maxVal_le hq.maxVal_le
  · change max (p.maxMem s) (q.maxMem (p.exec s)) ≤ M; rw [hp.exec_eq]; exact max_le hp.maxMem_le hq.maxMem_le

lemma BImp.Run.assign {dst : Fin 16} {e : RExpr} {s : ImpState} {v V M : ℕ}
    (hv : e.eval s.regs s.mem = v) (hV : e.maxVal s.regs s.mem ≤ V) :
    (BImp.assign dst e).Run s (s.setReg dst v) (e.steps + 1) V M :=
  ⟨by simp [BImp.exec, hv], le_rfl, hV, Nat.zero_le M⟩

lemma BImp.Run.store {a v : RExpr} {s : ImpState} {idx val V M : ℕ}
    (ha : a.eval s.regs s.mem = idx) (hv : v.eval s.regs s.mem = val)
    (haV : a.maxVal s.regs s.mem ≤ V) (hvV : v.maxVal s.regs s.mem ≤ V) (hM : idx + 1 ≤ M) :
    (BImp.store a v).Run s { s with mem := memWrite s.mem idx val } (a.steps + v.steps + 1) V M :=
  ⟨by simp [BImp.exec, ha, hv], le_rfl, max_le haV hvV, by simpa [BImp.maxMem, BImp.metrics, ha] using hM⟩

lemma BImp.Run.ifNz_true {c : RExpr} {t e : BImp} {s s' : ImpState} {St V M : ℕ}
    (hc : c.eval s.regs s.mem ≠ 0) (hcV : c.maxVal s.regs s.mem ≤ V) (ht : t.Run s s' St V M) :
    (BImp.ifNz c t e).Run s s' (c.steps + St + 1) V M := by
  refine ⟨by simp [BImp.exec, hc, ht.exec_eq], ?_, ?_, ?_⟩
  · dsimp only [BImp.steps, BImp.metrics]; rw [if_pos hc]
    have := ht.steps_le; dsimp only [BImp.steps] at this; omega
  · dsimp only [BImp.maxVal, BImp.metrics]; rw [if_pos hc]
    exact max_le hcV ht.maxVal_le
  · dsimp only [BImp.maxMem, BImp.metrics]; rw [if_pos hc]
    exact ht.maxMem_le

lemma BImp.Run.ifNz_false {c : RExpr} {t e : BImp} {s s' : ImpState} {Se V M : ℕ}
    (hc : c.eval s.regs s.mem = 0) (hcV : c.maxVal s.regs s.mem ≤ V) (he : e.Run s s' Se V M) :
    (BImp.ifNz c t e).Run s s' (c.steps + Se + 1) V M := by
  have hnc : ¬(c.eval s.regs s.mem ≠ 0) := not_not.mpr hc
  refine ⟨by simp [BImp.exec, hc, he.exec_eq], ?_, ?_, ?_⟩
  · dsimp only [BImp.steps, BImp.metrics]; rw [if_neg hnc]
    have := he.steps_le; dsimp only [BImp.steps] at this; omega
  · dsimp only [BImp.maxVal, BImp.metrics]; rw [if_neg hnc]
    exact max_le hcV he.maxVal_le
  · dsimp only [BImp.maxMem, BImp.metrics]; rw [if_neg hnc]
    exact he.maxMem_le

lemma BImp.Run.sqrt {x lo hi mid : Fin 16} {s : ImpState} {v V M : ℕ}
    (hx : s.regs x = v) (hV : (v + 1) ^ 2 + 2 ≤ V) :
    (BImp.sqrt x lo hi mid).Run s
      (((s.setReg lo (Nat.sqrt v)).setReg hi 0).setReg mid 0)
      (40 * (Nat.log 2 (v + 1) + 2) + 5) V M :=
  ⟨by simp [BImp.exec, hx], by simp [BImp.steps, BImp.metrics, hx],
    by simpa [BImp.maxVal, BImp.metrics, hx] using hV, Nat.zero_le M⟩

lemma BImp.Run.writeUnary {src cnt : Fin 16} {s : ImpState} {v V M : ℕ}
    (hv : s.regs src = v) (h1V : 1 ≤ V) :
    (BImp.writeUnary src cnt).Run s
      { s.setReg cnt v with out := s.out ++ encNat v }
      (10 * v + 8) V M :=
  ⟨by simp [BImp.exec, hv], by simp [BImp.steps, BImp.metrics, hv],
    by simpa [BImp.maxVal, BImp.metrics] using h1V, Nat.zero_le M⟩

lemma BImp.Run.forLoop {i limReg : Fin 16} {lim : RExpr} {body : BImp} {s : ImpState}
    {N K V M : ℕ} (Inv : ℕ → ImpState → Prop)
    (hlim : lim.eval s.regs s.mem = N) (hlimV : lim.maxVal s.regs s.mem ≤ V) (hN1 : N + 1 ≤ V)
    (h0 : Inv 0 ((s.setReg limReg N).setReg i 0))
    (hstep : ∀ j < N, ∀ st, Inv j st → ∃ st',
      body.Run st st' K V M ∧ Inv (j + 1) (st'.setReg i (j + 1))) :
    ∃ sf, Inv N sf ∧
      (BImp.forLoop i limReg lim body).Run s sf (lim.steps + 1 + (2 + N * (K + 8) + 4)) V M := by
  let s0 := (s.setReg limReg N).setReg i 0
  have hall : ∀ r ≤ N, Inv r (forLoopExec i body.exec r 0 s0) := by
    have h := forLoopExec_all i body.exec Inv N 0 s0 h0 (fun r hr st hinv => by
      simp only [Nat.zero_add] at hinv ⊢
      obtain ⟨st', hrun, hinv'⟩ := hstep r hr st hinv
      rwa [hrun.exec_eq])
    simpa using h
  have hfb := forLoopBounds_le i body.exec body.metrics N 0 s0 K V M (fun r hr => by
    obtain ⟨st', hrun, _⟩ := hstep r hr (forLoopExec i body.exec r 0 s0) (hall r (by omega))
    exact ⟨hrun.steps_le, hrun.maxVal_le, hrun.maxMem_le⟩)
  refine ⟨forLoopExec i body.exec N 0 s0, hall N le_rfl, ?_, ?_, ?_, ?_⟩
  · simp [BImp.exec, hlim, s0]
  · simp only [BImp.steps, BImp.metrics, hlim]
    have hmul : N * ((forLoopBounds i body.exec body.metrics N 0 s0).1 + 8) ≤ N * (K + 8) :=
      Nat.mul_le_mul_left N (by omega)
    dsimp only [s0] at hmul
    omega
  · simp only [BImp.maxVal, BImp.metrics, hlim]
    exact max_le (max_le hlimV hN1) hfb.2.1
  · simp only [BImp.maxMem, BImp.metrics, hlim]
    exact hfb.2.2

/-- `BImp.Run`-powered wrapper for `bimpNatListStage_polyTimeComputable`. -/
theorem bimpNatListStage_run_polyTimeComputable (f : List ℕ → List ℕ) (P : BImp)
    (hok : P.ok = true) (pSteps pBits pMem : Polynomial ℕ) (valBound : ℕ → ℕ)
    (hV_ge : ∀ L, 2 ^ (L + 1) + 2 ≤ valBound L)
    (hM_ge : ∀ L, L ≤ pMem.eval L)
    (hbits : ∀ L v, v ≤ valBound L → (bitsOfNat v).length ≤ pBits.eval L)
    (hP : ∀ (L : ℕ) (xs : List ℕ) (st : ImpState),
      xs.length ≤ L → (∀ x ∈ xs, x < 2 ^ L) →
      st.regs 0 = xs.length → st.regs 1 = 1 → st.out = [] →
      (∀ j (hj : j < xs.length), memRead st.mem j = xs[j]) →
      st.ValBounded (valBound L) (pMem.eval L) →
      ∃ st' : ImpState,
        P.Run st st' (pSteps.eval L) (valBound L) (pMem.eval L) ∧
        st'.out = [] ∧
        st'.regs 14 = (f xs).length ∧
        st'.regs 13 + (f xs).length ≤ valBound L ∧ st'.regs 13 + (f xs).length ≤ pMem.eval L ∧
        (f xs).length ≤ pSteps.eval L ∧
        ∀ j (hj : j < (f xs).length), memRead st'.mem (st'.regs 13 + j) = (f xs)[j]) :
    PolyTimeComputable (liftNatListFn f) := by
  refine bimpNatListStage_polyTimeComputable f P hok pSteps pBits pMem valBound hV_ge hM_ge hbits ?_
  intro L xs st hlen hlt hr0 hr1 hout hmem hbd
  obtain ⟨st', hrun, hout', hr14, hBV, hBM, hfL, hmem'⟩ := hP L xs st hlen hlt hr0 hr1 hout hmem hbd
  rw [hrun.exec_eq]
  exact ⟨hout', hrun.steps_le, hrun.maxVal_le, hrun.maxMem_le, hr14, hBV, hBM, hfL, hmem'⟩

/-- `BImp.Run`-powered wrapper for `bimpUnaryOutStage_polyTimeComputable`. -/
theorem bimpUnaryOutStage_run_polyTimeComputable (f : List ℕ → Str) (P : BImp)
    (hok : P.ok = true) (pSteps pBits pMem : Polynomial ℕ) (valBound : ℕ → ℕ)
    (hV_ge : ∀ L, L + 2 ≤ valBound L)
    (hM_ge : ∀ L, L ≤ pMem.eval L)
    (hbits : ∀ L v, v ≤ valBound L → (bitsOfNat v).length ≤ pBits.eval L)
    (hP : ∀ (L : ℕ) (xs : List ℕ) (st : ImpState),
      xs.length ≤ L → (∀ x ∈ xs, x ≤ L) →
      st.regs 0 = xs.length → st.regs 1 = 1 → st.out = [] →
      (∀ j (hj : j < xs.length), memRead st.mem j = xs[j]) →
      st.ValBounded (valBound L) (pMem.eval L) →
      ∃ st' : ImpState,
        P.Run st st' (pSteps.eval L) (valBound L) (pMem.eval L) ∧
        st'.out = f xs) :
    PolyTimeComputable (fun s : Str => match parseAllUnary s with | some xs => f xs | none => []) := by
  refine bimpUnaryOutStage_polyTimeComputable f P hok pSteps pBits pMem valBound hV_ge hM_ge hbits ?_
  intro L xs st hlen hle hr0 hr1 hout hmem hbd
  obtain ⟨st', hrun, hout'⟩ := hP L xs st hlen hle hr0 hr1 hout hmem hbd
  rw [hrun.exec_eq]
  exact ⟨hout', hrun.steps_le, hrun.maxVal_le, hrun.maxMem_le⟩

/-- `BImp.Run`-powered wrapper for a unary-input, binary-`encNatList`-output stage:
    reads `parseAllUnary s` into `mem[0..xs.length-1]` with `r0 = xs.length`, `r1 = 1`
    (guaranteed `xs.length ≤ L` AND `∀ x ∈ xs, x ≤ L`!), runs `P : BImp` to populate
    `mem[r13 .. r13 + r14 - 1] = f xs`, and writes `encNatList (f xs)` to `st.out`! -/
theorem bimpUnaryToNatListStage_run_polyTimeComputable (f : List ℕ → List ℕ) (P : BImp)
    (hok : P.ok = true) (pSteps pBits pMem : Polynomial ℕ) (valBound : ℕ → ℕ)
    (hV_ge : ∀ L, L + 2 ≤ valBound L)
    (hM_ge : ∀ L, L ≤ pMem.eval L)
    (hbits : ∀ L v, v ≤ valBound L → (bitsOfNat v).length ≤ pBits.eval L)
    (hP : ∀ (L : ℕ) (xs : List ℕ) (st : ImpState),
      xs.length ≤ L → (∀ x ∈ xs, x ≤ L) →
      st.regs 0 = xs.length → st.regs 1 = 1 → st.out = [] →
      (∀ j (hj : j < xs.length), memRead st.mem j = xs[j]) →
      st.ValBounded (valBound L) (pMem.eval L) →
      ∃ st' : ImpState,
        P.Run st st' (pSteps.eval L) (valBound L) (pMem.eval L) ∧
        st'.out = [] ∧
        st'.regs 14 = (f xs).length ∧
        st'.regs 13 + (f xs).length ≤ valBound L ∧ st'.regs 13 + (f xs).length ≤ pMem.eval L ∧
        (f xs).length ≤ pSteps.eval L ∧
        ∀ j (hj : j < (f xs).length), memRead st'.mem (st'.regs 13 + j) = (f xs)[j]) :
    PolyTimeComputable (fun s : Str => match parseAllUnary s with | some xs => encNatList (f xs) | none => []) := by
  let prog : Imp := impSeq [
    impReadAllUnary 0 1 2 3,
    .ifNz (.reg 1) (impSeq [P.toImp, impWriteNatList 13 14 2 3 4]) .skip
  ]
  have hdok : prog.depthOk :=
    ⟨impReadAllUnary_depthOk 0 1 2 3,
      ⟨by simp [RExpr.depth], ⟨P.toImp_depthOk hok, impWriteNatList_depthOk 13 14 2 3 4, trivial⟩, trivial⟩, trivial⟩
  let pTotal : Polynomial ℕ :=
    pSteps + (pSteps + Polynomial.C 1) * (Polynomial.C 15 * pBits + Polynomial.C 30) +
      Polynomial.C 25 * Polynomial.X + Polynomial.C 60
  refine prog.polyTimeComputable_bits hdok _ pTotal pBits pMem valBound hbits (fun s => ?_)
  set L := s.length
  have hbd0 : (ImpState.init s).ValBounded (valBound L) (pMem.eval L) :=
    ⟨fun _ => Nat.zero_le _, by simp [ImpState.init], fun _ h => nomatch h⟩
  obtain ⟨s1, hout1, hbd1, hrun1, hparse⟩ := impReadAllUnary_execInV
    (rLen := 0) (rOk := 1) (rCnt := 2) (rC := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hbd0 (hV_ge L) (hM_ge L)
  simp only [ImpState.init] at hparse
  cases hpa : parseAllUnary s with
  | none =>
    rw [hpa] at hparse
    have hif : (Imp.ifNz (.reg 1) (impSeq [P.toImp, impWriteNatList 13 14 2 3 4]) .skip).ExecInV
        s1 s1 4 (valBound L) (pMem.eval L) :=
      ⟨_, by simp [RExpr.steps], Imp.ExecV.ifNz_false hbd1 (by simp [RExpr.maxVal, hparse])
        (by simp [RExpr.eval, hparse]) (.skip hbd1)⟩
    refine ⟨s1, hout1, (hrun1.seq (hif.seq (impSeq_nil_execInV hbd1 le_rfl))).mono ?_ le_rfl le_rfl⟩
    simp only [pTotal, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ImpState.init]
    omega
  | some xs =>
    rw [hpa] at hparse
    rcases hparse with ⟨hok1, hlen1, hmem1, _⟩
    obtain ⟨hxs_len, hxs_le⟩ := parseAllUnary_bounds hpa
    obtain ⟨s2, hrunP, hout2, hr14, hBV, hBM, hfL, hmem2⟩ := hP L xs s1 hxs_len hxs_le hlen1 hok1 hout1 hmem1 hbd1
    have h2V : 2 ≤ valBound L := by have := hV_ge L; omega
    obtain ⟨hbd2, kP, hkP, hxP⟩ := P.toImp_execInV hok s1 (valBound L) (pMem.eval L) hbd1 h2V hrunP.maxVal_le hrunP.maxMem_le
    rw [hrunP.exec_eq] at hbd2 hxP
    obtain ⟨val', hval'V, hwr⟩ := impWriteNatList_execInV
      (rBase := 13) (rLen := 14) (rIdx := 2) (rVal := 3) (rTmp := 4) (B := s2.regs 13) (xs := f xs)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      hbd2 h2V rfl hr14 hmem2 hBV hBM
    let s3 : ImpState :=
      { ((s2.setReg 2 (f xs).length).setReg 3 val').setReg 4 0 with out := s2.out ++ encNatList (f xs) }
    have hbd3 : s3.ValBounded (valBound L) (pMem.eval L) :=
      ((hbd2.setReg (by omega)).setReg hval'V).setReg (Nat.zero_le _)
    have hP_in : P.toImp.ExecInV s1 s2 (pSteps.eval L) (valBound L) (pMem.eval L) :=
      ⟨kP, le_trans hkP hrunP.steps_le, hxP⟩
    rcases hP_in.seq (hwr.seq (impSeq_nil_execInV hbd3 le_rfl)) with ⟨ki, hki, hxi⟩
    have hif : (Imp.ifNz (.reg 1) (impSeq [P.toImp, impWriteNatList 13 14 2 3 4]) .skip).ExecInV
        s1 s3 (ki + 5) (valBound L) (pMem.eval L) :=
      ⟨_, by simp [RExpr.steps]; omega, Imp.ExecV.ifNz_true hbd1
        (by simp [RExpr.maxVal, hok1]; omega) (by simp [RExpr.eval, hok1]) hxi⟩
    have hbitsV : (bitsOfNat (valBound L)).length ≤ pBits.eval L := hbits L (valBound L) le_rfl
    have hmul : ((f xs).length + 1) * (15 * (bitsOfNat (valBound L)).length + 30) ≤
        (pSteps.eval L + 1) * (15 * pBits.eval L + 30) :=
      Nat.mul_le_mul (by omega) (by omega)
    refine ⟨s3, by simp [s3, hout2, ImpState.setReg], (hrun1.seq (hif.seq (impSeq_nil_execInV hbd3 le_rfl))).mono ?_ le_rfl le_rfl⟩
    simp only [pTotal, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ImpState.init]
    dsimp only [L] at hmul hki ⊢
    omega

/-- Push a single expression `e` to output buffer `mem[r13 + r14]` and increment `r14`. -/
def pushOut (e : RExpr) : BImp :=
  .seq (.store (.add (.reg 13) (.reg 14)) e) (.assign 14 (.add (.reg 14) (.const 1)))

lemma pushOut_ok (e : RExpr) (hd : e.depth ≤ 7) : (pushOut e).ok = true := by
  simp [pushOut, BImp.ok, RExpr.depth, hd]

lemma pushOut_writesReg (e : RExpr) (r : Fin 16) : (pushOut e).writesReg r = (14 == r) := by
  simp [pushOut, BImp.writesReg]

lemma pushOut_run {e : RExpr} {s : ImpState} {base len val V M : ℕ}
    (hr13 : s.regs 13 = base) (hr14 : s.regs 14 = len)
    (he : e.eval s.regs s.mem = val) (heV : e.maxVal s.regs s.mem ≤ V)
    (hblV : base + len + 1 ≤ V) (hblM : base + len + 1 ≤ M) :
    (pushOut e).Run s
      ({ s with mem := memWrite s.mem (base + len) val }.setReg 14 (len + 1))
      (e.steps + 8) V M := by
  have h1 : (BImp.store (.add (.reg 13) (.reg 14)) e).Run s
      { s with mem := memWrite s.mem (base + len) val } (3 + e.steps + 1) V M :=
    BImp.Run.store (by simp [RExpr.eval, hr13, hr14]) he
      (by simp only [RExpr.maxVal, RExpr.eval, hr13, hr14]; omega) heV hblM
  have h2 : (BImp.assign 14 (.add (.reg 14) (.const 1))).Run
      { s with mem := memWrite s.mem (base + len) val }
      ({ s with mem := memWrite s.mem (base + len) val }.setReg 14 (len + 1)) 4 V M :=
    BImp.Run.assign (by simp [RExpr.eval, hr14]) (by simp only [RExpr.maxVal, RExpr.eval, hr14]; omega)
  exact (h1.seq h2).mono (by omega) le_rfl le_rfl

end ImpRAM


end QMC.QMA
