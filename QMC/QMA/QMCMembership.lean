import Mathlib.Tactic
import QMC.QMA.QMCProblem
import QMC.QMA.PolyRAM
import QMC.QMA.GateCompilers
import QMC.Reduction.MainTheorem

/-!
# Exact Two-Way Reductions and Non-Vacuous `QMA` Membership for Unit-Weight Induced Triangular-Lattice Heisenberg & Quantum Max Cut

Proves completely (using only Lean's standard core foundations):
1. `heisenberg_reduces_qmc : PromiseReduces UnitInducedHeisenbergProblem UnitInducedQMCProblem`
2. `qmc_reduces_heisenberg : PromiseReduces UnitInducedQMCProblem UnitInducedHeisenbergProblem`
3. `unitInducedHeisenberg_mem_QMA : UnitInducedHeisenbergProblem ∈ QMAPerfectCompleteness.Main.QMA`
4. `unitInducedQMC_mem_QMA : UnitInducedQMCProblem ∈ QMAPerfectCompleteness.Main.QMA`
-/

set_option maxHeartbeats 400000

namespace QMC.QMA

open Matrix BigOperators
open scoped ComplexOrder Kronecker
open QAlgorithms.Complexity QMAPerfectCompleteness.Main
open QMC.Spin QMC.Routing QMC.Reduction QMC.QMA.PolyRAM QMC.QMA.GateCompilers

/-! ## Section 1: Hoare-Style `RAMProg` Combinators, Parser & Edge Enumerator -/

section RAMHoare

variable {R : ℕ}

/-- Value-boundedness invariant on `RAMState R`: every register and memory cell is `≤ V`,
    and `mem.length ≤ M`. Immediately implies `RAMState.Bounded V M` via `bitsOfNat_length_le`. -/
def ValBounded (s : RAMState R) (V M : ℕ) : Prop :=
  (∀ i, s.regs i ≤ V) ∧ s.mem.length ≤ M ∧ (∀ v ∈ s.mem, v ≤ V)

lemma ValBounded.toBounded {s : RAMState R} {V M : ℕ} (h : ValBounded s V M) :
    s.Bounded V M :=
  ⟨fun i => (bitsOfNat_length_le _).trans (h.1 i),
   h.2.1,
   fun v hv => (bitsOfNat_length_le _).trans (h.2.2 v hv)⟩

lemma ValBounded.init (x : Str) (V M : ℕ) : ValBounded (RAMState.init (R := R) x) V M :=
  ⟨fun _ => Nat.zero_le V, Nat.zero_le M, by simp [RAMState.init]⟩

lemma ValBounded.mono {s : RAMState R} {V1 V2 M1 M2 : ℕ}
    (h : ValBounded s V1 M1) (hV : V1 ≤ V2) (hM : M1 ≤ M2) : ValBounded s V2 M2 :=
  ⟨fun i => (h.1 i).trans hV, h.2.1.trans hM, fun v hv => (h.2.2 v hv).trans hV⟩

lemma ValBounded.setReg {s : RAMState R} {r : Fin R} {v V M : ℕ}
    (h : ValBounded s V M) (hv : v ≤ V) : ValBounded (s.setReg r v) V M := by
  refine ⟨fun i => ?_, h.2.1, h.2.2⟩
  dsimp only [RAMState.setReg]
  by_cases hi : i = r
  · subst hi; simp [hv]
  · simp [Function.update_of_ne hi, h.1 i]

@[simp] lemma setReg_regs (s : RAMState R) (r : Fin R) (v : ℕ) (r' : Fin R) :
    (s.setReg r v).regs r' = if r'.val = r.val then v else s.regs r' := by
  simp [RAMState.setReg, Function.update_apply, Fin.ext_iff]

@[simp] lemma setReg_mem (s : RAMState R) (r : Fin R) (v : ℕ) :
    (s.setReg r v).mem = s.mem := rfl

@[simp] lemma setReg_inp (s : RAMState R) (r : Fin R) (v : ℕ) :
    (s.setReg r v).inp = s.inp := rfl

@[simp] lemma setReg_out (s : RAMState R) (r : Fin R) (v : ℕ) :
    (s.setReg r v).out = s.out := rfl

lemma ValBounded.readInp {s : RAMState R} {r : Fin R} {V M : ℕ}
    (h : ValBounded s V M) (hV : 2 ≤ V) :
    ValBounded { s with regs := Function.update s.regs r (readInpVal s.inp), inp := s.inp.tail } V M := by
  refine ⟨fun i => ?_, h.2.1, h.2.2⟩
  by_cases hi : i = r
  · subst hi
    simp only [Function.update_self]
    cases s.inp with
    | nil => simp [readInpVal]
    | cons b bs => cases b <;> simp [readInpVal] <;> omega
  · simp [Function.update_of_ne hi, h.1 i]

lemma memRead_le_of_valBounded {s : RAMState R} {V M : ℕ} (h : ValBounded s V M) (i : ℕ) :
    memRead s.mem i ≤ V := by
  unfold memRead
  by_cases hi : i < s.mem.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h.2.2 _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    exact Nat.zero_le V

lemma memWrite_mem_le {mem : List ℕ} {idx v V : ℕ}
    (hmem : ∀ x ∈ mem, x ≤ V) (hv : v ≤ V) :
    ∀ x ∈ memWrite mem idx v, x ≤ V := by
  unfold memWrite
  intro x hx
  split_ifs at hx with h
  · rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    have hlen : i < mem.length := by simpa using hi
    rw [List.getElem_set]
    split_ifs
    · exact hv
    · exact hmem _ (List.getElem_mem hlen)
  · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with (hx | ⟨_, rfl⟩) | rfl
    · exact hmem x hx
    · exact Nat.zero_le V
    · exact hv

lemma ValBounded.storeArr {s : RAMState R} {addr val : Fin R} {V M : ℕ}
    (h : ValBounded s V M) (hidx : s.regs addr < M) :
    ValBounded { s with mem := memWrite s.mem (s.regs addr) (s.regs val) } V M := by
  refine ⟨h.1, ?_, memWrite_mem_le h.2.2 (h.1 val)⟩
  rw [memWrite_length]
  have hlen := h.2.1
  omega

/-- Combined execution + value-boundedness predicate. -/
def ExecVB (P : RAMProg R) (s s' : RAMState R) (steps V M : ℕ) : Prop :=
  ValBounded s' V M ∧ P.ExecIn s s' steps V M

/-- Hoare-style existential execution specification: prevents nested `let`-term blowup! -/
def HSpec (P : RAMProg R) (s : RAMState R) (Post : RAMState R → Prop) (k V M : ℕ) : Prop :=
  ∃ s', Post s' ∧ ExecVB P s s' k V M

lemma ExecVB.mono {P : RAMProg R} {s s' : RAMState R} {k1 k2 V1 V2 M1 M2 : ℕ}
    (h : ExecVB P s s' k1 V1 M1) (hk : k1 ≤ k2) (hV : V1 ≤ V2) (hM : M1 ≤ M2) :
    ExecVB P s s' k2 V2 M2 :=
  ⟨h.1.mono hV hM, h.2.mono hk hV hM⟩

lemma ExecVB.seq {P Q : RAMProg R} {s sMid s' : RAMState R} {k1 k2 V M : ℕ}
    (h1 : ExecVB P s sMid k1 V M) (h2 : ExecVB Q sMid s' k2 V M) :
    ExecVB (.seq P Q) s s' (k1 + k2) V M :=
  ⟨h2.1, h1.2.seq h2.2⟩

lemma HSpec.weaken {P : RAMProg R} {s : RAMState R} {Post1 Post2 : RAMState R → Prop}
    {k1 k2 V1 V2 M1 M2 : ℕ}
    (h : HSpec P s Post1 k1 V1 M1)
    (hp : ∀ s', Post1 s' → ValBounded s' V1 M1 → Post2 s')
    (hk : k1 ≤ k2) (hV : V1 ≤ V2) (hM : M1 ≤ M2) :
    HSpec P s Post2 k2 V2 M2 := by
  obtain ⟨s', hpost, hex⟩ := h
  exact ⟨s', hp s' hpost hex.1, hex.mono hk hV hM⟩

lemma HSpec.seq {P Q : RAMProg R} {s : RAMState R} {Mid Post : RAMState R → Prop}
    {k1 k2 V M : ℕ}
    (h1 : HSpec P s Mid k1 V M)
    (h2 : ∀ s1, Mid s1 → ValBounded s1 V M → HSpec Q s1 Post k2 V M) :
    HSpec (.seq P Q) s Post (k1 + k2) V M := by
  obtain ⟨s1, hm1, he1⟩ := h1
  obtain ⟨s2, hp2, he2⟩ := h2 s1 hm1 he1.1
  exact ⟨s2, hp2, he1.seq he2⟩

lemma HSpec.seq_bound {P Q : RAMProg R} {s : RAMState R} {Mid Post : RAMState R → Prop}
    {k1 k2 k V M : ℕ} (hk : k1 + k2 ≤ k)
    (h1 : HSpec P s Mid k1 V M)
    (h2 : ∀ s1, Mid s1 → ValBounded s1 V M → HSpec Q s1 Post k2 V M) :
    HSpec (.seq P Q) s Post k V M :=
  (HSpec.seq h1 h2).weaken (fun _ h _ => h) hk le_rfl le_rfl

lemma HSpec.skip {s : RAMState R} {V M : ℕ} (hs : ValBounded s V M) :
    HSpec (.skip : RAMProg R) s (· = s) 1 V M :=
  ⟨s, rfl, hs, 1, le_rfl, .skip hs.toBounded⟩

lemma HSpec.setConst {s : RAMState R} {dst : Fin R} {val V M : ℕ}
    (hs : ValBounded s V M) (hv : val ≤ V) :
    HSpec (.setConst dst val) s (fun s' => s' = s.setReg dst val) 1 V M :=
  have hs' := hs.setReg hv
  ⟨s.setReg dst val, rfl, hs', 1, le_rfl, .setConst hs.toBounded hs'.toBounded⟩

lemma HSpec.copy {s : RAMState R} {src dst : Fin R} {V M : ℕ}
    (hs : ValBounded s V M) :
    HSpec (.copy src dst) s (fun s' => s' = s.setReg dst (s.regs src)) 1 V M :=
  ⟨s.setReg dst (s.regs src), rfl, hs.setReg (hs.1 src), 1, le_rfl, .copy hs.toBounded⟩

lemma HSpec.add {s : RAMState R} {a b dst : Fin R} {V M : ℕ}
    (hs : ValBounded s V M) (hv : s.regs a + s.regs b ≤ V) :
    HSpec (.add a b dst) s (fun s' => s' = s.setReg dst (s.regs a + s.regs b)) 1 V M :=
  have hs' := hs.setReg hv
  ⟨s.setReg dst (s.regs a + s.regs b), rfl, hs', 1, le_rfl, .add hs.toBounded hs'.toBounded⟩

lemma HSpec.sub {s : RAMState R} {a b dst : Fin R} {V M : ℕ}
    (hs : ValBounded s V M) :
    HSpec (.sub a b dst) s (fun s' => s' = s.setReg dst (s.regs a - s.regs b)) 1 V M :=
  have hs' := hs.setReg ((Nat.sub_le _ _).trans (hs.1 a))
  ⟨s.setReg dst (s.regs a - s.regs b), rfl, hs', 1, le_rfl, .sub hs.toBounded hs'.toBounded⟩

lemma HSpec.mul {s : RAMState R} {a b dst : Fin R} {V M : ℕ}
    (hs : ValBounded s V M) (hv : s.regs a * s.regs b ≤ V) :
    HSpec (.mul a b dst) s (fun s' => s' = s.setReg dst (s.regs a * s.regs b)) 1 V M :=
  have hs' := hs.setReg hv
  ⟨s.setReg dst (s.regs a * s.regs b), rfl, hs', 1, le_rfl, .mul hs.toBounded hs'.toBounded⟩

lemma HSpec.div {s : RAMState R} {a b dst : Fin R} {V M : ℕ}
    (hs : ValBounded s V M) :
    HSpec (.div a b dst) s (fun s' => s' = s.setReg dst (s.regs a / s.regs b)) 1 V M :=
  have hs' := hs.setReg ((Nat.div_le_self _ _).trans (hs.1 a))
  ⟨s.setReg dst (s.regs a / s.regs b), rfl, hs', 1, le_rfl, .div hs.toBounded hs'.toBounded⟩

lemma HSpec.mod {s : RAMState R} {a b dst : Fin R} {V M : ℕ}
    (hs : ValBounded s V M) :
    HSpec (.mod a b dst) s (fun s' => s' = s.setReg dst (s.regs a % s.regs b)) 1 V M :=
  have hs' := hs.setReg ((Nat.mod_le _ _).trans (hs.1 a))
  ⟨s.setReg dst (s.regs a % s.regs b), rfl, hs', 1, le_rfl, .mod hs.toBounded hs'.toBounded⟩

lemma HSpec.lt {s : RAMState R} {a b dst : Fin R} {V M : ℕ}
    (hs : ValBounded s V M) (hV : 1 ≤ V) :
    HSpec (.lt a b dst) s
      (fun s' => s' = s.setReg dst (if s.regs a < s.regs b then 1 else 0)) 1 V M :=
  have hs' := hs.setReg (by split_ifs <;> omega)
  ⟨s.setReg dst (if s.regs a < s.regs b then 1 else 0), rfl, hs', 1, le_rfl,
    .lt hs.toBounded hs'.toBounded⟩

lemma HSpec.eq {s : RAMState R} {a b dst : Fin R} {V M : ℕ}
    (hs : ValBounded s V M) (hV : 1 ≤ V) :
    HSpec (.eq a b dst) s
      (fun s' => s' = s.setReg dst (if s.regs a = s.regs b then 1 else 0)) 1 V M :=
  have hs' := hs.setReg (by split_ifs <;> omega)
  ⟨s.setReg dst (if s.regs a = s.regs b then 1 else 0), rfl, hs', 1, le_rfl,
    .eq hs.toBounded hs'.toBounded⟩

lemma HSpec.loadArr {s : RAMState R} {addr dst : Fin R} {V M : ℕ}
    (hs : ValBounded s V M) :
    HSpec (.loadArr addr dst) s (fun s' => s' = s.setReg dst (memRead s.mem (s.regs addr))) 1 V M :=
  ⟨s.setReg dst (memRead s.mem (s.regs addr)), rfl,
    hs.setReg (memRead_le_of_valBounded hs _), 1, le_rfl, .loadArr hs.toBounded⟩

lemma HSpec.storeArr {s : RAMState R} {addr val : Fin R} {V M : ℕ}
    (hs : ValBounded s V M) (hidx : s.regs addr < M) :
    HSpec (.storeArr addr val) s
      (fun s' => s' = { s with mem := memWrite s.mem (s.regs addr) (s.regs val) }) 1 V M :=
  have hs' := hs.storeArr hidx
  ⟨{ s with mem := memWrite s.mem (s.regs addr) (s.regs val) }, rfl, hs', 1, le_rfl,
    .storeArr hs.toBounded hs'.toBounded⟩

lemma HSpec.readInp {s : RAMState R} {dst : Fin R} {V M : ℕ}
    (hs : ValBounded s V M) (hV : 2 ≤ V) :
    HSpec (.readInp dst) s
      (fun s' => s' = { s with regs := Function.update s.regs dst (readInpVal s.inp),
                               inp := s.inp.tail }) 1 V M :=
  have hs' := hs.readInp hV
  ⟨_, rfl, hs', 1, le_rfl, .readInp hs.toBounded hs'.toBounded⟩

lemma HSpec.writeOut {s : RAMState R} {src : Fin R} {V M : ℕ}
    (hs : ValBounded s V M) :
    HSpec (.writeOut src) s
      (fun s' => s' = { s with out := s.out ++ [decide (s.regs src ≠ 0)] }) 1 V M :=
  ⟨_, rfl, hs, 1, le_rfl, .writeOut hs.toBounded⟩

lemma HSpec.ifNz_true (cond : Fin R) (thn els : RAMProg R) {s : RAMState R}
    {Post : RAMState R → Prop} {k V M : ℕ}
    (hc : s.regs cond ≠ 0) (h : HSpec thn s Post k V M) :
    HSpec (.ifNz cond thn els) s Post (k + 1) V M := by
  obtain ⟨s', hp, hvb, m, hm, hex⟩ := h
  exact ⟨s', hp, hvb, m + 1, Nat.add_le_add_right hm 1, .ifNz_true hc hex⟩

lemma HSpec.ifNz_false (cond : Fin R) (thn els : RAMProg R) {s : RAMState R}
    {Post : RAMState R → Prop} {k V M : ℕ}
    (hc : s.regs cond = 0) (h : HSpec els s Post k V M) :
    HSpec (.ifNz cond thn els) s Post (k + 1) V M := by
  obtain ⟨s', hp, hvb, m, hm, hex⟩ := h
  exact ⟨s', hp, hvb, m + 1, Nat.add_le_add_right hm 1, .ifNz_false hc hex⟩

lemma HSpec.whileNz_false (cond : Fin R) (body : RAMProg R) {s : RAMState R} {V M : ℕ}
    (hs : ValBounded s V M) (hc : s.regs cond = 0) :
    HSpec (.whileNz cond body) s (· = s) 1 V M :=
  ⟨s, rfl, hs, 1, le_rfl, .whileNz_false hs.toBounded hc⟩

lemma HSpec.whileNz_true {cond : Fin R} {body : RAMProg R} {s : RAMState R}
    {Mid Post : RAMState R → Prop} {k1 k2 V M : ℕ}
    (hc : s.regs cond ≠ 0)
    (h1 : HSpec body s Mid k1 V M)
    (h2 : ∀ s1, Mid s1 → ValBounded s1 V M → HSpec (.whileNz cond body) s1 Post k2 V M) :
    HSpec (.whileNz cond body) s Post (1 + k1 + k2) V M := by
  obtain ⟨s1, hm1, hvb1, m1, hm1', e1⟩ := h1
  obtain ⟨s2, hp2, hvb2, m2, hm2', e2⟩ := h2 s1 hm1 hvb1
  exact ⟨s2, hp2, hvb2, 1 + m1 + m2, by omega, .whileNz_true hc e1 e2⟩

/-- Sequential composition of a list of `RAMProg R` statements. -/
def seqList : List (RAMProg R) → RAMProg R
  | [] => .skip
  | [P] => P
  | P :: Ps => .seq P (seqList Ps)

/-- State `s'` agrees with `s` on `mem`, `inp`, `out`, and all registers outside `mod`. -/
def OnlyRegs (s s' : RAMState R) (mod : List (Fin R)) : Prop :=
  (∀ r, r ∉ mod → s'.regs r = s.regs r) ∧ s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out

lemma OnlyRegs.refl (s : RAMState R) (mod : List (Fin R)) : OnlyRegs s s mod :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

lemma OnlyRegs.trans {s1 s2 s3 : RAMState R} {m1 m2 : List (Fin R)}
    (h1 : OnlyRegs s1 s2 m1) (h2 : OnlyRegs s2 s3 m2) : OnlyRegs s1 s3 (m1 ++ m2) :=
  ⟨fun r hr => by
      simp only [List.mem_append, not_or] at hr
      exact (h2.1 r hr.2).trans (h1.1 r hr.1),
   h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

lemma OnlyRegs.subset {s s' : RAMState R} {m1 m2 : List (Fin R)}
    (h : OnlyRegs s s' m1) (hsub : ∀ r, r ∈ m1 → r ∈ m2) : OnlyRegs s s' m2 :=
  ⟨fun r hr => h.1 r (fun hm => hr (hsub r hm)), h.2⟩

lemma OnlyRegs.setReg {s : RAMState R} {r : Fin R} {v : ℕ} :
    OnlyRegs s (s.setReg r v) [r] :=
  ⟨fun x hx => by
      simp only [List.mem_singleton] at hx
      simp [RAMState.setReg, Function.update_of_ne hx],
   rfl, rfl, rfl⟩

/-! ### Reusable Subroutines -/

/-- Emit a single constant bit `b : Bool` using scratch register `t`. -/
def emitBitProg (b : Bool) (t : Fin R) : RAMProg R :=
  .seq (.setConst t (if b then 1 else 0)) (.writeOut t)

lemma emitBitProg_hspec {s : RAMState R} {b : Bool} {t : Fin R} {V M : ℕ}
    (hs : ValBounded s V M) (hV : 1 ≤ V) :
    HSpec (emitBitProg b t) s
      (fun s' => (∀ r, r ≠ t → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ++ [b]) 2 V M := by
  refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
    (HSpec.setConst (dst := t) (val := if b then 1 else 0) hs (by cases b <;> (simp; try omega)))
    fun s1 h1 hb1 => ?_
  refine (HSpec.writeOut (src := t) hb1).weaken ?_ le_rfl le_rfl le_rfl
  intro s2 h2 _
  subst h2; subst h1
  refine ⟨fun r hr => by simp [RAMState.setReg, Function.update_of_ne hr], rfl, rfl, ?_⟩
  cases b <;> simp [RAMState.setReg]

/-- Emit `encNat (s.regs src)` using scratch registers `ctr, t` (`ctr ≠ t`). -/
def emitUnaryProg (src ctr t : Fin R) : RAMProg R :=
  seqList [
    .copy src ctr,
    .setConst t 1,
    .whileNz ctr (.seq (.writeOut t) (.sub ctr t ctr)),
    .setConst t 0,
    .writeOut t
  ]

private lemma emitUnaryLoop_hspec {ctr t : Fin R} (hct : ctr ≠ t) {V M : ℕ} :
    ∀ (k : ℕ) (s : RAMState R), ValBounded s V M → s.regs ctr = k → s.regs t = 1 →
    HSpec (.whileNz ctr (.seq (.writeOut t) (.sub ctr t ctr))) s
      (fun s' => (∀ r, r ≠ ctr → s'.regs r = s.regs r) ∧ s'.regs ctr = 0 ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ++ List.replicate k true)
      (3 * k + 1) V M := by
  intro k
  induction k with
  | zero =>
    intro s hs hc _
    refine (HSpec.whileNz_false ctr _ hs hc).weaken ?_ le_rfl le_rfl le_rfl
    intro s' h' _; subst h'; exact ⟨fun _ _ => rfl, hc, rfl, rfl, by simp⟩
  | succ k ih =>
    intro s hs hc ht
    have hbody : HSpec (.seq (.writeOut t) (.sub ctr t ctr)) s
        (fun s1 => (∀ r, r ≠ ctr → s1.regs r = s.regs r) ∧ s1.regs ctr = k ∧
          s1.mem = s.mem ∧ s1.inp = s.inp ∧ s1.out = s.out ++ [true]) 2 V M := by
      refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega) (HSpec.writeOut hs) fun s1 h1 hb1 => ?_
      refine (HSpec.sub (a := ctr) (b := t) (dst := ctr) hb1).weaken ?_ le_rfl le_rfl le_rfl
      intro s2 h2 _
      subst h2; subst h1
      refine ⟨fun r hr => by simp [RAMState.setReg, Function.update_of_ne hr],
        by simp [RAMState.setReg, hc, ht], rfl, rfl, by simp [RAMState.setReg, ht]⟩
    refine (HSpec.whileNz_true (k2 := 3 * k + 1) (hc := by omega) hbody fun s1 h1 hb1 => ?_).weaken
      (fun _ h _ => h) (by omega) le_rfl le_rfl
    have h1t : s1.regs t = 1 := by rw [h1.1 t hct.symm, ht]
    refine (ih s1 hb1 h1.2.1 h1t).weaken ?_ le_rfl le_rfl le_rfl
    intro s2 h2 _
    refine ⟨fun r hr => (h2.1 r hr).trans (h1.1 r hr), h2.2.1,
      h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1, ?_⟩
    rw [h2.2.2.2.2, h1.2.2.2.2, List.append_assoc, List.singleton_append, List.replicate_succ]

lemma emitUnaryProg_hspec {src ctr t : Fin R} (hct : ctr ≠ t) {s : RAMState R} {V M : ℕ}
    (hs : ValBounded s V M) (hV : 1 ≤ V) :
    HSpec (emitUnaryProg src ctr t) s
      (fun s' => (∀ r, r ≠ ctr → r ≠ t → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ++ encNat (s.regs src))
      (3 * s.regs src + 5) V M := by
  unfold emitUnaryProg seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := 3 * s.regs src + 4) (by omega) (HSpec.copy hs) fun s1 h1 hb1 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 3 * s.regs src + 3) (by omega) (HSpec.setConst hb1 hV) fun s2 h2 hb2 => ?_
  have hs2_ctr : s2.regs ctr = s.regs src := by subst h2; subst h1; simp [RAMState.setReg, hct]
  have hs2_t : s2.regs t = 1 := by subst h2; simp [RAMState.setReg]
  refine HSpec.seq_bound (k1 := 3 * s.regs src + 1) (k2 := 2) (by omega)
    (emitUnaryLoop_hspec hct (s.regs src) s2 hb2 hs2_ctr hs2_t) fun s3 h3 hb3 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega) (HSpec.setConst hb3 (Nat.zero_le V)) fun s4 h4 hb4 => ?_
  refine (HSpec.writeOut hb4).weaken ?_ le_rfl le_rfl le_rfl
  intro s5 h5 _
  subst h5; subst h4
  refine ⟨fun r hrc hrt => ?_, ?_, ?_, ?_⟩
  · simp only [RAMState.setReg, Function.update_of_ne hrt]
    rw [h3.1 r hrc]; subst h2; subst h1; simp [RAMState.setReg, Function.update_of_ne, hrc, hrt]
  · simp only [RAMState.setReg]; rw [h3.2.2.1]; subst h2; subst h1; rfl
  · simp only [RAMState.setReg]; rw [h3.2.2.2.1]; subst h2; subst h1; rfl
  · simp only [RAMState.setReg, Function.update_self, ne_eq, not_true_eq_false, decide_false]
    rw [h3.2.2.2.2]; subst h2; subst h1; simp [RAMState.setReg, encNat, List.append_assoc]

/-- Emit `encNat c` for a constant `c : ℕ` using `ctr, t` (`ctr ≠ t`). -/
def emitConstUnaryProg (c : ℕ) (ctr t : Fin R) : RAMProg R :=
  .seq (.setConst ctr c) (emitUnaryProg ctr ctr t)

lemma emitConstUnaryProg_hspec {c : ℕ} {ctr t : Fin R} (hct : ctr ≠ t) {s : RAMState R} {V M : ℕ}
    (hs : ValBounded s V M) (hcV : c ≤ V) (hV : 1 ≤ V) :
    HSpec (emitConstUnaryProg c ctr t) s
      (fun s' => (∀ r, r ≠ ctr → r ≠ t → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ++ encNat c)
      (3 * c + 6) V M := by
  refine HSpec.seq_bound (k1 := 1) (k2 := 3 * c + 5) (by omega) (HSpec.setConst hs hcV) fun s1 h1 hb1 => ?_
  have hs1 : s1.regs ctr = c := by subst h1; simp [RAMState.setReg]
  refine (emitUnaryProg_hspec (src := ctr) hct hb1 hV).weaken ?_ (by omega) le_rfl le_rfl
  intro s2 h2 _
  refine ⟨fun r hrc hrt => ?_, ?_, ?_, ?_⟩
  · rw [h2.1 r hrc hrt]; subst h1; simp [RAMState.setReg, Function.update_of_ne hrc]
  · rw [h2.2.1]; subst h1; rfl
  · rw [h2.2.2.1]; subst h1; rfl
  · rw [h2.2.2.2, hs1]; subst h1; rfl

/-- Parse one unary natural number (`decNat`) from `inp` into `dst`, setting `ok := 1` on success
    and `ok := 0` on malformed input. Uses temporaries `tBit, tEq, tC` (all 5 registers distinct). -/
def readUnaryProg (dst ok tBit tEq tC : Fin R) : RAMProg R :=
  seqList [
    .setConst dst 0,
    .readInp tBit,
    .setConst tC 2,
    .eq tBit tC tEq,
    .whileNz tEq (seqList [
      .setConst tC 1,
      .add dst tC dst,
      .readInp tBit,
      .setConst tC 2,
      .eq tBit tC tEq
    ]),
    .setConst tC 1,
    .eq tBit tC ok
  ]

private lemma readUnaryLoop_hspec {dst tBit tEq tC : Fin R}
    (hdB : dst ≠ tBit) (hdE : dst ≠ tEq) (hdC : dst ≠ tC)
    (hBE : tBit ≠ tEq) (hBC : tBit ≠ tC) (hEC : tEq ≠ tC) {V M : ℕ} (hV2 : 2 ≤ V) :
    ∀ (inp : Str) (acc : ℕ) (s : RAMState R),
      ValBounded s V M → acc + inp.length + 1 ≤ V →
      s.inp = inp → s.regs dst = acc → s.regs tEq = 1 →
      HSpec (.whileNz tEq (seqList [
          .setConst tC 1, .add dst tC dst, .readInp tBit, .setConst tC 2, .eq tBit tC tEq
        ])) s
        (fun s' =>
          (∀ r, r ≠ dst → r ≠ tBit → r ≠ tEq → r ≠ tC → s'.regs r = s.regs r) ∧
          s'.mem = s.mem ∧ s'.out = s.out ∧
          match decNat inp with
          | some (k, rest) => s'.regs dst = acc + k + 1 ∧ s'.regs tBit = 1 ∧ s'.inp = rest
          | none => s'.regs tBit = 0 ∧ s'.inp = [])
        (6 * inp.length + 7) V M := by
  intro inp
  induction inp with
  | nil =>
    intro acc s hs hacc hinp hdst hEq
    have hbody : HSpec (seqList [
        .setConst tC 1, .add dst tC dst, .readInp tBit, .setConst tC 2, .eq tBit tC tEq
      ]) s (fun s5 =>
        (∀ r, r ≠ dst → r ≠ tBit → r ≠ tEq → r ≠ tC → s5.regs r = s.regs r) ∧
        s5.mem = s.mem ∧ s5.out = s.out ∧ s5.inp = [] ∧ s5.regs tBit = 0 ∧ s5.regs tEq = 0) 5 V M := by
      unfold seqList
      refine HSpec.seq_bound (k1 := 1) (k2 := 4) (by omega)
        (HSpec.setConst (dst := tC) (val := 1) hs (by omega)) fun s1 h1 hb1 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 3) (by omega)
        (HSpec.add hb1 (by subst h1; simp [RAMState.setReg, hdC, hdst]; omega)) fun s2 h2 hb2 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega) (HSpec.readInp hb2 hV2) fun s3 h3 hb3 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
        (HSpec.setConst (dst := tC) (val := 2) hb3 hV2) fun s4 h4 hb4 => ?_
      refine (HSpec.eq hb4 (by omega)).weaken ?_ le_rfl le_rfl le_rfl
      intro s5 h5 _
      subst h5; subst h4; subst h3; subst h2; subst h1
      refine ⟨fun r hrd hrB hrE hrC => by simp [RAMState.setReg, Function.update_of_ne, hrd, hrB, hrE, hrC],
        rfl, rfl, by simp [RAMState.setReg, hinp],
        by simp [RAMState.setReg, Function.update_of_ne, hBE, hBC, hinp, readInpVal],
        by simp [RAMState.setReg, Function.update_of_ne, hBC, hinp, readInpVal]⟩
    refine (HSpec.whileNz_true (k2 := 1) (hc := by omega) hbody fun s5 h5 hb5 => ?_).weaken
      (fun _ h _ => h) (by omega) le_rfl le_rfl
    refine (HSpec.whileNz_false tEq _ hb5 h5.2.2.2.2.2).weaken ?_ le_rfl le_rfl le_rfl
    intro s6 h6 _; subst h6
    exact ⟨h5.1, h5.2.1, h5.2.2.1, by simp [decNat, h5.2.2.2.2.1, h5.2.2.2.1]⟩
  | cons b rest ih =>
    intro acc s hs hacc hinp hdst hEq
    have hbody : HSpec (seqList [
        .setConst tC 1, .add dst tC dst, .readInp tBit, .setConst tC 2, .eq tBit tC tEq
      ]) s (fun s5 =>
        (∀ r, r ≠ dst → r ≠ tBit → r ≠ tEq → r ≠ tC → s5.regs r = s.regs r) ∧
        s5.mem = s.mem ∧ s5.out = s.out ∧ s5.inp = rest ∧
        s5.regs dst = acc + 1 ∧
        s5.regs tBit = (if b then 2 else 1) ∧
        s5.regs tEq = (if b then 1 else 0)) 5 V M := by
      unfold seqList
      refine HSpec.seq_bound (k1 := 1) (k2 := 4) (by omega)
        (HSpec.setConst (dst := tC) (val := 1) hs (by omega)) fun s1 h1 hb1 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 3) (by omega)
        (HSpec.add hb1 (by subst h1; simp [RAMState.setReg, hdC, hdst]; omega)) fun s2 h2 hb2 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega) (HSpec.readInp hb2 hV2) fun s3 h3 hb3 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
        (HSpec.setConst (dst := tC) (val := 2) hb3 hV2) fun s4 h4 hb4 => ?_
      refine (HSpec.eq hb4 (by omega)).weaken ?_ le_rfl le_rfl le_rfl
      intro s5 h5 _
      subst h5; subst h4; subst h3; subst h2; subst h1
      refine ⟨fun r hrd hrB hrE hrC => by simp [RAMState.setReg, Function.update_of_ne, hrd, hrB, hrE, hrC],
        rfl, rfl, by simp [RAMState.setReg, hinp],
        by simp [RAMState.setReg, Function.update_of_ne, hdE, hdC, hdB, hdst],
        by cases b <;> simp [RAMState.setReg, Function.update_of_ne, hBE, hBC, hinp, readInpVal],
        by cases b <;> simp [RAMState.setReg, Function.update_of_ne, hBC, hinp, readInpVal]⟩
    cases b with
    | false =>
      refine (HSpec.whileNz_true (k2 := 1) (hc := by omega) hbody fun s5 h5 hb5 => ?_).weaken
        (fun _ h _ => h) (by dsimp; omega) le_rfl le_rfl
      refine (HSpec.whileNz_false tEq _ hb5 (by simpa using h5.2.2.2.2.2.2)).weaken ?_ le_rfl le_rfl le_rfl
      intro s6 h6 _; subst h6
      refine ⟨h5.1, h5.2.1, h5.2.2.1, ?_⟩
      simp [decNat, h5.2.2.2.2.1, h5.2.2.2.2.2.1, h5.2.2.2.1]
    | true =>
      refine (HSpec.whileNz_true (k2 := 6 * rest.length + 7) (hc := by omega) hbody fun s5 h5 hb5 => ?_).weaken
        (fun _ h _ => h) (by simp; omega) le_rfl le_rfl
      refine (ih (acc + 1) s5 hb5 (by simp at hacc; omega) h5.2.2.2.1 h5.2.2.2.2.1
        (by simpa using h5.2.2.2.2.2.2)).weaken ?_ le_rfl le_rfl le_rfl
      intro s6 h6 _
      refine ⟨fun r hrd hrB hrE hrC => (h6.1 r hrd hrB hrE hrC).trans (h5.1 r hrd hrB hrE hrC),
        h6.2.1.trans h5.2.1, h6.2.2.1.trans h5.2.2.1, ?_⟩
      simp only [decNat]
      cases hdec : decNat rest with
      | none => rw [hdec] at h6; exact h6.2.2.2
      | some kr =>
        rcases kr with ⟨k, tail⟩
        rw [hdec] at h6
        exact ⟨by omega, h6.2.2.2.2.1, h6.2.2.2.2.2⟩

lemma readUnaryProg_hspec {dst ok tBit tEq tC : Fin R}
    (hdo : dst ≠ ok) (hdB : dst ≠ tBit) (hdE : dst ≠ tEq) (hdC : dst ≠ tC)
    (hoB : ok ≠ tBit) (hoE : ok ≠ tEq) (hoC : ok ≠ tC)
    (hBE : tBit ≠ tEq) (hBC : tBit ≠ tC) (hEC : tEq ≠ tC)
    {s : RAMState R} {V M : ℕ}
    (hs : ValBounded s V M) (hV : s.inp.length + 2 ≤ V) :
    HSpec (readUnaryProg dst ok tBit tEq tC) s
      (fun s' =>
        (∀ r, r ≠ dst → r ≠ ok → r ≠ tBit → r ≠ tEq → r ≠ tC → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.out = s.out ∧
        match decNat s.inp with
        | some (k, rest) => s'.regs ok = 1 ∧ s'.regs dst = k ∧ s'.inp = rest
        | none => s'.regs ok = 0)
      (6 * s.inp.length + 14) V M := by
  have hV2 : 2 ≤ V := by omega
  unfold readUnaryProg seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := 6 * s.inp.length + 13) (by omega)
    (HSpec.setConst hs (Nat.zero_le V)) fun s1 h1 hb1 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 6 * s.inp.length + 12) (by omega)
    (HSpec.readInp hb1 hV2) fun s2 h2 hb2 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 6 * s.inp.length + 11) (by omega)
    (HSpec.setConst hb2 hV2) fun s3 h3 hb3 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 6 * s.inp.length + 10) (by omega)
    (HSpec.eq hb3 (by omega)) fun s4 h4 hb4 => ?_
  have hs4_pres : ∀ r, r ≠ dst → r ≠ tBit → r ≠ tEq → r ≠ tC → s4.regs r = s.regs r := by
    intro r hrd hrB hrE hrC; subst h4; subst h3; subst h2; subst h1
    simp [RAMState.setReg, Function.update_of_ne, hrd, hrB, hrE, hrC]
  have hs4_mem : s4.mem = s.mem := by subst h4; subst h3; subst h2; subst h1; rfl
  have hs4_out : s4.out = s.out := by subst h4; subst h3; subst h2; subst h1; rfl
  have hs4_dst : s4.regs dst = 0 := by
    subst h4; subst h3; subst h2; subst h1; simp [RAMState.setReg, Function.update_of_ne, hdE, hdC, hdB]
  have hs4_bit : s4.regs tBit = readInpVal s.inp := by
    subst h4; subst h3; subst h2; subst h1; simp [RAMState.setReg, Function.update_of_ne, hBE, hBC]
  have hs4_eq : s4.regs tEq = (if readInpVal s.inp = 2 then 1 else 0) := by
    subst h4; subst h3; subst h2; subst h1; simp [RAMState.setReg, Function.update_of_ne, hBC]
  have hs4_inp : s4.inp = s.inp.tail := by subst h4; subst h3; subst h2; subst h1; rfl
  cases hinp : s.inp with
  | nil =>
    rw [hinp] at hs4_bit hs4_eq hs4_inp
    simp only [readInpVal, OfNat.zero_ne_ofNat, ↓reduceIte, List.tail_nil] at hs4_bit hs4_eq hs4_inp
    refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega)
      (HSpec.whileNz_false tEq _ hb4 hs4_eq) fun s5 h5 hb5 => ?_
    refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
      (HSpec.setConst (dst := tC) (val := 1) hb5 (by omega)) fun s6 h6 hb6 => ?_
    refine (HSpec.eq hb6 (by omega)).weaken ?_ le_rfl le_rfl le_rfl
    intro s7 h7 _; subst h7; subst h6; subst h5
    refine ⟨fun r hrd hro hrB hrE hrC => ?_, hs4_mem, hs4_out, ?_⟩
    · simp only [RAMState.setReg, Function.update_of_ne hro, Function.update_of_ne hrC]
      exact hs4_pres r hrd hrB hrE hrC
    · simp [decNat, RAMState.setReg, hBC, hs4_bit]
  | cons b rest =>
    cases b with
    | false =>
      rw [hinp] at hs4_bit hs4_eq hs4_inp
      simp only [readInpVal, OfNat.one_ne_ofNat, ↓reduceIte, List.tail_cons] at hs4_bit hs4_eq hs4_inp
      refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega)
        (HSpec.whileNz_false tEq _ hb4 hs4_eq) fun s5 h5 hb5 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
        (HSpec.setConst (dst := tC) (val := 1) hb5 (by omega)) fun s6 h6 hb6 => ?_
      refine (HSpec.eq hb6 (by omega)).weaken ?_ le_rfl le_rfl le_rfl
      intro s7 h7 _; subst h7; subst h6; subst h5
      refine ⟨fun r hrd hro hrB hrE hrC => ?_, hs4_mem, hs4_out, ?_⟩
      · simp only [RAMState.setReg, Function.update_of_ne hro, Function.update_of_ne hrC]
        exact hs4_pres r hrd hrB hrE hrC
      · simp [decNat, RAMState.setReg, hBC, hdo, hdC, hs4_bit, hs4_dst, hs4_inp]
    | true =>
      rw [hinp] at hs4_bit hs4_eq hs4_inp
      simp only [readInpVal, ↓reduceIte, List.tail_cons] at hs4_bit hs4_eq hs4_inp
      refine HSpec.seq_bound (k1 := 6 * rest.length + 7) (k2 := 2) (by simp; omega)
        (readUnaryLoop_hspec hdB hdE hdC hBE hBC hEC hV2 rest 0 s4 hb4
          (by rw [hinp] at hV; simp at hV; omega) hs4_inp hs4_dst hs4_eq) fun s5 h5 hb5 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
        (HSpec.setConst (dst := tC) (val := 1) hb5 (by omega)) fun s6 h6 hb6 => ?_
      refine (HSpec.eq hb6 (by omega)).weaken ?_ le_rfl le_rfl le_rfl
      intro s7 h7 _; subst h7; subst h6
      refine ⟨fun r hrd hro hrB hrE hrC => ?_, h5.2.1.trans hs4_mem, h5.2.2.1.trans hs4_out, ?_⟩
      · simp only [RAMState.setReg, Function.update_of_ne hro, Function.update_of_ne hrC]
        exact (h5.1 r hrd hrB hrE hrC).trans (hs4_pres r hrd hrB hrE hrC)
      · simp only [decNat]
        cases hdec : decNat rest with
        | none =>
          rw [hdec] at h5
          simp [RAMState.setReg, hBC, h5.2.2.2.1]
        | some kr =>
          rcases kr with ⟨k, tail⟩
          rw [hdec] at h5
          refine ⟨by simp [RAMState.setReg, hBC, h5.2.2.2.2.1],
                  by simp [RAMState.setReg, hdo, hdC, h5.2.2.2.1],
                  h5.2.2.2.2.2⟩

/-- Read a single boolean sign bit (`aSign`/`bSign`) from `inp`:
    sets `ok := 1, dst := b.toNat` on `b :: rest`, or `ok := 0` on `[]`. -/
def readSignProg (dst ok tBit tC : Fin R) : RAMProg R :=
  seqList [
    .readInp tBit,
    .ifNz tBit
      (seqList [.setConst ok 1, .setConst tC 1, .sub tBit tC dst])
      (.setConst ok 0)
  ]

lemma readSignProg_hspec {dst ok tBit tC : Fin R}
    (hdo : dst ≠ ok) (hdB : dst ≠ tBit) (hdC : dst ≠ tC)
    (hoB : ok ≠ tBit) (hoC : ok ≠ tC) (hBC : tBit ≠ tC)
    {s : RAMState R} {V M : ℕ} (hs : ValBounded s V M) (hV2 : 2 ≤ V) :
    HSpec (readSignProg dst ok tBit tC) s
      (fun s' =>
        (∀ r, r ≠ dst → r ≠ ok → r ≠ tBit → r ≠ tC → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.out = s.out ∧
        match s.inp with
        | b :: rest => s'.regs ok = 1 ∧ s'.regs dst = b.toNat ∧ s'.inp = rest
        | [] => s'.regs ok = 0)
      6 V M := by
  unfold readSignProg seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := 5) (by omega) (HSpec.readInp hs hV2) fun s1 h1 hb1 => ?_
  cases hinp : s.inp with
  | nil =>
    have hbit : s1.regs tBit = 0 := by subst h1; simp [hinp, readInpVal]
    refine (HSpec.ifNz_false tBit _ _ hbit (HSpec.setConst hb1 (Nat.zero_le V))).weaken
      ?_ (by omega) le_rfl le_rfl
    intro s2 h2 _; subst h2; subst h1
    exact ⟨fun r _ hro hrB _ => by simp [RAMState.setReg, Function.update_of_ne, hro, hrB],
      rfl, rfl, by simp [RAMState.setReg]⟩
  | cons b rest =>
    have hbit : s1.regs tBit = b.toNat + 1 := by subst h1; cases b <;> simp [hinp, readInpVal]
    have hthn : HSpec (seqList [.setConst ok 1, .setConst tC 1, .sub tBit tC dst]) s1
        (fun s' => (∀ r, r ≠ dst → r ≠ ok → r ≠ tBit → r ≠ tC → s'.regs r = s.regs r) ∧
          s'.mem = s.mem ∧ s'.out = s.out ∧ s'.regs ok = 1 ∧ s'.regs dst = b.toNat ∧ s'.inp = rest) 3 V M := by
      unfold seqList
      refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega)
        (HSpec.setConst (dst := ok) (val := 1) hb1 (by omega)) fun s2 h2 hb2 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
        (HSpec.setConst (dst := tC) (val := 1) hb2 (by omega)) fun s3 h3 hb3 => ?_
      refine (HSpec.sub hb3).weaken ?_ le_rfl le_rfl le_rfl
      intro s4 h4 _; subst h4; subst h3; subst h2; subst h1
      refine ⟨fun r hrd hro hrB hrC => by simp [RAMState.setReg, Function.update_of_ne, hrd, hro, hrB, hrC],
        rfl, rfl,
        by simp [RAMState.setReg, Function.update_of_ne, hdo.symm, hoC],
        by simp [RAMState.setReg, Function.update_of_ne, hBC, hoB.symm]; cases b <;> simp [hinp, readInpVal],
        by simp [RAMState.setReg, hinp]⟩
    exact (HSpec.ifNz_true tBit _ _ (by omega) hthn).weaken (fun _ h _ => h) (by omega) le_rfl le_rfl

/-- Check that `inp = []`, setting `ok := 1` if empty and `ok := 0` otherwise. -/
def checkEOFProg (ok tBit : Fin R) : RAMProg R :=
  .seq (.readInp tBit) (.ifNz tBit (.setConst ok 0) (.setConst ok 1))

lemma checkEOFProg_hspec {ok tBit : Fin R} (hoB : ok ≠ tBit)
    {s : RAMState R} {V M : ℕ} (hs : ValBounded s V M) (hV2 : 2 ≤ V) :
    HSpec (checkEOFProg ok tBit) s
      (fun s' => (∀ r, r ≠ ok → r ≠ tBit → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.out = s.out ∧ s'.regs ok = (if s.inp = [] then 1 else 0)) 4 V M := by
  refine HSpec.seq_bound (k1 := 1) (k2 := 3) (by omega) (HSpec.readInp hs hV2) fun s1 h1 hb1 => ?_
  cases hinp : s.inp with
  | nil =>
    have hbit : s1.regs tBit = 0 := by subst h1; simp [hinp, readInpVal]
    refine (HSpec.ifNz_false tBit _ _ hbit (HSpec.setConst hb1 (by omega))).weaken
      ?_ (by omega) le_rfl le_rfl
    intro s2 h2 _; subst h2; subst h1
    exact ⟨fun r hro hrB => by simp [RAMState.setReg, Function.update_of_ne, hro, hrB],
      rfl, rfl, by simp [RAMState.setReg]⟩
  | cons b rest =>
    have hbit : s1.regs tBit ≠ 0 := by subst h1; cases b <;> simp [hinp, readInpVal]
    refine (HSpec.ifNz_true tBit _ _ hbit (HSpec.setConst hb1 (Nat.zero_le V))).weaken
      ?_ (by omega) le_rfl le_rfl
    intro s2 h2 _; subst h2; subst h1
    exact ⟨fun r hro hrB => by simp [RAMState.setReg, Function.update_of_ne, hro, hrB],
      rfl, rfl, by simp [RAMState.setReg]⟩

/-! ### Pure Natural-Number Triangular Adjacency -/

/-- Decidable triangular-lattice adjacency on nonnegative coordinates `(ℕ × ℕ)`. -/
def triAdjNat (x1 y1 x2 y2 : ℕ) : Bool :=
  (decide (x2 = x1 + 1) && decide (y2 = y1)) ||
  (decide (x2 = x1) && decide (y2 = y1 + 1)) ||
  (decide (x1 = x2 + 1) && decide (y2 = y1 + 1)) ||
  (decide (x1 = x2 + 1) && decide (y2 = y1)) ||
  (decide (x2 = x1) && decide (y1 = y2 + 1)) ||
  (decide (x2 = x1 + 1) && decide (y1 = y2 + 1))

lemma triAdjNat_iff_triAdj (x1 y1 x2 y2 : ℕ) :
    triAdjNat x1 y1 x2 y2 = true ↔ triAdj ((x1 : ℤ), (y1 : ℤ)) ((x2 : ℤ), (y2 : ℤ)) := by
  unfold triAdjNat triAdj ptSub dirList
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  omega

/-- Helper: check `a = b ∧ c = d`, setting `res := 1` if true. -/
def checkPairProg (a b c d res t3 t4 : Fin R) : RAMProg R :=
  seqList [.eq a b t3, .eq c d t4, .mul t3 t4 t3, .ifNz t3 (.setConst res 1) .skip]

lemma checkPairProg_hspec {a b c d res t3 t4 : Fin R}
    (hr3 : res ≠ t3) (hr4 : res ≠ t4) (h34 : t3 ≠ t4) (hc3 : c ≠ t3) (hd3 : d ≠ t3)
    {s : RAMState R} {V M : ℕ} (hs : ValBounded s V M) (hV : 1 ≤ V) :
    HSpec (checkPairProg a b c d res t3 t4) s
      (fun s' => OnlyRegs s s' [res, t3, t4] ∧
        s'.regs res = (if s.regs a = s.regs b ∧ s.regs c = s.regs d then 1 else s.regs res))
      6 V M := by
  unfold checkPairProg seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := 5) (by omega) (HSpec.eq hs hV) fun s1 h1 hb1 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 4) (by omega) (HSpec.eq hb1 hV) fun s2 h2 hb2 => ?_
  have hs2_t3 : s2.regs t3 = if s.regs a = s.regs b then 1 else 0 := by
    subst h2; subst h1; simp [RAMState.setReg, h34]
  have hs2_t4 : s2.regs t4 = if s.regs c = s.regs d then 1 else 0 := by
    subst h2; subst h1; simp [RAMState.setReg, hc3, hd3]
  refine HSpec.seq_bound (k1 := 1) (k2 := 3) (by omega)
    (HSpec.mul hb2 (by rw [hs2_t3, hs2_t4]; split_ifs <;> omega)) fun s3 h3 hb3 => ?_
  have hs3_t3 : s3.regs t3 = if s.regs a = s.regs b ∧ s.regs c = s.regs d then 1 else 0 := by
    subst h3; simp only [RAMState.setReg, Function.update_self, hs2_t3, hs2_t4]
    by_cases hab : s.regs a = s.regs b <;> by_cases hcd : s.regs c = s.regs d <;> simp [hab, hcd]
  by_cases hcond : s.regs a = s.regs b ∧ s.regs c = s.regs d
  · refine (HSpec.ifNz_true t3 _ _ (by simp [hs3_t3, hcond]) (HSpec.setConst hb3 hV)).weaken
      ?_ (by omega) le_rfl le_rfl
    intro s4 h4 _; subst h4; subst h3; subst h2; subst h1
    refine ⟨⟨fun r hr => ?_, rfl, rfl, rfl⟩, by simp [hcond, RAMState.setReg]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
  · refine (HSpec.ifNz_false t3 _ _ (by simp [hs3_t3, hcond]) (HSpec.skip hb3)).weaken
      ?_ (by omega) le_rfl le_rfl
    intro s4 h4 _; subst h4; subst h3; subst h2; subst h1
    refine ⟨⟨fun r hr => ?_, rfl, rfl, rfl⟩, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [RAMState.setReg, Function.update_of_ne, hr.2.1, hr.2.2]
    · simp [RAMState.setReg, Function.update_of_ne, hr3, hr4, hcond]

/-- Helper: `dst := src + 1` using `t4 := 1`. -/
def addOneProg (src dst t4 : Fin R) : RAMProg R :=
  .seq (.setConst t4 1) (.add src t4 dst)

lemma addOneProg_hspec {src dst t4 : Fin R} (hs4 : src ≠ t4)
    {s : RAMState R} {V M : ℕ} (hs : ValBounded s V M) (hV1 : 1 ≤ V) (hv : s.regs src + 1 ≤ V) :
    HSpec (addOneProg src dst t4) s
      (fun s' => OnlyRegs s s' [dst, t4] ∧ s'.regs dst = s.regs src + 1) 2 V M := by
  refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
    (HSpec.setConst (dst := t4) (val := 1) hs hV1) fun s1 h1 hb1 => ?_
  refine (HSpec.add hb1 (by subst h1; simp [RAMState.setReg, hs4]; exact hv)).weaken
    ?_ le_rfl le_rfl le_rfl
  intro s2 h2 _; subst h2; subst h1
  refine ⟨⟨fun r hr => ?_, rfl, rfl, rfl⟩, by simp [RAMState.setReg, hs4]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2]

/-- First half of `triAdjProg`: checks directions 1..3. -/
def triAdjPart1 (x1 y1 x2 y2 res t1 t2 t3 t4 : Fin R) : RAMProg R :=
  seqList [
    .setConst res 0,
    addOneProg x1 t1 t4,
    addOneProg y1 t2 t4,
    checkPairProg x2 t1 y2 y1 res t3 t4,
    checkPairProg x2 x1 y2 t2 res t3 t4,
    addOneProg x2 t1 t4,
    checkPairProg x1 t1 y2 t2 res t3 t4
  ]

/-- Second half of `triAdjProg`: checks directions 4..6 (assuming `t1 = x2 + 1`). -/
def triAdjPart2 (x1 y1 x2 y2 res t1 t2 t3 t4 : Fin R) : RAMProg R :=
  seqList [
    checkPairProg x1 t1 y2 y1 res t3 t4,
    addOneProg y2 t2 t4,
    checkPairProg x2 x1 y1 t2 res t3 t4,
    addOneProg x1 t1 t4,
    checkPairProg x2 t1 y1 t2 res t3 t4
  ]

/-- RAM program computing `res := if triAdjNat x1 y1 x2 y2 then 1 else 0`. -/
def triAdjProg (x1 y1 x2 y2 res t1 t2 t3 t4 : Fin R) : RAMProg R :=
  .seq (triAdjPart1 x1 y1 x2 y2 res t1 t2 t3 t4) (triAdjPart2 x1 y1 x2 y2 res t1 t2 t3 t4)

private lemma triAdjPart1_hspec {x1 y1 x2 y2 res t1 t2 t3 t4 : Fin R}
    (hx1r : x1 ≠ res) (hx11 : x1 ≠ t1) (hx12 : x1 ≠ t2) (hx13 : x1 ≠ t3) (hx14 : x1 ≠ t4)
    (hy1r : y1 ≠ res) (hy11 : y1 ≠ t1) (hy12 : y1 ≠ t2) (hy13 : y1 ≠ t3) (hy14 : y1 ≠ t4)
    (hx2r : x2 ≠ res) (hx21 : x2 ≠ t1) (hx22 : x2 ≠ t2) (hx23 : x2 ≠ t3) (hx24 : x2 ≠ t4)
    (hy2r : y2 ≠ res) (hy21 : y2 ≠ t1) (hy22 : y2 ≠ t2) (hy23 : y2 ≠ t3) (hy24 : y2 ≠ t4)
    (hr1 : res ≠ t1) (hr2 : res ≠ t2) (hr3 : res ≠ t3) (hr4 : res ≠ t4)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h14 : t1 ≠ t4) (h23 : t2 ≠ t3) (h24 : t2 ≠ t4) (h34 : t3 ≠ t4)
    {s : RAMState R} {V M : ℕ} (hs : ValBounded s V M) (hV1 : 1 ≤ V)
    (hx1 : s.regs x1 + 1 ≤ V) (hy1 : s.regs y1 + 1 ≤ V) (hx2 : s.regs x2 + 1 ≤ V) :
    HSpec (triAdjPart1 x1 y1 x2 y2 res t1 t2 t3 t4) s
      (fun s' => OnlyRegs s s' [res, t1, t2, t3, t4] ∧
        s'.regs t1 = s.regs x2 + 1 ∧
        s'.regs res = if ((decide (s.regs x2 = s.regs x1 + 1) && decide (s.regs y2 = s.regs y1)) ||
                          (decide (s.regs x2 = s.regs x1) && decide (s.regs y2 = s.regs y1 + 1)) ||
                          (decide (s.regs x1 = s.regs x2 + 1) && decide (s.regs y2 = s.regs y1 + 1)))
                      then 1 else 0) 25 V M := by
  have hkeep : ∀ {s' : RAMState R}, OnlyRegs s s' [res, t1, t2, t3, t4] →
      s'.regs x1 = s.regs x1 ∧ s'.regs y1 = s.regs y1 ∧
      s'.regs x2 = s.regs x2 ∧ s'.regs y2 = s.regs y2 := fun h =>
    ⟨h.1 x1 (by simp [hx1r, hx11, hx12, hx13, hx14]),
     h.1 y1 (by simp [hy1r, hy11, hy12, hy13, hy14]),
     h.1 x2 (by simp [hx2r, hx21, hx22, hx23, hx24]),
     h.1 y2 (by simp [hy2r, hy21, hy22, hy23, hy24])⟩
  have hsub5 : ∀ {a b c : RAMState R} {l : List (Fin R)},
      OnlyRegs a b [res, t1, t2, t3, t4] → OnlyRegs b c l →
      (∀ r ∈ l, r ∈ ([res, t1, t2, t3, t4] : List (Fin R))) →
      OnlyRegs a c [res, t1, t2, t3, t4] := fun h1 h2 hl =>
    (h1.trans h2).subset fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact hr
      · exact hl r hr
  unfold triAdjPart1 seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := 24) (by omega)
    (HSpec.setConst hs (Nat.zero_le V)) fun s0 h0 hb0 => ?_
  have ho0 : OnlyRegs s s0 [res, t1, t2, t3, t4] := by subst h0; exact OnlyRegs.setReg.subset (by simp)
  have hr0 : s0.regs res = 0 := by subst h0; simp [RAMState.setReg]
  refine HSpec.seq_bound (k1 := 2) (k2 := 22) (by omega)
    (addOneProg_hspec hx14 hb0 hV1 (by rw [(hkeep ho0).1]; exact hx1)) fun s1 h1 hb1 => ?_
  have ho1 := hsub5 ho0 h1.1 (by intro r; simp; tauto)
  have ht1_1 : s1.regs t1 = s.regs x1 + 1 := by rw [h1.2, (hkeep ho0).1]
  have hr1_0 : s1.regs res = 0 := by rw [h1.1.1 res (by simp [hr1, hr4]), hr0]
  refine HSpec.seq_bound (k1 := 2) (k2 := 20) (by omega)
    (addOneProg_hspec hy14 hb1 hV1 (by rw [(hkeep ho1).2.1]; exact hy1)) fun s2 h2 hb2 => ?_
  have ho2 := hsub5 ho1 h2.1 (by intro r; simp; tauto)
  have ht1_2 : s2.regs t1 = s.regs x1 + 1 := by rw [h2.1.1 t1 (by simp [h12, h14]), ht1_1]
  have ht2_2 : s2.regs t2 = s.regs y1 + 1 := by rw [h2.2, (hkeep ho1).2.1]
  have hr2_0 : s2.regs res = 0 := by rw [h2.1.1 res (by simp [hr2, hr4]), hr1_0]
  refine HSpec.seq_bound (k1 := 6) (k2 := 14) (by omega)
    (checkPairProg_hspec hr3 hr4 h34 hy23 hy13 hb2 hV1) fun s3 h3 hb3 => ?_
  have ho3 := hsub5 ho2 h3.1 (by intro r; simp; tauto)
  have ht2_3 : s3.regs t2 = s.regs y1 + 1 := by rw [h3.1.1 t2 (by simp [Ne.symm hr2, h23, h24]), ht2_2]
  have hr3_v : s3.regs res = if s.regs x2 = s.regs x1 + 1 ∧ s.regs y2 = s.regs y1 then 1 else 0 := by
    rw [h3.2, (hkeep ho2).2.2.1, ht1_2, (hkeep ho2).2.2.2, (hkeep ho2).2.1, hr2_0]
  refine HSpec.seq_bound (k1 := 6) (k2 := 8) (by omega)
    (checkPairProg_hspec hr3 hr4 h34 hy23 h23 hb3 hV1) fun s4 h4 hb4 => ?_
  have ho4 := hsub5 ho3 h4.1 (by intro r; simp; tauto)
  have ht2_4 : s4.regs t2 = s.regs y1 + 1 := by rw [h4.1.1 t2 (by simp [Ne.symm hr2, h23, h24]), ht2_3]
  have hr4_v : s4.regs res = if s.regs x2 = s.regs x1 ∧ s.regs y2 = s.regs y1 + 1 then 1 else s3.regs res := by
    rw [h4.2, (hkeep ho3).2.2.1, (hkeep ho3).1, (hkeep ho3).2.2.2, ht2_3]
  refine HSpec.seq_bound (k1 := 2) (k2 := 6) (by omega)
    (addOneProg_hspec hx24 hb4 hV1 (by rw [(hkeep ho4).2.2.1]; exact hx2)) fun s5 h5 hb5 => ?_
  have ho5 := hsub5 ho4 h5.1 (by intro r; simp; tauto)
  have ht1_5 : s5.regs t1 = s.regs x2 + 1 := by rw [h5.2, (hkeep ho4).2.2.1]
  have ht2_5 : s5.regs t2 = s.regs y1 + 1 := by rw [h5.1.1 t2 (by simp [Ne.symm h12, h24]), ht2_4]
  have hr5_v : s5.regs res = s4.regs res := h5.1.1 res (by simp [hr1, hr4])
  refine (checkPairProg_hspec hr3 hr4 h34 hy23 h23 hb5 hV1).weaken ?_ le_rfl le_rfl le_rfl
  intro s6 h6 _
  refine ⟨hsub5 ho5 h6.1 (by intro r; simp; tauto), ?_, ?_⟩
  · rw [h6.1.1 t1 (by simp [Ne.symm hr1, h13, h14]), ht1_5]
  · rw [h6.2, (hkeep ho5).1, ht1_5, (hkeep ho5).2.2.2, ht2_5, hr5_v, hr4_v, hr3_v]
    have h3b : ∀ b1 b2 b3 : Bool,
        (if b3 = true then 1 else if b2 = true then 1 else if b1 = true then 1 else 0) =
        if (b1 || b2 || b3) = true then 1 else 0 := by
      intro b1 b2 b3; cases b3 <;> simp; cases b2 <;> simp
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using h3b
      (decide (s.regs x2 = s.regs x1 + 1) && decide (s.regs y2 = s.regs y1))
      (decide (s.regs x2 = s.regs x1) && decide (s.regs y2 = s.regs y1 + 1))
      (decide (s.regs x1 = s.regs x2 + 1) && decide (s.regs y2 = s.regs y1 + 1))

private lemma triAdjPart2_hspec {x1 y1 x2 y2 res t1 t2 t3 t4 : Fin R}
    (hx1r : x1 ≠ res) (hx11 : x1 ≠ t1) (hx12 : x1 ≠ t2) (hx13 : x1 ≠ t3) (hx14 : x1 ≠ t4)
    (hy1r : y1 ≠ res) (hy11 : y1 ≠ t1) (hy12 : y1 ≠ t2) (hy13 : y1 ≠ t3) (hy14 : y1 ≠ t4)
    (hx2r : x2 ≠ res) (hx21 : x2 ≠ t1) (hx22 : x2 ≠ t2) (hx23 : x2 ≠ t3) (hx24 : x2 ≠ t4)
    (hy2r : y2 ≠ res) (hy21 : y2 ≠ t1) (hy22 : y2 ≠ t2) (hy23 : y2 ≠ t3) (hy24 : y2 ≠ t4)
    (hr1 : res ≠ t1) (hr2 : res ≠ t2) (hr3 : res ≠ t3) (hr4 : res ≠ t4)
    (h12 : t1 ≠ t2) (h23 : t2 ≠ t3) (h24 : t2 ≠ t4) (h34 : t3 ≠ t4)
    {s : RAMState R} {V M : ℕ} (hs : ValBounded s V M) (hV1 : 1 ≤ V)
    (ht1 : s.regs t1 = s.regs x2 + 1) (hx1 : s.regs x1 + 1 ≤ V) (hy2 : s.regs y2 + 1 ≤ V)
    {b0 : Bool} (hb0 : s.regs res = if b0 then 1 else 0) :
    HSpec (triAdjPart2 x1 y1 x2 y2 res t1 t2 t3 t4) s
      (fun s' => OnlyRegs s s' [res, t1, t2, t3, t4] ∧
        s'.regs res = if (b0 ||
                          (decide (s.regs x1 = s.regs x2 + 1) && decide (s.regs y2 = s.regs y1)) ||
                          (decide (s.regs x2 = s.regs x1) && decide (s.regs y1 = s.regs y2 + 1)) ||
                          (decide (s.regs x2 = s.regs x1 + 1) && decide (s.regs y1 = s.regs y2 + 1)))
                      then 1 else 0) 22 V M := by
  have hkeep : ∀ {s' : RAMState R}, OnlyRegs s s' [res, t1, t2, t3, t4] →
      s'.regs x1 = s.regs x1 ∧ s'.regs y1 = s.regs y1 ∧
      s'.regs x2 = s.regs x2 ∧ s'.regs y2 = s.regs y2 := fun h =>
    ⟨h.1 x1 (by simp [hx1r, hx11, hx12, hx13, hx14]),
     h.1 y1 (by simp [hy1r, hy11, hy12, hy13, hy14]),
     h.1 x2 (by simp [hx2r, hx21, hx22, hx23, hx24]),
     h.1 y2 (by simp [hy2r, hy21, hy22, hy23, hy24])⟩
  have hsub5 : ∀ {a b c : RAMState R} {l : List (Fin R)},
      OnlyRegs a b [res, t1, t2, t3, t4] → OnlyRegs b c l →
      (∀ r ∈ l, r ∈ ([res, t1, t2, t3, t4] : List (Fin R))) →
      OnlyRegs a c [res, t1, t2, t3, t4] := fun h1 h2 hl =>
    (h1.trans h2).subset fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact hr
      · exact hl r hr
  unfold triAdjPart2 seqList
  refine HSpec.seq_bound (k1 := 6) (k2 := 16) (by omega)
    (checkPairProg_hspec hr3 hr4 h34 hy23 hy13 hs hV1) fun s7 h7 hb7 => ?_
  have ho7 : OnlyRegs s s7 [res, t1, t2, t3, t4] := h7.1.subset (by intro r; simp; tauto)
  have hr7_v : s7.regs res = if s.regs x1 = s.regs x2 + 1 ∧ s.regs y2 = s.regs y1 then 1 else s.regs res := by
    rw [h7.2, ht1]
  refine HSpec.seq_bound (k1 := 2) (k2 := 14) (by omega)
    (addOneProg_hspec hy24 hb7 hV1 (by rw [(hkeep ho7).2.2.2]; exact hy2)) fun s8 h8 hb8 => ?_
  have ho8 := hsub5 ho7 h8.1 (by intro r; simp; tauto)
  have ht2_8 : s8.regs t2 = s.regs y2 + 1 := by rw [h8.2, (hkeep ho7).2.2.2]
  have hr8_v : s8.regs res = s7.regs res := h8.1.1 res (by simp [hr2, hr4])
  refine HSpec.seq_bound (k1 := 6) (k2 := 8) (by omega)
    (checkPairProg_hspec hr3 hr4 h34 hy13 h23 hb8 hV1) fun s9 h9 hb9 => ?_
  have ho9 := hsub5 ho8 h9.1 (by intro r; simp; tauto)
  have ht2_9 : s9.regs t2 = s.regs y2 + 1 := by rw [h9.1.1 t2 (by simp [Ne.symm hr2, h23, h24]), ht2_8]
  have hr9_v : s9.regs res = if s.regs x2 = s.regs x1 ∧ s.regs y1 = s.regs y2 + 1 then 1 else s7.regs res := by
    rw [h9.2, (hkeep ho8).2.2.1, (hkeep ho8).1, (hkeep ho8).2.1, ht2_8, hr8_v]
  refine HSpec.seq_bound (k1 := 2) (k2 := 6) (by omega)
    (addOneProg_hspec hx14 hb9 hV1 (by rw [(hkeep ho9).1]; exact hx1)) fun s10 h10 hb10 => ?_
  have ho10 := hsub5 ho9 h10.1 (by intro r; simp; tauto)
  have ht1_10 : s10.regs t1 = s.regs x1 + 1 := by rw [h10.2, (hkeep ho9).1]
  have ht2_10 : s10.regs t2 = s.regs y2 + 1 := by rw [h10.1.1 t2 (by simp [Ne.symm h12, h24]), ht2_9]
  have hr10_v : s10.regs res = s9.regs res := h10.1.1 res (by simp [hr1, hr4])
  refine (checkPairProg_hspec hr3 hr4 h34 hy13 h23 hb10 hV1).weaken ?_ le_rfl le_rfl le_rfl
  intro s11 h11 _
  refine ⟨hsub5 ho10 h11.1 (by intro r; simp; tauto), ?_⟩
  rw [h11.2, (hkeep ho10).2.2.1, ht1_10, (hkeep ho10).2.1, ht2_10, hr10_v, hr9_v, hr7_v, hb0]
  have h4b : ∀ b0 b4 b5 b6 : Bool,
      (if b6 = true then 1 else if b5 = true then 1 else if b4 = true then 1 else if b0 = true then 1 else 0) =
      if (b0 || b4 || b5 || b6) = true then 1 else 0 := by
    intro b0 b4 b5 b6; cases b6 <;> simp; cases b5 <;> simp; cases b4 <;> simp
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using h4b b0
    (decide (s.regs x1 = s.regs x2 + 1) && decide (s.regs y2 = s.regs y1))
    (decide (s.regs x2 = s.regs x1) && decide (s.regs y1 = s.regs y2 + 1))
    (decide (s.regs x2 = s.regs x1 + 1) && decide (s.regs y1 = s.regs y2 + 1))

lemma triAdjProg_hspec {x1 y1 x2 y2 res t1 t2 t3 t4 : Fin R}
    (hdist : ([x1, y1, x2, y2, res, t1, t2, t3, t4] : List (Fin R)).Nodup)
    {s : RAMState R} {V M : ℕ} (hs : ValBounded s V M) (hV1 : 1 ≤ V)
    (hx1 : s.regs x1 + 1 ≤ V) (hy1 : s.regs y1 + 1 ≤ V)
    (hx2 : s.regs x2 + 1 ≤ V) (hy2 : s.regs y2 + 1 ≤ V) :
    HSpec (triAdjProg x1 y1 x2 y2 res t1 t2 t3 t4) s
      (fun s' => OnlyRegs s s' [res, t1, t2, t3, t4] ∧
        s'.regs res = if triAdjNat (s.regs x1) (s.regs y1) (s.regs x2) (s.regs y2) then 1 else 0)
      50 V M := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hdist
  obtain ⟨⟨_, _, _, hx1r, hx11, hx12, hx13, hx14⟩,
          ⟨_, _, hy1r, hy11, hy12, hy13, hy14⟩,
          ⟨_, hx2r, hx21, hx22, hx23, hx24⟩,
          ⟨hy2r, hy21, hy22, hy23, hy24⟩,
          ⟨hr1, hr2, hr3, hr4⟩,
          ⟨h12, h13, h14⟩,
          ⟨h23, h24⟩,
          ⟨h34, _⟩⟩ := hdist
  unfold triAdjProg
  refine HSpec.seq_bound (k1 := 25) (k2 := 22) (by omega)
    (triAdjPart1_hspec hx1r hx11 hx12 hx13 hx14 hy1r hy11 hy12 hy13 hy14
      hx2r hx21 hx22 hx23 hx24 hy2r hy21 hy22 hy23 hy24
      hr1 hr2 hr3 hr4 h12 h13 h14 h23 h24 h34 hs hV1 hx1 hy1 hx2) fun s1 h1 hb1 => ?_
  have hx1' : s1.regs x1 = s.regs x1 := h1.1.1 x1 (by simp [hx1r, hx11, hx12, hx13, hx14])
  have hy1' : s1.regs y1 = s.regs y1 := h1.1.1 y1 (by simp [hy1r, hy11, hy12, hy13, hy14])
  have hx2' : s1.regs x2 = s.regs x2 := h1.1.1 x2 (by simp [hx2r, hx21, hx22, hx23, hx24])
  have hy2' : s1.regs y2 = s.regs y2 := h1.1.1 y2 (by simp [hy2r, hy21, hy22, hy23, hy24])
  refine (triAdjPart2_hspec hx1r hx11 hx12 hx13 hx14 hy1r hy11 hy12 hy13 hy14
    hx2r hx21 hx22 hx23 hx24 hy2r hy21 hy22 hy23 hy24
    hr1 hr2 hr3 hr4 h12 h23 h24 h34 hb1 hV1 (by rw [h1.2.1, hx2']) (by rw [hx1']; exact hx1)
    (by rw [hy2']; exact hy2) h1.2.2).weaken ?_ le_rfl le_rfl le_rfl
  intro s2 h2 _
  refine ⟨(h1.1.trans h2.1).subset (fun r hr => by rcases List.mem_append.mp hr with h | h <;> exact h), ?_⟩
  rw [h2.2, hx1', hy1', hx2', hy2']
  rfl

/-! ### `decNat` / `decSites` / `decodeRawTriInstance` Length Bounds -/

lemma decNat_length_eq {s : Str} {k : ℕ} {rest : Str} (h : decNat s = some (k, rest)) :
    k + rest.length + 1 = s.length := by
  induction s generalizing k rest with
  | nil => simp [decNat] at h
  | cons b tl ih =>
    cases b with
    | false =>
      simp only [decNat, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp
    | true =>
      simp only [decNat] at h
      cases htl : decNat tl with
      | none => rw [htl] at h; simp at h
      | some kr =>
        rcases kr with ⟨k', rest'⟩
        rw [htl] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have := ih htl
        simp; omega

lemma decSites_bounds : ∀ {n : ℕ} {s : Str} {sites : List (ℕ × ℕ)} {rest : Str},
    decSites n s = some (sites, rest) →
    sites.length = n ∧ rest.length + 2 * n ≤ s.length ∧
    ∀ p ∈ sites, p.1 ≤ s.length ∧ p.2 ≤ s.length
  | 0, s, sites, rest, h => by
    simp only [decSites, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, by omega, by simp⟩
  | n + 1, s, sites, rest, h => by
    simp only [decSites] at h
    cases hx : decNat s with
    | none => rw [hx] at h; simp at h
    | some xs1 =>
      rcases xs1 with ⟨x, s1⟩; rw [hx] at h; dsimp only at h
      cases hy : decNat s1 with
      | none => rw [hy] at h; simp at h
      | some ys2 =>
        rcases ys2 with ⟨y, s2⟩; rw [hy] at h; dsimp only at h
        cases hps : decSites n s2 with
        | none => rw [hps] at h; simp at h
        | some pss3 =>
          rcases pss3 with ⟨ps, s3⟩; rw [hps] at h; dsimp only at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hxlen := decNat_length_eq hx
          have hylen := decNat_length_eq hy
          obtain ⟨hlen, hrest, hmem⟩ := decSites_bounds hps
          refine ⟨by simp [hlen], by omega, ?_⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · constructor <;> omega
          · obtain ⟨h1, h2⟩ := hmem p hp'
            constructor <;> omega

lemma decodeRawTriInstance_bounds {x : Str} {inst : RawTriInstance}
    (h : decodeRawTriInstance x = some inst) :
    inst.sites.length ≤ x.length ∧
    inst.aNum ≤ x.length ∧ inst.bNum ≤ x.length ∧ inst.denom ≤ x.length ∧
    ∀ p ∈ inst.sites, p.1 ≤ x.length ∧ p.2 ≤ x.length := by
  unfold decodeRawTriInstance at h
  cases hn : decNat x with
  | none => rw [hn] at h; simp at h
  | some ns1 =>
    rcases ns1 with ⟨n, s1⟩; rw [hn] at h; dsimp only at h
    cases hs : decSites n s1 with
    | none => rw [hs] at h; simp at h
    | some ps2 =>
      rcases ps2 with ⟨sites, s2⟩; rw [hs] at h; dsimp only at h
      cases s2 with
      | nil => simp at h
      | cons aSign s3 =>
        dsimp only at h
        cases ha : decNat s3 with
        | none => rw [ha] at h; simp at h
        | some as4 =>
          rcases as4 with ⟨aNum, s4⟩; rw [ha] at h; dsimp only at h
          cases s4 with
          | nil => simp at h
          | cons bSign s5 =>
            dsimp only at h
            cases hb : decNat s5 with
            | none => rw [hb] at h; simp at h
            | some bs6 =>
              rcases bs6 with ⟨bNum, s6⟩; rw [hb] at h; dsimp only at h
              cases hd : decNat s6 with
              | none => rw [hd] at h; simp at h
              | some dr =>
                rcases dr with ⟨denom, rest⟩; rw [hd] at h
                cases rest with
                | cons _ _ => simp at h
                | nil =>
                  simp only [Option.some.injEq] at h
                  subst h
                  have h1 := decNat_length_eq hn
                  obtain ⟨h2len, h2rest, h2mem⟩ := decSites_bounds hs
                  have h3 := decNat_length_eq ha
                  have h4 := decNat_length_eq hb
                  have h5 := decNat_length_eq hd
                  simp only [List.length_cons, List.length_nil] at h2rest h3 h4 h5
                  dsimp only
                  refine ⟨by omega, by omega, by omega, by omega, fun p hp => ?_⟩
                  obtain ⟨hp1, hp2⟩ := h2mem p hp
                  exact ⟨by omega, by omega⟩

end RAMHoare

/-! ### Shared 40-Register Bank, `parseRawTriProg`, and `countEdgesProg` -/

section SharedRAM

abbrev Reg := Fin 40
abbrev rOk    : Reg := 0
abbrev rN     : Reg := 1
abbrev rASign : Reg := 2
abbrev rANum  : Reg := 3
abbrev rBSign : Reg := 4
abbrev rBNum  : Reg := 5
abbrev rDenom : Reg := 6
abbrev rE     : Reg := 7
abbrev rI     : Reg := 8
abbrev rJ     : Reg := 9
abbrev rX1    : Reg := 10
abbrev rY1    : Reg := 11
abbrev rX2    : Reg := 12
abbrev rY2    : Reg := 13
abbrev rMode  : Reg := 14
abbrev rH     : Reg := 15
abbrev rK     : Reg := 16
abbrev rAp    : Reg := 17
abbrev rBp    : Reg := 18
abbrev rD     : Reg := 19
abbrev rR     : Reg := 20
abbrev rThr   : Reg := 21
abbrev rAnc0  : Reg := 22
abbrev rZCnt  : Reg := 23
abbrev rG0    : Reg := 24
abbrev rASign': Reg := 25
abbrev rBSign': Reg := 26
abbrev rCopy  : Reg := 27
abbrev rEdge  : Reg := 28
abbrev rU     : Reg := 29
abbrev rV     : Reg := 30
abbrev rT     : Reg := 31
abbrev rBit   : Reg := 32
abbrev rAddr  : Reg := 33
abbrev rVal   : Reg := 34
abbrev rTmp1  : Reg := 35
abbrev rTmp2  : Reg := 36
abbrev rTmp3  : Reg := 37
abbrev rTmp4  : Reg := 38
abbrev rTmp5  : Reg := 39

/-- Helper: `rTmp4 := (rI < rN) * rOk` (5 steps). -/
def setSitesCondProg : RAMProg 40 :=
  seqList [.lt rI rN rTmp4, .mul rTmp4 rOk rTmp4]

/-- One iteration of site parsing: reads `(x, y)` and stores at `mem[2*rI], mem[2*rI+1]`. -/
def parseSiteStepProg : RAMProg 40 :=
  seqList [
    readUnaryProg rX1 rOk rTmp1 rTmp2 rTmp3,
    .ifNz rOk (readUnaryProg rY1 rOk rTmp1 rTmp2 rTmp3) .skip,
    .ifNz rOk (seqList [
      .add rI rI rAddr,
      .storeArr rAddr rX1,
      .setConst rTmp1 1,
      .add rAddr rTmp1 rAddr,
      .storeArr rAddr rY1
    ]) .skip,
    .setConst rTmp1 1,
    .add rI rTmp1 rI,
    setSitesCondProg
  ]

/-- Parse `rN` sites from `inp` into `mem[0 .. 2*rN - 1]`. -/
def parseSitesProg : RAMProg 40 :=
  seqList [
    .setConst rI 0,
    setSitesCondProg,
    .whileNz rTmp4 parseSiteStepProg
  ]

/-- Complete parser for `decodeRawTriInstance`: sets `rOk = 1` and populates registers + `mem`
    iff `decodeRawTriInstance x = some inst`; sets `rOk = 0` otherwise. -/
def parseRawTriProg : RAMProg 40 :=
  seqList [
    readUnaryProg rN rOk rTmp1 rTmp2 rTmp3,
    .ifNz rOk parseSitesProg .skip,
    .ifNz rOk (readSignProg rASign rOk rTmp1 rTmp2) .skip,
    .ifNz rOk (readUnaryProg rANum rOk rTmp1 rTmp2 rTmp3) .skip,
    .ifNz rOk (readSignProg rBSign rOk rTmp1 rTmp2) .skip,
    .ifNz rOk (readUnaryProg rBNum rOk rTmp1 rTmp2 rTmp3) .skip,
    .ifNz rOk (readUnaryProg rDenom rOk rTmp1 rTmp2 rTmp3) .skip,
    .ifNz rOk (checkEOFProg rOk rTmp1) .skip
  ]

/-- Memory predicate: `mem` stores `sites` at indices `0 .. 2*sites.length - 1`. -/
def MemStoresSites (mem : List ℕ) (sites : List (ℕ × ℕ)) : Prop :=
  ∀ i (hi : i < sites.length),
    memRead mem (2 * i) = sites[i].1 ∧ memRead mem (2 * i + 1) = sites[i].2

lemma memRead_memWrite_self (mem : List ℕ) (idx v : ℕ) :
    memRead (memWrite mem idx v) idx = v := by
  unfold memRead memWrite
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_set_self]
  · have hlen : idx < (mem ++ List.replicate (idx - mem.length) 0 ++ [v]).length := by
      simp; omega
    rw [List.getD_eq_getElem _ _ hlen]
    have hidx : (mem ++ List.replicate (idx - mem.length) 0).length = idx := by simp; omega
    rw [List.getElem_append_right (by omega)]
    simp [hidx]

lemma memRead_memWrite_ne (mem : List ℕ) {idx j : ℕ} (hne : j ≠ idx) (v : ℕ) :
    memRead (memWrite mem idx v) j = memRead mem j := by
  unfold memRead memWrite
  split_ifs with h
  · by_cases hj : j < mem.length
    · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj,
        List.getElem_set_ne hne.symm]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
  · by_cases hj : j < mem.length
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hj]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj]
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
      by_cases hj2 : j < (mem ++ List.replicate (idx - mem.length) 0 ++ [v]).length
      · rw [List.getD_eq_getElem _ _ hj2]
        have hlen1 : (mem ++ List.replicate (idx - mem.length) 0).length = idx := by simp; omega
        have hjlt : j < idx := by simp at hj2; omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (Nat.le_of_not_lt hj)]
        simp
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj2)]

private lemma setSitesCondProg_hspec {s : RAMState 40} {V M : ℕ}
    (hs : ValBounded s V M) (hV1 : 1 ≤ V) (hok : s.regs rOk ≤ 1) :
    HSpec setSitesCondProg s
      (fun s' => OnlyRegs s s' [rTmp4] ∧
        s'.regs rTmp4 = if s.regs rI < s.regs rN ∧ s.regs rOk ≠ 0 then 1 else 0) 2 V M := by
  unfold setSitesCondProg seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega) (HSpec.lt hs hV1) fun s1 h1 hb1 => ?_
  have hmul : s1.regs rTmp4 * s1.regs rOk ≤ V := by
    subst h1; simp only [RAMState.setReg, Function.update_self,
      Function.update_of_ne (show rOk ≠ rTmp4 by decide)]
    split_ifs <;> omega
  refine (HSpec.mul hb1 hmul).weaken ?_ le_rfl le_rfl le_rfl
  intro s2 h2 _; subst h2; subst h1
  refine ⟨⟨fun r hr => ?_, rfl, rfl, rfl⟩, ?_⟩
  · simp only [List.mem_singleton] at hr
    simp [RAMState.setReg, Function.update_of_ne hr]
  · simp only [RAMState.setReg, Function.update_self,
      Function.update_of_ne (show rOk ≠ rTmp4 by decide)]
    by_cases hlt : s.regs rI < s.regs rN <;> by_cases hok0 : s.regs rOk = 0 <;> simp [hlt, hok0] <;> omega

private lemma parseSitesLoop_hspec {V M : ℕ} (hV2 : 2 ≤ V) :
    ∀ (rem : ℕ) (i n : ℕ) (pref : List (ℕ × ℕ)) (s : RAMState 40),
      ValBounded s V M →
      i + rem = n → pref.length = i →
      2 * n + 2 ≤ V → 2 * n ≤ M → s.inp.length + 2 ≤ V →
      s.regs rN = n → s.regs rI = i → s.regs rOk = 1 →
      s.regs rTmp4 = (if i < n then 1 else 0) →
      MemStoresSites s.mem pref → s.out = [] →
      HSpec (.whileNz rTmp4 parseSiteStepProg) s
        (fun s' =>
          s'.regs rN = n ∧ s'.out = [] ∧ s'.regs rOk ≤ 1 ∧
          match decSites rem s.inp with
          | some (tailSites, rest) =>
            s'.regs rOk = 1 ∧ s'.inp = rest ∧ MemStoresSites s'.mem (pref ++ tailSites)
          | none => s'.regs rOk = 0)
        (rem * (12 * s.inp.length + 45) + 1) V M := by
  intro rem
  induction rem with
  | zero =>
    intro i n pref s hs hin hpref _ _ _ hN hI hOk hT4 hmem hout
    have hT4_0 : s.regs rTmp4 = 0 := by rw [hT4]; simp [show ¬ i < n by omega]
    refine (HSpec.whileNz_false rTmp4 _ hs hT4_0).weaken ?_ (by omega) le_rfl le_rfl
    intro s' h' _; subst h'
    exact ⟨hN, hout, by omega, by simp [decSites, hOk, hmem]⟩
  | succ rem ih =>
    intro i n pref s hs hin hpref hVn hMn hVinp hN hI hOk hT4 hmem hout
    have hilt : i < n := by omega
    have hT4_1 : s.regs rTmp4 = 1 := by rw [hT4]; simp [hilt]
    -- Execute one step of `parseSiteStepProg`
    have hstep : HSpec parseSiteStepProg s
        (fun s' =>
          s'.regs rN = n ∧ s'.regs rI = i + 1 ∧ s'.out = [] ∧ s'.regs rOk ≤ 1 ∧
          s'.regs rTmp4 = (if i + 1 < n ∧ s'.regs rOk ≠ 0 then 1 else 0) ∧
          match decNat s.inp with
          | none => s'.regs rOk = 0
          | some (x, s1) =>
            match decNat s1 with
            | none => s'.regs rOk = 0
            | some (y, s2) =>
              s'.regs rOk = 1 ∧ s'.inp = s2 ∧
              s2.length + 2 ≤ s.inp.length ∧
              MemStoresSites s'.mem (pref ++ [(x, y)]))
        (12 * s.inp.length + 43) V M := by
      unfold parseSiteStepProg seqList
      -- 1. readUnaryProg rX1
      refine HSpec.seq_bound (k1 := 6 * s.inp.length + 14) (k2 := 6 * s.inp.length + 29) (by omega)
        (readUnaryProg_hspec (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs hVinp)
        fun s1 h1 hb1 => ?_
      have hs1_N : s1.regs rN = n := by rw [h1.1 rN (by decide) (by decide) (by decide) (by decide) (by decide), hN]
      have hs1_I : s1.regs rI = i := by rw [h1.1 rI (by decide) (by decide) (by decide) (by decide) (by decide), hI]
      have hs1_mem : s1.mem = s.mem := h1.2.1
      have hs1_out : s1.out = [] := h1.2.2.1.trans hout
      cases hx : decNat s.inp with
      | none =>
        rw [hx] at h1
        have hok0 : s1.regs rOk = 0 := h1.2.2.2
        refine HSpec.seq_bound (k1 := 2) (k2 := 8) (by omega)
          (HSpec.ifNz_false rOk _ _ hok0 (HSpec.skip hb1)) fun s2 h2 hb2 => ?_
        subst h2
        refine HSpec.seq_bound (k1 := 2) (k2 := 6) (by omega)
          (HSpec.ifNz_false rOk _ _ hok0 (HSpec.skip hb2)) fun s3 h3 hb3 => ?_
        subst h3
        refine HSpec.seq_bound (k1 := 1) (k2 := 5) (by omega)
          (HSpec.setConst (dst := rTmp1) (val := 1) hb3 (by omega)) fun s4 h4 hb4 => ?_
        refine HSpec.seq_bound (k1 := 1) (k2 := 4) (by omega)
          (HSpec.add (a := rI) (b := rTmp1) (dst := rI) hb4
            (by subst h4; simp [RAMState.setReg, show rI ≠ rTmp1 by decide, hs1_I]; omega)) fun s5 h5 hb5 => ?_
        have hs5_ok : s5.regs rOk = 0 := by
          subst h5; subst h4; simp [RAMState.setReg, show rOk ≠ rI by decide, show rOk ≠ rTmp1 by decide, hok0]
        refine (setSitesCondProg_hspec hb5 (by omega) (by omega)).weaken ?_ (by omega) le_rfl le_rfl
        intro s6 h6 _
        have hs5_N : s5.regs rN = n := by
          subst h5; subst h4; simp [RAMState.setReg, show rN ≠ rI by decide, show rN ≠ rTmp1 by decide, hs1_N]
        have hs5_I : s5.regs rI = i + 1 := by
          subst h5; subst h4; simp [RAMState.setReg, show rI ≠ rTmp1 by decide, hs1_I]
        have hs5_out : s5.out = [] := by subst h5; subst h4; exact hs1_out
        refine ⟨by rw [h6.1.1 rN (by simp [show rN ≠ rTmp4 by decide]), hs5_N],
                by rw [h6.1.1 rI (by simp [show rI ≠ rTmp4 by decide]), hs5_I],
                h6.1.2.2.2.trans hs5_out,
                by rw [h6.1.1 rOk (by simp [show rOk ≠ rTmp4 by decide]), hs5_ok]; omega,
                by rw [h6.2, hs5_I, hs5_N, hs5_ok]; simp [h6.1.1 rOk (by simp [show rOk ≠ rTmp4 by decide]), hs5_ok],
                by dsimp only; rw [h6.1.1 rOk (by simp [show rOk ≠ rTmp4 by decide]), hs5_ok]⟩
      | some xs1 =>
        rcases xs1 with ⟨x, rest1⟩
        rw [hx] at h1
        obtain ⟨hok1, hx1, hinp1⟩ := h1.2.2.2
        have hlen1 := decNat_length_eq hx
        have hVinp1 : s1.inp.length + 2 ≤ V := by rw [hinp1]; omega
        -- 2. ifNz rOk (readUnaryProg rY1 ...)
        refine HSpec.seq_bound (k1 := 6 * rest1.length + 15) (k2 := 15) (by omega)
          (HSpec.ifNz_true rOk _ _ (by omega)
            ((readUnaryProg_hspec (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb1 hVinp1).weaken
              (fun _ h _ => h) (by rw [hinp1]) le_rfl le_rfl)) fun s2 h2 hb2 => ?_
        have hs2_N : s2.regs rN = n := by rw [h2.1 rN (by decide) (by decide) (by decide) (by decide) (by decide), hs1_N]
        have hs2_I : s2.regs rI = i := by rw [h2.1 rI (by decide) (by decide) (by decide) (by decide) (by decide), hs1_I]
        have hs2_X1 : s2.regs rX1 = x := by rw [h2.1 rX1 (by decide) (by decide) (by decide) (by decide) (by decide), hx1]
        have hs2_mem : s2.mem = s.mem := h2.2.1.trans hs1_mem
        have hs2_out : s2.out = [] := h2.2.2.1.trans hs1_out
        rw [hinp1] at h2
        cases hy : decNat rest1 with
        | none =>
          rw [hy] at h2
          have hok0 : s2.regs rOk = 0 := h2.2.2.2
          refine HSpec.seq_bound (k1 := 2) (k2 := 6) (by omega)
            (HSpec.ifNz_false rOk _ _ hok0 (HSpec.skip hb2)) fun s3 h3 hb3 => ?_
          subst h3
          refine HSpec.seq_bound (k1 := 1) (k2 := 5) (by omega)
            (HSpec.setConst (dst := rTmp1) (val := 1) hb3 (by omega)) fun s4 h4 hb4 => ?_
          refine HSpec.seq_bound (k1 := 1) (k2 := 4) (by omega)
            (HSpec.add (a := rI) (b := rTmp1) (dst := rI) hb4
              (by subst h4; simp [RAMState.setReg, show rI ≠ rTmp1 by decide, hs2_I]; omega)) fun s5 h5 hb5 => ?_
          have hs5_ok : s5.regs rOk = 0 := by
            subst h5; subst h4; simp [RAMState.setReg, show rOk ≠ rI by decide, show rOk ≠ rTmp1 by decide, hok0]
          refine (setSitesCondProg_hspec hb5 (by omega) (by omega)).weaken ?_ (by omega) le_rfl le_rfl
          intro s6 h6 _
          have hs5_N : s5.regs rN = n := by
            subst h5; subst h4; simp [RAMState.setReg, show rN ≠ rI by decide, show rN ≠ rTmp1 by decide, hs2_N]
          have hs5_I : s5.regs rI = i + 1 := by
            subst h5; subst h4; simp [RAMState.setReg, show rI ≠ rTmp1 by decide, hs2_I]
          have hs5_out : s5.out = [] := by subst h5; subst h4; exact hs2_out
          refine ⟨by rw [h6.1.1 rN (by simp [show rN ≠ rTmp4 by decide]), hs5_N],
                  by rw [h6.1.1 rI (by simp [show rI ≠ rTmp4 by decide]), hs5_I],
                  h6.1.2.2.2.trans hs5_out,
                  by rw [h6.1.1 rOk (by simp [show rOk ≠ rTmp4 by decide]), hs5_ok]; omega,
                  by rw [h6.2, hs5_I, hs5_N, hs5_ok]; simp [h6.1.1 rOk (by simp [show rOk ≠ rTmp4 by decide]), hs5_ok],
                  by dsimp only; rw [hy]; dsimp only; rw [h6.1.1 rOk (by simp [show rOk ≠ rTmp4 by decide]), hs5_ok]⟩
        | some ys2 =>
          rcases ys2 with ⟨y, rest2⟩
          rw [hy] at h2
          obtain ⟨hok2, hy2, hinp2⟩ := h2.2.2.2
          have hlen2 := decNat_length_eq hy
          -- 3. store (x, y) at mem[2*i], mem[2*i + 1]
          have hstore : HSpec (seqList [.add rI rI rAddr, .storeArr rAddr rX1,
              .setConst rTmp1 1, .add rAddr rTmp1 rAddr, .storeArr rAddr rY1]) s2
              (fun s3 =>
                s3.regs rN = n ∧ s3.regs rI = i ∧ s3.regs rOk = 1 ∧
                s3.inp = rest2 ∧ s3.out = [] ∧
                MemStoresSites s3.mem (pref ++ [(x, y)])) 5 V M := by
            unfold seqList
            refine HSpec.seq_bound (k1 := 1) (k2 := 4) (by omega)
              (HSpec.add hb2 (by rw [hs2_I]; omega)) fun sa ha hba => ?_
            refine HSpec.seq_bound (k1 := 1) (k2 := 3) (by omega)
              (HSpec.storeArr hba (by subst ha; simp [hs2_I]; omega)) fun sb hb hbb => ?_
            refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega)
              (HSpec.setConst (dst := rTmp1) (val := 1) hbb (by omega)) fun sc hc hbc => ?_
            refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
              (HSpec.add hbc (by subst hc; subst hb; subst ha; simp [hs2_I]; omega))
              fun sd hd hbd => ?_
            refine (HSpec.storeArr hbd (by
              subst hd; subst hc; subst hb; subst ha
              simp [hs2_I]; omega)).weaken ?_ le_rfl le_rfl le_rfl
            intro se he _
            subst he; subst hd; subst hc; subst hb; subst ha
            refine ⟨by simp [hs2_N], by simp [hs2_I], by simp [hok2],
              by simp [hinp2], by simp [hs2_out], fun k hk => ?_⟩
            simp only [setReg_regs, setReg_mem, setReg_inp, setReg_out]
            norm_num
            simp only [hs2_I, hs2_X1, hy2, hs2_mem]
            simp only [List.length_append, List.length_singleton, hpref] at hk
            by_cases hki : k < i
            · rw [List.getElem_append_left (by omega)]
              rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega),
                  memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]
              exact hmem k (by omega)
            · have hkeq : k = i := by omega
              subst hkeq
              rw [List.getElem_append_right (by omega)]
              have hk0 : k - pref.length = 0 := by omega
              simp only [hk0, List.getElem_cons_zero]
              have h2k : k + k = 2 * k := by omega
              rw [h2k]
              constructor
              · rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_self]
              · rw [memRead_memWrite_self]
          refine HSpec.seq_bound (k1 := 6) (k2 := 6) (by omega)
            (HSpec.ifNz_true rOk _ _ (by omega) hstore) fun s3 h3 hb3 => ?_
          refine HSpec.seq_bound (k1 := 1) (k2 := 5) (by omega)
            (HSpec.setConst (dst := rTmp1) (val := 1) hb3 (by omega)) fun s4 h4 hb4 => ?_
          refine HSpec.seq_bound (k1 := 1) (k2 := 4) (by omega)
            (HSpec.add hb4 (by subst h4; simp [RAMState.setReg, show rI ≠ rTmp1 by decide, h3.2.1]; omega)) fun s5 h5 hb5 => ?_
          have hs5_ok : s5.regs rOk = 1 := by
            subst h5; subst h4; simp [RAMState.setReg, show rOk ≠ rI by decide, show rOk ≠ rTmp1 by decide, h3.2.2.1]
          refine (setSitesCondProg_hspec hb5 (by omega) (by omega)).weaken ?_ (by omega) le_rfl le_rfl
          intro s6 h6 _
          have hs5_N : s5.regs rN = n := by
            subst h5; subst h4; simp [RAMState.setReg, show rN ≠ rI by decide, show rN ≠ rTmp1 by decide, h3.1]
          have hs5_I : s5.regs rI = i + 1 := by
            subst h5; subst h4; simp [RAMState.setReg, show rI ≠ rTmp1 by decide, h3.2.1]
          have hs5_inp : s5.inp = rest2 := by subst h5; subst h4; exact h3.2.2.2.1
          have hs5_out : s5.out = [] := by subst h5; subst h4; exact h3.2.2.2.2.1
          have hs5_mem : MemStoresSites s5.mem (pref ++ [(x, y)]) := by
            subst h5; subst h4; exact h3.2.2.2.2.2
          refine ⟨by rw [h6.1.1 rN (by simp [show rN ≠ rTmp4 by decide]), hs5_N],
                  by rw [h6.1.1 rI (by simp [show rI ≠ rTmp4 by decide]), hs5_I],
                  h6.1.2.2.2.trans hs5_out,
                  by rw [h6.1.1 rOk (by simp [show rOk ≠ rTmp4 by decide]), hs5_ok],
                  by rw [h6.2, hs5_I, hs5_N, hs5_ok]; simp [h6.1.1 rOk (by simp [show rOk ≠ rTmp4 by decide]), hs5_ok],
                  ?_⟩
          dsimp only; rw [hy]; dsimp only
          rw [h6.1.1 rOk (by simp [show rOk ≠ rTmp4 by decide]), hs5_ok,
              h6.1.2.2.1, hs5_inp, h6.1.2.1]
          exact ⟨rfl, rfl, by omega, hs5_mem⟩
    -- Now combine `hstep` with the loop continuation!
    refine (HSpec.whileNz_true (k2 := rem * (12 * s.inp.length + 45) + 1)
      (hc := by omega) hstep fun s' h' hb' => ?_).weaken (fun _ h _ => h) (by nlinarith) le_rfl le_rfl
    obtain ⟨hN', hI', hout', hokle', hT4', hdec'⟩ := h'
    cases hx : decNat s.inp with
    | none =>
      rw [hx] at hdec'; dsimp only at hdec'
      have hT4_0 : s'.regs rTmp4 = 0 := by rw [hT4', hdec']; simp
      refine (HSpec.whileNz_false rTmp4 _ hb' hT4_0).weaken ?_ (by omega) le_rfl le_rfl
      intro sf hf _; subst hf
      exact ⟨hN', hout', hokle', by simp [decSites, hx, hdec']⟩
    | some xs1 =>
      rcases xs1 with ⟨x, rest1⟩; rw [hx] at hdec'; dsimp only at hdec'
      cases hy : decNat rest1 with
      | none =>
        rw [hy] at hdec'; dsimp only at hdec'
        have hT4_0 : s'.regs rTmp4 = 0 := by rw [hT4', hdec']; simp
        refine (HSpec.whileNz_false rTmp4 _ hb' hT4_0).weaken ?_ (by omega) le_rfl le_rfl
        intro sf hf _; subst hf
        exact ⟨hN', hout', hokle', by simp [decSites, hx, hy, hdec']⟩
      | some ys2 =>
        rcases ys2 with ⟨y, rest2⟩; rw [hy] at hdec'; dsimp only at hdec'
        obtain ⟨hok', hinp', hlen2, hmem'⟩ := hdec'
        have hT4'' : s'.regs rTmp4 = if i + 1 < n then 1 else 0 := by rw [hT4', hok']; simp
        refine (ih (i + 1) n (pref ++ [(x, y)]) s' hb' (by omega) (by simp [hpref])
          hVn hMn (by rw [hinp']; omega) hN' hI' hok' hT4'' hmem' hout').weaken
          ?_ (by rw [hinp']; nlinarith) le_rfl le_rfl
        intro sf hf _
        refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_⟩
        simp only [decSites, hx, hy]
        have hsf := hf.2.2.2
        rw [hinp'] at hsf
        cases hrest : decSites rem rest2 with
        | none => rw [hrest] at hsf; exact hsf
        | some prs =>
          rcases prs with ⟨ps, s3⟩
          rw [hrest] at hsf
          refine ⟨hsf.1, hsf.2.1, ?_⟩
          simpa [List.append_assoc] using hsf.2.2

/-- Full specification of `parseRawTriProg` on ANY input string `x : Str`. -/
lemma parseRawTriProg_hspec (x : Str) {V M : ℕ}
    (hV : 2 * x.length + 4 ≤ V) (hM : 2 * x.length ≤ M) :
    HSpec parseRawTriProg (RAMState.init x)
      (fun s' => s'.out = [] ∧ s'.regs rOk ≤ 1 ∧
        match decodeRawTriInstance x with
        | some inst =>
          s'.regs rOk = 1 ∧
          s'.regs rN = inst.sites.length ∧
          s'.regs rASign = inst.aSign.toNat ∧
          s'.regs rANum = inst.aNum ∧
          s'.regs rBSign = inst.bSign.toNat ∧
          s'.regs rBNum = inst.bNum ∧
          s'.regs rDenom = inst.denom ∧
          MemStoresSites s'.mem inst.sites
        | none => s'.regs rOk = 0)
      (12 * x.length * x.length + 100 * x.length + 120) V M := by
  have hinit : ValBounded (RAMState.init (R := 40) x) V M := ValBounded.init x V M
  have hV2 : 2 ≤ V := by omega
  unfold parseRawTriProg seqList
  -- Step 1: readUnaryProg rN
  refine HSpec.seq_bound (k1 := 6 * x.length + 14) (k2 := 12 * x.length * x.length + 94 * x.length + 106) (by omega)
    (readUnaryProg_hspec (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hinit (by simp [RAMState.init]; omega))
    fun s1 h1 hb1 => ?_
  have hs1_out : s1.out = [] := h1.2.2.1
  -- Helper to skip the remaining 7 `ifNz rOk` steps when `rOk = 0`.
  have hfail7 : ∀ {st : RAMState 40}, ValBounded st V M → st.regs rOk = 0 → st.out = [] →
      decodeRawTriInstance x = none →
      HSpec (seqList [
        .ifNz rOk parseSitesProg .skip,
        .ifNz rOk (readSignProg rASign rOk rTmp1 rTmp2) .skip,
        .ifNz rOk (readUnaryProg rANum rOk rTmp1 rTmp2 rTmp3) .skip,
        .ifNz rOk (readSignProg rBSign rOk rTmp1 rTmp2) .skip,
        .ifNz rOk (readUnaryProg rBNum rOk rTmp1 rTmp2 rTmp3) .skip,
        .ifNz rOk (readUnaryProg rDenom rOk rTmp1 rTmp2 rTmp3) .skip,
        .ifNz rOk (checkEOFProg rOk rTmp1) .skip
      ]) st (fun s' => s'.out = [] ∧ s'.regs rOk ≤ 1 ∧
        match decodeRawTriInstance x with
        | some inst => s'.regs rOk = 1 ∧ s'.regs rN = inst.sites.length ∧
            s'.regs rASign = inst.aSign.toNat ∧ s'.regs rANum = inst.aNum ∧
            s'.regs rBSign = inst.bSign.toNat ∧ s'.regs rBNum = inst.bNum ∧
            s'.regs rDenom = inst.denom ∧ MemStoresSites s'.mem inst.sites
        | none => s'.regs rOk = 0) 14 V M := by
    intro st hbst hok0 hout0 hnone
    unfold seqList
    refine HSpec.seq_bound (k1 := 2) (k2 := 12) (by omega) (HSpec.ifNz_false rOk _ _ hok0 (HSpec.skip hbst)) fun s hs' h => by
      subst hs'
      refine HSpec.seq_bound (k1 := 2) (k2 := 10) (by omega) (HSpec.ifNz_false rOk _ _ hok0 (HSpec.skip h)) fun s hs' h => by
        subst hs'
        refine HSpec.seq_bound (k1 := 2) (k2 := 8) (by omega) (HSpec.ifNz_false rOk _ _ hok0 (HSpec.skip h)) fun s hs' h => by
          subst hs'
          refine HSpec.seq_bound (k1 := 2) (k2 := 6) (by omega) (HSpec.ifNz_false rOk _ _ hok0 (HSpec.skip h)) fun s hs' h => by
            subst hs'
            refine HSpec.seq_bound (k1 := 2) (k2 := 4) (by omega) (HSpec.ifNz_false rOk _ _ hok0 (HSpec.skip h)) fun s hs' h => by
              subst hs'
              refine HSpec.seq_bound (k1 := 2) (k2 := 2) (by omega) (HSpec.ifNz_false rOk _ _ hok0 (HSpec.skip h)) fun s hs' h => by
                subst hs'
                refine (HSpec.ifNz_false rOk _ _ hok0 (HSpec.skip h)).weaken ?_ le_rfl le_rfl le_rfl
                intro sf hsf _; subst hsf; exact ⟨hout0, by omega, by rw [hnone]; exact hok0⟩
  -- Helper to skip remaining k `ifNz rOk` steps (k = 6,5,4,3,2,1).
  have hskip1 : ∀ {P : RAMProg 40} {st : RAMState 40}, ValBounded st V M → st.regs rOk = 0 →
      HSpec (.ifNz rOk P .skip) st (· = st) 2 V M := fun hbst hok0 =>
    HSpec.ifNz_false rOk _ _ hok0 (HSpec.skip hbst)
  cases hn : decNat x with
  | none =>
    have hnone : decodeRawTriInstance x = none := by simp only [decodeRawTriInstance, hn]
    have hok0 : s1.regs rOk = 0 := by simpa [RAMState.init, hn] using h1.2.2.2
    exact (hfail7 hb1 hok0 hs1_out hnone).weaken (fun _ h _ => h) (by omega) le_rfl le_rfl
  | some ns1 =>
    rcases ns1 with ⟨n, tail1⟩
    have h1' := h1.2.2.2; simp only [RAMState.init, hn] at h1'
    obtain ⟨hok1, hn1, hinp1⟩ := h1'
    have hlen1 := decNat_length_eq hn
    -- Step 2: ifNz rOk parseSitesProg .skip
    have hps : HSpec parseSitesProg s1
        (fun s2 => s2.regs rN = n ∧ s2.out = [] ∧ s2.regs rOk ≤ 1 ∧
          match decSites n tail1 with
          | some (sites, rest) => s2.regs rOk = 1 ∧ s2.inp = rest ∧ MemStoresSites s2.mem sites
          | none => s2.regs rOk = 0)
        (n * (12 * tail1.length + 45) + 4) V M := by
      unfold parseSitesProg seqList
      refine HSpec.seq_bound (k1 := 1) (k2 := n * (12 * tail1.length + 45) + 3) (by omega)
        (HSpec.setConst (dst := rI) (val := 0) hb1 (Nat.zero_le V)) fun sa ha hba => ?_
      have hsa_ok : sa.regs rOk = 1 := by subst ha; simp [hok1]
      have hsa_N : sa.regs rN = n := by subst ha; simp [hn1]
      have hsa_I : sa.regs rI = 0 := by subst ha; simp
      have hsa_inp : sa.inp = tail1 := by subst ha; exact hinp1
      have hsa_out : sa.out = [] := by subst ha; exact hs1_out
      refine HSpec.seq_bound (k1 := 2) (k2 := n * (12 * tail1.length + 45) + 1) (by omega)
        (setSitesCondProg_hspec hba (by omega) (by omega)) fun sb hb hbb => ?_
      have hsb_N : sb.regs rN = n := by rw [hb.1.1 rN (by simp [show rN ≠ rTmp4 by decide]), hsa_N]
      have hsb_I : sb.regs rI = 0 := by rw [hb.1.1 rI (by simp [show rI ≠ rTmp4 by decide]), hsa_I]
      have hsb_ok : sb.regs rOk = 1 := by rw [hb.1.1 rOk (by simp [show rOk ≠ rTmp4 by decide]), hsa_ok]
      have hsb_T4 : sb.regs rTmp4 = if 0 < n then 1 else 0 := by rw [hb.2, hsa_I, hsa_N, hsa_ok]; simp
      have hsb_inp : sb.inp = tail1 := hb.1.2.2.1.trans hsa_inp
      have hsb_out : sb.out = [] := hb.1.2.2.2.trans hsa_out
      have hsb_mem : MemStoresSites sb.mem [] := fun _ hi => by simp at hi
      refine (parseSitesLoop_hspec hV2 n 0 n [] sb hbb (by omega) rfl (by omega) (by omega)
        (by rw [hsb_inp]; omega) hsb_N hsb_I hsb_ok hsb_T4 hsb_mem hsb_out).weaken
        ?_ (by rw [hsb_inp]) le_rfl le_rfl
      intro sf hf _; simpa [hsb_inp] using hf
    refine HSpec.seq_bound (k1 := n * (12 * tail1.length + 45) + 5) (k2 := 37 * x.length + 100)
      (by have : n * tail1.length ≤ x.length * x.length := Nat.mul_le_mul (by omega) (by omega); nlinarith)
      (HSpec.ifNz_true rOk _ _ (by omega) hps) fun s2 h2 hb2 => ?_
    obtain ⟨hs2_N, hs2_out, hs2_okle, hs2_dec⟩ := h2
    -- Step 3..8: if decSites failed, skip all 6; otherwise continue step by step!
    cases hs : decSites n tail1 with
    | none =>
      rw [hs] at hs2_dec
      have hnone : decodeRawTriInstance x = none := by simp only [decodeRawTriInstance, hn, hs]
      refine HSpec.seq_bound (k1 := 2) (k2 := 10) (by omega) (hskip1 hb2 hs2_dec) fun s hs' h => by
        subst hs'
        refine HSpec.seq_bound (k1 := 2) (k2 := 8) (by omega) (hskip1 h hs2_dec) fun s hs' h => by
          subst hs'
          refine HSpec.seq_bound (k1 := 2) (k2 := 6) (by omega) (hskip1 h hs2_dec) fun s hs' h => by
            subst hs'
            refine HSpec.seq_bound (k1 := 2) (k2 := 4) (by omega) (hskip1 h hs2_dec) fun s hs' h => by
              subst hs'
              refine HSpec.seq_bound (k1 := 2) (k2 := 2) (by omega) (hskip1 h hs2_dec) fun s hs' h => by
                subst hs'
                refine (hskip1 h hs2_dec).weaken ?_ le_rfl le_rfl le_rfl
                intro sf hsf _; subst hsf; exact ⟨hs2_out, by omega, by rw [hnone]; exact hs2_dec⟩
    | some ps2 =>
      rcases ps2 with ⟨sites, tail2⟩; rw [hs] at hs2_dec
      obtain ⟨hok2, hinp2, hmem2⟩ := hs2_dec
      obtain ⟨hsites_len, htail2_le, _⟩ := decSites_bounds hs
      -- Step 3: readSignProg rASign
      refine HSpec.seq_bound (k1 := 7) (k2 := 37 * x.length + 93) (by omega)
        (HSpec.ifNz_true rOk _ _ (by omega)
          (readSignProg_hspec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb2 hV2))
        fun s3 h3 hb3 => ?_
      have hs3_N : s3.regs rN = n := by rw [h3.1 rN (by decide) (by decide) (by decide) (by decide), hs2_N]
      have hs3_mem : MemStoresSites s3.mem sites := by rw [h3.2.1]; exact hmem2
      have hs3_out : s3.out = [] := h3.2.2.1.trans hs2_out
      have h3' := h3.2.2.2; rw [hinp2] at h3'
      cases tail2 with
      | nil =>
        have hnone : decodeRawTriInstance x = none := by simp only [decodeRawTriInstance, hn, hs]
        have hok0 : s3.regs rOk = 0 := h3'
        refine HSpec.seq_bound (k1 := 2) (k2 := 8) (by omega) (hskip1 hb3 hok0) fun s hs' h => by
          subst hs'
          refine HSpec.seq_bound (k1 := 2) (k2 := 6) (by omega) (hskip1 h hok0) fun s hs' h => by
            subst hs'
            refine HSpec.seq_bound (k1 := 2) (k2 := 4) (by omega) (hskip1 h hok0) fun s hs' h => by
              subst hs'
              refine HSpec.seq_bound (k1 := 2) (k2 := 2) (by omega) (hskip1 h hok0) fun s hs' h => by
                subst hs'
                refine (hskip1 h hok0).weaken ?_ le_rfl le_rfl le_rfl
                intro sf hsf _; subst hsf; exact ⟨hs3_out, by omega, by rw [hnone]; exact hok0⟩
      | cons aSign tail3 =>
        obtain ⟨hok3, haSign3, hinp3⟩ := h3'
        -- Step 4: readUnaryProg rANum
        refine HSpec.seq_bound (k1 := 6 * tail3.length + 15) (k2 := 31 * x.length + 78) (by simp at htail2_le; omega)
          (HSpec.ifNz_true rOk _ _ (by omega)
            ((readUnaryProg_hspec (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb3
              (by rw [hinp3]; simp at htail2_le; omega)).weaken (fun _ h _ => h) (by rw [hinp3]) le_rfl le_rfl))
          fun s4 h4 hb4 => ?_
        have hs4_N : s4.regs rN = n := by rw [h4.1 rN (by decide) (by decide) (by decide) (by decide) (by decide), hs3_N]
        have hs4_AS : s4.regs rASign = aSign.toNat := by
          rw [h4.1 rASign (by decide) (by decide) (by decide) (by decide) (by decide), haSign3]
        have hs4_mem : MemStoresSites s4.mem sites := by rw [h4.2.1]; exact hs3_mem
        have hs4_out : s4.out = [] := h4.2.2.1.trans hs3_out
        have h4' := h4.2.2.2; rw [hinp3] at h4'
        cases ha : decNat tail3 with
        | none =>
          rw [ha] at h4'
          have hnone : decodeRawTriInstance x = none := by simp only [decodeRawTriInstance, hn, hs, ha]
          refine HSpec.seq_bound (k1 := 2) (k2 := 6) (by omega) (hskip1 hb4 h4') fun s hs' h => by
            subst hs'
            refine HSpec.seq_bound (k1 := 2) (k2 := 4) (by omega) (hskip1 h h4') fun s hs' h => by
              subst hs'
              refine HSpec.seq_bound (k1 := 2) (k2 := 2) (by omega) (hskip1 h h4') fun s hs' h => by
                subst hs'
                refine (hskip1 h h4').weaken ?_ le_rfl le_rfl le_rfl
                intro sf hsf _; subst hsf; exact ⟨hs4_out, by omega, by rw [hnone]; exact h4'⟩
        | some as4 =>
          rcases as4 with ⟨aNum, tail4⟩; rw [ha] at h4'
          obtain ⟨hok4, haNum4, hinp4⟩ := h4'
          have hlen4 := decNat_length_eq ha
          -- Step 5: readSignProg rBSign
          refine HSpec.seq_bound (k1 := 7) (k2 := 31 * x.length + 71) (by omega)
            (HSpec.ifNz_true rOk _ _ (by omega)
              (readSignProg_hspec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb4 hV2))
            fun s5 h5 hb5 => ?_
          have hs5_N : s5.regs rN = n := by rw [h5.1 rN (by decide) (by decide) (by decide) (by decide), hs4_N]
          have hs5_AS : s5.regs rASign = aSign.toNat := by rw [h5.1 rASign (by decide) (by decide) (by decide) (by decide), hs4_AS]
          have hs5_AN : s5.regs rANum = aNum := by rw [h5.1 rANum (by decide) (by decide) (by decide) (by decide), haNum4]
          have hs5_mem : MemStoresSites s5.mem sites := by rw [h5.2.1]; exact hs4_mem
          have hs5_out : s5.out = [] := h5.2.2.1.trans hs4_out
          have h5' := h5.2.2.2; rw [hinp4] at h5'
          cases tail4 with
          | nil =>
            have hnone : decodeRawTriInstance x = none := by simp only [decodeRawTriInstance, hn, hs, ha]
            refine HSpec.seq_bound (k1 := 2) (k2 := 4) (by omega) (hskip1 hb5 h5') fun s hs' h => by
              subst hs'
              refine HSpec.seq_bound (k1 := 2) (k2 := 2) (by omega) (hskip1 h h5') fun s hs' h => by
                subst hs'
                refine (hskip1 h h5').weaken ?_ le_rfl le_rfl le_rfl
                intro sf hsf _; subst hsf; exact ⟨hs5_out, by omega, by rw [hnone]; exact h5'⟩
          | cons bSign tail5 =>
            obtain ⟨hok5, hbSign5, hinp5⟩ := h5'
            -- Step 6: readUnaryProg rBNum
            refine HSpec.seq_bound (k1 := 6 * tail5.length + 15) (k2 := 25 * x.length + 56)
              (by simp at htail2_le hlen4; omega)
              (HSpec.ifNz_true rOk _ _ (by omega)
                ((readUnaryProg_hspec (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb5
                  (by rw [hinp5]; simp at htail2_le hlen4; omega)).weaken (fun _ h _ => h) (by rw [hinp5]) le_rfl le_rfl))
              fun s6 h6 hb6 => ?_
            have hs6_N : s6.regs rN = n := by rw [h6.1 rN (by decide) (by decide) (by decide) (by decide) (by decide), hs5_N]
            have hs6_AS : s6.regs rASign = aSign.toNat := by rw [h6.1 rASign (by decide) (by decide) (by decide) (by decide) (by decide), hs5_AS]
            have hs6_AN : s6.regs rANum = aNum := by rw [h6.1 rANum (by decide) (by decide) (by decide) (by decide) (by decide), hs5_AN]
            have hs6_BS : s6.regs rBSign = bSign.toNat := by rw [h6.1 rBSign (by decide) (by decide) (by decide) (by decide) (by decide), hbSign5]
            have hs6_mem : MemStoresSites s6.mem sites := by rw [h6.2.1]; exact hs5_mem
            have hs6_out : s6.out = [] := h6.2.2.1.trans hs5_out
            have h6' := h6.2.2.2; rw [hinp5] at h6'
            cases hb : decNat tail5 with
            | none =>
              rw [hb] at h6'
              have hnone : decodeRawTriInstance x = none := by simp only [decodeRawTriInstance, hn, hs, ha, hb]
              refine HSpec.seq_bound (k1 := 2) (k2 := 2) (by omega) (hskip1 hb6 h6') fun s hs' h => by
                subst hs'
                refine (hskip1 h h6').weaken ?_ le_rfl le_rfl le_rfl
                intro sf hsf _; subst hsf; exact ⟨hs6_out, by omega, by rw [hnone]; exact h6'⟩
            | some bs6 =>
              rcases bs6 with ⟨bNum, tail6⟩; rw [hb] at h6'
              obtain ⟨hok6, hbNum6, hinp6⟩ := h6'
              have hlen6 := decNat_length_eq hb
              -- Step 7: readUnaryProg rDenom
              refine HSpec.seq_bound (k1 := 6 * tail6.length + 15) (k2 := 19 * x.length + 41)
                (by simp at htail2_le hlen4 hlen6; omega)
                (HSpec.ifNz_true rOk _ _ (by omega)
                  ((readUnaryProg_hspec (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb6
                    (by rw [hinp6]; simp at htail2_le hlen4 hlen6; omega)).weaken (fun _ h _ => h) (by rw [hinp6]) le_rfl le_rfl))
                fun s7 h7 hb7 => ?_
              have hs7_N : s7.regs rN = n := by rw [h7.1 rN (by decide) (by decide) (by decide) (by decide) (by decide), hs6_N]
              have hs7_AS : s7.regs rASign = aSign.toNat := by rw [h7.1 rASign (by decide) (by decide) (by decide) (by decide) (by decide), hs6_AS]
              have hs7_AN : s7.regs rANum = aNum := by rw [h7.1 rANum (by decide) (by decide) (by decide) (by decide) (by decide), hs6_AN]
              have hs7_BS : s7.regs rBSign = bSign.toNat := by rw [h7.1 rBSign (by decide) (by decide) (by decide) (by decide) (by decide), hs6_BS]
              have hs7_BN : s7.regs rBNum = bNum := by rw [h7.1 rBNum (by decide) (by decide) (by decide) (by decide) (by decide), hbNum6]
              have hs7_mem : MemStoresSites s7.mem sites := by rw [h7.2.1]; exact hs6_mem
              have hs7_out : s7.out = [] := h7.2.2.1.trans hs6_out
              have h7' := h7.2.2.2; rw [hinp6] at h7'
              cases hd : decNat tail6 with
              | none =>
                rw [hd] at h7'
                have hnone : decodeRawTriInstance x = none := by simp only [decodeRawTriInstance, hn, hs, ha, hb, hd]
                refine (hskip1 hb7 h7').weaken ?_ (by omega) le_rfl le_rfl
                intro sf hsf _; subst hsf; exact ⟨hs7_out, by omega, by rw [hnone]; exact h7'⟩
              | some dr =>
                rcases dr with ⟨denom, rest⟩; rw [hd] at h7'
                obtain ⟨hok7, hden7, hinp7⟩ := h7'
                -- Step 8: checkEOFProg rOk rTmp1
                refine (HSpec.ifNz_true rOk _ _ (by omega)
                  (checkEOFProg_hspec (by decide) hb7 hV2)).weaken ?_ (by omega) le_rfl le_rfl
                intro s8 h8 _
                have hs8_out : s8.out = [] := h8.2.2.1.trans hs7_out
                have hs8_ok : s8.regs rOk = if rest = [] then 1 else 0 := by rw [h8.2.2.2, hinp7]
                refine ⟨hs8_out, by rw [hs8_ok]; split_ifs <;> omega, ?_⟩
                cases rest with
                | cons _ _ =>
                  have hnone : decodeRawTriInstance x = none := by simp only [decodeRawTriInstance, hn, hs, ha, hb, hd]
                  rw [hnone]; simpa using hs8_ok
                | nil =>
                  have hsome : decodeRawTriInstance x = some ⟨sites, aSign, aNum, bSign, bNum, denom⟩ := by
                    simp only [decodeRawTriInstance, hn, hs, ha, hb, hd]
                  rw [hsome]
                  refine ⟨by simpa using hs8_ok,
                    by rw [h8.1 rN (by decide) (by decide), hs7_N, hsites_len],
                    by rw [h8.1 rASign (by decide) (by decide), hs7_AS],
                    by rw [h8.1 rANum (by decide) (by decide), hs7_AN],
                    by rw [h8.1 rBSign (by decide) (by decide), hs7_BS],
                    by rw [h8.1 rBNum (by decide) (by decide), hs7_BN],
                    by rw [h8.1 rDenom (by decide) (by decide), hden7],
                    by rw [h8.2.1]; exact hs7_mem⟩

/-! ### Canonical Induced Edge List & RAM Edge Enumerator -/

/-- Canonical list of induced triangular-lattice edges `(i, j)` with `i < j < sites.length`. -/
def rawEdges (sites : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range sites.length).flatMap fun i =>
    ((List.range sites.length).filter fun j =>
      decide (i < j) &&
      triAdjNat (sites.getD i (0, 0)).1 (sites.getD i (0, 0)).2
                (sites.getD j (0, 0)).1 (sites.getD j (0, 0)).2).map fun j => (i, j)

lemma rawEdges_length_le (sites : List (ℕ × ℕ)) :
    (rawEdges sites).length ≤ sites.length * sites.length := by
  unfold rawEdges
  rw [List.length_flatMap]
  calc ((List.range sites.length).map _).sum
      ≤ ((List.range sites.length).map fun _ => sites.length).sum := by
        apply List.sum_le_sum
        intro i _
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans (by simp)
    _ = sites.length * sites.length := by simp [List.map_const', List.sum_replicate]

lemma rawEdges_nodup (sites : List (ℕ × ℕ)) : (rawEdges sites).Nodup := by
  unfold rawEdges
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · exact (List.nodup_range.filter _).map (fun _ _ h => (Prod.mk.inj h).2)
  · refine List.nodup_range.imp_of_mem ?_
    intro i _ j _ hij
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro a ha hb
    rw [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩
    rcases hb with ⟨_, _, heq⟩
    exact hij (Prod.mk.inj heq).1.symm

lemma mem_rawEdges_iff {sites : List (ℕ × ℕ)} {u v : ℕ} :
    (u, v) ∈ rawEdges sites ↔
      ∃ (hu : u < sites.length) (hv : v < sites.length),
        u < v ∧ triAdjNat sites[u].1 sites[u].2 sites[v].1 sites[v].2 = true := by
  unfold rawEdges
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hij, hadj⟩, rfl, rfl⟩
    refine ⟨hi, hj, hij, ?_⟩
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hadj
    exact hadj
  · rintro ⟨hu, hv, huv, hadj⟩
    refine ⟨u, hu, v, ⟨hv, huv, ?_⟩, rfl, rfl⟩
    rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv]
    exact hadj

lemma rawEdges_length_eq_numEdges (inst : RawTriInstance) (hwf : inst.WellFormed) :
    (rawEdges inst.sites).length = (inst.toGraph hwf).numEdges := by
  let G := inst.toGraph hwf
  have hcard : (rawEdges inst.sites).toFinset.card = (rawEdges inst.sites).length :=
    List.toFinset_card_of_nodup (rawEdges_nodup inst.sites)
  rw [← hcard]
  unfold InducedTriangularGraph.numEdges InducedTriangularGraph.edges
  refine Finset.card_bij (fun p hp =>
    have hmem := mem_rawEdges_iff.mp (List.mem_toFinset.mp hp)
    (⟨p.1, by simp [G, RawTriInstance.toGraph, InducedTriangularGraph.numQubits, rawSitesToPoints]; exact hmem.1⟩,
     ⟨p.2, by simp [G, RawTriInstance.toGraph, InducedTriangularGraph.numQubits, rawSitesToPoints]; exact hmem.2.1⟩))
    ?_ ?_ ?_
  · intro p hp
    have hmem := mem_rawEdges_iff.mp (List.mem_toFinset.mp hp)
    rcases hmem with ⟨hu, hv, huv, hadj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨huv, ?_⟩
    have := (triAdjNat_iff_triAdj _ _ _ _).mp hadj
    simpa [G, RawTriInstance.toGraph, rawSitesToPoints] using this
  · intro p1 _ p2 _ heq
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    exact Prod.ext (congrArg Fin.val h1) (congrArg Fin.val h2)
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    have ha : a.val < inst.sites.length := by
      simpa [G, RawTriInstance.toGraph, InducedTriangularGraph.numQubits, rawSitesToPoints] using a.isLt
    have hb : b.val < inst.sites.length := by
      simpa [G, RawTriInstance.toGraph, InducedTriangularGraph.numQubits, rawSitesToPoints] using b.isLt
    have hadj : triAdjNat inst.sites[a.val].1 inst.sites[a.val].2 inst.sites[b.val].1 inst.sites[b.val].2 = true := by
      rw [triAdjNat_iff_triAdj]
      simpa [G, RawTriInstance.toGraph, rawSitesToPoints] using hab.2
    refine ⟨(a.val, b.val), List.mem_toFinset.mpr (mem_rawEdges_iff.mpr ⟨ha, hb, hab.1, hadj⟩), ?_⟩
    exact Prod.ext rfl rfl

/-- Memory predicate: `mem` stores `edges` starting at offset `2 * n`. -/
def MemStoresEdges (mem : List ℕ) (n : ℕ) (edges : List (ℕ × ℕ)) : Prop :=
  ∀ e (he : e < edges.length),
    memRead mem (2 * n + 2 * e) = edges[e].1 ∧ memRead mem (2 * n + 2 * e + 1) = edges[e].2

/-- Count all induced edges `(i, j)` with `i < j < rN` into `rE`.
    When `storeEdges = true`, also stores the first `min(rE, 2 * rN)` edges at `mem[2*n + 2*e]`. -/
def countEdgesInnerStep (storeEdges : Bool) : RAMProg 40 :=
  seqList [
    .add rJ rJ rAddr,
    .loadArr rAddr rX2,
    .setConst rTmp1 1,
    .add rAddr rTmp1 rAddr,
    .loadArr rAddr rY2,
    triAdjProg rX1 rY1 rX2 rY2 rVal rTmp1 rTmp2 rTmp3 rTmp4,
    .ifNz rVal (seqList [
      (if storeEdges then
        seqList [
          .add rN rN rTmp1, -- 2*n
          .lt rE rTmp1 rTmp2,
          .ifNz rTmp2 (seqList [
            .add rE rE rAddr,
            .add rAddr rTmp1 rAddr, -- 2*n + 2*e
            .storeArr rAddr rI,
            .setConst rTmp3 1,
            .add rAddr rTmp3 rAddr,
            .storeArr rAddr rJ
          ]) .skip
        ]
       else .skip),
      .setConst rTmp1 1,
      .add rE rTmp1 rE
    ]) .skip,
    .setConst rTmp1 1,
    .add rJ rTmp1 rJ,
    .lt rJ rN rTmp5
  ]

def countEdgesOuterStep (storeEdges : Bool) : RAMProg 40 :=
  seqList [
    .add rI rI rAddr,
    .loadArr rAddr rX1,
    .setConst rTmp1 1,
    .add rAddr rTmp1 rAddr,
    .loadArr rAddr rY1,
    .setConst rTmp1 1,
    .add rI rTmp1 rJ,
    .lt rJ rN rTmp5,
    .whileNz rTmp5 (countEdgesInnerStep storeEdges),
    .setConst rTmp1 1,
    .add rI rTmp1 rI,
    .lt rI rN rTmp4
  ]

def countEdgesProg (storeEdges : Bool) : RAMProg 40 :=
  seqList [
    .setConst rE 0,
    .setConst rI 0,
    .lt rI rN rTmp4,
    .whileNz rTmp4 (countEdgesOuterStep storeEdges)
  ]

/-- Edges with first endpoint `i` and second endpoint `≥ j`. -/
def edgesFromIJ (sites : List (ℕ × ℕ)) (i j : ℕ) : List (ℕ × ℕ) :=
  ((List.range' j (sites.length - j)).filter fun k =>
    triAdjNat (sites.getD i (0, 0)).1 (sites.getD i (0, 0)).2
              (sites.getD k (0, 0)).1 (sites.getD k (0, 0)).2).map fun k => (i, k)

/-- Edges with first endpoint `≥ i`. -/
def edgesFromI (sites : List (ℕ × ℕ)) (i : ℕ) : List (ℕ × ℕ) :=
  (List.range' i (sites.length - i)).flatMap fun a => edgesFromIJ sites a (a + 1)

lemma edgesFromI_zero (sites : List (ℕ × ℕ)) : edgesFromI sites 0 = rawEdges sites := by
  unfold edgesFromI edgesFromIJ rawEdges
  simp only [Nat.sub_zero]
  rw [← List.range_eq_range']
  have hcongr : ∀ {l : List ℕ} {f g : ℕ → List (ℕ × ℕ)},
      (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g := by
    intro l f g h
    induction l with
    | nil => rfl
    | cons a l ih => simp [h a (by simp), ih (fun b hb => h b (by simp [hb]))]
  refine hcongr fun i hi => ?_
  rw [List.mem_range] at hi
  congr 1
  have h1 : (List.range sites.length).filter (fun j => decide (i < j) &&
      triAdjNat (sites.getD i (0, 0)).1 (sites.getD i (0, 0)).2
                (sites.getD j (0, 0)).1 (sites.getD j (0, 0)).2) =
      ((List.range sites.length).filter (fun j => decide (i < j))).filter (fun j =>
      triAdjNat (sites.getD i (0, 0)).1 (sites.getD i (0, 0)).2
                (sites.getD j (0, 0)).1 (sites.getD j (0, 0)).2) := by
    rw [List.filter_filter]; congr 1; funext j; exact Bool.and_comm _ _
  rw [h1]
  congr 1
  have hsplit : List.range sites.length = List.range (i + 1) ++ List.range' (i + 1) (sites.length - (i + 1)) := by
    rw [List.range_eq_range', List.range_eq_range']
    have := List.range'_append (s := 0) (m := i + 1) (n := sites.length - (i + 1)) (step := 1)
    simpa [Nat.add_sub_of_le (Nat.succ_le_of_lt hi)] using this.symm
  rw [hsplit, List.filter_append]
  have hleft : (List.range (i + 1)).filter (fun j => decide (i < j)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro j hj; rw [List.mem_range] at hj; simp; omega
  have hright : (List.range' (i + 1) (sites.length - (i + 1))).filter (fun j => decide (i < j)) =
      List.range' (i + 1) (sites.length - (i + 1)) := by
    rw [List.filter_eq_self]
    intro j hj; rw [List.mem_range'] at hj; simp; omega
  rw [hleft, hright, List.nil_append]

private lemma countEdgesInner_hspec (storeEdges : Bool) (sites : List (ℕ × ℕ)) {V M : ℕ}
    (hVsite : ∀ p ∈ sites, p.1 + 1 ≤ V ∧ p.2 + 1 ≤ V)
    (hVn : sites.length * sites.length + 6 * sites.length + 2 ≤ V)
    (hM : (if storeEdges then 6 * sites.length else 0) ≤ M) :
    ∀ (rem j i : ℕ) (pref : List (ℕ × ℕ)) (s : RAMState 40),
      ValBounded s V M →
      (hjr : j + rem = sites.length) → (hij : i < j) →
      s.regs rN = sites.length → s.regs rI = i → s.regs rJ = j →
      s.regs rE = pref.length → pref.length + rem ≤ sites.length * sites.length →
      s.regs rX1 = (sites[i]'(by omega)).1 →
      s.regs rY1 = (sites[i]'(by omega)).2 →
      s.regs rTmp5 = (if j < sites.length then 1 else 0) →
      MemStoresSites s.mem sites →
      (storeEdges = true → MemStoresEdges s.mem sites.length (pref.take (2 * sites.length))) →
      HSpec (.whileNz rTmp5 (countEdgesInnerStep storeEdges)) s
        (fun s' =>
          (∀ r, r ∈ ([rN, rASign, rANum, rBSign, rBNum, rDenom, rI] : List Reg) → s'.regs r = s.regs r) ∧
          s'.inp = s.inp ∧ s'.out = s.out ∧
          s'.regs rE = (pref ++ edgesFromIJ sites i j).length ∧
          MemStoresSites s'.mem sites ∧
          (storeEdges = true →
            MemStoresEdges s'.mem sites.length ((pref ++ edgesFromIJ sites i j).take (2 * sites.length))))
        (80 * rem + 1) V M := by
  intro rem
  induction rem with
  | zero =>
    intro j i pref s hs hjr hij hN hI hJ hE _ _ _ hT5 hsites hedges
    have hT5_0 : s.regs rTmp5 = 0 := by rw [hT5]; simp [show ¬ j < sites.length by omega]
    refine (HSpec.whileNz_false rTmp5 _ hs hT5_0).weaken ?_ (by omega) le_rfl le_rfl
    intro s' h' _; subst h'
    have hemp : edgesFromIJ sites i j = [] := by unfold edgesFromIJ; simp [show sites.length - j = 0 by omega]
    refine ⟨fun _ _ => rfl, rfl, rfl, by simp [hemp, hE], hsites, fun hst => by simpa [hemp] using hedges hst⟩
  | succ rem ih =>
    intro j i pref s hs hjr hij hN hI hJ hE hpref_le hX1 hY1 hT5 hsites hedges
    have hjlt : j < sites.length := by omega
    have hilt : i < sites.length := by omega
    have hT5_1 : s.regs rTmp5 = 1 := by rw [hT5]; simp [hjlt]
    let adjB : Bool := triAdjNat sites[i].1 sites[i].2 sites[j].1 sites[j].2
    let pref1 : List (ℕ × ℕ) := if adjB then pref ++ [(i, j)] else pref
    have hstep : HSpec (countEdgesInnerStep storeEdges) s
        (fun s' =>
          (∀ r, r ∈ ([rN, rASign, rANum, rBSign, rBNum, rDenom, rI, rX1, rY1] : List Reg) → s'.regs r = s.regs r) ∧
          s'.inp = s.inp ∧ s'.out = s.out ∧
          s'.regs rJ = j + 1 ∧ s'.regs rE = pref1.length ∧
          s'.regs rTmp5 = (if j + 1 < sites.length then 1 else 0) ∧
          MemStoresSites s'.mem sites ∧
          (storeEdges = true → MemStoresEdges s'.mem sites.length (pref1.take (2 * sites.length)))) 78 V M := by
      unfold countEdgesInnerStep seqList
      -- Load (x2, y2) from mem[2*j], mem[2*j+1]
      refine HSpec.seq_bound (k1 := 1) (k2 := 77) (by omega)
        (HSpec.add hs (by rw [hJ]; omega)) fun s1 h1 hb1 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 76) (by omega) (HSpec.loadArr hb1) fun s2 h2 hb2 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 75) (by omega)
        (HSpec.setConst (dst := rTmp1) (val := 1) hb2 (by omega)) fun s3 h3 hb3 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 74) (by omega)
        (HSpec.add hb3 (by subst h3; subst h2; subst h1; simp [hJ]; omega))
        fun s4 h4 hb4 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 73) (by omega) (HSpec.loadArr hb4) fun s5 h5 hb5 => ?_
      have hs5_keep : ∀ r, r ≠ rAddr → r ≠ rX2 → r ≠ rY2 → r ≠ rTmp1 → s5.regs r = s.regs r := by
        intro r hA hX hY hT; subst h5; subst h4; subst h3; subst h2; subst h1
        simp [RAMState.setReg, Function.update_of_ne, hA, hX, hY, hT]
      have hs5_mem : s5.mem = s.mem := by subst h5; subst h4; subst h3; subst h2; subst h1; rfl
      have hs5_inp : s5.inp = s.inp := by subst h5; subst h4; subst h3; subst h2; subst h1; rfl
      have hs5_out : s5.out = s.out := by subst h5; subst h4; subst h3; subst h2; subst h1; rfl
      have hs5_X2 : s5.regs rX2 = sites[j].1 := by
        subst h5; subst h4; subst h3; subst h2; subst h1
        simp only [RAMState.setReg, Function.update_of_ne (show rX2 ≠ rY2 by decide),
          Function.update_of_ne (show rX2 ≠ rAddr by decide),
          Function.update_of_ne (show rX2 ≠ rTmp1 by decide), Function.update_self, hJ]
        have := (hsites j hjlt).1; simpa [two_mul] using this
      have hs5_Y2 : s5.regs rY2 = sites[j].2 := by
        subst h5; subst h4; subst h3; subst h2; subst h1
        simp only [RAMState.setReg, Function.update_self,
          Function.update_of_ne (show rAddr ≠ rTmp1 by decide),
          Function.update_of_ne (show rAddr ≠ rX2 by decide), hJ]
        have := (hsites j hjlt).2; simpa [two_mul] using this
      have hs5_X1 : s5.regs rX1 = sites[i].1 := by rw [hs5_keep rX1 (by decide) (by decide) (by decide) (by decide), hX1]
      have hs5_Y1 : s5.regs rY1 = sites[i].2 := by rw [hs5_keep rY1 (by decide) (by decide) (by decide) (by decide), hY1]
      have hbi := hVsite sites[i] (List.getElem_mem hilt)
      have hbj := hVsite sites[j] (List.getElem_mem hjlt)
      -- Call triAdjProg
      refine HSpec.seq_bound (k1 := 50) (k2 := 23) (by omega)
        (triAdjProg_hspec (by decide) hb5 (by omega)
          (by rw [hs5_X1]; exact hbi.1) (by rw [hs5_Y1]; exact hbi.2)
          (by rw [hs5_X2]; exact hbj.1) (by rw [hs5_Y2]; exact hbj.2)) fun s6 h6 hb6 => ?_
      have hs6_keep : ∀ r, r ∈ ([rN, rASign, rANum, rBSign, rBNum, rDenom, rI, rJ, rE, rX1, rY1] : List Reg) →
          s6.regs r = s.regs r := by
        intro r hr
        have h1' : s6.regs r = s5.regs r := h6.1.1 r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        rw [h1']; apply hs5_keep <;>
          (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr;
           rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      have hs6_val : s6.regs rVal = if adjB then 1 else 0 := by
        rw [h6.2, hs5_X1, hs5_Y1, hs5_X2, hs5_Y2]
      have hs6_mem : s6.mem = s.mem := h6.1.2.1.trans hs5_mem
      have hs6_inp : s6.inp = s.inp := h6.1.2.2.1.trans hs5_inp
      have hs6_out : s6.out = s.out := h6.1.2.2.2.trans hs5_out
      -- Branch on rVal (whether edge (i,j) is present)
      have hbranch : HSpec (.ifNz rVal (seqList [
          (if storeEdges then seqList [.add rN rN rTmp1, .lt rE rTmp1 rTmp2,
            .ifNz rTmp2 (seqList [.add rE rE rAddr, .add rAddr rTmp1 rAddr, .storeArr rAddr rI,
              .setConst rTmp3 1, .add rAddr rTmp3 rAddr, .storeArr rAddr rJ]) .skip] else .skip),
          .setConst rTmp1 1, .add rE rTmp1 rE]) .skip) s6
          (fun s7 =>
            (∀ r, r ∈ ([rN, rASign, rANum, rBSign, rBNum, rDenom, rI, rJ, rX1, rY1] : List Reg) → s7.regs r = s.regs r) ∧
            s7.inp = s.inp ∧ s7.out = s.out ∧ s7.regs rE = pref1.length ∧
            MemStoresSites s7.mem sites ∧
            (storeEdges = true → MemStoresEdges s7.mem sites.length (pref1.take (2 * sites.length)))) 18 V M := by
        cases hadj : adjB with
        | false =>
          have hv0 : s6.regs rVal = 0 := by simp [hs6_val, hadj]
          refine (HSpec.ifNz_false rVal _ _ hv0 (HSpec.skip hb6)).weaken ?_ (by omega) le_rfl le_rfl
          intro s7 h7 _; subst h7
          refine ⟨fun r hr => hs6_keep r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto),
            hs6_inp, hs6_out, by simp [pref1, hadj, hs6_keep rE (by simp), hE],
            by rw [hs6_mem]; exact hsites,
            fun hst => by rw [hs6_mem]; simpa [pref1, hadj] using hedges hst⟩
        | true =>
          have hv1 : s6.regs rVal = 1 := by simp [hs6_val, hadj]
          have hthn : HSpec (seqList [
              (if storeEdges then seqList [.add rN rN rTmp1, .lt rE rTmp1 rTmp2,
                .ifNz rTmp2 (seqList [.add rE rE rAddr, .add rAddr rTmp1 rAddr, .storeArr rAddr rI,
                  .setConst rTmp3 1, .add rAddr rTmp3 rAddr, .storeArr rAddr rJ]) .skip] else .skip),
              .setConst rTmp1 1, .add rE rTmp1 rE]) s6
              (fun s7 =>
                (∀ r, r ∈ ([rN, rASign, rANum, rBSign, rBNum, rDenom, rI, rJ, rX1, rY1] : List Reg) → s7.regs r = s.regs r) ∧
                s7.inp = s.inp ∧ s7.out = s.out ∧ s7.regs rE = pref1.length ∧
                MemStoresSites s7.mem sites ∧
                (storeEdges = true → MemStoresEdges s7.mem sites.length (pref1.take (2 * sites.length)))) 15 V M := by
            -- First execute the optional store block (≤ 12 steps), leaving all key regs + rE intact!
            have hst_block : HSpec (if storeEdges then seqList [.add rN rN rTmp1, .lt rE rTmp1 rTmp2,
                .ifNz rTmp2 (seqList [.add rE rE rAddr, .add rAddr rTmp1 rAddr, .storeArr rAddr rI,
                  .setConst rTmp3 1, .add rAddr rTmp3 rAddr, .storeArr rAddr rJ]) .skip] else .skip) s6
                (fun sa =>
                  (∀ r, r ∈ ([rN, rASign, rANum, rBSign, rBNum, rDenom, rI, rJ, rE, rX1, rY1] : List Reg) → sa.regs r = s.regs r) ∧
                  sa.inp = s.inp ∧ sa.out = s.out ∧
                  MemStoresSites sa.mem sites ∧
                  (storeEdges = true → MemStoresEdges sa.mem sites.length (pref1.take (2 * sites.length)))) 12 V M := by
              cases storeEdges with
              | false =>
                refine (HSpec.skip hb6).weaken ?_ (by omega) le_rfl le_rfl
                intro sa ha _; subst ha
                exact ⟨hs6_keep, hs6_inp, hs6_out, by rw [hs6_mem]; exact hsites, by intro h; simp at h⟩
              | true =>
                simp only [↓reduceIte]
                unfold seqList
                have hs6_N : s6.regs rN = sites.length := by rw [hs6_keep rN (by simp), hN]
                have hs6_E : s6.regs rE = pref.length := by rw [hs6_keep rE (by simp), hE]
                have hs6_I : s6.regs rI = i := by rw [hs6_keep rI (by simp), hI]
                have hs6_J : s6.regs rJ = j := by rw [hs6_keep rJ (by simp), hJ]
                refine HSpec.seq_bound (k1 := 1) (k2 := 11) (by omega)
                  (HSpec.add hb6 (by rw [hs6_N]; omega)) fun sA hA hbA => ?_
                refine HSpec.seq_bound (k1 := 1) (k2 := 10) (by omega)
                  (HSpec.lt hbA (by omega)) fun sB hB hbB => ?_
                have hsB_T2 : sB.regs rTmp2 = if pref.length < 2 * sites.length then 1 else 0 := by
                  subst hB; subst hA
                  simp [RAMState.setReg, show rE ≠ rTmp1 by decide, hs6_E, hs6_N, two_mul]
                by_cases hltE : pref.length < 2 * sites.length
                · have hstore2 : HSpec (seqList [.add rE rE rAddr, .add rAddr rTmp1 rAddr, .storeArr rAddr rI,
                      .setConst rTmp3 1, .add rAddr rTmp3 rAddr, .storeArr rAddr rJ]) sB
                      (fun sa =>
                        (∀ r, r ∈ ([rN, rASign, rANum, rBSign, rBNum, rDenom, rI, rJ, rE, rX1, rY1] : List Reg) → sa.regs r = s.regs r) ∧
                        sa.inp = s.inp ∧ sa.out = s.out ∧
                        MemStoresSites sa.mem sites ∧
                        (true = true → MemStoresEdges sa.mem sites.length (pref1.take (2 * sites.length)))) 6 V M := by
                    unfold seqList
                    have hsB_E : sB.regs rE = pref.length := by subst hB; subst hA; simp [RAMState.setReg, show rE ≠ rTmp2 by decide, show rE ≠ rTmp1 by decide, hs6_E]
                    have hsB_T1 : sB.regs rTmp1 = 2 * sites.length := by subst hB; subst hA; simp [RAMState.setReg, show rTmp1 ≠ rTmp2 by decide, hs6_N, two_mul]
                    refine HSpec.seq_bound (k1 := 1) (k2 := 5) (by omega) (HSpec.add hbB (by rw [hsB_E]; omega)) fun p1 hp1 hbp1 => ?_
                    refine HSpec.seq_bound (k1 := 1) (k2 := 4) (by omega)
                      (HSpec.add hbp1 (by subst hp1; simp [RAMState.setReg, show rTmp1 ≠ rAddr by decide, hsB_E, hsB_T1]; omega))
                      fun p2 hp2 hbp2 => ?_
                    refine HSpec.seq_bound (k1 := 1) (k2 := 3) (by omega)
                      (HSpec.storeArr hbp2 (by subst hp2; subst hp1; simp [RAMState.setReg, show rTmp1 ≠ rAddr by decide, hsB_E, hsB_T1]; simp at hM; omega))
                      fun p3 hp3 hbp3 => ?_
                    refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega)
                      (HSpec.setConst (dst := rTmp3) (val := 1) hbp3 (by omega)) fun p4 hp4 hbp4 => ?_
                    refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
                      (HSpec.add hbp4 (by subst hp4; subst hp3; subst hp2; subst hp1; simp [hsB_E, hsB_T1]; omega))
                      fun p5 hp5 hbp5 => ?_
                    refine (HSpec.storeArr hbp5 (by subst hp5; subst hp4; subst hp3; subst hp2; subst hp1; simp [hsB_E, hsB_T1]; simp at hM; omega)).weaken ?_ le_rfl le_rfl le_rfl
                    intro p6 hp6 _
                    subst hp6; subst hp5; subst hp4; subst hp3; subst hp2; subst hp1; subst hB; subst hA
                    have haddr : s6.regs rE + s6.regs rE + (s6.regs rN + s6.regs rN) = 2 * sites.length + 2 * pref.length := by
                      rw [hs6_E, hs6_N]; omega
                    refine ⟨fun r hr => ?_, hs6_inp, hs6_out, ?_, ?_⟩
                    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
                        (rw [← hs6_keep _ (by simp)]; simp)
                    · intro k hk
                      simp only [setReg_regs, setReg_mem]
                      norm_num
                      simp only [haddr, hs6_mem]
                      rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega),
                          memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]
                      exact hsites k hk
                    · intro _ e he
                      have htake : pref1.take (2 * sites.length) = pref ++ [(i, j)] := by
                        simp only [pref1, hadj, ↓reduceIte]
                        rw [List.take_of_length_le (by simp; omega)]
                      generalize htk : pref1.take (2 * sites.length) = L at he ⊢
                      rw [htake] at htk; subst htk
                      simp only [setReg_regs, setReg_mem]
                      norm_num
                      simp only [haddr, hs6_I, hs6_J, hs6_mem]
                      simp only [List.length_append, List.length_singleton] at he
                      by_cases hep : e < pref.length
                      · rw [List.getElem_append_left hep]
                        rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega),
                            memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]
                        have hpe := hedges rfl e (by simp; omega)
                        simpa [List.take_of_length_le hltE.le] using hpe
                      · have heq : e = pref.length := by omega
                        subst heq
                        rw [List.getElem_append_right le_rfl]
                        simp only [Nat.sub_self, List.getElem_cons_zero]
                        exact ⟨by rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_self],
                               by rw [memRead_memWrite_self]⟩
                  exact (HSpec.ifNz_true rTmp2 _ _ (by simp [hsB_T2, hltE]) hstore2).weaken
                    (fun _ h _ => by simpa using h) (by omega) le_rfl le_rfl
                · refine (HSpec.ifNz_false rTmp2 _ _ (by simp [hsB_T2, hltE]) (HSpec.skip hbB)).weaken
                    ?_ (by omega) le_rfl le_rfl
                  intro sa ha _; subst ha; subst hB; subst hA
                  refine ⟨fun r hr => ?_, hs6_inp, hs6_out, by simp only [setReg_mem, hs6_mem]; exact hsites, ?_⟩
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
                      (rw [← hs6_keep _ (by simp)]; simp)
                  · intro _
                    have htake : pref1.take (2 * sites.length) = pref.take (2 * sites.length) := by
                      simp only [pref1, hadj, ↓reduceIte]
                      rw [List.take_append_of_le_length (by omega)]
                    simp only [htake, setReg_mem, hs6_mem]
                    exact hedges rfl
            unfold seqList
            refine HSpec.seq_bound (k1 := 12) (k2 := 2) (by omega) hst_block fun sa ha hba => ?_
            refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
              (HSpec.setConst (dst := rTmp1) (val := 1) hba (by omega)) fun sb hb hbb => ?_
            refine (HSpec.add hbb (by subst hb; simp [ha.1 rE (by simp), hE]; omega)).weaken
              ?_ le_rfl le_rfl le_rfl
            intro sc hc _; subst hc; subst hb
            refine ⟨fun r hr => ?_, ha.2.1, ha.2.2.1, ?_, ha.2.2.2.1, ha.2.2.2.2⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
                (rw [← ha.1 _ (by simp)]; simp)
            · simp [ha.1 rE (by simp), hE, pref1, hadj]
          exact (HSpec.ifNz_true rVal _ _ (by omega) hthn).weaken (fun _ h _ => h) (by omega) le_rfl le_rfl
      refine HSpec.seq_bound (k1 := 18) (k2 := 4) (by omega) hbranch fun s7 h7 hb7 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 3) (by omega)
        (HSpec.setConst (dst := rTmp1) (val := 1) hb7 (by omega)) fun s8 h8 hb8 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega)
        (HSpec.add hb8 (by subst h8; simp [h7.1 rJ (by simp), hJ]; omega))
        fun s9 h9 hb9 => ?_
      refine (HSpec.lt hb9 (by omega)).weaken ?_ (by omega) le_rfl le_rfl
      intro s10 h10 _; subst h10; subst h9; subst h8
      refine ⟨fun r hr => ?_, h7.2.1, h7.2.2.1, ?_, ?_, ?_, h7.2.2.2.2.1, h7.2.2.2.2.2⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          (rw [← h7.1 _ (by simp)]; simp)
      · simp [h7.1 rJ (by simp), hJ]
      · simp [h7.2.2.2.1]
      · simp [h7.1 rJ (by simp), h7.1 rN (by simp), hJ, hN]
    -- Continue induction
    refine (HSpec.whileNz_true (k2 := 80 * rem + 1) (hc := by omega) hstep fun s' h' hb' => ?_).weaken
      (fun _ h _ => h) (by omega) le_rfl le_rfl
    obtain ⟨hkeep', hinp', hout', hJ', hE', hT5', hsites', hedges'⟩ := h'
    have hpref1_le : pref1.length + rem ≤ sites.length * sites.length := by
      by_cases hadj' : adjB <;> simp [pref1, hadj'] <;> omega
    refine (ih (j + 1) i pref1 s' hb' (by omega) (by omega)
      (by rw [hkeep' rN (by simp), hN]) (by rw [hkeep' rI (by simp), hI]) hJ' hE' hpref1_le
      (by rw [hkeep' rX1 (by simp), hX1]) (by rw [hkeep' rY1 (by simp), hY1])
      hT5' hsites' hedges').weaken ?_ le_rfl le_rfl le_rfl
    intro sf hf _
    have hedg_eq : pref ++ edgesFromIJ sites i j = pref1 ++ edgesFromIJ sites i (j + 1) := by
      unfold edgesFromIJ
      have hsub : sites.length - j = (sites.length - (j + 1)) + 1 := by omega
      rw [hsub, List.range'_succ, List.filter_cons]
      have hgetI : sites.getD i (0, 0) = sites[i] := List.getD_eq_getElem _ _ hilt
      have hgetJ : sites.getD j (0, 0) = sites[j] := List.getD_eq_getElem _ _ hjlt
      simp only [hgetI, hgetJ, pref1]
      cases hadj : adjB <;> simp [adjB, hadj, List.append_assoc]
    refine ⟨fun r hr => (hf.1 r hr).trans (hkeep' r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)),
      hf.2.1.trans hinp', hf.2.2.1.trans hout',
      by rw [hf.2.2.2.1, hedg_eq], hf.2.2.2.2.1, fun hst => by rw [hedg_eq]; exact hf.2.2.2.2.2 hst⟩

private lemma countEdgesOuter_hspec (storeEdges : Bool) (sites : List (ℕ × ℕ)) {V M : ℕ}
    (hVsite : ∀ p ∈ sites, p.1 + 1 ≤ V ∧ p.2 + 1 ≤ V)
    (hVn : sites.length * sites.length + 6 * sites.length + 2 ≤ V)
    (hM : (if storeEdges then 6 * sites.length else 0) ≤ M) :
    ∀ (rem i : ℕ) (pref : List (ℕ × ℕ)) (s : RAMState 40),
      ValBounded s V M →
      i + rem = sites.length →
      s.regs rN = sites.length → s.regs rI = i →
      s.regs rE = pref.length → pref.length + rem * sites.length ≤ sites.length * sites.length →
      s.regs rTmp4 = (if i < sites.length then 1 else 0) →
      MemStoresSites s.mem sites →
      (storeEdges = true → MemStoresEdges s.mem sites.length (pref.take (2 * sites.length))) →
      HSpec (.whileNz rTmp4 (countEdgesOuterStep storeEdges)) s
        (fun s' =>
          (∀ r, r ∈ ([rN, rASign, rANum, rBSign, rBNum, rDenom] : List Reg) → s'.regs r = s.regs r) ∧
          s'.inp = s.inp ∧ s'.out = s.out ∧
          s'.regs rE = (pref ++ edgesFromI sites i).length ∧
          MemStoresSites s'.mem sites ∧
          (storeEdges = true →
            MemStoresEdges s'.mem sites.length ((pref ++ edgesFromI sites i).take (2 * sites.length))))
        (rem * (80 * sites.length + 14) + 1) V M := by
  intro rem
  induction rem with
  | zero =>
    intro i pref s hs hir hN _ hE _ hT4 hsites hedges
    have hT4_0 : s.regs rTmp4 = 0 := by rw [hT4]; simp [show ¬ i < sites.length by omega]
    refine (HSpec.whileNz_false rTmp4 _ hs hT4_0).weaken ?_ (by omega) le_rfl le_rfl
    intro s' h' _; subst h'
    have hemp : edgesFromI sites i = [] := by unfold edgesFromI; simp [show sites.length - i = 0 by omega]
    exact ⟨fun _ _ => rfl, rfl, rfl, by simp [hemp, hE], hsites, fun hst => by simpa [hemp] using hedges hst⟩
  | succ rem ih =>
    intro i pref s hs hir hN hI hE hpref_le hT4 hsites hedges
    have hilt : i < sites.length := by omega
    have hT4_1 : s.regs rTmp4 = 1 := by rw [hT4]; simp [hilt]
    have hstep : HSpec (countEdgesOuterStep storeEdges) s
        (fun s' =>
          (∀ r, r ∈ ([rN, rASign, rANum, rBSign, rBNum, rDenom] : List Reg) → s'.regs r = s.regs r) ∧
          s'.inp = s.inp ∧ s'.out = s.out ∧
          s'.regs rI = i + 1 ∧ s'.regs rE = (pref ++ edgesFromIJ sites i (i + 1)).length ∧
          s'.regs rTmp4 = (if i + 1 < sites.length then 1 else 0) ∧
          MemStoresSites s'.mem sites ∧
          (storeEdges = true → MemStoresEdges s'.mem sites.length ((pref ++ edgesFromIJ sites i (i + 1)).take (2 * sites.length))))
        (80 * sites.length + 12) V M := by
      unfold countEdgesOuterStep seqList
      refine HSpec.seq_bound (k1 := 1) (k2 := 80 * sites.length + 11) (by omega)
        (HSpec.add hs (by rw [hI]; omega)) fun s1 h1 hb1 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 80 * sites.length + 10) (by omega) (HSpec.loadArr hb1) fun s2 h2 hb2 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 80 * sites.length + 9) (by omega)
        (HSpec.setConst (dst := rTmp1) (val := 1) hb2 (by omega)) fun s3 h3 hb3 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 80 * sites.length + 8) (by omega)
        (HSpec.add hb3 (by subst h3; subst h2; subst h1; simp [hI]; omega))
        fun s4 h4 hb4 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 80 * sites.length + 7) (by omega) (HSpec.loadArr hb4) fun s5 h5 hb5 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 80 * sites.length + 6) (by omega)
        (HSpec.setConst (dst := rTmp1) (val := 1) hb5 (by omega)) fun s6 h6 hb6 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 80 * sites.length + 5) (by omega)
        (HSpec.add hb6 (by subst h6; subst h5; subst h4; subst h3; subst h2; subst h1; simp [hI]; omega))
        fun s7 h7 hb7 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 80 * sites.length + 4) (by omega)
        (HSpec.lt hb7 (by omega)) fun s8 h8 hb8 => ?_
      have hs8_keep : ∀ r, r ∈ ([rN, rASign, rANum, rBSign, rBNum, rDenom, rI, rE] : List Reg) → s8.regs r = s.regs r := by
        intro r hr
        subst h8; subst h7; subst h6; subst h5; subst h4; subst h3; subst h2; subst h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
      have hs8_J : s8.regs rJ = i + 1 := by
        subst h8; subst h7; subst h6; subst h5; subst h4; subst h3; subst h2; subst h1
        simp [hI]
      have hs8_X1 : s8.regs rX1 = sites[i].1 := by
        subst h8; subst h7; subst h6; subst h5; subst h4; subst h3; subst h2; subst h1
        simp only [setReg_regs, setReg_mem, Fin.reduceEq, ↓reduceIte, hI]
        have := (hsites i hilt).1; simpa [two_mul] using this
      have hs8_Y1 : s8.regs rY1 = sites[i].2 := by
        subst h8; subst h7; subst h6; subst h5; subst h4; subst h3; subst h2; subst h1
        simp only [setReg_regs, setReg_mem, Fin.reduceEq, ↓reduceIte, hI]
        have := (hsites i hilt).2; simpa [two_mul] using this
      have hs8_T5 : s8.regs rTmp5 = if i + 1 < sites.length then 1 else 0 := by
        subst h8; subst h7; subst h6; subst h5; subst h4; subst h3; subst h2; subst h1
        simp [hI, hN]
      have hs8_mem : s8.mem = s.mem := by subst h8; subst h7; subst h6; subst h5; subst h4; subst h3; subst h2; subst h1; rfl
      have hs8_inp : s8.inp = s.inp := by subst h8; subst h7; subst h6; subst h5; subst h4; subst h3; subst h2; subst h1; rfl
      have hs8_out : s8.out = s.out := by subst h8; subst h7; subst h6; subst h5; subst h4; subst h3; subst h2; subst h1; rfl
      refine HSpec.seq_bound (k1 := 80 * rem + 1) (k2 := 3) (by omega)
        (countEdgesInner_hspec storeEdges sites hVsite hVn hM rem (i + 1) i pref s8 hb8
          (by omega) (by omega) (by rw [hs8_keep rN (by simp), hN]) (by rw [hs8_keep rI (by simp), hI])
          hs8_J (by rw [hs8_keep rE (by simp), hE])
          (by
            have hrm : rem ≤ (rem + 1) * sites.length := by nlinarith
            omega)
          hs8_X1 hs8_Y1 hs8_T5 (by rw [hs8_mem]; exact hsites) (by rw [hs8_mem]; exact hedges))
        fun s9 h9 hb9 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega)
        (HSpec.setConst (dst := rTmp1) (val := 1) hb9 (by omega)) fun s10 h10 hb10 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
        (HSpec.add hb10 (by subst h10; simp [h9.1 rI (by simp), hs8_keep rI (by simp), hI]; omega))
        fun s11 h11 hb11 => ?_
      refine (HSpec.lt hb11 (by omega)).weaken ?_ le_rfl le_rfl le_rfl
      intro s12 h12 _; subst h12; subst h11; subst h10
      refine ⟨fun r hr => ?_, h9.2.1.trans hs8_inp, h9.2.2.1.trans hs8_out, ?_, ?_, ?_, h9.2.2.2.2.1, h9.2.2.2.2.2⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;>
          (rw [← hs8_keep _ (by simp), ← h9.1 _ (by simp)]; simp)
      · simp [h9.1 rI (by simp), hs8_keep rI (by simp), hI]
      · simp [h9.2.2.2.1]
      · simp [h9.1 rI (by simp), h9.1 rN (by simp), hs8_keep rI (by simp), hs8_keep rN (by simp), hI, hN]
    refine (HSpec.whileNz_true (k2 := rem * (80 * sites.length + 14) + 1) (hc := by omega) hstep fun s' h' hb' => ?_).weaken
      (fun _ h _ => h) (by nlinarith) le_rfl le_rfl
    obtain ⟨hkeep', hinp', hout', hI', hE', hT4', hsites', hedges'⟩ := h'
    have hlenIJ : (edgesFromIJ sites i (i + 1)).length ≤ sites.length := by
      unfold edgesFromIJ; rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    have hpref1_le : (pref ++ edgesFromIJ sites i (i + 1)).length + rem * sites.length ≤
        sites.length * sites.length := by
      rw [List.length_append]
      have : (rem + 1) * sites.length = rem * sites.length + sites.length := by ring
      omega
    refine (ih (i + 1) (pref ++ edgesFromIJ sites i (i + 1)) s' hb' (by omega)
      (by rw [hkeep' rN (by simp), hN]) hI' hE' hpref1_le hT4' hsites' hedges').weaken
      ?_ le_rfl le_rfl le_rfl
    intro sf hf _
    have hedg_eq : pref ++ edgesFromI sites i = (pref ++ edgesFromIJ sites i (i + 1)) ++ edgesFromI sites (i + 1) := by
      unfold edgesFromI
      have hsub : sites.length - i = (sites.length - (i + 1)) + 1 := by omega
      rw [hsub, List.range'_succ, List.flatMap_cons, List.append_assoc]
    exact ⟨fun r hr => (hf.1 r hr).trans (hkeep' r hr),
      hf.2.1.trans hinp', hf.2.2.1.trans hout',
      by rw [hf.2.2.2.1, hedg_eq], hf.2.2.2.2.1, fun hst => by rw [hedg_eq]; exact hf.2.2.2.2.2 hst⟩

lemma countEdgesProg_hspec (storeEdges : Bool) (sites : List (ℕ × ℕ)) {s : RAMState 40} {V M : ℕ}
    (hs : ValBounded s V M)
    (hVsite : ∀ p ∈ sites, p.1 + 1 ≤ V ∧ p.2 + 1 ≤ V)
    (hVn : sites.length * sites.length + 6 * sites.length + 2 ≤ V)
    (hM : (if storeEdges then 6 * sites.length else 0) ≤ M)
    (hN : s.regs rN = sites.length) (hsites : MemStoresSites s.mem sites) :
    HSpec (countEdgesProg storeEdges) s
      (fun s' =>
        (∀ r, r ∈ ([rN, rASign, rANum, rBSign, rBNum, rDenom] : List Reg) → s'.regs r = s.regs r) ∧
        s'.inp = s.inp ∧ s'.out = s.out ∧
        s'.regs rE = (rawEdges sites).length ∧
        MemStoresSites s'.mem sites ∧
        (storeEdges = true → MemStoresEdges s'.mem sites.length ((rawEdges sites).take (2 * sites.length))))
      (sites.length * (80 * sites.length + 14) + 4) V M := by
  unfold countEdgesProg seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := sites.length * (80 * sites.length + 14) + 3) (by omega)
    (HSpec.setConst (dst := rE) (val := 0) hs (Nat.zero_le V)) fun s1 h1 hb1 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := sites.length * (80 * sites.length + 14) + 2) (by omega)
    (HSpec.setConst (dst := rI) (val := 0) hb1 (Nat.zero_le V)) fun s2 h2 hb2 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := sites.length * (80 * sites.length + 14) + 1) (by omega)
    (HSpec.lt hb2 (by omega)) fun s3 h3 hb3 => ?_
  have hs3_keep : ∀ r, r ∈ ([rN, rASign, rANum, rBSign, rBNum, rDenom] : List Reg) → s3.regs r = s.regs r := by
    intro r hr; subst h3; subst h2; subst h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  have hs3_E : s3.regs rE = 0 := by subst h3; subst h2; subst h1; simp
  have hs3_I : s3.regs rI = 0 := by subst h3; subst h2; subst h1; simp
  have hs3_T4 : s3.regs rTmp4 = if 0 < sites.length then 1 else 0 := by subst h3; subst h2; subst h1; simp [hN]
  have hs3_mem : s3.mem = s.mem := by subst h3; subst h2; subst h1; rfl
  have hs3_inp : s3.inp = s.inp := by subst h3; subst h2; subst h1; rfl
  have hs3_out : s3.out = s.out := by subst h3; subst h2; subst h1; rfl
  refine (countEdgesOuter_hspec storeEdges sites hVsite hVn hM sites.length 0 [] s3 hb3
    (by omega) (by rw [hs3_keep rN (by simp), hN]) hs3_I hs3_E (by simp) hs3_T4
    (by rw [hs3_mem]; exact hsites) (fun _ _ he => by simp at he)).weaken ?_ le_rfl le_rfl le_rfl
  intro sf hf _
  refine ⟨fun r hr => (hf.1 r hr).trans (hs3_keep r hr),
    hf.2.1.trans hs3_inp, hf.2.2.1.trans hs3_out,
    by simpa [edgesFromI_zero] using hf.2.2.2.1,
    hf.2.2.2.2.1, fun hst => by simpa [edgesFromI_zero] using hf.2.2.2.2.2 hst⟩

end SharedRAM

/-! ## Section 2: Exact Two-Way Polynomial-Time Karp Reductions (`Heisenberg ↔ QMC`) -/

section TwoWayReductions

/-- Compute `(sign', num')` representing `(base : ℝ) - (if sign then -num else num)`. -/
def signedSubNat (base : ℕ) (sign : Bool) (num : ℕ) : Bool × ℕ :=
  if sign then (false, base + num)
  else if base < num then (true, num - base)
  else (false, base - num)

lemma signedSubNat_real (base : ℕ) (sign : Bool) (num : ℕ) :
    (if (signedSubNat base sign num).1 then -((signedSubNat base sign num).2 : ℝ)
     else ((signedSubNat base sign num).2 : ℝ)) =
    (base : ℝ) - (if sign then -(num : ℝ) else (num : ℝ)) := by
  unfold signedSubNat
  cases sign with
  | true => simp
  | false =>
    by_cases h : base < num
    · simp only [Bool.false_eq_true, ↓reduceIte, h]
      rw [Nat.cast_sub h.le]; ring
    · simp only [Bool.false_eq_true, ↓reduceIte, h]
      rw [Nat.cast_sub (Nat.le_of_not_lt h)]

/-- Exact syntactic transform for `Heisenberg → QMC`:
    `(α', β') = ((E - β) / 4, (E - α) / 4)` with `denom' = 4 * denom`. -/
def transformHtoQ (inst : RawTriInstance) : RawTriInstance :=
  let E := (rawEdges inst.sites).length
  let base := E * inst.denom
  let a' := signedSubNat base inst.bSign inst.bNum
  let b' := signedSubNat base inst.aSign inst.aNum
  ⟨inst.sites, a'.1, a'.2, b'.1, b'.2, 4 * inst.denom⟩

/-- Exact syntactic transform for `QMC → Heisenberg`:
    `(α', β') = (E - 4 * β, E - 4 * α)` with `denom' = denom`. -/
def transformQtoH (inst : RawTriInstance) : RawTriInstance :=
  let E := (rawEdges inst.sites).length
  let base := E * inst.denom
  let a' := signedSubNat base inst.bSign (4 * inst.bNum)
  let b' := signedSubNat base inst.aSign (4 * inst.aNum)
  ⟨inst.sites, a'.1, a'.2, b'.1, b'.2, inst.denom⟩

/-- Total string-level Karp reduction functions. -/
def reduceHtoQ (x : Str) : Str :=
  match decodeRawTriInstance x with
  | some inst => encodeRawTriInstance (transformHtoQ inst)
  | none => []

def reduceQtoH (x : Str) : Str :=
  match decodeRawTriInstance x with
  | some inst => encodeRawTriInstance (transformQtoH inst)
  | none => []

/-- RAM subroutine computing `(rSignOut, rNumOut) := signedSubNat rBase rSignIn rNumIn`. -/
def signedSubNatProg (rBase rSignIn rNumIn rSignOut rNumOut rTmp : Reg) : RAMProg 40 :=
  .ifNz rSignIn
    (.seq (.setConst rSignOut 0) (.add rBase rNumIn rNumOut))
    (.seq (.lt rBase rNumIn rTmp)
      (.ifNz rTmp
        (.seq (.setConst rSignOut 1) (.sub rNumIn rBase rNumOut))
        (.seq (.setConst rSignOut 0) (.sub rBase rNumIn rNumOut))))

lemma signedSubNatProg_hspec {rBase rSignIn rNumIn rSignOut rNumOut rTmp : Reg}
    (hdist : ([rBase, rSignIn, rNumIn, rSignOut, rNumOut, rTmp] : List Reg).Nodup)
    {s : RAMState 40} {V M : ℕ} (hs : ValBounded s V M) (hV1 : 1 ≤ V)
    (hsum : s.regs rBase + s.regs rNumIn ≤ V)
    {sign : Bool} (hsign : s.regs rSignIn = sign.toNat) :
    HSpec (signedSubNatProg rBase rSignIn rNumIn rSignOut rNumOut rTmp) s
      (fun s' => OnlyRegs s s' [rSignOut, rNumOut, rTmp] ∧
        s'.regs rSignOut = (signedSubNat (s.regs rBase) sign (s.regs rNumIn)).1.toNat ∧
        s'.regs rNumOut = (signedSubNat (s.regs rBase) sign (s.regs rNumIn)).2) 6 V M := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hdist
  obtain ⟨⟨_, _, hBSO, hBNO, hBT⟩, ⟨_, _, _, _⟩, ⟨hNSO, hNNO, hNT⟩, ⟨hSONO, hSOT⟩, ⟨hNOT, _⟩⟩ := hdist
  unfold signedSubNatProg signedSubNat
  cases sign with
  | true =>
    have hnz : s.regs rSignIn ≠ 0 := by simp [hsign]
    have hthn : HSpec (.seq (.setConst rSignOut 0) (.add rBase rNumIn rNumOut)) s
        (fun s' => OnlyRegs s s' [rSignOut, rNumOut, rTmp] ∧
          s'.regs rSignOut = 0 ∧ s'.regs rNumOut = s.regs rBase + s.regs rNumIn) 2 V M := by
      refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
        (HSpec.setConst (dst := rSignOut) (val := 0) hs (Nat.zero_le V)) fun s1 h1 hb1 => ?_
      refine (HSpec.add hb1 (by subst h1; simp [RAMState.setReg, hBSO, hNSO]; exact hsum)).weaken
        ?_ le_rfl le_rfl le_rfl
      intro s2 h2 _; subst h2; subst h1
      refine ⟨⟨fun r hr => ?_, rfl, rfl, rfl⟩,
        by simp [RAMState.setReg, hSONO], by simp [RAMState.setReg, hBSO, hNSO]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1]
    exact (HSpec.ifNz_true rSignIn _ _ hnz hthn).weaken (fun _ h _ => by simpa using h) (by omega) le_rfl le_rfl
  | false =>
    have hz : s.regs rSignIn = 0 := by simp [hsign]
    have hels : HSpec (.seq (.lt rBase rNumIn rTmp) (.ifNz rTmp
        (.seq (.setConst rSignOut 1) (.sub rNumIn rBase rNumOut))
        (.seq (.setConst rSignOut 0) (.sub rBase rNumIn rNumOut)))) s
        (fun s' => OnlyRegs s s' [rSignOut, rNumOut, rTmp] ∧
          s'.regs rSignOut = (if s.regs rBase < s.regs rNumIn then (true : Bool) else false).toNat ∧
          s'.regs rNumOut = if s.regs rBase < s.regs rNumIn then s.regs rNumIn - s.regs rBase
                            else s.regs rBase - s.regs rNumIn) 4 V M := by
      refine HSpec.seq_bound (k1 := 1) (k2 := 3) (by omega) (HSpec.lt hs hV1) fun s1 h1 hb1 => ?_
      by_cases hlt : s.regs rBase < s.regs rNumIn
      · have hnz : s1.regs rTmp ≠ 0 := by subst h1; simp [RAMState.setReg, hlt]
        have ht : HSpec (.seq (.setConst rSignOut 1) (.sub rNumIn rBase rNumOut)) s1
            (fun s' => OnlyRegs s s' [rSignOut, rNumOut, rTmp] ∧ s'.regs rSignOut = 1 ∧
              s'.regs rNumOut = s.regs rNumIn - s.regs rBase) 2 V M := by
          refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
            (HSpec.setConst (dst := rSignOut) (val := 1) hb1 hV1) fun s2 h2 hb2 => ?_
          refine (HSpec.sub hb2).weaken ?_ le_rfl le_rfl le_rfl
          intro s3 h3 _; subst h3; subst h2; subst h1
          refine ⟨⟨fun r hr => ?_, rfl, rfl, rfl⟩, by simp [RAMState.setReg, hSONO],
            by simp [RAMState.setReg, hBSO, hNSO, hBT, hNT]⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
        exact (HSpec.ifNz_true rTmp _ _ hnz ht).weaken (fun _ h _ => by simpa [hlt] using h) le_rfl le_rfl le_rfl
      · have hzt : s1.regs rTmp = 0 := by subst h1; simp [RAMState.setReg, hlt]
        have hf : HSpec (.seq (.setConst rSignOut 0) (.sub rBase rNumIn rNumOut)) s1
            (fun s' => OnlyRegs s s' [rSignOut, rNumOut, rTmp] ∧ s'.regs rSignOut = 0 ∧
              s'.regs rNumOut = s.regs rBase - s.regs rNumIn) 2 V M := by
          refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
            (HSpec.setConst (dst := rSignOut) (val := 0) hb1 (Nat.zero_le V)) fun s2 h2 hb2 => ?_
          refine (HSpec.sub hb2).weaken ?_ le_rfl le_rfl le_rfl
          intro s3 h3 _; subst h3; subst h2; subst h1
          refine ⟨⟨fun r hr => ?_, rfl, rfl, rfl⟩, by simp [RAMState.setReg, hSONO],
            by simp [RAMState.setReg, hBSO, hNSO, hBT, hNT]⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
        exact (HSpec.ifNz_false rTmp _ _ hzt hf).weaken (fun _ h _ => by simpa [hlt] using h) le_rfl le_rfl le_rfl
    exact (HSpec.ifNz_false rSignIn _ _ hz hels).weaken (fun _ h _ => by
      simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs with hlt <;> simpa [hlt] using h) (by omega) le_rfl le_rfl

/-- Emit `encodeRawTriInstance ⟨sites, aSign', aNum', bSign', bNum', denom'⟩` from
    `rN`, `mem[0..2*rN-1]`, `rASign'`, `rAp`, `rBSign'`, `rBp`, `rD`. -/
def emitSitesStepProg : RAMProg 40 :=
  seqList [
    .add rI rI rAddr,
    .loadArr rAddr rX1,
    emitUnaryProg rX1 rTmp1 rTmp2,
    .setConst rTmp1 1,
    .add rAddr rTmp1 rAddr,
    .loadArr rAddr rY1,
    emitUnaryProg rY1 rTmp1 rTmp2,
    .setConst rTmp1 1,
    .add rI rTmp1 rI,
    .lt rI rN rTmp4
  ]

def emitRawTriProg : RAMProg 40 :=
  seqList [
    emitUnaryProg rN rTmp1 rTmp2,
    .setConst rI 0,
    .lt rI rN rTmp4,
    .whileNz rTmp4 emitSitesStepProg,
    .writeOut rASign',
    emitUnaryProg rAp rTmp1 rTmp2,
    .writeOut rBSign',
    emitUnaryProg rBp rTmp1 rTmp2,
    emitUnaryProg rD rTmp1 rTmp2
  ]

private lemma emitSitesLoop_hspec (sites : List (ℕ × ℕ)) (maxC : ℕ)
    (hmax : ∀ p ∈ sites, p.1 ≤ maxC ∧ p.2 ≤ maxC) {V M : ℕ} (hVn : 2 * sites.length + 2 ≤ V) :
    ∀ (rem i : ℕ) (s : RAMState 40),
      ValBounded s V M → i + rem = sites.length →
      s.regs rN = sites.length → s.regs rI = i →
      s.regs rTmp4 = (if i < sites.length then 1 else 0) →
      MemStoresSites s.mem sites →
      HSpec (.whileNz rTmp4 emitSitesStepProg) s
        (fun s' =>
          (∀ r, r ∈ ([rN, rASign', rAp, rBSign', rBp, rD] : List Reg) → s'.regs r = s.regs r) ∧
          s'.out = s.out ++ ((sites.drop i).flatMap fun p => encNat p.1 ++ encNat p.2))
        (rem * (6 * maxC + 19) + 1) V M := by
  intro rem
  induction rem with
  | zero =>
    intro i s hs hir _ _ hT4 _
    have hT4_0 : s.regs rTmp4 = 0 := by rw [hT4]; simp [show ¬ i < sites.length by omega]
    refine (HSpec.whileNz_false rTmp4 _ hs hT4_0).weaken ?_ (by omega) le_rfl le_rfl
    intro s' h' _; subst h'
    exact ⟨fun _ _ => rfl, by simp [List.drop_of_length_le (by omega : sites.length ≤ i)]⟩
  | succ rem ih =>
    intro i s hs hir hN hI hT4 hsites
    have hilt : i < sites.length := by omega
    have hT4_1 : s.regs rTmp4 = 1 := by rw [hT4]; simp [hilt]
    have hpi := hmax sites[i] (List.getElem_mem hilt)
    have hstep : HSpec emitSitesStepProg s
        (fun s' =>
          (∀ r, r ∈ ([rN, rASign', rAp, rBSign', rBp, rD] : List Reg) → s'.regs r = s.regs r) ∧
          s'.mem = s.mem ∧ s'.regs rI = i + 1 ∧
          s'.regs rTmp4 = (if i + 1 < sites.length then 1 else 0) ∧
          s'.out = s.out ++ encNat sites[i].1 ++ encNat sites[i].2)
        (6 * maxC + 18) V M := by
      unfold emitSitesStepProg seqList
      refine HSpec.seq_bound (k1 := 1) (k2 := 6 * maxC + 17) (by omega)
        (HSpec.add hs (by rw [hI]; omega)) fun s1 h1 hb1 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 6 * maxC + 16) (by omega) (HSpec.loadArr hb1) fun s2 h2 hb2 => ?_
      have hs2_X1 : s2.regs rX1 = sites[i].1 := by
        subst h2; subst h1; simp only [RAMState.setReg, Function.update_self, hI]
        have := (hsites i hilt).1; simpa [two_mul] using this
      refine HSpec.seq_bound (k1 := 3 * maxC + 5) (k2 := 3 * maxC + 11) (by omega)
        ((emitUnaryProg_hspec (by decide) hb2 (by omega)).weaken (fun _ h _ => h)
          (by rw [hs2_X1]; omega) le_rfl le_rfl) fun s3 h3 hb3 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 3 * maxC + 10) (by omega)
        (HSpec.setConst (dst := rTmp1) (val := 1) hb3 (by omega)) fun s4 h4 hb4 => ?_
      have hs3_addr : s3.regs rAddr = 2 * i := by
        rw [h3.1 rAddr (by decide) (by decide)]; subst h2; subst h1; simp [hI, two_mul]
      refine HSpec.seq_bound (k1 := 1) (k2 := 3 * maxC + 9) (by omega)
        (HSpec.add hb4 (by subst h4; simp [hs3_addr]; omega))
        fun s5 h5 hb5 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 3 * maxC + 8) (by omega) (HSpec.loadArr hb5) fun s6 h6 hb6 => ?_
      have hs6_Y1 : s6.regs rY1 = sites[i].2 := by
        subst h6; subst h5; subst h4
        simp only [setReg_regs, setReg_mem, Fin.reduceEq, ↓reduceIte, hs3_addr, h3.2.1]
        subst h2; subst h1; exact (hsites i hilt).2
      refine HSpec.seq_bound (k1 := 3 * maxC + 5) (k2 := 3) (by omega)
        ((emitUnaryProg_hspec (by decide) hb6 (by omega)).weaken (fun _ h _ => h)
          (by rw [hs6_Y1]; omega) le_rfl le_rfl) fun s7 h7 hb7 => ?_
      have hs7_keep : ∀ r, r ∈ ([rN, rASign', rAp, rBSign', rBp, rD, rI] : List Reg) → s7.regs r = s.regs r := by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        have h76 : s7.regs r = s6.regs r := h7.1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        have h63 : s6.regs r = s3.regs r := by
          subst h6; subst h5; subst h4
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
        have h32 : s3.regs r = s2.regs r := h3.1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        have h20 : s2.regs r = s.regs r := by
          subst h2; subst h1
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
        rw [h76, h63, h32, h20]
      refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega)
        (HSpec.setConst (dst := rTmp1) (val := 1) hb7 (by omega)) fun s8 h8 hb8 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
        (HSpec.add hb8 (by subst h8; simp [hs7_keep rI (by simp), hI]; omega))
        fun s9 h9 hb9 => ?_
      refine (HSpec.lt hb9 (by omega)).weaken ?_ le_rfl le_rfl le_rfl
      intro s10 h10 _; subst h10; subst h9; subst h8
      refine ⟨fun r hr => ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;>
          (rw [← hs7_keep _ (by simp)]; simp)
      · simp only [setReg_mem]; rw [h7.2.1]; subst h6; subst h5; subst h4; simp only [setReg_mem]; rw [h3.2.1]; subst h2; subst h1; rfl
      · simp [hs7_keep rI (by simp), hI]
      · simp [hs7_keep rI (by simp), hs7_keep rN (by simp), hI, hN]
      · simp only [setReg_out]; rw [h7.2.2.2, hs6_Y1]
        subst h6; subst h5; subst h4; simp only [setReg_out]; rw [h3.2.2.2, hs2_X1]
        subst h2; subst h1; rfl
    refine (HSpec.whileNz_true (k2 := rem * (6 * maxC + 19) + 1) (hc := by omega) hstep fun s' h' hb' => ?_).weaken
      (fun _ h _ => h) (by nlinarith) le_rfl le_rfl
    obtain ⟨hkeep', hmem', hI', hT4', hout'⟩ := h'
    refine (ih (i + 1) s' hb' (by omega) (by rw [hkeep' rN (by simp), hN]) hI' hT4'
      (by rw [hmem']; exact hsites)).weaken ?_ le_rfl le_rfl le_rfl
    intro sf hf _
    refine ⟨fun r hr => (hf.1 r hr).trans (hkeep' r hr), ?_⟩
    rw [hf.2, hout', List.drop_eq_getElem_cons hilt, List.flatMap_cons]
    simp only [List.append_assoc]

lemma emitRawTriProg_hspec (inst : RawTriInstance) (maxC : ℕ)
    (hmax : ∀ p ∈ inst.sites, p.1 ≤ maxC ∧ p.2 ≤ maxC)
    {s : RAMState 40} {V M : ℕ} (hs : ValBounded s V M)
    (hVn : 2 * inst.sites.length + 2 ≤ V)
    (hN : s.regs rN = inst.sites.length) (hsites : MemStoresSites s.mem inst.sites)
    (hAS : s.regs rASign' = inst.aSign.toNat) (hAN : s.regs rAp = inst.aNum)
    (hBS : s.regs rBSign' = inst.bSign.toNat) (hBN : s.regs rBp = inst.bNum)
    (hD : s.regs rD = inst.denom) (hout : s.out = []) :
    HSpec emitRawTriProg s (fun s' => s'.out = encodeRawTriInstance inst)
      (3 * inst.sites.length + inst.sites.length * (6 * maxC + 19) +
        3 * inst.aNum + 3 * inst.bNum + 3 * inst.denom + 30) V M := by
  unfold emitRawTriProg seqList
  refine HSpec.seq_bound (k1 := 3 * inst.sites.length + 5)
    (k2 := inst.sites.length * (6 * maxC + 19) + 3 * inst.aNum + 3 * inst.bNum + 3 * inst.denom + 25)
    (by omega)
    ((emitUnaryProg_hspec (by decide) hs (by omega)).weaken (fun _ h _ => h) (by rw [hN]) le_rfl le_rfl)
    fun s1 h1 hb1 => ?_
  have hs1_keep : ∀ r, r ∈ ([rN, rASign', rAp, rBSign', rBp, rD] : List Reg) → s1.regs r = s.regs r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    exact h1.1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  refine HSpec.seq_bound (k1 := 1)
    (k2 := inst.sites.length * (6 * maxC + 19) + 3 * inst.aNum + 3 * inst.bNum + 3 * inst.denom + 24)
    (by omega) (HSpec.setConst (dst := rI) (val := 0) hb1 (Nat.zero_le V)) fun s2 h2 hb2 => ?_
  refine HSpec.seq_bound (k1 := 1)
    (k2 := inst.sites.length * (6 * maxC + 19) + 3 * inst.aNum + 3 * inst.bNum + 3 * inst.denom + 23)
    (by omega) (HSpec.lt hb2 (by omega)) fun s3 h3 hb3 => ?_
  have hs3_keep : ∀ r, r ∈ ([rN, rASign', rAp, rBSign', rBp, rD] : List Reg) → s3.regs r = s.regs r := by
    intro r hr; subst h3; subst h2; rw [← hs1_keep r hr]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  have hs3_out : s3.out = encNat inst.sites.length := by
    subst h3; subst h2; simp [h1.2.2.2, hN, hout]
  have hs3_mem : MemStoresSites s3.mem inst.sites := by subst h3; subst h2; simp [h1.2.1, hsites]
  refine HSpec.seq_bound (k1 := inst.sites.length * (6 * maxC + 19) + 1)
    (k2 := 3 * inst.aNum + 3 * inst.bNum + 3 * inst.denom + 22) (by omega)
    (emitSitesLoop_hspec inst.sites maxC hmax hVn inst.sites.length 0 s3 hb3 (by omega)
      (by rw [hs3_keep rN (by simp), hN]) (by subst h3; subst h2; simp)
      (by subst h3; subst h2; simp [hs1_keep rN (by simp), hN]) hs3_mem)
    fun s4 h4 hb4 => ?_
  have hs4_keep : ∀ r, r ∈ ([rN, rASign', rAp, rBSign', rBp, rD] : List Reg) → s4.regs r = s.regs r :=
    fun r hr => (h4.1 r hr).trans (hs3_keep r hr)
  refine HSpec.seq_bound (k1 := 1) (k2 := 3 * inst.aNum + 3 * inst.bNum + 3 * inst.denom + 21) (by omega)
    (HSpec.writeOut hb4) fun s5 h5 hb5 => ?_
  have hs5_AS : decide (s4.regs rASign' ≠ 0) = inst.aSign := by
    rw [hs4_keep rASign' (by simp), hAS]; cases inst.aSign <;> rfl
  refine HSpec.seq_bound (k1 := 3 * inst.aNum + 5) (k2 := 3 * inst.bNum + 3 * inst.denom + 16) (by omega)
    ((emitUnaryProg_hspec (by decide) hb5 (by omega)).weaken (fun _ h _ => h)
      (by subst h5; rw [hs4_keep rAp (by simp), hAN]) le_rfl le_rfl) fun s6 h6 hb6 => ?_
  have hs6_BS : s6.regs rBSign' = inst.bSign.toNat := by
    rw [h6.1 rBSign' (by decide) (by decide)]; subst h5; rw [hs4_keep rBSign' (by simp), hBS]
  have hs6_Bp : s6.regs rBp = inst.bNum := by
    rw [h6.1 rBp (by decide) (by decide)]; subst h5; rw [hs4_keep rBp (by simp), hBN]
  have hs6_D : s6.regs rD = inst.denom := by
    rw [h6.1 rD (by decide) (by decide)]; subst h5; rw [hs4_keep rD (by simp), hD]
  refine HSpec.seq_bound (k1 := 1) (k2 := 3 * inst.bNum + 3 * inst.denom + 15) (by omega)
    (HSpec.writeOut hb6) fun s7 h7 hb7 => ?_
  refine HSpec.seq_bound (k1 := 3 * inst.bNum + 5) (k2 := 3 * inst.denom + 10) (by omega)
    ((emitUnaryProg_hspec (by decide) hb7 (by omega)).weaken (fun _ h _ => h)
      (by subst h7; rw [hs6_Bp]) le_rfl le_rfl) fun s8 h8 hb8 => ?_
  have hs8_D : s8.regs rD = inst.denom := by
    rw [h8.1 rD (by decide) (by decide)]; subst h7; exact hs6_D
  refine (emitUnaryProg_hspec (by decide) hb8 (by omega)).weaken ?_ (by rw [hs8_D]; omega) le_rfl le_rfl
  intro s9 h9 _
  rw [h9.2.2.2, hs8_D, h8.2.2.2]
  subst h7; simp only [hs6_Bp, hs6_BS]
  have hdecB : decide (inst.bSign.toNat ≠ 0) = inst.bSign := by cases inst.bSign <;> rfl
  rw [hdecB, h6.2.2.2]
  subst h5; simp only [hs5_AS, hs4_keep rAp (by simp), hAN, h4.2, hs3_out, List.drop_zero]
  unfold encodeRawTriInstance
  simp only [List.append_assoc]

def computeHtoQProg : RAMProg 40 :=
  seqList [
    signedSubNatProg rVal rBSign rBNum rASign' rAp rTmp1,
    signedSubNatProg rVal rASign rANum rBSign' rBp rTmp1,
    .setConst rTmp1 4,
    .mul rTmp1 rDenom rD
  ]

def computeQtoHProg : RAMProg 40 :=
  seqList [
    .setConst rTmp2 4,
    .mul rTmp2 rBNum rTmp3,
    signedSubNatProg rVal rBSign rTmp3 rASign' rAp rTmp1,
    .mul rTmp2 rANum rTmp3,
    signedSubNatProg rVal rASign rTmp3 rBSign' rBp rTmp1,
    .copy rDenom rD
  ]

private lemma computeHtoQProg_hspec (inst : RawTriInstance) {s : RAMState 40} {V M : ℕ}
    (hs : ValBounded s V M)
    (hV : (rawEdges inst.sites).length * inst.denom + inst.aNum + inst.bNum + 4 * inst.denom + 4 ≤ V)
    (hN : s.regs rN = inst.sites.length) (hmem : MemStoresSites s.mem inst.sites)
    (hAS : s.regs rASign = inst.aSign.toNat) (hAN : s.regs rANum = inst.aNum)
    (hBS : s.regs rBSign = inst.bSign.toNat) (hBN : s.regs rBNum = inst.bNum)
    (hD : s.regs rDenom = inst.denom) (hVal : s.regs rVal = (rawEdges inst.sites).length * inst.denom)
    (hout : s.out = []) :
    let tgt := transformHtoQ inst
    HSpec computeHtoQProg s
      (fun s' => s'.regs rN = tgt.sites.length ∧ MemStoresSites s'.mem tgt.sites ∧
        s'.regs rASign' = tgt.aSign.toNat ∧ s'.regs rAp = tgt.aNum ∧
        s'.regs rBSign' = tgt.bSign.toNat ∧ s'.regs rBp = tgt.bNum ∧
        s'.regs rD = tgt.denom ∧ s'.out = []) 20 V M := by
  unfold computeHtoQProg seqList
  refine HSpec.seq_bound (k1 := 6) (k2 := 14) (by omega)
    (signedSubNatProg_hspec (by decide) hs (by omega) (by rw [hVal, hBN]; omega) hBS) fun sa ha hba => ?_
  have hsa_val : sa.regs rVal = (rawEdges inst.sites).length * inst.denom := by rw [ha.1.1 rVal (by decide), hVal]
  have hsa_AN : sa.regs rANum = inst.aNum := by rw [ha.1.1 rANum (by decide), hAN]
  have hsa_AS : sa.regs rASign = inst.aSign.toNat := by rw [ha.1.1 rASign (by decide), hAS]
  refine HSpec.seq_bound (k1 := 6) (k2 := 8) (by omega)
    (signedSubNatProg_hspec (by decide) hba (by omega) (by rw [hsa_val, hsa_AN]; omega) hsa_AS) fun sb hb hbb => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 7) (by omega)
    (HSpec.setConst (dst := rTmp1) (val := 4) hbb (by omega)) fun sc hc hbc => ?_
  have hsc_D : sc.regs rDenom = inst.denom := by
    subst hc; simp only [RAMState.setReg, Function.update_of_ne (by decide : rDenom ≠ rTmp1)]
    rw [hb.1.1 rDenom (by decide), ha.1.1 rDenom (by decide), hD]
  refine (HSpec.mul hbc (by rw [hsc_D]; subst hc; simp [RAMState.setReg]; omega)).weaken ?_ (by omega) le_rfl le_rfl
  intro sd hd _; subst hd; subst hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [RAMState.setReg, Function.update_of_ne (by decide : rN ≠ rD), Function.update_of_ne (by decide : rN ≠ rTmp1)]
    rw [hb.1.1 rN (by decide), ha.1.1 rN (by decide), hN]; rfl
  · simp only [RAMState.setReg]; rw [hb.1.2.1, ha.1.2.1]; exact hmem
  · simp only [RAMState.setReg, Function.update_of_ne (by decide : rASign' ≠ rD), Function.update_of_ne (by decide : rASign' ≠ rTmp1)]
    rw [hb.1.1 rASign' (by decide), ha.2.1, hVal, hBN]; rfl
  · simp only [RAMState.setReg, Function.update_of_ne (by decide : rAp ≠ rD), Function.update_of_ne (by decide : rAp ≠ rTmp1)]
    rw [hb.1.1 rAp (by decide), ha.2.2, hVal, hBN]; rfl
  · simp only [RAMState.setReg, Function.update_of_ne (by decide : rBSign' ≠ rD), Function.update_of_ne (by decide : rBSign' ≠ rTmp1)]
    rw [hb.2.1, hsa_val, hsa_AN]; rfl
  · simp only [RAMState.setReg, Function.update_of_ne (by decide : rBp ≠ rD), Function.update_of_ne (by decide : rBp ≠ rTmp1)]
    rw [hb.2.2, hsa_val, hsa_AN]; rfl
  · simp only [RAMState.setReg, Function.update_self, Function.update_of_ne (by decide : rDenom ≠ rTmp1)]
    rw [hb.1.1 rDenom (by decide), ha.1.1 rDenom (by decide), hD]; rfl
  · simp only [RAMState.setReg]; rw [hb.1.2.2.2, ha.1.2.2.2]; exact hout

private lemma computeQtoHProg_hspec (inst : RawTriInstance) {s : RAMState 40} {V M : ℕ}
    (hs : ValBounded s V M)
    (hV : (rawEdges inst.sites).length * inst.denom + 4 * inst.aNum + 4 * inst.bNum + inst.denom + 4 ≤ V)
    (hN : s.regs rN = inst.sites.length) (hmem : MemStoresSites s.mem inst.sites)
    (hAS : s.regs rASign = inst.aSign.toNat) (hAN : s.regs rANum = inst.aNum)
    (hBS : s.regs rBSign = inst.bSign.toNat) (hBN : s.regs rBNum = inst.bNum)
    (hD : s.regs rDenom = inst.denom) (hVal : s.regs rVal = (rawEdges inst.sites).length * inst.denom)
    (hout : s.out = []) :
    let tgt := transformQtoH inst
    HSpec computeQtoHProg s
      (fun s' => s'.regs rN = tgt.sites.length ∧ MemStoresSites s'.mem tgt.sites ∧
        s'.regs rASign' = tgt.aSign.toNat ∧ s'.regs rAp = tgt.aNum ∧
        s'.regs rBSign' = tgt.bSign.toNat ∧ s'.regs rBp = tgt.bNum ∧
        s'.regs rD = tgt.denom ∧ s'.out = []) 20 V M := by
  unfold computeQtoHProg seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := 19) (by omega)
    (HSpec.setConst (dst := rTmp2) (val := 4) hs (by omega)) fun s3a h3a hb3a => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 18) (by omega)
    (HSpec.mul hb3a (by subst h3a; simp [hBN]; omega)) fun s3b h3b hb3b => ?_
  have hval3b : s3b.regs rVal = (rawEdges inst.sites).length * inst.denom := by
    subst h3b; subst h3a; simp [hVal]
  have h3b_T3 : s3b.regs rTmp3 = 4 * inst.bNum := by
    subst h3b; subst h3a; simp [hBN]
  refine HSpec.seq_bound (k1 := 6) (k2 := 12) (by omega)
    (signedSubNatProg_hspec (sign := inst.bSign) (by decide) hb3b (by omega) (by rw [hval3b, h3b_T3]; omega)
      (by subst h3b; subst h3a; simp [hBS])) fun sa ha hba => ?_
  have hsa_T2 : sa.regs rTmp2 = 4 := by rw [ha.1.1 rTmp2 (by decide)]; subst h3b; subst h3a; simp
  have hsa_AN : sa.regs rANum = inst.aNum := by rw [ha.1.1 rANum (by decide)]; subst h3b; subst h3a; simp [hAN]
  refine HSpec.seq_bound (k1 := 1) (k2 := 11) (by omega)
    (HSpec.mul hba (by rw [hsa_T2, hsa_AN]; omega)) fun sb hb hbb => ?_
  have hsb_T3 : sb.regs rTmp3 = 4 * inst.aNum := by subst hb; simp [hsa_T2, hsa_AN]
  have hsb_val : sb.regs rVal = (rawEdges inst.sites).length * inst.denom := by
    subst hb; simp [ha.1.1 rVal (by decide), hval3b]
  refine HSpec.seq_bound (k1 := 6) (k2 := 5) (by omega)
    (signedSubNatProg_hspec (sign := inst.aSign) (by decide) hbb (by omega) (by rw [hsb_val, hsb_T3]; omega)
      (by subst hb; simp only [setReg_regs, Fin.reduceEq, ↓reduceIte]
          rw [ha.1.1 rASign (by decide)]; subst h3b; subst h3a; simp [hAS]))
    fun sc hc hbc => ?_
  refine (HSpec.copy hbc).weaken ?_ (by omega) le_rfl le_rfl
  intro sd hd _; subst hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [setReg_regs, Fin.reduceEq, ↓reduceIte]
    rw [hc.1.1 rN (by decide)]; subst hb; simp only [setReg_regs, Fin.reduceEq, ↓reduceIte]
    rw [ha.1.1 rN (by decide)]; subst h3b; subst h3a; simp [hN]; rfl
  · simp only [setReg_mem]; rw [hc.1.2.1]; subst hb; simp only [setReg_mem]; rw [ha.1.2.1]; subst h3b; subst h3a; exact hmem
  · simp only [setReg_regs, Fin.reduceEq, ↓reduceIte]
    rw [hc.1.1 rASign' (by decide)]; subst hb; simp only [setReg_regs, Fin.reduceEq, ↓reduceIte]
    rw [ha.2.1, hval3b, h3b_T3]; rfl
  · simp only [setReg_regs, Fin.reduceEq, ↓reduceIte]
    rw [hc.1.1 rAp (by decide)]; subst hb; simp only [setReg_regs, Fin.reduceEq, ↓reduceIte]
    rw [ha.2.2, hval3b, h3b_T3]; rfl
  · simp only [setReg_regs, Fin.reduceEq, ↓reduceIte]
    rw [hc.2.1, hsb_val, hsb_T3]; rfl
  · simp only [setReg_regs, Fin.reduceEq, ↓reduceIte]
    rw [hc.2.2, hsb_val, hsb_T3]; rfl
  · simp only [setReg_regs, Fin.reduceEq, ↓reduceIte]
    rw [hc.1.1 rDenom (by decide)]; subst hb; simp only [setReg_regs, Fin.reduceEq, ↓reduceIte]
    rw [ha.1.1 rDenom (by decide)]; subst h3b; subst h3a; simp [hD]; rfl
  · simp only [setReg_out]; rw [hc.1.2.2.2]; subst hb; simp only [setReg_out]; rw [ha.1.2.2.2]; subst h3b; subst h3a; exact hout

/-- Parameterized RAM program for both Karp reductions (`isHtoQ = true` for `Heisenberg → QMC`,
    `isHtoQ = false` for `QMC → Heisenberg`). -/
def reduceProg (isHtoQ : Bool) : RAMProg 40 :=
  .seq parseRawTriProg
    (.ifNz rOk (seqList [
      countEdgesProg false,
      .mul rE rDenom rVal,
      (if isHtoQ then computeHtoQProg else computeQtoHProg),
      emitRawTriProg
    ]) .skip)

private lemma signedSubNat_snd_le (base : ℕ) (sign : Bool) (num : ℕ) :
    (signedSubNat base sign num).2 ≤ base + num := by
  unfold signedSubNat
  cases sign
  · split_ifs <;> omega
  · simp

private lemma reduceValid_hspec (isHtoQ : Bool) (inst : RawTriInstance) (L : ℕ)
    (hLen : inst.sites.length ≤ L) (hAN_le : inst.aNum ≤ L) (hBN_le : inst.bNum ≤ L)
    (hD_le : inst.denom ≤ L) (hSite_le : ∀ p ∈ inst.sites, p.1 ≤ L ∧ p.2 ≤ L)
    {s1 : RAMState 40} {V M : ℕ} (hb1 : ValBounded s1 V M)
    (hV : 2 * L ^ 3 + 2 * L ^ 2 + 20 * L + 20 ≤ V)
    (hN1 : s1.regs rN = inst.sites.length) (hAS1 : s1.regs rASign = inst.aSign.toNat)
    (hAN1 : s1.regs rANum = inst.aNum) (hBS1 : s1.regs rBSign = inst.bSign.toNat)
    (hBN1 : s1.regs rBNum = inst.bNum) (hD1 : s1.regs rDenom = inst.denom)
    (hmem1 : MemStoresSites s1.mem inst.sites) (hs1_out : s1.out = []) :
    HSpec (seqList [
      countEdgesProg false,
      .mul rE rDenom rVal,
      (if isHtoQ then computeHtoQProg else computeQtoHProg),
      emitRawTriProg]) s1
      (fun sf => sf.out = encodeRawTriInstance (if isHtoQ then transformHtoQ inst else transformQtoH inst))
      (40 * L ^ 3 + 120 * L ^ 2 + 150 * L + 170) V M := by
  have hE_le : (rawEdges inst.sites).length ≤ L * L :=
    (rawEdges_length_le inst.sites).trans (Nat.mul_le_mul hLen hLen)
  have hED_le : (rawEdges inst.sites).length * inst.denom ≤ L ^ 3 := by
    calc (rawEdges inst.sites).length * inst.denom
        ≤ (L * L) * L := Nat.mul_le_mul hE_le hD_le
      _ = L ^ 3 := by ring
  unfold seqList
  refine HSpec.seq_bound (k1 := inst.sites.length * (80 * inst.sites.length + 14) + 4)
    (k2 := 40 * L ^ 3 + 40 * L ^ 2 + 130 * L + 160)
    (by have : inst.sites.length * inst.sites.length ≤ L * L := Nat.mul_le_mul hLen hLen; nlinarith)
    (countEdgesProg_hspec false inst.sites hb1
      (fun p hp => by obtain ⟨h1, h2⟩ := hSite_le p hp; constructor <;> nlinarith)
      (by have : inst.sites.length * inst.sites.length ≤ L * L := Nat.mul_le_mul hLen hLen; nlinarith)
      (by simp) hN1 hmem1)
    fun s2 h2 hb2 => ?_
  obtain ⟨hs2_keep, _, hs2_out, hs2_E, hs2_mem, _⟩ := h2
  have hs2_N : s2.regs rN = inst.sites.length := by rw [hs2_keep rN (by simp), hN1]
  have hs2_AS : s2.regs rASign = inst.aSign.toNat := by rw [hs2_keep rASign (by simp), hAS1]
  have hs2_AN : s2.regs rANum = inst.aNum := by rw [hs2_keep rANum (by simp), hAN1]
  have hs2_BS : s2.regs rBSign = inst.bSign.toNat := by rw [hs2_keep rBSign (by simp), hBS1]
  have hs2_BN : s2.regs rBNum = inst.bNum := by rw [hs2_keep rBNum (by simp), hBN1]
  have hs2_D : s2.regs rDenom = inst.denom := by rw [hs2_keep rDenom (by simp), hD1]
  have hs2_out' : s2.out = [] := hs2_out.trans hs1_out
  refine HSpec.seq_bound (k1 := 1) (k2 := 40 * L ^ 3 + 40 * L ^ 2 + 130 * L + 159) (by omega)
    (HSpec.mul hb2 (by rw [hs2_E, hs2_D]; nlinarith)) fun s3 h3 hb3 => ?_
  have hs3_N : s3.regs rN = inst.sites.length := by subst h3; simp [hs2_N]
  have hs3_mem : MemStoresSites s3.mem inst.sites := by subst h3; exact hs2_mem
  have hs3_AS : s3.regs rASign = inst.aSign.toNat := by subst h3; simp [hs2_AS]
  have hs3_AN : s3.regs rANum = inst.aNum := by subst h3; simp [hs2_AN]
  have hs3_BS : s3.regs rBSign = inst.bSign.toNat := by subst h3; simp [hs2_BS]
  have hs3_BN : s3.regs rBNum = inst.bNum := by subst h3; simp [hs2_BN]
  have hs3_D : s3.regs rDenom = inst.denom := by subst h3; simp [hs2_D]
  have hs3_Val : s3.regs rVal = (rawEdges inst.sites).length * inst.denom := by subst h3; simp [hs2_E, hs2_D]
  have hs3_out : s3.out = [] := by subst h3; exact hs2_out'
  cases isHtoQ with
  | true =>
    refine HSpec.seq_bound (k1 := 20) (k2 := 40 * L ^ 3 + 40 * L ^ 2 + 130 * L + 139) (by omega)
      (computeHtoQProg_hspec inst hb3 (by omega)
        hs3_N hs3_mem hs3_AS hs3_AN hs3_BS hs3_BN hs3_D hs3_Val hs3_out) fun s4 h4 hb4 => ?_
    have htgt_aN : (transformHtoQ inst).aNum ≤ L ^ 3 + 4 * L := by
      have := signedSubNat_snd_le ((rawEdges inst.sites).length * inst.denom) inst.bSign inst.bNum
      dsimp only [transformHtoQ]; omega
    have htgt_bN : (transformHtoQ inst).bNum ≤ L ^ 3 + 4 * L := by
      have := signedSubNat_snd_le ((rawEdges inst.sites).length * inst.denom) inst.aSign inst.aNum
      dsimp only [transformHtoQ]; omega
    have htgt_D : (transformHtoQ inst).denom ≤ 4 * L := by dsimp only [transformHtoQ]; omega
    refine (emitRawTriProg_hspec (transformHtoQ inst) L hSite_le hb4 (by change 2 * inst.sites.length + 2 ≤ V; omega)
      h4.1 h4.2.1 h4.2.2.1 h4.2.2.2.1 h4.2.2.2.2.1 h4.2.2.2.2.2.1 h4.2.2.2.2.2.2.1 h4.2.2.2.2.2.2.2).weaken
      (fun _ hf _ => hf) ?_ le_rfl le_rfl
    have hsq : inst.sites.length * (6 * L + 19) ≤ 6 * L ^ 2 + 19 * L := by
      calc inst.sites.length * (6 * L + 19)
          ≤ L * (6 * L + 19) := Nat.mul_le_mul_right _ hLen
        _ = 6 * L ^ 2 + 19 * L := by ring
    change 3 * inst.sites.length + inst.sites.length * (6 * L + 19) +
      3 * (transformHtoQ inst).aNum + 3 * (transformHtoQ inst).bNum + 3 * (transformHtoQ inst).denom + 30 ≤ _
    omega
  | false =>
    refine HSpec.seq_bound (k1 := 20) (k2 := 40 * L ^ 3 + 40 * L ^ 2 + 130 * L + 139) (by omega)
      (computeQtoHProg_hspec inst hb3 (by omega)
        hs3_N hs3_mem hs3_AS hs3_AN hs3_BS hs3_BN hs3_D hs3_Val hs3_out) fun s4 h4 hb4 => ?_
    have htgt_aN : (transformQtoH inst).aNum ≤ L ^ 3 + 4 * L := by
      have := signedSubNat_snd_le ((rawEdges inst.sites).length * inst.denom) inst.bSign (4 * inst.bNum)
      dsimp only [transformQtoH]; omega
    have htgt_bN : (transformQtoH inst).bNum ≤ L ^ 3 + 4 * L := by
      have := signedSubNat_snd_le ((rawEdges inst.sites).length * inst.denom) inst.aSign (4 * inst.aNum)
      dsimp only [transformQtoH]; omega
    have htgt_D : (transformQtoH inst).denom ≤ 4 * L := by dsimp only [transformQtoH]; omega
    refine (emitRawTriProg_hspec (transformQtoH inst) L hSite_le hb4 (by change 2 * inst.sites.length + 2 ≤ V; omega)
      h4.1 h4.2.1 h4.2.2.1 h4.2.2.2.1 h4.2.2.2.2.1 h4.2.2.2.2.2.1 h4.2.2.2.2.2.2.1 h4.2.2.2.2.2.2.2).weaken
      (fun _ hf _ => hf) ?_ le_rfl le_rfl
    have hsq : inst.sites.length * (6 * L + 19) ≤ 6 * L ^ 2 + 19 * L := by
      calc inst.sites.length * (6 * L + 19)
          ≤ L * (6 * L + 19) := Nat.mul_le_mul_right _ hLen
        _ = 6 * L ^ 2 + 19 * L := by ring
    change 3 * inst.sites.length + inst.sites.length * (6 * L + 19) +
      3 * (transformQtoH inst).aNum + 3 * (transformQtoH inst).bNum + 3 * (transformQtoH inst).denom + 30 ≤ _
    omega

lemma reduceProg_polyTime (isHtoQ : Bool) :
    PolyTimeComputable (if isHtoQ then reduceHtoQ else reduceQtoH) := by
  let pSteps : Polynomial ℕ :=
    Polynomial.C 40 * Polynomial.X ^ 3 + Polynomial.C 140 * Polynomial.X ^ 2 +
      Polynomial.C 250 * Polynomial.X + Polynomial.C 300
  let pBits : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X ^ 2 +
      Polynomial.C 20 * Polynomial.X + Polynomial.C 20
  let pMem : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  refine RAMProg.polyTimeComputable (reduceProg isHtoQ) _ pSteps pBits pMem fun x => ?_
  let L := x.length
  let V := pBits.eval L
  let M := pMem.eval L
  have hV : V = 2 * L ^ 3 + 2 * L ^ 2 + 20 * L + 20 := by
    simp [V, pBits, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hM : M = 2 * L + 2 := by
    simp [M, pMem, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  have hS : pSteps.eval L = 40 * L ^ 3 + 140 * L ^ 2 + 250 * L + 300 := by
    simp [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hfull : HSpec (reduceProg isHtoQ) (RAMState.init x)
      (fun s' => s'.out = (if isHtoQ then reduceHtoQ x else reduceQtoH x))
      (pSteps.eval L) V M := by
    unfold reduceProg
    refine HSpec.seq_bound (k1 := 12 * L * L + 100 * L + 120)
      (k2 := 40 * L ^ 3 + 120 * L ^ 2 + 150 * L + 180)
      (by rw [hS]; nlinarith) (parseRawTriProg_hspec x (by omega) (by omega)) fun s1 h1 hb1 => ?_
    obtain ⟨hs1_out, _, hs1_dec⟩ := h1
    cases hdec : decodeRawTriInstance x with
    | none =>
      rw [hdec] at hs1_dec
      refine (HSpec.ifNz_false rOk _ _ hs1_dec (HSpec.skip hb1)).weaken ?_ (by omega) le_rfl le_rfl
      intro sf hf _; subst hf
      cases isHtoQ <;> simp [reduceHtoQ, reduceQtoH, hdec, hs1_out]
    | some inst =>
      rw [hdec] at hs1_dec
      obtain ⟨hok1, hN1, hAS1, hAN1, hBS1, hBN1, hD1, hmem1⟩ := hs1_dec
      obtain ⟨hLen, hAN_le, hBN_le, hD_le, hSite_le⟩ := decodeRawTriInstance_bounds hdec
      have hthn := reduceValid_hspec isHtoQ inst L hLen hAN_le hBN_le hD_le hSite_le
        hb1 (by omega) hN1 hAS1 hAN1 hBS1 hBN1 hD1 hmem1 hs1_out
      refine (HSpec.ifNz_true rOk _ _ (by omega) hthn).weaken ?_ (by omega) le_rfl le_rfl
      intro sf hf _
      rw [hf]; cases isHtoQ <;> simp [reduceHtoQ, reduceQtoH, hdec]
  obtain ⟨s', hout, _, hex⟩ := hfull
  exact ⟨s', by cases isHtoQ <;> exact hout, hex⟩

/-- **Theorem 1**: Exact polynomial-time Karp reduction `UnitInducedHeisenbergProblem ≤_p UnitInducedQMCProblem`. -/
theorem heisenberg_reduces_qmc :
    PromiseReduces UnitInducedHeisenbergProblem UnitInducedQMCProblem := by
  refine ⟨reduceHtoQ, by simpa using reduceProg_polyTime true, ?_, ?_⟩
  · rintro w ⟨inst, hwf, rfl, hle⟩
    have hwf' : (transformHtoQ inst).WellFormed := by
      refine ⟨hwf.1, hwf.2.1, by simp [transformHtoQ]; have := hwf.2.2.1; omega, ?_⟩
      unfold signedRatR transformHtoQ
      dsimp only
      rw [signedSubNat_real, signedSubNat_real]
      have hdpos : (0 : ℝ) < (inst.denom : ℝ) := by exact_mod_cast hwf.2.2.1
      have hlt := hwf.2.2.2
      unfold signedRatR at hlt
      rw [div_lt_div_iff_of_pos_right hdpos] at hlt
      push_cast
      rw [div_lt_div_iff_of_pos_right (by positivity)]
      linarith
    refine ⟨transformHtoQ inst, hwf', by simp [reduceHtoQ, decode_encodeRawTriInstance], ?_⟩
    have hE : ((rawEdges inst.sites).length : ℝ) = ((inst.toGraph hwf).numEdges : ℝ) := by
      exact_mod_cast rawEdges_length_eq_numEdges inst hwf
    have hgraph : (transformHtoQ inst).toGraph hwf' = inst.toGraph hwf := rfl
    rw [hgraph]
    have hiff := (qmc_heisenberg_promise_equiv (inst.toGraph hwf)
      (signedRatR inst.aSign inst.aNum inst.denom)
      (signedRatR inst.bSign inst.bNum inst.denom)).1.mp hle
    have hbeta : signedRatR (transformHtoQ inst).bSign (transformHtoQ inst).bNum (transformHtoQ inst).denom =
        (((inst.toGraph hwf).numEdges : ℝ) - signedRatR inst.aSign inst.aNum inst.denom) / 4 := by
      unfold signedRatR transformHtoQ
      dsimp only
      rw [signedSubNat_real]
      push_cast
      rw [hE]
      have hdpos : (inst.denom : ℝ) ≠ 0 := by exact_mod_cast hwf.2.2.1.ne'
      field_simp [hdpos]
    rwa [hbeta]
  · rintro w ⟨inst, hwf, rfl, hge⟩
    have hwf' : (transformHtoQ inst).WellFormed := by
      refine ⟨hwf.1, hwf.2.1, by simp [transformHtoQ]; have := hwf.2.2.1; omega, ?_⟩
      unfold signedRatR transformHtoQ
      dsimp only
      rw [signedSubNat_real, signedSubNat_real]
      have hdpos : (0 : ℝ) < (inst.denom : ℝ) := by exact_mod_cast hwf.2.2.1
      have hlt := hwf.2.2.2
      unfold signedRatR at hlt
      rw [div_lt_div_iff_of_pos_right hdpos] at hlt
      push_cast
      rw [div_lt_div_iff_of_pos_right (by positivity)]
      linarith
    refine ⟨transformHtoQ inst, hwf', by simp [reduceHtoQ, decode_encodeRawTriInstance], ?_⟩
    have hE : ((rawEdges inst.sites).length : ℝ) = ((inst.toGraph hwf).numEdges : ℝ) := by
      exact_mod_cast rawEdges_length_eq_numEdges inst hwf
    have hgraph : (transformHtoQ inst).toGraph hwf' = inst.toGraph hwf := rfl
    rw [hgraph]
    have hiff := (qmc_heisenberg_promise_equiv (inst.toGraph hwf)
      (signedRatR inst.aSign inst.aNum inst.denom)
      (signedRatR inst.bSign inst.bNum inst.denom)).2.mp hge
    have halpha : signedRatR (transformHtoQ inst).aSign (transformHtoQ inst).aNum (transformHtoQ inst).denom =
        (((inst.toGraph hwf).numEdges : ℝ) - signedRatR inst.bSign inst.bNum inst.denom) / 4 := by
      unfold signedRatR transformHtoQ
      dsimp only
      rw [signedSubNat_real]
      push_cast
      rw [hE]
      have hdpos : (inst.denom : ℝ) ≠ 0 := by exact_mod_cast hwf.2.2.1.ne'
      field_simp [hdpos]
    rwa [halpha]

/-- **Theorem 2**: Exact polynomial-time Karp reduction `UnitInducedQMCProblem ≤_p UnitInducedHeisenbergProblem`. -/
theorem qmc_reduces_heisenberg :
    PromiseReduces UnitInducedQMCProblem UnitInducedHeisenbergProblem := by
  refine ⟨reduceQtoH, by simpa using reduceProg_polyTime false, ?_, ?_⟩
  · rintro w ⟨inst, hwf, rfl, hge⟩
    have hwf' : (transformQtoH inst).WellFormed := by
      refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, ?_⟩
      unfold signedRatR transformQtoH
      dsimp only
      rw [signedSubNat_real, signedSubNat_real]
      have hdpos : (0 : ℝ) < (inst.denom : ℝ) := by exact_mod_cast hwf.2.2.1
      have hlt := hwf.2.2.2
      unfold signedRatR at hlt
      rw [div_lt_div_iff_of_pos_right hdpos] at hlt
      rw [div_lt_div_iff_of_pos_right hdpos]
      cases ha : inst.aSign <;> cases hb : inst.bSign <;>
        simp only [ha, hb, ↓reduceIte, Bool.false_eq_true] at hlt ⊢ <;> push_cast <;> linarith
    refine ⟨transformQtoH inst, hwf', by simp [reduceQtoH, decode_encodeRawTriInstance], ?_⟩
    have hE : ((rawEdges inst.sites).length : ℝ) = ((inst.toGraph hwf).numEdges : ℝ) := by
      exact_mod_cast rawEdges_length_eq_numEdges inst hwf
    have hgraph : (transformQtoH inst).toGraph hwf' = inst.toGraph hwf := rfl
    rw [hgraph]
    have hmax := maxEigenvalue_qmcOp_eq (inst.toGraph hwf)
    have halpha : signedRatR (transformQtoH inst).aSign (transformQtoH inst).aNum (transformQtoH inst).denom =
        ((inst.toGraph hwf).numEdges : ℝ) - 4 * signedRatR inst.bSign inst.bNum inst.denom := by
      unfold signedRatR transformQtoH
      dsimp only
      rw [signedSubNat_real]
      have hdpos : (inst.denom : ℝ) ≠ 0 := by exact_mod_cast hwf.2.2.1.ne'
      cases inst.bSign <;> simp only [↓reduceIte, Bool.false_eq_true] <;> push_cast <;> rw [hE] <;>
        field_simp [hdpos] <;> ring
    rw [halpha]; linarith
  · rintro w ⟨inst, hwf, rfl, hle⟩
    have hwf' : (transformQtoH inst).WellFormed := by
      refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, ?_⟩
      unfold signedRatR transformQtoH
      dsimp only
      rw [signedSubNat_real, signedSubNat_real]
      have hdpos : (0 : ℝ) < (inst.denom : ℝ) := by exact_mod_cast hwf.2.2.1
      have hlt := hwf.2.2.2
      unfold signedRatR at hlt
      rw [div_lt_div_iff_of_pos_right hdpos] at hlt
      rw [div_lt_div_iff_of_pos_right hdpos]
      cases ha : inst.aSign <;> cases hb : inst.bSign <;>
        simp only [ha, hb, ↓reduceIte, Bool.false_eq_true] at hlt ⊢ <;> push_cast <;> linarith
    refine ⟨transformQtoH inst, hwf', by simp [reduceQtoH, decode_encodeRawTriInstance], ?_⟩
    have hE : ((rawEdges inst.sites).length : ℝ) = ((inst.toGraph hwf).numEdges : ℝ) := by
      exact_mod_cast rawEdges_length_eq_numEdges inst hwf
    have hgraph : (transformQtoH inst).toGraph hwf' = inst.toGraph hwf := rfl
    rw [hgraph]
    have hmax := maxEigenvalue_qmcOp_eq (inst.toGraph hwf)
    have hbeta : signedRatR (transformQtoH inst).bSign (transformQtoH inst).bNum (transformQtoH inst).denom =
        ((inst.toGraph hwf).numEdges : ℝ) - 4 * signedRatR inst.aSign inst.aNum inst.denom := by
      unfold signedRatR transformQtoH
      dsimp only
      rw [signedSubNat_real]
      have hdpos : (inst.denom : ℝ) ≠ 0 := by exact_mod_cast hwf.2.2.1.ne'
      cases inst.aSign <;> simp only [↓reduceIte, Bool.false_eq_true] <;> push_cast <;> rw [hE] <;>
        field_simp [hdpos] <;> ring
    rw [hbeta]; linarith

end TwoWayReductions

/-! ## Section 3: Single-Sample Singlet-Projector Verifier over `gatesG2` -/

section SingletVerifier

/-- Two-qubit Hadamard instruction `H ⊗ H` in `gatesG2` (gate index `3`). -/
def g2HH {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Instr gatesG2 n where
  gate := ⟨3, by decide⟩
  targets := show Fin 2 ↪ Fin n from
    ⟨![a, b], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [hab, hab.symm]⟩

lemma g2HH_matrix_apply {n : ℕ} (a b : Fin n) (hab : a ≠ b) (y x : Basis n) :
    (g2HH a b hab).matrix y x =
      if ∀ u : Fin n, u ≠ a → u ≠ b → y u = x u then
        if xor (y a && x a) (y b && x b) then -(1 / 2 : ℂ) else (1 / 2 : ℂ)
      else 0 := by
  unfold Instr.matrix
  rw [Matrix.of_apply]
  change (if ∀ u : Fin n, (∀ k : Fin 2, (![a, b] : Fin 2 → Fin n) k ≠ u) → y u = x u then
      hadamardTwoMatrix (y ∘ ![a, b]) (x ∘ ![a, b]) else 0) = _
  have hcond : (∀ u : Fin n, (∀ k : Fin 2, (![a, b] : Fin 2 → Fin n) k ≠ u) → y u = x u) ↔
      (∀ u : Fin n, u ≠ a → u ≠ b → y u = x u) := by
    constructor
    · intro h u hua hub
      exact h u fun k => by fin_cases k; exact Ne.symm hua; exact Ne.symm hub
    · intro h u hu
      exact h u (Ne.symm (hu 0)) (Ne.symm (hu 1))
  by_cases hc : ∀ u : Fin n, u ≠ a → u ≠ b → y u = x u
  · rw [if_pos (hcond.mpr hc), if_pos hc]
    simp only [hadamardTwoMatrix, Matrix.of_apply, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]

/-- Equivalence between `Basis n = Fin n → Bool` and `Fin (2 ^ n)` via binary expansion
    (bit `i` of `basisToFin p` is `p i`). -/
def basisToFinVal {n : ℕ} (p : Basis n) : ℕ :=
  ∑ i : Fin n, if p i then 2 ^ i.val else 0

lemma basisToFinVal_lt : ∀ {n : ℕ} (p : Basis n), basisToFinVal p < 2 ^ n
  | 0, _ => by simp [basisToFinVal]
  | n + 1, p => by
    unfold basisToFinVal
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have ih := basisToFinVal_lt (fun i : Fin n => p i.castSucc)
    unfold basisToFinVal at ih
    dsimp only at ih
    have hlast : (if p (Fin.last n) then 2 ^ n else 0) ≤ 2 ^ n := by
      split_ifs <;> simp
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

private lemma testBit_add_two_pow {a n k : ℕ} (ha : a < 2 ^ n) :
    (a + 2 ^ n).testBit k = if k = n then true else a.testBit k := by
  by_cases hkn : k < n
  · have hne : k ≠ n := by omega
    rw [if_neg hne, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have h2 : 2 ^ n = 2 ^ (n - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn.le]
    rw [h2, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
    have heven : 2 ∣ 2 ^ (n - k) := by
      cases hnk : n - k with
      | zero => omega
      | succ m => rw [pow_succ']; exact dvd_mul_right 2 _
    obtain ⟨q, hq⟩ := heven
    rw [hq]
    have hmod : (a / 2 ^ k + 2 * q) &&& 1 = (a / 2 ^ k) &&& 1 := by
      rw [Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
    rw [Nat.and_comm 1, Nat.and_comm 1, hmod]
  · by_cases hkeq : k = n
    · subst hkeq
      rw [if_pos rfl, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : (a + 2 ^ k) / 2 ^ k = 1 := by
        rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha]
      rw [hdiv]; rfl
    · rw [if_neg hkeq]
      have hgt : n + 1 ≤ k := by omega
      have hlt1 : a + 2 ^ n < 2 ^ k := by
        have h1 : a + 2 ^ n < 2 ^ (n + 1) := by rw [pow_succ]; omega
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hgt)
      have hlt2 : a < 2 ^ k := lt_trans (Nat.lt_add_of_pos_right (Nat.two_pow_pos n)) hlt1
      rw [Nat.testBit_eq_false_of_lt hlt1, Nat.testBit_eq_false_of_lt hlt2]

lemma basisToFinVal_testBit : ∀ {n : ℕ} (p : Basis n) (k : ℕ),
    (basisToFinVal p).testBit k = if hk : k < n then p ⟨k, hk⟩ else false
  | 0, _, k => by simp [basisToFinVal]
  | n + 1, p, k => by
    unfold basisToFinVal
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    set lo := ∑ i : Fin n, if p i.castSucc then 2 ^ i.val else 0
    have hlo_lt : lo < 2 ^ n := basisToFinVal_lt (fun i : Fin n => p i.castSucc)
    have hlo_bit : ∀ m, lo.testBit m = if hm : m < n then p ⟨m, by omega⟩ else false :=
      basisToFinVal_testBit (fun i : Fin n => p i.castSucc)
    cases hp : p (Fin.last n) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [hlo_bit k]
      by_cases hkn : k < n
      · simp [hkn, show k < n + 1 by omega]
      · by_cases hkeq : k = n
        · subst hkeq
          have hfin : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
          simp only [show ¬ k < k by omega, show k < k + 1 by omega, ↓reduceDIte, hfin, hp]
        · simp [hkn, show ¬ k < n + 1 by omega]
    | true =>
      simp only [↓reduceIte]
      rw [testBit_add_two_pow hlo_lt, hlo_bit k]
      by_cases hkn : k < n
      · have hne : k ≠ n := by omega
        simp [hkn, show k < n + 1 by omega, hne]
      · by_cases hkeq : k = n
        · subst hkeq
          have hfin : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
          simp only [↓reduceIte, show k < k + 1 by omega, ↓reduceDIte, hfin, hp]
        · simp [hkn, hkeq, show ¬ k < n + 1 by omega]

def basisToFin {n : ℕ} : Basis n ≃ Fin (2 ^ n) where
  toFun p := ⟨basisToFinVal p, basisToFinVal_lt p⟩
  invFun s i := s.val.testBit i.val
  left_inv p := by
    funext i
    simpa [i.isLt] using basisToFinVal_testBit p i.val
  right_inv s := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    rw [basisToFinVal_testBit]
    by_cases hk : k < n
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le s.isLt
        (Nat.pow_le_pow_right (by omega) (by omega)))).symm

/-- Swap two bits of a `Basis n` state. -/
def swapBits {n : ℕ} (u v : Fin n) (p : Basis n) : Basis n :=
  fun k => if k = u then p v else if k = v then p u else p k

lemma basisToFin_swapBits {n : ℕ} (u v : Fin n) (p : Basis n) :
    basisToFin (swapBits u v p) = bitSwap n u v (basisToFin p) := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [basisToFin, Equiv.coe_fn_mk, basisToFinVal_testBit, bitSwap_testBit]
  by_cases hk : k < n
  · simp only [hk, ↓reduceDIte, swapBits]
    by_cases hku : k = u.val
    · have h1 : (⟨k, hk⟩ : Fin n) = u := Fin.ext hku
      simp [h1, hku, v.isLt]
    · have h1 : (⟨k, hk⟩ : Fin n) ≠ u := fun h => hku (congrArg Fin.val h)
      by_cases hkv : k = v.val
      · have h2 : (⟨k, hk⟩ : Fin n) = v := Fin.ext hkv
        have hvu : v ≠ u := fun h => hku (by rw [hkv, h])
        have hvu' : v.val ≠ u.val := by omega
        simp [h1, h2, hku, hkv, u.isLt, hvu, hvu']
      · have h2 : (⟨k, hk⟩ : Fin n) ≠ v := fun h => hkv (congrArg Fin.val h)
        simp [h1, h2, hku, hkv]
  · have hku : k ≠ u.val := by omega
    have hkv : k ≠ v.val := by omega
    simp [hk, hku, hkv]

/-- Entry-by-entry formula for `singletProj n u v` in the `Basis n` coordinates. -/
lemma singletProj_submatrix_apply {n : ℕ} {u v : Fin n} (huv : u ≠ v) (p' p : Basis n) :
    (singletProj n u v) (basisToFin p') (basisToFin p) =
      if (∀ k : Fin n, k ≠ u → k ≠ v → p' k = p k) ∧ p' u ≠ p' v ∧ p u ≠ p v then
        if p' u = p u then (1 / 2 : ℂ) else -(1 / 2 : ℂ)
      else 0 := by
  unfold singletProj swapOp
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  have hswap : basisToFin p' = bitSwap n u v (basisToFin p) ↔ p' = swapBits u v p := by
    rw [← basisToFin_swapBits, Equiv.apply_eq_iff_eq]
  have heq : basisToFin p' = basisToFin p ↔ p' = p := Equiv.apply_eq_iff_eq _
  simp only [heq, hswap]
  by_cases hrest : ∀ k : Fin n, k ≠ u → k ≠ v → p' k = p k
  · by_cases hp : p u = p v
    · have hsp : swapBits u v p = p := by
        funext k; unfold swapBits
        by_cases hku : k = u
        · subst hku; simp [hp]
        · by_cases hkv : k = v
          · subst hkv; simp [hku, hp]
          · simp [hku, hkv]
      rw [hsp]
      have hnot : ¬((∀ k : Fin n, k ≠ u → k ≠ v → p' k = p k) ∧ p' u ≠ p' v ∧ p u ≠ p v) :=
        fun h => h.2.2 hp
      rw [if_neg hnot]
      by_cases hpp : p' = p <;> simp [hpp]
    · have hsp_ne : swapBits u v p ≠ p := by
        intro h
        have := congrFun h u
        simp [swapBits] at this
        exact hp this.symm
      by_cases hp' : p' u = p' v
      · have h1 : p' ≠ p := fun h => hp (by rw [← h]; exact hp')
        have h2 : p' ≠ swapBits u v p := fun h => by
          have hu := congrFun h u
          have hv := congrFun h v
          simp only [swapBits, ↓reduceIte, huv.symm] at hu hv
          rw [hu, hv] at hp'; exact hp hp'.symm
        simp [h1, h2, hp']
      · by_cases hpu : p' u = p u
        · have hpv : p' v = p v := by
            cases ha : p u <;> cases hb : p v <;> cases hc : p' u <;> cases hd : p' v <;> simp_all
          have h1 : p' = p := by
            funext k
            by_cases hku : k = u
            · subst hku; exact hpu
            · by_cases hkv : k = v
              · subst hkv; exact hpv
              · exact hrest k hku hkv
          have h2 : p' ≠ swapBits u v p := by rw [h1]; exact hsp_ne.symm
          rw [if_pos h1, if_neg h2, if_pos ⟨hrest, hp', hp⟩, if_pos hpu]
          norm_num
        · have hpu' : p' u = p v := by
            cases ha : p u <;> cases hb : p v <;> cases hc : p' u <;> cases hd : p' v <;> simp_all
          have hpv' : p' v = p u := by
            cases ha : p u <;> cases hb : p v <;> cases hc : p' u <;> cases hd : p' v <;> simp_all
          have h2 : p' = swapBits u v p := by
            funext k; unfold swapBits
            by_cases hku : k = u
            · subst hku; simp [hpu']
            · by_cases hkv : k = v
              · subst hkv; simp [hku, hpv']
              · simp [hku, hkv, hrest k hku hkv]
          have h1 : p' ≠ p := by rw [h2]; exact hsp_ne
          rw [if_neg h1, if_pos h2, if_pos ⟨hrest, hp', hp⟩, if_neg hpu]
          norm_num
  · have h1 : p' ≠ p := fun h => hrest fun k _ _ => congrFun h k
    have h2 : p' ≠ swapBits u v p := fun h => hrest fun k hku hkv => by
      have := congrFun h k; simp [swapBits, hku, hkv] at this; exact this
    simp [h1, h2, hrest]

/-! ### Wire layout & circuit stages for `singletVerifierG2` -/

/-- Total register width of the single-sample singlet verifier: `n` proof qubits + `4 * h + 3` ancillas. -/

def svProof (n h : ℕ) (u : Fin n) : Fin (n + (4 * h + 3)) := ⟨u.val, by omega⟩
def svAddr (n h : ℕ) (t : Fin (2 * h)) : Fin (n + (4 * h + 3)) := ⟨n + t.val, by omega⟩
def svLad (n h : ℕ) (r : Fin (2 * h - 1)) : Fin (n + (4 * h + 3)) := ⟨n + 2 * h + r.val, by omega⟩
def svCtrl (n h : ℕ) (hh : 1 ≤ h) : Fin (n + (4 * h + 3)) := ⟨n + 4 * h - 2, by omega⟩
def svS0 (n h : ℕ) (hh : 1 ≤ h) : Fin (n + (4 * h + 3)) := ⟨n + 4 * h - 1, by omega⟩
def svS1 (n h : ℕ) : Fin (n + (4 * h + 3)) := ⟨n + 4 * h, by omega⟩
def svDummy (n h : ℕ) : Fin (n + (4 * h + 3)) := ⟨n + 4 * h + 1, by omega⟩
def svOut (n h : ℕ) : Fin (n + (4 * h + 3)) := ⟨n + 4 * h + 2, by omega⟩

/-- Extract the `2 * h`-bit integer address from wires `[n, n + 2 * h)`. -/
def svAddrVal (n h : ℕ) (w : Basis (n + (4 * h + 3))) : ℕ :=
  basisToFinVal (fun t : Fin (2 * h) => w (svAddr n h t))

lemma svAddrVal_lt (n h : ℕ) (w : Basis (n + (4 * h + 3))) : svAddrVal n h w < 4 ^ h := by
  have h1 := basisToFinVal_lt (fun t : Fin (2 * h) => w (svAddr n h t))
  have hpow : 2 ^ (2 * h) = 4 ^ h := by rw [pow_mul]; norm_num
  simpa [svAddrVal, hpow] using h1

lemma svAddrVal_testBit (n h : ℕ) (w : Basis (n + (4 * h + 3))) (k : ℕ) :
    (svAddrVal n h w).testBit k = if hk : k < 2 * h then w (svAddr n h ⟨k, hk⟩) else false :=
  basisToFinVal_testBit (fun t : Fin (2 * h) => w (svAddr n h t)) k

/-- Stage 1: apply `H ⊗ H` to each address pair `(n + 2t, n + 2t + 1)` for `t = 0 .. h - 1`. -/
def svStep1Prefix (n h k : ℕ) (hk : k ≤ h) : List (Instr gatesG2 (n + (4 * h + 3))) :=
  (List.finRange k).map fun t =>
    g2HH ⟨n + 2 * t.val, by omega⟩ ⟨n + 2 * t.val + 1, by omega⟩
      (by intro heq; simp [Fin.ext_iff] at heq)

def svStep1 (n h : ℕ) : List (Instr gatesG2 (n + (4 * h + 3))) :=
  svStep1Prefix n h h le_rfl

lemma svStep1Prefix_matrix (n h : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ h) (w x : Basis (n + (4 * h + 3))),
      (∀ (t : ℕ) (ht : t < 2 * k), x ⟨n + t, by omega⟩ = false) →
      circuitMatrix (svStep1Prefix n h k hk) w x =
        if ∀ u : Fin (n + (4 * h + 3)), u.val < n ∨ n + 2 * k ≤ u.val → w u = x u then
          ((2 : ℂ) ^ k)⁻¹
        else 0 := by
  intro k
  induction k with
  | zero =>
    intro hk w x _
    simp only [svStep1Prefix, List.finRange_zero, List.map_nil, circuitMatrix, Matrix.one_apply,
      pow_zero, inv_one, mul_zero, add_zero]
    have hiff : w = x ↔ ∀ u : Fin (n + (4 * h + 3)), u.val < n ∨ n ≤ u.val → w u = x u := by
      constructor
      · intro heq u _; rw [heq]
      · intro hall; funext u; exact hall u (by omega)
    by_cases h : w = x
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h2 => h (hiff.mpr h2))]
  | succ k ih =>
    intro hk w x hx0
    have hsplit : svStep1Prefix n h (k + 1) hk =
        svStep1Prefix n h k (by omega) ++
          [g2HH ⟨n + 2 * k, by omega⟩ ⟨n + 2 * k + 1, by omega⟩
            (by intro heq; simp [Fin.ext_iff] at heq)] := by
      unfold svStep1Prefix
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.map_map]
      rfl
    rw [hsplit, circuitMatrix_append, circuitMatrix, circuitMatrix, Matrix.one_mul, Matrix.mul_apply]
    let a : Fin (n + (4 * h + 3)) := ⟨n + 2 * k, by omega⟩
    let b : Fin (n + (4 * h + 3)) := ⟨n + 2 * k + 1, by omega⟩
    have hab : a ≠ b := by intro heq; simp [a, b, Fin.ext_iff] at heq
    let z0 : Basis (n + (4 * h + 3)) := fun u => if u = a ∨ u = b then false else w u
    have hxa : x a = false := hx0 (2 * k) (by omega)
    have hxb : x b = false := hx0 (2 * k + 1) (by omega)
    have hterm_zero : ∀ z : Basis (n + (4 * h + 3)), z ≠ z0 →
        (g2HH a b hab).matrix w z * circuitMatrix (svStep1Prefix n h k (by omega)) z x = 0 := by
      intro z hz
      rw [g2HH_matrix_apply, ih (by omega) z x (fun t ht => hx0 t (by omega))]
      by_cases h1 : ∀ u, u ≠ a → u ≠ b → w u = z u
      · by_cases h2 : ∀ u, u.val < n ∨ n + 2 * k ≤ u.val → z u = x u
        · exfalso; apply hz; funext u
          by_cases hua : u = a
          · subst hua; simp [z0, h2 a (by right; dsimp [a]; omega), hxa]
          · by_cases hub : u = b
            · subst hub; simp [z0, h2 b (by right; dsimp [b]; omega), hxb]
            · simp [z0, hua, hub, (h1 u hua hub).symm]
        · simp [h2]
      · simp [h1]
    rw [Finset.sum_eq_single z0 (fun z _ hz => hterm_zero z hz) (by simp)]
    rw [g2HH_matrix_apply, ih (by omega) z0 x (fun t ht => hx0 t (by omega))]
    have hz1 : ∀ u, u ≠ a → u ≠ b → w u = z0 u := fun u hua hub => by simp [z0, hua, hub]
    have hza : z0 a = false := by simp [z0]
    have hzb : z0 b = false := by simp [z0]
    rw [if_pos hz1]
    simp only [hza, hzb, Bool.and_false, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
    have hcond_iff : (∀ u : Fin (n + (4 * h + 3)), u.val < n ∨ n + 2 * k ≤ u.val → z0 u = x u) ↔
        (∀ u : Fin (n + (4 * h + 3)), u.val < n ∨ n + 2 * (k + 1) ≤ u.val → w u = x u) := by
      constructor
      · intro h u hu
        have hua : u ≠ a := by intro heq; subst heq; dsimp [a] at hu; omega
        have hub : u ≠ b := by intro heq; subst heq; dsimp [b] at hu; omega
        have hzu := h u (by omega)
        simpa [z0, hua, hub] using hzu
      · intro h u hu
        by_cases hua : u = a
        · subst hua; simp [z0, hxa]
        · by_cases hub : u = b
          · subst hub; simp [z0, hxb]
          · have hu' : u.val < n ∨ n + 2 * (k + 1) ≤ u.val := by
              have hne1 : u.val ≠ n + 2 * k := fun h => hua (Fin.ext h)
              have hne2 : u.val ≠ n + 2 * k + 1 := fun h => hub (Fin.ext h)
              omega
            simpa [z0, hua, hub] using h u hu'
    by_cases hc : ∀ u : Fin (n + (4 * h + 3)), u.val < n ∨ n + 2 * (k + 1) ≤ u.val → w u = x u
    · rw [if_pos (hcond_iff.mpr hc), if_pos hc, pow_succ, mul_inv]
      ring
    · rw [if_neg (fun h => hc (hcond_iff.mp h)), if_neg hc, mul_zero]

/-- General classical uncomputation lemma: a list of involutive gates acting locally on a wire
    subset `S` is inverted on `S` by its reverse, even after arbitrary modifications outside `S`. -/
lemma circuitMatrix_classical_reverse_cancel {N : ℕ}
    (gs : List (Instr gatesG2 N)) (S : Fin N → Prop)
    (hgs : ∀ g ∈ gs, ∃ σ : Basis N → Basis N,
      g.matrix = classicalMatrix σ ∧
      Function.Involutive σ ∧
      (∀ w u, ¬S u → σ w u = w u) ∧
      (∀ w w', (∀ u, S u → w u = w' u) → ∀ u, S u → σ w u = σ w' u)) :
    ∃ σ σrev : Basis N → Basis N,
      circuitMatrix gs = classicalMatrix σ ∧
      circuitMatrix gs.reverse = classicalMatrix σrev ∧
      (∀ w u, ¬S u → σ w u = w u) ∧
      (∀ w u, ¬S u → σrev w u = w u) ∧
      (∀ w w', (∀ u, S u → w' u = σ w u) → ∀ u, S u → σrev w' u = w u) := by
  induction gs with
  | nil =>
    exact ⟨id, id, classicalMatrix_id.symm, classicalMatrix_id.symm,
      fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ h u hu => h u hu⟩
  | cons g gs ih =>
    obtain ⟨σg, hmg, hinvg, houtg, hlocg⟩ := hgs g List.mem_cons_self
    obtain ⟨σs, σsrev, hms, hmsrev, houts, houtsrev, hcan⟩ :=
      ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg'))
    refine ⟨σs ∘ σg, σg ∘ σsrev, ?_, ?_, ?_, ?_, ?_⟩
    · rw [circuitMatrix, hms, hmg, classicalMatrix_mul]
    · rw [List.reverse_cons, circuitMatrix_append, circuitMatrix, circuitMatrix, Matrix.one_mul,
          hmg, hmsrev, classicalMatrix_mul]
    · intro w u hu; exact (houts (σg w) u hu).trans (houtg w u hu)
    · intro w u hu; exact (houtg (σsrev w) u hu).trans (houtsrev w u hu)
    · intro w w' hS u hu
      have hmid : ∀ v, S v → σsrev w' v = σg w v := hcan (σg w) w' hS
      calc σg (σsrev w') u = σg (σg w) u := hlocg (σsrev w') (σg w) hmid u hu
        _ = w u := by rw [hinvg w]

/-- Stage 2 building blocks: flip `0`-bits of `eIdx`, AND-ladder, CSWAP, reverse ladder, unflip. -/
def svFlipZeroBitsPrefix (n h eIdx k : ℕ) (hk : k ≤ 2 * h) : List (Instr gatesG2 (n + (4 * h + 3))) :=
  (List.finRange k).filterMap fun t =>
    if eIdx.testBit t.val then none else some (g2X (svAddr n h ⟨t.val, by omega⟩))

def svFlipZeroBits (n h eIdx : ℕ) : List (Instr gatesG2 (n + (4 * h + 3))) :=
  svFlipZeroBitsPrefix n h eIdx (2 * h) le_rfl

def svFlipPerm (n h eIdx : ℕ) (w : Basis (n + (4 * h + 3))) : Basis (n + (4 * h + 3)) :=
  fun u =>
    if hu : n ≤ u.val ∧ u.val < n + 2 * h then
      if eIdx.testBit (u.val - n) then w u else !w u
    else w u

lemma svFlipPerm_involutive (n h eIdx : ℕ) : Function.Involutive (svFlipPerm n h eIdx) := by
  intro w; funext u
  unfold svFlipPerm
  by_cases hu : n ≤ u.val ∧ u.val < n + 2 * h
  · simp only [hu, ↓reduceDIte]
    cases eIdx.testBit (u.val - n) <;> simp
  · simp [hu]

lemma svFlipZeroBitsPrefix_matrix (n h eIdx : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ 2 * h),
      circuitMatrix (svFlipZeroBitsPrefix n h eIdx k hk) =
        classicalMatrix (fun w u =>
          if hu : n ≤ u.val ∧ u.val < n + k then
            if eIdx.testBit (u.val - n) then w u else !w u
          else w u) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hfun : (fun (w : Basis (n + (4 * h + 3))) u =>
        if hu : n ≤ u.val ∧ u.val < n + 0 then
          if eIdx.testBit (u.val - n) then w u else !w u
        else w u) = id := by
      funext w u; simp [show ¬(n ≤ u.val ∧ u.val < n + 0) by omega]
    rw [hfun, classicalMatrix_id]
    simp [svFlipZeroBitsPrefix, circuitMatrix]
  | succ k ih =>
    intro hk
    have hsplit : svFlipZeroBitsPrefix n h eIdx (k + 1) hk =
        svFlipZeroBitsPrefix n h eIdx k (by omega) ++
          (if eIdx.testBit k then [] else [g2X (svAddr n h ⟨k, by omega⟩)]) := by
      unfold svFlipZeroBitsPrefix
      rw [List.finRange_succ_last, List.filterMap_append]
      congr 1
      · rw [List.filterMap_map]; rfl
      · simp only [List.filterMap_cons, List.filterMap_nil, Fin.val_last]
        cases hbit : eIdx.testBit k <;> simp
    rw [hsplit, circuitMatrix_append, ih (by omega)]
    cases hbit : eIdx.testBit k with
    | true =>
      simp only [↓reduceIte, circuitMatrix, Matrix.one_mul]
      congr 1; funext w u
      by_cases h1 : n ≤ u.val ∧ u.val < n + k
      · simp [h1, show n ≤ u.val ∧ u.val < n + (k + 1) by omega]
      · by_cases h2 : u.val = n + k
        · simp [h1, h2, show n ≤ n + k ∧ n + k < n + (k + 1) by omega, hbit]
        · simp [h1, show ¬(n ≤ u.val ∧ u.val < n + (k + 1)) by omega]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, circuitMatrix, Matrix.one_mul, g2X_matrix,
        classicalMatrix_mul]
      congr 1; funext w u
      simp only [Function.comp_apply]
      by_cases h2 : u = svAddr n h ⟨k, by omega⟩
      · subst h2
        simp only [svAddr, Function.update_self, hbit, Bool.false_eq_true, ↓reduceIte]
        have hlt1 : ¬(n ≤ n + k ∧ n + k < n + k) := by omega
        have hlt2 : n ≤ n + k ∧ n + k < n + (k + 1) := by omega
        simp [hlt1, hlt2, hbit]
      · rw [Function.update_of_ne h2]
        have hne : u.val ≠ n + k := fun h => h2 (Fin.ext h)
        by_cases h1 : n ≤ u.val ∧ u.val < n + k
        · simp [h1, show n ≤ u.val ∧ u.val < n + (k + 1) by omega]
        · simp [h1, show ¬(n ≤ u.val ∧ u.val < n + (k + 1)) by omega]

lemma svFlipZeroBits_matrix (n h eIdx : ℕ) :
    circuitMatrix (svFlipZeroBits n h eIdx) = classicalMatrix (svFlipPerm n h eIdx) :=
  svFlipZeroBitsPrefix_matrix n h eIdx (2 * h) le_rfl

/-- AND-ladder computing `lad[r] = ⋀_{t=0}^{r+1} addr[t]` for `r = 0 .. 2*h - 2`. -/
def svLadderUpPrefix (n h : ℕ) (hh : 1 ≤ h) (m : ℕ) (hm : m ≤ 2 * h - 2) :
    List (Instr gatesG2 (n + (4 * h + 3))) :=
  g2Toffoli ⟨n, by omega⟩ ⟨n + 1, by omega⟩ ⟨n + 2 * h, by omega⟩
    (by intro heq; simp [Fin.ext_iff] at heq)
    (by intro heq; simp [Fin.ext_iff] at heq; omega)
    (by intro heq; simp [Fin.ext_iff] at heq; omega) ::
  (List.finRange m).map fun r =>
    g2Toffoli ⟨n + 2 * h + r.val, by omega⟩ ⟨n + r.val + 2, by omega⟩ ⟨n + 2 * h + r.val + 1, by omega⟩
      (by intro heq; simp [Fin.ext_iff] at heq; omega)
      (by intro heq; simp [Fin.ext_iff] at heq)
      (by intro heq; simp [Fin.ext_iff] at heq; omega)

def svLadderUp (n h : ℕ) (hh : 1 ≤ h) : List (Instr gatesG2 (n + (4 * h + 3))) :=
  svLadderUpPrefix n h hh (2 * h - 2) le_rfl

lemma svLadderUp_in_S (n h : ℕ) (hh : 1 ≤ h) :
    ∀ g ∈ svLadderUp n h hh, ∃ σ : Basis (n + (4 * h + 3)) → Basis (n + (4 * h + 3)),
      g.matrix = classicalMatrix σ ∧
      Function.Involutive σ ∧
      (∀ w u, ¬(n ≤ u.val ∧ u.val < n + 4 * h - 1) → σ w u = w u) ∧
      (∀ w w', (∀ u, n ≤ u.val ∧ u.val < n + 4 * h - 1 → w u = w' u) →
        ∀ u, n ≤ u.val ∧ u.val < n + 4 * h - 1 → σ w u = σ w' u) := by
  intro g hg
  unfold svLadderUp svLadderUpPrefix at hg
  simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hg
  rcases hg with rfl | ⟨r, rfl⟩
  · refine ⟨_, g2Toffoli_matrix _ _ _ _ _ _, ?_, ?_, ?_⟩
    · intro w; funext u
      have hne1 : (⟨n, by omega⟩ : Fin (n + (4 * h + 3))) ≠ ⟨n + 2 * h, by omega⟩ := by
        intro heq; simp [Fin.ext_iff] at heq; omega
      have hne2 : (⟨n + 1, by omega⟩ : Fin (n + (4 * h + 3))) ≠ ⟨n + 2 * h, by omega⟩ := by
        intro heq; simp [Fin.ext_iff] at heq; omega
      by_cases hu : u = ⟨n + 2 * h, by omega⟩
      · subst hu
        simp only [Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne2]
        cases w ⟨n + 2 * h, by omega⟩ <;> cases w ⟨n, by omega⟩ <;> cases w ⟨n + 1, by omega⟩ <;> rfl
      · simp [Function.update_of_ne hu]
    · intro w u hu
      exact Function.update_of_ne (fun heq => hu (by rw [heq]; dsimp; omega)) _ _
    · intro w w' hS u hu
      by_cases ht : u = ⟨n + 2 * h, by omega⟩
      · rw [ht, Function.update_self, Function.update_self,
            hS ⟨n + 2 * h, by omega⟩ (by dsimp; omega),
            hS ⟨n, by omega⟩ (by dsimp; omega),
            hS ⟨n + 1, by omega⟩ (by dsimp; omega)]
      · rw [Function.update_of_ne ht, Function.update_of_ne ht, hS u hu]
  · refine ⟨_, g2Toffoli_matrix _ _ _ _ _ _, ?_, ?_, ?_⟩
    · intro w; funext u
      have hne1 : (⟨n + 2 * h + r.val, by omega⟩ : Fin (n + (4 * h + 3))) ≠ ⟨n + 2 * h + r.val + 1, by omega⟩ := by
        intro heq; simp [Fin.ext_iff] at heq
      have hne2 : (⟨n + r.val + 2, by omega⟩ : Fin (n + (4 * h + 3))) ≠ ⟨n + 2 * h + r.val + 1, by omega⟩ := by
        intro heq; simp [Fin.ext_iff] at heq; omega
      by_cases hu : u = ⟨n + 2 * h + r.val + 1, by omega⟩
      · subst hu
        simp only [Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne2]
        cases w ⟨n + 2 * h + r.val + 1, by omega⟩ <;>
          cases w ⟨n + 2 * h + r.val, by omega⟩ <;>
          cases w ⟨n + r.val + 2, by omega⟩ <;> rfl
      · simp [Function.update_of_ne hu]
    · intro w u hu
      exact Function.update_of_ne (fun heq => hu (by rw [heq]; dsimp; omega)) _ _
    · intro w w' hS u hu
      by_cases ht : u = ⟨n + 2 * h + r.val + 1, by omega⟩
      · rw [ht, Function.update_self, Function.update_self,
            hS ⟨n + 2 * h + r.val + 1, by omega⟩ (by dsimp; omega),
            hS ⟨n + 2 * h + r.val, by omega⟩ (by dsimp; omega),
            hS ⟨n + r.val + 2, by omega⟩ (by dsimp; omega)]
      · rw [Function.update_of_ne ht, Function.update_of_ne ht, hS u hu]

/-- Exact action of `svLadderUpPrefix` on any state with zeroed ladder bits. -/
lemma svLadderUpPrefix_action (n h : ℕ) (hh : 1 ≤ h) :
    ∀ (m : ℕ) (hm : m ≤ 2 * h - 2),
      ∃ σ : Basis (n + (4 * h + 3)) → Basis (n + (4 * h + 3)),
        circuitMatrix (svLadderUpPrefix n h hh m hm) = classicalMatrix σ ∧
        (∀ w u, ¬(n + 2 * h ≤ u.val ∧ u.val ≤ n + 2 * h + m) → σ w u = w u) ∧
        (∀ w, (∀ (r : ℕ) (hr : r ≤ m), w ⟨n + 2 * h + r, by omega⟩ = false) →
          ∀ (r : ℕ) (hr : r ≤ m),
            σ w ⟨n + 2 * h + r, by omega⟩ = decide (∀ (t : ℕ) (ht : t ≤ r + 1), w ⟨n + t, by omega⟩ = true)) := by
  intro m
  induction m with
  | zero =>
    intro hm
    refine ⟨fun w => Function.update w ⟨n + 2 * h, by omega⟩
        (xor (w ⟨n + 2 * h, by omega⟩) (w ⟨n, by omega⟩ && w ⟨n + 1, by omega⟩)), ?_, ?_, ?_⟩
    · simp only [svLadderUpPrefix, List.finRange_zero, List.map_nil, circuitMatrix, Matrix.one_mul]
      exact g2Toffoli_matrix _ _ _ _ _ _
    · intro w u hu
      exact Function.update_of_ne (fun heq => hu (by rw [heq]; dsimp; omega)) _ _
    · intro w h0 r hr
      have hr0 : r = 0 := by omega
      subst hr0
      have h00 : w ⟨n + 2 * h, by omega⟩ = false := h0 0 le_rfl
      simp only [add_zero, Function.update_self, h00, Bool.false_xor]
      cases ha : w ⟨n, by omega⟩ <;> cases hb : w ⟨n + 1, by omega⟩
      · simp only [Bool.false_and]; symm; rw [decide_eq_false_iff_not]; intro h2
        have := h2 0 (by omega); simp [ha] at this
      · simp only [Bool.false_and]; symm; rw [decide_eq_false_iff_not]; intro h2
        have := h2 0 (by omega); simp [ha] at this
      · simp only [Bool.and_false]; symm; rw [decide_eq_false_iff_not]; intro h2
        have := h2 1 (by omega); simp [hb] at this
      · simp only [Bool.and_self]; symm; rw [decide_eq_true_eq]
        intro t ht
        have : t = 0 ∨ t = 1 := by omega
        rcases this with rfl | rfl
        · simpa using ha
        · simpa using hb
  | succ m ih =>
    intro hm
    obtain ⟨σm, hmatm, houtm, hactm⟩ := ih (by omega)
    have hsplit : svLadderUpPrefix n h hh (m + 1) hm =
        svLadderUpPrefix n h hh m (by omega) ++
          [g2Toffoli ⟨n + 2 * h + m, by omega⟩ ⟨n + m + 2, by omega⟩ ⟨n + 2 * h + m + 1, by omega⟩
            (by intro heq; simp [Fin.ext_iff] at heq; omega)
            (by intro heq; simp [Fin.ext_iff] at heq)
            (by intro heq; simp [Fin.ext_iff] at heq; omega)] := by
      unfold svLadderUpPrefix
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.map_map, List.cons_append]
      rfl
    let step : Basis (n + (4 * h + 3)) → Basis (n + (4 * h + 3)) := fun x =>
      Function.update x ⟨n + 2 * h + m + 1, by omega⟩
        (xor (x ⟨n + 2 * h + m + 1, by omega⟩) (x ⟨n + 2 * h + m, by omega⟩ && x ⟨n + m + 2, by omega⟩))
    refine ⟨step ∘ σm, ?_, ?_, ?_⟩
    · rw [hsplit, circuitMatrix_append, circuitMatrix, circuitMatrix, Matrix.one_mul,
          hmatm, g2Toffoli_matrix, classicalMatrix_mul]
    · intro w u hu
      dsimp only [Function.comp_apply, step]
      rw [Function.update_of_ne (fun heq => hu (by rw [heq]; dsimp; omega))]
      exact houtm w u (by omega)
    · intro w h0 r hr
      dsimp only [Function.comp_apply, step]
      by_cases hrm : r ≤ m
      · rw [Function.update_of_ne (by intro heq; simp [Fin.ext_iff] at heq; omega)]
        exact hactm w (fun r' hr' => h0 r' (by omega)) r hrm
      · have hreq : r = m + 1 := by omega
        subst hreq
        have hfin : (⟨n + 2 * h + (m + 1), by omega⟩ : Fin (n + (4 * h + 3))) = ⟨n + 2 * h + m + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin, Function.update_self]
        have hcur : σm w ⟨n + 2 * h + m + 1, by omega⟩ = false := by
          rw [houtm w ⟨n + 2 * h + m + 1, by omega⟩ (by dsimp; omega)]
          have hf2 : (⟨n + 2 * h + m + 1, by omega⟩ : Fin (n + (4 * h + 3))) = ⟨n + 2 * h + (m + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hf2]; exact h0 (m + 1) le_rfl
        have hprev : σm w ⟨n + 2 * h + m, by omega⟩ =
            decide (∀ (t : ℕ) (ht : t ≤ m + 1), w ⟨n + t, by omega⟩ = true) :=
          hactm w (fun r' hr' => h0 r' (by omega)) m le_rfl
        have haddr : σm w ⟨n + m + 2, by omega⟩ = w ⟨n + m + 2, by omega⟩ :=
          houtm w ⟨n + m + 2, by omega⟩ (by dsimp; omega)
        rw [hcur, Bool.false_xor, hprev, haddr]
        by_cases hall : ∀ (t : ℕ) (ht : t ≤ m + 1), w ⟨n + t, by omega⟩ = true
        · rw [decide_eq_true hall, Bool.true_and]
          cases hlast : w ⟨n + m + 2, by omega⟩
          · symm; rw [decide_eq_false_iff_not]; intro h2
            have := h2 (m + 2) (by omega)
            rw [show (⟨n + (m + 2), by omega⟩ : Fin (n + (4 * h + 3))) = ⟨n + m + 2, by omega⟩ from Fin.ext (by dsimp; omega), hlast] at this
            exact Bool.noConfusion this
          · symm; rw [decide_eq_true_eq]
            intro t ht
            by_cases htm : t ≤ m + 1
            · exact hall t htm
            · have hteq : t = m + 2 := by omega
              subst hteq
              rw [show (⟨n + (m + 2), by omega⟩ : Fin (n + (4 * h + 3))) = ⟨n + m + 2, by omega⟩ from Fin.ext (by dsimp; omega)]
              exact hlast
        · rw [decide_eq_false hall, Bool.false_and]
          symm; rw [decide_eq_false_iff_not]
          intro h2; exact hall (fun t ht => h2 t (by omega))

/-- 3-gate controlled SWAP (`CSWAP`) on wires `(a, b)` controlled by `ctrl`. -/
def svCSwap {N : ℕ} (ctrl a b : Fin N) (hca : ctrl ≠ a) (hcb : ctrl ≠ b) (hab : a ≠ b) :
    List (Instr gatesG2 N) :=
  [g2CNOT b a hab.symm, g2Toffoli ctrl a b hca hcb hab, g2CNOT b a hab.symm]

def cswapPerm {N : ℕ} (ctrl a b : Fin N) (w : Basis N) : Basis N :=
  if w ctrl then swapBits a b w else w

lemma svCSwap_matrix {N : ℕ} (ctrl a b : Fin N) (hca : ctrl ≠ a) (hcb : ctrl ≠ b) (hab : a ≠ b) :
    circuitMatrix (svCSwap ctrl a b hca hcb hab) = classicalMatrix (cswapPerm ctrl a b) := by
  unfold svCSwap
  rw [circuitMatrix, circuitMatrix, circuitMatrix, circuitMatrix, Matrix.one_mul,
      g2CNOT_matrix, g2Toffoli_matrix, classicalMatrix_mul, classicalMatrix_mul]
  congr 1
  funext w u
  simp only [Function.comp_apply, cswapPerm]
  by_cases hc : w ctrl
  · rw [if_pos hc]
    by_cases hua : u = a
    · subst hua
      simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hca,
        Function.update_of_ne hcb.symm, Function.update_of_ne hab.symm, hc, Bool.true_and,
        swapBits, ↓reduceIte]
      cases w u <;> cases w b <;> rfl
    · by_cases hub : u = b
      · subst hub
        simp only [Function.update_self, Function.update_of_ne hab.symm, Function.update_of_ne hca,
          Function.update_of_ne hcb.symm, Function.update_of_ne hua, hc, Bool.true_and,
          swapBits, hua, ↓reduceIte]
        cases w a <;> cases w u <;> rfl
      · simp [Function.update_of_ne hua, Function.update_of_ne hub, swapBits, hua, hub]
  · rw [if_neg hc]
    have hcf : w ctrl = false := Bool.eq_false_iff.mpr hc
    by_cases hua : u = a
    · subst hua
      simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hca,
        Function.update_of_ne hcb.symm, Function.update_of_ne hab.symm, hcf, Bool.false_and, Bool.xor_false]
      cases w u <;> cases w b <;> rfl
    · by_cases hub : u = b
      · subst hub
        simp only [Function.update_self, Function.update_of_ne hab.symm, Function.update_of_ne hca,
          Function.update_of_ne hcb.symm, Function.update_of_ne hua, hcf, Bool.false_and, Bool.xor_false]
      · simp [Function.update_of_ne hua, Function.update_of_ne hub]

/-- Complete classical routing gadget for edge `eIdx` on vertices `(u, v)`. -/
def svEdgeGadget (n h : ℕ) (hh : 1 ≤ h) (eIdx : ℕ) (u v : Fin n) :
    List (Instr gatesG2 (n + (4 * h + 3))) :=
  svFlipZeroBits n h eIdx ++
  svLadderUp n h hh ++
  svCSwap (svCtrl n h hh) (svProof n h u) (svS0 n h hh)
    (by intro heq; have := congrArg Fin.val heq; dsimp [svCtrl, svProof] at this; omega)
    (by intro heq; have := congrArg Fin.val heq; dsimp [svCtrl, svS0] at this; omega)
    (by intro heq; have := congrArg Fin.val heq; dsimp [svProof, svS0] at this; omega) ++
  svCSwap (svCtrl n h hh) (svProof n h v) (svS1 n h)
    (by intro heq; have := congrArg Fin.val heq; dsimp [svCtrl, svProof] at this; omega)
    (by intro heq; have := congrArg Fin.val heq; dsimp [svCtrl, svS1] at this; omega)
    (by intro heq; have := congrArg Fin.val heq; dsimp [svProof, svS1] at this; omega) ++
  (svLadderUp n h hh).reverse ++
  svFlipZeroBits n h eIdx

/-- Intended effect of `svEdgeGadget` on a state with zeroed ladder bits:
    if `svAddrVal w = eIdx`, swap `(proof u, s0)` and `(proof v, s1)`; else identity. -/
def svEdgeEffect (n h : ℕ) (hh : 1 ≤ h) (eIdx : ℕ) (u v : Fin n) (w : Basis (n + (4 * h + 3))) :
    Basis (n + (4 * h + 3)) :=
  if svAddrVal n h w = eIdx then
    swapBits (svProof n h v) (svS1 n h) (swapBits (svProof n h u) (svS0 n h hh) w)
  else w

lemma svEdgeGadget_matrix (n h : ℕ) (hh : 1 ≤ h) (eIdx : ℕ) (heIdx : eIdx < 4 ^ h)
    (u v : Fin n) :
    ∃ σ : Basis (n + (4 * h + 3)) → Basis (n + (4 * h + 3)),
      circuitMatrix (svEdgeGadget n h hh eIdx u v) = classicalMatrix σ ∧
      ∀ w, (∀ r : Fin (2 * h - 1), w (svLad n h r) = false) →
        σ w = svEdgeEffect n h hh eIdx u v w := by
  obtain ⟨σlad, σladRev, hladM, hladRevM, hladOut, hladRevOut, hladCancel⟩ :=
    circuitMatrix_classical_reverse_cancel (svLadderUp n h hh)
      (fun q => n ≤ q.val ∧ q.val < n + 4 * h - 1) (svLadderUp_in_S n h hh)
  obtain ⟨σlad', hladM', hladOut', hladAct⟩ := svLadderUpPrefix_action n h hh (2 * h - 2) le_rfl
  have hσlad_eq : σlad = σlad' := by
    have hcm : classicalMatrix σlad = classicalMatrix σlad' := by
      rw [← hladM, ← hladM']; rfl
    funext w
    have h1 := congrFun (congrFun hcm (σlad' w)) w
    simp only [classicalMatrix, Matrix.of_apply, ↓reduceIte] at h1
    by_cases h : σlad' w = σlad w
    · exact h.symm
    · rw [if_neg h] at h1; exact False.elim (zero_ne_one h1)
  subst hσlad_eq
  let σflip := svFlipPerm n h eIdx
  let σsw1 := cswapPerm (svCtrl n h hh) (svProof n h u) (svS0 n h hh)
  let σsw2 := cswapPerm (svCtrl n h hh) (svProof n h v) (svS1 n h)
  refine ⟨σflip ∘ σladRev ∘ σsw2 ∘ σsw1 ∘ σlad ∘ σflip, ?_, ?_⟩
  · unfold svEdgeGadget
    simp only [circuitMatrix_append, svFlipZeroBits_matrix, hladM, hladRevM, svCSwap_matrix,
      classicalMatrix_mul]
    rfl
  · intro w hlad0
    let w1 := σflip w
    let w2 := σlad w1
    let w3 := σsw2 (σsw1 w2)
    let w4 := σladRev w3
    change σflip w4 = svEdgeEffect n h hh eIdx u v w
    have hctrl_ne_u : svCtrl n h hh ≠ svProof n h u := by
      intro h; have := congrArg Fin.val h; dsimp [svCtrl, svProof] at this; omega
    have hctrl_ne_s0 : svCtrl n h hh ≠ svS0 n h hh := by
      intro h; have := congrArg Fin.val h; dsimp [svCtrl, svS0] at this; omega
    have hS_sw : ∀ q : Fin (n + (4 * h + 3)), n ≤ q.val ∧ q.val < n + 4 * h - 1 → w3 q = w2 q := by
      intro q hq
      have hne_u : q ≠ svProof n h u := fun h => by rw [h] at hq; dsimp [svProof] at hq; omega
      have hne_v : q ≠ svProof n h v := fun h => by rw [h] at hq; dsimp [svProof] at hq; omega
      have hne_s0 : q ≠ svS0 n h hh := fun h => by rw [h] at hq; dsimp [svS0] at hq; omega
      have hne_s1 : q ≠ svS1 n h := fun h => by rw [h] at hq; dsimp [svS1] at hq; omega
      dsimp only [w3, σsw2, σsw1, cswapPerm]
      split_ifs <;> simp [swapBits, hne_u, hne_v, hne_s0, hne_s1]
    have hw4_S : ∀ q : Fin (n + (4 * h + 3)), n ≤ q.val ∧ q.val < n + 4 * h - 1 → w4 q = w1 q :=
      hladCancel w1 w3 hS_sw
    have hw4_out : ∀ q : Fin (n + (4 * h + 3)), ¬(n ≤ q.val ∧ q.val < n + 4 * h - 1) → w4 q = w3 q :=
      hladRevOut w3
    have hw1_lad0 : ∀ (r : ℕ) (hr : r ≤ 2 * h - 2), w1 ⟨n + 2 * h + r, by omega⟩ = false := by
      intro r hr
      have h1 : w1 ⟨n + 2 * h + r, by omega⟩ = w ⟨n + 2 * h + r, by omega⟩ := by
        dsimp [w1, σflip, svFlipPerm]; simp [show ¬(n ≤ n + 2 * h + r ∧ n + 2 * h + r < n + 2 * h) by omega]
      rw [h1]
      exact hlad0 ⟨r, by omega⟩
    have hctrl_val : w2 (svCtrl n h hh) = decide (svAddrVal n h w = eIdx) := by
      have hfin : svCtrl n h hh = ⟨n + 2 * h + (2 * h - 2), by omega⟩ := Fin.ext (by dsimp [svCtrl]; omega)
      rw [hfin]
      dsimp only [w2]
      rw [hladAct w1 hw1_lad0 (2 * h - 2) le_rfl]
      congr 1; apply propext
      constructor
      · intro hall
        apply Nat.eq_of_testBit_eq; intro k
        rw [svAddrVal_testBit]
        by_cases hk : k < 2 * h
        · simp only [hk, ↓reduceDIte]
          have ht := hall k (by omega)
          dsimp [w1, σflip, svFlipPerm] at ht
          have hkr : n ≤ n + k ∧ n + k < n + 2 * h := by omega
          simp only [hkr, ↓reduceDIte, Nat.add_sub_cancel_left] at ht
          cases hbit : eIdx.testBit k <;> simp [hbit] at ht ⊢
          · exact ht
          · exact ht
        · simp only [hk, ↓reduceDIte]
          have hpow : 4 ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
          have hkge : 2 * h ≤ k := by omega
          have hlt2 : eIdx < 2 ^ k := lt_of_lt_of_le (hpow ▸ heIdx) (Nat.pow_le_pow_right (by omega) hkge)
          exact (Nat.testBit_eq_false_of_lt hlt2).symm
      · intro heq t ht
        have hkr : n ≤ n + t ∧ n + t < n + 2 * h := by omega
        dsimp [w1, σflip, svFlipPerm]
        simp only [hkr, ↓reduceDIte, Nat.add_sub_cancel_left]
        have htb := congrArg (fun x => x.testBit t) heq
        rw [svAddrVal_testBit] at htb
        simp only [show t < 2 * h by omega, ↓reduceDIte] at htb
        change (if eIdx.testBit t then w (svAddr n h ⟨t, by omega⟩) else !w (svAddr n h ⟨t, by omega⟩)) = true
        rw [htb]
        cases eIdx.testBit t <;> rfl
    have hsw1_ctrl : σsw1 w2 (svCtrl n h hh) = w2 (svCtrl n h hh) := by
      dsimp only [σsw1, cswapPerm]
      split_ifs <;> simp [swapBits, hctrl_ne_u, hctrl_ne_s0]
    have hw2_out : ∀ q : Fin (n + (4 * h + 3)), ¬(n ≤ q.val ∧ q.val < n + 4 * h - 1) → w2 q = w q := by
      intro q hq
      have h1 : w2 q = w1 q := hladOut w1 q hq
      have h2 : w1 q = w q := by
        dsimp [w1, σflip, svFlipPerm]
        simp [show ¬(n ≤ q.val ∧ q.val < n + 2 * h) by omega]
      exact h1.trans h2
    funext q
    by_cases hqS : n ≤ q.val ∧ q.val < n + 4 * h - 1
    · have hq_not_sw : q ≠ svProof n h u ∧ q ≠ svProof n h v ∧ q ≠ svS0 n h hh ∧ q ≠ svS1 n h := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h] at hqS; dsimp [svProof, svS0, svS1] at hqS; omega)
      have hflip4 : σflip w4 q = w q := by
        by_cases hqa : n ≤ q.val ∧ q.val < n + 2 * h
        · dsimp only [σflip, svFlipPerm]
          simp only [hqa, ↓reduceDIte, hw4_S q hqS]
          dsimp only [w1, σflip, svFlipPerm]
          simp only [hqa, ↓reduceDIte]
          cases eIdx.testBit (q.val - n) <;> simp
        · dsimp only [σflip, svFlipPerm]
          simp only [hqa, ↓reduceDIte, hw4_S q hqS]
          dsimp only [w1, σflip, svFlipPerm]
          simp [hqa]
      rw [hflip4]
      unfold svEdgeEffect
      split_ifs <;> simp [swapBits, hq_not_sw.1, hq_not_sw.2.1, hq_not_sw.2.2.1, hq_not_sw.2.2.2]
    · have hqa : ¬(n ≤ q.val ∧ q.val < n + 2 * h) := by omega
      have hflip4 : σflip w4 q = w3 q := by
        dsimp only [σflip, svFlipPerm]
        simp only [hqa, ↓reduceDIte]
        exact hw4_out q hqS
      have hw3_eq : w3 = if w2 (svCtrl n h hh) then
          swapBits (svProof n h v) (svS1 n h) (swapBits (svProof n h u) (svS0 n h hh) w2)
        else w2 := by
        dsimp only [w3, σsw2, cswapPerm]
        rw [hsw1_ctrl]
        dsimp only [σsw1, cswapPerm]
        split_ifs <;> rfl
      rw [hflip4, hw3_eq, hctrl_val]
      unfold svEdgeEffect
      by_cases haddr : svAddrVal n h w = eIdx
      · simp only [haddr, decide_true, ↓reduceIte]
        have hu_out : ¬(n ≤ (svProof n h u).val ∧ (svProof n h u).val < n + 4 * h - 1) := by dsimp [svProof]; omega
        have hv_out : ¬(n ≤ (svProof n h v).val ∧ (svProof n h v).val < n + 4 * h - 1) := by dsimp [svProof]; omega
        have hs0_out : ¬(n ≤ (svS0 n h hh).val ∧ (svS0 n h hh).val < n + 4 * h - 1) := by dsimp [svS0]; omega
        have hs1_out : ¬(n ≤ (svS1 n h).val ∧ (svS1 n h).val < n + 4 * h - 1) := by dsimp [svS1]; omega
        simp only [swapBits]
        split_ifs <;> simp [hw2_out _ hu_out, hw2_out _ hv_out, hw2_out _ hs0_out, hw2_out _ hs1_out, hw2_out q hqS]
      · simp only [haddr, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hw2_out q hqS

/-- Stage 2: route edge `eIdx` into `(s0, s1)` for every `eIdx = 0 .. edges.length - 1`. -/
def svStep2From (n h : ℕ) (hh : 1 ≤ h) : ℕ → List (Fin n × Fin n) → List (Instr gatesG2 (n + (4 * h + 3)))
  | _, [] => []
  | idx, (u, v) :: rest => svEdgeGadget n h hh idx u v ++ svStep2From n h hh (idx + 1) rest

def svStep2 (n h : ℕ) (hh : 1 ≤ h) (edges : List (Fin n × Fin n)) : List (Instr gatesG2 (n + (4 * h + 3))) :=
  svStep2From n h hh 0 edges

lemma svEdgeEffect_preserves_addr_lad (n h : ℕ) (hh : 1 ≤ h) (eIdx : ℕ) (u v : Fin n)
    (w : Basis (n + (4 * h + 3))) :
    svAddrVal n h (svEdgeEffect n h hh eIdx u v w) = svAddrVal n h w ∧
    ∀ r : Fin (2 * h - 1), svEdgeEffect n h hh eIdx u v w (svLad n h r) = w (svLad n h r) := by
  have hkeep : ∀ q : Fin (n + (4 * h + 3)), n ≤ q.val ∧ q.val < n + 4 * h - 1 →
      svEdgeEffect n h hh eIdx u v w q = w q := by
    intro q hq
    unfold svEdgeEffect
    split_ifs
    · have h1 : q ≠ svProof n h u := fun h => by rw [h] at hq; dsimp [svProof] at hq; omega
      have h2 : q ≠ svProof n h v := fun h => by rw [h] at hq; dsimp [svProof] at hq; omega
      have h3 : q ≠ svS0 n h hh := fun h => by rw [h] at hq; dsimp [svS0] at hq; omega
      have h4 : q ≠ svS1 n h := fun h => by rw [h] at hq; dsimp [svS1] at hq; omega
      simp [swapBits, h1, h2, h3, h4]
    · rfl
  refine ⟨?_, fun r => hkeep (svLad n h r) (by dsimp [svLad]; omega)⟩
  unfold svAddrVal basisToFinVal
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only
  simp only [hkeep (svAddr n h t) (by dsimp [svAddr]; omega)]

lemma svStep2From_matrix (n h : ℕ) (hh : 1 ≤ h) :
    ∀ (edges : List (Fin n × Fin n)) (idx : ℕ),
      idx + edges.length ≤ 4 ^ h →
      ∃ σ : Basis (n + (4 * h + 3)) → Basis (n + (4 * h + 3)),
        circuitMatrix (svStep2From n h hh idx edges) = classicalMatrix σ ∧
        ∀ w, (∀ r : Fin (2 * h - 1), w (svLad n h r) = false) →
          σ w =
            if hmem : idx ≤ svAddrVal n h w ∧ svAddrVal n h w < idx + edges.length then
              let e := edges[svAddrVal n h w - idx]'(by omega)
              swapBits (svProof n h e.2) (svS1 n h) (swapBits (svProof n h e.1) (svS0 n h hh) w)
            else w := by
  intro edges
  induction edges with
  | nil =>
    intro idx _
    refine ⟨id, classicalMatrix_id.symm, fun w _ => ?_⟩
    simp [show ¬(idx ≤ svAddrVal n h w ∧ svAddrVal n h w < idx + 0) by omega]
  | cons e rest ih =>
    intro idx hlen
    rcases e with ⟨u, v⟩
    simp only [List.length_cons] at hlen
    obtain ⟨σ1, hm1, ha1⟩ := svEdgeGadget_matrix n h hh idx (by omega) u v
    obtain ⟨σ2, hm2, ha2⟩ := ih (idx + 1) (by omega)
    refine ⟨σ2 ∘ σ1, ?_, ?_⟩
    · unfold svStep2From
      rw [circuitMatrix_append, hm2, hm1, classicalMatrix_mul]
    · intro w hlad0
      dsimp only [Function.comp_apply]
      rw [ha1 w hlad0]
      have hpres := svEdgeEffect_preserves_addr_lad n h hh idx u v w
      have hlad1 : ∀ r : Fin (2 * h - 1), svEdgeEffect n h hh idx u v w (svLad n h r) = false :=
        fun r => (hpres.2 r).trans (hlad0 r)
      rw [ha2 (svEdgeEffect n h hh idx u v w) hlad1]
      simp only [hpres.1, List.length_cons]
      by_cases heq : svAddrVal n h w = idx
      · have hnot : ¬(idx + 1 ≤ svAddrVal n h w ∧ svAddrVal n h w < idx + 1 + rest.length) := by omega
        have hin : idx ≤ svAddrVal n h w ∧ svAddrVal n h w < idx + (rest.length + 1) := by omega
        rw [dif_neg hnot, dif_pos hin]
        simp only [svEdgeEffect, heq, ↓reduceIte, Nat.sub_self, List.getElem_cons_zero]
      · by_cases hin : idx + 1 ≤ svAddrVal n h w ∧ svAddrVal n h w < idx + 1 + rest.length
        · have hin' : idx ≤ svAddrVal n h w ∧ svAddrVal n h w < idx + (rest.length + 1) := by omega
          rw [dif_pos hin, dif_pos hin']
          have hsub : svAddrVal n h w - idx = (svAddrVal n h w - (idx + 1)) + 1 := by omega
          simp only [svEdgeEffect, heq, ↓reduceIte, hsub, List.getElem_cons_succ]
        · have hnot' : ¬(idx ≤ svAddrVal n h w ∧ svAddrVal n h w < idx + (rest.length + 1)) := by omega
          rw [dif_neg hin, dif_neg hnot']
          simp only [svEdgeEffect, heq, ↓reduceIte]

/-- Stage 3: measure singlet projector on `(s0, s1)` using `g2CNOT`, `g2HH`, `g2Toffoli`. -/
def svStep3 (n h : ℕ) (hh : 1 ≤ h) : List (Instr gatesG2 (n + (4 * h + 3))) :=
  [g2CNOT (svS0 n h hh) (svS1 n h)
     (by intro heq; have := congrArg Fin.val heq; dsimp [svS0, svS1] at this; omega),
   g2HH (svS0 n h hh) (svDummy n h)
     (by intro heq; have := congrArg Fin.val heq; dsimp [svS0, svDummy] at this; omega),
   g2Toffoli (svS0 n h hh) (svS1 n h) (svOut n h)
     (by intro heq; have := congrArg Fin.val heq; dsimp [svS0, svS1] at this; omega)
     (by intro heq; have := congrArg Fin.val heq; dsimp [svS0, svOut] at this; omega)
     (by intro heq; have := congrArg Fin.val heq; dsimp [svS1, svOut] at this; omega)]

lemma svStep3_accept_entry (n h : ℕ) (hh : 1 ≤ h) (y w : Basis (n + (4 * h + 3)))
    (hwd : w (svDummy n h) = false) (hwo : w (svOut n h) = false) :
    (Matrix.diagonal (fun z : Basis (n + (4 * h + 3)) => if z (svOut n h) then (1 : ℂ) else 0) *
      circuitMatrix (svStep3 n h hh)) y w =
      if (∀ u : Fin (n + (4 * h + 3)), u ≠ svS0 n h hh → u ≠ svS1 n h → u ≠ svDummy n h → u ≠ svOut n h → y u = w u) ∧
         w (svS0 n h hh) ≠ w (svS1 n h) ∧
         y (svS0 n h hh) = true ∧ y (svS1 n h) = true ∧ y (svOut n h) = true then
        if w (svS0 n h hh) then -(1 / 2 : ℂ) else (1 / 2 : ℂ)
      else 0 := by
  let s0 := svS0 n h hh
  let s1 := svS1 n h
  let dm := svDummy n h
  let out := svOut n h
  have hs01 : s0 ≠ s1 := by intro heq; have := congrArg Fin.val heq; dsimp [s0, s1, svS0, svS1] at this; omega
  have hs0d : s0 ≠ dm := by intro heq; have := congrArg Fin.val heq; dsimp [s0, dm, svS0, svDummy] at this; omega
  have hs0o : s0 ≠ out := by intro heq; have := congrArg Fin.val heq; dsimp [s0, out, svS0, svOut] at this; omega
  have hs1d : s1 ≠ dm := by intro heq; have := congrArg Fin.val heq; dsimp [s1, dm, svS1, svDummy] at this; omega
  have hs1o : s1 ≠ out := by intro heq; have := congrArg Fin.val heq; dsimp [s1, out, svS1, svOut] at this; omega
  have hdo : dm ≠ out := by intro heq; have := congrArg Fin.val heq; dsimp [dm, out, svDummy, svOut] at this; omega
  unfold svStep3
  simp only [circuitMatrix, Matrix.one_mul, g2CNOT_matrix, g2Toffoli_matrix]
  rw [Matrix.diagonal_mul]
  change (if y out then (1 : ℂ) else 0) *
      ((classicalMatrix (fun x : Basis (n + (4 * h + 3)) => Function.update x out (xor (x out) (x s0 && x s1))) *
        (g2HH s0 dm hs0d).matrix) *
        classicalMatrix (fun x : Basis (n + (4 * h + 3)) => Function.update x s1 (xor (x s1) (x s0)))) y w = _
  let w1 : Basis (n + (4 * h + 3)) := Function.update w s1 (xor (w s1) (w s0))
  -- Collapse right classical matrix multiplication
  have hmulR : ∀ M : Matrix (Basis (n + (4 * h + 3))) (Basis (n + (4 * h + 3))) ℂ,
      (M * classicalMatrix (fun x => Function.update x s1 (xor (x s1) (x s0)))) y w = M y w1 := by
    intro M
    rw [Matrix.mul_apply, Finset.sum_eq_single w1]
    · simp [classicalMatrix, w1]
    · intro z _ hz; simp [classicalMatrix, w1, hz]
    · simp
  rw [hmulR, Matrix.mul_apply]
  -- Collapse left classical matrix multiplication
  let z0 : Basis (n + (4 * h + 3)) := Function.update y out (xor (y out) (y s0 && y s1))
  have hinv_z : ∀ z : Basis (n + (4 * h + 3)),
      (y = Function.update z out (xor (z out) (z s0 && z s1))) ↔ z = z0 := by
    intro z; constructor
    · intro hy; funext u
      by_cases hu : u = out
      · subst hu
        have hys0 : y s0 = z s0 := by rw [hy, Function.update_of_ne hs0o]
        have hys1 : y s1 = z s1 := by rw [hy, Function.update_of_ne hs1o]
        have hyo : y out = xor (z out) (z s0 && z s1) := by rw [hy, Function.update_self]
        simp only [z0, Function.update_self, hys0, hys1, hyo]
        cases z out <;> cases z s0 <;> cases z s1 <;> rfl
      · simp [z0, Function.update_of_ne hu, hy]
    · intro hz; subst hz; funext u
      by_cases hu : u = out
      · subst hu
        simp only [z0, Function.update_self, Function.update_of_ne hs0o, Function.update_of_ne hs1o]
        cases y out <;> cases y s0 <;> cases y s1 <;> rfl
      · simp [z0, Function.update_of_ne hu]
  rw [Finset.sum_eq_single z0]
  · simp only [classicalMatrix, Matrix.of_apply]
    rw [if_pos ((hinv_z z0).mpr rfl), one_mul, g2HH_matrix_apply]
    have hw1_s0 : w1 s0 = w s0 := Function.update_of_ne hs01 _ _
    have hw1_s1 : w1 s1 = xor (w s1) (w s0) := Function.update_self _ _ _
    have hw1_dm : w1 dm = false := by dsimp only [w1]; rw [Function.update_of_ne hs1d.symm]; exact hwd
    have hw1_out : w1 out = false := by dsimp only [w1]; rw [Function.update_of_ne hs1o.symm]; exact hwo
    have hz0_s0 : z0 s0 = y s0 := Function.update_of_ne hs0o _ _
    have hz0_s1 : z0 s1 = y s1 := Function.update_of_ne hs1o _ _
    have hz0_dm : z0 dm = y dm := Function.update_of_ne hdo _ _
    have hz0_out : z0 out = xor (y out) (y s0 && y s1) := Function.update_self _ _ _
    change _ = if (∀ u : Fin (n + (4 * h + 3)), u ≠ s0 → u ≠ s1 → u ≠ dm → u ≠ out → y u = w u) ∧
        w s0 ≠ w s1 ∧ y s0 = true ∧ y s1 = true ∧ y out = true then
      if w s0 then -(1 / 2 : ℂ) else (1 / 2 : ℂ) else 0
    by_cases hcond :
        (∀ u : Fin (n + (4 * h + 3)), u ≠ s0 → u ≠ s1 → u ≠ dm → u ≠ out → y u = w u) ∧
        w s0 ≠ w s1 ∧ y s0 = true ∧ y s1 = true ∧ y out = true
    · rw [if_pos hcond]
      obtain ⟨hrest, hne, hys0, hys1, hyo⟩ := hcond
      have hall : ∀ u : Fin (n + (4 * h + 3)), u ≠ s0 → u ≠ dm → z0 u = w1 u := by
        intro u hus0 hudm
        by_cases hus1 : u = s1
        · subst hus1; rw [hz0_s1, hw1_s1, hys1]
          cases ha : w s0 <;> cases hb : w s1 <;> simp_all
        · by_cases huo : u = out
          · subst huo; rw [hz0_out, hw1_out, hyo, hys0, hys1]; rfl
          · dsimp only [z0, w1]
            rw [Function.update_of_ne huo, Function.update_of_ne hus1]
            exact hrest u hus0 hus1 hudm huo
      rw [if_pos hyo, one_mul, if_pos hall]
      simp only [hz0_s0, hw1_s0, hz0_dm, hw1_dm, hys0, Bool.true_and, Bool.and_false, Bool.xor_false]
    · rw [if_neg hcond]
      by_cases hyo : y out = true
      · rw [if_pos hyo, one_mul]
        have hfail : ¬(∀ u : Fin (n + (4 * h + 3)), u ≠ s0 → u ≠ dm → z0 u = w1 u) := by
          intro hall
          apply hcond
          have h1 : ∀ u, u ≠ s0 → u ≠ s1 → u ≠ dm → u ≠ out → y u = w u := by
            intro u hus0 hus1 hudm huo
            have hu := hall u hus0 hudm
            dsimp only [z0, w1] at hu
            rwa [Function.update_of_ne huo, Function.update_of_ne hus1] at hu
          have hs1_eq := hall s1 hs01.symm hs1d
          rw [hz0_s1, hw1_s1] at hs1_eq
          have ho_eq := hall out hs0o.symm hdo.symm
          rw [hz0_out, hw1_out, hyo] at ho_eq
          have hys0 : y s0 = true := by cases ha : y s0 <;> cases hb : y s1 <;> simp_all
          have hys1 : y s1 = true := by cases ha : y s0 <;> cases hb : y s1 <;> simp_all
          have hne : w s0 ≠ w s1 := by
            rw [hys1] at hs1_eq
            intro heq; rw [heq, Bool.xor_self] at hs1_eq; exact Bool.noConfusion hs1_eq
          exact ⟨h1, hne, hys0, hys1, hyo⟩
        rw [if_neg hfail]
      · simp [hyo]
  · intro z _ hz
    simp only [classicalMatrix, Matrix.of_apply, hinv_z z, if_neg hz, zero_mul]
  · simp

/-- The concrete single-sample singlet-projector verifier over `gatesG2`. -/
def singletVerifierG2 (n : ℕ) (edges : List (Fin n × Fin n)) (h : ℕ) (hh : 1 ≤ h) :
    Verifier gatesG2 where
  proofQubits := n
  ancillaQubits := 4 * h + 3
  gates := svStep1 n h ++ svStep2 n h hh edges ++ svStep3 n h hh
  output := svOut n h

/-- Exact closed-form entry of `acceptFactor (singletVerifierG2 n edges h hh)`. -/
lemma singletVerifierG2_acceptFactor_apply (n : ℕ) (edges : List (Fin n × Fin n))
    (h : ℕ) (hh : 1 ≤ h) (hlen : edges.length ≤ 4 ^ h)
    (hne : ∀ e ∈ edges, e.1 ≠ e.2)
    (y : Basis (n + (4 * h + 3))) (p : Basis n) :
    acceptFactor (singletVerifierG2 n edges h hh) y p =
      if hlt : svAddrVal n h y < edges.length then
        let e := edges[svAddrVal n h y]'hlt
        if (∀ k : Fin n, k ≠ e.1 → k ≠ e.2 → y (svProof n h k) = p k) ∧
           y (svProof n h e.1) = false ∧ y (svProof n h e.2) = false ∧
           (∀ r : Fin (2 * h - 1), y (svLad n h r) = false) ∧
           p e.1 ≠ p e.2 ∧
           y (svS0 n h hh) = true ∧ y (svS1 n h) = true ∧ y (svOut n h) = true then
          ((2 : ℂ) ^ h)⁻¹ * (if p e.1 then -(1 / 2 : ℂ) else (1 / 2 : ℂ))
        else 0
      else 0 := by
  let V := singletVerifierG2 n edges h hh
  obtain ⟨σ2, hmat2, hact2⟩ := svStep2From_matrix n h hh edges 0 (by simpa using hlen)
  have hU : V.unitary = circuitMatrix (svStep3 n h hh) * classicalMatrix σ2 * circuitMatrix (svStep1 n h) := by
    change circuitMatrix (svStep1 n h ++ svStep2 n h hh edges ++ svStep3 n h hh) = _
    rw [circuitMatrix_append, circuitMatrix_append, svStep2, hmat2, Matrix.mul_assoc]
  unfold acceptFactor
  rw [hU]
  -- Simplify `M * V.ancillaZero` on column `p` to evaluation at `x0 := V.initialState p`
  have hanc : ∀ (M : Matrix V.Wire V.Wire ℂ) (y' : V.Wire) (p' : V.Proof),
      (M * V.ancillaZero) y' p' = M y' (V.initialState p') := by
    intro M y' p'
    rw [Matrix.mul_apply, Finset.sum_eq_single (V.initialState p')]
    · simp [Verifier.ancillaZero]
    · intro z _ hz; simp [Verifier.ancillaZero, hz]
    · simp
  rw [hanc _ y p]
  -- Let `x0 := V.initialState p`. Note `x0` has `p` on `[0, n)` and `false` on `[n, svWires)`.
  let x0 : Basis (n + (4 * h + 3)) := V.initialState p
  have hx0_proof : ∀ k : Fin n, x0 (svProof n h k) = p k := fun k => by
    change Fin.append p (fun _ => false) (Fin.castAdd (4 * h + 3) k) = p k
    simp [Fin.append_left]
  have hx0_anc : ∀ u : Fin (n + (4 * h + 3)), n ≤ u.val → x0 u = false := fun u hu => by
    have hfin : u = Fin.natAdd n (⟨u.val - n, by omega⟩ : Fin (4 * h + 3)) := Fin.ext (by simp; omega)
    rw [hfin]
    exact Fin.append_right p (fun _ : Fin (4 * h + 3) => false) ⟨u.val - n, by omega⟩
  -- Expand `(P * U3 * σ2) * U1` at `(y, x0)`
  let Pacc : Matrix (Basis (n + (4 * h + 3))) (Basis (n + (4 * h + 3))) ℂ :=
    Matrix.diagonal fun z => if z (svOut n h) then (1 : ℂ) else 0
  change (Pacc * (circuitMatrix (svStep3 n h hh) * classicalMatrix σ2 * circuitMatrix (svStep1 n h))) y x0 = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_apply]
  -- Only one intermediate state `z_addr` with address matching `y`'s address can contribute!
  let z_addr : Basis (n + (4 * h + 3)) := fun u =>
    if hu : n ≤ u.val ∧ u.val < n + 2 * h then y u else x0 u
  have hz_step1 : ∀ z : Basis (n + (4 * h + 3)),
      circuitMatrix (svStep1 n h) z x0 =
        if (∀ u : Fin (n + (4 * h + 3)), u.val < n ∨ n + 2 * h ≤ u.val → z u = x0 u) then
          ((2 : ℂ) ^ h)⁻¹
        else 0 := fun z =>
    svStep1Prefix_matrix n h h le_rfl z x0 (fun t ht => hx0_anc ⟨n + t, by omega⟩ (by dsimp; omega))
  -- For any `z` agreeing with `x0` outside `addr`, compute `w := σ2 z`:
  have hσ2_of_agree : ∀ z : Basis (n + (4 * h + 3)),
      (∀ u : Fin (n + (4 * h + 3)), u.val < n ∨ n + 2 * h ≤ u.val → z u = x0 u) →
      (σ2 z (svDummy n h) = false ∧ σ2 z (svOut n h) = false ∧
       svAddrVal n h (σ2 z) = svAddrVal n h z) := by
    intro z hza
    have hlad0 : ∀ r : Fin (2 * h - 1), z (svLad n h r) = false := fun r => by
      rw [hza (svLad n h r) (by right; dsimp [svLad]; omega)]
      exact hx0_anc (svLad n h r) (by dsimp [svLad]; omega)
    rw [hact2 z hlad0]
    have hdm0 : z (svDummy n h) = false :=
      (hza (svDummy n h) (by right; dsimp [svDummy]; omega)).trans (hx0_anc _ (by dsimp [svDummy]; omega))
    have hout0 : z (svOut n h) = false :=
      (hza (svOut n h) (by right; dsimp [svOut]; omega)).trans (hx0_anc _ (by dsimp [svOut]; omega))
    split_ifs with hmem
    · set e := edges[svAddrVal n h z - 0]'(by omega)
      have hne_d1 : svDummy n h ≠ svProof n h e.1 := by intro h; have := congrArg Fin.val h; dsimp [svDummy, svProof] at this; omega
      have hne_d2 : svDummy n h ≠ svProof n h e.2 := by intro h; have := congrArg Fin.val h; dsimp [svDummy, svProof] at this; omega
      have hne_d3 : svDummy n h ≠ svS0 n h hh := by intro h; have := congrArg Fin.val h; dsimp [svDummy, svS0] at this; omega
      have hne_d4 : svDummy n h ≠ svS1 n h := by intro h; have := congrArg Fin.val h; dsimp [svDummy, svS1] at this; omega
      have hne_o1 : svOut n h ≠ svProof n h e.1 := by intro h; have := congrArg Fin.val h; dsimp [svOut, svProof] at this; omega
      have hne_o2 : svOut n h ≠ svProof n h e.2 := by intro h; have := congrArg Fin.val h; dsimp [svOut, svProof] at this; omega
      have hne_o3 : svOut n h ≠ svS0 n h hh := by intro h; have := congrArg Fin.val h; dsimp [svOut, svS0] at this; omega
      have hne_o4 : svOut n h ≠ svS1 n h := by intro h; have := congrArg Fin.val h; dsimp [svOut, svS1] at this; omega
      refine ⟨by simp [swapBits, hne_d1, hne_d2, hne_d3, hne_d4, hdm0],
              by simp [swapBits, hne_o1, hne_o2, hne_o3, hne_o4, hout0], ?_⟩
      unfold svAddrVal basisToFinVal
      refine Finset.sum_congr rfl fun t _ => ?_
      have ht1 : svAddr n h t ≠ svProof n h e.1 := by intro h; have := congrArg Fin.val h; dsimp [svAddr, svProof] at this; omega
      have ht2 : svAddr n h t ≠ svProof n h e.2 := by intro h; have := congrArg Fin.val h; dsimp [svAddr, svProof] at this; omega
      have ht3 : svAddr n h t ≠ svS0 n h hh := by intro h; have := congrArg Fin.val h; dsimp [svAddr, svS0] at this; omega
      have ht4 : svAddr n h t ≠ svS1 n h := by intro h; have := congrArg Fin.val h; dsimp [svAddr, svS1] at this; omega
      simp [swapBits, ht1, ht2, ht3, ht4]
    · exact ⟨hdm0, hout0, rfl⟩
  -- Collapse sum over `z` to `z_addr`!
  have hmul_cl : ∀ z : Basis (n + (4 * h + 3)),
      (Pacc * circuitMatrix (svStep3 n h hh) * classicalMatrix σ2) y z =
        (Pacc * circuitMatrix (svStep3 n h hh)) y (σ2 z) := by
    intro z
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ2 z)]
    · simp [classicalMatrix]
    · intro w _ hw; simp [classicalMatrix, hw]
    · simp
  have hsum_single : ∀ z : Basis (n + (4 * h + 3)), z ≠ z_addr →
      (Pacc * circuitMatrix (svStep3 n h hh) * classicalMatrix σ2) y z *
        circuitMatrix (svStep1 n h) z x0 = 0 := by
    intro z hz
    rw [hmul_cl z, hz_step1 z]
    by_cases hza : ∀ u : Fin (n + (4 * h + 3)), u.val < n ∨ n + 2 * h ≤ u.val → z u = x0 u
    · rw [if_pos hza]
      obtain ⟨hdm, hout, _⟩ := hσ2_of_agree z hza
      change (Matrix.diagonal (fun q : Basis (n + (4 * h + 3)) => if q (svOut n h) then (1 : ℂ) else 0) *
        circuitMatrix (svStep3 n h hh)) y (σ2 z) * _ = 0
      rw [svStep3_accept_entry n h hh y (σ2 z) hdm hout]
      have hne_addr : ∃ t : Fin (2 * h), y (svAddr n h t) ≠ z (svAddr n h t) := by
        by_contra hall; push_neg at hall
        apply hz; funext u
        by_cases hua : n ≤ u.val ∧ u.val < n + 2 * h
        · dsimp only [z_addr]; rw [dif_pos hua]
          have hu_eq : u = svAddr n h ⟨u.val - n, by omega⟩ := Fin.ext (by dsimp [svAddr]; omega)
          rw [hu_eq]
          exact (hall ⟨u.val - n, by omega⟩).symm
        · dsimp only [z_addr]; rw [dif_neg hua]
          exact hza u (by omega)
      obtain ⟨t, ht⟩ := hne_addr
      have hσ_addr : σ2 z (svAddr n h t) = z (svAddr n h t) := by
        have hlad0 : ∀ r : Fin (2 * h - 1), z (svLad n h r) = false := fun r =>
          (hza (svLad n h r) (by right; dsimp [svLad]; omega)).trans (hx0_anc _ (by dsimp [svLad]; omega))
        rw [hact2 z hlad0]
        split_ifs
        · set e := edges[svAddrVal n h z - 0]'(by omega)
          have h1 : svAddr n h t ≠ svProof n h e.1 := by intro heq; have := congrArg Fin.val heq; dsimp [svAddr, svProof] at this; omega
          have h2 : svAddr n h t ≠ svProof n h e.2 := by intro heq; have := congrArg Fin.val heq; dsimp [svAddr, svProof] at this; omega
          have h3 : svAddr n h t ≠ svS0 n h hh := by intro heq; have := congrArg Fin.val heq; dsimp [svAddr, svS0] at this; omega
          have h4 : svAddr n h t ≠ svS1 n h := by intro heq; have := congrArg Fin.val heq; dsimp [svAddr, svS1] at this; omega
          simp [swapBits, h1, h2, h3, h4]
        · rfl
      have hfail : ¬(∀ u : Fin (n + (4 * h + 3)), u ≠ svS0 n h hh → u ≠ svS1 n h → u ≠ svDummy n h → u ≠ svOut n h → y u = σ2 z u) := by
        intro hall'
        have h1 := hall' (svAddr n h t)
          (by intro heq; have := congrArg Fin.val heq; dsimp [svAddr, svS0] at this; omega)
          (by intro heq; have := congrArg Fin.val heq; dsimp [svAddr, svS1] at this; omega)
          (by intro heq; have := congrArg Fin.val heq; dsimp [svAddr, svDummy] at this; omega)
          (by intro heq; have := congrArg Fin.val heq; dsimp [svAddr, svOut] at this; omega)
        rw [hσ_addr] at h1
        exact ht h1
      simp [hfail]
    · simp [hza]
  rw [Finset.sum_eq_single z_addr (fun z _ hz => hsum_single z hz) (by simp)]
  rw [hmul_cl z_addr, hz_step1 z_addr]
  have hza : ∀ u : Fin (n + (4 * h + 3)), u.val < n ∨ n + 2 * h ≤ u.val → z_addr u = x0 u := by
    intro u hu; dsimp only [z_addr]; simp [show ¬(n ≤ u.val ∧ u.val < n + 2 * h) by omega]
  rw [if_pos hza]
  obtain ⟨hdm, hout, _⟩ := hσ2_of_agree z_addr hza
  change (Matrix.diagonal (fun q : Basis (n + (4 * h + 3)) => if q (svOut n h) then (1 : ℂ) else 0) *
    circuitMatrix (svStep3 n h hh)) y (σ2 z_addr) * ((2 : ℂ) ^ h)⁻¹ = _
  rw [svStep3_accept_entry n h hh y (σ2 z_addr) hdm hout]
  have haddr_z : svAddrVal n h z_addr = svAddrVal n h y := by
    unfold svAddrVal basisToFinVal
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [z_addr, svAddr]
    have ht : n ≤ n + t.val ∧ n + t.val < n + 2 * h := by omega
    simp only [dif_pos ht]
    rfl
  have hlad0_z : ∀ r : Fin (2 * h - 1), z_addr (svLad n h r) = false := fun r =>
    (hza (svLad n h r) (by right; dsimp [svLad]; omega)).trans (hx0_anc _ (by dsimp [svLad]; omega))
  rw [hact2 z_addr hlad0_z]
  simp only [haddr_z]
  by_cases hlt : svAddrVal n h y < edges.length
  · have hmem : 0 ≤ svAddrVal n h y ∧ svAddrVal n h y < 0 + edges.length := by omega
    simp only [hlt, hmem, ↓reduceDIte, Nat.sub_zero]
    set e := edges[svAddrVal n h y]'hlt
    have hene : e.1 ≠ e.2 := hne e (List.getElem_mem hlt)
    have hpu_ne_pv : svProof n h e.1 ≠ svProof n h e.2 := fun heq =>
      hene (Fin.ext (by simpa [svProof] using congrArg Fin.val heq))
    have hpu_ne_s0 : svProof n h e.1 ≠ svS0 n h hh := by intro heq; have := congrArg Fin.val heq; dsimp [svProof, svS0] at this; omega
    have hpu_ne_s1 : svProof n h e.1 ≠ svS1 n h := by intro heq; have := congrArg Fin.val heq; dsimp [svProof, svS1] at this; omega
    have hpv_ne_s0 : svProof n h e.2 ≠ svS0 n h hh := by intro heq; have := congrArg Fin.val heq; dsimp [svProof, svS0] at this; omega
    have hpv_ne_s1 : svProof n h e.2 ≠ svS1 n h := by intro heq; have := congrArg Fin.val heq; dsimp [svProof, svS1] at this; omega
    have hs0_ne_s1 : svS0 n h hh ≠ svS1 n h := by intro heq; have := congrArg Fin.val heq; dsimp [svS0, svS1] at this; omega
    let w2 := swapBits (svProof n h e.2) (svS1 n h) (swapBits (svProof n h e.1) (svS0 n h hh) z_addr)
    have hw2_s0 : w2 (svS0 n h hh) = p e.1 := by
      simp only [w2, swapBits, hpv_ne_s0.symm, hs0_ne_s1, hpu_ne_s0.symm, ↓reduceIte]
      exact (hza (svProof n h e.1) (by left; exact e.1.isLt)).trans (hx0_proof e.1)
    have hw2_s1 : w2 (svS1 n h) = p e.2 := by
      simp only [w2, swapBits, hpv_ne_s1.symm, hpu_ne_pv.symm, hpv_ne_s0, ↓reduceIte]
      exact (hza (svProof n h e.2) (by left; exact e.2.isLt)).trans (hx0_proof e.2)
    have hw2_pu : w2 (svProof n h e.1) = false := by
      simp only [w2, swapBits, hpu_ne_pv, hpu_ne_s1, ↓reduceIte]
      exact (hza (svS0 n h hh) (by right; dsimp [svS0]; omega)).trans (hx0_anc _ (by dsimp [svS0]; omega))
    have hw2_pv : w2 (svProof n h e.2) = false := by
      simp only [w2, swapBits, ↓reduceIte, hpu_ne_s1.symm, hs0_ne_s1.symm]
      exact (hza (svS1 n h) (by right; dsimp [svS1]; omega)).trans (hx0_anc _ (by dsimp [svS1]; omega))
    have hw2_other : ∀ u : Fin (n + (4 * h + 3)), u ≠ svS0 n h hh → u ≠ svS1 n h → u ≠ svDummy n h → u ≠ svOut n h →
        w2 u =
          if hu : u.val < n then
            if u = svProof n h e.1 ∨ u = svProof n h e.2 then false else p ⟨u.val, hu⟩
          else if n ≤ u.val ∧ u.val < n + 2 * h then y u
          else false := by
      intro u hus0 hus1 hudm huo
      by_cases hu : u.val < n
      · simp only [hu, ↓reduceDIte]
        by_cases hu1 : u = svProof n h e.1
        · subst hu1; simp [hw2_pu]
        · by_cases hu2 : u = svProof n h e.2
          · subst hu2; simp [hw2_pv]
          · simp only [hu1, hu2, or_self, ↓reduceIte]
            simp only [w2, swapBits, hu1, hu2, hus0, hus1, ↓reduceIte]
            rw [hza u (by left; exact hu)]
            exact hx0_proof ⟨u.val, hu⟩
      · simp only [hu, ↓reduceDIte]
        have hu1 : u ≠ svProof n h e.1 := fun heq => hu (by rw [heq]; exact e.1.isLt)
        have hu2 : u ≠ svProof n h e.2 := fun heq => hu (by rw [heq]; exact e.2.isLt)
        simp only [w2, swapBits, hu1, hu2, hus0, hus1, ↓reduceIte]
        by_cases ha : n ≤ u.val ∧ u.val < n + 2 * h
        · simp [z_addr, ha]
        · simp only [ha, ↓reduceIte]
          exact (hza u (by omega)).trans (hx0_anc u (by omega))
    have hcond_iff :
        ((∀ u : Fin (n + (4 * h + 3)), u ≠ svS0 n h hh → u ≠ svS1 n h → u ≠ svDummy n h → u ≠ svOut n h → y u = w2 u) ∧
         w2 (svS0 n h hh) ≠ w2 (svS1 n h) ∧
         y (svS0 n h hh) = true ∧ y (svS1 n h) = true ∧ y (svOut n h) = true) ↔
        ((∀ k : Fin n, k ≠ e.1 → k ≠ e.2 → y (svProof n h k) = p k) ∧
         y (svProof n h e.1) = false ∧ y (svProof n h e.2) = false ∧
         (∀ r : Fin (2 * h - 1), y (svLad n h r) = false) ∧
         p e.1 ≠ p e.2 ∧
         y (svS0 n h hh) = true ∧ y (svS1 n h) = true ∧ y (svOut n h) = true) := by
      rw [hw2_s0, hw2_s1]
      constructor
      · rintro ⟨hall, hne', hs0t, hs1t, houtt⟩
        refine ⟨?_, ?_, ?_, ?_, hne', hs0t, hs1t, houtt⟩
        · intro k hke1 hke2
          have hks0 : svProof n h k ≠ svS0 n h hh := by
            intro heq; have := congrArg Fin.val heq; dsimp [svProof, svS0] at this; omega
          have hks1 : svProof n h k ≠ svS1 n h := by
            intro heq; have := congrArg Fin.val heq; dsimp [svProof, svS1] at this; omega
          have hkdm : svProof n h k ≠ svDummy n h := by
            intro heq; have := congrArg Fin.val heq; dsimp [svProof, svDummy] at this; omega
          have hko : svProof n h k ≠ svOut n h := by
            intro heq; have := congrArg Fin.val heq; dsimp [svProof, svOut] at this; omega
          have h1 := hall (svProof n h k) hks0 hks1 hkdm hko
          rw [hw2_other (svProof n h k) hks0 hks1 hkdm hko] at h1
          have h1a : svProof n h k ≠ svProof n h e.1 := fun heq =>
            hke1 (Fin.ext (by simpa [svProof] using congrArg Fin.val heq))
          have h1b : svProof n h k ≠ svProof n h e.2 := fun heq =>
            hke2 (Fin.ext (by simpa [svProof] using congrArg Fin.val heq))
          rw [dif_pos (show (svProof n h k).val < n from k.isLt), if_neg (by tauto)] at h1
          exact h1
        · have h1 := hall (svProof n h e.1) hpu_ne_s0 hpu_ne_s1
            (by intro heq; have := congrArg Fin.val heq; dsimp [svProof, svDummy] at this; omega)
            (by intro heq; have := congrArg Fin.val heq; dsimp [svProof, svOut] at this; omega)
          rwa [hw2_pu] at h1
        · have h1 := hall (svProof n h e.2) hpv_ne_s0 hpv_ne_s1
            (by intro heq; have := congrArg Fin.val heq; dsimp [svProof, svDummy] at this; omega)
            (by intro heq; have := congrArg Fin.val heq; dsimp [svProof, svOut] at this; omega)
          rwa [hw2_pv] at h1
        · intro r
          have hrs0 : svLad n h r ≠ svS0 n h hh := by
            intro heq; have := congrArg Fin.val heq; dsimp [svLad, svS0] at this; omega
          have hrs1 : svLad n h r ≠ svS1 n h := by
            intro heq; have := congrArg Fin.val heq; dsimp [svLad, svS1] at this; omega
          have hrdm : svLad n h r ≠ svDummy n h := by
            intro heq; have := congrArg Fin.val heq; dsimp [svLad, svDummy] at this; omega
          have hro : svLad n h r ≠ svOut n h := by
            intro heq; have := congrArg Fin.val heq; dsimp [svLad, svOut] at this; omega
          have h1 := hall (svLad n h r) hrs0 hrs1 hrdm hro
          rw [hw2_other (svLad n h r) hrs0 hrs1 hrdm hro] at h1
          have h1a : ¬((svLad n h r).val < n) := by dsimp [svLad]; omega
          have h1b : ¬(n ≤ (svLad n h r).val ∧ (svLad n h r).val < n + 2 * h) := by dsimp [svLad]; omega
          rw [dif_neg h1a, if_neg h1b] at h1
          exact h1
      · rintro ⟨hpk, hpe1, hpe2, hlad, hne', hs0t, hs1t, houtt⟩
        refine ⟨?_, hne', hs0t, hs1t, houtt⟩
        intro u hus0 hus1 hudm huo
        rw [hw2_other u hus0 hus1 hudm huo]
        by_cases hu : u.val < n
        · simp only [hu, ↓reduceDIte]
          by_cases hu1 : u = svProof n h e.1
          · subst hu1; simp [hpe1]
          · by_cases hu2 : u = svProof n h e.2
            · subst hu2; simp [hpe2]
            · simp only [hu1, hu2, or_self, ↓reduceIte]
              have hk1 : (⟨u.val, hu⟩ : Fin n) ≠ e.1 := fun heq =>
                hu1 (Fin.ext (by simpa [svProof] using congrArg Fin.val heq))
              have hk2 : (⟨u.val, hu⟩ : Fin n) ≠ e.2 := fun heq =>
                hu2 (Fin.ext (by simpa [svProof] using congrArg Fin.val heq))
              have hyu : y u = y (svProof n h ⟨u.val, hu⟩) := congrArg y (Fin.ext rfl)
              rw [hyu]; exact hpk ⟨u.val, hu⟩ hk1 hk2
        · simp only [hu, ↓reduceDIte]
          by_cases ha : n ≤ u.val ∧ u.val < n + 2 * h
          · simp [ha]
          · simp only [ha, ↓reduceIte]
            have hne_s0 : u.val ≠ n + 4 * h - 1 := fun heq => hus0 (Fin.ext heq)
            have hne_s1 : u.val ≠ n + 4 * h := fun heq => hus1 (Fin.ext heq)
            have hne_d : u.val ≠ n + 4 * h + 1 := fun heq => hudm (Fin.ext heq)
            have hne_o : u.val ≠ n + 4 * h + 2 := fun heq => huo (Fin.ext heq)
            have hru : n + 2 * h ≤ u.val ∧ u.val < n + 4 * h - 1 := by omega
            have hueq : u = svLad n h ⟨u.val - (n + 2 * h), by omega⟩ := Fin.ext (by dsimp [svLad]; omega)
            rw [hueq]; exact hlad ⟨u.val - (n + 2 * h), by omega⟩
    change (if (∀ u : Fin (n + (4 * h + 3)), u ≠ svS0 n h hh → u ≠ svS1 n h → u ≠ svDummy n h → u ≠ svOut n h → y u = w2 u) ∧
        w2 (svS0 n h hh) ≠ w2 (svS1 n h) ∧
        y (svS0 n h hh) = true ∧ y (svS1 n h) = true ∧ y (svOut n h) = true then
      if w2 (svS0 n h hh) then -(1 / 2 : ℂ) else (1 / 2 : ℂ) else 0) * ((2 : ℂ) ^ h)⁻¹ =
      if (∀ k : Fin n, k ≠ e.1 → k ≠ e.2 → y (svProof n h k) = p k) ∧
        y (svProof n h e.1) = false ∧ y (svProof n h e.2) = false ∧
        (∀ r : Fin (2 * h - 1), y (svLad n h r) = false) ∧
        p e.1 ≠ p e.2 ∧
        y (svS0 n h hh) = true ∧ y (svS1 n h) = true ∧ y (svOut n h) = true then
      ((2 : ℂ) ^ h)⁻¹ * (if p e.1 then -(1 / 2 : ℂ) else (1 / 2 : ℂ)) else 0
    by_cases hc : (∀ k : Fin n, k ≠ e.1 → k ≠ e.2 → y (svProof n h k) = p k) ∧
        y (svProof n h e.1) = false ∧ y (svProof n h e.2) = false ∧
        (∀ r : Fin (2 * h - 1), y (svLad n h r) = false) ∧
        p e.1 ≠ p e.2 ∧
        y (svS0 n h hh) = true ∧ y (svS1 n h) = true ∧ y (svOut n h) = true
    · rw [if_pos (hcond_iff.mpr hc), if_pos hc, hw2_s0, mul_comm]
    · rw [if_neg (fun h' => hc (hcond_iff.mp h')), if_neg hc, zero_mul]
  · have hnot : ¬(0 ≤ svAddrVal n h y ∧ svAddrVal n h y < 0 + edges.length) := by omega
    simp only [hlt, hnot, ↓reduceDIte]
    have hz_s0 : z_addr (svS0 n h hh) = false :=
      (hza (svS0 n h hh) (by right; dsimp [svS0]; omega)).trans (hx0_anc _ (by dsimp [svS0]; omega))
    have hz_s1 : z_addr (svS1 n h) = false :=
      (hza (svS1 n h) (by right; dsimp [svS1]; omega)).trans (hx0_anc _ (by dsimp [svS1]; omega))
    simp [hz_s0, hz_s1]

/-- **Main Exact Operator Identity for `singletVerifierG2`**:
    `V.acceptanceOperator = ((4 ^ h : ℂ)⁻¹) • ∑ e ∈ edges, (singletProj n e.1 e.2).submatrix basisToFin basisToFin`. -/
theorem singletVerifierG2_acceptanceOperator (n : ℕ) (edges : List (Fin n × Fin n))
    (h : ℕ) (hh : 1 ≤ h) (hlen : edges.length ≤ 4 ^ h)
    (hne : ∀ e ∈ edges, e.1 ≠ e.2) :
    (singletVerifierG2 n edges h hh).acceptanceOperator =
      ((4 ^ h : ℂ)⁻¹) •
        (edges.map fun e => (singletProj n e.1 e.2).submatrix basisToFin basisToFin).sum := by
  let V := singletVerifierG2 n edges h hh
  rw [acceptanceOperator_eq_conjTranspose_mul V]
  apply Matrix.ext
  intro (p' : Basis n) (p : Basis n)
  change ((acceptFactor V)ᴴ * acceptFactor V) p' p =
    (((4 ^ h : ℂ)⁻¹) • (edges.map fun e => (singletProj n e.1 e.2).submatrix basisToFin basisToFin).sum) p' p
  have hmul : ((acceptFactor V)ᴴ * acceptFactor V) p' p =
      ∑ y : Basis (n + (4 * h + 3)), star (acceptFactor V y p') * acceptFactor V y p := by
    change ∑ y : V.Wire, (acceptFactor V)ᴴ p' y * acceptFactor V y p = _
    rfl
  rw [hmul, Matrix.smul_apply, smul_eq_mul]
  have hsum_mat :
      ((edges.map fun e => (singletProj n e.1 e.2).submatrix basisToFin basisToFin).sum) p' p =
      ∑ idx : Fin edges.length, (singletProj n (edges[idx.val]).1 (edges[idx.val]).2) (basisToFin p') (basisToFin p) := by
    have h1 : ∀ (L : List (Matrix (Basis n) (Basis n) ℂ)),
        L.sum p' p = ∑ idx : Fin L.length, (L[idx.val]) p' p := by
      intro L
      induction L with
      | nil => simp
      | cons a rest ih =>
        rw [List.sum_cons, Matrix.add_apply, ih]
        have hsucc := Fin.sum_univ_succ (fun idx : Fin (rest.length + 1) => (a :: rest)[idx.val] p' p)
        exact hsucc.symm
    rw [h1]
    rw [Finset.sum_equiv (Fin.castOrderIso (List.length_map _)).toEquiv]
    · intro i; simp
    · intro i _; simp [Matrix.submatrix_apply]
  rw [hsum_mat]
  let yOf (idx : Fin edges.length) (d : Bool) : Basis (n + (4 * h + 3)) := fun u =>
    if hu : u.val < n then
      if (⟨u.val, hu⟩ : Fin n) = edges[idx.val].1 ∨ (⟨u.val, hu⟩ : Fin n) = edges[idx.val].2 then false
      else p ⟨u.val, hu⟩
    else if ha : n ≤ u.val ∧ u.val < n + 2 * h then
      idx.val.testBit (u.val - n)
    else if u = svS0 n h hh ∨ u = svS1 n h ∨ u = svOut n h then true
    else if u = svDummy n h then d
    else false
  have hyOf_addr : ∀ idx d, svAddrVal n h (yOf idx d) = idx.val := by
    intro idx d
    apply Nat.eq_of_testBit_eq; intro k
    rw [svAddrVal_testBit]
    by_cases hk : k < 2 * h
    · simp only [hk, ↓reduceDIte, yOf, svAddr]
      have h1 : ¬(n + k < n) := by omega
      have h2 : n ≤ n + k ∧ n + k < n + 2 * h := by omega
      simp [h1, h2]
    · simp only [hk, ↓reduceDIte]
      have hpow : 4 ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
      have hkge : 2 * h ≤ k := by omega
      have hlt : idx.val < 2 ^ k :=
        lt_of_lt_of_le (lt_of_lt_of_le idx.isLt (hpow ▸ hlen)) (Nat.pow_le_pow_right (by omega) hkge)
      exact (Nat.testBit_eq_false_of_lt hlt).symm
  have hyOf_dummy : ∀ idx d, yOf idx d (svDummy n h) = d := by
    intro idx d
    dsimp only [yOf]
    have h1 : ¬((svDummy n h).val < n) := by dsimp [svDummy]; omega
    have h2 : ¬(n ≤ (svDummy n h).val ∧ (svDummy n h).val < n + 2 * h) := by dsimp [svDummy]; omega
    have h3 : svDummy n h ≠ svS0 n h hh := by intro heq; have := congrArg Fin.val heq; dsimp [svDummy, svS0] at this; omega
    have h4 : svDummy n h ≠ svS1 n h := by intro heq; have := congrArg Fin.val heq; dsimp [svDummy, svS1] at this; omega
    have h5 : svDummy n h ≠ svOut n h := by intro heq; have := congrArg Fin.val heq; dsimp [svDummy, svOut] at this; omega
    rw [dif_neg h1, dif_neg h2, if_neg (by tauto), if_pos rfl]
  have hyOf_inj : Function.Injective (fun q : Fin edges.length × Bool => yOf q.1 q.2) := by
    rintro ⟨i1, d1⟩ ⟨i2, d2⟩ heq
    have hi : i1 = i2 := Fin.ext (by
      have := congrArg (svAddrVal n h) heq
      dsimp only at this
      rwa [hyOf_addr, hyOf_addr] at this)
    have hd : d1 = d2 := by
      have := congrArg (fun f => f (svDummy n h)) heq
      dsimp only at this
      rwa [hyOf_dummy, hyOf_dummy] at this
    exact Prod.ext hi hd
  -- Every `y` with nonzero summand equals `yOf idx d` for some `(idx, d)`!
  have hsupp : ∀ y : Basis (n + (4 * h + 3)),
      (∀ q : Fin edges.length × Bool, y ≠ yOf q.1 q.2) →
      star (acceptFactor V y p') * acceptFactor V y p = 0 := by
    intro y hnot
    rw [singletVerifierG2_acceptFactor_apply n edges h hh hlen hne y p]
    by_cases hlt : svAddrVal n h y < edges.length
    · rw [dif_pos hlt]
      set ey := edges[svAddrVal n h y]'hlt
      by_cases hc : (∀ k : Fin n, k ≠ ey.1 → k ≠ ey.2 → y (svProof n h k) = p k) ∧
          y (svProof n h ey.1) = false ∧ y (svProof n h ey.2) = false ∧
          (∀ r : Fin (2 * h - 1), y (svLad n h r) = false) ∧
          p ey.1 ≠ p ey.2 ∧
          y (svS0 n h hh) = true ∧ y (svS1 n h) = true ∧ y (svOut n h) = true
      · exfalso
        let idx : Fin edges.length := ⟨svAddrVal n h y, hlt⟩
        let d : Bool := y (svDummy n h)
        apply hnot (idx, d)
        funext u
        dsimp only [yOf, idx, d]
        by_cases hu : u.val < n
        · rw [dif_pos hu]
          by_cases h1 : (⟨u.val, hu⟩ : Fin n) = ey.1
          · rw [if_pos (Or.inl h1)]
            have hueq : u = svProof n h ey.1 := Fin.ext (by rw [← h1]; rfl)
            rw [hueq]; exact hc.2.1
          · by_cases h2 : (⟨u.val, hu⟩ : Fin n) = ey.2
            · rw [if_pos (Or.inr h2)]
              have hueq : u = svProof n h ey.2 := Fin.ext (by rw [← h2]; rfl)
              rw [hueq]; exact hc.2.2.1
            · rw [if_neg (by tauto)]
              have hueq : y u = y (svProof n h ⟨u.val, hu⟩) := congrArg y (Fin.ext rfl)
              rw [hueq]; exact hc.1 ⟨u.val, hu⟩ h1 h2
        · rw [dif_neg hu]
          by_cases ha : n ≤ u.val ∧ u.val < n + 2 * h
          · rw [dif_pos ha]
            have htb := svAddrVal_testBit n h y (u.val - n)
            simp only [show u.val - n < 2 * h by omega, ↓reduceDIte] at htb
            rw [htb]; congr 1; apply Fin.ext; dsimp [svAddr]; omega
          · rw [dif_neg ha]
            by_cases hs0 : u = svS0 n h hh
            · rw [if_pos (Or.inl hs0), hs0]; exact hc.2.2.2.2.2.1
            · by_cases hs1 : u = svS1 n h
              · rw [if_pos (Or.inr (Or.inl hs1)), hs1]; exact hc.2.2.2.2.2.2.1
              · by_cases ho : u = svOut n h
                · rw [if_pos (Or.inr (Or.inr ho)), ho]; exact hc.2.2.2.2.2.2.2
                · rw [if_neg (by tauto)]
                  by_cases hd : u = svDummy n h
                  · rw [if_pos hd, hd]
                  · rw [if_neg hd]
                    have hne_s0 : u.val ≠ n + 4 * h - 1 := fun heq => hs0 (Fin.ext heq)
                    have hne_s1 : u.val ≠ n + 4 * h := fun heq => hs1 (Fin.ext heq)
                    have hne_d : u.val ≠ n + 4 * h + 1 := fun heq => hd (Fin.ext heq)
                    have hne_o : u.val ≠ n + 4 * h + 2 := fun heq => ho (Fin.ext heq)
                    have hru : n + 2 * h ≤ u.val ∧ u.val < n + 4 * h - 1 := by omega
                    have hueq : u = svLad n h ⟨u.val - (n + 2 * h), by omega⟩ := Fin.ext (by dsimp [svLad]; omega)
                    rw [hueq]; exact hc.2.2.2.1 ⟨u.val - (n + 2 * h), by omega⟩
      · rw [if_neg hc, mul_zero]
    · rw [dif_neg hlt, mul_zero]
  -- Restrict sum over `y` to the image of `yOf`!
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun q : Fin edges.length × Bool => yOf q.1 q.2))]
  · rw [Finset.sum_image (fun a _ b _ h => hyOf_inj h)]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Fintype.sum_bool]
    set e := edges[idx.val]
    have hene : e.1 ≠ e.2 := hne e (List.getElem_mem idx.isLt)
    -- Compute `acceptFactor V (yOf idx d) q` for ANY `q ∈ {p', p}` and `d ∈ Bool`!
    have hval : ∀ (q : Basis n) (d : Bool),
        acceptFactor V (yOf idx d) q =
          if (∀ k : Fin n, k ≠ e.1 → k ≠ e.2 → p k = q k) ∧ q e.1 ≠ q e.2 then
            ((2 : ℂ) ^ h)⁻¹ * (if q e.1 then -(1 / 2 : ℂ) else (1 / 2 : ℂ))
          else 0 := by
      intro q d
      rw [singletVerifierG2_acceptFactor_apply n edges h hh hlen hne (yOf idx d) q]
      simp only [hyOf_addr, idx.isLt, ↓reduceDIte]
      have hy_pe1 : yOf idx d (svProof n h e.1) = false := by
        dsimp only [yOf, svProof]; rw [dif_pos e.1.isLt, if_pos (Or.inl (Fin.ext rfl))]
      have hy_pe2 : yOf idx d (svProof n h e.2) = false := by
        dsimp only [yOf, svProof]; rw [dif_pos e.2.isLt, if_pos (Or.inr (Fin.ext rfl))]
      have hy_pk : ∀ k : Fin n, k ≠ e.1 → k ≠ e.2 → yOf idx d (svProof n h k) = p k := fun k h1 h2 => by
        dsimp only [yOf, svProof]; rw [dif_pos k.isLt]
        have hf : ¬((⟨k.val, k.isLt⟩ : Fin n) = edges[idx.val].1 ∨ (⟨k.val, k.isLt⟩ : Fin n) = edges[idx.val].2) := by
          rintro (heq | heq)
          · exact h1 heq
          · exact h2 heq
        rw [if_neg hf]
      have hy_lad : ∀ r : Fin (2 * h - 1), yOf idx d (svLad n h r) = false := fun r => by
        dsimp only [yOf]
        have h1 : ¬((svLad n h r).val < n) := by dsimp [svLad]; omega
        have h2 : ¬(n ≤ (svLad n h r).val ∧ (svLad n h r).val < n + 2 * h) := by dsimp [svLad]; omega
        have h3 : svLad n h r ≠ svS0 n h hh := by intro heq; have := congrArg Fin.val heq; dsimp [svLad, svS0] at this; omega
        have h4 : svLad n h r ≠ svS1 n h := by intro heq; have := congrArg Fin.val heq; dsimp [svLad, svS1] at this; omega
        have h5 : svLad n h r ≠ svOut n h := by intro heq; have := congrArg Fin.val heq; dsimp [svLad, svOut] at this; omega
        have h6 : svLad n h r ≠ svDummy n h := by intro heq; have := congrArg Fin.val heq; dsimp [svLad, svDummy] at this; omega
        rw [dif_neg h1, dif_neg h2, if_neg (by tauto), if_neg h6]
      have hy_s0 : yOf idx d (svS0 n h hh) = true := by
        dsimp only [yOf]
        rw [dif_neg (by dsimp [svS0]; omega), dif_neg (by dsimp [svS0]; omega), if_pos (Or.inl rfl)]
      have hy_s1 : yOf idx d (svS1 n h) = true := by
        dsimp only [yOf]
        rw [dif_neg (by dsimp [svS1]; omega), dif_neg (by dsimp [svS1]; omega), if_pos (Or.inr (Or.inl rfl))]
      have hy_out : yOf idx d (svOut n h) = true := by
        dsimp only [yOf]
        rw [dif_neg (by dsimp [svOut]; omega), dif_neg (by dsimp [svOut]; omega), if_pos (Or.inr (Or.inr rfl))]
      change (if (∀ k : Fin n, k ≠ e.1 → k ≠ e.2 → yOf idx d (svProof n h k) = q k) ∧
            yOf idx d (svProof n h e.1) = false ∧ yOf idx d (svProof n h e.2) = false ∧
            (∀ r : Fin (2 * h - 1), yOf idx d (svLad n h r) = false) ∧
            q e.1 ≠ q e.2 ∧
            yOf idx d (svS0 n h hh) = true ∧ yOf idx d (svS1 n h) = true ∧ yOf idx d (svOut n h) = true then
          ((2 : ℂ) ^ h)⁻¹ * (if q e.1 then -(1 / 2 : ℂ) else (1 / 2 : ℂ)) else 0) = _
      have hiff : ((∀ k : Fin n, k ≠ e.1 → k ≠ e.2 → yOf idx d (svProof n h k) = q k) ∧
            yOf idx d (svProof n h e.1) = false ∧ yOf idx d (svProof n h e.2) = false ∧
            (∀ r : Fin (2 * h - 1), yOf idx d (svLad n h r) = false) ∧
            q e.1 ≠ q e.2 ∧
            yOf idx d (svS0 n h hh) = true ∧ yOf idx d (svS1 n h) = true ∧ yOf idx d (svOut n h) = true) ↔
          ((∀ k : Fin n, k ≠ e.1 → k ≠ e.2 → p k = q k) ∧ q e.1 ≠ q e.2) := by
        constructor
        · rintro ⟨h1, _, _, _, h2, _, _, _⟩
          exact ⟨fun k hk1 hk2 => by rw [← hy_pk k hk1 hk2]; exact h1 k hk1 hk2, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun k hk1 hk2 => by rw [hy_pk k hk1 hk2]; exact h1 k hk1 hk2,
            hy_pe1, hy_pe2, hy_lad, h2, hy_s0, hy_s1, hy_out⟩
      by_cases hc : (∀ k : Fin n, k ≠ e.1 → k ≠ e.2 → p k = q k) ∧ q e.1 ≠ q e.2
      · rw [if_pos (hiff.mpr hc), if_pos hc]
      · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
    have h1t := hval p' true
    have h1f := hval p' false
    have h2t := hval p true
    have h2f := hval p false
    rw [singletProj_submatrix_apply hene p' p]
    have h4pow : ((2 : ℂ) ^ h)⁻¹ * ((2 : ℂ) ^ h)⁻¹ = ((4 ^ h : ℂ)⁻¹) := by
      rw [← mul_inv, ← mul_pow]
      norm_num
    have hstar2 : star (((2 : ℂ) ^ h)⁻¹) = ((2 : ℂ) ^ h)⁻¹ := by
      simp [RCLike.star_def]
    by_cases hcond : (∀ k : Fin n, k ≠ e.1 → k ≠ e.2 → p' k = p k) ∧ p' e.1 ≠ p' e.2 ∧ p e.1 ≠ p e.2
    · rw [if_pos hcond]
      obtain ⟨hrest, hp'ne, hpne⟩ := hcond
      have hrest' : ∀ k : Fin n, k ≠ e.1 → k ≠ e.2 → p k = p' k := fun k h1 h2 => (hrest k h1 h2).symm
      have hrefl : ∀ k : Fin n, k ≠ e.1 → k ≠ e.2 → p k = p k := fun _ _ _ => rfl
      rw [if_pos ⟨hrest', hp'ne⟩] at h1t h1f
      rw [if_pos ⟨hrefl, hpne⟩] at h2t h2f
      rw [h1t, h1f, h2t, h2f, star_mul', hstar2]
      cases h1 : p' e.1 <;> cases h2 : p e.1 <;> simp [RCLike.star_def] <;> rw [← h4pow] <;> ring
    · rw [if_neg hcond, mul_zero]
      have hfail : ¬((∀ k : Fin n, k ≠ e.1 → k ≠ e.2 → p k = p' k) ∧ p' e.1 ≠ p' e.2) ∨
          ¬((∀ k : Fin n, k ≠ e.1 → k ≠ e.2 → p k = p k) ∧ p e.1 ≠ p e.2) := by
        by_contra hall; push_neg at hall
        exact hcond ⟨fun k h1 h2 => (hall.1.1 k h1 h2).symm, hall.1.2, hall.2.2⟩
      rcases hfail with hf | hf
      · rw [if_neg hf] at h1t h1f; rw [h1t, h1f]; simp
      · rw [if_neg hf] at h2t h2f; rw [h2t, h2f]; simp
  · intro y _ hy
    apply hsupp y
    intro q heq
    exact hy (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, heq.symm⟩)

/-! ### Spectral Attainment for Hermitian Matrices & `singletVerifierG2` Completeness/Soundness -/

/-- Convert between `normSq` on `Fin (2^n)` and `∑ p : Basis n, ‖ψ p‖ ^ 2`. -/
lemma normSq_submatrix_basisToFin {n : ℕ} (ψ : Basis n → ℂ) :
    normSq (ψ ∘ basisToFin.symm) = ∑ p : Basis n, ‖ψ p‖ ^ 2 := by
  unfold normSq
  exact Fintype.sum_equiv basisToFin.symm _ (fun p => ‖ψ p‖ ^ 2)
    (fun s => by simp [Complex.normSq_eq_norm_sq])

lemma rayleigh_submatrix_basisToFin {n : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ : Basis n → ℂ) :
    rayleigh A (ψ ∘ basisToFin.symm) =
      (star ψ ⬝ᵥ (A.submatrix basisToFin basisToFin *ᵥ ψ)).re := by
  unfold rayleigh
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.submatrix_apply]
  refine Fintype.sum_equiv basisToFin.symm _ _ fun s => ?_
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  congr 1
  refine Fintype.sum_equiv basisToFin.symm _ _ fun t => ?_
  simp only [Function.comp_apply, Equiv.apply_symm_apply]

/-- Every Hermitian matrix on `Fin d` (`d > 0`) attains its `maxEigenvalue` on some unit vector! -/
lemma hermitian_maxEigenvalue_attained {d : ℕ} (hd : 0 < d)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    ∃ v : Fin d → ℂ, normSq v = 1 ∧ rayleigh A v = maxEigenvalue A := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d)) hA.eigenvalues Finset.univ_nonempty
  let v₀ : Fin d → ℂ := fun x => (hA.eigenvectorBasis i₀ : EuclideanSpace ℂ (Fin d)) x
  have hv₀_norm : normSq v₀ = 1 := by
    unfold normSq
    have h1 := hermitian_eigenvector_norm_sq hA i₀
    simpa [Complex.normSq_eq_norm_sq] using h1
  have hv₀_ray : rayleigh A v₀ = hA.eigenvalues i₀ := by
    unfold rayleigh
    rw [hermitian_eigenvector_rayleigh hA i₀, Complex.ofReal_re]
  have hbound : ∀ v : Fin d → ℂ, normSq v = 1 → rayleigh A v ≤ hA.eigenvalues i₀ := by
    intro v hv_norm
    let ρ : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun x y => v x * star (v y)
    have hρ_psd : ρ.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun w => ?_⟩
      · ext x y; simp [ρ, Matrix.conjTranspose_apply, mul_comm]
      · have hval : star w ⬝ᵥ (ρ *ᵥ w) =
            star (∑ y : Fin d, star (v y) * w y) * (∑ x : Fin d, star (v x) * w x) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ρ, Matrix.of_apply, star_sum,
            star_mul', star_star]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hval, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.le_def]
        exact ⟨by rw [Complex.zero_re, Complex.ofReal_re]; exact sq_nonneg _,
               by rw [Complex.zero_im, Complex.ofReal_im]⟩
    have hρ_tr : ρ.trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, ρ, Matrix.of_apply]
      have hsum : ∑ x : Fin d, v x * star (v x) = ((normSq v : ℝ) : ℂ) := by
        unfold normSq; rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.star_def, Complex.mul_conj]
      rw [hsum, hv_norm, Complex.ofReal_one]
    have htr_ray : (A * ρ).trace.re = rayleigh A v := by
      unfold rayleigh
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ρ, Matrix.of_apply,
        dotProduct, Matrix.mulVec, Pi.star_apply]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    obtain ⟨w, hw_nn, hw_sum, hprob⟩ := hermitian_trace_mul_psd hA hρ_psd
    rw [hρ_tr, Complex.one_re] at hw_sum
    rw [← htr_ray, hprob]
    calc ∑ i : Fin d, w i * hA.eigenvalues i
        ≤ ∑ i : Fin d, w i * hA.eigenvalues i₀ :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi₀ i (Finset.mem_univ i)) (hw_nn i)
      _ = (∑ i : Fin d, w i) * hA.eigenvalues i₀ := (Finset.sum_mul _ _ _).symm
      _ = hA.eigenvalues i₀ := by rw [hw_sum, one_mul]
  refine ⟨v₀, hv₀_norm, ?_⟩
  rw [hv₀_ray]
  unfold maxEigenvalue
  apply le_antisymm
  · exact le_csSup ⟨hA.eigenvalues i₀, fun r ⟨v, hv, hr⟩ => hr ▸ hbound v hv⟩ ⟨v₀, hv₀_norm, hv₀_ray⟩
  · exact csSup_le ⟨hA.eigenvalues i₀, v₀, hv₀_norm, hv₀_ray⟩ fun r ⟨v, hv, hr⟩ => hr ▸ hbound v hv

/-- Convert `rawEdges sites : List (ℕ × ℕ)` into typed `List (Fin sites.length × Fin sites.length)`. -/
def rawEdgeFins (sites : List (ℕ × ℕ)) : List (Fin sites.length × Fin sites.length) :=
  (rawEdges sites).attach.map fun ⟨e, he⟩ =>
    have hlt := mem_rawEdges_iff.mp he
    (⟨e.1, hlt.1⟩, ⟨e.2, hlt.2.1⟩)

lemma rawEdgeFins_length (sites : List (ℕ × ℕ)) :
    (rawEdgeFins sites).length = (rawEdges sites).length := by
  simp [rawEdgeFins]

lemma rawEdgeFins_ne (sites : List (ℕ × ℕ)) :
    ∀ e ∈ rawEdgeFins sites, e.1 ≠ e.2 := by
  intro e he
  unfold rawEdgeFins at he
  rcases List.mem_map.mp he with ⟨⟨⟨a, b⟩, hab⟩, _, rfl⟩
  have hlt := mem_rawEdges_iff.mp hab
  intro h; simp [Fin.ext_iff] at h; omega

lemma rawEdgeFins_nodup (sites : List (ℕ × ℕ)) :
    (rawEdgeFins sites).Nodup := by
  unfold rawEdgeFins
  refine List.Nodup.map ?_ (List.nodup_attach.mpr (rawEdges_nodup sites))
  rintro ⟨⟨a1, b1⟩, h1⟩ ⟨⟨a2, b2⟩, h2⟩ heq
  simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
  exact Subtype.ext (Prod.ext heq.1 heq.2)

lemma rawEdgeFins_sum_eq_qmcOp (inst : RawTriInstance) (hwf : inst.WellFormed) :
    have hnum : (inst.toGraph hwf).numQubits = inst.sites.length := by
      simp [RawTriInstance.toGraph, InducedTriangularGraph.numQubits, rawSitesToPoints]
    ((rawEdgeFins inst.sites).map fun e =>
        (singletProj inst.sites.length e.1 e.2).submatrix basisToFin basisToFin).sum =
      (inst.toGraph hwf).qmcOp.submatrix
        (fun p => (basisToFin p).cast (by rw [hnum]))
        (fun p => (basisToFin p).cast (by rw [hnum])) := by
  intro hnum
  let G := inst.toGraph hwf
  have hnumG : G.numQubits = inst.sites.length := hnum
  have hlist_fin :
      ((rawEdgeFins inst.sites).map fun e =>
          (singletProj inst.sites.length e.1 e.2).submatrix basisToFin basisToFin).sum =
        ∑ e ∈ (rawEdgeFins inst.sites).toFinset,
          (singletProj inst.sites.length e.1 e.2).submatrix basisToFin basisToFin := by
    rw [List.sum_toFinset _ (rawEdgeFins_nodup inst.sites)]
  rw [hlist_fin]
  have hfinset_eq : (rawEdgeFins inst.sites).toFinset =
      G.edges.map ⟨fun p => (p.1.cast hnum, p.2.cast hnum), fun a b h => by
        simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_cast] at h
        exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)⟩ := by
    ext ⟨u, v⟩
    simp only [List.mem_toFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hmem
      unfold rawEdgeFins at hmem
      rcases List.mem_map.mp hmem with ⟨⟨⟨a, b⟩, hab⟩, _, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      rcases mem_rawEdges_iff.mp hab with ⟨ha, hb, hlt, hadj⟩
      refine ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
      rw [InducedTriangularGraph.edges, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hlt, ?_⟩
      have htri := (triAdjNat_iff_triAdj _ _ _ _).mp hadj
      simpa [G, RawTriInstance.toGraph, rawSitesToPoints] using htri
    · rintro ⟨⟨a, b⟩, hab, heq⟩
      rcases Prod.mk.inj heq with ⟨hu, hv⟩
      rw [InducedTriangularGraph.edges, Finset.mem_filter] at hab
      unfold rawEdgeFins
      have ha : a.val < inst.sites.length := by have := a.isLt; omega
      have hb : b.val < inst.sites.length := by have := b.isLt; omega
      have hmem_raw : (a.val, b.val) ∈ rawEdges inst.sites := by
        rw [mem_rawEdges_iff]
        refine ⟨ha, hb, hab.2.1, ?_⟩
        rw [triAdjNat_iff_triAdj]
        simpa [G, RawTriInstance.toGraph, rawSitesToPoints] using hab.2.2
      refine List.mem_map.mpr ⟨⟨(a.val, b.val), hmem_raw⟩, List.mem_attach _ _, ?_⟩
      exact Prod.ext (by rw [← hu]; rfl) (by rw [← hv]; rfl)
  rw [hfinset_eq, Finset.sum_map]
  ext p' p
  simp only [InducedTriangularGraph.qmcOp, Matrix.submatrix_apply, Matrix.sum_apply,
    Function.Embedding.coeFn_mk]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hcast_sp : ∀ {n1 n2 : ℕ} (hn : n1 = n2) (u v : Fin n1) (a b : Basis n2),
      singletProj n2 (u.cast hn) (v.cast hn) (basisToFin a) (basisToFin b) =
        singletProj n1 u v ((basisToFin a).cast (by rw [hn])) ((basisToFin b).cast (by rw [hn])) := by
    intro n1 n2 hn; subst hn; intro u v a b; rfl
  exact hcast_sp hnum e.1 e.2 p' p

/-- Completeness of `singletVerifierG2` for a well-formed instance. -/
lemma singletVerifierG2_acceptsSomeProof (inst : RawTriInstance) (hwf : inst.WellFormed)
    (h : ℕ) (hh : 1 ≤ h) (hlen : (rawEdgeFins inst.sites).length ≤ 4 ^ h) {c : ℝ}
    (hc : c * (4 ^ h : ℝ) ≤ maxEigenvalue (inst.toGraph hwf).qmcOp) :
    (singletVerifierG2 inst.sites.length (rawEdgeFins inst.sites) h hh).AcceptsSomeProof c := by
  let G := inst.toGraph hwf
  have hnum : G.numQubits = inst.sites.length := by
    simp [G, RawTriInstance.toGraph, InducedTriangularGraph.numQubits, rawSitesToPoints]
  obtain ⟨v, hv_norm, hv_ray⟩ := hermitian_maxEigenvalue_attained (Nat.two_pow_pos G.numQubits) G.qmcOp_isHermitian
  rw [acceptsSomeProof_iff_rayleigh]
  let ψ : Basis inst.sites.length → ℂ := fun p => v ((basisToFin p).cast (by rw [hnum]))
  have hψ_norm : ∑ p : Basis inst.sites.length, ‖ψ p‖ ^ 2 = 1 := by
    have h1 := normSq_submatrix_basisToFin ψ
    have h2 : normSq (ψ ∘ basisToFin.symm) = normSq v := by
      unfold normSq
      refine Fintype.sum_equiv (Fin.castOrderIso (by rw [hnum])).toEquiv.symm _ _ fun s => ?_
      simp [ψ]
    linarith
  refine ⟨ψ, hψ_norm, ?_⟩
  have hacc := singletVerifierG2_acceptanceOperator inst.sites.length (rawEdgeFins inst.sites) h hh hlen
        (rawEdgeFins_ne inst.sites)
  rw [rawEdgeFins_sum_eq_qmcOp inst hwf] at hacc
  change c ≤ (star ψ ⬝ᵥ
      ((show Matrix (Basis inst.sites.length) (Basis inst.sites.length) ℂ from
        (singletVerifierG2 inst.sites.length (rawEdgeFins inst.sites) h hh).acceptanceOperator) *ᵥ ψ)).re
  rw [hacc]
  have hray : (star ψ ⬝ᵥ (((((4 ^ h : ℂ)⁻¹) • G.qmcOp.submatrix
        (fun p => (basisToFin p).cast (by rw [hnum]))
        (fun p => (basisToFin p).cast (by rw [hnum]))) *ᵥ ψ))).re =
      (4 ^ h : ℝ)⁻¹ * rayleigh G.qmcOp v := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hcast : ((4 ^ h : ℂ)⁻¹) = (((4 ^ h : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul]
    congr 1
    have hsub : ∀ {n1 n2 : ℕ} (hn : n1 = n2) (A : Matrix (Fin (2 ^ n1)) (Fin (2 ^ n1)) ℂ)
        (u : Fin (2 ^ n1) → ℂ),
        let φ : Basis n2 → ℂ := fun p => u ((basisToFin p).cast (by rw [hn]))
        (star φ ⬝ᵥ (A.submatrix (fun p => (basisToFin p).cast (by rw [hn]))
          (fun p => (basisToFin p).cast (by rw [hn])) *ᵥ φ)).re = rayleigh A u := by
      intro n1 n2 hn; subst hn; intro A u
      have heq : ((fun p => u (basisToFin p)) ∘ basisToFin.symm) = u := by
        funext s; simp
      have h1 := (rayleigh_submatrix_basisToFin A (fun p => u (basisToFin p))).symm
      rw [heq] at h1
      exact h1
    exact hsub hnum G.qmcOp v
  rw [hray, hv_ray]
  have h4pos : (0 : ℝ) < (4 ^ h : ℝ) := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ h4pos]
  exact hc

/-- Soundness of `singletVerifierG2` for a well-formed instance. -/
lemma singletVerifierG2_acceptsAllProofsAtMost (inst : RawTriInstance) (hwf : inst.WellFormed)
    (h : ℕ) (hh : 1 ≤ h) (hlen : (rawEdgeFins inst.sites).length ≤ 4 ^ h) {s : ℝ}
    (hs : maxEigenvalue (inst.toGraph hwf).qmcOp ≤ s * (4 ^ h : ℝ)) :
    (singletVerifierG2 inst.sites.length (rawEdgeFins inst.sites) h hh).AcceptsAllProofsAtMost s := by
  let G := inst.toGraph hwf
  have hnum : G.numQubits = inst.sites.length := by
    simp [G, RawTriInstance.toGraph, InducedTriangularGraph.numQubits, rawSitesToPoints]
  rw [acceptsAllProofsAtMost_iff_rayleigh]
  intro ψ hψ_norm
  change Basis inst.sites.length → ℂ at ψ
  have hacc := singletVerifierG2_acceptanceOperator inst.sites.length (rawEdgeFins inst.sites) h hh hlen
        (rawEdgeFins_ne inst.sites)
  rw [rawEdgeFins_sum_eq_qmcOp inst hwf] at hacc
  let v : Fin (2 ^ G.numQubits) → ℂ := fun idx => ψ (basisToFin.symm (idx.cast (by rw [hnum])))
  have hψ_norm' : ∑ p : Basis inst.sites.length, ‖ψ p‖ ^ 2 = 1 := hψ_norm
  have hv_norm : normSq v = 1 := by
    have h1 := normSq_submatrix_basisToFin ψ
    have h2 : normSq v = normSq (ψ ∘ basisToFin.symm) := by
      unfold normSq
      refine Fintype.sum_equiv (Fin.castOrderIso (by rw [hnum])).toEquiv _ _ fun idx => ?_
      simp [v]
    linarith
  change (star ψ ⬝ᵥ
      ((show Matrix (Basis inst.sites.length) (Basis inst.sites.length) ℂ from
        (singletVerifierG2 inst.sites.length (rawEdgeFins inst.sites) h hh).acceptanceOperator) *ᵥ ψ)).re ≤ s
  rw [hacc]
  have hray : (star ψ ⬝ᵥ (((((4 ^ h : ℂ)⁻¹) • G.qmcOp.submatrix
        (fun p => (basisToFin p).cast (by rw [hnum]))
        (fun p => (basisToFin p).cast (by rw [hnum]))) *ᵥ ψ))).re =
      (4 ^ h : ℝ)⁻¹ * rayleigh G.qmcOp v := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hcast : ((4 ^ h : ℂ)⁻¹) = (((4 ^ h : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul]
    congr 1
    have hsub : ∀ {n1 n2 : ℕ} (hn : n1 = n2) (A : Matrix (Fin (2 ^ n1)) (Fin (2 ^ n1)) ℂ)
        (φ : Basis n2 → ℂ),
        (star φ ⬝ᵥ (A.submatrix (fun p => (basisToFin p).cast (by rw [hn]))
          (fun p => (basisToFin p).cast (by rw [hn])) *ᵥ φ)).re =
          rayleigh A (fun idx => φ (basisToFin.symm (idx.cast (by rw [hn])))) := by
      intro n1 n2 hn; subst hn; intro A φ
      exact (rayleigh_submatrix_basisToFin A φ).symm
    exact hsub hnum G.qmcOp ψ
  rw [hray]
  have hle_max : rayleigh G.qmcOp v ≤ maxEigenvalue G.qmcOp := by
    unfold maxEigenvalue
    apply le_csSup
    · refine ⟨(G.numEdges : ℝ), ?_⟩
      rintro r ⟨u, hu, rfl⟩; exact (rayleigh_qmcOp_bounds G hu).2
    · exact ⟨v, hv_norm, rfl⟩
  have h4pos : (0 : ℝ) < (4 ^ h : ℝ) := by positivity
  rw [inv_mul_eq_div, div_le_iff₀ h4pos]
  linarith

end SingletVerifier

/-! ## Section 4: Full Amplified QMA Verifier `qmcVerifierG2` & Completeness / Soundness -/

section FullVerifier

/-- Trivial always-reject verifier over `gatesG2` (`0` proof qubits, `1` ancilla, `0` gates). -/
def trivRejectVerifier : Verifier gatesG2 where
  proofQubits := 0
  ancillaQubits := 1
  gates := []
  output := 0

/-- Trivial always-accept verifier over `gatesG2` (`0` proof qubits, `1` ancilla, `[g2X 0]`). -/
def trivAcceptVerifier : Verifier gatesG2 where
  proofQubits := 0
  ancillaQubits := 1
  gates := [g2X 0]
  output := 0

lemma trivRejectVerifier_acceptsAll (s : ℝ) (hs : 0 ≤ s) :
    trivRejectVerifier.AcceptsAllProofsAtMost s := by
  rw [acceptsAllProofsAtMost_iff_rayleigh]
  intro ψ _
  have hacc : trivRejectVerifier.acceptanceOperator = 0 := by
    rw [acceptanceOperator_eq_conjTranspose_mul]
    have hf : acceptFactor trivRejectVerifier = 0 := by
      apply Matrix.ext
      intro (y : Basis (0 + 1)) (p : Basis 0)
      let init : Basis 0 → Basis (0 + 1) := fun q => Fin.append q (fun _ => false)
      change (Matrix.diagonal (fun w : Basis (0 + 1) => if w 0 then (1 : ℂ) else 0) *
        circuitMatrix ([] : List (Instr gatesG2 (0 + 1))) *
        Matrix.of (fun (w : Basis (0 + 1)) (q : Basis 0) =>
          if w = init q then (1 : ℂ) else 0)) y p = 0
      rw [circuitMatrix, Matrix.mul_one, Matrix.diagonal_mul, Matrix.of_apply]
      by_cases hy : y = init p
      · subst hy
        have h0 : init p 0 = false := rfl
        simp [h0]
      · simp [hy]
    simp [hf]
  rw [hacc, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]
  exact hs

lemma trivAcceptVerifier_acceptsSome (c : ℝ) (hc : c ≤ 1) :
    trivAcceptVerifier.AcceptsSomeProof c := by
  rw [acceptsSomeProof_iff_rayleigh]
  let ψ : trivAcceptVerifier.Proof → ℂ := fun _ => 1
  have hnorm : ∑ p : trivAcceptVerifier.Proof, ‖ψ p‖ ^ 2 = 1 := by
    change ∑ p : Basis 0, ‖ψ p‖ ^ 2 = 1
    simp [ψ]
  refine ⟨ψ, hnorm, ?_⟩
  have hacc : trivAcceptVerifier.acceptanceOperator = 1 := by
    rw [acceptanceOperator_eq_conjTranspose_mul]
    apply Matrix.ext
    intro (p' : Basis 0) (p : Basis 0)
    change ((acceptFactor trivAcceptVerifier)ᴴ * acceptFactor trivAcceptVerifier) p' p =
      (1 : Matrix (Basis 0) (Basis 0) ℂ) p' p
    have hmul : ((acceptFactor trivAcceptVerifier)ᴴ * acceptFactor trivAcceptVerifier) p' p =
        ∑ y : Basis (0 + 1), star (acceptFactor trivAcceptVerifier y p') * acceptFactor trivAcceptVerifier y p := by
      change ∑ y : trivAcceptVerifier.Wire, (acceptFactor trivAcceptVerifier)ᴴ p' y * acceptFactor trivAcceptVerifier y p = _
      rfl
    rw [hmul, Matrix.one_apply]
    have hp : p' = p := by funext i; exact Fin.elim0 i
    subst hp; simp only [↓reduceIte]
    have hfac : ∀ y : Basis (0 + 1),
        acceptFactor trivAcceptVerifier y p' = if y 0 then 1 else 0 := by
      intro y
      let init : Basis 0 → Basis (0 + 1) := fun q => Fin.append q (fun _ => false)
      change (Matrix.diagonal (fun w : Basis (0 + 1) => if w 0 then (1 : ℂ) else 0) *
        circuitMatrix ([g2X 0] : List (Instr gatesG2 (0 + 1))) *
        Matrix.of (fun (w : Basis (0 + 1)) (q : Basis 0) =>
          if w = init q then (1 : ℂ) else 0)) y p' = if y 0 then 1 else 0
      rw [circuitMatrix, circuitMatrix, Matrix.one_mul, g2X_matrix, Matrix.mul_apply]
      rw [Finset.sum_eq_single (init p')]
      · rw [Matrix.diagonal_mul, Matrix.of_apply, if_pos rfl, mul_one]
        have h0 : init p' 0 = false := rfl
        have hy_iff : y = Function.update (init p') 0 true ↔ y 0 = true := by
          constructor
          · intro h; rw [h]; simp
          · intro h; funext i; fin_cases i; simpa using h
        simp only [classicalMatrix, Matrix.of_apply, h0, Bool.not_false]
        by_cases hy0 : y 0 = true
        · simp [hy0, hy_iff.mpr hy0]
        · simp [hy0, hy_iff]
      · intro z _ hz; simp [hz]
      · simp
    simp only [hfac]
    have hsum : (Finset.univ : Finset (Basis (0 + 1))) = {![false], ![true]} := by decide
    rw [hsum, Finset.sum_pair (by decide)]
    simp
  rw [hacc, Matrix.one_mulVec]
  change c ≤ (∑ p : Basis 0, star (ψ p) * ψ p).re
  simp [ψ, hc]

/-- Smallest `h ≥ 1` with `m ≤ 4 ^ h`, matching the RAM loop `h := 1; K := 4; while K < m`. -/
def chooseHLoop : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, h, _, _ => h
  | fuel + 1, h, K, m => if K < m then chooseHLoop fuel (h + 1) (4 * K) m else h

def chooseH (m : ℕ) : ℕ := chooseHLoop m 1 4 m

lemma chooseHLoop_props : ∀ (fuel h K m : ℕ),
    K = 4 ^ h → 1 ≤ h → (h > 1 → 4 ^ (h - 1) < m) → m ≤ K + 3 * fuel →
    let h' := chooseHLoop fuel h K m
    1 ≤ h' ∧ m ≤ 4 ^ h' ∧ 4 ^ h' ≤ 4 * m + 4 ∧ h' ≤ h + fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro h K m hK hh hprev hle
    dsimp only [chooseHLoop]
    refine ⟨hh, by omega, ?_, by omega⟩
    by_cases h1 : h = 1
    · subst h1; omega
    · have hp := hprev (by omega)
      have h4 : 4 ^ h = 4 * 4 ^ (h - 1) := by
        cases h with | zero => omega | succ k => rw [pow_succ']; rfl
      omega
  | succ fuel ih =>
    intro h K m hK hh hprev hle
    dsimp only [chooseHLoop]
    split_ifs with hlt
    · have h4 : 4 * K = 4 ^ (h + 1) := by rw [hK, pow_succ']
      have hK4 : 4 ≤ K := by
        have : 4 ^ 1 ≤ 4 ^ h := Nat.pow_le_pow_right (by omega) hh
        omega
      have hle' : m ≤ 4 * K + 3 * fuel := by omega
      have hrec := ih (h + 1) (4 * K) m h4 (by omega) (fun _ => by simpa [hK] using hlt) hle'
      exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, by omega⟩
    · refine ⟨hh, by omega, ?_, by omega⟩
      by_cases h1 : h = 1
      · subst h1; omega
      · have hp := hprev (by omega)
        have h4 : 4 ^ h = 4 * 4 ^ (h - 1) := by
          cases h with | zero => omega | succ k => rw [pow_succ']; rfl
        omega

lemma chooseH_props (m : ℕ) :
    1 ≤ chooseH m ∧ m ≤ 4 ^ chooseH m ∧ 4 ^ chooseH m ≤ 4 * m + 4 ∧ chooseH m ≤ m + 1 := by
  unfold chooseH
  have := chooseHLoop_props m 1 4 m (by norm_num) le_rfl (by omega) (by omega)
  exact ⟨this.1, this.2.1, this.2.2.1, by omega⟩

/-- Full amplified verifier over `gatesG2` for `UnitInducedQMCProblem`, defined on EVERY input `x : Str`. -/
noncomputable def qmcVerifierG2 (x : Str) : Verifier gatesG2 :=
  match decodeRawTriInstance x with
  | none => trivRejectVerifier
  | some inst =>
    let n := inst.sites.length
    let edges := rawEdgeFins inst.sites
    let m := edges.length
    let d := inst.denom
    if d = 0 then trivRejectVerifier
    else if 2 * n < m then trivRejectVerifier
    else if inst.bSign || inst.bNum == 0 then trivAcceptVerifier
    else if !inst.aSign && m * d ≤ inst.aNum then trivRejectVerifier
    else if !inst.aSign && inst.bNum ≤ inst.aNum then trivRejectVerifier
    else if m = 0 then trivRejectVerifier
    else
      let h := chooseH m
      let K := 4 ^ h
      let Ap := if inst.aSign then 0 else inst.aNum
      let Bp := min (m * d) inst.bNum
      let D := K * d
      let R := 4 * D * D
      let thresh := 2 * D * (Ap + Bp)
      let V0 := singletVerifierG2 n edges h (chooseH_props m).1
      thresholdVerifierG2 V0 R thresh

/-- Helper: lower and upper bounds on `maxEigenvalue G.qmcOp`. -/
lemma maxEigenvalue_qmcOp_bounds (G : InducedTriangularGraph) :
    0 ≤ maxEigenvalue G.qmcOp ∧ maxEigenvalue G.qmcOp ≤ (G.numEdges : ℝ) := by
  obtain ⟨v, hv, hray⟩ := hermitian_maxEigenvalue_attained (Nat.two_pow_pos G.numQubits) G.qmcOp_isHermitian
  rw [← hray]
  exact rayleigh_qmcOp_bounds G hv

/-- **Completeness**: every YES instance of `UnitInducedQMCProblem` has a proof accepted with prob `≥ 2/3`. -/
theorem qmcVerifierG2_yes :
    ∀ x ∈ UnitInducedQMCProblem.yes, (qmcVerifierG2 x).AcceptsSomeProof (2 / 3) := by
  rintro x ⟨inst, hwf, rfl, hge⟩
  let G := inst.toGraph hwf
  have hnum : G.numQubits = inst.sites.length := by
    simp [G, RawTriInstance.toGraph, InducedTriangularGraph.numQubits, rawSitesToPoints]
  have hE : (rawEdgeFins inst.sites).length = G.numEdges := by
    rw [rawEdgeFins_length]; exact rawEdges_length_eq_numEdges inst hwf
  have hd_pos : 0 < inst.denom := hwf.2.2.1
  have hm_le : (rawEdgeFins inst.sites).length ≤ 2 * inst.sites.length := by
    rw [hE, ← hnum]; exact G.numEdges_le_two_mul_numQubits (hwf.2.1 hwf.1).to_leFour
  have hbounds := maxEigenvalue_qmcOp_bounds G
  unfold qmcVerifierG2
  rw [decode_encodeRawTriInstance]
  dsimp only
  rw [if_neg hd_pos.ne', if_neg (by omega)]
  by_cases hb0 : (inst.bSign || inst.bNum == 0) = true
  · rw [if_pos hb0]
    exact trivAcceptVerifier_acceptsSome (2 / 3) (by norm_num)
  · rw [if_neg hb0]
    have hbS : inst.bSign = false := by cases h : inst.bSign <;> simp_all
    have hbN : 0 < inst.bNum := by
      cases h : inst.bNum
      · simp [hbS, h] at hb0
      · omega
    have hlt_rat := hwf.2.2.2
    unfold signedRatR at hlt_rat hge
    have hd_rpos : (0 : ℝ) < (inst.denom : ℝ) := by exact_mod_cast hd_pos
    have hnot_a_big : ¬((!inst.aSign && (rawEdgeFins inst.sites).length * inst.denom ≤ inst.aNum) = true) := by
      intro hbig
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hbig
      rw [hbig.1, hbS] at hlt_rat
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt_rat
      rw [hbS] at hge; simp only [Bool.false_eq_true, ↓reduceIte] at hge
      have h1 : (G.numEdges : ℝ) ≤ (inst.aNum : ℝ) / (inst.denom : ℝ) := by
        rw [le_div_iff₀ hd_rpos, ← hE]; exact_mod_cast hbig.2
      linarith
    have hnot_ab : ¬((!inst.aSign && inst.bNum ≤ inst.aNum) = true) := by
      intro hbig
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hbig
      rw [hbig.1, hbS] at hlt_rat
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt_rat
      rw [div_lt_div_iff_of_pos_right hd_rpos] at hlt_rat
      have : (inst.bNum : ℝ) ≤ (inst.aNum : ℝ) := by exact_mod_cast hbig.2
      linarith
    have hm_pos : (rawEdgeFins inst.sites).length ≠ 0 := by
      intro hm0
      rw [hm0] at hE
      have hmax0 : maxEigenvalue G.qmcOp ≤ 0 := by rw [← hE] at hbounds; simpa using hbounds.2
      rw [hbS] at hge; simp only [Bool.false_eq_true, ↓reduceIte] at hge
      have hb_pos : (0 : ℝ) < (inst.bNum : ℝ) / (inst.denom : ℝ) := div_pos (by exact_mod_cast hbN) hd_rpos
      linarith
    rw [if_neg hnot_a_big, if_neg hnot_ab, if_neg hm_pos]
    set m := (rawEdgeFins inst.sites).length
    set h := chooseH m
    set K := 4 ^ h
    set Ap := if inst.aSign then 0 else inst.aNum
    set Bp := min (m * inst.denom) inst.bNum
    set D := K * inst.denom
    set R := 4 * D * D
    set thresh := 2 * D * (Ap + Bp)
    have hch := chooseH_props m
    have hK_pos : 0 < K := Nat.pow_pos (by omega)
    have hD_pos : 0 < D := Nat.mul_pos hK_pos hd_pos
    have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hAp_lt_Bp : Ap < Bp := by
      cases haS : inst.aSign with
      | true =>
        simp only [Ap, haS, ↓reduceIte, Bp, lt_min_iff]
        exact ⟨Nat.mul_pos (Nat.pos_of_ne_zero hm_pos) hd_pos, hbN⟩
      | false =>
        simp only [Ap, haS, Bool.false_eq_true, ↓reduceIte, Bp, lt_min_iff]
        simp only [haS, Bool.not_false, Bool.true_and, decide_eq_true_eq, not_le] at hnot_a_big hnot_ab
        exact ⟨hnot_a_big, hnot_ab⟩
    have hBp_le_D : Bp ≤ D :=
      (min_le_left _ _).trans (Nat.mul_le_mul_right inst.denom hch.2.1)
    let s : ℝ := (Ap : ℝ) / (D : ℝ)
    let c : ℝ := (Bp : ℝ) / (D : ℝ)
    have hs0 : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) hD_rpos.le
    have hsc : s < c := by
      dsimp only [s, c]
      rw [div_lt_div_iff_of_pos_right hD_rpos]; exact_mod_cast hAp_lt_Bp
    have hc1 : c ≤ 1 := by
      dsimp only [c]; rw [div_le_one hD_rpos]; exact_mod_cast hBp_le_D
    have hcs_ge : (1 : ℝ) / (D : ℝ) ≤ c - s := by
      dsimp only [s, c]
      rw [← sub_div, div_le_div_iff_of_pos_right hD_rpos]
      have h1 : (Ap : ℝ) + 1 ≤ (Bp : ℝ) := by exact_mod_cast hAp_lt_Bp
      linarith
    have hR_ge : Nat.ceil (1 / ((1 / 3 : ℝ) * (c - s) ^ 2)) ≤ R := by
      rw [Nat.ceil_le]
      have hsq : ((1 : ℝ) / (D : ℝ)) ^ 2 ≤ (c - s) ^ 2 :=
        sq_le_sq' (by linarith [div_pos one_pos hD_rpos]) hcs_ge
      have hden_pos : (0 : ℝ) < (1 / 3 : ℝ) * ((1 : ℝ) / (D : ℝ)) ^ 2 := by positivity
      have h1 : 1 / ((1 / 3 : ℝ) * (c - s) ^ 2) ≤ 1 / ((1 / 3 : ℝ) * ((1 : ℝ) / (D : ℝ)) ^ 2) :=
        one_div_le_one_div_of_le hden_pos (mul_le_mul_of_nonneg_left hsq (by norm_num))
      have h2 : 1 / ((1 / 3 : ℝ) * ((1 : ℝ) / (D : ℝ)) ^ 2) = 3 * (D : ℝ) ^ 2 := by
        field_simp [hD_rpos.ne']
      have h3 : 3 * (D : ℝ) ^ 2 ≤ (R : ℝ) := by
        dsimp only [R]; push_cast; nlinarith
      linarith
    have hthresh_eq : Nat.ceil ((R : ℝ) * (c + s) / 2) = thresh := by
      have hexact : (R : ℝ) * (c + s) / 2 = (thresh : ℝ) := by
        dsimp only [R, c, s, thresh]
        push_cast
        field_simp [hD_rpos.ne']
        ring
      rw [hexact, Nat.ceil_natCast]
    have hV0_yes : (singletVerifierG2 inst.sites.length (rawEdgeFins inst.sites) h hch.1).AcceptsSomeProof c := by
      apply singletVerifierG2_acceptsSomeProof inst hwf h hch.1 hch.2.1
      have hcK : c * (4 ^ h : ℝ) = (Bp : ℝ) / (inst.denom : ℝ) := by
        dsimp only [c, D, K]; push_cast
        have hK_ne : (4 ^ h : ℝ) ≠ 0 := by positivity
        field_simp [hK_ne, hd_rpos.ne']
      rw [hcK]
      rw [hbS] at hge; simp only [Bool.false_eq_true, ↓reduceIte] at hge
      have hBp_le : (Bp : ℝ) / (inst.denom : ℝ) ≤ (inst.bNum : ℝ) / (inst.denom : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast min_le_right _ _) hd_rpos.le
      linarith
    have hamp := (thresholdVerifierG2_amplification
      (singletVerifierG2 inst.sites.length (rawEdgeFins inst.sites) h hch.1)
      hs0 hsc hc1 (by norm_num : (0 : ℝ) < 1 / 3) hR_ge).1 hV0_yes
    rw [hthresh_eq] at hamp
    have h23 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    rwa [h23] at hamp

/-- **Soundness**: every NO instance of `UnitInducedQMCProblem` accepts every proof with prob `≤ 1/3`. -/
theorem qmcVerifierG2_no :
    ∀ x ∈ UnitInducedQMCProblem.no, (qmcVerifierG2 x).AcceptsAllProofsAtMost (1 / 3) := by
  rintro x ⟨inst, hwf, rfl, hle⟩
  let G := inst.toGraph hwf
  have hnum : G.numQubits = inst.sites.length := by
    simp [G, RawTriInstance.toGraph, InducedTriangularGraph.numQubits, rawSitesToPoints]
  have hE : (rawEdgeFins inst.sites).length = G.numEdges := by
    rw [rawEdgeFins_length]; exact rawEdges_length_eq_numEdges inst hwf
  have hd_pos : 0 < inst.denom := hwf.2.2.1
  have hd_rpos : (0 : ℝ) < (inst.denom : ℝ) := by exact_mod_cast hd_pos
  have hm_le : (rawEdgeFins inst.sites).length ≤ 2 * inst.sites.length := by
    rw [hE, ← hnum]; exact G.numEdges_le_two_mul_numQubits (hwf.2.1 hwf.1).to_leFour
  have hbounds := maxEigenvalue_qmcOp_bounds G
  unfold qmcVerifierG2
  rw [decode_encodeRawTriInstance]
  dsimp only
  rw [if_neg hd_pos.ne', if_neg (by omega)]
  have hnot_b0 : ¬((inst.bSign || inst.bNum == 0) = true) := by
    intro hb0
    have hb_le0 : signedRatR inst.bSign inst.bNum inst.denom ≤ 0 := by
      unfold signedRatR
      simp only [Bool.or_eq_true, beq_iff_eq] at hb0
      rcases hb0 with hS | hN
      · rw [hS]; simp only [↓reduceIte]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hd_rpos.le
      · rw [hN]; cases inst.bSign <;> simp
    have hlt := hwf.2.2.2
    linarith
  rw [if_neg hnot_b0]
  have hbS : inst.bSign = false := by cases h : inst.bSign <;> simp_all
  have hbN : 0 < inst.bNum := by
    cases h : inst.bNum
    · simp [hbS, h] at hnot_b0
    · omega
  by_cases ha_big : (!inst.aSign && (rawEdgeFins inst.sites).length * inst.denom ≤ inst.aNum) = true
  · rw [if_pos ha_big]
    exact trivRejectVerifier_acceptsAll (1 / 3) (by norm_num)
  · rw [if_neg ha_big]
    have hnot_ab : ¬((!inst.aSign && inst.bNum ≤ inst.aNum) = true) := by
      intro hbig
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hbig
      have hlt_rat := hwf.2.2.2
      unfold signedRatR at hlt_rat
      rw [hbig.1, hbS] at hlt_rat
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt_rat
      rw [div_lt_div_iff_of_pos_right hd_rpos] at hlt_rat
      have : (inst.bNum : ℝ) ≤ (inst.aNum : ℝ) := by exact_mod_cast hbig.2
      linarith
    rw [if_neg hnot_ab]
    by_cases hm0 : (rawEdgeFins inst.sites).length = 0
    · rw [if_pos hm0]
      exact trivRejectVerifier_acceptsAll (1 / 3) (by norm_num)
    · rw [if_neg hm0]
      set m := (rawEdgeFins inst.sites).length
      set h := chooseH m
      set K := 4 ^ h
      set Ap := if inst.aSign then 0 else inst.aNum
      set Bp := min (m * inst.denom) inst.bNum
      set D := K * inst.denom
      set R := 4 * D * D
      set thresh := 2 * D * (Ap + Bp)
      have hch := chooseH_props m
      have hK_pos : 0 < K := Nat.pow_pos (by omega)
      have hD_pos : 0 < D := Nat.mul_pos hK_pos hd_pos
      have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
      have hAp_lt_Bp : Ap < Bp := by
        cases haS : inst.aSign with
        | true =>
          simp only [Ap, haS, ↓reduceIte, Bp, lt_min_iff]
          exact ⟨Nat.mul_pos (Nat.pos_of_ne_zero hm0) hd_pos, hbN⟩
        | false =>
          simp only [Ap, haS, Bool.false_eq_true, ↓reduceIte, Bp, lt_min_iff]
          simp only [haS, Bool.not_false, Bool.true_and, decide_eq_true_eq, not_le] at ha_big hnot_ab
          exact ⟨ha_big, hnot_ab⟩
      have hBp_le_D : Bp ≤ D :=
        (min_le_left _ _).trans (Nat.mul_le_mul_right inst.denom hch.2.1)
      let s : ℝ := (Ap : ℝ) / (D : ℝ)
      let c : ℝ := (Bp : ℝ) / (D : ℝ)
      have hs0 : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) hD_rpos.le
      have hsc : s < c := by
        dsimp only [s, c]
        rw [div_lt_div_iff_of_pos_right hD_rpos]; exact_mod_cast hAp_lt_Bp
      have hc1 : c ≤ 1 := by
        dsimp only [c]; rw [div_le_one hD_rpos]; exact_mod_cast hBp_le_D
      have hcs_ge : (1 : ℝ) / (D : ℝ) ≤ c - s := by
        dsimp only [s, c]
        rw [← sub_div, div_le_div_iff_of_pos_right hD_rpos]
        have h1 : (Ap : ℝ) + 1 ≤ (Bp : ℝ) := by exact_mod_cast hAp_lt_Bp
        linarith
      have hR_ge : Nat.ceil (1 / ((1 / 3 : ℝ) * (c - s) ^ 2)) ≤ R := by
        rw [Nat.ceil_le]
        have hsq : ((1 : ℝ) / (D : ℝ)) ^ 2 ≤ (c - s) ^ 2 :=
          sq_le_sq' (by linarith [div_pos one_pos hD_rpos]) hcs_ge
        have hden_pos : (0 : ℝ) < (1 / 3 : ℝ) * ((1 : ℝ) / (D : ℝ)) ^ 2 := by positivity
        have h1 : 1 / ((1 / 3 : ℝ) * (c - s) ^ 2) ≤ 1 / ((1 / 3 : ℝ) * ((1 : ℝ) / (D : ℝ)) ^ 2) :=
          one_div_le_one_div_of_le hden_pos (mul_le_mul_of_nonneg_left hsq (by norm_num))
        have h2 : 1 / ((1 / 3 : ℝ) * ((1 : ℝ) / (D : ℝ)) ^ 2) = 3 * (D : ℝ) ^ 2 := by
          field_simp [hD_rpos.ne']
        have h3 : 3 * (D : ℝ) ^ 2 ≤ (R : ℝ) := by
          dsimp only [R]; push_cast; nlinarith
        linarith
      have hthresh_eq : Nat.ceil ((R : ℝ) * (c + s) / 2) = thresh := by
        have hexact : (R : ℝ) * (c + s) / 2 = (thresh : ℝ) := by
          dsimp only [R, c, s, thresh]
          push_cast
          field_simp [hD_rpos.ne']
          ring
        rw [hexact, Nat.ceil_natCast]
      have hV0_no : (singletVerifierG2 inst.sites.length (rawEdgeFins inst.sites) h hch.1).AcceptsAllProofsAtMost s := by
        apply singletVerifierG2_acceptsAllProofsAtMost inst hwf h hch.1 hch.2.1
        have hsK : s * (4 ^ h : ℝ) = (Ap : ℝ) / (inst.denom : ℝ) := by
          dsimp only [s, D, K]; push_cast
          have hK_ne : (4 ^ h : ℝ) ≠ 0 := by positivity
          field_simp [hK_ne, hd_rpos.ne']
        rw [hsK]
        unfold signedRatR at hle
        cases haS : inst.aSign with
        | true =>
          simp only [Ap, haS, ↓reduceIte, Nat.cast_zero, zero_div]
          rw [haS] at hle; simp only [↓reduceIte] at hle
          have hneg : -(inst.aNum : ℝ) / (inst.denom : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hd_rpos.le
          linarith
        | false =>
          simp only [Ap, haS, Bool.false_eq_true, ↓reduceIte]
          rw [haS] at hle; simp only [Bool.false_eq_true, ↓reduceIte] at hle
          exact hle
      have hamp := (thresholdVerifierG2_amplification
        (singletVerifierG2 inst.sites.length (rawEdgeFins inst.sites) h hch.1)
        hs0 hsc hc1 (by norm_num : (0 : ℝ) < 1 / 3) hR_ge).2 hV0_no
      rwa [hthresh_eq] at hamp

end FullVerifier

/-! ## Section 5: Polynomial-Time RAM Generator for `qmcVerifierG2` -/

section QMAGenerator

open QAlgorithms.Complexity QMAPerfectCompleteness.Main

/-! ### 5.1: Pure Encoding & Gate-Count Identities -/

lemma trivRejectVerifier_encode :
    trivRejectVerifier.encode = [false, true, false, false, false] := by
  simp [Verifier.encode, encodeGates, trivRejectVerifier, encNat]

lemma trivAcceptVerifier_encode :
    trivAcceptVerifier.encode = [false, true, false, false, true, false, false, false] := by
  simp [Verifier.encode, encodeGates, trivAcceptVerifier, Instr.encode, g2X, gatesG2, gateX, encNat]

lemma g2X_mapWires_encode {N N' : ℕ} (e : Fin N ↪ Fin N') (a : Fin N) :
    (Instr.mapWires e (g2X a)).encode = encNat 0 ++ encNat (e a).val := by
  simp [Instr.encode, Instr.mapWires, g2X, gatesG2, gateX, List.ofFn_succ,
    Function.Embedding.trans, Function.Embedding.coeFn_mk]; rfl

lemma g2CNOT_mapWires_encode {N N' : ℕ} (e : Fin N ↪ Fin N') (c t : Fin N) (h : c ≠ t) :
    (Instr.mapWires e (g2CNOT c t h)).encode = encNat 1 ++ encNat (e c).val ++ encNat (e t).val := by
  simp [Instr.encode, Instr.mapWires, g2CNOT, gatesG2, gateCNOT, List.ofFn_succ,
    Function.Embedding.trans, Function.Embedding.coeFn_mk, List.append_assoc]; rfl

lemma g2Toffoli_mapWires_encode {N N' : ℕ} (e : Fin N ↪ Fin N') (a b t : Fin N)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    (Instr.mapWires e (g2Toffoli a b t hab hat hbt)).encode =
      encNat 2 ++ encNat (e a).val ++ encNat (e b).val ++ encNat (e t).val := by
  simp [Instr.encode, Instr.mapWires, g2Toffoli, gatesG2, gateToffoli, List.ofFn_succ,
    Function.Embedding.trans, Function.Embedding.coeFn_mk, List.append_assoc]; rfl

lemma g2HH_mapWires_encode {N N' : ℕ} (e : Fin N ↪ Fin N') (a b : Fin N) (h : a ≠ b) :
    (Instr.mapWires e (g2HH a b h)).encode = encNat 3 ++ encNat (e a).val ++ encNat (e b).val := by
  simp [Instr.encode, Instr.mapWires, g2HH, gatesG2, gateHH, List.ofFn_succ,
    Function.Embedding.trans, Function.Embedding.coeFn_mk, List.append_assoc]; rfl

lemma g2X_encode {N : ℕ} (a : Fin N) :
    (g2X a).encode = encNat 0 ++ encNat a.val := by
  simpa [Instr.mapWires] using g2X_mapWires_encode (Function.Embedding.refl (Fin N)) a

lemma g2CNOT_encode {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    (g2CNOT c t h).encode = encNat 1 ++ encNat c.val ++ encNat t.val := by
  simpa [Instr.mapWires] using g2CNOT_mapWires_encode (Function.Embedding.refl (Fin N)) c t h

lemma g2Toffoli_encode {N : ℕ} (a b t : Fin N) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    (g2Toffoli a b t hab hat hbt).encode =
      encNat 2 ++ encNat a.val ++ encNat b.val ++ encNat t.val := by
  simpa [Instr.mapWires] using
    g2Toffoli_mapWires_encode (Function.Embedding.refl (Fin N)) a b t hab hat hbt

lemma finProdFinEquiv_val {m n : ℕ} (a : Fin m) (b : Fin n) :
    (finProdFinEquiv (a, b)).val = a.val * n + b.val := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 b)
  have hdiv : (finProdFinEquiv (a, b)).val / n = a.val := by
    have := congrArg (fun x => x.1.val) (finProdFinEquiv.symm_apply_apply (a, b))
    simpa [finProdFinEquiv, Fin.divNat] using this
  have hmod : (finProdFinEquiv (a, b)).val % n = b.val := by
    have := congrArg (fun x => x.2.val) (finProdFinEquiv.symm_apply_apply (a, b))
    simpa [finProdFinEquiv, Fin.modNat] using this
  have hdm := Nat.div_add_mod (finProdFinEquiv (a, b)).val n
  rw [hdiv, hmod] at hdm
  linarith

lemma majCopyEmb_proof_val (V : Verifier gatesG2) (R : ℕ) (j : Fin R) (u : ℕ) (hu : u < V.proofQubits) :
    (majCopyEmb V R j ⟨u, by omega⟩).val = j.val * V.proofQubits + u := by
  have hcast : (⟨u, by omega⟩ : Fin (V.proofQubits + V.ancillaQubits)) =
      Fin.castAdd V.ancillaQubits ⟨u, hu⟩ := Fin.ext rfl
  rw [hcast, majCopyEmb_proof]
  simp only [Fin.val_castAdd, majCopyIndex, Function.Embedding.coeFn_mk]
  exact finProdFinEquiv_val j ⟨u, hu⟩

lemma majCopyEmb_anc_val (V : Verifier gatesG2) (R : ℕ) (j : Fin R) (a : ℕ) (ha : a < V.ancillaQubits) :
    (majCopyEmb V R j ⟨V.proofQubits + a, by omega⟩).val =
      R * V.proofQubits + j.val * V.ancillaQubits + a := by
  have hnat : (⟨V.proofQubits + a, by omega⟩ : Fin (V.proofQubits + V.ancillaQubits)) =
      Fin.natAdd V.proofQubits ⟨a, ha⟩ := Fin.ext rfl
  rw [hnat, majCopyEmb_ancilla]
  change R * V.proofQubits + (finProdFinEquiv (j, (⟨a, ha⟩ : Fin V.ancillaQubits))).val = _
  rw [finProdFinEquiv_val j ⟨a, ha⟩]
  dsimp only
  omega

lemma majDpWire_val (V : Verifier gatesG2) (R : ℕ) (i k : Fin (R + 1)) :
    (majDpWire V R (i, k)).val =
      R * V.proofQubits + R * V.ancillaQubits + (i.val * (R + 1) + k.val) := by
  simp only [majDpWire, Fin.val_natAdd, Fin.val_castAdd, majProofCount]
  rw [finProdFinEquiv_val i k]
  omega

lemma majOutWire_val (V : Verifier gatesG2) (R : ℕ) :
    (majOutWire V R).val =
      R * V.proofQubits + R * V.ancillaQubits + (R + 1) * (R + 1) := by
  simp [majOutWire, Fin.val_natAdd, Fin.val_last, majProofCount, majDpSize, Nat.add_assoc]

lemma testBit_eq_mod_two (x t : ℕ) : x.testBit t = decide ((x / 2 ^ t) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  cases h : (x / 2 ^ t) % 2 with
  | zero => simp
  | succ k =>
    have hk : k = 0 := by have := Nat.mod_lt (x / 2 ^ t) (by omega : 0 < 2); omega
    subst hk; simp

lemma div_two_pow_succ (x t : ℕ) : x / 2 ^ (t + 1) = (x / 2 ^ t) / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

/-- Number of `0`-bits among bit positions `0 .. w - 1` of `eIdx`. -/
def zeroBitsCount (w eIdx : ℕ) : ℕ :=
  ((List.finRange w).filter fun t => !eIdx.testBit t.val).length

/-- Sum of `zeroBitsCount w eIdx` over `eIdx = start .. start + len - 1`. -/
def totalZeroBits (w start len : ℕ) : ℕ :=
  ((List.range' start len 1).map (zeroBitsCount w)).sum

lemma zeroBitsCount_succ (w eIdx : ℕ) :
    zeroBitsCount (w + 1) eIdx =
      zeroBitsCount w eIdx + if eIdx.testBit w then 0 else 1 := by
  unfold zeroBitsCount
  rw [List.finRange_succ_last, List.filter_append, List.length_append]
  congr 1
  · rw [List.filter_map, List.length_map]; rfl
  · simp only [List.filter_cons, List.filter_nil, Fin.val_last]
    by_cases hbit : eIdx.testBit w = true <;> simp [hbit]

lemma zeroBitsCount_le (w eIdx : ℕ) : zeroBitsCount w eIdx ≤ w := by
  unfold zeroBitsCount
  exact (List.length_filter_le _ _).trans (by simp)

lemma totalZeroBits_le (w start len : ℕ) : totalZeroBits w start len ≤ len * w := by
  induction len generalizing start with
  | zero => simp [totalZeroBits]
  | succ len ih =>
    unfold totalZeroBits
    rw [List.range'_succ, List.map_cons, List.sum_cons]
    have h1 := zeroBitsCount_le w start
    have h2 := ih (start + 1)
    unfold totalZeroBits at h2
    nlinarith

lemma svFlipZeroBitsPrefix_length (n h eIdx k : ℕ) (hk : k ≤ 2 * h) :
    (svFlipZeroBitsPrefix n h eIdx k hk).length = zeroBitsCount k eIdx := by
  induction k with
  | zero => simp [svFlipZeroBitsPrefix, zeroBitsCount]
  | succ k ih =>
    have hsplit : svFlipZeroBitsPrefix n h eIdx (k + 1) hk =
        svFlipZeroBitsPrefix n h eIdx k (by omega) ++
          (if eIdx.testBit k then [] else [g2X (svAddr n h ⟨k, by omega⟩)]) := by
      unfold svFlipZeroBitsPrefix
      rw [List.finRange_succ_last, List.filterMap_append]
      congr 1
      · rw [List.filterMap_map]; rfl
      · simp only [List.filterMap_cons, List.filterMap_nil, Fin.val_last]
        cases eIdx.testBit k <;> simp
    rw [hsplit, List.length_append, ih (by omega), zeroBitsCount_succ]
    cases eIdx.testBit k <;> simp

lemma svFlipZeroBits_length (n h eIdx : ℕ) :
    (svFlipZeroBits n h eIdx).length = zeroBitsCount (2 * h) eIdx :=
  svFlipZeroBitsPrefix_length n h eIdx (2 * h) le_rfl

lemma svLadderUp_length (n h : ℕ) (hh : 1 ≤ h) :
    (svLadderUp n h hh).length = 2 * h - 1 := by
  unfold svLadderUp svLadderUpPrefix
  simp only [List.length_cons, List.length_map, List.length_finRange]
  omega

lemma svStep1_length (n h : ℕ) : (svStep1 n h).length = h := by
  simp [svStep1, svStep1Prefix]

lemma svEdgeGadget_length (n h : ℕ) (hh : 1 ≤ h) (eIdx : ℕ) (u v : Fin n) :
    (svEdgeGadget n h hh eIdx u v).length = 2 * zeroBitsCount (2 * h) eIdx + 4 * h + 4 := by
  unfold svEdgeGadget
  simp only [List.length_append, List.length_reverse, svFlipZeroBits_length, svLadderUp_length, svCSwap,
    List.length_cons, List.length_nil]
  omega

lemma svStep2From_length (n h : ℕ) (hh : 1 ≤ h) :
    ∀ (edges : List (Fin n × Fin n)) (idx : ℕ),
      (svStep2From n h hh idx edges).length =
        2 * totalZeroBits (2 * h) idx edges.length + edges.length * (4 * h + 4) := by
  intro edges
  induction edges with
  | nil => intro idx; simp [svStep2From, totalZeroBits]
  | cons e rest ih =>
    intro idx
    rcases e with ⟨u, v⟩
    simp only [svStep2From, List.length_append, svEdgeGadget_length, ih (idx + 1), List.length_cons]
    have htz : totalZeroBits (2 * h) idx (rest.length + 1) =
        zeroBitsCount (2 * h) idx + totalZeroBits (2 * h) (idx + 1) rest.length := by
      unfold totalZeroBits
      rw [List.range'_succ, List.map_cons, List.sum_cons]
    rw [htz]; ring

lemma singletVerifierG2_gates_length (n : ℕ) (edges : List (Fin n × Fin n)) (h : ℕ) (hh : 1 ≤ h) :
    (singletVerifierG2 n edges h hh).gates.length =
      h + 2 * totalZeroBits (2 * h) 0 edges.length + edges.length * (4 * h + 4) + 3 := by
  change (svStep1 n h ++ svStep2 n h hh edges ++ svStep3 n h hh).length = _
  simp only [List.length_append, svStep1_length, svStep2, svStep2From_length, svStep3,
    List.length_cons, List.length_nil]
  ring

lemma majParallelGates_length (V : Verifier gatesG2) (R : ℕ) :
    (majParallelGates V R).length = R * V.gates.length := by
  unfold majParallelGates
  rw [List.length_flatMap]
  simp

lemma majLayerGates_length (V : Verifier gatesG2) (R : ℕ) (i : Fin R) :
    (majLayerGates V R i).length = 3 * R + 2 := by
  unfold majLayerGates
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatMap,
    List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  ring

lemma majReadoutGates_length (V : Verifier gatesG2) (R thresh : ℕ) (hthr : thresh ≤ R + 1) :
    (majReadoutGates V R thresh).length = R + 1 - thresh := by
  unfold majReadoutGates
  rw [List.length_map]
  have hfilt : ((List.finRange (R + 1)).filter fun k => decide (thresh ≤ k.val)).map Fin.val =
      List.range' thresh (R + 1 - thresh) 1 := by
    have h1 : ∀ (m : ℕ),
        ((List.finRange m).filter fun k => decide (thresh ≤ k.val)).map Fin.val =
          List.range' thresh (m - thresh) 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.finRange_succ_last, List.filter_append, List.map_append,
            List.filter_map, List.map_map]
        have hleft : List.map (Fin.val ∘ Fin.castSucc)
            (List.filter ((fun k => decide (thresh ≤ k.val)) ∘ Fin.castSucc) (List.finRange m)) =
            List.range' thresh (m - thresh) 1 := by
          simp only [Function.comp_def, Fin.val_castSucc]
          exact ih
        rw [hleft]
        simp only [List.filter_cons, List.filter_nil, Fin.val_last]
        by_cases htm : thresh ≤ m
        · simp only [htm, decide_true, ↓reduceIte, List.map_cons, List.map_nil]
          have hsub : m + 1 - thresh = (m - thresh) + 1 := by omega
          rw [hsub, List.range'_concat]
          simp [show thresh + (m - thresh) = m by omega]
        · simp only [htm, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_nil,
            List.append_nil]
          have h0a : m - thresh = 0 := by omega
          have h0b : m + 1 - thresh = 0 := by omega
          rw [h0a, h0b]
    exact h1 (R + 1)
  have hlen := congrArg List.length hfilt
  simpa using hlen

lemma thresholdVerifierG2_gates_length (V : Verifier gatesG2) (R thresh : ℕ) (hthr : thresh ≤ R + 1) :
    (thresholdVerifierG2 V R thresh).gates.length =
      R * V.gates.length + 1 + R * (3 * R + 2) + (R + 1 - thresh) := by
  change (majParallelGates V R ++ majPostGates V R thresh).length = _
  unfold majPostGates
  simp only [List.length_append, majParallelGates_length, List.length_cons, List.length_nil,
    List.length_flatMap, majReadoutGates_length V R thresh hthr]
  have hsum : ((List.finRange R).map fun i => (majLayerGates V R i).length).sum = R * (3 * R + 2) := by
    simp [majLayerGates_length]
  rw [hsum]; omega

/-! ### 5.2: Low-Level Gate & Constant Emitters -/

/-- Emit `trivRejectVerifier.encode = [false, true, false, false, false]`. -/
def emitTrivRejectProg : RAMProg 40 :=
  seqList [
    emitBitProg false rTmp5,
    emitBitProg true rTmp5,
    emitBitProg false rTmp5,
    emitBitProg false rTmp5,
    emitBitProg false rTmp5
  ]

lemma emitTrivRejectProg_hspec {s : RAMState 40} {V M : ℕ}
    (hs : ValBounded s V M) (hV1 : 1 ≤ V) :
    HSpec emitTrivRejectProg s
      (fun s' => s'.out = s.out ++ trivRejectVerifier.encode) 10 V M := by
  unfold emitTrivRejectProg seqList
  refine HSpec.seq_bound (k1 := 2) (k2 := 8) (by omega) (emitBitProg_hspec hs hV1) fun s1 h1 hb1 => ?_
  refine HSpec.seq_bound (k1 := 2) (k2 := 6) (by omega) (emitBitProg_hspec hb1 hV1) fun s2 h2 hb2 => ?_
  refine HSpec.seq_bound (k1 := 2) (k2 := 4) (by omega) (emitBitProg_hspec hb2 hV1) fun s3 h3 hb3 => ?_
  refine HSpec.seq_bound (k1 := 2) (k2 := 2) (by omega) (emitBitProg_hspec hb3 hV1) fun s4 h4 hb4 => ?_
  refine (emitBitProg_hspec hb4 hV1).weaken ?_ le_rfl le_rfl le_rfl
  intro s5 h5 _
  rw [h5.2.2.2, h4.2.2.2, h3.2.2.2, h2.2.2.2, h1.2.2.2, trivRejectVerifier_encode]
  simp [List.append_assoc]

/-- Emit `trivAcceptVerifier.encode = [false, true, false, false, true, false, false, false]`. -/
def emitTrivAcceptProg : RAMProg 40 :=
  seqList [
    emitBitProg false rTmp5,
    emitBitProg true rTmp5,
    emitBitProg false rTmp5,
    emitBitProg false rTmp5,
    emitBitProg true rTmp5,
    emitBitProg false rTmp5,
    emitBitProg false rTmp5,
    emitBitProg false rTmp5
  ]

lemma emitTrivAcceptProg_hspec {s : RAMState 40} {V M : ℕ}
    (hs : ValBounded s V M) (hV1 : 1 ≤ V) :
    HSpec emitTrivAcceptProg s
      (fun s' => s'.out = s.out ++ trivAcceptVerifier.encode) 16 V M := by
  unfold emitTrivAcceptProg seqList
  refine HSpec.seq_bound (k1 := 2) (k2 := 14) (by omega) (emitBitProg_hspec hs hV1) fun s1 h1 hb1 => ?_
  refine HSpec.seq_bound (k1 := 2) (k2 := 12) (by omega) (emitBitProg_hspec hb1 hV1) fun s2 h2 hb2 => ?_
  refine HSpec.seq_bound (k1 := 2) (k2 := 10) (by omega) (emitBitProg_hspec hb2 hV1) fun s3 h3 hb3 => ?_
  refine HSpec.seq_bound (k1 := 2) (k2 := 8) (by omega) (emitBitProg_hspec hb3 hV1) fun s4 h4 hb4 => ?_
  refine HSpec.seq_bound (k1 := 2) (k2 := 6) (by omega) (emitBitProg_hspec hb4 hV1) fun s5 h5 hb5 => ?_
  refine HSpec.seq_bound (k1 := 2) (k2 := 4) (by omega) (emitBitProg_hspec hb5 hV1) fun s6 h6 hb6 => ?_
  refine HSpec.seq_bound (k1 := 2) (k2 := 2) (by omega) (emitBitProg_hspec hb6 hV1) fun s7 h7 hb7 => ?_
  refine (emitBitProg_hspec hb7 hV1).weaken ?_ le_rfl le_rfl le_rfl
  intro s8 h8 _
  rw [h8.2.2.2, h7.2.2.2, h6.2.2.2, h5.2.2.2, h4.2.2.2, h3.2.2.2, h2.2.2.2, h1.2.2.2, trivAcceptVerifier_encode]
  simp [List.append_assoc]

/-- Emit a 1-target gate `(g, w1)` using scratch `rTmp4, rTmp5`. -/
def emitGate1Prog (g : ℕ) (w1 : Reg) : RAMProg 40 :=
  seqList [emitConstUnaryProg g rTmp4 rTmp5, emitUnaryProg w1 rTmp4 rTmp5]

/-- Emit a 2-target gate `(g, w1, w2)` using scratch `rTmp4, rTmp5`. -/
def emitGate2Prog (g : ℕ) (w1 w2 : Reg) : RAMProg 40 :=
  seqList [emitConstUnaryProg g rTmp4 rTmp5, emitUnaryProg w1 rTmp4 rTmp5, emitUnaryProg w2 rTmp4 rTmp5]

/-- Emit a 3-target gate `(g, w1, w2, w3)` using scratch `rTmp4, rTmp5`. -/
def emitGate3Prog (g : ℕ) (w1 w2 w3 : Reg) : RAMProg 40 :=
  seqList [
    emitConstUnaryProg g rTmp4 rTmp5,
    emitUnaryProg w1 rTmp4 rTmp5,
    emitUnaryProg w2 rTmp4 rTmp5,
    emitUnaryProg w3 rTmp4 rTmp5
  ]

lemma emitGate1Prog_hspec {g : ℕ} {w1 : Reg} (hw14 : w1 ≠ rTmp4) (hw15 : w1 ≠ rTmp5)
    {s : RAMState 40} {V M : ℕ} (hs : ValBounded s V M) (hg : g ≤ 3) (hV3 : 3 ≤ V) :
    HSpec (emitGate1Prog g w1) s
      (fun s' => (∀ r, r ≠ rTmp4 → r ≠ rTmp5 → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧
        s'.out = s.out ++ encNat g ++ encNat (s.regs w1))
      (3 * V + 20) V M := by
  unfold emitGate1Prog seqList
  refine HSpec.seq_bound (k1 := 3 * g + 6) (k2 := 3 * s.regs w1 + 5) (by have := hs.1 w1; omega)
    (emitConstUnaryProg_hspec (by decide) hs (by omega) (by omega)) fun s1 h1 hb1 => ?_
  have hw1_eq : s1.regs w1 = s.regs w1 := h1.1 w1 hw14 hw15
  refine (emitUnaryProg_hspec (src := w1) (by decide) hb1 (by omega)).weaken ?_ (by omega) le_rfl le_rfl
  intro s2 h2 _
  refine ⟨fun r hr4 hr5 => (h2.1 r hr4 hr5).trans (h1.1 r hr4 hr5),
    h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, ?_⟩
  rw [h2.2.2.2, h1.2.2.2, hw1_eq]

lemma emitGate2Prog_hspec {g : ℕ} {w1 w2 : Reg}
    (hw14 : w1 ≠ rTmp4) (hw15 : w1 ≠ rTmp5) (hw24 : w2 ≠ rTmp4) (hw25 : w2 ≠ rTmp5)
    {s : RAMState 40} {V M : ℕ} (hs : ValBounded s V M) (hg : g ≤ 3) (hV3 : 3 ≤ V) :
    HSpec (emitGate2Prog g w1 w2) s
      (fun s' => (∀ r, r ≠ rTmp4 → r ≠ rTmp5 → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧
        s'.out = s.out ++ encNat g ++ encNat (s.regs w1) ++ encNat (s.regs w2))
      (6 * V + 25) V M := by
  unfold emitGate2Prog seqList
  have hle1 := hs.1 w1
  have hle2 := hs.1 w2
  refine HSpec.seq_bound (k1 := 3 * g + 6) (k2 := 6 * V + 10) (by omega)
    (emitConstUnaryProg_hspec (by decide) hs (by omega) (by omega)) fun s1 h1 hb1 => ?_
  have hw1_eq : s1.regs w1 = s.regs w1 := h1.1 w1 hw14 hw15
  refine HSpec.seq_bound (k1 := 3 * s.regs w1 + 5) (k2 := 3 * s.regs w2 + 5) (by omega)
    ((emitUnaryProg_hspec (src := w1) (by decide) hb1 (by omega)).weaken (fun _ h _ => h) (by rw [hw1_eq]) le_rfl le_rfl)
    fun s2 h2 hb2 => ?_
  have hw2_eq : s2.regs w2 = s.regs w2 := (h2.1 w2 hw24 hw25).trans (h1.1 w2 hw24 hw25)
  refine (emitUnaryProg_hspec (src := w2) (by decide) hb2 (by omega)).weaken ?_ (by rw [hw2_eq]) le_rfl le_rfl
  intro s3 h3 _
  refine ⟨fun r hr4 hr5 => (h3.1 r hr4 hr5).trans ((h2.1 r hr4 hr5).trans (h1.1 r hr4 hr5)),
    h3.2.1.trans (h2.2.1.trans h1.2.1), h3.2.2.1.trans (h2.2.2.1.trans h1.2.2.1), ?_⟩
  rw [h3.2.2.2, h2.2.2.2, h1.2.2.2, hw1_eq, hw2_eq]

lemma emitGate3Prog_hspec {g : ℕ} {w1 w2 w3 : Reg}
    (hw14 : w1 ≠ rTmp4) (hw15 : w1 ≠ rTmp5) (hw24 : w2 ≠ rTmp4) (hw25 : w2 ≠ rTmp5)
    (hw34 : w3 ≠ rTmp4) (hw35 : w3 ≠ rTmp5)
    {s : RAMState 40} {V M : ℕ} (hs : ValBounded s V M) (hg : g ≤ 3) (hV3 : 3 ≤ V) :
    HSpec (emitGate3Prog g w1 w2 w3) s
      (fun s' => (∀ r, r ≠ rTmp4 → r ≠ rTmp5 → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧
        s'.out = s.out ++ encNat g ++ encNat (s.regs w1) ++ encNat (s.regs w2) ++ encNat (s.regs w3))
      (9 * V + 30) V M := by
  unfold emitGate3Prog seqList
  have hle1 := hs.1 w1
  have hle2 := hs.1 w2
  have hle3 := hs.1 w3
  refine HSpec.seq_bound (k1 := 3 * g + 6) (k2 := 9 * V + 15) (by omega)
    (emitConstUnaryProg_hspec (by decide) hs (by omega) (by omega)) fun s1 h1 hb1 => ?_
  have hw1_eq : s1.regs w1 = s.regs w1 := h1.1 w1 hw14 hw15
  refine HSpec.seq_bound (k1 := 3 * s.regs w1 + 5) (k2 := 6 * V + 10) (by omega)
    ((emitUnaryProg_hspec (src := w1) (by decide) hb1 (by omega)).weaken (fun _ h _ => h) (by rw [hw1_eq]) le_rfl le_rfl)
    fun s2 h2 hb2 => ?_
  have hw2_eq : s2.regs w2 = s.regs w2 := (h2.1 w2 hw24 hw25).trans (h1.1 w2 hw24 hw25)
  refine HSpec.seq_bound (k1 := 3 * s.regs w2 + 5) (k2 := 3 * s.regs w3 + 5) (by omega)
    ((emitUnaryProg_hspec (src := w2) (by decide) hb2 (by omega)).weaken (fun _ h _ => h) (by rw [hw2_eq]) le_rfl le_rfl)
    fun s3 h3 hb3 => ?_
  have hw3_eq : s3.regs w3 = s.regs w3 :=
    (h3.1 w3 hw34 hw35).trans ((h2.1 w3 hw34 hw35).trans (h1.1 w3 hw34 hw35))
  refine (emitUnaryProg_hspec (src := w3) (by decide) hb3 (by omega)).weaken ?_ (by rw [hw3_eq]) le_rfl le_rfl
  intro s4 h4 _
  refine ⟨fun r hr4 hr5 => (h4.1 r hr4 hr5).trans ((h3.1 r hr4 hr5).trans ((h2.1 r hr4 hr5).trans (h1.1 r hr4 hr5))),
    h4.2.1.trans (h3.2.1.trans (h2.2.1.trans h1.2.1)),
    h4.2.2.1.trans (h3.2.2.1.trans (h2.2.2.1.trans h1.2.2.1)), ?_⟩
  rw [h4.2.2.2, h3.2.2.2, h2.2.2.2, h1.2.2.2, hw1_eq, hw2_eq, hw3_eq]

/-! ### 5.3: Computing `chooseH`, `totalZeroBits`, Parameters, and Header -/

/-- Compute `rH := chooseH (s.regs rE)` and `rK := 4 ^ rH`. Modifies only `[rH, rK, rTmp1, rTmp2]`. -/
def chooseHProg : RAMProg 40 :=
  seqList [
    .setConst rH 1,
    .setConst rK 4,
    .lt rK rE rTmp2,
    .whileNz rTmp2 (seqList [
      .setConst rTmp1 1,
      .add rH rTmp1 rH,
      .setConst rTmp1 4,
      .mul rTmp1 rK rK,
      .lt rK rE rTmp2
    ])
  ]

private lemma chooseHLoop_ram_hspec {m V M : ℕ} (hVm : 4 * m + 4 ≤ V) :
    ∀ (fuel h K : ℕ) (s : RAMState 40),
      ValBounded s V M →
      K = 4 ^ h → 1 ≤ h → m ≤ K + 3 * fuel →
      s.regs rE = m → s.regs rH = h → s.regs rK = K →
      s.regs rTmp2 = (if K < m then 1 else 0) →
      HSpec (.whileNz rTmp2 (seqList [
        .setConst rTmp1 1, .add rH rTmp1 rH, .setConst rTmp1 4, .mul rTmp1 rK rK, .lt rK rE rTmp2])) s
        (fun s' => OnlyRegs s s' [rH, rK, rTmp1, rTmp2] ∧
          s'.regs rH = chooseHLoop fuel h K m ∧ s'.regs rK = 4 ^ chooseHLoop fuel h K m)
        (6 * fuel + 1) V M := by
  intro fuel
  induction fuel with
  | zero =>
    intro h K s hs hK _ hle _ hH hKr hT2
    have hge : ¬(K < m) := by omega
    have hT2_0 : s.regs rTmp2 = 0 := by rw [hT2]; simp [hge]
    refine (HSpec.whileNz_false rTmp2 _ hs hT2_0).weaken ?_ (by omega) le_rfl le_rfl
    intro s' h' _; rw [h']
    exact ⟨OnlyRegs.refl s _, hH, hKr.trans hK⟩
  | succ fuel ih =>
    intro h K s hs hK hh hle hE hH hKr hT2
    by_cases hlt : K < m
    · have hT2_1 : s.regs rTmp2 = 1 := by rw [hT2]; simp [hlt]
      have hK4 : 4 ≤ K := by
        have : 4 ^ 1 ≤ 4 ^ h := Nat.pow_le_pow_right (by omega) hh
        omega
      have h4K_le : 4 * K ≤ V := by omega
      have hH_lt : h < K := by
        rw [hK]
        have : ∀ k, k < 4 ^ k := fun k => by
          induction k with
          | zero => norm_num
          | succ k ihk => rw [pow_succ]; omega
        exact this h
      have hbody : HSpec (seqList [
          .setConst rTmp1 1, .add rH rTmp1 rH, .setConst rTmp1 4, .mul rTmp1 rK rK, .lt rK rE rTmp2]) s
          (fun s' => OnlyRegs s s' [rH, rK, rTmp1, rTmp2] ∧
            s'.regs rH = h + 1 ∧ s'.regs rK = 4 * K ∧ s'.regs rTmp2 = if 4 * K < m then 1 else 0)
          5 V M := by
        unfold seqList
        refine HSpec.seq_bound (k1 := 1) (k2 := 4) (by omega) (HSpec.setConst hs (by omega)) fun s1 h1 hb1 => ?_
        refine HSpec.seq_bound (k1 := 1) (k2 := 3) (by omega)
          (HSpec.add hb1 (by subst h1; simp [RAMState.setReg, show rH ≠ rTmp1 by decide, hH]; omega))
          fun s2 h2 hb2 => ?_
        refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega) (HSpec.setConst hb2 (by omega)) fun s3 h3 hb3 => ?_
        refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
          (HSpec.mul hb3 (by subst h3; subst h2; subst h1; simp [hKr]; omega)) fun s4 h4 hb4 => ?_
        refine (HSpec.lt hb4 (by omega)).weaken ?_ le_rfl le_rfl le_rfl
        intro s5 h5 _; subst h5; subst h4; subst h3; subst h2; subst h1
        refine ⟨⟨fun r hr => ?_, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          rcases hr with ⟨hrH, hrK, hr1, hr2⟩
          simp [RAMState.setReg, Function.update_of_ne, hrH, hrK, hr1, hr2]
        · simp [hH]
        · simp [hKr]
        · simp [hKr, hE]
      refine (HSpec.whileNz_true (k2 := 6 * fuel + 1) (hc := by omega) hbody fun s' h' hb' => ?_).weaken
        (fun _ h _ => h) (by omega) le_rfl le_rfl
      have hs'_E : s'.regs rE = m := by rw [h'.1.1 rE (by decide), hE]
      refine (ih (h + 1) (4 * K) s' hb' (by rw [hK, pow_succ']) (by omega) (by omega)
        hs'_E h'.2.1 h'.2.2.1 h'.2.2.2).weaken ?_ le_rfl le_rfl le_rfl
      intro sf hf _
      refine ⟨(h'.1.trans hf.1).subset (by intro r hr; simp at hr ⊢; tauto), ?_, ?_⟩
      · simp [chooseHLoop, hlt, hf.2.1]
      · simp [chooseHLoop, hlt, hf.2.2]
    · have hT2_0 : s.regs rTmp2 = 0 := by rw [hT2]; simp [hlt]
      refine (HSpec.whileNz_false rTmp2 _ hs hT2_0).weaken ?_ (by omega) le_rfl le_rfl
      intro s' h' _; rw [h']
      refine ⟨OnlyRegs.refl s _, ?_, ?_⟩
      · dsimp only [chooseHLoop]; rw [if_neg hlt]; exact hH
      · dsimp only [chooseHLoop]; rw [if_neg hlt, hKr, hK]

lemma chooseHProg_hspec {m V M : ℕ} {s : RAMState 40}
    (hs : ValBounded s V M) (hVm : 4 * m + 4 ≤ V) (hE : s.regs rE = m) :
    HSpec chooseHProg s
      (fun s' => OnlyRegs s s' [rH, rK, rTmp1, rTmp2] ∧
        s'.regs rH = chooseH m ∧ s'.regs rK = 4 ^ chooseH m)
      (6 * m + 4) V M := by
  unfold chooseHProg seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := 6 * m + 3) (by omega) (HSpec.setConst hs (by omega)) fun s1 h1 hb1 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 6 * m + 2) (by omega) (HSpec.setConst hb1 (by omega)) fun s2 h2 hb2 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 6 * m + 1) (by omega) (HSpec.lt hb2 (by omega)) fun s3 h3 hb3 => ?_
  have h3_keep : OnlyRegs s s3 [rH, rK, rTmp1, rTmp2] := by
    subst h3; subst h2; subst h1
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rcases hr with ⟨hrH, hrK, _, hr2⟩
    simp [RAMState.setReg, Function.update_of_ne, hrH, hrK, hr2]
  have hs3_E : s3.regs rE = m := by rw [h3_keep.1 rE (by decide), hE]
  have hs3_H : s3.regs rH = 1 := by subst h3; subst h2; subst h1; simp
  have hs3_K : s3.regs rK = 4 := by subst h3; subst h2; subst h1; simp
  have hs3_T2 : s3.regs rTmp2 = if 4 < m then 1 else 0 := by subst h3; subst h2; subst h1; simp [hE]
  refine (chooseHLoop_ram_hspec hVm m 1 4 s3 hb3 (by norm_num) le_rfl (by omega)
    hs3_E hs3_H hs3_K hs3_T2).weaken ?_ le_rfl le_rfl le_rfl
  intro sf hf _
  exact ⟨(h3_keep.trans hf.1).subset (by intro r hr; simp at hr ⊢; tauto), hf.2.1, hf.2.2⟩

/-- Add `zeroBitsCount (2 * rH) (s.regs rEdge)` to `rZCnt`.
    Modifies `[rZCnt, rT, rJ, rTmp1, rTmp2, rTmp3]`. -/
def countZeroBitsOneProg : RAMProg 40 :=
  seqList [
    .setConst rT 0,
    .copy rEdge rJ,
    .add rH rH rTmp3,
    .lt rT rTmp3 rTmp2,
    .whileNz rTmp2 (seqList [
      .setConst rTmp1 2,
      .mod rJ rTmp1 rTmp2,
      .ifNz rTmp2 .skip (seqList [.setConst rTmp1 1, .add rZCnt rTmp1 rZCnt]),
      .setConst rTmp1 2,
      .div rJ rTmp1 rJ,
      .setConst rTmp1 1,
      .add rT rTmp1 rT,
      .lt rT rTmp3 rTmp2
    ])
  ]

private lemma countZeroBitsOneLoop_hspec {h eIdx V M : ℕ} (hV2h : 2 * h + 2 ≤ V) :
    ∀ (rem t acc : ℕ) (s : RAMState 40),
      ValBounded s V M →
      t + rem = 2 * h → acc + 2 * h ≤ V →
      s.regs rT = t → s.regs rJ = eIdx / 2 ^ t → s.regs rTmp3 = 2 * h →
      s.regs rZCnt = acc + zeroBitsCount t eIdx →
      s.regs rTmp2 = (if t < 2 * h then 1 else 0) →
      HSpec (.whileNz rTmp2 (seqList [
        .setConst rTmp1 2, .mod rJ rTmp1 rTmp2,
        .ifNz rTmp2 .skip (seqList [.setConst rTmp1 1, .add rZCnt rTmp1 rZCnt]),
        .setConst rTmp1 2, .div rJ rTmp1 rJ, .setConst rTmp1 1, .add rT rTmp1 rT,
        .lt rT rTmp3 rTmp2])) s
        (fun s' => OnlyRegs s s' [rZCnt, rT, rJ, rTmp1, rTmp2] ∧
          s'.regs rZCnt = acc + zeroBitsCount (2 * h) eIdx)
        (12 * rem + 1) V M := by
  intro rem
  induction rem with
  | zero =>
    intro t acc s hs ht _ _ _ _ hZ hT2
    have hteq : t = 2 * h := by omega
    subst hteq
    have hT2_0 : s.regs rTmp2 = 0 := by rw [hT2]; simp
    refine (HSpec.whileNz_false rTmp2 _ hs hT2_0).weaken ?_ (by omega) le_rfl le_rfl
    intro s' h' _; rw [h']; exact ⟨OnlyRegs.refl s _, hZ⟩
  | succ rem ih =>
    intro t acc s hs ht haccV hT hJ hT3 hZ hT2
    have htlt : t < 2 * h := by omega
    have hT2_1 : s.regs rTmp2 = 1 := by rw [hT2]; simp [htlt]
    have hzc_le : zeroBitsCount t eIdx ≤ t := zeroBitsCount_le t eIdx
    have hbody : HSpec (seqList [
        .setConst rTmp1 2, .mod rJ rTmp1 rTmp2,
        .ifNz rTmp2 .skip (seqList [.setConst rTmp1 1, .add rZCnt rTmp1 rZCnt]),
        .setConst rTmp1 2, .div rJ rTmp1 rJ, .setConst rTmp1 1, .add rT rTmp1 rT,
        .lt rT rTmp3 rTmp2]) s
        (fun s' => OnlyRegs s s' [rZCnt, rT, rJ, rTmp1, rTmp2] ∧
          s'.regs rT = t + 1 ∧ s'.regs rJ = eIdx / 2 ^ (t + 1) ∧
          s'.regs rZCnt = acc + zeroBitsCount (t + 1) eIdx ∧
          s'.regs rTmp2 = if t + 1 < 2 * h then 1 else 0)
        11 V M := by
      unfold seqList
      refine HSpec.seq_bound (k1 := 1) (k2 := 10) (by omega) (HSpec.setConst hs (by omega)) fun s1 h1 hb1 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 9) (by omega) (HSpec.mod hb1) fun s2 h2 hb2 => ?_
      have hs2_mod : s2.regs rTmp2 = (eIdx / 2 ^ t) % 2 := by
        subst h2; subst h1; simp [hJ]
      have hs2_Z : s2.regs rZCnt = acc + zeroBitsCount t eIdx := by subst h2; subst h1; simp [hZ]
      have hs2_J : s2.regs rJ = eIdx / 2 ^ t := by subst h2; subst h1; simp [hJ]
      have hs2_T : s2.regs rT = t := by subst h2; subst h1; simp [hT]
      have hs2_T3 : s2.regs rTmp3 = 2 * h := by subst h2; subst h1; simp [hT3]
      have hs2_keep : OnlyRegs s s2 [rTmp1, rTmp2] := by
        subst h2; subst h1
        refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2]
      have hif : HSpec (.ifNz rTmp2 .skip (seqList [.setConst rTmp1 1, .add rZCnt rTmp1 rZCnt])) s2
          (fun s3 => OnlyRegs s2 s3 [rZCnt, rTmp1] ∧
            s3.regs rZCnt = acc + zeroBitsCount (t + 1) eIdx) 4 V M := by
        have htb := testBit_eq_mod_two eIdx t
        by_cases hmod : (eIdx / 2 ^ t) % 2 = 0
        · have hbit : eIdx.testBit t = false := by rw [htb, hmod]; decide
          have hcond : s2.regs rTmp2 = 0 := hs2_mod.trans hmod
          refine (HSpec.ifNz_false (k := 2) rTmp2 _ _ hcond ?_).weaken (fun _ h _ => h) (by omega) le_rfl le_rfl
          unfold seqList
          refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega) (HSpec.setConst hb2 (by omega)) fun s2a h2a hb2a => ?_
          have hadd : s2a.regs rZCnt + s2a.regs rTmp1 ≤ V := by
            subst h2a; simp [hs2_Z]; omega
          refine (HSpec.add hb2a hadd).weaken ?_ le_rfl le_rfl le_rfl
          intro s3 h3 _; subst h3; subst h2a
          refine ⟨⟨fun r hr => ?_, rfl, rfl, rfl⟩, ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
            simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2]
          · simp [hs2_Z, zeroBitsCount_succ, hbit]; omega
        · have hmod1 : (eIdx / 2 ^ t) % 2 = 1 := by have := Nat.mod_lt (eIdx / 2 ^ t) (by omega : 0 < 2); omega
          have hbit : eIdx.testBit t = true := by rw [htb, hmod1]; decide
          have hcond : s2.regs rTmp2 ≠ 0 := by rw [hs2_mod]; omega
          refine (HSpec.ifNz_true rTmp2 _ _ hcond (HSpec.skip hb2)).weaken ?_ (by omega) le_rfl le_rfl
          intro s3 h3 _; rw [h3]
          exact ⟨OnlyRegs.refl s2 _, by simp [hs2_Z, zeroBitsCount_succ, hbit]⟩
      refine HSpec.seq_bound (k1 := 4) (k2 := 5) (by omega) hif fun s3 h3 hb3 => ?_
      have hs3_J : s3.regs rJ = eIdx / 2 ^ t := by rw [h3.1.1 rJ (by decide), hs2_J]
      have hs3_T : s3.regs rT = t := by rw [h3.1.1 rT (by decide), hs2_T]
      have hs3_T3 : s3.regs rTmp3 = 2 * h := by rw [h3.1.1 rTmp3 (by decide), hs2_T3]
      refine HSpec.seq_bound (k1 := 1) (k2 := 4) (by omega) (HSpec.setConst hb3 (by omega)) fun s4 h4 hb4 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 3) (by omega) (HSpec.div hb4) fun s5 h5 hb5 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega) (HSpec.setConst hb5 (by omega)) fun s6 h6 hb6 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
        (HSpec.add hb6 (by subst h6; subst h5; subst h4; simp [hs3_T]; omega)) fun s7 h7 hb7 => ?_
      refine (HSpec.lt hb7 (by omega)).weaken ?_ le_rfl le_rfl le_rfl
      intro s8 h8 _
      have hs38 : OnlyRegs s3 s8 [rT, rJ, rTmp1, rTmp2] := by
        subst h8; subst h7; subst h6; subst h5; subst h4
        refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨hrT, hrJ, hr1, hr2⟩
        simp [RAMState.setReg, Function.update_of_ne, hrT, hrJ, hr1, hr2]
      refine ⟨((hs2_keep.trans h3.1).trans hs38).subset (by intro r hr; simp at hr ⊢; tauto), ?_, ?_, ?_, ?_⟩
      · subst h8; subst h7; subst h6; subst h5; subst h4; simp [hs3_T]
      · subst h8; subst h7; subst h6; subst h5; subst h4; simp [hs3_J, div_two_pow_succ]
      · rw [hs38.1 rZCnt (by decide), h3.2]
      · subst h8; subst h7; subst h6; subst h5; subst h4; simp [hs3_T, hs3_T3]
    refine (HSpec.whileNz_true (k2 := 12 * rem + 1) (hc := by omega) hbody fun s' h' hb' => ?_).weaken
      (fun _ h _ => h) (by omega) le_rfl le_rfl
    have hs'_T3 : s'.regs rTmp3 = 2 * h := by rw [h'.1.1 rTmp3 (by decide), hT3]
    refine (ih (t + 1) acc s' hb' (by omega) (by omega) h'.2.1 h'.2.2.1 hs'_T3 h'.2.2.2.1 h'.2.2.2.2).weaken
      ?_ le_rfl le_rfl le_rfl
    intro sf hf _
    exact ⟨(h'.1.trans hf.1).subset (by intro r hr; simp at hr ⊢; tauto), hf.2⟩

lemma countZeroBitsOneProg_hspec {h eIdx acc V M : ℕ} {s : RAMState 40}
    (hs : ValBounded s V M) (hV2h : 2 * h + 2 ≤ V) (haccV : acc + 2 * h ≤ V)
    (hH : s.regs rH = h) (hEdge : s.regs rEdge = eIdx) (hZ : s.regs rZCnt = acc) :
    HSpec countZeroBitsOneProg s
      (fun s' => OnlyRegs s s' [rZCnt, rT, rJ, rTmp1, rTmp2, rTmp3] ∧
        s'.regs rZCnt = acc + zeroBitsCount (2 * h) eIdx)
      (24 * h + 5) V M := by
  unfold countZeroBitsOneProg seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := 24 * h + 4) (by omega) (HSpec.setConst hs (by omega)) fun s1 h1 hb1 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 24 * h + 3) (by omega) (HSpec.copy hb1) fun s2 h2 hb2 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 24 * h + 2) (by omega)
    (HSpec.add hb2 (by subst h2; subst h1; simp [hH]; omega)) fun s3 h3 hb3 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 24 * h + 1) (by omega) (HSpec.lt hb3 (by omega)) fun s4 h4 hb4 => ?_
  have hs04 : OnlyRegs s s4 [rT, rJ, rTmp2, rTmp3] := by
    subst h4; subst h3; subst h2; subst h1
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rcases hr with ⟨hrT, hrJ, hr2, hr3⟩
    simp [RAMState.setReg, Function.update_of_ne, hrT, hrJ, hr2, hr3]
  have hs4_T : s4.regs rT = 0 := by subst h4; subst h3; subst h2; subst h1; simp
  have hs4_J : s4.regs rJ = eIdx / 2 ^ 0 := by subst h4; subst h3; subst h2; subst h1; simp [hEdge]
  have hs4_T3 : s4.regs rTmp3 = 2 * h := by subst h4; subst h3; subst h2; subst h1; simp [hH, two_mul]
  have hs4_Z : s4.regs rZCnt = acc + zeroBitsCount 0 eIdx := by
    rw [hs04.1 rZCnt (by decide), hZ]; simp [zeroBitsCount]
  have hs4_T2 : s4.regs rTmp2 = if 0 < 2 * h then 1 else 0 := by
    subst h4; subst h3; subst h2; subst h1; simp [hH, two_mul]
  refine (countZeroBitsOneLoop_hspec hV2h (2 * h) 0 acc s4 hb4 (by omega) haccV
    hs4_T hs4_J hs4_T3 hs4_Z hs4_T2).weaken ?_ (by omega) le_rfl le_rfl
  intro sf hf _
  exact ⟨(hs04.trans hf.1).subset (by intro r hr; simp at hr ⊢; tauto), hf.2⟩

/-- Compute `rZCnt := totalZeroBits (2 * rH) 0 rE`.
    Modifies `[rZCnt, rEdge, rT, rJ, rTmp1, rTmp2, rTmp3, rTmp4]`. -/
def countTotalZeroBitsProg : RAMProg 40 :=
  seqList [
    .setConst rZCnt 0,
    .setConst rEdge 0,
    .lt rEdge rE rTmp4,
    .whileNz rTmp4 (seqList [
      countZeroBitsOneProg,
      .setConst rTmp1 1,
      .add rEdge rTmp1 rEdge,
      .lt rEdge rE rTmp4
    ])
  ]

private lemma countTotalZeroBitsLoop_hspec {m h V M : ℕ}
    (hV2h : 2 * h + 2 ≤ V) (hVm : m * (2 * h) + m + 2 ≤ V) :
    ∀ (rem eIdx : ℕ) (s : RAMState 40),
      ValBounded s V M →
      eIdx + rem = m →
      s.regs rE = m → s.regs rH = h → s.regs rEdge = eIdx →
      s.regs rZCnt = totalZeroBits (2 * h) 0 eIdx →
      s.regs rTmp4 = (if eIdx < m then 1 else 0) →
      HSpec (.whileNz rTmp4 (seqList [
        countZeroBitsOneProg, .setConst rTmp1 1, .add rEdge rTmp1 rEdge, .lt rEdge rE rTmp4])) s
        (fun s' => OnlyRegs s s' [rZCnt, rEdge, rT, rJ, rTmp1, rTmp2, rTmp3, rTmp4] ∧
          s'.regs rZCnt = totalZeroBits (2 * h) 0 m)
        (rem * (24 * h + 9) + 1) V M := by
  intro rem
  induction rem with
  | zero =>
    intro eIdx s hs he _ _ _ hZ hT4
    have heq : eIdx = m := by omega
    subst heq
    have hT4_0 : s.regs rTmp4 = 0 := by rw [hT4]; simp
    refine (HSpec.whileNz_false rTmp4 _ hs hT4_0).weaken ?_ (by omega) le_rfl le_rfl
    intro s' h' _; rw [h']; exact ⟨OnlyRegs.refl s _, hZ⟩
  | succ rem ih =>
    intro eIdx s hs he hE hH hEdge hZ hT4
    have helt : eIdx < m := by omega
    have hT4_1 : s.regs rTmp4 = 1 := by rw [hT4]; simp [helt]
    have htz_le : totalZeroBits (2 * h) 0 eIdx + 2 * h ≤ V := by
      have h1 := totalZeroBits_le (2 * h) 0 eIdx
      have h2 : (eIdx + 1) * (2 * h) ≤ m * (2 * h) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have hbody : HSpec (seqList [
        countZeroBitsOneProg, .setConst rTmp1 1, .add rEdge rTmp1 rEdge, .lt rEdge rE rTmp4]) s
        (fun s' => OnlyRegs s s' [rZCnt, rEdge, rT, rJ, rTmp1, rTmp2, rTmp3, rTmp4] ∧
          s'.regs rEdge = eIdx + 1 ∧ s'.regs rZCnt = totalZeroBits (2 * h) 0 (eIdx + 1) ∧
          s'.regs rTmp4 = if eIdx + 1 < m then 1 else 0)
        (24 * h + 8) V M := by
      unfold seqList
      refine HSpec.seq_bound (k1 := 24 * h + 5) (k2 := 3) (by omega)
        (countZeroBitsOneProg_hspec hs hV2h htz_le hH hEdge hZ) fun s1 h1 hb1 => ?_
      have hs1_Edge : s1.regs rEdge = eIdx := by rw [h1.1.1 rEdge (by decide), hEdge]
      have hs1_E : s1.regs rE = m := by rw [h1.1.1 rE (by decide), hE]
      refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega) (HSpec.setConst hb1 (by omega)) fun s2 h2 hb2 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
        (HSpec.add hb2 (by subst h2; simp [hs1_Edge]; omega)) fun s3 h3 hb3 => ?_
      refine (HSpec.lt hb3 (by omega)).weaken ?_ le_rfl le_rfl le_rfl
      intro s4 h4 _
      have hs14 : OnlyRegs s1 s4 [rEdge, rTmp1, rTmp4] := by
        subst h4; subst h3; subst h2
        refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
      have htz_succ : totalZeroBits (2 * h) 0 (eIdx + 1) =
          totalZeroBits (2 * h) 0 eIdx + zeroBitsCount (2 * h) eIdx := by
        unfold totalZeroBits
        rw [List.range'_concat, List.map_append, List.sum_append]
        simp
      refine ⟨(h1.1.trans hs14).subset (by intro r hr; simp at hr ⊢; tauto), ?_, ?_, ?_⟩
      · subst h4; subst h3; subst h2; simp [hs1_Edge]
      · rw [hs14.1 rZCnt (by decide), h1.2, htz_succ]
      · subst h4; subst h3; subst h2; simp [hs1_Edge, hs1_E]
    refine (HSpec.whileNz_true (k2 := rem * (24 * h + 9) + 1) (hc := by omega) hbody fun s' h' hb' => ?_).weaken
      (fun _ h _ => h) (by nlinarith) le_rfl le_rfl
    have hs'_E : s'.regs rE = m := by rw [h'.1.1 rE (by decide), hE]
    have hs'_H : s'.regs rH = h := by rw [h'.1.1 rH (by decide), hH]
    refine (ih (eIdx + 1) s' hb' (by omega) hs'_E hs'_H h'.2.1 h'.2.2.1 h'.2.2.2).weaken
      ?_ le_rfl le_rfl le_rfl
    intro sf hf _
    exact ⟨(h'.1.trans hf.1).subset (by intro r hr; simp at hr ⊢; tauto), hf.2⟩

lemma countTotalZeroBitsProg_hspec {m h V M : ℕ} {s : RAMState 40}
    (hs : ValBounded s V M) (hV2h : 2 * h + 2 ≤ V) (hVm : m * (2 * h) + m + 2 ≤ V)
    (hE : s.regs rE = m) (hH : s.regs rH = h) :
    HSpec countTotalZeroBitsProg s
      (fun s' => OnlyRegs s s' [rZCnt, rEdge, rT, rJ, rTmp1, rTmp2, rTmp3, rTmp4] ∧
        s'.regs rZCnt = totalZeroBits (2 * h) 0 m)
      (m * (24 * h + 9) + 4) V M := by
  unfold countTotalZeroBitsProg seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := m * (24 * h + 9) + 3) (by omega)
    (HSpec.setConst hs (by omega)) fun s1 h1 hb1 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := m * (24 * h + 9) + 2) (by omega)
    (HSpec.setConst hb1 (by omega)) fun s2 h2 hb2 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := m * (24 * h + 9) + 1) (by omega)
    (HSpec.lt hb2 (by omega)) fun s3 h3 hb3 => ?_
  have hs03 : OnlyRegs s s3 [rZCnt, rEdge, rTmp4] := by
    subst h3; subst h2; subst h1
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
  have hs3_E : s3.regs rE = m := by rw [hs03.1 rE (by decide), hE]
  have hs3_H : s3.regs rH = h := by rw [hs03.1 rH (by decide), hH]
  have hs3_Edge : s3.regs rEdge = 0 := by subst h3; subst h2; subst h1; simp
  have hs3_Z : s3.regs rZCnt = totalZeroBits (2 * h) 0 0 := by
    subst h3; subst h2; subst h1; simp [totalZeroBits]
  have hs3_T4 : s3.regs rTmp4 = if 0 < m then 1 else 0 := by subst h3; subst h2; subst h1; simp [hE]
  refine (countTotalZeroBitsLoop_hspec hV2h hVm m 0 s3 hb3 (by omega)
    hs3_E hs3_H hs3_Edge hs3_Z hs3_T4).weaken ?_ le_rfl le_rfl le_rfl
  intro sf hf _
  exact ⟨(hs03.trans hf.1).subset (by intro r hr; simp at hr ⊢; tauto), hf.2⟩

/-- Helper: compute `rD := rK * rDenom`, `rR := 4 * rD * rD`. -/
def computeDRProg : RAMProg 40 :=
  seqList [.mul rK rDenom rD, .setConst rTmp2 4, .mul rTmp2 rD rTmp1, .mul rTmp1 rD rR]

/-- Helper: compute `rThr := 2 * rD * (rAp + rBp)`, `rAnc0 := 4 * rH + 3`. -/
def computeThrAncProg : RAMProg 40 :=
  seqList [
    .add rAp rBp rTmp1, .setConst rTmp2 2, .mul rTmp2 rD rTmp3, .mul rTmp3 rTmp1 rThr,
    .setConst rTmp1 4, .mul rTmp1 rH rTmp2, .setConst rTmp3 3, .add rTmp2 rTmp3 rAnc0
  ]

/-- Helper: compute `rG0 := rH + 2 * rZCnt + rE * (rAnc0 + 1) + 3`. -/
def computeG0Prog : RAMProg 40 :=
  seqList [
    .setConst rTmp1 1, .add rAnc0 rTmp1 rTmp2, .mul rE rTmp2 rTmp3,
    .add rZCnt rZCnt rTmp1, .add rH rTmp1 rG0, .add rG0 rTmp3 rG0,
    .setConst rTmp1 3, .add rG0 rTmp1 rG0
  ]

/-- Compute all main-branch parameters once `rMode = 2` is selected. -/
def computeMainParamsProg : RAMProg 40 :=
  seqList [
    .setConst rMode 2,
    chooseHProg,
    .ifNz rASign (.setConst rAp 0) (.copy rANum rAp),
    .lt rVal rBNum rTmp1,
    .ifNz rTmp1 (.copy rVal rBp) (.copy rBNum rBp),
    computeDRProg,
    computeThrAncProg,
    countTotalZeroBitsProg,
    computeG0Prog
  ]

/-- Branch-selection & parameter computation matching `qmcVerifierG2` on `some inst`.
    Sets `rMode = 0` (reject), `1` (accept), or `2` (main + all params populated). -/
def computeQMAParamsProg : RAMProg 40 :=
  seqList [
    .setConst rMode 0,
    .ifNz rDenom (seqList [
      .add rN rN rTmp1,
      .lt rTmp1 rE rTmp2,
      .ifNz rTmp2 .skip (seqList [
        .setConst rTmp1 0,
        .eq rBNum rTmp1 rTmp2,
        .add rBSign rTmp2 rTmp3,
        .ifNz rTmp3 (.setConst rMode 1) (seqList [
          .mul rE rDenom rVal,
          .setConst rTmp1 0,
          .eq rASign rTmp1 rTmp2,
          .lt rANum rVal rTmp3,
          .setConst rTmp1 1,
          .sub rTmp1 rTmp3 rTmp3,
          .mul rTmp2 rTmp3 rTmp4,
          .ifNz rTmp4 .skip (seqList [
            .lt rANum rBNum rTmp3,
            .setConst rTmp1 1,
            .sub rTmp1 rTmp3 rTmp3,
            .mul rTmp2 rTmp3 rTmp4,
            .ifNz rTmp4 .skip (.ifNz rE computeMainParamsProg .skip)
          ])
        ])
      ])
    ]) .skip
  ]

private lemma computeDRProg_hspec {K d V M : ℕ} {s : RAMState 40}
    (hs : ValBounded s V M) (hK : s.regs rK = K) (hd : s.regs rDenom = d)
    (h1 : 1 ≤ K * d) (hV : 4 * (K * d) * (K * d) ≤ V) :
    HSpec computeDRProg s
      (fun s' => OnlyRegs s s' [rD, rR, rTmp1, rTmp2] ∧
        s'.regs rD = K * d ∧ s'.regs rR = 4 * (K * d) * (K * d)) 4 V M := by
  have h4D : 4 * (K * d) ≤ V := by
    have : 4 * (K * d) * 1 ≤ 4 * (K * d) * (K * d) := Nat.mul_le_mul_left _ h1
    omega
  unfold computeDRProg seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := 3) (by omega)
    (HSpec.mul hs (by rw [hK, hd]; omega)) fun s1 h1' hb1 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega) (HSpec.setConst hb1 (by omega)) fun s2 h2 hb2 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
    (HSpec.mul hb2 (by subst h2; subst h1'; simp [hK, hd]; omega)) fun s3 h3 hb3 => ?_
  refine (HSpec.mul hb3 (by subst h3; subst h2; subst h1'; simp [hK, hd]; exact hV)).weaken ?_ le_rfl le_rfl le_rfl
  intro s4 h4 _; subst h4; subst h3; subst h2; subst h1'
  refine ⟨⟨fun r hr => ?_, rfl, rfl, rfl⟩, by simp [hK, hd], by simp [hK, hd]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]

private lemma computeThrAncProg_hspec {D Ap Bp h V M : ℕ} {s : RAMState 40}
    (hs : ValBounded s V M) (hD : s.regs rD = D) (hAp : s.regs rAp = Ap)
    (hBp : s.regs rBp = Bp) (hH : s.regs rH = h)
    (hV1 : 2 * D * (Ap + Bp) ≤ V) (hV2 : Ap + Bp ≤ V) (hV3 : 2 * D ≤ V) (hV4 : 4 * h + 4 ≤ V) :
    HSpec computeThrAncProg s
      (fun s' => OnlyRegs s s' [rThr, rAnc0, rTmp1, rTmp2, rTmp3] ∧
        s'.regs rThr = 2 * D * (Ap + Bp) ∧ s'.regs rAnc0 = 4 * h + 3) 8 V M := by
  unfold computeThrAncProg seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := 7) (by omega)
    (HSpec.add hs (by rw [hAp, hBp]; exact hV2)) fun s1 h1 hb1 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 6) (by omega) (HSpec.setConst hb1 (by omega)) fun s2 h2 hb2 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 5) (by omega)
    (HSpec.mul hb2 (by subst h2; subst h1; simp [hD]; exact hV3)) fun s3 h3 hb3 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 4) (by omega)
    (HSpec.mul hb3 (by subst h3; subst h2; subst h1; simp [hD, hAp, hBp]; exact hV1)) fun s4 h4 hb4 => ?_
  have hs04 : OnlyRegs s s4 [rThr, rTmp1, rTmp2, rTmp3] := by
    subst h4; subst h3; subst h2; subst h1
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  have hs4_Thr : s4.regs rThr = 2 * D * (Ap + Bp) := by
    subst h4; subst h3; subst h2; subst h1; simp [hD, hAp, hBp]
  have hs4_H : s4.regs rH = h := by rw [hs04.1 rH (by decide), hH]
  refine HSpec.seq_bound (k1 := 1) (k2 := 3) (by omega) (HSpec.setConst hb4 (by omega)) fun s5 h5 hb5 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega)
    (HSpec.mul hb5 (by subst h5; simp [hs4_H]; omega)) fun s6 h6 hb6 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega) (HSpec.setConst hb6 (by omega)) fun s7 h7 hb7 => ?_
  refine (HSpec.add hb7 (by subst h7; subst h6; subst h5; simp [hs4_H]; omega)).weaken ?_ le_rfl le_rfl le_rfl
  intro s8 h8 _
  have hs48 : OnlyRegs s4 s8 [rAnc0, rTmp1, rTmp2, rTmp3] := by
    subst h8; subst h7; subst h6; subst h5
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  refine ⟨(hs04.trans hs48).subset (by intro r hr; simp at hr ⊢; tauto),
    by rw [hs48.1 rThr (by decide), hs4_Thr], ?_⟩
  subst h8; subst h7; subst h6; subst h5; simp [hs4_H]

private lemma computeG0Prog_hspec {h zCnt m V M : ℕ} {s : RAMState 40}
    (hs : ValBounded s V M) (hm : 1 ≤ m)
    (hH : s.regs rH = h) (hZ : s.regs rZCnt = zCnt) (hE : s.regs rE = m)
    (hAnc0 : s.regs rAnc0 = 4 * h + 3)
    (hV : h + 2 * zCnt + m * (4 * h + 4) + 3 ≤ V) :
    HSpec computeG0Prog s
      (fun s' => OnlyRegs s s' [rG0, rTmp1, rTmp2, rTmp3] ∧
        s'.regs rG0 = h + 2 * zCnt + m * (4 * h + 4) + 3) 8 V M := by
  have h4h4 : 4 * h + 4 ≤ m * (4 * h + 4) := by
    simpa using Nat.mul_le_mul_right (4 * h + 4) hm
  unfold computeG0Prog seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := 7) (by omega) (HSpec.setConst hs (by omega)) fun s1 h1 hb1 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 6) (by omega)
    (HSpec.add hb1 (by subst h1; simp [hAnc0]; omega)) fun s2 h2 hb2 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 5) (by omega)
    (HSpec.mul hb2 (by subst h2; subst h1; simp [hE, hAnc0, show 4 * h + 3 + 1 = 4 * h + 4 by omega]; omega))
    fun s3 h3 hb3 => ?_
  have hs03 : OnlyRegs s s3 [rTmp1, rTmp2, rTmp3] := by
    subst h3; subst h2; subst h1
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
  have hs3_T3 : s3.regs rTmp3 = m * (4 * h + 4) := by
    subst h3; subst h2; subst h1; simp [hE, hAnc0, show 4 * h + 3 + 1 = 4 * h + 4 by omega]
  have hs3_Z : s3.regs rZCnt = zCnt := by rw [hs03.1 rZCnt (by decide), hZ]
  have hs3_H : s3.regs rH = h := by rw [hs03.1 rH (by decide), hH]
  refine HSpec.seq_bound (k1 := 1) (k2 := 4) (by omega)
    (HSpec.add hb3 (by rw [hs3_Z]; omega)) fun s4 h4 hb4 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 3) (by omega)
    (HSpec.add hb4 (by subst h4; simp [hs3_H, hs3_Z]; omega)) fun s5 h5 hb5 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega)
    (HSpec.add hb5 (by subst h5; subst h4; simp [hs3_H, hs3_Z, hs3_T3]; omega)) fun s6 h6 hb6 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega) (HSpec.setConst hb6 (by omega)) fun s7 h7 hb7 => ?_
  refine (HSpec.add hb7 (by subst h7; subst h6; subst h5; subst h4; simp [hs3_H, hs3_Z, hs3_T3]; omega)).weaken
    ?_ le_rfl le_rfl le_rfl
  intro s8 h8 _
  have hs38 : OnlyRegs s3 s8 [rG0, rTmp1] := by
    subst h8; subst h7; subst h6; subst h5; subst h4
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2]
  refine ⟨(hs03.trans hs38).subset (by intro r hr; simp at hr ⊢; tauto), ?_⟩
  subst h8; subst h7; subst h6; subst h5; subst h4; simp [hs3_H, hs3_Z, hs3_T3]; ring

private lemma computeMainParamsProg_hspec (inst : RawTriInstance) (m : ℕ) {s : RAMState 40} {V M : ℕ}
    (hs : ValBounded s V M)
    (hm_pos : m ≠ 0) (hd_pos : inst.denom ≠ 0)
    (hnot_b0 : ¬((inst.bSign || inst.bNum == 0) = true))
    (hnot_abig : ¬((!inst.aSign && m * inst.denom ≤ inst.aNum) = true))
    (hnot_ab : ¬((!inst.aSign && inst.bNum ≤ inst.aNum) = true))
    (hE : s.regs rE = m) (hAS : s.regs rASign = inst.aSign.toNat) (hAN : s.regs rANum = inst.aNum)
    (hBN : s.regs rBNum = inst.bNum) (hD : s.regs rDenom = inst.denom)
    (hVal : s.regs rVal = m * inst.denom)
    (hV_big :
      let h := chooseH m
      let K := 4 ^ h
      let D := K * inst.denom
      4 * m + 4 ≤ V ∧ 4 * D * D ≤ V ∧
      h + 2 * totalZeroBits (2 * h) 0 m + m * (4 * h + 4) + 3 ≤ V ∧
      m * (2 * h) + m + 2 ≤ V) :
    let h := chooseH m
    let K := 4 ^ h
    let Ap := if inst.aSign then 0 else inst.aNum
    let Bp := min (m * inst.denom) inst.bNum
    let D := K * inst.denom
    let R := 4 * D * D
    let thresh := 2 * D * (Ap + Bp)
    HSpec computeMainParamsProg s
      (fun s' =>
        (∀ r, r ∈ ([rN, rE, rDenom] : List Reg) → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
        s'.regs rMode = 2 ∧ s'.regs rH = h ∧ s'.regs rK = K ∧
        s'.regs rAp = Ap ∧ s'.regs rBp = Bp ∧ s'.regs rD = D ∧
        s'.regs rR = R ∧ s'.regs rThr = thresh ∧ s'.regs rAnc0 = 4 * h + 3 ∧
        s'.regs rZCnt = totalZeroBits (2 * h) 0 m ∧
        s'.regs rG0 = h + 2 * totalZeroBits (2 * h) 0 m + m * (4 * h + 4) + 3)
      (6 * m + m * (24 * h + 9) + 40) V M := by
  dsimp only at hV_big ⊢
  set h := chooseH m
  set K := 4 ^ h
  set Ap := if inst.aSign then 0 else inst.aNum
  set Bp := min (m * inst.denom) inst.bNum
  set D := K * inst.denom
  set R := 4 * D * D
  set thresh := 2 * D * (Ap + Bp)
  have hch := chooseH_props m
  have hK_pos : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
  have hD_pos : 1 ≤ D := Nat.mul_pos hK_pos (Nat.pos_of_ne_zero hd_pos)
  have hAp_le_md : Ap ≤ m * inst.denom := by
    cases haS : inst.aSign with
    | true => simp [Ap, haS]
    | false =>
      simp only [Ap, haS, Bool.false_eq_true, ↓reduceIte]
      simp only [haS, Bool.not_false, Bool.true_and, decide_eq_true_eq, not_le] at hnot_abig
      omega
  have hBp_le_md : Bp ≤ m * inst.denom := min_le_left _ _
  have hmd_le_D : m * inst.denom ≤ D := Nat.mul_le_mul_right inst.denom hch.2.1
  have hAp_le_D : Ap ≤ D := hAp_le_md.trans hmd_le_D
  have hBp_le_D : Bp ≤ D := hBp_le_md.trans hmd_le_D
  have hthr_le_R : thresh ≤ R := by
    have hsum : Ap + Bp ≤ 2 * D := by omega
    calc thresh = 2 * D * (Ap + Bp) := rfl
      _ ≤ 2 * D * (2 * D) := Nat.mul_le_mul_left _ hsum
      _ = 4 * D * D := by ring
  have h4h4_le : 4 * h + 4 ≤ V := by
    have h1 : 1 * (4 * h + 4) ≤ m * (4 * h + 4) := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hm_pos)
    omega
  -- Split computeMainParamsProg into 3 small parts to keep proof fast
  unfold computeMainParamsProg seqList
  -- Part A: rMode := 2; chooseHProg; Ap; Bp
  refine HSpec.seq_bound (k1 := 1) (k2 := 6 * m + m * (24 * h + 9) + 39) (by omega)
    (HSpec.setConst hs (by omega)) fun s1 h1 hb1 => ?_
  have hs1_E : s1.regs rE = m := by subst h1; simp [hE]
  refine HSpec.seq_bound (k1 := 6 * m + 4) (k2 := m * (24 * h + 9) + 35) (by omega)
    (chooseHProg_hspec hb1 hV_big.1 hs1_E) fun s2 h2 hb2 => ?_
  have hs2_keep : ∀ r, r ∉ ([rMode, rH, rK, rTmp1, rTmp2] : List Reg) → s2.regs r = s.regs r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [h2.1.1 r (by simp [hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2])]
    subst h1; simp [RAMState.setReg, Function.update_of_ne hr.1]
  have hs2_mem : s2.mem = s.mem := h2.1.2.1.trans (by subst h1; rfl)
  have hs2_inp : s2.inp = s.inp := h2.1.2.2.1.trans (by subst h1; rfl)
  have hs2_out : s2.out = s.out := h2.1.2.2.2.trans (by subst h1; rfl)
  have hs2_Mode : s2.regs rMode = 2 := by rw [h2.1.1 rMode (by decide)]; subst h1; simp
  have hs2_AS : s2.regs rASign = inst.aSign.toNat := by rw [hs2_keep rASign (by decide), hAS]
  have hs2_AN : s2.regs rANum = inst.aNum := by rw [hs2_keep rANum (by decide), hAN]
  have hs2_BN : s2.regs rBNum = inst.bNum := by rw [hs2_keep rBNum (by decide), hBN]
  have hs2_Val : s2.regs rVal = m * inst.denom := by rw [hs2_keep rVal (by decide), hVal]
  have hs2_D : s2.regs rDenom = inst.denom := by rw [hs2_keep rDenom (by decide), hD]
  have hs2_E : s2.regs rE = m := by rw [hs2_keep rE (by decide), hE]
  -- Ap
  have hAp_spec : HSpec (.ifNz rASign (.setConst rAp 0) (.copy rANum rAp)) s2
      (fun s3 => OnlyRegs s2 s3 [rAp] ∧ s3.regs rAp = Ap) 2 V M := by
    cases haS : inst.aSign with
    | true =>
      have hc : s2.regs rASign ≠ 0 := by rw [hs2_AS, haS]; simp
      refine (HSpec.ifNz_true rASign _ _ hc (HSpec.setConst hb2 (Nat.zero_le V))).weaken ?_ le_rfl le_rfl le_rfl
      intro s3 h3 _; subst h3; exact ⟨OnlyRegs.setReg, by simp [Ap, haS]⟩
    | false =>
      have hc : s2.regs rASign = 0 := by rw [hs2_AS, haS]; simp
      refine (HSpec.ifNz_false rASign _ _ hc (HSpec.copy hb2)).weaken ?_ le_rfl le_rfl le_rfl
      intro s3 h3 _; subst h3; exact ⟨OnlyRegs.setReg, by simp [Ap, haS, hs2_AN]⟩
  refine HSpec.seq_bound (k1 := 2) (k2 := m * (24 * h + 9) + 33) (by omega) hAp_spec fun s3 h3 hb3 => ?_
  -- Bp
  refine HSpec.seq_bound (k1 := 1) (k2 := m * (24 * h + 9) + 32) (by omega)
    (HSpec.lt hb3 (by omega)) fun s4 h4 hb4 => ?_
  have hs4_T1 : s4.regs rTmp1 = if m * inst.denom < inst.bNum then 1 else 0 := by
    subst h4; simp [h3.1.1 rVal (by decide), h3.1.1 rBNum (by decide), hs2_Val, hs2_BN]
  have hBp_spec : HSpec (.ifNz rTmp1 (.copy rVal rBp) (.copy rBNum rBp)) s4
      (fun s5 => OnlyRegs s4 s5 [rBp] ∧ s5.regs rBp = Bp) 2 V M := by
    by_cases hlt : m * inst.denom < inst.bNum
    · have hc : s4.regs rTmp1 ≠ 0 := by rw [hs4_T1]; simp [hlt]
      refine (HSpec.ifNz_true rTmp1 _ _ hc (HSpec.copy hb4)).weaken ?_ le_rfl le_rfl le_rfl
      intro s5 h5 _; subst h5
      refine ⟨OnlyRegs.setReg, ?_⟩
      simp only [RAMState.setReg, Function.update_self]
      have : s4.regs rVal = m * inst.denom := by subst h4; simp [h3.1.1 rVal (by decide), hs2_Val]
      rw [this]; dsimp only [Bp]; omega
    · have hc : s4.regs rTmp1 = 0 := by rw [hs4_T1]; simp [hlt]
      refine (HSpec.ifNz_false rTmp1 _ _ hc (HSpec.copy hb4)).weaken ?_ le_rfl le_rfl le_rfl
      intro s5 h5 _; subst h5
      refine ⟨OnlyRegs.setReg, ?_⟩
      simp only [RAMState.setReg, Function.update_self]
      have : s4.regs rBNum = inst.bNum := by subst h4; simp [h3.1.1 rBNum (by decide), hs2_BN]
      rw [this]; dsimp only [Bp]; omega
  refine HSpec.seq_bound (k1 := 2) (k2 := m * (24 * h + 9) + 30) (by omega) hBp_spec fun s5 h5 hb5 => ?_
  have hs25 : OnlyRegs s2 s5 [rAp, rTmp1, rBp] := by
    have hs34 : OnlyRegs s3 s4 [rTmp1] := by subst h4; exact OnlyRegs.setReg
    exact ((h3.1.trans hs34).trans h5.1).subset (by intro r hr; simp at hr ⊢; tauto)
  have hs5_K : s5.regs rK = K := by rw [hs25.1 rK (by decide), h2.2.2]
  have hs5_D : s5.regs rDenom = inst.denom := by rw [hs25.1 rDenom (by decide), hs2_D]
  have hs5_Ap : s5.regs rAp = Ap := by rw [h5.1.1 rAp (by decide)]; subst h4; simp [h3.2]
  have hs5_Bp : s5.regs rBp = Bp := h5.2
  have hs5_H : s5.regs rH = h := by rw [hs25.1 rH (by decide), h2.2.1]
  have hs5_E : s5.regs rE = m := by rw [hs25.1 rE (by decide), hs2_E]
  have h4D_le : 4 * D ≤ V := by
    have : 4 * D * 1 ≤ 4 * D * D := Nat.mul_le_mul_left _ hD_pos
    omega
  refine HSpec.seq_bound (k1 := 4) (k2 := m * (24 * h + 9) + 26) (by omega)
    (computeDRProg_hspec hb5 hs5_K hs5_D hD_pos hV_big.2.1) fun s6 h6 hb6 => ?_
  have hs6_Ap : s6.regs rAp = Ap := by rw [h6.1.1 rAp (by decide), hs5_Ap]
  have hs6_Bp : s6.regs rBp = Bp := by rw [h6.1.1 rBp (by decide), hs5_Bp]
  have hs6_H : s6.regs rH = h := by rw [h6.1.1 rH (by decide), hs5_H]
  refine HSpec.seq_bound (k1 := 8) (k2 := m * (24 * h + 9) + 18) (by omega)
    (computeThrAncProg_hspec hb6 h6.2.1 hs6_Ap hs6_Bp hs6_H (hthr_le_R.trans hV_big.2.1)
      (by omega) (by omega) h4h4_le) fun s7 h7 hb7 => ?_
  have hs57 : OnlyRegs s5 s7 [rD, rR, rThr, rAnc0, rTmp1, rTmp2, rTmp3] :=
    (h6.1.trans h7.1).subset (by intro r hr; simp at hr ⊢; tauto)
  have hs7_E : s7.regs rE = m := by rw [hs57.1 rE (by decide), hs5_E]
  have hs7_H : s7.regs rH = h := by rw [hs57.1 rH (by decide), hs5_H]
  refine HSpec.seq_bound (k1 := m * (24 * h + 9) + 4) (k2 := 8) (by omega)
    (countTotalZeroBitsProg_hspec hb7 (by omega) hV_big.2.2.2 hs7_E hs7_H) fun s8 h8 hb8 => ?_
  have hs8_H : s8.regs rH = h := by rw [h8.1.1 rH (by decide), hs7_H]
  have hs8_E : s8.regs rE = m := by rw [h8.1.1 rE (by decide), hs7_E]
  have hs8_Anc0 : s8.regs rAnc0 = 4 * h + 3 := by rw [h8.1.1 rAnc0 (by decide), h7.2.2]
  refine (computeG0Prog_hspec hb8 (Nat.pos_of_ne_zero hm_pos) hs8_H h8.2 hs8_E hs8_Anc0
    hV_big.2.2.1).weaken ?_ le_rfl le_rfl le_rfl
  intro s9 h9 _
  refine ⟨fun r hr => ?_,
    h9.1.2.1.trans (h8.1.2.1.trans (hs57.2.1.trans (hs25.2.1.trans hs2_mem))),
    h9.1.2.2.1.trans (h8.1.2.2.1.trans (hs57.2.2.1.trans (hs25.2.2.1.trans hs2_inp))),
    h9.1.2.2.2.trans (h8.1.2.2.2.trans (hs57.2.2.2.trans (hs25.2.2.2.trans hs2_out))),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h9.2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      rw [h9.1.1 _ (by decide), h8.1.1 _ (by decide), hs57.1 _ (by decide), hs25.1 _ (by decide), hs2_keep _ (by decide)]
  · rw [h9.1.1 rMode (by decide), h8.1.1 rMode (by decide), hs57.1 rMode (by decide), hs25.1 rMode (by decide), hs2_Mode]
  · rw [h9.1.1 rH (by decide), h8.1.1 rH (by decide), hs57.1 rH (by decide), hs25.1 rH (by decide), h2.2.1]
  · rw [h9.1.1 rK (by decide), h8.1.1 rK (by decide), hs57.1 rK (by decide), hs25.1 rK (by decide), h2.2.2]
  · rw [h9.1.1 rAp (by decide), h8.1.1 rAp (by decide), hs57.1 rAp (by decide), hs5_Ap]
  · rw [h9.1.1 rBp (by decide), h8.1.1 rBp (by decide), hs57.1 rBp (by decide), hs5_Bp]
  · rw [h9.1.1 rD (by decide), h8.1.1 rD (by decide), h7.1.1 rD (by decide), h6.2.1]
  · rw [h9.1.1 rR (by decide), h8.1.1 rR (by decide), h7.1.1 rR (by decide), h6.2.2]
  · rw [h9.1.1 rThr (by decide), h8.1.1 rThr (by decide), h7.2.1]
  · rw [h9.1.1 rAnc0 (by decide), hs8_Anc0]
  · rw [h9.1.1 rZCnt (by decide), h8.2]

/-- Helper predicate for the exact mode chosen by `qmcVerifierG2` on `inst`. -/
def qmcMode (inst : RawTriInstance) (m : ℕ) : ℕ :=
  if inst.denom = 0 then 0
  else if 2 * inst.sites.length < m then 0
  else if inst.bSign || inst.bNum == 0 then 1
  else if !inst.aSign && m * inst.denom ≤ inst.aNum then 0
  else if !inst.aSign && inst.bNum ≤ inst.aNum then 0
  else if m = 0 then 0
  else 2

lemma computeQMAParamsProg_hspec (inst : RawTriInstance) (m : ℕ) {s : RAMState 40} {V M : ℕ}
    (hs : ValBounded s V M)
    (hN : s.regs rN = inst.sites.length) (hE : s.regs rE = m)
    (hAS : s.regs rASign = inst.aSign.toNat) (hAN : s.regs rANum = inst.aNum)
    (hBS : s.regs rBSign = inst.bSign.toNat) (hBN : s.regs rBNum = inst.bNum)
    (hD : s.regs rDenom = inst.denom)
    (hV_basic : 2 * inst.sites.length + 4 ≤ V ∧ 2 * inst.sites.length * inst.denom + 4 ≤ V)
    (hV_main : qmcMode inst m = 2 →
      let h := chooseH m
      let K := 4 ^ h
      let D := K * inst.denom
      4 * m + 4 ≤ V ∧ 4 * D * D ≤ V ∧
      h + 2 * totalZeroBits (2 * h) 0 m + m * (4 * h + 4) + 3 ≤ V ∧
      m * (2 * h) + m + 2 ≤ V) :
    let h := chooseH m
    let K := 4 ^ h
    let Ap := if inst.aSign then 0 else inst.aNum
    let Bp := min (m * inst.denom) inst.bNum
    let D := K * inst.denom
    let R := 4 * D * D
    let thresh := 2 * D * (Ap + Bp)
    HSpec computeQMAParamsProg s
      (fun s' =>
        (∀ r, r ∈ ([rN, rE, rDenom] : List Reg) → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
        s'.regs rMode = qmcMode inst m ∧
        (qmcMode inst m = 2 →
          s'.regs rH = h ∧ s'.regs rK = K ∧ s'.regs rAp = Ap ∧ s'.regs rBp = Bp ∧
          s'.regs rD = D ∧ s'.regs rR = R ∧ s'.regs rThr = thresh ∧ s'.regs rAnc0 = 4 * h + 3 ∧
          s'.regs rZCnt = totalZeroBits (2 * h) 0 m ∧
          s'.regs rG0 = h + 2 * totalZeroBits (2 * h) 0 m + m * (4 * h + 4) + 3))
      (6 * m + m * (24 * h + 9) + 70) V M := by
  dsimp only
  set h := chooseH m
  unfold computeQMAParamsProg seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := 6 * m + m * (24 * h + 9) + 69) (by omega)
    (HSpec.setConst hs (Nat.zero_le V)) fun s1 h1 hb1 => ?_
  have hs1_Mode : s1.regs rMode = 0 := by subst h1; simp
  have hs1_keep : ∀ r, r ≠ rMode → s1.regs r = s.regs r := fun r hr => by
    subst h1; simp [RAMState.setReg, Function.update_of_ne hr]
  have hs1_mem : s1.mem = s.mem := by subst h1; rfl
  have hs1_inp : s1.inp = s.inp := by subst h1; rfl
  have hs1_out : s1.out = s.out := by subst h1; rfl
  by_cases hd0 : inst.denom = 0
  · have hc : s1.regs rDenom = 0 := by rw [hs1_keep rDenom (by decide), hD, hd0]
    refine (HSpec.ifNz_false rDenom _ _ hc (HSpec.skip hb1)).weaken ?_ (by omega) le_rfl le_rfl
    intro s2 h2 _; subst h2
    have hm0 : qmcMode inst m = 0 := by simp [qmcMode, hd0]
    refine ⟨fun r hr => hs1_keep r (by simp at hr; rcases hr with rfl|rfl|rfl <;> decide),
      hs1_mem, hs1_inp, hs1_out, by rw [hs1_Mode, hm0], fun h2 => by omega⟩
  · have hcD : s1.regs rDenom ≠ 0 := by rw [hs1_keep rDenom (by decide), hD]; exact hd0
    refine (HSpec.ifNz_true (k := 6 * m + m * (24 * h + 9) + 67) rDenom _ _ hcD ?_).weaken (fun _ h _ => h) (by omega) le_rfl le_rfl
    unfold seqList
    refine HSpec.seq_bound (k1 := 1) (k2 := 6 * m + m * (24 * h + 9) + 66) (by omega)
      (HSpec.add hb1 (by rw [hs1_keep rN (by decide), hN]; omega)) fun s2 h2 hb2 => ?_
    refine HSpec.seq_bound (k1 := 1) (k2 := 6 * m + m * (24 * h + 9) + 65) (by omega)
      (HSpec.lt hb2 (by omega)) fun s3 h3 hb3 => ?_
    have hs13 : OnlyRegs s1 s3 [rTmp1, rTmp2] := by
      subst h3; subst h2
      refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2]
    have hs3_T2 : s3.regs rTmp2 = if 2 * inst.sites.length < m then 1 else 0 := by
      subst h3; subst h2; simp [hs1_keep rN (by decide), hs1_keep rE (by decide), hN, hE, two_mul]
    by_cases h2n : 2 * inst.sites.length < m
    · have hc2 : s3.regs rTmp2 ≠ 0 := by rw [hs3_T2]; simp [h2n]
      refine (HSpec.ifNz_true rTmp2 _ _ hc2 (HSpec.skip hb3)).weaken ?_ (by omega) le_rfl le_rfl
      intro s4 h4 _; subst h4
      have hm0 : qmcMode inst m = 0 := by simp [qmcMode, hd0, h2n]
      refine ⟨fun r hr => ?_, hs13.2.1.trans hs1_mem, hs13.2.2.1.trans hs1_inp, hs13.2.2.2.trans hs1_out,
        by rw [hs13.1 rMode (by decide), hs1_Mode, hm0], fun h2 => by omega⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl <;> rw [hs13.1 _ (by decide), hs1_keep _ (by decide)]
    · have hc2 : s3.regs rTmp2 = 0 := by rw [hs3_T2]; simp [h2n]
      refine (HSpec.ifNz_false (k := 6 * m + m * (24 * h + 9) + 63) rTmp2 _ _ hc2 ?_).weaken (fun _ h _ => h) (by omega) le_rfl le_rfl
      unfold seqList
      refine HSpec.seq_bound (k1 := 1) (k2 := 6 * m + m * (24 * h + 9) + 62) (by omega)
        (HSpec.setConst hb3 (Nat.zero_le V)) fun s4 h4 hb4 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 6 * m + m * (24 * h + 9) + 61) (by omega)
        (HSpec.eq hb4 (by omega)) fun s5 h5 hb5 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 6 * m + m * (24 * h + 9) + 60) (by omega)
        (HSpec.add hb5 (by
          subst h5; subst h4
          simp only [RAMState.setReg, Function.update_self, Function.update_of_ne (show rBSign ≠ rTmp2 by decide),
            Function.update_of_ne (show rBSign ≠ rTmp1 by decide), Function.update_of_ne (show rBNum ≠ rTmp1 by decide)]
          rw [hs13.1 rBSign (by decide), hs1_keep rBSign (by decide), hBS]
          cases inst.bSign <;> split_ifs <;> simp <;> omega)) fun s6 h6 hb6 => ?_
      have hs36 : OnlyRegs s3 s6 [rTmp1, rTmp2, rTmp3] := by
        subst h6; subst h5; subst h4
        refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
      have hs6_T3 : s6.regs rTmp3 = inst.bSign.toNat + if inst.bNum = 0 then 1 else 0 := by
        subst h6; subst h5; subst h4
        simp [hs13.1 rBSign (by decide), hs1_keep rBSign (by decide),
          hs13.1 rBNum (by decide), hs1_keep rBNum (by decide), hBS, hBN]
      by_cases hb0 : (inst.bSign || inst.bNum == 0) = true
      · have hc3 : s6.regs rTmp3 ≠ 0 := by
          rw [hs6_T3]
          simp only [Bool.or_eq_true, beq_iff_eq] at hb0
          rcases hb0 with hS | hN'
          · simp [hS]
          · simp [hN']
        refine (HSpec.ifNz_true rTmp3 _ _ hc3 (HSpec.setConst hb6 (by omega))).weaken ?_ (by omega) le_rfl le_rfl
        intro s7 h7 _; subst h7
        have hm1 : qmcMode inst m = 1 := by simp [qmcMode, hd0, h2n, hb0]
        refine ⟨fun r hr => ?_, hs36.2.1.trans (hs13.2.1.trans hs1_mem),
          hs36.2.2.1.trans (hs13.2.2.1.trans hs1_inp), hs36.2.2.2.trans (hs13.2.2.2.trans hs1_out),
          by simp [hm1], fun h2 => by omega⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl <;>
          (simp only [RAMState.setReg]; rw [Function.update_of_ne (by decide),
            hs36.1 _ (by decide), hs13.1 _ (by decide), hs1_keep _ (by decide)])
      · have hc3 : s6.regs rTmp3 = 0 := by
          rw [hs6_T3]
          have hbS : inst.bSign = false := by cases h' : inst.bSign <;> simp_all
          have hbN : inst.bNum ≠ 0 := by intro h0; simp [hbS, h0] at hb0
          simp [hbS, hbN]
        refine (HSpec.ifNz_false (k := 6 * m + m * (24 * h + 9) + 58) rTmp3 _ _ hc3 ?_).weaken (fun _ h _ => h) (by omega) le_rfl le_rfl
        unfold seqList
        have hmd_le_V : m * inst.denom ≤ V := by
          have : m * inst.denom ≤ 2 * inst.sites.length * inst.denom := Nat.mul_le_mul_right _ (by omega)
          omega
        have hs6_E : s6.regs rE = m := by rw [hs36.1 rE (by decide), hs13.1 rE (by decide), hs1_keep rE (by decide), hE]
        have hs6_D : s6.regs rDenom = inst.denom := by
          rw [hs36.1 rDenom (by decide), hs13.1 rDenom (by decide), hs1_keep rDenom (by decide), hD]
        have hs6_AS : s6.regs rASign = inst.aSign.toNat := by
          rw [hs36.1 rASign (by decide), hs13.1 rASign (by decide), hs1_keep rASign (by decide), hAS]
        have hs6_AN : s6.regs rANum = inst.aNum := by
          rw [hs36.1 rANum (by decide), hs13.1 rANum (by decide), hs1_keep rANum (by decide), hAN]
        have hs6_BN : s6.regs rBNum = inst.bNum := by
          rw [hs36.1 rBNum (by decide), hs13.1 rBNum (by decide), hs1_keep rBNum (by decide), hBN]
        refine HSpec.seq_bound (k1 := 1) (k2 := 6 * m + m * (24 * h + 9) + 57) (by omega)
          (HSpec.mul hb6 (by rw [hs6_E, hs6_D]; exact hmd_le_V)) fun s7 h7 hb7 => ?_
        refine HSpec.seq_bound (k1 := 1) (k2 := 6 * m + m * (24 * h + 9) + 56) (by omega)
          (HSpec.setConst hb7 (Nat.zero_le V)) fun s8 h8 hb8 => ?_
        refine HSpec.seq_bound (k1 := 1) (k2 := 6 * m + m * (24 * h + 9) + 55) (by omega)
          (HSpec.eq hb8 (by omega)) fun s9 h9 hb9 => ?_
        refine HSpec.seq_bound (k1 := 1) (k2 := 6 * m + m * (24 * h + 9) + 54) (by omega)
          (HSpec.lt hb9 (by omega)) fun s10 h10 hb10 => ?_
        refine HSpec.seq_bound (k1 := 1) (k2 := 6 * m + m * (24 * h + 9) + 53) (by omega)
          (HSpec.setConst hb10 (by omega)) fun s11 h11 hb11 => ?_
        refine HSpec.seq_bound (k1 := 1) (k2 := 6 * m + m * (24 * h + 9) + 52) (by omega)
          (HSpec.sub hb11) fun s12 h12 hb12 => ?_
        refine HSpec.seq_bound (k1 := 1) (k2 := 6 * m + m * (24 * h + 9) + 51) (by omega)
          (HSpec.mul hb12 (by
            subst h12; subst h11; subst h10; subst h9; subst h8; subst h7
            simp only [RAMState.setReg, Function.update_self, Function.update_of_ne (show rTmp2 ≠ rTmp3 by decide),
              Function.update_of_ne (show rTmp2 ≠ rTmp1 by decide)]
            split_ifs <;> omega)) fun s13 h13 hb13 => ?_
        have hs613 : OnlyRegs s6 s13 [rVal, rTmp1, rTmp2, rTmp3, rTmp4] := by
          subst h13; subst h12; subst h11; subst h10; subst h9; subst h8; subst h7
          refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          rcases hr with ⟨h1', h2', h3', h4', h5'⟩
          simp [RAMState.setReg, Function.update_of_ne, h1', h2', h3', h4', h5']
        have hs13_Val : s13.regs rVal = m * inst.denom := by
          subst h13; subst h12; subst h11; subst h10; subst h9; subst h8; subst h7
          simp [hs6_E, hs6_D]
        have hs13_T2 : s13.regs rTmp2 = if inst.aSign = false then 1 else 0 := by
          subst h13; subst h12; subst h11; subst h10; subst h9; subst h8; subst h7
          simp only [RAMState.setReg, Function.update_of_ne (show rTmp2 ≠ rTmp4 by decide),
            Function.update_of_ne (show rTmp2 ≠ rTmp3 by decide),
            Function.update_of_ne (show rTmp2 ≠ rTmp1 by decide), Function.update_self,
            Function.update_of_ne (show rASign ≠ rTmp1 by decide),
            Function.update_of_ne (show rASign ≠ rVal by decide), hs6_AS]
          cases inst.aSign <;> simp
        have hs13_T4 : s13.regs rTmp4 = if (!inst.aSign && m * inst.denom ≤ inst.aNum) then 1 else 0 := by
          subst h13; subst h12; subst h11; subst h10; subst h9; subst h8; subst h7
          simp only [RAMState.setReg, Function.update_self, Function.update_of_ne (show rTmp2 ≠ rTmp3 by decide),
            Function.update_of_ne (show rTmp2 ≠ rTmp1 by decide), Function.update_of_ne (show rTmp3 ≠ rTmp1 by decide),
            Function.update_of_ne (show rANum ≠ rTmp2 by decide), Function.update_of_ne (show rANum ≠ rTmp1 by decide),
            Function.update_of_ne (show rANum ≠ rVal by decide), Function.update_of_ne (show rVal ≠ rTmp2 by decide),
            Function.update_of_ne (show rVal ≠ rTmp1 by decide), Function.update_of_ne (show rASign ≠ rTmp1 by decide),
            Function.update_of_ne (show rASign ≠ rVal by decide), hs6_AS, hs6_AN, hs6_E, hs6_D]
          cases inst.aSign with
          | true => simp
          | false =>
            by_cases hle : m * inst.denom ≤ inst.aNum
            · have hlt : ¬(inst.aNum < m * inst.denom) := by omega
              simp [hle, hlt]
            · have hlt : inst.aNum < m * inst.denom := by omega
              simp [hle, hlt]
        by_cases habig : (!inst.aSign && m * inst.denom ≤ inst.aNum) = true
        · have hc4 : s13.regs rTmp4 ≠ 0 := by rw [hs13_T4, habig]; simp
          refine (HSpec.ifNz_true rTmp4 _ _ hc4 (HSpec.skip hb13)).weaken ?_ (by omega) le_rfl le_rfl
          intro s14 h14 _; subst h14
          have hm0 : qmcMode inst m = 0 := by simp [qmcMode, hd0, h2n, hb0, habig]
          have hs113 := (hs13.trans hs36).trans hs613
          refine ⟨fun r hr => ?_, hs113.2.1.trans hs1_mem, hs113.2.2.1.trans hs1_inp, hs113.2.2.2.trans hs1_out,
            by rw [hs113.1 rMode (by decide), hs1_Mode, hm0], fun h2 => by omega⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl <;> rw [hs113.1 _ (by decide), hs1_keep _ (by decide)]
        · have hc4 : s13.regs rTmp4 = 0 := by rw [hs13_T4]; simp [habig]
          refine (HSpec.ifNz_false (k := 6 * m + m * (24 * h + 9) + 49) rTmp4 _ _ hc4 ?_).weaken (fun _ h _ => h) (by omega) le_rfl le_rfl
          unfold seqList
          refine HSpec.seq_bound (k1 := 1) (k2 := 6 * m + m * (24 * h + 9) + 48) (by omega)
            (HSpec.lt hb13 (by omega)) fun s14 h14 hb14 => ?_
          refine HSpec.seq_bound (k1 := 1) (k2 := 6 * m + m * (24 * h + 9) + 47) (by omega)
            (HSpec.setConst hb14 (by omega)) fun s15 h15 hb15 => ?_
          refine HSpec.seq_bound (k1 := 1) (k2 := 6 * m + m * (24 * h + 9) + 46) (by omega)
            (HSpec.sub hb15) fun s16 h16 hb16 => ?_
          refine HSpec.seq_bound (k1 := 1) (k2 := 6 * m + m * (24 * h + 9) + 45) (by omega)
            (HSpec.mul hb16 (by
              subst h16; subst h15; subst h14
              simp only [RAMState.setReg, Function.update_self, Function.update_of_ne (show rTmp2 ≠ rTmp3 by decide),
                Function.update_of_ne (show rTmp2 ≠ rTmp1 by decide), hs13_T2]
              split_ifs <;> omega)) fun s17 h17 hb17 => ?_
          have hs1317 : OnlyRegs s13 s17 [rTmp1, rTmp3, rTmp4] := by
            subst h17; subst h16; subst h15; subst h14
            refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
            simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
          have hs17_T4 : s17.regs rTmp4 = if (!inst.aSign && inst.bNum ≤ inst.aNum) then 1 else 0 := by
            subst h17; subst h16; subst h15; subst h14
            simp only [RAMState.setReg, Function.update_self, Function.update_of_ne (show rTmp2 ≠ rTmp3 by decide),
              Function.update_of_ne (show rTmp2 ≠ rTmp1 by decide), Function.update_of_ne (show rTmp3 ≠ rTmp1 by decide),
              hs13_T2, hs613.1 rANum (by decide), hs613.1 rBNum (by decide), hs6_AN, hs6_BN]
            cases inst.aSign with
            | true => simp
            | false =>
              by_cases hle : inst.bNum ≤ inst.aNum
              · have hlt : ¬(inst.aNum < inst.bNum) := by omega
                simp [hle, hlt]
              · have hlt : inst.aNum < inst.bNum := by omega
                simp [hle, hlt]
          have hs117 : OnlyRegs s1 s17 [rVal, rTmp1, rTmp2, rTmp3, rTmp4] :=
            (((hs13.trans hs36).trans hs613).trans hs1317).subset (by intro r hr; simp at hr ⊢; tauto)
          by_cases hab : (!inst.aSign && inst.bNum ≤ inst.aNum) = true
          · have hc5 : s17.regs rTmp4 ≠ 0 := by rw [hs17_T4, hab]; simp
            refine (HSpec.ifNz_true rTmp4 _ _ hc5 (HSpec.skip hb17)).weaken ?_ (by omega) le_rfl le_rfl
            intro s18 h18 _; subst h18
            have hm0 : qmcMode inst m = 0 := by simp [qmcMode, hd0, h2n, hb0, habig, hab]
            refine ⟨fun r hr => ?_, hs117.2.1.trans hs1_mem, hs117.2.2.1.trans hs1_inp, hs117.2.2.2.trans hs1_out,
              by rw [hs117.1 rMode (by decide), hs1_Mode, hm0], fun h2 => by omega⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl|rfl|rfl <;> rw [hs117.1 _ (by decide), hs1_keep _ (by decide)]
          · have hc5 : s17.regs rTmp4 = 0 := by rw [hs17_T4]; simp [hab]
            refine (HSpec.ifNz_false (k := 6 * m + m * (24 * h + 9) + 42) rTmp4 _ _ hc5 ?_).weaken (fun _ h _ => h) (by omega) le_rfl le_rfl
            have hs17_E : s17.regs rE = m := by rw [hs117.1 rE (by decide), hs1_keep rE (by decide), hE]
            by_cases hm0 : m = 0
            · have hc6 : s17.regs rE = 0 := hs17_E.trans hm0
              refine (HSpec.ifNz_false rE _ _ hc6 (HSpec.skip hb17)).weaken ?_ (by omega) le_rfl le_rfl
              intro s18 h18 _; subst h18
              have hmode0 : qmcMode inst m = 0 := by simp [qmcMode, hd0, h2n, hb0, habig, hab, hm0]
              refine ⟨fun r hr => ?_, hs117.2.1.trans hs1_mem, hs117.2.2.1.trans hs1_inp, hs117.2.2.2.trans hs1_out,
                by rw [hs117.1 rMode (by decide), hs1_Mode, hmode0], fun h2 => by omega⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl|rfl|rfl <;> rw [hs117.1 _ (by decide), hs1_keep _ (by decide)]
            · have hc6 : s17.regs rE ≠ 0 := by rw [hs17_E]; exact hm0
              have hmode2 : qmcMode inst m = 2 := by simp [qmcMode, hd0, h2n, hb0, habig, hab, hm0]
              have hmain_V := hV_main hmode2
              have hs17_AS : s17.regs rASign = inst.aSign.toNat := by
                rw [hs117.1 rASign (by decide), hs1_keep rASign (by decide), hAS]
              have hs17_AN : s17.regs rANum = inst.aNum := by
                rw [hs117.1 rANum (by decide), hs1_keep rANum (by decide), hAN]
              have hs17_BN : s17.regs rBNum = inst.bNum := by
                rw [hs117.1 rBNum (by decide), hs1_keep rBNum (by decide), hBN]
              have hs17_D : s17.regs rDenom = inst.denom := by
                rw [hs117.1 rDenom (by decide), hs1_keep rDenom (by decide), hD]
              have hs17_Val : s17.regs rVal = m * inst.denom := by
                rw [hs1317.1 rVal (by decide), hs13_Val]
              have hmain := computeMainParamsProg_hspec inst m hb17 hm0 hd0 hb0 habig hab
                hs17_E hs17_AS hs17_AN hs17_BN hs17_D hs17_Val hmain_V
              dsimp only at hmain
              change HSpec _ _ _ (6 * m + m * (24 * h + 9) + 40) _ _ at hmain
              refine (HSpec.ifNz_true rE _ _ hc6 hmain).weaken ?_ (by omega) le_rfl le_rfl
              intro s18 h18 _
              refine ⟨fun r hr => ?_,
                h18.2.1.trans (hs117.2.1.trans hs1_mem),
                h18.2.2.1.trans (hs117.2.2.1.trans hs1_inp),
                h18.2.2.2.1.trans (hs117.2.2.2.trans hs1_out),
                by rw [h18.2.2.2.2.1, hmode2],
                fun _ => h18.2.2.2.2.2⟩
              rw [h18.1 r hr]
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl|rfl|rfl <;> rw [hs117.1 _ (by decide), hs1_keep _ (by decide)]

/-- Emit the 4-number verifier header for `thresholdVerifierG2 V0 R thresh`:
    `proofQubits = R*n`, `ancillaQubits = R*anc0 + (R+1)^2 + 1`,
    `output = R*n + R*anc0 + (R+1)^2`, `gates.length = R*g0 + 1 + R*(3*R+2) + (R+1 - thresh)`.
    Modifies only `[rTmp1, rTmp2, rTmp3, rTmp4, rTmp5]`. -/
def emitHeaderProg : RAMProg 40 :=
  seqList [
    .mul rR rN rTmp1,
    emitUnaryProg rTmp1 rTmp4 rTmp5,
    .mul rR rAnc0 rTmp2,
    .setConst rTmp3 1,
    .add rR rTmp3 rTmp1,
    .mul rTmp1 rTmp1 rTmp1,
    .add rTmp2 rTmp1 rTmp2,
    .add rTmp2 rTmp3 rTmp2,
    emitUnaryProg rTmp2 rTmp4 rTmp5,
    .mul rR rN rTmp3,
    .add rTmp3 rTmp2 rTmp2,
    .setConst rTmp3 1,
    .sub rTmp2 rTmp3 rTmp2,
    emitUnaryProg rTmp2 rTmp4 rTmp5,
    .mul rR rG0 rTmp1,
    .setConst rTmp2 1,
    .add rTmp1 rTmp2 rTmp1,
    .setConst rTmp2 3,
    .mul rTmp2 rR rTmp3,
    .setConst rTmp2 2,
    .add rTmp3 rTmp2 rTmp3,
    .mul rR rTmp3 rTmp3,
    .add rTmp1 rTmp3 rTmp1,
    .setConst rTmp2 1,
    .add rR rTmp2 rTmp3,
    .sub rTmp3 rThr rTmp3,
    .add rTmp1 rTmp3 rTmp1,
    emitUnaryProg rTmp1 rTmp4 rTmp5
  ]

lemma emitHeaderProg_hspec {n h R thresh g0 V M : ℕ} {edges : List (Fin n × Fin n)}
    (hh : 1 ≤ h) (hthr : thresh ≤ R + 1)
    {s : RAMState 40} (hs : ValBounded s V M)
    (hN : s.regs rN = n) (hR : s.regs rR = R) (hAnc0 : s.regs rAnc0 = 4 * h + 3)
    (hThr : s.regs rThr = thresh) (hG0 : s.regs rG0 = g0)
    (hg0_eq : g0 = (singletVerifierG2 n edges h hh).gates.length)
    (hV_hdr :
      R * n + R * (4 * h + 3) + (R + 1) * (R + 1) + 1 ≤ V ∧
      R * g0 + 1 + R * (3 * R + 2) + (R + 1 - thresh) ≤ V ∧
      3 ≤ V) :
    let V0 := singletVerifierG2 n edges h hh
    let Vt := thresholdVerifierG2 V0 R thresh
    HSpec emitHeaderProg s
      (fun s' => (∀ r, r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 → r ≠ rTmp5 → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧
        s'.out = s.out ++ encNat Vt.proofQubits ++ encNat Vt.ancillaQubits ++
          encNat Vt.output.val ++ encNat Vt.gates.length)
      (12 * V + 60) V M := by
  dsimp only
  set V0 := singletVerifierG2 n edges h hh
  set Vt := thresholdVerifierG2 V0 R thresh
  have hproof : Vt.proofQubits = R * n := rfl
  have hanc : Vt.ancillaQubits = R * (4 * h + 3) + ((R + 1) * (R + 1) + 1) := rfl
  have hout : Vt.output.val = R * n + R * (4 * h + 3) + (R + 1) * (R + 1) :=
    majOutWire_val V0 R
  have hglen : Vt.gates.length = R * g0 + 1 + R * (3 * R + 2) + (R + 1 - thresh) := by
    rw [thresholdVerifierG2_gates_length V0 R thresh hthr, ← hg0_eq]
  -- Emit 1: proofQubits
  unfold emitHeaderProg seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := 12 * V + 59) (by omega)
    (HSpec.mul hs (by rw [hR, hN]; omega)) fun s1 h1 hb1 => ?_
  have hs1_1 : s1.regs rTmp1 = R * n := by subst h1; simp [hR, hN]
  refine HSpec.seq_bound (k1 := 3 * V + 5) (k2 := 9 * V + 54) (by omega)
    ((emitUnaryProg_hspec (src := rTmp1) (by decide) hb1 (by omega)).weaken
      (fun _ h _ => h) (by rw [hs1_1]; omega) le_rfl le_rfl) fun s2 h2 hb2 => ?_
  have hs2_keep : ∀ r, r ∉ ([rTmp1, rTmp4, rTmp5] : List Reg) → s2.regs r = s.regs r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [h2.1 r hr.2.1 hr.2.2]; subst h1; simp [RAMState.setReg, Function.update_of_ne hr.1]
  -- Emit 2: ancillaQubits
  refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 53) (by omega)
    (HSpec.mul hb2 (by rw [hs2_keep rR (by decide), hs2_keep rAnc0 (by decide), hR, hAnc0]; omega))
    fun s3 h3 hb3 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 52) (by omega) (HSpec.setConst hb3 (by omega)) fun s4 h4 hb4 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 51) (by omega)
    (HSpec.add hb4 (by subst h4; subst h3; simp [hs2_keep rR (by decide), hR]; nlinarith)) fun s5 h5 hb5 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 50) (by omega)
    (HSpec.mul hb5 (by subst h5; subst h4; subst h3; simp [hs2_keep rR (by decide), hR]; omega)) fun s6 h6 hb6 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 49) (by omega)
    (HSpec.add hb6 (by
      subst h6; subst h5; subst h4; subst h3
      simp [hs2_keep rR (by decide), hs2_keep rAnc0 (by decide), hR, hAnc0]; omega)) fun s7 h7 hb7 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 48) (by omega)
    (HSpec.add hb7 (by
      subst h7; subst h6; subst h5; subst h4; subst h3
      simp [hs2_keep rR (by decide), hs2_keep rAnc0 (by decide), hR, hAnc0]; omega)) fun s8 h8 hb8 => ?_
  have hs8_2 : s8.regs rTmp2 = R * (4 * h + 3) + ((R + 1) * (R + 1) + 1) := by
    subst h8; subst h7; subst h6; subst h5; subst h4; subst h3
    simp [hs2_keep rR (by decide), hs2_keep rAnc0 (by decide), hR, hAnc0]; omega
  refine HSpec.seq_bound (k1 := 3 * V + 5) (k2 := 6 * V + 43) (by omega)
    ((emitUnaryProg_hspec (src := rTmp2) (by decide) hb8 (by omega)).weaken
      (fun _ h _ => h) (by rw [hs8_2]; omega) le_rfl le_rfl) fun s9 h9 hb9 => ?_
  have hs9_keep : ∀ r, r ∉ ([rTmp1, rTmp2, rTmp3, rTmp4, rTmp5] : List Reg) → s9.regs r = s.regs r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rcases hr with ⟨h1', h2', h3', h4', h5'⟩
    rw [h9.1 r h4' h5']
    subst h8; subst h7; subst h6; subst h5; subst h4; subst h3
    simp only [RAMState.setReg, Function.update_of_ne h1', Function.update_of_ne h2', Function.update_of_ne h3']
    exact hs2_keep r (by simp [h1', h4', h5'])
  have hs9_2 : s9.regs rTmp2 = R * (4 * h + 3) + ((R + 1) * (R + 1) + 1) := by
    rw [h9.1 rTmp2 (by decide) (by decide), hs8_2]
  -- Emit 3: output.val
  refine HSpec.seq_bound (k1 := 1) (k2 := 6 * V + 42) (by omega)
    (HSpec.mul hb9 (by rw [hs9_keep rR (by decide), hs9_keep rN (by decide), hR, hN]; omega))
    fun s10 h10 hb10 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 6 * V + 41) (by omega)
    (HSpec.add hb10 (by
      subst h10; simp [hs9_keep rR (by decide), hs9_keep rN (by decide), hR, hN, hs9_2]; omega))
    fun s11 h11 hb11 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 6 * V + 40) (by omega) (HSpec.setConst hb11 (by omega)) fun s12 h12 hb12 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 6 * V + 39) (by omega) (HSpec.sub hb12) fun s13 h13 hb13 => ?_
  have hs13_2 : s13.regs rTmp2 = R * n + R * (4 * h + 3) + (R + 1) * (R + 1) := by
    subst h13; subst h12; subst h11; subst h10
    simp [hs9_keep rR (by decide), hs9_keep rN (by decide), hR, hN, hs9_2]; omega
  refine HSpec.seq_bound (k1 := 3 * V + 5) (k2 := 3 * V + 34) (by omega)
    ((emitUnaryProg_hspec (src := rTmp2) (by decide) hb13 (by omega)).weaken
      (fun _ h _ => h) (by rw [hs13_2]; omega) le_rfl le_rfl) fun s14 h14 hb14 => ?_
  have hs14_keep : ∀ r, r ∉ ([rTmp1, rTmp2, rTmp3, rTmp4, rTmp5] : List Reg) → s14.regs r = s.regs r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rcases hr with ⟨h1', h2', h3', h4', h5'⟩
    rw [h14.1 r h4' h5']
    subst h13; subst h12; subst h11; subst h10
    simp only [RAMState.setReg, Function.update_of_ne h2', Function.update_of_ne h3']
    exact hs9_keep r (by simp [h1', h2', h3', h4', h5'])
  -- Emit 4: gates.length
  refine HSpec.seq_bound (k1 := 1) (k2 := 3 * V + 33) (by omega)
    (HSpec.mul hb14 (by rw [hs14_keep rR (by decide), hs14_keep rG0 (by decide), hR, hG0]; omega))
    fun s15 h15 hb15 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 3 * V + 32) (by omega) (HSpec.setConst hb15 (by omega)) fun s16 h16 hb16 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 3 * V + 31) (by omega)
    (HSpec.add hb16 (by subst h16; subst h15; simp [hs14_keep rR (by decide), hs14_keep rG0 (by decide), hR, hG0]; omega))
    fun s17 h17 hb17 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 3 * V + 30) (by omega) (HSpec.setConst hb17 (by omega)) fun s18 h18 hb18 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 3 * V + 29) (by omega)
    (HSpec.mul hb18 (by
      subst h18; subst h17; subst h16; subst h15
      simp [hs14_keep rR (by decide), hR]; nlinarith)) fun s19 h19 hb19 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 3 * V + 28) (by omega) (HSpec.setConst hb19 (by omega)) fun s20 h20 hb20 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 3 * V + 27) (by omega)
    (HSpec.add hb20 (by
      subst h20; subst h19; subst h18; subst h17; subst h16; subst h15
      simp [hs14_keep rR (by decide), hR]; nlinarith)) fun s21 h21 hb21 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 3 * V + 26) (by omega)
    (HSpec.mul hb21 (by
      subst h21; subst h20; subst h19; subst h18; subst h17; subst h16; subst h15
      simp [hs14_keep rR (by decide), hR]; omega)) fun s22 h22 hb22 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 3 * V + 25) (by omega)
    (HSpec.add hb22 (by
      subst h22; subst h21; subst h20; subst h19; subst h18; subst h17; subst h16; subst h15
      simp [hs14_keep rR (by decide), hs14_keep rG0 (by decide), hR, hG0]; omega)) fun s23 h23 hb23 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 3 * V + 24) (by omega) (HSpec.setConst hb23 (by omega)) fun s24 h24 hb24 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 3 * V + 23) (by omega)
    (HSpec.add hb24 (by
      subst h24; subst h23; subst h22; subst h21; subst h20; subst h19; subst h18; subst h17; subst h16; subst h15
      simp [hs14_keep rR (by decide), hR]; nlinarith)) fun s25 h25 hb25 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 3 * V + 22) (by omega) (HSpec.sub hb25) fun s26 h26 hb26 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 3 * V + 21) (by omega)
    (HSpec.add hb26 (by
      subst h26; subst h25; subst h24; subst h23; subst h22; subst h21; subst h20; subst h19; subst h18; subst h17; subst h16; subst h15
      simp [hs14_keep rR (by decide), hs14_keep rG0 (by decide), hs14_keep rThr (by decide), hR, hG0, hThr]; omega))
    fun s27 h27 hb27 => ?_
  have hs27_1 : s27.regs rTmp1 = R * g0 + 1 + R * (3 * R + 2) + (R + 1 - thresh) := by
    subst h27; subst h26; subst h25; subst h24; subst h23; subst h22; subst h21; subst h20; subst h19; subst h18; subst h17; subst h16; subst h15
    simp [hs14_keep rR (by decide), hs14_keep rG0 (by decide), hs14_keep rThr (by decide), hR, hG0, hThr]
  refine (emitUnaryProg_hspec (src := rTmp1) (by decide) hb27 (by omega)).weaken ?_ (by rw [hs27_1]; omega) le_rfl le_rfl
  intro s28 h28 _
  refine ⟨fun r hr1 hr2 hr3 hr4 hr5 => ?_, ?_, ?_, ?_⟩
  · rw [h28.1 r hr4 hr5]
    subst h27; subst h26; subst h25; subst h24; subst h23; subst h22; subst h21; subst h20; subst h19; subst h18; subst h17; subst h16; subst h15
    simp only [RAMState.setReg, Function.update_of_ne hr1, Function.update_of_ne hr2, Function.update_of_ne hr3]
    exact hs14_keep r (by simp [hr1, hr2, hr3, hr4, hr5])
  · rw [h28.2.1]
    have h27m : s27.mem = s14.mem := by
      subst h27; subst h26; subst h25; subst h24; subst h23; subst h22; subst h21; subst h20; subst h19; subst h18; subst h17; subst h16; subst h15; rfl
    have h13m : s13.mem = s9.mem := by subst h13; subst h12; subst h11; subst h10; rfl
    have h8m : s8.mem = s2.mem := by subst h8; subst h7; subst h6; subst h5; subst h4; subst h3; rfl
    have h1m : s1.mem = s.mem := by subst h1; rfl
    rw [h27m, h14.2.1, h13m, h9.2.1, h8m, h2.2.1, h1m]
  · rw [h28.2.2.1]
    have h27i : s27.inp = s14.inp := by
      subst h27; subst h26; subst h25; subst h24; subst h23; subst h22; subst h21; subst h20; subst h19; subst h18; subst h17; subst h16; subst h15; rfl
    have h13i : s13.inp = s9.inp := by subst h13; subst h12; subst h11; subst h10; rfl
    have h8i : s8.inp = s2.inp := by subst h8; subst h7; subst h6; subst h5; subst h4; subst h3; rfl
    have h1i : s1.inp = s.inp := by subst h1; rfl
    rw [h27i, h14.2.2.1, h13i, h9.2.2.1, h8i, h2.2.2.1, h1i]
  · rw [h28.2.2.2, hs27_1]
    have h27out : s27.out = s14.out := by
      subst h27; subst h26; subst h25; subst h24; subst h23; subst h22; subst h21; subst h20; subst h19; subst h18; subst h17; subst h16; subst h15; rfl
    have h13out : s13.out = s9.out := by subst h13; subst h12; subst h11; subst h10; rfl
    have h8out : s8.out = s2.out := by subst h8; subst h7; subst h6; subst h5; subst h4; subst h3; rfl
    have h1out : s1.out = s.out := by subst h1; rfl
    rw [h27out, h14.2.2.2, h13out, hs13_2, h9.2.2.2, h8out, hs8_2, h2.2.2.2, h1out, hs1_1,
      ← hout, ← hproof, ← hanc, ← hglen]

/-! ### 5.4: Emitting Parallel Copies of `singletVerifierG2` -/

/-- Typed copy embedding on `Fin (n + (4 * h + 3))` matching `svStep1/2/3`. -/
def svCopyEmb (n : ℕ) (edges : List (Fin n × Fin n)) (h : ℕ) (hh : 1 ≤ h) (R : ℕ) (j : Fin R) :
    Fin (n + (4 * h + 3)) ↪ Fin (majWireCount (singletVerifierG2 n edges h hh) R) :=
  majCopyEmb (singletVerifierG2 n edges h hh) R j

lemma svCopyEmb_proof_val (n : ℕ) (edges : List (Fin n × Fin n)) (h : ℕ) (hh : 1 ≤ h)
    (R : ℕ) (j : Fin R) (u : ℕ) (hu : u < n) (hlt : u < n + (4 * h + 3)) :
    (svCopyEmb n edges h hh R j ⟨u, hlt⟩).val = j.val * n + u :=
  majCopyEmb_proof_val (singletVerifierG2 n edges h hh) R j u hu

lemma svCopyEmb_anc_val (n : ℕ) (edges : List (Fin n × Fin n)) (h : ℕ) (hh : 1 ≤ h)
    (R : ℕ) (j : Fin R) (a : ℕ) (ha : a < 4 * h + 3) (hlt : n + a < n + (4 * h + 3)) :
    (svCopyEmb n edges h hh R j ⟨n + a, hlt⟩).val = R * n + j.val * (4 * h + 3) + a :=
  majCopyEmb_anc_val (singletVerifierG2 n edges h hh) R j a ha

lemma svCopyEmb_anc_val' (n : ℕ) (edges : List (Fin n × Fin n)) (h : ℕ) (hh : 1 ≤ h)
    (R : ℕ) (j : Fin R) (w : Fin (n + (4 * h + 3))) (a : ℕ) (ha : a < 4 * h + 3)
    (hw : w.val = n + a) :
    (svCopyEmb n edges h hh R j w).val = R * n + j.val * (4 * h + 3) + a := by
  have heq : w = ⟨n + a, by omega⟩ := Fin.ext hw
  rw [heq]; exact svCopyEmb_anc_val n edges h hh R j a ha (by omega)

lemma list_flatMap_flatMap {α β γ : Type*} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun a => (f a).flatMap g) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.flatMap_append, ih]

/-- Emit Stage 1 of copy `j`: `h` gates `g2HH (aBase + 2t) (aBase + 2t + 1)`.
    Modifies only `[rT, rBit, rAddr, rTmp1, rTmp3, rTmp4, rTmp5]`. -/
def emitV0Step1Prog : RAMProg 40 :=
  seqList [
    .setConst rT 0,
    .lt rT rH rTmp3,
    .whileNz rTmp3 (seqList [
      .add rT rT rTmp1,
      .add rBSign' rTmp1 rBit,
      .setConst rTmp1 1,
      .add rBit rTmp1 rAddr,
      emitGate2Prog 3 rBit rAddr,
      .setConst rTmp1 1,
      .add rT rTmp1 rT,
      .lt rT rH rTmp3
    ])
  ]

private lemma emitV0Step1Loop_hspec {n h R : ℕ} {edges : List (Fin n × Fin n)} (hh : 1 ≤ h)
    (j : Fin R) {V M : ℕ}
    (hV3 : 3 ≤ V) (hVa : R * n + j.val * (4 * h + 3) + (4 * h + 3) ≤ V) :
    let V0 := singletVerifierG2 n edges h hh
    ∀ (rem t : ℕ) (s : RAMState 40),
      ValBounded s V M →
      t + rem = h →
      s.regs rH = h →
      s.regs rBSign' = R * n + j.val * (4 * h + 3) →
      s.regs rT = t →
      s.regs rTmp3 = (if t < h then 1 else 0) →
      HSpec (.whileNz rTmp3 (seqList [
        .add rT rT rTmp1, .add rBSign' rTmp1 rBit, .setConst rTmp1 1, .add rBit rTmp1 rAddr,
        emitGate2Prog 3 rBit rAddr, .setConst rTmp1 1, .add rT rTmp1 rT, .lt rT rH rTmp3])) s
        (fun s' =>
          (∀ r, r ∉ ([rT, rBit, rAddr, rTmp1, rTmp3, rTmp4, rTmp5] : List Reg) → s'.regs r = s.regs r) ∧
          s'.mem = s.mem ∧ s'.inp = s.inp ∧
          s'.out = s.out ++
            (((List.range' t rem 1).map fun q =>
              encNat 3 ++ encNat (R * n + j.val * (4 * h + 3) + 2 * q) ++
                encNat (R * n + j.val * (4 * h + 3) + 2 * q + 1)).flatten))
        (rem * (6 * V + 33) + 1) V M := by
  dsimp only
  intro rem
  induction rem with
  | zero =>
    intro t s hs ht _ _ _ hT3
    have hT3_0 : s.regs rTmp3 = 0 := by rw [hT3]; simp [show ¬ t < h by omega]
    refine (HSpec.whileNz_false rTmp3 _ hs hT3_0).weaken ?_ (by omega) le_rfl le_rfl
    intro s' h' _; rw [h']; exact ⟨fun _ _ => rfl, rfl, rfl, by simp⟩
  | succ rem ih =>
    intro t s hs ht hH haBase hT hT3
    have htlt : t < h := by omega
    have hT3_1 : s.regs rTmp3 = 1 := by rw [hT3]; simp [htlt]
    set aBase := R * n + j.val * (4 * h + 3)
    have hbody : HSpec (seqList [
        .add rT rT rTmp1, .add rBSign' rTmp1 rBit, .setConst rTmp1 1, .add rBit rTmp1 rAddr,
        emitGate2Prog 3 rBit rAddr, .setConst rTmp1 1, .add rT rTmp1 rT, .lt rT rH rTmp3]) s
        (fun s' =>
          (∀ r, r ∉ ([rT, rBit, rAddr, rTmp1, rTmp3, rTmp4, rTmp5] : List Reg) → s'.regs r = s.regs r) ∧
          s'.mem = s.mem ∧ s'.inp = s.inp ∧
          s'.regs rT = t + 1 ∧ s'.regs rTmp3 = (if t + 1 < h then 1 else 0) ∧
          s'.out = s.out ++ encNat 3 ++ encNat (aBase + 2 * t) ++ encNat (aBase + 2 * t + 1))
        (6 * V + 32) V M := by
      unfold seqList
      refine HSpec.seq_bound (k1 := 1) (k2 := 6 * V + 31) (by omega)
        (HSpec.add hs (by rw [hT]; omega)) fun s1 h1 hb1 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 6 * V + 30) (by omega)
        (HSpec.add hb1 (by subst h1; simp [haBase, hT]; omega)) fun s2 h2 hb2 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 6 * V + 29) (by omega)
        (HSpec.setConst hb2 (by omega)) fun s3 h3 hb3 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 6 * V + 28) (by omega)
        (HSpec.add hb3 (by subst h3; subst h2; subst h1; simp [haBase, hT]; omega)) fun s4 h4 hb4 => ?_
      have hs04 : OnlyRegs s s4 [rBit, rAddr, rTmp1] := by
        subst h4; subst h3; subst h2; subst h1
        refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
      have hs4_bit : s4.regs rBit = aBase + 2 * t := by
        subst h4; subst h3; subst h2; subst h1; simp [haBase, hT, two_mul]
      have hs4_addr : s4.regs rAddr = aBase + 2 * t + 1 := by
        subst h4; subst h3; subst h2; subst h1; simp [haBase, hT, two_mul]
      refine HSpec.seq_bound (k1 := 6 * V + 25) (k2 := 3) (by omega)
        (emitGate2Prog_hspec (by decide) (by decide) (by decide) (by decide) hb4 le_rfl hV3) fun s5 h5 hb5 => ?_
      have hs5_T : s5.regs rT = t := by rw [h5.1 rT (by decide) (by decide), hs04.1 rT (by decide), hT]
      have hs5_H : s5.regs rH = h := by rw [h5.1 rH (by decide) (by decide), hs04.1 rH (by decide), hH]
      refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega) (HSpec.setConst hb5 (by omega)) fun s6 h6 hb6 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
        (HSpec.add hb6 (by subst h6; simp [hs5_T]; omega)) fun s7 h7 hb7 => ?_
      refine (HSpec.lt hb7 (by omega)).weaken ?_ le_rfl le_rfl le_rfl
      intro s8 h8 _
      have hs58 : OnlyRegs s5 s8 [rT, rTmp1, rTmp3] := by
        subst h8; subst h7; subst h6
        refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
      refine ⟨fun r hr => ?_, hs58.2.1.trans (h5.2.1.trans hs04.2.1),
        hs58.2.2.1.trans (h5.2.2.1.trans hs04.2.2.1),
        by subst h8; subst h7; subst h6; simp [hs5_T],
        by subst h8; subst h7; subst h6; simp [hs5_T, hs5_H], ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨hT', hB', hA', h1', h3', h4', h5'⟩
        rw [hs58.1 r (by simp [hT', h1', h3']), h5.1 r h4' h5', hs04.1 r (by simp [hB', hA', h1'])]
      · rw [hs58.2.2.2, h5.2.2.2, hs04.2.2.2, hs4_bit, hs4_addr]
    refine (HSpec.whileNz_true (k2 := rem * (6 * V + 33) + 1) (hc := by omega) hbody fun s' h' hb' => ?_).weaken
      (fun _ h _ => h) (by nlinarith) le_rfl le_rfl
    have hs'_H : s'.regs rH = h := by rw [h'.1 rH (by decide), hH]
    have hs'_aB : s'.regs rBSign' = aBase := by rw [h'.1 rBSign' (by decide), haBase]
    refine (ih (t + 1) s' hb' (by omega) hs'_H hs'_aB h'.2.2.2.1 h'.2.2.2.2.1).weaken ?_ le_rfl le_rfl le_rfl
    intro sf hf _
    refine ⟨fun r hr => (hf.1 r hr).trans (h'.1 r hr),
      hf.2.1.trans h'.2.1, hf.2.2.1.trans h'.2.2.1, ?_⟩
    rw [hf.2.2.2, h'.2.2.2.2.2, List.range'_succ, List.map_cons, List.flatten_cons]
    simp only [List.append_assoc]

lemma emitV0Step1Prog_hspec {n h R : ℕ} {edges : List (Fin n × Fin n)} (hh : 1 ≤ h)
    (j : Fin R) {s : RAMState 40} {V M : ℕ} (hs : ValBounded s V M)
    (hV3 : 3 ≤ V) (hVa : R * n + j.val * (4 * h + 3) + (4 * h + 3) ≤ V)
    (hH : s.regs rH = h) (haBase : s.regs rBSign' = R * n + j.val * (4 * h + 3)) :
    let V0 := singletVerifierG2 n edges h hh
    HSpec emitV0Step1Prog s
      (fun s' =>
        (∀ r, r ∉ ([rT, rBit, rAddr, rTmp1, rTmp3, rTmp4, rTmp5] : List Reg) → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧
        s'.out = s.out ++ ((svStep1 n h).map (Instr.mapWires (majCopyEmb V0 R j))).flatMap Instr.encode)
      (h * (6 * V + 33) + 3) V M := by
  dsimp only
  set V0 := singletVerifierG2 n edges h hh
  unfold emitV0Step1Prog seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := h * (6 * V + 33) + 2) (by omega)
    (HSpec.setConst hs (Nat.zero_le V)) fun s1 h1 hb1 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := h * (6 * V + 33) + 1) (by omega)
    (HSpec.lt hb1 (by omega)) fun s2 h2 hb2 => ?_
  have hs02 : OnlyRegs s s2 [rT, rTmp3] := by
    subst h2; subst h1
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2]
  have hs2_H : s2.regs rH = h := by rw [hs02.1 rH (by decide), hH]
  have hs2_aB : s2.regs rBSign' = R * n + j.val * (4 * h + 3) := by rw [hs02.1 rBSign' (by decide), haBase]
  have hs2_T : s2.regs rT = 0 := by subst h2; subst h1; simp
  have hs2_T3 : s2.regs rTmp3 = if 0 < h then 1 else 0 := by subst h2; subst h1; simp [hH]
  refine (emitV0Step1Loop_hspec (edges := edges) hh j hV3 hVa h 0 s2 hb2 (by omega)
    hs2_H hs2_aB hs2_T hs2_T3).weaken ?_ le_rfl le_rfl le_rfl
  intro sf hf _
  refine ⟨fun r hr => ?_, hf.2.1.trans hs02.2.1, hf.2.2.1.trans hs02.2.2.1, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hf.1 r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2]),
      hs02.1 r (by simp [hr.1, hr.2.2.2.2.1])]
  · rw [hf.2.2.2, hs02.2.2.2]
    congr 1
    -- Match the range' encoding with `(svStep1 n h).map ...`
    have hgen : ∀ (k : ℕ) (hk : k ≤ h),
        ((svStep1Prefix n h k hk).map (Instr.mapWires (svCopyEmb n edges h hh R j))).flatMap Instr.encode =
        ((List.range' 0 k 1).map fun q =>
          encNat 3 ++ encNat (R * n + j.val * (4 * h + 3) + 2 * q) ++
            encNat (R * n + j.val * (4 * h + 3) + 2 * q + 1)).flatten := by
      intro k
      induction k with
      | zero => intro _; simp [svStep1Prefix]
      | succ k ih =>
        intro hk
        have hsplit : svStep1Prefix n h (k + 1) hk =
            svStep1Prefix n h k (by omega) ++
              [g2HH ⟨n + 2 * k, by omega⟩ ⟨n + 2 * k + 1, by omega⟩ (by intro heq; simp [Fin.ext_iff] at heq)] := by
          unfold svStep1Prefix
          rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.map_map]; rfl
        rw [hsplit, List.map_append, List.flatMap_append, ih (by omega),
            List.range'_concat, List.map_append, List.flatten_append]
        congr 1
        simp only [List.map_singleton, List.flatMap_singleton, List.flatten_singleton, zero_add, one_mul,
          g2HH_mapWires_encode]
        rw [svCopyEmb_anc_val' n edges h hh R j _ (2 * k) (by omega) rfl,
            svCopyEmb_anc_val' n edges h hh R j _ (2 * k + 1) (by omega) (by dsimp; omega)]
        simp only [Nat.add_assoc]
    exact (hgen h le_rfl).symm

/-- Emit `svFlipZeroBits n h eIdx` for copy `j`: for `t = 0 .. 2*h - 1`, if bit `t` of `rEdge` is `0`,
    emit `g2X (aBase + t)`. Modifies only `[rT, rJ, rBit, rTmp1, rTmp2, rTmp3, rTmp4, rTmp5]`. -/
def emitFlipZeroBitsProg : RAMProg 40 :=
  seqList [
    .setConst rT 0,
    .copy rEdge rJ,
    .add rH rH rTmp3,
    .lt rT rTmp3 rTmp2,
    .whileNz rTmp2 (seqList [
      .setConst rTmp1 2,
      .mod rJ rTmp1 rTmp2,
      .ifNz rTmp2 .skip (seqList [.add rBSign' rT rBit, emitGate1Prog 0 rBit]),
      .setConst rTmp1 2,
      .div rJ rTmp1 rJ,
      .setConst rTmp1 1,
      .add rT rTmp1 rT,
      .lt rT rTmp3 rTmp2
    ])
  ]

private lemma emitFlipZeroBitsLoop_hspec {h aBase eIdx V M : ℕ}
    (hV3 : 3 ≤ V) (hVa : aBase + 2 * h ≤ V) :
    ∀ (rem t : ℕ) (s : RAMState 40),
      ValBounded s V M →
      t + rem = 2 * h →
      s.regs rBSign' = aBase → s.regs rT = t →
      s.regs rJ = eIdx / 2 ^ t → s.regs rTmp3 = 2 * h →
      s.regs rTmp2 = (if t < 2 * h then 1 else 0) →
      HSpec (.whileNz rTmp2 (seqList [
        .setConst rTmp1 2, .mod rJ rTmp1 rTmp2,
        .ifNz rTmp2 .skip (seqList [.add rBSign' rT rBit, emitGate1Prog 0 rBit]),
        .setConst rTmp1 2, .div rJ rTmp1 rJ, .setConst rTmp1 1, .add rT rTmp1 rT,
        .lt rT rTmp3 rTmp2])) s
        (fun s' =>
          (∀ r, r ∉ ([rT, rJ, rBit, rTmp1, rTmp2, rTmp4, rTmp5] : List Reg) → s'.regs r = s.regs r) ∧
          s'.mem = s.mem ∧ s'.inp = s.inp ∧
          s'.out = s.out ++
            ((List.range' t rem 1).flatMap fun q =>
              if eIdx.testBit q then [] else encNat 0 ++ encNat (aBase + q)))
        (rem * (3 * V + 31) + 1) V M := by
  intro rem
  induction rem with
  | zero =>
    intro t s hs ht _ _ _ _ hT2
    have hT2_0 : s.regs rTmp2 = 0 := by rw [hT2]; simp [show ¬ t < 2 * h by omega]
    refine (HSpec.whileNz_false rTmp2 _ hs hT2_0).weaken ?_ (by omega) le_rfl le_rfl
    intro s' h' _; rw [h']; exact ⟨fun _ _ => rfl, rfl, rfl, by simp⟩
  | succ rem ih =>
    intro t s hs ht haBase hT hJ hT3 hT2
    have htlt : t < 2 * h := by omega
    have hT2_1 : s.regs rTmp2 = 1 := by rw [hT2]; simp [htlt]
    have hbody : HSpec (seqList [
        .setConst rTmp1 2, .mod rJ rTmp1 rTmp2,
        .ifNz rTmp2 .skip (seqList [.add rBSign' rT rBit, emitGate1Prog 0 rBit]),
        .setConst rTmp1 2, .div rJ rTmp1 rJ, .setConst rTmp1 1, .add rT rTmp1 rT,
        .lt rT rTmp3 rTmp2]) s
        (fun s' =>
          (∀ r, r ∉ ([rT, rJ, rBit, rTmp1, rTmp2, rTmp4, rTmp5] : List Reg) → s'.regs r = s.regs r) ∧
          s'.mem = s.mem ∧ s'.inp = s.inp ∧
          s'.regs rT = t + 1 ∧ s'.regs rJ = eIdx / 2 ^ (t + 1) ∧
          s'.regs rTmp2 = (if t + 1 < 2 * h then 1 else 0) ∧
          s'.out = s.out ++ (if eIdx.testBit t then [] else encNat 0 ++ encNat (aBase + t)))
        (3 * V + 30) V M := by
      unfold seqList
      refine HSpec.seq_bound (k1 := 1) (k2 := 3 * V + 29) (by omega) (HSpec.setConst hs (by omega)) fun s1 h1 hb1 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 3 * V + 28) (by omega) (HSpec.mod hb1) fun s2 h2 hb2 => ?_
      have hs02 : OnlyRegs s s2 [rTmp1, rTmp2] := by
        subst h2; subst h1
        refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2]
      have hs2_mod : s2.regs rTmp2 = (eIdx / 2 ^ t) % 2 := by subst h2; subst h1; simp [hJ]
      have hs2_aB : s2.regs rBSign' = aBase := by rw [hs02.1 rBSign' (by decide), haBase]
      have hs2_T : s2.regs rT = t := by rw [hs02.1 rT (by decide), hT]
      have hs2_J : s2.regs rJ = eIdx / 2 ^ t := by rw [hs02.1 rJ (by decide), hJ]
      have hs2_T3 : s2.regs rTmp3 = 2 * h := by rw [hs02.1 rTmp3 (by decide), hT3]
      have hif : HSpec (.ifNz rTmp2 .skip (seqList [.add rBSign' rT rBit, emitGate1Prog 0 rBit])) s2
          (fun s3 =>
            (∀ r, r ∉ ([rBit, rTmp4, rTmp5] : List Reg) → s3.regs r = s2.regs r) ∧
            s3.mem = s2.mem ∧ s3.inp = s2.inp ∧
            s3.out = s2.out ++ (if eIdx.testBit t then [] else encNat 0 ++ encNat (aBase + t)))
          (3 * V + 23) V M := by
        have htb := testBit_eq_mod_two eIdx t
        by_cases hmod : (eIdx / 2 ^ t) % 2 = 0
        · have hbit : eIdx.testBit t = false := by rw [htb, hmod]; decide
          have hc : s2.regs rTmp2 = 0 := hs2_mod.trans hmod
          refine (HSpec.ifNz_false (k := 3 * V + 21) rTmp2 _ _ hc ?_).weaken (fun _ h _ => h) (by omega) le_rfl le_rfl
          unfold seqList
          refine HSpec.seq_bound (k1 := 1) (k2 := 3 * V + 20) (by omega)
            (HSpec.add hb2 (by rw [hs2_aB, hs2_T]; omega)) fun s2a h2a hb2a => ?_
          have hs2a_bit : s2a.regs rBit = aBase + t := by subst h2a; simp [hs2_aB, hs2_T]
          refine (emitGate1Prog_hspec (by decide) (by decide) hb2a (by omega) hV3).weaken ?_ le_rfl le_rfl le_rfl
          intro s3 h3 _
          refine ⟨fun r hr => ?_, h3.2.1.trans (by subst h2a; rfl), h3.2.2.1.trans (by subst h2a; rfl), ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
            rw [h3.1 r hr.2.1 hr.2.2]; subst h2a; simp [RAMState.setReg, Function.update_of_ne hr.1]
          · rw [h3.2.2.2, hs2a_bit]; subst h2a; simp [hbit, List.append_assoc]
        · have hmod1 : (eIdx / 2 ^ t) % 2 = 1 := by have := Nat.mod_lt (eIdx / 2 ^ t) (by omega : 0 < 2); omega
          have hbit : eIdx.testBit t = true := by rw [htb, hmod1]; decide
          have hc : s2.regs rTmp2 ≠ 0 := by rw [hs2_mod]; omega
          refine (HSpec.ifNz_true rTmp2 _ _ hc (HSpec.skip hb2)).weaken ?_ (by omega) le_rfl le_rfl
          intro s3 h3 _; rw [h3]; exact ⟨fun _ _ => rfl, rfl, rfl, by simp [hbit]⟩
      refine HSpec.seq_bound (k1 := 3 * V + 23) (k2 := 5) (by omega) hif fun s3 h3 hb3 => ?_
      have hs3_J : s3.regs rJ = eIdx / 2 ^ t := by rw [h3.1 rJ (by decide), hs2_J]
      have hs3_T : s3.regs rT = t := by rw [h3.1 rT (by decide), hs2_T]
      have hs3_T3 : s3.regs rTmp3 = 2 * h := by rw [h3.1 rTmp3 (by decide), hs2_T3]
      refine HSpec.seq_bound (k1 := 1) (k2 := 4) (by omega) (HSpec.setConst hb3 (by omega)) fun s4 h4 hb4 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 3) (by omega) (HSpec.div hb4) fun s5 h5 hb5 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega) (HSpec.setConst hb5 (by omega)) fun s6 h6 hb6 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
        (HSpec.add hb6 (by subst h6; subst h5; subst h4; simp [hs3_T]; omega)) fun s7 h7 hb7 => ?_
      refine (HSpec.lt hb7 (by omega)).weaken ?_ le_rfl le_rfl le_rfl
      intro s8 h8 _
      have hs38 : OnlyRegs s3 s8 [rT, rJ, rTmp1, rTmp2] := by
        subst h8; subst h7; subst h6; subst h5; subst h4
        refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨hT', hJ', h1', h2'⟩
        simp [RAMState.setReg, Function.update_of_ne, hT', hJ', h1', h2']
      refine ⟨fun r hr => ?_, hs38.2.1.trans (h3.2.1.trans hs02.2.1),
        hs38.2.2.1.trans (h3.2.2.1.trans hs02.2.2.1),
        by subst h8; subst h7; subst h6; subst h5; subst h4; simp [hs3_T],
        by subst h8; subst h7; subst h6; subst h5; subst h4; simp [hs3_J, div_two_pow_succ],
        by subst h8; subst h7; subst h6; subst h5; subst h4; simp [hs3_T, hs3_T3],
        by rw [hs38.2.2.2, h3.2.2.2, hs02.2.2.2]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rcases hr with ⟨hT', hJ', hB', h1', h2', h4', h5'⟩
      rw [hs38.1 r (by simp [hT', hJ', h1', h2']), h3.1 r (by simp [hB', h4', h5']), hs02.1 r (by simp [h1', h2'])]
    refine (HSpec.whileNz_true (k2 := rem * (3 * V + 31) + 1) (hc := by omega) hbody fun s' h' hb' => ?_).weaken
      (fun _ h _ => h) (by nlinarith) le_rfl le_rfl
    have hs'_aB : s'.regs rBSign' = aBase := by rw [h'.1 rBSign' (by decide), haBase]
    have hs'_T3 : s'.regs rTmp3 = 2 * h := by rw [h'.1 rTmp3 (by decide), hT3]
    refine (ih (t + 1) s' hb' (by omega) hs'_aB h'.2.2.2.1 h'.2.2.2.2.1 hs'_T3 h'.2.2.2.2.2.1).weaken
      ?_ le_rfl le_rfl le_rfl
    intro sf hf _
    refine ⟨fun r hr => (hf.1 r hr).trans (h'.1 r hr),
      hf.2.1.trans h'.2.1, hf.2.2.1.trans h'.2.2.1, ?_⟩
    rw [hf.2.2.2, h'.2.2.2.2.2.2, List.range'_succ, List.flatMap_cons, List.append_assoc]

lemma emitFlipZeroBitsProg_hspec {n h R eIdx : ℕ} {edges : List (Fin n × Fin n)} (hh : 1 ≤ h)
    (j : Fin R) {s : RAMState 40} {V M : ℕ} (hs : ValBounded s V M)
    (hV3 : 3 ≤ V) (hVa : R * n + j.val * (4 * h + 3) + (4 * h + 3) ≤ V)
    (hH : s.regs rH = h) (haBase : s.regs rBSign' = R * n + j.val * (4 * h + 3))
    (hEdge : s.regs rEdge = eIdx) :
    let V0 := singletVerifierG2 n edges h hh
    HSpec emitFlipZeroBitsProg s
      (fun s' =>
        (∀ r, r ∉ ([rT, rJ, rBit, rTmp1, rTmp2, rTmp3, rTmp4, rTmp5] : List Reg) → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧
        s'.out = s.out ++ ((svFlipZeroBits n h eIdx).map (Instr.mapWires (majCopyEmb V0 R j))).flatMap Instr.encode)
      (2 * h * (3 * V + 31) + 5) V M := by
  dsimp only
  set V0 := singletVerifierG2 n edges h hh
  set aBase := R * n + j.val * (4 * h + 3)
  unfold emitFlipZeroBitsProg seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := 2 * h * (3 * V + 31) + 4) (by omega)
    (HSpec.setConst hs (Nat.zero_le V)) fun s1 h1 hb1 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 2 * h * (3 * V + 31) + 3) (by omega) (HSpec.copy hb1) fun s2 h2 hb2 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 2 * h * (3 * V + 31) + 2) (by omega)
    (HSpec.add hb2 (by subst h2; subst h1; simp [hH]; omega)) fun s3 h3 hb3 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 2 * h * (3 * V + 31) + 1) (by omega)
    (HSpec.lt hb3 (by omega)) fun s4 h4 hb4 => ?_
  have hs04 : OnlyRegs s s4 [rT, rJ, rTmp2, rTmp3] := by
    subst h4; subst h3; subst h2; subst h1
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rcases hr with ⟨hT', hJ', h2', h3'⟩
    simp [RAMState.setReg, Function.update_of_ne, hT', hJ', h2', h3']
  have hs4_aB : s4.regs rBSign' = aBase := by rw [hs04.1 rBSign' (by decide), haBase]
  have hs4_T : s4.regs rT = 0 := by subst h4; subst h3; subst h2; subst h1; simp
  have hs4_J : s4.regs rJ = eIdx / 2 ^ 0 := by subst h4; subst h3; subst h2; subst h1; simp [hEdge]
  have hs4_T3 : s4.regs rTmp3 = 2 * h := by subst h4; subst h3; subst h2; subst h1; simp [hH, two_mul]
  have hs4_T2 : s4.regs rTmp2 = if 0 < 2 * h then 1 else 0 := by
    subst h4; subst h3; subst h2; subst h1; simp [hH, two_mul]
  refine (emitFlipZeroBitsLoop_hspec (h := h) (aBase := aBase) (eIdx := eIdx) hV3 (by omega)
    (2 * h) 0 s4 hb4 (by omega) hs4_aB hs4_T hs4_J hs4_T3 hs4_T2).weaken ?_ le_rfl le_rfl le_rfl
  intro sf hf _
  refine ⟨fun r hr => ?_, hf.2.1.trans hs04.2.1, hf.2.2.1.trans hs04.2.2.1, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rcases hr with ⟨hT', hJ', hB', h1', h2', h3', h4', h5'⟩
    rw [hf.1 r (by simp [hT', hJ', hB', h1', h2', h4', h5']), hs04.1 r (by simp [hT', hJ', h2', h3'])]
  · rw [hf.2.2.2, hs04.2.2.2]
    congr 1
    have hgen : ∀ (k : ℕ) (hk : k ≤ 2 * h),
        ((svFlipZeroBitsPrefix n h eIdx k hk).map (Instr.mapWires (svCopyEmb n edges h hh R j))).flatMap Instr.encode =
        ((List.range' 0 k 1).flatMap fun q =>
          if eIdx.testBit q then [] else encNat 0 ++ encNat (aBase + q)) := by
      intro k
      induction k with
      | zero => intro _; simp [svFlipZeroBitsPrefix]
      | succ k ih =>
        intro hk
        have hsplit : svFlipZeroBitsPrefix n h eIdx (k + 1) hk =
            svFlipZeroBitsPrefix n h eIdx k (by omega) ++
              (if eIdx.testBit k then [] else [g2X (svAddr n h ⟨k, by omega⟩)]) := by
          unfold svFlipZeroBitsPrefix
          rw [List.finRange_succ_last, List.filterMap_append]
          congr 1
          · rw [List.filterMap_map]; rfl
          · simp only [List.filterMap_cons, List.filterMap_nil, Fin.val_last]
            cases eIdx.testBit k <;> simp
        rw [hsplit, List.map_append, List.flatMap_append, ih (by omega),
            List.range'_concat, List.flatMap_append]
        congr 1
        simp only [List.flatMap_singleton, zero_add, one_mul]
        cases hbit : eIdx.testBit k with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.map_singleton, List.flatMap_singleton,
            g2X_mapWires_encode]
          rw [svCopyEmb_anc_val' n edges h hh R j _ k (by omega) rfl]
    exact (hgen (2 * h) le_rfl).symm

/-- Helper: emit initial ladder gate `g2Toffoli aBase (aBase + 1) (aBase + 2*h)`.
    Modifies only `[rBit, rAddr, rVal, rTmp1, rTmp4, rTmp5]`. -/
def emitLadderInitProg : RAMProg 40 :=
  seqList [
    .copy rBSign' rBit,
    .setConst rTmp1 1,
    .add rBSign' rTmp1 rAddr,
    .add rH rH rTmp1,
    .add rBSign' rTmp1 rVal,
    emitGate3Prog 2 rBit rAddr rVal
  ]

/-- Helper: emit ladder step `r = s.regs rT`: `g2Toffoli (aBase + 2*h + r) (aBase + r + 2) (aBase + 2*h + r + 1)`.
    Modifies only `[rBit, rAddr, rVal, rTmp1, rTmp4, rTmp5]`. -/
def emitLadderStepProg : RAMProg 40 :=
  seqList [
    .add rH rH rTmp1,
    .add rBSign' rTmp1 rBit,
    .add rBit rT rBit,
    .add rBSign' rT rAddr,
    .setConst rTmp1 2,
    .add rAddr rTmp1 rAddr,
    .setConst rTmp1 1,
    .add rBit rTmp1 rVal,
    emitGate3Prog 2 rBit rAddr rVal
  ]

lemma emitLadderInitProg_hspec {h aBase V M : ℕ} {s : RAMState 40}
    (hs : ValBounded s V M) (hV3 : 3 ≤ V) (hVa : aBase + 4 * h + 3 ≤ V)
    (hH : s.regs rH = h) (haBase : s.regs rBSign' = aBase) :
    HSpec emitLadderInitProg s
      (fun s' =>
        (∀ r, r ∉ ([rBit, rAddr, rVal, rTmp1, rTmp4, rTmp5] : List Reg) → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧
        s'.out = s.out ++ encNat 2 ++ encNat aBase ++ encNat (aBase + 1) ++ encNat (aBase + 2 * h))
      (9 * V + 35) V M := by
  unfold emitLadderInitProg seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 34) (by omega) (HSpec.copy hs) fun s1 h1 hb1 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 33) (by omega) (HSpec.setConst hb1 (by omega)) fun s2 h2 hb2 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 32) (by omega)
    (HSpec.add hb2 (by subst h2; subst h1; simp [haBase]; omega)) fun s3 h3 hb3 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 31) (by omega)
    (HSpec.add hb3 (by subst h3; subst h2; subst h1; simp [hH]; omega)) fun s4 h4 hb4 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 30) (by omega)
    (HSpec.add hb4 (by subst h4; subst h3; subst h2; subst h1; simp [haBase, hH]; omega)) fun s5 h5 hb5 => ?_
  have hs05 : OnlyRegs s s5 [rBit, rAddr, rVal, rTmp1] := by
    subst h5; subst h4; subst h3; subst h2; subst h1
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  have hs5_bit : s5.regs rBit = aBase := by subst h5; subst h4; subst h3; subst h2; subst h1; simp [haBase]
  have hs5_addr : s5.regs rAddr = aBase + 1 := by subst h5; subst h4; subst h3; subst h2; subst h1; simp [haBase]
  have hs5_val : s5.regs rVal = aBase + 2 * h := by
    subst h5; subst h4; subst h3; subst h2; subst h1; simp [haBase, hH, two_mul]
  refine (emitGate3Prog_hspec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hb5 (by omega) hV3).weaken ?_ le_rfl le_rfl le_rfl
  intro s6 h6 _
  refine ⟨fun r hr => ?_, h6.2.1.trans hs05.2.1, h6.2.2.1.trans hs05.2.2.1,
    by rw [h6.2.2.2, hs05.2.2.2, hs5_bit, hs5_addr, hs5_val]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  rcases hr with ⟨hB', hA', hV', h1', h4', h5'⟩
  rw [h6.1 r h4' h5', hs05.1 r (by simp [hB', hA', hV', h1'])]

lemma emitLadderStepProg_hspec {h aBase rVal0 V M : ℕ} {s : RAMState 40}
    (hs : ValBounded s V M) (hV3 : 3 ≤ V) (hVa : aBase + 4 * h + 3 ≤ V)
    (hrle : rVal0 < 2 * h)
    (hH : s.regs rH = h) (haBase : s.regs rBSign' = aBase) (hT : s.regs rT = rVal0) :
    HSpec emitLadderStepProg s
      (fun s' =>
        (∀ r, r ∉ ([rBit, rAddr, rVal, rTmp1, rTmp4, rTmp5] : List Reg) → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧
        s'.out = s.out ++ encNat 2 ++ encNat (aBase + 2 * h + rVal0) ++
          encNat (aBase + rVal0 + 2) ++ encNat (aBase + 2 * h + rVal0 + 1))
      (9 * V + 38) V M := by
  unfold emitLadderStepProg seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 37) (by omega)
    (HSpec.add hs (by rw [hH]; omega)) fun s1 h1 hb1 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 36) (by omega)
    (HSpec.add hb1 (by subst h1; simp [haBase, hH]; omega)) fun s2 h2 hb2 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 35) (by omega)
    (HSpec.add hb2 (by subst h2; subst h1; simp [haBase, hH, hT]; omega)) fun s3 h3 hb3 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 34) (by omega)
    (HSpec.add hb3 (by subst h3; subst h2; subst h1; simp [haBase, hT]; omega)) fun s4 h4 hb4 => ?_
  have hs04 : OnlyRegs s s4 [rBit, rAddr, rTmp1] := by
    subst h4; subst h3; subst h2; subst h1
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
  have hs4_bit : s4.regs rBit = aBase + 2 * h + rVal0 := by
    subst h4; subst h3; subst h2; subst h1; simp [haBase, hH, hT, two_mul]
  have hs4_addr : s4.regs rAddr = aBase + rVal0 := by
    subst h4; subst h3; subst h2; subst h1; simp [haBase, hT]
  refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 33) (by omega) (HSpec.setConst hb4 (by omega)) fun s5 h5 hb5 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 32) (by omega)
    (HSpec.add hb5 (by subst h5; simp [hs4_addr]; omega)) fun s6 h6 hb6 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 31) (by omega) (HSpec.setConst hb6 (by omega)) fun s7 h7 hb7 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 30) (by omega)
    (HSpec.add hb7 (by subst h7; subst h6; subst h5; simp [hs4_bit]; omega)) fun s8 h8 hb8 => ?_
  have hs48 : OnlyRegs s4 s8 [rAddr, rVal, rTmp1] := by
    subst h8; subst h7; subst h6; subst h5
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
  have hs8_bit : s8.regs rBit = aBase + 2 * h + rVal0 := by rw [hs48.1 rBit (by decide), hs4_bit]
  have hs8_addr : s8.regs rAddr = aBase + rVal0 + 2 := by
    subst h8; subst h7; subst h6; subst h5; simp [hs4_addr]
  have hs8_val : s8.regs rVal = aBase + 2 * h + rVal0 + 1 := by
    subst h8; subst h7; subst h6; subst h5; simp [hs4_bit]
  refine (emitGate3Prog_hspec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hb8 (by omega) hV3).weaken ?_ le_rfl le_rfl le_rfl
  intro s9 h9 _
  refine ⟨fun r hr => ?_, h9.2.1.trans (hs48.2.1.trans hs04.2.1),
    h9.2.2.1.trans (hs48.2.2.1.trans hs04.2.2.1),
    by rw [h9.2.2.2, hs48.2.2.2, hs04.2.2.2, hs8_bit, hs8_addr, hs8_val]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  rcases hr with ⟨hB', hA', hV', h1', h4', h5'⟩
  rw [h9.1 r h4' h5', hs48.1 r (by simp [hA', hV', h1']), hs04.1 r (by simp [hB', hA', h1'])]

/-- Emit `svLadderUp n h hh` for copy `j`.
    Modifies only `[rT, rBit, rAddr, rVal, rTmp1, rTmp2, rTmp3, rTmp4, rTmp5]`. -/
def emitLadderUpProg : RAMProg 40 :=
  seqList [
    emitLadderInitProg,
    .add rH rH rTmp3,
    .setConst rTmp1 2,
    .sub rTmp3 rTmp1 rTmp3,
    .setConst rT 0,
    .lt rT rTmp3 rTmp2,
    .whileNz rTmp2 (seqList [
      emitLadderStepProg,
      .setConst rTmp1 1,
      .add rT rTmp1 rT,
      .lt rT rTmp3 rTmp2
    ])
  ]

/-- Emit `(svLadderUp n h hh).reverse` for copy `j`.
    Modifies only `[rT, rBit, rAddr, rVal, rTmp1, rTmp2, rTmp4, rTmp5]`. -/
def emitLadderDownProg : RAMProg 40 :=
  seqList [
    .add rH rH rTmp1,
    .setConst rTmp2 2,
    .sub rTmp1 rTmp2 rT,
    .whileNz rT (seqList [
      .setConst rTmp1 1,
      .sub rT rTmp1 rT,
      emitLadderStepProg
    ]),
    emitLadderInitProg
  ]

private lemma emitLadderUpLoop_hspec {h aBase V M : ℕ} (hh : 1 ≤ h)
    (hV3 : 3 ≤ V) (hVa : aBase + 4 * h + 3 ≤ V) :
    ∀ (rem r : ℕ) (s : RAMState 40),
      ValBounded s V M →
      r + rem = 2 * h - 2 →
      s.regs rH = h → s.regs rBSign' = aBase →
      s.regs rT = r → s.regs rTmp3 = 2 * h - 2 →
      s.regs rTmp2 = (if r < 2 * h - 2 then 1 else 0) →
      HSpec (.whileNz rTmp2 (seqList [
        emitLadderStepProg, .setConst rTmp1 1, .add rT rTmp1 rT, .lt rT rTmp3 rTmp2])) s
        (fun s' =>
          (∀ r, r ∉ ([rT, rBit, rAddr, rVal, rTmp1, rTmp2, rTmp4, rTmp5] : List Reg) → s'.regs r = s.regs r) ∧
          s'.mem = s.mem ∧ s'.inp = s.inp ∧
          s'.out = s.out ++
            ((List.range' r rem 1).flatMap fun q =>
              encNat 2 ++ encNat (aBase + 2 * h + q) ++ encNat (aBase + q + 2) ++ encNat (aBase + 2 * h + q + 1)))
        (rem * (9 * V + 42) + 1) V M := by
  intro rem
  induction rem with
  | zero =>
    intro r s hs hr _ _ _ _ hT2
    have hT2_0 : s.regs rTmp2 = 0 := by rw [hT2]; simp [show ¬ r < 2 * h - 2 by omega]
    refine (HSpec.whileNz_false rTmp2 _ hs hT2_0).weaken ?_ (by omega) le_rfl le_rfl
    intro s' h' _; rw [h']; exact ⟨fun _ _ => rfl, rfl, rfl, by simp⟩
  | succ rem ih =>
    intro r s hs hr hH haBase hT hT3 hT2
    have hrlt : r < 2 * h - 2 := by omega
    have hT2_1 : s.regs rTmp2 = 1 := by rw [hT2]; simp [hrlt]
    have hbody : HSpec (seqList [
        emitLadderStepProg, .setConst rTmp1 1, .add rT rTmp1 rT, .lt rT rTmp3 rTmp2]) s
        (fun s' =>
          (∀ reg, reg ∉ ([rT, rBit, rAddr, rVal, rTmp1, rTmp2, rTmp4, rTmp5] : List Reg) → s'.regs reg = s.regs reg) ∧
          s'.mem = s.mem ∧ s'.inp = s.inp ∧
          s'.regs rT = r + 1 ∧ s'.regs rTmp2 = (if r + 1 < 2 * h - 2 then 1 else 0) ∧
          s'.out = s.out ++ encNat 2 ++ encNat (aBase + 2 * h + r) ++
            encNat (aBase + r + 2) ++ encNat (aBase + 2 * h + r + 1))
        (9 * V + 41) V M := by
      unfold seqList
      refine HSpec.seq_bound (k1 := 9 * V + 38) (k2 := 3) (by omega)
        (emitLadderStepProg_hspec hs hV3 hVa (by omega) hH haBase hT) fun s1 h1 hb1 => ?_
      have hs1_T : s1.regs rT = r := by rw [h1.1 rT (by decide), hT]
      have hs1_T3 : s1.regs rTmp3 = 2 * h - 2 := by rw [h1.1 rTmp3 (by decide), hT3]
      refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega) (HSpec.setConst hb1 (by omega)) fun s2 h2 hb2 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
        (HSpec.add hb2 (by subst h2; simp [hs1_T]; omega)) fun s3 h3 hb3 => ?_
      refine (HSpec.lt hb3 (by omega)).weaken ?_ le_rfl le_rfl le_rfl
      intro s4 h4 _
      have hs14 : OnlyRegs s1 s4 [rT, rTmp1, rTmp2] := by
        subst h4; subst h3; subst h2
        refine ⟨fun reg hreg => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
        simp [RAMState.setReg, Function.update_of_ne, hreg.1, hreg.2.1, hreg.2.2]
      refine ⟨fun reg hreg => ?_, hs14.2.1.trans h1.2.1, hs14.2.2.1.trans h1.2.2.1,
        by subst h4; subst h3; subst h2; simp [hs1_T],
        by subst h4; subst h3; subst h2; simp [hs1_T, hs1_T3],
        by rw [hs14.2.2.2, h1.2.2.2]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
      rcases hreg with ⟨hT', hB', hA', hV', h1', h2', h4', h5'⟩
      rw [hs14.1 reg (by simp [hT', h1', h2']), h1.1 reg (by simp [hB', hA', hV', h1', h4', h5'])]
    refine (HSpec.whileNz_true (k2 := rem * (9 * V + 42) + 1) (hc := by omega) hbody fun s' h' hb' => ?_).weaken
      (fun _ h _ => h) (by nlinarith) le_rfl le_rfl
    have hs'_H : s'.regs rH = h := by rw [h'.1 rH (by decide), hH]
    have hs'_aB : s'.regs rBSign' = aBase := by rw [h'.1 rBSign' (by decide), haBase]
    have hs'_T3 : s'.regs rTmp3 = 2 * h - 2 := by rw [h'.1 rTmp3 (by decide), hT3]
    refine (ih (r + 1) s' hb' (by omega) hs'_H hs'_aB h'.2.2.2.1 hs'_T3 h'.2.2.2.2.1).weaken
      ?_ le_rfl le_rfl le_rfl
    intro sf hf _
    refine ⟨fun reg hreg => (hf.1 reg hreg).trans (h'.1 reg hreg),
      hf.2.1.trans h'.2.1, hf.2.2.1.trans h'.2.2.1, ?_⟩
    rw [hf.2.2.2, h'.2.2.2.2.2, List.range'_succ, List.flatMap_cons]
    simp only [List.append_assoc]

private lemma svLadderUpPrefix_encode_eq {n h R : ℕ} {edges : List (Fin n × Fin n)} (hh : 1 ≤ h)
    (j : Fin R) :
    let aBase := R * n + j.val * (4 * h + 3)
    ∀ (k : ℕ) (hk : k ≤ 2 * h - 2),
      ((svLadderUpPrefix n h hh k hk).map (Instr.mapWires (svCopyEmb n edges h hh R j))).flatMap Instr.encode =
        encNat 2 ++ encNat aBase ++ encNat (aBase + 1) ++ encNat (aBase + 2 * h) ++
        ((List.range' 0 k 1).flatMap fun q =>
          encNat 2 ++ encNat (aBase + 2 * h + q) ++ encNat (aBase + q + 2) ++ encNat (aBase + 2 * h + q + 1)) := by
  dsimp only
  set aBase := R * n + j.val * (4 * h + 3)
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [svLadderUpPrefix, List.finRange_zero, List.map_nil, List.map_cons, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.range'_zero, g2Toffoli_mapWires_encode]
    rw [svCopyEmb_anc_val' n edges h hh R j _ 0 (by omega) rfl,
        svCopyEmb_anc_val' n edges h hh R j _ 1 (by omega) rfl,
        svCopyEmb_anc_val' n edges h hh R j _ (2 * h) (by omega) rfl]
    simp only [aBase, add_zero]
  | succ k ih =>
    intro hk
    have hsplit : svLadderUpPrefix n h hh (k + 1) hk =
        svLadderUpPrefix n h hh k (by omega) ++
          [g2Toffoli ⟨n + 2 * h + k, by omega⟩ ⟨n + k + 2, by omega⟩ ⟨n + 2 * h + k + 1, by omega⟩
            (by intro heq; simp [Fin.ext_iff] at heq; omega)
            (by intro heq; simp [Fin.ext_iff] at heq)
            (by intro heq; simp [Fin.ext_iff] at heq; omega)] := by
      unfold svLadderUpPrefix
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.map_map, List.cons_append]; rfl
    rw [hsplit, List.map_append, List.flatMap_append, ih (by omega),
        List.range'_concat, List.flatMap_append, List.append_assoc]
    congr 1
    simp only [List.map_singleton, List.flatMap_singleton, zero_add, one_mul, g2Toffoli_mapWires_encode]
    rw [svCopyEmb_anc_val' n edges h hh R j _ (2 * h + k) (by omega) (by dsimp; omega),
        svCopyEmb_anc_val' n edges h hh R j _ (k + 2) (by omega) (by dsimp; omega),
        svCopyEmb_anc_val' n edges h hh R j _ (2 * h + k + 1) (by omega) (by dsimp; omega)]
    simp only [aBase, Nat.add_assoc]

lemma emitLadderUpProg_hspec {n h R : ℕ} {edges : List (Fin n × Fin n)} (hh : 1 ≤ h)
    (j : Fin R) {s : RAMState 40} {V M : ℕ} (hs : ValBounded s V M)
    (hV3 : 3 ≤ V) (hVa : R * n + j.val * (4 * h + 3) + (4 * h + 3) ≤ V)
    (hH : s.regs rH = h) (haBase : s.regs rBSign' = R * n + j.val * (4 * h + 3)) :
    let V0 := singletVerifierG2 n edges h hh
    HSpec emitLadderUpProg s
      (fun s' =>
        (∀ r, r ∉ ([rT, rBit, rAddr, rVal, rTmp1, rTmp2, rTmp3, rTmp4, rTmp5] : List Reg) → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧
        s'.out = s.out ++ ((svLadderUp n h hh).map (Instr.mapWires (majCopyEmb V0 R j))).flatMap Instr.encode)
      (2 * h * (9 * V + 42) + 45) V M := by
  dsimp only
  set V0 := singletVerifierG2 n edges h hh
  set aBase := R * n + j.val * (4 * h + 3)
  unfold emitLadderUpProg seqList
  refine HSpec.seq_bound (k1 := 9 * V + 35) (k2 := (2 * h - 2) * (9 * V + 42) + 6)
    (by have : 1 + (2 * h - 2) ≤ 2 * h := by omega
        nlinarith)
    (emitLadderInitProg_hspec hs hV3 hVa hH haBase) fun s1 h1 hb1 => ?_
  have hs1_H : s1.regs rH = h := by rw [h1.1 rH (by decide), hH]
  have hs1_aB : s1.regs rBSign' = aBase := by rw [h1.1 rBSign' (by decide), haBase]
  refine HSpec.seq_bound (k1 := 1) (k2 := (2 * h - 2) * (9 * V + 42) + 5) (by omega)
    (HSpec.add hb1 (by rw [hs1_H]; omega)) fun s2 h2 hb2 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := (2 * h - 2) * (9 * V + 42) + 4) (by omega)
    (HSpec.setConst hb2 (by omega)) fun s3 h3 hb3 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := (2 * h - 2) * (9 * V + 42) + 3) (by omega)
    (HSpec.sub hb3) fun s4 h4 hb4 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := (2 * h - 2) * (9 * V + 42) + 2) (by omega)
    (HSpec.setConst hb4 (Nat.zero_le V)) fun s5 h5 hb5 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := (2 * h - 2) * (9 * V + 42) + 1) (by omega)
    (HSpec.lt hb5 (by omega)) fun s6 h6 hb6 => ?_
  have hs16 : OnlyRegs s1 s6 [rT, rTmp1, rTmp2, rTmp3] := by
    subst h6; subst h5; subst h4; subst h3; subst h2
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rcases hr with ⟨hT', h1', h2', h3'⟩
    simp [RAMState.setReg, Function.update_of_ne, hT', h1', h2', h3']
  have hs6_H : s6.regs rH = h := by rw [hs16.1 rH (by decide), hs1_H]
  have hs6_aB : s6.regs rBSign' = aBase := by rw [hs16.1 rBSign' (by decide), hs1_aB]
  have hs6_T : s6.regs rT = 0 := by subst h6; subst h5; subst h4; subst h3; subst h2; simp
  have hs6_T3 : s6.regs rTmp3 = 2 * h - 2 := by
    subst h6; subst h5; subst h4; subst h3; subst h2; simp [hs1_H, two_mul]
  have hs6_T2 : s6.regs rTmp2 = if 0 < 2 * h - 2 then 1 else 0 := by
    subst h6; subst h5; subst h4; subst h3; subst h2; simp [hs1_H, two_mul]
  refine (emitLadderUpLoop_hspec hh hV3 hVa (2 * h - 2) 0 s6 hb6 (by omega)
    hs6_H hs6_aB hs6_T hs6_T3 hs6_T2).weaken ?_ le_rfl le_rfl le_rfl
  intro sf hf _
  refine ⟨fun r hr => ?_, hf.2.1.trans (hs16.2.1.trans h1.2.1),
    hf.2.2.1.trans (hs16.2.2.1.trans h1.2.2.1), ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rcases hr with ⟨hT', hB', hA', hV', h1', h2', h3', h4', h5'⟩
    rw [hf.1 r (by simp [hT', hB', hA', hV', h1', h2', h4', h5']),
      hs16.1 r (by simp [hT', h1', h2', h3']),
      h1.1 r (by simp [hB', hA', hV', h1', h4', h5'])]
  · rw [hf.2.2.2, hs16.2.2.2, h1.2.2.2]
    have hL := svLadderUpPrefix_encode_eq (edges := edges) hh j (2 * h - 2) le_rfl
    change _ = s.out ++ ((svLadderUpPrefix n h hh (2 * h - 2) le_rfl).map
      (Instr.mapWires (svCopyEmb n edges h hh R j))).flatMap Instr.encode
    rw [hL]
    simp only [aBase, List.append_assoc]

private lemma emitLadderDownLoop_hspec {h aBase V M : ℕ}
    (hV3 : 3 ≤ V) (hVa : aBase + 4 * h + 3 ≤ V) :
    ∀ (k : ℕ) (hk : k ≤ 2 * h - 2) (s : RAMState 40),
      ValBounded s V M →
      s.regs rH = h → s.regs rBSign' = aBase → s.regs rT = k →
      HSpec (.whileNz rT (seqList [.setConst rTmp1 1, .sub rT rTmp1 rT, emitLadderStepProg])) s
        (fun s' =>
          (∀ r, r ∉ ([rT, rBit, rAddr, rVal, rTmp1, rTmp4, rTmp5] : List Reg) → s'.regs r = s.regs r) ∧
          s'.mem = s.mem ∧ s'.inp = s.inp ∧
          s'.out = s.out ++
            (((List.range' 0 k 1).reverse).flatMap fun q =>
              encNat 2 ++ encNat (aBase + 2 * h + q) ++ encNat (aBase + q + 2) ++ encNat (aBase + 2 * h + q + 1)))
        (k * (9 * V + 41) + 1) V M := by
  intro k
  induction k with
  | zero =>
    intro _ s hs _ _ hT
    refine (HSpec.whileNz_false rT _ hs hT).weaken ?_ (by omega) le_rfl le_rfl
    intro s' h' _; rw [h']; exact ⟨fun _ _ => rfl, rfl, rfl, by simp⟩
  | succ k ih =>
    intro hk s hs hH haBase hT
    have hbody : HSpec (seqList [.setConst rTmp1 1, .sub rT rTmp1 rT, emitLadderStepProg]) s
        (fun s' =>
          (∀ r, r ∉ ([rT, rBit, rAddr, rVal, rTmp1, rTmp4, rTmp5] : List Reg) → s'.regs r = s.regs r) ∧
          s'.mem = s.mem ∧ s'.inp = s.inp ∧
          s'.regs rT = k ∧
          s'.out = s.out ++ encNat 2 ++ encNat (aBase + 2 * h + k) ++
            encNat (aBase + k + 2) ++ encNat (aBase + 2 * h + k + 1))
        (9 * V + 40) V M := by
      unfold seqList
      refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 39) (by omega) (HSpec.setConst hs (by omega)) fun s1 h1 hb1 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 38) (by omega) (HSpec.sub hb1) fun s2 h2 hb2 => ?_
      have hs02 : OnlyRegs s s2 [rT, rTmp1] := by
        subst h2; subst h1
        refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2]
      have hs2_H : s2.regs rH = h := by rw [hs02.1 rH (by decide), hH]
      have hs2_aB : s2.regs rBSign' = aBase := by rw [hs02.1 rBSign' (by decide), haBase]
      have hs2_T : s2.regs rT = k := by subst h2; subst h1; simp [hT]
      refine (emitLadderStepProg_hspec hb2 hV3 hVa (by omega) hs2_H hs2_aB hs2_T).weaken ?_ le_rfl le_rfl le_rfl
      intro s3 h3 _
      refine ⟨fun r hr => ?_, h3.2.1.trans hs02.2.1, h3.2.2.1.trans hs02.2.2.1,
        by rw [h3.1 rT (by decide), hs2_T], by rw [h3.2.2.2, hs02.2.2.2]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rcases hr with ⟨hT', hB', hA', hV', h1', h4', h5'⟩
      rw [h3.1 r (by simp [hB', hA', hV', h1', h4', h5']), hs02.1 r (by simp [hT', h1'])]
    refine (HSpec.whileNz_true (k2 := k * (9 * V + 41) + 1) (hc := by omega) hbody fun s' h' hb' => ?_).weaken
      (fun _ h _ => h) (by nlinarith) le_rfl le_rfl
    have hs'_H : s'.regs rH = h := by rw [h'.1 rH (by decide), hH]
    have hs'_aB : s'.regs rBSign' = aBase := by rw [h'.1 rBSign' (by decide), haBase]
    refine (ih (by omega) s' hb' hs'_H hs'_aB h'.2.2.2.1).weaken ?_ le_rfl le_rfl le_rfl
    intro sf hf _
    refine ⟨fun r hr => (hf.1 r hr).trans (h'.1 r hr),
      hf.2.1.trans h'.2.1, hf.2.2.1.trans h'.2.2.1, ?_⟩
    rw [hf.2.2.2, h'.2.2.2.2, List.range'_concat, List.reverse_append, List.reverse_singleton,
        List.flatMap_append, List.flatMap_singleton]
    simp only [zero_add, one_mul, List.append_assoc]

lemma emitLadderDownProg_hspec {n h R : ℕ} {edges : List (Fin n × Fin n)} (hh : 1 ≤ h)
    (j : Fin R) {s : RAMState 40} {V M : ℕ} (hs : ValBounded s V M)
    (hV3 : 3 ≤ V) (hVa : R * n + j.val * (4 * h + 3) + (4 * h + 3) ≤ V)
    (hH : s.regs rH = h) (haBase : s.regs rBSign' = R * n + j.val * (4 * h + 3)) :
    let V0 := singletVerifierG2 n edges h hh
    HSpec emitLadderDownProg s
      (fun s' =>
        (∀ r, r ∉ ([rT, rBit, rAddr, rVal, rTmp1, rTmp2, rTmp4, rTmp5] : List Reg) → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧
        s'.out = s.out ++ ((svLadderUp n h hh).reverse.map (Instr.mapWires (majCopyEmb V0 R j))).flatMap Instr.encode)
      (2 * h * (9 * V + 41) + 45) V M := by
  dsimp only
  set V0 := singletVerifierG2 n edges h hh
  set aBase := R * n + j.val * (4 * h + 3)
  unfold emitLadderDownProg seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := (2 * h - 2) * (9 * V + 41) + 9 * V + 38)
    (by have : 1 + (2 * h - 2) ≤ 2 * h := by omega
        nlinarith)
    (HSpec.add hs (by rw [hH]; omega)) fun s1 h1 hb1 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := (2 * h - 2) * (9 * V + 41) + 9 * V + 37) (by omega)
    (HSpec.setConst hb1 (by omega)) fun s2 h2 hb2 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := (2 * h - 2) * (9 * V + 41) + 9 * V + 36) (by omega)
    (HSpec.sub hb2) fun s3 h3 hb3 => ?_
  have hs03 : OnlyRegs s s3 [rT, rTmp1, rTmp2] := by
    subst h3; subst h2; subst h1
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
  have hs3_H : s3.regs rH = h := by rw [hs03.1 rH (by decide), hH]
  have hs3_aB : s3.regs rBSign' = aBase := by rw [hs03.1 rBSign' (by decide), haBase]
  have hs3_T : s3.regs rT = 2 * h - 2 := by subst h3; subst h2; subst h1; simp [hH, two_mul]
  refine HSpec.seq_bound (k1 := (2 * h - 2) * (9 * V + 41) + 1) (k2 := 9 * V + 35) (by omega)
    (emitLadderDownLoop_hspec hV3 hVa (2 * h - 2) le_rfl s3 hb3 hs3_H hs3_aB hs3_T) fun s4 h4 hb4 => ?_
  have hs4_H : s4.regs rH = h := by rw [h4.1 rH (by decide), hs3_H]
  have hs4_aB : s4.regs rBSign' = aBase := by rw [h4.1 rBSign' (by decide), hs3_aB]
  refine (emitLadderInitProg_hspec hb4 hV3 hVa hs4_H hs4_aB).weaken ?_ le_rfl le_rfl le_rfl
  intro sf hf _
  refine ⟨fun r hr => ?_, hf.2.1.trans (h4.2.1.trans hs03.2.1),
    hf.2.2.1.trans (h4.2.2.1.trans hs03.2.2.1), ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rcases hr with ⟨hT', hB', hA', hV', h1', h2', h4', h5'⟩
    rw [hf.1 r (by simp [hB', hA', hV', h1', h4', h5']),
      h4.1 r (by simp [hT', hB', hA', hV', h1', h4', h5']),
      hs03.1 r (by simp [hT', h1', h2'])]
  · rw [hf.2.2.2, h4.2.2.2, hs03.2.2.2]
    change _ =
      s.out ++ ((svLadderUpPrefix n h hh (2 * h - 2) le_rfl).reverse.map
        (Instr.mapWires (svCopyEmb n edges h hh R j))).flatMap Instr.encode
    have hrev : ∀ (k : ℕ) (hk : k ≤ 2 * h - 2),
        ((svLadderUpPrefix n h hh k hk).reverse.map (Instr.mapWires (svCopyEmb n edges h hh R j))).flatMap Instr.encode =
        (((List.range' 0 k 1).reverse).flatMap fun q =>
          encNat 2 ++ encNat (aBase + 2 * h + q) ++ encNat (aBase + q + 2) ++ encNat (aBase + 2 * h + q + 1)) ++
        (encNat 2 ++ encNat aBase ++ encNat (aBase + 1) ++ encNat (aBase + 2 * h)) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 := svLadderUpPrefix_encode_eq (edges := edges) hh j 0 hk
        have hrev0 : (svLadderUpPrefix n h hh 0 hk).reverse = svLadderUpPrefix n h hh 0 hk := by
          simp [svLadderUpPrefix]
        rw [hrev0, h0]
        simp [aBase, List.append_assoc]
      | succ k ih =>
        intro hk
        have hsplit : svLadderUpPrefix n h hh (k + 1) hk =
            svLadderUpPrefix n h hh k (by omega) ++
              [g2Toffoli ⟨n + 2 * h + k, by omega⟩ ⟨n + k + 2, by omega⟩ ⟨n + 2 * h + k + 1, by omega⟩
                (by intro heq; simp [Fin.ext_iff] at heq; omega)
                (by intro heq; simp [Fin.ext_iff] at heq)
                (by intro heq; simp [Fin.ext_iff] at heq; omega)] := by
          unfold svLadderUpPrefix
          rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.map_map, List.cons_append]; rfl
        rw [hsplit, List.reverse_append, List.reverse_singleton, List.map_append, List.flatMap_append,
            ih (by omega), List.range'_concat, List.reverse_append, List.reverse_singleton,
            List.flatMap_append]
        simp only [List.map_singleton, List.flatMap_singleton, zero_add, one_mul, g2Toffoli_mapWires_encode]
        rw [svCopyEmb_anc_val' n edges h hh R j _ (2 * h + k) (by omega) (by dsimp; omega),
            svCopyEmb_anc_val' n edges h hh R j _ (k + 2) (by omega) (by dsimp; omega),
            svCopyEmb_anc_val' n edges h hh R j _ (2 * h + k + 1) (by omega) (by dsimp; omega)]
        simp only [aBase, Nat.add_assoc, List.append_assoc]
    rw [hrev (2 * h - 2) le_rfl]
    simp only [List.append_assoc]

/-- Emit 3-gate `svCSwap ctrl a b` given `rBit = ctrl, rAddr = a, rVal = b`.
    Modifies only `[rTmp4, rTmp5]`. -/
def emitCSwapProg : RAMProg 40 :=
  seqList [emitGate2Prog 1 rVal rAddr, emitGate3Prog 2 rBit rAddr rVal, emitGate2Prog 1 rVal rAddr]

lemma emitCSwapProg_hspec {N N' : ℕ} (e : Fin N ↪ Fin N') (ctrl a b : Fin N)
    (hca : ctrl ≠ a) (hcb : ctrl ≠ b) (hab : a ≠ b)
    {s : RAMState 40} {V M : ℕ} (hs : ValBounded s V M) (hV3 : 3 ≤ V)
    (hc : s.regs rBit = (e ctrl).val) (ha : s.regs rAddr = (e a).val) (hb : s.regs rVal = (e b).val) :
    HSpec emitCSwapProg s
      (fun s' => (∀ r, r ≠ rTmp4 → r ≠ rTmp5 → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧
        s'.out = s.out ++ ((svCSwap ctrl a b hca hcb hab).map (Instr.mapWires e)).flatMap Instr.encode)
      (21 * V + 80) V M := by
  unfold emitCSwapProg seqList
  refine HSpec.seq_bound (k1 := 6 * V + 25) (k2 := 15 * V + 55) (by omega)
    (emitGate2Prog_hspec (by decide) (by decide) (by decide) (by decide) hs (by omega) hV3) fun s1 h1 hb1 => ?_
  have hs1_c : s1.regs rBit = (e ctrl).val := by rw [h1.1 rBit (by decide) (by decide), hc]
  have hs1_a : s1.regs rAddr = (e a).val := by rw [h1.1 rAddr (by decide) (by decide), ha]
  have hs1_b : s1.regs rVal = (e b).val := by rw [h1.1 rVal (by decide) (by decide), hb]
  refine HSpec.seq_bound (k1 := 9 * V + 30) (k2 := 6 * V + 25) (by omega)
    (emitGate3Prog_hspec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hb1 (by omega) hV3) fun s2 h2 hb2 => ?_
  have hs2_a : s2.regs rAddr = (e a).val := by rw [h2.1 rAddr (by decide) (by decide), hs1_a]
  have hs2_b : s2.regs rVal = (e b).val := by rw [h2.1 rVal (by decide) (by decide), hs1_b]
  refine (emitGate2Prog_hspec (by decide) (by decide) (by decide) (by decide) hb2 (by omega) hV3).weaken
    ?_ le_rfl le_rfl le_rfl
  intro s3 h3 _
  refine ⟨fun r hr4 hr5 => (h3.1 r hr4 hr5).trans ((h2.1 r hr4 hr5).trans (h1.1 r hr4 hr5)),
    h3.2.1.trans (h2.2.1.trans h1.2.1), h3.2.2.1.trans (h2.2.2.1.trans h1.2.2.1), ?_⟩
  rw [h3.2.2.2, h2.2.2.2, h1.2.2.2, hs2_a, hs2_b, hs1_c, hs1_a, hs1_b, ha, hb]
  simp only [svCSwap, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    g2CNOT_mapWires_encode, g2Toffoli_mapWires_encode, List.append_assoc]

/-- Emit the two CSWAPs for edge `(rU, rV)` in copy `j`.
    Modifies only `[rBit, rAddr, rVal, rTmp1, rTmp4, rTmp5]`. -/
def emitEdgeCSwapsProg : RAMProg 40 :=
  seqList [
    .setConst rTmp1 4,
    .mul rTmp1 rH rTmp1,
    .add rBSign' rTmp1 rVal,
    .setConst rTmp1 2,
    .sub rVal rTmp1 rBit,
    .setConst rTmp1 1,
    .sub rVal rTmp1 rVal,
    .add rASign' rU rAddr,
    emitCSwapProg,
    .setConst rTmp1 1,
    .add rVal rTmp1 rVal,
    .add rASign' rV rAddr,
    emitCSwapProg
  ]

private lemma emitEdgeCSwapsProg_hspec {n h R : ℕ} {edges : List (Fin n × Fin n)} (hh : 1 ≤ h)
    (j : Fin R) (u v : Fin n) {s : RAMState 40} {V M : ℕ} (hs : ValBounded s V M)
    (hV3 : 3 ≤ V) (hVa : R * n + j.val * (4 * h + 3) + (4 * h + 3) ≤ V)
    (hH : s.regs rH = h) (hpBase : s.regs rASign' = j.val * n)
    (haBase : s.regs rBSign' = R * n + j.val * (4 * h + 3))
    (hU : s.regs rU = u.val) (hV : s.regs rV = v.val) :
    let V0 := singletVerifierG2 n edges h hh
    HSpec emitEdgeCSwapsProg s
      (fun s' =>
        (∀ r, r ∉ ([rBit, rAddr, rVal, rTmp1, rTmp4, rTmp5] : List Reg) → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧
        s'.out = s.out ++
          ((svCSwap (svCtrl n h hh) (svProof n h u) (svS0 n h hh)
              (by intro heq; have := congrArg Fin.val heq; dsimp [svCtrl, svProof] at this; omega)
              (by intro heq; have := congrArg Fin.val heq; dsimp [svCtrl, svS0] at this; omega)
              (by intro heq; have := congrArg Fin.val heq; dsimp [svProof, svS0] at this; omega) ++
            svCSwap (svCtrl n h hh) (svProof n h v) (svS1 n h)
              (by intro heq; have := congrArg Fin.val heq; dsimp [svCtrl, svProof] at this; omega)
              (by intro heq; have := congrArg Fin.val heq; dsimp [svCtrl, svS1] at this; omega)
              (by intro heq; have := congrArg Fin.val heq; dsimp [svProof, svS1] at this; omega)).map
            (Instr.mapWires (majCopyEmb V0 R j))).flatMap Instr.encode)
      (42 * V + 175) V M := by
  dsimp only
  set V0 := singletVerifierG2 n edges h hh
  set pBase := j.val * n
  set aBase := R * n + j.val * (4 * h + 3)
  have hpu_le : pBase + u.val ≤ V := by
    have hjn : (j.val + 1) * n ≤ R * n := Nat.mul_le_mul_right n (by omega)
    have : j.val * n + u.val < (j.val + 1) * n := by have := u.isLt; nlinarith
    omega
  have hpv_le : pBase + v.val ≤ V := by
    have hjn : (j.val + 1) * n ≤ R * n := Nat.mul_le_mul_right n (by omega)
    have : j.val * n + v.val < (j.val + 1) * n := by have := v.isLt; nlinarith
    omega
  have hw_ctrl : (svCopyEmb n edges h hh R j (svCtrl n h hh)).val = aBase + 4 * h - 2 := by
    rw [svCopyEmb_anc_val' n edges h hh R j _ (4 * h - 2) (by omega) (by dsimp [svCtrl]; omega)]
    dsimp [aBase]; omega
  have hw_s0 : (svCopyEmb n edges h hh R j (svS0 n h hh)).val = aBase + 4 * h - 1 := by
    rw [svCopyEmb_anc_val' n edges h hh R j _ (4 * h - 1) (by omega) (by dsimp [svS0]; omega)]
    dsimp [aBase]; omega
  have hw_s1 : (svCopyEmb n edges h hh R j (svS1 n h)).val = aBase + 4 * h :=
    svCopyEmb_anc_val' n edges h hh R j _ (4 * h) (by omega) rfl
  have hw_u : (svCopyEmb n edges h hh R j (svProof n h u)).val = pBase + u.val :=
    svCopyEmb_proof_val n edges h hh R j u.val u.isLt (by omega)
  have hw_v : (svCopyEmb n edges h hh R j (svProof n h v)).val = pBase + v.val :=
    svCopyEmb_proof_val n edges h hh R j v.val v.isLt (by omega)
  unfold emitEdgeCSwapsProg seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := 42 * V + 174) (by omega) (HSpec.setConst hs (by omega)) fun s1 h1 hb1 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 42 * V + 173) (by omega)
    (HSpec.mul hb1 (by subst h1; simp [hH]; omega)) fun s2 h2 hb2 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 42 * V + 172) (by omega)
    (HSpec.add hb2 (by subst h2; subst h1; simp [haBase, hH]; omega)) fun s3 h3 hb3 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 42 * V + 171) (by omega) (HSpec.setConst hb3 (by omega)) fun s4 h4 hb4 => ?_
  have hs04 : OnlyRegs s s4 [rVal, rTmp1] := by
    subst h4; subst h3; subst h2; subst h1
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2]
  have hs4_val : s4.regs rVal = aBase + 4 * h := by
    subst h4; subst h3; subst h2; subst h1; simp [haBase, hH]
  have hs4_t1 : s4.regs rTmp1 = 2 := by subst h4; simp
  refine HSpec.seq_bound (k1 := 1) (k2 := 42 * V + 170) (by omega) (HSpec.sub hb4) fun s5 h5 hb5 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 42 * V + 169) (by omega) (HSpec.setConst hb5 (by omega)) fun s6 h6 hb6 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 42 * V + 168) (by omega) (HSpec.sub hb6) fun s7 h7 hb7 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 42 * V + 167) (by omega)
    (HSpec.add hb7 (by
      subst h7; subst h6; subst h5
      simp [hs04.1 rASign' (by decide), hs04.1 rU (by decide), hpBase, hU]; exact hpu_le)) fun s8 h8 hb8 => ?_
  have hs48 : OnlyRegs s4 s8 [rBit, rAddr, rVal, rTmp1] := by
    subst h8; subst h7; subst h6; subst h5
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  have hs8_bit : s8.regs rBit = (svCopyEmb n edges h hh R j (svCtrl n h hh)).val := by
    rw [hw_ctrl]; subst h8; subst h7; subst h6; subst h5; simp [hs4_val, hs4_t1]
  have hs8_val : s8.regs rVal = (svCopyEmb n edges h hh R j (svS0 n h hh)).val := by
    rw [hw_s0]; subst h8; subst h7; subst h6; subst h5; simp [hs4_val]
  have hs8_addr : s8.regs rAddr = (svCopyEmb n edges h hh R j (svProof n h u)).val := by
    rw [hw_u]; subst h8; subst h7; subst h6; subst h5
    simp [hs04.1 rASign' (by decide), hs04.1 rU (by decide), hpBase, hU]
  refine HSpec.seq_bound (k1 := 21 * V + 80) (k2 := 21 * V + 87) (by omega)
    (emitCSwapProg_hspec (svCopyEmb n edges h hh R j) (svCtrl n h hh) (svProof n h u) (svS0 n h hh)
      (by intro heq; have := congrArg Fin.val heq; dsimp [svCtrl, svProof] at this; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp [svCtrl, svS0] at this; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp [svProof, svS0] at this; omega)
      hb8 hV3 hs8_bit hs8_addr hs8_val) fun s9 h9 hb9 => ?_
  have hs9_bit : s9.regs rBit = (svCopyEmb n edges h hh R j (svCtrl n h hh)).val := by
    rw [h9.1 rBit (by decide) (by decide), hs8_bit]
  have hs9_val : s9.regs rVal = aBase + 4 * h - 1 := by
    rw [h9.1 rVal (by decide) (by decide), hs8_val, hw_s0]
  have hs9_pB : s9.regs rASign' = pBase := by
    rw [h9.1 rASign' (by decide) (by decide), hs48.1 rASign' (by decide), hs04.1 rASign' (by decide), hpBase]
  have hs9_V : s9.regs rV = v.val := by
    rw [h9.1 rV (by decide) (by decide), hs48.1 rV (by decide), hs04.1 rV (by decide), hV]
  refine HSpec.seq_bound (k1 := 1) (k2 := 21 * V + 86) (by omega) (HSpec.setConst hb9 (by omega)) fun s10 h10 hb10 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 21 * V + 85) (by omega)
    (HSpec.add hb10 (by subst h10; simp [hs9_val]; omega)) fun s11 h11 hb11 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 21 * V + 84) (by omega)
    (HSpec.add hb11 (by subst h11; subst h10; simp [hs9_pB, hs9_V]; exact hpv_le)) fun s12 h12 hb12 => ?_
  have hs912 : OnlyRegs s9 s12 [rAddr, rVal, rTmp1] := by
    subst h12; subst h11; subst h10
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
  have hs12_bit : s12.regs rBit = (svCopyEmb n edges h hh R j (svCtrl n h hh)).val := by
    rw [hs912.1 rBit (by decide), hs9_bit]
  have hs12_val : s12.regs rVal = (svCopyEmb n edges h hh R j (svS1 n h)).val := by
    rw [hw_s1]; subst h12; subst h11; subst h10; simp [hs9_val]; omega
  have hs12_addr : s12.regs rAddr = (svCopyEmb n edges h hh R j (svProof n h v)).val := by
    rw [hw_v]; subst h12; subst h11; subst h10; simp [hs9_pB, hs9_V]
  refine (emitCSwapProg_hspec (svCopyEmb n edges h hh R j) (svCtrl n h hh) (svProof n h v) (svS1 n h)
      (by intro heq; have := congrArg Fin.val heq; dsimp [svCtrl, svProof] at this; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp [svCtrl, svS1] at this; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp [svProof, svS1] at this; omega)
      hb12 hV3 hs12_bit hs12_addr hs12_val).weaken ?_ (by omega) le_rfl le_rfl
  intro sf hf _
  refine ⟨fun r hr => ?_,
    hf.2.1.trans (hs912.2.1.trans (h9.2.1.trans (hs48.2.1.trans hs04.2.1))),
    hf.2.2.1.trans (hs912.2.2.1.trans (h9.2.2.1.trans (hs48.2.2.1.trans hs04.2.2.1))), ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rcases hr with ⟨hB', hA', hV', h1', h4', h5'⟩
    rw [hf.1 r h4' h5', hs912.1 r (by simp [hA', hV', h1']), h9.1 r h4' h5',
      hs48.1 r (by simp [hB', hA', hV', h1']), hs04.1 r (by simp [hV', h1'])]
  · rw [hf.2.2.2, hs912.2.2.2, h9.2.2.2, hs48.2.2.2, hs04.2.2.2]
    let g1 := svCSwap (svCtrl n h hh) (svProof n h u) (svS0 n h hh)
      (by intro heq; have := congrArg Fin.val heq; dsimp [svCtrl, svProof] at this; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp [svCtrl, svS0] at this; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp [svProof, svS0] at this; omega)
    let g2 := svCSwap (svCtrl n h hh) (svProof n h v) (svS1 n h)
      (by intro heq; have := congrArg Fin.val heq; dsimp [svCtrl, svProof] at this; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp [svCtrl, svS1] at this; omega)
      (by intro heq; have := congrArg Fin.val heq; dsimp [svProof, svS1] at this; omega)
    change s.out ++ (g1.map (Instr.mapWires (svCopyEmb n edges h hh R j))).flatMap Instr.encode ++
        (g2.map (Instr.mapWires (svCopyEmb n edges h hh R j))).flatMap Instr.encode =
      s.out ++ ((g1 ++ g2).map (Instr.mapWires (svCopyEmb n edges h hh R j))).flatMap Instr.encode
    simp only [List.map_append, List.flatMap_append, List.append_assoc]

/-- Emit Stage 2 of copy `j`: all `m` edge routing gadgets loaded from `mem[2*n .. 2*n + 2*m - 1]`. -/
def emitV0Step2Prog : RAMProg 40 :=
  seqList [
    .setConst rEdge 0,
    .lt rEdge rE rTmp2,
    .whileNz rTmp2 (seqList [
      .add rN rN rTmp1,
      .add rEdge rEdge rAddr,
      .add rTmp1 rAddr rAddr,
      .loadArr rAddr rU,
      .setConst rTmp1 1,
      .add rAddr rTmp1 rAddr,
      .loadArr rAddr rV,
      emitFlipZeroBitsProg,
      emitLadderUpProg,
      emitEdgeCSwapsProg,
      emitLadderDownProg,
      emitFlipZeroBitsProg,
      .setConst rTmp1 1,
      .add rEdge rTmp1 rEdge,
      .lt rEdge rE rTmp2
    ])
  ]

private lemma emitV0Step2Loop_hspec {sites : List (ℕ × ℕ)} {h R : ℕ} (hh : 1 ≤ h) (j : Fin R)
    {V M : ℕ} (hV3 : 3 ≤ V)
    (hVa : R * sites.length + j.val * (4 * h + 3) + (4 * h + 3) ≤ V)
    (hVm : 2 * sites.length + 2 * (rawEdges sites).length + 2 ≤ V) :
    let edges := rawEdgeFins sites
    let V0 := singletVerifierG2 sites.length edges h hh
    ∀ (rem eIdx : ℕ) (s : RAMState 40),
      ValBounded s V M →
      eIdx + rem = edges.length →
      s.regs rN = sites.length → s.regs rE = edges.length → s.regs rH = h →
      s.regs rASign' = j.val * sites.length →
      s.regs rBSign' = R * sites.length + j.val * (4 * h + 3) →
      s.regs rEdge = eIdx → s.regs rTmp2 = (if eIdx < edges.length then 1 else 0) →
      MemStoresEdges s.mem sites.length (rawEdges sites) →
      HSpec (.whileNz rTmp2 (seqList [
        .add rN rN rTmp1, .add rEdge rEdge rAddr, .add rTmp1 rAddr rAddr,
        .loadArr rAddr rU, .setConst rTmp1 1, .add rAddr rTmp1 rAddr, .loadArr rAddr rV,
        emitFlipZeroBitsProg, emitLadderUpProg, emitEdgeCSwapsProg, emitLadderDownProg, emitFlipZeroBitsProg,
        .setConst rTmp1 1, .add rEdge rTmp1 rEdge, .lt rEdge rE rTmp2])) s
        (fun s' =>
          (∀ r, r ∈ ([rN, rE, rH, rR, rThr, rAnc0, rCopy, rASign', rBSign'] : List Reg) → s'.regs r = s.regs r) ∧
          s'.mem = s.mem ∧ s'.inp = s.inp ∧
          s'.out = s.out ++ ((svStep2From sites.length h hh eIdx (edges.drop eIdx)).map
            (Instr.mapWires (majCopyEmb V0 R j))).flatMap Instr.encode)
        (rem * ((48 * h + 42) * V + 290 * h + 300) + 1) V M := by
  dsimp only
  set n := sites.length
  set edges := rawEdgeFins sites
  set V0 := singletVerifierG2 n edges h hh
  set pBase := j.val * n
  set aBase := R * n + j.val * (4 * h + 3)
  have hlen_eq : edges.length = (rawEdges sites).length := rawEdgeFins_length sites
  intro rem
  induction rem with
  | zero =>
    intro eIdx s hs he _ _ _ _ _ _ hT2 _
    have hT2_0 : s.regs rTmp2 = 0 := by rw [hT2]; simp [show ¬ eIdx < edges.length by omega]
    refine (HSpec.whileNz_false rTmp2 _ hs hT2_0).weaken ?_ (by omega) le_rfl le_rfl
    intro s' h' _; rw [h']
    have hdrop : edges.drop eIdx = [] := List.drop_eq_nil_iff.mpr (by omega)
    refine ⟨fun _ _ => rfl, rfl, rfl, ?_⟩
    rw [hdrop]; change s.out = s.out ++ []; simp
  | succ rem ih =>
    intro eIdx s hs he hN hE hH hpB haB hEdge hT2 hmem
    have helt : eIdx < edges.length := by omega
    have helt' : eIdx < (rawEdges sites).length := by omega
    have hT2_1 : s.regs rTmp2 = 1 := by rw [hT2]; simp [helt]
    let e := edges[eIdx]'helt
    have he_eq : (rawEdges sites)[eIdx]'helt' = (e.1.val, e.2.val) := by
      have hget : ∀ (l : List (ℕ × ℕ)) (i : ℕ) (hi : i < (rawEdgeFins l).length),
          ((rawEdgeFins l)[i]'hi).1.val = ((rawEdges l)[i]'(by rwa [rawEdgeFins_length] at hi)).1 ∧
          ((rawEdgeFins l)[i]'hi).2.val = ((rawEdges l)[i]'(by rwa [rawEdgeFins_length] at hi)).2 := by
        intro l i hi
        unfold rawEdgeFins at hi ⊢
        simp
      have hg := hget sites eIdx helt
      exact Prod.ext hg.1.symm hg.2.symm
    have hmem_e := hmem eIdx helt'
    rw [he_eq] at hmem_e
    have hstep_cost :
        7 + (2 * h * (3 * V + 31) + 5) + (2 * h * (9 * V + 42) + 45) + (42 * V + 175) +
          (2 * h * (9 * V + 41) + 45) + (2 * h * (3 * V + 31) + 5) + 3 ≤
          (48 * h + 42) * V + 290 * h + 290 := by nlinarith
    have hbody : HSpec (seqList [
        .add rN rN rTmp1, .add rEdge rEdge rAddr, .add rTmp1 rAddr rAddr,
        .loadArr rAddr rU, .setConst rTmp1 1, .add rAddr rTmp1 rAddr, .loadArr rAddr rV,
        emitFlipZeroBitsProg, emitLadderUpProg, emitEdgeCSwapsProg, emitLadderDownProg, emitFlipZeroBitsProg,
        .setConst rTmp1 1, .add rEdge rTmp1 rEdge, .lt rEdge rE rTmp2]) s
        (fun s' =>
          (∀ r, r ∈ ([rN, rE, rH, rR, rThr, rAnc0, rCopy, rASign', rBSign'] : List Reg) → s'.regs r = s.regs r) ∧
          s'.mem = s.mem ∧ s'.inp = s.inp ∧
          s'.regs rEdge = eIdx + 1 ∧ s'.regs rTmp2 = (if eIdx + 1 < edges.length then 1 else 0) ∧
          s'.out = s.out ++ ((svEdgeGadget n h hh eIdx e.1 e.2).map
            (Instr.mapWires (svCopyEmb n edges h hh R j))).flatMap Instr.encode)
        ((48 * h + 42) * V + 290 * h + 290) V M := by
      unfold seqList
      -- Load (rU, rV) from mem
      refine HSpec.seq_bound (k1 := 1) (k2 := (48 * h + 42) * V + 290 * h + 289) (by omega)
        (HSpec.add hs (by rw [hN]; omega)) fun s1 h1 hb1 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := (48 * h + 42) * V + 290 * h + 288) (by omega)
        (HSpec.add hb1 (by subst h1; simp [hEdge]; omega)) fun s2 h2 hb2 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := (48 * h + 42) * V + 290 * h + 287) (by omega)
        (HSpec.add hb2 (by subst h2; subst h1; simp [hN, hEdge]; omega)) fun s3 h3 hb3 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := (48 * h + 42) * V + 290 * h + 286) (by omega)
        (HSpec.loadArr hb3) fun s4 h4 hb4 => ?_
      have hs04 : OnlyRegs s s4 [rU, rAddr, rTmp1] := by
        subst h4; subst h3; subst h2; subst h1
        refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
      have hs4_addr : s4.regs rAddr = 2 * n + 2 * eIdx := by
        subst h4; subst h3; subst h2; subst h1; simp [hN, hEdge, two_mul, n]
      have hs4_U : s4.regs rU = e.1.val := by
        subst h4; subst h3; subst h2; subst h1
        simp only [RAMState.setReg, Function.update_self,
          Function.update_of_ne (show rN ≠ rTmp1 by decide), Function.update_of_ne (show rEdge ≠ rTmp1 by decide),
          Function.update_of_ne (show rTmp1 ≠ rAddr by decide), hN, hEdge]
        simpa [two_mul] using hmem_e.1
      refine HSpec.seq_bound (k1 := 1) (k2 := (48 * h + 42) * V + 290 * h + 285) (by omega)
        (HSpec.setConst hb4 (by omega)) fun s5 h5 hb5 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := (48 * h + 42) * V + 290 * h + 284) (by omega)
        (HSpec.add hb5 (by subst h5; simp [hs4_addr]; omega)) fun s6 h6 hb6 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := (48 * h + 42) * V + 290 * h + 283) (by omega)
        (HSpec.loadArr hb6) fun s7 h7 hb7 => ?_
      have hs47 : OnlyRegs s4 s7 [rV, rAddr, rTmp1] := by
        subst h7; subst h6; subst h5
        refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
      have hs7_U : s7.regs rU = e.1.val := by rw [hs47.1 rU (by decide), hs4_U]
      have hs7_V : s7.regs rV = e.2.val := by
        subst h7; subst h6; subst h5; simp only [RAMState.setReg, Function.update_self,
          Function.update_of_ne (show rAddr ≠ rTmp1 by decide), hs4_addr, hs04.2.1]
        exact hmem_e.2
      have hs7_H : s7.regs rH = h := by rw [hs47.1 rH (by decide), hs04.1 rH (by decide), hH]
      have hs7_aB : s7.regs rBSign' = aBase := by rw [hs47.1 rBSign' (by decide), hs04.1 rBSign' (by decide), haB]
      have hs7_pB : s7.regs rASign' = pBase := by rw [hs47.1 rASign' (by decide), hs04.1 rASign' (by decide), hpB]
      have hs7_Edge : s7.regs rEdge = eIdx := by rw [hs47.1 rEdge (by decide), hs04.1 rEdge (by decide), hEdge]
      have hs7_E : s7.regs rE = edges.length := by rw [hs47.1 rE (by decide), hs04.1 rE (by decide), hE]
      -- 1. emitFlipZeroBitsProg
      refine HSpec.seq_bound (k1 := 2 * h * (3 * V + 31) + 5)
        (k2 := (2 * h * (9 * V + 42) + 45) + (42 * V + 175) + (2 * h * (9 * V + 41) + 45) +
          (2 * h * (3 * V + 31) + 5) + 3) (by omega)
        (emitFlipZeroBitsProg_hspec (edges := edges) hh j hb7 hV3 hVa hs7_H hs7_aB hs7_Edge) fun s8 h8 hb8 => ?_
      -- 2. emitLadderUpProg
      refine HSpec.seq_bound (k1 := 2 * h * (9 * V + 42) + 45)
        (k2 := (42 * V + 175) + (2 * h * (9 * V + 41) + 45) + (2 * h * (3 * V + 31) + 5) + 3) (by omega)
        (emitLadderUpProg_hspec (edges := edges) hh j hb8 hV3 hVa
          (by rw [h8.1 rH (by decide), hs7_H]) (by rw [h8.1 rBSign' (by decide), hs7_aB])) fun s9 h9 hb9 => ?_
      -- 3. emitEdgeCSwapsProg
      refine HSpec.seq_bound (k1 := 42 * V + 175)
        (k2 := (2 * h * (9 * V + 41) + 45) + (2 * h * (3 * V + 31) + 5) + 3) (by omega)
        (emitEdgeCSwapsProg_hspec (edges := edges) hh j e.1 e.2 hb9 hV3 hVa
          (by rw [h9.1 rH (by decide), h8.1 rH (by decide), hs7_H])
          (by rw [h9.1 rASign' (by decide), h8.1 rASign' (by decide), hs7_pB])
          (by rw [h9.1 rBSign' (by decide), h8.1 rBSign' (by decide), hs7_aB])
          (by rw [h9.1 rU (by decide), h8.1 rU (by decide), hs7_U])
          (by rw [h9.1 rV (by decide), h8.1 rV (by decide), hs7_V])) fun s10 h10 hb10 => ?_
      -- 4. emitLadderDownProg
      refine HSpec.seq_bound (k1 := 2 * h * (9 * V + 41) + 45)
        (k2 := (2 * h * (3 * V + 31) + 5) + 3) (by omega)
        (emitLadderDownProg_hspec (edges := edges) hh j hb10 hV3 hVa
          (by rw [h10.1 rH (by decide), h9.1 rH (by decide), h8.1 rH (by decide), hs7_H])
          (by rw [h10.1 rBSign' (by decide), h9.1 rBSign' (by decide), h8.1 rBSign' (by decide), hs7_aB]))
        fun s11 h11 hb11 => ?_
      -- 5. emitFlipZeroBitsProg
      refine HSpec.seq_bound (k1 := 2 * h * (3 * V + 31) + 5) (k2 := 3) (by omega)
        (emitFlipZeroBitsProg_hspec (edges := edges) hh j hb11 hV3 hVa
          (by rw [h11.1 rH (by decide), h10.1 rH (by decide), h9.1 rH (by decide), h8.1 rH (by decide), hs7_H])
          (by rw [h11.1 rBSign' (by decide), h10.1 rBSign' (by decide), h9.1 rBSign' (by decide), h8.1 rBSign' (by decide), hs7_aB])
          (by rw [h11.1 rEdge (by decide), h10.1 rEdge (by decide), h9.1 rEdge (by decide), h8.1 rEdge (by decide), hs7_Edge]))
        fun s12 h12 hb12 => ?_
      have hs12_Edge : s12.regs rEdge = eIdx := by
        rw [h12.1 rEdge (by decide), h11.1 rEdge (by decide), h10.1 rEdge (by decide),
            h9.1 rEdge (by decide), h8.1 rEdge (by decide), hs7_Edge]
      have hs12_E : s12.regs rE = edges.length := by
        rw [h12.1 rE (by decide), h11.1 rE (by decide), h10.1 rE (by decide),
            h9.1 rE (by decide), h8.1 rE (by decide), hs7_E]
      -- Increment rEdge and check rEdge < rE
      refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega) (HSpec.setConst hb12 (by omega)) fun s13 h13 hb13 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
        (HSpec.add hb13 (by subst h13; simp [hs12_Edge]; omega)) fun s14 h14 hb14 => ?_
      refine (HSpec.lt hb14 (by omega)).weaken ?_ le_rfl le_rfl le_rfl
      intro s15 h15 _
      have hs1215 : OnlyRegs s12 s15 [rEdge, rTmp1, rTmp2] := by
        subst h15; subst h14; subst h13
        refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
      refine ⟨fun r hr => ?_,
        hs1215.2.1.trans (h12.2.1.trans (h11.2.1.trans (h10.2.1.trans (h9.2.1.trans (h8.2.1.trans (hs47.2.1.trans hs04.2.1)))))),
        hs1215.2.2.1.trans (h12.2.2.1.trans (h11.2.2.1.trans (h10.2.2.1.trans (h9.2.2.1.trans (h8.2.2.1.trans (hs47.2.2.1.trans hs04.2.2.1)))))),
        by subst h15; subst h14; subst h13; simp [hs12_Edge],
        by subst h15; subst h14; subst h13; simp [hs12_Edge, hs12_E], ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          rw [hs1215.1 _ (by decide), h12.1 _ (by decide), h11.1 _ (by decide), h10.1 _ (by decide),
              h9.1 _ (by decide), h8.1 _ (by decide), hs47.1 _ (by decide), hs04.1 _ (by decide)]
      · have hout_chain :
            s15.out =
              s.out ++
                ((svFlipZeroBits n h eIdx).map (@Instr.mapWires gatesG2 _ _ (svCopyEmb n edges h hh R j))).flatMap Instr.encode ++
                ((svLadderUp n h hh).map (@Instr.mapWires gatesG2 _ _ (svCopyEmb n edges h hh R j))).flatMap Instr.encode ++
                (((svCSwap (svCtrl n h hh) (svProof n h e.1) (svS0 n h hh)
                    (by intro heq; have := congrArg Fin.val heq; dsimp [svCtrl, svProof] at this; omega)
                    (by intro heq; have := congrArg Fin.val heq; dsimp [svCtrl, svS0] at this; omega)
                    (by intro heq; have := congrArg Fin.val heq; dsimp [svProof, svS0] at this; omega) ++
                  svCSwap (svCtrl n h hh) (svProof n h e.2) (svS1 n h)
                    (by intro heq; have := congrArg Fin.val heq; dsimp [svCtrl, svProof] at this; omega)
                    (by intro heq; have := congrArg Fin.val heq; dsimp [svCtrl, svS1] at this; omega)
                    (by intro heq; have := congrArg Fin.val heq; dsimp [svProof, svS1] at this; omega)).map
                  (@Instr.mapWires gatesG2 _ _ (svCopyEmb n edges h hh R j))).flatMap Instr.encode) ++
                (((svLadderUp n h hh).reverse.map (@Instr.mapWires gatesG2 _ _ (svCopyEmb n edges h hh R j))).flatMap Instr.encode) ++
                ((svFlipZeroBits n h eIdx).map (@Instr.mapWires gatesG2 _ _ (svCopyEmb n edges h hh R j))).flatMap Instr.encode :=
          hs1215.2.2.2.trans <|
            h12.2.2.2.trans <| congrArg (· ++ _) <|
              h11.2.2.2.trans <| congrArg (· ++ _) <|
                h10.2.2.2.trans <| congrArg (· ++ _) <|
                  h9.2.2.2.trans <| congrArg (· ++ _) <|
                    h8.2.2.2.trans <| congrArg (· ++ _) <|
                      hs47.2.2.2.trans hs04.2.2.2
        rw [hout_chain]
        unfold svEdgeGadget
        simp only [List.map_append, List.flatMap_append, List.append_assoc]
    refine (HSpec.whileNz_true (k2 := rem * ((48 * h + 42) * V + 290 * h + 300) + 1) (hc := by omega)
      hbody fun s' h' hb' => ?_).weaken (fun _ h _ => h) (by nlinarith) le_rfl le_rfl
    refine (ih (eIdx + 1) s' hb' (by omega)
      (by rw [h'.1 rN (by simp), hN]) (by rw [h'.1 rE (by simp), hE]) (by rw [h'.1 rH (by simp), hH])
      (by rw [h'.1 rASign' (by simp), hpB]) (by rw [h'.1 rBSign' (by simp), haB])
      h'.2.2.2.1 h'.2.2.2.2.1 (by rw [h'.2.1]; exact hmem)).weaken ?_ le_rfl le_rfl le_rfl
    intro sf hf _
    refine ⟨fun r hr => (hf.1 r hr).trans (h'.1 r hr),
      hf.2.1.trans h'.2.1, hf.2.2.1.trans h'.2.2.1, ?_⟩
    rw [hf.2.2.2, h'.2.2.2.2.2]
    let f := @Instr.mapWires gatesG2 _ _ (svCopyEmb n edges h hh R j)
    change s.out ++ ((svEdgeGadget n h hh eIdx e.1 e.2).map f).flatMap Instr.encode ++
        ((svStep2From n h hh (eIdx + 1) (edges.drop (eIdx + 1))).map f).flatMap Instr.encode =
      s.out ++ ((svStep2From n h hh eIdx (edges.drop eIdx)).map f).flatMap Instr.encode
    rw [List.drop_eq_getElem_cons helt]
    simp only [svStep2From, e, List.map_append, List.flatMap_append, List.append_assoc]

lemma emitV0Step2Prog_hspec {sites : List (ℕ × ℕ)} {h R : ℕ} (hh : 1 ≤ h) (j : Fin R)
    {s : RAMState 40} {V M : ℕ} (hs : ValBounded s V M) (hV3 : 3 ≤ V)
    (hVa : R * sites.length + j.val * (4 * h + 3) + (4 * h + 3) ≤ V)
    (hVm : 2 * sites.length + 2 * (rawEdges sites).length + 2 ≤ V)
    (hN : s.regs rN = sites.length) (hE : s.regs rE = (rawEdgeFins sites).length) (hH : s.regs rH = h)
    (hpB : s.regs rASign' = j.val * sites.length)
    (haB : s.regs rBSign' = R * sites.length + j.val * (4 * h + 3))
    (hmem : MemStoresEdges s.mem sites.length (rawEdges sites)) :
    let edges := rawEdgeFins sites
    let V0 := singletVerifierG2 sites.length edges h hh
    HSpec emitV0Step2Prog s
      (fun s' =>
        (∀ r, r ∈ ([rN, rE, rH, rR, rThr, rAnc0, rCopy, rASign', rBSign'] : List Reg) → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧
        s'.out = s.out ++ ((svStep2 sites.length h hh edges).map
          (Instr.mapWires (majCopyEmb V0 R j))).flatMap Instr.encode)
      ((rawEdgeFins sites).length * ((48 * h + 42) * V + 290 * h + 300) + 3) V M := by
  dsimp only
  unfold emitV0Step2Prog seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := (rawEdgeFins sites).length * ((48 * h + 42) * V + 290 * h + 300) + 2)
    (by omega) (HSpec.setConst hs (Nat.zero_le V)) fun s1 h1 hb1 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := (rawEdgeFins sites).length * ((48 * h + 42) * V + 290 * h + 300) + 1)
    (by omega) (HSpec.lt hb1 (by omega)) fun s2 h2 hb2 => ?_
  have hs02 : OnlyRegs s s2 [rEdge, rTmp2] := by
    subst h2; subst h1
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2]
  refine (emitV0Step2Loop_hspec (sites := sites) hh j hV3 hVa hVm (rawEdgeFins sites).length 0 s2 hb2 (by omega)
    (by rw [hs02.1 rN (by decide), hN]) (by rw [hs02.1 rE (by decide), hE]) (by rw [hs02.1 rH (by decide), hH])
    (by rw [hs02.1 rASign' (by decide), hpB]) (by rw [hs02.1 rBSign' (by decide), haB])
    (by subst h2; subst h1; simp) (by subst h2; subst h1; simp [hE])
    (by rw [hs02.2.1]; exact hmem)).weaken ?_ le_rfl le_rfl le_rfl
  intro sf hf _
  refine ⟨fun r hr => ?_, hf.2.1.trans hs02.2.1, hf.2.2.1.trans hs02.2.2.1, ?_⟩
  · rw [hf.1 r hr]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact hs02.1 _ (by decide)
  · simpa [svStep2, hs02.2.2.2] using hf.2.2.2

/-- Emit Stage 3 of copy `j`: `g2CNOT s0 s1`, `g2HH s0 dummy`, `g2Toffoli s0 s1 out`.
    Modifies only `[rBit, rAddr, rVal, rTmp1, rTmp4, rTmp5]`. -/
def emitV0Step3Prog : RAMProg 40 :=
  seqList [
    .setConst rTmp1 4,
    .mul rTmp1 rH rTmp1,
    .add rBSign' rTmp1 rAddr,
    .setConst rTmp1 1,
    .sub rAddr rTmp1 rBit,
    .add rAddr rTmp1 rVal,
    emitGate2Prog 1 rBit rAddr,
    emitGate2Prog 3 rBit rVal,
    .setConst rTmp1 1,
    .add rVal rTmp1 rVal,
    emitGate3Prog 2 rBit rAddr rVal
  ]

lemma emitV0Step3Prog_hspec {n h R : ℕ} {edges : List (Fin n × Fin n)} (hh : 1 ≤ h)
    (j : Fin R) {s : RAMState 40} {V M : ℕ} (hs : ValBounded s V M) (hV3 : 3 ≤ V)
    (hVa : R * n + j.val * (4 * h + 3) + (4 * h + 3) ≤ V)
    (hH : s.regs rH = h) (haB : s.regs rBSign' = R * n + j.val * (4 * h + 3)) :
    let V0 := singletVerifierG2 n edges h hh
    HSpec emitV0Step3Prog s
      (fun s' =>
        (∀ r, r ∉ ([rBit, rAddr, rVal, rTmp1, rTmp4, rTmp5] : List Reg) → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧
        s'.out = s.out ++ ((svStep3 n h hh).map (Instr.mapWires (majCopyEmb V0 R j))).flatMap Instr.encode)
      (21 * V + 90) V M := by
  dsimp only
  set V0 := singletVerifierG2 n edges h hh
  set aBase := R * n + j.val * (4 * h + 3)
  have hw_s0 : (svCopyEmb n edges h hh R j (svS0 n h hh)).val = aBase + 4 * h - 1 := by
    rw [svCopyEmb_anc_val' n edges h hh R j _ (4 * h - 1) (by omega) (by dsimp [svS0]; omega)]
    dsimp [aBase]; omega
  have hw_s1 : (svCopyEmb n edges h hh R j (svS1 n h)).val = aBase + 4 * h :=
    svCopyEmb_anc_val' n edges h hh R j _ (4 * h) (by omega) rfl
  have hw_dm : (svCopyEmb n edges h hh R j (svDummy n h)).val = aBase + 4 * h + 1 := by
    rw [svCopyEmb_anc_val' n edges h hh R j _ (4 * h + 1) (by omega) (by dsimp [svDummy]; omega)]
    dsimp [aBase]; omega
  have hw_out : (svCopyEmb n edges h hh R j (svOut n h)).val = aBase + 4 * h + 2 := by
    rw [svCopyEmb_anc_val' n edges h hh R j _ (4 * h + 2) (by omega) (by dsimp [svOut]; omega)]
    dsimp [aBase]; omega
  unfold emitV0Step3Prog seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := 21 * V + 89) (by omega) (HSpec.setConst hs (by omega)) fun s1 h1 hb1 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 21 * V + 88) (by omega)
    (HSpec.mul hb1 (by subst h1; simp [hH]; omega)) fun s2 h2 hb2 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 21 * V + 87) (by omega)
    (HSpec.add hb2 (by subst h2; subst h1; simp [haB, hH]; omega)) fun s3 h3 hb3 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 21 * V + 86) (by omega) (HSpec.setConst hb3 (by omega)) fun s4 h4 hb4 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 21 * V + 85) (by omega) (HSpec.sub hb4) fun s5 h5 hb5 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 21 * V + 84) (by omega)
    (HSpec.add hb5 (by subst h5; subst h4; subst h3; subst h2; subst h1; simp [haB, hH]; omega)) fun s6 h6 hb6 => ?_
  have hs06 : OnlyRegs s s6 [rBit, rAddr, rVal, rTmp1] := by
    subst h6; subst h5; subst h4; subst h3; subst h2; subst h1
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  have hs6_bit : s6.regs rBit = aBase + 4 * h - 1 := by
    subst h6; subst h5; subst h4; subst h3; subst h2; subst h1; simp [haB, hH]
  have hs6_addr : s6.regs rAddr = aBase + 4 * h := by
    subst h6; subst h5; subst h4; subst h3; subst h2; subst h1; simp [haB, hH]
  have hs6_val : s6.regs rVal = aBase + 4 * h + 1 := by
    subst h6; subst h5; subst h4; subst h3; subst h2; subst h1; simp [haB, hH]
  refine HSpec.seq_bound (k1 := 6 * V + 25) (k2 := 15 * V + 59) (by omega)
    (emitGate2Prog_hspec (by decide) (by decide) (by decide) (by decide) hb6 (by omega) hV3) fun s7 h7 hb7 => ?_
  have hs7_bit : s7.regs rBit = aBase + 4 * h - 1 := by rw [h7.1 rBit (by decide) (by decide), hs6_bit]
  have hs7_addr : s7.regs rAddr = aBase + 4 * h := by rw [h7.1 rAddr (by decide) (by decide), hs6_addr]
  have hs7_val : s7.regs rVal = aBase + 4 * h + 1 := by rw [h7.1 rVal (by decide) (by decide), hs6_val]
  refine HSpec.seq_bound (k1 := 6 * V + 25) (k2 := 9 * V + 34) (by omega)
    (emitGate2Prog_hspec (by decide) (by decide) (by decide) (by decide) hb7 le_rfl hV3) fun s8 h8 hb8 => ?_
  have hs8_bit : s8.regs rBit = aBase + 4 * h - 1 := by rw [h8.1 rBit (by decide) (by decide), hs7_bit]
  have hs8_addr : s8.regs rAddr = aBase + 4 * h := by rw [h8.1 rAddr (by decide) (by decide), hs7_addr]
  have hs8_val : s8.regs rVal = aBase + 4 * h + 1 := by rw [h8.1 rVal (by decide) (by decide), hs7_val]
  refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 33) (by omega) (HSpec.setConst hb8 (by omega)) fun s9 h9 hb9 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 9 * V + 32) (by omega)
    (HSpec.add hb9 (by subst h9; simp [hs8_val]; omega)) fun s10 h10 hb10 => ?_
  have hs810 : OnlyRegs s8 s10 [rVal, rTmp1] := by
    subst h10; subst h9
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2]
  have hs10_bit : s10.regs rBit = aBase + 4 * h - 1 := by rw [hs810.1 rBit (by decide), hs8_bit]
  have hs10_addr : s10.regs rAddr = aBase + 4 * h := by rw [hs810.1 rAddr (by decide), hs8_addr]
  have hs10_val : s10.regs rVal = aBase + 4 * h + 2 := by subst h10; subst h9; simp [hs8_val]
  refine (emitGate3Prog_hspec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hb10 (by omega) hV3).weaken ?_ (by omega) le_rfl le_rfl
  intro sf hf _
  refine ⟨fun r hr => ?_,
    hf.2.1.trans (hs810.2.1.trans (h8.2.1.trans (h7.2.1.trans hs06.2.1))),
    hf.2.2.1.trans (hs810.2.2.1.trans (h8.2.2.1.trans (h7.2.2.1.trans hs06.2.2.1))), ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rcases hr with ⟨hB', hA', hV', h1', h4', h5'⟩
    rw [hf.1 r h4' h5', hs810.1 r (by simp [hV', h1']), h8.1 r h4' h5',
      h7.1 r h4' h5', hs06.1 r (by simp [hB', hA', hV', h1'])]
  · rw [hf.2.2.2, hs810.2.2.2, h8.2.2.2, h7.2.2.2, hs06.2.2.2,
      hs10_bit, hs10_addr, hs10_val, hs7_bit, hs7_val, hs6_bit, hs6_addr]
    change _ = s.out ++ ((svStep3 n h hh).map (Instr.mapWires (svCopyEmb n edges h hh R j))).flatMap Instr.encode
    simp only [svStep3, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      g2CNOT_mapWires_encode, g2HH_mapWires_encode, g2Toffoli_mapWires_encode,
      hw_s0, hw_s1, hw_dm, hw_out, List.append_assoc]

/-- Emit all `R` parallel copies of `V0` (`majParallelGates V0 R`). -/
def emitAllCopiesProg : RAMProg 40 :=
  seqList [
    .setConst rCopy 0,
    .lt rCopy rR rTmp2,
    .whileNz rTmp2 (seqList [
      .mul rCopy rN rASign',
      .mul rR rN rTmp1,
      .mul rCopy rAnc0 rTmp2,
      .add rTmp1 rTmp2 rBSign',
      emitV0Step1Prog,
      emitV0Step2Prog,
      emitV0Step3Prog,
      .setConst rTmp1 1,
      .add rCopy rTmp1 rCopy,
      .lt rCopy rR rTmp2
    ])
  ]

private lemma emitAllCopiesLoop_hspec {sites : List (ℕ × ℕ)} {h R : ℕ} (hh : 1 ≤ h)
    {V M : ℕ} (hV3 : 3 ≤ V)
    (hVa : R * sites.length + R * (4 * h + 3) ≤ V)
    (hVm : 2 * sites.length + 2 * (rawEdges sites).length + 2 ≤ V)
    (hVR : R + 2 ≤ V) :
    let edges := rawEdgeFins sites
    let V0 := singletVerifierG2 sites.length edges h hh
    ∀ (rem j : ℕ) (s : RAMState 40),
      ValBounded s V M →
      j + rem = R →
      s.regs rN = sites.length → s.regs rE = edges.length → s.regs rH = h →
      s.regs rR = R → s.regs rAnc0 = 4 * h + 3 →
      s.regs rCopy = j → s.regs rTmp2 = (if j < R then 1 else 0) →
      MemStoresEdges s.mem sites.length (rawEdges sites) →
      HSpec (.whileNz rTmp2 (seqList [
        .mul rCopy rN rASign', .mul rR rN rTmp1, .mul rCopy rAnc0 rTmp2, .add rTmp1 rTmp2 rBSign',
        emitV0Step1Prog, emitV0Step2Prog, emitV0Step3Prog,
        .setConst rTmp1 1, .add rCopy rTmp1 rCopy, .lt rCopy rR rTmp2])) s
        (fun s' =>
          (∀ r, r ∈ ([rN, rE, rH, rR, rThr, rAnc0] : List Reg) → s'.regs r = s.regs r) ∧
          s'.mem = s.mem ∧ s'.inp = s.inp ∧
          s'.out = s.out ++ (((List.finRange R).drop j).flatMap fun c =>
            (V0.gates.map (Instr.mapWires (majCopyEmb V0 R c))).flatMap Instr.encode))
        (rem * (h * (6 * V + 33) + edges.length * ((48 * h + 42) * V + 290 * h + 300) + 21 * V + 120) + 1) V M := by
  dsimp only
  set n := sites.length
  set edges := rawEdgeFins sites
  set V0 := singletVerifierG2 n edges h hh
  set perCopy := h * (6 * V + 33) + edges.length * ((48 * h + 42) * V + 290 * h + 300) + 21 * V + 120
  intro rem
  induction rem with
  | zero =>
    intro j s hs hj _ _ _ _ _ _ hT2 _
    have hT2_0 : s.regs rTmp2 = 0 := by rw [hT2]; simp [show ¬ j < R by omega]
    refine (HSpec.whileNz_false rTmp2 _ hs hT2_0).weaken ?_ (by omega) le_rfl le_rfl
    intro s' h' _; rw [h']
    have hdrop : (List.finRange R).drop j = [] := List.drop_eq_nil_iff.mpr (by simp; omega)
    exact ⟨fun _ _ => rfl, rfl, rfl, by simp [hdrop]⟩
  | succ rem ih =>
    intro j s hs hj hN hE hH hR hAnc0 hCopy hT2 hmem
    have hjlt : j < R := by omega
    have hT2_1 : s.regs rTmp2 = 1 := by rw [hT2]; simp [hjlt]
    let jF : Fin R := ⟨j, hjlt⟩
    have hj_anc : R * n + j * (4 * h + 3) + (4 * h + 3) ≤ V := by
      have h1 : (j + 1) * (4 * h + 3) ≤ R * (4 * h + 3) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have hjn_le : j * n ≤ V := by
      have : j * n ≤ R * n := Nat.mul_le_mul_right _ (by omega)
      omega
    have hbody : HSpec (seqList [
        .mul rCopy rN rASign', .mul rR rN rTmp1, .mul rCopy rAnc0 rTmp2, .add rTmp1 rTmp2 rBSign',
        emitV0Step1Prog, emitV0Step2Prog, emitV0Step3Prog,
        .setConst rTmp1 1, .add rCopy rTmp1 rCopy, .lt rCopy rR rTmp2]) s
        (fun s' =>
          (∀ r, r ∈ ([rN, rE, rH, rR, rThr, rAnc0] : List Reg) → s'.regs r = s.regs r) ∧
          s'.mem = s.mem ∧ s'.inp = s.inp ∧
          s'.regs rCopy = j + 1 ∧ s'.regs rTmp2 = (if j + 1 < R then 1 else 0) ∧
          s'.out = s.out ++ (V0.gates.map (Instr.mapWires (majCopyEmb V0 R jF))).flatMap Instr.encode)
        (perCopy - 1) V M := by
      unfold seqList
      refine HSpec.seq_bound (k1 := 1) (k2 := perCopy - 2) (by dsimp [perCopy]; omega)
        (HSpec.mul hs (by rw [hCopy, hN]; exact hjn_le)) fun s1 h1 hb1 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := perCopy - 3) (by dsimp [perCopy]; omega)
        (HSpec.mul hb1 (by subst h1; simp [hR, hN]; dsimp only [n] at hj_anc; omega)) fun s2 h2 hb2 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := perCopy - 4) (by dsimp [perCopy]; omega)
        (HSpec.mul hb2 (by subst h2; subst h1; simp [hCopy, hAnc0]; omega)) fun s3 h3 hb3 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := perCopy - 5) (by dsimp [perCopy]; omega)
        (HSpec.add hb3 (by subst h3; subst h2; subst h1; simp [hR, hN, hCopy, hAnc0]; dsimp only [n] at hj_anc; omega)) fun s4 h4 hb4 => ?_
      have hs04 : OnlyRegs s s4 [rASign', rBSign', rTmp1, rTmp2] := by
        subst h4; subst h3; subst h2; subst h1
        refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
      have hs4_pB : s4.regs rASign' = jF.val * n := by subst h4; subst h3; subst h2; subst h1; simp [hCopy, hN, jF, n]
      have hs4_aB : s4.regs rBSign' = R * n + jF.val * (4 * h + 3) := by
        subst h4; subst h3; subst h2; subst h1; simp [hR, hN, hCopy, hAnc0, jF, n]
      have hs4_H : s4.regs rH = h := by rw [hs04.1 rH (by decide), hH]
      -- Step 1
      refine HSpec.seq_bound (k1 := h * (6 * V + 33) + 3)
        (k2 := edges.length * ((48 * h + 42) * V + 290 * h + 300) + 3 + (21 * V + 90) + 3)
        (by dsimp [perCopy]; omega)
        (emitV0Step1Prog_hspec (edges := edges) hh jF hb4 hV3 hj_anc hs4_H hs4_aB) fun s5 h5 hb5 => ?_
      -- Step 2
      refine HSpec.seq_bound (k1 := edges.length * ((48 * h + 42) * V + 290 * h + 300) + 3)
        (k2 := (21 * V + 90) + 3) (by omega)
        (emitV0Step2Prog_hspec (sites := sites) hh jF hb5 hV3 hj_anc hVm
          (by rw [h5.1 rN (by decide), hs04.1 rN (by decide), hN])
          (by rw [h5.1 rE (by decide), hs04.1 rE (by decide), hE])
          (by rw [h5.1 rH (by decide), hs4_H])
          (by rw [h5.1 rASign' (by decide), hs4_pB])
          (by rw [h5.1 rBSign' (by decide), hs4_aB])
          (by rw [h5.2.1, hs04.2.1]; exact hmem)) fun s6 h6 hb6 => ?_
      -- Step 3
      refine HSpec.seq_bound (k1 := 21 * V + 90) (k2 := 3) (by omega)
        (emitV0Step3Prog_hspec (edges := edges) hh jF hb6 hV3 hj_anc
          (by rw [h6.1 rH (by simp), h5.1 rH (by decide), hs4_H])
          (by rw [h6.1 rBSign' (by simp), h5.1 rBSign' (by decide), hs4_aB])) fun s7 h7 hb7 => ?_
      have hs7_Copy : s7.regs rCopy = j := by
        rw [h7.1 rCopy (by decide), h6.1 rCopy (by simp), h5.1 rCopy (by decide), hs04.1 rCopy (by decide), hCopy]
      have hs7_R : s7.regs rR = R := by
        rw [h7.1 rR (by decide), h6.1 rR (by simp), h5.1 rR (by decide), hs04.1 rR (by decide), hR]
      refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega) (HSpec.setConst hb7 (by omega)) fun s8 h8 hb8 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
        (HSpec.add hb8 (by subst h8; simp [hs7_Copy]; omega)) fun s9 h9 hb9 => ?_
      refine (HSpec.lt hb9 (by omega)).weaken ?_ le_rfl le_rfl le_rfl
      intro s10 h10 _
      have hs710 : OnlyRegs s7 s10 [rCopy, rTmp1, rTmp2] := by
        subst h10; subst h9; subst h8
        refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
      refine ⟨fun r hr => ?_,
        hs710.2.1.trans (h7.2.1.trans (h6.2.1.trans (h5.2.1.trans hs04.2.1))),
        hs710.2.2.1.trans (h7.2.2.1.trans (h6.2.2.1.trans (h5.2.2.1.trans hs04.2.2.1))),
        by subst h10; subst h9; subst h8; simp [hs7_Copy],
        by subst h10; subst h9; subst h8; simp [hs7_Copy, hs7_R], ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;>
          rw [hs710.1 _ (by decide), h7.1 _ (by decide), h6.1 _ (by simp), h5.1 _ (by decide), hs04.1 _ (by decide)]
      · rw [hs710.2.2.2, h7.2.2.2, h6.2.2.2, h5.2.2.2, hs04.2.2.2]
        let f := @Instr.mapWires gatesG2 _ _ (svCopyEmb n edges h hh R jF)
        change s.out ++ ((svStep1 n h).map f).flatMap Instr.encode ++
            ((svStep2 n h hh edges).map f).flatMap Instr.encode ++
            ((svStep3 n h hh).map f).flatMap Instr.encode =
          s.out ++ ((svStep1 n h ++ svStep2 n h hh edges ++ svStep3 n h hh).map f).flatMap Instr.encode
        simp only [List.map_append, List.flatMap_append, List.append_assoc]
    refine (HSpec.whileNz_true (k2 := rem * perCopy + 1) (hc := by omega) hbody fun s' h' hb' => ?_).weaken
      (fun _ h _ => h) (by have : 1 ≤ perCopy := by dsimp [perCopy]; omega
                           have : (rem + 1) * perCopy = rem * perCopy + perCopy := by ring
                           omega) le_rfl le_rfl
    refine (ih (j + 1) s' hb' (by omega)
      (by rw [h'.1 rN (by simp), hN]) (by rw [h'.1 rE (by simp), hE]) (by rw [h'.1 rH (by simp), hH])
      (by rw [h'.1 rR (by simp), hR]) (by rw [h'.1 rAnc0 (by simp), hAnc0])
      h'.2.2.2.1 h'.2.2.2.2.1 (by rw [h'.2.1]; exact hmem)).weaken ?_ le_rfl le_rfl le_rfl
    intro sf hf _
    refine ⟨fun r hr => (hf.1 r hr).trans (h'.1 r hr),
      hf.2.1.trans h'.2.1, hf.2.2.1.trans h'.2.2.1, ?_⟩
    have hdrop : (List.finRange R).drop j = jF :: (List.finRange R).drop (j + 1) := by
      have hlt : j < (List.finRange R).length := by simp [hjlt]
      rw [List.drop_eq_getElem_cons hlt]
      congr 1; simp [jF]
    rw [hf.2.2.2, h'.2.2.2.2.2, hdrop, List.append_assoc]
    rfl

lemma emitAllCopiesProg_hspec {sites : List (ℕ × ℕ)} {h R : ℕ} (hh : 1 ≤ h)
    {s : RAMState 40} {V M : ℕ} (hs : ValBounded s V M) (hV3 : 3 ≤ V)
    (hVa : R * sites.length + R * (4 * h + 3) ≤ V)
    (hVm : 2 * sites.length + 2 * (rawEdges sites).length + 2 ≤ V)
    (hVR : R + 2 ≤ V)
    (hN : s.regs rN = sites.length) (hE : s.regs rE = (rawEdgeFins sites).length) (hH : s.regs rH = h)
    (hR : s.regs rR = R) (hAnc0 : s.regs rAnc0 = 4 * h + 3)
    (hmem : MemStoresEdges s.mem sites.length (rawEdges sites)) :
    let edges := rawEdgeFins sites
    let V0 := singletVerifierG2 sites.length edges h hh
    HSpec emitAllCopiesProg s
      (fun s' =>
        (∀ r, r ∈ ([rN, rE, rH, rR, rThr, rAnc0] : List Reg) → s'.regs r = s.regs r) ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧
        s'.out = s.out ++ (majParallelGates V0 R).flatMap Instr.encode)
      (R * (h * (6 * V + 33) + (rawEdgeFins sites).length * ((48 * h + 42) * V + 290 * h + 300) + 21 * V + 120) + 3) V M := by
  dsimp only
  unfold emitAllCopiesProg seqList
  refine HSpec.seq_bound (k1 := 1)
    (k2 := R * (h * (6 * V + 33) + (rawEdgeFins sites).length * ((48 * h + 42) * V + 290 * h + 300) + 21 * V + 120) + 2)
    (by omega) (HSpec.setConst hs (Nat.zero_le V)) fun s1 h1 hb1 => ?_
  refine HSpec.seq_bound (k1 := 1)
    (k2 := R * (h * (6 * V + 33) + (rawEdgeFins sites).length * ((48 * h + 42) * V + 290 * h + 300) + 21 * V + 120) + 1)
    (by omega) (HSpec.lt hb1 (by omega)) fun s2 h2 hb2 => ?_
  have hs02 : OnlyRegs s s2 [rCopy, rTmp2] := by
    subst h2; subst h1
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2]
  refine (emitAllCopiesLoop_hspec (sites := sites) hh hV3 hVa hVm hVR R 0 s2 hb2 (by omega)
    (by rw [hs02.1 rN (by decide), hN]) (by rw [hs02.1 rE (by decide), hE]) (by rw [hs02.1 rH (by decide), hH])
    (by rw [hs02.1 rR (by decide), hR]) (by rw [hs02.1 rAnc0 (by decide), hAnc0])
    (by subst h2; subst h1; simp) (by subst h2; subst h1; simp [hR])
    (by rw [hs02.2.1]; exact hmem)).weaken ?_ le_rfl le_rfl le_rfl
  intro sf hf _
  refine ⟨fun r hr => ?_, hf.2.1.trans hs02.2.1, hf.2.2.1.trans hs02.2.2.1, ?_⟩
  · rw [hf.1 r hr]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> exact hs02.1 _ (by decide)
  · rw [hf.2.2.2, hs02.2.2.2, List.drop_zero, majParallelGates, list_flatMap_flatMap]

/-! ### 5.5: Emitting Post-Processing Threshold Circuit (`majPostGates`) -/

/-- Inner `stepPos` loop for DP layer `i`: emits 3 gates per `k = 0 .. R - 1`. -/
def emitMajLayerPosProg : RAMProg 40 :=
  seqList [
    .setConst rEdge 0,
    .lt rEdge rR rTmp2,
    .whileNz rTmp2 (seqList [
      .add rU rEdge rBit,
      .setConst rTmp1 1,
      .add rBit rTmp1 rAddr,
      .add rV rEdge rVal,
      .add rVal rTmp1 rVal,
      emitGate2Prog 1 rAddr rVal,
      emitGate3Prog 2 rI rAddr rVal,
      emitGate3Prog 2 rI rBit rVal,
      .setConst rTmp1 1,
      .add rEdge rTmp1 rEdge,
      .lt rEdge rR rTmp2
    ])
  ]

/-- All `R` DP transition layers (`(List.finRange R).flatMap (majLayerGates V0 R)`). -/
def emitMajLayersProg : RAMProg 40 :=
  seqList [
    .setConst rCopy 0,
    .lt rCopy rR rTmp2,
    .whileNz rTmp2 (seqList [
      .mul rR rN rTmp1,
      .mul rCopy rAnc0 rTmp2,
      .add rTmp1 rTmp2 rI,
      .setConst rTmp1 1,
      .sub rAnc0 rTmp1 rTmp2,
      .add rI rTmp2 rI,
      .add rR rTmp1 rTmp2,
      .mul rCopy rTmp2 rTmp3,
      .add rASign' rTmp3 rU,
      .add rU rTmp2 rV,
      emitGate2Prog 1 rU rV,
      emitGate3Prog 2 rI rU rV,
      emitMajLayerPosProg,
      .setConst rTmp1 1,
      .add rCopy rTmp1 rCopy,
      .lt rCopy rR rTmp2
    ])
  ]

/-- Readout loop (`majReadoutGates V0 R thresh`): XOR `dp(R, k)` into `outWire` for `k = thresh .. R`. -/
def emitMajReadoutProg : RAMProg 40 :=
  seqList [
    .setConst rTmp1 1,
    .add rR rTmp1 rV,
    .mul rR rV rTmp3,
    .add rASign' rTmp3 rU,
    .copy rThr rEdge,
    .lt rEdge rV rTmp2,
    .whileNz rTmp2 (seqList [
      .add rU rEdge rBit,
      emitGate2Prog 1 rBit rBSign',
      .setConst rTmp1 1,
      .add rEdge rTmp1 rEdge,
      .lt rEdge rV rTmp2
    ])
  ]

/-- Complete emitter for `majPostGates V0 R thresh`. -/
def emitMajPostProg : RAMProg 40 :=
  seqList [
    .mul rR rN rTmp1,
    .mul rR rAnc0 rTmp2,
    .add rTmp1 rTmp2 rASign',
    .setConst rTmp1 1,
    .add rR rTmp1 rTmp2,
    .mul rTmp2 rTmp2 rTmp2,
    .add rASign' rTmp2 rBSign',
    emitGate1Prog 0 rASign',
    emitMajLayersProg,
    emitMajReadoutProg
  ]

private lemma emitMajLayerPosLoop_hspec {n h R : ℕ} {edges : List (Fin n × Fin n)} (hh : 1 ≤ h)
    (i : Fin R) {V M : ℕ} (hV3 : 3 ≤ V)
    (hVwire : R * n + R * (4 * h + 3) + (R + 1) * (R + 1) ≤ V) :
    let V0 := singletVerifierG2 n edges h hh
    let dpBase := R * n + R * (4 * h + 3)
    ∀ (rem k : ℕ) (s : RAMState 40),
      ValBounded s V M →
      k + rem = R →
      s.regs rR = R →
      s.regs rI = (majCopyEmb V0 R i V0.output).val →
      s.regs rU = dpBase + i.val * (R + 1) →
      s.regs rV = dpBase + (i.val + 1) * (R + 1) →
      s.regs rEdge = k → s.regs rTmp2 = (if k < R then 1 else 0) →
      HSpec (.whileNz rTmp2 (seqList [
        .add rU rEdge rBit, .setConst rTmp1 1, .add rBit rTmp1 rAddr,
        .add rV rEdge rVal, .add rVal rTmp1 rVal,
        emitGate2Prog 1 rAddr rVal, emitGate3Prog 2 rI rAddr rVal, emitGate3Prog 2 rI rBit rVal,
        .setConst rTmp1 1, .add rEdge rTmp1 rEdge, .lt rEdge rR rTmp2])) s
        (fun s' =>
          (∀ r, r ∉ ([rEdge, rBit, rAddr, rVal, rTmp1, rTmp2, rTmp4, rTmp5] : List Reg) → s'.regs r = s.regs r) ∧
          s'.mem = s.mem ∧ s'.inp = s.inp ∧
          s'.out = s.out ++ (((List.finRange R).drop k).flatMap fun kf =>
            ([g2CNOT (majDpWire V0 R (i.castSucc, kf.succ)) (majDpWire V0 R (i.succ, kf.succ))
                (fun h' => by have := congrArg Prod.fst (majDpWire_injective V0 R h'); simp [Fin.ext_iff] at this),
              g2Toffoli (majCopyEmb V0 R i V0.output) (majDpWire V0 R (i.castSucc, kf.succ)) (majDpWire V0 R (i.succ, kf.succ))
                (majCopyEmb_ne_dp V0 R i V0.output _) (majCopyEmb_ne_dp V0 R i V0.output _)
                (fun h' => by have := congrArg Prod.fst (majDpWire_injective V0 R h'); simp [Fin.ext_iff] at this),
              g2Toffoli (majCopyEmb V0 R i V0.output) (majDpWire V0 R (i.castSucc, kf.castSucc)) (majDpWire V0 R (i.succ, kf.succ))
                (majCopyEmb_ne_dp V0 R i V0.output _) (majCopyEmb_ne_dp V0 R i V0.output _)
                (fun h' => by have := congrArg Prod.fst (majDpWire_injective V0 R h'); simp [Fin.ext_iff] at this)] :
              List (Instr gatesG2 (majWireCount V0 R))).flatMap Instr.encode))
        (rem * (24 * V + 95) + 1) V M := by
  dsimp only
  set V0 := singletVerifierG2 n edges h hh
  set dpBase := R * n + R * (4 * h + 3)
  intro rem
  induction rem with
  | zero =>
    intro k s hs hk _ _ _ _ _ hT2
    have hT2_0 : s.regs rTmp2 = 0 := by rw [hT2]; simp [show ¬ k < R by omega]
    refine (HSpec.whileNz_false rTmp2 _ hs hT2_0).weaken ?_ (by omega) le_rfl le_rfl
    intro s' h' _; rw [h']
    have hdrop : (List.finRange R).drop k = [] := List.drop_eq_nil_iff.mpr (by simp; omega)
    exact ⟨fun _ _ => rfl, rfl, rfl, by simp [hdrop]⟩
  | succ rem ih =>
    intro k s hs hk hR hI hU hV hEdge hT2
    have hklt : k < R := by omega
    have hT2_1 : s.regs rTmp2 = 1 := by rw [hT2]; simp [hklt]
    let kF : Fin R := ⟨k, hklt⟩
    have hdp_ik : (majDpWire V0 R (i.castSucc, kF.castSucc)).val = dpBase + i.val * (R + 1) + k := by
      rw [majDpWire_val]; simp [V0, singletVerifierG2, dpBase, kF]; omega
    have hdp_ik1 : (majDpWire V0 R (i.castSucc, kF.succ)).val = dpBase + i.val * (R + 1) + k + 1 := by
      rw [majDpWire_val]; simp [V0, singletVerifierG2, dpBase, kF]; omega
    have hdp_i1k1 : (majDpWire V0 R (i.succ, kF.succ)).val = dpBase + (i.val + 1) * (R + 1) + k + 1 := by
      rw [majDpWire_val]; simp [V0, singletVerifierG2, dpBase, kF]; omega
    have hle_i1k1 : dpBase + (i.val + 1) * (R + 1) + k + 1 ≤ V := by
      have hi1 : (i.val + 1) * (R + 1) + (k + 1) ≤ (R + 1) * (R + 1) := by
        have h1 : i.val + 1 ≤ R := i.isLt
        have h2 : (i.val + 1) * (R + 1) ≤ R * (R + 1) := Nat.mul_le_mul_right _ h1
        have h3 : R * (R + 1) + (R + 1) = (R + 1) * (R + 1) := by ring
        omega
      omega
    have hle_ik1 : dpBase + i.val * (R + 1) + k + 1 ≤ V := by
      have : i.val * (R + 1) ≤ (i.val + 1) * (R + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hbody : HSpec (seqList [
        .add rU rEdge rBit, .setConst rTmp1 1, .add rBit rTmp1 rAddr,
        .add rV rEdge rVal, .add rVal rTmp1 rVal,
        emitGate2Prog 1 rAddr rVal, emitGate3Prog 2 rI rAddr rVal, emitGate3Prog 2 rI rBit rVal,
        .setConst rTmp1 1, .add rEdge rTmp1 rEdge, .lt rEdge rR rTmp2]) s
        (fun s' =>
          (∀ r, r ∉ ([rEdge, rBit, rAddr, rVal, rTmp1, rTmp2, rTmp4, rTmp5] : List Reg) → s'.regs r = s.regs r) ∧
          s'.mem = s.mem ∧ s'.inp = s.inp ∧
          s'.regs rEdge = k + 1 ∧ s'.regs rTmp2 = (if k + 1 < R then 1 else 0) ∧
          s'.out = s.out ++
            ([g2CNOT (majDpWire V0 R (i.castSucc, kF.succ)) (majDpWire V0 R (i.succ, kF.succ))
                (fun h' => by have := congrArg Prod.fst (majDpWire_injective V0 R h'); simp [Fin.ext_iff] at this),
              g2Toffoli (majCopyEmb V0 R i V0.output) (majDpWire V0 R (i.castSucc, kF.succ)) (majDpWire V0 R (i.succ, kF.succ))
                (majCopyEmb_ne_dp V0 R i V0.output _) (majCopyEmb_ne_dp V0 R i V0.output _)
                (fun h' => by have := congrArg Prod.fst (majDpWire_injective V0 R h'); simp [Fin.ext_iff] at this),
              g2Toffoli (majCopyEmb V0 R i V0.output) (majDpWire V0 R (i.castSucc, kF.castSucc)) (majDpWire V0 R (i.succ, kF.succ))
                (majCopyEmb_ne_dp V0 R i V0.output _) (majCopyEmb_ne_dp V0 R i V0.output _)
                (fun h' => by have := congrArg Prod.fst (majDpWire_injective V0 R h'); simp [Fin.ext_iff] at this)] :
              List (Instr gatesG2 (majWireCount V0 R))).flatMap Instr.encode)
        (24 * V + 94) V M := by
      unfold seqList
      refine HSpec.seq_bound (k1 := 1) (k2 := 24 * V + 93) (by omega)
        (HSpec.add hs (by rw [hU, hEdge]; omega)) fun s1 h1 hb1 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 24 * V + 92) (by omega) (HSpec.setConst hb1 (by omega)) fun s2 h2 hb2 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 24 * V + 91) (by omega)
        (HSpec.add hb2 (by subst h2; subst h1; simp [hU, hEdge]; omega)) fun s3 h3 hb3 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 24 * V + 90) (by omega)
        (HSpec.add hb3 (by subst h3; subst h2; subst h1; simp [hV, hEdge]; omega)) fun s4 h4 hb4 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 24 * V + 89) (by omega)
        (HSpec.add hb4 (by subst h4; subst h3; subst h2; subst h1; simp [hV, hEdge]; omega)) fun s5 h5 hb5 => ?_
      have hs05 : OnlyRegs s s5 [rBit, rAddr, rVal, rTmp1] := by
        subst h5; subst h4; subst h3; subst h2; subst h1
        refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
      have hs5_bit : s5.regs rBit = dpBase + i.val * (R + 1) + k := by
        subst h5; subst h4; subst h3; subst h2; subst h1; simp [hU, hEdge]
      have hs5_addr : s5.regs rAddr = dpBase + i.val * (R + 1) + k + 1 := by
        subst h5; subst h4; subst h3; subst h2; subst h1; simp [hU, hEdge]
      have hs5_val : s5.regs rVal = dpBase + (i.val + 1) * (R + 1) + k + 1 := by
        subst h5; subst h4; subst h3; subst h2; subst h1; simp [hV, hEdge]
      have hs5_I : s5.regs rI = (majCopyEmb V0 R i V0.output).val := by rw [hs05.1 rI (by decide), hI]
      refine HSpec.seq_bound (k1 := 6 * V + 25) (k2 := 18 * V + 64) (by omega)
        (emitGate2Prog_hspec (by decide) (by decide) (by decide) (by decide) hb5 (by omega) hV3) fun s6 h6 hb6 => ?_
      refine HSpec.seq_bound (k1 := 9 * V + 30) (k2 := 9 * V + 34) (by omega)
        (emitGate3Prog_hspec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hb6 (by omega) hV3) fun s7 h7 hb7 => ?_
      refine HSpec.seq_bound (k1 := 9 * V + 30) (k2 := 4) (by omega)
        (emitGate3Prog_hspec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hb7 (by omega) hV3) fun s8 h8 hb8 => ?_
      have hs8_Edge : s8.regs rEdge = k := by
        rw [h8.1 rEdge (by decide) (by decide), h7.1 rEdge (by decide) (by decide),
            h6.1 rEdge (by decide) (by decide), hs05.1 rEdge (by decide), hEdge]
      have hs8_R : s8.regs rR = R := by
        rw [h8.1 rR (by decide) (by decide), h7.1 rR (by decide) (by decide),
            h6.1 rR (by decide) (by decide), hs05.1 rR (by decide), hR]
      refine HSpec.seq_bound (k1 := 1) (k2 := 3) (by omega) (HSpec.setConst hb8 (by omega)) fun s9 h9 hb9 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega)
        (HSpec.add hb9 (by
          subst h9; simp [hs8_Edge]
          have : 1 * (R + 1) ≤ (R + 1) * (R + 1) := Nat.mul_le_mul_right _ (by omega)
          omega)) fun s10 h10 hb10 => ?_
      refine (HSpec.lt hb10 (by omega)).weaken ?_ (by omega) le_rfl le_rfl
      intro s11 h11 _
      have hs811 : OnlyRegs s8 s11 [rEdge, rTmp1, rTmp2] := by
        subst h11; subst h10; subst h9
        refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
      refine ⟨fun r hr => ?_,
        hs811.2.1.trans (h8.2.1.trans (h7.2.1.trans (h6.2.1.trans hs05.2.1))),
        hs811.2.2.1.trans (h8.2.2.1.trans (h7.2.2.1.trans (h6.2.2.1.trans hs05.2.2.1))),
        by subst h11; subst h10; subst h9; simp [hs8_Edge],
        by subst h11; subst h10; subst h9; simp [hs8_Edge, hs8_R], ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨hE', hB', hA', hV', h1', h2', h4', h5'⟩
        rw [hs811.1 r (by simp [hE', h1', h2']), h8.1 r h4' h5', h7.1 r h4' h5', h6.1 r h4' h5',
            hs05.1 r (by simp [hB', hA', hV', h1'])]
      · have hs6_I : s6.regs rI = (majCopyEmb V0 R i V0.output).val := by rw [h6.1 rI (by decide) (by decide), hs5_I]
        have hs6_addr : s6.regs rAddr = dpBase + i.val * (R + 1) + k + 1 := by rw [h6.1 rAddr (by decide) (by decide), hs5_addr]
        have hs6_val : s6.regs rVal = dpBase + (i.val + 1) * (R + 1) + k + 1 := by rw [h6.1 rVal (by decide) (by decide), hs5_val]
        have hs7_I : s7.regs rI = (majCopyEmb V0 R i V0.output).val := by rw [h7.1 rI (by decide) (by decide), hs6_I]
        have hs7_bit : s7.regs rBit = dpBase + i.val * (R + 1) + k := by
          rw [h7.1 rBit (by decide) (by decide), h6.1 rBit (by decide) (by decide), hs5_bit]
        have hs7_val : s7.regs rVal = dpBase + (i.val + 1) * (R + 1) + k + 1 := by rw [h7.1 rVal (by decide) (by decide), hs6_val]
        rw [hs811.2.2.2, h8.2.2.2, h7.2.2.2, h6.2.2.2, hs05.2.2.2,
            hs7_I, hs7_bit, hs7_val, hs6_I, hs6_addr, hs6_val, hs5_addr, hs5_val]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          g2CNOT_encode, g2Toffoli_encode, hdp_ik, hdp_ik1, hdp_i1k1, List.append_assoc]
    refine (HSpec.whileNz_true (k2 := rem * (24 * V + 95) + 1) (hc := by omega) hbody fun s' h' hb' => ?_).weaken
      (fun _ h _ => h) (by nlinarith) le_rfl le_rfl
    refine (ih (k + 1) s' hb' (by omega)
      (by rw [h'.1 rR (by decide), hR]) (by rw [h'.1 rI (by decide), hI])
      (by rw [h'.1 rU (by decide), hU]) (by rw [h'.1 rV (by decide), hV])
      h'.2.2.2.1 h'.2.2.2.2.1).weaken ?_ le_rfl le_rfl le_rfl
    intro sf hf _
    refine ⟨fun r hr => (hf.1 r hr).trans (h'.1 r hr),
      hf.2.1.trans h'.2.1, hf.2.2.1.trans h'.2.2.1, ?_⟩
    have hdrop : (List.finRange R).drop k = kF :: (List.finRange R).drop (k + 1) := by
      have hlt : k < (List.finRange R).length := by simp [hklt]
      rw [List.drop_eq_getElem_cons hlt]; congr 1; simp [kF]
    rw [hf.2.2.2, h'.2.2.2.2.2, hdrop, List.append_assoc]
    rfl

private lemma emitMajLayersLoop_hspec {n h R : ℕ} {edges : List (Fin n × Fin n)} (hh : 1 ≤ h)
    {V M : ℕ} (hV3 : 3 ≤ V)
    (hVwire : R * n + R * (4 * h + 3) + (R + 1) * (R + 1) ≤ V) :
    let V0 := singletVerifierG2 n edges h hh
    let dpBase := R * n + R * (4 * h + 3)
    ∀ (rem i : ℕ) (s : RAMState 40),
      ValBounded s V M →
      i + rem = R →
      s.regs rN = n → s.regs rR = R → s.regs rAnc0 = 4 * h + 3 →
      s.regs rASign' = dpBase →
      s.regs rCopy = i → s.regs rTmp2 = (if i < R then 1 else 0) →
      HSpec (.whileNz rTmp2 (seqList [
        .mul rR rN rTmp1, .mul rCopy rAnc0 rTmp2, .add rTmp1 rTmp2 rI,
        .setConst rTmp1 1, .sub rAnc0 rTmp1 rTmp2, .add rI rTmp2 rI,
        .add rR rTmp1 rTmp2, .mul rCopy rTmp2 rTmp3, .add rASign' rTmp3 rU, .add rU rTmp2 rV,
        emitGate2Prog 1 rU rV, emitGate3Prog 2 rI rU rV, emitMajLayerPosProg,
        .setConst rTmp1 1, .add rCopy rTmp1 rCopy, .lt rCopy rR rTmp2])) s
        (fun s' =>
          (∀ r, r ∈ ([rN, rR, rThr, rAnc0, rASign', rBSign'] : List Reg) → s'.regs r = s.regs r) ∧
          s'.mem = s.mem ∧ s'.inp = s.inp ∧
          s'.out = s.out ++ (((List.finRange R).drop i).flatMap fun iF =>
            (majLayerGates V0 R iF).flatMap Instr.encode))
        (rem * (R * (24 * V + 95) + 15 * V + 80) + 1) V M := by
  dsimp only
  set V0 := singletVerifierG2 n edges h hh
  set dpBase := R * n + R * (4 * h + 3)
  set perLayer := R * (24 * V + 95) + 15 * V + 80
  intro rem
  induction rem with
  | zero =>
    intro i s hs hi _ _ _ _ _ hT2
    have hT2_0 : s.regs rTmp2 = 0 := by rw [hT2]; simp [show ¬ i < R by omega]
    refine (HSpec.whileNz_false rTmp2 _ hs hT2_0).weaken ?_ (by omega) le_rfl le_rfl
    intro s' h' _; rw [h']
    have hdrop : (List.finRange R).drop i = [] := List.drop_eq_nil_iff.mpr (by simp; omega)
    exact ⟨fun _ _ => rfl, rfl, rfl, by simp [hdrop]⟩
  | succ rem ih =>
    intro i s hs hi hN hR hAnc0 hdpB hCopy hT2
    have hilt : i < R := by omega
    have hT2_1 : s.regs rTmp2 = 1 := by rw [hT2]; simp [hilt]
    let iF : Fin R := ⟨i, hilt⟩
    have hb_eq : (majCopyEmb V0 R iF V0.output).val = R * n + i * (4 * h + 3) + (4 * h + 2) := by
      have h1 := svCopyEmb_anc_val' n edges h hh R iF (svOut n h) (4 * h + 2) (by omega) (by dsimp [svOut]; omega)
      change (svCopyEmb n edges h hh R iF (svOut n h)).val = _
      rw [h1]
    have hdp_i0 : (majDpWire V0 R (iF.castSucc, 0)).val = dpBase + i * (R + 1) := by
      rw [majDpWire_val]; simp [V0, singletVerifierG2, dpBase, iF]
    have hdp_i10 : (majDpWire V0 R (iF.succ, 0)).val = dpBase + (i + 1) * (R + 1) := by
      rw [majDpWire_val]; simp [V0, singletVerifierG2, dpBase, iF]
    have hi_anc : R * n + i * (4 * h + 3) + (4 * h + 2) ≤ V := by
      have h1 : (i + 1) * (4 * h + 3) ≤ R * (4 * h + 3) := Nat.mul_le_mul_right _ (by omega)
      have h2 : i * (4 * h + 3) + (4 * h + 3) = (i + 1) * (4 * h + 3) := by ring
      omega
    have hi_row : dpBase + (i + 1) * (R + 1) ≤ V := by
      have : (i + 1) * (R + 1) ≤ (R + 1) * (R + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hR1_le : R + 1 ≤ V := by
      have : 1 * (R + 1) ≤ (R + 1) * (R + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hbody : HSpec (seqList [
        .mul rR rN rTmp1, .mul rCopy rAnc0 rTmp2, .add rTmp1 rTmp2 rI,
        .setConst rTmp1 1, .sub rAnc0 rTmp1 rTmp2, .add rI rTmp2 rI,
        .add rR rTmp1 rTmp2, .mul rCopy rTmp2 rTmp3, .add rASign' rTmp3 rU, .add rU rTmp2 rV,
        emitGate2Prog 1 rU rV, emitGate3Prog 2 rI rU rV, emitMajLayerPosProg,
        .setConst rTmp1 1, .add rCopy rTmp1 rCopy, .lt rCopy rR rTmp2]) s
        (fun s' =>
          (∀ r, r ∈ ([rN, rR, rThr, rAnc0, rASign', rBSign'] : List Reg) → s'.regs r = s.regs r) ∧
          s'.mem = s.mem ∧ s'.inp = s.inp ∧
          s'.regs rCopy = i + 1 ∧ s'.regs rTmp2 = (if i + 1 < R then 1 else 0) ∧
          s'.out = s.out ++ (majLayerGates V0 R iF).flatMap Instr.encode)
        (perLayer - 1) V M := by
      unfold seqList
      -- First 6 instructions: compute rI = b
      refine HSpec.seq_bound (k1 := 1) (k2 := perLayer - 2) (by dsimp [perLayer]; omega)
        (HSpec.mul hs (by rw [hR, hN]; omega)) fun s1 h1 hb1 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := perLayer - 3) (by dsimp [perLayer]; omega)
        (HSpec.mul hb1 (by subst h1; simp [hCopy, hAnc0]; omega)) fun s2 h2 hb2 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := perLayer - 4) (by dsimp [perLayer]; omega)
        (HSpec.add hb2 (by subst h2; subst h1; simp [hR, hN, hCopy, hAnc0]; omega)) fun s3 h3 hb3 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := perLayer - 5) (by dsimp [perLayer]; omega)
        (HSpec.setConst hb3 (by omega)) fun s4 h4 hb4 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := perLayer - 6) (by dsimp [perLayer]; omega)
        (HSpec.sub hb4) fun s5 h5 hb5 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := perLayer - 7) (by dsimp [perLayer]; omega)
        (HSpec.add hb5 (by subst h5; subst h4; subst h3; subst h2; subst h1; simp [hR, hN, hCopy, hAnc0]; omega))
        fun s6 h6 hb6 => ?_
      have hs06 : OnlyRegs s s6 [rI, rTmp1, rTmp2] := by
        subst h6; subst h5; subst h4; subst h3; subst h2; subst h1
        refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
      have hs6_I : s6.regs rI = (majCopyEmb V0 R iF V0.output).val := by
        rw [hb_eq]; subst h6; subst h5; subst h4; subst h3; subst h2; subst h1; simp [hR, hN, hCopy, hAnc0]
      have hs6_t1 : s6.regs rTmp1 = 1 := by subst h6; subst h5; subst h4; simp
      have hs6_R : s6.regs rR = R := by rw [hs06.1 rR (by decide), hR]
      have hs6_Copy : s6.regs rCopy = i := by rw [hs06.1 rCopy (by decide), hCopy]
      have hs6_dpB : s6.regs rASign' = dpBase := by rw [hs06.1 rASign' (by decide), hdpB]
      -- Next 4 instructions: compute rU = rowI, rV = rowI1
      refine HSpec.seq_bound (k1 := 1) (k2 := perLayer - 8) (by dsimp [perLayer]; omega)
        (HSpec.add hb6 (by rw [hs6_R, hs6_t1]; omega)) fun s7 h7 hb7 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := perLayer - 9) (by dsimp [perLayer]; omega)
        (HSpec.mul hb7 (by subst h7; simp [hs6_Copy, hs6_R, hs6_t1]; nlinarith)) fun s8 h8 hb8 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := perLayer - 10) (by dsimp [perLayer]; omega)
        (HSpec.add hb8 (by subst h8; subst h7; simp [hs6_dpB, hs6_Copy, hs6_R, hs6_t1]; nlinarith)) fun s9 h9 hb9 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := perLayer - 11) (by dsimp [perLayer]; omega)
        (HSpec.add hb9 (by
          subst h9; subst h8; subst h7
          simp [hs6_dpB, hs6_Copy, hs6_R, hs6_t1]; nlinarith)) fun s10 h10 hb10 => ?_
      have hs610 : OnlyRegs s6 s10 [rU, rV, rTmp2, rTmp3] := by
        subst h10; subst h9; subst h8; subst h7
        refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
      have hs10_U : s10.regs rU = dpBase + i * (R + 1) := by
        subst h10; subst h9; subst h8; subst h7; simp [hs6_dpB, hs6_Copy, hs6_R, hs6_t1]
      have hs10_V : s10.regs rV = dpBase + (i + 1) * (R + 1) := by
        subst h10; subst h9; subst h8; subst h7; simp [hs6_dpB, hs6_Copy, hs6_R, hs6_t1]; ring
      have hs10_I : s10.regs rI = (majCopyEmb V0 R iF V0.output).val := by rw [hs610.1 rI (by decide), hs6_I]
      -- Emit step0 (2 gates)
      refine HSpec.seq_bound (k1 := 6 * V + 25) (k2 := 9 * V + 30 + (R * (24 * V + 95) + 3) + 3)
        (by dsimp [perLayer]; omega)
        (emitGate2Prog_hspec (by decide) (by decide) (by decide) (by decide) hb10 (by omega) hV3) fun s11 h11 hb11 => ?_
      have hs11_I : s11.regs rI = (majCopyEmb V0 R iF V0.output).val := by rw [h11.1 rI (by decide) (by decide), hs10_I]
      have hs11_U : s11.regs rU = dpBase + i * (R + 1) := by rw [h11.1 rU (by decide) (by decide), hs10_U]
      have hs11_V : s11.regs rV = dpBase + (i + 1) * (R + 1) := by rw [h11.1 rV (by decide) (by decide), hs10_V]
      refine HSpec.seq_bound (k1 := 9 * V + 30) (k2 := (R * (24 * V + 95) + 3) + 3) (by omega)
        (emitGate3Prog_hspec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hb11 (by omega) hV3) fun s12 h12 hb12 => ?_
      -- Emit stepPos
      have hpos : HSpec emitMajLayerPosProg s12
          (fun s13 =>
            (∀ r, r ∉ ([rEdge, rBit, rAddr, rVal, rTmp1, rTmp2, rTmp4, rTmp5] : List Reg) → s13.regs r = s12.regs r) ∧
            s13.mem = s12.mem ∧ s13.inp = s12.inp ∧
            s13.out = s12.out ++ ((List.finRange R).flatMap fun kf =>
              ([g2CNOT (majDpWire V0 R (iF.castSucc, kf.succ)) (majDpWire V0 R (iF.succ, kf.succ))
                  (fun h' => by have := congrArg Prod.fst (majDpWire_injective V0 R h'); simp [Fin.ext_iff] at this),
                g2Toffoli (majCopyEmb V0 R iF V0.output) (majDpWire V0 R (iF.castSucc, kf.succ)) (majDpWire V0 R (iF.succ, kf.succ))
                  (majCopyEmb_ne_dp V0 R iF V0.output _) (majCopyEmb_ne_dp V0 R iF V0.output _)
                  (fun h' => by have := congrArg Prod.fst (majDpWire_injective V0 R h'); simp [Fin.ext_iff] at this),
                g2Toffoli (majCopyEmb V0 R iF V0.output) (majDpWire V0 R (iF.castSucc, kf.castSucc)) (majDpWire V0 R (iF.succ, kf.succ))
                  (majCopyEmb_ne_dp V0 R iF V0.output _) (majCopyEmb_ne_dp V0 R iF V0.output _)
                  (fun h' => by have := congrArg Prod.fst (majDpWire_injective V0 R h'); simp [Fin.ext_iff] at this)] :
                List (Instr gatesG2 (majWireCount V0 R))).flatMap Instr.encode))
          (R * (24 * V + 95) + 3) V M := by
        unfold emitMajLayerPosProg seqList
        refine HSpec.seq_bound (k1 := 1) (k2 := R * (24 * V + 95) + 2) (by omega)
          (HSpec.setConst hb12 (Nat.zero_le V)) fun sa ha hba => ?_
        refine HSpec.seq_bound (k1 := 1) (k2 := R * (24 * V + 95) + 1) (by omega)
          (HSpec.lt hba (by omega)) fun sb hb hbb => ?_
        have hsab : OnlyRegs s12 sb [rEdge, rTmp2] := by
          subst hb; subst ha
          refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2]
        have hs12_R : s12.regs rR = R := by
          rw [h12.1 rR (by decide) (by decide), h11.1 rR (by decide) (by decide), hs610.1 rR (by decide), hs6_R]
        refine (emitMajLayerPosLoop_hspec (edges := edges) hh iF hV3 hVwire R 0 sb hbb (by omega)
          (by rw [hsab.1 rR (by decide), hs12_R])
          (by rw [hsab.1 rI (by decide), h12.1 rI (by decide) (by decide), hs11_I])
          (by rw [hsab.1 rU (by decide), h12.1 rU (by decide) (by decide), hs11_U])
          (by rw [hsab.1 rV (by decide), h12.1 rV (by decide) (by decide), hs11_V])
          (by subst hb; subst ha; simp) (by subst hb; subst ha; simp [hs12_R])).weaken ?_ le_rfl le_rfl le_rfl
        intro sc hc _
        refine ⟨fun r hr => ?_, hc.2.1.trans hsab.2.1, hc.2.2.1.trans hsab.2.2.1,
          by simpa [List.drop_zero, hsab.2.2.2] using hc.2.2.2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rcases hr with ⟨hE', hB', hA', hV', h1', h2', h4', h5'⟩
        rw [hc.1 r (by simp [hE', hB', hA', hV', h1', h2', h4', h5']), hsab.1 r (by simp [hE', h2'])]
      refine HSpec.seq_bound (k1 := R * (24 * V + 95) + 3) (k2 := 3) (by omega) hpos fun s13 h13 hb13 => ?_
      have hs13_Copy : s13.regs rCopy = i := by
        rw [h13.1 rCopy (by decide), h12.1 rCopy (by decide) (by decide), h11.1 rCopy (by decide) (by decide),
            hs610.1 rCopy (by decide), hs6_Copy]
      have hs13_R : s13.regs rR = R := by
        rw [h13.1 rR (by decide), h12.1 rR (by decide) (by decide), h11.1 rR (by decide) (by decide),
            hs610.1 rR (by decide), hs6_R]
      refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega) (HSpec.setConst hb13 (by omega)) fun s14 h14 hb14 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 1) (by omega)
        (HSpec.add hb14 (by subst h14; simp [hs13_Copy]; omega)) fun s15 h15 hb15 => ?_
      refine (HSpec.lt hb15 (by omega)).weaken ?_ le_rfl le_rfl le_rfl
      intro s16 h16 _
      have hs1316 : OnlyRegs s13 s16 [rCopy, rTmp1, rTmp2] := by
        subst h16; subst h15; subst h14
        refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
      refine ⟨fun r hr => ?_,
        hs1316.2.1.trans (h13.2.1.trans (h12.2.1.trans (h11.2.1.trans (hs610.2.1.trans hs06.2.1)))),
        hs1316.2.2.1.trans (h13.2.2.1.trans (h12.2.2.1.trans (h11.2.2.1.trans (hs610.2.2.1.trans hs06.2.2.1)))),
        by subst h16; subst h15; subst h14; simp [hs13_Copy],
        by subst h16; subst h15; subst h14; simp [hs13_Copy, hs13_R], ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;>
          rw [hs1316.1 _ (by decide), h13.1 _ (by decide), h12.1 _ (by decide) (by decide),
              h11.1 _ (by decide) (by decide), hs610.1 _ (by decide), hs06.1 _ (by decide)]
      · rw [hs1316.2.2.2, h13.2.2.2, h12.2.2.2, h11.2.2.2, hs610.2.2.2, hs06.2.2.2,
            hs11_I, hs11_U, hs11_V, hs10_U, hs10_V]
        unfold majLayerGates
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          list_flatMap_flatMap, g2CNOT_encode, g2Toffoli_encode, hdp_i0, hdp_i10, List.append_assoc]
    refine (HSpec.whileNz_true (k2 := rem * perLayer + 1) (hc := by omega) hbody fun s' h' hb' => ?_).weaken
      (fun _ h _ => h) (by have : 1 ≤ perLayer := by dsimp [perLayer]; omega
                           have : (rem + 1) * perLayer = rem * perLayer + perLayer := by ring
                           omega) le_rfl le_rfl
    refine (ih (i + 1) s' hb' (by omega)
      (by rw [h'.1 rN (by simp), hN]) (by rw [h'.1 rR (by simp), hR])
      (by rw [h'.1 rAnc0 (by simp), hAnc0]) (by rw [h'.1 rASign' (by simp), hdpB])
      h'.2.2.2.1 h'.2.2.2.2.1).weaken ?_ le_rfl le_rfl le_rfl
    intro sf hf _
    refine ⟨fun r hr => (hf.1 r hr).trans (h'.1 r hr),
      hf.2.1.trans h'.2.1, hf.2.2.1.trans h'.2.2.1, ?_⟩
    have hdrop : (List.finRange R).drop i = iF :: (List.finRange R).drop (i + 1) := by
      have hlt : i < (List.finRange R).length := by simp [hilt]
      rw [List.drop_eq_getElem_cons hlt]; congr 1; simp [iF]
    rw [hf.2.2.2, h'.2.2.2.2.2, hdrop, List.append_assoc]
    rfl

private lemma emitMajReadoutLoop_hspec {n h R : ℕ} {edges : List (Fin n × Fin n)} (hh : 1 ≤ h)
    {V M : ℕ} (hV3 : 3 ≤ V)
    (hVwire : R * n + R * (4 * h + 3) + (R + 1) * (R + 1) ≤ V) :
    let V0 := singletVerifierG2 n edges h hh
    let dpBase := R * n + R * (4 * h + 3)
    ∀ (rem k : ℕ) (s : RAMState 40),
      ValBounded s V M →
      k + rem = R + 1 →
      s.regs rU = dpBase + R * (R + 1) →
      s.regs rV = R + 1 →
      s.regs rBSign' = (majOutWire V0 R).val →
      s.regs rEdge = k → s.regs rTmp2 = (if k < R + 1 then 1 else 0) →
      HSpec (.whileNz rTmp2 (seqList [
        .add rU rEdge rBit, emitGate2Prog 1 rBit rBSign',
        .setConst rTmp1 1, .add rEdge rTmp1 rEdge, .lt rEdge rV rTmp2])) s
        (fun s' =>
          s'.mem = s.mem ∧ s'.inp = s.inp ∧
          s'.out = s.out ++ ((List.range' k rem 1).flatMap fun q =>
            encNat 1 ++ encNat (dpBase + R * (R + 1) + q) ++ encNat (majOutWire V0 R).val))
        (rem * (6 * V + 31) + 1) V M := by
  dsimp only
  set V0 := singletVerifierG2 n edges h hh
  set dpBase := R * n + R * (4 * h + 3)
  intro rem
  induction rem with
  | zero =>
    intro k s hs hk _ _ _ _ hT2
    have hT2_0 : s.regs rTmp2 = 0 := by rw [hT2]; simp [show ¬ k < R + 1 by omega]
    refine (HSpec.whileNz_false rTmp2 _ hs hT2_0).weaken ?_ (by omega) le_rfl le_rfl
    intro s' h' _; rw [h']; exact ⟨rfl, rfl, by simp⟩
  | succ rem ih =>
    intro k s hs hk hU hV hoW hEdge hT2
    have hklt : k < R + 1 := by omega
    have hT2_1 : s.regs rTmp2 = 1 := by rw [hT2]; simp [hklt]
    have hdp_Rk : dpBase + R * (R + 1) + k ≤ V := by
      have : R * (R + 1) + (R + 1) = (R + 1) * (R + 1) := by ring
      omega
    have hR1_le : R + 1 ≤ V := by
      have : 1 * (R + 1) ≤ (R + 1) * (R + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hbody : HSpec (seqList [
        .add rU rEdge rBit, emitGate2Prog 1 rBit rBSign',
        .setConst rTmp1 1, .add rEdge rTmp1 rEdge, .lt rEdge rV rTmp2]) s
        (fun s' =>
          s'.regs rU = dpBase + R * (R + 1) ∧ s'.regs rV = R + 1 ∧
          s'.regs rBSign' = (majOutWire V0 R).val ∧
          s'.regs rEdge = k + 1 ∧ s'.regs rTmp2 = (if k + 1 < R + 1 then 1 else 0) ∧
          s'.mem = s.mem ∧ s'.inp = s.inp ∧
          s'.out = s.out ++ encNat 1 ++ encNat (dpBase + R * (R + 1) + k) ++ encNat (majOutWire V0 R).val)
        (6 * V + 30) V M := by
      unfold seqList
      refine HSpec.seq_bound (k1 := 1) (k2 := 6 * V + 29) (by omega)
        (HSpec.add hs (by rw [hU, hEdge]; exact hdp_Rk)) fun s1 h1 hb1 => ?_
      have hs1_bit : s1.regs rBit = dpBase + R * (R + 1) + k := by subst h1; simp [hU, hEdge]
      have hs1_oW : s1.regs rBSign' = (majOutWire V0 R).val := by subst h1; simp [hoW]
      refine HSpec.seq_bound (k1 := 6 * V + 25) (k2 := 4) (by omega)
        (emitGate2Prog_hspec (by decide) (by decide) (by decide) (by decide) hb1 (by omega) hV3) fun s2 h2 hb2 => ?_
      have hs2_Edge : s2.regs rEdge = k := by rw [h2.1 rEdge (by decide) (by decide)]; subst h1; simp [hEdge]
      have hs2_U : s2.regs rU = dpBase + R * (R + 1) := by rw [h2.1 rU (by decide) (by decide)]; subst h1; simp [hU]
      have hs2_V : s2.regs rV = R + 1 := by rw [h2.1 rV (by decide) (by decide)]; subst h1; simp [hV]
      have hs2_oW : s2.regs rBSign' = (majOutWire V0 R).val := by rw [h2.1 rBSign' (by decide) (by decide), hs1_oW]
      refine HSpec.seq_bound (k1 := 1) (k2 := 3) (by omega) (HSpec.setConst hb2 (by omega)) fun s3 h3 hb3 => ?_
      refine HSpec.seq_bound (k1 := 1) (k2 := 2) (by omega)
        (HSpec.add hb3 (by subst h3; simp [hs2_Edge]; omega)) fun s4 h4 hb4 => ?_
      refine (HSpec.lt hb4 (by omega)).weaken ?_ (by omega) le_rfl le_rfl
      intro s5 h5 _; subst h5; subst h4; subst h3
      refine ⟨by simp [hs2_U], by simp [hs2_V], by simp [hs2_oW], by simp [hs2_Edge],
        by simp [hs2_Edge, hs2_V], h2.2.1.trans (by subst h1; rfl),
        h2.2.2.1.trans (by subst h1; rfl), ?_⟩
      simp only [RAMState.setReg]; rw [h2.2.2.2, hs1_bit, hs1_oW]; subst h1; rfl
    refine (HSpec.whileNz_true (k2 := rem * (6 * V + 31) + 1) (hc := by omega) hbody fun s' h' hb' => ?_).weaken
      (fun _ h _ => h) (by nlinarith) le_rfl le_rfl
    refine (ih (k + 1) s' hb' (by omega) h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.1).weaken ?_ le_rfl le_rfl le_rfl
    intro sf hf _
    refine ⟨hf.1.trans h'.2.2.2.2.2.1, hf.2.1.trans h'.2.2.2.2.2.2.1, ?_⟩
    rw [hf.2.2, h'.2.2.2.2.2.2.2, List.range'_succ, List.flatMap_cons]
    simp only [List.append_assoc]

lemma emitMajPostProg_hspec {n h R thresh : ℕ} {edges : List (Fin n × Fin n)} (hh : 1 ≤ h)
    (hthr : thresh ≤ R + 1) {s : RAMState 40} {V M : ℕ} (hs : ValBounded s V M) (hV3 : 3 ≤ V)
    (hVwire : R * n + R * (4 * h + 3) + (R + 1) * (R + 1) ≤ V)
    (hN : s.regs rN = n) (hR : s.regs rR = R) (hAnc0 : s.regs rAnc0 = 4 * h + 3)
    (hThr : s.regs rThr = thresh) :
    let V0 := singletVerifierG2 n edges h hh
    HSpec emitMajPostProg s
      (fun s' => s'.mem = s.mem ∧ s'.inp = s.inp ∧
        s'.out = s.out ++ (majPostGates V0 R thresh).flatMap Instr.encode)
      (R * (R * (24 * V + 95) + 15 * V + 80) + (R + 1) * (6 * V + 31) + 3 * V + 45) V M := by
  dsimp only
  set V0 := singletVerifierG2 n edges h hh
  set dpBase := R * n + R * (4 * h + 3)
  have hR1_le : R + 1 ≤ V := by
    have : 1 * (R + 1) ≤ (R + 1) * (R + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hdp00 : (majDpWire V0 R (0, 0)).val = dpBase := by
    rw [majDpWire_val]; simp [V0, singletVerifierG2, dpBase]
  have houtW : (majOutWire V0 R).val = dpBase + (R + 1) * (R + 1) := by
    rw [majOutWire_val]; simp [V0, singletVerifierG2, dpBase]
  unfold emitMajPostProg seqList
  -- Setup rASign' = dpBase, rBSign' = outWire
  refine HSpec.seq_bound (k1 := 1)
    (k2 := R * (R * (24 * V + 95) + 15 * V + 80) + (R + 1) * (6 * V + 31) + 3 * V + 44) (by omega)
    (HSpec.mul hs (by rw [hR, hN]; omega)) fun s1 h1 hb1 => ?_
  refine HSpec.seq_bound (k1 := 1)
    (k2 := R * (R * (24 * V + 95) + 15 * V + 80) + (R + 1) * (6 * V + 31) + 3 * V + 43) (by omega)
    (HSpec.mul hb1 (by subst h1; simp [hR, hAnc0]; omega)) fun s2 h2 hb2 => ?_
  refine HSpec.seq_bound (k1 := 1)
    (k2 := R * (R * (24 * V + 95) + 15 * V + 80) + (R + 1) * (6 * V + 31) + 3 * V + 42) (by omega)
    (HSpec.add hb2 (by subst h2; subst h1; simp [hR, hN, hAnc0]; omega)) fun s3 h3 hb3 => ?_
  have hs03 : OnlyRegs s s3 [rASign', rTmp1, rTmp2] := by
    subst h3; subst h2; subst h1
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
  have hs3_dpB : s3.regs rASign' = dpBase := by subst h3; subst h2; subst h1; simp [hR, hN, hAnc0, dpBase]
  have hs3_R : s3.regs rR = R := by rw [hs03.1 rR (by decide), hR]
  refine HSpec.seq_bound (k1 := 1)
    (k2 := R * (R * (24 * V + 95) + 15 * V + 80) + (R + 1) * (6 * V + 31) + 3 * V + 41) (by omega)
    (HSpec.setConst hb3 (by omega)) fun s4 h4 hb4 => ?_
  refine HSpec.seq_bound (k1 := 1)
    (k2 := R * (R * (24 * V + 95) + 15 * V + 80) + (R + 1) * (6 * V + 31) + 3 * V + 40) (by omega)
    (HSpec.add hb4 (by subst h4; simp [hs3_R]; omega)) fun s5 h5 hb5 => ?_
  refine HSpec.seq_bound (k1 := 1)
    (k2 := R * (R * (24 * V + 95) + 15 * V + 80) + (R + 1) * (6 * V + 31) + 3 * V + 39) (by omega)
    (HSpec.mul hb5 (by subst h5; subst h4; simp [hs3_R]; omega)) fun s6 h6 hb6 => ?_
  refine HSpec.seq_bound (k1 := 1)
    (k2 := R * (R * (24 * V + 95) + 15 * V + 80) + (R + 1) * (6 * V + 31) + 3 * V + 38) (by omega)
    (HSpec.add hb6 (by subst h6; subst h5; subst h4; simp [hs3_dpB, hs3_R]; omega)) fun s7 h7 hb7 => ?_
  have hs37 : OnlyRegs s3 s7 [rBSign', rTmp1, rTmp2] := by
    subst h7; subst h6; subst h5; subst h4
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2]
  have hs7_dpB : s7.regs rASign' = dpBase := by rw [hs37.1 rASign' (by decide), hs3_dpB]
  have hs7_oW : s7.regs rBSign' = (majOutWire V0 R).val := by
    rw [houtW]; subst h7; subst h6; subst h5; subst h4; simp [hs3_dpB, hs3_R]
  -- Emit initial g2X dp(0, 0)
  refine HSpec.seq_bound (k1 := 3 * V + 20)
    (k2 := R * (R * (24 * V + 95) + 15 * V + 80) + (R + 1) * (6 * V + 31) + 18) (by omega)
    (emitGate1Prog_hspec (by decide) (by decide) hb7 (by omega) hV3) fun s8 h8 hb8 => ?_
  have hs8_N : s8.regs rN = n := by rw [h8.1 rN (by decide) (by decide), hs37.1 rN (by decide), hs03.1 rN (by decide), hN]
  have hs8_R : s8.regs rR = R := by rw [h8.1 rR (by decide) (by decide), hs37.1 rR (by decide), hs3_R]
  have hs8_Anc0 : s8.regs rAnc0 = 4 * h + 3 := by
    rw [h8.1 rAnc0 (by decide) (by decide), hs37.1 rAnc0 (by decide), hs03.1 rAnc0 (by decide), hAnc0]
  have hs8_Thr : s8.regs rThr = thresh := by
    rw [h8.1 rThr (by decide) (by decide), hs37.1 rThr (by decide), hs03.1 rThr (by decide), hThr]
  have hs8_dpB : s8.regs rASign' = dpBase := by rw [h8.1 rASign' (by decide) (by decide), hs7_dpB]
  have hs8_oW : s8.regs rBSign' = (majOutWire V0 R).val := by rw [h8.1 rBSign' (by decide) (by decide), hs7_oW]
  -- Emit all R layers
  have hlayers : HSpec emitMajLayersProg s8
      (fun s9 =>
        (∀ r, r ∈ ([rN, rR, rThr, rAnc0, rASign', rBSign'] : List Reg) → s9.regs r = s8.regs r) ∧
        s9.mem = s8.mem ∧ s9.inp = s8.inp ∧
        s9.out = s8.out ++ ((List.finRange R).flatMap (majLayerGates V0 R)).flatMap Instr.encode)
      (R * (R * (24 * V + 95) + 15 * V + 80) + 3) V M := by
    unfold emitMajLayersProg seqList
    refine HSpec.seq_bound (k1 := 1) (k2 := R * (R * (24 * V + 95) + 15 * V + 80) + 2) (by omega)
      (HSpec.setConst hb8 (Nat.zero_le V)) fun sa ha hba => ?_
    refine HSpec.seq_bound (k1 := 1) (k2 := R * (R * (24 * V + 95) + 15 * V + 80) + 1) (by omega)
      (HSpec.lt hba (by omega)) fun sb hb hbb => ?_
    have hsab : OnlyRegs s8 sb [rCopy, rTmp2] := by
      subst hb; subst ha
      refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2]
    refine (emitMajLayersLoop_hspec (edges := edges) hh hV3 hVwire R 0 sb hbb (by omega)
      (by rw [hsab.1 rN (by decide), hs8_N]) (by rw [hsab.1 rR (by decide), hs8_R])
      (by rw [hsab.1 rAnc0 (by decide), hs8_Anc0]) (by rw [hsab.1 rASign' (by decide), hs8_dpB])
      (by subst hb; subst ha; simp) (by subst hb; subst ha; simp [hs8_R])).weaken ?_ le_rfl le_rfl le_rfl
    intro sc hc _
    refine ⟨fun r hr => ?_, hc.2.1.trans hsab.2.1, hc.2.2.1.trans hsab.2.2.1,
      by rw [hc.2.2.2, hsab.2.2.2, List.drop_zero, list_flatMap_flatMap]⟩
    rw [hc.1 r hr]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> exact hsab.1 _ (by decide)
  refine HSpec.seq_bound (k1 := R * (R * (24 * V + 95) + 15 * V + 80) + 3)
    (k2 := (R + 1) * (6 * V + 31) + 15) (by omega) hlayers fun s9 h9 hb9 => ?_
  have hs9_R : s9.regs rR = R := by rw [h9.1 rR (by simp), hs8_R]
  have hs9_Thr : s9.regs rThr = thresh := by rw [h9.1 rThr (by simp), hs8_Thr]
  have hs9_dpB : s9.regs rASign' = dpBase := by rw [h9.1 rASign' (by simp), hs8_dpB]
  have hs9_oW : s9.regs rBSign' = (majOutWire V0 R).val := by rw [h9.1 rBSign' (by simp), hs8_oW]
  -- Emit readout loop
  unfold emitMajReadoutProg seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := (R + 1) * (6 * V + 31) + 14) (by omega)
    (HSpec.setConst hb9 (by omega)) fun s10 h10 hb10 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := (R + 1) * (6 * V + 31) + 13) (by omega)
    (HSpec.add hb10 (by subst h10; simp [hs9_R]; omega)) fun s11 h11 hb11 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := (R + 1) * (6 * V + 31) + 12) (by omega)
    (HSpec.mul hb11 (by subst h11; subst h10; simp [hs9_R]; nlinarith)) fun s12 h12 hb12 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := (R + 1) * (6 * V + 31) + 11) (by omega)
    (HSpec.add hb12 (by subst h12; subst h11; subst h10; simp [hs9_dpB, hs9_R]; nlinarith)) fun s13 h13 hb13 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := (R + 1) * (6 * V + 31) + 10) (by omega)
    (HSpec.copy hb13) fun s14 h14 hb14 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := (R + 1) * (6 * V + 31) + 9) (by omega)
    (HSpec.lt hb14 (by omega)) fun s15 h15 hb15 => ?_
  have hs915 : OnlyRegs s9 s15 [rEdge, rU, rV, rTmp1, rTmp2, rTmp3] := by
    subst h15; subst h14; subst h13; subst h12; subst h11; subst h10
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rcases hr with ⟨h1', h2', h3', h4', h5', h6'⟩
    simp [RAMState.setReg, Function.update_of_ne, h1', h2', h3', h4', h5', h6']
  have hs15_U : s15.regs rU = dpBase + R * (R + 1) := by
    subst h15; subst h14; subst h13; subst h12; subst h11; subst h10; simp [hs9_dpB, hs9_R]
  have hs15_V : s15.regs rV = R + 1 := by
    subst h15; subst h14; subst h13; subst h12; subst h11; subst h10; simp [hs9_R]
  have hs15_oW : s15.regs rBSign' = (majOutWire V0 R).val := by rw [hs915.1 rBSign' (by decide), hs9_oW]
  have hs15_Edge : s15.regs rEdge = thresh := by
    subst h15; subst h14; subst h13; subst h12; subst h11; subst h10; simp [hs9_Thr]
  have hs15_T2 : s15.regs rTmp2 = if thresh < R + 1 then 1 else 0 := by
    subst h15; subst h14; subst h13; subst h12; subst h11; subst h10; simp [hs9_Thr, hs9_R]
  refine (emitMajReadoutLoop_hspec (edges := edges) hh hV3 hVwire (R + 1 - thresh) thresh s15 hb15
    (by omega) hs15_U hs15_V hs15_oW hs15_Edge hs15_T2).weaken ?_
    (by have : (R + 1 - thresh) * (6 * V + 31) ≤ (R + 1) * (6 * V + 31) := Nat.mul_le_mul_right _ (by omega)
        omega) le_rfl le_rfl
  intro sf hf _
  refine ⟨hf.1.trans (hs915.2.1.trans (h9.2.1.trans (h8.2.1.trans (hs37.2.1.trans hs03.2.1)))),
    hf.2.1.trans (hs915.2.2.1.trans (h9.2.2.1.trans (h8.2.2.1.trans (hs37.2.2.1.trans hs03.2.2.1)))), ?_⟩
  rw [hf.2.2, hs915.2.2.2, h9.2.2.2, h8.2.2.2, hs37.2.2.2, hs03.2.2.2, hs7_dpB]
  -- Match readout encoding with `majReadoutGates V0 R thresh`
  have hreadout : (majReadoutGates V0 R thresh).flatMap Instr.encode =
      (List.range' thresh (R + 1 - thresh) 1).flatMap fun q =>
        encNat 1 ++ encNat (dpBase + R * (R + 1) + q) ++ encNat (majOutWire V0 R).val := by
    unfold majReadoutGates
    rw [List.flatMap_map]
    have hfilt : ((List.finRange (R + 1)).filter fun k => decide (thresh ≤ k.val)).map Fin.val =
        List.range' thresh (R + 1 - thresh) 1 := by
      have h1 : ∀ (m : ℕ),
          ((List.finRange m).filter fun k => decide (thresh ≤ k.val)).map Fin.val =
            List.range' thresh (m - thresh) 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.finRange_succ_last, List.filter_append, List.map_append, List.filter_map, List.map_map]
          have hleft : List.map (Fin.val ∘ Fin.castSucc)
              (List.filter ((fun k => decide (thresh ≤ k.val)) ∘ Fin.castSucc) (List.finRange m)) =
              List.range' thresh (m - thresh) 1 := by
            simp only [Function.comp_def, Fin.val_castSucc]; exact ih
          rw [hleft]
          simp only [List.filter_cons, List.filter_nil, Fin.val_last]
          by_cases htm : thresh ≤ m
          · simp only [htm, decide_true, ↓reduceIte, List.map_cons, List.map_nil]
            have hsub : m + 1 - thresh = (m - thresh) + 1 := by omega
            rw [hsub, List.range'_concat]; simp [show thresh + (m - thresh) = m by omega]
          · simp only [htm, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.append_nil]
            have h0a : m - thresh = 0 := by omega
            have h0b : m + 1 - thresh = 0 := by omega
            rw [h0a, h0b]
      exact h1 (R + 1)
    rw [← hfilt, List.flatMap_map]
    congr 1; funext k
    simp only [Function.comp_apply, g2CNOT_encode, majDpWire_val, Fin.val_last]
    simp [V0, singletVerifierG2, dpBase, Nat.add_assoc]
  unfold majPostGates
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    g2X_encode, hdp00, hreadout, List.append_assoc]
  rfl

/-! ### 5.6: Full `qmcGenProg` and `PolyTimeComputable` Proof -/

def qmcGenMainProg : RAMProg 40 :=
  seqList [emitHeaderProg, emitAllCopiesProg, emitMajPostProg]

def qmcGenDispatchProg : RAMProg 40 :=
  seqList [
    .setConst rTmp1 1,
    .eq rMode rTmp1 rTmp2,
    .ifNz rTmp2 emitTrivAcceptProg
      (.ifNz rMode qmcGenMainProg emitTrivRejectProg)
  ]

def qmcGenProg : RAMProg 40 :=
  seqList [
    parseRawTriProg,
    .ifNz rOk
      (seqList [countEdgesProg true, computeQMAParamsProg, qmcGenDispatchProg])
      emitTrivRejectProg
  ]

private lemma rawEdges_length_le_sq (sites : List (ℕ × ℕ)) :
    (rawEdges sites).length ≤ sites.length * sites.length := by
  unfold rawEdges
  rw [List.length_flatMap]
  calc ((List.range sites.length).map fun i =>
          (((List.range sites.length).filter fun j =>
            decide (i < j) &&
            triAdjNat (sites.getD i (0, 0)).1 (sites.getD i (0, 0)).2
              (sites.getD j (0, 0)).1 (sites.getD j (0, 0)).2).map fun j => (i, j)).length).sum
      ≤ ((List.range sites.length).map fun _ => sites.length).sum := by
        apply List.sum_le_sum; intro i _
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans (by simp)
    _ = sites.length * sites.length := by simp

private lemma qmcGenMain_hspec (sites : List (ℕ × ℕ)) (h R thresh g0 L1 : ℕ)
    (hh : 1 ≤ h) (hthr : thresh ≤ R + 1)
    (hm_le : (rawEdgeFins sites).length ≤ 2 * L1) (hh_le : h ≤ 2 * L1) (hR_le : R ≤ 256 * L1 ^ 4)
    (hL1_pos : 1 ≤ L1) (hn_le : sites.length ≤ L1)
    {s : RAMState 40} (hs : ValBounded s (300000 * L1 ^ 8) (6 * L1))
    (hN : s.regs rN = sites.length) (hE : s.regs rE = (rawEdgeFins sites).length)
    (hH : s.regs rH = h) (hR : s.regs rR = R) (hAnc0 : s.regs rAnc0 = 4 * h + 3)
    (hThr : s.regs rThr = thresh) (hG0 : s.regs rG0 = g0)
    (hg0_eq : g0 = (singletVerifierG2 sites.length (rawEdgeFins sites) h hh).gates.length)
    (hV_wire : R * sites.length + R * (4 * h + 3) + (R + 1) * (R + 1) + 1 ≤ 300000 * L1 ^ 8)
    (hV_gates : R * g0 + 1 + R * (3 * R + 2) + (R + 1) ≤ 300000 * L1 ^ 8)
    (hmem : MemStoresEdges s.mem sites.length (rawEdges sites)) (hout : s.out = []) :
    HSpec qmcGenMainProg s
      (fun s' => s'.out = (thresholdVerifierG2 (singletVerifierG2 sites.length (rawEdgeFins sites) h hh) R thresh).encode)
      (899998999980 * L1 ^ 16) (300000 * L1 ^ 8) (6 * L1) := by
  set V := 300000 * L1 ^ 8
  set M := 6 * L1
  set edges := rawEdgeFins sites
  set m := edges.length
  set V0 := singletVerifierG2 sites.length edges h hh
  have hL1_pow : ∀ a b : ℕ, a ≤ b → L1 ^ a ≤ L1 ^ b := fun a b hab => Nat.pow_le_pow_right hL1_pos hab
  have h1_4 : 1 ≤ L1 ^ 4 := Nat.one_le_pow _ _ hL1_pos
  have h1_8 : 1 ≤ L1 ^ 8 := Nat.one_le_pow _ _ hL1_pos
  have h1_16 : 1 ≤ L1 ^ 16 := Nat.one_le_pow _ _ hL1_pos
  have hL1_1_2 : L1 ≤ L1 ^ 2 := by simpa using hL1_pow 1 2 (by omega)
  have hL1_1_8 : L1 ≤ L1 ^ 8 := by simpa using hL1_pow 1 8 (by omega)
  have hL1_4_8 : L1 ^ 4 ≤ L1 ^ 8 := hL1_pow 4 8 (by omega)
  have hL1_8_16 : L1 ^ 8 ≤ L1 ^ 16 := hL1_pow 8 16 (by omega)
  have hL1_14_16 : L1 ^ 14 ≤ L1 ^ 16 := hL1_pow 14 16 (by omega)
  have hV_ge3 : 3 ≤ V := by dsimp [V]; omega
  unfold qmcGenMainProg seqList
  -- Step A: emitHeaderProg
  refine HSpec.seq_bound (k1 := 12 * V + 60) (k2 := 890000000000 * L1 ^ 16)
    (by dsimp [V]; omega)
    (emitHeaderProg_hspec (edges := edges) hh hthr hs hN hR hAnc0 hThr hG0 hg0_eq
      ⟨hV_wire, by omega, hV_ge3⟩) fun s5 h5 hb5 => ?_
  -- Step B: emitAllCopiesProg
  have hcopy_steps :
      R * (h * (6 * V + 33) + m * ((48 * h + 42) * V + 290 * h + 300) + 21 * V + 120) + 3 ≤
        200000000000 * L1 ^ 16 := by
    have hinner1 : h * (6 * V + 33) ≤ 14 * L1 * V := by
      have : 6 * V + 33 ≤ 7 * V := by dsimp [V]; omega
      calc h * (6 * V + 33) ≤ (2 * L1) * (7 * V) := Nat.mul_le_mul hh_le this
        _ = 14 * L1 * V := by ring
    have hinner2 : m * ((48 * h + 42) * V + 290 * h + 300) ≤ 300 * L1 ^ 2 * V := by
      have hA : (48 * h + 42) * V + 290 * h + 300 ≤ 150 * L1 * V := by
        have h48 : 48 * h + 42 ≤ 140 * L1 := by omega
        have h290 : 290 * h + 300 ≤ 10 * L1 * V := by
          have h1' : 290 * h + 300 ≤ 1000 * L1 := by omega
          have h2' : 1000 ≤ 10 * V := by dsimp [V]; omega
          calc 290 * h + 300 ≤ 1000 * L1 := h1'
            _ ≤ (10 * V) * L1 := Nat.mul_le_mul_right L1 h2'
            _ = 10 * L1 * V := by ring
        have hmul : (48 * h + 42) * V ≤ 140 * L1 * V := by
          calc (48 * h + 42) * V ≤ (140 * L1) * V := Nat.mul_le_mul_right V h48
            _ = 140 * L1 * V := by ring
        have hsum : 140 * L1 * V + 10 * L1 * V = 150 * L1 * V := by ring
        omega
      calc m * ((48 * h + 42) * V + 290 * h + 300) ≤ (2 * L1) * (150 * L1 * V) :=
            Nat.mul_le_mul hm_le hA
        _ = 300 * L1 ^ 2 * V := by ring
    have hcopy1 : h * (6 * V + 33) + m * ((48 * h + 42) * V + 290 * h + 300) + 21 * V + 120 ≤
        400 * L1 ^ 2 * V := by
      have h1_2 : 1 ≤ L1 ^ 2 := Nat.one_le_pow _ _ hL1_pos
      have hc1 : 14 * L1 * V ≤ 14 * L1 ^ 2 * V := by
        calc 14 * L1 * V = 14 * V * L1 := by ring
          _ ≤ 14 * V * L1 ^ 2 := Nat.mul_le_mul_left _ hL1_1_2
          _ = 14 * L1 ^ 2 * V := by ring
      have hc2 : 21 * V + 120 ≤ 30 * L1 ^ 2 * V := by
        have h21 : 21 * V + 120 ≤ 30 * V := by dsimp [V]; omega
        calc 21 * V + 120 ≤ 30 * V * 1 := by omega
          _ ≤ 30 * V * L1 ^ 2 := Nat.mul_le_mul_left _ h1_2
          _ = 30 * L1 ^ 2 * V := by ring
      have hsum : 14 * L1 ^ 2 * V + 300 * L1 ^ 2 * V + 30 * L1 ^ 2 * V ≤ 400 * L1 ^ 2 * V := by
        have : 14 * L1 ^ 2 * V + 300 * L1 ^ 2 * V + 30 * L1 ^ 2 * V = 344 * (L1 ^ 2 * V) := by ring
        have : 400 * L1 ^ 2 * V = 400 * (L1 ^ 2 * V) := by ring
        omega
      omega
    calc R * (h * (6 * V + 33) + m * ((48 * h + 42) * V + 290 * h + 300) + 21 * V + 120) + 3
        ≤ (256 * L1 ^ 4) * (400 * L1 ^ 2 * V) + 3 :=
          Nat.add_le_add_right (Nat.mul_le_mul hR_le hcopy1) 3
      _ = 102400 * L1 ^ 6 * (300000 * L1 ^ 8) + 3 := by dsimp [V]; ring
      _ = 30720000000 * L1 ^ 14 + 3 := by ring
      _ ≤ 200000000000 * L1 ^ 16 := by omega
  have hVm_ce : 2 * sites.length + 2 * (rawEdges sites).length + 2 ≤ V := by
    have : (rawEdges sites).length = m := (rawEdgeFins_length sites).symm
    dsimp [V]; omega
  have hVR_le : R + 2 ≤ V := by dsimp [V]; omega
  refine HSpec.seq_bound
    (k1 := R * (h * (6 * V + 33) + m * ((48 * h + 42) * V + 290 * h + 300) + 21 * V + 120) + 3)
    (k2 := 650000000000 * L1 ^ 16)
    (by
      calc R * (h * (6 * V + 33) + m * ((48 * h + 42) * V + 290 * h + 300) + 21 * V + 120) + 3 +
            650000000000 * L1 ^ 16
          ≤ 200000000000 * L1 ^ 16 + 650000000000 * L1 ^ 16 := Nat.add_le_add_right hcopy_steps _
        _ ≤ 890000000000 * L1 ^ 16 := by omega)
    (emitAllCopiesProg_hspec (sites := sites) hh hb5 hV_ge3 (by omega) hVm_ce hVR_le
      (by rw [h5.1 rN (by decide) (by decide) (by decide) (by decide) (by decide), hN])
      (by rw [h5.1 rE (by decide) (by decide) (by decide) (by decide) (by decide), hE])
      (by rw [h5.1 rH (by decide) (by decide) (by decide) (by decide) (by decide), hH])
      (by rw [h5.1 rR (by decide) (by decide) (by decide) (by decide) (by decide), hR])
      (by rw [h5.1 rAnc0 (by decide) (by decide) (by decide) (by decide) (by decide), hAnc0])
      (by rw [h5.2.1]; exact hmem)) fun s6 h6 hb6 => ?_
  -- Step C: emitMajPostProg
  have hpost_steps :
      R * (R * (24 * V + 95) + 15 * V + 80) + (R + 1) * (6 * V + 31) + 3 * V + 45 ≤
        650000000000 * L1 ^ 16 := by
    have h24 : 24 * V + 95 ≤ 25 * V := by dsimp [V]; omega
    have hlayer : R * (24 * V + 95) + 15 * V + 80 ≤ 6500 * L1 ^ 4 * V := by
      have h1' : R * (24 * V + 95) ≤ 6400 * L1 ^ 4 * V := by
        calc R * (24 * V + 95) ≤ (256 * L1 ^ 4) * (25 * V) := Nat.mul_le_mul hR_le h24
          _ = 6400 * L1 ^ 4 * V := by ring
      have h2' : 15 * V + 80 ≤ 100 * L1 ^ 4 * V := by
        have h15 : 15 * V + 80 ≤ 100 * V := by dsimp [V]; omega
        calc 15 * V + 80 ≤ 100 * V * 1 := by omega
          _ ≤ 100 * V * L1 ^ 4 := Nat.mul_le_mul_left _ h1_4
          _ = 100 * L1 ^ 4 * V := by ring
      have hsum : 6400 * L1 ^ 4 * V + 100 * L1 ^ 4 * V = 6500 * L1 ^ 4 * V := by ring
      omega
    have hpart1 : R * (R * (24 * V + 95) + 15 * V + 80) ≤ 1700000 * L1 ^ 8 * V := by
      calc R * (R * (24 * V + 95) + 15 * V + 80)
          ≤ (256 * L1 ^ 4) * (6500 * L1 ^ 4 * V) := Nat.mul_le_mul hR_le hlayer
        _ = 1664000 * L1 ^ 8 * V := by ring
        _ ≤ 1700000 * L1 ^ 8 * V := Nat.mul_le_mul_right V (Nat.mul_le_mul_right _ (by omega))
    have hpart2 : (R + 1) * (6 * V + 31) + 3 * V + 45 ≤ 3000 * L1 ^ 8 * V := by
      have hR1 : R + 1 ≤ 257 * L1 ^ 4 := by omega
      have h6 : 6 * V + 31 ≤ 7 * V := by dsimp [V]; omega
      have hmul : (R + 1) * (6 * V + 31) ≤ 1799 * L1 ^ 4 * V := by
        calc (R + 1) * (6 * V + 31) ≤ (257 * L1 ^ 4) * (7 * V) := Nat.mul_le_mul hR1 h6
          _ = 1799 * L1 ^ 4 * V := by ring
      have h3 : 3 * V + 45 ≤ 10 * L1 ^ 4 * V := by
        have h3' : 3 * V + 45 ≤ 10 * V := by dsimp [V]; omega
        calc 3 * V + 45 ≤ 10 * V * 1 := by omega
          _ ≤ 10 * V * L1 ^ 4 := Nat.mul_le_mul_left _ h1_4
          _ = 10 * L1 ^ 4 * V := by ring
      have h4' : (R + 1) * (6 * V + 31) + 3 * V + 45 ≤ 3000 * L1 ^ 4 * V := by
        have : 1799 * L1 ^ 4 * V + 10 * L1 ^ 4 * V = 1809 * (L1 ^ 4 * V) := by ring
        have : 3000 * L1 ^ 4 * V = 3000 * (L1 ^ 4 * V) := by ring
        omega
      calc (R + 1) * (6 * V + 31) + 3 * V + 45
          ≤ 3000 * V * L1 ^ 4 := by rw [show 3000 * V * L1 ^ 4 = 3000 * L1 ^ 4 * V by ring]; exact h4'
        _ ≤ 3000 * V * L1 ^ 8 := Nat.mul_le_mul_left _ hL1_4_8
        _ = 3000 * L1 ^ 8 * V := by ring
    calc R * (R * (24 * V + 95) + 15 * V + 80) + (R + 1) * (6 * V + 31) + 3 * V + 45
        ≤ 1700000 * L1 ^ 8 * V + 3000 * L1 ^ 8 * V := by omega
      _ = 1703000 * L1 ^ 8 * (300000 * L1 ^ 8) := by dsimp [V]; ring
      _ = 510900000000 * L1 ^ 16 := by ring
      _ ≤ 650000000000 * L1 ^ 16 := by omega
  refine (emitMajPostProg_hspec (edges := edges) hh hthr hb6 hV_ge3 (by omega)
    (by rw [h6.1 rN (by simp), h5.1 rN (by decide) (by decide) (by decide) (by decide) (by decide), hN])
    (by rw [h6.1 rR (by simp), h5.1 rR (by decide) (by decide) (by decide) (by decide) (by decide), hR])
    (by rw [h6.1 rAnc0 (by simp), h5.1 rAnc0 (by decide) (by decide) (by decide) (by decide) (by decide), hAnc0])
    (by rw [h6.1 rThr (by simp), h5.1 rThr (by decide) (by decide) (by decide) (by decide) (by decide), hThr])).weaken
    ?_ hpost_steps le_rfl le_rfl
  intro sf hf _
  rw [hf.2.2, h6.2.2.2, h5.2.2.2, hout, List.nil_append]
  unfold Verifier.encode encodeGates
  change encNat (thresholdVerifierG2 V0 R thresh).proofQubits ++
    encNat (thresholdVerifierG2 V0 R thresh).ancillaQubits ++
    encNat (thresholdVerifierG2 V0 R thresh).output.val ++
    encNat (thresholdVerifierG2 V0 R thresh).gates.length ++
    (majParallelGates V0 R).flatMap Instr.encode ++
    (majPostGates V0 R thresh).flatMap Instr.encode =
    encNat (thresholdVerifierG2 V0 R thresh).proofQubits ++
    encNat (thresholdVerifierG2 V0 R thresh).ancillaQubits ++
    encNat (thresholdVerifierG2 V0 R thresh).output.val ++
    (encNat (thresholdVerifierG2 V0 R thresh).gates.length ++
      (majParallelGates V0 R ++ majPostGates V0 R thresh).flatMap Instr.encode)
  simp only [List.flatMap_append, List.append_assoc]

private lemma qmcGenValid_hspec (inst : RawTriInstance) (L : ℕ)
    (hLen : inst.sites.length ≤ L) (hAN : inst.aNum ≤ L) (hBN : inst.bNum ≤ L) (hD : inst.denom ≤ L)
    (hSite : ∀ p ∈ inst.sites, p.1 ≤ L ∧ p.2 ≤ L)
    {s : RAMState 40} (hs : ValBounded s (300000 * (L + 1) ^ 8) (6 * (L + 1)))
    (hN : s.regs rN = inst.sites.length) (hAS : s.regs rASign = inst.aSign.toNat)
    (hANr : s.regs rANum = inst.aNum) (hBS : s.regs rBSign = inst.bSign.toNat)
    (hBNr : s.regs rBNum = inst.bNum) (hDr : s.regs rDenom = inst.denom)
    (hsites : MemStoresSites s.mem inst.sites) (hout : s.out = []) :
    let V := 300000 * (L + 1) ^ 8
    let M := 6 * (L + 1)
    HSpec (seqList [countEdgesProg true, computeQMAParamsProg, qmcGenDispatchProg]) s
      (fun s' => s'.out = (qmcVerifierG2 (encodeRawTriInstance inst)).encode)
      (900000000000 * (L + 1) ^ 16) V M := by
  dsimp only
  set L1 := L + 1
  set V := 300000 * L1 ^ 8
  set M := 6 * L1
  have hL1_pos : 1 ≤ L1 := by omega
  have hL1_pow : ∀ a b : ℕ, a ≤ b → L1 ^ a ≤ L1 ^ b := fun a b hab => Nat.pow_le_pow_right hL1_pos hab
  have h1_2 : 1 ≤ L1 ^ 2 := Nat.one_le_pow _ _ hL1_pos
  have h1_4 : 1 ≤ L1 ^ 4 := Nat.one_le_pow _ _ hL1_pos
  have h1_8 : 1 ≤ L1 ^ 8 := Nat.one_le_pow _ _ hL1_pos
  have h1_16 : 1 ≤ L1 ^ 16 := Nat.one_le_pow _ _ hL1_pos
  have hL1_1_2 : L1 ≤ L1 ^ 2 := by simpa using hL1_pow 1 2 (by omega)
  have hL1_1 : L1 ≤ L1 ^ 8 := by simpa using hL1_pow 1 8 (by omega)
  have hL1_2 : L1 ^ 2 ≤ L1 ^ 8 := hL1_pow 2 8 (by omega)
  have hL1_4 : L1 ^ 4 ≤ L1 ^ 8 := hL1_pow 4 8 (by omega)
  have hL1_5 : L1 ^ 5 ≤ L1 ^ 8 := hL1_pow 5 8 (by omega)
  have hL1_6 : L1 ^ 6 ≤ L1 ^ 8 := hL1_pow 6 8 (by omega)
  have hV_ge3 : 3 ≤ V := by dsimp [V]; omega
  set m := (rawEdgeFins inst.sites).length
  have hm_eq : m = (rawEdges inst.sites).length := rawEdgeFins_length inst.sites
  -- Bounds for countEdgesProg
  have hn_sq : inst.sites.length * inst.sites.length ≤ L1 ^ 2 := by
    calc inst.sites.length * inst.sites.length ≤ L1 * L1 := Nat.mul_le_mul (by omega) (by omega)
      _ = L1 ^ 2 := by ring
  have hVn_ce : inst.sites.length * inst.sites.length + 6 * inst.sites.length + 2 ≤ V := by
    dsimp [V]; omega
  have hVsite : ∀ p ∈ inst.sites, p.1 + 1 ≤ V ∧ p.2 + 1 ≤ V := fun p hp => by
    obtain ⟨h1, h2⟩ := hSite p hp
    dsimp [V]; constructor <;> omega
  have hce_steps : inst.sites.length * (80 * inst.sites.length + 14) + 4 ≤ 100 * L1 ^ 2 := by
    nlinarith
  unfold seqList
  -- 1. countEdgesProg true
  refine HSpec.seq_bound (k1 := inst.sites.length * (80 * inst.sites.length + 14) + 4)
    (k2 := 899999999000 * L1 ^ 16)
    (by have : L1 ^ 2 ≤ L1 ^ 16 := hL1_pow 2 16 (by omega); omega)
    (countEdgesProg_hspec true inst.sites hs hVsite hVn_ce (by dsimp [M]; omega) hN hsites)
    fun s1 h1 hb1 => ?_
  obtain ⟨hs1_keep, _, hs1_out, hs1_E, _, hs1_edges⟩ := h1
  have hs1_out0 : s1.out = [] := hs1_out.trans hout
  have hs1_N : s1.regs rN = inst.sites.length := by rw [hs1_keep rN (by simp), hN]
  have hs1_E' : s1.regs rE = m := hs1_E.trans hm_eq.symm
  have hs1_AS : s1.regs rASign = inst.aSign.toNat := by rw [hs1_keep rASign (by simp), hAS]
  have hs1_AN : s1.regs rANum = inst.aNum := by rw [hs1_keep rANum (by simp), hANr]
  have hs1_BS : s1.regs rBSign = inst.bSign.toNat := by rw [hs1_keep rBSign (by simp), hBS]
  have hs1_BN : s1.regs rBNum = inst.bNum := by rw [hs1_keep rBNum (by simp), hBNr]
  have hs1_D : s1.regs rDenom = inst.denom := by rw [hs1_keep rDenom (by simp), hDr]
  -- Basic bounds for computeQMAParamsProg
  have hV_basic : 2 * inst.sites.length + 4 ≤ V ∧ 2 * inst.sites.length * inst.denom + 4 ≤ V := by
    have hnd : 2 * inst.sites.length * inst.denom ≤ 2 * L1 ^ 2 := by
      calc 2 * inst.sites.length * inst.denom = 2 * (inst.sites.length * inst.denom) := by ring
        _ ≤ 2 * (L1 * L1) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega))
        _ = 2 * L1 ^ 2 := by ring
    dsimp [V]; constructor <;> omega
  -- Main-branch bounds (when qmcMode inst m = 2)
  have hmain_bounds : qmcMode inst m = 2 →
      let h := chooseH m
      let K := 4 ^ h
      let D := K * inst.denom
      let R := 4 * D * D
      let zCnt := totalZeroBits (2 * h) 0 m
      let g0 := h + 2 * zCnt + m * (4 * h + 4) + 3
      m ≤ 2 * inst.sites.length ∧ h ≤ 2 * L1 ∧ R ≤ 256 * L1 ^ 4 ∧
      R * inst.sites.length + R * (4 * h + 3) + (R + 1) * (R + 1) + 1 ≤ V ∧
      R * g0 + 1 + R * (3 * R + 2) + (R + 1) ≤ V ∧
      4 * m + 4 ≤ V ∧ 4 * D * D ≤ V ∧ g0 ≤ V ∧ m * (2 * h) + m + 2 ≤ V := by
    intro hm2
    have hm_le_2n : m ≤ 2 * inst.sites.length := by
      unfold qmcMode at hm2
      split_ifs at hm2 <;> omega
    have hch := chooseH_props m
    set h := chooseH m
    set K := 4 ^ h
    set D := K * inst.denom
    set R := 4 * D * D
    set zCnt := totalZeroBits (2 * h) 0 m
    set g0 := h + 2 * zCnt + m * (4 * h + 4) + 3
    have hh_le : h ≤ 2 * L1 := by omega
    have hK_le : K ≤ 8 * L1 := by omega
    have hD_le : D ≤ 8 * L1 ^ 2 := by
      calc D = K * inst.denom := rfl
        _ ≤ (8 * L1) * L1 := Nat.mul_le_mul hK_le (by omega)
        _ = 8 * L1 ^ 2 := by ring
    have hR_le : R ≤ 256 * L1 ^ 4 := by
      calc R = 4 * D * D := rfl
        _ ≤ 4 * (8 * L1 ^ 2) * (8 * L1 ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hD_le) hD_le
        _ = 256 * L1 ^ 4 := by ring
    have hz_le : zCnt ≤ 8 * L1 ^ 2 := by
      calc zCnt ≤ m * (2 * h) := totalZeroBits_le (2 * h) 0 m
        _ ≤ (2 * L1) * (4 * L1) := Nat.mul_le_mul (by omega) (by omega)
        _ = 8 * L1 ^ 2 := by ring
    have h4h4_m : m * (4 * h + 4) ≤ 20 * L1 ^ 2 := by
      have : 4 * h + 4 ≤ 10 * L1 := by omega
      calc m * (4 * h + 4) ≤ (2 * L1) * (10 * L1) := Nat.mul_le_mul (by omega) this
        _ = 20 * L1 ^ 2 := by ring
    have hg0_le : g0 ≤ 40 * L1 ^ 2 := by dsimp only [g0]; omega
    have hRn : R * inst.sites.length ≤ 256 * L1 ^ 5 := by
      calc R * inst.sites.length ≤ (256 * L1 ^ 4) * L1 := Nat.mul_le_mul hR_le (by omega)
        _ = 256 * L1 ^ 5 := by ring
    have hRanc : R * (4 * h + 3) ≤ 2560 * L1 ^ 5 := by
      have : 4 * h + 3 ≤ 10 * L1 := by omega
      calc R * (4 * h + 3) ≤ (256 * L1 ^ 4) * (10 * L1) := Nat.mul_le_mul hR_le this
        _ = 2560 * L1 ^ 5 := by ring
    have hR1sq : (R + 1) * (R + 1) ≤ 66049 * L1 ^ 8 := by
      have hR1 : R + 1 ≤ 257 * L1 ^ 4 := by omega
      calc (R + 1) * (R + 1) ≤ (257 * L1 ^ 4) * (257 * L1 ^ 4) := Nat.mul_le_mul hR1 hR1
        _ = 66049 * L1 ^ 8 := by ring
    have hRg0 : R * g0 ≤ 10240 * L1 ^ 6 := by
      calc R * g0 ≤ (256 * L1 ^ 4) * (40 * L1 ^ 2) := Nat.mul_le_mul hR_le hg0_le
        _ = 10240 * L1 ^ 6 := by ring
    have hR3R2 : R * (3 * R + 2) ≤ 200000 * L1 ^ 8 := by
      have h3R2 : 3 * R + 2 ≤ 770 * L1 ^ 4 := by omega
      calc R * (3 * R + 2) ≤ (256 * L1 ^ 4) * (770 * L1 ^ 4) := Nat.mul_le_mul hR_le h3R2
        _ = 197120 * L1 ^ 8 := by ring
        _ ≤ 200000 * L1 ^ 8 := by omega
    have hm2h : m * (2 * h) ≤ 8 * L1 ^ 2 := by
      calc m * (2 * h) ≤ (2 * L1) * (4 * L1) := Nat.mul_le_mul (by omega) (by omega)
        _ = 8 * L1 ^ 2 := by ring
    refine ⟨hm_le_2n, hh_le, hR_le, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change R * inst.sites.length + R * (4 * h + 3) + (R + 1) * (R + 1) + 1 ≤ V; dsimp only [V]; omega
    · change R * g0 + 1 + R * (3 * R + 2) + (R + 1) ≤ V; dsimp only [V]; omega
    · dsimp only [V]; omega
    · change R ≤ V; dsimp only [V]; omega
    · change g0 ≤ V; dsimp only [V]; omega
    · change m * (2 * h) + m + 2 ≤ V; dsimp only [V]; omega
  -- 2. computeQMAParamsProg
  have hparam_steps : 6 * m + m * (24 * chooseH m + 9) + 70 ≤ 1000 * L1 ^ 4 := by
    have hm_le_L2 : m ≤ L1 ^ 2 := (hm_eq ▸ rawEdges_length_le_sq inst.sites).trans hn_sq
    have hh_le_L2 : chooseH m ≤ L1 ^ 2 + 1 := by have := (chooseH_props m).2.2.2; omega
    have hprod : m * (24 * chooseH m + 9) ≤ 60 * L1 ^ 4 := by
      have h1' : 24 * chooseH m + 9 ≤ 60 * L1 ^ 2 := by omega
      calc m * (24 * chooseH m + 9) ≤ L1 ^ 2 * (60 * L1 ^ 2) := Nat.mul_le_mul hm_le_L2 h1'
        _ = 60 * L1 ^ 4 := by ring
    have : L1 ^ 2 ≤ L1 ^ 4 := hL1_pow 2 4 (by omega)
    omega
  refine HSpec.seq_bound (k1 := 6 * m + m * (24 * chooseH m + 9) + 70)
    (k2 := 899999000000 * L1 ^ 16)
    (by have : L1 ^ 4 ≤ L1 ^ 16 := hL1_pow 4 16 (by omega); omega)
    (computeQMAParamsProg_hspec inst m hb1 hs1_N hs1_E' hs1_AS hs1_AN hs1_BS hs1_BN hs1_D hV_basic
      (fun hm2 => let hb := hmain_bounds hm2; ⟨hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2⟩))
    fun s2 h2 hb2 => ?_
  obtain ⟨hs2_keep, hs2_mem, _, hs2_out, hs2_mode, hs2_main⟩ := h2
  have hs2_out0 : s2.out = [] := hs2_out.trans hs1_out0
  -- 3. qmcGenDispatchProg
  unfold qmcGenDispatchProg seqList
  refine HSpec.seq_bound (k1 := 1) (k2 := 899998999999 * L1 ^ 16) (by omega)
    (HSpec.setConst hb2 (by omega)) fun s3 h3 hb3 => ?_
  refine HSpec.seq_bound (k1 := 1) (k2 := 899998999998 * L1 ^ 16) (by omega)
    (HSpec.eq hb3 (by omega)) fun s4 h4 hb4 => ?_
  have hs24 : OnlyRegs s2 s4 [rTmp1, rTmp2] := by
    subst h4; subst h3
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [RAMState.setReg, Function.update_of_ne, hr.1, hr.2]
  have hs4_mode : s4.regs rMode = qmcMode inst m := by rw [hs24.1 rMode (by decide), hs2_mode]
  have hs4_t2 : s4.regs rTmp2 = if qmcMode inst m = 1 then 1 else 0 := by
    subst h4; subst h3; simp [hs2_mode]
  have hs4_out0 : s4.out = [] := hs24.2.2.2.trans hs2_out0
  have hqmc_enc :
      qmcVerifierG2 (encodeRawTriInstance inst) =
        if qmcMode inst m = 0 then trivRejectVerifier
        else if qmcMode inst m = 1 then trivAcceptVerifier
        else
          let h := chooseH m
          let K := 4 ^ h
          let Ap := if inst.aSign then 0 else inst.aNum
          let Bp := min (m * inst.denom) inst.bNum
          let D := K * inst.denom
          let R := 4 * D * D
          let thresh := 2 * D * (Ap + Bp)
          thresholdVerifierG2 (singletVerifierG2 inst.sites.length (rawEdgeFins inst.sites) h (chooseH_props m).1) R thresh := by
    unfold qmcVerifierG2 qmcMode
    rw [decode_encodeRawTriInstance]
    dsimp only
    by_cases h1' : inst.denom = 0
    · simp [h1']
    · by_cases h2' : 2 * inst.sites.length < m
      · simp [h1', h2', m]
      · by_cases h3' : (inst.bSign || inst.bNum == 0) = true
        · simp [h1', h2', h3', m]
        · by_cases h4' : (!inst.aSign && m * inst.denom ≤ inst.aNum) = true
          · simp [h1', h2', h3', h4', m]
          · by_cases h5' : (!inst.aSign && inst.bNum ≤ inst.aNum) = true
            · simp [h1', h2', h3', h4', h5', m]
            · by_cases h6' : m = 0
              · simp [h1', h2', h3', h4', h5', h6', m]
              · simp [h1', h2', h3', h4', h5', h6', m]
  by_cases hm1 : qmcMode inst m = 1
  · have hc : s4.regs rTmp2 ≠ 0 := by rw [hs4_t2, hm1]; simp
    refine (HSpec.ifNz_true rTmp2 _ _ hc (emitTrivAcceptProg_hspec hb4 (by omega))).weaken ?_
      (by omega) le_rfl le_rfl
    intro sf hf _
    rw [hf, hs4_out0, List.nil_append, hqmc_enc, if_neg (by omega), if_pos hm1]
  · have hc : s4.regs rTmp2 = 0 := by rw [hs4_t2]; simp [hm1]
    refine (HSpec.ifNz_false (k := 899998999990 * L1 ^ 16) rTmp2 _ _ hc ?_).weaken (fun _ h _ => h)
      (by omega) le_rfl le_rfl
    by_cases hm0 : qmcMode inst m = 0
    · have hc0 : s4.regs rMode = 0 := hs4_mode.trans hm0
      refine (HSpec.ifNz_false rMode _ _ hc0 (emitTrivRejectProg_hspec hb4 (by omega))).weaken ?_
        (by omega) le_rfl le_rfl
      intro sf hf _
      rw [hf, hs4_out0, List.nil_append, hqmc_enc, if_pos hm0]
    · have hm2 : qmcMode inst m = 2 := by
        unfold qmcMode at hm0 hm1 ⊢
        split_ifs at hm0 hm1 ⊢ <;> omega
      have hc2 : s4.regs rMode ≠ 0 := by rw [hs4_mode, hm2]; decide
      obtain ⟨hH2, _, _, _, _, hR2, hThr2, hAnc02, _, hG02⟩ := hs2_main hm2
      obtain ⟨hm_le_2n, hh_le, hR_le, hV_wire, hV_gates, _, _, _, _⟩ := hmain_bounds hm2
      set h := chooseH m
      set K := 4 ^ h
      set Ap := if inst.aSign then 0 else inst.aNum
      set Bp := min (m * inst.denom) inst.bNum
      set D := K * inst.denom
      set R := 4 * D * D
      set thresh := 2 * D * (Ap + Bp)
      have hthr_le_R : thresh ≤ R := by
        have hch := chooseH_props m
        have hAp_le_md : Ap ≤ m * inst.denom := by
          cases haS : inst.aSign with
          | true => simp [Ap, haS]
          | false =>
            have hnot_abig : ¬((!inst.aSign && m * inst.denom ≤ inst.aNum) = true) := by
              intro hbig; unfold qmcMode at hm2; split_ifs at hm2 <;> simp_all
            simp only [Ap, haS, Bool.false_eq_true, ↓reduceIte]
            simp only [haS, Bool.not_false, Bool.true_and, decide_eq_true_eq, not_le] at hnot_abig
            omega
        have hmd_le_D : m * inst.denom ≤ D := Nat.mul_le_mul_right inst.denom hch.2.1
        have hsum : Ap + Bp ≤ 2 * D := by
          have : Bp ≤ m * inst.denom := min_le_left _ _
          omega
        calc thresh = 2 * D * (Ap + Bp) := rfl
          _ ≤ 2 * D * (2 * D) := Nat.mul_le_mul_left _ hsum
          _ = 4 * D * D := by ring
      have hmem_all : MemStoresEdges s4.mem inst.sites.length (rawEdges inst.sites) := by
        rw [hs24.2.1, hs2_mem]
        have htake : (rawEdges inst.sites).take (2 * inst.sites.length) = rawEdges inst.sites :=
          List.take_of_length_le (by omega)
        simpa [htake] using hs1_edges rfl
      have hmain := qmcGenMain_hspec inst.sites h R thresh
        (h + 2 * totalZeroBits (2 * h) 0 m + m * (4 * h + 4) + 3) L1
        (chooseH_props m).1 (by omega) (by omega) hh_le hR_le hL1_pos (by omega) hb4
        (by rw [hs24.1 rN (by decide), hs2_keep rN (by simp), hs1_N])
        (by rw [hs24.1 rE (by decide), hs2_keep rE (by simp), hs1_E'])
        (by rw [hs24.1 rH (by decide), hH2])
        (by rw [hs24.1 rR (by decide), hR2])
        (by rw [hs24.1 rAnc0 (by decide), hAnc02])
        (by rw [hs24.1 rThr (by decide), hThr2])
        (by rw [hs24.1 rG0 (by decide), hG02])
        (singletVerifierG2_gates_length inst.sites.length (rawEdgeFins inst.sites) h (chooseH_props m).1).symm
        hV_wire hV_gates hmem_all hs4_out0
      refine (HSpec.ifNz_true rMode _ _ hc2 hmain).weaken ?_ (by omega) le_rfl le_rfl
      intro sf hf _
      rw [hf, hqmc_enc, if_neg hm0, if_neg hm1]

/-- The concrete `gatesG2` verifier generator `x ↦ (qmcVerifierG2 x).encode` is polynomial-time computable. -/
theorem qmcGen_polyTime : PolyTimeComputable (fun x => (qmcVerifierG2 x).encode) := by
  let pSteps : Polynomial ℕ := Polynomial.C 1000000000000 * (Polynomial.X + Polynomial.C 1) ^ 16
  let pBits : Polynomial ℕ := Polynomial.C 300000 * (Polynomial.X + Polynomial.C 1) ^ 8
  let pMem : Polynomial ℕ := Polynomial.C 6 * (Polynomial.X + Polynomial.C 1)
  refine RAMProg.polyTimeComputable qmcGenProg (fun x => (qmcVerifierG2 x).encode) pSteps pBits pMem fun x => ?_
  let L := x.length
  let V := pBits.eval L
  let M := pMem.eval L
  have hV : V = 300000 * (L + 1) ^ 8 := by
    simp [V, pBits, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hM : M = 6 * (L + 1) := by
    simp [M, pMem, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  have hS : pSteps.eval L = 1000000000000 * (L + 1) ^ 16 := by
    simp [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hL1_pos : 1 ≤ L + 1 := by omega
  have hL1_1_8 : L + 1 ≤ (L + 1) ^ 8 := by simpa using Nat.pow_le_pow_right hL1_pos (show 1 ≤ 8 by omega)
  have hL1_2_16 : (L + 1) ^ 2 ≤ (L + 1) ^ 16 := Nat.pow_le_pow_right hL1_pos (show 2 ≤ 16 by omega)
  have h1_16 : 1 ≤ (L + 1) ^ 16 := Nat.one_le_pow _ _ hL1_pos
  have hfull : HSpec qmcGenProg (RAMState.init x)
      (fun s' => s'.out = (qmcVerifierG2 x).encode)
      (pSteps.eval L) V M := by
    unfold qmcGenProg seqList
    have hparse_k : 12 * L * L + 100 * L + 120 ≤ 500 * (L + 1) ^ 2 := by
      have h1 : L * L ≤ (L + 1) ^ 2 := by
        calc L * L ≤ (L + 1) * (L + 1) := Nat.mul_le_mul (by omega) (by omega)
          _ = (L + 1) ^ 2 := by ring
      have h2 : L ≤ (L + 1) ^ 2 :=
        (show L ≤ L + 1 by omega).trans (by simpa using Nat.pow_le_pow_right hL1_pos (show 1 ≤ 2 by omega))
      nlinarith
    refine HSpec.seq_bound (k1 := 12 * L * L + 100 * L + 120) (k2 := 900000000001 * (L + 1) ^ 16)
      (by rw [hS]; omega)
      (parseRawTriProg_hspec x (by rw [hV]; omega) (by rw [hM]; omega)) fun s1 h1 hb1 => ?_
    obtain ⟨hs1_out, _, hs1_dec⟩ := h1
    cases hdec : decodeRawTriInstance x with
    | none =>
      rw [hdec] at hs1_dec
      refine (HSpec.ifNz_false rOk _ _ hs1_dec (emitTrivRejectProg_hspec hb1 (by rw [hV]; omega))).weaken
        ?_ (by omega) le_rfl le_rfl
      intro sf hf _
      rw [hf, hs1_out, List.nil_append]
      simp [qmcVerifierG2, hdec]
    | some inst =>
      rw [hdec] at hs1_dec
      obtain ⟨hok1, hN1, hAS1, hAN1, hBS1, hBN1, hD1, hmem1⟩ := hs1_dec
      obtain ⟨hLen, hAN_le, hBN_le, hD_le, hSite_le⟩ := decodeRawTriInstance_bounds hdec
      have hthn := qmcGenValid_hspec inst L hLen hAN_le hBN_le hD_le hSite_le
        (hV ▸ hM ▸ hb1) hN1 hAS1 hAN1 hBS1 hBN1 hD1 hmem1 hs1_out
      rw [← hV, ← hM] at hthn
      refine (HSpec.ifNz_true rOk _ _ (by omega) hthn).weaken ?_ (by omega) le_rfl le_rfl
      intro sf hf _
      have hdec_eq : qmcVerifierG2 x = qmcVerifierG2 (encodeRawTriInstance inst) := by
        unfold qmcVerifierG2; rw [hdec, decode_encodeRawTriInstance]
      rw [hf, hdec_eq]
  obtain ⟨s', hout, _, hex⟩ := hfull
  exact ⟨s', hout, hex⟩

end QMAGenerator

/-! ## Section 6: Final QMA Membership Theorems -/

/-- **Theorem 4**: The unit-induced QMC promise problem is in `QMA`. -/
theorem unitInducedQMC_mem_QMA :
    UnitInducedQMCProblem ∈ QMAPerfectCompleteness.Main.QMA := by
  rw [QMAPerfectCompleteness.Main.QMA, qmaClass_hp_eq_g2 (2 / 3) (1 / 3)]
  exact ⟨fun x => (qmcVerifierG2 x).encode, qmcVerifierG2, qmcGen_polyTime,
    fun _ => rfl, qmcVerifierG2_yes, qmcVerifierG2_no⟩

/-- **Theorem 3**: The unit-induced antiferromagnetic Heisenberg promise problem is in `QMA`. -/
theorem unitInducedHeisenberg_mem_QMA :
    UnitInducedHeisenbergProblem ∈ QMAPerfectCompleteness.Main.QMA := by
  obtain ⟨f, hf_poly, hf_yes, hf_no⟩ := heisenberg_reduces_qmc
  obtain ⟨gen, V, hgen_poly, hgen_eq, hV_yes, hV_no⟩ := unitInducedQMC_mem_QMA
  exact ⟨gen ∘ f, fun x => V (f x), polyTimeComputable_comp hf_poly hgen_poly,
    fun x => hgen_eq (f x), fun x hx => hV_yes (f x) (hf_yes x hx),
    fun x hx => hV_no (f x) (hf_no x hx)⟩

end QMC.QMA
