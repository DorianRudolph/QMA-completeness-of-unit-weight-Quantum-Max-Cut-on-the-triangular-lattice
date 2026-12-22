import QMC.QMA.RoutingRAM

/-!
# Polynomial-Time RAM Compilation of Section 8 Planar Triangular-Lattice Routing

Compiles the 100% flat-array routing pipeline proven equivalent to `realizeGammaPoints` in
`QMC.QMA.RoutingRAM` (`flatBuildGammaG0` → `flatSubdivideGraph` → `flatFineLiftPts` →
`shiftPointsToNat` + `encodeRawTriInstance`) into genuine Mathlib `PolyTimeComputable`
(`TM2ComputableInPolyTime`) stages via `RAMProg 32` (`QMC.QMA.PolyRAM`), composed with
`polyTimeComputable_comp`.

## Architecture
- **Part 1**: Lightweight 32-register `RTerm` / `RProg` helper library over `RAMProg 32` with
  value-bounded semantics `ExecV`, first-class `initConstArray` ROM preloading, and canonical
  budget-prefixed nat-list I/O (`encBudgetList` / `decBudgetList`).
- **Part 2 (Stage R3)**: `routingStage3Fn` — shifts `List Point` to `shiftPointsToNat` and emits
  the exact unary `encodeRawTriInstance`.
- **Part 3 (Stage R2)**: `routingStage2Fn` — runs `flatFineLiftPts` with preloaded geometry ROM.
- **Part 4 (Stage R1b)**: `routingStage1bFn` — runs `flatSubdivideGraph` with 6-bit mask ROM.
- **Part 5 (Stage R1a)**: `routingStage1aFn` — runs `flatBuildGammaG0` with tree/dimer/tile ROM.
- **Part 6 (Master Composition)**: `routingFullFn_polyTimeComputable` + exact correspondence with
  `encodeRawTriInstance ⟨realizeGammaSitesNat ..., ...⟩`.
-/

namespace QMC.QMA.RoutingCompile

open QAlgorithms.Complexity QMC.QMA QMC.QMA.PolyRAM QMC.QMA.RoutingRAM QMC.Routing QMC.Reduction

/-! ## Part 1: Value-Bounded 32-Register RAM DSL (`RTerm`, `ExecV`, `encBudgetList`) -/

/-- Exact canonical bit-length bound: `v < 2 ^ B → (bitsOfNat v).length ≤ B`. -/
lemma bitsOfNat_length_le_of_lt : ∀ {B v : ℕ}, v < 2 ^ B → (bitsOfNat v).length ≤ B
  | 0, v, hv => by
    have hv0 : v = 0 := by omega
    subst hv0; simp [bitsOfNat]
  | B + 1, 0, _ => by simp [bitsOfNat]
  | B + 1, v + 1, hv => by
    rw [bitsOfNat.eq_def]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.length_cons]
    have hdiv : (v + 1) / 2 < 2 ^ B := by
      have : 2 ^ (B + 1) = 2 * 2 ^ B := by ring
      omega
    exact Nat.succ_le_succ (bitsOfNat_length_le_of_lt hdiv)

lemma bitsOfNat_length_le_of_le_pow {v B : ℕ} (h : v ≤ 2 ^ B - 1) : (bitsOfNat v).length ≤ B := by
  apply bitsOfNat_length_le_of_lt
  have hpos : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
  omega

/-- Value-bounded RAM state invariant (avoids bit-length reasoning inside program proofs). -/
def ValBounded {R : ℕ} (s : RAMState R) (V M : ℕ) : Prop :=
  (∀ r, s.regs r ≤ V) ∧ s.mem.length ≤ M ∧ (∀ v ∈ s.mem, v ≤ V)

lemma ValBounded.mono {R : ℕ} {s : RAMState R} {V1 V2 M1 M2 : ℕ}
    (h : ValBounded s V1 M1) (hV : V1 ≤ V2) (hM : M1 ≤ M2) : ValBounded s V2 M2 :=
  ⟨fun r => (h.1 r).trans hV, h.2.1.trans hM, fun v hv => (h.2.2 v hv).trans hV⟩

lemma ValBounded.toBounded {R : ℕ} {s : RAMState R} {V M B : ℕ}
    (h : ValBounded s V M) (hB : ∀ v ≤ V, (bitsOfNat v).length ≤ B) : s.Bounded B M :=
  ⟨fun r => hB _ (h.1 r), h.2.1, fun v hv => hB _ (h.2.2 v hv)⟩

lemma ValBounded.init {R : ℕ} (x : Str) (V M : ℕ) : ValBounded (RAMState.init (R := R) x) V M :=
  ⟨fun _ => Nat.zero_le _, Nat.zero_le _, fun _ h => by simp [RAMState.init] at h⟩

@[simp] lemma setReg_mem {R : ℕ} (s : RAMState R) (r : Fin R) (v : ℕ) : (s.setReg r v).mem = s.mem := rfl
@[simp] lemma setReg_inp {R : ℕ} (s : RAMState R) (r : Fin R) (v : ℕ) : (s.setReg r v).inp = s.inp := rfl
@[simp] lemma setReg_out {R : ℕ} (s : RAMState R) (r : Fin R) (v : ℕ) : (s.setReg r v).out = s.out := rfl

lemma ValBounded.setReg {R : ℕ} {s : RAMState R} {r : Fin R} {v V M : ℕ}
    (h : ValBounded s V M) (hv : v ≤ V) : ValBounded (s.setReg r v) V M := by
  refine ⟨fun i => ?_, h.2.1, h.2.2⟩
  dsimp only [RAMState.setReg]
  by_cases hi : i = r
  · subst hi; simp [hv]
  · simp [Function.update_of_ne hi, h.1 i]

lemma ValBounded.memRead_le {R : ℕ} {s : RAMState R} {V M : ℕ}
    (h : ValBounded s V M) (i : ℕ) : memRead s.mem i ≤ V := by
  unfold memRead
  by_cases hi : i < s.mem.length
  · rw [List.getD_eq_getElem _ _ hi]; exact h.2.2 _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; exact Nat.zero_le _

lemma ValBounded.store {R : ℕ} {s : RAMState R} {addr val V M : ℕ}
    (h : ValBounded s V M) (haddr : addr < M) (hval : val ≤ V) :
    ValBounded { s with mem := memWrite s.mem addr val } V M := by
  refine ⟨h.1, ?_, ?_⟩
  · have := h.2.1; rw [memWrite_length]; omega
  · intro x hx
    rcases memWrite_mem_or s.mem addr val x hx with hx' | rfl | rfl
    · exact h.2.2 x hx'
    · exact hval
    · exact Nat.zero_le _

/-- Value-bounded execution relation for `RAMProg R`: polymorphic over any bit-bound `B` covering `≤ V`. -/
def ExecV {R : ℕ} (P : RAMProg R) (s s' : RAMState R) (steps V M : ℕ) : Prop :=
  ∀ B, (∀ v ≤ V, (bitsOfNat v).length ≤ B) → P.ExecIn s s' steps B M

lemma ExecV.mono {R : ℕ} {P : RAMProg R} {s s' : RAMState R} {k1 k2 V1 V2 M1 M2 : ℕ}
    (h : ExecV P s s' k1 V1 M1) (hk : k1 ≤ k2) (hV : V1 ≤ V2) (hM : M1 ≤ M2) :
    ExecV P s s' k2 V2 M2 := fun B hB =>
  let ⟨k, hle, hex⟩ := h B (fun v hv => hB v (hv.trans hV))
  ⟨k, hle.trans hk, hex.mono le_rfl hM⟩

lemma ExecV.seq {R : ℕ} {P Q : RAMProg R} {s sMid s' : RAMState R} {k1 k2 V M : ℕ}
    (h1 : ExecV P s sMid k1 V M) (h2 : ExecV Q sMid s' k2 V M) :
    ExecV (.seq P Q) s s' (k1 + k2) V M := fun B hB =>
  (h1 B hB).seq (h2 B hB)

lemma ExecV.skip {R : ℕ} {s : RAMState R} {V M : ℕ} (hs : ValBounded s V M) :
    ExecV (R := R) .skip s s 1 V M := fun B hB =>
  ⟨1, le_rfl, .skip (hs.toBounded hB)⟩

/-- Sequence a list of `RAMProg R` instructions. -/
def rSeq {R : ℕ} : List (RAMProg R) → RAMProg R
  | [] => .skip
  | [p] => p
  | p :: ps => .seq p (rSeq ps)

/-- 32-register convention: registers `0..23` are user registers, `24..31` are expression scratch. -/
abbrev UReg := Fin 24

def uReg (r : UReg) : Fin 32 := r.castLE (by decide)
def sReg (i : Fin 8) : Fin 32 := ⟨24 + i.val, by omega⟩

@[simp] lemma uReg_ne_sReg (r : UReg) (i : Fin 8) : uReg r ≠ sReg i := by
  intro h; have := congrArg Fin.val h; dsimp [uReg, sReg] at this; omega

@[simp] lemma sReg_ne_uReg (i : Fin 8) (r : UReg) : sReg i ≠ uReg r := (uReg_ne_sReg r i).symm

@[simp] lemma sReg_eq_iff (i j : Fin 8) : sReg i = sReg j ↔ i = j := by
  constructor
  · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp [sReg] at this; omega)
  · rintro rfl; rfl

@[simp] lemma uReg_eq_iff (a b : UReg) : uReg a = uReg b ↔ a = b := by
  constructor
  · intro h; exact Fin.ext (by simpa [uReg] using congrArg Fin.val h)
  · rintro rfl; rfl

lemma uReg_injective : Function.Injective uReg := fun _ _ h => (uReg_eq_iff _ _).mp h

/-- Arithmetic and memory-read expression language over user registers `0..23`. -/
inductive RTerm where
  | const (n : ℕ)
  | reg (r : UReg)
  | load (a : RTerm)
  | add (a b : RTerm)
  | sub (a b : RTerm)
  | mul (a b : RTerm)
  | div (a b : RTerm)
  | mod (a b : RTerm)
  | lt (a b : RTerm)
  | eq (a b : RTerm)

def RTerm.eval (regs : Fin 32 → ℕ) (mem : List ℕ) : RTerm → ℕ
  | .const n => n
  | .reg r => regs (uReg r)
  | .load a => memRead mem (a.eval regs mem)
  | .add a b => a.eval regs mem + b.eval regs mem
  | .sub a b => a.eval regs mem - b.eval regs mem
  | .mul a b => a.eval regs mem * b.eval regs mem
  | .div a b => a.eval regs mem / b.eval regs mem
  | .mod a b => a.eval regs mem % b.eval regs mem
  | .lt a b => if a.eval regs mem < b.eval regs mem then 1 else 0
  | .eq a b => if a.eval regs mem = b.eval regs mem then 1 else 0

/-- Maximum intermediate value produced while evaluating `e`. -/
def RTerm.maxVal (regs : Fin 32 → ℕ) (mem : List ℕ) : RTerm → ℕ
  | .const n => n
  | .reg r => regs (uReg r)
  | .load a => max (a.maxVal regs mem) (memRead mem (a.eval regs mem))
  | .add a b => max (max (a.maxVal regs mem) (b.maxVal regs mem)) (a.eval regs mem + b.eval regs mem)
  | .sub a b => max (max (a.maxVal regs mem) (b.maxVal regs mem)) (a.eval regs mem - b.eval regs mem)
  | .mul a b => max (max (a.maxVal regs mem) (b.maxVal regs mem)) (a.eval regs mem * b.eval regs mem)
  | .div a b => max (max (a.maxVal regs mem) (b.maxVal regs mem)) (a.eval regs mem / b.eval regs mem)
  | .mod a b => max (max (a.maxVal regs mem) (b.maxVal regs mem)) (a.eval regs mem % b.eval regs mem)
  | .lt a b => max (max (a.maxVal regs mem) (b.maxVal regs mem)) (if a.eval regs mem < b.eval regs mem then 1 else 0)
  | .eq a b => max (max (a.maxVal regs mem) (b.maxVal regs mem)) (if a.eval regs mem = b.eval regs mem then 1 else 0)

lemma RTerm.eval_le_maxVal (regs : Fin 32 → ℕ) (mem : List ℕ) : ∀ e : RTerm, e.eval regs mem ≤ e.maxVal regs mem
  | .const _ => le_rfl
  | .reg _ => le_rfl
  | .load _ => le_max_right _ _
  | .add _ _ => le_max_right _ _
  | .sub _ _ => le_max_right _ _
  | .mul _ _ => le_max_right _ _
  | .div _ _ => le_max_right _ _
  | .mod _ _ => le_max_right _ _
  | .lt _ _ => le_max_right _ _
  | .eq _ _ => le_max_right _ _

/-- Scratch stack depth needed by `RTerm.compile`. -/
def RTerm.depth : RTerm → ℕ
  | .const _ => 0
  | .reg _ => 0
  | .load a => a.depth
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .lt a b | .eq a b =>
      max a.depth (b.depth + 1)

def RTerm.steps : RTerm → ℕ
  | .const _ => 1
  | .reg _ => 1
  | .load a => a.steps + 1
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .lt a b | .eq a b =>
      a.steps + b.steps + 1

/-- Compile `e : RTerm` to write its value into `dst`, using only scratch regs `24 + sp .. 31`. -/
def RTerm.compile (sp : ℕ) (dst : Fin 32) : RTerm → RAMProg 32
  | .const n => .setConst dst n
  | .reg r => .copy (uReg r) dst
  | .load a => .seq (a.compile sp dst) (.loadArr dst dst)
  | .add a b =>
      let rA : Fin 32 := ⟨min (24 + sp) 31, by omega⟩
      let rB : Fin 32 := ⟨min (24 + sp + 1) 31, by omega⟩
      .seq (a.compile sp rA) (.seq (b.compile (sp + 1) rB) (.add rA rB dst))
  | .sub a b =>
      let rA : Fin 32 := ⟨min (24 + sp) 31, by omega⟩
      let rB : Fin 32 := ⟨min (24 + sp + 1) 31, by omega⟩
      .seq (a.compile sp rA) (.seq (b.compile (sp + 1) rB) (.sub rA rB dst))
  | .mul a b =>
      let rA : Fin 32 := ⟨min (24 + sp) 31, by omega⟩
      let rB : Fin 32 := ⟨min (24 + sp + 1) 31, by omega⟩
      .seq (a.compile sp rA) (.seq (b.compile (sp + 1) rB) (.mul rA rB dst))
  | .div a b =>
      let rA : Fin 32 := ⟨min (24 + sp) 31, by omega⟩
      let rB : Fin 32 := ⟨min (24 + sp + 1) 31, by omega⟩
      .seq (a.compile sp rA) (.seq (b.compile (sp + 1) rB) (.div rA rB dst))
  | .mod a b =>
      let rA : Fin 32 := ⟨min (24 + sp) 31, by omega⟩
      let rB : Fin 32 := ⟨min (24 + sp + 1) 31, by omega⟩
      .seq (a.compile sp rA) (.seq (b.compile (sp + 1) rB) (.mod rA rB dst))
  | .lt a b =>
      let rA : Fin 32 := ⟨min (24 + sp) 31, by omega⟩
      let rB : Fin 32 := ⟨min (24 + sp + 1) 31, by omega⟩
      .seq (a.compile sp rA) (.seq (b.compile (sp + 1) rB) (.lt rA rB dst))
  | .eq a b =>
      let rA : Fin 32 := ⟨min (24 + sp) 31, by omega⟩
      let rB : Fin 32 := ⟨min (24 + sp + 1) 31, by omega⟩
      .seq (a.compile sp rA) (.seq (b.compile (sp + 1) rB) (.eq rA rB dst))

/-- Agreement on all registers `< k` (used to isolate expression scratch `24 + sp .. 31`). -/
def AgreeBelow (k : ℕ) (r1 r2 : Fin 32 → ℕ) : Prop :=
  ∀ i : Fin 32, i.val < k → r1 i = r2 i

lemma RTerm.eval_congr {r1 r2 : Fin 32 → ℕ} {mem : List ℕ} (h : AgreeBelow 24 r1 r2) :
    ∀ e : RTerm, e.eval r1 mem = e.eval r2 mem
  | .const _ => rfl
  | .reg r => h (uReg r) r.isLt
  | .load a => by simp [RTerm.eval, a.eval_congr h]
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .lt a b | .eq a b => by
      simp [RTerm.eval, a.eval_congr h, b.eval_congr h]

lemma RTerm.maxVal_congr {r1 r2 : Fin 32 → ℕ} {mem : List ℕ} (h : AgreeBelow 24 r1 r2) :
    ∀ e : RTerm, e.maxVal r1 mem = e.maxVal r2 mem
  | .const _ => rfl
  | .reg r => h (uReg r) r.isLt
  | .load a => by simp [RTerm.maxVal, a.maxVal_congr h, a.eval_congr h]
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .lt a b | .eq a b => by
      simp [RTerm.maxVal, a.maxVal_congr h, b.maxVal_congr h, a.eval_congr h, b.eval_congr h]

/-- Helper for binary `RTerm` operations in `RTerm.compile_execV`. -/
private lemma rterm_binop_execV
    {a b : RTerm} {sp : ℕ} {dst : Fin 32} {s : RAMState 32} {V M : ℕ}
    (hs : ValBounded s V M)
    (hsp : sp + max a.depth (b.depth + 1) ≤ 7)
    (hdst : dst.val ≤ 24 + sp)
    (ha_v : a.maxVal s.regs s.mem ≤ V)
    (hb_v : b.maxVal s.regs s.mem ≤ V)
    (iha : ∀ (sp' : ℕ) (dst' : Fin 32) (st : RAMState 32),
      ValBounded st V M → sp' + a.depth ≤ 7 → dst'.val ≤ 24 + sp' → a.maxVal st.regs st.mem ≤ V →
      ∃ st' : RAMState 32, ValBounded st' V M ∧
        st'.mem = st.mem ∧ st'.inp = st.inp ∧ st'.out = st.out ∧
        st'.regs dst' = a.eval st.regs st.mem ∧
        (∀ i : Fin 32, i.val < 24 + sp' → i ≠ dst' → st'.regs i = st.regs i) ∧
        ExecV (a.compile sp' dst') st st' a.steps V M)
    (ihb : ∀ (sp' : ℕ) (dst' : Fin 32) (st : RAMState 32),
      ValBounded st V M → sp' + b.depth ≤ 7 → dst'.val ≤ 24 + sp' → b.maxVal st.regs st.mem ≤ V →
      ∃ st' : RAMState 32, ValBounded st' V M ∧
        st'.mem = st.mem ∧ st'.inp = st.inp ∧ st'.out = st.out ∧
        st'.regs dst' = b.eval st.regs st.mem ∧
        (∀ i : Fin 32, i.val < 24 + sp' → i ≠ dst' → st'.regs i = st.regs i) ∧
        ExecV (b.compile sp' dst') st st' b.steps V M)
    (op : Fin 32 → Fin 32 → Fin 32 → RAMProg 32)
    (fn : ℕ → ℕ → ℕ)
    (hfn_le : fn (a.eval s.regs s.mem) (b.eval s.regs s.mem) ≤ V)
    (hop : ∀ (st : RAMState 32) (r1 r2 d : Fin 32),
      ValBounded st V M → fn (st.regs r1) (st.regs r2) ≤ V →
      ExecV (op r1 r2 d) st (st.setReg d (fn (st.regs r1) (st.regs r2))) 1 V M) :
    let rA : Fin 32 := ⟨min (24 + sp) 31, by omega⟩
    let rB : Fin 32 := ⟨min (24 + sp + 1) 31, by omega⟩
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs dst = fn (a.eval s.regs s.mem) (b.eval s.regs s.mem) ∧
      (∀ i : Fin 32, i.val < 24 + sp → i ≠ dst → s'.regs i = s.regs i) ∧
      ExecV (.seq (a.compile sp rA) (.seq (b.compile (sp + 1) rB) (op rA rB dst))) s s'
        (a.steps + b.steps + 1) V M := by
  intro rA rB
  have hrA_val : rA.val = 24 + sp := by dsimp [rA]; omega
  have hrB_val : rB.val = 24 + sp + 1 := by dsimp [rB]; omega
  have hspA : sp + a.depth ≤ 7 := by omega
  have hspB : (sp + 1) + b.depth ≤ 7 := by omega
  obtain ⟨s1, hbd1, hmem1, hinp1, hout1, hrA1, hag1, hex1⟩ := iha sp rA s hs hspA (by omega) ha_v
  have hag24_1 : AgreeBelow 24 s1.regs s.regs := fun i hi =>
    hag1 i (by omega) (fun h => by have := congrArg Fin.val h; omega)
  have hb_v1 : b.maxVal s1.regs s1.mem ≤ V := by
    rw [hmem1, b.maxVal_congr hag24_1]; exact hb_v
  obtain ⟨s2, hbd2, hmem2, hinp2, hout2, hrB2, hag2, hex2⟩ := ihb (sp + 1) rB s1 hbd1 hspB (by omega) hb_v1
  have hrA_ne_rB : rA ≠ rB := fun h => by have := congrArg Fin.val h; omega
  have hrA2 : s2.regs rA = a.eval s.regs s.mem := by
    rw [hag2 rA (by omega) hrA_ne_rB, hrA1]
  have hrB2' : s2.regs rB = b.eval s.regs s.mem := by
    rw [hrB2, hmem1, b.eval_congr hag24_1]
  have hfn2 : fn (s2.regs rA) (s2.regs rB) ≤ V := by rw [hrA2, hrB2']; exact hfn_le
  have hex3 := hop s2 rA rB dst hbd2 hfn2
  let s3 := s2.setReg dst (fn (s2.regs rA) (s2.regs rB))
  refine ⟨s3, hbd2.setReg hfn2, hmem2.trans hmem1, hinp2.trans hinp1, hout2.trans hout1, ?_, ?_, ?_⟩
  · simp [s3, RAMState.setReg, hrA2, hrB2']
  · intro i hi hne
    have hneA : i ≠ rA := fun h => by have := congrArg Fin.val h; omega
    have hneB : i ≠ rB := fun h => by have := congrArg Fin.val h; omega
    simp only [s3, RAMState.setReg, Function.update_of_ne hne]
    rw [hag2 i (by omega) hneB, hag1 i hi hneA]
  · have hseq := hex1.seq (hex2.seq hex3)
    exact hseq.mono (by omega) le_rfl le_rfl

/-- **Automatic Expression Evaluation Theorem (`RTerm.compile_execV`)**:
    Any `e : RTerm` with `sp + e.depth ≤ 7` and `e.maxVal ≤ V` evaluates into `dst` (for `dst ≤ 24 + sp`),
    preserving `mem`, `inp`, `out`, and all registers `< 24 + sp` other than `dst`. -/
theorem RTerm.compile_execV (e : RTerm) :
    ∀ (sp : ℕ) (dst : Fin 32) (s : RAMState 32) (V M : ℕ),
      ValBounded s V M → sp + e.depth ≤ 7 → dst.val ≤ 24 + sp → e.maxVal s.regs s.mem ≤ V →
      ∃ s' : RAMState 32, ValBounded s' V M ∧
        s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
        s'.regs dst = e.eval s.regs s.mem ∧
        (∀ i : Fin 32, i.val < 24 + sp → i ≠ dst → s'.regs i = s.regs i) ∧
        ExecV (e.compile sp dst) s s' e.steps V M := by
  induction e with
  | const n =>
    intro sp dst s V M hs _ _ hmv
    refine ⟨s.setReg dst n, hs.setReg hmv, rfl, rfl, rfl, by simp [RAMState.setReg, RTerm.eval],
      fun i _ hne => by simp [RAMState.setReg, Function.update_of_ne hne], fun B hB =>
        ⟨1, le_rfl, .setConst (hs.toBounded hB) ((hs.setReg hmv).toBounded hB)⟩⟩
  | reg r =>
    intro sp dst s V M hs _ _ hmv
    refine ⟨s.setReg dst (s.regs (uReg r)), hs.setReg (hs.1 _), rfl, rfl, rfl,
      by simp [RAMState.setReg, RTerm.eval],
      fun i _ hne => by simp [RAMState.setReg, Function.update_of_ne hne], fun B hB =>
        ⟨1, le_rfl, .copy (hs.toBounded hB)⟩⟩
  | load a iha =>
    intro sp dst s V M hs hsp hdst hmv
    simp only [RTerm.maxVal, max_le_iff] at hmv
    obtain ⟨s1, hbd1, hmem1, hinp1, hout1, hr1, hag1, hex1⟩ := iha sp dst s V M hs hsp hdst hmv.1
    let s2 := s1.setReg dst (memRead s1.mem (s1.regs dst))
    have hval2 : memRead s1.mem (s1.regs dst) ≤ V := by rw [hmem1, hr1]; exact hmv.2
    refine ⟨s2, hbd1.setReg hval2, hmem1, hinp1, hout1, ?_, ?_, ?_⟩
    · simp [s2, RAMState.setReg, hmem1, hr1, RTerm.eval]
    · intro i hi hne
      simp only [s2, RAMState.setReg, Function.update_of_ne hne]
      exact hag1 i hi hne
    · exact hex1.seq (fun B hB => ⟨1, le_rfl, .loadArr (hbd1.toBounded hB)⟩)
  | add a b iha ihb =>
    intro sp dst s V M hs hsp hdst hmv
    simp only [RTerm.maxVal, max_le_iff] at hmv
    exact rterm_binop_execV hs hsp hdst hmv.1.1 hmv.1.2
      (fun sp' d st => iha sp' d st V M) (fun sp' d st => ihb sp' d st V M)
      RAMProg.add (· + ·) hmv.2
      (fun st r1 r2 d hbd hle B hB => ⟨1, le_rfl, .add (hbd.toBounded hB) ((hbd.setReg hle).toBounded hB)⟩)
  | sub a b iha ihb =>
    intro sp dst s V M hs hsp hdst hmv
    simp only [RTerm.maxVal, max_le_iff] at hmv
    exact rterm_binop_execV hs hsp hdst hmv.1.1 hmv.1.2
      (fun sp' d st => iha sp' d st V M) (fun sp' d st => ihb sp' d st V M)
      RAMProg.sub (· - ·) hmv.2
      (fun st r1 r2 d hbd hle B hB => ⟨1, le_rfl, .sub (hbd.toBounded hB) ((hbd.setReg hle).toBounded hB)⟩)
  | mul a b iha ihb =>
    intro sp dst s V M hs hsp hdst hmv
    simp only [RTerm.maxVal, max_le_iff] at hmv
    exact rterm_binop_execV hs hsp hdst hmv.1.1 hmv.1.2
      (fun sp' d st => iha sp' d st V M) (fun sp' d st => ihb sp' d st V M)
      RAMProg.mul (· * ·) hmv.2
      (fun st r1 r2 d hbd hle B hB => ⟨1, le_rfl, .mul (hbd.toBounded hB) ((hbd.setReg hle).toBounded hB)⟩)
  | div a b iha ihb =>
    intro sp dst s V M hs hsp hdst hmv
    simp only [RTerm.maxVal, max_le_iff] at hmv
    exact rterm_binop_execV hs hsp hdst hmv.1.1 hmv.1.2
      (fun sp' d st => iha sp' d st V M) (fun sp' d st => ihb sp' d st V M)
      RAMProg.div (· / ·) hmv.2
      (fun st r1 r2 d hbd hle B hB => ⟨1, le_rfl, .div (hbd.toBounded hB) ((hbd.setReg hle).toBounded hB)⟩)
  | mod a b iha ihb =>
    intro sp dst s V M hs hsp hdst hmv
    simp only [RTerm.maxVal, max_le_iff] at hmv
    exact rterm_binop_execV hs hsp hdst hmv.1.1 hmv.1.2
      (fun sp' d st => iha sp' d st V M) (fun sp' d st => ihb sp' d st V M)
      RAMProg.mod (· % ·) hmv.2
      (fun st r1 r2 d hbd hle B hB => ⟨1, le_rfl, .mod (hbd.toBounded hB) ((hbd.setReg hle).toBounded hB)⟩)
  | lt a b iha ihb =>
    intro sp dst s V M hs hsp hdst hmv
    simp only [RTerm.maxVal, max_le_iff] at hmv
    exact rterm_binop_execV hs hsp hdst hmv.1.1 hmv.1.2
      (fun sp' d st => iha sp' d st V M) (fun sp' d st => ihb sp' d st V M)
      RAMProg.lt (fun x y => if x < y then 1 else 0) hmv.2
      (fun st r1 r2 d hbd hle B hB => ⟨1, le_rfl, .lt (hbd.toBounded hB) ((hbd.setReg hle).toBounded hB)⟩)
  | eq a b iha ihb =>
    intro sp dst s V M hs hsp hdst hmv
    simp only [RTerm.maxVal, max_le_iff] at hmv
    exact rterm_binop_execV hs hsp hdst hmv.1.1 hmv.1.2
      (fun sp' d st => iha sp' d st V M) (fun sp' d st => ihb sp' d st V M)
      RAMProg.eq (fun x y => if x = y then 1 else 0) hmv.2
      (fun st r1 r2 d hbd hle B hB => ⟨1, le_rfl, .eq (hbd.toBounded hB) ((hbd.setReg hle).toBounded hB)⟩)

/-! ### High-Level `RAMProg 32` Statement Macros (`rAssign`, `rStore`, `rIfNz`, `rFor`, `rWriteBit`, `rWriteUnary`, `rInitRom`) -/

def rAssign (dst : UReg) (e : RTerm) : RAMProg 32 := e.compile 0 (uReg dst)

def rStore (addr val : RTerm) : RAMProg 32 :=
  .seq (addr.compile 0 (sReg 0)) (.seq (val.compile 1 (sReg 1)) (.storeArr (sReg 0) (sReg 1)))

def rIfNz (cond : RTerm) (thn els : RAMProg 32) : RAMProg 32 :=
  .seq (cond.compile 0 (sReg 0)) (.ifNz (sReg 0) thn els)

def rWriteBit (e : RTerm) : RAMProg 32 :=
  .seq (e.compile 0 (sReg 0)) (.writeOut (sReg 0))

/-- Write unary `encNat n` (`n` copies of `true` followed by `false`), using scratch regs `24, 25, 26`. -/
def rWriteUnary (e : RTerm) : RAMProg 32 :=
  rSeq [
    e.compile 0 (sReg 0),
    .setConst (sReg 1) 1,
    .whileNz (sReg 0) (rSeq [
      .writeOut (sReg 1),
      .sub (sReg 0) (sReg 1) (sReg 0)
    ]),
    .setConst (sReg 1) 0,
    .writeOut (sReg 1)
  ]

/-- Bounded `for i = 0 .. lim - 1` loop (`limReg` holds the bound; body must not overwrite `i` or `limReg`). -/
def rFor (i limReg : UReg) (lim : RTerm) (body : RAMProg 32) : RAMProg 32 :=
  rSeq [
    lim.compile 0 (uReg limReg),
    .setConst (uReg i) 0,
    .lt (uReg i) (uReg limReg) (sReg 0),
    .whileNz (sReg 0) (rSeq [
      body,
      .setConst (sReg 1) 1,
      .add (uReg i) (sReg 1) (uReg i),
      .lt (uReg i) (uReg limReg) (sReg 0)
    ])
  ]

/-- Preload a compile-time constant array into `mem[base .. base + vals.length)` using scratch regs `24, 25`. -/
def rInitRom (base : ℕ) (vals : List ℕ) : RAMProg 32 :=
  initConstArray (sReg 0) (sReg 1) base vals

lemma rAssign_execV {dst : UReg} {e : RTerm} {s : RAMState 32} {V M : ℕ}
    (hs : ValBounded s V M) (hd : e.depth ≤ 7) (hmv : e.maxVal s.regs s.mem ≤ V) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg dst) = e.eval s.regs s.mem ∧
      (∀ r : UReg, r ≠ dst → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (rAssign dst e) s s' e.steps V M := by
  obtain ⟨s', hbd, hm, hi, ho, hval, hag, hex⟩ :=
    e.compile_execV 0 (uReg dst) s V M hs (by omega) (by dsimp [uReg]; omega) hmv
  exact ⟨s', hbd, hm, hi, ho, hval, fun r hr => hag (uReg r) r.isLt (fun h => hr (uReg_injective h)), hex⟩

lemma rStore_execV {addr val : RTerm} {s : RAMState 32} {V M : ℕ}
    (hs : ValBounded s V M) (ha_d : addr.depth ≤ 7) (hv_d : val.depth ≤ 6)
    (ha_v : addr.maxVal s.regs s.mem ≤ V) (hv_v : val.maxVal s.regs s.mem ≤ V)
    (ha_m : addr.eval s.regs s.mem < M) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = memWrite s.mem (addr.eval s.regs s.mem) (val.eval s.regs s.mem) ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      AgreeBelow 24 s'.regs s.regs ∧
      ExecV (rStore addr val) s s' (addr.steps + val.steps + 1) V M := by
  obtain ⟨s1, hbd1, hm1, hi1, ho1, ha1, hag1, hex1⟩ :=
    addr.compile_execV 0 (sReg 0) s V M hs (by omega) (by dsimp [sReg]; omega) ha_v
  have hag24_1 : AgreeBelow 24 s1.regs s.regs := fun i hi =>
    hag1 i hi (fun h => by have := congrArg Fin.val h; dsimp [sReg] at this; omega)
  have hv_v1 : val.maxVal s1.regs s1.mem ≤ V := by rw [hm1, val.maxVal_congr hag24_1]; exact hv_v
  obtain ⟨s2, hbd2, hm2, hi2, ho2, hv2, hag2, hex2⟩ :=
    val.compile_execV 1 (sReg 1) s1 V M hbd1 (by omega) (by dsimp [sReg]; omega) hv_v1
  have ha2 : s2.regs (sReg 0) = addr.eval s.regs s.mem := by
    rw [hag2 (sReg 0) (by dsimp [sReg]; omega) (by decide), ha1]
  have hv2' : s2.regs (sReg 1) = val.eval s.regs s.mem := by
    rw [hv2, hm1, val.eval_congr hag24_1]
  have hmem2 : s2.mem = s.mem := hm2.trans hm1
  have hval_le : s2.regs (sReg 1) ≤ V := hbd2.1 _
  have ha_m2 : s2.regs (sReg 0) < M := by rw [ha2]; exact ha_m
  let s3 : RAMState 32 := { s2 with mem := memWrite s2.mem (s2.regs (sReg 0)) (s2.regs (sReg 1)) }
  have hbd3 : ValBounded s3 V M := hbd2.store ha_m2 hval_le
  refine ⟨s3, hbd3, by simp [s3, hmem2, ha2, hv2'], hi2.trans hi1, ho2.trans ho1, ?_, ?_⟩
  · intro i hi
    have hne1 : i ≠ sReg 1 := fun h => by have := congrArg Fin.val h; dsimp [sReg] at this; omega
    exact (hag2 i (by omega) hne1).trans (hag24_1 i hi)
  · have h3 : ExecV (.storeArr (sReg 0) (sReg 1)) s2 s3 1 V M := fun B hB =>
      ⟨1, le_rfl, .storeArr (hbd2.toBounded hB) (hbd3.toBounded hB)⟩
    exact (hex1.seq (hex2.seq h3)).mono (by omega) le_rfl le_rfl

lemma rWriteBit_execV {e : RTerm} {s : RAMState 32} {V M : ℕ}
    (hs : ValBounded s V M) (hd : e.depth ≤ 7) (hmv : e.maxVal s.regs s.mem ≤ V) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧
      s'.out = s.out ++ [decide (e.eval s.regs s.mem ≠ 0)] ∧
      AgreeBelow 24 s'.regs s.regs ∧
      ExecV (rWriteBit e) s s' (e.steps + 1) V M := by
  obtain ⟨s1, hbd1, hm1, hi1, ho1, hr1, hag1, hex1⟩ :=
    e.compile_execV 0 (sReg 0) s V M hs (by omega) (by dsimp [sReg]; omega) hmv
  let s2 : RAMState 32 := { s1 with out := s1.out ++ [decide (s1.regs (sReg 0) ≠ 0)] }
  refine ⟨s2, hbd1, hm1, hi1, by simp [s2, ho1, hr1], ?_, ?_⟩
  · intro i hi; exact hag1 i hi (fun h => by have := congrArg Fin.val h; dsimp [sReg] at this; omega)
  · exact hex1.seq (fun B hB => ⟨1, le_rfl, .writeOut (hbd1.toBounded hB)⟩)

lemma rWriteUnary_execV {e : RTerm} {s : RAMState 32} {V M : ℕ}
    (hs : ValBounded s V M) (h1V : 1 ≤ V) (hd : e.depth ≤ 7) (hmv : e.maxVal s.regs s.mem ≤ V) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧
      s'.out = s.out ++ encNat (e.eval s.regs s.mem) ∧
      AgreeBelow 24 s'.regs s.regs ∧
      ExecV (rWriteUnary e) s s' (e.steps + 3 * e.eval s.regs s.mem + 5) V M := by
  obtain ⟨s1, hbd1, hm1, hi1, ho1, hr1, hag1, hex1⟩ :=
    e.compile_execV 0 (sReg 0) s V M hs (by omega) (by dsimp [sReg]; omega) hmv
  have hag24 : AgreeBelow 24 s1.regs s.regs := fun i hi =>
    hag1 i hi (fun h => by have := congrArg Fin.val h; dsimp [sReg] at this; omega)
  let s2 := s1.setReg (sReg 1) 1
  have hbd2 : ValBounded s2 V M := hbd1.setReg h1V
  have hex2 : ExecV (.setConst (sReg 1) 1) s1 s2 1 V M := fun B hB =>
    ⟨1, le_rfl, .setConst (hbd1.toBounded hB) (hbd2.toBounded hB)⟩
  -- Loop invariant: decrement `sReg 0` from `n` to `0`, emitting `n` `true` bits
  have hloop : ∀ (n : ℕ) (st : RAMState 32),
      ValBounded st V M → st.regs (sReg 0) = n → st.regs (sReg 1) = 1 →
      ∃ st' : RAMState 32, ValBounded st' V M ∧
        st'.mem = st.mem ∧ st'.inp = st.inp ∧
        st'.out = st.out ++ List.replicate n true ∧
        AgreeBelow 24 st'.regs st.regs ∧
        ExecV (.whileNz (sReg 0) (rSeq [.writeOut (sReg 1), .sub (sReg 0) (sReg 1) (sReg 0)]))
          st st' (3 * n + 1) V M := by
    intro n
    induction n with
    | zero =>
      intro st hbd hr0 _
      refine ⟨st, hbd, rfl, rfl, by simp, fun _ _ => rfl, fun B hB =>
        ⟨1, le_rfl, .whileNz_false (hbd.toBounded hB) hr0⟩⟩
    | succ k ih =>
      intro st hbd hr0 hr1'
      let st1 : RAMState 32 := { st with out := st.out ++ [true] }
      have hbd_st1 : ValBounded st1 V M := hbd
      have hwr : ExecV (.writeOut (sReg 1)) st st1 1 V M := fun B hB =>
        ⟨1, le_rfl, by simpa [st1, hr1'] using RAMProg.ExecExact.writeOut (src := sReg 1) (hbd.toBounded hB)⟩
      let st2 := st1.setReg (sReg 0) k
      have hkV : k ≤ V := by have := hbd.1 (sReg 0); omega
      have hbd_st2 : ValBounded st2 V M := hbd_st1.setReg hkV
      have hsub : ExecV (.sub (sReg 0) (sReg 1) (sReg 0)) st1 st2 1 V M := fun B hB =>
        ⟨1, le_rfl, by
          have := RAMProg.ExecExact.sub (a := sReg 0) (b := sReg 1) (dst := sReg 0)
            (hbd_st1.toBounded hB) (by simpa [st1, hr0, hr1'] using hbd_st2.toBounded hB)
          simpa [st2, st1, hr0, hr1'] using this⟩
      obtain ⟨st3, hbd3, hm3, hi3, ho3, hag3, hex3⟩ :=
        ih st2 hbd_st2 (by simp [st2, RAMState.setReg]) (by simp [st2, st1, RAMState.setReg, hr1'])
      refine ⟨st3, hbd3, hm3, hi3, ?_, ?_, ?_⟩
      · simp only [ho3, st2, st1, setReg_out, List.append_assoc, List.replicate_succ, List.singleton_append]
      · intro i hi
        have hne0 : i ≠ sReg 0 := fun h => by have := congrArg Fin.val h; dsimp [sReg] at this; omega
        exact (hag3 i hi).trans (by simp [st2, st1, RAMState.setReg, Function.update_of_ne hne0])
      · intro B hB
        obtain ⟨k1, hk1, hx1⟩ := (hwr.seq hsub) B hB
        obtain ⟨k2, hk2, hx2⟩ := hex3 B hB
        exact ⟨1 + k1 + k2, by omega, .whileNz_true (by omega) hx1 hx2⟩
  obtain ⟨s3, hbd3, hm3, hi3, ho3, hag3, hex3⟩ :=
    hloop (e.eval s.regs s.mem) s2 hbd2 (by simp [s2, RAMState.setReg, hr1]) (by simp [s2, RAMState.setReg])
  let s4 := s3.setReg (sReg 1) 0
  have hbd4 : ValBounded s4 V M := hbd3.setReg (Nat.zero_le _)
  let s5 : RAMState 32 := { s4 with out := s4.out ++ [false] }
  have hex4 : ExecV (.setConst (sReg 1) 0) s3 s4 1 V M := fun B hB =>
    ⟨1, le_rfl, .setConst (hbd3.toBounded hB) (hbd4.toBounded hB)⟩
  have hex5 : ExecV (.writeOut (sReg 1)) s4 s5 1 V M := fun B hB =>
    ⟨1, le_rfl, by simpa [s5, s4, RAMState.setReg] using RAMProg.ExecExact.writeOut (src := sReg 1) (hbd4.toBounded hB)⟩
  refine ⟨s5, hbd4, hm3.trans hm1, hi3.trans hi1, ?_, ?_, ?_⟩
  · simp [s5, s4, ho3, s2, ho1, encNat, List.append_assoc]
  · intro i hi
    have hne1 : i ≠ sReg 1 := fun h => by have := congrArg Fin.val h; dsimp [sReg] at this; omega
    have hs53 : s5.regs i = s3.regs i := by simp [s5, s4, RAMState.setReg, Function.update_of_ne hne1]
    have hs21 : s2.regs i = s1.regs i := by simp [s2, RAMState.setReg, Function.update_of_ne hne1]
    exact hs53.trans ((hag3 i hi).trans (hs21.trans (hag24 i hi)))
  · exact (hex1.seq (hex2.seq (hex3.seq (hex4.seq hex5)))).mono (by omega) le_rfl le_rfl

lemma rInitRom_execV {base : ℕ} {vals : List ℕ} {s : RAMState 32} {V M : ℕ}
    (hs : ValBounded s V M) (haddr : base + vals.length ≤ V) (hmem : base + vals.length ≤ M)
    (hvals : ∀ v ∈ vals, v ≤ V) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      AgreeBelow 24 s'.regs s.regs ∧
      (∀ j < vals.length, memRead s'.mem (base + j) = vals.getD j 0) ∧
      (∀ addr, addr < base ∨ base + vals.length ≤ addr → memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV (rInitRom base vals) s s' (3 * vals.length + 1) V M := by
  -- Use `initConstArray_exec` directly on the exact final state!
  have hne : sReg 0 ≠ sReg 1 := by decide
  -- Compute exact final memory by foldl
  let finalMem : List ℕ :=
    (List.range vals.length).foldl (fun m j => memWrite m (base + j) (vals.getD j 0)) s.mem
  -- Actually `initConstArray_exec` gives the exact `s'` existentially for each `B`, wait:
  -- `initConstArray_exec` is independent of `B`! Let's prove a clean ValBounded version by induction on `vals`!
  have hgen : ∀ (vs : List ℕ) (b : ℕ) (st : RAMState 32),
      ValBounded st V M → b + vs.length ≤ V → b + vs.length ≤ M → (∀ v ∈ vs, v ≤ V) →
      ∃ st' : RAMState 32, ValBounded st' V M ∧
        st'.inp = st.inp ∧ st'.out = st.out ∧
        AgreeBelow 24 st'.regs st.regs ∧
        (∀ j < vs.length, memRead st'.mem (b + j) = vs.getD j 0) ∧
        (∀ addr, addr < b ∨ b + vs.length ≤ addr → memRead st'.mem addr = memRead st.mem addr) ∧
        ExecV (initConstArray (sReg 0) (sReg 1) b vs) st st' (3 * vs.length + 1) V M := by
    intro vs
    induction vs with
    | nil =>
      intro b st hbd _ _ _
      exact ⟨st, hbd, rfl, rfl, fun _ _ => rfl, fun _ h => by simp at h, fun _ _ => rfl,
        (ExecV.skip hbd).mono (by omega) le_rfl le_rfl⟩
    | cons v vt ih =>
      intro b st hbd hbV hbM hvs
      have hv : v ≤ V := hvs v (List.mem_cons_self ..)
      have hb : b ≤ V := by simp at hbV; omega
      have hbM' : b < M := by simp at hbM; omega
      let st1 := st.setReg (sReg 0) b
      let st2 := st1.setReg (sReg 1) v
      let st3 : RAMState 32 := { st2 with mem := memWrite st2.mem b v }
      have hbd1 : ValBounded st1 V M := hbd.setReg hb
      have hbd2 : ValBounded st2 V M := hbd1.setReg hv
      have hbd3 : ValBounded st3 V M := hbd2.store hbM' hv
      have hex1 : ExecV (.setConst (sReg 0) b) st st1 1 V M := fun B hB =>
        ⟨1, le_rfl, .setConst (hbd.toBounded hB) (hbd1.toBounded hB)⟩
      have hex2 : ExecV (.setConst (sReg 1) v) st1 st2 1 V M := fun B hB =>
        ⟨1, le_rfl, .setConst (hbd1.toBounded hB) (hbd2.toBounded hB)⟩
      have hex3 : ExecV (.storeArr (sReg 0) (sReg 1)) st2 st3 1 V M := fun B hB =>
        ⟨1, le_rfl, by
          have hr0 : st2.regs (sReg 0) = b := by simp [st2, st1, RAMState.setReg]
          have hr1 : st2.regs (sReg 1) = v := by simp [st2, RAMState.setReg]
          simpa [st3, hr0, hr1] using RAMProg.ExecExact.storeArr (addr := sReg 0) (val := sReg 1)
            (hbd2.toBounded hB) (by simpa [st3, hr0, hr1] using hbd3.toBounded hB)⟩
      obtain ⟨st4, hbd4, hi4, ho4, hag4, hread4, hpres4, hex4⟩ :=
        ih (b + 1) st3 hbd3 (by simp at hbV; omega) (by simp at hbM; omega)
          (fun x hx => hvs x (List.mem_cons_of_mem v hx))
      refine ⟨st4, hbd4, hi4, ho4, ?_, ?_, ?_, ?_⟩
      · intro i hi
        have hne0 : i ≠ sReg 0 := fun h => by have := congrArg Fin.val h; dsimp [sReg] at this; omega
        have hne1 : i ≠ sReg 1 := fun h => by have := congrArg Fin.val h; dsimp [sReg] at this; omega
        exact (hag4 i hi).trans (by simp [st3, st2, st1, RAMState.setReg, Function.update_of_ne hne0,
          Function.update_of_ne hne1])
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero, List.getD_cons_zero]
          rw [hpres4 b (Or.inl (by omega))]
          exact memRead_memWrite_self st2.mem b v
        | succ j' =>
          have hj' : j' < vt.length := by simp at hj; omega
          have hadd : b + (j' + 1) = (b + 1) + j' := by omega
          rw [hadd, List.getD_cons_succ]
          exact hread4 j' hj'
      · intro addr haddr'
        have h1 : addr < b + 1 ∨ (b + 1) + vt.length ≤ addr := by simp at haddr'; omega
        have hne_b : addr ≠ b := by simp at haddr'; omega
        rw [hpres4 addr h1]
        exact memRead_memWrite_ne st2.mem b addr v hne_b
      · exact (hex1.seq (hex2.seq (hex3.seq hex4))).mono (by simp; omega) le_rfl le_rfl
  exact hgen vals base s hs haddr hmem hvals

/-- Generic bounded `for` loop proof rule for `rFor`. -/
lemma rFor_execV {i limReg : UReg} {lim : RTerm} {body : RAMProg 32}
    {s : RAMState 32} {N K V M : ℕ}
    (hne : i ≠ limReg)
    (hs : ValBounded s V M) (h1V : 1 ≤ V) (hd : lim.depth ≤ 7)
    (hmv : lim.maxVal s.regs s.mem ≤ V)
    (hN : lim.eval s.regs s.mem = N)
    (inv : ℕ → RAMState 32 → Prop)
    (hinit : ∀ s0 : RAMState 32, ValBounded s0 V M →
      s0.mem = s.mem → s0.inp = s.inp → s0.out = s.out →
      s0.regs (uReg limReg) = N → s0.regs (uReg i) = 0 →
      (∀ r : UReg, r ≠ i → r ≠ limReg → s0.regs (uReg r) = s.regs (uReg r)) → inv 0 s0)
    (hstep : ∀ (j : ℕ) (st : RAMState 32), j < N → ValBounded st V M → inv j st →
      st.regs (uReg i) = j ∧ st.regs (uReg limReg) = N ∧
      ∃ st' : RAMState 32, ValBounded st' V M ∧
        st'.regs (uReg i) = j ∧ st'.regs (uReg limReg) = N ∧
        ExecV body st st' K V M ∧
        ∀ stNext : RAMState 32,
          stNext.mem = st'.mem → stNext.inp = st'.inp → stNext.out = st'.out →
          stNext.regs (uReg i) = j + 1 →
          (∀ r : UReg, r ≠ i → stNext.regs (uReg r) = st'.regs (uReg r)) →
          inv (j + 1) stNext) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧ inv N s' ∧
      ExecV (rFor i limReg lim body) s s' (lim.steps + N * (K + 4) + 4) V M := by
  obtain ⟨s1, hbd1, hm1, hi1, ho1, hlim1, hag1, hex1⟩ :=
    lim.compile_execV 0 (uReg limReg) s V M hs (by omega) (by dsimp [uReg]; omega) hmv
  rw [hN] at hlim1
  have hNV : N ≤ V := by rw [← hlim1]; exact hbd1.1 _
  let s2 := s1.setReg (uReg i) 0
  have hbd2 : ValBounded s2 V M := hbd1.setReg (Nat.zero_le _)
  have hex2 : ExecV (.setConst (uReg i) 0) s1 s2 1 V M := fun B hB =>
    ⟨1, le_rfl, .setConst (hbd1.toBounded hB) (hbd2.toBounded hB)⟩
  let c0 := if 0 < N then 1 else 0
  let s3 := s2.setReg (sReg 0) c0
  have hbd3 : ValBounded s3 V M := hbd2.setReg (by dsimp [c0]; split_ifs <;> omega)
  have hne_u : uReg i ≠ uReg limReg := fun h => hne (uReg_injective h)
  have hs2_i : s2.regs (uReg i) = 0 := by simp [s2, RAMState.setReg]
  have hs2_lim : s2.regs (uReg limReg) = N := by
    simp [s2, RAMState.setReg, Function.update_of_ne hne_u.symm, hlim1]
  have hex3 : ExecV (.lt (uReg i) (uReg limReg) (sReg 0)) s2 s3 1 V M := fun B hB =>
    ⟨1, le_rfl, by
      have hlt := RAMProg.ExecExact.lt (a := uReg i) (b := uReg limReg) (dst := sReg 0)
        (hbd2.toBounded hB) (by simpa [s3, c0, hs2_i, hs2_lim] using hbd3.toBounded hB)
      simpa [s3, c0, hs2_i, hs2_lim] using hlt⟩
  have hinv0 : inv 0 s3 := hinit s3 hbd3 hm1 hi1 ho1
    (by simp [s3, RAMState.setReg, Function.update_of_ne (uReg_ne_sReg limReg 0), hs2_lim])
    (by simp [s3, RAMState.setReg, Function.update_of_ne (uReg_ne_sReg i 0), hs2_i])
    (fun r hri hrl => by
      simp only [s3, s2, RAMState.setReg,
        Function.update_of_ne (uReg_ne_sReg r 0),
        Function.update_of_ne (fun h => hri (uReg_injective h))]
      exact hag1 (uReg r) r.isLt (fun h => hrl (uReg_injective h)))
  -- Prove the remaining `rem = N - j` iterations by induction on `rem`
  have hrem : ∀ (rem j : ℕ) (st : RAMState 32),
      j + rem = N → ValBounded st V M → inv j st →
      st.regs (sReg 0) = (if j < N then 1 else 0) →
      ∃ st' : RAMState 32, ValBounded st' V M ∧ inv N st' ∧
        ExecV (.whileNz (sReg 0) (rSeq [body, .setConst (sReg 1) 1,
          .add (uReg i) (sReg 1) (uReg i), .lt (uReg i) (uReg limReg) (sReg 0)]))
          st st' (rem * (K + 4) + 1) V M := by
    intro rem
    induction rem with
    | zero =>
      intro j st hj hbd hinv hc
      have hjN : j = N := by omega
      subst hjN
      have hc0 : st.regs (sReg 0) = 0 := by simp at hc; exact hc
      exact ⟨st, hbd, hinv, fun B hB => ⟨1, by omega, .whileNz_false (hbd.toBounded hB) hc0⟩⟩
    | succ r ih =>
      intro j st hj hbd hinv hc
      have hjlt : j < N := by omega
      have hc1 : st.regs (sReg 0) = 1 := by simp [hjlt] at hc; exact hc
      obtain ⟨hi_j, hlim_N, st1, hbd1', hi1', hlim1', hex_b, hnext⟩ := hstep j st hjlt hbd hinv
      let st2 := st1.setReg (sReg 1) 1
      have hbd2' : ValBounded st2 V M := hbd1'.setReg h1V
      have hex_c1 : ExecV (.setConst (sReg 1) 1) st1 st2 1 V M := fun B hB =>
        ⟨1, le_rfl, .setConst (hbd1'.toBounded hB) (hbd2'.toBounded hB)⟩
      let st3 := st2.setReg (uReg i) (j + 1)
      have hj1V : j + 1 ≤ V := by omega
      have hbd3' : ValBounded st3 V M := hbd2'.setReg hj1V
      have hst2_i : st2.regs (uReg i) = j := by
        simp [st2, RAMState.setReg, hi1']
      have hst2_1 : st2.regs (sReg 1) = 1 := by simp [st2, RAMState.setReg]
      have hex_add : ExecV (.add (uReg i) (sReg 1) (uReg i)) st2 st3 1 V M := fun B hB =>
        ⟨1, le_rfl, by
          have ha := RAMProg.ExecExact.add (a := uReg i) (b := sReg 1) (dst := uReg i)
            (hbd2'.toBounded hB) (by simpa [st3, hst2_i, hst2_1] using hbd3'.toBounded hB)
          simpa [st3, hst2_i, hst2_1] using ha⟩
      let cNext := if j + 1 < N then 1 else 0
      let st4 := st3.setReg (sReg 0) cNext
      have hbd4' : ValBounded st4 V M := hbd3'.setReg (by dsimp [cNext]; split_ifs <;> omega)
      have hst3_i : st3.regs (uReg i) = j + 1 := by simp [st3, RAMState.setReg]
      have hst3_lim : st3.regs (uReg limReg) = N := by
        simp [st3, st2, RAMState.setReg, Function.update_of_ne hne_u.symm, hlim1']
      have hex_lt : ExecV (.lt (uReg i) (uReg limReg) (sReg 0)) st3 st4 1 V M := fun B hB =>
        ⟨1, le_rfl, by
          have hl := RAMProg.ExecExact.lt (a := uReg i) (b := uReg limReg) (dst := sReg 0)
            (hbd3'.toBounded hB) (by simpa [st4, cNext, hst3_i, hst3_lim] using hbd4'.toBounded hB)
          simpa [st4, cNext, hst3_i, hst3_lim] using hl⟩
      have hinvNext : inv (j + 1) st4 := hnext st4 rfl rfl rfl
        (by simp [st4, RAMState.setReg, Function.update_of_ne (uReg_ne_sReg i 0), hst3_i])
        (fun u hu => by
          simp [st4, st3, st2, RAMState.setReg, Function.update_of_ne (uReg_ne_sReg u 0),
            Function.update_of_ne (fun h => hu (uReg_injective h)),
            Function.update_of_ne (uReg_ne_sReg u 1)])
      obtain ⟨stEnd, hbdEnd, hinvEnd, hexEnd⟩ :=
        ih (j + 1) st4 (by omega) hbd4' hinvNext (by simp [st4, RAMState.setReg, cNext])
      refine ⟨stEnd, hbdEnd, hinvEnd, fun B hB => ?_⟩
      obtain ⟨k1, hk1, hx1⟩ := (hex_b.seq (hex_c1.seq (hex_add.seq hex_lt))) B hB
      obtain ⟨k2, hk2, hx2⟩ := hexEnd B hB
      exact ⟨1 + k1 + k2, by nlinarith, .whileNz_true (by omega) hx1 hx2⟩
  obtain ⟨sEnd, hbdEnd, hinvEnd, hexEnd⟩ :=
    hrem N 0 s3 (by omega) hbd3 hinv0 (by simp [s3, RAMState.setReg, c0])
  exact ⟨sEnd, hbdEnd, hinvEnd, (hex1.seq (hex2.seq (hex3.seq hexEnd))).mono (by omega) le_rfl le_rfl⟩

/-! ### Canonical Budget-Prefixed Binary Nat-List Encoding (`encBudgetList` / `decBudgetList`) -/

/-- Self-delimiting binary natural encoding (identical to `ComputablePiddock.encBinNat`). -/
def encBinNat (n : ℕ) : Str := encCell (bitsOfNat n)

def decBinNatAux : Str → ℕ → ℕ → Option (ℕ × Str)
  | false :: rest, acc, _ => some (acc, rest)
  | true :: b :: rest, acc, pow =>
      decBinNatAux rest (if b then acc + pow else acc) (2 * pow)
  | _, _, _ => none

def decBinNat (s : Str) : Option (ℕ × Str) := decBinNatAux s 0 1

private lemma decBinNatAux_encCell (bs rest : Str) (acc pow : ℕ) :
    decBinNatAux (encCell bs ++ rest) acc pow = some (acc + pow * natOfBits bs, rest) := by
  induction bs generalizing acc pow with
  | nil => simp [encCell, decBinNatAux, natOfBits]
  | cons b bs ih =>
    simp only [encCell, List.cons_append, decBinNatAux, ih, natOfBits]
    cases b <;> simp <;> ring_nf

theorem decBinNat_encBinNat (n : ℕ) (rest : Str) :
    decBinNat (encBinNat n ++ rest) = some (n, rest) := by
  unfold decBinNat encBinNat
  rw [decBinNatAux_encCell, natOfBits_bitsOfNat]; simp

/-- Self-delimiting binary encoding of `List ℕ` (identical to `ComputablePiddock.encNatList`). -/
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

private lemma decNatListAux_encode (xs : List ℕ) (rest : Str) :
    decNatListAux xs.length (xs.flatMap encBinNat ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x xt ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decNatListAux,
      decBinNat_encBinNat, ih]

theorem decNatList_encNatList (xs : List ℕ) : decNatList (encNatList xs) = some xs := by
  unfold decNatList encNatList
  simp only [decBinNat_encBinNat]
  have h := decNatListAux_encode xs []
  simp only [List.append_nil] at h
  simp [h]

/-- Budget-prefixed nat-list encoding: unary `encNat budget` followed by binary `encNatList xs`.
    Every valid string `s` with `decBudgetList s = some (budget, xs)` automatically satisfies
    `budget ≤ s.length`, `xs.length ≤ s.length`, and `∀ x ∈ xs, x < 2 ^ s.length`! -/
def encBudgetList (budget : ℕ) (xs : List ℕ) : Str :=
  encNat budget ++ encNatList xs

def decBudgetList (s : Str) : Option (ℕ × List ℕ) :=
  match decNat s with
  | none => none
  | some (budget, rest) =>
    match decNatList rest with
    | none => none
    | some xs => some (budget, xs)

theorem decBudgetList_encBudgetList (budget : ℕ) (xs : List ℕ) :
    decBudgetList (encBudgetList budget xs) = some (budget, xs) := by
  unfold decBudgetList encBudgetList
  simp [decNat_encNat, decNatList_encNatList]

lemma decNat_length_le : ∀ {s : Str} {k : ℕ} {rest : Str},
    decNat s = some (k, rest) → k + 1 + rest.length = s.length
  | [], _, _, h => by simp [decNat] at h
  | false :: t, k, rest, h => by
    simp [decNat] at h; rcases h with ⟨rfl, rfl⟩; simp; omega
  | true :: t, k, rest, h => by
    simp only [decNat] at h
    cases ht : decNat t with
    | none => rw [ht] at h; simp at h
    | some p =>
      rcases p with ⟨k', r'⟩
      simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ih := decNat_length_le ht
      simp; omega

lemma decBinNatAux_bounds : ∀ (s : Str) (acc pow v : ℕ) (rest : Str),
    decBinNatAux s acc pow = some (v, rest) →
    rest.length + 1 ≤ s.length ∧ v + pow ≤ acc + pow * 2 ^ ((s.length - rest.length) / 2)
  | [], _, _, _, _, h => by simp [decBinNatAux] at h
  | false :: t, acc, pow, v, rest, h => by
    simp [decBinNatAux] at h; rcases h with ⟨rfl, rfl⟩
    refine ⟨by simp, ?_⟩
    have : 2 ^ (((false :: t).length - t.length) / 2) = 1 := by simp
    rw [this]; omega
  | true :: [], _, _, _, _, h => by simp [decBinNatAux] at h
  | true :: b :: t, acc, pow, v, rest, h => by
    simp only [decBinNatAux] at h
    obtain ⟨hlen, hv⟩ := decBinNatAux_bounds t _ (2 * pow) v rest h
    refine ⟨by simp; omega, ?_⟩
    have hdiv : ((t.length + 2) - rest.length) / 2 = (t.length - rest.length) / 2 + 1 := by omega
    have hpow2 : pow * 2 ^ ((t.length - rest.length) / 2 + 1) =
        2 * pow * 2 ^ ((t.length - rest.length) / 2) := by ring
    change v + pow ≤ acc + pow * 2 ^ ((t.length + 2 - rest.length) / 2)
    rw [hdiv, hpow2]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv <;> omega

lemma decBinNat_bounds {s : Str} {v : ℕ} {rest : Str} (h : decBinNat s = some (v, rest)) :
    rest.length + 1 ≤ s.length ∧ v < 2 ^ (s.length / 2) := by
  obtain ⟨h1, h2⟩ := decBinNatAux_bounds s 0 1 v rest h
  have h2' : v < 2 ^ ((s.length - rest.length) / 2) := by omega
  exact ⟨h1, lt_of_lt_of_le h2' (Nat.pow_le_pow_right (by decide) (by omega))⟩

lemma decNatListAux_bounds : ∀ (n : ℕ) (s : Str) (xs : List ℕ) (rest : Str),
    decNatListAux n s = some (xs, rest) →
    xs.length = n ∧ rest.length + n ≤ s.length ∧ ∀ x ∈ xs, x < 2 ^ (s.length / 2)
  | 0, s, xs, rest, h => by
    simp [decNatListAux] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, by simp, fun _ hx => by simp at hx⟩
  | n + 1, s, xs, rest, h => by
    simp only [decNatListAux] at h
    cases h1 : decBinNat s with
    | none => simp [h1] at h
    | some p =>
      rcases p with ⟨v, s1⟩
      simp only [h1] at h
      cases h2 : decNatListAux n s1 with
      | none => simp [h2] at h
      | some q =>
        rcases q with ⟨vs, s2⟩
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hl1, hv1⟩ := decBinNat_bounds h1
        obtain ⟨hxn, hl2, hvs⟩ := decNatListAux_bounds n s1 vs s2 h2
        refine ⟨by simp [hxn], by omega, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hv1
        · exact lt_of_lt_of_le (hvs x hx') (Nat.pow_le_pow_right (by decide) (by omega))

lemma decNatList_bounds {s : Str} {xs : List ℕ} (h : decNatList s = some xs) :
    xs.length ≤ s.length ∧ ∀ x ∈ xs, x < 2 ^ (s.length / 2) := by
  unfold decNatList at h
  cases h1 : decBinNat s with
  | none => simp [h1] at h
  | some p =>
    rcases p with ⟨n, s1⟩
    simp only [h1] at h
    cases h2 : decNatListAux n s1 with
    | none => simp [h2] at h
    | some q =>
      rcases q with ⟨vs, s2⟩
      simp only [h2] at h
      cases s2 with
      | cons _ _ => simp at h
      | nil =>
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨hl1, _⟩ := decBinNat_bounds h1
        obtain ⟨hxn, hl2, hvs⟩ := decNatListAux_bounds n s1 vs [] h2
        refine ⟨by simp at hl2; omega, fun x hx =>
          lt_of_lt_of_le (hvs x hx) (Nat.pow_le_pow_right (by decide) (by omega))⟩

lemma decBudgetList_bounds {s : Str} {budget : ℕ} {xs : List ℕ}
    (h : decBudgetList s = some (budget, xs)) :
    budget ≤ s.length ∧ xs.length ≤ s.length ∧ ∀ x ∈ xs, x < 2 ^ (s.length / 2) := by
  unfold decBudgetList at h
  cases h1 : decNat s with
  | none => simp [h1] at h
  | some p =>
    rcases p with ⟨b, rest⟩
    simp only [h1] at h
    cases h2 : decNatList rest with
    | none => simp [h2] at h
    | some ys =>
      simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hn := decNat_length_le h1
      obtain ⟨hl, hvs⟩ := decNatList_bounds h2
      exact ⟨by omega, by omega, fun x hx =>
        lt_of_lt_of_le (hvs x hx) (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-! ### RAM I/O Routines for `decBudgetList` and `encBudgetList` -/

/-- Read unary `decNat` from `s.inp` into `rVal`, setting `rOk = 1` on success and `0` on EOF. -/
def rReadUnary (rVal rOk : UReg) : RAMProg 32 :=
  rSeq [
    .setConst (uReg rVal) 0,
    .setConst (uReg rOk) 0,
    .setConst (sReg 2) 1,
    .whileNz (sReg 2) (rSeq [
      .readInp (sReg 0),
      .setConst (sReg 1) 2,
      .eq (sReg 0) (sReg 1) (sReg 1),
      .ifNz (sReg 1)
        (rSeq [.setConst (sReg 1) 1, .add (uReg rVal) (sReg 1) (uReg rVal)])
        (rSeq [.setConst (sReg 2) 0, .setConst (sReg 1) 1, .eq (sReg 0) (sReg 1) (uReg rOk)])
    ])
  ]

lemma rReadUnary_execV {rVal rOk : UReg} (hne : rVal ≠ rOk) {s : RAMState 32} {V M : ℕ}
    (hs : ValBounded s V M) (hV : s.inp.length + 2 ≤ V) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.out = s.out ∧
      (∀ r : UReg, r ≠ rVal → r ≠ rOk → s'.regs (uReg r) = s.regs (uReg r)) ∧
      (match decNat s.inp with
       | none => s'.regs (uReg rOk) = 0
       | some (k, rest) => s'.regs (uReg rOk) = 1 ∧ s'.regs (uReg rVal) = k ∧ s'.inp = rest) ∧
      ExecV (rReadUnary rVal rOk) s s' (8 * s.inp.length + 12) V M := by
  have hne_u : uReg rVal ≠ uReg rOk := fun h => hne (uReg_injective h)
  let s1 := s.setReg (uReg rVal) 0
  let s2 := s1.setReg (uReg rOk) 0
  let s3 := s2.setReg (sReg 2) 1
  have hbd1 : ValBounded s1 V M := hs.setReg (Nat.zero_le _)
  have hbd2 : ValBounded s2 V M := hbd1.setReg (Nat.zero_le _)
  have hbd3 : ValBounded s3 V M := hbd2.setReg (by omega)
  have hex1 : ExecV (.setConst (uReg rVal) 0) s s1 1 V M := fun B hB =>
    ⟨1, le_rfl, .setConst (hs.toBounded hB) (hbd1.toBounded hB)⟩
  have hex2 : ExecV (.setConst (uReg rOk) 0) s1 s2 1 V M := fun B hB =>
    ⟨1, le_rfl, .setConst (hbd1.toBounded hB) (hbd2.toBounded hB)⟩
  have hex3 : ExecV (.setConst (sReg 2) 1) s2 s3 1 V M := fun B hB =>
    ⟨1, le_rfl, .setConst (hbd2.toBounded hB) (hbd3.toBounded hB)⟩
  have hex123 : ExecV (rSeq [.setConst (uReg rVal) 0, .setConst (uReg rOk) 0, .setConst (sReg 2) 1]) s s3 3 V M :=
    hex1.seq (hex2.seq hex3)
  -- Prove loop by induction on `inp : Str`
  let loopProg : RAMProg 32 := .whileNz (sReg 2) (rSeq [
    .readInp (sReg 0),
    .setConst (sReg 1) 2,
    .eq (sReg 0) (sReg 1) (sReg 1),
    .ifNz (sReg 1)
      (rSeq [.setConst (sReg 1) 1, .add (uReg rVal) (sReg 1) (uReg rVal)])
      (rSeq [.setConst (sReg 2) 0, .setConst (sReg 1) 1, .eq (sReg 0) (sReg 1) (uReg rOk)])
  ])
  have hloop : ∀ (inp : Str) (acc : ℕ) (st : RAMState 32),
      st.inp = inp → ValBounded st V M →
      acc + inp.length + 2 ≤ V →
      st.regs (uReg rVal) = acc → st.regs (uReg rOk) = 0 → st.regs (sReg 2) = 1 →
      ∃ st' : RAMState 32, ValBounded st' V M ∧
        st'.mem = st.mem ∧ st'.out = st.out ∧
        (∀ r : UReg, r ≠ rVal → r ≠ rOk → st'.regs (uReg r) = st.regs (uReg r)) ∧
        (match decNat inp with
         | none => st'.regs (uReg rOk) = 0
         | some (k, rest) => st'.regs (uReg rOk) = 1 ∧ st'.regs (uReg rVal) = acc + k ∧ st'.inp = rest) ∧
        ExecV loopProg st st' (8 * inp.length + 9) V M := by
    intro inp
    induction inp with
    | nil =>
      intro acc st hinp hbd hV' hrv hro hr2
      let st1 : RAMState 32 := { st with regs := Function.update st.regs (sReg 0) 0, inp := [] }
      let st2 := st1.setReg (sReg 1) 2
      let st3 := st2.setReg (sReg 1) 0
      let st4 := st3.setReg (sReg 2) 0
      let st5 := st4.setReg (sReg 1) 1
      let st6 := st5.setReg (uReg rOk) 0
      have hbd1' : ValBounded st1 V M := by
        have := hbd.setReg (r := sReg 0) (v := 0) (Nat.zero_le V); exact ⟨this.1, this.2.1, this.2.2⟩
      have hbd2' : ValBounded st2 V M := hbd1'.setReg (by omega)
      have hbd3' : ValBounded st3 V M := hbd2'.setReg (Nat.zero_le _)
      have hbd4' : ValBounded st4 V M := hbd3'.setReg (Nat.zero_le _)
      have hbd5' : ValBounded st5 V M := hbd4'.setReg (by omega)
      have hbd6' : ValBounded st6 V M := hbd5'.setReg (Nat.zero_le _)
      refine ⟨st6, hbd6', rfl, rfl, fun r _ hro' => by
        simp [st6, st5, st4, st3, st2, st1, RAMState.setReg,
          Function.update_of_ne (fun h => hro' (uReg_injective h)),
          Function.update_of_ne (uReg_ne_sReg r 0),
          Function.update_of_ne (uReg_ne_sReg r 1),
          Function.update_of_ne (uReg_ne_sReg r 2)],
        by simp [decNat, st6, RAMState.setReg], fun B hB => ?_⟩
      have hx1 : RAMProg.ExecExact (.readInp (sReg 0)) st st1 1 B M := by
        simpa [st1, hinp, readInpVal] using RAMProg.ExecExact.readInp (dst := sReg 0) (hbd.toBounded hB)
          (by simpa [st1, hinp, readInpVal] using hbd1'.toBounded hB)
      have hx2 : RAMProg.ExecExact (.setConst (sReg 1) 2) st1 st2 1 B M :=
        .setConst (hbd1'.toBounded hB) (hbd2'.toBounded hB)
      have hx3 : RAMProg.ExecExact (.eq (sReg 0) (sReg 1) (sReg 1)) st2 st3 1 B M := by
        have hr0' : st2.regs (sReg 0) = 0 := by simp [st2, st1, RAMState.setReg]
        have hr1' : st2.regs (sReg 1) = 2 := by simp [st2, RAMState.setReg]
        simpa [st3, hr0', hr1'] using RAMProg.ExecExact.eq (a := sReg 0) (b := sReg 1) (dst := sReg 1)
          (hbd2'.toBounded hB) (by simpa [st3, hr0', hr1'] using hbd3'.toBounded hB)
      have hx4 : RAMProg.ExecExact (.setConst (sReg 2) 0) st3 st4 1 B M :=
        .setConst (hbd3'.toBounded hB) (hbd4'.toBounded hB)
      have hx5 : RAMProg.ExecExact (.setConst (sReg 1) 1) st4 st5 1 B M :=
        .setConst (hbd4'.toBounded hB) (hbd5'.toBounded hB)
      have hx6 : RAMProg.ExecExact (.eq (sReg 0) (sReg 1) (uReg rOk)) st5 st6 1 B M := by
        have hr0' : st5.regs (sReg 0) = 0 := by simp [st5, st4, st3, st2, st1, RAMState.setReg]
        have hr1' : st5.regs (sReg 1) = 1 := by simp [st5, RAMState.setReg]
        simpa [st6, hr0', hr1'] using RAMProg.ExecExact.eq (a := sReg 0) (b := sReg 1) (dst := uReg rOk)
          (hbd5'.toBounded hB) (by simpa [st6, hr0', hr1'] using hbd6'.toBounded hB)
      have hxif := RAMProg.ExecExact.ifNz_false (cond := sReg 1)
        (thn := rSeq [.setConst (sReg 1) 1, .add (uReg rVal) (sReg 1) (uReg rVal)])
        (by simp [st3, RAMState.setReg]) (hx4.seq (hx5.seq hx6))
      have hxend : RAMProg.ExecExact loopProg st6 st6 1 B M :=
        .whileNz_false (hbd6'.toBounded hB) (by simp [st6, st5, st4, RAMState.setReg, Function.update_of_ne (uReg_ne_sReg rOk 2).symm])
      exact ⟨_, by simp, .whileNz_true (by omega) (hx1.seq (hx2.seq (hx3.seq hxif))) hxend⟩
    | cons b t ih =>
      intro acc st hinp hbd hV' hrv hro hr2
      cases b with
      | false =>
        let st1 : RAMState 32 := { st with regs := Function.update st.regs (sReg 0) 1, inp := t }
        let st2 := st1.setReg (sReg 1) 2
        let st3 := st2.setReg (sReg 1) 0
        let st4 := st3.setReg (sReg 2) 0
        let st5 := st4.setReg (sReg 1) 1
        let st6 := st5.setReg (uReg rOk) 1
        have hbd1' : ValBounded st1 V M := by
          have := hbd.setReg (r := sReg 0) (v := 1) (by omega)
          exact ⟨this.1, this.2.1, this.2.2⟩
        have hbd2' : ValBounded st2 V M := hbd1'.setReg (by omega)
        have hbd3' : ValBounded st3 V M := hbd2'.setReg (Nat.zero_le _)
        have hbd4' : ValBounded st4 V M := hbd3'.setReg (Nat.zero_le _)
        have hbd5' : ValBounded st5 V M := hbd4'.setReg (by omega)
        have hbd6' : ValBounded st6 V M := hbd5'.setReg (by omega)
        refine ⟨st6, hbd6', rfl, rfl, fun r _ hro' => by
          simp [st6, st5, st4, st3, st2, st1, RAMState.setReg,
            Function.update_of_ne (fun h => hro' (uReg_injective h)),
            Function.update_of_ne (uReg_ne_sReg r 0),
            Function.update_of_ne (uReg_ne_sReg r 1),
            Function.update_of_ne (uReg_ne_sReg r 2)],
          by simp [decNat, st6, st5, st4, st3, st2, st1, RAMState.setReg,
              Function.update_of_ne hne_u,
              Function.update_of_ne (uReg_ne_sReg rVal 0),
              Function.update_of_ne (uReg_ne_sReg rVal 1),
              Function.update_of_ne (uReg_ne_sReg rVal 2), hrv], fun B hB => ?_⟩
        have hx1 : RAMProg.ExecExact (.readInp (sReg 0)) st st1 1 B M := by
          simpa [st1, hinp, readInpVal] using RAMProg.ExecExact.readInp (dst := sReg 0) (hbd.toBounded hB)
            (by simpa [st1, hinp, readInpVal] using hbd1'.toBounded hB)
        have hx2 : RAMProg.ExecExact (.setConst (sReg 1) 2) st1 st2 1 B M :=
          .setConst (hbd1'.toBounded hB) (hbd2'.toBounded hB)
        have hx3 : RAMProg.ExecExact (.eq (sReg 0) (sReg 1) (sReg 1)) st2 st3 1 B M := by
          have hr0' : st2.regs (sReg 0) = 1 := by simp [st2, st1, RAMState.setReg]
          have hr1' : st2.regs (sReg 1) = 2 := by simp [st2, RAMState.setReg]
          simpa [st3, hr0', hr1'] using RAMProg.ExecExact.eq (a := sReg 0) (b := sReg 1) (dst := sReg 1)
            (hbd2'.toBounded hB) (by simpa [st3, hr0', hr1'] using hbd3'.toBounded hB)
        have hx4 : RAMProg.ExecExact (.setConst (sReg 2) 0) st3 st4 1 B M :=
          .setConst (hbd3'.toBounded hB) (hbd4'.toBounded hB)
        have hx5 : RAMProg.ExecExact (.setConst (sReg 1) 1) st4 st5 1 B M :=
          .setConst (hbd4'.toBounded hB) (hbd5'.toBounded hB)
        have hx6 : RAMProg.ExecExact (.eq (sReg 0) (sReg 1) (uReg rOk)) st5 st6 1 B M := by
          have hr0' : st5.regs (sReg 0) = 1 := by simp [st5, st4, st3, st2, st1, RAMState.setReg]
          have hr1' : st5.regs (sReg 1) = 1 := by simp [st5, RAMState.setReg]
          simpa [st6, hr0', hr1'] using RAMProg.ExecExact.eq (a := sReg 0) (b := sReg 1) (dst := uReg rOk)
            (hbd5'.toBounded hB) (by simpa [st6, hr0', hr1'] using hbd6'.toBounded hB)
        have hxif := RAMProg.ExecExact.ifNz_false (cond := sReg 1)
          (thn := rSeq [.setConst (sReg 1) 1, .add (uReg rVal) (sReg 1) (uReg rVal)])
          (by simp [st3, RAMState.setReg]) (hx4.seq (hx5.seq hx6))
        have hxend : RAMProg.ExecExact loopProg st6 st6 1 B M :=
          .whileNz_false (hbd6'.toBounded hB) (by simp [st6, st5, st4, RAMState.setReg, Function.update_of_ne (uReg_ne_sReg rOk 2).symm])
        exact ⟨_, by simp, .whileNz_true (by omega) (hx1.seq (hx2.seq (hx3.seq hxif))) hxend⟩
      | true =>
        let st1 : RAMState 32 := { st with regs := Function.update st.regs (sReg 0) 2, inp := t }
        let st2 := st1.setReg (sReg 1) 2
        let st3 := st2.setReg (sReg 1) 1
        let st4 := st3.setReg (sReg 1) 1
        let st5 := st4.setReg (uReg rVal) (acc + 1)
        have hbd1' : ValBounded st1 V M := by
          have := hbd.setReg (r := sReg 0) (v := 2) (by omega)
          exact ⟨this.1, this.2.1, this.2.2⟩
        have hbd2' : ValBounded st2 V M := hbd1'.setReg (by omega)
        have hbd3' : ValBounded st3 V M := hbd2'.setReg (by omega)
        have hbd4' : ValBounded st4 V M := hbd3'.setReg (by omega)
        have hbd5' : ValBounded st5 V M := hbd4'.setReg (by simp at hV'; omega)
        have hst5_val : st5.regs (uReg rVal) = acc + 1 := by simp [st5, RAMState.setReg]
        have hst5_ok : st5.regs (uReg rOk) = 0 := by
          simp [st5, st4, st3, st2, st1, RAMState.setReg, Function.update_of_ne hne_u.symm,
            Function.update_of_ne (uReg_ne_sReg rOk 0), Function.update_of_ne (uReg_ne_sReg rOk 1), hro]
        have hst5_2 : st5.regs (sReg 2) = 1 := by
          simp [st5, st4, st3, st2, st1, RAMState.setReg,
            Function.update_of_ne (uReg_ne_sReg rVal 2).symm, hr2]
        obtain ⟨stEnd, hbdEnd, hmEnd, hoEnd, hagEnd, hdecEnd, hexEnd⟩ :=
          ih (acc + 1) st5 rfl hbd5' (by simp at hV'; omega) hst5_val hst5_ok hst5_2
        refine ⟨stEnd, hbdEnd, hmEnd, hoEnd, ?_, ?_, fun B hB => ?_⟩
        · intro r hrv' hro'
          rw [hagEnd r hrv' hro']
          simp [st5, st4, st3, st2, st1, RAMState.setReg,
            Function.update_of_ne (fun h => hrv' (uReg_injective h)),
            Function.update_of_ne (uReg_ne_sReg r 0),
            Function.update_of_ne (uReg_ne_sReg r 1)]
        · simp only [decNat]
          cases hd : decNat t with
          | none => rw [hd] at hdecEnd; exact hdecEnd
          | some p =>
            rw [hd] at hdecEnd
            rcases hdecEnd with ⟨h1, h2, h3⟩
            exact ⟨h1, by omega, h3⟩
        · have hx1 : RAMProg.ExecExact (.readInp (sReg 0)) st st1 1 B M := by
            simpa [st1, hinp, readInpVal] using RAMProg.ExecExact.readInp (dst := sReg 0) (hbd.toBounded hB)
              (by simpa [st1, hinp, readInpVal] using hbd1'.toBounded hB)
          have hx2 : RAMProg.ExecExact (.setConst (sReg 1) 2) st1 st2 1 B M :=
            .setConst (hbd1'.toBounded hB) (hbd2'.toBounded hB)
          have hx3 : RAMProg.ExecExact (.eq (sReg 0) (sReg 1) (sReg 1)) st2 st3 1 B M := by
            have hr0' : st2.regs (sReg 0) = 2 := by simp [st2, st1, RAMState.setReg]
            have hr1' : st2.regs (sReg 1) = 2 := by simp [st2, RAMState.setReg]
            simpa [st3, hr0', hr1'] using RAMProg.ExecExact.eq (a := sReg 0) (b := sReg 1) (dst := sReg 1)
              (hbd2'.toBounded hB) (by simpa [st3, hr0', hr1'] using hbd3'.toBounded hB)
          have hx4 : RAMProg.ExecExact (.setConst (sReg 1) 1) st3 st4 1 B M :=
            .setConst (hbd3'.toBounded hB) (hbd4'.toBounded hB)
          have hx5 : RAMProg.ExecExact (.add (uReg rVal) (sReg 1) (uReg rVal)) st4 st5 1 B M := by
            have hrv' : st4.regs (uReg rVal) = acc := by
              simp [st4, st3, st2, st1, RAMState.setReg,
                Function.update_of_ne (uReg_ne_sReg rVal 0),
                Function.update_of_ne (uReg_ne_sReg rVal 1), hrv]
            have hr1' : st4.regs (sReg 1) = 1 := by simp [st4, RAMState.setReg]
            simpa [st5, hrv', hr1'] using RAMProg.ExecExact.add (a := uReg rVal) (b := sReg 1) (dst := uReg rVal)
              (hbd4'.toBounded hB) (by simpa [st5, hrv', hr1'] using hbd5'.toBounded hB)
          have hxif := RAMProg.ExecExact.ifNz_true (cond := sReg 1)
            (els := rSeq [.setConst (sReg 2) 0, .setConst (sReg 1) 1, .eq (sReg 0) (sReg 1) (uReg rOk)])
            (by simp [st3, RAMState.setReg]) (hx4.seq hx5)
          obtain ⟨k2, hk2, hx2'⟩ := hexEnd B hB
          exact ⟨_, by simp; omega, .whileNz_true (by omega) (hx1.seq (hx2.seq (hx3.seq hxif))) hx2'⟩
  obtain ⟨sEnd, hbdEnd, hmEnd, hoEnd, hagEnd, hdecEnd, hexEnd⟩ :=
    hloop s.inp 0 s3 rfl hbd3 (by omega)
      (by simp [s3, s2, s1, RAMState.setReg, Function.update_of_ne (uReg_ne_sReg rVal 2), Function.update_of_ne hne_u])
      (by simp [s3, s2, RAMState.setReg, Function.update_of_ne (uReg_ne_sReg rOk 2)])
      (by simp [s3, RAMState.setReg])
  refine ⟨sEnd, hbdEnd, hmEnd, hoEnd, ?_, ?_, ?_⟩
  · intro r hrv hro
    rw [hagEnd r hrv hro]
    simp [s3, s2, s1, RAMState.setReg, Function.update_of_ne (uReg_ne_sReg r 2),
      Function.update_of_ne (fun h => hro (uReg_injective h)),
      Function.update_of_ne (fun h => hrv (uReg_injective h))]
  · cases hd : decNat s.inp with
    | none => rw [hd] at hdecEnd; exact hdecEnd
    | some p => rw [hd] at hdecEnd; simpa using hdecEnd
  · have hcomp : rReadUnary rVal rOk =
        .seq (.setConst (uReg rVal) 0) (.seq (.setConst (uReg rOk) 0) (.seq (.setConst (sReg 2) 1) loopProg)) := rfl
    rw [hcomp]
    intro B hB
    obtain ⟨k1, hk1, hx1⟩ := hex123 B hB
    obtain ⟨k2, hk2, hx2⟩ := hexEnd B hB
    cases hx1 with
    | seq hxa hxb =>
      cases hxb with
      | seq hxb1 hxb2 =>
        exact ⟨_, by omega, hxa.seq (hxb1.seq (hxb2.seq hx2))⟩

/-- Read binary `decBinNat` from `s.inp` into `rVal`, setting `rOk = 1` on success and `0` on failure. -/
def rReadBinNat (rVal rOk : UReg) : RAMProg 32 :=
  rSeq [
    .setConst (uReg rVal) 0,
    .setConst (uReg rOk) 0,
    .setConst (sReg 2) 1,
    .setConst (sReg 3) 1,
    .whileNz (sReg 3) (rSeq [
      .readInp (sReg 0),
      .setConst (sReg 1) 2,
      .eq (sReg 0) (sReg 1) (sReg 1),
      .ifNz (sReg 1)
        (rSeq [
          .readInp (sReg 0),
          .setConst (sReg 1) 0,
          .eq (sReg 0) (sReg 1) (sReg 1),
          .ifNz (sReg 1)
            (.setConst (sReg 3) 0)
            (rSeq [
              .setConst (sReg 1) 2,
              .eq (sReg 0) (sReg 1) (sReg 1),
              .ifNz (sReg 1) (.add (uReg rVal) (sReg 2) (uReg rVal)) .skip,
              .setConst (sReg 1) 2,
              .mul (sReg 2) (sReg 1) (sReg 2)
            ])
        ])
        (rSeq [.setConst (sReg 3) 0, .setConst (sReg 1) 1, .eq (sReg 0) (sReg 1) (uReg rOk)])
    ])
  ]

lemma rReadBinNat_execV {rVal rOk : UReg} (hne : rVal ≠ rOk) {s : RAMState 32} {V M : ℕ}
    (hs : ValBounded s V M) (hV : 2 ^ (s.inp.length + 1) + 2 ≤ V) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.out = s.out ∧
      (∀ r : UReg, r ≠ rVal → r ≠ rOk → s'.regs (uReg r) = s.regs (uReg r)) ∧
      (match decBinNat s.inp with
       | none => s'.regs (uReg rOk) = 0 ∧ s'.inp.length ≤ s.inp.length
       | some (v, rest) => s'.regs (uReg rOk) = 1 ∧ s'.regs (uReg rVal) = v ∧ s'.inp = rest) ∧
      ExecV (rReadBinNat rVal rOk) s s' (16 * s.inp.length + 14) V M := by
  have hne_u : uReg rVal ≠ uReg rOk := fun h => hne (uReg_injective h)
  let loopProg : RAMProg 32 := .whileNz (sReg 3) (rSeq [
    .readInp (sReg 0),
    .setConst (sReg 1) 2,
    .eq (sReg 0) (sReg 1) (sReg 1),
    .ifNz (sReg 1)
      (rSeq [
        .readInp (sReg 0),
        .setConst (sReg 1) 0,
        .eq (sReg 0) (sReg 1) (sReg 1),
        .ifNz (sReg 1)
          (.setConst (sReg 3) 0)
          (rSeq [
            .setConst (sReg 1) 2,
            .eq (sReg 0) (sReg 1) (sReg 1),
            .ifNz (sReg 1) (.add (uReg rVal) (sReg 2) (uReg rVal)) .skip,
            .setConst (sReg 1) 2,
            .mul (sReg 2) (sReg 1) (sReg 2)
          ])
      ])
      (rSeq [.setConst (sReg 3) 0, .setConst (sReg 1) 1, .eq (sReg 0) (sReg 1) (uReg rOk)])
  ])
  -- Strong induction on `n = inp.length`
  have hloop : ∀ (n : ℕ) (inp : Str) (acc pow : ℕ) (st : RAMState 32),
      inp.length ≤ n → st.inp = inp → ValBounded st V M →
      acc < pow → pow * 2 ^ (inp.length + 1) + 2 ≤ V →
      st.regs (uReg rVal) = acc → st.regs (uReg rOk) = 0 →
      st.regs (sReg 2) = pow → st.regs (sReg 3) = 1 →
      ∃ st' : RAMState 32, ValBounded st' V M ∧
        st'.mem = st.mem ∧ st'.out = st.out ∧
        (∀ r : UReg, r ≠ rVal → r ≠ rOk → st'.regs (uReg r) = st.regs (uReg r)) ∧
        (match decBinNatAux inp acc pow with
         | none => st'.regs (uReg rOk) = 0 ∧ st'.inp.length ≤ inp.length
         | some (v, rest) => st'.regs (uReg rOk) = 1 ∧ st'.regs (uReg rVal) = v ∧ st'.inp = rest) ∧
        ExecV loopProg st st' (16 * inp.length + 10) V M := by
    intro n
    induction n with
    | zero =>
      intro inp acc pow st hlen hinp hbd _ hV' _ _ _ hr3
      have hnil : inp = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      let st1 : RAMState 32 := { st with regs := Function.update st.regs (sReg 0) 0, inp := [] }
      let st2 := st1.setReg (sReg 1) 2
      let st3 := st2.setReg (sReg 1) 0
      let st4 := st3.setReg (sReg 3) 0
      let st5 := st4.setReg (sReg 1) 1
      let st6 := st5.setReg (uReg rOk) 0
      have hbd1' : ValBounded st1 V M := by
        have := hbd.setReg (r := sReg 0) (v := 0) (Nat.zero_le V); exact ⟨this.1, this.2.1, this.2.2⟩
      have hbd2' : ValBounded st2 V M := hbd1'.setReg (by omega)
      have hbd3' : ValBounded st3 V M := hbd2'.setReg (Nat.zero_le _)
      have hbd4' : ValBounded st4 V M := hbd3'.setReg (Nat.zero_le _)
      have hbd5' : ValBounded st5 V M := hbd4'.setReg (by omega)
      have hbd6' : ValBounded st6 V M := hbd5'.setReg (Nat.zero_le _)
      refine ⟨st6, hbd6', rfl, rfl, fun r _ hro' => by
        simp [st6, st5, st4, st3, st2, st1, RAMState.setReg,
          Function.update_of_ne (fun h => hro' (uReg_injective h)),
          Function.update_of_ne (uReg_ne_sReg r 0),
          Function.update_of_ne (uReg_ne_sReg r 1),
          Function.update_of_ne (uReg_ne_sReg r 3)],
        by simp [decBinNatAux, st6, st5, st4, st3, st2, st1, RAMState.setReg], fun B hB => ?_⟩
      have hx1 : RAMProg.ExecExact (.readInp (sReg 0)) st st1 1 B M := by
        simpa [st1, hinp, readInpVal] using RAMProg.ExecExact.readInp (dst := sReg 0) (hbd.toBounded hB)
          (by simpa [st1, hinp, readInpVal] using hbd1'.toBounded hB)
      have hx2 : RAMProg.ExecExact (.setConst (sReg 1) 2) st1 st2 1 B M :=
        .setConst (hbd1'.toBounded hB) (hbd2'.toBounded hB)
      have hx3 : RAMProg.ExecExact (.eq (sReg 0) (sReg 1) (sReg 1)) st2 st3 1 B M := by
        have hr0' : st2.regs (sReg 0) = 0 := by simp [st2, st1, RAMState.setReg]
        have hr1' : st2.regs (sReg 1) = 2 := by simp [st2, RAMState.setReg]
        simpa [st3, hr0', hr1'] using RAMProg.ExecExact.eq (a := sReg 0) (b := sReg 1) (dst := sReg 1)
          (hbd2'.toBounded hB) (by simpa [st3, hr0', hr1'] using hbd3'.toBounded hB)
      have hx4 : RAMProg.ExecExact (.setConst (sReg 3) 0) st3 st4 1 B M :=
        .setConst (hbd3'.toBounded hB) (hbd4'.toBounded hB)
      have hx5 : RAMProg.ExecExact (.setConst (sReg 1) 1) st4 st5 1 B M :=
        .setConst (hbd4'.toBounded hB) (hbd5'.toBounded hB)
      have hx6 : RAMProg.ExecExact (.eq (sReg 0) (sReg 1) (uReg rOk)) st5 st6 1 B M := by
        have hr0' : st5.regs (sReg 0) = 0 := by simp [st5, st4, st3, st2, st1, RAMState.setReg]
        have hr1' : st5.regs (sReg 1) = 1 := by simp [st5, RAMState.setReg]
        simpa [st6, hr0', hr1'] using RAMProg.ExecExact.eq (a := sReg 0) (b := sReg 1) (dst := uReg rOk)
          (hbd5'.toBounded hB) (by simpa [st6, hr0', hr1'] using hbd6'.toBounded hB)
      have hxif := RAMProg.ExecExact.ifNz_false (cond := sReg 1)
        (thn := rSeq [
          .readInp (sReg 0),
          .setConst (sReg 1) 0,
          .eq (sReg 0) (sReg 1) (sReg 1),
          .ifNz (sReg 1)
            (.setConst (sReg 3) 0)
            (rSeq [
              .setConst (sReg 1) 2,
              .eq (sReg 0) (sReg 1) (sReg 1),
              .ifNz (sReg 1) (.add (uReg rVal) (sReg 2) (uReg rVal)) .skip,
              .setConst (sReg 1) 2,
              .mul (sReg 2) (sReg 1) (sReg 2)
            ])
        ]) (by simp [st3, RAMState.setReg]) (hx4.seq (hx5.seq hx6))
      have hxend : RAMProg.ExecExact loopProg st6 st6 1 B M :=
        .whileNz_false (hbd6'.toBounded hB) (by simp [st6, st5, st4, RAMState.setReg, Function.update_of_ne (uReg_ne_sReg rOk 3).symm])
      exact ⟨_, by simp, .whileNz_true (by omega) (hx1.seq (hx2.seq (hx3.seq hxif))) hxend⟩
    | succ m ih =>
      intro inp acc pow st hlen hinp hbd hacc hV' hrv hro hr2 hr3
      cases inp with
      | nil => exact ih [] acc pow st (by simp) hinp hbd hacc hV' hrv hro hr2 hr3
      | cons b1 rest1 =>
        cases b1 with
        | false =>
          let st1 : RAMState 32 := { st with regs := Function.update st.regs (sReg 0) 1, inp := rest1 }
          let st2 := st1.setReg (sReg 1) 2
          let st3 := st2.setReg (sReg 1) 0
          let st4 := st3.setReg (sReg 3) 0
          let st5 := st4.setReg (sReg 1) 1
          let st6 := st5.setReg (uReg rOk) 1
          have hbd1' : ValBounded st1 V M := by
            have := hbd.setReg (r := sReg 0) (v := 1) (by omega); exact ⟨this.1, this.2.1, this.2.2⟩
          have hbd2' : ValBounded st2 V M := hbd1'.setReg (by omega)
          have hbd3' : ValBounded st3 V M := hbd2'.setReg (Nat.zero_le _)
          have hbd4' : ValBounded st4 V M := hbd3'.setReg (Nat.zero_le _)
          have hbd5' : ValBounded st5 V M := hbd4'.setReg (by omega)
          have hbd6' : ValBounded st6 V M := hbd5'.setReg (by omega)
          refine ⟨st6, hbd6', rfl, rfl, fun r _ hro' => by
            simp [st6, st5, st4, st3, st2, st1, RAMState.setReg,
              Function.update_of_ne (fun h => hro' (uReg_injective h)),
              Function.update_of_ne (uReg_ne_sReg r 0),
              Function.update_of_ne (uReg_ne_sReg r 1),
              Function.update_of_ne (uReg_ne_sReg r 3)],
            by simp [decBinNatAux, st6, st5, st4, st3, st2, st1, RAMState.setReg,
                Function.update_of_ne hne_u,
                Function.update_of_ne (uReg_ne_sReg rVal 0),
                Function.update_of_ne (uReg_ne_sReg rVal 1),
                Function.update_of_ne (uReg_ne_sReg rVal 3), hrv], fun B hB => ?_⟩
          have hx1 : RAMProg.ExecExact (.readInp (sReg 0)) st st1 1 B M := by
            simpa [st1, hinp, readInpVal] using RAMProg.ExecExact.readInp (dst := sReg 0) (hbd.toBounded hB)
              (by simpa [st1, hinp, readInpVal] using hbd1'.toBounded hB)
          have hx2 : RAMProg.ExecExact (.setConst (sReg 1) 2) st1 st2 1 B M :=
            .setConst (hbd1'.toBounded hB) (hbd2'.toBounded hB)
          have hx3 : RAMProg.ExecExact (.eq (sReg 0) (sReg 1) (sReg 1)) st2 st3 1 B M := by
            have hr0' : st2.regs (sReg 0) = 1 := by simp [st2, st1, RAMState.setReg]
            have hr1' : st2.regs (sReg 1) = 2 := by simp [st2, RAMState.setReg]
            simpa [st3, hr0', hr1'] using RAMProg.ExecExact.eq (a := sReg 0) (b := sReg 1) (dst := sReg 1)
              (hbd2'.toBounded hB) (by simpa [st3, hr0', hr1'] using hbd3'.toBounded hB)
          have hx4 : RAMProg.ExecExact (.setConst (sReg 3) 0) st3 st4 1 B M :=
            .setConst (hbd3'.toBounded hB) (hbd4'.toBounded hB)
          have hx5 : RAMProg.ExecExact (.setConst (sReg 1) 1) st4 st5 1 B M :=
            .setConst (hbd4'.toBounded hB) (hbd5'.toBounded hB)
          have hx6 : RAMProg.ExecExact (.eq (sReg 0) (sReg 1) (uReg rOk)) st5 st6 1 B M := by
            have hr0' : st5.regs (sReg 0) = 1 := by simp [st5, st4, st3, st2, st1, RAMState.setReg]
            have hr1' : st5.regs (sReg 1) = 1 := by simp [st5, RAMState.setReg]
            simpa [st6, hr0', hr1'] using RAMProg.ExecExact.eq (a := sReg 0) (b := sReg 1) (dst := uReg rOk)
              (hbd5'.toBounded hB) (by simpa [st6, hr0', hr1'] using hbd6'.toBounded hB)
          have hxif := RAMProg.ExecExact.ifNz_false (cond := sReg 1)
            (thn := rSeq [
              .readInp (sReg 0),
              .setConst (sReg 1) 0,
              .eq (sReg 0) (sReg 1) (sReg 1),
              .ifNz (sReg 1)
                (.setConst (sReg 3) 0)
                (rSeq [
                  .setConst (sReg 1) 2,
                  .eq (sReg 0) (sReg 1) (sReg 1),
                  .ifNz (sReg 1) (.add (uReg rVal) (sReg 2) (uReg rVal)) .skip,
                  .setConst (sReg 1) 2,
                  .mul (sReg 2) (sReg 1) (sReg 2)
                ])
            ]) (by simp [st3, RAMState.setReg]) (hx4.seq (hx5.seq hx6))
          have hxend : RAMProg.ExecExact loopProg st6 st6 1 B M :=
            .whileNz_false (hbd6'.toBounded hB) (by simp [st6, st5, st4, RAMState.setReg, Function.update_of_ne (uReg_ne_sReg rOk 3).symm])
          exact ⟨_, by simp, .whileNz_true (by omega) (hx1.seq (hx2.seq (hx3.seq hxif))) hxend⟩
        | true =>
          cases rest1 with
          | nil =>
            let st1 : RAMState 32 := { st with regs := Function.update st.regs (sReg 0) 2, inp := [] }
            let st2 := st1.setReg (sReg 1) 2
            let st3 := st2.setReg (sReg 1) 1
            let st4 : RAMState 32 := { st3 with regs := Function.update st3.regs (sReg 0) 0, inp := [] }
            let st5 := st4.setReg (sReg 1) 0
            let st6 := st5.setReg (sReg 1) 1
            let st7 := st6.setReg (sReg 3) 0
            have hbd1' : ValBounded st1 V M := by
              have := hbd.setReg (r := sReg 0) (v := 2) (by omega); exact ⟨this.1, this.2.1, this.2.2⟩
            have hbd2' : ValBounded st2 V M := hbd1'.setReg (by omega)
            have hbd3' : ValBounded st3 V M := hbd2'.setReg (by omega)
            have hbd4' : ValBounded st4 V M := by
              have := hbd3'.setReg (r := sReg 0) (v := 0) (Nat.zero_le V); exact ⟨this.1, this.2.1, this.2.2⟩
            have hbd5' : ValBounded st5 V M := hbd4'.setReg (Nat.zero_le _)
            have hbd6' : ValBounded st6 V M := hbd5'.setReg (by omega)
            have hbd7' : ValBounded st7 V M := hbd6'.setReg (Nat.zero_le _)
            refine ⟨st7, hbd7', rfl, rfl, fun r _ _ => by
              simp [st7, st6, st5, st4, st3, st2, st1, RAMState.setReg,
                Function.update_of_ne (uReg_ne_sReg r 0),
                Function.update_of_ne (uReg_ne_sReg r 1),
                Function.update_of_ne (uReg_ne_sReg r 3)],
              by simp [decBinNatAux, st7, st6, st5, st4, st3, st2, st1, RAMState.setReg,
                  Function.update_of_ne (uReg_ne_sReg rOk 0),
                  Function.update_of_ne (uReg_ne_sReg rOk 1),
                  Function.update_of_ne (uReg_ne_sReg rOk 3), hro], fun B hB => ?_⟩
            have hx1 : RAMProg.ExecExact (.readInp (sReg 0)) st st1 1 B M := by
              simpa [st1, hinp, readInpVal] using RAMProg.ExecExact.readInp (dst := sReg 0) (hbd.toBounded hB)
                (by simpa [st1, hinp, readInpVal] using hbd1'.toBounded hB)
            have hx2 : RAMProg.ExecExact (.setConst (sReg 1) 2) st1 st2 1 B M :=
              .setConst (hbd1'.toBounded hB) (hbd2'.toBounded hB)
            have hx3 : RAMProg.ExecExact (.eq (sReg 0) (sReg 1) (sReg 1)) st2 st3 1 B M := by
              have hr0' : st2.regs (sReg 0) = 2 := by simp [st2, st1, RAMState.setReg]
              have hr1' : st2.regs (sReg 1) = 2 := by simp [st2, RAMState.setReg]
              simpa [st3, hr0', hr1'] using RAMProg.ExecExact.eq (a := sReg 0) (b := sReg 1) (dst := sReg 1)
                (hbd2'.toBounded hB) (by simpa [st3, hr0', hr1'] using hbd3'.toBounded hB)
            have hx4 : RAMProg.ExecExact (.readInp (sReg 0)) st3 st4 1 B M := by
              have hinp3 : st3.inp = [] := rfl
              simpa [st4, hinp3, readInpVal] using RAMProg.ExecExact.readInp (dst := sReg 0) (hbd3'.toBounded hB)
                (by simpa [st4, hinp3, readInpVal] using hbd4'.toBounded hB)
            have hx5 : RAMProg.ExecExact (.setConst (sReg 1) 0) st4 st5 1 B M :=
              .setConst (hbd4'.toBounded hB) (hbd5'.toBounded hB)
            have hx6 : RAMProg.ExecExact (.eq (sReg 0) (sReg 1) (sReg 1)) st5 st6 1 B M := by
              have hr0' : st5.regs (sReg 0) = 0 := by simp [st5, st4, RAMState.setReg]
              have hr1' : st5.regs (sReg 1) = 0 := by simp [st5, RAMState.setReg]
              simpa [st6, hr0', hr1'] using RAMProg.ExecExact.eq (a := sReg 0) (b := sReg 1) (dst := sReg 1)
                (hbd5'.toBounded hB) (by simpa [st6, hr0', hr1'] using hbd6'.toBounded hB)
            have hx7 : RAMProg.ExecExact (.setConst (sReg 3) 0) st6 st7 1 B M :=
              .setConst (hbd6'.toBounded hB) (hbd7'.toBounded hB)
            have hxif2 := RAMProg.ExecExact.ifNz_true (cond := sReg 1)
              (els := rSeq [
                .setConst (sReg 1) 2,
                .eq (sReg 0) (sReg 1) (sReg 1),
                .ifNz (sReg 1) (.add (uReg rVal) (sReg 2) (uReg rVal)) .skip,
                .setConst (sReg 1) 2,
                .mul (sReg 2) (sReg 1) (sReg 2)
              ]) (by simp [st6, RAMState.setReg]) hx7
            have hxif1 := RAMProg.ExecExact.ifNz_true (cond := sReg 1)
              (els := rSeq [.setConst (sReg 3) 0, .setConst (sReg 1) 1, .eq (sReg 0) (sReg 1) (uReg rOk)])
              (by simp [st3, RAMState.setReg]) (hx4.seq (hx5.seq (hx6.seq hxif2)))
            have hxend : RAMProg.ExecExact loopProg st7 st7 1 B M :=
              .whileNz_false (hbd7'.toBounded hB) (by simp [st7, RAMState.setReg])
            exact ⟨_, by simp, .whileNz_true (by omega) (hx1.seq (hx2.seq (hx3.seq hxif1))) hxend⟩
          | cons b2 rest2 =>
            let st1 : RAMState 32 := { st with regs := Function.update st.regs (sReg 0) 2, inp := b2 :: rest2 }
            let st2 := st1.setReg (sReg 1) 2
            let st3 := st2.setReg (sReg 1) 1
            let bVal := if b2 then 2 else 1
            let st4 : RAMState 32 := { st3 with regs := Function.update st3.regs (sReg 0) bVal, inp := rest2 }
            let st5 := st4.setReg (sReg 1) 0
            let st6 := st5.setReg (sReg 1) 0
            let st7 := st6.setReg (sReg 1) 2
            let st8 := st7.setReg (sReg 1) (if b2 then 1 else 0)
            let acc' := if b2 then acc + pow else acc
            let st9 := if b2 then st8.setReg (uReg rVal) acc' else st8
            let st10 := st9.setReg (sReg 1) 2
            let st11 := st10.setReg (sReg 2) (2 * pow)
            have hpow2_le : 2 * pow * 2 ^ (rest2.length + 1) + 2 ≤ V := by
              have h2 : 2 ^ ((true :: b2 :: rest2).length + 1) = 4 * 2 ^ (rest2.length + 1) := by
                simp; ring
              rw [h2] at hV'
              have hle : 2 * (pow * 2 ^ (rest2.length + 1)) ≤ 4 * (pow * 2 ^ (rest2.length + 1)) := by omega
              have heq1 : 2 * pow * 2 ^ (rest2.length + 1) = 2 * (pow * 2 ^ (rest2.length + 1)) := by ring
              have heq2 : pow * (4 * 2 ^ (rest2.length + 1)) = 4 * (pow * 2 ^ (rest2.length + 1)) := by ring
              omega
            have h2powV : 2 * pow ≤ V := by
              have : 1 ≤ 2 ^ (rest2.length + 1) := Nat.one_le_pow _ 2 (by decide)
              nlinarith
            have hacc'V : acc' ≤ V := by dsimp [acc']; split_ifs <;> omega
            have hbd1' : ValBounded st1 V M := by
              have := hbd.setReg (r := sReg 0) (v := 2) (by omega); exact ⟨this.1, this.2.1, this.2.2⟩
            have hbd2' : ValBounded st2 V M := hbd1'.setReg (by omega)
            have hbd3' : ValBounded st3 V M := hbd2'.setReg (by omega)
            have hbd4' : ValBounded st4 V M := by
              have := hbd3'.setReg (r := sReg 0) (v := bVal) (by dsimp [bVal]; split_ifs <;> omega)
              exact ⟨this.1, this.2.1, this.2.2⟩
            have hbd5' : ValBounded st5 V M := hbd4'.setReg (Nat.zero_le _)
            have hbd6' : ValBounded st6 V M := hbd5'.setReg (Nat.zero_le _)
            have hbd7' : ValBounded st7 V M := hbd6'.setReg (by omega)
            have hbd8' : ValBounded st8 V M := hbd7'.setReg (by split_ifs <;> omega)
            have hbd9' : ValBounded st9 V M := by dsimp [st9]; split_ifs; exact hbd8'.setReg hacc'V; exact hbd8'
            have hbd10' : ValBounded st10 V M := hbd9'.setReg (by omega)
            have hbd11' : ValBounded st11 V M := hbd10'.setReg h2powV
            have hst8_val : st8.regs (uReg rVal) = acc := by
              simp [st8, st7, st6, st5, st4, st3, st2, st1, RAMState.setReg,
                Function.update_of_ne (uReg_ne_sReg rVal 0),
                Function.update_of_ne (uReg_ne_sReg rVal 1), hrv]
            have hst8_2 : st8.regs (sReg 2) = pow := by
              simp [st8, st7, st6, st5, st4, st3, st2, st1, RAMState.setReg, hr2]
            have hst11_val : st11.regs (uReg rVal) = acc' := by
              simp only [st11, st10, RAMState.setReg,
                Function.update_of_ne (uReg_ne_sReg rVal 2),
                Function.update_of_ne (uReg_ne_sReg rVal 1)]
              cases b2 <;> simp [st9, acc', RAMState.setReg, hst8_val]
            have hst11_ok : st11.regs (uReg rOk) = 0 := by
              simp only [st11, st10, RAMState.setReg,
                Function.update_of_ne (uReg_ne_sReg rOk 2),
                Function.update_of_ne (uReg_ne_sReg rOk 1)]
              cases b2 <;> simp [st9, st8, st7, st6, st5, st4, st3, st2, st1, RAMState.setReg,
                Function.update_of_ne hne_u.symm,
                Function.update_of_ne (uReg_ne_sReg rOk 0),
                Function.update_of_ne (uReg_ne_sReg rOk 1), hro]
            have hst11_2 : st11.regs (sReg 2) = 2 * pow := by simp [st11, RAMState.setReg]
            have hst11_3 : st11.regs (sReg 3) = 1 := by
              simp only [st11, st10, RAMState.setReg, Function.update_of_ne (by decide : sReg 3 ≠ sReg 2),
                Function.update_of_ne (by decide : sReg 3 ≠ sReg 1)]
              cases b2 <;> simp [st9, st8, st7, st6, st5, st4, st3, st2, st1, RAMState.setReg,
                Function.update_of_ne (uReg_ne_sReg rVal 3).symm, hr3]
            have hst11_inp : st11.inp = rest2 := by cases b2 <;> rfl
            have hst11_mem : st11.mem = st.mem := by cases b2 <;> rfl
            have hst11_out : st11.out = st.out := by cases b2 <;> rfl
            obtain ⟨stEnd, hbdEnd, hmEnd, hoEnd, hagEnd, hdecEnd, hexEnd⟩ :=
              ih rest2 acc' (2 * pow) st11 (by simp at hlen; omega) hst11_inp hbd11'
                (by dsimp [acc']; split_ifs <;> omega) hpow2_le hst11_val hst11_ok hst11_2 hst11_3
            refine ⟨stEnd, hbdEnd, hmEnd.trans hst11_mem, hoEnd.trans hst11_out, ?_, ?_, fun B hB => ?_⟩
            · intro r hrv' hro'
              rw [hagEnd r hrv' hro']
              simp only [st11, st10, RAMState.setReg,
                Function.update_of_ne (uReg_ne_sReg r 2),
                Function.update_of_ne (uReg_ne_sReg r 1)]
              cases b2 <;> simp [st9, st8, st7, st6, st5, st4, st3, st2, st1, RAMState.setReg,
                Function.update_of_ne (fun h => hrv' (uReg_injective h)),
                Function.update_of_ne (uReg_ne_sReg r 0),
                Function.update_of_ne (uReg_ne_sReg r 1)]
            · simp only [decBinNatAux]
              cases hd : decBinNatAux rest2 acc' (2 * pow) with
              | none =>
                rw [hd] at hdecEnd; exact ⟨hdecEnd.1, by simp; omega⟩
              | some p => rw [hd] at hdecEnd; exact hdecEnd
            · have hx1 : RAMProg.ExecExact (.readInp (sReg 0)) st st1 1 B M := by
                simpa [st1, hinp, readInpVal] using RAMProg.ExecExact.readInp (dst := sReg 0) (hbd.toBounded hB)
                  (by simpa [st1, hinp, readInpVal] using hbd1'.toBounded hB)
              have hx2 : RAMProg.ExecExact (.setConst (sReg 1) 2) st1 st2 1 B M :=
                .setConst (hbd1'.toBounded hB) (hbd2'.toBounded hB)
              have hx3 : RAMProg.ExecExact (.eq (sReg 0) (sReg 1) (sReg 1)) st2 st3 1 B M := by
                have hr0' : st2.regs (sReg 0) = 2 := by simp [st2, st1, RAMState.setReg]
                have hr1' : st2.regs (sReg 1) = 2 := by simp [st2, RAMState.setReg]
                simpa [st3, hr0', hr1'] using RAMProg.ExecExact.eq (a := sReg 0) (b := sReg 1) (dst := sReg 1)
                  (hbd2'.toBounded hB) (by simpa [st3, hr0', hr1'] using hbd3'.toBounded hB)
              have hx4 : RAMProg.ExecExact (.readInp (sReg 0)) st3 st4 1 B M := by
                have hinp3 : st3.inp = b2 :: rest2 := rfl
                have hrv_b : readInpVal (b2 :: rest2) = bVal := by cases b2 <;> rfl
                simpa [st4, hinp3, hrv_b] using RAMProg.ExecExact.readInp (dst := sReg 0) (hbd3'.toBounded hB)
                  (by simpa [st4, hinp3, hrv_b] using hbd4'.toBounded hB)
              have hx5 : RAMProg.ExecExact (.setConst (sReg 1) 0) st4 st5 1 B M :=
                .setConst (hbd4'.toBounded hB) (hbd5'.toBounded hB)
              have hx6 : RAMProg.ExecExact (.eq (sReg 0) (sReg 1) (sReg 1)) st5 st6 1 B M := by
                have hr0' : st5.regs (sReg 0) = bVal := by simp [st5, st4, RAMState.setReg]
                have hr1' : st5.regs (sReg 1) = 0 := by simp [st5, RAMState.setReg]
                have hne0 : bVal ≠ 0 := by dsimp [bVal]; split_ifs <;> decide
                simpa [st6, hr0', hr1', hne0] using RAMProg.ExecExact.eq (a := sReg 0) (b := sReg 1) (dst := sReg 1)
                  (hbd5'.toBounded hB) (by simpa [st6, hr0', hr1', hne0] using hbd6'.toBounded hB)
              have hx7 : RAMProg.ExecExact (.setConst (sReg 1) 2) st6 st7 1 B M :=
                .setConst (hbd6'.toBounded hB) (hbd7'.toBounded hB)
              have hx8 : RAMProg.ExecExact (.eq (sReg 0) (sReg 1) (sReg 1)) st7 st8 1 B M := by
                have hr0' : st7.regs (sReg 0) = bVal := by simp [st7, st6, st5, st4, RAMState.setReg]
                have hr1' : st7.regs (sReg 1) = 2 := by simp [st7, RAMState.setReg]
                have heqb : (if bVal = 2 then 1 else 0) = (if b2 then 1 else 0) := by cases b2 <;> rfl
                simpa [st8, hr0', hr1', heqb] using RAMProg.ExecExact.eq (a := sReg 0) (b := sReg 1) (dst := sReg 1)
                  (hbd7'.toBounded hB) (by simpa [st8, hr0', hr1', heqb] using hbd8'.toBounded hB)
              have hx9 : RAMProg.ExecExact (.ifNz (sReg 1) (.add (uReg rVal) (sReg 2) (uReg rVal)) .skip) st8 st9 2 B M := by
                cases b2 with
                | false =>
                  have hc0 : st8.regs (sReg 1) = 0 := by simp [st8, RAMState.setReg]
                  simpa [st9] using RAMProg.ExecExact.ifNz_false (thn := _) hc0 (.skip (hbd8'.toBounded hB))
                | true =>
                  have hc1 : st8.regs (sReg 1) = 1 := by simp [st8, RAMState.setReg]
                  have hadd : RAMProg.ExecExact (.add (uReg rVal) (sReg 2) (uReg rVal)) st8 st9 1 B M := by
                    simpa [st9, acc', hst8_val, hst8_2] using
                      RAMProg.ExecExact.add (a := uReg rVal) (b := sReg 2) (dst := uReg rVal)
                        (hbd8'.toBounded hB) (by simpa [st9, acc', hst8_val, hst8_2] using hbd9'.toBounded hB)
                  exact .ifNz_true (by omega) hadd
              have hx10 : RAMProg.ExecExact (.setConst (sReg 1) 2) st9 st10 1 B M :=
                .setConst (hbd9'.toBounded hB) (hbd10'.toBounded hB)
              have hx11 : RAMProg.ExecExact (.mul (sReg 2) (sReg 1) (sReg 2)) st10 st11 1 B M := by
                have hr2' : st10.regs (sReg 2) = pow := by
                  simp only [st10, RAMState.setReg, Function.update_of_ne (by decide : sReg 2 ≠ sReg 1)]
                  cases b2 <;> simp [st9, RAMState.setReg, Function.update_of_ne (uReg_ne_sReg rVal 2).symm, hst8_2]
                have hr1' : st10.regs (sReg 1) = 2 := by simp [st10, RAMState.setReg]
                have hmul : pow * 2 = 2 * pow := by ring
                simpa [st11, hr2', hr1', hmul] using RAMProg.ExecExact.mul (a := sReg 2) (b := sReg 1) (dst := sReg 2)
                  (hbd10'.toBounded hB) (by simpa [st11, hr2', hr1', hmul] using hbd11'.toBounded hB)
              have hxif2 := RAMProg.ExecExact.ifNz_false (cond := sReg 1) (thn := .setConst (sReg 3) 0)
                (by simp [st6, RAMState.setReg]) (hx7.seq (hx8.seq (hx9.seq (hx10.seq hx11))))
              have hxif1 := RAMProg.ExecExact.ifNz_true (cond := sReg 1)
                (els := rSeq [.setConst (sReg 3) 0, .setConst (sReg 1) 1, .eq (sReg 0) (sReg 1) (uReg rOk)])
                (by simp [st3, RAMState.setReg]) (hx4.seq (hx5.seq (hx6.seq hxif2)))
              obtain ⟨k2, hk2, hx2'⟩ := hexEnd B hB
              exact ⟨_, by simp; omega, .whileNz_true (by omega) (hx1.seq (hx2.seq (hx3.seq hxif1))) hx2'⟩
  -- Chain setup + loop
  let s1 := s.setReg (uReg rVal) 0
  let s2 := s1.setReg (uReg rOk) 0
  let s3 := s2.setReg (sReg 2) 1
  let s4 := s3.setReg (sReg 3) 1
  have h1V : 1 ≤ V := by have := Nat.one_le_pow (s.inp.length + 1) 2 (by decide); omega
  have hbd1 : ValBounded s1 V M := hs.setReg (Nat.zero_le _)
  have hbd2 : ValBounded s2 V M := hbd1.setReg (Nat.zero_le _)
  have hbd3 : ValBounded s3 V M := hbd2.setReg h1V
  have hbd4 : ValBounded s4 V M := hbd3.setReg h1V
  obtain ⟨sEnd, hbdEnd, hmEnd, hoEnd, hagEnd, hdecEnd, hexEnd⟩ :=
    hloop s.inp.length s.inp 0 1 s4 le_rfl rfl hbd4 (by decide) (by simpa using hV)
      (by simp [s4, s3, s2, s1, RAMState.setReg, Function.update_of_ne (uReg_ne_sReg rVal 3),
        Function.update_of_ne (uReg_ne_sReg rVal 2), Function.update_of_ne hne_u])
      (by simp [s4, s3, s2, RAMState.setReg, Function.update_of_ne (uReg_ne_sReg rOk 3),
        Function.update_of_ne (uReg_ne_sReg rOk 2)])
      (by simp [s4, s3, RAMState.setReg])
      (by simp [s4, RAMState.setReg])
  refine ⟨sEnd, hbdEnd, hmEnd, hoEnd, ?_, hdecEnd, fun B hB => ?_⟩
  · intro r hrv hro
    rw [hagEnd r hrv hro]
    simp [s4, s3, s2, s1, RAMState.setReg, Function.update_of_ne (uReg_ne_sReg r 3),
      Function.update_of_ne (uReg_ne_sReg r 2),
      Function.update_of_ne (fun h => hro (uReg_injective h)),
      Function.update_of_ne (fun h => hrv (uReg_injective h))]
  · obtain ⟨k2, hk2, hx2⟩ := hexEnd B hB
    exact ⟨_, by omega,
      (RAMProg.ExecExact.setConst (hs.toBounded hB) (hbd1.toBounded hB)).seq
      ((RAMProg.ExecExact.setConst (hbd1.toBounded hB) (hbd2.toBounded hB)).seq
      ((RAMProg.ExecExact.setConst (hbd2.toBounded hB) (hbd3.toBounded hB)).seq
      ((RAMProg.ExecExact.setConst (hbd3.toBounded hB) (hbd4.toBounded hB)).seq hx2)))⟩

/-- Write binary `encBinNat` of `rVal` to `s.out` (preserves all user regs `0..23`). -/
def rWriteBinNat (rVal : UReg) : RAMProg 32 :=
  rSeq [
    .copy (uReg rVal) (sReg 0),
    .whileNz (sReg 0) (rSeq [
      .setConst (sReg 1) 1,
      .writeOut (sReg 1),
      .setConst (sReg 2) 2,
      .mod (sReg 0) (sReg 2) (sReg 1),
      .writeOut (sReg 1),
      .div (sReg 0) (sReg 2) (sReg 0)
    ]),
    .setConst (sReg 1) 0,
    .writeOut (sReg 1)
  ]

lemma rWriteBinNat_execV {rVal : UReg} {s : RAMState 32} {V M : ℕ}
    (hs : ValBounded s V M) (h2V : 2 ≤ V) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧
      s'.out = s.out ++ encBinNat (s.regs (uReg rVal)) ∧
      AgreeBelow 24 s'.regs s.regs ∧
      ExecV (rWriteBinNat rVal) s s' (7 * (bitsOfNat (s.regs (uReg rVal))).length + 4) V M := by
  let loopProg : RAMProg 32 := .whileNz (sReg 0) (rSeq [
    .setConst (sReg 1) 1,
    .writeOut (sReg 1),
    .setConst (sReg 2) 2,
    .mod (sReg 0) (sReg 2) (sReg 1),
    .writeOut (sReg 1),
    .div (sReg 0) (sReg 2) (sReg 0)
  ])
  have hloop : ∀ (n : ℕ) (v : ℕ) (st : RAMState 32),
      v ≤ n → ValBounded st V M → st.regs (sReg 0) = v →
      ∃ st' : RAMState 32, ValBounded st' V M ∧
        st'.mem = st.mem ∧ st'.inp = st.inp ∧
        st'.out = st.out ++ (bitsOfNat v).flatMap (fun b => [true, b]) ∧
        AgreeBelow 24 st'.regs st.regs ∧
        ExecV loopProg st st' (7 * (bitsOfNat v).length + 1) V M := by
    intro n
    induction n with
    | zero =>
      intro v st hv hbd hr0
      have hv0 : v = 0 := by omega
      subst hv0
      exact ⟨st, hbd, rfl, rfl, by simp [bitsOfNat], fun _ _ => rfl, fun B hB =>
        ⟨1, by omega, .whileNz_false (hbd.toBounded hB) hr0⟩⟩
    | succ m ih =>
      intro v st hv hbd hr0
      cases v with
      | zero => exact ih 0 st (Nat.zero_le _) hbd hr0
      | succ k =>
        let st1 := st.setReg (sReg 1) 1
        let st2 : RAMState 32 := { st1 with out := st1.out ++ [true] }
        let st3 := st2.setReg (sReg 2) 2
        let bitNat := (k + 1) % 2
        let st4 := st3.setReg (sReg 1) bitNat
        let st5 : RAMState 32 := { st4 with out := st4.out ++ [decide (bitNat ≠ 0)] }
        let st6 := st5.setReg (sReg 0) ((k + 1) / 2)
        have hbd1 : ValBounded st1 V M := hbd.setReg (by omega)
        have hbd3 : ValBounded st3 V M := hbd1.setReg h2V
        have hbd4 : ValBounded st4 V M := hbd3.setReg (by dsimp [bitNat]; omega)
        have hdiv_le : (k + 1) / 2 ≤ V := by have := hbd.1 (sReg 0); omega
        have hbd6 : ValBounded st6 V M := hbd4.setReg hdiv_le
        obtain ⟨stEnd, hbdEnd, hmEnd, hiEnd, hoEnd, hagEnd, hexEnd⟩ :=
          ih ((k + 1) / 2) st6 (by omega) hbd6 (by simp [st6, RAMState.setReg])
        have hbits : bitsOfNat (k + 1) = decide ((k + 1) % 2 = 1) :: bitsOfNat ((k + 1) / 2) := by
          rw [bitsOfNat.eq_def]
          rcases Nat.mod_two_eq_zero_or_one (k + 1) with hm | hm <;> simp [hm]
        have hbit_eq : decide (bitNat ≠ 0) = decide ((k + 1) % 2 = 1) := by
          dsimp [bitNat]; rcases Nat.mod_two_eq_zero_or_one (k + 1) with hm | hm <;> simp [hm]
        refine ⟨stEnd, hbdEnd, hmEnd, hiEnd, ?_, ?_, fun B hB => ?_⟩
        · rw [hbits, List.flatMap_cons, hoEnd]
          simp [st6, st5, st4, st3, st2, st1, hbit_eq, List.append_assoc]
        · intro i hi
          rw [hagEnd i hi]
          have hne0 : i ≠ sReg 0 := fun h => by have := congrArg Fin.val h; dsimp [sReg] at this; omega
          have hne1 : i ≠ sReg 1 := fun h => by have := congrArg Fin.val h; dsimp [sReg] at this; omega
          have hne2 : i ≠ sReg 2 := fun h => by have := congrArg Fin.val h; dsimp [sReg] at this; omega
          simp [st6, st5, st4, st3, st2, st1, RAMState.setReg,
            Function.update_of_ne hne0, Function.update_of_ne hne1, Function.update_of_ne hne2]
        · have hx1 : RAMProg.ExecExact (.setConst (sReg 1) 1) st st1 1 B M :=
            .setConst (hbd.toBounded hB) (hbd1.toBounded hB)
          have hx2 : RAMProg.ExecExact (.writeOut (sReg 1)) st1 st2 1 B M := by
            simpa [st2, st1, RAMState.setReg] using RAMProg.ExecExact.writeOut (src := sReg 1) (hbd1.toBounded hB)
          have hx3 : RAMProg.ExecExact (.setConst (sReg 2) 2) st2 st3 1 B M :=
            .setConst (hbd1.toBounded hB) (hbd3.toBounded hB)
          have hx4 : RAMProg.ExecExact (.mod (sReg 0) (sReg 2) (sReg 1)) st3 st4 1 B M := by
            have hr0' : st3.regs (sReg 0) = k + 1 := by simp [st3, st2, st1, RAMState.setReg, hr0]
            have hr2' : st3.regs (sReg 2) = 2 := by simp [st3, RAMState.setReg]
            simpa [st4, bitNat, hr0', hr2'] using RAMProg.ExecExact.mod (a := sReg 0) (b := sReg 2) (dst := sReg 1)
              (hbd3.toBounded hB) (by simpa [st4, bitNat, hr0', hr2'] using hbd4.toBounded hB)
          have hx5 : RAMProg.ExecExact (.writeOut (sReg 1)) st4 st5 1 B M := by
            simpa [st5, st4, RAMState.setReg] using RAMProg.ExecExact.writeOut (src := sReg 1) (hbd4.toBounded hB)
          have hx6 : RAMProg.ExecExact (.div (sReg 0) (sReg 2) (sReg 0)) st5 st6 1 B M := by
            have hbd5 : ValBounded st5 V M := hbd4
            have hr0' : st5.regs (sReg 0) = k + 1 := by simp [st5, st4, st3, st2, st1, RAMState.setReg, hr0]
            have hr2' : st5.regs (sReg 2) = 2 := by simp [st5, st4, st3, RAMState.setReg]
            simpa [st6, hr0', hr2'] using RAMProg.ExecExact.div (a := sReg 0) (b := sReg 2) (dst := sReg 0)
              (hbd5.toBounded hB) (by simpa [st6, hr0', hr2'] using hbd6.toBounded hB)
          obtain ⟨k2, hk2, hx2'⟩ := hexEnd B hB
          rw [hbits, List.length_cons]
          exact ⟨_, by omega, .whileNz_true (by omega)
            (hx1.seq (hx2.seq (hx3.seq (hx4.seq (hx5.seq hx6))))) hx2'⟩
  have henc_eq : ∀ bs : Str, bs.flatMap (fun b => [true, b]) ++ [false] = encCell bs := by
    intro bs; induction bs with
    | nil => rfl
    | cons b bs ih => simp [encCell, ih]
  let s1 := s.setReg (sReg 0) (s.regs (uReg rVal))
  have hbd1 : ValBounded s1 V M := hs.setReg (hs.1 _)
  obtain ⟨s2, hbd2, hm2, hi2, ho2, hag2, hex2⟩ :=
    hloop (s.regs (uReg rVal)) (s.regs (uReg rVal)) s1 le_rfl hbd1 (by simp [s1, RAMState.setReg])
  let s3 := s2.setReg (sReg 1) 0
  have hbd3 : ValBounded s3 V M := hbd2.setReg (Nat.zero_le _)
  let s4 : RAMState 32 := { s3 with out := s3.out ++ [false] }
  refine ⟨s4, hbd3, hm2, hi2, ?_, ?_, fun B hB => ?_⟩
  · simp [s4, s3, ho2, s1, encBinNat, List.append_assoc, henc_eq]
  · intro i hi
    have hne0 : i ≠ sReg 0 := fun h => by have := congrArg Fin.val h; dsimp [sReg] at this; omega
    have hne1 : i ≠ sReg 1 := fun h => by have := congrArg Fin.val h; dsimp [sReg] at this; omega
    simp only [s4, s3, RAMState.setReg, Function.update_of_ne hne1]
    rw [hag2 i hi]
    simp [s1, RAMState.setReg, Function.update_of_ne hne0]
  · obtain ⟨k2, hk2, hx2⟩ := hex2 B hB
    have hxw : RAMProg.ExecExact (.writeOut (sReg 1)) s3 s4 1 B M := by
      have hr1 : s3.regs (sReg 1) = 0 := by simp [s3, RAMState.setReg]
      simpa [s4, hr1] using RAMProg.ExecExact.writeOut (src := sReg 1) (hbd3.toBounded hB)
    exact ⟨1 + (k2 + (1 + 1)), by omega,
      (RAMProg.ExecExact.copy (hs.toBounded hB)).seq
      (hx2.seq ((RAMProg.ExecExact.setConst (hbd2.toBounded hB) (hbd3.toBounded hB)).seq hxw))⟩

/-- Read `encBudgetList budget xs` from `s.inp`, placing `budget` in reg 0, `xs.length` in reg 1,
    `ok ∈ {0, 1}` in reg 2, and `xs[j]` in `mem[inBase + j]`. Uses regs 3, 4, 5 as scratch. -/
def rReadBudgetList (inBase : ℕ) : RAMProg 32 :=
  rSeq [
    rReadUnary 0 2,
    .ifNz (uReg 2) (rSeq [
      rReadBinNat 1 2,
      .ifNz (uReg 2) (rSeq [
        .setConst (uReg 3) 0,
        .lt (uReg 3) (uReg 1) (uReg 4),
        .mul (uReg 4) (uReg 2) (uReg 4),
        .whileNz (uReg 4) (rSeq [
          rReadBinNat 5 2,
          .ifNz (uReg 2) (rSeq [
            rStore (.add (.const inBase) (.reg 3)) (.reg 5),
            .setConst (sReg 0) 1,
            .add (uReg 3) (sReg 0) (uReg 3)
          ]) .skip,
          .lt (uReg 3) (uReg 1) (uReg 4),
          .mul (uReg 4) (uReg 2) (uReg 4)
        ]),
        .ifNz (uReg 2) (rSeq [
          .readInp (sReg 0),
          .ifNz (sReg 0) (.setConst (uReg 2) 0) .skip
        ]) .skip
      ]) .skip
    ]) .skip
  ]

lemma rReadBudgetList_execV (inBase : ℕ) {s : RAMState 32} {V M : ℕ}
    (hs : ValBounded s V M)
    (hV : 2 ^ (s.inp.length + 1) + inBase + s.inp.length + 10 ≤ V)
    (hM : inBase + s.inp.length + 1 ≤ M) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.out = s.out ∧
      (match decBudgetList s.inp with
       | none => s'.regs (uReg 2) = 0
       | some (budget, xs) =>
           s'.regs (uReg 2) = 1 ∧ s'.regs (uReg 0) = budget ∧ s'.regs (uReg 1) = xs.length ∧
           (∀ j (hj : j < xs.length), memRead s'.mem (inBase + j) = xs[j]) ∧
           (∀ addr, addr < inBase ∨ inBase + xs.length ≤ addr → memRead s'.mem addr = memRead s.mem addr)) ∧
      ExecV (rReadBudgetList inBase) s s' (25 * s.inp.length ^ 2 + 60 * s.inp.length + 80) V M := by
  have hpow_ge : 1 ≤ 2 ^ (s.inp.length + 1) := Nat.one_le_pow _ 2 (by decide)
  obtain ⟨s1, hbd1, hm1, ho1, _, hdec1, hex1⟩ :=
    rReadUnary_execV (rVal := 0) (rOk := 2) (by decide) hs (by omega)
  cases hd1 : decNat s.inp with
  | none =>
    rw [hd1] at hdec1
    refine ⟨s1, hbd1, ho1, by simp [decBudgetList, hd1, hdec1], fun B hB => ?_⟩
    obtain ⟨k1, hk1, hx1⟩ := hex1 B hB
    exact ⟨k1 + 2, by nlinarith, hx1.seq (.ifNz_false hdec1 (.skip (hbd1.toBounded hB)))⟩
  | some p1 =>
    rcases p1 with ⟨budget, rest1⟩
    rw [hd1] at hdec1
    rcases hdec1 with ⟨hok1, hbud1, hinp1⟩
    have hlen1 : rest1.length ≤ s.inp.length := by have := decNat_length_le hd1; omega
    have hpow1 : 2 ^ (rest1.length + 1) ≤ 2 ^ (s.inp.length + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨s2, hbd2, hm2, ho2, hag2, hdec2, hex2⟩ :=
      rReadBinNat_execV (rVal := 1) (rOk := 2) (by decide) hbd1 (by rw [hinp1]; omega)
    have hs2_0 : s2.regs (uReg 0) = budget := by rw [hag2 0 (by decide) (by decide), hbud1]
    rw [hinp1] at hdec2 hex2
    cases hd2 : decBinNat rest1 with
    | none =>
      rw [hd2] at hdec2
      have hif2 : ExecV (.ifNz (uReg 2) (rSeq [
        .setConst (uReg 3) 0,
        .lt (uReg 3) (uReg 1) (uReg 4),
        .mul (uReg 4) (uReg 2) (uReg 4),
        .whileNz (uReg 4) (rSeq [
          rReadBinNat 5 2,
          .ifNz (uReg 2) (rSeq [
            rStore (.add (.const inBase) (.reg 3)) (.reg 5),
            .setConst (sReg 0) 1,
            .add (uReg 3) (sReg 0) (uReg 3)
          ]) .skip,
          .lt (uReg 3) (uReg 1) (uReg 4),
          .mul (uReg 4) (uReg 2) (uReg 4)
        ]),
        .ifNz (uReg 2) (rSeq [
          .readInp (sReg 0),
          .ifNz (sReg 0) (.setConst (uReg 2) 0) .skip
        ]) .skip
      ]) .skip) s2 s2 2 V M := fun B hB =>
        ⟨2, le_rfl, .ifNz_false hdec2.1 (.skip (hbd2.toBounded hB))⟩
      have hif1 : ExecV (.ifNz (uReg 2) (rSeq [rReadBinNat 1 2, .ifNz (uReg 2) (rSeq [
        .setConst (uReg 3) 0,
        .lt (uReg 3) (uReg 1) (uReg 4),
        .mul (uReg 4) (uReg 2) (uReg 4),
        .whileNz (uReg 4) (rSeq [
          rReadBinNat 5 2,
          .ifNz (uReg 2) (rSeq [
            rStore (.add (.const inBase) (.reg 3)) (.reg 5),
            .setConst (sReg 0) 1,
            .add (uReg 3) (sReg 0) (uReg 3)
          ]) .skip,
          .lt (uReg 3) (uReg 1) (uReg 4),
          .mul (uReg 4) (uReg 2) (uReg 4)
        ]),
        .ifNz (uReg 2) (rSeq [
          .readInp (sReg 0),
          .ifNz (sReg 0) (.setConst (uReg 2) 0) .skip
        ]) .skip
      ]) .skip]) .skip) s1 s2 (16 * rest1.length + 17) V M := fun B hB => by
        obtain ⟨k, hk, hx⟩ := (hex2.seq hif2) B hB
        exact ⟨k + 1, by omega, .ifNz_true (by omega) hx⟩
      refine ⟨s2, hbd2, ho2.trans ho1, by simp [decBudgetList, hd1, decNatList, hd2, hdec2.1], ?_⟩
      exact (hex1.seq hif1).mono (by nlinarith) le_rfl le_rfl
    | some p2 =>
      rcases p2 with ⟨n, rest2⟩
      rw [hd2] at hdec2
      rcases hdec2 with ⟨hok2, hn2, hinp2⟩
      have hlen2 : rest2.length ≤ rest1.length := by have := (decBinNat_bounds hd2).1; omega
      -- Setup loop registers: reg 3 := 0, reg 4 := (0 < n) * 1
      let s3 := s2.setReg (uReg 3) 0
      let c0 := if 0 < n then 1 else 0
      let s4 := s3.setReg (uReg 4) c0
      let s5 := s4.setReg (uReg 4) (c0 * 1)
      have hbd3 : ValBounded s3 V M := hbd2.setReg (Nat.zero_le _)
      have hbd4 : ValBounded s4 V M := hbd3.setReg (by dsimp [c0]; split_ifs <;> omega)
      have hbd5 : ValBounded s5 V M := hbd4.setReg (by dsimp [c0]; split_ifs <;> omega)
      -- Loop over `rem` elements while `idx < n ∧ ok = 1`
      let loopProg : RAMProg 32 := .whileNz (uReg 4) (rSeq [
        rReadBinNat 5 2,
        .ifNz (uReg 2) (rSeq [
          rStore (.add (.const inBase) (.reg 3)) (.reg 5),
          .setConst (sReg 0) 1,
          .add (uReg 3) (sReg 0) (uReg 3)
        ]) .skip,
        .lt (uReg 3) (uReg 1) (uReg 4),
        .mul (uReg 4) (uReg 2) (uReg 4)
      ])
      have hloop : ∀ (Lrem : ℕ) (inp : Str) (idx : ℕ) (st : RAMState 32),
          inp.length ≤ Lrem → st.inp = inp → ValBounded st V M →
          idx + inp.length ≤ s.inp.length →
          st.regs (uReg 0) = budget → st.regs (uReg 1) = n →
          st.regs (uReg 2) = 1 → st.regs (uReg 3) = idx →
          st.regs (uReg 4) = (if idx < n then 1 else 0) →
          ∃ st' : RAMState 32, ValBounded st' V M ∧
            st'.out = st.out ∧
            st'.regs (uReg 0) = budget ∧ st'.regs (uReg 1) = n ∧
            (match decNatListAux (n - idx) inp with
             | none => st'.regs (uReg 2) = 0
             | some (ys, rest') =>
                 st'.regs (uReg 2) = 1 ∧ st'.inp = rest' ∧
                 (∀ j (hj : j < ys.length), memRead st'.mem (inBase + idx + j) = ys[j]) ∧
                 (∀ addr, addr < inBase + idx ∨ inBase + idx + ys.length ≤ addr →
                   memRead st'.mem addr = memRead st.mem addr)) ∧
            ExecV loopProg st st' (25 * inp.length * (inp.length + 1) + 25) V M := by
        intro Lrem
        induction Lrem with
        | zero =>
          intro inp idx st hlr hinp hbd hidx h0 h1 h2 h3 h4
          have hnil : inp = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil
          by_cases hlt : idx < n
          · -- 1 iteration hits EOF on `rReadBinNat` and exits!
            have h4_1 : st.regs (uReg 4) = 1 := by simp [hlt] at h4; exact h4
            obtain ⟨t1, hbd_t1, hm_t1, ho_t1, hag_t1, hdec_t1, hex_t1⟩ :=
              rReadBinNat_execV (rVal := 5) (rOk := 2) (by decide) hbd (by rw [hinp]; simp; omega)
            rw [hinp] at hdec_t1 hex_t1
            have ht1_ok : t1.regs (uReg 2) = 0 := by simpa [decBinNat, decBinNatAux] using hdec_t1.1
            have ht1_0 : t1.regs (uReg 0) = budget := by rw [hag_t1 0 (by decide) (by decide), h0]
            have ht1_1 : t1.regs (uReg 1) = n := by rw [hag_t1 1 (by decide) (by decide), h1]
            have ht1_3 : t1.regs (uReg 3) = idx := by rw [hag_t1 3 (by decide) (by decide), h3]
            let t2 := t1.setReg (uReg 4) (if idx < n then 1 else 0)
            let t3 := t2.setReg (uReg 4) 0
            have hbd_t2 : ValBounded t2 V M := hbd_t1.setReg (by split_ifs <;> omega)
            have hbd_t3 : ValBounded t3 V M := hbd_t2.setReg (Nat.zero_le _)
            have hsub_ne : n - idx ≠ 0 := by omega
            have hdec_none : decNatListAux (n - idx) [] = none := by
              obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hsub_ne
              rw [hk]; rfl
            refine ⟨t3, hbd_t3, ho_t1,
              by simp [t3, t2, RAMState.setReg, ht1_0],
              by simp [t3, t2, RAMState.setReg, ht1_1],
              by rw [hdec_none]; simp [t3, t2, RAMState.setReg, ht1_ok], fun B hB => ?_⟩
            obtain ⟨k1, hk1, hx1⟩ := hex_t1 B hB
            have hxif := RAMProg.ExecExact.ifNz_false (cond := uReg 2)
              (thn := rSeq [rStore (.add (.const inBase) (.reg 3)) (.reg 5), .setConst (sReg 0) 1, .add (uReg 3) (sReg 0) (uReg 3)])
              ht1_ok (.skip (hbd_t1.toBounded hB))
            have hxlt : RAMProg.ExecExact (.lt (uReg 3) (uReg 1) (uReg 4)) t1 t2 1 B M := by
              simpa [t2, ht1_3, ht1_1] using RAMProg.ExecExact.lt (a := uReg 3) (b := uReg 1) (dst := uReg 4)
                (hbd_t1.toBounded hB) (by simpa [t2, ht1_3, ht1_1] using hbd_t2.toBounded hB)
            have hxmul : RAMProg.ExecExact (.mul (uReg 4) (uReg 2) (uReg 4)) t2 t3 1 B M := by
              have hr2' : t2.regs (uReg 2) = 0 := by simp [t2, RAMState.setReg, ht1_ok]
              simpa [t3, hr2'] using RAMProg.ExecExact.mul (a := uReg 4) (b := uReg 2) (dst := uReg 4)
                (hbd_t2.toBounded hB) (by simpa [t3, hr2'] using hbd_t3.toBounded hB)
            have hxend : RAMProg.ExecExact loopProg t3 t3 1 B M :=
              .whileNz_false (hbd_t3.toBounded hB) (by simp [t3, RAMState.setReg])
            exact ⟨_, by simp at hk1 ⊢; omega, .whileNz_true (by omega) (hx1.seq (hxif.seq (hxlt.seq hxmul))) hxend⟩
          · have h4_0 : st.regs (uReg 4) = 0 := by simp [hlt] at h4; exact h4
            have hsub0 : n - idx = 0 := by omega
            refine ⟨st, hbd, rfl, h0, h1, ?_, fun B hB => ⟨1, by omega, .whileNz_false (hbd.toBounded hB) h4_0⟩⟩
            rw [hsub0]; simp [decNatListAux, h2, hinp]
        | succ mr ih =>
          intro inp idx st hlr hinp hbd hidx h0 h1 h2 h3 h4
          by_cases hlt : idx < n
          · have h4_1 : st.regs (uReg 4) = 1 := by simp [hlt] at h4; exact h4
            have hpow_inp : 2 ^ (inp.length + 1) ≤ 2 ^ (s.inp.length + 1) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            obtain ⟨t1, hbd_t1, hm_t1, ho_t1, hag_t1, hdec_t1, hex_t1⟩ :=
              rReadBinNat_execV (rVal := 5) (rOk := 2) (by decide) hbd (by rw [hinp]; omega)
            rw [hinp] at hdec_t1 hex_t1
            have ht1_0 : t1.regs (uReg 0) = budget := by rw [hag_t1 0 (by decide) (by decide), h0]
            have ht1_1 : t1.regs (uReg 1) = n := by rw [hag_t1 1 (by decide) (by decide), h1]
            have ht1_3 : t1.regs (uReg 3) = idx := by rw [hag_t1 3 (by decide) (by decide), h3]
            have hsub_eq : n - idx = (n - (idx + 1)) + 1 := by omega
            cases hdb : decBinNat inp with
            | none =>
              rw [hdb] at hdec_t1
              let t2 := t1.setReg (uReg 4) (if idx < n then 1 else 0)
              let t3 := t2.setReg (uReg 4) 0
              have hbd_t2 : ValBounded t2 V M := hbd_t1.setReg (by split_ifs <;> omega)
              have hbd_t3 : ValBounded t3 V M := hbd_t2.setReg (Nat.zero_le _)
              refine ⟨t3, hbd_t3, ho_t1,
                by simp [t3, t2, RAMState.setReg, ht1_0],
                by simp [t3, t2, RAMState.setReg, ht1_1],
                by rw [hsub_eq]; simp [decNatListAux, hdb, t3, t2, RAMState.setReg, hdec_t1.1], fun B hB => ?_⟩
              obtain ⟨k1, hk1, hx1⟩ := hex_t1 B hB
              have hxif := RAMProg.ExecExact.ifNz_false (cond := uReg 2)
                (thn := rSeq [rStore (.add (.const inBase) (.reg 3)) (.reg 5), .setConst (sReg 0) 1, .add (uReg 3) (sReg 0) (uReg 3)])
                hdec_t1.1 (.skip (hbd_t1.toBounded hB))
              have hxlt : RAMProg.ExecExact (.lt (uReg 3) (uReg 1) (uReg 4)) t1 t2 1 B M := by
                simpa [t2, ht1_3, ht1_1] using RAMProg.ExecExact.lt (a := uReg 3) (b := uReg 1) (dst := uReg 4)
                  (hbd_t1.toBounded hB) (by simpa [t2, ht1_3, ht1_1] using hbd_t2.toBounded hB)
              have hxmul : RAMProg.ExecExact (.mul (uReg 4) (uReg 2) (uReg 4)) t2 t3 1 B M := by
                have hr2' : t2.regs (uReg 2) = 0 := by simp [t2, RAMState.setReg, hdec_t1.1]
                simpa [t3, hr2'] using RAMProg.ExecExact.mul (a := uReg 4) (b := uReg 2) (dst := uReg 4)
                  (hbd_t2.toBounded hB) (by simpa [t3, hr2'] using hbd_t3.toBounded hB)
              have hxend : RAMProg.ExecExact loopProg t3 t3 1 B M :=
                .whileNz_false (hbd_t3.toBounded hB) (by simp [t3, RAMState.setReg])
              exact ⟨_, by nlinarith, .whileNz_true (by omega) (hx1.seq (hxif.seq (hxlt.seq hxmul))) hxend⟩
            | some pv =>
              rcases pv with ⟨val, rest'⟩
              rw [hdb] at hdec_t1
              rcases hdec_t1 with ⟨ht1_ok, ht1_5, ht1_inp⟩
              have hrest_lt : rest'.length + 1 ≤ inp.length := (decBinNat_bounds hdb).1
              have hval_le : val ≤ V := by rw [← ht1_5]; exact hbd_t1.1 _
              -- Store `val` at `inBase + idx`, increment `idx`
              obtain ⟨t2, hbd_t2, hm_t2, hi_t2, ho_t2, hag_t2, hex_st⟩ :=
                rStore_execV (addr := .add (.const inBase) (.reg 3)) (val := .reg 5) hbd_t1
                  (by simp [RTerm.depth]) (by simp [RTerm.depth])
                  (by simp [RTerm.maxVal, RTerm.eval, ht1_3]; omega)
                  (by simp [RTerm.maxVal, ht1_5]; exact hval_le)
                  (by simp [RTerm.eval, ht1_3]; omega)
              have hm_t2' : t2.mem = memWrite st.mem (inBase + idx) val := by
                simpa [RTerm.eval, ht1_3, ht1_5, hm_t1] using hm_t2
              let t3 := t2.setReg (sReg 0) 1
              let t4 := t3.setReg (uReg 3) (idx + 1)
              let cNext := if idx + 1 < n then 1 else 0
              let t5 := t4.setReg (uReg 4) cNext
              let t6 := t5.setReg (uReg 4) (cNext * 1)
              have hbd_t3 : ValBounded t3 V M := hbd_t2.setReg (by omega)
              have hbd_t4 : ValBounded t4 V M := hbd_t3.setReg (by omega)
              have hbd_t5 : ValBounded t5 V M := hbd_t4.setReg (by dsimp [cNext]; split_ifs <;> omega)
              have hbd_t6 : ValBounded t6 V M := hbd_t5.setReg (by dsimp [cNext]; split_ifs <;> omega)
              have ht6_0 : t6.regs (uReg 0) = budget := by
                simp [t6, t5, t4, t3, RAMState.setReg, Function.update_of_ne (uReg_ne_sReg 0 0),
                  hag_t2 (uReg 0) (by decide), ht1_0]
              have ht6_1 : t6.regs (uReg 1) = n := by
                simp [t6, t5, t4, t3, RAMState.setReg, Function.update_of_ne (uReg_ne_sReg 1 0),
                  hag_t2 (uReg 1) (by decide), ht1_1]
              have ht6_2 : t6.regs (uReg 2) = 1 := by
                simp [t6, t5, t4, t3, RAMState.setReg, Function.update_of_ne (uReg_ne_sReg 2 0),
                  hag_t2 (uReg 2) (by decide), ht1_ok]
              have ht6_3 : t6.regs (uReg 3) = idx + 1 := by simp [t6, t5, t4, RAMState.setReg]
              have ht6_4 : t6.regs (uReg 4) = cNext := by simp [t6, RAMState.setReg]
              have ht6_inp : t6.inp = rest' := hi_t2.trans ht1_inp
              obtain ⟨tEnd, hbdEnd, hoEnd, hEnd0, hEnd1, hdecEnd, hexEnd⟩ :=
                ih rest' (idx + 1) t6 (by omega) ht6_inp hbd_t6 (by omega) ht6_0 ht6_1 ht6_2 ht6_3 ht6_4
              refine ⟨tEnd, hbdEnd, hoEnd.trans (ho_t2.trans ho_t1), hEnd0, hEnd1, ?_, fun B hB => ?_⟩
              · rw [hsub_eq]; simp only [decNatListAux, hdb]
                cases hd_rest : decNatListAux (n - (idx + 1)) rest' with
                | none => rw [hd_rest] at hdecEnd; exact hdecEnd
                | some q =>
                  rcases q with ⟨ys, rest''⟩
                  rw [hd_rest] at hdecEnd
                  rcases hdecEnd with ⟨hokE, hinpE, hmemE, hpresE⟩
                  refine ⟨hokE, hinpE, ?_, ?_⟩
                  · intro j hj
                    cases j with
                    | zero =>
                      simp only [Nat.add_zero, List.getElem_cons_zero]
                      rw [hpresE (inBase + idx) (Or.inl (by omega))]
                      change memRead t2.mem (inBase + idx) = val
                      rw [hm_t2', memRead_memWrite_self]
                    | succ j' =>
                      have hj' : j' < ys.length := by simp at hj; omega
                      have hadd : inBase + idx + (j' + 1) = inBase + (idx + 1) + j' := by omega
                      rw [hadd, List.getElem_cons_succ]
                      exact hmemE j' hj'
                  · intro addr haddr
                    have haddr' : addr < inBase + (idx + 1) ∨ inBase + (idx + 1) + ys.length ≤ addr := by
                      simp at haddr; omega
                    have hne_a : addr ≠ inBase + idx := by simp at haddr; omega
                    rw [hpresE addr haddr']
                    change memRead t2.mem addr = memRead st.mem addr
                    rw [hm_t2', memRead_memWrite_ne _ _ _ _ hne_a]
              · obtain ⟨k1, hk1, hx1⟩ := hex_t1 B hB
                obtain ⟨ks, hks, hxs⟩ := hex_st B hB
                have hx3 : RAMProg.ExecExact (.setConst (sReg 0) 1) t2 t3 1 B M :=
                  .setConst (hbd_t2.toBounded hB) (hbd_t3.toBounded hB)
                have hx4 : RAMProg.ExecExact (.add (uReg 3) (sReg 0) (uReg 3)) t3 t4 1 B M := by
                  have hr3' : t3.regs (uReg 3) = idx := by
                    simp [t3, RAMState.setReg, Function.update_of_ne (uReg_ne_sReg 3 0),
                      hag_t2 (uReg 3) (by decide), ht1_3]
                  have hr0' : t3.regs (sReg 0) = 1 := by simp [t3, RAMState.setReg]
                  simpa [t4, hr3', hr0'] using RAMProg.ExecExact.add (a := uReg 3) (b := sReg 0) (dst := uReg 3)
                    (hbd_t3.toBounded hB) (by simpa [t4, hr3', hr0'] using hbd_t4.toBounded hB)
                have hxif := RAMProg.ExecExact.ifNz_true (cond := uReg 2) (els := .skip)
                  (by omega) (hxs.seq (hx3.seq hx4))
                have hxlt : RAMProg.ExecExact (.lt (uReg 3) (uReg 1) (uReg 4)) t4 t5 1 B M := by
                  have hr3' : t4.regs (uReg 3) = idx + 1 := by simp [t4, RAMState.setReg]
                  have hr1' : t4.regs (uReg 1) = n := by
                    simp [t4, t3, RAMState.setReg, Function.update_of_ne (uReg_ne_sReg 1 0),
                      hag_t2 (uReg 1) (by decide), ht1_1]
                  simpa [t5, cNext, hr3', hr1'] using RAMProg.ExecExact.lt (a := uReg 3) (b := uReg 1) (dst := uReg 4)
                    (hbd_t4.toBounded hB) (by simpa [t5, cNext, hr3', hr1'] using hbd_t5.toBounded hB)
                have hxmul : RAMProg.ExecExact (.mul (uReg 4) (uReg 2) (uReg 4)) t5 t6 1 B M := by
                  have hr4' : t5.regs (uReg 4) = cNext := by simp [t5, RAMState.setReg]
                  have hr2' : t5.regs (uReg 2) = 1 := by
                    simp [t5, t4, t3, RAMState.setReg, Function.update_of_ne (uReg_ne_sReg 2 0),
                      hag_t2 (uReg 2) (by decide), ht1_ok]
                  simpa [t6, hr4', hr2'] using RAMProg.ExecExact.mul (a := uReg 4) (b := uReg 2) (dst := uReg 4)
                    (hbd_t5.toBounded hB) (by simpa [t6, hr4', hr2'] using hbd_t6.toBounded hB)
                obtain ⟨k2, hk2, hx2'⟩ := hexEnd B hB
                have hstep_b : RTerm.steps (.add (.const inBase) (.reg 3)) + RTerm.steps (.reg 5) + 1 = 5 := rfl
                rw [hstep_b] at hks
                have hquad : 25 * rest'.length * (rest'.length + 1) + 25 + 16 * inp.length + 25 ≤
                    25 * inp.length * (inp.length + 1) + 25 := by nlinarith only [hrest_lt]
                exact ⟨_, by omega, .whileNz_true (by omega) (hx1.seq (hxif.seq (hxlt.seq hxmul))) hx2'⟩
          · have h4_0 : st.regs (uReg 4) = 0 := by simp [hlt] at h4; exact h4
            have hsub0 : n - idx = 0 := by omega
            refine ⟨st, hbd, rfl, h0, h1, ?_, fun B hB => ⟨1, by omega, .whileNz_false (hbd.toBounded hB) h4_0⟩⟩
            rw [hsub0]; simp [decNatListAux, h2, hinp]
      -- Run loop from idx = 0
      obtain ⟨s6, hbd6, ho6, h6_0, h6_1, hdec6, hex6⟩ :=
        hloop rest2.length rest2 0 s5 le_rfl hinp2 hbd5 (by omega)
          (by simp [s5, s4, s3, RAMState.setReg, hs2_0])
          (by simp [s5, s4, s3, RAMState.setReg, hn2])
          (by simp [s5, s4, s3, RAMState.setReg, hok2])
          (by simp [s5, s4, s3, RAMState.setReg])
          (by simp [s5, RAMState.setReg, c0])
      -- Final EOF check
      let eofProg : RAMProg 32 := .ifNz (uReg 2) (rSeq [.readInp (sReg 0), .ifNz (sReg 0) (.setConst (uReg 2) 0) .skip]) .skip
      have heof : ∃ s7 : RAMState 32, ValBounded s7 V M ∧
          s7.out = s6.out ∧
          (match decNatListAux n rest2 with
           | some (ys, []) =>
               s7.regs (uReg 2) = 1 ∧ s7.regs (uReg 0) = budget ∧ s7.regs (uReg 1) = ys.length ∧
               (∀ j (hj : j < ys.length), memRead s7.mem (inBase + j) = ys[j]) ∧
               (∀ addr, addr < inBase ∨ inBase + ys.length ≤ addr → memRead s7.mem addr = memRead s.mem addr)
           | _ => s7.regs (uReg 2) = 0) ∧
          ExecV eofProg s6 s7 5 V M := by
        simp only [Nat.sub_zero] at hdec6
        cases hd3 : decNatListAux n rest2 with
        | none =>
          rw [hd3] at hdec6
          exact ⟨s6, hbd6, rfl, hdec6, fun B hB => ⟨2, by omega, .ifNz_false hdec6 (.skip (hbd6.toBounded hB))⟩⟩
        | some q =>
          rcases q with ⟨ys, rest3⟩
          rw [hd3] at hdec6
          rcases hdec6 with ⟨hok6, hinp6, hmem6, hpres6⟩
          have hylen : ys.length = n := (decNatListAux_bounds n rest2 ys rest3 hd3).1
          cases rest3 with
          | nil =>
            let s7 : RAMState 32 := { s6 with regs := Function.update s6.regs (sReg 0) 0, inp := [] }
            have hbd7 : ValBounded s7 V M := by
              have := hbd6.setReg (r := sReg 0) (v := 0) (Nat.zero_le V); exact ⟨this.1, this.2.1, this.2.2⟩
            refine ⟨s7, hbd7, rfl, ⟨by simp [s7, Function.update_of_ne (uReg_ne_sReg 2 0), hok6],
              by simp [s7, Function.update_of_ne (uReg_ne_sReg 0 0), h6_0],
              by simp [s7, Function.update_of_ne (uReg_ne_sReg 1 0), h6_1, hylen],
              fun j hj => by simpa [s7] using hmem6 j hj,
              fun addr haddr => by
                have := hpres6 addr (by simpa using haddr)
                simpa [s7, s5, s4, s3, hm2, hm1] using this⟩, fun B hB => ?_⟩
            have hxr : RAMProg.ExecExact (.readInp (sReg 0)) s6 s7 1 B M := by
              simpa [s7, hinp6, readInpVal] using RAMProg.ExecExact.readInp (dst := sReg 0) (hbd6.toBounded hB)
                (by simpa [s7, hinp6, readInpVal] using hbd7.toBounded hB)
            have hxi := RAMProg.ExecExact.ifNz_false (cond := sReg 0) (thn := .setConst (uReg 2) 0)
              (by simp [s7]) (.skip (hbd7.toBounded hB))
            exact ⟨4, by omega, .ifNz_true (by omega) (hxr.seq hxi)⟩
          | cons b rem =>
            let vB := readInpVal (b :: rem)
            let s7a : RAMState 32 := { s6 with regs := Function.update s6.regs (sReg 0) vB, inp := rem }
            let s7 := s7a.setReg (uReg 2) 0
            have hvB_pos : vB ≠ 0 := by cases b <;> simp [vB, readInpVal]
            have hbd7a : ValBounded s7a V M := by
              have := hbd6.setReg (r := sReg 0) (v := vB) (by cases b <;> dsimp [vB, readInpVal] <;> omega)
              exact ⟨this.1, this.2.1, this.2.2⟩
            have hbd7 : ValBounded s7 V M := hbd7a.setReg (Nat.zero_le _)
            refine ⟨s7, hbd7, rfl, by simp [s7, RAMState.setReg], fun B hB => ?_⟩
            have hxr : RAMProg.ExecExact (.readInp (sReg 0)) s6 s7a 1 B M := by
              simpa [s7a, hinp6, vB] using RAMProg.ExecExact.readInp (dst := sReg 0) (hbd6.toBounded hB)
                (by simpa [s7a, hinp6, vB] using hbd7a.toBounded hB)
            have hxi := RAMProg.ExecExact.ifNz_true (cond := sReg 0) (els := .skip)
              (by simp [s7a, hvB_pos]) (.setConst (hbd7a.toBounded hB) (hbd7.toBounded hB))
            exact ⟨4, by omega, .ifNz_true (by omega) (hxr.seq hxi)⟩
      obtain ⟨s7, hbd7, ho7, hdec7, hex7⟩ := heof
      have hsetup : ExecV (rSeq [.setConst (uReg 3) 0, .lt (uReg 3) (uReg 1) (uReg 4), .mul (uReg 4) (uReg 2) (uReg 4)])
          s2 s5 3 V M := fun B hB => by
        have hx3 : RAMProg.ExecExact (.setConst (uReg 3) 0) s2 s3 1 B M :=
          .setConst (hbd2.toBounded hB) (hbd3.toBounded hB)
        have hx4 : RAMProg.ExecExact (.lt (uReg 3) (uReg 1) (uReg 4)) s3 s4 1 B M := by
          have hr3' : s3.regs (uReg 3) = 0 := by simp [s3, RAMState.setReg]
          have hr1' : s3.regs (uReg 1) = n := by simp [s3, RAMState.setReg, hn2]
          simpa [s4, c0, hr3', hr1'] using RAMProg.ExecExact.lt (a := uReg 3) (b := uReg 1) (dst := uReg 4)
            (hbd3.toBounded hB) (by simpa [s4, c0, hr3', hr1'] using hbd4.toBounded hB)
        have hx5 : RAMProg.ExecExact (.mul (uReg 4) (uReg 2) (uReg 4)) s4 s5 1 B M := by
          have hr4' : s4.regs (uReg 4) = c0 := by simp [s4, RAMState.setReg]
          have hr2' : s4.regs (uReg 2) = 1 := by simp [s4, s3, RAMState.setReg, hok2]
          simpa [s5, hr4', hr2'] using RAMProg.ExecExact.mul (a := uReg 4) (b := uReg 2) (dst := uReg 4)
            (hbd4.toBounded hB) (by simpa [s5, hr4', hr2'] using hbd5.toBounded hB)
        exact ⟨3, le_rfl, hx3.seq (hx4.seq hx5)⟩
      have hbody2 : ExecV (.ifNz (uReg 2) (rSeq [
        .setConst (uReg 3) 0,
        .lt (uReg 3) (uReg 1) (uReg 4),
        .mul (uReg 4) (uReg 2) (uReg 4),
        loopProg,
        eofProg
      ]) .skip) s2 s7 (25 * rest2.length * (rest2.length + 1) + 34) V M :=
        fun B hB => by
          obtain ⟨ks, hks, hxs⟩ := hsetup B hB
          obtain ⟨k6, hk6, hx6⟩ := hex6 B hB
          obtain ⟨k7, hk7, hx7⟩ := hex7 B hB
          cases hxs with
          | seq hxs1 hxs2 =>
            cases hxs2 with
            | seq hxs2a hxs2b =>
              exact ⟨_, by omega, .ifNz_true (by omega) (hxs1.seq (hxs2a.seq (hxs2b.seq (hx6.seq hx7))))⟩
      have hbody1 : ExecV (.ifNz (uReg 2) (rSeq [rReadBinNat 1 2, .ifNz (uReg 2) (rSeq [
        .setConst (uReg 3) 0,
        .lt (uReg 3) (uReg 1) (uReg 4),
        .mul (uReg 4) (uReg 2) (uReg 4),
        loopProg,
        eofProg
      ]) .skip]) .skip) s1 s7
          (16 * rest1.length + 14 + (25 * rest2.length * (rest2.length + 1) + 34) + 1) V M :=
        fun B hB => by
          obtain ⟨k, hk, hx⟩ := (hex2.seq hbody2) B hB
          exact ⟨k + 1, by omega, .ifNz_true (by omega) hx⟩
      refine ⟨s7, hbd7, ho7.trans (ho6.trans (ho2.trans ho1)), ?_, ?_⟩
      · simp only [decBudgetList, hd1, decNatList, hd2]
        cases hd3 : decNatListAux n rest2 with
        | none => rw [hd3] at hdec7; exact hdec7
        | some q =>
          rcases q with ⟨ys, rest3⟩
          rw [hd3] at hdec7
          cases rest3 with
          | nil => exact hdec7
          | cons _ _ => exact hdec7
      · refine (hex1.seq hbody1).mono ?_ le_rfl le_rfl
        have hsq : rest2.length * (rest2.length + 1) ≤ s.inp.length ^ 2 + s.inp.length := by nlinarith
        nlinarith

/-- Write `encBudgetList (reg rBud) (mem[rBase .. rBase + rLen))` to `s.out`.
    Uses `rIdx, rLim, rTmp` (all distinct from `rBud, rBase, rLen`). -/
def rWriteBudgetList (rBud rBase rLen rIdx rLim rTmp : UReg) : RAMProg 32 :=
  rSeq [
    rWriteUnary (.reg rBud),
    rWriteBinNat rLen,
    rFor rIdx rLim (.reg rLen) (rSeq [
      rAssign rTmp (.load (.add (.reg rBase) (.reg rIdx))),
      rWriteBinNat rTmp
    ])
  ]

lemma rWriteBudgetList_execV {rBud rBase rLen rIdx rLim rTmp : UReg}
    (h1 : rIdx ≠ rLim) (h2 : rIdx ≠ rBase) (h3 : rIdx ≠ rTmp)
    (h4 : rLim ≠ rBase) (h5 : rLim ≠ rTmp) (h6 : rBase ≠ rTmp)
    {s : RAMState 32} {budget B_out : ℕ} {xs : List ℕ} {V M bMax : ℕ}
    (hs : ValBounded s V M) (h2V : 2 ≤ V)
    (hbits : ∀ v ≤ V, (bitsOfNat v).length ≤ bMax)
    (hBud : s.regs (uReg rBud) = budget)
    (hBase : s.regs (uReg rBase) = B_out)
    (hLen : s.regs (uReg rLen) = xs.length)
    (hMem : ∀ j (hj : j < xs.length), memRead s.mem (B_out + j) = xs[j])
    (hBV : B_out + xs.length ≤ V) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.out = s.out ++ encBudgetList budget xs ∧
      ExecV (rWriteBudgetList rBud rBase rLen rIdx rLim rTmp) s s'
        (3 * budget + (xs.length + 1) * (7 * bMax + 15) + 20) V M := by
  obtain ⟨s1, hbd1, hm1, hi1, ho1, hag1, hex1⟩ :=
    rWriteUnary_execV (e := .reg rBud) hs (by omega) (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hs.1 _)
  have hs1_len : s1.regs (uReg rLen) = xs.length := by rw [hag1 (uReg rLen) rLen.isLt, hLen]
  have hs1_base : s1.regs (uReg rBase) = B_out := by rw [hag1 (uReg rBase) rBase.isLt, hBase]
  obtain ⟨s2, hbd2, hm2, hi2, ho2, hag2, hex2⟩ := rWriteBinNat_execV (rVal := rLen) hbd1 h2V
  have hs2_len : s2.regs (uReg rLen) = xs.length := by rw [hag2 (uReg rLen) rLen.isLt, hs1_len]
  have hs2_base : s2.regs (uReg rBase) = B_out := by rw [hag2 (uReg rBase) rBase.isLt, hs1_base]
  have hm2' : s2.mem = s.mem := hm2.trans hm1
  let K : ℕ := 7 * bMax + 10
  let inv : ℕ → RAMState 32 → Prop := fun j st =>
    st.mem = s.mem ∧
    st.regs (uReg rIdx) = j ∧ st.regs (uReg rLim) = xs.length ∧
    st.regs (uReg rBase) = B_out ∧
    st.out = s.out ++ encNat budget ++ encBinNat xs.length ++ (xs.take j).flatMap encBinNat
  obtain ⟨s3, hbd3, hinv3, hex3⟩ :=
    rFor_execV (i := rIdx) (limReg := rLim) (lim := .reg rLen)
      (body := rSeq [rAssign rTmp (.load (.add (.reg rBase) (.reg rIdx))), rWriteBinNat rTmp])
      (N := xs.length) (K := K) (V := V) (M := M) h1 hbd2 (by omega) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]; exact hbd2.1 _) (by simp [RTerm.eval, hs2_len]) inv
      (fun s0 _ hm0 _ ho0 hlim0 hi0 hag0 =>
        ⟨hm0.trans hm2', hi0, hlim0, by rw [hag0 rBase h2.symm h4.symm, hs2_base],
          by simp [ho0, ho2, ho1, RTerm.eval, hBud, hs1_len, List.append_assoc]⟩)
      (fun j st hj hbd_st hinv => by
        rcases hinv with ⟨hm_st, hi_st, hlim_st, hbase_st, hout_st⟩
        refine ⟨hi_st, hlim_st, ?_⟩
        have hread : memRead st.mem (B_out + j) = xs[j] := by rw [hm_st]; exact hMem j hj
        have hxV : xs[j] ≤ V := by rw [← hread]; exact hbd_st.memRead_le _
        obtain ⟨t1, hbd_t1, hm_t1, hi_t1, ho_t1, hr_t1, hag_t1, hex_t1⟩ :=
          rAssign_execV (dst := rTmp) (e := .load (.add (.reg rBase) (.reg rIdx))) hbd_st (by simp [RTerm.depth])
            (by simp [RTerm.maxVal, RTerm.eval, hbase_st, hi_st, hread, max_le_iff]; omega)
        have ht1_val : t1.regs (uReg rTmp) = xs[j] := by simpa [RTerm.eval, hbase_st, hi_st, hread] using hr_t1
        obtain ⟨t2, hbd_t2, hm_t2, hi_t2, ho_t2, hag_t2, hex_t2⟩ := rWriteBinNat_execV (rVal := rTmp) hbd_t1 h2V
        refine ⟨t2, hbd_t2,
          by rw [hag_t2 (uReg rIdx) rIdx.isLt, hag_t1 rIdx h3, hi_st],
          by rw [hag_t2 (uReg rLim) rLim.isLt, hag_t1 rLim h5, hlim_st],
          (hex_t1.seq hex_t2).mono (by
            have hbl : (bitsOfNat (t1.regs (uReg rTmp))).length ≤ bMax := hbits _ (hbd_t1.1 _)
            change 4 + (7 * (bitsOfNat (t1.regs (uReg rTmp))).length + 4) ≤ 7 * bMax + 10
            omega) le_rfl le_rfl,
          fun stN hmN _ hoN hiN hagN => ?_⟩
        refine ⟨hmN.trans (hm_t2.trans (hm_t1.trans hm_st)), hiN,
          by rw [hagN rLim h1.symm, hag_t2 (uReg rLim) rLim.isLt, hag_t1 rLim h5, hlim_st],
          by rw [hagN rBase h2.symm, hag_t2 (uReg rBase) rBase.isLt, hag_t1 rBase h6, hbase_st], ?_⟩
        rw [hoN, ho_t2, ho_t1, hout_st, ht1_val, List.take_succ_eq_append_getElem hj,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        simp [List.append_assoc])
  refine ⟨s3, hbd3, ?_, ?_⟩
  · have := hinv3.2.2.2.2
    simpa [encBudgetList, encNatList, List.append_assoc] using this
  · refine (hex1.seq (hex2.seq hex3)).mono ?_ le_rfl le_rfl
    have hbl : (bitsOfNat (s1.regs (uReg rLen))).length ≤ bMax := hbits _ (hbd1.1 _)
    have he1 : RTerm.eval s.regs s.mem (.reg rBud) = budget := hBud
    have he1s : RTerm.steps (.reg rBud) = 1 := rfl
    have he3s : RTerm.steps (.reg rLen) = 1 := rfl
    rw [he1, he1s, he3s]
    dsimp only [K]
    nlinarith

/-! ### Generic Stage Compilers (`rBudgetListStage_polyTimeComputable`, `rBudgetRawStage_polyTimeComputable`) -/

/-- Lift a `(budget, xs) → Option (budgetOut, outXs)` function to `Str → Str` via `encBudgetList`. -/
def liftBudgetListFn (f : ℕ → List ℕ → Option (ℕ × List ℕ)) (s : Str) : Str :=
  match decBudgetList s with
  | none => []
  | some (budget, xs) =>
    match f budget xs with
    | none => []
    | some (budgetOut, outXs) => encBudgetList budgetOut outXs

/-- **Master Stage Compiler for Budget-List → Budget-List Stages (`rBudgetListStage_polyTimeComputable`)**. -/
theorem rBudgetListStage_polyTimeComputable
    (inBase : ℕ) (f : ℕ → List ℕ → Option (ℕ × List ℕ)) (body : RAMProg 32)
    (pSteps pBits pMem : Polynomial ℕ) (valBound : ℕ → ℕ)
    (hV_ge : ∀ L, 2 ^ (L + 1) + inBase + L + 10 ≤ valBound L)
    (hM_ge : ∀ L, inBase + L + 1 ≤ pMem.eval L)
    (hbits : ∀ L v, v ≤ valBound L → (bitsOfNat v).length ≤ pBits.eval L)
    (hbody : ∀ (L budget : ℕ) (xs : List ℕ) (st : RAMState 32),
      budget ≤ L → xs.length ≤ L → (∀ x ∈ xs, x < 2 ^ (L / 2)) →
      st.regs (uReg 0) = budget → st.regs (uReg 1) = xs.length → st.regs (uReg 2) = 1 →
      st.out = [] →
      (∀ j (hj : j < xs.length), memRead st.mem (inBase + j) = xs[j]) →
      ValBounded st (valBound L) (pMem.eval L) →
      ∃ st' : RAMState 32, ValBounded st' (valBound L) (pMem.eval L) ∧
        st'.out = [] ∧
        (match f budget xs with
         | none => st'.regs (uReg 2) = 0
         | some (bOut, outXs) =>
             st'.regs (uReg 2) = 1 ∧ st'.regs (uReg 18) = bOut ∧
             ∃ B_out : ℕ, st'.regs (uReg 19) = B_out ∧ st'.regs (uReg 20) = outXs.length ∧
               bOut ≤ pSteps.eval L ∧ outXs.length ≤ pSteps.eval L ∧
               B_out + outXs.length ≤ valBound L ∧
               (∀ j (hj : j < outXs.length), memRead st'.mem (B_out + j) = outXs[j])) ∧
        ExecV body st st' (pSteps.eval L) (valBound L) (pMem.eval L)) :
    PolyTimeComputable (liftBudgetListFn f) := by
  let prog : RAMProg 32 := rSeq [
    rReadBudgetList inBase,
    .ifNz (uReg 2) (rSeq [
      body,
      .ifNz (uReg 2) (rWriteBudgetList 18 19 20 21 22 23) .skip
    ]) .skip
  ]
  let pTotal : Polynomial ℕ :=
    Polynomial.C 25 * Polynomial.X ^ 2 + Polynomial.C 60 * Polynomial.X + Polynomial.C 120 +
      Polynomial.C 4 * pSteps + (pSteps + 1) * (Polynomial.C 7 * pBits + Polynomial.C 15)
  refine RAMProg.polyTimeComputable prog (liftBudgetListFn f) pTotal pBits pMem fun x => ?_
  set L := x.length
  have hinit : ValBounded (RAMState.init (R := 32) x) (valBound L) (pMem.eval L) :=
    ValBounded.init x _ _
  have hV_L : 2 ^ (L + 1) + inBase + L + 10 ≤ valBound L := hV_ge L
  have hM_L : inBase + L + 1 ≤ pMem.eval L := hM_ge L
  have h2V : 2 ≤ valBound L := by
    have := Nat.one_le_pow (L + 1) 2 (by decide); omega
  obtain ⟨s1, hbd1, ho1, hdec1, hex1⟩ := rReadBudgetList_execV inBase hinit hV_L hM_L
  unfold liftBudgetListFn
  cases hdec : decBudgetList x with
  | none =>
    simp only [RAMState.init, hdec] at hdec1
    refine ⟨s1, ho1, ?_⟩
    have hif : ExecV (.ifNz (uReg 2) (rSeq [body, .ifNz (uReg 2) (rWriteBudgetList 18 19 20 21 22 23) .skip]) .skip)
        s1 s1 2 (valBound L) (pMem.eval L) := fun B hB =>
      ⟨2, le_rfl, .ifNz_false hdec1 (.skip (hbd1.toBounded hB))⟩
    have hfull := (hex1.seq hif) (pBits.eval L) (hbits L)
    refine hfull.mono ?_ le_rfl le_rfl
    simp only [pTotal, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, RAMState.init, L]
    omega
  | some p =>
    rcases p with ⟨budget, xs⟩
    simp only [RAMState.init, hdec] at hdec1
    rcases hdec1 with ⟨hok1, hbud1, hlen1, hmem1, _⟩
    obtain ⟨hbud_L, hxs_L, hxs_lt⟩ := decBudgetList_bounds hdec
    obtain ⟨s2, hbd2, ho2, hf2, hex2⟩ :=
      hbody L budget xs s1 hbud_L hxs_L hxs_lt hbud1 hlen1 hok1 ho1 hmem1 hbd1
    cases hf : f budget xs with
    | none =>
      rw [hf] at hf2
      have hif2 : ExecV (.ifNz (uReg 2) (rWriteBudgetList 18 19 20 21 22 23) .skip) s2 s2 2 (valBound L) (pMem.eval L) :=
        fun B hB => ⟨2, le_rfl, .ifNz_false hf2 (.skip (hbd2.toBounded hB))⟩
      have hif1 : ExecV (.ifNz (uReg 2) (rSeq [body, .ifNz (uReg 2) (rWriteBudgetList 18 19 20 21 22 23) .skip]) .skip)
          s1 s2 (pSteps.eval L + 3) (valBound L) (pMem.eval L) :=
        fun B hB => by
          obtain ⟨k, hk, hx⟩ := (hex2.seq hif2) B hB
          exact ⟨k + 1, by omega, .ifNz_true (by omega) hx⟩
      refine ⟨s2, by simpa [hf] using ho2, ?_⟩
      have hfull := (hex1.seq hif1) (pBits.eval L) (hbits L)
      refine hfull.mono ?_ le_rfl le_rfl
      simp only [pTotal, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, RAMState.init, L]
      omega
    | some q =>
      rcases q with ⟨bOut, outXs⟩
      rw [hf] at hf2
      rcases hf2 with ⟨hok2, hbOut2, B_out, hBase2, hLen2, hbOut_le, hout_le, hBV2, hMem2⟩
      obtain ⟨s3, hbd3, ho3, hex3⟩ := rWriteBudgetList_execV (rBud := 18) (rBase := 19) (rLen := 20)
        (rIdx := 21) (rLim := 22) (rTmp := 23)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hbd2 h2V (hbits L) hbOut2 hBase2 hLen2 hMem2 hBV2
      have hif2 : ExecV (.ifNz (uReg 2) (rWriteBudgetList 18 19 20 21 22 23) .skip) s2 s3
          (3 * bOut + (outXs.length + 1) * (7 * pBits.eval L + 15) + 21) (valBound L) (pMem.eval L) :=
        fun B hB => by
          obtain ⟨k, hk, hx⟩ := hex3 B hB
          exact ⟨k + 1, by omega, .ifNz_true (by omega) hx⟩
      have hif1 : ExecV (.ifNz (uReg 2) (rSeq [body, .ifNz (uReg 2) (rWriteBudgetList 18 19 20 21 22 23) .skip]) .skip) s1 s3
          (pSteps.eval L + (3 * bOut + (outXs.length + 1) * (7 * pBits.eval L + 15) + 21) + 1)
          (valBound L) (pMem.eval L) := fun B hB => by
        obtain ⟨k, hk, hx⟩ := (hex2.seq hif2) B hB
        exact ⟨k + 1, by omega, .ifNz_true (by omega) hx⟩
      refine ⟨s3, by simpa [hf, ho2] using ho3, ?_⟩
      have hfull := (hex1.seq hif1) (pBits.eval L) (hbits L)
      refine hfull.mono ?_ le_rfl le_rfl
      simp only [pTotal, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, RAMState.init]
      have hmul : (outXs.length + 1) * (7 * pBits.eval L + 15) ≤
          (pSteps.eval L + 1) * (7 * pBits.eval L + 15) := Nat.mul_le_mul_right _ (by omega)
      dsimp only [L] at hmul hbOut_le ⊢
      omega

/-- **Master Stage Compiler for Budget-List → Direct String Output (used by Stage R3)**. -/
theorem rBudgetRawStage_polyTimeComputable
    (inBase : ℕ) (f : ℕ → List ℕ → Str) (body : RAMProg 32)
    (pSteps pBits pMem : Polynomial ℕ) (valBound : ℕ → ℕ)
    (hV_ge : ∀ L, 2 ^ (L + 1) + inBase + L + 10 ≤ valBound L)
    (hM_ge : ∀ L, inBase + L + 1 ≤ pMem.eval L)
    (hbits : ∀ L v, v ≤ valBound L → (bitsOfNat v).length ≤ pBits.eval L)
    (hbody : ∀ (L budget : ℕ) (xs : List ℕ) (st : RAMState 32),
      budget ≤ L → xs.length ≤ L → (∀ x ∈ xs, x < 2 ^ (L / 2)) →
      st.regs (uReg 0) = budget → st.regs (uReg 1) = xs.length → st.regs (uReg 2) = 1 →
      st.out = [] →
      (∀ j (hj : j < xs.length), memRead st.mem (inBase + j) = xs[j]) →
      ValBounded st (valBound L) (pMem.eval L) →
      ∃ st' : RAMState 32, ValBounded st' (valBound L) (pMem.eval L) ∧
        st'.out = f budget xs ∧
        ExecV body st st' (pSteps.eval L) (valBound L) (pMem.eval L)) :
    PolyTimeComputable (fun s => match decBudgetList s with | none => [] | some (b, xs) => f b xs) := by
  let prog : RAMProg 32 := rSeq [
    rReadBudgetList inBase,
    .ifNz (uReg 2) body .skip
  ]
  let pTotal : Polynomial ℕ :=
    Polynomial.C 25 * Polynomial.X ^ 2 + Polynomial.C 60 * Polynomial.X + Polynomial.C 100 + pSteps
  refine RAMProg.polyTimeComputable prog _ pTotal pBits pMem fun x => ?_
  set L := x.length
  obtain ⟨s1, hbd1, ho1, hdec1, hex1⟩ := rReadBudgetList_execV inBase (ValBounded.init x _ _) (hV_ge L) (hM_ge L)
  cases hdec : decBudgetList x with
  | none =>
    simp only [RAMState.init, hdec] at hdec1
    refine ⟨s1, ho1, ?_⟩
    have hif : ExecV (.ifNz (uReg 2) body .skip) s1 s1 2 (valBound L) (pMem.eval L) := fun B hB =>
      ⟨2, le_rfl, .ifNz_false hdec1 (.skip (hbd1.toBounded hB))⟩
    refine ((hex1.seq hif) (pBits.eval L) (hbits L)).mono ?_ le_rfl le_rfl
    simp only [pTotal, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, RAMState.init, L]
    omega
  | some p =>
    rcases p with ⟨budget, xs⟩
    simp only [RAMState.init, hdec] at hdec1
    rcases hdec1 with ⟨hok1, hbud1, hlen1, hmem1, _⟩
    obtain ⟨hbud_L, hxs_L, hxs_lt⟩ := decBudgetList_bounds hdec
    obtain ⟨s2, hbd2, ho2, hex2⟩ :=
      hbody L budget xs s1 hbud_L hxs_L hxs_lt hbud1 hlen1 hok1 ho1 hmem1 hbd1
    have hif : ExecV (.ifNz (uReg 2) body .skip) s1 s2 (pSteps.eval L + 1) (valBound L) (pMem.eval L) :=
      fun B hB => by
        obtain ⟨k, hk, hx⟩ := hex2 B hB
        exact ⟨k + 1, by omega, .ifNz_true (by omega) hx⟩
    refine ⟨s2, ho2, ?_⟩
    refine ((hex1.seq hif) (pBits.eval L) (hbits L)).mono ?_ le_rfl le_rfl
    simp only [pTotal, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, RAMState.init, L]
    omega


/-- Clean conditional execution rule for `rIfNz` (true/false branches). -/
lemma rIfNz_execV {cond : RTerm} {thn els : RAMProg 32} {s : RAMState 32} {K V M : ℕ}
    (hs : ValBounded s V M) (hd : cond.depth ≤ 7) (hmv : cond.maxVal s.regs s.mem ≤ V)
    {P : RAMState 32 → Prop}
    (hthn : cond.eval s.regs s.mem ≠ 0 → ∀ s1 : RAMState 32, ValBounded s1 V M →
      s1.mem = s.mem → s1.inp = s.inp → s1.out = s.out → AgreeBelow 24 s1.regs s.regs →
      ∃ s' : RAMState 32, ValBounded s' V M ∧ P s' ∧ ExecV thn s1 s' K V M)
    (hels : cond.eval s.regs s.mem = 0 → ∀ s1 : RAMState 32, ValBounded s1 V M →
      s1.mem = s.mem → s1.inp = s.inp → s1.out = s.out → AgreeBelow 24 s1.regs s.regs →
      ∃ s' : RAMState 32, ValBounded s' V M ∧ P s' ∧ ExecV els s1 s' K V M) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧ P s' ∧ ExecV (rIfNz cond thn els) s s' (cond.steps + K + 1) V M := by
  obtain ⟨s1, hbd1, hm1, hi1, ho1, hr1, hag1, hex1⟩ :=
    cond.compile_execV 0 (sReg 0) s V M hs (by omega) (by simp [sReg]) hmv
  have hag24 : AgreeBelow 24 s1.regs s.regs := fun i hi =>
    hag1 i hi (fun h => by have := congrArg Fin.val h; dsimp [sReg] at this; omega)
  by_cases hc : cond.eval s.regs s.mem = 0
  · obtain ⟨s', hbd', hP, hex2⟩ := hels hc s1 hbd1 hm1 hi1 ho1 hag24
    refine ⟨s', hbd', hP, fun B hB => ?_⟩
    obtain ⟨k1, hk1, hx1⟩ := hex1 B hB
    obtain ⟨k2, hk2, hx2⟩ := hex2 B hB
    exact ⟨k1 + (k2 + 1), by omega, hx1.seq (.ifNz_false (by omega) hx2)⟩
  · obtain ⟨s', hbd', hP, hex2⟩ := hthn hc s1 hbd1 hm1 hi1 ho1 hag24
    refine ⟨s', hbd', hP, fun B hB => ?_⟩
    obtain ⟨k1, hk1, hx1⟩ := hex1 B hB
    obtain ⟨k2, hk2, hx2⟩ := hex2 B hB
    exact ⟨k1 + (k2 + 1), by omega, hx1.seq (.ifNz_true (by omega) hx2)⟩

/-! ## Part 2 (Stage R3): `shiftPointsToNat` + Unary `encodeRawTriInstance` -/

/-- Shifted nonnegative coordinate `x + B` directly from `RoutingRAM.zEnc x`
    (recall `zEnc x = if x < 0 then 2 * x.natAbs + 1 else 2 * x.natAbs`). -/
def zShift (B u : ℕ) : ℕ :=
  if u % 2 = 0 then B + u / 2 else B - u / 2

lemma zShift_zEnc_eq (B : ℕ) (x : ℤ) (hx : zEnc x ≤ 2 * B + 1) :
    (zShift B (zEnc x) : ℤ) = x + (B : ℤ) := by
  unfold zShift
  by_cases hneg : x < 0
  · have hz : zEnc x = 2 * x.natAbs + 1 := by simp [zEnc, hneg]
    rw [hz] at hx ⊢
    have hmod : ¬((2 * x.natAbs + 1) % 2 = 0) := by omega
    rw [if_neg hmod]
    have hdiv : (2 * x.natAbs + 1) / 2 = x.natAbs := by omega
    rw [hdiv]; omega
  · have hz : zEnc x = 2 * x.natAbs := by simp [zEnc, hneg]
    rw [hz] at hx ⊢
    have hmod : (2 * x.natAbs) % 2 = 0 := by omega
    rw [if_pos hmod]
    have hdiv : (2 * x.natAbs) / 2 = x.natAbs := by omega
    rw [hdiv]; omega

lemma zShift_le (B u : ℕ) (hu : u ≤ 2 * B + 1) : zShift B u ≤ 2 * B := by
  unfold zShift; split_ifs <;> omega

lemma zEnc_le_of_abs_le (B : ℕ) (x : ℤ) (hx : |x| ≤ (B : ℤ)) : zEnc x ≤ 2 * B + 1 := by
  have hab := abs_le.mp hx
  by_cases hneg : x < 0
  · have hz : zEnc x = 2 * x.natAbs + 1 := by simp [zEnc, hneg]
    rw [hz]; omega
  · have hz : zEnc x = 2 * x.natAbs := by simp [zEnc, hneg]
    rw [hz]; omega

lemma listMinAux_eq_minX_add (B : ℕ) (pts : List Point)
    (hbd : ∀ p ∈ pts, zEnc p.1 ≤ 2 * B + 1) :
    ∀ (acc : ℤ), (pts.map fun p => zShift B (zEnc p.1)).foldl min (acc + B).toNat =
      (pts.foldl (fun m p => min m p.1) acc + B).toNat := by
  induction pts with
  | nil => intro acc; rfl
  | cons p ps ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons]
    have hp := zShift_zEnc_eq B p.1 (hbd p (List.mem_cons_self ..))
    have hmin : min (acc + B).toNat (zShift B (zEnc p.1)) = (min acc p.1 + B).toNat := by omega
    rw [hmin]
    exact ih (fun q hq => hbd q (List.mem_cons_of_mem p hq)) (min acc p.1)

lemma listMinAux_eq_minY_add (B : ℕ) (pts : List Point)
    (hbd : ∀ p ∈ pts, zEnc p.2 ≤ 2 * B + 1) :
    ∀ (acc : ℤ), (pts.map fun p => zShift B (zEnc p.2)).foldl min (acc + B).toNat =
      (pts.foldl (fun m p => min m p.2) acc + B).toNat := by
  induction pts with
  | nil => intro acc; rfl
  | cons p ps ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons]
    have hp := zShift_zEnc_eq B p.2 (hbd p (List.mem_cons_self ..))
    have hmin : min (acc + B).toNat (zShift B (zEnc p.2)) = (min acc p.2 + B).toNat := by omega
    rw [hmin]
    exact ih (fun q hq => hbd q (List.mem_cons_of_mem p hq)) (min acc p.2)

/-- Pure payload builder for Stage R3 input: `[aSign, aNum, bSign, bNum, denom, pts.length] ++ flat(zEnc pts)`. -/
def packStage3Payload (aSign : Bool) (aNum : ℕ) (bSign : Bool) (bNum denom : ℕ)
    (pts : List Point) : List ℕ :=
  [if aSign then 1 else 0, aNum, if bSign then 1 else 0, bNum, denom, pts.length] ++
    pts.flatMap fun p => [zEnc p.1, zEnc p.2]

/-- Pure Stage R3 specification on `(budget, xs)`: validates all bounds `≤ budget`, shifts points via
    `zShift`, and emits the exact unary `encodeRawTriInstance` (or `[]` if invalid). -/
def stage3Spec (budget : ℕ) (xs : List ℕ) : Str :=
  if 6 ≤ xs.length then
    let aSignN := xs.getD 0 0
    let aNum := xs.getD 1 0
    let bSignN := xs.getD 2 0
    let bNum := xs.getD 3 0
    let denom := xs.getD 4 0
    let nPts := xs.getD 5 0
    if xs.length = 6 + 2 * nPts ∧ aNum ≤ budget ∧ bNum ≤ budget ∧ denom ≤ budget ∧ nPts ≤ budget ∧
        (List.range (2 * nPts)).all (fun j => decide (xs.getD (6 + j) 0 ≤ 2 * budget + 1)) then
      let shX : List ℕ := (List.range nPts).map fun j => zShift budget (xs.getD (6 + 2 * j) 0)
      let shY : List ℕ := (List.range nPts).map fun j => zShift budget (xs.getD (6 + 2 * j + 1) 0)
      let mx := shX.foldl min budget
      let my := shY.foldl min budget
      let sites : List (ℕ × ℕ) :=
        (List.range nPts).map fun j =>
          (zShift budget (xs.getD (6 + 2 * j) 0) - mx,
           zShift budget (xs.getD (6 + 2 * j + 1) 0) - my)
      encodeRawTriInstance ⟨sites, decide (aSignN ≠ 0), aNum, decide (bSignN ≠ 0), bNum, denom⟩
    else []
  else []

/-- Stage R3 end-to-end string function. -/
def routingStage3Fn (s : Str) : Str :=
  match decBudgetList s with
  | none => []
  | some (budget, xs) => stage3Spec budget xs

private lemma flatMap_zEnc_pair_getD (ps : List Point) (k : ℕ) (hk : k < ps.length) :
    (ps.flatMap fun p => [zEnc p.1, zEnc p.2]).getD (2 * k) 0 = zEnc (ps[k]'hk).1 ∧
    (ps.flatMap fun p => [zEnc p.1, zEnc p.2]).getD (2 * k + 1) 0 = zEnc (ps[k]'hk).2 := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p pt ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hk' : k' < pt.length := by simp at hk; omega
      have h1 : 2 * (k' + 1) = (2 * k') + 1 + 1 := by omega
      have hih := ih k' hk'
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
      rw [h1]
      exact ⟨by simpa only [List.getD_cons_succ] using hih.1,
             by simpa only [List.getD_cons_succ] using hih.2⟩

/-- Exact agreement of `stage3Spec` with `encodeRawTriInstance ⟨shiftPointsToNat pts, ...⟩`! -/
theorem stage3Spec_packStage3Payload
    (budget : ℕ) (aSign : Bool) (aNum : ℕ) (bSign : Bool) (bNum denom : ℕ) (pts : List Point)
    (ha : aNum ≤ budget) (hb : bNum ≤ budget) (hd : denom ≤ budget) (hn : pts.length ≤ budget)
    (hpts : ∀ p ∈ pts, |p.1| ≤ (budget : ℤ) ∧ |p.2| ≤ (budget : ℤ)) :
    stage3Spec budget (packStage3Payload aSign aNum bSign bNum denom pts) =
      encodeRawTriInstance ⟨shiftPointsToNat pts, aSign, aNum, bSign, bNum, denom⟩ := by
  have hflat_len : ∀ ps : List Point, (ps.flatMap fun p => [zEnc p.1, zEnc p.2]).length = 2 * ps.length := by
    intro ps; induction ps with
    | nil => rfl
    | cons p pt ih => simp [ih]; omega
  have hlen : (packStage3Payload aSign aNum bSign bNum denom pts).length = 6 + 2 * pts.length := by
    simp [packStage3Payload, hflat_len]; omega
  have hget : ∀ (ps : List Point) (j : ℕ) (hj : j < ps.length),
      (packStage3Payload aSign aNum bSign bNum denom ps).getD (6 + 2 * j) 0 = zEnc (ps[j]'hj).1 ∧
      (packStage3Payload aSign aNum bSign bNum denom ps).getD (6 + 2 * j + 1) 0 = zEnc (ps[j]'hj).2 := by
    intro ps j hj
    have h0 : 6 + 2 * j = (2 * j) + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    have hp := flatMap_zEnc_pair_getD ps j hj
    unfold packStage3Payload
    rw [h0]
    exact ⟨by simpa only [List.cons_append, List.nil_append, List.getD_cons_succ] using hp.1,
           by simpa only [List.cons_append, List.nil_append, List.getD_cons_succ] using hp.2⟩
  have hall : (List.range (2 * pts.length)).all
      (fun j => decide ((packStage3Payload aSign aNum bSign bNum denom pts).getD (6 + j) 0 ≤ 2 * budget + 1)) = true := by
    rw [List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    simp only [decide_eq_true_eq]
    have hq : j / 2 < pts.length := by omega
    have hbd := hpts pts[j / 2] (List.getElem_mem hq)
    rcases Nat.mod_two_eq_zero_or_one j with hm | hm
    · have hj_eq : j = 2 * (j / 2) := by omega
      rw [hj_eq, (hget pts (j / 2) hq).1]
      exact zEnc_le_of_abs_le budget _ hbd.1
    · have hj_eq : j = 2 * (j / 2) + 1 := by omega
      have hadd : 6 + (2 * (j / 2) + 1) = 6 + 2 * (j / 2) + 1 := by omega
      rw [hj_eq, hadd, (hget pts (j / 2) hq).2]
      exact zEnc_le_of_abs_le budget _ hbd.2
  have hsign : ∀ b : Bool, decide ((if b then 1 else 0) ≠ 0) = b := fun b => by cases b <;> rfl
  unfold stage3Spec
  have hxs0 : (packStage3Payload aSign aNum bSign bNum denom pts).getD 0 0 = if aSign then 1 else 0 := rfl
  have hxs1 : (packStage3Payload aSign aNum bSign bNum denom pts).getD 1 0 = aNum := rfl
  have hxs2 : (packStage3Payload aSign aNum bSign bNum denom pts).getD 2 0 = if bSign then 1 else 0 := rfl
  have hxs3 : (packStage3Payload aSign aNum bSign bNum denom pts).getD 3 0 = bNum := rfl
  have hxs4 : (packStage3Payload aSign aNum bSign bNum denom pts).getD 4 0 = denom := rfl
  have hxs5 : (packStage3Payload aSign aNum bSign bNum denom pts).getD 5 0 = pts.length := rfl
  change (if 6 ≤ (packStage3Payload aSign aNum bSign bNum denom pts).length then _ else []) = _
  rw [if_pos (by omega)]
  dsimp only
  rw [hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
  rw [if_pos ⟨hlen, ha, hb, hd, hn, hall⟩]
  simp only [hsign]
  congr 1; congr 1
  have hshX_eq : ((List.range pts.length).map fun j =>
      zShift budget ((packStage3Payload aSign aNum bSign bNum denom pts).getD (6 + 2 * j) 0)) =
      pts.map fun p => zShift budget (zEnc p.1) := by
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    rw [(hget pts j (by simp at hj1; exact hj1)).1]
  have hshY_eq : ((List.range pts.length).map fun j =>
      zShift budget ((packStage3Payload aSign aNum bSign bNum denom pts).getD (6 + 2 * j + 1) 0)) =
      pts.map fun p => zShift budget (zEnc p.2) := by
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    rw [(hget pts j (by simp at hj1; exact hj1)).2]
  rw [hshX_eq, hshY_eq]
  have hmx : (pts.map fun p => zShift budget (zEnc p.1)).foldl min budget =
      (minX pts + (budget : ℤ)).toNat := by
    have h0 : ((0 : ℤ) + (budget : ℤ)).toNat = budget := by omega
    simpa only [h0, minX] using listMinAux_eq_minX_add budget pts (fun q hq => zEnc_le_of_abs_le budget _ (hpts q hq).1) 0
  have hmy : (pts.map fun p => zShift budget (zEnc p.2)).foldl min budget =
      (minY pts + (budget : ℤ)).toNat := by
    have h0 : ((0 : ℤ) + (budget : ℤ)).toNat = budget := by omega
    simpa only [h0, minY] using listMinAux_eq_minY_add budget pts (fun q hq => zEnc_le_of_abs_le budget _ (hpts q hq).2) 0
  rw [hmx, hmy]
  unfold shiftPointsToNat
  refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  have hjlt : j < pts.length := by simp at hj1; exact hj1
  rw [(hget pts j hjlt).1, (hget pts j hjlt).2]
  have hq_mem : pts[j]'hjlt ∈ pts := List.getElem_mem hjlt
  have hq_bd := hpts _ hq_mem
  have hzx := zShift_zEnc_eq budget (pts[j]'hjlt).1 (zEnc_le_of_abs_le budget _ hq_bd.1)
  have hzy := zShift_zEnc_eq budget (pts[j]'hjlt).2 (zEnc_le_of_abs_le budget _ hq_bd.2)
  have hmx_le : minX pts ≤ (pts[j]'hjlt).1 := minX_le hq_mem
  have hmy_le : minY pts ≤ (pts[j]'hjlt).2 := minY_le hq_mem
  have hmx_ge : -(budget : ℤ) ≤ minX pts := by
    have : ∀ (qs : List Point) (acc : ℤ), -(budget : ℤ) ≤ acc →
        (∀ q ∈ qs, -(budget : ℤ) ≤ q.1) → -(budget : ℤ) ≤ qs.foldl (fun m q => min m q.1) acc := by
      intro qs; induction qs with
      | nil => intro acc ha _; exact ha
      | cons q qt ih =>
        intro acc ha hqs
        exact ih (min acc q.1) (le_min ha (hqs q (List.mem_cons_self ..)))
          (fun r hr => hqs r (List.mem_cons_of_mem _ hr))
    exact this pts 0 (by omega) (fun q hq => (abs_le.mp (hpts q hq).1).1)
  have hmy_ge : -(budget : ℤ) ≤ minY pts := by
    have : ∀ (qs : List Point) (acc : ℤ), -(budget : ℤ) ≤ acc →
        (∀ q ∈ qs, -(budget : ℤ) ≤ q.2) → -(budget : ℤ) ≤ qs.foldl (fun m q => min m q.2) acc := by
      intro qs; induction qs with
      | nil => intro acc ha _; exact ha
      | cons q qt ih =>
        intro acc ha hqs
        exact ih (min acc q.2) (le_min ha (hqs q (List.mem_cons_self ..)))
          (fun r hr => hqs r (List.mem_cons_of_mem _ hr))
    exact this pts 0 (by omega) (fun q hq => (abs_le.mp (hpts q hq).2).1)
  exact Prod.ext (by omega) (by omega)

/-- RAM subroutine computing `zShift (reg 0) (reg rIn)` into `reg rOut` (preserves all other user regs). -/
def rZShift (rIn rOut : UReg) : RAMProg 32 :=
  rIfNz (.mod (.reg rIn) (.const 2))
    (rAssign rOut (.sub (.reg 0) (.div (.reg rIn) (.const 2))))
    (rAssign rOut (.add (.reg 0) (.div (.reg rIn) (.const 2))))

lemma rZShift_execV {rIn rOut : UReg} {s : RAMState 32} {V M : ℕ}
    (hs : ValBounded s V M) (hV : s.regs (uReg 0) + s.regs (uReg rIn) + 2 ≤ V) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rOut) = zShift (s.regs (uReg 0)) (s.regs (uReg rIn)) ∧
      (∀ r : UReg, r ≠ rOut → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (rZShift rIn rOut) s s' 12 V M := by
  obtain ⟨s1, hbd1, hm1, hi1, ho1, hr1, hag1, hex1⟩ :=
    RTerm.compile_execV (.mod (.reg rIn) (.const 2)) 0 (sReg 0) s V M hs
      (by simp [RTerm.depth]) (by simp [sReg])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; omega)
  have hag24 : AgreeBelow 24 s1.regs s.regs := fun i hi =>
    hag1 i hi (fun h => by have := congrArg Fin.val h; dsimp [sReg] at this; omega)
  have hs1_0 : s1.regs (uReg 0) = s.regs (uReg 0) := hag24 (uReg 0) (by decide)
  have hs1_in : s1.regs (uReg rIn) = s.regs (uReg rIn) := hag24 (uReg rIn) rIn.isLt
  have hr1' : s1.regs (sReg 0) = s.regs (uReg rIn) % 2 := hr1
  rcases Nat.mod_two_eq_zero_or_one (s.regs (uReg rIn)) with hmod | hmod
  · obtain ⟨s2, hbd2, hm2, hi2, ho2, hr2, hag2, hex2⟩ :=
      rAssign_execV (dst := rOut) (e := .add (.reg 0) (.div (.reg rIn) (.const 2))) hbd1
        (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, RTerm.eval, hs1_0, hs1_in, max_le_iff]; omega)
    refine ⟨s2, hbd2, hm2.trans hm1, hi2.trans hi1, ho2.trans ho1, ?_, ?_, fun B hB => ?_⟩
    · simp only [hr2, RTerm.eval, hs1_0, hs1_in, zShift, hmod, ↓reduceIte]
    · intro r hr; rw [hag2 r hr]; exact hag24 (uReg r) r.isLt
    · obtain ⟨k1, hk1, hx1⟩ := hex1 B hB
      obtain ⟨k2, hk2, hx2⟩ := hex2 B hB
      have hst1 : RTerm.steps (.mod (.reg rIn) (.const 2)) = 3 := rfl
      have hst2 : RTerm.steps (.add (.reg 0) (.div (.reg rIn) (.const 2))) = 5 := rfl
      rw [hst1] at hk1; rw [hst2] at hk2
      exact ⟨k1 + (k2 + 1), by omega, hx1.seq (.ifNz_false (by omega) hx2)⟩
  · obtain ⟨s2, hbd2, hm2, hi2, ho2, hr2, hag2, hex2⟩ :=
      rAssign_execV (dst := rOut) (e := .sub (.reg 0) (.div (.reg rIn) (.const 2))) hbd1
        (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, RTerm.eval, hs1_0, hs1_in, max_le_iff]; omega)
    refine ⟨s2, hbd2, hm2.trans hm1, hi2.trans hi1, ho2.trans ho1, ?_, ?_, fun B hB => ?_⟩
    · simp only [hr2, RTerm.eval, hs1_0, hs1_in, zShift, hmod, one_ne_zero, ↓reduceIte]
    · intro r hr; rw [hag2 r hr]; exact hag24 (uReg r) r.isLt
    · obtain ⟨k1, hk1, hx1⟩ := hex1 B hB
      obtain ⟨k2, hk2, hx2⟩ := hex2 B hB
      have hst1 : RTerm.steps (.mod (.reg rIn) (.const 2)) = 3 := rfl
      have hst2 : RTerm.steps (.sub (.reg 0) (.div (.reg rIn) (.const 2))) = 5 := rfl
      rw [hst1] at hk1; rw [hst2] at hk2
      exact ⟨k1 + (k2 + 1), by omega, hx1.seq (.ifNz_true (by omega) hx2)⟩

/-- Stage R3 Loop 1: check all `2 * nPts` zigzag coordinates `≤ 2 * budget + 1`. -/
def stage3Loop1 : RAMProg 32 :=
  rFor 11 12 (.mul (.const 2) (.reg 8)) (rSeq [
    rAssign 13 (.load (.add (.const 6) (.reg 11))),
    rAssign 2 (.mul (.reg 2) (.lt (.reg 13) (.add (.mul (.const 2) (.reg 0)) (.const 2))))
  ])

/-- Stage R3 Loop 2: compute `mx` in reg 9 and `my` in reg 10. -/
def stage3Loop2 : RAMProg 32 :=
  rFor 11 12 (.reg 8) (rSeq [
    rAssign 13 (.load (.add (.const 6) (.mul (.const 2) (.reg 11)))),
    rZShift 13 14,
    rIfNz (.lt (.reg 14) (.reg 9)) (rAssign 9 (.reg 14)) .skip,
    rAssign 13 (.load (.add (.const 7) (.mul (.const 2) (.reg 11)))),
    rZShift 13 14,
    rIfNz (.lt (.reg 14) (.reg 10)) (rAssign 10 (.reg 14)) .skip
  ])

/-- Stage R3 Loop 3: emit each shifted site `(zShift budget ux - mx, zShift budget uy - my)` in unary. -/
def stage3Loop3 : RAMProg 32 :=
  rFor 11 12 (.reg 8) (rSeq [
    rAssign 13 (.load (.add (.const 6) (.mul (.const 2) (.reg 11)))),
    rZShift 13 14,
    rWriteUnary (.sub (.reg 14) (.reg 9)),
    rAssign 13 (.load (.add (.const 7) (.mul (.const 2) (.reg 11)))),
    rZShift 13 14,
    rWriteUnary (.sub (.reg 14) (.reg 10))
  ])

def stage3Inner2 : RAMProg 32 :=
  rSeq [
    rAssign 9 (.reg 0),
    rAssign 10 (.reg 0),
    stage3Loop2,
    rWriteUnary (.reg 8),
    stage3Loop3,
    rWriteBit (.reg 3),
    rWriteUnary (.reg 4),
    rWriteBit (.reg 5),
    rWriteUnary (.reg 6),
    rWriteUnary (.reg 7)
  ]

def stage3Inner1 : RAMProg 32 :=
  rSeq [stage3Loop1, .ifNz (uReg 2) stage3Inner2 .skip]

def stage3Body : RAMProg 32 :=
  rIfNz (.lt (.const 5) (.reg 1)) (rSeq [
    rAssign 3 (.load (.const 0)),
    rAssign 4 (.load (.const 1)),
    rAssign 5 (.load (.const 2)),
    rAssign 6 (.load (.const 3)),
    rAssign 7 (.load (.const 4)),
    rAssign 8 (.load (.const 5)),
    rAssign 2 (.eq (.reg 1) (.add (.const 6) (.mul (.const 2) (.reg 8)))),
    rAssign 2 (.mul (.reg 2) (.lt (.reg 4) (.add (.reg 0) (.const 1)))),
    rAssign 2 (.mul (.reg 2) (.lt (.reg 6) (.add (.reg 0) (.const 1)))),
    rAssign 2 (.mul (.reg 2) (.lt (.reg 7) (.add (.reg 0) (.const 1)))),
    rAssign 2 (.mul (.reg 2) (.lt (.reg 8) (.add (.reg 0) (.const 1)))),
    .ifNz (uReg 2) stage3Inner1 .skip
  ]) .skip

private lemma stage3Loop1_execV {xs : List ℕ} {budget nPts V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (hV : 2 * budget + 2 * nPts + 10 ≤ V)
    (hlen : xs.length = 6 + 2 * nPts)
    (hmem : ∀ j < xs.length, memRead s.mem j = xs.getD j 0)
    (h0 : s.regs (uReg 0) = budget) (h2 : s.regs (uReg 2) = 1) (h8 : s.regs (uReg 8) = nPts)
    (hout : s.out = []) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.out = [] ∧
      (∀ r : UReg, r ≠ 2 → r ≠ 11 → r ≠ 12 → r ≠ 13 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      s'.regs (uReg 2) = (if (List.range (2 * nPts)).all (fun k => decide (xs.getD (6 + k) 0 ≤ 2 * budget + 1)) then 1 else 0) ∧
      ExecV stage3Loop1 s s' (3 + (2 * nPts) * 20 + 4) V M := by
  let inv : ℕ → RAMState 32 → Prop := fun j t =>
    t.mem = s.mem ∧ t.out = [] ∧
    t.regs (uReg 11) = j ∧ t.regs (uReg 12) = 2 * nPts ∧
    (∀ r : UReg, r ≠ 2 → r ≠ 11 → r ≠ 12 → r ≠ 13 → t.regs (uReg r) = s.regs (uReg r)) ∧
    t.regs (uReg 2) = if (List.range j).all (fun k => decide (xs.getD (6 + k) 0 ≤ 2 * budget + 1)) then 1 else 0
  obtain ⟨s', hbd', hinv', hex'⟩ :=
    rFor_execV (i := 11) (limReg := 12) (lim := .mul (.const 2) (.reg 8))
      (body := rSeq [
        rAssign 13 (.load (.add (.const 6) (.reg 11))),
        rAssign 2 (.mul (.reg 2) (.lt (.reg 13) (.add (.mul (.const 2) (.reg 0)) (.const 2))))
      ])
      (N := 2 * nPts) (K := 16) (V := V) (M := M) (by decide) hs (by omega)
      (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, RTerm.eval, h8, max_le_iff]; omega)
      (by simp only [RTerm.eval, h8]) inv
      (fun t0 _ hm0 _ ho0 hlim0 hi0 hag0 =>
        ⟨hm0, ho0.trans hout, hi0, hlim0,
         fun r _ h11 h12 _ => hag0 r h11 h12,
         by rw [hag0 2 (by decide) (by decide), h2]; rfl⟩)
      (fun j t hj hbd_t hinv => by
        rcases hinv with ⟨hm_t, ho_t, h11t, h12t, hpres, h2t⟩
        refine ⟨h11t, h12t, ?_⟩
        have hread : memRead t.mem (6 + j) = xs.getD (6 + j) 0 := by rw [hm_t]; exact hmem (6 + j) (by omega)
        have hval_le : xs.getD (6 + j) 0 ≤ V := by rw [← hread]; exact hbd_t.memRead_le _
        obtain ⟨t1, hbd_t1, hm_t1, _, ho_t1, hr_t1, hag_t1, hex_t1⟩ :=
          rAssign_execV (dst := 13) (e := .load (.add (.const 6) (.reg 11))) hbd_t
            (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, RTerm.eval, h11t, hread, max_le_iff]; omega)
        have ht1_13 : t1.regs (uReg 13) = xs.getD (6 + j) 0 := by simpa only [RTerm.eval, h11t, hread] using hr_t1
        have ht1_0 : t1.regs (uReg 0) = budget := by rw [hag_t1 0 (by decide), hpres 0 (by decide) (by decide) (by decide) (by decide), h0]
        have ht1_2 : t1.regs (uReg 2) = if (List.range j).all (fun k => decide (xs.getD (6 + k) 0 ≤ 2 * budget + 1)) then 1 else 0 := by
          rw [hag_t1 2 (by decide), h2t]
        have h2_le1 : t1.regs (uReg 2) ≤ 1 := by rw [ht1_2]; split_ifs <;> omega
        have hmul1 : t1.regs (uReg 2) * (if xs.getD (6 + j) 0 < 2 * budget + 2 then 1 else 0) ≤ 1 := by
          split_ifs <;> omega
        obtain ⟨t2, hbd_t2, hm_t2, _, ho_t2, hr_t2, hag_t2, hex_t2⟩ :=
          rAssign_execV (dst := 2) (e := .mul (.reg 2) (.lt (.reg 13) (.add (.mul (.const 2) (.reg 0)) (.const 2)))) hbd_t1
            (by simp [RTerm.depth]) (by
              simp only [RTerm.maxVal, RTerm.eval, ht1_0, ht1_13, max_le_iff]
              split_ifs at hmul1 ⊢ <;> omega)
        refine ⟨t2, hbd_t2,
          by rw [hag_t2 11 (by decide), hag_t1 11 (by decide), h11t],
          by rw [hag_t2 12 (by decide), hag_t1 12 (by decide), h12t],
          (hex_t1.seq hex_t2).mono (by simp [RTerm.steps]) le_rfl le_rfl,
          fun tN hmN _ hoN hiN hagN =>
            ⟨hmN.trans (hm_t2.trans (hm_t1.trans hm_t)), hoN.trans (ho_t2.trans (ho_t1.trans ho_t)),
             hiN, by rw [hagN 12 (by decide), hag_t2 12 (by decide), hag_t1 12 (by decide), h12t],
             fun r hr2 hr11 hr12 hr13 => by
               rw [hagN r hr11, hag_t2 r hr2, hag_t1 r hr13]; exact hpres r hr2 hr11 hr12 hr13,
             by rw [hagN 2 (by decide), hr_t2]; simp only [RTerm.eval, ht1_0, ht1_13, ht1_2,
                  List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
                have hlt_iff : xs.getD (6 + j) 0 < 2 * budget + 2 ↔ xs.getD (6 + j) 0 ≤ 2 * budget + 1 := by omega
                cases (List.range j).all (fun k => decide (xs.getD (6 + k) 0 ≤ 2 * budget + 1)) <;>
                  by_cases hle : xs.getD (6 + j) 0 ≤ 2 * budget + 1
                · simp only [hle, hlt_iff.mpr hle, decide_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_mul]
                · simp only [hle, hlt_iff.not.mpr hle, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_mul]
                · simp only [hle, hlt_iff.mpr hle, decide_true, Bool.true_and, ↓reduceIte, mul_one]
                · simp only [hle, hlt_iff.not.mpr hle, decide_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, mul_zero]⟩⟩)
  rcases hinv' with ⟨hm', ho', _, _, hpres', h2'⟩
  exact ⟨s', hbd', hm', ho', hpres', h2', hex'.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩

private lemma stage3Loop2_execV {xs : List ℕ} {budget nPts V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (hV : 3 * budget + 2 * nPts + 20 ≤ V)
    (hlen : xs.length = 6 + 2 * nPts)
    (hmem : ∀ j < xs.length, memRead s.mem j = xs.getD j 0)
    (hall : ∀ j < 2 * nPts, xs.getD (6 + j) 0 ≤ 2 * budget + 1)
    (h0 : s.regs (uReg 0) = budget) (h8 : s.regs (uReg 8) = nPts)
    (h9 : s.regs (uReg 9) = budget) (h10 : s.regs (uReg 10) = budget) (hout : s.out = []) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.out = [] ∧
      (∀ r : UReg, r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      s'.regs (uReg 9) = ((List.range nPts).map fun k => zShift budget (xs.getD (6 + 2 * k) 0)).foldl min budget ∧
      s'.regs (uReg 10) = ((List.range nPts).map fun k => zShift budget (xs.getD (6 + 2 * k + 1) 0)).foldl min budget ∧
      ExecV stage3Loop2 s s' (1 + nPts * 64 + 4) V M := by
  let inv : ℕ → RAMState 32 → Prop := fun j t =>
    t.mem = s.mem ∧ t.out = [] ∧ t.regs (uReg 11) = j ∧ t.regs (uReg 12) = nPts ∧
    (∀ r : UReg, r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → t.regs (uReg r) = s.regs (uReg r)) ∧
    t.regs (uReg 9) = ((List.range j).map fun k => zShift budget (xs.getD (6 + 2 * k) 0)).foldl min budget ∧
    t.regs (uReg 10) = ((List.range j).map fun k => zShift budget (xs.getD (6 + 2 * k + 1) 0)).foldl min budget
  obtain ⟨s', hbd', hinv', hex'⟩ :=
    rFor_execV (i := 11) (limReg := 12) (lim := .reg 8)
      (body := rSeq [
        rAssign 13 (.load (.add (.const 6) (.mul (.const 2) (.reg 11)))),
        rZShift 13 14,
        rIfNz (.lt (.reg 14) (.reg 9)) (rAssign 9 (.reg 14)) .skip,
        rAssign 13 (.load (.add (.const 7) (.mul (.const 2) (.reg 11)))),
        rZShift 13 14,
        rIfNz (.lt (.reg 14) (.reg 10)) (rAssign 10 (.reg 14)) .skip
      ])
      (N := nPts) (K := 60) (V := V) (M := M) (by decide) hs (by omega)
      (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, h8]; omega)
      (by simp only [RTerm.eval, h8]) inv
      (fun t0 _ hm0 _ ho0 hlim0 hi0 hag0 =>
        ⟨hm0, ho0.trans hout, hi0, hlim0,
         fun r _ _ h11 h12 _ _ => hag0 r h11 h12,
         by rw [hag0 9 (by decide) (by decide), h9]; rfl,
         by rw [hag0 10 (by decide) (by decide), h10]; rfl⟩)
      (fun j t hj hbd_t hinv => by
        rcases hinv with ⟨hm_t, ho_t, h11t, h12t, hpres, h9t, h10t⟩
        refine ⟨h11t, h12t, ?_⟩
        have h0t : t.regs (uReg 0) = budget := by rw [hpres 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0]
        have hux_le : xs.getD (6 + 2 * j) 0 ≤ 2 * budget + 1 := hall (2 * j) (by omega)
        have huy_le : xs.getD (6 + 2 * j + 1) 0 ≤ 2 * budget + 1 := by
          have := hall (2 * j + 1) (by omega); simpa only [Nat.add_assoc] using this
        have hrx : memRead t.mem (6 + 2 * j) = xs.getD (6 + 2 * j) 0 := by rw [hm_t]; exact hmem (6 + 2 * j) (by omega)
        have hry : memRead t.mem (7 + 2 * j) = xs.getD (6 + 2 * j + 1) 0 := by
          have h7 : 7 + 2 * j = 6 + 2 * j + 1 := by omega
          rw [h7, hm_t]; exact hmem (6 + 2 * j + 1) (by omega)
        obtain ⟨a1, hbda1, hma1, _, hoa1, hra1, haga1, hexa1⟩ :=
          rAssign_execV (dst := 13) (e := .load (.add (.const 6) (.mul (.const 2) (.reg 11)))) hbd_t
            (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, RTerm.eval, h11t, hrx, max_le_iff]; omega)
        have ha1_13 : a1.regs (uReg 13) = xs.getD (6 + 2 * j) 0 := by simpa only [RTerm.eval, h11t, hrx] using hra1
        have ha1_0 : a1.regs (uReg 0) = budget := by rw [haga1 0 (by decide), h0t]
        obtain ⟨a2, hbda2, hma2, _, hoa2, hra2, haga2, hexa2⟩ :=
          rZShift_execV (rIn := 13) (rOut := 14) hbda1 (by rw [ha1_0, ha1_13]; omega)
        have ha2_14 : a2.regs (uReg 14) = zShift budget (xs.getD (6 + 2 * j) 0) := by rw [hra2, ha1_0, ha1_13]
        have ha2_9 : a2.regs (uReg 9) = t.regs (uReg 9) := by rw [haga2 9 (by decide), haga1 9 (by decide)]
        have hzx_le : zShift budget (xs.getD (6 + 2 * j) 0) ≤ 2 * budget := zShift_le budget _ hux_le
        obtain ⟨a3, hbda3, ⟨hma3, hoa3, ha3_9, haga3⟩, hexa3⟩ :=
          rIfNz_execV (cond := .lt (.reg 14) (.reg 9)) (thn := rAssign 9 (.reg 14)) (els := .skip)
            (K := 1) (P := fun q => q.mem = a2.mem ∧ q.out = a2.out ∧
            q.regs (uReg 9) = min (t.regs (uReg 9)) (zShift budget (xs.getD (6 + 2 * j) 0)) ∧
            ∀ r : UReg, r ≠ 9 → q.regs (uReg r) = a2.regs (uReg r))
            hbda2 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ha2_14, ha2_9, max_le_iff]; have := hbd_t.1 (uReg 9); split_ifs <;> omega)
            (fun hc q1 hbdq1 hmq1 _ hoq1 hagq1 => by
              have hlt : zShift budget (xs.getD (6 + 2 * j) 0) < t.regs (uReg 9) := by
                simp only [RTerm.eval, ha2_14, ha2_9] at hc; split_ifs at hc with hlt'; exact hlt'; contradiction
              obtain ⟨q2, hbdq2, hmq2, _, hoq2, hrq2, hagq2, hexq2⟩ :=
                rAssign_execV (dst := 9) (e := .reg 14) hbdq1 (by simp [RTerm.depth]) (by simp only [RTerm.maxVal]; exact hbdq1.1 _)
              exact ⟨q2, hbdq2, ⟨hmq2.trans hmq1, hoq2.trans hoq1,
                by rw [hrq2]; simp only [RTerm.eval, hagq1 (uReg 14) (by decide), ha2_14]; omega,
                fun r hr => by rw [hagq2 r hr]; exact hagq1 (uReg r) r.isLt⟩, hexq2⟩)
            (fun hc q1 hbdq1 hmq1 _ hoq1 hagq1 => by
              have hge : t.regs (uReg 9) ≤ zShift budget (xs.getD (6 + 2 * j) 0) := by
                simp only [RTerm.eval, ha2_14, ha2_9] at hc; split_ifs at hc with hlt'; omega
              exact ⟨q1, hbdq1, ⟨hmq1, hoq1,
                by rw [hagq1 (uReg 9) (by decide), ha2_9]; omega,
                fun r _ => hagq1 (uReg r) r.isLt⟩, ExecV.skip hbdq1⟩)
        have ha3_mem : a3.mem = t.mem := hma3.trans (hma2.trans hma1)
        have ha3_11 : a3.regs (uReg 11) = j := by rw [haga3 11 (by decide), haga2 11 (by decide), haga1 11 (by decide), h11t]
        obtain ⟨b1, hbdb1, hmb1, _, hob1, hrb1, hagb1, hexb1⟩ :=
          rAssign_execV (dst := 13) (e := .load (.add (.const 7) (.mul (.const 2) (.reg 11)))) hbda3
            (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, RTerm.eval, ha3_11, ha3_mem, hry, max_le_iff]; omega)
        have hb1_13 : b1.regs (uReg 13) = xs.getD (6 + 2 * j + 1) 0 := by simpa only [RTerm.eval, ha3_11, ha3_mem, hry] using hrb1
        have hb1_0 : b1.regs (uReg 0) = budget := by rw [hagb1 0 (by decide), haga3 0 (by decide), haga2 0 (by decide), ha1_0]
        obtain ⟨b2, hbdb2, hmb2, _, hob2, hrb2, hagb2, hexb2⟩ :=
          rZShift_execV (rIn := 13) (rOut := 14) hbdb1 (by rw [hb1_0, hb1_13]; omega)
        have hb2_14 : b2.regs (uReg 14) = zShift budget (xs.getD (6 + 2 * j + 1) 0) := by rw [hrb2, hb1_0, hb1_13]
        have hb2_10 : b2.regs (uReg 10) = t.regs (uReg 10) := by
          rw [hagb2 10 (by decide), hagb1 10 (by decide), haga3 10 (by decide), haga2 10 (by decide), haga1 10 (by decide)]
        have hzy_le : zShift budget (xs.getD (6 + 2 * j + 1) 0) ≤ 2 * budget := zShift_le budget _ huy_le
        obtain ⟨b3, hbdb3, ⟨hmb3, hob3, hb3_10, hagb3⟩, hexb3⟩ :=
          rIfNz_execV (cond := .lt (.reg 14) (.reg 10)) (thn := rAssign 10 (.reg 14)) (els := .skip)
            (K := 1) (P := fun q => q.mem = b2.mem ∧ q.out = b2.out ∧
            q.regs (uReg 10) = min (t.regs (uReg 10)) (zShift budget (xs.getD (6 + 2 * j + 1) 0)) ∧
            ∀ r : UReg, r ≠ 10 → q.regs (uReg r) = b2.regs (uReg r))
            hbdb2 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hb2_14, hb2_10, max_le_iff]; have := hbd_t.1 (uReg 10); split_ifs <;> omega)
            (fun hc q1 hbdq1 hmq1 _ hoq1 hagq1 => by
              have hlt : zShift budget (xs.getD (6 + 2 * j + 1) 0) < t.regs (uReg 10) := by
                simp only [RTerm.eval, hb2_14, hb2_10] at hc; split_ifs at hc with hlt'; exact hlt'; contradiction
              obtain ⟨q2, hbdq2, hmq2, _, hoq2, hrq2, hagq2, hexq2⟩ :=
                rAssign_execV (dst := 10) (e := .reg 14) hbdq1 (by simp [RTerm.depth]) (by simp only [RTerm.maxVal]; exact hbdq1.1 _)
              exact ⟨q2, hbdq2, ⟨hmq2.trans hmq1, hoq2.trans hoq1,
                by rw [hrq2]; simp only [RTerm.eval, hagq1 (uReg 14) (by decide), hb2_14]; omega,
                fun r hr => by rw [hagq2 r hr]; exact hagq1 (uReg r) r.isLt⟩, hexq2⟩)
            (fun hc q1 hbdq1 hmq1 _ hoq1 hagq1 => by
              have hge : t.regs (uReg 10) ≤ zShift budget (xs.getD (6 + 2 * j + 1) 0) := by
                simp only [RTerm.eval, hb2_14, hb2_10] at hc; split_ifs at hc with hlt'; omega
              exact ⟨q1, hbdq1, ⟨hmq1, hoq1,
                by rw [hagq1 (uReg 10) (by decide), hb2_10]; omega,
                fun r _ => hagq1 (uReg r) r.isLt⟩, ExecV.skip hbdq1⟩)
        have hpres_b3 : ∀ r : UReg, r ≠ 9 → r ≠ 10 → r ≠ 13 → r ≠ 14 → b3.regs (uReg r) = t.regs (uReg r) := fun r h9' h10' h13' h14' => by
          rw [hagb3 r h10', hagb2 r h14', hagb1 r h13', haga3 r h9', haga2 r h14', haga1 r h13']
        refine ⟨b3, hbdb3, hpres_b3 11 (by decide) (by decide) (by decide) (by decide) ▸ h11t,
          hpres_b3 12 (by decide) (by decide) (by decide) (by decide) ▸ h12t,
          (hexa1.seq (hexa2.seq (hexa3.seq (hexb1.seq (hexb2.seq hexb3))))).mono (by simp [RTerm.steps]) le_rfl le_rfl,
          fun tN hmN _ hoN hiN hagN =>
            ⟨hmN.trans (hmb3.trans (hmb2.trans (hmb1.trans (ha3_mem.trans hm_t)))),
             hoN.trans (hob3.trans (hob2.trans (hob1.trans (hoa3.trans (hoa2.trans (hoa1.trans ho_t)))))),
             hiN, by rw [hagN 12 (by decide), hpres_b3 12 (by decide) (by decide) (by decide) (by decide), h12t],
             fun r hr9 hr10 hr11 hr12 hr13 hr14 => by
               rw [hagN r hr11, hpres_b3 r hr9 hr10 hr13 hr14]; exact hpres r hr9 hr10 hr11 hr12 hr13 hr14,
             by rw [hagN 9 (by decide), hagb3 9 (by decide), hagb2 9 (by decide), hagb1 9 (by decide), ha3_9, h9t]
                simp [List.range_succ, List.foldl_append],
             by rw [hagN 10 (by decide), hb3_10, h10t]; simp [List.range_succ, List.foldl_append]⟩⟩)
  rcases hinv' with ⟨hm', ho', _, _, hpres', h9', h10'⟩
  exact ⟨s', hbd', hm', ho', hpres', h9', h10', hex'.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩

private lemma stage3Loop3_execV {xs : List ℕ} {budget nPts mx my V M : ℕ} {pref : Str} {s : RAMState 32}
    (hs : ValBounded s V M) (hV : 3 * budget + 2 * nPts + 20 ≤ V)
    (hlen : xs.length = 6 + 2 * nPts)
    (hmem : ∀ j < xs.length, memRead s.mem j = xs.getD j 0)
    (hall : ∀ j < 2 * nPts, xs.getD (6 + j) 0 ≤ 2 * budget + 1)
    (h0 : s.regs (uReg 0) = budget) (h8 : s.regs (uReg 8) = nPts)
    (h9 : s.regs (uReg 9) = mx) (h10 : s.regs (uReg 10) = my) (hout : s.out = pref) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧
      (∀ r : UReg, r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      s'.out = pref ++ ((List.range nPts).flatMap fun k =>
        encNat (zShift budget (xs.getD (6 + 2 * k) 0) - mx) ++
        encNat (zShift budget (xs.getD (6 + 2 * k + 1) 0) - my)) ∧
      ExecV stage3Loop3 s s' (1 + nPts * (12 * budget + 64) + 4) V M := by
  let inv : ℕ → RAMState 32 → Prop := fun j t =>
    t.mem = s.mem ∧ t.regs (uReg 11) = j ∧ t.regs (uReg 12) = nPts ∧
    (∀ r : UReg, r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → t.regs (uReg r) = s.regs (uReg r)) ∧
    t.out = pref ++ ((List.range j).flatMap fun k =>
      encNat (zShift budget (xs.getD (6 + 2 * k) 0) - mx) ++
      encNat (zShift budget (xs.getD (6 + 2 * k + 1) 0) - my))
  obtain ⟨s', hbd', hinv', hex'⟩ :=
    rFor_execV (i := 11) (limReg := 12) (lim := .reg 8)
      (body := rSeq [
        rAssign 13 (.load (.add (.const 6) (.mul (.const 2) (.reg 11)))),
        rZShift 13 14,
        rWriteUnary (.sub (.reg 14) (.reg 9)),
        rAssign 13 (.load (.add (.const 7) (.mul (.const 2) (.reg 11)))),
        rZShift 13 14,
        rWriteUnary (.sub (.reg 14) (.reg 10))
      ])
      (N := nPts) (K := 12 * budget + 60) (V := V) (M := M) (by decide) hs (by omega)
      (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, h8]; omega)
      (by simp only [RTerm.eval, h8]) inv
      (fun t0 _ hm0 _ ho0 hlim0 hi0 hag0 =>
        ⟨hm0, hi0, hlim0, fun r h11 h12 _ _ => hag0 r h11 h12, by simp [ho0, hout]⟩)
      (fun j t hj hbd_t hinv => by
        rcases hinv with ⟨hm_t, h11t, h12t, hpres, hot⟩
        refine ⟨h11t, h12t, ?_⟩
        have h0t : t.regs (uReg 0) = budget := by rw [hpres 0 (by decide) (by decide) (by decide) (by decide), h0]
        have h9t : t.regs (uReg 9) = mx := by rw [hpres 9 (by decide) (by decide) (by decide) (by decide), h9]
        have h10t : t.regs (uReg 10) = my := by rw [hpres 10 (by decide) (by decide) (by decide) (by decide), h10]
        have hux_le : xs.getD (6 + 2 * j) 0 ≤ 2 * budget + 1 := hall (2 * j) (by omega)
        have huy_le : xs.getD (6 + 2 * j + 1) 0 ≤ 2 * budget + 1 := by
          have := hall (2 * j + 1) (by omega); simpa only [Nat.add_assoc] using this
        have hrx : memRead t.mem (6 + 2 * j) = xs.getD (6 + 2 * j) 0 := by rw [hm_t]; exact hmem (6 + 2 * j) (by omega)
        have hry : memRead t.mem (7 + 2 * j) = xs.getD (6 + 2 * j + 1) 0 := by
          have h7 : 7 + 2 * j = 6 + 2 * j + 1 := by omega
          rw [h7, hm_t]; exact hmem (6 + 2 * j + 1) (by omega)
        obtain ⟨a1, hbda1, hma1, _, hoa1, hra1, haga1, hexa1⟩ :=
          rAssign_execV (dst := 13) (e := .load (.add (.const 6) (.mul (.const 2) (.reg 11)))) hbd_t
            (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, RTerm.eval, h11t, hrx, max_le_iff]; omega)
        have ha1_13 : a1.regs (uReg 13) = xs.getD (6 + 2 * j) 0 := by simpa only [RTerm.eval, h11t, hrx] using hra1
        have ha1_0 : a1.regs (uReg 0) = budget := by rw [haga1 0 (by decide), h0t]
        obtain ⟨a2, hbda2, hma2, _, hoa2, hra2, haga2, hexa2⟩ :=
          rZShift_execV (rIn := 13) (rOut := 14) hbda1 (by rw [ha1_0, ha1_13]; omega)
        have ha2_14 : a2.regs (uReg 14) = zShift budget (xs.getD (6 + 2 * j) 0) := by rw [hra2, ha1_0, ha1_13]
        have ha2_9 : a2.regs (uReg 9) = mx := by rw [haga2 9 (by decide), haga1 9 (by decide), h9t]
        have hzx_le : zShift budget (xs.getD (6 + 2 * j) 0) ≤ 2 * budget := zShift_le budget _ hux_le
        obtain ⟨a3, hbda3, hma3, _, hoa3, haga3, hexa3⟩ :=
          rWriteUnary_execV (e := .sub (.reg 14) (.reg 9)) hbda2 (by omega) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ha2_14, ha2_9, max_le_iff]; have := hbda2.1 (uReg 9); omega)
        have ha3_mem : a3.mem = t.mem := hma3.trans (hma2.trans hma1)
        have ha3_11 : a3.regs (uReg 11) = j := by rw [haga3 (uReg 11) (by decide), haga2 11 (by decide), haga1 11 (by decide), h11t]
        obtain ⟨b1, hbdb1, hmb1, _, hob1, hrb1, hagb1, hexb1⟩ :=
          rAssign_execV (dst := 13) (e := .load (.add (.const 7) (.mul (.const 2) (.reg 11)))) hbda3
            (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, RTerm.eval, ha3_11, ha3_mem, hry, max_le_iff]; omega)
        have hb1_13 : b1.regs (uReg 13) = xs.getD (6 + 2 * j + 1) 0 := by simpa only [RTerm.eval, ha3_11, ha3_mem, hry] using hrb1
        have hb1_0 : b1.regs (uReg 0) = budget := by rw [hagb1 0 (by decide), haga3 (uReg 0) (by decide), haga2 0 (by decide), ha1_0]
        obtain ⟨b2, hbdb2, hmb2, _, hob2, hrb2, hagb2, hexb2⟩ :=
          rZShift_execV (rIn := 13) (rOut := 14) hbdb1 (by rw [hb1_0, hb1_13]; omega)
        have hb2_14 : b2.regs (uReg 14) = zShift budget (xs.getD (6 + 2 * j + 1) 0) := by rw [hrb2, hb1_0, hb1_13]
        have hb2_10 : b2.regs (uReg 10) = my := by
          rw [hagb2 10 (by decide), hagb1 10 (by decide), haga3 (uReg 10) (by decide), haga2 10 (by decide), haga1 10 (by decide), h10t]
        have hzy_le : zShift budget (xs.getD (6 + 2 * j + 1) 0) ≤ 2 * budget := zShift_le budget _ huy_le
        obtain ⟨b3, hbdb3, hmb3, _, hob3, hagb3, hexb3⟩ :=
          rWriteUnary_execV (e := .sub (.reg 14) (.reg 10)) hbdb2 (by omega) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hb2_14, hb2_10, max_le_iff]; have := hbdb2.1 (uReg 10); omega)
        have hpres_b3 : ∀ r : UReg, r ≠ 13 → r ≠ 14 → b3.regs (uReg r) = t.regs (uReg r) := fun r h13 h14 => by
          rw [hagb3 (uReg r) r.isLt, hagb2 r h14, hagb1 r h13, haga3 (uReg r) r.isLt, haga2 r h14, haga1 r h13]
        refine ⟨b3, hbdb3, hpres_b3 11 (by decide) (by decide) ▸ h11t,
          hpres_b3 12 (by decide) (by decide) ▸ h12t,
          (hexa1.seq (hexa2.seq (hexa3.seq (hexb1.seq (hexb2.seq hexb3))))).mono (by
            have h1 : RTerm.eval a2.regs a2.mem (.sub (.reg 14) (.reg 9)) ≤ 2 * budget := by
              simp only [RTerm.eval, ha2_14, ha2_9]; omega
            have h2 : RTerm.eval b2.regs b2.mem (.sub (.reg 14) (.reg 10)) ≤ 2 * budget := by
              simp only [RTerm.eval, hb2_14, hb2_10]; omega
            simp only [RTerm.steps]; omega) le_rfl le_rfl,
          fun tN hmN _ hoN hiN hagN =>
            ⟨hmN.trans (hmb3.trans (hmb2.trans (hmb1.trans (ha3_mem.trans hm_t)))),
             hiN, by rw [hagN 12 (by decide), hpres_b3 12 (by decide) (by decide), h12t],
             fun r hr11 hr12 hr13 hr14 => by
               rw [hagN r hr11, hpres_b3 r hr13 hr14]; exact hpres r hr11 hr12 hr13 hr14,
             by rw [hoN, hob3, hob2, hob1, hoa3, hoa2, hoa1, hot]
                simp [RTerm.eval, ha2_14, ha2_9, hb2_14, hb2_10, List.range_succ, List.flatMap_append, List.append_assoc]⟩⟩)
  rcases hinv' with ⟨hm', _, _, hpres', hout'⟩
  exact ⟨s', hbd', hm', hpres', hout', hex'.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩

private lemma stage3Inner2_execV {xs : List ℕ} {budget aSignN aNum bSignN bNum denom nPts V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (hV : 3 * budget + 2 * nPts + 20 ≤ V)
    (hlen : xs.length = 6 + 2 * nPts)
    (ha : aNum ≤ budget) (hb : bNum ≤ budget) (hd : denom ≤ budget) (hn : nPts ≤ budget)
    (hmem : ∀ j < xs.length, memRead s.mem j = xs.getD j 0)
    (hall : ∀ j < 2 * nPts, xs.getD (6 + j) 0 ≤ 2 * budget + 1)
    (h0 : s.regs (uReg 0) = budget) (h3 : s.regs (uReg 3) = aSignN) (h4 : s.regs (uReg 4) = aNum)
    (h5 : s.regs (uReg 5) = bSignN) (h6 : s.regs (uReg 6) = bNum) (h7 : s.regs (uReg 7) = denom)
    (h8 : s.regs (uReg 8) = nPts) (hout : s.out = []) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.out =
        (let mx := ((List.range nPts).map fun j => zShift budget (xs.getD (6 + 2 * j) 0)).foldl min budget
         let my := ((List.range nPts).map fun j => zShift budget (xs.getD (6 + 2 * j + 1) 0)).foldl min budget
         encodeRawTriInstance ⟨(List.range nPts).map fun j =>
           (zShift budget (xs.getD (6 + 2 * j) 0) - mx, zShift budget (xs.getD (6 + 2 * j + 1) 0) - my),
           decide (aSignN ≠ 0), aNum, decide (bSignN ≠ 0), bNum, denom⟩) ∧
      ExecV stage3Inner2 s s' (12 * budget ^ 2 + 160 * budget + 60) V M := by
  obtain ⟨s1, hbd1, hm1, _, ho1, hr1, hag1, hex1⟩ :=
    rAssign_execV (dst := 9) (e := .reg 0) hs (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, h0]; omega)
  obtain ⟨s2, hbd2, hm2, _, ho2, hr2, hag2, hex2⟩ :=
    rAssign_execV (dst := 10) (e := .reg 0) hbd1 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, hag1 0 (by decide), h0]; omega)
  have hs2_mem : ∀ j < xs.length, memRead s2.mem j = xs.getD j 0 := fun j hj => by rw [hm2, hm1]; exact hmem j hj
  have hs2_0 : s2.regs (uReg 0) = budget := by rw [hag2 0 (by decide), hag1 0 (by decide), h0]
  have hs2_8 : s2.regs (uReg 8) = nPts := by rw [hag2 8 (by decide), hag1 8 (by decide), h8]
  have hs2_9 : s2.regs (uReg 9) = budget := by rw [hag2 9 (by decide), hr1]; exact h0
  have hs2_10 : s2.regs (uReg 10) = budget := by rw [hr2]; exact (hag1 0 (by decide)).trans h0
  obtain ⟨s3, hbd3, hm3, ho3, hpres3, h3_9, h3_10, hex3⟩ :=
    stage3Loop2_execV hbd2 hV hlen hs2_mem hall hs2_0 hs2_8 hs2_9 hs2_10 (ho2.trans (ho1.trans hout))
  set mx := ((List.range nPts).map fun k => zShift budget (xs.getD (6 + 2 * k) 0)).foldl min budget
  set my := ((List.range nPts).map fun k => zShift budget (xs.getD (6 + 2 * k + 1) 0)).foldl min budget
  have h3_8 : s3.regs (uReg 8) = nPts := by rw [hpres3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2_8]
  obtain ⟨s4, hbd4, hm4, _, ho4, hag4, hex4⟩ :=
    rWriteUnary_execV (e := .reg 8) hbd3 (by omega) (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, h3_8]; omega)
  have hs4_mem : ∀ j < xs.length, memRead s4.mem j = xs.getD j 0 := fun j hj => by rw [hm4, hm3]; exact hs2_mem j hj
  obtain ⟨s5, hbd5, _, hpres5, h5_out, hex5⟩ :=
    stage3Loop3_execV hbd4 hV hlen hs4_mem hall
      (by rw [hag4 (uReg 0) (by decide), hpres3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2_0])
      (by rw [hag4 (uReg 8) (by decide), h3_8])
      (by rw [hag4 (uReg 9) (by decide), h3_9])
      (by rw [hag4 (uReg 10) (by decide), h3_10])
      (by simpa [ho3, RTerm.eval, h3_8] using ho4)
  have h5_reg : ∀ r : UReg, r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → s5.regs (uReg r) = s.regs (uReg r) :=
    fun r h9' h10' h11' h12' h13' h14' => by
      rw [hpres5 r h11' h12' h13' h14', hag4 (uReg r) r.isLt, hpres3 r h9' h10' h11' h12' h13' h14', hag2 r h10', hag1 r h9']
  obtain ⟨s6, hbd6, _, _, ho6, hag6, hex6⟩ := rWriteBit_execV (e := .reg 3) hbd5 (by simp [RTerm.depth]) (by simp only [RTerm.maxVal]; exact hbd5.1 _)
  obtain ⟨s7, hbd7, _, _, ho7, hag7, hex7⟩ := rWriteUnary_execV (e := .reg 4) hbd6 (by omega) (by simp [RTerm.depth]) (by simp only [RTerm.maxVal]; exact hbd6.1 _)
  obtain ⟨s8, hbd8, _, _, ho8, hag8, hex8⟩ := rWriteBit_execV (e := .reg 5) hbd7 (by simp [RTerm.depth]) (by simp only [RTerm.maxVal]; exact hbd7.1 _)
  obtain ⟨s9, hbd9, _, _, ho9, hag9, hex9⟩ := rWriteUnary_execV (e := .reg 6) hbd8 (by omega) (by simp [RTerm.depth]) (by simp only [RTerm.maxVal]; exact hbd8.1 _)
  obtain ⟨s10, hbd10, _, _, ho10, _, hex10⟩ := rWriteUnary_execV (e := .reg 7) hbd9 (by omega) (by simp [RTerm.depth]) (by simp only [RTerm.maxVal]; exact hbd9.1 _)
  have h5_3 : s5.regs (uReg 3) = aSignN := by rw [h5_reg 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h3]
  have h6_4 : s6.regs (uReg 4) = aNum := by rw [hag6 (uReg 4) (by decide), h5_reg 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h4]
  have h7_5 : s7.regs (uReg 5) = bSignN := by rw [hag7 (uReg 5) (by decide), hag6 (uReg 5) (by decide), h5_reg 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h5]
  have h8_6 : s8.regs (uReg 6) = bNum := by rw [hag8 (uReg 6) (by decide), hag7 (uReg 6) (by decide), hag6 (uReg 6) (by decide), h5_reg 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h6]
  have h9_7 : s9.regs (uReg 7) = denom := by rw [hag9 (uReg 7) (by decide), hag8 (uReg 7) (by decide), hag7 (uReg 7) (by decide), hag6 (uReg 7) (by decide), h5_reg 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h7]
  refine ⟨s10, hbd10, ?_, ?_⟩
  · rw [ho10, ho9, ho8, ho7, ho6, h5_out]
    simp [encodeRawTriInstance, RTerm.eval, h5_3, h6_4, h7_5, h8_6, h9_7, List.flatMap_map, List.append_assoc]
  · refine (hex1.seq (hex2.seq (hex3.seq (hex4.seq (hex5.seq (hex6.seq (hex7.seq (hex8.seq (hex9.seq hex10))))))))).mono ?_ le_rfl le_rfl
    have he4 : RTerm.eval s3.regs s3.mem (.reg 8) = nPts := h3_8
    have he7 : RTerm.eval s6.regs s6.mem (.reg 4) = aNum := h6_4
    have he9 : RTerm.eval s8.regs s8.mem (.reg 6) = bNum := h8_6
    have he10 : RTerm.eval s9.regs s9.mem (.reg 7) = denom := h9_7
    rw [he4, he7, he9, he10]
    simp only [RTerm.steps]
    have hmul : nPts * (12 * budget + 64) ≤ budget * (12 * budget + 64) := Nat.mul_le_mul_right _ hn
    nlinarith only [hmul, ha, hb, hd, hn]

def stage3LoadHeader : RAMProg 32 :=
  rSeq [
    rAssign 3 (.load (.const 0)),
    rAssign 4 (.load (.const 1)),
    rAssign 5 (.load (.const 2)),
    rAssign 6 (.load (.const 3)),
    rAssign 7 (.load (.const 4)),
    rAssign 8 (.load (.const 5)),
    rAssign 2 (.eq (.reg 1) (.add (.const 6) (.mul (.const 2) (.reg 8)))),
    rAssign 2 (.mul (.reg 2) (.lt (.reg 4) (.add (.reg 0) (.const 1)))),
    rAssign 2 (.mul (.reg 2) (.lt (.reg 6) (.add (.reg 0) (.const 1)))),
    rAssign 2 (.mul (.reg 2) (.lt (.reg 7) (.add (.reg 0) (.const 1)))),
    rAssign 2 (.mul (.reg 2) (.lt (.reg 8) (.add (.reg 0) (.const 1))))
  ]

private lemma stage3LoadHeader_execV {xs : List ℕ} {budget L V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (h6 : 6 ≤ xs.length)
    (hV : 2 ^ (L + 1) + 10 * L + 100 ≤ V)
    (hbud : budget ≤ L) (hxs_L : xs.length ≤ L)
    (hxs_lt : ∀ j < xs.length, xs.getD j 0 < 2 ^ (L / 2))
    (hmem : ∀ j < xs.length, memRead s.mem j = xs.getD j 0)
    (h0 : s.regs (uReg 0) = budget) (h1 : s.regs (uReg 1) = xs.length) (hout : s.out = []) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.out = [] ∧
      s'.regs (uReg 0) = budget ∧
      s'.regs (uReg 3) = xs.getD 0 0 ∧ s'.regs (uReg 4) = xs.getD 1 0 ∧
      s'.regs (uReg 5) = xs.getD 2 0 ∧ s'.regs (uReg 6) = xs.getD 3 0 ∧
      s'.regs (uReg 7) = xs.getD 4 0 ∧ s'.regs (uReg 8) = xs.getD 5 0 ∧
      s'.regs (uReg 2) =
        (if (xs.length = 6 + 2 * xs.getD 5 0 ∧ xs.getD 1 0 ≤ budget ∧ xs.getD 3 0 ≤ budget ∧
             xs.getD 4 0 ≤ budget ∧ xs.getD 5 0 ≤ budget) then 1 else 0) ∧
      ExecV stage3LoadHeader s s' 50 V M := by
  have hpow_half : 2 ^ (L / 2) ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul1 : ∀ a b : ℕ, a ≤ 1 → b ≤ 1 → a * b ≤ 1 := fun a b ha hb => by nlinarith
  have hlt1 : ∀ a b : ℕ, (if a < b then 1 else 0) ≤ 1 := fun _ _ => by split_ifs <;> omega
  obtain ⟨s2, hbd2, hm2, _, ho2, hr2_3, hag2, hex2⟩ := rAssign_execV (dst := 3) (e := .load (.const 0)) hs
    (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, RTerm.eval, hmem 0 (by omega), max_le_iff]; have := hxs_lt 0 (by omega); omega)
  obtain ⟨s3, hbd3, hm3, _, ho3, hr3_4, hag3, hex3⟩ := rAssign_execV (dst := 4) (e := .load (.const 1)) hbd2
    (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, RTerm.eval, hm2, hmem 1 (by omega), max_le_iff]; have := hxs_lt 1 (by omega); omega)
  obtain ⟨s4, hbd4, hm4, _, ho4, hr4_5, hag4, hex4⟩ := rAssign_execV (dst := 5) (e := .load (.const 2)) hbd3
    (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, RTerm.eval, hm3, hm2, hmem 2 (by omega), max_le_iff]; have := hxs_lt 2 (by omega); omega)
  obtain ⟨s5, hbd5, hm5, _, ho5, hr5_6, hag5, hex5⟩ := rAssign_execV (dst := 6) (e := .load (.const 3)) hbd4
    (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, RTerm.eval, hm4, hm3, hm2, hmem 3 (by omega), max_le_iff]; have := hxs_lt 3 (by omega); omega)
  obtain ⟨s6, hbd6, hm6, _, ho6, hr6_7, hag6, hex6⟩ := rAssign_execV (dst := 7) (e := .load (.const 4)) hbd5
    (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, RTerm.eval, hm5, hm4, hm3, hm2, hmem 4 (by omega), max_le_iff]; have := hxs_lt 4 (by omega); omega)
  obtain ⟨s7, hbd7, hm7, _, ho7, hr7_8, hag7, hex7⟩ := rAssign_execV (dst := 8) (e := .load (.const 5)) hbd6
    (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, RTerm.eval, hm6, hm5, hm4, hm3, hm2, hmem 5 (by omega), max_le_iff]; have := hxs_lt 5 (by omega); omega)
  set aSignN := xs.getD 0 0; set aNum := xs.getD 1 0; set bSignN := xs.getD 2 0
  set bNum := xs.getD 3 0; set denom := xs.getD 4 0; set nPts := xs.getD 5 0
  have hs7_mem : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2))))
  have hs7_out : s7.out = [] := ho7.trans (ho6.trans (ho5.trans (ho4.trans (ho3.trans (ho2.trans hout)))))
  have hs7_0 : s7.regs (uReg 0) = budget := by rw [hag7 0 (by decide), hag6 0 (by decide), hag5 0 (by decide), hag4 0 (by decide), hag3 0 (by decide), hag2 0 (by decide), h0]
  have hs7_1 : s7.regs (uReg 1) = xs.length := by rw [hag7 1 (by decide), hag6 1 (by decide), hag5 1 (by decide), hag4 1 (by decide), hag3 1 (by decide), hag2 1 (by decide), h1]
  have hs7_3 : s7.regs (uReg 3) = aSignN := by rw [hag7 3 (by decide), hag6 3 (by decide), hag5 3 (by decide), hag4 3 (by decide), hag3 3 (by decide), hr2_3]; exact hmem 0 (by omega)
  have hs7_4 : s7.regs (uReg 4) = aNum := by rw [hag7 4 (by decide), hag6 4 (by decide), hag5 4 (by decide), hag4 4 (by decide), hr3_4]; simp only [RTerm.eval, hm2, hmem 1 (by omega), aNum]
  have hs7_5 : s7.regs (uReg 5) = bSignN := by rw [hag7 5 (by decide), hag6 5 (by decide), hag5 5 (by decide), hr4_5]; simp only [RTerm.eval, hm3, hm2, hmem 2 (by omega), bSignN]
  have hs7_6 : s7.regs (uReg 6) = bNum := by rw [hag7 6 (by decide), hag6 6 (by decide), hr5_6]; simp only [RTerm.eval, hm4, hm3, hm2, hmem 3 (by omega), bNum]
  have hs7_7 : s7.regs (uReg 7) = denom := by rw [hag7 7 (by decide), hr6_7]; simp only [RTerm.eval, hm5, hm4, hm3, hm2, hmem 4 (by omega), denom]
  have hs7_8 : s7.regs (uReg 8) = nPts := by rw [hr7_8]; simp only [RTerm.eval, hm6, hm5, hm4, hm3, hm2, hmem 5 (by omega), nPts]
  have hnPts_lt : nPts < 2 ^ (L / 2) := hxs_lt 5 (by omega)
  have haNum_lt : aNum < 2 ^ (L / 2) := hxs_lt 1 (by omega)
  have hbNum_lt : bNum < 2 ^ (L / 2) := hxs_lt 3 (by omega)
  have hdenom_lt : denom < 2 ^ (L / 2) := hxs_lt 4 (by omega)
  have hpow2 : 2 * 2 ^ (L / 2) ≤ 2 ^ (L + 1) := by
    have : 2 * 2 ^ (L / 2) = 2 ^ (L / 2 + 1) := by ring
    rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨s8, hbd8, hm8, _, ho8, hr8_2, hag8, hex8⟩ :=
    rAssign_execV (dst := 2) (e := .eq (.reg 1) (.add (.const 6) (.mul (.const 2) (.reg 8)))) hbd7
      (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, RTerm.eval, hs7_1, hs7_8, max_le_iff]; split_ifs <;> omega)
  have h8_2 : s8.regs (uReg 2) ≤ 1 := by
    rw [hr8_2]; simp only [RTerm.eval]
    have heq1 : ∀ a b : ℕ, (if a = b then 1 else 0) ≤ 1 := fun _ _ => by split_ifs <;> omega
    exact heq1 _ _
  obtain ⟨s9, hbd9, hm9, _, ho9, hr9_2, hag9, hex9⟩ :=
    rAssign_execV (dst := 2) (e := .mul (.reg 2) (.lt (.reg 4) (.add (.reg 0) (.const 1)))) hbd8
      (by simp [RTerm.depth]) (by
        have h8_0 : s8.regs (uReg 0) = budget := by rw [hag8 0 (by decide), hs7_0]
        have h8_4 : s8.regs (uReg 4) = aNum := by rw [hag8 4 (by decide), hs7_4]
        have hp : s8.regs (uReg 2) * (if aNum < budget + 1 then 1 else 0) ≤ 1 := hmul1 _ _ h8_2 (by split_ifs <;> omega)
        simp only [RTerm.maxVal, RTerm.eval, h8_0, h8_4, max_le_iff]; split_ifs at hp ⊢ <;> omega)
  have h9_2 : s9.regs (uReg 2) ≤ 1 := by rw [hr9_2]; simp only [RTerm.eval]; exact hmul1 _ _ h8_2 (hlt1 _ _)
  obtain ⟨s10, hbd10, hm10, _, ho10, hr10_2, hag10, hex10⟩ :=
    rAssign_execV (dst := 2) (e := .mul (.reg 2) (.lt (.reg 6) (.add (.reg 0) (.const 1)))) hbd9
      (by simp [RTerm.depth]) (by
        have h9_0 : s9.regs (uReg 0) = budget := by rw [hag9 0 (by decide), hag8 0 (by decide), hs7_0]
        have h9_6 : s9.regs (uReg 6) = bNum := by rw [hag9 6 (by decide), hag8 6 (by decide), hs7_6]
        have hp : s9.regs (uReg 2) * (if bNum < budget + 1 then 1 else 0) ≤ 1 := hmul1 _ _ h9_2 (hlt1 _ _)
        simp only [RTerm.maxVal, RTerm.eval, h9_0, h9_6, max_le_iff]; split_ifs at hp ⊢ <;> omega)
  have h10_2 : s10.regs (uReg 2) ≤ 1 := by rw [hr10_2]; simp only [RTerm.eval]; exact hmul1 _ _ h9_2 (hlt1 _ _)
  obtain ⟨s11, hbd11, hm11, _, ho11, hr11_2, hag11, hex11⟩ :=
    rAssign_execV (dst := 2) (e := .mul (.reg 2) (.lt (.reg 7) (.add (.reg 0) (.const 1)))) hbd10
      (by simp [RTerm.depth]) (by
        have h10_0 : s10.regs (uReg 0) = budget := by rw [hag10 0 (by decide), hag9 0 (by decide), hag8 0 (by decide), hs7_0]
        have h10_7 : s10.regs (uReg 7) = denom := by rw [hag10 7 (by decide), hag9 7 (by decide), hag8 7 (by decide), hs7_7]
        have hp : s10.regs (uReg 2) * (if denom < budget + 1 then 1 else 0) ≤ 1 := hmul1 _ _ h10_2 (by split_ifs <;> omega)
        simp only [RTerm.maxVal, RTerm.eval, h10_0, h10_7, max_le_iff]; split_ifs at hp ⊢ <;> omega)
  have h11_2 : s11.regs (uReg 2) ≤ 1 := by rw [hr11_2]; simp only [RTerm.eval]; exact hmul1 _ _ h10_2 (hlt1 _ _)
  obtain ⟨s12, hbd12, hm12, _, ho12, hr12_2, hag12, hex12⟩ :=
    rAssign_execV (dst := 2) (e := .mul (.reg 2) (.lt (.reg 8) (.add (.reg 0) (.const 1)))) hbd11
      (by simp [RTerm.depth]) (by
        have h11_0 : s11.regs (uReg 0) = budget := by rw [hag11 0 (by decide), hag10 0 (by decide), hag9 0 (by decide), hag8 0 (by decide), hs7_0]
        have h11_8 : s11.regs (uReg 8) = nPts := by rw [hag11 8 (by decide), hag10 8 (by decide), hag9 8 (by decide), hag8 8 (by decide), hs7_8]
        have hp : s11.regs (uReg 2) * (if nPts < budget + 1 then 1 else 0) ≤ 1 := hmul1 _ _ h11_2 (by split_ifs <;> omega)
        simp only [RTerm.maxVal, RTerm.eval, h11_0, h11_8, max_le_iff]; split_ifs at hp ⊢ <;> omega)
  have hs12_reg : ∀ r : UReg, r ≠ 2 → s12.regs (uReg r) = s7.regs (uReg r) := fun r hr => by
    rw [hag12 r hr, hag11 r hr, hag10 r hr, hag9 r hr, hag8 r hr]
  have hhdr_ok : s12.regs (uReg 2) = if (xs.length = 6 + 2 * nPts ∧ aNum ≤ budget ∧ bNum ≤ budget ∧ denom ≤ budget ∧ nPts ≤ budget) then 1 else 0 := by
    have h8 : s8.regs (uReg 2) = if xs.length = 6 + 2 * nPts then 1 else 0 := by simpa only [RTerm.eval, hs7_1, hs7_8] using hr8_2
    have h9 : s9.regs (uReg 2) = s8.regs (uReg 2) * (if aNum < budget + 1 then 1 else 0) := by
      simpa only [RTerm.eval, hag8 0 (by decide), hag8 4 (by decide), hs7_0, hs7_4] using hr9_2
    have h10 : s10.regs (uReg 2) = s9.regs (uReg 2) * (if bNum < budget + 1 then 1 else 0) := by
      simpa only [RTerm.eval, hag9 0 (by decide), hag9 6 (by decide), hag8 0 (by decide), hag8 6 (by decide), hs7_0, hs7_6] using hr10_2
    have h11 : s11.regs (uReg 2) = s10.regs (uReg 2) * (if denom < budget + 1 then 1 else 0) := by
      simpa only [RTerm.eval, hag10 0 (by decide), hag10 7 (by decide), hag9 0 (by decide), hag9 7 (by decide), hag8 0 (by decide), hag8 7 (by decide), hs7_0, hs7_7] using hr11_2
    have h12 : s12.regs (uReg 2) = s11.regs (uReg 2) * (if nPts < budget + 1 then 1 else 0) := by
      simpa only [RTerm.eval, hag11 0 (by decide), hag11 8 (by decide), hag10 0 (by decide), hag10 8 (by decide), hag9 0 (by decide), hag9 8 (by decide), hag8 0 (by decide), hag8 8 (by decide), hs7_0, hs7_8] using hr12_2
    rw [h12, h11, h10, h9, h8]
    by_cases c1 : xs.length = 6 + 2 * nPts <;> by_cases c2 : aNum ≤ budget <;> by_cases c3 : bNum ≤ budget <;>
      by_cases c4 : denom ≤ budget <;> by_cases c5 : nPts ≤ budget <;>
      simp [c1, c2, c3, c4, c5]
  refine ⟨s12, hbd12, hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans hs7_mem)))),
    ho12.trans (ho11.trans (ho10.trans (ho9.trans (ho8.trans hs7_out)))),
    (hs12_reg 0 (by decide)).trans hs7_0, (hs12_reg 3 (by decide)).trans hs7_3,
    (hs12_reg 4 (by decide)).trans hs7_4, (hs12_reg 5 (by decide)).trans hs7_5,
    (hs12_reg 6 (by decide)).trans hs7_6, (hs12_reg 7 (by decide)).trans hs7_7,
    (hs12_reg 8 (by decide)).trans hs7_8, hhdr_ok,
    (hex2.seq (hex3.seq (hex4.seq (hex5.seq (hex6.seq (hex7.seq (hex8.seq (hex9.seq (hex10.seq (hex11.seq hex12)))))))))).mono
      (by simp [RTerm.steps]) le_rfl le_rfl⟩

def stage3BodyV2 : RAMProg 32 :=
  rIfNz (.lt (.const 5) (.reg 1)) (rSeq [stage3LoadHeader, .ifNz (uReg 2) stage3Inner1 .skip]) .skip

/-- **Stage R3 Polynomial-Time Computability (`routingStage3Fn_polyTimeComputable`)**:
    Shifts zigzag-encoded `List Point` to `shiftPointsToNat` and emits exact unary
    `encodeRawTriInstance` in polynomial time! -/
theorem routingStage3Fn_polyTimeComputable : PolyTimeComputable routingStage3Fn := by
  let pSteps : Polynomial ℕ := Polynomial.C 40 * Polynomial.X ^ 2 + Polynomial.C 250 * Polynomial.X + Polynomial.C 300
  let pBits : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 20
  let pMem : Polynomial ℕ := Polynomial.X + Polynomial.C 10
  let valBound : ℕ → ℕ := fun L => 2 ^ (2 * L + 20) - 1
  refine rBudgetRawStage_polyTimeComputable 0 stage3Spec stage3BodyV2 pSteps pBits pMem valBound
    (fun L => by
      have h1 : 2 ^ (L + 1) ≤ 2 ^ (2 * L + 18) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : L < 2 ^ L := Nat.lt_two_pow_self
      have h3 : 2 ^ L ≤ 2 ^ (2 * L + 18) := Nat.pow_le_pow_right (by decide) (by omega)
      have h4 : 2 ^ (2 * L + 20) = 4 * 2 ^ (2 * L + 18) := by ring
      have h5 : 2 ^ 10 ≤ 2 ^ (2 * L + 18) := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp only [valBound]; omega)
    (fun L => by simp [pMem])
    (fun L v hv => by
      simpa [pBits, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using
        bitsOfNat_length_le_of_le_pow hv)
    (fun L budget xs st hbud_L hxs_L hxs_lt hr0 hr1 hr2 hout hmem hbd => ?_)
  have hV_big : 2 ^ (L + 1) + 10 * L + 100 ≤ valBound L := by
    have h1 : 2 ^ (L + 1) ≤ 2 ^ (2 * L + 18) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : L < 2 ^ L := Nat.lt_two_pow_self
    have h3 : 10 * 2 ^ L ≤ 2 ^ (2 * L + 18) := by
      have h10 : 10 ≤ 2 ^ 18 := by decide
      have hmul : 10 * 2 ^ L ≤ 2 ^ 18 * 2 ^ L := Nat.mul_le_mul_right _ h10
      have hpow : 2 ^ 18 * 2 ^ L ≤ 2 ^ (2 * L + 18) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h4 : 2 ^ (2 * L + 20) = 4 * 2 ^ (2 * L + 18) := by ring
    have h5 : 2 ^ 10 ≤ 2 ^ (2 * L + 18) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [valBound]; omega
  have hmem_getD : ∀ j < xs.length, memRead st.mem j = xs.getD j 0 := fun j hj => by
    have h1 := hmem j hj; simp only [Nat.zero_add] at h1
    rw [h1, List.getD_eq_getElem _ _ hj]
  have hmem_le_half : ∀ j < xs.length, xs.getD j 0 < 2 ^ (L / 2) := fun j hj => by
    rw [List.getD_eq_getElem _ _ hj]; exact hxs_lt _ (List.getElem_mem hj)
  have hpow_pos : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ 2 (by decide)
  have hps_eval : pSteps.eval L = 40 * L ^ 2 + 250 * L + 300 := by
    simp [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [hps_eval]
  unfold stage3BodyV2 stage3Spec
  obtain ⟨s', hbd', hout', hex'⟩ :=
    rIfNz_execV (cond := .lt (.const 5) (.reg 1))
      (thn := rSeq [stage3LoadHeader, .ifNz (uReg 2) stage3Inner1 .skip]) (els := .skip)
      (K := 40 * L ^ 2 + 250 * L + 290)
      (P := fun q => q.out = (if 6 ≤ xs.length then
        let aSignN := xs.getD 0 0; let aNum := xs.getD 1 0; let bSignN := xs.getD 2 0
        let bNum := xs.getD 3 0; let denom := xs.getD 4 0; let nPts := xs.getD 5 0
        if xs.length = 6 + 2 * nPts ∧ aNum ≤ budget ∧ bNum ≤ budget ∧ denom ≤ budget ∧ nPts ≤ budget ∧
            (List.range (2 * nPts)).all (fun j => decide (xs.getD (6 + j) 0 ≤ 2 * budget + 1)) then
          let shX := (List.range nPts).map fun j => zShift budget (xs.getD (6 + 2 * j) 0)
          let shY := (List.range nPts).map fun j => zShift budget (xs.getD (6 + 2 * j + 1) 0)
          let mx := shX.foldl min budget; let my := shY.foldl min budget
          let sites := (List.range nPts).map fun j =>
            (zShift budget (xs.getD (6 + 2 * j) 0) - mx, zShift budget (xs.getD (6 + 2 * j + 1) 0) - my)
          encodeRawTriInstance ⟨sites, decide (aSignN ≠ 0), aNum, decide (bSignN ≠ 0), bNum, denom⟩
        else [] else []))
      hbd (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, RTerm.eval, hr1, max_le_iff]; split_ifs <;> omega)
      (fun hc s1 hbd1 hm1 _ ho1 hag1 => by
        have h6 : 6 ≤ xs.length := by simp only [RTerm.eval, hr1] at hc; split_ifs at hc with hlt'; omega; exact absurd rfl hc
        simp only [h6, ↓reduceIte]
        obtain ⟨s12, hbd12, hm12, ho12, h12_0, h12_3, h12_4, h12_5, h12_6, h12_7, h12_8, h12_2, hex_hdr⟩ :=
          stage3LoadHeader_execV hbd1 h6 hV_big hbud_L hxs_L hmem_le_half
            (fun j hj => by rw [hm1]; exact hmem_getD j hj)
            (by rw [hag1 (uReg 0) (by decide), hr0])
            (by rw [hag1 (uReg 1) (by decide), hr1])
            (ho1.trans hout)
        have hs12_mem : ∀ j < xs.length, memRead s12.mem j = xs.getD j 0 := fun j hj => by
          rw [hm12, hm1]; exact hmem_getD j hj
        set aSignN := xs.getD 0 0; set aNum := xs.getD 1 0; set bSignN := xs.getD 2 0
        set bNum := xs.getD 3 0; set denom := xs.getD 4 0; set nPts := xs.getD 5 0
        by_cases hhdr : xs.length = 6 + 2 * nPts ∧ aNum ≤ budget ∧ bNum ≤ budget ∧ denom ≤ budget ∧ nPts ≤ budget
        · rcases hhdr with ⟨hlen_eq, ha_le, hb_le, hd_le, hn_le⟩
          have h12_ok : s12.regs (uReg 2) = 1 := by rw [h12_2, if_pos ⟨hlen_eq, ha_le, hb_le, hd_le, hn_le⟩]
          obtain ⟨s13, hbd13, hm13, ho13, hpres13, h13_2, hex_l1⟩ :=
            stage3Loop1_execV hbd12 (by omega) hlen_eq hs12_mem h12_0 h12_ok h12_8 ho12
          by_cases hall : (List.range (2 * nPts)).all (fun k => decide (xs.getD (6 + k) 0 ≤ 2 * budget + 1)) = true
          · rw [if_pos ⟨hlen_eq, ha_le, hb_le, hd_le, hn_le, hall⟩]
            have hall_pt : ∀ j < 2 * nPts, xs.getD (6 + j) 0 ≤ 2 * budget + 1 := fun j hj => by
              have := (List.all_eq_true.mp hall) j (List.mem_range.mpr hj); simpa using this
            have h13_ok : s13.regs (uReg 2) = 1 := by rw [h13_2, hall]; rfl
            obtain ⟨sEnd, hbdEnd, houtEnd, hexInner2⟩ :=
              stage3Inner2_execV hbd13 (by omega) hlen_eq ha_le hb_le hd_le hn_le
                (fun j hj => by rw [hm13]; exact hs12_mem j hj) hall_pt
                (by rw [hpres13 0 (by decide) (by decide) (by decide) (by decide), h12_0])
                (by rw [hpres13 3 (by decide) (by decide) (by decide) (by decide), h12_3])
                (by rw [hpres13 4 (by decide) (by decide) (by decide) (by decide), h12_4])
                (by rw [hpres13 5 (by decide) (by decide) (by decide) (by decide), h12_5])
                (by rw [hpres13 6 (by decide) (by decide) (by decide) (by decide), h12_6])
                (by rw [hpres13 7 (by decide) (by decide) (by decide) (by decide), h12_7])
                (by rw [hpres13 8 (by decide) (by decide) (by decide) (by decide), h12_8])
                ho13
            have hif2 : ExecV (.ifNz (uReg 2) stage3Inner2 .skip) s13 sEnd (12 * budget ^ 2 + 160 * budget + 61) (valBound L) (pMem.eval L) :=
              fun B hB => by obtain ⟨k, hk, hx⟩ := hexInner2 B hB; exact ⟨k + 1, by omega, .ifNz_true (by omega) hx⟩
            have hif1 : ExecV (.ifNz (uReg 2) stage3Inner1 .skip) s12 sEnd (40 * L ^ 2 + 250 * L + 200) (valBound L) (pMem.eval L) :=
              fun B hB => by
                obtain ⟨k, hk, hx⟩ := (hex_l1.seq hif2) B hB
                exact ⟨k + 1, by nlinarith only [hk, hn_le, hbud_L], .ifNz_true (by omega) hx⟩
            exact ⟨sEnd, hbdEnd, houtEnd, (hex_hdr.seq hif1).mono (by omega) le_rfl le_rfl⟩
          · have hfalse : ¬(xs.length = 6 + 2 * nPts ∧ aNum ≤ budget ∧ bNum ≤ budget ∧ denom ≤ budget ∧ nPts ≤ budget ∧
                (List.range (2 * nPts)).all (fun k => decide (xs.getD (6 + k) 0 ≤ 2 * budget + 1)) = true) := fun h => hall h.2.2.2.2.2
            rw [if_neg hfalse]
            have h13_0ok : s13.regs (uReg 2) = 0 := by rw [h13_2, if_neg hall]
            have hif2 : ExecV (.ifNz (uReg 2) stage3Inner2 .skip) s13 s13 2 (valBound L) (pMem.eval L) := fun B hB =>
              ⟨2, le_rfl, .ifNz_false h13_0ok (.skip (hbd13.toBounded hB))⟩
            have hif1 : ExecV (.ifNz (uReg 2) stage3Inner1 .skip) s12 s13 (40 * L ^ 2 + 250 * L + 200) (valBound L) (pMem.eval L) :=
              fun B hB => by
                obtain ⟨k, hk, hx⟩ := (hex_l1.seq hif2) B hB
                exact ⟨k + 1, by nlinarith only [hk, hn_le, hbud_L], .ifNz_true (by omega) hx⟩
            exact ⟨s13, hbd13, ho13, (hex_hdr.seq hif1).mono (by omega) le_rfl le_rfl⟩
        · have hfalse : ¬(xs.length = 6 + 2 * nPts ∧ aNum ≤ budget ∧ bNum ≤ budget ∧ denom ≤ budget ∧ nPts ≤ budget ∧
              (List.range (2 * nPts)).all (fun k => decide (xs.getD (6 + k) 0 ≤ 2 * budget + 1)) = true) :=
            fun h => hhdr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
          rw [if_neg hfalse]
          have h12_0ok : s12.regs (uReg 2) = 0 := by rw [h12_2, if_neg hhdr]
          have hif1 : ExecV (.ifNz (uReg 2) stage3Inner1 .skip) s12 s12 2 (valBound L) (pMem.eval L) := fun B hB =>
            ⟨2, le_rfl, .ifNz_false h12_0ok (.skip (hbd12.toBounded hB))⟩
          exact ⟨s12, hbd12, ho12, (hex_hdr.seq hif1).mono (by omega) le_rfl le_rfl⟩)
      (fun hc s1 hbd1 _ _ ho1 _ => by
        have hlt6 : ¬(6 ≤ xs.length) := by simp only [RTerm.eval, hr1] at hc; split_ifs at hc with hlt' <;> omega
        rw [if_neg hlt6]
        exact ⟨s1, hbd1, ho1.trans hout, (ExecV.skip hbd1).mono (by omega) le_rfl le_rfl⟩)
  exact ⟨s', hbd', hout', hex'.mono (by change 3 + (40 * L ^ 2 + 250 * L + 290) + 1 ≤ _; omega) le_rfl le_rfl⟩

end QMC.QMA.RoutingCompile
