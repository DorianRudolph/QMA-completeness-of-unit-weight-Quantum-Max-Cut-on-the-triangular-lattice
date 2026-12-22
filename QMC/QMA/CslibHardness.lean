import Mathlib.Tactic
import CslibFrontier.Computability.Complexity.Classes.QMA
import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
import CslibFrontier.Computability.Machines.Turing.TM2.Reverse.Transfer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import QMC.DiamondWires.ComputableReduction

/-!
# Bridging `cslib-frontier`'s `PromiseQMA` to `UnitInducedHeisenbergProblem` & `UnitInducedQMCProblem`

Establishes:
1. `polyTimeComputable_iff_cslib`: Exact bidirectional equivalence between Mathlib's
   `QAlgorithms.Complexity.PolyTimeComputable` (`Turing.TM2ComputableInPolyTime`) and
   `cslib-frontier`'s `Turing.MultiTapeTM.ComputableInPolyTime` for all `f : List Bool → List Bool`,
   via finite reachable-alphabet restriction of any `Turing.FinTM2` and `cslib-frontier`'s
   `Turing.MultiTapeTM.computableInPolyTime_iff_tm2`.
2. Exact translation of any `Cslib.Quantum.UniformVerifierFamily` (over `{Hadamard, NOT, CNOT, Toffoli}`)
   into a polynomial-time uniform `QMAPerfectCompleteness.Main.Verifier gatesG2` (using a single
   product ancilla for `H ⊗ H` to simulate single-qubit Hadamards exactly with zero approximation).
3. `unitInducedHeisenbergBits_cslib_QMAHard`, `unitInducedQMCBits_cslib_QMAHard`,
   `unitInducedHeisenbergCslib_QMAHard`, and `unitInducedQMCCslib_QMAHard`: unconditional
   `QMA`-hardness directly against `Cslib.Complexity.PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3)`
   and `Cslib.Complexity.PromiseProblem.PolyTimeReducible`.
-/

namespace QMC.QMA.CslibHardness

open Matrix BigOperators Finset
open scoped ComplexOrder
open QAlgorithms.Complexity QMAPerfectCompleteness.Main QMC.QMA QMC.DiamondWires.ComputableReduction
open QMC.Reduction QMC.Routing
open Cslib.Complexity Cslib.Quantum
open Turing.MultiTapeTM (ComputableInPolyTime encBits encBool encList encUnary encPair)

/-! ## Section 1: Exact PolyTime Equivalence (`PolyTimeComputable ↔ ComputableInPolyTime`) -/

section TM2FiniteAlphabet

open Turing

/-- Collect all stack symbols that can ever be pushed onto stack `k` by statement `q`. -/
def stmtPushed {K Λ σ : Type} [DecidableEq K] {Γ : K → Type} (k : K) :
    TM2.Stmt Γ Λ σ → Set (Γ k)
  | .push k' f q =>
      (if h : k' = k then Set.range (fun v => h ▸ f v) else ∅) ∪ stmtPushed k q
  | .peek _ _ q => stmtPushed k q
  | .pop _ _ q => stmtPushed k q
  | .load _ q => stmtPushed k q
  | .branch _ q r => stmtPushed k q ∪ stmtPushed k r
  | .goto _ => ∅
  | .halt => ∅

lemma stmtPushed_finite {K Λ σ : Type} [DecidableEq K] [Finite σ] {Γ : K → Type} (k : K)
    (q : TM2.Stmt Γ Λ σ) : (stmtPushed k q).Finite := by
  induction q with
  | push k' f q ih =>
      unfold stmtPushed
      refine Set.Finite.union ?_ ih
      split_ifs
      · exact Set.finite_range _
      · exact Set.finite_empty
  | peek _ _ q ih => exact ih
  | pop _ _ q ih => exact ih
  | load _ q ih => exact ih
  | branch _ q r ihq ihr => exact ihq.union ihr
  | goto _ => exact Set.finite_empty
  | halt => exact Set.finite_empty

/-- Reachable finite subset of stack alphabet `tm.Γ k` for a Mathlib `FinTM2`. -/
def tmReach (tm : FinTM2) (k : tm.K) : Set (tm.Γ k) :=
  {x | k = tm.k₀} ∪ {x | k = tm.k₁} ∪ (⋃ l : tm.Λ, stmtPushed k (tm.m l))

lemma tmReach_finite (tm : FinTM2) (hOut : Finite (tm.Γ tm.k₁)) (k : tm.K) :
    (tmReach tm k).Finite := by
  haveI := tm.kFin
  haveI := tm.ΛFin
  haveI := tm.σFin
  haveI := tm.Γk₀Fin
  have h1 : {x : tm.Γ k | k = tm.k₀}.Finite := by
    by_cases h : k = tm.k₀
    · subst h; exact Set.toFinite _
    · simp [h]
  have h2 : {x : tm.Γ k | k = tm.k₁}.Finite := by
    by_cases h : k = tm.k₁
    · subst h; exact Set.toFinite _
    · simp [h]
  have h3 : (⋃ l : tm.Λ, stmtPushed k (tm.m l)).Finite :=
    Set.finite_iUnion fun l => stmtPushed_finite k (tm.m l)
  exact (h1.union h2).union h3

/-- Restrict a `TM2.Stmt` whose pushed symbols all lie in `S` to the subtype stacks `fun k => {x // x ∈ S k}`. -/
def restrictStmt {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (S : ∀ k : K, Set (Γ k)) :
    (q : TM2.Stmt Γ Λ σ) → (∀ k x, x ∈ stmtPushed k q → x ∈ S k) →
    TM2.Stmt (fun k => {x : Γ k // x ∈ S k}) Λ σ
  | .push k' f q, h =>
      .push k' (fun v => ⟨f v, h k' (f v) (by simp [stmtPushed])⟩)
        (restrictStmt S q fun k x hx => h k x (Or.inr hx))
  | .peek k' f q, h =>
      .peek k' (fun v o => f v (o.map Subtype.val)) (restrictStmt S q h)
  | .pop k' f q, h =>
      .pop k' (fun v o => f v (o.map Subtype.val)) (restrictStmt S q h)
  | .load f q, h =>
      .load f (restrictStmt S q h)
  | .branch f q r, h =>
      .branch f
        (restrictStmt S q fun k x hx => h k x (Or.inl hx))
        (restrictStmt S r fun k x hx => h k x (Or.inr hx))
  | .goto f, _ => .goto f
  | .halt, _ => .halt

/-- Forget subtype proofs from a restricted `TM2.Cfg`. -/
def unrestrictCfg {K Λ σ : Type} {Γ : K → Type} {S : ∀ k : K, Set (Γ k)}
    (c : TM2.Cfg (fun k => {x : Γ k // x ∈ S k}) Λ σ) : TM2.Cfg Γ Λ σ :=
  ⟨c.l, c.var, fun k => (c.stk k).map Subtype.val⟩

lemma stepAux_restrictStmt {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (S : ∀ k : K, Set (Γ k)) (q : TM2.Stmt Γ Λ σ) (hq : ∀ k x, x ∈ stmtPushed k q → x ∈ S k)
    (v : σ) (stk : ∀ k, List {x : Γ k // x ∈ S k}) :
    unrestrictCfg (TM2.stepAux (restrictStmt S q hq) v stk) =
      TM2.stepAux q v (fun k => (stk k).map Subtype.val) := by
  induction q generalizing v stk with
  | push k' f q ih =>
      simp only [restrictStmt, TM2.stepAux]
      rw [ih (fun k x hx => hq k x (Or.inr hx))]
      congr 1
      funext k
      by_cases hk : k = k'
      · subst hk; simp
      · simp [Function.update_of_ne hk]
  | peek k' f q ih =>
      simp only [restrictStmt, TM2.stepAux]
      have hhead : ((stk k').map Subtype.val).head? = (stk k').head?.map Subtype.val := by
        cases stk k' <;> rfl
      rw [hhead]
      exact ih hq _ _
  | pop k' f q ih =>
      simp only [restrictStmt, TM2.stepAux]
      have hhead : ((stk k').map Subtype.val).head? = (stk k').head?.map Subtype.val := by
        cases stk k' <;> rfl
      rw [hhead, ih hq]
      congr 1
      funext k
      by_cases hk : k = k'
      · subst hk; cases stk k <;> simp
      · simp [Function.update_of_ne hk]
  | load f q ih =>
      simp only [restrictStmt, TM2.stepAux]
      exact ih hq _ _
  | branch f q r ihq ihr =>
      simp only [restrictStmt, TM2.stepAux]
      cases f v
      · exact ihr (fun k x hx => hq k x (Or.inr hx)) _ _
      · exact ihq (fun k x hx => hq k x (Or.inl hx)) _ _
  | goto f => rfl
  | halt => rfl

/-- Restrict any `FinTM2` with finite output alphabet to one whose stack alphabets are ALL finite. -/
noncomputable def restrictFinTM2 (tm : FinTM2) (hOut : Finite (tm.Γ tm.k₁)) : FinTM2 :=
  letI := tm.kFin
  letI := tm.ΛFin
  letI := tm.σFin
  letI := tm.Γk₀Fin
  letI : Finite {x : tm.Γ tm.k₀ // x ∈ tmReach tm tm.k₀} := (tmReach_finite tm hOut tm.k₀).to_subtype
  { K := tm.K
    kDecidableEq := tm.kDecidableEq
    kFin := tm.kFin
    k₀ := tm.k₀
    k₁ := tm.k₁
    Γ := fun k => {x : tm.Γ k // x ∈ tmReach tm k}
    Λ := tm.Λ
    main := tm.main
    ΛFin := tm.ΛFin
    σ := tm.σ
    initialState := tm.initialState
    σFin := tm.σFin
    Γk₀Fin := Fintype.ofFinite _
    m := fun l => restrictStmt (tmReach tm) (tm.m l) fun _ _ hx =>
      Or.inr (Set.mem_iUnion.mpr ⟨l, hx⟩) }

lemma restrictFinTM2_finite (tm : FinTM2) (hOut : Finite (tm.Γ tm.k₁)) (k : tm.K) :
    Finite ((restrictFinTM2 tm hOut).Γ k) :=
  (tmReach_finite tm hOut k).to_subtype

lemma unrestrictCfg_step (tm : FinTM2) (hOut : Finite (tm.Γ tm.k₁))
    (c : TM2.Cfg (restrictFinTM2 tm hOut).Γ tm.Λ tm.σ) :
    ((restrictFinTM2 tm hOut).step c).map unrestrictCfg = tm.step (unrestrictCfg c) := by
  cases c with
  | mk l v stk =>
    cases l with
    | none => rfl
    | some l =>
      exact congrArg some (stepAux_restrictStmt (tmReach tm) (tm.m l)
        (fun _ _ hx => Or.inr (Set.mem_iUnion.mpr ⟨l, hx⟩)) v stk)

lemma unrestrictCfg_injective {K Λ σ : Type} {Γ : K → Type} {S : ∀ k : K, Set (Γ k)} :
    Function.Injective (unrestrictCfg (K := K) (Λ := Λ) (σ := σ) (Γ := Γ) (S := S)) := by
  rintro ⟨l1, v1, s1⟩ ⟨l2, v2, s2⟩ h
  simp only [unrestrictCfg, TM2.Cfg.mk.injEq] at h
  rcases h with ⟨rfl, rfl, hs⟩
  congr 1
  funext k
  exact List.map_injective_iff.mpr Subtype.val_injective (congrFun hs k)

lemma iterate_restrictFinTM2 (tm : FinTM2) (hOut : Finite (tm.Γ tm.k₁)) :
    ∀ (k : ℕ) (c d : TM2.Cfg (restrictFinTM2 tm hOut).Γ tm.Λ tm.σ),
      (fun x : Option (TM2.Cfg tm.Γ tm.Λ tm.σ) => x.bind tm.step)^[k] (some (unrestrictCfg c)) =
        some (unrestrictCfg d) →
      (fun x : Option (TM2.Cfg (restrictFinTM2 tm hOut).Γ tm.Λ tm.σ) =>
        x.bind (restrictFinTM2 tm hOut).step)^[k] (some c) = some d := by
  intro k
  induction k with
  | zero =>
      intro c d hev
      simp only [Function.iterate_zero, id_eq] at hev ⊢
      exact congrArg some (unrestrictCfg_injective (Option.some.inj hev))
  | succ k ih =>
      intro c d hev
      rw [Function.iterate_succ_apply] at hev ⊢
      change (fun x : Option (TM2.Cfg tm.Γ tm.Λ tm.σ) => x.bind tm.step)^[k]
        (tm.step (unrestrictCfg c)) = some (unrestrictCfg d) at hev
      change (fun x : Option (TM2.Cfg (restrictFinTM2 tm hOut).Γ tm.Λ tm.σ) =>
        x.bind (restrictFinTM2 tm hOut).step)^[k] ((restrictFinTM2 tm hOut).step c) = some d
      have hstep := unrestrictCfg_step tm hOut c
      cases hcs : (restrictFinTM2 tm hOut).step c with
      | none =>
          rw [hcs] at hstep
          have hnone_step : tm.step (unrestrictCfg c) = none := hstep.symm
          rw [hnone_step] at hev
          have hnone : ∀ m, (fun x : Option (TM2.Cfg tm.Γ tm.Λ tm.σ) => x.bind tm.step)^[m] none = none := by
            intro m
            induction m with
            | zero => rfl
            | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
          change (fun x : Option (TM2.Cfg tm.Γ tm.Λ tm.σ) => x.bind tm.step)^[k] none = _ at hev
          rw [hnone k] at hev
          exact nomatch hev
      | some c' =>
          rw [hcs] at hstep
          have hsome_step : tm.step (unrestrictCfg c) = some (unrestrictCfg c') := hstep.symm
          rw [hsome_step] at hev
          exact ih c' d hev

def evalsToInTime_restrictFinTM2 (tm : FinTM2) (hOut : Finite (tm.Γ tm.k₁))
    {c d : TM2.Cfg (restrictFinTM2 tm hOut).Γ tm.Λ tm.σ} {n : ℕ}
    (h : StateTransition.EvalsToInTime tm.step (unrestrictCfg c) (some (unrestrictCfg d)) n) :
    StateTransition.EvalsToInTime (restrictFinTM2 tm hOut).step c (some d) n :=
  ⟨⟨h.steps, iterate_restrictFinTM2 tm hOut h.steps c d h.evals_in_steps⟩, h.steps_le_m⟩

/-- Every Mathlib `TM2ComputableInPolyTime id id f` can be restricted to one with ALL stack
    alphabets finite (`∀ k, Finite (h'.tm.Γ k)`). -/
theorem exists_finite_alphabets {f : List Bool → List Bool}
    (h : TM2ComputableInPolyTime id id f) :
    ∃ h' : TM2ComputableInPolyTime id id f, ∀ k, Finite (h'.tm.Γ k) := by
  have hOut : Finite (h.tm.Γ h.tm.k₁) := Finite.of_equiv Bool h.outputAlphabet.symm
  let tm' := restrictFinTM2 h.tm hOut
  let inEquiv : tm'.Γ tm'.k₀ ≃ Bool :=
    (Equiv.subtypeUnivEquiv (fun _ => Or.inl (Or.inl rfl))).trans h.inputAlphabet
  let outEquiv : tm'.Γ tm'.k₁ ≃ Bool :=
    (Equiv.subtypeUnivEquiv (fun _ => Or.inl (Or.inr rfl))).trans h.outputAlphabet
  refine ⟨{
    tm := tm'
    inputAlphabet := inEquiv
    outputAlphabet := outEquiv
    time := h.time
    outputsFun := fun s => ?_
  }, restrictFinTM2_finite h.tm hOut⟩
  have ho := h.outputsFun s
  refine evalsToInTime_restrictFinTM2 h.tm hOut ?_
  have hinit : unrestrictCfg (Turing.initList tm' (s.map inEquiv.invFun)) =
      Turing.initList h.tm (s.map h.inputAlphabet.invFun) := by
    simp only [unrestrictCfg, Turing.initList, tm', restrictFinTM2, inEquiv]
    congr 1
    funext k
    by_cases hk : k = h.tm.k₀
    · subst hk
      simp only [↓reduceDIte]
      change List.map Subtype.val (List.map (fun b =>
          (⟨h.inputAlphabet.symm b, Or.inl (Or.inl rfl)⟩ : {x // x ∈ tmReach h.tm h.tm.k₀})) s) =
        List.map h.inputAlphabet.invFun s
      rw [List.map_map]
      exact List.map_congr_left fun b _ => rfl
    · simp [hk]
  have hhalt : unrestrictCfg (Turing.haltList tm' ((f s).map outEquiv.invFun)) =
      Turing.haltList h.tm ((f s).map h.outputAlphabet.invFun) := by
    simp only [unrestrictCfg, Turing.haltList, tm', restrictFinTM2, outEquiv]
    congr 1
    funext k
    by_cases hk : k = h.tm.k₁
    · subst hk
      simp only [↓reduceDIte]
      change List.map Subtype.val (List.map (fun b =>
          (⟨h.outputAlphabet.symm b, Or.inl (Or.inr rfl)⟩ : {x // x ∈ tmReach h.tm h.tm.k₁})) (f s)) =
        List.map h.outputAlphabet.invFun (f s)
      rw [List.map_map]
      exact List.map_congr_left fun b _ => rfl
    · simp [hk]
  have hgoal : StateTransition.EvalsToInTime h.tm.step
      (unrestrictCfg (Turing.initList tm' (s.map inEquiv.invFun)))
      (some (unrestrictCfg (Turing.haltList tm' ((f s).map outEquiv.invFun))))
      (h.time.eval s.length) := by
    refine hinit.symm ▸ hhalt.symm ▸ ?_
    exact ho
  exact hgoal

/-- **Exact Bidirectional Poly-Time Equivalence**: Mathlib's `QAlgorithms.Complexity.PolyTimeComputable`
    (`TM2ComputableInPolyTime id id f`) is equivalent to `cslib-frontier`'s
    `Turing.MultiTapeTM.ComputableInPolyTime f encBits encBits`. -/
theorem polyTimeComputable_iff_cslib (f : List Bool → List Bool) :
    QAlgorithms.Complexity.PolyTimeComputable f ↔
      ComputableInPolyTime f encBits encBits := by
  rw [Turing.MultiTapeTM.computableInPolyTime_iff_tm2]
  constructor
  · rintro ⟨h⟩
    obtain ⟨h', hfin⟩ := exists_finite_alphabets h
    exact ⟨h', hfin⟩
  · rintro ⟨h', _⟩
    exact ⟨h'⟩

end TM2FiniteAlphabet

/-! ## Section 2: Translating `Cslib.Quantum.UniformVerifierFamily` to `Verifier gatesG2` -/

section VerifierTranslation

/-- Wire permutation `permIdx n w i`:
    - input wires `0 .. n - 1` → `w .. w + n - 1` (ancillas in `Verifier gatesG2`)
    - witness wires `n .. n + w - 1` → `0 .. w - 1` (proof wires in `Verifier gatesG2`)
    - remaining ancilla wires `n + w .. m - 1` → `n + w .. m - 1`. -/
def permIdx (n w i : ℕ) : ℕ :=
  if i < n then i + w
  else if i < n + w then i - n
  else i

def permInvIdx (n w j : ℕ) : ℕ :=
  if j < w then j + n
  else if j < n + w then j - w
  else j

lemma permIdx_lt {n w m i : ℕ} (h : n + w ≤ m) (hi : i < m) : permIdx n w i < m := by
  unfold permIdx; split_ifs <;> omega

lemma permInvIdx_lt {n w m j : ℕ} (h : n + w ≤ m) (hj : j < m) : permInvIdx n w j < m := by
  unfold permInvIdx; split_ifs <;> omega

lemma permInvIdx_permIdx (n w i : ℕ) : permInvIdx n w (permIdx n w i) = i := by
  unfold permIdx permInvIdx; split_ifs <;> omega

lemma permIdx_permInvIdx (n w j : ℕ) : permIdx n w (permInvIdx n w j) = j := by
  unfold permIdx permInvIdx; split_ifs <;> omega

/-- Bijection `Fin m ≃ Fin m` moving witness wires `n .. n + w - 1` to proof wires `0 .. w - 1`. -/
def wirePerm (n w m : ℕ) (h : n + w ≤ m) : Fin m ≃ Fin m where
  toFun i := ⟨permIdx n w i.val, permIdx_lt h i.isLt⟩
  invFun j := ⟨permInvIdx n w j.val, permInvIdx_lt h j.isLt⟩
  left_inv i := Fin.ext (permInvIdx_permIdx n w i.val)
  right_inv j := Fin.ext (permIdx_permInvIdx n w j.val)

/-- Embed `Fin m` into `Fin (w + (m - w + 1))` via `wirePerm` (leaving the last wire `m` as `hAnc`). -/
def wireEmb (n w m : ℕ) (h : n + w ≤ m) : Fin m ↪ Fin (w + (m - w + 1)) where
  toFun i := ⟨permIdx n w i.val, by have := permIdx_lt h i.isLt; omega⟩
  inj' i j hij := by
    have hval : permIdx n w i.val = permIdx n w j.val := congrArg Fin.val hij
    have := congrArg (permInvIdx n w) hval
    rw [permInvIdx_permIdx, permInvIdx_permIdx] at this
    exact Fin.ext this

/-- The extra Hadamard-partner ancilla wire `m` in `Fin (w + (m - w + 1))`. -/
def hAncWire (n w m : ℕ) (h : n + w ≤ m) : Fin (w + (m - w + 1)) :=
  ⟨m, by omega⟩

lemma wireEmb_ne_hAnc (n w m : ℕ) (h : n + w ≤ m) (i : Fin m) :
    wireEmb n w m h i ≠ hAncWire n w m h := by
  intro heq
  have hval : permIdx n w i.val = m := congrArg Fin.val heq
  have := permIdx_lt h i.isLt
  omega

/-- Construct a `gateX` instruction on wire `u` in `gatesG2`. -/
def mkG2X {N : ℕ} (u : Fin N) : Instr gatesG2 N :=
  ⟨⟨0, by decide⟩, ⟨![u], fun a b _ => by fin_cases a; fin_cases b; rfl⟩⟩

/-- Construct a `gateCNOT` instruction on wires `(c, t)` in `gatesG2`. -/
def mkG2CNOT {N : ℕ} (c t : Fin N) (hct : c ≠ t) : Instr gatesG2 N :=
  ⟨⟨1, by decide⟩, ⟨![c, t], fun a b hab => by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hct
    · exact absurd hab.symm hct
    · rfl⟩⟩

/-- Construct a `gateToffoli` instruction on wires `(c₁, c₂, t)` in `gatesG2`. -/
def mkG2Toffoli {N : ℕ} (c₁ c₂ t : Fin N) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    Instr gatesG2 N :=
  ⟨⟨2, by decide⟩, ⟨![c₁, c₂, t], fun a b hab => by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab h12
    · exact absurd hab h1t
    · exact absurd hab.symm h12
    · rfl
    · exact absurd hab h2t
    · exact absurd hab.symm h1t
    · exact absurd hab.symm h2t
    · rfl⟩⟩

/-- Construct a `gateHH` instruction on wires `(u, v)` in `gatesG2`. -/
def mkG2HH {N : ℕ} (u v : Fin N) (huv : u ≠ v) : Instr gatesG2 N :=
  ⟨⟨3, by decide⟩, ⟨![u, v], fun a b hab => by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab huv
    · exact absurd hab.symm huv
    · rfl⟩⟩

/-- Initial `X` instructions preparing input word `x` on wires `wireEmb 0, ..., wireEmb (n-1)`. -/
def initXInstrs (x : List Bool) (w m : ℕ) (h : x.length + w ≤ m) :
    List (Instr gatesG2 (w + (m - w + 1))) :=
  (List.finRange x.length).filterMap fun i =>
    if x[i] then some (mkG2X (wireEmb x.length w m h ⟨i.val, by omega⟩)) else none

/-- Translate one well-formed `Cslib.Quantum.GateCode` into an `Instr gatesG2 (w + (m - w + 1))`. -/
def trGateCode? (n w m : ℕ) (h : n + w ≤ m) :
    GateCode → Option (Instr gatesG2 (w + (m - w + 1)))
  | (true, t, []) =>
      if ht : t < m then
        some (mkG2HH (wireEmb n w m h ⟨t, ht⟩) (hAncWire n w m h) (wireEmb_ne_hAnc n w m h _))
      else none
  | (false, t, []) =>
      if ht : t < m then
        some (mkG2X (wireEmb n w m h ⟨t, ht⟩))
      else none
  | (false, t, [c]) =>
      if hct : c < m ∧ t < m ∧ c ≠ t then
        some (mkG2CNOT (wireEmb n w m h ⟨c, hct.1⟩) (wireEmb n w m h ⟨t, hct.2.1⟩)
          (fun heq => hct.2.2 (congrArg Fin.val ((wireEmb n w m h).injective heq))))
      else none
  | (false, t, [c₁, c₂]) =>
      if hct : c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t then
        some (mkG2Toffoli (wireEmb n w m h ⟨c₁, hct.1⟩) (wireEmb n w m h ⟨c₂, hct.2.1⟩)
          (wireEmb n w m h ⟨t, hct.2.2.1⟩)
          (fun heq => hct.2.2.2.1 (congrArg Fin.val ((wireEmb n w m h).injective heq)))
          (fun heq => hct.2.2.2.2.1 (congrArg Fin.val ((wireEmb n w m h).injective heq)))
          (fun heq => hct.2.2.2.2.2 (congrArg Fin.val ((wireEmb n w m h).injective heq))))
      else none
  | _ => none

/-- The `gatesG2` verifier corresponding to `V : UniformVerifierFamily` on input `x : List Bool`. -/
def toVerifierG2 (V : UniformVerifierFamily) (x : List Bool) : Verifier gatesG2 :=
  let n := x.length
  let w := V.witnessLength n
  let m := V.width n
  let h := V.add_witnessLength_le n
  { proofQubits := w
    ancillaQubits := m - w + 1
    gates := initXInstrs x w m h ++ (V.gates n).filterMap (trGateCode? n w m h)
    output := wireEmb n w m h ⟨0, V.width_pos n⟩ }

/-! ### Exact Semantics of `toVerifierG2` -/

/-- Basis bijection between `Basis (w + (m - w + 1))` and `(Fin m → Bool) × Bool`, separating
    the `m` main wires (unpermuted via `wireEmb`) from the single extra ancilla `hAncWire`. -/
def splitBasis (n w m : ℕ) (h : n + w ≤ m) :
    Basis (w + (m - w + 1)) ≃ (Fin m → Bool) × Bool where
  toFun s := (fun i => s (wireEmb n w m h i), s (hAncWire n w m h))
  invFun p j :=
    if hj : j.val < m then p.1 ((wirePerm n w m h).symm ⟨j.val, hj⟩) else p.2
  left_inv s := by
    funext j
    by_cases hj : j.val < m
    · simp only [hj, ↓reduceDIte]
      congr 1
      apply Fin.ext
      change permIdx n w (permInvIdx n w j.val) = j.val
      exact permIdx_permInvIdx n w j.val
    · simp only [hj, ↓reduceDIte]
      congr 1
      apply Fin.ext
      change (hAncWire n w m h).val = j.val
      have := j.isLt
      simp only [hAncWire]
      omega
  right_inv p := by
    apply Prod.ext
    · funext i
      have hlt : (wireEmb n w m h i).val < m := permIdx_lt h i.isLt
      simp only [hlt, ↓reduceDIte]
      have hperm : (wirePerm n w m h).symm ⟨(wireEmb n w m h i).val, hlt⟩ = i :=
        Fin.ext (permInvIdx_permIdx n w i.val)
      rw [hperm]
    · have hge : ¬ (hAncWire n w m h).val < m := Nat.lt_irrefl m
      simp [hge]

/-- Single-qubit Hadamard power `H ^ k` on `Bool` (`I` for even `k`, `H` for odd `k`). -/
noncomputable def hPowMat (k : ℕ) : Matrix Bool Bool ℂ :=
  if k % 2 = 0 then 1 else Cslib.Quantum.Gate.hadamardMatrix

lemma hPowMat_zero : hPowMat 0 = 1 := by simp [hPowMat]

lemma hadamardMatrix_mul_hadamardMatrix :
    Cslib.Quantum.Gate.hadamardMatrix * Cslib.Quantum.Gate.hadamardMatrix = 1 := by
  have h := Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup.2
  rwa [Cslib.Quantum.Gate.star_hadamardMatrix] at h

lemma hPowMat_mul_hadamard (k : ℕ) :
    Cslib.Quantum.Gate.hadamardMatrix * hPowMat k = hPowMat (k + 1) := by
  unfold hPowMat
  by_cases hk : k % 2 = 0
  · have hk1 : (k + 1) % 2 ≠ 0 := by omega
    simp [hk, hk1]
  · have hk1 : (k + 1) % 2 = 0 := by omega
    simp [hk, hk1, hadamardMatrix_mul_hadamardMatrix]

lemma hPowMat_col_norm_sq (k : ℕ) :
    ∑ b : Bool, ‖hPowMat k b false‖ ^ 2 = 1 := by
  unfold hPowMat
  by_cases hk : k % 2 = 0
  · simp [hk, Fintype.sum_bool]
  · simp only [hk, ↓reduceIte, Fintype.sum_bool, Cslib.Quantum.Gate.hadamardMatrix]
    have hs : ‖((Real.sqrt 2)⁻¹ : ℝ)‖ ^ 2 = 1 / 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    simp [Complex.norm_real, hs]
    norm_num

/-- Count how many Hadamard gates appear in a `GateCode` list (ignoring malformed ones). -/
def countH (m : ℕ) : List GateCode → ℕ
  | [] => 0
  | (true, t, []) :: gs => (if t < m then 1 else 0) + countH m gs
  | _ :: gs => countH m gs

lemma mkG2X_matrix_apply {N : ℕ} (u : Fin N) (y x : Basis N) :
    (mkG2X u).matrix y x = if y = Function.update x u (!x u) then 1 else 0 := by
  rw [Instr.matrix, Matrix.of_apply]
  change (if ∀ w, (∀ a : Fin 1, ![u] a ≠ w) → y w = x w then
      if (y ∘ ![u]) = ![!(x ∘ ![u]) 0] then (1 : ℂ) else 0 else 0) = _
  by_cases hy : y = Function.update x u (!x u)
  · subst hy
    have h1 : ∀ w, (∀ a : Fin 1, ![u] a ≠ w) → Function.update x u (!x u) w = x w := fun w hw =>
      Function.update_of_ne (Ne.symm (hw 0)) _ _
    have h2 : (Function.update x u (!x u) ∘ ![u]) = ![!(x ∘ ![u]) 0] := by
      funext a; fin_cases a; simp
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left rfl]
  · rw [ite_eq_right hy]
    by_cases h1 : ∀ w, (∀ a : Fin 1, ![u] a ≠ w) → y w = x w
    · by_cases h2 : (y ∘ ![u]) = ![!(x ∘ ![u]) 0]
      · exfalso; apply hy; funext w
        by_cases hw : w = u
        · subst hw; simpa using congrFun h2 0
        · rw [h1 w (fun a => by fin_cases a; exact Ne.symm hw), Function.update_of_ne hw]
      · rw [ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right h1]

lemma mkG2CNOT_matrix_apply {N : ℕ} (c t : Fin N) (hct : c ≠ t) (y x : Basis N) :
    (mkG2CNOT c t hct).matrix y x = if y = Function.update x t (xor (x t) (x c)) then 1 else 0 := by
  rw [Instr.matrix, Matrix.of_apply]
  change (if ∀ w, (∀ a : Fin 2, ![c, t] a ≠ w) → y w = x w then
      if (y ∘ ![c, t]) = ![(x ∘ ![c, t]) 0, xor ((x ∘ ![c, t]) 1) ((x ∘ ![c, t]) 0)] then (1 : ℂ) else 0 else 0) = _
  by_cases hy : y = Function.update x t (xor (x t) (x c))
  · subst hy
    have h1 : ∀ w, (∀ a : Fin 2, ![c, t] a ≠ w) → Function.update x t (xor (x t) (x c)) w = x w :=
      fun w hw => Function.update_of_ne (Ne.symm (hw 1)) _ _
    have h2 : (Function.update x t (xor (x t) (x c)) ∘ ![c, t]) =
        ![(x ∘ ![c, t]) 0, xor ((x ∘ ![c, t]) 1) ((x ∘ ![c, t]) 0)] := by
      funext a; fin_cases a <;> simp [hct]
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left rfl]
  · rw [ite_eq_right hy]
    by_cases h1 : ∀ w, (∀ a : Fin 2, ![c, t] a ≠ w) → y w = x w
    · by_cases h2 : (y ∘ ![c, t]) = ![(x ∘ ![c, t]) 0, xor ((x ∘ ![c, t]) 1) ((x ∘ ![c, t]) 0)]
      · exfalso; apply hy; funext w
        by_cases hwt : w = t
        · subst hwt; simpa using congrFun h2 1
        · by_cases hwc : w = c
          · subst hwc; rw [Function.update_of_ne hct]; simpa using congrFun h2 0
          · rw [h1 w (fun a => by fin_cases a <;> exact Ne.symm ‹_›), Function.update_of_ne hwt]
      · rw [ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right h1]

lemma mkG2Toffoli_matrix_apply {N : ℕ} (c₁ c₂ t : Fin N) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t)
    (y x : Basis N) :
    (mkG2Toffoli c₁ c₂ t h12 h1t h2t).matrix y x =
      if y = Function.update x t (xor (x t) (x c₁ && x c₂)) then 1 else 0 := by
  rw [Instr.matrix, Matrix.of_apply]
  change (if ∀ w, (∀ a : Fin 3, ![c₁, c₂, t] a ≠ w) → y w = x w then
      if (y ∘ ![c₁, c₂, t]) = ![(x ∘ ![c₁, c₂, t]) 0, (x ∘ ![c₁, c₂, t]) 1,
          xor ((x ∘ ![c₁, c₂, t]) 2) ((x ∘ ![c₁, c₂, t]) 0 && (x ∘ ![c₁, c₂, t]) 1)]
      then (1 : ℂ) else 0 else 0) = _
  by_cases hy : y = Function.update x t (xor (x t) (x c₁ && x c₂))
  · subst hy
    have h1 : ∀ w, (∀ a : Fin 3, ![c₁, c₂, t] a ≠ w) →
        Function.update x t (xor (x t) (x c₁ && x c₂)) w = x w :=
      fun w hw => Function.update_of_ne (Ne.symm (hw 2)) _ _
    have h2 : (Function.update x t (xor (x t) (x c₁ && x c₂)) ∘ ![c₁, c₂, t]) =
        ![(x ∘ ![c₁, c₂, t]) 0, (x ∘ ![c₁, c₂, t]) 1,
          xor ((x ∘ ![c₁, c₂, t]) 2) ((x ∘ ![c₁, c₂, t]) 0 && (x ∘ ![c₁, c₂, t]) 1)] := by
      funext a; fin_cases a <;> simp [h1t, h2t]
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left rfl]
  · rw [ite_eq_right hy]
    by_cases h1 : ∀ w, (∀ a : Fin 3, ![c₁, c₂, t] a ≠ w) → y w = x w
    · by_cases h2 : (y ∘ ![c₁, c₂, t]) = ![(x ∘ ![c₁, c₂, t]) 0, (x ∘ ![c₁, c₂, t]) 1,
          xor ((x ∘ ![c₁, c₂, t]) 2) ((x ∘ ![c₁, c₂, t]) 0 && (x ∘ ![c₁, c₂, t]) 1)]
      · exfalso; apply hy; funext w
        by_cases hwt : w = t
        · subst hwt; simpa using congrFun h2 2
        · by_cases hw1 : w = c₁
          · subst hw1; rw [Function.update_of_ne h1t]; simpa using congrFun h2 0
          · by_cases hw2 : w = c₂
            · subst hw2; rw [Function.update_of_ne h2t]; simpa using congrFun h2 1
            · rw [h1 w (fun a => by fin_cases a <;> exact Ne.symm ‹_›), Function.update_of_ne hwt]
      · rw [ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right h1]

/-- Exact entrywise characterization of a single translated `GateCode` under `splitBasis`. -/
lemma trGateCode?_matrix_apply (n w m : ℕ) (h : n + w ≤ m) (g : GateCode)
    (y x : Basis (w + (m - w + 1))) :
    let sy := splitBasis n w m h y
    let sx := splitBasis n w m h x
    match trGateCode? n w m h g, GateCode.toPlacedGate? m g with
    | some ins, some pg =>
        ins.matrix y x =
          (pg.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) sy.1 sx.1 *
          (if g.1 then Cslib.Quantum.Gate.hadamardMatrix sy.2 sx.2 else if sy.2 = sx.2 then 1 else 0)
    | none, none => True
    | _, _ => False := by
  have hsplit_eq_update : ∀ (t : Fin m) (b : Bool),
      (y = Function.update x (wireEmb n w m h t) b) ↔
        ((splitBasis n w m h y).1 = Function.update (splitBasis n w m h x).1 t b ∧
         (splitBasis n w m h y).2 = (splitBasis n w m h x).2) := by
    intro t b
    rw [← (splitBasis n w m h).injective.eq_iff, Prod.ext_iff]
    refine and_congr ?_ ?_
    · apply Iff.of_eq; congr 1
      funext j
      simp only [splitBasis, Equiv.coe_fn_mk, Function.update_apply, (wireEmb n w m h).injective.eq_iff]
    · simp [splitBasis, Function.update_of_ne (wireEmb_ne_hAnc n w m h t).symm]
  have hAgree_H_iff : ∀ (t : Fin m),
      (∀ u : Fin (w + (m - w + 1)),
        (∀ a : Fin 2, (![wireEmb n w m h t, hAncWire n w m h] a) ≠ u) → y u = x u) ↔
        (∀ j : Fin m, j ≠ t → y (wireEmb n w m h j) = x (wireEmb n w m h j)) := by
    intro t
    constructor
    · intro hu j hjt
      refine hu (wireEmb n w m h j) fun a ha => ?_
      fin_cases a
      · exact hjt ((wireEmb n w m h).injective ha).symm
      · exact wireEmb_ne_hAnc n w m h j ha.symm
    · intro hm u hu
      have hne_anc : u ≠ hAncWire n w m h := fun heq => hu 1 heq.symm
      have hlt : u.val < m := by
        have := u.isLt
        have : u.val ≠ m := fun heq => hne_anc (Fin.ext heq)
        omega
      let j : Fin m := (wirePerm n w m h).symm ⟨u.val, hlt⟩
      have huj : wireEmb n w m h j = u := by
        apply Fin.ext; change permIdx n w (permInvIdx n w u.val) = u.val
        exact permIdx_permInvIdx n w u.val
      rw [← huj]
      exact hm j fun hjt => hu 0 (by rw [← hjt, huj]; rfl)
  match g with
  | (true, t, []) =>
    dsimp only [trGateCode?, GateCode.toPlacedGate?]
    by_cases ht : t < m
    · simp only [ht, ↓reduceDIte]
      rw [Instr.matrix, Matrix.of_apply, PlacedGate.matrix_apply]
      change (if ∀ u, (∀ a : Fin 2, ![wireEmb n w m h ⟨t, ht⟩, hAncWire n w m h] a ≠ u) → y u = x u
              then hadamardTwoMatrix (y ∘ ![wireEmb n w m h ⟨t, ht⟩, hAncWire n w m h])
                                     (x ∘ ![wireEmb n w m h ⟨t, ht⟩, hAncWire n w m h]) else 0) =
             (if ∀ j : Fin m, (¬∃ i : Fin 1, ![⟨t, ht⟩] i = j) → y (wireEmb n w m h j) = x (wireEmb n w m h j)
              then (Cslib.Quantum.Gate.hadamard : Matrix _ _ ℂ)
                    ((fun i => y (wireEmb n w m h i)) ∘ ![⟨t, ht⟩])
                    ((fun i => x (wireEmb n w m h i)) ∘ ![⟨t, ht⟩]) else 0) *
             Cslib.Quantum.Gate.hadamardMatrix (y (hAncWire n w m h)) (x (hAncWire n w m h))
      have hcond2 : (∀ j : Fin m, (¬∃ i : Fin 1, ![⟨t, ht⟩] i = j) →
          y (wireEmb n w m h j) = x (wireEmb n w m h j)) ↔
          (∀ j : Fin m, j ≠ ⟨t, ht⟩ → y (wireEmb n w m h j) = x (wireEmb n w m h j)) := by
        constructor <;> intro hh j hj
        · exact hh j (fun ⟨i, hi⟩ => by rw [Subsingleton.elim i 0] at hi; exact hj hi.symm)
        · exact hh j (fun hjt => hj ⟨0, hjt.symm⟩)
      rw [if_congr (hAgree_H_iff ⟨t, ht⟩) rfl rfl, if_congr hcond2 rfl rfl]
      by_cases hall : ∀ j : Fin m, j ≠ ⟨t, ht⟩ → y (wireEmb n w m h j) = x (wireEmb n w m h j)
      · rw [ite_eq_left hall, ite_eq_left hall]
        clear hall
        simp only [hadamardTwoMatrix, Matrix.of_apply,
          Cslib.Quantum.Gate.hadamard_apply, Cslib.Quantum.Gate.hadamardMatrix,
          Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        generalize y (wireEmb n w m h ⟨t, ht⟩) = b1
        generalize x (wireEmb n w m h ⟨t, ht⟩) = b2
        generalize y (hAncWire n w m h) = b3
        generalize x (hAncWire n w m h) = b4
        cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp <;> ring_nf <;> simp [hs2]
      · rw [ite_eq_right hall, ite_eq_right hall, zero_mul]
    · simp [ht]
  | (false, t, []) =>
    dsimp only [trGateCode?, GateCode.toPlacedGate?]
    by_cases ht : t < m
    · rw [dite_eq_left ht, dite_eq_left ht]
      dsimp only
      rw [mkG2X_matrix_apply, if_congr (hsplit_eq_update ⟨t, ht⟩ (!x (wireEmb n w m h ⟨t, ht⟩))) rfl rfl]
      have hpg : GateCode.toPlacedGate? m (false, t, []) =
          some ⟨1, Cslib.Quantum.Gate.not, ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩⟩ := by
        simp [GateCode.toPlacedGate?, ht]
      have hket := GateCode.eval_toPlacedGate_ket hpg ht (splitBasis n w m h x).1
      have hmat : ((⟨1, Cslib.Quantum.Gate.not, ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩⟩ :
          PlacedGate m).matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
            (splitBasis n w m h y).1 (splitBasis n w m h x).1 =
          if (splitBasis n w m h y).1 = Function.update (splitBasis n w m h x).1 ⟨t, ht⟩
              (!(splitBasis n w m h x).1 ⟨t, ht⟩) then 1 else 0 := by
        have hcol := congrArg (fun v : Qubits m => v.ofLp (splitBasis n w m h y).1) hket
        rw [PlacedGate.eval_ket_apply, ket_apply] at hcol
        simpa using hcol
      rw [hmat]
      simp only [Bool.false_eq_true, ↓reduceIte]
      change (if (splitBasis n w m h y).1 = Function.update (splitBasis n w m h x).1 ⟨t, ht⟩
              (!(splitBasis n w m h x).1 ⟨t, ht⟩) ∧
              (splitBasis n w m h y).2 = (splitBasis n w m h x).2
          then (1 : ℂ) else 0) = _
      split_ifs <;> simp_all
    · rw [dite_eq_right ht, dite_eq_right ht]; trivial
  | (false, t, [c]) =>
    dsimp only [trGateCode?, GateCode.toPlacedGate?]
    by_cases hct : c < m ∧ t < m ∧ c ≠ t
    · rw [dite_eq_left hct, dite_eq_left hct]
      dsimp only
      rw [mkG2CNOT_matrix_apply, if_congr (hsplit_eq_update ⟨t, hct.2.1⟩
        (xor (x (wireEmb n w m h ⟨t, hct.2.1⟩)) (x (wireEmb n w m h ⟨c, hct.1⟩)))) rfl rfl]
      have hpg : GateCode.toPlacedGate? m (false, t, [c]) =
          some ⟨2, Cslib.Quantum.Gate.cnot, ⟨![⟨c, hct.1⟩, ⟨t, hct.2.1⟩], by
            intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩⟩ := by
        simp [GateCode.toPlacedGate?, hct]
      have hket := GateCode.eval_toPlacedGate_ket hpg hct.2.1 (splitBasis n w m h x).1
      have hmat : ((⟨2, Cslib.Quantum.Gate.cnot, ⟨![⟨c, hct.1⟩, ⟨t, hct.2.1⟩], by
          intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩⟩ :
          PlacedGate m).matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
            (splitBasis n w m h y).1 (splitBasis n w m h x).1 =
          if (splitBasis n w m h y).1 = Function.update (splitBasis n w m h x).1 ⟨t, hct.2.1⟩
              (xor ((splitBasis n w m h x).1 ⟨t, hct.2.1⟩) ((splitBasis n w m h x).1 ⟨c, hct.1⟩)) then 1 else 0 := by
        have hcol := congrArg (fun v : Qubits m => v.ofLp (splitBasis n w m h y).1) hket
        rw [PlacedGate.eval_ket_apply, ket_apply] at hcol
        simpa [List.getD_eq_getElem?_getD, hct.1] using hcol
      rw [hmat]
      simp only [Bool.false_eq_true, ↓reduceIte]
      change (if (splitBasis n w m h y).1 = Function.update (splitBasis n w m h x).1 ⟨t, hct.2.1⟩
              (xor ((splitBasis n w m h x).1 ⟨t, hct.2.1⟩) ((splitBasis n w m h x).1 ⟨c, hct.1⟩)) ∧
              (splitBasis n w m h y).2 = (splitBasis n w m h x).2
          then (1 : ℂ) else 0) = _
      split_ifs <;> simp_all
    · rw [dite_eq_right hct, dite_eq_right hct]; trivial
  | (false, t, [c₁, c₂]) =>
    dsimp only [trGateCode?, GateCode.toPlacedGate?]
    by_cases hct : c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t
    · rw [dite_eq_left hct, dite_eq_left hct]
      dsimp only
      rw [mkG2Toffoli_matrix_apply, if_congr (hsplit_eq_update ⟨t, hct.2.2.1⟩
        (xor (x (wireEmb n w m h ⟨t, hct.2.2.1⟩))
          (x (wireEmb n w m h ⟨c₁, hct.1⟩) && x (wireEmb n w m h ⟨c₂, hct.2.1⟩)))) rfl rfl]
      have hpg : GateCode.toPlacedGate? m (false, t, [c₁, c₂]) =
          some ⟨3, Cslib.Quantum.Gate.toffoli, ⟨![⟨c₁, hct.1⟩, ⟨c₂, hct.2.1⟩, ⟨t, hct.2.2.1⟩], by
            intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩⟩ := by
        simp [GateCode.toPlacedGate?, hct]
      have hket := GateCode.eval_toPlacedGate_ket hpg hct.2.2.1 (splitBasis n w m h x).1
      have hmat : ((⟨3, Cslib.Quantum.Gate.toffoli, ⟨![⟨c₁, hct.1⟩, ⟨c₂, hct.2.1⟩, ⟨t, hct.2.2.1⟩], by
          intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩⟩ :
          PlacedGate m).matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
            (splitBasis n w m h y).1 (splitBasis n w m h x).1 =
          if (splitBasis n w m h y).1 = Function.update (splitBasis n w m h x).1 ⟨t, hct.2.2.1⟩
              (xor ((splitBasis n w m h x).1 ⟨t, hct.2.2.1⟩)
                ((splitBasis n w m h x).1 ⟨c₁, hct.1⟩ && (splitBasis n w m h x).1 ⟨c₂, hct.2.1⟩))
          then 1 else 0 := by
        have hcol := congrArg (fun v : Qubits m => v.ofLp (splitBasis n w m h y).1) hket
        rw [PlacedGate.eval_ket_apply, ket_apply] at hcol
        simpa [List.getD_eq_getElem?_getD, hct.1, hct.2.1] using hcol
      rw [hmat]
      simp only [Bool.false_eq_true, ↓reduceIte]
      change (if (splitBasis n w m h y).1 = Function.update (splitBasis n w m h x).1 ⟨t, hct.2.2.1⟩
              (xor ((splitBasis n w m h x).1 ⟨t, hct.2.2.1⟩)
                ((splitBasis n w m h x).1 ⟨c₁, hct.1⟩ && (splitBasis n w m h x).1 ⟨c₂, hct.2.1⟩)) ∧
              (splitBasis n w m h y).2 = (splitBasis n w m h x).2
          then (1 : ℂ) else 0) = _
      split_ifs <;> simp_all
    · rw [dite_eq_right hct, dite_eq_right hct]; trivial
  | (true, _, _ :: _) => trivial
  | (false, _, _ :: _ :: _ :: _) => trivial

/-- Inductive tensor-product factorization of the translated circuit matrix:
    under `splitBasis`, `circuitMatrix (gs.filterMap (trGateCode? ...))` equals
    `(Circuit.matrix (Circuit.ofCodes m gs)) ⊗ (hPowMat (countH m gs))`. -/
theorem circuitMatrix_trGateCode_apply (n w m : ℕ) (h : n + w ≤ m) (gs : List GateCode)
    (y x : Basis (w + (m - w + 1))) :
    circuitMatrix (gs.filterMap (trGateCode? n w m h)) y x =
      (Circuit.matrix (Circuit.ofCodes m gs) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
        (splitBasis n w m h y).1 (splitBasis n w m h x).1 *
      hPowMat (countH m gs) (splitBasis n w m h y).2 (splitBasis n w m h x).2 := by
  induction gs generalizing y x with
  | nil =>
      simp only [List.filterMap_nil, circuitMatrix, Circuit.ofCodes_nil, Circuit.matrix_nil,
        countH, hPowMat_zero, Matrix.one_apply]
      by_cases hyx : y = x
      · subst hyx; simp
      · have hne : splitBasis n w m h y ≠ splitBasis n w m h x :=
          fun heq => hyx ((splitBasis n w m h).injective heq)
        simp only [hyx, ↓reduceIte]
        by_cases h1 : (splitBasis n w m h y).1 = (splitBasis n w m h x).1
        · have h2 : (splitBasis n w m h y).2 ≠ (splitBasis n w m h x).2 :=
            fun h2 => hne (Prod.ext h1 h2)
          simp [h1, h2]
        · simp [h1]
  | cons g gs ih =>
      have hsingle := trGateCode?_matrix_apply n w m h g
      cases htr : trGateCode? n w m h g with
      | none =>
          cases hpg : GateCode.toPlacedGate? m g with
          | none =>
              have hcount : countH m (g :: gs) = countH m gs := by
                match g, htr with
                | (true, t, []), htr =>
                    simp only [trGateCode?] at htr
                    by_cases ht : t < m
                    · simp [ht] at htr
                    · simp [countH, ht]
                | (true, _, _ :: _), _ => rfl
                | (false, _, _), _ => rfl
              simp only [List.filterMap_cons, htr, Circuit.ofCodes, hpg, hcount]
              exact ih y x
          | some pg =>
              have hbad := hsingle y x
              simp only [htr, hpg] at hbad
      | some ins =>
          cases hpg : GateCode.toPlacedGate? m g with
          | none =>
              have hbad := hsingle y x
              simp only [htr, hpg] at hbad
          | some pg =>
              simp only [List.filterMap_cons, htr, circuitMatrix, Matrix.mul_apply,
                Circuit.ofCodes, hpg, Circuit.matrix_cons]
              have hsum : ∀ z : Basis (w + (m - w + 1)),
                  circuitMatrix (gs.filterMap (trGateCode? n w m h)) y z * ins.matrix z x =
                    ((Circuit.matrix (Circuit.ofCodes m gs) : Matrix _ _ ℂ)
                        (splitBasis n w m h y).1 (splitBasis n w m h z).1 *
                      (pg.matrix : Matrix _ _ ℂ)
                        (splitBasis n w m h z).1 (splitBasis n w m h x).1) *
                    (hPowMat (countH m gs) (splitBasis n w m h y).2 (splitBasis n w m h z).2 *
                      (if g.1 then Cslib.Quantum.Gate.hadamardMatrix
                          (splitBasis n w m h z).2 (splitBasis n w m h x).2
                       else if (splitBasis n w m h z).2 = (splitBasis n w m h x).2 then 1 else 0)) := by
                intro z
                have hs := hsingle z x
                simp only [htr, hpg] at hs
                rw [ih y z, hs]
                ring
              simp_rw [hsum]
              rw [Fintype.sum_equiv (splitBasis n w m h) _
                (fun p : (Fin m → Bool) × Bool =>
                  ((Circuit.matrix (Circuit.ofCodes m gs) : Matrix _ _ ℂ)
                      (splitBasis n w m h y).1 p.1 *
                    (pg.matrix : Matrix _ _ ℂ) p.1 (splitBasis n w m h x).1) *
                  (hPowMat (countH m gs) (splitBasis n w m h y).2 p.2 *
                    (if g.1 then Cslib.Quantum.Gate.hadamardMatrix p.2 (splitBasis n w m h x).2
                     else if p.2 = (splitBasis n w m h x).2 then 1 else 0)))
                (fun _ => rfl)]
              rw [Fintype.sum_prod_type]
              have hfactor :
                  (∑ a : Fin m → Bool, ∑ b : Bool,
                    ((Circuit.matrix (Circuit.ofCodes m gs) : Matrix _ _ ℂ)
                        (splitBasis n w m h y).1 a *
                      (pg.matrix : Matrix _ _ ℂ) a (splitBasis n w m h x).1) *
                    (hPowMat (countH m gs) (splitBasis n w m h y).2 b *
                      (if g.1 then Cslib.Quantum.Gate.hadamardMatrix b (splitBasis n w m h x).2
                       else if b = (splitBasis n w m h x).2 then 1 else 0))) =
                  (∑ a : Fin m → Bool,
                    (Circuit.matrix (Circuit.ofCodes m gs) : Matrix _ _ ℂ)
                      (splitBasis n w m h y).1 a *
                    (pg.matrix : Matrix _ _ ℂ) a (splitBasis n w m h x).1) *
                  (∑ b : Bool,
                    hPowMat (countH m gs) (splitBasis n w m h y).2 b *
                    (if g.1 then Cslib.Quantum.Gate.hadamardMatrix b (splitBasis n w m h x).2
                     else if b = (splitBasis n w m h x).2 then 1 else 0)) := by
                rw [Finset.sum_mul_sum]
              rw [hfactor]
              have hleft :
                  (∑ a : Fin m → Bool,
                    (Circuit.matrix (Circuit.ofCodes m gs) : Matrix _ _ ℂ)
                      (splitBasis n w m h y).1 a *
                    (pg.matrix : Matrix _ _ ℂ) a (splitBasis n w m h x).1) =
                  ((Circuit.matrix (Circuit.ofCodes m gs) * pg.matrix :
                      Matrix.unitaryGroup (Fin m → Bool) ℂ) :
                      Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
                    (splitBasis n w m h y).1 (splitBasis n w m h x).1 := by
                have hcoe : ((Circuit.matrix (Circuit.ofCodes m gs) * pg.matrix :
                    Matrix.unitaryGroup (Fin m → Bool) ℂ) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) =
                    (Circuit.matrix (Circuit.ofCodes m gs) : Matrix _ _ ℂ) *
                    (pg.matrix : Matrix _ _ ℂ) := rfl
                rw [hcoe, Matrix.mul_apply]
              have hstep :
                  (∑ b : Bool,
                    hPowMat (countH m gs) (splitBasis n w m h y).2 b *
                    (if g.1 then Cslib.Quantum.Gate.hadamardMatrix b (splitBasis n w m h x).2
                     else if b = (splitBasis n w m h x).2 then 1 else 0)) =
                  hPowMat (countH m (g :: gs)) (splitBasis n w m h y).2 (splitBasis n w m h x).2 := by
                match g, htr with
                | (true, t, []), htr =>
                    simp only [trGateCode?] at htr
                    by_cases ht : t < m
                    · simp only [↓reduceIte, countH, ht, Nat.add_comm 1]
                      have hcomm : hPowMat (countH m gs) * Cslib.Quantum.Gate.hadamardMatrix =
                          Cslib.Quantum.Gate.hadamardMatrix * hPowMat (countH m gs) := by
                        unfold hPowMat; split_ifs <;> simp
                      have hm := congrFun (congrFun (hcomm.trans (hPowMat_mul_hadamard (countH m gs)))
                        (splitBasis n w m h y).2) (splitBasis n w m h x).2
                      simpa [Matrix.mul_apply] using hm
                    · simp [ht] at htr
                | (false, t, cs), _ =>
                    simp only [Bool.false_eq_true, ↓reduceIte, countH]
                    rw [Finset.sum_eq_single (splitBasis n w m h x).2]
                    · simp
                    · intro b _ hb; simp [hb]
                    · simp
              rw [hleft, hstep]
              rfl

/-- Action of `initXInstrs` on basis states: flips exactly the `wireEmb i` bits where `x[i] = true`. -/
lemma circuitMatrix_initXInstrs_apply (x : List Bool) (w m : ℕ) (h : x.length + w ≤ m)
    (y z : Basis (w + (m - w + 1))) :
    circuitMatrix (initXInstrs x w m h) y z =
      if y = (fun u => if hu : ∃ i : Fin x.length, wireEmb x.length w m h ⟨i.val, by omega⟩ = u
                        then xor (z u) (x[hu.choose]) else z u)
      then 1 else 0 := by
  have hfold : ∀ (l : List (Fin x.length)), l.Nodup → ∀ (y z : Basis (w + (m - w + 1))),
      circuitMatrix (l.filterMap fun i =>
        if x[i] then some (mkG2X (wireEmb x.length w m h ⟨i.val, by omega⟩)) else none) y z =
      if y = (fun u => if hu : ∃ i ∈ l, wireEmb x.length w m h ⟨i.val, by omega⟩ = u
                        then xor (z u) (x[hu.choose]) else z u)
      then 1 else 0 := by
    intro l
    induction l with
    | nil =>
        intro _ y z
        simp [circuitMatrix, Matrix.one_apply]
    | cons i l ih =>
        intro hl y z
        obtain ⟨hi_not, hl'⟩ := List.nodup_cons.mp hl
        simp only [List.filterMap_cons]
        cases hxi : x[i] with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [ih hl' y z]
            refine if_congr (Iff.of_eq (congrArg (y = ·) ?_)) rfl rfl
            funext u
            by_cases hu : ∃ j ∈ l, wireEmb x.length w m h ⟨j.val, by omega⟩ = u
            · have hu' : ∃ j ∈ i :: l, wireEmb x.length w m h ⟨j.val, by omega⟩ = u :=
                let ⟨j, hj, hjeq⟩ := hu; ⟨j, List.mem_cons_of_mem _ hj, hjeq⟩
              simp only [hu, hu', ↓reduceDIte]
              have hch_val : hu'.choose.val = hu.choose.val := by
                have hinj : (⟨hu'.choose.val, by omega⟩ : Fin m) = ⟨hu.choose.val, by omega⟩ :=
                  (wireEmb x.length w m h).injective (hu'.choose_spec.2.trans hu.choose_spec.2.symm)
                exact congrArg (Fin.val (n := m)) hinj
              simp only [Fin.getElem_fin, hch_val]
            · by_cases hui : wireEmb x.length w m h ⟨i.val, by omega⟩ = u
              · have hu' : ∃ j ∈ i :: l, wireEmb x.length w m h ⟨j.val, by omega⟩ = u :=
                  ⟨i, List.mem_cons_self .., hui⟩
                simp only [hu, hu', ↓reduceDIte]
                have hch_val : hu'.choose.val = i.val := by
                  have hinj : (⟨hu'.choose.val, by omega⟩ : Fin m) = ⟨i.val, by omega⟩ :=
                    (wireEmb x.length w m h).injective (hu'.choose_spec.2.trans hui.symm)
                  exact congrArg (Fin.val (n := m)) hinj
                have hxb : x[hu'.choose] = x[i] := by simp only [Fin.getElem_fin, hch_val]
                rw [hxb, hxi]; simp
              · have hu' : ¬ ∃ j ∈ i :: l, wireEmb x.length w m h ⟨j.val, by omega⟩ = u := by
                  rintro ⟨j, hj, hjeq⟩
                  rcases List.mem_cons.mp hj with rfl | hj
                  · exact hui hjeq
                  · exact hu ⟨j, hj, hjeq⟩
                simp only [hu, hu', ↓reduceDIte]
        | true =>
            simp only [↓reduceIte, circuitMatrix, Matrix.mul_apply]
            let wi : Fin (w + (m - w + 1)) := wireEmb x.length w m h ⟨i.val, by omega⟩
            let z' : Basis (w + (m - w + 1)) := Function.update z wi (!z wi)
            have hsum_z' : (∑ v : Basis (w + (m - w + 1)),
                circuitMatrix (l.filterMap fun j =>
                  if x[j] then some (mkG2X (wireEmb x.length w m h ⟨j.val, by omega⟩)) else none) y v *
                (mkG2X wi).matrix v z) =
                circuitMatrix (l.filterMap fun j =>
                  if x[j] then some (mkG2X (wireEmb x.length w m h ⟨j.val, by omega⟩)) else none) y z' := by
              rw [Finset.sum_eq_single z']
              · rw [mkG2X_matrix_apply]; simp [z']
              · intro v _ hv; rw [mkG2X_matrix_apply]; simp [z', hv]
              · simp
            rw [hsum_z']
            rw [ih hl' y z']
            refine if_congr (Iff.of_eq (congrArg (y = ·) ?_)) rfl rfl
            funext u
            by_cases hu : ∃ j ∈ l, wireEmb x.length w m h ⟨j.val, by omega⟩ = u
            · have hu' : ∃ j ∈ i :: l, wireEmb x.length w m h ⟨j.val, by omega⟩ = u :=
                let ⟨j, hj, hjeq⟩ := hu; ⟨j, List.mem_cons_of_mem _ hj, hjeq⟩
              have hne : u ≠ wi := by
                intro heq; obtain ⟨j, hj, hjeq⟩ := hu
                have hinj : (⟨j.val, by omega⟩ : Fin m) = ⟨i.val, by omega⟩ :=
                  (wireEmb x.length w m h).injective (hjeq.trans heq)
                have hji : j = i := Fin.ext (congrArg (Fin.val (n := m)) hinj)
                exact hi_not (hji ▸ hj)
              simp only [hu, hu', ↓reduceDIte]
              have hch_val : hu'.choose.val = hu.choose.val := by
                have hinj : (⟨hu'.choose.val, by omega⟩ : Fin m) = ⟨hu.choose.val, by omega⟩ :=
                  (wireEmb x.length w m h).injective (hu'.choose_spec.2.trans hu.choose_spec.2.symm)
                exact congrArg (Fin.val (n := m)) hinj
              have hxb : x[hu'.choose] = x[hu.choose] := by simp only [Fin.getElem_fin, hch_val]
              rw [hxb]; dsimp only [z']; rw [Function.update_of_ne hne]
            · by_cases hui : wi = u
              · subst hui
                have hu' : ∃ j ∈ i :: l, wireEmb x.length w m h ⟨j.val, by omega⟩ = wi :=
                  ⟨i, List.mem_cons_self .., rfl⟩
                simp only [hu, hu', ↓reduceDIte]
                have hch_val : hu'.choose.val = i.val := by
                  have hinj : (⟨hu'.choose.val, by omega⟩ : Fin m) = ⟨i.val, by omega⟩ :=
                    (wireEmb x.length w m h).injective hu'.choose_spec.2
                  exact congrArg (Fin.val (n := m)) hinj
                have hxb : x[hu'.choose] = x[i] := by simp only [Fin.getElem_fin, hch_val]
                rw [hxb, hxi]; dsimp only [z']; rw [Function.update_self]; simp
              · have hu' : ¬ ∃ j ∈ i :: l, wireEmb x.length w m h ⟨j.val, by omega⟩ = u := by
                  rintro ⟨j, hj, hjeq⟩
                  rcases List.mem_cons.mp hj with rfl | hj
                  · exact hui hjeq
                  · exact hu ⟨j, hj, hjeq⟩
                simp only [hu, hu', ↓reduceDIte]
                dsimp only [z']; rw [Function.update_of_ne (Ne.symm hui)]
  have hfin := hfold (List.finRange x.length) (List.nodup_finRange x.length) y z
  simpa [initXInstrs, List.mem_finRange] using hfin

/-- `toVerifierG2 V x` applied to initial basis state `initialState p` after `initXInstrs` puts
    `glue (V.witnessQubits n) p (inputState m x)` on the main wires and `false` on `hAnc`. -/
lemma splitBasis_initX_initialState (V : UniformVerifierFamily) (x : List Bool)
    (p : (toVerifierG2 V x).Proof) :
    let n := x.length
    let w := V.witnessLength n
    let m := V.width n
    let h := V.add_witnessLength_le n
    splitBasis n w m h
      (fun u => if hu : ∃ i : Fin n, wireEmb n w m h ⟨i.val, by omega⟩ = u
                then xor ((toVerifierG2 V x).initialState p u) (x[hu.choose])
                else (toVerifierG2 V x).initialState p u) =
      (glue (V.witnessQubits n) p (inputState m x), false) := by
  intro n w m h
  have hcast : ∀ {a b : Fin (w + (m - w + 1))} (heq : a = b) (v : Bool),
      (@Eq.rec (Fin (w + (m - w + 1))) a (fun _ _ => Bool) v b heq) = v := by
    rintro _ _ rfl _; rfl
  apply Prod.ext
  · funext j
    simp only [splitBasis, Equiv.coe_fn_mk]
    by_cases hjn : j.val < n
    · have hex : ∃ i : Fin n, wireEmb n w m h ⟨i.val, by omega⟩ = wireEmb n w m h j :=
        ⟨⟨j.val, hjn⟩, rfl⟩
      simp only [hex, ↓reduceDIte]
      have hch_val : hex.choose.val = j.val :=
        congrArg Fin.val ((wireEmb n w m h).injective hex.choose_spec)
      have hxb : x[hex.choose] = x[j.val]'hjn := by
        simp only [Fin.getElem_fin, hch_val]
      rw [hxb]
      have hinit : (toVerifierG2 V x).initialState p (wireEmb n w m h j) = false := by
        have hval : (wireEmb n w m h j).val = j.val + w := by simp [wireEmb, permIdx, hjn]
        have hge : ¬ (wireEmb n w m h j).val < (toVerifierG2 V x).proofQubits := by
          change ¬ _ < w; omega
        unfold Verifier.initialState Fin.append Fin.addCases
        simp only [hge, ↓reduceDIte]
        exact hcast _ false
      rw [hinit, Bool.false_xor]
      have hnotw : ∀ a : Fin w, V.witnessQubits n a ≠ j := by
        intro a ha
        have hval := congrArg Fin.val ha
        simp only [UniformVerifierFamily.witnessQubits, blockEmb_apply_val] at hval
        omega
      rw [glue_of_not (V.witnessQubits n) p (inputState m x) hnotw]
      simp [inputState, List.getElem?_eq_getElem hjn]
    · have hnex : ¬ ∃ i : Fin n, wireEmb n w m h ⟨i.val, by omega⟩ = wireEmb n w m h j := by
        rintro ⟨i, hi⟩
        have hval := congrArg Fin.val ((wireEmb n w m h).injective hi)
        exact hjn (hval ▸ i.isLt)
      simp only [hnex, ↓reduceDIte]
      by_cases hjw : j.val < n + w
      · let a : Fin w := ⟨j.val - n, by omega⟩
        have hja : V.witnessQubits n a = j := by
          apply Fin.ext
          simp only [UniformVerifierFamily.witnessQubits, blockEmb_apply_val, a]
          omega
        rw [← hja, glue_apply_emb (V.witnessQubits n) p (inputState m x) a]
        have hval : (wireEmb n w m h (V.witnessQubits n a)).val = a.val := by
          have hja_val : (V.witnessQubits n a).val = j.val := congrArg Fin.val hja
          simp [wireEmb, permIdx, hja_val, hjn, hjw, a]
        have hlt : (wireEmb n w m h (V.witnessQubits n a)).val < (toVerifierG2 V x).proofQubits := by
          change _ < w; omega
        unfold Verifier.initialState Fin.append Fin.addCases
        rw [dite_eq_left hlt]
        exact congrArg p (Fin.ext hval)
      · have hnotw : ∀ a : Fin w, V.witnessQubits n a ≠ j := by
          intro a ha
          have hval := congrArg Fin.val ha
          simp only [UniformVerifierFamily.witnessQubits, blockEmb_apply_val] at hval
          omega
        rw [glue_of_not (V.witnessQubits n) p (inputState m x) hnotw]
        have hinit : (toVerifierG2 V x).initialState p (wireEmb n w m h j) = false := by
          have hval : (wireEmb n w m h j).val = j.val := by simp [wireEmb, permIdx, hjn, hjw]
          have hge : ¬ (wireEmb n w m h j).val < (toVerifierG2 V x).proofQubits := by
            change ¬ _ < w; omega
          unfold Verifier.initialState Fin.append Fin.addCases
          simp only [hge, ↓reduceDIte]
          exact hcast _ false
        rw [hinit]
        simp [inputState, List.getElem?_eq_none (by omega : x.length ≤ j.val)]
  · simp only [splitBasis, Equiv.coe_fn_mk]
    have hnex : ¬ ∃ i : Fin n, wireEmb n w m h ⟨i.val, by omega⟩ = hAncWire n w m h := by
      rintro ⟨i, hi⟩; exact wireEmb_ne_hAnc n w m h _ hi
    simp only [hnex, ↓reduceDIte]
    have hge : ¬ (hAncWire n w m h).val < (toVerifierG2 V x).proofQubits := by
      change ¬ (hAncWire n w m h).val < w; simp [hAncWire]; omega
    unfold Verifier.initialState Fin.append Fin.addCases
    simp only [hge, ↓reduceDIte]
    exact hcast _ false

/-- **Exact Acceptance Probability Identity**: for every pure state `ψ : Qubits (V.witnessLength |x|)`,
    the quadratic form `⟨ψ, E_{V_G2} ψ⟩.re` equals `V.acceptProb x ψ` identically! -/
theorem toVerifierG2_acceptProb_eq (V : UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) :
    (star ψ.ofLp ⬝ᵥ ((toVerifierG2 V x).acceptanceOperator *ᵥ ψ.ofLp)).re =
      V.acceptProb x ψ := by
  classical
  let n := x.length
  let w := V.witnessLength n
  let m := V.width n
  let h := V.add_witnessLength_le n
  let VG := toVerifierG2 V x
  let ψv : VG.Proof → ℂ := ψ.ofLp
  let C := Circuit.ofCodes m (V.gates n)
  let Φ : Qubits m := C.eval (embedState (V.witnessQubits n) (inputState m x) ψ)
  have hUV : ∀ y : VG.Wire,
      ((VG.unitary * VG.ancillaZero) *ᵥ ψv) y =
        Φ.ofLp (splitBasis n w m h y).1 *
        hPowMat (countH m (V.gates n)) (splitBasis n w m h y).2 false := by
    intro y
    rw [← Matrix.mulVec_mulVec]
    let ancVec : VG.Wire → ℂ := VG.ancillaZero *ᵥ ψv
    change (VG.unitary *ᵥ ancVec) y = _
    have hsplit : VG.unitary =
        (circuitMatrix ((V.gates n).filterMap (trGateCode? n w m h)) : Matrix VG.Wire VG.Wire ℂ) *
        (circuitMatrix (initXInstrs x w m h) : Matrix VG.Wire VG.Wire ℂ) := by
      have hcc : ∀ (l₁ l₂ : List (Instr gatesG2 (w + (m - w + 1)))),
          circuitMatrix (l₁ ++ l₂) = circuitMatrix l₂ * circuitMatrix l₁ := by
        intro l₁ l₂
        induction l₁ with
        | nil => simp [circuitMatrix]
        | cons g gs ih => simp [circuitMatrix, ih, Matrix.mul_assoc]
      exact hcc (initXInstrs x w m h) ((V.gates n).filterMap (trGateCode? n w m h))
    rw [hsplit, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    have hstep1 : ∀ z : VG.Wire,
        (circuitMatrix (initXInstrs x w m h) *ᵥ ancVec) z =
          if (splitBasis n w m h z).2 = false then
            (embedState (V.witnessQubits n) (inputState m x) ψ).ofLp (splitBasis n w m h z).1
          else 0 := by
      intro z
      simp only [ancVec, VG, Verifier.ancillaZero, Matrix.mulVec, dotProduct, ψv]
      have hmat : ∀ (u : (toVerifierG2 V x).Wire) (p : (toVerifierG2 V x).Proof),
          (Matrix.of (fun (w' : (toVerifierG2 V x).Wire) (p' : (toVerifierG2 V x).Proof) =>
            if w' = (toVerifierG2 V x).initialState p' then (1 : ℂ) else 0)) u p =
          if u = (toVerifierG2 V x).initialState p then (1 : ℂ) else 0 :=
        fun u p => Matrix.of_apply _ u p
      have hinner : ∀ p : VG.Proof,
          (∑ u : VG.Wire,
            circuitMatrix (initXInstrs x w m h) z u *
              (if u = (toVerifierG2 V x).initialState p then (1 : ℂ) else 0) * ψ.ofLp p) =
          (if splitBasis n w m h z = (glue (V.witnessQubits n) p (inputState m x), false)
            then ψ.ofLp p else 0) := by
        intro p
        have hsum1 : (∑ u : VG.Wire,
            circuitMatrix (initXInstrs x w m h) z u *
              (if u = (toVerifierG2 V x).initialState p then (1 : ℂ) else 0) * ψ.ofLp p) =
            circuitMatrix (initXInstrs x w m h) z ((toVerifierG2 V x).initialState p) * ψ.ofLp p := by
          rw [Finset.sum_eq_single ((toVerifierG2 V x).initialState p)]
          · simp
          · intro u _ hu; simp [hu]
          · simp
        have hcm := circuitMatrix_initXInstrs_apply x w m h z ((toVerifierG2 V x).initialState p)
        refine hsum1.trans ((congrArg (· * ψ.ofLp p) hcm).trans ?_)
        have heq_iff :
            (z = fun u => if hu : ∃ i : Fin n, wireEmb n w m h ⟨i.val, by omega⟩ = u
                          then xor ((toVerifierG2 V x).initialState p u) (x[hu.choose])
                          else (toVerifierG2 V x).initialState p u) ↔
            splitBasis n w m h z = (glue (V.witnessQubits n) p (inputState m x), false) := by
          rw [← splitBasis_initX_initialState V x p]
          exact (splitBasis n w m h).injective.eq_iff.symm
        by_cases hcond : splitBasis n w m h z = (glue (V.witnessQubits n) p (inputState m x), false)
        · exact (congrArg (· * ψv p) (if_pos (heq_iff.mpr hcond))).trans ((one_mul (ψv p)).trans (if_pos hcond).symm)
        · exact (congrArg (· * ψv p) (if_neg (mt heq_iff.mp hcond))).trans ((zero_mul (ψv p)).trans (if_neg hcond).symm)
      have hsum_eq :
          (∑ u : VG.Wire,
            circuitMatrix (initXInstrs x w m h) z u *
              ∑ p : VG.Proof,
                (Matrix.of (fun (w' : (toVerifierG2 V x).Wire) (p' : (toVerifierG2 V x).Proof) =>
                  if w' = (toVerifierG2 V x).initialState p' then (1 : ℂ) else 0)) u p * ψ.ofLp p) =
          ∑ p : VG.Proof, ∑ u : VG.Wire,
            circuitMatrix (initXInstrs x w m h) z u *
              (if u = (toVerifierG2 V x).initialState p then (1 : ℂ) else 0) * ψ.ofLp p := by
        refine (Finset.sum_congr rfl fun u _ => ?_).trans Finset.sum_comm
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hmat u p, mul_assoc]
      refine hsum_eq.trans ((Finset.sum_congr rfl fun p _ => hinner p).trans ?_)
      by_cases hb : (splitBasis n w m h z).2 = false
      · simp only [hb, ↓reduceIte, Prod.ext_iff, and_true]
        rw [embedState_apply]
        by_cases ha : AgreeOff (V.witnessQubits n) (splitBasis n w m h z).1 (inputState m x)
        · simp only [ha, ↓reduceIte]
          refine (Finset.sum_eq_single (((splitBasis n w m h z).1 ∘ V.witnessQubits n : VG.Proof)) ?_ ?_).trans ?_
          · intro p _ hp
            have hne : (splitBasis n w m h z).1 ≠ glue (V.witnessQubits n) p (inputState m x) := by
              intro heq; apply hp; exact funext fun i => (congrFun (glue_comp (V.witnessQubits n) p (inputState m x)) i).symm.trans (by rw [← heq]; rfl)
            exact if_neg hne
          · simp
          · exact if_pos (glue_comp_of_agreeOff ha).symm
        · simp only [ha, ↓reduceIte]
          refine Finset.sum_eq_zero fun p _ => ?_
          have hne : (splitBasis n w m h z).1 ≠ glue (V.witnessQubits n) p (inputState m x) := by
            intro heq; exact ha (heq ▸ agreeOff_glue _ _ _)
          exact if_neg hne
      · rw [ite_eq_right hb]
        refine Finset.sum_eq_zero fun p _ => ?_
        have hne : splitBasis n w m h z ≠ (glue (V.witnessQubits n) p (inputState m x), false) :=
          fun heq => hb (congrArg Prod.snd heq)
        exact if_neg hne
    have hsum_step : (∑ z : VG.Wire,
        (circuitMatrix ((V.gates n).filterMap (trGateCode? n w m h)) : Matrix VG.Wire VG.Wire ℂ) y z *
        (circuitMatrix (initXInstrs x w m h) *ᵥ ancVec) z) =
        ∑ z : Basis (w + (m - w + 1)),
          (Circuit.matrix C : Matrix _ _ ℂ) (splitBasis n w m h y).1 (splitBasis n w m h z).1 *
          hPowMat (countH m (V.gates n)) (splitBasis n w m h y).2 (splitBasis n w m h z).2 *
          (if (splitBasis n w m h z).2 = false then
            (embedState (V.witnessQubits n) (inputState m x) ψ).ofLp (splitBasis n w m h z).1
          else 0) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hstep1 z]
      congr 1
      exact circuitMatrix_trGateCode_apply n w m h (V.gates n) y z
    refine hsum_step.trans ?_
    rw [Fintype.sum_equiv (splitBasis n w m h) _
      (fun p : (Fin m → Bool) × Bool =>
        (Circuit.matrix C : Matrix _ _ ℂ) (splitBasis n w m h y).1 p.1 *
        hPowMat (countH m (V.gates n)) (splitBasis n w m h y).2 p.2 *
        (if p.2 = false then (embedState (V.witnessQubits n) (inputState m x) ψ).ofLp p.1 else 0))
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, mul_zero, zero_add]
    have hmul : ∀ a : Fin m → Bool,
        (Circuit.matrix C : Matrix _ _ ℂ) (splitBasis n w m h y).1 a *
        hPowMat (countH m (V.gates n)) (splitBasis n w m h y).2 false *
        (embedState (V.witnessQubits n) (inputState m x) ψ).ofLp a =
        ((Circuit.matrix C : Matrix _ _ ℂ) (splitBasis n w m h y).1 a *
          (embedState (V.witnessQubits n) (inputState m x) ψ).ofLp a) *
        hPowMat (countH m (V.gates n)) (splitBasis n w m h y).2 false := fun _ => by ring
    simp_rw [hmul, ← Finset.sum_mul]
    congr 1
  have hquad : (star ψv ⬝ᵥ (VG.acceptanceOperator *ᵥ ψv)).re =
      ∑ y : VG.Wire, if y VG.output then ‖((VG.unitary * VG.ancillaZero) *ᵥ ψv) y‖ ^ 2 else 0 := by
    let u := (VG.unitary * VG.ancillaZero) *ᵥ ψv
    have hE : VG.acceptanceOperator =
        (VG.unitary * VG.ancillaZero)ᴴ * (VG.acceptProjector * (VG.unitary * VG.ancillaZero)) := by
      simp [Verifier.acceptanceOperator, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hmul : VG.acceptanceOperator *ᵥ ψv =
        (VG.unitary * VG.ancillaZero)ᴴ *ᵥ (VG.acceptProjector *ᵥ u) := by
      rw [hE, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hmul]
    have hdot : star ψv ⬝ᵥ ((VG.unitary * VG.ancillaZero)ᴴ *ᵥ (VG.acceptProjector *ᵥ u)) =
        star u ⬝ᵥ (VG.acceptProjector *ᵥ u) := by
      rw [Matrix.dotProduct_mulVec]
      have hstar : star u = star ψv ᵥ* (VG.unitary * VG.ancillaZero)ᴴ := by
        simp only [u, Matrix.star_mulVec]
      rw [hstar]
    rw [hdot]
    simp only [dotProduct, Verifier.acceptProjector, Matrix.mulVec_diagonal, Pi.star_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y VG.output = true
    · simp only [hy, ↓reduceIte, one_mul, RCLike.star_def, Complex.conj_mul']
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    · simp [hy]
  change (star ψv ⬝ᵥ (VG.acceptanceOperator *ᵥ ψv)).re = _
  rw [hquad]
  simp_rw [hUV, norm_mul, mul_pow]
  have hsum_eq :
      (∑ y : VG.Wire,
        if y VG.output = true then
          ‖Φ.ofLp (splitBasis n w m h y).1‖ ^ 2 *
          ‖hPowMat (countH m (V.gates n)) (splitBasis n w m h y).2 false‖ ^ 2
        else 0) =
      ∑ p : (Fin m → Bool) × Bool,
        if p.1 ⟨0, V.width_pos n⟩ = true then
          ‖Φ.ofLp p.1‖ ^ 2 * ‖hPowMat (countH m (V.gates n)) p.2 false‖ ^ 2
        else 0 :=
    Fintype.sum_equiv (splitBasis n w m h) _ _ (fun _ => rfl)
  rw [hsum_eq, Fintype.sum_prod_type]
  have hrow : ∀ a : Fin m → Bool,
      (∑ b : Bool, if a ⟨0, V.width_pos n⟩ = true then
          ‖Φ.ofLp a‖ ^ 2 * ‖hPowMat (countH m (V.gates n)) b false‖ ^ 2 else 0) =
      if a ⟨0, V.width_pos n⟩ = true then ‖Φ.ofLp a‖ ^ 2 else 0 := by
    intro a
    by_cases ha : a ⟨0, V.width_pos n⟩ = true
    · simp only [ha, ↓reduceIte, ← Finset.mul_sum, hPowMat_col_norm_sq, mul_one]
    · simp [ha]
  simp_rw [hrow]
  rw [UniformVerifierFamily.acceptProb, measureProb, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (mem_accepting (V.width_pos n)).symm

lemma toVerifierG2_acceptsSomeProof (V : UniformVerifierFamily) (x : List Bool) {c : ℝ}
    (h : ∃ ψ : Qubits (V.witnessLength x.length), ‖ψ‖ = 1 ∧ c ≤ V.acceptProb x ψ) :
    (toVerifierG2 V x).AcceptsSomeProof c := by
  rw [QMC.QMA.GateCompilers.acceptsSomeProof_iff_rayleigh]
  obtain ⟨ψ, hψ, hc⟩ := h
  refine ⟨ψ.ofLp, ?_, ?_⟩
  · have hsq := EuclideanSpace.norm_sq_eq ψ
    rw [hψ, one_pow] at hsq
    exact hsq.symm
  · exact (toVerifierG2_acceptProb_eq V x ψ).symm ▸ hc

lemma toVerifierG2_acceptsAllProofsAtMost (V : UniformVerifierFamily) (x : List Bool) {s : ℝ}
    (h : ∀ ψ : Qubits (V.witnessLength x.length), ‖ψ‖ = 1 → V.acceptProb x ψ ≤ s) :
    (toVerifierG2 V x).AcceptsAllProofsAtMost s := by
  rw [QMC.QMA.GateCompilers.acceptsAllProofsAtMost_iff_rayleigh]
  intro v hv
  let ψ : Qubits (V.witnessLength x.length) := WithLp.toLp 2 v
  have hψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; exact hv
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq
  have hle := h ψ hψ
  exact (toVerifierG2_acceptProb_eq V x ψ).symm ▸ hle

/-! ### Polynomial-Time Encoding of `toVerifierG2 V x` -/

/-- Pure computable predicate matching when `trGateCode? n w m h g` returns `some`. -/
def trGateCodeValid (m : ℕ) (g : GateCode) : Bool :=
  let h := g.1
  let t := g.2.1
  let cs := g.2.2
  if h then decide (cs.length = 0 ∧ t < m)
  else if cs.length = 0 then decide (t < m)
  else if cs.length = 1 then
    let c := cs.getD 0 0
    decide (c < m ∧ t < m ∧ c ≠ t)
  else if cs.length = 2 then
    let c₁ := cs.getD 0 0
    let c₂ := cs.getD 1 0
    decide (c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t)
  else false

/-- Pure computable encoding of one `GateCode` as a `gatesG2` instruction code. -/
def trGateCodeEnc (n w m : ℕ) (g : GateCode) : List Bool :=
  let h := g.1
  let t := g.2.1
  let cs := g.2.2
  if h then
    if cs.length = 0 ∧ t < m then encNat 3 ++ encNat (permIdx n w t) ++ encNat m else []
  else if cs.length = 0 then
    if t < m then encNat 0 ++ encNat (permIdx n w t) else []
  else if cs.length = 1 then
    let c := cs.getD 0 0
    if c < m ∧ t < m ∧ c ≠ t then
      encNat 1 ++ encNat (permIdx n w c) ++ encNat (permIdx n w t)
    else []
  else if cs.length = 2 then
    let c₁ := cs.getD 0 0
    let c₂ := cs.getD 1 0
    if c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t then
      encNat 2 ++ encNat (permIdx n w c₁) ++ encNat (permIdx n w c₂) ++ encNat (permIdx n w t)
    else []
  else []

/-- Pure computable encoding of `initXInstrs` from `x : List Bool`. -/
def initXEnc (x : List Bool) (w : ℕ) : List Bool :=
  (x.zipIdx).flatMap fun p => if p.1 then encNat 0 ++ encNat (p.2 + w) else []

/-- Pure computable encoding of `toVerifierG2 V x`. -/
def trVerifierCode (V : UniformVerifierFamily) (x : List Bool) : List Bool :=
  let n := x.length
  let w := V.witnessLength n
  let m := V.width n
  let gs := V.gates n
  let nInit := x.count true
  let nMain := gs.countP (trGateCodeValid m)
  encNat w ++ encNat (m - w + 1) ++ encNat (permIdx n w 0) ++
    encNat (nInit + nMain) ++ initXEnc x w ++ gs.flatMap (trGateCodeEnc n w m)

lemma mkG2X_encode {N : ℕ} (u : Fin N) :
    (mkG2X u).encode = encNat 0 ++ encNat u.val := by
  simp only [mkG2X, Instr.encode, gatesG2, gateX, List.get_eq_getElem, List.getElem_cons_zero,
    List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]; rfl

lemma mkG2CNOT_encode {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    (mkG2CNOT c t hct).encode = encNat 1 ++ encNat c.val ++ encNat t.val := by
  simp only [mkG2CNOT, Instr.encode, gatesG2, gateCNOT, List.get_eq_getElem, List.getElem_cons_succ,
    List.getElem_cons_zero, List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]; rfl

lemma mkG2Toffoli_encode {N : ℕ} (c₁ c₂ t : Fin N) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    (mkG2Toffoli c₁ c₂ t h12 h1t h2t).encode =
      encNat 2 ++ encNat c₁.val ++ encNat c₂.val ++ encNat t.val := by
  simp only [mkG2Toffoli, Instr.encode, gatesG2, gateToffoli, List.get_eq_getElem,
    List.getElem_cons_succ, List.getElem_cons_zero, List.ofFn_succ, List.ofFn_zero,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]; rfl

lemma mkG2HH_encode {N : ℕ} (u v : Fin N) (huv : u ≠ v) :
    (mkG2HH u v huv).encode = encNat 3 ++ encNat u.val ++ encNat v.val := by
  simp only [mkG2HH, Instr.encode, gatesG2, gateHH, List.get_eq_getElem, List.getElem_cons_succ,
    List.getElem_cons_zero, List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]; rfl

lemma trGateCode?_encode (n w m : ℕ) (h : n + w ≤ m) (g : GateCode) :
    ((trGateCode? n w m h g).map Instr.encode).getD [] = trGateCodeEnc n w m g := by
  rcases g with ⟨bh, t, cs⟩
  cases bh with
  | true =>
    cases cs with
    | nil =>
      by_cases ht : t < m
      · simp [trGateCode?, trGateCodeEnc, mkG2HH_encode, wireEmb, hAncWire, ht]; rfl
      · simp [trGateCode?, trGateCodeEnc, ht]
    | cons _ _ =>
      simp [trGateCode?, trGateCodeEnc]
  | false =>
    cases cs with
    | nil =>
      by_cases ht : t < m
      · simp [trGateCode?, trGateCodeEnc, mkG2X_encode, wireEmb, ht]; rfl
      · simp [trGateCode?, trGateCodeEnc, ht]
    | cons c cs₁ =>
      cases cs₁ with
      | nil =>
        by_cases hct : c < m ∧ t < m ∧ c ≠ t
        · simp [trGateCode?, trGateCodeEnc, mkG2CNOT_encode, wireEmb, hct]; rfl
        · simp [trGateCode?, trGateCodeEnc, hct]
      | cons c₂ cs₂ =>
        cases cs₂ with
        | nil =>
          by_cases hct : c < m ∧ c₂ < m ∧ t < m ∧ c ≠ c₂ ∧ c ≠ t ∧ c₂ ≠ t
          · simp [trGateCode?, trGateCodeEnc, mkG2Toffoli_encode, wireEmb, hct]; rfl
          · simp [trGateCode?, trGateCodeEnc, hct]
        | cons _ _ =>
          simp [trGateCode?, trGateCodeEnc]

lemma trGateCode?_isSome_eq (n w m : ℕ) (h : n + w ≤ m) (g : GateCode) :
    (trGateCode? n w m h g).isSome = trGateCodeValid m g := by
  rcases g with ⟨bh, t, cs⟩
  cases bh with
  | true =>
    cases cs with
    | nil => by_cases ht : t < m <;> simp [trGateCode?, trGateCodeValid, ht]
    | cons _ _ => simp [trGateCode?, trGateCodeValid]
  | false =>
    cases cs with
    | nil => by_cases ht : t < m <;> simp [trGateCode?, trGateCodeValid, ht]
    | cons c cs₁ =>
      cases cs₁ with
      | nil => by_cases hct : c < m ∧ t < m ∧ c ≠ t <;> simp [trGateCode?, trGateCodeValid, hct]
      | cons c₂ cs₂ =>
        cases cs₂ with
        | nil =>
          by_cases hct : c < m ∧ c₂ < m ∧ t < m ∧ c ≠ c₂ ∧ c ≠ t ∧ c₂ ≠ t <;>
            simp [trGateCode?, trGateCodeValid, hct]
        | cons _ _ => simp [trGateCode?, trGateCodeValid]

lemma trGateCode?_length (n w m : ℕ) (h : n + w ≤ m) (gs : List GateCode) :
    (gs.filterMap (trGateCode? n w m h)).length = gs.countP (trGateCodeValid m) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.filterMap_cons, List.countP_cons, ← trGateCode?_isSome_eq n w m h g]
      cases trGateCode? n w m h g <;> simp [ih]

lemma trGateCode?_flatMap_encode (n w m : ℕ) (h : n + w ≤ m) (gs : List GateCode) :
    (gs.filterMap (trGateCode? n w m h)).flatMap Instr.encode =
      gs.flatMap (trGateCodeEnc n w m) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      have h1 := trGateCode?_encode n w m h g
      simp only [List.filterMap_cons, List.flatMap_cons]
      cases htr : trGateCode? n w m h g with
      | none =>
          rw [htr] at h1
          simp only [Option.map_none, Option.getD_none] at h1
          rw [← h1, List.nil_append, ih]
      | some ins =>
          rw [htr] at h1
          simp only [Option.map_some, Option.getD_some] at h1
          rw [← h1, List.flatMap_cons, ih]

lemma initXInstrs_length (x : List Bool) (w m : ℕ) (h : x.length + w ≤ m) :
    (initXInstrs x w m h).length = x.count true := by
  unfold initXInstrs
  have h1 : ∀ (l : List (Fin x.length)),
      (l.filterMap fun i =>
        if x[i] then some (mkG2X (wireEmb x.length w m h ⟨i.val, by omega⟩)) else none).length =
      (l.map fun i => x[i]).count true := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
        simp only [List.filterMap_cons, List.map_cons, List.count_cons]
        cases hxi : x[i]
        · simpa [Fin.getElem_fin] using ih
        · simpa [Fin.getElem_fin] using ih
  have hmap : (List.finRange x.length).map (fun i => x[i]) = x := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2; simp
  rw [h1, hmap]

lemma initXInstrs_flatMap_encode (x : List Bool) (w m : ℕ) (h : x.length + w ≤ m) :
    (initXInstrs x w m h).flatMap Instr.encode = initXEnc x w := by
  unfold initXInstrs initXEnc
  have hzip : x.zipIdx = (List.finRange x.length).map fun i => (x[i], i.val) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_finRange]
      simp
  rw [hzip, List.flatMap_map]
  have hgen : ∀ (l : List (Fin x.length)),
      (l.filterMap fun i =>
        if x[i] then some (mkG2X (wireEmb x.length w m h ⟨i.val, by omega⟩)) else none).flatMap
        Instr.encode =
      l.flatMap fun i => if x[i] then encNat 0 ++ encNat (i.val + w) else [] := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
        simp only [List.filterMap_cons, List.flatMap_cons]
        cases hxi : x[i]
        · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, ih]
        · simp only [↓reduceIte, List.flatMap_cons, mkG2X_encode, ih]
          have hw : (wireEmb x.length w m h ⟨i.val, by omega⟩).val = i.val + w := by
            simp [wireEmb, permIdx, i.isLt]
          rw [hw]
  exact hgen (List.finRange x.length)

/-- `trVerifierCode V x` equals `(toVerifierG2 V x).encode` identically for every `x`. -/
theorem trVerifierCode_eq_encode (V : UniformVerifierFamily) (x : List Bool) :
    trVerifierCode V x = (toVerifierG2 V x).encode := by
  simp only [trVerifierCode, Verifier.encode, encodeGates, toVerifierG2, List.length_append,
    List.flatMap_append, initXInstrs_length, trGateCode?_length, initXInstrs_flatMap_encode,
    trGateCode?_flatMap_encode, wireEmb, Function.Embedding.coeFn_mk, List.append_assoc]
  rfl

/-- `encNat k = List.replicate k true ++ [false]` is `ComputableInPolyTime` from `encUnary` to `encList encBool`. -/
lemma computableInPolyTime_encNat_list :
    ComputableInPolyTime encNat encUnary (encList encBool) := by
  unfold encNat
  exact (ComputableInPolyTime.listAppend encBool).comp
    ((ComputableInPolyTime.replicate (encA := encBool) ComputableInPolyTime.id'
      (ComputableInPolyTime.const true)).prod (ComputableInPolyTime.const [false]))

lemma computableInPolyTime_encNat_bits :
    ComputableInPolyTime encNat encUnary encBits :=
  (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp computableInPolyTime_encNat_list

lemma computableInPolyTime_permIdx :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => permIdx p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold permIdx; fun_prop

lemma computableInPolyTime_trGateCodeValid :
    ComputableInPolyTime (fun p : ℕ × GateCode => trGateCodeValid p.1 p.2)
      (encPair encUnary encGateCode) encBool := by
  unfold trGateCodeValid
  fun_prop

lemma computableInPolyTime_trGateCodeEnc :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × GateCode => trGateCodeEnc p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encGateCode) (encList encBool) := by
  let E := encPair (encPair (encPair encUnary encUnary) encUnary) encGateCode
  have hn : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode => p.1.1.1) E encUnary := by fun_prop
  have hw : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode => p.1.1.2) E encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode => p.1.2) E encUnary := by fun_prop
  have hh : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode => p.2.1) E encBool := by fun_prop
  have ht : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode => p.2.2.1) E encUnary := by fun_prop
  have hcs : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode => p.2.2.2) E (encList encUnary) := by fun_prop
  have hlen : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode => p.2.2.2.length) E encUnary := by fun_prop
  have hc0 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode => p.2.2.2.getD 0 0) E encUnary := by fun_prop
  have hc1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode => p.2.2.2.getD 1 0) E encUnary := by fun_prop
  have hpt : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode => permIdx p.1.1.1 p.1.1.2 p.2.2.1) E encUnary :=
    computableInPolyTime_permIdx.comp ((hn.prod hw).prod ht)
  have hpc0 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode => permIdx p.1.1.1 p.1.1.2 (p.2.2.2.getD 0 0)) E encUnary :=
    computableInPolyTime_permIdx.comp ((hn.prod hw).prod hc0)
  have hpc1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode => permIdx p.1.1.1 p.1.1.2 (p.2.2.2.getD 1 0)) E encUnary :=
    computableInPolyTime_permIdx.comp ((hn.prod hw).prod hc1)
  let app := ComputableInPolyTime.listAppend encBool
  let eN := computableInPolyTime_encNat_list
  have h1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode =>
      encNat 3 ++ encNat (permIdx p.1.1.1 p.1.1.2 p.2.2.1) ++ encNat p.1.2) E (encList encBool) :=
    app.comp ((app.comp ((ComputableInPolyTime.const (encNat 3)).prod (eN.comp hpt))).prod (eN.comp hm))
  have h2 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode =>
      encNat 0 ++ encNat (permIdx p.1.1.1 p.1.1.2 p.2.2.1)) E (encList encBool) :=
    app.comp ((ComputableInPolyTime.const (encNat 0)).prod (eN.comp hpt))
  have h3 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode =>
      encNat 1 ++ encNat (permIdx p.1.1.1 p.1.1.2 (p.2.2.2.getD 0 0)) ++
        encNat (permIdx p.1.1.1 p.1.1.2 p.2.2.1)) E (encList encBool) :=
    app.comp ((app.comp ((ComputableInPolyTime.const (encNat 1)).prod (eN.comp hpc0))).prod (eN.comp hpt))
  have h4 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode =>
      encNat 2 ++ encNat (permIdx p.1.1.1 p.1.1.2 (p.2.2.2.getD 0 0)) ++
        encNat (permIdx p.1.1.1 p.1.1.2 (p.2.2.2.getD 1 0)) ++
        encNat (permIdx p.1.1.1 p.1.1.2 p.2.2.1)) E (encList encBool) :=
    app.comp ((app.comp ((app.comp ((ComputableInPolyTime.const (encNat 2)).prod (eN.comp hpc0))).prod
      (eN.comp hpc1))).prod (eN.comp hpt))
  have hc_h : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode =>
      decide (p.2.2.2.length = 0 ∧ p.2.2.1 < p.1.2)) E encBool := by fun_prop
  have hc_0 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode =>
      decide (p.2.2.1 < p.1.2)) E encBool := by fun_prop
  have hc_1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode =>
      decide (p.2.2.2.getD 0 0 < p.1.2 ∧ p.2.2.1 < p.1.2 ∧ p.2.2.2.getD 0 0 ≠ p.2.2.1)) E encBool := by fun_prop
  have hc_2 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode =>
      decide (p.2.2.2.getD 0 0 < p.1.2 ∧ p.2.2.2.getD 1 0 < p.1.2 ∧ p.2.2.1 < p.1.2 ∧
        p.2.2.2.getD 0 0 ≠ p.2.2.2.getD 1 0 ∧ p.2.2.2.getD 0 0 ≠ p.2.2.1 ∧
        p.2.2.2.getD 1 0 ≠ p.2.2.1)) E encBool := by fun_prop
  have hl0 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode => decide (p.2.2.2.length = 0)) E encBool := by fun_prop
  have hl1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode => decide (p.2.2.2.length = 1)) E encBool := by fun_prop
  have hl2 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × GateCode => decide (p.2.2.2.length = 2)) E encBool := by fun_prop
  have hnil : ComputableInPolyTime (fun _ : ((ℕ × ℕ) × ℕ) × GateCode => ([] : List Bool)) E (encList encBool) :=
    ComputableInPolyTime.const []
  have hbH := ComputableInPolyTime.ite' hc_h h1 hnil
  have hb0 := ComputableInPolyTime.ite' hc_0 h2 hnil
  have hb1 := ComputableInPolyTime.ite' hc_1 h3 hnil
  have hb2 := ComputableInPolyTime.ite' hc_2 h4 hnil
  have hcomb := ComputableInPolyTime.ite' hh hbH
    (ComputableInPolyTime.ite' hl0 hb0
      (ComputableInPolyTime.ite' hl1 hb1
        (ComputableInPolyTime.ite' hl2 hb2 hnil)))
  have heq : (fun p : ((ℕ × ℕ) × ℕ) × GateCode => trGateCodeEnc p.1.1.1 p.1.1.2 p.1.2 p.2) =
      (fun p => if p.2.1 = true then
        if decide (p.2.2.2.length = 0 ∧ p.2.2.1 < p.1.2) = true then
          encNat 3 ++ encNat (permIdx p.1.1.1 p.1.1.2 p.2.2.1) ++ encNat p.1.2 else []
        else if decide (p.2.2.2.length = 0) = true then
          if decide (p.2.2.1 < p.1.2) = true then
            encNat 0 ++ encNat (permIdx p.1.1.1 p.1.1.2 p.2.2.1) else []
        else if decide (p.2.2.2.length = 1) = true then
          if decide (p.2.2.2.getD 0 0 < p.1.2 ∧ p.2.2.1 < p.1.2 ∧ p.2.2.2.getD 0 0 ≠ p.2.2.1) = true then
            encNat 1 ++ encNat (permIdx p.1.1.1 p.1.1.2 (p.2.2.2.getD 0 0)) ++
              encNat (permIdx p.1.1.1 p.1.1.2 p.2.2.1) else []
        else if decide (p.2.2.2.length = 2) = true then
          if decide (p.2.2.2.getD 0 0 < p.1.2 ∧ p.2.2.2.getD 1 0 < p.1.2 ∧ p.2.2.1 < p.1.2 ∧
              p.2.2.2.getD 0 0 ≠ p.2.2.2.getD 1 0 ∧ p.2.2.2.getD 0 0 ≠ p.2.2.1 ∧
              p.2.2.2.getD 1 0 ≠ p.2.2.1) = true then
            encNat 2 ++ encNat (permIdx p.1.1.1 p.1.1.2 (p.2.2.2.getD 0 0)) ++
              encNat (permIdx p.1.1.1 p.1.1.2 (p.2.2.2.getD 1 0)) ++
              encNat (permIdx p.1.1.1 p.1.1.2 p.2.2.1) else []
        else []) := by
    funext p; unfold trGateCodeEnc; simp
  rw [heq]; exact hcomb

/-- `trVerifierCode V` is `ComputableInPolyTime` in `cslib-frontier`. -/
theorem computableInPolyTime_trVerifierCode (V : UniformVerifierFamily) :
    ComputableInPolyTime (trVerifierCode V) encBits encBits := by
  have hlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary := by fun_prop
  have hw : ComputableInPolyTime (fun x : List Bool => V.witnessLength x.length) encBits encUnary :=
    V.computableInPolyTime_witnessLength.comp hlen
  have hm : ComputableInPolyTime (fun x : List Bool => V.width x.length) encBits encUnary :=
    V.computableInPolyTime_width.comp hlen
  have hgs : ComputableInPolyTime (fun x : List Bool => V.gates x.length) encBits (encList encGateCode) :=
    V.computableInPolyTime_gates.comp hlen
  have hmain_count : ComputableInPolyTime
      (fun x : List Bool => (V.gates x.length).countP (trGateCodeValid (V.width x.length)))
      encBits encUnary :=
    ComputableInPolyTime.countPWith computableInPolyTime_trGateCodeValid hm hgs
  have hmain_enc_list : ComputableInPolyTime
      (fun x : List Bool => (V.gates x.length).flatMap
        (trGateCodeEnc x.length (V.witnessLength x.length) (V.width x.length)))
      encBits (encList encBool) :=
    ComputableInPolyTime.flatMapWith computableInPolyTime_trGateCodeEnc
      ((hlen.prod hw).prod hm) hgs
  have hmain_enc : ComputableInPolyTime
      (fun x : List Bool => (V.gates x.length).flatMap
        (trGateCodeEnc x.length (V.witnessLength x.length) (V.width x.length)))
      encBits encBits :=
    (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp hmain_enc_list
  have hzip : ComputableInPolyTime (fun x : List Bool => x.zipIdx)
      encBits (encList (encPair encBool encUnary)) :=
    (ComputableInPolyTime.zipIdx encBool).comp (Turing.MultiTapeTM.bits_encList_polyTime encBool).1
  have hinit_step : ComputableInPolyTime
      (fun p : ℕ × (Bool × ℕ) => if p.2.1 then encNat 0 ++ encNat (p.2.2 + p.1) else [])
      (encPair encUnary (encPair encBool encUnary)) (encList encBool) := by
    have hc : ComputableInPolyTime (fun p : ℕ × (Bool × ℕ) => p.2.1)
        (encPair encUnary (encPair encBool encUnary)) encBool := by fun_prop
    have hadd : ComputableInPolyTime (fun p : ℕ × (Bool × ℕ) => p.2.2 + p.1)
        (encPair encUnary (encPair encBool encUnary)) encUnary := by fun_prop
    have hthen : ComputableInPolyTime (fun p : ℕ × (Bool × ℕ) => encNat 0 ++ encNat (p.2.2 + p.1))
        (encPair encUnary (encPair encBool encUnary)) (encList encBool) :=
      (ComputableInPolyTime.listAppend encBool).comp
        ((ComputableInPolyTime.const (encNat 0)).prod (computableInPolyTime_encNat_list.comp hadd))
    exact ComputableInPolyTime.ite' hc hthen (ComputableInPolyTime.const [])
  have hinit_enc : ComputableInPolyTime
      (fun x : List Bool => initXEnc x (V.witnessLength x.length)) encBits encBits :=
    (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.flatMapWith hinit_step hw hzip)
  have hcount_init : ComputableInPolyTime (fun x : List Bool => x.count true) encBits encUnary := by
    fun_prop
  have h1 : ComputableInPolyTime (fun x : List Bool => encNat (V.witnessLength x.length)) encBits encBits :=
    computableInPolyTime_encNat_bits.comp hw
  have h2 : ComputableInPolyTime (fun x : List Bool => encNat (V.width x.length - V.witnessLength x.length + 1))
      encBits encBits :=
    computableInPolyTime_encNat_bits.comp (by fun_prop)
  have h3 : ComputableInPolyTime (fun x : List Bool => encNat (permIdx x.length (V.witnessLength x.length) 0))
      encBits encBits :=
    computableInPolyTime_encNat_bits.comp
      (computableInPolyTime_permIdx.comp ((hlen.prod hw).prod (ComputableInPolyTime.const 0)))
  have h4 : ComputableInPolyTime
      (fun x : List Bool => encNat (x.count true + (V.gates x.length).countP (trGateCodeValid (V.width x.length))))
      encBits encBits :=
    computableInPolyTime_encNat_bits.comp (ComputableInPolyTime.unary_add' hcount_init hmain_count)
  have h12 := ComputableInPolyTime.bitsAppend h1 h2
  have h123 := ComputableInPolyTime.bitsAppend h12 h3
  have h1234 := ComputableInPolyTime.bitsAppend h123 h4
  have h12345 := ComputableInPolyTime.bitsAppend h1234 hinit_enc
  exact ComputableInPolyTime.bitsAppend h12345 hmain_enc

/-- **Main Bridge Theorem (`cslib_promiseQMA_to_prove2me`)**:
    Every promise problem `Q ∈ Cslib.Complexity.PromiseQMA (fun _ => 2/3) (fun _ => 1/3) enc`
    maps along `enc` to a `QAlgorithms.Complexity.PromiseProblem` in `QMAPerfectCompleteness.Main.QMA`. -/
theorem cslib_promiseQMA_to_prove2me {α : Type} (enc : α ↪ List Bool)
    (Q : Cslib.Complexity.PromiseProblem α)
    (hQ : Q ∈ Cslib.Complexity.PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) enc) :
    ({ yes := enc '' Q.yes
       no := enc '' Q.no
       disjoint := Set.disjoint_image_of_injective enc.injective Q.disjoint } :
      QAlgorithms.Complexity.PromiseProblem) ∈ QMAPerfectCompleteness.Main.QMA := by
  obtain ⟨V, hV⟩ := hQ
  rw [QMAPerfectCompleteness.Main.QMA, QMC.QMA.GateCompilers.qmaClass_hp_eq_g2 (2 / 3) (1 / 3)]
  refine ⟨trVerifierCode V, toVerifierG2 V,
    (polyTimeComputable_iff_cslib _).mpr (computableInPolyTime_trVerifierCode V),
    trVerifierCode_eq_encode V, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact toVerifierG2_acceptsSomeProof V (enc a) ((hV a).1 ha)
  · rintro _ ⟨a, ha, rfl⟩
    exact toVerifierG2_acceptsAllProofsAtMost V (enc a) ((hV a).2 ha)

end VerifierTranslation

/-! ## Section 3: `cslib-frontier` Promise Problem Definitions & Unconditional `QMA`-Hardness -/

section CslibPromiseProblems

/-- Canonical injective bitstring encoding `RawTriInstance ↪ List Bool`. -/
def encRawTriInstance : RawTriInstance ↪ List Bool :=
  ⟨encodeRawTriInstance, fun _ _ h => by
    have hdec := congrArg decodeRawTriInstance h
    simpa [decode_encodeRawTriInstance] using hdec⟩

/-- Default well-formed dummy instance used only for out-of-image fallback decoding. -/
def defaultRawTri : RawTriInstance := ⟨[], false, 0, false, 1, 1⟩

/-- Total decoder `List Bool → RawTriInstance` inverting `encRawTriInstance` on its image. -/
def toRawTriInstance (w : List Bool) : RawTriInstance :=
  (decodeRawTriInstance w).getD defaultRawTri

lemma toRawTriInstance_encode (inst : RawTriInstance) :
    toRawTriInstance (encodeRawTriInstance inst) = inst := by
  simp [toRawTriInstance, decode_encodeRawTriInstance]

/-- Exact round-trip: if `decNat s = some (k, rest)`, then `s = encNat k ++ rest`. -/
lemma decNat_eq_some_imp : ∀ {s : Str} {k : ℕ} {rest : Str},
    decNat s = some (k, rest) → s = encNat k ++ rest := by
  intro s
  induction s with
  | nil => intro k rest h; cases h
  | cons b s ih =>
      intro k rest h
      cases b with
      | false =>
          simp only [decNat, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; rfl
      | true =>
          simp only [decNat] at h
          cases hrec : decNat s with
          | none => rw [hrec] at h; cases h
          | some p =>
              rw [hrec] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have := ih hrec
              simp [encNat, List.replicate_succ, this]

lemma decSites_eq_some_imp : ∀ {n : ℕ} {s : Str} {sites : List (ℕ × ℕ)} {rest : Str},
    decSites n s = some (sites, rest) →
    sites.length = n ∧ s = (sites.flatMap fun p => encNat p.1 ++ encNat p.2) ++ rest := by
  intro n
  induction n with
  | zero =>
      intro s sites rest h
      simp only [decSites, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp
  | succ n ih =>
      intro s sites rest h
      simp only [decSites] at h
      cases h1 : decNat s with
      | none => rw [h1] at h; cases h
      | some p1 =>
          rcases p1 with ⟨x, s1⟩
          rw [h1] at h
          dsimp only at h
          cases h2 : decNat s1 with
          | none => rw [h2] at h; cases h
          | some p2 =>
              rcases p2 with ⟨y, s2⟩
              rw [h2] at h
              dsimp only at h
              cases h3 : decSites n s2 with
              | none => rw [h3] at h; cases h
              | some p3 =>
                  rcases p3 with ⟨ps, s3⟩
                  rw [h3] at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  obtain ⟨hlen, hs3⟩ := ih h3
                  refine ⟨by simp [hlen], ?_⟩
                  rw [decNat_eq_some_imp h1, decNat_eq_some_imp h2, hs3]
                  simp [List.append_assoc]

lemma encode_of_decodeRawTriInstance_eq_some {w : Str} {inst : RawTriInstance}
    (h : decodeRawTriInstance w = some inst) :
    encodeRawTriInstance inst = w := by
  unfold decodeRawTriInstance at h
  cases h1 : decNat w with
  | none => rw [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨n, s1⟩
    rw [h1] at h; dsimp only at h
    cases h2 : decSites n s1 with
    | none => rw [h2] at h; cases h
    | some p2 =>
      rcases p2 with ⟨sites, s2⟩
      rw [h2] at h; dsimp only at h
      cases hs2 : s2 with
      | nil => rw [hs2] at h; cases h
      | cons aSign s3 =>
        rw [hs2] at h; dsimp only at h
        cases h3 : decNat s3 with
        | none => rw [h3] at h; cases h
        | some p3 =>
          rcases p3 with ⟨aNum, s4⟩
          rw [h3] at h; dsimp only at h
          cases hs4 : s4 with
          | nil => rw [hs4] at h; cases h
          | cons bSign s5 =>
            rw [hs4] at h; dsimp only at h
            cases h4 : decNat s5 with
            | none => rw [h4] at h; cases h
            | some p4 =>
              rcases p4 with ⟨bNum, s6⟩
              rw [h4] at h; dsimp only at h
              cases h5 : decNat s6 with
              | none => rw [h5] at h; cases h
              | some p5 =>
                rcases p5 with ⟨denom, s7⟩
                rw [h5] at h
                cases hs7 : s7 with
                | cons _ _ => rw [hs7] at h; cases h
                | nil =>
                  rw [hs7] at h
                  simp only [Option.some.injEq] at h
                  subst h
                  obtain ⟨hlen, hs_sites⟩ := decSites_eq_some_imp h2
                  rw [decNat_eq_some_imp h1, hs_sites, hs2, decNat_eq_some_imp h3, hs4,
                    decNat_eq_some_imp h4, decNat_eq_some_imp h5, hs7]
                  simp [encodeRawTriInstance, hlen, List.append_assoc]

/-- 1-pass finite-phase + unary-counter transition recognizing `encodeRawTriInstance` images. -/
def scanRawStep (st : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  let ph := st.1
  let rem := st.2
  if ph = 0 then
    if b then (0, rem + 1)
    else if rem = 0 then (2, 0) else (1, 2 * rem)
  else if ph = 1 then
    if b then (1, rem)
    else if rem ≤ 1 then (2, 0) else (1, rem - 1)
  else if ph = 2 then (3, 0)
  else if ph = 3 then if b then (3, 0) else (4, 0)
  else if ph = 4 then (5, 0)
  else if ph = 5 then if b then (5, 0) else (6, 0)
  else if ph = 6 then if b then (6, 0) else (7, 0)
  else (8, 0)

lemma scanRawStep_sink (l : List Bool) : l.foldl scanRawStep (8, 0) = (8, 0) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [scanRawStep, ih]

lemma scanRawStep_decNat_phase (p0 p1 : ℕ)
    (hnext : scanRawStep (p0, 0) false = (p1, 0))
    (hstay : scanRawStep (p0, 0) true = (p0, 0)) :
    ∀ s : Str,
      s.foldl scanRawStep (p0, 0) =
        match decNat s with
        | none => (p0, 0)
        | some (_, rest) => rest.foldl scanRawStep (p1, 0) := by
  intro s
  induction s with
  | nil => simp [decNat]
  | cons b s ih =>
      cases b with
      | false => simp [decNat, hnext]
      | true =>
          simp only [List.foldl_cons, hstay, decNat, ih]
          cases decNat s <;> rfl

lemma scanRawStep_phase1_succ (r' : ℕ) (s : Str) :
    s.foldl scanRawStep (1, r' + 1) =
      match decNat s with
      | none => (1, r' + 1)
      | some (_, rest) =>
          if r' = 0 then rest.foldl scanRawStep (2, 0)
          else rest.foldl scanRawStep (1, r') := by
  induction s with
  | nil => simp [decNat]
  | cons b s ih =>
      cases b with
      | false =>
          simp only [List.foldl_cons, scanRawStep, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
            Bool.false_eq_true, decNat, Nat.add_sub_cancel]
          by_cases hr : r' = 0
          · subst hr; simp
          · have hgt : ¬ r' + 1 ≤ 1 := by omega
            simp [hr, hgt]
      | true =>
          simp only [List.foldl_cons, scanRawStep, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
            decNat, ih]
          cases decNat s <;> rfl

lemma scanRawStep_decSites : ∀ (n : ℕ) (s : Str) (sites : List (ℕ × ℕ)) (rest : Str),
    decSites n s = some (sites, rest) →
    (if n = 0 then s.foldl scanRawStep (2, 0) else s.foldl scanRawStep (1, 2 * n)) =
      rest.foldl scanRawStep (2, 0) := by
  intro n
  induction n with
  | zero =>
      intro s sites rest h
      simp only [decSites, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp
  | succ n ih =>
      intro s sites rest h
      simp only [Nat.succ_ne_zero, ↓reduceIte, decSites] at h ⊢
      cases hd1 : decNat s with
      | none => rw [hd1] at h; cases h
      | some p1 =>
          rcases p1 with ⟨x, s1⟩
          rw [hd1] at h; dsimp only at h
          cases hd2 : decNat s1 with
          | none => rw [hd2] at h; cases h
          | some p2 =>
              rcases p2 with ⟨y, s2⟩
              rw [hd2] at h; dsimp only at h
              cases hd3 : decSites n s2 with
              | none => rw [hd3] at h; cases h
              | some p3 =>
                  rcases p3 with ⟨ps, s3⟩
                  rw [hd3] at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, scanRawStep_phase1_succ, hd1]
                  simp only [show 2 * n + 1 ≠ 0 by omega, ↓reduceIte]
                  rw [scanRawStep_phase1_succ, hd2]
                  have hih := ih s2 ps s3 hd3
                  by_cases hn0 : n = 0
                  · subst hn0; simpa using hih
                  · simpa [hn0, show 2 * n ≠ 0 by omega] using hih

lemma scanRawStep_phase2_eq_7 (s : Str) :
    (s.foldl scanRawStep (2, 0)).1 = 7 ↔
      ∃ aSign aNum bSign bNum denom,
        s = [aSign] ++ encNat aNum ++ [bSign] ++ encNat bNum ++ encNat denom := by
  have h3 := scanRawStep_decNat_phase 3 4 (by decide) (by decide)
  have h5 := scanRawStep_decNat_phase 5 6 (by decide) (by decide)
  have h6 := scanRawStep_decNat_phase 6 7 (by decide) (by decide)
  cases s with
  | nil => simp
  | cons aSign s3 =>
      simp only [List.foldl_cons, show scanRawStep (2, 0) aSign = (3, 0) by cases aSign <;> decide]
      rw [h3 s3]
      cases hd3 : decNat s3 with
      | none =>
          simp only [show (3 : ℕ) ≠ 7 by decide, false_iff]
          rintro ⟨_, aNum, bSign, bNum, denom, heq⟩
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
          have hbad := decNat_encNat aNum ([bSign] ++ encNat bNum ++ encNat denom)
          rw [← List.append_assoc, ← List.append_assoc] at hbad
          rw [← heq.2, hd3] at hbad; cases hbad
      | some p3 =>
          rcases p3 with ⟨aNum, s4⟩
          dsimp only
          cases hs4 : s4 with
          | nil =>
              simp only [List.foldl_nil, show (4 : ℕ) ≠ 7 by decide, false_iff]
              rintro ⟨_, aNum', bSign, bNum, denom, heq⟩
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
              have hbad := decNat_encNat aNum' ([bSign] ++ encNat bNum ++ encNat denom)
              rw [← List.append_assoc, ← List.append_assoc] at hbad
              rw [← heq.2, hd3] at hbad
              simp only [Option.some.injEq, Prod.mk.injEq] at hbad
              rw [hs4] at hbad; cases hbad.2
          | cons bSign s5 =>
              simp only [List.foldl_cons, show scanRawStep (4, 0) bSign = (5, 0) by cases bSign <;> decide]
              rw [h5 s5]
              cases hd5 : decNat s5 with
              | none =>
                  simp only [show (5 : ℕ) ≠ 7 by decide, false_iff]
                  rintro ⟨_, aNum', bSign', bNum, denom, heq⟩
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
                  have hbad := decNat_encNat aNum' ([bSign'] ++ encNat bNum ++ encNat denom)
                  rw [← List.append_assoc, ← List.append_assoc] at hbad
                  rw [← heq.2, hd3] at hbad
                  simp only [Option.some.injEq, Prod.mk.injEq] at hbad
                  rw [hs4] at hbad
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hbad
                  have hbad2 := decNat_encNat bNum (encNat denom)
                  rw [← hbad.2.2, hd5] at hbad2; cases hbad2
              | some p4 =>
                  rcases p4 with ⟨bNum, s6⟩
                  dsimp only
                  rw [h6 s6]
                  cases hd6 : decNat s6 with
                  | none =>
                      simp only [show (6 : ℕ) ≠ 7 by decide, false_iff]
                      rintro ⟨_, aNum', bSign', bNum', denom, heq⟩
                      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
                      have hbad := decNat_encNat aNum' ([bSign'] ++ encNat bNum' ++ encNat denom)
                      rw [← List.append_assoc, ← List.append_assoc] at hbad
                      rw [← heq.2, hd3] at hbad
                      simp only [Option.some.injEq, Prod.mk.injEq] at hbad
                      rw [hs4] at hbad
                      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hbad
                      have hbad2 := decNat_encNat bNum' (encNat denom)
                      rw [← hbad.2.2, hd5] at hbad2
                      simp only [Option.some.injEq, Prod.mk.injEq] at hbad2
                      have hbad3 := decNat_encNat denom []
                      rw [List.append_nil, ← hbad2.2, hd6] at hbad3; cases hbad3
                  | some p5 =>
                      rcases p5 with ⟨denom, s7⟩
                      dsimp only
                      cases hs7 : s7 with
                      | nil =>
                          simp only [List.foldl_nil, true_iff]
                          refine ⟨aSign, aNum, bSign, bNum, denom, ?_⟩
                          rw [decNat_eq_some_imp hd3, hs4, decNat_eq_some_imp hd5,
                            decNat_eq_some_imp hd6, hs7]
                          simp [List.append_assoc]
                      | cons b rest =>
                          simp only [List.foldl_cons,
                            show scanRawStep (7, 0) b = (8, 0) by cases b <;> decide,
                            scanRawStep_sink, show (8 : ℕ) ≠ 7 by decide, false_iff]
                          rintro ⟨_, aNum', bSign', bNum', denom', heq⟩
                          simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
                          have hbad := decNat_encNat aNum' ([bSign'] ++ encNat bNum' ++ encNat denom')
                          rw [← List.append_assoc, ← List.append_assoc] at hbad
                          rw [← heq.2, hd3] at hbad
                          simp only [Option.some.injEq, Prod.mk.injEq] at hbad
                          rw [hs4] at hbad
                          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hbad
                          have hbad2 := decNat_encNat bNum' (encNat denom')
                          rw [← hbad.2.2, hd5] at hbad2
                          simp only [Option.some.injEq, Prod.mk.injEq] at hbad2
                          have hbad3 := decNat_encNat denom' []
                          rw [List.append_nil, ← hbad2.2, hd6] at hbad3
                          simp only [Option.some.injEq, Prod.mk.injEq] at hbad3
                          rw [hs7] at hbad3; cases hbad3.2

/-- Soundness & completeness of the 1-pass scanner: `(w.foldl scanRawStep (0, 0)).1 = 7` iff
    `(decodeRawTriInstance w).isSome`. -/
lemma scanRawStep_iff_isSome (w : List Bool) :
    decide ((w.foldl scanRawStep (0, 0)).1 = 7) = (decodeRawTriInstance w).isSome := by
  have hphase0 : ∀ (acc : ℕ) (s : Str),
      s.foldl scanRawStep (0, acc) =
        match decNat s with
        | none => (0, acc + s.length)
        | some (k, rest) =>
            if acc + k = 0 then rest.foldl scanRawStep (2, 0)
            else rest.foldl scanRawStep (1, 2 * (acc + k)) := by
    intro acc s
    induction s generalizing acc with
    | nil => simp [decNat]
    | cons b s ih =>
        cases b with
        | false =>
            simp only [List.foldl_cons, scanRawStep, ↓reduceIte, Bool.false_eq_true, decNat,
              Nat.add_zero]
            by_cases hacc : acc = 0 <;> simp [hacc]
        | true =>
            simp only [List.foldl_cons, scanRawStep, ↓reduceIte, decNat, ih (acc + 1)]
            cases decNat s with
            | none => simp; omega
            | some p => simp [Nat.add_assoc, Nat.add_comm 1]
  have h0 := hphase0 0 w
  simp only [Nat.zero_add] at h0
  rw [h0]
  cases hd0 : decNat w with
  | none => simp [decodeRawTriInstance, hd0]
  | some p0 =>
      rcases p0 with ⟨n, s1⟩
      dsimp only
      cases hd1 : decSites n s1 with
      | none =>
          have hstay1 : ∀ (n : ℕ) (s : Str), decSites n s = none →
              n ≠ 0 ∧ (s.foldl scanRawStep (1, 2 * n)).1 = 1 := by
            intro n
            induction n with
            | zero => intro s hs; simp [decSites] at hs
            | succ n ihn =>
                intro s hs
                refine ⟨Nat.succ_ne_zero n, ?_⟩
                rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, scanRawStep_phase1_succ]
                simp only [decSites] at hs
                cases h1 : decNat s with
                | none => simp
                | some q1 =>
                    rcases q1 with ⟨x, s'⟩
                    rw [h1] at hs; dsimp only at hs ⊢
                    simp only [show 2 * n + 1 ≠ 0 by omega, ↓reduceIte]
                    rw [scanRawStep_phase1_succ]
                    cases h2 : decNat s' with
                    | none => simp
                    | some q2 =>
                        rcases q2 with ⟨y, s''⟩
                        rw [h2] at hs; dsimp only at hs ⊢
                        cases h3 : decSites n s'' with
                        | some _ => rw [h3] at hs; cases hs
                        | none =>
                            obtain ⟨hn0, hrec⟩ := ihn s'' h3
                            simp [show 2 * n ≠ 0 by omega, hrec]
          obtain ⟨hn0, h1⟩ := hstay1 n s1 hd1
          simp [decodeRawTriInstance, hd0, hd1, hn0, h1]
      | some p1 =>
          rcases p1 with ⟨sites, s2⟩
          have hds := scanRawStep_decSites n s1 sites s2 hd1
          have hdec_eq : decide ((if n = 0 then s1.foldl scanRawStep (2, 0)
              else s1.foldl scanRawStep (1, 2 * n)).1 = 7) =
              decide ((s2.foldl scanRawStep (2, 0)).1 = 7) := by rw [hds]
          rw [hdec_eq]
          rw [Bool.eq_iff_iff, decide_eq_true_iff, scanRawStep_phase2_eq_7]
          constructor
          · rintro ⟨aSign, aNum, bSign, bNum, denom, heq⟩
            have hw : w = encodeRawTriInstance ⟨sites, aSign, aNum, bSign, bNum, denom⟩ := by
              obtain ⟨hlen, hs⟩ := decSites_eq_some_imp hd1
              rw [decNat_eq_some_imp hd0, hs, heq]
              simp [encodeRawTriInstance, hlen, List.append_assoc]
            rw [hw, decode_encodeRawTriInstance]; rfl
          · intro his
            cases hdec : decodeRawTriInstance w with
            | none => rw [hdec] at his; cases his
            | some inst =>
                have hw := encode_of_decodeRawTriInstance_eq_some hdec
                have h1 := decNat_encNat inst.sites.length
                  ((inst.sites.flatMap fun p => encNat p.1 ++ encNat p.2) ++
                    ([inst.aSign] ++ encNat inst.aNum ++ [inst.bSign] ++ encNat inst.bNum ++ encNat inst.denom))
                have h2 := decSites_encode inst.sites
                  ([inst.aSign] ++ encNat inst.aNum ++ [inst.bSign] ++ encNat inst.bNum ++ encNat inst.denom)
                have hweq : w = encNat inst.sites.length ++
                    ((inst.sites.flatMap fun p => encNat p.1 ++ encNat p.2) ++
                      ([inst.aSign] ++ encNat inst.aNum ++ [inst.bSign] ++ encNat inst.bNum ++ encNat inst.denom)) := by
                  rw [← hw]; simp [encodeRawTriInstance, List.append_assoc]
                rw [hweq, h1] at hd0
                simp only [Option.some.injEq, Prod.mk.injEq] at hd0
                rcases hd0 with ⟨rfl, rfl⟩
                rw [h2] at hd1
                simp only [Option.some.injEq, Prod.mk.injEq] at hd1
                rcases hd1 with ⟨rfl, rfl⟩
                exact ⟨inst.aSign, inst.aNum, inst.bSign, inst.bNum, inst.denom, rfl⟩

/-- `toRawTriInstance` is `ComputableInPolyTime` from `encBits` to `encRawTriInstance`. -/
lemma computableInPolyTime_toRawTriInstance :
    ComputableInPolyTime toRawTriInstance encBits encRawTriInstance := by
  let E := encPair (encPair encUnary encUnary) encBool
  let U2 := encPair encUnary encUnary
  have hph : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => p.1.1) E encUnary := by fun_prop
  have hrem : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => p.1.2) E encUnary := by fun_prop
  have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => p.2) E encBool := by fun_prop
  have hc0 : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => decide (p.1.1 = 0)) E encBool := by fun_prop
  have hc1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => decide (p.1.1 = 1)) E encBool := by fun_prop
  have hc2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => decide (p.1.1 = 2)) E encBool := by fun_prop
  have hc3 : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => decide (p.1.1 = 3)) E encBool := by fun_prop
  have hc4 : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => decide (p.1.1 = 4)) E encBool := by fun_prop
  have hc5 : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => decide (p.1.1 = 5)) E encBool := by fun_prop
  have hc6 : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => decide (p.1.1 = 6)) E encBool := by fun_prop
  have hrem0 : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => decide (p.1.2 = 0)) E encBool := by fun_prop
  have hrem1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => decide (p.1.2 ≤ 1)) E encBool := by fun_prop
  have hrp1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => (0, p.1.2 + 1)) E U2 := by fun_prop
  have hr2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => (1, 2 * p.1.2)) E U2 := by fun_prop
  have hrk : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => (1, p.1.2)) E U2 := by fun_prop
  have hrm1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => (1, p.1.2 - 1)) E U2 := by fun_prop
  have hstep_poly : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => scanRawStep p.1 p.2) E U2 := by
    let c20 : ComputableInPolyTime (fun _ : (ℕ × ℕ) × Bool => (2, 0)) E U2 := ComputableInPolyTime.const (2, 0)
    let c30 : ComputableInPolyTime (fun _ : (ℕ × ℕ) × Bool => (3, 0)) E U2 := ComputableInPolyTime.const (3, 0)
    let c40 : ComputableInPolyTime (fun _ : (ℕ × ℕ) × Bool => (4, 0)) E U2 := ComputableInPolyTime.const (4, 0)
    let c50 : ComputableInPolyTime (fun _ : (ℕ × ℕ) × Bool => (5, 0)) E U2 := ComputableInPolyTime.const (5, 0)
    let c60 : ComputableInPolyTime (fun _ : (ℕ × ℕ) × Bool => (6, 0)) E U2 := ComputableInPolyTime.const (6, 0)
    let c70 : ComputableInPolyTime (fun _ : (ℕ × ℕ) × Bool => (7, 0)) E U2 := ComputableInPolyTime.const (7, 0)
    let c80 : ComputableInPolyTime (fun _ : (ℕ × ℕ) × Bool => (8, 0)) E U2 := ComputableInPolyTime.const (8, 0)
    have hb0 := ComputableInPolyTime.ite' hb hrp1 (ComputableInPolyTime.ite' hrem0 c20 hr2)
    have hb1 := ComputableInPolyTime.ite' hb hrk (ComputableInPolyTime.ite' hrem1 c20 hrm1)
    have hb3 := ComputableInPolyTime.ite' hb c30 c40
    have hb5 := ComputableInPolyTime.ite' hb c50 c60
    have hb6 := ComputableInPolyTime.ite' hb c60 c70
    have hall := ComputableInPolyTime.ite' hc0 hb0
      (ComputableInPolyTime.ite' hc1 hb1
        (ComputableInPolyTime.ite' hc2 c30
          (ComputableInPolyTime.ite' hc3 hb3
            (ComputableInPolyTime.ite' hc4 c50
              (ComputableInPolyTime.ite' hc5 hb5
                (ComputableInPolyTime.ite' hc6 hb6 c80))))))
    have heq : (fun p : (ℕ × ℕ) × Bool => scanRawStep p.1 p.2) =
        (fun p => if decide (p.1.1 = 0) = true then
          if p.2 = true then (0, p.1.2 + 1) else if decide (p.1.2 = 0) = true then (2, 0) else (1, 2 * p.1.2)
        else if decide (p.1.1 = 1) = true then
          if p.2 = true then (1, p.1.2) else if decide (p.1.2 ≤ 1) = true then (2, 0) else (1, p.1.2 - 1)
        else if decide (p.1.1 = 2) = true then (3, 0)
        else if decide (p.1.1 = 3) = true then if p.2 = true then (3, 0) else (4, 0)
        else if decide (p.1.1 = 4) = true then (5, 0)
        else if decide (p.1.1 = 5) = true then if p.2 = true then (5, 0) else (6, 0)
        else if decide (p.1.1 = 6) = true then if p.2 = true then (6, 0) else (7, 0)
        else (8, 0)) := by
      funext ⟨⟨ph, rem⟩, b⟩; unfold scanRawStep; simp
    rw [heq]; exact hall
  have hinv : ∀ (l : List Bool),
      (l.foldl scanRawStep (0, 0)).1 ≤ 8 ∧
      (if (l.foldl scanRawStep (0, 0)).1 = 0 then (l.foldl scanRawStep (0, 0)).2 ≤ l.length
       else (l.foldl scanRawStep (0, 0)).2 ≤ 2 * l.length) := by
    intro l
    have hgen : ∀ (l : List Bool) (st : ℕ × ℕ) (k : ℕ),
        st.1 ≤ 8 → (if st.1 = 0 then st.2 ≤ k else st.2 ≤ 2 * k) →
        (l.foldl scanRawStep st).1 ≤ 8 ∧
        (if (l.foldl scanRawStep st).1 = 0 then (l.foldl scanRawStep st).2 ≤ k + l.length
         else (l.foldl scanRawStep st).2 ≤ 2 * (k + l.length)) := by
      intro l
      induction l with
      | nil => intro st k h1 h2; simpa using ⟨h1, h2⟩
      | cons b l ih =>
          intro ⟨ph, rem⟩ k h1 h2
          simp only [List.foldl_cons, List.length_cons]
          have hstep : (scanRawStep (ph, rem) b).1 ≤ 8 ∧
              (if (scanRawStep (ph, rem) b).1 = 0 then (scanRawStep (ph, rem) b).2 ≤ k + 1
               else (scanRawStep (ph, rem) b).2 ≤ 2 * (k + 1)) := by
            dsimp only [scanRawStep]
            by_cases h0 : ph = 0
            · subst h0
              simp only [↓reduceIte] at h2 ⊢
              cases b
              · by_cases hr0 : rem = 0
                · simp [hr0]
                · simp [hr0]; omega
              · simp; omega
            · simp only [h0, ↓reduceIte] at h2 ⊢
              by_cases h1p : ph = 1
              · subst h1p
                cases b
                · by_cases hr1 : rem ≤ 1
                  · simp [hr1]
                  · simp [hr1]; omega
                · simp; omega
              · by_cases h2p : ph = 2
                · subst h2p; simp
                · by_cases h3p : ph = 3
                  · subst h3p; cases b <;> simp
                  · by_cases h4p : ph = 4
                    · subst h4p; simp
                    · by_cases h5p : ph = 5
                      · subst h5p; cases b <;> simp
                      · by_cases h6p : ph = 6
                        · subst h6p; cases b <;> simp
                        · simp [h1p, h2p, h3p, h4p, h5p, h6p]
          have hih := ih (scanRawStep (ph, rem) b) (k + 1) hstep.1 hstep.2
          refine ⟨hih.1, ?_⟩
          have hadd : k + 1 + l.length = k + (l.length + 1) := by omega
          by_cases hz : (l.foldl scanRawStep (scanRawStep (ph, rem) b)).1 = 0
          · simp only [hz, ↓reduceIte] at hih ⊢; omega
          · simp only [hz, ↓reduceIte] at hih ⊢; omega
    simpa using hgen l (0, 0) 0 (by omega) (by simp)
  have hfold : ComputableInPolyTime (fun w : List Bool => w.foldl scanRawStep (0, 0))
      encBits U2 := by
    refine ComputableInPolyTime.foldl' (encA := encBool) (encL := encBits)
      (encB := U2) ComputableInPolyTime.id'
      (ComputableInPolyTime.const (0, 0)) hstep_poly
      (B := fun w : List Bool => 2 * (8 + 1) + 1 + (2 * w.length + 1)) ?_ ?_
    · exact ((Turing.MultiTapeTM.PolyBounded.const _).add
        ((Turing.MultiTapeTM.PolyBounded.const 2).mul Turing.MultiTapeTM.PolyBounded.self)).add
          (Turing.MultiTapeTM.PolyBounded.const 1)
    · intro w i hi
      obtain ⟨h1, h2⟩ := hinv (w.take i)
      have hlen_le : (w.take i).length ≤ w.length := by simp
      have hrem_le : ((w.take i).foldl scanRawStep (0, 0)).2 ≤ 2 * w.length := by
        split_ifs at h2 <;> omega
      simp only [U2, Turing.MultiTapeTM.encPair_apply, List.length_append,
        Turing.MultiTapeTM.length_frame, Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
      omega
  have hisSome : ComputableInPolyTime (fun w : List Bool => (decodeRawTriInstance w).isSome)
      encBits encBool := by
    have heq : (fun w : List Bool => (decodeRawTriInstance w).isSome) =
        (fun w : List Bool => decide ((w.foldl scanRawStep (0, 0)).1 = 7)) :=
      funext fun w => (scanRawStep_iff_isSome w).symm
    rw [heq]
    have hfst : ComputableInPolyTime (fun w : List Bool => (w.foldl scanRawStep (0, 0)).1)
        encBits encUnary := (ComputableInPolyTime.fst encUnary encUnary).comp hfold
    fun_prop
  let sanitize : List Bool → List Bool := fun w =>
    if (decodeRawTriInstance w).isSome then w else encodeRawTriInstance defaultRawTri
  have hsan_eq : ∀ w : List Bool, encRawTriInstance (toRawTriInstance w) = encBits (sanitize w) := by
    intro w
    change encodeRawTriInstance (toRawTriInstance w) = sanitize w
    simp only [toRawTriInstance, sanitize]
    cases hdec : decodeRawTriInstance w with
    | none => simp
    | some inst => simp [encode_of_decodeRawTriInstance_eq_some hdec]
  have hsan_poly : ComputableInPolyTime sanitize encBits encBits :=
    ComputableInPolyTime.ite' hisSome ComputableInPolyTime.id'
      (ComputableInPolyTime.const (encodeRawTriInstance defaultRawTri))
  exact hsan_poly.of_enc_eq hsan_eq

/-- **Unit-weight induced triangular-lattice antiferromagnetic Heisenberg promise problem**,
    defined directly with `Cslib.Complexity.PromiseProblem.gapMin` and `PromiseProblem.restrict`. -/
noncomputable def unitInducedHeisenbergCslib :
    Cslib.Complexity.PromiseProblem RawTriInstance :=
  (Cslib.Complexity.PromiseProblem.gapMin
      (fun inst => @dite _ inst.WellFormed (Classical.propDecidable _)
        (fun hwf => groundEnergy (inst.toGraph hwf).heisenbergHam) (fun _ => 0))
      (fun inst => signedRatR inst.aSign inst.aNum inst.denom)
      (fun inst => signedRatR inst.bSign inst.bNum inst.denom)).restrict
    {inst | inst.WellFormed}

/-- **Unit-weight induced triangular-lattice Quantum Max Cut promise problem**,
    defined directly with `Cslib.Complexity.PromiseProblem.gapMax` and `PromiseProblem.restrict`. -/
noncomputable def unitInducedQMCCslib :
    Cslib.Complexity.PromiseProblem RawTriInstance :=
  (Cslib.Complexity.PromiseProblem.gapMax
      (fun inst => @dite _ inst.WellFormed (Classical.propDecidable _)
        (fun hwf => maxEigenvalue (inst.toGraph hwf).qmcOp) (fun _ => 0))
      (fun inst => signedRatR inst.bSign inst.bNum inst.denom)
      (fun inst => signedRatR inst.aSign inst.aNum inst.denom)).restrict
    {inst | inst.WellFormed}

/-- Bitstring-level version of `unitInducedHeisenbergCslib` (`Cslib.Complexity.PromiseProblem (List Bool)`). -/
noncomputable def unitInducedHeisenbergBits :
    Cslib.Complexity.PromiseProblem (List Bool) where
  yes := UnitInducedHeisenbergProblem.yes
  no := UnitInducedHeisenbergProblem.no
  disjoint := UnitInducedHeisenbergProblem.disjoint

/-- Bitstring-level version of `unitInducedQMCCslib` (`Cslib.Complexity.PromiseProblem (List Bool)`). -/
noncomputable def unitInducedQMCBits :
    Cslib.Complexity.PromiseProblem (List Bool) where
  yes := UnitInducedQMCProblem.yes
  no := UnitInducedQMCProblem.no
  disjoint := UnitInducedQMCProblem.disjoint

/-- **`QMA`-Hardness for `Cslib.Complexity.PromiseQMA` (Bitstring Formulation, Heisenberg)**:
    Every promise problem `P ∈ Cslib.Complexity.PromiseQMA (fun _ => 2/3) (fun _ => 1/3) enc`
    reduces in polynomial time (`Cslib.Complexity.PromiseProblem.PolyTimeReducible`)
    to `unitInducedHeisenbergBits`. -/
theorem unitInducedHeisenbergBits_cslib_QMAHard
    {α : Type} (enc : α ↪ List Bool) (P : Cslib.Complexity.PromiseProblem α)
    (hP : P ∈ Cslib.Complexity.PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) enc) :
    Cslib.Complexity.PromiseProblem.PolyTimeReducible enc encBits P unitInducedHeisenbergBits := by
  have hM := cslib_promiseQMA_to_prove2me enc P hP
  obtain ⟨f, hf_poly, hf_yes, hf_no⟩ := unitInducedHeisenberg_QMAHard _ hM
  have hf_cslib : ComputableInPolyTime f encBits encBits :=
    (polyTimeComputable_iff_cslib f).mp hf_poly
  have henc_poly : ComputableInPolyTime enc enc encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.of_eq fun _ => rfl
  refine ⟨f ∘ enc, hf_cslib.comp henc_poly, ?_, ?_⟩
  · intro a ha; exact hf_yes (enc a) ⟨a, ha, rfl⟩
  · intro a ha; exact hf_no (enc a) ⟨a, ha, rfl⟩

/-- **`QMA`-Hardness for `Cslib.Complexity.PromiseQMA` (Bitstring Formulation, Quantum Max Cut)**:
    Every promise problem `P ∈ Cslib.Complexity.PromiseQMA (fun _ => 2/3) (fun _ => 1/3) enc`
    reduces in polynomial time (`Cslib.Complexity.PromiseProblem.PolyTimeReducible`)
    to `unitInducedQMCBits`. -/
theorem unitInducedQMCBits_cslib_QMAHard
    {α : Type} (enc : α ↪ List Bool) (P : Cslib.Complexity.PromiseProblem α)
    (hP : P ∈ Cslib.Complexity.PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) enc) :
    Cslib.Complexity.PromiseProblem.PolyTimeReducible enc encBits P unitInducedQMCBits := by
  have hM := cslib_promiseQMA_to_prove2me enc P hP
  obtain ⟨f, hf_poly, hf_yes, hf_no⟩ := unitInducedQMC_QMAHard _ hM
  have hf_cslib : ComputableInPolyTime f encBits encBits :=
    (polyTimeComputable_iff_cslib f).mp hf_poly
  have henc_poly : ComputableInPolyTime enc enc encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.of_eq fun _ => rfl
  refine ⟨f ∘ enc, hf_cslib.comp henc_poly, ?_, ?_⟩
  · intro a ha; exact hf_yes (enc a) ⟨a, ha, rfl⟩
  · intro a ha; exact hf_no (enc a) ⟨a, ha, rfl⟩

/-- **`QMA`-Hardness for `Cslib.Complexity.PromiseQMA` (`RawTriInstance` Formulation, Heisenberg)**. -/
theorem unitInducedHeisenbergCslib_QMAHard
    {α : Type} (enc : α ↪ List Bool) (P : Cslib.Complexity.PromiseProblem α)
    (hP : P ∈ Cslib.Complexity.PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) enc) :
    Cslib.Complexity.PromiseProblem.PolyTimeReducible enc encRawTriInstance P unitInducedHeisenbergCslib := by
  obtain ⟨f, hf_poly, hf_yes, hf_no⟩ := unitInducedHeisenbergBits_cslib_QMAHard enc P hP
  refine ⟨toRawTriInstance ∘ f, computableInPolyTime_toRawTriInstance.comp hf_poly, ?_, ?_⟩
  · intro a ha
    obtain ⟨inst, hwf, hfeq, hle⟩ := hf_yes ha
    change toRawTriInstance (f a) ∈ unitInducedHeisenbergCslib.yes
    rw [hfeq, toRawTriInstance_encode]
    refine ⟨?_, hwf⟩
    change (@dite _ inst.WellFormed (Classical.propDecidable _)
      (fun h => groundEnergy (inst.toGraph h).heisenbergHam) (fun _ => 0)) ≤ _
    rw [dite_eq_left hwf]; exact hle
  · intro a ha
    obtain ⟨inst, hwf, hfeq, hge⟩ := hf_no ha
    change toRawTriInstance (f a) ∈ unitInducedHeisenbergCslib.no
    rw [hfeq, toRawTriInstance_encode]
    refine ⟨⟨?_, hwf.2.2.2⟩, hwf⟩
    change _ ≤ (@dite _ inst.WellFormed (Classical.propDecidable _)
      (fun h => groundEnergy (inst.toGraph h).heisenbergHam) (fun _ => 0))
    rw [dite_eq_left hwf]; exact hge

/-- **`QMA`-Hardness for `Cslib.Complexity.PromiseQMA` (`RawTriInstance` Formulation, Quantum Max Cut)**. -/
theorem unitInducedQMCCslib_QMAHard
    {α : Type} (enc : α ↪ List Bool) (P : Cslib.Complexity.PromiseProblem α)
    (hP : P ∈ Cslib.Complexity.PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) enc) :
    Cslib.Complexity.PromiseProblem.PolyTimeReducible enc encRawTriInstance P unitInducedQMCCslib := by
  obtain ⟨f, hf_poly, hf_yes, hf_no⟩ := unitInducedQMCBits_cslib_QMAHard enc P hP
  refine ⟨toRawTriInstance ∘ f, computableInPolyTime_toRawTriInstance.comp hf_poly, ?_, ?_⟩
  · intro a ha
    obtain ⟨inst, hwf, hfeq, hge⟩ := hf_yes ha
    change toRawTriInstance (f a) ∈ unitInducedQMCCslib.yes
    rw [hfeq, toRawTriInstance_encode]
    refine ⟨?_, hwf⟩
    change _ ≤ (@dite _ inst.WellFormed (Classical.propDecidable _)
      (fun h => maxEigenvalue (inst.toGraph h).qmcOp) (fun _ => 0))
    rw [dite_eq_left hwf]; exact hge
  · intro a ha
    obtain ⟨inst, hwf, hfeq, hle⟩ := hf_no ha
    change toRawTriInstance (f a) ∈ unitInducedQMCCslib.no
    rw [hfeq, toRawTriInstance_encode]
    refine ⟨⟨?_, hwf.2.2.2⟩, hwf⟩
    change (@dite _ inst.WellFormed (Classical.propDecidable _)
      (fun h => maxEigenvalue (inst.toGraph h).qmcOp) (fun _ => 0)) ≤ _
    rw [dite_eq_left hwf]; exact hle

/-- Decision-language corollary: every `A ∈ Cslib.Complexity.QMA enc` poly-time reduces to
    `unitInducedHeisenbergCslib`. -/
theorem unitInducedHeisenbergCslib_QMAHard_decision
    {α : Type} (enc : α ↪ List Bool) (A : Set α)
    (hA : A ∈ Cslib.Complexity.QMA enc) :
    Cslib.Complexity.PromiseProblem.PolyTimeReducible enc encRawTriInstance
      (Cslib.Complexity.PromiseProblem.ofSet A) unitInducedHeisenbergCslib :=
  unitInducedHeisenbergCslib_QMAHard enc (Cslib.Complexity.PromiseProblem.ofSet A) hA

/-- Decision-language corollary: every `A ∈ Cslib.Complexity.QMA enc` poly-time reduces to
    `unitInducedQMCCslib`. -/
theorem unitInducedQMCCslib_QMAHard_decision
    {α : Type} (enc : α ↪ List Bool) (A : Set α)
    (hA : A ∈ Cslib.Complexity.QMA enc) :
    Cslib.Complexity.PromiseProblem.PolyTimeReducible enc encRawTriInstance
      (Cslib.Complexity.PromiseProblem.ofSet A) unitInducedQMCCslib :=
  unitInducedQMCCslib_QMAHard enc (Cslib.Complexity.PromiseProblem.ofSet A) hA

end CslibPromiseProblems

end QMC.QMA.CslibHardness
