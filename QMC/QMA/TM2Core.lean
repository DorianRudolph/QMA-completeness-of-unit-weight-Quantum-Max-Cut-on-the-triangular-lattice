import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic
import QMC.QMA.Complexity

/-! ### From QMAPerfectCompleteness_Proof_PolyTimeComposition.lean -/



/-! Concrete TM2 tools for the uniform compiler layer. No use of the upstream
`proof_wanted TM2ComputableInPolyTime.comp`. -/

open Turing StateTransition

namespace QMAPerfectCompleteness.Uniformity

attribute [local instance] FinTM2.ΛFin

namespace Statement

variable {K Λ σ : Type} {Γ : K → Type}

/-- Maximum number of pushes in one execution of a finite statement. -/
def pushBound : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushBound q + 1
  | .peek _ _ q => pushBound q
  | .pop _ _ q => pushBound q
  | .load _ q => pushBound q
  | .branch _ q r => max (pushBound q) (pushBound r)
  | .goto _ => 0
  | .halt => 0

/-- A statement can grow any stack by at most its syntactic push bound. -/
theorem stepAux_length_bound [DecidableEq K] (q : TM2.Stmt Γ Λ σ)
    (v : σ) (S : ∀ k, List (Γ k)) (L : ℕ) (hS : ∀ k, (S k).length ≤ L) :
    ∀ k, ((TM2.stepAux q v S).stk k).length ≤ L + pushBound q := by
  induction q generalizing v S L with
  | push k f q ih =>
    have hupdate : ∀ j, ((Function.update S k (f v :: S k)) j).length ≤ L + 1 := by
      intro j
      by_cases h : j = k
      · subst j
        simpa using Nat.succ_le_succ (hS k)
      · simpa [Function.update_of_ne h] using (hS j).trans (Nat.le_succ L)
    simpa only [TM2.stepAux, pushBound, Nat.add_assoc, Nat.add_comm 1] using
      ih v _ (L + 1) hupdate
  | peek k f q ih => exact ih _ _ _ hS
  | pop k f q ih =>
    have hupdate : ∀ j, ((Function.update S k (S k).tail) j).length ≤ L := by
      intro j
      by_cases h : j = k
      · subst j
        simp only [Function.update_self, List.length_tail]
        exact (Nat.sub_le _ _).trans (hS k)
      · simpa [Function.update_of_ne h] using hS j
    exact ih _ _ _ hupdate
  | load f q ih => exact ih _ _ _ hS
  | branch f q r ihq ihr =>
    cases hf : f v
    · simpa [TM2.stepAux, hf, pushBound] using fun k =>
        (ihr v S L hS k).trans (Nat.add_le_add_left (Nat.le_max_right _ _) L)
    · simpa [TM2.stepAux, hf, pushBound] using fun k =>
        (ihq v S L hS k).trans (Nat.add_le_add_left (Nat.le_max_left _ _) L)
  | goto f => simpa [TM2.stepAux, pushBound] using hS
  | halt => simpa [TM2.stepAux, pushBound] using hS

/-- Replace halting leaves by a continuation; existing jumps remain jumps. -/
def continueWith (r : TM2.Stmt Γ Λ σ) : TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | .push k f q => .push k f (continueWith r q)
  | .peek k f q => .peek k f (continueWith r q)
  | .pop k f q => .pop k f (continueWith r q)
  | .load f q => .load f (continueWith r q)
  | .branch f q q' => .branch f (continueWith r q) (continueWith r q')
  | .goto f => .goto f
  | .halt => r

/-- Continuation semantics, including all local stack and state changes of the first statement. -/
theorem stepAux_continueWith [DecidableEq K] (r q : TM2.Stmt Γ Λ σ)
    (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (continueWith r q) v S =
      let c := TM2.stepAux q v S
      match c.l with
      | none => TM2.stepAux r c.var c.stk
      | some _ => c := by
  induction q generalizing v S with
  | push k f q ih => exact ih _ _
  | peek k f q ih => exact ih _ _
  | pop k f q ih => exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q q' ih ih' => cases hf : f v <;> simp [continueWith, TM2.stepAux, hf, ih, ih']
  | goto f => rfl
  | halt => rfl

/-- Relabel a finite program without altering its stacks or internal state. -/
def mapLabels {Λ' : Type} (e : Λ → Λ') : TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ' σ
  | .push k f q => .push k f (mapLabels e q)
  | .peek k f q => .peek k f (mapLabels e q)
  | .pop k f q => .pop k f (mapLabels e q)
  | .load f q => .load f (mapLabels e q)
  | .branch f q r => .branch f (mapLabels e q) (mapLabels e r)
  | .goto f => .goto (e ∘ f)
  | .halt => .halt

/-- Relabel the control component of a configuration. -/
def mapCfgLabels {Λ' : Type} (e : Λ → Λ') (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ Λ' σ :=
  ⟨c.l.map e, c.var, c.stk⟩

/-- Label relabeling commutes exactly with statement execution. -/
theorem stepAux_mapLabels [DecidableEq K] {Λ' : Type} (e : Λ → Λ')
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (mapLabels e q) v S = mapCfgLabels e (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => exact ih _ _
  | peek k f q ih => exact ih _ _
  | pop k f q ih => exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q r ihq ihr => cases hf : f v <;> simp [mapLabels, TM2.stepAux, hf, ihq, ihr]
  | goto f => rfl
  | halt => rfl

end Statement

/-- A finite machine has a uniform bound on the number of pushes in one step. -/
def machinePushBound (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun l : tm.Λ => Statement.pushBound (tm.m l)

theorem statement_pushBound_le (tm : FinTM2) (l : tm.Λ) :
    Statement.pushBound (tm.m l) ≤ machinePushBound tm :=
  Finset.le_sup (f := fun l => Statement.pushBound (tm.m l)) (Finset.mem_univ l)

/-- The stack growth of a machine step is bounded uniformly over labels and internal states. -/
theorem step_length_bound (tm : FinTM2) (c c' : tm.Cfg) (hstep : tm.step c = some c')
    (L : ℕ) (hS : ∀ k, (c.stk k).length ≤ L) :
    ∀ k, (c'.stk k).length ≤ L + machinePushBound tm := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => simp [FinTM2.step, TM2.step] at hstep
  | some l =>
    change some (TM2.stepAux (tm.m l) v S) = some c' at hstep
    have heq := Option.some.inj hstep
    subst c' 
    intro k
    exact (Statement.stepAux_length_bound (tm.m l) v S L hS k).trans
      (Nat.add_le_add_left (statement_pushBound_le tm l) L)

/-- After n executed steps, every stack has grown by at most B*n symbols. -/
theorem iterate_length_bound (tm : FinTM2) (c : tm.Cfg) (L : ℕ)
    (hS : ∀ k, (c.stk k).length ≤ L) (n : ℕ) (c' : tm.Cfg)
    (hrun : (fun o : Option tm.Cfg => o.bind tm.step)^[n] (some c) = some c') :
    ∀ k, (c'.stk k).length ≤ L + machinePushBound tm * n := by
  induction n generalizing c' with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at hrun
    subst c'
    simpa using hS
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hrun
    cases hmid : (fun o : Option tm.Cfg => o.bind tm.step)^[n] (some c) with
    | none =>
      have hnone := congrArg (fun o : Option tm.Cfg => o.bind tm.step) hmid
      have himpossible : (none : Option tm.Cfg) = some c' := hnone.symm.trans hrun
      cases himpossible
    | some mid =>
      have hstep : tm.step mid = some c' := by simpa only [hmid, Option.bind_some] using hrun
      have hbound := step_length_bound tm mid c' hstep _ (ih mid hmid)
      simpa only [Nat.mul_succ, Nat.add_assoc] using hbound

/-- Any successful bounded-time computation has linearly bounded output length. -/
theorem output_length_bound (tm : FinTM2) (s : List (tm.Γ tm.k₀))
    (t : List (tm.Γ tm.k₁)) (m : ℕ) (h : TM2OutputsInTime tm s (some t) m) :
    t.length ≤ s.length + machinePushBound tm * m := by
  have hinitial : ∀ k, ((initList tm s).stk k).length ≤ s.length := by
    intro k
    by_cases hk : k = tm.k₀
    · subst k
      simp [initList]
    · simp [initList, hk]
  have hrun : (fun o : Option tm.Cfg => o.bind tm.step)^[h.steps] (some (initList tm s)) =
      some (haltList tm t) := h.evals_in_steps
  have hlen := iterate_length_bound tm (initList tm s) s.length hinitial h.steps
    (haltList tm t) hrun tm.k₁
  have hfinal : ((haltList tm t).stk tm.k₁).length = t.length := by simp [haltList]
  rw [hfinal] at hlen
  exact hlen.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.steps_le_m) _)

/-- A polynomial-time machine's output encoding has polynomially bounded length. -/
theorem polytime_output_length_bound {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤
      (ea a).length + machinePushBound h.tm * h.time.eval (ea a).length := by
  simpa only [List.length_map] using output_length_bound h.tm _ _ _ (h.outputsFun a)





/-- A simulation of successful steps is sufficient when the source run ends at a concrete
configuration. Unlike a total simulation, this permits a source halt to be wired to the next
phase of a composite machine. -/
theorem successful_iterate_simulation {A B : Type} (f : A → Option A) (g : B → Option B)
    (tr : A → B) (hstep : ∀ a a', f a = some a' → g (tr a) = some (tr a'))
    (n : ℕ) (a b : A)
    (hrun : (fun o : Option A => o.bind f)^[n] (some a) = some b) :
    (fun o : Option B => o.bind g)^[n] (some (tr a)) = some (tr b) := by
  induction n generalizing b with
  | zero =>
    have hab : a = b := Option.some.inj hrun
    subst b
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hrun ⊢
    cases hmid : (fun o : Option A => o.bind f)^[n] (some a) with
    | none =>
      have hnone := congrArg (fun o : Option A => o.bind f) hmid
      have himpossible : (none : Option A) = some b := hnone.symm.trans hrun
      cases himpossible
    | some c =>
      rw [ih c hmid]
      apply hstep c b
      simpa only [hmid, Option.bind_some] using hrun



/-- A polynomial over naturals is monotone on natural inputs. -/
theorem natPolynomial_eval_monotone (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b hab
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)







end QMAPerfectCompleteness.Uniformity

/-! ### From QMAPerfectCompleteness_Proof_BinaryComposition.lean -/




/-! Explicit sequential composition of binary TM2 generators, using disjoint stacks and a
clean two-pass transfer. This file does not invoke the upstream composition declaration. -/
set_option backward.isDefEq.respectTransparency false
open Turing StateTransition
namespace QMAPerfectCompleteness.Uniformity.BinaryComposition
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

abbrev Keys (S T : FinTM2) := S.K ⊕ (Fin 1 ⊕ T.K)
abbrev Alphabet (S T : FinTM2) : Keys S T → Type := Sum.elim S.Γ (Sum.elim (fun _ => Bool) T.Γ)
abbrev Labels (S T : FinTM2) := S.Λ ⊕ (Bool ⊕ T.Λ)
abbrev Vars (S T : FinTM2) := S.σ × T.σ × Option Bool
abbrev initial (S T : FinTM2) : Vars S T := (S.initialState,T.initialState,none)

def sourceStmt (S T : FinTM2) : TM2.Stmt S.Γ S.Λ S.σ →
    TM2.Stmt (Alphabet S T) (Labels S T) (Vars S T)
  | .push k f q => .push (.inl k) (fun v => f v.1) (sourceStmt S T q)
  | .peek k f q => .peek (.inl k) (fun v a => (f v.1 a,v.2)) (sourceStmt S T q)
  | .pop k f q => .pop (.inl k) (fun v a => (f v.1 a,v.2)) (sourceStmt S T q)
  | .load f q => .load (fun v => (f v.1,v.2)) (sourceStmt S T q)
  | .branch f q r => .branch (fun v => f v.1) (sourceStmt S T q) (sourceStmt S T r)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => .inr (.inl false))

def targetStmt (S T : FinTM2) : TM2.Stmt T.Γ T.Λ T.σ →
    TM2.Stmt (Alphabet S T) (Labels S T) (Vars S T)
  | .push k f q => .push (.inr (.inr k)) (fun v => f v.2.1) (targetStmt S T q)
  | .peek k f q => .peek (.inr (.inr k)) (fun v a => (v.1,f v.2.1 a,v.2.2)) (targetStmt S T q)
  | .pop k f q => .pop (.inr (.inr k)) (fun v a => (v.1,f v.2.1 a,v.2.2)) (targetStmt S T q)
  | .load f q => .load (fun v => (v.1,f v.2.1,v.2.2)) (targetStmt S T q)
  | .branch f q r => .branch (fun v => f v.2.1) (targetStmt S T q) (targetStmt S T r)
  | .goto f => .goto (fun v => .inr (.inr (f v.2.1)))
  | .halt => .load (fun _ => initial S T) .halt

abbrev machine (S T : FinTM2) (e : S.Γ S.k₁ ≃ Bool) (f : T.Γ T.k₀ ≃ Bool) : FinTM2 where
  K := Keys S T
  k₀ := .inl S.k₀
  k₁ := .inr (.inr T.k₁)
  Γ := Alphabet S T
  Γk₀Fin := S.Γk₀Fin
  Λ := Labels S T
  main := .inl S.main
  σ := Vars S T
  initialState := initial S T
  m l := match l with
    | .inl l => sourceStmt S T (S.m l)
    | .inr (.inr l) => targetStmt S T (T.m l)
    | .inr (.inl false) =>
      .peek (.inl S.k₁) (fun v a => (v.1,v.2.1,a.map e))
        (.branch (fun v => v.2.2.isSome)
          (.pop (.inl S.k₁) (fun v _ => v)
            (.push (.inr (.inl 0)) (fun v => v.2.2.getD false)
              (.goto (fun _ => .inr (.inl false)))))
          (.goto (fun _ => .inr (.inl true))))
    | .inr (.inl true) =>
      .peek (.inr (.inl 0)) (fun v a => (v.1,v.2.1,a))
        (.branch (fun v => v.2.2.isSome)
          (.pop (.inr (.inl 0)) (fun v _ => v)
            (.push (.inr (.inr T.k₀)) (fun v => f.symm (v.2.2.getD false))
              (.goto (fun _ => .inr (.inl true)))))
          (.load (fun _ => initial S T) (.goto (fun _ => .inr (.inr T.main)))))

def sourceStacks (S T : FinTM2) (stk : ∀ k, List (S.Γ k)) : ∀ k, List (Alphabet S T k)
  | .inl k => stk k
  | .inr _ => []

def sourceCfg (S T : FinTM2) (c : S.Cfg) : TM2.Cfg (Alphabet S T) (Labels S T) (Vars S T) :=
  ⟨some (c.l.elim (.inr (.inl false)) Sum.inl), (c.var,T.initialState,none), sourceStacks S T c.stk⟩

lemma sourceStacks_update (S T : FinTM2) (stk : ∀ k, List (S.Γ k)) (k : S.K)
    (s : List (S.Γ k)) :
    Function.update (sourceStacks S T stk) (.inl k) s = sourceStacks S T (Function.update stk k s) := by
  funext j
  cases j with
  | inl j =>
    by_cases hj : j = k
    · subst j; simp only [Function.update_self,sourceStacks]
    · rw [Function.update_of_ne (by simpa using hj : (Sum.inl j : Keys S T) ≠ .inl k)]
      simp [sourceStacks,hj]
  | inr j => rw [Function.update_of_ne (by simp : (Sum.inr j : Keys S T) ≠ .inl k)]; rfl

lemma stepAux_sourceStmt (S T : FinTM2) (q : TM2.Stmt S.Γ S.Λ S.σ)
    (v : S.σ) (stk : ∀ k, List (S.Γ k)) :
    TM2.stepAux (sourceStmt S T q) (v,T.initialState,none) (sourceStacks S T stk) =
      sourceCfg S T (TM2.stepAux q v stk) := by
  induction q generalizing v stk with
  | push k f q ih =>
    simp only [sourceStmt,TM2.stepAux,sourceStacks]
    rw [sourceStacks_update]
    exact ih _ _
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    simp only [sourceStmt,TM2.stepAux,sourceStacks]
    rw [sourceStacks_update]
    exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q r ihq ihr => cases hf : f v <;> simp [sourceStmt,TM2.stepAux,hf,ihq,ihr]
  | goto f => rfl
  | halt => rfl

lemma source_step (S T : FinTM2) (e : S.Γ S.k₁ ≃ Bool) (f : T.Γ T.k₀ ≃ Bool)
    (c c' : S.Cfg) (hc : S.step c = some c') :
    (machine S T e f).step (sourceCfg S T c) = some (sourceCfg S T c') := by
  rcases c with ⟨l,v,stk⟩
  cases l with
  | none => simp [FinTM2.step,TM2.step] at hc
  | some l =>
    change some (TM2.stepAux (S.m l) v stk) = some c' at hc
    have heq := Option.some.inj hc
    subst c'
    change some (TM2.stepAux (sourceStmt S T (S.m l)) (v,T.initialState,none) (sourceStacks S T stk)) = _
    rw [stepAux_sourceStmt]

lemma sourceCfg_init (S T : FinTM2) (e : S.Γ S.k₁ ≃ Bool) (f : T.Γ T.k₀ ≃ Bool)
    (s : List (S.Γ S.k₀)) : sourceCfg S T (initList S s) = initList (machine S T e f) s := by
  simp only [sourceCfg,initList]
  congr 1
  funext k
  cases k <;> simp [sourceStacks,machine,initial]


def targetStacks (S T : FinTM2) (stk : ∀ k, List (T.Γ k)) : ∀ k, List (Alphabet S T k)
  | .inl _ => []
  | .inr (.inl _) => []
  | .inr (.inr k) => stk k

def targetCfg (S T : FinTM2) (c : T.Cfg) : TM2.Cfg (Alphabet S T) (Labels S T) (Vars S T) :=
  ⟨c.l.map (fun l => .inr (.inr l)),
    if c.l.isNone then initial S T else (S.initialState,c.var,none), targetStacks S T c.stk⟩

lemma targetStacks_update (S T : FinTM2) (stk : ∀ k, List (T.Γ k)) (k : T.K)
    (s : List (T.Γ k)) :
    Function.update (targetStacks S T stk) (.inr (.inr k)) s =
      targetStacks S T (Function.update stk k s) := by
  funext j
  cases j with
  | inl j => rw [Function.update_of_ne (by simp : (Sum.inl j : Keys S T) ≠ .inr (.inr k))]; rfl
  | inr j =>
    cases j with
    | inl j => rw [Function.update_of_ne (by simp : (Sum.inr (.inl j) : Keys S T) ≠ .inr (.inr k))]; rfl
    | inr j =>
      by_cases hj : j = k
      · subst j; simp only [Function.update_self,targetStacks]
      · rw [Function.update_of_ne (by simpa using hj : (Sum.inr (.inr j) : Keys S T) ≠ .inr (.inr k))]
        simp [targetStacks,hj]

lemma stepAux_targetStmt (S T : FinTM2) (q : TM2.Stmt T.Γ T.Λ T.σ)
    (v : T.σ) (stk : ∀ k, List (T.Γ k)) :
    TM2.stepAux (targetStmt S T q) (S.initialState,v,none) (targetStacks S T stk) =
      targetCfg S T (TM2.stepAux q v stk) := by
  induction q generalizing v stk with
  | push k f q ih =>
    simp only [targetStmt,TM2.stepAux,targetStacks]
    rw [targetStacks_update]
    exact ih _ _
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    simp only [targetStmt,TM2.stepAux,targetStacks]
    rw [targetStacks_update]
    exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q r ihq ihr => cases hf : f v <;> simp [targetStmt,TM2.stepAux,hf,ihq,ihr]
  | goto f => rfl
  | halt => rfl

lemma target_step (S T : FinTM2) (e : S.Γ S.k₁ ≃ Bool) (f : T.Γ T.k₀ ≃ Bool)
    (c c' : T.Cfg) (hc : T.step c = some c') :
    (machine S T e f).step (targetCfg S T c) = some (targetCfg S T c') := by
  rcases c with ⟨l,v,stk⟩
  cases l with
  | none => simp [FinTM2.step,TM2.step] at hc
  | some l =>
    change some (TM2.stepAux (T.m l) v stk) = some c' at hc
    have heq := Option.some.inj hc
    subst c'
    change some (TM2.stepAux (targetStmt S T (T.m l)) (S.initialState,v,none) (targetStacks S T stk)) = _
    rw [stepAux_targetStmt]

lemma targetCfg_halt (S T : FinTM2) (e : S.Γ S.k₁ ≃ Bool) (f : T.Γ T.k₀ ≃ Bool)
    (out : List (T.Γ T.k₁)) :
    targetCfg S T (haltList T out) = haltList (machine S T e f) out := by
  simp only [targetCfg,haltList,Option.map_none,Option.isNone_none,ite_true]
  congr 1
  funext k
  cases k with
  | inl k => simp [targetStacks,machine]
  | inr k =>
    cases k with
    | inl k => simp [targetStacks,machine]
    | inr k => simp [targetStacks,machine]


def bridgeStacks (S T : FinTM2) (src : List (S.Γ S.k₁)) (tmp : List Bool)
    (dst : List (T.Γ T.k₀)) : ∀ k, List (Alphabet S T k)
  | .inl k => (Function.update (fun _ => []) S.k₁ src) k
  | .inr (.inl _) => tmp
  | .inr (.inr k) => (Function.update (fun _ => []) T.k₀ dst) k

def bridgeCfg (S T : FinTM2) (phase : Bool) (v : Option Bool)
    (src : List (S.Γ S.k₁)) (tmp : List Bool) (dst : List (T.Γ T.k₀)) :
    TM2.Cfg (Alphabet S T) (Labels S T) (Vars S T) :=
  ⟨some (.inr (.inl phase)),(S.initialState,T.initialState,v),bridgeStacks S T src tmp dst⟩

lemma sourceCfg_halt (S T : FinTM2) (src : List (S.Γ S.k₁)) :
    sourceCfg S T (haltList S src) = bridgeCfg S T false none src [] [] := by
  simp only [sourceCfg,haltList,bridgeCfg]
  congr 1
  funext k
  cases k with
  | inl k =>
    by_cases hk : k = S.k₁
    · subst k; simp [sourceStacks,bridgeStacks]
    · simp [sourceStacks,bridgeStacks,hk]
  | inr k => cases k <;> simp [sourceStacks,bridgeStacks]

lemma bridge_scan_cons (S T : FinTM2) (e : S.Γ S.k₁ ≃ Bool) (f : T.Γ T.k₀ ≃ Bool)
    (v : Option Bool) (b : S.Γ S.k₁) (src : List (S.Γ S.k₁)) (tmp : List Bool) :
    (machine S T e f).step (bridgeCfg S T false v (b::src) tmp []) =
      some (bridgeCfg S T false (some (e b)) src (e b::tmp) []) := by
  simp [FinTM2.step,TM2.step,machine,bridgeCfg,bridgeStacks,TM2.stepAux]
  funext k
  cases k with
  | inl k =>
    by_cases hk : k = S.k₁
    · subst k; simp [bridgeStacks]
    · simp [bridgeStacks,hk]
  | inr k =>
    cases k with
    | inl k => fin_cases k; simp [bridgeStacks]
    | inr k => simp [bridgeStacks]

lemma bridge_scan_nil (S T : FinTM2) (e : S.Γ S.k₁ ≃ Bool) (f : T.Γ T.k₀ ≃ Bool)
    (v : Option Bool) (tmp : List Bool) :
    (machine S T e f).step (bridgeCfg S T false v [] tmp []) =
      some (bridgeCfg S T true none [] tmp []) := by
  simp [FinTM2.step,TM2.step,machine,bridgeCfg,bridgeStacks,TM2.stepAux]

lemma bridge_write_cons (S T : FinTM2) (e : S.Γ S.k₁ ≃ Bool) (f : T.Γ T.k₀ ≃ Bool)
    (v : Option Bool) (b : Bool) (tmp : List Bool) (dst : List (T.Γ T.k₀)) :
    (machine S T e f).step (bridgeCfg S T true v [] (b::tmp) dst) =
      some (bridgeCfg S T true (some b) [] tmp (f.symm b::dst)) := by
  simp [FinTM2.step,TM2.step,machine,bridgeCfg,bridgeStacks,TM2.stepAux]
  funext k
  cases k with
  | inl k => simp [bridgeStacks]
  | inr k =>
    cases k with
    | inl k => fin_cases k; simp [bridgeStacks]
    | inr k =>
      by_cases hk : k = T.k₀
      · subst k; simp [bridgeStacks]
      · simp [bridgeStacks,hk]

lemma bridge_write_nil (S T : FinTM2) (e : S.Γ S.k₁ ≃ Bool) (f : T.Γ T.k₀ ≃ Bool)
    (v : Option Bool) (dst : List (T.Γ T.k₀)) :
    (machine S T e f).step (bridgeCfg S T true v [] [] dst) =
      some (targetCfg S T (initList T dst)) := by
  simp [FinTM2.step,TM2.step,machine,bridgeCfg,bridgeStacks,TM2.stepAux,targetCfg,initList,initial]
  funext k
  cases k with
  | inl k => simp [bridgeStacks,targetStacks]
  | inr k =>
    cases k with
    | inl k => simp [bridgeStacks,targetStacks]
    | inr k =>
      by_cases hk : k = T.k₀
      · subst k; simp [bridgeStacks,targetStacks]
      · simp [bridgeStacks,targetStacks,hk]


lemma bridge_scan_run (S T : FinTM2) (e : S.Γ S.k₁ ≃ Bool) (f : T.Γ T.k₀ ≃ Bool)
    (v : Option Bool) (src : List (S.Γ S.k₁)) (tmp : List Bool) :
    (fun o : Option (machine S T e f).Cfg => o.bind (machine S T e f).step)^[src.length+1]
      (some (bridgeCfg S T false v src tmp [])) =
      some (bridgeCfg S T true none [] ((src.map e).reverse++tmp) []) := by
  induction src generalizing v tmp with
  | nil => exact bridge_scan_nil S T e f v tmp
  | cons b src ih =>
    rw [List.length_cons,Nat.succ_add,Function.iterate_succ_apply]
    change (fun o : Option (machine S T e f).Cfg => o.bind (machine S T e f).step)^[src.length+1]
      ((machine S T e f).step (bridgeCfg S T false v (b::src) tmp [])) = _
    rw [bridge_scan_cons,ih]
    simp [List.reverse_cons,List.append_assoc]

lemma bridge_write_run (S T : FinTM2) (e : S.Γ S.k₁ ≃ Bool) (f : T.Γ T.k₀ ≃ Bool)
    (v : Option Bool) (tmp : List Bool) (dst : List (T.Γ T.k₀)) :
    (fun o : Option (machine S T e f).Cfg => o.bind (machine S T e f).step)^[tmp.length+1]
      (some (bridgeCfg S T true v [] tmp dst)) =
      some (targetCfg S T (initList T (tmp.reverse.map f.symm++dst))) := by
  induction tmp generalizing v dst with
  | nil => exact bridge_write_nil S T e f v dst
  | cons b tmp ih =>
    rw [List.length_cons,Nat.succ_add,Function.iterate_succ_apply]
    change (fun o : Option (machine S T e f).Cfg => o.bind (machine S T e f).step)^[tmp.length+1]
      ((machine S T e f).step (bridgeCfg S T true v [] (b::tmp) dst)) = _
    rw [bridge_write_cons,ih]
    simp [List.reverse_cons,List.map_append,List.append_assoc]

/-- Order-preserving conversion of the clean source output to the target input. -/
lemma bridge_run (S T : FinTM2) (e : S.Γ S.k₁ ≃ Bool) (f : T.Γ T.k₀ ≃ Bool)
    (src : List (S.Γ S.k₁)) :
    (fun o : Option (machine S T e f).Cfg => o.bind (machine S T e f).step)^[2*src.length+2]
      (some (sourceCfg S T (haltList S src))) =
      some (targetCfg S T (initList T ((src.map e).map f.symm))) := by
  rw [sourceCfg_halt,show 2*src.length+2 = ((src.map e).reverse.length+1)+(src.length+1) by simp; omega,
    Function.iterate_add_apply,bridge_scan_run]
  simp only [List.append_nil]
  rw [bridge_write_run]
  simp

/-- Exact combined computation; both machines' auxiliary stacks are empty at handoff and halt. -/
def outputs_comp (S T : FinTM2) (e : S.Γ S.k₁ ≃ Bool) (f : T.Γ T.k₀ ≃ Bool)
    (s : List (S.Γ S.k₀)) (t : List (S.Γ S.k₁)) (u : List (T.Γ T.k₁)) (m₁ m₂ : ℕ)
    (h₁ : TM2OutputsInTime S s (some t) m₁)
    (h₂ : TM2OutputsInTime T ((t.map e).map f.symm) (some u) m₂) :
    TM2OutputsInTime (machine S T e f) s (some u) (m₁+(2*t.length+2)+m₂) where
  steps := h₁.steps+(2*t.length+2)+h₂.steps
  steps_le_m := by have ha := h₁.steps_le_m; have hb := h₂.steps_le_m; omega
  evals_in_steps := by
    have hs := successful_iterate_simulation S.step (machine S T e f).step
      (sourceCfg S T) (source_step S T e f) h₁.steps (initList S s) (haltList S t) h₁.evals_in_steps
    rw [sourceCfg_init S T e f] at hs
    have ht := successful_iterate_simulation T.step (machine S T e f).step
      (targetCfg S T) (target_step S T e f) h₂.steps
      (initList T ((t.map e).map f.symm)) (haltList T u) h₂.evals_in_steps
    rw [targetCfg_halt S T e f] at ht
    change (fun o : Option (machine S T e f).Cfg => o.bind (machine S T e f).step)^[h₁.steps+(2*t.length+2)+h₂.steps]
      (some (initList (machine S T e f) s)) = some (haltList (machine S T e f) u)
    rw [show h₁.steps+(2*t.length+2)+h₂.steps = h₂.steps+((2*t.length+2)+h₁.steps) by omega,
      Function.iterate_add_apply,Function.iterate_add_apply,hs,bridge_run,ht]



/-- The target need only satisfy a timed specification on outputs actually produced by the source.
This supports verified code compilers without a runtime promise on malformed codes. -/
noncomputable def computableContinuation {f g : List Bool → List Bool}
    (h₁ : TM2ComputableInPolyTime id id f) (T : FinTM2)
    (inputAlphabet : T.Γ T.k₀ ≃ Bool) (outputAlphabet : T.Γ T.k₁ ≃ Bool)
    (q : Polynomial ℕ)
    (h₂ : ∀ s, TM2OutputsInTime T ((f s).map inputAlphabet.invFun)
      (some ((g (f s)).map outputAlphabet.invFun)) (q.eval (f s).length)) :
    TM2ComputableInPolyTime id id (g ∘ f) where
  tm := machine h₁.tm T h₁.outputAlphabet inputAlphabet
  inputAlphabet := h₁.inputAlphabet
  outputAlphabet := outputAlphabet
  time := h₁.time + 2*(Polynomial.X+Polynomial.C (machinePushBound h₁.tm)*h₁.time+1) +
    q.comp (Polynomial.X+Polynomial.C (machinePushBound h₁.tm)*h₁.time)
  outputsFun s := by
    have ha := h₁.outputsFun s
    have hb := h₂ s
    change TM2OutputsInTime h₁.tm (s.map h₁.inputAlphabet.invFun)
      (some ((f s).map h₁.outputAlphabet.invFun)) (h₁.time.eval s.length) at ha
    change TM2OutputsInTime T ((f s).map inputAlphabet.invFun)
      (some ((g (f s)).map outputAlphabet.invFun)) (q.eval (f s).length) at hb
    have hc := outputs_comp h₁.tm T h₁.outputAlphabet inputAlphabet _ _ _ _ _ ha
      (by simpa [Function.comp_def] using hb)
    simp only [List.length_map] at hc
    change TM2OutputsInTime (machine h₁.tm T h₁.outputAlphabet inputAlphabet)
      (s.map h₁.inputAlphabet.invFun) (some ((g (f s)).map outputAlphabet.invFun)) _
    refine {steps := hc.steps,evals_in_steps := hc.evals_in_steps,steps_le_m := ?_}
    have hlen := polytime_output_length_bound h₁ s
    simp only [id_eq] at hlen
    have hq : q.eval (f s).length ≤
        q.eval (s.length+machinePushBound h₁.tm*h₁.time.eval s.length) :=
      natPolynomial_eval_monotone q hlen
    have ht := hc.steps_le_m
    simp only [id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_comp]
    omega



end QMAPerfectCompleteness.Uniformity.BinaryComposition

/-! ### From QMAPerfectCompleteness_Proof_StructuredStackCode.lean -/




/-! Structured finite TM2 programs. Sequencing and stack-guarded loops preserve arbitrary
shared stack data; their execution proofs compose without repeated low-level label bookkeeping. -/
open Turing StateTransition
set_option backward.isDefEq.respectTransparency false
namespace QMAPerfectCompleteness.Uniformity.StructuredStack

abbrev Data (K : Type) := Option Bool × (K → List Bool)

structure Code (K : Type) where
  Label : Type
  [labelFinite : Fintype Label]
  main : Label
  program : Label → TM2.Stmt (fun _ : K => Bool) Label (Option Bool)
attribute [instance] Code.labelFinite

namespace Code
variable {K : Type} [DecidableEq K]
abbrev Cfg (P : Code K) := TM2.Cfg (fun _ : K => Bool) P.Label (Option Bool)
def step (P : Code K) : P.Cfg → Option P.Cfg := TM2.step P.program

def start (P : Code K) (d : Data K) : P.Cfg := ⟨some P.main,d.1,d.2⟩
def halt (P : Code K) (d : Data K) : P.Cfg := ⟨none,d.1,d.2⟩
def Exec (P : Code K) (d e : Data K) (t : ℕ) : Prop :=
  Nonempty (EvalsToInTime P.step (P.start d) (some (P.halt e)) t)

def atomic (q : TM2.Stmt (fun _ : K => Bool) Unit (Option Bool)) : Code K where
  Label := Unit
  main := ()
  program _ := q

def effect (q : TM2.Stmt (fun _ : K => Bool) Unit (Option Bool)) (d : Data K) : Data K :=
  let c := TM2.stepAux q d.1 d.2
  (c.var,c.stk)

/-- An inline statement ending in halt executes in exactly one global TM2 step. -/
theorem atomic_exec (q : TM2.Stmt (fun _ : K => Bool) Unit (Option Bool)) (d : Data K)
    (hq : (TM2.stepAux q d.1 d.2).l=none) : (atomic q).Exec d (effect q d) 1 := by
  refine ⟨{steps := 1,steps_le_m := le_rfl,evals_in_steps := ?_}⟩
  change some (TM2.stepAux q d.1 d.2) = some ⟨none,(TM2.stepAux q d.1 d.2).var,(TM2.stepAux q d.1 d.2).stk⟩
  congr 1
  generalize hd : TM2.stepAux q d.1 d.2 = c at *
  rcases c with ⟨l,v,S⟩
  simp only at hq
  subst l
  rfl

def push (k : K) (b : Bool) : Code K := atomic (.push k (fun _=>b) .halt)
def pop (k : K) : Code K := atomic (.pop k (fun _ b=>b) .halt)
def load (v : Option Bool) : Code K := atomic (.load (fun _=>v) .halt)

theorem push_exec (k : K) (b : Bool) (d : Data K) :
    (push k b).Exec d (d.1,Function.update d.2 k (b::d.2 k)) 1 := atomic_exec _ _ rfl
theorem pop_exec (k : K) (d : Data K) :
    (pop k).Exec d ((d.2 k).head?,Function.update d.2 k (d.2 k).tail) 1 := atomic_exec _ _ rfl
theorem load_exec (v : Option Bool) (d : Data K) : (load v).Exec d (v,d.2) 1 := atomic_exec _ _ rfl

/-- Relabel a subroutine and redirect each return to a caller's continuation label. -/
def linkStmt {A B : Type} (f : A → B) (finish : B)
    (q : TM2.Stmt (fun _ : K => Bool) A (Option Bool)) :
    TM2.Stmt (fun _ : K => Bool) B (Option Bool) :=
  Statement.continueWith (.goto (fun _=>finish)) (Statement.mapLabels f q)

def linkCfg {A B : Type} (f : A → B) (finish : B)
    (c : TM2.Cfg (fun _ : K => Bool) A (Option Bool)) :
    TM2.Cfg (fun _ : K => Bool) B (Option Bool) :=
  ⟨some (c.l.elim finish f),c.var,c.stk⟩

lemma linkStmt_stepAux {A B : Type} (f : A → B) (finish : B)
    (q : TM2.Stmt (fun _ : K => Bool) A (Option Bool)) (d : Data K) :
    TM2.stepAux (linkStmt f finish q) d.1 d.2 = linkCfg f finish (TM2.stepAux q d.1 d.2) := by
  rw [linkStmt,Statement.stepAux_continueWith,Statement.stepAux_mapLabels]
  generalize hd : TM2.stepAux q d.1 d.2 = c
  rcases c with ⟨l,v,S⟩
  cases l <;> rfl

lemma link_step (P Q : Code K) (f : P.Label → Q.Label) (finish : Q.Label)
    (hm : ∀ l, Q.program (f l)=linkStmt f finish (P.program l))
    (c c' : P.Cfg) (h : P.step c=some c') :
    Q.step (linkCfg f finish c)=some (linkCfg f finish c') := by
  rcases c with ⟨l,v,S⟩
  cases l with
  | none => simp [step,TM2.step] at h
  | some l =>
    change some (TM2.stepAux (P.program l) v S)=some c' at h
    have hh := Option.some.inj h
    subst c'
    change some (TM2.stepAux (Q.program (f l)) v S)=_
    rw [hm]
    exact congrArg some (linkStmt_stepAux f finish (P.program l) (v,S))

lemma mapped_step (P Q : Code K) (f : P.Label → Q.Label)
    (hm : ∀ l, Q.program (f l)=Statement.mapLabels f (P.program l))
    (c c' : P.Cfg) (h : P.step c=some c') :
    Q.step (Statement.mapCfgLabels f c)=some (Statement.mapCfgLabels f c') := by
  rcases c with ⟨l,v,S⟩
  cases l with
  | none => simp [step,TM2.step] at h
  | some l =>
    change some (TM2.stepAux (P.program l) v S)=some c' at h
    have hh := Option.some.inj h
    subst c'
    change some (TM2.stepAux (Q.program (f l)) v S)=_
    rw [hm,Statement.stepAux_mapLabels]

abbrev seq (P Q : Code K) : Code K where
  Label := P.Label ⊕ Q.Label
  main := Sum.inl P.main
  program
    | .inl l => linkStmt Sum.inl (.inr Q.main) (P.program l)
    | .inr l => Statement.mapLabels Sum.inr (Q.program l)

/-- Sequential programs share their stacks; no intermediate encoding or copying is needed. -/
theorem seq_exec (P Q : Code K) {d e f : Data K} {m n : ℕ}
    (hp : P.Exec d e m) (hq : Q.Exec e f n) : (seq P Q).Exec d f (m+n) := by
  obtain ⟨hp⟩ := hp
  obtain ⟨hq⟩ := hq
  have hs := successful_iterate_simulation P.step (seq P Q).step
    (linkCfg Sum.inl (.inr Q.main)) (link_step P (seq P Q) Sum.inl (.inr Q.main) (fun _=>rfl))
    hp.steps (P.start d) (P.halt e) hp.evals_in_steps
  have ht := successful_iterate_simulation Q.step (seq P Q).step
    (Statement.mapCfgLabels Sum.inr) (mapped_step Q (seq P Q) Sum.inr (fun _=>rfl))
    hq.steps (Q.start e) (Q.halt f) hq.evals_in_steps
  refine ⟨{ steps := hp.steps+hq.steps, steps_le_m := ?_, evals_in_steps := ?_ }⟩
  · rw [show hp.steps+hq.steps=hq.steps+hp.steps by omega,Function.iterate_add_apply]
    change (fun o => o.bind (seq P Q).step)^[hq.steps]
      ((fun o => o.bind (seq P Q).step)^[hp.steps]
        (some (linkCfg Sum.inl (.inr Q.main) (P.start d)))) = _
    rw [hs]
    exact ht
  · have := hp.steps_le_m
    have := hq.steps_le_m
    omega

/-- A stack guard peeks once and runs a body as long as its finite predicate succeeds. -/
abbrev whilePeek (k : K) (p : Option Bool → Bool) (P : Code K) : Code K where
  Label := Option P.Label
  main := none
  program
    | none => .peek k (fun _ b=>b) (.branch p (.goto (fun _=>some P.main)) .halt)
    | some l => linkStmt some none (P.program l)

theorem while_false (k : K) (p : Option Bool → Bool) (P : Code K) (d : Data K)
    (hp : p (d.2 k).head?=false) :
    (whilePeek k p P).Exec d ((d.2 k).head?,d.2) 1 := by
  refine ⟨{steps := 1,steps_le_m := le_rfl,evals_in_steps := ?_}⟩
  change some (TM2.stepAux ((whilePeek k p P).program none) d.1 d.2)=_
  simp [whilePeek,TM2.stepAux,hp,start,halt]

theorem while_true (k : K) (p : Option Bool → Bool) (P : Code K) {d e f : Data K} {m n : ℕ}
    (hp : p (d.2 k).head?=true)
    (hbody : P.Exec ((d.2 k).head?,d.2) e m)
    (htail : (whilePeek k p P).Exec e f n) : (whilePeek k p P).Exec d f (1+m+n) := by
  obtain ⟨hb⟩ := hbody
  obtain ⟨ht⟩ := htail
  have hs := successful_iterate_simulation P.step (whilePeek k p P).step
    (linkCfg some none) (link_step P (whilePeek k p P) some none (fun _=>rfl))
    hb.steps (P.start ((d.2 k).head?,d.2)) (P.halt e) hb.evals_in_steps
  have hg : (whilePeek k p P).step ((whilePeek k p P).start d) =
      some (linkCfg some none (P.start ((d.2 k).head?,d.2))) := by
    simp [step,TM2.step,start,whilePeek,TM2.stepAux,hp,linkCfg]
  refine ⟨{ steps := 1+hb.steps+ht.steps, steps_le_m := ?_, evals_in_steps := ?_ }⟩
  · rw [show 1+hb.steps+ht.steps=ht.steps+(hb.steps+1) by omega,
      Function.iterate_add_apply,Function.iterate_add_apply,Function.iterate_one]
    change (fun o => o.bind (whilePeek k p P).step)^[ht.steps]
      ((fun o => o.bind (whilePeek k p P).step)^[hb.steps]
        ((whilePeek k p P).step ((whilePeek k p P).start d))) = _
    rw [hg,hs]
    exact ht.evals_in_steps
  · have := hb.steps_le_m
    have := ht.steps_le_m
    omega

/-- Increase a proved runtime bound without changing the machine. -/
theorem exec_mono (P : Code K) {d e : Data K} {m n : ℕ}
    (h : P.Exec d e m) (hm : m ≤ n) : P.Exec d e n := by
  obtain ⟨h⟩ := h
  exact ⟨{ steps := h.steps, evals_in_steps := h.evals_in_steps, steps_le_m := h.steps_le_m.trans hm }⟩

abbrev ifPeek (k : K) (p : Option Bool → Bool) (P Q : Code K) : Code K where
  Label := Option (P.Label ⊕ Q.Label)
  main := none
  program
    | none => .peek k (fun _ b=>b) (.branch p
        (.goto (fun _=>some (.inl P.main))) (.goto (fun _=>some (.inr Q.main))))
    | some (.inl l) => Statement.mapLabels (fun l=>some (.inl l)) (P.program l)
    | some (.inr l) => Statement.mapLabels (fun l=>some (.inr l)) (Q.program l)

theorem ifPeek_true (k : K) (p : Option Bool → Bool) (P Q : Code K)
    {d e : Data K} {m : ℕ} (hp : p (d.2 k).head?=true)
    (h : P.Exec ((d.2 k).head?,d.2) e m) : (ifPeek k p P Q).Exec d e (m+1) := by
  obtain ⟨h⟩ := h
  have hs := successful_iterate_simulation P.step (ifPeek k p P Q).step
    (Statement.mapCfgLabels (fun l=>some (.inl l)))
    (mapped_step P (ifPeek k p P Q) (fun l=>some (.inl l)) (fun _=>rfl))
    h.steps (P.start ((d.2 k).head?,d.2)) (P.halt e) h.evals_in_steps
  refine ⟨{ steps := h.steps+1, evals_in_steps := ?_, steps_le_m := by have := h.steps_le_m; omega }⟩
  rw [Function.iterate_succ_apply]
  change (fun o=>o.bind (ifPeek k p P Q).step)^[h.steps]
    ((ifPeek k p P Q).step ((ifPeek k p P Q).start d)) = _
  have hg : (ifPeek k p P Q).step ((ifPeek k p P Q).start d) =
      some (Statement.mapCfgLabels (fun l=>some (.inl l)) (P.start ((d.2 k).head?,d.2))) := by
    simp [step,TM2.step,ifPeek,TM2.stepAux,hp,start,Statement.mapCfgLabels]
  rw [hg]
  exact hs

theorem ifPeek_false (k : K) (p : Option Bool → Bool) (P Q : Code K)
    {d e : Data K} {m : ℕ} (hp : p (d.2 k).head?=false)
    (h : Q.Exec ((d.2 k).head?,d.2) e m) : (ifPeek k p P Q).Exec d e (m+1) := by
  obtain ⟨h⟩ := h
  have hs := successful_iterate_simulation Q.step (ifPeek k p P Q).step
    (Statement.mapCfgLabels (fun l=>some (.inr l)))
    (mapped_step Q (ifPeek k p P Q) (fun l=>some (.inr l)) (fun _=>rfl))
    h.steps (Q.start ((d.2 k).head?,d.2)) (Q.halt e) h.evals_in_steps
  refine ⟨{ steps := h.steps+1, evals_in_steps := ?_, steps_le_m := by have := h.steps_le_m; omega }⟩
  rw [Function.iterate_succ_apply]
  change (fun o=>o.bind (ifPeek k p P Q).step)^[h.steps]
    ((ifPeek k p P Q).step ((ifPeek k p P Q).start d)) = _
  have hg : (ifPeek k p P Q).step ((ifPeek k p P Q).start d) =
      some (Statement.mapCfgLabels (fun l=>some (.inr l)) (Q.start ((d.2 k).head?,d.2))) := by
    simp [step,TM2.step,ifPeek,TM2.stepAux,hp,start,Statement.mapCfgLabels]
  rw [hg]
  exact hs

abbrev toMachine [Fintype K] (P : Code K) (input output : K) : FinTM2 where
  K := K
  k₀ := input
  k₁ := output
  Γ _ := Bool
  Λ := P.Label
  main := P.main
  σ := Option Bool
  initialState := none
  m := P.program

/-- Turn a structured-program proof into the actual bundled machine required by the platform. -/
noncomputable def outputs [Fintype K] (P : Code K) (input output : K) (s t : List Bool) (m : ℕ)
    (h : P.Exec (none,Function.update (fun _=>[]) input s)
      (none,Function.update (fun _=>[]) output t) m) :
    TM2OutputsInTime (toMachine P input output) s (some t) m := by
  let hr := Classical.choice h
  have hi : initList (toMachine P input output) s =
      P.start (none,Function.update (fun _=>[]) input s) := by
    simp only [initList,start,toMachine]
    congr 1
    funext k
    by_cases hk : k=input <;> simp [initList,toMachine,start,hk]
  have ho : haltList (toMachine P input output) t =
      P.halt (none,Function.update (fun _=>[]) output t) := by
    simp only [haltList,halt,toMachine]
    congr 1
    funext k
    by_cases hk : k=output <;> simp [haltList,toMachine,halt,hk]
  unfold TM2OutputsInTime
  simp only [Option.map_some,hi,ho]
  exact hr

end Code
end QMAPerfectCompleteness.Uniformity.StructuredStack
