import Mathlib.Tactic
import QMC.DiamondWires.DWEvalJobFmt
import QMC.QMA.RoutingCompile

set_option backward.isDefEq.respectTransparency false

/-!
# Polynomial-Time `PolyRAM` Compiler for Diamond-Wires Stage 2A (`DWEvalJobsRAM.lean`)

Compiles Stage 2A of the diamond-wires polynomial-time reduction (`DWEvalJobFmt.dwJobsStageRaw`)
into a verified `RAMProg 32` program proved `QAlgorithms.Complexity.PolyTimeComputable` via
`QMC.QMA.RoutingCompile.rBudgetListStage_polyTimeComputable`.

## Architecture
- **Section 1**: Memory-slice & disjointness predicates (`MemPresOutside`, `SliceAt`), `RTerm.noLoad`,
  and reusable `RAMProg 32` primitives (`rAssertZero`, `rAssertNz`, `rMax`, `rLog2`, `rWrite4`).
- **Section 2**: Pure list-equivalence bridges (`dedup`, `insertSorted`, `subseqByMask`, `idxOf?`,
  `centerDeg`, `pathDegCount`, `expandLayer` monotonicity).
- **Section 3**: Fixed workspace memory layout (`degArr`, `lenArr`, constant-size `baseWork`
  holding scalar slots, `cnt[0..8]`, `bufA`, `bufB`, `cand`, `rawV`, `verts`, `T`, and `outBase`).
- **Section 4**: Phase 1 — Header validation (`progValidateHeader`).
- **Section 5**: Phase 2 — Edge/degree/point validation & graph array precomputation.
- **Section 6**: Phase 3 — Header writer & `dwPairJobs` emitter.
- **Section 7**: Phase 4 — Shared `subsetSegs` emitter (`progEmitSegsOnly`) & `dwStarJobs`.
- **Section 8**: Phase 5 — Connected-subset layer expansion & `dwMobiusJobs` emitter.
- **Section 9**: Phase 6 — Payload finalization, `ptsFlat` copy, polynomial bounds, and
  `dwJobsStageFn_polyTimeComputable`.

- ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace QMC.DiamondWires.DWEvalJobsRAM

open QAlgorithms.Complexity QMC.QMA QMC.QMA.PolyRAM QMC.QMA.RoutingRAM QMC.QMA.RoutingCompile
open QMC.DiamondWires.LatticeEmbedding QMC.DiamondWires.DWEvalPure
open QMC.DiamondWires.DWEvalSpec QMC.DiamondWires.DWEvalJobFmt

/-! ## Section 1: Memory Predicates, `RTerm.noLoad`, and Reusable `RAMProg 32` Primitives -/

/-- `m2` agrees with `m1` on all addresses outside `[lo, hi)`. -/
private def MemPresOutside (m1 m2 : List ℕ) (lo hi : ℕ) : Prop :=
  ∀ addr, addr < lo ∨ hi ≤ addr → memRead m2 addr = memRead m1 addr

private lemma MemPresOutside.refl (m : List ℕ) (lo hi : ℕ) : MemPresOutside m m lo hi :=
  fun _ _ => rfl

private lemma MemPresOutside.trans {m1 m2 m3 : List ℕ} {lo hi : ℕ}
    (h1 : MemPresOutside m1 m2 lo hi) (h2 : MemPresOutside m2 m3 lo hi) :
    MemPresOutside m1 m3 lo hi :=
  fun addr ha => (h2 addr ha).trans (h1 addr ha)

private lemma MemPresOutside.mono {m1 m2 : List ℕ} {lo1 hi1 lo2 hi2 : ℕ}
    (h : MemPresOutside m1 m2 lo1 hi1) (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) :
    MemPresOutside m1 m2 lo2 hi2 :=
  fun addr ha => h addr (by omega)

private lemma MemPresOutside.memWrite_in {m : List ℕ} {addr v lo hi : ℕ}
    (hlo : lo ≤ addr) (hhi : addr < hi) :
    MemPresOutside m (memWrite m addr v) lo hi :=
  fun a ha => memRead_memWrite_ne m addr a v (by omega)

/-- Contiguous slice `mem[base .. base + xs.length)` equals `xs`. -/
private def SliceAt (mem : List ℕ) (base : ℕ) (xs : List ℕ) : Prop :=
  ∀ j (hj : j < xs.length), memRead mem (base + j) = xs[j]

private lemma SliceAt.nil (mem : List ℕ) (base : ℕ) : SliceAt mem base [] :=
  fun _ hj => by simp at hj

private lemma SliceAt.append {mem : List ℕ} {base : ℕ} {xs ys : List ℕ}
    (hx : SliceAt mem base xs) (hy : SliceAt mem (base + xs.length) ys) :
    SliceAt mem base (xs ++ ys) := by
  intro j hj
  by_cases hlt : j < xs.length
  · rw [List.getElem_append_left hlt]; exact hx j hlt
  · have hj' : j - xs.length < ys.length := by simp at hj; omega
    rw [List.getElem_append_right (by omega)]
    have hadd : base + j = base + xs.length + (j - xs.length) := by omega
    rw [hadd]; exact hy (j - xs.length) hj'

private lemma SliceAt.of_presOutside {m1 m2 : List ℕ} {base lo hi : ℕ} {xs : List ℕ}
    (h : SliceAt m1 base xs) (hpres : MemPresOutside m1 m2 lo hi)
    (hdisj : base + xs.length ≤ lo ∨ hi ≤ base) :
    SliceAt m2 base xs := by
  intro j hj
  rw [hpres (base + j) (by omega)]
  exact h j hj

private lemma SliceAt.getD {mem : List ℕ} {base : ℕ} {xs : List ℕ}
    (h : SliceAt mem base xs) {j : ℕ} (hj : j < xs.length) :
    memRead mem (base + j) = xs.getD j 0 := by
  rw [List.getD_eq_getElem _ _ hj]; exact h j hj

/-- Syntactic predicate: `e : RTerm` performs no memory reads (so `eval`/`maxVal` ignore `mem`). -/
private def rtermNoLoad : RTerm → Prop
  | .const _ => True
  | .reg _ => True
  | .load _ => False
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .lt a b | .eq a b =>
      rtermNoLoad a ∧ rtermNoLoad b

private lemma eval_eq_of_noLoad {e : RTerm} (h : rtermNoLoad e) (regs : Fin 32 → ℕ) (m1 m2 : List ℕ) :
    e.eval regs m1 = e.eval regs m2 := by
  induction e with
  | const _ | reg _ => rfl
  | load _ => cases h
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb
  | mod a b iha ihb | lt a b iha ihb | eq a b iha ihb =>
      simp [RTerm.eval, iha h.1, ihb h.2]

private lemma maxVal_eq_of_noLoad {e : RTerm} (h : rtermNoLoad e) (regs : Fin 32 → ℕ) (m1 m2 : List ℕ) :
    e.maxVal regs m1 = e.maxVal regs m2 := by
  induction e with
  | const _ | reg _ => rfl
  | load _ => cases h
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb
  | mod a b iha ihb | lt a b iha ihb | eq a b iha ihb =>
      simp [RTerm.maxVal, iha h.1, ihb h.2, eval_eq_of_noLoad h.1 regs m1 m2,
        eval_eq_of_noLoad h.2 regs m1 m2]

/-- If `cond ≠ 0`, clear `rOk := 0`; otherwise leave `rOk` unchanged. -/
private def rAssertZero (rOk : UReg) (cond : RTerm) : RAMProg 32 :=
  rIfNz cond (rAssign rOk (.const 0)) .skip

private lemma rAssertZero_execV {rOk : UReg} {cond : RTerm} {s : RAMState 32} {V M : ℕ}
    (hs : ValBounded s V M) (hd : cond.depth ≤ 7) (hmv : cond.maxVal s.regs s.mem ≤ V) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rOk) = (if cond.eval s.regs s.mem = 0 then s.regs (uReg rOk) else 0) ∧
      (∀ r : UReg, r ≠ rOk → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (rAssertZero rOk cond) s s' (cond.steps + 2) V M := by
  let P : RAMState 32 → Prop := fun st =>
    st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
    st.regs (uReg rOk) = (if cond.eval s.regs s.mem = 0 then s.regs (uReg rOk) else 0) ∧
    (∀ r : UReg, r ≠ rOk → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s', hbd', ⟨hm', hi', ho', hrok', hro'⟩, hex'⟩ :=
    rIfNz_execV (K := 1) hs hd hmv (P := P)
      (fun hnz t1 hbt1 hm1 hi1 ho1 hag1 => by
        obtain ⟨t2, hbt2, hm2, hi2, ho2, hr2, hag2, hex2⟩ :=
          rAssign_execV (dst := rOk) (e := .const 0) hbt1 (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
        exact ⟨t2, hbt2, ⟨hm2.trans hm1, hi2.trans hi1, ho2.trans ho1,
          by simp [hnz, hr2, RTerm.eval],
          fun r hr => by rw [hag2 r hr, hag1 (uReg r) r.isLt]⟩, hex2⟩)
      (fun hz t1 hbt1 hm1 hi1 ho1 hag1 =>
        ⟨t1, hbt1, ⟨hm1, hi1, ho1, by simp [hz, hag1 (uReg rOk) rOk.isLt],
          fun r _ => hag1 (uReg r) r.isLt⟩, ExecV.skip hbt1⟩)
  exact ⟨s', hbd', hm', hi', ho', hrok', hro', hex'⟩

/-- If `cond = 0`, clear `rOk := 0`; otherwise leave `rOk` unchanged. -/
private def rAssertNz (rOk : UReg) (cond : RTerm) : RAMProg 32 :=
  rIfNz cond .skip (rAssign rOk (.const 0))

private lemma rAssertNz_execV {rOk : UReg} {cond : RTerm} {s : RAMState 32} {V M : ℕ}
    (hs : ValBounded s V M) (hd : cond.depth ≤ 7) (hmv : cond.maxVal s.regs s.mem ≤ V) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rOk) = (if cond.eval s.regs s.mem = 0 then 0 else s.regs (uReg rOk)) ∧
      (∀ r : UReg, r ≠ rOk → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (rAssertNz rOk cond) s s' (cond.steps + 2) V M := by
  let P : RAMState 32 → Prop := fun st =>
    st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
    st.regs (uReg rOk) = (if cond.eval s.regs s.mem = 0 then 0 else s.regs (uReg rOk)) ∧
    (∀ r : UReg, r ≠ rOk → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s', hbd', ⟨hm', hi', ho', hrok', hro'⟩, hex'⟩ :=
    rIfNz_execV (K := 1) hs hd hmv (P := P)
      (fun hnz t1 hbt1 hm1 hi1 ho1 hag1 =>
        ⟨t1, hbt1, ⟨hm1, hi1, ho1, by simp [hnz, hag1 (uReg rOk) rOk.isLt],
          fun r _ => hag1 (uReg r) r.isLt⟩, ExecV.skip hbt1⟩)
      (fun hz t1 hbt1 hm1 hi1 ho1 hag1 => by
        obtain ⟨t2, hbt2, hm2, hi2, ho2, hr2, hag2, hex2⟩ :=
          rAssign_execV (dst := rOk) (e := .const 0) hbt1 (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
        exact ⟨t2, hbt2, ⟨hm2.trans hm1, hi2.trans hi1, ho2.trans ho1,
          by simp [hz, hr2, RTerm.eval],
          fun r hr => by rw [hag2 r hr, hag1 (uReg r) r.isLt]⟩, hex2⟩)
  exact ⟨s', hbd', hm', hi', ho', hrok', hro', hex'⟩

private lemma assert_chain_nz (P Q : Prop) [Decidable P] [Decidable Q] :
    (if (if Q then (1 : ℕ) else 0) = 0 then 0 else if P then 1 else 0) =
      if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma assert_chain_zero (P Q : Prop) [Decidable P] [Decidable Q] :
    (if (if Q then (1 : ℕ) else 0) = 0 then (if P then 1 else 0) else 0) =
      if P ∧ ¬Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- Update `dst := max (reg dst) e` (`e.depth ≤ 6`). -/
private def rMax (dst : UReg) (e : RTerm) : RAMProg 32 :=
  rIfNz (.lt (.reg dst) e) (rAssign dst e) .skip

private lemma rMax_execV {dst : UReg} {e : RTerm} {s : RAMState 32} {V M : ℕ}
    (hs : ValBounded s V M) (h1V : 1 ≤ V) (hd : e.depth ≤ 6) (hmv : e.maxVal s.regs s.mem ≤ V) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg dst) = max (s.regs (uReg dst)) (e.eval s.regs s.mem) ∧
      (∀ r : UReg, r ≠ dst → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (rMax dst e) s s' (2 * e.steps + 4) V M := by
  have hcd : (RTerm.lt (.reg dst) e).depth ≤ 7 := by simp [RTerm.depth]; omega
  have hcmv : (RTerm.lt (.reg dst) e).maxVal s.regs s.mem ≤ V := by
    simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
    refine ⟨⟨hs.1 _, hmv⟩, ?_⟩; split_ifs <;> omega
  obtain ⟨s', hbd', ⟨hm', hi', ho', hrd, hro⟩, hex'⟩ :=
    rIfNz_execV (cond := .lt (.reg dst) e) (thn := rAssign dst e) (els := .skip)
      (K := max e.steps 1) hs hcd hcmv
      (P := fun st => st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
        st.regs (uReg dst) = max (s.regs (uReg dst)) (e.eval s.regs s.mem) ∧
        (∀ r : UReg, r ≠ dst → st.regs (uReg r) = s.regs (uReg r)))
      (fun hnz s1 hbd1 hm1 hi1 ho1 hag1 => by
        have hlt : s.regs (uReg dst) < e.eval s.regs s.mem := by
          simp only [RTerm.eval] at hnz; split_ifs at hnz with h <;> [exact h; contradiction]
        have hmv1 : e.maxVal s1.regs s1.mem ≤ V := by rw [hm1, e.maxVal_congr hag1]; exact hmv
        obtain ⟨s2, hbd2, hm2, hi2, ho2, hr2, hag2, hex2⟩ := rAssign_execV (dst := dst) hbd1 (by omega) hmv1
        refine ⟨s2, hbd2, ⟨hm2.trans hm1, hi2.trans hi1, ho2.trans ho1, ?_, ?_⟩,
          hex2.mono (le_max_left _ _) le_rfl le_rfl⟩
        · rw [hr2, hm1, e.eval_congr hag1, Nat.max_eq_right (Nat.le_of_lt hlt)]
        · intro r hr; rw [hag2 r hr]; exact hag1 (uReg r) r.isLt)
      (fun hz s1 hbd1 hm1 hi1 ho1 hag1 => by
        have hnlt : ¬ s.regs (uReg dst) < e.eval s.regs s.mem := by
          simp only [RTerm.eval] at hz; intro hlt; simp [hlt] at hz
        refine ⟨s1, hbd1, ⟨hm1, hi1, ho1, ?_, fun r _ => hag1 (uReg r) r.isLt⟩,
          (ExecV.skip hbd1).mono (le_max_right _ _) le_rfl le_rfl⟩
        rw [hag1 (uReg dst) dst.isLt, Nat.max_eq_left (Nat.le_of_not_lt hnlt)])
  refine ⟨s', hbd', hm', hi', ho', hrd, hro, hex'.mono ?_ le_rfl le_rfl⟩
  simp only [RTerm.steps]; omega

private lemma nat_log2_le_self (n : ℕ) : Nat.log2 n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 2
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> decide
    · rw [Nat.log2_def]; simp only [show 2 ≤ n by omega, ↓reduceIte]
      have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      have := ih (n / 2) hlt; omega

/-- Compute `Nat.log2 (reg rIn)` into `rOut` using `rTmp` as scratch (`rTmp ≠ rOut`) in `O(log N)` steps. -/
private def rLog2 (rIn rTmp rOut : UReg) : RAMProg 32 :=
  rSeq [
    rAssign rTmp (.reg rIn),
    rAssign rOut (.const 0),
    .setConst (sReg 1) 1,
    .lt (sReg 1) (uReg rTmp) (sReg 0),
    .whileNz (sReg 0) (rSeq [
      rAssign rTmp (.div (.reg rTmp) (.const 2)),
      rAssign rOut (.add (.reg rOut) (.const 1)),
      .setConst (sReg 1) 1,
      .lt (sReg 1) (uReg rTmp) (sReg 0)
    ])
  ]

private lemma rLog2_execV {rIn rTmp rOut : UReg} {N : ℕ} {s : RAMState 32} {V M : ℕ}
    (hne : rTmp ≠ rOut) (hs : ValBounded s V M) (h2V : 2 ≤ V) (hN : s.regs (uReg rIn) = N) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rOut) = Nat.log2 N ∧
      (∀ r : UReg, r ≠ rTmp → r ≠ rOut → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (rLog2 rIn rTmp rOut) s s' (12 * (Nat.log2 N + 1) + 10) V M := by
  have hNV : N ≤ V := by rw [← hN]; exact hs.1 _
  obtain ⟨s1, hbd1, hm1, hi1, ho1, hrTmp1, hag1, hex1⟩ :=
    rAssign_execV (dst := rTmp) (e := .reg rIn) hs (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hs.1 _)
  rw [RTerm.eval, hN] at hrTmp1
  obtain ⟨s2, hbd2, hm2, hi2, ho2, hrOut2, hag2, hex2⟩ :=
    rAssign_execV (dst := rOut) (e := .const 0) hbd1 (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
  rw [RTerm.eval] at hrOut2
  have hs2_tmp : s2.regs (uReg rTmp) = N := by rw [hag2 rTmp hne, hrTmp1]
  let s3 := s2.setReg (sReg 1) 1
  have hbd3 : ValBounded s3 V M := hbd2.setReg (by omega)
  have hex3 : ExecV (.setConst (sReg 1) 1) s2 s3 1 V M := fun B hB =>
    ⟨1, le_rfl, .setConst (hbd2.toBounded hB) (hbd3.toBounded hB)⟩
  let c0 := if 1 < N then 1 else 0
  let s4 := s3.setReg (sReg 0) c0
  have hbd4 : ValBounded s4 V M := hbd3.setReg (by dsimp [c0]; split_ifs <;> omega)
  have hs3_1 : s3.regs (sReg 1) = 1 := by simp [s3, RAMState.setReg]
  have hs3_tmp : s3.regs (uReg rTmp) = N := by simp [s3, RAMState.setReg, hs2_tmp]
  have hex4 : ExecV (.lt (sReg 1) (uReg rTmp) (sReg 0)) s3 s4 1 V M := fun B hB =>
    ⟨1, le_rfl, by
      have h := RAMProg.ExecExact.lt (a := sReg 1) (b := uReg rTmp) (dst := sReg 0)
        (hbd3.toBounded hB) (by simpa [s4, c0, hs3_1, hs3_tmp] using hbd4.toBounded hB)
      simpa [s4, c0, hs3_1, hs3_tmp] using h⟩
  let body := rSeq [
    rAssign rTmp (.div (.reg rTmp) (.const 2)),
    rAssign rOut (.add (.reg rOut) (.const 1)),
    .setConst (sReg 1) 1,
    .lt (sReg 1) (uReg rTmp) (sReg 0)
  ]
  have hloop : ∀ (n : ℕ) (st : RAMState 32),
      ValBounded st V M →
      st.regs (uReg rTmp) = n →
      st.regs (uReg rOut) + Nat.log2 n = Nat.log2 N →
      st.regs (sReg 0) = (if 1 < n then 1 else 0) →
      ∃ st' : RAMState 32, ValBounded st' V M ∧
        st'.mem = st.mem ∧ st'.inp = st.inp ∧ st'.out = st.out ∧
        st'.regs (uReg rOut) = Nat.log2 N ∧
        (∀ r : UReg, r ≠ rTmp → r ≠ rOut → st'.regs (uReg r) = st.regs (uReg r)) ∧
        ExecV (.whileNz (sReg 0) body) st st' (12 * (Nat.log2 n + 1) + 2) V M := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro st hbd htmp hacc hs0
      by_cases hlt : 1 < n
      · have hnz : st.regs (sReg 0) ≠ 0 := by simp [hs0, hlt]
        have hlogn : Nat.log2 n = Nat.log2 (n / 2) + 1 := by
          rw [Nat.log2_def]; simp only [show 2 ≤ n by omega, ↓reduceIte]
        have hdiv_mv : (RTerm.div (.reg rTmp) (.const 2)).maxVal st.regs st.mem ≤ V := by
          simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
          exact ⟨⟨hbd.1 _, h2V⟩, (Nat.div_le_self _ _).trans (hbd.1 _)⟩
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hrt1, hagt1, hext1⟩ :=
          rAssign_execV (dst := rTmp) (e := .div (.reg rTmp) (.const 2)) hbd (by simp [RTerm.depth]) hdiv_mv
        simp only [RTerm.eval, htmp] at hrt1
        have ht1_out : t1.regs (uReg rOut) = st.regs (uReg rOut) := hagt1 rOut hne.symm
        have hout1_le : st.regs (uReg rOut) + 1 ≤ V := by
          have := nat_log2_le_self N; omega
        have hadd_mv : (RTerm.add (.reg rOut) (.const 1)).maxVal t1.regs t1.mem ≤ V := by
          simp only [RTerm.maxVal, RTerm.eval, ht1_out, max_le_iff]
          exact ⟨⟨by omega, by omega⟩, hout1_le⟩
        obtain ⟨t2, hbt2, hmt2, hit2, hot2, hrt2, hagt2, hext2⟩ :=
          rAssign_execV (dst := rOut) (e := .add (.reg rOut) (.const 1)) hbt1 (by simp [RTerm.depth]) hadd_mv
        simp only [RTerm.eval, ht1_out] at hrt2
        have ht2_tmp : t2.regs (uReg rTmp) = n / 2 := by rw [hagt2 rTmp hne, hrt1]
        let t3 := t2.setReg (sReg 1) 1
        have hbt3 : ValBounded t3 V M := hbt2.setReg (by omega)
        have hext3 : ExecV (.setConst (sReg 1) 1) t2 t3 1 V M := fun B hB =>
          ⟨1, le_rfl, .setConst (hbt2.toBounded hB) (hbt3.toBounded hB)⟩
        let c1 := if 1 < n / 2 then 1 else 0
        let t4 := t3.setReg (sReg 0) c1
        have hbt4 : ValBounded t4 V M := hbt3.setReg (by dsimp [c1]; split_ifs <;> omega)
        have ht3_1 : t3.regs (sReg 1) = 1 := by simp [t3, RAMState.setReg]
        have ht3_tmp : t3.regs (uReg rTmp) = n / 2 := by simp [t3, RAMState.setReg, ht2_tmp]
        have hext4 : ExecV (.lt (sReg 1) (uReg rTmp) (sReg 0)) t3 t4 1 V M := fun B hB =>
          ⟨1, le_rfl, by
            have h := RAMProg.ExecExact.lt (a := sReg 1) (b := uReg rTmp) (dst := sReg 0)
              (hbt3.toBounded hB) (by simpa [t4, c1, ht3_1, ht3_tmp] using hbt4.toBounded hB)
            simpa [t4, c1, ht3_1, ht3_tmp] using h⟩
        have hdiv_lt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        obtain ⟨tEnd, hbtE, hmtE, hitE, hotE, hrtE, hagtE, hextE⟩ :=
          ih (n / 2) hdiv_lt t4 hbt4
            (by simp [t4, RAMState.setReg, ht3_tmp])
            (by simp [t4, t3, RAMState.setReg, hrt2]; omega)
            (by simp [t4, RAMState.setReg, c1])
        refine ⟨tEnd, hbtE, hmtE.trans (hmt2.trans hmt1), hitE.trans (hit2.trans hit1),
          hotE.trans (hot2.trans hot1), hrtE, ?_, fun B hB => ?_⟩
        · intro r hr1 hr2
          rw [hagtE r hr1 hr2]
          simp [t4, t3, RAMState.setReg, hagt2 r hr2, hagt1 r hr1]
        · obtain ⟨kb, hkb, hxb⟩ := (hext1.seq (hext2.seq (hext3.seq hext4))) B hB
          obtain ⟨kl, hkl, hxl⟩ := hextE B hB
          have hst : (RTerm.div (.reg rTmp) (.const 2)).steps = 3 := rfl
          have hst2 : (RTerm.add (.reg rOut) (.const 1)).steps = 3 := rfl
          refine ⟨1 + kb + kl, ?_, .whileNz_true hnz hxb hxl⟩
          omega
      · have hz : st.regs (sReg 0) = 0 := by simp [hs0, hlt]
        have hlog0 : Nat.log2 n = 0 := by
          have : n = 0 ∨ n = 1 := by omega
          rcases this with rfl | rfl <;> decide
        exact ⟨st, hbd, rfl, rfl, rfl, by omega, fun _ _ _ => rfl, fun B hB =>
          ⟨1, by omega, .whileNz_false (hbd.toBounded hB) hz⟩⟩
  obtain ⟨sEnd, hbdE, hmE, hiE, hoE, hrE, hagE, hexE⟩ :=
    hloop N s4 hbd4
      (by simp [s4, RAMState.setReg, hs3_tmp])
      (by simp [s4, s3, RAMState.setReg, hrOut2])
      (by simp [s4, RAMState.setReg, c0])
  refine ⟨sEnd, hbdE, hmE.trans (hm2.trans hm1), hiE.trans (hi2.trans hi1),
    hoE.trans (ho2.trans ho1), hrE, ?_, ?_⟩
  · intro r hr1 hr2
    rw [hagE r hr1 hr2]
    simp [s4, s3, RAMState.setReg, hag2 r hr2, hag1 r hr1]
  · exact (hex1.seq (hex2.seq (hex3.seq (hex4.seq hexE)))).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl

/-- Write 4 load-free `RTerm` values to `mem[rPtr .. rPtr + 3]` and advance `rPtr += 4`. -/
private def rWrite4 (rPtr : UReg) (e0 e1 e2 e3 : RTerm) : RAMProg 32 :=
  rSeq [
    rStore (.reg rPtr) e0,
    rStore (.add (.reg rPtr) (.const 1)) e1,
    rStore (.add (.reg rPtr) (.const 2)) e2,
    rStore (.add (.reg rPtr) (.const 3)) e3,
    rAssign rPtr (.add (.reg rPtr) (.const 4))
  ]

private lemma rWrite4_execV {rPtr : UReg} {e0 e1 e2 e3 : RTerm} {ptr V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (hptr : s.regs (uReg rPtr) = ptr)
    (hptrV : ptr + 4 ≤ V) (hptrM : ptr + 4 ≤ M)
    (hnl1 : rtermNoLoad e1) (hnl2 : rtermNoLoad e2) (hnl3 : rtermNoLoad e3)
    (hd0 : e0.depth ≤ 6) (hd1 : e1.depth ≤ 6) (hd2 : e2.depth ≤ 6) (hd3 : e3.depth ≤ 6)
    (hv0 : e0.maxVal s.regs s.mem ≤ V) (hv1 : e1.maxVal s.regs s.mem ≤ V)
    (hv2 : e2.maxVal s.regs s.mem ≤ V) (hv3 : e3.maxVal s.regs s.mem ≤ V) :
    let v0 := e0.eval s.regs s.mem
    let v1 := e1.eval s.regs s.mem
    let v2 := e2.eval s.regs s.mem
    let v3 := e3.eval s.regs s.mem
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      SliceAt s'.mem ptr [v0, v1, v2, v3] ∧
      MemPresOutside s.mem s'.mem ptr (ptr + 4) ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rPtr) = ptr + 4 ∧
      (∀ r : UReg, r ≠ rPtr → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (rWrite4 rPtr e0 e1 e2 e3) s s'
        (e0.steps + e1.steps + e2.steps + e3.steps + 18) V M := by
  intro v0 v1 v2 v3
  have hag_trans : ∀ {a b c : Fin 32 → ℕ}, AgreeBelow 24 a b → AgreeBelow 24 b c → AgreeBelow 24 a c :=
    fun h1 h2 i hi => (h1 i hi).trans (h2 i hi)
  obtain ⟨s1, hb1, hm1, hi1, ho1, hag1, hx1⟩ :=
    rStore_execV (addr := .reg rPtr) (val := e0) hs (by simp [RTerm.depth]) hd0
      (by simp [RTerm.maxVal, hptr]; omega) hv0 (by simp [RTerm.eval, hptr]; omega)
  simp only [RTerm.eval, hptr] at hm1
  have hs1_ptr : s1.regs (uReg rPtr) = ptr := by rw [hag1 (uReg rPtr) rPtr.isLt, hptr]
  have hv1' : e1.maxVal s1.regs s1.mem ≤ V := by
    rw [e1.maxVal_congr hag1, maxVal_eq_of_noLoad hnl1 s.regs s1.mem s.mem]; exact hv1
  obtain ⟨s2, hb2, hm2, hi2, ho2, hag2, hx2⟩ :=
    rStore_execV (addr := .add (.reg rPtr) (.const 1)) (val := e1) hb1 (by simp [RTerm.depth]) hd1
      (by simp only [RTerm.maxVal, RTerm.eval, hs1_ptr, max_le_iff]; and_intros <;> omega)
      hv1' (by simp [RTerm.eval, hs1_ptr]; omega)
  have he1_eq : e1.eval s1.regs s1.mem = v1 := by
    rw [e1.eval_congr hag1, eval_eq_of_noLoad hnl1 s.regs s1.mem s.mem]
  simp only [RTerm.eval, hs1_ptr, he1_eq] at hm2
  have hag20 : AgreeBelow 24 s2.regs s.regs := hag_trans hag2 hag1
  have hs2_ptr : s2.regs (uReg rPtr) = ptr := by rw [hag20 (uReg rPtr) rPtr.isLt, hptr]
  have hv2' : e2.maxVal s2.regs s2.mem ≤ V := by
    rw [e2.maxVal_congr hag20, maxVal_eq_of_noLoad hnl2 s.regs s2.mem s.mem]; exact hv2
  obtain ⟨s3, hb3, hm3, hi3, ho3, hag3, hx3⟩ :=
    rStore_execV (addr := .add (.reg rPtr) (.const 2)) (val := e2) hb2 (by simp [RTerm.depth]) hd2
      (by simp only [RTerm.maxVal, RTerm.eval, hs2_ptr, max_le_iff]; and_intros <;> omega)
      hv2' (by simp [RTerm.eval, hs2_ptr]; omega)
  have he2_eq : e2.eval s2.regs s2.mem = v2 := by
    rw [e2.eval_congr hag20, eval_eq_of_noLoad hnl2 s.regs s2.mem s.mem]
  simp only [RTerm.eval, hs2_ptr, he2_eq] at hm3
  have hag30 : AgreeBelow 24 s3.regs s.regs := hag_trans hag3 hag20
  have hs3_ptr : s3.regs (uReg rPtr) = ptr := by rw [hag30 (uReg rPtr) rPtr.isLt, hptr]
  have hv3' : e3.maxVal s3.regs s3.mem ≤ V := by
    rw [e3.maxVal_congr hag30, maxVal_eq_of_noLoad hnl3 s.regs s3.mem s.mem]; exact hv3
  obtain ⟨s4, hb4, hm4, hi4, ho4, hag4, hx4⟩ :=
    rStore_execV (addr := .add (.reg rPtr) (.const 3)) (val := e3) hb3 (by simp [RTerm.depth]) hd3
      (by simp only [RTerm.maxVal, RTerm.eval, hs3_ptr, max_le_iff]; and_intros <;> omega)
      hv3' (by simp [RTerm.eval, hs3_ptr]; omega)
  have he3_eq : e3.eval s3.regs s3.mem = v3 := by
    rw [e3.eval_congr hag30, eval_eq_of_noLoad hnl3 s.regs s3.mem s.mem]
  simp only [RTerm.eval, hs3_ptr, he3_eq] at hm4
  have hag40 : AgreeBelow 24 s4.regs s.regs := hag_trans hag4 hag30
  have hs4_ptr : s4.regs (uReg rPtr) = ptr := by rw [hag40 (uReg rPtr) rPtr.isLt, hptr]
  obtain ⟨s5, hb5, hm5, hi5, ho5, hr5, hag5, hx5⟩ :=
    rAssign_execV (dst := rPtr) (e := .add (.reg rPtr) (.const 4)) hb4 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs4_ptr, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, hs4_ptr] at hr5
  have hmem_s5 : s5.mem = memWrite (memWrite (memWrite (memWrite s.mem ptr v0) (ptr + 1) v1) (ptr + 2) v2) (ptr + 3) v3 := by
    rw [hm5, hm4, hm3, hm2, hm1]
  refine ⟨s5, hb5, ?_, ?_, hi5.trans (hi4.trans (hi3.trans (hi2.trans hi1))),
    ho5.trans (ho4.trans (ho3.trans (ho2.trans ho1))), hr5, ?_, ?_⟩
  · intro j hj
    rw [hmem_s5]
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by simp at hj; omega
    rcases hj4 with rfl | rfl | rfl | rfl
    · simp only [Nat.add_zero, List.getElem_cons_zero]
      rw [memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega),
        memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_self]
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega),
        memRead_memWrite_self]
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_self]
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [memRead_memWrite_self]
  · rw [hmem_s5]
    exact (((MemPresOutside.memWrite_in (by omega) (by omega)).trans
      (MemPresOutside.memWrite_in (by omega) (by omega))).trans
      (MemPresOutside.memWrite_in (by omega) (by omega))).trans
      (MemPresOutside.memWrite_in (by omega) (by omega))
  · intro r hr
    rw [hag5 r hr, hag40 (uReg r) r.isLt]
  · exact (hx1.seq (hx2.seq (hx3.seq (hx4.seq hx5)))).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl

/-! ## Section 2: Pure List-Equivalence Bridges -/

/-- Keep the last occurrence of every element in `xs` — exact index-loop characterization of `List.dedup`! -/
private def dedupPrefix (xs : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).filterMap fun j =>
    let x := xs.getD j 0
    if (List.range (xs.length - (j + 1))).any (fun d => decide (xs.getD (j + 1 + d) 0 = x))
    then none else some x

private lemma dedupPrefix_zero (xs : List ℕ) : dedupPrefix xs 0 = [] := rfl

private lemma dedupPrefix_succ (xs : List ℕ) (k : ℕ) :
    dedupPrefix xs (k + 1) = dedupPrefix xs k ++
      (if (List.range (xs.length - (k + 1))).any (fun d => decide (xs.getD (k + 1 + d) 0 = xs.getD k 0))
       then [] else [xs.getD k 0]) := by
  unfold dedupPrefix
  rw [List.range_succ, List.filterMap_append]
  congr 1
  simp only [List.filterMap_cons, List.filterMap_nil]
  split_ifs <;> rfl

private lemma any_range_mem_iff (xs : List ℕ) (x : ℕ) :
    (List.range xs.length).any (fun d => decide (xs.getD d 0 = x)) = true ↔ x ∈ xs := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨d, hd, heq⟩
    have hlt : d < xs.length := List.mem_range.mp hd
    simp only [decide_eq_true_eq, List.getD_eq_getElem _ _ hlt] at heq
    rw [← heq]; exact List.getElem_mem hlt
  · intro hx
    obtain ⟨d, hd, rfl⟩ := List.getElem_of_mem hx
    exact ⟨d, List.mem_range.mpr hd, by rw [List.getD_eq_getElem _ _ hd]; simp⟩

private lemma dedupPrefix_full (xs : List ℕ) : dedupPrefix xs xs.length = xs.dedup := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have hstep : dedupPrefix (a :: rest) (a :: rest).length =
        (if (List.range rest.length).any (fun d => decide (rest.getD d 0 = a)) then [] else [a]) ++
        dedupPrefix rest rest.length := by
      unfold dedupPrefix
      simp only [List.length_cons]
      rw [List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
      have h0 : (rest.length + 1 - (0 + 1)) = rest.length := by omega
      have hfun0 : (fun d => decide ((a :: rest).getD (0 + 1 + d) 0 = a)) =
          (fun d => decide (rest.getD d 0 = a)) := by
        funext d; rw [show 0 + 1 + d = d + 1 by omega, List.getD_cons_succ]
      simp only [h0, List.getD_cons_zero, hfun0]
      have htail : ((List.range rest.length).filterMap ((fun j =>
            if (List.range (rest.length + 1 - (j + 1))).any
                (fun d => decide ((a :: rest).getD (j + 1 + d) 0 = (a :: rest).getD j 0))
            then none else some ((a :: rest).getD j 0)) ∘ Nat.succ)) =
          (List.range rest.length).filterMap (fun j =>
            if (List.range (rest.length - (j + 1))).any
                (fun d => decide (rest.getD (j + 1 + d) 0 = rest.getD j 0))
            then none else some (rest.getD j 0)) := by
        refine List.filterMap_congr fun j _ => ?_
        have hsub : rest.length + 1 - (j.succ + 1) = rest.length - (j + 1) := by omega
        have hf : (fun d => decide ((a :: rest).getD (j.succ + 1 + d) 0 = rest.getD j 0)) =
            (fun d => decide (rest.getD (j + 1 + d) 0 = rest.getD j 0)) := by
          funext d
          have hidx : j.succ + 1 + d = (j + 1 + d) + 1 := by omega
          rw [hidx, List.getD_cons_succ]
        simp only [Function.comp_apply, hsub, List.getD_cons_succ, hf]
      rw [htail]
      split_ifs <;> simp
    rw [hstep, ih]
    by_cases hmem : a ∈ rest
    · have hany : (List.range rest.length).any (fun d => decide (rest.getD d 0 = a)) = true :=
        (any_range_mem_iff rest a).mpr hmem
      rw [hany, List.dedup_cons_of_mem' (List.mem_dedup.mpr hmem)]; simp
    · have hany : (List.range rest.length).any (fun d => decide (rest.getD d 0 = a)) = false := by
        cases h : (List.range rest.length).any (fun d => decide (rest.getD d 0 = a))
        · rfl
        · exact absurd ((any_range_mem_iff rest a).mp h) hmem
      rw [hany, List.dedup_cons_of_notMem hmem]; simp

/-- Single-pass prefix state for `insertSorted x S` (matches RAM placement loop). -/
private def insertLoopAux (x : ℕ) : Bool → List ℕ → List ℕ → List ℕ
  | placed, acc, [] => if placed then acc else acc ++ [x]
  | placed, acc, a :: rest =>
      if !placed && x < a then insertLoopAux x true (acc ++ [x, a]) rest
      else insertLoopAux x placed (acc ++ [a]) rest

private lemma insertLoopAux_true (x : ℕ) (acc rest : List ℕ) :
    insertLoopAux x true acc rest = acc ++ rest := by
  induction rest generalizing acc with
  | nil => simp [insertLoopAux]
  | cons a tl ih => simp [insertLoopAux, ih, List.append_assoc]

private lemma insertLoopAux_eq_insertSorted (x : ℕ) (S acc : List ℕ) (hx : x ∉ S) :
    insertLoopAux x false acc S = acc ++ insertSorted x S := by
  induction S generalizing acc with
  | nil => simp [insertLoopAux, insertSorted]
  | cons a rest ih =>
    have hxa : x ≠ a := fun h => hx (h ▸ List.mem_cons_self)
    have hxr : x ∉ rest := fun h => hx (List.mem_cons_of_mem _ h)
    unfold insertLoopAux insertSorted
    by_cases hlt : x < a
    · simp only [Bool.not_false, Bool.true_and, hlt, decide_true, ↓reduceIte, insertLoopAux_true,
        List.append_assoc, List.cons_append, List.nil_append]
    · simp only [Bool.not_false, Bool.true_and, hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hxa]
      rw [ih (acc ++ [a]) hxr, List.append_assoc, List.singleton_append]

/-- Bit-loop prefix characterization of `subseqByMask S mask`. -/
private def maskPrefix (S : List ℕ) (mask k : ℕ) : List ℕ :=
  (List.range k).filterMap fun i =>
    if (mask / 2 ^ i) % 2 = 1 then some (S.getD i 0) else none

private lemma maskPrefix_zero (S : List ℕ) (mask : ℕ) : maskPrefix S mask 0 = [] := rfl

private lemma maskPrefix_succ (S : List ℕ) (mask k : ℕ) :
    maskPrefix S mask (k + 1) = maskPrefix S mask k ++
      (if (mask / 2 ^ k) % 2 = 1 then [S.getD k 0] else []) := by
  unfold maskPrefix
  rw [List.range_succ, List.filterMap_append]
  congr 1
  simp only [List.filterMap_cons, List.filterMap_nil]
  split_ifs <;> rfl

private lemma maskPrefix_full (S : List ℕ) (mask : ℕ) :
    maskPrefix S mask S.length = subseqByMask S mask := by
  induction S generalizing mask with
  | nil => rfl
  | cons a rest ih =>
    unfold maskPrefix subseqByMask
    simp only [List.length_cons, subseqByMask.go]
    rw [List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    simp only [pow_zero, Nat.div_one, List.getD_cons_zero]
    have htail : ((List.range rest.length).filterMap ((fun i =>
          if (mask / 2 ^ i) % 2 = 1 then some ((a :: rest).getD i 0) else none) ∘ Nat.succ)) =
        maskPrefix rest (mask / 2) rest.length := by
      unfold maskPrefix
      refine List.filterMap_congr fun i _ => ?_
      simp only [Function.comp_apply, List.getD_cons_succ, pow_succ', Nat.div_div_eq_div_mul]
    rw [htail, ih (mask / 2)]
    split_ifs <;> rfl

/-- First-occurrence scan characterization of `List.idxOf?` with sentinel `xs.length`. -/
private def scanIdxAux (xs : List ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => xs.length
  | k + 1 =>
    let prev := scanIdxAux xs x k
    if prev = xs.length ∧ xs.getD k 0 = x then k else prev

private lemma idxOf?_append_singleton (a : List ℕ) (b x : ℕ) :
    (a ++ [b]).idxOf? x =
      match a.idxOf? x with
      | some i => some i
      | none => if b = x then some a.length else none := by
  induction a with
  | nil =>
    simp only [List.nil_append, List.idxOf?, List.findIdx?_nil, List.findIdx?_cons, List.length_nil]
    by_cases h : b = x
    · subst h; simp
    · simp [beq_false_of_ne h, h]
  | cons y rest ih =>
    simp only [List.cons_append, List.idxOf?, List.findIdx?_cons, List.length_cons] at ih ⊢
    by_cases hyx : (y == x) = true
    · simp [hyx]
    · simp only [hyx, Bool.false_eq_true, ↓reduceIte, ih]
      cases h : rest.findIdx? (· == x) with
      | some i => simp
      | none =>
        by_cases hbx : b = x <;> simp [hbx]

private lemma idxOf?_lt_length {a : List ℕ} {x i : ℕ} (h : a.idxOf? x = some i) : i < a.length := by
  induction a generalizing i with
  | nil => simp [List.idxOf?] at h
  | cons y rest ih =>
    simp only [List.idxOf?, List.findIdx?_cons, List.length_cons] at h ⊢
    by_cases hyx : (y == x) = true
    · simp only [hyx, ↓reduceIte, Option.some.injEq] at h; omega
    · simp only [hyx, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨j, hj, rfl⟩
      have := ih hj; omega

private lemma scanIdxAux_take (xs : List ℕ) (x : ℕ) :
    ∀ k ≤ xs.length, scanIdxAux xs x k = ((xs.take k).idxOf? x).getD xs.length := by
  intro k
  induction k with
  | zero => intro _; simp [scanIdxAux, List.idxOf?]
  | succ k ih =>
    intro hk
    have hlt : k < xs.length := by omega
    rw [List.take_succ_eq_append_getElem hlt, idxOf?_append_singleton]
    unfold scanIdxAux
    rw [ih (by omega), List.getD_eq_getElem _ _ hlt]
    cases h : (xs.take k).idxOf? x with
    | some i =>
      have hi : i < (xs.take k).length := idxOf?_lt_length h
      have htk : (xs.take k).length = k := List.length_take_of_le (by omega)
      simp only [Option.getD_some, show ¬ (i = xs.length ∧ xs[k]'hlt = x) by omega, ↓reduceIte]
    | none =>
      have htk : (xs.take k).length = k := List.length_take_of_le (by omega)
      simp only [Option.getD_none, true_and, htk]
      by_cases heq : xs[k]'hlt = x <;> simp [heq]

private lemma scanIdxAux_le (xs : List ℕ) (x k : ℕ) (hk : k ≤ xs.length) :
    scanIdxAux xs x k ≤ xs.length := by
  rw [scanIdxAux_take xs x k hk]
  cases h : (xs.take k).idxOf? x with
  | none => simp
  | some i =>
    have hi := idxOf?_lt_length h
    have htk : (xs.take k).length = k := List.length_take_of_le hk
    simp; omega

private lemma scanIdxAux_full (xs : List ℕ) (x : ℕ) :
    scanIdxAux xs x xs.length = (xs.idxOf? x).getD xs.length := by
  simpa using scanIdxAux_take xs x xs.length le_rfl

/-- Monotonicity of list length under any length-nondecreasing `foldl`. -/
private lemma foldl_length_le_of_step {α β : Type*} (l : List α) (f : List β → α → List β)
    (hstep : ∀ acc x, acc.length ≤ (f acc x).length) (init : List β) :
    init.length ≤ (l.foldl f init).length := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (hstep init a) (ih (f init a))

private lemma edgesTouch_attachWireLens (L h : ℕ) (edges : List (ℕ × ℕ × ℕ)) (e1 e2 : ℕ) :
    edgesTouch (attachWireLens L h edges) e1 e2 = edgesTouch edges e1 e2 := by
  have hget : ∀ i, ((attachWireLens L h edges).getD i (0, 0, 0)).1 = (edges.getD i (0, 0, 0)).1 ∧
      ((attachWireLens L h edges).getD i (0, 0, 0)).2.1 = (edges.getD i (0, 0, 0)).2.1 := fun i => by
    by_cases hi : i < edges.length
    · rw [List.getD_eq_getElem _ _ (by rw [attachWireLens_length]; exact hi),
          List.getD_eq_getElem _ _ hi, attachWireLens_getElem L h edges hi]
      exact ⟨rfl, rfl⟩
    · rw [List.getD_eq_default _ _ (by rw [attachWireLens_length]; omega),
          List.getD_eq_default _ _ (by omega)]
      exact ⟨rfl, rfl⟩
  unfold edgesTouch
  dsimp only
  rw [(hget e1).1, (hget e1).2, (hget e2).1, (hget e2).2]

/-! ## Section 3: Workspace Memory Layout & Global Register Conventions -/

private abbrev rBIn  : UReg := 0
private abbrev rXsL  : UReg := 1
private abbrev rOk   : UReg := 2
private abbrev rWork : UReg := 3
private abbrev rOutB : UReg := 4
private abbrev rOutP : UReg := 5
private abbrev rNJob : UReg := 6
private abbrev rBLen : UReg := 7

private def dwK1 (k_cut : ℕ) : ℕ := k_cut + 1
private def dwCLay (k_cut : ℕ) : ℕ := (6 * (k_cut + 1)) ^ k_cut
private def dwLaySz (k_cut : ℕ) : ℕ := dwCLay k_cut * dwK1 k_cut

private def slotRoot    : ℕ := 0
private def slotNumE    : ℕ := 1
private def slotR       : ℕ := 2
private def slotKCut    : ℕ := 3
private def slotCurLen  : ℕ := 4
private def slotNextLen : ℕ := 5
private def slotMaskLim : ℕ := 6
private def slotCntAddr : ℕ := 7

private def dwOffCnt   : ℕ := 16
private def dwOffBufA  : ℕ := 25
private def dwOffBufB  (k_cut : ℕ) : ℕ := 25 + dwLaySz k_cut
private def dwOffCand  (k_cut : ℕ) : ℕ := 25 + 2 * dwLaySz k_cut
private def dwOffRawV  (k_cut : ℕ) : ℕ := 25 + 2 * dwLaySz k_cut + dwK1 k_cut
private def dwOffVerts (k_cut : ℕ) : ℕ := 25 + 2 * dwLaySz k_cut + 3 * dwK1 k_cut
private def dwOffT     (k_cut : ℕ) : ℕ := 25 + 2 * dwLaySz k_cut + 5 * dwK1 k_cut
private def dwWorkSz   (k_cut : ℕ) : ℕ := 25 + 2 * dwLaySz k_cut + 6 * dwK1 k_cut

/-- Layer storage predicate: `layer` (`layer.length ≤ C_lay`, each subset of length `m ≤ K1`)
    lives at `base + idx * K1 .. base + idx * K1 + m - 1`. -/
private def LayerAt (mem : List ℕ) (base k_cut m : ℕ) (layer : List (List ℕ)) : Prop :=
  layer.length ≤ dwCLay k_cut ∧
  ∀ idx (hidx : idx < layer.length),
    (layer[idx]'hidx).length = m ∧
    SliceAt mem (base + idx * dwK1 k_cut) (layer[idx]'hidx)

/-! ## Section 4: Phase 1 — Header Validation (`progValidateHeader`) -/

private abbrev headerOkProp (c_t_g c_t0_g bIn : ℕ) (xs : List ℕ) : Prop :=
  9 ≤ xs.length ∧
  let nS := xs.getD 0 0
  let q := xs.getD 1 0
  let t := xs.getD 2 0
  let h := xs.getD 3 0
  let aZ := xs.getD 4 0
  let bZ := xs.getD 5 0
  let N := xs.getD 6 0
  let numEdges := xs.getD 7 0
  let numPts := xs.getD 8 0
  xs.length = 9 + 3 * numEdges + 2 * numPts ∧
  1 ≤ nS ∧ 1 ≤ q ∧ 12 ≤ t ∧ 3 * h ≤ t ∧
  N = nS * tileSize q ∧
  N ≤ bIn ∧ numEdges ≤ 3 * N ∧ numPts ≤ bIn ∧ aZ ≤ bIn ∧ bZ ≤ bIn ∧
  t ≤ dwGuardT c_t_g c_t0_g bIn

private def progLoadHeader : RAMProg 32 :=
  rSeq [
    rAssign 8  (.load (.const 0)),
    rAssign 9  (.load (.const 1)),
    rAssign 10 (.load (.const 2)),
    rAssign 11 (.load (.const 3)),
    rAssign 12 (.load (.const 4)),
    rAssign 13 (.load (.const 5)),
    rAssign 14 (.load (.const 6)),
    rAssign 15 (.load (.const 7)),
    rAssign 16 (.load (.const 8))
  ]

private def progCheckHeaderA (c_t_g c_t0_g : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign 17 (.add (.reg rBIn) (.const 2)),
    rLog2 17 18 19,
    rAssign 19 (.add (.mul (.const c_t_g) (.add (.reg 19) (.const 1))) (.const c_t0_g)),
    rAssertNz   rOk (.eq (.reg rXsL) (.add (.const 9) (.add (.mul (.const 3) (.reg 15)) (.mul (.const 2) (.reg 16))))),
    rAssertNz   rOk (.lt (.const 0) (.reg 8)),
    rAssertNz   rOk (.lt (.const 0) (.reg 9)),
    rAssertZero rOk (.lt (.reg 10) (.const 12)),
    rAssertZero rOk (.lt (.reg 10) (.mul (.const 3) (.reg 11))),
    rAssertNz   rOk (.eq (.reg 14) (.mul (.reg 8) (.sub (.mul (.const 12) (.reg 9)) (.const 11))))
  ]

private def progCheckHeaderB : RAMProg 32 :=
  rSeq [
    rAssertZero rOk (.lt (.reg rBIn) (.reg 14)),
    rAssertZero rOk (.lt (.mul (.const 3) (.reg 14)) (.reg 15)),
    rAssertZero rOk (.lt (.reg rBIn) (.reg 16)),
    rAssertZero rOk (.lt (.reg rBIn) (.reg 12)),
    rAssertZero rOk (.lt (.reg rBIn) (.reg 13)),
    rAssertZero rOk (.lt (.reg 19) (.reg 10))
  ]

private def progValidateHeader (c_t_g c_t0_g : ℕ) : RAMProg 32 :=
  rSeq [
    rAssertZero rOk (.lt (.reg rXsL) (.const 9)),
    rIfNz (.reg rOk) (rSeq [progLoadHeader, progCheckHeaderA c_t_g c_t0_g, progCheckHeaderB]) .skip
  ]

private lemma progLoadHeader_execV {V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (h8V : 8 ≤ V)
    (hmem : ∀ j < 9, memRead s.mem j = xs.getD j 0) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 8) = xs.getD 0 0 ∧ s'.regs (uReg 9) = xs.getD 1 0 ∧
      s'.regs (uReg 10) = xs.getD 2 0 ∧ s'.regs (uReg 11) = xs.getD 3 0 ∧
      s'.regs (uReg 12) = xs.getD 4 0 ∧ s'.regs (uReg 13) = xs.getD 5 0 ∧
      s'.regs (uReg 14) = xs.getD 6 0 ∧ s'.regs (uReg 15) = xs.getD 7 0 ∧
      s'.regs (uReg 16) = xs.getD 8 0 ∧
      (∀ r : UReg, r.val < 8 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV progLoadHeader s s' 18 V M := by
  have hld : ∀ (dst : UReg) (idx : ℕ) (st : RAMState 32), idx < 9 → ValBounded st V M → st.mem = s.mem →
      ∃ st' : RAMState 32, ValBounded st' V M ∧ st'.mem = s.mem ∧ st'.inp = st.inp ∧ st'.out = st.out ∧
        st'.regs (uReg dst) = xs.getD idx 0 ∧
        (∀ r : UReg, r ≠ dst → st'.regs (uReg r) = st.regs (uReg r)) ∧
        ExecV (rAssign dst (.load (.const idx))) st st' 2 V M := fun dst idx st hidx hst hst_m => by
    obtain ⟨st', hb', hm', hi', ho', hr', hag', hx'⟩ :=
      rAssign_execV (dst := dst) (e := .load (.const idx)) hst (by simp [RTerm.depth])
        (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hst.memRead_le _⟩)
    exact ⟨st', hb', hm'.trans hst_m, hi', ho', by rw [hr', RTerm.eval, RTerm.eval, hst_m, hmem idx hidx],
      hag', hx'⟩
  obtain ⟨u1, bu1, mu1, iu1, ou1, ru1, gu1, xu1⟩ := hld 8 0 s (by omega) hs rfl
  obtain ⟨u2, bu2, mu2, iu2, ou2, ru2, gu2, xu2⟩ := hld 9 1 u1 (by omega) bu1 mu1
  obtain ⟨u3, bu3, mu3, iu3, ou3, ru3, gu3, xu3⟩ := hld 10 2 u2 (by omega) bu2 mu2
  obtain ⟨u4, bu4, mu4, iu4, ou4, ru4, gu4, xu4⟩ := hld 11 3 u3 (by omega) bu3 mu3
  obtain ⟨u5, bu5, mu5, iu5, ou5, ru5, gu5, xu5⟩ := hld 12 4 u4 (by omega) bu4 mu4
  obtain ⟨u6, bu6, mu6, iu6, ou6, ru6, gu6, xu6⟩ := hld 13 5 u5 (by omega) bu5 mu5
  obtain ⟨u7, bu7, mu7, iu7, ou7, ru7, gu7, xu7⟩ := hld 14 6 u6 (by omega) bu6 mu6
  obtain ⟨u8, bu8, mu8, iu8, ou8, ru8, gu8, xu8⟩ := hld 15 7 u7 (by omega) bu7 mu7
  obtain ⟨u9, bu9, mu9, iu9, ou9, ru9, gu9, xu9⟩ := hld 16 8 u8 (by omega) bu8 mu8
  refine ⟨u9, bu9, mu9,
    iu9.trans (iu8.trans (iu7.trans (iu6.trans (iu5.trans (iu4.trans (iu3.trans (iu2.trans iu1))))))),
    ou9.trans (ou8.trans (ou7.trans (ou6.trans (ou5.trans (ou4.trans (ou3.trans (ou2.trans ou1))))))),
    by rw [gu9 _ (by decide), gu8 _ (by decide), gu7 _ (by decide), gu6 _ (by decide),
      gu5 _ (by decide), gu4 _ (by decide), gu3 _ (by decide), gu2 _ (by decide), ru1],
    by rw [gu9 _ (by decide), gu8 _ (by decide), gu7 _ (by decide), gu6 _ (by decide),
      gu5 _ (by decide), gu4 _ (by decide), gu3 _ (by decide), ru2],
    by rw [gu9 _ (by decide), gu8 _ (by decide), gu7 _ (by decide), gu6 _ (by decide),
      gu5 _ (by decide), gu4 _ (by decide), ru3],
    by rw [gu9 _ (by decide), gu8 _ (by decide), gu7 _ (by decide), gu6 _ (by decide),
      gu5 _ (by decide), ru4],
    by rw [gu9 _ (by decide), gu8 _ (by decide), gu7 _ (by decide), gu6 _ (by decide), ru5],
    by rw [gu9 _ (by decide), gu8 _ (by decide), gu7 _ (by decide), ru6],
    by rw [gu9 _ (by decide), gu8 _ (by decide), ru7],
    by rw [gu9 _ (by decide), ru8],
    ru9,
    fun r hr => by
      rw [gu9 r (fun h => by subst h; omega), gu8 r (fun h => by subst h; omega),
        gu7 r (fun h => by subst h; omega), gu6 r (fun h => by subst h; omega),
        gu5 r (fun h => by subst h; omega), gu4 r (fun h => by subst h; omega),
        gu3 r (fun h => by subst h; omega), gu2 r (fun h => by subst h; omega),
        gu1 r (fun h => by subst h; omega)],
    (xu1.seq (xu2.seq (xu3.seq (xu4.seq (xu5.seq (xu6.seq (xu7.seq (xu8.seq xu9)))))))).mono
      (by omega) le_rfl le_rfl⟩

private lemma progCheckHeaderA_execV (c_t_g c_t0_g : ℕ)
    {bIn xsLen nS q t h N numEdges numPts V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h0 : s.regs (uReg rBIn) = bIn) (h1 : s.regs (uReg rXsL) = xsLen) (h2 : s.regs (uReg rOk) = 1)
    (h8 : s.regs (uReg 8) = nS) (h9 : s.regs (uReg 9) = q) (h10 : s.regs (uReg 10) = t)
    (h11 : s.regs (uReg 11) = h) (h14 : s.regs (uReg 14) = N)
    (h15 : s.regs (uReg 15) = numEdges) (h16 : s.regs (uReg 16) = numPts)
    (hV1 : 12 + bIn + xsLen + dwGuardT c_t_g c_t0_g bIn ≤ V)
    (hV2 : 9 + 3 * numEdges + 2 * numPts ≤ V ∧ 3 * h ≤ V ∧ 12 * q ≤ V ∧ nS * (12 * q - 11) ≤ V) :
    let condA : Prop := xsLen = 9 + 3 * numEdges + 2 * numPts ∧
      1 ≤ nS ∧ 1 ≤ q ∧ 12 ≤ t ∧ 3 * h ≤ t ∧ N = nS * tileSize q
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rOk) = (if condA then 1 else 0) ∧
      s'.regs (uReg 19) = dwGuardT c_t_g c_t0_g bIn ∧
      (∀ r : UReg, r ≠ rOk → r.val ≤ 16 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progCheckHeaderA c_t_g c_t0_g) s s' (12 * (Nat.log2 (bIn + 2) + 1) + 95) V M := by
  intro condA
  obtain ⟨u1, bu1, mu1, iu1, ou1, ru1, gu1, xu1⟩ :=
    rAssign_execV (dst := 17) (e := .add (.reg rBIn) (.const 2)) hs (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, h0, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, h0] at ru1
  obtain ⟨u2, bu2, mu2, iu2, ou2, ru2, gu2, xu2⟩ :=
    rLog2_execV (rIn := 17) (rTmp := 18) (rOut := 19) (by decide) bu1 (by omega) ru1
  have hlog_le : Nat.log2 (bIn + 2) ≤ bIn + 2 := nat_log2_le_self _
  have hct_le : c_t_g ≤ dwGuardT c_t_g c_t0_g bIn := by
    unfold dwGuardT
    have : c_t_g * 1 ≤ c_t_g * (Nat.log2 (bIn + 2) + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨u3, bu3, mu3, iu3, ou3, ru3, gu3, xu3⟩ :=
    rAssign_execV (dst := 19)
      (e := .add (.mul (.const c_t_g) (.add (.reg 19) (.const 1))) (.const c_t0_g)) bu2
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, ru2, max_le_iff]
          and_intros <;> (dsimp only [dwGuardT] at hV1 hct_le ⊢; omega))
  have hu3_19 : u3.regs (uReg 19) = dwGuardT c_t_g c_t0_g bIn := by
    simpa [RTerm.eval, ru2, dwGuardT] using ru3
  have hu3_le16 : ∀ r : UReg, r.val ≤ 16 → u3.regs (uReg r) = s.regs (uReg r) := fun r hr => by
    rw [gu3 r (fun he => by subst he; omega), gu2 r (fun he => by subst he; omega) (fun he => by subst he; omega),
      gu1 r (fun he => by subst he; omega)]
  have h1V : 1 ≤ V := by omega
  obtain ⟨a1, ba1, ma1, ia1, oa1, ra1, ga1, xa1⟩ :=
    rAssertNz_execV (rOk := rOk)
      (cond := .eq (.reg rXsL) (.add (.const 9) (.add (.mul (.const 3) (.reg 15)) (.mul (.const 2) (.reg 16))))) bu3
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu3_le16 1 (by decide), hu3_le16 15 (by decide), hu3_le16 16 (by decide),
            h1, h15, h16, max_le_iff]; and_intros <;> first | omega | (split_ifs <;> omega))
  have ha1_ok : a1.regs (uReg rOk) = if xsLen = 9 + 3 * numEdges + 2 * numPts then 1 else 0 := by
    rw [ra1]; simp only [RTerm.eval, hu3_le16 1 (by decide), hu3_le16 2 (by decide),
      hu3_le16 15 (by decide), hu3_le16 16 (by decide), h1, h2, h15, h16]
    have hassoc : 9 + (3 * numEdges + 2 * numPts) = 9 + 3 * numEdges + 2 * numPts := by omega
    rw [hassoc]
    by_cases hc : xsLen = 9 + 3 * numEdges + 2 * numPts <;> simp [hc]
  obtain ⟨a2, ba2, ma2, ia2, oa2, ra2, ga2, xa2⟩ :=
    rAssertNz_execV (rOk := rOk) (cond := .lt (.const 0) (.reg 8)) ba1 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; and_intros <;> first | exact ba1.1 _ | omega | (split_ifs <;> omega))
  obtain ⟨a3, ba3, ma3, ia3, oa3, ra3, ga3, xa3⟩ :=
    rAssertNz_execV (rOk := rOk) (cond := .lt (.const 0) (.reg 9)) ba2 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; and_intros <;> first | exact ba2.1 _ | omega | (split_ifs <;> omega))
  obtain ⟨a4, ba4, ma4, ia4, oa4, ra4, ga4, xa4⟩ :=
    rAssertZero_execV (rOk := rOk) (cond := .lt (.reg 10) (.const 12)) ba3 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; and_intros <;> first | exact ba3.1 _ | omega | (split_ifs <;> omega))
  have ha4_10 : a4.regs (uReg 10) = t := by
    rw [ga4 10 (by decide), ga3 10 (by decide), ga2 10 (by decide), ga1 10 (by decide), hu3_le16 10 (by decide), h10]
  have ha4_11 : a4.regs (uReg 11) = h := by
    rw [ga4 11 (by decide), ga3 11 (by decide), ga2 11 (by decide), ga1 11 (by decide), hu3_le16 11 (by decide), h11]
  obtain ⟨a5, ba5, ma5, ia5, oa5, ra5, ga5, xa5⟩ :=
    rAssertZero_execV (rOk := rOk) (cond := .lt (.reg 10) (.mul (.const 3) (.reg 11))) ba4 (by simp [RTerm.depth])
      (by have htV : t ≤ V := by have := ba4.1 (uReg 10); rwa [ha4_10] at this
          simp only [RTerm.maxVal, RTerm.eval, ha4_10, ha4_11, max_le_iff]
          and_intros <;> first | omega | (split_ifs <;> omega))
  have ha5_pres : ∀ r : UReg, r ≠ rOk → a5.regs (uReg r) = u3.regs (uReg r) := fun r hr => by
    rw [ga5 r hr, ga4 r hr, ga3 r hr, ga2 r hr, ga1 r hr]
  obtain ⟨a6, ba6, ma6, ia6, oa6, ra6, ga6, xa6⟩ :=
    rAssertNz_execV (rOk := rOk)
      (cond := .eq (.reg 14) (.mul (.reg 8) (.sub (.mul (.const 12) (.reg 9)) (.const 11)))) ba5
      (by simp [RTerm.depth])
      (by have hNV : N ≤ V := by have := hs.1 (uReg 14); rwa [h14] at this
          have hnSV : nS ≤ V := by have := hs.1 (uReg 8); rwa [h8] at this
          simp only [RTerm.maxVal, RTerm.eval, ha5_pres 14 (by decide), ha5_pres 8 (by decide), ha5_pres 9 (by decide),
            hu3_le16 14 (by decide), hu3_le16 8 (by decide), hu3_le16 9 (by decide), h14, h8, h9, max_le_iff]
          and_intros <;> first | exact hV2.2.2.2 | omega | (split_ifs <;> omega))
  have ha6_pres : ∀ r : UReg, r ≠ rOk → a6.regs (uReg r) = u3.regs (uReg r) := fun r hr => by
    rw [ga6 r hr, ha5_pres r hr]
  refine ⟨a6, ba6,
    by rw [ma6, ma5, ma4, ma3, ma2, ma1, mu3, mu2, mu1],
    by rw [ia6, ia5, ia4, ia3, ia2, ia1, iu3, iu2, iu1],
    by rw [oa6, oa5, oa4, oa3, oa2, oa1, ou3, ou2, ou1],
    ?_, by rw [ha6_pres 19 (by decide), hu3_19],
    fun r hr hle => by rw [ha6_pres r hr, hu3_le16 r hle],
    (xu1.seq (xu2.seq (xu3.seq (xa1.seq (xa2.seq (xa3.seq (xa4.seq (xa5.seq xa6)))))))).mono
      (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩
  rw [ra6, ra5, ra4, ra3, ra2, ha1_ok]
  simp only [RTerm.eval, ha5_pres 14 (by decide), ha5_pres 8 (by decide), ha5_pres 9 (by decide),
    ha4_10, ha4_11, ga3 10 (by decide), ga2 10 (by decide), ga1 10 (by decide),
    ga2 9 (by decide), ga1 9 (by decide), ga1 8 (by decide),
    hu3_le16 8 (by decide), hu3_le16 9 (by decide), hu3_le16 10 (by decide), hu3_le16 14 (by decide),
    h8, h9, h10, h14]
  rw [assert_chain_nz, assert_chain_nz, assert_chain_zero, assert_chain_zero, assert_chain_nz]
  by_cases hc : condA
  · have hcc : (((((xsLen = 9 + 3 * numEdges + 2 * numPts ∧ 0 < nS) ∧ 0 < q) ∧ ¬t < 12) ∧ ¬t < 3 * h) ∧
        N = nS * (12 * q - 11)) := by
      rcases hc with ⟨c1, c2, c3, c4, c5, c6⟩
      exact ⟨⟨⟨⟨⟨c1, by omega⟩, by omega⟩, by omega⟩, by omega⟩, c6⟩
    rw [ite_eq_left hcc, ite_eq_left hc]
  · have hcc : ¬ (((((xsLen = 9 + 3 * numEdges + 2 * numPts ∧ 0 < nS) ∧ 0 < q) ∧ ¬t < 12) ∧ ¬t < 3 * h) ∧
        N = nS * (12 * q - 11)) := by
      rintro ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩
      exact hc ⟨c1, by omega, by omega, by omega, by omega, c6⟩
    rw [ite_eq_right hcc, ite_eq_right hc]

private lemma progCheckHeaderB_execV
    {bIn t aZ bZ N numEdges numPts guardT V M : ℕ} {P0 : Prop} [Decidable P0] {s : RAMState 32}
    (hs : ValBounded s V M)
    (h0 : s.regs (uReg rBIn) = bIn) (h2 : s.regs (uReg rOk) = if P0 then 1 else 0)
    (h10 : s.regs (uReg 10) = t) (h12 : s.regs (uReg 12) = aZ) (h13 : s.regs (uReg 13) = bZ)
    (h14 : s.regs (uReg 14) = N) (h15 : s.regs (uReg 15) = numEdges) (h16 : s.regs (uReg 16) = numPts)
    (h19 : s.regs (uReg 19) = guardT)
    (hV3N : 3 * N ≤ V) (h3V : 3 ≤ V) :
    let condB : Prop := P0 ∧ N ≤ bIn ∧ numEdges ≤ 3 * N ∧ numPts ≤ bIn ∧ aZ ≤ bIn ∧ bZ ≤ bIn ∧ t ≤ guardT
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rOk) = (if condB then 1 else 0) ∧
      (∀ r : UReg, r ≠ rOk → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV progCheckHeaderB s s' 40 V M := by
  intro condB
  obtain ⟨a1, ba1, ma1, ia1, oa1, ra1, ga1, xa1⟩ :=
    rAssertZero_execV (rOk := rOk) (cond := .lt (.reg rBIn) (.reg 14)) hs (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; and_intros <;> first | exact hs.1 _ | omega | (split_ifs <;> omega))
  obtain ⟨a2, ba2, ma2, ia2, oa2, ra2, ga2, xa2⟩ :=
    rAssertZero_execV (rOk := rOk) (cond := .lt (.mul (.const 3) (.reg 14)) (.reg 15)) ba1 (by simp [RTerm.depth])
      (by have h15V : numEdges ≤ V := by have := hs.1 (uReg 15); rwa [h15] at this
          simp only [RTerm.maxVal, RTerm.eval, ga1 14 (by decide), ga1 15 (by decide), h14, h15, max_le_iff]
          and_intros <;> first | exact hV3N | omega | (split_ifs <;> omega))
  obtain ⟨a3, ba3, ma3, ia3, oa3, ra3, ga3, xa3⟩ :=
    rAssertZero_execV (rOk := rOk) (cond := .lt (.reg rBIn) (.reg 16)) ba2 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; and_intros <;> first | exact ba2.1 _ | omega | (split_ifs <;> omega))
  obtain ⟨a4, ba4, ma4, ia4, oa4, ra4, ga4, xa4⟩ :=
    rAssertZero_execV (rOk := rOk) (cond := .lt (.reg rBIn) (.reg 12)) ba3 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; and_intros <;> first | exact ba3.1 _ | omega | (split_ifs <;> omega))
  obtain ⟨a5, ba5, ma5, ia5, oa5, ra5, ga5, xa5⟩ :=
    rAssertZero_execV (rOk := rOk) (cond := .lt (.reg rBIn) (.reg 13)) ba4 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; and_intros <;> first | exact ba4.1 _ | omega | (split_ifs <;> omega))
  obtain ⟨a6, ba6, ma6, ia6, oa6, ra6, ga6, xa6⟩ :=
    rAssertZero_execV (rOk := rOk) (cond := .lt (.reg 19) (.reg 10)) ba5 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; and_intros <;> first | exact ba5.1 _ | omega | (split_ifs <;> omega))
  have hpr : ∀ r : UReg, r ≠ rOk → a6.regs (uReg r) = s.regs (uReg r) := fun r hr => by
    rw [ga6 r hr, ga5 r hr, ga4 r hr, ga3 r hr, ga2 r hr, ga1 r hr]
  refine ⟨a6, ba6,
    by rw [ma6, ma5, ma4, ma3, ma2, ma1],
    by rw [ia6, ia5, ia4, ia3, ia2, ia1],
    by rw [oa6, oa5, oa4, oa3, oa2, oa1],
    ?_, hpr,
    (xa1.seq (xa2.seq (xa3.seq (xa4.seq (xa5.seq xa6))))).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
  rw [ra6, ra5, ra4, ra3, ra2, ra1, h2]
  have hp1 : ∀ r : UReg, r ≠ rOk → a1.regs (uReg r) = s.regs (uReg r) := ga1
  have hp2 : ∀ r : UReg, r ≠ rOk → a2.regs (uReg r) = s.regs (uReg r) := fun r hr => by rw [ga2 r hr, hp1 r hr]
  have hp3 : ∀ r : UReg, r ≠ rOk → a3.regs (uReg r) = s.regs (uReg r) := fun r hr => by rw [ga3 r hr, hp2 r hr]
  have hp4 : ∀ r : UReg, r ≠ rOk → a4.regs (uReg r) = s.regs (uReg r) := fun r hr => by rw [ga4 r hr, hp3 r hr]
  have hp5 : ∀ r : UReg, r ≠ rOk → a5.regs (uReg r) = s.regs (uReg r) := fun r hr => by rw [ga5 r hr, hp4 r hr]
  simp only [RTerm.eval,
    hp5 19 (by decide), hp5 10 (by decide),
    hp4 rBIn (by decide), hp4 13 (by decide),
    hp3 rBIn (by decide), hp3 12 (by decide),
    hp2 rBIn (by decide), hp2 16 (by decide),
    hp1 14 (by decide), hp1 15 (by decide),
    h0, h10, h12, h13, h14, h15, h16, h19]
  rw [assert_chain_zero, assert_chain_zero, assert_chain_zero, assert_chain_zero,
    assert_chain_zero, assert_chain_zero]
  by_cases hc : condB
  · have hcc : ((((((P0 ∧ ¬bIn < N) ∧ ¬3 * N < numEdges) ∧ ¬bIn < numPts) ∧ ¬bIn < aZ) ∧ ¬bIn < bZ) ∧ ¬guardT < t) := by
      rcases hc with ⟨p0, c1, c2, c3, c4, c5, c6⟩
      exact ⟨⟨⟨⟨⟨⟨p0, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
    rw [ite_eq_left hcc, ite_eq_left hc]
  · have hcc : ¬ ((((((P0 ∧ ¬bIn < N) ∧ ¬3 * N < numEdges) ∧ ¬bIn < numPts) ∧ ¬bIn < aZ) ∧ ¬bIn < bZ) ∧ ¬guardT < t) := by
      rintro ⟨⟨⟨⟨⟨⟨p0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩
      exact hc ⟨p0, by omega, by omega, by omega, by omega, by omega, by omega⟩
    rw [ite_eq_right hcc, ite_eq_right hc]

private lemma progValidateHeader_execV (c_t_g c_t0_g : ℕ)
    {bIn V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (hr0 : s.regs (uReg rBIn) = bIn)
    (hr1 : s.regs (uReg rXsL) = xs.length)
    (hr2 : s.regs (uReg rOk) = 1)
    (hmem : SliceAt s.mem 0 xs)
    (hV_lo : 12 + bIn + xs.length + dwGuardT c_t_g c_t0_g bIn ≤ V)
    (hV_prod : 9 ≤ xs.length →
      let nS := xs.getD 0 0; let q := xs.getD 1 0; let h := xs.getD 3 0
      let N := xs.getD 6 0; let numEdges := xs.getD 7 0; let numPts := xs.getD 8 0
      9 + 3 * numEdges + 2 * numPts ≤ V ∧ 3 * h ≤ V ∧
      12 * q ≤ V ∧ nS * (12 * q - 11) ≤ V ∧ 3 * N ≤ V) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rBIn) = bIn ∧ s'.regs (uReg rXsL) = xs.length ∧
      s'.regs (uReg rOk) = (if headerOkProp c_t_g c_t0_g bIn xs then 1 else 0) ∧
      ExecV (progValidateHeader c_t_g c_t0_g) s s' (12 * (Nat.log2 (bIn + 2) + 1) + 170) V M := by
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr2_1, hag1, hx1⟩ :=
    rAssertZero_execV (rOk := rOk) (cond := .lt (.reg rXsL) (.const 9)) hs
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hr1, max_le_iff]; and_intros <;> first | omega | (split_ifs <;> omega))
  simp only [RTerm.eval, hr1, hr2] at hr2_1
  have hs1_0 : s1.regs (uReg rBIn) = bIn := by rw [hag1 rBIn (by decide), hr0]
  have hs1_1 : s1.regs (uReg rXsL) = xs.length := by rw [hag1 rXsL (by decide), hr1]
  let P : RAMState 32 → Prop := fun st =>
    st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
    st.regs (uReg rBIn) = bIn ∧ st.regs (uReg rXsL) = xs.length ∧
    st.regs (uReg rOk) = (if headerOkProp c_t_g c_t0_g bIn xs then 1 else 0)
  obtain ⟨s2, hb2, hP2, hx2⟩ :=
    rIfNz_execV (cond := .reg rOk) (K := 12 * (Nat.log2 (bIn + 2) + 1) + 155) hb1
      (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hb1.1 _) (P := P)
      (fun hnz t0 hbt0 hmt0 hit0 hot0 hagt0 => by
        have h9 : 9 ≤ xs.length := by
          simp only [RTerm.eval, hr2_1] at hnz
          by_contra hlt; simp [show xs.length < 9 by omega] at hnz
        have hmem_t0 : ∀ j < 9, memRead t0.mem j = xs.getD j 0 := fun j hj => by
          rw [hmt0, hm1]; simpa only [Nat.zero_add] using hmem.getD (by omega : j < xs.length)
        obtain ⟨hV_len, hV_3h, hV_12q, hV_Nprod, hV_3N⟩ := hV_prod h9
        obtain ⟨u1, bu1, mu1, iu1, ou1, ru8, ru9, ru10, ru11, ru12, ru13, ru14, ru15, ru16, gu1, xu1⟩ :=
          progLoadHeader_execV hbt0 (by omega) hmem_t0
        have hu1_0 : u1.regs (uReg rBIn) = bIn := by rw [gu1 rBIn (by decide), hagt0 (uReg rBIn) (by decide), hs1_0]
        have hu1_1 : u1.regs (uReg rXsL) = xs.length := by rw [gu1 rXsL (by decide), hagt0 (uReg rXsL) (by decide), hs1_1]
        have hu1_2 : u1.regs (uReg rOk) = 1 := by
          rw [gu1 rOk (by decide), hagt0 (uReg rOk) (by decide), hr2_1]; simp [show ¬xs.length < 9 by omega]
        obtain ⟨u2, bu2, mu2, iu2, ou2, ru2_ok, ru2_19, gu2, xu2⟩ :=
          progCheckHeaderA_execV c_t_g c_t0_g bu1 hu1_0 hu1_1 hu1_2 ru8 ru9 ru10 ru11 ru14 ru15 ru16
            hV_lo ⟨hV_len, hV_3h, hV_12q, hV_Nprod⟩
        obtain ⟨u3, bu3, mu3, iu3, ou3, ru3_ok, gu3, xu3⟩ :=
          progCheckHeaderB_execV bu2
            (by rw [gu2 rBIn (by decide) (by decide), hu1_0]) ru2_ok
            (by rw [gu2 10 (by decide) (by decide), ru10])
            (by rw [gu2 12 (by decide) (by decide), ru12])
            (by rw [gu2 13 (by decide) (by decide), ru13])
            (by rw [gu2 14 (by decide) (by decide), ru14])
            (by rw [gu2 15 (by decide) (by decide), ru15])
            (by rw [gu2 16 (by decide) (by decide), ru16])
            ru2_19 hV_3N (by omega)
        refine ⟨u3, bu3, ⟨mu3.trans (mu2.trans (mu1.trans (hmt0.trans hm1))),
          iu3.trans (iu2.trans (iu1.trans (hit0.trans hi1))),
          ou3.trans (ou2.trans (ou1.trans (hot0.trans ho1))),
          by rw [gu3 rBIn (by decide), gu2 rBIn (by decide) (by decide), hu1_0],
          by rw [gu3 rXsL (by decide), gu2 rXsL (by decide) (by decide), hu1_1], ?_⟩,
          (xu1.seq (xu2.seq xu3)).mono (by omega) le_rfl le_rfl⟩
        rw [ru3_ok]
        have hiff : (xs.length = 9 + 3 * xs.getD 7 0 + 2 * xs.getD 8 0 ∧
            1 ≤ xs.getD 0 0 ∧ 1 ≤ xs.getD 1 0 ∧ 12 ≤ xs.getD 2 0 ∧ 3 * xs.getD 3 0 ≤ xs.getD 2 0 ∧
            xs.getD 6 0 = xs.getD 0 0 * tileSize (xs.getD 1 0)) ∧
            xs.getD 6 0 ≤ bIn ∧ xs.getD 7 0 ≤ 3 * xs.getD 6 0 ∧ xs.getD 8 0 ≤ bIn ∧
            xs.getD 4 0 ≤ bIn ∧ xs.getD 5 0 ≤ bIn ∧ xs.getD 2 0 ≤ dwGuardT c_t_g c_t0_g bIn ↔
            headerOkProp c_t_g c_t0_g bIn xs := by
          unfold headerOkProp; tauto
        by_cases hok : headerOkProp c_t_g c_t0_g bIn xs
        · rw [ite_eq_left (hiff.mpr hok), ite_eq_left hok]
        · rw [ite_eq_right (fun h => hok (hiff.mp h)), ite_eq_right hok])
      (fun hz t0 hbt0 hmt0 hit0 hot0 hagt0 => by
        have hlt9 : xs.length < 9 := by
          simp only [RTerm.eval, hr2_1] at hz
          by_contra hge; simp [hge] at hz
        have hnot : ¬ headerOkProp c_t_g c_t0_g bIn xs := fun h => by have := h.1; omega
        refine ⟨t0, hbt0, ⟨hmt0.trans hm1, hit0.trans hi1, hot0.trans ho1,
          by rw [hagt0 (uReg rBIn) (by decide), hs1_0],
          by rw [hagt0 (uReg rXsL) (by decide), hs1_1],
          by rw [hagt0 (uReg rOk) (by decide), hr2_1]; simp [hlt9, hnot]⟩,
          (ExecV.skip hbt0).mono (by omega) le_rfl le_rfl⟩)
  exact ⟨s2, hb2, hP2.1, hP2.2.1, hP2.2.2.1, hP2.2.2.2.1, hP2.2.2.2.2.1, hP2.2.2.2.2.2,
    (hx1.seq hx2).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

/-! ## Section 5: Phase 2 — Edge/Degree/Points Validation & Graph Precomputation -/

private def progSetupBases (k_cut : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign rBLen (.add (.reg rXsL) (.load (.const 6))),
    rAssign rWork (.add (.reg rBLen) (.load (.const 7))),
    rAssign rOutB (.add (.reg rWork) (.const (dwWorkSz k_cut)))
  ]

private lemma progSetupBases_execV (k_cut : ℕ)
    {xsLen N numEdges V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h1 : s.regs (uReg rXsL) = xsLen)
    (hm6 : memRead s.mem 6 = N) (hm7 : memRead s.mem 7 = numEdges)
    (hV : xsLen + N + numEdges + dwWorkSz k_cut + 10 ≤ V) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rBLen) = xsLen + N ∧
      s'.regs (uReg rWork) = xsLen + N + numEdges ∧
      s'.regs (uReg rOutB) = xsLen + N + numEdges + dwWorkSz k_cut ∧
      (∀ r : UReg, r ≠ rBLen → r ≠ rWork → r ≠ rOutB → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progSetupBases k_cut) s s' 12 V M := by
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr1, hag1, hx1⟩ :=
    rAssign_execV (dst := rBLen) (e := .add (.reg rXsL) (.load (.const 6))) hs
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, h1, hm6, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, h1, hm6] at hr1
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr2, hag2, hx2⟩ :=
    rAssign_execV (dst := rWork) (e := .add (.reg rBLen) (.load (.const 7))) hb1
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hr1, hm1, hm7, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, hr1, hm1, hm7] at hr2
  obtain ⟨s3, hb3, hm3, hi3, ho3, hr3, hag3, hx3⟩ :=
    rAssign_execV (dst := rOutB) (e := .add (.reg rWork) (.const (dwWorkSz k_cut))) hb2
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hr2, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, hr2] at hr3
  refine ⟨s3, hb3, hm3.trans (hm2.trans hm1), hi3.trans (hi2.trans hi1), ho3.trans (ho2.trans ho1),
    by rw [hag3 rBLen (by decide), hag2 rBLen (by decide), hr1],
    by rw [hag3 rWork (by decide), hr2], hr3,
    fun r h1' h2' h3' => by rw [hag3 r h3', hag2 r h2', hag1 r h1'],
    (hx1.seq (hx2.seq hx3)).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩

/-- Pure edge list decoded from `xs` starting at index 9. -/
private def decodedEdges (xs : List ℕ) (numEdges : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range numEdges).map fun i =>
    (xs.getD (9 + 3 * i) 0, xs.getD (9 + 3 * i + 1) 0, xs.getD (9 + 3 * i + 2) 0)

private lemma decodedEdges_length (xs : List ℕ) (numEdges : ℕ) :
    (decodedEdges xs numEdges).length = numEdges := by
  simp [decodedEdges]

private lemma decodedEdges_getElem (xs : List ℕ) (numEdges i : ℕ) (hi : i < numEdges) :
    (decodedEdges xs numEdges)[i]'(by rw [decodedEdges_length]; exact hi) =
      (xs.getD (9 + 3 * i) 0, xs.getD (9 + 3 * i + 1) 0, xs.getD (9 + 3 * i + 2) 0) := by
  simp [decodedEdges]

private lemma edges_take_succ (edges : List (ℕ × ℕ × ℕ)) {k : ℕ} (hk : k < edges.length) :
    edges.take (k + 1) = edges.take k ++ [edges[k]'hk] :=
  List.take_succ_eq_append_getElem hk

private def progCheckEdges : RAMProg 32 :=
  rSeq [
    rAssign 8 (.load (.const 6)),
    rFor 9 10 (.load (.const 7)) (rSeq [
      rAssign 11 (.load (.add (.const 9) (.mul (.const 3) (.reg 9)))),
      rAssign 12 (.load (.add (.const 10) (.mul (.const 3) (.reg 9)))),
      rAssign 13 (.load (.add (.const 11) (.mul (.const 3) (.reg 9)))),
      rAssertNz   rOk (.lt (.reg 11) (.reg 8)),
      rAssertNz   rOk (.lt (.reg 12) (.reg 8)),
      rAssertZero rOk (.eq (.reg 11) (.reg 12)),
      rAssertNz   rOk (.lt (.reg 13) (.const 3))
    ])
  ]

private lemma progCheckEdges_execV {N numEdges V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h2 : s.regs (uReg rOk) = 1)
    (hxs_len : 9 + 3 * numEdges ≤ xs.length)
    (hmem : SliceAt s.mem 0 xs)
    (hm6 : memRead s.mem 6 = N) (hm7 : memRead s.mem 7 = numEdges)
    (hV : 12 + 3 * numEdges ≤ V) :
    let edges := decodedEdges xs numEdges
    let okEdges := edges.all fun e => decide (e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rOk) = (if okEdges = true then 1 else 0) ∧
      (∀ r : UReg, r.val < 8 → r ≠ rOk → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV progCheckEdges s s' (numEdges * 45 + 10) V M := by
  intro edges okEdges
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr8_1, hag1, hx1⟩ :=
    rAssign_execV (dst := 8) (e := .load (.const 6)) hs (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hs.memRead_le _⟩)
  have hs1_8 : s1.regs (uReg 8) = N := by rw [hr8_1, RTerm.eval, RTerm.eval, hm6]
  let inv : ℕ → RAMState 32 → Prop := fun j st =>
    st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
    st.regs (uReg 8) = N ∧ st.regs (uReg 9) = j ∧ st.regs (uReg 10) = numEdges ∧
    st.regs (uReg rOk) = (if (edges.take j).all (fun e => decide (e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)) = true then 1 else 0) ∧
    (∀ r : UReg, r.val < 8 → r ≠ rOk → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s2, hb2, hinv2, hx2⟩ :=
    rFor_execV (i := 9) (limReg := 10) (lim := .load (.const 7)) (K := 40) (N := numEdges)
      (by decide) hb1 (by omega) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hb1.memRead_le _⟩)
      (by simp [RTerm.eval, hm1, hm7]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨hm0.trans hm1, hi0.trans hi1, ho0.trans ho1,
         by rw [hoth0 8 (by decide) (by decide), hs1_8], hi_0, hlim0,
         by rw [hoth0 rOk (by decide) (by decide), hag1 rOk (by decide), h2]; simp,
         fun r hr hne => by rw [hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega), hag1 r (fun h => by subst h; omega)]⟩)
      (fun j st hj hbd hinv => by
        obtain ⟨hmst, hist, host, hst8, hst9, hst10, hstOk, hstLow⟩ := hinv
        refine ⟨hst9, hst10, ?_⟩
        have hjE : j < edges.length := by rw [decodedEdges_length]; exact hj
        set e := edges[j]'hjE
        have he_eq : e = (xs.getD (9 + 3 * j) 0, xs.getD (9 + 3 * j + 1) 0, xs.getD (9 + 3 * j + 2) 0) :=
          decodedEdges_getElem xs numEdges j hj
        have hm_u : memRead st.mem (9 + 3 * j) = e.1 := by
          rw [hmst, he_eq]; simpa only [Nat.zero_add] using hmem.getD (by omega : 9 + 3 * j < xs.length)
        have hm_v : memRead st.mem (10 + 3 * j) = e.2.1 := by
          rw [hmst, he_eq, show 10 + 3 * j = 9 + 3 * j + 1 by omega]
          simpa only [Nat.zero_add] using hmem.getD (by omega : 9 + 3 * j + 1 < xs.length)
        have hm_k : memRead st.mem (11 + 3 * j) = e.2.2 := by
          rw [hmst, he_eq, show 11 + 3 * j = 9 + 3 * j + 2 by omega]
          simpa only [Nat.zero_add] using hmem.getD (by omega : 9 + 3 * j + 2 < xs.length)
        obtain ⟨u1, bu1, mu1, iu1, ou1, ru1, gu1, xu1⟩ :=
          rAssign_execV (dst := 11) (e := .load (.add (.const 9) (.mul (.const 3) (.reg 9)))) hbd
            (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst9, max_le_iff]; and_intros <;> first | exact hbd.memRead_le _ | omega)
        have hu1_11 : u1.regs (uReg 11) = e.1 := by rw [ru1]; simp only [RTerm.eval, hst9, hm_u]
        have hu1_9 : u1.regs (uReg 9) = j := by rw [gu1 9 (by decide), hst9]
        obtain ⟨u2, bu2, mu2, iu2, ou2, ru2, gu2, xu2⟩ :=
          rAssign_execV (dst := 12) (e := .load (.add (.const 10) (.mul (.const 3) (.reg 9)))) bu1
            (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu1_9, max_le_iff]; and_intros <;> first | exact bu1.memRead_le _ | omega)
        have hu2_12 : u2.regs (uReg 12) = e.2.1 := by rw [ru2]; simp only [RTerm.eval, hu1_9, mu1, hm_v]
        have hu2_9 : u2.regs (uReg 9) = j := by rw [gu2 9 (by decide), hu1_9]
        obtain ⟨u3, bu3, mu3, iu3, ou3, ru3, gu3, xu3⟩ :=
          rAssign_execV (dst := 13) (e := .load (.add (.const 11) (.mul (.const 3) (.reg 9)))) bu2
            (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu2_9, max_le_iff]; and_intros <;> first | exact bu2.memRead_le _ | omega)
        have hu3_13 : u3.regs (uReg 13) = e.2.2 := by rw [ru3]; simp only [RTerm.eval, hu2_9, mu2, mu1, hm_k]
        have hu3_pres : ∀ r : UReg, r.val ≤ 10 → u3.regs (uReg r) = st.regs (uReg r) := fun r hr => by
          rw [gu3 r (fun h => by subst h; omega), gu2 r (fun h => by subst h; omega), gu1 r (fun h => by subst h; omega)]
        have hu3_11 : u3.regs (uReg 11) = e.1 := by rw [gu3 11 (by decide), gu2 11 (by decide), hu1_11]
        have hu3_12 : u3.regs (uReg 12) = e.2.1 := by rw [gu3 12 (by decide), hu2_12]
        obtain ⟨a1, ba1, ma1, ia1, oa1, ra1, ga1, xa1⟩ :=
          rAssertNz_execV (rOk := rOk) (cond := .lt (.reg 11) (.reg 8)) bu3 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; and_intros <;> first | exact bu3.1 _ | omega | (split_ifs <;> omega))
        obtain ⟨a2, ba2, ma2, ia2, oa2, ra2, ga2, xa2⟩ :=
          rAssertNz_execV (rOk := rOk) (cond := .lt (.reg 12) (.reg 8)) ba1 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; and_intros <;> first | exact ba1.1 _ | omega | (split_ifs <;> omega))
        obtain ⟨a3, ba3, ma3, ia3, oa3, ra3, ga3, xa3⟩ :=
          rAssertZero_execV (rOk := rOk) (cond := .eq (.reg 11) (.reg 12)) ba2 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; and_intros <;> first | exact ba2.1 _ | omega | (split_ifs <;> omega))
        obtain ⟨a4, ba4, ma4, ia4, oa4, ra4, ga4, xa4⟩ :=
          rAssertNz_execV (rOk := rOk) (cond := .lt (.reg 13) (.const 3)) ba3 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; and_intros <;> first | exact ba3.1 _ | omega | (split_ifs <;> omega))
        have ha_pres : ∀ r : UReg, r ≠ rOk → a4.regs (uReg r) = u3.regs (uReg r) := fun r hr => by
          rw [ga4 r hr, ga3 r hr, ga2 r hr, ga1 r hr]
        refine ⟨a4, ba4, by rw [ha_pres 9 (by decide), hu3_pres 9 (by decide), hst9],
          by rw [ha_pres 10 (by decide), hu3_pres 10 (by decide), hst10],
          (xu1.seq (xu2.seq (xu3.seq (xa1.seq (xa2.seq (xa3.seq xa4)))))).mono (by simp [RTerm.steps]) le_rfl le_rfl,
          fun stN hmN hiN hoN h9N hothN => ?_⟩
        refine ⟨hmN.trans (ma4.trans (ma3.trans (ma2.trans (ma1.trans (mu3.trans (mu2.trans (mu1.trans hmst))))))),
          hiN.trans (ia4.trans (ia3.trans (ia2.trans (ia1.trans (iu3.trans (iu2.trans (iu1.trans hist))))))),
          hoN.trans (oa4.trans (oa3.trans (oa2.trans (oa1.trans (ou3.trans (ou2.trans (ou1.trans host))))))),
          by rw [hothN 8 (by decide), ha_pres 8 (by decide), hu3_pres 8 (by decide), hst8],
          h9N, by rw [hothN 10 (by decide), ha_pres 10 (by decide), hu3_pres 10 (by decide), hst10], ?_,
          fun r hr hne => by
            rw [hothN r (fun h => by subst h; omega), ha_pres r hne, hu3_pres r (by omega), hstLow r hr hne]⟩
        rw [hothN rOk (by decide), ra4, ra3, ra2, ra1, hu3_pres rOk (by decide), hstOk]
        have hp1 : ∀ r : UReg, r ≠ rOk → a1.regs (uReg r) = u3.regs (uReg r) := ga1
        have hp2 : ∀ r : UReg, r ≠ rOk → a2.regs (uReg r) = u3.regs (uReg r) := fun r hr => by rw [ga2 r hr, hp1 r hr]
        have hp3 : ∀ r : UReg, r ≠ rOk → a3.regs (uReg r) = u3.regs (uReg r) := fun r hr => by rw [ga3 r hr, hp2 r hr]
        simp only [RTerm.eval,
          hp3 13 (by decide), hp2 11 (by decide), hp2 12 (by decide),
          hp1 12 (by decide), hp1 8 (by decide),
          hu3_13, hu3_12, hu3_11, hu3_pres 8 (by decide), hst8]
        rw [assert_chain_nz, assert_chain_nz, assert_chain_zero, assert_chain_nz]
        rw [edges_take_succ edges hjE, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
        by_cases hprev : (edges.take j).all (fun e => decide (e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)) = true <;>
        by_cases hcur : e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3
        · have hl : ((((edges.take j).all (fun e => decide (e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)) = true ∧
              e.1 < N) ∧ e.2.1 < N) ∧ ¬e.1 = e.2.1) ∧ e.2.2 < 3 :=
            ⟨⟨⟨⟨hprev, hcur.1⟩, hcur.2.1⟩, hcur.2.2.1⟩, hcur.2.2.2⟩
          have hr' : ((edges.take j).all (fun e => decide (e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)) &&
              decide (e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)) = true := by
            rw [hprev, decide_eq_true hcur]; rfl
          rw [ite_eq_left hl, ite_eq_left hr']
        · have hl : ¬(((((edges.take j).all (fun e => decide (e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)) = true ∧
              e.1 < N) ∧ e.2.1 < N) ∧ ¬e.1 = e.2.1) ∧ e.2.2 < 3) := by
            rintro ⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩; exact hcur ⟨h1, h2, h3, h4⟩
          have hr' : ¬((edges.take j).all (fun e => decide (e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)) &&
              decide (e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)) = true := by
            rw [hprev, decide_eq_false hcur]; decide
          rw [ite_eq_right hl, ite_eq_right hr']
        · have hl : ¬(((((edges.take j).all (fun e => decide (e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)) = true ∧
              e.1 < N) ∧ e.2.1 < N) ∧ ¬e.1 = e.2.1) ∧ e.2.2 < 3) := by
            rintro ⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, _⟩; exact hprev hp
          have hr' : ¬((edges.take j).all (fun e => decide (e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)) &&
              decide (e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)) = true :=
            fun h => hprev (Bool.and_eq_true _ _ |>.mp h).1
          rw [ite_eq_right hl, ite_eq_right hr']
        · have hl : ¬(((((edges.take j).all (fun e => decide (e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)) = true ∧
              e.1 < N) ∧ e.2.1 < N) ∧ ¬e.1 = e.2.1) ∧ e.2.2 < 3) := by
            rintro ⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, _⟩; exact hprev hp
          have hr' : ¬((edges.take j).all (fun e => decide (e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)) &&
              decide (e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)) = true :=
            fun h => hprev (Bool.and_eq_true _ _ |>.mp h).1
          rw [ite_eq_right hl, ite_eq_right hr'])
  obtain ⟨hm2, hi2, ho2, _, _, _, hok2, hlow2⟩ := hinv2
  have htake_full : edges.take numEdges = edges := by
    rw [List.take_of_length_le (by rw [decodedEdges_length])]
  rw [htake_full] at hok2
  exact ⟨s2, hb2, hm2, hi2, ho2, hok2, hlow2,
    (hx1.seq hx2).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

private def progZeroDegs : RAMProg 32 :=
  rFor 8 9 (.load (.const 6)) (rStore (.add (.reg rXsL) (.reg 8)) (.const 0))

private lemma progZeroDegs_execV {xsLen N V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h1 : s.regs (uReg rXsL) = xsLen) (hm6 : memRead s.mem 6 = N)
    (hxs6 : 6 < xsLen) (hV : xsLen + N + 10 ≤ V) (hM : xsLen + N ≤ M) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      MemPresOutside s.mem s'.mem xsLen (xsLen + N) ∧
      (∀ v < N, memRead s'.mem (xsLen + v) = 0) ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 8 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV progZeroDegs s s' (N * 10 + 10) V M := by
  let inv : ℕ → RAMState 32 → Prop := fun j st =>
    MemPresOutside s.mem st.mem xsLen (xsLen + N) ∧
    (∀ v < j, memRead st.mem (xsLen + v) = 0) ∧
    st.inp = s.inp ∧ st.out = s.out ∧
    st.regs (uReg 8) = j ∧ st.regs (uReg 9) = N ∧
    (∀ r : UReg, r.val < 8 → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s', hb', hinv', hx'⟩ :=
    rFor_execV (i := 8) (limReg := 9) (lim := .load (.const 6)) (K := 6) (N := N)
      (by decide) hs (by omega) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hs.memRead_le _⟩)
      (by simp [RTerm.eval, hm6]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨by rw [hm0]; exact MemPresOutside.refl _ _ _, fun _ hv => by omega, hi0, ho0, hi_0, hlim0,
         fun r hr => hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega)⟩)
      (fun j st hj hbd hinv => by
        obtain ⟨hpres, hzero, hist, host, h8, h9, hlow⟩ := hinv
        refine ⟨h8, h9, ?_⟩
        have hst1 : st.regs (uReg rXsL) = xsLen := by rw [hlow rXsL (by decide), h1]
        obtain ⟨t1, bt1, mt1, it1, ot1, agt1, xt1⟩ :=
          rStore_execV (addr := .add (.reg rXsL) (.reg 8)) (val := .const 0) hbd
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst1, h8, max_le_iff]; and_intros <;> omega)
            (by simp [RTerm.maxVal]) (by simp [RTerm.eval, hst1, h8]; omega)
        simp only [RTerm.eval, hst1, h8] at mt1
        refine ⟨t1, bt1, by rw [agt1 (uReg 8) (by decide), h8], by rw [agt1 (uReg 9) (by decide), h9],
          xt1.mono (by simp [RTerm.steps]) le_rfl le_rfl, fun stN hmN hiN hoN h8N hothN => ?_⟩
        refine ⟨hpres.trans (by rw [hmN, mt1]; exact MemPresOutside.memWrite_in (by omega) (by omega)),
          fun v hv => by
            rw [hmN, mt1]
            by_cases hvj : v = j
            · subst hvj; exact memRead_memWrite_self _ _ _
            · rw [memRead_memWrite_ne _ _ _ _ (by omega)]; exact hzero v (by omega),
          hiN.trans (it1.trans hist), hoN.trans (ot1.trans host), h8N,
          by rw [hothN 9 (by decide), agt1 (uReg 9) (by decide), h9],
          fun r hr => by rw [hothN r (fun h => by subst h; omega), agt1 (uReg r) r.isLt, hlow r hr]⟩)
  obtain ⟨hpres, hzero, hi, ho, _, _, hlow⟩ := hinv'
  exact ⟨s', hb', hpres, hzero, hi, ho, hlow, hx'.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

private def progAccumDegs : RAMProg 32 :=
  rFor 8 9 (.load (.const 7)) (rSeq [
    rAssign 10 (.load (.add (.const 9) (.mul (.const 3) (.reg 8)))),
    rAssign 11 (.load (.add (.const 10) (.mul (.const 3) (.reg 8)))),
    rStore (.add (.reg rXsL) (.reg 10)) (.add (.load (.add (.reg rXsL) (.reg 10))) (.const 1)),
    rStore (.add (.reg rXsL) (.reg 11)) (.add (.load (.add (.reg rXsL) (.reg 11))) (.const 1))
  ])

private lemma progAccumDegs_execV {xsLen N numEdges V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h1 : s.regs (uReg rXsL) = xsLen)
    (hxs_len : 9 + 3 * numEdges ≤ xs.length) (hxs_eq : xs.length = xsLen)
    (hmem : SliceAt s.mem 0 xs)
    (hm7 : memRead s.mem 7 = numEdges)
    (hzero : ∀ v < N, memRead s.mem (xsLen + v) = 0)
    (he_ok : ∀ e ∈ decodedEdges xs numEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1)
    (hV : xsLen + N + numEdges + 15 ≤ V) (hM : xsLen + N ≤ M) :
    let edges := decodedEdges xs numEdges
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      MemPresOutside s.mem s'.mem xsLen (xsLen + N) ∧
      (∀ v < N, memRead s'.mem (xsLen + v) = centerDeg edges v) ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 8 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV progAccumDegs s s' (numEdges * 40 + 10) V M := by
  intro edges
  let inv : ℕ → RAMState 32 → Prop := fun j st =>
    MemPresOutside s.mem st.mem xsLen (xsLen + N) ∧
    (∀ v < N, memRead st.mem (xsLen + v) = centerDeg (edges.take j) v) ∧
    st.inp = s.inp ∧ st.out = s.out ∧
    st.regs (uReg 8) = j ∧ st.regs (uReg 9) = numEdges ∧
    (∀ r : UReg, r.val < 8 → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s', hb', hinv', hx'⟩ :=
    rFor_execV (i := 8) (limReg := 9) (lim := .load (.const 7)) (K := 35) (N := numEdges)
      (by decide) hs (by omega) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hs.memRead_le _⟩)
      (by simp [RTerm.eval, hm7]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨by rw [hm0]; exact MemPresOutside.refl _ _ _,
         fun v hv => by rw [hm0, hzero v hv]; rfl, hi0, ho0, hi_0, hlim0,
         fun r hr => hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega)⟩)
      (fun j st hj hbd hinv => by
        obtain ⟨hpres, hdeg, hist, host, h8, h9, hlow⟩ := hinv
        refine ⟨h8, h9, ?_⟩
        have hjE : j < edges.length := by rw [decodedEdges_length]; exact hj
        set e := edges[j]'hjE
        have he_prop := he_ok e (List.getElem_mem hjE)
        have he_eq : e = (xs.getD (9 + 3 * j) 0, xs.getD (9 + 3 * j + 1) 0, xs.getD (9 + 3 * j + 2) 0) :=
          decodedEdges_getElem xs numEdges j hj
        have hst1 : st.regs (uReg rXsL) = xsLen := by rw [hlow rXsL (by decide), h1]
        have hm_u : memRead st.mem (9 + 3 * j) = e.1 := by
          rw [hpres _ (Or.inl (by omega)), he_eq]
          simpa only [Nat.zero_add] using hmem.getD (by omega : 9 + 3 * j < xs.length)
        have hm_v : memRead st.mem (10 + 3 * j) = e.2.1 := by
          rw [hpres _ (Or.inl (by omega)), he_eq, show 10 + 3 * j = 9 + 3 * j + 1 by omega]
          simpa only [Nat.zero_add] using hmem.getD (by omega : 9 + 3 * j + 1 < xs.length)
        have hdeg_le : ∀ v < N, centerDeg (edges.take j) v ≤ j := fun v _ =>
          le_trans (List.length_filter_le _ _) (List.length_take_le j edges)
        obtain ⟨u1, bu1, mu1, iu1, ou1, ru1, gu1, xu1⟩ :=
          rAssign_execV (dst := 10) (e := .load (.add (.const 9) (.mul (.const 3) (.reg 8)))) hbd
            (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, h8, max_le_iff]; and_intros <;> first | exact hbd.memRead_le _ | omega)
        have hu1_10 : u1.regs (uReg 10) = e.1 := by rw [ru1]; simp only [RTerm.eval, h8, hm_u]
        have hu1_8 : u1.regs (uReg 8) = j := by rw [gu1 8 (by decide), h8]
        obtain ⟨u2, bu2, mu2, iu2, ou2, ru2, gu2, xu2⟩ :=
          rAssign_execV (dst := 11) (e := .load (.add (.const 10) (.mul (.const 3) (.reg 8)))) bu1
            (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu1_8, max_le_iff]; and_intros <;> first | exact bu1.memRead_le _ | omega)
        have hu2_11 : u2.regs (uReg 11) = e.2.1 := by rw [ru2]; simp only [RTerm.eval, hu1_8, mu1, hm_v]
        have hu2_10 : u2.regs (uReg 10) = e.1 := by rw [gu2 10 (by decide), hu1_10]
        have hu2_1 : u2.regs (uReg rXsL) = xsLen := by rw [gu2 rXsL (by decide), gu1 rXsL (by decide), hst1]
        have hu2_m : u2.mem = st.mem := mu2.trans mu1
        have hdu_val : memRead u2.mem (xsLen + e.1) = centerDeg (edges.take j) e.1 := by
          rw [hu2_m]; exact hdeg e.1 he_prop.1
        have hdu_le : centerDeg (edges.take j) e.1 ≤ j := hdeg_le e.1 he_prop.1
        obtain ⟨u3, bu3, mu3, iu3, ou3, ag3, xu3⟩ :=
          rStore_execV (addr := .add (.reg rXsL) (.reg 10))
            (val := .add (.load (.add (.reg rXsL) (.reg 10))) (.const 1)) bu2
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu2_1, hu2_10, max_le_iff]; and_intros <;> omega)
            (by simp only [RTerm.maxVal, RTerm.eval, hu2_1, hu2_10, hdu_val, max_le_iff]; and_intros <;> omega)
            (by simp [RTerm.eval, hu2_1, hu2_10]; omega)
        simp only [RTerm.eval, hu2_1, hu2_10, hdu_val] at mu3
        have hu3_1 : u3.regs (uReg rXsL) = xsLen := by rw [ag3 (uReg rXsL) (by decide), hu2_1]
        have hu3_11 : u3.regs (uReg 11) = e.2.1 := by rw [ag3 (uReg 11) (by decide), hu2_11]
        have hdv_val : memRead u3.mem (xsLen + e.2.1) = centerDeg (edges.take j) e.2.1 := by
          rw [mu3, memRead_memWrite_ne _ _ _ _ (by omega), hu2_m]; exact hdeg e.2.1 he_prop.2.1
        have hdv_le : centerDeg (edges.take j) e.2.1 ≤ j := hdeg_le e.2.1 he_prop.2.1
        obtain ⟨u4, bu4, mu4, iu4, ou4, ag4, xu4⟩ :=
          rStore_execV (addr := .add (.reg rXsL) (.reg 11))
            (val := .add (.load (.add (.reg rXsL) (.reg 11))) (.const 1)) bu3
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu3_1, hu3_11, max_le_iff]; and_intros <;> omega)
            (by simp only [RTerm.maxVal, RTerm.eval, hu3_1, hu3_11, hdv_val, max_le_iff]; and_intros <;> omega)
            (by simp [RTerm.eval, hu3_1, hu3_11]; omega)
        simp only [RTerm.eval, hu3_1, hu3_11, hdv_val] at mu4
        have hu4_pres : ∀ r : UReg, r.val < 10 → u4.regs (uReg r) = st.regs (uReg r) := fun r hr => by
          rw [ag4 (uReg r) r.isLt, ag3 (uReg r) r.isLt, gu2 r (fun h => by subst h; omega),
            gu1 r (fun h => by subst h; omega)]
        refine ⟨u4, bu4, by rw [hu4_pres 8 (by decide), h8], by rw [hu4_pres 9 (by decide), h9],
          (xu1.seq (xu2.seq (xu3.seq xu4))).mono (by simp [RTerm.steps]) le_rfl le_rfl,
          fun stN hmN hiN hoN h8N hothN => ?_⟩
        have hm_eq : stN.mem = memWrite (memWrite st.mem (xsLen + e.1) (centerDeg (edges.take j) e.1 + 1))
            (xsLen + e.2.1) (centerDeg (edges.take j) e.2.1 + 1) := by rw [hmN, mu4, mu3, hu2_m]
        have hpr_step : MemPresOutside st.mem stN.mem xsLen (xsLen + N) := by
          rw [hm_eq]
          exact (MemPresOutside.memWrite_in (by omega) (by omega)).trans
            (MemPresOutside.memWrite_in (by omega) (by omega))
        refine ⟨hpres.trans hpr_step,
          fun v hv => ?_,
          hiN.trans (iu4.trans (iu3.trans (iu2.trans (iu1.trans hist)))),
          hoN.trans (ou4.trans (ou3.trans (ou2.trans (ou1.trans host)))),
          h8N, by rw [hothN 9 (by decide), hu4_pres 9 (by decide), h9],
          fun r hr => by rw [hothN r (fun h => by subst h; omega), hu4_pres r (by omega), hlow r hr]⟩
        rw [hm_eq, edges_take_succ edges hjE]
        have hej : edges[j]'hjE = e := rfl
        unfold centerDeg
        rw [List.filter_append, List.length_append, List.filter_cons, List.filter_nil, hej]
        by_cases hv2 : v = e.2.1
        · subst hv2
          rw [memRead_memWrite_self]
          simp
        · rw [memRead_memWrite_ne _ _ _ _ (by omega)]
          by_cases hv1 : v = e.1
          · subst hv1
            rw [memRead_memWrite_self]
            simp
          · rw [memRead_memWrite_ne _ _ _ _ (by omega), hdeg v hv]
            have hfalse : ¬ (e.1 = v ∨ e.2.1 = v) := by omega
            simp [centerDeg, hfalse])
  obtain ⟨hpres, hdeg, hi, ho, _, _, hlow⟩ := hinv'
  have htake_full : edges.take numEdges = edges := List.take_of_length_le (by rw [decodedEdges_length])
  exact ⟨s', hb', hpres, fun v hv => by simpa only [htake_full] using hdeg v hv, hi, ho, hlow,
    hx'.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

private def progCheckDegs : RAMProg 32 :=
  rFor 8 9 (.load (.const 6)) (rAssertZero rOk (.lt (.const 3) (.load (.add (.reg rXsL) (.reg 8)))))

private lemma progCheckDegs_execV {xsLen N V M : ℕ} {edges : List (ℕ × ℕ × ℕ)} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h1 : s.regs (uReg rXsL) = xsLen) (h2 : s.regs (uReg rOk) = 1)
    (hm6 : memRead s.mem 6 = N)
    (hdeg : ∀ v < N, memRead s.mem (xsLen + v) = centerDeg edges v)
    (hV : xsLen + N + 10 ≤ V) :
    let okDegs := (List.range N).all fun v => decide (centerDeg edges v ≤ 3)
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rOk) = (if okDegs = true then 1 else 0) ∧
      (∀ r : UReg, r.val < 8 → r ≠ rOk → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV progCheckDegs s s' (N * 14 + 10) V M := by
  intro okDegs
  let inv : ℕ → RAMState 32 → Prop := fun j st =>
    st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
    st.regs (uReg 8) = j ∧ st.regs (uReg 9) = N ∧
    st.regs (uReg rOk) = (if ((List.range j).all fun v => decide (centerDeg edges v ≤ 3)) = true then 1 else 0) ∧
    (∀ r : UReg, r.val < 8 → r ≠ rOk → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s', hb', hinv', hx'⟩ :=
    rFor_execV (i := 8) (limReg := 9) (lim := .load (.const 6)) (K := 10) (N := N)
      (by decide) hs (by omega) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hs.memRead_le _⟩)
      (by simp [RTerm.eval, hm6]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨hm0, hi0, ho0, hi_0, hlim0,
         by rw [hoth0 rOk (by decide) (by decide), h2]; simp,
         fun r hr hne => hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega)⟩)
      (fun j st hj hbd hinv => by
        obtain ⟨hmst, hist, host, h8, h9, hok, hlow⟩ := hinv
        refine ⟨h8, h9, ?_⟩
        have hst1 : st.regs (uReg rXsL) = xsLen := by rw [hlow rXsL (by decide) (by decide), h1]
        obtain ⟨u1, bu1, mu1, iu1, ou1, ru1, gu1, xu1⟩ :=
          rAssertZero_execV (rOk := rOk) (cond := .lt (.const 3) (.load (.add (.reg rXsL) (.reg 8)))) hbd
            (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst1, h8, max_le_iff]
                and_intros <;> first | exact hbd.memRead_le _ | omega | (split_ifs <;> omega))
        refine ⟨u1, bu1, by rw [gu1 8 (by decide), h8], by rw [gu1 9 (by decide), h9],
          xu1.mono (by simp [RTerm.steps]) le_rfl le_rfl, fun stN hmN hiN hoN h8N hothN => ?_⟩
        refine ⟨hmN.trans (mu1.trans hmst), hiN.trans (iu1.trans hist), hoN.trans (ou1.trans host),
          h8N, by rw [hothN 9 (by decide), gu1 9 (by decide), h9], ?_,
          fun r hr hne => by rw [hothN r (fun h => by subst h; omega), gu1 r hne, hlow r hr hne]⟩
        rw [hothN rOk (by decide), ru1, hok]
        simp only [RTerm.eval, hst1, h8, hmst, hdeg j hj]
        rw [assert_chain_zero, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
        by_cases hp : ((List.range j).all fun v => decide (centerDeg edges v ≤ 3)) = true <;>
        by_cases hc : centerDeg edges j ≤ 3
        · rw [ite_eq_left ⟨hp, by omega⟩, ite_eq_left (by rw [hp, decide_eq_true hc]; rfl)]
        · rw [ite_eq_right (by rintro ⟨_, h⟩; omega), ite_eq_right (by rw [hp, decide_eq_false hc]; decide)]
        · rw [ite_eq_right (by rintro ⟨h, _⟩; exact hp h), ite_eq_right (fun h => hp (Bool.and_eq_true _ _ |>.mp h).1)]
        · rw [ite_eq_right (by rintro ⟨h, _⟩; exact hp h), ite_eq_right (fun h => hp (Bool.and_eq_true _ _ |>.mp h).1)])
  obtain ⟨hm, hi, ho, _, _, hok, hlow⟩ := hinv'
  exact ⟨s', hb', hm, hi, ho, hok, hlow, hx'.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

private def progCheckPts : RAMProg 32 :=
  rSeq [
    rAssign 8 (.add (.const 9) (.mul (.const 3) (.load (.const 7)))),
    rAssign 9 (.add (.mul (.const 2) (.reg rBIn)) (.const 1)),
    rFor 10 11 (.mul (.const 2) (.load (.const 8)))
      (rAssertZero rOk (.lt (.reg 9) (.load (.add (.reg 8) (.reg 10)))))
  ]

private lemma progCheckPts_execV {bIn numEdges numPts V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h0 : s.regs (uReg rBIn) = bIn) (h2 : s.regs (uReg rOk) = 1)
    (hxs_len : xs.length = 9 + 3 * numEdges + 2 * numPts)
    (hmem : SliceAt s.mem 0 xs)
    (hm7 : memRead s.mem 7 = numEdges) (hm8 : memRead s.mem 8 = numPts)
    (hV : 2 * bIn + 9 + 3 * numEdges + 2 * numPts + 10 ≤ V) :
    let okPts := (List.range (2 * numPts)).all fun j => decide (xs.getD (9 + 3 * numEdges + j) 0 ≤ 2 * bIn + 1)
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rOk) = (if okPts = true then 1 else 0) ∧
      (∀ r : UReg, r.val < 8 → r ≠ rOk → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV progCheckPts s s' ((2 * numPts) * 14 + 25) V M := by
  intro okPts
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr8, hag1, hx1⟩ :=
    rAssign_execV (dst := 8) (e := .add (.const 9) (.mul (.const 3) (.load (.const 7)))) hs
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hm7, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, hm7] at hr8
  have hs1_0 : s1.regs (uReg rBIn) = bIn := by rw [hag1 rBIn (by decide), h0]
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr9, hag2, hx2⟩ :=
    rAssign_execV (dst := 9) (e := .add (.mul (.const 2) (.reg rBIn)) (.const 1)) hb1
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs1_0, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, hs1_0] at hr9
  have hs2_8 : s2.regs (uReg 8) = 9 + 3 * numEdges := by rw [hag2 8 (by decide), hr8]
  have hs2_m : s2.mem = s.mem := hm2.trans hm1
  let inv : ℕ → RAMState 32 → Prop := fun j st =>
    st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
    st.regs (uReg 8) = 9 + 3 * numEdges ∧ st.regs (uReg 9) = 2 * bIn + 1 ∧
    st.regs (uReg 10) = j ∧ st.regs (uReg 11) = 2 * numPts ∧
    st.regs (uReg rOk) = (if ((List.range j).all fun k => decide (xs.getD (9 + 3 * numEdges + k) 0 ≤ 2 * bIn + 1)) = true then 1 else 0) ∧
    (∀ r : UReg, r.val < 8 → r ≠ rOk → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s3, hb3, hinv3, hx3⟩ :=
    rFor_execV (i := 10) (limReg := 11) (lim := .mul (.const 2) (.load (.const 8))) (K := 10) (N := 2 * numPts)
      (by decide) hb2 (by omega) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs2_m, hm8, max_le_iff]; and_intros <;> omega)
      (by simp [RTerm.eval, hs2_m, hm8]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨hm0.trans hs2_m, hi0.trans (hi2.trans hi1), ho0.trans (ho2.trans ho1),
         by rw [hoth0 8 (by decide) (by decide), hs2_8],
         by rw [hoth0 9 (by decide) (by decide), hr9], hi_0, hlim0,
         by rw [hoth0 rOk (by decide) (by decide), hag2 rOk (by decide), hag1 rOk (by decide), h2]; simp,
         fun r hr hne => by
           rw [hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega),
               hag2 r (fun h => by subst h; omega), hag1 r (fun h => by subst h; omega)]⟩)
      (fun j st hj hbd hinv => by
        obtain ⟨hmst, hist, host, h8, h9, h10, h11, hok, hlow⟩ := hinv
        refine ⟨h10, h11, ?_⟩
        obtain ⟨u1, bu1, mu1, iu1, ou1, ru1, gu1, xu1⟩ :=
          rAssertZero_execV (rOk := rOk) (cond := .lt (.reg 9) (.load (.add (.reg 8) (.reg 10)))) hbd
            (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, h8, h9, h10, max_le_iff]
                and_intros <;> first | exact hbd.memRead_le _ | omega | (split_ifs <;> omega))
        refine ⟨u1, bu1, by rw [gu1 10 (by decide), h10], by rw [gu1 11 (by decide), h11],
          xu1.mono (by simp [RTerm.steps]) le_rfl le_rfl, fun stN hmN hiN hoN h10N hothN => ?_⟩
        refine ⟨hmN.trans (mu1.trans hmst), hiN.trans (iu1.trans hist), hoN.trans (ou1.trans host),
          by rw [hothN 8 (by decide), gu1 8 (by decide), h8],
          by rw [hothN 9 (by decide), gu1 9 (by decide), h9],
          h10N, by rw [hothN 11 (by decide), gu1 11 (by decide), h11], ?_,
          fun r hr hne => by rw [hothN r (fun h => by subst h; omega), gu1 r hne, hlow r hr hne]⟩
        rw [hothN rOk (by decide), ru1, hok]
        have hget : memRead st.mem (9 + 3 * numEdges + j) = xs.getD (9 + 3 * numEdges + j) 0 := by
          rw [hmst]; simpa only [Nat.zero_add] using hmem.getD (by omega : 9 + 3 * numEdges + j < xs.length)
        simp only [RTerm.eval, h8, h9, h10, hget]
        rw [assert_chain_zero, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
        by_cases hp : ((List.range j).all fun k => decide (xs.getD (9 + 3 * numEdges + k) 0 ≤ 2 * bIn + 1)) = true <;>
        by_cases hc : xs.getD (9 + 3 * numEdges + j) 0 ≤ 2 * bIn + 1
        · rw [ite_eq_left ⟨hp, by omega⟩, ite_eq_left (by rw [hp, decide_eq_true hc]; rfl)]
        · rw [ite_eq_right (by rintro ⟨_, h⟩; omega), ite_eq_right (by rw [hp, decide_eq_false hc]; decide)]
        · rw [ite_eq_right (by rintro ⟨h, _⟩; exact hp h), ite_eq_right (fun h => hp (Bool.and_eq_true _ _ |>.mp h).1)]
        · rw [ite_eq_right (by rintro ⟨h, _⟩; exact hp h), ite_eq_right (fun h => hp (Bool.and_eq_true _ _ |>.mp h).1)])
  obtain ⟨hm, hi, ho, _, _, _, _, hok, hlow⟩ := hinv3
  exact ⟨s3, hb3, hm, hi, ho, hok, hlow,
    (hx1.seq (hx2.seq hx3)).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

private def progZeroCnt : RAMProg 32 :=
  rFor 8 9 (.const 9) (rStore (.add (.add (.reg rWork) (.const dwOffCnt)) (.reg 8)) (.const 0))

private def progBuildOneLenAndCnt : RAMProg 32 :=
  rSeq [
    rAssign 12 (.load (.add (.const 9) (.mul (.const 3) (.reg 10)))),
    rAssign 13 (.load (.add (.const 10) (.mul (.const 3) (.reg 10)))),
    rAssign 14 (.load (.add (.const 11) (.mul (.const 3) (.reg 10)))),
    rIfNz (.eq (.reg 14) (.const 0))
      (rAssign 15 (.add (.reg 8) (.const 1)))
      (rIfNz (.eq (.reg 14) (.const 1))
        (rAssign 15 (.add (.reg 8) (.mul (.const 2) (.reg 9))))
        (rAssign 15 (.add (.reg 8) (.mul (.const 3) (.reg 9))))),
    rStore (.add (.reg rBLen) (.reg 10)) (.reg 15),
    rIfNz (.eq (.reg 14) (.const 0)) (rSeq [
      rAssign 16 (.load (.add (.reg rXsL) (.reg 12))),
      rAssign 17 (.load (.add (.reg rXsL) (.reg 13))),
      rAssign 16 (.add (.mul (.const 3) (.sub (.reg 16) (.const 1))) (.sub (.reg 17) (.const 1))),
      rStore (.add (.add (.reg rWork) (.const dwOffCnt)) (.reg 16))
        (.add (.load (.add (.add (.reg rWork) (.const dwOffCnt)) (.reg 16))) (.const 1))
    ]) .skip
  ]

private def progBuildLenAndCnt : RAMProg 32 :=
  rSeq [
    progZeroCnt,
    rAssign 8 (.add (.mul (.const 8) (.load (.const 2))) (.const 2)),
    rAssign 9 (.load (.const 3)),
    rFor 10 11 (.load (.const 7)) progBuildOneLenAndCnt
  ]

private lemma progZeroCnt_execV {baseWork V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (h3 : s.regs (uReg rWork) = baseWork)
    (hV : baseWork + dwOffCnt + 10 ≤ V) (hM : baseWork + dwOffCnt + 9 ≤ M) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      MemPresOutside s.mem s'.mem (baseWork + dwOffCnt) (baseWork + dwOffCnt + 9) ∧
      (∀ k < 9, memRead s'.mem (baseWork + dwOffCnt + k) = 0) ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 8 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV progZeroCnt s s' 115 V M := by
  let invZ : ℕ → RAMState 32 → Prop := fun j st =>
    MemPresOutside s.mem st.mem (baseWork + dwOffCnt) (baseWork + dwOffCnt + 9) ∧
    (∀ k < j, memRead st.mem (baseWork + dwOffCnt + k) = 0) ∧
    st.inp = s.inp ∧ st.out = s.out ∧
    st.regs (uReg 8) = j ∧ st.regs (uReg 9) = 9 ∧
    (∀ r : UReg, r.val < 8 → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s1, hb1, hinv1, hx1⟩ :=
    rFor_execV (i := 8) (limReg := 9) (lim := .const 9) (K := 8) (N := 9)
      (by decide) hs (by omega) (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
      (by simp [RTerm.eval]) (inv := invZ)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨by rw [hm0]; exact MemPresOutside.refl _ _ _, fun _ hk => by omega, hi0, ho0, hi_0, hlim0,
         fun r hr => hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega)⟩)
      (fun j st hj hbd hinv => by
        obtain ⟨hpres, hzero, hist, host, h8, h9, hlow⟩ := hinv
        refine ⟨h8, h9, ?_⟩
        have hst3 : st.regs (uReg rWork) = baseWork := by rw [hlow rWork (by decide), h3]
        obtain ⟨t1, bt1, mt1, it1, ot1, agt1, xt1⟩ :=
          rStore_execV (addr := .add (.add (.reg rWork) (.const dwOffCnt)) (.reg 8)) (val := .const 0) hbd
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst3, h8, max_le_iff]; and_intros <;> omega)
            (by simp [RTerm.maxVal]) (by simp [RTerm.eval, hst3, h8]; omega)
        simp only [RTerm.eval, hst3, h8] at mt1
        refine ⟨t1, bt1, by rw [agt1 (uReg 8) (by decide), h8], by rw [agt1 (uReg 9) (by decide), h9],
          xt1.mono (by simp [RTerm.steps]) le_rfl le_rfl, fun stN hmN hiN hoN h8N hothN => ?_⟩
        refine ⟨hpres.trans (by rw [hmN, mt1]; exact MemPresOutside.memWrite_in (by omega) (by omega)),
          fun k hk => by
            rw [hmN, mt1]
            by_cases hkj : k = j
            · subst hkj; exact memRead_memWrite_self _ _ _
            · rw [memRead_memWrite_ne _ _ _ _ (by omega)]; exact hzero k (by omega),
          hiN.trans (it1.trans hist), hoN.trans (ot1.trans host), h8N,
          by rw [hothN 9 (by decide), agt1 (uReg 9) (by decide), h9],
          fun r hr => by rw [hothN r (fun h => by subst h; omega), agt1 (uReg r) r.isLt, hlow r hr]⟩)
  obtain ⟨hpres1, hzero1, hi1, ho1, _, _, hlow1⟩ := hinv1
  exact ⟨s1, hb1, hpres1, hzero1, hi1, ho1, hlow1, hx1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩

private lemma progBuildOneLenAndCnt_execV
    {xsLen N numEdges j Lw h V M : ℕ} {xs : List ℕ} {st : RAMState 32}
    (hbd : ValBounded st V M)
    (h1 : st.regs (uReg rXsL) = xsLen)
    (h7 : st.regs (uReg rBLen) = xsLen + N)
    (h3 : st.regs (uReg rWork) = xsLen + N + numEdges)
    (h8 : st.regs (uReg 8) = Lw) (h9 : st.regs (uReg 9) = h) (h10 : st.regs (uReg 10) = j)
    (hj : j < numEdges) (hxs_len : 9 + 3 * numEdges ≤ xs.length) (hxs_eq : xs.length = xsLen)
    (hmem : SliceAt st.mem 0 xs)
    (hdeg : ∀ v < N, memRead st.mem (xsLen + v) = centerDeg (decodedEdges xs numEdges) v)
    (he_ok : ∀ e ∈ decodedEdges xs numEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1)
    (hdeg3 : ∀ v < N, centerDeg (decodedEdges xs numEdges) v ≤ 3)
    (hlen_prev : ∀ i < j, memRead st.mem (xsLen + N + i) = wireLenOfKind Lw h ((decodedEdges xs numEdges).getD i (0, 0, 0)).2.2)
    (hcnt_prev : ∀ d1 d2, 1 ≤ d1 → d1 ≤ 3 → 1 ≤ d2 → d2 ≤ 3 →
      memRead st.mem (xsLen + N + numEdges + dwOffCnt + 3 * (d1 - 1) + (d2 - 1)) =
        (((decodedEdges xs numEdges).take j).filter fun e =>
          decide (e.2.2 = 0 ∧ centerDeg (decodedEdges xs numEdges) e.1 = d1 ∧
            centerDeg (decodedEdges xs numEdges) e.2.1 = d2)).length)
    (hV : xsLen + N + numEdges + dwOffCnt + 20 + Lw + 3 * h ≤ V)
    (hM : xsLen + N + numEdges + dwOffCnt + 9 ≤ M) :
    let edges := decodedEdges xs numEdges
    ∃ u : RAMState 32, ValBounded u V M ∧
      MemPresOutside st.mem u.mem (xsLen + N) (xsLen + N + numEdges + dwOffCnt + 9) ∧
      (∀ i < j + 1, memRead u.mem (xsLen + N + i) = wireLenOfKind Lw h (edges.getD i (0, 0, 0)).2.2) ∧
      (∀ d1 d2, 1 ≤ d1 → d1 ≤ 3 → 1 ≤ d2 → d2 ≤ 3 →
        memRead u.mem (xsLen + N + numEdges + dwOffCnt + 3 * (d1 - 1) + (d2 - 1)) =
          ((edges.take (j + 1)).filter fun e =>
            decide (e.2.2 = 0 ∧ centerDeg edges e.1 = d1 ∧ centerDeg edges e.2.1 = d2)).length) ∧
      u.inp = st.inp ∧ u.out = st.out ∧
      (∀ r : UReg, r.val ≤ 11 → u.regs (uReg r) = st.regs (uReg r)) ∧
      ExecV progBuildOneLenAndCnt st u 100 V M := by
  intro edges
  set baseLen := xsLen + N
  set baseWork := xsLen + N + numEdges
  let cntPref : ℕ → ℕ → ℕ → ℕ := fun k d1 d2 =>
    ((edges.take k).filter fun e => decide (e.2.2 = 0 ∧ centerDeg edges e.1 = d1 ∧ centerDeg edges e.2.1 = d2)).length
  have hjE : j < edges.length := by rw [decodedEdges_length]; exact hj
  set e := edges[j]'hjE
  have he_prop := he_ok e (List.getElem_mem hjE)
  have he_eq : e = (xs.getD (9 + 3 * j) 0, xs.getD (9 + 3 * j + 1) 0, xs.getD (9 + 3 * j + 2) 0) :=
    decodedEdges_getElem xs numEdges j hj
  have hgetD_e : edges.getD j (0, 0, 0) = e := List.getD_eq_getElem _ _ hjE
  have hm_u : memRead st.mem (9 + 3 * j) = e.1 := by
    rw [he_eq]; simpa only [Nat.zero_add] using hmem.getD (by omega : 9 + 3 * j < xs.length)
  have hm_v : memRead st.mem (10 + 3 * j) = e.2.1 := by
    rw [he_eq, show 10 + 3 * j = 9 + 3 * j + 1 by omega]
    simpa only [Nat.zero_add] using hmem.getD (by omega : 9 + 3 * j + 1 < xs.length)
  have hm_k : memRead st.mem (11 + 3 * j) = e.2.2 := by
    rw [he_eq, show 11 + 3 * j = 9 + 3 * j + 2 by omega]
    simpa only [Nat.zero_add] using hmem.getD (by omega : 9 + 3 * j + 2 < xs.length)
  obtain ⟨u1, bu1, mu1, iu1, ou1, ru1, gu1, xu1⟩ :=
    rAssign_execV (dst := 12) (e := .load (.add (.const 9) (.mul (.const 3) (.reg 10)))) hbd
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, h10, max_le_iff]; and_intros <;> first | exact hbd.memRead_le _ | omega)
  have hu1_12 : u1.regs (uReg 12) = e.1 := by rw [ru1]; simp only [RTerm.eval, h10, hm_u]
  have hu1_10 : u1.regs (uReg 10) = j := by rw [gu1 10 (by decide), h10]
  obtain ⟨u2, bu2, mu2, iu2, ou2, ru2, gu2, xu2⟩ :=
    rAssign_execV (dst := 13) (e := .load (.add (.const 10) (.mul (.const 3) (.reg 10)))) bu1
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu1_10, max_le_iff]; and_intros <;> first | exact bu1.memRead_le _ | omega)
  have hu2_13 : u2.regs (uReg 13) = e.2.1 := by rw [ru2]; simp only [RTerm.eval, hu1_10, mu1, hm_v]
  have hu2_10 : u2.regs (uReg 10) = j := by rw [gu2 10 (by decide), hu1_10]
  obtain ⟨u3, bu3, mu3, iu3, ou3, ru3, gu3, xu3⟩ :=
    rAssign_execV (dst := 14) (e := .load (.add (.const 11) (.mul (.const 3) (.reg 10)))) bu2
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu2_10, max_le_iff]; and_intros <;> first | exact bu2.memRead_le _ | omega)
  have hu3_14 : u3.regs (uReg 14) = e.2.2 := by rw [ru3]; simp only [RTerm.eval, hu2_10, mu2, mu1, hm_k]
  have hu3_12 : u3.regs (uReg 12) = e.1 := by rw [gu3 12 (by decide), gu2 12 (by decide), hu1_12]
  have hu3_13 : u3.regs (uReg 13) = e.2.1 := by rw [gu3 13 (by decide), hu2_13]
  have hu3_m : u3.mem = st.mem := mu3.trans (mu2.trans mu1)
  have hu3_le11 : ∀ r : UReg, r.val ≤ 11 → u3.regs (uReg r) = st.regs (uReg r) := fun r hr => by
    rw [gu3 r (fun h => by subst h; omega), gu2 r (fun h => by subst h; omega), gu1 r (fun h => by subst h; omega)]
  let P15 : RAMState 32 → Prop := fun z =>
    z.mem = st.mem ∧ z.inp = u3.inp ∧ z.out = u3.out ∧
    z.regs (uReg 15) = wireLenOfKind Lw h e.2.2 ∧
    (∀ r : UReg, r ≠ 15 → z.regs (uReg r) = u3.regs (uReg r))
  obtain ⟨u4, bu4, hP4, xu4⟩ :=
    rIfNz_execV (cond := .eq (.reg 14) (.const 0)) (K := 15) bu3 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; and_intros <;> first | exact bu3.1 _ | omega | (split_ifs <;> omega))
      (P := P15)
      (fun hnz a0 ba0 ma0 ia0 oa0 aga0 => by
        have hk0 : e.2.2 = 0 := by simp only [RTerm.eval, hu3_14] at hnz; by_contra hne; simp [hne] at hnz
        have ha0_8 : a0.regs (uReg 8) = Lw := by rw [aga0 (uReg 8) (by decide), hu3_le11 8 (by decide), h8]
        obtain ⟨a1, ba1, ma1, ia1, oa1, ra1, ga1, xa1⟩ :=
          rAssign_execV (dst := 15) (e := .add (.reg 8) (.const 1)) ba0 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ha0_8, max_le_iff]; and_intros <;> omega)
        refine ⟨a1, ba1, ⟨ma1.trans (ma0.trans hu3_m), ia1.trans ia0, oa1.trans oa0, ?_,
          fun r hr => by rw [ga1 r hr, aga0 (uReg r) r.isLt]⟩, xa1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
        rw [ra1]; simp [RTerm.eval, ha0_8, wireLenOfKind, hk0])
      (fun hz a0 ba0 ma0 ia0 oa0 aga0 => by
        have hk0 : e.2.2 ≠ 0 := by simp only [RTerm.eval, hu3_14] at hz; intro h'; simp [h'] at hz
        have ha0_14 : a0.regs (uReg 14) = e.2.2 := by rw [aga0 (uReg 14) (by decide), hu3_14]
        have ha0_8 : a0.regs (uReg 8) = Lw := by rw [aga0 (uReg 8) (by decide), hu3_le11 8 (by decide), h8]
        have ha0_9 : a0.regs (uReg 9) = h := by rw [aga0 (uReg 9) (by decide), hu3_le11 9 (by decide), h9]
        obtain ⟨a1, ba1, hPa1, xa1⟩ :=
          rIfNz_execV (cond := .eq (.reg 14) (.const 1)) (K := 6) ba0 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; and_intros <;> first | exact ba0.1 _ | omega | (split_ifs <;> omega))
            (P := P15)
            (fun hnz1 b0 bb0 mb0 ib0 ob0 agb0 => by
              have hk1 : e.2.2 = 1 := by simp only [RTerm.eval, ha0_14] at hnz1; by_contra hne; simp [hne] at hnz1
              have hb0_8 : b0.regs (uReg 8) = Lw := by rw [agb0 (uReg 8) (by decide), ha0_8]
              have hb0_9 : b0.regs (uReg 9) = h := by rw [agb0 (uReg 9) (by decide), ha0_9]
              obtain ⟨b1, bb1, mb1, ib1, ob1, rb1, gb1, xb1⟩ :=
                rAssign_execV (dst := 15) (e := .add (.reg 8) (.mul (.const 2) (.reg 9))) bb0 (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, hb0_8, hb0_9, max_le_iff]; and_intros <;> omega)
              refine ⟨b1, bb1, ⟨mb1.trans (mb0.trans (ma0.trans hu3_m)), ib1.trans (ib0.trans ia0),
                ob1.trans (ob0.trans oa0), ?_,
                fun r hr => by rw [gb1 r hr, agb0 (uReg r) r.isLt, aga0 (uReg r) r.isLt]⟩,
                xb1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
              rw [rb1]; simp [RTerm.eval, hb0_8, hb0_9, wireLenOfKind, hk1])
            (fun hz1 b0 bb0 mb0 ib0 ob0 agb0 => by
              have hk1 : e.2.2 ≠ 1 := by simp only [RTerm.eval, ha0_14] at hz1; intro h'; simp [h'] at hz1
              have hb0_8 : b0.regs (uReg 8) = Lw := by rw [agb0 (uReg 8) (by decide), ha0_8]
              have hb0_9 : b0.regs (uReg 9) = h := by rw [agb0 (uReg 9) (by decide), ha0_9]
              obtain ⟨b1, bb1, mb1, ib1, ob1, rb1, gb1, xb1⟩ :=
                rAssign_execV (dst := 15) (e := .add (.reg 8) (.mul (.const 3) (.reg 9))) bb0 (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, hb0_8, hb0_9, max_le_iff]; and_intros <;> omega)
              refine ⟨b1, bb1, ⟨mb1.trans (mb0.trans (ma0.trans hu3_m)), ib1.trans (ib0.trans ia0),
                ob1.trans (ob0.trans oa0), ?_,
                fun r hr => by rw [gb1 r hr, agb0 (uReg r) r.isLt, aga0 (uReg r) r.isLt]⟩,
                xb1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
              rw [rb1]; simp [RTerm.eval, hb0_8, hb0_9, wireLenOfKind, hk0, hk1])
        exact ⟨a1, ba1, hPa1, xa1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
  obtain ⟨mu4, iu4, ou4, hu4_15, gu4⟩ := hP4
  have hu4_7 : u4.regs (uReg rBLen) = baseLen := by rw [gu4 rBLen (by decide), hu3_le11 rBLen (by decide), h7]
  have hu4_10 : u4.regs (uReg 10) = j := by rw [gu4 10 (by decide), hu3_le11 10 (by decide), h10]
  obtain ⟨u5, bu5, mu5, iu5, ou5, ag5, xu5⟩ :=
    rStore_execV (addr := .add (.reg rBLen) (.reg 10)) (val := .reg 15) bu4
      (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu4_7, hu4_10, max_le_iff]; and_intros <;> omega)
      (by simp [RTerm.maxVal]; exact bu4.1 _) (by simp [RTerm.eval, hu4_7, hu4_10]; omega)
  simp only [RTerm.eval, hu4_7, hu4_10, hu4_15, mu4] at mu5
  have hu5_14 : u5.regs (uReg 14) = e.2.2 := by rw [ag5 (uReg 14) (by decide), gu4 14 (by decide), hu3_14]
  have hu5_12 : u5.regs (uReg 12) = e.1 := by rw [ag5 (uReg 12) (by decide), gu4 12 (by decide), hu3_12]
  have hu5_13 : u5.regs (uReg 13) = e.2.1 := by rw [ag5 (uReg 13) (by decide), gu4 13 (by decide), hu3_13]
  have hu5_le11 : ∀ r : UReg, r.val ≤ 11 → u5.regs (uReg r) = st.regs (uReg r) := fun r hr => by
    rw [ag5 (uReg r) r.isLt, gu4 r (fun h => by subst h; omega), hu3_le11 r hr]
  have hdeg_e1 : 1 ≤ centerDeg edges e.1 ∧ centerDeg edges e.1 ≤ 3 := by
    refine ⟨?_, hdeg3 e.1 he_prop.1⟩
    unfold centerDeg
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem hjE, decide_eq_true (Or.inl rfl)⟩)
  have hdeg_e2 : 1 ≤ centerDeg edges e.2.1 ∧ centerDeg edges e.2.1 ≤ 3 := by
    refine ⟨?_, hdeg3 e.2.1 he_prop.2.1⟩
    unfold centerDeg
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem hjE, decide_eq_true (Or.inr rfl)⟩)
  let P6 : RAMState 32 → Prop := fun z =>
    MemPresOutside st.mem z.mem baseLen (baseWork + dwOffCnt + 9) ∧
    (∀ i < j + 1, memRead z.mem (baseLen + i) = wireLenOfKind Lw h (edges.getD i (0, 0, 0)).2.2) ∧
    (∀ d1 d2, 1 ≤ d1 → d1 ≤ 3 → 1 ≤ d2 → d2 ≤ 3 →
      memRead z.mem (baseWork + dwOffCnt + 3 * (d1 - 1) + (d2 - 1)) = cntPref (j + 1) d1 d2) ∧
    z.inp = u5.inp ∧ z.out = u5.out ∧
    (∀ r : UReg, r.val ≤ 11 → z.regs (uReg r) = st.regs (uReg r))
  obtain ⟨u6, bu6, hP6, xu6⟩ :=
    rIfNz_execV (cond := .eq (.reg 14) (.const 0)) (K := 40) bu5 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; and_intros <;> first | exact bu5.1 _ | omega | (split_ifs <;> omega))
      (P := P6)
      (fun hnz a0 ba0 ma0 ia0 oa0 aga0 => by
        have hk0 : e.2.2 = 0 := by simp only [RTerm.eval, hu5_14] at hnz; by_contra hne; simp [hne] at hnz
        have ha0_1 : a0.regs (uReg rXsL) = xsLen := by rw [aga0 (uReg rXsL) (by decide), hu5_le11 rXsL (by decide), h1]
        have ha0_3 : a0.regs (uReg rWork) = baseWork := by rw [aga0 (uReg rWork) (by decide), hu5_le11 rWork (by decide), h3]
        have ha0_12 : a0.regs (uReg 12) = e.1 := by rw [aga0 (uReg 12) (by decide), hu5_12]
        have ha0_13 : a0.regs (uReg 13) = e.2.1 := by rw [aga0 (uReg 13) (by decide), hu5_13]
        have ha0_d1 : memRead a0.mem (xsLen + e.1) = centerDeg edges e.1 := by
          rw [ma0, mu5, memRead_memWrite_ne _ _ _ _ (by omega)]; exact hdeg e.1 he_prop.1
        have ha0_d2 : memRead a0.mem (xsLen + e.2.1) = centerDeg edges e.2.1 := by
          rw [ma0, mu5, memRead_memWrite_ne _ _ _ _ (by omega)]; exact hdeg e.2.1 he_prop.2.1
        obtain ⟨c1, bc1, mc1, ic1, oc1, rc1, gc1, xc1⟩ :=
          rAssign_execV (dst := 16) (e := .load (.add (.reg rXsL) (.reg 12))) ba0 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ha0_1, ha0_12, max_le_iff]; and_intros <;> first | exact ba0.memRead_le _ | omega)
        have hc1_16 : c1.regs (uReg 16) = centerDeg edges e.1 := by rw [rc1]; simp only [RTerm.eval, ha0_1, ha0_12, ha0_d1]
        have hc1_1 : c1.regs (uReg rXsL) = xsLen := by rw [gc1 rXsL (by decide), ha0_1]
        have hc1_13 : c1.regs (uReg 13) = e.2.1 := by rw [gc1 13 (by decide), ha0_13]
        obtain ⟨c2, bc2, mc2, ic2, oc2, rc2, gc2, xc2⟩ :=
          rAssign_execV (dst := 17) (e := .load (.add (.reg rXsL) (.reg 13))) bc1 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hc1_1, hc1_13, max_le_iff]; and_intros <;> first | exact bc1.memRead_le _ | omega)
        have hc2_17 : c2.regs (uReg 17) = centerDeg edges e.2.1 := by rw [rc2]; simp only [RTerm.eval, hc1_1, hc1_13, mc1, ha0_d2]
        have hc2_16 : c2.regs (uReg 16) = centerDeg edges e.1 := by rw [gc2 16 (by decide), hc1_16]
        set slot := 3 * (centerDeg edges e.1 - 1) + (centerDeg edges e.2.1 - 1)
        have hslot9 : slot < 9 := by dsimp [slot]; omega
        obtain ⟨c3, bc3, mc3, ic3, oc3, rc3, gc3, xc3⟩ :=
          rAssign_execV (dst := 16)
            (e := .add (.mul (.const 3) (.sub (.reg 16) (.const 1))) (.sub (.reg 17) (.const 1))) bc2
            (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hc2_16, hc2_17, max_le_iff]; and_intros <;> omega)
        have hc3_16 : c3.regs (uReg 16) = slot := by rw [rc3]; simp only [RTerm.eval, hc2_16, hc2_17, slot]
        have hc3_3 : c3.regs (uReg rWork) = baseWork := by rw [gc3 rWork (by decide), gc2 rWork (by decide), gc1 rWork (by decide), ha0_3]
        have hc3_m : c3.mem = u5.mem := mc3.trans (mc2.trans (mc1.trans ma0))
        have hcur_cnt : memRead c3.mem (baseWork + dwOffCnt + slot) =
            cntPref j (centerDeg edges e.1) (centerDeg edges e.2.1) := by
          rw [hc3_m, mu5, memRead_memWrite_ne _ _ _ _ (by omega)]
          have hadd : baseWork + dwOffCnt + slot =
              baseWork + dwOffCnt + 3 * (centerDeg edges e.1 - 1) + (centerDeg edges e.2.1 - 1) := by dsimp [slot]; omega
          rw [hadd]; exact hcnt_prev _ _ hdeg_e1.1 hdeg_e1.2 hdeg_e2.1 hdeg_e2.2
        have hcur_le : cntPref j (centerDeg edges e.1) (centerDeg edges e.2.1) ≤ j :=
          le_trans (List.length_filter_le _ _) (List.length_take_le j edges)
        obtain ⟨c4, bc4, mc4, ic4, oc4, agc4, xc4⟩ :=
          rStore_execV (addr := .add (.add (.reg rWork) (.const dwOffCnt)) (.reg 16))
            (val := .add (.load (.add (.add (.reg rWork) (.const dwOffCnt)) (.reg 16))) (.const 1)) bc3
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hc3_3, hc3_16, max_le_iff]; and_intros <;> omega)
            (by simp only [RTerm.maxVal, RTerm.eval, hc3_3, hc3_16, hcur_cnt, max_le_iff]; and_intros <;> omega)
            (by simp [RTerm.eval, hc3_3, hc3_16]; omega)
        simp only [RTerm.eval, hc3_3, hc3_16, hcur_cnt] at mc4
        have hc4_m : c4.mem = memWrite (memWrite st.mem (baseLen + j) (wireLenOfKind Lw h e.2.2))
            (baseWork + dwOffCnt + slot) (cntPref j (centerDeg edges e.1) (centerDeg edges e.2.1) + 1) := by
          rw [mc4, hc3_m, mu5]
        refine ⟨c4, bc4, ⟨?_, ?_, ?_,
          ic4.trans (ic3.trans (ic2.trans (ic1.trans ia0))),
          oc4.trans (oc3.trans (oc2.trans (oc1.trans oa0))),
          fun r hr => by
            rw [agc4 (uReg r) r.isLt, gc3 r (fun h => by subst h; omega),
              gc2 r (fun h => by subst h; omega), gc1 r (fun h => by subst h; omega),
              aga0 (uReg r) r.isLt, hu5_le11 r hr]⟩,
          (xc1.seq (xc2.seq (xc3.seq xc4))).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
        · rw [hc4_m]
          exact (MemPresOutside.memWrite_in (by omega) (by omega)).trans
            (MemPresOutside.memWrite_in (by omega) (by omega))
        · intro i hi
          rw [hc4_m, memRead_memWrite_ne _ _ _ _ (by omega)]
          by_cases hij : i = j
          · subst hij; rw [memRead_memWrite_self, hgetD_e]
          · rw [memRead_memWrite_ne _ _ _ _ (by omega)]; exact hlen_prev i (by omega)
        · intro d1 d2 hd1a hd1b hd2a hd2b
          rw [hc4_m]
          have hej : edges[j]'hjE = e := rfl
          dsimp only [cntPref]
          rw [edges_take_succ edges hjE, List.filter_append, List.length_append, List.filter_cons, List.filter_nil, hej]
          by_cases hmatch : centerDeg edges e.1 = d1 ∧ centerDeg edges e.2.1 = d2
          · rcases hmatch with ⟨hd1eq, hd2eq⟩
            have haddr : baseWork + dwOffCnt + 3 * (d1 - 1) + (d2 - 1) = baseWork + dwOffCnt + slot := by
              dsimp [slot]; omega
            rw [haddr, memRead_memWrite_self, hd1eq, hd2eq]
            simp [hk0]
          · have hne_addr : baseWork + dwOffCnt + 3 * (d1 - 1) + (d2 - 1) ≠ baseWork + dwOffCnt + slot := by
              dsimp [slot]; omega
            rw [memRead_memWrite_ne _ _ _ _ hne_addr, memRead_memWrite_ne _ _ _ _ (by omega),
              hcnt_prev d1 d2 hd1a hd1b hd2a hd2b]
            have hf : ¬ (e.2.2 = 0 ∧ centerDeg edges e.1 = d1 ∧ centerDeg edges e.2.1 = d2) := by tauto
            simp [hf]; rfl)
      (fun hz a0 ba0 ma0 ia0 oa0 aga0 => by
        have hk0 : e.2.2 ≠ 0 := by simp only [RTerm.eval, hu5_14] at hz; intro h'; simp [h'] at hz
        have ha0_m : a0.mem = memWrite st.mem (baseLen + j) (wireLenOfKind Lw h e.2.2) := ma0.trans mu5
        refine ⟨a0, ba0, ⟨by rw [ha0_m]; exact MemPresOutside.memWrite_in (by omega) (by omega),
          fun i hi => by
            rw [ha0_m]
            by_cases hij : i = j
            · subst hij; rw [memRead_memWrite_self, hgetD_e]
            · rw [memRead_memWrite_ne _ _ _ _ (by omega)]; exact hlen_prev i (by omega),
          fun d1 d2 hd1a hd1b hd2a hd2b => by
            rw [ha0_m, memRead_memWrite_ne _ _ _ _ (by omega), hcnt_prev d1 d2 hd1a hd1b hd2a hd2b]
            have hej : edges[j]'hjE = e := rfl
            dsimp only [cntPref]
            rw [edges_take_succ edges hjE, List.filter_append, List.length_append, List.filter_cons, List.filter_nil, hej]
            simp [hk0]; rfl,
          ia0, oa0, fun r hr => by rw [aga0 (uReg r) r.isLt, hu5_le11 r hr]⟩,
          (ExecV.skip ba0).mono (by omega) le_rfl le_rfl⟩)
  obtain ⟨hpres6, hlen6, hcnt6, iu6, ou6, hu6_le11⟩ := hP6
  exact ⟨u6, bu6, hpres6, hlen6, hcnt6,
    iu6.trans (iu5.trans (iu4.trans (iu3.trans (iu2.trans iu1)))),
    ou6.trans (ou5.trans (ou4.trans (ou3.trans (ou2.trans ou1)))),
    hu6_le11,
    (xu1.seq (xu2.seq (xu3.seq (xu4.seq (xu5.seq xu6))))).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩

private lemma progBuildLenAndCnt_execV
    {xsLen N numEdges t h V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h1 : s.regs (uReg rXsL) = xsLen)
    (h7 : s.regs (uReg rBLen) = xsLen + N)
    (h3 : s.regs (uReg rWork) = xsLen + N + numEdges)
    (hxs_len : 9 + 3 * numEdges ≤ xs.length) (hxs_eq : xs.length = xsLen)
    (hmem : SliceAt s.mem 0 xs)
    (hm2 : memRead s.mem 2 = t) (hm3 : memRead s.mem 3 = h) (hm7 : memRead s.mem 7 = numEdges)
    (hdeg : ∀ v < N, memRead s.mem (xsLen + v) = centerDeg (decodedEdges xs numEdges) v)
    (he_ok : ∀ e ∈ decodedEdges xs numEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1)
    (hdeg3 : ∀ v < N, centerDeg (decodedEdges xs numEdges) v ≤ 3)
    (hV : xsLen + N + numEdges + dwOffCnt + 20 + (8 * t + 2) + 3 * h ≤ V)
    (hM : xsLen + N + numEdges + dwOffCnt + 9 ≤ M) :
    let edges := decodedEdges xs numEdges
    let Lw := 8 * t + 2
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      MemPresOutside s.mem s'.mem (xsLen + N) (xsLen + N + numEdges + dwOffCnt + 9) ∧
      (∀ i < numEdges, memRead s'.mem (xsLen + N + i) = wireLenOfKind Lw h (edges.getD i (0, 0, 0)).2.2) ∧
      (∀ d1 d2, 1 ≤ d1 → d1 ≤ 3 → 1 ≤ d2 → d2 ≤ 3 →
        memRead s'.mem (xsLen + N + numEdges + dwOffCnt + 3 * (d1 - 1) + (d2 - 1)) =
          pathDegCount edges d1 d2) ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 8 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV progBuildLenAndCnt s s' (numEdges * 110 + 140) V M := by
  intro edges Lw
  set baseLen := xsLen + N
  set baseWork := xsLen + N + numEdges
  obtain ⟨s1, hb1, hpres1, hzero1, hi1, ho1, hlow1, hx1⟩ := progZeroCnt_execV hs h3 (by omega) hM
  have hs1_m2 : memRead s1.mem 2 = t := by rw [hpres1 2 (Or.inl (by omega)), hm2]
  have hs1_m3 : memRead s1.mem 3 = h := by rw [hpres1 3 (Or.inl (by omega)), hm3]
  have hs1_m7 : memRead s1.mem 7 = numEdges := by rw [hpres1 7 (Or.inl (by omega)), hm7]
  obtain ⟨s2, hb2, hm2', hi2, ho2, hr8_2, hag2, hx2⟩ :=
    rAssign_execV (dst := 8) (e := .add (.mul (.const 8) (.load (.const 2))) (.const 2)) hb1
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs1_m2, max_le_iff]; and_intros <;> omega)
  have hs2_8 : s2.regs (uReg 8) = Lw := by rw [hr8_2]; simp only [RTerm.eval, hs1_m2, Lw]
  obtain ⟨s3, hb3, hm3', hi3, ho3, hr9_3, hag3, hx3⟩ :=
    rAssign_execV (dst := 9) (e := .load (.const 3)) hb2 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hm2', hs1_m3, max_le_iff]; and_intros <;> omega)
  have hs3_9 : s3.regs (uReg 9) = h := by rw [hr9_3]; simp only [RTerm.eval, hm2', hs1_m3]
  have hs3_8 : s3.regs (uReg 8) = Lw := by rw [hag3 8 (by decide), hs2_8]
  have hs3_m : s3.mem = s1.mem := hm3'.trans hm2'
  have hs3_low : ∀ r : UReg, r.val < 8 → s3.regs (uReg r) = s.regs (uReg r) := fun r hr => by
    rw [hag3 r (fun h => by subst h; omega), hag2 r (fun h => by subst h; omega), hlow1 r hr]
  let inv : ℕ → RAMState 32 → Prop := fun j st =>
    MemPresOutside s.mem st.mem baseLen (baseWork + dwOffCnt + 9) ∧
    (∀ i < j, memRead st.mem (baseLen + i) = wireLenOfKind Lw h (edges.getD i (0, 0, 0)).2.2) ∧
    (∀ d1 d2, 1 ≤ d1 → d1 ≤ 3 → 1 ≤ d2 → d2 ≤ 3 →
      memRead st.mem (baseWork + dwOffCnt + 3 * (d1 - 1) + (d2 - 1)) =
        ((edges.take j).filter fun e => decide (e.2.2 = 0 ∧ centerDeg edges e.1 = d1 ∧ centerDeg edges e.2.1 = d2)).length) ∧
    st.inp = s.inp ∧ st.out = s.out ∧
    st.regs (uReg 8) = Lw ∧ st.regs (uReg 9) = h ∧
    st.regs (uReg 10) = j ∧ st.regs (uReg 11) = numEdges ∧
    (∀ r : UReg, r.val < 8 → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s4, hb4, hinv4, hx4⟩ :=
    rFor_execV (i := 10) (limReg := 11) (lim := .load (.const 7)) (K := 100) (N := numEdges)
      (by decide) hb3 (by omega) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs3_m, hs1_m7, max_le_iff]; and_intros <;> omega)
      (by simp [RTerm.eval, hs3_m, hs1_m7]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨by rw [hm0, hs3_m]; exact hpres1.mono (by omega) le_rfl,
         fun _ hi => by omega,
         fun d1 d2 hd1a hd1b hd2a hd2b => by
           rw [hm0, hs3_m, show baseWork + dwOffCnt + 3 * (d1 - 1) + (d2 - 1) =
             baseWork + dwOffCnt + (3 * (d1 - 1) + (d2 - 1)) by omega]
           exact hzero1 _ (by omega),
         hi0.trans (hi3.trans (hi2.trans hi1)), ho0.trans (ho3.trans (ho2.trans ho1)),
         by rw [hoth0 8 (by decide) (by decide), hs3_8],
         by rw [hoth0 9 (by decide) (by decide), hs3_9], hi_0, hlim0,
         fun r hr => by rw [hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega), hs3_low r hr]⟩)
      (fun j st hj hbd hinv => by
        obtain ⟨hpres, hlen_arr, hcnt, hist, host, h8, h9, h10, h11, hlow⟩ := hinv
        refine ⟨h10, h11, ?_⟩
        obtain ⟨u, bu, hprU, hlenU, hcntU, iu, ou, gu, xu⟩ :=
          progBuildOneLenAndCnt_execV hbd
            (by rw [hlow rXsL (by decide), h1]) (by rw [hlow rBLen (by decide), h7])
            (by rw [hlow rWork (by decide), h3]) h8 h9 h10 hj hxs_len hxs_eq
            (hmem.of_presOutside hpres (Or.inl (by omega)))
            (fun v hv => by rw [hpres _ (Or.inl (by omega))]; exact hdeg v hv)
            he_ok hdeg3 hlen_arr hcnt hV hM
        refine ⟨u, bu, by rw [gu 10 (by decide), h10], by rw [gu 11 (by decide), h11], xu,
          fun stN hmN hiN hoN h10N hothN =>
            ⟨hpres.trans (by rw [hmN]; exact hprU),
             fun i hi => by rw [hmN]; exact hlenU i hi,
             fun d1 d2 hd1a hd1b hd2a hd2b => by rw [hmN]; exact hcntU d1 d2 hd1a hd1b hd2a hd2b,
             hiN.trans (iu.trans hist), hoN.trans (ou.trans host),
             by rw [hothN 8 (by decide), gu 8 (by decide), h8],
             by rw [hothN 9 (by decide), gu 9 (by decide), h9],
             h10N, by rw [hothN 11 (by decide), gu 11 (by decide), h11],
             fun r hr => by rw [hothN r (fun h => by subst h; omega), gu r (by omega), hlow r hr]⟩⟩)
  obtain ⟨hpres4, hlen4, hcnt4, hi4, ho4, _, _, _, _, hlow4⟩ := hinv4
  have htake_full : edges.take numEdges = edges := List.take_of_length_le (by rw [decodedEdges_length])
  exact ⟨s4, hb4, hpres4, hlen4,
    fun d1 d2 hd1a hd1b hd2a hd2b => by
      unfold pathDegCount
      simpa only [htake_full] using hcnt4 d1 d2 hd1a hd1b hd2a hd2b,
    hi4, ho4, hlow4,
    (hx1.seq (hx2.seq (hx3.seq hx4))).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

/-! ## Section 6: Phase 3 — Header Writer & `dwPairJobs` Emitter -/

private def progWriteInitHeader : RAMProg 32 :=
  rSeq [
    rStore (.reg rOutB) (.reg rBIn),
    rFor 8 9 (.const 7) (rStore (.add (.add (.reg rOutB) (.const 1)) (.reg 8)) (.load (.reg 8))),
    rStore (.add (.reg rOutB) (.const 8)) (.load (.const 8)),
    rAssign rOutP (.add (.reg rOutB) (.const 11)),
    rAssign rNJob (.const 0)
  ]

private lemma progWriteInitHeader_execV {bIn outBase V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h0 : s.regs (uReg rBIn) = bIn) (h4 : s.regs (uReg rOutB) = outBase)
    (h9 : 9 ≤ xs.length) (hmem : SliceAt s.mem 0 xs)
    (hdisj : 9 ≤ outBase) (hV : outBase + 15 ≤ V) (hM : outBase + 11 ≤ M) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      MemPresOutside s.mem s'.mem outBase (outBase + 11) ∧
      SliceAt s'.mem outBase [bIn, xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0,
        xs.getD 4 0, xs.getD 5 0, xs.getD 6 0, xs.getD 8 0] ∧
      s'.regs (uReg rOutP) = outBase + 11 ∧
      s'.regs (uReg rNJob) = 0 ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 8 → r ≠ rOutP → r ≠ rNJob → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV progWriteInitHeader s s' 120 V M := by
  obtain ⟨s1, hb1, hm1, hi1, ho1, ag1, hx1⟩ :=
    rStore_execV (addr := .reg rOutB) (val := .reg rBIn) hs
      (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal, h4]; omega) (by simp [RTerm.maxVal]; exact hs.1 _)
      (by simp [RTerm.eval, h4]; omega)
  simp only [RTerm.eval, h4, h0] at hm1
  have hs1_4 : s1.regs (uReg rOutB) = outBase := by rw [ag1 (uReg rOutB) (by decide), h4]
  let inv : ℕ → RAMState 32 → Prop := fun j st =>
    MemPresOutside s.mem st.mem outBase (outBase + 11) ∧
    memRead st.mem outBase = bIn ∧
    (∀ k < j, memRead st.mem (outBase + 1 + k) = xs.getD k 0) ∧
    st.inp = s.inp ∧ st.out = s.out ∧
    st.regs (uReg 8) = j ∧ st.regs (uReg 9) = 7 ∧
    (∀ r : UReg, r.val < 8 → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s2, hb2, hinv2, hx2⟩ :=
    rFor_execV (i := 8) (limReg := 9) (lim := .const 7) (K := 10) (N := 7)
      (by decide) hb1 (by omega) (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
      (by simp [RTerm.eval]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨by rw [hm0, hm1]; exact MemPresOutside.memWrite_in (by omega) (by omega),
         by rw [hm0, hm1, memRead_memWrite_self], fun _ hk => by omega,
         hi0.trans hi1, ho0.trans ho1, hi_0, hlim0,
         fun r hr => by rw [hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega), ag1 (uReg r) r.isLt]⟩)
      (fun j st hj hbd hinv => by
        obtain ⟨hpres, h0m, hk_m, hist, host, h8, h9', hlow⟩ := hinv
        refine ⟨h8, h9', ?_⟩
        have hst4 : st.regs (uReg rOutB) = outBase := by rw [hlow rOutB (by decide), h4]
        have hxj : memRead st.mem j = xs.getD j 0 := by
          rw [hpres j (Or.inl (by omega))]; simpa only [Nat.zero_add] using hmem.getD (by omega : j < xs.length)
        obtain ⟨t1, bt1, mt1, it1, ot1, agt1, xt1⟩ :=
          rStore_execV (addr := .add (.add (.reg rOutB) (.const 1)) (.reg 8)) (val := .load (.reg 8)) hbd
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst4, h8, max_le_iff]; and_intros <;> omega)
            (by simp only [RTerm.maxVal, RTerm.eval, h8, max_le_iff]; exact ⟨by omega, hbd.memRead_le _⟩)
            (by simp [RTerm.eval, hst4, h8]; omega)
        simp only [RTerm.eval, hst4, h8, hxj] at mt1
        refine ⟨t1, bt1, by rw [agt1 (uReg 8) (by decide), h8], by rw [agt1 (uReg 9) (by decide), h9'],
          xt1.mono (by simp [RTerm.steps]) le_rfl le_rfl, fun stN hmN hiN hoN h8N hothN => ?_⟩
        refine ⟨hpres.trans (by rw [hmN, mt1]; exact MemPresOutside.memWrite_in (by omega) (by omega)),
          by rw [hmN, mt1, memRead_memWrite_ne _ _ _ _ (by omega), h0m],
          fun k hk => by
            rw [hmN, mt1]
            by_cases hkj : k = j
            · subst hkj; exact memRead_memWrite_self _ _ _
            · rw [memRead_memWrite_ne _ _ _ _ (by omega)]; exact hk_m k (by omega),
          hiN.trans (it1.trans hist), hoN.trans (ot1.trans host), h8N,
          by rw [hothN 9 (by decide), agt1 (uReg 9) (by decide), h9'],
          fun r hr => by rw [hothN r (fun h => by subst h; omega), agt1 (uReg r) r.isLt, hlow r hr]⟩)
  obtain ⟨hpres2, h0m2, hkm2, hi2, ho2, _, _, hlow2⟩ := hinv2
  have hs2_4 : s2.regs (uReg rOutB) = outBase := by rw [hlow2 rOutB (by decide), h4]
  have hs2_x8 : memRead s2.mem 8 = xs.getD 8 0 := by
    rw [hpres2 8 (Or.inl (by omega))]; simpa only [Nat.zero_add] using hmem.getD (by omega : 8 < xs.length)
  obtain ⟨s3, hb3, hm3, hi3, ho3, ag3, hx3⟩ :=
    rStore_execV (addr := .add (.reg rOutB) (.const 8)) (val := .load (.const 8)) hb2
      (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs2_4, max_le_iff]; and_intros <;> omega)
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hb2.memRead_le _⟩)
      (by simp [RTerm.eval, hs2_4]; omega)
  simp only [RTerm.eval, hs2_4, hs2_x8] at hm3
  have hs3_4 : s3.regs (uReg rOutB) = outBase := by rw [ag3 (uReg rOutB) (by decide), hs2_4]
  obtain ⟨s4, hb4, hm4, hi4, ho4, hr4, hag4, hx4⟩ :=
    rAssign_execV (dst := rOutP) (e := .add (.reg rOutB) (.const 11)) hb3 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs3_4, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, hs3_4] at hr4
  obtain ⟨s5, hb5, hm5, hi5, ho5, hr5, hag5, hx5⟩ :=
    rAssign_execV (dst := rNJob) (e := .const 0) hb4 (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
  simp only [RTerm.eval] at hr5
  have hm5_eq : s5.mem = memWrite s2.mem (outBase + 8) (xs.getD 8 0) := by rw [hm5, hm4, hm3]
  refine ⟨s5, hb5,
    hpres2.trans (by rw [hm5_eq]; exact MemPresOutside.memWrite_in (by omega) (by omega)),
    ?_, by rw [hag5 rOutP (by decide), hr4], hr5,
    hi5.trans (hi4.trans (hi3.trans hi2)), ho5.trans (ho4.trans (ho3.trans ho2)),
    fun r hr h5' h6' => by rw [hag5 r h6', hag4 r h5', ag3 (uReg r) r.isLt, hlow2 r hr],
    (hx1.seq (hx2.seq (hx3.seq (hx4.seq hx5)))).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
  intro j hj
  rw [hm5_eq]
  have hj9 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by simp at hj; omega
  rcases hj9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Nat.add_zero, List.getElem_cons_zero]
    rw [memRead_memWrite_ne _ _ _ _ (by omega), h0m2]
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [memRead_memWrite_ne _ _ _ _ (by omega)]; exact hkm2 0 (by omega)
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [memRead_memWrite_ne _ _ _ _ (by omega)]; exact hkm2 1 (by omega)
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [memRead_memWrite_ne _ _ _ _ (by omega)]; exact hkm2 2 (by omega)
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [memRead_memWrite_ne _ _ _ _ (by omega)]; exact hkm2 3 (by omega)
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [memRead_memWrite_ne _ _ _ _ (by omega)]; exact hkm2 4 (by omega)
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [memRead_memWrite_ne _ _ _ _ (by omega)]; exact hkm2 5 (by omega)
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [memRead_memWrite_ne _ _ _ _ (by omega)]; exact hkm2 6 (by omega)
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [memRead_memWrite_self]

/-- Emit one pair job `{ tag := r8, aux := r9, p := 2, segs := pairSegs r10 r11 r12 r13 }`.
    Clobbers ONLY `rOutP, rNJob, r14, r15, r16`! -/
private def progEmitOnePairJob : RAMProg 32 :=
  rSeq [
    rAssign 14 (.add (.add (.const 1) (.sub (.reg 11) (.const 1))) (.sub (.reg 12) (.const 1))),
    rWrite4 rOutP (.reg 8) (.reg 9) (.const 2) (.reg 14),
    rWrite4 rOutP (.const 0) (.const 0) (.const 1) (.reg 10),
    rFor 15 16 (.sub (.reg 11) (.const 1)) (rWrite4 rOutP (.const 1) (.const 0) (.const 0) (.reg 13)),
    rFor 15 16 (.sub (.reg 12) (.const 1)) (rWrite4 rOutP (.const 1) (.const 1) (.const 0) (.reg 13)),
    rAssign rNJob (.add (.reg rNJob) (.const 1))
  ]

private lemma progEmitOnePairJob_execV
    {ptr nJobs tag aux m d1 d2 halfLen V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h5 : s.regs (uReg rOutP) = ptr) (h6 : s.regs (uReg rNJob) = nJobs)
    (h8 : s.regs (uReg 8) = tag) (h9 : s.regs (uReg 9) = aux)
    (h10 : s.regs (uReg 10) = m) (h11 : s.regs (uReg 11) = d1)
    (h12 : s.regs (uReg 12) = d2) (h13 : s.regs (uReg 13) = halfLen)
    (hd1 : 1 ≤ d1 ∧ d1 ≤ 3) (hd2 : 1 ≤ d2 ∧ d2 ≤ 3)
    (hV : ptr + 24 ≤ V ∧ nJobs + 1 ≤ V) (hM : ptr + 24 ≤ M) :
    let job : DWJob := { tag, aux, p := 2, segs := pairSegs m d1 d2 halfLen }
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      SliceAt s'.mem ptr (encodeJob job) ∧
      MemPresOutside s.mem s'.mem ptr (ptr + (encodeJob job).length) ∧
      s'.regs (uReg rOutP) = ptr + (encodeJob job).length ∧
      s'.regs (uReg rNJob) = nJobs + 1 ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r ≠ rOutP → r ≠ rNJob → r ≠ 14 → r ≠ 15 → r ≠ 16 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV progEmitOnePairJob s s' 200 V M := by
  intro job
  have hsegs_len : (pairSegs m d1 d2 halfLen).length = 1 + (d1 - 1) + (d2 - 1) := by
    unfold pairSegs; simp [List.length_replicate]; omega
  have henc_len : (encodeJob job).length = 4 + 4 * (1 + (d1 - 1) + (d2 - 1)) := by
    rw [encodeJob_length]; dsimp only [job]; rw [hsegs_len]
  have henc_le24 : (encodeJob job).length ≤ 24 := by omega
  have henc_eq : encodeJob job =
      [tag, aux, 2, 1 + (d1 - 1) + (d2 - 1)] ++ [0, 0, 1, m] ++
      ((List.replicate (d1 - 1) (WireSeg.half 0 halfLen)).flatMap encodeWireSeg) ++
      ((List.replicate (d2 - 1) (WireSeg.half 1 halfLen)).flatMap encodeWireSeg) := by
    unfold encodeJob; dsimp only [job]; rw [hsegs_len]
    unfold pairSegs
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      encodeWireSeg, List.append_assoc]
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr14, hag1, hx1⟩ :=
    rAssign_execV (dst := 14) (e := .add (.add (.const 1) (.sub (.reg 11) (.const 1))) (.sub (.reg 12) (.const 1))) hs
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, h11, h12, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, h11, h12] at hr14
  have hs1_5 : s1.regs (uReg rOutP) = ptr := by rw [hag1 rOutP (by decide), h5]
  have hs1_8 : s1.regs (uReg 8) = tag := by rw [hag1 8 (by decide), h8]
  have hs1_9 : s1.regs (uReg 9) = aux := by rw [hag1 9 (by decide), h9]
  obtain ⟨s2, hb2, hsl2, hpr2, hi2, ho2, hs2_5, hag2, hx2⟩ :=
    rWrite4_execV (rPtr := rOutP) (e0 := .reg 8) (e1 := .reg 9) (e2 := .const 2) (e3 := .reg 14)
      hb1 hs1_5 (by omega) (by omega) trivial trivial trivial
      (by simp [RTerm.depth]) (by simp [RTerm.depth]) (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]; exact hb1.1 _) (by simp [RTerm.maxVal]; exact hb1.1 _)
      (by simp [RTerm.maxVal]; omega) (by simp [RTerm.maxVal]; exact hb1.1 _)
  simp only [RTerm.eval, hs1_8, hs1_9, hr14] at hsl2
  have hs2_10 : s2.regs (uReg 10) = m := by rw [hag2 10 (by decide), hag1 10 (by decide), h10]
  obtain ⟨s3, hb3, hsl3, hpr3, hi3, ho3, hs3_5, hag3, hx3⟩ :=
    rWrite4_execV (rPtr := rOutP) (e0 := .const 0) (e1 := .const 0) (e2 := .const 1) (e3 := .reg 10)
      hb2 hs2_5 (by omega) (by omega) trivial trivial trivial
      (by simp [RTerm.depth]) (by simp [RTerm.depth]) (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]) (by simp [RTerm.maxVal]) (by simp [RTerm.maxVal]; omega)
      (by simp [RTerm.maxVal]; exact hb2.1 _)
  simp only [RTerm.eval, hs2_10] at hsl3
  have hs3_pres : ∀ r : UReg, r ≠ rOutP → r ≠ 14 → s3.regs (uReg r) = s.regs (uReg r) := fun r hr1 hr2 => by
    rw [hag3 r hr1, hag2 r hr1, hag1 r hr2]
  have hrep_loop : ∀ (cIdx cnt startPtr : ℕ) (rLim : RTerm) (st0 : RAMState 32),
      cIdx ≤ 1 → cnt ≤ 2 → ValBounded st0 V M →
      st0.regs (uReg rOutP) = startPtr → st0.regs (uReg 13) = halfLen →
      startPtr + 4 * cnt ≤ ptr + 24 →
      rLim.depth ≤ 7 → rLim.maxVal st0.regs st0.mem ≤ V → rLim.eval st0.regs st0.mem = cnt →
      ∃ st' : RAMState 32, ValBounded st' V M ∧
        SliceAt st'.mem startPtr ((List.replicate cnt (WireSeg.half cIdx halfLen)).flatMap encodeWireSeg) ∧
        MemPresOutside st0.mem st'.mem startPtr (startPtr + 4 * cnt) ∧
        st'.regs (uReg rOutP) = startPtr + 4 * cnt ∧
        st'.inp = st0.inp ∧ st'.out = st0.out ∧
        (∀ r : UReg, r ≠ rOutP → r ≠ 15 → r ≠ 16 → st'.regs (uReg r) = st0.regs (uReg r)) ∧
        ExecV (rFor 15 16 rLim (rWrite4 rOutP (.const 1) (.const cIdx) (.const 0) (.reg 13)))
          st0 st' (rLim.steps + cnt * 28 + 4) V M := by
    intro cIdx cnt startPtr rLim st0 hcIdx hcnt hst0 hst0_5 hst0_13 hbd_ptr hdLim hmvLim hevLim
    let inv : ℕ → RAMState 32 → Prop := fun j st =>
      SliceAt st.mem startPtr ((List.replicate j (WireSeg.half cIdx halfLen)).flatMap encodeWireSeg) ∧
      MemPresOutside st0.mem st.mem startPtr (startPtr + 4 * cnt) ∧
      st.regs (uReg rOutP) = startPtr + 4 * j ∧
      st.regs (uReg 15) = j ∧ st.regs (uReg 16) = cnt ∧
      st.inp = st0.inp ∧ st.out = st0.out ∧
      (∀ r : UReg, r ≠ rOutP → r ≠ 15 → r ≠ 16 → st.regs (uReg r) = st0.regs (uReg r))
    obtain ⟨st', hbt', hinv', hxt'⟩ :=
      rFor_execV (i := 15) (limReg := 16) (lim := rLim) (K := 24) (N := cnt)
        (by decide) hst0 (by omega) hdLim hmvLim hevLim (inv := inv)
        (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
          ⟨by simp [SliceAt.nil], by rw [hm0]; exact MemPresOutside.refl _ _ _,
           by rw [hoth0 rOutP (by decide) (by decide), hst0_5]; omega,
           hi_0, hlim0, hi0, ho0, fun r h1' h2' h3' => hoth0 r h2' h3'⟩)
        (fun j st hj hbd hinv => by
          obtain ⟨hsl, hpres, hst5, h15, h16, hist, host, hoth⟩ := hinv
          refine ⟨h15, h16, ?_⟩
          have hst13 : st.regs (uReg 13) = halfLen := by rw [hoth 13 (by decide) (by decide) (by decide), hst0_13]
          obtain ⟨t1, bt1, tsl1, tpr1, ti1, to1, t5_1, tg1, tx1⟩ :=
            rWrite4_execV (rPtr := rOutP) (e0 := .const 1) (e1 := .const cIdx) (e2 := .const 0) (e3 := .reg 13)
              hbd hst5 (by omega) (by omega) trivial trivial trivial
              (by simp [RTerm.depth]) (by simp [RTerm.depth]) (by simp [RTerm.depth]) (by simp [RTerm.depth])
              (by simp [RTerm.maxVal]; omega) (by simp [RTerm.maxVal]; omega)
              (by simp [RTerm.maxVal]) (by simp [RTerm.maxVal]; exact hbd.1 _)
          simp only [RTerm.eval, hst13] at tsl1
          refine ⟨t1, bt1, by rw [tg1 15 (by decide), h15], by rw [tg1 16 (by decide), h16],
            tx1.mono (by simp [RTerm.steps]) le_rfl le_rfl, fun stN hmN hiN hoN h15N hothN => ?_⟩
          have hlen_rep : ((List.replicate j (WireSeg.half cIdx halfLen)).flatMap encodeWireSeg).length = 4 * j := by
            rw [flatMap_encodeWireSeg_length, List.length_replicate]
          have hrep_succ : (List.replicate (j + 1) (WireSeg.half cIdx halfLen)).flatMap encodeWireSeg =
              (List.replicate j (WireSeg.half cIdx halfLen)).flatMap encodeWireSeg ++ [1, cIdx, 0, halfLen] := by
            rw [List.replicate_succ', List.flatMap_append]; rfl
          refine ⟨?_,
            hpres.trans (by rw [hmN]; exact tpr1.mono (by omega) (by omega)),
            by rw [hothN rOutP (by decide), t5_1]; omega,
            h15N, by rw [hothN 16 (by decide), tg1 16 (by decide), h16],
            hiN.trans (ti1.trans hist), hoN.trans (to1.trans host),
            fun r h1' h2' h3' => by rw [hothN r h2', tg1 r h1', hoth r h1' h2' h3']⟩
          rw [hmN, hrep_succ]
          refine (hsl.of_presOutside tpr1 (Or.inl (by rw [hlen_rep]))).append ?_
          rw [hlen_rep]; exact tsl1)
    obtain ⟨hsl, hpres, h5', _, _, hi', ho', hoth'⟩ := hinv'
    exact ⟨st', hbt', hsl, hpres, h5', hi', ho', hoth', hxt'⟩
  have hs3_11 : s3.regs (uReg 11) = d1 := by rw [hs3_pres 11 (by decide) (by decide), h11]
  have hs3_13 : s3.regs (uReg 13) = halfLen := by rw [hs3_pres 13 (by decide) (by decide), h13]
  obtain ⟨s4, hb4, hsl4, hpr4, hs4_5, hi4, ho4, hag4, hx4⟩ :=
    hrep_loop 0 (d1 - 1) (ptr + 4 + 4) (.sub (.reg 11) (.const 1)) s3
      (by omega) (by omega) hb3 hs3_5 hs3_13 (by omega) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs3_11, max_le_iff]; and_intros <;> omega)
      (by simp [RTerm.eval, hs3_11])
  have hs4_12 : s4.regs (uReg 12) = d2 := by
    rw [hag4 12 (by decide) (by decide) (by decide), hs3_pres 12 (by decide) (by decide), h12]
  have hs4_13 : s4.regs (uReg 13) = halfLen := by
    rw [hag4 13 (by decide) (by decide) (by decide), hs3_13]
  obtain ⟨s5, hb5, hsl5, hpr5, hs5_5, hi5, ho5, hag5, hx5⟩ :=
    hrep_loop 1 (d2 - 1) (ptr + 4 + 4 + 4 * (d1 - 1)) (.sub (.reg 12) (.const 1)) s4
      (by omega) (by omega) hb4 hs4_5 hs4_13 (by omega) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs4_12, max_le_iff]; and_intros <;> omega)
      (by simp [RTerm.eval, hs4_12])
  have hs5_6 : s5.regs (uReg rNJob) = nJobs := by
    rw [hag5 rNJob (by decide) (by decide) (by decide), hag4 rNJob (by decide) (by decide) (by decide),
      hs3_pres rNJob (by decide) (by decide), h6]
  obtain ⟨s6, hb6, hm6, hi6, ho6, hr6, hag6, hx6⟩ :=
    rAssign_execV (dst := rNJob) (e := .add (.reg rNJob) (.const 1)) hb5 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs5_6, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, hs5_6] at hr6
  have hptr_end : ptr + 4 + 4 + 4 * (d1 - 1) + 4 * (d2 - 1) = ptr + (encodeJob job).length := by omega
  have hlen_r1 : ((List.replicate (d1 - 1) (WireSeg.half 0 halfLen)).flatMap encodeWireSeg).length = 4 * (d1 - 1) := by
    rw [flatMap_encodeWireSeg_length, List.length_replicate]
  refine ⟨s6, hb6, ?_, ?_, by rw [hag6 rOutP (by decide), hs5_5, hptr_end], hr6,
    hi6.trans (hi5.trans (hi4.trans (hi3.trans (hi2.trans hi1)))),
    ho6.trans (ho5.trans (ho4.trans (ho3.trans (ho2.trans ho1)))),
    fun r hr5 hr6' hr14 hr15 hr16 => by
      rw [hag6 r hr6', hag5 r hr5 hr15 hr16, hag4 r hr5 hr15 hr16, hs3_pres r hr5 hr14],
    (hx1.seq (hx2.seq (hx3.seq (hx4.seq (hx5.seq hx6))))).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩
  · rw [hm6, henc_eq]
    have hpr_35 : MemPresOutside s3.mem s5.mem (ptr + 4 + 4) (ptr + 4 + 4 + 4 * (d1 - 1) + 4 * (d2 - 1)) :=
      (hpr4.mono le_rfl (by omega)).trans (hpr5.mono (by omega) le_rfl)
    have hpr_25 : MemPresOutside s2.mem s5.mem (ptr + 4) (ptr + 4 + 4 + 4 * (d1 - 1) + 4 * (d2 - 1)) :=
      (hpr3.mono le_rfl (by omega)).trans (hpr_35.mono (by omega) le_rfl)
    have hs2' : SliceAt s5.mem ptr [tag, aux, 2, 1 + (d1 - 1) + (d2 - 1)] :=
      hsl2.of_presOutside hpr_25 (Or.inl (by simp))
    have hs3' : SliceAt s5.mem (ptr + 4) [0, 0, 1, m] :=
      hsl3.of_presOutside hpr_35 (Or.inl (by simp))
    have hs4' : SliceAt s5.mem (ptr + 4 + 4) ((List.replicate (d1 - 1) (WireSeg.half 0 halfLen)).flatMap encodeWireSeg) :=
      hsl4.of_presOutside hpr5 (Or.inl (by rw [hlen_r1]))
    have h12 : SliceAt s5.mem ptr ([tag, aux, 2, 1 + (d1 - 1) + (d2 - 1)] ++ [0, 0, 1, m]) :=
      hs2'.append (by simpa using hs3')
    have h123 : SliceAt s5.mem ptr ([tag, aux, 2, 1 + (d1 - 1) + (d2 - 1)] ++ [0, 0, 1, m] ++
        (List.replicate (d1 - 1) (WireSeg.half 0 halfLen)).flatMap encodeWireSeg) :=
      h12.append (by simpa [Nat.add_assoc] using hs4')
    refine h123.append ?_
    have hlen123 : ([tag, aux, 2, 1 + (d1 - 1) + (d2 - 1)] ++ [0, 0, 1, m] ++
        (List.replicate (d1 - 1) (WireSeg.half 0 halfLen)).flatMap encodeWireSeg).length =
        4 + 4 + 4 * (d1 - 1) := by simp [hlen_r1]; omega
    rw [hlen123, show ptr + (4 + 4 + 4 * (d1 - 1)) = ptr + 4 + 4 + 4 * (d1 - 1) by omega]
    exact hsl5
  · rw [hm6, ← hm1]
    exact (((hpr2.mono le_rfl (by omega)).trans (hpr3.mono (by omega) (by omega))).trans
      (hpr4.mono (by omega) (by omega))).trans (hpr5.mono (by omega) (by omega))

private def progEmitPathPairJobs : RAMProg 32 :=
  rSeq [
    rAssign 13 (.div (.add (.mul (.const 8) (.load (.const 2))) (.const 2)) (.const 2)),
    rAssign 10 (.add (.mul (.const 8) (.load (.const 2))) (.const 3)),
    rAssign 8 (.const 0),
    rFor 17 18 (.const 3) (rSeq [
      rAssign 11 (.add (.reg 17) (.const 1)),
      rFor 19 20 (.const 3) (rSeq [
        rAssign 12 (.add (.reg 19) (.const 1)),
        rAssign 9 (.load (.add (.add (.reg rWork) (.const dwOffCnt)) (.add (.mul (.const 3) (.reg 17)) (.reg 19)))),
        progEmitOnePairJob
      ])
    ])
  ]

private def progEmitLinkContactJobs : RAMProg 32 :=
  rSeq [
    rAssign 8 (.const 1),
    rAssign 9 (.const 0),
    rAssign 10 (.add (.add (.mul (.const 8) (.load (.const 2))) (.const 2)) (.mul (.const 2) (.load (.const 3)))),
    rAssign 11 (.const 2),
    rAssign 12 (.const 2),
    progEmitOnePairJob,
    rAssign 8 (.const 2),
    rAssign 10 (.add (.add (.mul (.const 8) (.load (.const 2))) (.const 2)) (.mul (.const 3) (.load (.const 3)))),
    rAssign 11 (.const 3),
    rAssign 12 (.const 3),
    progEmitOnePairJob
  ]

private def progEmitPairJobs : RAMProg 32 :=
  rSeq [progEmitPathPairJobs, progEmitLinkContactJobs]

private lemma progEmitPathPairJobs_execV
    {baseWork ptr t V M : ℕ} {edges : List (ℕ × ℕ × ℕ)} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork) (h5 : s.regs (uReg rOutP) = ptr) (h6 : s.regs (uReg rNJob) = 0)
    (hm2 : memRead s.mem 2 = t)
    (hcnt : ∀ d1 d2, 1 ≤ d1 → d1 ≤ 3 → 1 ≤ d2 → d2 ≤ 3 →
      memRead s.mem (baseWork + dwOffCnt + 3 * (d1 - 1) + (d2 - 1)) = pathDegCount edges d1 d2)
    (hdisj : baseWork + dwOffCnt + 9 ≤ ptr)
    (hV : ptr + 260 + (8 * t + 2) ≤ V) (hM : ptr + 260 ≤ M) :
    let Lw := 8 * t + 2
    let pathJobs := ([1, 2, 3] : List ℕ).flatMap fun d1 =>
      ([1, 2, 3] : List ℕ).map fun d2 =>
        ({ tag := 0, aux := pathDegCount edges d1 d2, p := 2, segs := pairSegs (Lw + 1) d1 d2 (Lw / 2) } : DWJob)
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      SliceAt s'.mem ptr (encodeJobs pathJobs) ∧
      MemPresOutside s.mem s'.mem ptr (ptr + (encodeJobs pathJobs).length) ∧
      (encodeJobs pathJobs).length ≤ 216 ∧
      s'.regs (uReg rOutP) = ptr + (encodeJobs pathJobs).length ∧
      s'.regs (uReg rNJob) = 9 ∧
      s'.regs (uReg 13) = Lw / 2 ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 8 → r ≠ rOutP → r ≠ rNJob → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV progEmitPathPairJobs s s' 2200 V M := by
  intro Lw pathJobs
  let pathOf : ℕ → ℕ → DWJob := fun i1 i2 =>
    { tag := 0, aux := pathDegCount edges (i1 + 1) (i2 + 1), p := 2,
      segs := pairSegs (Lw + 1) (i1 + 1) (i2 + 1) (Lw / 2) }
  let rowJobs : ℕ → List DWJob := fun i1 => (List.range 3).map (pathOf i1)
  have hpath_eq : pathJobs = (List.range 3).flatMap rowJobs := by
    dsimp only [pathJobs, rowJobs, pathOf]; simp [List.range_succ]
  have hjob_le24 : ∀ i1 i2, i1 < 3 → i2 < 3 → (encodeJob (pathOf i1 i2)).length ≤ 24 := fun i1 i2 h1 h2 => by
    rw [encodeJob_length]; dsimp only [pathOf]; unfold pairSegs; simp [List.length_replicate]; omega
  have hrow_le72 : ∀ i1 < 3, (encodeJobs (rowJobs i1)).length ≤ 72 := fun i1 h1 => by
    unfold encodeJobs rowJobs
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
      List.map_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append]
    have a0 := hjob_le24 i1 0 h1 (by omega)
    have a1 := hjob_le24 i1 1 h1 (by omega)
    have a2 := hjob_le24 i1 2 h1 (by omega)
    omega
  have hpath_le : ∀ k ≤ 3, (encodeJobs ((List.range k).flatMap rowJobs)).length ≤ 72 * k := by
    intro k hk; induction k with
    | zero => simp [encodeJobs]
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      unfold encodeJobs; rw [List.flatMap_append, List.length_append]
      have h1 := ih (by omega); have h2 := hrow_le72 k (by omega); unfold encodeJobs at h1 h2; omega
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr13, hag1, hx1⟩ :=
    rAssign_execV (dst := 13) (e := .div (.add (.mul (.const 8) (.load (.const 2))) (.const 2)) (.const 2)) hs
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hm2, max_le_iff]; and_intros <;> omega)
  have hs1_13 : s1.regs (uReg 13) = Lw / 2 := by rw [hr13]; simp only [RTerm.eval, hm2, Lw]
  obtain ⟨s2, hb2, hm2', hi2, ho2, hr10, hag2, hx2⟩ :=
    rAssign_execV (dst := 10) (e := .add (.mul (.const 8) (.load (.const 2))) (.const 3)) hb1
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hm1, hm2, max_le_iff]; and_intros <;> omega)
  have hs2_10 : s2.regs (uReg 10) = Lw + 1 := by rw [hr10]; simp only [RTerm.eval, hm1, hm2, Lw]
  obtain ⟨s3, hb3, hm3', hi3, ho3, hr8, hag3, hx3⟩ :=
    rAssign_execV (dst := 8) (e := .const 0) hb2 (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
  simp only [RTerm.eval] at hr8
  have hs3_m : s3.mem = s.mem := hm3'.trans (hm2'.trans hm1)
  have hs3_13 : s3.regs (uReg 13) = Lw / 2 := by rw [hag3 13 (by decide), hag2 13 (by decide), hs1_13]
  have hs3_10 : s3.regs (uReg 10) = Lw + 1 := by rw [hag3 10 (by decide), hs2_10]
  have hs3_low : ∀ r : UReg, r.val < 8 → s3.regs (uReg r) = s.regs (uReg r) := fun r hr => by
    rw [hag3 r (fun h => by subst h; omega), hag2 r (fun h => by subst h; omega), hag1 r (fun h => by subst h; omega)]
  let invOut : ℕ → RAMState 32 → Prop := fun i1 st =>
    let em := (List.range i1).flatMap rowJobs
    SliceAt st.mem ptr (encodeJobs em) ∧
    MemPresOutside s.mem st.mem ptr (ptr + (encodeJobs em).length) ∧
    st.regs (uReg rOutP) = ptr + (encodeJobs em).length ∧
    st.regs (uReg rNJob) = em.length ∧
    st.regs (uReg 8) = 0 ∧ st.regs (uReg 10) = Lw + 1 ∧ st.regs (uReg 13) = Lw / 2 ∧
    st.regs (uReg 17) = i1 ∧ st.regs (uReg 18) = 3 ∧
    st.inp = s.inp ∧ st.out = s.out ∧
    (∀ r : UReg, r.val < 8 → r ≠ rOutP → r ≠ rNJob → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s4, hb4, hinv4, hx4⟩ :=
    rFor_execV (i := 17) (limReg := 18) (lim := .const 3) (K := 680) (N := 3)
      (by decide) hb3 (by omega) (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
      (by simp [RTerm.eval]) (inv := invOut)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨by simp [encodeJobs, SliceAt.nil], by rw [hm0, hs3_m]; exact MemPresOutside.refl _ _ _,
         by rw [hoth0 rOutP (by decide) (by decide), hs3_low rOutP (by decide), h5]; simp [encodeJobs],
         by rw [hoth0 rNJob (by decide) (by decide), hs3_low rNJob (by decide), h6]; simp,
         by rw [hoth0 8 (by decide) (by decide), hr8],
         by rw [hoth0 10 (by decide) (by decide), hs3_10],
         by rw [hoth0 13 (by decide) (by decide), hs3_13], hi_0, hlim0,
         hi0.trans (hi3.trans (hi2.trans hi1)), ho0.trans (ho3.trans (ho2.trans ho1)),
         fun r hr h5' h6' => by
           rw [hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega), hs3_low r hr]⟩)
      (fun i1 st hi1_lt hbd hinv => by
        obtain ⟨hslO, hprO, h5O, h6O, h8O, h10O, h13O, h17O, h18O, hiO, hoO, hlowO⟩ := hinv
        refine ⟨h17O, h18O, ?_⟩
        set emO := (List.range i1).flatMap rowJobs
        have hemO_le : (encodeJobs emO).length ≤ 72 * i1 := hpath_le i1 (by omega)
        have hemO_cnt : emO.length = 3 * i1 := by
          dsimp only [emO, rowJobs]; rw [List.length_flatMap]
          have : ∀ k, ((List.range k).map fun i => ((List.range 3).map (pathOf i)).length).sum = 3 * k := by
            intro k; simp only [List.length_map, List.length_range]
            induction k with
            | zero => simp
            | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp; omega
          exact this i1
        obtain ⟨u1, bu1, mu1, iu1, ou1, ru11, gu1, xu1⟩ :=
          rAssign_execV (dst := 11) (e := .add (.reg 17) (.const 1)) hbd (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, h17O, max_le_iff]; and_intros <;> omega)
        simp only [RTerm.eval, h17O] at ru11
        let invIn : ℕ → RAMState 32 → Prop := fun i2 z =>
          let em := emO ++ (List.range i2).map (pathOf i1)
          SliceAt z.mem ptr (encodeJobs em) ∧
          MemPresOutside s.mem z.mem ptr (ptr + (encodeJobs em).length) ∧
          z.regs (uReg rOutP) = ptr + (encodeJobs em).length ∧
          z.regs (uReg rNJob) = em.length ∧
          z.regs (uReg 8) = 0 ∧ z.regs (uReg 10) = Lw + 1 ∧ z.regs (uReg 11) = i1 + 1 ∧
          z.regs (uReg 13) = Lw / 2 ∧ z.regs (uReg 17) = i1 ∧ z.regs (uReg 18) = 3 ∧
          z.regs (uReg 19) = i2 ∧ z.regs (uReg 20) = 3 ∧
          z.inp = s.inp ∧ z.out = s.out ∧
          (∀ r : UReg, r.val < 8 → r ≠ rOutP → r ≠ rNJob → z.regs (uReg r) = s.regs (uReg r))
        obtain ⟨u2, bu2, hinvIn, xu2⟩ :=
          rFor_execV (i := 19) (limReg := 20) (lim := .const 3) (K := 215) (N := 3)
            (by decide) bu1 (by omega) (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
            (by simp [RTerm.eval]) (inv := invIn)
            (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
              ⟨by simpa [hm0, mu1] using hslO, by simpa [hm0, mu1] using hprO,
               by rw [hoth0 rOutP (by decide) (by decide), gu1 rOutP (by decide), h5O]; simp,
               by rw [hoth0 rNJob (by decide) (by decide), gu1 rNJob (by decide), h6O]; simp,
               by rw [hoth0 8 (by decide) (by decide), gu1 8 (by decide), h8O],
               by rw [hoth0 10 (by decide) (by decide), gu1 10 (by decide), h10O],
               by rw [hoth0 11 (by decide) (by decide), ru11],
               by rw [hoth0 13 (by decide) (by decide), gu1 13 (by decide), h13O],
               by rw [hoth0 17 (by decide) (by decide), gu1 17 (by decide), h17O],
               by rw [hoth0 18 (by decide) (by decide), gu1 18 (by decide), h18O],
               hi_0, hlim0, hi0.trans (iu1.trans hiO), ho0.trans (ou1.trans hoO),
               fun r hr h5' h6' => by
                 rw [hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega),
                     gu1 r (fun h => by subst h; omega), hlowO r hr h5' h6']⟩)
            (fun i2 z hi2_lt hbdz hinvz => by
              obtain ⟨hslZ, hprZ, h5Z, h6Z, h8Z, h10Z, h11Z, h13Z, h17Z, h18Z, h19Z, h20Z, hiZ, hoZ, hlowZ⟩ := hinvz
              refine ⟨h19Z, h20Z, ?_⟩
              set emZ := emO ++ (List.range i2).map (pathOf i1)
              have hemZ_le : (encodeJobs emZ).length ≤ 72 * i1 + 24 * i2 := by
                dsimp only [emZ]; unfold encodeJobs; rw [List.flatMap_append, List.length_append]
                have hsub : (((List.range i2).map (pathOf i1)).flatMap encodeJob).length ≤ 24 * i2 := by
                  have hle : ∀ k ≤ 3, (((List.range k).map (pathOf i1)).flatMap encodeJob).length ≤ 24 * k := by
                    intro k hk; induction k with
                    | zero => simp
                    | succ k ih =>
                      rw [List.range_succ, List.map_append, List.flatMap_append, List.length_append]
                      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                      have h1 := ih (by omega); have h2 := hjob_le24 i1 k hi1_lt (by omega); omega
                  exact hle i2 (by omega)
                unfold encodeJobs at hemO_le; omega
              have hemZ_cnt : emZ.length = 3 * i1 + i2 := by dsimp [emZ]; simp [hemO_cnt]
              obtain ⟨c1, bc1, mc1, ic1, oc1, rc12, gc1, xc1⟩ :=
                rAssign_execV (dst := 12) (e := .add (.reg 19) (.const 1)) hbdz (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, h19Z, max_le_iff]; and_intros <;> omega)
              simp only [RTerm.eval, h19Z] at rc12
              have hc1_3 : c1.regs (uReg rWork) = baseWork := by rw [gc1 rWork (by decide), hlowZ rWork (by decide) (by decide) (by decide), h3]
              have hc1_17 : c1.regs (uReg 17) = i1 := by rw [gc1 17 (by decide), h17Z]
              have hc1_19 : c1.regs (uReg 19) = i2 := by rw [gc1 19 (by decide), h19Z]
              have hcnt_val : memRead c1.mem (baseWork + dwOffCnt + (3 * i1 + i2)) = pathDegCount edges (i1 + 1) (i2 + 1) := by
                rw [mc1, hprZ _ (Or.inl (by omega)), show baseWork + dwOffCnt + (3 * i1 + i2) =
                  baseWork + dwOffCnt + 3 * ((i1 + 1) - 1) + ((i2 + 1) - 1) by omega]
                exact hcnt (i1 + 1) (i2 + 1) (by omega) (by omega) (by omega) (by omega)
              obtain ⟨c2, bc2, mc2, ic2, oc2, rc9, gc2, xc2⟩ :=
                rAssign_execV (dst := 9)
                  (e := .load (.add (.add (.reg rWork) (.const dwOffCnt)) (.add (.mul (.const 3) (.reg 17)) (.reg 19)))) bc1
                  (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, hc1_3, hc1_17, hc1_19, max_le_iff]
                      and_intros <;> first | exact bc1.memRead_le _ | omega)
              have hc2_9 : c2.regs (uReg 9) = pathDegCount edges (i1 + 1) (i2 + 1) := by
                rw [rc9]; simp only [RTerm.eval, hc1_3, hc1_17, hc1_19, hcnt_val]
              have hc2_pres : ∀ r : UReg, r ≠ 9 → r ≠ 12 → c2.regs (uReg r) = z.regs (uReg r) := fun r h1' h2' => by
                rw [gc2 r h1', gc1 r h2']
              obtain ⟨c3, bc3, csl3, cpr3, hc3_5, hc3_6, ic3, oc3, gc3, xc3⟩ :=
                progEmitOnePairJob_execV (d1 := i1 + 1) (d2 := i2 + 1) bc2
                  (by rw [hc2_pres rOutP (by decide) (by decide), h5Z])
                  (by rw [hc2_pres rNJob (by decide) (by decide), h6Z])
                  (by rw [hc2_pres 8 (by decide) (by decide), h8Z]) hc2_9
                  (by rw [hc2_pres 10 (by decide) (by decide), h10Z])
                  (by rw [hc2_pres 11 (by decide) (by decide), h11Z])
                  (by rw [gc2 12 (by decide), rc12])
                  (by rw [hc2_pres 13 (by decide) (by decide), h13Z])
                  (by omega) (by omega) ⟨by omega, by omega⟩ (by omega)
              have hnext_em : emO ++ (List.range (i2 + 1)).map (pathOf i1) = emZ ++ [pathOf i1 i2] := by
                dsimp only [emZ]; rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
              have hnext_enc : encodeJobs (emZ ++ [pathOf i1 i2]) = encodeJobs emZ ++ encodeJob (pathOf i1 i2) := by
                unfold encodeJobs; simp
              have hc3_pres : ∀ r : UReg, r ≠ rOutP → r ≠ rNJob → r ≠ 9 → r ≠ 12 → r ≠ 14 → r ≠ 15 → r ≠ 16 →
                  c3.regs (uReg r) = z.regs (uReg r) := fun r a b c d e f g => by
                rw [gc3 r a b e f g, hc2_pres r c d]
              refine ⟨c3, bc3, by rw [hc3_pres 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h19Z],
                by rw [hc3_pres 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h20Z],
                (xc1.seq (xc2.seq xc3)).mono (by simp [RTerm.steps]) le_rfl le_rfl,
                fun stN hmN hiN hoN h19N hothN => ?_⟩
              refine ⟨?_, ?_, ?_, ?_,
                by rw [hothN 8 (by decide), hc3_pres 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h8Z],
                by rw [hothN 10 (by decide), hc3_pres 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h10Z],
                by rw [hothN 11 (by decide), hc3_pres 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h11Z],
                by rw [hothN 13 (by decide), hc3_pres 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h13Z],
                by rw [hothN 17 (by decide), hc3_pres 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h17Z],
                by rw [hothN 18 (by decide), hc3_pres 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h18Z],
                h19N, by rw [hothN 20 (by decide), hc3_pres 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h20Z],
                hiN.trans (ic3.trans (ic2.trans (ic1.trans hiZ))),
                hoN.trans (oc3.trans (oc2.trans (oc1.trans hoZ))),
                fun r hr h5' h6' => by
                  rw [hothN r (fun h => by subst h; omega),
                    hc3_pres r h5' h6' (fun h => by subst h; omega) (fun h => by subst h; omega)
                      (fun h => by subst h; omega) (fun h => by subst h; omega) (fun h => by subst h; omega),
                    hlowZ r hr h5' h6']⟩
              · rw [hmN, hnext_em, hnext_enc]
                have hpr_zc3 : MemPresOutside z.mem c3.mem (ptr + (encodeJobs emZ).length)
                    (ptr + (encodeJobs emZ).length + (encodeJob (pathOf i1 i2)).length) := by
                  rw [← mc1, ← mc2]; exact cpr3
                exact (hslZ.of_presOutside hpr_zc3 (Or.inl le_rfl)).append csl3
              · rw [hmN, hnext_em, hnext_enc, List.length_append]
                have hpr_zc3 : MemPresOutside z.mem c3.mem (ptr + (encodeJobs emZ).length)
                    (ptr + (encodeJobs emZ).length + (encodeJob (pathOf i1 i2)).length) := by
                  rw [← mc1, ← mc2]; exact cpr3
                exact (hprZ.mono le_rfl (by omega)).trans (hpr_zc3.mono (by omega) (by omega))
              · rw [hothN rOutP (by decide), hc3_5, hnext_em, hnext_enc, List.length_append]; dsimp [pathOf]; omega
              · rw [hothN rNJob (by decide), hc3_6, hnext_em]; simp)
        obtain ⟨hslI, hprI, h5I, h6I, h8I, h10I, _, h13I, h17I, h18I, _, _, hiI, hoI, hlowI⟩ := hinvIn
        have hnextO : (List.range (i1 + 1)).flatMap rowJobs = emO ++ rowJobs i1 := by
          dsimp only [emO]; rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine ⟨u2, bu2, h17I, h18I, (xu1.seq xu2).mono (by simp [RTerm.steps]) le_rfl le_rfl,
          fun stN hmN hiN hoN h17N hothN => ?_⟩
        dsimp only [invOut]; rw [hnextO]
        exact ⟨by rw [hmN]; exact hslI, by rw [hmN]; exact hprI,
          by rw [hothN rOutP (by decide), h5I], by rw [hothN rNJob (by decide), h6I],
          by rw [hothN 8 (by decide), h8I], by rw [hothN 10 (by decide), h10I],
          by rw [hothN 13 (by decide), h13I], h17N, by rw [hothN 18 (by decide), h18I],
          hiN.trans hiI, hoN.trans hoI,
          fun r hr h5' h6' => by rw [hothN r (fun h => by subst h; omega), hlowI r hr h5' h6']⟩)
  obtain ⟨hsl4, hpr4, h5_4, h6_4, _, _, h13_4, _, _, hi4, ho4, hlow4⟩ := hinv4
  rw [← hpath_eq] at hsl4 hpr4 h5_4 h6_4
  have hpath_len_le : (encodeJobs pathJobs).length ≤ 216 := by rw [hpath_eq]; have := hpath_le 3 le_rfl; omega
  have hpath_cnt : pathJobs.length = 9 := by rw [hpath_eq]; simp [rowJobs, List.range_succ]
  rw [hpath_cnt] at h6_4
  exact ⟨s4, hb4, hsl4, hpr4, hpath_len_le, h5_4, h6_4, h13_4, hi4, ho4, hlow4,
    (hx1.seq (hx2.seq (hx3.seq hx4))).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩

private lemma progEmitLinkContactJobs_execV
    {ptr nJobs t h V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h5 : s.regs (uReg rOutP) = ptr) (h6 : s.regs (uReg rNJob) = nJobs)
    (h13 : s.regs (uReg 13) = (8 * t + 2) / 2)
    (hm2 : memRead s.mem 2 = t) (hm3 : memRead s.mem 3 = h)
    (hdisj : 4 ≤ ptr) (hV : ptr + 60 + (8 * t + 2) + 3 * h + nJobs ≤ V) (hM : ptr + 60 ≤ M) :
    let Lw := 8 * t + 2
    let lcJobs : List DWJob := [
      { tag := 1, aux := 0, p := 2, segs := pairSegs (Lw + 2 * h) 2 2 (Lw / 2) },
      { tag := 2, aux := 0, p := 2, segs := pairSegs (Lw + 3 * h) 3 3 (Lw / 2) }
    ]
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      SliceAt s'.mem ptr (encodeJobs lcJobs) ∧
      MemPresOutside s.mem s'.mem ptr (ptr + (encodeJobs lcJobs).length) ∧
      s'.regs (uReg rOutP) = ptr + (encodeJobs lcJobs).length ∧
      s'.regs (uReg rNJob) = nJobs + 2 ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 8 → r ≠ rOutP → r ≠ rNJob → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV progEmitLinkContactJobs s s' 460 V M := by
  intro Lw lcJobs
  let linkJob : DWJob := { tag := 1, aux := 0, p := 2, segs := pairSegs (Lw + 2 * h) 2 2 (Lw / 2) }
  let contJob : DWJob := { tag := 2, aux := 0, p := 2, segs := pairSegs (Lw + 3 * h) 3 3 (Lw / 2) }
  obtain ⟨l1, bl1, ml1, il1, ol1, rl1, gl1, xl1⟩ := rAssign_execV (dst := 8) (e := .const 1) hs (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
  obtain ⟨l2, bl2, ml2, il2, ol2, rl2, gl2, xl2⟩ := rAssign_execV (dst := 9) (e := .const 0) bl1 (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
  obtain ⟨l3, bl3, ml3, il3, ol3, rl3, gl3, xl3⟩ :=
    rAssign_execV (dst := 10) (e := .add (.add (.mul (.const 8) (.load (.const 2))) (.const 2)) (.mul (.const 2) (.load (.const 3)))) bl2
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, ml2, ml1, hm2, hm3, max_le_iff]; and_intros <;> omega)
  obtain ⟨l4, bl4, ml4, il4, ol4, rl4, gl4, xl4⟩ := rAssign_execV (dst := 11) (e := .const 2) bl3 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
  obtain ⟨l5, bl5, ml5, il5, ol5, rl5, gl5, xl5⟩ := rAssign_execV (dst := 12) (e := .const 2) bl4 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
  have hl5_m : l5.mem = s.mem := ml5.trans (ml4.trans (ml3.trans (ml2.trans ml1)))
  have hl5_pres : ∀ r : UReg, r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → l5.regs (uReg r) = s.regs (uReg r) :=
    fun r a b c d e => by rw [gl5 r e, gl4 r d, gl3 r c, gl2 r b, gl1 r a]
  have hl5_8 : l5.regs (uReg 8) = 1 := by rw [gl5 8 (by decide), gl4 8 (by decide), gl3 8 (by decide), gl2 8 (by decide), rl1]; rfl
  have hl5_9 : l5.regs (uReg 9) = 0 := by rw [gl5 9 (by decide), gl4 9 (by decide), gl3 9 (by decide), rl2]; rfl
  have hl5_10 : l5.regs (uReg 10) = Lw + 2 * h := by rw [gl5 10 (by decide), gl4 10 (by decide), rl3]; simp only [RTerm.eval, ml2, ml1, hm2, hm3, Lw]
  have hl5_11 : l5.regs (uReg 11) = 2 := by rw [gl5 11 (by decide), rl4]; rfl
  have hl5_12 : l5.regs (uReg 12) = 2 := by rw [rl5]; rfl
  obtain ⟨l6, bl6, lsl6, lpr6, hl6_5, hl6_6, il6, ol6, gl6, xl6⟩ :=
    progEmitOnePairJob_execV (tag := 1) (aux := 0) (m := Lw + 2 * h) (d1 := 2) (d2 := 2) (halfLen := Lw / 2) bl5
      (by rw [hl5_pres rOutP (by decide) (by decide) (by decide) (by decide) (by decide), h5])
      (by rw [hl5_pres rNJob (by decide) (by decide) (by decide) (by decide) (by decide), h6])
      hl5_8 hl5_9 hl5_10 hl5_11 hl5_12
      (by rw [hl5_pres 13 (by decide) (by decide) (by decide) (by decide) (by decide), h13])
      (by omega) (by omega) ⟨by omega, by omega⟩ (by omega)
  have hlink_le : (encodeJob { tag := 1, aux := 0, p := 2, segs := pairSegs (Lw + 2 * h) 2 2 (Lw / 2) }).length ≤ 24 := by
    rw [encodeJob_length]; unfold pairSegs; simp
  have hl6_m2 : memRead l6.mem 2 = t := by rw [lpr6 2 (Or.inl (by omega)), hl5_m, hm2]
  have hl6_m3 : memRead l6.mem 3 = h := by rw [lpr6 3 (Or.inl (by omega)), hl5_m, hm3]
  obtain ⟨c1, bc1, mc1, ic1, oc1, rc1, gc1, xc1⟩ := rAssign_execV (dst := 8) (e := .const 2) bl6 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
  obtain ⟨c2, bc2, mc2, ic2, oc2, rc2, gc2, xc2⟩ :=
    rAssign_execV (dst := 10) (e := .add (.add (.mul (.const 8) (.load (.const 2))) (.const 2)) (.mul (.const 3) (.load (.const 3)))) bc1
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, mc1, hl6_m2, hl6_m3, max_le_iff]; and_intros <;> omega)
  obtain ⟨c3, bc3, mc3, ic3, oc3, rc3, gc3, xc3⟩ := rAssign_execV (dst := 11) (e := .const 3) bc2 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
  obtain ⟨c4, bc4, mc4, ic4, oc4, rc4, gc4, xc4⟩ := rAssign_execV (dst := 12) (e := .const 3) bc3 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
  have hc4_m : c4.mem = l6.mem := mc4.trans (mc3.trans (mc2.trans mc1))
  have hc4_pres : ∀ r : UReg, r ≠ 8 → r ≠ 10 → r ≠ 11 → r ≠ 12 → c4.regs (uReg r) = l6.regs (uReg r) :=
    fun r a b c d => by rw [gc4 r d, gc3 r c, gc2 r b, gc1 r a]
  have hc4_8 : c4.regs (uReg 8) = 2 := by rw [gc4 8 (by decide), gc3 8 (by decide), gc2 8 (by decide), rc1]; rfl
  have hc4_9 : c4.regs (uReg 9) = 0 := by
    rw [hc4_pres 9 (by decide) (by decide) (by decide) (by decide),
      gl6 9 (by decide) (by decide) (by decide) (by decide) (by decide), hl5_9]
  have hc4_10 : c4.regs (uReg 10) = Lw + 3 * h := by rw [gc4 10 (by decide), gc3 10 (by decide), rc2]; simp only [RTerm.eval, mc1, hl6_m2, hl6_m3, Lw]
  have hc4_11 : c4.regs (uReg 11) = 3 := by rw [gc4 11 (by decide), rc3]; rfl
  have hc4_12 : c4.regs (uReg 12) = 3 := by rw [rc4]; rfl
  obtain ⟨c5, bc5, csl5, cpr5, hc5_5, hc5_6, ic5, oc5, gc5, xc5⟩ :=
    progEmitOnePairJob_execV (tag := 2) (aux := 0) (m := Lw + 3 * h) (d1 := 3) (d2 := 3) (halfLen := Lw / 2) bc4
      (by rw [hc4_pres rOutP (by decide) (by decide) (by decide) (by decide), hl6_5])
      (by rw [hc4_pres rNJob (by decide) (by decide) (by decide) (by decide), hl6_6])
      hc4_8 hc4_9 hc4_10 hc4_11 hc4_12
      (by rw [hc4_pres 13 (by decide) (by decide) (by decide) (by decide),
            gl6 13 (by decide) (by decide) (by decide) (by decide) (by decide),
            hl5_pres 13 (by decide) (by decide) (by decide) (by decide) (by decide), h13])
      (by omega) (by omega) ⟨by omega, by omega⟩ (by omega)
  have henc_lc : encodeJobs lcJobs = encodeJob linkJob ++ encodeJob contJob := by
    dsimp [lcJobs, linkJob, contJob]; unfold encodeJobs; simp
  have hpr_s_l6 : MemPresOutside s.mem l6.mem ptr (ptr + (encodeJob linkJob).length) := by rw [← hl5_m]; exact lpr6
  have hpr_l6_c5 : MemPresOutside l6.mem c5.mem (ptr + (encodeJob linkJob).length)
      (ptr + (encodeJob linkJob).length + (encodeJob contJob).length) := by rw [← hc4_m]; exact cpr5
  refine ⟨c5, bc5, ?_, ?_, ?_, by rw [hc5_6],
    ic5.trans (ic4.trans (ic3.trans (ic2.trans (ic1.trans (il6.trans (il5.trans (il4.trans (il3.trans (il2.trans il1))))))))),
    oc5.trans (oc4.trans (oc3.trans (oc2.trans (oc1.trans (ol6.trans (ol5.trans (ol4.trans (ol3.trans (ol2.trans ol1))))))))),
    fun r hr h5' h6' => by
      rw [gc5 r h5' h6' (fun h => by subst h; omega) (fun h => by subst h; omega) (fun h => by subst h; omega),
          hc4_pres r (fun h => by subst h; omega) (fun h => by subst h; omega) (fun h => by subst h; omega) (fun h => by subst h; omega),
          gl6 r h5' h6' (fun h => by subst h; omega) (fun h => by subst h; omega) (fun h => by subst h; omega),
          hl5_pres r (fun h => by subst h; omega) (fun h => by subst h; omega) (fun h => by subst h; omega) (fun h => by subst h; omega) (fun h => by subst h; omega)],
    (xl1.seq (xl2.seq (xl3.seq (xl4.seq (xl5.seq (xl6.seq (xc1.seq (xc2.seq (xc3.seq (xc4.seq xc5)))))))))).mono
      (by simp [RTerm.steps]) le_rfl le_rfl⟩
  · rw [henc_lc]
    exact (lsl6.of_presOutside hpr_l6_c5 (Or.inl le_rfl)).append csl5
  · rw [henc_lc, List.length_append]
    exact (hpr_s_l6.mono le_rfl (by omega)).trans (hpr_l6_c5.mono (by omega) (by omega))
  · rw [hc5_5, henc_lc, List.length_append]
    dsimp only [linkJob, contJob]; omega

private lemma progEmitPairJobs_execV
    {baseWork ptr t h V M : ℕ} {edges : List (ℕ × ℕ × ℕ)} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork) (h5 : s.regs (uReg rOutP) = ptr) (h6 : s.regs (uReg rNJob) = 0)
    (hm2 : memRead s.mem 2 = t) (hm3 : memRead s.mem 3 = h)
    (hcnt : ∀ d1 d2, 1 ≤ d1 → d1 ≤ 3 → 1 ≤ d2 → d2 ≤ 3 →
      memRead s.mem (baseWork + dwOffCnt + 3 * (d1 - 1) + (d2 - 1)) = pathDegCount edges d1 d2)
    (hdisj : baseWork + dwOffCnt + 9 ≤ ptr)
    (hV : ptr + 300 + (8 * t + 2) + 3 * h ≤ V) (hM : ptr + 300 ≤ M) :
    let Lw := 8 * t + 2
    let pJobs := dwPairJobs Lw h edges
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      SliceAt s'.mem ptr (encodeJobs pJobs) ∧
      MemPresOutside s.mem s'.mem ptr (ptr + (encodeJobs pJobs).length) ∧
      s'.regs (uReg rOutP) = ptr + (encodeJobs pJobs).length ∧
      s'.regs (uReg rNJob) = pJobs.length ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 8 → r ≠ rOutP → r ≠ rNJob → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV progEmitPairJobs s s' 2700 V M := by
  intro Lw pJobs
  obtain ⟨s1, hb1, hsl1, hpr1, hlen1, h5_1, h6_1, h13_1, hi1, ho1, hlow1, hx1⟩ :=
    progEmitPathPairJobs_execV hs h3 h5 h6 hm2 hcnt hdisj (by omega) (by omega)
  obtain ⟨s2, hb2, hsl2, hpr2, h5_2, h6_2, hi2, ho2, hlow2, hx2⟩ :=
    progEmitLinkContactJobs_execV hb1 h5_1 h6_1 h13_1
      (by rw [hpr1 2 (Or.inl (by dsimp [dwOffCnt] at hdisj; omega)), hm2])
      (by rw [hpr1 3 (Or.inl (by dsimp [dwOffCnt] at hdisj; omega)), hm3])
      (by dsimp [dwOffCnt] at hdisj; omega) (by omega) (by omega)
  have hp_split : encodeJobs pJobs =
      encodeJobs (([1, 2, 3] : List ℕ).flatMap fun d1 => ([1, 2, 3] : List ℕ).map fun d2 =>
        ({ tag := 0, aux := pathDegCount edges d1 d2, p := 2, segs := pairSegs (Lw + 1) d1 d2 (Lw / 2) } : DWJob)) ++
      encodeJobs [{ tag := 1, aux := 0, p := 2, segs := pairSegs (Lw + 2 * h) 2 2 (Lw / 2) },
                  { tag := 2, aux := 0, p := 2, segs := pairSegs (Lw + 3 * h) 3 3 (Lw / 2) }] := by
    dsimp only [pJobs, dwPairJobs]; unfold encodeJobs; rw [List.flatMap_append]
  have hp_len : pJobs.length = 11 := by simp [pJobs, dwPairJobs]
  refine ⟨s2, hb2, ?_, ?_, ?_, by rw [h6_2, hp_len], hi2.trans hi1, ho2.trans ho1,
    fun r hr h5' h6' => by rw [hlow2 r hr h5' h6', hlow1 r hr h5' h6'],
    (hx1.seq hx2).mono (by omega) le_rfl le_rfl⟩
  · rw [hp_split]
    exact (hsl1.of_presOutside hpr2 (Or.inl le_rfl)).append hsl2
  · rw [hp_split, List.length_append]
    exact (hpr1.mono le_rfl (Nat.add_le_add_left (Nat.le_add_right _ _) _)).trans
      (hpr2.mono (Nat.le_add_right _ _) (by rw [Nat.add_assoc]))
  · rw [h5_2, hp_split, List.length_append, Nat.add_assoc]

/-! ## Section 7: Phase 4 — Shared `subsetSegs` Emitter (`progEmitSegsOnly`) & `dwStarJobs` -/

/-- Scan `verts[0 .. p - 1]` at `baseWork + dwOffVerts k_cut` for first index equal to `reg rVal`,
    writing `(verts.idxOf? val).getD p` into `rDst` (`rDst ≠ 20, 21`, `rVal ≠ rDst, 20, 21`). -/
private def progFindVertIdx (k_cut : ℕ) (rVal rDst : UReg) : RAMProg 32 :=
  rSeq [
    rAssign rDst (.reg 12),
    rFor 20 21 (.reg 12) (
      rIfNz (.eq (.reg rDst) (.reg 12))
        (rIfNz (.eq (.load (.add (.add (.reg rWork) (.const (dwOffVerts k_cut))) (.reg 20))) (.reg rVal))
          (rAssign rDst (.reg 20)) .skip)
        .skip)
  ]

private lemma progFindVertIdx_execV (k_cut : ℕ) (rVal rDst : UReg)
    (hne1 : rDst ≠ 12) (hne2 : rDst ≠ 20) (hne3 : rDst ≠ 21) (hne4 : rDst ≠ rWork)
    (hvn1 : rVal ≠ rDst) (hvn2 : rVal ≠ 20) (hvn3 : rVal ≠ 21)
    {baseWork val V M : ℕ} {verts : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (h12 : s.regs (uReg 12) = verts.length)
    (hval : s.regs (uReg rVal) = val)
    (hverts : SliceAt s.mem (baseWork + dwOffVerts k_cut) verts)
    (hV : baseWork + dwOffVerts k_cut + verts.length + 10 ≤ V) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rDst) = (verts.idxOf? val).getD verts.length ∧
      (∀ r : UReg, r ≠ rDst → r ≠ 20 → r ≠ 21 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progFindVertIdx k_cut rVal rDst) s s' (verts.length * 24 + 10) V M := by
  obtain ⟨s1, hb1, hm1, hi1, ho1, hrDst1, hag1, hx1⟩ :=
    rAssign_execV (dst := rDst) (e := .reg 12) hs (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hs.1 _)
  simp only [RTerm.eval, h12] at hrDst1
  have hs1_12 : s1.regs (uReg 12) = verts.length := by rw [hag1 12 hne1.symm, h12]
  let inv : ℕ → RAMState 32 → Prop := fun j st =>
    st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
    st.regs (uReg 20) = j ∧ st.regs (uReg 21) = verts.length ∧
    st.regs (uReg rDst) = scanIdxAux verts val j ∧
    (∀ r : UReg, r ≠ rDst → r ≠ 20 → r ≠ 21 → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s2, hb2, hinv2, hx2⟩ :=
    rFor_execV (i := 20) (limReg := 21) (lim := .reg 12) (K := 20) (N := verts.length)
      (by decide) hb1 (by omega) (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hb1.1 _)
      (by simp [RTerm.eval, hs1_12]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨hm0.trans hm1, hi0.trans hi1, ho0.trans ho1, hi_0, hlim0,
         by rw [hoth0 rDst hne2 hne3, hrDst1]; rfl,
         fun r h1' h2' h3' => by rw [hoth0 r h2' h3', hag1 r h1']⟩)
      (fun j st hj hbd hinv => by
        obtain ⟨hmst, hist, host, h20, h21, hdst, hoth⟩ := hinv
        refine ⟨h20, h21, ?_⟩
        have hst3 : st.regs (uReg rWork) = baseWork := by rw [hoth rWork hne4.symm (by decide) (by decide), h3]
        have hst12 : st.regs (uReg 12) = verts.length := by rw [hoth 12 hne1.symm (by decide) (by decide), h12]
        have hstVal : st.regs (uReg rVal) = val := by rw [hoth rVal hvn1 hvn2 hvn3, hval]
        let P : RAMState 32 → Prop := fun z =>
          z.mem = st.mem ∧ z.inp = st.inp ∧ z.out = st.out ∧
          z.regs (uReg rDst) = scanIdxAux verts val (j + 1) ∧
          (∀ r : UReg, r ≠ rDst → z.regs (uReg r) = st.regs (uReg r))
        obtain ⟨u1, bu1, hPu1, xu1⟩ :=
          rIfNz_execV (cond := .eq (.reg rDst) (.reg 12)) (K := 15) hbd (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; and_intros <;> first | exact hbd.1 _ | omega | (split_ifs <;> omega))
            (P := P)
            (fun hnz t0 bt0 mt0 it0 ot0 agt0 => by
              have hprev : scanIdxAux verts val j = verts.length := by
                simp only [RTerm.eval, hdst, hst12] at hnz; by_contra hne; simp [hne] at hnz
              have ht0_3 : t0.regs (uReg rWork) = baseWork := by rw [agt0 (uReg rWork) (by decide), hst3]
              have ht0_20 : t0.regs (uReg 20) = j := by rw [agt0 (uReg 20) (by decide), h20]
              have ht0_val : t0.regs (uReg rVal) = val := by rw [agt0 (uReg rVal) rVal.isLt, hstVal]
              have hvj : memRead t0.mem (baseWork + dwOffVerts k_cut + j) = verts.getD j 0 := by
                rw [mt0, hmst]; exact hverts.getD hj
              obtain ⟨t1, bt1, hPt1, xt1⟩ :=
                rIfNz_execV (cond := .eq (.load (.add (.add (.reg rWork) (.const (dwOffVerts k_cut))) (.reg 20))) (.reg rVal))
                  (K := 2) bt0 (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, ht0_3, ht0_20, max_le_iff]
                      and_intros <;> first | exact bt0.1 _ | exact bt0.memRead_le _ | omega | (split_ifs <;> omega))
                  (P := P)
                  (fun hnz2 w0 bw0 mw0 iw0 ow0 agw0 => by
                    have hmatch : verts.getD j 0 = val := by
                      simp only [RTerm.eval, ht0_3, ht0_20, ht0_val, hvj] at hnz2
                      split_ifs at hnz2 with h <;> [exact h; omega]
                    obtain ⟨w1, bw1, mw1, iw1, ow1, rw1, gw1, xw1⟩ :=
                      rAssign_execV (dst := rDst) (e := .reg 20) bw0 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact bw0.1 _)
                    refine ⟨w1, bw1, ⟨mw1.trans (mw0.trans mt0), iw1.trans (iw0.trans it0), ow1.trans (ow0.trans ot0), ?_,
                      fun r hr => by rw [gw1 r hr, agw0 (uReg r) r.isLt, agt0 (uReg r) r.isLt]⟩,
                      xw1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
                    rw [rw1, RTerm.eval, agw0 (uReg 20) (by decide), ht0_20]
                    dsimp only [scanIdxAux]
                    simp only [hprev, hmatch, and_self, ↓reduceIte])
                  (fun hz2 w0 bw0 mw0 iw0 ow0 agw0 => by
                    have hnomatch : verts.getD j 0 ≠ val := by
                      simp only [RTerm.eval, ht0_3, ht0_20, ht0_val, hvj] at hz2
                      intro h; simp only [h, ↓reduceIte] at hz2; omega
                    refine ⟨w0, bw0, ⟨mw0.trans mt0, iw0.trans it0, ow0.trans ot0, ?_,
                      fun r _ => by rw [agw0 (uReg r) r.isLt, agt0 (uReg r) r.isLt]⟩,
                      (ExecV.skip bw0).mono (by omega) le_rfl le_rfl⟩
                    rw [agw0 (uReg rDst) rDst.isLt, agt0 (uReg rDst) rDst.isLt, hdst]
                    dsimp only [scanIdxAux]
                    simp only [hnomatch, and_false, ↓reduceIte])
              exact ⟨t1, bt1, hPt1, xt1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
            (fun hz t0 bt0 mt0 it0 ot0 agt0 => by
              have hne_prev : scanIdxAux verts val j ≠ verts.length := by
                simp only [RTerm.eval, hdst, hst12] at hz; intro h'; simp [h'] at hz
              refine ⟨t0, bt0, ⟨mt0, it0, ot0, ?_, fun r _ => agt0 (uReg r) r.isLt⟩,
                (ExecV.skip bt0).mono (by omega) le_rfl le_rfl⟩
              rw [agt0 (uReg rDst) rDst.isLt, hdst]; dsimp only [scanIdxAux]; simp [hne_prev])
        obtain ⟨mu1, iu1, ou1, ru1, gu1⟩ := hPu1
        refine ⟨u1, bu1, by rw [gu1 20 hne2.symm, h20], by rw [gu1 21 hne3.symm, h21],
          xu1.mono (by simp [RTerm.steps]) le_rfl le_rfl, fun stN hmN hiN hoN h20N hothN =>
            ⟨hmN.trans (mu1.trans hmst), hiN.trans (iu1.trans hist), hoN.trans (ou1.trans host),
             h20N, by rw [hothN 21 (by decide), gu1 21 hne3.symm, h21],
             by rw [hothN rDst hne2, ru1],
             fun r h1' h2' h3' => by rw [hothN r h2', gu1 r h1', hoth r h1' h2' h3']⟩⟩)
  obtain ⟨hm2, hi2, ho2, _, _, hdst2, hoth2⟩ := hinv2
  rw [scanIdxAux_full] at hdst2
  exact ⟨s2, hb2, hm2, hi2, ho2, hdst2, hoth2, (hx1.seq hx2).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

/-- Check whether `eIdx` (in `r15`) is in `T[0 .. tLen - 1]` (at `baseWork + dwOffT k_cut`, `tLen` in `r13`),
    setting `r19 := if T.contains eIdx then 1 else 0` and preserving all regs except `r19, r20, r21`. -/
private def progCheckInT (k_cut : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign 19 (.const 0),
    rFor 20 21 (.reg 13) (
      rIfNz (.eq (.load (.add (.add (.reg rWork) (.const (dwOffT k_cut))) (.reg 20))) (.reg 15))
        (rAssign 19 (.const 1)) .skip)
  ]

private lemma progCheckInT_execV (k_cut : ℕ)
    {baseWork eIdx V M : ℕ} {T : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (h13 : s.regs (uReg 13) = T.length)
    (h15 : s.regs (uReg 15) = eIdx)
    (hT : SliceAt s.mem (baseWork + dwOffT k_cut) T)
    (hV : baseWork + dwOffT k_cut + T.length + 10 ≤ V) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 19) = (if T.contains eIdx = true then 1 else 0) ∧
      (∀ r : UReg, r ≠ 19 → r ≠ 20 → r ≠ 21 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progCheckInT k_cut) s s' (T.length * 16 + 10) V M := by
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr19, hag1, hx1⟩ :=
    rAssign_execV (dst := 19) (e := .const 0) hs (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
  simp only [RTerm.eval] at hr19
  have hs1_13 : s1.regs (uReg 13) = T.length := by rw [hag1 13 (by decide), h13]
  let inv : ℕ → RAMState 32 → Prop := fun j st =>
    st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
    st.regs (uReg 20) = j ∧ st.regs (uReg 21) = T.length ∧
    st.regs (uReg 19) = (if (T.take j).contains eIdx = true then 1 else 0) ∧
    (∀ r : UReg, r ≠ 19 → r ≠ 20 → r ≠ 21 → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s2, hb2, hinv2, hx2⟩ :=
    rFor_execV (i := 20) (limReg := 21) (lim := .reg 13) (K := 12) (N := T.length)
      (by decide) hb1 (by omega) (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hb1.1 _)
      (by simp [RTerm.eval, hs1_13]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨hm0.trans hm1, hi0.trans hi1, ho0.trans ho1, hi_0, hlim0,
         by rw [hoth0 19 (by decide) (by decide), hr19]; simp,
         fun r h1' h2' h3' => by rw [hoth0 r h2' h3', hag1 r h1']⟩)
      (fun j st hj hbd hinv => by
        obtain ⟨hmst, hist, host, h20, h21, h19, hoth⟩ := hinv
        refine ⟨h20, h21, ?_⟩
        have hst3 : st.regs (uReg rWork) = baseWork := by rw [hoth rWork (by decide) (by decide) (by decide), h3]
        have hst15 : st.regs (uReg 15) = eIdx := by rw [hoth 15 (by decide) (by decide) (by decide), h15]
        have hTj : memRead st.mem (baseWork + dwOffT k_cut + j) = T[j]'hj := by rw [hmst]; exact hT j hj
        let P : RAMState 32 → Prop := fun z =>
          z.mem = st.mem ∧ z.inp = st.inp ∧ z.out = st.out ∧
          z.regs (uReg 19) = (if (T.take (j + 1)).contains eIdx = true then 1 else 0) ∧
          (∀ r : UReg, r ≠ 19 → z.regs (uReg r) = st.regs (uReg r))
        have htake_c : (T.take (j + 1)).contains eIdx = ((T.take j).contains eIdx || (T[j]'hj == eIdx)) := by
          have hm : eIdx ∈ T.take (j + 1) ↔ eIdx ∈ T.take j ∨ T[j]'hj = eIdx := by
            rw [List.take_succ_eq_append_getElem hj, List.mem_append, List.mem_singleton, eq_comm]
          cases h1 : (T.take (j + 1)).contains eIdx <;> cases h2 : ((T.take j).contains eIdx || (T[j]'hj == eIdx))
          · rfl
          · exfalso
            rw [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at h2
            have ht := hm.mpr h2
            rw [← List.contains_iff_mem] at ht
            exact Bool.noConfusion (ht.symm.trans h1)
          · exfalso
            rw [List.contains_iff_mem, hm] at h1
            rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h2
            rcases h1 with h1 | h1
            · rw [← List.contains_iff_mem] at h1; exact Bool.noConfusion (h1.symm.trans h2.1)
            · exact h2.2 h1
          · rfl
        obtain ⟨u1, bu1, hPu1, xu1⟩ :=
          rIfNz_execV (cond := .eq (.load (.add (.add (.reg rWork) (.const (dwOffT k_cut))) (.reg 20))) (.reg 15))
            (K := 2) hbd (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst3, h20, max_le_iff]
                and_intros <;> first | exact hbd.1 _ | exact hbd.memRead_le _ | omega | (split_ifs <;> omega))
            (P := P)
            (fun hnz t0 bt0 mt0 it0 ot0 agt0 => by
              have heq : T[j]'hj = eIdx := by
                simp only [RTerm.eval, hst3, h20, hst15, hTj] at hnz; by_contra hne; simp [hne] at hnz
              obtain ⟨t1, bt1, mt1, it1, ot1, rt1, gt1, xt1⟩ :=
                rAssign_execV (dst := 19) (e := .const 1) bt0 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
              refine ⟨t1, bt1, ⟨mt1.trans mt0, it1.trans it0, ot1.trans ot0, ?_,
                fun r hr => by rw [gt1 r hr, agt0 (uReg r) r.isLt]⟩, xt1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
              rw [rt1, RTerm.eval, htake_c, heq]; simp)
            (fun hz t0 bt0 mt0 it0 ot0 agt0 => by
              have hne : T[j]'hj ≠ eIdx := by
                simp only [RTerm.eval, hst3, h20, hst15, hTj] at hz; intro h'; simp [h'] at hz
              refine ⟨t0, bt0, ⟨mt0, it0, ot0, ?_, fun r _ => agt0 (uReg r) r.isLt⟩,
                (ExecV.skip bt0).mono (by omega) le_rfl le_rfl⟩
              rw [agt0 (uReg 19) (by decide), h19, htake_c, beq_false_of_ne hne, Bool.or_false])
        obtain ⟨mu1, iu1, ou1, ru1, gu1⟩ := hPu1
        refine ⟨u1, bu1, by rw [gu1 20 (by decide), h20], by rw [gu1 21 (by decide), h21],
          xu1.mono (by simp [RTerm.steps]) le_rfl le_rfl, fun stN hmN hiN hoN h20N hothN =>
            ⟨hmN.trans (mu1.trans hmst), hiN.trans (iu1.trans hist), hoN.trans (ou1.trans host),
             h20N, by rw [hothN 21 (by decide), gu1 21 (by decide), h21],
             by rw [hothN 19 (by decide), ru1],
             fun r h1' h2' h3' => by rw [hothN r h2', gu1 r h1', hoth r h1' h2' h3']⟩⟩)
  obtain ⟨hm2, hi2, ho2, _, _, h19_2, hoth2⟩ := hinv2
  rw [List.take_length] at h19_2
  exact ⟨s2, hb2, hm2, hi2, ho2, h19_2, hoth2, (hx1.seq hx2).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

/-- Pure per-edge segment list emitted by `subsetSegs` at index `eIdx`. -/
private def edgeSubsetSegs (lenEdges : List (ℕ × ℕ × ℕ)) (verts T : List ℕ) (eIdx : ℕ) : List WireSeg :=
  let e := lenEdges.getD eIdx (0, 0, 0)
  let iu := verts.idxOf? e.1
  let iv := verts.idxOf? e.2.1
  if T.contains eIdx then
    match iu, iv with
    | some i, some j => [.full i j e.2.2]
    | _, _ => []
  else
    (match iu with | some i => [.half i (cutHalfLen e.2.2 true)] | none => []) ++
    (match iv with | some j => [.half j (cutHalfLen e.2.2 false)] | none => [])

private lemma subsetSegs_eq_flatMap (lenEdges : List (ℕ × ℕ × ℕ)) (verts T : List ℕ) :
    subsetSegs lenEdges verts T = (List.range lenEdges.length).flatMap (edgeSubsetSegs lenEdges verts T) := rfl

private def progEmitEdgeSegs (k_cut : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign 22 (.load (.add (.const 9) (.mul (.const 3) (.reg 15)))),
    progFindVertIdx k_cut 22 17,
    rAssign 22 (.load (.add (.const 10) (.mul (.const 3) (.reg 15)))),
    progFindVertIdx k_cut 22 18,
    progCheckInT k_cut,
    rAssign 22 (.load (.add (.reg rBLen) (.reg 15))),
    rIfNz (.reg 19)
      (rIfNz (.lt (.reg 17) (.reg 12))
        (rIfNz (.lt (.reg 18) (.reg 12))
          (rSeq [
            rWrite4 rOutP (.const 0) (.reg 17) (.reg 18) (.reg 22),
            rAssign 14 (.add (.reg 14) (.const 1))
          ]) .skip) .skip)
      (rSeq [
        rIfNz (.lt (.reg 17) (.reg 12)) (rSeq [
          rAssign 23 (.div (.reg 22) (.const 2)),
          rWrite4 rOutP (.const 1) (.reg 17) (.const 0) (.reg 23),
          rAssign 14 (.add (.reg 14) (.const 1))
        ]) .skip,
        rIfNz (.lt (.reg 18) (.reg 12)) (rSeq [
          rAssign 23 (.sub (.reg 22) (.div (.reg 22) (.const 2))),
          rWrite4 rOutP (.const 1) (.reg 18) (.const 0) (.reg 23),
          rAssign 14 (.add (.reg 14) (.const 1))
        ]) .skip
      ])
  ]

private lemma progEmitEdgeSegs_execV (k_cut : ℕ)
    {baseLen baseWork ptr segCnt eIdx Lw h V M : ℕ}
    {xs : List ℕ} {numEdges : ℕ} {verts T : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (h5 : s.regs (uReg rOutP) = ptr)
    (h7 : s.regs (uReg rBLen) = baseLen)
    (h12 : s.regs (uReg 12) = verts.length)
    (h13 : s.regs (uReg 13) = T.length)
    (h14 : s.regs (uReg 14) = segCnt)
    (h15 : s.regs (uReg 15) = eIdx)
    (heIdx : eIdx < numEdges) (hxs_len : 9 + 3 * numEdges ≤ xs.length)
    (hmem : SliceAt s.mem 0 xs)
    (hlen : memRead s.mem (baseLen + eIdx) = wireLenOfKind Lw h ((decodedEdges xs numEdges).getD eIdx (0, 0, 0)).2.2)
    (hverts : SliceAt s.mem (baseWork + dwOffVerts k_cut) verts)
    (hT : SliceAt s.mem (baseWork + dwOffT k_cut) T)
    (hV : baseWork + dwWorkSz k_cut + ptr + 20 ≤ V ∧ segCnt + 2 ≤ V ∧ baseLen + numEdges ≤ V ∧ xs.length ≤ V)
    (hM : ptr + 8 ≤ M)
    (hverts_le : verts.length ≤ 2 * dwK1 k_cut) (hT_le : T.length ≤ dwK1 k_cut) :
    let lenEdges := attachWireLens Lw h (decodedEdges xs numEdges)
    let segsE := edgeSubsetSegs lenEdges verts T eIdx
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      SliceAt s'.mem ptr (segsE.flatMap encodeWireSeg) ∧
      MemPresOutside s.mem s'.mem ptr (ptr + 4 * segsE.length) ∧
      s'.regs (uReg rOutP) = ptr + 4 * segsE.length ∧
      s'.regs (uReg 14) = segCnt + segsE.length ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 17 → r ≠ rOutP → r ≠ 14 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progEmitEdgeSegs k_cut) s s' (48 * verts.length + 16 * T.length + 135) V M := by
  intro lenEdges segsE
  have hjE : eIdx < (decodedEdges xs numEdges).length := by rw [decodedEdges_length]; exact heIdx
  have hlenE_get : lenEdges.getD eIdx (0, 0, 0) =
      (xs.getD (9 + 3 * eIdx) 0, xs.getD (9 + 3 * eIdx + 1) 0,
        wireLenOfKind Lw h ((decodedEdges xs numEdges).getD eIdx (0, 0, 0)).2.2) := by
    rw [List.getD_eq_getElem _ _ (by dsimp [lenEdges]; rw [attachWireLens_length]; exact hjE)]
    rw [attachWireLens_getElem Lw h _ hjE, List.getD_eq_getElem _ _ hjE, decodedEdges_getElem xs numEdges eIdx heIdx]
  set eu := xs.getD (9 + 3 * eIdx) 0
  set ev := xs.getD (9 + 3 * eIdx + 1) 0
  set em := wireLenOfKind Lw h ((decodedEdges xs numEdges).getD eIdx (0, 0, 0)).2.2
  have hm_u : memRead s.mem (9 + 3 * eIdx) = eu := by
    simpa only [Nat.zero_add] using hmem.getD (by omega : 9 + 3 * eIdx < xs.length)
  have hm_v : memRead s.mem (10 + 3 * eIdx) = ev := by
    rw [show 10 + 3 * eIdx = 9 + 3 * eIdx + 1 by omega]
    simpa only [Nat.zero_add] using hmem.getD (by omega : 9 + 3 * eIdx + 1 < xs.length)
  -- Step 1..6: load u, find iu, load v, find iv, check inT, load m_e
  obtain ⟨u1, bu1, mu1, iu1, ou1, ru1, gu1, xu1⟩ :=
    rAssign_execV (dst := 22) (e := .load (.add (.const 9) (.mul (.const 3) (.reg 15)))) hs
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, h15, max_le_iff]; and_intros <;> first | exact hs.memRead_le _ | omega)
  have hu1_22 : u1.regs (uReg 22) = eu := by rw [ru1]; simp only [RTerm.eval, h15, hm_u]
  obtain ⟨u2, bu2, mu2, iu2, ou2, ru17, gu2, xu2⟩ :=
    progFindVertIdx_execV k_cut 22 17 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) bu1
      (by rw [gu1 rWork (by decide), h3]) (by rw [gu1 12 (by decide), h12]) hu1_22
      (by rw [mu1]; exact hverts) (by dsimp [dwWorkSz, dwOffVerts] at hV ⊢; omega)
  have hu2_m : u2.mem = s.mem := mu2.trans mu1
  have hu2_15 : u2.regs (uReg 15) = eIdx := by rw [gu2 15 (by decide) (by decide) (by decide), gu1 15 (by decide), h15]
  obtain ⟨u3, bu3, mu3, iu3, ou3, ru3, gu3, xu3⟩ :=
    rAssign_execV (dst := 22) (e := .load (.add (.const 10) (.mul (.const 3) (.reg 15)))) bu2
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu2_15, max_le_iff]; and_intros <;> first | exact bu2.memRead_le _ | omega)
  have hu3_22 : u3.regs (uReg 22) = ev := by rw [ru3]; simp only [RTerm.eval, hu2_15, hu2_m, hm_v]
  obtain ⟨u4, bu4, mu4, iu4, ou4, ru18, gu4, xu4⟩ :=
    progFindVertIdx_execV k_cut 22 18 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) bu3
      (by rw [gu3 rWork (by decide), gu2 rWork (by decide) (by decide) (by decide), gu1 rWork (by decide), h3])
      (by rw [gu3 12 (by decide), gu2 12 (by decide) (by decide) (by decide), gu1 12 (by decide), h12]) hu3_22
      (by rw [mu3, hu2_m]; exact hverts) (by dsimp [dwWorkSz, dwOffVerts] at hV ⊢; omega)
  have hu4_m : u4.mem = s.mem := mu4.trans (mu3.trans hu2_m)
  have hu4_pres : ∀ r : UReg, r.val < 17 → u4.regs (uReg r) = s.regs (uReg r) := fun r hr => by
    rw [gu4 r (fun h => by subst h; omega) (fun h => by subst h; omega) (fun h => by subst h; omega),
        gu3 r (fun h => by subst h; omega),
        gu2 r (fun h => by subst h; omega) (fun h => by subst h; omega) (fun h => by subst h; omega),
        gu1 r (fun h => by subst h; omega)]
  obtain ⟨u5, bu5, mu5, iu5, ou5, ru19, gu5, xu5⟩ :=
    progCheckInT_execV k_cut bu4 (by rw [hu4_pres rWork (by decide), h3])
      (by rw [hu4_pres 13 (by decide), h13]) (by rw [hu4_pres 15 (by decide), h15])
      (by rw [hu4_m]; exact hT) (by dsimp [dwWorkSz, dwOffT] at hV ⊢; omega)
  have hu5_m : u5.mem = s.mem := mu5.trans hu4_m
  have hu5_7 : u5.regs (uReg rBLen) = baseLen := by rw [gu5 rBLen (by decide) (by decide) (by decide), hu4_pres rBLen (by decide), h7]
  have hu5_15 : u5.regs (uReg 15) = eIdx := by rw [gu5 15 (by decide) (by decide) (by decide), hu4_pres 15 (by decide), h15]
  obtain ⟨u6, bu6, mu6, iu6, ou6, ru22, gu6, xu6⟩ :=
    rAssign_execV (dst := 22) (e := .load (.add (.reg rBLen) (.reg 15))) bu5 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu5_7, hu5_15, max_le_iff]; and_intros <;> first | exact bu5.memRead_le _ | omega)
  have hu6_22 : u6.regs (uReg 22) = em := by rw [ru22]; simp only [RTerm.eval, hu5_7, hu5_15, hu5_m, hlen, em]
  have hu6_m : u6.mem = s.mem := mu6.trans hu5_m
  have hu6_17 : u6.regs (uReg 17) = (verts.idxOf? eu).getD verts.length := by
    rw [gu6 17 (by decide), gu5 17 (by decide) (by decide) (by decide),
      gu4 17 (by decide) (by decide) (by decide), gu3 17 (by decide), ru17]
  have hu6_18 : u6.regs (uReg 18) = (verts.idxOf? ev).getD verts.length := by
    rw [gu6 18 (by decide), gu5 18 (by decide) (by decide) (by decide), ru18]
  have hu6_19 : u6.regs (uReg 19) = if T.contains eIdx = true then 1 else 0 := by rw [gu6 19 (by decide), ru19]
  have hu6_pres : ∀ r : UReg, r.val < 17 → u6.regs (uReg r) = s.regs (uReg r) := fun r hr => by
    rw [gu6 r (fun h => by subst h; omega),
        gu5 r (fun h => by subst h; omega) (fun h => by subst h; omega) (fun h => by subst h; omega),
        hu4_pres r hr]
  -- Helper lemmas relating `(verts.idxOf? x).getD verts.length < verts.length` to `verts.idxOf? x = some _`
  have hidx_lt : ∀ x, (verts.idxOf? x).getD verts.length < verts.length ↔ ∃ i, verts.idxOf? x = some i := fun x => by
    cases h : verts.idxOf? x with
    | none => simp
    | some i => simp [idxOf?_lt_length h]
  -- Step 7: branch on inT (r19)
  let P7 : RAMState 32 → Prop := fun z =>
    SliceAt z.mem ptr (segsE.flatMap encodeWireSeg) ∧
    MemPresOutside s.mem z.mem ptr (ptr + 4 * segsE.length) ∧
    z.regs (uReg rOutP) = ptr + 4 * segsE.length ∧
    z.regs (uReg 14) = segCnt + segsE.length ∧
    z.inp = u6.inp ∧ z.out = u6.out ∧
    (∀ r : UReg, r.val < 17 → r ≠ rOutP → r ≠ 14 → z.regs (uReg r) = s.regs (uReg r))
  obtain ⟨u7, bu7, hP7, xu7⟩ :=
    rIfNz_execV (cond := .reg 19) (K := 80) bu6 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact bu6.1 _) (P := P7)
      (fun hnz a0 ba0 ma0 ia0 oa0 aga0 => by
        have hinT : T.contains eIdx = true := by
          simp only [RTerm.eval, hu6_19] at hnz; cases h : T.contains eIdx <;> simp_all
        have ha0_m : a0.mem = s.mem := ma0.trans hu6_m
        have ha0_12 : a0.regs (uReg 12) = verts.length := by rw [aga0 (uReg 12) (by decide), hu6_pres 12 (by decide), h12]
        have ha0_17 : a0.regs (uReg 17) = (verts.idxOf? eu).getD verts.length := by rw [aga0 (uReg 17) (by decide), hu6_17]
        have ha0_18 : a0.regs (uReg 18) = (verts.idxOf? ev).getD verts.length := by rw [aga0 (uReg 18) (by decide), hu6_18]
        have ha0_5 : a0.regs (uReg rOutP) = ptr := by rw [aga0 (uReg rOutP) (by decide), hu6_pres rOutP (by decide), h5]
        have ha0_14 : a0.regs (uReg 14) = segCnt := by rw [aga0 (uReg 14) (by decide), hu6_pres 14 (by decide), h14]
        have ha0_22 : a0.regs (uReg 22) = em := by rw [aga0 (uReg 22) (by decide), hu6_22]
        obtain ⟨a1, ba1, hPa1, xa1⟩ :=
          rIfNz_execV (cond := .lt (.reg 17) (.reg 12)) (K := 40) ba0 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; and_intros <;> first | exact ba0.1 _ | omega | (split_ifs <;> omega))
            (P := P7)
            (fun hnzU b0 bb0 mb0 ib0 ob0 agb0 => by
              have hltU : (verts.idxOf? eu).getD verts.length < verts.length := by
                simp only [RTerm.eval, ha0_17, ha0_12] at hnzU; by_contra h'; simp [h'] at hnzU
              obtain ⟨iu, hiu⟩ := (hidx_lt eu).mp hltU
              have hb0_12 : b0.regs (uReg 12) = verts.length := by rw [agb0 (uReg 12) (by decide), ha0_12]
              have hb0_18 : b0.regs (uReg 18) = (verts.idxOf? ev).getD verts.length := by rw [agb0 (uReg 18) (by decide), ha0_18]
              obtain ⟨b1, bb1, hPb1, xb1⟩ :=
                rIfNz_execV (cond := .lt (.reg 18) (.reg 12)) (K := 32) bb0 (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; and_intros <;> first | exact bb0.1 _ | omega | (split_ifs <;> omega))
                  (P := P7)
                  (fun hnzV c0 bc0 mc0 ic0 oc0 agc0 => by
                    have hltV : (verts.idxOf? ev).getD verts.length < verts.length := by
                      simp only [RTerm.eval, hb0_18, hb0_12] at hnzV; by_contra h'; simp [h'] at hnzV
                    obtain ⟨iv, hiv⟩ := (hidx_lt ev).mp hltV
                    have hsegs_eq : segsE = [.full iu iv em] := by
                      dsimp only [segsE, edgeSubsetSegs]; rw [hlenE_get]
                      change (if T.contains eIdx = true then match verts.idxOf? eu, verts.idxOf? ev with | some i, some j => [WireSeg.full i j em] | _, _ => [] else _) = _
                      rw [hinT]; simp only [↓reduceIte, hiu, hiv]
                    have hc0_5 : c0.regs (uReg rOutP) = ptr := by rw [agc0 (uReg rOutP) (by decide), agb0 (uReg rOutP) (by decide), ha0_5]
                    have hc0_17 : c0.regs (uReg 17) = iu := by rw [agc0 (uReg 17) (by decide), agb0 (uReg 17) (by decide), ha0_17, hiu]; rfl
                    have hc0_18 : c0.regs (uReg 18) = iv := by rw [agc0 (uReg 18) (by decide), hb0_18, hiv]; rfl
                    have hc0_22 : c0.regs (uReg 22) = em := by rw [agc0 (uReg 22) (by decide), agb0 (uReg 22) (by decide), ha0_22]
                    obtain ⟨c1, bc1, csl1, cpr1, ic1, oc1, hc1_5, gc1, xc1⟩ :=
                      rWrite4_execV (rPtr := rOutP) (e0 := .const 0) (e1 := .reg 17) (e2 := .reg 18) (e3 := .reg 22)
                        bc0 hc0_5 (by omega) (by omega) trivial trivial trivial
                        (by simp [RTerm.depth]) (by simp [RTerm.depth]) (by simp [RTerm.depth]) (by simp [RTerm.depth])
                        (by simp [RTerm.maxVal]) (by simp [RTerm.maxVal]; exact bc0.1 _)
                        (by simp [RTerm.maxVal]; exact bc0.1 _) (by simp [RTerm.maxVal]; exact bc0.1 _)
                    simp only [RTerm.eval, hc0_17, hc0_18, hc0_22] at csl1
                    have hc1_14 : c1.regs (uReg 14) = segCnt := by
                      rw [gc1 14 (by decide), agc0 (uReg 14) (by decide), agb0 (uReg 14) (by decide), ha0_14]
                    obtain ⟨c2, bc2, mc2, ic2, oc2, rc2, gc2, xc2⟩ :=
                      rAssign_execV (dst := 14) (e := .add (.reg 14) (.const 1)) bc1 (by simp [RTerm.depth])
                        (by simp only [RTerm.maxVal, RTerm.eval, hc1_14, max_le_iff]; and_intros <;> omega)
                    simp only [RTerm.eval, hc1_14] at rc2
                    refine ⟨c2, bc2, ⟨by rw [mc2, hsegs_eq]; exact csl1,
                      by rw [mc2, hsegs_eq, ← ha0_m, ← mb0, ← mc0]; exact cpr1,
                      by rw [gc2 rOutP (by decide), hc1_5, hsegs_eq]; simp,
                      by rw [rc2, hsegs_eq]; simp,
                      ic2.trans (ic1.trans (ic0.trans (ib0.trans ia0))),
                      oc2.trans (oc1.trans (oc0.trans (ob0.trans oa0))),
                      fun r hr h5' h14' => by
                        rw [gc2 r h14', gc1 r h5', agc0 (uReg r) r.isLt, agb0 (uReg r) r.isLt,
                          aga0 (uReg r) r.isLt, hu6_pres r hr]⟩,
                      (xc1.seq xc2).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
                  (fun hzV c0 bc0 mc0 ic0 oc0 agc0 => by
                    have hnv : verts.idxOf? ev = none := by
                      cases h : verts.idxOf? ev with
                      | none => rfl
                      | some iv =>
                        have := idxOf?_lt_length h
                        simp only [RTerm.eval, hb0_18, hb0_12, h, Option.getD_some] at hzV
                        simp [this] at hzV
                    have hsegs_eq : segsE = [] := by
                      dsimp only [segsE, edgeSubsetSegs]; rw [hlenE_get]
                      change (if T.contains eIdx = true then match verts.idxOf? eu, verts.idxOf? ev with | some i, some j => [WireSeg.full i j em] | _, _ => [] else _) = _
                      rw [hinT]; simp only [↓reduceIte, hiu, hnv]
                    refine ⟨c0, bc0, ⟨by rw [hsegs_eq]; exact SliceAt.nil _ _,
                      by rw [mc0, mb0, ha0_m]; exact MemPresOutside.refl _ _ _,
                      by rw [agc0 (uReg rOutP) (by decide), agb0 (uReg rOutP) (by decide), ha0_5, hsegs_eq]; simp,
                      by rw [agc0 (uReg 14) (by decide), agb0 (uReg 14) (by decide), ha0_14, hsegs_eq]; simp,
                      ic0.trans (ib0.trans ia0), oc0.trans (ob0.trans oa0),
                      fun r hr _ _ => by rw [agc0 (uReg r) r.isLt, agb0 (uReg r) r.isLt, aga0 (uReg r) r.isLt, hu6_pres r hr]⟩,
                      (ExecV.skip bc0).mono (by omega) le_rfl le_rfl⟩)
              exact ⟨b1, bb1, hPb1, xb1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
            (fun hzU b0 bb0 mb0 ib0 ob0 agb0 => by
              have hnu : verts.idxOf? eu = none := by
                cases h : verts.idxOf? eu with
                | none => rfl
                | some iu =>
                  have := idxOf?_lt_length h
                  simp only [RTerm.eval, ha0_17, ha0_12, h, Option.getD_some] at hzU
                  simp [this] at hzU
              have hsegs_eq : segsE = [] := by
                dsimp only [segsE, edgeSubsetSegs]; rw [hlenE_get]
                change (if T.contains eIdx = true then match verts.idxOf? eu, verts.idxOf? ev with | some i, some j => [WireSeg.full i j em] | _, _ => [] else _) = _
                rw [hinT]; simp only [↓reduceIte, hnu]
              refine ⟨b0, bb0, ⟨by rw [hsegs_eq]; exact SliceAt.nil _ _,
                by rw [mb0, ha0_m]; exact MemPresOutside.refl _ _ _,
                by rw [agb0 (uReg rOutP) (by decide), ha0_5, hsegs_eq]; simp,
                by rw [agb0 (uReg 14) (by decide), ha0_14, hsegs_eq]; simp,
                ib0.trans ia0, ob0.trans oa0,
                fun r hr _ _ => by rw [agb0 (uReg r) r.isLt, aga0 (uReg r) r.isLt, hu6_pres r hr]⟩,
                (ExecV.skip bb0).mono (by omega) le_rfl le_rfl⟩)
        exact ⟨a1, ba1, hPa1, xa1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
      (fun hz a0 ba0 ma0 ia0 oa0 aga0 => by
        have hnotT : T.contains eIdx = false := by
          simp only [RTerm.eval, hu6_19] at hz; cases h : T.contains eIdx <;> simp_all
        have ha0_m : a0.mem = s.mem := ma0.trans hu6_m
        have ha0_12 : a0.regs (uReg 12) = verts.length := by rw [aga0 (uReg 12) (by decide), hu6_pres 12 (by decide), h12]
        have ha0_17 : a0.regs (uReg 17) = (verts.idxOf? eu).getD verts.length := by rw [aga0 (uReg 17) (by decide), hu6_17]
        have ha0_18 : a0.regs (uReg 18) = (verts.idxOf? ev).getD verts.length := by rw [aga0 (uReg 18) (by decide), hu6_18]
        have ha0_5 : a0.regs (uReg rOutP) = ptr := by rw [aga0 (uReg rOutP) (by decide), hu6_pres rOutP (by decide), h5]
        have ha0_14 : a0.regs (uReg 14) = segCnt := by rw [aga0 (uReg 14) (by decide), hu6_pres 14 (by decide), h14]
        have ha0_22 : a0.regs (uReg 22) = em := by rw [aga0 (uReg 22) (by decide), hu6_22]
        let segsU : List WireSeg := match verts.idxOf? eu with | some i => [.half i (cutHalfLen em true)] | none => []
        let segsV : List WireSeg := match verts.idxOf? ev with | some j => [.half j (cutHalfLen em false)] | none => []
        have hsegs_split : segsE = segsU ++ segsV := by
          dsimp only [segsE, edgeSubsetSegs, segsU, segsV]; rw [hlenE_get]
          change (if T.contains eIdx = true then _ else
            (match verts.idxOf? eu with | some i => [WireSeg.half i (cutHalfLen em true)] | none => []) ++
            (match verts.idxOf? ev with | some j => [WireSeg.half j (cutHalfLen em false)] | none => [])) = _
          rw [hnotT]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hU_len : segsU.length ≤ 1 := by dsimp [segsU]; cases verts.idxOf? eu <;> simp
        -- First half-wire (u)
        let PU : RAMState 32 → Prop := fun z =>
          SliceAt z.mem ptr (segsU.flatMap encodeWireSeg) ∧
          MemPresOutside s.mem z.mem ptr (ptr + 4 * segsU.length) ∧
          z.regs (uReg rOutP) = ptr + 4 * segsU.length ∧
          z.regs (uReg 14) = segCnt + segsU.length ∧
          z.inp = u6.inp ∧ z.out = u6.out ∧
          z.regs (uReg 18) = (verts.idxOf? ev).getD verts.length ∧
          z.regs (uReg 22) = em ∧
          (∀ r : UReg, r.val < 17 → r ≠ rOutP → r ≠ 14 → z.regs (uReg r) = s.regs (uReg r))
        obtain ⟨a1, ba1, hPa1, xa1⟩ :=
          rIfNz_execV (cond := .lt (.reg 17) (.reg 12)) (K := 34) ba0 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; and_intros <;> first | exact ba0.1 _ | omega | (split_ifs <;> omega))
            (P := PU)
            (fun hnzU b0 bb0 mb0 ib0 ob0 agb0 => by
              have hltU : (verts.idxOf? eu).getD verts.length < verts.length := by
                simp only [RTerm.eval, ha0_17, ha0_12] at hnzU; by_contra h'; simp [h'] at hnzU
              obtain ⟨iu, hiu⟩ := (hidx_lt eu).mp hltU
              have hU_eq : segsU = [.half iu (em / 2)] := by dsimp [segsU, cutHalfLen]; simp [hiu]
              have hb0_22 : b0.regs (uReg 22) = em := by rw [agb0 (uReg 22) (by decide), ha0_22]
              obtain ⟨b1, bb1, mb1, ib1, ob1, rb23, gb1, xb1⟩ :=
                rAssign_execV (dst := 23) (e := .div (.reg 22) (.const 2)) bb0 (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
                      exact ⟨⟨bb0.1 _, by omega⟩, (Nat.div_le_self _ _).trans (bb0.1 _)⟩)
              simp only [RTerm.eval, hb0_22] at rb23
              have hb1_5 : b1.regs (uReg rOutP) = ptr := by rw [gb1 rOutP (by decide), agb0 (uReg rOutP) (by decide), ha0_5]
              have hb1_17 : b1.regs (uReg 17) = iu := by rw [gb1 17 (by decide), agb0 (uReg 17) (by decide), ha0_17, hiu]; rfl
              obtain ⟨b2, bb2, bsl2, bpr2, ib2, ob2, hb2_5, gb2, xb2⟩ :=
                rWrite4_execV (rPtr := rOutP) (e0 := .const 1) (e1 := .reg 17) (e2 := .const 0) (e3 := .reg 23)
                  bb1 hb1_5 (by omega) (by omega) trivial trivial trivial
                  (by simp [RTerm.depth]) (by simp [RTerm.depth]) (by simp [RTerm.depth]) (by simp [RTerm.depth])
                  (by simp [RTerm.maxVal]; omega) (by simp [RTerm.maxVal]; exact bb1.1 _)
                  (by simp [RTerm.maxVal]) (by simp [RTerm.maxVal]; exact bb1.1 _)
              simp only [RTerm.eval, hb1_17, rb23] at bsl2
              have hb2_14 : b2.regs (uReg 14) = segCnt := by
                rw [gb2 14 (by decide), gb1 14 (by decide), agb0 (uReg 14) (by decide), ha0_14]
              obtain ⟨b3, bb3, mb3, ib3, ob3, rb14, gb3, xb3⟩ :=
                rAssign_execV (dst := 14) (e := .add (.reg 14) (.const 1)) bb2 (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, hb2_14, max_le_iff]; and_intros <;> omega)
              simp only [RTerm.eval, hb2_14] at rb14
              refine ⟨b3, bb3, ⟨by rw [mb3, hU_eq]; exact bsl2,
                by rw [mb3, hU_eq, ← ha0_m, ← mb0, ← mb1]; exact bpr2,
                by rw [gb3 rOutP (by decide), hb2_5, hU_eq]; simp,
                by rw [rb14, hU_eq]; simp,
                ib3.trans (ib2.trans (ib1.trans (ib0.trans ia0))),
                ob3.trans (ob2.trans (ob1.trans (ob0.trans oa0))),
                by rw [gb3 18 (by decide), gb2 18 (by decide), gb1 18 (by decide), agb0 (uReg 18) (by decide), ha0_18],
                by rw [gb3 22 (by decide), gb2 22 (by decide), gb1 22 (by decide), hb0_22],
                fun r hr h5' h14' => by
                  rw [gb3 r h14', gb2 r h5', gb1 r (fun h => by subst h; omega),
                    agb0 (uReg r) r.isLt, aga0 (uReg r) r.isLt, hu6_pres r hr]⟩,
                (xb1.seq (xb2.seq xb3)).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
            (fun hzU b0 bb0 mb0 ib0 ob0 agb0 => by
              have hnu : verts.idxOf? eu = none := by
                cases h : verts.idxOf? eu with
                | none => rfl
                | some iu =>
                  have := idxOf?_lt_length h
                  simp only [RTerm.eval, ha0_17, ha0_12, h, Option.getD_some] at hzU
                  simp [this] at hzU
              have hU_eq : segsU = [] := by dsimp [segsU]; simp [hnu]
              refine ⟨b0, bb0, ⟨by rw [hU_eq]; exact SliceAt.nil _ _,
                by rw [mb0, ha0_m]; exact MemPresOutside.refl _ _ _,
                by rw [agb0 (uReg rOutP) (by decide), ha0_5, hU_eq]; simp,
                by rw [agb0 (uReg 14) (by decide), ha0_14, hU_eq]; simp,
                ib0.trans ia0, ob0.trans oa0,
                by rw [agb0 (uReg 18) (by decide), ha0_18],
                by rw [agb0 (uReg 22) (by decide), ha0_22],
                fun r hr _ _ => by rw [agb0 (uReg r) r.isLt, aga0 (uReg r) r.isLt, hu6_pres r hr]⟩,
                (ExecV.skip bb0).mono (by omega) le_rfl le_rfl⟩)
        obtain ⟨hslU, hprU, ha1_5, ha1_14, ia1, oa1, ha1_18, ha1_22, ha1_low⟩ := hPa1
        have ha1_12 : a1.regs (uReg 12) = verts.length := by rw [ha1_low 12 (by decide) (by decide) (by decide), h12]
        -- Second half-wire (v)
        obtain ⟨a2, ba2, hPa2, xa2⟩ :=
          rIfNz_execV (cond := .lt (.reg 18) (.reg 12)) (K := 36) ba1 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; and_intros <;> first | exact ba1.1 _ | omega | (split_ifs <;> omega))
            (P := P7)
            (fun hnzV b0 bb0 mb0 ib0 ob0 agb0 => by
              have hltV : (verts.idxOf? ev).getD verts.length < verts.length := by
                simp only [RTerm.eval, ha1_18, ha1_12] at hnzV; by_contra h'; simp [h'] at hnzV
              obtain ⟨iv, hiv⟩ := (hidx_lt ev).mp hltV
              have hV_eq : segsV = [.half iv (em - em / 2)] := by dsimp [segsV, cutHalfLen]; simp [hiv]
              have hb0_22 : b0.regs (uReg 22) = em := by rw [agb0 (uReg 22) (by decide), ha1_22]
              obtain ⟨b1, bb1, mb1, ib1, ob1, rb23, gb1, xb1⟩ :=
                rAssign_execV (dst := 23) (e := .sub (.reg 22) (.div (.reg 22) (.const 2))) bb0 (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
                      exact ⟨⟨bb0.1 _, ⟨⟨bb0.1 _, by omega⟩, (Nat.div_le_self _ _).trans (bb0.1 _)⟩⟩,
                        (Nat.sub_le _ _).trans (bb0.1 _)⟩)
              simp only [RTerm.eval, hb0_22] at rb23
              have hb1_5 : b1.regs (uReg rOutP) = ptr + 4 * segsU.length := by
                rw [gb1 rOutP (by decide), agb0 (uReg rOutP) (by decide), ha1_5]
              have hb1_18 : b1.regs (uReg 18) = iv := by
                rw [gb1 18 (by decide), agb0 (uReg 18) (by decide), ha1_18, hiv]; rfl
              obtain ⟨b2, bb2, bsl2, bpr2, ib2, ob2, hb2_5, gb2, xb2⟩ :=
                rWrite4_execV (rPtr := rOutP) (e0 := .const 1) (e1 := .reg 18) (e2 := .const 0) (e3 := .reg 23)
                  bb1 hb1_5 (by omega) (by omega) trivial trivial trivial
                  (by simp [RTerm.depth]) (by simp [RTerm.depth]) (by simp [RTerm.depth]) (by simp [RTerm.depth])
                  (by simp [RTerm.maxVal]; omega) (by simp [RTerm.maxVal]; exact bb1.1 _)
                  (by simp [RTerm.maxVal]) (by simp [RTerm.maxVal]; exact bb1.1 _)
              simp only [RTerm.eval, hb1_18, rb23] at bsl2
              have hb2_14 : b2.regs (uReg 14) = segCnt + segsU.length := by
                rw [gb2 14 (by decide), gb1 14 (by decide), agb0 (uReg 14) (by decide), ha1_14]
              obtain ⟨b3, bb3, mb3, ib3, ob3, rb14, gb3, xb3⟩ :=
                rAssign_execV (dst := 14) (e := .add (.reg 14) (.const 1)) bb2 (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, hb2_14, max_le_iff]; and_intros <;> omega)
              simp only [RTerm.eval, hb2_14] at rb14
              have hpr_a1_b3 : MemPresOutside a1.mem b3.mem (ptr + 4 * segsU.length) (ptr + 4 * segsU.length + 4) := by
                rw [mb3, ← mb0, ← mb1]; exact bpr2
              refine ⟨b3, bb3, ⟨?_, ?_, ?_, ?_,
                ib3.trans (ib2.trans (ib1.trans (ib0.trans ia1))),
                ob3.trans (ob2.trans (ob1.trans (ob0.trans oa1))),
                fun r hr h5' h14' => by
                  rw [gb3 r h14', gb2 r h5', gb1 r (fun h => by subst h; omega),
                    agb0 (uReg r) r.isLt, ha1_low r hr h5' h14']⟩,
                (xb1.seq (xb2.seq xb3)).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
              · rw [hsegs_split, List.flatMap_append]
                refine (hslU.of_presOutside hpr_a1_b3 (Or.inl (by rw [flatMap_encodeWireSeg_length]))).append ?_
                rw [flatMap_encodeWireSeg_length, hV_eq, mb3]; exact bsl2
              · rw [hsegs_split, List.length_append, hV_eq]; simp only [List.length_singleton]
                exact (hprU.mono le_rfl (by omega)).trans (hpr_a1_b3.mono (by omega) (by omega))
              · rw [gb3 rOutP (by decide), hb2_5, hsegs_split, List.length_append, hV_eq]; simp; omega
              · rw [rb14, hsegs_split, List.length_append, hV_eq]; simp; omega)
            (fun hzV b0 bb0 mb0 ib0 ob0 agb0 => by
              have hnv : verts.idxOf? ev = none := by
                cases h : verts.idxOf? ev with
                | none => rfl
                | some iv =>
                  have := idxOf?_lt_length h
                  simp only [RTerm.eval, ha1_18, ha1_12, h, Option.getD_some] at hzV
                  simp [this] at hzV
              have hV_eq : segsV = [] := by dsimp [segsV]; simp [hnv]
              refine ⟨b0, bb0, ⟨by rw [mb0, hsegs_split, hV_eq, List.append_nil]; exact hslU,
                by rw [mb0, hsegs_split, hV_eq, List.append_nil]; exact hprU,
                by rw [agb0 (uReg rOutP) (by decide), ha1_5, hsegs_split, hV_eq, List.append_nil],
                by rw [agb0 (uReg 14) (by decide), ha1_14, hsegs_split, hV_eq, List.append_nil],
                ib0.trans ia1, ob0.trans oa1,
                fun r hr h5' h14' => by rw [agb0 (uReg r) r.isLt, ha1_low r hr h5' h14']⟩,
                (ExecV.skip bb0).mono (by omega) le_rfl le_rfl⟩)
        exact ⟨a2, ba2, hPa2, (xa1.seq xa2).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
  obtain ⟨hsl7, hpr7, h5_7, h14_7, hi7, ho7, hlow7⟩ := hP7
  exact ⟨u7, bu7, hsl7, hpr7, h5_7, h14_7,
    hi7.trans (iu6.trans (iu5.trans (iu4.trans (iu3.trans (iu2.trans iu1))))),
    ho7.trans (ou6.trans (ou5.trans (ou4.trans (ou3.trans (ou2.trans ou1))))), hlow7,
    (xu1.seq (xu2.seq (xu3.seq (xu4.seq (xu5.seq (xu6.seq xu7)))))).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

/-- Emit `(subsetSegs lenEdges verts T).flatMap encodeWireSeg` starting at `rOutP`,
    updating `rOutP += 4 * segs.length`, setting `r14 = segs.length`, and preserving `r0..r4, r6..r13`! -/
private def progEmitSegsOnly (k_cut : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign 14 (.const 0),
    rFor 15 16 (.load (.const 7)) (progEmitEdgeSegs k_cut)
  ]

private lemma progEmitSegsOnly_execV (k_cut : ℕ)
    {baseLen baseWork ptr Lw h numEdges V M : ℕ}
    {xs : List ℕ} {verts T : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (h5 : s.regs (uReg rOutP) = ptr)
    (h7 : s.regs (uReg rBLen) = baseLen)
    (h12 : s.regs (uReg 12) = verts.length)
    (h13 : s.regs (uReg 13) = T.length)
    (hxs_len : 9 + 3 * numEdges ≤ xs.length)
    (hmem : SliceAt s.mem 0 xs) (hm7 : memRead s.mem 7 = numEdges)
    (hlen : ∀ i < numEdges, memRead s.mem (baseLen + i) = wireLenOfKind Lw h ((decodedEdges xs numEdges).getD i (0, 0, 0)).2.2)
    (hverts : SliceAt s.mem (baseWork + dwOffVerts k_cut) verts)
    (hT : SliceAt s.mem (baseWork + dwOffT k_cut) T)
    (hdisj : xs.length ≤ ptr ∧ baseLen + numEdges ≤ ptr ∧ baseWork + dwWorkSz k_cut ≤ ptr)
    (hverts_le : verts.length ≤ 2 * dwK1 k_cut) (hT_le : T.length ≤ dwK1 k_cut)
    (hseg_cap : (subsetSegs (attachWireLens Lw h (decodedEdges xs numEdges)) verts T).length ≤ 3 * (k_cut + 1))
    (hV : baseWork + dwWorkSz k_cut + ptr + 4 * (3 * (k_cut + 1)) + 30 ≤ V)
    (hM : ptr + 4 * (3 * (k_cut + 1)) + 8 ≤ M) :
    let lenEdges := attachWireLens Lw h (decodedEdges xs numEdges)
    let segs := subsetSegs lenEdges verts T
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      SliceAt s'.mem ptr (segs.flatMap encodeWireSeg) ∧
      MemPresOutside s.mem s'.mem ptr (ptr + 4 * segs.length) ∧
      s'.regs (uReg rOutP) = ptr + 4 * segs.length ∧
      s'.regs (uReg 14) = segs.length ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 14 → r ≠ rOutP → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progEmitSegsOnly k_cut) s s' (numEdges * (48 * verts.length + 16 * T.length + 140) + 10) V M := by
  intro lenEdges segs
  have hlenE : lenEdges.length = numEdges := by dsimp [lenEdges]; rw [attachWireLens_length, decodedEdges_length]
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr14, hag1, hx1⟩ :=
    rAssign_execV (dst := 14) (e := .const 0) hs (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
  simp only [RTerm.eval] at hr14
  let segsPref : ℕ → List WireSeg := fun k => (List.range k).flatMap (edgeSubsetSegs lenEdges verts T)
  have hpref_le : ∀ k ≤ numEdges, (segsPref k).length ≤ segs.length := fun k hk => by
    have hsplit : List.range numEdges = List.range k ++ (List.range (numEdges - k)).map (· + k) := by
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp; exact hik)]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
    have hseg_eq : segs = (List.range numEdges).flatMap (edgeSubsetSegs lenEdges verts T) := by
      rw [← hlenE]; rfl
    rw [hseg_eq, hsplit, List.flatMap_append, List.length_append]
    exact Nat.le_add_right _ _
  let inv : ℕ → RAMState 32 → Prop := fun j st =>
    SliceAt st.mem ptr ((segsPref j).flatMap encodeWireSeg) ∧
    MemPresOutside s.mem st.mem ptr (ptr + 4 * (segsPref j).length) ∧
    st.regs (uReg rOutP) = ptr + 4 * (segsPref j).length ∧
    st.regs (uReg 14) = (segsPref j).length ∧
    st.regs (uReg 15) = j ∧ st.regs (uReg 16) = numEdges ∧
    st.inp = s.inp ∧ st.out = s.out ∧
    (∀ r : UReg, r.val < 14 → r ≠ rOutP → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s2, hb2, hinv2, hx2⟩ :=
    rFor_execV (i := 15) (limReg := 16) (lim := .load (.const 7))
      (K := 48 * verts.length + 16 * T.length + 135) (N := numEdges)
      (by decide) hb1 (by omega) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hb1.memRead_le _⟩)
      (by simp [RTerm.eval, hm1, hm7]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨by simp [segsPref, SliceAt.nil], by rw [hm0, hm1]; exact MemPresOutside.refl _ _ _,
         by rw [hoth0 rOutP (by decide) (by decide), hag1 rOutP (by decide), h5]; simp [segsPref],
         by rw [hoth0 14 (by decide) (by decide), hr14]; rfl, hi_0, hlim0, hi0.trans hi1, ho0.trans ho1,
         fun r hr h5' => by
           rw [hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega),
               hag1 r (fun h => by subst h; omega)]⟩)
      (fun j st hj hbd hinv => by
        obtain ⟨hsl, hpr, h5st, h14st, h15st, h16st, hist, host, hlow⟩ := hinv
        refine ⟨h15st, h16st, ?_⟩
        have hple : (segsPref j).length ≤ 3 * (k_cut + 1) := le_trans (hpref_le j (by omega)) hseg_cap
        have hmem_st : SliceAt st.mem 0 xs := hmem.of_presOutside hpr (Or.inl (by omega))
        have hlen_st : memRead st.mem (baseLen + j) = wireLenOfKind Lw h ((decodedEdges xs numEdges).getD j (0, 0, 0)).2.2 := by
          rw [hpr _ (Or.inl (by omega))]; exact hlen j hj
        have hv_st : SliceAt st.mem (baseWork + dwOffVerts k_cut) verts :=
          hverts.of_presOutside hpr (Or.inl (by dsimp [dwWorkSz, dwOffVerts] at hdisj ⊢; omega))
        have hT_st : SliceAt st.mem (baseWork + dwOffT k_cut) T :=
          hT.of_presOutside hpr (Or.inl (by dsimp [dwWorkSz, dwOffT] at hdisj ⊢; omega))
        obtain ⟨u1, bu1, usl1, upr1, hu1_5, hu1_14, iu1, ou1, gu1, xu1⟩ :=
          progEmitEdgeSegs_execV k_cut hbd
            (by rw [hlow rWork (by decide) (by decide), h3]) h5st
            (by rw [hlow rBLen (by decide) (by decide), h7])
            (by rw [hlow 12 (by decide) (by decide), h12])
            (by rw [hlow 13 (by decide) (by decide), h13]) h14st h15st hj hxs_len
            hmem_st hlen_st hv_st hT_st
            ⟨by omega, by omega, by omega, by omega⟩ (by omega) hverts_le hT_le
        have hnext_p : segsPref (j + 1) = segsPref j ++ edgeSubsetSegs lenEdges verts T j := by
          dsimp only [segsPref]; rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine ⟨u1, bu1, by rw [gu1 15 (by decide) (by decide) (by decide), h15st],
          by rw [gu1 16 (by decide) (by decide) (by decide), h16st], xu1,
          fun stN hmN hiN hoN h15N hothN => ?_⟩
        refine ⟨?_, ?_, ?_, ?_, h15N, by rw [hothN 16 (by decide), gu1 16 (by decide) (by decide) (by decide), h16st],
          hiN.trans (iu1.trans hist), hoN.trans (ou1.trans host),
          fun r hr h5' => by rw [hothN r (fun h => by subst h; omega), gu1 r (by omega) h5' (fun h => by subst h; omega), hlow r hr h5']⟩
        · rw [hmN, hnext_p, List.flatMap_append]
          refine (hsl.of_presOutside upr1 (Or.inl (by rw [flatMap_encodeWireSeg_length]))).append ?_
          rw [flatMap_encodeWireSeg_length]; exact usl1
        · rw [hmN, hnext_p, List.length_append]
          have hsub_eq : edgeSubsetSegs (attachWireLens Lw h (decodedEdges xs numEdges)) verts T j =
              edgeSubsetSegs lenEdges verts T j := rfl
          rw [hsub_eq] at upr1
          exact (hpr.mono le_rfl (by omega)).trans (upr1.mono (by omega) (by omega))
        · rw [hothN rOutP (by decide), hu1_5, hnext_p, List.length_append]; dsimp [lenEdges]; omega
        · rw [hothN 14 (by decide), hu1_14, hnext_p, List.length_append])
  obtain ⟨hsl2, hpr2, h5_2, h14_2, _, _, hi2, ho2, hlow2⟩ := hinv2
  have hfull : segsPref numEdges = segs := by dsimp [segsPref, segs]; rw [← hlenE]; rfl
  rw [hfull] at hsl2 hpr2 h5_2 h14_2
  have hmul : numEdges * (48 * verts.length + 16 * T.length + 135 + 4) ≤
      numEdges * (48 * verts.length + 16 * T.length + 140) := Nat.mul_le_mul_left _ (by omega)
  exact ⟨s2, hb2, hsl2, hpr2, h5_2, h14_2, hi2, ho2, hlow2,
    (hx1.seq hx2).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

/-- `m2` agrees with `m1` everywhere outside workspace `[wLo, wHi)` and output `[oLo, oHi)`. -/
private def MemPresWorkOut (m1 m2 : List ℕ) (wLo wHi oLo oHi : ℕ) : Prop :=
  ∀ addr, (addr < wLo ∨ wHi ≤ addr) → (addr < oLo ∨ oHi ≤ addr) → memRead m2 addr = memRead m1 addr

private lemma MemPresWorkOut.refl (m : List ℕ) (wLo wHi oLo oHi : ℕ) :
    MemPresWorkOut m m wLo wHi oLo oHi := fun _ _ _ => rfl

private lemma MemPresWorkOut.trans {m1 m2 m3 : List ℕ} {wLo wHi oLo oHi : ℕ}
    (h1 : MemPresWorkOut m1 m2 wLo wHi oLo oHi) (h2 : MemPresWorkOut m2 m3 wLo wHi oLo oHi) :
    MemPresWorkOut m1 m3 wLo wHi oLo oHi :=
  fun a hw ho => (h2 a hw ho).trans (h1 a hw ho)

private lemma MemPresWorkOut.mono {m1 m2 : List ℕ} {wLo1 wHi1 oLo1 oHi1 wLo2 wHi2 oLo2 oHi2 : ℕ}
    (h : MemPresWorkOut m1 m2 wLo1 wHi1 oLo1 oHi1)
    (hw1 : wLo2 ≤ wLo1) (hw2 : wHi1 ≤ wHi2) (ho1 : oLo2 ≤ oLo1) (ho2 : oHi1 ≤ oHi2) :
    MemPresWorkOut m1 m2 wLo2 wHi2 oLo2 oHi2 :=
  fun a hw ho => h a (by omega) (by omega)

private lemma MemPresWorkOut.of_work {m1 m2 : List ℕ} {wLo wHi oLo oHi : ℕ}
    (h : MemPresOutside m1 m2 wLo wHi) : MemPresWorkOut m1 m2 wLo wHi oLo oHi :=
  fun a hw _ => h a hw

private lemma MemPresWorkOut.of_out {m1 m2 : List ℕ} {wLo wHi oLo oHi : ℕ}
    (h : MemPresOutside m1 m2 oLo oHi) : MemPresWorkOut m1 m2 wLo wHi oLo oHi :=
  fun a _ ho => h a ho

private lemma SliceAt.of_presWorkOut {m1 m2 : List ℕ} {base wLo wHi oLo oHi : ℕ} {xs : List ℕ}
    (h : SliceAt m1 base xs) (hpr : MemPresWorkOut m1 m2 wLo wHi oLo oHi)
    (hw : base + xs.length ≤ wLo ∨ wHi ≤ base) (ho : base + xs.length ≤ oLo ∨ oHi ≤ base) :
    SliceAt m2 base xs := fun j hj => by
  rw [hpr (base + j) (by omega) (by omega)]; exact h j hj

/-- Emit all `N` star jobs `dwStarJobs N lenEdges`. -/
private def progEmitStarJobs (k_cut : ℕ) : RAMProg 32 :=
  rFor 8 9 (.load (.const 6)) (rSeq [
    rStore (.add (.reg rWork) (.const (dwOffVerts k_cut))) (.reg 8),
    rAssign 12 (.const 1),
    rAssign 13 (.const 0),
    rStore (.add (.reg rWork) (.const slotCntAddr)) (.add (.reg rOutP) (.const 3)),
    rWrite4 rOutP (.const 3) (.const 0) (.const 1) (.const 0),
    progEmitSegsOnly k_cut,
    rStore (.load (.add (.reg rWork) (.const slotCntAddr))) (.reg 14),
    rAssign rNJob (.add (.reg rNJob) (.const 1))
  ])

private lemma progEmitStarJobs_execV (k_cut : ℕ)
    {baseLen baseWork ptr nJobs N Lw h numEdges V M : ℕ}
    {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (h5 : s.regs (uReg rOutP) = ptr)
    (h6 : s.regs (uReg rNJob) = nJobs)
    (h7 : s.regs (uReg rBLen) = baseLen)
    (hxs_len : 9 + 3 * numEdges ≤ xs.length)
    (hmem : SliceAt s.mem 0 xs) (hm6 : memRead s.mem 6 = N) (hm7 : memRead s.mem 7 = numEdges)
    (hlen : ∀ i < numEdges, memRead s.mem (baseLen + i) = wireLenOfKind Lw h ((decodedEdges xs numEdges).getD i (0, 0, 0)).2.2)
    (hdisj : xs.length ≤ baseWork ∧ baseLen + numEdges ≤ baseWork ∧ baseWork + dwWorkSz k_cut ≤ ptr)
    (hdeg3 : ∀ v, ((attachWireLens Lw h (decodedEdges xs numEdges)).filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length ≤ 3)
    (he_ne : ∀ e ∈ attachWireLens Lw h (decodedEdges xs numEdges), e.1 ≠ e.2.1)
    (he_len : ∀ e ∈ attachWireLens Lw h (decodedEdges xs numEdges), e.2.2 ≤ Lw + 3 * h + 1)
    (hV : baseWork + dwWorkSz k_cut + ptr + 16 * N + 4 * (3 * (k_cut + 1)) + nJobs + N + 60 ≤ V)
    (hM : ptr + 16 * N + 4 * (3 * (k_cut + 1)) + 16 ≤ M) :
    let lenEdges := attachWireLens Lw h (decodedEdges xs numEdges)
    let sJobs := dwStarJobs N lenEdges
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      SliceAt s'.mem ptr (encodeJobs sJobs) ∧
      MemPresWorkOut s.mem s'.mem baseWork (baseWork + dwWorkSz k_cut) ptr (ptr + (encodeJobs sJobs).length) ∧
      s'.regs (uReg rOutP) = ptr + (encodeJobs sJobs).length ∧
      s'.regs (uReg rNJob) = nJobs + N ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 8 → r ≠ rOutP → r ≠ rNJob → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progEmitStarJobs k_cut) s s' (N * (numEdges * 200 + 85) + 10) V M := by
  intro lenEdges sJobs
  let starJob : ℕ → DWJob := fun v => { tag := 3, aux := 0, p := 1, segs := subsetSegs lenEdges [v] [] }
  have hstar_seg_le : ∀ v, (subsetSegs lenEdges [v] []).length ≤ 3 := fun v => by
    have hc := (subsetSegs_counts (L := Lw) (h := h) (k_cut := k_cut) (verts := [v]) (T := [])
      (by simp) (by simp) hdeg3 he_ne he_len).1
    simpa using hc
  have hstar_enc_le : ∀ k, (encodeJobs ((List.range k).map starJob)).length ≤ 16 * k := by
    intro k; induction k with
    | zero => simp [encodeJobs]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton]
      unfold encodeJobs; rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append, encodeJob_length]
      have hs3 := hstar_seg_le k; unfold encodeJobs at ih
      have hjk : (starJob k).segs.length ≤ 3 := hs3
      omega
  let inv : ℕ → RAMState 32 → Prop := fun j st =>
    let em := (List.range j).map starJob
    SliceAt st.mem ptr (encodeJobs em) ∧
    MemPresWorkOut s.mem st.mem baseWork (baseWork + dwWorkSz k_cut) ptr (ptr + (encodeJobs em).length) ∧
    st.regs (uReg rOutP) = ptr + (encodeJobs em).length ∧
    st.regs (uReg rNJob) = nJobs + j ∧
    st.regs (uReg 8) = j ∧ st.regs (uReg 9) = N ∧
    st.inp = s.inp ∧ st.out = s.out ∧
    (∀ r : UReg, r.val < 8 → r ≠ rOutP → r ≠ rNJob → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s', hb', hinv', hx'⟩ :=
    rFor_execV (i := 8) (limReg := 9) (lim := .load (.const 6)) (K := numEdges * 200 + 80) (N := N)
      (by decide) hs (by omega) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hs.memRead_le _⟩)
      (by simp [RTerm.eval, hm6]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨by simp [encodeJobs, SliceAt.nil], by rw [hm0]; exact MemPresWorkOut.refl _ _ _ _ _,
         by rw [hoth0 rOutP (by decide) (by decide), h5]; simp [encodeJobs],
         by rw [hoth0 rNJob (by decide) (by decide), h6]; simp, hi_0, hlim0, hi0, ho0,
         fun r hr h5' h6' => hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega)⟩)
      (fun j st hj hbd hinv => by
        obtain ⟨hsl, hpr, h5st, h6st, h8st, h9st, hist, host, hlow⟩ := hinv
        refine ⟨h8st, h9st, ?_⟩
        set em := (List.range j).map starJob
        set curPtr := ptr + (encodeJobs em).length
        have hem_le : (encodeJobs em).length ≤ 16 * j := hstar_enc_le j
        have hst3 : st.regs (uReg rWork) = baseWork := by rw [hlow rWork (by decide) (by decide) (by decide), h3]
        have hst7 : st.regs (uReg rBLen) = baseLen := by rw [hlow rBLen (by decide) (by decide) (by decide), h7]
        -- 1. verts[0] := j
        obtain ⟨u1, bu1, mu1, iu1, ou1, ag1, xu1⟩ :=
          rStore_execV (addr := .add (.reg rWork) (.const (dwOffVerts k_cut))) (val := .reg 8) hbd
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst3, max_le_iff]; and_intros <;> (dsimp [dwWorkSz, dwOffVerts] at hV ⊢; omega))
            (by simp [RTerm.maxVal]; exact hbd.1 _)
            (by simp [RTerm.eval, hst3]; dsimp [dwWorkSz, dwOffVerts] at hdisj hM ⊢; omega)
        simp only [RTerm.eval, hst3, h8st] at mu1
        -- 2. r12 := 1, r13 := 0
        obtain ⟨u2, bu2, mu2, iu2, ou2, ru12, gu2, xu2⟩ :=
          rAssign_execV (dst := 12) (e := .const 1) bu1 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
        obtain ⟨u3, bu3, mu3, iu3, ou3, ru13, gu3, xu3⟩ :=
          rAssign_execV (dst := 13) (e := .const 0) bu2 (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
        have hu3_3 : u3.regs (uReg rWork) = baseWork := by rw [gu3 rWork (by decide), gu2 rWork (by decide), ag1 (uReg rWork) (by decide), hst3]
        have hu3_5 : u3.regs (uReg rOutP) = curPtr := by rw [gu3 rOutP (by decide), gu2 rOutP (by decide), ag1 (uReg rOutP) (by decide), h5st]
        -- 3. slotCntAddr := curPtr + 3
        obtain ⟨u4, bu4, mu4, iu4, ou4, ag4, xu4⟩ :=
          rStore_execV (addr := .add (.reg rWork) (.const slotCntAddr)) (val := .add (.reg rOutP) (.const 3)) bu3
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu3_3, max_le_iff]; and_intros <;> (dsimp [dwWorkSz, slotCntAddr] at hV ⊢; omega))
            (by simp only [RTerm.maxVal, RTerm.eval, hu3_5, max_le_iff]; and_intros <;> omega)
            (by simp [RTerm.eval, hu3_3]; dsimp [dwWorkSz, slotCntAddr] at hdisj hM ⊢; omega)
        simp only [RTerm.eval, hu3_3, hu3_5] at mu4
        have hu4_5 : u4.regs (uReg rOutP) = curPtr := by rw [ag4 (uReg rOutP) (by decide), hu3_5]
        -- 4. write [3, 0, 1, 0] at curPtr, advance rOutP := curPtr + 4
        obtain ⟨u5, bu5, usl5, upr5, iu5, ou5, hu5_5, gu5, xu5⟩ :=
          rWrite4_execV (rPtr := rOutP) (e0 := .const 3) (e1 := .const 0) (e2 := .const 1) (e3 := .const 0)
            bu4 hu4_5 (by omega) (by omega) trivial trivial trivial
            (by simp [RTerm.depth]) (by simp [RTerm.depth]) (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp [RTerm.maxVal]; omega) (by simp [RTerm.maxVal])
            (by simp [RTerm.maxVal]; omega) (by simp [RTerm.maxVal])
        simp only [RTerm.eval] at usl5
        have hpr_st_u4 : MemPresOutside st.mem u4.mem baseWork (baseWork + dwWorkSz k_cut) := by
          rw [mu4, mu3, mu2, mu1]
          exact (MemPresOutside.memWrite_in (by dsimp [dwOffVerts]; omega) (by dsimp [dwWorkSz, dwOffVerts, dwK1]; omega)).trans
            (MemPresOutside.memWrite_in (by dsimp [slotCntAddr]; omega) (by dsimp [dwWorkSz, slotCntAddr]; omega))
        have hpr_s_u5 : MemPresWorkOut s.mem u5.mem baseWork (baseWork + dwWorkSz k_cut) ptr (curPtr + 4) :=
          (hpr.mono le_rfl le_rfl le_rfl (by omega)).trans
            ((MemPresWorkOut.of_work hpr_st_u4).trans (MemPresWorkOut.of_out (upr5.mono (by omega) le_rfl)))
        -- 5. call progEmitSegsOnly k_cut
        have hu5_verts : SliceAt u5.mem (baseWork + dwOffVerts k_cut) [j] := by
          intro idx hidx
          have h0 : idx = 0 := by simp at hidx; omega
          subst h0; simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [upr5 _ (Or.inl (by dsimp [dwWorkSz, dwOffVerts, dwK1] at hdisj ⊢; omega)),
              mu4, memRead_memWrite_ne _ _ _ _ (by dsimp [dwOffVerts, slotCntAddr]; omega),
              mu3, mu2, mu1, memRead_memWrite_self]
        have hu5_pres : ∀ r : UReg, r ≠ rOutP → r ≠ 12 → r ≠ 13 → u5.regs (uReg r) = st.regs (uReg r) := fun r a b c => by
          rw [gu5 r a, ag4 (uReg r) r.isLt, gu3 r c, gu2 r b, ag1 (uReg r) r.isLt]
        obtain ⟨u6, bu6, usl6, upr6, hu6_5, hu6_14, iu6, ou6, gu6, xu6⟩ :=
          progEmitSegsOnly_execV k_cut (verts := [j]) (T := []) (Lw := Lw) (h := h) (numEdges := numEdges) bu5
            (by rw [hu5_pres rWork (by decide) (by decide) (by decide), hst3]) hu5_5
            (by rw [hu5_pres rBLen (by decide) (by decide) (by decide), hst7])
            (by rw [gu5 12 (by decide), ag4 (uReg 12) (by decide), gu3 12 (by decide), ru12]; rfl)
            (by rw [gu5 13 (by decide), ag4 (uReg 13) (by decide), ru13]; rfl)
            hxs_len
            (hmem.of_presWorkOut hpr_s_u5 (Or.inl (by omega)) (Or.inl (by omega)))
            (by rw [hpr_s_u5 7 (Or.inl (by omega)) (Or.inl (by omega)), hm7])
            (fun i hi => by rw [hpr_s_u5 (baseLen + i) (Or.inl (by omega)) (Or.inl (by omega))]; exact hlen i hi)
            hu5_verts (SliceAt.nil _ _) ⟨by omega, by omega, by omega⟩
            (by dsimp [dwK1]; omega) (by simp)
            (by have := hstar_seg_le j; dsimp only [lenEdges] at this; omega)
            (by omega) (by omega)
        -- 6. patch mem[slotCntAddr] := r14
        have hu6_3 : u6.regs (uReg rWork) = baseWork := by
          rw [gu6 rWork (by decide) (by decide), hu5_pres rWork (by decide) (by decide) (by decide), hst3]
        have hu6_cntAddr : memRead u6.mem (baseWork + slotCntAddr) = curPtr + 3 := by
          rw [upr6 _ (Or.inl (by dsimp [dwWorkSz, slotCntAddr] at hdisj ⊢; omega)),
              upr5 _ (Or.inl (by dsimp [dwWorkSz, slotCntAddr] at hdisj ⊢; omega)),
              mu4, memRead_memWrite_self]
        obtain ⟨u7, bu7, mu7, iu7, ou7, ag7, xu7⟩ :=
          rStore_execV (addr := .load (.add (.reg rWork) (.const slotCntAddr))) (val := .reg 14) bu6
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu6_3, hu6_cntAddr, max_le_iff]; and_intros <;> (dsimp [dwWorkSz, slotCntAddr] at hV ⊢; omega))
            (by simp [RTerm.maxVal]; exact bu6.1 _)
            (by simp [RTerm.eval, hu6_3, hu6_cntAddr]; omega)
        simp only [RTerm.eval, hu6_3, hu6_cntAddr, hu6_14] at mu7
        -- 7. rNJob += 1
        have hu7_6 : u7.regs (uReg rNJob) = nJobs + j := by
          rw [ag7 (uReg rNJob) (by decide), gu6 rNJob (by decide) (by decide),
            hu5_pres rNJob (by decide) (by decide) (by decide), h6st]
        obtain ⟨u8, bu8, mu8, iu8, ou8, hu8_6, gu8, xu8⟩ :=
          rAssign_execV (dst := rNJob) (e := .add (.reg rNJob) (.const 1)) bu7 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu7_6, max_le_iff]; and_intros <;> omega)
        simp only [RTerm.eval, hu7_6] at hu8_6
        have hu8_pres : ∀ r : UReg, r.val < 10 → r ≠ rOutP → r ≠ rNJob → u8.regs (uReg r) = st.regs (uReg r) :=
          fun r hr h5' h6' => by
            rw [gu8 r h6', ag7 (uReg r) r.isLt, gu6 r (by omega) h5',
              hu5_pres r h5' (fun h => by subst h; omega) (fun h => by subst h; omega)]
        set segsJ := subsetSegs lenEdges [j] []
        have hlen_segsJ : (subsetSegs (attachWireLens Lw h (decodedEdges xs numEdges)) [j] []).length = segsJ.length := rfl
        have henc_j : encodeJob (starJob j) = [3, 0, 1, segsJ.length] ++ segsJ.flatMap encodeWireSeg := rfl
        have hnext_em : (List.range (j + 1)).map starJob = em ++ [starJob j] := by
          dsimp [em]; rw [List.range_succ, List.map_append, List.map_singleton]
        have hnext_enc : encodeJobs (em ++ [starJob j]) = encodeJobs em ++ encodeJob (starJob j) := by
          unfold encodeJobs; simp
        have hpr_u5_u8 : MemPresOutside u5.mem u8.mem (curPtr + 3) (curPtr + 4 + 4 * segsJ.length) := by
          rw [mu8, mu7]
          exact (upr6.mono (by omega) (by rw [hlen_segsJ])).trans (MemPresOutside.memWrite_in (by omega) (by omega))
        have hpr_st_u8 : MemPresWorkOut st.mem u8.mem baseWork (baseWork + dwWorkSz k_cut)
            curPtr (curPtr + (encodeJob (starJob j)).length) := by
          rw [encodeJob_length]; dsimp only [starJob]
          exact ((MemPresWorkOut.of_work hpr_st_u4).trans
            (MemPresWorkOut.of_out (upr5.mono le_rfl (by omega)))).trans
            (MemPresWorkOut.of_out (hpr_u5_u8.mono (by omega) (by dsimp [segsJ]; omega)))
        have hstep_b : numEdges * (48 * 1 + 16 * 0 + 140) ≤ numEdges * 200 := Nat.mul_le_mul_left _ (by omega)
        refine ⟨u8, bu8, by rw [hu8_pres 8 (by decide) (by decide) (by decide), h8st],
          by rw [hu8_pres 9 (by decide) (by decide) (by decide), h9st],
          (xu1.seq (xu2.seq (xu3.seq (xu4.seq (xu5.seq (xu6.seq (xu7.seq xu8))))))).mono
            (by simp only [RTerm.steps, List.length_singleton, List.length_nil]; omega) le_rfl le_rfl,
          fun stN hmN hiN hoN h8N hothN => ?_⟩
        refine ⟨?_, ?_, ?_, ?_, h8N, by rw [hothN 9 (by decide), hu8_pres 9 (by decide) (by decide) (by decide), h9st],
          hiN.trans (iu8.trans (iu7.trans (iu6.trans (iu5.trans (iu4.trans (iu3.trans (iu2.trans (iu1.trans hist)))))))),
          hoN.trans (ou8.trans (ou7.trans (ou6.trans (ou5.trans (ou4.trans (ou3.trans (ou2.trans (ou1.trans host)))))))),
          fun r hr h5' h6' => by rw [hothN r (fun h => by subst h; omega), hu8_pres r (by omega) h5' h6', hlow r hr h5' h6']⟩
        · rw [hmN, hnext_em, hnext_enc]
          refine (hsl.of_presWorkOut hpr_st_u8 (Or.inr hdisj.2.2) (Or.inl le_rfl)).append ?_
          rw [henc_j]
          have hhd : SliceAt u8.mem curPtr [3, 0, 1, segsJ.length] := by
            intro idx hidx
            rw [mu8, mu7]
            have hi4 : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by simp at hidx; omega
            rcases hi4 with rfl | rfl | rfl | rfl
            · rw [memRead_memWrite_ne _ _ _ _ (by omega), upr6 _ (Or.inl (by omega))]; exact usl5 0 (by simp)
            · rw [memRead_memWrite_ne _ _ _ _ (by omega), upr6 _ (Or.inl (by omega))]; exact usl5 1 (by simp)
            · rw [memRead_memWrite_ne _ _ _ _ (by omega), upr6 _ (Or.inl (by omega))]; exact usl5 2 (by simp)
            · rw [memRead_memWrite_self]; rfl
          refine hhd.append ?_
          rw [mu8, mu7]
          have hwr : MemPresOutside u6.mem (memWrite u6.mem (curPtr + 3) segsJ.length) (curPtr + 3) (curPtr + 4) :=
            MemPresOutside.memWrite_in (by omega) (by omega)
          exact usl6.of_presOutside hwr (Or.inr le_rfl)
        · rw [hmN, hnext_em, hnext_enc, List.length_append]
          exact (hpr.mono le_rfl le_rfl le_rfl (by omega)).trans (hpr_st_u8.mono le_rfl le_rfl (by omega) (by omega))
        · rw [hothN rOutP (by decide), gu8 rOutP (by decide), ag7 (uReg rOutP) (by decide), hu6_5,
            hnext_em, hnext_enc, List.length_append, encodeJob_length, hlen_segsJ]; dsimp [curPtr, starJob, segsJ]; omega
        · rw [hothN rNJob (by decide), hu8_6]; omega)
  obtain ⟨hsl, hpr, h5', h6', _, _, hi', ho', hlow'⟩ := hinv'
  have hmulN : N * (numEdges * 200 + 80 + 4) ≤ N * (numEdges * 200 + 85) := Nat.mul_le_mul_left _ (by omega)
  exact ⟨s', hb', hsl, hpr, h5', h6', hi', ho', hlow', hx'.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

/-! ## Section 8: Phase 5 — Connected-Subset Enumeration & `dwMobiusJobs` Emitter -/

private lemma LayerAt.of_presOutside {m1 m2 : List ℕ} {base k_cut m a b : ℕ} {layer : List (List ℕ)}
    (hL : LayerAt m1 base k_cut m layer) (hm : m ≤ dwK1 k_cut)
    (hpr : MemPresOutside m1 m2 a b)
    (hdisj : base + dwLaySz k_cut ≤ a ∨ b ≤ base) :
    LayerAt m2 base k_cut m layer := by
  refine ⟨hL.1, fun idx hidx => ?_⟩
  obtain ⟨hlen, hsl⟩ := hL.2 idx hidx
  refine ⟨hlen, hsl.of_presOutside hpr ?_⟩
  rcases hdisj with h1 | h2
  · left
    have hL1 := hL.1
    have hmul : (idx + 1) * dwK1 k_cut ≤ dwCLay k_cut * dwK1 k_cut := Nat.mul_le_mul_right _ (by omega)
    have hstep : idx * dwK1 k_cut + (layer[idx]'hidx).length ≤ (idx + 1) * dwK1 k_cut := by
      rw [hlen, Nat.add_mul, Nat.one_mul]; omega
    dsimp only [dwLaySz] at h1; omega
  · right; omega

private lemma LayerAt.of_mem_eq {m1 m2 : List ℕ} {base k_cut m : ℕ} {layer : List (List ℕ)}
    (hL : LayerAt m1 base k_cut m layer) (hm : m ≤ dwK1 k_cut)
    (heq : ∀ a, base ≤ a → a < base + dwLaySz k_cut → memRead m2 a = memRead m1 a) :
    LayerAt m2 base k_cut m layer := by
  refine ⟨hL.1, fun idx hidx => ?_⟩
  obtain ⟨hlen, hsl⟩ := hL.2 idx hidx
  refine ⟨hlen, fun j hj => ?_⟩
  have hL1 := hL.1
  have hmul : (idx + 1) * dwK1 k_cut ≤ dwCLay k_cut * dwK1 k_cut := Nat.mul_le_mul_right _ (by omega)
  have hlt : base + idx * dwK1 k_cut + j < base + dwLaySz k_cut := by
    dsimp only [dwLaySz]
    have : idx * dwK1 k_cut + j < (idx + 1) * dwK1 k_cut := by rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  rw [heq _ (by omega) hlt]
  exact hsl j hj

private def rawVertsOf (edges : List (ℕ × ℕ × ℕ)) (S : List ℕ) : List ℕ :=
  S.flatMap fun eIdx =>
    let e := edges.getD eIdx (0, 0, 0)
    [e.1, e.2.1]

private lemma rawVertsOf_length (edges : List (ℕ × ℕ × ℕ)) (S : List ℕ) :
    (rawVertsOf edges S).length = 2 * S.length := by
  induction S with
  | nil => rfl
  | cons a rest ih => simp [rawVertsOf] at ih ⊢; omega

private lemma rawVertsOf_attachWireLens (Lw h : ℕ) (edges : List (ℕ × ℕ × ℕ)) (S : List ℕ) :
    rawVertsOf (attachWireLens Lw h edges) S = rawVertsOf edges S := by
  unfold rawVertsOf
  refine List.flatMap_congr fun eIdx _ => ?_
  by_cases hi : eIdx < edges.length
  · rw [List.getD_eq_getElem _ _ (by rw [attachWireLens_length]; exact hi),
        List.getD_eq_getElem _ _ hi, attachWireLens_getElem Lw h edges hi]
  · rw [List.getD_eq_default _ _ (by rw [attachWireLens_length]; omega),
        List.getD_eq_default _ _ (by omega)]

private lemma subsetVerts_eq_rawVertsOf_dedup (edges : List (ℕ × ℕ × ℕ)) (S : List ℕ) :
    subsetVerts edges S = (rawVertsOf edges S).dedup := rfl

private lemma dedupPrefix_length_le (xs : List ℕ) (k : ℕ) : (dedupPrefix xs k).length ≤ k := by
  induction k with
  | zero => simp [dedupPrefix]
  | succ k ih => rw [dedupPrefix_succ, List.length_append]; split_ifs <;> simp <;> omega

private lemma maskPrefix_length_le (S : List ℕ) (mask k : ℕ) : (maskPrefix S mask k).length ≤ k := by
  induction k with
  | zero => simp [maskPrefix]
  | succ k ih => rw [maskPrefix_succ, List.length_append]; split_ifs <;> simp <;> omega

private def progBuildRawVerts (k_cut : ℕ) : RAMProg 32 :=
  rFor 16 17 (.reg 15) (rSeq [
    rAssign 18 (.load (.add (.reg 14) (.reg 16))),
    rStore (.add (.add (.reg rWork) (.const (dwOffRawV k_cut))) (.mul (.const 2) (.reg 16)))
           (.load (.add (.const 9) (.mul (.const 3) (.reg 18)))),
    rStore (.add (.add (.reg rWork) (.const (dwOffRawV k_cut))) (.add (.mul (.const 2) (.reg 16)) (.const 1)))
           (.load (.add (.const 10) (.mul (.const 3) (.reg 18))))
  ])

private lemma progBuildRawVerts_execV (k_cut : ℕ)
    {baseWork sBase numEdges V M : ℕ} {xs S : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (h14 : s.regs (uReg 14) = sBase)
    (h15 : s.regs (uReg 15) = S.length)
    (hxs_len : 9 + 3 * numEdges ≤ xs.length)
    (hmem : SliceAt s.mem 0 xs)
    (hS : SliceAt s.mem sBase S)
    (hS_lt : ∀ e ∈ S, e < numEdges)
    (hS_le : S.length ≤ dwK1 k_cut)
    (hdisj : xs.length ≤ baseWork + dwOffRawV k_cut ∧ sBase + S.length ≤ baseWork + dwOffRawV k_cut)
    (hV : baseWork + dwWorkSz k_cut + 20 ≤ V)
    (hM : baseWork + dwWorkSz k_cut ≤ M) :
    let edges := decodedEdges xs numEdges
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      SliceAt s'.mem (baseWork + dwOffRawV k_cut) (rawVertsOf edges S) ∧
      MemPresOutside s.mem s'.mem (baseWork + dwOffRawV k_cut) (baseWork + dwOffVerts k_cut) ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 16 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progBuildRawVerts k_cut) s s' (S.length * 40 + 10) V M := by
  intro edges
  let inv : ℕ → RAMState 32 → Prop := fun j st =>
    SliceAt st.mem (baseWork + dwOffRawV k_cut) (rawVertsOf edges (S.take j)) ∧
    MemPresOutside s.mem st.mem (baseWork + dwOffRawV k_cut) (baseWork + dwOffVerts k_cut) ∧
    st.regs (uReg 16) = j ∧ st.regs (uReg 17) = S.length ∧
    st.inp = s.inp ∧ st.out = s.out ∧
    (∀ r : UReg, r.val < 16 → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s', hb', hinv', hx'⟩ :=
    rFor_execV (i := 16) (limReg := 17) (lim := .reg 15) (K := 36) (N := S.length)
      (by decide) hs (by dsimp [dwWorkSz, dwK1] at hV ⊢; omega) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]; exact hs.1 _) (by simp [RTerm.eval, h15]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨by simp [rawVertsOf, SliceAt.nil], by rw [hm0]; exact MemPresOutside.refl _ _ _,
         hi_0, hlim0, hi0, ho0, fun r hr => hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega)⟩)
      (fun j st hj hbd hinv => by
        obtain ⟨hsl, hpr, h16st, h17st, hist, host, hlow⟩ := hinv
        refine ⟨h16st, h17st, ?_⟩
        have hst3 : st.regs (uReg rWork) = baseWork := by rw [hlow rWork (by decide), h3]
        have hst14 : st.regs (uReg 14) = sBase := by rw [hlow 14 (by decide), h14]
        set eIdx := S[j]'hj
        have heIdx_lt : eIdx < numEdges := hS_lt eIdx (List.getElem_mem hj)
        have hread_e : memRead st.mem (sBase + j) = eIdx := by
          rw [hpr _ (Or.inl (by omega))]; exact hS j hj
        have hdec := decodedEdges_getElem xs numEdges eIdx heIdx_lt
        have he_getD : edges.getD eIdx (0, 0, 0) =
            (xs.getD (9 + 3 * eIdx) 0, xs.getD (9 + 3 * eIdx + 1) 0, xs.getD (9 + 3 * eIdx + 2) 0) := by
          rw [List.getD_eq_getElem _ _ (by rw [decodedEdges_length]; exact heIdx_lt)]; exact hdec
        have hm_u : memRead st.mem (9 + 3 * eIdx) = xs.getD (9 + 3 * eIdx) 0 := by
          rw [hpr _ (Or.inl (by omega))]; simpa only [Nat.zero_add] using hmem.getD (by omega : 9 + 3 * eIdx < xs.length)
        have hm_v : memRead st.mem (10 + 3 * eIdx) = xs.getD (9 + 3 * eIdx + 1) 0 := by
          rw [hpr _ (Or.inl (by omega)), show 10 + 3 * eIdx = 9 + 3 * eIdx + 1 by omega]
          simpa only [Nat.zero_add] using hmem.getD (by omega : 9 + 3 * eIdx + 1 < xs.length)
        obtain ⟨u1, bu1, mu1, iu1, ou1, ru18, gu1, xu1⟩ :=
          rAssign_execV (dst := 18) (e := .load (.add (.reg 14) (.reg 16))) hbd (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst14, h16st, max_le_iff]
                and_intros <;> first | exact hbd.memRead_le _ | (dsimp [dwWorkSz, dwOffRawV] at hV hdisj ⊢; omega))
        have hu1_18 : u1.regs (uReg 18) = eIdx := by rw [ru18]; simp only [RTerm.eval, hst14, h16st, hread_e]
        have hu1_3 : u1.regs (uReg rWork) = baseWork := by rw [gu1 rWork (by decide), hst3]
        have hu1_16 : u1.regs (uReg 16) = j := by rw [gu1 16 (by decide), h16st]
        obtain ⟨u2, bu2, mu2, iu2, ou2, ag2, xu2⟩ :=
          rStore_execV
            (addr := .add (.add (.reg rWork) (.const (dwOffRawV k_cut))) (.mul (.const 2) (.reg 16)))
            (val := .load (.add (.const 9) (.mul (.const 3) (.reg 18)))) bu1
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu1_3, hu1_16, max_le_iff]
                and_intros <;> (dsimp [dwWorkSz, dwOffRawV, dwK1] at hV hS_le ⊢; omega))
            (by simp only [RTerm.maxVal, RTerm.eval, hu1_18, max_le_iff]
                and_intros <;> first | exact bu1.memRead_le _ | (dsimp [dwWorkSz, dwOffRawV] at hV hdisj ⊢; omega))
            (by simp only [RTerm.eval, hu1_3, hu1_16]; dsimp [dwWorkSz, dwOffRawV, dwK1] at hM hS_le ⊢; omega)
        simp only [RTerm.eval, hu1_3, hu1_16, hu1_18, mu1, hm_u] at mu2
        have hu2_3 : u2.regs (uReg rWork) = baseWork := by rw [ag2 (uReg rWork) (by decide), hu1_3]
        have hu2_16 : u2.regs (uReg 16) = j := by rw [ag2 (uReg 16) (by decide), hu1_16]
        have hu2_18 : u2.regs (uReg 18) = eIdx := by rw [ag2 (uReg 18) (by decide), hu1_18]
        have hu2_mv : memRead u2.mem (10 + 3 * eIdx) = xs.getD (9 + 3 * eIdx + 1) 0 := by
          rw [mu2, memRead_memWrite_ne _ _ _ _ (by omega), hm_v]
        obtain ⟨u3, bu3, mu3, iu3, ou3, ag3, xu3⟩ :=
          rStore_execV
            (addr := .add (.add (.reg rWork) (.const (dwOffRawV k_cut))) (.add (.mul (.const 2) (.reg 16)) (.const 1)))
            (val := .load (.add (.const 10) (.mul (.const 3) (.reg 18)))) bu2
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu2_3, hu2_16, max_le_iff]
                and_intros <;> (dsimp [dwWorkSz, dwOffRawV, dwK1] at hV hS_le ⊢; omega))
            (by simp only [RTerm.maxVal, RTerm.eval, hu2_18, max_le_iff]
                and_intros <;> first | exact bu2.memRead_le _ | (dsimp [dwWorkSz, dwOffRawV] at hV hdisj ⊢; omega))
            (by simp only [RTerm.eval, hu2_3, hu2_16]; dsimp [dwWorkSz, dwOffRawV, dwK1] at hM hS_le ⊢; omega)
        simp only [RTerm.eval, hu2_3, hu2_16, hu2_18, hu2_mv] at mu3
        have hu3_pres : ∀ r : UReg, r.val < 18 → u3.regs (uReg r) = st.regs (uReg r) := fun r hr => by
          rw [ag3 (uReg r) r.isLt, ag2 (uReg r) r.isLt, gu1 r (fun h => by subst h; omega)]
        have hpr_step : MemPresOutside st.mem u3.mem (baseWork + dwOffRawV k_cut + 2 * j) (baseWork + dwOffRawV k_cut + 2 * j + 2) := by
          rw [mu3, mu2]
          exact (MemPresOutside.memWrite_in (by omega) (by omega)).trans
            (MemPresOutside.memWrite_in (by omega) (by omega))
        have hpr_raw : MemPresOutside st.mem u3.mem (baseWork + dwOffRawV k_cut) (baseWork + dwOffVerts k_cut) :=
          hpr_step.mono (by omega) (by dsimp [dwOffRawV, dwOffVerts, dwK1] at hS_le ⊢; omega)
        have hraw_succ : rawVertsOf edges (S.take (j + 1)) =
            rawVertsOf edges (S.take j) ++ [xs.getD (9 + 3 * eIdx) 0, xs.getD (9 + 3 * eIdx + 1) 0] := by
          unfold rawVertsOf
          rw [List.take_succ_eq_append_getElem hj, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil]
          have : S[j]'hj = eIdx := rfl
          rw [this, he_getD]
        have hlen_raw : (rawVertsOf edges (S.take j)).length = 2 * j := by
          rw [rawVertsOf_length, List.length_take_of_le (by omega)]
        refine ⟨u3, bu3, by rw [hu3_pres 16 (by decide), h16st], by rw [hu3_pres 17 (by decide), h17st],
          (xu1.seq (xu2.seq xu3)).mono (by simp [RTerm.steps]) le_rfl le_rfl,
          fun stN hmN hiN hoN h16N hothN => ?_⟩
        refine ⟨?_, hpr.trans (by rw [hmN]; exact hpr_raw), h16N,
          by rw [hothN 17 (by decide), hu3_pres 17 (by decide), h17st],
          hiN.trans (iu3.trans (iu2.trans (iu1.trans hist))),
          hoN.trans (ou3.trans (ou2.trans (ou1.trans host))),
          fun r hr => by rw [hothN r (fun h => by subst h; omega), hu3_pres r (by omega), hlow r hr]⟩
        rw [hmN, hraw_succ]
        refine (hsl.of_presOutside hpr_step (Or.inl (by rw [hlen_raw]))).append ?_
        rw [hlen_raw]
        intro idx hidx
        rw [mu3, mu2]
        have hi2 : idx = 0 ∨ idx = 1 := by simp at hidx; omega
        rcases hi2 with rfl | rfl
        · simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_self]
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          rw [show baseWork + dwOffRawV k_cut + 2 * j + 1 = baseWork + dwOffRawV k_cut + (2 * j + 1) by omega,
              memRead_memWrite_self])
  obtain ⟨hsl, hpr, _, _, hi', ho', hlow'⟩ := hinv'
  rw [List.take_length] at hsl
  exact ⟨s', hb', hsl, hpr, hi', ho', hlow', hx'.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

private def progDedupVerts (k_cut : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign 12 (.const 0),
    rAssign 16 (.mul (.const 2) (.reg 15)),
    rFor 17 18 (.reg 16) (rSeq [
      rAssign 19 (.load (.add (.add (.reg rWork) (.const (dwOffRawV k_cut))) (.reg 17))),
      rAssign 20 (.const 0),
      rAssign 23 (.add (.add (.reg rWork) (.const (dwOffRawV k_cut))) (.add (.reg 17) (.const 1))),
      rFor 21 22 (.sub (.sub (.reg 18) (.reg 17)) (.const 1)) (
        rIfNz (.eq (.load (.add (.reg 23) (.reg 21))) (.reg 19))
          (rAssign 20 (.const 1)) .skip),
      rIfNz (.eq (.reg 20) (.const 0)) (rSeq [
        rStore (.add (.add (.reg rWork) (.const (dwOffVerts k_cut))) (.reg 12)) (.reg 19),
        rAssign 12 (.add (.reg 12) (.const 1))
      ]) .skip
    ])
  ]

private lemma progDedupVerts_execV (k_cut : ℕ)
    {baseWork m V M : ℕ} {rawV : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (h15 : s.regs (uReg 15) = m)
    (hraw : SliceAt s.mem (baseWork + dwOffRawV k_cut) rawV)
    (hraw_len : rawV.length = 2 * m)
    (hm : m ≤ dwK1 k_cut)
    (hV : baseWork + dwWorkSz k_cut + 20 ≤ V)
    (hM : baseWork + dwWorkSz k_cut ≤ M) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      SliceAt s'.mem (baseWork + dwOffVerts k_cut) rawV.dedup ∧
      MemPresOutside s.mem s'.mem (baseWork + dwOffVerts k_cut) (baseWork + dwOffT k_cut) ∧
      s'.regs (uReg 12) = rawV.dedup.length ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 16 → r ≠ 12 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progDedupVerts k_cut) s s' ((2 * m) * ((2 * m) * 16 + 60) + 20) V M := by
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr12, hag1, hx1⟩ :=
    rAssign_execV (dst := 12) (e := .const 0) hs (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
  simp only [RTerm.eval] at hr12
  have hs1_15 : s1.regs (uReg 15) = m := by rw [hag1 15 (by decide), h15]
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr16, hag2, hx2⟩ :=
    rAssign_execV (dst := 16) (e := .mul (.const 2) (.reg 15)) hb1 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs1_15, max_le_iff]
          and_intros <;> (dsimp [dwWorkSz, dwK1] at hV hm ⊢; omega))
  simp only [RTerm.eval, hs1_15] at hr16
  have hs2_m : s2.mem = s.mem := hm2.trans hm1
  have hs2_12 : s2.regs (uReg 12) = 0 := by rw [hag2 12 (by decide), hr12]
  have hs2_low : ∀ r : UReg, r.val < 16 → r ≠ 12 → s2.regs (uReg r) = s.regs (uReg r) := fun r hr h12' => by
    rw [hag2 r (fun h => by subst h; omega), hag1 r h12']
  let inv : ℕ → RAMState 32 → Prop := fun j st =>
    SliceAt st.mem (baseWork + dwOffVerts k_cut) (dedupPrefix rawV j) ∧
    MemPresOutside s.mem st.mem (baseWork + dwOffVerts k_cut) (baseWork + dwOffT k_cut) ∧
    st.regs (uReg 12) = (dedupPrefix rawV j).length ∧
    st.regs (uReg 17) = j ∧ st.regs (uReg 18) = 2 * m ∧
    st.inp = s.inp ∧ st.out = s.out ∧
    (∀ r : UReg, r.val < 16 → r ≠ 12 → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s3, hb3, hinv3, hx3⟩ :=
    rFor_execV (i := 17) (limReg := 18) (lim := .reg 16) (K := (2 * m) * 16 + 50) (N := 2 * m)
      (by decide) hb2 (by dsimp [dwWorkSz, dwK1] at hV hm ⊢; omega) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]; exact hb2.1 _) (by simp [RTerm.eval, hr16]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨by simp [dedupPrefix, SliceAt.nil], by rw [hm0, hs2_m]; exact MemPresOutside.refl _ _ _,
         by rw [hoth0 12 (by decide) (by decide), hs2_12]; rfl, hi_0, hlim0,
         hi0.trans (hi2.trans hi1), ho0.trans (ho2.trans ho1),
         fun r hr h12' => by
           rw [hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega), hs2_low r hr h12']⟩)
      (fun j st hj hbd hinv => by
        obtain ⟨hsl, hpr, h12st, h17st, h18st, hist, host, hlow⟩ := hinv
        refine ⟨h17st, h18st, ?_⟩
        have hst3 : st.regs (uReg rWork) = baseWork := by rw [hlow rWork (by decide) (by decide), h3]
        have hj_raw : j < rawV.length := by omega
        have hraw_st : SliceAt st.mem (baseWork + dwOffRawV k_cut) rawV :=
          hraw.of_presOutside hpr (Or.inl (by dsimp [dwOffRawV, dwOffVerts, dwK1] at hraw_len hm ⊢; omega))
        set x := rawV.getD j 0
        have hread_x : memRead st.mem (baseWork + dwOffRawV k_cut + j) = x := hraw_st.getD hj_raw
        obtain ⟨u1, bu1, mu1, iu1, ou1, ru19, gu1, xu1⟩ :=
          rAssign_execV (dst := 19) (e := .load (.add (.add (.reg rWork) (.const (dwOffRawV k_cut))) (.reg 17)))
            hbd (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst3, h17st, max_le_iff]
                and_intros <;> first | exact hbd.memRead_le _ | (dsimp [dwWorkSz, dwOffRawV, dwK1] at hV hm ⊢; omega))
        have hu1_19 : u1.regs (uReg 19) = x := by rw [ru19]; simp only [RTerm.eval, hst3, h17st, hread_x]
        obtain ⟨u2, bu2, mu2, iu2, ou2, ru20, gu2, xu2⟩ :=
          rAssign_execV (dst := 20) (e := .const 0) bu1 (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
        simp only [RTerm.eval] at ru20
        have hu2_3 : u2.regs (uReg rWork) = baseWork := by rw [gu2 rWork (by decide), gu1 rWork (by decide), hst3]
        have hu2_17 : u2.regs (uReg 17) = j := by rw [gu2 17 (by decide), gu1 17 (by decide), h17st]
        have hu2_18 : u2.regs (uReg 18) = 2 * m := by rw [gu2 18 (by decide), gu1 18 (by decide), h18st]
        obtain ⟨u3, bu3, mu3, iu3, ou3, ru23, gu3, xu3⟩ :=
          rAssign_execV (dst := 23)
            (e := .add (.add (.reg rWork) (.const (dwOffRawV k_cut))) (.add (.reg 17) (.const 1))) bu2
            (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu2_3, hu2_17, max_le_iff]
                and_intros <;> (dsimp [dwWorkSz, dwOffRawV, dwK1] at hV hm ⊢; omega))
        simp only [RTerm.eval, hu2_3, hu2_17] at ru23
        have hu3_m : u3.mem = st.mem := mu3.trans (mu2.trans mu1)
        have hu3_17 : u3.regs (uReg 17) = j := by rw [gu3 17 (by decide), hu2_17]
        have hu3_18 : u3.regs (uReg 18) = 2 * m := by rw [gu3 18 (by decide), hu2_18]
        have hu3_19 : u3.regs (uReg 19) = x := by rw [gu3 19 (by decide), gu2 19 (by decide), hu1_19]
        have hu3_20 : u3.regs (uReg 20) = 0 := by rw [gu3 20 (by decide), ru20]
        have hu3_pres : ∀ r : UReg, r.val < 19 → u3.regs (uReg r) = st.regs (uReg r) := fun r hr => by
          rw [gu3 r (fun h => by subst h; omega), gu2 r (fun h => by subst h; omega), gu1 r (fun h => by subst h; omega)]
        set rem := 2 * m - j - 1
        have hrem_eq : rawV.length - (j + 1) = rem := by omega
        -- Inner duplicate check loop `d = 0 .. rem - 1`
        let invDup : ℕ → RAMState 32 → Prop := fun d z =>
          z.mem = st.mem ∧ z.inp = u3.inp ∧ z.out = u3.out ∧
          z.regs (uReg 21) = d ∧ z.regs (uReg 22) = rem ∧
          z.regs (uReg 20) = (if (List.range d).any (fun k => decide (rawV.getD (j + 1 + k) 0 = x)) = true then 1 else 0) ∧
          (∀ r : UReg, r ≠ 20 → r ≠ 21 → r ≠ 22 → z.regs (uReg r) = u3.regs (uReg r))
        obtain ⟨u4, bu4, hinv4, xu4⟩ :=
          rFor_execV (i := 21) (limReg := 22) (lim := .sub (.sub (.reg 18) (.reg 17)) (.const 1)) (K := 12) (N := rem)
            (by decide) bu3 (by dsimp [dwWorkSz, dwK1] at hV hm ⊢; omega) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu3_17, hu3_18, max_le_iff]
                and_intros <;> (dsimp [dwWorkSz, dwK1] at hV hm ⊢; omega))
            (by simp only [RTerm.eval, hu3_17, hu3_18, rem]) (inv := invDup)
            (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
              ⟨hm0.trans hu3_m, hi0, ho0, hi_0, hlim0,
               by rw [hoth0 20 (by decide) (by decide), hu3_20]; simp,
               fun r _ h21' h22' => hoth0 r h21' h22'⟩)
            (fun d z hd hbdz hiz => by
              obtain ⟨hmz, hiz_i, hiz_o, h21z, h22z, h20z, hothz⟩ := hiz
              refine ⟨h21z, h22z, ?_⟩
              have hz19 : z.regs (uReg 19) = x := by rw [hothz 19 (by decide) (by decide) (by decide), hu3_19]
              have hz23 : z.regs (uReg 23) = baseWork + dwOffRawV k_cut + (j + 1) := by
                rw [hothz 23 (by decide) (by decide) (by decide), ru23]
              have hread_d : memRead z.mem (baseWork + dwOffRawV k_cut + (j + 1) + d) = rawV.getD (j + 1 + d) 0 := by
                rw [hmz, Nat.add_assoc]; exact hraw_st.getD (by omega)
              have hany_succ : (List.range (d + 1)).any (fun k => decide (rawV.getD (j + 1 + k) 0 = x)) =
                  ((List.range d).any (fun k => decide (rawV.getD (j + 1 + k) 0 = x)) ||
                    decide (rawV.getD (j + 1 + d) 0 = x)) := by
                rw [List.range_succ, List.any_append]; simp
              let PD : RAMState 32 → Prop := fun w =>
                w.mem = z.mem ∧ w.inp = z.inp ∧ w.out = z.out ∧
                w.regs (uReg 20) = (if (List.range (d + 1)).any (fun k => decide (rawV.getD (j + 1 + k) 0 = x)) = true then 1 else 0) ∧
                (∀ r : UReg, r ≠ 20 → w.regs (uReg r) = z.regs (uReg r))
              obtain ⟨w1, bw1, hPw1, xw1⟩ :=
                rIfNz_execV (cond := .eq (.load (.add (.reg 23) (.reg 21))) (.reg 19)) (K := 2) hbdz
                  (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, hz23, h21z, max_le_iff]
                      and_intros <;> first | exact hbdz.1 _ | exact hbdz.memRead_le _ |
                        (dsimp [dwWorkSz, dwOffRawV, dwK1] at hV hm ⊢; omega) | (split_ifs <;> omega))
                  (P := PD)
                  (fun hnz t0 bt0 mt0 it0 ot0 agt0 => by
                    have heq : rawV.getD (j + 1 + d) 0 = x := by
                      simp only [RTerm.eval, hz23, h21z, hz19, hread_d] at hnz
                      split_ifs at hnz with h <;> [exact h; omega]
                    obtain ⟨t1, bt1, mt1, it1, ot1, rt1, gt1, xt1⟩ :=
                      rAssign_execV (dst := 20) (e := .const 1) bt0 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
                    refine ⟨t1, bt1, ⟨mt1.trans mt0, it1.trans it0, ot1.trans ot0, ?_,
                      fun r hr => by rw [gt1 r hr, agt0 (uReg r) r.isLt]⟩, xt1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
                    rw [rt1, RTerm.eval, hany_succ, heq]; simp)
                  (fun hz t0 bt0 mt0 it0 ot0 agt0 => by
                    have hne : rawV.getD (j + 1 + d) 0 ≠ x := by
                      simp only [RTerm.eval, hz23, h21z, hz19, hread_d] at hz
                      intro h; simp only [h, ↓reduceIte] at hz; omega
                    refine ⟨t0, bt0, ⟨mt0, it0, ot0, ?_, fun r _ => agt0 (uReg r) r.isLt⟩,
                      (ExecV.skip bt0).mono (by omega) le_rfl le_rfl⟩
                    rw [agt0 (uReg 20) (by decide), h20z, hany_succ]
                    simp only [hne, decide_false, Bool.or_false])
              obtain ⟨mw1, iw1, ow1, rw1, gw1⟩ := hPw1
              refine ⟨w1, bw1, by rw [gw1 21 (by decide), h21z], by rw [gw1 22 (by decide), h22z],
                xw1.mono (by simp [RTerm.steps]) le_rfl le_rfl,
                fun stN hmN hiN hoN h21N hothN =>
                  ⟨hmN.trans (mw1.trans hmz), hiN.trans (iw1.trans hiz_i), hoN.trans (ow1.trans hiz_o),
                   h21N, by rw [hothN 22 (by decide), gw1 22 (by decide), h22z],
                   by rw [hothN 20 (by decide), rw1],
                   fun r h20' h21' h22' => by rw [hothN r h21', gw1 r h20', hothz r h20' h21' h22']⟩⟩)
        obtain ⟨hu4_m, hu4_i, hu4_o, _, _, hu4_20, hu4_oth⟩ := hinv4
        have hu4_pres : ∀ r : UReg, r.val < 19 → u4.regs (uReg r) = st.regs (uReg r) := fun r hr => by
          rw [hu4_oth r (fun h => by subst h; omega) (fun h => by subst h; omega) (fun h => by subst h; omega),
              hu3_pres r hr]
        have hu4_19 : u4.regs (uReg 19) = x := by rw [hu4_oth 19 (by decide) (by decide) (by decide), hu3_19]
        have hlen_dp : (dedupPrefix rawV j).length ≤ j := dedupPrefix_length_le rawV j
        -- Conditional append to `verts`
        let P5 : RAMState 32 → Prop := fun z =>
          SliceAt z.mem (baseWork + dwOffVerts k_cut) (dedupPrefix rawV (j + 1)) ∧
          MemPresOutside st.mem z.mem (baseWork + dwOffVerts k_cut) (baseWork + dwOffT k_cut) ∧
          z.regs (uReg 12) = (dedupPrefix rawV (j + 1)).length ∧
          z.inp = u4.inp ∧ z.out = u4.out ∧
          (∀ r : UReg, r.val < 19 → r ≠ 12 → z.regs (uReg r) = st.regs (uReg r))
        obtain ⟨u5, bu5, hP5, xu5⟩ :=
          rIfNz_execV (cond := .eq (.reg 20) (.const 0)) (K := 14) bu4 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
                and_intros <;> first | exact bu4.1 _ | omega | (split_ifs <;> omega))
            (P := P5)
            (fun hnz t0 bt0 mt0 it0 ot0 agt0 => by
              have hnodup : (List.range rem).any (fun k => decide (rawV.getD (j + 1 + k) 0 = x)) = false := by
                simp only [RTerm.eval, hu4_20] at hnz
                cases h : (List.range rem).any (fun k => decide (rawV.getD (j + 1 + k) 0 = x))
                · rfl
                · simp only [h, ↓reduceIte, Nat.one_ne_zero] at hnz; omega
              have ht0_3 : t0.regs (uReg rWork) = baseWork := by rw [agt0 (uReg rWork) (by decide), hu4_pres rWork (by decide), hst3]
              have ht0_12 : t0.regs (uReg 12) = (dedupPrefix rawV j).length := by rw [agt0 (uReg 12) (by decide), hu4_pres 12 (by decide), h12st]
              have ht0_19 : t0.regs (uReg 19) = x := by rw [agt0 (uReg 19) (by decide), hu4_19]
              obtain ⟨t1, bt1, mt1, it1, ot1, ag1, xt1⟩ :=
                rStore_execV (addr := .add (.add (.reg rWork) (.const (dwOffVerts k_cut))) (.reg 12)) (val := .reg 19)
                  bt0 (by simp [RTerm.depth]) (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, ht0_3, ht0_12, max_le_iff]
                      and_intros <;> (dsimp [dwWorkSz, dwOffVerts, dwK1] at hV hm ⊢; omega))
                  (by simp [RTerm.maxVal]; exact bt0.1 _)
                  (by simp only [RTerm.eval, ht0_3, ht0_12]; dsimp [dwWorkSz, dwOffVerts, dwK1] at hM hm ⊢; omega)
              simp only [RTerm.eval, ht0_3, ht0_12, ht0_19] at mt1
              have ht1_12 : t1.regs (uReg 12) = (dedupPrefix rawV j).length := by rw [ag1 (uReg 12) (by decide), ht0_12]
              obtain ⟨t2, bt2, mt2, it2, ot2, rt2, gt2, xt2⟩ :=
                rAssign_execV (dst := 12) (e := .add (.reg 12) (.const 1)) bt1 (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, ht1_12, max_le_iff]
                      and_intros <;> (dsimp [dwWorkSz, dwK1] at hV hm ⊢; omega))
              simp only [RTerm.eval, ht1_12] at rt2
              have hdp_succ : dedupPrefix rawV (j + 1) = dedupPrefix rawV j ++ [x] := by
                rw [dedupPrefix_succ, hrem_eq]; simp only [x, hnodup, Bool.false_eq_true, ↓reduceIte]
              have hpr_one : MemPresOutside st.mem t2.mem
                  (baseWork + dwOffVerts k_cut + (dedupPrefix rawV j).length)
                  (baseWork + dwOffVerts k_cut + (dedupPrefix rawV j).length + 1) := by
                rw [mt2, mt1, mt0, hu4_m]; exact MemPresOutside.memWrite_in le_rfl (by omega)
              refine ⟨t2, bt2, ⟨?_, hpr_one.mono (by omega) (by dsimp [dwOffVerts, dwOffT, dwK1] at hm ⊢; omega),
                by rw [rt2, hdp_succ, List.length_append, List.length_singleton],
                it2.trans (it1.trans it0), ot2.trans (ot1.trans ot0),
                fun r hr h12' => by rw [gt2 r h12', ag1 (uReg r) r.isLt, agt0 (uReg r) r.isLt, hu4_pres r hr]⟩,
                (xt1.seq xt2).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
              rw [hdp_succ]
              refine (hsl.of_presOutside hpr_one (Or.inl le_rfl)).append ?_
              intro idx hidx
              have h0 : idx = 0 := by simp at hidx; omega
              subst h0; simp only [Nat.add_zero, List.getElem_cons_zero]
              rw [mt2, mt1, memRead_memWrite_self])
            (fun hz t0 bt0 mt0 it0 ot0 agt0 => by
              have hdup : (List.range rem).any (fun k => decide (rawV.getD (j + 1 + k) 0 = x)) = true := by
                simp only [RTerm.eval, hu4_20] at hz
                cases h : (List.range rem).any (fun k => decide (rawV.getD (j + 1 + k) 0 = x))
                · simp only [h, Bool.false_eq_true, ↓reduceIte] at hz; omega
                · rfl
              have hdp_succ : dedupPrefix rawV (j + 1) = dedupPrefix rawV j := by
                rw [dedupPrefix_succ, hrem_eq]; simp only [x, hdup, ↓reduceIte, List.append_nil]
              refine ⟨t0, bt0, ⟨by rw [mt0, hu4_m, hdp_succ]; exact hsl,
                by rw [mt0, hu4_m]; exact MemPresOutside.refl _ _ _,
                by rw [agt0 (uReg 12) (by decide), hu4_pres 12 (by decide), h12st, hdp_succ],
                it0, ot0, fun r hr _ => by rw [agt0 (uReg r) r.isLt, hu4_pres r hr]⟩,
                (ExecV.skip bt0).mono (by omega) le_rfl le_rfl⟩)
        obtain ⟨hsl5, hpr5, h12_5, iu5, ou5, hpres5⟩ := hP5
        have hrem_mul : rem * 16 ≤ (2 * m) * 16 := Nat.mul_le_mul_right _ (by omega)
        refine ⟨u5, bu5, by rw [hpres5 17 (by decide) (by decide), h17st],
          by rw [hpres5 18 (by decide) (by decide), h18st],
          (xu1.seq (xu2.seq (xu3.seq (xu4.seq xu5)))).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl,
          fun stN hmN hiN hoN h17N hothN =>
            ⟨by rw [hmN]; exact hsl5, hpr.trans (by rw [hmN]; exact hpr5),
             by rw [hothN 12 (by decide), h12_5], h17N,
             by rw [hothN 18 (by decide), hpres5 18 (by decide) (by decide), h18st],
             hiN.trans (iu5.trans (hu4_i.trans (iu3.trans (iu2.trans (iu1.trans hist))))),
             hoN.trans (ou5.trans (hu4_o.trans (ou3.trans (ou2.trans (ou1.trans host))))),
             fun r hr h12' => by rw [hothN r (fun h => by subst h; omega), hpres5 r (by omega) h12', hlow r hr h12']⟩⟩)
  obtain ⟨hsl3, hpr3, h12_3, _, _, hi3, ho3, hlow3⟩ := hinv3
  rw [← hraw_len, dedupPrefix_full] at hsl3 h12_3
  have hmul : (2 * m) * ((2 * m) * 16 + 50 + 4) ≤ (2 * m) * ((2 * m) * 16 + 60) := Nat.mul_le_mul_left _ (by omega)
  exact ⟨s3, hb3, hsl3, hpr3, h12_3, hi3, ho3, hlow3,
    (hx1.seq (hx2.seq hx3)).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

private def progBuildT (k_cut : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign 13 (.const 0),
    rAssign 16 (.reg 10),
    rFor 17 18 (.reg 15) (rSeq [
      rIfNz (.mod (.reg 16) (.const 2)) (rSeq [
        rStore (.add (.add (.reg rWork) (.const (dwOffT k_cut))) (.reg 13))
               (.load (.add (.reg 14) (.reg 17))),
        rAssign 13 (.add (.reg 13) (.const 1))
      ]) .skip,
      rAssign 16 (.div (.reg 16) (.const 2))
    ])
  ]

private lemma progBuildT_execV (k_cut : ℕ)
    {baseWork mask sBase V M : ℕ} {S : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (h10 : s.regs (uReg 10) = mask)
    (h14 : s.regs (uReg 14) = sBase)
    (h15 : s.regs (uReg 15) = S.length)
    (hS : SliceAt s.mem sBase S)
    (hS_le : S.length ≤ dwK1 k_cut)
    (hsBase_disj : sBase + S.length ≤ baseWork + dwOffT k_cut)
    (hV : baseWork + dwWorkSz k_cut + 20 ≤ V)
    (hM : baseWork + dwWorkSz k_cut ≤ M) :
    let T := subseqByMask S mask
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      SliceAt s'.mem (baseWork + dwOffT k_cut) T ∧
      MemPresOutside s.mem s'.mem (baseWork + dwOffT k_cut) (baseWork + dwWorkSz k_cut) ∧
      s'.regs (uReg 13) = T.length ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 16 → r ≠ 13 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progBuildT k_cut) s s' (S.length * 32 + 15) V M := by
  intro T
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr13, hag1, hx1⟩ :=
    rAssign_execV (dst := 13) (e := .const 0) hs (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
  simp only [RTerm.eval] at hr13
  have hs1_10 : s1.regs (uReg 10) = mask := by rw [hag1 10 (by decide), h10]
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr16, hag2, hx2⟩ :=
    rAssign_execV (dst := 16) (e := .reg 10) hb1 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hb1.1 _)
  simp only [RTerm.eval, hs1_10] at hr16
  have hs2_m : s2.mem = s.mem := hm2.trans hm1
  have hs2_13 : s2.regs (uReg 13) = 0 := by rw [hag2 13 (by decide), hr13]
  have hs2_15 : s2.regs (uReg 15) = S.length := by rw [hag2 15 (by decide), hag1 15 (by decide), h15]
  have hs2_low : ∀ r : UReg, r.val < 16 → r ≠ 13 → s2.regs (uReg r) = s.regs (uReg r) := fun r hr h13' => by
    rw [hag2 r (fun h => by subst h; omega), hag1 r h13']
  let inv : ℕ → RAMState 32 → Prop := fun j st =>
    SliceAt st.mem (baseWork + dwOffT k_cut) (maskPrefix S mask j) ∧
    MemPresOutside s.mem st.mem (baseWork + dwOffT k_cut) (baseWork + dwWorkSz k_cut) ∧
    st.regs (uReg 13) = (maskPrefix S mask j).length ∧
    st.regs (uReg 16) = mask / 2 ^ j ∧
    st.regs (uReg 17) = j ∧ st.regs (uReg 18) = S.length ∧
    st.inp = s.inp ∧ st.out = s.out ∧
    (∀ r : UReg, r.val < 16 → r ≠ 13 → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s3, hb3, hinv3, hx3⟩ :=
    rFor_execV (i := 17) (limReg := 18) (lim := .reg 15) (K := 28) (N := S.length)
      (by decide) hb2 (by dsimp [dwWorkSz, dwK1] at hV hS_le ⊢; omega) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]; exact hb2.1 _) (by simp [RTerm.eval, hs2_15]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨by simp [maskPrefix, SliceAt.nil], by rw [hm0, hs2_m]; exact MemPresOutside.refl _ _ _,
         by rw [hoth0 13 (by decide) (by decide), hs2_13]; rfl,
         by rw [hoth0 16 (by decide) (by decide), hr16]; simp, hi_0, hlim0,
         hi0.trans (hi2.trans hi1), ho0.trans (ho2.trans ho1),
         fun r hr h13' => by
           rw [hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega), hs2_low r hr h13']⟩)
      (fun j st hj hbd hinv => by
        obtain ⟨hsl, hpr, h13st, h16st, h17st, h18st, hist, host, hlow⟩ := hinv
        refine ⟨h17st, h18st, ?_⟩
        have hst3 : st.regs (uReg rWork) = baseWork := by rw [hlow rWork (by decide) (by decide), h3]
        have hst14 : st.regs (uReg 14) = sBase := by rw [hlow 14 (by decide) (by decide), h14]
        have hread_S : memRead st.mem (sBase + j) = S.getD j 0 := by
          rw [hpr _ (Or.inl (by omega))]; exact hS.getD hj
        have hmp_le : (maskPrefix S mask j).length ≤ j := maskPrefix_length_le S mask j
        let P1 : RAMState 32 → Prop := fun z =>
          SliceAt z.mem (baseWork + dwOffT k_cut) (maskPrefix S mask (j + 1)) ∧
          MemPresOutside st.mem z.mem (baseWork + dwOffT k_cut) (baseWork + dwWorkSz k_cut) ∧
          z.regs (uReg 13) = (maskPrefix S mask (j + 1)).length ∧
          z.inp = st.inp ∧ z.out = st.out ∧
          (∀ r : UReg, r ≠ 13 → z.regs (uReg r) = st.regs (uReg r))
        obtain ⟨u1, bu1, hP1, xu1⟩ :=
          rIfNz_execV (cond := .mod (.reg 16) (.const 2)) (K := 15) hbd (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
                exact ⟨⟨hbd.1 _, by omega⟩, (Nat.mod_le _ _).trans (hbd.1 _)⟩)
            (P := P1)
            (fun hnz t0 bt0 mt0 it0 ot0 agt0 => by
              have hbit1 : (mask / 2 ^ j) % 2 = 1 := by simp only [RTerm.eval, h16st] at hnz; omega
              have ht0_3 : t0.regs (uReg rWork) = baseWork := by rw [agt0 (uReg rWork) (by decide), hst3]
              have ht0_13 : t0.regs (uReg 13) = (maskPrefix S mask j).length := by rw [agt0 (uReg 13) (by decide), h13st]
              have ht0_14 : t0.regs (uReg 14) = sBase := by rw [agt0 (uReg 14) (by decide), hst14]
              have ht0_17 : t0.regs (uReg 17) = j := by rw [agt0 (uReg 17) (by decide), h17st]
              obtain ⟨t1, bt1, mt1, it1, ot1, ag1, xt1⟩ :=
                rStore_execV (addr := .add (.add (.reg rWork) (.const (dwOffT k_cut))) (.reg 13))
                  (val := .load (.add (.reg 14) (.reg 17))) bt0 (by simp [RTerm.depth]) (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, ht0_3, ht0_13, max_le_iff]
                      and_intros <;> (dsimp [dwWorkSz, dwOffT, dwK1] at hV hS_le ⊢; omega))
                  (by simp only [RTerm.maxVal, RTerm.eval, ht0_14, ht0_17, max_le_iff]
                      and_intros <;> first | exact bt0.memRead_le _ |
                        (dsimp [dwWorkSz, dwOffT, dwK1] at hV hsBase_disj ⊢; omega))
                  (by simp only [RTerm.eval, ht0_3, ht0_13]; dsimp [dwWorkSz, dwOffT, dwK1] at hM hS_le ⊢; omega)
              simp only [RTerm.eval, ht0_3, ht0_13, ht0_14, ht0_17, mt0, hread_S] at mt1
              have ht1_13 : t1.regs (uReg 13) = (maskPrefix S mask j).length := by rw [ag1 (uReg 13) (by decide), ht0_13]
              obtain ⟨t2, bt2, mt2, it2, ot2, rt2, gt2, xt2⟩ :=
                rAssign_execV (dst := 13) (e := .add (.reg 13) (.const 1)) bt1 (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, ht1_13, max_le_iff]
                      and_intros <;> (dsimp [dwWorkSz, dwK1] at hV hS_le ⊢; omega))
              simp only [RTerm.eval, ht1_13] at rt2
              have hmp_succ : maskPrefix S mask (j + 1) = maskPrefix S mask j ++ [S.getD j 0] := by
                rw [maskPrefix_succ]; simp only [hbit1, ↓reduceIte]
              have hpr_one : MemPresOutside st.mem t2.mem
                  (baseWork + dwOffT k_cut + (maskPrefix S mask j).length)
                  (baseWork + dwOffT k_cut + (maskPrefix S mask j).length + 1) := by
                rw [mt2, mt1]; exact MemPresOutside.memWrite_in le_rfl (by omega)
              refine ⟨t2, bt2, ⟨?_, hpr_one.mono (by omega) (by dsimp [dwWorkSz, dwOffT, dwK1] at hS_le ⊢; omega),
                by rw [rt2, hmp_succ, List.length_append, List.length_singleton],
                it2.trans (it1.trans it0), ot2.trans (ot1.trans ot0),
                fun r hr => by rw [gt2 r hr, ag1 (uReg r) r.isLt, agt0 (uReg r) r.isLt]⟩,
                (xt1.seq xt2).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
              rw [hmp_succ]
              refine (hsl.of_presOutside hpr_one (Or.inl le_rfl)).append ?_
              intro idx hidx
              have h0 : idx = 0 := by simp at hidx; omega
              subst h0; simp only [Nat.add_zero, List.getElem_cons_zero]
              rw [mt2, mt1, memRead_memWrite_self])
            (fun hz t0 bt0 mt0 it0 ot0 agt0 => by
              have hbit0 : (mask / 2 ^ j) % 2 ≠ 1 := by simp only [RTerm.eval, h16st] at hz; omega
              have hmp_succ : maskPrefix S mask (j + 1) = maskPrefix S mask j := by
                rw [maskPrefix_succ]; simp only [hbit0, ↓reduceIte, List.append_nil]
              refine ⟨t0, bt0, ⟨by rw [mt0, hmp_succ]; exact hsl,
                by rw [mt0]; exact MemPresOutside.refl _ _ _,
                by rw [agt0 (uReg 13) (by decide), h13st, hmp_succ],
                it0, ot0, fun r _ => agt0 (uReg r) r.isLt⟩,
                (ExecV.skip bt0).mono (by omega) le_rfl le_rfl⟩)
        obtain ⟨hsl1, hpr1, h13_1, iu1, ou1, gu1⟩ := hP1
        have hu1_16 : u1.regs (uReg 16) = mask / 2 ^ j := by rw [gu1 16 (by decide), h16st]
        obtain ⟨u2, bu2, mu2, iu2, ou2, ru16, gu2, xu2⟩ :=
          rAssign_execV (dst := 16) (e := .div (.reg 16) (.const 2)) bu1 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
                exact ⟨⟨bu1.1 _, by omega⟩, (Nat.div_le_self _ _).trans (bu1.1 _)⟩)
        have hu2_16 : u2.regs (uReg 16) = mask / 2 ^ (j + 1) := by
          rw [ru16]; simp only [RTerm.eval, hu1_16, pow_succ, Nat.div_div_eq_div_mul]
        refine ⟨u2, bu2, by rw [gu2 17 (by decide), gu1 17 (by decide), h17st],
          by rw [gu2 18 (by decide), gu1 18 (by decide), h18st],
          (xu1.seq xu2).mono (by simp [RTerm.steps]) le_rfl le_rfl,
          fun stN hmN hiN hoN h17N hothN =>
            ⟨by rw [hmN, mu2]; exact hsl1, hpr.trans (by rw [hmN, mu2]; exact hpr1),
             by rw [hothN 13 (by decide), gu2 13 (by decide), h13_1],
             by rw [hothN 16 (by decide), hu2_16], h17N,
             by rw [hothN 18 (by decide), gu2 18 (by decide), gu1 18 (by decide), h18st],
             hiN.trans (iu2.trans (iu1.trans hist)), hoN.trans (ou2.trans (ou1.trans host)),
             fun r hr h13' => by
               rw [hothN r (fun h => by subst h; omega), gu2 r (fun h => by subst h; omega), gu1 r h13', hlow r hr h13']⟩⟩)
  obtain ⟨hsl3, hpr3, h13_3, _, _, _, hi3, ho3, hlow3⟩ := hinv3
  rw [maskPrefix_full] at hsl3 h13_3
  exact ⟨s3, hb3, hsl3, hpr3, h13_3, hi3, ho3, hlow3,
    (hx1.seq (hx2.seq hx3)).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

private def dwOneMobiusSteps (k_cut numEdges : ℕ) : ℕ :=
  numEdges * (64 * k_cut + 190) + 32 * k_cut + 100

private def progEmitOneMobiusJob (k_cut : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign 14 (.add (.add (.reg rWork) (.const dwOffBufA)) (.mul (.reg 8) (.const (dwK1 k_cut)))),
    rAssign 15 (.add (.load (.add (.reg rWork) (.const slotR))) (.const 1)),
    progBuildT k_cut,
    rAssign 16 (.add (.const 4) (.mod (.sub (.reg 15) (.reg 13)) (.const 2))),
    rAssign 17 (.sub (.const (k_cut + 1)) (.reg 12)),
    rStore (.add (.reg rWork) (.const slotCntAddr)) (.add (.reg rOutP) (.const 3)),
    rWrite4 rOutP (.reg 16) (.reg 17) (.reg 12) (.const 0),
    progEmitSegsOnly k_cut,
    rStore (.load (.add (.reg rWork) (.const slotCntAddr))) (.reg 14),
    rAssign rNJob (.add (.reg rNJob) (.const 1))
  ]

private lemma progEmitOneMobiusJob_execV (k_cut : ℕ)
    {baseLen baseWork ptr nJobs sIdx mask r Lw h numEdges V M : ℕ}
    {xs S : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (h5 : s.regs (uReg rOutP) = ptr)
    (h6 : s.regs (uReg rNJob) = nJobs)
    (h7 : s.regs (uReg rBLen) = baseLen)
    (h8 : s.regs (uReg 8) = sIdx)
    (h10 : s.regs (uReg 10) = mask)
    (h12 : s.regs (uReg 12) = (subsetVerts (attachWireLens Lw h (decodedEdges xs numEdges)) S).length)
    (hxs_len : 9 + 3 * numEdges ≤ xs.length)
    (hmem : SliceAt s.mem 0 xs) (hm7 : memRead s.mem 7 = numEdges)
    (hmSlotR : memRead s.mem (baseWork + slotR) = r)
    (hlen : ∀ i < numEdges, memRead s.mem (baseLen + i) = wireLenOfKind Lw h ((decodedEdges xs numEdges).getD i (0, 0, 0)).2.2)
    (hS : SliceAt s.mem (baseWork + dwOffBufA + sIdx * dwK1 k_cut) S)
    (hverts : SliceAt s.mem (baseWork + dwOffVerts k_cut) (subsetVerts (attachWireLens Lw h (decodedEdges xs numEdges)) S))
    (hsIdx_lt : sIdx < dwCLay k_cut)
    (hS_len : S.length = r + 1) (hr_lt : r < k_cut)
    (hp_le : (subsetVerts (attachWireLens Lw h (decodedEdges xs numEdges)) S).length ≤ k_cut + 1)
    (hseg_cap : (subsetSegs (attachWireLens Lw h (decodedEdges xs numEdges))
      (subsetVerts (attachWireLens Lw h (decodedEdges xs numEdges)) S) (subseqByMask S mask)).length ≤ 3 * (k_cut + 1))
    (hdisj : xs.length ≤ baseWork ∧ baseLen + numEdges ≤ baseWork ∧ baseWork + dwWorkSz k_cut ≤ ptr)
    (hV : baseWork + dwWorkSz k_cut + ptr + 4 * (3 * (k_cut + 1)) + nJobs + 40 ≤ V)
    (hM : ptr + 4 * (3 * (k_cut + 1)) + 16 ≤ M) :
    let lenEdges := attachWireLens Lw h (decodedEdges xs numEdges)
    let verts := subsetVerts lenEdges S
    let T := subseqByMask S mask
    let job : DWJob := {
      tag := if (S.length - T.length) % 2 = 0 then 4 else 5,
      aux := k_cut + 1 - verts.length,
      p := verts.length,
      segs := subsetSegs lenEdges verts T }
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      SliceAt s'.mem ptr (encodeJob job) ∧
      MemPresWorkOut s.mem s'.mem baseWork (baseWork + dwWorkSz k_cut) ptr (ptr + (encodeJob job).length) ∧
      (∀ a, baseWork ≤ a → a < baseWork + dwOffT k_cut → a ≠ baseWork + slotCntAddr → memRead s'.mem a = memRead s.mem a) ∧
      s'.regs (uReg rOutP) = ptr + (encodeJob job).length ∧
      s'.regs (uReg rNJob) = nJobs + 1 ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 13 → r ≠ rOutP → r ≠ rNJob → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progEmitOneMobiusJob k_cut) s s' (dwOneMobiusSteps k_cut numEdges) V M := by
  intro lenEdges verts T job
  set sBase := baseWork + dwOffBufA + sIdx * dwK1 k_cut
  have hCL_le_Sz : dwCLay k_cut ≤ dwLaySz k_cut := Nat.le_mul_of_pos_right _ (by dsimp [dwK1]; omega)
  have hsBase_hi : sBase + S.length ≤ baseWork + dwOffBufB k_cut := by
    dsimp only [sBase, dwOffBufB, dwLaySz]
    have hmul : (sIdx + 1) * dwK1 k_cut ≤ dwCLay k_cut * dwK1 k_cut := Nat.mul_le_mul_right _ (by omega)
    have hstep : sIdx * dwK1 k_cut + S.length ≤ (sIdx + 1) * dwK1 k_cut := by
      rw [Nat.add_mul, Nat.one_mul]; dsimp [dwK1]; omega
    dsimp [dwOffBufA]; omega
  -- 1. r14 := sBase
  obtain ⟨u1, bu1, mu1, iu1, ou1, ru14, gu1, xu1⟩ :=
    rAssign_execV (dst := 14)
      (e := .add (.add (.reg rWork) (.const dwOffBufA)) (.mul (.reg 8) (.const (dwK1 k_cut)))) hs
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, h3, h8, max_le_iff]
          dsimp only [sBase] at hsBase_hi
          and_intros <;> (dsimp [dwWorkSz, dwOffBufB, dwOffBufA, dwK1] at hsBase_hi hV ⊢; omega))
  have hu1_14 : u1.regs (uReg 14) = sBase := by rw [ru14]; simp only [RTerm.eval, h3, h8, sBase]
  have hu1_3 : u1.regs (uReg rWork) = baseWork := by rw [gu1 rWork (by decide), h3]
  -- 2. r15 := r + 1 (= S.length)
  obtain ⟨u2, bu2, mu2, iu2, ou2, ru15, gu2, xu2⟩ :=
    rAssign_execV (dst := 15) (e := .add (.load (.add (.reg rWork) (.const slotR))) (.const 1)) bu1
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu1_3, mu1, hmSlotR, max_le_iff]
          and_intros <;> (dsimp [dwWorkSz, slotR, dwK1] at hV hr_lt ⊢; omega))
  have hu2_15 : u2.regs (uReg 15) = S.length := by rw [ru15]; simp only [RTerm.eval, hu1_3, mu1, hmSlotR, hS_len]
  have hu2_m : u2.mem = s.mem := mu2.trans mu1
  have hu2_low : ∀ r : UReg, r.val < 14 → u2.regs (uReg r) = s.regs (uReg r) := fun r hr => by
    rw [gu2 r (fun h => by subst h; omega), gu1 r (fun h => by subst h; omega)]
  -- 3. progBuildT
  obtain ⟨u3, bu3, usl3, upr3, hu3_13, iu3, ou3, gu3, xu3⟩ :=
    progBuildT_execV k_cut bu2
      (by rw [hu2_low rWork (by decide), h3])
      (by rw [hu2_low 10 (by decide), h10])
      (by rw [gu2 14 (by decide), hu1_14]) hu2_15
      (by rw [hu2_m]; exact hS)
      (by dsimp [dwK1]; omega)
      (by dsimp [dwOffBufB, dwOffT] at hsBase_hi ⊢; omega)
      (by omega) (by omega)
  have hu3_15 : u3.regs (uReg 15) = S.length := by rw [gu3 15 (by decide) (by decide), hu2_15]
  have hu3_12 : u3.regs (uReg 12) = verts.length := by rw [gu3 12 (by decide) (by decide), hu2_low 12 (by decide), h12]
  have hT_le : (subseqByMask S mask).length ≤ S.length := subseqByMask_length_le S mask
  have hp_le' : verts.length ≤ k_cut + 1 := hp_le
  -- 4. r16 := tag, r17 := aux
  obtain ⟨u4, bu4, mu4, iu4, ou4, ru16, gu4, xu4⟩ :=
    rAssign_execV (dst := 16) (e := .add (.const 4) (.mod (.sub (.reg 15) (.reg 13)) (.const 2))) bu3
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu3_15, hu3_13, max_le_iff]
          and_intros <;> (dsimp [dwWorkSz, dwK1] at hV hr_lt hS_len ⊢; omega))
  have hu4_16 : u4.regs (uReg 16) = job.tag := by
    rw [ru16]; simp only [RTerm.eval, hu3_15, hu3_13, job, T]; split_ifs with h' <;> omega
  have hu4_12 : u4.regs (uReg 12) = verts.length := by rw [gu4 12 (by decide), hu3_12]
  obtain ⟨u5, bu5, mu5, iu5, ou5, ru17, gu5, xu5⟩ :=
    rAssign_execV (dst := 17) (e := .sub (.const (k_cut + 1)) (.reg 12)) bu4 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu4_12, max_le_iff]
          and_intros <;> (dsimp [dwWorkSz, dwK1] at hV ⊢; omega))
  have hu5_17 : u5.regs (uReg 17) = job.aux := by rw [ru17]; simp only [RTerm.eval, hu4_12, job]
  have hu5_3 : u5.regs (uReg rWork) = baseWork := by rw [gu5 rWork (by decide), gu4 rWork (by decide), gu3 rWork (by decide) (by decide), hu2_low rWork (by decide), h3]
  have hu5_5 : u5.regs (uReg rOutP) = ptr := by rw [gu5 rOutP (by decide), gu4 rOutP (by decide), gu3 rOutP (by decide) (by decide), hu2_low rOutP (by decide), h5]
  -- 5. slotCntAddr := ptr + 3
  obtain ⟨u6, bu6, mu6, iu6, ou6, ag6, xu6⟩ :=
    rStore_execV (addr := .add (.reg rWork) (.const slotCntAddr)) (val := .add (.reg rOutP) (.const 3)) bu5
      (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu5_3, max_le_iff]; and_intros <;> (dsimp [dwWorkSz, slotCntAddr] at hV ⊢; omega))
      (by simp only [RTerm.maxVal, RTerm.eval, hu5_5, max_le_iff]; and_intros <;> omega)
      (by simp only [RTerm.eval, hu5_3]; dsimp [dwWorkSz, slotCntAddr] at hdisj hM ⊢; omega)
  simp only [RTerm.eval, hu5_3, hu5_5] at mu6
  have hu6_5 : u6.regs (uReg rOutP) = ptr := by rw [ag6 (uReg rOutP) (by decide), hu5_5]
  have hu6_16 : u6.regs (uReg 16) = job.tag := by rw [ag6 (uReg 16) (by decide), gu5 16 (by decide), hu4_16]
  have hu6_17 : u6.regs (uReg 17) = job.aux := by rw [ag6 (uReg 17) (by decide), hu5_17]
  have hu6_12 : u6.regs (uReg 12) = verts.length := by rw [ag6 (uReg 12) (by decide), gu5 12 (by decide), hu4_12]
  -- 6. rWrite4 [tag, aux, p, 0]
  obtain ⟨u7, bu7, usl7, upr7, iu7, ou7, hu7_5, gu7, xu7⟩ :=
    rWrite4_execV (rPtr := rOutP) (e0 := .reg 16) (e1 := .reg 17) (e2 := .reg 12) (e3 := .const 0)
      bu6 hu6_5 (by omega) (by omega) trivial trivial trivial
      (by simp [RTerm.depth]) (by simp [RTerm.depth]) (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]; exact bu6.1 _) (by simp [RTerm.maxVal]; exact bu6.1 _)
      (by simp [RTerm.maxVal]; exact bu6.1 _) (by simp [RTerm.maxVal])
  simp only [RTerm.eval, hu6_16, hu6_17, hu6_12] at usl7
  have hu6_low : ∀ r : UReg, r.val < 13 → u6.regs (uReg r) = s.regs (uReg r) := fun r hr => by
    rw [ag6 (uReg r) r.isLt, gu5 r (fun h => by subst h; omega), gu4 r (fun h => by subst h; omega),
        gu3 r (by omega) (fun h => by subst h; omega), hu2_low r (by omega)]
  have hpr_s_u3_work : MemPresOutside s.mem u3.mem baseWork (baseWork + dwWorkSz k_cut) := by
    rw [← hu2_m]; exact upr3.mono (by dsimp [dwOffT]; omega) le_rfl
  have hpr_s_u6_work : MemPresOutside s.mem u6.mem baseWork (baseWork + dwWorkSz k_cut) := by
    rw [mu6, mu5, mu4]
    exact hpr_s_u3_work.trans
      (MemPresOutside.memWrite_in (by dsimp [slotCntAddr]; omega) (by dsimp [dwWorkSz, slotCntAddr]; omega))
  have hpr_s_u7_wo : MemPresWorkOut s.mem u7.mem baseWork (baseWork + dwWorkSz k_cut) ptr (ptr + 4) :=
    (MemPresWorkOut.of_work hpr_s_u6_work).trans (MemPresWorkOut.of_out upr7)
  have hu7_lowT : ∀ a, baseWork ≤ a → a < baseWork + dwOffT k_cut → a ≠ baseWork + slotCntAddr →
      memRead u7.mem a = memRead s.mem a := fun a ha1 ha2 hne => by
    rw [upr7 a (Or.inl (by dsimp [dwWorkSz, dwOffT] at ha2 hdisj ⊢; omega)),
        mu6, memRead_memWrite_ne _ _ _ _ hne, mu5, mu4, upr3 a (Or.inl ha2), hu2_m]
  have hu7_verts : SliceAt u7.mem (baseWork + dwOffVerts k_cut) verts := fun idx hidx => by
    rw [hu7_lowT _ (by dsimp [dwOffVerts]; omega)
      (by dsimp [dwOffVerts, dwOffT, dwK1] at hp_le' ⊢; omega)
      (by dsimp [dwOffVerts, slotCntAddr]; omega)]
    exact hverts idx hidx
  have hu7_T : SliceAt u7.mem (baseWork + dwOffT k_cut) T := fun idx hidx => by
    dsimp only [T] at hidx
    rw [upr7 _ (Or.inl (by dsimp [dwWorkSz, dwOffT, dwK1] at hdisj hT_le hS_len hr_lt ⊢; omega)),
        mu6, memRead_memWrite_ne _ _ _ _ (by dsimp [dwOffT, slotCntAddr]; omega), mu5, mu4]
    exact usl3 idx hidx
  -- 7. progEmitSegsOnly
  obtain ⟨u8, bu8, usl8, upr8, hu8_5, hu8_14, iu8, ou8, gu8, xu8⟩ :=
    progEmitSegsOnly_execV k_cut (verts := verts) (T := T) (Lw := Lw) (h := h) (numEdges := numEdges) bu7
      (by rw [gu7 rWork (by decide), hu6_low rWork (by decide), h3]) hu7_5
      (by rw [gu7 rBLen (by decide), hu6_low rBLen (by decide), h7])
      (by rw [gu7 12 (by decide), hu6_12])
      (by rw [gu7 13 (by decide), ag6 (uReg 13) (by decide), gu5 13 (by decide), gu4 13 (by decide), hu3_13])
      hxs_len
      (hmem.of_presWorkOut hpr_s_u7_wo (Or.inl (by omega)) (Or.inl (by omega)))
      (by rw [hpr_s_u7_wo 7 (Or.inl (by omega)) (Or.inl (by omega)), hm7])
      (fun i hi => by rw [hpr_s_u7_wo (baseLen + i) (Or.inl (by omega)) (Or.inl (by omega))]; exact hlen i hi)
      hu7_verts hu7_T ⟨by omega, by omega, by omega⟩
      (by dsimp [dwK1]; omega) (by dsimp [dwK1, T]; omega) hseg_cap (by omega) (by omega)
  -- 8. patch mem[slotCntAddr] := r14
  have hu8_3 : u8.regs (uReg rWork) = baseWork := by
    rw [gu8 rWork (by decide) (by decide), gu7 rWork (by decide), hu6_low rWork (by decide), h3]
  have hu8_cntAddr : memRead u8.mem (baseWork + slotCntAddr) = ptr + 3 := by
    rw [upr8 _ (Or.inl (by dsimp [dwWorkSz, slotCntAddr] at hdisj ⊢; omega)),
        upr7 _ (Or.inl (by dsimp [dwWorkSz, slotCntAddr] at hdisj ⊢; omega)),
        mu6, memRead_memWrite_self]
  obtain ⟨u9, bu9, mu9, iu9, ou9, ag9, xu9⟩ :=
    rStore_execV (addr := .load (.add (.reg rWork) (.const slotCntAddr))) (val := .reg 14) bu8
      (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu8_3, hu8_cntAddr, max_le_iff]
          and_intros <;> (dsimp [dwWorkSz, slotCntAddr] at hV ⊢; omega))
      (by simp [RTerm.maxVal]; exact bu8.1 _)
      (by simp only [RTerm.eval, hu8_3, hu8_cntAddr]; omega)
  simp only [RTerm.eval, hu8_3, hu8_cntAddr, hu8_14] at mu9
  -- 9. rNJob += 1
  have hu9_6 : u9.regs (uReg rNJob) = nJobs := by
    rw [ag9 (uReg rNJob) (by decide), gu8 rNJob (by decide) (by decide), gu7 rNJob (by decide), hu6_low rNJob (by decide), h6]
  obtain ⟨u10, bu10, mu10, iu10, ou10, hu10_6, gu10, xu10⟩ :=
    rAssign_execV (dst := rNJob) (e := .add (.reg rNJob) (.const 1)) bu9 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu9_6, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, hu9_6] at hu10_6
  set segsJ := subsetSegs lenEdges verts T
  have hlen_segsJ : (subsetSegs (attachWireLens Lw h (decodedEdges xs numEdges)) verts T).length = segsJ.length := rfl
  have henc_job : encodeJob job = [job.tag, job.aux, verts.length, segsJ.length] ++ segsJ.flatMap encodeWireSeg := rfl
  have hpr_u7_u10 : MemPresOutside u7.mem u10.mem (ptr + 3) (ptr + 4 + 4 * segsJ.length) := by
    rw [mu10, mu9]
    exact (upr8.mono (by omega) (by rw [hlen_segsJ])).trans (MemPresOutside.memWrite_in (by omega) (by omega))
  have hstep_segs : numEdges * (48 * verts.length + 16 * T.length + 140) ≤ numEdges * (64 * k_cut + 190) :=
    Nat.mul_le_mul_left _ (by dsimp only [T]; omega)
  refine ⟨u10, bu10, ?_, ?_, ?_, ?_, hu10_6,
    iu10.trans (iu9.trans (iu8.trans (iu7.trans (iu6.trans (iu5.trans (iu4.trans (iu3.trans (iu2.trans iu1)))))))),
    ou10.trans (ou9.trans (ou8.trans (ou7.trans (ou6.trans (ou5.trans (ou4.trans (ou3.trans (ou2.trans ou1)))))))),
    fun r hr h5' h6' => by
      rw [gu10 r h6', ag9 (uReg r) r.isLt, gu8 r (by omega) h5', gu7 r h5', hu6_low r hr],
    (xu1.seq (xu2.seq (xu3.seq (xu4.seq (xu5.seq (xu6.seq (xu7.seq (xu8.seq (xu9.seq xu10))))))))).mono
      (by simp only [RTerm.steps, dwOneMobiusSteps]; omega) le_rfl le_rfl⟩
  · rw [henc_job]
    have hhd : SliceAt u10.mem ptr [job.tag, job.aux, verts.length, segsJ.length] := by
      intro idx hidx
      rw [mu10, mu9]
      have hi4 : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by simp at hidx; omega
      rcases hi4 with rfl | rfl | rfl | rfl
      · rw [memRead_memWrite_ne _ _ _ _ (by omega), upr8 _ (Or.inl (by omega))]; exact usl7 0 (by simp)
      · rw [memRead_memWrite_ne _ _ _ _ (by omega), upr8 _ (Or.inl (by omega))]; exact usl7 1 (by simp)
      · rw [memRead_memWrite_ne _ _ _ _ (by omega), upr8 _ (Or.inl (by omega))]; exact usl7 2 (by simp)
      · rw [memRead_memWrite_self]; rfl
    refine hhd.append ?_
    rw [mu10, mu9]
    have hwr : MemPresOutside u8.mem (memWrite u8.mem (ptr + 3) segsJ.length) (ptr + 3) (ptr + 4) :=
      MemPresOutside.memWrite_in (by omega) (by omega)
    exact usl8.of_presOutside hwr (Or.inr le_rfl)
  · rw [encodeJob_length]
    exact (hpr_s_u7_wo.mono le_rfl le_rfl le_rfl (by dsimp [job, segsJ]; omega)).trans
      (MemPresWorkOut.of_out (hpr_u7_u10.mono (by omega) (by dsimp [job, segsJ]; omega)))
  · intro a ha1 ha2 hne
    rw [hpr_u7_u10 a (Or.inl (by dsimp [dwWorkSz, dwOffT] at ha2 hdisj ⊢; omega))]
    exact hu7_lowT a ha1 ha2 hne
  · rw [gu10 rOutP (by decide), ag9 (uReg rOutP) (by decide), hu8_5, encodeJob_length, hlen_segsJ]
    dsimp [job, segsJ]; omega

private def dwBuildVertsSteps (k_cut : ℕ) : ℕ :=
  (2 * k_cut) * ((2 * k_cut) * 16 + 60) + k_cut * 40 + 60

private def dwEmitLayerSteps (k_cut numEdges : ℕ) : ℕ :=
  dwCLay k_cut * (2 ^ k_cut * (dwOneMobiusSteps k_cut numEdges + 4) + dwBuildVertsSteps k_cut + 20) + 15

private def mobiusJobsOfSubset (k_cut : ℕ) (lenEdges : List (ℕ × ℕ × ℕ)) (S : List ℕ) : List DWJob :=
  let verts := subsetVerts lenEdges S
  let p := verts.length
  (List.range (2 ^ S.length)).map fun mask =>
    let T := subseqByMask S mask
    let tag := if (S.length - T.length) % 2 = 0 then 4 else 5
    { tag, aux := k_cut + 1 - p, p, segs := subsetSegs lenEdges verts T }

private def progEmitLayerJobs (k_cut : ℕ) : RAMProg 32 :=
  rFor 8 9 (.load (.add (.reg rWork) (.const slotCurLen))) (rSeq [
    rAssign 14 (.add (.add (.reg rWork) (.const dwOffBufA)) (.mul (.reg 8) (.const (dwK1 k_cut)))),
    rAssign 15 (.add (.load (.add (.reg rWork) (.const slotR))) (.const 1)),
    progBuildRawVerts k_cut,
    progDedupVerts k_cut,
    rFor 10 11 (.load (.add (.reg rWork) (.const slotMaskLim))) (progEmitOneMobiusJob k_cut)
  ])

private lemma progEmitLayerJobs_execV (k_cut : ℕ)
    {baseLen baseWork ptr nJobs r Lw h numEdges V M : ℕ}
    {xs : List ℕ} {layer : List (List ℕ)} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (h5 : s.regs (uReg rOutP) = ptr)
    (h6 : s.regs (uReg rNJob) = nJobs)
    (h7 : s.regs (uReg rBLen) = baseLen)
    (hxs_len : 9 + 3 * numEdges ≤ xs.length)
    (hmem : SliceAt s.mem 0 xs) (hm7 : memRead s.mem 7 = numEdges)
    (hmSlotR : memRead s.mem (baseWork + slotR) = r)
    (hmCurLen : memRead s.mem (baseWork + slotCurLen) = layer.length)
    (hmMaskLim : memRead s.mem (baseWork + slotMaskLim) = 2 ^ (r + 1))
    (hlen : ∀ i < numEdges, memRead s.mem (baseLen + i) = wireLenOfKind Lw h ((decodedEdges xs numEdges).getD i (0, 0, 0)).2.2)
    (hLay : LayerAt s.mem (baseWork + dwOffBufA) k_cut (r + 1) layer)
    (hr_lt : r < k_cut)
    (hS_ok : ∀ S ∈ layer,
      (∀ e ∈ S, e < numEdges) ∧
      (subsetVerts (attachWireLens Lw h (decodedEdges xs numEdges)) S).length ≤ k_cut + 1 ∧
      (∀ mask, (subsetSegs (attachWireLens Lw h (decodedEdges xs numEdges))
        (subsetVerts (attachWireLens Lw h (decodedEdges xs numEdges)) S) (subseqByMask S mask)).length ≤ 3 * (k_cut + 1)))
    (hdisj : xs.length ≤ baseWork ∧ baseLen + numEdges ≤ baseWork ∧ baseWork + dwWorkSz k_cut ≤ ptr)
    (hV : baseWork + dwWorkSz k_cut + ptr +
        (4 + 4 * (3 * (k_cut + 1))) * (dwCLay k_cut * 2 ^ k_cut) + nJobs + dwCLay k_cut * 2 ^ k_cut + 60 ≤ V)
    (hM : ptr + (4 + 4 * (3 * (k_cut + 1))) * (dwCLay k_cut * 2 ^ k_cut) + 20 ≤ M) :
    let lenEdges := attachWireLens Lw h (decodedEdges xs numEdges)
    let layJobs := layer.flatMap (mobiusJobsOfSubset k_cut lenEdges)
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      SliceAt s'.mem ptr (encodeJobs layJobs) ∧
      MemPresWorkOut s.mem s'.mem baseWork (baseWork + dwWorkSz k_cut) ptr (ptr + (encodeJobs layJobs).length) ∧
      (∀ a, baseWork ≤ a → a < baseWork + dwOffRawV k_cut → a ≠ baseWork + slotCntAddr → memRead s'.mem a = memRead s.mem a) ∧
      s'.regs (uReg rOutP) = ptr + (encodeJobs layJobs).length ∧
      s'.regs (uReg rNJob) = nJobs + layJobs.length ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 8 → r ≠ rOutP → r ≠ rNJob → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progEmitLayerJobs k_cut) s s' (dwEmitLayerSteps k_cut numEdges) V M := by
  intro lenEdges layJobs
  set jobCap := 4 + 4 * (3 * (k_cut + 1))
  have hpow_le : 2 ^ (r + 1) ≤ 2 ^ k_cut := Nat.pow_le_pow_right (by omega) (by omega)
  have hsub_len : ∀ S ∈ layer, (mobiusJobsOfSubset k_cut lenEdges S).length = 2 ^ (r + 1) := fun S hS => by
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hS
    have hSl := (hLay.2 idx hidx).1
    simp [mobiusJobsOfSubset, hSl]
  have hsub_enc_le : ∀ S ∈ layer, ∀ k ≤ 2 ^ (r + 1),
      (encodeJobs ((mobiusJobsOfSubset k_cut lenEdges S).take k)).length ≤ jobCap * k := fun S hS k hk => by
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hS
    have hSl := (hLay.2 idx hidx).1
    have hok := hS_ok _ hS
    induction k with
    | zero => simp [encodeJobs]
    | succ k ih =>
      have hklt : k < (mobiusJobsOfSubset k_cut lenEdges (layer[idx]'hidx)).length := by
        rw [hsub_len _ hS]; omega
      rw [List.take_succ_eq_append_getElem hklt]
      unfold encodeJobs; rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append, encodeJob_length]
      have hseg : (subsetSegs lenEdges (subsetVerts lenEdges (layer[idx]'hidx)) (subseqByMask (layer[idx]'hidx) k)).length ≤ 3 * (k_cut + 1) :=
        hok.2.2 k
      have hget : (mobiusJobsOfSubset k_cut lenEdges (layer[idx]'hidx))[k]'hklt =
          ({ tag := if ((layer[idx]'hidx).length - (subseqByMask (layer[idx]'hidx) k).length) % 2 = 0 then 4 else 5,
             aux := k_cut + 1 - (subsetVerts lenEdges (layer[idx]'hidx)).length,
             p := (subsetVerts lenEdges (layer[idx]'hidx)).length,
             segs := subsetSegs lenEdges (subsetVerts lenEdges (layer[idx]'hidx)) (subseqByMask (layer[idx]'hidx) k) } : DWJob) := by
        simp [mobiusJobsOfSubset]
      rw [hget]
      have hprev := ih (by omega); unfold encodeJobs at hprev
      have hmul : jobCap * (k + 1) = jobCap * k + jobCap := by ring
      dsimp only [jobCap] at hprev hmul ⊢; omega
  have hpref_len : ∀ n ≤ layer.length,
      ((layer.take n).flatMap (mobiusJobsOfSubset k_cut lenEdges)).length = n * 2 ^ (r + 1) := fun n hn => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.take_succ_eq_append_getElem (by omega), List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.length_append, ih (by omega), hsub_len _ (List.getElem_mem (by omega))]
      ring
  have hpref_enc_le : ∀ n ≤ layer.length,
      (encodeJobs ((layer.take n).flatMap (mobiusJobsOfSubset k_cut lenEdges))).length ≤ jobCap * (n * 2 ^ (r + 1)) := fun n hn => by
    induction n with
    | zero => simp [encodeJobs]
    | succ n ih =>
      have hlt : n < layer.length := by omega
      rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      unfold encodeJobs; rw [List.flatMap_append, List.length_append]
      have h1 := ih (by omega); unfold encodeJobs at h1
      have h2 := hsub_enc_le (layer[n]'hlt) (List.getElem_mem hlt) (2 ^ (r + 1)) le_rfl
      rw [List.take_of_length_le (by rw [hsub_len _ (List.getElem_mem hlt)])] at h2
      unfold encodeJobs at h2
      have hmul : jobCap * ((n + 1) * 2 ^ (r + 1)) = jobCap * (n * 2 ^ (r + 1)) + jobCap * 2 ^ (r + 1) := by ring
      omega
  let invOut : ℕ → RAMState 32 → Prop := fun sIdx st =>
    let em := (layer.take sIdx).flatMap (mobiusJobsOfSubset k_cut lenEdges)
    SliceAt st.mem ptr (encodeJobs em) ∧
    MemPresWorkOut s.mem st.mem baseWork (baseWork + dwWorkSz k_cut) ptr (ptr + (encodeJobs em).length) ∧
    (∀ a, baseWork ≤ a → a < baseWork + dwOffRawV k_cut → a ≠ baseWork + slotCntAddr → memRead st.mem a = memRead s.mem a) ∧
    st.regs (uReg rOutP) = ptr + (encodeJobs em).length ∧
    st.regs (uReg rNJob) = nJobs + em.length ∧
    st.regs (uReg 8) = sIdx ∧ st.regs (uReg 9) = layer.length ∧
    st.inp = s.inp ∧ st.out = s.out ∧
    (∀ r : UReg, r.val < 8 → r ≠ rOutP → r ≠ rNJob → st.regs (uReg r) = s.regs (uReg r))
  have hCL_le_Sz : dwCLay k_cut ≤ dwLaySz k_cut := Nat.le_mul_of_pos_right _ (by dsimp [dwK1]; omega)
  obtain ⟨s', hb', hinv', hx'⟩ :=
    rFor_execV (i := 8) (limReg := 9) (lim := .load (.add (.reg rWork) (.const slotCurLen)))
      (K := 2 ^ k_cut * (dwOneMobiusSteps k_cut numEdges + 4) + dwBuildVertsSteps k_cut + 16)
      (N := layer.length) (by decide) hs
      (by have := hLay.1; dsimp [dwWorkSz] at hV ⊢; omega)
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, h3, hmCurLen, max_le_iff]
          have := hLay.1; and_intros <;> (dsimp [dwWorkSz, slotCurLen] at hV ⊢; omega))
      (by simp [RTerm.eval, h3, hmCurLen]) (inv := invOut)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨by simp [encodeJobs, SliceAt.nil], by rw [hm0]; exact MemPresWorkOut.refl _ _ _ _ _,
         fun a _ _ _ => by rw [hm0],
         by rw [hoth0 rOutP (by decide) (by decide), h5]; simp [encodeJobs],
         by rw [hoth0 rNJob (by decide) (by decide), h6]; simp, hi_0, hlim0, hi0, ho0,
         fun r hr h5' h6' => hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega)⟩)
      (fun sIdx st hsIdx hbd hinv => by
        obtain ⟨hslO, hprO, hlowRawO, h5O, h6O, h8O, h9O, hiO, hoO, hlowO⟩ := hinv
        refine ⟨h8O, h9O, ?_⟩
        set emO := (layer.take sIdx).flatMap (mobiusJobsOfSubset k_cut lenEdges)
        set S := layer[sIdx]'hsIdx
        have hS_mem : S ∈ layer := List.getElem_mem hsIdx
        have hS_len : S.length = r + 1 := (hLay.2 sIdx hsIdx).1
        have hS_sl0 : SliceAt s.mem (baseWork + dwOffBufA + sIdx * dwK1 k_cut) S := (hLay.2 sIdx hsIdx).2
        have hok := hS_ok S hS_mem
        have hsIdx_CL : sIdx < dwCLay k_cut := lt_of_lt_of_le hsIdx hLay.1
        have hsBase_hi : baseWork + dwOffBufA + sIdx * dwK1 k_cut + S.length ≤ baseWork + dwOffBufB k_cut := by
          dsimp only [dwOffBufB, dwLaySz, dwOffBufA]
          have hmul : (sIdx + 1) * dwK1 k_cut ≤ dwCLay k_cut * dwK1 k_cut := Nat.mul_le_mul_right _ (by omega)
          have hstep : sIdx * dwK1 k_cut + S.length ≤ (sIdx + 1) * dwK1 k_cut := by
            rw [Nat.add_mul, Nat.one_mul]; dsimp [dwK1]; omega
          omega
        have hst3 : st.regs (uReg rWork) = baseWork := by rw [hlowO rWork (by decide) (by decide) (by decide), h3]
        have hst7 : st.regs (uReg rBLen) = baseLen := by rw [hlowO rBLen (by decide) (by decide) (by decide), h7]
        have hst_slotR : memRead st.mem (baseWork + slotR) = r := by
          rw [hlowRawO _ (by dsimp [slotR]; omega) (by dsimp [slotR, dwOffRawV]; omega) (by dsimp [slotR, slotCntAddr]; omega), hmSlotR]
        have hst_S : SliceAt st.mem (baseWork + dwOffBufA + sIdx * dwK1 k_cut) S := fun idx hidx => by
          rw [hlowRawO _ (by dsimp [dwOffBufA]; omega) (by dsimp [dwOffBufB, dwOffRawV] at hsBase_hi ⊢; omega)
              (by dsimp [dwOffBufA, slotCntAddr]; omega)]
          exact hS_sl0 idx hidx
        -- 1. r14 := sBase, r15 := r + 1
        obtain ⟨u1, bu1, mu1, iu1, ou1, ru14, gu1, xu1⟩ :=
          rAssign_execV (dst := 14)
            (e := .add (.add (.reg rWork) (.const dwOffBufA)) (.mul (.reg 8) (.const (dwK1 k_cut)))) hbd
            (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst3, h8O, max_le_iff]
                and_intros <;> (dsimp [dwWorkSz, dwOffBufB, dwOffBufA, dwK1] at hsBase_hi hV ⊢; omega))
        have hu1_14 : u1.regs (uReg 14) = baseWork + dwOffBufA + sIdx * dwK1 k_cut := by
          rw [ru14]; simp only [RTerm.eval, hst3, h8O]
        have hu1_3 : u1.regs (uReg rWork) = baseWork := by rw [gu1 rWork (by decide), hst3]
        obtain ⟨u2, bu2, mu2, iu2, ou2, ru15, gu2, xu2⟩ :=
          rAssign_execV (dst := 15) (e := .add (.load (.add (.reg rWork) (.const slotR))) (.const 1)) bu1
            (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu1_3, mu1, hst_slotR, max_le_iff]
                and_intros <;> (dsimp [dwWorkSz, slotR, dwK1] at hV hr_lt ⊢; omega))
        have hu2_15 : u2.regs (uReg 15) = S.length := by rw [ru15]; simp only [RTerm.eval, hu1_3, mu1, hst_slotR, hS_len]
        have hu2_m : u2.mem = st.mem := mu2.trans mu1
        have hu2_low : ∀ r : UReg, r.val < 14 → u2.regs (uReg r) = st.regs (uReg r) := fun r hr => by
          rw [gu2 r (fun h => by subst h; omega), gu1 r (fun h => by subst h; omega)]
        -- 2. progBuildRawVerts
        obtain ⟨u3, bu3, usl3, upr3, iu3, ou3, gu3, xu3⟩ :=
          progBuildRawVerts_execV k_cut bu2
            (by rw [hu2_low rWork (by decide), hst3])
            (by rw [gu2 14 (by decide), hu1_14]) hu2_15 hxs_len
            (by rw [hu2_m]; exact hmem.of_presWorkOut hprO (Or.inl (by omega)) (Or.inl (by omega)))
            (by rw [hu2_m]; exact hst_S)
            hok.1 (by dsimp [dwK1]; omega)
            ⟨by dsimp [dwOffRawV]; omega, by dsimp [dwOffBufB, dwOffRawV] at hsBase_hi ⊢; omega⟩
            (by omega) (by omega)
        -- 3. progDedupVerts
        obtain ⟨u4, bu4, usl4, upr4, hu4_12, iu4, ou4, gu4, xu4⟩ :=
          progDedupVerts_execV k_cut bu3
            (by rw [gu3 rWork (by decide), hu2_low rWork (by decide), hst3])
            (by rw [gu3 15 (by decide), hu2_15])
            usl3 (rawVertsOf_length _ S) (by dsimp [dwK1]; omega) (by omega) (by omega)
        have hverts_eq : (rawVertsOf (decodedEdges xs numEdges) S).dedup = subsetVerts lenEdges S := by
          rw [subsetVerts_eq_rawVertsOf_dedup, rawVertsOf_attachWireLens]
        rw [hverts_eq] at usl4 hu4_12
        have hpr_st_u4 : MemPresOutside st.mem u4.mem (baseWork + dwOffRawV k_cut) (baseWork + dwOffT k_cut) := by
          rw [← hu2_m]
          exact (upr3.mono le_rfl (by dsimp [dwOffVerts, dwOffT]; omega)).trans
            (upr4.mono (by dsimp [dwOffRawV, dwOffVerts]; omega) le_rfl)
        have hu4_low : ∀ r : UReg, r.val < 12 → u4.regs (uReg r) = st.regs (uReg r) := fun r hr => by
          rw [gu4 r (by omega) (fun h => by subst h; omega), gu3 r (by omega), hu2_low r (by omega)]
        have hu4_maskLim : memRead u4.mem (baseWork + slotMaskLim) = 2 ^ (r + 1) := by
          rw [hpr_st_u4 _ (Or.inl (by dsimp [slotMaskLim, dwOffRawV]; omega)),
              hlowRawO _ (by dsimp [slotMaskLim]; omega) (by dsimp [slotMaskLim, dwOffRawV]; omega)
                (by dsimp [slotMaskLim, slotCntAddr]; omega), hmMaskLim]
        -- 4. Inner `mask` loop `rFor 10 11`
        set curJobsS := mobiusJobsOfSubset k_cut lenEdges S
        have hcurJobsS_len : curJobsS.length = 2 ^ (r + 1) := hsub_len S hS_mem
        let invIn : ℕ → RAMState 32 → Prop := fun mask z =>
          let em := emO ++ curJobsS.take mask
          SliceAt z.mem ptr (encodeJobs em) ∧
          MemPresWorkOut s.mem z.mem baseWork (baseWork + dwWorkSz k_cut) ptr (ptr + (encodeJobs em).length) ∧
          (∀ a, baseWork ≤ a → a < baseWork + dwOffRawV k_cut → a ≠ baseWork + slotCntAddr → memRead z.mem a = memRead s.mem a) ∧
          SliceAt z.mem (baseWork + dwOffVerts k_cut) (subsetVerts lenEdges S) ∧
          z.regs (uReg rOutP) = ptr + (encodeJobs em).length ∧
          z.regs (uReg rNJob) = nJobs + em.length ∧
          z.regs (uReg 8) = sIdx ∧ z.regs (uReg 9) = layer.length ∧
          z.regs (uReg 10) = mask ∧ z.regs (uReg 11) = 2 ^ (r + 1) ∧
          z.regs (uReg 12) = (subsetVerts lenEdges S).length ∧
          z.inp = u4.inp ∧ z.out = u4.out ∧
          (∀ r : UReg, r.val < 8 → r ≠ rOutP → r ≠ rNJob → z.regs (uReg r) = s.regs (uReg r))
        have hu4_3 : u4.regs (uReg rWork) = baseWork := by rw [hu4_low rWork (by decide), hst3]
        obtain ⟨u5, bu5, hinvIn, xu5⟩ :=
          rFor_execV (i := 10) (limReg := 11) (lim := .load (.add (.reg rWork) (.const slotMaskLim)))
            (K := dwOneMobiusSteps k_cut numEdges) (N := 2 ^ (r + 1)) (by decide) bu4
            (by have h1 : 1 ≤ dwCLay k_cut := Nat.one_le_pow _ _ (by omega)
                have h2 : 2 ^ k_cut ≤ dwCLay k_cut * 2 ^ k_cut := by simpa using Nat.mul_le_mul_right (2 ^ k_cut) h1
                omega)
            (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu4_3, hu4_maskLim, max_le_iff]
                have h1 : 1 ≤ dwCLay k_cut := Nat.one_le_pow _ _ (by omega)
                have h2 : 2 ^ k_cut ≤ dwCLay k_cut * 2 ^ k_cut := by simpa using Nat.mul_le_mul_right (2 ^ k_cut) h1
                and_intros <;> (dsimp [dwWorkSz, slotMaskLim] at hV ⊢; omega))
            (by simp [RTerm.eval, hu4_3, hu4_maskLim]) (inv := invIn)
            (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
              ⟨by simp only [List.take_zero, List.append_nil]; rw [hm0]
                  exact hslO.of_presOutside hpr_st_u4 (Or.inr (by dsimp [dwWorkSz, dwOffT] at hdisj ⊢; omega)),
               by simp only [List.take_zero, List.append_nil]; rw [hm0]
                  exact hprO.trans (MemPresWorkOut.of_work (hpr_st_u4.mono (by dsimp [dwOffRawV]; omega) (by dsimp [dwWorkSz, dwOffT]; omega))),
               fun a ha1 ha2 hne => by rw [hm0, hpr_st_u4 a (Or.inl ha2)]; exact hlowRawO a ha1 ha2 hne,
               by rw [hm0]; exact usl4,
               by rw [hoth0 rOutP (by decide) (by decide), hu4_low rOutP (by decide), h5O]; simp,
               by rw [hoth0 rNJob (by decide) (by decide), hu4_low rNJob (by decide), h6O]; simp,
               by rw [hoth0 8 (by decide) (by decide), hu4_low 8 (by decide), h8O],
               by rw [hoth0 9 (by decide) (by decide), hu4_low 9 (by decide), h9O], hi_0, hlim0,
               by rw [hoth0 12 (by decide) (by decide), hu4_12], hi0, ho0,
               fun r hr h5' h6' => by
                 rw [hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega),
                     hu4_low r (by omega), hlowO r hr h5' h6']⟩)
            (fun mask z hmask hbdz hiz => by
              obtain ⟨hslZ, hprZ, hlowRawZ, hvZ, h5Z, h6Z, h8Z, h9Z, h10Z, h11Z, h12Z, hiZ, hoZ, hlowZ⟩ := hiz
              refine ⟨h10Z, h11Z, ?_⟩
              set emZ := emO ++ curJobsS.take mask
              have hemZ_cnt : emZ.length = sIdx * 2 ^ (r + 1) + mask := by
                dsimp only [emZ]; rw [List.length_append, hpref_len sIdx (by omega), List.length_take_of_le (by omega)]
              have hemZ_cnt_lt : emZ.length < dwCLay k_cut * 2 ^ k_cut := by
                have h1 : (sIdx + 1) * 2 ^ (r + 1) ≤ dwCLay k_cut * 2 ^ k_cut :=
                  Nat.mul_le_mul (by omega) hpow_le
                rw [Nat.add_mul, Nat.one_mul] at h1; omega
              have hemZ_enc_le : (encodeJobs emZ).length ≤ jobCap * emZ.length := by
                have h1 := hpref_enc_le sIdx (by omega)
                have h2 := hsub_enc_le S hS_mem mask (by omega)
                dsimp only [emZ, emO, curJobsS] at hemZ_cnt ⊢
                unfold encodeJobs at h1 h2 ⊢
                rw [List.flatMap_append, List.length_append, hemZ_cnt, Nat.mul_add]; omega
              have hemZ_enc_cap : (encodeJobs emZ).length + 4 * (3 * (k_cut + 1)) + 4 ≤ jobCap * (dwCLay k_cut * 2 ^ k_cut) := by
                have h1 : jobCap * (emZ.length + 1) ≤ jobCap * (dwCLay k_cut * 2 ^ k_cut) :=
                  Nat.mul_le_mul_left _ (by omega)
                rw [Nat.mul_add, Nat.mul_one] at h1
                have h2 : (encodeJobs emZ).length + jobCap ≤ jobCap * (dwCLay k_cut * 2 ^ k_cut) := by omega
                dsimp only [jobCap] at h2 ⊢; omega
              have hz_S : SliceAt z.mem (baseWork + dwOffBufA + sIdx * dwK1 k_cut) S := fun idx hidx => by
                rw [hlowRawZ _ (by dsimp [dwOffBufA]; omega) (by dsimp [dwOffBufB, dwOffRawV] at hsBase_hi ⊢; omega)
                    (by dsimp [dwOffBufA, slotCntAddr]; omega)]
                exact hS_sl0 idx hidx
              have hz_slotR : memRead z.mem (baseWork + slotR) = r := by
                rw [hlowRawZ _ (by dsimp [slotR]; omega) (by dsimp [slotR, dwOffRawV]; omega) (by dsimp [slotR, slotCntAddr]; omega), hmSlotR]
              obtain ⟨w, bw, wsl, wpr, wlowT, hw5, hw6, iw, ow, gw, xw⟩ :=
                progEmitOneMobiusJob_execV k_cut (S := S) (Lw := Lw) (h := h) (numEdges := numEdges) hbdz
                  (by rw [hlowZ rWork (by decide) (by decide) (by decide), h3]) h5Z h6Z
                  (by rw [hlowZ rBLen (by decide) (by decide) (by decide), h7]) h8Z h10Z h12Z hxs_len
                  (hmem.of_presWorkOut hprZ (Or.inl (by omega)) (Or.inl (by omega)))
                  (by rw [hprZ 7 (Or.inl (by omega)) (Or.inl (by omega)), hm7])
                  hz_slotR
                  (fun i hi => by rw [hprZ (baseLen + i) (Or.inl (by omega)) (Or.inl (by omega))]; exact hlen i hi)
                  hz_S hvZ hsIdx_CL hS_len hr_lt hok.2.1 (hok.2.2 mask)
                  ⟨hdisj.1, hdisj.2.1, by omega⟩ (by dsimp only [jobCap] at hemZ_enc_cap hV; omega)
                  (by dsimp only [jobCap] at hemZ_enc_cap hM; omega)
              set jobM : DWJob := {
                tag := if (S.length - (subseqByMask S mask).length) % 2 = 0 then 4 else 5,
                aux := k_cut + 1 - (subsetVerts lenEdges S).length,
                p := (subsetVerts lenEdges S).length,
                segs := subsetSegs lenEdges (subsetVerts lenEdges S) (subseqByMask S mask) }
              have hjobM_eq : curJobsS[mask]'(by omega) = jobM := by simp [curJobsS, mobiusJobsOfSubset, jobM]
              have hnext_em : emO ++ curJobsS.take (mask + 1) = emZ ++ [jobM] := by
                dsimp only [emZ]; rw [List.take_succ_eq_append_getElem (by omega), hjobM_eq, List.append_assoc]
              have hnext_enc : encodeJobs (emO ++ curJobsS.take (mask + 1)) = encodeJobs emZ ++ encodeJob jobM := by
                rw [hnext_em]; unfold encodeJobs; simp
              refine ⟨w, bw, by rw [gw 10 (by decide) (by decide) (by decide), h10Z],
                by rw [gw 11 (by decide) (by decide) (by decide), h11Z], xw,
                fun stN hmN hiN hoN h10N hothN => ?_⟩
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
                by rw [hothN 8 (by decide), gw 8 (by decide) (by decide) (by decide), h8Z],
                by rw [hothN 9 (by decide), gw 9 (by decide) (by decide) (by decide), h9Z], h10N,
                by rw [hothN 11 (by decide), gw 11 (by decide) (by decide) (by decide), h11Z],
                by rw [hothN 12 (by decide), gw 12 (by decide) (by decide) (by decide), h12Z],
                hiN.trans (iw.trans hiZ), hoN.trans (ow.trans hoZ),
                fun r hr h5' h6' => by rw [hothN r (fun h => by subst h; omega), gw r (by omega) h5' h6', hlowZ r hr h5' h6']⟩
              · rw [hmN, hnext_enc]
                exact (hslZ.of_presWorkOut wpr (Or.inr hdisj.2.2) (Or.inl le_rfl)).append wsl
              · rw [hmN, hnext_enc, List.length_append]
                exact (hprZ.mono le_rfl le_rfl le_rfl (by omega)).trans (wpr.mono le_rfl le_rfl (by omega) (by omega))
              · intro a ha1 ha2 hne
                rw [hmN, wlowT a ha1 (by dsimp [dwOffRawV, dwOffT] at ha2 ⊢; omega) hne]
                exact hlowRawZ a ha1 ha2 hne
              · intro idx hidx
                have hok_p : (subsetVerts lenEdges S).length ≤ k_cut + 1 := hok.2.1
                rw [hmN, wlowT _ (by dsimp [dwOffVerts]; omega)
                    (by dsimp [dwOffVerts, dwOffT, dwK1]; omega)
                    (by dsimp [dwOffVerts, slotCntAddr]; omega)]
                exact hvZ idx hidx
              · rw [hothN rOutP (by decide), hw5, hnext_enc, List.length_append]; omega
              · rw [hothN rNJob (by decide), hw6, hnext_em]; simp only [List.length_append, List.length_singleton]; omega)
        obtain ⟨hsl5, hpr5, hlowRaw5, _, h5_5, h6_5, h8_5, h9_5, _, _, _, hi5, ho5, hlow5⟩ := hinvIn
        have htake_full : curJobsS.take (2 ^ (r + 1)) = curJobsS := List.take_of_length_le (by rw [hcurJobsS_len])
        have hnext_O : (layer.take (sIdx + 1)).flatMap (mobiusJobsOfSubset k_cut lenEdges) = emO ++ curJobsS := by
          dsimp only [emO, curJobsS]
          rw [List.take_succ_eq_append_getElem hsIdx, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [htake_full, ← hnext_O] at hsl5 hpr5 h5_5 h6_5
        have hst_bv : (2 * S.length) * ((2 * S.length) * 16 + 60) + S.length * 40 + 60 ≤ dwBuildVertsSteps k_cut := by
          dsimp only [dwBuildVertsSteps]
          have h1 : 2 * S.length ≤ 2 * k_cut := by omega
          have h2 : (2 * S.length) * 16 + 60 ≤ (2 * k_cut) * 16 + 60 := by omega
          have h3' := Nat.mul_le_mul h1 h2
          omega
        have hst_in : 2 ^ (r + 1) * (dwOneMobiusSteps k_cut numEdges + 4) ≤ 2 ^ k_cut * (dwOneMobiusSteps k_cut numEdges + 4) :=
          Nat.mul_le_mul_right _ hpow_le
        refine ⟨u5, bu5, h8_5, h9_5,
          (xu1.seq (xu2.seq (xu3.seq (xu4.seq xu5)))).mono (by simp only [RTerm.steps]; omega) le_rfl le_rfl,
          fun stN hmN hiN hoN h8N hothN =>
            ⟨by rw [hmN]; exact hsl5, by rw [hmN]; exact hpr5,
             fun a ha1 ha2 hne => by rw [hmN]; exact hlowRaw5 a ha1 ha2 hne,
             by rw [hothN rOutP (by decide), h5_5], by rw [hothN rNJob (by decide), h6_5],
             h8N, by rw [hothN 9 (by decide), h9_5],
             hiN.trans (hi5.trans (iu4.trans (iu3.trans (iu2.trans (iu1.trans hiO))))),
             hoN.trans (ho5.trans (ou4.trans (ou3.trans (ou2.trans (ou1.trans hoO))))),
             fun r hr h5' h6' => by rw [hothN r (fun h => by subst h; omega), hlow5 r hr h5' h6']⟩⟩)
  obtain ⟨hsl', hpr', hlowRaw', h5', h6', _, _, hi', ho', hlow'⟩ := hinv'
  rw [List.take_length] at hsl' hpr' h5' h6'
  have hst_lay : layer.length * (2 ^ k_cut * (dwOneMobiusSteps k_cut numEdges + 4) + dwBuildVertsSteps k_cut + 16 + 4) ≤
      dwCLay k_cut * (2 ^ k_cut * (dwOneMobiusSteps k_cut numEdges + 4) + dwBuildVertsSteps k_cut + 20) :=
    Nat.mul_le_mul hLay.1 (by omega)
  exact ⟨s', hb', hsl', hpr', hlowRaw', h5', h6', hi', ho', hlow',
    hx'.mono (by simp only [RTerm.steps, dwEmitLayerSteps]; omega) le_rfl le_rfl⟩

/-! ### Section 8D–8E: Candidate Insertion (`progBuildCand`) & Deduplicated Layer Insertion (`progAddUnique`) -/

private def insertPrefixState (x : ℕ) (S : List ℕ) : ℕ → Bool × List ℕ
  | 0 => (false, [])
  | j + 1 =>
    let st := insertPrefixState x S j
    let a := S.getD j 0
    if !st.1 && x < a then (true, st.2 ++ [x, a])
    else (st.1, st.2 ++ [a])

private lemma insertPrefixState_len (x : ℕ) (S : List ℕ) (j : ℕ) :
    (insertPrefixState x S j).2.length = j + if (insertPrefixState x S j).1 then 1 else 0 := by
  induction j with
  | zero => simp [insertPrefixState]
  | succ j ih =>
    simp only [insertPrefixState]
    by_cases h : (!(insertPrefixState x S j).1 && decide (x < S.getD j 0)) = true
    · have hb : (insertPrefixState x S j).1 = false := by
        cases h1 : (insertPrefixState x S j).1 <;> simp_all
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ih
      simp only [h, ↓reduceIte, List.length_append, List.length_cons, List.length_nil, ih]
    · have hf : (!(insertPrefixState x S j).1 && decide (x < S.getD j 0)) = false :=
        Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons, List.length_nil, ih]; omega

private lemma insertPrefixState_drop (x : ℕ) (S : List ℕ) :
    ∀ j ≤ S.length,
      let st := insertPrefixState x S j
      insertLoopAux x st.1 st.2 (S.drop j) = insertLoopAux x false [] S := by
  intro j
  induction j with
  | zero => intro _; simp [insertPrefixState]
  | succ j ih =>
    intro hj
    have hjlt : j < S.length := by omega
    have hprev := ih (by omega)
    dsimp only at hprev ⊢
    rw [List.drop_eq_getElem_cons hjlt] at hprev
    rw [← hprev]
    simp only [insertPrefixState, List.getD_eq_getElem _ _ hjlt, insertLoopAux]
    split_ifs <;> rfl

private lemma insertPrefixState_full (x : ℕ) (S : List ℕ) (hx : x ∉ S) :
    let st := insertPrefixState x S S.length
    (if st.1 then st.2 else st.2 ++ [x]) = insertSorted x S := by
  have h := insertPrefixState_drop x S S.length le_rfl
  dsimp only at h ⊢
  rw [List.drop_length] at h
  simp only [insertLoopAux] at h
  rw [h, insertLoopAux_eq_insertSorted x S [] hx, List.nil_append]

private def progBuildCand (k_cut : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign 17 (.const 0),
    rAssign 18 (.const 0),
    rFor 19 20 (.reg 11) (rSeq [
      rAssign 21 (.load (.add (.reg 16) (.reg 19))),
      rIfNz (.eq (.reg 17) (.const 0)) (
        rIfNz (.lt (.reg 12) (.reg 21)) (rSeq [
          rStore (.add (.add (.reg rWork) (.const (dwOffCand k_cut))) (.reg 18)) (.reg 12),
          rAssign 18 (.add (.reg 18) (.const 1)),
          rAssign 17 (.const 1)
        ]) .skip) .skip,
      rStore (.add (.add (.reg rWork) (.const (dwOffCand k_cut))) (.reg 18)) (.reg 21),
      rAssign 18 (.add (.reg 18) (.const 1))
    ]),
    rIfNz (.eq (.reg 17) (.const 0))
      (rStore (.add (.add (.reg rWork) (.const (dwOffCand k_cut))) (.reg 18)) (.reg 12)) .skip
  ]

private lemma progBuildCand_execV (k_cut : ℕ)
    {baseWork e' sBase V M : ℕ} {S : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (h11 : s.regs (uReg 11) = S.length)
    (h12 : s.regs (uReg 12) = e')
    (h16 : s.regs (uReg 16) = sBase)
    (hS : SliceAt s.mem sBase S)
    (he'_not : e' ∉ S)
    (hS_lt : S.length < dwK1 k_cut)
    (hsBase_disj : sBase + S.length ≤ baseWork + dwOffCand k_cut)
    (hV : baseWork + dwWorkSz k_cut + 20 ≤ V)
    (hM : baseWork + dwWorkSz k_cut ≤ M) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      SliceAt s'.mem (baseWork + dwOffCand k_cut) (insertSorted e' S) ∧
      MemPresOutside s.mem s'.mem (baseWork + dwOffCand k_cut) (baseWork + dwOffRawV k_cut) ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 17 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progBuildCand k_cut) s s' (S.length * 48 + 30) V M := by
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr17, hag1, hx1⟩ :=
    rAssign_execV (dst := 17) (e := .const 0) hs (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
  simp only [RTerm.eval] at hr17
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr18, hag2, hx2⟩ :=
    rAssign_execV (dst := 18) (e := .const 0) hb1 (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
  simp only [RTerm.eval] at hr18
  have hs2_m : s2.mem = s.mem := hm2.trans hm1
  have hs2_17 : s2.regs (uReg 17) = 0 := by rw [hag2 17 (by decide), hr17]
  have hs2_low : ∀ r : UReg, r.val < 17 → s2.regs (uReg r) = s.regs (uReg r) := fun r hr => by
    rw [hag2 r (fun h => by subst h; omega), hag1 r (fun h => by subst h; omega)]
  let inv : ℕ → RAMState 32 → Prop := fun j st =>
    let ps := insertPrefixState e' S j
    SliceAt st.mem (baseWork + dwOffCand k_cut) ps.2 ∧
    MemPresOutside s.mem st.mem (baseWork + dwOffCand k_cut) (baseWork + dwOffRawV k_cut) ∧
    st.regs (uReg 17) = (if ps.1 then 1 else 0) ∧
    st.regs (uReg 18) = ps.2.length ∧
    st.regs (uReg 19) = j ∧ st.regs (uReg 20) = S.length ∧
    st.inp = s.inp ∧ st.out = s.out ∧
    (∀ r : UReg, r.val < 17 → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s3, hb3, hinv3, hx3⟩ :=
    rFor_execV (i := 19) (limReg := 20) (lim := .reg 11) (K := 44) (N := S.length)
      (by decide) hb2 (by dsimp [dwWorkSz, dwK1] at hV hS_lt ⊢; omega) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]; exact hb2.1 _) (by simp [RTerm.eval, hs2_low 11 (by decide), h11]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨by simp [insertPrefixState, SliceAt.nil], by rw [hm0, hs2_m]; exact MemPresOutside.refl _ _ _,
         by rw [hoth0 17 (by decide) (by decide), hs2_17]; rfl,
         by rw [hoth0 18 (by decide) (by decide), hr18]; rfl, hi_0, hlim0,
         hi0.trans (hi2.trans hi1), ho0.trans (ho2.trans ho1),
         fun r hr => by rw [hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega), hs2_low r hr]⟩)
      (fun j st hj hbd hinv => by
        obtain ⟨hsl, hpr, h17st, h18st, h19st, h20st, hist, host, hlow⟩ := hinv
        refine ⟨h19st, h20st, ?_⟩
        set ps := insertPrefixState e' S j
        have hps_len : ps.2.length = j + if ps.1 then 1 else 0 := insertPrefixState_len e' S j
        have hst3 : st.regs (uReg rWork) = baseWork := by rw [hlow rWork (by decide), h3]
        have hst12 : st.regs (uReg 12) = e' := by rw [hlow 12 (by decide), h12]
        have hst16 : st.regs (uReg 16) = sBase := by rw [hlow 16 (by decide), h16]
        set a := S.getD j 0
        have hread_a : memRead st.mem (sBase + j) = a := by
          rw [hpr _ (Or.inl (by omega))]; exact hS.getD hj
        obtain ⟨u1, bu1, mu1, iu1, ou1, ru21, gu1, xu1⟩ :=
          rAssign_execV (dst := 21) (e := .load (.add (.reg 16) (.reg 19))) hbd (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst16, h19st, max_le_iff]
                and_intros <;> first | exact hbd.memRead_le _ | (dsimp [dwWorkSz, dwOffCand] at hV hsBase_disj ⊢; omega))
        have hu1_21 : u1.regs (uReg 21) = a := by rw [ru21]; simp only [RTerm.eval, hst16, h19st, hread_a]
        have hu1_pres : ∀ r : UReg, r.val < 21 → u1.regs (uReg r) = st.regs (uReg r) := fun r hr =>
          gu1 r (fun h => by subst h; omega)
        -- Mid state after possibly placing `e'` before `a`:
        let psMid : Bool × List ℕ := if !ps.1 && e' < a then (true, ps.2 ++ [e']) else ps
        have hpsMid_len : psMid.2.length ≤ j + 1 := by
          dsimp only [psMid]; split_ifs with hcond
          · have hp0 : ps.1 = false := by cases h1 : ps.1 <;> simp_all
            simp only [hp0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hps_len
            rw [List.length_append, List.length_singleton]; omega
          · split_ifs at hps_len <;> omega
        let PMid : RAMState 32 → Prop := fun z =>
          SliceAt z.mem (baseWork + dwOffCand k_cut) psMid.2 ∧
          MemPresOutside st.mem z.mem (baseWork + dwOffCand k_cut) (baseWork + dwOffRawV k_cut) ∧
          z.regs (uReg 17) = (if psMid.1 then 1 else 0) ∧
          z.regs (uReg 18) = psMid.2.length ∧
          z.regs (uReg 21) = a ∧
          z.inp = u1.inp ∧ z.out = u1.out ∧
          (∀ r : UReg, r ≠ 17 → r ≠ 18 → r ≠ 21 → z.regs (uReg r) = st.regs (uReg r))
        obtain ⟨u2, bu2, hPMid, xu2⟩ :=
          rIfNz_execV (cond := .eq (.reg 17) (.const 0)) (K := 20) bu1 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
                and_intros <;> first | exact bu1.1 _ | omega | (split_ifs <;> omega))
            (P := PMid)
            (fun hnz0 t0 bt0 mt0 it0 ot0 agt0 => by
              have hps0 : ps.1 = false := by
                simp only [RTerm.eval, hu1_pres 17 (by decide), h17st] at hnz0
                cases h1 : ps.1
                · rfl
                · simp only [h1, ↓reduceIte, Nat.one_ne_zero] at hnz0; omega
              have hps_len0 : ps.2.length = j := by simp only [hps0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hps_len; exact hps_len
              have ht0_12 : t0.regs (uReg 12) = e' := by rw [agt0 (uReg 12) (by decide), hu1_pres 12 (by decide), hst12]
              have ht0_21 : t0.regs (uReg 21) = a := by rw [agt0 (uReg 21) (by decide), hu1_21]
              obtain ⟨t1, bt1, hPt1, xt1⟩ :=
                rIfNz_execV (cond := .lt (.reg 12) (.reg 21)) (K := 12) bt0 (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
                      and_intros <;> first | exact bt0.1 _ | omega | (split_ifs <;> omega))
                  (P := PMid)
                  (fun hnzLt w0 bw0 mw0 iw0 ow0 agw0 => by
                    have hlt : e' < a := by
                      simp only [RTerm.eval, ht0_12, ht0_21] at hnzLt
                      split_ifs at hnzLt with h <;> [exact h; omega]
                    have hmid_eq : psMid = (true, ps.2 ++ [e']) := by dsimp [psMid]; simp [hps0, hlt]
                    have hw0_3 : w0.regs (uReg rWork) = baseWork := by rw [agw0 (uReg rWork) (by decide), agt0 (uReg rWork) (by decide), hu1_pres rWork (by decide), hst3]
                    have hw0_12 : w0.regs (uReg 12) = e' := by rw [agw0 (uReg 12) (by decide), ht0_12]
                    have hw0_18 : w0.regs (uReg 18) = j := by rw [agw0 (uReg 18) (by decide), agt0 (uReg 18) (by decide), hu1_pres 18 (by decide), h18st, hps_len0]
                    obtain ⟨w1, bw1, mw1, iw1, ow1, agw1, xw1⟩ :=
                      rStore_execV (addr := .add (.add (.reg rWork) (.const (dwOffCand k_cut))) (.reg 18)) (val := .reg 12)
                        bw0 (by simp [RTerm.depth]) (by simp [RTerm.depth])
                        (by simp only [RTerm.maxVal, RTerm.eval, hw0_3, hw0_18, max_le_iff]
                            and_intros <;> (dsimp [dwWorkSz, dwOffCand, dwK1] at hV hS_lt ⊢; omega))
                        (by simp [RTerm.maxVal]; exact bw0.1 _)
                        (by simp only [RTerm.eval, hw0_3, hw0_18]; dsimp [dwWorkSz, dwOffCand, dwK1] at hM hS_lt ⊢; omega)
                    simp only [RTerm.eval, hw0_3, hw0_18, hw0_12] at mw1
                    have hw1_18 : w1.regs (uReg 18) = j := by rw [agw1 (uReg 18) (by decide), hw0_18]
                    obtain ⟨w2, bw2, mw2, iw2, ow2, rw18, gw2, xw2⟩ :=
                      rAssign_execV (dst := 18) (e := .add (.reg 18) (.const 1)) bw1 (by simp [RTerm.depth])
                        (by simp only [RTerm.maxVal, RTerm.eval, hw1_18, max_le_iff]
                            and_intros <;> (dsimp [dwWorkSz, dwK1] at hV hS_lt ⊢; omega))
                    simp only [RTerm.eval, hw1_18] at rw18
                    obtain ⟨w3, bw3, mw3, iw3, ow3, rw17, gw3, xw3⟩ :=
                      rAssign_execV (dst := 17) (e := .const 1) bw2 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
                    simp only [RTerm.eval] at rw17
                    have hpr_one : MemPresOutside st.mem w3.mem (baseWork + dwOffCand k_cut + j) (baseWork + dwOffCand k_cut + j + 1) := by
                      rw [mw3, mw2, mw1, mw0, mt0, mu1]; exact MemPresOutside.memWrite_in le_rfl (by omega)
                    refine ⟨w3, bw3, ⟨?_, hpr_one.mono (by omega) (by dsimp [dwOffCand, dwOffRawV, dwK1] at hS_lt ⊢; omega),
                      by rw [rw17, hmid_eq]; rfl,
                      by rw [gw3 18 (by decide), rw18, hmid_eq]; simp [hps_len0],
                      by rw [gw3 21 (by decide), gw2 21 (by decide), agw1 (uReg 21) (by decide), agw0 (uReg 21) (by decide), ht0_21],
                      iw3.trans (iw2.trans (iw1.trans (iw0.trans it0))),
                      ow3.trans (ow2.trans (ow1.trans (ow0.trans ot0))),
                      fun r h17' h18' h21' => by
                        rw [gw3 r h17', gw2 r h18', agw1 (uReg r) r.isLt, agw0 (uReg r) r.isLt, agt0 (uReg r) r.isLt, gu1 r h21']⟩,
                      (xw1.seq (xw2.seq xw3)).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
                    rw [hmid_eq]
                    refine (hsl.of_presOutside hpr_one (Or.inl (by omega))).append ?_
                    rw [hps_len0]
                    intro idx hidx
                    have h0 : idx = 0 := by simp at hidx; omega
                    subst h0; simp only [Nat.add_zero, List.getElem_cons_zero]
                    rw [mw3, mw2, mw1, memRead_memWrite_self])
                  (fun hzLt w0 bw0 mw0 iw0 ow0 agw0 => by
                    have hnlt : ¬ (e' < a) := by
                      simp only [RTerm.eval, ht0_12, ht0_21] at hzLt
                      intro h; simp only [h, ↓reduceIte] at hzLt; omega
                    have hmid_eq : psMid = ps := by dsimp [psMid]; simp [hnlt]
                    refine ⟨w0, bw0, ⟨by rw [mw0, mt0, mu1, hmid_eq]; exact hsl,
                      by rw [mw0, mt0, mu1]; exact MemPresOutside.refl _ _ _,
                      by rw [agw0 (uReg 17) (by decide), agt0 (uReg 17) (by decide), hu1_pres 17 (by decide), h17st, hmid_eq],
                      by rw [agw0 (uReg 18) (by decide), agt0 (uReg 18) (by decide), hu1_pres 18 (by decide), h18st, hmid_eq],
                      by rw [agw0 (uReg 21) (by decide), ht0_21],
                      iw0.trans it0, ow0.trans ot0,
                      fun r _ _ h21' => by rw [agw0 (uReg r) r.isLt, agt0 (uReg r) r.isLt, gu1 r h21']⟩,
                      (ExecV.skip bw0).mono (by omega) le_rfl le_rfl⟩)
              exact ⟨t1, bt1, hPt1, xt1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
            (fun hz0 t0 bt0 mt0 it0 ot0 agt0 => by
              have hps1 : ps.1 = true := by
                simp only [RTerm.eval, hu1_pres 17 (by decide), h17st] at hz0
                cases h1 : ps.1
                · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hz0; omega
                · rfl
              have hmid_eq : psMid = ps := by dsimp [psMid]; simp [hps1]
              refine ⟨t0, bt0, ⟨by rw [mt0, mu1, hmid_eq]; exact hsl,
                by rw [mt0, mu1]; exact MemPresOutside.refl _ _ _,
                by rw [agt0 (uReg 17) (by decide), hu1_pres 17 (by decide), h17st, hmid_eq],
                by rw [agt0 (uReg 18) (by decide), hu1_pres 18 (by decide), h18st, hmid_eq],
                by rw [agt0 (uReg 21) (by decide), hu1_21],
                it0, ot0, fun r _ _ h21' => by rw [agt0 (uReg r) r.isLt, gu1 r h21']⟩,
                (ExecV.skip bt0).mono (by omega) le_rfl le_rfl⟩)
        obtain ⟨hslM, hprM, h17M, h18M, h21M, iu2, ou2, hothM⟩ := hPMid
        have hu2_3 : u2.regs (uReg rWork) = baseWork := by rw [hothM rWork (by decide) (by decide) (by decide), hst3]
        -- Append `a` at `cand[r18]` and increment `r18`
        obtain ⟨u3, bu3, mu3, iu3, ou3, ag3, xu3⟩ :=
          rStore_execV (addr := .add (.add (.reg rWork) (.const (dwOffCand k_cut))) (.reg 18)) (val := .reg 21)
            bu2 (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu2_3, h18M, max_le_iff]
                and_intros <;> (dsimp [dwWorkSz, dwOffCand, dwK1] at hV hS_lt ⊢; omega))
            (by simp [RTerm.maxVal]; exact bu2.1 _)
            (by simp only [RTerm.eval, hu2_3, h18M]; dsimp [dwWorkSz, dwOffCand, dwK1] at hM hS_lt ⊢; omega)
        simp only [RTerm.eval, hu2_3, h18M, h21M] at mu3
        have hu3_18 : u3.regs (uReg 18) = psMid.2.length := by rw [ag3 (uReg 18) (by decide), h18M]
        obtain ⟨u4, bu4, mu4, iu4, ou4, ru18, gu4, xu4⟩ :=
          rAssign_execV (dst := 18) (e := .add (.reg 18) (.const 1)) bu3 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu3_18, max_le_iff]
                and_intros <;> (dsimp [dwWorkSz, dwK1] at hV hS_lt ⊢; omega))
        simp only [RTerm.eval, hu3_18] at ru18
        have hps_next : insertPrefixState e' S (j + 1) = (psMid.1, psMid.2 ++ [a]) := by
          simp only [insertPrefixState, psMid, ps, a]
          split_ifs <;> simp [List.append_assoc]
        have hpr_oneA : MemPresOutside u2.mem u4.mem
            (baseWork + dwOffCand k_cut + psMid.2.length) (baseWork + dwOffCand k_cut + psMid.2.length + 1) := by
          rw [mu4, mu3]; exact MemPresOutside.memWrite_in le_rfl (by omega)
        refine ⟨u4, bu4, by rw [gu4 19 (by decide), ag3 (uReg 19) (by decide), hothM 19 (by decide) (by decide) (by decide), h19st],
          by rw [gu4 20 (by decide), ag3 (uReg 20) (by decide), hothM 20 (by decide) (by decide) (by decide), h20st],
          (xu1.seq (xu2.seq (xu3.seq xu4))).mono (by simp [RTerm.steps]) le_rfl le_rfl,
          fun stN hmN hiN hoN h19N hothN => ?_⟩
        refine ⟨?_, ?_,
          by rw [hothN 17 (by decide), gu4 17 (by decide), ag3 (uReg 17) (by decide), h17M, hps_next],
          by rw [hothN 18 (by decide), ru18, hps_next]; simp, h19N,
          by rw [hothN 20 (by decide), gu4 20 (by decide), ag3 (uReg 20) (by decide), hothM 20 (by decide) (by decide) (by decide), h20st],
          hiN.trans (iu4.trans (iu3.trans (iu2.trans (iu1.trans hist)))),
          hoN.trans (ou4.trans (ou3.trans (ou2.trans (ou1.trans host)))),
          fun r hr => by
            rw [hothN r (fun h => by subst h; omega), gu4 r (fun h => by subst h; omega),
                ag3 (uReg r) r.isLt, hothM r (fun h => by subst h; omega) (fun h => by subst h; omega) (fun h => by subst h; omega), hlow r hr]⟩
        · rw [hmN, hps_next]
          refine (hslM.of_presOutside hpr_oneA (Or.inl le_rfl)).append ?_
          intro idx hidx
          have h0 : idx = 0 := by simp at hidx; omega
          subst h0; simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [mu4, mu3, memRead_memWrite_self]
        · rw [hmN]
          exact (hpr.trans hprM).trans (hpr_oneA.mono (by omega) (by dsimp [dwOffCand, dwOffRawV, dwK1] at hS_lt ⊢; omega)))
  obtain ⟨hsl3, hpr3, h17_3, h18_3, _, _, hi3, ho3, hlow3⟩ := hinv3
  set psF := insertPrefixState e' S S.length
  have hpsF_len : psF.2.length = S.length + if psF.1 then 1 else 0 := insertPrefixState_len e' S S.length
  have hfull := insertPrefixState_full e' S he'_not
  -- Final conditional append if `placed = 0`
  let PF : RAMState 32 → Prop := fun z =>
    SliceAt z.mem (baseWork + dwOffCand k_cut) (insertSorted e' S) ∧
    MemPresOutside s.mem z.mem (baseWork + dwOffCand k_cut) (baseWork + dwOffRawV k_cut) ∧
    z.inp = s.inp ∧ z.out = s.out ∧
    (∀ r : UReg, r.val < 17 → z.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s4, hb4, hPF, hx4⟩ :=
    rIfNz_execV (cond := .eq (.reg 17) (.const 0)) (K := 10) hb3 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
          and_intros <;> first | exact hb3.1 _ | omega | (split_ifs <;> omega))
      (P := PF)
      (fun hnz t0 bt0 mt0 it0 ot0 agt0 => by
        have hp0 : psF.1 = false := by
          simp only [RTerm.eval, h17_3] at hnz
          cases h1 : psF.1
          · rfl
          · simp only [h1, ↓reduceIte, Nat.one_ne_zero] at hnz; omega
        have hlen0 : psF.2.length = S.length := by simp only [hp0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpsF_len; exact hpsF_len
        have hres : psF.2 ++ [e'] = insertSorted e' S := by simpa [psF, hp0] using hfull
        have ht0_3 : t0.regs (uReg rWork) = baseWork := by rw [agt0 (uReg rWork) (by decide), hlow3 rWork (by decide), h3]
        have ht0_12 : t0.regs (uReg 12) = e' := by rw [agt0 (uReg 12) (by decide), hlow3 12 (by decide), h12]
        have ht0_18 : t0.regs (uReg 18) = S.length := by rw [agt0 (uReg 18) (by decide), h18_3, hlen0]
        obtain ⟨t1, bt1, mt1, it1, ot1, ag1, xt1⟩ :=
          rStore_execV (addr := .add (.add (.reg rWork) (.const (dwOffCand k_cut))) (.reg 18)) (val := .reg 12)
            bt0 (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht0_3, ht0_18, max_le_iff]
                and_intros <;> (dsimp [dwWorkSz, dwOffCand, dwK1] at hV hS_lt ⊢; omega))
            (by simp [RTerm.maxVal]; exact bt0.1 _)
            (by simp only [RTerm.eval, ht0_3, ht0_18]; dsimp [dwWorkSz, dwOffCand, dwK1] at hM hS_lt ⊢; omega)
        simp only [RTerm.eval, ht0_3, ht0_18, ht0_12] at mt1
        have hpr_one : MemPresOutside s3.mem t1.mem (baseWork + dwOffCand k_cut + S.length) (baseWork + dwOffCand k_cut + S.length + 1) := by
          rw [mt1, mt0]; exact MemPresOutside.memWrite_in le_rfl (by omega)
        refine ⟨t1, bt1, ⟨?_, hpr3.trans (hpr_one.mono (by omega) (by dsimp [dwOffCand, dwOffRawV, dwK1] at hS_lt ⊢; omega)),
          it1.trans (it0.trans hi3), ot1.trans (ot0.trans ho3),
          fun r hr => by rw [ag1 (uReg r) r.isLt, agt0 (uReg r) r.isLt, hlow3 r hr]⟩,
          xt1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
        rw [← hres]
        refine (hsl3.of_presOutside hpr_one (Or.inl (by omega))).append ?_
        rw [hlen0]
        intro idx hidx
        have h0 : idx = 0 := by simp at hidx; omega
        subst h0; simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [mt1, memRead_memWrite_self])
      (fun hz t0 bt0 mt0 it0 ot0 agt0 => by
        have hp1 : psF.1 = true := by
          simp only [RTerm.eval, h17_3] at hz
          cases h1 : psF.1
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hz; omega
          · rfl
        have hres : psF.2 = insertSorted e' S := by simpa [psF, hp1] using hfull
        refine ⟨t0, bt0, ⟨by rw [mt0, ← hres]; exact hsl3, by rw [mt0]; exact hpr3,
          it0.trans hi3, ot0.trans ho3, fun r hr => by rw [agt0 (uReg r) r.isLt, hlow3 r hr]⟩,
          (ExecV.skip bt0).mono (by omega) le_rfl le_rfl⟩)
  obtain ⟨hsl4, hpr4, hi4, ho4, hlow4⟩ := hPF
  exact ⟨s4, hb4, hsl4, hpr4, hi4, ho4, hlow4,
    (hx1.seq (hx2.seq (hx3.seq hx4))).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

private def progCheckInBufB (k_cut : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign 16 (.const 0),
    rFor 17 18 (.reg 15) (rSeq [
      rAssign 19 (.add (.add (.reg rWork) (.const (dwOffBufB k_cut))) (.mul (.reg 17) (.const (dwK1 k_cut)))),
      rAssign 20 (.const 1),
      rFor 21 22 (.add (.reg 11) (.const 1)) (
        rIfNz (.eq (.load (.add (.reg 19) (.reg 21)))
                   (.load (.add (.add (.reg rWork) (.const (dwOffCand k_cut))) (.reg 21))))
          .skip (rAssign 20 (.const 0))),
      rIfNz (.reg 20) (rAssign 16 (.const 1)) .skip
    ])
  ]

private lemma progCheckInBufB_execV (k_cut : ℕ)
    {baseWork m V M : ℕ} {acc : List (List ℕ)} {cand : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (h11 : s.regs (uReg 11) = m)
    (h15 : s.regs (uReg 15) = acc.length)
    (hLayB : LayerAt s.mem (baseWork + dwOffBufB k_cut) k_cut (m + 1) acc)
    (hCand : SliceAt s.mem (baseWork + dwOffCand k_cut) cand)
    (hCand_len : cand.length = m + 1)
    (hm : m + 1 ≤ dwK1 k_cut)
    (hV : baseWork + dwWorkSz k_cut + 20 ≤ V) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 16) = (if acc.contains cand = true then 1 else 0) ∧
      (∀ r : UReg, r.val < 16 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progCheckInBufB k_cut) s s' (dwCLay k_cut * (dwK1 k_cut * 24 + 38) + 15) V M := by
  have hCL_le_Sz : dwCLay k_cut ≤ dwLaySz k_cut := Nat.le_mul_of_pos_right _ (by dsimp [dwK1]; omega)
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr16, hag1, hx1⟩ :=
    rAssign_execV (dst := 16) (e := .const 0) hs (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
  simp only [RTerm.eval] at hr16
  let invOut : ℕ → RAMState 32 → Prop := fun bIdx st =>
    st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
    st.regs (uReg 16) = (if (acc.take bIdx).contains cand = true then 1 else 0) ∧
    st.regs (uReg 17) = bIdx ∧ st.regs (uReg 18) = acc.length ∧
    (∀ r : UReg, r.val < 16 → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s2, hb2, hinv2, hx2⟩ :=
    rFor_execV (i := 17) (limReg := 18) (lim := .reg 15) (K := (m + 1) * 22 + 32) (N := acc.length)
      (by decide) hb1 (by have := hLayB.1; dsimp [dwWorkSz] at hV ⊢; omega) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]; exact hb1.1 _) (by simp [RTerm.eval, hag1 15 (by decide), h15]) (inv := invOut)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨hm0.trans hm1, hi0.trans hi1, ho0.trans ho1,
         by rw [hoth0 16 (by decide) (by decide), hr16]; simp, hi_0, hlim0,
         fun r hr => by rw [hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega), hag1 r (fun h => by subst h; omega)]⟩)
      (fun bIdx st hbIdx hbd hinv => by
        obtain ⟨hmst, hist, host, h16st, h17st, h18st, hlow⟩ := hinv
        refine ⟨h17st, h18st, ?_⟩
        set B := acc[bIdx]'hbIdx
        have hB_len : B.length = m + 1 := (hLayB.2 bIdx hbIdx).1
        have hB_sl : SliceAt s.mem (baseWork + dwOffBufB k_cut + bIdx * dwK1 k_cut) B := (hLayB.2 bIdx hbIdx).2
        have hst3 : st.regs (uReg rWork) = baseWork := by rw [hlow rWork (by decide), h3]
        have hst11 : st.regs (uReg 11) = m := by rw [hlow 11 (by decide), h11]
        have hbBase_hi : baseWork + dwOffBufB k_cut + bIdx * dwK1 k_cut + (m + 1) ≤ baseWork + dwOffCand k_cut := by
          have hL1 := hLayB.1
          have hmul : (bIdx + 1) * dwK1 k_cut ≤ dwCLay k_cut * dwK1 k_cut := Nat.mul_le_mul_right _ (by omega)
          have hstep : bIdx * dwK1 k_cut + (m + 1) ≤ (bIdx + 1) * dwK1 k_cut := by rw [Nat.add_mul, Nat.one_mul]; omega
          dsimp [dwOffCand, dwOffBufB, dwLaySz]; omega
        obtain ⟨u1, bu1, mu1, iu1, ou1, ru19, gu1, xu1⟩ :=
          rAssign_execV (dst := 19)
            (e := .add (.add (.reg rWork) (.const (dwOffBufB k_cut))) (.mul (.reg 17) (.const (dwK1 k_cut)))) hbd
            (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst3, h17st, max_le_iff]
                have hL1 := hLayB.1
                and_intros <;> (dsimp [dwWorkSz, dwOffCand, dwOffBufB, dwK1] at hbBase_hi hV ⊢; omega))
        simp only [RTerm.eval, hst3, h17st] at ru19
        obtain ⟨u2, bu2, mu2, iu2, ou2, ru20, gu2, xu2⟩ :=
          rAssign_execV (dst := 20) (e := .const 1) bu1 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
        simp only [RTerm.eval] at ru20
        have hu2_m : u2.mem = s.mem := mu2.trans (mu1.trans hmst)
        have hu2_19 : u2.regs (uReg 19) = baseWork + dwOffBufB k_cut + bIdx * dwK1 k_cut := by rw [gu2 19 (by decide), ru19]
        have hu2_pres : ∀ r : UReg, r.val < 19 → u2.regs (uReg r) = st.regs (uReg r) := fun r hr => by
          rw [gu2 r (fun h => by subst h; omega), gu1 r (fun h => by subst h; omega)]
        -- Inner equality loop `k = 0 .. m`
        let invEq : ℕ → RAMState 32 → Prop := fun k z =>
          z.mem = s.mem ∧ z.inp = u2.inp ∧ z.out = u2.out ∧
          z.regs (uReg 20) = (if (∀ j < k, B.getD j 0 = cand.getD j 0) then 1 else 0) ∧
          z.regs (uReg 21) = k ∧ z.regs (uReg 22) = m + 1 ∧
          (∀ r : UReg, r.val < 20 → z.regs (uReg r) = u2.regs (uReg r))
        obtain ⟨u3, bu3, hinvEq, xu3⟩ :=
          rFor_execV (i := 21) (limReg := 22) (lim := .add (.reg 11) (.const 1)) (K := 18) (N := m + 1)
            (by decide) bu2 (by dsimp [dwWorkSz, dwK1] at hV hm ⊢; omega) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu2_pres 11 (by decide), hst11, max_le_iff]
                and_intros <;> (dsimp [dwWorkSz, dwK1] at hV hm ⊢; omega))
            (by simp [RTerm.eval, hu2_pres 11 (by decide), hst11]) (inv := invEq)
            (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
              ⟨hm0.trans hu2_m, hi0, ho0, by rw [hoth0 20 (by decide) (by decide), ru20]; simp, hi_0, hlim0,
               fun r hr => hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega)⟩)
            (fun k z hk hbdz hiz => by
              obtain ⟨hmz, hiz_i, hiz_o, h20z, h21z, h22z, hothz⟩ := hiz
              refine ⟨h21z, h22z, ?_⟩
              have hz3 : z.regs (uReg rWork) = baseWork := by rw [hothz rWork (by decide), hu2_pres rWork (by decide), hst3]
              have hz19 : z.regs (uReg 19) = baseWork + dwOffBufB k_cut + bIdx * dwK1 k_cut := by rw [hothz 19 (by decide), hu2_19]
              have hread_B : memRead z.mem (baseWork + dwOffBufB k_cut + bIdx * dwK1 k_cut + k) = B.getD k 0 := by
                rw [hmz]; exact hB_sl.getD (by omega)
              have hread_C : memRead z.mem (baseWork + dwOffCand k_cut + k) = cand.getD k 0 := by
                rw [hmz]; exact hCand.getD (by omega)
              let PEq : RAMState 32 → Prop := fun w =>
                w.mem = z.mem ∧ w.inp = z.inp ∧ w.out = z.out ∧
                w.regs (uReg 20) = (if (∀ j < k + 1, B.getD j 0 = cand.getD j 0) then 1 else 0) ∧
                (∀ r : UReg, r ≠ 20 → w.regs (uReg r) = z.regs (uReg r))
              obtain ⟨w1, bw1, hPw1, xw1⟩ :=
                rIfNz_execV
                  (cond := .eq (.load (.add (.reg 19) (.reg 21)))
                               (.load (.add (.add (.reg rWork) (.const (dwOffCand k_cut))) (.reg 21))))
                  (K := 2) hbdz (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, hz3, hz19, h21z, max_le_iff]
                      and_intros <;> first | exact hbdz.memRead_le _ |
                        (dsimp [dwWorkSz, dwOffCand, dwOffBufB, dwK1] at hbBase_hi hV hm ⊢; omega) | (split_ifs <;> omega))
                  (P := PEq)
                  (fun hnz t0 bt0 mt0 it0 ot0 agt0 => by
                    have heq : B.getD k 0 = cand.getD k 0 := by
                      simp only [RTerm.eval, hz3, hz19, h21z, hread_B, hread_C] at hnz
                      split_ifs at hnz with h <;> [exact h; omega]
                    have hiff : (∀ j < k + 1, B.getD j 0 = cand.getD j 0) ↔ (∀ j < k, B.getD j 0 = cand.getD j 0) :=
                      ⟨fun h j hj => h j (by omega), fun h j hj => by
                        by_cases hjk : j = k
                        · subst hjk; exact heq
                        · exact h j (by omega)⟩
                    refine ⟨t0, bt0, ⟨mt0, it0, ot0, ?_, fun r _ => agt0 (uReg r) r.isLt⟩,
                      (ExecV.skip bt0).mono (by omega) le_rfl le_rfl⟩
                    rw [agt0 (uReg 20) (by decide), h20z]; simp only [hiff])
                  (fun hz t0 bt0 mt0 it0 ot0 agt0 => by
                    have hne : B.getD k 0 ≠ cand.getD k 0 := by
                      simp only [RTerm.eval, hz3, hz19, h21z, hread_B, hread_C] at hz
                      intro h; simp only [h, ↓reduceIte] at hz; omega
                    obtain ⟨t1, bt1, mt1, it1, ot1, rt1, gt1, xt1⟩ :=
                      rAssign_execV (dst := 20) (e := .const 0) bt0 (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
                    have hnot : ¬ (∀ j < k + 1, B.getD j 0 = cand.getD j 0) := fun h => hne (h k (by omega))
                    refine ⟨t1, bt1, ⟨mt1.trans mt0, it1.trans it0, ot1.trans ot0, ?_,
                      fun r hr => by rw [gt1 r hr, agt0 (uReg r) r.isLt]⟩, xt1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
                    rw [rt1, RTerm.eval]; simp only [hnot, ↓reduceIte])
              obtain ⟨mw1, iw1, ow1, rw1, gw1⟩ := hPw1
              refine ⟨w1, bw1, by rw [gw1 21 (by decide), h21z], by rw [gw1 22 (by decide), h22z],
                xw1.mono (by simp [RTerm.steps]) le_rfl le_rfl,
                fun stN hmN hiN hoN h21N hothN =>
                  ⟨hmN.trans (mw1.trans hmz), hiN.trans (iw1.trans hiz_i), hoN.trans (ow1.trans hiz_o),
                   by rw [hothN 20 (by decide), rw1], h21N,
                   by rw [hothN 22 (by decide), gw1 22 (by decide), h22z],
                   fun r hr => by rw [hothN r (fun h => by subst h; omega), gw1 r (fun h => by subst h; omega), hothz r hr]⟩⟩)
        obtain ⟨hu3_m, hu3_i, hu3_o, hu3_20, _, _, hu3_oth⟩ := hinvEq
        have hBeq_iff : (∀ j < m + 1, B.getD j 0 = cand.getD j 0) ↔ B = cand := by
          constructor
          · intro hall
            apply List.ext_getElem (by omega)
            intro j hj1 hj2
            have h1 := hall j (by omega)
            rwa [List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hj2] at h1
          · intro heq j _; rw [heq]
        simp only [hBeq_iff] at hu3_20
        have htake_c : (acc.take (bIdx + 1)).contains cand = ((acc.take bIdx).contains cand || (B == cand)) := by
          have hm_iff : cand ∈ acc.take (bIdx + 1) ↔ cand ∈ acc.take bIdx ∨ B = cand := by
            rw [List.take_succ_eq_append_getElem hbIdx, List.mem_append, List.mem_singleton, eq_comm]
          cases h1 : (acc.take (bIdx + 1)).contains cand <;> cases h2 : ((acc.take bIdx).contains cand || (B == cand))
          · rfl
          · exfalso; rw [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at h2
            have ht := hm_iff.mpr h2; rw [← List.contains_iff_mem] at ht; exact Bool.noConfusion (ht.symm.trans h1)
          · exfalso; rw [List.contains_iff_mem, hm_iff] at h1
            rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h2
            rcases h1 with h1 | h1
            · rw [← List.contains_iff_mem] at h1; exact Bool.noConfusion (h1.symm.trans h2.1)
            · exact h2.2 h1
          · rfl
        let P4 : RAMState 32 → Prop := fun z =>
          z.mem = s.mem ∧ z.inp = u3.inp ∧ z.out = u3.out ∧
          z.regs (uReg 16) = (if (acc.take (bIdx + 1)).contains cand = true then 1 else 0) ∧
          (∀ r : UReg, r.val < 19 → r ≠ 16 → z.regs (uReg r) = st.regs (uReg r))
        obtain ⟨u4, bu4, hP4, xu4⟩ :=
          rIfNz_execV (cond := .reg 20) (K := 2) bu3 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact bu3.1 _)
            (P := P4)
            (fun hnz t0 bt0 mt0 it0 ot0 agt0 => by
              have hBeq : B = cand := by simp only [RTerm.eval, hu3_20] at hnz; split_ifs at hnz with h <;> [exact h; omega]
              obtain ⟨t1, bt1, mt1, it1, ot1, rt1, gt1, xt1⟩ :=
                rAssign_execV (dst := 16) (e := .const 1) bt0 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
              refine ⟨t1, bt1, ⟨mt1.trans (mt0.trans hu3_m), it1.trans it0, ot1.trans ot0, ?_,
                fun r hr h16' => by rw [gt1 r h16', agt0 (uReg r) r.isLt, hu3_oth r (by omega), hu2_pres r hr]⟩,
                xt1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
              rw [rt1, RTerm.eval, htake_c, hBeq]; simp)
            (fun hz t0 bt0 mt0 it0 ot0 agt0 => by
              have hBne : B ≠ cand := by
                simp only [RTerm.eval, hu3_20] at hz; intro h; simp only [h, ↓reduceIte] at hz; omega
              refine ⟨t0, bt0, ⟨mt0.trans hu3_m, it0, ot0, ?_,
                fun r hr _ => by rw [agt0 (uReg r) r.isLt, hu3_oth r (by omega), hu2_pres r hr]⟩,
                (ExecV.skip bt0).mono (by omega) le_rfl le_rfl⟩
              rw [agt0 (uReg 16) (by decide), hu3_oth 16 (by decide), hu2_pres 16 (by decide), h16st, htake_c]
              simp only [beq_false_of_ne hBne, Bool.or_false])
        obtain ⟨hu4_m, hu4_i, hu4_o, hu4_16, hu4_pres⟩ := hP4
        refine ⟨u4, bu4, by rw [hu4_pres 17 (by decide) (by decide), h17st],
          by rw [hu4_pres 18 (by decide) (by decide), h18st],
          (xu1.seq (xu2.seq (xu3.seq xu4))).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl,
          fun stN hmN hiN hoN h17N hothN =>
            ⟨hmN.trans hu4_m, hiN.trans (hu4_i.trans (hu3_i.trans (iu2.trans (iu1.trans hist)))),
             hoN.trans (hu4_o.trans (hu3_o.trans (ou2.trans (ou1.trans host)))),
             by rw [hothN 16 (by decide), hu4_16], h17N,
             by rw [hothN 18 (by decide), hu4_pres 18 (by decide) (by decide), h18st],
             fun r hr => by rw [hothN r (fun h => by subst h; omega), hu4_pres r (by omega) (fun h => by subst h; omega), hlow r hr]⟩⟩)
  obtain ⟨hm2, hi2, ho2, h16_2, _, _, hlow2⟩ := hinv2
  rw [List.take_length] at h16_2
  have hmul : acc.length * ((m + 1) * 22 + 32 + 4) ≤ dwCLay k_cut * (dwK1 k_cut * 24 + 38) :=
    Nat.mul_le_mul hLayB.1 (by omega)
  exact ⟨s2, hb2, hm2, hi2, ho2, h16_2, hlow2, (hx1.seq hx2).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

private def progCopyCandToBufB (k_cut : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign 19 (.add (.add (.reg rWork) (.const (dwOffBufB k_cut))) (.mul (.reg 15) (.const (dwK1 k_cut)))),
    rFor 21 22 (.add (.reg 11) (.const 1)) (
      rStore (.add (.reg 19) (.reg 21))
             (.load (.add (.add (.reg rWork) (.const (dwOffCand k_cut))) (.reg 21)))),
    rStore (.add (.reg rWork) (.const slotNextLen)) (.add (.reg 15) (.const 1))
  ]

private lemma progCopyCandToBufB_execV (k_cut : ℕ)
    {baseWork m V M : ℕ} {acc : List (List ℕ)} {cand : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (h11 : s.regs (uReg 11) = m)
    (h15 : s.regs (uReg 15) = acc.length)
    (hLayB : LayerAt s.mem (baseWork + dwOffBufB k_cut) k_cut (m + 1) acc)
    (hCand : SliceAt s.mem (baseWork + dwOffCand k_cut) cand)
    (hCand_len : cand.length = m + 1)
    (hm : m + 1 ≤ dwK1 k_cut)
    (hcap : acc.length < dwCLay k_cut)
    (hV : baseWork + dwWorkSz k_cut + 20 ≤ V)
    (hM : baseWork + dwWorkSz k_cut ≤ M) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      LayerAt s'.mem (baseWork + dwOffBufB k_cut) k_cut (m + 1) (acc ++ [cand]) ∧
      memRead s'.mem (baseWork + slotNextLen) = acc.length + 1 ∧
      (∀ a, a ≠ baseWork + slotNextLen → (a < baseWork + dwOffBufB k_cut ∨ baseWork + dwOffCand k_cut ≤ a) →
        memRead s'.mem a = memRead s.mem a) ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 16 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progCopyCandToBufB k_cut) s s' (dwK1 k_cut * 16 + 30) V M := by
  have hCL_le_Sz : dwCLay k_cut ≤ dwLaySz k_cut := Nat.le_mul_of_pos_right _ (by dsimp [dwK1]; omega)
  set dstBase := baseWork + dwOffBufB k_cut + acc.length * dwK1 k_cut
  have hdst_hi : dstBase + (m + 1) ≤ baseWork + dwOffCand k_cut := by
    have hmul : (acc.length + 1) * dwK1 k_cut ≤ dwCLay k_cut * dwK1 k_cut := Nat.mul_le_mul_right _ (by omega)
    have hstep : acc.length * dwK1 k_cut + (m + 1) ≤ (acc.length + 1) * dwK1 k_cut := by rw [Nat.add_mul, Nat.one_mul]; omega
    dsimp [dstBase, dwOffCand, dwOffBufB, dwLaySz]; omega
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr19, hag1, hx1⟩ :=
    rAssign_execV (dst := 19)
      (e := .add (.add (.reg rWork) (.const (dwOffBufB k_cut))) (.mul (.reg 15) (.const (dwK1 k_cut)))) hs
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, h3, h15, max_le_iff]
          dsimp only [dstBase] at hdst_hi
          and_intros <;> (dsimp [dwWorkSz, dwOffCand, dwOffBufB, dwK1] at hdst_hi hV ⊢; omega))
  have hs1_19 : s1.regs (uReg 19) = dstBase := by rw [hr19]; simp only [RTerm.eval, h3, h15, dstBase]
  let inv : ℕ → RAMState 32 → Prop := fun k st =>
    SliceAt st.mem dstBase (cand.take k) ∧
    MemPresOutside s.mem st.mem dstBase (dstBase + (m + 1)) ∧
    st.regs (uReg 19) = dstBase ∧ st.regs (uReg 21) = k ∧ st.regs (uReg 22) = m + 1 ∧
    st.inp = s.inp ∧ st.out = s.out ∧
    (∀ r : UReg, r.val < 16 → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s2, hb2, hinv2, hx2⟩ :=
    rFor_execV (i := 21) (limReg := 22) (lim := .add (.reg 11) (.const 1)) (K := 12) (N := m + 1)
      (by decide) hb1 (by dsimp [dwWorkSz, dwK1] at hV hm ⊢; omega) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hag1 11 (by decide), h11, max_le_iff]
          and_intros <;> (dsimp [dwWorkSz, dwK1] at hV hm ⊢; omega))
      (by simp [RTerm.eval, hag1 11 (by decide), h11]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨by simp [SliceAt.nil], by rw [hm0, hm1]; exact MemPresOutside.refl _ _ _,
         by rw [hoth0 19 (by decide) (by decide), hs1_19], hi_0, hlim0, hi0.trans hi1, ho0.trans ho1,
         fun r hr => by rw [hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega), hag1 r (fun h => by subst h; omega)]⟩)
      (fun k st hk hbd hinv => by
        obtain ⟨hsl, hpr, h19st, h21st, h22st, hist, host, hlow⟩ := hinv
        refine ⟨h21st, h22st, ?_⟩
        have hst3 : st.regs (uReg rWork) = baseWork := by rw [hlow rWork (by decide), h3]
        have hread_C : memRead st.mem (baseWork + dwOffCand k_cut + k) = cand[k]'(by omega) := by
          rw [hpr _ (Or.inr (by omega))]; exact hCand k (by omega)
        obtain ⟨u1, bu1, mu1, iu1, ou1, ag1, xu1⟩ :=
          rStore_execV (addr := .add (.reg 19) (.reg 21))
            (val := .load (.add (.add (.reg rWork) (.const (dwOffCand k_cut))) (.reg 21))) hbd
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, h19st, h21st, max_le_iff]
                and_intros <;> (dsimp [dwWorkSz, dwOffCand, dwK1] at hdst_hi hV hm ⊢; omega))
            (by simp only [RTerm.maxVal, RTerm.eval, hst3, h21st, max_le_iff]
                and_intros <;> first | exact hbd.memRead_le _ | (dsimp [dwWorkSz, dwOffCand, dwK1] at hV hm ⊢; omega))
            (by simp only [RTerm.eval, h19st, h21st]; dsimp [dwWorkSz, dwOffCand] at hdst_hi hM ⊢; omega)
        simp only [RTerm.eval, h19st, h21st, hst3, hread_C] at mu1
        have hpr_one : MemPresOutside st.mem u1.mem (dstBase + k) (dstBase + k + 1) := by
          rw [mu1]; exact MemPresOutside.memWrite_in le_rfl (by omega)
        refine ⟨u1, bu1, by rw [ag1 (uReg 21) (by decide), h21st], by rw [ag1 (uReg 22) (by decide), h22st],
          xu1.mono (by simp [RTerm.steps]) le_rfl le_rfl,
          fun stN hmN hiN hoN h21N hothN => ?_⟩
        refine ⟨?_, hpr.trans (by rw [hmN]; exact hpr_one.mono (by omega) (by omega)),
          by rw [hothN 19 (by decide), ag1 (uReg 19) (by decide), h19st], h21N,
          by rw [hothN 22 (by decide), ag1 (uReg 22) (by decide), h22st],
          hiN.trans (iu1.trans hist), hoN.trans (ou1.trans host),
          fun r hr => by rw [hothN r (fun h => by subst h; omega), ag1 (uReg r) r.isLt, hlow r hr]⟩
        rw [hmN, List.take_succ_eq_append_getElem (by omega)]
        refine (hsl.of_presOutside hpr_one (Or.inl (by rw [List.length_take_of_le (by omega)]))).append ?_
        rw [List.length_take_of_le (by omega)]
        intro idx hidx
        have h0 : idx = 0 := by simp at hidx; omega
        subst h0; simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [mu1, memRead_memWrite_self])
  obtain ⟨hsl2, hpr2, _, _, _, hi2, ho2, hlow2⟩ := hinv2
  rw [← hCand_len, List.take_length] at hsl2
  have hs2_3 : s2.regs (uReg rWork) = baseWork := by rw [hlow2 rWork (by decide), h3]
  have hs2_15 : s2.regs (uReg 15) = acc.length := by rw [hlow2 15 (by decide), h15]
  obtain ⟨s3, hb3, hm3, hi3, ho3, ag3, hx3⟩ :=
    rStore_execV (addr := .add (.reg rWork) (.const slotNextLen)) (val := .add (.reg 15) (.const 1)) hb2
      (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs2_3, max_le_iff]; and_intros <;> (dsimp [dwWorkSz, slotNextLen] at hV ⊢; omega))
      (by simp only [RTerm.maxVal, RTerm.eval, hs2_15, max_le_iff]; and_intros <;> (dsimp [dwWorkSz] at hV ⊢; omega))
      (by simp only [RTerm.eval, hs2_3]; dsimp [dwWorkSz, slotNextLen] at hM ⊢; omega)
  simp only [RTerm.eval, hs2_3, hs2_15] at hm3
  refine ⟨s3, hb3, ?_, by rw [hm3, memRead_memWrite_self], ?_,
    hi3.trans hi2, ho3.trans ho2,
    fun r hr => by rw [ag3 (uReg r) r.isLt, hlow2 r hr],
    (hx1.seq (hx2.seq hx3)).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩
  · refine ⟨by simp; omega, fun idx hidx => ?_⟩
    by_cases hlt : idx < acc.length
    · rw [List.getElem_append_left hlt]
      obtain ⟨hl, hsl⟩ := hLayB.2 idx hlt
      refine ⟨hl, fun j hj => ?_⟩
      have hmul : (idx + 1) * dwK1 k_cut ≤ acc.length * dwK1 k_cut := Nat.mul_le_mul_right _ (by omega)
      have hstep : idx * dwK1 k_cut + j < acc.length * dwK1 k_cut := by rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      rw [hm3, memRead_memWrite_ne _ _ _ _ (by dsimp [slotNextLen, dwOffBufB]; omega),
          hpr2 _ (Or.inl (by dsimp [dstBase]; omega))]
      exact hsl j hj
    · have heq : idx = acc.length := by simp at hidx; omega
      subst heq
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
      refine ⟨hCand_len, fun j hj => ?_⟩
      rw [hm3, memRead_memWrite_ne _ _ _ _ (by dsimp [slotNextLen, dwOffBufB]; omega)]
      exact hsl2 j hj
  · intro a hne hdisj
    rw [hm3, memRead_memWrite_ne _ _ _ _ hne]
    exact hpr2 a (match hdisj with
      | Or.inl h1 => Or.inl (by dsimp [dstBase]; omega)
      | Or.inr h2 => Or.inr (by omega))

private def dwAddUniqueSteps (k_cut : ℕ) : ℕ :=
  dwCLay k_cut * (dwK1 k_cut * 24 + 38) + dwK1 k_cut * 16 + 65

private def progAddUnique (k_cut : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign 15 (.load (.add (.reg rWork) (.const slotNextLen))),
    progCheckInBufB k_cut,
    rIfNz (.eq (.reg 16) (.const 0)) (progCopyCandToBufB k_cut) .skip
  ]

private lemma progAddUnique_execV (k_cut : ℕ)
    {baseWork m V M : ℕ} {acc : List (List ℕ)} {cand : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (h11 : s.regs (uReg 11) = m)
    (hNext : memRead s.mem (baseWork + slotNextLen) = acc.length)
    (hLayB : LayerAt s.mem (baseWork + dwOffBufB k_cut) k_cut (m + 1) acc)
    (hCand : SliceAt s.mem (baseWork + dwOffCand k_cut) cand)
    (hCand_len : cand.length = m + 1)
    (hm : m + 1 ≤ dwK1 k_cut)
    (hcap : ¬ acc.contains cand = true → acc.length < dwCLay k_cut)
    (hV : baseWork + dwWorkSz k_cut + 20 ≤ V)
    (hM : baseWork + dwWorkSz k_cut ≤ M) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      LayerAt s'.mem (baseWork + dwOffBufB k_cut) k_cut (m + 1) (addUnique acc cand) ∧
      memRead s'.mem (baseWork + slotNextLen) = (addUnique acc cand).length ∧
      (∀ a, a ≠ baseWork + slotNextLen → (a < baseWork + dwOffBufB k_cut ∨ baseWork + dwOffCand k_cut ≤ a) →
        memRead s'.mem a = memRead s.mem a) ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 15 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progAddUnique k_cut) s s' (dwAddUniqueSteps k_cut) V M := by
  have hCL_le_Sz : dwCLay k_cut ≤ dwLaySz k_cut := Nat.le_mul_of_pos_right _ (by dsimp [dwK1]; omega)
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr15, hag1, hx1⟩ :=
    rAssign_execV (dst := 15) (e := .load (.add (.reg rWork) (.const slotNextLen))) hs (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, h3, hNext, max_le_iff]
          have := hLayB.1; and_intros <;> (dsimp [dwWorkSz, slotNextLen] at hV ⊢; omega))
  simp only [RTerm.eval, h3, hNext] at hr15
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr16, hag2, hx2⟩ :=
    progCheckInBufB_execV k_cut hb1
      (by rw [hag1 rWork (by decide), h3]) (by rw [hag1 11 (by decide), h11]) hr15
      (by rw [hm1]; exact hLayB) (by rw [hm1]; exact hCand) hCand_len hm hV
  have hs2_m : s2.mem = s.mem := hm2.trans hm1
  have hs2_low : ∀ r : UReg, r.val < 15 → s2.regs (uReg r) = s.regs (uReg r) := fun r hr => by
    rw [hag2 r (by omega), hag1 r (fun h => by subst h; omega)]
  let P3 : RAMState 32 → Prop := fun z =>
    LayerAt z.mem (baseWork + dwOffBufB k_cut) k_cut (m + 1) (addUnique acc cand) ∧
    memRead z.mem (baseWork + slotNextLen) = (addUnique acc cand).length ∧
    (∀ a, a ≠ baseWork + slotNextLen → (a < baseWork + dwOffBufB k_cut ∨ baseWork + dwOffCand k_cut ≤ a) →
      memRead z.mem a = memRead s.mem a) ∧
    z.inp = s.inp ∧ z.out = s.out ∧
    (∀ r : UReg, r.val < 15 → z.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s3, hb3, hP3, hx3⟩ :=
    rIfNz_execV (cond := .eq (.reg 16) (.const 0)) (K := dwK1 k_cut * 16 + 30) hb2 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
          and_intros <;> first | exact hb2.1 _ | omega | (split_ifs <;> omega))
      (P := P3)
      (fun hnz t0 bt0 mt0 it0 ot0 agt0 => by
        have hnot : acc.contains cand = false := by
          simp only [RTerm.eval, hr16] at hnz
          cases h1 : acc.contains cand
          · rfl
          · simp only [h1, ↓reduceIte, Nat.one_ne_zero] at hnz; omega
        have hadd : addUnique acc cand = acc ++ [cand] := by unfold addUnique; rw [hnot]; rfl
        obtain ⟨t1, bt1, hLay1, hN1, hpr1, it1, ot1, gt1, xt1⟩ :=
          progCopyCandToBufB_execV k_cut bt0
            (by rw [agt0 (uReg rWork) (by decide), hs2_low rWork (by decide), h3])
            (by rw [agt0 (uReg 11) (by decide), hs2_low 11 (by decide), h11])
            (by rw [agt0 (uReg 15) (by decide), hag2 15 (by decide), hr15])
            (by rw [mt0, hs2_m]; exact hLayB) (by rw [mt0, hs2_m]; exact hCand) hCand_len hm
            (hcap (fun h => Bool.noConfusion (hnot.symm.trans h))) hV hM
        exact ⟨t1, bt1, ⟨by rw [hadd]; exact hLay1, by rw [hadd, List.length_append, List.length_singleton]; exact hN1,
          fun a h1 h2 => by rw [hpr1 a h1 h2, mt0, hs2_m],
          it1.trans (it0.trans (hi2.trans hi1)), ot1.trans (ot0.trans (ho2.trans ho1)),
          fun r hr => by rw [gt1 r (by omega), agt0 (uReg r) r.isLt, hs2_low r hr]⟩, xt1⟩)
      (fun hz t0 bt0 mt0 it0 ot0 agt0 => by
        have hmem : acc.contains cand = true := by
          simp only [RTerm.eval, hr16] at hz
          cases h1 : acc.contains cand
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hz; omega
          · rfl
        have hadd : addUnique acc cand = acc := by unfold addUnique; rw [hmem]; rfl
        exact ⟨t0, bt0, ⟨by rw [mt0, hs2_m, hadd]; exact hLayB, by rw [mt0, hs2_m, hadd]; exact hNext,
          fun a _ _ => by rw [mt0, hs2_m], it0.trans (hi2.trans hi1), ot0.trans (ho2.trans ho1),
          fun r hr => by rw [agt0 (uReg r) r.isLt, hs2_low r hr]⟩,
          (ExecV.skip bt0).mono (by omega) le_rfl le_rfl⟩)
  obtain ⟨hLay3, hN3, hpr3, hi3, ho3, hlow3⟩ := hP3
  exact ⟨s3, hb3, hLay3, hN3, hpr3, hi3, ho3, hlow3,
    (hx1.seq (hx2.seq hx3)).mono (by simp only [RTerm.steps, dwAddUniqueSteps]; omega) le_rfl le_rfl⟩

/-! ### Section 8F–8G: Layer Expansion (`progExpandLayer`) & Full Möbius Emitter (`progEmitMobiusAll`) -/

private lemma foldl_filter {α β : Type*} (l : List α) (p : α → Bool) (f : β → α → β) (init : β) :
    (l.filter p).foldl f init = l.foldl (fun acc x => if p x then f acc x else acc) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih init
    · simp only [↓reduceIte, List.foldl_cons]; exact ih (f init a)

private def expandStepE' (edges : List (ℕ × ℕ × ℕ)) (root : ℕ) (S : List ℕ) (e : ℕ)
    (acc : List (List ℕ)) (e' : ℕ) : List (List ℕ) :=
  if decide (root < e') && edgesTouch edges e e' && !S.contains e' then
    addUnique acc (insertSorted e' S)
  else acc

private def expandStepE (edges : List (ℕ × ℕ × ℕ)) (root : ℕ) (S : List ℕ)
    (acc : List (List ℕ)) (e : ℕ) : List (List ℕ) :=
  (List.range edges.length).foldl (expandStepE' edges root S e) acc

private def expandStepS (edges : List (ℕ × ℕ × ℕ)) (root : ℕ)
    (acc : List (List ℕ)) (S : List ℕ) : List (List ℕ) :=
  S.foldl (expandStepE edges root S) acc

private lemma expandStepE_eq (edges : List (ℕ × ℕ × ℕ)) (root : ℕ) (S : List ℕ)
    (acc : List (List ℕ)) (e : ℕ) :
    expandStepE edges root S acc e =
      (neighborEdgesAbove edges root e).foldl
        (fun a e' => if S.contains e' then a else addUnique a (insertSorted e' S)) acc := by
  unfold expandStepE neighborEdgesAbove
  rw [foldl_filter]
  congr 1; funext a e'
  unfold expandStepE'
  cases h1 : decide (root < e') && edgesTouch edges e e' <;> cases h2 : S.contains e' <;> simp

private lemma expandLayer_eq_foldl (edges : List (ℕ × ℕ × ℕ)) (root : ℕ) (layer : List (List ℕ)) :
    expandLayer edges root layer = layer.foldl (expandStepS edges root) [] := by
  unfold expandLayer expandStepS
  congr 1; funext acc S
  congr 1; funext acc₁ e
  exact (expandStepE_eq edges root S acc₁ e).symm

private lemma expandLayer_attachWireLens (Lw h : ℕ) (edges : List (ℕ × ℕ × ℕ)) (root : ℕ) (layer : List (List ℕ)) :
    expandLayer (attachWireLens Lw h edges) root layer = expandLayer edges root layer := by
  rw [expandLayer_eq_foldl, expandLayer_eq_foldl]
  congr 1; funext acc S
  unfold expandStepS
  congr 1; funext acc₁ e
  unfold expandStepE
  rw [attachWireLens_length]
  congr 1; funext a e'
  unfold expandStepE'
  rw [edgesTouch_attachWireLens]

private lemma connLayerAtRoot_attachWireLens (Lw h : ℕ) (edges : List (ℕ × ℕ × ℕ)) (root r : ℕ) :
    connLayerAtRoot (attachWireLens Lw h edges) root r = connLayerAtRoot edges root r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [connLayerAtRoot, ih, expandLayer_attachWireLens]

private lemma length_le_addUnique (acc : List (List ℕ)) (x : List ℕ) :
    acc.length ≤ (addUnique acc x).length := by
  unfold addUnique; split_ifs <;> simp

private lemma length_le_expandStepE' (edges : List (ℕ × ℕ × ℕ)) (root : ℕ) (S : List ℕ) (e : ℕ)
    (acc : List (List ℕ)) (e' : ℕ) : acc.length ≤ (expandStepE' edges root S e acc e').length := by
  unfold expandStepE'; split_ifs
  · exact length_le_addUnique _ _
  · exact le_rfl

private lemma length_le_expandStepE (edges : List (ℕ × ℕ × ℕ)) (root : ℕ) (S : List ℕ)
    (acc : List (List ℕ)) (e : ℕ) : acc.length ≤ (expandStepE edges root S acc e).length :=
  foldl_length_le_of_step _ _ (length_le_expandStepE' edges root S e) acc

private lemma length_le_expandStepS (edges : List (ℕ × ℕ × ℕ)) (root : ℕ)
    (acc : List (List ℕ)) (S : List ℕ) : acc.length ≤ (expandStepS edges root acc S).length :=
  foldl_length_le_of_step _ _ (length_le_expandStepE edges root S) acc

private lemma range_split (n k : ℕ) (hk : k ≤ n) :
    List.range n = List.range k ++ (List.range (n - k)).map (· + k) := by
  apply List.ext_getElem (by simp; omega)
  intro i hi1 hi2
  by_cases hik : i < k
  · rw [List.getElem_append_left (by simp; exact hik)]; simp
  · rw [List.getElem_append_right (by simp; omega)]; simp; omega

private lemma expandStepE'_le_expandLayer (edges : List (ℕ × ℕ × ℕ)) (root : ℕ) (layer : List (List ℕ))
    {sIdx ePos e' : ℕ} (hsIdx : sIdx < layer.length) (hePos : ePos < (layer[sIdx]'hsIdx).length)
    (he' : e' < edges.length) :
    let S := layer[sIdx]'hsIdx
    let acc0 := (layer.take sIdx).foldl (expandStepS edges root) []
    let acc1 := (S.take ePos).foldl (expandStepE edges root S) acc0
    let acc2 := (List.range e').foldl (expandStepE' edges root S (S[ePos]'hePos)) acc1
    (expandStepE' edges root S (S[ePos]'hePos) acc2 e').length ≤ (expandLayer edges root layer).length := by
  intro S acc0 acc1 acc2
  have h1 : (expandStepE' edges root S (S[ePos]'hePos) acc2 e').length ≤
      (expandStepE edges root S acc1 (S[ePos]'hePos)).length := by
    unfold expandStepE
    rw [range_split edges.length (e' + 1) (by omega), List.foldl_append]
    have hl : (List.range (e' + 1)).foldl (expandStepE' edges root S (S[ePos]'hePos)) acc1 =
        expandStepE' edges root S (S[ePos]'hePos) acc2 e' := by
      rw [List.range_succ, List.foldl_append]; rfl
    rw [hl]
    exact foldl_length_le_of_step _ _ (length_le_expandStepE' edges root S (S[ePos]'hePos)) _
  have h2 : (expandStepE edges root S acc1 (S[ePos]'hePos)).length ≤ (expandStepS edges root acc0 S).length := by
    have hsp' : expandStepS edges root acc0 S =
        (S.take (ePos + 1) ++ S.drop (ePos + 1)).foldl (expandStepE edges root S) acc0 := by
      unfold expandStepS; rw [List.take_append_drop]
    rw [hsp', List.foldl_append]
    have hl : (S.take (ePos + 1)).foldl (expandStepE edges root S) acc0 =
        expandStepE edges root S acc1 (S[ePos]'hePos) := by
      rw [List.take_succ_eq_append_getElem hePos, List.foldl_append]; rfl
    rw [hl]
    exact foldl_length_le_of_step _ _ (length_le_expandStepE edges root S) _
  have h3 : (expandStepS edges root acc0 S).length ≤ (expandLayer edges root layer).length := by
    have hsp' : expandLayer edges root layer =
        (layer.take (sIdx + 1) ++ layer.drop (sIdx + 1)).foldl (expandStepS edges root) [] := by
      rw [expandLayer_eq_foldl, List.take_append_drop]
    rw [hsp', List.foldl_append]
    have hl : (layer.take (sIdx + 1)).foldl (expandStepS edges root) [] =
        expandStepS edges root acc0 S := by
      rw [List.take_succ_eq_append_getElem hsIdx, List.foldl_append]; rfl
    rw [hl]
    exact foldl_length_le_of_step _ _ (length_le_expandStepS edges root) _
  exact le_trans h1 (le_trans h2 h3)

private lemma deg_range_of_filter_le (lenEdges : List (ℕ × ℕ × ℕ))
    (hdeg3 : ∀ v : ℕ, (lenEdges.filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length ≤ 3) :
    ∀ v : ℕ, ((List.range lenEdges.length).filter fun eIdx =>
      let e := lenEdges.getD eIdx (0, 0, 0); decide (e.1 = v ∨ e.2.1 = v)).length ≤ 3 := fun v => by
  have hmap : lenEdges = (List.range lenEdges.length).map (fun i => lenEdges.getD i (0, 0, 0)) := by
    apply List.ext_getElem (by simp); intro i hi1 _
    simp only [List.getElem_map, List.getElem_range]; exact (List.getD_eq_getElem _ _ hi1).symm
  have h1 : ((List.range lenEdges.length).filter fun eIdx =>
      let e := lenEdges.getD eIdx (0, 0, 0); decide (e.1 = v ∨ e.2.1 = v)).length =
      (lenEdges.filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length := by
    conv_rhs => rw [hmap, List.filter_map, List.length_map]
    rfl
  rw [h1]; exact hdeg3 v

private lemma flatMap_flatMap_eq {α β γ : Type*} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun a => (f a).flatMap g) := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp only [List.flatMap_cons, List.flatMap_append, ih]

private def progCheckTouchAndNotInS (k_cut : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign 21 (.const 0),
    rAssign 14 (.load (.add (.reg rWork) (.const slotRoot))),
    rAssign 16 (.add (.add (.reg rWork) (.const dwOffBufA)) (.mul (.reg 8) (.const (dwK1 k_cut)))),
    rIfNz (.lt (.reg 14) (.reg 12)) (rSeq [
      rAssign 15 (.load (.add (.reg 16) (.reg 10))),
      rAssign 17 (.load (.add (.const 9) (.mul (.const 3) (.reg 15)))),
      rAssign 18 (.load (.add (.const 10) (.mul (.const 3) (.reg 15)))),
      rAssign 19 (.load (.add (.const 9) (.mul (.const 3) (.reg 12)))),
      rAssign 20 (.load (.add (.const 10) (.mul (.const 3) (.reg 12)))),
      rAssign 22 (.add (.add (.eq (.reg 17) (.reg 19)) (.eq (.reg 17) (.reg 20)))
                       (.add (.eq (.reg 18) (.reg 19)) (.eq (.reg 18) (.reg 20)))),
      rIfNz (.reg 22) (rSeq [
        rAssign 21 (.const 1),
        rFor 17 18 (.reg 11) (
          rIfNz (.eq (.load (.add (.reg 16) (.reg 17))) (.reg 12))
            (rAssign 21 (.const 0)) .skip)
      ]) .skip
    ]) .skip
  ]

private lemma progCheckTouchAndNotInS_execV (k_cut : ℕ)
    {baseWork root sIdx ePos e' numEdges V M : ℕ} {xs S : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (h8 : s.regs (uReg 8) = sIdx)
    (h10 : s.regs (uReg 10) = ePos)
    (h11 : s.regs (uReg 11) = S.length)
    (h12 : s.regs (uReg 12) = e')
    (hxs_len : 9 + 3 * numEdges ≤ xs.length)
    (hmem : SliceAt s.mem 0 xs)
    (hmRoot : memRead s.mem (baseWork + slotRoot) = root)
    (hS : SliceAt s.mem (baseWork + dwOffBufA + sIdx * dwK1 k_cut) S)
    (hsIdx_lt : sIdx < dwCLay k_cut)
    (hePos : ePos < S.length) (hS_le : S.length ≤ dwK1 k_cut)
    (he_lt : S[ePos]'hePos < numEdges) (he'_lt : e' < numEdges)
    (hdisj : xs.length ≤ baseWork)
    (hV : baseWork + dwWorkSz k_cut + 20 ≤ V) :
    let edges := decodedEdges xs numEdges
    let e := S[ePos]'hePos
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 16) = baseWork + dwOffBufA + sIdx * dwK1 k_cut ∧
      s'.regs (uReg 21) = (if (decide (root < e') && edgesTouch edges e e' && !S.contains e') = true then 1 else 0) ∧
      (∀ r : UReg, r.val < 14 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progCheckTouchAndNotInS k_cut) s s' (dwK1 k_cut * 16 + 90) V M := by
  intro edges e
  have hCL_le_Sz : dwCLay k_cut ≤ dwLaySz k_cut := Nat.le_mul_of_pos_right _ (by dsimp [dwK1]; omega)
  set sBase := baseWork + dwOffBufA + sIdx * dwK1 k_cut
  have hsBase_hi : sBase + S.length ≤ baseWork + dwOffBufB k_cut := by
    have hmul : (sIdx + 1) * dwK1 k_cut ≤ dwCLay k_cut * dwK1 k_cut := Nat.mul_le_mul_right _ (by omega)
    have hstep : sIdx * dwK1 k_cut + S.length ≤ (sIdx + 1) * dwK1 k_cut := by rw [Nat.add_mul, Nat.one_mul]; omega
    dsimp [sBase, dwOffBufB, dwLaySz, dwOffBufA]; omega
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr21, hag1, hx1⟩ :=
    rAssign_execV (dst := 21) (e := .const 0) hs (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
  simp only [RTerm.eval] at hr21
  have hs1_3 : s1.regs (uReg rWork) = baseWork := by rw [hag1 rWork (by decide), h3]
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr14, hag2, hx2⟩ :=
    rAssign_execV (dst := 14) (e := .load (.add (.reg rWork) (.const slotRoot))) hb1 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs1_3, max_le_iff]
          and_intros <;> first | exact hb1.memRead_le _ | (dsimp [dwWorkSz, slotRoot] at hV ⊢; omega))
  simp only [RTerm.eval, hs1_3, hm1, hmRoot] at hr14
  have hs2_3 : s2.regs (uReg rWork) = baseWork := by rw [hag2 rWork (by decide), hs1_3]
  have hs2_8 : s2.regs (uReg 8) = sIdx := by rw [hag2 8 (by decide), hag1 8 (by decide), h8]
  obtain ⟨s3, hb3, hm3, hi3, ho3, hr16, hag3, hx3⟩ :=
    rAssign_execV (dst := 16)
      (e := .add (.add (.reg rWork) (.const dwOffBufA)) (.mul (.reg 8) (.const (dwK1 k_cut)))) hb2
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs2_3, hs2_8, max_le_iff]
          dsimp only [sBase] at hsBase_hi
          and_intros <;> (dsimp [dwWorkSz, dwOffBufB, dwOffBufA, dwK1] at hsBase_hi hV ⊢; omega))
  have hs3_16 : s3.regs (uReg 16) = sBase := by rw [hr16]; simp only [RTerm.eval, hs2_3, hs2_8, sBase]
  have hs3_m : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have hs3_14 : s3.regs (uReg 14) = root := by rw [hag3 14 (by decide), hr14]
  have hs3_21 : s3.regs (uReg 21) = 0 := by rw [hag3 21 (by decide), hag2 21 (by decide), hr21]
  have hs3_low : ∀ r : UReg, r.val < 14 → s3.regs (uReg r) = s.regs (uReg r) := fun r hr => by
    rw [hag3 r (fun h => by subst h; omega), hag2 r (fun h => by subst h; omega), hag1 r (fun h => by subst h; omega)]
  let P4 : RAMState 32 → Prop := fun z =>
    z.mem = s.mem ∧ z.inp = s.inp ∧ z.out = s.out ∧
    z.regs (uReg 16) = sBase ∧
    z.regs (uReg 21) = (if (decide (root < e') && edgesTouch edges e e' && !S.contains e') = true then 1 else 0) ∧
    (∀ r : UReg, r.val < 14 → z.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s4, hb4, hP4, hx4⟩ :=
    rIfNz_execV (cond := .lt (.reg 14) (.reg 12)) (K := S.length * 16 + 65) hb3 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
          and_intros <;> first | exact hb3.1 _ | omega | (split_ifs <;> omega))
      (P := P4)
      (fun hnz a0 ba0 ma0 ia0 oa0 aga0 => by
        have hlt_r : root < e' := by
          simp only [RTerm.eval, hs3_14, hs3_low 12 (by decide), h12] at hnz
          split_ifs at hnz with h <;> [exact h; omega]
        have ha0_m : a0.mem = s.mem := ma0.trans hs3_m
        have ha0_16 : a0.regs (uReg 16) = sBase := by rw [aga0 (uReg 16) (by decide), hs3_16]
        have ha0_10 : a0.regs (uReg 10) = ePos := by rw [aga0 (uReg 10) (by decide), hs3_low 10 (by decide), h10]
        have ha0_12 : a0.regs (uReg 12) = e' := by rw [aga0 (uReg 12) (by decide), hs3_low 12 (by decide), h12]
        have ha0_e : memRead a0.mem (sBase + ePos) = e := by rw [ha0_m]; exact hS ePos hePos
        obtain ⟨u1, bu1, mu1, iu1, ou1, ru15, gu1, xu1⟩ :=
          rAssign_execV (dst := 15) (e := .load (.add (.reg 16) (.reg 10))) ba0 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ha0_16, ha0_10, max_le_iff]
                and_intros <;> first | exact ba0.memRead_le _ | (dsimp [dwWorkSz, dwOffBufB] at hsBase_hi hV ⊢; omega))
        have hu1_15 : u1.regs (uReg 15) = e := by rw [ru15]; simp only [RTerm.eval, ha0_16, ha0_10, ha0_e]
        have hdec_e := decodedEdges_getElem xs numEdges e he_lt
        have hdec_e' := decodedEdges_getElem xs numEdges e' he'_lt
        have hm_u1 : memRead s.mem (9 + 3 * e) = xs.getD (9 + 3 * e) 0 := by simpa only [Nat.zero_add] using hmem.getD (by omega)
        have hm_v1 : memRead s.mem (10 + 3 * e) = xs.getD (9 + 3 * e + 1) 0 := by
          rw [show 10 + 3 * e = 9 + 3 * e + 1 by omega]; simpa only [Nat.zero_add] using hmem.getD (by omega)
        have hm_u2 : memRead s.mem (9 + 3 * e') = xs.getD (9 + 3 * e') 0 := by simpa only [Nat.zero_add] using hmem.getD (by omega)
        have hm_v2 : memRead s.mem (10 + 3 * e') = xs.getD (9 + 3 * e' + 1) 0 := by
          rw [show 10 + 3 * e' = 9 + 3 * e' + 1 by omega]; simpa only [Nat.zero_add] using hmem.getD (by omega)
        obtain ⟨u2, bu2, mu2, iu2, ou2, ru17, gu2, xu2⟩ :=
          rAssign_execV (dst := 17) (e := .load (.add (.const 9) (.mul (.const 3) (.reg 15)))) bu1 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu1_15, max_le_iff]
                and_intros <;> first | exact bu1.memRead_le _ | omega)
        have hu2_17 : u2.regs (uReg 17) = xs.getD (9 + 3 * e) 0 := by rw [ru17]; simp only [RTerm.eval, hu1_15, mu1, ha0_m, hm_u1]
        have hu2_15 : u2.regs (uReg 15) = e := by rw [gu2 15 (by decide), hu1_15]
        obtain ⟨u3, bu3, mu3, iu3, ou3, ru18, gu3, xu3⟩ :=
          rAssign_execV (dst := 18) (e := .load (.add (.const 10) (.mul (.const 3) (.reg 15)))) bu2 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu2_15, max_le_iff]
                and_intros <;> first | exact bu2.memRead_le _ | omega)
        have hu3_18 : u3.regs (uReg 18) = xs.getD (9 + 3 * e + 1) 0 := by rw [ru18]; simp only [RTerm.eval, hu2_15, mu2, mu1, ha0_m, hm_v1]
        have hu3_12 : u3.regs (uReg 12) = e' := by rw [gu3 12 (by decide), gu2 12 (by decide), gu1 12 (by decide), ha0_12]
        obtain ⟨u4, bu4, mu4, iu4, ou4, ru19, gu4, xu4⟩ :=
          rAssign_execV (dst := 19) (e := .load (.add (.const 9) (.mul (.const 3) (.reg 12)))) bu3 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu3_12, max_le_iff]
                and_intros <;> first | exact bu3.memRead_le _ | omega)
        have hu4_19 : u4.regs (uReg 19) = xs.getD (9 + 3 * e') 0 := by rw [ru19]; simp only [RTerm.eval, hu3_12, mu3, mu2, mu1, ha0_m, hm_u2]
        have hu4_12 : u4.regs (uReg 12) = e' := by rw [gu4 12 (by decide), hu3_12]
        obtain ⟨u5, bu5, mu5, iu5, ou5, ru20, gu5, xu5⟩ :=
          rAssign_execV (dst := 20) (e := .load (.add (.const 10) (.mul (.const 3) (.reg 12)))) bu4 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu4_12, max_le_iff]
                and_intros <;> first | exact bu4.memRead_le _ | omega)
        have hu5_20 : u5.regs (uReg 20) = xs.getD (9 + 3 * e' + 1) 0 := by rw [ru20]; simp only [RTerm.eval, hu4_12, mu4, mu3, mu2, mu1, ha0_m, hm_v2]
        have hu5_17 : u5.regs (uReg 17) = xs.getD (9 + 3 * e) 0 := by rw [gu5 17 (by decide), gu4 17 (by decide), gu3 17 (by decide), hu2_17]
        have hu5_18 : u5.regs (uReg 18) = xs.getD (9 + 3 * e + 1) 0 := by rw [gu5 18 (by decide), gu4 18 (by decide), hu3_18]
        have hu5_19 : u5.regs (uReg 19) = xs.getD (9 + 3 * e') 0 := by rw [gu5 19 (by decide), hu4_19]
        obtain ⟨u6, bu6, mu6, iu6, ou6, ru22, gu6, xu6⟩ :=
          rAssign_execV (dst := 22)
            (e := .add (.add (.eq (.reg 17) (.reg 19)) (.eq (.reg 17) (.reg 20)))
                       (.add (.eq (.reg 18) (.reg 19)) (.eq (.reg 18) (.reg 20)))) bu5
            (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
                and_intros <;> first | exact bu5.1 _ | omega | (split_ifs <;> omega))
        have hu6_m : u6.mem = s.mem := mu6.trans (mu5.trans (mu4.trans (mu3.trans (mu2.trans (mu1.trans ha0_m)))))
        have hu6_16 : u6.regs (uReg 16) = sBase := by
          rw [gu6 16 (by decide), gu5 16 (by decide), gu4 16 (by decide), gu3 16 (by decide),
              gu2 16 (by decide), gu1 16 (by decide), ha0_16]
        have hu6_21 : u6.regs (uReg 21) = 0 := by
          rw [gu6 21 (by decide), gu5 21 (by decide), gu4 21 (by decide), gu3 21 (by decide),
              gu2 21 (by decide), gu1 21 (by decide), aga0 (uReg 21) (by decide), hs3_21]
        have hu6_low : ∀ r : UReg, r.val < 14 → u6.regs (uReg r) = s.regs (uReg r) := fun r hr => by
          rw [gu6 r (fun h => by subst h; omega), gu5 r (fun h => by subst h; omega),
              gu4 r (fun h => by subst h; omega), gu3 r (fun h => by subst h; omega),
              gu2 r (fun h => by subst h; omega), gu1 r (fun h => by subst h; omega),
              aga0 (uReg r) r.isLt, hs3_low r hr]
        have htouch_iff : u6.regs (uReg 22) ≠ 0 ↔ edgesTouch edges e e' = true := by
          rw [ru22]; simp only [RTerm.eval, hu5_17, hu5_18, hu5_19, hu5_20]
          unfold edgesTouch
          rw [List.getD_eq_getElem edges (0, 0, 0) (by rw [decodedEdges_length]; exact he_lt),
              List.getD_eq_getElem edges (0, 0, 0) (by rw [decodedEdges_length]; exact he'_lt), hdec_e, hdec_e']
          simp only [decide_eq_true_eq]
          split_ifs <;> omega
        obtain ⟨u7, bu7, hP7, xu7⟩ :=
          rIfNz_execV (cond := .reg 22) (K := S.length * 16 + 12) bu6 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact bu6.1 _)
            (P := P4)
            (fun hnzT b0 bb0 mb0 ib0 ob0 agb0 => by
              have htouch : edgesTouch edges e e' = true := htouch_iff.mp (by simpa [RTerm.eval] using hnzT)
              have hb0_m : b0.mem = s.mem := mb0.trans hu6_m
              obtain ⟨b1, bb1, mb1, ib1, ob1, rb21, gb1, xb1⟩ :=
                rAssign_execV (dst := 21) (e := .const 1) bb0 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
              simp only [RTerm.eval] at rb21
              let invIn : ℕ → RAMState 32 → Prop := fun j z =>
                z.mem = s.mem ∧ z.inp = b1.inp ∧ z.out = b1.out ∧
                z.regs (uReg 17) = j ∧ z.regs (uReg 18) = S.length ∧
                z.regs (uReg 21) = (if !(S.take j).contains e' = true then 1 else 0) ∧
                z.regs (uReg 16) = sBase ∧
                (∀ r : UReg, r.val < 14 → z.regs (uReg r) = s.regs (uReg r))
              obtain ⟨b2, bb2, hinvIn, xb2⟩ :=
                rFor_execV (i := 17) (limReg := 18) (lim := .reg 11) (K := 12) (N := S.length)
                  (by decide) bb1 (by dsimp [dwWorkSz, dwK1] at hV hS_le ⊢; omega) (by simp [RTerm.depth])
                  (by simp [RTerm.maxVal]; exact bb1.1 _)
                  (by simp [RTerm.eval, gb1 11 (by decide), agb0 (uReg 11) (by decide), hu6_low 11 (by decide), h11])
                  (inv := invIn)
                  (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
                    ⟨hm0.trans (mb1.trans hb0_m), hi0, ho0, hi_0, hlim0,
                     by rw [hoth0 21 (by decide) (by decide), rb21]; simp,
                     by rw [hoth0 16 (by decide) (by decide), gb1 16 (by decide), agb0 (uReg 16) (by decide), hu6_16],
                     fun r hr => by rw [hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega),
                       gb1 r (fun h => by subst h; omega), agb0 (uReg r) r.isLt, hu6_low r hr]⟩)
                  (fun j z hj hbdz hiz => by
                    obtain ⟨hmz, hiZ, hoZ, h17z, h18z, h21z, h16z, hlowz⟩ := hiz
                    refine ⟨h17z, h18z, ?_⟩
                    have hz12 : z.regs (uReg 12) = e' := by rw [hlowz 12 (by decide), h12]
                    have hSj : memRead z.mem (sBase + j) = S[j]'hj := by rw [hmz]; exact hS j hj
                    have htake_c : (S.take (j + 1)).contains e' = ((S.take j).contains e' || (S[j]'hj == e')) := by
                      have hm_iff : e' ∈ S.take (j + 1) ↔ e' ∈ S.take j ∨ S[j]'hj = e' := by
                        rw [List.take_succ_eq_append_getElem hj, List.mem_append, List.mem_singleton, eq_comm]
                      cases h1 : (S.take (j + 1)).contains e' <;> cases h2 : ((S.take j).contains e' || (S[j]'hj == e'))
                      · rfl
                      · exfalso; rw [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at h2
                        have ht := hm_iff.mpr h2; rw [← List.contains_iff_mem] at ht; exact Bool.noConfusion (ht.symm.trans h1)
                      · exfalso; rw [List.contains_iff_mem, hm_iff] at h1
                        rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h2
                        rcases h1 with h1 | h1
                        · rw [← List.contains_iff_mem] at h1; exact Bool.noConfusion (h1.symm.trans h2.1)
                        · exact h2.2 h1
                      · rfl
                    let PS : RAMState 32 → Prop := fun w =>
                      w.mem = z.mem ∧ w.inp = z.inp ∧ w.out = z.out ∧
                      w.regs (uReg 21) = (if !(S.take (j + 1)).contains e' = true then 1 else 0) ∧
                      (∀ r : UReg, r ≠ 21 → w.regs (uReg r) = z.regs (uReg r))
                    obtain ⟨w1, bw1, hPw1, xw1⟩ :=
                      rIfNz_execV (cond := .eq (.load (.add (.reg 16) (.reg 17))) (.reg 12)) (K := 2) hbdz
                        (by simp [RTerm.depth])
                        (by simp only [RTerm.maxVal, RTerm.eval, h16z, h17z, max_le_iff]
                            and_intros <;> first | exact hbdz.1 _ | exact hbdz.memRead_le _ |
                              (dsimp [dwWorkSz, dwOffBufB] at hsBase_hi hV ⊢; omega) | (split_ifs <;> omega))
                        (P := PS)
                        (fun hnzE t0 bt0 mt0 it0 ot0 agt0 => by
                          have heq : S[j]'hj = e' := by
                            simp only [RTerm.eval, h16z, h17z, hz12, hSj] at hnzE
                            split_ifs at hnzE with h <;> [exact h; omega]
                          obtain ⟨t1, bt1, mt1, it1, ot1, rt1, gt1, xt1⟩ :=
                            rAssign_execV (dst := 21) (e := .const 0) bt0 (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
                          refine ⟨t1, bt1, ⟨mt1.trans mt0, it1.trans it0, ot1.trans ot0, ?_,
                            fun r hr => by rw [gt1 r hr, agt0 (uReg r) r.isLt]⟩, xt1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
                          rw [rt1, RTerm.eval, htake_c, heq]; simp)
                        (fun hzE t0 bt0 mt0 it0 ot0 agt0 => by
                          have hne : S[j]'hj ≠ e' := by
                            simp only [RTerm.eval, h16z, h17z, hz12, hSj] at hzE
                            intro h; simp only [h, ↓reduceIte] at hzE; omega
                          refine ⟨t0, bt0, ⟨mt0, it0, ot0, ?_, fun r _ => agt0 (uReg r) r.isLt⟩,
                            (ExecV.skip bt0).mono (by omega) le_rfl le_rfl⟩
                          rw [agt0 (uReg 21) (by decide), h21z, htake_c]
                          simp only [beq_false_of_ne hne, Bool.or_false])
                    obtain ⟨mw1, iw1, ow1, rw1, gw1⟩ := hPw1
                    refine ⟨w1, bw1, by rw [gw1 17 (by decide), h17z], by rw [gw1 18 (by decide), h18z],
                      xw1.mono (by simp [RTerm.steps]) le_rfl le_rfl,
                      fun stN hmN hiN hoN h17N hothN =>
                        ⟨hmN.trans (mw1.trans hmz), hiN.trans (iw1.trans hiZ), hoN.trans (ow1.trans hoZ), h17N,
                         by rw [hothN 18 (by decide), gw1 18 (by decide), h18z],
                         by rw [hothN 21 (by decide), rw1],
                         by rw [hothN 16 (by decide), gw1 16 (by decide), h16z],
                         fun r hr => by rw [hothN r (fun h => by subst h; omega), gw1 r (fun h => by subst h; omega), hlowz r hr]⟩⟩)
              obtain ⟨hm_b2, hi_b2, ho_b2, _, _, h21_2, h16_2, hlow2⟩ := hinvIn
              rw [List.take_length] at h21_2
              refine ⟨b2, bb2, ⟨hm_b2, hi_b2.trans (ib1.trans (ib0.trans (iu6.trans (iu5.trans (iu4.trans (iu3.trans (iu2.trans (iu1.trans (ia0.trans (hi3.trans (hi2.trans hi1))))))))))),
                ho_b2.trans (ob1.trans (ob0.trans (ou6.trans (ou5.trans (ou4.trans (ou3.trans (ou2.trans (ou1.trans (oa0.trans (ho3.trans (ho2.trans ho1))))))))))),
                h16_2, ?_, hlow2⟩, (xb1.seq xb2).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩
              rw [h21_2, decide_eq_true hlt_r, htouch]; simp)
            (fun hzT b0 bb0 mb0 ib0 ob0 agb0 => by
              have hnotT : edgesTouch edges e e' = false := by
                cases h : edgesTouch edges e e'
                · rfl
                · exact absurd (htouch_iff.mpr h) (by simpa [RTerm.eval] using hzT)
              refine ⟨b0, bb0, ⟨mb0.trans hu6_m,
                ib0.trans (iu6.trans (iu5.trans (iu4.trans (iu3.trans (iu2.trans (iu1.trans (ia0.trans (hi3.trans (hi2.trans hi1))))))))),
                ob0.trans (ou6.trans (ou5.trans (ou4.trans (ou3.trans (ou2.trans (ou1.trans (oa0.trans (ho3.trans (ho2.trans ho1))))))))),
                by rw [agb0 (uReg 16) (by decide), hu6_16], ?_,
                fun r hr => by rw [agb0 (uReg r) r.isLt, hu6_low r hr]⟩,
                (ExecV.skip bb0).mono (by omega) le_rfl le_rfl⟩
              rw [agb0 (uReg 21) (by decide), hu6_21, hnotT]; simp)
        exact ⟨u7, bu7, hP7, (xu1.seq (xu2.seq (xu3.seq (xu4.seq (xu5.seq (xu6.seq xu7)))))).mono
          (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩)
      (fun hz a0 ba0 ma0 ia0 oa0 aga0 => by
        have hnlt : ¬ (root < e') := by
          simp only [RTerm.eval, hs3_14, hs3_low 12 (by decide), h12] at hz
          intro h; simp only [h, ↓reduceIte] at hz; omega
        refine ⟨a0, ba0, ⟨ma0.trans hs3_m, ia0.trans (hi3.trans (hi2.trans hi1)), oa0.trans (ho3.trans (ho2.trans ho1)),
          by rw [aga0 (uReg 16) (by decide), hs3_16], ?_,
          fun r hr => by rw [aga0 (uReg r) r.isLt, hs3_low r hr]⟩,
          (ExecV.skip ba0).mono (by omega) le_rfl le_rfl⟩
        rw [aga0 (uReg 21) (by decide), hs3_21]; simp [hnlt])
  obtain ⟨hm4, hi4, ho4, h16_4, h21_4, hlow4⟩ := hP4
  have hmul : S.length * 16 ≤ dwK1 k_cut * 16 := Nat.mul_le_mul_right _ hS_le
  exact ⟨s4, hb4, hm4, hi4, ho4, h16_4, h21_4, hlow4,
    (hx1.seq (hx2.seq (hx3.seq hx4))).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

private def dwExpandEdgeSteps (k_cut : ℕ) : ℕ :=
  dwK1 k_cut * 64 + dwAddUniqueSteps k_cut + 140

private def progExpandEdge (k_cut : ℕ) : RAMProg 32 :=
  rSeq [
    progCheckTouchAndNotInS k_cut,
    rIfNz (.reg 21) (rSeq [progBuildCand k_cut, progAddUnique k_cut]) .skip
  ]

private lemma progExpandEdge_execV (k_cut : ℕ)
    {baseWork root sIdx ePos e' numEdges V M : ℕ} {xs S : List ℕ} {acc : List (List ℕ)} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (h8 : s.regs (uReg 8) = sIdx)
    (h10 : s.regs (uReg 10) = ePos)
    (h11 : s.regs (uReg 11) = S.length)
    (h12 : s.regs (uReg 12) = e')
    (hxs_len : 9 + 3 * numEdges ≤ xs.length)
    (hmem : SliceAt s.mem 0 xs)
    (hmRoot : memRead s.mem (baseWork + slotRoot) = root)
    (hmNext : memRead s.mem (baseWork + slotNextLen) = acc.length)
    (hS : SliceAt s.mem (baseWork + dwOffBufA + sIdx * dwK1 k_cut) S)
    (hLayB : LayerAt s.mem (baseWork + dwOffBufB k_cut) k_cut (S.length + 1) acc)
    (hsIdx_lt : sIdx < dwCLay k_cut)
    (hePos : ePos < S.length) (hS_lt : S.length < dwK1 k_cut)
    (he_lt : S[ePos]'hePos < numEdges) (he'_lt : e' < numEdges)
    (hcap : (expandStepE' (decodedEdges xs numEdges) root S (S[ePos]'hePos) acc e').length ≤ dwCLay k_cut)
    (hdisj : xs.length ≤ baseWork)
    (hV : baseWork + dwWorkSz k_cut + 20 ≤ V)
    (hM : baseWork + dwWorkSz k_cut ≤ M) :
    let edges := decodedEdges xs numEdges
    let acc' := expandStepE' edges root S (S[ePos]'hePos) acc e'
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      LayerAt s'.mem (baseWork + dwOffBufB k_cut) k_cut (S.length + 1) acc' ∧
      memRead s'.mem (baseWork + slotNextLen) = acc'.length ∧
      (∀ a, a ≠ baseWork + slotNextLen → (a < baseWork + dwOffBufB k_cut ∨ baseWork + dwOffRawV k_cut ≤ a) →
        memRead s'.mem a = memRead s.mem a) ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 14 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progExpandEdge k_cut) s s' (dwExpandEdgeSteps k_cut) V M := by
  intro edges acc'
  set e := S[ePos]'hePos
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr16, hr21, hag1, hx1⟩ :=
    progCheckTouchAndNotInS_execV k_cut hs h3 h8 h10 h11 h12 hxs_len hmem hmRoot hS
      hsIdx_lt hePos (by omega) he_lt he'_lt hdisj hV
  let P2 : RAMState 32 → Prop := fun z =>
    LayerAt z.mem (baseWork + dwOffBufB k_cut) k_cut (S.length + 1) acc' ∧
    memRead z.mem (baseWork + slotNextLen) = acc'.length ∧
    (∀ a, a ≠ baseWork + slotNextLen → (a < baseWork + dwOffBufB k_cut ∨ baseWork + dwOffRawV k_cut ≤ a) →
      memRead z.mem a = memRead s.mem a) ∧
    z.inp = s.inp ∧ z.out = s.out ∧
    (∀ r : UReg, r.val < 14 → z.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s2, hb2, hP2, hx2⟩ :=
    rIfNz_execV (cond := .reg 21) (K := S.length * 48 + 30 + dwAddUniqueSteps k_cut) hb1
      (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hb1.1 _) (P := P2)
      (fun hnz t0 bt0 mt0 it0 ot0 agt0 => by
        have hcond : (decide (root < e') && edgesTouch edges e e' && !S.contains e') = true := by
          dsimp only [edges, e] at hr21 ⊢
          simp only [RTerm.eval, hr21] at hnz
          cases hc : decide (root < e') && edgesTouch (decodedEdges xs numEdges) (S[ePos]'hePos) e' && !S.contains e'
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hnz; omega
          · rfl
        have hnotS : e' ∉ S := by
          have h1 := (Bool.and_eq_true _ _).mp hcond
          have h2 : S.contains e' = false := by cases hc : S.contains e' <;> simp_all
          intro hmem'; exact Bool.noConfusion ((List.contains_iff_mem.mpr hmem').symm.trans h2)
        have hacc'_eq : acc' = addUnique acc (insertSorted e' S) := by
          dsimp only [acc', expandStepE']; rw [hcond]; rfl
        have hsBase_hi : baseWork + dwOffBufA + sIdx * dwK1 k_cut + S.length ≤ baseWork + dwOffCand k_cut := by
          have hmul : (sIdx + 1) * dwK1 k_cut ≤ dwCLay k_cut * dwK1 k_cut := Nat.mul_le_mul_right _ (by omega)
          have hstep : sIdx * dwK1 k_cut + S.length ≤ (sIdx + 1) * dwK1 k_cut := by rw [Nat.add_mul, Nat.one_mul]; omega
          dsimp [dwOffCand, dwLaySz, dwOffBufA]; omega
        obtain ⟨t1, bt1, tsl1, tpr1, it1, ot1, gt1, xt1⟩ :=
          progBuildCand_execV k_cut bt0
            (by rw [agt0 (uReg rWork) (by decide), hag1 rWork (by decide), h3])
            (by rw [agt0 (uReg 11) (by decide), hag1 11 (by decide), h11])
            (by rw [agt0 (uReg 12) (by decide), hag1 12 (by decide), h12])
            (by rw [agt0 (uReg 16) (by decide), hr16])
            (by rw [mt0, hm1]; exact hS) hnotS hS_lt hsBase_hi hV hM
        have ht1_layB : LayerAt t1.mem (baseWork + dwOffBufB k_cut) k_cut (S.length + 1) acc :=
          (by rw [mt0, hm1]; exact hLayB : LayerAt t0.mem _ _ _ _).of_presOutside (by omega) tpr1
            (Or.inl (by dsimp [dwOffBufB, dwOffCand]; omega))
        have hcap' : ¬ acc.contains (insertSorted e' S) = true → acc.length < dwCLay k_cut := fun hnot => by
          have hadd : addUnique acc (insertSorted e' S) = acc ++ [insertSorted e' S] := by
            unfold addUnique; rw [ite_eq_right hnot]
          have h1 : (addUnique acc (insertSorted e' S)).length ≤ dwCLay k_cut := by rw [← hacc'_eq]; exact hcap
          rw [hadd, List.length_append, List.length_singleton] at h1; omega
        obtain ⟨t2, bt2, tLay2, tN2, tpr2, it2, ot2, gt2, xt2⟩ :=
          progAddUnique_execV k_cut bt1
            (by rw [gt1 rWork (by decide), agt0 (uReg rWork) (by decide), hag1 rWork (by decide), h3])
            (by rw [gt1 11 (by decide), agt0 (uReg 11) (by decide), hag1 11 (by decide), h11])
            (by rw [tpr1 _ (Or.inl (by dsimp [slotNextLen, dwOffCand]; omega)), mt0, hm1, hmNext])
            ht1_layB tsl1 (length_insertSorted_of_not_mem hnotS) (by omega) hcap' hV hM
        refine ⟨t2, bt2, ⟨by rw [hacc'_eq]; exact tLay2, by rw [hacc'_eq]; exact tN2, ?_,
          it2.trans (it1.trans (it0.trans hi1)), ot2.trans (ot1.trans (ot0.trans ho1)),
          fun r hr => by rw [gt2 r (by omega), gt1 r (by omega), agt0 (uReg r) r.isLt, hag1 r hr]⟩,
          xt1.seq xt2⟩
        intro a hne hdisjA
        rcases hdisjA with hlo | hhi
        · rw [tpr2 a hne (Or.inl hlo), tpr1 a (Or.inl (by dsimp [dwOffBufB, dwOffCand] at hlo ⊢; omega)), mt0, hm1]
        · rw [tpr2 a hne (Or.inr (by dsimp [dwOffCand, dwOffRawV] at hhi ⊢; omega)), tpr1 a (Or.inr hhi), mt0, hm1])
      (fun hz t0 bt0 mt0 it0 ot0 agt0 => by
        have hcond : (decide (root < e') && edgesTouch edges e e' && !S.contains e') = false := by
          dsimp only [edges, e] at hr21 ⊢
          simp only [RTerm.eval, hr21] at hz
          cases hc : decide (root < e') && edgesTouch (decodedEdges xs numEdges) (S[ePos]'hePos) e' && !S.contains e'
          · rfl
          · simp only [hc, ↓reduceIte] at hz; omega
        have hacc'_eq : acc' = acc := by dsimp only [acc', expandStepE']; rw [hcond]; rfl
        exact ⟨t0, bt0, ⟨by rw [mt0, hm1, hacc'_eq]; exact hLayB, by rw [mt0, hm1, hacc'_eq]; exact hmNext,
          fun a _ _ => by rw [mt0, hm1], it0.trans hi1, ot0.trans ho1,
          fun r hr => by rw [agt0 (uReg r) r.isLt, hag1 r hr]⟩,
          (ExecV.skip bt0).mono (by omega) le_rfl le_rfl⟩)
  obtain ⟨hLay2, hN2, hpr2, hi2, ho2, hlow2⟩ := hP2
  have hmul : S.length * 48 ≤ dwK1 k_cut * 48 := Nat.mul_le_mul_right _ (by omega)
  exact ⟨s2, hb2, hLay2, hN2, hpr2, hi2, ho2, hlow2,
    (hx1.seq hx2).mono (by simp only [RTerm.steps, dwExpandEdgeSteps]; omega) le_rfl le_rfl⟩

private def dwExpandEdgeLoopSteps (k_cut numEdges : ℕ) : ℕ :=
  numEdges * (dwExpandEdgeSteps k_cut + 4) + 10

private def progExpandOneEdgeLoop (k_cut : ℕ) : RAMProg 32 :=
  rFor 12 13 (.load (.const 7)) (progExpandEdge k_cut)

private lemma progExpandOneEdgeLoop_execV (k_cut : ℕ)
    {baseWork root sIdx ePos numEdges V M : ℕ} {xs : List ℕ} {layer : List (List ℕ)} {acc : List (List ℕ)}
    {s : RAMState 32}
    (hsIdx : sIdx < layer.length) (hePos : ePos < (layer[sIdx]'hsIdx).length)
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (h8 : s.regs (uReg 8) = sIdx)
    (h10 : s.regs (uReg 10) = ePos)
    (h11 : s.regs (uReg 11) = (layer[sIdx]'hsIdx).length)
    (hxs_len : 9 + 3 * numEdges ≤ xs.length)
    (hmem : SliceAt s.mem 0 xs) (hm7 : memRead s.mem 7 = numEdges)
    (hmRoot : memRead s.mem (baseWork + slotRoot) = root)
    (hmNext : memRead s.mem (baseWork + slotNextLen) = acc.length)
    (hS : SliceAt s.mem (baseWork + dwOffBufA + sIdx * dwK1 k_cut) (layer[sIdx]'hsIdx))
    (hLayB : LayerAt s.mem (baseWork + dwOffBufB k_cut) k_cut ((layer[sIdx]'hsIdx).length + 1) acc)
    (hsIdx_lt : sIdx < dwCLay k_cut) (hS_lt : (layer[sIdx]'hsIdx).length < dwK1 k_cut)
    (he_lt : (layer[sIdx]'hsIdx)[ePos]'hePos < numEdges)
    (hacc_eq : acc = ((layer[sIdx]'hsIdx).take ePos).foldl (expandStepE (decodedEdges xs numEdges) root (layer[sIdx]'hsIdx))
      ((layer.take sIdx).foldl (expandStepS (decodedEdges xs numEdges) root) []))
    (hExp_le : (expandLayer (decodedEdges xs numEdges) root layer).length ≤ dwCLay k_cut)
    (hdisj : xs.length ≤ baseWork)
    (hV : baseWork + dwWorkSz k_cut + 20 ≤ V)
    (hM : baseWork + dwWorkSz k_cut ≤ M) :
    let edges := decodedEdges xs numEdges
    let S := layer[sIdx]'hsIdx
    let acc' := expandStepE edges root S acc (S[ePos]'hePos)
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      LayerAt s'.mem (baseWork + dwOffBufB k_cut) k_cut (S.length + 1) acc' ∧
      memRead s'.mem (baseWork + slotNextLen) = acc'.length ∧
      (∀ a, a ≠ baseWork + slotNextLen → (a < baseWork + dwOffBufB k_cut ∨ baseWork + dwOffRawV k_cut ≤ a) →
        memRead s'.mem a = memRead s.mem a) ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 12 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progExpandOneEdgeLoop k_cut) s s' (dwExpandEdgeLoopSteps k_cut numEdges) V M := by
  intro edges S acc'
  set e := S[ePos]'hePos
  let inv : ℕ → RAMState 32 → Prop := fun j st =>
    let cur := (List.range j).foldl (expandStepE' edges root S e) acc
    LayerAt st.mem (baseWork + dwOffBufB k_cut) k_cut (S.length + 1) cur ∧
    memRead st.mem (baseWork + slotNextLen) = cur.length ∧
    (∀ a, a ≠ baseWork + slotNextLen → (a < baseWork + dwOffBufB k_cut ∨ baseWork + dwOffRawV k_cut ≤ a) →
      memRead st.mem a = memRead s.mem a) ∧
    st.regs (uReg 12) = j ∧ st.regs (uReg 13) = numEdges ∧
    st.inp = s.inp ∧ st.out = s.out ∧
    (∀ r : UReg, r.val < 12 → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s', hb', hinv', hx'⟩ :=
    rFor_execV (i := 12) (limReg := 13) (lim := .load (.const 7)) (K := dwExpandEdgeSteps k_cut) (N := numEdges)
      (by decide) hs (by omega) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hm7, max_le_iff]; and_intros <;> omega)
      (by simp [RTerm.eval, hm7]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨by rw [hm0]; simpa using hLayB, by rw [hm0]; simpa using hmNext,
         fun a _ _ => by rw [hm0], hi_0, hlim0, hi0, ho0,
         fun r hr => hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega)⟩)
      (fun e' st he' hbd hinv => by
        obtain ⟨hLay, hN, hpr, h12st, h13st, hist, host, hlow⟩ := hinv
        refine ⟨h12st, h13st, ?_⟩
        set cur := (List.range e').foldl (expandStepE' edges root S e) acc
        have hcap : (expandStepE' edges root S e cur e').length ≤ dwCLay k_cut := by
          have h1 := expandStepE'_le_expandLayer edges root layer hsIdx hePos (by rw [decodedEdges_length]; exact he')
          dsimp only at h1
          have hcur_eq : cur = (List.range e').foldl (expandStepE' edges root S e)
              ((S.take ePos).foldl (expandStepE edges root S) ((layer.take sIdx).foldl (expandStepS edges root) [])) := by
            dsimp only [cur, S, e]; rw [hacc_eq]
          rw [hcur_eq]; exact le_trans h1 hExp_le
        have hst_mem : SliceAt st.mem 0 xs := fun idx hidx => by
          rw [hpr _ (by dsimp [slotNextLen]; omega) (Or.inl (by dsimp [dwOffBufB]; omega))]
          exact hmem idx hidx
        have hst_root : memRead st.mem (baseWork + slotRoot) = root := by
          rw [hpr _ (by dsimp [slotRoot, slotNextLen]; omega) (Or.inl (by dsimp [slotRoot, dwOffBufB]; omega)), hmRoot]
        have hst_S : SliceAt st.mem (baseWork + dwOffBufA + sIdx * dwK1 k_cut) S := fun idx hidx => by
          have hmul : (sIdx + 1) * dwK1 k_cut ≤ dwCLay k_cut * dwK1 k_cut := Nat.mul_le_mul_right _ (by omega)
          have hstep : sIdx * dwK1 k_cut + idx < dwCLay k_cut * dwK1 k_cut := by
            dsimp only [S] at hidx; rw [Nat.add_mul, Nat.one_mul] at hmul; omega
          rw [hpr _ (by dsimp [dwOffBufA, slotNextLen]; omega)
              (Or.inl (by dsimp [dwOffBufA, dwOffBufB, dwLaySz]; omega))]
          exact hS idx hidx
        obtain ⟨u, bu, uLay, uN, upr, iu, ou, gu, xu⟩ :=
          progExpandEdge_execV k_cut (S := S) (acc := cur) hbd
            (by rw [hlow rWork (by decide), h3]) (by rw [hlow 8 (by decide), h8])
            (by rw [hlow 10 (by decide), h10]) (by rw [hlow 11 (by decide), h11]) h12st
            hxs_len hst_mem hst_root hN hst_S hLay hsIdx_lt hePos hS_lt he_lt he' hcap hdisj hV hM
        have hnext : (List.range (e' + 1)).foldl (expandStepE' edges root S e) acc = expandStepE' edges root S e cur e' := by
          rw [List.range_succ, List.foldl_append]; rfl
        refine ⟨u, bu, by rw [gu 12 (by decide), h12st], by rw [gu 13 (by decide), h13st], xu,
          fun stN hmN hiN hoN h12N hothN =>
            ⟨by rw [hmN, hnext]; exact uLay, by rw [hmN, hnext]; exact uN,
             fun a ha1 ha2 => by rw [hmN, upr a ha1 ha2, hpr a ha1 ha2], h12N,
             by rw [hothN 13 (by decide), gu 13 (by decide), h13st],
             hiN.trans (iu.trans hist), hoN.trans (ou.trans host),
             fun r hr => by rw [hothN r (fun h => by subst h; omega), gu r (by omega), hlow r hr]⟩⟩)
  obtain ⟨hLay', hN', hpr', _, _, hi', ho', hlow'⟩ := hinv'
  have hdone : (List.range numEdges).foldl (expandStepE' edges root S e) acc = acc' := by
    dsimp only [acc', expandStepE]; rw [decodedEdges_length]
  rw [hdone] at hLay' hN'
  exact ⟨s', hb', hLay', hN', hpr', hi', ho', hlow',
    hx'.mono (by simp only [RTerm.steps, dwExpandEdgeLoopSteps]; omega) le_rfl le_rfl⟩

private def dwExpandSubsetLoopSteps (k_cut numEdges : ℕ) : ℕ :=
  dwK1 k_cut * (dwExpandEdgeLoopSteps k_cut numEdges + 4) + 12

private def progExpandOneSubsetLoop (k_cut : ℕ) : RAMProg 32 :=
  rFor 10 11 (.add (.load (.add (.reg rWork) (.const slotR))) (.const 1)) (progExpandOneEdgeLoop k_cut)

private lemma progExpandOneSubsetLoop_execV (k_cut : ℕ)
    {baseWork root r sIdx numEdges V M : ℕ} {xs : List ℕ} {layer : List (List ℕ)} {acc : List (List ℕ)}
    {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (h8 : s.regs (uReg 8) = sIdx)
    (hxs_len : 9 + 3 * numEdges ≤ xs.length)
    (hmem : SliceAt s.mem 0 xs) (hm7 : memRead s.mem 7 = numEdges)
    (hmRoot : memRead s.mem (baseWork + slotRoot) = root)
    (hmSlotR : memRead s.mem (baseWork + slotR) = r)
    (hmNext : memRead s.mem (baseWork + slotNextLen) = acc.length)
    (hsIdx : sIdx < layer.length) (hr_next : r + 1 < k_cut)
    (hS_len : (layer[sIdx]'hsIdx).length = r + 1)
    (hS : SliceAt s.mem (baseWork + dwOffBufA + sIdx * dwK1 k_cut) (layer[sIdx]'hsIdx))
    (hS_lt : ∀ e ∈ layer[sIdx]'hsIdx, e < numEdges)
    (hLayB : LayerAt s.mem (baseWork + dwOffBufB k_cut) k_cut (r + 2) acc)
    (hsIdx_lt : sIdx < dwCLay k_cut)
    (hacc_eq : acc = (layer.take sIdx).foldl (expandStepS (decodedEdges xs numEdges) root) [])
    (hExp_le : (expandLayer (decodedEdges xs numEdges) root layer).length ≤ dwCLay k_cut)
    (hdisj : xs.length ≤ baseWork)
    (hV : baseWork + dwWorkSz k_cut + 20 ≤ V)
    (hM : baseWork + dwWorkSz k_cut ≤ M) :
    let edges := decodedEdges xs numEdges
    let S := layer[sIdx]'hsIdx
    let acc' := expandStepS edges root acc S
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      LayerAt s'.mem (baseWork + dwOffBufB k_cut) k_cut (r + 2) acc' ∧
      memRead s'.mem (baseWork + slotNextLen) = acc'.length ∧
      (∀ a, a ≠ baseWork + slotNextLen → (a < baseWork + dwOffBufB k_cut ∨ baseWork + dwOffRawV k_cut ≤ a) →
        memRead s'.mem a = memRead s.mem a) ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 10 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progExpandOneSubsetLoop k_cut) s s' (dwExpandSubsetLoopSteps k_cut numEdges) V M := by
  intro edges S acc'
  have hS_len' : S.length = r + 1 := hS_len
  let inv : ℕ → RAMState 32 → Prop := fun ePos st =>
    let cur := (S.take ePos).foldl (expandStepE edges root S) acc
    LayerAt st.mem (baseWork + dwOffBufB k_cut) k_cut (r + 2) cur ∧
    memRead st.mem (baseWork + slotNextLen) = cur.length ∧
    (∀ a, a ≠ baseWork + slotNextLen → (a < baseWork + dwOffBufB k_cut ∨ baseWork + dwOffRawV k_cut ≤ a) →
      memRead st.mem a = memRead s.mem a) ∧
    st.regs (uReg 10) = ePos ∧ st.regs (uReg 11) = r + 1 ∧
    st.inp = s.inp ∧ st.out = s.out ∧
    (∀ r : UReg, r.val < 10 → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s', hb', hinv', hx'⟩ :=
    rFor_execV (i := 10) (limReg := 11) (lim := .add (.load (.add (.reg rWork) (.const slotR))) (.const 1))
      (K := dwExpandEdgeLoopSteps k_cut numEdges) (N := r + 1) (by decide) hs
      (by dsimp [dwWorkSz, dwK1] at hV ⊢; omega) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, h3, hmSlotR, max_le_iff]
          and_intros <;> (dsimp [dwWorkSz, slotR, dwK1] at hV ⊢; omega))
      (by simp [RTerm.eval, h3, hmSlotR]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨by rw [hm0]; simpa using hLayB, by rw [hm0]; simpa using hmNext,
         fun a _ _ => by rw [hm0], hi_0, hlim0, hi0, ho0,
         fun r hr => hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega)⟩)
      (fun ePos st hePos hbd hinv => by
        obtain ⟨hLay, hN, hpr, h10st, h11st, hist, host, hlow⟩ := hinv
        refine ⟨h10st, h11st, ?_⟩
        set cur := (S.take ePos).foldl (expandStepE edges root S) acc
        have hePosS : ePos < S.length := by omega
        have hst_mem : SliceAt st.mem 0 xs := fun idx hidx => by
          rw [hpr _ (by dsimp [slotNextLen]; omega) (Or.inl (by dsimp [dwOffBufB]; omega))]
          exact hmem idx hidx
        have hst_m7 : memRead st.mem 7 = numEdges := by
          rw [hpr 7 (by dsimp [slotNextLen]; omega) (Or.inl (by dsimp [dwOffBufB]; omega)), hm7]
        have hst_root : memRead st.mem (baseWork + slotRoot) = root := by
          rw [hpr _ (by dsimp [slotRoot, slotNextLen]; omega) (Or.inl (by dsimp [slotRoot, dwOffBufB]; omega)), hmRoot]
        have hst_S : SliceAt st.mem (baseWork + dwOffBufA + sIdx * dwK1 k_cut) S := fun idx hidx => by
          have hmul : (sIdx + 1) * dwK1 k_cut ≤ dwCLay k_cut * dwK1 k_cut := Nat.mul_le_mul_right _ (by omega)
          have hstep : sIdx * dwK1 k_cut + idx < dwCLay k_cut * dwK1 k_cut := by rw [Nat.add_mul, Nat.one_mul] at hmul; dsimp [dwK1] at *; omega
          rw [hpr _ (by dsimp [dwOffBufA, slotNextLen]; omega) (Or.inl (by dsimp [dwOffBufA, dwOffBufB, dwLaySz]; omega))]
          exact hS idx hidx
        obtain ⟨u, bu, uLay, uN, upr, iu, ou, gu, xu⟩ :=
          progExpandOneEdgeLoop_execV k_cut (layer := layer) (acc := cur) hsIdx hePosS hbd
            (by rw [hlow rWork (by decide), h3]) (by rw [hlow 8 (by decide), h8]) h10st (by rw [h11st, hS_len])
            hxs_len hst_mem hst_m7 hst_root hN hst_S (by rw [hS_len]; exact hLay)
            hsIdx_lt (by dsimp [dwK1]; omega) (hS_lt _ (List.getElem_mem hePosS))
            (by dsimp only [cur, S]; rw [hacc_eq]) hExp_le hdisj hV hM
        have hnext : (S.take (ePos + 1)).foldl (expandStepE edges root S) acc = expandStepE edges root S cur (S[ePos]'hePosS) := by
          rw [List.take_succ_eq_append_getElem hePosS, List.foldl_append]; rfl
        refine ⟨u, bu, by rw [gu 10 (by decide), h10st], by rw [gu 11 (by decide), h11st], xu,
          fun stN hmN hiN hoN h10N hothN =>
            ⟨by rw [hmN, hnext]; rw [hS_len'] at uLay; exact uLay, by rw [hmN, hnext]; exact uN,
             fun a ha1 ha2 => by rw [hmN, upr a ha1 ha2, hpr a ha1 ha2], h10N,
             by rw [hothN 11 (by decide), gu 11 (by decide), h11st],
             hiN.trans (iu.trans hist), hoN.trans (ou.trans host),
             fun r hr => by rw [hothN r (fun h => by subst h; omega), gu r (by omega), hlow r hr]⟩⟩)
  obtain ⟨hLay', hN', hpr', _, _, hi', ho', hlow'⟩ := hinv'
  have hdone : (S.take (r + 1)).foldl (expandStepE edges root S) acc = acc' := by
    rw [← hS_len, List.take_length]; rfl
  rw [hdone] at hLay' hN'
  have hmul : (r + 1) * (dwExpandEdgeLoopSteps k_cut numEdges + 4) ≤ dwK1 k_cut * (dwExpandEdgeLoopSteps k_cut numEdges + 4) :=
    Nat.mul_le_mul_right _ (by dsimp [dwK1]; omega)
  exact ⟨s', hb', hLay', hN', hpr', hi', ho', hlow',
    hx'.mono (by simp only [RTerm.steps, dwExpandSubsetLoopSteps]; omega) le_rfl le_rfl⟩

private def dwExpandLayerSteps (k_cut numEdges : ℕ) : ℕ :=
  dwCLay k_cut * (dwExpandSubsetLoopSteps k_cut numEdges + 4) + 20

private def progExpandLayer (k_cut : ℕ) : RAMProg 32 :=
  rSeq [
    rStore (.add (.reg rWork) (.const slotNextLen)) (.const 0),
    rFor 8 9 (.load (.add (.reg rWork) (.const slotCurLen))) (progExpandOneSubsetLoop k_cut)
  ]

private lemma progExpandLayer_execV (k_cut : ℕ)
    {baseWork root r numEdges V M : ℕ} {xs : List ℕ} {layer : List (List ℕ)} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (hxs_len : 9 + 3 * numEdges ≤ xs.length)
    (hmem : SliceAt s.mem 0 xs) (hm7 : memRead s.mem 7 = numEdges)
    (hmRoot : memRead s.mem (baseWork + slotRoot) = root)
    (hmSlotR : memRead s.mem (baseWork + slotR) = r)
    (hmCurLen : memRead s.mem (baseWork + slotCurLen) = layer.length)
    (hLayA : LayerAt s.mem (baseWork + dwOffBufA) k_cut (r + 1) layer)
    (hr_next : r + 1 < k_cut)
    (hS_lt : ∀ S ∈ layer, ∀ e ∈ S, e < numEdges)
    (hExp_le : (expandLayer (decodedEdges xs numEdges) root layer).length ≤ dwCLay k_cut)
    (hdisj : xs.length ≤ baseWork)
    (hV : baseWork + dwWorkSz k_cut + 20 ≤ V)
    (hM : baseWork + dwWorkSz k_cut ≤ M) :
    let edges := decodedEdges xs numEdges
    let nextLay := expandLayer edges root layer
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      LayerAt s'.mem (baseWork + dwOffBufB k_cut) k_cut (r + 2) nextLay ∧
      memRead s'.mem (baseWork + slotNextLen) = nextLay.length ∧
      (∀ a, a ≠ baseWork + slotNextLen → (a < baseWork + dwOffBufB k_cut ∨ baseWork + dwOffRawV k_cut ≤ a) →
        memRead s'.mem a = memRead s.mem a) ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 8 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progExpandLayer k_cut) s s' (dwExpandLayerSteps k_cut numEdges) V M := by
  intro edges nextLay
  have hCL_le_Sz : dwCLay k_cut ≤ dwLaySz k_cut := Nat.le_mul_of_pos_right _ (by dsimp [dwK1]; omega)
  obtain ⟨s1, hb1, hm1, hi1, ho1, ag1, hx1⟩ :=
    rStore_execV (addr := .add (.reg rWork) (.const slotNextLen)) (val := .const 0) hs
      (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, h3, max_le_iff]; and_intros <;> (dsimp [dwWorkSz, slotNextLen] at hV ⊢; omega))
      (by simp [RTerm.maxVal]) (by simp only [RTerm.eval, h3]; dsimp [dwWorkSz, slotNextLen] at hM ⊢; omega)
  simp only [RTerm.eval, h3] at hm1
  have hs1_3 : s1.regs (uReg rWork) = baseWork := by rw [ag1 (uReg rWork) (by decide), h3]
  have hs1_curLen : memRead s1.mem (baseWork + slotCurLen) = layer.length := by
    rw [hm1, memRead_memWrite_ne _ _ _ _ (by dsimp [slotCurLen, slotNextLen]; omega), hmCurLen]
  let inv : ℕ → RAMState 32 → Prop := fun sIdx st =>
    let cur := (layer.take sIdx).foldl (expandStepS edges root) []
    LayerAt st.mem (baseWork + dwOffBufB k_cut) k_cut (r + 2) cur ∧
    memRead st.mem (baseWork + slotNextLen) = cur.length ∧
    (∀ a, a ≠ baseWork + slotNextLen → (a < baseWork + dwOffBufB k_cut ∨ baseWork + dwOffRawV k_cut ≤ a) →
      memRead st.mem a = memRead s.mem a) ∧
    st.regs (uReg 8) = sIdx ∧ st.regs (uReg 9) = layer.length ∧
    st.inp = s.inp ∧ st.out = s.out ∧
    (∀ r : UReg, r.val < 8 → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s2, hb2, hinv2, hx2⟩ :=
    rFor_execV (i := 8) (limReg := 9) (lim := .load (.add (.reg rWork) (.const slotCurLen)))
      (K := dwExpandSubsetLoopSteps k_cut numEdges) (N := layer.length) (by decide) hb1
      (by have := hLayA.1; dsimp [dwWorkSz] at hV ⊢; omega) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs1_3, hs1_curLen, max_le_iff]
          have := hLayA.1; and_intros <;> (dsimp [dwWorkSz, slotCurLen] at hV ⊢; omega))
      (by simp [RTerm.eval, hs1_3, hs1_curLen]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨⟨by simp, fun _ h => by simp at h⟩, by rw [hm0, hm1, memRead_memWrite_self]; rfl,
         fun a hne _ => by rw [hm0, hm1, memRead_memWrite_ne _ _ _ _ hne],
         hi_0, hlim0, hi0.trans hi1, ho0.trans ho1,
         fun r hr => by rw [hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega), ag1 (uReg r) r.isLt]⟩)
      (fun sIdx st hsIdx hbd hinv => by
        obtain ⟨hLay, hN, hpr, h8st, h9st, hist, host, hlow⟩ := hinv
        refine ⟨h8st, h9st, ?_⟩
        set cur := (layer.take sIdx).foldl (expandStepS edges root) []
        have hsIdx_CL : sIdx < dwCLay k_cut := lt_of_lt_of_le hsIdx hLayA.1
        have hst_mem : SliceAt st.mem 0 xs := fun idx hidx => by
          rw [hpr _ (by dsimp [slotNextLen]; omega) (Or.inl (by dsimp [dwOffBufB]; omega))]
          exact hmem idx hidx
        have hst_m7 : memRead st.mem 7 = numEdges := by
          rw [hpr 7 (by dsimp [slotNextLen]; omega) (Or.inl (by dsimp [dwOffBufB]; omega)), hm7]
        have hst_root : memRead st.mem (baseWork + slotRoot) = root := by
          rw [hpr _ (by dsimp [slotRoot, slotNextLen]; omega) (Or.inl (by dsimp [slotRoot, dwOffBufB]; omega)), hmRoot]
        have hst_slotR : memRead st.mem (baseWork + slotR) = r := by
          rw [hpr _ (by dsimp [slotR, slotNextLen]; omega) (Or.inl (by dsimp [slotR, dwOffBufB]; omega)), hmSlotR]
        have hst_S : SliceAt st.mem (baseWork + dwOffBufA + sIdx * dwK1 k_cut) (layer[sIdx]'hsIdx) := fun idx hidx => by
          have hmul : (sIdx + 1) * dwK1 k_cut ≤ dwCLay k_cut * dwK1 k_cut := Nat.mul_le_mul_right _ (by omega)
          have hSl := (hLayA.2 sIdx hsIdx).1
          have hstep : sIdx * dwK1 k_cut + idx < dwCLay k_cut * dwK1 k_cut := by rw [Nat.add_mul, Nat.one_mul] at hmul; dsimp [dwK1] at *; omega
          rw [hpr _ (by dsimp [dwOffBufA, slotNextLen]; omega) (Or.inl (by dsimp [dwOffBufA, dwOffBufB, dwLaySz]; omega))]
          exact (hLayA.2 sIdx hsIdx).2 idx hidx
        obtain ⟨u, bu, uLay, uN, upr, iu, ou, gu, xu⟩ :=
          progExpandOneSubsetLoop_execV k_cut (layer := layer) (acc := cur) hbd
            (by rw [hlow rWork (by decide), h3]) h8st hxs_len hst_mem hst_m7 hst_root hst_slotR hN
            hsIdx hr_next (hLayA.2 sIdx hsIdx).1 hst_S (hS_lt _ (List.getElem_mem hsIdx))
            hLay hsIdx_CL rfl hExp_le hdisj hV hM
        have hnext : (layer.take (sIdx + 1)).foldl (expandStepS edges root) [] = expandStepS edges root cur (layer[sIdx]'hsIdx) := by
          rw [List.take_succ_eq_append_getElem hsIdx, List.foldl_append]; rfl
        refine ⟨u, bu, by rw [gu 8 (by decide), h8st], by rw [gu 9 (by decide), h9st], xu,
          fun stN hmN hiN hoN h8N hothN =>
            ⟨by rw [hmN, hnext]; exact uLay, by rw [hmN, hnext]; exact uN,
             fun a ha1 ha2 => by rw [hmN, upr a ha1 ha2, hpr a ha1 ha2], h8N,
             by rw [hothN 9 (by decide), gu 9 (by decide), h9st],
             hiN.trans (iu.trans hist), hoN.trans (ou.trans host),
             fun r hr => by rw [hothN r (fun h => by subst h; omega), gu r (by omega), hlow r hr]⟩⟩)
  obtain ⟨hLay2, hN2, hpr2, _, _, hi2, ho2, hlow2⟩ := hinv2
  rw [List.take_length, ← expandLayer_eq_foldl] at hLay2 hN2
  have hmul : layer.length * (dwExpandSubsetLoopSteps k_cut numEdges + 4) ≤ dwCLay k_cut * (dwExpandSubsetLoopSteps k_cut numEdges + 4) :=
    Nat.mul_le_mul_right _ hLayA.1
  exact ⟨s2, hb2, hLay2, hN2, hpr2, hi2, ho2, hlow2,
    (hx1.seq hx2).mono (by simp only [RTerm.steps, dwExpandLayerSteps]; omega) le_rfl le_rfl⟩

private def dwCopyLaySteps (k_cut : ℕ) : ℕ := dwLaySz k_cut * 16 + 25

private def progCopyBufBToA (k_cut : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign 10 (.load (.add (.reg rWork) (.const slotNextLen))),
    rStore (.add (.reg rWork) (.const slotCurLen)) (.reg 10),
    rFor 8 9 (.mul (.reg 10) (.const (dwK1 k_cut))) (
      rStore (.add (.add (.reg rWork) (.const dwOffBufA)) (.reg 8))
             (.load (.add (.add (.reg rWork) (.const (dwOffBufB k_cut))) (.reg 8))))
  ]

private lemma progCopyBufBToA_execV (k_cut : ℕ)
    {baseWork m' V M : ℕ} {nextLay : List (List ℕ)} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (hmNext : memRead s.mem (baseWork + slotNextLen) = nextLay.length)
    (hLayB : LayerAt s.mem (baseWork + dwOffBufB k_cut) k_cut m' nextLay)
    (hm' : m' ≤ dwK1 k_cut)
    (hV : baseWork + dwWorkSz k_cut + 20 ≤ V)
    (hM : baseWork + dwWorkSz k_cut ≤ M) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      LayerAt s'.mem (baseWork + dwOffBufA) k_cut m' nextLay ∧
      memRead s'.mem (baseWork + slotCurLen) = nextLay.length ∧
      (∀ a, a ≠ baseWork + slotCurLen → (a < baseWork + dwOffBufA ∨ baseWork + dwOffBufB k_cut ≤ a) →
        memRead s'.mem a = memRead s.mem a) ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 8 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progCopyBufBToA k_cut) s s' (dwCopyLaySteps k_cut) V M := by
  have hCL_le_Sz : dwCLay k_cut ≤ dwLaySz k_cut := Nat.le_mul_of_pos_right _ (by dsimp [dwK1]; omega)
  set tot := nextLay.length * dwK1 k_cut
  have htot_le : tot ≤ dwLaySz k_cut := Nat.mul_le_mul_right _ hLayB.1
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr10, hag1, hx1⟩ :=
    rAssign_execV (dst := 10) (e := .load (.add (.reg rWork) (.const slotNextLen))) hs (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, h3, hmNext, max_le_iff]
          have := hLayB.1; and_intros <;> (dsimp [dwWorkSz, slotNextLen] at hV ⊢; omega))
  simp only [RTerm.eval, h3, hmNext] at hr10
  have hs1_3 : s1.regs (uReg rWork) = baseWork := by rw [hag1 rWork (by decide), h3]
  obtain ⟨s2, hb2, hm2, hi2, ho2, ag2, hx2⟩ :=
    rStore_execV (addr := .add (.reg rWork) (.const slotCurLen)) (val := .reg 10) hb1
      (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs1_3, max_le_iff]; and_intros <;> (dsimp [dwWorkSz, slotCurLen] at hV ⊢; omega))
      (by simp [RTerm.maxVal]; exact hb1.1 _) (by simp only [RTerm.eval, hs1_3]; dsimp [dwWorkSz, slotCurLen] at hM ⊢; omega)
  simp only [RTerm.eval, hs1_3, hr10, hm1] at hm2
  have hs2_10 : s2.regs (uReg 10) = nextLay.length := by rw [ag2 (uReg 10) (by decide), hr10]
  have hs2_low : ∀ r : UReg, r.val < 8 → s2.regs (uReg r) = s.regs (uReg r) := fun r hr => by
    rw [ag2 (uReg r) r.isLt, hag1 r (fun h => by subst h; omega)]
  let inv : ℕ → RAMState 32 → Prop := fun j st =>
    (∀ k < j, memRead st.mem (baseWork + dwOffBufA + k) = memRead s.mem (baseWork + dwOffBufB k_cut + k)) ∧
    memRead st.mem (baseWork + slotCurLen) = nextLay.length ∧
    (∀ a, a ≠ baseWork + slotCurLen → (a < baseWork + dwOffBufA ∨ baseWork + dwOffBufB k_cut ≤ a) →
      memRead st.mem a = memRead s.mem a) ∧
    st.regs (uReg 8) = j ∧ st.regs (uReg 9) = tot ∧
    st.inp = s.inp ∧ st.out = s.out ∧
    (∀ r : UReg, r.val < 8 → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s3, hb3, hinv3, hx3⟩ :=
    rFor_execV (i := 8) (limReg := 9) (lim := .mul (.reg 10) (.const (dwK1 k_cut))) (K := 12) (N := tot)
      (by decide) hb2 (by dsimp [dwWorkSz] at hV ⊢; omega) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs2_10, max_le_iff]
          have := hLayB.1
          dsimp only [tot, dwK1] at htot_le
          and_intros <;> (dsimp [dwWorkSz, dwK1] at hV ⊢; omega))
      (by simp only [RTerm.eval, hs2_10, tot]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨fun _ h => by omega, by rw [hm0, hm2, memRead_memWrite_self],
         fun a hne _ => by rw [hm0, hm2, memRead_memWrite_ne _ _ _ _ hne], hi_0, hlim0,
         hi0.trans (hi2.trans hi1), ho0.trans (ho2.trans ho1),
         fun r hr => by rw [hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega), hs2_low r hr]⟩)
      (fun j st hj hbd hinv => by
        obtain ⟨hcp, hcur, hpr, h8st, h9st, hist, host, hlow⟩ := hinv
        refine ⟨h8st, h9st, ?_⟩
        have hst3 : st.regs (uReg rWork) = baseWork := by rw [hlow rWork (by decide), h3]
        have hread_B : memRead st.mem (baseWork + dwOffBufB k_cut + j) = memRead s.mem (baseWork + dwOffBufB k_cut + j) :=
          hpr _ (by dsimp [slotCurLen, dwOffBufB]; omega) (Or.inr (by omega))
        obtain ⟨u1, bu1, mu1, iu1, ou1, ag1, xu1⟩ :=
          rStore_execV (addr := .add (.add (.reg rWork) (.const dwOffBufA)) (.reg 8))
            (val := .load (.add (.add (.reg rWork) (.const (dwOffBufB k_cut))) (.reg 8))) hbd
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst3, h8st, max_le_iff]
                and_intros <;> (dsimp [dwWorkSz, dwOffBufA] at htot_le hV ⊢; omega))
            (by simp only [RTerm.maxVal, RTerm.eval, hst3, h8st, max_le_iff]
                and_intros <;> first | exact hbd.memRead_le _ | (dsimp [dwWorkSz, dwOffBufB] at htot_le hV ⊢; omega))
            (by simp only [RTerm.eval, hst3, h8st]; dsimp [dwWorkSz, dwOffBufA] at htot_le hM ⊢; omega)
        simp only [RTerm.eval, hst3, h8st, hread_B] at mu1
        refine ⟨u1, bu1, by rw [ag1 (uReg 8) (by decide), h8st], by rw [ag1 (uReg 9) (by decide), h9st],
          xu1.mono (by simp [RTerm.steps]) le_rfl le_rfl,
          fun stN hmN hiN hoN h8N hothN => ?_⟩
        refine ⟨fun k hk => ?_,
          by rw [hmN, mu1, memRead_memWrite_ne _ _ _ _ (by dsimp [slotCurLen, dwOffBufA]; omega), hcur],
          fun a ha1 ha2 => by
            rw [hmN, mu1, memRead_memWrite_ne _ _ _ _ (match ha2 with
              | Or.inl h1 => by omega
              | Or.inr h2 => by dsimp [dwOffBufA, dwOffBufB] at h2 ⊢; omega)]
            exact hpr a ha1 ha2,
          h8N, by rw [hothN 9 (by decide), ag1 (uReg 9) (by decide), h9st],
          hiN.trans (iu1.trans hist), hoN.trans (ou1.trans host),
          fun r hr => by rw [hothN r (fun h => by subst h; omega), ag1 (uReg r) r.isLt, hlow r hr]⟩
        rw [hmN, mu1]
        by_cases hkj : k = j
        · subst hkj; rw [memRead_memWrite_self]
        · rw [memRead_memWrite_ne _ _ _ _ (by omega)]; exact hcp k (by omega))
  obtain ⟨hcp3, hcur3, hpr3, _, _, hi3, ho3, hlow3⟩ := hinv3
  have hmul : tot * 16 ≤ dwLaySz k_cut * 16 := Nat.mul_le_mul_right _ htot_le
  refine ⟨s3, hb3, ?_, hcur3, hpr3, hi3, ho3, hlow3,
    (hx1.seq (hx2.seq hx3)).mono (by simp only [RTerm.steps, dwCopyLaySteps]; omega) le_rfl le_rfl⟩
  refine ⟨hLayB.1, fun idx hidx => ?_⟩
  obtain ⟨hl, hsl⟩ := hLayB.2 idx hidx
  refine ⟨hl, fun j hj => ?_⟩
  have hmul' : (idx + 1) * dwK1 k_cut ≤ nextLay.length * dwK1 k_cut := Nat.mul_le_mul_right _ (by omega)
  have hoff : idx * dwK1 k_cut + j < tot := by dsimp [tot]; rw [Nat.add_mul, Nat.one_mul] at hmul'; omega
  rw [Nat.add_assoc, hcp3 _ hoff, ← Nat.add_assoc]
  exact hsl j hj

private def dwMobiusLayerSteps (k_cut numEdges : ℕ) : ℕ :=
  dwEmitLayerSteps k_cut numEdges + dwExpandLayerSteps k_cut numEdges + dwCopyLaySteps k_cut + 60

private def progEmitMobiusLayer (k_cut : ℕ) : RAMProg 32 :=
  rSeq [
    rStore (.add (.reg rWork) (.const slotR)) (.reg 10),
    rStore (.add (.reg rWork) (.const slotKCut)) (.reg 11),
    progEmitLayerJobs k_cut,
    rAssign 10 (.load (.add (.reg rWork) (.const slotR))),
    rIfNz (.lt (.add (.reg 10) (.const 1)) (.const k_cut)) (rSeq [
      progExpandLayer k_cut,
      progCopyBufBToA k_cut,
      rStore (.add (.reg rWork) (.const slotMaskLim))
        (.mul (.const 2) (.load (.add (.reg rWork) (.const slotMaskLim))))
    ]) .skip,
    rAssign 10 (.load (.add (.reg rWork) (.const slotR))),
    rAssign 11 (.load (.add (.reg rWork) (.const slotKCut)))
  ]

private lemma progEmitMobiusLayer_execV (k_cut : ℕ)
    {baseLen baseWork ptr nJobs root r Lw h numEdges V M : ℕ}
    {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (h5 : s.regs (uReg rOutP) = ptr)
    (h6 : s.regs (uReg rNJob) = nJobs)
    (h7 : s.regs (uReg rBLen) = baseLen)
    (h10 : s.regs (uReg 10) = r)
    (h11 : s.regs (uReg 11) = k_cut)
    (hxs_len : 9 + 3 * numEdges ≤ xs.length)
    (hmem : SliceAt s.mem 0 xs) (hm7 : memRead s.mem 7 = numEdges)
    (hmRoot : memRead s.mem (baseWork + slotRoot) = root)
    (hmNumE : memRead s.mem (baseWork + slotNumE) = numEdges)
    (hmCurLen : memRead s.mem (baseWork + slotCurLen) = (connLayerAtRoot (attachWireLens Lw h (decodedEdges xs numEdges)) root r).length)
    (hmMaskLim : memRead s.mem (baseWork + slotMaskLim) = 2 ^ (r + 1))
    (hlen : ∀ i < numEdges, memRead s.mem (baseLen + i) = wireLenOfKind Lw h ((decodedEdges xs numEdges).getD i (0, 0, 0)).2.2)
    (hLayA : LayerAt s.mem (baseWork + dwOffBufA) k_cut (r + 1) (connLayerAtRoot (attachWireLens Lw h (decodedEdges xs numEdges)) root r))
    (hroot_lt : root < numEdges) (hr_lt : r < k_cut)
    (hdeg3 : ∀ v : ℕ, ((attachWireLens Lw h (decodedEdges xs numEdges)).filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length ≤ 3)
    (he_ne : ∀ e ∈ attachWireLens Lw h (decodedEdges xs numEdges), e.1 ≠ e.2.1)
    (he_len : ∀ e ∈ attachWireLens Lw h (decodedEdges xs numEdges), e.2.2 ≤ Lw + 3 * h + 1)
    (hdisj : xs.length ≤ baseWork ∧ baseLen + numEdges ≤ baseWork ∧ baseWork + dwWorkSz k_cut ≤ ptr)
    (hV : baseWork + dwWorkSz k_cut + ptr +
        (4 + 4 * (3 * (k_cut + 1))) * (dwCLay k_cut * 2 ^ k_cut) + nJobs + dwCLay k_cut * 2 ^ k_cut + 60 ≤ V)
    (hM : ptr + (4 + 4 * (3 * (k_cut + 1))) * (dwCLay k_cut * 2 ^ k_cut) + 20 ≤ M) :
    let lenEdges := attachWireLens Lw h (decodedEdges xs numEdges)
    let layJobs := (connLayerAtRoot lenEdges root r).flatMap (mobiusJobsOfSubset k_cut lenEdges)
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      SliceAt s'.mem ptr (encodeJobs layJobs) ∧
      MemPresWorkOut s.mem s'.mem baseWork (baseWork + dwWorkSz k_cut) ptr (ptr + (encodeJobs layJobs).length) ∧
      memRead s'.mem (baseWork + slotRoot) = root ∧
      memRead s'.mem (baseWork + slotNumE) = numEdges ∧
      (r + 1 < k_cut →
        LayerAt s'.mem (baseWork + dwOffBufA) k_cut (r + 2) (connLayerAtRoot lenEdges root (r + 1)) ∧
        memRead s'.mem (baseWork + slotCurLen) = (connLayerAtRoot lenEdges root (r + 1)).length ∧
        memRead s'.mem (baseWork + slotMaskLim) = 2 ^ (r + 2)) ∧
      s'.regs (uReg rOutP) = ptr + (encodeJobs layJobs).length ∧
      s'.regs (uReg rNJob) = nJobs + layJobs.length ∧
      s'.regs (uReg 10) = r ∧ s'.regs (uReg 11) = k_cut ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 8 → r ≠ rOutP → r ≠ rNJob → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progEmitMobiusLayer k_cut) s s' (dwMobiusLayerSteps k_cut numEdges) V M := by
  intro lenEdges layJobs
  set edges := decodedEdges xs numEdges
  set layer := connLayerAtRoot lenEdges root r
  have hlenE_len : lenEdges.length = numEdges := by rw [attachWireLens_length, decodedEdges_length]
  have hroot_lenE : root < lenEdges.length := by omega
  have hS_ok : ∀ S ∈ layer,
      (∀ e ∈ S, e < numEdges) ∧
      (subsetVerts lenEdges S).length ≤ k_cut + 1 ∧
      (∀ mask, (subsetSegs lenEdges (subsetVerts lenEdges S) (subseqByMask S mask)).length ≤ 3 * (k_cut + 1)) := by
    intro S hS
    have hS_enum : S ∈ enumConnectedSubsets lenEdges k_cut := by
      unfold enumConnectedSubsets enumConnectedAtRoot
      exact List.mem_flatMap.mpr ⟨root, List.mem_range.mpr hroot_lenE,
        List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr_lt, hS⟩⟩
    obtain ⟨_, _, hnd_v, hp_le, _⟩ := enumConnectedSubsets_verts_spec hS_enum
    have hlt_all := ((enumConnectedAtRoot_spec lenEdges k_cut root hroot_lenE).1 r S hS).2.2.2.1
    refine ⟨fun e he => by have := hlt_all e he; omega, hp_le, fun mask => ?_⟩
    have hc := (subsetSegs_counts (L := Lw) (h := h) (k_cut := k_cut) (T := subseqByMask S mask)
      hnd_v hp_le hdeg3 he_ne he_len).1
    dsimp only [lenEdges, edges] at hc hp_le ⊢; omega
  -- 1. Save slotR, slotKCut
  obtain ⟨u1, bu1, mu1, iu1, ou1, ag1, xu1⟩ :=
    rStore_execV (addr := .add (.reg rWork) (.const slotR)) (val := .reg 10) hs
      (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, h3, max_le_iff]; and_intros <;> (dsimp [dwWorkSz, slotR] at hV ⊢; omega))
      (by simp [RTerm.maxVal]; exact hs.1 _) (by simp only [RTerm.eval, h3]; dsimp [dwWorkSz, slotR] at hdisj hM ⊢; omega)
  simp only [RTerm.eval, h3, h10] at mu1
  have hu1_3 : u1.regs (uReg rWork) = baseWork := by rw [ag1 (uReg rWork) (by decide), h3]
  have hu1_11 : u1.regs (uReg 11) = k_cut := by rw [ag1 (uReg 11) (by decide), h11]
  obtain ⟨u2, bu2, mu2, iu2, ou2, ag2, xu2⟩ :=
    rStore_execV (addr := .add (.reg rWork) (.const slotKCut)) (val := .reg 11) bu1
      (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu1_3, max_le_iff]; and_intros <;> (dsimp [dwWorkSz, slotKCut] at hV ⊢; omega))
      (by simp [RTerm.maxVal]; exact bu1.1 _) (by simp only [RTerm.eval, hu1_3]; dsimp [dwWorkSz, slotKCut] at hdisj hM ⊢; omega)
  simp only [RTerm.eval, hu1_3, hu1_11] at mu2
  have hpr_s_u2 : MemPresOutside s.mem u2.mem (baseWork + slotR) (baseWork + slotKCut + 1) := by
    rw [mu2, mu1]
    exact (MemPresOutside.memWrite_in (by dsimp [slotR, slotKCut]; omega) (by dsimp [slotR, slotKCut]; omega)).trans
      (MemPresOutside.memWrite_in (by dsimp [slotR, slotKCut]; omega) (by dsimp [slotR, slotKCut]; omega))
  have hu2_low : ∀ r : UReg, r.val < 8 → u2.regs (uReg r) = s.regs (uReg r) := fun r hr => by
    rw [ag2 (uReg r) r.isLt, ag1 (uReg r) r.isLt]
  -- 2. Call progEmitLayerJobs
  obtain ⟨u3, bu3, usl3, upr3, ulowRaw3, hu3_5, hu3_6, iu3, ou3, gu3, xu3⟩ :=
    progEmitLayerJobs_execV k_cut (layer := layer) (Lw := Lw) (h := h) (numEdges := numEdges) bu2
      (by rw [hu2_low rWork (by decide), h3]) (by rw [hu2_low rOutP (by decide), h5])
      (by rw [hu2_low rNJob (by decide), h6]) (by rw [hu2_low rBLen (by decide), h7])
      hxs_len (hmem.of_presOutside hpr_s_u2 (Or.inl (by dsimp [slotR]; omega)))
      (by rw [hpr_s_u2 7 (Or.inl (by dsimp [slotR]; omega)), hm7])
      (by rw [mu2, memRead_memWrite_ne _ _ _ _ (by dsimp [slotR, slotKCut]; omega), mu1, memRead_memWrite_self])
      (by rw [hpr_s_u2 _ (Or.inr (by dsimp [slotKCut, slotCurLen]; omega)), hmCurLen])
      (by rw [hpr_s_u2 _ (Or.inr (by dsimp [slotKCut, slotMaskLim]; omega)), hmMaskLim])
      (fun i hi => by rw [hpr_s_u2 _ (Or.inl (by dsimp [slotR]; omega))]; exact hlen i hi)
      (hLayA.of_presOutside (by dsimp [dwK1]; omega) hpr_s_u2 (Or.inr (by dsimp [slotKCut, dwOffBufA]; omega)))
      hr_lt hS_ok hdisj hV hM
  have hu3_3 : u3.regs (uReg rWork) = baseWork := by rw [gu3 rWork (by decide) (by decide) (by decide), hu2_low rWork (by decide), h3]
  have hu3_slotR : memRead u3.mem (baseWork + slotR) = r := by
    rw [ulowRaw3 _ (by dsimp [slotR]; omega) (by dsimp [slotR, dwOffRawV]; omega) (by dsimp [slotR, slotCntAddr]; omega),
        mu2, memRead_memWrite_ne _ _ _ _ (by dsimp [slotR, slotKCut]; omega), mu1, memRead_memWrite_self]
  have hu3_slotKCut : memRead u3.mem (baseWork + slotKCut) = k_cut := by
    rw [ulowRaw3 _ (by dsimp [slotKCut]; omega) (by dsimp [slotKCut, dwOffRawV]; omega) (by dsimp [slotKCut, slotCntAddr]; omega),
        mu2, memRead_memWrite_self]
  have hu3_root : memRead u3.mem (baseWork + slotRoot) = root := by
    rw [ulowRaw3 _ (by dsimp [slotRoot]; omega) (by dsimp [slotRoot, dwOffRawV]; omega) (by dsimp [slotRoot, slotCntAddr]; omega),
        hpr_s_u2 _ (Or.inl (by dsimp [slotRoot, slotR]; omega)), hmRoot]
  have hu3_numE : memRead u3.mem (baseWork + slotNumE) = numEdges := by
    rw [ulowRaw3 _ (by dsimp [slotNumE]; omega) (by dsimp [slotNumE, dwOffRawV]; omega) (by dsimp [slotNumE, slotCntAddr]; omega),
        hpr_s_u2 _ (Or.inl (by dsimp [slotNumE, slotR]; omega)), hmNumE]
  have hu3_curLen : memRead u3.mem (baseWork + slotCurLen) = layer.length := by
    rw [ulowRaw3 _ (by dsimp [slotCurLen]; omega) (by dsimp [slotCurLen, dwOffRawV]; omega) (by dsimp [slotCurLen, slotCntAddr]; omega),
        hpr_s_u2 _ (Or.inr (by dsimp [slotKCut, slotCurLen]; omega)), hmCurLen]
  have hu3_maskLim : memRead u3.mem (baseWork + slotMaskLim) = 2 ^ (r + 1) := by
    rw [ulowRaw3 _ (by dsimp [slotMaskLim]; omega) (by dsimp [slotMaskLim, dwOffRawV]; omega) (by dsimp [slotMaskLim, slotCntAddr]; omega),
        hpr_s_u2 _ (Or.inr (by dsimp [slotKCut, slotMaskLim]; omega)), hmMaskLim]
  have hu3_layA : LayerAt u3.mem (baseWork + dwOffBufA) k_cut (r + 1) layer :=
    hLayA.of_mem_eq (by dsimp [dwK1]; omega) fun a ha1 ha2 => by
      rw [ulowRaw3 a (by dsimp [dwOffBufA] at ha1; omega) (by dsimp [dwOffBufA, dwOffRawV] at ha2 ⊢; omega)
          (by dsimp [dwOffBufA, slotCntAddr] at ha1 ⊢; omega),
          hpr_s_u2 a (Or.inr (by dsimp [slotKCut, dwOffBufA] at ha1 ⊢; omega))]
  -- 3. Load r10 := slotR
  obtain ⟨u4, bu4, mu4, iu4, ou4, ru10, gu4, xu4⟩ :=
    rAssign_execV (dst := 10) (e := .load (.add (.reg rWork) (.const slotR))) bu3 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu3_3, hu3_slotR, max_le_iff]
          and_intros <;> (dsimp [dwWorkSz, slotR, dwK1] at hV ⊢; omega))
  simp only [RTerm.eval, hu3_3, hu3_slotR] at ru10
  have hpr_s_u4 : MemPresWorkOut s.mem u4.mem baseWork (baseWork + dwWorkSz k_cut) ptr (ptr + (encodeJobs layJobs).length) := by
    rw [mu4]
    exact (MemPresWorkOut.of_work (hpr_s_u2.mono (by dsimp [slotR]; omega) (by dsimp [dwWorkSz, slotKCut]; omega))).trans upr3
  -- 4. Conditional expand + copy + double maskLim
  let P5 : RAMState 32 → Prop := fun z =>
    SliceAt z.mem ptr (encodeJobs layJobs) ∧
    MemPresWorkOut s.mem z.mem baseWork (baseWork + dwWorkSz k_cut) ptr (ptr + (encodeJobs layJobs).length) ∧
    memRead z.mem (baseWork + slotRoot) = root ∧
    memRead z.mem (baseWork + slotNumE) = numEdges ∧
    memRead z.mem (baseWork + slotR) = r ∧
    memRead z.mem (baseWork + slotKCut) = k_cut ∧
    (r + 1 < k_cut →
      LayerAt z.mem (baseWork + dwOffBufA) k_cut (r + 2) (connLayerAtRoot lenEdges root (r + 1)) ∧
      memRead z.mem (baseWork + slotCurLen) = (connLayerAtRoot lenEdges root (r + 1)).length ∧
      memRead z.mem (baseWork + slotMaskLim) = 2 ^ (r + 2)) ∧
    z.regs (uReg rOutP) = ptr + (encodeJobs layJobs).length ∧
    z.regs (uReg rNJob) = nJobs + layJobs.length ∧
    z.inp = u4.inp ∧ z.out = u4.out ∧
    (∀ r : UReg, r.val < 8 → r ≠ rOutP → r ≠ rNJob → z.regs (uReg r) = s.regs (uReg r))
  obtain ⟨u5, bu5, hP5, xu5⟩ :=
    rIfNz_execV (cond := .lt (.add (.reg 10) (.const 1)) (.const k_cut))
      (K := dwExpandLayerSteps k_cut numEdges + dwCopyLaySteps k_cut + 20) bu4 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, ru10, max_le_iff]
          and_intros <;> first | (dsimp [dwWorkSz, dwK1] at hV ⊢; omega) | (split_ifs <;> omega))
      (P := P5)
      (fun hnz t0 bt0 mt0 it0 ot0 agt0 => by
        have hr_next : r + 1 < k_cut := by simp only [RTerm.eval, ru10] at hnz; split_ifs at hnz with h <;> [exact h; omega]
        have ht0_m : t0.mem = u3.mem := mt0.trans mu4
        have hExp_eq : expandLayer edges root layer = connLayerAtRoot lenEdges root (r + 1) := by
          dsimp only [layer]; rw [connLayerAtRoot, expandLayer_attachWireLens]
        have hdeg_range := deg_range_of_filter_le lenEdges hdeg3
        have hExp_le : (expandLayer edges root layer).length ≤ dwCLay k_cut := by
          rw [hExp_eq]
          calc (connLayerAtRoot lenEdges root (r + 1)).length
              ≤ (6 * (r + 1 + 1)) ^ (r + 1) := connLayerAtRoot_length_le lenEdges root hdeg_range (r + 1)
            _ ≤ (6 * (k_cut + 1)) ^ (r + 1) := Nat.pow_le_pow_left (by omega) _
            _ ≤ (6 * (k_cut + 1)) ^ k_cut := Nat.pow_le_pow_right (by omega) (by omega)
        obtain ⟨t1, bt1, tLay1, tN1, tpr1, it1, ot1, gt1, xt1⟩ :=
          progExpandLayer_execV k_cut (layer := layer) bt0
            (by rw [agt0 (uReg rWork) (by decide), gu4 rWork (by decide), hu3_3]) hxs_len
            (by rw [ht0_m, ← mu4]; exact hmem.of_presWorkOut hpr_s_u4 (Or.inl (by omega)) (Or.inl (by omega)))
            (by rw [ht0_m, ← mu4, hpr_s_u4 7 (Or.inl (by omega)) (Or.inl (by omega)), hm7])
            (by rw [ht0_m, hu3_root]) (by rw [ht0_m, hu3_slotR]) (by rw [ht0_m, hu3_curLen])
            (by rw [ht0_m]; exact hu3_layA) hr_next (fun S hS => (hS_ok S hS).1) hExp_le hdisj.1 (by omega) (by omega)
        obtain ⟨t2, bt2, tLay2, tCur2, tpr2, it2, ot2, gt2, xt2⟩ :=
          progCopyBufBToA_execV k_cut bt1 (by rw [gt1 rWork (by decide), agt0 (uReg rWork) (by decide), gu4 rWork (by decide), hu3_3])
            tN1 tLay1 (by dsimp [dwK1]; omega) (by omega) (by omega)
        have ht2_3 : t2.regs (uReg rWork) = baseWork := by
          rw [gt2 rWork (by decide), gt1 rWork (by decide), agt0 (uReg rWork) (by decide), gu4 rWork (by decide), hu3_3]
        have ht2_maskLim : memRead t2.mem (baseWork + slotMaskLim) = 2 ^ (r + 1) := by
          rw [tpr2 _ (by dsimp [slotMaskLim, slotCurLen]; omega) (Or.inl (by dsimp [slotMaskLim, dwOffBufA]; omega)),
              tpr1 _ (by dsimp [slotMaskLim, slotNextLen]; omega) (Or.inl (by dsimp [slotMaskLim, dwOffBufB]; omega)),
              ht0_m, hu3_maskLim]
        have h2pow_le : 2 * 2 ^ (r + 1) ≤ 2 ^ k_cut := by
          have : 2 * 2 ^ (r + 1) = 2 ^ (r + 2) := by ring
          rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
        have h1_CL : 1 ≤ dwCLay k_cut := Nat.one_le_pow _ _ (by omega)
        have hpow_V : 2 ^ k_cut ≤ dwCLay k_cut * 2 ^ k_cut := by simpa using Nat.mul_le_mul_right (2 ^ k_cut) h1_CL
        obtain ⟨t3, bt3, mt3, it3, ot3, ag3, xt3⟩ :=
          rStore_execV (addr := .add (.reg rWork) (.const slotMaskLim))
            (val := .mul (.const 2) (.load (.add (.reg rWork) (.const slotMaskLim)))) bt2
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht2_3, max_le_iff]; and_intros <;> (dsimp [dwWorkSz, slotMaskLim] at hV ⊢; omega))
            (by simp only [RTerm.maxVal, RTerm.eval, ht2_3, ht2_maskLim, max_le_iff]
                and_intros <;> (dsimp [dwWorkSz, slotMaskLim] at hV ⊢; omega))
            (by simp only [RTerm.eval, ht2_3]; dsimp [dwWorkSz, slotMaskLim] at hdisj hM ⊢; omega)
        simp only [RTerm.eval, ht2_3, ht2_maskLim] at mt3
        have hpr_t0_t3_work : MemPresOutside t0.mem t3.mem baseWork (baseWork + dwWorkSz k_cut) := fun a ha => by
          rcases ha with hlo | hhi
          · rw [mt3, memRead_memWrite_ne _ _ _ _ (by dsimp [slotMaskLim]; omega),
                tpr2 a (by dsimp [slotCurLen]; omega) (Or.inl (by dsimp [dwOffBufA]; omega)),
                tpr1 a (by dsimp [slotNextLen]; omega) (Or.inl (by dsimp [dwOffBufB]; omega))]
          · rw [mt3, memRead_memWrite_ne _ _ _ _ (by dsimp [dwWorkSz, slotMaskLim] at hhi ⊢; omega),
                tpr2 a (by dsimp [dwWorkSz, slotCurLen] at hhi ⊢; omega) (Or.inr (by dsimp [dwWorkSz, dwOffBufB] at hhi ⊢; omega)),
                tpr1 a (by dsimp [dwWorkSz, slotNextLen] at hhi ⊢; omega) (Or.inr (by dsimp [dwWorkSz, dwOffRawV] at hhi ⊢; omega))]
        have ht3_low : ∀ r : UReg, r.val < 8 → t3.regs (uReg r) = u3.regs (uReg r) := fun r hr => by
          rw [ag3 (uReg r) r.isLt, gt2 r hr, gt1 r hr, agt0 (uReg r) r.isLt, gu4 r (fun h => by subst h; omega)]
        refine ⟨t3, bt3, ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩,
          by rw [ht3_low rOutP (by decide), hu3_5], by rw [ht3_low rNJob (by decide), hu3_6],
          it3.trans (it2.trans (it1.trans it0)), ot3.trans (ot2.trans (ot1.trans ot0)),
          fun r hr h5' h6' => by rw [ht3_low r hr, gu3 r hr h5' h6', hu2_low r hr]⟩,
          (xt1.seq (xt2.seq xt3)).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩
        · exact (by rw [ht0_m]; exact usl3 : SliceAt t0.mem _ _).of_presOutside hpr_t0_t3_work (Or.inr hdisj.2.2)
        · exact hpr_s_u4.trans (MemPresWorkOut.of_work (by rw [← mt0]; exact hpr_t0_t3_work))
        · rw [mt3, memRead_memWrite_ne _ _ _ _ (by dsimp [slotRoot, slotMaskLim]; omega),
              tpr2 _ (by dsimp [slotRoot, slotCurLen]; omega) (Or.inl (by dsimp [slotRoot, dwOffBufA]; omega)),
              tpr1 _ (by dsimp [slotRoot, slotNextLen]; omega) (Or.inl (by dsimp [slotRoot, dwOffBufB]; omega)), ht0_m, hu3_root]
        · rw [mt3, memRead_memWrite_ne _ _ _ _ (by dsimp [slotNumE, slotMaskLim]; omega),
              tpr2 _ (by dsimp [slotNumE, slotCurLen]; omega) (Or.inl (by dsimp [slotNumE, dwOffBufA]; omega)),
              tpr1 _ (by dsimp [slotNumE, slotNextLen]; omega) (Or.inl (by dsimp [slotNumE, dwOffBufB]; omega)), ht0_m, hu3_numE]
        · rw [mt3, memRead_memWrite_ne _ _ _ _ (by dsimp [slotR, slotMaskLim]; omega),
              tpr2 _ (by dsimp [slotR, slotCurLen]; omega) (Or.inl (by dsimp [slotR, dwOffBufA]; omega)),
              tpr1 _ (by dsimp [slotR, slotNextLen]; omega) (Or.inl (by dsimp [slotR, dwOffBufB]; omega)), ht0_m, hu3_slotR]
        · rw [mt3, memRead_memWrite_ne _ _ _ _ (by dsimp [slotKCut, slotMaskLim]; omega),
              tpr2 _ (by dsimp [slotKCut, slotCurLen]; omega) (Or.inl (by dsimp [slotKCut, dwOffBufA]; omega)),
              tpr1 _ (by dsimp [slotKCut, slotNextLen]; omega) (Or.inl (by dsimp [slotKCut, dwOffBufB]; omega)), ht0_m, hu3_slotKCut]
        · rw [← hExp_eq]
          have hwr : MemPresOutside t2.mem t3.mem (baseWork + slotMaskLim) (baseWork + slotMaskLim + 1) := by
            rw [mt3]; exact MemPresOutside.memWrite_in le_rfl (by omega)
          exact tLay2.of_presOutside (by dsimp [dwK1]; omega) hwr (Or.inr (by dsimp [slotMaskLim, dwOffBufA]; omega))
        · rw [← hExp_eq, mt3, memRead_memWrite_ne _ _ _ _ (by dsimp [slotCurLen, slotMaskLim]; omega), tCur2]
        · rw [mt3, memRead_memWrite_self]; ring)
      (fun hz t0 bt0 mt0 it0 ot0 agt0 => by
        have hnot : ¬ (r + 1 < k_cut) := by
          simp only [RTerm.eval, ru10] at hz; intro h; simp only [h, ↓reduceIte] at hz; omega
        have ht0_m : t0.mem = u3.mem := mt0.trans mu4
        exact ⟨t0, bt0, ⟨by rw [ht0_m]; exact usl3, by rw [mt0]; exact hpr_s_u4,
          by rw [ht0_m, hu3_root], by rw [ht0_m, hu3_numE], by rw [ht0_m, hu3_slotR], by rw [ht0_m, hu3_slotKCut],
          fun h => absurd h hnot,
          by rw [agt0 (uReg rOutP) (by decide), gu4 rOutP (by decide), hu3_5],
          by rw [agt0 (uReg rNJob) (by decide), gu4 rNJob (by decide), hu3_6], it0, ot0,
          fun r hr h5' h6' => by rw [agt0 (uReg r) r.isLt, gu4 r (fun h => by subst h; omega), gu3 r hr h5' h6', hu2_low r hr]⟩,
          (ExecV.skip bt0).mono (by omega) le_rfl le_rfl⟩)
  obtain ⟨hsl5, hpr5, hroot5, hnumE5, hslotR5, hslotK5, hnext5, h5_5, h6_5, iu5, ou5, hlow5⟩ := hP5
  have hu5_3 : u5.regs (uReg rWork) = baseWork := by rw [hlow5 rWork (by decide) (by decide) (by decide), h3]
  -- 5. Restore r10, r11
  obtain ⟨u6, bu6, mu6, iu6, ou6, ru10_6, gu6, xu6⟩ :=
    rAssign_execV (dst := 10) (e := .load (.add (.reg rWork) (.const slotR))) bu5 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu5_3, hslotR5, max_le_iff]
          and_intros <;> (dsimp [dwWorkSz, slotR, dwK1] at hV ⊢; omega))
  simp only [RTerm.eval, hu5_3, hslotR5] at ru10_6
  have hu6_3 : u6.regs (uReg rWork) = baseWork := by rw [gu6 rWork (by decide), hu5_3]
  obtain ⟨u7, bu7, mu7, iu7, ou7, ru11_7, gu7, xu7⟩ :=
    rAssign_execV (dst := 11) (e := .load (.add (.reg rWork) (.const slotKCut))) bu6 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu6_3, mu6, hslotK5, max_le_iff]
          and_intros <;> (dsimp [dwWorkSz, slotKCut, dwK1] at hV ⊢; omega))
  simp only [RTerm.eval, hu6_3, mu6, hslotK5] at ru11_7
  have hu7_m : u7.mem = u5.mem := mu7.trans mu6
  exact ⟨u7, bu7, by rw [hu7_m]; exact hsl5, by rw [hu7_m]; exact hpr5,
    by rw [hu7_m, hroot5], by rw [hu7_m, hnumE5], by rw [hu7_m]; exact hnext5,
    by rw [gu7 rOutP (by decide), gu6 rOutP (by decide), h5_5],
    by rw [gu7 rNJob (by decide), gu6 rNJob (by decide), h6_5],
    by rw [gu7 10 (by decide), ru10_6], ru11_7,
    iu7.trans (iu6.trans (iu5.trans (iu4.trans (iu3.trans (iu2.trans iu1))))),
    ou7.trans (ou6.trans (ou5.trans (ou4.trans (ou3.trans (ou2.trans ou1))))),
    fun r hr h5' h6' => by rw [gu7 r (fun h => by subst h; omega), gu6 r (fun h => by subst h; omega), hlow5 r hr h5' h6'],
    (xu1.seq (xu2.seq (xu3.seq (xu4.seq (xu5.seq (xu6.seq xu7)))))).mono
      (by simp only [RTerm.steps, dwMobiusLayerSteps]; omega) le_rfl le_rfl⟩

private def dwMobiusRootSteps (k_cut numEdges : ℕ) : ℕ :=
  k_cut * (dwMobiusLayerSteps k_cut numEdges + 4) + 50

private def progEmitMobiusRoot (k_cut : ℕ) : RAMProg 32 :=
  rSeq [
    rStore (.add (.reg rWork) (.const dwOffBufA)) (.reg 8),
    rStore (.add (.reg rWork) (.const slotCurLen)) (.const 1),
    rStore (.add (.reg rWork) (.const slotMaskLim)) (.const 2),
    rStore (.add (.reg rWork) (.const slotRoot)) (.reg 8),
    rStore (.add (.reg rWork) (.const slotNumE)) (.reg 9),
    rFor 10 11 (.const k_cut) (progEmitMobiusLayer k_cut),
    rAssign 8 (.load (.add (.reg rWork) (.const slotRoot))),
    rAssign 9 (.load (.add (.reg rWork) (.const slotNumE)))
  ]

private lemma progEmitMobiusRoot_execV (k_cut : ℕ)
    {baseLen baseWork ptr nJobs root Lw h numEdges V M : ℕ}
    {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (h5 : s.regs (uReg rOutP) = ptr)
    (h6 : s.regs (uReg rNJob) = nJobs)
    (h7 : s.regs (uReg rBLen) = baseLen)
    (h8 : s.regs (uReg 8) = root)
    (h9 : s.regs (uReg 9) = numEdges)
    (hxs_len : 9 + 3 * numEdges ≤ xs.length)
    (hmem : SliceAt s.mem 0 xs) (hm7 : memRead s.mem 7 = numEdges)
    (hlen : ∀ i < numEdges, memRead s.mem (baseLen + i) = wireLenOfKind Lw h ((decodedEdges xs numEdges).getD i (0, 0, 0)).2.2)
    (hroot_lt : root < numEdges)
    (hdeg3 : ∀ v : ℕ, ((attachWireLens Lw h (decodedEdges xs numEdges)).filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length ≤ 3)
    (he_ne : ∀ e ∈ attachWireLens Lw h (decodedEdges xs numEdges), e.1 ≠ e.2.1)
    (he_len : ∀ e ∈ attachWireLens Lw h (decodedEdges xs numEdges), e.2.2 ≤ Lw + 3 * h + 1)
    (hdisj : xs.length ≤ baseWork ∧ baseLen + numEdges ≤ baseWork ∧ baseWork + dwWorkSz k_cut ≤ ptr)
    (hV : baseWork + dwWorkSz k_cut + ptr +
        (4 + 4 * (3 * (k_cut + 1))) * (k_cut * dwCLay k_cut * 2 ^ k_cut) +
        (4 + 4 * (3 * (k_cut + 1))) * (dwCLay k_cut * 2 ^ k_cut) +
        nJobs + k_cut * dwCLay k_cut * 2 ^ k_cut + dwCLay k_cut * 2 ^ k_cut + 60 ≤ V)
    (hM : ptr + (4 + 4 * (3 * (k_cut + 1))) * (k_cut * dwCLay k_cut * 2 ^ k_cut) +
        (4 + 4 * (3 * (k_cut + 1))) * (dwCLay k_cut * 2 ^ k_cut) + 20 ≤ M) :
    let lenEdges := attachWireLens Lw h (decodedEdges xs numEdges)
    let rootJobs := (enumConnectedAtRoot lenEdges k_cut root).flatMap (mobiusJobsOfSubset k_cut lenEdges)
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      SliceAt s'.mem ptr (encodeJobs rootJobs) ∧
      MemPresWorkOut s.mem s'.mem baseWork (baseWork + dwWorkSz k_cut) ptr (ptr + (encodeJobs rootJobs).length) ∧
      s'.regs (uReg rOutP) = ptr + (encodeJobs rootJobs).length ∧
      s'.regs (uReg rNJob) = nJobs + rootJobs.length ∧
      s'.regs (uReg 8) = root ∧ s'.regs (uReg 9) = numEdges ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 8 → r ≠ rOutP → r ≠ rNJob → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progEmitMobiusRoot k_cut) s s' (dwMobiusRootSteps k_cut numEdges) V M := by
  intro lenEdges rootJobs
  have hlenE_len : lenEdges.length = numEdges := by rw [attachWireLens_length, decodedEdges_length]
  have hroot_lenE : root < lenEdges.length := by omega
  have hdeg_range := deg_range_of_filter_le lenEdges hdeg3
  have hlay_le : ∀ r < k_cut, (connLayerAtRoot lenEdges root r).length ≤ dwCLay k_cut := fun r hr => by
    calc (connLayerAtRoot lenEdges root r).length
        ≤ (6 * (r + 1)) ^ r := connLayerAtRoot_length_le lenEdges root hdeg_range r
      _ ≤ (6 * (k_cut + 1)) ^ r := Nat.pow_le_pow_left (by omega) r
      _ ≤ (6 * (k_cut + 1)) ^ k_cut := Nat.pow_le_pow_right (by omega) (by omega)
  set jobCap := 4 + 4 * (3 * (k_cut + 1))
  let layJobsOf : ℕ → List DWJob := fun r => (connLayerAtRoot lenEdges root r).flatMap (mobiusJobsOfSubset k_cut lenEdges)
  have hlayJobs_cnt : ∀ r < k_cut, (layJobsOf r).length ≤ dwCLay k_cut * 2 ^ k_cut := fun r hr => by
    dsimp only [layJobsOf]
    have h1 := List.length_flatMap (l := connLayerAtRoot lenEdges root r) (f := mobiusJobsOfSubset k_cut lenEdges)
    have hle : ∀ S ∈ connLayerAtRoot lenEdges root r, (mobiusJobsOfSubset k_cut lenEdges S).length ≤ 2 ^ k_cut := fun S hS => by
      have hSl := ((enumConnectedAtRoot_spec lenEdges k_cut root hroot_lenE).1 r S hS).1
      simp only [mobiusJobsOfSubset, List.length_map, List.length_range, hSl]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hsum : ∀ (l : List (List ℕ)), (∀ S ∈ l, (mobiusJobsOfSubset k_cut lenEdges S).length ≤ 2 ^ k_cut) →
        (l.flatMap (mobiusJobsOfSubset k_cut lenEdges)).length ≤ l.length * 2 ^ k_cut := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro ha; simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1' := ha a List.mem_cons_self
        have h2' := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        rw [Nat.add_mul, Nat.one_mul]; omega
    exact (hsum _ hle).trans (Nat.mul_le_mul_right _ (hlay_le r hr))
  have hlayJobs_enc : ∀ r < k_cut, (encodeJobs (layJobsOf r)).length ≤ jobCap * (dwCLay k_cut * 2 ^ k_cut) := fun r hr => by
    have hseg : ∀ j ∈ layJobsOf r, (encodeJob j).length ≤ jobCap := fun j hj => by
      rw [encodeJob_length]
      dsimp only [layJobsOf] at hj
      rcases List.mem_flatMap.mp hj with ⟨S, hS, hjS⟩
      rcases List.mem_map.mp hjS with ⟨mask, _, rfl⟩
      have hS_enum : S ∈ enumConnectedSubsets lenEdges k_cut := by
        unfold enumConnectedSubsets enumConnectedAtRoot
        exact List.mem_flatMap.mpr ⟨root, List.mem_range.mpr hroot_lenE,
          List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, hS⟩⟩
      obtain ⟨_, _, hnd_v, hp_le, _⟩ := enumConnectedSubsets_verts_spec hS_enum
      have hc := (subsetSegs_counts (L := Lw) (h := h) (k_cut := k_cut) (T := subseqByMask S mask)
        hnd_v hp_le hdeg3 he_ne he_len).1
      dsimp only [jobCap, lenEdges] at hc hp_le ⊢; omega
    have hfl : ∀ (js : List DWJob), (∀ j ∈ js, (encodeJob j).length ≤ jobCap) →
        (encodeJobs js).length ≤ jobCap * js.length := by
      intro js; induction js with
      | nil => intro _; simp [encodeJobs]
      | cons a tl ih =>
        intro ha; unfold encodeJobs at ih ⊢; simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1' := ha a List.mem_cons_self
        have h2' := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        rw [Nat.mul_add, Nat.mul_one]; omega
    exact (hfl _ hseg).trans (Nat.mul_le_mul_left _ (hlayJobs_cnt r hr))
  have hpref_cnt : ∀ r ≤ k_cut, ((List.range r).flatMap layJobsOf).length ≤ r * dwCLay k_cut * 2 ^ k_cut := fun r hr => by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
      have h1 := ih (by omega); have h2 := hlayJobs_cnt r (by omega)
      have hmul : (r + 1) * dwCLay k_cut * 2 ^ k_cut = r * dwCLay k_cut * 2 ^ k_cut + dwCLay k_cut * 2 ^ k_cut := by ring
      omega
  have hpref_enc : ∀ r ≤ k_cut, (encodeJobs ((List.range r).flatMap layJobsOf)).length ≤
      jobCap * (r * dwCLay k_cut * 2 ^ k_cut) := fun r hr => by
    induction r with
    | zero => simp [encodeJobs]
    | succ r ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      unfold encodeJobs at ih ⊢; rw [List.flatMap_append, List.length_append]
      have h1 := ih (by omega); have h2 := hlayJobs_enc r (by omega); unfold encodeJobs at h2
      have hmul : jobCap * ((r + 1) * dwCLay k_cut * 2 ^ k_cut) =
          jobCap * (r * dwCLay k_cut * 2 ^ k_cut) + jobCap * (dwCLay k_cut * 2 ^ k_cut) := by ring
      omega
  -- 1. Five init stores: bufA[0] := root, slotCurLen := 1, slotMaskLim := 2, slotRoot := root, slotNumE := numEdges
  obtain ⟨u1, bu1, mu1, iu1, ou1, ag1, xu1⟩ :=
    rStore_execV (addr := .add (.reg rWork) (.const dwOffBufA)) (val := .reg 8) hs
      (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, h3, max_le_iff]; and_intros <;> (dsimp [dwWorkSz, dwOffBufA] at hV ⊢; omega))
      (by simp [RTerm.maxVal]; exact hs.1 _) (by simp only [RTerm.eval, h3]; dsimp [dwWorkSz, dwOffBufA] at hdisj hM ⊢; omega)
  simp only [RTerm.eval, h3, h8] at mu1
  have hu1_3 : u1.regs (uReg rWork) = baseWork := by rw [ag1 (uReg rWork) (by decide), h3]
  obtain ⟨u2, bu2, mu2, iu2, ou2, ag2, xu2⟩ :=
    rStore_execV (addr := .add (.reg rWork) (.const slotCurLen)) (val := .const 1) bu1
      (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu1_3, max_le_iff]; and_intros <;> (dsimp [dwWorkSz, slotCurLen] at hV ⊢; omega))
      (by simp [RTerm.maxVal]; omega) (by simp only [RTerm.eval, hu1_3]; dsimp [dwWorkSz, slotCurLen] at hdisj hM ⊢; omega)
  simp only [RTerm.eval, hu1_3] at mu2
  have hu2_3 : u2.regs (uReg rWork) = baseWork := by rw [ag2 (uReg rWork) (by decide), hu1_3]
  obtain ⟨u3, bu3, mu3, iu3, ou3, ag3, xu3⟩ :=
    rStore_execV (addr := .add (.reg rWork) (.const slotMaskLim)) (val := .const 2) bu2
      (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu2_3, max_le_iff]; and_intros <;> (dsimp [dwWorkSz, slotMaskLim] at hV ⊢; omega))
      (by simp [RTerm.maxVal]; omega) (by simp only [RTerm.eval, hu2_3]; dsimp [dwWorkSz, slotMaskLim] at hdisj hM ⊢; omega)
  simp only [RTerm.eval, hu2_3] at mu3
  have hu3_3 : u3.regs (uReg rWork) = baseWork := by rw [ag3 (uReg rWork) (by decide), hu2_3]
  have hu3_8 : u3.regs (uReg 8) = root := by rw [ag3 (uReg 8) (by decide), ag2 (uReg 8) (by decide), ag1 (uReg 8) (by decide), h8]
  obtain ⟨u4, bu4, mu4, iu4, ou4, ag4, xu4⟩ :=
    rStore_execV (addr := .add (.reg rWork) (.const slotRoot)) (val := .reg 8) bu3
      (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu3_3, max_le_iff]; and_intros <;> (dsimp [dwWorkSz, slotRoot] at hV ⊢; omega))
      (by simp [RTerm.maxVal]; exact bu3.1 _) (by simp only [RTerm.eval, hu3_3]; dsimp [dwWorkSz, slotRoot] at hdisj hM ⊢; omega)
  simp only [RTerm.eval, hu3_3, hu3_8] at mu4
  have hu4_3 : u4.regs (uReg rWork) = baseWork := by rw [ag4 (uReg rWork) (by decide), hu3_3]
  have hu4_9 : u4.regs (uReg 9) = numEdges := by
    rw [ag4 (uReg 9) (by decide), ag3 (uReg 9) (by decide), ag2 (uReg 9) (by decide), ag1 (uReg 9) (by decide), h9]
  obtain ⟨u5, bu5, mu5, iu5, ou5, ag5, xu5⟩ :=
    rStore_execV (addr := .add (.reg rWork) (.const slotNumE)) (val := .reg 9) bu4
      (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu4_3, max_le_iff]; and_intros <;> (dsimp [dwWorkSz, slotNumE] at hV ⊢; omega))
      (by simp [RTerm.maxVal]; exact bu4.1 _) (by simp only [RTerm.eval, hu4_3]; dsimp [dwWorkSz, slotNumE] at hdisj hM ⊢; omega)
  simp only [RTerm.eval, hu4_3, hu4_9] at mu5
  have hpr_s_u5 : MemPresOutside s.mem u5.mem baseWork (baseWork + dwWorkSz k_cut) := by
    rw [mu5, mu4, mu3, mu2, mu1]
    exact ((((MemPresOutside.memWrite_in (by dsimp [dwOffBufA]; omega) (by dsimp [dwWorkSz, dwOffBufA, dwK1]; omega)).trans
      (MemPresOutside.memWrite_in (by dsimp [slotCurLen]; omega) (by dsimp [dwWorkSz, slotCurLen]; omega))).trans
      (MemPresOutside.memWrite_in (by dsimp [slotMaskLim]; omega) (by dsimp [dwWorkSz, slotMaskLim]; omega))).trans
      (MemPresOutside.memWrite_in (by dsimp [slotRoot]; omega) (by dsimp [dwWorkSz, slotRoot]; omega))).trans
      (MemPresOutside.memWrite_in (by dsimp [slotNumE]; omega) (by dsimp [dwWorkSz, slotNumE]; omega))
  have hu5_low : ∀ r : UReg, r.val < 8 → u5.regs (uReg r) = s.regs (uReg r) := fun r hr => by
    rw [ag5 (uReg r) r.isLt, ag4 (uReg r) r.isLt, ag3 (uReg r) r.isLt, ag2 (uReg r) r.isLt, ag1 (uReg r) r.isLt]
  -- 2. Layer loop `r = 0 .. k_cut - 1`
  let inv : ℕ → RAMState 32 → Prop := fun r st =>
    let em := (List.range r).flatMap layJobsOf
    SliceAt st.mem ptr (encodeJobs em) ∧
    MemPresWorkOut s.mem st.mem baseWork (baseWork + dwWorkSz k_cut) ptr (ptr + (encodeJobs em).length) ∧
    memRead st.mem (baseWork + slotRoot) = root ∧
    memRead st.mem (baseWork + slotNumE) = numEdges ∧
    (r < k_cut →
      LayerAt st.mem (baseWork + dwOffBufA) k_cut (r + 1) (connLayerAtRoot lenEdges root r) ∧
      memRead st.mem (baseWork + slotCurLen) = (connLayerAtRoot lenEdges root r).length ∧
      memRead st.mem (baseWork + slotMaskLim) = 2 ^ (r + 1)) ∧
    st.regs (uReg rOutP) = ptr + (encodeJobs em).length ∧
    st.regs (uReg rNJob) = nJobs + em.length ∧
    st.regs (uReg 10) = r ∧ st.regs (uReg 11) = k_cut ∧
    st.inp = s.inp ∧ st.out = s.out ∧
    (∀ r : UReg, r.val < 8 → r ≠ rOutP → r ≠ rNJob → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨u6, bu6, hinv6, xu6⟩ :=
    rFor_execV (i := 10) (limReg := 11) (lim := .const k_cut) (K := dwMobiusLayerSteps k_cut numEdges) (N := k_cut)
      (by decide) bu5 (by dsimp [dwWorkSz, dwK1] at hV ⊢; omega) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]; dsimp [dwWorkSz, dwK1] at hV ⊢; omega) (by simp [RTerm.eval]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨by simp [encodeJobs, SliceAt.nil], by rw [hm0]; exact MemPresWorkOut.of_work hpr_s_u5,
         by rw [hm0, mu5, memRead_memWrite_ne _ _ _ _ (by dsimp [slotRoot, slotNumE]; omega), mu4, memRead_memWrite_self],
         by rw [hm0, mu5, memRead_memWrite_self],
         fun _ => ⟨⟨by have : 1 ≤ dwCLay k_cut := Nat.one_le_pow _ _ (by omega); simp [connLayerAtRoot]; exact this,
           fun idx hidx => by
             have h0 : idx = 0 := by simp [connLayerAtRoot] at hidx; omega
             subst h0; refine ⟨rfl, fun j hj => ?_⟩
             have hj0 : j = 0 := by simp [connLayerAtRoot] at hj; omega
             subst hj0; simp only [Nat.zero_mul, Nat.add_zero, connLayerAtRoot, List.getElem_cons_zero]
             rw [hm0, mu5, memRead_memWrite_ne _ _ _ _ (by dsimp [dwOffBufA, slotNumE]; omega),
                 mu4, memRead_memWrite_ne _ _ _ _ (by dsimp [dwOffBufA, slotRoot]; omega),
                 mu3, memRead_memWrite_ne _ _ _ _ (by dsimp [dwOffBufA, slotMaskLim]; omega),
                 mu2, memRead_memWrite_ne _ _ _ _ (by dsimp [dwOffBufA, slotCurLen]; omega), mu1, memRead_memWrite_self]⟩,
           by rw [hm0, mu5, memRead_memWrite_ne _ _ _ _ (by dsimp [slotCurLen, slotNumE]; omega),
                  mu4, memRead_memWrite_ne _ _ _ _ (by dsimp [slotCurLen, slotRoot]; omega),
                  mu3, memRead_memWrite_ne _ _ _ _ (by dsimp [slotCurLen, slotMaskLim]; omega), mu2, memRead_memWrite_self]; rfl,
           by rw [hm0, mu5, memRead_memWrite_ne _ _ _ _ (by dsimp [slotMaskLim, slotNumE]; omega),
                  mu4, memRead_memWrite_ne _ _ _ _ (by dsimp [slotMaskLim, slotRoot]; omega), mu3, memRead_memWrite_self]; rfl⟩,
         by rw [hoth0 rOutP (by decide) (by decide), hu5_low rOutP (by decide), h5]; simp [encodeJobs],
         by rw [hoth0 rNJob (by decide) (by decide), hu5_low rNJob (by decide), h6]; simp, hi_0, hlim0,
         hi0.trans (iu5.trans (iu4.trans (iu3.trans (iu2.trans iu1)))),
         ho0.trans (ou5.trans (ou4.trans (ou3.trans (ou2.trans ou1)))),
         fun r hr h5' h6' => by rw [hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega), hu5_low r hr]⟩)
      (fun r st hr hbd hinv => by
        obtain ⟨hsl, hpr, hrootSt, hnumESt, hlayInfo, h5st, h6st, h10st, h11st, hist, host, hlow⟩ := hinv
        refine ⟨h10st, h11st, ?_⟩
        obtain ⟨hLayA, hCurLen, hMaskLim⟩ := hlayInfo hr
        set em := (List.range r).flatMap layJobsOf
        have hem_cnt : em.length ≤ k_cut * dwCLay k_cut * 2 ^ k_cut := by
          have h1 := hpref_cnt r (by omega)
          have h2 : r * dwCLay k_cut * 2 ^ k_cut ≤ k_cut * dwCLay k_cut * 2 ^ k_cut :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
          exact le_trans h1 h2
        have hem_enc : (encodeJobs em).length ≤ jobCap * (k_cut * dwCLay k_cut * 2 ^ k_cut) := by
          have h1 := hpref_enc r (by omega)
          have h2 : r * dwCLay k_cut * 2 ^ k_cut ≤ k_cut * dwCLay k_cut * 2 ^ k_cut :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
          exact le_trans h1 (Nat.mul_le_mul_left _ h2)
        obtain ⟨w, bw, wsl, wpr, wroot, wnumE, wnext, hw5, hw6, hw10, hw11, iw, ow, gw, xw⟩ :=
          progEmitMobiusLayer_execV k_cut (Lw := Lw) (h := h) (numEdges := numEdges) hbd
            (by rw [hlow rWork (by decide) (by decide) (by decide), h3]) h5st h6st
            (by rw [hlow rBLen (by decide) (by decide) (by decide), h7]) h10st h11st hxs_len
            (hmem.of_presWorkOut hpr (Or.inl (by omega)) (Or.inl (by omega)))
            (by rw [hpr 7 (Or.inl (by omega)) (Or.inl (by omega)), hm7])
            hrootSt hnumESt hCurLen hMaskLim
            (fun i hi => by rw [hpr (baseLen + i) (Or.inl (by omega)) (Or.inl (by omega))]; exact hlen i hi)
            hLayA hroot_lt hr hdeg3 he_ne he_len ⟨hdisj.1, hdisj.2.1, by omega⟩
            (by dsimp only [jobCap] at hem_enc hV; omega)
            (by dsimp only [jobCap] at hem_enc hM; omega)
        have hnext_em : (List.range (r + 1)).flatMap layJobsOf = em ++ layJobsOf r := by
          dsimp only [em]; rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hnext_enc : encodeJobs ((List.range (r + 1)).flatMap layJobsOf) = encodeJobs em ++ encodeJobs (layJobsOf r) := by
          rw [hnext_em]; unfold encodeJobs; rw [List.flatMap_append]
        refine ⟨w, bw, hw10, hw11, xw, fun stN hmN hiN hoN h10N hothN => ?_⟩
        refine ⟨?_, ?_, by rw [hmN, wroot], by rw [hmN, wnumE], by rw [hmN]; exact wnext, ?_, ?_, h10N,
          by rw [hothN 11 (by decide), hw11], hiN.trans (iw.trans hist), hoN.trans (ow.trans host),
          fun r' hr' h5' h6' => by rw [hothN r' (fun h => by subst h; omega), gw r' hr' h5' h6', hlow r' hr' h5' h6']⟩
        · rw [hmN, hnext_enc]
          exact (hsl.of_presWorkOut wpr (Or.inr hdisj.2.2) (Or.inl le_rfl)).append wsl
        · rw [hmN, hnext_enc, List.length_append]
          exact (hpr.mono le_rfl le_rfl le_rfl (by omega)).trans
            (wpr.mono le_rfl le_rfl (by omega) (by dsimp only [layJobsOf, lenEdges]; omega))
        · rw [hothN rOutP (by decide), hw5, hnext_enc, List.length_append]; dsimp only [layJobsOf, lenEdges]; omega
        · rw [hothN rNJob (by decide), hw6, hnext_em, List.length_append]; dsimp only [layJobsOf, lenEdges]; omega)
  obtain ⟨hsl6, hpr6, hroot6, hnumE6, _, h5_6, h6_6, _, _, hi6, ho6, hlow6⟩ := hinv6
  have hroot_eq : (List.range k_cut).flatMap layJobsOf = rootJobs := by
    dsimp only [rootJobs, enumConnectedAtRoot, layJobsOf]; rw [flatMap_flatMap_eq]
  rw [hroot_eq] at hsl6 hpr6 h5_6 h6_6
  -- 3. Restore r8, r9
  have hu6_3 : u6.regs (uReg rWork) = baseWork := by rw [hlow6 rWork (by decide) (by decide) (by decide), h3]
  obtain ⟨u7, bu7, mu7, iu7, ou7, ru8, gu7, xu7⟩ :=
    rAssign_execV (dst := 8) (e := .load (.add (.reg rWork) (.const slotRoot))) bu6 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu6_3, hroot6, max_le_iff]
          and_intros <;> (dsimp [dwWorkSz, slotRoot] at hV ⊢; omega))
  simp only [RTerm.eval, hu6_3, hroot6] at ru8
  have hu7_3 : u7.regs (uReg rWork) = baseWork := by rw [gu7 rWork (by decide), hu6_3]
  obtain ⟨u8, bu8, mu8, iu8, ou8, ru9, gu8, xu8⟩ :=
    rAssign_execV (dst := 9) (e := .load (.add (.reg rWork) (.const slotNumE))) bu7 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu7_3, mu7, hnumE6, max_le_iff]
          and_intros <;> (dsimp [dwWorkSz, slotNumE] at hV ⊢; omega))
  simp only [RTerm.eval, hu7_3, mu7, hnumE6] at ru9
  have hu8_m : u8.mem = u6.mem := mu8.trans mu7
  exact ⟨u8, bu8, by rw [hu8_m]; exact hsl6, by rw [hu8_m]; exact hpr6,
    by rw [gu8 rOutP (by decide), gu7 rOutP (by decide), h5_6],
    by rw [gu8 rNJob (by decide), gu7 rNJob (by decide), h6_6],
    by rw [gu8 8 (by decide), ru8], ru9,
    iu8.trans (iu7.trans hi6), ou8.trans (ou7.trans ho6),
    fun r hr h5' h6' => by rw [gu8 r (fun h => by subst h; omega), gu7 r (fun h => by subst h; omega), hlow6 r hr h5' h6'],
    (xu1.seq (xu2.seq (xu3.seq (xu4.seq (xu5.seq (xu6.seq (xu7.seq xu8))))))).mono
      (by simp only [RTerm.steps, dwMobiusRootSteps]; omega) le_rfl le_rfl⟩

private def dwMobiusAllSteps (k_cut numEdges : ℕ) : ℕ :=
  numEdges * (dwMobiusRootSteps k_cut numEdges + 4) + 10

private def progEmitMobiusAll (k_cut : ℕ) : RAMProg 32 :=
  rFor 8 9 (.load (.const 7)) (progEmitMobiusRoot k_cut)

private lemma progEmitMobiusAll_execV (k_cut : ℕ)
    {baseLen baseWork ptr nJobs Lw h numEdges V M : ℕ}
    {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h3 : s.regs (uReg rWork) = baseWork)
    (h5 : s.regs (uReg rOutP) = ptr)
    (h6 : s.regs (uReg rNJob) = nJobs)
    (h7 : s.regs (uReg rBLen) = baseLen)
    (hxs_len : 9 + 3 * numEdges ≤ xs.length)
    (hmem : SliceAt s.mem 0 xs) (hm7 : memRead s.mem 7 = numEdges)
    (hlen : ∀ i < numEdges, memRead s.mem (baseLen + i) = wireLenOfKind Lw h ((decodedEdges xs numEdges).getD i (0, 0, 0)).2.2)
    (hdeg3 : ∀ v : ℕ, ((attachWireLens Lw h (decodedEdges xs numEdges)).filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length ≤ 3)
    (he_ne : ∀ e ∈ attachWireLens Lw h (decodedEdges xs numEdges), e.1 ≠ e.2.1)
    (he_len : ∀ e ∈ attachWireLens Lw h (decodedEdges xs numEdges), e.2.2 ≤ Lw + 3 * h + 1)
    (hdisj : xs.length ≤ baseWork ∧ baseLen + numEdges ≤ baseWork ∧ baseWork + dwWorkSz k_cut ≤ ptr)
    (hV : baseWork + dwWorkSz k_cut + ptr +
        (4 + 4 * (3 * (k_cut + 1))) * ((numEdges + 1) * k_cut * dwCLay k_cut * 2 ^ k_cut + dwCLay k_cut * 2 ^ k_cut) +
        nJobs + (numEdges + 1) * k_cut * dwCLay k_cut * 2 ^ k_cut + dwCLay k_cut * 2 ^ k_cut + 60 ≤ V)
    (hM : ptr + (4 + 4 * (3 * (k_cut + 1))) * ((numEdges + 1) * k_cut * dwCLay k_cut * 2 ^ k_cut + dwCLay k_cut * 2 ^ k_cut) + 20 ≤ M) :
    let lenEdges := attachWireLens Lw h (decodedEdges xs numEdges)
    let mJobs := dwMobiusJobs k_cut lenEdges
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      SliceAt s'.mem ptr (encodeJobs mJobs) ∧
      MemPresWorkOut s.mem s'.mem baseWork (baseWork + dwWorkSz k_cut) ptr (ptr + (encodeJobs mJobs).length) ∧
      s'.regs (uReg rOutP) = ptr + (encodeJobs mJobs).length ∧
      s'.regs (uReg rNJob) = nJobs + mJobs.length ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val < 8 → r ≠ rOutP → r ≠ rNJob → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progEmitMobiusAll k_cut) s s' (dwMobiusAllSteps k_cut numEdges) V M := by
  intro lenEdges mJobs
  have hlenE_len : lenEdges.length = numEdges := by rw [attachWireLens_length, decodedEdges_length]
  have hdeg_range := deg_range_of_filter_le lenEdges hdeg3
  set jobCap := 4 + 4 * (3 * (k_cut + 1))
  let rootJobsOf : ℕ → List DWJob := fun root =>
    (enumConnectedAtRoot lenEdges k_cut root).flatMap (mobiusJobsOfSubset k_cut lenEdges)
  have hroot_cnt : ∀ root < numEdges, (rootJobsOf root).length ≤ k_cut * dwCLay k_cut * 2 ^ k_cut := fun root hroot => by
    have hrootE : root < lenEdges.length := by omega
    have hfl : ∀ (ls : List (List ℕ)), (∀ S ∈ ls, (mobiusJobsOfSubset k_cut lenEdges S).length ≤ 2 ^ k_cut) →
        (ls.flatMap (mobiusJobsOfSubset k_cut lenEdges)).length ≤ ls.length * 2 ^ k_cut := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons a tl ih =>
        intro ha; simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 := ha a List.mem_cons_self; have h2 := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        rw [Nat.add_mul, Nat.one_mul]; omega
    have henum_le : (enumConnectedAtRoot lenEdges k_cut root).length ≤ k_cut * dwCLay k_cut := by
      unfold enumConnectedAtRoot
      have hsub : ∀ n ≤ k_cut, ((List.range n).flatMap (connLayerAtRoot lenEdges root)).length ≤ n * dwCLay k_cut := by
        intro n hn; induction n with
        | zero => simp
        | succ n ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
          have h1 := ih (by omega)
          have h2 : (connLayerAtRoot lenEdges root n).length ≤ dwCLay k_cut :=
            calc (connLayerAtRoot lenEdges root n).length
                ≤ (6 * (n + 1)) ^ n := connLayerAtRoot_length_le lenEdges root hdeg_range n
              _ ≤ (6 * (k_cut + 1)) ^ n := Nat.pow_le_pow_left (by omega) n
              _ ≤ (6 * (k_cut + 1)) ^ k_cut := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.add_mul, Nat.one_mul]; omega
      exact hsub k_cut le_rfl
    have hS_le : ∀ S ∈ enumConnectedAtRoot lenEdges k_cut root, (mobiusJobsOfSubset k_cut lenEdges S).length ≤ 2 ^ k_cut := fun S hS => by
      rcases List.mem_flatMap.mp hS with ⟨r, hr, hSr⟩
      have hr' : r < k_cut := List.mem_range.mp hr
      have hSl := ((enumConnectedAtRoot_spec lenEdges k_cut root hrootE).1 r S hSr).1
      simp only [mobiusJobsOfSubset, List.length_map, List.length_range, hSl]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact (hfl _ hS_le).trans (Nat.mul_le_mul_right _ henum_le)
  have hroot_enc : ∀ root < numEdges, (encodeJobs (rootJobsOf root)).length ≤ jobCap * (k_cut * dwCLay k_cut * 2 ^ k_cut) := fun root hroot => by
    have hrootE : root < lenEdges.length := by omega
    have hseg : ∀ j ∈ rootJobsOf root, (encodeJob j).length ≤ jobCap := fun j hj => by
      rw [encodeJob_length]
      rcases List.mem_flatMap.mp hj with ⟨S, hS, hjS⟩
      rcases List.mem_map.mp hjS with ⟨mask, _, rfl⟩
      have hS_enum : S ∈ enumConnectedSubsets lenEdges k_cut :=
        List.mem_flatMap.mpr ⟨root, List.mem_range.mpr hrootE, hS⟩
      obtain ⟨_, _, hnd_v, hp_le, _⟩ := enumConnectedSubsets_verts_spec hS_enum
      have hc := (subsetSegs_counts (L := Lw) (h := h) (k_cut := k_cut) (T := subseqByMask S mask)
        hnd_v hp_le hdeg3 he_ne he_len).1
      dsimp only [jobCap, lenEdges] at hc hp_le ⊢; omega
    have hfl : ∀ (js : List DWJob), (∀ j ∈ js, (encodeJob j).length ≤ jobCap) →
        (encodeJobs js).length ≤ jobCap * js.length := by
      intro js; induction js with
      | nil => intro _; simp [encodeJobs]
      | cons a tl ih =>
        intro ha; unfold encodeJobs at ih ⊢; simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 := ha a List.mem_cons_self; have h2 := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        rw [Nat.mul_add, Nat.mul_one]; omega
    exact (hfl _ hseg).trans (Nat.mul_le_mul_left _ (hroot_cnt root hroot))
  have hpref_cnt : ∀ n ≤ numEdges, ((List.range n).flatMap rootJobsOf).length ≤ n * k_cut * dwCLay k_cut * 2 ^ k_cut := fun n hn => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
      have h1 := ih (by omega); have h2 := hroot_cnt n (by omega)
      have hmul : (n + 1) * k_cut * dwCLay k_cut * 2 ^ k_cut =
          n * k_cut * dwCLay k_cut * 2 ^ k_cut + k_cut * dwCLay k_cut * 2 ^ k_cut := by ring
      omega
  have hpref_enc : ∀ n ≤ numEdges, (encodeJobs ((List.range n).flatMap rootJobsOf)).length ≤
      jobCap * (n * k_cut * dwCLay k_cut * 2 ^ k_cut) := fun n hn => by
    induction n with
    | zero => simp [encodeJobs]
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      unfold encodeJobs at ih ⊢; rw [List.flatMap_append, List.length_append]
      have h1 := ih (by omega); have h2 := hroot_enc n (by omega); unfold encodeJobs at h2
      have hmul : jobCap * ((n + 1) * k_cut * dwCLay k_cut * 2 ^ k_cut) =
          jobCap * (n * k_cut * dwCLay k_cut * 2 ^ k_cut) + jobCap * (k_cut * dwCLay k_cut * 2 ^ k_cut) := by ring
      omega
  let inv : ℕ → RAMState 32 → Prop := fun root st =>
    let em := (List.range root).flatMap rootJobsOf
    SliceAt st.mem ptr (encodeJobs em) ∧
    MemPresWorkOut s.mem st.mem baseWork (baseWork + dwWorkSz k_cut) ptr (ptr + (encodeJobs em).length) ∧
    st.regs (uReg rOutP) = ptr + (encodeJobs em).length ∧
    st.regs (uReg rNJob) = nJobs + em.length ∧
    st.regs (uReg 8) = root ∧ st.regs (uReg 9) = numEdges ∧
    st.inp = s.inp ∧ st.out = s.out ∧
    (∀ r : UReg, r.val < 8 → r ≠ rOutP → r ≠ rNJob → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s', hb', hinv', hx'⟩ :=
    rFor_execV (i := 8) (limReg := 9) (lim := .load (.const 7)) (K := dwMobiusRootSteps k_cut numEdges) (N := numEdges)
      (by decide) hs (by omega) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hm7, max_le_iff]; and_intros <;> omega)
      (by simp [RTerm.eval, hm7]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨by simp [encodeJobs, SliceAt.nil], by rw [hm0]; exact MemPresWorkOut.refl _ _ _ _ _,
         by rw [hoth0 rOutP (by decide) (by decide), h5]; simp [encodeJobs],
         by rw [hoth0 rNJob (by decide) (by decide), h6]; simp, hi_0, hlim0, hi0, ho0,
         fun r hr h5' h6' => hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega)⟩)
      (fun root st hroot hbd hinv => by
        obtain ⟨hsl, hpr, h5st, h6st, h8st, h9st, hist, host, hlow⟩ := hinv
        refine ⟨h8st, h9st, ?_⟩
        set em := (List.range root).flatMap rootJobsOf
        have hem_cnt : em.length + k_cut * dwCLay k_cut * 2 ^ k_cut ≤ (numEdges + 1) * k_cut * dwCLay k_cut * 2 ^ k_cut := by
          have h1 : em.length ≤ root * k_cut * dwCLay k_cut * 2 ^ k_cut := hpref_cnt root (by omega)
          have h2 : (root + 1) * k_cut * dwCLay k_cut * 2 ^ k_cut ≤ (numEdges + 1) * k_cut * dwCLay k_cut * 2 ^ k_cut :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
          have hmul : (root + 1) * k_cut * dwCLay k_cut * 2 ^ k_cut =
              root * k_cut * dwCLay k_cut * 2 ^ k_cut + k_cut * dwCLay k_cut * 2 ^ k_cut := by ring
          omega
        have hem_enc : (encodeJobs em).length + jobCap * (k_cut * dwCLay k_cut * 2 ^ k_cut) +
            jobCap * (dwCLay k_cut * 2 ^ k_cut) ≤
            jobCap * ((numEdges + 1) * k_cut * dwCLay k_cut * 2 ^ k_cut + dwCLay k_cut * 2 ^ k_cut) := by
          have h1 : (encodeJobs em).length ≤ jobCap * (root * k_cut * dwCLay k_cut * 2 ^ k_cut) := hpref_enc root (by omega)
          have h2 : (root + 1) * k_cut * dwCLay k_cut * 2 ^ k_cut ≤ (numEdges + 1) * k_cut * dwCLay k_cut * 2 ^ k_cut :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
          have hmul1 : jobCap * ((root + 1) * k_cut * dwCLay k_cut * 2 ^ k_cut) =
              jobCap * (root * k_cut * dwCLay k_cut * 2 ^ k_cut) + jobCap * (k_cut * dwCLay k_cut * 2 ^ k_cut) := by ring
          have hmul2 : jobCap * ((numEdges + 1) * k_cut * dwCLay k_cut * 2 ^ k_cut + dwCLay k_cut * 2 ^ k_cut) =
              jobCap * ((numEdges + 1) * k_cut * dwCLay k_cut * 2 ^ k_cut) + jobCap * (dwCLay k_cut * 2 ^ k_cut) := by ring
          have h3 := Nat.mul_le_mul_left jobCap h2
          omega
        obtain ⟨w, bw, wsl, wpr, hw5, hw6, hw8, hw9, iw, ow, gw, xw⟩ :=
          progEmitMobiusRoot_execV k_cut (Lw := Lw) (h := h) (numEdges := numEdges) hbd
            (by rw [hlow rWork (by decide) (by decide) (by decide), h3]) h5st h6st
            (by rw [hlow rBLen (by decide) (by decide) (by decide), h7]) h8st h9st hxs_len
            (hmem.of_presWorkOut hpr (Or.inl (by omega)) (Or.inl (by omega)))
            (by rw [hpr 7 (Or.inl (by omega)) (Or.inl (by omega)), hm7])
            (fun i hi => by rw [hpr (baseLen + i) (Or.inl (by omega)) (Or.inl (by omega))]; exact hlen i hi)
            hroot hdeg3 he_ne he_len ⟨hdisj.1, hdisj.2.1, by omega⟩
            (by dsimp only [jobCap] at hem_enc hV; omega)
            (by dsimp only [jobCap] at hem_enc hM; omega)
        have hnext_em : (List.range (root + 1)).flatMap rootJobsOf = em ++ rootJobsOf root := by
          dsimp only [em]; rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hnext_enc : encodeJobs ((List.range (root + 1)).flatMap rootJobsOf) = encodeJobs em ++ encodeJobs (rootJobsOf root) := by
          rw [hnext_em]; unfold encodeJobs; rw [List.flatMap_append]
        refine ⟨w, bw, hw8, hw9, xw, fun stN hmN hiN hoN h8N hothN => ?_⟩
        refine ⟨?_, ?_, ?_, ?_, h8N, by rw [hothN 9 (by decide), hw9],
          hiN.trans (iw.trans hist), hoN.trans (ow.trans host),
          fun r hr h5' h6' => by rw [hothN r (fun h => by subst h; omega), gw r hr h5' h6', hlow r hr h5' h6']⟩
        · rw [hmN, hnext_enc]
          exact (hsl.of_presWorkOut wpr (Or.inr hdisj.2.2) (Or.inl le_rfl)).append wsl
        · rw [hmN, hnext_enc, List.length_append]
          exact (hpr.mono le_rfl le_rfl le_rfl (by omega)).trans
            (wpr.mono le_rfl le_rfl (by omega) (by dsimp only [rootJobsOf, lenEdges]; omega))
        · rw [hothN rOutP (by decide), hw5, hnext_enc, List.length_append]; dsimp only [rootJobsOf, lenEdges]; omega
        · rw [hothN rNJob (by decide), hw6, hnext_em, List.length_append]; dsimp only [rootJobsOf, lenEdges]; omega)
  obtain ⟨hsl', hpr', h5', h6', _, _, hi', ho', hlow'⟩ := hinv'
  have hall_eq : (List.range numEdges).flatMap rootJobsOf = mJobs := by
    dsimp only [mJobs, dwMobiusJobs, enumConnectedSubsets, rootJobsOf]
    rw [hlenE_len, flatMap_flatMap_eq]
    rfl
  rw [hall_eq] at hsl' hpr' h5' h6'
  exact ⟨s', hb', hsl', hpr', h5', h6', hi', ho', hlow',
    hx'.mono (by simp only [RTerm.steps, dwMobiusAllSteps]; omega) le_rfl le_rfl⟩

/-! ## Section 9: Phase 6 — Payload Finalization, Full Program & `dwJobsStageFn_polyTimeComputable` -/

private def progFinishPayloadCopy : RAMProg 32 :=
  rSeq [
    rStore (.add (.reg rOutB) (.const 9)) (.reg rNJob),
    rStore (.add (.reg rOutB) (.const 10)) (.sub (.reg rOutP) (.add (.reg rOutB) (.const 11))),
    rAssign 8 (.add (.const 9) (.mul (.const 3) (.load (.const 7)))),
    rAssign 9 (.mul (.const 2) (.load (.const 8))),
    rFor 10 11 (.reg 9) (
      rStore (.add (.reg rOutP) (.reg 10)) (.load (.add (.reg 8) (.reg 10)))),
    rAssign rOutP (.add (.reg rOutP) (.reg 9))
  ]

private def progFinishPayloadRegs (k_cut : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign 19 (.reg rOutB),
    rAssign 20 (.sub (.reg rOutP) (.reg rOutB)),
    rAssign 18 (.reg rBIn),
    rMax 18 (.add (.mul (.const 3) (.reg rBIn)) (.const k_cut)),
    rMax 18 (.add (.reg 20) (.const 1))
  ]

private def progFinishPayload (k_cut : ℕ) : RAMProg 32 :=
  rSeq [progFinishPayloadCopy, progFinishPayloadRegs k_cut]

private lemma progFinishPayloadCopy_execV
    {bIn outBase numEdges numPts V M : ℕ} {xs : List ℕ} {jobs : List DWJob} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h0 : s.regs (uReg rBIn) = bIn)
    (h2 : s.regs (uReg rOk) = 1)
    (h4 : s.regs (uReg rOutB) = outBase)
    (h5 : s.regs (uReg rOutP) = outBase + 11 + (encodeJobs jobs).length)
    (h6 : s.regs (uReg rNJob) = jobs.length)
    (hxs_len : xs.length = 9 + 3 * numEdges + 2 * numPts)
    (hmem : SliceAt s.mem 0 xs) (hm7 : memRead s.mem 7 = numEdges) (hm8 : memRead s.mem 8 = numPts)
    (hhdr : SliceAt s.mem outBase [bIn, xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0,
      xs.getD 4 0, xs.getD 5 0, xs.getD 6 0, xs.getD 8 0])
    (hjobs : SliceAt s.mem (outBase + 11) (encodeJobs jobs))
    (hdisj : xs.length ≤ outBase)
    (hV : outBase + 11 + (encodeJobs jobs).length + 2 * numPts + 20 ≤ V)
    (hM : outBase + 11 + (encodeJobs jobs).length + 2 * numPts ≤ M) :
    let payload := packDWJobsPayload bIn (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0) (xs.getD 3 0)
      (xs.getD 4 0) (xs.getD 5 0) (xs.getD 6 0) numPts jobs (xs.drop (9 + 3 * numEdges))
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      SliceAt s'.mem outBase payload ∧
      s'.regs (uReg rBIn) = bIn ∧
      s'.regs (uReg rOk) = 1 ∧
      s'.regs (uReg rOutB) = outBase ∧
      s'.regs (uReg rOutP) = outBase + payload.length ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      ExecV progFinishPayloadCopy s s' (numPts * 32 + 70) V M := by
  intro payload
  set ptsFlat := xs.drop (9 + 3 * numEdges)
  have hpts_len : ptsFlat.length = 2 * numPts := by simp [ptsFlat, hxs_len]
  have hpay_len : payload.length = 11 + (encodeJobs jobs).length + 2 * numPts := by
    dsimp only [payload, packDWJobsPayload]
    rw [List.length_append, List.length_append, hpts_len]; simp
  obtain ⟨u1, bu1, mu1, iu1, ou1, ag1, xu1⟩ :=
    rStore_execV (addr := .add (.reg rOutB) (.const 9)) (val := .reg rNJob) hs
      (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, h4, max_le_iff]; and_intros <;> omega)
      (by simp [RTerm.maxVal]; exact hs.1 _) (by simp only [RTerm.eval, h4]; omega)
  simp only [RTerm.eval, h4, h6] at mu1
  have hu1_4 : u1.regs (uReg rOutB) = outBase := by rw [ag1 (uReg rOutB) (by decide), h4]
  have hu1_5 : u1.regs (uReg rOutP) = outBase + 11 + (encodeJobs jobs).length := by rw [ag1 (uReg rOutP) (by decide), h5]
  obtain ⟨u2, bu2, mu2, iu2, ou2, ag2, xu2⟩ :=
    rStore_execV (addr := .add (.reg rOutB) (.const 10))
      (val := .sub (.reg rOutP) (.add (.reg rOutB) (.const 11))) bu1
      (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu1_4, max_le_iff]; and_intros <;> omega)
      (by simp only [RTerm.maxVal, RTerm.eval, hu1_4, hu1_5, max_le_iff]; and_intros <;> omega)
      (by simp only [RTerm.eval, hu1_4]; omega)
  simp only [RTerm.eval, hu1_4, hu1_5] at mu2
  have hsub_len : outBase + 11 + (encodeJobs jobs).length - (outBase + 11) = (encodeJobs jobs).length := by omega
  rw [hsub_len] at mu2
  have hpr_s_u2 : MemPresOutside s.mem u2.mem (outBase + 9) (outBase + 11) := by
    rw [mu2, mu1]
    exact (MemPresOutside.memWrite_in (by omega) (by omega)).trans (MemPresOutside.memWrite_in (by omega) (by omega))
  have hu2_m7 : memRead u2.mem 7 = numEdges := by rw [hpr_s_u2 7 (Or.inl (by omega)), hm7]
  have hu2_m8 : memRead u2.mem 8 = numPts := by rw [hpr_s_u2 8 (Or.inl (by omega)), hm8]
  obtain ⟨u3, bu3, mu3, iu3, ou3, ru8, gu3, xu3⟩ :=
    rAssign_execV (dst := 8) (e := .add (.const 9) (.mul (.const 3) (.load (.const 7)))) bu2 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu2_m7, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, hu2_m7] at ru8
  obtain ⟨u4, bu4, mu4, iu4, ou4, ru9, gu4, xu4⟩ :=
    rAssign_execV (dst := 9) (e := .mul (.const 2) (.load (.const 8))) bu3 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, mu3, hu2_m8, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, mu3, hu2_m8] at ru9
  have hu4_m : u4.mem = u2.mem := mu4.trans mu3
  have hu4_8 : u4.regs (uReg 8) = 9 + 3 * numEdges := by rw [gu4 8 (by decide), ru8]
  have hu4_low : ∀ r : UReg, r.val < 8 → u4.regs (uReg r) = s.regs (uReg r) := fun r hr => by
    rw [gu4 r (fun h => by subst h; omega), gu3 r (fun h => by subst h; omega), ag2 (uReg r) r.isLt, ag1 (uReg r) r.isLt]
  set ptsDst := outBase + 11 + (encodeJobs jobs).length
  let inv : ℕ → RAMState 32 → Prop := fun j st =>
    SliceAt st.mem ptsDst (ptsFlat.take j) ∧
    MemPresOutside u2.mem st.mem ptsDst (ptsDst + 2 * numPts) ∧
    st.regs (uReg 8) = 9 + 3 * numEdges ∧ st.regs (uReg 9) = 2 * numPts ∧
    st.regs (uReg 10) = j ∧ st.regs (uReg 11) = 2 * numPts ∧
    st.inp = u4.inp ∧ st.out = u4.out ∧
    (∀ r : UReg, r.val < 8 → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨u5, bu5, hinv5, xu5⟩ :=
    rFor_execV (i := 10) (limReg := 11) (lim := .reg 9) (K := 12) (N := 2 * numPts)
      (by decide) bu4 (by omega) (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact bu4.1 _)
      (by simp [RTerm.eval, ru9]) (inv := inv)
      (fun s0 _ hm0 hi0 ho0 hlim0 hi_0 hoth0 =>
        ⟨by simp [SliceAt.nil], by rw [hm0, hu4_m]; exact MemPresOutside.refl _ _ _,
         by rw [hoth0 8 (by decide) (by decide), hu4_8], by rw [hoth0 9 (by decide) (by decide), ru9],
         hi_0, hlim0, hi0, ho0, fun r hr => by rw [hoth0 r (fun h => by subst h; omega) (fun h => by subst h; omega), hu4_low r hr]⟩)
      (fun j st hj hbd hinv => by
        obtain ⟨hsl, hpr, h8st, h9st, h10st, h11st, hist, host, hlow⟩ := hinv
        refine ⟨h10st, h11st, ?_⟩
        have hst5 : st.regs (uReg rOutP) = ptsDst := by rw [hlow rOutP (by decide), h5]
        have hread_p : memRead st.mem (9 + 3 * numEdges + j) = ptsFlat[j]'(by omega) := by
          rw [hpr _ (Or.inl (by omega)), hpr_s_u2 _ (Or.inl (by omega))]
          have h1 := hmem (9 + 3 * numEdges + j) (by omega)
          simpa [ptsFlat, List.getElem_drop] using h1
        obtain ⟨w, bw, mw, iw, ow, agw, xw⟩ :=
          rStore_execV (addr := .add (.reg rOutP) (.reg 10)) (val := .load (.add (.reg 8) (.reg 10))) hbd
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst5, h10st, max_le_iff]; and_intros <;> omega)
            (by simp only [RTerm.maxVal, RTerm.eval, h8st, h10st, max_le_iff]
                and_intros <;> first | exact hbd.memRead_le _ | omega)
            (by simp only [RTerm.eval, hst5, h10st]; omega)
        simp only [RTerm.eval, hst5, h10st, h8st, hread_p] at mw
        have hpr_one : MemPresOutside st.mem w.mem (ptsDst + j) (ptsDst + j + 1) := by
          rw [mw]; exact MemPresOutside.memWrite_in le_rfl (by omega)
        refine ⟨w, bw, by rw [agw (uReg 10) (by decide), h10st], by rw [agw (uReg 11) (by decide), h11st],
          xw.mono (by simp [RTerm.steps]) le_rfl le_rfl,
          fun stN hmN hiN hoN h10N hothN => ?_⟩
        refine ⟨?_, hpr.trans (by rw [hmN]; exact hpr_one.mono (by omega) (by omega)),
          by rw [hothN 8 (by decide), agw (uReg 8) (by decide), h8st],
          by rw [hothN 9 (by decide), agw (uReg 9) (by decide), h9st], h10N,
          by rw [hothN 11 (by decide), agw (uReg 11) (by decide), h11st],
          hiN.trans (iw.trans hist), hoN.trans (ow.trans host),
          fun r hr => by rw [hothN r (fun h => by subst h; omega), agw (uReg r) r.isLt, hlow r hr]⟩
        rw [hmN, List.take_succ_eq_append_getElem (by omega)]
        refine (hsl.of_presOutside hpr_one (Or.inl (by rw [List.length_take_of_le (by omega)]))).append ?_
        rw [List.length_take_of_le (by omega)]
        intro idx hidx
        have h0' : idx = 0 := by simp at hidx; omega
        subst h0'; simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [mw, memRead_memWrite_self])
  obtain ⟨hsl5, hpr5, _, h9_5, _, _, iu5, ou5, hlow5⟩ := hinv5
  rw [← hpts_len, List.take_length] at hsl5
  have hu5_5 : u5.regs (uReg rOutP) = ptsDst := by rw [hlow5 rOutP (by decide), h5]
  obtain ⟨u6, bu6, mu6, iu6, ou6, ru5_6, gu6, xu6⟩ :=
    rAssign_execV (dst := rOutP) (e := .add (.reg rOutP) (.reg 9)) bu5 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu5_5, h9_5, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, hu5_5, h9_5] at ru5_6
  refine ⟨u6, bu6, ?_,
    by rw [gu6 rBIn (by decide), hlow5 rBIn (by decide), h0],
    by rw [gu6 rOk (by decide), hlow5 rOk (by decide), h2],
    by rw [gu6 rOutB (by decide), hlow5 rOutB (by decide), h4],
    by rw [ru5_6]; omega,
    iu6.trans (iu5.trans (iu4.trans (iu3.trans (iu2.trans iu1)))),
    ou6.trans (ou5.trans (ou4.trans (ou3.trans (ou2.trans ou1)))),
    (xu1.seq (xu2.seq (xu3.seq (xu4.seq (xu5.seq xu6))))).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩
  rw [mu6]
  have hm8_xs : xs.getD 8 0 = numPts := by
    have := hmem.getD (by omega : 8 < xs.length); simp only [Nat.zero_add] at this; rw [← this, hm8]
  have h11 : SliceAt u5.mem outBase [bIn, xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0,
      xs.getD 4 0, xs.getD 5 0, xs.getD 6 0, numPts, jobs.length, (encodeJobs jobs).length] := by
    intro idx hidx
    have hlt11 : idx < 11 := by simpa using hidx
    by_cases hlt9 : idx < 9
    · rw [hpr5 _ (Or.inl (by omega)), hpr_s_u2 _ (Or.inl (by omega))]
      have hhd := hhdr idx (by simp; omega)
      have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact hhd | exact hhd.trans hm8_xs
    · have h910 : idx = 9 ∨ idx = 10 := by omega
      rcases h910 with rfl | rfl
      · rw [hpr5 _ (Or.inl (by omega)), mu2, memRead_memWrite_ne _ _ _ _ (by omega), mu1, memRead_memWrite_self]; rfl
      · rw [hpr5 _ (Or.inl (by omega)), mu2, memRead_memWrite_self]; rfl
  have hj' : SliceAt u5.mem (outBase + 11) (encodeJobs jobs) :=
    (hjobs.of_presOutside hpr_s_u2 (Or.inr le_rfl)).of_presOutside hpr5 (Or.inl le_rfl)
  dsimp only [payload, packDWJobsPayload]
  have h12 : SliceAt u5.mem outBase ([bIn, xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0,
      xs.getD 4 0, xs.getD 5 0, xs.getD 6 0, numPts, jobs.length, (encodeJobs jobs).length] ++ encodeJobs jobs) :=
    h11.append hj'
  refine h12.append ?_
  have hlen12 : ([bIn, xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0,
      xs.getD 4 0, xs.getD 5 0, xs.getD 6 0, numPts, jobs.length, (encodeJobs jobs).length] ++ encodeJobs jobs).length =
      11 + (encodeJobs jobs).length := by simp; omega
  rw [hlen12, show outBase + (11 + (encodeJobs jobs).length) = ptsDst by omega]
  exact hsl5

private lemma progFinishPayloadRegs_execV (k_cut : ℕ)
    {bIn outBase payLen V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h0 : s.regs (uReg rBIn) = bIn)
    (h2 : s.regs (uReg rOk) = 1)
    (h4 : s.regs (uReg rOutB) = outBase)
    (h5 : s.regs (uReg rOutP) = outBase + payLen)
    (hV : outBase + payLen + 3 * bIn + k_cut + 20 ≤ V) :
    let bOut := max bIn (max (3 * bIn + k_cut) (payLen + 1))
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rOk) = 1 ∧
      s'.regs (uReg 18) = bOut ∧
      s'.regs (uReg 19) = outBase ∧
      s'.regs (uReg 20) = payLen ∧
      ExecV (progFinishPayloadRegs k_cut) s s' 50 V M := by
  intro bOut
  obtain ⟨u7, bu7, mu7, iu7, ou7, ru19, gu7, xu7⟩ :=
    rAssign_execV (dst := 19) (e := .reg rOutB) hs (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hs.1 _)
  simp only [RTerm.eval, h4] at ru19
  have hu7_5 : u7.regs (uReg rOutP) = outBase + payLen := by rw [gu7 rOutP (by decide), h5]
  have hu7_4 : u7.regs (uReg rOutB) = outBase := by rw [gu7 rOutB (by decide), h4]
  obtain ⟨u8, bu8, mu8, iu8, ou8, ru20, gu8, xu8⟩ :=
    rAssign_execV (dst := 20) (e := .sub (.reg rOutP) (.reg rOutB)) bu7 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu7_5, hu7_4, max_le_iff]; and_intros <;> omega)
  have hu8_20 : u8.regs (uReg 20) = payLen := by rw [ru20]; simp only [RTerm.eval, hu7_5, hu7_4]; omega
  have hu8_0 : u8.regs (uReg rBIn) = bIn := by rw [gu8 rBIn (by decide), gu7 rBIn (by decide), h0]
  obtain ⟨u9, bu9, mu9, iu9, ou9, ru18_9, gu9, xu9⟩ :=
    rAssign_execV (dst := 18) (e := .reg rBIn) bu8 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact bu8.1 _)
  simp only [RTerm.eval, hu8_0] at ru18_9
  have hu9_0 : u9.regs (uReg rBIn) = bIn := by rw [gu9 rBIn (by decide), hu8_0]
  obtain ⟨u10, bu10, mu10, iu10, ou10, ru18_10, gu10, xu10⟩ :=
    rMax_execV (dst := 18) (e := .add (.mul (.const 3) (.reg rBIn)) (.const k_cut)) bu9 (by omega) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu9_0, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, hu9_0, ru18_9] at ru18_10
  have hu10_20 : u10.regs (uReg 20) = payLen := by rw [gu10 20 (by decide), gu9 20 (by decide), hu8_20]
  obtain ⟨u11, bu11, mu11, iu11, ou11, ru18_11, gu11, xu11⟩ :=
    rMax_execV (dst := 18) (e := .add (.reg 20) (.const 1)) bu10 (by omega) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu10_20, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, hu10_20, ru18_10] at ru18_11
  refine ⟨u11, bu11,
    mu11.trans (mu10.trans (mu9.trans (mu8.trans mu7))),
    iu11.trans (iu10.trans (iu9.trans (iu8.trans iu7))),
    ou11.trans (ou10.trans (ou9.trans (ou8.trans ou7))),
    by rw [gu11 rOk (by decide), gu10 rOk (by decide), gu9 rOk (by decide), gu8 rOk (by decide), gu7 rOk (by decide), h2],
    by rw [ru18_11, max_assoc],
    by rw [gu11 19 (by decide), gu10 19 (by decide), gu9 19 (by decide), gu8 19 (by decide), ru19],
    by rw [gu11 20 (by decide), hu10_20],
    (xu7.seq (xu8.seq (xu9.seq (xu10.seq xu11)))).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩

private lemma progFinishPayload_execV (k_cut : ℕ)
    {bIn outBase numEdges numPts V M : ℕ} {xs : List ℕ} {jobs : List DWJob} {s : RAMState 32}
    (hs : ValBounded s V M)
    (h0 : s.regs (uReg rBIn) = bIn)
    (h2 : s.regs (uReg rOk) = 1)
    (h4 : s.regs (uReg rOutB) = outBase)
    (h5 : s.regs (uReg rOutP) = outBase + 11 + (encodeJobs jobs).length)
    (h6 : s.regs (uReg rNJob) = jobs.length)
    (hxs_len : xs.length = 9 + 3 * numEdges + 2 * numPts)
    (hmem : SliceAt s.mem 0 xs) (hm7 : memRead s.mem 7 = numEdges) (hm8 : memRead s.mem 8 = numPts)
    (hhdr : SliceAt s.mem outBase [bIn, xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0,
      xs.getD 4 0, xs.getD 5 0, xs.getD 6 0, xs.getD 8 0])
    (hjobs : SliceAt s.mem (outBase + 11) (encodeJobs jobs))
    (hdisj : xs.length ≤ outBase)
    (hV : outBase + 11 + (encodeJobs jobs).length + 2 * numPts + 3 * bIn + k_cut + 20 ≤ V)
    (hM : outBase + 11 + (encodeJobs jobs).length + 2 * numPts ≤ M) :
    let payload := packDWJobsPayload bIn (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0) (xs.getD 3 0)
      (xs.getD 4 0) (xs.getD 5 0) (xs.getD 6 0) numPts jobs (xs.drop (9 + 3 * numEdges))
    let bOut := max bIn (max (3 * bIn + k_cut) (payload.length + 1))
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      SliceAt s'.mem outBase payload ∧
      s'.regs (uReg rOk) = 1 ∧
      s'.regs (uReg 18) = bOut ∧
      s'.regs (uReg 19) = outBase ∧
      s'.regs (uReg 20) = payload.length ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      ExecV (progFinishPayload k_cut) s s' (numPts * 32 + 120) V M := by
  intro payload bOut
  have hpay_len : payload.length = 11 + (encodeJobs jobs).length + 2 * numPts := by
    dsimp only [payload, packDWJobsPayload]; rw [List.length_append, List.length_append]; simp [hxs_len]
  obtain ⟨s1, hb1, hsl1, h0_1, h2_1, h4_1, h5_1, hi1, ho1, hx1⟩ :=
    progFinishPayloadCopy_execV hs h0 h2 h4 h5 h6 hxs_len hmem hm7 hm8 hhdr hjobs hdisj (by omega) hM
  obtain ⟨s2, hb2, hm2, hi2, ho2, h2_2, h18_2, h19_2, h20_2, hx2⟩ :=
    progFinishPayloadRegs_execV k_cut hb1 h0_1 h2_1 h4_1 h5_1 (by dsimp only [payload] at hpay_len; omega)
  exact ⟨s2, hb2, by rw [hm2]; exact hsl1, h2_2, h18_2, h19_2, h20_2,
    hi2.trans hi1, ho2.trans ho1, (hx1.seq hx2).mono (by omega) le_rfl le_rfl⟩

/-! ### Validation & Emission Composite Phases -/

private abbrev dwJobsValidProp (c_t_g c_t0_g bIn : ℕ) (xs : List ℕ) : Prop :=
  headerOkProp c_t_g c_t0_g bIn xs ∧
  let N := xs.getD 6 0
  let numEdges := xs.getD 7 0
  let numPts := xs.getD 8 0
  let edges := decodedEdges xs numEdges
  (edges.all fun e => decide (e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)) = true ∧
  ((List.range N).all fun v => decide (centerDeg edges v ≤ 3)) = true ∧
  ((List.range (2 * numPts)).all fun j => decide (xs.getD (9 + 3 * numEdges + j) 0 ≤ 2 * bIn + 1)) = true

private lemma dwJobsStageRaw_of_valid {c_t_g c_t0_g k_cut bIn : ℕ} {xs : List ℕ}
    (hv : dwJobsValidProp c_t_g c_t0_g bIn xs) :
    let nS := xs.getD 0 0; let q := xs.getD 1 0; let t := xs.getD 2 0; let h := xs.getD 3 0
    let aZ := xs.getD 4 0; let bZ := xs.getD 5 0; let N := xs.getD 6 0
    let numEdges := xs.getD 7 0; let numPts := xs.getD 8 0
    let jobs := dwAllJobs N (8 * t + 2) h k_cut (decodedEdges xs numEdges)
    let payload := packDWJobsPayload bIn nS q t h aZ bZ N numPts jobs (xs.drop (9 + 3 * numEdges))
    let bOut := max bIn (max (3 * bIn + k_cut) (payload.length + 1))
    dwJobsStageRaw c_t_g c_t0_g k_cut bIn xs = some (bOut, payload) := by
  rcases hv with ⟨⟨h9, hcond⟩, hE, hD, hP⟩
  unfold dwJobsStageRaw
  rw [ite_eq_left_iff.mpr (fun hc => absurd h9 hc)]
  dsimp only
  dsimp only at hcond
  rw [ite_eq_left_iff.mpr (fun hc => absurd hcond hc)]
  change (if (((decodedEdges xs (xs.getD 7 0)).all fun e =>
        decide (e.1 < xs.getD 6 0 ∧ e.2.1 < xs.getD 6 0 ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)) &&
      ((List.range (xs.getD 6 0)).all fun v => decide (centerDeg (decodedEdges xs (xs.getD 7 0)) v ≤ 3)) &&
      ((List.range (2 * xs.getD 8 0)).all fun j =>
        decide (xs.getD (9 + 3 * xs.getD 7 0 + j) 0 ≤ 2 * bIn + 1))) = true then _ else none) = _
  rw [hE, hD, hP]; rfl

private lemma dwJobsStageRaw_of_not_valid {c_t_g c_t0_g k_cut bIn : ℕ} {xs : List ℕ}
    (hnv : ¬ dwJobsValidProp c_t_g c_t0_g bIn xs) :
    dwJobsStageRaw c_t_g c_t0_g k_cut bIn xs = none := by
  unfold dwJobsStageRaw
  by_cases h9 : 9 ≤ xs.length
  · rw [ite_eq_left_iff.mpr (fun hc => absurd h9 hc)]; dsimp only
    by_cases hcond : xs.length = 9 + 3 * xs.getD 7 0 + 2 * xs.getD 8 0 ∧
        1 ≤ xs.getD 0 0 ∧ 1 ≤ xs.getD 1 0 ∧ 12 ≤ xs.getD 2 0 ∧ 3 * xs.getD 3 0 ≤ xs.getD 2 0 ∧
        xs.getD 6 0 = xs.getD 0 0 * tileSize (xs.getD 1 0) ∧
        xs.getD 6 0 ≤ bIn ∧ xs.getD 7 0 ≤ 3 * xs.getD 6 0 ∧ xs.getD 8 0 ≤ bIn ∧
        xs.getD 4 0 ≤ bIn ∧ xs.getD 5 0 ≤ bIn ∧ xs.getD 2 0 ≤ dwGuardT c_t_g c_t0_g bIn
    · rw [ite_eq_left_iff.mpr (fun hc => absurd hcond hc)]
      change (if (((decodedEdges xs (xs.getD 7 0)).all fun e =>
            decide (e.1 < xs.getD 6 0 ∧ e.2.1 < xs.getD 6 0 ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)) &&
          ((List.range (xs.getD 6 0)).all fun v => decide (centerDeg (decodedEdges xs (xs.getD 7 0)) v ≤ 3)) &&
          ((List.range (2 * xs.getD 8 0)).all fun j =>
            decide (xs.getD (9 + 3 * xs.getD 7 0 + j) 0 ≤ 2 * bIn + 1))) = true then _ else none) = none
      have hfalse : ¬ (((decodedEdges xs (xs.getD 7 0)).all fun e =>
            decide (e.1 < xs.getD 6 0 ∧ e.2.1 < xs.getD 6 0 ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)) &&
          ((List.range (xs.getD 6 0)).all fun v => decide (centerDeg (decodedEdges xs (xs.getD 7 0)) v ≤ 3)) &&
          ((List.range (2 * xs.getD 8 0)).all fun j =>
            decide (xs.getD (9 + 3 * xs.getD 7 0 + j) 0 ≤ 2 * bIn + 1))) = true := by
        intro htrue
        rw [Bool.and_eq_true, Bool.and_eq_true] at htrue
        exact hnv ⟨⟨h9, hcond⟩, htrue.1.1, htrue.1.2, htrue.2⟩
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc hfalse)]
    · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hcond)]
  · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h9)]

private def progValidateAll (c_t_g c_t0_g k_cut : ℕ) : RAMProg 32 :=
  rSeq [
    progValidateHeader c_t_g c_t0_g,
    rIfNz (.reg rOk) (rSeq [
      progSetupBases k_cut,
      progCheckEdges,
      rIfNz (.reg rOk) (rSeq [
        progZeroDegs,
        progAccumDegs,
        progCheckDegs,
        rIfNz (.reg rOk) progCheckPts .skip
      ]) .skip
    ]) .skip
  ]

private lemma progValidateAll_execV (c_t_g c_t0_g k_cut : ℕ)
    {L bIn V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (hb_L : bIn ≤ L) (hxs_L : xs.length ≤ L)
    (hr0 : s.regs (uReg rBIn) = bIn) (hr1 : s.regs (uReg rXsL) = xs.length) (hr2 : s.regs (uReg rOk) = 1)
    (hmem : SliceAt s.mem 0 xs)
    (hV_lo : 10 * L + dwWorkSz k_cut + dwGuardT c_t_g c_t0_g bIn + 60 ≤ V)
    (hV_prod : 9 ≤ xs.length →
      let nS := xs.getD 0 0; let q := xs.getD 1 0; let h := xs.getD 3 0
      let N := xs.getD 6 0; let numEdges := xs.getD 7 0; let numPts := xs.getD 8 0
      9 + 3 * numEdges + 2 * numPts ≤ V ∧ 3 * h ≤ V ∧ 12 * q ≤ V ∧ nS * (12 * q - 11) ≤ V ∧ 3 * N ≤ V)
    (hM : 2 * L + 10 ≤ M) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rOk) = (if dwJobsValidProp c_t_g c_t0_g bIn xs then 1 else 0) ∧
      (dwJobsValidProp c_t_g c_t0_g bIn xs →
        let N := xs.getD 6 0; let numEdges := xs.getD 7 0
        s'.regs (uReg rBIn) = bIn ∧ s'.regs (uReg rXsL) = xs.length ∧
        s'.regs (uReg rBLen) = xs.length + N ∧
        s'.regs (uReg rWork) = xs.length + N + numEdges ∧
        s'.regs (uReg rOutB) = xs.length + N + numEdges + dwWorkSz k_cut ∧
        SliceAt s'.mem 0 xs ∧
        (∀ v < N, memRead s'.mem (xs.length + v) = centerDeg (decodedEdges xs numEdges) v)) ∧
      ExecV (progValidateAll c_t_g c_t0_g k_cut) s s' (400 * L + 400) V M := by
  have hlog_L : Nat.log2 (bIn + 2) ≤ L + 2 := (nat_log2_le_self (bIn + 2)).trans (by omega)
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr0_1, hr1_1, hr2_1, hx1⟩ :=
    progValidateHeader_execV c_t_g c_t0_g hs hr0 hr1 hr2 hmem (by omega) hV_prod
  let PValid : RAMState 32 → Prop := fun z =>
    z.inp = s.inp ∧ z.out = s.out ∧
    z.regs (uReg rOk) = (if dwJobsValidProp c_t_g c_t0_g bIn xs then 1 else 0) ∧
    (dwJobsValidProp c_t_g c_t0_g bIn xs →
      let N := xs.getD 6 0; let numEdges := xs.getD 7 0
      z.regs (uReg rBIn) = bIn ∧ z.regs (uReg rXsL) = xs.length ∧
      z.regs (uReg rBLen) = xs.length + N ∧
      z.regs (uReg rWork) = xs.length + N + numEdges ∧
      z.regs (uReg rOutB) = xs.length + N + numEdges + dwWorkSz k_cut ∧
      SliceAt z.mem 0 xs ∧
      (∀ v < N, memRead z.mem (xs.length + v) = centerDeg (decodedEdges xs numEdges) v))
  obtain ⟨s2, hb2, hP2, hx2⟩ :=
    rIfNz_execV (cond := .reg rOk) (K := 350 * L + 160) hb1 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hb1.1 _)
      (P := PValid)
      (fun hnz1 t0 bt0 mt0 it0 ot0 agt0 => by
        have hhd : headerOkProp c_t_g c_t0_g bIn xs := by
          by_contra hnh; rw [ite_eq_right hnh] at hr2_1; simp [RTerm.eval, hr2_1] at hnz1
        rw [ite_eq_left hhd] at hr2_1
        rcases hhd with ⟨h9, hlen_xs, hnS, hq, ht12, hh, hN_eq, hN_b, hE_3N, hP_b, haZ_b, hbZ_b, ht_g⟩
        set N := xs.getD 6 0; set numEdges := xs.getD 7 0; set numPts := xs.getD 8 0
        have hmem0 : SliceAt t0.mem 0 xs := by rw [mt0, hm1]; exact hmem
        have hm6 : memRead t0.mem 6 = N := by simpa only [Nat.zero_add] using hmem0.getD (by omega : 6 < xs.length)
        have hm7 : memRead t0.mem 7 = numEdges := by simpa only [Nat.zero_add] using hmem0.getD (by omega : 7 < xs.length)
        have hm8 : memRead t0.mem 8 = numPts := by simpa only [Nat.zero_add] using hmem0.getD (by omega : 8 < xs.length)
        obtain ⟨u1, bu1, mu1, iu1, ou1, hu1_7, hu1_3, hu1_4, gu1, xu1⟩ :=
          progSetupBases_execV k_cut bt0 (by rw [agt0 (uReg rXsL) (by decide), hr1_1]) hm6 hm7 (by omega)
        have hu1_0 : u1.regs (uReg rBIn) = bIn := by rw [gu1 rBIn (by decide) (by decide) (by decide), agt0 (uReg rBIn) (by decide), hr0_1]
        have hu1_1 : u1.regs (uReg rXsL) = xs.length := by rw [gu1 rXsL (by decide) (by decide) (by decide), agt0 (uReg rXsL) (by decide), hr1_1]
        have hu1_2 : u1.regs (uReg rOk) = 1 := by rw [gu1 rOk (by decide) (by decide) (by decide), agt0 (uReg rOk) (by decide), hr2_1]
        obtain ⟨u2, bu2, mu2, iu2, ou2, hu2_2, gu2, xu2⟩ :=
          progCheckEdges_execV (N := N) (numEdges := numEdges) (xs := xs) bu1 hu1_2 (by omega)
            (by rw [mu1]; exact hmem0) (by rw [mu1, hm6]) (by rw [mu1, hm7]) (by omega)
        have hu2_m : u2.mem = t0.mem := mu2.trans mu1
        obtain ⟨u3, bu3, hP3, xu3⟩ :=
          rIfNz_execV (cond := .reg rOk) (K := 250 * L + 100) bu2 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact bu2.1 _)
            (P := PValid)
            (fun hnz2 w0 bw0 mw0 iw0 ow0 agw0 => by
              have hokE : ((decodedEdges xs numEdges).all fun e => decide (e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)) = true := by
                by_contra hne; rw [ite_eq_right hne] at hu2_2; simp [RTerm.eval, hu2_2] at hnz2
              rw [ite_eq_left hokE] at hu2_2
              have he_ok : ∀ e ∈ decodedEdges xs numEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 := fun e he => by
                have := (List.all_eq_true.mp hokE) e he; simp only [decide_eq_true_eq] at this; exact ⟨this.1, this.2.1, this.2.2.1⟩
              have hw0_m : w0.mem = t0.mem := mw0.trans hu2_m
              have hw0_low : ∀ r : UReg, r.val < 8 → w0.regs (uReg r) = u1.regs (uReg r) := fun r hr => by
                rw [agw0 (uReg r) r.isLt]
                by_cases hr2' : r = rOk
                · subst hr2'; rw [hu2_2, hu1_2]
                · exact gu2 r hr hr2'
              obtain ⟨v1, bv1, vpr1, vzero1, iv1, ov1, gv1, xv1⟩ :=
                progZeroDegs_execV bw0 (by rw [hw0_low rXsL (by decide), hu1_1]) (by rw [hw0_m, hm6]) (by omega) (by omega) (by omega)
              obtain ⟨v2, bv2, vpr2, vdeg2, iv2, ov2, gv2, xv2⟩ :=
                progAccumDegs_execV bv1 (by rw [gv1 rXsL (by decide), hw0_low rXsL (by decide), hu1_1])
                  (by omega) rfl (by rw [← hw0_m] at hmem0; exact hmem0.of_presOutside vpr1 (Or.inl (by omega)))
                  (by rw [vpr1 7 (Or.inl (by omega)), hw0_m, hm7]) vzero1 he_ok (by omega) (by omega)
              obtain ⟨v3, bv3, mv3, iv3, ov3, hv3_2, gv3, xv3⟩ :=
                progCheckDegs_execV bv2
                  (by rw [gv2 rXsL (by decide), gv1 rXsL (by decide), hw0_low rXsL (by decide), hu1_1])
                  (by rw [gv2 rOk (by decide), gv1 rOk (by decide), hw0_low rOk (by decide), hu1_2])
                  (by rw [vpr2 6 (Or.inl (by omega)), vpr1 6 (Or.inl (by omega)), hw0_m, hm6]) vdeg2 (by omega)
              have hv3_mem : SliceAt v3.mem 0 xs := by
                rw [mv3]
                have hmem_w0 : SliceAt w0.mem 0 xs := by rw [hw0_m]; exact hmem0
                exact (hmem_w0.of_presOutside vpr1 (Or.inl (by omega))).of_presOutside vpr2 (Or.inl (by omega))
              have hv3_low : ∀ r : UReg, r.val < 8 → r ≠ rOk → v3.regs (uReg r) = u1.regs (uReg r) := fun r hr hne => by
                rw [gv3 r hr hne, gv2 r hr, gv1 r hr, hw0_low r hr]
              obtain ⟨v4, bv4, hP4, xv4⟩ :=
                rIfNz_execV (cond := .reg rOk) (K := 30 * L + 30) bv3 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact bv3.1 _)
                  (P := PValid)
                  (fun hnz3 z0 bz0 mz0 iz0 oz0 agz0 => by
                    have hokD : ((List.range N).all fun v => decide (centerDeg (decodedEdges xs numEdges) v ≤ 3)) = true := by
                      by_contra hnd; rw [ite_eq_right hnd] at hv3_2; simp [RTerm.eval, hv3_2] at hnz3
                    rw [ite_eq_left hokD] at hv3_2
                    obtain ⟨z1, bz1, mz1, iz1, oz1, hz1_2, gz1, xz1⟩ :=
                      progCheckPts_execV bz0
                        (by rw [agz0 (uReg rBIn) (by decide), hv3_low rBIn (by decide) (by decide), hu1_0])
                        (by rw [agz0 (uReg rOk) (by decide), hv3_2]) hlen_xs
                        (by rw [mz0]; exact hv3_mem)
                        (by rw [mz0, mv3, vpr2 7 (Or.inl (by omega)), vpr1 7 (Or.inl (by omega)), hw0_m, hm7])
                        (by rw [mz0, mv3, vpr2 8 (Or.inl (by omega)), vpr1 8 (Or.inl (by omega)), hw0_m, hm8])
                        (by omega)
                    have hiff : dwJobsValidProp c_t_g c_t0_g bIn xs ↔
                        ((List.range (2 * numPts)).all fun j => decide (xs.getD (9 + 3 * numEdges + j) 0 ≤ 2 * bIn + 1)) = true :=
                      ⟨fun hv => hv.2.2.2, fun hp => ⟨⟨h9, hlen_xs, hnS, hq, ht12, hh, hN_eq, hN_b, hE_3N, hP_b, haZ_b, hbZ_b, ht_g⟩, hokE, hokD, hp⟩⟩
                    refine ⟨z1, bz1, ⟨iz1.trans (iz0.trans (iv3.trans (iv2.trans (iv1.trans (iw0.trans (iu2.trans (iu1.trans (it0.trans hi1)))))))),
                      oz1.trans (oz0.trans (ov3.trans (ov2.trans (ov1.trans (ow0.trans (ou2.trans (ou1.trans (ot0.trans ho1)))))))),
                      by rw [hz1_2]; simp only [hiff],
                      fun _ => ⟨by rw [gz1 rBIn (by decide) (by decide), agz0 (uReg rBIn) (by decide), hv3_low rBIn (by decide) (by decide), hu1_0],
                        by rw [gz1 rXsL (by decide) (by decide), agz0 (uReg rXsL) (by decide), hv3_low rXsL (by decide) (by decide), hu1_1],
                        by rw [gz1 rBLen (by decide) (by decide), agz0 (uReg rBLen) (by decide), hv3_low rBLen (by decide) (by decide), hu1_7],
                        by rw [gz1 rWork (by decide) (by decide), agz0 (uReg rWork) (by decide), hv3_low rWork (by decide) (by decide), hu1_3],
                        by rw [gz1 rOutB (by decide) (by decide), agz0 (uReg rOutB) (by decide), hv3_low rOutB (by decide) (by decide), hu1_4],
                        by rw [mz1, mz0]; exact hv3_mem,
                        fun v hv => by rw [mz1, mz0, mv3]; exact vdeg2 v hv⟩⟩,
                      xz1.mono (by omega) le_rfl le_rfl⟩)
                  (fun hz3 z0 bz0 mz0 iz0 oz0 agz0 => by
                    have hnd : ¬ ((List.range N).all fun v => decide (centerDeg (decodedEdges xs numEdges) v ≤ 3)) = true := by
                      intro h'; rw [ite_eq_left h'] at hv3_2; simp [RTerm.eval, hv3_2] at hz3
                    have hnv : ¬ dwJobsValidProp c_t_g c_t0_g bIn xs := fun hv => hnd hv.2.2.1
                    rw [ite_eq_right hnd] at hv3_2
                    exact ⟨z0, bz0, ⟨iz0.trans (iv3.trans (iv2.trans (iv1.trans (iw0.trans (iu2.trans (iu1.trans (it0.trans hi1))))))),
                      oz0.trans (ov3.trans (ov2.trans (ov1.trans (ow0.trans (ou2.trans (ou1.trans (ot0.trans ho1))))))),
                      by rw [agz0 (uReg rOk) (by decide), hv3_2, ite_eq_right hnv], fun hv => absurd hv hnv⟩,
                      (ExecV.skip bz0).mono (by omega) le_rfl le_rfl⟩)
              exact ⟨v4, bv4, hP4, (xv1.seq (xv2.seq (xv3.seq xv4))).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩)
            (fun hz2 w0 bw0 mw0 iw0 ow0 agw0 => by
              have hne : ¬ ((decodedEdges xs numEdges).all fun e => decide (e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)) = true := by
                intro h'; rw [ite_eq_left h'] at hu2_2; simp [RTerm.eval, hu2_2] at hz2
              have hnv : ¬ dwJobsValidProp c_t_g c_t0_g bIn xs := fun hv => hne hv.2.1
              rw [ite_eq_right hne] at hu2_2
              exact ⟨w0, bw0, ⟨iw0.trans (iu2.trans (iu1.trans (it0.trans hi1))),
                ow0.trans (ou2.trans (ou1.trans (ot0.trans ho1))),
                by rw [agw0 (uReg rOk) (by decide), hu2_2, ite_eq_right hnv], fun hv => absurd hv hnv⟩,
                (ExecV.skip bw0).mono (by omega) le_rfl le_rfl⟩)
        exact ⟨u3, bu3, hP3, (xu1.seq (xu2.seq xu3)).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩)
      (fun hz1 t0 bt0 mt0 it0 ot0 agt0 => by
        have hnh : ¬ headerOkProp c_t_g c_t0_g bIn xs := by
          intro h'; rw [ite_eq_left h'] at hr2_1; simp [RTerm.eval, hr2_1] at hz1
        have hnv : ¬ dwJobsValidProp c_t_g c_t0_g bIn xs := fun hv => hnh hv.1
        rw [ite_eq_right hnh] at hr2_1
        exact ⟨t0, bt0, ⟨it0.trans hi1, ot0.trans ho1,
          by rw [agt0 (uReg rOk) (by decide), hr2_1, ite_eq_right hnv], fun hv => absurd hv hnv⟩,
          (ExecV.skip bt0).mono (by omega) le_rfl le_rfl⟩)
  obtain ⟨hi2, ho2, hok2, hvalid2⟩ := hP2
  exact ⟨s2, hb2, hi2, ho2, hok2, hvalid2, (hx1.seq hx2).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

private def progEmitAllA : RAMProg 32 :=
  rSeq [progBuildLenAndCnt, progWriteInitHeader, progEmitPairJobs]

private def progEmitStarMobius (k_cut : ℕ) : RAMProg 32 :=
  rSeq [progEmitStarJobs k_cut, progEmitMobiusAll k_cut]

private def progEmitAllB (k_cut : ℕ) : RAMProg 32 :=
  rSeq [progEmitStarMobius k_cut, progFinishPayload k_cut]

private def progEmitAll (k_cut : ℕ) : RAMProg 32 :=
  rSeq [progEmitAllA, progEmitAllB k_cut]

private def dwJobCap (k_cut : ℕ) : ℕ := 4 + 4 * max 5 (3 * (k_cut + 1))
private def dwSubPow (k_cut : ℕ) : ℕ := (k_cut + 1) * dwCLay k_cut * 2 ^ k_cut

private noncomputable def dwMemPoly (k_cut : ℕ) : Polynomial ℕ :=
  Polynomial.C (30 + 3 * dwJobCap k_cut * dwSubPow k_cut) * Polynomial.X +
  Polynomial.C (dwWorkSz k_cut + 15 * dwJobCap k_cut * dwSubPow k_cut + 600)

private noncomputable def dwValPoly (c_t_g c_t0_g k_cut : ℕ) : Polynomial ℕ :=
  Polynomial.C 4 * dwMemPoly k_cut +
  Polynomial.C (10 * c_t_g + 10) * Polynomial.X +
  Polynomial.C (30 * c_t_g + 10 * c_t0_g + 2 * k_cut + 1000)

private noncomputable def dwValBound (c_t_g c_t0_g k_cut L : ℕ) : ℕ :=
  2 ^ (L + 6) + (dwValPoly c_t_g c_t0_g k_cut).eval L

private noncomputable def dwBitsPoly (c_t_g c_t0_g k_cut : ℕ) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C 12 + dwValPoly c_t_g c_t0_g k_cut

private lemma dwOneMobiusSteps_le_lin (k_cut n : ℕ) :
    dwOneMobiusSteps k_cut n ≤ dwOneMobiusSteps k_cut 1 * (n + 1) := by
  unfold dwOneMobiusSteps; nlinarith

private lemma dwEmitLayerSteps_le_lin (k_cut n : ℕ) :
    dwEmitLayerSteps k_cut n ≤ dwEmitLayerSteps k_cut 1 * (n + 1) := by
  unfold dwEmitLayerSteps
  set C := dwCLay k_cut
  set P := 2 ^ k_cut
  set A := dwOneMobiusSteps k_cut n
  set A1 := dwOneMobiusSteps k_cut 1
  set B := dwBuildVertsSteps k_cut
  have h1 : A ≤ A1 * (n + 1) := dwOneMobiusSteps_le_lin k_cut n
  have h2 : C * P * A ≤ C * P * (A1 * (n + 1)) := Nat.mul_le_mul_left (C * P) h1
  have hL : C * (P * (A + 4) + B + 20) + 15 = C * P * A + (C * (P * 4 + B + 20) + 15) := by ring
  have hR : (C * (P * (A1 + 4) + B + 20) + 15) * (n + 1) =
      C * P * (A1 * (n + 1)) + (C * (P * 4 + B + 20) + 15) * (n + 1) := by ring
  rw [hL, hR]
  exact Nat.add_le_add h2 (Nat.le_mul_of_pos_right _ (by omega))

private lemma dwExpandEdgeLoopSteps_le_lin (k_cut n : ℕ) :
    dwExpandEdgeLoopSteps k_cut n ≤ dwExpandEdgeLoopSteps k_cut 1 * (n + 1) := by
  unfold dwExpandEdgeLoopSteps; nlinarith

private lemma dwExpandSubsetLoopSteps_le_lin (k_cut n : ℕ) :
    dwExpandSubsetLoopSteps k_cut n ≤ dwExpandSubsetLoopSteps k_cut 1 * (n + 1) := by
  unfold dwExpandSubsetLoopSteps
  have h1 := dwExpandEdgeLoopSteps_le_lin k_cut n
  nlinarith

private lemma dwExpandLayerSteps_le_lin (k_cut n : ℕ) :
    dwExpandLayerSteps k_cut n ≤ dwExpandLayerSteps k_cut 1 * (n + 1) := by
  unfold dwExpandLayerSteps
  have h1 := dwExpandSubsetLoopSteps_le_lin k_cut n
  nlinarith

private lemma dwMobiusLayerSteps_le_lin (k_cut n : ℕ) :
    dwMobiusLayerSteps k_cut n ≤ dwMobiusLayerSteps k_cut 1 * (n + 1) := by
  unfold dwMobiusLayerSteps
  have h1 := dwEmitLayerSteps_le_lin k_cut n
  have h2 := dwExpandLayerSteps_le_lin k_cut n
  nlinarith

private lemma dwMobiusRootSteps_le_lin (k_cut n : ℕ) :
    dwMobiusRootSteps k_cut n ≤ dwMobiusRootSteps k_cut 1 * (n + 1) := by
  unfold dwMobiusRootSteps
  have h1 := dwMobiusLayerSteps_le_lin k_cut n
  nlinarith

private lemma dwMobiusAllSteps_le_quad (k_cut n : ℕ) :
    dwMobiusAllSteps k_cut n ≤ (dwMobiusRootSteps k_cut 1 + 20) * (n ^ 2 + n + 1) := by
  unfold dwMobiusAllSteps
  have h1 := dwMobiusRootSteps_le_lin k_cut n
  nlinarith

private noncomputable def dwStepsPoly (c_t_g c_t0_g k_cut : ℕ) : Polynomial ℕ :=
  Polynomial.C (dwMobiusRootSteps k_cut 1 + 300) * Polynomial.X ^ 2 +
  Polynomial.C (dwMobiusRootSteps k_cut 1 + 1000 + 3 * dwJobCap k_cut * dwSubPow k_cut + 20 * c_t_g) * Polynomial.X +
  Polynomial.C (dwMobiusRootSteps k_cut 1 + dwWorkSz k_cut + 15 * dwJobCap k_cut * dwSubPow k_cut + 20 * c_t0_g + 4000)

private lemma dwMemPoly_eval_eq (k_cut L : ℕ) :
    (dwMemPoly k_cut).eval L =
      30 * L + 3 * (dwJobCap k_cut * dwSubPow k_cut * L) + dwWorkSz k_cut + 15 * (dwJobCap k_cut * dwSubPow k_cut) + 600 := by
  have h1 : (dwMemPoly k_cut).eval L =
      (30 + 3 * dwJobCap k_cut * dwSubPow k_cut) * L + (dwWorkSz k_cut + 15 * dwJobCap k_cut * dwSubPow k_cut + 600) := by
    simp only [dwMemPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [h1]; ring

private lemma dwValBound_ge_lin (c_t_g c_t0_g k_cut L : ℕ) :
    4 * (dwMemPoly k_cut).eval L + 10 * (c_t_g * L) + 10 * L + 30 * c_t_g + 10 * c_t0_g + 2 * k_cut + 1000 ≤
      dwValBound c_t_g c_t0_g k_cut L := by
  have h1 : 4 * (dwMemPoly k_cut).eval L + (10 * c_t_g + 10) * L + (30 * c_t_g + 10 * c_t0_g + 2 * k_cut + 1000) ≤
      dwValBound c_t_g c_t0_g k_cut L := by
    dsimp only [dwValBound, dwValPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact Nat.le_add_left _ _
  have h2 : (10 * c_t_g + 10) * L = 10 * (c_t_g * L) + 10 * L := by ring
  rw [h2] at h1
  simpa only [Nat.add_assoc] using h1

private lemma dwStepsPoly_eval_eq (c_t_g c_t0_g k_cut L : ℕ) :
    (dwStepsPoly c_t_g c_t0_g k_cut).eval L =
      (dwMobiusRootSteps k_cut 1 + 300) * L ^ 2 +
      (dwMobiusRootSteps k_cut 1 + 1000) * L + 3 * (dwJobCap k_cut * dwSubPow k_cut * L) + 20 * (c_t_g * L) +
      dwMobiusRootSteps k_cut 1 + dwWorkSz k_cut + 15 * (dwJobCap k_cut * dwSubPow k_cut) + 20 * c_t0_g + 4000 := by
  have h1 : (dwStepsPoly c_t_g c_t0_g k_cut).eval L =
      (dwMobiusRootSteps k_cut 1 + 300) * L ^ 2 +
      (dwMobiusRootSteps k_cut 1 + 1000 + 3 * dwJobCap k_cut * dwSubPow k_cut + 20 * c_t_g) * L +
      (dwMobiusRootSteps k_cut 1 + dwWorkSz k_cut + 15 * dwJobCap k_cut * dwSubPow k_cut + 20 * c_t0_g + 4000) := by
    simp only [dwStepsPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  rw [h1]; ring

private lemma dwStepsPoly_ge_body (c_t_g c_t0_g k_cut L : ℕ) :
    400 * L + 400 + (1 + ((dwMobiusRootSteps k_cut 1 + 250) * L ^ 2 +
      (dwMobiusRootSteps k_cut 1 + 350) * L + dwMobiusRootSteps k_cut 1 + 3200) + 1) ≤
      (dwStepsPoly c_t_g c_t0_g k_cut).eval L := by
  rw [dwStepsPoly_eval_eq]
  have hsq : (dwMobiusRootSteps k_cut 1 + 250) * L ^ 2 ≤ (dwMobiusRootSteps k_cut 1 + 300) * L ^ 2 :=
    Nat.mul_le_mul_right _ (by omega)
  have hlin1 : 400 * L + (dwMobiusRootSteps k_cut 1 + 350) * L = (dwMobiusRootSteps k_cut 1 + 750) * L := by ring
  have hlin2 : (dwMobiusRootSteps k_cut 1 + 750) * L ≤ (dwMobiusRootSteps k_cut 1 + 1000) * L :=
    Nat.mul_le_mul_right _ (by omega)
  omega

private lemma dwPairJobs_encode_le (Lw h : ℕ) (edges : List (ℕ × ℕ × ℕ)) :
    (encodeJobs (dwPairJobs Lw h edges)).length ≤ 256 := by
  unfold dwPairJobs encodeJobs; rw [List.flatMap_append, List.length_append]
  have h1 : ∀ d1 ∈ ([1, 2, 3] : List ℕ), ∀ d2 ∈ ([1, 2, 3] : List ℕ),
      (encodeJob { tag := 0, aux := pathDegCount edges d1 d2, p := 2, segs := pairSegs (Lw + 1) d1 d2 (Lw / 2) }).length ≤ 24 := by
    intro d1 hd1 d2 hd2; rw [encodeJob_length]; unfold pairSegs; simp at hd1 hd2 ⊢; omega
  have hp9 : (([1, 2, 3] : List ℕ).flatMap (fun d1 => ([1, 2, 3] : List ℕ).map fun d2 =>
      ({ tag := 0, aux := pathDegCount edges d1 d2, p := 2, segs := pairSegs (Lw + 1) d1 d2 (Lw / 2) } : DWJob)) |>.flatMap encodeJob).length ≤ 216 := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.flatMap_append, List.append_nil, List.map_cons, List.map_nil, List.length_append]
    have a11 := h1 1 (by simp) 1 (by simp); have a12 := h1 1 (by simp) 2 (by simp); have a13 := h1 1 (by simp) 3 (by simp)
    have a21 := h1 2 (by simp) 1 (by simp); have a22 := h1 2 (by simp) 2 (by simp); have a23 := h1 2 (by simp) 3 (by simp)
    have a31 := h1 3 (by simp) 1 (by simp); have a32 := h1 3 (by simp) 2 (by simp); have a33 := h1 3 (by simp) 3 (by simp)
    omega
  have hlc : ([({ tag := 1, aux := 0, p := 2, segs := pairSegs (Lw + 2 * h) 2 2 (Lw / 2) } : DWJob),
               { tag := 2, aux := 0, p := 2, segs := pairSegs (Lw + 3 * h) 3 3 (Lw / 2) }].flatMap encodeJob).length ≤ 40 := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, encodeJob_length]
    unfold pairSegs; simp
  omega

private lemma dwStarJobs_encode_le {Lw h k_cut N : ℕ} {lenEdges : List (ℕ × ℕ × ℕ)}
    (hlen_deg : ∀ v : ℕ, (lenEdges.filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length ≤ 3)
    (hlen_ne : ∀ e ∈ lenEdges, e.1 ≠ e.2.1)
    (hlen_hi : ∀ e ∈ lenEdges, e.2.2 ≤ Lw + 3 * h + 1) :
    (encodeJobs (dwStarJobs N lenEdges)).length ≤ 16 * N := by
  have hsub : ∀ k, (encodeJobs ((List.range k).map fun v =>
      ({ tag := 3, aux := 0, p := 1, segs := subsetSegs lenEdges [v] [] } : DWJob))).length ≤ 16 * k := by
    intro k; induction k with
    | zero => simp [encodeJobs]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton]
      unfold encodeJobs at ih ⊢; rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append, encodeJob_length]
      have hc := (subsetSegs_counts (L := Lw) (h := h) (k_cut := k_cut) (verts := [k]) (T := [])
        (by simp) (by simp) hlen_deg hlen_ne hlen_hi).1
      simp only [List.length_singleton] at hc; dsimp only; omega
  exact hsub N

private lemma progEmitAllA_execV (k_cut : ℕ)
    {bIn V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (hr0 : s.regs (uReg rBIn) = bIn) (hr1 : s.regs (uReg rXsL) = xs.length)
    (hr7 : s.regs (uReg rBLen) = xs.length + xs.getD 6 0)
    (hr3 : s.regs (uReg rWork) = xs.length + xs.getD 6 0 + xs.getD 7 0)
    (hr4 : s.regs (uReg rOutB) = xs.length + xs.getD 6 0 + xs.getD 7 0 + dwWorkSz k_cut)
    (h9 : 9 ≤ xs.length) (hxs_len : 9 + 3 * xs.getD 7 0 ≤ xs.length)
    (hmem : SliceAt s.mem 0 xs)
    (hdeg : ∀ v < xs.getD 6 0, memRead s.mem (xs.length + v) = centerDeg (decodedEdges xs (xs.getD 7 0)) v)
    (he_ok : ∀ e ∈ decodedEdges xs (xs.getD 7 0), e.1 < xs.getD 6 0 ∧ e.2.1 < xs.getD 6 0 ∧ e.1 ≠ e.2.1)
    (hdeg3N : ∀ v < xs.getD 6 0, centerDeg (decodedEdges xs (xs.getD 7 0)) v ≤ 3)
    (hV : xs.length + xs.getD 6 0 + xs.getD 7 0 + dwWorkSz k_cut + 350 + (8 * xs.getD 2 0 + 2) + 3 * xs.getD 3 0 ≤ V)
    (hM : xs.length + xs.getD 6 0 + xs.getD 7 0 + dwWorkSz k_cut + 350 ≤ M) :
    let t := xs.getD 2 0; let h := xs.getD 3 0; let N := xs.getD 6 0; let numEdges := xs.getD 7 0
    let Lw := 8 * t + 2; let edges := decodedEdges xs numEdges
    let baseLen := xs.length + N; let outBase := xs.length + N + numEdges + dwWorkSz k_cut
    ∃ u3 : RAMState 32, ValBounded u3 V M ∧
      SliceAt u3.mem 0 xs ∧
      (∀ i < numEdges, memRead u3.mem (baseLen + i) = wireLenOfKind Lw h (edges.getD i (0, 0, 0)).2.2) ∧
      SliceAt u3.mem outBase [bIn, xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0,
        xs.getD 4 0, xs.getD 5 0, xs.getD 6 0, xs.getD 8 0] ∧
      SliceAt u3.mem (outBase + 11) (encodeJobs (dwPairJobs Lw h edges)) ∧
      u3.regs (uReg rOutP) = outBase + 11 + (encodeJobs (dwPairJobs Lw h edges)).length ∧
      u3.regs (uReg rNJob) = (dwPairJobs Lw h edges).length ∧
      u3.inp = s.inp ∧ u3.out = s.out ∧
      (∀ r : UReg, r.val < 8 → r ≠ rOutP → r ≠ rNJob → u3.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV progEmitAllA s u3 (numEdges * 110 + 2960) V M := by
  intro t h N numEdges Lw edges baseLen outBase
  set baseWork := xs.length + N + numEdges
  have hdwOffCnt_le : dwOffCnt + 9 ≤ dwWorkSz k_cut := by
    dsimp [dwOffCnt, dwWorkSz, dwOffT, dwOffVerts, dwOffRawV, dwOffCand, dwOffBufB, dwOffBufA]; omega
  have hm2 : memRead s.mem 2 = t := by simpa only [Nat.zero_add] using hmem.getD (by omega : 2 < xs.length)
  have hm3 : memRead s.mem 3 = h := by simpa only [Nat.zero_add] using hmem.getD (by omega : 3 < xs.length)
  have hm7 : memRead s.mem 7 = numEdges := by simpa only [Nat.zero_add] using hmem.getD (by omega : 7 < xs.length)
  obtain ⟨u1, bu1, hpr1, hlen1, hcnt1, iu1, ou1, hlow1, xu1⟩ :=
    progBuildLenAndCnt_execV hs hr1 hr7 hr3 hxs_len rfl hmem hm2 hm3 hm7 hdeg he_ok hdeg3N (by omega) (by omega)
  have hu1_mem : SliceAt u1.mem 0 xs := hmem.of_presOutside hpr1 (Or.inl (by omega))
  obtain ⟨u2, bu2, hpr2, hhdr2, hu2_5, hu2_6, iu2, ou2, hlow2, xu2⟩ :=
    progWriteInitHeader_execV bu1 (by rw [hlow1 rBIn (by decide), hr0]) (by rw [hlow1 rOutB (by decide), hr4])
      h9 hu1_mem (by omega) (by omega) (by omega)
  have hu2_low : ∀ r : UReg, r.val < 8 → r ≠ rOutP → r ≠ rNJob → u2.regs (uReg r) = s.regs (uReg r) := fun r hr h5' h6' => by
    rw [hlow2 r hr h5' h6', hlow1 r hr]
  obtain ⟨u3, bu3, hsl3, hpr3, hu3_5, hu3_6, iu3, ou3, hlow3, xu3⟩ :=
    progEmitPairJobs_execV bu2 (by rw [hu2_low rWork (by decide) (by decide) (by decide), hr3]) hu2_5 hu2_6
      (by rw [hpr2 2 (Or.inl (by omega)), hpr1 2 (Or.inl (by omega)), hm2])
      (by rw [hpr2 3 (Or.inl (by omega)), hpr1 3 (Or.inl (by omega)), hm3])
      (fun d1 d2 a b c d => by rw [hpr2 _ (Or.inl (by omega))]; exact hcnt1 d1 d2 a b c d)
      (by omega) (by omega) (by omega)
  refine ⟨u3, bu3,
    (hu1_mem.of_presOutside hpr2 (Or.inl (by omega))).of_presOutside hpr3 (Or.inl (by omega)),
    fun i hi => by rw [hpr3 _ (Or.inl (by omega)), hpr2 _ (Or.inl (by omega))]; exact hlen1 i hi,
    hhdr2.of_presOutside hpr3 (Or.inl (by simp)), hsl3, hu3_5, hu3_6,
    iu3.trans (iu2.trans iu1), ou3.trans (ou2.trans ou1),
    fun r hr h5' h6' => by rw [hlow3 r hr h5' h6', hu2_low r hr h5' h6'],
    (xu1.seq (xu2.seq xu3)).mono (by omega) le_rfl le_rfl⟩

private lemma dwJobs_mobius_and_all_bounds (k_cut L N Lw h numEdges : ℕ)
    (edges : List (ℕ × ℕ × ℕ))
    (hN_L : N ≤ L) (hE_L : numEdges ≤ L) (hLw : 4 ≤ Lw) (hE_len : edges.length = numEdges)
    (he_ne : ∀ e ∈ edges, e.1 ≠ e.2.1) (hdeg3 : ∀ v : ℕ, centerDeg edges v ≤ 3) :
    let JS := dwJobCap k_cut * dwSubPow k_cut
    let JSL := JS * L
    4 * (3 * (k_cut + 1)) ≤ JS ∧
    (4 + 4 * (3 * (k_cut + 1))) * ((numEdges + 1) * k_cut * dwCLay k_cut * 2 ^ k_cut + dwCLay k_cut * 2 ^ k_cut) ≤ JSL + 2 * JS ∧
    ((numEdges + 1) * k_cut * dwCLay k_cut * 2 ^ k_cut + dwCLay k_cut * 2 ^ k_cut) ≤ JSL + 2 * JS ∧
    (encodeJobs (dwAllJobs N Lw h k_cut edges)).length ≤ 2 * JSL + 11 * JS := by
  intro JS JSL
  have hJobCap_ge : 4 + 4 * (3 * (k_cut + 1)) ≤ dwJobCap k_cut := by dsimp [dwJobCap]; omega
  have h1_SP : 1 ≤ dwSubPow k_cut := by
    dsimp only [dwSubPow]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))
  have h1_JC : 1 ≤ dwJobCap k_cut := by dsimp [dwJobCap]; omega
  have h12k_le : 4 * (3 * (k_cut + 1)) ≤ JS := by
    have h2 : dwJobCap k_cut ≤ JS := Nat.le_mul_of_pos_right _ h1_SP; omega
  have hSubPow_ge1 : dwCLay k_cut * 2 ^ k_cut ≤ dwSubPow k_cut := by
    dsimp only [dwSubPow]; have := Nat.mul_le_mul_right (2 ^ k_cut) (Nat.le_mul_of_pos_left (dwCLay k_cut) (by omega : 0 < k_cut + 1)); omega
  have hSubPow_ge2 : k_cut * dwCLay k_cut * 2 ^ k_cut ≤ dwSubPow k_cut :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hMob_cap : ((numEdges + 1) * k_cut * dwCLay k_cut * 2 ^ k_cut + dwCLay k_cut * 2 ^ k_cut) ≤ (L + 2) * dwSubPow k_cut := by
    have h1 : (numEdges + 1) * k_cut * dwCLay k_cut * 2 ^ k_cut = (numEdges + 1) * (k_cut * dwCLay k_cut * 2 ^ k_cut) := by ring
    have h2 : (numEdges + 1) * (k_cut * dwCLay k_cut * 2 ^ k_cut) ≤ (L + 1) * dwSubPow k_cut :=
      Nat.mul_le_mul (by omega) hSubPow_ge2
    have h3 : (L + 2) * dwSubPow k_cut = (L + 1) * dwSubPow k_cut + dwSubPow k_cut := by ring
    omega
  have hMob_words_cap : (4 + 4 * (3 * (k_cut + 1))) * ((numEdges + 1) * k_cut * dwCLay k_cut * 2 ^ k_cut + dwCLay k_cut * 2 ^ k_cut) ≤
      JSL + 2 * JS := by
    have h1 := Nat.mul_le_mul hJobCap_ge hMob_cap
    have h2 : dwJobCap k_cut * ((L + 2) * dwSubPow k_cut) = JSL + 2 * JS := by dsimp only [JSL, JS]; ring
    omega
  have hMob_cnt_le_words : (L + 2) * dwSubPow k_cut ≤ JSL + 2 * JS := by
    have h1 := Nat.mul_le_mul_right ((L + 2) * dwSubPow k_cut) h1_JC
    have h2 : dwJobCap k_cut * ((L + 2) * dwSubPow k_cut) = JSL + 2 * JS := by dsimp only [JSL, JS]; ring
    omega
  have hAll_sz := dwAllJobs_size_bounds (N := N) (L := Lw) (h := h) (k_cut := k_cut) (edges := edges)
    hLw he_ne hdeg3
  have henc_jobs_le : (encodeJobs (dwAllJobs N Lw h k_cut edges)).length ≤ 2 * JSL + 11 * JS := by
    have hbd : (encodeJobs (dwAllJobs N Lw h k_cut edges)).length ≤
        dwJobCap k_cut * (11 + N + edges.length * (k_cut * (6 * (k_cut + 1)) ^ k_cut) * 2 ^ k_cut) :=
      hAll_sz.2.2
    rw [hE_len] at hbd
    have hCsub : numEdges * (k_cut * (6 * (k_cut + 1)) ^ k_cut) * 2 ^ k_cut ≤ L * dwSubPow k_cut := by
      have : numEdges * (k_cut * (6 * (k_cut + 1)) ^ k_cut) * 2 ^ k_cut = numEdges * (k_cut * dwCLay k_cut * 2 ^ k_cut) := by
        dsimp [dwCLay]; ring
      rw [this]; exact Nat.mul_le_mul hE_L hSubPow_ge2
    have hNL_SP : N ≤ L * dwSubPow k_cut := hN_L.trans (Nat.le_mul_of_pos_right L h1_SP)
    have h11_SP : 11 ≤ 11 * dwSubPow k_cut := Nat.le_mul_of_pos_right 11 h1_SP
    have hsum : 11 + N + numEdges * (k_cut * (6 * (k_cut + 1)) ^ k_cut) * 2 ^ k_cut ≤
        2 * (L * dwSubPow k_cut) + 11 * dwSubPow k_cut := by omega
    have hmul : dwJobCap k_cut * (11 + N + numEdges * (k_cut * (6 * (k_cut + 1)) ^ k_cut) * 2 ^ k_cut) ≤
        dwJobCap k_cut * (2 * (L * dwSubPow k_cut) + 11 * dwSubPow k_cut) := Nat.mul_le_mul_left _ hsum
    have hring : dwJobCap k_cut * (2 * (L * dwSubPow k_cut) + 11 * dwSubPow k_cut) =
        2 * JSL + 11 * JS := by dsimp only [JSL, JS]; ring
    omega
  exact ⟨h12k_le, hMob_words_cap, hMob_cap.trans hMob_cnt_le_words, henc_jobs_le⟩

private lemma dwEmitAllB_steps_le (k_cut L N numEdges numPts : ℕ)
    (hN_L : N ≤ L) (hE_L : numEdges ≤ L) (hP_L : numPts ≤ L) :
    N * (numEdges * 200 + 85) + 10 + dwMobiusAllSteps k_cut numEdges + (numPts * 32 + 120) ≤
      (dwMobiusRootSteps k_cut 1 + 220) * L ^ 2 + (dwMobiusRootSteps k_cut 1 + 140) * L + dwMobiusRootSteps k_cut 1 + 180 := by
  have hE2 : numEdges ^ 2 ≤ L ^ 2 := by rw [sq, sq]; exact Nat.mul_le_mul hE_L hE_L
  have hmob := (dwMobiusAllSteps_le_quad k_cut numEdges).trans
    (Nat.mul_le_mul_left _ (by omega : numEdges ^ 2 + numEdges + 1 ≤ L ^ 2 + L + 1))
  have hstar : N * (numEdges * 200 + 85) ≤ 200 * L ^ 2 + 85 * L := by
    have ha := Nat.mul_le_mul hN_L (Nat.add_le_add_right (Nat.mul_le_mul_right 200 hE_L) 85)
    have hb : L * (L * 200 + 85) = 200 * L ^ 2 + 85 * L := by ring
    omega
  generalize dwMobiusRootSteps k_cut 1 = R at hmob ⊢
  generalize dwMobiusAllSteps k_cut numEdges = M_mob at hmob ⊢
  have h2 : M_mob ≤ (R + 20) * L ^ 2 + (R + 20) * L + (R + 20) := by
    have hr : (R + 20) * (L ^ 2 + L + 1) = (R + 20) * L ^ 2 + (R + 20) * L + (R + 20) := by ring
    exact hmob.trans (le_of_eq hr)
  have hpts : numPts * 32 ≤ 32 * L := by omega
  calc N * (numEdges * 200 + 85) + 10 + M_mob + (numPts * 32 + 120)
      ≤ (200 * L ^ 2 + 85 * L) + 10 + ((R + 20) * L ^ 2 + (R + 20) * L + (R + 20)) + (32 * L + 120) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hstar 10) h2) (Nat.add_le_add_right hpts 120)
    _ = (R + 220) * L ^ 2 + (R + 137) * L + R + 150 := by ring
    _ ≤ (R + 220) * L ^ 2 + (R + 140) * L + R + 180 :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right L (by omega)) _) R) (by omega)

private lemma progEmitStarMobius_execV (k_cut : ℕ)
    {L bIn N numEdges Lw h V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (hxs_L : xs.length ≤ L) (h9 : 9 ≤ xs.length) (hxs_len : 9 + 3 * numEdges ≤ xs.length)
    (hN_L : N ≤ L) (hE_L : numEdges ≤ L) (hLw : 4 ≤ Lw)
    (hr7 : s.regs (uReg rBLen) = xs.length + N)
    (hr3 : s.regs (uReg rWork) = xs.length + N + numEdges)
    (hr5 : s.regs (uReg rOutP) = xs.length + N + numEdges + dwWorkSz k_cut + 11 +
      (encodeJobs (dwPairJobs Lw h (decodedEdges xs numEdges))).length)
    (hr6 : s.regs (uReg rNJob) = (dwPairJobs Lw h (decodedEdges xs numEdges)).length)
    (hmem : SliceAt s.mem 0 xs)
    (hm6 : memRead s.mem 6 = N) (hm7 : memRead s.mem 7 = numEdges)
    (hlen : ∀ i < numEdges, memRead s.mem (xs.length + N + i) =
      wireLenOfKind Lw h ((decodedEdges xs numEdges).getD i (0, 0, 0)).2.2)
    (hhdr : SliceAt s.mem (xs.length + N + numEdges + dwWorkSz k_cut)
      [bIn, xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0, xs.getD 4 0, xs.getD 5 0, xs.getD 6 0, xs.getD 8 0])
    (hsl3 : SliceAt s.mem (xs.length + N + numEdges + dwWorkSz k_cut + 11)
      (encodeJobs (dwPairJobs Lw h (decodedEdges xs numEdges))))
    (he_ne : ∀ e ∈ decodedEdges xs numEdges, e.1 ≠ e.2.1)
    (hdeg3_all : ∀ v : ℕ, centerDeg (decodedEdges xs numEdges) v ≤ 3)
    (hM_eq : M = 30 * L + 3 * (dwJobCap k_cut * dwSubPow k_cut * L) + dwWorkSz k_cut + 15 * (dwJobCap k_cut * dwSubPow k_cut) + 600)
    (hV_ge : 4 * M + 2 * k_cut + 1000 ≤ V) :
    let outBase := xs.length + N + numEdges + dwWorkSz k_cut
    let jobs := dwAllJobs N Lw h k_cut (decodedEdges xs numEdges)
    ∃ u5 : RAMState 32, ValBounded u5 V M ∧
      SliceAt u5.mem 0 xs ∧
      SliceAt u5.mem outBase [bIn, xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0,
        xs.getD 4 0, xs.getD 5 0, xs.getD 6 0, xs.getD 8 0] ∧
      SliceAt u5.mem (outBase + 11) (encodeJobs jobs) ∧
      u5.regs (uReg rOutP) = outBase + 11 + (encodeJobs jobs).length ∧
      u5.regs (uReg rNJob) = jobs.length ∧
      u5.inp = s.inp ∧ u5.out = s.out ∧
      (∀ r : UReg, r.val < 8 → r ≠ rOutP → r ≠ rNJob → u5.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (progEmitStarMobius k_cut) s u5 (N * (numEdges * 200 + 85) + 10 + dwMobiusAllSteps k_cut numEdges) V M := by
  intro outBase jobs
  have hlen_deg : ∀ v : ℕ, ((attachWireLens Lw h (decodedEdges xs numEdges)).filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length ≤ 3 := fun v => by
    have heq : ((attachWireLens Lw h (decodedEdges xs numEdges)).filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length =
        centerDeg (decodedEdges xs numEdges) v := by
      unfold centerDeg attachWireLens; rw [List.filter_map, List.length_map]; rfl
    rw [heq]; exact hdeg3_all v
  have hlen_ne : ∀ e ∈ attachWireLens Lw h (decodedEdges xs numEdges), e.1 ≠ e.2.1 := fun e he => by
    unfold attachWireLens at he; rw [List.mem_map] at he; rcases he with ⟨e0, he0, rfl⟩; exact he_ne e0 he0
  have hlen_hi : ∀ e ∈ attachWireLens Lw h (decodedEdges xs numEdges), e.2.2 ≤ Lw + 3 * h + 1 := fun e he => by
    unfold attachWireLens at he; rw [List.mem_map] at he; rcases he with ⟨e0, _, rfl⟩
    exact (wireLenOfKind_bounds Lw h e0.2.2 (by omega)).2
  obtain ⟨h12k_le, hMob_words_cap, hMob_cnt_le, _⟩ :=
    dwJobs_mobius_and_all_bounds k_cut L N Lw h numEdges (decodedEdges xs numEdges) hN_L hE_L hLw
      (decodedEdges_length xs numEdges) he_ne hdeg3_all
  have hpair_cnt : (dwPairJobs Lw h (decodedEdges xs numEdges)).length = 11 := by simp [dwPairJobs]
  have hpair_len_le : (encodeJobs (dwPairJobs Lw h (decodedEdges xs numEdges))).length ≤ 256 :=
    dwPairJobs_encode_le Lw h (decodedEdges xs numEdges)
  have hstar_len_le : (encodeJobs (dwStarJobs N (attachWireLens Lw h (decodedEdges xs numEdges)))).length ≤ 16 * N :=
    dwStarJobs_encode_le (k_cut := k_cut) hlen_deg hlen_ne hlen_hi
  obtain ⟨u4, bu4, hsl4, hpr4, hu4_5, hu4_6, iu4, ou4, hlow4, xu4⟩ :=
    progEmitStarJobs_execV k_cut (Lw := Lw) (h := h) (numEdges := numEdges) hs
      hr3 hr5 hr6 hr7 hxs_len hmem hm6 hm7 hlen ⟨by omega, by omega, by omega⟩ hlen_deg hlen_ne hlen_hi
      (by omega) (by omega)
  have hu4_mem : SliceAt u4.mem 0 xs := hmem.of_presWorkOut hpr4 (Or.inl (by omega)) (Or.inl (by omega))
  have hu4_len : ∀ i < numEdges, memRead u4.mem (xs.length + N + i) =
      wireLenOfKind Lw h ((decodedEdges xs numEdges).getD i (0, 0, 0)).2.2 := fun i hi => by
    rw [hpr4 _ (Or.inl (by omega)) (Or.inl (by omega))]; exact hlen i hi
  obtain ⟨u5, bu5, hsl5, hpr5, hu5_5, hu5_6, iu5, ou5, hlow5, xu5⟩ :=
    progEmitMobiusAll_execV k_cut (Lw := Lw) (h := h) (numEdges := numEdges) bu4
      (by rw [hlow4 rWork (by decide) (by decide) (by decide), hr3]) hu4_5 hu4_6
      (by rw [hlow4 rBLen (by decide) (by decide) (by decide), hr7])
      hxs_len hu4_mem
      (by rw [hpr4 7 (Or.inl (by omega)) (Or.inl (by omega)), hm7])
      hu4_len hlen_deg hlen_ne hlen_hi ⟨by omega, by omega, by omega⟩ (by omega) (by omega)
  have hjobs_split : jobs = dwPairJobs Lw h (decodedEdges xs numEdges) ++
      dwStarJobs N (attachWireLens Lw h (decodedEdges xs numEdges)) ++
      dwMobiusJobs k_cut (attachWireLens Lw h (decodedEdges xs numEdges)) := rfl
  have henc_split : encodeJobs jobs = encodeJobs (dwPairJobs Lw h (decodedEdges xs numEdges)) ++
      encodeJobs (dwStarJobs N (attachWireLens Lw h (decodedEdges xs numEdges))) ++
      encodeJobs (dwMobiusJobs k_cut (attachWireLens Lw h (decodedEdges xs numEdges))) := by
    rw [hjobs_split]; unfold encodeJobs; rw [List.flatMap_append, List.flatMap_append]
  have hjobs_len_eq : jobs.length = (dwPairJobs Lw h (decodedEdges xs numEdges)).length + N +
      (dwMobiusJobs k_cut (attachWireLens Lw h (decodedEdges xs numEdges))).length := by
    rw [hjobs_split, List.length_append, List.length_append]; simp [dwStarJobs]
  refine ⟨u5, bu5,
    hu4_mem.of_presWorkOut hpr5 (Or.inl (by omega)) (Or.inl (by omega)),
    (hhdr.of_presWorkOut hpr4 (Or.inr (by omega)) (Or.inl (by simp; omega))).of_presWorkOut
      hpr5 (Or.inr (by omega)) (Or.inl (by simp; omega)),
    ?_,
    by rw [hu5_5, henc_split, List.length_append, List.length_append]; omega,
    by rw [hu5_6, hjobs_len_eq],
    iu5.trans iu4, ou5.trans ou4,
    fun r hr h5' h6' => by rw [hlow5 r hr h5' h6', hlow4 r hr h5' h6'],
    xu4.seq xu5⟩
  rw [henc_split]
  have hs3' : SliceAt u5.mem (outBase + 11) (encodeJobs (dwPairJobs Lw h (decodedEdges xs numEdges))) :=
    (hsl3.of_presWorkOut hpr4 (Or.inr (by omega)) (Or.inl le_rfl)).of_presWorkOut hpr5 (Or.inr (by omega)) (Or.inl (by omega))
  have hs4' : SliceAt u5.mem (outBase + 11 + (encodeJobs (dwPairJobs Lw h (decodedEdges xs numEdges))).length)
      (encodeJobs (dwStarJobs N (attachWireLens Lw h (decodedEdges xs numEdges)))) :=
    hsl4.of_presWorkOut hpr5 (Or.inr (by omega)) (Or.inl le_rfl)
  refine (hs3'.append hs4').append ?_
  rw [List.length_append, show outBase + 11 + ((encodeJobs (dwPairJobs Lw h (decodedEdges xs numEdges))).length +
      (encodeJobs (dwStarJobs N (attachWireLens Lw h (decodedEdges xs numEdges)))).length) =
    outBase + 11 + (encodeJobs (dwPairJobs Lw h (decodedEdges xs numEdges))).length +
      (encodeJobs (dwStarJobs N (attachWireLens Lw h (decodedEdges xs numEdges)))).length by omega]
  exact hsl5

private lemma progEmitAllB_execV (k_cut : ℕ)
    {L bIn V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (hb_L : bIn ≤ L) (hxs_L : xs.length ≤ L)
    (h9 : 9 ≤ xs.length) (hlen_xs : xs.length = 9 + 3 * xs.getD 7 0 + 2 * xs.getD 8 0)
    (hN_L : xs.getD 6 0 ≤ L) (hE_L : xs.getD 7 0 ≤ L) (hP_L : xs.getD 8 0 ≤ L) (ht12 : 12 ≤ xs.getD 2 0)
    (hr0 : s.regs (uReg rBIn) = bIn) (hr2 : s.regs (uReg rOk) = 1)
    (hr7 : s.regs (uReg rBLen) = xs.length + xs.getD 6 0)
    (hr3 : s.regs (uReg rWork) = xs.length + xs.getD 6 0 + xs.getD 7 0)
    (hr4 : s.regs (uReg rOutB) = xs.length + xs.getD 6 0 + xs.getD 7 0 + dwWorkSz k_cut)
    (hr5 : s.regs (uReg rOutP) = xs.length + xs.getD 6 0 + xs.getD 7 0 + dwWorkSz k_cut + 11 +
      (encodeJobs (dwPairJobs (8 * xs.getD 2 0 + 2) (xs.getD 3 0) (decodedEdges xs (xs.getD 7 0)))).length)
    (hr6 : s.regs (uReg rNJob) = (dwPairJobs (8 * xs.getD 2 0 + 2) (xs.getD 3 0) (decodedEdges xs (xs.getD 7 0))).length)
    (hmem : SliceAt s.mem 0 xs)
    (hlen : ∀ i < xs.getD 7 0, memRead s.mem (xs.length + xs.getD 6 0 + i) =
      wireLenOfKind (8 * xs.getD 2 0 + 2) (xs.getD 3 0) ((decodedEdges xs (xs.getD 7 0)).getD i (0, 0, 0)).2.2)
    (hhdr : SliceAt s.mem (xs.length + xs.getD 6 0 + xs.getD 7 0 + dwWorkSz k_cut)
      [bIn, xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0, xs.getD 4 0, xs.getD 5 0, xs.getD 6 0, xs.getD 8 0])
    (hsl3 : SliceAt s.mem (xs.length + xs.getD 6 0 + xs.getD 7 0 + dwWorkSz k_cut + 11)
      (encodeJobs (dwPairJobs (8 * xs.getD 2 0 + 2) (xs.getD 3 0) (decodedEdges xs (xs.getD 7 0)))))
    (he_ne : ∀ e ∈ decodedEdges xs (xs.getD 7 0), e.1 ≠ e.2.1)
    (hdeg3_all : ∀ v : ℕ, centerDeg (decodedEdges xs (xs.getD 7 0)) v ≤ 3)
    (hM_eq : M = 30 * L + 3 * (dwJobCap k_cut * dwSubPow k_cut * L) + dwWorkSz k_cut + 15 * (dwJobCap k_cut * dwSubPow k_cut) + 600)
    (hV_ge : 4 * M + 2 * k_cut + 1000 ≤ V) :
    let nS := xs.getD 0 0; let q := xs.getD 1 0; let t := xs.getD 2 0; let h := xs.getD 3 0
    let aZ := xs.getD 4 0; let bZ := xs.getD 5 0; let N := xs.getD 6 0
    let numEdges := xs.getD 7 0; let numPts := xs.getD 8 0
    let jobs := dwAllJobs N (8 * t + 2) h k_cut (decodedEdges xs numEdges)
    let payload := packDWJobsPayload bIn nS q t h aZ bZ N numPts jobs (xs.drop (9 + 3 * numEdges))
    let bOut := max bIn (max (3 * bIn + k_cut) (payload.length + 1))
    let outBase := xs.length + N + numEdges + dwWorkSz k_cut
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      SliceAt s'.mem outBase payload ∧
      s'.regs (uReg rOk) = 1 ∧
      s'.regs (uReg 18) = bOut ∧
      s'.regs (uReg 19) = outBase ∧
      s'.regs (uReg 20) = payload.length ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      payload.length ≤ 2 * (dwJobCap k_cut * dwSubPow k_cut * L) + 11 * (dwJobCap k_cut * dwSubPow k_cut) + 2 * L + 11 ∧
      ExecV (progEmitAllB k_cut) s s'
        ((dwMobiusRootSteps k_cut 1 + 220) * L ^ 2 + (dwMobiusRootSteps k_cut 1 + 140) * L + dwMobiusRootSteps k_cut 1 + 180) V M := by
  intro nS q t h aZ bZ N numEdges numPts jobs payload bOut outBase
  have hm6 : memRead s.mem 6 = N := by simpa only [Nat.zero_add] using hmem.getD (by omega : 6 < xs.length)
  have hm7 : memRead s.mem 7 = numEdges := by simpa only [Nat.zero_add] using hmem.getD (by omega : 7 < xs.length)
  have henc_jobs_le : (encodeJobs jobs).length ≤
      2 * (dwJobCap k_cut * dwSubPow k_cut * L) + 11 * (dwJobCap k_cut * dwSubPow k_cut) :=
    (dwJobs_mobius_and_all_bounds k_cut L N (8 * t + 2) h numEdges (decodedEdges xs numEdges)
      hN_L hE_L (by omega) (decodedEdges_length xs numEdges) he_ne hdeg3_all).2.2.2
  obtain ⟨u5, bu5, hmem5, hhdr5, hjobs_sl, hu5_5, hu5_6, iu5, ou5, hlow5, xuSM⟩ :=
    progEmitStarMobius_execV k_cut hs hxs_L h9 (by omega) hN_L hE_L (by omega)
      hr7 hr3 hr5 hr6 hmem hm6 hm7 hlen hhdr hsl3 he_ne hdeg3_all hM_eq hV_ge
  obtain ⟨u6, bu6, hsl6, hu6_2, hu6_18, hu6_19, hu6_20, iu6, ou6, xu6⟩ :=
    progFinishPayload_execV k_cut (jobs := jobs) bu5
      (by rw [hlow5 rBIn (by decide) (by decide) (by decide), hr0])
      (by rw [hlow5 rOk (by decide) (by decide) (by decide), hr2])
      (by rw [hlow5 rOutB (by decide) (by decide) (by decide), hr4])
      hu5_5 hu5_6 hlen_xs hmem5
      (by simpa only [Nat.zero_add] using hmem5.getD (by omega : 7 < xs.length))
      (by simpa only [Nat.zero_add] using hmem5.getD (by omega : 8 < xs.length))
      hhdr5 hjobs_sl (by omega) (by omega) (by omega)
  have hpay_len : payload.length = 11 + (encodeJobs jobs).length + 2 * numPts := by
    dsimp only [payload, packDWJobsPayload]
    rw [List.length_append, List.length_append, List.length_drop, hlen_xs]
    dsimp only [numEdges, numPts]; simp only [List.length_cons, List.length_nil]; omega
  exact ⟨u6, bu6, hsl6, hu6_2, hu6_18, hu6_19, hu6_20, iu6.trans iu5, ou6.trans ou5,
    by omega, (xuSM.seq xu6).mono (dwEmitAllB_steps_le k_cut L N numEdges numPts hN_L hE_L hP_L) le_rfl le_rfl⟩

private lemma progEmitAll_execV (c_t_g c_t0_g k_cut : ℕ)
    {L bIn : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hb_L : bIn ≤ L) (hxs_L : xs.length ≤ L)
    (hvalid : dwJobsValidProp c_t_g c_t0_g bIn xs)
    (hs : ValBounded s (dwValBound c_t_g c_t0_g k_cut L) ((dwMemPoly k_cut).eval L))
    (hr0 : s.regs (uReg rBIn) = bIn) (hr1 : s.regs (uReg rXsL) = xs.length) (hr2 : s.regs (uReg rOk) = 1)
    (hr7 : s.regs (uReg rBLen) = xs.length + xs.getD 6 0)
    (hr3 : s.regs (uReg rWork) = xs.length + xs.getD 6 0 + xs.getD 7 0)
    (hr4 : s.regs (uReg rOutB) = xs.length + xs.getD 6 0 + xs.getD 7 0 + dwWorkSz k_cut)
    (hmem : SliceAt s.mem 0 xs)
    (hdeg : ∀ v < xs.getD 6 0, memRead s.mem (xs.length + v) = centerDeg (decodedEdges xs (xs.getD 7 0)) v) :
    let nS := xs.getD 0 0; let q := xs.getD 1 0; let t := xs.getD 2 0; let h := xs.getD 3 0
    let aZ := xs.getD 4 0; let bZ := xs.getD 5 0; let N := xs.getD 6 0
    let numEdges := xs.getD 7 0; let numPts := xs.getD 8 0
    let jobs := dwAllJobs N (8 * t + 2) h k_cut (decodedEdges xs numEdges)
    let payload := packDWJobsPayload bIn nS q t h aZ bZ N numPts jobs (xs.drop (9 + 3 * numEdges))
    let bOut := max bIn (max (3 * bIn + k_cut) (payload.length + 1))
    let outBase := xs.length + N + numEdges + dwWorkSz k_cut
    ∃ s' : RAMState 32, ValBounded s' (dwValBound c_t_g c_t0_g k_cut L) ((dwMemPoly k_cut).eval L) ∧
      SliceAt s'.mem outBase payload ∧
      s'.regs (uReg rOk) = 1 ∧
      s'.regs (uReg 18) = bOut ∧
      s'.regs (uReg 19) = outBase ∧
      s'.regs (uReg 20) = payload.length ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      bOut ≤ (dwStepsPoly c_t_g c_t0_g k_cut).eval L ∧
      payload.length ≤ (dwStepsPoly c_t_g c_t0_g k_cut).eval L ∧
      outBase + payload.length ≤ dwValBound c_t_g c_t0_g k_cut L ∧
      ExecV (progEmitAll k_cut) s s' ((dwMobiusRootSteps k_cut 1 + 250) * L ^ 2 + (dwMobiusRootSteps k_cut 1 + 350) * L + dwMobiusRootSteps k_cut 1 + 3200)
        (dwValBound c_t_g c_t0_g k_cut L) ((dwMemPoly k_cut).eval L) := by
  intro nS q t h aZ bZ N numEdges numPts jobs payload bOut outBase
  have hM_eq := dwMemPoly_eval_eq k_cut L
  have hV_ge_M := dwValBound_ge_lin c_t_g c_t0_g k_cut L
  have hsteps_eval := dwStepsPoly_eval_eq c_t_g c_t0_g k_cut L
  generalize dwValBound c_t_g c_t0_g k_cut L = V at hs hV_ge_M ⊢
  generalize (dwMemPoly k_cut).eval L = M at hs hM_eq hV_ge_M ⊢
  generalize (dwStepsPoly c_t_g c_t0_g k_cut).eval L = S_poly at hsteps_eval ⊢
  rcases hvalid with ⟨⟨h9, hlen_xs, hnS, hq, ht12, hh, hN_eq, hN_b, hE_3N, hP_b, haZ_b, hbZ_b, ht_g⟩, hokE, hokD, _⟩
  have ht_exp : t ≤ c_t_g * L + 3 * c_t_g + c_t0_g := by
    have hlog := nat_log2_le_self (bIn + 2)
    unfold dwGuardT at ht_g
    have hmul : c_t_g * (Nat.log2 (bIn + 2) + 1) ≤ c_t_g * (L + 3) := Nat.mul_le_mul_left _ (by omega)
    have hring : c_t_g * (L + 3) = c_t_g * L + 3 * c_t_g := by ring
    omega
  have he_ok : ∀ e ∈ decodedEdges xs numEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 := fun e he => by
    have := (List.all_eq_true.mp hokE) e he; simp only [decide_eq_true_eq] at this; exact ⟨this.1, this.2.1, this.2.2.1⟩
  have hdeg3N : ∀ v < N, centerDeg (decodedEdges xs numEdges) v ≤ 3 := fun v hv => by
    have := (List.all_eq_true.mp hokD) v (List.mem_range.mpr hv)
    simp only [decide_eq_true_eq] at this; exact this
  have hdeg3_all : ∀ v : ℕ, centerDeg (decodedEdges xs numEdges) v ≤ 3 := fun v => by
    by_cases hv : v < N
    · exact hdeg3N v hv
    · have h0 : centerDeg (decodedEdges xs numEdges) v = 0 := by
        unfold centerDeg; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro e he; simp only [decide_eq_true_eq]; have := he_ok e he; omega
      omega
  obtain ⟨u3, bu3, hu3_mem, hu3_len, hhdr3, hsl3, hu3_5, hu3_6, iu3, ou3, hu3_low, xuA⟩ :=
    progEmitAllA_execV k_cut hs hr0 hr1 hr7 hr3 hr4 h9 (by omega) hmem hdeg he_ok hdeg3N (by omega) (by omega)
  obtain ⟨u6, bu6, hsl6, hu6_2, hu6_18, hu6_19, hu6_20, iu6, ou6, hpay_le, xuB⟩ :=
    progEmitAllB_execV k_cut bu3 hb_L hxs_L h9 hlen_xs (by omega) (by omega) (by omega) ht12
      (by rw [hu3_low rBIn (by decide) (by decide) (by decide), hr0])
      (by rw [hu3_low rOk (by decide) (by decide) (by decide), hr2])
      (by rw [hu3_low rBLen (by decide) (by decide) (by decide), hr7])
      (by rw [hu3_low rWork (by decide) (by decide) (by decide), hr3])
      (by rw [hu3_low rOutB (by decide) (by decide) (by decide), hr4])
      hu3_5 hu3_6 hu3_mem hu3_len hhdr3 hsl3 (fun e he => (he_ok e he).2.2) hdeg3_all hM_eq (by omega)
  change payload.length ≤ 2 * (dwJobCap k_cut * dwSubPow k_cut * L) + 11 * (dwJobCap k_cut * dwSubPow k_cut) + 2 * L + 11 at hpay_le
  have hk_ws : k_cut ≤ dwWorkSz k_cut := by
    dsimp [dwWorkSz, dwOffT, dwOffVerts, dwOffRawV, dwOffCand, dwOffBufB, dwOffBufA, dwOffCnt, dwK1]; omega
  have h1000L : 1000 * L ≤ (dwMobiusRootSteps k_cut 1 + 1000) * L := Nat.mul_le_mul_right L (by omega)
  have hsq_le : (dwMobiusRootSteps k_cut 1 + 220) * L ^ 2 ≤ (dwMobiusRootSteps k_cut 1 + 250) * L ^ 2 :=
    Nat.mul_le_mul_right _ (by omega)
  have hlin_eq : 110 * L + (dwMobiusRootSteps k_cut 1 + 140) * L = (dwMobiusRootSteps k_cut 1 + 250) * L := by ring
  have hlin_le : (dwMobiusRootSteps k_cut 1 + 250) * L ≤ (dwMobiusRootSteps k_cut 1 + 350) * L :=
    Nat.mul_le_mul_right _ (by omega)
  exact ⟨u6, bu6, hsl6, hu6_2, hu6_18, hu6_19, hu6_20, iu6.trans iu3, ou6.trans ou3,
    by dsimp only [bOut]; omega, by omega, by omega,
    (xuA.seq xuB).mono (by omega) le_rfl le_rfl⟩

private def progDWJobsBody (c_t_g c_t0_g k_cut : ℕ) : RAMProg 32 :=
  rSeq [
    progValidateAll c_t_g c_t0_g k_cut,
    rIfNz (.reg rOk) (progEmitAll k_cut) .skip
  ]

private lemma dwValBound_bits (c_t_g c_t0_g k_cut L v : ℕ)
    (hv : v ≤ dwValBound c_t_g c_t0_g k_cut L) :
    (bitsOfNat v).length ≤ (dwBitsPoly c_t_g c_t0_g k_cut).eval L := by
  apply bitsOfNat_length_le_of_le_pow
  set P := (dwValPoly c_t_g c_t0_g k_cut).eval L
  have h4_exp : L + 7 + P < (dwBitsPoly c_t_g c_t0_g k_cut).eval L := by
    simp only [dwBitsPoly, P, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]; omega
  have hP : P < 2 ^ P := Nat.lt_two_pow_self
  have h1 : 2 ^ (L + 6) ≤ 2 ^ (L + 6 + P) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ P ≤ 2 ^ (L + 6 + P) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 ^ (L + 6 + P) + 2 ^ (L + 6 + P) = 2 ^ (L + 7 + P) := by
    rw [show L + 7 + P = (L + 6 + P) + 1 by omega, pow_succ, mul_two]
  have h4 : 2 ^ (L + 7 + P) < 2 ^ ((dwBitsPoly c_t_g c_t0_g k_cut).eval L) := Nat.pow_lt_pow_right (by decide) h4_exp
  have h5 : v ≤ 2 ^ (L + 6) + P := hv
  have h6 : 2 ^ (L + 6) + P ≤ 2 ^ (L + 7 + P) := by
    rw [← h3]; exact Nat.add_le_add h1 (le_trans (Nat.le_of_lt hP) h2)
  have h7 : v < 2 ^ ((dwBitsPoly c_t_g c_t0_g k_cut).eval L) := lt_of_le_of_lt (le_trans h5 h6) h4
  omega

/-- Stage 2A string-level function: validates the Stage 1 diamond-wires payload and emits
    the flat self-describing job list (`dwJobsStageRaw`) wrapped by `liftBudgetListFn`. -/
def dwJobsStageFn (c_t_g c_t0_g k_cut : ℕ) : QAlgorithms.Complexity.Str → QAlgorithms.Complexity.Str :=
  QMC.QMA.RoutingCompile.liftBudgetListFn (QMC.DiamondWires.DWEvalJobFmt.dwJobsStageRaw c_t_g c_t0_g k_cut)

/-- **Main Theorem (`dwJobsStageFn_polyTimeComputable`)**:
    Stage 2A of the polynomial-time diamond-wires reduction is polynomial-time computable. -/
theorem dwJobsStageFn_polyTimeComputable (c_t_g c_t0_g k_cut : ℕ) :
    QAlgorithms.Complexity.PolyTimeComputable (dwJobsStageFn c_t_g c_t0_g k_cut) := by
  unfold dwJobsStageFn
  refine rBudgetListStage_polyTimeComputable 0 (dwJobsStageRaw c_t_g c_t0_g k_cut)
    (progDWJobsBody c_t_g c_t0_g k_cut)
    (dwStepsPoly c_t_g c_t0_g k_cut) (dwBitsPoly c_t_g c_t0_g k_cut) (dwMemPoly k_cut)
    (dwValBound c_t_g c_t0_g k_cut) ?_ ?_ (dwValBound_bits c_t_g c_t0_g k_cut) ?_
  · intro L
    have h1 : 2 ^ (L + 1) ≤ 2 ^ (L + 6) := Nat.pow_le_pow_right (by decide) (by omega)
    have hL : 30 * L ≤ (30 + 3 * dwJobCap k_cut * dwSubPow k_cut) * L := Nat.mul_le_mul_right L (by omega)
    dsimp only [dwValBound, dwValPoly, dwMemPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
  · intro L
    have hL : 30 * L ≤ (30 + 3 * dwJobCap k_cut * dwSubPow k_cut) * L := Nat.mul_le_mul_right L (by omega)
    simp only [dwMemPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
  · intro L budget xs st hbud_L hxs_L hxs_lt hr0 hr1 hr2 hout hmem hbd
    set V := dwValBound c_t_g c_t0_g k_cut L
    set M := (dwMemPoly k_cut).eval L
    have hmem_sl : SliceAt st.mem 0 xs := fun j hj => by simpa only [Nat.zero_add] using hmem j hj
    have hV_poly := dwValBound_ge_lin c_t_g c_t0_g k_cut L
    have hM_ge : 30 * L + dwWorkSz k_cut + 600 ≤ M := by
      have hM_eq := dwMemPoly_eval_eq k_cut L; omega
    have hV_pow : 2 ^ (L + 6) ≤ V := Nat.le_add_right _ _
    have hV_prod : 9 ≤ xs.length →
        let nS := xs.getD 0 0; let q := xs.getD 1 0; let h := xs.getD 3 0
        let N := xs.getD 6 0; let numEdges := xs.getD 7 0; let numPts := xs.getD 8 0
        9 + 3 * numEdges + 2 * numPts ≤ V ∧ 3 * h ≤ V ∧ 12 * q ≤ V ∧ nS * (12 * q - 11) ≤ V ∧ 3 * N ≤ V := by
      intro h9
      have hget_lt : ∀ i < 9, xs.getD i 0 < 2 ^ (L / 2) := fun i hi => by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact hxs_lt _ (List.getElem_mem (by omega))
      have hnS := hget_lt 0 (by omega); have hq := hget_lt 1 (by omega); have hh := hget_lt 3 (by omega)
      have hN := hget_lt 6 (by omega); have hE := hget_lt 7 (by omega); have hP := hget_lt 8 (by omega)
      have hhalf_le : 2 ^ (L / 2) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow_sq : 2 ^ (L / 2) * 2 ^ (L / 2) ≤ 2 ^ L := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hpow6 : 2 ^ (L + 6) = 64 * 2 ^ L := by rw [pow_add]; ring
      have h1_pow : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by decide)
      have hprod_le : xs.getD 0 0 * (12 * xs.getD 1 0 - 11) ≤ 12 * 2 ^ L := by
        have h1 : xs.getD 0 0 * (12 * xs.getD 1 0 - 11) ≤ 2 ^ (L / 2) * (12 * 2 ^ (L / 2)) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : 2 ^ (L / 2) * (12 * 2 ^ (L / 2)) = 12 * (2 ^ (L / 2) * 2 ^ (L / 2)) := by ring
        have h3 := Nat.mul_le_mul_left 12 hpow_sq
        omega
      refine ⟨by omega, by omega, by omega, by omega, by omega⟩
    have hV_lo : 10 * L + dwWorkSz k_cut + dwGuardT c_t_g c_t0_g budget + 60 ≤ V := by
      have hlog := nat_log2_le_self (budget + 2)
      unfold dwGuardT
      have hmul : c_t_g * (Nat.log2 (budget + 2) + 1) ≤ c_t_g * (L + 3) := Nat.mul_le_mul_left _ (by omega)
      have hmul_eq : c_t_g * (L + 3) = c_t_g * L + 3 * c_t_g := by ring
      omega
    obtain ⟨s1, hb1, hi1, ho1, hok1, hval1, hx1⟩ :=
      progValidateAll_execV c_t_g c_t0_g k_cut hbd hbud_L hxs_L hr0 hr1 hr2 hmem_sl hV_lo hV_prod (by omega)
    rw [hout] at ho1
    let Post : RAMState 32 → Prop := fun st' =>
      st'.out = [] ∧
      match dwJobsStageRaw c_t_g c_t0_g k_cut budget xs with
      | none => st'.regs (uReg 2) = 0
      | some (bOut, outXs) =>
          st'.regs (uReg 2) = 1 ∧ st'.regs (uReg 18) = bOut ∧
          ∃ B_out : ℕ, st'.regs (uReg 19) = B_out ∧ st'.regs (uReg 20) = outXs.length ∧
            bOut ≤ (dwStepsPoly c_t_g c_t0_g k_cut).eval L ∧ outXs.length ≤ (dwStepsPoly c_t_g c_t0_g k_cut).eval L ∧
            B_out + outXs.length ≤ V ∧
            (∀ j (hj : j < outXs.length), memRead st'.mem (B_out + j) = outXs[j])
    obtain ⟨sEnd, hbEnd, hPost, hxIf⟩ :=
      rIfNz_execV (cond := .reg rOk)
        (K := (dwMobiusRootSteps k_cut 1 + 250) * L ^ 2 + (dwMobiusRootSteps k_cut 1 + 350) * L + dwMobiusRootSteps k_cut 1 + 3200)
        hb1 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hb1.1 _) (P := Post)
        (fun hnz t0 bt0 mt0 it0 ot0 agt0 => by
          have hv : dwJobsValidProp c_t_g c_t0_g budget xs := by
            by_contra hnv; rw [ite_eq_right hnv] at hok1; simp [RTerm.eval, hok1] at hnz
          rw [ite_eq_left hv] at hok1
          obtain ⟨hs1_0, hs1_1, hs1_7, hs1_3, hs1_4, hs1_mem, hs1_deg⟩ := hval1 hv
          obtain ⟨t1, bt1, tsl1, ht1_2, ht1_18, ht1_19, ht1_20, it1, ot1, hbOut_le, hpay_le, hBO_V, xt1⟩ :=
            progEmitAll_execV c_t_g c_t0_g k_cut hbud_L hxs_L hv bt0
              (by rw [agt0 (uReg rBIn) (by decide), hs1_0])
              (by rw [agt0 (uReg rXsL) (by decide), hs1_1])
              (by rw [agt0 (uReg rOk) (by decide), hok1])
              (by rw [agt0 (uReg rBLen) (by decide), hs1_7])
              (by rw [agt0 (uReg rWork) (by decide), hs1_3])
              (by rw [agt0 (uReg rOutB) (by decide), hs1_4])
              (by rw [mt0]; exact hs1_mem) (fun v hv' => by rw [mt0]; exact hs1_deg v hv')
          refine ⟨t1, bt1, ⟨ot1.trans (ot0.trans ho1), ?_⟩, xt1⟩
          rw [dwJobsStageRaw_of_valid hv]
          exact ⟨ht1_2, ht1_18, _, ht1_19, ht1_20, hbOut_le, hpay_le, hBO_V, tsl1⟩)
        (fun hz t0 bt0 mt0 it0 ot0 agt0 => by
          have hnv : ¬ dwJobsValidProp c_t_g c_t0_g budget xs := by
            intro hv; rw [ite_eq_left hv] at hok1; simp [RTerm.eval, hok1] at hz
          rw [ite_eq_right hnv] at hok1
          refine ⟨t0, bt0, ⟨ot0.trans ho1, ?_⟩, (ExecV.skip bt0).mono (by omega) le_rfl le_rfl⟩
          rw [dwJobsStageRaw_of_not_valid hnv]
          rw [agt0 (uReg rOk) (by decide), hok1])
    exact ⟨sEnd, hbEnd, hPost.1, hPost.2, (hx1.seq hxIf).mono (dwStepsPoly_ge_body c_t_g c_t0_g k_cut L) le_rfl le_rfl⟩

end QMC.DiamondWires.DWEvalJobsRAM
