import Mathlib.Tactic
import QMC.QMA.CslibMembership

/-!
# Length-Uniform Quantum Verifier and `PromiseQMA (2/3) (1/3)` Membership in `cslib-frontier`

Constructs the length-uniform `Cslib.Quantum.UniformVerifierFamily` over `{Hadamard, NOT, CNOT, Toffoli}`
for BOTH unit-weight antiferromagnetic Heisenberg and Quantum Max Cut on vertex-induced subgraphs
of the triangular lattice (max degree ≤ 4), and proves unconditionally:

1. `unitInducedQMCBits_mem_cslib_PromiseQMA`
2. `unitInducedHeisenbergBits_mem_cslib_PromiseQMA`
3. `unitInducedQMCCslib_mem_cslib_PromiseQMA`
4. `unitInducedHeisenbergCslib_mem_cslib_PromiseQMA`
-/

set_option maxHeartbeats 800000

namespace QMC.QMA.CslibVerifier

open scoped BigOperators
open Finset
open Cslib.Quantum Cslib.Quantum.GateCode Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM
open QMC.Spin QMC.Routing QMC.Reduction QMC.QMA QMC.QMA.CslibHardness QMC.QMA.CslibMembership

/-! ## Section 1: Shifted Reversible Circuit Evaluation, Block Preparation, and Routing -/

section QuantumBuildingBlocks

private lemma classical_target_lt {m : ℕ} {g : GateCode} (hg : g.1 = false ∧ g.WellFormed m) :
    g.2.1 < m := by
  rcases g with ⟨b, t, cs⟩
  cases b
  · exact hg.2.2.2 t (List.mem_cons_self ..)
  · cases hg.1

private lemma classical_controls_lt {m : ℕ} {g : GateCode} (hg : g.1 = false ∧ g.WellFormed m) :
    ∀ c ∈ g.2.2, c < m := by
  rcases g with ⟨b, t, cs⟩
  cases b
  · exact fun c hc => hg.2.2.2 c (List.mem_cons_of_mem _ hc)
  · cases hg.1

/-- Shifting a well-formed classical gate list by `o` yields a classical list on `N ≥ o + m`. -/
lemma isClassical_map_shift {N m o : ℕ} (h : o + m ≤ N) {gs : List GateCode}
    (hgs : GateCode.IsClassical m gs) :
    GateCode.IsClassical N (gs.map (GateCode.shift o)) := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  obtain ⟨hb, hwf⟩ := hgs g₀ hg₀
  exact ⟨hb, hwf.shift h⟩

/-- Action of a single shifted classical gate on wires inside and outside `[o, o + m)`. -/
lemma readBit_classicalStep_shift {N m o : ℕ} (h : o + m ≤ N) {g : GateCode}
    (hg : g.1 = false ∧ g.WellFormed m) (Y : Fin N → Bool) :
    (∀ c, c < o ∨ o + m ≤ c → readBit (GateCode.classicalStep (g.shift o) Y) c = readBit Y c) ∧
    (∀ p < m, readBit (GateCode.classicalStep (g.shift o) Y) (o + p) =
      readBit (GateCode.classicalStep g (Y ∘ blockEmb o h)) p) := by
  have ht : g.2.1 < m := classical_target_lt hg
  have hcs : ∀ c ∈ g.2.2, c < m := classical_controls_lt hg
  have hall : (g.2.2.map (· + o)).all (readBit Y) =
      g.2.2.all (readBit (Y ∘ blockEmb o h)) := by
    rw [List.all_map, Bool.eq_iff_iff]
    simp only [List.all_eq_true, Function.comp_apply]
    constructor
    · intro h1 c hc
      have hc' : c < m := hcs c hc
      have hlt : c + o < N := by omega
      have heq : readBit Y (c + o) = readBit (Y ∘ blockEmb o h) c := by
        rw [readBit_of_lt Y hlt, readBit_of_lt (Y ∘ blockEmb o h) hc', Function.comp_apply]
        exact congrArg Y (Fin.ext (by simp [blockEmb_apply_val]))
      exact heq ▸ h1 c hc
    · intro h1 c hc
      have hc' : c < m := hcs c hc
      have hlt : c + o < N := by omega
      have heq : readBit Y (c + o) = readBit (Y ∘ blockEmb o h) c := by
        rw [readBit_of_lt Y hlt, readBit_of_lt (Y ∘ blockEmb o h) hc', Function.comp_apply]
        exact congrArg Y (Fin.ext (by simp [blockEmb_apply_val]))
      exact heq.symm ▸ h1 c hc
  constructor
  · intro c hc
    rw [GateCode.readBit_classicalStep]
    have hne : c ≠ (g.shift o).target := by
      simp only [GateCode.shift, GateCode.target]; omega
    simp [hne]
  · intro p hp
    rw [GateCode.readBit_classicalStep, GateCode.readBit_classicalStep]
    have hlt1 : o + p < N := by omega
    have hYeq : readBit Y (o + p) = readBit (Y ∘ blockEmb o h) p := by
      rw [readBit_of_lt Y hlt1, readBit_of_lt (Y ∘ blockEmb o h) hp, Function.comp_apply]
      congr 1; apply Fin.ext; simp [blockEmb_apply_val]; omega
    have hcond : (o + p = g.2.1 + o ∧ g.2.1 + o < N) ↔ (p = g.2.1 ∧ g.2.1 < m) := by omega
    rw [hYeq]
    congr 1
    simp only [GateCode.shift, GateCode.target_mk, GateCode.controls_mk, hall, GateCode.target,
      GateCode.controls]
    congr 1
    simp [hcond]

/-- Action of a shifted classical gate list on wires inside and outside `[o, o + m)`. -/
lemma readBit_classicalRun_map_shift {N m o : ℕ} (h : o + m ≤ N) {gs : List GateCode}
    (hgs : GateCode.IsClassical m gs) (Y : Fin N → Bool) :
    (∀ c, c < o ∨ o + m ≤ c →
      readBit (GateCode.classicalRun (gs.map (GateCode.shift o)) Y) c = readBit Y c) ∧
    (∀ p < m,
      readBit (GateCode.classicalRun (gs.map (GateCode.shift o)) Y) (o + p) =
        readBit (GateCode.classicalRun gs (Y ∘ blockEmb o h)) p) := by
  induction gs generalizing Y with
  | nil =>
    refine ⟨fun _ _ => rfl, fun p hp => ?_⟩
    rw [GateCode.classicalRun_nil, List.map_nil, GateCode.classicalRun_nil,
      readBit_of_lt Y (by omega), readBit_of_lt (Y ∘ blockEmb o h) hp, Function.comp_apply]
    congr 1; apply Fin.ext; simp [blockEmb_apply_val]; omega
  | cons g gs ih =>
    obtain ⟨hg, hgs'⟩ := GateCode.IsClassical.cons.mp hgs
    have hstep := readBit_classicalStep_shift h hg Y
    have hcomp : GateCode.classicalStep (g.shift o) Y ∘ blockEmb o h =
        GateCode.classicalStep g (Y ∘ blockEmb o h) := by
      funext j
      have := hstep.2 j.val j.isLt
      rw [readBit_of_lt _ (by omega : o + j.val < N), readBit_of_lt _ j.isLt] at this
      have hfin : blockEmb o h j = ⟨o + j.val, by omega⟩ := Fin.ext (by simp [blockEmb_apply_val]; omega)
      simpa [Function.comp_apply, hfin] using this
    have hih := ih hgs' (GateCode.classicalStep (g.shift o) Y)
    rw [hcomp] at hih
    refine ⟨fun c hc => ?_, fun p hp => ?_⟩
    · simp only [List.map_cons, GateCode.classicalRun_cons]
      exact (hih.1 c hc).trans (hstep.1 c hc)
    · simp only [List.map_cons, GateCode.classicalRun_cons]
      exact hih.2 p hp

/-- Gate codes to run a compiled Boolean circuit `code` on block `[o, o + m + G + 1)` and XOR its
    output wire into target wire `tgt`. -/
def evalCircIntoCodes (o m : ℕ) (code : List (Op × List ℕ) × List ℕ) (tgt : ℕ) : List GateCode :=
  (Reversible.codes m (m + code.1.length) code.1).map (GateCode.shift o) ++
  [(false, tgt, [o + Reversible.outQubit (m + code.1.length) (code.2.getD 0 0)])]

lemma isClassical_evalCircIntoCodes {N o m tgt : ℕ} (code : List (Op × List ℕ) × List ℕ)
    (hfit : o + (m + code.1.length + 1) ≤ N) (htgt : tgt < N)
    (hdisj : tgt < o ∨ o + (m + code.1.length + 1) ≤ tgt) :
    GateCode.IsClassical N (evalCircIntoCodes o m code tgt) := by
  unfold evalCircIntoCodes
  refine GateCode.IsClassical.append.mpr ⟨isClassical_map_shift hfit
    (Reversible.isClassical_codes le_rfl (by omega)), ?_⟩
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  have hout : Reversible.outQubit (m + code.1.length) (code.2.getD 0 0) ≤ m + code.1.length :=
    Nat.min_le_left _ _
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega

/-- Exact classical action of `evalCircIntoCodes`: leaves every wire outside `[o, o + S) ∪ {tgt}`
    unchanged and XORs `evalOutput xs code.1 (code.2.getD 0 0)` into `tgt`. -/
lemma readBit_classicalRun_evalCircIntoCodes {N o m tgt : ℕ} (code : List (Op × List ℕ) × List ℕ)
    (hfit : o + (m + code.1.length + 1) ≤ N) (htgt : tgt < N)
    (hdisj : tgt < o ∨ o + (m + code.1.length + 1) ≤ tgt)
    {xs : List Bool} (hxs : xs.length = m) {Y : Fin N → Bool}
    (hblock : ∀ p < m + code.1.length + 1, readBit Y (o + p) = xs.getD p false) :
    (∀ c, (c < o ∨ o + (m + code.1.length + 1) ≤ c) → c ≠ tgt →
      readBit (GateCode.classicalRun (evalCircIntoCodes o m code tgt) Y) c = readBit Y c) ∧
    readBit (GateCode.classicalRun (evalCircIntoCodes o m code tgt) Y) tgt =
      (readBit Y tgt ^^ evalOutput xs code.1 (code.2.getD 0 0)) := by
  set G := code.1.length
  set S := m + G + 1
  set Z := GateCode.classicalRun ((Reversible.codes m (m + G) code.1).map (GateCode.shift o)) Y
  have hshift := readBit_classicalRun_map_shift (m := S) hfit
    (Reversible.isClassical_codes (W := S) (n := m) (z := m + G) (gates := code.1)
      le_rfl (by dsimp only [S]; omega)) Y
  have hYsub : ∀ p, readBit (Y ∘ blockEmb o hfit) p = xs.getD p false := by
    intro p
    by_cases hp : p < S
    · rw [readBit_of_lt _ hp, Function.comp_apply]
      have hfin : blockEmb o hfit ⟨p, hp⟩ = ⟨o + p, by omega⟩ :=
        Fin.ext (by simp [blockEmb_apply_val]; omega)
      rw [hfin, ← readBit_of_lt Y (by omega : o + p < N)]
      exact hblock p hp
    · rw [readBit_of_le _ (not_lt.mp hp), List.getD_eq_default _ _ (by omega)]
  have hrev := Reversible.readBit_classicalRun_codes (W := S) (n := m) (z := m + G)
    (gates := code.1) le_rfl (by omega) hxs hYsub
  have hout_lt : Reversible.outQubit (m + G) (code.2.getD 0 0) < S := by
    unfold Reversible.outQubit; omega
  have hZout : readBit Z (o + Reversible.outQubit (m + G) (code.2.getD 0 0)) =
      evalOutput xs code.1 (code.2.getD 0 0) := by
    rw [hshift.2 _ hout_lt, hrev, evalOutput]
    unfold Reversible.outQubit
    rcases le_or_gt (m + G) (code.2.getD 0 0) with hle | hlt
    · have hlen : (evalCode interpretation false xs code.1).length = m + G := by simp [hxs, G]
      rw [min_eq_left hle,
          List.getD_eq_default _ _ (by omega : (evalCode interpretation false xs code.1).length ≤ m + G),
          List.getD_eq_default _ _ (by omega : (evalCode interpretation false xs code.1).length ≤ code.2.getD 0 0)]
    · rw [min_eq_right hlt.le]
  have hZtgt : readBit Z tgt = readBit Y tgt := hshift.1 tgt hdisj
  unfold evalCircIntoCodes
  rw [GateCode.classicalRun_append]
  constructor
  · intro c hc hne
    simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil]
    rw [GateCode.readBit_classicalStep]
    simp only [GateCode.target_mk, hne, false_and, decide_false, Bool.false_and, Bool.xor_false]
    exact hshift.1 c hc
  · simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil]
    rw [GateCode.readBit_classicalStep]
    simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true,
      htgt, and_true, decide_true, Bool.true_and]
    rw [hZtgt, hZout]

/-- Classical codes writing `frame x` onto `[o, o + 2 * n)` (leaving `o + 2 * n` zero). -/
def copyFrameCodes (n o : ℕ) : List GateCode :=
  (List.range n).flatMap fun i => [(false, o + 2 * i, []), (false, o + 2 * i + 1, [i])]

/-- Block-1 input prep: writes `frame x ++ (c :: List.ofFn r)` onto `[o, o + 2*n + 2 + kLog n)`,
    reading `x` from `[0, n)` and `(c, r)` from `[2*n, 2*n + 1 + kLog n)`. -/
def prepBlock1Codes (n o : ℕ) : List GateCode :=
  copyFrameCodes n o ++
  [(false, o + 2 * n + 1, [2 * n])] ++
  (List.range (kLog n)).map fun j => (false, o + 2 * n + 2 + j, [2 * n + 1 + j])

/-- Block-3 input prep: writes `frame x ++ (isV :: c :: r ++ padUnary n i)` onto
    `[o, o + 2*n + 3 + kLog n + n)`. -/
def prepBlock3Codes (n o : ℕ) (isV : Bool) (i : ℕ) : List GateCode :=
  copyFrameCodes n o ++
  (if isV then [(false, o + 2 * n + 1, [])] else []) ++
  [(false, o + 2 * n + 2, [2 * n])] ++
  ((List.range (kLog n)).map fun j => (false, o + 2 * n + 3 + j, [2 * n + 1 + j])) ++
  ((List.range i).map fun j => (false, o + 2 * n + 3 + kLog n + j, []))

private lemma mem_copyFrameCodes {n o : ℕ} {g : GateCode} :
    g ∈ copyFrameCodes n o ↔
      ∃ i < n, g = (false, o + 2 * i, []) ∨ g = (false, o + 2 * i + 1, [i]) := by
  simp only [copyFrameCodes, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, eq_comm (a := g)]

private lemma nodup_copyFrameCodes (n o : ℕ) : ((copyFrameCodes n o).map fun g => g.2.1).Nodup := by
  unfold copyFrameCodes
  rw [List.map_flatMap]
  refine List.nodup_flatMap.mpr ⟨fun i _ => by simp, ?_⟩
  refine (List.nodup_range).pairwise_of_forall_ne fun i _ j _ hij => ?_
  simp only [List.Disjoint, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  omega

private lemma isClassical_copyFrameCodes {N n o : ℕ} (ho : n ≤ o) (hfit : o + 2 * n ≤ N) :
    GateCode.IsClassical N (copyFrameCodes n o) := by
  intro g hg
  obtain ⟨i, hi, rfl | rfl⟩ := mem_copyFrameCodes.mp hg
  · exact ⟨rfl, by simp, by simp, by simp; omega⟩
  · exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩

private lemma readBit_classicalRun_copyFrameCodes {N n o : ℕ} (ho : n ≤ o) (hfit : o + 2 * n ≤ N)
    {x : List Bool} (hx : x.length = n) {Y : Fin N → Bool}
    (hY0 : ∀ i < n, readBit Y i = x.getD i false)
    (hYblk : ∀ p < 2 * n + 1, readBit Y (o + p) = false) :
    (∀ c, c < o ∨ o + 2 * n ≤ c →
      readBit (GateCode.classicalRun (copyFrameCodes n o) Y) c = readBit Y c) ∧
    (∀ p < 2 * n + 1,
      readBit (GateCode.classicalRun (copyFrameCodes n o) Y) (o + p) = (frame x).getD p false) := by
  have hmem : ∀ g ∈ copyFrameCodes n o,
      readBit (GateCode.classicalRun (copyFrameCodes n o) Y) g.2.1 =
        (readBit Y g.2.1 ^^ g.2.2.all (readBit Y)) :=
    fun g hg => readBit_classicalRun_of_mem
      (fun g' hg' => by obtain ⟨i, hi, rfl | rfl⟩ := mem_copyFrameCodes.mp hg' <;> simp <;> omega)
      (nodup_copyFrameCodes n o)
      (fun g₁ hg₁ g₂ hg₂ => by
        obtain ⟨i, hi, rfl | rfl⟩ := mem_copyFrameCodes.mp hg₁ <;>
        obtain ⟨j, hj, rfl | rfl⟩ := mem_copyFrameCodes.mp hg₂ <;> simp <;> omega)
      Y hg
  have hout : ∀ c, c < o ∨ o + 2 * n ≤ c →
      readBit (GateCode.classicalRun (copyFrameCodes n o) Y) c = readBit Y c := by
    intro c hc
    refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) Y
    obtain ⟨i, hi, rfl | rfl⟩ := mem_copyFrameCodes.mp hg <;> simp <;> omega
  have hgetFrame (y : List Bool) (p : ℕ) : (frame y).getD p false =
      if p < 2 * y.length then (if p % 2 = 0 then true else y.getD (p / 2) false) else false := by
    induction y generalizing p with
    | nil => cases p <;> simp [frame_nil]
    | cons b xs ih =>
      rw [frame_cons]
      match p with
      | 0 => simp
      | 1 => simp [show (1 : ℕ) < 2 * (xs.length + 1) by omega]
      | p + 2 =>
        simp only [List.getD_cons_succ, List.length_cons, ih]
        have h1 : (p + 2 < 2 * (xs.length + 1)) ↔ (p < 2 * xs.length) := by omega
        have h2 : (p + 2) % 2 = 0 ↔ p % 2 = 0 := by omega
        have h3 : (p + 2) / 2 = p / 2 + 1 := by omega
        rw [h3, List.getD_cons_succ]
        by_cases hp : p < 2 * xs.length
        · rw [ite_eq_left (h1.mpr hp), ite_eq_left hp]
          by_cases hm : p % 2 = 0
          · rw [ite_eq_left (h2.mpr hm), ite_eq_left hm]
          · rw [ite_eq_right (mt h2.mp hm), ite_eq_right hm]
        · rw [ite_eq_right (mt h1.mp hp), ite_eq_right hp]
  refine ⟨hout, fun p hp => ?_⟩
  rw [hgetFrame x, hx]
  by_cases hp2 : p < 2 * n
  · rw [ite_eq_left hp2]
    by_cases hpar : p % 2 = 0
    · rw [ite_eq_left hpar]
      have h := hmem (false, o + 2 * (p / 2), [])
        (mem_copyFrameCodes.mpr ⟨p / 2, by omega, Or.inl rfl⟩)
      simp only [List.all_nil, Bool.xor_true] at h
      rw [show o + 2 * (p / 2) = o + p by omega, hYblk p hp] at h
      exact h
    · rw [ite_eq_right hpar]
      have h := hmem (false, o + 2 * (p / 2) + 1, [p / 2])
        (mem_copyFrameCodes.mpr ⟨p / 2, by omega, Or.inr rfl⟩)
      simp only [List.all_cons, List.all_nil, Bool.and_true] at h
      rw [show o + 2 * (p / 2) + 1 = o + p by omega, hYblk p hp, Bool.false_xor,
        hY0 (p / 2) (by omega)] at h
      exact h
  · rw [ite_eq_right hp2, hout (o + p) (Or.inr (by omega)), hYblk p hp]

private lemma isClassical_prepBlock1Codes {N n o : ℕ}
    (ho : 2 * n + 1 + kLog n ≤ o) (hfit : o + (2 * n + 2 + kLog n) ≤ N) :
    GateCode.IsClassical N (prepBlock1Codes n o) := by
  unfold prepBlock1Codes
  refine GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.append.mpr
    ⟨isClassical_copyFrameCodes (by omega) (by omega), ?_⟩, ?_⟩
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj' := List.mem_range.mp hj
    exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩

private lemma readBit_classicalRun_prepBlock1Codes {N n o : ℕ}
    (ho : 2 * n + 1 + kLog n ≤ o) (hfit : o + (2 * n + 2 + kLog n) ≤ N)
    {x : List Bool} (hx : x.length = n) (cr : Fin (1 + kLog n) → Bool) {Y : Fin N → Bool}
    (hY0 : ∀ i < n, readBit Y i = x.getD i false)
    (hYcr : ∀ j : Fin (1 + kLog n), readBit Y (2 * n + j.val) = cr j)
    (hYblk : ∀ p < 2 * n + 2 + kLog n, readBit Y (o + p) = false) :
    let xs := frame x ++ List.ofFn cr
    (∀ c, c < o ∨ o + (2 * n + 2 + kLog n) ≤ c →
      readBit (GateCode.classicalRun (prepBlock1Codes n o) Y) c = readBit Y c) ∧
    (∀ p < 2 * n + 2 + kLog n,
      readBit (GateCode.classicalRun (prepBlock1Codes n o) Y) (o + p) = xs.getD p false) := by
  intro xs
  set Y1 := GateCode.classicalRun (copyFrameCodes n o) Y
  have h1 := readBit_classicalRun_copyFrameCodes (by omega) (by omega) hx hY0
    (fun p hp => hYblk p (by omega))
  set Y2 := GateCode.classicalStep (false, o + 2 * n + 1, [2 * n]) Y1
  have hY1c : readBit Y1 (2 * n) = cr 0 := by
    rw [h1.1 (2 * n) (Or.inl (by omega))]; exact hYcr 0
  have hY2 (c : ℕ) : readBit Y2 c =
      if c = o + 2 * n + 1 then cr 0 else readBit Y1 c := by
    rw [GateCode.readBit_classicalStep]
    by_cases hc : c = o + 2 * n + 1
    · subst hc
      simp only [GateCode.target, GateCode.controls, List.all_cons, List.all_nil, Bool.and_true,
        show o + 2 * n + 1 < N by omega, and_true, decide_true, Bool.true_and, ↓reduceIte]
      rw [h1.1 (o + 2 * n + 1) (Or.inr (by omega)), show o + 2 * n + 1 = o + (2 * n + 1) by omega,
        hYblk (2 * n + 1) (by omega), Bool.false_xor, hY1c]
    · simp [GateCode.target, hc]
  let rCodes := (List.range (kLog n)).map fun j => ((false, o + 2 * n + 2 + j, [2 * n + 1 + j]) : GateCode)
  have hrOut (c : ℕ) (hc : c < o + 2 * n + 2 ∨ o + (2 * n + 2 + kLog n) ≤ c) :
      readBit (GateCode.classicalRun rCodes Y2) c = readBit Y2 c := by
    refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) Y2
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj' := List.mem_range.mp hj
    simp only [GateCode.target_mk]; omega
  have hrIn (j : ℕ) (hj : j < kLog n) :
      readBit (GateCode.classicalRun rCodes Y2) (o + 2 * n + 2 + j) = cr ⟨j + 1, by omega⟩ := by
    have hmem : ((false, o + 2 * n + 2 + j, [2 * n + 1 + j]) : GateCode) ∈ rCodes :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    have h := readBit_classicalRun_of_mem
      (fun g hg => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp ha; simp; omega)
      (by rw [List.map_map]; exact (List.nodup_range).map fun a b hab => by simpa using hab)
      (fun g₁ hg₁ g₂ hg₂ => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg₁
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg₂
        have := List.mem_range.mp ha; have := List.mem_range.mp hb; simp; omega)
      Y2 hmem
    simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true] at h
    rw [h, hY2, ite_eq_right (by omega), h1.1 _ (Or.inr (by omega)),
      show o + 2 * n + 2 + j = o + (2 * n + 2 + j) by omega, hYblk _ (by omega), Bool.false_xor,
      hY2, ite_eq_right (by omega), h1.1 _ (Or.inl (by omega)),
      show 2 * n + 1 + j = 2 * n + (j + 1) by omega]
    exact hYcr ⟨j + 1, by omega⟩
  have hrun : GateCode.classicalRun (prepBlock1Codes n o) Y = GateCode.classicalRun rCodes Y2 := by
    simp [prepBlock1Codes, GateCode.classicalRun_append, Y1, Y2, rCodes]
  rw [hrun]
  constructor
  · intro c hc
    rw [hrOut c (by omega), hY2, ite_eq_right (by omega), h1.1 c (by omega)]
  · intro p hp
    have hfl : (frame x).length = 2 * n + 1 := by rw [length_frame, hx]
    by_cases hp1 : p < 2 * n + 1
    · rw [List.getD_append _ _ _ _ (by omega), hrOut (o + p) (Or.inl (by omega)),
        hY2, ite_eq_right (by omega), h1.2 p hp1]
    · rw [List.getD_append_right _ _ _ _ (by omega), hfl]
      by_cases hp2 : p = 2 * n + 1
      · subst hp2
        rw [hrOut (o + (2 * n + 1)) (Or.inl (by omega)), hY2,
          ite_eq_left (by omega)]
        simp [List.getD_eq_getElem?_getD]
      · have hj : p - (2 * n + 2) < kLog n := by omega
        have hrew : o + p = o + 2 * n + 2 + (p - (2 * n + 2)) := by omega
        rw [hrew, hrIn (p - (2 * n + 2)) hj]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
          show p - (2 * n + 1) < 1 + kLog n by omega, ↓reduceDIte, Option.getD_some]
        congr 1; apply Fin.ext; dsimp; omega

private lemma isClassical_prepBlock3Codes {N n o : ℕ} (isV : Bool) {i : ℕ} (hi : i < n)
    (ho : 2 * n + 1 + kLog n ≤ o) (hfit : o + (2 * n + 3 + kLog n + n) ≤ N) :
    GateCode.IsClassical N (prepBlock3Codes n o isV i) := by
  unfold prepBlock3Codes
  refine GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.append.mpr
    ⟨GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.append.mpr
      ⟨isClassical_copyFrameCodes (by omega) (by omega), ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases isV
    · intro g hg; simp at hg
    · intro g hg; simp only [↓reduceIte, List.mem_singleton] at hg; subst hg
      exact ⟨rfl, by simp, by simp, by simp; omega⟩
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hj
    exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hj
    exact ⟨rfl, by simp, by simp, by simp; omega⟩

private lemma readBit_classicalRun_prepBlock3Codes {N n o : ℕ} (isV : Bool) {i : ℕ} (hi : i < n)
    (ho : 2 * n + 1 + kLog n ≤ o) (hfit : o + (2 * n + 3 + kLog n + n) ≤ N)
    {x : List Bool} (hx : x.length = n) (cr : Fin (1 + kLog n) → Bool) {Y : Fin N → Bool}
    (hY0 : ∀ a < n, readBit Y a = x.getD a false)
    (hYcr : ∀ j : Fin (1 + kLog n), readBit Y (2 * n + j.val) = cr j)
    (hYblk : ∀ p < 2 * n + 3 + kLog n + n, readBit Y (o + p) = false) :
    let xs := frame x ++ (isV :: (List.ofFn cr ++ (List.replicate i true ++ List.replicate (n - i) false)))
    (∀ c, c < o ∨ o + (2 * n + 3 + kLog n + n) ≤ c →
      readBit (GateCode.classicalRun (prepBlock3Codes n o isV i) Y) c = readBit Y c) ∧
    (∀ p < 2 * n + 3 + kLog n + n,
      readBit (GateCode.classicalRun (prepBlock3Codes n o isV i) Y) (o + p) = xs.getD p false) := by
  intro xs
  set Y1 := GateCode.classicalRun (copyFrameCodes n o) Y
  have h1 := readBit_classicalRun_copyFrameCodes (by omega) (by omega) hx hY0
    (fun p hp => hYblk p (by omega))
  set Y2 := GateCode.classicalRun (if isV then [(false, o + 2 * n + 1, [])] else []) Y1
  have hY2 (c : ℕ) : readBit Y2 c = if c = o + 2 * n + 1 then isV else readBit Y1 c := by
    cases isV
    · simp only [Y2, Bool.false_eq_true, ↓reduceIte, GateCode.classicalRun_nil]
      by_cases hc : c = o + 2 * n + 1
      · subst hc; rw [h1.1 _ (Or.inr (by omega)), show o + 2 * n + 1 = o + (2 * n + 1) by omega,
          hYblk (2 * n + 1) (by omega), ite_eq_left rfl]
      · simp [hc]
    · simp only [Y2, ↓reduceIte, GateCode.classicalRun_cons, GateCode.classicalRun_nil]
      rw [GateCode.readBit_classicalStep]
      by_cases hc : c = o + 2 * n + 1
      · subst hc
        simp only [GateCode.target, GateCode.controls, List.all_nil,
          show o + 2 * n + 1 < N by omega, and_true, decide_true, Bool.and_true, ↓reduceIte]
        rw [h1.1 _ (Or.inr (by omega)), show o + 2 * n + 1 = o + (2 * n + 1) by omega,
          hYblk (2 * n + 1) (by omega)]; rfl
      · simp [GateCode.target, hc]
  set Y3 := GateCode.classicalStep (false, o + 2 * n + 2, [2 * n]) Y2
  have hY3 (c : ℕ) : readBit Y3 c = if c = o + 2 * n + 2 then cr 0 else readBit Y2 c := by
    rw [GateCode.readBit_classicalStep]
    by_cases hc : c = o + 2 * n + 2
    · subst hc
      simp only [GateCode.target, GateCode.controls, List.all_cons, List.all_nil, Bool.and_true,
        show o + 2 * n + 2 < N by omega, and_true, decide_true, Bool.true_and, ↓reduceIte]
      rw [hY2, ite_eq_right (by omega), h1.1 _ (Or.inr (by omega)),
        show o + 2 * n + 2 = o + (2 * n + 2) by omega, hYblk (2 * n + 2) (by omega), Bool.false_xor,
        hY2, ite_eq_right (by omega), h1.1 _ (Or.inl (by omega))]
      exact hYcr 0
    · simp [GateCode.target, hc]
  let rCodes := (List.range (kLog n)).map fun j => ((false, o + 2 * n + 3 + j, [2 * n + 1 + j]) : GateCode)
  set Y4 := GateCode.classicalRun rCodes Y3
  have hY4out (c : ℕ) (hc : c < o + 2 * n + 3 ∨ o + (2 * n + 3 + kLog n) ≤ c) :
      readBit Y4 c = readBit Y3 c := by
    refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) Y3
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hj; simp only [GateCode.target_mk]; omega
  have hY4in (j : ℕ) (hj : j < kLog n) : readBit Y4 (o + 2 * n + 3 + j) = cr ⟨j + 1, by omega⟩ := by
    have hmem : ((false, o + 2 * n + 3 + j, [2 * n + 1 + j]) : GateCode) ∈ rCodes :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    have h := readBit_classicalRun_of_mem
      (fun g hg => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp ha; simp; omega)
      (by rw [List.map_map]; exact (List.nodup_range).map fun a b hab => by simpa using hab)
      (fun g₁ hg₁ g₂ hg₂ => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg₁
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg₂
        have := List.mem_range.mp ha; have := List.mem_range.mp hb; simp; omega)
      Y3 hmem
    simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true] at h
    rw [h, hY3, ite_eq_right (by omega), hY2, ite_eq_right (by omega), h1.1 _ (Or.inr (by omega)),
      show o + 2 * n + 3 + j = o + (2 * n + 3 + j) by omega, hYblk _ (by omega), Bool.false_xor,
      hY3, ite_eq_right (by omega), hY2, ite_eq_right (by omega), h1.1 _ (Or.inl (by omega)),
      show 2 * n + 1 + j = 2 * n + (j + 1) by omega]
    exact hYcr ⟨j + 1, by omega⟩
  let iCodes := (List.range i).map fun j => ((false, o + 2 * n + 3 + kLog n + j, []) : GateCode)
  have hY5out (c : ℕ) (hc : c < o + 2 * n + 3 + kLog n ∨ o + (2 * n + 3 + kLog n + i) ≤ c) :
      readBit (GateCode.classicalRun iCodes Y4) c = readBit Y4 c := by
    refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) Y4
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hj; simp only [GateCode.target_mk]; omega
  have hY5in (j : ℕ) (hj : j < i) :
      readBit (GateCode.classicalRun iCodes Y4) (o + 2 * n + 3 + kLog n + j) = true := by
    have hmem : ((false, o + 2 * n + 3 + kLog n + j, []) : GateCode) ∈ iCodes :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    have h := readBit_classicalRun_of_mem
      (fun g hg => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp ha; simp; omega)
      (by rw [List.map_map]; exact (List.nodup_range).map fun a b hab => by simpa using hab)
      (fun g₁ _ g₂ hg₂ => by obtain ⟨b, _, rfl⟩ := List.mem_map.mp hg₂; simp)
      Y4 hmem
    simp only [GateCode.target_mk, GateCode.controls_mk, List.all_nil, Bool.xor_true] at h
    rw [h, hY4out _ (Or.inr (by omega)), hY3, ite_eq_right (by omega), hY2, ite_eq_right (by omega),
      h1.1 _ (Or.inr (by omega)),
      show o + 2 * n + 3 + kLog n + j = o + (2 * n + 3 + kLog n + j) by omega,
      hYblk _ (by omega)]
    rfl
  have hrun : GateCode.classicalRun (prepBlock3Codes n o isV i) Y =
      GateCode.classicalRun iCodes Y4 := by
    simp [prepBlock3Codes, GateCode.classicalRun_append, Y1, Y2, Y3, Y4, rCodes, iCodes]
  rw [hrun]
  constructor
  · intro c hc
    rw [hY5out c (by omega), hY4out c (by omega), hY3, ite_eq_right (by omega),
      hY2, ite_eq_right (by omega), h1.1 c (by omega)]
  · intro p hp
    have hfl : (frame x).length = 2 * n + 1 := by rw [length_frame, hx]
    by_cases hp1 : p < 2 * n + 1
    · rw [List.getD_append _ _ _ _ (by omega), hY5out (o + p) (Or.inl (by omega)),
        hY4out (o + p) (Or.inl (by omega)), hY3, ite_eq_right (by omega),
        hY2, ite_eq_right (by omega), h1.2 p hp1]
    · rw [List.getD_append_right _ _ _ _ (by omega), hfl]
      by_cases hp2 : p = 2 * n + 1
      · subst hp2
        rw [hY5out (o + (2 * n + 1)) (Or.inl (by omega)), hY4out _ (Or.inl (by omega)),
          hY3, ite_eq_right (by omega), hY2, ite_eq_left (by omega)]
        simp
      · rw [show p - (2 * n + 1) = (p - (2 * n + 2)) + 1 by omega, List.getD_cons_succ]
        by_cases hp3 : p = 2 * n + 2
        · subst hp3
          rw [hY5out (o + (2 * n + 2)) (Or.inl (by omega)), hY4out _ (Or.inl (by omega)),
            hY3, ite_eq_left (by omega)]
          simp [List.getD_eq_getElem?_getD]
        · by_cases hp4 : p < 2 * n + 3 + kLog n
          · have hj : p - (2 * n + 3) < kLog n := by omega
            have hrew : o + p = o + 2 * n + 3 + (p - (2 * n + 3)) := by omega
            rw [hY5out (o + p) (Or.inl (by omega)), hrew, hY4in _ hj]
            rw [List.getD_append _ _ _ _ (by simp; omega)]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
              show p - (2 * n + 2) < 1 + kLog n by omega, ↓reduceDIte, Option.getD_some]
            congr 1; apply Fin.ext; dsimp; omega
          · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
            simp only [List.length_ofFn]
            let idx := p - (2 * n + 3 + kLog n)
            have hidx_eq : p - (2 * n + 2) - (1 + kLog n) = idx := by omega
            rw [hidx_eq]
            by_cases hji : idx < i
            · have hrew : o + p = o + 2 * n + 3 + kLog n + idx := by omega
              rw [hrew, hY5in idx hji]
              rw [List.getD_append _ _ _ _ (by simp; omega)]
              simp [List.getD_eq_getElem?_getD, hji]
            · rw [hY5out (o + p) (Or.inr (by omega)), hY4out (o + p) (Or.inr (by omega)),
                hY3, ite_eq_right (by omega), hY2, ite_eq_right (by omega),
                h1.1 (o + p) (Or.inr (by omega)), hYblk p hp]
              rw [List.getD_append_right _ _ _ _ (by simp; omega)]
              simp [List.getD_eq_getElem?_getD]

/-- Routing Toffoli gates: for each `i < n`, swaps witness qubit `n + i` into `tgt` (when `tgt`
    starts `false`) controlled on `selBase + i`. -/
def routeCodes (n selBase tgt : ℕ) : List GateCode :=
  (List.range n).flatMap fun i =>
    [(false, tgt, [selBase + i, n + i]), (false, n + i, [selBase + i, tgt])]

lemma isClassical_routeCodes {N n selBase tgt : ℕ}
    (hsel : 2 * n ≤ selBase) (htgt : 2 * n ≤ tgt) (hne : tgt < selBase ∨ selBase + n ≤ tgt)
    (htgtN : tgt < N) (hselN : selBase + n ≤ N) :
    GateCode.IsClassical N (routeCodes n selBase tgt) := by
  intro g hg
  obtain ⟨i, hi, hg'⟩ := List.mem_flatMap.mp hg
  have hi' := List.mem_range.mp hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
  rcases hg' with rfl | rfl <;> exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩

/-- Exact classical action of `routeCodes` when `sel` is all-zero or one-hot at `u < n`. -/
lemma classicalRun_routeCodes_zero {N n selBase tgt : ℕ}
    (hsel : 2 * n ≤ selBase) (htgt : 2 * n ≤ tgt) (hne : tgt < selBase ∨ selBase + n ≤ tgt)
    (Y : Fin N → Bool) (hzero : ∀ i < n, readBit Y (selBase + i) = false) :
    GateCode.classicalRun (routeCodes n selBase tgt) Y = Y := by
  have hgen : ∀ m ≤ n,
      GateCode.classicalRun ((List.range m).flatMap fun i =>
        [(false, tgt, [selBase + i, n + i]), (false, n + i, [selBase + i, tgt])]) Y = Y := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, GateCode.classicalRun_append, ih (by omega)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        GateCode.classicalRun_cons, GateCode.classicalRun_nil]
      have h1 : GateCode.classicalStep (false, tgt, [selBase + m, n + m]) Y = Y := by
        refine funext_readBit fun c => ?_
        rw [GateCode.readBit_classicalStep]
        simp [GateCode.controls, hzero m (by omega)]
      rw [h1]
      refine funext_readBit fun c => ?_
      rw [GateCode.readBit_classicalStep]
      simp [GateCode.controls, hzero m (by omega)]
  exact hgen n le_rfl

lemma classicalRun_routeCodes_oneHot {N n selBase tgt u : ℕ}
    (hsel : 2 * n ≤ selBase) (htgt : 2 * n ≤ tgt) (hne : tgt < selBase ∨ selBase + n ≤ tgt)
    (htgtN : tgt < N) (hu : u < n) (Y : Fin N → Bool)
    (hYtgt : readBit Y tgt = false)
    (hhot : ∀ i < n, readBit Y (selBase + i) = decide (i = u)) :
    ∀ c, readBit (GateCode.classicalRun (routeCodes n selBase tgt) Y) c =
      if c = tgt then readBit Y (n + u)
      else if c = n + u then false
      else readBit Y c := by
  have hgen : ∀ m ≤ n, ∀ c,
      readBit (GateCode.classicalRun ((List.range m).flatMap fun i =>
        [(false, tgt, [selBase + i, n + i]), (false, n + i, [selBase + i, tgt])]) Y) c =
      if u < m then
        (if c = tgt then readBit Y (n + u) else if c = n + u then false else readBit Y c)
      else readBit Y c := by
    intro m hm
    induction m with
    | zero => intro c; simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, GateCode.classicalRun_append]
      set Z := GateCode.classicalRun ((List.range m).flatMap fun i =>
        [(false, tgt, [selBase + i, n + i]), (false, n + i, [selBase + i, tgt])]) Y
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        GateCode.classicalRun_cons, GateCode.classicalRun_nil]
      have hZsel : readBit Z (selBase + m) = decide (m = u) := by
        rw [ih (by omega) (selBase + m)]
        split_ifs <;> try omega
        · exact hhot m (by omega)
        · exact hhot m (by omega)
      by_cases hmu : m = u
      · subst hmu
        have hZeq : ∀ c, readBit Z c = readBit Y c := fun c => by
          rw [ih (by omega) c]; simp
        set Z1 := GateCode.classicalStep (false, tgt, [selBase + m, n + m]) Z
        have hZ1 (c : ℕ) : readBit Z1 c =
            if c = tgt then readBit Y (n + m) else readBit Y c := by
          rw [GateCode.readBit_classicalStep]
          by_cases hc : c = tgt
          · subst hc
            simp only [GateCode.target, GateCode.controls, List.all_cons, List.all_nil, Bool.and_true,
              htgtN, and_true, decide_true, Bool.true_and, ↓reduceIte, hZeq, hYtgt, Bool.false_xor]
            rw [hhot m (by omega)]; simp
          · simp [GateCode.target, hc, hZeq]
        intro c
        rw [GateCode.readBit_classicalStep]
        have hnmN : n + m < N := by omega
        by_cases hc : c = n + m
        · subst hc
          simp only [GateCode.target, GateCode.controls, List.all_cons, List.all_nil, Bool.and_true,
            hnmN, and_true, decide_true, Bool.true_and, ↓reduceIte, hZ1,
            show n + m ≠ tgt by omega, show selBase + m ≠ tgt by omega,
            show m < m + 1 by omega]
          rw [hhot m (by omega)]; simp
        · simp only [GateCode.target, hc, false_and, decide_false, Bool.false_and, Bool.xor_false,
            hZ1, show m < m + 1 by omega, ↓reduceIte]
      · have hZselF : readBit Z (selBase + m) = false := by simp [hZsel, hmu]
        have h1 : GateCode.classicalStep (false, tgt, [selBase + m, n + m]) Z = Z := by
          refine funext_readBit fun c => ?_
          rw [GateCode.readBit_classicalStep]; simp [GateCode.controls, hZselF]
        have h2 : GateCode.classicalStep (false, n + m, [selBase + m, tgt]) Z = Z := by
          refine funext_readBit fun c => ?_
          rw [GateCode.readBit_classicalStep]; simp [GateCode.controls, hZselF]
        intro c
        rw [h1, h2, ih (by omega) c]
        have hiff : u < m + 1 ↔ u < m := by omega
        rw [if_congr hiff rfl rfl]
  intro c
  simpa [routeCodes, hu] using hgen n le_rfl c

end QuantumBuildingBlocks

/-! ## Section 2: Construction of the Single-Copy Length-Uniform `UniformVerifierFamily` -/

/-- Generic 3-oracle specification for a length-uniform edge-test `UniformVerifierFamily`. -/
structure VerifierOracle where
  doTest : List Bool × List Bool → Bool
  biasAcc : List Bool × List Bool → Bool
  endpoint : List Bool × List Bool → Bool
  hDoTest : ComputableInPolyTime doTest (encPair encBits encBits) encBool
  hBiasAcc : ComputableInPolyTime biasAcc (encPair encBits encBits) encBool
  hEndpoint : ComputableInPolyTime endpoint (encPair encBits encBits) encBool

/-- The `RawTriInstance` oracle for `isHeis : Bool`. -/
def rawVerifierOracle (isHeis : Bool) : VerifierOracle where
  doTest := doTestFn isHeis
  biasAcc := biasAccFn isHeis
  endpoint := endpointFn isHeis
  hDoTest := computableInPolyTime_doTestFn isHeis
  hBiasAcc := computableInPolyTime_biasAccFn isHeis
  hEndpoint := computableInPolyTime_endpointFn isHeis

section SingleCopyVerifier

/-- Fixed uniform circuit families compiled once for `O ∈ {false, true}` via
    `CircuitValue.exists_uniformCircuits`. -/
noncomputable def doTestCircuits (O : VerifierOracle) : (m : ℕ) → Circuit signature m 1 :=
  (CircuitValue.exists_uniformCircuits (O.hDoTest)).choose

lemma computableInPolyTime_doTestCircuits (O : VerifierOracle) :
    ComputableInPolyTime (fun m => (doTestCircuits O m).code) encUnary encCode :=
  (CircuitValue.exists_uniformCircuits (O.hDoTest)).choose_spec.1

lemma eval_doTestCircuits (O : VerifierOracle) (x rest : List Bool) :
    (doTestCircuits O (encPair encBits encBits (x, rest)).length).eval interpretation
        (fun i => (encPair encBits encBits (x, rest))[i]) 0 =
      O.doTest (x, rest) :=
  (CircuitValue.exists_uniformCircuits (O.hDoTest)).choose_spec.2 (x, rest)

noncomputable def biasAccCircuits (O : VerifierOracle) : (m : ℕ) → Circuit signature m 1 :=
  (CircuitValue.exists_uniformCircuits (O.hBiasAcc)).choose

lemma computableInPolyTime_biasAccCircuits (O : VerifierOracle) :
    ComputableInPolyTime (fun m => (biasAccCircuits O m).code) encUnary encCode :=
  (CircuitValue.exists_uniformCircuits (O.hBiasAcc)).choose_spec.1

lemma eval_biasAccCircuits (O : VerifierOracle) (x rest : List Bool) :
    (biasAccCircuits O (encPair encBits encBits (x, rest)).length).eval interpretation
        (fun i => (encPair encBits encBits (x, rest))[i]) 0 =
      O.biasAcc (x, rest) :=
  (CircuitValue.exists_uniformCircuits (O.hBiasAcc)).choose_spec.2 (x, rest)

noncomputable def endpointCircuits (O : VerifierOracle) : (m : ℕ) → Circuit signature m 1 :=
  (CircuitValue.exists_uniformCircuits (O.hEndpoint)).choose

lemma computableInPolyTime_endpointCircuits (O : VerifierOracle) :
    ComputableInPolyTime (fun m => (endpointCircuits O m).code) encUnary encCode :=
  (CircuitValue.exists_uniformCircuits (O.hEndpoint)).choose_spec.1

lemma eval_endpointCircuits (O : VerifierOracle) (x rest : List Bool) :
    (endpointCircuits O (encPair encBits encBits (x, rest)).length).eval interpretation
        (fun i => (encPair encBits encBits (x, rest))[i]) 0 =
      O.endpoint (x, rest) :=
  (CircuitValue.exists_uniformCircuits (O.hEndpoint)).choose_spec.2 (x, rest)

-- Wire layout functions of input length `n`
def mIn1 (n : ℕ) : ℕ := 2 * n + 2 + kLog n
def mIn3 (n : ℕ) : ℕ := 2 * n + 3 + kLog n + n

def wCoin (n : ℕ) : ℕ := 2 * n
def wRand (n : ℕ) : ℕ := 2 * n + 1
def wA (n : ℕ) : ℕ := 2 * n + 1 + kLog n
def wB (n : ℕ) : ℕ := 2 * n + 2 + kLog n
def wDoTest (n : ℕ) : ℕ := 2 * n + 3 + kLog n
def wBiasAcc (n : ℕ) : ℕ := 2 * n + 4 + kLog n
def wSinglet (n : ℕ) : ℕ := 2 * n + 5 + kLog n
def wOut (n : ℕ) : ℕ := 2 * n + 6 + kLog n
def wSelU (n : ℕ) : ℕ := 2 * n + 7 + kLog n
def wSelV (n : ℕ) : ℕ := 3 * n + 7 + kLog n
def wWork0 (n : ℕ) : ℕ := 4 * n + 7 + kLog n

noncomputable def blkSz1 (O : VerifierOracle) (n : ℕ) : ℕ :=
  mIn1 n + (doTestCircuits O (mIn1 n)).code.1.length + 1
noncomputable def blkSz2 (O : VerifierOracle) (n : ℕ) : ℕ :=
  mIn1 n + (biasAccCircuits O (mIn1 n)).code.1.length + 1
noncomputable def blkSz3 (O : VerifierOracle) (n : ℕ) : ℕ :=
  mIn3 n + (endpointCircuits O (mIn3 n)).code.1.length + 1

noncomputable def wBlk1 (n : ℕ) : ℕ := wWork0 n
noncomputable def wBlk2 (O : VerifierOracle) (n : ℕ) : ℕ := wWork0 n + blkSz1 O n
noncomputable def wBlkU (O : VerifierOracle) (n i : ℕ) : ℕ :=
  wWork0 n + blkSz1 O n + blkSz2 O n + i * blkSz3 O n
noncomputable def wBlkV (O : VerifierOracle) (n i : ℕ) : ℕ :=
  wWork0 n + blkSz1 O n + blkSz2 O n + (n + i) * blkSz3 O n

noncomputable def singleWidth (O : VerifierOracle) (n : ℕ) : ℕ :=
  wWork0 n + blkSz1 O n + blkSz2 O n + 2 * n * blkSz3 O n

/-- Stage 2 (classical pre-Hadamard): compute `doTest`, `biasAcc`, `selU[0..n-1]`, `selV[0..n-1]`,
    route selected witness qubits into `(wA, wB)`, and apply Bell `CNOT(wA, wB)`. -/
noncomputable def classicalPreCodes (O : VerifierOracle) (n : ℕ) : List GateCode :=
  prepBlock1Codes n (wBlk1 n) ++
  evalCircIntoCodes (wBlk1 n) (mIn1 n) (doTestCircuits O (mIn1 n)).code (wDoTest n) ++
  prepBlock1Codes n (wBlk2 O n) ++
  evalCircIntoCodes (wBlk2 O n) (mIn1 n) (biasAccCircuits O (mIn1 n)).code (wBiasAcc n) ++
  ((List.range n).flatMap fun i =>
    prepBlock3Codes n (wBlkU O n i) false i ++
    evalCircIntoCodes (wBlkU O n i) (mIn3 n) (endpointCircuits O (mIn3 n)).code (wSelU n + i)) ++
  ((List.range n).flatMap fun i =>
    prepBlock3Codes n (wBlkV O n i) true i ++
    evalCircIntoCodes (wBlkV O n i) (mIn3 n) (endpointCircuits O (mIn3 n)).code (wSelV n + i)) ++
  routeCodes n (wSelU n) (wA n) ++
  routeCodes n (wSelV n) (wB n) ++
  [(false, wB n, [wA n])]

/-- Stage 4 (classical post-Hadamard): check `a ∧ b`, gate with `doTest`, combine with `biasAcc`,
    and swap `wOut` into qubit `0`. -/
def classicalPostCodes (n : ℕ) : List GateCode :=
  [(false, wSinglet n, [wA n, wB n]),
   (false, wOut n, [wDoTest n, wSinglet n]),
   (false, wOut n, [wBiasAcc n])] ++
  GateCode.swapCodes (wOut n)

/-- Full single-copy gate sequence: Hadamard coins → classical pre → single `H(wA)` → classical post. -/
noncomputable def singleGates (O : VerifierOracle) (n : ℕ) : List GateCode :=
  hadamardCodes (wCoin n) (1 + kLog n) ++
  classicalPreCodes O n ++
  [(true, wA n, [])] ++
  classicalPostCodes n

lemma isClassical_classicalPreCodes (O : VerifierOracle) (n : ℕ) :
    GateCode.IsClassical (singleWidth O n) (classicalPreCodes O n) := by
  unfold classicalPreCodes
  have h1 : wBlk1 n + blkSz1 O n ≤ singleWidth O n := by
    unfold wBlk1 singleWidth; omega
  have h2 : wBlk2 O n + blkSz2 O n ≤ singleWidth O n := by
    unfold wBlk2 singleWidth; omega
  have hU : ∀ i < n, wBlkU O n i + blkSz3 O n ≤ singleWidth O n := by
    intro i hi; unfold wBlkU singleWidth
    have hmul : (i + 1) * blkSz3 O n ≤ 2 * n * blkSz3 O n :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hV : ∀ i < n, wBlkV O n i + blkSz3 O n ≤ singleWidth O n := by
    intro i hi; unfold wBlkV singleWidth
    have hmul : (n + i + 1) * blkSz3 O n ≤ 2 * n * blkSz3 O n :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  repeat rw [GateCode.IsClassical.append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact isClassical_prepBlock1Codes (by unfold wBlk1 wWork0; omega)
      (by unfold blkSz1 mIn1 at h1; omega)
  · exact isClassical_evalCircIntoCodes _ (by unfold blkSz1 at h1; exact h1)
      (by simp only [wDoTest, singleWidth, wWork0]; omega)
      (Or.inl (by simp only [wDoTest, wBlk1, wWork0]; omega))
  · exact isClassical_prepBlock1Codes (by simp only [wBlk2, wWork0]; omega)
      (by unfold blkSz2 mIn1 at h2; omega)
  · exact isClassical_evalCircIntoCodes _ (by unfold blkSz2 at h2; exact h2)
      (by simp only [wBiasAcc, singleWidth, wWork0]; omega)
      (Or.inl (by simp only [wBiasAcc, wBlk2, wWork0]; omega))
  · refine GateCode.IsClassical.flatMap fun i hi => ?_
    have hi' := List.mem_range.mp hi
    have hUi := hU i hi'
    refine GateCode.IsClassical.append.mpr ⟨?_, ?_⟩
    · exact isClassical_prepBlock3Codes false hi' (by simp only [wBlkU, wWork0]; omega)
        (by unfold blkSz3 mIn3 at hUi; omega)
    · exact isClassical_evalCircIntoCodes _ (by unfold blkSz3 at hUi; exact hUi)
        (by simp only [wSelU, singleWidth, wWork0]; omega)
        (Or.inl (by simp only [wSelU, wBlkU, wWork0]; omega))
  · refine GateCode.IsClassical.flatMap fun i hi => ?_
    have hi' := List.mem_range.mp hi
    have hVi := hV i hi'
    refine GateCode.IsClassical.append.mpr ⟨?_, ?_⟩
    · exact isClassical_prepBlock3Codes true hi' (by simp only [wBlkV, wWork0]; omega)
        (by unfold blkSz3 mIn3 at hVi; omega)
    · exact isClassical_evalCircIntoCodes _ (by unfold blkSz3 at hVi; exact hVi)
        (by simp only [wSelV, singleWidth, wWork0]; omega)
        (Or.inl (by simp only [wSelV, wBlkV, wWork0]; omega))
  · exact isClassical_routeCodes (by unfold wSelU; omega) (by unfold wA; omega)
      (Or.inl (by unfold wA wSelU; omega))
      (by simp only [wA, singleWidth, wWork0]; omega) (by simp only [wSelU, singleWidth, wWork0]; omega)
  · exact isClassical_routeCodes (by unfold wSelV; omega) (by unfold wB; omega)
      (Or.inl (by unfold wB wSelV; omega))
      (by simp only [wB, singleWidth, wWork0]; omega) (by simp only [wSelV, singleWidth, wWork0]; omega)
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact ⟨rfl, by simp, by simp [wA, wB], by simp [wA, wB, singleWidth, wWork0]; omega⟩

lemma isClassical_classicalPostCodes (O : VerifierOracle) (n : ℕ) :
    GateCode.IsClassical (singleWidth O n) (classicalPostCodes n) := by
  unfold classicalPostCodes
  refine GateCode.IsClassical.append.mpr ⟨?_, GateCode.isClassical_swapCodes
    (by unfold wOut; omega) (by simp only [wOut, singleWidth, wWork0]; omega)⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ⟨rfl, by simp, by simp [wSinglet, wA, wB],
      by simp [wSinglet, wA, wB, singleWidth, wWork0]; omega⟩
  · exact ⟨rfl, by simp, by simp [wOut, wDoTest, wSinglet],
      by simp [wOut, wDoTest, wSinglet, singleWidth, wWork0]; omega⟩
  · exact ⟨rfl, by simp, by simp [wOut, wBiasAcc],
      by simp [wOut, wBiasAcc, singleWidth, wWork0]; omega⟩

-- Fast reusable polynomial-time helpers for constructing `GateCode` lists (avoids heavy `fun_prop`)
private lemma computableInPolyTime_gate0 :
    ComputableInPolyTime (fun w : ℕ => ((false, w, []) : GateCode)) encUnary encGateCode := by
  exact (ComputableInPolyTime.const false).prod
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const []))

private lemma computableInPolyTime_gate1 :
    ComputableInPolyTime (fun p : ℕ × ℕ => ((false, p.1, [p.2]) : GateCode))
      (encPair encUnary encUnary) encGateCode := by
  have hp1 := ComputableInPolyTime.fst encUnary encUnary
  have hp2 := ComputableInPolyTime.snd encUnary encUnary
  have hcons : ComputableInPolyTime (fun p : ℕ × ℕ => [p.2])
      (encPair encUnary encUnary) (encList encUnary) :=
    (ComputableInPolyTime.cons encUnary).comp (hp2.prod (ComputableInPolyTime.const []))
  exact (ComputableInPolyTime.const false).prod (hp1.prod hcons)

private lemma computableInPolyTime_gate2 :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => ((false, p.1, [p.2.1, p.2.2]) : GateCode))
      (encPair encUnary (encPair encUnary encUnary)) encGateCode := by
  have hp1 := ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)
  have hp2 := ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)
  have h21 := (ComputableInPolyTime.fst encUnary encUnary).comp hp2
  have h22 := (ComputableInPolyTime.snd encUnary encUnary).comp hp2
  have hl2 : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => [p.2.2])
      (encPair encUnary (encPair encUnary encUnary)) (encList encUnary) :=
    (ComputableInPolyTime.cons encUnary).comp (h22.prod (ComputableInPolyTime.const []))
  have hl12 : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => [p.2.1, p.2.2])
      (encPair encUnary (encPair encUnary encUnary)) (encList encUnary) :=
    (ComputableInPolyTime.cons encUnary).comp (h21.prod hl2)
  exact (ComputableInPolyTime.const false).prod (hp1.prod hl12)

private lemma computableInPolyTime_singletonGate :
    ComputableInPolyTime (fun g : GateCode => [g]) encGateCode (encList encGateCode) :=
  (ComputableInPolyTime.cons encGateCode).comp
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const []))

-- Polynomial-time computability of `singleWidth` and `singleGates`
private lemma computableInPolyTime_evalCircIntoCodes {γ : Type} {enc : γ ↪ List Bool}
    {o m tgt : γ → ℕ} {code : γ → List (Op × List ℕ) × List ℕ}
    (ho : ComputableInPolyTime o enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hcode : ComputableInPolyTime code enc encCode) (htgt : ComputableInPolyTime tgt enc encUnary) :
    ComputableInPolyTime (fun c => evalCircIntoCodes (o c) (m c) (code c) (tgt c)) enc
      (encList encGateCode) := by
  have hgates : ComputableInPolyTime (fun c => (code c).1) enc (encList encGate) := hcode.fst'
  have hglen : ComputableInPolyTime (fun c => (code c).1.length) enc encUnary :=
    (ComputableInPolyTime.length encGate).comp hgates
  have hz : ComputableInPolyTime (fun c => m c + (code c).1.length) enc encUnary :=
    ComputableInPolyTime.unary_add.comp (hm.prod hglen)
  have hrev := Reversible.computableInPolyTime_codes hm hz hgates
  have hshift : ComputableInPolyTime (fun q : γ × GateCode => q.2.shift (o q.1))
      (encPair enc encGateCode) encGateCode := by
    have h1 : ComputableInPolyTime (fun q : γ × GateCode => o q.1) (encPair enc encGateCode) encUnary :=
      ho.comp (ComputableInPolyTime.fst enc encGateCode)
    have h2 : ComputableInPolyTime (fun q : γ × GateCode => q.2) (encPair enc encGateCode) encGateCode :=
      ComputableInPolyTime.snd enc encGateCode
    have h21 : ComputableInPolyTime (fun q : γ × GateCode => q.2.1) (encPair enc encGateCode) encBool :=
      h2.fst'
    have h221 : ComputableInPolyTime (fun q : γ × GateCode => q.2.2.1) (encPair enc encGateCode) encUnary :=
      h2.snd'.fst'
    have h222 : ComputableInPolyTime (fun q : γ × GateCode => q.2.2.2) (encPair enc encGateCode) (encList encUnary) :=
      h2.snd'.snd'
    have htgt' : ComputableInPolyTime (fun q : γ × GateCode => q.2.2.1 + o q.1) (encPair enc encGateCode) encUnary :=
      ComputableInPolyTime.unary_add.comp (h221.prod h1)
    have hadd : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 + p.1) (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.fst _ _))
    have hctrls' : ComputableInPolyTime (fun q : γ × GateCode => q.2.2.2.map (· + o q.1))
        (encPair enc encGateCode) (encList encUnary) :=
      ComputableInPolyTime.mapWith (encA := encUnary) (encB := encUnary) hadd h1 h222
    exact h21.prod (htgt'.prod hctrls')
  have hmap : ComputableInPolyTime
      (fun c => (Reversible.codes (m c) (m c + (code c).1.length) (code c).1).map (GateCode.shift (o c)))
      enc (encList encGateCode) :=
    ComputableInPolyTime.mapWith (encA := encGateCode) (encB := encGateCode)
      (par := id) (list := fun c => Reversible.codes (m c) (m c + (code c).1.length) (code c).1)
      (f := fun q => q.2.shift (o q.1)) hshift ComputableInPolyTime.id' hrev
  have hout : ComputableInPolyTime
      (fun c => o c + Reversible.outQubit (m c + (code c).1.length) ((code c).2.getD 0 0))
      enc encUnary := by
    have ho0 : ComputableInPolyTime (fun c => (code c).2.getD 0 0) enc encNat :=
      (computableInPolyTime_listGetD encNat 0).comp (hcode.snd'.prod (ComputableInPolyTime.const 0))
    have hmin : ComputableInPolyTime (fun c => min (m c + (code c).1.length) ((code c).2.getD 0 0))
        enc encUnary := ComputableInPolyTime.binary_min_unary' hz ho0
    exact ComputableInPolyTime.unary_add.comp (ho.prod hmin)
  have htail : ComputableInPolyTime
      (fun c => [((false, tgt c, [o c + Reversible.outQubit (m c + (code c).1.length) ((code c).2.getD 0 0)]) : GateCode)])
      enc (encList encGateCode) :=
    computableInPolyTime_singletonGate.comp (computableInPolyTime_gate1.comp (htgt.prod hout))
  exact (ComputableInPolyTime.listAppend encGateCode).comp (hmap.prod htail)

private lemma computableInPolyTime_blkSz (O : VerifierOracle) :
    ComputableInPolyTime (blkSz1 O) encUnary encUnary ∧
    ComputableInPolyTime (blkSz2 O) encUnary encUnary ∧
    ComputableInPolyTime (blkSz3 O) encUnary encUnary := by
  have hk := computableInPolyTime_kLog
  have hm1 : ComputableInPolyTime mIn1 encUnary encUnary := by unfold mIn1; fun_prop
  have hm3 : ComputableInPolyTime mIn3 encUnary encUnary := by unfold mIn3; fun_prop
  have hc1 := (computableInPolyTime_doTestCircuits O).comp hm1
  have hc2 := (computableInPolyTime_biasAccCircuits O).comp hm1
  have hc3 := (computableInPolyTime_endpointCircuits O).comp hm3
  have hl1 : ComputableInPolyTime (fun n => (doTestCircuits O (mIn1 n)).code.1.length) encUnary encUnary :=
    (ComputableInPolyTime.length encGate).comp hc1.fst'
  have hl2 : ComputableInPolyTime (fun n => (biasAccCircuits O (mIn1 n)).code.1.length) encUnary encUnary :=
    (ComputableInPolyTime.length encGate).comp hc2.fst'
  have hl3 : ComputableInPolyTime (fun n => (endpointCircuits O (mIn3 n)).code.1.length) encUnary encUnary :=
    (ComputableInPolyTime.length encGate).comp hc3.fst'
  refine ⟨?_, ?_, ?_⟩
  · exact ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp (hm1.prod hl1)).prod (ComputableInPolyTime.const 1))
  · exact ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp (hm1.prod hl2)).prod (ComputableInPolyTime.const 1))
  · exact ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp (hm3.prod hl3)).prod (ComputableInPolyTime.const 1))

lemma computableInPolyTime_singleWidth (O : VerifierOracle) :
    ComputableInPolyTime (singleWidth O) encUnary encUnary := by
  have hk := computableInPolyTime_kLog
  obtain ⟨hs1, hs2, hs3⟩ := computableInPolyTime_blkSz O
  have hw0 : ComputableInPolyTime wWork0 encUnary encUnary := by unfold wWork0; fun_prop
  have h2n : ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary := by fun_prop
  have h2ns3 : ComputableInPolyTime (fun n => 2 * n * blkSz3 O n) encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp (h2n.prod hs3)
  exact ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp (hw0.prod hs1)).prod hs2)).prod h2ns3)

private lemma computableInPolyTime_copyFrameCodes {γ : Type} {e : γ ↪ List Bool} {fn fo : γ → ℕ}
    (hfn : ComputableInPolyTime fn e encUnary) (hfo : ComputableInPolyTime fo e encUnary) :
    ComputableInPolyTime (fun c => copyFrameCodes (fn c) (fo c)) e (encList encGateCode) := by
  have hstep : ComputableInPolyTime (fun q : ℕ × ℕ =>
      [((false, q.1 + 2 * q.2, []) : GateCode), (false, q.1 + 2 * q.2 + 1, [q.2])])
      (encPair encUnary encUnary) (encList encGateCode) := by fun_prop
  exact ComputableInPolyTime.flatMapWith (encA := encUnary) (encB := encGateCode)
    (par := fo) (list := fun c => List.range (fn c)) hstep hfo (by fun_prop)

private lemma computableInPolyTime_prepBlock1Codes {fo : ℕ → ℕ}
    (hfo : ComputableInPolyTime fo encUnary encUnary) :
    ComputableInPolyTime (fun n => prepBlock1Codes n (fo n)) encUnary (encList encGateCode) := by
  have hk := computableInPolyTime_kLog
  have hcf := computableInPolyTime_copyFrameCodes ComputableInPolyTime.id' hfo
  have hcGate : ComputableInPolyTime (fun n => [((false, fo n + 2 * n + 1, [2 * n]) : GateCode)])
      encUnary (encList encGateCode) := by
    have hw : ComputableInPolyTime (fun n => (fo n + 2 * n + 1, 2 * n))
        encUnary (encPair encUnary encUnary) := by fun_prop
    exact computableInPolyTime_singletonGate.comp (computableInPolyTime_gate1.comp hw)
  have hrStep : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ =>
      ((false, q.1.2 + 2 * q.1.1 + 2 + q.2, [2 * q.1.1 + 1 + q.2]) : GateCode))
      (encPair (encPair encUnary encUnary) encUnary) encGateCode := by
    have hp1 := ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary
    have hp2 := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
    have hp11 := (ComputableInPolyTime.fst encUnary encUnary).comp hp1
    have hp12 := (ComputableInPolyTime.snd encUnary encUnary).comp hp1
    have h2p11 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 * p.1.1)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hp11)
    have ha : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2 + 2 * p.1.1 + 2 + p.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_add.comp (hp12.prod h2p11)).prod
            (ComputableInPolyTime.const 2))).prod hp2)
    have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 * p.1.1 + 1 + p.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp (h2p11.prod (ComputableInPolyTime.const 1))).prod hp2)
    exact computableInPolyTime_gate1.comp (ha.prod hb)
  have hrMap := ComputableInPolyTime.mapWith (encA := encUnary) (encB := encGateCode)
    (par := fun n => (n, fo n)) (list := fun n => List.range (kLog n))
    hrStep (ComputableInPolyTime.id'.prod hfo) (by fun_prop)
  exact (ComputableInPolyTime.listAppend encGateCode).comp
    (((ComputableInPolyTime.listAppend encGateCode).comp (hcf.prod hcGate)).prod hrMap)

private lemma computableInPolyTime_prepBlock3Codes (isV : Bool) {fo : ℕ × ℕ → ℕ}
    (hfo : ComputableInPolyTime fo (encPair encUnary encUnary) encUnary) :
    ComputableInPolyTime (fun q : ℕ × ℕ => prepBlock3Codes q.1 (fo q) isV q.2)
      (encPair encUnary encUnary) (encList encGateCode) := by
  have hk := computableInPolyTime_kLog
  have hq1 : ComputableInPolyTime (fun q : ℕ × ℕ => q.1) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.fst _ _
  have hq2 : ComputableInPolyTime (fun q : ℕ × ℕ => q.2) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hk' : ComputableInPolyTime (fun q : ℕ × ℕ => kLog q.1) (encPair encUnary encUnary) encUnary :=
    hk.comp hq1
  have hcf := computableInPolyTime_copyFrameCodes hq1 hfo
  have hMid : ComputableInPolyTime (fun q : ℕ × ℕ =>
      if isV then [((false, fo q + 2 * q.1 + 1, []) : GateCode)] else [])
      (encPair encUnary encUnary) (encList encGateCode) := by
    cases isV
    · exact ComputableInPolyTime.const []
    · have hw : ComputableInPolyTime (fun q : ℕ × ℕ => fo q + 2 * q.1 + 1)
          (encPair encUnary encUnary) encUnary := by fun_prop
      exact computableInPolyTime_singletonGate.comp (computableInPolyTime_gate0.comp hw)
  have hcGate : ComputableInPolyTime (fun q : ℕ × ℕ => [((false, fo q + 2 * q.1 + 2, [2 * q.1]) : GateCode)])
      (encPair encUnary encUnary) (encList encGateCode) := by
    have hw : ComputableInPolyTime (fun q : ℕ × ℕ => (fo q + 2 * q.1 + 2, 2 * q.1))
        (encPair encUnary encUnary) (encPair encUnary encUnary) := by fun_prop
    exact computableInPolyTime_singletonGate.comp (computableInPolyTime_gate1.comp hw)
  have hrStep : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ =>
      ((false, p.1.2 + 2 * p.1.1 + 3 + p.2, [2 * p.1.1 + 1 + p.2]) : GateCode))
      (encPair (encPair encUnary encUnary) encUnary) encGateCode := by
    have hp1 := ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary
    have hp2 := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
    have hp11 := (ComputableInPolyTime.fst encUnary encUnary).comp hp1
    have hp12 := (ComputableInPolyTime.snd encUnary encUnary).comp hp1
    have h2p11 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 * p.1.1)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hp11)
    have ha : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2 + 2 * p.1.1 + 3 + p.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_add.comp (hp12.prod h2p11)).prod
            (ComputableInPolyTime.const 3))).prod hp2)
    have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 * p.1.1 + 1 + p.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp (h2p11.prod (ComputableInPolyTime.const 1))).prod hp2)
    exact computableInPolyTime_gate1.comp (ha.prod hb)
  have hrMap := ComputableInPolyTime.mapWith (encA := encUnary) (encB := encGateCode)
    (par := fun q : ℕ × ℕ => (q.1, fo q)) (list := fun q : ℕ × ℕ => List.range (kLog q.1))
    hrStep (hq1.prod hfo) (by fun_prop)
  have hiStep : ComputableInPolyTime (fun p : ℕ × ℕ =>
      ((false, p.1 + p.2, []) : GateCode)) (encPair encUnary encUnary) encGateCode :=
    computableInPolyTime_gate0.comp ComputableInPolyTime.unary_add
  have hbase : ComputableInPolyTime (fun q : ℕ × ℕ => fo q + 2 * q.1 + 3 + kLog q.1)
      (encPair encUnary encUnary) encUnary := by fun_prop
  have hiMap := ComputableInPolyTime.mapWith (encA := encUnary) (encB := encGateCode)
    (par := fun q : ℕ × ℕ => fo q + 2 * q.1 + 3 + kLog q.1)
    (list := fun q : ℕ × ℕ => List.range q.2) hiStep hbase (by fun_prop)
  have hcat {f g : ℕ × ℕ → List GateCode}
      (hf : ComputableInPolyTime f (encPair encUnary encUnary) (encList encGateCode))
      (hg : ComputableInPolyTime g (encPair encUnary encUnary) (encList encGateCode)) :
      ComputableInPolyTime (fun c => f c ++ g c) (encPair encUnary encUnary) (encList encGateCode) :=
    (ComputableInPolyTime.listAppend encGateCode).comp (hf.prod hg)
  exact hcat (hcat (hcat (hcat hcf hMid) hcGate) hrMap) hiMap

private lemma computableInPolyTime_routeCodes_sel (isV : Bool) :
    ComputableInPolyTime (fun n => routeCodes n (if isV then wSelV n else wSelU n) (if isV then wB n else wA n))
      encUnary (encList encGateCode) := by
  have hk := computableInPolyTime_kLog
  have hsel : ComputableInPolyTime (fun n => if isV then wSelV n else wSelU n) encUnary encUnary := by
    cases isV <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · unfold wSelU; fun_prop
    · unfold wSelV; fun_prop
  have htgt : ComputableInPolyTime (fun n => if isV then wB n else wA n) encUnary encUnary := by
    cases isV <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · unfold wA; fun_prop
    · unfold wB; fun_prop
  have hstep : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × ℕ =>
      [((false, p.1.2.2, [p.1.2.1 + p.2, p.1.1 + p.2]) : GateCode),
       (false, p.1.1 + p.2, [p.1.2.1 + p.2, p.1.2.2])])
      (encPair (encPair encUnary (encPair encUnary encUnary)) encUnary) (encList encGateCode) := by
    have hp1 := ComputableInPolyTime.fst (encPair encUnary (encPair encUnary encUnary)) encUnary
    have hp2 := ComputableInPolyTime.snd (encPair encUnary (encPair encUnary encUnary)) encUnary
    have hn := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp hp1
    have hst := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp hp1
    have hs := (ComputableInPolyTime.fst encUnary encUnary).comp hst
    have ht := (ComputableInPolyTime.snd encUnary encUnary).comp hst
    have hsi := ComputableInPolyTime.unary_add.comp (hs.prod hp2)
    have hni := ComputableInPolyTime.unary_add.comp (hn.prod hp2)
    have hg1 := computableInPolyTime_gate2.comp (ht.prod (hsi.prod hni))
    have hg2 := computableInPolyTime_gate2.comp (hni.prod (hsi.prod ht))
    have hl2 := computableInPolyTime_singletonGate.comp hg2
    exact (ComputableInPolyTime.cons encGateCode).comp (hg1.prod hl2)
  exact ComputableInPolyTime.flatMapWith (encA := encUnary) (encB := encGateCode)
    (par := fun n => (n, (if isV then wSelV n else wSelU n, if isV then wB n else wA n)))
    (list := List.range) hstep (ComputableInPolyTime.id'.prod (hsel.prod htgt)) (by fun_prop)

private lemma computableInPolyTime_classicalPostCodes :
    ComputableInPolyTime classicalPostCodes encUnary (encList encGateCode) := by
  have hk := computableInPolyTime_kLog
  have hwA : ComputableInPolyTime wA encUnary encUnary := by unfold wA; fun_prop
  have hwB : ComputableInPolyTime wB encUnary encUnary := by unfold wB; fun_prop
  have hwD : ComputableInPolyTime wDoTest encUnary encUnary := by unfold wDoTest; fun_prop
  have hwBA : ComputableInPolyTime wBiasAcc encUnary encUnary := by unfold wBiasAcc; fun_prop
  have hwS : ComputableInPolyTime wSinglet encUnary encUnary := by unfold wSinglet; fun_prop
  have hwO : ComputableInPolyTime wOut encUnary encUnary := by unfold wOut; fun_prop
  have hg1 := computableInPolyTime_gate2.comp (hwS.prod (hwA.prod hwB))
  have hg2 := computableInPolyTime_gate2.comp (hwO.prod (hwD.prod hwS))
  have hg3 := computableInPolyTime_gate1.comp (hwO.prod hwBA)
  have hprefix : ComputableInPolyTime (fun n => [((false, wSinglet n, [wA n, wB n]) : GateCode),
      (false, wOut n, [wDoTest n, wSinglet n]), (false, wOut n, [wBiasAcc n])])
      encUnary (encList encGateCode) :=
    (ComputableInPolyTime.cons encGateCode).comp (hg1.prod
      ((ComputableInPolyTime.cons encGateCode).comp (hg2.prod
        (computableInPolyTime_singletonGate.comp hg3))))
  have hsw1 := computableInPolyTime_gate1.comp ((ComputableInPolyTime.const 0).prod hwO)
  have hsw2 := computableInPolyTime_gate1.comp (hwO.prod (ComputableInPolyTime.const 0))
  have hswap : ComputableInPolyTime (fun n => GateCode.swapCodes (wOut n))
      encUnary (encList encGateCode) :=
    (ComputableInPolyTime.cons encGateCode).comp (hsw1.prod
      ((ComputableInPolyTime.cons encGateCode).comp (hsw2.prod
        (computableInPolyTime_singletonGate.comp hsw1))))
  exact (ComputableInPolyTime.listAppend encGateCode).comp (hprefix.prod hswap)

private lemma computableInPolyTime_blkUVBody (O : VerifierOracle) (isV : Bool) :
    ComputableInPolyTime (fun q : ℕ × ℕ =>
      prepBlock3Codes q.1 (if isV then wBlkV O q.1 q.2 else wBlkU O q.1 q.2) isV q.2 ++
      evalCircIntoCodes (if isV then wBlkV O q.1 q.2 else wBlkU O q.1 q.2)
        (mIn3 q.1) (endpointCircuits O (mIn3 q.1)).code
        ((if isV then wSelV q.1 else wSelU q.1) + q.2))
      (encPair encUnary encUnary) (encList encGateCode) := by
  have hk := computableInPolyTime_kLog
  have hm3 : ComputableInPolyTime mIn3 encUnary encUnary := by unfold mIn3; fun_prop
  have hc3 := (computableInPolyTime_endpointCircuits O).comp hm3
  obtain ⟨hs1, hs2, hs3⟩ := computableInPolyTime_blkSz O
  have hw0 : ComputableInPolyTime wWork0 encUnary encUnary := by unfold wWork0; fun_prop
  have hq1 := ComputableInPolyTime.fst encUnary encUnary
  have hq2 := ComputableInPolyTime.snd encUnary encUnary
  have hwo : ComputableInPolyTime (fun q : ℕ × ℕ =>
      if isV then wBlkV O q.1 q.2 else wBlkU O q.1 q.2)
      (encPair encUnary encUnary) encUnary := by
    cases isV <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_add.comp ((hw0.comp hq1).prod (hs1.comp hq1))).prod (hs2.comp hq1))).prod
          (ComputableInPolyTime.unary_mul.comp (hq2.prod (hs3.comp hq1))))
    · exact ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_add.comp ((hw0.comp hq1).prod (hs1.comp hq1))).prod (hs2.comp hq1))).prod
          (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.unary_add.comp (hq1.prod hq2)).prod (hs3.comp hq1))))
  have hp := computableInPolyTime_prepBlock3Codes isV hwo
  have hsel1 : ComputableInPolyTime (fun n => if isV then wSelV n else wSelU n) encUnary encUnary := by
    cases isV <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · unfold wSelU; fun_prop
    · unfold wSelV; fun_prop
  have hsel : ComputableInPolyTime (fun q : ℕ × ℕ => (if isV then wSelV q.1 else wSelU q.1) + q.2)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add.comp ((hsel1.comp hq1).prod hq2)
  have he := computableInPolyTime_evalCircIntoCodes hwo (hm3.comp hq1) (hc3.comp hq1) hsel
  exact (ComputableInPolyTime.listAppend encGateCode).comp (hp.prod he)

private lemma computableInPolyTime_wireHelpers :
    ComputableInPolyTime mIn1 encUnary encUnary ∧
    ComputableInPolyTime wWork0 encUnary encUnary ∧
    ComputableInPolyTime wCoin encUnary encUnary ∧
    ComputableInPolyTime wA encUnary encUnary ∧
    ComputableInPolyTime wB encUnary encUnary ∧
    ComputableInPolyTime wDoTest encUnary encUnary ∧
    ComputableInPolyTime wBiasAcc encUnary encUnary ∧
    ComputableInPolyTime (fun n => 1 + kLog n) encUnary encUnary ∧
    ComputableInPolyTime List.range encUnary (encList encUnary) := by
  have hk := computableInPolyTime_kLog
  refine ⟨by unfold mIn1; fun_prop, by unfold wWork0; fun_prop, by unfold wCoin; fun_prop,
    by unfold wA; fun_prop, by unfold wB; fun_prop, by unfold wDoTest; fun_prop,
    by unfold wBiasAcc; fun_prop, by fun_prop, by fun_prop⟩

private lemma computableInPolyTime_blkU (O : VerifierOracle) :
    ComputableInPolyTime (fun n => (List.range n).flatMap fun i =>
      prepBlock3Codes n (wBlkU O n i) false i ++
      evalCircIntoCodes (wBlkU O n i) (mIn3 n) (endpointCircuits O (mIn3 n)).code (wSelU n + i))
      encUnary (encList encGateCode) := by
  obtain ⟨_, _, _, _, _, _, _, _, hrange⟩ := computableInPolyTime_wireHelpers
  have hbody : ComputableInPolyTime (fun q : ℕ × ℕ =>
      prepBlock3Codes q.1 (wBlkU O q.1 q.2) false q.2 ++
      evalCircIntoCodes (wBlkU O q.1 q.2) (mIn3 q.1) (endpointCircuits O (mIn3 q.1)).code
        (wSelU q.1 + q.2)) (encPair encUnary encUnary) (encList encGateCode) := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using computableInPolyTime_blkUVBody O false
  exact ComputableInPolyTime.flatMapWith (encA := encUnary) (encB := encGateCode)
    (par := id) (list := List.range) hbody ComputableInPolyTime.id' hrange

private lemma computableInPolyTime_blkV (O : VerifierOracle) :
    ComputableInPolyTime (fun n => (List.range n).flatMap fun i =>
      prepBlock3Codes n (wBlkV O n i) true i ++
      evalCircIntoCodes (wBlkV O n i) (mIn3 n) (endpointCircuits O (mIn3 n)).code (wSelV n + i))
      encUnary (encList encGateCode) := by
  obtain ⟨_, _, _, _, _, _, _, _, hrange⟩ := computableInPolyTime_wireHelpers
  have hbody : ComputableInPolyTime (fun q : ℕ × ℕ =>
      prepBlock3Codes q.1 (wBlkV O q.1 q.2) true q.2 ++
      evalCircIntoCodes (wBlkV O q.1 q.2) (mIn3 q.1) (endpointCircuits O (mIn3 q.1)).code
        (wSelV q.1 + q.2)) (encPair encUnary encUnary) (encList encGateCode) := by
    simpa only [↓reduceIte] using computableInPolyTime_blkUVBody O true
  exact ComputableInPolyTime.flatMapWith (encA := encUnary) (encB := encGateCode)
    (par := id) (list := List.range) hbody ComputableInPolyTime.id' hrange

private lemma computableInPolyTime_appendGates {f g : ℕ → List GateCode}
    (hf : ComputableInPolyTime f encUnary (encList encGateCode))
    (hg : ComputableInPolyTime g encUnary (encList encGateCode)) :
    ComputableInPolyTime (fun c => f c ++ g c) encUnary (encList encGateCode) :=
  (ComputableInPolyTime.listAppend encGateCode).comp (hf.prod hg)

private lemma computableInPolyTime_prePart1 (O : VerifierOracle) :
    ComputableInPolyTime (fun n =>
      prepBlock1Codes n (wBlk1 n) ++
      evalCircIntoCodes (wBlk1 n) (mIn1 n) (doTestCircuits O (mIn1 n)).code (wDoTest n) ++
      prepBlock1Codes n (wBlk2 O n) ++
      evalCircIntoCodes (wBlk2 O n) (mIn1 n) (biasAccCircuits O (mIn1 n)).code (wBiasAcc n))
      encUnary (encList encGateCode) := by
  obtain ⟨hm1, hw0, _, _, _, hwDoTest, hwBiasAcc, _, _⟩ := computableInPolyTime_wireHelpers
  have hc1 : ComputableInPolyTime (fun n => (doTestCircuits O (mIn1 n)).code) encUnary encCode :=
    (computableInPolyTime_doTestCircuits O).comp hm1
  have hc2 : ComputableInPolyTime (fun n => (biasAccCircuits O (mIn1 n)).code) encUnary encCode :=
    (computableInPolyTime_biasAccCircuits O).comp hm1
  obtain ⟨hs1, _, _⟩ := computableInPolyTime_blkSz O
  have hwBlk1 : ComputableInPolyTime wBlk1 encUnary encUnary := hw0
  have hwBlk2 : ComputableInPolyTime (wBlk2 O) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp (hw0.prod hs1)
  have hb1 := computableInPolyTime_prepBlock1Codes hwBlk1
  have he1 := computableInPolyTime_evalCircIntoCodes hwBlk1 hm1 hc1 hwDoTest
  have hb2 := computableInPolyTime_prepBlock1Codes hwBlk2
  have he2 := computableInPolyTime_evalCircIntoCodes hwBlk2 hm1 hc2 hwBiasAcc
  exact computableInPolyTime_appendGates
    (computableInPolyTime_appendGates (computableInPolyTime_appendGates hb1 he1) hb2) he2

private lemma computableInPolyTime_prePart1UV (O : VerifierOracle) :
    ComputableInPolyTime (fun n =>
      prepBlock1Codes n (wBlk1 n) ++
      evalCircIntoCodes (wBlk1 n) (mIn1 n) (doTestCircuits O (mIn1 n)).code (wDoTest n) ++
      prepBlock1Codes n (wBlk2 O n) ++
      evalCircIntoCodes (wBlk2 O n) (mIn1 n) (biasAccCircuits O (mIn1 n)).code (wBiasAcc n) ++
      ((List.range n).flatMap fun i =>
        prepBlock3Codes n (wBlkU O n i) false i ++
        evalCircIntoCodes (wBlkU O n i) (mIn3 n) (endpointCircuits O (mIn3 n)).code (wSelU n + i)) ++
      ((List.range n).flatMap fun i =>
        prepBlock3Codes n (wBlkV O n i) true i ++
        evalCircIntoCodes (wBlkV O n i) (mIn3 n) (endpointCircuits O (mIn3 n)).code (wSelV n + i)))
      encUnary (encList encGateCode) :=
  computableInPolyTime_appendGates
    (computableInPolyTime_appendGates (computableInPolyTime_prePart1 O) (computableInPolyTime_blkU O))
    (computableInPolyTime_blkV O)

private lemma computableInPolyTime_routeU :
    ComputableInPolyTime (fun n => routeCodes n (wSelU n) (wA n)) encUnary (encList encGateCode) := by
  simpa only [Bool.false_eq_true, ↓reduceIte] using computableInPolyTime_routeCodes_sel false

private lemma computableInPolyTime_routeV :
    ComputableInPolyTime (fun n => routeCodes n (wSelV n) (wB n)) encUnary (encList encGateCode) := by
  simpa only [↓reduceIte] using computableInPolyTime_routeCodes_sel true

private lemma computableInPolyTime_gateAB :
    ComputableInPolyTime (fun n => [((false, wB n, [wA n]) : GateCode)]) encUnary (encList encGateCode) := by
  have hk := computableInPolyTime_kLog
  have hwA : ComputableInPolyTime wA encUnary encUnary := by unfold wA; fun_prop
  have hwB : ComputableInPolyTime wB encUnary encUnary := by unfold wB; fun_prop
  have hg := computableInPolyTime_gate1.comp (hwB.prod hwA)
  exact computableInPolyTime_singletonGate.comp hg

private lemma computableInPolyTime_classicalPreCodes (O : VerifierOracle) :
    ComputableInPolyTime (classicalPreCodes O) encUnary (encList encGateCode) := by
  have h1 := computableInPolyTime_appendGates (computableInPolyTime_prePart1UV O) computableInPolyTime_routeU
  have h2 := computableInPolyTime_appendGates h1 computableInPolyTime_routeV
  have h3 := computableInPolyTime_appendGates h2 computableInPolyTime_gateAB
  exact h3

lemma computableInPolyTime_singleGates (O : VerifierOracle) :
    ComputableInPolyTime (singleGates O) encUnary (encList encGateCode) := by
  unfold singleGates
  obtain ⟨_, _, hwCoin, hwA, _, _, _, h1k, _⟩ := computableInPolyTime_wireHelpers
  have hHad := computableInPolyTime_hadamardCodes (enc := encUnary) (o := wCoin)
    (p := fun n => 1 + kLog n) hwCoin h1k
  have h1 := computableInPolyTime_appendGates hHad (computableInPolyTime_classicalPreCodes O)
  have hH : ComputableInPolyTime (fun n => [((true, wA n, []) : GateCode)])
      encUnary (encList encGateCode) :=
    computableInPolyTime_singletonGate.comp
      ((ComputableInPolyTime.const true).prod (hwA.prod (ComputableInPolyTime.const [])))
  have h2 := computableInPolyTime_appendGates h1 hH
  exact computableInPolyTime_appendGates h2 computableInPolyTime_classicalPostCodes

/-- **The length-uniform single-copy `UniformVerifierFamily`** over `{Hadamard, NOT, CNOT, Toffoli}`. -/
noncomputable def singleVerifierOf (O : VerifierOracle) : UniformVerifierFamily where
  width := singleWidth O
  gates := singleGates O
  witnessLength n := n
  computableInPolyTime_width := computableInPolyTime_singleWidth O
  computableInPolyTime_gates := computableInPolyTime_singleGates O
  computableInPolyTime_witnessLength := ComputableInPolyTime.id'
  le_width n := by unfold singleWidth wWork0; omega
  width_pos n := by unfold singleWidth wWork0; omega
  add_witnessLength_le n := by unfold singleWidth wWork0; omega
  wellFormed n g hg := by
    unfold singleGates at hg
    simp only [List.mem_append] at hg
    rcases hg with ((hg | hg) | hg) | hg
    · exact wellFormed_hadamardCodes (by unfold wCoin singleWidth wWork0; omega) g hg
    · exact (isClassical_classicalPreCodes O n g hg).2
    · simp only [List.mem_singleton] at hg; subst hg
      exact ⟨by unfold wA singleWidth wWork0; omega, rfl⟩
    · exact (isClassical_classicalPostCodes O n g hg).2

/-- Specialization of `singleVerifierOf` to `RawTriInstance`. -/
noncomputable def singleVerifier (isHeis : Bool) : UniformVerifierFamily :=
  singleVerifierOf (rawVerifierOracle isHeis)

end SingleCopyVerifier

/-! ## Section 3: Exact Acceptance Probability of `singleVerifierOf` & Spectral Analysis -/

section AcceptanceProbability

/-- Singlet expectation on a witness state `ψ : Qubits n` for pair `u ≠ v : Fin n`. -/
noncomputable def singletExpect (n : ℕ) (u v : Fin n) (ψ : Qubits n) : ℝ :=
  (1 / 2 : ℝ) * ∑ w : Fin n → Bool with w u = false ∧ w v = true,
    ‖ψ.ofLp w - ψ.ofLp (Function.update (Function.update w u true) v false)‖ ^ 2

/-- Action of `classicalPostCodes n` on qubit `0`: computes
    `((Y (wDoTest n) && (Y (wA n) && Y (wB n))) ^^ Y (wBiasAcc n))` when `wSinglet, wOut` are `false`. -/
lemma classicalPostCodes_accepting (O : VerifierOracle) (n : ℕ) (Y : Fin (singleWidth O n) → Bool)
    (hS : readBit Y (wSinglet n) = false) (hO : readBit Y (wOut n) = false) :
    GateCode.classicalRun (classicalPostCodes n) Y ∈ accepting (singleWidth O n) ↔
      ((readBit Y (wDoTest n) && (readBit Y (wA n) && readBit Y (wB n))) ^^
        readBit Y (wBiasAcc n)) = true := by
  have hW : wOut n < singleWidth O n := by simp only [wOut, singleWidth, wWork0]; omega
  have hSlt : wSinglet n < singleWidth O n := by simp only [wSinglet, singleWidth, wWork0]; omega
  have hpos : 0 < singleWidth O n := by simp only [singleWidth, wWork0]; omega
  rw [mem_accepting hpos, ← readBit_fin (GateCode.classicalRun (classicalPostCodes n) Y) ⟨0, hpos⟩]
  unfold classicalPostCodes
  rw [GateCode.classicalRun_append,
    readBit_classicalRun_swapCodes (by unfold wOut; omega) hW]
  simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil]
  set Y1 := GateCode.classicalStep (false, wSinglet n, [wA n, wB n]) Y
  set Y2 := GateCode.classicalStep (false, wOut n, [wDoTest n, wSinglet n]) Y1
  have hY1 (c : ℕ) : readBit Y1 c =
      if c = wSinglet n then (readBit Y (wA n) && readBit Y (wB n)) else readBit Y c := by
    rw [GateCode.readBit_classicalStep]
    by_cases hc : c = wSinglet n
    · subst hc; simp [GateCode.target, GateCode.controls, hSlt, hS]
    · simp [GateCode.target, hc]
  have hY2 (c : ℕ) : readBit Y2 c =
      if c = wOut n then (readBit Y (wDoTest n) && (readBit Y (wA n) && readBit Y (wB n)))
      else readBit Y1 c := by
    rw [GateCode.readBit_classicalStep]
    by_cases hc : c = wOut n
    · subst hc
      simp only [GateCode.target, GateCode.controls, List.all_cons, List.all_nil, Bool.and_true,
        hW, and_true, decide_true, Bool.true_and, ↓reduceIte, hY1,
        show wOut n ≠ wSinglet n by unfold wOut wSinglet; omega,
        show wDoTest n ≠ wSinglet n by unfold wDoTest wSinglet; omega, hO, Bool.false_xor]
    · simp [GateCode.target, hc]
  rw [GateCode.readBit_classicalStep]
  simp only [GateCode.target, GateCode.controls, List.all_cons, List.all_nil, Bool.and_true,
    hW, and_true, decide_true, Bool.true_and, hY2, ↓reduceIte,
    show wBiasAcc n ≠ wOut n by unfold wBiasAcc wOut; omega, hY1,
    show wBiasAcc n ≠ wSinglet n by unfold wBiasAcc wSinglet; omega]

/-- Trace of the classical preprocessing phase (all `2 + 2n` circuit blocks BEFORE routing):
    sets `wDoTest`, `wBiasAcc`, `wSelU[0..n-1]`, `wSelV[0..n-1]` accurately while leaving
    `[0, 2n)`, coins `[wCoin, wCoin + 1 + kLog n)`, `wA`, `wB`, `wSinglet`, `wOut` untouched
    and writing all workspace blocks purely as a function of `(x, cr)` (independent of `w`). -/
noncomputable def evalAllCircsCodes (O : VerifierOracle) (n : ℕ) : List GateCode :=
  prepBlock1Codes n (wBlk1 n) ++
  evalCircIntoCodes (wBlk1 n) (mIn1 n) (doTestCircuits O (mIn1 n)).code (wDoTest n) ++
  prepBlock1Codes n (wBlk2 O n) ++
  evalCircIntoCodes (wBlk2 O n) (mIn1 n) (biasAccCircuits O (mIn1 n)).code (wBiasAcc n) ++
  ((List.range n).flatMap fun i =>
    prepBlock3Codes n (wBlkU O n i) false i ++
    evalCircIntoCodes (wBlkU O n i) (mIn3 n) (endpointCircuits O (mIn3 n)).code (wSelU n + i)) ++
  ((List.range n).flatMap fun i =>
    prepBlock3Codes n (wBlkV O n i) true i ++
    evalCircIntoCodes (wBlkV O n i) (mIn3 n) (endpointCircuits O (mIn3 n)).code (wSelV n + i))

lemma classicalPreCodes_eq (O : VerifierOracle) (n : ℕ) :
    classicalPreCodes O n =
      evalAllCircsCodes O n ++
      (routeCodes n (wSelU n) (wA n) ++ routeCodes n (wSelV n) (wB n) ++ [(false, wB n, [wA n])]) := by
  simp [classicalPreCodes, evalAllCircsCodes, List.append_assoc]

/-- Every gate in `evalAllCircsCodes` has its target AND controls disjoint from witness wires
    `[n, 2n)` (in fact, all targets are `≥ wDoTest n` and no control lies in `[n, 2n)`). -/
lemma evalAllCircsCodes_disjoint_wit (O : VerifierOracle) (n : ℕ) :
    ∀ g ∈ evalAllCircsCodes O n,
      wDoTest n ≤ g.2.1 ∧ (∀ c ∈ g.2.2, c < n ∨ 2 * n ≤ c) := by
  intro g hg
  have hcopy : ∀ o, wWork0 n ≤ o → ∀ g ∈ copyFrameCodes n o,
      wDoTest n ≤ g.2.1 ∧ (∀ c ∈ g.2.2, c < n ∨ 2 * n ≤ c) := by
    intro o ho g hg
    obtain ⟨i, hi, rfl | rfl⟩ := mem_copyFrameCodes.mp hg
    · exact ⟨by simp only [wDoTest, wWork0] at *; omega, by simp⟩
    · exact ⟨by simp only [wDoTest, wWork0] at *; omega, by simp; omega⟩
  have hp1 : ∀ o, wWork0 n ≤ o → ∀ g ∈ prepBlock1Codes n o,
      wDoTest n ≤ g.2.1 ∧ (∀ c ∈ g.2.2, c < n ∨ 2 * n ≤ c) := by
    intro o ho g hg
    simp only [prepBlock1Codes, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hg
    rcases hg with (hg | rfl) | ⟨j, _, rfl⟩
    · exact hcopy o ho g hg
    · exact ⟨by simp only [wDoTest, wWork0] at *; omega, by simp⟩
    · exact ⟨by simp only [wDoTest, wWork0] at *; omega, by simp; omega⟩
  have hp3 : ∀ o isV i, wWork0 n ≤ o → ∀ g ∈ prepBlock3Codes n o isV i,
      wDoTest n ≤ g.2.1 ∧ (∀ c ∈ g.2.2, c < n ∨ 2 * n ≤ c) := by
    intro o isV i ho g hg
    simp only [prepBlock3Codes, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hg
    rcases hg with (((hg | hg) | rfl) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩
    · exact hcopy o ho g hg
    · cases isV <;> simp at hg; subst hg
      exact ⟨by simp only [wDoTest, wWork0] at *; omega, by simp⟩
    · exact ⟨by simp only [wDoTest, wWork0] at *; omega, by simp⟩
    · exact ⟨by simp only [wDoTest, wWork0] at *; omega, by simp; omega⟩
    · exact ⟨by simp only [wDoTest, wWork0] at *; omega, by simp⟩
  have hev : ∀ o m code tgt, wWork0 n ≤ o → wDoTest n ≤ tgt →
      ∀ g ∈ evalCircIntoCodes o m code tgt,
        wDoTest n ≤ g.2.1 ∧ (∀ c ∈ g.2.2, c < n ∨ 2 * n ≤ c) := by
    intro o m code tgt ho htgt g hg
    simp only [evalCircIntoCodes, List.mem_append, List.mem_map, List.mem_singleton] at hg
    rcases hg with ⟨g₀, _, rfl⟩ | rfl
    · refine ⟨by simp only [GateCode.shift]; simp only [wDoTest, wWork0] at *; omega, fun c hc => ?_⟩
      obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hc
      exact Or.inr (by simp only [wWork0] at ho; omega)
    · exact ⟨htgt, fun c hc => by simp only [List.mem_singleton] at hc; subst hc; exact Or.inr (by simp only [wWork0] at ho; omega)⟩
  simp only [evalAllCircsCodes, List.mem_append, List.mem_flatMap, List.mem_range] at hg
  rcases hg with (((((hg | hg) | hg) | hg) | ⟨i, _, hg | hg⟩) | ⟨i, _, hg | hg⟩)
  · exact hp1 _ (by simp only [wBlk1]; omega) g hg
  · exact hev _ _ _ _ (by simp only [wBlk1]; omega) le_rfl g hg
  · exact hp1 _ (by simp only [wBlk2]; omega) g hg
  · exact hev _ _ _ _ (by simp only [wBlk2]; omega) (by simp only [wDoTest, wBiasAcc]; omega) g hg
  · exact hp3 _ _ _ (by simp only [wBlkU]; omega) g hg
  · exact hev _ _ _ _ (by simp only [wBlkU]; omega) (by simp only [wDoTest, wSelU]; omega) g hg
  · exact hp3 _ _ _ (by simp only [wBlkV]; omega) g hg
  · exact hev _ _ _ _ (by simp only [wBlkV]; omega) (by simp only [wDoTest, wSelV]; omega) g hg

/-- Starting basis state of `singleVerifierOf` on input `x` (`x.length = n`), basis witness `w`, and
    coin assignment `cr : Fin (1 + kLog n) → Bool`. -/
noncomputable def initWitCoin (O : VerifierOracle) (x : List Bool) (w : Fin x.length → Bool)
    (cr : Fin (1 + kLog x.length) → Bool) : Fin (singleWidth O x.length) → Bool :=
  let hcoin : wCoin x.length + (1 + kLog x.length) ≤ singleWidth O x.length := by
    simp only [wCoin, singleWidth, wWork0]; omega
  let hwit : x.length + x.length ≤ singleWidth O x.length := by
    simp only [singleWidth, wWork0]; omega
  glue (blockEmb (wCoin x.length) hcoin) cr
    (glue (blockEmb x.length hwit) w (inputState (singleWidth O x.length) x))

lemma readBit_initWitCoin (O : VerifierOracle) (x : List Bool) (w : Fin x.length → Bool)
    (cr : Fin (1 + kLog x.length) → Bool) (c : ℕ) :
    readBit (initWitCoin O x w cr) c =
      if h1 : c < x.length then x.getD c false
      else if h2 : c < 2 * x.length then w ⟨c - x.length, by omega⟩
      else if h3 : c < 2 * x.length + 1 + kLog x.length then cr ⟨c - 2 * x.length, by omega⟩
      else false := by
  unfold initWitCoin
  by_cases hcN : c < singleWidth O x.length
  · rw [readBit_of_lt _ hcN, glue_blockEmb_apply]
    by_cases hcr : wCoin x.length ≤ c ∧ c < wCoin x.length + (1 + kLog x.length)
    · rw [dite_eq_left hcr, dite_eq_right (by simp only [wCoin] at hcr; omega),
        dite_eq_right (by simp only [wCoin] at hcr; omega),
        dite_eq_left (by simp only [wCoin] at hcr; omega)]
      congr 1
    · rw [dite_eq_right hcr, glue_blockEmb_apply]
      by_cases hw : x.length ≤ c ∧ c < x.length + x.length
      · rw [dite_eq_left hw, dite_eq_right (by omega), dite_eq_left (by omega)]
      · rw [dite_eq_right hw]
        by_cases hx : c < x.length
        · rw [dite_eq_left hx]; rfl
        · rw [dite_eq_right hx, dite_eq_right (by omega),
            dite_eq_right (by simp only [wCoin] at hcr; omega)]
          simp [inputState, List.getElem?_eq_none (by omega : x.length ≤ c)]
  · rw [readBit_of_le _ (not_lt.mp hcN)]
    have hlt : 2 * x.length + 1 + kLog x.length ≤ singleWidth O x.length := by
      simp only [singleWidth, wWork0]; omega
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Exact output of `evalAllCircsCodes` on `initWitCoin O x w cr`:
    - outside `[n, 2n)`, it agrees with `evalAllCircsCodes` on `w = 0` (independent of `w`!);
    - on `[n, 2n)`, witness bits `w` are unchanged;
    - on `[0, n)`, input `x` is unchanged; on coins, `cr` is unchanged;
    - `wA, wB, wSinglet, wOut` remain `false`;
    - `wDoTest = O.doTest (x, List.ofFn cr)`;
    - `wBiasAcc = O.biasAcc (x, List.ofFn cr)`;
    - `wSelU + i = O.endpoint (x, false :: (List.ofFn cr ++ padUnary n i))`;
    - `wSelV + i = O.endpoint (x, true :: (List.ofFn cr ++ padUnary n i))`. -/
lemma evalAllCircsCodes_spec (O : VerifierOracle) (x : List Bool) (w : Fin x.length → Bool)
    (cr : Fin (1 + kLog x.length) → Bool) :
    let n := x.length
    let Y := GateCode.classicalRun (evalAllCircsCodes O n) (initWitCoin O x w cr)
    let Y0 := GateCode.classicalRun (evalAllCircsCodes O n) (initWitCoin O x (fun _ => false) cr)
    (∀ c, (c < n ∨ 2 * n ≤ c) → readBit Y c = readBit Y0 c) ∧
    (∀ i : Fin n, readBit Y (n + i.val) = w i) ∧
    (∀ j : Fin (1 + kLog n), readBit Y (wCoin n + j.val) = cr j) ∧
    readBit Y (wA n) = false ∧ readBit Y (wB n) = false ∧
    readBit Y (wSinglet n) = false ∧ readBit Y (wOut n) = false ∧
    readBit Y (wDoTest n) = O.doTest (x, List.ofFn cr) ∧
    readBit Y (wBiasAcc n) = O.biasAcc (x, List.ofFn cr) ∧
    (∀ i < n, readBit Y (wSelU n + i) =
      O.endpoint (x, false :: (List.ofFn cr ++ (List.replicate i true ++ List.replicate (n - i) false)))) ∧
    (∀ i < n, readBit Y (wSelV n + i) =
      O.endpoint (x, true :: (List.ofFn cr ++ (List.replicate i true ++ List.replicate (n - i) false)))) := by
  intro n Y Y0
  -- Part 1: invariance of wires outside [n, 2n) with respect to w
  have hindep : ∀ gs : List GateCode,
      (∀ g ∈ gs, wDoTest n ≤ g.2.1 ∧ ∀ c ∈ g.2.2, c < n ∨ 2 * n ≤ c) →
      ∀ (A B : Fin (singleWidth O n) → Bool),
        (∀ c, c < n ∨ 2 * n ≤ c → readBit A c = readBit B c) →
        ∀ c, c < n ∨ 2 * n ≤ c →
          readBit (GateCode.classicalRun gs A) c = readBit (GateCode.classicalRun gs B) c := by
    intro gs hgs
    induction gs with
    | nil => intro A B hAB c hc; exact hAB c hc
    | cons g gs ih =>
      intro A B hAB c hc
      have hg := hgs g (List.mem_cons_self ..)
      have hgs' : ∀ g' ∈ gs, wDoTest n ≤ g'.2.1 ∧ ∀ c ∈ g'.2.2, c < n ∨ 2 * n ≤ c :=
        fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
      refine ih hgs' _ _ (fun d hd => ?_) c hc
      rw [GateCode.readBit_classicalStep, GateCode.readBit_classicalStep, hAB d hd]
      congr 2
      rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
      exact ⟨fun h k hk => (hAB k (hg.2 k hk)) ▸ h k hk,
        fun h k hk => (hAB k (hg.2 k hk)).symm ▸ h k hk⟩
  have hY_indep : ∀ c, c < n ∨ 2 * n ≤ c → readBit Y c = readBit Y0 c :=
    hindep _ (evalAllCircsCodes_disjoint_wit O n) _ _ (fun c hc => by
      rw [readBit_initWitCoin, readBit_initWitCoin]
      rcases hc with h1 | h2
      · rw [dite_eq_left h1, dite_eq_left h1]
      · simp only [dite_eq_right (show ¬c < x.length by dsimp only [n] at h2; omega),
          dite_eq_right (show ¬c < 2 * x.length by dsimp only [n] at h2; omega)])
  -- Helper: any wire `< wDoTest n` is untouched by `evalAllCircsCodes`!
  have hlow : ∀ c < wDoTest n, readBit Y c = readBit (initWitCoin O x w cr) c := by
    intro c hc
    refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) _
    have := (evalAllCircsCodes_disjoint_wit O n g hg).1
    simp only [GateCode.target]; omega
  -- Helper: any wire `c ∈ {wSinglet, wOut}` is untouched by `evalAllCircsCodes`!
  have hnoSO : ∀ c, (c = wSinglet n ∨ c = wOut n) →
      readBit Y c = readBit (initWitCoin O x w cr) c := by
    intro c hc
    refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) _
    have hgt : ∀ o, wWork0 n ≤ o → ∀ g ∈ copyFrameCodes n o, g.target ≠ c := by
      intro o ho g hg; obtain ⟨i, _, rfl | rfl⟩ := mem_copyFrameCodes.mp hg <;>
        (simp only [GateCode.target, wSinglet, wOut, wWork0] at *; omega)
    have h1 : ∀ o, wWork0 n ≤ o → ∀ g ∈ prepBlock1Codes n o, g.target ≠ c := by
      intro o ho g hg
      simp only [prepBlock1Codes, List.mem_append, List.mem_singleton, List.mem_map] at hg
      rcases hg with (hg | rfl) | ⟨_, _, rfl⟩
      · exact hgt o ho g hg
      · simp only [GateCode.target, wSinglet, wOut, wWork0] at *; omega
      · simp only [GateCode.target, wSinglet, wOut, wWork0] at *; omega
    have h3 : ∀ o isV i, wWork0 n ≤ o → ∀ g ∈ prepBlock3Codes n o isV i, g.target ≠ c := by
      intro o isV i ho g hg
      simp only [prepBlock3Codes, List.mem_append, List.mem_singleton, List.mem_map] at hg
      rcases hg with (((hg | hg) | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
      · exact hgt o ho g hg
      · cases isV <;> simp at hg; subst hg; simp only [GateCode.target, wSinglet, wOut, wWork0] at *; omega
      · simp only [GateCode.target, wSinglet, wOut, wWork0] at *; omega
      · simp only [GateCode.target, wSinglet, wOut, wWork0] at *; omega
      · simp only [GateCode.target, wSinglet, wOut, wWork0] at *; omega
    have hev : ∀ o m code tgt, wWork0 n ≤ o → tgt ≠ c →
        ∀ g ∈ evalCircIntoCodes o m code tgt, g.target ≠ c := by
      intro o m code tgt ho htc g hg
      simp only [evalCircIntoCodes, List.mem_append, List.mem_map, List.mem_singleton] at hg
      rcases hg with ⟨_, _, rfl⟩ | rfl
      · simp only [GateCode.shift, GateCode.target, wSinglet, wOut, wWork0] at *; omega
      · exact htc
    simp only [evalAllCircsCodes, List.mem_append, List.mem_flatMap, List.mem_range] at hg
    rcases hg with (((((hg | hg) | hg) | hg) | ⟨i, _, hg | hg⟩) | ⟨i, _, hg | hg⟩)
    · exact h1 _ (by unfold wBlk1; omega) g hg
    · exact hev _ _ _ _ (by unfold wBlk1; omega) (by unfold wDoTest wSinglet wOut at *; omega) g hg
    · exact h1 _ (by unfold wBlk2; omega) g hg
    · exact hev _ _ _ _ (by unfold wBlk2; omega) (by unfold wBiasAcc wSinglet wOut at *; omega) g hg
    · exact h3 _ _ _ (by unfold wBlkU; omega) g hg
    · exact hev _ _ _ _ (by unfold wBlkU; omega) (by unfold wSelU wSinglet wOut at *; omega) g hg
    · exact h3 _ _ _ (by unfold wBlkV; omega) g hg
    · exact hev _ _ _ _ (by unfold wBlkV; omega) (by unfold wSelV wSinglet wOut at *; omega) g hg
  -- Step-by-step evaluation of each disjoint circuit block!
  -- Define intermediate states after each block group
  let s0 := initWitCoin O x w cr
  let blk1Codes := prepBlock1Codes n (wBlk1 n) ++
    evalCircIntoCodes (wBlk1 n) (mIn1 n) (doTestCircuits O (mIn1 n)).code (wDoTest n)
  let blk2Codes := prepBlock1Codes n (wBlk2 O n) ++
    evalCircIntoCodes (wBlk2 O n) (mIn1 n) (biasAccCircuits O (mIn1 n)).code (wBiasAcc n)
  let blkUCodes (i : ℕ) := prepBlock3Codes n (wBlkU O n i) false i ++
    evalCircIntoCodes (wBlkU O n i) (mIn3 n) (endpointCircuits O (mIn3 n)).code (wSelU n + i)
  let blkVCodes (i : ℕ) := prepBlock3Codes n (wBlkV O n i) true i ++
    evalCircIntoCodes (wBlkV O n i) (mIn3 n) (endpointCircuits O (mIn3 n)).code (wSelV n + i)
  -- Helper: wires in `[o, o + S)` and `tgt` are untouched by any list whose targets avoid them
  have hBlk1_targets : ∀ g ∈ blk1Codes,
      (wBlk1 n ≤ g.target ∧ g.target < wBlk1 n + blkSz1 O n) ∨ g.target = wDoTest n := by
    intro g hg
    simp only [blk1Codes, List.mem_append] at hg
    rcases hg with hg | hg
    · left
      simp only [prepBlock1Codes, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hg
      rcases hg with (hg | rfl) | ⟨j, hj, rfl⟩
      · obtain ⟨i, hi, rfl | rfl⟩ := mem_copyFrameCodes.mp hg <;>
          (simp only [GateCode.target, blkSz1, mIn1]; omega)
      · simp only [GateCode.target, blkSz1, mIn1]; omega
      · simp only [GateCode.target, blkSz1, mIn1]; omega
    · simp only [evalCircIntoCodes, List.mem_append, List.mem_map, List.mem_singleton] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩ | rfl
      · left
        have hcl := Reversible.isClassical_codes (W := blkSz1 O n)
          (n := mIn1 n) (z := mIn1 n + (doTestCircuits O (mIn1 n)).code.1.length)
          (gates := (doTestCircuits O (mIn1 n)).code.1) le_rfl (by unfold blkSz1; omega) g₀ hg₀
        have ht := classical_target_lt hcl
        simp only [GateCode.shift, GateCode.target]; omega
      · right; rfl
  have hBlk2_targets : ∀ g ∈ blk2Codes,
      (wBlk2 O n ≤ g.target ∧ g.target < wBlk2 O n + blkSz2 O n) ∨ g.target = wBiasAcc n := by
    intro g hg
    simp only [blk2Codes, List.mem_append] at hg
    rcases hg with hg | hg
    · left
      simp only [prepBlock1Codes, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hg
      rcases hg with (hg | rfl) | ⟨j, hj, rfl⟩
      · obtain ⟨i, hi, rfl | rfl⟩ := mem_copyFrameCodes.mp hg <;>
          (simp only [GateCode.target, blkSz2, mIn1]; omega)
      · simp only [GateCode.target, blkSz2, mIn1]; omega
      · simp only [GateCode.target, blkSz2, mIn1]; omega
    · simp only [evalCircIntoCodes, List.mem_append, List.mem_map, List.mem_singleton] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩ | rfl
      · left
        have hcl := Reversible.isClassical_codes (W := blkSz2 O n)
          (n := mIn1 n) (z := mIn1 n + (biasAccCircuits O (mIn1 n)).code.1.length)
          (gates := (biasAccCircuits O (mIn1 n)).code.1) le_rfl (by unfold blkSz2; omega) g₀ hg₀
        have ht := classical_target_lt hcl
        simp only [GateCode.shift, GateCode.target]; omega
      · right; rfl
  have hBlkU_targets : ∀ i < n, ∀ g ∈ blkUCodes i,
      (wBlkU O n i ≤ g.target ∧ g.target < wBlkU O n i + blkSz3 O n) ∨ g.target = wSelU n + i := by
    intro i hi g hg
    simp only [blkUCodes, List.mem_append] at hg
    rcases hg with hg | hg
    · left
      simp only [prepBlock3Codes, Bool.false_eq_true, ↓reduceIte, List.append_nil,
        List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hg
      rcases hg with ((hg | rfl) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
      · obtain ⟨a, ha, rfl | rfl⟩ := mem_copyFrameCodes.mp hg <;>
          (simp only [GateCode.target, blkSz3, mIn3]; omega)
      · simp only [GateCode.target, blkSz3, mIn3]; omega
      · simp only [GateCode.target, blkSz3, mIn3]; omega
      · simp only [GateCode.target, blkSz3, mIn3]; omega
    · simp only [evalCircIntoCodes, List.mem_append, List.mem_map, List.mem_singleton] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩ | rfl
      · left
        have hcl := Reversible.isClassical_codes (W := blkSz3 O n)
          (n := mIn3 n) (z := mIn3 n + (endpointCircuits O (mIn3 n)).code.1.length)
          (gates := (endpointCircuits O (mIn3 n)).code.1) le_rfl (by unfold blkSz3; omega) g₀ hg₀
        have ht := classical_target_lt hcl
        simp only [GateCode.shift, GateCode.target]; omega
      · right; rfl
  have hBlkV_targets : ∀ i < n, ∀ g ∈ blkVCodes i,
      (wBlkV O n i ≤ g.target ∧ g.target < wBlkV O n i + blkSz3 O n) ∨ g.target = wSelV n + i := by
    intro i hi g hg
    simp only [blkVCodes, List.mem_append] at hg
    rcases hg with hg | hg
    · left
      simp only [prepBlock3Codes, ↓reduceIte,
        List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hg
      rcases hg with (((hg | rfl) | rfl) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
      · obtain ⟨a, ha, rfl | rfl⟩ := mem_copyFrameCodes.mp hg <;>
          (simp only [GateCode.target, blkSz3, mIn3]; omega)
      · simp only [GateCode.target, blkSz3, mIn3]; omega
      · simp only [GateCode.target, blkSz3, mIn3]; omega
      · simp only [GateCode.target, blkSz3, mIn3]; omega
      · simp only [GateCode.target, blkSz3, mIn3]; omega
    · simp only [evalCircIntoCodes, List.mem_append, List.mem_map, List.mem_singleton] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩ | rfl
      · left
        have hcl := Reversible.isClassical_codes (W := blkSz3 O n)
          (n := mIn3 n) (z := mIn3 n + (endpointCircuits O (mIn3 n)).code.1.length)
          (gates := (endpointCircuits O (mIn3 n)).code.1) le_rfl (by unfold blkSz3; omega) g₀ hg₀
        have ht := classical_target_lt hcl
        simp only [GateCode.shift, GateCode.target]; omega
      · right; rfl
  -- Generic lemma to evaluate a single `prepBlock1 + evalCircIntoCodes` block!
  have eval_blk1_gen : ∀ (o tgt : ℕ) (circ : (m : ℕ) → Circuit signature m 1)
      (f : List Bool × List Bool → Bool)
      (heval : ∀ a b, (circ (encPair encBits encBits (a, b)).length).eval interpretation
        (fun i => (encPair encBits encBits (a, b))[i]) 0 = f (a, b))
      (S : Fin (singleWidth O n) → Bool)
      (ho : 2 * n + 1 + kLog n ≤ o)
      (hfit : o + (mIn1 n + (circ (mIn1 n)).code.1.length + 1) ≤ singleWidth O n)
      (htgt : tgt < singleWidth O n) (htgt_lt : tgt < o)
      (hS0 : ∀ a < n, readBit S a = x.getD a false)
      (hScr : ∀ j : Fin (1 + kLog n), readBit S (2 * n + j.val) = cr j)
      (hStgt : readBit S tgt = false)
      (hSblk : ∀ p < mIn1 n + (circ (mIn1 n)).code.1.length + 1, readBit S (o + p) = false),
      readBit (GateCode.classicalRun (prepBlock1Codes n o ++
        evalCircIntoCodes o (mIn1 n) (circ (mIn1 n)).code tgt) S) tgt = f (x, List.ofFn cr) := by
    intro o tgt circ f heval S ho hfit htgt htgt_lt hS0 hScr hStgt hSblk
    rw [GateCode.classicalRun_append]
    set xs := frame x ++ List.ofFn cr
    have hxs_len : xs.length = mIn1 n := by simp [xs, length_frame, mIn1, n]; omega
    have hprep := readBit_classicalRun_prepBlock1Codes ho (by unfold mIn1 at hfit; omega) rfl cr
      hS0 hScr (fun p hp => hSblk p (by unfold mIn1; omega))
    have hblk_after : ∀ p < mIn1 n + (circ (mIn1 n)).code.1.length + 1,
        readBit (GateCode.classicalRun (prepBlock1Codes n o) S) (o + p) = xs.getD p false := by
      intro p hp
      by_cases hp1 : p < mIn1 n
      · exact hprep.2 p hp1
      · rw [hprep.1 (o + p) (Or.inr (by unfold mIn1 at hp1; omega)), hSblk p hp,
          List.getD_eq_default _ _ (by omega)]
    have hev := readBit_classicalRun_evalCircIntoCodes (circ (mIn1 n)).code hfit htgt
      (Or.inl htgt_lt) hxs_len hblk_after
    rw [hev.2, hprep.1 tgt (Or.inl htgt_lt), hStgt, Bool.false_xor]
    have hxs_eq : xs = encPair encBits encBits (x, List.ofFn cr) := by
      simp [xs, encPair_apply, encBits_apply]
    have hlen_eq : (encPair encBits encBits (x, List.ofFn cr)).length = mIn1 n := by
      rw [← hxs_eq, hxs_len]
    have heq_out := Circuit.eval_eq_evalOutput
      (circ (mIn1 n)) (fun i : Fin (mIn1 n) => xs[i.val]'(by omega)) 0
    have hcode2 : ((circ (mIn1 n)).code.2).getD 0 0 = ((circ (mIn1 n)).outputs 0).toNat := by
      simp [Circuit.code]
    rw [hcode2]
    have hofFn : List.ofFn (fun i : Fin (mIn1 n) => xs[i.val]'(by omega)) = xs := by
      apply List.ext_getElem (by simp [hxs_len])
      intro a ha1 ha2; simp
    rw [hofFn] at heq_out
    rw [← heq_out]
    have hcast : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (v : Fin m₁ → Bool),
        (circ m₁).eval interpretation v 0 =
        (circ m₂).eval interpretation (fun i => v (i.cast hm.symm)) 0 := by
      intro m₁ m₂ hm; subst hm; intro v; rfl
    rw [hcast hlen_eq.symm _]
    have hv_eq : (fun i : Fin (encPair encBits encBits (x, List.ofFn cr)).length =>
        xs[(i.cast hlen_eq).val]'(by omega)) =
        (fun i => (encPair encBits encBits (x, List.ofFn cr))[i]) := by
      have hget : ∀ (l₁ l₂ : List Bool) (hl : l₁ = l₂) (k : ℕ) (h1 : k < l₁.length) (h2 : k < l₂.length),
          l₁[k]'h1 = l₂[k]'h2 := by rintro _ _ rfl _ _ _; rfl
      funext i; exact hget xs _ hxs_eq i.val _ _
    rw [hv_eq]
    exact heval x (List.ofFn cr)
  -- Generic lemma to evaluate a single `prepBlock3 + evalCircIntoCodes` block!
  have eval_blk3_gen : ∀ (o tgt : ℕ) (isV : Bool) (i : ℕ) (hi : i < n)
      (S : Fin (singleWidth O n) → Bool)
      (ho : 2 * n + 1 + kLog n ≤ o)
      (hfit : o + (mIn3 n + (endpointCircuits O (mIn3 n)).code.1.length + 1) ≤ singleWidth O n)
      (htgt : tgt < singleWidth O n) (htgt_lt : tgt < o)
      (hS0 : ∀ a < n, readBit S a = x.getD a false)
      (hScr : ∀ j : Fin (1 + kLog n), readBit S (2 * n + j.val) = cr j)
      (hStgt : readBit S tgt = false)
      (hSblk : ∀ p < mIn3 n + (endpointCircuits O (mIn3 n)).code.1.length + 1, readBit S (o + p) = false),
      readBit (GateCode.classicalRun (prepBlock3Codes n o isV i ++
        evalCircIntoCodes o (mIn3 n) (endpointCircuits O (mIn3 n)).code tgt) S) tgt =
      O.endpoint (x, isV :: (List.ofFn cr ++ (List.replicate i true ++ List.replicate (n - i) false))) := by
    intro o tgt isV i hi S ho hfit htgt htgt_lt hS0 hScr hStgt hSblk
    rw [GateCode.classicalRun_append]
    set rest := isV :: (List.ofFn cr ++ (List.replicate i true ++ List.replicate (n - i) false))
    set xs := frame x ++ rest
    have hxs_len : xs.length = mIn3 n := by simp [xs, rest, length_frame, mIn3, n]; omega
    have hprep := readBit_classicalRun_prepBlock3Codes isV hi ho (by unfold mIn3 at hfit; omega) rfl cr
      hS0 hScr (fun p hp => hSblk p (by unfold mIn3; omega))
    have hblk_after : ∀ p < mIn3 n + (endpointCircuits O (mIn3 n)).code.1.length + 1,
        readBit (GateCode.classicalRun (prepBlock3Codes n o isV i) S) (o + p) = xs.getD p false := by
      intro p hp
      by_cases hp1 : p < mIn3 n
      · exact hprep.2 p hp1
      · rw [hprep.1 (o + p) (Or.inr (by unfold mIn3 at hp1; omega)), hSblk p hp,
          List.getD_eq_default _ _ (by omega)]
    have hev := readBit_classicalRun_evalCircIntoCodes (endpointCircuits O (mIn3 n)).code hfit htgt
      (Or.inl htgt_lt) hxs_len hblk_after
    rw [hev.2, hprep.1 tgt (Or.inl htgt_lt), hStgt, Bool.false_xor]
    have hxs_eq : xs = encPair encBits encBits (x, rest) := by
      simp [xs, encPair_apply, encBits_apply]
    have hlen_eq : (encPair encBits encBits (x, rest)).length = mIn3 n := by
      rw [← hxs_eq, hxs_len]
    have heq_out := Circuit.eval_eq_evalOutput
      (endpointCircuits O (mIn3 n)) (fun j : Fin (mIn3 n) => xs[j.val]'(by omega)) 0
    have hcode2 : ((endpointCircuits O (mIn3 n)).code.2).getD 0 0 =
        ((endpointCircuits O (mIn3 n)).outputs 0).toNat := by
      simp [Circuit.code]
    rw [hcode2]
    have hofFn : List.ofFn (fun j : Fin (mIn3 n) => xs[j.val]'(by omega)) = xs := by
      apply List.ext_getElem (by simp [hxs_len])
      intro a ha1 ha2; simp
    rw [hofFn] at heq_out
    rw [← heq_out]
    have hcast : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (v : Fin m₁ → Bool),
        (endpointCircuits O m₁).eval interpretation v 0 =
        (endpointCircuits O m₂).eval interpretation (fun j => v (j.cast hm.symm)) 0 := by
      intro m₁ m₂ hm; subst hm; intro v; rfl
    rw [hcast hlen_eq.symm _]
    have hv_eq : (fun j : Fin (encPair encBits encBits (x, rest)).length =>
        xs[(j.cast hlen_eq).val]'(by omega)) =
        (fun j => (encPair encBits encBits (x, rest))[j]) := by
      have hget : ∀ (l₁ l₂ : List Bool) (hl : l₁ = l₂) (k : ℕ) (h1 : k < l₁.length) (h2 : k < l₂.length),
          l₁[k]'h1 = l₂[k]'h2 := by rintro _ _ rfl _ _ _; rfl
      funext j; exact hget xs _ hxs_eq j.val _ _
    rw [hv_eq]
    exact eval_endpointCircuits O x rest
  -- Now read off each target wire cleanly using disjointness of blocks!
  set s1 := GateCode.classicalRun blk1Codes s0
  set s2 := GateCode.classicalRun blk2Codes s1
  set s3 := GateCode.classicalRun ((List.range n).flatMap blkUCodes) s2
  have hYeq : Y = GateCode.classicalRun ((List.range n).flatMap blkVCodes) s3 := by
    simp [Y, evalAllCircsCodes, s0, s1, s2, s3, blk1Codes, blk2Codes, blkUCodes, blkVCodes,
      GateCode.classicalRun_append, List.append_assoc]
  have hs0_x : ∀ a < n, readBit s0 a = x.getD a false := fun a ha => by
    dsimp only [n] at ha
    rw [readBit_initWitCoin, dite_eq_left ha]
  have hs0_cr : ∀ j : Fin (1 + kLog n), readBit s0 (2 * n + j.val) = cr j := fun j => by
    rw [readBit_initWitCoin]
    have hj : j.val < 1 + kLog x.length := j.isLt
    rw [dite_eq_right (by dsimp only [n]; omega), dite_eq_right (by dsimp only [n]; omega),
      dite_eq_left (by dsimp only [n]; omega)]
    congr 1; apply Fin.ext; dsimp [n]; omega
  have hs0_hi : ∀ c, wDoTest n ≤ c → readBit s0 c = false := fun c hc => by
    rw [readBit_initWitCoin]
    simp only [wDoTest, n] at hc
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  have h_s1_lo : ∀ c < wDoTest n, readBit s1 c = readBit s0 c := fun c hc =>
    readBit_classicalRun_of_forall_ne (fun g hg => by
      rcases hBlk1_targets g hg with h | h <;> (unfold wDoTest wBlk1 wWork0 at *; omega)) s0
  have h_s2_lo : ∀ c < wDoTest n, readBit s2 c = readBit s0 c := fun c hc =>
    (readBit_classicalRun_of_forall_ne (fun g hg => by
      rcases hBlk2_targets g hg with h | h <;> (unfold wDoTest wBiasAcc wBlk2 wWork0 at *; omega)) s1).trans
      (h_s1_lo c hc)
  have h_s3_lo : ∀ c < wDoTest n, readBit s3 c = readBit s0 c := fun c hc =>
    (readBit_classicalRun_of_forall_ne (fun g hg => by
      obtain ⟨i, hi, hg'⟩ := List.mem_flatMap.mp hg
      rcases hBlkU_targets i (List.mem_range.mp hi) g hg' with h | h <;>
        (unfold wDoTest wSelU wBlkU wWork0 at *; omega)) s2).trans (h_s2_lo c hc)
  -- Block 1: wDoTest
  have hDoTest_s1 : readBit s1 (wDoTest n) = O.doTest (x, List.ofFn cr) :=
    eval_blk1_gen (wBlk1 n) (wDoTest n) (doTestCircuits O) (O.doTest)
      (eval_doTestCircuits O) s0 (by unfold wBlk1 wWork0; omega)
      (by simp only [wBlk1, singleWidth, blkSz1]; omega) (by simp only [wDoTest, singleWidth, wWork0]; omega)
      (by simp only [wDoTest, wBlk1, wWork0]; omega) hs0_x hs0_cr (hs0_hi _ le_rfl)
      (fun p _ => hs0_hi _ (by simp only [wDoTest, wBlk1, wWork0]; omega))
  have hDoTest : readBit Y (wDoTest n) = O.doTest (x, List.ofFn cr) := by
    rw [hYeq]
    rw [readBit_classicalRun_of_forall_ne (fun g hg => by
      obtain ⟨i, hi, hg'⟩ := List.mem_flatMap.mp hg
      rcases hBlkV_targets i (List.mem_range.mp hi) g hg' with h | h <;>
        (unfold wDoTest wSelV wBlkV wWork0 at *; omega))]
    rw [readBit_classicalRun_of_forall_ne (fun g hg => by
      obtain ⟨i, hi, hg'⟩ := List.mem_flatMap.mp hg
      rcases hBlkU_targets i (List.mem_range.mp hi) g hg' with h | h <;>
        (unfold wDoTest wSelU wBlkU wWork0 at *; omega))]
    rw [readBit_classicalRun_of_forall_ne (fun g hg => by
      rcases hBlk2_targets g hg with h | h <;>
        (unfold wDoTest wBiasAcc wBlk2 wWork0 at *; omega))]
    exact hDoTest_s1
  -- Block 2: wBiasAcc
  have hBiasAcc_s2 : readBit s2 (wBiasAcc n) = O.biasAcc (x, List.ofFn cr) :=
    eval_blk1_gen (wBlk2 O n) (wBiasAcc n) (biasAccCircuits O) (O.biasAcc)
      (eval_biasAccCircuits O) s1 (by simp only [wBlk2, wWork0]; omega)
      (by simp only [wBlk2, singleWidth, blkSz2]; omega) (by simp only [wBiasAcc, singleWidth, wWork0]; omega)
      (by simp only [wBiasAcc, wBlk2, wWork0]; omega)
      (fun a ha => (h_s1_lo a (by unfold wDoTest; omega)).trans (hs0_x a ha))
      (fun j => (h_s1_lo _ (by unfold wDoTest; omega)).trans (hs0_cr j))
      ((readBit_classicalRun_of_forall_ne (fun g hg => by
        rcases hBlk1_targets g hg with h | h <;>
          (unfold wBiasAcc wDoTest wBlk1 wWork0 at *; omega)) s0).trans
        (hs0_hi _ (by unfold wDoTest wBiasAcc; omega)))
      (fun p _ => (readBit_classicalRun_of_forall_ne (fun g hg => by
        rcases hBlk1_targets g hg with h | h <;>
          (unfold wDoTest wBlk1 wBlk2 wWork0 at *; omega)) s0).trans
        (hs0_hi _ (by unfold wDoTest wBlk2 wWork0; omega)))
  have hBiasAcc : readBit Y (wBiasAcc n) = O.biasAcc (x, List.ofFn cr) := by
    rw [hYeq]
    rw [readBit_classicalRun_of_forall_ne (fun g hg => by
      obtain ⟨i, hi, hg'⟩ := List.mem_flatMap.mp hg
      rcases hBlkV_targets i (List.mem_range.mp hi) g hg' with h | h <;>
        (unfold wBiasAcc wSelV wBlkV wWork0 at *; omega))]
    rw [readBit_classicalRun_of_forall_ne (fun g hg => by
      obtain ⟨i, hi, hg'⟩ := List.mem_flatMap.mp hg
      rcases hBlkU_targets i (List.mem_range.mp hi) g hg' with h | h <;>
        (unfold wBiasAcc wSelU wBlkU wWork0 at *; omega))]
    exact hBiasAcc_s2
  -- Block U[i]: wSelU + i
  have hSelU_s3 : ∀ i < n, readBit s3 (wSelU n + i) =
      O.endpoint (x, false :: (List.ofFn cr ++ (List.replicate i true ++ List.replicate (n - i) false))) := by
    intro i hi
    have hsplit : List.range n = List.range i ++ [i] ++ (List.range (n - (i + 1))).map (· + (i + 1)) := by
      have h1 : List.range n = List.range (i + 1) ++ (List.range (n - (i + 1))).map (· + (i + 1)) := by
        apply List.ext_getElem (by simp; omega)
        intro k hk1 hk2
        by_cases hk : k < i + 1
        · rw [List.getElem_append_left (by simp; omega)]; simp
        · rw [List.getElem_append_right (by simp; omega)]; simp; omega
      rw [h1, List.range_succ]
    set preU := (List.range i).flatMap blkUCodes
    set postU := ((List.range (n - (i + 1))).map (· + (i + 1))).flatMap blkUCodes
    have hs3_eq : s3 = GateCode.classicalRun postU
        (GateCode.classicalRun (blkUCodes i) (GateCode.classicalRun preU s2)) := by
      simp [s3, preU, postU, hsplit, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, GateCode.classicalRun_append]
    rw [hs3_eq]
    rw [readBit_classicalRun_of_forall_ne (fun g hg => by
      obtain ⟨j, hj, hg'⟩ := List.mem_flatMap.mp hg
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
      have ha' := List.mem_range.mp ha
      rcases hBlkU_targets (a + (i + 1)) (by omega) g hg' with h | h <;>
        (unfold wSelU wBlkU wWork0 at *; omega))]
    have hpre_lo : ∀ c < wDoTest n, readBit (GateCode.classicalRun preU s2) c = readBit s0 c := fun c hc =>
      (readBit_classicalRun_of_forall_ne (fun g hg => by
        obtain ⟨j, hj, hg'⟩ := List.mem_flatMap.mp hg
        rcases hBlkU_targets j (by have := List.mem_range.mp hj; omega) g hg' with h | h <;>
          (unfold wDoTest wSelU wBlkU wWork0 at *; omega)) s2).trans (h_s2_lo c hc)
    have hpre_avoid : ∀ c, (c = wSelU n + i ∨ wBlkU O n i ≤ c) →
        readBit (GateCode.classicalRun preU s2) c = false := by
      intro c hc
      rw [readBit_classicalRun_of_forall_ne (fun g hg => by
        obtain ⟨j, hj, hg'⟩ := List.mem_flatMap.mp hg
        have hj' := List.mem_range.mp hj
        rcases hBlkU_targets j (by omega) g hg' with h | h
        · rcases hc with rfl | hc'
          · unfold wSelU wBlkU wWork0 at *; omega
          · unfold wBlkU at h hc'
            have hmul : (j + 1) * blkSz3 O n ≤ i * blkSz3 O n :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hmul; omega
        · rcases hc with rfl | hc'
          · omega
          · unfold wSelU wBlkU wWork0 at *; omega)]
      rw [readBit_classicalRun_of_forall_ne (fun g hg => by
        rcases hBlk2_targets g hg with h | h <;>
          (rcases hc with rfl | hc' <;> (unfold wSelU wBiasAcc wBlk2 wBlkU wWork0 at *; omega)))]
      rw [readBit_classicalRun_of_forall_ne (fun g hg => by
        rcases hBlk1_targets g hg with h | h <;>
          (rcases hc with rfl | hc' <;> (unfold wSelU wDoTest wBlk1 wBlkU wWork0 at *; omega)))]
      exact hs0_hi c (by rcases hc with rfl | hc' <;> (unfold wDoTest wSelU wBlkU wWork0 at *; omega))
    have hfitUi : wBlkU O n i + blkSz3 O n ≤ singleWidth O n := by
      unfold wBlkU singleWidth
      have hmul : (i + 1) * blkSz3 O n ≤ 2 * n * blkSz3 O n :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    exact eval_blk3_gen (wBlkU O n i) (wSelU n + i) false i hi (GateCode.classicalRun preU s2)
      (by simp only [wBlkU, wWork0]; omega) (by unfold blkSz3 at hfitUi; exact hfitUi)
      (by simp only [wSelU, singleWidth, wWork0]; omega) (by simp only [wSelU, wBlkU, wWork0]; omega)
      (fun a ha => (hpre_lo a (by unfold wDoTest; omega)).trans (hs0_x a ha))
      (fun j => (hpre_lo _ (by unfold wDoTest; omega)).trans (hs0_cr j))
      (hpre_avoid _ (Or.inl rfl))
      (fun p _ => hpre_avoid _ (Or.inr (by omega)))
  have hSelU : ∀ i < n, readBit Y (wSelU n + i) =
      O.endpoint (x, false :: (List.ofFn cr ++ (List.replicate i true ++ List.replicate (n - i) false))) := by
    intro i hi
    rw [hYeq, readBit_classicalRun_of_forall_ne (fun g hg => by
      obtain ⟨j, hj, hg'⟩ := List.mem_flatMap.mp hg
      rcases hBlkV_targets j (List.mem_range.mp hj) g hg' with h | h <;>
        (unfold wSelU wSelV wBlkV wWork0 at *; omega))]
    exact hSelU_s3 i hi
  -- Block V[i]: wSelV + i
  have hSelV : ∀ i < n, readBit Y (wSelV n + i) =
      O.endpoint (x, true :: (List.ofFn cr ++ (List.replicate i true ++ List.replicate (n - i) false))) := by
    intro i hi
    have hsplit : List.range n = List.range i ++ [i] ++ (List.range (n - (i + 1))).map (· + (i + 1)) := by
      have h1 : List.range n = List.range (i + 1) ++ (List.range (n - (i + 1))).map (· + (i + 1)) := by
        apply List.ext_getElem (by simp; omega)
        intro k hk1 hk2
        by_cases hk : k < i + 1
        · rw [List.getElem_append_left (by simp; omega)]; simp
        · rw [List.getElem_append_right (by simp; omega)]; simp; omega
      rw [h1, List.range_succ]
    set preV := (List.range i).flatMap blkVCodes
    set postV := ((List.range (n - (i + 1))).map (· + (i + 1))).flatMap blkVCodes
    rw [hYeq]
    have hYeq' : GateCode.classicalRun ((List.range n).flatMap blkVCodes) s3 =
        GateCode.classicalRun postV
          (GateCode.classicalRun (blkVCodes i) (GateCode.classicalRun preV s3)) := by
      simp [preV, postV, hsplit, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, GateCode.classicalRun_append]
    rw [hYeq']
    rw [readBit_classicalRun_of_forall_ne (fun g hg => by
      obtain ⟨j, hj, hg'⟩ := List.mem_flatMap.mp hg
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
      have ha' := List.mem_range.mp ha
      rcases hBlkV_targets (a + (i + 1)) (by omega) g hg' with h | h <;>
        (unfold wSelV wBlkV wWork0 at *; omega))]
    have hpre_lo : ∀ c < wDoTest n, readBit (GateCode.classicalRun preV s3) c = readBit s0 c := fun c hc =>
      (readBit_classicalRun_of_forall_ne (fun g hg => by
        obtain ⟨j, hj, hg'⟩ := List.mem_flatMap.mp hg
        rcases hBlkV_targets j (by have := List.mem_range.mp hj; omega) g hg' with h | h <;>
          (unfold wDoTest wSelV wBlkV wWork0 at *; omega)) s3).trans (h_s3_lo c hc)
    have hpre_avoid : ∀ c, (c = wSelV n + i ∨ wBlkV O n i ≤ c) →
        readBit (GateCode.classicalRun preV s3) c = false := by
      intro c hc
      rw [readBit_classicalRun_of_forall_ne (fun g hg => by
        obtain ⟨j, hj, hg'⟩ := List.mem_flatMap.mp hg
        have hj' := List.mem_range.mp hj
        rcases hBlkV_targets j (by omega) g hg' with h | h
        · rcases hc with rfl | hc'
          · unfold wSelV wBlkV wWork0 at *; omega
          · unfold wBlkV at h hc'
            have hmul : (n + j + 1) * blkSz3 O n ≤ (n + i) * blkSz3 O n :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hmul; omega
        · rcases hc with rfl | hc'
          · omega
          · unfold wSelV wBlkV wWork0 at *; omega)]
      rw [readBit_classicalRun_of_forall_ne (fun g hg => by
        obtain ⟨j, hj, hg'⟩ := List.mem_flatMap.mp hg
        have hj' := List.mem_range.mp hj
        rcases hBlkU_targets j hj' g hg' with h | h
        · rcases hc with rfl | hc'
          · unfold wSelV wBlkU wWork0 at *; omega
          · simp only [wBlkU, wBlkV] at h hc'
            have hmul : (j + 1) * blkSz3 O n ≤ (n + i) * blkSz3 O n :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hmul; omega
        · rcases hc with rfl | hc'
          · unfold wSelU wSelV at *; omega
          · unfold wSelU wBlkV wWork0 at *; omega)]
      rw [readBit_classicalRun_of_forall_ne (fun g hg => by
        rcases hBlk2_targets g hg with h | h <;>
          (rcases hc with rfl | hc' <;> (unfold wSelV wBiasAcc wBlk2 wBlkV wWork0 at *; omega)))]
      rw [readBit_classicalRun_of_forall_ne (fun g hg => by
        rcases hBlk1_targets g hg with h | h <;>
          (rcases hc with rfl | hc' <;> (unfold wSelV wDoTest wBlk1 wBlkV wWork0 at *; omega)))]
      exact hs0_hi c (by rcases hc with rfl | hc' <;> (unfold wDoTest wSelV wBlkV wWork0 at *; omega))
    have hfitVi : wBlkV O n i + blkSz3 O n ≤ singleWidth O n := by
      unfold wBlkV singleWidth
      have hmul : (n + i + 1) * blkSz3 O n ≤ 2 * n * blkSz3 O n :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    exact eval_blk3_gen (wBlkV O n i) (wSelV n + i) true i hi (GateCode.classicalRun preV s3)
      (by simp only [wBlkV, wWork0]; omega) (by unfold blkSz3 at hfitVi; exact hfitVi)
      (by simp only [wSelV, singleWidth, wWork0]; omega) (by simp only [wSelV, wBlkV, wWork0]; omega)
      (fun a ha => (hpre_lo a (by unfold wDoTest; omega)).trans (hs0_x a ha))
      (fun j => (hpre_lo _ (by unfold wDoTest; omega)).trans (hs0_cr j))
      (hpre_avoid _ (Or.inl rfl))
      (fun p _ => hpre_avoid _ (Or.inr (by omega)))
  refine ⟨hY_indep, ?_, ?_, ?_, ?_, ?_, ?_, hDoTest, hBiasAcc, hSelU, hSelV⟩
  · intro i
    rw [hlow (n + i.val) (by unfold wDoTest; omega), readBit_initWitCoin,
      dite_eq_right (by dsimp only [n]; omega), dite_eq_left (by dsimp only [n]; omega)]
    congr 1; apply Fin.ext; dsimp; omega
  · intro j
    rw [hlow (wCoin n + j.val) (by unfold wCoin wDoTest; omega)]
    exact hs0_cr j
  · rw [hlow (wA n) (by unfold wA wDoTest; omega), readBit_initWitCoin,
      dite_eq_right (by unfold wA; dsimp only [n]; omega), dite_eq_right (by unfold wA; dsimp only [n]; omega),
      dite_eq_right (by unfold wA; dsimp only [n]; omega)]
  · rw [hlow (wB n) (by unfold wB wDoTest; omega), readBit_initWitCoin,
      dite_eq_right (by unfold wB; dsimp only [n]; omega), dite_eq_right (by unfold wB; dsimp only [n]; omega),
      dite_eq_right (by unfold wB; dsimp only [n]; omega)]
  · rw [hnoSO (wSinglet n) (Or.inl rfl), readBit_initWitCoin,
      dite_eq_right (by unfold wSinglet; dsimp only [n]; omega), dite_eq_right (by unfold wSinglet; dsimp only [n]; omega),
      dite_eq_right (by unfold wSinglet; dsimp only [n]; omega)]
  · rw [hnoSO (wOut n) (Or.inr rfl), readBit_initWitCoin,
      dite_eq_right (by unfold wOut; dsimp only [n]; omega), dite_eq_right (by unfold wOut; dsimp only [n]; omega),
      dite_eq_right (by unfold wOut; dsimp only [n]; omega)]

/-- On any well-formed `inst : RawTriInstance`, `inst.sites.length ≤ (encodeRawTriInstance inst).length`
    and `inst.denom ≤ (encodeRawTriInstance inst).length`. -/
lemma sites_length_le_encode (inst : RawTriInstance) :
    inst.sites.length ≤ (encodeRawTriInstance inst).length := by
  unfold encodeRawTriInstance QAlgorithms.Complexity.encNat
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  omega

lemma denom_le_encode (inst : RawTriInstance) :
    inst.denom ≤ (encodeRawTriInstance inst).length := by
  unfold encodeRawTriInstance QAlgorithms.Complexity.encNat
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  omega

private lemma not_biasAccFn_and_doTestFn (isHeis : Bool) (inst : RawTriInstance) (cr : List Bool) :
    ¬(biasAccFn isHeis (encodeRawTriInstance inst, cr) = true ∧
      doTestFn isHeis (encodeRawTriInstance inst, cr) = true) := by
  rintro ⟨hb, hd⟩
  unfold doTestFn at hd
  unfold biasAccFn at hb
  rw [parseRawTuple_encode] at hd hb
  dsimp only at hd hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  have hmode : classifyMode isHeis (rawEdges inst.sites).length
      inst.aSign inst.aNum inst.bSign inst.bNum inst.denom = 2 := hd.1.1
  have hcf : cr.getD 0 false = false := by
    cases h0 : cr.getD 0 false <;> simp_all
  rw [List.getD_eq_getElem?_getD] at hcf
  simp [hmode, hcf] at hb

private lemma doTestFn_encode_lt (isHeis : Bool) (inst : RawTriInstance) (cr : List Bool)
    (hdt : doTestFn isHeis (encodeRawTriInstance inst, cr) = true) :
    ofBits ((cr.drop 1).take (hLog (encodeRawTriInstance inst).length)) < (rawEdges inst.sites).length := by
  unfold doTestFn at hdt
  rw [parseRawTuple_encode] at hdt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdt
  exact hdt.2

/-- Generic exact acceptance probability of `singleVerifierOf O` on any bitstring `x : List Bool`
    and unit witness `ψ : Qubits x.length`, given mutual exclusivity of `biasAcc`/`doTest` and
    an edge endpoint map `edgeOf`. -/
theorem singleVerifierOf_acceptProb_eq (O : VerifierOracle) (x : List Bool)
    (edgeOf : (Fin (1 + kLog x.length) → Bool) → ℕ × ℕ)
    (hmutex_all : ∀ cr : Fin (1 + kLog x.length) → Bool,
      ¬(O.biasAcc (x, List.ofFn cr) = true ∧ O.doTest (x, List.ofFn cr) = true))
    (hEdge_all : ∀ cr : Fin (1 + kLog x.length) → Bool,
      O.doTest (x, List.ofFn cr) = true →
        (edgeOf cr).1 < (edgeOf cr).2 ∧ (edgeOf cr).2 < x.length ∧
        ∀ (isV : Bool) (i : ℕ), i < x.length →
          O.endpoint (x, isV :: (List.ofFn cr ++ (List.replicate i true ++ List.replicate (x.length - i) false))) =
            decide (i = if isV then (edgeOf cr).2 else (edgeOf cr).1))
    (ψ : Qubits x.length) (hψ : ‖ψ‖ = 1) :
    (singleVerifierOf O).acceptProb x ψ =
      (1 / 2 ^ (1 + kLog x.length) : ℝ) *
        ∑ cr : Fin (1 + kLog x.length) → Bool,
          if O.biasAcc (x, List.ofFn cr) then (1 : ℝ)
          else if hdt : O.doTest (x, List.ofFn cr) then
            let e := edgeOf cr
            have hu : e.1 < x.length := lt_trans (hEdge_all cr hdt).1 (hEdge_all cr hdt).2.1
            have hv : e.2 < x.length := (hEdge_all cr hdt).2.1
            singletExpect x.length ⟨e.1, hu⟩ ⟨e.2, hv⟩ ψ
          else 0 := by
  let n := x.length
  set N := singleWidth O n
  have hwaN : wA n < N := by unfold N wA singleWidth wWork0; omega
  have hwbN : wB n < N := by unfold N wB singleWidth wWork0; omega
  have hcoin_le : wCoin n + (1 + kLog n) ≤ N := by unfold N wCoin singleWidth wWork0; omega
  have hwit_le : n + n ≤ N := by unfold N singleWidth wWork0; omega
  set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hs_norm : ‖s ^ (1 + kLog n)‖ ^ 2 = 1 / 2 ^ (1 + kLog n) := by
    rw [norm_pow, ← pow_mul, mul_comm, pow_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, inv_pow, Real.sq_sqrt (by norm_num), one_div, inv_pow]
  -- Split `singleGates` into HadamardLayer ++ classicalPre ++ [H(wA)] ++ classicalPost
  have hgates_split : singleGates O n =
      ((hadamardCodes (wCoin n) (1 + kLog n) ++ classicalPreCodes O n) ++ [(true, wA n, [])]) ++
      classicalPostCodes n := rfl
  change measureProb (Circuit.eval (Circuit.ofCodes N (singleGates O n))
      (embedState (blockEmb n hwit_le) (inputState N x) ψ)) (accepting N) = _
  rw [hgates_split, Circuit.ofCodes_append, Circuit.eval_append,
    Circuit.measureProb_eval_ofCodes (isClassical_classicalPostCodes O n)]
  -- State right after `hadamardCodes ++ classicalPreCodes`
  set Z : (Fin (1 + kLog n) → Bool) → (Fin n → Bool) → Fin N → Bool :=
    fun cr w => GateCode.classicalRun (classicalPreCodes O n) (initWitCoin O x w cr)
  have hAfterPre :
      Circuit.eval (Circuit.ofCodes N (hadamardCodes (wCoin n) (1 + kLog n) ++ classicalPreCodes O n))
        (embedState (blockEmb n hwit_le) (inputState N x) ψ) =
      ∑ cr : Fin (1 + kLog n) → Bool, s ^ (1 + kLog n) •
        ∑ w : Fin n → Bool, ψ.ofLp w • ket (Z cr w) := by
    rw [Circuit.ofCodes_append, Circuit.eval_append, embedState_eq_sum, map_sum, map_sum]
    have hH : ∀ w : Fin n → Bool,
        Circuit.eval (Circuit.ofCodes N (hadamardCodes (wCoin n) (1 + kLog n)))
          (ket (glue (blockEmb n hwit_le) w (inputState N x))) =
        ∑ cr : Fin (1 + kLog n) → Bool, s ^ (1 + kLog n) • ket (initWitCoin O x w cr) := by
      intro w
      refine eval_hadamardCodes_ket hcoin_le _ fun j => ?_
      have hne : ∀ a : Fin n, blockEmb n hwit_le a ≠ blockEmb (wCoin n) hcoin_le j := by
        intro a ha
        have := congrArg Fin.val ha
        simp only [blockEmb_apply_val, wCoin] at this
        omega
      rw [glue_of_not _ _ _ hne]
      simp [inputState, blockEmb_apply_val, wCoin, List.getElem?_eq_none (by omega : x.length ≤ j.val + 2 * n)]
    have hpre_ket : ∀ (Y : Fin N → Bool),
        Circuit.eval (Circuit.ofCodes N (classicalPreCodes O n)) (ket Y) =
          ket (GateCode.classicalRun (classicalPreCodes O n) Y) :=
      Circuit.eval_ofCodes_ket (isClassical_classicalPreCodes O n)
    simp_rw [map_smul, hH, map_sum, map_smul, hpre_ket, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun cr _ => ?_
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_comm]
  -- Apply `H(wA n)` to `hAfterPre`
  rw [Circuit.ofCodes_append, Circuit.eval_append, hAfterPre, map_sum]
  set HwA := Circuit.eval (Circuit.ofCodes N [(true, wA n, [])])
  have hHwA_ket : ∀ (X : Fin N → Bool),
      HwA (ket X) = s • (ket (Function.update X ⟨wA n, hwaN⟩ false) +
        (if X ⟨wA n, hwaN⟩ then (-1 : ℂ) else 1) • ket (Function.update X ⟨wA n, hwaN⟩ true)) := by
    intro X
    obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? N (true, wA n, []) = some g :=
      Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨hwaN, rfl⟩)
    have hC : Circuit.ofCodes N [(true, wA n, [])] = [g] := by simp [Circuit.ofCodes, hg]
    change Circuit.eval (Circuit.ofCodes N [(true, wA n, [])]) (ket X) = _
    rw [hC, Circuit.eval_cons, Circuit.eval_nil,
      GateCode.eval_toPlacedGate_hadamard_ket hg hwaN X, Fintype.sum_bool]
    cases hX : X ⟨wA n, hwaN⟩ <;> simp [hX, s, smul_add, smul_smul, add_comm]
  -- Helper: key properties of `Z cr w` for any `cr` and `w`
  have hZ_props (cr : Fin (1 + kLog n) → Bool) (w : Fin n → Bool) :
      let base := GateCode.classicalRun (evalAllCircsCodes O n) (initWitCoin O x (fun _ => false) cr)
      (∀ c, c < n ∨ (2 * n ≤ c ∧ c ≠ wA n ∧ c ≠ wB n) → readBit (Z cr w) c = readBit base c) ∧
      (∀ j : Fin (1 + kLog n), readBit (Z cr w) (wCoin n + j.val) = cr j) ∧
      readBit (Z cr w) (wSinglet n) = false ∧ readBit (Z cr w) (wOut n) = false ∧
      readBit (Z cr w) (wDoTest n) = O.doTest (x, List.ofFn cr) ∧
      readBit (Z cr w) (wBiasAcc n) = O.biasAcc (x, List.ofFn cr) := by
    intro base
    have hev := evalAllCircsCodes_spec O x w cr
    set B := GateCode.classicalRun (evalAllCircsCodes O n) (initWitCoin O x w cr)
    have hZ_eq : Z cr w = GateCode.classicalStep (false, wB n, [wA n])
        (GateCode.classicalRun (routeCodes n (wSelV n) (wB n))
          (GateCode.classicalRun (routeCodes n (wSelU n) (wA n)) B)) := by
      simp [Z, B, classicalPreCodes_eq, GateCode.classicalRun_append]
    have hkeep : ∀ c, (c < n ∨ (2 * n ≤ c ∧ c ≠ wA n ∧ c ≠ wB n)) →
        readBit (Z cr w) c = readBit B c := by
      intro c hc
      rw [hZ_eq, GateCode.readBit_classicalStep]
      have hcB : c ≠ wB n := by rcases hc with h | h; unfold wB; omega; exact h.2.2
      simp only [GateCode.target, hcB, false_and, decide_false, Bool.false_and, Bool.xor_false]
      rw [readBit_classicalRun_of_forall_ne (fun g hg => by
        obtain ⟨i, hi, hg'⟩ := List.mem_flatMap.mp hg
        have := List.mem_range.mp hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
        rcases hg' with rfl | rfl <;> simp only [GateCode.target_mk]
        · exact hcB.symm
        · rcases hc with h | h <;> omega)]
      rw [readBit_classicalRun_of_forall_ne (fun g hg => by
        obtain ⟨i, hi, hg'⟩ := List.mem_flatMap.mp hg
        have := List.mem_range.mp hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
        rcases hg' with rfl | rfl <;> simp only [GateCode.target_mk]
        · rcases hc with h | h; unfold wA; omega; exact h.2.1.symm
        · rcases hc with h | h <;> omega)]
    refine ⟨fun c hc => (hkeep c hc).trans (hev.1 c (by rcases hc with h | h; exact Or.inl h; exact Or.inr h.1)),
      fun j => (hkeep (wCoin n + j.val) (Or.inr ⟨by unfold wCoin; omega, by unfold wCoin wA; omega, by unfold wCoin wB; omega⟩)).trans (hev.2.2.1 j),
      (hkeep (wSinglet n) (Or.inr ⟨by unfold wSinglet; omega, by unfold wSinglet wA; omega, by unfold wSinglet wB; omega⟩)).trans hev.2.2.2.2.2.1,
      (hkeep (wOut n) (Or.inr ⟨by unfold wOut; omega, by unfold wOut wA; omega, by unfold wOut wB; omega⟩)).trans hev.2.2.2.2.2.2.1,
      (hkeep (wDoTest n) (Or.inr ⟨by unfold wDoTest; omega, by unfold wDoTest wA; omega, by unfold wDoTest wB; omega⟩)).trans hev.2.2.2.2.2.2.2.1,
      (hkeep (wBiasAcc n) (Or.inr ⟨by unfold wBiasAcc; omega, by unfold wBiasAcc wA; omega, by unfold wBiasAcc wB; omega⟩)).trans hev.2.2.2.2.2.2.2.2.1⟩
  -- For any `Y : Fin N → Bool`, only `cr_Y := fun j => Y (blockEmb (wCoin n) hcoin_le j)` contributes!
  set branchVec : (Fin (1 + kLog n) → Bool) → Qubits N :=
    fun cr => HwA (∑ w : Fin n → Bool, ψ.ofLp w • ket (Z cr w))
  have hbranch_coin : ∀ (cr : Fin (1 + kLog n) → Bool) (Y : Fin N → Bool),
      (∃ j : Fin (1 + kLog n), Y (blockEmb (wCoin n) hcoin_le j) ≠ cr j) →
      (branchVec cr).ofLp Y = 0 := by
    intro cr Y ⟨j, hj⟩
    simp only [branchVec, map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hHwA_ket]
    refine Finset.sum_eq_zero fun w _ => ?_
    have hZcr : Z cr w (blockEmb (wCoin n) hcoin_le j) = cr j := by
      have h1 := (hZ_props cr w).2.1 j
      have hlt : wCoin n + j.val < N := by omega
      rw [readBit_of_lt _ hlt] at h1
      exact (congrArg (Z cr w) (Fin.ext (by simp [blockEmb_apply_val]; omega))).trans h1
    have hne_wA : blockEmb (wCoin n) hcoin_le j ≠ ⟨wA n, hwaN⟩ := by
      intro h; have := congrArg Fin.val h; simp [blockEmb_apply_val, wCoin, wA] at this; omega
    have hne0 : Y ≠ Function.update (Z cr w) ⟨wA n, hwaN⟩ false := fun heq =>
      hj (by rw [heq, Function.update_of_ne hne_wA, hZcr])
    have hne1 : Y ≠ Function.update (Z cr w) ⟨wA n, hwaN⟩ true := fun heq =>
      hj (by rw [heq, Function.update_of_ne hne_wA, hZcr])
    cases Z cr w ⟨wA n, hwaN⟩ <;> simp [ket_apply, hne0, hne1]
  -- Total amplitude at `Y` is `s^(1+kLog n) * (branchVec cr_Y).ofLp Y`
  have hAmpY (Y : Fin N → Bool) :
      (∑ cr : Fin (1 + kLog n) → Bool,
        HwA (s ^ (1 + kLog n) • ∑ w : Fin n → Bool, ψ.ofLp w • ket (Z cr w))).ofLp Y =
      s ^ (1 + kLog n) * (branchVec (fun j => Y (blockEmb (wCoin n) hcoin_le j))).ofLp Y := by
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single (fun j => Y (blockEmb (wCoin n) hcoin_le j))]
    · intro cr _ hne
      have hex : ∃ j, Y (blockEmb (wCoin n) hcoin_le j) ≠ cr j := by
        by_contra hall; push Not at hall; exact hne (funext fun j => (hall j).symm)
      rw [hbranch_coin cr Y hex, mul_zero]
    · simp
  -- Split the `measureProb` sum by `cr = fun j => Y (blockEmb (wCoin n) hcoin_le j)`
  have hTotalSplit :
      (∑ Y : Fin N → Bool,
        if GateCode.classicalRun (classicalPostCodes n) Y ∈ accepting N then
          ‖(∑ cr : Fin (1 + kLog n) → Bool,
            HwA (s ^ (1 + kLog n) • ∑ w : Fin n → Bool, ψ.ofLp w • ket (Z cr w))).ofLp Y‖ ^ 2
        else 0) =
      (1 / 2 ^ (1 + kLog n) : ℝ) *
        ∑ cr : Fin (1 + kLog n) → Bool,
          ∑ Y : Fin N → Bool,
            if GateCode.classicalRun (classicalPostCodes n) Y ∈ accepting N then
              ‖(branchVec cr).ofLp Y‖ ^ 2
            else 0 := by
    rw [Finset.mul_sum]
    have hinner : ∀ cr : Fin (1 + kLog n) → Bool,
        (1 / 2 ^ (1 + kLog n) : ℝ) *
          (∑ Y : Fin N → Bool,
            if GateCode.classicalRun (classicalPostCodes n) Y ∈ accepting N then
              ‖(branchVec cr).ofLp Y‖ ^ 2
            else 0) =
        ∑ Y : Fin N → Bool with (fun j => Y (blockEmb (wCoin n) hcoin_le j)) = cr,
          if GateCode.classicalRun (classicalPostCodes n) Y ∈ accepting N then
            ‖(∑ cr' : Fin (1 + kLog n) → Bool,
              HwA (s ^ (1 + kLog n) • ∑ w : Fin n → Bool, ψ.ofLp w • ket (Z cr' w))).ofLp Y‖ ^ 2
          else 0 := by
      intro cr
      rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun Y : Fin N → Bool => (fun j => Y (blockEmb (wCoin n) hcoin_le j)) = cr)]
      have hzero : (∑ Y ∈ Finset.univ.filter (fun Y : Fin N → Bool =>
            ¬(fun j => Y (blockEmb (wCoin n) hcoin_le j)) = cr),
          (1 / 2 ^ (1 + kLog n) : ℝ) *
            if GateCode.classicalRun (classicalPostCodes n) Y ∈ accepting N then
              ‖(branchVec cr).ofLp Y‖ ^ 2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun Y hY => ?_
        have hne := (Finset.mem_filter.mp hY).2
        have hex : ∃ j, Y (blockEmb (wCoin n) hcoin_le j) ≠ cr j := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rw [hbranch_coin cr Y hex]; simp
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun Y hY => ?_
      have hcr := (Finset.mem_filter.mp hY).2
      rw [hAmpY Y, hcr, norm_mul, mul_pow, hs_norm]
      split_ifs <;> simp
    simp_rw [hinner]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun Y : Fin N → Bool =>
      fun j => Y (blockEmb (wCoin n) hcoin_le j)) (fun _ _ => Finset.mem_univ _)]
  rw [hTotalSplit]
  congr 1
  -- Now evaluate each branch `cr`!
  refine Finset.sum_congr rfl fun cr _ => ?_
  -- Mutual exclusivity: `doTestFn` and `biasAccFn` are never both `true`!
  have hmutex : ¬(O.biasAcc (x, List.ofFn cr) = true ∧ O.doTest (x, List.ofFn cr) = true) :=
    hmutex_all cr
  -- Helper: any `Y` with `(branchVec cr).ofLp Y ≠ 0` has `wSinglet = false, wOut = false, wDoTest = dT, wBiasAcc = bA`
  have hsupp (Y : Fin N → Bool) (hY : (branchVec cr).ofLp Y ≠ 0) :
      readBit Y (wSinglet n) = false ∧ readBit Y (wOut n) = false ∧
      readBit Y (wDoTest n) = O.doTest (x, List.ofFn cr) ∧
      readBit Y (wBiasAcc n) = O.biasAcc (x, List.ofFn cr) := by
    have hex : ∃ w : Fin n → Bool,
        Y = Function.update (Z cr w) ⟨wA n, hwaN⟩ false ∨
        Y = Function.update (Z cr w) ⟨wA n, hwaN⟩ true := by
      by_contra hno; push Not at hno
      apply hY
      simp only [branchVec, map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hHwA_ket]
      refine Finset.sum_eq_zero fun w _ => ?_
      cases Z cr w ⟨wA n, hwaN⟩ <;> simp [ket_apply, (hno w).1, (hno w).2]
    obtain ⟨w, rfl | rfl⟩ := hex <;>
    · have hp := hZ_props cr w
      have hupd (c : ℕ) (hc : c < N) (hne : c ≠ wA n) (b : Bool) :
          readBit (Function.update (Z cr w) ⟨wA n, hwaN⟩ b) c = readBit (Z cr w) c := by
        rw [readBit_of_lt _ hc, readBit_of_lt _ hc, Function.update_of_ne (by intro h; exact hne (congrArg Fin.val h))]
      exact ⟨(hupd _ (by unfold N wSinglet singleWidth wWork0; omega) (by unfold wSinglet wA; omega) _).trans hp.2.2.1,
        (hupd _ (by unfold N wOut singleWidth wWork0; omega) (by unfold wOut wA; omega) _).trans hp.2.2.2.1,
        (hupd _ (by unfold N wDoTest singleWidth wWork0; omega) (by unfold wDoTest wA; omega) _).trans hp.2.2.2.2.1,
        (hupd _ (by unfold N wBiasAcc singleWidth wWork0; omega) (by unfold wBiasAcc wA; omega) _).trans hp.2.2.2.2.2⟩
  -- Case split on `biasAccFn` and `doTestFn`
  by_cases hba : O.biasAcc (x, List.ofFn cr) = true
  · rw [ite_eq_left hba]
    have hdt : O.doTest (x, List.ofFn cr) = false := by
      cases hd : O.doTest (x, List.ofFn cr)
      · rfl
      · exact absurd ⟨hba, hd⟩ hmutex
    have hall_acc : (∑ Y : Fin N → Bool,
        if GateCode.classicalRun (classicalPostCodes n) Y ∈ accepting N then
          ‖(branchVec cr).ofLp Y‖ ^ 2 else 0) = ∑ Y : Fin N → Bool, ‖(branchVec cr).ofLp Y‖ ^ 2 := by
      refine Finset.sum_congr rfl fun Y _ => ?_
      by_cases hY : (branchVec cr).ofLp Y = 0
      · simp [hY]
      · obtain ⟨hS, hO, hD, hB⟩ := hsupp Y hY
        have hacc : GateCode.classicalRun (classicalPostCodes n) Y ∈ accepting N := by
          rw [classicalPostCodes_accepting O n Y hS hO, hD, hB, hdt, hba]; rfl
        rw [ite_eq_left hacc]
    rw [hall_acc, ← EuclideanSpace.norm_sq_eq]
    change ‖HwA (∑ w : Fin n → Bool, ψ.ofLp w • ket (Z cr w))‖ ^ 2 = 1
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
    have hZinj : Function.Injective (Z cr) := by
      intro w₁ w₂ heq
      have hinv := congrArg (GateCode.classicalUnrun (classicalPreCodes O n)) heq
      rw [GateCode.classicalUnrun_classicalRun (isClassical_classicalPreCodes O n),
          GateCode.classicalUnrun_classicalRun (isClassical_classicalPreCodes O n)] at hinv
      funext i
      have hbi := congrArg (fun f => readBit f (n + i.val)) hinv
      simp only [readBit_initWitCoin, show ¬(n + i.val < x.length) by dsimp only [n]; omega, ↓reduceDIte,
        show n + i.val < 2 * x.length by dsimp only [n]; omega] at hbi
      convert hbi using 1 <;> exact congrArg _ (Fin.ext (by dsimp only [n]; omega))
    have hsum_Z : ∀ Y : Fin N → Bool,
        ‖(∑ w : Fin n → Bool, ψ.ofLp w • ket (Z cr w)).ofLp Y‖ ^ 2 =
          ∑ w : Fin n → Bool, if Z cr w = Y then ‖ψ.ofLp w‖ ^ 2 else 0 := by
      intro Y
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]
      by_cases hex : ∃ w : Fin n → Bool, Z cr w = Y
      · obtain ⟨w₀, rfl⟩ := hex
        rw [Finset.sum_eq_single w₀ (fun w _ hw => by simp [(hZinj.ne hw).symm]) (by simp),
          Finset.sum_eq_single w₀ (fun w _ hw => by simp [hZinj.ne hw]) (by simp)]
        simp
      · push Not at hex
        have h0 : ∀ w : Fin n → Bool, (if Y = Z cr w then ψ.ofLp w else 0) = 0 := fun w => by
          simp [Ne.symm (hex w)]
        have h1 : ∀ w : Fin n → Bool, (if Z cr w = Y then ‖ψ.ofLp w‖ ^ 2 else 0) = 0 := fun w => by
          simp [hex w]
        simp [h0, h1]
    simp_rw [hsum_Z]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  · rw [ite_eq_right hba]
    have hbaf : O.biasAcc (x, List.ofFn cr) = false := Bool.eq_false_iff.mpr hba
    by_cases hdt : O.doTest (x, List.ofFn cr) = true
    · rw [dite_eq_left hdt]
      -- Extract the chosen edge `e = (u, v)` with `u < v < n`
      set e := edgeOf cr
      have hEdge_cr := hEdge_all cr hdt
      have huv : e.1 < e.2 := hEdge_cr.1
      have hv : e.2 < n := hEdge_cr.2.1
      have hu : e.1 < n := lt_trans huv hv
      let uF : Fin n := ⟨e.1, hu⟩
      let vF : Fin n := ⟨e.2, hv⟩
      have huvF : uF ≠ vF := fun h => by have := congrArg Fin.val h; dsimp [uF, vF] at this; omega
      -- Characterize `Z cr w` completely for every `w : Fin n → Bool`
      set base := GateCode.classicalRun (evalAllCircsCodes O n)
        (initWitCoin O x (fun _ => false) cr)
      have hZ_char : ∀ (w : Fin n → Bool) (c : ℕ),
          readBit (Z cr w) c =
            if c = wA n then w uF
            else if c = wB n then xor (w vF) (w uF)
            else if c = n + e.1 then false
            else if c = n + e.2 then false
            else if hcn : n ≤ c ∧ c < 2 * n then w ⟨c - n, by omega⟩
            else readBit base c := by
        intro w c
        have hev := evalAllCircsCodes_spec O x w cr
        set B := GateCode.classicalRun (evalAllCircsCodes O n) (initWitCoin O x w cr)
        have hEnd (isV : Bool) (i : ℕ) (hi : i < n) :
            O.endpoint (x, isV :: (List.ofFn cr ++ (List.replicate i true ++ List.replicate (n - i) false))) =
              decide (i = if isV then e.2 else e.1) :=
          hEdge_cr.2.2 isV i hi
        have hSelU_hot : ∀ i < n, readBit B (wSelU n + i) = decide (i = e.1) := fun i hi => by
          rw [hev.2.2.2.2.2.2.2.2.2.1 i hi, hEnd false i hi]; rfl
        have hSelV_hot : ∀ i < n, readBit B (wSelV n + i) = decide (i = e.2) := fun i hi => by
          rw [hev.2.2.2.2.2.2.2.2.2.2 i hi, hEnd true i hi]; rfl
        set B1 := GateCode.classicalRun (routeCodes n (wSelU n) (wA n)) B
        have hB1 := classicalRun_routeCodes_oneHot (by unfold wSelU; omega) (by unfold wA; omega)
          (Or.inl (by unfold wA wSelU; omega)) hwaN hu B hev.2.2.2.1 hSelU_hot
        set B2 := GateCode.classicalRun (routeCodes n (wSelV n) (wB n)) B1
        have hB1_B : readBit B1 (wB n) = false := by
          rw [hB1 (wB n), ite_eq_right (by unfold wA wB; omega),
            ite_eq_right (by unfold wB; omega)]
          exact hev.2.2.2.2.1
        have hB1_selV : ∀ i < n, readBit B1 (wSelV n + i) = decide (i = e.2) := fun i hi => by
          rw [hB1 (wSelV n + i), ite_eq_right (by unfold wA wSelV; omega),
            ite_eq_right (by unfold wSelV; omega)]
          exact hSelV_hot i hi
        have hB2 := classicalRun_routeCodes_oneHot (by unfold wSelV; omega) (by unfold wB; omega)
          (Or.inl (by unfold wB wSelV; omega)) hwbN hv B1 hB1_B hB1_selV
        have hZ_eq : Z cr w = GateCode.classicalStep (false, wB n, [wA n]) B2 := by
          simp [Z, B, B1, B2, classicalPreCodes_eq, GateCode.classicalRun_append]
        rw [hZ_eq, GateCode.readBit_classicalStep]
        have hB2_wA : readBit B2 (wA n) = w uF := by
          rw [hB2 (wA n), ite_eq_right (by unfold wA wB; omega), ite_eq_right (by unfold wA; omega),
            hB1 (wA n), ite_eq_left rfl]
          exact hev.2.1 uF
        have hB2_wB : readBit B2 (wB n) = w vF := by
          rw [hB2 (wB n), ite_eq_left rfl, hB1 (n + e.2), ite_eq_right (by unfold wA; omega),
            ite_eq_right (by omega)]
          exact hev.2.1 vF
        by_cases hcA : c = wA n
        · subst hcA
          simp only [GateCode.target, show wA n ≠ wB n by unfold wA wB; omega, false_and,
            decide_false, Bool.false_and, Bool.xor_false, ↓reduceIte, hB2_wA]
        · rw [ite_eq_right hcA]
          by_cases hcB : c = wB n
          · subst hcB
            simp only [GateCode.target, GateCode.controls, List.all_cons, List.all_nil, Bool.and_true,
              hwbN, and_true, decide_true, Bool.true_and, ↓reduceIte, hB2_wA, hB2_wB]
          · rw [ite_eq_right hcB]
            simp only [GateCode.target, hcB, false_and, decide_false, Bool.false_and, Bool.xor_false]
            rw [hB2 c, ite_eq_right hcB]
            by_cases hcu : c = n + e.1
            · subst hcu
              rw [ite_eq_right (by omega), hB1 (n + e.1), ite_eq_right (by unfold wA; omega),
                ite_eq_left rfl, ite_eq_left rfl]
            · rw [ite_eq_right hcu]
              by_cases hcv : c = n + e.2
              · subst hcv; simp
              · rw [ite_eq_right hcv, ite_eq_right hcv, hB1 c, ite_eq_right hcA, ite_eq_right hcu]
                by_cases hcn : n ≤ c ∧ c < 2 * n
                · rw [dite_eq_left hcn]
                  have := hev.2.1 ⟨c - n, by omega⟩
                  rwa [show n + (c - n) = c by omega] at this
                · rw [dite_eq_right hcn]
                  exact hev.1 c (by omega)
      -- Define `Ytarget w` for `w` with `w uF = false ∧ w vF = true`
      let Ytarget : (Fin n → Bool) → Fin N → Bool :=
        fun w => Function.update (Z cr w) ⟨wA n, hwaN⟩ true
      let swapUV : (Fin n → Bool) → Fin n → Bool :=
        fun w => Function.update (Function.update w uF true) vF false
      have hYtarget_bits (w : Fin n → Bool) (hwu : w uF = false) (hwv : w vF = true) (c : ℕ) :
          readBit (Ytarget w) c =
            if c = wA n then true
            else if c = wB n then true
            else if c = n + e.1 then false
            else if c = n + e.2 then false
            else if hcn : n ≤ c ∧ c < 2 * n then w ⟨c - n, by omega⟩
            else readBit base c := by
        by_cases hcN : c < N
        · rw [readBit_of_lt _ hcN]
          by_cases hcA : c = wA n
          · subst hcA; simp [Ytarget]
          · rw [ite_eq_right hcA]
            have hne : (⟨c, hcN⟩ : Fin N) ≠ ⟨wA n, hwaN⟩ := fun h => hcA (congrArg Fin.val h)
            dsimp only [Ytarget]
            rw [Function.update_of_ne hne, ← readBit_of_lt (Z cr w) hcN, hZ_char w c,
              ite_eq_right hcA, hwu, hwv, Bool.xor_false]
        · rw [readBit_of_le _ (not_lt.mp hcN), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by unfold N singleWidth wWork0 at hcN; omega),
            ite_eq_right (by unfold N singleWidth wWork0 at hcN; omega),
            dite_eq_right (by unfold N singleWidth wWork0 at hcN; omega),
            readBit_of_le _ (not_lt.mp hcN)]
      -- Show `Z cr (swapUV w) = Ytarget w` when `w uF = false ∧ w vF = true`
      have hZ_swap (w : Fin n → Bool) (hwu : w uF = false) (hwv : w vF = true) :
          Z cr (swapUV w) = Ytarget w := by
        refine funext_readBit fun c => ?_
        rw [hZ_char (swapUV w) c, hYtarget_bits w hwu hwv c]
        have hsu : swapUV w uF = true := by simp [swapUV, huvF]
        have hsv : swapUV w vF = false := by simp [swapUV]
        rw [hsu, hsv, Bool.false_xor]
        split_ifs with h1 h2 h3 h4 h5
        · rfl
        · rfl
        · rfl
        · rfl
        · have hne1 : (⟨c - n, by omega⟩ : Fin n) ≠ uF := fun h => h3 (by have := congrArg Fin.val h; dsimp [uF] at this; omega)
          have hne2 : (⟨c - n, by omega⟩ : Fin n) ≠ vF := fun h => h4 (by have := congrArg Fin.val h; dsimp [vF] at this; omega)
          simp [swapUV, hne1, hne2]
        · rfl
      -- Compute `(branchVec cr).ofLp (Ytarget w) = s * (ψ w - ψ (swapUV w))`
      have hAmp_Ytarget (w : Fin n → Bool) (hwu : w uF = false) (hwv : w vF = true) :
          (branchVec cr).ofLp (Ytarget w) = s * (ψ.ofLp w - ψ.ofLp (swapUV w)) := by
        have hne_swap : w ≠ swapUV w := fun h => by
          have := congrFun h uF; simp [swapUV, huvF, hwu] at this
        have hOnlyTwo : ∀ w' : Fin n → Bool,
            (HwA (ket (Z cr w'))).ofLp (Ytarget w) =
              if w' = w then s else if w' = swapUV w then -s else 0 := by
          intro w'
          rw [hHwA_ket]
          have hne0 : Ytarget w ≠ Function.update (Z cr w') ⟨wA n, hwaN⟩ false := fun h => by
            have := congrFun h ⟨wA n, hwaN⟩; simp [Ytarget] at this
          have heq1_iff : Ytarget w = Function.update (Z cr w') ⟨wA n, hwaN⟩ true ↔
              w' = w ∨ w' = swapUV w := by
            constructor
            · intro h
              have hB : xor (w' vF) (w' uF) = true := by
                have hb := congrArg (fun f => readBit f (wB n)) h
                have hneBA : (⟨wB n, hwbN⟩ : Fin N) ≠ ⟨wA n, hwaN⟩ := by
                  intro hh; have := congrArg Fin.val hh; dsimp only at this; unfold wA wB at this; omega
                rw [hYtarget_bits w hwu hwv (wB n), ite_eq_right (by unfold wA wB; omega),
                  ite_eq_left rfl, readBit_of_lt (Function.update (Z cr w') ⟨wA n, hwaN⟩ true) hwbN,
                  Function.update_of_ne hneBA,
                  ← readBit_of_lt (Z cr w') hwbN, hZ_char w' (wB n),
                  ite_eq_right (by unfold wA wB; omega), ite_eq_left rfl] at hb
                exact hb.symm
              have hother : ∀ k : Fin n, k ≠ uF → k ≠ vF → w' k = w k := by
                intro k hku hkv
                have hklt : n + k.val < N := by unfold N singleWidth wWork0; omega
                have hneKA : (⟨n + k.val, hklt⟩ : Fin N) ≠ ⟨wA n, hwaN⟩ := by
                  intro hh; have := congrArg Fin.val hh; dsimp only at this; unfold wA at this; omega
                have hk := congrArg (fun f => readBit f (n + k.val)) h
                rw [hYtarget_bits w hwu hwv (n + k.val),
                  readBit_of_lt (Function.update (Z cr w') ⟨wA n, hwaN⟩ true) hklt,
                  Function.update_of_ne hneKA,
                  ← readBit_of_lt (Z cr w') hklt, hZ_char w' (n + k.val)] at hk
                have hkA : n + k.val ≠ wA n := by unfold wA; omega
                have hkB : n + k.val ≠ wB n := by unfold wB; omega
                have hku' : n + k.val ≠ n + e.1 := fun hh => hku (Fin.ext (by dsimp [uF]; omega))
                have hkv' : n + k.val ≠ n + e.2 := fun hh => hkv (Fin.ext (by dsimp [vF]; omega))
                simp only [hkA, hkB, hku', hkv', ↓reduceIte,
                  show n ≤ n + k.val ∧ n + k.val < 2 * n by omega, ↓reduceDIte,
                  Nat.add_sub_cancel_left] at hk
                exact hk.symm
              cases hwu' : w' uF <;> cases hwv' : w' vF
              · simp [hwu', hwv'] at hB
              · left; funext k
                by_cases hku : k = uF
                · subst hku; rw [hwu', hwu]
                · by_cases hkv : k = vF
                  · subst hkv; rw [hwv', hwv]
                  · exact hother k hku hkv
              · right; funext k
                by_cases hku : k = uF
                · subst hku; simp [swapUV, huvF, hwu']
                · by_cases hkv : k = vF
                  · subst hkv; simp [swapUV, hwv']
                  · simp [swapUV, hku, hkv, hother k hku hkv]
              · simp [hwu', hwv'] at hB
            · rintro (rfl | rfl)
              · rfl
              · rw [hZ_swap w hwu hwv]; simp [Ytarget]
          simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
            ket_apply, hne0, ↓reduceIte, zero_add]
          by_cases hw' : w' = w
          · rcases hw' with rfl
            have hZa : Z cr w' ⟨wA n, hwaN⟩ = false := by
              rw [← readBit_of_lt (Z cr w') hwaN, hZ_char w' (wA n), ite_eq_left rfl, hwu]
            simp [heq1_iff.mpr (Or.inl rfl), hZa]
          · by_cases hws : w' = swapUV w
            · rcases hws with rfl
              have hZa : Z cr (swapUV w) ⟨wA n, hwaN⟩ = true := by
                rw [hZ_swap w hwu hwv]; simp [Ytarget]
              simp [hw', heq1_iff.mpr (Or.inr rfl), hZa]
            · have hne1 : Ytarget w ≠ Function.update (Z cr w') ⟨wA n, hwaN⟩ true := fun h => by
                rcases heq1_iff.mp h with h1 | h2
                · exact hw' h1
                · exact hws h2
              cases Z cr w' ⟨wA n, hwaN⟩ <;> simp [hw', hws, hne1]
        simp only [branchVec, map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hOnlyTwo]
        rw [Finset.sum_eq_add w (swapUV w) hne_swap
          (fun w' _ hw => by simp [hw.1, hw.2]) (by simp) (by simp)]
        simp [hne_swap.symm]; ring
      -- Every accepting `Y` with `(branchVec cr).ofLp Y ≠ 0` equals `Ytarget w` for a unique `w` with `w uF = false ∧ w vF = true`
      have hYtarget_inj : ∀ w₁ w₂ : Fin n → Bool,
          w₁ uF = false → w₁ vF = true → w₂ uF = false → w₂ vF = true →
          Ytarget w₁ = Ytarget w₂ → w₁ = w₂ := by
        intro w₁ w₂ h1u h1v h2u h2v heq
        funext k
        by_cases hku : k = uF
        · subst hku; rw [h1u, h2u]
        · by_cases hkv : k = vF
          · subst hkv; rw [h1v, h2v]
          · have hk := congrArg (fun f => readBit f (n + k.val)) heq
            rw [hYtarget_bits w₁ h1u h1v (n + k.val), hYtarget_bits w₂ h2u h2v (n + k.val)] at hk
            have hkA : n + k.val ≠ wA n := by unfold wA; omega
            have hkB : n + k.val ≠ wB n := by unfold wB; omega
            have hku' : n + k.val ≠ n + e.1 := fun hh => hku (Fin.ext (by dsimp [uF]; omega))
            have hkv' : n + k.val ≠ n + e.2 := fun hh => hkv (Fin.ext (by dsimp [vF]; omega))
            simp only [hkA, hkB, hku', hkv', ↓reduceIte,
              show n ≤ n + k.val ∧ n + k.val < 2 * n by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left] at hk
            exact hk
      have hYtarget_acc (w : Fin n → Bool) (hwu : w uF = false) (hwv : w vF = true) :
          GateCode.classicalRun (classicalPostCodes n) (Ytarget w) ∈ accepting N := by
        have hp := hZ_props cr w
        have hupd (c : ℕ) (hc : c < N) (hne : c ≠ wA n) :
            readBit (Ytarget w) c = readBit (Z cr w) c := by
          rw [readBit_of_lt _ hc, readBit_of_lt _ hc]
          exact Function.update_of_ne (by intro h; exact hne (congrArg Fin.val h)) _ _
        rw [classicalPostCodes_accepting O n (Ytarget w)
          ((hupd _ (by unfold N wSinglet singleWidth wWork0; omega) (by unfold wSinglet wA; omega)).trans hp.2.2.1)
          ((hupd _ (by unfold N wOut singleWidth wWork0; omega) (by unfold wOut wA; omega)).trans hp.2.2.2.1),
          (hupd _ (by unfold N wDoTest singleWidth wWork0; omega) (by unfold wDoTest wA; omega)).trans hp.2.2.2.2.1,
          (hupd _ (by unfold N wBiasAcc singleWidth wWork0; omega) (by unfold wBiasAcc wA; omega)).trans hp.2.2.2.2.2,
          hdt, hbaf, hYtarget_bits w hwu hwv (wA n), hYtarget_bits w hwu hwv (wB n)]
        simp [show wB n ≠ wA n by unfold wA wB; omega]
      have hSupp_mem : ∀ Y : Fin N → Bool,
          GateCode.classicalRun (classicalPostCodes n) Y ∈ accepting N →
          (branchVec cr).ofLp Y ≠ 0 →
          ∃ w : Fin n → Bool, w uF = false ∧ w vF = true ∧ Y = Ytarget w := by
        intro Y hacc hnz
        obtain ⟨hS, hO, hD, hB⟩ := hsupp Y hnz
        rw [classicalPostCodes_accepting O n Y hS hO, hD, hB, hdt, hbaf] at hacc
        simp only [Bool.true_and, Bool.xor_false, Bool.and_eq_true] at hacc
        have hex : ∃ w' : Fin n → Bool,
            Y = Function.update (Z cr w') ⟨wA n, hwaN⟩ false ∨
            Y = Function.update (Z cr w') ⟨wA n, hwaN⟩ true := by
          by_contra hno; push Not at hno
          apply hnz
          simp only [branchVec, map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply,
            WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hHwA_ket]
          refine Finset.sum_eq_zero fun w' _ => ?_
          cases Z cr w' ⟨wA n, hwaN⟩ <;> simp [ket_apply, (hno w').1, (hno w').2]
        obtain ⟨w', hY0 | hY1⟩ := hex
        · exfalso
          have := congrArg (fun f => readBit f (wA n)) hY0
          rw [hacc.1, readBit_of_lt _ hwaN, Function.update_self] at this
          exact Bool.noConfusion this
        · have hBval : xor (w' vF) (w' uF) = true := by
            have hneBA : (⟨wB n, hwbN⟩ : Fin N) ≠ ⟨wA n, hwaN⟩ := by
              intro h; have := congrArg Fin.val h; dsimp only at this; unfold wA wB at this; omega
            have := congrArg (fun f => readBit f (wB n)) hY1
            rw [hacc.2, readBit_of_lt (Function.update (Z cr w') ⟨wA n, hwaN⟩ true) hwbN,
              Function.update_of_ne hneBA,
              ← readBit_of_lt (Z cr w') hwbN, hZ_char w' (wB n),
              ite_eq_right (by unfold wA wB; omega), ite_eq_left rfl] at this
            exact this.symm
          cases hwu' : w' uF <;> cases hwv' : w' vF
          · simp [hwu', hwv'] at hBval
          · exact ⟨w', hwu', hwv', hY1⟩
          · let w := Function.update (Function.update w' uF false) vF true
            have hwu : w uF = false := by simp [w, huvF]
            have hwv : w vF = true := by simp [w]
            have hsw : swapUV w = w' := by
              funext k
              by_cases hku : k = uF
              · subst hku; simp [swapUV, huvF, hwu']
              · by_cases hkv : k = vF
                · subst hkv; simp [swapUV, hwv']
                · simp [swapUV, w, hku, hkv]
            refine ⟨w, hwu, hwv, ?_⟩
            rw [hY1, ← hsw, hZ_swap w hwu hwv]; simp [Ytarget]
          · simp [hwu', hwv'] at hBval
      -- Now match the sum over accepting `Y` with `singletExpect n uF vF ψ`!
      set S_w := Finset.univ.filter fun w : Fin n → Bool => w uF = false ∧ w vF = true
      have hsum_eq : (∑ Y : Fin N → Bool,
          if GateCode.classicalRun (classicalPostCodes n) Y ∈ accepting N then
            ‖(branchVec cr).ofLp Y‖ ^ 2 else 0) =
          ∑ w ∈ S_w, ‖(branchVec cr).ofLp (Ytarget w)‖ ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ (S_w.image Ytarget))]
        · rw [Finset.sum_image (fun w₁ hw₁ w₂ hw₂ heq =>
            hYtarget_inj w₁ w₂ (Finset.mem_filter.mp hw₁).2.1 (Finset.mem_filter.mp hw₁).2.2
              (Finset.mem_filter.mp hw₂).2.1 (Finset.mem_filter.mp hw₂).2.2 heq)]
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [ite_eq_left (hYtarget_acc w (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp hw).2.2)]
        · intro Y _ hYnot
          by_cases hacc : GateCode.classicalRun (classicalPostCodes n) Y ∈ accepting N
          · rw [ite_eq_left hacc]
            by_cases hnz : (branchVec cr).ofLp Y = 0
            · simp [hnz]
            · exfalso
              obtain ⟨w, hwu, hwv, rfl⟩ := hSupp_mem Y hacc hnz
              exact hYnot (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu, hwv⟩, rfl⟩)
          · rw [ite_eq_right hacc]
      rw [hsum_eq]
      unfold singletExpect
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwu := (Finset.mem_filter.mp hw).2.1
      have hwv := (Finset.mem_filter.mp hw).2.2
      rw [hAmp_Ytarget w hwu hwv, norm_mul, mul_pow]
      have hs2 : ‖s‖ ^ 2 = (1 / 2 : ℝ) := by
        dsimp only [s]
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num), one_div]
      rw [hs2]
    · rw [dite_eq_right hdt]
      have hdtf : O.doTest (x, List.ofFn cr) = false := Bool.eq_false_iff.mpr hdt
      refine Finset.sum_eq_zero fun Y _ => ?_
      by_cases hY : (branchVec cr).ofLp Y = 0
      · simp [hY]
      · obtain ⟨hS, hO, hD, hB⟩ := hsupp Y hY
        have hrej : GateCode.classicalRun (classicalPostCodes n) Y ∉ accepting N := by
          rw [classicalPostCodes_accepting O n Y hS hO, hD, hB, hdtf, hbaf]; simp
        rw [ite_eq_right hrej]


/-- Specialization of `singleVerifierOf_acceptProb_eq` to `RawTriInstance`. -/
theorem singleVerifier_acceptProb_eq (isHeis : Bool) (inst : RawTriInstance)
    (ψ : Qubits (encodeRawTriInstance inst).length) (hψ : ‖ψ‖ = 1) :
    let x := encodeRawTriInstance inst
    let n := x.length
    let edges := rawEdges inst.sites
    (singleVerifier isHeis).acceptProb x ψ =
      (1 / 2 ^ (1 + kLog n) : ℝ) *
        ∑ cr : Fin (1 + kLog n) → Bool,
          if biasAccFn isHeis (x, List.ofFn cr) then (1 : ℝ)
          else if hdt : doTestFn isHeis (x, List.ofFn cr) then
            let rIdx := ofBits (((List.ofFn cr).drop 1).take (hLog n))
            let e := edges.getD rIdx (0, 0)
            have hu : e.1 < n := by
              have hrlt : rIdx < edges.length := doTestFn_encode_lt isHeis inst (List.ofFn cr) hdt
              have hmem : e ∈ rawEdges inst.sites := by
                dsimp only [e]; rw [List.getD_eq_getElem _ _ hrlt]; exact List.getElem_mem hrlt
              have hlt := (mem_rawEdges_iff.mp hmem).1
              exact lt_of_lt_of_le hlt (sites_length_le_encode inst)
            have hv : e.2 < n := by
              have hrlt : rIdx < edges.length := doTestFn_encode_lt isHeis inst (List.ofFn cr) hdt
              have hmem : e ∈ rawEdges inst.sites := by
                dsimp only [e]; rw [List.getD_eq_getElem _ _ hrlt]; exact List.getElem_mem hrlt
              have hlt := (mem_rawEdges_iff.mp hmem).2.1
              exact lt_of_lt_of_le hlt (sites_length_le_encode inst)
            singletExpect n ⟨e.1, hu⟩ ⟨e.2, hv⟩ ψ
          else 0 := by
  intro x n edges
  refine singleVerifierOf_acceptProb_eq (rawVerifierOracle isHeis) x
    (fun cr => edges.getD (ofBits (((List.ofFn cr).drop 1).take (hLog n))) (0, 0))
    (fun cr => not_biasAccFn_and_doTestFn isHeis inst (List.ofFn cr))
    (fun cr hdt => ?_) ψ hψ
  set rIdx := ofBits (((List.ofFn cr).drop 1).take (hLog n))
  set e := edges.getD rIdx (0, 0)
  have hdt_parts : classifyMode isHeis edges.length inst.aSign inst.aNum inst.bSign inst.bNum inst.denom = 2 ∧
      (List.ofFn cr).getD 0 false = false ∧ rIdx < edges.length := by
    have hdt' : doTestFn isHeis (encodeRawTriInstance inst, List.ofFn cr) = true := hdt
    unfold doTestFn at hdt'
    rw [parseRawTuple_encode] at hdt'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdt'
    refine ⟨hdt'.1.1, ?_, hdt'.2⟩
    cases h0 : (List.ofFn cr).getD 0 false <;> simp_all
  have he_mem : e ∈ rawEdges inst.sites := by
    dsimp only [e]; rw [List.getD_eq_getElem _ _ hdt_parts.2.2]; exact List.getElem_mem hdt_parts.2.2
  have he_spec := mem_rawEdges_iff.mp he_mem
  refine ⟨he_spec.2.2.1, lt_of_lt_of_le he_spec.2.1 (sites_length_le_encode inst), fun isV i hi => ?_⟩
  change endpointFn isHeis (x, isV :: (List.ofFn cr ++ (List.replicate i true ++ List.replicate (n - i) false))) = _
  unfold endpointFn
  have hlen_drop : ((List.ofFn cr).drop 1).length = kLog n := by simp [n]
  have hdrop2 : (isV :: (List.ofFn cr ++ (List.replicate i true ++ List.replicate (n - i) false))).drop 2 =
      (List.ofFn cr).drop 1 ++ (List.replicate i true ++ List.replicate (n - i) false) := by
    cases hcr_l : List.ofFn cr with
    | nil => have := congrArg List.length hcr_l; simp at this
    | cons c0 rs => simp
  have htakek : ((List.ofFn cr).drop 1 ++ (List.replicate i true ++ List.replicate (n - i) false)).take (kLog n) =
      (List.ofFn cr).drop 1 := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdropk : ((List.ofFn cr).drop 1 ++ (List.replicate i true ++ List.replicate (n - i) false)).drop (kLog n) =
      List.replicate i true ++ List.replicate (n - i) false := by
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  have hcnt : (List.replicate i true ++ List.replicate (n - i) false).count true = i := by
    simp [List.count_append, List.count_replicate]
  have hg1 : (isV :: (List.ofFn cr ++ (List.replicate i true ++ List.replicate (n - i) false))).getD 1 false =
      (List.ofFn cr).getD 0 false := by
    rw [List.getD_cons_succ, List.getD_append _ _ _ _ (by simp)]
  dsimp only [x]
  rw [parseRawTuple_encode]
  dsimp only
  rw [hdrop2, htakek, hdropk, hcnt, hg1, List.getD_cons_zero]
  have hrlt'' : ofBits (List.take (hLog (List.length (encodeRawTriInstance inst))) (List.ofFn cr).tail) <
      (rawEdges inst.sites).length := by simpa [rIdx, edges, n, x, List.drop_one] using hdt_parts.2.2
  simp only [hdt_parts.2.1, Bool.not_false, Bool.and_true]
  cases isV <;> simp [e, rIdx, edges, hdt_parts.1, hrlt'', Nat.min_eq_right hrlt''.le, x, n]
end AcceptanceProbability

/-! ## Section 4: Spectral Link and Final `PromiseQMA (2/3) (1/3)` Membership Theorems -/

section SpectralAndMembership

private lemma foldr_bit_testBit (bs : List Bool) (j : ℕ) :
    (bs.foldr Nat.bit 0).testBit j = bs.getD j false := by
  induction bs generalizing j with
  | nil => simp
  | cons b bs ih =>
    cases j with
    | zero => simp [Nat.testBit_bit_zero]
    | succ j => simp [Nat.testBit_bit_succ, ih]

/-- Bijection between `Fin k → Bool` and `Fin (2 ^ k)` via little-endian `ofBits`. -/
def bitsFinEquiv (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) where
  toFun r := ⟨ofBits (List.ofFn r), by
    simpa [ofBits, List.length_ofFn] using Nat.foldr_bit_lt (List.ofFn r)⟩
  invFun m i := m.val.testBit i.val
  left_inv r := by
    funext i
    simp [ofBits, foldr_bit_testBit, List.getD_eq_getElem, i.isLt]
  right_inv m := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    dsimp only [ofBits]
    rw [foldr_bit_testBit]
    by_cases hj : j < k
    · simp [List.getD_eq_getElem, hj]
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le m.isLt (Nat.pow_le_pow_right (by omega) (not_lt.mp hj)))).symm

/-- Exact Rayleigh quotient of `singletProj m u v` in terms of basis-state differences. -/
lemma rayleigh_singletProj_eq_sum {m : ℕ} {u v : Fin m} (huv : u ≠ v) (φ : Fin (2 ^ m) → ℂ) :
    rayleigh (singletProj m u v) φ =
      (1 / 2 : ℝ) * ∑ s : Fin (2 ^ m) with s.val.testBit u.val = false ∧ s.val.testBit v.val = true,
        ‖φ s - φ (bitSwap m u v s)‖ ^ 2 := by
  have hterm : rayleigh (singletProj m u v) φ =
      (1 / 2 : ℝ) * ∑ s : Fin (2 ^ m), (star (φ s) * (φ s - φ (bitSwap m u v s))).re := by
    unfold rayleigh singletProj
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      show ((2 : ℂ)⁻¹) = (((1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; norm_num,
      Complex.re_ofReal_mul]
    congr 1
    simp only [dotProduct, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.star_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 2
    rw [Matrix.mulVec, dotProduct]
    unfold swapOp
    simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (bitSwap m u v s)]
    · simp
    · intro c _ hc
      have hne : s ≠ bitSwap m u v c := fun h => hc (by rw [h, bitSwap_bitSwap])
      simp [hne]
    · simp
  rw [hterm]
  congr 1
  let S01 := Finset.univ.filter fun s : Fin (2 ^ m) =>
    s.val.testBit u.val = false ∧ s.val.testBit v.val = true
  let S10 := Finset.univ.filter fun s : Fin (2 ^ m) =>
    s.val.testBit u.val = true ∧ s.val.testBit v.val = false
  have hzero : ∀ s : Fin (2 ^ m), s ∉ S01 → s ∉ S10 →
      (star (φ s) * (φ s - φ (bitSwap m u v s))).re = 0 := by
    intro s h1 h2
    have heq : s.val.testBit u.val = s.val.testBit v.val := by
      simp only [S01, S10, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      cases hu : s.val.testBit u.val <;> cases hv : s.val.testBit v.val <;> simp_all
    simp [bitSwap, heq]
  have hdisj : Disjoint S01 S10 := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [S01, S10, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.1] at h2; exact Bool.noConfusion h2.1
  have hsub : (∑ s : Fin (2 ^ m), (star (φ s) * (φ s - φ (bitSwap m u v s))).re) =
      (∑ s ∈ S01, (star (φ s) * (φ s - φ (bitSwap m u v s))).re) +
      (∑ s ∈ S10, (star (φ s) * (φ s - φ (bitSwap m u v s))).re) := by
    rw [← Finset.sum_union hdisj, ← Finset.sum_subset (Finset.subset_univ (S01 ∪ S10))]
    intro s _ hs
    rw [Finset.mem_union, not_or] at hs
    exact hzero s hs.1 hs.2
  have hS10 : (∑ s ∈ S10, (star (φ s) * (φ s - φ (bitSwap m u v s))).re) =
      ∑ s ∈ S01, (star (φ (bitSwap m u v s)) * (φ (bitSwap m u v s) - φ s)).re := by
    refine Finset.sum_bij (fun s _ => bitSwap m u v s) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [S01, S10, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
      rw [bitSwap_testBit, bitSwap_testBit]
      simp [huv', Ne.symm huv', hs.1, hs.2]
    · intro s₁ _ s₂ _ heq
      have := congrArg (bitSwap m u v) heq
      simpa [bitSwap_bitSwap] using this
    · intro s hs
      refine ⟨bitSwap m u v s, ?_, bitSwap_bitSwap m u v s⟩
      simp only [S01, S10, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
      rw [bitSwap_testBit, bitSwap_testBit]
      simp [huv', Ne.symm huv', hs.1, hs.2]
    · intro s _; rw [bitSwap_bitSwap]
  rw [hsub, hS10, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Complex.add_re]
  have halg : star (φ s) * (φ s - φ (bitSwap m u v s)) +
      star (φ (bitSwap m u v s)) * (φ (bitSwap m u v s) - φ s) =
      star (φ s - φ (bitSwap m u v s)) * (φ s - φ (bitSwap m u v s)) := by
    rw [star_sub]; ring
  rw [halg, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Decomposition of `singletExpect n u v ψ` (for `u < v < m ≤ n`) as the sum over suffix
    assignments `z : Fin (n - m) → Bool` of `rayleigh (singletProj m u v) (slice ψ z)`. -/
lemma singletExpect_eq_sum_rayleigh {m n : ℕ} (hmn : m ≤ n) {u v : Fin m} (huv : u ≠ v)
    (ψ : Qubits n) :
    let uN : Fin n := ⟨u.val, lt_of_lt_of_le u.isLt hmn⟩
    let vN : Fin n := ⟨v.val, lt_of_lt_of_le v.isLt hmn⟩
    singletExpect n uN vN ψ =
      ∑ z : Fin (n - m) → Bool,
        rayleigh (singletProj m u v) (fun s => ψ.ofLp fun i =>
          if hi : i.val < m then (bitsFinEquiv m).symm s ⟨i.val, hi⟩ else z ⟨i.val - m, by omega⟩) := by
  intro uN vN
  simp_rw [rayleigh_singletProj_eq_sum huv, ← Finset.mul_sum]
  unfold singletExpect
  congr 1
  let eSplit : (Fin n → Bool) ≃ Fin (2 ^ m) × (Fin (n - m) → Bool) :=
    { toFun := fun w => (bitsFinEquiv m (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩),
                         fun j => w ⟨m + j.val, by omega⟩)
      invFun := fun p i =>
        if hi : i.val < m then (bitsFinEquiv m).symm p.1 ⟨i.val, hi⟩
        else p.2 ⟨i.val - m, by omega⟩
      left_inv := fun w => by
        funext i
        by_cases hi : i.val < m
        · simp only [hi, ↓reduceDIte, Equiv.symm_apply_apply]
        · simp only [hi, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun ⟨s, z⟩ => by
        apply Prod.ext
        · have : (fun i : Fin m => if hi : i.val < m then (bitsFinEquiv m).symm s ⟨i.val, hi⟩
              else z ⟨i.val - m, by omega⟩) = (bitsFinEquiv m).symm s := by
            funext i; simp [i.isLt]
          simp [this]
        · funext j; simp [show ¬(m + j.val < m) by omega] }
  rw [Finset.sum_filter]
  simp_rw [Finset.sum_filter]
  trans (∑ p : Fin (2 ^ m) × (Fin (n - m) → Bool),
    if p.1.val.testBit u.val = false ∧ p.1.val.testBit v.val = true then
      ‖ψ.ofLp (eSplit.symm p) - ψ.ofLp (eSplit.symm (bitSwap m u v p.1, p.2))‖ ^ 2
    else 0)
  · rw [← eSplit.sum_comp]
    refine Finset.sum_congr rfl fun w _ => ?_
    have htb (k : Fin m) : (eSplit w).1.val.testBit k.val = w ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ := by
      change (bitsFinEquiv m).symm (bitsFinEquiv m (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩)) k = _
      rw [Equiv.symm_apply_apply]
    have hcond : (w uN = false ∧ w vN = true) ↔
        ((eSplit w).1.val.testBit u.val = false ∧ (eSplit w).1.val.testBit v.val = true) := by
      rw [htb u, htb v]
    rw [if_congr hcond rfl rfl]
    split_ifs with h
    · congr 2
      have h1 : eSplit.symm (eSplit w) = w := eSplit.left_inv w
      have h2 : eSplit.symm (bitSwap m u v (eSplit w).1, (eSplit w).2) =
          Function.update (Function.update w uN true) vN false := by
        funext i
        dsimp only [eSplit, Equiv.coe_fn_symm_mk]
        by_cases hi : i.val < m
        · simp only [hi, ↓reduceDIte]
          change (bitSwap m u v (eSplit w).1).val.testBit i.val = _
          rw [bitSwap_testBit, htb u, htb v]
          by_cases hiu : i = uN
          · subst hiu
            have hne : uN ≠ vN := fun hh => huv (Fin.ext (by simpa [uN, vN] using congrArg Fin.val hh))
            simpa [uN, hne, htb v] using h.2
          · by_cases hiv : i = vN
            · subst hiv
              have hne : vN.val ≠ u.val := fun hh => huv (Fin.ext hh.symm)
              simpa [vN, hne, htb u] using h.1
            · have hiu' : i.val ≠ u.val := fun hh => hiu (Fin.ext hh)
              have hiv' : i.val ≠ v.val := fun hh => hiv (Fin.ext hh)
              simp only [hiu', hiv', ↓reduceIte, Function.update_of_ne hiv, Function.update_of_ne hiu]
              exact htb ⟨i.val, hi⟩
        · simp only [hi, ↓reduceDIte]
          have hiu : i ≠ uN := fun hh => hi (by rw [hh]; exact u.isLt)
          have hiv : i ≠ vN := fun hh => hi (by rw [hh]; exact v.isLt)
          rw [Function.update_of_ne hiv, Function.update_of_ne hiu]
          change w ⟨m + (i.val - m), _⟩ = w i
          congr 1; apply Fin.ext; dsimp; omega
      rw [h1, h2]
    · rfl
  · rw [Fintype.sum_prod_type_right]; rfl

/-- Sum of `singletExpect` over all `rawEdges inst.sites` equals the sum of `rayleigh G.qmcOp`
    over suffix slices of `ψ`. -/
lemma sum_rawEdges_singletExpect (inst : RawTriInstance) (hwf : inst.WellFormed)
    (ψ : Qubits (encodeRawTriInstance inst).length) :
    let n := (encodeRawTriInstance inst).length
    let G := inst.toGraph hwf
    let hmn : G.numQubits ≤ n := by
      simpa [G, RawTriInstance.toGraph, InducedTriangularGraph.numQubits, rawSitesToPoints] using
        sites_length_le_encode inst
    (∑ r ∈ Finset.range (rawEdges inst.sites).length,
      if hr : r < (rawEdges inst.sites).length then
        let e := (rawEdges inst.sites).getD r (0, 0)
        have hmem : e ∈ rawEdges inst.sites := by
          dsimp only [e]; rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
        singletExpect n ⟨e.1, lt_of_lt_of_le (mem_rawEdges_iff.mp hmem).1 (sites_length_le_encode inst)⟩
          ⟨e.2, lt_of_lt_of_le (mem_rawEdges_iff.mp hmem).2.1 (sites_length_le_encode inst)⟩ ψ
      else 0) =
    ∑ z : Fin (n - G.numQubits) → Bool,
      rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
        if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
        else z ⟨i.val - G.numQubits, by omega⟩) := by
  intro n G hmn
  have hnum : G.numQubits = inst.sites.length := by
    simp [G, RawTriInstance.toGraph, InducedTriangularGraph.numQubits, rawSitesToPoints]
  have hbij : (∑ r ∈ Finset.range (rawEdges inst.sites).length,
      if hr : r < (rawEdges inst.sites).length then
        let e := (rawEdges inst.sites).getD r (0, 0)
        have hmem : e ∈ rawEdges inst.sites := by
          dsimp only [e]; rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
        singletExpect n ⟨e.1, lt_of_lt_of_le (mem_rawEdges_iff.mp hmem).1 (sites_length_le_encode inst)⟩
          ⟨e.2, lt_of_lt_of_le (mem_rawEdges_iff.mp hmem).2.1 (sites_length_le_encode inst)⟩ ψ
      else 0) =
      ∑ e ∈ G.edges, singletExpect n ⟨e.1.val, lt_of_lt_of_le e.1.isLt hmn⟩
        ⟨e.2.val, lt_of_lt_of_le e.2.isLt hmn⟩ ψ := by
    refine Finset.sum_bij (fun r hr =>
      let hr' := Finset.mem_range.mp hr
      let e := (rawEdges inst.sites)[r]'hr'
      have hmem := mem_rawEdges_iff.mp (List.getElem_mem hr')
      (⟨e.1, hnum ▸ hmem.1⟩, ⟨e.2, hnum ▸ hmem.2.1⟩)) ?_ ?_ ?_ ?_
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      have hmem := mem_rawEdges_iff.mp (List.getElem_mem hr')
      simp only [InducedTriangularGraph.edges, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hmem.2.2.1, ?_⟩
      have hadj := (triAdjNat_iff_triAdj _ _ _ _).mp hmem.2.2.2
      simpa [G, RawTriInstance.toGraph, rawSitesToPoints] using hadj
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := Finset.mem_range.mp hr₁
      have h2 := Finset.mem_range.mp hr₂
      have hp : (rawEdges inst.sites)[r₁]'h1 = (rawEdges inst.sites)[r₂]'h2 := by
        rcases Prod.mk.inj heq with ⟨ha, hb⟩
        exact Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
      exact (List.Nodup.getElem_inj_iff (rawEdges_nodup inst.sites)).mp hp
    · rintro ⟨a, b⟩ hab
      simp only [InducedTriangularGraph.edges, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      have ha : a.val < inst.sites.length := hnum ▸ a.isLt
      have hb : b.val < inst.sites.length := hnum ▸ b.isLt
      have hadj : triAdjNat inst.sites[a.val].1 inst.sites[a.val].2 inst.sites[b.val].1 inst.sites[b.val].2 = true := by
        rw [triAdjNat_iff_triAdj]; simpa [G, RawTriInstance.toGraph, rawSitesToPoints] using hab.2
      have hmem : (a.val, b.val) ∈ rawEdges inst.sites := mem_rawEdges_iff.mpr ⟨ha, hb, hab.1, hadj⟩
      obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨r, Finset.mem_range.mpr hr, ?_⟩
      apply Prod.ext <;> apply Fin.ext <;> simp [hget]
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      simp [hr', List.getD_eq_getElem _ _ hr']
  rw [hbij]
  have hstep : ∀ e ∈ G.edges,
      singletExpect n ⟨e.1.val, lt_of_lt_of_le e.1.isLt hmn⟩ ⟨e.2.val, lt_of_lt_of_le e.2.isLt hmn⟩ ψ =
      ∑ z : Fin (n - G.numQubits) → Bool,
        rayleigh (singletProj G.numQubits e.1 e.2) (fun s => ψ.ofLp fun i =>
          if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
          else z ⟨i.val - G.numQubits, by omega⟩) := by
    intro e he
    have hlt := (Finset.mem_filter.mp he).2.1
    exact singletExpect_eq_sum_rayleigh hmn (fun h => by have := congrArg Fin.val h; omega) ψ
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold InducedTriangularGraph.qmcOp
  rw [rayleigh_sum]

/-- Counting lemma for ceiling division: the number of `s < L` satisfying `s * den < L * num`
    is `K_bias := (L * num + den - 1) / den`, which satisfies `L * num ≤ K_bias * den < L * num + den`. -/
lemma card_bias_bounds {L num den : ℕ} (hden : 0 < den) (hnum : num ≤ den) :
    let K := (Finset.univ.filter fun r : Fin (kLog L) → Bool =>
      ofBits (List.ofFn r) * den < 2 ^ kLog L * num).card
    (num : ℝ) / den ≤ (K : ℝ) / (2 ^ kLog L : ℝ) ∧
    (K : ℝ) / (2 ^ kLog L : ℝ) < (num : ℝ) / den + 1 / (2 ^ kLog L : ℝ) := by
  intro K
  set M := 2 ^ kLog L
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hden_pos : (0 : ℝ) < (den : ℝ) := by positivity
  have hKeq : K = ((Finset.range M).filter (fun s => s * den < M * num)).card := by
    dsimp only [K]
    refine Finset.card_bij (fun r _ => (bitsFinEquiv (kLog L) r).val) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hr ⊢
      exact ⟨(bitsFinEquiv (kLog L) r).isLt, hr⟩
    · intro r₁ _ r₂ _ heq
      exact (bitsFinEquiv (kLog L)).injective (Fin.ext heq)
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_range] at hs
      refine ⟨(bitsFinEquiv (kLog L)).symm ⟨s, hs.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hval : ofBits (List.ofFn ((bitsFinEquiv (kLog L)).symm ⟨s, hs.1⟩)) = s :=
          congrArg Fin.val ((bitsFinEquiv (kLog L)).apply_symm_apply ⟨s, hs.1⟩)
        rw [hval]; exact hs.2
      · exact congrArg Fin.val ((bitsFinEquiv (kLog L)).apply_symm_apply ⟨s, hs.1⟩)
  let c := (M * num + den - 1) / den
  have hc_le_M : c ≤ M := by
    dsimp only [c]
    have hsub : M * num + den - 1 < M * num + den := Nat.sub_lt (by omega) one_pos
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hden).mpr (by rw [Nat.succ_eq_add_one]; nlinarith))
  have hiff : ∀ s < M, s * den < M * num ↔ s < c := by
    intro s _
    dsimp only [c]
    constructor
    · intro h
      exact (Nat.lt_div_iff_mul_lt hden).mpr (by omega)
    · intro h
      have := (Nat.lt_div_iff_mul_lt hden).mp h
      omega
  have hK_eq_c : K = c := by
    rw [hKeq]
    have hset : (Finset.range M).filter (fun s => s * den < M * num) = Finset.range c := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ⟨hs, hlt⟩; exact (hiff s hs).mp hlt
      · intro hs; exact ⟨lt_of_lt_of_le hs hc_le_M, (hiff s (lt_of_lt_of_le hs hc_le_M)).mpr hs⟩
    rw [hset, Finset.card_range]
  rw [hK_eq_c]
  have hmul_lo : M * num ≤ c * den := by
    dsimp only [c]
    have hdm := Nat.div_add_mod (M * num + den - 1) den
    rw [mul_comm] at hdm
    have hmod := Nat.mod_lt (M * num + den - 1) hden
    omega
  have hmul_hi : c * den < M * num + den := by
    dsimp only [c]
    have := Nat.div_mul_le_self (M * num + den - 1) den
    omega
  have hMeq : (2 : ℝ) ^ kLog L = (M : ℝ) := by dsimp only [M]; push_cast; rfl
  rw [hMeq]
  constructor
  · rw [div_le_div_iff₀ hden_pos hMpos, mul_comm (num : ℝ)]
    exact_mod_cast hmul_lo
  · rw [div_lt_iff₀ hMpos]
    have h1 : (c : ℝ) * den < (M : ℝ) * num + den := by exact_mod_cast hmul_hi
    have : ((num : ℝ) / den + 1 / M) * M = ((M : ℝ) * num + den) / den := by field_simp
    rw [this, lt_div_iff₀ hden_pos]
    exact h1

/-- Exact non-trivial mode acceptance probability formula for `singleVerifier isHeis`. -/
lemma singleVerifier_acceptProb_mode2 (isHeis : Bool) (inst : RawTriInstance) (hwf : inst.WellFormed)
    (hmode : classifyMode isHeis (rawEdges inst.sites).length
      inst.aSign inst.aNum inst.bSign inst.bNum inst.denom = 2)
    (ψ : Qubits (encodeRawTriInstance inst).length) (hψ : ‖ψ‖ = 1) :
    let x := encodeRawTriInstance inst
    let n := x.length
    let M := 2 ^ hLog n
    let L := 2 ^ kLog n
    let K := (Finset.univ.filter fun r : Fin (kLog n) → Bool =>
      ofBits (List.ofFn r) * biasDen isHeis M inst.denom <
        L * biasNum isHeis M (rawEdges inst.sites).length
          inst.aSign inst.aNum inst.bSign inst.bNum inst.denom).card
    let G := inst.toGraph hwf
    (singleVerifier isHeis).acceptProb x ψ =
      (1 / 2 : ℝ) *
        ((1 / (M : ℝ)) *
          (∑ z : Fin (n - G.numQubits) → Bool,
            rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
              if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
              else z ⟨i.val - G.numQubits, by have := i.isLt; dsimp only [n, x]; omega⟩)) +
         (K : ℝ) / (L : ℝ)) := by
  intro x n M L K G
  rw [singleVerifier_acceptProb_eq isHeis inst ψ hψ]
  -- Split `cr : Fin (1 + kLog n) → Bool` into `c = cr 0` and `r = fun j => cr j.succ`
  let eCR : (Fin (1 + kLog n) → Bool) ≃ Bool × (Fin (kLog n) → Bool) :=
    { toFun := fun cr => (cr 0, fun j => cr ⟨j.val + 1, by omega⟩)
      invFun := fun p j => if hj : j.val = 0 then p.1 else p.2 ⟨j.val - 1, by omega⟩
      left_inv := fun cr => by
        funext j; by_cases hj : j.val = 0
        · simp only [hj, ↓reduceDIte]; congr 1; exact (Fin.ext hj).symm
        · simp only [hj, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun ⟨c, r⟩ => by
        apply Prod.ext
        · simp
        · funext j; simp }
  rw [← eCR.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  have hofFn_inv (c : Bool) (r : Fin (kLog n) → Bool) :
      List.ofFn (eCR.symm (c, r)) = c :: List.ofFn r := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    cases i with
    | zero => simp [eCR]
    | succ i => simp [eCR]
  -- Name the summand explicitly so there are no dependent placeholder issues
  let body (cr : Fin (1 + kLog n) → Bool) : ℝ :=
    if biasAccFn isHeis (x, List.ofFn cr) then (1 : ℝ)
    else if hdt : doTestFn isHeis (x, List.ofFn cr) then
      let rIdx := ofBits (((List.ofFn cr).drop 1).take (hLog n))
      let e := (rawEdges inst.sites).getD rIdx (0, 0)
      have hu : e.1 < n := by
        have hrlt : rIdx < (rawEdges inst.sites).length := doTestFn_encode_lt isHeis inst (List.ofFn cr) hdt
        have hmem : e ∈ rawEdges inst.sites := by
          dsimp only [e]; rw [List.getD_eq_getElem _ _ hrlt]; exact List.getElem_mem hrlt
        exact lt_of_lt_of_le (mem_rawEdges_iff.mp hmem).1 (sites_length_le_encode inst)
      have hv : e.2 < n := by
        have hrlt : rIdx < (rawEdges inst.sites).length := doTestFn_encode_lt isHeis inst (List.ofFn cr) hdt
        have hmem : e ∈ rawEdges inst.sites := by
          dsimp only [e]; rw [List.getD_eq_getElem _ _ hrlt]; exact List.getElem_mem hrlt
        exact lt_of_lt_of_le (mem_rawEdges_iff.mp hmem).2.1 (sites_length_le_encode inst)
      singletExpect n ⟨e.1, hu⟩ ⟨e.2, hv⟩ ψ
    else 0
  change (1 / 2 ^ (1 + kLog n) : ℝ) * (∑ r : Fin (kLog n) → Bool, body (eCR.symm (true, r)) +
      ∑ r : Fin (kLog n) → Bool, body (eCR.symm (false, r))) = _
  -- Branch `c = true`: `biasAccFn` decides `sIdx * den < L * num`
  have hTrue : (∑ r : Fin (kLog n) → Bool, body (eCR.symm (true, r))) = (K : ℝ) := by
    have hterm (r : Fin (kLog n) → Bool) :
        biasAccFn isHeis (x, List.ofFn (eCR.symm (true, r))) =
          decide (ofBits (List.ofFn r) * biasDen isHeis M inst.denom <
            L * biasNum isHeis M (rawEdges inst.sites).length
              inst.aSign inst.aNum inst.bSign inst.bNum inst.denom) := by
      rw [hofFn_inv]
      simp [biasAccFn, parseRawTuple_encode, hmode, M, L, x, n, List.take_of_length_le (by simp : (List.ofFn r).length ≤ kLog n)]
    have hdtF (r : Fin (kLog n) → Bool) :
        doTestFn isHeis (x, List.ofFn (eCR.symm (true, r))) = false := by
      rw [hofFn_inv]; simp [doTestFn]
    have hcongr : (∑ r : Fin (kLog n) → Bool, body (eCR.symm (true, r))) =
        ∑ r : Fin (kLog n) → Bool,
          if ofBits (List.ofFn r) * biasDen isHeis M inst.denom <
            L * biasNum isHeis M (rawEdges inst.sites).length
              inst.aSign inst.aNum inst.bSign inst.bNum inst.denom then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [body]
      rw [hterm r, dite_eq_right (by rw [hdtF r]; decide)]
      simp
    rw [hcongr]
    simp [K, Finset.sum_boole]
  -- Branch `c = false`: `biasAccFn = false`, `doTestFn` tests `rIdx < edges.length`
  have hFalse : (∑ r : Fin (kLog n) → Bool, body (eCR.symm (false, r))) =
      (2 ^ (kLog n - hLog n) : ℝ) *
        (∑ z : Fin (n - G.numQubits) → Bool,
          rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
            if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
            else z ⟨i.val - G.numQubits, by have := i.isLt; dsimp only [n, x]; omega⟩)) := by
    have hhk : hLog n ≤ kLog n := hLog_le_kLog n
    let eSplitR : (Fin (kLog n) → Bool) ≃ (Fin (hLog n) → Bool) × (Fin (kLog n - hLog n) → Bool) :=
      { toFun := fun r => (fun i => r ⟨i.val, lt_of_lt_of_le i.isLt hhk⟩,
                           fun j => r ⟨hLog n + j.val, by omega⟩)
        invFun := fun p i => if hi : i.val < hLog n then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - hLog n, by omega⟩
        left_inv := fun r => by
          funext i; by_cases hi : i.val < hLog n
          · simp [hi]
          · simp only [hi, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
        right_inv := fun ⟨r1, r2⟩ => by
          apply Prod.ext
          · funext i; simp [i.isLt]
          · funext j; simp [show ¬(hLog n + j.val < hLog n) by omega] }
    rw [← eSplitR.symm.sum_comp, Fintype.sum_prod_type]
    have htake_eq (r1 : Fin (hLog n) → Bool) (r2 : Fin (kLog n - hLog n) → Bool) :
        ((List.ofFn (eCR.symm (false, eSplitR.symm (r1, r2)))).drop 1).take (hLog n) = List.ofFn r1 := by
      rw [hofFn_inv, List.drop_succ_cons, List.drop_zero]
      apply List.ext_getElem (by simp [hhk])
      intro i hi1 hi2
      simp only [List.getElem_take, List.getElem_ofFn, eSplitR, Equiv.coe_fn_symm_mk]
      have hi' : i < hLog n := by simpa using hi2
      simp [hi']
    have hbaF (r : Fin (kLog n) → Bool) :
        biasAccFn isHeis (x, List.ofFn (eCR.symm (false, r))) = false := by
      rw [hofFn_inv]; simp [biasAccFn, parseRawTuple_encode, hmode, x]
    have hdt_iff (r1 : Fin (hLog n) → Bool) (r2 : Fin (kLog n - hLog n) → Bool) :
        doTestFn isHeis (x, List.ofFn (eCR.symm (false, eSplitR.symm (r1, r2)))) =
          decide (ofBits (List.ofFn r1) < (rawEdges inst.sites).length) := by
      have ht := htake_eq r1 r2
      rw [hofFn_inv] at ht ⊢
      simp only [List.drop_succ_cons, List.drop_zero] at ht
      simp [doTestFn, parseRawTuple_encode, hmode, x, n, ht]
    have hinner (r1 : Fin (hLog n) → Bool) :
        (∑ r2 : Fin (kLog n - hLog n) → Bool, body (eCR.symm (false, eSplitR.symm (r1, r2)))) =
        (2 ^ (kLog n - hLog n) : ℝ) *
          if hr : ofBits (List.ofFn r1) < (rawEdges inst.sites).length then
            let e := (rawEdges inst.sites).getD (ofBits (List.ofFn r1)) (0, 0)
            have hmem : e ∈ rawEdges inst.sites := by
              dsimp only [e]; rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
            singletExpect n ⟨e.1, lt_of_lt_of_le (mem_rawEdges_iff.mp hmem).1 (sites_length_le_encode inst)⟩
              ⟨e.2, lt_of_lt_of_le (mem_rawEdges_iff.mp hmem).2.1 (sites_length_le_encode inst)⟩ ψ
          else 0 := by
      have hconst : ∀ r2 : Fin (kLog n - hLog n) → Bool,
          body (eCR.symm (false, eSplitR.symm (r1, r2))) =
          if hr : ofBits (List.ofFn r1) < (rawEdges inst.sites).length then
            let e := (rawEdges inst.sites).getD (ofBits (List.ofFn r1)) (0, 0)
            have hmem : e ∈ rawEdges inst.sites := by
              dsimp only [e]; rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
            singletExpect n ⟨e.1, lt_of_lt_of_le (mem_rawEdges_iff.mp hmem).1 (sites_length_le_encode inst)⟩
              ⟨e.2, lt_of_lt_of_le (mem_rawEdges_iff.mp hmem).2.1 (sites_length_le_encode inst)⟩ ψ
          else 0 := by
        intro r2
        dsimp only [body]
        rw [hbaF, ite_eq_right (by decide)]
        by_cases hr : ofBits (List.ofFn r1) < (rawEdges inst.sites).length
        · have hdt : doTestFn isHeis (x, List.ofFn (eCR.symm (false, eSplitR.symm (r1, r2)))) = true := by
            rw [hdt_iff, decide_eq_true_eq]; exact hr
          rw [dite_eq_left hdt, dite_eq_left hr]
          simp only [htake_eq r1 r2]
        · have hdt : ¬doTestFn isHeis (x, List.ofFn (eCR.symm (false, eSplitR.symm (r1, r2)))) = true := by
            rw [hdt_iff, decide_eq_true_eq]; exact hr
          rw [dite_eq_right hdt, dite_eq_right hr]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    rw [← sum_rawEdges_singletExpect inst hwf ψ]
    have hE_lt_M : (rawEdges inst.sites).length < M := by
      have h1 := rawEdges_length_le inst.sites
      have h2 := sites_length_le_encode inst
      have h3 := lt_two_pow_hLog n
      have h4 : inst.sites.length * inst.sites.length ≤ n * n := Nat.mul_le_mul h2 h2
      dsimp only [M]; omega
    rw [← (bitsFinEquiv (hLog n)).symm.sum_comp]
    have hbij : (∑ m : Fin M,
        if hr : m.val < (rawEdges inst.sites).length then
          let e := (rawEdges inst.sites).getD m.val (0, 0)
          have hmem : e ∈ rawEdges inst.sites := by
            dsimp only [e]; rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
          singletExpect n ⟨e.1, lt_of_lt_of_le (mem_rawEdges_iff.mp hmem).1 (sites_length_le_encode inst)⟩
            ⟨e.2, lt_of_lt_of_le (mem_rawEdges_iff.mp hmem).2.1 (sites_length_le_encode inst)⟩ ψ
        else 0) =
        ∑ r ∈ Finset.range (rawEdges inst.sites).length,
          if hr : r < (rawEdges inst.sites).length then
            let e := (rawEdges inst.sites).getD r (0, 0)
            have hmem : e ∈ rawEdges inst.sites := by
              dsimp only [e]; rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
            singletExpect n ⟨e.1, lt_of_lt_of_le (mem_rawEdges_iff.mp hmem).1 (sites_length_le_encode inst)⟩
              ⟨e.2, lt_of_lt_of_le (mem_rawEdges_iff.mp hmem).2.1 (sites_length_le_encode inst)⟩ ψ
          else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun m : Fin M => m.val < (rawEdges inst.sites).length))]
      · refine Finset.sum_bij (fun m _ => m.val) ?_ ?_ ?_ ?_
        · intro m hm; exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
        · intro m₁ _ m₂ _ h; exact Fin.ext h
        · intro r hr
          have hr' := Finset.mem_range.mp hr
          exact ⟨⟨r, lt_trans hr' hE_lt_M⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩, rfl⟩
        · intro m _
          rfl
      · intro m _ hm
        rw [Finset.mem_filter] at hm
        exact dite_eq_right (fun h => hm ⟨Finset.mem_univ _, h⟩)
    refine (Finset.sum_congr rfl fun m _ => ?_).trans hbij
    have hval : ofBits (List.ofFn ((bitsFinEquiv (hLog n)).symm m)) = m.val :=
      congrArg Fin.val ((bitsFinEquiv (hLog n)).apply_symm_apply m)
    simp only [hval]
  rw [hTrue, hFalse]
  have hpow : (2 : ℝ) ^ (1 + kLog n) = 2 * (L : ℝ) := by
    dsimp only [L]; rw [pow_add, pow_one]; push_cast; rfl
  have hpow2 : (2 : ℝ) ^ (kLog n - hLog n) / (L : ℝ) = 1 / (M : ℝ) := by
    have hhk := hLog_le_kLog n
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    rw [div_eq_div_iff hLpos.ne' hMpos.ne', one_mul]
    have : (2 : ℝ) ^ (kLog n - hLog n) * (2 : ℝ) ^ hLog n = (2 : ℝ) ^ kLog n := by
      rw [← pow_add, Nat.sub_add_cancel hhk]
    simpa [M, L] using this
  rw [hpow, show (1 : ℝ) / (2 * (L : ℝ)) = (1 / 2 : ℝ) * (1 / (L : ℝ)) by ring, mul_assoc]
  congr 1
  rw [one_div_mul_eq_div, add_div, mul_div_right_comm, hpow2]
  ring

/-- Helper: padding a unit vector `v : Fin (2 ^ m) → ℂ` with `|0⟩^{⊗ (n - m)}` gives a unit
    `Qubits n` whose suffix-slice Rayleigh sum equals `rayleigh A v`. -/
lemma exists_padded_witness {m n : ℕ} (hmn : m ≤ n) {v : Fin (2 ^ m) → ℂ} (hv : normSq v = 1)
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    ∃ ψ : Qubits n, ‖ψ‖ = 1 ∧
      (∑ z : Fin (n - m) → Bool,
        rayleigh A (fun s => ψ.ofLp fun i =>
          if hi : i.val < m then (bitsFinEquiv m).symm s ⟨i.val, hi⟩
          else z ⟨i.val - m, by omega⟩)) = rayleigh A v := by
  let ψ : Qubits n := WithLp.toLp 2 fun w =>
    if ∀ j : Fin (n - m), w ⟨m + j.val, by omega⟩ = false then
      v (bitsFinEquiv m fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩)
    else 0
  have hslice (z : Fin (n - m) → Bool) :
      (fun s => ψ.ofLp fun i =>
        if hi : i.val < m then (bitsFinEquiv m).symm s ⟨i.val, hi⟩
        else z ⟨i.val - m, by omega⟩) =
      if z = fun _ => false then v else 0 := by
    by_cases hz : z = fun _ => false
    · rw [ite_eq_left hz]
      funext s
      simp only [ψ, WithLp.ofLp_toLp]
      have hall : ∀ j : Fin (n - m),
          (if hi : m + j.val < m then (bitsFinEquiv m).symm s ⟨m + j.val, hi⟩
           else z ⟨m + j.val - m, by omega⟩) = false := fun j => by
        simp [show ¬(m + j.val < m) by omega, hz]
      rw [ite_eq_left hall]
      congr 1
      have : (fun i : Fin m => if hi : i.val < m then (bitsFinEquiv m).symm s ⟨i.val, hi⟩
          else z ⟨i.val - m, by omega⟩) = (bitsFinEquiv m).symm s := by
        funext i; simp [i.isLt]
      rw [this, Equiv.apply_symm_apply]
    · rw [ite_eq_right hz]
      funext s
      simp only [ψ, WithLp.ofLp_toLp, Pi.zero_apply]
      have hnot : ¬∀ j : Fin (n - m),
          (if hi : m + j.val < m then (bitsFinEquiv m).symm s ⟨m + j.val, hi⟩
           else z ⟨m + j.val - m, by omega⟩) = false := by
        intro hall; apply hz; funext j
        have := hall j; simpa [show ¬(m + j.val < m) by omega] using this
      rw [ite_eq_right hnot]
  have hnorm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      let eSplit : (Fin n → Bool) ≃ Fin (2 ^ m) × (Fin (n - m) → Bool) :=
        { toFun := fun w => (bitsFinEquiv m (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩),
                             fun j => w ⟨m + j.val, by omega⟩)
          invFun := fun p i =>
            if hi : i.val < m then (bitsFinEquiv m).symm p.1 ⟨i.val, hi⟩
            else p.2 ⟨i.val - m, by omega⟩
          left_inv := fun w => by
            funext i; by_cases hi : i.val < m
            · simp [hi]
            · simp only [hi, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
          right_inv := fun ⟨s, z⟩ => by
            apply Prod.ext
            · have : (fun i : Fin m => if hi : i.val < m then (bitsFinEquiv m).symm s ⟨i.val, hi⟩
                  else z ⟨i.val - m, by omega⟩) = (bitsFinEquiv m).symm s := by
                funext i; simp [i.isLt]
              simp [this]
            · funext j; simp [show ¬(m + j.val < m) by omega] }
      rw [← eSplit.symm.sum_comp, Fintype.sum_prod_type_right]
      have hterm (z : Fin (n - m) → Bool) :
          (∑ s : Fin (2 ^ m), ‖ψ.ofLp (eSplit.symm (s, z))‖ ^ 2) =
            if z = fun _ => false then 1 else 0 := by
        have hs' : (fun s => ψ.ofLp (eSplit.symm (s, z))) =
            if z = fun _ => false then v else 0 := hslice z
        change (∑ s : Fin (2 ^ m), ‖(fun s => ψ.ofLp (eSplit.symm (s, z))) s‖ ^ 2) = _
        rw [hs']
        by_cases hz : z = fun _ => false
        · rw [ite_eq_left hz, ite_eq_left hz]
          have : ∑ s : Fin (2 ^ m), ‖v s‖ ^ 2 = normSq v := by
            unfold normSq; refine Finset.sum_congr rfl fun s _ => (Complex.normSq_eq_norm_sq _).symm
          rw [this, hv]
        · simp [hz]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq
  refine ⟨ψ, hnorm, ?_⟩
  simp_rw [hslice]
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp
  · intro z _ hz; simp [hz, rayleigh]
  · simp

/-- Soundness slice bound: for any unit `ψ : Qubits n`, the sum of `rayleigh G.qmcOp` over suffix
    slices is at most `maxEigenvalue G.qmcOp`. -/
lemma sum_slice_rayleigh_qmcOp_le (G : InducedTriangularGraph) {n : ℕ} (hmn : G.numQubits ≤ n)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    (∑ z : Fin (n - G.numQubits) → Bool,
      rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
        if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
        else z ⟨i.val - G.numQubits, by omega⟩)) ≤ maxEigenvalue G.qmcOp := by
  let slice (z : Fin (n - G.numQubits) → Bool) : Fin (2 ^ G.numQubits) → ℂ :=
    fun s => ψ.ofLp fun i =>
      if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
      else z ⟨i.val - G.numQubits, by omega⟩
  have hsum_norm : ∑ z : Fin (n - G.numQubits) → Bool, normSq (slice z) = 1 := by
    let eSplit : (Fin n → Bool) ≃ Fin (2 ^ G.numQubits) × (Fin (n - G.numQubits) → Bool) :=
      { toFun := fun w => (bitsFinEquiv G.numQubits (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩),
                           fun j => w ⟨G.numQubits + j.val, by omega⟩)
        invFun := fun p i =>
          if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm p.1 ⟨i.val, hi⟩
          else p.2 ⟨i.val - G.numQubits, by omega⟩
        left_inv := fun w => by
          funext i; by_cases hi : i.val < G.numQubits
          · simp [hi]
          · simp only [hi, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
        right_inv := fun ⟨s, z⟩ => by
          apply Prod.ext
          · have : (fun i : Fin G.numQubits => if hi : i.val < G.numQubits then
                (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
                else z ⟨i.val - G.numQubits, by omega⟩) = (bitsFinEquiv G.numQubits).symm s := by
              funext i; simp [i.isLt]
            simp [this]
          · funext j; simp [show ¬(G.numQubits + j.val < G.numQubits) by omega] }
    have h1 : ‖ψ‖ ^ 2 = 1 := by rw [hψ, one_pow]
    rw [EuclideanSpace.norm_sq_eq, ← eSplit.symm.sum_comp, Fintype.sum_prod_type_right] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold normSq
    refine Finset.sum_congr rfl fun s _ => Complex.normSq_eq_norm_sq _
  have hterm : ∀ z : Fin (n - G.numQubits) → Bool,
      rayleigh G.qmcOp (slice z) ≤ maxEigenvalue G.qmcOp * normSq (slice z) := by
    intro z
    by_cases hz : normSq (slice z) = 0
    · have h0 : slice z = 0 := by
        funext s
        have := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (fun a _ => Complex.normSq_nonneg (slice z a))
        exact Complex.normSq_eq_zero.mp (this.mp hz s (Finset.mem_univ s))
      rw [hz, h0, mul_zero]; simp [rayleigh]
    · have hpos : 0 < normSq (slice z) := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Ne.symm hz)
      set c : ℝ := Real.sqrt (normSq (slice z))
      have hcpos : 0 < c := Real.sqrt_pos.mpr hpos
      let u : Fin (2 ^ G.numQubits) → ℂ := fun s => ((c⁻¹ : ℝ) : ℂ) * slice z s
      have hu : normSq u = 1 := by
        unfold normSq
        simp only [u, Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
        change c⁻¹ * c⁻¹ * normSq (slice z) = 1
        rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      have hru : rayleigh G.qmcOp u ≤ maxEigenvalue G.qmcOp := by
        unfold maxEigenvalue
        apply le_csSup
        · refine ⟨(G.numEdges : ℝ), ?_⟩
          rintro r ⟨v, hv, rfl⟩; exact (rayleigh_qmcOp_bounds G hv).2
        · exact ⟨u, hu, rfl⟩
      have hscale : rayleigh G.qmcOp (slice z) = normSq (slice z) * rayleigh G.qmcOp u := by
        unfold rayleigh
        have hmul : Matrix.mulVec G.qmcOp u = fun s => ((c⁻¹ : ℝ) : ℂ) * Matrix.mulVec G.qmcOp (slice z) s := by
          funext s; simp only [Matrix.mulVec, dotProduct, u, mul_left_comm, Finset.mul_sum]
        rw [hmul]
        have hdot : (star u ⬝ᵥ fun s => ((c⁻¹ : ℝ) : ℂ) * Matrix.mulVec G.qmcOp (slice z) s) =
            (((c⁻¹ * c⁻¹ : ℝ) : ℝ) : ℂ) * (star (slice z) ⬝ᵥ Matrix.mulVec G.qmcOp (slice z)) := by
          simp only [dotProduct, Pi.star_apply, u, star_mul', Complex.star_def,
            Complex.conj_ofReal, Finset.mul_sum, Complex.ofReal_mul]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [hdot, Complex.re_ofReal_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le,
          mul_inv_cancel₀ hpos.ne', one_mul]
      rw [hscale, mul_comm]
      exact mul_le_mul_of_nonneg_right hru hpos.le
  calc ∑ z : Fin (n - G.numQubits) → Bool, rayleigh G.qmcOp (slice z)
      ≤ ∑ z : Fin (n - G.numQubits) → Bool, maxEigenvalue G.qmcOp * normSq (slice z) :=
        Finset.sum_le_sum fun z _ => hterm z
    _ = maxEigenvalue G.qmcOp * ∑ z : Fin (n - G.numQubits) → Bool, normSq (slice z) := by
        rw [← Finset.mul_sum]
    _ = maxEigenvalue G.qmcOp := by rw [hsum_norm, mul_one]

/-- Helper: `0 ≤ maxEigenvalue G.qmcOp ≤ G.numEdges`. -/
lemma maxEigenvalue_qmcOp_bounds (G : InducedTriangularGraph) :
    0 ≤ maxEigenvalue G.qmcOp ∧ maxEigenvalue G.qmcOp ≤ (G.numEdges : ℝ) := by
  obtain ⟨v₀, hv₀⟩ := exists_unit_vec (Nat.two_pow_pos G.numQubits)
  have hne : ({ r | ∃ v : Fin (2 ^ G.numQubits) → ℂ, normSq v = 1 ∧ rayleigh G.qmcOp v = r } : Set ℝ).Nonempty :=
    ⟨rayleigh G.qmcOp v₀, v₀, hv₀, rfl⟩
  have hbdd : BddAbove { r | ∃ v : Fin (2 ^ G.numQubits) → ℂ, normSq v = 1 ∧ rayleigh G.qmcOp v = r } := by
    refine ⟨(G.numEdges : ℝ), ?_⟩
    rintro r ⟨v, hv, rfl⟩; exact (rayleigh_qmcOp_bounds G hv).2
  constructor
  · exact le_trans (rayleigh_qmcOp_bounds G hv₀).1 (le_csSup hbdd ⟨v₀, hv₀, rfl⟩)
  · exact csSup_le hne fun r ⟨v, hv, hr⟩ => hr ▸ (rayleigh_qmcOp_bounds G hv).2

/-- Helper: `signedRatR` difference lower bound for `α < β` with `denom > 0`. -/
lemma signedRatR_gap_ge {aS bS : Bool} {aN bN den : ℕ} (hden : 0 < den)
    (hlt : signedRatR aS aN den < signedRatR bS bN den) :
    (1 : ℝ) / (den : ℝ) ≤ signedRatR bS bN den - signedRatR aS aN den := by
  have hd : (0 : ℝ) < (den : ℝ) := by positivity
  let aZ : ℤ := if aS then -(aN : ℤ) else (aN : ℤ)
  let bZ : ℤ := if bS then -(bN : ℤ) else (bN : ℤ)
  have ha : signedRatR aS aN den = (aZ : ℝ) / (den : ℝ) := by cases aS <;> simp [signedRatR, aZ]
  have hb : signedRatR bS bN den = (bZ : ℝ) / (den : ℝ) := by cases bS <;> simp [signedRatR, bZ]
  rw [ha, hb] at hlt ⊢
  rw [← sub_div, div_le_div_iff_of_pos_right hd]
  have hltZ : aZ < bZ := by
    have : (aZ : ℝ) < (bZ : ℝ) := (div_lt_div_iff_of_pos_right hd).mp hlt
    exact_mod_cast this
  have hleZ : aZ + 1 ≤ bZ := by omega
  have hleR : (aZ : ℝ) + 1 ≤ (bZ : ℝ) := by exact_mod_cast hleZ
  linarith

/-- **Single-copy completeness & soundness for Quantum Max Cut (`isHeis = false`)**. -/
theorem singleVerifier_QMC_gap (inst : RawTriInstance) (hwf : inst.WellFormed) :
    let x := encodeRawTriInstance inst
    let n := x.length
    let G := inst.toGraph hwf
    (signedRatR inst.bSign inst.bNum inst.denom ≤ maxEigenvalue G.qmcOp →
      ∃ ψ : Qubits n, ‖ψ‖ = 1 ∧ 1 / 2 + 1 / (gapDenom n : ℝ) ≤ (singleVerifier false).acceptProb x ψ) ∧
    (maxEigenvalue G.qmcOp ≤ signedRatR inst.aSign inst.aNum inst.denom →
      ∀ ψ : Qubits n, ‖ψ‖ = 1 → (singleVerifier false).acceptProb x ψ ≤ 1 / 2 - 1 / (gapDenom n : ℝ)) := by
  intro x n G
  have hEeq : (rawEdges inst.sites).length = G.numEdges := rawEdges_length_eq_numEdges inst hwf
  have hden_pos : 0 < inst.denom := hwf.2.2.1
  have hlt_ab : signedRatR inst.aSign inst.aNum inst.denom < signedRatR inst.bSign inst.bNum inst.denom :=
    hwf.2.2.2
  have hQbounds := maxEigenvalue_qmcOp_bounds G
  have hnum : G.numQubits = inst.sites.length := by
    simp [G, RawTriInstance.toGraph, InducedTriangularGraph.numQubits, rawSitesToPoints]
  have hmn : G.numQubits ≤ n := hnum ▸ sites_length_le_encode inst
  have hden_le : inst.denom ≤ n := denom_le_encode inst
  have hM_le : 2 ^ hLog n ≤ 2 * (n * n + 2) := two_pow_hLog_le n
  have hM_gt : n * n + 2 < 2 ^ hLog n := lt_two_pow_hLog n
  have hL_gt : gapDenom n < 2 ^ kLog n := lt_two_pow_kLog n
  have hgap_ab : (1 : ℝ) / (inst.denom : ℝ) ≤
      signedRatR inst.bSign inst.bNum inst.denom - signedRatR inst.aSign inst.aNum inst.denom :=
    signedRatR_gap_ge hden_pos hlt_ab
  have hq_pos : (0 : ℝ) < (gapDenom n : ℝ) := by unfold gapDenom; positivity
  have hd_pos : (0 : ℝ) < (inst.denom : ℝ) := by positivity
  -- Split on `classifyMode false`
  by_cases hc1 : ((inst.aSign && decide (0 < inst.aNum)) || inst.bSign) = true
  · -- Mode 1: trivial accept! NO is impossible because α < 0 ≤ λ_max(Q)
    have hmode : classifyMode false (rawEdges inst.sites).length
        inst.aSign inst.aNum inst.bSign inst.bNum inst.denom = 1 := by
      simp [classifyMode, hc1]
    have hα_neg : signedRatR inst.aSign inst.aNum inst.denom < 0 := by
      rcases Bool.or_eq_true_iff.mp hc1 with h | hb
      · rcases Bool.and_eq_true_iff.mp h with ⟨haS, haN⟩
        have haN' : 0 < inst.aNum := of_decide_eq_true haN
        simp only [signedRatR, haS, ↓reduceIte]
        exact div_neg_of_neg_of_pos (by exact_mod_cast (show -(inst.aNum : ℤ) < 0 by omega)) hd_pos
      · have hβ_le : signedRatR inst.bSign inst.bNum inst.denom ≤ 0 := by
          simp only [signedRatR, hb, ↓reduceIte]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) inst.bNum]) hd_pos.le
        linarith
    constructor
    · intro _
      refine ⟨ket (fun _ => false), norm_ket _, ?_⟩
      rw [singleVerifier_acceptProb_eq false inst _ (norm_ket _)]
      have hall1 : ∀ cr : Fin (1 + kLog n) → Bool,
          biasAccFn false (encodeRawTriInstance inst, List.ofFn cr) = true := fun cr => by
        simp [biasAccFn, parseRawTuple_encode, hmode]
      rw [Finset.sum_congr rfl (fun cr _ => by rw [hall1 cr, ite_eq_left rfl]),
        Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      rw [one_div_mul_cancel (by positivity)]
      have hq2 : (2 : ℝ) ≤ (gapDenom n : ℝ) := by exact_mod_cast two_le_gapDenom n
      have : 1 / (gapDenom n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
      linarith
    · intro hno; linarith
  · by_cases hc2 : (rawEdges inst.sites).length * inst.denom < inst.bNum
    · -- Mode 0: trivial reject! YES is impossible because λ_max(Q) ≤ E < β
      have hmode : classifyMode false (rawEdges inst.sites).length
          inst.aSign inst.aNum inst.bSign inst.bNum inst.denom = 0 := by
        simp [classifyMode, hc1, hc2]
      have hbS : inst.bSign = false := by
        cases h : inst.bSign <;> simp_all
      have hβ_gt : (G.numEdges : ℝ) < signedRatR inst.bSign inst.bNum inst.denom := by
        simp only [signedRatR, hbS, Bool.false_eq_true, ↓reduceIte]
        rw [lt_div_iff₀ hd_pos, ← hEeq]
        exact_mod_cast hc2
      constructor
      · intro hyes; linarith
      · intro _ ψ hψ
        rw [singleVerifier_acceptProb_eq false inst ψ hψ]
        have hallB : ∀ cr : Fin (1 + kLog n) → Bool,
            biasAccFn false (encodeRawTriInstance inst, List.ofFn cr) = false := fun cr => by
          simp [biasAccFn, parseRawTuple_encode, hmode]
        have hallD : ∀ cr : Fin (1 + kLog n) → Bool,
            doTestFn false (encodeRawTriInstance inst, List.ofFn cr) = false := fun cr => by
          simp [doTestFn, parseRawTuple_encode, hmode]
        rw [Finset.sum_congr rfl (fun cr _ => by
              rw [hallB cr, ite_eq_right (by decide), dite_eq_right (by rw [hallD cr]; decide)]),
          Finset.sum_const_zero, mul_zero]
        have hq2 : (2 : ℝ) ≤ (gapDenom n : ℝ) := by exact_mod_cast two_le_gapDenom n
        have : 1 / (gapDenom n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
        linarith
    · -- Mode 2: non-trivial spectral test (`0 ≤ α < β ≤ E`)!
      have hmode : classifyMode false (rawEdges inst.sites).length
          inst.aSign inst.aNum inst.bSign inst.bNum inst.denom = 2 := by
        simp [classifyMode, hc1, hc2]
      have hbS : inst.bSign = false := by cases h : inst.bSign <;> simp_all
      have ha_eq : signedRatR inst.aSign inst.aNum inst.denom = (inst.aNum : ℝ) / (inst.denom : ℝ) := by
        cases ha : inst.aSign
        · simp [signedRatR]
        · have ha0 : inst.aNum = 0 := by
            by_contra hne
            have : (inst.aSign && decide (0 < inst.aNum)) || inst.bSign = true := by
              simp [ha, Nat.pos_of_ne_zero hne]
            exact hc1 this
          simp [signedRatR, ha0]
      have hb_eq : signedRatR inst.bSign inst.bNum inst.denom = (inst.bNum : ℝ) / (inst.denom : ℝ) := by
        simp [signedRatR, hbS]
      have hab_le_E : inst.aNum + inst.bNum ≤ 2 * (rawEdges inst.sites).length * inst.denom := by
        have hlt_N : inst.aNum < inst.bNum := by
          rw [ha_eq, hb_eq, div_lt_div_iff_of_pos_right hd_pos] at hlt_ab
          exact_mod_cast hlt_ab
        have hb_le : inst.bNum ≤ (rawEdges inst.sites).length * inst.denom := not_lt.mp hc2
        nlinarith
      set M := 2 ^ hLog n
      set L := 2 ^ kLog n
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
      have hE_lt_M : (rawEdges inst.sites).length < M := by
        have h1 := rawEdges_length_le inst.sites
        have h2 := sites_length_le_encode inst
        have h4 : inst.sites.length * inst.sites.length ≤ n * n := Nat.mul_le_mul h2 h2
        dsimp only [M]; omega
      have hab_le_2Md : inst.aNum + inst.bNum ≤ 2 * M * inst.denom := by
        have : 2 * (rawEdges inst.sites).length * inst.denom ≤ 2 * M * inst.denom := by nlinarith
        omega
      set K := (Finset.univ.filter fun r : Fin (kLog n) → Bool =>
        ofBits (List.ofFn r) * biasDen false M inst.denom <
          L * biasNum false M (rawEdges inst.sites).length
            inst.aSign inst.aNum inst.bSign inst.bNum inst.denom).card
      have hbias : (biasNum false M (rawEdges inst.sites).length
            inst.aSign inst.aNum inst.bSign inst.bNum inst.denom : ℝ) /
            (biasDen false M inst.denom : ℝ) ≤ (K : ℝ) / (2 ^ kLog n : ℝ) ∧
          (K : ℝ) / (2 ^ kLog n : ℝ) <
            (biasNum false M (rawEdges inst.sites).length
              inst.aSign inst.aNum inst.bSign inst.bNum inst.denom : ℝ) /
              (biasDen false M inst.denom : ℝ) + 1 / (2 ^ kLog n : ℝ) :=
        card_bias_bounds (L := n) (num := biasNum false M (rawEdges inst.sites).length
          inst.aSign inst.aNum inst.bSign inst.bNum inst.denom)
          (den := biasDen false M inst.denom) (by unfold biasDen; positivity)
          (by unfold biasNum biasDen; simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.sub_le _ _)
      have hnum_div : (biasNum false M (rawEdges inst.sites).length
            inst.aSign inst.aNum inst.bSign inst.bNum inst.denom : ℝ) /
            (biasDen false M inst.denom : ℝ) =
          1 - (signedRatR inst.aSign inst.aNum inst.denom + signedRatR inst.bSign inst.bNum inst.denom) /
            (2 * (M : ℝ)) := by
        unfold biasNum biasDen
        simp only [Bool.false_eq_true, ↓reduceIte, ha_eq, hb_eq]
        rw [Nat.cast_sub hab_le_2Md]
        push_cast
        field_simp
      have h4dM_le : 4 * (inst.denom : ℝ) * (M : ℝ) ≤ (gapDenom n : ℝ) / 4 := by
        have h1 : (inst.denom : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : inst.denom ≤ n + 1)
        have h2 : (M : ℝ) ≤ 2 * ((n : ℝ) * (n : ℝ) + 2) := by exact_mod_cast hM_le
        have h3 : (gapDenom n : ℝ) = 32 * ((n : ℝ) + 1) * (2 * ((n : ℝ) * (n : ℝ) + 2)) := by
          unfold gapDenom; push_cast; ring
        nlinarith
      have hgap_4M : 4 / (gapDenom n : ℝ) ≤
          (signedRatR inst.bSign inst.bNum inst.denom - signedRatR inst.aSign inst.aNum inst.denom) /
            (4 * (M : ℝ)) := by
        have h1 : 1 / (4 * (inst.denom : ℝ) * (M : ℝ)) ≤
            (signedRatR inst.bSign inst.bNum inst.denom - signedRatR inst.aSign inst.aNum inst.denom) /
              (4 * (M : ℝ)) := by
          rw [show (1 : ℝ) / (4 * (inst.denom : ℝ) * (M : ℝ)) =
            (1 / (inst.denom : ℝ)) / (4 * (M : ℝ)) by field_simp]
          exact div_le_div_of_nonneg_right hgap_ab (by positivity)
        have h2 : 4 / (gapDenom n : ℝ) ≤ 1 / (4 * (inst.denom : ℝ) * (M : ℝ)) := by
          rw [div_le_div_iff₀ hq_pos (by positivity)]
          linarith
        exact h2.trans h1
      constructor
      · intro hyes
        -- Pick unit vector `v` with `rayleigh G.qmcOp v > maxEigenvalue G.qmcOp - M / gapDenom n`
        set ε : ℝ := (M : ℝ) / (gapDenom n : ℝ)
        have hε_pos : 0 < ε := by positivity
        obtain ⟨v₀, hv₀⟩ := exists_unit_vec (Nat.two_pow_pos G.numQubits)
        have hne : ({ r | ∃ v : Fin (2 ^ G.numQubits) → ℂ, normSq v = 1 ∧ rayleigh G.qmcOp v = r } : Set ℝ).Nonempty :=
          ⟨rayleigh G.qmcOp v₀, v₀, hv₀, rfl⟩
        obtain ⟨r, ⟨v, hv, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (maxEigenvalue G.qmcOp) hε_pos)
        obtain ⟨ψ, hψ, hψ_ray⟩ := exists_padded_witness hmn hv G.qmcOp
        refine ⟨ψ, hψ, ?_⟩
        rw [singleVerifier_acceptProb_mode2 false inst hwf hmode ψ hψ, hψ_ray]
        have hK_lo : 1 - (signedRatR inst.aSign inst.aNum inst.denom +
            signedRatR inst.bSign inst.bNum inst.denom) / (2 * (M : ℝ)) ≤ (K : ℝ) / (2 ^ kLog n : ℝ) :=
          hnum_div ▸ hbias.1
        have hε_bound : ε / (2 * (M : ℝ)) ≤ 1 / (gapDenom n : ℝ) := by
          dsimp only [ε]
          rw [div_div, div_le_div_iff₀ (by positivity) hq_pos]
          nlinarith
        have hQ_lo : (signedRatR inst.bSign inst.bNum inst.denom - ε) / (2 * (M : ℝ)) ≤
            (1 / 2 : ℝ) * ((1 / (M : ℝ)) * rayleigh G.qmcOp v) := by
          have : (1 / 2 : ℝ) * ((1 / (M : ℝ)) * rayleigh G.qmcOp v) = rayleigh G.qmcOp v / (2 * (M : ℝ)) := by
            field_simp
          rw [this, div_le_div_iff_of_pos_right (by positivity)]
          linarith
        have halg : (signedRatR inst.bSign inst.bNum inst.denom - ε) / (2 * (M : ℝ)) +
            (1 / 2 : ℝ) * (1 - (signedRatR inst.aSign inst.aNum inst.denom +
              signedRatR inst.bSign inst.bNum inst.denom) / (2 * (M : ℝ))) =
            1 / 2 + (signedRatR inst.bSign inst.bNum inst.denom -
              signedRatR inst.aSign inst.aNum inst.denom) / (4 * (M : ℝ)) - ε / (2 * (M : ℝ)) := by
          field_simp; ring
        have hLcast : (L : ℝ) = (2 : ℝ) ^ kLog n := by dsimp only [L]; push_cast; rfl
        have h4q : (4 : ℝ) / (gapDenom n : ℝ) = 4 * (1 / (gapDenom n : ℝ)) := by ring
        have h2q : (2 : ℝ) / (gapDenom n : ℝ) = 2 * (1 / (gapDenom n : ℝ)) := by ring
        have hinvq_pos : (0 : ℝ) < 1 / (gapDenom n : ℝ) := by positivity
        have hK_half := mul_le_mul_of_nonneg_left hK_lo (by norm_num : (0 : ℝ) ≤ 1 / 2)
        change 1 / 2 + 1 / (gapDenom n : ℝ) ≤ (1 / 2 : ℝ) * ((1 / (M : ℝ)) * rayleigh G.qmcOp v +
          (K : ℝ) / (L : ℝ))
        rw [hLcast, mul_add]
        linarith
      · intro hno ψ hψ
        rw [singleVerifier_acceptProb_mode2 false inst hwf hmode ψ hψ]
        have hslice := sum_slice_rayleigh_qmcOp_le G hmn ψ hψ
        have hK_hi : (K : ℝ) / (2 ^ kLog n : ℝ) <
            1 - (signedRatR inst.aSign inst.aNum inst.denom +
              signedRatR inst.bSign inst.bNum inst.denom) / (2 * (M : ℝ)) + 1 / (2 ^ kLog n : ℝ) :=
          hnum_div ▸ hbias.2
        have hQ_hi : (1 / 2 : ℝ) * ((1 / (M : ℝ)) *
            (∑ z : Fin (n - G.numQubits) → Bool,
              rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
                if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
                else z ⟨i.val - G.numQubits, by omega⟩))) ≤
            signedRatR inst.aSign inst.aNum inst.denom / (2 * (M : ℝ)) := by
          have h1 : (1 / 2 : ℝ) * ((1 / (M : ℝ)) *
              (∑ z : Fin (n - G.numQubits) → Bool,
                rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
                  if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
                  else z ⟨i.val - G.numQubits, by omega⟩))) =
              (∑ z : Fin (n - G.numQubits) → Bool,
                rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
                  if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
                  else z ⟨i.val - G.numQubits, by omega⟩)) / (2 * (M : ℝ)) := by field_simp
          rw [h1, div_le_div_iff_of_pos_right (by positivity)]
          linarith
        have halg : signedRatR inst.aSign inst.aNum inst.denom / (2 * (M : ℝ)) +
            (1 / 2 : ℝ) * (1 - (signedRatR inst.aSign inst.aNum inst.denom +
              signedRatR inst.bSign inst.bNum inst.denom) / (2 * (M : ℝ)) + 1 / (L : ℝ)) =
            1 / 2 - (signedRatR inst.bSign inst.bNum inst.denom -
              signedRatR inst.aSign inst.aNum inst.denom) / (4 * (M : ℝ)) + 1 / (2 * (L : ℝ)) := by
          field_simp; ring
        have h2L : 1 / (2 * (L : ℝ)) ≤ 1 / (2 * (gapDenom n : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (gapDenom n : ℝ) < (L : ℝ) := by exact_mod_cast hL_gt
          linarith
        have hLcast : (L : ℝ) = (2 : ℝ) ^ kLog n := by dsimp only [L]; push_cast; rfl
        have h4q : (4 : ℝ) / (gapDenom n : ℝ) = 4 * (1 / (gapDenom n : ℝ)) := by ring
        have h2q : (2 : ℝ) / (gapDenom n : ℝ) = 2 * (1 / (gapDenom n : ℝ)) := by ring
        have hhalfq : (1 : ℝ) / (2 * (gapDenom n : ℝ)) = (1 / 2 : ℝ) * (1 / (gapDenom n : ℝ)) := by ring
        have hinvq_pos : (0 : ℝ) < 1 / (gapDenom n : ℝ) := by positivity
        have hK_half := mul_lt_mul_of_pos_left hK_hi (by norm_num : (0 : ℝ) < 1 / 2)
        change (1 / 2 : ℝ) * ((1 / (M : ℝ)) *
            (∑ z : Fin (n - G.numQubits) → Bool,
              rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
                if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
                else z ⟨i.val - G.numQubits, by omega⟩)) + (K : ℝ) / (L : ℝ)) ≤
          1 / 2 - 1 / (gapDenom n : ℝ)
        rw [hLcast] at halg h2L ⊢
        rw [mul_add]
        linarith

/-- **Single-copy completeness & soundness for Heisenberg (`isHeis = true`)**. -/
theorem singleVerifier_Heisenberg_gap (inst : RawTriInstance) (hwf : inst.WellFormed) :
    let x := encodeRawTriInstance inst
    let n := x.length
    let G := inst.toGraph hwf
    (groundEnergy G.heisenbergHam ≤ signedRatR inst.aSign inst.aNum inst.denom →
      ∃ ψ : Qubits n, ‖ψ‖ = 1 ∧ 1 / 2 + 1 / (gapDenom n : ℝ) ≤ (singleVerifier true).acceptProb x ψ) ∧
    (signedRatR inst.bSign inst.bNum inst.denom ≤ groundEnergy G.heisenbergHam →
      ∀ ψ : Qubits n, ‖ψ‖ = 1 → (singleVerifier true).acceptProb x ψ ≤ 1 / 2 - 1 / (gapDenom n : ℝ)) := by
  intro x n G
  have hEeq : (rawEdges inst.sites).length = G.numEdges := rawEdges_length_eq_numEdges inst hwf
  have hden_pos : 0 < inst.denom := hwf.2.2.1
  have hlt_ab : signedRatR inst.aSign inst.aNum inst.denom < signedRatR inst.bSign inst.bNum inst.denom :=
    hwf.2.2.2
  have hQbounds := maxEigenvalue_qmcOp_bounds G
  have hQeq := maxEigenvalue_qmcOp_eq G
  have hnum : G.numQubits = inst.sites.length := by
    simp [G, RawTriInstance.toGraph, InducedTriangularGraph.numQubits, rawSitesToPoints]
  have hmn : G.numQubits ≤ n := hnum ▸ sites_length_le_encode inst
  have hden_le : inst.denom ≤ n := denom_le_encode inst
  have hM_le : 2 ^ hLog n ≤ 2 * (n * n + 2) := two_pow_hLog_le n
  have hM_gt : n * n + 2 < 2 ^ hLog n := lt_two_pow_hLog n
  have hL_gt : gapDenom n < 2 ^ kLog n := lt_two_pow_kLog n
  have hgap_ab : (1 : ℝ) / (inst.denom : ℝ) ≤
      signedRatR inst.bSign inst.bNum inst.denom - signedRatR inst.aSign inst.aNum inst.denom :=
    signedRatR_gap_ge hden_pos hlt_ab
  have hq_pos : (0 : ℝ) < (gapDenom n : ℝ) := by unfold gapDenom; positivity
  have hd_pos : (0 : ℝ) < (inst.denom : ℝ) := by positivity
  set α' : ℝ := ((G.numEdges : ℝ) - signedRatR inst.bSign inst.bNum inst.denom) / 4
  set β' : ℝ := ((G.numEdges : ℝ) - signedRatR inst.aSign inst.aNum inst.denom) / 4
  by_cases hc1 : (!inst.bSign && decide ((rawEdges inst.sites).length * inst.denom < inst.bNum)) = true
  · -- Mode 1: trivial accept! α' < 0 ≤ λ_max(Q), so NO is impossible
    have hmode : classifyMode true (rawEdges inst.sites).length
        inst.aSign inst.aNum inst.bSign inst.bNum inst.denom = 1 := by
      simp [classifyMode, hc1]
    rcases Bool.and_eq_true_iff.mp hc1 with ⟨hbS', hltB⟩
    have hbS : inst.bSign = false := by cases h : inst.bSign <;> simp_all
    have hltB' : (rawEdges inst.sites).length * inst.denom < inst.bNum := of_decide_eq_true hltB
    have hα'_neg : α' < 0 := by
      dsimp only [α']; simp only [signedRatR, hbS, Bool.false_eq_true, ↓reduceIte]
      have : (G.numEdges : ℝ) < (inst.bNum : ℝ) / (inst.denom : ℝ) := by
        rw [lt_div_iff₀ hd_pos, ← hEeq]; exact_mod_cast hltB'
      linarith
    constructor
    · intro _
      refine ⟨ket (fun _ => false), norm_ket _, ?_⟩
      rw [singleVerifier_acceptProb_eq true inst _ (norm_ket _)]
      have hall1 : ∀ cr : Fin (1 + kLog n) → Bool,
          biasAccFn true (encodeRawTriInstance inst, List.ofFn cr) = true := fun cr => by
        simp [biasAccFn, parseRawTuple_encode, hmode]
      rw [Finset.sum_congr rfl (fun cr _ => by rw [hall1 cr, ite_eq_left rfl]),
        Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      rw [one_div_mul_cancel (by positivity)]
      have hq2 : (2 : ℝ) ≤ (gapDenom n : ℝ) := by exact_mod_cast two_le_gapDenom n
      have : 1 / (gapDenom n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
      linarith
    · intro hno; dsimp only [α'] at hα'_neg; linarith
  · by_cases hc2 : (inst.aSign && decide (3 * (rawEdges inst.sites).length * inst.denom < inst.aNum)) = true
    · -- Mode 0: trivial reject! β' > E ≥ λ_max(Q), so YES is impossible
      have hmode : classifyMode true (rawEdges inst.sites).length
          inst.aSign inst.aNum inst.bSign inst.bNum inst.denom = 0 := by
        simp [classifyMode, hc1, hc2]
      rcases Bool.and_eq_true_iff.mp hc2 with ⟨haS, hltA⟩
      have hltA' : 3 * (rawEdges inst.sites).length * inst.denom < inst.aNum := of_decide_eq_true hltA
      have hβ'_gt : (G.numEdges : ℝ) < β' := by
        dsimp only [β']; simp only [signedRatR, haS, ↓reduceIte, neg_div]
        have : 3 * (G.numEdges : ℝ) < (inst.aNum : ℝ) / (inst.denom : ℝ) := by
          rw [lt_div_iff₀ hd_pos, ← hEeq]
          have : (3 * (rawEdges inst.sites).length * inst.denom : ℝ) < (inst.aNum : ℝ) := by
            exact_mod_cast hltA'
          linarith
        linarith
      constructor
      · intro hyes; dsimp only [β'] at hβ'_gt; linarith
      · intro _ ψ hψ
        rw [singleVerifier_acceptProb_eq true inst ψ hψ]
        have hallB : ∀ cr : Fin (1 + kLog n) → Bool,
            biasAccFn true (encodeRawTriInstance inst, List.ofFn cr) = false := fun cr => by
          simp [biasAccFn, parseRawTuple_encode, hmode]
        have hallD : ∀ cr : Fin (1 + kLog n) → Bool,
            doTestFn true (encodeRawTriInstance inst, List.ofFn cr) = false := fun cr => by
          simp [doTestFn, parseRawTuple_encode, hmode]
        rw [Finset.sum_congr rfl (fun cr _ => by
              rw [hallB cr, ite_eq_right (by decide), dite_eq_right (by rw [hallD cr]; decide)]),
          Finset.sum_const_zero, mul_zero]
        have hq2 : (2 : ℝ) ≤ (gapDenom n : ℝ) := by exact_mod_cast two_le_gapDenom n
        have : 1 / (gapDenom n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
        linarith
    · -- Mode 2: non-trivial spectral test (`0 ≤ α' < β' ≤ E`)!
      have hmode : classifyMode true (rawEdges inst.sites).length
          inst.aSign inst.aNum inst.bSign inst.bNum inst.denom = 2 := by
        simp [classifyMode, hc1, hc2]
      set E := (rawEdges inst.sites).length
      set a' : ℕ := if inst.bSign then E * inst.denom + inst.bNum else E * inst.denom - inst.bNum
      set b' : ℕ := if inst.aSign then E * inst.denom + inst.aNum else E * inst.denom - inst.aNum
      have hb_le : inst.bSign = false → inst.bNum ≤ E * inst.denom := by
        intro hbs
        by_contra hgt; push Not at hgt
        exact hc1 (by simp [hbs, hgt])
      have ha_le_3 : inst.aSign = true → inst.aNum ≤ 3 * E * inst.denom := by
        intro has
        by_contra hgt; push Not at hgt
        exact hc2 (by simp [has, hgt])
      have ha_le : inst.aSign = false → inst.aNum ≤ E * inst.denom := by
        intro has
        by_cases hbs : inst.bSign = true
        · exfalso
          have h1 : 0 ≤ signedRatR inst.aSign inst.aNum inst.denom := by
            simp only [signedRatR, has, Bool.false_eq_true, ↓reduceIte]; positivity
          have h2 : signedRatR inst.bSign inst.bNum inst.denom ≤ 0 := by
            simp only [signedRatR, hbs, ↓reduceIte]
            exact div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) inst.bNum]) hd_pos.le
          linarith
        · have hbsF : inst.bSign = false := Bool.eq_false_iff.mpr hbs
          have hltN : inst.aNum < inst.bNum := by
            simp only [signedRatR, has, hbsF, Bool.false_eq_true, ↓reduceIte] at hlt_ab
            rw [div_lt_div_iff_of_pos_right hd_pos] at hlt_ab
            exact_mod_cast hlt_ab
          have := hb_le hbsF
          omega
      have ha'_eq : (a' : ℝ) / (4 * (inst.denom : ℝ)) = α' := by
        dsimp only [a', α']
        cases hbs : inst.bSign
        · simp only [Bool.false_eq_true, ↓reduceIte, signedRatR]
          rw [Nat.cast_sub (hb_le hbs)]
          push_cast; rw [hEeq]; field_simp
        · simp only [↓reduceIte, signedRatR]
          push_cast; rw [hEeq]; field_simp; ring
      have hb'_eq : (b' : ℝ) / (4 * (inst.denom : ℝ)) = β' := by
        dsimp only [b', β']
        cases has : inst.aSign
        · simp only [Bool.false_eq_true, ↓reduceIte, signedRatR]
          rw [Nat.cast_sub (ha_le has)]
          push_cast; rw [hEeq]; field_simp
        · simp only [↓reduceIte, signedRatR]
          push_cast; rw [hEeq]; field_simp; ring
      have hb'_le_4Ed : b' ≤ 4 * E * inst.denom := by
        dsimp only [b']
        cases has : inst.aSign
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have : E * inst.denom ≤ 4 * E * inst.denom := by nlinarith
          omega
        · simp only [↓reduceIte]
          have := ha_le_3 has
          have : E * inst.denom + 3 * E * inst.denom = 4 * E * inst.denom := by ring
          omega
      have ha'_lt_b' : a' < b' := by
        have hlt' : α' < β' := by dsimp only [α', β']; linarith
        rw [← ha'_eq, ← hb'_eq, div_lt_div_iff_of_pos_right (by positivity)] at hlt'
        exact_mod_cast hlt'
      set M := 2 ^ hLog n
      set L := 2 ^ kLog n
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
      have hE_lt_M : E < M := by
        have h1 := rawEdges_length_le inst.sites
        have h2 := sites_length_le_encode inst
        have h4 : inst.sites.length * inst.sites.length ≤ n * n := Nat.mul_le_mul h2 h2
        dsimp only [E, M]; omega
      have hab'_le_8Md : a' + b' ≤ 8 * M * inst.denom := by
        have : a' + b' ≤ 8 * E * inst.denom := by nlinarith
        have : 8 * E * inst.denom ≤ 8 * M * inst.denom := by nlinarith
        omega
      set K := (Finset.univ.filter fun r : Fin (kLog n) → Bool =>
        ofBits (List.ofFn r) * biasDen true M inst.denom <
          L * biasNum true M E
            inst.aSign inst.aNum inst.bSign inst.bNum inst.denom).card
      have hbias : (biasNum true M E
            inst.aSign inst.aNum inst.bSign inst.bNum inst.denom : ℝ) /
            (biasDen true M inst.denom : ℝ) ≤ (K : ℝ) / (2 ^ kLog n : ℝ) ∧
          (K : ℝ) / (2 ^ kLog n : ℝ) <
            (biasNum true M E
              inst.aSign inst.aNum inst.bSign inst.bNum inst.denom : ℝ) /
              (biasDen true M inst.denom : ℝ) + 1 / (2 ^ kLog n : ℝ) :=
        card_bias_bounds (L := n) (num := biasNum true M E
          inst.aSign inst.aNum inst.bSign inst.bNum inst.denom)
          (den := biasDen true M inst.denom) (by unfold biasDen; positivity)
          (by unfold biasNum biasDen; simp only [↓reduceIte]; exact Nat.sub_le _ _)
      have hnum_div : (biasNum true M E
            inst.aSign inst.aNum inst.bSign inst.bNum inst.denom : ℝ) /
            (biasDen true M inst.denom : ℝ) =
          1 - (α' + β') / (2 * (M : ℝ)) := by
        unfold biasNum biasDen
        simp only [↓reduceIte]
        change ((8 * M * inst.denom - (a' + b') : ℕ) : ℝ) / ((8 * M * inst.denom : ℕ) : ℝ) = _
        rw [Nat.cast_sub hab'_le_8Md, ← ha'_eq, ← hb'_eq]
        push_cast; field_simp; ring
      have hgap_4M : 2 / (gapDenom n : ℝ) ≤ (β' - α') / (4 * (M : ℝ)) := by
        have hdiff : β' - α' = (signedRatR inst.bSign inst.bNum inst.denom -
            signedRatR inst.aSign inst.aNum inst.denom) / 4 := by
          dsimp only [α', β']; ring
        rw [hdiff]
        have h1 : 1 / (16 * (inst.denom : ℝ) * (M : ℝ)) ≤
            (signedRatR inst.bSign inst.bNum inst.denom -
              signedRatR inst.aSign inst.aNum inst.denom) / 4 / (4 * (M : ℝ)) := by
          rw [div_div, show (4 : ℝ) * (4 * (M : ℝ)) = 16 * (M : ℝ) by ring,
            show (1 : ℝ) / (16 * (inst.denom : ℝ) * (M : ℝ)) =
              (1 / (inst.denom : ℝ)) / (16 * (M : ℝ)) by field_simp]
          exact div_le_div_of_nonneg_right hgap_ab (by positivity)
        have h2 : 2 / (gapDenom n : ℝ) ≤ 1 / (16 * (inst.denom : ℝ) * (M : ℝ)) := by
          rw [div_le_div_iff₀ hq_pos (by positivity)]
          have h3 : (inst.denom : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : inst.denom ≤ n + 1)
          have h4 : (M : ℝ) ≤ 2 * ((n : ℝ) * (n : ℝ) + 2) := by exact_mod_cast hM_le
          have h5 : (gapDenom n : ℝ) = 32 * ((n : ℝ) + 1) * (2 * ((n : ℝ) * (n : ℝ) + 2)) := by
            unfold gapDenom; push_cast; ring
          nlinarith
        exact h2.trans h1
      constructor
      · intro hyes
        have hQyes : β' ≤ maxEigenvalue G.qmcOp := by dsimp only [β']; linarith
        set ε : ℝ := (M : ℝ) / (gapDenom n : ℝ)
        have hε_pos : 0 < ε := by positivity
        obtain ⟨v₀, hv₀⟩ := exists_unit_vec (Nat.two_pow_pos G.numQubits)
        have hne : ({ r | ∃ v : Fin (2 ^ G.numQubits) → ℂ, normSq v = 1 ∧ rayleigh G.qmcOp v = r } : Set ℝ).Nonempty :=
          ⟨rayleigh G.qmcOp v₀, v₀, hv₀, rfl⟩
        obtain ⟨r, ⟨v, hv, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (maxEigenvalue G.qmcOp) hε_pos)
        obtain ⟨ψ, hψ, hψ_ray⟩ := exists_padded_witness hmn hv G.qmcOp
        refine ⟨ψ, hψ, ?_⟩
        rw [singleVerifier_acceptProb_mode2 true inst hwf hmode ψ hψ, hψ_ray]
        have hK_lo : 1 - (α' + β') / (2 * (M : ℝ)) ≤ (K : ℝ) / (2 ^ kLog n : ℝ) :=
          hnum_div ▸ hbias.1
        have hε_bound : ε / (2 * (M : ℝ)) ≤ 1 / (gapDenom n : ℝ) := by
          dsimp only [ε]
          rw [div_div, div_le_div_iff₀ (by positivity) hq_pos]
          nlinarith
        have hQ_lo : (β' - ε) / (2 * (M : ℝ)) ≤ (1 / 2 : ℝ) * ((1 / (M : ℝ)) * rayleigh G.qmcOp v) := by
          have : (1 / 2 : ℝ) * ((1 / (M : ℝ)) * rayleigh G.qmcOp v) = rayleigh G.qmcOp v / (2 * (M : ℝ)) := by
            field_simp
          rw [this, div_le_div_iff_of_pos_right (by positivity)]
          linarith
        have halg : (β' - ε) / (2 * (M : ℝ)) + (1 / 2 : ℝ) * (1 - (α' + β') / (2 * (M : ℝ))) =
            1 / 2 + (β' - α') / (4 * (M : ℝ)) - ε / (2 * (M : ℝ)) := by
          field_simp; ring
        have hLcast : (L : ℝ) = (2 : ℝ) ^ kLog n := by dsimp only [L]; push_cast; rfl
        have h4q : (4 : ℝ) / (gapDenom n : ℝ) = 4 * (1 / (gapDenom n : ℝ)) := by ring
        have h2q : (2 : ℝ) / (gapDenom n : ℝ) = 2 * (1 / (gapDenom n : ℝ)) := by ring
        have hinvq_pos : (0 : ℝ) < 1 / (gapDenom n : ℝ) := by positivity
        have hK_half := mul_le_mul_of_nonneg_left hK_lo (by norm_num : (0 : ℝ) ≤ 1 / 2)
        change 1 / 2 + 1 / (gapDenom n : ℝ) ≤ (1 / 2 : ℝ) * ((1 / (M : ℝ)) * rayleigh G.qmcOp v +
          (K : ℝ) / (L : ℝ))
        rw [hLcast, mul_add]
        linarith
      · intro hno ψ hψ
        have hQno : maxEigenvalue G.qmcOp ≤ α' := by dsimp only [α']; linarith
        rw [singleVerifier_acceptProb_mode2 true inst hwf hmode ψ hψ]
        have hslice := sum_slice_rayleigh_qmcOp_le G hmn ψ hψ
        have hK_hi : (K : ℝ) / (2 ^ kLog n : ℝ) <
            1 - (α' + β') / (2 * (M : ℝ)) + 1 / (2 ^ kLog n : ℝ) :=
          hnum_div ▸ hbias.2
        have hQ_hi : (1 / 2 : ℝ) * ((1 / (M : ℝ)) *
            (∑ z : Fin (n - G.numQubits) → Bool,
              rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
                if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
                else z ⟨i.val - G.numQubits, by omega⟩))) ≤ α' / (2 * (M : ℝ)) := by
          have h1 : (1 / 2 : ℝ) * ((1 / (M : ℝ)) *
              (∑ z : Fin (n - G.numQubits) → Bool,
                rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
                  if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
                  else z ⟨i.val - G.numQubits, by omega⟩))) =
              (∑ z : Fin (n - G.numQubits) → Bool,
                rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
                  if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
                  else z ⟨i.val - G.numQubits, by omega⟩)) / (2 * (M : ℝ)) := by field_simp
          rw [h1, div_le_div_iff_of_pos_right (by positivity)]
          linarith
        have halg : α' / (2 * (M : ℝ)) + (1 / 2 : ℝ) * (1 - (α' + β') / (2 * (M : ℝ)) + 1 / (L : ℝ)) =
            1 / 2 - (β' - α') / (4 * (M : ℝ)) + 1 / (2 * (L : ℝ)) := by
          field_simp; ring
        have h2L : 1 / (2 * (L : ℝ)) ≤ 1 / (2 * (gapDenom n : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (gapDenom n : ℝ) < (L : ℝ) := by exact_mod_cast hL_gt
          linarith
        have hLcast : (L : ℝ) = (2 : ℝ) ^ kLog n := by dsimp only [L]; push_cast; rfl
        have h4q : (4 : ℝ) / (gapDenom n : ℝ) = 4 * (1 / (gapDenom n : ℝ)) := by ring
        have h2q : (2 : ℝ) / (gapDenom n : ℝ) = 2 * (1 / (gapDenom n : ℝ)) := by ring
        have hhalfq : (1 : ℝ) / (2 * (gapDenom n : ℝ)) = (1 / 2 : ℝ) * (1 / (gapDenom n : ℝ)) := by ring
        have hinvq_pos : (0 : ℝ) < 1 / (gapDenom n : ℝ) := by positivity
        have hK_half := mul_lt_mul_of_pos_left hK_hi (by norm_num : (0 : ℝ) < 1 / 2)
        change (1 / 2 : ℝ) * ((1 / (M : ℝ)) *
            (∑ z : Fin (n - G.numQubits) → Bool,
              rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
                if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
                else z ⟨i.val - G.numQubits, by omega⟩)) + (K : ℝ) / (L : ℝ)) ≤
          1 / 2 - 1 / (gapDenom n : ℝ)
        rw [hLcast] at halg h2L ⊢
        rw [mul_add]
        linarith

/-- Amplification repetition schedule `r(n) = 3 * (gapDenom n)^2` (polynomial in `n`). -/
def ampReps (n : ℕ) : ℕ := 3 * (gapDenom n) ^ 2

lemma computableInPolyTime_ampReps : ComputableInPolyTime ampReps encUnary encUnary := by
  unfold ampReps gapDenom
  have h : (fun n : ℕ => 3 * (32 * (n + 1) * (2 * (n * n + 2))) ^ 2) =
      (fun n : ℕ => 3 * ((32 * (n + 1) * (2 * (n * n + 2))) * (32 * (n + 1) * (2 * (n * n + 2))))) := by
    funext n; rw [sq]
  rw [h]; fun_prop

/-- **Amplified length-uniform `QMA` verifier** over `{Hadamard, NOT, CNOT, Toffoli}` with
    completeness `2/3` and soundness `1/3`. -/
noncomputable def amplifiedVerifier (isHeis : Bool) : UniformVerifierFamily :=
  (singleVerifier isHeis).amplify ampReps computableInPolyTime_ampReps

/-- **`QMA`-Membership in `cslib-frontier` (`List Bool` formulation, Quantum Max Cut)**. -/
theorem unitInducedQMCBits_mem_cslib_PromiseQMA :
    unitInducedQMCBits ∈ Cslib.Complexity.PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) encBits := by
  refine ⟨amplifiedVerifier false, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨inst, hwf, rfl, hyes⟩
    obtain ⟨ψ, hψ, hacc⟩ := (singleVerifier_QMC_gap inst hwf).1 hyes
    exact exists_two_thirds_le_acceptProb_amplify_of_gap (singleVerifier false)
      computableInPolyTime_ampReps (two_le_gapDenom _) le_rfl hψ hacc
  · rintro ⟨inst, hwf, rfl, hno⟩ Ψ hΨ
    exact acceptProb_amplify_le_of_gap (singleVerifier false)
      computableInPolyTime_ampReps (two_le_gapDenom _) le_rfl
      ((singleVerifier_QMC_gap inst hwf).2 hno) Ψ hΨ

/-- **`QMA`-Membership in `cslib-frontier` (`List Bool` formulation, Heisenberg)**. -/
theorem unitInducedHeisenbergBits_mem_cslib_PromiseQMA :
    unitInducedHeisenbergBits ∈ Cslib.Complexity.PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) encBits := by
  refine ⟨amplifiedVerifier true, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨inst, hwf, rfl, hyes⟩
    obtain ⟨ψ, hψ, hacc⟩ := (singleVerifier_Heisenberg_gap inst hwf).1 hyes
    exact exists_two_thirds_le_acceptProb_amplify_of_gap (singleVerifier true)
      computableInPolyTime_ampReps (two_le_gapDenom _) le_rfl hψ hacc
  · rintro ⟨inst, hwf, rfl, hno⟩ Ψ hΨ
    exact acceptProb_amplify_le_of_gap (singleVerifier true)
      computableInPolyTime_ampReps (two_le_gapDenom _) le_rfl
      ((singleVerifier_Heisenberg_gap inst hwf).2 hno) Ψ hΨ

/-- **`QMA`-Membership in `cslib-frontier` (`RawTriInstance` formulation, Quantum Max Cut)**. -/
theorem unitInducedQMCCslib_mem_cslib_PromiseQMA :
    unitInducedQMCCslib ∈ Cslib.Complexity.PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) encRawTriInstance := by
  obtain ⟨V, hV⟩ := unitInducedQMCBits_mem_cslib_PromiseQMA
  refine ⟨V, fun inst => ⟨fun hyes => ?_, fun hno => ?_⟩⟩
  · obtain ⟨hge, hwf⟩ := hyes
    have hwf' : inst.WellFormed := hwf
    change (@dite _ inst.WellFormed (Classical.propDecidable _)
      (fun h => maxEigenvalue (inst.toGraph h).qmcOp) (fun _ => 0)) ≥ _ at hge
    rw [dite_eq_left hwf'] at hge
    exact (hV (encodeRawTriInstance inst)).1 ⟨inst, hwf', rfl, hge⟩
  · obtain ⟨⟨hle, _⟩, hwf⟩ := hno
    have hwf' : inst.WellFormed := hwf
    change (@dite _ inst.WellFormed (Classical.propDecidable _)
      (fun h => maxEigenvalue (inst.toGraph h).qmcOp) (fun _ => 0)) ≤ _ at hle
    rw [dite_eq_left hwf'] at hle
    exact (hV (encodeRawTriInstance inst)).2 ⟨inst, hwf', rfl, hle⟩

/-- **`QMA`-Membership in `cslib-frontier` (`RawTriInstance` formulation, Heisenberg)**. -/
theorem unitInducedHeisenbergCslib_mem_cslib_PromiseQMA :
    unitInducedHeisenbergCslib ∈ Cslib.Complexity.PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) encRawTriInstance := by
  obtain ⟨V, hV⟩ := unitInducedHeisenbergBits_mem_cslib_PromiseQMA
  refine ⟨V, fun inst => ⟨fun hyes => ?_, fun hno => ?_⟩⟩
  · obtain ⟨hle, hwf⟩ := hyes
    have hwf' : inst.WellFormed := hwf
    change (@dite _ inst.WellFormed (Classical.propDecidable _)
      (fun h => groundEnergy (inst.toGraph h).heisenbergHam) (fun _ => 0)) ≤ _ at hle
    rw [dite_eq_left hwf'] at hle
    exact (hV (encodeRawTriInstance inst)).1 ⟨inst, hwf', rfl, hle⟩
  · obtain ⟨⟨hge, _⟩, hwf⟩ := hno
    have hwf' : inst.WellFormed := hwf
    change _ ≤ (@dite _ inst.WellFormed (Classical.propDecidable _)
      (fun h => groundEnergy (inst.toGraph h).heisenbergHam) (fun _ => 0)) at hge
    rw [dite_eq_left hwf'] at hge
    exact (hV (encodeRawTriInstance inst)).2 ⟨inst, hwf', rfl, hge⟩

end SpectralAndMembership

end QMC.QMA.CslibVerifier
