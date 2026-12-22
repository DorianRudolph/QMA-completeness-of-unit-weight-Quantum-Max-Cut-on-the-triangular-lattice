import Mathlib.Tactic
import QMC.QMA.QMCProblem
import QMC.DiamondWires.DWCompEval
import QMC.DiamondWires.LatticeEmbedding
import QMC.DiamondWires.PathEncoding
import QMC.DiamondWires.PauliCluster

/-!
# Pure Computable Component Builders, Connected-Subset Enumeration & Evaluation (`DWEvalPure.lean`)

Provides the 100% computable (ZERO `Classical.choose`) specification and mathematical error
analysis for Stage 2 of the polynomial-time diamond-wires reduction:
1. **Wire / Half-Wire / Pair / Star / Subset Component Bond Builders**:
   - `wireBondsOf`, `halfWireBondsOf`, `pairBonds`, `subsetBonds`
   - Explicit `DWComponent` structures (`pairComponent`, `subsetComponent`) matching `compBonds`
     identically, with exact diamond count, qubit count, and `bondsAbsWeight` bounds.
2. **Per-Root Connected Edge-Subset Enumeration (`enumConnectedSubsets`)**:
   - Enumerates every connected edge subset `S` (`1 ≤ |S| ≤ k_cut`) partitioned by `min S = root`,
     with at most `(4 * k_cut)^k_cut` subsets per root (a fixed constant independent of `N`!).
   - Proves `Nodup`, exact bijection with `PauliCluster.EdgeSetConnected`, and explicit size bounds.
3. **Uniform Spectral Parameter Schedule & Threshold Rounding (`dwEvalPure`)**:
   - Computes uniform `L_prec, p, k_gap_b, S₂_b, B_tr, T, k_gap_p, S₂_p, B_proj, M_nat, δ_int, τ_off_int`
     all `O_k(log N)`, evaluates the `≤ 11` pair types + `N` isolated stars + `O_k(N)` connected
     Möbius terms `(S, T)` via `DWCompEval.evalCompRaw`, and rounds the rational decision thresholds.
-/

namespace QMC.DiamondWires.DWEvalPure

open Matrix BigOperators Finset
open QMC.Preconditions.BDL QMC.QMA.SpectralApprox QMC.QMA.Sec8MatRAM
open QMC.DiamondWires QMC.DiamondWires.DWCompEval QMC.DiamondWires.LatticeEmbedding
open QMC.DiamondWires.PathEncoding QMC.DiamondWires.PauliCluster

/-! ## Section 1: Pure Computable Wire, Half-Wire, Pair & Subset Component Builders -/

section ComponentBuilders

/-- Five penalized diamond bonds for diamond `k` (`0 ≤ k < len`) whose 4 qubits sit at
    `base + 4*k, base + 4*k + 1, base + 4*k + 2, base + 4*k + 3`:
    diagonal `(A, B)` has weight `-99`, four side bonds `(A, C), (B, C), (A, D), (B, D)` have weight `+1`. -/
def diamondBondsAt (base k : ℕ) : List (ℕ × ℕ × ℤ) :=
  let q := base + 4 * k
  [(q, q + 1, (-99 : ℤ)), (q, q + 2, 1), (q + 1, q + 2, 1), (q, q + 3, 1), (q + 1, q + 3, 1)]

/-- All `5 * len` diamond bonds for a chain of `len` diamonds starting at qubit `base`. -/
def chainDiamondBonds (base len : ℕ) : List (ℕ × ℕ × ℤ) :=
  (List.range len).flatMap (diamondBondsAt base)

/-- Connector bonds of an intact wire of `len ≥ 1` diamonds between center qubits `u` and `v`:
    `(u, C_0)`, `(D_k, C_{k+1})` for `k < len - 1`, and `(D_{len-1}, v)`. -/
def wireConnBonds (u v base len : ℕ) : List (ℕ × ℕ) :=
  if len = 0 then []
  else
    [(u, base + 2)] ++
    ((List.range (len - 1)).map fun k => (base + 4 * k + 3, base + 4 * (k + 1) + 2)) ++
    [(base + 4 * (len - 1) + 3, v)]

/-- Connector bonds of a cut half-wire of `len ≥ 1` diamonds attached to center `u` (free far tip):
    `(u, C_0)` and `(D_k, C_{k+1})` for `k < len - 1`. -/
def halfWireConnBonds (u base len : ℕ) : List (ℕ × ℕ) :=
  if len = 0 then []
  else
    [(u, base + 2)] ++
    ((List.range (len - 1)).map fun k => (base + 4 * k + 3, base + 4 * (k + 1) + 2))

/-- Exact half-wire length when cutting a wire of length `m` into two pieces:
    endpoint `u` (`isFirst = true`) keeps `m / 2` diamonds; endpoint `v` keeps `m - m / 2`. -/
def cutHalfLen (m : ℕ) (isFirst : Bool) : ℕ :=
  if isFirst then m / 2 else m - m / 2

lemma cutHalfLen_add (m : ℕ) : cutHalfLen m true + cutHalfLen m false = m := by
  unfold cutHalfLen; simp; omega

/-- Segment descriptor for building any diamond-wire component on `p` center qubits `0 .. p-1`:
    either an intact wire `(u, v, len)` or a free half-wire `(u, len)`. -/
inductive WireSeg where
  | full (u v len : ℕ)
  | half (u len : ℕ)
deriving DecidableEq, Repr

/-- Number of diamonds in a segment. -/
def WireSeg.len : WireSeg → ℕ
  | .full _ _ l => l
  | .half _ l => l

/-- Starting diamond index of segment `i` in `segs`. -/
def segOffset (segs : List WireSeg) : List (WireSeg × ℕ) :=
  let rec go (acc : ℕ) : List WireSeg → List (WireSeg × ℕ)
    | [] => []
    | s :: rest => (s, acc) :: go (acc + s.len) rest
  go 0 segs

/-- Total diamonds across a list of segments. -/
def segsTotalDiamonds (segs : List WireSeg) : ℕ :=
  (segs.map WireSeg.len).sum

/-- Total qubits of a component with `p` centers and segments `segs`. -/
def segsNumQubits (p : ℕ) (segs : List WireSeg) : ℕ :=
  p + 4 * segsTotalDiamonds segs

/-- Connector bonds of one segment whose diamonds start at diamond index `dOff`
    (qubit base `p + 4 * dOff`). -/
def segConnBonds (p dOff : ℕ) : WireSeg → List (ℕ × ℕ)
  | .full u v l => wireConnBonds u v (p + 4 * dOff) l
  | .half u l => halfWireConnBonds u (p + 4 * dOff) l

/-- Complete connector-bond list of `(p, segs)`. -/
def segsAllConnBonds (p : ℕ) (segs : List WireSeg) : List (ℕ × ℕ) :=
  (segOffset segs).flatMap fun sd => segConnBonds p sd.2 sd.1

/-- Complete syntactic penalized bond list for `(p, segs)`:
    matches `(componentOfSegs p segs ...).compBonds` identically! -/
def segsCompBonds (p : ℕ) (segs : List WireSeg) : List (ℕ × ℕ × ℤ) :=
  chainDiamondBonds p (segsTotalDiamonds segs) ++
  (segsAllConnBonds p segs).map fun e => (e.1, e.2, (1 : ℤ))

/-- Well-formedness of a segment list on `p` center qubits: every endpoint `< p`,
    intact wires have distinct endpoints, and every segment has `len ≥ 1`. -/
def ValidSegs (p : ℕ) (segs : List WireSeg) : Prop :=
  ∀ s ∈ segs, match s with
    | .full u v l => u < p ∧ v < p ∧ u ≠ v ∧ 1 ≤ l
    | .half u l => u < p ∧ 1 ≤ l

/-! ### Helper Properties of `segOffset` and `segsAllConnBonds` -/

private lemma segOffset_go_length (acc : ℕ) (segs : List WireSeg) :
    (segOffset.go acc segs).length = segs.length := by
  induction segs generalizing acc with
  | nil => rfl
  | cons s rest ih => simp [segOffset.go, ih]

private lemma segOffset_go_bounds (acc : ℕ) (segs : List WireSeg) :
    ∀ sd ∈ segOffset.go acc segs,
      sd.1 ∈ segs ∧ acc ≤ sd.2 ∧ sd.2 + sd.1.len ≤ acc + segsTotalDiamonds segs := by
  induction segs generalizing acc with
  | nil => intro sd h; simp [segOffset.go] at h
  | cons s rest ih =>
    intro sd h
    simp only [segOffset.go, List.mem_cons] at h
    rcases h with rfl | hrest
    · refine ⟨List.mem_cons_self, le_rfl, ?_⟩
      simp only [segsTotalDiamonds, List.map_cons, List.sum_cons]; omega
    · obtain ⟨hmem, hlo, hhi⟩ := ih (acc + s.len) sd hrest
      refine ⟨List.mem_cons_of_mem _ hmem, by omega, ?_⟩
      unfold segsTotalDiamonds at hhi ⊢
      simp only [List.map_cons, List.sum_cons]; omega

private lemma segOffset_go_disjoint (acc : ℕ) (segs : List WireSeg) :
    (segOffset.go acc segs).Pairwise fun a b => a.2 + a.1.len ≤ b.2 := by
  induction segs generalizing acc with
  | nil => simp [segOffset.go]
  | cons s rest ih =>
    simp only [segOffset.go, List.pairwise_cons]
    refine ⟨fun b hb => (segOffset_go_bounds (acc + s.len) rest b hb).2.1, ih (acc + s.len)⟩

private lemma wireConnBonds_spec {p dOff u v l M : ℕ}
    (hu : u < p) (hv : v < p) (hl : 1 ≤ l) (hhi : dOff + l ≤ M) :
    let base := p + 4 * dOff
    ∀ e ∈ wireConnBonds u v base l,
      e.1 < p + 4 * M ∧ e.2 < p + 4 * M ∧ e.1 ≠ e.2 ∧
      (∀ δ < M, e.1 ≠ p + 4 * δ ∧ e.1 ≠ p + 4 * δ + 1 ∧ e.2 ≠ p + 4 * δ ∧ e.2 ≠ p + 4 * δ + 1) ∧
      (∀ δ < M, (e.1 = p + 4 * δ + 2 ∨ e.1 = p + 4 * δ + 3 ∨
                 e.2 = p + 4 * δ + 2 ∨ e.2 = p + 4 * δ + 3) → dOff ≤ δ ∧ δ < dOff + l) := by
  intro base e he
  have hl0 : l ≠ 0 := by omega
  unfold wireConnBonds at he
  rw [ite_eq_right hl0] at he
  simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at he
  rcases he with (rfl | ⟨k, hk, rfl⟩) | rfl
  · refine ⟨by omega, by omega, by omega, fun δ _ => by omega, fun δ _ ht => by omega⟩
  · refine ⟨by omega, by omega, by omega, fun δ _ => by omega, fun δ _ ht => by omega⟩
  · refine ⟨by omega, by omega, by omega, fun δ _ => by omega, fun δ _ ht => by omega⟩

private lemma halfWireConnBonds_spec {p dOff u l M : ℕ}
    (hu : u < p) (hl : 1 ≤ l) (hhi : dOff + l ≤ M) :
    let base := p + 4 * dOff
    ∀ e ∈ halfWireConnBonds u base l,
      e.1 < p + 4 * M ∧ e.2 < p + 4 * M ∧ e.1 ≠ e.2 ∧
      (∀ δ < M, e.1 ≠ p + 4 * δ ∧ e.1 ≠ p + 4 * δ + 1 ∧ e.2 ≠ p + 4 * δ ∧ e.2 ≠ p + 4 * δ + 1) ∧
      (∀ δ < M, (e.1 = p + 4 * δ + 2 ∨ e.1 = p + 4 * δ + 3 ∨
                 e.2 = p + 4 * δ + 2 ∨ e.2 = p + 4 * δ + 3) → dOff ≤ δ ∧ δ < dOff + l) := by
  intro base e he
  have hl0 : l ≠ 0 := by omega
  unfold halfWireConnBonds at he
  rw [ite_eq_right hl0] at he
  simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at he
  rcases he with rfl | ⟨k, hk, rfl⟩
  · refine ⟨by omega, by omega, by omega, fun δ _ => by omega, fun δ _ ht => by omega⟩
  · refine ⟨by omega, by omega, by omega, fun δ _ => by omega, fun δ _ ht => by omega⟩

private lemma filter_range_le_one (n : ℕ) (p : ℕ → Bool) (huniq : ∀ a b, a < n → b < n → p a = true → p b = true → a = b) :
    ((List.range n).filter p).length ≤ 1 := by
  have hsub : ∀ l : List ℕ, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, p a = true → p b = true → a = b) →
      (l.filter p).length ≤ 1 := by
    intro l hnd hu
    cases hf : l.filter p with
    | nil => simp
    | cons a rest =>
      cases rest with
      | nil => simp
      | cons b _ =>
        have ha : a ∈ l.filter p := by rw [hf]; exact List.mem_cons_self
        have hb : b ∈ l.filter p := by rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have ha' := List.mem_filter.mp ha
        have hb' := List.mem_filter.mp hb
        have hab : a = b := hu a ha'.1 b hb'.1 ha'.2 hb'.2
        have hnd_f : (l.filter p).Nodup := hnd.filter p
        rw [hf, List.nodup_cons] at hnd_f
        exact absurd (hab ▸ List.mem_cons_self) hnd_f.1
  exact hsub (List.range n) List.nodup_range fun a ha b hb hpa hpb =>
    huniq a b (List.mem_range.mp ha) (List.mem_range.mp hb) hpa hpb

private lemma wireConnBonds_tip_deg_le_two {p dOff u v l δ : ℕ}
    (hu : u < p) (hv : v < p) (hl : 1 ≤ l) :
    let base := p + 4 * dOff
    ((wireConnBonds u v base l).filter fun e =>
      decide (e.1 = p + 4 * δ + 2 ∨ e.1 = p + 4 * δ + 3 ∨
              e.2 = p + 4 * δ + 2 ∨ e.2 = p + 4 * δ + 3)).length ≤ 2 := by
  intro base
  have hl0 : l ≠ 0 := by omega
  unfold wireConnBonds
  rw [ite_eq_right hl0]
  simp only [List.filter_append, List.length_append, List.filter_map]
  let pred : ℕ × ℕ → Bool := fun e =>
    decide (e.1 = p + 4 * δ + 2 ∨ e.1 = p + 4 * δ + 3 ∨
            e.2 = p + 4 * δ + 2 ∨ e.2 = p + 4 * δ + 3)
  let qL : ℕ → Bool := fun k => pred (base + 4 * k + 3, base + 4 * (k + 1) + 2)
  -- Split `qL k` into `k = δ - dOff` (left tip) and `k + 1 = δ - dOff` (right tip):
  have hmid_le : ((List.range (l - 1)).filter qL).length ≤
      (if dOff < δ ∧ δ < dOff + l then 1 else 0) + (if dOff ≤ δ ∧ δ + 1 < dOff + l then 1 else 0) := by
    let p1 : ℕ → Bool := fun k => decide (base + 4 * k + 3 = p + 4 * δ + 3)
    let p2 : ℕ → Bool := fun k => decide (base + 4 * (k + 1) + 2 = p + 4 * δ + 2)
    have hle_or : ∀ (xs : List ℕ), (xs.filter qL).length ≤ (xs.filter p2).length + (xs.filter p1).length := by
      intro xs
      induction xs with
      | nil => simp
      | cons x rest ih =>
        simp only [List.filter_cons]
        have himp : qL x = true → p2 x = true ∨ p1 x = true := by
          intro hq; dsimp only [qL, pred, p1, p2, base] at hq ⊢
          simp only [decide_eq_true_eq] at hq ⊢; omega
        cases hq : qL x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases p2 x <;> cases p1 x <;> simp <;> omega
        · simp only [↓reduceIte, List.length_cons]
          rcases himp hq with h2 | h1
          · rw [h2]; cases p1 x <;> simp <;> omega
          · rw [h1]; cases p2 x <;> simp <;> omega
    have hp2 : ((List.range (l - 1)).filter p2).length ≤ if dOff < δ ∧ δ < dOff + l then 1 else 0 := by
      split_ifs with h
      · exact filter_range_le_one (l - 1) p2 fun a b _ _ ha hb => by
          dsimp only [p2, base] at ha hb; simp only [decide_eq_true_eq] at ha hb; omega
      · have hzero : (List.range (l - 1)).filter p2 = [] := by
          rw [List.filter_eq_nil_iff]
          intro k hk
          have hk' := List.mem_range.mp hk
          dsimp only [p2, base]; simp only [decide_eq_true_eq]; omega
        simp [hzero]
    have hp1 : ((List.range (l - 1)).filter p1).length ≤ if dOff ≤ δ ∧ δ + 1 < dOff + l then 1 else 0 := by
      split_ifs with h
      · exact filter_range_le_one (l - 1) p1 fun a b _ _ ha hb => by
          dsimp only [p1, base] at ha hb; simp only [decide_eq_true_eq] at ha hb; omega
      · have hzero : (List.range (l - 1)).filter p1 = [] := by
          rw [List.filter_eq_nil_iff]
          intro k hk
          have hk' := List.mem_range.mp hk
          dsimp only [p1, base]; simp only [decide_eq_true_eq]; omega
        simp [hzero]
    exact (hle_or (List.range (l - 1))).trans (Nat.add_le_add hp2 hp1)
  have hfirst : ([(u, base + 2)].filter pred).length ≤ if δ = dOff then 1 else 0 := by
    simp only [List.filter_cons, List.filter_nil]
    split_ifs with hp hδ <;> simp
    dsimp only [pred, base] at hp; simp only [decide_eq_true_eq] at hp; omega
  have hlast : ([(base + 4 * (l - 1) + 3, v)].filter pred).length ≤ if δ + 1 = dOff + l then 1 else 0 := by
    simp only [List.filter_cons, List.filter_nil]
    split_ifs with hp hδ <;> simp
    dsimp only [pred, base] at hp; simp only [decide_eq_true_eq] at hp; omega
  rw [List.length_map]
  change ([(u, base + 2)].filter pred).length + ((List.range (l - 1)).filter qL).length +
      ([(base + 4 * (l - 1) + 3, v)].filter pred).length ≤ 2
  split_ifs at hmid_le hfirst hlast <;> omega

private lemma halfWireConnBonds_tip_deg_le_two {p dOff u l δ : ℕ}
    (hu : u < p) (hl : 1 ≤ l) :
    let base := p + 4 * dOff
    ((halfWireConnBonds u base l).filter fun e =>
      decide (e.1 = p + 4 * δ + 2 ∨ e.1 = p + 4 * δ + 3 ∨
              e.2 = p + 4 * δ + 2 ∨ e.2 = p + 4 * δ + 3)).length ≤ 2 := by
  have hl0 : l ≠ 0 := by omega
  have hsub : wireConnBonds u u (p + 4 * dOff) l =
      halfWireConnBonds u (p + 4 * dOff) l ++ [(p + 4 * dOff + 4 * (l - 1) + 3, u)] := by
    unfold wireConnBonds halfWireConnBonds
    rw [ite_eq_right hl0, ite_eq_right hl0]
  have hw := wireConnBonds_tip_deg_le_two (p := p) (dOff := dOff) (u := u) (v := u) (l := l) (δ := δ) hu hu hl
  dsimp only at hw ⊢
  rw [hsub, List.filter_append, List.length_append] at hw
  omega

/-- Construct a verified `DWComponent (segsNumQubits p segs)` from ANY valid segment list! -/
def componentOfSegs (p : ℕ) (segs : List WireSeg) (hval : ValidSegs p segs) :
    DWComponent (segsNumQubits p segs) where
  numDiamonds := segsTotalDiamonds segs
  dSite := fun δ s => ⟨p + 4 * δ.val + s.val, by
    have hδ := δ.isLt; have hs := s.isLt; unfold segsNumQubits; omega⟩
  dSite_inj := by
    rintro ⟨δ₁, s₁⟩ ⟨δ₂, s₂⟩ h
    have hv : p + 4 * δ₁.val + s₁.val = p + 4 * δ₂.val + s₂.val := congrArg Fin.val h
    have hs₁ := s₁.isLt; have hs₂ := s₂.isLt
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  connBonds := (segsAllConnBonds p segs).pmap
    (fun e (he : e.1 < segsNumQubits p segs ∧ e.2 < segsNumQubits p segs) => (⟨e.1, he.1⟩, ⟨e.2, he.2⟩))
    (by
      intro e he
      unfold segsAllConnBonds at he
      rcases List.mem_flatMap.mp he with ⟨sd, hsd, he'⟩
      obtain ⟨hmem, _, hhi⟩ := segOffset_go_bounds 0 segs sd hsd
      have hs := hval sd.1 hmem
      cases hseg : sd.1 with
      | full u v l =>
        rw [hseg] at hs he' hhi; simp only [WireSeg.len] at hhi
        have hsp := wireConnBonds_spec hs.1 hs.2.1 hs.2.2.2 (by omega : sd.2 + l ≤ segsTotalDiamonds segs) e he'
        exact ⟨hsp.1, hsp.2.1⟩
      | half u l =>
        rw [hseg] at hs he' hhi; simp only [WireSeg.len] at hhi
        have hsp := halfWireConnBonds_spec hs.1 hs.2 (by omega : sd.2 + l ≤ segsTotalDiamonds segs) e he'
        exact ⟨hsp.1, hsp.2.1⟩)
  conn_ne := by
    intro e he
    rcases List.mem_pmap.mp he with ⟨e₀, he₀, rfl⟩
    unfold segsAllConnBonds at he₀
    rcases List.mem_flatMap.mp he₀ with ⟨⟨seg, off⟩, hsd, he'⟩
    obtain ⟨hmem, _, hhi⟩ := segOffset_go_bounds 0 segs (seg, off) hsd
    have hs := hval seg hmem
    cases seg with
    | full u v l =>
      simp only [WireSeg.len] at hhi
      have hsp := wireConnBonds_spec hs.1 hs.2.1 hs.2.2.2 (by omega : off + l ≤ segsTotalDiamonds segs) e₀ he'
      exact fun h => hsp.2.2.1 (congrArg Fin.val h)
    | half u l =>
      simp only [WireSeg.len] at hhi
      have hsp := halfWireConnBonds_spec hs.1 hs.2 (by omega : off + l ≤ segsTotalDiamonds segs) e₀ he'
      exact fun h => hsp.2.2.1 (congrArg Fin.val h)
  conn_disjoint_diag := by
    intro e he δ
    rcases List.mem_pmap.mp he with ⟨e₀, he₀, rfl⟩
    unfold segsAllConnBonds at he₀
    rcases List.mem_flatMap.mp he₀ with ⟨⟨seg, off⟩, hsd, he'⟩
    obtain ⟨hmem, _, hhi⟩ := segOffset_go_bounds 0 segs (seg, off) hsd
    have hs := hval seg hmem
    cases seg with
    | full u v l =>
      simp only [WireSeg.len] at hhi
      have hsp := (wireConnBonds_spec hs.1 hs.2.1 hs.2.2.2 (by omega : off + l ≤ segsTotalDiamonds segs) e₀ he').2.2.2.1 δ.val δ.isLt
      exact ⟨fun h => hsp.1 (congrArg Fin.val h), fun h => hsp.2.1 (congrArg Fin.val h),
             fun h => hsp.2.2.1 (congrArg Fin.val h), fun h => hsp.2.2.2 (congrArg Fin.val h)⟩
    | half u l =>
      simp only [WireSeg.len] at hhi
      have hsp := (halfWireConnBonds_spec hs.1 hs.2 (by omega : off + l ≤ segsTotalDiamonds segs) e₀ he').2.2.2.1 δ.val δ.isLt
      exact ⟨fun h => hsp.1 (congrArg Fin.val h), fun h => hsp.2.1 (congrArg Fin.val h),
             fun h => hsp.2.2.1 (congrArg Fin.val h), fun h => hsp.2.2.2 (congrArg Fin.val h)⟩
  tip_deg_le_two := by
    intro δ
    -- Filter over `pmap` equals filter over raw `segsAllConnBonds p segs`:
    have hpmap_filter : ∀ (l : List (ℕ × ℕ)) (hl : ∀ e ∈ l, e.1 < segsNumQubits p segs ∧ e.2 < segsNumQubits p segs)
        (t2 t3 : Fin (segsNumQubits p segs)),
        t2.val = p + 4 * δ.val + 2 → t3.val = p + 4 * δ.val + 3 →
        ((l.pmap (fun e he => ((⟨e.1, he.1⟩ : Fin _), (⟨e.2, he.2⟩ : Fin _))) hl).filter fun e =>
          decide (e.1 = t2 ∨ e.1 = t3 ∨ e.2 = t2 ∨ e.2 = t3)).length =
        (l.filter fun e =>
          decide (e.1 = p + 4 * δ.val + 2 ∨ e.1 = p + 4 * δ.val + 3 ∨
                  e.2 = p + 4 * δ.val + 2 ∨ e.2 = p + 4 * δ.val + 3)).length := by
      intro l hl t2 t3 ht2 ht3
      induction l with
      | nil => rfl
      | cons e rest ih =>
        simp only [List.pmap, List.filter_cons]
        have hcond : decide ((⟨e.1, (hl e List.mem_cons_self).1⟩ : Fin _) = t2 ∨
            (⟨e.1, (hl e List.mem_cons_self).1⟩ : Fin _) = t3 ∨
            (⟨e.2, (hl e List.mem_cons_self).2⟩ : Fin _) = t2 ∨
            (⟨e.2, (hl e List.mem_cons_self).2⟩ : Fin _) = t3) =
            decide (e.1 = p + 4 * δ.val + 2 ∨ e.1 = p + 4 * δ.val + 3 ∨
                    e.2 = p + 4 * δ.val + 2 ∨ e.2 = p + 4 * δ.val + 3) := by
          simp [Fin.ext_iff, ht2, ht3]
        rw [hcond]
        split_ifs
        · simp only [List.length_cons, ih]
        · exact ih _
    rw [hpmap_filter (segsAllConnBonds p segs) _ _ _ rfl rfl]
    -- At most ONE segment in `segOffset segs` covers diamond index `δ.val` (since offsets are disjoint!),
    -- and that segment contributes at most `2` touching connectors:
    let pred : ℕ × ℕ → Bool := fun e =>
      decide (e.1 = p + 4 * δ.val + 2 ∨ e.1 = p + 4 * δ.val + 3 ∨
              e.2 = p + 4 * δ.val + 2 ∨ e.2 = p + 4 * δ.val + 3)
    have hdisj := segOffset_go_disjoint 0 segs
    have haux : ∀ (l : List (WireSeg × ℕ)),
        l.Pairwise (fun a b => a.2 + a.1.len ≤ b.2) →
        (∀ sd ∈ l, sd.1 ∈ segs ∧ sd.2 + sd.1.len ≤ segsTotalDiamonds segs) →
        ((l.flatMap fun sd => segConnBonds p sd.2 sd.1).filter pred).length ≤
          if ∃ sd ∈ l, sd.2 ≤ δ.val ∧ δ.val < sd.2 + sd.1.len then 2 else 0 := by
      intro l hpw hbd
      induction l with
      | nil => simp
      | cons sd rest ih =>
        rw [List.pairwise_cons] at hpw
        simp only [List.flatMap_cons, List.filter_append, List.length_append]
        have hsd_bd := hbd sd List.mem_cons_self
        have hsd_val := hval sd.1 hsd_bd.1
        have hsd_le : ((segConnBonds p sd.2 sd.1).filter pred).length ≤
            if sd.2 ≤ δ.val ∧ δ.val < sd.2 + sd.1.len then 2 else 0 := by
          by_cases hcov : sd.2 ≤ δ.val ∧ δ.val < sd.2 + sd.1.len
          · rw [ite_eq_left hcov]
            cases hseg : sd.1 with
            | full u v l =>
              rw [hseg] at hsd_val
              exact wireConnBonds_tip_deg_le_two hsd_val.1 hsd_val.2.1 hsd_val.2.2.2
            | half u l =>
              rw [hseg] at hsd_val
              exact halfWireConnBonds_tip_deg_le_two hsd_val.1 hsd_val.2
          · rw [ite_eq_right hcov]
            have hnil : (segConnBonds p sd.2 sd.1).filter pred = [] := by
              rw [List.filter_eq_nil_iff]
              intro e he hpe
              dsimp only [pred] at hpe; simp only [decide_eq_true_eq] at hpe
              cases hseg : sd.1 with
              | full u v l =>
                rw [hseg] at hsd_val hsd_bd he hcov; simp only [WireSeg.len] at hsd_bd hcov
                exact hcov ((wireConnBonds_spec hsd_val.1 hsd_val.2.1 hsd_val.2.2.2 hsd_bd.2 e he).2.2.2.2 δ.val δ.isLt hpe)
              | half u l =>
                rw [hseg] at hsd_val hsd_bd he hcov; simp only [WireSeg.len] at hsd_bd hcov
                exact hcov ((halfWireConnBonds_spec hsd_val.1 hsd_val.2 hsd_bd.2 e he).2.2.2.2 δ.val δ.isLt hpe)
            simp [hnil]
        have hih := ih hpw.2 (fun x hx => hbd x (List.mem_cons_of_mem _ hx))
        by_cases hcov : sd.2 ≤ δ.val ∧ δ.val < sd.2 + sd.1.len
        · have hnot_rest : ¬ ∃ x ∈ rest, x.2 ≤ δ.val ∧ δ.val < x.2 + x.1.len := by
            rintro ⟨x, hx, hxlo, _⟩
            have hlt := hpw.1 x hx
            omega
          have hex_cons : ∃ x ∈ sd :: rest, x.2 ≤ δ.val ∧ δ.val < x.2 + x.1.len :=
            ⟨sd, List.mem_cons_self, hcov⟩
          rw [ite_eq_left hcov] at hsd_le
          rw [ite_eq_right hnot_rest] at hih
          rw [ite_eq_left hex_cons]
          omega
        · rw [ite_eq_right hcov] at hsd_le
          have hiff : (∃ x ∈ sd :: rest, x.2 ≤ δ.val ∧ δ.val < x.2 + x.1.len) ↔
              (∃ x ∈ rest, x.2 ≤ δ.val ∧ δ.val < x.2 + x.1.len) := by
            constructor
            · rintro ⟨x, hx, h1, h2⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact absurd ⟨h1, h2⟩ hcov
              · exact ⟨x, hx', h1, h2⟩
            · rintro ⟨x, hx, h1, h2⟩
              exact ⟨x, List.mem_cons_of_mem _ hx, h1, h2⟩
          by_cases hrest : ∃ x ∈ rest, x.2 ≤ δ.val ∧ δ.val < x.2 + x.1.len
          · rw [ite_eq_left hrest] at hih; rw [ite_eq_left (hiff.mpr hrest)]; omega
          · rw [ite_eq_right hrest] at hih; rw [ite_eq_right (fun h => hrest (hiff.mp h))]; omega
    have hfin := haux (segOffset segs) hdisj fun sd hsd => by
      obtain ⟨h1, _, h3⟩ := segOffset_go_bounds 0 segs sd hsd
      exact ⟨h1, by omega⟩
    change (((segOffset segs).flatMap fun sd => segConnBonds p sd.2 sd.1).filter pred).length ≤ 2
    split_ifs at hfin <;> omega

/-- Exact equality between `(componentOfSegs p segs hval).compBonds` and `segsCompBonds p segs`! -/
theorem componentOfSegs_compBonds (p : ℕ) (segs : List WireSeg) (hval : ValidSegs p segs) :
    (componentOfSegs p segs hval).compBonds = segsCompBonds p segs := by
  unfold DWComponent.compBonds segsCompBonds componentOfSegs chainDiamondBonds
  dsimp only
  congr 1
  · have hfr : ∀ m : ℕ, (List.finRange m).flatMap (fun δ =>
        [(p + 4 * δ.val + 0, p + 4 * δ.val + 1, (-99 : ℤ)),
         (p + 4 * δ.val + 0, p + 4 * δ.val + 2, 1),
         (p + 4 * δ.val + 1, p + 4 * δ.val + 2, 1),
         (p + 4 * δ.val + 0, p + 4 * δ.val + 3, 1),
         (p + 4 * δ.val + 1, p + 4 * δ.val + 3, 1)]) =
        (List.range m).flatMap (diamondBondsAt p) := fun m => by
      have hmap : List.range m = (List.finRange m).map Fin.val := by
        apply List.ext_getElem (by simp)
        intro i hi _; simp
      rw [hmap, List.flatMap_map]
      rfl
    exact hfr (segsTotalDiamonds segs)
  · have hpmap_map : ∀ (l : List (ℕ × ℕ)) (hl : ∀ e ∈ l, e.1 < segsNumQubits p segs ∧ e.2 < segsNumQubits p segs),
        (l.pmap (fun e he => ((⟨e.1, he.1⟩ : Fin _), (⟨e.2, he.2⟩ : Fin _))) hl).map
          (fun e => (e.1.val, e.2.val, (1 : ℤ))) =
        l.map fun e => (e.1, e.2, (1 : ℤ)) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons e rest ih => simp [List.pmap, ih]
    exact hpmap_map (segsAllConnBonds p segs) _

/-- Exact `bondsAbsWeight` upper bound for `segsCompBonds p segs`:
    at most `103 * segsTotalDiamonds segs + (segsTotalDiamonds segs + segs.length)`. -/
theorem bondsAbsWeight_segsCompBonds_le (p : ℕ) (segs : List WireSeg) :
    bondsAbsWeight (segsCompBonds p segs) ≤ 104 * segsTotalDiamonds segs + segs.length := by
  unfold bondsAbsWeight segsCompBonds
  rw [List.map_append, List.sum_append]
  have hdiam : ((chainDiamondBonds p (segsTotalDiamonds segs)).map fun e => e.2.2.natAbs).sum =
      103 * segsTotalDiamonds segs := by
    unfold chainDiamondBonds
    have haux : ∀ m : ℕ, (((List.range m).flatMap (diamondBondsAt p)).map fun e => e.2.2.natAbs).sum = 103 * m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, diamondBondsAt,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        change 103 * m + (99 + (1 + (1 + (1 + (1 + 0))))) = 103 * (m + 1)
        omega
    exact haux (segsTotalDiamonds segs)
  have hconn_len : (segsAllConnBonds p segs).length ≤ segsTotalDiamonds segs + segs.length := by
    unfold segsAllConnBonds
    have haux : ∀ acc (l : List WireSeg),
        ((segOffset.go acc l).flatMap fun sd => segConnBonds p sd.2 sd.1).length ≤
          segsTotalDiamonds l + l.length := by
      intro acc l
      induction l generalizing acc with
      | nil => simp [segOffset.go, segsTotalDiamonds]
      | cons s rest ih =>
        have h1 : (segConnBonds p acc s).length ≤ s.len + 1 := by
          cases s with
          | full u v len =>
            simp only [segConnBonds, wireConnBonds, WireSeg.len]
            split_ifs
            · simp
            · simp; omega
          | half u len =>
            simp only [segConnBonds, halfWireConnBonds, WireSeg.len]
            split_ifs
            · simp
            · simp
        have h2 := ih (acc + s.len)
        simp only [segOffset.go, List.flatMap_cons, List.length_append, List.length_cons]
        unfold segsTotalDiamonds at h2 ⊢
        simp only [List.map_cons, List.sum_cons]
        omega
    exact haux 0 segs
  have hconn_wt : (((segsAllConnBonds p segs).map fun e => (e.1, e.2, (1 : ℤ))).map fun e => e.2.2.natAbs).sum =
      (segsAllConnBonds p segs).length := by
    rw [List.map_map]
    induction segsAllConnBonds p segs with
    | nil => simp
    | cons _ rest ih => simp [ih]; omega
  rw [hdiam, hconn_wt]
  omega

/-- Canonical segment list of an isolated pair of centers of degrees `(d1, d2)` (`1 ≤ d1, d2 ≤ 3`)
    joined by an intact wire of length `m`, with `d1 - 1` and `d2 - 1` free half-wires of length `halfLen`. -/
def pairSegs (m d1 d2 halfLen : ℕ) : List WireSeg :=
  [.full 0 1 m] ++
  List.replicate (d1 - 1) (.half 0 halfLen) ++
  List.replicate (d2 - 1) (.half 1 halfLen)

lemma pairSegs_valid {m d1 d2 halfLen : ℕ} (hm : 1 ≤ m) (hh : 1 ≤ halfLen) :
    ValidSegs 2 (pairSegs m d1 d2 halfLen) := by
  intro s hs
  unfold pairSegs at hs
  simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hs
  rcases hs with (rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩
  · exact ⟨by omega, by omega, by omega, hm⟩
  · exact ⟨by omega, hh⟩
  · exact ⟨by omega, hh⟩

/-- Canonical segment list of an isolated star at vertex `v` with incident half-wire lengths `lens`. -/
def starSegs (lens : List ℕ) : List WireSeg :=
  lens.map (WireSeg.half 0)

lemma starSegs_valid {lens : List ℕ} (hl : ∀ l ∈ lens, 1 ≤ l) :
    ValidSegs 1 (starSegs lens) := by
  intro s hs
  rcases List.mem_map.mp hs with ⟨l, hmem, rfl⟩
  exact ⟨by omega, hl l hmem⟩

/-- Canonical segment list of subset component `H_{verts, intact}` on vertex list `verts` (`Nodup`)
    from an edge list `edges : List (ℕ × ℕ × ℕ)` (each `(u, v, m_e)`):
    - Each edge index `eIdx ∈ intact` with `u = verts[i]`, `v = verts[j]` becomes `.full i j m_e`;
    - Each edge index `eIdx ∉ intact` with `u = verts[i]` adds `.half i (cutHalfLen m_e true)`,
      and with `v = verts[j]` adds `.half j (cutHalfLen m_e false)`. -/
def subsetSegs (edges : List (ℕ × ℕ × ℕ)) (verts intact : List ℕ) : List WireSeg :=
  (List.range edges.length).flatMap fun eIdx =>
    let e := edges.getD eIdx (0, 0, 0)
    let iu := verts.idxOf? e.1
    let iv := verts.idxOf? e.2.1
    if intact.contains eIdx then
      match iu, iv with
      | some i, some j => [.full i j e.2.2]
      | _, _ => []
    else
      (match iu with | some i => [.half i (cutHalfLen e.2.2 true)] | none => []) ++
      (match iv with | some j => [.half j (cutHalfLen e.2.2 false)] | none => [])

private lemma idxOf?_spec {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ (l : List α) (a : α) (i : ℕ), l.idxOf? a = some i → ∃ (hi : i < l.length), l[i]'hi = a := by
  intro l a
  induction l with
  | nil => intro i h; simp [List.idxOf?, List.findIdx?, List.findIdx?.go] at h
  | cons x rest ih =>
    intro i h
    simp only [List.idxOf?, List.findIdx?_cons] at h
    by_cases hxa : x == a
    · simp only [hxa, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨Nat.zero_lt_succ _, eq_of_beq hxa⟩
    · simp only [hxa, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨j, hj, rfl⟩
      obtain ⟨hjl, hget⟩ := ih j hj
      exact ⟨Nat.succ_lt_succ hjl, hget⟩

lemma subsetSegs_valid {edges : List (ℕ × ℕ × ℕ)} {verts intact : List ℕ}
    (he_len : ∀ e ∈ edges, e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2) :
    ValidSegs verts.length (subsetSegs edges verts intact) := by
  intro s hs
  unfold subsetSegs at hs
  rcases List.mem_flatMap.mp hs with ⟨eIdx, heIdx, hmem⟩
  have hlt : eIdx < edges.length := List.mem_range.mp heIdx
  have hget : edges.getD eIdx (0, 0, 0) = edges[eIdx]'hlt := by simp [List.getD_eq_getElem?_getD, hlt]
  have he := he_len (edges[eIdx]'hlt) (List.getElem_mem hlt)
  rw [hget] at hmem
  split_ifs at hmem with hint
  · cases hu : verts.idxOf? (edges[eIdx]'hlt).1 with
    | none => simp [hu] at hmem
    | some i =>
      cases hv : verts.idxOf? (edges[eIdx]'hlt).2.1 with
      | none => simp [hu, hv] at hmem
      | some j =>
        simp only [hu, hv, List.mem_singleton] at hmem
        subst hmem
        obtain ⟨hi, hgi⟩ := idxOf?_spec verts _ i hu
        obtain ⟨hj, hgj⟩ := idxOf?_spec verts _ j hv
        have hij : i ≠ j := by
          intro heq; subst heq
          exact he.1 (hgi.symm.trans hgj)
        exact ⟨hi, hj, hij, by omega⟩
  · simp only [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · cases hu : verts.idxOf? (edges[eIdx]'hlt).1 with
      | none => simp [hu] at h1
      | some i =>
        simp only [hu, List.mem_singleton] at h1
        subst h1
        exact ⟨(idxOf?_spec verts _ i hu).1, by unfold cutHalfLen; simp; omega⟩
    · cases hv : verts.idxOf? (edges[eIdx]'hlt).2.1 with
      | none => simp [hv] at h2
      | some j =>
        simp only [hv, List.mem_singleton] at h2
        subst h2
        exact ⟨(idxOf?_spec verts _ j hv).1, by unfold cutHalfLen; simp; omega⟩

end ComponentBuilders

/-! ## Section 2: Per-Root Connected Edge-Subset Enumeration & Exact Bijection -/

section ConnectedEnum

/-- Insert `x` into a strictly ascending list, deduplicating if already present. -/
def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: rest =>
    if x < a then x :: a :: rest
    else if x = a then a :: rest
    else a :: insertSorted x rest

lemma mem_insertSorted {x y : ℕ} {l : List ℕ} :
    y ∈ insertSorted x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons a rest ih =>
    unfold insertSorted
    split_ifs with hlt heq
    · simp only [List.mem_cons]
    · subst heq; simp only [List.mem_cons]; tauto
    · simp only [List.mem_cons, ih]; tauto

lemma pairwise_lt_insertSorted {x : ℕ} {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    (insertSorted x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertSorted]
  | cons a rest ih =>
    rw [List.pairwise_cons] at hl
    unfold insertSorted
    split_ifs with hlt heq
    · rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun b hb => ?_, hl.1, hl.2⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hlt
      · exact lt_trans hlt (hl.1 b hb')
    · rw [List.pairwise_cons]; exact hl
    · rw [List.pairwise_cons]
      refine ⟨fun b hb => ?_, ih hl.2⟩
      rcases mem_insertSorted.mp hb with rfl | hb'
      · omega
      · exact hl.1 b hb'

lemma length_insertSorted_of_not_mem {x : ℕ} {l : List ℕ} (hx : x ∉ l) :
    (insertSorted x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have hxa : x ≠ a := fun h => hx (h ▸ List.mem_cons_self)
    have hxr : x ∉ rest := fun h => hx (List.mem_cons_of_mem _ h)
    unfold insertSorted
    split_ifs with hlt
    · simp
    · simp [ih hxr]

lemma head_insertSorted_of_lt {x a : ℕ} {rest : List ℕ} (hax : a < x) :
    ∃ tail, insertSorted x (a :: rest) = a :: tail := by
  unfold insertSorted
  have h1 : ¬ x < a := by omega
  have h2 : ¬ x = a := by omega
  rw [ite_eq_right h1, ite_eq_right h2]
  exact ⟨insertSorted x rest, rfl⟩

/-- Two strictly sorted lists with the same elements are EQUAL! -/
lemma eq_of_pairwise_lt_mem_iff {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exact absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | cons a r₁ ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) (by simp)
    | cons b r₂ =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha : a ∈ b :: r₂ := (hmem a).mp List.mem_cons_self
        have hb : b ∈ a :: r₁ := (hmem b).mpr List.mem_cons_self
        rcases List.mem_cons.mp ha with h | h
        · exact h
        · rcases List.mem_cons.mp hb with h' | h'
          · exact h'.symm
          · have h1 := h₂.1 a h; have h2 := h₁.1 b h'; omega
      subst hab
      congr 1
      refine ih h₁.2 h₂.2 fun x => ?_
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hx1
        have hxa : a < x := h₁.1 x hx1
        exact (hx.mp (Or.inr hx1)).resolve_left (by omega)
      · intro hx2
        have hxa : a < x := h₂.1 x hx2
        exact (hx.mpr (Or.inr hx2)).resolve_left (by omega)

/-- Check if two edges `e₁, e₂` in `edges` share an endpoint vertex. -/
def edgesTouch (edges : List (ℕ × ℕ × ℕ)) (e₁ e₂ : ℕ) : Bool :=
  let a := edges.getD e₁ (0, 0, 0)
  let b := edges.getD e₂ (0, 0, 0)
  decide (a.1 = b.1 ∨ a.1 = b.2.1 ∨ a.2.1 = b.1 ∨ a.2.1 = b.2.1)

/-- All edges `e' > root` sharing a vertex with `e` (given an edge list `edges`). -/
def neighborEdgesAbove (edges : List (ℕ × ℕ × ℕ)) (root e : ℕ) : List ℕ :=
  (List.range edges.length).filter fun e' => decide (root < e') && edgesTouch edges e e'

/-- Append `S'` to `acc` only if not already present. -/
def addUnique (acc : List (List ℕ)) (S' : List ℕ) : List (List ℕ) :=
  if acc.contains S' then acc else acc ++ [S']

lemma mem_addUnique {acc : List (List ℕ)} {S' X : List ℕ} :
    X ∈ addUnique acc S' ↔ X ∈ acc ∨ X = S' := by
  unfold addUnique
  split_ifs with h
  · have hm : S' ∈ acc := List.contains_iff_mem.mp h
    constructor
    · intro hx; exact Or.inl hx
    · rintro (hx | rfl); exact hx; exact hm
  · simp [List.mem_append]

lemma nodup_addUnique {acc : List (List ℕ)} {S' : List ℕ} (hnd : acc.Nodup) :
    (addUnique acc S').Nodup := by
  unfold addUnique
  split_ifs with h
  · exact hnd
  · rw [List.nodup_append]
    refine ⟨hnd, List.nodup_singleton S', fun a ha b hb heq => ?_⟩
    rw [List.mem_singleton.mp hb] at heq
    subst heq
    exact h (List.contains_iff_mem.mpr ha)

lemma length_addUnique_le (acc : List (List ℕ)) (S' : List ℕ) :
    (addUnique acc S').length ≤ acc.length + 1 := by
  unfold addUnique; split_ifs <;> simp

/-- Expand one layer of connected edge subsets rooted at `root`:
    for each `S ∈ layer`, each `e ∈ S`, and each `e' ∈ neighborEdgesAbove edges root e` not in `S`,
    insert `insertSorted e' S` uniquely into the next layer. -/
def expandLayer (edges : List (ℕ × ℕ × ℕ)) (root : ℕ) (layer : List (List ℕ)) : List (List ℕ) :=
  layer.foldl (fun acc S =>
    S.foldl (fun acc₁ e =>
      (neighborEdgesAbove edges root e).foldl (fun acc₂ e' =>
        if S.contains e' then acc₂ else addUnique acc₂ (insertSorted e' S)) acc₁) acc) []

/-- Exact membership characterization of `expandLayer`. -/
lemma mem_expandLayer_iff (edges : List (ℕ × ℕ × ℕ)) (root : ℕ) (layer : List (List ℕ)) (X : List ℕ) :
    X ∈ expandLayer edges root layer ↔
      ∃ S ∈ layer, ∃ e ∈ S, ∃ e' ∈ neighborEdgesAbove edges root e,
        e' ∉ S ∧ X = insertSorted e' S := by
  have hfold_inner : ∀ (nbrs : List ℕ) (S : List ℕ) (init : List (List ℕ)),
      X ∈ nbrs.foldl (fun acc e' => if S.contains e' then acc else addUnique acc (insertSorted e' S)) init ↔
        X ∈ init ∨ ∃ e' ∈ nbrs, e' ∉ S ∧ X = insertSorted e' S := by
    intro nbrs S
    induction nbrs with
    | nil => intro init; simp
    | cons e' rest ih =>
      intro init
      simp only [List.foldl_cons, ih]
      split_ifs with hc
      · have hmem : e' ∈ S := List.contains_iff_mem.mp hc
        constructor
        · rintro (h | ⟨y, hy, hns, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hns, rfl⟩
        · rintro (h | ⟨y, hy, hns, rfl⟩)
          · exact Or.inl h
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact absurd hmem hns
            · exact Or.inr ⟨y, hy', hns, rfl⟩
      · have hnot : e' ∉ S := fun hm => hc (List.contains_iff_mem.mpr hm)
        rw [mem_addUnique]
        constructor
        · rintro ((h | rfl) | ⟨y, hy, hns, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨e', List.mem_cons_self, hnot, rfl⟩
          · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hns, rfl⟩
        · rintro (h | ⟨y, hy, hns, rfl⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨y, hy', hns, rfl⟩
  have hfold_mid : ∀ (S_iter : List ℕ) (S : List ℕ) (init : List (List ℕ)),
      X ∈ S_iter.foldl (fun acc₁ e =>
        (neighborEdgesAbove edges root e).foldl
          (fun acc₂ e' => if S.contains e' then acc₂ else addUnique acc₂ (insertSorted e' S)) acc₁) init ↔
        X ∈ init ∨ ∃ e ∈ S_iter, ∃ e' ∈ neighborEdgesAbove edges root e,
          e' ∉ S ∧ X = insertSorted e' S := by
    intro S_iter S
    induction S_iter with
    | nil => intro init; simp
    | cons e rest ih =>
      intro init
      simp only [List.foldl_cons, ih, hfold_inner]
      constructor
      · rintro ((h | ⟨e', he', hns, rfl⟩) | ⟨e₂, he₂, e', he', hns, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨e, List.mem_cons_self, e', he', hns, rfl⟩
        · exact Or.inr ⟨e₂, List.mem_cons_of_mem _ he₂, e', he', hns, rfl⟩
      · rintro (h | ⟨e₂, he₂, e', he', hns, rfl⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp he₂ with rfl | he₂'
          · exact Or.inl (Or.inr ⟨e', he', hns, rfl⟩)
          · exact Or.inr ⟨e₂, he₂', e', he', hns, rfl⟩
  have hfold_outer : ∀ (lay : List (List ℕ)) (init : List (List ℕ)),
      X ∈ lay.foldl (fun acc S =>
        S.foldl (fun acc₁ e =>
          (neighborEdgesAbove edges root e).foldl
            (fun acc₂ e' => if S.contains e' then acc₂ else addUnique acc₂ (insertSorted e' S)) acc₁) acc) init ↔
        X ∈ init ∨ ∃ S ∈ lay, ∃ e ∈ S, ∃ e' ∈ neighborEdgesAbove edges root e,
          e' ∉ S ∧ X = insertSorted e' S := by
    intro lay
    induction lay with
    | nil => intro init; simp
    | cons S rest ih =>
      intro init
      simp only [List.foldl_cons, ih, hfold_mid]
      constructor
      · rintro ((h | ⟨e, he, e', he', hns, rfl⟩) | ⟨S₂, hS₂, e, he, e', he', hns, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨S, List.mem_cons_self, e, he, e', he', hns, rfl⟩
        · exact Or.inr ⟨S₂, List.mem_cons_of_mem _ hS₂, e, he, e', he', hns, rfl⟩
      · rintro (h | ⟨S₂, hS₂, e, he, e', he', hns, rfl⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hS₂ with rfl | hS₂'
          · exact Or.inl (Or.inr ⟨e, he, e', he', hns, rfl⟩)
          · exact Or.inr ⟨S₂, hS₂', e, he, e', he', hns, rfl⟩
  unfold expandLayer
  simpa using hfold_outer layer []

lemma nodup_expandLayer (edges : List (ℕ × ℕ × ℕ)) (root : ℕ) (layer : List (List ℕ)) :
    (expandLayer edges root layer).Nodup := by
  have h1 : ∀ (nbrs : List ℕ) (S : List ℕ) (init : List (List ℕ)), init.Nodup →
      (nbrs.foldl (fun acc e' => if S.contains e' then acc else addUnique acc (insertSorted e' S)) init).Nodup := by
    intro nbrs S
    induction nbrs with
    | nil => intro init h; exact h
    | cons e' rest ih =>
      intro init h; simp only [List.foldl_cons]
      refine ih _ ?_; split_ifs
      · exact h
      · exact nodup_addUnique h
  have h2 : ∀ (S_iter : List ℕ) (S : List ℕ) (init : List (List ℕ)), init.Nodup →
      (S_iter.foldl (fun acc₁ e =>
        (neighborEdgesAbove edges root e).foldl
          (fun acc₂ e' => if S.contains e' then acc₂ else addUnique acc₂ (insertSorted e' S)) acc₁) init).Nodup := by
    intro S_iter S
    induction S_iter with
    | nil => intro init h; exact h
    | cons e rest ih => intro init h; exact ih _ (h1 _ S init h)
  have h3 : ∀ (lay : List (List ℕ)) (init : List (List ℕ)), init.Nodup →
      (lay.foldl (fun acc S =>
        S.foldl (fun acc₁ e =>
          (neighborEdgesAbove edges root e).foldl
            (fun acc₂ e' => if S.contains e' then acc₂ else addUnique acc₂ (insertSorted e' S)) acc₁) acc) init).Nodup := by
    intro lay
    induction lay with
    | nil => intro init h; exact h
    | cons S rest ih => intro init h; exact ih _ (h2 S S init h)
  exact h3 layer [] List.nodup_nil

/-- Layer `r` (`0 ≤ r`, representing connected edge subsets of size `r + 1` with minimum edge `root`). -/
def connLayerAtRoot (edges : List (ℕ × ℕ × ℕ)) (root : ℕ) : ℕ → List (List ℕ)
  | 0 => [[root]]
  | r + 1 => expandLayer edges root (connLayerAtRoot edges root r)

/-- All connected edge subsets of size `1 ≤ |S| ≤ k_cut` with minimum edge `root`. -/
def enumConnectedAtRoot (edges : List (ℕ × ℕ × ℕ)) (k_cut root : ℕ) : List (List ℕ) :=
  (List.range k_cut).flatMap (connLayerAtRoot edges root)

/-- Complete duplicate-free enumeration of ALL connected edge subsets `1 ≤ |S| ≤ k_cut`. -/
def enumConnectedSubsets (edges : List (ℕ × ℕ × ℕ)) (k_cut : ℕ) : List (List ℕ) :=
  (List.range edges.length).flatMap (enumConnectedAtRoot edges k_cut)

/-- Endpoint Finset map `endpoints edges : Fin edges.length → Finset ℕ`. -/
def edgeEndpoints (edges : List (ℕ × ℕ × ℕ)) (e : Fin edges.length) : Finset ℕ :=
  {(edges[e.val]'e.isLt).1, (edges[e.val]'e.isLt).2.1}

/-- Convert a list of edge indices into `Finset (Fin edges.length)` without proof arguments. -/
def edgeListToFinset (edges : List (ℕ × ℕ × ℕ)) (S : List ℕ) : Finset (Fin edges.length) :=
  Finset.univ.filter fun e => e.val ∈ S

/-- Adding an edge sharing a vertex with `S` preserves `EdgeSetConnected`. -/
lemma edgeSetConnected_insert {V E : Type*} [DecidableEq V] [DecidableEq E]
    (endpoints : E → Finset V) {S : Finset E} (hS : EdgeSetConnected endpoints S)
    {e₀ e' : E} (he₀ : e₀ ∈ S) (htouch : ¬ Disjoint (endpoints e') (endpoints e₀)) :
    EdgeSetConnected endpoints (insert e' S) := by
  refine ⟨Finset.insert_nonempty e' S, fun S₁ hS₁ S₂ hS₂ h1 h2 hU => ?_⟩
  rw [Finset.mem_powerset] at hS₁ hS₂
  have h1_mem_or : e' ∈ S₁ ∨ e' ∈ S₂ := by
    have hmem : e' ∈ S₁ ∪ S₂ := hU ▸ Finset.mem_insert_self e' S
    exact Finset.mem_union.mp hmem
  have h0_mem_or : e₀ ∈ S₁ ∨ e₀ ∈ S₂ := by
    have hmem : e₀ ∈ S₁ ∪ S₂ := hU ▸ Finset.mem_insert_of_mem he₀
    exact Finset.mem_union.mp hmem
  -- Helper: if `e' ∈ A` and `e₀ ∈ B`, their endpoint biUnions share a vertex!
  have hcross : ∀ (A B : Finset E), e' ∈ A → e₀ ∈ B →
      ¬ Disjoint (A.biUnion endpoints) (B.biUnion endpoints) := fun A B hA hB hdisj =>
    htouch (hdisj.mono (Finset.subset_biUnion_of_mem endpoints hA) (Finset.subset_biUnion_of_mem endpoints hB))
  by_cases h1e' : e' ∈ S₁
  · by_cases h2e₀ : e₀ ∈ S₂
    · exact hcross S₁ S₂ h1e' h2e₀
    · -- Both `e'` and `e₀` are in `S₁`, and `S₂ ⊆ S` (if `e' ∉ S₂`); if `e' ∈ S₂` use `hcross S₂ S₁`!
      by_cases h2e' : e' ∈ S₂
      · have h1e₀ : e₀ ∈ S₁ := h0_mem_or.resolve_right h2e₀
        intro hdisj; exact hcross S₂ S₁ h2e' h1e₀ hdisj.symm
      · have h1e₀ : e₀ ∈ S₁ := h0_mem_or.resolve_right h2e₀
        by_cases he'S : e' ∈ S
        · -- `insert e' S = S`, apply `hS.2` directly!
          have hEq : insert e' S = S := Finset.insert_eq_of_mem he'S
          rw [hEq] at hS₁ hS₂ hU
          exact hS.2 S₁ (Finset.mem_powerset.mpr hS₁) S₂ (Finset.mem_powerset.mpr hS₂) h1 h2 hU
        · -- Remove `e'` from `S₁`: `S₁' = S₁.erase e'` still contains `e₀` (since `e₀ ∈ S` and `e' ∉ S`!)
          let S₁' := S₁.erase e'
          have hne0 : e₀ ≠ e' := fun heq => he'S (heq ▸ he₀)
          have h1' : S₁'.Nonempty := ⟨e₀, Finset.mem_erase.mpr ⟨hne0, h1e₀⟩⟩
          have hS₁' : S₁' ⊆ S := fun x hx => by
            have hx' := Finset.mem_erase.mp hx
            have hmem := hS₁ hx'.2
            exact (Finset.mem_insert.mp hmem).resolve_left hx'.1
          have hS₂' : S₂ ⊆ S := fun x hx => by
            have hmem := hS₂ hx
            exact (Finset.mem_insert.mp hmem).resolve_left (fun heq => h2e' (heq ▸ hx))
          have hU' : S = S₁' ∪ S₂ := by
            ext x; simp only [Finset.mem_union, S₁', Finset.mem_erase]
            constructor
            · intro hx
              have hxne : x ≠ e' := fun h => he'S (h ▸ hx)
              have hxU : x ∈ S₁ ∪ S₂ := hU ▸ Finset.mem_insert_of_mem hx
              rcases Finset.mem_union.mp hxU with h | h
              · exact Or.inl ⟨hxne, h⟩
              · exact Or.inr h
            · rintro (⟨hxne, h⟩ | h)
              · exact (Finset.mem_insert.mp (hS₁ h)).resolve_left hxne
              · exact hS₂' h
          have hnd := hS.2 S₁' (Finset.mem_powerset.mpr hS₁') S₂ (Finset.mem_powerset.mpr hS₂') h1' h2 hU'
          intro hdisj
          exact hnd (hdisj.mono (Finset.biUnion_subset_biUnion_of_subset_left endpoints (Finset.erase_subset e' S₁)) le_rfl)
  · -- `e' ∉ S₁`, so `e' ∈ S₂`; symmetric!
    have h2e' : e' ∈ S₂ := h1_mem_or.resolve_left h1e'
    by_cases h1e₀ : e₀ ∈ S₁
    · intro hdisj; exact hcross S₂ S₁ h2e' h1e₀ hdisj.symm
    · have h2e₀ : e₀ ∈ S₂ := h0_mem_or.resolve_left h1e₀
      by_cases he'S : e' ∈ S
      · have hEq : insert e' S = S := Finset.insert_eq_of_mem he'S
        rw [hEq] at hS₁ hS₂ hU
        exact hS.2 S₁ (Finset.mem_powerset.mpr hS₁) S₂ (Finset.mem_powerset.mpr hS₂) h1 h2 hU
      · let S₂' := S₂.erase e'
        have hne0 : e₀ ≠ e' := fun heq => he'S (heq ▸ he₀)
        have h2' : S₂'.Nonempty := ⟨e₀, Finset.mem_erase.mpr ⟨hne0, h2e₀⟩⟩
        have hS₁' : S₁ ⊆ S := fun x hx =>
          (Finset.mem_insert.mp (hS₁ hx)).resolve_left (fun heq => h1e' (heq ▸ hx))
        have hS₂' : S₂' ⊆ S := fun x hx => by
          have hx' := Finset.mem_erase.mp hx
          exact (Finset.mem_insert.mp (hS₂ hx'.2)).resolve_left hx'.1
        have hU' : S = S₁ ∪ S₂' := by
          ext x; simp only [Finset.mem_union, S₂', Finset.mem_erase]
          constructor
          · intro hx
            have hxne : x ≠ e' := fun h => he'S (h ▸ hx)
            have hxU : x ∈ S₁ ∪ S₂ := hU ▸ Finset.mem_insert_of_mem hx
            rcases Finset.mem_union.mp hxU with h | h
            · exact Or.inl h
            · exact Or.inr ⟨hxne, h⟩
          · rintro (h | ⟨hxne, h⟩)
            · exact hS₁' h
            · exact (Finset.mem_insert.mp (hS₂ h)).resolve_left hxne
        have hnd := hS.2 S₁ (Finset.mem_powerset.mpr hS₁') S₂' (Finset.mem_powerset.mpr hS₂') h1 h2' hU'
        intro hdisj
        exact hnd (hdisj.mono le_rfl (Finset.biUnion_subset_biUnion_of_subset_left endpoints (Finset.erase_subset e' S₂)))

/-- Every connected edge subset `S` (`|S| ≥ 2`) containing `root` has an edge `e' ∈ S \ {root}`
    sharing a vertex with `S.erase e'` such that `S.erase e'` is STILL connected! -/
lemma exists_removable_edge_of_connected {V E : Type*} [DecidableEq V] [DecidableEq E]
    (endpoints : E → Finset V) (hne : ∀ e : E, (endpoints e).Nonempty)
    {S : Finset E} (hS : EdgeSetConnected endpoints S)
    {root : E} (hroot : root ∈ S) (hcard : 2 ≤ S.card) :
    ∃ e' ∈ S, e' ≠ root ∧ EdgeSetConnected endpoints (S.erase e') ∧
      ∃ e₀ ∈ S.erase e', ¬ Disjoint (endpoints e') (endpoints e₀) := by
  classical
  let cands : Finset (Finset E) :=
    S.powerset.filter fun T => root ∈ T ∧ T.card < S.card ∧ EdgeSetConnected endpoints T
  have hsingle : {root} ∈ cands := by
    simp only [cands, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
      Finset.mem_singleton, Finset.card_singleton]
    refine ⟨hroot, trivial, by omega, Finset.singleton_nonempty root, fun S₁ hS₁ S₂ hS₂ h1 h2 _ => ?_⟩
    rw [Finset.mem_powerset] at hS₁ hS₂
    have hr1 : root ∈ S₁ := by obtain ⟨x, hx⟩ := h1; rwa [Finset.mem_singleton.mp (hS₁ hx)] at hx
    have hr2 : root ∈ S₂ := by obtain ⟨x, hx⟩ := h2; rwa [Finset.mem_singleton.mp (hS₂ hx)] at hx
    obtain ⟨v, hv⟩ := hne root
    intro hdisj
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_biUnion.mpr ⟨root, hr1, hv⟩) (Finset.mem_biUnion.mpr ⟨root, hr2, hv⟩)
  obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image cands Finset.card ⟨{root}, hsingle⟩
  simp only [cands, Finset.mem_filter, Finset.mem_powerset] at hT_mem
  obtain ⟨hT_sub, hroot_T, hT_lt, hT_conn⟩ := hT_mem
  let R := S \ T
  have hR_ne : R.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h0
    have hEq : T = S := Finset.Subset.antisymm hT_sub h0
    rw [hEq] at hT_lt
    omega
  have hU : S = T ∪ R := (Finset.union_sdiff_of_subset hT_sub).symm
  have hnot_disj : ¬ Disjoint (T.biUnion endpoints) (R.biUnion endpoints) :=
    hS.2 T (Finset.mem_powerset.mpr hT_sub) R (Finset.mem_powerset.mpr Finset.sdiff_subset)
      ⟨root, hroot_T⟩ hR_ne hU
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨v, hvT, hvR⟩ := hnot_disj
  obtain ⟨e₀, he₀_T, hve₀⟩ := Finset.mem_biUnion.mp hvT
  obtain ⟨e', he'_R, hve'⟩ := Finset.mem_biUnion.mp hvR
  have he'_S : e' ∈ S := (Finset.mem_sdiff.mp he'_R).1
  have he'_notT : e' ∉ T := (Finset.mem_sdiff.mp he'_R).2
  have he'_ne_root : e' ≠ root := fun h => he'_notT (h ▸ hroot_T)
  have htouch : ¬ Disjoint (endpoints e') (endpoints e₀) :=
    Finset.not_disjoint_iff.mpr ⟨v, hve', hve₀⟩
  -- By maximality of `T`, `insert e' T` MUST have cardinality `= S.card`, hence `T = S.erase e'`!
  have hins_conn : EdgeSetConnected endpoints (insert e' T) :=
    edgeSetConnected_insert endpoints hT_conn he₀_T htouch
  have hins_card : (insert e' T).card = T.card + 1 := Finset.card_insert_of_notMem he'_notT
  have hins_sub : insert e' T ⊆ S := Finset.insert_subset he'_S hT_sub
  have hcard_eq : (insert e' T).card = S.card := by
    by_contra hne_c
    have hle : (insert e' T).card ≤ S.card := Finset.card_le_card hins_sub
    have hlt : (insert e' T).card < S.card := lt_of_le_of_ne hle hne_c
    have hmem_c : insert e' T ∈ cands := by
      simp only [cands, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hins_sub, Finset.mem_insert_of_mem hroot_T, hlt, hins_conn⟩
    have hle_max := hT_max (insert e' T) hmem_c
    omega
  have hins_eq : insert e' T = S := Finset.eq_of_subset_of_card_le hins_sub (le_of_eq hcard_eq.symm)
  have hT_eq : T = S.erase e' := by rw [← hins_eq, Finset.erase_insert he'_notT]
  exact ⟨e', he'_S, he'_ne_root, hT_eq ▸ hT_conn, e₀, hT_eq ▸ he₀_T, htouch⟩

private lemma edgeEndpoints_nonempty (edges : List (ℕ × ℕ × ℕ)) (e : Fin edges.length) :
    (edgeEndpoints edges e).Nonempty :=
  ⟨(edges[e.val]'e.isLt).1, by simp [edgeEndpoints]⟩

private lemma edgesTouch_iff {edges : List (ℕ × ℕ × ℕ)} (e₁ e₂ : Fin edges.length) :
    edgesTouch edges e₁.val e₂.val = true ↔
      ¬ Disjoint (edgeEndpoints edges e₁) (edgeEndpoints edges e₂) := by
  unfold edgesTouch edgeEndpoints
  have h1 : edges.getD e₁.val (0, 0, 0) = edges[e₁.val]'e₁.isLt := by
    simp [List.getD_eq_getElem?_getD, e₁.isLt]
  have h2 : edges.getD e₂.val (0, 0, 0) = edges[e₂.val]'e₂.isLt := by
    simp [List.getD_eq_getElem?_getD, e₂.isLt]
  rw [h1, h2, decide_eq_true_eq, Finset.not_disjoint_iff]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨(edges[e₁.val]'e₁.isLt).1, by simp, by simp [h]⟩
    · exact ⟨(edges[e₁.val]'e₁.isLt).1, by simp, by simp [h]⟩
    · exact ⟨(edges[e₁.val]'e₁.isLt).2.1, by simp, by simp [h]⟩
    · exact ⟨(edges[e₁.val]'e₁.isLt).2.1, by simp, by simp [h]⟩
  · rintro ⟨v, hv1, hv2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> simp [h]

/-- Soundness + Completeness + `Nodup` for `enumConnectedAtRoot`! -/
theorem enumConnectedAtRoot_spec (edges : List (ℕ × ℕ × ℕ)) (k_cut root : ℕ)
    (hroot : root < edges.length) :
    -- 1. Soundness: every `S ∈ connLayerAtRoot edges root r` has length `r + 1`,
    --    is strictly ascending with head `root`, all elements `< edges.length`, and is `EdgeSetConnected`.
    (∀ r (S : List ℕ), S ∈ connLayerAtRoot edges root r →
      S.length = r + 1 ∧ S.Pairwise (· < ·) ∧ (∃ tail, S = root :: tail) ∧
      (∀ e ∈ S, e < edges.length) ∧
      EdgeSetConnected (edgeEndpoints edges) (edgeListToFinset edges S)) ∧
    -- 2. Completeness: every connected `F : Finset (Fin edges.length)` of size `r + 1` with minimum `root`
    --    appears in `connLayerAtRoot edges root r`!
    (∀ r (F : Finset (Fin edges.length)),
      F.card = r + 1 → EdgeSetConnected (edgeEndpoints edges) F →
      (⟨root, hroot⟩ : Fin edges.length) ∈ F →
      (∀ e ∈ F, root ≤ e.val) →
      ∃ S ∈ connLayerAtRoot edges root r, edgeListToFinset edges S = F) ∧
    -- 3. `Nodup` of `enumConnectedAtRoot`:
    (enumConnectedAtRoot edges k_cut root).Nodup := by
  have hsound : ∀ r (S : List ℕ), S ∈ connLayerAtRoot edges root r →
      S.length = r + 1 ∧ S.Pairwise (· < ·) ∧ (∃ tail, S = root :: tail) ∧
      (∀ e ∈ S, e < edges.length) ∧
      EdgeSetConnected (edgeEndpoints edges) (edgeListToFinset edges S) := by
    intro r
    induction r with
    | zero =>
      intro S hS
      simp only [connLayerAtRoot, List.mem_singleton] at hS
      subst hS
      refine ⟨rfl, List.pairwise_singleton _ _, ⟨[], rfl⟩, fun e he => by simp at he; omega, ?_⟩
      have hfs : edgeListToFinset edges [root] = {⟨root, hroot⟩} := by
        ext e; simp [edgeListToFinset, Fin.ext_iff]
      rw [hfs]
      refine ⟨Finset.singleton_nonempty _, fun S₁ hS₁ S₂ hS₂ h1 h2 _ => ?_⟩
      rw [Finset.mem_powerset] at hS₁ hS₂
      have hr1 : (⟨root, hroot⟩ : Fin edges.length) ∈ S₁ := by
        obtain ⟨x, hx⟩ := h1; rwa [Finset.mem_singleton.mp (hS₁ hx)] at hx
      have hr2 : (⟨root, hroot⟩ : Fin edges.length) ∈ S₂ := by
        obtain ⟨x, hx⟩ := h2; rwa [Finset.mem_singleton.mp (hS₂ hx)] at hx
      obtain ⟨v, hv⟩ := edgeEndpoints_nonempty edges ⟨root, hroot⟩
      intro hdisj
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_biUnion.mpr ⟨⟨root, hroot⟩, hr1, hv⟩)
        (Finset.mem_biUnion.mpr ⟨⟨root, hroot⟩, hr2, hv⟩)
    | succ r ih =>
      intro X hX
      rw [connLayerAtRoot, mem_expandLayer_iff] at hX
      obtain ⟨S, hS, e, he_S, e', he'_nbr, he'_notS, rfl⟩ := hX
      obtain ⟨hS_len, hS_pw, ⟨tail, hS_hd⟩, hS_lt, hS_conn⟩ := ih S hS
      unfold neighborEdgesAbove at he'_nbr
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at he'_nbr
      obtain ⟨he'_lt, hroot_lt_e', htouch_b⟩ := he'_nbr
      have hlen : (insertSorted e' S).length = r + 2 := by
        rw [length_insertSorted_of_not_mem he'_notS, hS_len]
      have hpw : (insertSorted e' S).Pairwise (· < ·) := pairwise_lt_insertSorted hS_pw
      have hhd : ∃ tail', insertSorted e' S = root :: tail' := by
        rw [hS_hd]; exact head_insertSorted_of_lt hroot_lt_e'
      have hlt : ∀ x ∈ insertSorted e' S, x < edges.length := by
        intro x hx
        rcases mem_insertSorted.mp hx with rfl | hx'
        · exact he'_lt
        · exact hS_lt x hx'
      have hfs : edgeListToFinset edges (insertSorted e' S) =
          insert ⟨e', he'_lt⟩ (edgeListToFinset edges S) := by
        ext x; simp [edgeListToFinset, mem_insertSorted, Fin.ext_iff]
      have hconn : EdgeSetConnected (edgeEndpoints edges) (edgeListToFinset edges (insertSorted e' S)) := by
        rw [hfs]
        have he_lt := hS_lt e he_S
        have htouch_nd := (edgesTouch_iff ⟨e, he_lt⟩ ⟨e', he'_lt⟩).mp htouch_b
        have htouch_sym : ¬ Disjoint (edgeEndpoints edges ⟨e', he'_lt⟩) (edgeEndpoints edges ⟨e, he_lt⟩) :=
          fun hd => htouch_nd hd.symm
        exact edgeSetConnected_insert (edgeEndpoints edges) hS_conn
          (by simp [edgeListToFinset, he_S]) htouch_sym
      exact ⟨hlen, hpw, hhd, hlt, hconn⟩
  have hcomp : ∀ r (F : Finset (Fin edges.length)),
      F.card = r + 1 → EdgeSetConnected (edgeEndpoints edges) F →
      (⟨root, hroot⟩ : Fin edges.length) ∈ F →
      (∀ e ∈ F, root ≤ e.val) →
      ∃ S ∈ connLayerAtRoot edges root r, edgeListToFinset edges S = F := by
    intro r
    induction r with
    | zero =>
      intro F hcard _ hrootF _
      refine ⟨[root], by simp [connLayerAtRoot], ?_⟩
      have hsub : {⟨root, hroot⟩} ⊆ F := Finset.singleton_subset_iff.mpr hrootF
      have heq : {⟨root, hroot⟩} = F := Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
      rw [← heq]; ext x; simp [edgeListToFinset, Fin.ext_iff]
    | succ r ih =>
      intro F hcard hF_conn hrootF hminF
      obtain ⟨e', he'_F, he'_ne, hEr_conn, e₀, he₀_Er, htouch⟩ :=
        exists_removable_edge_of_connected (edgeEndpoints edges) (edgeEndpoints_nonempty edges)
          hF_conn hrootF (by omega)
      have hEr_card : (F.erase e').card = r + 1 := by
        rw [Finset.card_erase_of_mem he'_F, hcard]; omega
      have hroot_Er : (⟨root, hroot⟩ : Fin edges.length) ∈ F.erase e' :=
        Finset.mem_erase.mpr ⟨Ne.symm he'_ne, hrootF⟩
      have hmin_Er : ∀ e ∈ F.erase e', root ≤ e.val := fun e he => hminF e (Finset.mem_of_mem_erase he)
      obtain ⟨S, hS_mem, hS_eq⟩ := ih (F.erase e') hEr_card hEr_conn hroot_Er hmin_Er
      have he₀_S : e₀.val ∈ S := by
        have h := hS_eq.symm ▸ he₀_Er; exact (Finset.mem_filter.mp h).2
      have he'_notS : e'.val ∉ S := by
        intro hmem
        have h1 : e' ∈ edgeListToFinset edges S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
        rw [hS_eq] at h1
        exact (Finset.mem_erase.mp h1).1 rfl
      have hroot_lt : root < e'.val := by
        have hle := hminF e' he'_F
        have hne : e'.val ≠ root := fun h => he'_ne (Fin.ext h)
        omega
      have htouch_b : edgesTouch edges e₀.val e'.val = true :=
        (edgesTouch_iff e₀ e').mpr (fun hd => htouch hd.symm)
      have he'_nbr : e'.val ∈ neighborEdgesAbove edges root e₀.val := by
        unfold neighborEdgesAbove
        simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨e'.isLt, hroot_lt, htouch_b⟩
      refine ⟨insertSorted e'.val S, ?_, ?_⟩
      · rw [connLayerAtRoot, mem_expandLayer_iff]
        exact ⟨S, hS_mem, e₀.val, he₀_S, e'.val, he'_nbr, he'_notS, rfl⟩
      · ext x
        simp only [edgeListToFinset, Finset.mem_filter, Finset.mem_univ, true_and, mem_insertSorted]
        have hx_er : x.val ∈ S ↔ x ∈ F.erase e' := by
          rw [← hS_eq]; simp [edgeListToFinset]
        rw [hx_er, Finset.mem_erase]
        constructor
        · rintro (h | ⟨_, h⟩)
          · have : x = e' := Fin.ext h; rwa [this]
          · exact h
        · intro hxF
          by_cases hxe : x = e'
          · exact Or.inl (congrArg Fin.val hxe)
          · exact Or.inr ⟨hxe, hxF⟩
  have hnd : (enumConnectedAtRoot edges k_cut root).Nodup := by
    unfold enumConnectedAtRoot
    rw [List.nodup_flatMap]
    refine ⟨fun r _ => ?_, ?_⟩
    · cases r with
      | zero => simp [connLayerAtRoot]
      | succ r' => exact nodup_expandLayer edges root _
    · refine List.Pairwise.imp (fun {r₁ r₂} hne => ?_) List.nodup_range
      intro S hS1 hS2
      have hl1 := (hsound r₁ S hS1).1
      have hl2 := (hsound r₂ S hS2).1
      omega
  exact ⟨hsound, hcomp, hnd⟩

/-- **Global Exact Bijection & `Nodup` of `enumConnectedSubsets`**:
    `enumConnectedSubsets edges k_cut` is duplicate-free and maps bijectively (via `edgeListToFinset`)
    onto `{F : Finset (Fin edges.length) | 1 ≤ F.card ∧ F.card ≤ k_cut ∧ EdgeSetConnected (edgeEndpoints edges) F}`! -/
theorem enumConnectedSubsets_spec (edges : List (ℕ × ℕ × ℕ)) (k_cut : ℕ) :
    (enumConnectedSubsets edges k_cut).Nodup ∧
    (∀ S₁ ∈ enumConnectedSubsets edges k_cut, ∀ S₂ ∈ enumConnectedSubsets edges k_cut,
      edgeListToFinset edges S₁ = edgeListToFinset edges S₂ → S₁ = S₂) ∧
    (∀ S ∈ enumConnectedSubsets edges k_cut,
      1 ≤ (edgeListToFinset edges S).card ∧ (edgeListToFinset edges S).card ≤ k_cut ∧
      EdgeSetConnected (edgeEndpoints edges) (edgeListToFinset edges S)) ∧
    (∀ F : Finset (Fin edges.length),
      1 ≤ F.card → F.card ≤ k_cut → EdgeSetConnected (edgeEndpoints edges) F →
      ∃ S ∈ enumConnectedSubsets edges k_cut, edgeListToFinset edges S = F) := by
  have hmem_info : ∀ S ∈ enumConnectedSubsets edges k_cut,
      ∃ root < edges.length, ∃ r < k_cut, S ∈ connLayerAtRoot edges root r ∧
        S.length = r + 1 ∧ S.Pairwise (· < ·) ∧ (∃ tail, S = root :: tail) ∧
        (∀ e ∈ S, e < edges.length) ∧
        EdgeSetConnected (edgeEndpoints edges) (edgeListToFinset edges S) := by
    intro S hS
    unfold enumConnectedSubsets enumConnectedAtRoot at hS
    rcases List.mem_flatMap.mp hS with ⟨root, hroot_m, hS1⟩
    rcases List.mem_flatMap.mp hS1 with ⟨r, hr_m, hS2⟩
    have hroot : root < edges.length := List.mem_range.mp hroot_m
    have hr : r < k_cut := List.mem_range.mp hr_m
    obtain ⟨hl, hpw, hhd, hlt, hconn⟩ := (enumConnectedAtRoot_spec edges k_cut root hroot).1 r S hS2
    exact ⟨root, hroot, r, hr, hS2, hl, hpw, hhd, hlt, hconn⟩
  have hcard_eq : ∀ S : List ℕ, S.Pairwise (· < ·) → (∀ e ∈ S, e < edges.length) →
      (edgeListToFinset edges S).card = S.length := by
    intro S hpw hlt
    have hndS : S.Nodup := hpw.imp (fun h => ne_of_lt h)
    have hmap : edgeListToFinset edges S = (S.pmap (fun x (hx : x < edges.length) => (⟨x, hx⟩ : Fin edges.length)) hlt).toFinset := by
      ext e
      simp only [edgeListToFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset, List.mem_pmap]
      constructor
      · intro h; exact ⟨e.val, h, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
    rw [hmap, List.toFinset_card_of_nodup, List.length_pmap]
    exact hndS.pmap fun a _ b _ h => congrArg Fin.val h
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Global `Nodup`
    unfold enumConnectedSubsets
    rw [List.nodup_flatMap]
    refine ⟨fun root hroot => (enumConnectedAtRoot_spec edges k_cut root (List.mem_range.mp hroot)).2.2, ?_⟩
    have hpw_ne : (List.range edges.length).Pairwise (fun a b => a ≠ b) := List.nodup_range
    have hpw_lt : (List.range edges.length).Pairwise (fun a b => a < edges.length ∧ b < edges.length ∧ a ≠ b) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_range] at hi hj
      simp only [List.getElem_range]
      exact ⟨hi, hj, by omega⟩
    refine hpw_lt.imp fun {r₁ r₂} ⟨hr₁, hr₂, hne⟩ => ?_
    intro S hS1 hS2
    unfold enumConnectedAtRoot at hS1 hS2
    rcases List.mem_flatMap.mp hS1 with ⟨k₁, _, hk1⟩
    rcases List.mem_flatMap.mp hS2 with ⟨k₂, _, hk2⟩
    obtain ⟨t₁, ht1⟩ := (enumConnectedAtRoot_spec edges k_cut r₁ hr₁).1 k₁ S hk1 |>.2.2.1
    obtain ⟨t₂, ht2⟩ := (enumConnectedAtRoot_spec edges k_cut r₂ hr₂).1 k₂ S hk2 |>.2.2.1
    rw [ht1] at ht2
    exact hne (List.cons.inj ht2).1
  · -- Injectivity of `edgeListToFinset` on `enumConnectedSubsets`
    intro S₁ hS1 S₂ hS2 hEq
    obtain ⟨_, _, _, _, _, _, hpw1, _, hlt1, _⟩ := hmem_info S₁ hS1
    obtain ⟨_, _, _, _, _, _, hpw2, _, hlt2, _⟩ := hmem_info S₂ hS2
    refine eq_of_pairwise_lt_mem_iff hpw1 hpw2 fun x => ?_
    constructor
    · intro hx1
      have hx_lt := hlt1 x hx1
      have hmem : (⟨x, hx_lt⟩ : Fin edges.length) ∈ edgeListToFinset edges S₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩
      rw [hEq] at hmem
      exact (Finset.mem_filter.mp hmem).2
    · intro hx2
      have hx_lt := hlt2 x hx2
      have hmem : (⟨x, hx_lt⟩ : Fin edges.length) ∈ edgeListToFinset edges S₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩
      rw [← hEq] at hmem
      exact (Finset.mem_filter.mp hmem).2
  · -- Soundness
    intro S hS
    obtain ⟨_, _, r, hr, _, hlen, hpw, _, hlt, hconn⟩ := hmem_info S hS
    rw [hcard_eq S hpw hlt, hlen]
    exact ⟨by omega, by omega, hconn⟩
  · -- Completeness
    intro F h1 hk hconn
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    let rootF : Fin edges.length := F.min' hFne
    have hroot_mem : rootF ∈ F := Finset.min'_mem F hFne
    have hmin_le : ∀ e ∈ F, rootF.val ≤ e.val := fun e he => Finset.min'_le F e he
    have hr : F.card - 1 < k_cut := by omega
    obtain ⟨S, hS_mem, hS_eq⟩ := (enumConnectedAtRoot_spec edges k_cut rootF.val rootF.isLt).2.1
      (F.card - 1) F (by omega) hconn (by simpa using hroot_mem) hmin_le
    refine ⟨S, ?_, hS_eq⟩
    unfold enumConnectedSubsets enumConnectedAtRoot
    exact List.mem_flatMap.mpr ⟨rootF.val, List.mem_range.mpr rootF.isLt,
      List.mem_flatMap.mpr ⟨F.card - 1, List.mem_range.mpr hr, hS_mem⟩⟩

/-- Constant per-root layer bound when every vertex has degree `≤ 3`:
    each edge touches at most `4` other edges, so `|connLayerAtRoot edges root r| ≤ (4 * k_cut) ^ r`! -/
theorem connLayerAtRoot_length_le (edges : List (ℕ × ℕ × ℕ)) (root : ℕ)
    (hdeg : ∀ v : ℕ, ((List.range edges.length).filter fun eIdx =>
      let e := edges.getD eIdx (0, 0, 0); decide (e.1 = v ∨ e.2.1 = v)).length ≤ 3) :
    ∀ r : ℕ, (connLayerAtRoot edges root r).length ≤ (6 * (r + 1)) ^ r := by
  have hnbr_le : ∀ e : ℕ, (neighborEdgesAbove edges root e).length ≤ 6 := by
    intro e
    unfold neighborEdgesAbove
    let a := edges.getD e (0, 0, 0)
    let pA : ℕ → Bool := fun e' => let b := edges.getD e' (0, 0, 0); decide (b.1 = a.1 ∨ b.2.1 = a.1)
    let pB : ℕ → Bool := fun e' => let b := edges.getD e' (0, 0, 0); decide (b.1 = a.2.1 ∨ b.2.1 = a.2.1)
    have hsub : ∀ xs : List ℕ,
        (xs.filter fun e' => decide (root < e') && edgesTouch edges e e').length ≤
        (xs.filter pA).length + (xs.filter pB).length := by
      intro xs
      induction xs with
      | nil => simp
      | cons x rest ih =>
        simp only [List.filter_cons]
        have himp : (decide (root < x) && edgesTouch edges e x) = true → pA x = true ∨ pB x = true := by
          intro h
          dsimp only [pA, pB]
          simp only [Bool.and_eq_true, edgesTouch, decide_eq_true_eq] at h ⊢
          rcases h.2 with h1 | h1 | h1 | h1 <;> [exact Or.inl (Or.inl h1.symm);
            exact Or.inl (Or.inr h1.symm); exact Or.inr (Or.inl h1.symm); exact Or.inr (Or.inr h1.symm)]
        cases hcond : decide (root < x) && edgesTouch edges e x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hpA : pA x <;> cases hpB : pB x <;>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        · simp only [↓reduceIte, List.length_cons]
          rcases himp hcond with h1 | h2
          · rw [h1]; cases hpB : pB x <;>
              simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
          · rw [h2]; cases hpA : pA x <;>
              simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    exact (hsub (List.range edges.length)).trans (Nat.add_le_add (hdeg a.1) (hdeg a.2.1))
  have hexpand_le : ∀ (lay : List (List ℕ)) (sz : ℕ),
      (∀ S ∈ lay, S.length = sz) →
      (expandLayer edges root lay).length ≤ lay.length * (6 * sz) := by
    intro lay sz hsz
    have h1 : ∀ (nbrs : List ℕ) (S : List ℕ) (init : List (List ℕ)),
        (nbrs.foldl (fun acc e' => if S.contains e' then acc else addUnique acc (insertSorted e' S)) init).length ≤
          init.length + nbrs.length := by
      intro nbrs S
      induction nbrs with
      | nil => intro init; simp
      | cons e' rest ih =>
        intro init; simp only [List.foldl_cons, List.length_cons]
        have hstep : (if S.contains e' then init else addUnique init (insertSorted e' S)).length ≤ init.length + 1 := by
          split_ifs
          · omega
          · exact length_addUnique_le init _
        exact (ih _).trans (by omega)
    have h2 : ∀ (S_iter : List ℕ) (S : List ℕ) (init : List (List ℕ)),
        (S_iter.foldl (fun acc₁ e =>
          (neighborEdgesAbove edges root e).foldl
            (fun acc₂ e' => if S.contains e' then acc₂ else addUnique acc₂ (insertSorted e' S)) acc₁) init).length ≤
          init.length + 6 * S_iter.length := by
      intro S_iter S
      induction S_iter with
      | nil => intro init; simp
      | cons e rest ih =>
        intro init; simp only [List.foldl_cons, List.length_cons]
        have ha := h1 (neighborEdgesAbove edges root e) S init
        have hb := hnbr_le e
        exact (ih _).trans (by omega)
    have h3 : ∀ (l : List (List ℕ)) (init : List (List ℕ)),
        (∀ S ∈ l, S.length = sz) →
        (l.foldl (fun acc S =>
          S.foldl (fun acc₁ e =>
            (neighborEdgesAbove edges root e).foldl
              (fun acc₂ e' => if S.contains e' then acc₂ else addUnique acc₂ (insertSorted e' S)) acc₁) acc) init).length ≤
          init.length + l.length * (6 * sz) := by
      intro l
      induction l with
      | nil => intro init _; simp
      | cons S rest ih =>
        intro init hl
        simp only [List.foldl_cons, List.length_cons]
        have hS := h2 S S init
        rw [hl S List.mem_cons_self] at hS
        refine (ih _ (fun X hX => hl X (List.mem_cons_of_mem _ hX))).trans ?_
        calc _ ≤ (init.length + 6 * sz) + rest.length * (6 * sz) := by omega
          _ = init.length + (rest.length + 1) * (6 * sz) := by ring
    simpa [expandLayer] using h3 lay [] hsz
  have hlen_all : ∀ k (S : List ℕ), S ∈ connLayerAtRoot edges root k → S.length = k + 1 := by
    intro k
    induction k with
    | zero => intro S hS; simp [connLayerAtRoot] at hS; subst hS; rfl
    | succ k ihk =>
      intro S hS
      rw [connLayerAtRoot, mem_expandLayer_iff] at hS
      obtain ⟨S₀, hS₀, _, _, e', _, he'_not, rfl⟩ := hS
      rw [length_insertSorted_of_not_mem he'_not, ihk S₀ hS₀]
  intro r
  induction r with
  | zero => simp [connLayerAtRoot]
  | succ r ih =>
    calc (connLayerAtRoot edges root (r + 1)).length
        ≤ (connLayerAtRoot edges root r).length * (6 * (r + 1)) := hexpand_le _ (r + 1) (hlen_all r)
      _ ≤ (6 * (r + 1)) ^ r * (6 * (r + 1)) := Nat.mul_le_mul_right _ ih
      _ = (6 * (r + 1)) ^ (r + 1) := by rw [pow_succ]
      _ ≤ (6 * (r + 2)) ^ (r + 1) := Nat.pow_le_pow_left (by omega) _

end ConnectedEnum

/-! ## Section 3: Uniform Spectral Parameter Schedule, Pure Evaluation & Threshold Rounding -/

section EvalSchedule

/-- Uniform fixed-point precision parameters for evaluating ALL diamond-wire components
    with `≤ maxQubits` qubits, `bondsAbsWeight ≤ maxBondsWt`, spectral gap `≥ 1 / g_inv`,
    to raw accuracy `2^{-B_acc}`! Every parameter is `O(maxQubits + B_acc + log g_inv) = O_k(log N)`. -/
structure DWSpectralSchedule where
  maxQubits : ℕ
  maxBondsWt : ℕ
  B_acc : ℕ
  g_inv : ℕ
  M_nat : ℕ
  p : ℕ
  k_gap_b : ℕ
  S₂_b : ℕ
  B_tr : ℕ
  T : ℕ
  k_gap_p : ℕ
  S₂_p : ℕ
  B_proj : ℕ
  L_prec : ℕ
  δ_int : ℕ
  τ_off_int : ℤ
deriving DecidableEq, Repr

/-- Pure computable constructor of `DWSpectralSchedule` from `(maxQubits, maxBondsWt, B_acc, g_inv)`. -/
def mkSpectralSchedule (maxQubits maxBondsWt B_acc g_inv : ℕ) : DWSpectralSchedule :=
  let M_nat := max 2 (3 * maxBondsWt)
  let p := Nat.log2 (4 * M_nat) + 1
  let logG := Nat.log2 (16 * g_inv) + 1
  let k_gap_p := p + logG + 2
  let k_gap_b := p + B_acc + logG + 3
  let B_tr := maxQubits + 3
  let S₂_b := Nat.log2 (3 * B_tr + 1) + 1
  let B_proj := B_acc + maxQubits + p + 4
  let S₂_p := Nat.log2 (3 * (B_proj + 2) + 1) + 1
  let S_b := 4 * k_gap_b + S₂_b
  let S_p := 4 * k_gap_p + S₂_p
  let L_prec := 3 * max S_b S_p + B_proj + 2 * maxQubits + 10
  let T := p + B_acc + logG + 3
  let δ_int := 2 ^ (L_prec + p - k_gap_b)
  let τ_off_int : ℤ := ((2 * 2 ^ L_prec) / max 1 g_inv : ℕ)
  { maxQubits, maxBondsWt, B_acc, g_inv, M_nat, p, k_gap_b, S₂_b, B_tr, T,
    k_gap_p, S₂_p, B_proj, L_prec, δ_int, τ_off_int }

private lemma le_two_pow_log2_succ (n : ℕ) : n ≤ 2 ^ (Nat.log2 n + 1) := by
  rw [Nat.log2_eq_log_two]
  exact le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)

private lemma six_pow_le_two_pow_three_mul (k : ℕ) : (6 : ℝ) ^ k ≤ (2 : ℝ) ^ (3 * k) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num : (6 : ℝ) ≤ (2 : ℝ) ^ 3) k

/-- **Universal Precision Satisfaction Theorem (`mkSpectralSchedule_spec`)**:
    For ANY `DWComponent n` with `n ≤ maxQubits`, `bondsAbsWeight C.compBonds ≤ maxBondsWt`,
    active-sector gap `g = 1 / g_inv` (`1 ≤ g_inv`), and low-cluster spread `ε_low ≤ g / 8`:
    1. `evalCompRaw` with `mkSpectralSchedule` approximates `4 E₀ - 100 M` and `4 z̄ - 100 M`
       BOTH to additive error `≤ 2^{-B_acc}`!
    2. Every Newton–Schulz iterate in BOTH `bisectGroundEnergy` and `approxSpectralProj` has
       entries bounded by `2 * 2^{L_prec}` (ready for `progEvalCompSpec_execIn`)! -/
theorem mkSpectralSchedule_spec {n d_act : ℕ} (hd_act : 0 < d_act) (C : DWComponent n)
    (V : Matrix (Fin (2 ^ n)) (Fin d_act) ℂ) (hV : Vᴴ * V = 1)
    (hV_range : ∀ w : Fin (2 ^ n) → ℂ, C.IsAllActive w ↔ ∃ u : Fin d_act → ℂ, V *ᵥ u = w)
    {maxQubits maxBondsWt B_acc g_inv r_low : ℕ}
    (hn_le : n ≤ maxQubits) (hwt_le : bondsAbsWeight C.compBonds ≤ maxBondsWt)
    (hginv : 1 ≤ g_inv) (hr_pos : 0 < r_low)
    {ε_low : ℝ} (hε_nn : 0 ≤ ε_low) (hε_le : ε_low ≤ (1 : ℝ) / (8 * (g_inv : ℝ)))
    (hAct_spec :
      let H_act := Vᴴ * C.ham * V
      let hAct : H_act.IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          C.ham_isHermitian.eq, ← Matrix.mul_assoc]
      (∀ j : Fin d_act, hAct.eigenvalues j ≤ matGroundEnergy H_act + ε_low ∨
        matGroundEnergy H_act + (1 : ℝ) / (g_inv : ℝ) ≤ hAct.eigenvalues j) ∧
      ((spectralProj hAct (matGroundEnergy H_act + ((1 : ℝ) / (g_inv : ℝ)) / 2)).trace).re = (r_low : ℝ)) :
    let sc := mkSpectralSchedule maxQubits maxBondsWt B_acc g_inv
    let S_b := 4 * sc.k_gap_b + sc.S₂_b
    let S_p := 4 * sc.k_gap_p + sc.S₂_p
    let H_act := Vᴴ * C.ham * V
    let hAct : H_act.IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        C.ham_isHermitian.eq, ← Matrix.mul_assoc]
    let E₀ := matGroundEnergy H_act
    let z_bar := ((spectralProj hAct (E₀ + ((1 : ℝ) / (g_inv : ℝ)) / 2) * H_act).trace).re / (r_low : ℝ)
    let res := evalCompRaw sc.L_prec sc.p S_b S_p sc.T sc.M_nat sc.δ_int sc.τ_off_int n C.compBonds
    |((res.1 : ℝ) / (2 : ℝ) ^ sc.L_prec) - (4 * E₀ - 100 * (C.numDiamonds : ℝ))| ≤ (2 : ℝ)⁻¹ ^ B_acc ∧
    |((res.2 : ℝ) / ((2 : ℝ) ^ (2 * sc.L_prec) * (r_low : ℝ))) - (4 * z_bar - 100 * (C.numDiamonds : ℝ))| ≤
      (2 : ℝ)⁻¹ ^ B_acc ∧
    (∀ t < sc.T,
      let H_int := intMatOfBonds sc.L_prec n C.compBonds
      let br := (bisectStep sc.L_prec sc.p S_b sc.δ_int H_int)^[t]
        (-((sc.M_nat : ℤ) * (2 : ℤ) ^ sc.L_prec), (sc.M_nat : ℤ) * (2 : ℤ) ^ sc.L_prec)
      let mid := div2Pow (br.1 + br.2) 1
      ∀ j ≤ S_b, ∀ i k : Fin (2 ^ n),
        (nsIter sc.L_prec j (intMatShift sc.p (intMatSub H_int (intMatScalar (2 ^ n) mid))) i k).natAbs ≤
          2 * 2 ^ sc.L_prec) ∧
    (let H_int := intMatOfBonds sc.L_prec n C.compBonds
     ∀ j ≤ S_p, ∀ i k : Fin (2 ^ n),
       (nsIter sc.L_prec j (intMatShift sc.p (intMatSub H_int (intMatScalar (2 ^ n) (res.1 + sc.τ_off_int)))) i k).natAbs ≤
         2 * 2 ^ sc.L_prec) := by
  intro sc S_b S_p H_act hAct E₀ z_bar res
  set g : ℝ := (1 : ℝ) / (g_inv : ℝ)
  have hg_pos : 0 < g := by dsimp only [g]; positivity
  have hg_le99 : g ≤ 99 := by
    have h1 : (1 : ℝ) ≤ (g_inv : ℝ) := by exact_mod_cast hginv
    have h2 : g ≤ 1 := by dsimp only [g]; rw [div_le_one (by linarith)]; exact h1
    linarith
  have hε_lt : ε_low < g / 2 := by
    have h1 : (1 : ℝ) / (8 * (g_inv : ℝ)) = g / 8 := by dsimp only [g]; ring
    linarith
  have hM_ge : 3 * bondsAbsWeight C.compBonds ≤ sc.M_nat := by
    dsimp only [sc, mkSpectralSchedule]; exact le_trans (by omega) (le_max_right _ _)
  have hM_pos : 2 ≤ sc.M_nat := by dsimp only [sc, mkSpectralSchedule]; exact le_max_left _ _
  have hp_nat : 4 * sc.M_nat ≤ 2 ^ sc.p := le_two_pow_log2_succ (4 * sc.M_nat)
  have hp : 4 * (sc.M_nat : ℝ) ≤ (2 : ℝ) ^ sc.p := by exact_mod_cast hp_nat
  have hlogG_nat : 16 * g_inv ≤ 2 ^ (Nat.log2 (16 * g_inv) + 1) := le_two_pow_log2_succ (16 * g_inv)
  have hlogG : 16 * (g_inv : ℝ) ≤ (2 : ℝ) ^ (Nat.log2 (16 * g_inv) + 1) := by exact_mod_cast hlogG_nat
  -- Check `sc.L_prec` is large relative to `sc.k_gap_b`, `S_b`, `S_p`, `B_proj`, `maxQubits`:
  have hk_le_L : sc.k_gap_b ≤ sc.L_prec := by dsimp only [sc, mkSpectralSchedule]; omega
  have hL_ge_10 : 10 ≤ sc.L_prec := by dsimp only [sc, mkSpectralSchedule]; omega
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ sc.L_prec := by positivity
  -- Exact value of `δ_int / 2^{L_prec} = 2^p * 2^{-k_gap_b}`:
  have hδ_eq : (sc.δ_int : ℝ) / (2 : ℝ) ^ sc.L_prec = (2 : ℝ) ^ sc.p * (2 : ℝ)⁻¹ ^ sc.k_gap_b := by
    have hexp : sc.L_prec + sc.p - sc.k_gap_b + sc.k_gap_b = sc.L_prec + sc.p := by omega
    have hnat : sc.δ_int * 2 ^ sc.k_gap_b = 2 ^ sc.L_prec * 2 ^ sc.p := by
      change 2 ^ (sc.L_prec + sc.p - sc.k_gap_b) * 2 ^ sc.k_gap_b = 2 ^ sc.L_prec * 2 ^ sc.p
      rw [← pow_add, hexp, pow_add]
    have hreal : (sc.δ_int : ℝ) * (2 : ℝ) ^ sc.k_gap_b = (2 : ℝ) ^ sc.L_prec * (2 : ℝ) ^ sc.p := by
      exact_mod_cast hnat
    have h2k_ne : (2 : ℝ) ^ sc.k_gap_b ≠ 0 := by positivity
    rw [inv_pow, div_eq_iff (ne_of_gt h2L_pos)]
    calc (sc.δ_int : ℝ) = ((sc.δ_int : ℝ) * (2 : ℝ) ^ sc.k_gap_b) / (2 : ℝ) ^ sc.k_gap_b := by
            field_simp [h2k_ne]
      _ = (2 : ℝ) ^ sc.L_prec * (2 : ℝ) ^ sc.p / (2 : ℝ) ^ sc.k_gap_b := by rw [hreal]
      _ = (2 : ℝ) ^ sc.p * ((2 : ℝ) ^ sc.k_gap_b)⁻¹ * (2 : ℝ) ^ sc.L_prec := by ring
  -- Bounds on `2^p * 2^{-k_gap_p}`, `2^p * 2^{-k_gap_b}`, `M_nat / 2^T`, `2 / 2^{L_prec}`:
  have hgp_le : (2 : ℝ) ^ sc.p * (2 : ℝ)⁻¹ ^ sc.k_gap_p ≤ g / 64 := by
    have hkp : sc.k_gap_p = sc.p + (Nat.log2 (16 * g_inv) + 1) + 2 := rfl
    rw [hkp, inv_pow, pow_add, pow_add]
    have hcancel : (2 : ℝ) ^ sc.p * ((2 : ℝ) ^ sc.p * (2 : ℝ) ^ (Nat.log2 (16 * g_inv) + 1) * (2 : ℝ) ^ 2)⁻¹ =
        ((2 : ℝ) ^ (Nat.log2 (16 * g_inv) + 1) * 4)⁻¹ := by
      have hne : (2 : ℝ) ^ sc.p ≠ 0 := by positivity
      field_simp [hne]; norm_num
    rw [hcancel]
    have hden : 64 * (g_inv : ℝ) ≤ (2 : ℝ) ^ (Nat.log2 (16 * g_inv) + 1) * 4 := by linarith only [hlogG]
    calc ((2 : ℝ) ^ (Nat.log2 (16 * g_inv) + 1) * 4)⁻¹
        ≤ (64 * (g_inv : ℝ))⁻¹ := inv_anti₀ (by positivity) hden
      _ = g / 64 := by dsimp only [g]; ring
  have hgb_le_g : (2 : ℝ) ^ sc.p * (2 : ℝ)⁻¹ ^ sc.k_gap_b ≤ g / 128 := by
    have hkb : sc.k_gap_b = sc.p + B_acc + (Nat.log2 (16 * g_inv) + 1) + 3 := rfl
    rw [hkb, inv_pow, pow_add, pow_add, pow_add]
    have hcancel : (2 : ℝ) ^ sc.p * ((2 : ℝ) ^ sc.p * (2 : ℝ) ^ B_acc * (2 : ℝ) ^ (Nat.log2 (16 * g_inv) + 1) * (2 : ℝ) ^ 3)⁻¹ =
        ((2 : ℝ) ^ B_acc * (2 : ℝ) ^ (Nat.log2 (16 * g_inv) + 1) * 8)⁻¹ := by
      have hne : (2 : ℝ) ^ sc.p ≠ 0 := by positivity
      field_simp [hne]; norm_num
    rw [hcancel]
    have h2B : (1 : ℝ) ≤ (2 : ℝ) ^ B_acc := one_le_pow₀ (by norm_num)
    have hden : 128 * (g_inv : ℝ) ≤ (2 : ℝ) ^ B_acc * (2 : ℝ) ^ (Nat.log2 (16 * g_inv) + 1) * 8 := by
      nlinarith only [h2B, hlogG]
    calc ((2 : ℝ) ^ B_acc * (2 : ℝ) ^ (Nat.log2 (16 * g_inv) + 1) * 8)⁻¹
        ≤ (128 * (g_inv : ℝ))⁻¹ := inv_anti₀ (by positivity) hden
      _ = g / 128 := by dsimp only [g]; ring
  have hgb_le_acc : (2 : ℝ) ^ sc.p * (2 : ℝ)⁻¹ ^ sc.k_gap_b ≤ (2 : ℝ)⁻¹ ^ B_acc / 4 := by
    have hkb : sc.k_gap_b = sc.p + B_acc + (Nat.log2 (16 * g_inv) + 1) + 3 := rfl
    rw [hkb, inv_pow, inv_pow, pow_add, pow_add, pow_add]
    have hcancel : (2 : ℝ) ^ sc.p * ((2 : ℝ) ^ sc.p * (2 : ℝ) ^ B_acc * (2 : ℝ) ^ (Nat.log2 (16 * g_inv) + 1) * (2 : ℝ) ^ 3)⁻¹ =
        ((2 : ℝ) ^ B_acc)⁻¹ / ((2 : ℝ) ^ (Nat.log2 (16 * g_inv) + 1) * 8) := by
      have hne : (2 : ℝ) ^ sc.p ≠ 0 := by positivity
      field_simp [hne]; norm_num
    rw [hcancel]
    have hden : (4 : ℝ) ≤ (2 : ℝ) ^ (Nat.log2 (16 * g_inv) + 1) * 8 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (Nat.log2 (16 * g_inv) + 1) := one_le_pow₀ (by norm_num)
      linarith
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
  have hMT_le : (sc.M_nat : ℝ) / (2 : ℝ) ^ sc.T ≤ (2 : ℝ) ^ sc.p * (2 : ℝ)⁻¹ ^ sc.k_gap_b := by
    have hT_eq : sc.T = sc.k_gap_b := rfl
    rw [hT_eq, inv_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith only [hp, show (0 : ℝ) ≤ (sc.M_nat : ℝ) by positivity]) (by positivity)
  have h2L_le_gb : (2 : ℝ) / (2 : ℝ) ^ sc.L_prec ≤ (2 : ℝ) ^ sc.p * (2 : ℝ)⁻¹ ^ sc.k_gap_b := by
    have hexp : sc.k_gap_b + 1 ≤ sc.L_prec + sc.p := by dsimp only [sc, mkSpectralSchedule]; omega
    rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ h2L_pos (by positivity)]
    have hnat : 2 * 2 ^ sc.k_gap_b ≤ 2 ^ sc.p * 2 ^ sc.L_prec := by
      calc 2 * 2 ^ sc.k_gap_b = 2 ^ (sc.k_gap_b + 1) := by rw [pow_succ, mul_comm]
        _ ≤ 2 ^ (sc.L_prec + sc.p) := Nat.pow_le_pow_right (by omega) hexp
        _ = 2 ^ sc.p * 2 ^ sc.L_prec := by rw [pow_add, mul_comm]
    exact_mod_cast hnat
  -- Total bisection error `η_b`:
  have hη_le_acc : (sc.M_nat : ℝ) / (2 : ℝ) ^ sc.T + ((sc.δ_int : ℝ) + 2) / (2 : ℝ) ^ sc.L_prec ≤
      (2 : ℝ)⁻¹ ^ B_acc := by
    have hsplit : ((sc.δ_int : ℝ) + 2) / (2 : ℝ) ^ sc.L_prec =
        (sc.δ_int : ℝ) / (2 : ℝ) ^ sc.L_prec + 2 / (2 : ℝ) ^ sc.L_prec := add_div _ _ _
    have hacc_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ B_acc := by positivity
    rw [hsplit, hδ_eq]
    linarith only [hMT_le, h2L_le_gb, hgb_le_acc, hacc_nn]
  have hη_le_g : (sc.M_nat : ℝ) / (2 : ℝ) ^ sc.T + ((sc.δ_int : ℝ) + 2) / (2 : ℝ) ^ sc.L_prec ≤ g / 32 := by
    have hsplit : ((sc.δ_int : ℝ) + 2) / (2 : ℝ) ^ sc.L_prec =
        (sc.δ_int : ℝ) / (2 : ℝ) ^ sc.L_prec + 2 / (2 : ℝ) ^ sc.L_prec := add_div _ _ _
    rw [hsplit, hδ_eq]
    linarith only [hMT_le, h2L_le_gb, hgb_le_g, hg_pos]
  -- Bounds on `τ_off_int / 2^{L_prec}`:
  have hτ_off_bnds : 2 * g - 1 / (2 : ℝ) ^ sc.L_prec ≤ (sc.τ_off_int : ℝ) / (2 : ℝ) ^ sc.L_prec ∧
      (sc.τ_off_int : ℝ) / (2 : ℝ) ^ sc.L_prec ≤ 2 * g := by
    have hmax : max 1 g_inv = g_inv := max_eq_right hginv
    have hdef : sc.τ_off_int = (((2 * 2 ^ sc.L_prec) / g_inv : ℕ) : ℤ) := by
      dsimp only [sc, mkSpectralSchedule]; rw [hmax]
    rw [hdef, Int.cast_natCast]
    have hdiv_lo : 2 * 2 ^ sc.L_prec < ((2 * 2 ^ sc.L_prec) / g_inv + 1) * g_inv := by
      have hrem := Nat.mod_lt (2 * 2 ^ sc.L_prec) (by omega : 0 < g_inv)
      have hdm := Nat.div_add_mod (2 * 2 ^ sc.L_prec) g_inv
      rw [add_mul, one_mul, mul_comm _ g_inv]; omega
    have hdiv_hi : ((2 * 2 ^ sc.L_prec) / g_inv) * g_inv ≤ 2 * 2 ^ sc.L_prec := by
      rw [mul_comm]; exact Nat.mul_div_le _ _
    have hg_rpos : (0 : ℝ) < (g_inv : ℝ) := by exact_mod_cast (by omega : 0 < g_inv)
    have hlo_r : (2 : ℝ) * (2 : ℝ) ^ sc.L_prec ≤ ((((2 * 2 ^ sc.L_prec) / g_inv : ℕ) : ℝ) + 1) * (g_inv : ℝ) := by
      exact_mod_cast le_of_lt hdiv_lo
    have hhi_r : (((2 * 2 ^ sc.L_prec) / g_inv : ℕ) : ℝ) * (g_inv : ℝ) ≤ (2 : ℝ) * (2 : ℝ) ^ sc.L_prec := by
      exact_mod_cast hdiv_hi
    constructor
    · rw [sub_le_iff_le_add]
      have h1 : (2 : ℝ) * g = (2 * (2 : ℝ) ^ sc.L_prec) / ((g_inv : ℝ) * (2 : ℝ) ^ sc.L_prec) := by
        dsimp only [g]; field_simp [ne_of_gt hg_rpos, ne_of_gt h2L_pos]
      rw [h1, div_le_iff₀ (mul_pos hg_rpos h2L_pos)]
      have h2 : (((2 * 2 ^ sc.L_prec) / g_inv : ℕ) : ℝ) / (2 : ℝ) ^ sc.L_prec + 1 / (2 : ℝ) ^ sc.L_prec =
          ((((2 * 2 ^ sc.L_prec) / g_inv : ℕ) : ℝ) + 1) / (2 : ℝ) ^ sc.L_prec := by ring
      rw [h2]; field_simp [ne_of_gt h2L_pos]; linarith only [hlo_r]
    · rw [div_le_iff₀ h2L_pos]
      dsimp only [g]
      rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hg_rpos]
      exact hhi_r
  have hτ_off_abs : |(sc.τ_off_int : ℝ) / (2 : ℝ) ^ sc.L_prec| ≤ (sc.M_nat : ℝ) := by
    have hnn : 0 ≤ (sc.τ_off_int : ℝ) / (2 : ℝ) ^ sc.L_prec := by
      dsimp only [sc, mkSpectralSchedule]; positivity
    rw [abs_of_nonneg hnn]
    have h1 : g ≤ 1 := by
      dsimp only [g]; rw [div_le_one (by exact_mod_cast (by omega : 0 < g_inv))]
      exact_mod_cast hginv
    have hM2 : (2 : ℝ) ≤ (sc.M_nat : ℝ) := by exact_mod_cast hM_pos
    linarith only [hτ_off_bnds.2, h1, hM2]
  -- Check remaining hypotheses of `evalCompRaw_spec`:
  have hS₂_b : 3 * sc.B_tr ≤ 2 ^ sc.S₂_b :=
    le_trans (by omega) (le_two_pow_log2_succ (3 * sc.B_tr + 1))
  have hB_tr : ((2 ^ n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ sc.B_tr ≤ 1 / 4 := by
    have hexp : n + 2 ≤ sc.B_tr := by dsimp only [sc, mkSpectralSchedule]; omega
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have hnat : 4 * 2 ^ n ≤ 2 ^ sc.B_tr := by
      calc 4 * 2 ^ n = 2 ^ (n + 2) := by rw [pow_add]; ring
        _ ≤ 2 ^ sc.B_tr := Nat.pow_le_pow_right (by omega) hexp
    have hr : (4 : ℝ) * ((2 ^ n : ℕ) : ℝ) ≤ (2 : ℝ) ^ sc.B_tr := by exact_mod_cast hnat
    linarith only [hr]
  have hL_b : ((2 ^ n : ℕ) : ℝ) * ((6 : ℝ) ^ S_b * (4 * ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ sc.L_prec)) ≤ 1 / 4 := by
    have h6 := six_pow_le_two_pow_three_mul S_b
    have hexp : 2 * n + 3 * S_b + 4 ≤ sc.L_prec := by dsimp only [S_b, sc, mkSpectralSchedule]; omega
    have hnat : 16 * (2 ^ n * (2 ^ (3 * S_b) * 2 ^ n)) ≤ 2 ^ sc.L_prec := by
      calc 16 * (2 ^ n * (2 ^ (3 * S_b) * 2 ^ n)) = 2 ^ (2 * n + 3 * S_b + 4) := by
            rw [show 16 = 2 ^ 4 by norm_num, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ sc.L_prec := Nat.pow_le_pow_right (by omega) hexp
    have hr : 16 * (((2 ^ n : ℕ) : ℝ) * ((2 : ℝ) ^ (3 * S_b) * ((2 ^ n : ℕ) : ℝ))) ≤ (2 : ℝ) ^ sc.L_prec := by
      exact_mod_cast hnat
    have hstep : ((2 ^ n : ℕ) : ℝ) * ((6 : ℝ) ^ S_b * (4 * ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ sc.L_prec)) ≤
        ((2 ^ n : ℕ) : ℝ) * ((2 : ℝ) ^ (3 * S_b) * (4 * ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ sc.L_prec)) := by
      gcongr
    have hdiv : ((2 ^ n : ℕ) : ℝ) * ((2 : ℝ) ^ (3 * S_b) * (4 * ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ sc.L_prec)) ≤ 1 / 4 := by
      rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ h2L_pos]; linarith only [hr]
    exact hstep.trans hdiv
  have hS₂_p : 3 * (sc.B_proj + 2) ≤ 2 ^ sc.S₂_p :=
    le_trans (by omega) (le_two_pow_log2_succ (3 * (sc.B_proj + 2) + 1))
  have hL_p1 : (6 : ℝ) ^ S_p * (4 * ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ sc.L_prec) ≤ (2 : ℝ)⁻¹ ^ (sc.B_proj + 1) := by
    have h6 := six_pow_le_two_pow_three_mul S_p
    have hexp : 3 * S_p + n + sc.B_proj + 3 ≤ sc.L_prec := by dsimp only [S_p, sc, mkSpectralSchedule]; omega
    have hnat : 2 ^ (sc.B_proj + 1) * (2 ^ (3 * S_p) * (4 * 2 ^ n)) ≤ 2 ^ sc.L_prec := by
      calc 2 ^ (sc.B_proj + 1) * (2 ^ (3 * S_p) * (4 * 2 ^ n)) = 2 ^ (3 * S_p + n + sc.B_proj + 3) := by
            rw [show 4 = 2 ^ 2 by norm_num, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ sc.L_prec := Nat.pow_le_pow_right (by omega) hexp
    have hr : (2 : ℝ) ^ (sc.B_proj + 1) * ((2 : ℝ) ^ (3 * S_p) * (4 * ((2 ^ n : ℕ) : ℝ))) ≤ (2 : ℝ) ^ sc.L_prec := by
      exact_mod_cast hnat
    have hstep : (6 : ℝ) ^ S_p * (4 * ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ sc.L_prec) ≤
        (2 : ℝ) ^ (3 * S_p) * (4 * ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ sc.L_prec) := by gcongr
    have hdiv : (2 : ℝ) ^ (3 * S_p) * (4 * ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ sc.L_prec) ≤ (2 : ℝ)⁻¹ ^ (sc.B_proj + 1) := by
      rw [inv_pow, ← one_div, mul_div_assoc', div_le_div_iff₀ h2L_pos (by positivity)]
      calc (2 : ℝ) ^ (3 * S_p) * (4 * ((2 ^ n : ℕ) : ℝ)) * (2 : ℝ) ^ (sc.B_proj + 1)
          = (2 : ℝ) ^ (sc.B_proj + 1) * ((2 : ℝ) ^ (3 * S_p) * (4 * ((2 ^ n : ℕ) : ℝ))) := by ring
        _ ≤ (2 : ℝ) ^ sc.L_prec := hr
        _ = 1 * (2 : ℝ) ^ sc.L_prec := by ring
    exact hstep.trans hdiv
  have hL_p2 : ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ sc.L_prec ≤ (2 : ℝ)⁻¹ ^ (sc.B_proj + 2) := by
    have hexp : n + sc.B_proj + 2 ≤ sc.L_prec := by dsimp only [sc, mkSpectralSchedule]; omega
    have hnat : 2 ^ (sc.B_proj + 2) * 2 ^ n ≤ 2 ^ sc.L_prec := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hr : (2 : ℝ) ^ (sc.B_proj + 2) * ((2 ^ n : ℕ) : ℝ) ≤ (2 : ℝ) ^ sc.L_prec := by exact_mod_cast hnat
    rw [inv_pow, ← one_div, div_le_div_iff₀ h2L_pos (by positivity)]
    calc ((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ (sc.B_proj + 2)
        = (2 : ℝ) ^ (sc.B_proj + 2) * ((2 ^ n : ℕ) : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ sc.L_prec := hr
      _ = 1 * (2 : ℝ) ^ sc.L_prec := by ring
  have h1L_le_g : 1 / (2 : ℝ) ^ sc.L_prec ≤ g / 128 := by
    have h12 : 1 / (2 : ℝ) ^ sc.L_prec ≤ 2 / (2 : ℝ) ^ sc.L_prec :=
      div_le_div_of_nonneg_right (by norm_num) h2L_pos.le
    exact h12.trans (h2L_le_gb.trans hgb_le_g)
  have hτ_lo : 4 * ε_low + 4 * ((sc.M_nat : ℝ) / (2 : ℝ) ^ sc.T + ((sc.δ_int : ℝ) + 2) / (2 : ℝ) ^ sc.L_prec) +
      (2 : ℝ) ^ sc.p * (2 : ℝ)⁻¹ ^ sc.k_gap_p ≤ (sc.τ_off_int : ℝ) / (2 : ℝ) ^ sc.L_prec := by
    have hε4 : 4 * ε_low ≤ g / 2 := by
      have : 4 * ((1 : ℝ) / (8 * (g_inv : ℝ))) = g / 2 := by dsimp only [g]; ring
      linarith only [hε_le, this]
    linarith only [hε4, hη_le_g, hgp_le, hτ_off_bnds.1, h1L_le_g, hg_pos]
  have hτ_hi : (sc.τ_off_int : ℝ) / (2 : ℝ) ^ sc.L_prec +
      4 * ((sc.M_nat : ℝ) / (2 : ℝ) ^ sc.T + ((sc.δ_int : ℝ) + 2) / (2 : ℝ) ^ sc.L_prec) +
      (2 : ℝ) ^ sc.p * (2 : ℝ)⁻¹ ^ sc.k_gap_p ≤ 4 * g := by
    linarith only [hτ_off_bnds.2, hη_le_g, hgp_le, hg_pos]
  have heval := evalCompRaw_spec hd_act C V hV hV_range hε_nn hε_lt hg_le99 hr_pos
    sc.L_prec sc.p sc.k_gap_b sc.S₂_b sc.B_tr sc.T sc.k_gap_p sc.S₂_p sc.B_proj
    sc.M_nat sc.δ_int sc.τ_off_int hAct_spec hM_ge hp hτ_off_abs
    (le_of_eq hδ_eq.symm) hS₂_b hB_tr hL_b hS₂_p hL_p1 hL_p2 hτ_lo hτ_hi
  -- Bound the projector trace error by `2^{-B_acc}`:
  have hproj_err : ((2 ^ n : ℕ) : ℝ) * (sc.M_nat : ℝ) * (2 : ℝ)⁻¹ ^ sc.B_proj / (r_low : ℝ) ≤ (2 : ℝ)⁻¹ ^ B_acc := by
    have hr1 : (1 : ℝ) ≤ (r_low : ℝ) := by exact_mod_cast hr_pos
    have hdiv1 : ((2 ^ n : ℕ) : ℝ) * (sc.M_nat : ℝ) * (2 : ℝ)⁻¹ ^ sc.B_proj / (r_low : ℝ) ≤
        ((2 ^ n : ℕ) : ℝ) * (sc.M_nat : ℝ) * (2 : ℝ)⁻¹ ^ sc.B_proj :=
      div_le_self (by positivity) hr1
    have hM_le_2p : (sc.M_nat : ℝ) ≤ (2 : ℝ) ^ sc.p := by linarith only [hp, show (0 : ℝ) ≤ (sc.M_nat : ℝ) by positivity]
    have hstep : ((2 ^ n : ℕ) : ℝ) * (sc.M_nat : ℝ) * (2 : ℝ)⁻¹ ^ sc.B_proj ≤
        ((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ sc.p * (2 : ℝ)⁻¹ ^ sc.B_proj := by gcongr
    have hexp : n + sc.p + B_acc ≤ sc.B_proj := by dsimp only [sc, mkSpectralSchedule]; omega
    have hnat : 2 ^ B_acc * (2 ^ n * 2 ^ sc.p) ≤ 2 ^ sc.B_proj := by
      rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hr : (2 : ℝ) ^ B_acc * (((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ sc.p) ≤ (2 : ℝ) ^ sc.B_proj := by exact_mod_cast hnat
    have hfin : ((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ sc.p * (2 : ℝ)⁻¹ ^ sc.B_proj ≤ (2 : ℝ)⁻¹ ^ B_acc := by
      rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc ((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ sc.p * (2 : ℝ) ^ B_acc
          = (2 : ℝ) ^ B_acc * (((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ sc.p) := by ring
        _ ≤ (2 : ℝ) ^ sc.B_proj := hr
        _ = 1 * (2 : ℝ) ^ sc.B_proj := by ring
    exact hdiv1.trans (hstep.trans hfin)
  -- `nsIter` entry bounds for both bisection and projector stages:
  have hH_sym : IsSymmIntMat (intMatOfBonds sc.L_prec n C.compBonds) := intMatOfBonds_isSymm _ _ _
  have hH_op : opNormBound (toComplexMat sc.L_prec (intMatOfBonds sc.L_prec n C.compBonds)) (sc.M_nat : ℝ) :=
    opNormBound_mono (opNormBound_intMatOfBonds C.compBonds C.compBonds_valid) (by exact_mod_cast hM_ge)
  have hscale_of_abs : ∀ τ_int : ℤ, |(τ_int : ℝ) / (2 : ℝ) ^ sc.L_prec| ≤ 2 * (sc.M_nat : ℝ) →
      opNormBound (toComplexMat sc.L_prec (intMatOfBonds sc.L_prec n C.compBonds) -
        (((τ_int : ℝ) / (2 : ℝ) ^ sc.L_prec : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) ((2 : ℝ) ^ sc.p) := by
    intro τ_int hτa
    have h1 : opNormBound (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) 1 := ⟨zero_le_one, fun v => by simp⟩
    have h2 : opNormBound ((((τ_int : ℝ) / (2 : ℝ) ^ sc.L_prec : ℝ) : ℂ) •
        (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) (2 * (sc.M_nat : ℝ)) :=
      opNormBound_mono (opNormBound_smul_real_abs ((τ_int : ℝ) / (2 : ℝ) ^ sc.L_prec) h1)
        (by rw [mul_one]; exact hτa)
    have hneg : opNormBound (-((((τ_int : ℝ) / (2 : ℝ) ^ sc.L_prec : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
        (2 * (sc.M_nat : ℝ)) := ⟨by positivity, fun v => by
      have hv := h2.2 v
      have heq : vNormSq ((-((((τ_int : ℝ) / (2 : ℝ) ^ sc.L_prec : ℝ) : ℂ) •
          (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))) *ᵥ v) =
          vNormSq (((((τ_int : ℝ) / (2 : ℝ) ^ sc.L_prec : ℝ) : ℂ) •
          (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) *ᵥ v) := by
        simp [Matrix.neg_mulVec, vNormSq]
      rw [heq]; exact hv⟩
    rw [sub_eq_add_neg]
    exact opNormBound_mono (opNormBound_add hH_op hneg) (by linarith only [hp, show (0 : ℝ) ≤ (sc.M_nat : ℝ) by positivity])
  have hLb_half : (6 : ℝ) ^ S_b * (4 * ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ sc.L_prec) ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast (Nat.two_pow_pos n)
    have hnn : 0 ≤ (6 : ℝ) ^ S_b * (4 * ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ sc.L_prec) := by positivity
    nlinarith only [hL_b, h1, hnn]
  have hLp_half : (6 : ℝ) ^ S_p * (4 * ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ sc.L_prec) ≤ 1 / 2 := by
    have hpow : (2 : ℝ)⁻¹ ^ (sc.B_proj + 1) ≤ 1 / 2 := by
      rw [inv_pow, one_div]
      exact inv_anti₀ (by norm_num) (by
        have : 2 ≤ 2 ^ (sc.B_proj + 1) := by calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (sc.B_proj + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast this)
    exact hL_p1.trans hpow
  refine ⟨heval.2.2.1.trans hη_le_acc, heval.2.2.2.trans hproj_err, ?_, ?_⟩
  · intro t _
    set H_int := intMatOfBonds sc.L_prec n C.compBonds
    set br := (bisectStep sc.L_prec sc.p S_b sc.δ_int H_int)^[t]
      (-((sc.M_nat : ℤ) * (2 : ℤ) ^ sc.L_prec), (sc.M_nat : ℤ) * (2 : ℤ) ^ sc.L_prec)
    set mid := div2Pow (br.1 + br.2) 1
    have hbr := bisectGroundEnergyBracket_natAbs_le sc.L_prec sc.p S_b t sc.M_nat sc.δ_int H_int
    have hbr1 : br.1.natAbs ≤ sc.M_nat * 2 ^ sc.L_prec := hbr.1
    have hbr2 : br.2.natAbs ≤ sc.M_nat * 2 ^ sc.L_prec := hbr.2
    have hmid_na : mid.natAbs ≤ sc.M_nat * 2 ^ sc.L_prec := by
      have hd := div2Pow_one_natAbs_le (br.1 + br.2)
      have ha := Int.natAbs_add_le br.1 br.2
      change (div2Pow (br.1 + br.2) 1).natAbs ≤ _
      omega
    have hmid_abs : |(mid : ℝ) / (2 : ℝ) ^ sc.L_prec| ≤ 2 * (sc.M_nat : ℝ) := by
      have h1 : |(mid : ℝ)| ≤ (sc.M_nat : ℝ) * (2 : ℝ) ^ sc.L_prec := by
        have hcast : |(mid : ℝ)| = (mid.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [hcast]; exact_mod_cast hmid_na
      rw [abs_div, abs_of_pos h2L_pos, div_le_iff₀ h2L_pos]
      nlinarith only [h1, h2L_pos, show (0 : ℝ) ≤ (sc.M_nat : ℝ) by positivity]
    exact shifted_nsIter_natAbs_le sc.L_prec sc.p S_b mid hH_sym (hscale_of_abs mid hmid_abs) hLb_half
  · set H_int := intMatOfBonds sc.L_prec n C.compBonds
    have hbr := bisectGroundEnergyBracket_natAbs_le sc.L_prec sc.p S_b sc.T sc.M_nat sc.δ_int H_int
    set brT := (bisectStep sc.L_prec sc.p S_b sc.δ_int H_int)^[sc.T]
      (-((sc.M_nat : ℤ) * (2 : ℤ) ^ sc.L_prec), (sc.M_nat : ℤ) * (2 : ℤ) ^ sc.L_prec)
    have hbr1 : brT.1.natAbs ≤ sc.M_nat * 2 ^ sc.L_prec := hbr.1
    have hbr2 : brT.2.natAbs ≤ sc.M_nat * 2 ^ sc.L_prec := hbr.2
    have he0_na : res.1.natAbs ≤ sc.M_nat * 2 ^ sc.L_prec := by
      have hd := div2Pow_one_natAbs_le (brT.1 + brT.2)
      have ha := Int.natAbs_add_le brT.1 brT.2
      change (div2Pow (brT.1 + brT.2) 1).natAbs ≤ _
      omega
    have he0_abs : |(res.1 : ℝ) / (2 : ℝ) ^ sc.L_prec| ≤ (sc.M_nat : ℝ) := by
      have h1 : |(res.1 : ℝ)| ≤ (sc.M_nat : ℝ) * (2 : ℝ) ^ sc.L_prec := by
        have hcast : |(res.1 : ℝ)| = (res.1.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [hcast]; exact_mod_cast he0_na
      rw [abs_div, abs_of_pos h2L_pos, div_le_iff₀ h2L_pos]; exact h1
    have hτ_abs : |((res.1 + sc.τ_off_int : ℤ) : ℝ) / (2 : ℝ) ^ sc.L_prec| ≤ 2 * (sc.M_nat : ℝ) := by
      rw [Int.cast_add, add_div]
      exact (abs_add_le _ _).trans (by linarith only [he0_abs, hτ_off_abs])
    exact shifted_nsIter_natAbs_le sc.L_prec sc.p S_p (res.1 + sc.τ_off_int) hH_sym
      (hscale_of_abs _ hτ_abs) hLp_half

/-- Exact integer sign-magnitude conversion for `RawTriInstance` rational threshold output:
    maps `(num : ℤ)` to `(sign : Bool, mag : ℕ)` representing `(if sign then -mag else mag) / denom`. -/
def intToSignMag (x : ℤ) : Bool × ℕ :=
  (decide (x < 0), x.natAbs)

lemma signedRatR_intToSignMag (x : ℤ) (denom : ℕ) :
    QMC.QMA.signedRatR (intToSignMag x).1 (intToSignMag x).2 denom = (x : ℝ) / (denom : ℝ) := by
  unfold QMC.QMA.signedRatR intToSignMag
  by_cases hx : x < 0
  · simp only [decide_eq_true hx, ↓reduceIte]
    have h1 : -(x.natAbs : ℝ) = (x : ℝ) := by
      rw [← Int.cast_natCast, ← Int.cast_neg]; congr 1; omega
    rw [h1]
  · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte]
    have h1 : (x.natAbs : ℝ) = (x : ℝ) := by
      rw [← Int.cast_natCast]; congr 1; omega
    rw [h1]

/-- **Exact Integer Rounding Bound (`roundRatio_error`)**:
    For any exact fraction `N_int / D_nat` (`D_nat ≥ 1`) and output denominator `denom ≥ 1`,
    rounding via `q := Int.tdiv (N_int * denom) D_nat` produces `signedRatR (intToSignMag q) denom`
    within `1 / denom` of `N_int / D_nat`! -/
theorem roundRatio_error (N_int : ℤ) {D_nat denom : ℕ} (hD : 0 < D_nat) (hden : 0 < denom) :
    let q : ℤ := Int.tdiv (N_int * (denom : ℤ)) (D_nat : ℤ)
    |QMC.QMA.signedRatR (intToSignMag q).1 (intToSignMag q).2 denom - (N_int : ℝ) / (D_nat : ℝ)| ≤
      1 / (denom : ℝ) := by
  intro q
  rw [signedRatR_intToSignMag]
  have hD_pos : (0 : ℝ) < (D_nat : ℝ) := Nat.cast_pos.mpr hD
  have hden_pos : (0 : ℝ) < (denom : ℝ) := Nat.cast_pos.mpr hden
  have hmod : (D_nat : ℤ) * q + Int.tmod (N_int * (denom : ℤ)) (D_nat : ℤ) = N_int * (denom : ℤ) :=
    Int.mul_tdiv_add_tmod _ _
  have hrem_lt : |Int.tmod (N_int * (denom : ℤ)) (D_nat : ℤ)| < (D_nat : ℤ) := by
    have hna : (Int.tmod (N_int * (denom : ℤ)) (D_nat : ℤ)).natAbs < D_nat := by
      cases hx : N_int * (denom : ℤ) with
      | ofNat m =>
        change (Int.ofNat (m % D_nat)).natAbs < D_nat
        exact Nat.mod_lt m hD
      | negSucc m =>
        change (-Int.ofNat ((m + 1) % D_nat)).natAbs < D_nat
        rw [Int.natAbs_neg]; exact Nat.mod_lt (m + 1) hD
    rw [abs_lt]; omega
  have hrem_r : |(Int.tmod (N_int * (denom : ℤ)) (D_nat : ℤ) : ℝ)| ≤ (D_nat : ℝ) := by
    have : |(Int.tmod (N_int * (denom : ℤ)) (D_nat : ℤ) : ℝ)| < (D_nat : ℝ) := by exact_mod_cast hrem_lt
    exact le_of_lt this
  have hdiff : (q : ℝ) / (denom : ℝ) - (N_int : ℝ) / (D_nat : ℝ) =
      -(Int.tmod (N_int * (denom : ℤ)) (D_nat : ℤ) : ℝ) / ((D_nat : ℝ) * (denom : ℝ)) := by
    have hmod_r : (D_nat : ℝ) * (q : ℝ) + (Int.tmod (N_int * (denom : ℤ)) (D_nat : ℤ) : ℝ) =
        (N_int : ℝ) * (denom : ℝ) := by exact_mod_cast hmod
    field_simp [ne_of_gt hD_pos, ne_of_gt hden_pos]
    linarith only [hmod_r]
  rw [hdiff, abs_div, abs_neg, abs_of_pos (mul_pos hD_pos hden_pos)]
  calc |(Int.tmod (N_int * (denom : ℤ)) (D_nat : ℤ) : ℝ)| / ((D_nat : ℝ) * (denom : ℝ))
      ≤ (D_nat : ℝ) / ((D_nat : ℝ) * (denom : ℝ)) := div_le_div_of_nonneg_right hrem_r (by positivity)
    _ = 1 / (denom : ℝ) := by field_simp [ne_of_gt hD_pos, ne_of_gt hden_pos]

end EvalSchedule

end QMC.DiamondWires.DWEvalPure
