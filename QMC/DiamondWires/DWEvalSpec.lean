import Mathlib.Tactic
import QMC.DiamondWires.DWEvalPure

/-!
# End-to-End Pure Computable Network Threshold Evaluator & Error Bounds (`DWEvalSpec.lean`)

Defines the 100% computable (ZERO `Classical.choose`) end-to-end network evaluator `dwEvalNet`
for Stage 2 of the diamond-wires polynomial-time reduction, and proves:
1. Uniform qubit-count (`≤ dwMaxQubits`), segment-count, and `bondsAbsWeight` (`≤ dwMaxBondsWt`)
   bounds for every evaluated component (11 pair types, `N` isolated stars, and all connected
   Möbius subset evaluations `(S, T)` with `1 ≤ |S| ≤ k_cut`, `T ⊆ S`).
2. Exact invariance of diamond count `segsTotalDiamonds (subsetSegs lenEdges verts T)` across all
   `T ⊆ S`, yielding exact cancellation of the `100 * M` penalty shift in every nonempty Möbius
   coefficient `c_S`.
3. Master algebraic error bound (`dwEvalNet_error_bound`) showing that whenever every evaluated
   component satisfies the active-sector spectral gap `g = 1 / g_inv` and low-cluster spread
   `ε_low ≤ g / 8`, the rounded rational thresholds `(aSign, aNum, denom)` and
   `(bSign, bNum, denom)` approximate `4 * z'_exact + Λ_exact * (α + 1)` and
   `4 * z'_exact + Λ_exact * (β - 1)` with explicit inverse-exponential-in-`B_acc` + `1 / 2^{B_denom}`
   error, while every internal Newton–Schulz iterate satisfies the exact `2 * 2^{L_prec}` word
   bound required by `PolyRAM`.

- ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace QMC.DiamondWires.DWEvalSpec

open Matrix BigOperators Finset
open QMC.Preconditions.BDL QMC.QMA QMC.QMA.SpectralApprox QMC.QMA.Sec8MatRAM
open QMC.DiamondWires QMC.DiamondWires.DWCompEval QMC.DiamondWires.DWEvalPure
open QMC.DiamondWires.LatticeEmbedding QMC.DiamondWires.PathEncoding QMC.DiamondWires.PauliCluster

/-! ## Section 1: Pure Computable Network Evaluator `dwEvalNet` -/

/-- Wire diamond count for each `WireKind` code (`0 = path`, `1 = link`, `2 = contact`). -/
def wireLenOfKind (L h kind : ℕ) : ℕ :=
  if kind = 0 then L + 1
  else if kind = 1 then L + 2 * h
  else L + 3 * h

/-- Attach wire lengths `(u, v, m_e)` to a list of `(u, v, kind)` coarse edges. -/
def attachWireLens (L h : ℕ) (edges : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  edges.map fun e => (e.1, e.2.1, wireLenOfKind L h e.2.2)

/-- Duplicate-free list of endpoint vertices touched by an edge-index list `S`. -/
def subsetVerts (edges : List (ℕ × ℕ × ℕ)) (S : List ℕ) : List ℕ :=
  (S.flatMap fun eIdx =>
    let e := edges.getD eIdx (0, 0, 0)
    [e.1, e.2.1]).dedup

/-- Extract the subsequence of `xs` selected by bitmask `mask` (`i`-th element kept iff bit `i` is 1). -/
def subseqByMask {α : Type*} (xs : List α) (mask : ℕ) : List α :=
  let rec go (m : ℕ) : List α → List α
    | [] => []
    | x :: rest => if m % 2 = 1 then x :: go (m / 2) rest else go (m / 2) rest
  go mask xs

/-- Center degree of vertex `v` in edge list `edges` (`(u, v, tag)`). -/
def centerDeg (edges : List (ℕ × ℕ × ℕ)) (v : ℕ) : ℕ :=
  (edges.filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length

/-- Uniform upper bound on total diamonds in any evaluated component (pairs, stars, and `≤ k_cut`-edge subsets). -/
def dwMaxDiamonds (L h k_cut : ℕ) : ℕ :=
  max (L + 3 * h + 1 + 4 * (L / 2)) (3 * (k_cut + 1) * (L + 3 * h + 1))

/-- Uniform upper bound on total qubits in any evaluated component. -/
def dwMaxQubits (L h k_cut : ℕ) : ℕ :=
  max 2 (k_cut + 1) + 4 * dwMaxDiamonds L h k_cut

/-- Uniform upper bound on `bondsAbsWeight` in any evaluated component. -/
def dwMaxBondsWt (L h k_cut : ℕ) : ℕ :=
  104 * dwMaxDiamonds L h k_cut + max 5 (3 * (k_cut + 1))

/-- Uniform spectral schedule for evaluating all components of a network with `(L, h, k_cut, B_acc, g_inv)`. -/
abbrev dwSchedule (L h k_cut B_acc g_inv : ℕ) : DWSpectralSchedule :=
  mkSpectralSchedule (dwMaxQubits L h k_cut) (dwMaxBondsWt L h k_cut) B_acc g_inv

/-- Evaluate a single `(p, segs)` component under spectral schedule `sc`. -/
def evalSegsWith (sc : DWSpectralSchedule) (p : ℕ) (segs : List WireSeg) : ℤ × ℤ :=
  let S_b := 4 * sc.k_gap_b + sc.S₂_b
  let S_p := 4 * sc.k_gap_p + sc.S₂_p
  evalCompRaw sc.L_prec sc.p S_b S_p sc.T sc.M_nat sc.δ_int sc.τ_off_int
    (segsNumQubits p segs) (segsCompBonds p segs)

/-- Raw integer difference `trHP_raw - 4 * 2^{L_prec} * e0_raw` for an isolated pair `(m, d1, d2, halfLen)`.
    Represents `4 * 2^{2 L_prec} * F_f` (for odd `m`, ferromagnetic) or `12 * 2^{2 L_prec} * J`
    (for even `m`, antiferromagnetic). -/
def pairRawDiff (sc : DWSpectralSchedule) (m d1 d2 halfLen : ℕ) : ℤ :=
  let r := evalSegsWith sc 2 (pairSegs m d1 d2 halfLen)
  r.2 - 4 * (2 : ℤ) ^ sc.L_prec * r.1

/-- Signed Möbius contribution of one connected edge subset `S` scaled by `2^{2 L_prec + k_cut + 1}`.
    Notice the `100 * M` penalty shift cancels identically across `T ⊆ S` when `S ≠ []`. -/
def mobiusSubsetScaled (sc : DWSpectralSchedule) (k_cut : ℕ)
    (lenEdges : List (ℕ × ℕ × ℕ)) (S : List ℕ) : ℤ :=
  let verts := subsetVerts lenEdges S
  let p := verts.length
  ((List.range (2 ^ S.length)).map fun mask =>
    let T := subseqByMask S mask
    let sign : ℤ := if (S.length - T.length) % 2 = 0 then 1 else -1
    let r := evalSegsWith sc p (subsetSegs lenEdges verts T)
    sign * r.2 * (2 : ℤ) ^ (k_cut + 1 - p)).sum

/-- Scaled star contribution of center `v` (`p = 1`, `r_low = 2`) on denominator `2^{2 L_prec + k_cut + 1}`,
    including the exact `+100 * M_v` penalty restoration. -/
def starScaled (sc : DWSpectralSchedule) (k_cut : ℕ)
    (lenEdges : List (ℕ × ℕ × ℕ)) (v : ℕ) : ℤ :=
  let segs := subsetSegs lenEdges [v] []
  let r := evalSegsWith sc 1 segs
  let M_v := segsTotalDiamonds segs
  r.2 * (2 : ℤ) ^ k_cut + 100 * (M_v : ℤ) * (2 : ℤ) ^ (2 * sc.L_prec + k_cut + 1)

/-- Output bundle of `dwEvalNet`: raw numerators, denominator, and sign-magnitude rounded thresholds
    ready for `RoutingCompile.packStage3Payload`. -/
structure DWEvalOutput where
  aSign : Bool
  aNum : ℕ
  bSign : Bool
  bNum : ℕ
  denom : ℕ
  Z0_num : ℤ
  Fsum_num : ℤ
  linkDiff : ℤ
  contactDiff : ℤ
  N_a : ℤ
  N_b : ℤ
  D_tot : ℕ
deriving DecidableEq, Repr

/-- **End-to-End 100% Pure Computable Network Threshold Evaluator (`dwEvalNet`)**:
    Given `(nS, q, t, h, α, β, edges, k_cut, B_acc, g_inv, B_denom)` where `edges` encodes the
    coarse graph edges `(u, v, kind)` on `N = nS * tileSize q` centers (`s = 6*q - 5`, `L = 8*t + 2`),
    evaluates the 11 isolated pair types, `N` isolated stars, and connected Möbius terms up to
    size `k_cut`, and outputs exact rounded thresholds `(aSign, aNum, bSign, bNum, 2^{B_denom})`. -/
def dwEvalNet (nS q t h : ℕ) (α β : ℤ) (edges : List (ℕ × ℕ × ℕ))
    (k_cut B_acc g_inv B_denom : ℕ) : DWEvalOutput :=
  let N := nS * tileSize q
  let s := 6 * q - 5
  let L := 8 * t + 2
  let halfLen := L / 2
  let lenEdges := attachWireLens L h edges
  let sc := dwSchedule L h k_cut B_acc g_inv
  let pathDiff := fun d1 d2 => pairRawDiff sc (L + 1) d1 d2 halfLen
  let linkDiff := pairRawDiff sc (L + 2 * h) 2 2 halfLen
  let contactDiff := pairRawDiff sc (L + 3 * h) 3 3 halfLen
  let Fsum_num : ℤ :=
    ((edges.filter fun e => e.2.2 == 0).map fun e =>
      pathDiff (centerDeg edges e.1) (centerDeg edges e.2.1)).sum
  let Z0_stars : ℤ := ((List.range N).map (starScaled sc k_cut lenEdges)).sum
  let connSubsets := enumConnectedSubsets lenEdges k_cut
  let Z0_conn : ℤ := (connSubsets.map (mobiusSubsetScaled sc k_cut lenEdges)).sum
  let Z0_num : ℤ := Z0_stars + Z0_conn
  let D_tot : ℕ := 108 * s * s * 2 ^ (2 * sc.L_prec + k_cut + 2)
  let N_z0 : ℤ := 216 * (s : ℤ) * (s : ℤ) * Z0_num
  let N_F : ℤ := 27 * (s : ℤ) * (s : ℤ) * (2 : ℤ) ^ (k_cut + 2) * Fsum_num
  let N_J : ℤ := 9 * (s : ℤ) * ((s : ℤ) + 2) * (nS : ℤ) * (2 : ℤ) ^ (k_cut + 2) * linkDiff
  let N_Lam : ℤ := ((s : ℤ) + 2) * ((s : ℤ) + 2) * (2 : ℤ) ^ (k_cut + 2) * contactDiff
  let N_z' : ℤ := N_z0 - N_F - N_J
  let N_a : ℤ := N_z' + N_Lam * (α + 1)
  let N_b : ℤ := N_z' + N_Lam * (β - 1)
  let denom : ℕ := 2 ^ B_denom
  let q_a : ℤ := Int.tdiv (N_a * (denom : ℤ)) (D_tot : ℤ)
  let q_b : ℤ := Int.tdiv (N_b * (denom : ℤ)) (D_tot : ℤ)
  let aSM := intToSignMag q_a
  let bSM := intToSignMag q_b
  { aSign := aSM.1, aNum := aSM.2, bSign := bSM.1, bNum := bSM.2, denom,
    Z0_num, Fsum_num, linkDiff, contactDiff, N_a, N_b, D_tot }

/-! ## Section 2: Structural & Size Bounds for All Evaluated Components -/

lemma wireLenOfKind_bounds (L h kind : ℕ) (hL : 2 ≤ L) :
    2 ≤ wireLenOfKind L h kind ∧ wireLenOfKind L h kind ≤ L + 3 * h + 1 := by
  unfold wireLenOfKind
  split_ifs <;> omega

lemma attachWireLens_length (L h : ℕ) (edges : List (ℕ × ℕ × ℕ)) :
    (attachWireLens L h edges).length = edges.length :=
  List.length_map _

lemma attachWireLens_getElem (L h : ℕ) (edges : List (ℕ × ℕ × ℕ)) {i : ℕ} (hi : i < edges.length) :
    (attachWireLens L h edges)[i]'(by rw [attachWireLens_length]; exact hi) =
      ((edges[i]'hi).1, (edges[i]'hi).2.1, wireLenOfKind L h (edges[i]'hi).2.2) := by
  simp [attachWireLens]

lemma attachWireLens_deg (L h : ℕ) (edges : List (ℕ × ℕ × ℕ)) (v : ℕ) :
    centerDeg (attachWireLens L h edges) v = centerDeg edges v := by
  unfold centerDeg attachWireLens
  rw [List.filter_map, List.length_map]
  rfl

lemma subseqByMask_subset {α : Type*} (xs : List α) (mask : ℕ) :
    ∀ x ∈ subseqByMask xs mask, x ∈ xs := by
  unfold subseqByMask
  induction xs generalizing mask with
  | nil => intro x hx; simp [subseqByMask.go] at hx
  | cons a rest ih =>
    intro x hx
    simp only [subseqByMask.go] at hx
    split_ifs at hx
    · rcases List.mem_cons.mp hx with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (mask / 2) x hmem)
    · exact List.mem_cons_of_mem _ (ih (mask / 2) x hx)

lemma subseqByMask_nodup {α : Type*} {xs : List α} (hnd : xs.Nodup) (mask : ℕ) :
    (subseqByMask xs mask).Nodup := by
  unfold subseqByMask
  induction xs generalizing mask with
  | nil => simp [subseqByMask.go]
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [subseqByMask.go]
    split_ifs
    · rw [List.nodup_cons]
      exact ⟨fun hmem => hnd.1 (subseqByMask_subset rest (mask / 2) a hmem), ih hnd.2 (mask / 2)⟩
    · exact ih hnd.2 (mask / 2)

lemma subseqByMask_length_le {α : Type*} (xs : List α) (mask : ℕ) :
    (subseqByMask xs mask).length ≤ xs.length := by
  unfold subseqByMask
  induction xs generalizing mask with
  | nil => simp [subseqByMask.go]
  | cons a rest ih =>
    simp only [subseqByMask.go]
    split_ifs
    · simp only [List.length_cons]; have := ih (mask / 2); omega
    · simp only [List.length_cons]; have := ih (mask / 2); omega

/-- Alternating sign sum over all `mask ∈ [0, 2^{xs.length})` vanishes identically whenever `xs ≠ []`. -/
lemma subseqByMask_alt_sum_zero {α : Type*} {xs : List α} (hne : xs ≠ []) :
    ((List.range (2 ^ xs.length)).map fun mask =>
      (if (xs.length - (subseqByMask xs mask).length) % 2 = 0 then (1 : ℝ) else -1)).sum = 0 := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a rest =>
    set k := rest.length
    have hpow : 2 ^ (a :: rest).length = 2 * 2 ^ k := by
      simp only [List.length_cons, pow_succ, k]; ring
    rw [hpow]
    have hpair : ∀ n : ℕ, ∀ f : ℕ → ℝ,
        ((List.range (2 * n)).map f).sum =
        ((List.range n).map fun j => f (2 * j) + f (2 * j + 1)).sum := by
      intro n f
      induction n with
      | zero => simp
      | succ n ih =>
        have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
        rw [h2, List.range_succ, List.map_append, List.sum_append,
            List.range_succ, List.map_append, List.sum_append, ih,
            List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        ring
    rw [hpair (2 ^ k)]
    have hzero : ∀ j : ℕ,
        (if ((a :: rest).length - (subseqByMask (a :: rest) (2 * j)).length) % 2 = 0 then (1 : ℝ) else -1) +
        (if ((a :: rest).length - (subseqByMask (a :: rest) (2 * j + 1)).length) % 2 = 0 then (1 : ℝ) else -1) = 0 := by
      intro j
      have hev : subseqByMask (a :: rest) (2 * j) = subseqByMask rest j := by
        unfold subseqByMask; simp only [subseqByMask.go]
        have hm : (2 * j) % 2 = 0 := by omega
        have hd : (2 * j) / 2 = j := by omega
        simp [hm, hd]
      have hod : subseqByMask (a :: rest) (2 * j + 1) = a :: subseqByMask rest j := by
        unfold subseqByMask; simp only [subseqByMask.go]
        have hm : (2 * j + 1) % 2 = 1 := by omega
        have hd : (2 * j + 1) / 2 = j := by omega
        simp [hm, hd]
      rw [hev, hod]
      have hle := subseqByMask_length_le rest j
      simp only [List.length_cons]
      have hdiff : k + 1 - (subseqByMask rest j).length = (k - (subseqByMask rest j).length) + 1 := by
        dsimp only [k]; omega
      have hdiff2 : k + 1 - ((subseqByMask rest j).length + 1) = k - (subseqByMask rest j).length := by
        dsimp only [k]; omega
      change (if (k + 1 - (subseqByMask rest j).length) % 2 = 0 then (1 : ℝ) else -1) +
             (if (k + 1 - ((subseqByMask rest j).length + 1)) % 2 = 0 then (1 : ℝ) else -1) = 0
      rw [hdiff, hdiff2]
      by_cases hp : (k - (subseqByMask rest j).length) % 2 = 0
      · have hp1 : ((k - (subseqByMask rest j).length) + 1) % 2 ≠ 0 := by omega
        simp [hp, hp1]
      · have hp1 : ((k - (subseqByMask rest j).length) + 1) % 2 = 0 := by omega
        simp [hp, hp1]
    have hall : ((List.range (2 ^ k)).map fun j =>
        (if ((a :: rest).length - (subseqByMask (a :: rest) (2 * j)).length) % 2 = 0 then (1 : ℝ) else -1) +
        (if ((a :: rest).length - (subseqByMask (a :: rest) (2 * j + 1)).length) % 2 = 0 then (1 : ℝ) else -1)) =
        List.replicate (2 ^ k) (0 : ℝ) := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      exact hzero i
    rw [hall, List.sum_replicate, smul_zero]

private lemma idxOf?_isSome_of_mem {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ (l : List α) (a : α), a ∈ l ↔ (l.idxOf? a).isSome := by
  intro l a
  induction l with
  | nil => simp [List.idxOf?, List.findIdx?, List.findIdx?.go]
  | cons x rest ih =>
    simp only [List.mem_cons, List.idxOf?, List.findIdx?_cons]
    by_cases hxa : x == a
    · simp only [hxa, ↓reduceIte, Option.isSome_some, iff_true]
      exact Or.inl (eq_of_beq hxa).symm
    · simp only [hxa, Bool.false_eq_true, ↓reduceIte, Option.isSome_map]
      have hne : a ≠ x := fun h => hxa (by subst h; simp)
      simp only [hne, false_or]
      exact ih

private lemma list_flatMap_sum_congr {α : Type*} (l : List α) (f g : α → List ℕ)
    (h : ∀ x ∈ l, (f x).sum = (g x).sum) :
    (l.flatMap f).sum = (l.flatMap g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.sum_append]
    rw [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- Exact invariance of diamond count in `subsetSegs edges verts T` across every subset `T` whose
    edges have both endpoints in `verts`. -/
theorem segsTotalDiamonds_subsetSegs_eq {edges : List (ℕ × ℕ × ℕ)} {verts T : List ℕ}
    (hT_in : ∀ eIdx ∈ T, ∃ hlt : eIdx < edges.length,
      (edges[eIdx]'hlt).1 ∈ verts ∧ (edges[eIdx]'hlt).2.1 ∈ verts) :
    segsTotalDiamonds (subsetSegs edges verts T) = segsTotalDiamonds (subsetSegs edges verts []) := by
  unfold segsTotalDiamonds subsetSegs
  rw [List.map_flatMap, List.map_flatMap]
  refine list_flatMap_sum_congr (List.range edges.length) _ _ fun eIdx heIdx => ?_
  have hlt : eIdx < edges.length := List.mem_range.mp heIdx
  have hget : edges.getD eIdx (0, 0, 0) = edges[eIdx]'hlt := by
    simp [List.getD_eq_getElem?_getD, hlt]
  dsimp only
  rw [hget]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  by_cases hmem : T.contains eIdx = true
  · simp only [hmem, ↓reduceIte]
    have hTmem : eIdx ∈ T := List.contains_iff_mem.mp hmem
    obtain ⟨_, hu_mem, hv_mem⟩ := hT_in eIdx hTmem
    have hu_some : ∃ i, verts.idxOf? (edges[eIdx]'hlt).1 = some i :=
      Option.isSome_iff_exists.mp ((idxOf?_isSome_of_mem verts (edges[eIdx]'hlt).1).mp hu_mem)
    have hv_some : ∃ j, verts.idxOf? (edges[eIdx]'hlt).2.1 = some j :=
      Option.isSome_iff_exists.mp ((idxOf?_isSome_of_mem verts (edges[eIdx]'hlt).2.1).mp hv_mem)
    rcases hu_some with ⟨i, hi⟩
    rcases hv_some with ⟨j, hj⟩
    rw [hi, hj]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, WireSeg.len,
      List.singleton_append]
    have hadd := cutHalfLen_add (edges[eIdx]'hlt).2.2
    omega
  · simp only [hmem, Bool.false_eq_true, ↓reduceIte, List.map_append, List.sum_append]

/-- Helper: count segments and diamonds of `pairSegs m d1 d2 halfLen`. -/
lemma pairSegs_counts {m d1 d2 halfLen L h k_cut : ℕ}
    (hm : m ≤ L + 3 * h + 1) (hd1 : d1 ≤ 3) (hd2 : d2 ≤ 3) (hh : halfLen = L / 2) :
    (pairSegs m d1 d2 halfLen).length ≤ 5 ∧
    segsTotalDiamonds (pairSegs m d1 d2 halfLen) ≤ dwMaxDiamonds L h k_cut ∧
    segsNumQubits 2 (pairSegs m d1 d2 halfLen) ≤ dwMaxQubits L h k_cut ∧
    bondsAbsWeight (segsCompBonds 2 (pairSegs m d1 d2 halfLen)) ≤ dwMaxBondsWt L h k_cut := by
  have hlen : (pairSegs m d1 d2 halfLen).length = 1 + (d1 - 1) + (d2 - 1) := by
    unfold pairSegs; simp [List.length_replicate]; omega
  have hdiam : segsTotalDiamonds (pairSegs m d1 d2 halfLen) =
      m + (d1 - 1) * halfLen + (d2 - 1) * halfLen := by
    unfold segsTotalDiamonds pairSegs
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.map_replicate, List.sum_replicate, smul_eq_mul, WireSeg.len]
    omega
  have hdiam_le : segsTotalDiamonds (pairSegs m d1 d2 halfLen) ≤ dwMaxDiamonds L h k_cut := by
    rw [hdiam, hh]
    have h1 : m + (d1 - 1) * (L / 2) + (d2 - 1) * (L / 2) ≤ L + 3 * h + 1 + 4 * (L / 2) := by
      have ha : (d1 - 1) * (L / 2) ≤ 2 * (L / 2) := Nat.mul_le_mul_right _ (by omega)
      have hb : (d2 - 1) * (L / 2) ≤ 2 * (L / 2) := Nat.mul_le_mul_right _ (by omega)
      omega
    exact le_trans h1 (le_max_left _ _)
  have hq : segsNumQubits 2 (pairSegs m d1 d2 halfLen) ≤ dwMaxQubits L h k_cut := by
    unfold segsNumQubits dwMaxQubits
    have := le_max_left 2 (k_cut + 1)
    omega
  have hwt : bondsAbsWeight (segsCompBonds 2 (pairSegs m d1 d2 halfLen)) ≤ dwMaxBondsWt L h k_cut := by
    have hb := bondsAbsWeight_segsCompBonds_le 2 (pairSegs m d1 d2 halfLen)
    unfold dwMaxBondsWt
    have h5 := le_max_left 5 (3 * (k_cut + 1))
    omega
  exact ⟨by omega, hdiam_le, hq, hwt⟩

private lemma list_sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have hr := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

private lemma list_sum_map_swap {α β : Type*} (xs : List α) (ys : List β) (f : α → β → ℕ) :
    (xs.map fun a => (ys.map fun b => f a b).sum).sum =
    (ys.map fun b => (xs.map fun a => f a b).sum).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction ys with
    | nil => rfl
    | cons b rest ih => simp only [List.map_cons, List.sum_cons, zero_add]; exact ih
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hadd : ∀ (l : List β) (g₁ g₂ : β → ℕ),
        (l.map g₁).sum + (l.map g₂).sum = (l.map fun b => g₁ b + g₂ b).sum := by
      intro l g₁ g₂
      induction l with
      | nil => simp
      | cons b r ihr => simp only [List.map_cons, List.sum_cons]; omega
    exact hadd ys (fun b => f a b) (fun b => (rest.map fun x => f x b).sum)

private lemma filter_length_eq_sum_ite {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map fun x => if p x then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact ih
    · simp only [↓reduceIte, List.length_cons, ih]; omega

/-- Helper: bound segments, diamonds, qubits, and `bondsAbsWeight` of `subsetSegs lenEdges verts T`
    whenever `verts` is `Nodup`, `verts.length ≤ k_cut + 1`, every edge has distinct endpoints and
    length `≤ L + 3 * h + 1`, and every vertex has degree `≤ 3`. -/
theorem subsetSegs_counts {lenEdges : List (ℕ × ℕ × ℕ)} {verts T : List ℕ} {L h k_cut : ℕ}
    (hnd_v : verts.Nodup)
    (hp_le : verts.length ≤ k_cut + 1)
    (hdeg3 : ∀ v, (lenEdges.filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length ≤ 3)
    (he_ne : ∀ e ∈ lenEdges, e.1 ≠ e.2.1)
    (he_len : ∀ e ∈ lenEdges, e.2.2 ≤ L + 3 * h + 1) :
    (subsetSegs lenEdges verts T).length ≤ 3 * verts.length ∧
    segsTotalDiamonds (subsetSegs lenEdges verts T) ≤ 3 * verts.length * (L + 3 * h + 1) ∧
    segsNumQubits verts.length (subsetSegs lenEdges verts T) ≤ dwMaxQubits L h k_cut ∧
    bondsAbsWeight (segsCompBonds verts.length (subsetSegs lenEdges verts T)) ≤ dwMaxBondsWt L h k_cut := by
  have hseg_len_le : ∀ s ∈ subsetSegs lenEdges verts T, s.len ≤ L + 3 * h + 1 := by
    intro s hs
    unfold subsetSegs at hs
    rcases List.mem_flatMap.mp hs with ⟨eIdx, heIdx, hmem⟩
    have hlt : eIdx < lenEdges.length := List.mem_range.mp heIdx
    have hget : lenEdges.getD eIdx (0, 0, 0) = lenEdges[eIdx]'hlt := by
      simp [List.getD_eq_getElem?_getD, hlt]
    have hl := he_len (lenEdges[eIdx]'hlt) (List.getElem_mem hlt)
    rw [hget] at hmem
    split_ifs at hmem with hint
    · cases hu : verts.idxOf? (lenEdges[eIdx]'hlt).1 with
      | none => simp [hu] at hmem
      | some i =>
        cases hv : verts.idxOf? (lenEdges[eIdx]'hlt).2.1 with
        | none => simp [hu, hv] at hmem
        | some j =>
          simp only [hu, hv, List.mem_singleton] at hmem
          subst hmem; exact hl
    · simp only [List.mem_append] at hmem
      rcases hmem with h1 | h2
      · cases hu : verts.idxOf? (lenEdges[eIdx]'hlt).1 with
        | none => simp [hu] at h1
        | some i =>
          simp only [hu, List.mem_singleton] at h1
          subst h1; dsimp [WireSeg.len, cutHalfLen]; omega
      · cases hv : verts.idxOf? (lenEdges[eIdx]'hlt).2.1 with
        | none => simp [hv] at h2
        | some j =>
          simp only [hv, List.mem_singleton] at h2
          subst h2; dsimp [WireSeg.len, cutHalfLen]; omega
  let edgeSegs : ℕ → List WireSeg := fun eIdx =>
    let e := lenEdges.getD eIdx (0, 0, 0)
    let iu := verts.idxOf? e.1
    let iv := verts.idxOf? e.2.1
    if T.contains eIdx then
      match iu, iv with | some i, some j => [WireSeg.full i j e.2.2] | _, _ => []
    else
      (match iu with | some i => [WireSeg.half i (cutHalfLen e.2.2 true)] | none => []) ++
      (match iv with | some j => [WireSeg.half j (cutHalfLen e.2.2 false)] | none => [])
  have hper_edge : ∀ eIdx ∈ List.range lenEdges.length,
      (edgeSegs eIdx).length ≤
        (verts.map fun v => if (lenEdges.getD eIdx (0, 0, 0)).1 = v ∨
            (lenEdges.getD eIdx (0, 0, 0)).2.1 = v then 1 else 0).sum := by
    intro eIdx heIdx
    have hlt : eIdx < lenEdges.length := List.mem_range.mp heIdx
    have hget : lenEdges.getD eIdx (0, 0, 0) = lenEdges[eIdx]'hlt := by
      simp [List.getD_eq_getElem?_getD, hlt]
    set e := lenEdges.getD eIdx (0, 0, 0)
    have hne : e.1 ≠ e.2.1 := by rw [hget]; exact he_ne _ (List.getElem_mem hlt)
    have hind_mem : ∀ (a : ℕ), (verts.idxOf? a).isSome → a ∈ verts := fun a h =>
      (idxOf?_isSome_of_mem verts a).mpr h
    have hsum_ge_one : ∀ (a : ℕ), a ∈ verts → (e.1 = a ∨ e.2.1 = a) →
        1 ≤ (verts.map fun v => if e.1 = v ∨ e.2.1 = v then 1 else 0).sum := by
      intro a ha hdisj
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha, by simp [hdisj]⟩)
    have hsum_ge_two : ∀ (a b : ℕ), a ∈ verts → b ∈ verts → a ≠ b →
        (e.1 = a ∨ e.2.1 = a) → (e.1 = b ∨ e.2.1 = b) →
        2 ≤ (verts.map fun v => if e.1 = v ∨ e.2.1 = v then 1 else 0).sum := by
      intro a b ha hb hab hae hbe
      have haux : ∀ (l : List ℕ), l.Nodup → a ∈ l → b ∈ l → a ≠ b →
          2 ≤ (l.map fun v => if e.1 = v ∨ e.2.1 = v then 1 else 0).sum := by
        intro l hnd hal hbl hneab
        induction l with
        | nil => simp at hal
        | cons x rest ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hal with rfl | hal'
          · rcases List.mem_cons.mp hbl with rfl | hbl'
            · exact absurd rfl hneab
            · have hx1 : (if e.1 = a ∨ e.2.1 = a then 1 else 0) = 1 := by simp [hae]
              have hrest : 1 ≤ (rest.map fun v => if e.1 = v ∨ e.2.1 = v then 1 else 0).sum :=
                List.le_sum_of_mem (List.mem_map.mpr ⟨b, hbl', by simp [hbe]⟩)
              omega
          · rcases List.mem_cons.mp hbl with rfl | hbl'
            · have hx1 : (if e.1 = b ∨ e.2.1 = b then 1 else 0) = 1 := by simp [hbe]
              have hrest : 1 ≤ (rest.map fun v => if e.1 = v ∨ e.2.1 = v then 1 else 0).sum :=
                List.le_sum_of_mem (List.mem_map.mpr ⟨a, hal', by simp [hae]⟩)
              omega
            · have := ih hnd.2 hal' hbl'
              omega
      exact haux verts hnd_v ha hb hab
    dsimp only [edgeSegs]
    change (if T.contains eIdx then
        match verts.idxOf? e.1, verts.idxOf? e.2.1 with | some i, some j => [WireSeg.full i j e.2.2] | _, _ => []
      else
        (match verts.idxOf? e.1 with | some i => [WireSeg.half i (cutHalfLen e.2.2 true)] | none => []) ++
        (match verts.idxOf? e.2.1 with | some j => [WireSeg.half j (cutHalfLen e.2.2 false)] | none => [])).length ≤ _
    split_ifs
    · cases hu : verts.idxOf? e.1 with
      | none => simp
      | some i =>
        cases hv : verts.idxOf? e.2.1 with
        | none => simp
        | some j =>
          simp only [List.length_singleton]
          exact hsum_ge_one e.1 (hind_mem e.1 (by simp [hu])) (Or.inl rfl)
    · cases hu : verts.idxOf? e.1 with
      | none =>
        cases hv : verts.idxOf? e.2.1 with
        | none => simp
        | some j =>
          simp only [List.nil_append, List.length_singleton]
          exact hsum_ge_one e.2.1 (hind_mem e.2.1 (by simp [hv])) (Or.inr rfl)
      | some i =>
        cases hv : verts.idxOf? e.2.1 with
        | none =>
          simp only [List.append_nil, List.length_singleton]
          exact hsum_ge_one e.1 (hind_mem e.1 (by simp [hu])) (Or.inl rfl)
        | some j =>
          simp only [List.length_append, List.length_singleton]
          exact hsum_ge_two e.1 e.2.1 (hind_mem e.1 (by simp [hu])) (hind_mem e.2.1 (by simp [hv]))
            hne (Or.inl rfl) (Or.inr rfl)
  have hlen_le : (subsetSegs lenEdges verts T).length ≤ 3 * verts.length := by
    have hfl : (subsetSegs lenEdges verts T).length =
        ((List.range lenEdges.length).map fun eIdx => (edgeSegs eIdx).length).sum := by
      unfold subsetSegs; rw [List.length_flatMap]; rfl
    rw [hfl]
    calc ((List.range lenEdges.length).map fun eIdx => (edgeSegs eIdx).length).sum
        ≤ ((List.range lenEdges.length).map fun eIdx =>
            (verts.map fun v => if (lenEdges.getD eIdx (0, 0, 0)).1 = v ∨
                (lenEdges.getD eIdx (0, 0, 0)).2.1 = v then 1 else 0).sum).sum :=
          list_sum_map_le _ _ _ hper_edge
      _ = (verts.map fun v => ((List.range lenEdges.length).map fun eIdx =>
            if (lenEdges.getD eIdx (0, 0, 0)).1 = v ∨
                (lenEdges.getD eIdx (0, 0, 0)).2.1 = v then 1 else 0).sum).sum :=
          list_sum_map_swap _ _ _
      _ = (verts.map fun v => (lenEdges.filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length).sum := by
          congr 1
          refine List.map_congr_left fun v _ => ?_
          rw [filter_length_eq_sum_ite]
          have hmap : (List.range lenEdges.length).map (fun eIdx => lenEdges.getD eIdx (0, 0, 0)) = lenEdges := by
            apply List.ext_getElem (by simp)
            intro i hi h2
            simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem h2, Option.getD_some]
          conv_rhs => rw [← hmap]
          rw [List.map_map]
          congr 1
          refine List.map_congr_left fun eIdx _ => by simp
      _ ≤ (verts.map fun _ => 3).sum := list_sum_map_le _ _ _ (fun v _ => hdeg3 v)
      _ = 3 * verts.length := by rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
  have hdiam_le : segsTotalDiamonds (subsetSegs lenEdges verts T) ≤ 3 * verts.length * (L + 3 * h + 1) := by
    unfold segsTotalDiamonds
    calc ((subsetSegs lenEdges verts T).map WireSeg.len).sum
        ≤ ((subsetSegs lenEdges verts T).map fun _ => L + 3 * h + 1).sum :=
          list_sum_map_le _ _ _ hseg_len_le
      _ = (subsetSegs lenEdges verts T).length * (L + 3 * h + 1) := by
          rw [List.map_const', List.sum_replicate, smul_eq_mul]
      _ ≤ 3 * verts.length * (L + 3 * h + 1) := Nat.mul_le_mul_right _ hlen_le
  have hdiam_max : segsTotalDiamonds (subsetSegs lenEdges verts T) ≤ dwMaxDiamonds L h k_cut := by
    have h1 : 3 * verts.length * (L + 3 * h + 1) ≤ 3 * (k_cut + 1) * (L + 3 * h + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hp_le)
    exact le_trans (le_trans hdiam_le h1) (le_max_right _ _)
  have hq : segsNumQubits verts.length (subsetSegs lenEdges verts T) ≤ dwMaxQubits L h k_cut := by
    unfold segsNumQubits dwMaxQubits
    have h1 : verts.length ≤ max 2 (k_cut + 1) := le_trans hp_le (le_max_right _ _)
    omega
  have hwt : bondsAbsWeight (segsCompBonds verts.length (subsetSegs lenEdges verts T)) ≤ dwMaxBondsWt L h k_cut := by
    have hb := bondsAbsWeight_segsCompBonds_le verts.length (subsetSegs lenEdges verts T)
    unfold dwMaxBondsWt
    have h1 : 3 * verts.length ≤ max 5 (3 * (k_cut + 1)) :=
      le_trans (Nat.mul_le_mul_left 3 hp_le) (le_max_right _ _)
    omega
  exact ⟨hlen_le, hdiam_le, hq, hwt⟩

/-- Every connected subset `S ∈ enumConnectedSubsets lenEdges k_cut` has `1 ≤ S.length ≤ k_cut`,
    `subsetVerts lenEdges S` is `Nodup`, `(subsetVerts lenEdges S).length ≤ k_cut + 1`,
    and every `eIdx ∈ subseqByMask S mask` has `eIdx < lenEdges.length` with both endpoints in
    `subsetVerts lenEdges S`. -/
theorem enumConnectedSubsets_verts_spec {lenEdges : List (ℕ × ℕ × ℕ)} {k_cut : ℕ}
    {S : List ℕ} (hS : S ∈ enumConnectedSubsets lenEdges k_cut) :
    S ≠ [] ∧ S.length ≤ k_cut ∧
    (subsetVerts lenEdges S).Nodup ∧
    (subsetVerts lenEdges S).length ≤ k_cut + 1 ∧
    (∀ mask, ∀ eIdx ∈ subseqByMask S mask, ∃ hlt : eIdx < lenEdges.length,
      (lenEdges[eIdx]'hlt).1 ∈ subsetVerts lenEdges S ∧
      (lenEdges[eIdx]'hlt).2.1 ∈ subsetVerts lenEdges S) := by
  -- Unpack `S ∈ connLayerAtRoot lenEdges root r` (`r < k_cut`) from `enumConnectedSubsets`:
  unfold enumConnectedSubsets enumConnectedAtRoot at hS
  rcases List.mem_flatMap.mp hS with ⟨root, hroot_mem, hS_at⟩
  rcases List.mem_flatMap.mp hS_at with ⟨r, hr_mem, hS_lay⟩
  have hroot_lt : root < lenEdges.length := List.mem_range.mp hroot_mem
  have hr_lt : r < k_cut := List.mem_range.mp hr_mem
  obtain ⟨hlenS, hpwS, _, hlt_all, hconn⟩ :=
    (enumConnectedAtRoot_spec lenEdges k_cut root hroot_lt).1 r S hS_lay
  have hne : S ≠ [] := by intro h; subst h; simp at hlenS
  have hndS : S.Nodup := hpwS.imp (fun {a b} h => Nat.ne_of_lt h)
  have hnd_v : (subsetVerts lenEdges S).Nodup := by
    unfold subsetVerts; exact List.nodup_dedup _
  -- Connect `(subsetVerts lenEdges S).length` to `(F.biUnion (edgeEndpoints lenEdges)).card`
  -- where `F = edgeListToFinset lenEdges S` satisfies `EdgeSetConnected (edgeEndpoints lenEdges) F`:
  set F : Finset (Fin lenEdges.length) := edgeListToFinset lenEdges S
  have hcardF : F.card = S.length := by
    have hbij : F = (S.attach.map fun ⟨i, hi⟩ => (⟨i, hlt_all i hi⟩ : Fin lenEdges.length)).toFinset := by
      ext e
      simp only [F, edgeListToFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      constructor
      · intro he; exact ⟨e.val, he, Fin.eta e _⟩
      · rintro ⟨i, hi, rfl⟩; exact hi
    have hnd_map : (S.attach.map fun ⟨i, hi⟩ => (⟨i, hlt_all i hi⟩ : Fin lenEdges.length)).Nodup := by
      rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr hndS)]
      intro a _ b _ heq
      exact Subtype.ext (congrArg Fin.val heq)
    rw [hbij, List.toFinset_card_of_nodup hnd_map, List.length_map, List.length_attach]
  have hverts_eq : (subsetVerts lenEdges S).length = (F.biUnion (edgeEndpoints lenEdges)).card := by
    have hfeq : (subsetVerts lenEdges S).toFinset = F.biUnion (edgeEndpoints lenEdges) := by
      ext v
      simp only [List.mem_toFinset, subsetVerts, List.mem_dedup, List.mem_flatMap, Finset.mem_biUnion,
        F, edgeListToFinset, Finset.mem_filter, Finset.mem_univ, true_and, edgeEndpoints]
      constructor
      · rintro ⟨i, hiS, hvi⟩
        have hi : i < lenEdges.length := hlt_all i hiS
        have hget : lenEdges.getD i (0, 0, 0) = lenEdges[i]'hi := by
          simp [List.getD_eq_getElem?_getD, hi]
        rw [hget] at hvi
        refine ⟨⟨i, hi⟩, hiS, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        simpa using hvi
      · rintro ⟨e, heS, hve⟩
        refine ⟨e.val, heS, ?_⟩
        have hget : lenEdges.getD e.val (0, 0, 0) = lenEdges[e.val]'e.isLt := by
          simp [List.getD_eq_getElem?_getD, e.isLt]
        rw [hget]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hve
        simpa using hve
    rw [← List.toFinset_card_of_nodup hnd_v, hfeq]
  have hcard_le : (subsetVerts lenEdges S).length ≤ S.length + 1 := by
    rw [hverts_eq, ← hcardF]
    have hind : ∀ m : ℕ, ∀ G : Finset (Fin lenEdges.length), G.card = m →
        EdgeSetConnected (edgeEndpoints lenEdges) G →
        (G.biUnion (edgeEndpoints lenEdges)).card ≤ G.card + 1 := by
      intro m
      induction m with
      | zero =>
        intro G hG hc
        exact absurd (Finset.card_eq_zero.mp hG) (Finset.nonempty_iff_ne_empty.mp hc.1)
      | succ m ih =>
        intro G hG hc
        by_cases hm0 : m = 0
        · subst hm0
          obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hG
          rw [Finset.singleton_biUnion, Finset.card_singleton]
          unfold edgeEndpoints
          exact Finset.card_le_two
        · obtain ⟨r0, hr0⟩ := hc.1
          obtain ⟨e, heG, _, hc_er, f, hf_er, htouch⟩ :=
            exists_removable_edge_of_connected (edgeEndpoints lenEdges) (fun _ => Finset.insert_nonempty _ _)
              hc hr0 (by omega)
          have hcard_er : (G.erase e).card = m := by
            rw [Finset.card_erase_of_mem heG, hG]; omega
          have hih := ih (G.erase e) hcard_er hc_er
          obtain ⟨w, hwe', hwf'⟩ := Finset.not_disjoint_iff.mp htouch
          have hw_in : w ∈ (G.erase e).biUnion (edgeEndpoints lenEdges) :=
            Finset.mem_biUnion.mpr ⟨f, hf_er, hwf'⟩
          have hunion : G.biUnion (edgeEndpoints lenEdges) =
              (G.erase e).biUnion (edgeEndpoints lenEdges) ∪ edgeEndpoints lenEdges e := by
            conv_lhs => rw [← Finset.insert_erase heG]
            rw [Finset.biUnion_insert, Finset.union_comm]
          rw [hunion]
          have he_eq : edgeEndpoints lenEdges e =
              {(lenEdges[e.val]'e.isLt).1, (lenEdges[e.val]'e.isLt).2.1} := rfl
          rw [he_eq] at hwe' ⊢
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwe'
          have hstep : ((G.erase e).biUnion (edgeEndpoints lenEdges) ∪
              {(lenEdges[e.val]'e.isLt).1, (lenEdges[e.val]'e.isLt).2.1}).card ≤
              ((G.erase e).biUnion (edgeEndpoints lenEdges)).card + 1 := by
            rcases hwe' with rfl | rfl
            · have hsub : (G.erase e).biUnion (edgeEndpoints lenEdges) ∪
                  {(lenEdges[e.val]'e.isLt).1, (lenEdges[e.val]'e.isLt).2.1} ⊆
                  insert (lenEdges[e.val]'e.isLt).2.1 ((G.erase e).biUnion (edgeEndpoints lenEdges)) := by
                intro x hx
                simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                rcases hx with hx | rfl | rfl
                · exact Or.inr hx
                · exact Or.inr hw_in
                · exact Or.inl rfl
              exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
            · have hsub : (G.erase e).biUnion (edgeEndpoints lenEdges) ∪
                  {(lenEdges[e.val]'e.isLt).1, (lenEdges[e.val]'e.isLt).2.1} ⊆
                  insert (lenEdges[e.val]'e.isLt).1 ((G.erase e).biUnion (edgeEndpoints lenEdges)) := by
                intro x hx
                simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                rcases hx with hx | rfl | rfl
                · exact Or.inr hx
                · exact Or.inl rfl
                · exact Or.inr hw_in
              exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          omega
    exact hind F.card F rfl hconn
  refine ⟨hne, by omega, hnd_v, by omega, fun mask eIdx he => ?_⟩
  have heS : eIdx ∈ S := subseqByMask_subset S mask eIdx he
  have hlt : eIdx < lenEdges.length := hlt_all eIdx heS
  have hget : lenEdges.getD eIdx (0, 0, 0) = lenEdges[eIdx]'hlt := by
    simp [List.getD_eq_getElem?_getD, hlt]
  refine ⟨hlt, ?_, ?_⟩
  · unfold subsetVerts
    rw [List.mem_dedup, List.mem_flatMap]
    exact ⟨eIdx, heS, by rw [hget]; simp⟩
  · unfold subsetVerts
    rw [List.mem_dedup, List.mem_flatMap]
    exact ⟨eIdx, heS, by rw [hget]; simp⟩

/-! ## Section 3: Master Algebraic Error Bound & `nsIter` Bounds (`dwEvalNet_error_bound`) -/

/-- Spectral gap & low-cluster specification for a single diamond-wire component `(p, segs)`
    with `r_low = 2^p`, gap `1 / g_inv`, ground energy `E₀`, and low-cluster mean `z_bar`. -/
def CompSpectralSpec (p : ℕ) (segs : List WireSeg) (hvalid : ValidSegs p segs)
    (g_inv : ℕ) (E₀ z_bar : ℝ) : Prop :=
  let C := componentOfSegs p segs hvalid
  ∃ (d_act : ℕ) (_hd_act : 0 < d_act) (V : Matrix (Fin (2 ^ segsNumQubits p segs)) (Fin d_act) ℂ)
    (_hV : Vᴴ * V = 1)
    (_hV_range : ∀ w, C.IsAllActive w ↔ ∃ u, V *ᵥ u = w)
    (ε_low : ℝ),
    0 ≤ ε_low ∧ ε_low ≤ (1 : ℝ) / (8 * (g_inv : ℝ)) ∧
    let H_act := Vᴴ * C.ham * V
    let hAct : H_act.IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        C.ham_isHermitian.eq, ← Matrix.mul_assoc]
    matGroundEnergy H_act = E₀ ∧
    ((spectralProj hAct (E₀ + ((1 : ℝ) / (g_inv : ℝ)) / 2) * H_act).trace).re / ((2 ^ p : ℕ) : ℝ) = z_bar ∧
    (∀ j : Fin d_act, hAct.eigenvalues j ≤ E₀ + ε_low ∨ E₀ + (1 : ℝ) / (g_inv : ℝ) ≤ hAct.eigenvalues j) ∧
    ((spectralProj hAct (E₀ + ((1 : ℝ) / (g_inv : ℝ)) / 2)).trace).re = ((2 ^ p : ℕ) : ℝ)

section
attribute [local irreducible] evalCompRaw intMatOfBonds bisectStep nsIter mkSpectralSchedule

private lemma evalCompRaw_of_abstract_comp
    {n d_act L h k_cut B_acc g_inv p M : ℕ} {bonds : List (ℕ × ℕ × ℤ)}
    (hd_act : 0 < d_act) (C : DWComponent n)
    (V : Matrix (Fin (2 ^ n)) (Fin d_act) ℂ) (hV : Vᴴ * V = 1)
    (hV_range : ∀ w, C.IsAllActive w ↔ ∃ u, V *ᵥ u = w)
    (hcb : C.compBonds = bonds) (hM_eq : C.numDiamonds = M)
    (hq : n ≤ dwMaxQubits L h k_cut) (hwt : bondsAbsWeight bonds ≤ dwMaxBondsWt L h k_cut)
    (hginv : 1 ≤ g_inv) {ε_low E₀ z_bar : ℝ}
    (hε_nn : 0 ≤ ε_low) (hε_le : ε_low ≤ (1 : ℝ) / (8 * (g_inv : ℝ)))
    (hH_act :
      let H_act := Vᴴ * C.ham * V
      let hAct : H_act.IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          C.ham_isHermitian.eq, ← Matrix.mul_assoc]
      matGroundEnergy H_act = E₀ ∧
      ((spectralProj hAct (E₀ + ((1 : ℝ) / (g_inv : ℝ)) / 2) * H_act).trace).re / ((2 ^ p : ℕ) : ℝ) = z_bar ∧
      (∀ j : Fin d_act, hAct.eigenvalues j ≤ E₀ + ε_low ∨ E₀ + (1 : ℝ) / (g_inv : ℝ) ≤ hAct.eigenvalues j) ∧
      ((spectralProj hAct (E₀ + ((1 : ℝ) / (g_inv : ℝ)) / 2)).trace).re = ((2 ^ p : ℕ) : ℝ)) :
    let sc := dwSchedule L h k_cut B_acc g_inv
    let S_b := 4 * sc.k_gap_b + sc.S₂_b
    let S_p := 4 * sc.k_gap_p + sc.S₂_p
    let res := evalCompRaw sc.L_prec sc.p S_b S_p sc.T sc.M_nat sc.δ_int sc.τ_off_int n bonds
    |((res.1 : ℝ) / (2 : ℝ) ^ sc.L_prec) - (4 * E₀ - 100 * (M : ℝ))| ≤ (2 : ℝ)⁻¹ ^ B_acc ∧
    |((res.2 : ℝ) / ((2 : ℝ) ^ (2 * sc.L_prec) * ((2 ^ p : ℕ) : ℝ))) - (4 * z_bar - 100 * (M : ℝ))| ≤
      (2 : ℝ)⁻¹ ^ B_acc ∧
    (∀ t < sc.T,
      let H_int := intMatOfBonds sc.L_prec n bonds
      let br := (bisectStep sc.L_prec sc.p S_b sc.δ_int H_int)^[t]
        (-((sc.M_nat : ℤ) * (2 : ℤ) ^ sc.L_prec), (sc.M_nat : ℤ) * (2 : ℤ) ^ sc.L_prec)
      let mid := div2Pow (br.1 + br.2) 1
      ∀ j ≤ S_b, ∀ i k : Fin (2 ^ n),
        (nsIter sc.L_prec j (intMatShift sc.p (intMatSub H_int (intMatScalar (2 ^ n) mid))) i k).natAbs ≤
          2 * 2 ^ sc.L_prec) ∧
    (let H_int := intMatOfBonds sc.L_prec n bonds
     ∀ j ≤ S_p, ∀ i k : Fin (2 ^ n),
       (nsIter sc.L_prec j (intMatShift sc.p (intMatSub H_int (intMatScalar (2 ^ n) (res.1 + sc.τ_off_int)))) i k).natAbs ≤
         2 * 2 ^ sc.L_prec) := by
  subst hcb; subst hM_eq
  rcases hH_act with ⟨hE0, hz, heig, htr⟩
  have hAct_spec :
      let H_act := Vᴴ * C.ham * V
      let hAct : H_act.IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          C.ham_isHermitian.eq, ← Matrix.mul_assoc]
      (∀ j : Fin d_act, hAct.eigenvalues j ≤ matGroundEnergy H_act + ε_low ∨
        matGroundEnergy H_act + (1 : ℝ) / (g_inv : ℝ) ≤ hAct.eigenvalues j) ∧
      ((spectralProj hAct (matGroundEnergy H_act + ((1 : ℝ) / (g_inv : ℝ)) / 2)).trace).re = ((2 ^ p : ℕ) : ℝ) := by
    refine ⟨fun j => by rw [hE0]; exact heig j, by rw [hE0]; exact htr⟩
  have hmk := mkSpectralSchedule_spec (B_acc := B_acc) hd_act C V hV hV_range hq hwt hginv (Nat.two_pow_pos p)
    hε_nn hε_le hAct_spec
  refine ⟨?_, ?_, hmk.2.2.1, hmk.2.2.2⟩
  · have h1 := hmk.1; rwa [hE0] at h1
  · have h2 := hmk.2.1; rwa [hE0, hz] at h2

/-- Apply `mkSpectralSchedule_spec` directly to any `CompSpectralSpec` component under `dwSchedule`. -/
theorem evalSegsWith_spec_of_comp {p L h k_cut B_acc g_inv : ℕ}
    {segs : List WireSeg} (hvalid : ValidSegs p segs)
    (hq : segsNumQubits p segs ≤ dwMaxQubits L h k_cut)
    (hwt : bondsAbsWeight (segsCompBonds p segs) ≤ dwMaxBondsWt L h k_cut)
    (hginv : 1 ≤ g_inv) {E₀ z_bar : ℝ}
    (hspec : CompSpectralSpec p segs hvalid g_inv E₀ z_bar) :
    let sc := dwSchedule L h k_cut B_acc g_inv
    let S_b := 4 * sc.k_gap_b + sc.S₂_b
    let S_p := 4 * sc.k_gap_p + sc.S₂_p
    let res := evalSegsWith sc p segs
    let M := segsTotalDiamonds segs
    |((res.1 : ℝ) / (2 : ℝ) ^ sc.L_prec) - (4 * E₀ - 100 * (M : ℝ))| ≤ (2 : ℝ)⁻¹ ^ B_acc ∧
    |((res.2 : ℝ) / ((2 : ℝ) ^ (2 * sc.L_prec) * ((2 ^ p : ℕ) : ℝ))) - (4 * z_bar - 100 * (M : ℝ))| ≤
      (2 : ℝ)⁻¹ ^ B_acc ∧
    (∀ t < sc.T,
      let H_int := intMatOfBonds sc.L_prec (segsNumQubits p segs) (segsCompBonds p segs)
      let br := (bisectStep sc.L_prec sc.p S_b sc.δ_int H_int)^[t]
        (-((sc.M_nat : ℤ) * (2 : ℤ) ^ sc.L_prec), (sc.M_nat : ℤ) * (2 : ℤ) ^ sc.L_prec)
      let mid := div2Pow (br.1 + br.2) 1
      ∀ j ≤ S_b, ∀ i k : Fin (2 ^ segsNumQubits p segs),
        (nsIter sc.L_prec j (intMatShift sc.p (intMatSub H_int (intMatScalar (2 ^ segsNumQubits p segs) mid))) i k).natAbs ≤
          2 * 2 ^ sc.L_prec) ∧
    (let H_int := intMatOfBonds sc.L_prec (segsNumQubits p segs) (segsCompBonds p segs)
     ∀ j ≤ S_p, ∀ i k : Fin (2 ^ segsNumQubits p segs),
       (nsIter sc.L_prec j (intMatShift sc.p (intMatSub H_int (intMatScalar (2 ^ segsNumQubits p segs) (res.1 + sc.τ_off_int)))) i k).natAbs ≤
         2 * 2 ^ sc.L_prec) := by
  rcases hspec with ⟨d_act, hd_act, V, hV, hV_range, ε_low, hε_nn, hε_le, hH_act⟩
  exact evalCompRaw_of_abstract_comp hd_act (componentOfSegs p segs hvalid) V hV hV_range
    (componentOfSegs_compBonds p segs hvalid) rfl hq hwt hginv hε_nn hε_le hH_act

end

private lemma abs_sum_list_sub_le {α : Type*} (l : List α) (f g : α → ℝ) (b : α → ℝ)
    (h : ∀ x ∈ l, |f x - g x| ≤ b x) :
    |(l.map f).sum - (l.map g).sum| ≤ (l.map b).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hsplit : (f a + (rest.map f).sum) - (g a + (rest.map g).sum) =
        (f a - g a) + ((rest.map f).sum - (rest.map g).sum) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add (h a List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- Extract ferromagnetic (`E_t ≤ E_s`) or antiferromagnetic (`E_s ≤ E_t`) pair coupling error
    directly from `pairRawDiff` and `evalSegsWith_spec_of_comp`. -/
lemma pairRawDiff_error {m d1 d2 L h k_cut B_acc g_inv : ℕ}
    (hm1 : 1 ≤ m) (hm_le : m ≤ L + 3 * h + 1) (hd1 : d1 ≤ 3) (hd2 : d2 ≤ 3)
    (hL : 2 ≤ L) (hginv : 1 ≤ g_inv) {E_s E_t : ℝ}
    (hspec : CompSpectralSpec 2 (pairSegs m d1 d2 (L / 2))
      (pairSegs_valid hm1 (by omega)) g_inv (min E_s E_t) ((E_s + 3 * E_t) / 4)) :
    let sc := dwSchedule L h k_cut B_acc g_inv
    let diff := pairRawDiff sc m d1 d2 (L / 2)
    (0 ≤ E_t - E_s → |(diff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec)) - (E_t - E_s)| ≤
      (2 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ B_acc) ∧
    (E_t - E_s ≤ 0 → |(diff : ℝ) / (4 * (2 : ℝ) ^ (2 * sc.L_prec)) - (E_s - E_t)| ≤
      2 * (2 : ℝ)⁻¹ ^ B_acc) := by
  intro sc diff
  have hcnt := pairSegs_counts (L := L) (h := h) (k_cut := k_cut) hm_le hd1 hd2 rfl
  have hev := evalSegsWith_spec_of_comp (L := L) (h := h) (k_cut := k_cut) (B_acc := B_acc)
    (pairSegs_valid hm1 (by omega)) hcnt.2.2.1 hcnt.2.2.2 hginv hspec
  set r := evalSegsWith sc 2 (pairSegs m d1 d2 (L / 2))
  set e0_r : ℝ := (r.1 : ℝ) / (2 : ℝ) ^ sc.L_prec
  set tr4_r : ℝ := (r.2 : ℝ) / ((2 : ℝ) ^ (2 * sc.L_prec) * ((2 ^ 2 : ℕ) : ℝ))
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ sc.L_prec := by positivity
  have h22L_eq : (2 : ℝ) ^ (2 * sc.L_prec) = (2 : ℝ) ^ sc.L_prec * (2 : ℝ) ^ sc.L_prec := by
    rw [two_mul, pow_add]
  have hdiff4 : (diff : ℝ) / (4 * (2 : ℝ) ^ (2 * sc.L_prec)) = tr4_r - e0_r := by
    dsimp only [diff, pairRawDiff, tr4_r, e0_r, r]
    push_cast
    rw [h22L_eq]
    field_simp [ne_of_gt h2L_pos]
  have hdiff12 : (diff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec)) = (tr4_r - e0_r) / 3 := by
    rw [← hdiff4]; ring
  have hpair := evalPairCoupling_bounds hev.1 hev.2.1
  constructor
  · intro hge
    rw [hdiff12]
    have h1 := hpair.1 hge
    have h2 : ((2 : ℝ)⁻¹ ^ B_acc + (2 : ℝ)⁻¹ ^ B_acc) / 3 = (2 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ B_acc := by ring
    rwa [h2] at h1
  · intro hle
    rw [hdiff4]
    have h1 := hpair.2 hle
    have hneg : |(tr4_r - e0_r) - (E_s - E_t)| = |(e0_r - tr4_r) - (E_t - E_s)| := by
      rw [← abs_neg]; congr 1; ring
    rw [hneg]
    have h2 : (2 : ℝ)⁻¹ ^ B_acc + (2 : ℝ)⁻¹ ^ B_acc = 2 * (2 : ℝ)⁻¹ ^ B_acc := by ring
    rwa [h2] at h1

private lemma attachWireLens_valid {L h : ℕ} (hL : 2 ≤ L) {edges : List (ℕ × ℕ × ℕ)}
    (he_ne : ∀ e ∈ edges, e.1 ≠ e.2.1) :
    ∀ e ∈ attachWireLens L h edges, e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2 := by
  intro e he
  unfold attachWireLens at he
  rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
  exact ⟨he_ne e0 he0, (wireLenOfKind_bounds L h e0.2.2 hL).1⟩

/-- **Master End-to-End Pure Threshold Approximation Theorem (`dwEvalNet_error_bound`)**:
    Under the uniform active-sector spectral gap `g = 1 / g_inv` and low-cluster spread `≤ g / 8`
    for all 11 isolated pair types, all `N` isolated stars, and all connected Möbius subset
    evaluations `(S, T)`, `dwEvalNet` produces rounded rational thresholds `(aSign, aNum, denom)`
    and `(bSign, bNum, denom)` approximating `4 * z'_exact + Λ_exact * (α + 1)` and
    `4 * z'_exact + Λ_exact * (β - 1)` within explicit inverse-exponential-in-`B_acc` + `1 / 2^{B_denom}`
    error! -/
theorem dwEvalNet_error_bound
    (nS q t h k_cut B_acc g_inv B_denom : ℕ) (α β : ℤ) (edges : List (ℕ × ℕ × ℕ))
    (hq : 2 ≤ q) (ht : 12 ≤ t) (hginv : 1 ≤ g_inv)
    (he_valid : ∀ e ∈ edges, e.1 < nS * tileSize q ∧ e.2.1 < nS * tileSize q ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)
    (hdeg3 : ∀ v, centerDeg edges v ≤ 3)
    -- Exact pair energies `(E_s, E_t)`:
    (pathEs pathEt : ℕ → ℕ → ℝ)
    (hpath_ferro : ∀ d1 d2, 1 ≤ d1 → d1 ≤ 3 → 1 ≤ d2 → d2 ≤ 3 → pathEt d1 d2 ≤ pathEs d1 d2)
    (hpath_spec : ∀ d1 d2, 1 ≤ d1 → d1 ≤ 3 → 1 ≤ d2 → d2 ≤ 3 →
      CompSpectralSpec 2 (pairSegs (8 * t + 3) d1 d2 ((8 * t + 2) / 2))
        (pairSegs_valid (by omega) (by omega)) g_inv
        (min (pathEs d1 d2) (pathEt d1 d2)) ((pathEs d1 d2 + 3 * pathEt d1 d2) / 4))
    (linkEs linkEt : ℝ) (hlink_af : linkEs ≤ linkEt)
    (hlink_spec : CompSpectralSpec 2 (pairSegs (8 * t + 2 + 2 * h) 2 2 ((8 * t + 2) / 2))
      (pairSegs_valid (by omega) (by omega)) g_inv
      (min linkEs linkEt) ((linkEs + 3 * linkEt) / 4))
    (contEs contEt : ℝ) (hcont_af : contEs ≤ contEt)
    (hcont_spec : CompSpectralSpec 2 (pairSegs (8 * t + 2 + 3 * h) 3 3 ((8 * t + 2) / 2))
      (pairSegs_valid (by omega) (by omega)) g_inv
      (min contEs contEt) ((contEs + 3 * contEt) / 4))
    -- Exact star and connected-subset low-energy means:
    (z_star : ℕ → ℝ) (E0_star : ℕ → ℝ)
    (hstar_spec : ∀ v < nS * tileSize q,
      CompSpectralSpec 1 (subsetSegs (attachWireLens (8 * t + 2) h edges) [v] [])
        (subsetSegs_valid (attachWireLens_valid (by omega) fun e he => (he_valid e he).2.2.1))
        g_inv (E0_star v) (z_star v))
    (z_sub E0_sub : List ℕ → ℕ → ℝ)
    (hsub_spec : ∀ S ∈ enumConnectedSubsets (attachWireLens (8 * t + 2) h edges) k_cut,
      ∀ mask < 2 ^ S.length,
        let lenEdges := attachWireLens (8 * t + 2) h edges
        let verts := subsetVerts lenEdges S
        CompSpectralSpec verts.length (subsetSegs lenEdges verts (subseqByMask S mask))
          (subsetSegs_valid (attachWireLens_valid (by omega) fun e he => (he_valid e he).2.2.1))
          g_inv (E0_sub S mask) (z_sub S mask)) :
    let N := nS * tileSize q
    let s := 6 * q - 5
    let L := 8 * t + 2
    let lenEdges := attachWireLens L h edges
    let connSubsets := enumConnectedSubsets lenEdges k_cut
    let F_sum_exact : ℝ :=
      ((edges.filter fun e => e.2.2 == 0).map fun e =>
        pathEs (centerDeg edges e.1) (centerDeg edges e.2.1) -
        pathEt (centerDeg edges e.1) (centerDeg edges e.2.1)).sum
    let J_val : ℝ := linkEt - linkEs
    let W_val : ℝ := contEt - contEs
    let Λ_exact : ℝ := lambdaScale s W_val
    let z0_mobius : ℝ :=
      ((List.range N).map z_star).sum +
      (connSubsets.map fun S =>
        ((List.range (2 ^ S.length)).map fun mask =>
          (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
            z_sub S mask).sum).sum
    let z'_exact : ℝ := z0_mobius - F_sum_exact / 4 - (nS : ℝ) * J_val * ((s : ℝ) + 2) / (4 * (s : ℝ))
    let out := dwEvalNet nS q t h α β edges k_cut B_acc g_inv B_denom
    out.denom = 2 ^ B_denom ∧
    |signedRatR out.aSign out.aNum out.denom - (4 * z'_exact + Λ_exact * ((α : ℝ) + 1))| ≤
      ((N : ℝ) + (connSubsets.length : ℝ) * (2 : ℝ) ^ k_cut +
        2 * ((edges.filter fun e => e.2.2 == 0).length : ℝ) +
        2 * (nS : ℝ) + |(α : ℝ) + 1|) * (2 : ℝ)⁻¹ ^ B_acc + 1 / (2 : ℝ) ^ B_denom ∧
    |signedRatR out.bSign out.bNum out.denom - (4 * z'_exact + Λ_exact * ((β : ℝ) - 1))| ≤
      ((N : ℝ) + (connSubsets.length : ℝ) * (2 : ℝ) ^ k_cut +
        2 * ((edges.filter fun e => e.2.2 == 0).length : ℝ) +
        2 * (nS : ℝ) + |(β : ℝ) - 1|) * (2 : ℝ)⁻¹ ^ B_acc + 1 / (2 : ℝ) ^ B_denom := by
  intro N s L lenEdges connSubsets F_sum_exact J_val W_val Λ_exact z0_mobius z'_exact out
  set sc := dwSchedule L h k_cut B_acc g_inv
  have hs_ge2 : 2 ≤ s := by dsimp only [s]; omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hL_ge2 : 2 ≤ L := by dsimp only [L]; omega
  have hD_pos : 0 < out.D_tot := by
    dsimp only [out, dwEvalNet]; positivity
  have hden_pos : 0 < out.denom := by
    dsimp only [out, dwEvalNet]; positivity
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ sc.L_prec := by positivity
  have h22L_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * sc.L_prec) := by positivity
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k_cut := by positivity
  have hD_r : (out.D_tot : ℝ) = 108 * (s : ℝ) * (s : ℝ) * (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 2) := by
    dsimp only [out, dwEvalNet]; push_cast; ring
  have hdeg3_len : ∀ v, (lenEdges.filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length ≤ 3 := by
    intro v; change centerDeg lenEdges v ≤ 3; rw [attachWireLens_deg]; exact hdeg3 v
  have hle_ne : ∀ e ∈ lenEdges, e.1 ≠ e.2.1 := by
    intro e he; rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
    exact (he_valid e0 he0).2.2.1
  have hle_len : ∀ e ∈ lenEdges, e.2.2 ≤ L + 3 * h + 1 := by
    intro e he; rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
    exact (wireLenOfKind_bounds L h e0.2.2 hL_ge2).2
  -- 1. Bound `|N_F / D_tot - F_sum_exact|`:
  have hF_err : |(out.Fsum_num : ℝ) / (4 * (2 : ℝ) ^ (2 * sc.L_prec)) - F_sum_exact| ≤
      2 * ((edges.filter fun e => e.2.2 == 0).length : ℝ) * (2 : ℝ)⁻¹ ^ B_acc := by
    dsimp only [out, dwEvalNet, F_sum_exact]
    set pf := edges.filter fun e => e.2.2 == 0
    have hsum_cast : ((pf.map fun e => pairRawDiff sc (L + 1) (centerDeg edges e.1) (centerDeg edges e.2.1) (L / 2)).sum : ℝ) /
        (4 * (2 : ℝ) ^ (2 * sc.L_prec)) =
        (pf.map fun e => (pairRawDiff sc (L + 1) (centerDeg edges e.1) (centerDeg edges e.2.1) (L / 2) : ℝ) /
          (4 * (2 : ℝ) ^ (2 * sc.L_prec))).sum := by
      have haux : ∀ (l : List (ℕ × ℕ × ℕ)) (f : ℕ × ℕ × ℕ → ℤ) (c : ℝ),
          ((l.map f).sum : ℝ) / c = (l.map fun e => (f e : ℝ) / c).sum := by
        intro l f c
        induction l with
        | nil => simp
        | cons a r ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih]
      exact haux pf _ _
    rw [hsum_cast]
    have hper : ∀ e ∈ pf,
        |(pairRawDiff sc (L + 1) (centerDeg edges e.1) (centerDeg edges e.2.1) (L / 2) : ℝ) /
            (4 * (2 : ℝ) ^ (2 * sc.L_prec)) -
          (pathEs (centerDeg edges e.1) (centerDeg edges e.2.1) -
           pathEt (centerDeg edges e.1) (centerDeg edges e.2.1))| ≤
          2 * (2 : ℝ)⁻¹ ^ B_acc := by
      intro e he
      have he_mem : e ∈ edges := (List.mem_filter.mp he).1
      have hd1_pos : 1 ≤ centerDeg edges e.1 := by
        unfold centerDeg
        have hm : e ∈ edges.filter (fun x => decide (x.1 = e.1 ∨ x.2.1 = e.1)) :=
          List.mem_filter.mpr ⟨he_mem, by simp⟩
        exact List.length_pos_of_mem hm
      have hd2_pos : 1 ≤ centerDeg edges e.2.1 := by
        unfold centerDeg
        have hm : e ∈ edges.filter (fun x => decide (x.1 = e.2.1 ∨ x.2.1 = e.2.1)) :=
          List.mem_filter.mpr ⟨he_mem, by simp⟩
        exact List.length_pos_of_mem hm
      have hd1_le : centerDeg edges e.1 ≤ 3 := hdeg3 e.1
      have hd2_le : centerDeg edges e.2.1 ≤ 3 := hdeg3 e.2.1
      have hfe := hpath_ferro _ _ hd1_pos hd1_le hd2_pos hd2_le
      have hsp := hpath_spec _ _ hd1_pos hd1_le hd2_pos hd2_le
      exact (pairRawDiff_error (L := L) (h := h) (k_cut := k_cut) (B_acc := B_acc)
        (by omega) (by omega) hd1_le hd2_le hL_ge2 hginv hsp).2 (by linarith)
    calc |(pf.map fun e => (pairRawDiff sc (L + 1) (centerDeg edges e.1) (centerDeg edges e.2.1) (L / 2) : ℝ) /
            (4 * (2 : ℝ) ^ (2 * sc.L_prec))).sum -
          (pf.map fun e => pathEs (centerDeg edges e.1) (centerDeg edges e.2.1) -
            pathEt (centerDeg edges e.1) (centerDeg edges e.2.1)).sum|
        ≤ (pf.map fun _ => 2 * (2 : ℝ)⁻¹ ^ B_acc).sum := abs_sum_list_sub_le pf _ _ _ hper
      _ = (pf.length : ℝ) * (2 * (2 : ℝ)⁻¹ ^ B_acc) := by
          rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
      _ = 2 * (pf.length : ℝ) * (2 : ℝ)⁻¹ ^ B_acc := by ring
  -- 2. Bound `linkDiff` (`J_val`) and `contactDiff` (`W_val`, `Λ_exact`):
  have hJ_err : |(out.linkDiff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec)) - J_val| ≤
      (2 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ B_acc :=
    (pairRawDiff_error (L := L) (h := h) (k_cut := k_cut) (B_acc := B_acc)
      (by omega) (by omega) (by omega) (by omega) hL_ge2 hginv hlink_spec).1 (by linarith only [hlink_af])
  have hW_err : |(out.contactDiff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec)) - W_val| ≤
      (2 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ B_acc :=
    (pairRawDiff_error (L := L) (h := h) (k_cut := k_cut) (B_acc := B_acc)
      (by omega) (by omega) (by omega) (by omega) hL_ge2 hginv hcont_spec).1 (by linarith only [hcont_af])
  have hJ_scaled_err : |(nS : ℝ) * (((s : ℝ) + 2) / (s : ℝ)) * ((out.linkDiff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec))) -
      (nS : ℝ) * J_val * ((s : ℝ) + 2) / (s : ℝ)| ≤ 2 * (nS : ℝ) * (2 : ℝ)⁻¹ ^ B_acc := by
    have hfac : (nS : ℝ) * (((s : ℝ) + 2) / (s : ℝ)) * ((out.linkDiff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec))) -
        (nS : ℝ) * J_val * ((s : ℝ) + 2) / (s : ℝ) =
        ((nS : ℝ) * (((s : ℝ) + 2) / (s : ℝ))) *
          ((out.linkDiff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec)) - J_val) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
    have hs_rat : ((s : ℝ) + 2) / (s : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hs_pos]
      have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge2
      linarith
    have hprod_le : (nS : ℝ) * (((s : ℝ) + 2) / (s : ℝ)) * ((2 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ B_acc) ≤
        2 * (nS : ℝ) * (2 : ℝ)⁻¹ ^ B_acc := by
      have h1 : (nS : ℝ) * (((s : ℝ) + 2) / (s : ℝ)) ≤ 2 * (nS : ℝ) := by
        have hnn : (0 : ℝ) ≤ (nS : ℝ) := Nat.cast_nonneg _
        nlinarith only [hs_rat, hnn]
      have h2 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ B_acc := by positivity
      nlinarith only [h1, h2]
    exact (mul_le_mul_of_nonneg_left hJ_err (by positivity)).trans hprod_le
  have hLam_err : |(((s : ℝ) + 2) / (3 * (s : ℝ))) ^ 2 * ((out.contactDiff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec))) -
      Λ_exact| ≤ (2 : ℝ)⁻¹ ^ B_acc := by
    have hfac : (((s : ℝ) + 2) / (3 * (s : ℝ))) ^ 2 * ((out.contactDiff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec))) -
        Λ_exact =
        (((s : ℝ) + 2) / (3 * (s : ℝ))) ^ 2 *
          ((out.contactDiff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec)) - W_val) := by
      dsimp only [Λ_exact, lambdaScale, alphaScale]; ring
    rw [hfac, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hsq_le : (((s : ℝ) + 2) / (3 * (s : ℝ))) ^ 2 ≤ 1 := by
      have h1 : ((s : ℝ) + 2) / (3 * (s : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge2
        linarith
      have h0 : 0 ≤ ((s : ℝ) + 2) / (3 * (s : ℝ)) := by positivity
      nlinarith only [h0, h1]
    have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ B_acc := by positivity
    calc (((s : ℝ) + 2) / (3 * (s : ℝ))) ^ 2 * |(out.contactDiff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec)) - W_val|
        ≤ 1 * ((2 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ B_acc) :=
          mul_le_mul hsq_le hW_err (abs_nonneg _) zero_le_one
      _ ≤ (2 : ℝ)⁻¹ ^ B_acc := by linarith only [hnn]
  -- 3. Bound `Z0_stars` error (`≤ N * 2^{-B_acc}`):
  have hZ0_stars_err : |((((List.range N).map (starScaled sc k_cut lenEdges)).sum : ℤ) : ℝ) /
      (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) - 4 * ((List.range N).map z_star).sum| ≤
      (N : ℝ) * (2 : ℝ)⁻¹ ^ B_acc := by
    have hdiv_sum : ∀ (l : List ℕ) (f : ℕ → ℤ) (c : ℝ),
        (((l.map f).sum : ℤ) : ℝ) / c = (l.map fun v => (f v : ℝ) / c).sum := by
      intro l f c
      induction l with
      | nil => simp
      | cons a r ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih]
    have hmul_sum : ∀ (l : List ℕ) (f : ℕ → ℝ) (c : ℝ),
        c * (l.map f).sum = (l.map fun v => c * f v).sum := by
      intro l f c
      induction l with
      | nil => simp
      | cons a r ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
    rw [hdiv_sum, hmul_sum]
    have hper : ∀ v ∈ List.range N,
        |(starScaled sc k_cut lenEdges v : ℝ) / (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) - 4 * z_star v| ≤
          (2 : ℝ)⁻¹ ^ B_acc := by
      intro v hv
      have hv_lt : v < N := List.mem_range.mp hv
      have hcnt := subsetSegs_counts (verts := [v]) (T := []) (L := L) (h := h) (k_cut := k_cut)
        (List.nodup_singleton v) (by simp) hdeg3_len hle_ne hle_len
      have hev := evalSegsWith_spec_of_comp (L := L) (h := h) (k_cut := k_cut) (B_acc := B_acc)
        (subsetSegs_valid (attachWireLens_valid hL_ge2 fun e he => (he_valid e he).2.2.1))
        hcnt.2.2.1 hcnt.2.2.2 hginv (hstar_spec v hv_lt)
      set segs := subsetSegs lenEdges [v] []
      set r := evalSegsWith sc 1 segs
      set M_v := segsTotalDiamonds segs
      have hrew : (starScaled sc k_cut lenEdges v : ℝ) / (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) - 4 * z_star v =
          (r.2 : ℝ) / ((2 : ℝ) ^ (2 * sc.L_prec) * ((2 ^ 1 : ℕ) : ℝ)) - (4 * z_star v - 100 * (M_v : ℝ)) := by
        dsimp only [starScaled, segs, r, M_v]
        push_cast
        rw [pow_add, pow_add, pow_one]
        field_simp [ne_of_gt h22L_pos, ne_of_gt h2k_pos]
        ring
      rw [hrew]
      exact hev.2.1
    calc |((List.range N).map fun v => (starScaled sc k_cut lenEdges v : ℝ) / (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1)).sum -
          ((List.range N).map fun v => 4 * z_star v).sum|
        ≤ ((List.range N).map fun _ => (2 : ℝ)⁻¹ ^ B_acc).sum := abs_sum_list_sub_le _ _ _ _ hper
      _ = (N : ℝ) * (2 : ℝ)⁻¹ ^ B_acc := by
          rw [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul]
  -- 4. Bound `Z0_conn` error (`≤ connSubsets.length * 2^{k_cut} * 2^{-B_acc}`):
  have hZ0_conn_err : |(((connSubsets.map (mobiusSubsetScaled sc k_cut lenEdges)).sum : ℤ) : ℝ) /
      (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) -
      4 * (connSubsets.map fun S =>
        ((List.range (2 ^ S.length)).map fun mask =>
          (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
            z_sub S mask).sum).sum| ≤
      (connSubsets.length : ℝ) * (2 : ℝ) ^ k_cut * (2 : ℝ)⁻¹ ^ B_acc := by
    have hdiv_sumL : ∀ (l : List (List ℕ)) (f : List ℕ → ℤ) (c : ℝ),
        (((l.map f).sum : ℤ) : ℝ) / c = (l.map fun x => (f x : ℝ) / c).sum := by
      intro l f c
      induction l with
      | nil => simp
      | cons a r ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih]
    have hdiv_sumN : ∀ (l : List ℕ) (f : ℕ → ℤ) (c : ℝ),
        (((l.map f).sum : ℤ) : ℝ) / c = (l.map fun x => (f x : ℝ) / c).sum := by
      intro l f c
      induction l with
      | nil => simp
      | cons a r ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih]
    have hmul_sumL : ∀ (l : List (List ℕ)) (f : List ℕ → ℝ) (c : ℝ),
        c * (l.map f).sum = (l.map fun x => c * f x).sum := by
      intro l f c
      induction l with
      | nil => simp
      | cons a r ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
    have hmul_sumN : ∀ (l : List ℕ) (f : ℕ → ℝ) (c : ℝ),
        c * (l.map f).sum = (l.map fun x => c * f x).sum := by
      intro l f c
      induction l with
      | nil => simp
      | cons a r ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
    rw [hdiv_sumL connSubsets (mobiusSubsetScaled sc k_cut lenEdges), hmul_sumL connSubsets]
    have hper_S : ∀ S ∈ connSubsets,
        |(mobiusSubsetScaled sc k_cut lenEdges S : ℝ) / (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) -
          4 * ((List.range (2 ^ S.length)).map fun mask =>
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * z_sub S mask).sum| ≤
          (2 : ℝ) ^ k_cut * (2 : ℝ)⁻¹ ^ B_acc := by
      intro S hS
      obtain ⟨hneS, hSk, hnd_v, hp_le, hT_in⟩ := enumConnectedSubsets_verts_spec hS
      set verts := subsetVerts lenEdges S
      set p := verts.length
      set M0 : ℕ := segsTotalDiamonds (subsetSegs lenEdges verts [])
      have hcancel_M0 : ((List.range (2 ^ S.length)).map fun mask =>
          (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
            (100 * (M0 : ℝ))).sum = 0 := by
        have hpull : ∀ (l : List ℕ) (f : ℕ → ℝ) (c : ℝ),
            (l.map fun x => f x * c).sum = (l.map f).sum * c := by
          intro l f c
          induction l with
          | nil => simp
          | cons a r ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]
        rw [hpull, subseqByMask_alt_sum_zero hneS, zero_mul]
      have hrhs : 4 * ((List.range (2 ^ S.length)).map fun mask =>
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * z_sub S mask).sum =
          ((List.range (2 ^ S.length)).map fun mask =>
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
              (4 * z_sub S mask - 100 * (M0 : ℝ))).sum := by
        have hsub : ∀ (l : List ℕ) (f g : ℕ → ℝ),
            (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
          intro l f g
          induction l with
          | nil => simp
          | cons a r ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        have hmap_eq : ((List.range (2 ^ S.length)).map fun mask =>
              (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
                (4 * z_sub S mask - 100 * (M0 : ℝ))) =
            ((List.range (2 ^ S.length)).map fun mask =>
              (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * (4 * z_sub S mask) -
              (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * (100 * (M0 : ℝ))) := by
          refine List.map_congr_left fun mask _ => by ring
        rw [hmap_eq, hsub, hcancel_M0, sub_zero, hmul_sumN (List.range (2 ^ S.length))]
        congr 1; refine List.map_congr_left fun mask _ => by ring
      rw [hrhs]
      dsimp only [mobiusSubsetScaled]
      rw [hdiv_sumN (List.range (2 ^ S.length))]
      have hper_mask : ∀ mask ∈ List.range (2 ^ S.length),
          |(((if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℤ) else -1) *
              (evalSegsWith sc p (subsetSegs lenEdges verts (subseqByMask S mask))).2 *
              (2 : ℤ) ^ (k_cut + 1 - p) : ℤ) : ℝ) / (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) -
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
              (4 * z_sub S mask - 100 * (M0 : ℝ))| ≤ (2 : ℝ)⁻¹ ^ B_acc := by
        intro mask hmask
        have hm_lt : mask < 2 ^ S.length := List.mem_range.mp hmask
        have hcnt := subsetSegs_counts (verts := verts) (T := subseqByMask S mask)
          (L := L) (h := h) (k_cut := k_cut) hnd_v hp_le hdeg3_len hle_ne hle_len
        have hev := evalSegsWith_spec_of_comp (L := L) (h := h) (k_cut := k_cut) (B_acc := B_acc)
          (subsetSegs_valid (attachWireLens_valid hL_ge2 fun e he => (he_valid e he).2.2.1))
          hcnt.2.2.1 hcnt.2.2.2 hginv (hsub_spec S hS mask hm_lt)
        have hM_eq : segsTotalDiamonds (subsetSegs lenEdges verts (subseqByMask S mask)) = M0 :=
          segsTotalDiamonds_subsetSegs_eq (hT_in mask)
        set r := evalSegsWith sc p (subsetSegs lenEdges verts (subseqByMask S mask))
        have hsign_cast : ((if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℤ) else -1 : ℤ) : ℝ) =
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) := by
          split_ifs <;> norm_num
        have hpow_split : (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) =
            (2 : ℝ) ^ (2 * sc.L_prec) * ((2 ^ p : ℕ) : ℝ) * (2 : ℝ) ^ (k_cut + 1 - p) := by
          push_cast
          rw [← pow_add, ← pow_add]
          congr 1; omega
        have h2kp_pos : (0 : ℝ) < (2 : ℝ) ^ (k_cut + 1 - p) := by positivity
        have h2p_pos : (0 : ℝ) < ((2 ^ p : ℕ) : ℝ) := by positivity
        have hrew : (((if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℤ) else -1) *
              r.2 * (2 : ℤ) ^ (k_cut + 1 - p) : ℤ) : ℝ) / (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) -
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
              (4 * z_sub S mask - 100 * (M0 : ℝ)) =
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
              ((r.2 : ℝ) / ((2 : ℝ) ^ (2 * sc.L_prec) * ((2 ^ p : ℕ) : ℝ)) -
                (4 * z_sub S mask - 100 * (M0 : ℝ))) := by
          rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hsign_cast, hpow_split]
          field_simp [ne_of_gt h22L_pos, ne_of_gt h2p_pos, ne_of_gt h2kp_pos]
        rw [hrew, abs_mul]
        have hsign_abs : |(if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1)| = 1 := by
          split_ifs <;> norm_num
        rw [hsign_abs, one_mul, ← hM_eq]
        exact hev.2.1
      have hsum_bd := abs_sum_list_sub_le (List.range (2 ^ S.length)) _ _ _ hper_mask
      have hlen_bd : ((List.range (2 ^ S.length)).map fun _ => (2 : ℝ)⁻¹ ^ B_acc).sum ≤
          (2 : ℝ) ^ k_cut * (2 : ℝ)⁻¹ ^ B_acc := by
        rw [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul]
        have hpow_le : ((2 ^ S.length : ℕ) : ℝ) ≤ (2 : ℝ) ^ k_cut := by
          exact_mod_cast Nat.pow_le_pow_right (by omega) hSk
        exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
      exact hsum_bd.trans hlen_bd
    calc |(connSubsets.map fun S => (mobiusSubsetScaled sc k_cut lenEdges S : ℝ) / (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1)).sum -
          (connSubsets.map fun S => 4 * ((List.range (2 ^ S.length)).map fun mask =>
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * z_sub S mask).sum).sum|
        ≤ (connSubsets.map fun _ => (2 : ℝ) ^ k_cut * (2 : ℝ)⁻¹ ^ B_acc).sum :=
          abs_sum_list_sub_le connSubsets _ _ _ hper_S
      _ = (connSubsets.length : ℝ) * (2 : ℝ) ^ k_cut * (2 : ℝ)⁻¹ ^ B_acc := by
          rw [List.map_const', List.sum_replicate, nsmul_eq_mul]; ring
  -- 5. Combine `Z0_num = Z0_stars + Z0_conn` error:
  have hZ0_err : |(out.Z0_num : ℝ) / (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) - 4 * z0_mobius| ≤
      ((N : ℝ) + (connSubsets.length : ℝ) * (2 : ℝ) ^ k_cut) * (2 : ℝ)⁻¹ ^ B_acc := by
    dsimp only [out, dwEvalNet, z0_mobius]
    rw [Int.cast_add, add_div, mul_add]
    have hsplit : ((((List.range N).map (starScaled sc k_cut lenEdges)).sum : ℤ) : ℝ) / (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) +
        (((connSubsets.map (mobiusSubsetScaled sc k_cut lenEdges)).sum : ℤ) : ℝ) / (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) -
        (4 * ((List.range N).map z_star).sum +
         4 * (connSubsets.map fun S => ((List.range (2 ^ S.length)).map fun mask =>
           (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * z_sub S mask).sum).sum) =
        (((((List.range N).map (starScaled sc k_cut lenEdges)).sum : ℤ) : ℝ) / (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) -
          4 * ((List.range N).map z_star).sum) +
        ((((connSubsets.map (mobiusSubsetScaled sc k_cut lenEdges)).sum : ℤ) : ℝ) / (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) -
          4 * (connSubsets.map fun S => ((List.range (2 ^ S.length)).map fun mask =>
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * z_sub S mask).sum).sum) := by ring
    rw [hsplit]
    have htri := (abs_add_le _ _).trans (add_le_add hZ0_stars_err hZ0_conn_err)
    linarith only [htri]
  -- 6. Exact decomposition of `out.N_a / out.D_tot` and `out.N_b / out.D_tot`:
  have h2pow_eq : (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 2) =
      (2 : ℝ) ^ (2 * sc.L_prec) * (2 : ℝ) ^ (k_cut + 2) := by
    rw [← pow_add, add_assoc]
  have h2pow_eq2 : (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 2) =
      2 * (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) := by
    rw [show 2 * sc.L_prec + k_cut + 2 = (2 * sc.L_prec + k_cut + 1) + 1 by omega, pow_succ, mul_comm]
  have h2k2_pos : (0 : ℝ) < (2 : ℝ) ^ (k_cut + 2) := by positivity
  have h2tot_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) := by positivity
  have hN_lin : ∀ (c : ℤ),
      ((216 * (s : ℤ) * (s : ℤ) * out.Z0_num -
        27 * (s : ℤ) * (s : ℤ) * (2 : ℤ) ^ (k_cut + 2) * out.Fsum_num -
        9 * (s : ℤ) * ((s : ℤ) + 2) * (nS : ℤ) * (2 : ℤ) ^ (k_cut + 2) * out.linkDiff +
        ((s : ℤ) + 2) * ((s : ℤ) + 2) * (2 : ℤ) ^ (k_cut + 2) * out.contactDiff * c : ℤ) : ℝ) / (out.D_tot : ℝ) =
      (out.Z0_num : ℝ) / (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) -
      (out.Fsum_num : ℝ) / (4 * (2 : ℝ) ^ (2 * sc.L_prec)) -
      (nS : ℝ) * (((s : ℝ) + 2) / (s : ℝ)) * ((out.linkDiff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec))) +
      (((s : ℝ) + 2) / (3 * (s : ℝ))) ^ 2 * ((out.contactDiff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec))) * (c : ℝ) := by
    intro c
    rw [hD_r]
    push_cast
    rw [add_div, sub_div, sub_div]
    have h1 : 216 * (s : ℝ) * (s : ℝ) * (out.Z0_num : ℝ) /
        (108 * (s : ℝ) * (s : ℝ) * (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 2)) =
        (out.Z0_num : ℝ) / (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) := by
      rw [h2pow_eq2]; field_simp [ne_of_gt hs_pos, ne_of_gt h2tot_pos]; ring
    have h2 : 27 * (s : ℝ) * (s : ℝ) * (2 : ℝ) ^ (k_cut + 2) * (out.Fsum_num : ℝ) /
        (108 * (s : ℝ) * (s : ℝ) * (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 2)) =
        (out.Fsum_num : ℝ) / (4 * (2 : ℝ) ^ (2 * sc.L_prec)) := by
      rw [h2pow_eq]; field_simp [ne_of_gt hs_pos, ne_of_gt h22L_pos, ne_of_gt h2k2_pos]; ring
    have h3 : 9 * (s : ℝ) * ((s : ℝ) + 2) * (nS : ℝ) * (2 : ℝ) ^ (k_cut + 2) * (out.linkDiff : ℝ) /
        (108 * (s : ℝ) * (s : ℝ) * (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 2)) =
        (nS : ℝ) * (((s : ℝ) + 2) / (s : ℝ)) * ((out.linkDiff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec))) := by
      rw [h2pow_eq]; field_simp [ne_of_gt hs_pos, ne_of_gt h22L_pos, ne_of_gt h2k2_pos]; ring
    have h4 : ((s : ℝ) + 2) * ((s : ℝ) + 2) * (2 : ℝ) ^ (k_cut + 2) * (out.contactDiff : ℝ) * (c : ℝ) /
        (108 * (s : ℝ) * (s : ℝ) * (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 2)) =
        (((s : ℝ) + 2) / (3 * (s : ℝ))) ^ 2 * ((out.contactDiff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec))) * (c : ℝ) := by
      rw [h2pow_eq]; field_simp [ne_of_gt hs_pos, ne_of_gt h22L_pos, ne_of_gt h2k2_pos]; ring
    rw [h1, h2, h3, h4]
  have h4z' : 4 * z'_exact = 4 * z0_mobius - F_sum_exact - (nS : ℝ) * J_val * ((s : ℝ) + 2) / (s : ℝ) := by
    dsimp only [z'_exact]; field_simp [ne_of_gt hs_pos]
  have hcomb : ∀ (c : ℤ) (N_c : ℤ),
      N_c = 216 * (s : ℤ) * (s : ℤ) * out.Z0_num -
            27 * (s : ℤ) * (s : ℤ) * (2 : ℤ) ^ (k_cut + 2) * out.Fsum_num -
            9 * (s : ℤ) * ((s : ℤ) + 2) * (nS : ℤ) * (2 : ℤ) ^ (k_cut + 2) * out.linkDiff +
            ((s : ℤ) + 2) * ((s : ℤ) + 2) * (2 : ℤ) ^ (k_cut + 2) * out.contactDiff * c →
      let q_c := Int.tdiv (N_c * (out.denom : ℤ)) (out.D_tot : ℤ)
      |signedRatR (intToSignMag q_c).1 (intToSignMag q_c).2 out.denom - (4 * z'_exact + Λ_exact * (c : ℝ))| ≤
        ((N : ℝ) + (connSubsets.length : ℝ) * (2 : ℝ) ^ k_cut +
          2 * ((edges.filter fun e => e.2.2 == 0).length : ℝ) +
          2 * (nS : ℝ) + |(c : ℝ)|) * (2 : ℝ)⁻¹ ^ B_acc + 1 / (2 : ℝ) ^ B_denom := by
    intro c N_c hNc q_c
    have hround := roundRatio_error N_c hD_pos hden_pos
    have hden_eq : (out.denom : ℝ) = (2 : ℝ) ^ B_denom := by
      dsimp only [out, dwEvalNet]; push_cast; rfl
    rw [hden_eq] at hround
    have hNc_err : |(N_c : ℝ) / (out.D_tot : ℝ) - (4 * z'_exact + Λ_exact * (c : ℝ))| ≤
        ((N : ℝ) + (connSubsets.length : ℝ) * (2 : ℝ) ^ k_cut +
          2 * ((edges.filter fun e => e.2.2 == 0).length : ℝ) +
          2 * (nS : ℝ) + |(c : ℝ)|) * (2 : ℝ)⁻¹ ^ B_acc := by
      rw [hNc, hN_lin c, h4z']
      have hsplit : ((out.Z0_num : ℝ) / (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) -
          (out.Fsum_num : ℝ) / (4 * (2 : ℝ) ^ (2 * sc.L_prec)) -
          (nS : ℝ) * (((s : ℝ) + 2) / (s : ℝ)) * ((out.linkDiff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec))) +
          (((s : ℝ) + 2) / (3 * (s : ℝ))) ^ 2 * ((out.contactDiff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec))) * (c : ℝ)) -
          ((4 * z0_mobius - F_sum_exact - (nS : ℝ) * J_val * ((s : ℝ) + 2) / (s : ℝ)) + Λ_exact * (c : ℝ)) =
          ((out.Z0_num : ℝ) / (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) - 4 * z0_mobius) -
          ((out.Fsum_num : ℝ) / (4 * (2 : ℝ) ^ (2 * sc.L_prec)) - F_sum_exact) -
          ((nS : ℝ) * (((s : ℝ) + 2) / (s : ℝ)) * ((out.linkDiff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec))) -
            (nS : ℝ) * J_val * ((s : ℝ) + 2) / (s : ℝ)) +
          ((((s : ℝ) + 2) / (3 * (s : ℝ))) ^ 2 * ((out.contactDiff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec))) - Λ_exact) * (c : ℝ) := by
        ring
      rw [hsplit]
      have htri1 := abs_add_le
        (((out.Z0_num : ℝ) / (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) - 4 * z0_mobius) -
         ((out.Fsum_num : ℝ) / (4 * (2 : ℝ) ^ (2 * sc.L_prec)) - F_sum_exact) -
         ((nS : ℝ) * (((s : ℝ) + 2) / (s : ℝ)) * ((out.linkDiff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec))) -
           (nS : ℝ) * J_val * ((s : ℝ) + 2) / (s : ℝ)))
        (((((s : ℝ) + 2) / (3 * (s : ℝ))) ^ 2 * ((out.contactDiff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec))) - Λ_exact) * (c : ℝ))
      have htri2 := abs_sub
        (((out.Z0_num : ℝ) / (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) - 4 * z0_mobius) -
         ((out.Fsum_num : ℝ) / (4 * (2 : ℝ) ^ (2 * sc.L_prec)) - F_sum_exact))
        ((nS : ℝ) * (((s : ℝ) + 2) / (s : ℝ)) * ((out.linkDiff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec))) -
          (nS : ℝ) * J_val * ((s : ℝ) + 2) / (s : ℝ))
      have htri3 := abs_sub
        ((out.Z0_num : ℝ) / (2 : ℝ) ^ (2 * sc.L_prec + k_cut + 1) - 4 * z0_mobius)
        ((out.Fsum_num : ℝ) / (4 * (2 : ℝ) ^ (2 * sc.L_prec)) - F_sum_exact)
      have hmul_c : |((((s : ℝ) + 2) / (3 * (s : ℝ))) ^ 2 * ((out.contactDiff : ℝ) / (12 * (2 : ℝ) ^ (2 * sc.L_prec))) - Λ_exact) * (c : ℝ)| ≤
          |(c : ℝ)| * (2 : ℝ)⁻¹ ^ B_acc := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left hLam_err (abs_nonneg _)
      linarith only [htri1, htri2, htri3, hZ0_err, hF_err, hJ_scaled_err, hmul_c]
    have htri : |signedRatR (intToSignMag q_c).1 (intToSignMag q_c).2 out.denom - (4 * z'_exact + Λ_exact * (c : ℝ))| ≤
        |signedRatR (intToSignMag q_c).1 (intToSignMag q_c).2 out.denom - (N_c : ℝ) / (out.D_tot : ℝ)| +
        |(N_c : ℝ) / (out.D_tot : ℝ) - (4 * z'_exact + Λ_exact * (c : ℝ))| := by
      have : signedRatR (intToSignMag q_c).1 (intToSignMag q_c).2 out.denom - (4 * z'_exact + Λ_exact * (c : ℝ)) =
          (signedRatR (intToSignMag q_c).1 (intToSignMag q_c).2 out.denom - (N_c : ℝ) / (out.D_tot : ℝ)) +
          ((N_c : ℝ) / (out.D_tot : ℝ) - (4 * z'_exact + Λ_exact * (c : ℝ))) := by ring
      rw [this]; exact abs_add_le _ _
    linarith only [htri, hround, hNc_err]
  refine ⟨rfl, ?_, ?_⟩
  · have ha := hcomb (α + 1) out.N_a rfl
    rw [Int.cast_add, Int.cast_one] at ha
    exact ha
  · have hb := hcomb (β - 1) out.N_b rfl
    rw [Int.cast_sub, Int.cast_one] at hb
    exact hb

end QMC.DiamondWires.DWEvalSpec
