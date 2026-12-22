import Mathlib.Tactic
import QMC.DiamondWires.LatticeEmbedding
import QMC.QMA.Sec8Stage1RAM
import QMC.QMA.RoutingCompile
import QMC.QMA.RoutingRAM
import QMC.QMA.QMCProblem
import QMC.QMA.PolyRAM

set_option backward.isDefEq.respectTransparency false

/-!
# Polynomial-Time TM2 Diamond-Wires Lattice Embedding Compiler (`DWEmbedRAM.lean`)

Constructively compiles a binary `encodeWeightedTri` (`encNatList`) positive-integer-weight
triangular-lattice Heisenberg instance into the budget-prefixed `encBudgetList bOut outPayload`
representation of the Appendix B diamond-wire lattice embedding `embedNetwork G q t h`
(`QMC.DiamondWires.LatticeEmbedding`), proved genuinely `QAlgorithms.Complexity.PolyTimeComputable`
via `QMC.QMA.PolyRAM` and `QMC.QMA.RoutingCompile.rBudgetListStage_polyTimeComputable`.

## Architecture (3 Verified `RAMProg 32` Stages after `Sec8Stage1.prependFalse`)
- **Stage A (`dwStageAFn`)**: Validates raw input, performs sorting-free 2D axial coordinate
  compression (`sec8Compress1DVal` → `[0, 2*nS]`), undirected weight coalescing
  (`sec8CoalesceWeights`), polynomial cap checks (`w_max`, `zEnc α`, `zEnc β`), and computes
  exact parameters `(q, t, h, N, K_tot, numWires, numSites, bOut)`.
- **Stage B (`dwStageBFn`)**: Computes shifted `coarseCenters G q` and flat `coarseEdges G q`.
- **Stage C (`dwStageCFn`)**: Preloads the 208-word constant ROM for `block8`, `block9s`, `block9t`
  via `rInitRom` (`initConstArray`), embeds all `N` centers and `numWires` diamond wires into
  exact `zEnc`-encoded `(embedNetwork G q t h).allSites`, and emits `packDWEmbedPayload`.

- ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace QMC.DiamondWires.DWEmbedRAM

open QAlgorithms.Complexity QMC.QMA QMC.QMA.PolyRAM QMC.QMA.RoutingRAM QMC.QMA.RoutingCompile
open QMC.QMA.Sec8Stage1 QMC.Routing QMC.DiamondWires.LatticeEmbedding

/-! ## Section 1: Parameters, Coalesced `SourceGraph`, and Pure Payload Packer -/

/-- Compile-time parameter bundle for the diamond-wires reduction. -/
structure DWCompileParams where
  c_t : ℕ
  c_t0 : ℕ
  c_h_num : ℕ
  c_h_den : ℕ
  h_den_pos : 0 < c_h_den
  h_ratio : 30 * c_h_num ≤ c_h_den
  k_cut : ℕ
  c_B : ℕ
  c_B0 : ℕ
  g_inv : ℕ
  h_ginv_pos : 0 < g_inv

/-- Numeric tag for `WireKind` in the flat wire format. -/
def wireKindCode : WireKind → ℕ
  | .path => 0
  | .link => 1
  | .contact => 2

/-- Wire-length scale parameter `t ≥ 12`. -/
def dwParamT (params : DWCompileParams) (N K_tot : ℕ) : ℕ :=
  max 12 (params.c_t * (Nat.log2 (N + K_tot + 2) + 1) + params.c_t0)

/-- Even extra-block parameter `h` satisfying `3 * h ≤ t - 2` whenever `12 ≤ t`. -/
def dwParamH (params : DWCompileParams) (t : ℕ) : ℕ :=
  2 * ((params.c_h_num * (8 * t + 2)) / (2 * params.c_h_den))

theorem dwParamT_ge_twelve (params : DWCompileParams) (N K_tot : ℕ) :
    12 ≤ dwParamT params N K_tot :=
  le_max_left _ _

theorem dwParamH_even (params : DWCompileParams) (t : ℕ) :
    dwParamH params t % 2 = 0 := by
  unfold dwParamH; omega

theorem three_mul_dwParamH_le (params : DWCompileParams) {t : ℕ} (ht : 12 ≤ t) :
    3 * dwParamH params t ≤ t - 2 := by
  unfold dwParamH
  set q0 := (params.c_h_num * (8 * t + 2)) / (2 * params.c_h_den)
  have hmul : q0 * (2 * params.c_h_den) ≤ params.c_h_num * (8 * t + 2) :=
    Nat.div_mul_le_self _ _
  have h1 : 3 * (2 * q0) * params.c_h_den ≤ params.c_h_num * (24 * t + 6) := by
    calc 3 * (2 * q0) * params.c_h_den
        = 3 * (q0 * (2 * params.c_h_den)) := by ring
      _ ≤ 3 * (params.c_h_num * (8 * t + 2)) := Nat.mul_le_mul_left 3 hmul
      _ = params.c_h_num * (24 * t + 6) := by ring
  have h2 : 24 * t + 6 ≤ 30 * (t - 2) := by omega
  have h3 : params.c_h_num * (24 * t + 6) ≤ (t - 2) * params.c_h_den := by
    calc params.c_h_num * (24 * t + 6)
        ≤ params.c_h_num * (30 * (t - 2)) := Nat.mul_le_mul_left _ h2
      _ = (30 * params.c_h_num) * (t - 2) := by ring
      _ ≤ params.c_h_den * (t - 2) := Nat.mul_le_mul_right _ params.h_ratio
      _ = (t - 2) * params.c_h_den := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right (le_trans h1 h3) params.h_den_pos

/-- Explicit polynomial output budget for `encBudgetList bOut` emitted by `dwEmbedFn`. -/
def dwEmbedBudget (nS q t numSites aZ bZ : ℕ) : ℕ :=
  numSites + (20 * t + 1) * ((3 * q + 1) * (2 * nS) + q) + 7 + aZ + bZ

private lemma foldl_add_weight_pos_exists (ws : List (ℕ × ℕ × ℕ)) (p : ℕ × ℕ × ℕ → Bool)
    (h : 0 < (ws.filter p).foldl (fun acc e => acc + e.2.2) 0) :
    ∃ e ∈ ws, p e = true := by
  have haux : ∀ (l : List (ℕ × ℕ × ℕ)) (init : ℕ),
      init < l.foldl (fun acc e => acc + e.2.2) init → l ≠ [] := by
    intro l init hlt hnil; subst hnil; simp at hlt
  have hne : ws.filter p ≠ [] := haux _ 0 h
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
  exact ⟨e, (List.mem_filter.mp he).1, (List.mem_filter.mp he).2⟩

private lemma filterMap_pair_map {α β : Type*} (l : List α) (P : α → Prop) [DecidablePred P]
    (f : α → β) (g : β → ℕ × ℕ) :
    (l.filterMap fun x => if P x then some (f x) else none).map g =
      (l.filter fun x => decide (P x)).map fun x => g (f x) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    by_cases h : P a <;> simp [h, ih]

/-- Axially compressed & undirected-weight-coalesced `SourceGraph` built from raw `(sites, weights)`.
    Preserves vertex count `sites.length`, exact pairwise triangular-lattice adjacency `triAdj`,
    and exact undirected edge-weight sums while bounding all coordinates into `[0, 2 * sites.length]`. -/
def sourceGraphOfRaw (sites : List Point) (weights : List (ℕ × ℕ × ℕ))
    (hnd : sites.Nodup)
    (hws : ∀ e ∈ weights, e.1 < sites.length ∧ e.2.1 < sites.length ∧ 0 < e.2.2 ∧
      ∀ (hu : e.1 < sites.length) (hv : e.2.1 < sites.length),
        triAdj (sites[e.1]'hu) (sites[e.2.1]'hv)) : SourceGraph where
  sites := compressPoints sites
  nodup := (compressPoints_spec sites).2.1 hnd
  edges := sec8CoalesceWeights sites.length weights
  edges_valid := by
    intro e he
    have hlen : (compressPoints sites).length = sites.length := (compressPoints_spec sites).1
    unfold sec8CoalesceWeights at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨u, hu_mem, he⟩
    rw [List.mem_range] at hu_mem
    rw [List.mem_filterMap] at he
    rcases he with ⟨v, hv_mem, he⟩
    rw [List.mem_filter] at hv_mem
    rcases hv_mem with ⟨hv_r, huv_b⟩
    rw [List.mem_range] at hv_r
    have huv : u < v := by simpa using huv_b
    dsimp only at he
    split_ifs at he with hw
    · cases he
      dsimp only
      refine ⟨huv, by omega, by omega, fun hu' hv' => ?_⟩
      obtain ⟨e0, he0, hp⟩ := foldl_add_weight_pos_exists weights _ hw
      have hmatch : (e0.1 = u ∧ e0.2.1 = v) ∨ (e0.1 = v ∧ e0.2.1 = u) := by simpa using hp
      have hadj_raw : triAdj (sites[u]'hu_mem) (sites[v]'hv_r) := by
        rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have ha := (hws e0 he0).2.2.2 (hws e0 he0).1 (hws e0 he0).2.1
          simpa only [h1, h2] using ha
        · have ha := triAdj_symm ((hws e0 he0).2.2.2 (hws e0 he0).1 (hws e0 he0).2.1)
          simpa only [h1, h2] using ha
      exact ((compressPoints_spec sites).2.2.1 ⟨u, hu_mem⟩ ⟨v, hv_r⟩).mpr hadj_raw
  edges_nodup := by
    unfold sec8CoalesceWeights
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun u _ => ?_, ?_⟩
    · rw [filterMap_pair_map]
      rw [List.nodup_map_iff_inj_on (((List.nodup_range).filter _).filter _)]
      intro v₁ _ v₂ _ heq
      exact (Prod.mk.inj heq).2
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro u₁ u₂ _ _ hne p hp₁ hp₂
      dsimp only at hp₁ hp₂
      rw [filterMap_pair_map, List.mem_map] at hp₁ hp₂
      rcases hp₁ with ⟨v₁, _, rfl⟩
      rcases hp₂ with ⟨v₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm

lemma sourceGraphOfRaw_sites_length (sites : List Point) (weights : List (ℕ × ℕ × ℕ))
    (hnd : sites.Nodup)
    (hws : ∀ e ∈ weights, e.1 < sites.length ∧ e.2.1 < sites.length ∧ 0 < e.2.2 ∧
      ∀ (hu : e.1 < sites.length) (hv : e.2.1 < sites.length),
        triAdj (sites[e.1]'hu) (sites[e.2.1]'hv)) :
    (sourceGraphOfRaw sites weights hnd hws).sites.length = sites.length :=
  (compressPoints_spec sites).1

lemma sourceGraphOfRaw_edges (sites : List Point) (weights : List (ℕ × ℕ × ℕ))
    (hnd : sites.Nodup)
    (hws : ∀ e ∈ weights, e.1 < sites.length ∧ e.2.1 < sites.length ∧ 0 < e.2.2 ∧
      ∀ (hu : e.1 < sites.length) (hv : e.2.1 < sites.length),
        triAdj (sites[e.1]'hu) (sites[e.2.1]'hv)) :
    (sourceGraphOfRaw sites weights hnd hws).edges = sec8CoalesceWeights sites.length weights :=
  rfl

lemma sourceGraphOfRaw_coordBound_le (sites : List Point) (weights : List (ℕ × ℕ × ℕ))
    (hnd : sites.Nodup)
    (hws : ∀ e ∈ weights, e.1 < sites.length ∧ e.2.1 < sites.length ∧ 0 < e.2.2 ∧
      ∀ (hu : e.1 < sites.length) (hv : e.2.1 < sites.length),
        triAdj (sites[e.1]'hu) (sites[e.2.1]'hv)) :
    (sourceGraphOfRaw sites weights hnd hws).coordBound ≤ 2 * sites.length := by
  have haux : ∀ (l : List Point) (init : ℕ),
      init ≤ 2 * sites.length →
      (∀ p ∈ l, 0 ≤ p.1 ∧ p.1 ≤ 2 * (sites.length : ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 * (sites.length : ℤ)) →
      l.foldl (fun acc p => max acc (max p.1.natAbs p.2.natAbs)) init ≤ 2 * sites.length := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons p tl ih =>
      intro init hi hbd
      have hp := hbd p List.mem_cons_self
      exact ih (max init (max p.1.natAbs p.2.natAbs)) (by omega)
        (fun q hq => hbd q (List.mem_cons_of_mem _ hq))
  exact haux _ 0 (Nat.zero_le _) (compressPoints_spec sites).2.2.2

/-- Pure payload packer emitted by `dwEmbedFn`. -/
def packDWEmbedPayload (nS q t h aZ bZ : ℕ) (es : List CoarseEdge) (pts : List Point) : List ℕ :=
  [nS, q, t, h, aZ, bZ, nS * tileSize q, es.length, pts.length] ++
  (es.flatMap fun e => [e.u, e.v, wireKindCode e.kind]) ++
  (pts.flatMap fun p => [zEnc p.1, zEnc p.2])

/-! ## Section 2: Pure 3-Stage Specification, Block ROM, and Exact Mathematical Bridge -/

/-- Shifted counterclockwise `60 * d`-degree rotation on `(x, y)` representing `(p.1 + S, p.2 + S)`. -/
def rotNShift (S d x y : ℕ) : ℕ × ℕ :=
  match d % 6 with
  | 0 => (x, y)
  | 1 => (2 * S - y, x + y - S)
  | 2 => (3 * S - x - y, x)
  | 3 => (2 * S - x, 2 * S - y)
  | 4 => (y, 3 * S - x - y)
  | _ => (x + y - S, 2 * S - x)

lemma rotNShift_spec {S d x y : ℕ} {p : Point}
    (hx : (x : ℤ) = p.1 + (S : ℤ)) (hy : (y : ℤ) = p.2 + (S : ℤ))
    (hbd : |p.1| + |p.2| ≤ (S : ℤ)) :
    ((rotNShift S d x y).1 : ℤ) = (rotN d p).1 + (S : ℤ) ∧
    ((rotNShift S d x y).2 : ℤ) = (rotN d p).2 + (S : ℤ) := by
  have h1 := abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg p.2)) hbd)
  have h2 := abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg p.1)) hbd)
  have h12 : -(S : ℤ) ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ (S : ℤ) := by
    have := abs_add_le p.1 p.2
    exact abs_le.mp (le_trans this hbd)
  unfold rotNShift rotN
  have hmod : d % 6 = 0 ∨ d % 6 = 1 ∨ d % 6 = 2 ∨ d % 6 = 3 ∨ d % 6 = 4 ∨ d % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h <;> simp only [h] <;> omega

/-- Branchless `ℕ` direction extractor matching `(triDirOf u v).val` on any common shift. -/
def triDirOfNat (uX uY vX vY : ℕ) : ℕ :=
  (if vX = uX ∧ vY = uY + 1 then 1 else 0) +
  2 * (if vX + 1 = uX ∧ vY = uY + 1 then 1 else 0) +
  3 * (if vX + 1 = uX ∧ vY = uY then 1 else 0) +
  4 * (if vX = uX ∧ vY + 1 = uY then 1 else 0) +
  5 * (if vX = uX + 1 ∧ vY + 1 = uY then 1 else 0)

lemma triDirOfNat_eq {uX uY vX vY : ℕ} {u v : Point} {S : ℤ}
    (huX : (uX : ℤ) = u.1 + S) (huY : (uY : ℤ) = u.2 + S)
    (hvX : (vX : ℤ) = v.1 + S) (hvY : (vY : ℤ) = v.2 + S) :
    triDirOfNat uX uY vX vY = (triDirOf u v).val := by
  unfold triDirOfNat triDirOf
  by_cases h0 : v.1 - u.1 = 1 ∧ v.2 - u.2 = 0
  · have hd : triDirOf? u v = some ⟨0, by omega⟩ := by unfold triDirOf? ptSub; rw [h0.1, h0.2]; rfl
    rw [hd]; simp only [Option.getD_some]; split_ifs <;> omega
  · by_cases h1 : v.1 - u.1 = 0 ∧ v.2 - u.2 = 1
    · have hd : triDirOf? u v = some ⟨1, by omega⟩ := by unfold triDirOf? ptSub; rw [h1.1, h1.2]; rfl
      rw [hd]; simp only [Option.getD_some]; split_ifs <;> omega
    · by_cases h2 : v.1 - u.1 = -1 ∧ v.2 - u.2 = 1
      · have hd : triDirOf? u v = some ⟨2, by omega⟩ := by unfold triDirOf? ptSub; rw [h2.1, h2.2]; rfl
        rw [hd]; simp only [Option.getD_some]; split_ifs <;> omega
      · by_cases h3 : v.1 - u.1 = -1 ∧ v.2 - u.2 = 0
        · have hd : triDirOf? u v = some ⟨3, by omega⟩ := by unfold triDirOf? ptSub; rw [h3.1, h3.2]; rfl
          rw [hd]; simp only [Option.getD_some]; split_ifs <;> omega
        · by_cases h4 : v.1 - u.1 = 0 ∧ v.2 - u.2 = -1
          · have hd : triDirOf? u v = some ⟨4, by omega⟩ := by unfold triDirOf? ptSub; rw [h4.1, h4.2]; rfl
            rw [hd]; simp only [Option.getD_some]; split_ifs <;> omega
          · by_cases h5 : v.1 - u.1 = 1 ∧ v.2 - u.2 = -1
            · have hd : triDirOf? u v = some ⟨5, by omega⟩ := by unfold triDirOf? ptSub; rw [h5.1, h5.2]; rfl
              rw [hd]; simp only [Option.getD_some]; split_ifs <;> omega
            · have hnone : triDirOf? u v = none := by
                unfold triDirOf? ptSub
                rcases hx : v.1 - u.1 with (_ | _ | _) | (_ | _) <;>
                rcases hy : v.2 - u.2 with (_ | _ | _) | (_ | _) <;>
                simp_all
              rw [hnone]; simp only [Option.getD_none]; split_ifs <;> omega

lemma triDirOfNat_lt_six (uX uY vX vY : ℕ) : triDirOfNat uX uY vX vY < 6 := by
  unfold triDirOfNat; split_ifs <;> omega

/-- Convert shifted coordinate `x = (z + S).toNat` directly to `RoutingRAM.zEnc z`. -/
def shiftToZEnc (S x : ℕ) : ℕ :=
  if x < S then 2 * (S - x) + 1 else 2 * (x - S)

lemma shiftToZEnc_eq {S x : ℕ} {z : ℤ} (hx : (x : ℤ) = z + (S : ℤ)) :
    shiftToZEnc S x = zEnc z := by
  unfold shiftToZEnc zEnc
  split_ifs <;> omega

/-- Pure `ℕ` copy of `(centerLocalRot q loc).val`. -/
def centerLocalRotNat (q loc : ℕ) : ℕ :=
  let oLen := 6 * q - 5
  if loc < oLen then
    if loc = 0 then 2
    else
      let k := 5 + loc
      let side := (k / q) % 6
      if k % q = 0 then (side + 1) % 6 else (side + 5) % 6
  else
    let j := loc - oLen
    if j = 0 then 5
    else
      let q' := q - 1
      let k := (5 + j) % (6 * q')
      let side := (k / q') % 6
      if k % q' = 0 then (side + 1) % 6 else (side + 5) % 6

/-- Pure `ℕ` copy of `(centerRot q c).val`. -/
def centerRotNat (q c : ℕ) : ℕ :=
  centerLocalRotNat q (c % (12 * q - 11))

lemma centerRotNat_eq (q c : ℕ) : centerRotNat q c = (centerRot q c).val := by
  unfold centerRotNat centerLocalRotNat centerRot centerLocalRot tileSize outerLen
  dsimp only
  split_ifs <;> rfl

/-- Shifted local tile offset `((tileLocalOffset q loc).1 + q, (tileLocalOffset q loc).2 + q)`. -/
def tileLocalOffsetShift (q loc : ℕ) : ℕ × ℕ :=
  let oLen := 6 * q - 5
  if loc < oLen then
    let k := 5 + loc
    let side := (k / q) % 6
    let r := k % q
    rotNShift q side (q + (q - r)) (q + r)
  else
    let q' := q - 1
    let k := (5 + (loc - oLen)) % (6 * q')
    let side := (k / q') % 6
    let r := k % q'
    rotNShift q side (q + (q' - r)) (q + r)

lemma tileLocalOffsetShift_spec {q : ℕ} (hq : 12 ≤ q) (loc : ℕ) :
    ((tileLocalOffsetShift q loc).1 : ℤ) = (tileLocalOffset q loc).1 + (q : ℤ) ∧
    ((tileLocalOffsetShift q loc).2 : ℤ) = (tileLocalOffset q loc).2 + (q : ℤ) := by
  unfold tileLocalOffsetShift tileLocalOffset outerLen
  dsimp only
  split_ifs with hloc
  · have hq0 : q ≠ 0 := by omega
    unfold hexPt; simp only [hq0, ↓reduceIte]
    rw [hexSidePt_eq_rotN]
    set k := 5 + loc
    set r := k % q
    have hr : r < q := Nat.mod_lt k (by omega)
    have hrot := rotNShift_spec (S := q) (d := (k / q) % 6)
      (x := q + (q - r)) (y := q + r) (p := ((q : ℤ) - (r : ℤ), (r : ℤ)))
      (by omega) (by omega) (by rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
    exact hrot
  · have hq'0 : q - 1 ≠ 0 := by omega
    unfold hexPt; simp only [hq'0, ↓reduceIte]
    rw [hexSidePt_eq_rotN]
    set q' := q - 1
    set k := (5 + (loc - (6 * q - 5))) % (6 * q')
    set r := k % q'
    have hr : r < q' := Nat.mod_lt k (by omega)
    have hrot := rotNShift_spec (S := q) (d := (k / q') % 6)
      (x := q + (q' - r)) (y := q + r) (p := ((q' : ℤ) - (r : ℤ), (r : ℤ)))
      (by omega) (by omega) (by rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
    exact hrot

/-- Shifted coarse center `((tileOrigin q (px, py) + tileLocalOffset q loc) + budget)`. -/
def coarseCenterShift (budget q px py loc : ℕ) : ℕ × ℕ :=
  let orgX := budget + (q + 1) * px - q * py
  let orgY := budget + q * px + (2 * q + 1) * py
  let off := tileLocalOffsetShift q loc
  (orgX + off.1 - q, orgY + off.2 - q)

lemma coarseCenterShift_spec {budget q nS px py loc : ℕ}
    (hq : 12 ≤ q) (hpx : px ≤ 2 * nS) (hpy : py ≤ 2 * nS)
    (hbud : (3 * q + 1) * (2 * nS) + q ≤ budget) :
    let p := ptAdd (tileOrigin q ((px : ℤ), (py : ℤ))) (tileLocalOffset q loc)
    ((coarseCenterShift budget q px py loc).1 : ℤ) = p.1 + (budget : ℤ) ∧
    ((coarseCenterShift budget q px py loc).2 : ℤ) = p.2 + (budget : ℤ) ∧
    (coarseCenterShift budget q px py loc).1 ≤ 2 * budget ∧
    (coarseCenterShift budget q px py loc).2 ≤ 2 * budget := by
  intro p
  have hoff := tileLocalOffsetShift_spec hq loc
  have htd := tileLocalOffset_triDist_le hq loc
  have hox : |(tileLocalOffset q loc).1| ≤ (q : ℤ) := by
    have h := le_max_left |(tileLocalOffset q loc).1 - 0|
      (max |(tileLocalOffset q loc).2 - 0| |((tileLocalOffset q loc).1 - 0) + ((tileLocalOffset q loc).2 - 0)|)
    simpa [triDist] using le_trans h htd
  have hoy : |(tileLocalOffset q loc).2| ≤ (q : ℤ) := by
    have h := le_trans (le_max_left |(tileLocalOffset q loc).2 - 0|
      |((tileLocalOffset q loc).1 - 0) + ((tileLocalOffset q loc).2 - 0)|)
      (le_max_right |(tileLocalOffset q loc).1 - 0| _)
    simpa [triDist] using le_trans h htd
  have hox_b := abs_le.mp hox
  have hoy_b := abs_le.mp hoy
  have hqpy : q * py ≤ budget := by nlinarith
  have hqpx : q * px ≤ budget := by nlinarith
  have h2qpy : (2 * q + 1) * py ≤ budget := by nlinarith
  have hq1px : (q + 1) * px ≤ budget := by nlinarith
  have hsum : q * px + (2 * q + 1) * py + q ≤ budget := by nlinarith
  have hdiff : q * py + q ≤ budget := by nlinarith
  unfold coarseCenterShift
  dsimp only [p, ptAdd, tileOrigin]
  have h1 : q ≤ budget + (q + 1) * px - q * py + (tileLocalOffsetShift q loc).1 := by
    have : (q : ℤ) ≤ ((budget + (q + 1) * px - q * py : ℕ) : ℤ) + ((tileLocalOffsetShift q loc).1 : ℤ) := by
      rw [hoff.1]; omega
    exact_mod_cast this
  have h2 : q ≤ budget + q * px + (2 * q + 1) * py + (tileLocalOffsetShift q loc).2 := by
    have : (q : ℤ) ≤ ((budget + q * px + (2 * q + 1) * py : ℕ) : ℤ) + ((tileLocalOffsetShift q loc).2 : ℤ) := by
      rw [hoff.2]; omega
    exact_mod_cast this
  have h1z : (((budget + (q + 1) * px - q * py + (tileLocalOffsetShift q loc).1 - q : ℕ) : ℤ)) =
      ((q : ℤ) + 1) * (px : ℤ) - (q : ℤ) * (py : ℤ) + (tileLocalOffset q loc).1 + (budget : ℤ) := by
    rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_sub (by omega : q * py ≤ budget + (q + 1) * px),
      Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul, hoff.1]
    ring
  have h2z : (((budget + q * px + (2 * q + 1) * py + (tileLocalOffsetShift q loc).2 - q : ℕ) : ℤ)) =
      (q : ℤ) * (px : ℤ) + (2 * (q : ℤ) + 1) * (py : ℤ) + (tileLocalOffset q loc).2 + (budget : ℤ) := by
    rw [Nat.cast_sub h2, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hoff.2]
    ring
  refine ⟨h1z, h2z, ?_, ?_⟩
  · have : (((budget + (q + 1) * px - q * py + (tileLocalOffsetShift q loc).1 - q : ℕ) : ℤ)) ≤ 2 * (budget : ℤ) := by
      rw [h1z]; nlinarith
    exact_mod_cast this
  · have : (((budget + q * px + (2 * q + 1) * py + (tileLocalOffsetShift q loc).2 - q : ℕ) : ℤ)) ≤ 2 * (budget : ℤ) := by
      rw [h2z]; nlinarith
    exact_mod_cast this

/-- Constant ROM table packing `block8` (`0..63`), `block9s` (`64..135`), and `block9t` (`136..207`).
    Each site `(x, y)` is stored as `[x.toNat, (y + 10).toNat]` (`x ∈ [1, 20]`, `y + 10 ∈ [3, 10]`). -/
def packBlockSites (B : List LatticeDiamond) : List ℕ :=
  (B.flatMap LatticeDiamond.sites).flatMap fun p => [p.1.toNat, (p.2 + 10).toNat]

def dwBlockRom : List ℕ :=
  packBlockSites block8 ++ packBlockSites block9s ++ packBlockSites block9t

lemma dwBlockRom_length : dwBlockRom.length = 208 := by
  have h1 : (packBlockSites block8).length = 64 := by decide
  have h2 : (packBlockSites block9s).length = 72 := by decide
  have h3 : (packBlockSites block9t).length = 72 := by decide
  unfold dwBlockRom; simp [h1, h2, h3]

lemma dwBlockRom_le : ∀ v ∈ dwBlockRom, v ≤ 20 := by
  have h1 : (packBlockSites block8).all (fun v => decide (v ≤ 20)) = true := by decide
  have h2 : (packBlockSites block9s).all (fun v => decide (v ≤ 20)) = true := by decide
  have h3 : (packBlockSites block9t).all (fun v => decide (v ≤ 20)) = true := by decide
  intro v hv
  unfold dwBlockRom at hv
  simp only [List.mem_append] at hv
  rcases hv with (hv | hv) | hv
  · exact of_decide_eq_true (List.all_eq_true.mp h1 v hv)
  · exact of_decide_eq_true (List.all_eq_true.mp h2 v hv)
  · exact of_decide_eq_true (List.all_eq_true.mp h3 v hv)

lemma dwBlockRom_block8 : ∀ (di : Fin 8) (s : Fin 4),
    (dwBlockRom.getD (0 + 8 * di.val + 2 * s.val) 0 : ℤ) = (block8[di.val].site s).1 ∧
    ((dwBlockRom.getD (0 + 8 * di.val + 2 * s.val + 1) 0 : ℤ) - 10) = (block8[di.val].site s).2 ∧
    1 ≤ dwBlockRom.getD (0 + 8 * di.val + 2 * s.val) 0 ∧
    dwBlockRom.getD (0 + 8 * di.val + 2 * s.val) 0 ≤ 20 ∧
    3 ≤ dwBlockRom.getD (0 + 8 * di.val + 2 * s.val + 1) 0 ∧
    dwBlockRom.getD (0 + 8 * di.val + 2 * s.val + 1) 0 ≤ 10 := by
  decide

lemma dwBlockRom_block9s : ∀ (di : Fin 9) (s : Fin 4),
    (dwBlockRom.getD (64 + 8 * di.val + 2 * s.val) 0 : ℤ) = (block9s[di.val].site s).1 ∧
    ((dwBlockRom.getD (64 + 8 * di.val + 2 * s.val + 1) 0 : ℤ) - 10) = (block9s[di.val].site s).2 ∧
    1 ≤ dwBlockRom.getD (64 + 8 * di.val + 2 * s.val) 0 ∧
    dwBlockRom.getD (64 + 8 * di.val + 2 * s.val) 0 ≤ 20 ∧
    3 ≤ dwBlockRom.getD (64 + 8 * di.val + 2 * s.val + 1) 0 ∧
    dwBlockRom.getD (64 + 8 * di.val + 2 * s.val + 1) 0 ≤ 10 := by
  decide

lemma dwBlockRom_block9t : ∀ (di : Fin 9) (s : Fin 4),
    (dwBlockRom.getD (136 + 8 * di.val + 2 * s.val) 0 : ℤ) = (block9t[di.val].site s).1 ∧
    ((dwBlockRom.getD (136 + 8 * di.val + 2 * s.val + 1) 0 : ℤ) - 10) = (block9t[di.val].site s).2 ∧
    1 ≤ dwBlockRom.getD (136 + 8 * di.val + 2 * s.val) 0 ∧
    dwBlockRom.getD (136 + 8 * di.val + 2 * s.val) 0 ≤ 20 ∧
    3 ≤ dwBlockRom.getD (136 + 8 * di.val + 2 * s.val + 1) 0 ∧
    dwBlockRom.getD (136 + 8 * di.val + 2 * s.val + 1) 0 ≤ 10 := by
  decide

attribute [local irreducible] dwBlockRom

/-- Pure Stage A specification: validate, 2D-compress sites, coalesce weights, check caps, compute params. -/
def dwStageARaw (params : DWCompileParams) (C_w D_w C_ab D_ab : ℕ) (xs : List ℕ) :
    Option (ℕ × List ℕ) :=
  match xs with
  | nS :: nW :: aZ :: bZ :: rest =>
    if 1 ≤ nS ∧ rest.length = 2 * nS + 3 * nW then
      let rawSiteXs : List ℕ := (List.range nS).map fun i => rest.getD (2 * i) 0
      let rawSiteYs : List ℕ := (List.range nS).map fun i => rest.getD (2 * i + 1) 0
      let rawEdges : List (ℕ × ℕ × ℕ) := (List.range nW).map fun j =>
        (rest.getD (2 * nS + 3 * j) 0,
         rest.getD (2 * nS + 3 * j + 1) 0,
         rest.getD (2 * nS + 3 * j + 2) 0)
      if rawEdges.all (fun e => decide (e.1 < nS ∧ e.2.1 < nS ∧ 0 < e.2.2)) then
        let xsZ : List ℤ := rawSiteXs.map zDec
        let ysZ : List ℤ := rawSiteYs.map zDec
        let compXs : List ℕ := xsZ.map (sec8Compress1DVal xsZ)
        let compYs : List ℕ := ysZ.map (sec8Compress1DVal ysZ)
        let compSitesFlat : List ℕ := (List.range nS).flatMap fun i =>
          [compXs.getD i 0, compYs.getD i 0]
        let cw := sec8CoalesceWeights nS rawEdges
        let m := cw.length
        let w_max0 := cw.foldl (fun acc e => max acc e.2.2) 0
        let w_max1 := max 1 w_max0
        let K_tot := (cw.map fun e => e.2.2).sum
        if w_max1 ≤ C_w * (nS + nW + 1) ^ D_w ∧
           aZ ≤ C_ab * (nS + 1) ^ D_ab ∧
           bZ ≤ C_ab * (nS + 1) ^ D_ab then
          let q := 12 + w_max0
          let N := nS * tileSize q
          let t := dwParamT params N K_tot
          let h := dwParamH params t
          let numWires := nS * (12 * q - 12) + K_tot
          let totalDiamonds :=
            nS * ((12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h)) +
            K_tot * (8 * t + 2 + 3 * h)
          let numSites := N + 4 * totalDiamonds
          let bOut := dwEmbedBudget nS q t numSites aZ bZ
          let cwFlat := cw.flatMap fun e => [e.1, e.2.1, e.2.2]
          some (bOut, [nS, m, q, t, h, aZ, bZ, N, K_tot, numWires, numSites] ++ compSitesFlat ++ cwFlat)
        else none
      else none
    else none
  | _ => none

/-- Pure Stage B helpers: flat coarse centers (shifted by `budget`) and flat coarse edges. -/
def stageBCoarseCenters (budget q : ℕ) (xs : List ℕ) (nS : ℕ) : List ℕ :=
  let ts := 12 * q - 11
  (List.range nS).flatMap fun vIdx =>
    let px := xs.getD (11 + 2 * vIdx) 0
    let py := xs.getD (11 + 2 * vIdx + 1) 0
    (List.range ts).flatMap fun loc =>
      let c := coarseCenterShift budget q px py loc
      [c.1, c.2]

def stageBInternalEdges (q nS : ℕ) : List ℕ :=
  let ts := 12 * q - 11
  let oLen := 6 * q - 5
  let iLen := 6 * q - 6
  (List.range nS).flatMap fun vIdx =>
    let base := vIdx * ts
    ((List.range (oLen - 1)).flatMap fun i => [base + i, base + i + 1, 0]) ++
    ((List.range (iLen - 1)).flatMap fun j => [base + oLen + j, base + oLen + j + 1, 0]) ++
    [base + oLen, base, 1]

def stageBContactEdges (q : ℕ) (xs : List ℕ) (nS m : ℕ) : List ℕ :=
  let ts := 12 * q - 11
  (List.range m).flatMap fun eIdx =>
    let u := xs.getD (11 + 2 * nS + 3 * eIdx) 0
    let v := xs.getD (11 + 2 * nS + 3 * eIdx + 1) 0
    let k := xs.getD (11 + 2 * nS + 3 * eIdx + 2) 0
    let d := triDirOfNat (xs.getD (11 + 2 * u) 0) (xs.getD (11 + 2 * u + 1) 0)
                         (xs.getD (11 + 2 * v) 0) (xs.getD (11 + 2 * v + 1) 0)
    let dOpp := (d + 3) % 6
    (List.range k).flatMap fun idx =>
      let r := 6 + idx
      let iU := d * q + r - 5
      let iV := dOpp * q + (q - r) - 5
      [u * ts + iU, v * ts + iV, 2]

/-- Pure Stage B specification: builds shifted `coarseCenters` and flat `coarseEdges`. -/
def dwStageBRaw (budget : ℕ) (xs : List ℕ) : Option (ℕ × List ℕ) :=
  if 11 ≤ xs.length then
    let nS := xs.getD 0 0
    let m := xs.getD 1 0
    let q := xs.getD 2 0
    let t := xs.getD 3 0
    let h := xs.getD 4 0
    let aZ := xs.getD 5 0
    let bZ := xs.getD 6 0
    let N := xs.getD 7 0
    let K_tot := xs.getD 8 0
    let numWires := xs.getD 9 0
    let numSites := xs.getD 10 0
    if 1 ≤ nS ∧ 12 ≤ q ∧ 12 ≤ t ∧ 3 * h + 2 ≤ t ∧
       xs.length = 11 + 2 * nS + 3 * m ∧
       N = nS * (12 * q - 11) ∧
       numWires = nS * (12 * q - 12) + K_tot ∧
       nS ≤ budget ∧ m ≤ budget ∧ q ≤ budget ∧ t ≤ budget ∧
       N ≤ budget ∧ K_tot ≤ budget ∧ numWires ≤ budget ∧ numSites ≤ budget ∧
       (20 * t + 1) * ((3 * q + 1) * (2 * nS) + q) + 7 ≤ budget ∧
       (List.range nS).all (fun i =>
         decide (xs.getD (11 + 2 * i) 0 ≤ 2 * nS ∧ xs.getD (11 + 2 * i + 1) 0 ≤ 2 * nS)) ∧
       (List.range m).all (fun j =>
         decide (xs.getD (11 + 2 * nS + 3 * j) 0 < nS ∧
                 xs.getD (11 + 2 * nS + 3 * j + 1) 0 < nS ∧
                 1 ≤ xs.getD (11 + 2 * nS + 3 * j + 2) 0 ∧
                 12 + xs.getD (11 + 2 * nS + 3 * j + 2) 0 ≤ q)) ∧
       ((List.range m).map fun j => xs.getD (11 + 2 * nS + 3 * j + 2) 0).sum = K_tot then
      some (budget,
        [nS, q, t, h, aZ, bZ, N, numWires, numSites] ++
        stageBCoarseCenters budget q xs nS ++
        stageBInternalEdges q nS ++
        stageBContactEdges q xs nS m)
    else none
  else none

/-- Pure Stage C helpers: wire-extra-block count and physical site emission from `dwBlockRom`. -/
def wireExtraOfCode (h kCode : ℕ) : ℕ :=
  if kCode = 0 then 1 else if kCode = 1 then 2 * h else 3 * h

def emitRotatedSiteNat (S_loc S_big d origX origY pX pY : ℕ) : List ℕ :=
  let r := rotNShift S_loc d pX pY
  let gX := origX + r.1 - S_loc
  let gY := origY + r.2 - S_loc
  [shiftToZEnc S_big gX, shiftToZEnc S_big gY]

def emitFwdBlockNat (S_loc S_big d origX origY blkBase nD xShift : ℕ) : List ℕ :=
  (List.range nD).flatMap fun di =>
    (List.range 4).flatMap fun slot =>
      let rx := dwBlockRom.getD (blkBase + 8 * di + 2 * slot) 0
      let ry10 := dwBlockRom.getD (blkBase + 8 * di + 2 * slot + 1) 0
      emitRotatedSiteNat S_loc S_big d origX origY (S_loc + xShift + rx) (S_loc + ry10 - 10)

def emitFarBlockNat (S_phys S_loc S_big d origX origY blkBase : ℕ) : List ℕ :=
  (List.range 9).flatMap fun di =>
    let rDi := 8 - di
    (List.range 4).flatMap fun slot =>
      let rSlot := 3 * (if slot = 0 then 1 else 0) + (if slot = 1 then 1 else 0) + 2 * (if slot = 2 then 1 else 0)
      let rx := dwBlockRom.getD (blkBase + 8 * rDi + 2 * rSlot) 0
      let ry10 := dwBlockRom.getD (blkBase + 8 * rDi + 2 * rSlot + 1) 0
      emitRotatedSiteNat S_loc S_big d origX origY (S_loc + S_phys - rx) (S_loc + 10 - ry10)

def emitCenterSitesNat (budget t : ℕ) (xs : List ℕ) (N : ℕ) : List ℕ :=
  let S_phys := 20 * t + 1
  let S_big := 4 * S_phys * budget + 200
  let S_off := S_big - S_phys * budget
  (List.range N).flatMap fun c =>
    let cX := xs.getD (9 + 2 * c) 0
    let cY := xs.getD (9 + 2 * c + 1) 0
    [shiftToZEnc S_big (S_phys * cX + S_off), shiftToZEnc S_big (S_phys * cY + S_off)]

def emitWireSitesNat (budget q t h : ℕ) (xs : List ℕ) (N w : ℕ) : List ℕ :=
  let S_phys := 20 * t + 1
  let S_big := 4 * S_phys * budget + 200
  let S_loc := 20 * t + 50
  let S_off := S_big - S_phys * budget
  let u := xs.getD (9 + 2 * N + 3 * w) 0
  let v := xs.getD (9 + 2 * N + 3 * w + 1) 0
  let kCode := xs.getD (9 + 2 * N + 3 * w + 2) 0
  let uX := xs.getD (9 + 2 * u) 0
  let uY := xs.getD (9 + 2 * u + 1) 0
  let vX := xs.getD (9 + 2 * v) 0
  let vY := xs.getD (9 + 2 * v + 1) 0
  let d := triDirOfNat uX uY vX vY
  let dOpp := (d + 3) % 6
  let rotU := centerRotNat q u
  let rotV := centerRotNat q v
  let tsBlk := if d = rotU then 136 else 64
  let teBlk := if dOpp = rotV then 136 else 64
  let jExtra := wireExtraOfCode h kCode
  let origX := S_phys * uX + S_off
  let origY := S_phys * uY + S_off
  emitFwdBlockNat S_loc S_big d origX origY tsBlk 9 0 ++
  ((List.range (t - 2)).flatMap fun idx =>
    let blkB := if idx < jExtra then 64 else 0
    let nD := if idx < jExtra then 9 else 8
    emitFwdBlockNat S_loc S_big d origX origY blkB nD (20 * (idx + 1))) ++
  emitFarBlockNat S_phys S_loc S_big d origX origY teBlk

/-- Pure Stage C specification: embeds every center and wire into `packDWEmbedPayload`. -/
def dwStageCRaw (budget : ℕ) (xs : List ℕ) : Option (ℕ × List ℕ) :=
  if 9 ≤ xs.length then
    let nS := xs.getD 0 0
    let q := xs.getD 1 0
    let t := xs.getD 2 0
    let h := xs.getD 3 0
    let aZ := xs.getD 4 0
    let bZ := xs.getD 5 0
    let N := xs.getD 6 0
    let numWires := xs.getD 7 0
    let numSites := xs.getD 8 0
    if 1 ≤ nS ∧ 12 ≤ q ∧ 12 ≤ t ∧ 3 * h + 2 ≤ t ∧
       N = nS * (12 * q - 11) ∧
       xs.length = 9 + 2 * N + 3 * numWires ∧
       nS ≤ budget ∧ q ≤ budget ∧ t ≤ budget ∧ N ≤ budget ∧ numWires ≤ budget ∧ numSites ≤ budget ∧
       (List.range (2 * N)).all (fun j => decide (xs.getD (9 + j) 0 ≤ 2 * budget)) ∧
       (List.range numWires).all (fun w =>
         decide (xs.getD (9 + 2 * N + 3 * w) 0 < N ∧
                 xs.getD (9 + 2 * N + 3 * w + 1) 0 < N ∧
                 xs.getD (9 + 2 * N + 3 * w + 2) 0 ≤ 2)) ∧
       N + ((List.range numWires).map fun w =>
         4 * (8 * t + 2 + wireExtraOfCode h (xs.getD (9 + 2 * N + 3 * w + 2) 0))).sum = numSites then
      let flatEdges := (List.range (3 * numWires)).map fun j => xs.getD (9 + 2 * N + j) 0
      let flatSites := emitCenterSitesNat budget t xs N ++
        (List.range numWires).flatMap (emitWireSitesNat budget q t h xs N)
      some (budget, [nS, q, t, h, aZ, bZ, N, numWires, numSites] ++ flatEdges ++ flatSites)
    else none
  else none

/-- Stage A `Str → Str` function (`encBudgetList 0` → `encBudgetList bOut`). -/
def dwStageAFn (params : DWCompileParams) (C_w D_w C_ab D_ab : ℕ) : Str → Str :=
  liftBudgetListFn (fun _ xs => dwStageARaw params C_w D_w C_ab D_ab xs)

/-- Stage B `Str → Str` function (`encBudgetList bOut` → `encBudgetList bOut`). -/
def dwStageBFn : Str → Str :=
  liftBudgetListFn dwStageBRaw

/-- Stage C `Str → Str` function (`encBudgetList bOut` → `encBudgetList bOut`). -/
def dwStageCFn : Str → Str :=
  liftBudgetListFn dwStageCRaw

/-- End-to-end string function mapping `encNatList raw` to `encBudgetList bOut outPayload`. -/
def dwEmbedFn (params : DWCompileParams) (C_w D_w C_ab D_ab : ℕ) (s : Str) : Str :=
  dwStageCFn (dwStageBFn (dwStageAFn params C_w D_w C_ab D_ab (prependFalse s)))

/-! ### Pure Mathematical Bridge Proofs (`dwStageARaw_spec`, `dwStageBRaw_spec`, `dwStageCRaw_spec`, `dwEmbedFn_spec`) -/

private lemma foldl_max_init_max (l : List (ℕ × ℕ × ℕ)) (a b : ℕ) :
    l.foldl (fun acc e => max acc e.2.2) (max a b) =
      max a (l.foldl (fun acc e => max acc e.2.2) b) := by
  induction l generalizing b with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.foldl_cons, Nat.max_assoc]
    exact ih (max b x.2.2)

private lemma flatMap_pair_len {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.flatMap fun x => [f x, g x]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons _ tl ih => simp [ih]; omega

private lemma flatMap_triple_len {α : Type*} (l : List α) (f g h : α → ℕ) :
    (l.flatMap fun x => [f x, g x, h x]).length = 3 * l.length := by
  induction l with
  | nil => simp
  | cons _ tl ih => simp [ih]; omega

private lemma flatMap_pair_getD {α : Type*} (l : List α) (f g : α → ℕ) {i : ℕ} (hi : i < l.length) :
    (l.flatMap fun x => [f x, g x]).getD (2 * i) 0 = f (l[i]'hi) ∧
    (l.flatMap fun x => [f x, g x]).getD (2 * i + 1) 0 = g (l[i]'hi) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero => simp
    | succ k =>
      have hk : k < tl.length := by simp at hi; omega
      have h1 : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
      have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      rw [h2, h1]
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ,
        List.getD_cons_succ]
      exact ih hk

private lemma flatMap_triple_getD {α : Type*} (l : List α) (f g h : α → ℕ) {i : ℕ} (hi : i < l.length) :
    (l.flatMap fun x => [f x, g x, h x]).getD (3 * i) 0 = f (l[i]'hi) ∧
    (l.flatMap fun x => [f x, g x, h x]).getD (3 * i + 1) 0 = g (l[i]'hi) ∧
    (l.flatMap fun x => [f x, g x, h x]).getD (3 * i + 2) 0 = h (l[i]'hi) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero => simp
    | succ k =>
      have hk : k < tl.length := by simp at hi; omega
      have h0 : 3 * (k + 1) = (3 * k) + 1 + 1 + 1 := by omega
      have h1 : 3 * (k + 1) + 1 = (3 * k + 1) + 1 + 1 + 1 := by omega
      have h2 : 3 * (k + 1) + 2 = (3 * k + 2) + 1 + 1 + 1 := by omega
      rw [h2, h1, h0]
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ,
        List.getD_cons_succ]
      exact ih hk

private lemma getD_append_left {α : Type*} (a b : List α) (d : α) {i : ℕ} (hi : i < a.length) :
    (a ++ b).getD i d = a.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_right {α : Type*} (a b : List α) (d : α) {i : ℕ} (hi : a.length ≤ i) :
    (a ++ b).getD i d = b.getD (i - a.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

/-- Pure Stage A mathematical specification. -/
theorem dwStageARaw_spec (params : DWCompileParams) (C_w D_w C_ab D_ab : ℕ)
    (sites : List Point) (weights : List (ℕ × ℕ × ℕ)) (α β : ℤ)
    (hnS : 1 ≤ sites.length)
    (hnd : sites.Nodup)
    (hws : ∀ e ∈ weights, e.1 < sites.length ∧ e.2.1 < sites.length ∧ 0 < e.2.2 ∧
      ∀ (hu : e.1 < sites.length) (hv : e.2.1 < sites.length),
        triAdj (sites[e.1]'hu) (sites[e.2.1]'hv))
    (hwcap : ((sec8CoalesceWeights sites.length weights).foldl (fun acc e => max acc e.2.2) 1) ≤
      C_w * (sites.length + weights.length + 1) ^ D_w)
    (haZ_cap : zEnc α ≤ C_ab * (sites.length + 1) ^ D_ab)
    (hbZ_cap : zEnc β ≤ C_ab * (sites.length + 1) ^ D_ab) :
    let G := sourceGraphOfRaw sites weights hnd hws
    let q := 12 + G.maxWeight
    let N := sites.length * tileSize q
    let t := dwParamT params N G.totalWeight
    let h := dwParamH params t
    let net := embedNetwork G q t h
    let bOut := dwEmbedBudget sites.length q t net.allSites.length (zEnc α) (zEnc β)
    let raw := [sites.length, weights.length, zEnc α, zEnc β] ++
      (sites.flatMap fun p => [zEnc p.1, zEnc p.2]) ++
      (weights.flatMap fun e => [e.1, e.2.1, e.2.2])
    dwStageARaw params C_w D_w C_ab D_ab raw =
      some (bOut,
        [sites.length, G.edges.length, q, t, h, zEnc α, zEnc β, N, G.totalWeight,
          (coarseEdges G q).length, net.allSites.length] ++
        (G.sites.flatMap fun p => [p.1.toNat, p.2.toNat]) ++
        (G.edges.flatMap fun e => [e.1, e.2.1, e.2.2])) := by
  intro G q N t h net bOut raw
  have hq12 : 12 ≤ q := by dsimp [q]; omega
  have ht12 : 12 ≤ t := dwParamT_ge_twelve params N G.totalWeight
  have hh_le : 3 * h ≤ t - 2 := three_mul_dwParamH_le params ht12
  have hspec := embedNetwork_spec G (q := q) (t := t) (h := h) le_rfl ht12 hh_le
  have hGs_len : G.sites.length = sites.length := sourceGraphOfRaw_sites_length sites weights hnd hws
  have hraw_cons : raw = sites.length :: weights.length :: zEnc α :: zEnc β ::
      ((sites.flatMap fun p => [zEnc p.1, zEnc p.2]) ++
       (weights.flatMap fun e => [e.1, e.2.1, e.2.2])) := by
    simp only [raw, List.cons_append, List.nil_append, List.append_assoc]
  set sFlat := sites.flatMap fun p => [zEnc p.1, zEnc p.2]
  set wFlat := weights.flatMap fun e => [e.1, e.2.1, e.2.2]
  have hsFlat_len : sFlat.length = 2 * sites.length := flatMap_pair_len sites _ _
  have hwFlat_len : wFlat.length = 3 * weights.length := flatMap_triple_len weights _ _ _
  have hrest_len : (sFlat ++ wFlat).length = 2 * sites.length + 3 * weights.length := by
    rw [List.length_append, hsFlat_len, hwFlat_len]
  have hrawXs : (List.range sites.length).map (fun i => (sFlat ++ wFlat).getD (2 * i) 0) =
      sites.map (fun p => zEnc p.1) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_map, List.getElem_range]
    have hi' : i < sites.length := by simpa using hi
    rw [getD_append_left _ _ _ (by rw [hsFlat_len]; omega)]
    exact (flatMap_pair_getD sites (fun p => zEnc p.1) (fun p => zEnc p.2) hi').1
  have hrawYs : (List.range sites.length).map (fun i => (sFlat ++ wFlat).getD (2 * i + 1) 0) =
      sites.map (fun p => zEnc p.2) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_map, List.getElem_range]
    have hi' : i < sites.length := by simpa using hi
    rw [getD_append_left _ _ _ (by rw [hsFlat_len]; omega)]
    exact (flatMap_pair_getD sites (fun p => zEnc p.1) (fun p => zEnc p.2) hi').2
  have hrawEs : (List.range weights.length).map (fun j =>
      ((sFlat ++ wFlat).getD (2 * sites.length + 3 * j) 0,
       (sFlat ++ wFlat).getD (2 * sites.length + 3 * j + 1) 0,
       (sFlat ++ wFlat).getD (2 * sites.length + 3 * j + 2) 0)) = weights := by
    apply List.ext_getElem (by simp)
    intro j hj _
    simp only [List.getElem_map, List.getElem_range]
    have hj' : j < weights.length := by simpa using hj
    have h0 : (sFlat ++ wFlat).getD (2 * sites.length + 3 * j) 0 = wFlat.getD (3 * j) 0 := by
      rw [getD_append_right _ _ _ (by omega), hsFlat_len]; simp
    have h1 : (sFlat ++ wFlat).getD (2 * sites.length + 3 * j + 1) 0 = wFlat.getD (3 * j + 1) 0 := by
      rw [getD_append_right _ _ _ (by omega), hsFlat_len]; congr 1; omega
    have h2 : (sFlat ++ wFlat).getD (2 * sites.length + 3 * j + 2) 0 = wFlat.getD (3 * j + 2) 0 := by
      rw [getD_append_right _ _ _ (by omega), hsFlat_len]; congr 1; omega
    rw [h0, h1, h2]
    have hg := flatMap_triple_getD weights (fun e => e.1) (fun e => e.2.1) (fun e => e.2.2) hj'
    exact Prod.ext hg.1 (Prod.ext hg.2.1 hg.2.2)
  have hall_ws : weights.all (fun e => decide (e.1 < sites.length ∧ e.2.1 < sites.length ∧ 0 < e.2.2)) = true := by
    rw [List.all_eq_true]; intro e he; simp [(hws e he).1, (hws e he).2.1, (hws e he).2.2.1]
  have hcomp_sites :
      ((List.range sites.length).flatMap fun i =>
        [(((sites.map (fun p => zEnc p.1)).map zDec).map
            (sec8Compress1DVal ((sites.map (fun p => zEnc p.1)).map zDec))).getD i 0,
         (((sites.map (fun p => zEnc p.2)).map zDec).map
            (sec8Compress1DVal ((sites.map (fun p => zEnc p.2)).map zDec))).getD i 0]) =
      G.sites.flatMap fun p => [p.1.toNat, p.2.toNat] := by
    have hxZ : (sites.map (fun p => zEnc p.1)).map zDec = sites.map Prod.fst := by
      rw [List.map_map]; exact List.map_congr_left fun p _ => by simp
    have hyZ : (sites.map (fun p => zEnc p.2)).map zDec = sites.map Prod.snd := by
      rw [List.map_map]; exact List.map_congr_left fun p _ => by simp
    rw [hxZ, hyZ]
    have hG_eq : G.sites = (List.range sites.length).map fun i =>
        ((sec8Compress1DVal (sites.map Prod.fst) ((sites.map Prod.fst).getD i 0) : ℤ),
         (sec8Compress1DVal (sites.map Prod.snd) ((sites.map Prod.snd).getD i 0) : ℤ)) := by
      apply List.ext_getElem (by simp [hGs_len])
      intro i hi _
      have hi' : i < sites.length := hGs_len ▸ hi
      change (compressPoints sites)[i]'(by rw [(compressPoints_spec sites).1]; exact hi') = _
      simp only [compressPoints, List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ (by simp [hi']), List.getD_eq_getElem _ _ (by simp [hi']),
        List.getElem_map, List.getElem_map]
      ext
      · exact (sec8Compress1DVal_eq_compressLookup (sites.map Prod.fst)
          (List.mem_map.mpr ⟨sites[i]'hi', List.getElem_mem hi', rfl⟩)).symm
      · exact (sec8Compress1DVal_eq_compressLookup (sites.map Prod.snd)
          (List.mem_map.mpr ⟨sites[i]'hi', List.getElem_mem hi', rfl⟩)).symm
    rw [hG_eq, List.flatMap_map]
    refine congrArg List.flatten (List.map_congr_left fun i hi => ?_)
    have hi' : i < sites.length := List.mem_range.mp hi
    have hgx : ((sites.map Prod.fst).map (sec8Compress1DVal (sites.map Prod.fst))).getD i 0 =
        sec8Compress1DVal (sites.map Prod.fst) ((sites.map Prod.fst).getD i 0) := by
      rw [List.getD_eq_getElem _ _ (by simp [hi']), List.getD_eq_getElem _ _ (by simp [hi']), List.getElem_map]
    have hgy : ((sites.map Prod.snd).map (sec8Compress1DVal (sites.map Prod.snd))).getD i 0 =
        sec8Compress1DVal (sites.map Prod.snd) ((sites.map Prod.snd).getD i 0) := by
      rw [List.getD_eq_getElem _ _ (by simp [hi']), List.getD_eq_getElem _ _ (by simp [hi']), List.getElem_map]
    rw [hgx, hgy]
    simp only [Int.toNat_natCast]
  have hw_max1_eq : max 1 G.maxWeight =
      (sec8CoalesceWeights sites.length weights).foldl (fun acc e => max acc e.2.2) 1 := by
    have h1 := foldl_max_init_max (sec8CoalesceWeights sites.length weights) 1 0
    simpa [SourceGraph.maxWeight, G, sourceGraphOfRaw] using h1.symm
  have hnumWires_eq : sites.length * (12 * q - 12) + G.totalWeight = (coarseEdges G q).length := by
    rw [coarseEdges_length G hq12, hGs_len]
  have hnumSites_eq :
      N + 4 * (sites.length * ((12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h)) +
               G.totalWeight * (8 * t + 2 + 3 * h)) = net.allSites.length := by
    have h1 := hspec.2.2.2.2.2.1
    have h2 := hspec.2.2.2.2.2.2.1
    rw [h1, h2, hGs_len]; rfl
  rw [hraw_cons]
  unfold dwStageARaw
  simp only [hnS, hrest_len, and_self, ↓reduceIte, hrawXs, hrawYs, hrawEs, hall_ws]
  have hw0_eq : (sec8CoalesceWeights sites.length weights).foldl (fun acc e => max acc e.2.2) 0 = G.maxWeight := rfl
  have hkt_eq : ((sec8CoalesceWeights sites.length weights).map fun e => e.2.2).sum = G.totalWeight := rfl
  rw [hw0_eq, hkt_eq]
  rw [ite_eq_left (⟨hw_max1_eq.symm ▸ hwcap, haZ_cap, hbZ_cap⟩ :
    max 1 G.maxWeight ≤ C_w * (sites.length + weights.length + 1) ^ D_w ∧
    zEnc α ≤ C_ab * (sites.length + 1) ^ D_ab ∧
    zEnc β ≤ C_ab * (sites.length + 1) ^ D_ab)]
  change some (dwEmbedBudget sites.length q t
      (N + 4 * (sites.length * ((12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h)) +
                G.totalWeight * (8 * t + 2 + 3 * h))) (zEnc α) (zEnc β),
      [sites.length, G.edges.length, q, t, h, zEnc α, zEnc β, N, G.totalWeight,
        sites.length * (12 * q - 12) + G.totalWeight,
        N + 4 * (sites.length * ((12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h)) +
                 G.totalWeight * (8 * t + 2 + 3 * h))] ++
      ((List.range sites.length).flatMap fun i =>
        [(((sites.map (fun p => zEnc p.1)).map zDec).map
            (sec8Compress1DVal ((sites.map (fun p => zEnc p.1)).map zDec))).getD i 0,
         (((sites.map (fun p => zEnc p.2)).map zDec).map
            (sec8Compress1DVal ((sites.map (fun p => zEnc p.2)).map zDec))).getD i 0]) ++
      (G.edges.flatMap fun e => [e.1, e.2.1, e.2.2])) = _
  rw [hcomp_sites, hnumWires_eq, hnumSites_eq]

/-- Pure Stage B mathematical specification. -/
theorem dwStageBRaw_spec (params : DWCompileParams)
    (sites : List Point) (weights : List (ℕ × ℕ × ℕ)) (α β : ℤ)
    (hnS : 1 ≤ sites.length)
    (hnd : sites.Nodup)
    (hws : ∀ e ∈ weights, e.1 < sites.length ∧ e.2.1 < sites.length ∧ 0 < e.2.2 ∧
      ∀ (hu : e.1 < sites.length) (hv : e.2.1 < sites.length),
        triAdj (sites[e.1]'hu) (sites[e.2.1]'hv)) :
    let G := sourceGraphOfRaw sites weights hnd hws
    let q := 12 + G.maxWeight
    let N := sites.length * tileSize q
    let t := dwParamT params N G.totalWeight
    let h := dwParamH params t
    let net := embedNetwork G q t h
    let bOut := dwEmbedBudget sites.length q t net.allSites.length (zEnc α) (zEnc β)
    let xsA :=
      [sites.length, G.edges.length, q, t, h, zEnc α, zEnc β, N, G.totalWeight,
        (coarseEdges G q).length, net.allSites.length] ++
      (G.sites.flatMap fun p => [p.1.toNat, p.2.toNat]) ++
      (G.edges.flatMap fun e => [e.1, e.2.1, e.2.2])
    dwStageBRaw bOut xsA =
      some (bOut,
        [sites.length, q, t, h, zEnc α, zEnc β, N, (coarseEdges G q).length, net.allSites.length] ++
        ((coarseCenters G q).flatMap fun c => [(c.1 + (bOut : ℤ)).toNat, (c.2 + (bOut : ℤ)).toNat]) ++
        ((coarseEdges G q).flatMap fun e => [e.u, e.v, wireKindCode e.kind])) := by
  intro G q N t h net bOut xsA
  have hq12 : 12 ≤ q := by dsimp [q]; omega
  have ht12 : 12 ≤ t := dwParamT_ge_twelve params N G.totalWeight
  have hh_le : 3 * h ≤ t - 2 := three_mul_dwParamH_le params ht12
  have hspec := embedNetwork_spec G (q := q) (t := t) (h := h) le_rfl ht12 hh_le
  have hGs_len : G.sites.length = sites.length := sourceGraphOfRaw_sites_length sites weights hnd hws
  set cFlat := G.sites.flatMap fun p => [p.1.toNat, p.2.toNat]
  set eFlat := G.edges.flatMap fun e => [e.1, e.2.1, e.2.2]
  have hcFlat_len : cFlat.length = 2 * sites.length := by
    rw [flatMap_pair_len, hGs_len]
  have heFlat_len : eFlat.length = 3 * G.edges.length := flatMap_triple_len G.edges _ _ _
  have hxsA_len : xsA.length = 11 + 2 * sites.length + 3 * G.edges.length := by
    dsimp only [xsA]
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [show (G.sites.flatMap fun p => [p.1.toNat, p.2.toNat]).length = 2 * sites.length from hcFlat_len,
      show (G.edges.flatMap fun e => [e.1, e.2.1, e.2.2]).length = 3 * G.edges.length from heFlat_len]
  -- Key inequalities against `bOut`
  have hnumSites_eq := hspec.2.2.2.2.2.1
  have htd_eq := hspec.2.2.2.2.2.2.1
  have hnumWires_eq : (coarseEdges G q).length = sites.length * (12 * q - 12) + G.totalWeight := by
    rw [coarseEdges_length G hq12, hGs_len]
  have hcoord_le_bOut : (20 * t + 1) * ((3 * q + 1) * (2 * sites.length) + q) + 7 ≤ bOut := by
    dsimp [bOut, dwEmbedBudget]; omega
  have hcoarse_le_bOut : (3 * q + 1) * (2 * sites.length) + q ≤ bOut := by
    have h1 : 1 * ((3 * q + 1) * (2 * sites.length) + q) ≤ (20 * t + 1) * ((3 * q + 1) * (2 * sites.length) + q) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hN_le_numSites : N ≤ net.allSites.length := by
    dsimp only [N, tileSize]; rw [hnumSites_eq, hGs_len]; omega
  have hnumSites_le_bOut : net.allSites.length ≤ bOut := by dsimp [bOut, dwEmbedBudget]; omega
  have hN_le_bOut : N ≤ bOut := le_trans hN_le_numSites hnumSites_le_bOut
  have hnS_le_bOut : sites.length ≤ bOut := by
    have h1 : sites.length * 1 ≤ sites.length * tileSize q :=
      Nat.mul_le_mul_left _ (by unfold tileSize; omega)
    omega
  have hq_le_bOut : q ≤ bOut := by
    have h1 : 1 * (12 * q - 11) ≤ sites.length * tileSize q :=
      Nat.mul_le_mul_right _ hnS
    omega
  have ht_le_bOut : t ≤ bOut := by
    have h1 : (20 * t + 1) * 1 ≤ (20 * t + 1) * ((3 * q + 1) * (2 * sites.length) + q) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hnumWires_le_td : (coarseEdges G q).length ≤ net.totalDiamonds := by
    rw [hnumWires_eq, htd_eq, hGs_len]
    have h1 : 12 * q - 12 ≤ (12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h) := by
      have : (12 * q - 13) * 1 ≤ (12 * q - 13) * (8 * t + 3) := Nat.mul_le_mul_left _ (by omega)
      omega
    have h2 : sites.length * (12 * q - 12) ≤ sites.length * ((12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h)) :=
      Nat.mul_le_mul_left _ h1
    have h3 : G.totalWeight * 1 ≤ G.totalWeight * (8 * t + 2 + 3 * h) := Nat.mul_le_mul_left _ (by omega)
    omega
  have htd_le_numSites : net.totalDiamonds ≤ net.allSites.length := by
    dsimp only [net]; rw [hnumSites_eq]; omega
  have hnumWires_le_bOut : (coarseEdges G q).length ≤ bOut :=
    le_trans hnumWires_le_td (le_trans htd_le_numSites hnumSites_le_bOut)
  have hKtot_le_bOut : G.totalWeight ≤ bOut := by omega
  have hm_le_Ktot : G.edges.length ≤ G.totalWeight := by
    have haux : ∀ l : List (ℕ × ℕ × ℕ), (∀ e ∈ l, 1 ≤ e.2.2) → l.length ≤ (l.map fun e => e.2.2).sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro ha
        have h1 := ha a List.mem_cons_self
        have h2 := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        simp; omega
    exact haux G.edges (fun e he => (G.edges_valid e he).2.2.1)
  have hm_le_bOut : G.edges.length ≤ bOut := le_trans hm_le_Ktot hKtot_le_bOut
  -- Accessors into `xsA`
  have hgetC : ∀ i (hi : i < sites.length),
      xsA.getD (11 + 2 * i) 0 = (G.sites[i]'(hGs_len.symm ▸ hi)).1.toNat ∧
      xsA.getD (11 + 2 * i + 1) 0 = (G.sites[i]'(hGs_len.symm ▸ hi)).2.toNat := by
    intro i hi
    have h11 : xsA = [sites.length, G.edges.length, q, t, h, zEnc α, zEnc β, N, G.totalWeight,
        (coarseEdges G q).length, net.allSites.length] ++ (cFlat ++ eFlat) := by
      simp only [xsA, cFlat, eFlat, List.append_assoc]
    have hhl : ([sites.length, G.edges.length, q, t, h, zEnc α, zEnc β, N, G.totalWeight,
        (coarseEdges G q).length, net.allSites.length] : List ℕ).length = 11 := rfl
    have hpair := flatMap_pair_getD G.sites (fun p => p.1.toNat) (fun p => p.2.toNat) (hGs_len.symm ▸ hi)
    constructor
    · rw [h11, getD_append_right _ _ _ (by rw [hhl]; omega), hhl,
        show 11 + 2 * i - 11 = 2 * i by omega, getD_append_left _ _ _ (by omega)]
      exact hpair.1
    · rw [h11, getD_append_right _ _ _ (by rw [hhl]; omega), hhl,
        show 11 + 2 * i + 1 - 11 = 2 * i + 1 by omega, getD_append_left _ _ _ (by omega)]
      exact hpair.2
  have hgetE : ∀ j (hj : j < G.edges.length),
      xsA.getD (11 + 2 * sites.length + 3 * j) 0 = (G.edges[j]'hj).1 ∧
      xsA.getD (11 + 2 * sites.length + 3 * j + 1) 0 = (G.edges[j]'hj).2.1 ∧
      xsA.getD (11 + 2 * sites.length + 3 * j + 2) 0 = (G.edges[j]'hj).2.2 := by
    intro j hj
    have h11 : xsA = ([sites.length, G.edges.length, q, t, h, zEnc α, zEnc β, N, G.totalWeight,
        (coarseEdges G q).length, net.allSites.length] ++ cFlat) ++ eFlat := rfl
    have hplen : ([sites.length, G.edges.length, q, t, h, zEnc α, zEnc β, N, G.totalWeight,
        (coarseEdges G q).length, net.allSites.length] ++ cFlat).length = 11 + 2 * sites.length := by
      simp only [List.length_append, List.length_cons, List.length_nil, hcFlat_len]
    rw [h11, getD_append_right _ _ _ (by omega), getD_append_right _ _ _ (by omega),
      getD_append_right _ _ _ (by omega), hplen]
    have hs0 : 11 + 2 * sites.length + 3 * j - (11 + 2 * sites.length) = 3 * j := by omega
    have hs1 : 11 + 2 * sites.length + 3 * j + 1 - (11 + 2 * sites.length) = 3 * j + 1 := by omega
    have hs2 : 11 + 2 * sites.length + 3 * j + 2 - (11 + 2 * sites.length) = 3 * j + 2 := by omega
    rw [hs0, hs1, hs2]
    exact flatMap_triple_getD G.edges (fun e => e.1) (fun e => e.2.1) (fun e => e.2.2) hj
  have hall_sites : (List.range sites.length).all (fun i =>
      decide (xsA.getD (11 + 2 * i) 0 ≤ 2 * sites.length ∧ xsA.getD (11 + 2 * i + 1) 0 ≤ 2 * sites.length)) = true := by
    rw [List.all_eq_true]; intro i hi
    have hi' : i < sites.length := List.mem_range.mp hi
    rw [(hgetC i hi').1, (hgetC i hi').2]
    have hbd := (compressPoints_spec sites).2.2.2 (G.sites[i]'(hGs_len.symm ▸ hi')) (List.getElem_mem _)
    simp only [decide_eq_true_eq]; omega
  have hall_edges : (List.range G.edges.length).all (fun j =>
      decide (xsA.getD (11 + 2 * sites.length + 3 * j) 0 < sites.length ∧
              xsA.getD (11 + 2 * sites.length + 3 * j + 1) 0 < sites.length ∧
              1 ≤ xsA.getD (11 + 2 * sites.length + 3 * j + 2) 0 ∧
              12 + xsA.getD (11 + 2 * sites.length + 3 * j + 2) 0 ≤ q)) = true := by
    rw [List.all_eq_true]; intro j hj
    have hj' : j < G.edges.length := List.mem_range.mp hj
    have hg := hgetE j hj'
    rw [hg.1, hg.2.1, hg.2.2]
    have hv := G.edges_valid (G.edges[j]'hj') (List.getElem_mem hj')
    have hm := G.le_maxWeight (List.getElem_mem hj')
    simp only [decide_eq_true_eq]
    refine ⟨by omega, by omega, hv.2.2.1, by dsimp [q]; omega⟩
  have hsum_k : ((List.range G.edges.length).map fun j => xsA.getD (11 + 2 * sites.length + 3 * j + 2) 0).sum = G.totalWeight := by
    unfold SourceGraph.totalWeight
    congr 1
    apply List.ext_getElem (by simp)
    intro j hj _
    simp only [List.getElem_map, List.getElem_range]
    exact (hgetE j (by simpa using hj)).2.2
  -- Prove `stageBCoarseCenters` matches `(coarseCenters G q).flatMap ...`
  have hcenters_eq :
      stageBCoarseCenters bOut q xsA sites.length =
        (coarseCenters G q).flatMap fun c => [(c.1 + (bOut : ℤ)).toNat, (c.2 + (bOut : ℤ)).toNat] := by
    unfold stageBCoarseCenters coarseCenters tileCenters tileSize
    have hmapG : G.sites = (List.range sites.length).map fun vIdx => G.sites.getD vIdx (0, 0) := by
      apply List.ext_getElem (by simp [hGs_len])
      intro i hi _
      simp only [List.getElem_map, List.getElem_range]
      exact (List.getD_eq_getElem _ _ hi).symm
    conv_rhs => rw [hmapG, List.flatMap_map, List.flatMap_assoc]
    refine congrArg List.flatten (List.map_congr_left fun vIdx hv => ?_)
    have hv' : vIdx < sites.length := List.mem_range.mp hv
    have hvG : vIdx < G.sites.length := hGs_len.symm ▸ hv'
    rw [List.getD_eq_getElem _ _ hvG, List.flatMap_map]
    refine congrArg List.flatten (List.map_congr_left fun loc _ => ?_)
    have hbd := (compressPoints_spec sites).2.2.2 (G.sites[vIdx]'hvG) (List.getElem_mem hvG)
    have hpx_eq : ((G.sites[vIdx]'hvG).1.toNat : ℤ) = (G.sites[vIdx]'hvG).1 := by omega
    have hpy_eq : ((G.sites[vIdx]'hvG).2.toNat : ℤ) = (G.sites[vIdx]'hvG).2 := by omega
    have hcs := coarseCenterShift_spec (budget := bOut) (q := q) (nS := sites.length)
      (px := (G.sites[vIdx]'hvG).1.toNat) (py := (G.sites[vIdx]'hvG).2.toNat) (loc := loc)
      hq12 (by omega) (by omega) hcoarse_le_bOut
    rw [(hgetC vIdx hv').1, (hgetC vIdx hv').2]
    dsimp only at hcs ⊢
    rw [hpx_eq, hpy_eq, Prod.mk.eta] at hcs
    have h1 : (coarseCenterShift bOut q (G.sites[vIdx]'hvG).1.toNat (G.sites[vIdx]'hvG).2.toNat loc).1 =
        ((ptAdd (tileOrigin q (G.sites[vIdx]'hvG)) (tileLocalOffset q loc)).1 + (bOut : ℤ)).toNat := by omega
    have h2 : (coarseCenterShift bOut q (G.sites[vIdx]'hvG).1.toNat (G.sites[vIdx]'hvG).2.toNat loc).2 =
        ((ptAdd (tileOrigin q (G.sites[vIdx]'hvG)) (tileLocalOffset q loc)).2 + (bOut : ℤ)).toNat := by omega
    rw [h1, h2]
  -- Prove `stageBInternalEdges ++ stageBContactEdges` matches `(coarseEdges G q).flatMap ...`
  have hedges_eq :
      stageBInternalEdges q sites.length ++ stageBContactEdges q xsA sites.length G.edges.length =
        (coarseEdges G q).flatMap fun e => [e.u, e.v, wireKindCode e.kind] := by
    unfold coarseEdges
    rw [List.flatMap_append, hGs_len]
    congr 1
    · unfold stageBInternalEdges tileInternalEdges outerIdx innerIdx outerLen innerLen tileSize
      rw [List.flatMap_assoc]
      refine congrArg List.flatten (List.map_congr_left fun vIdx _ => ?_)
      simp [List.flatMap_append, List.flatMap_map, wireKindCode, Nat.add_assoc]
    · unfold stageBContactEdges
      have hmapE : G.edges = (List.range G.edges.length).map fun j => G.edges.getD j (0, 0, 0) := by
        apply List.ext_getElem (by simp)
        intro j hj _
        simp only [List.getElem_map, List.getElem_range]
        exact (List.getD_eq_getElem _ _ hj).symm
      conv_rhs => rw [hmapE, List.flatMap_map, List.flatMap_assoc]
      refine congrArg List.flatten (List.map_congr_left fun eIdx heIdx => ?_)
      have he' : eIdx < G.edges.length := List.mem_range.mp heIdx
      rw [List.getD_eq_getElem _ _ he']
      have hg := hgetE eIdx he'
      have hv := G.edges_valid (G.edges[eIdx]'he') (List.getElem_mem he')
      have hu_lt : (G.edges[eIdx]'he').1 < sites.length := by omega
      have hv_lt : (G.edges[eIdx]'he').2.1 < sites.length := by omega
      have hgu := hgetC (G.edges[eIdx]'he').1 hu_lt
      have hgv := hgetC (G.edges[eIdx]'he').2.1 hv_lt
      have hbdu := (compressPoints_spec sites).2.2.2 (G.sites[(G.edges[eIdx]'he').1]'(hGs_len.symm ▸ hu_lt)) (List.getElem_mem _)
      have hbdv := (compressPoints_spec sites).2.2.2 (G.sites[(G.edges[eIdx]'he').2.1]'(hGs_len.symm ▸ hv_lt)) (List.getElem_mem _)
      have hd_eq : triDirOfNat (xsA.getD (11 + 2 * (G.edges[eIdx]'he').1) 0)
            (xsA.getD (11 + 2 * (G.edges[eIdx]'he').1 + 1) 0)
            (xsA.getD (11 + 2 * (G.edges[eIdx]'he').2.1) 0)
            (xsA.getD (11 + 2 * (G.edges[eIdx]'he').2.1 + 1) 0) =
          (triDirOf (G.sites.getD (G.edges[eIdx]'he').1 (0, 0))
            (G.sites.getD (G.edges[eIdx]'he').2.1 (0, 0))).val := by
        rw [hgu.1, hgu.2, hgv.1, hgv.2,
          List.getD_eq_getElem _ _ (hGs_len.symm ▸ hu_lt),
          List.getD_eq_getElem _ _ (hGs_len.symm ▸ hv_lt)]
        exact triDirOfNat_eq (S := 0) (by omega) (by omega) (by omega) (by omega)
      rw [hg.1, hg.2.1, hg.2.2]
      dsimp only
      rw [hd_eq]
      unfold sourceEdgeContacts outerIdx tileSize LatticeEmbedding.oppDir
      simp [List.flatMap_map, wireKindCode]
  -- Combine into `dwStageBRaw`
  unfold dwStageBRaw
  rw [ite_eq_left (by omega : 11 ≤ xsA.length)]
  dsimp only
  have hx0 : xsA.getD 0 0 = sites.length := rfl
  have hx1 : xsA.getD 1 0 = G.edges.length := rfl
  have hx2 : xsA.getD 2 0 = q := rfl
  have hx3 : xsA.getD 3 0 = t := rfl
  have hx4 : xsA.getD 4 0 = h := rfl
  have hx5 : xsA.getD 5 0 = zEnc α := rfl
  have hx6 : xsA.getD 6 0 = zEnc β := rfl
  have hx7 : xsA.getD 7 0 = N := rfl
  have hx8 : xsA.getD 8 0 = G.totalWeight := rfl
  have hx9 : xsA.getD 9 0 = (coarseEdges G q).length := rfl
  have hx10 : xsA.getD 10 0 = net.allSites.length := rfl
  rw [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10]
  rw [ite_eq_left (⟨hnS, hq12, ht12, by omega, hxsA_len, rfl, hnumWires_eq,
      hnS_le_bOut, hm_le_bOut, hq_le_bOut, ht_le_bOut, hN_le_bOut, hKtot_le_bOut,
      hnumWires_le_bOut, hnumSites_le_bOut, hcoord_le_bOut, hall_sites, hall_edges, hsum_k⟩ : _)]
  rw [hcenters_eq]
  congr 1; congr 1
  rw [List.append_assoc, hedges_eq]

private lemma wireExtraOfCode_wireKindCode (h : ℕ) (k : WireKind) :
    wireExtraOfCode h (wireKindCode k) = wireExtraBlocks h k := by
  cases k <;> rfl

private lemma diamond_sites_flatMap_eq (d : LatticeDiamond) (f : Point → List ℕ) :
    d.sites.flatMap f = (List.range 4).flatMap fun slot =>
      f (d.site ⟨slot % 4, Nat.mod_lt _ (by decide)⟩) := by
  simp [LatticeDiamond.sites, LatticeDiamond.site, List.range_succ]

private lemma emitFwdBlockNat_eq {S_loc S_big d origX origY blkBase nD xShift : ℕ}
    {origin : Point} {B : List LatticeDiamond}
    (hSloc : xShift + 27 ≤ S_loc)
    (hSbig : |origin.1| + (S_loc : ℤ) ≤ (S_big : ℤ) ∧ |origin.2| + (S_loc : ℤ) ≤ (S_big : ℤ))
    (horigX : (origX : ℤ) = origin.1 + (S_big : ℤ))
    (horigY : (origY : ℤ) = origin.2 + (S_big : ℤ))
    (hBlen : B.length = nD)
    (hRom : ∀ (di : ℕ) (hdi : di < nD) (s : Fin 4),
      (dwBlockRom.getD (blkBase + 8 * di + 2 * s.val) 0 : ℤ) = ((B[di]'(hBlen.symm ▸ hdi)).site s).1 ∧
      ((dwBlockRom.getD (blkBase + 8 * di + 2 * s.val + 1) 0 : ℤ) - 10) = ((B[di]'(hBlen.symm ▸ hdi)).site s).2 ∧
      1 ≤ dwBlockRom.getD (blkBase + 8 * di + 2 * s.val) 0 ∧
      dwBlockRom.getD (blkBase + 8 * di + 2 * s.val) 0 ≤ 20 ∧
      3 ≤ dwBlockRom.getD (blkBase + 8 * di + 2 * s.val + 1) 0 ∧
      dwBlockRom.getD (blkBase + 8 * di + 2 * s.val + 1) 0 ≤ 10) :
    emitFwdBlockNat S_loc S_big d origX origY blkBase nD xShift =
      ((B.map (LatticeDiamond.mapPt (fun p => ptAdd origin (rotN d (ptAdd ((xShift : ℤ), 0) p))))).flatMap
        LatticeDiamond.sites).flatMap fun p => [zEnc p.1, zEnc p.2] := by
  have hBmap : B = (List.range nD).map fun di => B.getD di ⟨(0,0),(0,0),(0,0),(0,0)⟩ := by
    apply List.ext_getElem (by simp [hBlen])
    intro i hi _
    simp only [List.getElem_map, List.getElem_range]
    exact (List.getD_eq_getElem _ _ hi).symm
  conv_rhs => rw [hBmap, List.map_map, List.flatMap_map, List.flatMap_assoc]
  unfold emitFwdBlockNat
  refine congrArg List.flatten (List.map_congr_left fun di hdi => ?_)
  have hdi' : di < nD := List.mem_range.mp hdi
  have hdiB : di < B.length := hBlen.symm ▸ hdi'
  simp only [Function.comp_apply, List.getD_eq_getElem _ _ hdiB]
  rw [diamond_sites_flatMap_eq]
  refine congrArg List.flatten (List.map_congr_left fun slot hslot => ?_)
  have hsl : slot < 4 := List.mem_range.mp hslot
  set s : Fin 4 := ⟨slot, hsl⟩
  have hsmod : (⟨slot % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = s := by
    ext; exact Nat.mod_eq_of_lt hsl
  rw [hsmod, LatticeDiamond.site_mapPt]
  have hr := hRom di hdi' s
  set rx := dwBlockRom.getD (blkBase + 8 * di + 2 * slot) 0
  set ry10 := dwBlockRom.getD (blkBase + 8 * di + 2 * slot + 1) 0
  set pShift : Point := ptAdd ((xShift : ℤ), 0) ((B[di]'hdiB).site s)
  have hpX : ((S_loc + xShift + rx : ℕ) : ℤ) = pShift.1 + (S_loc : ℤ) := by
    dsimp [pShift, ptAdd]; rw [← hr.1]; omega
  have hpY : ((S_loc + ry10 - 10 : ℕ) : ℤ) = pShift.2 + (S_loc : ℤ) := by
    dsimp [pShift, ptAdd]; rw [← hr.2.1]; omega
  have hp_bd : |pShift.1| + |pShift.2| ≤ (S_loc : ℤ) := by
    have h1 : pShift.1 = (xShift : ℤ) + (rx : ℤ) := by dsimp [pShift, ptAdd]; rw [← hr.1]
    have h2 : pShift.2 = (ry10 : ℤ) - 10 := by dsimp [pShift, ptAdd]; rw [← hr.2.1]; ring
    rw [h1, h2, abs_of_nonneg (by omega), abs_of_nonpos (by omega)]
    omega
  have hrot := rotNShift_spec (S := S_loc) (d := d) hpX hpY hp_bd
  have hrot_bd : |(rotN d pShift).1| ≤ (S_loc : ℤ) ∧ |(rotN d pShift).2| ≤ (S_loc : ℤ) := by
    unfold rotN
    have hmod : d % 6 = 0 ∨ d % 6 = 1 ∨ d % 6 = 2 ∨ d % 6 = 3 ∨ d % 6 = 4 ∨ d % 6 = 5 := by omega
    have h1 := abs_add_le pShift.1 pShift.2
    have h2 : |-pShift.1 - pShift.2| ≤ |pShift.1| + |pShift.2| := by
      rw [show -pShift.1 - pShift.2 = -(pShift.1 + pShift.2) by ring, abs_neg]; exact h1
    rcases hmod with h | h | h | h | h | h <;> simp only [h, abs_neg] <;>
      exact ⟨by linarith [abs_nonneg pShift.1, abs_nonneg pShift.2],
             by linarith [abs_nonneg pShift.1, abs_nonneg pShift.2]⟩
  have hgX : ((origX + (rotNShift S_loc d (S_loc + xShift + rx) (S_loc + ry10 - 10)).1 - S_loc : ℕ) : ℤ) =
      (ptAdd origin (rotN d pShift)).1 + (S_big : ℤ) := by
    have hlo := (abs_le.mp (show |origin.1| ≤ (S_big : ℤ) - (S_loc : ℤ) by omega)).1
    have hro := (abs_le.mp hrot_bd.1).1
    dsimp [ptAdd]; omega
  have hgY : ((origY + (rotNShift S_loc d (S_loc + xShift + rx) (S_loc + ry10 - 10)).2 - S_loc : ℕ) : ℤ) =
      (ptAdd origin (rotN d pShift)).2 + (S_big : ℤ) := by
    have hlo := (abs_le.mp (show |origin.2| ≤ (S_big : ℤ) - (S_loc : ℤ) by omega)).1
    have hro := (abs_le.mp hrot_bd.2).1
    dsimp [ptAdd]; omega
  unfold emitRotatedSiteNat
  dsimp only
  rw [shiftToZEnc_eq hgX, shiftToZEnc_eq hgY]

private lemma revSlot_nat_eq (slot : ℕ) (hsl : slot < 4) :
    3 * (if slot = 0 then 1 else 0) + (if slot = 1 then 1 else 0) +
      2 * (if slot = 2 then 1 else 0) = (revSlot ⟨slot, hsl⟩).val := by
  interval_cases slot <;> rfl

private lemma emitFarBlockNat_eq {t S_loc S_big d origX origY blkBase : ℕ}
    {origin : Point} {te : Bool}
    (ht : 12 ≤ t)
    (hSloc : 20 * t + 27 ≤ S_loc)
    (hSbig : |origin.1| + (S_loc : ℤ) ≤ (S_big : ℤ) ∧ |origin.2| + (S_loc : ℤ) ≤ (S_big : ℤ))
    (horigX : (origX : ℤ) = origin.1 + (S_big : ℤ))
    (horigY : (origY : ℤ) = origin.2 + (S_big : ℤ))
    (hblk : blkBase = if te then 136 else 64) :
    emitFarBlockNat (20 * t + 1) S_loc S_big d origX origY blkBase =
      (((farBlock t te).map (LatticeDiamond.mapPt (fun p => ptAdd origin (rotN d p)))).flatMap
        LatticeDiamond.sites).flatMap fun p => [zEnc p.1, zEnc p.2] := by
  have hFlen : (farBlock t te).length = 9 := by
    unfold farBlock; rw [List.length_map, List.length_reverse, block9OfBool_length]
  have hBlen : (block9OfBool te).length = 9 := block9OfBool_length te
  have hFmap : farBlock t te = (List.range 9).map fun di => (farBlock t te).getD di ⟨(0,0),(0,0),(0,0),(0,0)⟩ := by
    apply List.ext_getElem (by simp [hFlen])
    intro i hi _
    simp only [List.getElem_map, List.getElem_range]
    exact (List.getD_eq_getElem _ _ hi).symm
  conv_rhs => rw [hFmap, List.map_map, List.flatMap_map, List.flatMap_assoc]
  unfold emitFarBlockNat
  refine congrArg List.flatten (List.map_congr_left fun di hdi => ?_)
  have hdi' : di < 9 := List.mem_range.mp hdi
  have hdiF : di < (farBlock t te).length := hFlen.symm ▸ hdi'
  simp only [Function.comp_apply, List.getD_eq_getElem _ _ hdiF]
  rw [diamond_sites_flatMap_eq]
  refine congrArg List.flatten (List.map_congr_left fun slot hslot => ?_)
  have hsl : slot < 4 := List.mem_range.mp hslot
  set s : Fin 4 := ⟨slot, hsl⟩
  have hsmod : (⟨slot % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = s := by
    ext; exact Nat.mod_eq_of_lt hsl
  rw [hsmod, LatticeDiamond.site_mapPt]
  -- Relate `(farBlock t te)[di].site s` to `(block9OfBool te)[8 - di].site (revSlot s)`
  have hFget : (farBlock t te)[di]'hdiF =
      (((block9OfBool te)[8 - di]'(by omega)).mapPt (ptSub (physScale t, 0))).reverse := by
    change (((block9OfBool te).reverse).map (fun dm => (dm.mapPt (ptSub (physScale t, 0))).reverse))[di]'hdiF = _
    rw [List.getElem_map, List.getElem_reverse]
    have hidx : (block9OfBool te).length - 1 - di = 8 - di := by omega
    simp only [hidx]
  rw [hFget, LatticeDiamond.site_reverse, LatticeDiamond.site_mapPt]
  have hrSlot_eq : 3 * (if slot = 0 then 1 else 0) + (if slot = 1 then 1 else 0) +
      2 * (if slot = 2 then 1 else 0) = (revSlot s).val := revSlot_nat_eq slot hsl
  rw [hrSlot_eq]
  have hr : (dwBlockRom.getD (blkBase + 8 * (8 - di) + 2 * (revSlot s).val) 0 : ℤ) =
        ((block9OfBool te)[8 - di]'(by omega) |>.site (revSlot s)).1 ∧
      ((dwBlockRom.getD (blkBase + 8 * (8 - di) + 2 * (revSlot s).val + 1) 0 : ℤ) - 10) =
        ((block9OfBool te)[8 - di]'(by omega) |>.site (revSlot s)).2 ∧
      1 ≤ dwBlockRom.getD (blkBase + 8 * (8 - di) + 2 * (revSlot s).val) 0 ∧
      dwBlockRom.getD (blkBase + 8 * (8 - di) + 2 * (revSlot s).val) 0 ≤ 20 ∧
      3 ≤ dwBlockRom.getD (blkBase + 8 * (8 - di) + 2 * (revSlot s).val + 1) 0 ∧
      dwBlockRom.getD (blkBase + 8 * (8 - di) + 2 * (revSlot s).val + 1) 0 ≤ 10 := by
    subst hblk
    cases te
    · simpa [block9OfBool] using dwBlockRom_block9s ⟨8 - di, by omega⟩ (revSlot s)
    · simpa [block9OfBool] using dwBlockRom_block9t ⟨8 - di, by omega⟩ (revSlot s)
  set rx := dwBlockRom.getD (blkBase + 8 * (8 - di) + 2 * (revSlot s).val) 0
  set ry10 := dwBlockRom.getD (blkBase + 8 * (8 - di) + 2 * (revSlot s).val + 1) 0
  set pLoc : Point := ptSub (physScale t, 0) (((block9OfBool te)[8 - di]'(by omega)).site (revSlot s))
  have hpX : ((S_loc + (20 * t + 1) - rx : ℕ) : ℤ) = pLoc.1 + (S_loc : ℤ) := by
    dsimp [pLoc, ptSub, physScale]; rw [← hr.1]; omega
  have hpY : ((S_loc + 10 - ry10 : ℕ) : ℤ) = pLoc.2 + (S_loc : ℤ) := by
    dsimp [pLoc, ptSub]; rw [← hr.2.1]; omega
  have hp_bd : |pLoc.1| + |pLoc.2| ≤ (S_loc : ℤ) := by
    have h1 : pLoc.1 = 20 * (t : ℤ) + 1 - (rx : ℤ) := by dsimp [pLoc, ptSub, physScale]; rw [← hr.1]
    have h2 : pLoc.2 = 10 - (ry10 : ℤ) := by dsimp [pLoc, ptSub]; rw [← hr.2.1]; ring
    rw [h1, h2, abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
    omega
  have hrot := rotNShift_spec (S := S_loc) (d := d) hpX hpY hp_bd
  have hrot_bd : |(rotN d pLoc).1| ≤ (S_loc : ℤ) ∧ |(rotN d pLoc).2| ≤ (S_loc : ℤ) := by
    unfold rotN
    have hmod : d % 6 = 0 ∨ d % 6 = 1 ∨ d % 6 = 2 ∨ d % 6 = 3 ∨ d % 6 = 4 ∨ d % 6 = 5 := by omega
    have h1 := abs_add_le pLoc.1 pLoc.2
    have h2 : |-pLoc.1 - pLoc.2| ≤ |pLoc.1| + |pLoc.2| := by
      rw [show -pLoc.1 - pLoc.2 = -(pLoc.1 + pLoc.2) by ring, abs_neg]; exact h1
    rcases hmod with h | h | h | h | h | h <;> simp only [h, abs_neg] <;>
      exact ⟨by linarith [abs_nonneg pLoc.1, abs_nonneg pLoc.2],
             by linarith [abs_nonneg pLoc.1, abs_nonneg pLoc.2]⟩
  have hgX : ((origX + (rotNShift S_loc d (S_loc + (20 * t + 1) - rx) (S_loc + 10 - ry10)).1 - S_loc : ℕ) : ℤ) =
      (ptAdd origin (rotN d pLoc)).1 + (S_big : ℤ) := by
    have hlo := (abs_le.mp (show |origin.1| ≤ (S_big : ℤ) - (S_loc : ℤ) by omega)).1
    have hro := (abs_le.mp hrot_bd.1).1
    dsimp [ptAdd]; omega
  have hgY : ((origY + (rotNShift S_loc d (S_loc + (20 * t + 1) - rx) (S_loc + 10 - ry10)).2 - S_loc : ℕ) : ℤ) =
      (ptAdd origin (rotN d pLoc)).2 + (S_big : ℤ) := by
    have hlo := (abs_le.mp (show |origin.2| ≤ (S_big : ℤ) - (S_loc : ℤ) by omega)).1
    have hro := (abs_le.mp hrot_bd.2).1
    dsimp [ptAdd]; omega
  unfold emitRotatedSiteNat
  dsimp only
  rw [shiftToZEnc_eq hgX, shiftToZEnc_eq hgY]

attribute [local irreducible] emitFwdBlockNat emitFarBlockNat

private lemma physScale_shift_eq {S_phys S_big bOut : ℕ} {z : ℤ}
    (hz : -(bOut : ℤ) ≤ z) (h2 : S_phys * bOut ≤ S_big) :
    ((S_phys * (z + (bOut : ℤ)).toNat + (S_big - S_phys * bOut) : ℕ) : ℤ) =
      (S_phys : ℤ) * z + (S_big : ℤ) := by
  have hto : ((z + (bOut : ℤ)).toNat : ℤ) = z + (bOut : ℤ) := by omega
  rw [Nat.cast_add, Nat.cast_mul, hto, Nat.cast_sub h2, Nat.cast_mul]
  ring

private lemma nearShift_le_Sloc (t : ℕ) : 0 + 27 ≤ 20 * t + 50 := by omega
private lemma midShift_le_Sloc {idx t : ℕ} (h : idx < t - 2) : 20 * (idx + 1) + 27 ≤ 20 * t + 50 := by omega
private lemma farShift_le_Sloc (t : ℕ) : 20 * t + 27 ≤ 20 * t + 50 := by omega

/-- Pure Stage C mathematical specification. -/
theorem dwStageCRaw_spec (params : DWCompileParams)
    (sites : List Point) (weights : List (ℕ × ℕ × ℕ)) (α β : ℤ)
    (hnS : 1 ≤ sites.length)
    (hnd : sites.Nodup)
    (hws : ∀ e ∈ weights, e.1 < sites.length ∧ e.2.1 < sites.length ∧ 0 < e.2.2 ∧
      ∀ (hu : e.1 < sites.length) (hv : e.2.1 < sites.length),
        triAdj (sites[e.1]'hu) (sites[e.2.1]'hv)) :
    let G := sourceGraphOfRaw sites weights hnd hws
    let q := 12 + G.maxWeight
    let N := sites.length * tileSize q
    let t := dwParamT params N G.totalWeight
    let h := dwParamH params t
    let net := embedNetwork G q t h
    let bOut := dwEmbedBudget sites.length q t net.allSites.length (zEnc α) (zEnc β)
    let xsB :=
      [sites.length, q, t, h, zEnc α, zEnc β, N, (coarseEdges G q).length, net.allSites.length] ++
      ((coarseCenters G q).flatMap fun c => [(c.1 + (bOut : ℤ)).toNat, (c.2 + (bOut : ℤ)).toNat]) ++
      ((coarseEdges G q).flatMap fun e => [e.u, e.v, wireKindCode e.kind])
    dwStageCRaw bOut xsB =
      some (bOut, packDWEmbedPayload sites.length q t h (zEnc α) (zEnc β) (coarseEdges G q) net.allSites) := by
  intro G q N t h net bOut xsB
  have hq12 : 12 ≤ q := by dsimp [q]; omega
  have ht12 : 12 ≤ t := dwParamT_ge_twelve params N G.totalWeight
  have hh_le : 3 * h ≤ t - 2 := three_mul_dwParamH_le params ht12
  have hspec := embedNetwork_spec G (q := q) (t := t) (h := h) le_rfl ht12 hh_le
  have hGs_len : G.sites.length = sites.length := sourceGraphOfRaw_sites_length sites weights hnd hws
  have hcs_len : (coarseCenters G q).length = N := by
    rw [coarseCenters_length, hGs_len]; rfl
  have hnumSites_eq := hspec.2.2.2.2.2.1
  have htd_eq := hspec.2.2.2.2.2.2.1
  have hnumWires_eq : (coarseEdges G q).length = sites.length * (12 * q - 12) + G.totalWeight := by
    rw [coarseEdges_length G hq12, hGs_len]
  have hcoord_le_bOut : (20 * t + 1) * ((3 * q + 1) * (2 * sites.length) + q) + 7 ≤ bOut := by
    dsimp [bOut, dwEmbedBudget]; omega
  have hcoarse_le_bOut : (3 * q + 1) * (2 * sites.length) + q ≤ bOut := by
    have h1 : 1 * ((3 * q + 1) * (2 * sites.length) + q) ≤ (20 * t + 1) * ((3 * q + 1) * (2 * sites.length) + q) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hN_le_numSites : N ≤ net.allSites.length := by
    dsimp only [N, tileSize]; rw [hnumSites_eq, hGs_len]; omega
  have hnumSites_le_bOut : net.allSites.length ≤ bOut := by dsimp [bOut, dwEmbedBudget]; omega
  have hN_le_bOut : N ≤ bOut := le_trans hN_le_numSites hnumSites_le_bOut
  have hnS_le_bOut : sites.length ≤ bOut := by
    have h1 : sites.length * 1 ≤ sites.length * tileSize q := Nat.mul_le_mul_left _ (by unfold tileSize; omega)
    omega
  have hq_le_bOut : q ≤ bOut := by
    have h1 : 1 * (12 * q - 11) ≤ sites.length * tileSize q := Nat.mul_le_mul_right _ hnS
    omega
  have ht_le_bOut : t ≤ bOut := by
    have h1 : (20 * t + 1) * 1 ≤ (20 * t + 1) * ((3 * q + 1) * (2 * sites.length) + q) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hnumWires_le_bOut : (coarseEdges G q).length ≤ bOut := by
    have h1 : (coarseEdges G q).length ≤ net.totalDiamonds := by
      rw [hnumWires_eq, htd_eq, hGs_len]
      have ha : 12 * q - 12 ≤ (12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h) := by
        have : (12 * q - 13) * 1 ≤ (12 * q - 13) * (8 * t + 3) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hb : sites.length * (12 * q - 12) ≤ sites.length * ((12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h)) :=
        Nat.mul_le_mul_left _ ha
      have hc : G.totalWeight * 1 ≤ G.totalWeight * (8 * t + 2 + 3 * h) := Nat.mul_le_mul_left _ (by omega)
      omega
    have htd_le_numSites : net.totalDiamonds ≤ net.allSites.length := by
      dsimp only [net]; rw [hnumSites_eq]; omega
    omega
  -- Coarse center coordinate bound: `∀ c ∈ coarseCenters G q, |c.1|, |c.2| ≤ bOut`
  have hcs_bd : ∀ c ∈ coarseCenters G q, |c.1| ≤ (bOut : ℤ) ∧ |c.2| ≤ (bOut : ℤ) := by
    intro c hc
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
    have hge := coarseCenters_getElem hq12 hidx
    dsimp only at hge
    rw [hge]
    have hv : idx / tileSize q < G.sites.length := by
      rw [coarseCenters_length] at hidx
      exact Nat.div_lt_of_lt_mul (by unfold tileSize; rw [Nat.mul_comm]; exact hidx)
    have hsp := (compressPoints_spec sites).2.2.2 (G.sites[idx / tileSize q]'hv) (List.getElem_mem hv)
    have htd := tileLocalOffset_triDist_le hq12 (idx % tileSize q)
    have hox : |(tileLocalOffset q (idx % tileSize q)).1| ≤ (q : ℤ) := by
      have h1 := le_max_left |(tileLocalOffset q (idx % tileSize q)).1 - 0|
        (max |(tileLocalOffset q (idx % tileSize q)).2 - 0|
          |((tileLocalOffset q (idx % tileSize q)).1 - 0) + ((tileLocalOffset q (idx % tileSize q)).2 - 0)|)
      simpa [triDist] using le_trans h1 htd
    have hoy : |(tileLocalOffset q (idx % tileSize q)).2| ≤ (q : ℤ) := by
      have h1 := le_trans (le_max_left |(tileLocalOffset q (idx % tileSize q)).2 - 0|
        |((tileLocalOffset q (idx % tileSize q)).1 - 0) + ((tileLocalOffset q (idx % tileSize q)).2 - 0)|)
        (le_max_right |(tileLocalOffset q (idx % tileSize q)).1 - 0| _)
      simpa [triDist] using le_trans h1 htd
    have hox_b := abs_le.mp hox
    have hoy_b := abs_le.mp hoy
    have hcoarse_le_bOutZ : (3 * (q : ℤ) + 1) * (2 * (sites.length : ℤ)) + (q : ℤ) ≤ (bOut : ℤ) := by
      exact_mod_cast hcoarse_le_bOut
    unfold ptAdd tileOrigin; dsimp only
    constructor <;> rw [abs_le] <;> constructor <;>
      nlinarith only [hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2, hox_b.1, hox_b.2, hoy_b.1, hoy_b.2, hcoarse_le_bOutZ]
  set csFlat := (coarseCenters G q).flatMap fun c => [(c.1 + (bOut : ℤ)).toNat, (c.2 + (bOut : ℤ)).toNat]
  set esFlat := (coarseEdges G q).flatMap fun e => [e.u, e.v, wireKindCode e.kind]
  have hcsFlat_len : csFlat.length = 2 * N := by rw [flatMap_pair_len, hcs_len]
  have hesFlat_len : esFlat.length = 3 * (coarseEdges G q).length := flatMap_triple_len _ _ _ _
  have hxsB_len : xsB.length = 9 + 2 * N + 3 * (coarseEdges G q).length := by
    dsimp only [xsB]
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [show ((coarseCenters G q).flatMap fun c => [(c.1 + (bOut : ℤ)).toNat, (c.2 + (bOut : ℤ)).toNat]).length = 2 * N from hcsFlat_len,
      show ((coarseEdges G q).flatMap fun e => [e.u, e.v, wireKindCode e.kind]).length = 3 * (coarseEdges G q).length from hesFlat_len]
  -- Accessors into `xsB`
  have hgetCS : ∀ c (hc : c < N),
      xsB.getD (9 + 2 * c) 0 = (((coarseCenters G q)[c]'(hcs_len.symm ▸ hc)).1 + (bOut : ℤ)).toNat ∧
      xsB.getD (9 + 2 * c + 1) 0 = (((coarseCenters G q)[c]'(hcs_len.symm ▸ hc)).2 + (bOut : ℤ)).toNat := by
    intro c hc
    have h9 : xsB = [sites.length, q, t, h, zEnc α, zEnc β, N, (coarseEdges G q).length, net.allSites.length] ++
        (csFlat ++ esFlat) := by simp only [xsB, csFlat, esFlat, List.append_assoc]
    have hhl : ([sites.length, q, t, h, zEnc α, zEnc β, N, (coarseEdges G q).length, net.allSites.length] : List ℕ).length = 9 := rfl
    have hpair := flatMap_pair_getD (coarseCenters G q) (fun p => (p.1 + (bOut : ℤ)).toNat)
      (fun p => (p.2 + (bOut : ℤ)).toNat) (hcs_len.symm ▸ hc)
    constructor
    · rw [h9, getD_append_right _ _ _ (by rw [hhl]; omega), hhl,
        show 9 + 2 * c - 9 = 2 * c by omega, getD_append_left _ _ _ (by omega)]
      exact hpair.1
    · rw [h9, getD_append_right _ _ _ (by rw [hhl]; omega), hhl,
        show 9 + 2 * c + 1 - 9 = 2 * c + 1 by omega, getD_append_left _ _ _ (by omega)]
      exact hpair.2
  have hgetES : ∀ w (hw : w < (coarseEdges G q).length),
      xsB.getD (9 + 2 * N + 3 * w) 0 = ((coarseEdges G q)[w]'hw).u ∧
      xsB.getD (9 + 2 * N + 3 * w + 1) 0 = ((coarseEdges G q)[w]'hw).v ∧
      xsB.getD (9 + 2 * N + 3 * w + 2) 0 = wireKindCode ((coarseEdges G q)[w]'hw).kind := by
    intro w hw
    have hplen : ([sites.length, q, t, h, zEnc α, zEnc β, N, (coarseEdges G q).length, net.allSites.length] ++ csFlat).length =
        9 + 2 * N := by simp only [List.length_append, List.length_cons, List.length_nil, hcsFlat_len]
    have h9 : xsB = ([sites.length, q, t, h, zEnc α, zEnc β, N, (coarseEdges G q).length, net.allSites.length] ++ csFlat) ++ esFlat := rfl
    rw [h9, getD_append_right _ _ _ (by omega), getD_append_right _ _ _ (by omega),
      getD_append_right _ _ _ (by omega), hplen]
    have hs0 : 9 + 2 * N + 3 * w - (9 + 2 * N) = 3 * w := by omega
    have hs1 : 9 + 2 * N + 3 * w + 1 - (9 + 2 * N) = 3 * w + 1 := by omega
    have hs2 : 9 + 2 * N + 3 * w + 2 - (9 + 2 * N) = 3 * w + 2 := by omega
    rw [hs0, hs1, hs2]
    exact flatMap_triple_getD (coarseEdges G q) (fun e => e.u) (fun e => e.v) (fun e => wireKindCode e.kind) hw
  have hall_cs : (List.range (2 * N)).all (fun j => decide (xsB.getD (9 + j) 0 ≤ 2 * bOut)) = true := by
    rw [List.all_eq_true]; intro j hj
    have hj' : j < 2 * N := List.mem_range.mp hj
    have hq2 : j / 2 < N := by omega
    have hbd := hcs_bd _ (List.getElem_mem (hcs_len.symm ▸ hq2))
    simp only [decide_eq_true_eq]
    rcases Nat.mod_two_eq_zero_or_one j with hm | hm
    · have hjeq : j = 2 * (j / 2) := by omega
      rw [hjeq, (hgetCS (j / 2) hq2).1]
      have := (abs_le.mp hbd.1).2; omega
    · have hjeq : j = 2 * (j / 2) + 1 := by omega
      have hadd : 9 + (2 * (j / 2) + 1) = 9 + 2 * (j / 2) + 1 := by omega
      rw [hjeq, hadd, (hgetCS (j / 2) hq2).2]
      have := (abs_le.mp hbd.2).2; omega
  have hall_es : (List.range (coarseEdges G q).length).all (fun w =>
      decide (xsB.getD (9 + 2 * N + 3 * w) 0 < N ∧
              xsB.getD (9 + 2 * N + 3 * w + 1) 0 < N ∧
              xsB.getD (9 + 2 * N + 3 * w + 2) 0 ≤ 2)) = true := by
    rw [List.all_eq_true]; intro w hw
    have hw' : w < (coarseEdges G q).length := List.mem_range.mp hw
    have hg := hgetES w hw'
    rw [hg.1, hg.2.1, hg.2.2]
    obtain ⟨hu, hv, _⟩ := coarseEdges_valid G le_rfl _ (List.getElem_mem hw')
    simp only [decide_eq_true_eq]
    refine ⟨hcs_len ▸ hu, hcs_len ▸ hv, ?_⟩
    cases ((coarseEdges G q)[w]'hw').kind <;> decide
  have hexp_sites : N + ((List.range (coarseEdges G q).length).map fun w =>
      4 * (8 * t + 2 + wireExtraOfCode h (xsB.getD (9 + 2 * N + 3 * w + 2) 0))).sum = net.allSites.length := by
    rw [hnumSites_eq, hGs_len]
    change N + _ = N + 4 * net.totalDiamonds
    congr 1
    dsimp only [net]
    unfold EmbeddedNetwork.totalDiamonds embedNetwork
    dsimp only
    rw [List.map_map, ← List.sum_map_mul_left]
    congr 1
    apply List.ext_getElem (by simp)
    intro w hw _
    have hw' : w < (coarseEdges G q).length := by simpa using hw
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    rw [(hgetES w hw').2.2, wireExtraOfCode_wireKindCode]
    unfold embedCoarseEdge
    rw [List.length_map, wireBlocks_length ht12 (wireExtraBlocks_le ht12 hh_le _)]
  -- Flat edges slice equals `esFlat`
  have hflatEdges_eq : ((List.range (3 * (coarseEdges G q).length)).map fun j => xsB.getD (9 + 2 * N + j) 0) = esFlat := by
    apply List.ext_getElem (by simp [hesFlat_len])
    intro j hj _
    have hj' : j < 3 * (coarseEdges G q).length := by simpa using hj
    have hplen : ([sites.length, q, t, h, zEnc α, zEnc β, N, (coarseEdges G q).length, net.allSites.length] ++ csFlat).length =
        9 + 2 * N := by simp only [List.length_append, List.length_cons, List.length_nil, hcsFlat_len]
    have h9 : xsB = ([sites.length, q, t, h, zEnc α, zEnc β, N, (coarseEdges G q).length, net.allSites.length] ++ csFlat) ++ esFlat := rfl
    simp only [List.getElem_map, List.getElem_range]
    rw [h9, getD_append_right _ _ _ (by omega), hplen]
    have hs : 9 + 2 * N + j - (9 + 2 * N) = j := by omega
    rw [hs, List.getD_eq_getElem _ _ (by omega)]
  -- Emitted center sites match `net.centers.flatMap ...`
  have hcenters_sites_eq :
      emitCenterSitesNat bOut t xsB N = net.centers.flatMap fun p => [zEnc p.1, zEnc p.2] := by
    unfold emitCenterSitesNat
    have hnc : net.centers = (List.range N).map fun c =>
        ptScale (physScale t) ((coarseCenters G q).getD c (0, 0)) := by
      apply List.ext_getElem (by simp [net, embedNetwork, hcs_len])
      intro c hc _
      have hc' : c < (coarseCenters G q).length := by simpa [net, embedNetwork] using hc
      dsimp only [net]; unfold embedNetwork
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ hc']
    rw [hnc, List.flatMap_map]
    refine congrArg List.flatten (List.map_congr_left fun c hc => ?_)
    have hc' : c < N := List.mem_range.mp hc
    have hcs' : c < (coarseCenters G q).length := hcs_len.symm ▸ hc'
    have hbd := hcs_bd _ (List.getElem_mem hcs')
    have hg := hgetCS c hc'
    rw [hg.1, hg.2, List.getD_eq_getElem _ _ hcs']
    set S_phys := 20 * t + 1
    set S_big := 4 * S_phys * bOut + 200
    have hSphys_le : S_phys * bOut ≤ S_big := by
      dsimp [S_big]; have : S_phys * bOut ≤ (4 * S_phys) * bOut := Nat.mul_le_mul_right bOut (by omega); omega
    have hSphys_eq : (S_phys : ℤ) = physScale t := by simp [S_phys, physScale]
    have hx_eq : ((S_phys * (((coarseCenters G q)[c]'hcs').1 + (bOut : ℤ)).toNat + (S_big - S_phys * bOut) : ℕ) : ℤ) =
        (ptScale (physScale t) ((coarseCenters G q)[c]'hcs')).1 + (S_big : ℤ) := by
      simpa [ptScale, hSphys_eq] using physScale_shift_eq (abs_le.mp hbd.1).1 hSphys_le
    have hy_eq : ((S_phys * (((coarseCenters G q)[c]'hcs').2 + (bOut : ℤ)).toNat + (S_big - S_phys * bOut) : ℕ) : ℤ) =
        (ptScale (physScale t) ((coarseCenters G q)[c]'hcs')).2 + (S_big : ℤ) := by
      simpa [ptScale, hSphys_eq] using physScale_shift_eq (abs_le.mp hbd.2).1 hSphys_le
    dsimp only
    rw [shiftToZEnc_eq hx_eq, shiftToZEnc_eq hy_eq]
  -- Emitted wire sites match `(net.wires.flatMap EmbeddedWire.sites).flatMap ...`
  have hwires_sites_eq :
      (List.range (coarseEdges G q).length).flatMap (emitWireSitesNat bOut q t h xsB N) =
        (net.wires.flatMap EmbeddedWire.sites).flatMap fun p => [zEnc p.1, zEnc p.2] := by
    have hnw : net.wires = (List.range (coarseEdges G q).length).map fun w =>
        embedCoarseEdge (coarseCenters G q) q t h ((coarseEdges G q).getD w ⟨0, 0, .path⟩) := by
      apply List.ext_getElem (by simp [net, embedNetwork])
      intro w hw _
      have hw' : w < (coarseEdges G q).length := by simpa [net, embedNetwork] using hw
      dsimp only [net]; unfold embedNetwork
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ hw']
    rw [hnw, List.flatMap_map, List.flatMap_assoc]
    refine congrArg List.flatten (List.map_congr_left fun w hw => ?_)
    have hw' : w < (coarseEdges G q).length := List.mem_range.mp hw
    set e := (coarseEdges G q)[w]'hw'
    have hget_e : (coarseEdges G q).getD w ⟨0, 0, .path⟩ = e := List.getD_eq_getElem _ _ hw'
    rw [hget_e]
    obtain ⟨hu_cs, hv_cs, _⟩ := coarseEdges_valid G le_rfl e (List.getElem_mem hw')
    have huN : e.u < N := hcs_len ▸ hu_cs
    have hvN : e.v < N := hcs_len ▸ hv_cs
    have hge := hgetES w hw'
    have hgu := hgetCS e.u huN
    have hgv := hgetCS e.v hvN
    have hbdu := hcs_bd _ (List.getElem_mem hu_cs)
    have hbdv := hcs_bd _ (List.getElem_mem hv_cs)
    set cu := (coarseCenters G q)[e.u]'hu_cs
    set cv := (coarseCenters G q)[e.v]'hv_cs
    have hgetU : (coarseCenters G q).getD e.u (0, 0) = cu := List.getD_eq_getElem _ _ hu_cs
    have hgetV : (coarseCenters G q).getD e.v (0, 0) = cv := List.getD_eq_getElem _ _ hv_cs
    set S_phys := 20 * t + 1
    set S_big := 4 * S_phys * bOut + 200
    set S_loc := 20 * t + 50
    set S_off := S_big - S_phys * bOut
    set origin := ptScale (physScale t) cu
    have hSphys_le : S_phys * bOut ≤ S_big := by
      dsimp [S_big]; have : S_phys * bOut ≤ (4 * S_phys) * bOut := Nat.mul_le_mul_right bOut (by omega); omega
    have hSphys_eq : (S_phys : ℤ) = physScale t := by simp [S_phys, physScale]
    have hdir_eq : triDirOfNat (xsB.getD (9 + 2 * e.u) 0) (xsB.getD (9 + 2 * e.u + 1) 0)
        (xsB.getD (9 + 2 * e.v) 0) (xsB.getD (9 + 2 * e.v + 1) 0) = (triDirOf cu cv).val := by
      rw [hgu.1, hgu.2, hgv.1, hgv.2]
      have h1 := (abs_le.mp hbdu.1).1; have h2 := (abs_le.mp hbdu.2).1
      have h3 := (abs_le.mp hbdv.1).1; have h4 := (abs_le.mp hbdv.2).1
      exact triDirOfNat_eq (S := (bOut : ℤ)) (by omega) (by omega) (by omega) (by omega)
    have horigX : ((S_phys * (xsB.getD (9 + 2 * e.u) 0) + S_off : ℕ) : ℤ) = origin.1 + (S_big : ℤ) := by
      rw [hgu.1]
      simpa [origin, ptScale, S_off, hSphys_eq] using physScale_shift_eq (abs_le.mp hbdu.1).1 hSphys_le
    have horigY : ((S_phys * (xsB.getD (9 + 2 * e.u + 1) 0) + S_off : ℕ) : ℤ) = origin.2 + (S_big : ℤ) := by
      rw [hgu.2]
      simpa [origin, ptScale, S_off, hSphys_eq] using physScale_shift_eq (abs_le.mp hbdu.2).1 hSphys_le
    have hSbig_bd : |origin.1| + (S_loc : ℤ) ≤ (S_big : ℤ) ∧ |origin.2| + (S_loc : ℤ) ≤ (S_big : ℤ) := by
      have hpos : (0 : ℤ) ≤ 20 * (t : ℤ) + 1 := by omega
      have h1 := mul_le_mul_of_nonneg_left hbdu.1 hpos
      have h2 := mul_le_mul_of_nonneg_left hbdu.2 hpos
      have hbt : (1 : ℤ) ≤ (bOut : ℤ) := by exact_mod_cast (show 1 ≤ bOut by omega)
      have hSb_cast : (S_big : ℤ) = 4 * (20 * (t : ℤ) + 1) * (bOut : ℤ) + 200 := by
        simp [S_big, S_phys]
      have hSl_cast : (S_loc : ℤ) = 20 * (t : ℤ) + 50 := by simp [S_loc]
      have ho1 : |origin.1| = (20 * (t : ℤ) + 1) * |cu.1| := by
        dsimp [origin, ptScale, physScale]; rw [abs_mul, abs_of_nonneg hpos]
      have ho2 : |origin.2| = (20 * (t : ℤ) + 1) * |cu.2| := by
        dsimp [origin, ptScale, physScale]; rw [abs_mul, abs_of_nonneg hpos]
      rw [ho1, ho2, hSb_cast, hSl_cast]
      exact ⟨by nlinarith only [h1, hbt, hpos], by nlinarith only [h2, hbt, hpos]⟩
    -- Unfold both sides into near ++ mid ++ far!
    unfold emitWireSitesNat
    dsimp only
    rw [hge.1, hge.2.1, hge.2.2, hdir_eq, centerRotNat_eq, centerRotNat_eq, wireExtraOfCode_wireKindCode]
    unfold EmbeddedWire.sites embedCoarseEdge
    dsimp only
    rw [hgetU, hgetV]
    unfold wireBlocks
    simp only [List.map_append, List.flatMap_append]
    have hts_iff : ((triDirOf cu cv).val = (centerRot q e.u).val) ↔ (triDirOf cu cv = centerRot q e.u) :=
      Fin.ext_iff.symm
    have hte_iff : (((triDirOf cu cv).val + 3) % 6 = (centerRot q e.v).val) ↔
        (LatticeEmbedding.oppDir (triDirOf cu cv) = centerRot q e.v) := by
      rw [Fin.ext_iff]; rfl
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
    · -- Near block
      have hnear := emitFwdBlockNat_eq (S_loc := S_loc) (S_big := S_big)
        (d := (triDirOf cu cv).val)
        (origX := S_phys * xsB.getD (9 + 2 * e.u) 0 + S_off)
        (origY := S_phys * xsB.getD (9 + 2 * e.u + 1) 0 + S_off)
        (blkBase := if (triDirOf cu cv).val = (centerRot q e.u).val then 136 else 64)
        (nD := 9) (xShift := 0) (origin := origin)
        (B := block9OfBool (decide (triDirOf cu cv = centerRot q e.u)))
        (nearShift_le_Sloc t) hSbig_bd horigX horigY
        (block9OfBool_length _)
        (fun di hdi s => by
          by_cases hts : triDirOf cu cv = centerRot q e.u
          · simp only [hts, decide_true, ↓reduceIte, block9OfBool]
            exact dwBlockRom_block9t ⟨di, hdi⟩ s
          · have hv : (triDirOf cu cv).val ≠ (centerRot q e.u).val := mt hts_iff.mp hts
            simp only [hts, hv, decide_false, Bool.false_eq_true, ↓reduceIte, block9OfBool]
            exact dwBlockRom_block9s ⟨di, hdi⟩ s)
      simpa [ptAdd_zero_left] using hnear
    · -- Middle blocks
      unfold midBlocks
      rw [List.map_flatMap, List.flatMap_assoc (l := List.range (t - 2)),
        List.flatMap_assoc (l := List.range (t - 2))]
      refine congrArg List.flatten (List.map_congr_left fun idx hidx => ?_)
      have hidx' : idx < t - 2 := List.mem_range.mp hidx
      unfold midBlock
      rw [List.map_map]
      have hcomp_map : (LatticeDiamond.mapPt (fun p => ptAdd origin (rotN (triDirOf cu cv).val p)) ∘
          LatticeDiamond.mapPt (ptAdd (((20 * (idx + 1) : ℕ) : ℤ), 0))) =
          LatticeDiamond.mapPt (fun p => ptAdd origin (rotN (triDirOf cu cv).val (ptAdd (((20 * (idx + 1) : ℕ) : ℤ), 0) p))) := by
        funext dm; rcases dm with ⟨a, b, c, d'⟩; rfl
      rw [hcomp_map]
      by_cases hj : idx < wireExtraBlocks h e.kind
      · simp only [hj, e, ↓reduceIte]
        exact emitFwdBlockNat_eq (S_loc := S_loc) (S_big := S_big)
          (d := (triDirOf cu cv).val)
          (origX := S_phys * xsB.getD (9 + 2 * e.u) 0 + S_off)
          (origY := S_phys * xsB.getD (9 + 2 * e.u + 1) 0 + S_off)
          (blkBase := 64) (nD := 9) (xShift := 20 * (idx + 1)) (origin := origin)
          (B := block9s) (midShift_le_Sloc hidx') hSbig_bd horigX horigY
          block_lengths.2.1 (fun di hdi s => dwBlockRom_block9s ⟨di, hdi⟩ s)
      · simp only [hj, e, ↓reduceIte]
        exact emitFwdBlockNat_eq (S_loc := S_loc) (S_big := S_big)
          (d := (triDirOf cu cv).val)
          (origX := S_phys * xsB.getD (9 + 2 * e.u) 0 + S_off)
          (origY := S_phys * xsB.getD (9 + 2 * e.u + 1) 0 + S_off)
          (blkBase := 0) (nD := 8) (xShift := 20 * (idx + 1)) (origin := origin)
          (B := block8) (midShift_le_Sloc hidx') hSbig_bd horigX horigY
          block_lengths.1 (fun di hdi s => dwBlockRom_block8 ⟨di, hdi⟩ s)
    · -- Far block
      exact emitFarBlockNat_eq (t := t) (S_loc := S_loc) (S_big := S_big)
        (d := (triDirOf cu cv).val)
        (origX := S_phys * xsB.getD (9 + 2 * e.u) 0 + S_off)
        (origY := S_phys * xsB.getD (9 + 2 * e.u + 1) 0 + S_off)
        (blkBase := if ((triDirOf cu cv).val + 3) % 6 = (centerRot q e.v).val then 136 else 64)
        (origin := origin) (te := decide (LatticeEmbedding.oppDir (triDirOf cu cv) = centerRot q e.v))
        ht12 (farShift_le_Sloc t) hSbig_bd horigX horigY
        (by by_cases hte : LatticeEmbedding.oppDir (triDirOf cu cv) = centerRot q e.v
            · simp [hte, hte_iff.mpr hte]
            · simp [hte, mt hte_iff.mp hte])
  -- Combine into `dwStageCRaw`
  unfold dwStageCRaw
  rw [ite_eq_left (by omega : 9 ≤ xsB.length)]
  dsimp only
  have hx0 : xsB.getD 0 0 = sites.length := rfl
  have hx1 : xsB.getD 1 0 = q := rfl
  have hx2 : xsB.getD 2 0 = t := rfl
  have hx3 : xsB.getD 3 0 = h := rfl
  have hx4 : xsB.getD 4 0 = zEnc α := rfl
  have hx5 : xsB.getD 5 0 = zEnc β := rfl
  have hx6 : xsB.getD 6 0 = N := rfl
  have hx7 : xsB.getD 7 0 = (coarseEdges G q).length := rfl
  have hx8 : xsB.getD 8 0 = net.allSites.length := rfl
  rw [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8]
  rw [ite_eq_left (⟨hnS, hq12, ht12, by omega, rfl, hxsB_len,
      hnS_le_bOut, hq_le_bOut, ht_le_bOut, hN_le_bOut, hnumWires_le_bOut, hnumSites_le_bOut,
      hall_cs, hall_es, hexp_sites⟩ : _)]
  rw [hflatEdges_eq, hcenters_sites_eq, hwires_sites_eq]
  unfold packDWEmbedPayload EmbeddedNetwork.allSites
  rw [List.flatMap_append]

/-- **Master End-to-End Correctness Specification of `dwEmbedFn`** (`dwEmbedFn_spec`):
    Under the exact same polynomial-cap hypotheses as `Sec8FullPipeline.sec8FullFn_spec`,
    `dwEmbedFn` maps `encNatList raw` to `encBudgetList bOut (packDWEmbedPayload ...)`
    for the exact coalesced & compressed `SourceGraph` `G = sourceGraphOfRaw sites weights hnd hws`
    and Appendix B physical embedding `net = embedNetwork G q t h`, with explicit polynomial
    budget `bOut` dominating both `net.allSites.length` and every lattice coordinate magnitude. -/
theorem dwEmbedFn_spec (params : DWCompileParams) (C_w D_w C_ab D_ab : ℕ)
    (sites : List Point) (weights : List (ℕ × ℕ × ℕ)) (α β : ℤ)
    (hnS : 1 ≤ sites.length)
    (hnd : sites.Nodup)
    (hws : ∀ e ∈ weights, e.1 < sites.length ∧ e.2.1 < sites.length ∧ 0 < e.2.2 ∧
      ∀ (hu : e.1 < sites.length) (hv : e.2.1 < sites.length),
        triAdj (sites[e.1]'hu) (sites[e.2.1]'hv))
    (hwcap : ((sec8CoalesceWeights sites.length weights).foldl (fun acc e => max acc e.2.2) 1) ≤
      C_w * (sites.length + weights.length + 1) ^ D_w)
    (haZ_cap : zEnc α ≤ C_ab * (sites.length + 1) ^ D_ab)
    (hbZ_cap : zEnc β ≤ C_ab * (sites.length + 1) ^ D_ab) :
    let G := sourceGraphOfRaw sites weights hnd hws
    let q := 12 + G.maxWeight
    let N := sites.length * tileSize q
    let t := dwParamT params N G.totalWeight
    let h := dwParamH params t
    let net := embedNetwork G q t h
    let bOut := dwEmbedBudget sites.length q t net.allSites.length (zEnc α) (zEnc β)
    dwEmbedFn params C_w D_w C_ab D_ab
      (encNatList ([sites.length, weights.length, zEnc α, zEnc β] ++
        (sites.flatMap fun p => [zEnc p.1, zEnc p.2]) ++
        (weights.flatMap fun e => [e.1, e.2.1, e.2.2]))) =
      encBudgetList bOut
        (packDWEmbedPayload sites.length q t h (zEnc α) (zEnc β) (coarseEdges G q) net.allSites) ∧
    12 + G.maxWeight ≤ q ∧
    12 ≤ t ∧
    3 * h ≤ t - 2 ∧
    h % 2 = 0 ∧
    net.allSites.length ≤ bOut ∧
    (∀ p ∈ net.allSites, |p.1| ≤ (bOut : ℤ) ∧ |p.2| ≤ (bOut : ℤ)) ∧
    zEnc α ≤ bOut ∧
    zEnc β ≤ bOut := by
  intro G q N t h net bOut
  have hq : 12 + G.maxWeight ≤ q := le_rfl
  have ht : 12 ≤ t := dwParamT_ge_twelve params N G.totalWeight
  have hh : 3 * h ≤ t - 2 := three_mul_dwParamH_le params ht
  have heven : h % 2 = 0 := dwParamH_even params t
  have hA := dwStageARaw_spec params C_w D_w C_ab D_ab sites weights α β hnS hnd hws hwcap haZ_cap hbZ_cap
  have hB := dwStageBRaw_spec params sites weights α β hnS hnd hws
  have hC := dwStageCRaw_spec params sites weights α β hnS hnd hws
  have hout_eq :
      dwEmbedFn params C_w D_w C_ab D_ab
        (encNatList ([sites.length, weights.length, zEnc α, zEnc β] ++
          (sites.flatMap fun p => [zEnc p.1, zEnc p.2]) ++
          (weights.flatMap fun e => [e.1, e.2.1, e.2.2]))) =
      encBudgetList bOut
        (packDWEmbedPayload sites.length q t h (zEnc α) (zEnc β) (coarseEdges G q) net.allSites) := by
    unfold dwEmbedFn dwStageAFn dwStageBFn dwStageCFn
    rw [liftBudgetListFn_prependFalse, decNatList_encNatList]
    dsimp only
    rw [hA]
    unfold liftBudgetListFn
    rw [decBudgetList_encBudgetList]
    dsimp only
    rw [hB, decBudgetList_encBudgetList]
    dsimp only
    rw [hC]
  have hcb : G.coordBound ≤ 2 * sites.length := sourceGraphOfRaw_coordBound_le sites weights hnd hws
  have hpts_bd : ∀ p ∈ net.allSites, |p.1| ≤ (bOut : ℤ) ∧ |p.2| ≤ (bOut : ℤ) := by
    intro p hp
    have hb := embedNetwork_coord_bounds G hq ht hh p hp
    have hcbZ : (G.coordBound : ℤ) ≤ 2 * (sites.length : ℤ) := by exact_mod_cast hcb
    have h1 : (20 * (t : ℤ) + 1) * ((3 * (q : ℤ) + 1) * (G.coordBound : ℤ) + (q : ℤ)) + 7 ≤ (bOut : ℤ) := by
      have hmul : (20 * (t : ℤ) + 1) * ((3 * (q : ℤ) + 1) * (G.coordBound : ℤ) + (q : ℤ)) ≤
          (20 * (t : ℤ) + 1) * ((3 * (q : ℤ) + 1) * (2 * (sites.length : ℤ)) + (q : ℤ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hcbZ]) (by omega)
      have hbd_nat : (20 * t + 1) * ((3 * q + 1) * (2 * sites.length) + q) + 7 ≤ bOut := by
        dsimp [bOut, dwEmbedBudget]; omega
      have hbd_int : (20 * (t : ℤ) + 1) * ((3 * (q : ℤ) + 1) * (2 * (sites.length : ℤ)) + (q : ℤ)) + 7 ≤ (bOut : ℤ) := by
        exact_mod_cast hbd_nat
      omega
    exact ⟨le_trans hb.1 h1, le_trans hb.2 h1⟩
  refine ⟨hout_eq, hq, ht, hh, heven, by dsimp [bOut, dwEmbedBudget]; omega, hpts_bd,
    by dsimp [bOut, dwEmbedBudget]; omega, by dsimp [bOut, dwEmbedBudget]; omega⟩

/-! ### Section 3: Shared 32-Register `RAMProg` Subroutines -/

private lemma uReg_ne_of_val_ne {r k : UReg} (h : r.val ≠ k.val) : r ≠ k :=
  fun heq => h (congrArg Fin.val heq)

/-- If `cond = 0`, clear `rOk := 0`; otherwise leave `rOk` unchanged. -/
private def rAssertNz (rOk : UReg) (cond : RTerm) : RAMProg 32 :=
  rIfNz cond .skip (rAssign rOk (.const 0))

private lemma rAssertNz_execV {rOk : UReg} {cond : RTerm} {s : RAMState 32} {V M : ℕ}
    (hs : ValBounded s V M) (hd : cond.depth ≤ 7) (hmv : cond.maxVal s.regs s.mem ≤ V) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rOk) = (if cond.eval s.regs s.mem ≠ 0 then s.regs (uReg rOk) else 0) ∧
      (∀ r : UReg, r ≠ rOk → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (rAssertNz rOk cond) s s' (cond.steps + 2) V M := by
  let P : RAMState 32 → Prop := fun st =>
    st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
    st.regs (uReg rOk) = (if cond.eval s.regs s.mem ≠ 0 then s.regs (uReg rOk) else 0) ∧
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

/-- Canonical normalization of `zEnc` values (`0` and `1` both denote `0 : ℤ`). -/
private def zNormNat (a : ℕ) : ℕ := if a / 2 = 0 then 0 else a

private lemma zNormNat_le (a : ℕ) : zNormNat a ≤ a := by unfold zNormNat; split_ifs <;> omega

private lemma zNormNat_zAddOneNat (a : ℕ) : zNormNat (zAddOneNat a) = zAddOneNat a := by
  unfold zNormNat zAddOneNat; dsimp only; split_ifs <;> omega

private lemma zDec_eq_iff_zNormNat (a b : ℕ) : zDec a = zDec b ↔ zNormNat a = zNormNat b := by
  rw [← zEqNat_iff]; simp [zEqNat, zNormNat]

private lemma zLtNat_eq_zNormNat (a b : ℕ) :
    zLtNat a b =
      if zNormNat a % 2 = 1 then
        if zNormNat b % 2 = 1 then decide (zNormNat b / 2 < zNormNat a / 2) else true
      else
        if zNormNat b % 2 = 1 then false else decide (zNormNat a / 2 < zNormNat b / 2) := rfl

private lemma zAddOneNat_eq_zNormNat (a : ℕ) :
    zAddOneNat a =
      if zNormNat a % 2 = 1 then
        if zNormNat a < 4 then 0 else zNormNat a - 2
      else zNormNat a + 2 := by
  unfold zAddOneNat zNormNat; dsimp only; split_ifs <;> omega

private def rZNorm (a : RTerm) : RTerm :=
  .mul (.lt (.const 0) (.div a (.const 2))) a

private lemma rZNorm_eval (regs : Fin 32 → ℕ) (mem : List ℕ) (a : RTerm) :
    (rZNorm a).eval regs mem = zNormNat (a.eval regs mem) := by
  simp only [rZNorm, zNormNat, RTerm.eval]
  by_cases h : a.eval regs mem / 2 = 0
  · simp [h]
  · have hpos : 0 < a.eval regs mem / 2 := Nat.pos_of_ne_zero h
    simp [h, hpos]

private lemma rZNorm_reg_depth (r : UReg) : (rZNorm (.reg r)).depth = 2 := by simp [rZNorm, RTerm.depth]
private lemma rZNorm_reg_steps (r : UReg) : (rZNorm (.reg r)).steps = 7 := by simp [rZNorm, RTerm.steps]

private lemma rZNorm_reg_maxVal {r : UReg} {regs : Fin 32 → ℕ} {mem : List ℕ} {V : ℕ}
    (h2V : 2 ≤ V) (hr : regs (uReg r) ≤ V) :
    (rZNorm (.reg r)).maxVal regs mem ≤ V := by
  simp only [rZNorm, RTerm.maxVal, RTerm.eval, max_le_iff]
  refine ⟨⟨⟨⟨by omega, ⟨⟨hr, by omega⟩, by omega⟩⟩, ?_⟩, hr⟩, ?_⟩
  · split_ifs <;> omega
  · split_ifs
    · simpa using hr
    · simp

private def rZLtNorm (rA0 rB0 rOut : UReg) : RAMProg 32 :=
  rIfNz (.mod (.reg rA0) (.const 2))
    (rIfNz (.mod (.reg rB0) (.const 2))
      (rAssign rOut (.lt (.div (.reg rB0) (.const 2)) (.div (.reg rA0) (.const 2))))
      (rAssign rOut (.const 1)))
    (rIfNz (.mod (.reg rB0) (.const 2))
      (rAssign rOut (.const 0))
      (rAssign rOut (.lt (.div (.reg rA0) (.const 2)) (.div (.reg rB0) (.const 2)))))

private lemma rZLtNorm_execV {rA0 rB0 rOut : UReg} {a b : ℕ} {s : RAMState 32} {V M : ℕ}
    (hs : ValBounded s V M) (h2V : 2 ≤ V)
    (ha0 : s.regs (uReg rA0) = zNormNat a) (hb0 : s.regs (uReg rB0) = zNormNat b) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rOut) = (if zLtNat a b then 1 else 0) ∧
      (∀ r : UReg, r ≠ rOut → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (rZLtNorm rA0 rB0 rOut) s s' 20 V M := by
  have hmod_le : ∀ (st : RAMState 32) (r : UReg), ValBounded st V M →
      (RTerm.mod (.reg r) (.const 2)).maxVal st.regs st.mem ≤ V := fun st r hst => by
    simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
    exact ⟨⟨hst.1 _, h2V⟩, (Nat.mod_le _ _).trans (hst.1 _)⟩
  have hlt_le : ∀ (st : RAMState 32) (r1 r2 : UReg), ValBounded st V M →
      (RTerm.lt (.div (.reg r1) (.const 2)) (.div (.reg r2) (.const 2))).maxVal st.regs st.mem ≤ V :=
    fun st r1 r2 hst => by
      simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
      refine ⟨⟨⟨⟨hst.1 _, h2V⟩, (Nat.div_le_self _ _).trans (hst.1 _)⟩,
        ⟨⟨hst.1 _, h2V⟩, (Nat.div_le_self _ _).trans (hst.1 _)⟩⟩, ?_⟩
      split_ifs <;> omega
  let P : RAMState 32 → Prop := fun st =>
    st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
    st.regs (uReg rOut) = (if zLtNat a b then 1 else 0) ∧
    (∀ r : UReg, r ≠ rOut → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s', hbd', ⟨hm', hi', ho', hr', hro'⟩, hex'⟩ :=
    rIfNz_execV (K := 15) hs (by simp [RTerm.depth]) (hmod_le s rA0 hs) (P := P)
      (fun hA1 s1 hbd1 hm1 hi1 ho1 hag1 => by
        have ha1 : zNormNat a % 2 = 1 := by simp only [RTerm.eval, ha0] at hA1; omega
        have hs1A : s1.regs (uReg rA0) = zNormNat a := by rw [hag1 (uReg rA0) rA0.isLt, ha0]
        have hs1B : s1.regs (uReg rB0) = zNormNat b := by rw [hag1 (uReg rB0) rB0.isLt, hb0]
        obtain ⟨s', hbd', hP, hex'⟩ := rIfNz_execV (K := 7) hbd1 (by simp [RTerm.depth]) (hmod_le s1 rB0 hbd1) (P := P)
          (fun hB1 s2 hbd2 hm2 hi2 ho2 hag2 => by
            have hb1 : zNormNat b % 2 = 1 := by simp only [RTerm.eval, hs1B] at hB1; omega
            obtain ⟨s3, hbd3, hm3, hi3, ho3, hr3, hag3, hex3⟩ :=
              rAssign_execV (dst := rOut) (e := .lt (.div (.reg rB0) (.const 2)) (.div (.reg rA0) (.const 2)))
                hbd2 (by simp [RTerm.depth]) (hlt_le s2 rB0 rA0 hbd2)
            refine ⟨s3, hbd3, ⟨hm3.trans (hm2.trans hm1), hi3.trans (hi2.trans hi1), ho3.trans (ho2.trans ho1), ?_, ?_⟩,
              hex3.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
            · rw [hr3, zLtNat_eq_zNormNat]
              simp only [RTerm.eval, hag2 (uReg rA0) rA0.isLt, hag2 (uReg rB0) rB0.isLt, hs1A, hs1B, ha1, hb1,
                ↓reduceIte, decide_eq_true_eq]
            · intro r hr; rw [hag3 r hr, hag2 (uReg r) r.isLt, hag1 (uReg r) r.isLt])
          (fun hB0 s2 hbd2 hm2 hi2 ho2 hag2 => by
            have hb0' : zNormNat b % 2 = 0 := by simp only [RTerm.eval, hs1B] at hB0; omega
            obtain ⟨s3, hbd3, hm3, hi3, ho3, hr3, hag3, hex3⟩ :=
              rAssign_execV (dst := rOut) (e := .const 1) hbd2 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
            refine ⟨s3, hbd3, ⟨hm3.trans (hm2.trans hm1), hi3.trans (hi2.trans hi1), ho3.trans (ho2.trans ho1), ?_, ?_⟩,
              hex3.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
            · rw [hr3, zLtNat_eq_zNormNat]; simp [RTerm.eval, ha1, hb0']
            · intro r hr; rw [hag3 r hr, hag2 (uReg r) r.isLt, hag1 (uReg r) r.isLt])
        exact ⟨s', hbd', hP, hex'.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
      (fun hA0 s1 hbd1 hm1 hi1 ho1 hag1 => by
        have ha0' : zNormNat a % 2 = 0 := by simp only [RTerm.eval, ha0] at hA0; omega
        have hs1A : s1.regs (uReg rA0) = zNormNat a := by rw [hag1 (uReg rA0) rA0.isLt, ha0]
        have hs1B : s1.regs (uReg rB0) = zNormNat b := by rw [hag1 (uReg rB0) rB0.isLt, hb0]
        obtain ⟨s', hbd', hP, hex'⟩ := rIfNz_execV (K := 7) hbd1 (by simp [RTerm.depth]) (hmod_le s1 rB0 hbd1) (P := P)
          (fun hB1 s2 hbd2 hm2 hi2 ho2 hag2 => by
            have hb1 : zNormNat b % 2 = 1 := by simp only [RTerm.eval, hs1B] at hB1; omega
            obtain ⟨s3, hbd3, hm3, hi3, ho3, hr3, hag3, hex3⟩ :=
              rAssign_execV (dst := rOut) (e := .const 0) hbd2 (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
            refine ⟨s3, hbd3, ⟨hm3.trans (hm2.trans hm1), hi3.trans (hi2.trans hi1), ho3.trans (ho2.trans ho1), ?_, ?_⟩,
              hex3.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
            · rw [hr3, zLtNat_eq_zNormNat]; simp [RTerm.eval, ha0', hb1]
            · intro r hr; rw [hag3 r hr, hag2 (uReg r) r.isLt, hag1 (uReg r) r.isLt])
          (fun hB0 s2 hbd2 hm2 hi2 ho2 hag2 => by
            have hb0' : zNormNat b % 2 = 0 := by simp only [RTerm.eval, hs1B] at hB0; omega
            obtain ⟨s3, hbd3, hm3, hi3, ho3, hr3, hag3, hex3⟩ :=
              rAssign_execV (dst := rOut) (e := .lt (.div (.reg rA0) (.const 2)) (.div (.reg rB0) (.const 2)))
                hbd2 (by simp [RTerm.depth]) (hlt_le s2 rA0 rB0 hbd2)
            refine ⟨s3, hbd3, ⟨hm3.trans (hm2.trans hm1), hi3.trans (hi2.trans hi1), ho3.trans (ho2.trans ho1), ?_, ?_⟩,
              hex3.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
            · rw [hr3, zLtNat_eq_zNormNat]
              simp only [RTerm.eval, hag2 (uReg rA0) rA0.isLt, hag2 (uReg rB0) rB0.isLt, hs1A, hs1B, ha0', hb0',
                zero_ne_one, ↓reduceIte, decide_eq_true_eq]
            · intro r hr; rw [hag3 r hr, hag2 (uReg r) r.isLt, hag1 (uReg r) r.isLt])
        exact ⟨s', hbd', hP, hex'.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
  exact ⟨s', hbd', hm', hi', ho', hr', hro', hex'.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩

private def rZAddOneNorm (rA0 rOut : UReg) : RAMProg 32 :=
  rIfNz (.mod (.reg rA0) (.const 2))
    (rIfNz (.lt (.reg rA0) (.const 4))
      (rAssign rOut (.const 0))
      (rAssign rOut (.sub (.reg rA0) (.const 2))))
    (rAssign rOut (.add (.reg rA0) (.const 2)))

private lemma rZAddOneNorm_execV {rA0 rOut : UReg} {a : ℕ} {s : RAMState 32} {V M : ℕ}
    (hs : ValBounded s V M) (h4V : 4 ≤ V)
    (ha0 : s.regs (uReg rA0) = zNormNat a) (hadd : zNormNat a + 2 ≤ V) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rOut) = zAddOneNat a ∧
      (∀ r : UReg, r ≠ rOut → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (rZAddOneNorm rA0 rOut) s s' 20 V M := by
  let P : RAMState 32 → Prop := fun st =>
    st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
    st.regs (uReg rOut) = zAddOneNat a ∧
    (∀ r : UReg, r ≠ rOut → st.regs (uReg r) = s.regs (uReg r))
  have hmod_mv : (RTerm.mod (.reg rA0) (.const 2)).maxVal s.regs s.mem ≤ V := by
    simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
    exact ⟨⟨hs.1 _, by omega⟩, (Nat.mod_le _ _).trans (hs.1 _)⟩
  obtain ⟨s', hbd', ⟨hm', hi', ho', hr', hro'⟩, hex'⟩ :=
    rIfNz_execV (K := 15) hs (by simp [RTerm.depth]) hmod_mv (P := P)
      (fun hA1 s1 hbd1 hm1 hi1 ho1 hag1 => by
        have ha1 : zNormNat a % 2 = 1 := by simp only [RTerm.eval, ha0] at hA1; omega
        have hs1A : s1.regs (uReg rA0) = zNormNat a := by rw [hag1 (uReg rA0) rA0.isLt, ha0]
        have hlt_mv : (RTerm.lt (.reg rA0) (.const 4)).maxVal s1.regs s1.mem ≤ V := by
          simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
          refine ⟨⟨hbd1.1 _, h4V⟩, ?_⟩; split_ifs <;> omega
        obtain ⟨s', hbd', hP, hex'⟩ := rIfNz_execV (K := 5) hbd1 (by simp [RTerm.depth]) hlt_mv (P := P)
          (fun hlt s2 hbd2 hm2 hi2 ho2 hag2 => by
            have ha_lt4 : zNormNat a < 4 := by
              simp only [RTerm.eval, hs1A] at hlt; split_ifs at hlt with h <;> [exact h; contradiction]
            obtain ⟨s3, hbd3, hm3, hi3, ho3, hr3, hag3, hex3⟩ :=
              rAssign_execV (dst := rOut) (e := .const 0) hbd2 (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
            refine ⟨s3, hbd3, ⟨hm3.trans (hm2.trans hm1), hi3.trans (hi2.trans hi1), ho3.trans (ho2.trans ho1), ?_, ?_⟩,
              hex3.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
            · rw [hr3, zAddOneNat_eq_zNormNat]; simp [RTerm.eval, ha1, ha_lt4]
            · intro r hr; rw [hag3 r hr, hag2 (uReg r) r.isLt, hag1 (uReg r) r.isLt])
          (fun hnlt s2 hbd2 hm2 hi2 ho2 hag2 => by
            have ha_ge4 : ¬ zNormNat a < 4 := by
              simp only [RTerm.eval, hs1A] at hnlt; intro h; simp [h] at hnlt
            have hsub_mv : (RTerm.sub (.reg rA0) (.const 2)).maxVal s2.regs s2.mem ≤ V := by
              simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
              exact ⟨⟨hbd2.1 _, by omega⟩, (Nat.sub_le _ _).trans (hbd2.1 _)⟩
            obtain ⟨s3, hbd3, hm3, hi3, ho3, hr3, hag3, hex3⟩ :=
              rAssign_execV (dst := rOut) (e := .sub (.reg rA0) (.const 2)) hbd2 (by simp [RTerm.depth]) hsub_mv
            refine ⟨s3, hbd3, ⟨hm3.trans (hm2.trans hm1), hi3.trans (hi2.trans hi1), ho3.trans (ho2.trans ho1), ?_, ?_⟩,
              hex3.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
            · rw [hr3, zAddOneNat_eq_zNormNat]
              simp [RTerm.eval, hag2 (uReg rA0) rA0.isLt, hs1A, ha1, ha_ge4]
            · intro r hr; rw [hag3 r hr, hag2 (uReg r) r.isLt, hag1 (uReg r) r.isLt])
        exact ⟨s', hbd', hP, hex'.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
      (fun hA0 s1 hbd1 hm1 hi1 ho1 hag1 => by
        have ha0' : zNormNat a % 2 = 0 := by simp only [RTerm.eval, ha0] at hA0; omega
        have hs1A : s1.regs (uReg rA0) = zNormNat a := by rw [hag1 (uReg rA0) rA0.isLt, ha0]
        have hadd_mv : (RTerm.add (.reg rA0) (.const 2)).maxVal s1.regs s1.mem ≤ V := by
          simp only [RTerm.maxVal, RTerm.eval, hs1A, max_le_iff]
          exact ⟨⟨by omega, by omega⟩, hadd⟩
        obtain ⟨s2, hbd2, hm2, hi2, ho2, hr2, hag2, hex2⟩ :=
          rAssign_execV (dst := rOut) (e := .add (.reg rA0) (.const 2)) hbd1 (by simp [RTerm.depth]) hadd_mv
        refine ⟨s2, hbd2, ⟨hm2.trans hm1, hi2.trans hi1, ho2.trans ho1, ?_, ?_⟩,
          hex2.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
        · rw [hr2, zAddOneNat_eq_zNormNat]; simp [RTerm.eval, hs1A, ha0']
        · intro r hr; rw [hag2 r hr, hag1 (uReg r) r.isLt])
  exact ⟨s', hbd', hm', hi', ho', hr', hro', hex'.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩

private lemma nat_log2_le_self : ∀ n : ℕ, Nat.log2 n ≤ n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    rw [Nat.log2_def]
    simp only [show 2 ≤ n + 2 by omega, ↓reduceIte]
    have hlt : (n + 2) / 2 < n + 2 := Nat.div_lt_self (by omega) (by decide)
    have ih := nat_log2_le_self ((n + 2) / 2)
    omega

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
  have hs3_tmp : s3.regs (uReg rTmp) = N := by
    simp [s3, RAMState.setReg, hs2_tmp]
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
        have hdiv_mv : (RTerm.div (.reg rTmp) (.const 2)).maxVal st.regs st.mem ≤ V := by
          simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
          exact ⟨⟨hbd.1 _, h2V⟩, (Nat.div_le_self _ _).trans (hbd.1 _)⟩
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hrt1, hagt1, hext1⟩ :=
          rAssign_execV (dst := rTmp) (e := .div (.reg rTmp) (.const 2)) hbd (by simp [RTerm.depth]) hdiv_mv
        simp only [RTerm.eval, htmp] at hrt1
        have ht1_out : t1.regs (uReg rOut) = st.regs (uReg rOut) := hagt1 rOut hne.symm
        have hlog2_eq : Nat.log2 n = Nat.log2 (n / 2) + 1 := by
          rw [Nat.log2_def]; simp [show 2 ≤ n by omega]
        have hout_succ_le : st.regs (uReg rOut) + 1 ≤ V := by
          have hleN := nat_log2_le_self N; omega
        have hadd_mv : (RTerm.add (.reg rOut) (.const 1)).maxVal t1.regs t1.mem ≤ V := by
          simp only [RTerm.maxVal, RTerm.eval, ht1_out, max_le_iff]
          exact ⟨⟨by omega, by omega⟩, hout_succ_le⟩
        obtain ⟨t2, hbt2, hmt2, hit2, hot2, hrt2, hagt2, hext2⟩ :=
          rAssign_execV (dst := rOut) (e := .add (.reg rOut) (.const 1)) hbt1 (by simp [RTerm.depth]) hadd_mv
        simp only [RTerm.eval, ht1_out] at hrt2
        have ht2_tmp : t2.regs (uReg rTmp) = n / 2 := by rw [hagt2 rTmp hne, hrt1]
        let t3 := t2.setReg (sReg 1) 1
        have hbt3 : ValBounded t3 V M := hbt2.setReg (by omega)
        have hext3 : ExecV (.setConst (sReg 1) 1) t2 t3 1 V M := fun B hB =>
          ⟨1, le_rfl, .setConst (hbt2.toBounded hB) (hbt3.toBounded hB)⟩
        let cNext := if 1 < n / 2 then 1 else 0
        let t4 := t3.setReg (sReg 0) cNext
        have hbt4 : ValBounded t4 V M := hbt3.setReg (by dsimp [cNext]; split_ifs <;> omega)
        have ht3_1 : t3.regs (sReg 1) = 1 := by simp [t3, RAMState.setReg]
        have ht3_tmp : t3.regs (uReg rTmp) = n / 2 := by
          simp [t3, RAMState.setReg, ht2_tmp]
        have hext4 : ExecV (.lt (sReg 1) (uReg rTmp) (sReg 0)) t3 t4 1 V M := fun B hB =>
          ⟨1, le_rfl, by
            have h := RAMProg.ExecExact.lt (a := sReg 1) (b := uReg rTmp) (dst := sReg 0)
              (hbt3.toBounded hB) (by simpa [t4, cNext, ht3_1, ht3_tmp] using hbt4.toBounded hB)
            simpa [t4, cNext, ht3_1, ht3_tmp] using h⟩
        have ht4_tmp : t4.regs (uReg rTmp) = n / 2 := by
          simp [t4, RAMState.setReg, ht3_tmp]
        have ht4_out : t4.regs (uReg rOut) = st.regs (uReg rOut) + 1 := by
          simp [t4, t3, RAMState.setReg, hrt2]
        have ht4_s0 : t4.regs (sReg 0) = (if 1 < n / 2 then 1 else 0) := by simp [t4, RAMState.setReg, cNext]
        obtain ⟨st', hbd', hm', hi', ho', hro', hoth', hex'⟩ :=
          ih (n / 2) (Nat.div_lt_self (by omega) (by decide)) t4 hbt4 ht4_tmp (by omega) ht4_s0
        refine ⟨st', hbd', hm'.trans (hmt2.trans hmt1), hi'.trans (hit2.trans hit1),
          ho'.trans (hot2.trans hot1), hro', fun r hrT hrO => ?_, fun B hB => ?_⟩
        · rw [hoth' r hrT hrO]
          simp [t4, t3, RAMState.setReg, hagt2 r hrO, hagt1 r hrT]
        · obtain ⟨k1, hk1, hx1⟩ := (hext1.seq (hext2.seq (hext3.seq hext4))) B hB
          obtain ⟨k2, hk2, hx2⟩ := hex' B hB
          refine ⟨1 + k1 + k2, ?_, .whileNz_true hnz hx1 hx2⟩
          simp only [RTerm.steps] at hk1; omega
      · have hz : st.regs (sReg 0) = 0 := by simp [hs0, hlt]
        have hlog0 : Nat.log2 n = 0 := by rw [Nat.log2_def]; simp [show ¬ 2 ≤ n by omega]
        refine ⟨st, hbd, rfl, rfl, rfl, by omega, fun _ _ _ => rfl, fun B hB =>
          ⟨1, by omega, .whileNz_false (hbd.toBounded hB) hz⟩⟩
  have hs4_tmp : s4.regs (uReg rTmp) = N := by
    simp [s4, RAMState.setReg, hs3_tmp]
  have hs4_out : s4.regs (uReg rOut) = 0 := by
    simp [s4, s3, RAMState.setReg, hrOut2]
  obtain ⟨sEnd, hbdEnd, hmE, hiE, hoE, hroE, hothE, hexLoop⟩ :=
    hloop N s4 hbd4 hs4_tmp (by omega) (by simp [s4, RAMState.setReg, c0])
  refine ⟨sEnd, hbdEnd, hmE.trans (hm2.trans hm1), hiE.trans (hi2.trans hi1), hoE.trans (ho2.trans ho1),
    hroE, fun r hrT hrO => ?_, (hex1.seq (hex2.seq (hex3.seq (hex4.seq hexLoop)))).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩
  rw [hothE r hrT hrO]
  simp [s4, s3, RAMState.setReg, hag2 r hrO, hag1 r hrT]

/-- Compute `rAcc := C * (reg rBase) ^ D` using loop regs `rIdx, rLim`. -/
private def rPowMul (rBase rAcc rIdx rLim : UReg) (C D : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign rAcc (.const C),
    rFor rIdx rLim (.const D) (
      rAssign rAcc (.mul (.reg rAcc) (.reg rBase))
    )
  ]

private lemma rPowMul_execV {rBase rAcc rIdx rLim : UReg} {C D base V M : ℕ} {s : RAMState 32}
    (hbi : rBase ≠ rIdx) (hbl : rBase ≠ rLim) (hba : rBase ≠ rAcc)
    (hai : rAcc ≠ rIdx) (hal : rAcc ≠ rLim) (hil : rIdx ≠ rLim)
    (hs : ValBounded s V M) (h1base : 1 ≤ base)
    (hD : D + 1 ≤ V) (hcap : C * base ^ D ≤ V)
    (hrB : s.regs (uReg rBase) = base) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rAcc) = C * base ^ D ∧
      (∀ r : UReg, r ≠ rAcc → r ≠ rIdx → r ≠ rLim → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (rPowMul rBase rAcc rIdx rLim C D) s s' (7 * D + 10) V M := by
  have hCV : C ≤ V := by
    have hp : 1 ≤ base ^ D := Nat.one_le_pow D base h1base
    have : C * 1 ≤ C * base ^ D := Nat.mul_le_mul_left C hp
    omega
  obtain ⟨s1, hbd1, hm1, hi1, ho1, hrA1, hag1, hex1⟩ :=
    rAssign_execV (dst := rAcc) (e := .const C) hs (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
  rw [RTerm.eval] at hrA1
  have hs1B : s1.regs (uReg rBase) = base := by rw [hag1 rBase hba, hrB]
  obtain ⟨s2, hbd2, ⟨hm2, hi2, ho2, _, _, hrA2, hoth2⟩, hex2⟩ :=
    rFor_execV (i := rIdx) (limReg := rLim) (lim := .const D) (N := D) (K := 3)
      hil hbd1 (by omega) (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega) (by simp [RTerm.eval])
      (inv := fun k st =>
        st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
        st.regs (uReg rIdx) = k ∧ st.regs (uReg rLim) = D ∧
        st.regs (uReg rAcc) = C * base ^ k ∧
        (∀ r : UReg, r ≠ rAcc → r ≠ rIdx → r ≠ rLim → st.regs (uReg r) = s.regs (uReg r)))
      (fun s0 _ hm0 hi0 ho0 hL hI hrest0 =>
        ⟨hm0.trans hm1, hi0.trans hi1, ho0.trans ho1, hI, hL,
         by rw [hrest0 rAcc hai hal, hrA1]; simp,
         fun r ha hi hl => by rw [hrest0 r hi hl, hag1 r ha]⟩)
      (fun k st hk hbdst ⟨hmst, hist, host, hstI, hstL, hstA, hstO⟩ => by
        refine ⟨hstI, hstL, ?_⟩
        have hstB : st.regs (uReg rBase) = base := by rw [hstO rBase hba hbi hbl, hrB]
        have hpow_le : C * base ^ k * base ≤ V := by
          have h1 : base ^ (k + 1) ≤ base ^ D := Nat.pow_le_pow_right h1base (by omega)
          have h2 : C * base ^ (k + 1) ≤ C * base ^ D := Nat.mul_le_mul_left C h1
          rw [pow_succ, ← Nat.mul_assoc] at h2; omega
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hrt1, hagt1, hext1⟩ :=
          rAssign_execV (dst := rAcc) (e := .mul (.reg rAcc) (.reg rBase)) hbdst (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hstA, hstB, max_le_iff]
                exact ⟨⟨by rw [← hstA]; exact hbdst.1 _, by rw [← hstB]; exact hbdst.1 _⟩, hpow_le⟩)
        refine ⟨t1, hbt1, by rw [hagt1 rIdx hai.symm, hstI], by rw [hagt1 rLim hal.symm, hstL],
          hext1.mono (by simp [RTerm.steps]) le_rfl le_rfl, fun stNext hmN hiN hoN hrIN hagN => ?_⟩
        refine ⟨hmN.trans (hmt1.trans hmst), hiN.trans (hit1.trans hist), hoN.trans (hot1.trans host),
          hrIN, by rw [hagN rLim hil.symm, hagt1 rLim hal.symm, hstL], ?_,
          fun r ha hi hl => by rw [hagN r hi, hagt1 r ha, hstO r ha hi hl]⟩
        rw [hagN rAcc hai, hrt1, RTerm.eval, RTerm.eval, RTerm.eval, hstA, hstB, pow_succ, Nat.mul_assoc])
  exact ⟨s2, hbd2, hm2, hi2, ho2, hrA2, hoth2,
    (hex1.seq hex2).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

/-- Compute `rotNShift (reg rS) (reg rD) (reg rX) (reg rY)` into `(rOutX, rOutY)` using `rTmp`. -/
private def rRotNShift (rS rD rX rY rOutX rOutY rTmp : UReg) : RAMProg 32 :=
  rSeq [
    rAssign rTmp (.mod (.reg rD) (.const 6)),
    rIfNz (.eq (.reg rTmp) (.const 0))
      (rSeq [rAssign rOutX (.reg rX), rAssign rOutY (.reg rY)])
      (rIfNz (.eq (.reg rTmp) (.const 1))
        (rSeq [
          rAssign rOutX (.sub (.add (.reg rS) (.reg rS)) (.reg rY)),
          rAssign rOutY (.sub (.add (.reg rX) (.reg rY)) (.reg rS))
        ])
        (rIfNz (.eq (.reg rTmp) (.const 2))
          (rSeq [
            rAssign rOutX (.sub (.sub (.mul (.const 3) (.reg rS)) (.reg rX)) (.reg rY)),
            rAssign rOutY (.reg rX)
          ])
          (rIfNz (.eq (.reg rTmp) (.const 3))
            (rSeq [
              rAssign rOutX (.sub (.add (.reg rS) (.reg rS)) (.reg rX)),
              rAssign rOutY (.sub (.add (.reg rS) (.reg rS)) (.reg rY))
            ])
            (rIfNz (.eq (.reg rTmp) (.const 4))
              (rSeq [
                rAssign rOutX (.reg rY),
                rAssign rOutY (.sub (.sub (.mul (.const 3) (.reg rS)) (.reg rX)) (.reg rY))
              ])
              (rSeq [
                rAssign rOutX (.sub (.add (.reg rX) (.reg rY)) (.reg rS)),
                rAssign rOutY (.sub (.add (.reg rS) (.reg rS)) (.reg rX))
              ])))))
  ]

private lemma rRotNShift_execV {rS rD rX rY rOutX rOutY rTmp : UReg} {S d x y V M : ℕ} {s : RAMState 32}
    (hoXY : rOutX ≠ rOutY)
    (hSX : rS ≠ rOutX) (hSY : rS ≠ rOutY) (hST : rS ≠ rTmp)
    (hXX : rX ≠ rOutX) (hXY : rX ≠ rOutY) (hXT : rX ≠ rTmp)
    (hYX : rY ≠ rOutX) (hYY : rY ≠ rOutY) (hYT : rY ≠ rTmp)
    (hs : ValBounded s V M) (h6V : 6 ≤ V)
    (h3S : 3 * S ≤ V) (hxyV : x + y ≤ V)
    (hrS : s.regs (uReg rS) = S) (hrD : s.regs (uReg rD) = d)
    (hrX : s.regs (uReg rX) = x) (hrY : s.regs (uReg rY) = y) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rOutX) = (rotNShift S d x y).1 ∧
      s'.regs (uReg rOutY) = (rotNShift S d x y).2 ∧
      (∀ r : UReg, r ≠ rOutX → r ≠ rOutY → r ≠ rTmp → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (rRotNShift rS rD rX rY rOutX rOutY rTmp) s s' 60 V M := by
  have hmod_mv : (RTerm.mod (.reg rD) (.const 6)).maxVal s.regs s.mem ≤ V := by
    simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
    exact ⟨⟨hs.1 _, h6V⟩, (Nat.mod_le _ _).trans (hs.1 _)⟩
  obtain ⟨s1, hbd1, hm1, hi1, ho1, hrT1, hag1, hex1⟩ :=
    rAssign_execV (dst := rTmp) (e := .mod (.reg rD) (.const 6)) hs (by simp [RTerm.depth]) hmod_mv
  simp only [RTerm.eval, hrD] at hrT1
  have hpair : ∀ (e1 e2 : RTerm) (st : RAMState 32),
      ValBounded st V M → st.mem = s.mem → st.inp = s.inp → st.out = s.out →
      (∀ r : UReg, r ≠ rOutX → r ≠ rOutY → r ≠ rTmp → st.regs (uReg r) = s.regs (uReg r)) →
      e1.depth ≤ 7 → e2.depth ≤ 7 →
      e1.maxVal st.regs st.mem ≤ V → e2.maxVal st.regs st.mem ≤ V →
      (∀ st2 : RAMState 32, st2.mem = st.mem → (∀ r : UReg, r ≠ rOutX → st2.regs (uReg r) = st.regs (uReg r)) →
        e2.eval st2.regs st2.mem = e2.eval st.regs st.mem ∧ e2.maxVal st2.regs st2.mem ≤ V) →
      ∃ st' : RAMState 32, ValBounded st' V M ∧
        st'.mem = s.mem ∧ st'.inp = s.inp ∧ st'.out = s.out ∧
        st'.regs (uReg rOutX) = e1.eval st.regs st.mem ∧
        st'.regs (uReg rOutY) = e2.eval st.regs st.mem ∧
        (∀ r : UReg, r ≠ rOutX → r ≠ rOutY → r ≠ rTmp → st'.regs (uReg r) = s.regs (uReg r)) ∧
        ExecV (rSeq [rAssign rOutX e1, rAssign rOutY e2]) st st' (e1.steps + e2.steps) V M := by
    intro e1 e2 st hbd hm hi ho hoth hd1 hd2 hmv1 _ hpres2
    obtain ⟨t1, hbt1, hmt1, hit1, hot1, hrx1, hagt1, hext1⟩ := rAssign_execV (dst := rOutX) hbd hd1 hmv1
    have hp2 := hpres2 t1 hmt1 hagt1
    obtain ⟨t2, hbt2, hmt2, hit2, hot2, hry2, hagt2, hext2⟩ := rAssign_execV (dst := rOutY) hbt1 hd2 hp2.2
    refine ⟨t2, hbt2, hmt2.trans (hmt1.trans hm), hit2.trans (hit1.trans hi), hot2.trans (hot1.trans ho),
      by rw [hagt2 rOutX hoXY, hrx1], by rw [hry2, hp2.1],
      fun r h1 h2 h3 => by rw [hagt2 r h2, hagt1 r h1, hoth r h1 h2 h3],
      hext1.seq hext2⟩
  let P : RAMState 32 → Prop := fun st =>
    st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
    st.regs (uReg rOutX) = (rotNShift S d x y).1 ∧
    st.regs (uReg rOutY) = (rotNShift S d x y).2 ∧
    (∀ r : UReg, r ≠ rOutX → r ≠ rOutY → r ≠ rTmp → st.regs (uReg r) = s.regs (uReg r))
  have heq_mv : ∀ (st : RAMState 32) (c : ℕ), ValBounded st V M → c ≤ 5 →
      (RTerm.eq (.reg rTmp) (.const c)).maxVal st.regs st.mem ≤ V := fun st c hst hc => by
    simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
    refine ⟨⟨hst.1 _, by omega⟩, ?_⟩; split_ifs <;> omega
  have hbranch : ∀ (c : ℕ) (thn els : RAMProg 32) (K : ℕ) (st : RAMState 32),
      ValBounded st V M → c ≤ 5 → st.regs (uReg rTmp) = d % 6 →
      (d % 6 = c → ∀ t, ValBounded t V M → t.mem = st.mem → t.inp = st.inp → t.out = st.out →
        AgreeBelow 24 t.regs st.regs → ∃ u, ValBounded u V M ∧ P u ∧ ExecV thn t u K V M) →
      (d % 6 ≠ c → ∀ t, ValBounded t V M → t.mem = st.mem → t.inp = st.inp → t.out = st.out →
        AgreeBelow 24 t.regs st.regs → ∃ u, ValBounded u V M ∧ P u ∧ ExecV els t u K V M) →
      ∃ u, ValBounded u V M ∧ P u ∧ ExecV (rIfNz (.eq (.reg rTmp) (.const c)) thn els) st u (K + 4) V M := by
    intro c thn els K st hst hc hrt hthn hels
    obtain ⟨u, hbu, hPu, hexu⟩ := rIfNz_execV (K := K) hst (by simp [RTerm.depth]) (heq_mv st c hst hc) (P := P)
      (fun hnz t hbt hm hi ho hag =>
        hthn (by simp only [RTerm.eval, hrt] at hnz; split_ifs at hnz with h <;> [exact h; contradiction]) t hbt hm hi ho hag)
      (fun hz t hbt hm hi ho hag =>
        hels (by simp only [RTerm.eval, hrt] at hz; intro h; simp [h] at hz) t hbt hm hi ho hag)
    exact ⟨u, hbu, hPu, hexu.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩
  have h1S : ∀ t : RAMState 32, (∀ r : UReg, r ≠ rOutX → r ≠ rOutY → r ≠ rTmp → t.regs (uReg r) = s.regs (uReg r)) →
      t.regs (uReg rS) = S ∧ t.regs (uReg rX) = x ∧ t.regs (uReg rY) = y := fun t hoth =>
    ⟨by rw [hoth rS hSX hSY hST, hrS], by rw [hoth rX hXX hXY hXT, hrX], by rw [hoth rY hYX hYY hYT, hrY]⟩
  obtain ⟨sEnd, hbdEnd, ⟨hmE, hiE, hoE, hrxE, hryE, hothE⟩, hexIf⟩ :=
    hbranch 0 _ _ 50 s1 hbd1 (by omega) hrT1
      (fun h0 t0 hbt0 hm0 hi0 ho0 hag0 => by
        have hoth0 : ∀ r : UReg, r ≠ rOutX → r ≠ rOutY → r ≠ rTmp → t0.regs (uReg r) = s.regs (uReg r) :=
          fun r _ _ h3 => by rw [hag0 (uReg r) r.isLt, hag1 r h3]
        have ⟨_, htx, hty⟩ := h1S t0 hoth0
        obtain ⟨u, hbu, hmu, hiu, hou, hrx, hry, hoth, hex⟩ := hpair (.reg rX) (.reg rY) t0 hbt0
          (hm0.trans hm1) (hi0.trans hi1) (ho0.trans ho1) hoth0 (by simp [RTerm.depth]) (by simp [RTerm.depth])
          (by simp [RTerm.maxVal]; exact hbt0.1 _) (by simp [RTerm.maxVal]; exact hbt0.1 _)
          (fun t2 _ hag2 => ⟨by simp [RTerm.eval, hag2 rY hYX], by simp [RTerm.maxVal, hag2 rY hYX]; exact hbt0.1 _⟩)
        exact ⟨u, hbu, ⟨hmu, hiu, hou, by simp [rotNShift, h0, hrx, RTerm.eval, htx],
          by simp [rotNShift, h0, hry, RTerm.eval, hty], hoth⟩, hex.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
      (fun hn0 t0 hbt0 hm0 hi0 ho0 hag0 =>
        have hoth0 : ∀ r : UReg, r ≠ rOutX → r ≠ rOutY → r ≠ rTmp → t0.regs (uReg r) = s.regs (uReg r) :=
          fun r _ _ h3 => by rw [hag0 (uReg r) r.isLt, hag1 r h3]
        have hrt0 : t0.regs (uReg rTmp) = d % 6 := by rw [hag0 (uReg rTmp) rTmp.isLt, hrT1]
        (hbranch 1 _ _ 44 t0 hbt0 (by omega) hrt0
          (fun h1 t1 hbt1 hm1' hi1' ho1' hag1' => by
            have hoth1 : ∀ r : UReg, r ≠ rOutX → r ≠ rOutY → r ≠ rTmp → t1.regs (uReg r) = s.regs (uReg r) :=
              fun r h1' h2' h3' => by rw [hag1' (uReg r) r.isLt, hoth0 r h1' h2' h3']
            have ⟨hts, htx, hty⟩ := h1S t1 hoth1
            obtain ⟨u, hbu, hmu, hiu, hou, hrx, hry, hoth, hex⟩ :=
              hpair (.sub (.add (.reg rS) (.reg rS)) (.reg rY)) (.sub (.add (.reg rX) (.reg rY)) (.reg rS)) t1 hbt1
                (hm1'.trans (hm0.trans hm1)) (hi1'.trans (hi0.trans hi1)) (ho1'.trans (ho0.trans ho1)) hoth1
                (by simp [RTerm.depth]) (by simp [RTerm.depth])
                (by simp only [RTerm.maxVal, RTerm.eval, hts, hty, max_le_iff]; and_intros <;> omega)
                (by simp only [RTerm.maxVal, RTerm.eval, hts, htx, hty, max_le_iff]; and_intros <;> omega)
                (fun t2 _ hag2 =>
                  ⟨by simp [RTerm.eval, hag2 rX hXX, hag2 rY hYX, hag2 rS hSX],
                   by simp only [RTerm.maxVal, RTerm.eval, hag2 rX hXX, hag2 rY hYX, hag2 rS hSX, hts, htx, hty, max_le_iff]
                      and_intros <;> omega⟩)
            exact ⟨u, hbu, ⟨hmu, hiu, hou, by simp [rotNShift, h1, hrx, RTerm.eval, hts, hty]; omega,
              by simp [rotNShift, h1, hry, RTerm.eval, hts, htx, hty], hoth⟩, hex.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
          (fun hn1 t1 hbt1 hm1' hi1' ho1' hag1' =>
            have hoth1 : ∀ r : UReg, r ≠ rOutX → r ≠ rOutY → r ≠ rTmp → t1.regs (uReg r) = s.regs (uReg r) :=
              fun r h1' h2' h3' => by rw [hag1' (uReg r) r.isLt, hoth0 r h1' h2' h3']
            have hrt1 : t1.regs (uReg rTmp) = d % 6 := by rw [hag1' (uReg rTmp) rTmp.isLt, hrt0]
            (hbranch 2 _ _ 38 t1 hbt1 (by omega) hrt1
              (fun h2 t2 hbt2 hm2' hi2' ho2' hag2' => by
                have hoth2 : ∀ r : UReg, r ≠ rOutX → r ≠ rOutY → r ≠ rTmp → t2.regs (uReg r) = s.regs (uReg r) :=
                  fun r h1' h2' h3' => by rw [hag2' (uReg r) r.isLt, hoth1 r h1' h2' h3']
                have ⟨hts, htx, hty⟩ := h1S t2 hoth2
                obtain ⟨u, hbu, hmu, hiu, hou, hrx, hry, hoth, hex⟩ :=
                  hpair (.sub (.sub (.mul (.const 3) (.reg rS)) (.reg rX)) (.reg rY)) (.reg rX) t2 hbt2
                    (hm2'.trans (hm1'.trans (hm0.trans hm1))) (hi2'.trans (hi1'.trans (hi0.trans hi1)))
                    (ho2'.trans (ho1'.trans (ho0.trans ho1))) hoth2
                    (by simp [RTerm.depth]) (by simp [RTerm.depth])
                    (by simp only [RTerm.maxVal, RTerm.eval, hts, htx, hty, max_le_iff]; and_intros <;> omega)
                    (by simp [RTerm.maxVal]; exact hbt2.1 _)
                    (fun t3 _ hag3 => ⟨by simp [RTerm.eval, hag3 rX hXX], by simp [RTerm.maxVal, hag3 rX hXX]; exact hbt2.1 _⟩)
                exact ⟨u, hbu, ⟨hmu, hiu, hou, by simp [rotNShift, h2, hrx, RTerm.eval, hts, htx, hty],
                  by simp [rotNShift, h2, hry, RTerm.eval, htx], hoth⟩, hex.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
              (fun hn2 t2 hbt2 hm2' hi2' ho2' hag2' =>
                have hoth2 : ∀ r : UReg, r ≠ rOutX → r ≠ rOutY → r ≠ rTmp → t2.regs (uReg r) = s.regs (uReg r) :=
                  fun r h1' h2' h3' => by rw [hag2' (uReg r) r.isLt, hoth1 r h1' h2' h3']
                have hrt2 : t2.regs (uReg rTmp) = d % 6 := by rw [hag2' (uReg rTmp) rTmp.isLt, hrt1]
                (hbranch 3 _ _ 32 t2 hbt2 (by omega) hrt2
                  (fun h3 t3 hbt3 hm3' hi3' ho3' hag3' => by
                    have hoth3 : ∀ r : UReg, r ≠ rOutX → r ≠ rOutY → r ≠ rTmp → t3.regs (uReg r) = s.regs (uReg r) :=
                      fun r h1' h2' h3' => by rw [hag3' (uReg r) r.isLt, hoth2 r h1' h2' h3']
                    have ⟨hts, htx, hty⟩ := h1S t3 hoth3
                    obtain ⟨u, hbu, hmu, hiu, hou, hrx, hry, hoth, hex⟩ :=
                      hpair (.sub (.add (.reg rS) (.reg rS)) (.reg rX)) (.sub (.add (.reg rS) (.reg rS)) (.reg rY)) t3 hbt3
                        (hm3'.trans (hm2'.trans (hm1'.trans (hm0.trans hm1))))
                        (hi3'.trans (hi2'.trans (hi1'.trans (hi0.trans hi1))))
                        (ho3'.trans (ho2'.trans (ho1'.trans (ho0.trans ho1)))) hoth3
                        (by simp [RTerm.depth]) (by simp [RTerm.depth])
                        (by simp only [RTerm.maxVal, RTerm.eval, hts, htx, max_le_iff]; and_intros <;> omega)
                        (by simp only [RTerm.maxVal, RTerm.eval, hts, hty, max_le_iff]; and_intros <;> omega)
                        (fun t4 _ hag4 =>
                          ⟨by simp [RTerm.eval, hag4 rS hSX, hag4 rY hYX],
                           by simp only [RTerm.maxVal, RTerm.eval, hag4 rS hSX, hag4 rY hYX, hts, hty, max_le_iff]
                              and_intros <;> omega⟩)
                    exact ⟨u, hbu, ⟨hmu, hiu, hou, by simp [rotNShift, h3, hrx, RTerm.eval, hts, htx]; omega,
                      by simp [rotNShift, h3, hry, RTerm.eval, hts, hty]; omega, hoth⟩, hex.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
                  (fun hn3 t3 hbt3 hm3' hi3' ho3' hag3' =>
                    have hoth3 : ∀ r : UReg, r ≠ rOutX → r ≠ rOutY → r ≠ rTmp → t3.regs (uReg r) = s.regs (uReg r) :=
                      fun r h1' h2' h3' => by rw [hag3' (uReg r) r.isLt, hoth2 r h1' h2' h3']
                    have hrt3 : t3.regs (uReg rTmp) = d % 6 := by rw [hag3' (uReg rTmp) rTmp.isLt, hrt2]
                    (hbranch 4 _ _ 26 t3 hbt3 (by omega) hrt3
                      (fun h4 t4 hbt4 hm4' hi4' ho4' hag4' => by
                        have hoth4 : ∀ r : UReg, r ≠ rOutX → r ≠ rOutY → r ≠ rTmp → t4.regs (uReg r) = s.regs (uReg r) :=
                          fun r h1' h2' h3' => by rw [hag4' (uReg r) r.isLt, hoth3 r h1' h2' h3']
                        have ⟨hts, htx, hty⟩ := h1S t4 hoth4
                        obtain ⟨u, hbu, hmu, hiu, hou, hrx, hry, hoth, hex⟩ :=
                          hpair (.reg rY) (.sub (.sub (.mul (.const 3) (.reg rS)) (.reg rX)) (.reg rY)) t4 hbt4
                            (hm4'.trans (hm3'.trans (hm2'.trans (hm1'.trans (hm0.trans hm1)))))
                            (hi4'.trans (hi3'.trans (hi2'.trans (hi1'.trans (hi0.trans hi1)))))
                            (ho4'.trans (ho3'.trans (ho2'.trans (ho1'.trans (ho0.trans ho1))))) hoth4
                            (by simp [RTerm.depth]) (by simp [RTerm.depth])
                            (by simp [RTerm.maxVal]; exact hbt4.1 _)
                            (by simp only [RTerm.maxVal, RTerm.eval, hts, htx, hty, max_le_iff]; and_intros <;> omega)
                            (fun t5 _ hag5 =>
                              ⟨by simp [RTerm.eval, hag5 rS hSX, hag5 rX hXX, hag5 rY hYX],
                               by simp only [RTerm.maxVal, RTerm.eval, hag5 rS hSX, hag5 rX hXX, hag5 rY hYX, hts, htx, hty, max_le_iff]
                                  and_intros <;> omega⟩)
                        exact ⟨u, hbu, ⟨hmu, hiu, hou, by simp [rotNShift, h4, hrx, RTerm.eval, hty],
                          by simp [rotNShift, h4, hry, RTerm.eval, hts, htx, hty], hoth⟩,
                          hex.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
                      (fun hn4 t4 hbt4 hm4' hi4' ho4' hag4' => by
                        have hoth4 : ∀ r : UReg, r ≠ rOutX → r ≠ rOutY → r ≠ rTmp → t4.regs (uReg r) = s.regs (uReg r) :=
                          fun r h1' h2' h3' => by rw [hag4' (uReg r) r.isLt, hoth3 r h1' h2' h3']
                        have ⟨hts, htx, hty⟩ := h1S t4 hoth4
                        obtain ⟨u, hbu, hmu, hiu, hou, hrx, hry, hoth, hex⟩ :=
                          hpair (.sub (.add (.reg rX) (.reg rY)) (.reg rS)) (.sub (.add (.reg rS) (.reg rS)) (.reg rX)) t4 hbt4
                            (hm4'.trans (hm3'.trans (hm2'.trans (hm1'.trans (hm0.trans hm1)))))
                            (hi4'.trans (hi3'.trans (hi2'.trans (hi1'.trans (hi0.trans hi1)))))
                            (ho4'.trans (ho3'.trans (ho2'.trans (ho1'.trans (ho0.trans ho1))))) hoth4
                            (by simp [RTerm.depth]) (by simp [RTerm.depth])
                            (by simp only [RTerm.maxVal, RTerm.eval, hts, htx, hty, max_le_iff]; and_intros <;> omega)
                            (by simp only [RTerm.maxVal, RTerm.eval, hts, htx, max_le_iff]; and_intros <;> omega)
                            (fun t5 _ hag5 =>
                              ⟨by simp [RTerm.eval, hag5 rS hSX, hag5 rX hXX],
                               by simp only [RTerm.maxVal, RTerm.eval, hag5 rS hSX, hag5 rX hXX, hts, htx, max_le_iff]
                                  and_intros <;> omega⟩)
                        have h5 : d % 6 = 5 := by omega
                        exact ⟨u, hbu, ⟨hmu, hiu, hou, by simp [rotNShift, h5, hrx, RTerm.eval, hts, htx, hty],
                          by simp [rotNShift, h5, hry, RTerm.eval, hts, htx]; omega, hoth⟩,
                          hex.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)).elim fun u hu =>
                      ⟨u, hu.1, hu.2.1, hu.2.2.mono (by omega) le_rfl le_rfl⟩)).elim fun u hu =>
                ⟨u, hu.1, hu.2.1, hu.2.2.mono (by omega) le_rfl le_rfl⟩)).elim fun u hu =>
          ⟨u, hu.1, hu.2.1, hu.2.2.mono (by omega) le_rfl le_rfl⟩)).elim fun u hu =>
        ⟨u, hu.1, hu.2.1, hu.2.2.mono (by omega) le_rfl le_rfl⟩)
  exact ⟨sEnd, hbdEnd, hmE, hiE, hoE, hrxE, hryE, hothE, (hex1.seq hexIf).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩

private lemma mul_ite_one_zero (k : ℕ) (P : Prop) [Decidable P] :
    k * (if P then 1 else 0) = if P then k else 0 := by
  split_ifs <;> omega

/-- Branchless direction extractor `rOut := triDirOfNat uX uY vX vY`. -/
private def rTriDirOf (rUX rUY rVX rVY rOut : UReg) : RAMProg 32 :=
  rSeq [
    rAssign rOut (.const 0),
    rIfNz (.mul (.eq (.reg rVX) (.reg rUX)) (.eq (.reg rVY) (.add (.reg rUY) (.const 1))))
      (rAssign rOut (.add (.reg rOut) (.const 1))) .skip,
    rIfNz (.mul (.eq (.add (.reg rVX) (.const 1)) (.reg rUX)) (.eq (.reg rVY) (.add (.reg rUY) (.const 1))))
      (rAssign rOut (.add (.reg rOut) (.const 2))) .skip,
    rIfNz (.mul (.eq (.add (.reg rVX) (.const 1)) (.reg rUX)) (.eq (.reg rVY) (.reg rUY)))
      (rAssign rOut (.add (.reg rOut) (.const 3))) .skip,
    rIfNz (.mul (.eq (.reg rVX) (.reg rUX)) (.eq (.add (.reg rVY) (.const 1)) (.reg rUY)))
      (rAssign rOut (.add (.reg rOut) (.const 4))) .skip,
    rIfNz (.mul (.eq (.reg rVX) (.add (.reg rUX) (.const 1))) (.eq (.add (.reg rVY) (.const 1)) (.reg rUY)))
      (rAssign rOut (.add (.reg rOut) (.const 5))) .skip
  ]

private lemma rTriDirOf_execV {rUX rUY rVX rVY rOut : UReg} {uX uY vX vY V M : ℕ} {s : RAMState 32}
    (h1 : rUX ≠ rOut) (h2 : rUY ≠ rOut) (h3 : rVX ≠ rOut) (h4 : rVY ≠ rOut)
    (hs : ValBounded s V M) (h15V : 15 ≤ V)
    (huXV : uX + 1 ≤ V) (huYV : uY + 1 ≤ V) (hvXV : vX + 1 ≤ V) (hvYV : vY + 1 ≤ V)
    (hrUX : s.regs (uReg rUX) = uX) (hrUY : s.regs (uReg rUY) = uY)
    (hrVX : s.regs (uReg rVX) = vX) (hrVY : s.regs (uReg rVY) = vY) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rOut) = triDirOfNat uX uY vX vY ∧
      (∀ r : UReg, r ≠ rOut → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (rTriDirOf rUX rUY rVX rVY rOut) s s' 75 V M := by
  have hstep : ∀ (c : ℕ) (cond : RTerm) (Pcond : Prop) [Decidable Pcond] (st : RAMState 32),
      ValBounded st V M → c ≤ 5 → st.regs (uReg rOut) ≤ 10 →
      cond.depth ≤ 7 → cond.maxVal st.regs st.mem ≤ V →
      (cond.eval st.regs st.mem ≠ 0 ↔ Pcond) →
      ∃ st' : RAMState 32, ValBounded st' V M ∧
        st'.mem = st.mem ∧ st'.inp = st.inp ∧ st'.out = st.out ∧
        st'.regs (uReg rOut) = st.regs (uReg rOut) + (if Pcond then c else 0) ∧
        (∀ r : UReg, r ≠ rOut → st'.regs (uReg r) = st.regs (uReg r)) ∧
        ExecV (rIfNz cond (rAssign rOut (.add (.reg rOut) (.const c))) .skip) st st' (cond.steps + 4) V M := by
    intro c cond Pcond _ st hst hc hro hd hmv hiff
    obtain ⟨st', hbd', ⟨hm', hi', ho', hro', hoth'⟩, hex'⟩ :=
      rIfNz_execV (K := 3) hst hd hmv
        (P := fun u => u.mem = st.mem ∧ u.inp = st.inp ∧ u.out = st.out ∧
          u.regs (uReg rOut) = st.regs (uReg rOut) + (if Pcond then c else 0) ∧
          (∀ r : UReg, r ≠ rOut → u.regs (uReg r) = st.regs (uReg r)))
        (fun hnz t1 hbt1 hm1 hi1 ho1 hag1 => by
          have hp : Pcond := hiff.mp hnz
          have ht1o : t1.regs (uReg rOut) = st.regs (uReg rOut) := hag1 (uReg rOut) rOut.isLt
          obtain ⟨t2, hbt2, hm2, hi2, ho2, hr2, hag2, hex2⟩ :=
            rAssign_execV (dst := rOut) (e := .add (.reg rOut) (.const c)) hbt1 (by simp [RTerm.depth])
              (by simp only [RTerm.maxVal, RTerm.eval, ht1o, max_le_iff]; and_intros <;> omega)
          exact ⟨t2, hbt2, ⟨hm2.trans hm1, hi2.trans hi1, ho2.trans ho1,
            by simp [hp, hr2, RTerm.eval, ht1o],
            fun r hr => by rw [hag2 r hr, hag1 (uReg r) r.isLt]⟩, hex2.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
        (fun hz t1 hbt1 hm1 hi1 ho1 hag1 => by
          have hnp : ¬ Pcond := fun hp => hiff.mpr hp hz
          exact ⟨t1, hbt1, ⟨hm1, hi1, ho1, by simp [hnp, hag1 (uReg rOut) rOut.isLt],
            fun r _ => hag1 (uReg r) r.isLt⟩, (ExecV.skip hbt1).mono (by omega) le_rfl le_rfl⟩)
    exact ⟨st', hbd', hm', hi', ho', hro', hoth', hex'⟩
  have hmul_eq_mv : ∀ (a b c d' : RTerm) (st : RAMState 32),
      a.maxVal st.regs st.mem ≤ V → b.maxVal st.regs st.mem ≤ V →
      c.maxVal st.regs st.mem ≤ V → d'.maxVal st.regs st.mem ≤ V →
      (RTerm.mul (.eq a b) (.eq c d')).maxVal st.regs st.mem ≤ V := fun a b c d' st ha hb hc hd => by
    simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
    refine ⟨⟨⟨⟨ha, hb⟩, ?_⟩, ⟨⟨hc, hd⟩, ?_⟩⟩, ?_⟩ <;> split_ifs <;> omega
  have hadd1_mv : ∀ (r : UReg) (st : RAMState 32), st.regs (uReg r) + 1 ≤ V →
      (RTerm.add (.reg r) (.const 1)).maxVal st.regs st.mem ≤ V := fun r st hr => by
    simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨⟨by omega, by omega⟩, hr⟩
  have hreg_mv : ∀ (r : UReg) (st : RAMState 32), ValBounded st V M →
      (RTerm.reg r).maxVal st.regs st.mem ≤ V := fun r st hst => hst.1 _
  have hmul_eq_iff : ∀ (a b c d' : ℕ),
      ((if a = b then 1 else 0) * (if c = d' then 1 else 0) ≠ 0) ↔ (a = b ∧ c = d') := fun a b c d' => by
    by_cases h1 : a = b <;> by_cases h2 : c = d' <;> simp [h1, h2]
  obtain ⟨s0, hb0, hm0, hi0, ho0, hr0, hag0, hx0⟩ :=
    rAssign_execV (dst := rOut) (e := .const 0) hs (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
  rw [RTerm.eval] at hr0
  have hregs : ∀ (st : RAMState 32), (∀ r : UReg, r ≠ rOut → st.regs (uReg r) = s.regs (uReg r)) →
      st.regs (uReg rUX) = uX ∧ st.regs (uReg rUY) = uY ∧ st.regs (uReg rVX) = vX ∧ st.regs (uReg rVY) = vY :=
    fun st h => ⟨by rw [h rUX h1, hrUX], by rw [h rUY h2, hrUY], by rw [h rVX h3, hrVX], by rw [h rVY h4, hrVY]⟩
  have ⟨s0UX, s0UY, s0VX, s0VY⟩ := hregs s0 hag0
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr1, hag1, hx1⟩ :=
    hstep 1 (.mul (.eq (.reg rVX) (.reg rUX)) (.eq (.reg rVY) (.add (.reg rUY) (.const 1))))
      (vX = uX ∧ vY = uY + 1) s0 hb0 (by omega) (by omega) (by simp [RTerm.depth])
      (hmul_eq_mv _ _ _ _ s0 (hreg_mv _ _ hb0) (hreg_mv _ _ hb0) (hreg_mv _ _ hb0) (hadd1_mv _ _ (by omega)))
      (by simp only [RTerm.eval, s0UX, s0UY, s0VX, s0VY]; exact hmul_eq_iff _ _ _ _)
  have hag1' : ∀ r : UReg, r ≠ rOut → s1.regs (uReg r) = s.regs (uReg r) := fun r hr => (hag1 r hr).trans (hag0 r hr)
  have ⟨s1UX, s1UY, s1VX, s1VY⟩ := hregs s1 hag1'
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr2, hag2, hx2⟩ :=
    hstep 2 (.mul (.eq (.add (.reg rVX) (.const 1)) (.reg rUX)) (.eq (.reg rVY) (.add (.reg rUY) (.const 1))))
      (vX + 1 = uX ∧ vY = uY + 1) s1 hb1 (by omega) (by rw [hr1, hr0]; split_ifs <;> omega) (by simp [RTerm.depth])
      (hmul_eq_mv _ _ _ _ s1 (hadd1_mv _ _ (by omega)) (hreg_mv _ _ hb1) (hreg_mv _ _ hb1) (hadd1_mv _ _ (by omega)))
      (by simp only [RTerm.eval, s1UX, s1UY, s1VX, s1VY]; exact hmul_eq_iff _ _ _ _)
  have hag2' : ∀ r : UReg, r ≠ rOut → s2.regs (uReg r) = s.regs (uReg r) := fun r hr => (hag2 r hr).trans (hag1' r hr)
  have ⟨s2UX, s2UY, s2VX, s2VY⟩ := hregs s2 hag2'
  obtain ⟨s3, hb3, hm3, hi3, ho3, hr3, hag3, hx3⟩ :=
    hstep 3 (.mul (.eq (.add (.reg rVX) (.const 1)) (.reg rUX)) (.eq (.reg rVY) (.reg rUY)))
      (vX + 1 = uX ∧ vY = uY) s2 hb2 (by omega) (by rw [hr2, hr1, hr0]; split_ifs <;> omega) (by simp [RTerm.depth])
      (hmul_eq_mv _ _ _ _ s2 (hadd1_mv _ _ (by omega)) (hreg_mv _ _ hb2) (hreg_mv _ _ hb2) (hreg_mv _ _ hb2))
      (by simp only [RTerm.eval, s2UX, s2UY, s2VX, s2VY]; exact hmul_eq_iff _ _ _ _)
  have hag3' : ∀ r : UReg, r ≠ rOut → s3.regs (uReg r) = s.regs (uReg r) := fun r hr => (hag3 r hr).trans (hag2' r hr)
  have ⟨s3UX, s3UY, s3VX, s3VY⟩ := hregs s3 hag3'
  obtain ⟨s4, hb4, hm4, hi4, ho4, hr4, hag4, hx4⟩ :=
    hstep 4 (.mul (.eq (.reg rVX) (.reg rUX)) (.eq (.add (.reg rVY) (.const 1)) (.reg rUY)))
      (vX = uX ∧ vY + 1 = uY) s3 hb3 (by omega) (by rw [hr3, hr2, hr1, hr0]; split_ifs <;> omega) (by simp [RTerm.depth])
      (hmul_eq_mv _ _ _ _ s3 (hreg_mv _ _ hb3) (hreg_mv _ _ hb3) (hadd1_mv _ _ (by omega)) (hreg_mv _ _ hb3))
      (by simp only [RTerm.eval, s3UX, s3UY, s3VX, s3VY]; exact hmul_eq_iff _ _ _ _)
  have hag4' : ∀ r : UReg, r ≠ rOut → s4.regs (uReg r) = s.regs (uReg r) := fun r hr => (hag4 r hr).trans (hag3' r hr)
  have ⟨s4UX, s4UY, s4VX, s4VY⟩ := hregs s4 hag4'
  obtain ⟨s5, hb5, hm5, hi5, ho5, hr5, hag5, hx5⟩ :=
    hstep 5 (.mul (.eq (.reg rVX) (.add (.reg rUX) (.const 1))) (.eq (.add (.reg rVY) (.const 1)) (.reg rUY)))
      (vX = uX + 1 ∧ vY + 1 = uY) s4 hb4 (by omega) (by rw [hr4, hr3, hr2, hr1, hr0]; split_ifs <;> omega)
      (by simp [RTerm.depth])
      (hmul_eq_mv _ _ _ _ s4 (hreg_mv _ _ hb4) (hadd1_mv _ _ (by omega)) (hadd1_mv _ _ (by omega)) (hreg_mv _ _ hb4))
      (by simp only [RTerm.eval, s4UX, s4UY, s4VX, s4VY]; exact hmul_eq_iff _ _ _ _)
  refine ⟨s5, hb5, hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0)))),
    hi5.trans (hi4.trans (hi3.trans (hi2.trans (hi1.trans hi0)))),
    ho5.trans (ho4.trans (ho3.trans (ho2.trans (ho1.trans ho0)))), ?_,
    fun r hr => (hag5 r hr).trans (hag4' r hr),
    (hx0.seq (hx1.seq (hx2.seq (hx3.seq (hx4.seq hx5))))).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
  rw [hr5, hr4, hr3, hr2, hr1, hr0]; unfold triDirOfNat
  simp only [Nat.zero_add, mul_ite_one_zero]

/-- Convert shifted coordinate `x = (z + S).toNat` directly into `rOut := shiftToZEnc S x`. -/
private def rShiftToZEnc (rS rX rOut : UReg) : RAMProg 32 :=
  rIfNz (.lt (.reg rX) (.reg rS))
    (rAssign rOut (.add (.mul (.const 2) (.sub (.reg rS) (.reg rX))) (.const 1)))
    (rAssign rOut (.mul (.const 2) (.sub (.reg rX) (.reg rS))))

private lemma rShiftToZEnc_execV {rS rX rOut : UReg} {S x V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (h2V : 2 * max S x + 2 ≤ V)
    (hrS : s.regs (uReg rS) = S) (hrX : s.regs (uReg rX) = x) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rOut) = shiftToZEnc S x ∧
      (∀ r : UReg, r ≠ rOut → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (rShiftToZEnc rS rX rOut) s s' 12 V M := by
  have hlt_mv : (RTerm.lt (.reg rX) (.reg rS)).maxVal s.regs s.mem ≤ V := by
    simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hs.1 _, hs.1 _⟩, ?_⟩; split_ifs <;> omega
  obtain ⟨s', hbd', ⟨hm', hi', ho', hro', hoth'⟩, hex'⟩ :=
    rIfNz_execV (K := 7) hs (by simp [RTerm.depth]) hlt_mv
      (P := fun st => st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
        st.regs (uReg rOut) = shiftToZEnc S x ∧
        (∀ r : UReg, r ≠ rOut → st.regs (uReg r) = s.regs (uReg r)))
      (fun hnz t1 hbt1 hm1 hi1 ho1 hag1 => by
        have hlt : x < S := by simp only [RTerm.eval, hrX, hrS] at hnz; split_ifs at hnz with h <;> [exact h; contradiction]
        have ht1S : t1.regs (uReg rS) = S := by rw [hag1 (uReg rS) rS.isLt, hrS]
        have ht1X : t1.regs (uReg rX) = x := by rw [hag1 (uReg rX) rX.isLt, hrX]
        obtain ⟨t2, hbt2, hm2, hi2, ho2, hr2, hag2, hex2⟩ :=
          rAssign_execV (dst := rOut) (e := .add (.mul (.const 2) (.sub (.reg rS) (.reg rX))) (.const 1)) hbt1
            (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht1S, ht1X, max_le_iff]; and_intros <;> omega)
        exact ⟨t2, hbt2, ⟨hm2.trans hm1, hi2.trans hi1, ho2.trans ho1,
          by simp [shiftToZEnc, hlt, hr2, RTerm.eval, ht1S, ht1X],
          fun r hr => by rw [hag2 r hr, hag1 (uReg r) r.isLt]⟩, hex2.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
      (fun hz t1 hbt1 hm1 hi1 ho1 hag1 => by
        have hnlt : ¬ x < S := by simp only [RTerm.eval, hrX, hrS] at hz; intro h; simp [h] at hz
        have ht1S : t1.regs (uReg rS) = S := by rw [hag1 (uReg rS) rS.isLt, hrS]
        have ht1X : t1.regs (uReg rX) = x := by rw [hag1 (uReg rX) rX.isLt, hrX]
        have hmx1 := le_max_left S x; have hmx2 := le_max_right S x
        obtain ⟨t2, hbt2, hm2, hi2, ho2, hr2, hag2, hex2⟩ :=
          rAssign_execV (dst := rOut) (e := .mul (.const 2) (.sub (.reg rX) (.reg rS))) hbt1
            (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht1S, ht1X, max_le_iff]; and_intros <;> omega)
        exact ⟨t2, hbt2, ⟨hm2.trans hm1, hi2.trans hi1, ho2.trans ho1,
          by simp [shiftToZEnc, hnlt, hr2, RTerm.eval, ht1S, ht1X],
          fun r hr => by rw [hag2 r hr, hag1 (uReg r) r.isLt]⟩, hex2.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
  exact ⟨s', hbd', hm', hi', ho', hro', hoth', hex'.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩

/-- Compute `rOut := centerRotNat (reg rQ) (reg rIdx)` using `rTmp` (`rOut ≠ rTmp`, both distinct from `rQ`). -/
private def rCenterRot (rQ rIdx rOut rTmp : UReg) : RAMProg 32 :=
  rSeq [
    rAssign rTmp (.mod (.reg rIdx) (.sub (.mul (.const 12) (.reg rQ)) (.const 11))),
    rIfNz (.lt (.reg rTmp) (.sub (.mul (.const 6) (.reg rQ)) (.const 5)))
      (rIfNz (.eq (.reg rTmp) (.const 0))
        (rAssign rOut (.const 2))
        (rSeq [
          rAssign rTmp (.add (.const 5) (.reg rTmp)),
          rAssign rOut (.mod (.div (.reg rTmp) (.reg rQ)) (.const 6)),
          rIfNz (.mod (.reg rTmp) (.reg rQ))
            (rAssign rOut (.mod (.add (.reg rOut) (.const 5)) (.const 6)))
            (rAssign rOut (.mod (.add (.reg rOut) (.const 1)) (.const 6)))
        ]))
      (rSeq [
        rAssign rTmp (.sub (.reg rTmp) (.sub (.mul (.const 6) (.reg rQ)) (.const 5))),
        rIfNz (.eq (.reg rTmp) (.const 0))
          (rAssign rOut (.const 5))
          (rSeq [
            rAssign rTmp (.mod (.add (.const 5) (.reg rTmp)) (.mul (.const 6) (.sub (.reg rQ) (.const 1)))),
            rAssign rOut (.mod (.div (.reg rTmp) (.sub (.reg rQ) (.const 1))) (.const 6)),
            rIfNz (.mod (.reg rTmp) (.sub (.reg rQ) (.const 1)))
              (rAssign rOut (.mod (.add (.reg rOut) (.const 5)) (.const 6)))
              (rAssign rOut (.mod (.add (.reg rOut) (.const 1)) (.const 6)))
          ])
      ])
  ]

private lemma rCenterRot_execV {rQ rIdx rOut rTmp : UReg} {q cIdx V M : ℕ} {s : RAMState 32}
    (hoT : rOut ≠ rTmp) (hqO : rQ ≠ rOut) (hqT : rQ ≠ rTmp)
    (hs : ValBounded s V M) (hq12 : 12 ≤ q) (hV : 12 * q + 10 ≤ V)
    (hrQ : s.regs (uReg rQ) = q) (hrIdx : s.regs (uReg rIdx) = cIdx) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg rOut) = centerRotNat q cIdx ∧
      (∀ r : UReg, r ≠ rOut → r ≠ rTmp → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (rCenterRot rQ rIdx rOut rTmp) s s' 70 V M := by
  set loc := cIdx % (12 * q - 11)
  have hloc_lt : loc < 12 * q - 11 := Nat.mod_lt _ (by omega)
  obtain ⟨s1, hb1, hm1, hi1, ho1, hrT1, hag1, hx1⟩ :=
    rAssign_execV (dst := rTmp) (e := .mod (.reg rIdx) (.sub (.mul (.const 12) (.reg rQ)) (.const 11))) hs
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hrQ, hrIdx, max_le_iff]
          refine ⟨⟨by rw [← hrIdx]; exact hs.1 _, ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩)
  simp only [RTerm.eval, hrQ, hrIdx] at hrT1
  have hs1Q : s1.regs (uReg rQ) = q := by rw [hag1 rQ hqT, hrQ]
  let P : RAMState 32 → Prop := fun st =>
    st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
    st.regs (uReg rOut) = centerRotNat q cIdx ∧
    (∀ r : UReg, r ≠ rOut → r ≠ rTmp → st.regs (uReg r) = s.regs (uReg r))
  -- Helper for the shared `if k % d = 0 then (side + 1) % 6 else (side + 5) % 6` suffix
  have hfin : ∀ (dTerm : RTerm) (kVal dVal : ℕ) (st : RAMState 32),
      ValBounded st V M → st.mem = s.mem → st.inp = s.inp → st.out = s.out →
      (∀ r : UReg, r ≠ rOut → r ≠ rTmp → st.regs (uReg r) = s.regs (uReg r)) →
      st.regs (uReg rTmp) = kVal → st.regs (uReg rOut) = (kVal / dVal) % 6 →
      dTerm.depth ≤ 5 → dTerm.maxVal st.regs st.mem ≤ V → dTerm.eval st.regs st.mem = dVal →
      (if kVal % dVal = 0 then ((kVal / dVal) % 6 + 1) % 6 else ((kVal / dVal) % 6 + 5) % 6) = centerRotNat q cIdx →
      ∃ u : RAMState 32, ValBounded u V M ∧ P u ∧
        ExecV (rIfNz (.mod (.reg rTmp) dTerm)
          (rAssign rOut (.mod (.add (.reg rOut) (.const 5)) (.const 6)))
          (rAssign rOut (.mod (.add (.reg rOut) (.const 1)) (.const 6)))) st u (dTerm.steps + 10) V M := by
    intro dTerm kVal dVal st hst hm hi ho hoth hk ho' hd hmv hev htarget
    have hside_lt : (kVal / dVal) % 6 < 6 := Nat.mod_lt _ (by decide)
    have hcond_mv : (RTerm.mod (.reg rTmp) dTerm).maxVal st.regs st.mem ≤ V := by
      simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
      exact ⟨⟨hst.1 _, hmv⟩, (Nat.mod_le _ _).trans (hst.1 _)⟩
    obtain ⟨u, hbu, hPu, hxu⟩ :=
      rIfNz_execV (K := 6) hst (by simp [RTerm.depth]; omega) hcond_mv (P := P)
        (fun hnz t1 hbt1 hmt1 hit1 hot1 hagt1 => by
          have hmod_ne : kVal % dVal ≠ 0 := by simp only [RTerm.eval, hk, hev] at hnz; exact hnz
          have ht1O : t1.regs (uReg rOut) = (kVal / dVal) % 6 := by rw [hagt1 (uReg rOut) rOut.isLt, ho']
          obtain ⟨t2, hbt2, hmt2, hit2, hot2, hrt2, hagt2, hext2⟩ :=
            rAssign_execV (dst := rOut) (e := .mod (.add (.reg rOut) (.const 5)) (.const 6)) hbt1
              (by simp [RTerm.depth])
              (by simp only [RTerm.maxVal, RTerm.eval, ht1O, max_le_iff]; and_intros <;> omega)
          exact ⟨t2, hbt2, ⟨hmt2.trans (hmt1.trans hm), hit2.trans (hit1.trans hi), hot2.trans (hot1.trans ho),
            by rw [hrt2, ← htarget]; simp [RTerm.eval, ht1O, hmod_ne],
            fun r h1 h2 => by rw [hagt2 r h1, hagt1 (uReg r) r.isLt, hoth r h1 h2]⟩,
            hext2.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
        (fun hz t1 hbt1 hmt1 hit1 hot1 hagt1 => by
          have hmod_eq : kVal % dVal = 0 := by simp only [RTerm.eval, hk, hev] at hz; exact hz
          have ht1O : t1.regs (uReg rOut) = (kVal / dVal) % 6 := by rw [hagt1 (uReg rOut) rOut.isLt, ho']
          obtain ⟨t2, hbt2, hmt2, hit2, hot2, hrt2, hagt2, hext2⟩ :=
            rAssign_execV (dst := rOut) (e := .mod (.add (.reg rOut) (.const 1)) (.const 6)) hbt1
              (by simp [RTerm.depth])
              (by simp only [RTerm.maxVal, RTerm.eval, ht1O, max_le_iff]; and_intros <;> omega)
          exact ⟨t2, hbt2, ⟨hmt2.trans (hmt1.trans hm), hit2.trans (hit1.trans hi), hot2.trans (hot1.trans ho),
            by rw [hrt2, ← htarget]; simp [RTerm.eval, ht1O, hmod_eq],
            fun r h1 h2 => by rw [hagt2 r h1, hagt1 (uReg r) r.isLt, hoth r h1 h2]⟩,
            hext2.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
    exact ⟨u, hbu, hPu, hxu.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩
  have hcond_mv : (RTerm.lt (.reg rTmp) (.sub (.mul (.const 6) (.reg rQ)) (.const 5))).maxVal s1.regs s1.mem ≤ V := by
    simp only [RTerm.maxVal, RTerm.eval, hrT1, hs1Q, max_le_iff]
    and_intros <;> (try split_ifs) <;> omega
  obtain ⟨sEnd, hbE, ⟨hmE, hiE, hoE, hroE, hothE⟩, hx2⟩ :=
    rIfNz_execV (K := 52) hb1 (by simp [RTerm.depth]) hcond_mv (P := P)
      (fun hlt t1 hbt1 hmt1 hit1 hot1 hagt1 => by
        have hloc_o : loc < 6 * q - 5 := by
          simp only [RTerm.eval, hrT1, hs1Q] at hlt; split_ifs at hlt with h <;> [exact h; contradiction]
        have ht1T : t1.regs (uReg rTmp) = loc := by rw [hagt1 (uReg rTmp) rTmp.isLt, hrT1]
        have ht1Q : t1.regs (uReg rQ) = q := by rw [hagt1 (uReg rQ) rQ.isLt, hs1Q]
        have heq_mv : (RTerm.eq (.reg rTmp) (.const 0)).maxVal t1.regs t1.mem ≤ V := by
          simp only [RTerm.maxVal, RTerm.eval, ht1T, max_le_iff]; and_intros <;> (try split_ifs) <;> omega
        obtain ⟨u, hbu, hPu, hxu⟩ := rIfNz_execV (K := 35) hbt1 (by simp [RTerm.depth]) heq_mv (P := P)
          (fun hz t2 hbt2 hmt2 hit2 hot2 hagt2 => by
            have hloc0 : loc = 0 := by simp only [RTerm.eval, ht1T] at hz; split_ifs at hz with h <;> [exact h; contradiction]
            obtain ⟨t3, hbt3, hmt3, hit3, hot3, hrt3, hagt3, hext3⟩ :=
              rAssign_execV (dst := rOut) (e := .const 2) hbt2 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
            exact ⟨t3, hbt3, ⟨hmt3.trans (hmt2.trans (hmt1.trans hm1)), hit3.trans (hit2.trans (hit1.trans hi1)),
              hot3.trans (hot2.trans (hot1.trans ho1)),
              by rw [hrt3, RTerm.eval]; unfold centerRotNat centerLocalRotNat; change 2 = if loc < _ then _ else _
                 simp only [hloc_o, ↓reduceIte]; change 2 = if loc = 0 then 2 else _; simp [hloc0],
              fun r h1 h2 => by rw [hagt3 r h1, hagt2 (uReg r) r.isLt, hagt1 (uReg r) r.isLt, hag1 r h2]⟩,
              hext3.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
          (fun hnz t2 hbt2 hmt2 hit2 hot2 hagt2 => by
            have hlocN0 : loc ≠ 0 := by simp only [RTerm.eval, ht1T] at hnz; intro h; simp [h] at hnz
            have ht2T : t2.regs (uReg rTmp) = loc := by rw [hagt2 (uReg rTmp) rTmp.isLt, ht1T]
            have ht2Q : t2.regs (uReg rQ) = q := by rw [hagt2 (uReg rQ) rQ.isLt, ht1Q]
            obtain ⟨t3, hbt3, hmt3, hit3, hot3, hrt3, hagt3, hext3⟩ :=
              rAssign_execV (dst := rTmp) (e := .add (.const 5) (.reg rTmp)) hbt2 (by simp [RTerm.depth])
                (by simp only [RTerm.maxVal, RTerm.eval, ht2T, max_le_iff]; and_intros <;> omega)
            simp only [RTerm.eval, ht2T] at hrt3
            have ht3Q : t3.regs (uReg rQ) = q := by rw [hagt3 rQ hqT, ht2Q]
            have hdivV : (5 + loc) / q ≤ V := (Nat.div_le_self _ _).trans (by omega)
            have hmodV : (5 + loc) / q % 6 ≤ V := (Nat.mod_le _ _).trans hdivV
            obtain ⟨t4, hbt4, hmt4, hit4, hot4, hrt4, hagt4, hext4⟩ :=
              rAssign_execV (dst := rOut) (e := .mod (.div (.reg rTmp) (.reg rQ)) (.const 6)) hbt3 (by simp [RTerm.depth])
                (by simp only [RTerm.maxVal, RTerm.eval, hrt3, ht3Q, max_le_iff]; and_intros <;> omega)
            simp only [RTerm.eval, hrt3, ht3Q] at hrt4
            have ht4T : t4.regs (uReg rTmp) = 5 + loc := by rw [hagt4 rTmp hoT.symm, hrt3]
            have ht4Q : t4.regs (uReg rQ) = q := by rw [hagt4 rQ hqO, ht3Q]
            obtain ⟨u, hbu, hPu, hxu⟩ := hfin (.reg rQ) (5 + loc) q t4 hbt4
              (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hm1))))
              (hit4.trans (hit3.trans (hit2.trans (hit1.trans hi1))))
              (hot4.trans (hot3.trans (hot2.trans (hot1.trans ho1))))
              (fun r h1 h2 => by rw [hagt4 r h1, hagt3 r h2, hagt2 (uReg r) r.isLt, hagt1 (uReg r) r.isLt, hag1 r h2])
              ht4T hrt4 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hbt4.1 _) (by simp [RTerm.eval, ht4Q])
              (by unfold centerRotNat centerLocalRotNat; change _ = if loc < _ then _ else _
                  simp only [hloc_o, ↓reduceIte]; change _ = if loc = 0 then _ else _; simp only [hlocN0, ↓reduceIte]; rfl)
            exact ⟨u, hbu, hPu, (hext3.seq (hext4.seq hxu)).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
        exact ⟨u, hbu, hPu, hxu.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
      (fun hnlt t1 hbt1 hmt1 hit1 hot1 hagt1 => by
        have hloc_ge : ¬ loc < 6 * q - 5 := by
          simp only [RTerm.eval, hrT1, hs1Q] at hnlt; intro h; dsimp only [loc] at h; simp [h] at hnlt
        have ht1T : t1.regs (uReg rTmp) = loc := by rw [hagt1 (uReg rTmp) rTmp.isLt, hrT1]
        have ht1Q : t1.regs (uReg rQ) = q := by rw [hagt1 (uReg rQ) rQ.isLt, hs1Q]
        set j := loc - (6 * q - 5)
        obtain ⟨t2, hbt2, hmt2, hit2, hot2, hrt2, hagt2, hext2⟩ :=
          rAssign_execV (dst := rTmp) (e := .sub (.reg rTmp) (.sub (.mul (.const 6) (.reg rQ)) (.const 5))) hbt1
            (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht1T, ht1Q, max_le_iff]; and_intros <;> omega)
        simp only [RTerm.eval, ht1T, ht1Q] at hrt2
        have ht2Q : t2.regs (uReg rQ) = q := by rw [hagt2 rQ hqT, ht1Q]
        have heq_mv : (RTerm.eq (.reg rTmp) (.const 0)).maxVal t2.regs t2.mem ≤ V := by
          simp only [RTerm.maxVal, RTerm.eval, hrt2, max_le_iff]; and_intros <;> (try split_ifs) <;> omega
        obtain ⟨u, hbu, hPu, hxu⟩ := rIfNz_execV (K := 40) hbt2 (by simp [RTerm.depth]) heq_mv (P := P)
          (fun hz t3 hbt3 hmt3 hit3 hot3 hagt3 => by
            have hj0 : j = 0 := by simp only [RTerm.eval, hrt2] at hz; split_ifs at hz with h <;> [exact h; contradiction]
            obtain ⟨t4, hbt4, hmt4, hit4, hot4, hrt4, hagt4, hext4⟩ :=
              rAssign_execV (dst := rOut) (e := .const 5) hbt3 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
            exact ⟨t4, hbt4, ⟨hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hm1))),
              hit4.trans (hit3.trans (hit2.trans (hit1.trans hi1))),
              hot4.trans (hot3.trans (hot2.trans (hot1.trans ho1))),
              by rw [hrt4, RTerm.eval]; unfold centerRotNat centerLocalRotNat; change 5 = if loc < _ then _ else _
                 simp only [hloc_ge, ↓reduceIte]; change 5 = if j = 0 then 5 else _; simp [hj0],
              fun r h1 h2 => by rw [hagt4 r h1, hagt3 (uReg r) r.isLt, hagt2 r h2, hagt1 (uReg r) r.isLt, hag1 r h2]⟩,
              hext4.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
          (fun hnz t3 hbt3 hmt3 hit3 hot3 hagt3 => by
            have hjN0 : j ≠ 0 := by
              simp only [RTerm.eval, hrt2] at hnz; intro h; dsimp only [j] at h; simp [h] at hnz
            have ht3T : t3.regs (uReg rTmp) = j := by rw [hagt3 (uReg rTmp) rTmp.isLt, hrt2]
            have ht3Q : t3.regs (uReg rQ) = q := by rw [hagt3 (uReg rQ) rQ.isLt, ht2Q]
            set k := (5 + j) % (6 * (q - 1))
            have hkV : k ≤ V := (Nat.mod_le _ _).trans (by omega)
            obtain ⟨t4, hbt4, hmt4, hit4, hot4, hrt4, hagt4, hext4⟩ :=
              rAssign_execV (dst := rTmp) (e := .mod (.add (.const 5) (.reg rTmp)) (.mul (.const 6) (.sub (.reg rQ) (.const 1)))) hbt3
                (by simp [RTerm.depth])
                (by simp only [RTerm.maxVal, RTerm.eval, ht3T, ht3Q, max_le_iff]; and_intros <;> omega)
            simp only [RTerm.eval, ht3T, ht3Q] at hrt4
            have ht4Q : t4.regs (uReg rQ) = q := by rw [hagt4 rQ hqT, ht3Q]
            have hdivV : k / (q - 1) ≤ V := (Nat.div_le_self _ _).trans hkV
            have hmodV : k / (q - 1) % 6 ≤ V := (Nat.mod_le _ _).trans hdivV
            obtain ⟨t5, hbt5, hmt5, hit5, hot5, hrt5, hagt5, hext5⟩ :=
              rAssign_execV (dst := rOut) (e := .mod (.div (.reg rTmp) (.sub (.reg rQ) (.const 1))) (.const 6)) hbt4
                (by simp [RTerm.depth])
                (by simp only [RTerm.maxVal, RTerm.eval, hrt4, ht4Q, max_le_iff]; and_intros <;> omega)
            simp only [RTerm.eval, hrt4, ht4Q] at hrt5
            have ht5T : t5.regs (uReg rTmp) = k := by rw [hagt5 rTmp hoT.symm, hrt4]
            have ht5Q : t5.regs (uReg rQ) = q := by rw [hagt5 rQ hqO, ht4Q]
            obtain ⟨u, hbu, hPu, hxu⟩ := hfin (.sub (.reg rQ) (.const 1)) k (q - 1) t5 hbt5
              (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hm1)))))
              (hit5.trans (hit4.trans (hit3.trans (hit2.trans (hit1.trans hi1)))))
              (hot5.trans (hot4.trans (hot3.trans (hot2.trans (hot1.trans ho1)))))
              (fun r h1 h2 => by
                rw [hagt5 r h1, hagt4 r h2, hagt3 (uReg r) r.isLt, hagt2 r h2, hagt1 (uReg r) r.isLt, hag1 r h2])
              ht5T hrt5 (by simp [RTerm.depth])
              (by simp only [RTerm.maxVal, RTerm.eval, ht5Q, max_le_iff]; and_intros <;> omega)
              (by simp [RTerm.eval, ht5Q])
              (by unfold centerRotNat centerLocalRotNat; change _ = if loc < _ then _ else _
                  simp only [hloc_ge, ↓reduceIte]; change _ = if j = 0 then _ else _; simp only [hjN0, ↓reduceIte]; rfl)
            exact ⟨u, hbu, hPu, (hext4.seq (hext5.seq hxu)).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
        exact ⟨u, hbu, hPu, (hext2.seq hxu).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
  exact ⟨sEnd, hbE, hmE, hiE, hoE, hroE, hothE, (hx1.seq hx2).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩

/-! ### Section 4: Stage A Verified `RAMProg 32` (`dwStageAFn_polyTimeComputable`) -/

private def stageAOkBool : List ℕ → Bool
  | nS :: nW :: _ :: _ :: rest =>
      decide (1 ≤ nS ∧ rest.length = 2 * nS + 3 * nW ∧
        ∀ j < nW, rest.getD (2 * nS + 3 * j) 0 < nS ∧
          rest.getD (2 * nS + 3 * j + 1) 0 < nS ∧
          0 < rest.getD (2 * nS + 3 * j + 2) 0)
  | _ => false

private lemma stageAOkBool_eq_true_iff (xs : List ℕ) :
    stageAOkBool xs = true ↔
      ∃ nS nW aZ bZ rest, xs = nS :: nW :: aZ :: bZ :: rest ∧
        1 ≤ nS ∧ rest.length = 2 * nS + 3 * nW ∧
        ∀ j < nW, rest.getD (2 * nS + 3 * j) 0 < nS ∧
          rest.getD (2 * nS + 3 * j + 1) 0 < nS ∧
          0 < rest.getD (2 * nS + 3 * j + 2) 0 := by
  rcases xs with _ | ⟨nS, _ | ⟨nW, _ | ⟨aZ, _ | ⟨bZ, rest⟩⟩⟩⟩ <;> simp [stageAOkBool]

private lemma dwStageARaw_eq_none_of_not_ok {params : DWCompileParams} {C_w D_w C_ab D_ab : ℕ}
    {xs : List ℕ} (h : stageAOkBool xs = false) :
    dwStageARaw params C_w D_w C_ab D_ab xs = none := by
  rcases xs with _ | ⟨nS, _ | ⟨nW, _ | ⟨aZ, _ | ⟨bZ, rest⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · unfold dwStageARaw; dsimp only
    by_cases h1 : 1 ≤ nS ∧ rest.length = 2 * nS + 3 * nW
    · simp only [h1, and_self, ↓reduceIte]
      have hnot : ¬ ∀ j < nW, rest.getD (2 * nS + 3 * j) 0 < nS ∧
          rest.getD (2 * nS + 3 * j + 1) 0 < nS ∧ 0 < rest.getD (2 * nS + 3 * j + 2) 0 := by
        intro hall
        have ht : stageAOkBool (nS :: nW :: aZ :: bZ :: rest) = true := by
          simp only [stageAOkBool, decide_eq_true_eq]; exact ⟨h1.1, h1.2, hall⟩
        rw [h] at ht; contradiction
      have hallF : (((List.range nW).map fun j =>
          (rest.getD (2 * nS + 3 * j) 0, rest.getD (2 * nS + 3 * j + 1) 0, rest.getD (2 * nS + 3 * j + 2) 0)).all
          fun e => decide (e.1 < nS ∧ e.2.1 < nS ∧ 0 < e.2.2)) = false := by
        rw [Bool.eq_false_iff]; intro ht
        apply hnot
        simp only [List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply, decide_eq_true_eq] at ht
        exact ht
      rw [hallF]; simp
    · simp [h1]

/-- Phase A1: Validate `nS ≥ 1`, `xs.length = 4 + 2*nS + 3*nW`, and all raw edge bounds. -/
private def rStageAValidate : RAMProg 32 :=
  rIfNz (.lt (.const 3) (.reg 1)) (rSeq [
    rAssign 3 (.load (.const 0)),
    rAssign 4 (.load (.const 1)),
    rAssign 19 (.reg 1),
    rIfNz (.mul (.lt (.const 0) (.reg 3))
        (.eq (.reg 1) (.add (.const 4) (.add (.mul (.const 2) (.reg 3)) (.mul (.const 3) (.reg 4))))))
      (rFor 7 8 (.reg 4) (rSeq [
        rAssign 9 (.add (.const 4) (.add (.mul (.const 2) (.reg 3)) (.mul (.const 3) (.reg 7)))),
        rAssign 10 (.load (.reg 9)),
        rAssign 11 (.load (.add (.reg 9) (.const 1))),
        rAssign 12 (.load (.add (.reg 9) (.const 2))),
        rAssertNz 2 (.lt (.reg 10) (.reg 3)),
        rAssertNz 2 (.lt (.reg 11) (.reg 3)),
        rAssertNz 2 (.lt (.const 0) (.reg 12))
      ]))
      (rAssign 2 (.const 0))
  ]) (rAssign 2 (.const 0))

private lemma assertNz_triple (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d] :
    (if (if c then 1 else 0) ≠ 0 then
      (if (if b then 1 else 0) ≠ 0 then
        (if (if a then 1 else 0) ≠ 0 then (if d then 1 else 0) else 0)
       else 0)
     else 0) = if d ∧ a ∧ b ∧ c then 1 else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> simp [ha, hb, hc, hd]

private lemma rStageAValidate_execV {L V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (hxs_len : xs.length ≤ L) (hxs_lt : ∀ x ∈ xs, x < 2 ^ (L / 2))
    (hV : 4 + 5 * 2 ^ (L / 2) + L + 10 ≤ V)
    (hr1 : s.regs (uReg 1) = xs.length) (hr2 : s.regs (uReg 2) = 1)
    (hmem : ∀ j (hj : j < xs.length), memRead s.mem j = xs[j]) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 1) = xs.length ∧
      (if stageAOkBool xs then
        s'.regs (uReg 2) = 1 ∧ s'.regs (uReg 3) = xs.getD 0 0 ∧
        s'.regs (uReg 4) = xs.getD 1 0 ∧ s'.regs (uReg 19) = xs.length
       else s'.regs (uReg 2) = 0) ∧
      ExecV rStageAValidate s s' (40 * L + 60) V M := by
  let P : RAMState 32 → Prop := fun st =>
    st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
    st.regs (uReg 1) = xs.length ∧
    (if stageAOkBool xs then
      st.regs (uReg 2) = 1 ∧ st.regs (uReg 3) = xs.getD 0 0 ∧
      st.regs (uReg 4) = xs.getD 1 0 ∧ st.regs (uReg 19) = xs.length
     else st.regs (uReg 2) = 0)
  have hcond1_mv : (RTerm.lt (.const 3) (.reg 1)).maxVal s.regs s.mem ≤ V := by
    simp only [RTerm.maxVal, RTerm.eval, hr1, max_le_iff]; refine ⟨⟨by omega, by omega⟩, ?_⟩; split_ifs <;> omega
  obtain ⟨s', hbd', ⟨hm', hi', ho', hr1', hok'⟩, hex'⟩ :=
    rIfNz_execV (K := 40 * L + 50) hs (by simp [RTerm.depth]) hcond1_mv (P := P)
      (fun hgt3 s1 hbd1 hm1 hi1 ho1 hag1 => by
        have hlen4 : 4 ≤ xs.length := by
          simp only [RTerm.eval, hr1] at hgt3; split_ifs at hgt3 with h <;> [omega; contradiction]
        rcases xs with _ | ⟨nS, _ | ⟨nW, _ | ⟨aZ, _ | ⟨bZ, rest⟩⟩⟩⟩
        · simp at hlen4
        · simp at hlen4
        · simp at hlen4
        · simp at hlen4
        have hs1_1 : s1.regs (uReg 1) = rest.length + 4 := by rw [hag1 (uReg 1) (by decide), hr1]; simp
        have hs1_2 : s1.regs (uReg 2) = 1 := by rw [hag1 (uReg 2) (by decide), hr2]
        have hnS_mem : memRead s1.mem 0 = nS := by rw [hm1]; simpa using hmem 0 (by simp)
        have hnW_mem : memRead s1.mem 1 = nW := by rw [hm1]; simpa using hmem 1 (by simp)
        have hnS_lt : nS < 2 ^ (L / 2) := hxs_lt nS (by simp)
        have hnW_lt : nW < 2 ^ (L / 2) := hxs_lt nW (by simp)
        obtain ⟨s2, hbd2, hm2, hi2, ho2, hr3_2, hag2, hex2⟩ :=
          rAssign_execV (dst := 3) (e := .load (.const 0)) hbd1 (by simp [RTerm.depth])
            (by simp [RTerm.maxVal, RTerm.eval, hnS_mem]; omega)
        rw [RTerm.eval, RTerm.eval, hnS_mem] at hr3_2
        have hs2_mem1 : memRead s2.mem 1 = nW := by rw [hm2, hnW_mem]
        obtain ⟨s3, hbd3, hm3, hi3, ho3, hr4_3, hag3, hex3⟩ :=
          rAssign_execV (dst := 4) (e := .load (.const 1)) hbd2 (by simp [RTerm.depth])
            (by simp [RTerm.maxVal, RTerm.eval, hs2_mem1]; omega)
        rw [RTerm.eval, RTerm.eval, hs2_mem1] at hr4_3
        obtain ⟨s4, hbd4, hm4, hi4, ho4, hr19_4, hag4, hex4⟩ :=
          rAssign_execV (dst := 19) (e := .reg 1) hbd3 (by simp [RTerm.depth])
            (by simp [RTerm.maxVal]; exact hbd3.1 _)
        have hs4_1 : s4.regs (uReg 1) = rest.length + 4 := by
          rw [hag4 1 (by decide), hag3 1 (by decide), hag2 1 (by decide), hs1_1]
        have hs4_2 : s4.regs (uReg 2) = 1 := by
          rw [hag4 2 (by decide), hag3 2 (by decide), hag2 2 (by decide), hs1_2]
        have hs4_3 : s4.regs (uReg 3) = nS := by rw [hag4 3 (by decide), hag3 3 (by decide), hr3_2]
        have hs4_4 : s4.regs (uReg 4) = nW := by rw [hag4 4 (by decide), hr4_3]
        have hs4_19 : s4.regs (uReg 19) = rest.length + 4 := by
          rw [hr19_4, RTerm.eval, hag3 1 (by decide), hag2 1 (by decide), hs1_1]
        have hmem4 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
        have hinp4 : s4.inp = s.inp := hi4.trans (hi3.trans (hi2.trans hi1))
        have hout4 : s4.out = s.out := ho4.trans (ho3.trans (ho2.trans ho1))
        let eCond := RTerm.mul (.lt (.const 0) (.reg 3))
          (.eq (.reg 1) (.add (.const 4) (.add (.mul (.const 2) (.reg 3)) (.mul (.const 3) (.reg 4)))))
        have hlen_le : rest.length + 4 ≤ L := by simp at hxs_len; omega
        have heCond_mv : eCond.maxVal s4.regs s4.mem ≤ V := by
          simp only [eCond, RTerm.maxVal, RTerm.eval, hs4_1, hs4_3, hs4_4, max_le_iff]
          refine ⟨⟨⟨⟨by omega, by omega⟩, by split_ifs <;> omega⟩,
            ⟨⟨by omega, ⟨⟨by omega, ⟨⟨⟨by omega, by omega⟩, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩⟩, by omega⟩, by omega⟩⟩,
              by split_ifs <;> omega⟩⟩, ?_⟩
          split_ifs <;> omega
        obtain ⟨s5, hbd5, hP5, hex5⟩ := rIfNz_execV (K := 40 * L + 20) hbd4 (by simp [eCond, RTerm.depth]) heCond_mv (P := P)
          (fun hcond_nz s5a hbd5a hm5a hi5a ho5a hag5a => by
            have h1nS_len : 1 ≤ nS ∧ rest.length = 2 * nS + 3 * nW := by
              simp only [eCond, RTerm.eval, hs4_1, hs4_3, hs4_4] at hcond_nz
              by_cases h1 : 0 < nS <;> by_cases h2 : rest.length + 4 = 4 + (2 * nS + 3 * nW) <;>
                simp_all; omega
            have hnW_L : nW ≤ L := by omega
            have hmem5a : s5a.mem = s.mem := hm5a.trans hmem4
            obtain ⟨sEnd, hbdEnd, ⟨hmE, hiE, hoE, hE1, hE3, hE4, hE19, _, _, hE2⟩, hexEnd⟩ :=
              rFor_execV (i := 7) (limReg := 8) (lim := .reg 4) (N := nW) (K := 35)
                (by decide) hbd5a (by omega) (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hbd5a.1 _)
                (by rw [RTerm.eval, hag5a (uReg 4) (by decide), hs4_4])
                (inv := fun k st =>
                  st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
                  st.regs (uReg 1) = rest.length + 4 ∧ st.regs (uReg 3) = nS ∧
                  st.regs (uReg 4) = nW ∧ st.regs (uReg 19) = rest.length + 4 ∧
                  st.regs (uReg 7) = k ∧ st.regs (uReg 8) = nW ∧
                  st.regs (uReg 2) =
                    (if ∀ j < k, rest.getD (2 * nS + 3 * j) 0 < nS ∧
                        rest.getD (2 * nS + 3 * j + 1) 0 < nS ∧
                        0 < rest.getD (2 * nS + 3 * j + 2) 0 then 1 else 0))
                (fun s0 _ hm0 hi0 ho0 h8 h7 hrest0 =>
                  ⟨hm0.trans hmem5a, hi0.trans (hi5a.trans hinp4), ho0.trans (ho5a.trans hout4),
                   by rw [hrest0 1 (by decide) (by decide), hag5a (uReg 1) (by decide), hs4_1],
                   by rw [hrest0 3 (by decide) (by decide), hag5a (uReg 3) (by decide), hs4_3],
                   by rw [hrest0 4 (by decide) (by decide), hag5a (uReg 4) (by decide), hs4_4],
                   by rw [hrest0 19 (by decide) (by decide), hag5a (uReg 19) (by decide), hs4_19],
                   h7, h8, by rw [hrest0 2 (by decide) (by decide), hag5a (uReg 2) (by decide), hs4_2]; simp⟩)
                (fun j st hj hbdst ⟨hmst, hist, host, hst1, hst3, hst4, hst19, hst7, hst8, hst2⟩ => by
                  refine ⟨hst7, hst8, ?_⟩
                  have hget_addr : ∀ d ≤ 2, memRead st.mem (4 + (2 * nS + 3 * j) + d) =
                      rest.getD (2 * nS + 3 * j + d) 0 := fun d hd => by
                    rw [hmst, hmem _ (by simp; omega)]
                    have hlt : 2 * nS + 3 * j + d < rest.length := by omega
                    rw [List.getD_eq_getElem _ _ hlt]
                    have heq : 4 + (2 * nS + 3 * j) + d = (2 * nS + 3 * j + d) + 4 := by omega
                    simp [heq]
                  obtain ⟨t1, hbt1, hmt1, hit1, hot1, hrt1, hagt1, hext1⟩ :=
                    rAssign_execV (dst := 9) (e := .add (.const 4) (.add (.mul (.const 2) (.reg 3)) (.mul (.const 3) (.reg 7))))
                      hbdst (by simp [RTerm.depth])
                      (by simp only [RTerm.maxVal, RTerm.eval, hst3, hst7, max_le_iff]; and_intros <;> omega)
                  simp only [RTerm.eval, hst3, hst7] at hrt1
                  have ht1_m0 : memRead t1.mem (t1.regs (uReg 9)) = rest.getD (2 * nS + 3 * j) 0 := by
                    rw [hmt1, hrt1]; simpa using hget_addr 0 (by omega)
                  obtain ⟨t2, hbt2, hmt2, hit2, hot2, hrt2, hagt2, hext2⟩ :=
                    rAssign_execV (dst := 10) (e := .load (.reg 9)) hbt1 (by simp [RTerm.depth])
                      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨hbt1.1 _, hbt1.memRead_le _⟩)
                  simp only [RTerm.eval, ht1_m0] at hrt2
                  have ht2_9 : t2.regs (uReg 9) = 4 + (2 * nS + 3 * j) := by rw [hagt2 9 (by decide), hrt1]
                  have ht2_m1 : memRead t2.mem (t2.regs (uReg 9) + 1) = rest.getD (2 * nS + 3 * j + 1) 0 := by
                    rw [hmt2, hmt1, ht2_9]; exact hget_addr 1 (by omega)
                  obtain ⟨t3, hbt3, hmt3, hit3, hot3, hrt3, hagt3, hext3⟩ :=
                    rAssign_execV (dst := 11) (e := .load (.add (.reg 9) (.const 1))) hbt2 (by simp [RTerm.depth])
                      (by simp only [RTerm.maxVal, RTerm.eval, ht2_9, max_le_iff]
                          exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hbt2.memRead_le _⟩)
                  simp only [RTerm.eval, ht2_m1] at hrt3
                  have ht3_9 : t3.regs (uReg 9) = 4 + (2 * nS + 3 * j) := by rw [hagt3 9 (by decide), ht2_9]
                  have ht3_m2 : memRead t3.mem (t3.regs (uReg 9) + 2) = rest.getD (2 * nS + 3 * j + 2) 0 := by
                    rw [hmt3, hmt2, hmt1, ht3_9]; exact hget_addr 2 (by omega)
                  obtain ⟨t4, hbt4, hmt4, hit4, hot4, hrt4, hagt4, hext4⟩ :=
                    rAssign_execV (dst := 12) (e := .load (.add (.reg 9) (.const 2))) hbt3 (by simp [RTerm.depth])
                      (by simp only [RTerm.maxVal, RTerm.eval, ht3_9, max_le_iff]
                          exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hbt3.memRead_le _⟩)
                  simp only [RTerm.eval, ht3_m2] at hrt4
                  have ht4_other : ∀ r : UReg, r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 →
                      t4.regs (uReg r) = st.regs (uReg r) := fun r h9 h10 h11 h12 => by
                    rw [hagt4 r h12, hagt3 r h11, hagt2 r h10, hagt1 r h9]
                  have ht4_10 : t4.regs (uReg 10) = rest.getD (2 * nS + 3 * j) 0 := by
                    rw [hagt4 10 (by decide), hagt3 10 (by decide), hrt2]
                  have ht4_11 : t4.regs (uReg 11) = rest.getD (2 * nS + 3 * j + 1) 0 := by
                    rw [hagt4 11 (by decide), hrt3]
                  obtain ⟨t5, hbt5, hmt5, hit5, hot5, hr2_5, hagt5, hext5⟩ :=
                    rAssertNz_execV (rOk := 2) (cond := .lt (.reg 10) (.reg 3)) hbt4 (by simp [RTerm.depth])
                      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hbt4.1 _, hbt4.1 _⟩, ?_⟩; split_ifs <;> omega)
                  obtain ⟨t6, hbt6, hmt6, hit6, hot6, hr2_6, hagt6, hext6⟩ :=
                    rAssertNz_execV (rOk := 2) (cond := .lt (.reg 11) (.reg 3)) hbt5 (by simp [RTerm.depth])
                      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hbt5.1 _, hbt5.1 _⟩, ?_⟩; split_ifs <;> omega)
                  obtain ⟨t7, hbt7, hmt7, hit7, hot7, hr2_7, hagt7, hext7⟩ :=
                    rAssertNz_execV (rOk := 2) (cond := .lt (.const 0) (.reg 12)) hbt6 (by simp [RTerm.depth])
                      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨by omega, hbt6.1 _⟩, ?_⟩; split_ifs <;> omega)
                  have ht7_other : ∀ r : UReg, r ≠ 2 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 →
                      t7.regs (uReg r) = st.regs (uReg r) := fun r h2 h9 h10 h11 h12 => by
                    rw [hagt7 r h2, hagt6 r h2, hagt5 r h2, ht4_other r h9 h10 h11 h12]
                  refine ⟨t7, hbt7,
                    by rw [ht7_other 7 (by decide) (by decide) (by decide) (by decide) (by decide), hst7],
                    by rw [ht7_other 8 (by decide) (by decide) (by decide) (by decide) (by decide), hst8],
                    (hext1.seq (hext2.seq (hext3.seq (hext4.seq (hext5.seq (hext6.seq hext7)))))).mono
                      (by simp [RTerm.steps]) le_rfl le_rfl,
                    fun stNext hmN hiN hoN hr7N hagN => ?_⟩
                  refine ⟨hmN.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hmst))))))),
                    hiN.trans (hit7.trans (hit6.trans (hit5.trans (hit4.trans (hit3.trans (hit2.trans (hit1.trans hist))))))),
                    hoN.trans (hot7.trans (hot6.trans (hot5.trans (hot4.trans (hot3.trans (hot2.trans (hot1.trans host))))))),
                    by rw [hagN 1 (by decide), ht7_other 1 (by decide) (by decide) (by decide) (by decide) (by decide), hst1],
                    by rw [hagN 3 (by decide), ht7_other 3 (by decide) (by decide) (by decide) (by decide) (by decide), hst3],
                    by rw [hagN 4 (by decide), ht7_other 4 (by decide) (by decide) (by decide) (by decide) (by decide), hst4],
                    by rw [hagN 19 (by decide), ht7_other 19 (by decide) (by decide) (by decide) (by decide) (by decide), hst19],
                    hr7N,
                    by rw [hagN 8 (by decide), ht7_other 8 (by decide) (by decide) (by decide) (by decide) (by decide), hst8],
                    ?_⟩
                  rw [hagN 2 (by decide), hr2_7, hr2_6, hr2_5]
                  simp only [RTerm.eval, hagt6 12 (by decide), hagt5 12 (by decide), hrt4,
                    hagt5 11 (by decide), hagt5 3 (by decide), ht4_11, ht4_10,
                    ht4_other 3 (by decide) (by decide) (by decide) (by decide), hst3,
                    ht4_other 2 (by decide) (by decide) (by decide) (by decide), hst2]
                  have hiff : (∀ j' < j + 1, rest.getD (2 * nS + 3 * j') 0 < nS ∧
                        rest.getD (2 * nS + 3 * j' + 1) 0 < nS ∧ 0 < rest.getD (2 * nS + 3 * j' + 2) 0) ↔
                      ((∀ j' < j, rest.getD (2 * nS + 3 * j') 0 < nS ∧
                        rest.getD (2 * nS + 3 * j' + 1) 0 < nS ∧ 0 < rest.getD (2 * nS + 3 * j' + 2) 0) ∧
                       rest.getD (2 * nS + 3 * j) 0 < nS ∧ rest.getD (2 * nS + 3 * j + 1) 0 < nS ∧
                       0 < rest.getD (2 * nS + 3 * j + 2) 0) := by
                    constructor
                    · intro h; exact ⟨fun j' hj' => h j' (by omega), h j (by omega)⟩
                    · rintro ⟨h1, h2⟩ j' hj'
                      by_cases hlt' : j' < j
                      · exact h1 j' hlt'
                      · have : j' = j := by omega
                        subst this; exact h2
                  rw [if_congr hiff rfl rfl]
                  exact assertNz_triple _ _ _ _)
            refine ⟨sEnd, hbdEnd, ⟨hmE, hiE, hoE, by simpa using hE1, ?_⟩,
              hexEnd.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩
            have hok_iff : stageAOkBool (nS :: nW :: aZ :: bZ :: rest) = true ↔
                ∀ j < nW, rest.getD (2 * nS + 3 * j) 0 < nS ∧
                  rest.getD (2 * nS + 3 * j + 1) 0 < nS ∧ 0 < rest.getD (2 * nS + 3 * j + 2) 0 := by
              simp only [stageAOkBool, decide_eq_true_eq, h1nS_len.1, h1nS_len.2, true_and]
            by_cases hok : stageAOkBool (nS :: nW :: aZ :: bZ :: rest) = true
            · have hall := hok_iff.mp hok
              simp only [hok, ↓reduceIte]
              refine ⟨by rw [hE2, ite_eq_left hall], hE3, hE4, by simpa using hE19⟩
            · have hnall : ¬ ∀ j < nW, rest.getD (2 * nS + 3 * j) 0 < nS ∧
                  rest.getD (2 * nS + 3 * j + 1) 0 < nS ∧ 0 < rest.getD (2 * nS + 3 * j + 2) 0 := mt hok_iff.mpr hok
              have hfalse : stageAOkBool (nS :: nW :: aZ :: bZ :: rest) = false := Bool.eq_false_iff.mpr hok
              simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
              rw [hE2, ite_eq_right hnall])
          (fun hcond_z s5a hbd5a hm5a hi5a ho5a hag5a => by
            have hnot12 : ¬ (1 ≤ nS ∧ rest.length = 2 * nS + 3 * nW) := by
              intro h; simp only [eCond, RTerm.eval, hs4_1, hs4_3, hs4_4] at hcond_z
              have h1 : 0 < nS := by omega
              have h2 : rest.length + 4 = 4 + (2 * nS + 3 * nW) := by omega
              simp [h1, h2] at hcond_z
            have hnot : stageAOkBool (nS :: nW :: aZ :: bZ :: rest) = false := by
              rw [Bool.eq_false_iff]; intro ht; simp only [stageAOkBool, decide_eq_true_eq] at ht
              exact hnot12 ⟨ht.1, ht.2.1⟩
            obtain ⟨sEnd, hbdEnd, hmE, hiE, hoE, hr2E, hagE, hexE⟩ :=
              rAssign_execV (dst := 2) (e := .const 0) hbd5a (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
            refine ⟨sEnd, hbdEnd, ⟨hmE.trans (hm5a.trans hmem4), hiE.trans (hi5a.trans hinp4),
              hoE.trans (ho5a.trans hout4), ?_, ?_⟩, hexE.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
            · rw [hagE 1 (by decide), hag5a (uReg 1) (by decide), hs4_1]; simp
            · simp [hnot, hr2E, RTerm.eval])
        exact ⟨s5, hbd5, hP5, (hex2.seq (hex3.seq (hex4.seq hex5))).mono (by simp [eCond, RTerm.steps]; omega) le_rfl le_rfl⟩)
      (fun hle3 s1 hbd1 hm1 hi1 ho1 hag1 => by
        have hlen_lt : xs.length < 4 := by
          simp only [RTerm.eval, hr1] at hle3; split_ifs at hle3 with h; omega
        have hnot : stageAOkBool xs = false := by
          rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> try rfl
          simp at hlen_lt; omega
        obtain ⟨sEnd, hbdEnd, hmE, hiE, hoE, hr2E, hagE, hexE⟩ :=
          rAssign_execV (dst := 2) (e := .const 0) hbd1 (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
        refine ⟨sEnd, hbdEnd, ⟨hmE.trans hm1, hiE.trans hi1, hoE.trans ho1,
          by rw [hagE 1 (by decide), hag1 (uReg 1) (by decide), hr1],
          by simp [hnot, hr2E, RTerm.eval]⟩, hexE.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
  exact ⟨s', hbd', hm', hi', ho', hr1', hok', hex'.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

/-! #### Phase A2: 1D Coordinate Compression writing plain `sec8Compress1DVal` (`rStageACompress1D`) -/

private def dwCompress1DPrefix (zs : List ℤ) (x : ℤ) (j : ℕ) : ℕ :=
  ((List.range j).filter fun j' =>
    let a := zs.getD j' 0
    decide (a < x) && decide (∀ k < j', zs.getD k 0 ≠ a)).foldl
    (fun acc j' =>
      let a := zs.getD j' 0
      acc + if decide (a + 1 ∈ zs) then 1 else 2) 0

private lemma dwCompress1DPrefix_zero (zs : List ℤ) (x : ℤ) : dwCompress1DPrefix zs x 0 = 0 := rfl

private lemma dwCompress1DPrefix_length (zs : List ℤ) (x : ℤ) :
    dwCompress1DPrefix zs x zs.length = sec8Compress1DVal zs x := rfl

private lemma dwCompress1DPrefix_succ (zs : List ℤ) (x : ℤ) (j : ℕ) :
    dwCompress1DPrefix zs x (j + 1) =
      dwCompress1DPrefix zs x j +
        if zs.getD j 0 < x ∧ ∀ k < j, zs.getD k 0 ≠ zs.getD j 0 then
          if zs.getD j 0 + 1 ∈ zs then 1 else 2
        else 0 := by
  unfold dwCompress1DPrefix
  rw [List.range_succ, List.filter_append, List.foldl_append]
  simp only [List.filter_cons, List.filter_nil, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> simp_all

private lemma dwCompress1DPrefix_le (zs : List ℤ) (x : ℤ) : ∀ j, dwCompress1DPrefix zs x j ≤ 2 * j
  | 0 => by simp [dwCompress1DPrefix_zero]
  | j + 1 => by
    rw [dwCompress1DPrefix_succ]; have ih := dwCompress1DPrefix_le zs x j; split_ifs <;> omega

private def rStageAFirstOcc (off : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign 14 (.const 1),
    rFor 15 16 (.reg 11) (rSeq [
      rAssign 17 (.load (.add (.const (4 + off)) (.mul (.const 2) (.reg 15)))),
      rAssign 17 (rZNorm (.reg 17)),
      rAssertZero 14 (.eq (.reg 17) (.reg 13))
    ])
  ]

private def rStageAHasSucc (off : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign 14 (.const 0),
    rFor 15 16 (.reg 3) (rSeq [
      rAssign 20 (.load (.add (.const (4 + off)) (.mul (.const 2) (.reg 15)))),
      rAssign 20 (rZNorm (.reg 20)),
      rIfNz (.eq (.reg 20) (.reg 17)) (rAssign 14 (.const 1)) .skip
    ])
  ]

private def rStageAMidStep (off : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign 13 (.load (.add (.const (4 + off)) (.mul (.const 2) (.reg 11)))),
    rAssign 13 (rZNorm (.reg 13)),
    rZLtNorm 13 9 14,
    rIfNz (.reg 14) (rSeq [
      rStageAFirstOcc off,
      rIfNz (.reg 14) (rSeq [
        rZAddOneNorm 13 17,
        rStageAHasSucc off,
        rIfNz (.reg 14)
          (rAssign 10 (.add (.reg 10) (.const 1)))
          (rAssign 10 (.add (.reg 10) (.const 2)))
      ]) .skip
    ]) .skip
  ]

/-- Sorting-free 1D compression storing plain `sec8Compress1DVal` into `mem[outBase + 11 + off + 2 * i]`. -/
private def rStageACompress1D (off : ℕ) : RAMProg 32 :=
  rFor 7 8 (.reg 3) (rSeq [
    rAssign 9 (.load (.add (.const (4 + off)) (.mul (.const 2) (.reg 7)))),
    rAssign 9 (rZNorm (.reg 9)),
    rAssign 10 (.const 0),
    rFor 11 12 (.reg 3) (rStageAMidStep off),
    rStore (.add (.reg 19) (.add (.const (11 + off)) (.mul (.const 2) (.reg 7)))) (.reg 10)
  ])

private lemma rStageAFirstOcc_execV {off nS j target : ℕ} {arr : ℕ → ℕ} {s : RAMState 32} {V M : ℕ}
    (hs : ValBounded s V M) (h4V : 4 + off + 2 * nS + 4 ≤ V) (hj : j ≤ nS)
    (hr11 : s.regs (uReg 11) = j) (hr13 : s.regs (uReg 13) = target)
    (harr : ∀ k < nS, memRead s.mem (4 + off + 2 * k) = arr k) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 14) = (if ∀ k < j, zNormNat (arr k) ≠ target then 1 else 0) ∧
      (∀ r : UReg, r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (rStageAFirstOcc off) s s' (25 * j + 10) V M := by
  obtain ⟨s1, hbd1, hm1, hi1, ho1, hr14_1, hag1, hex1⟩ :=
    rAssign_execV (dst := 14) (e := .const 1) hs (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
  rw [RTerm.eval] at hr14_1
  obtain ⟨sEnd, hbdEnd, ⟨hmE, hiE, hoE, _, _, hr14E, hO⟩, hexFor⟩ :=
    rFor_execV (i := 15) (limReg := 16) (lim := .reg 11) (N := j) (K := 20)
      (by decide) hbd1 (by omega) (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hbd1.1 _)
      (by rw [RTerm.eval, hag1 11 (by decide), hr11])
      (inv := fun k st =>
        st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
        st.regs (uReg 15) = k ∧ st.regs (uReg 16) = j ∧
        st.regs (uReg 14) = (if ∀ k' < k, zNormNat (arr k') ≠ target then 1 else 0) ∧
        (∀ r : UReg, r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 → st.regs (uReg r) = s.regs (uReg r)))
      (fun s0 _ hm0 hi0 ho0 h16 h15 hrest0 =>
        ⟨hm0.trans hm1, hi0.trans hi1, ho0.trans ho1, h15, h16,
         by rw [hrest0 14 (by decide) (by decide), hr14_1]; simp,
         fun r h14 h15' h16' _ => by rw [hrest0 r h15' h16', hag1 r h14]⟩)
      (fun k st hk hbdst ⟨hmst, hist, host, hst15, hst16, hst14, hstO⟩ => by
        refine ⟨hst15, hst16, ?_⟩
        have hst13 : st.regs (uReg 13) = target := by
          rw [hstO 13 (by decide) (by decide) (by decide) (by decide), hr13]
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hrt1, hagt1, hext1⟩ :=
          rAssign_execV (dst := 17) (e := .load (.add (.const (4 + off)) (.mul (.const 2) (.reg 15))))
            hbdst (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst15, max_le_iff]
                exact ⟨⟨⟨by omega, ⟨⟨by omega, by omega⟩, by omega⟩⟩, by omega⟩, hbdst.memRead_le _⟩)
        have hrt1' : t1.regs (uReg 17) = arr k := by
          rw [hrt1]; simp only [RTerm.eval, hst15, hmst]; exact harr k (by omega)
        obtain ⟨t2, hbt2, hmt2, hit2, hot2, hrt2, hagt2, hext2⟩ :=
          rAssign_execV (dst := 17) (e := rZNorm (.reg 17)) hbt1
            (by rw [rZNorm_reg_depth]; omega) (rZNorm_reg_maxVal (by omega) (hbt1.1 _))
        have hrt2' : t2.regs (uReg 17) = zNormNat (arr k) := by rw [hrt2, rZNorm_eval, RTerm.eval, hrt1']
        have ht2_13 : t2.regs (uReg 13) = target := by rw [hagt2 13 (by decide), hagt1 13 (by decide), hst13]
        have ht2_14 : t2.regs (uReg 14) = st.regs (uReg 14) := by rw [hagt2 14 (by decide), hagt1 14 (by decide)]
        obtain ⟨t3, hbt3, hmt3, hit3, hot3, hrt3_14, hagt3, hext3⟩ :=
          rAssertZero_execV (rOk := 14) (cond := .eq (.reg 17) (.reg 13)) hbt2 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hbt2.1 _, hbt2.1 _⟩, ?_⟩; split_ifs <;> omega)
        have ht3_O : ∀ r : UReg, r ≠ 14 → r ≠ 17 → t3.regs (uReg r) = st.regs (uReg r) := fun r h14 h17 => by
          rw [hagt3 r h14, hagt2 r h17, hagt1 r h17]
        refine ⟨t3, hbt3, by rw [ht3_O 15 (by decide) (by decide), hst15],
          by rw [ht3_O 16 (by decide) (by decide), hst16],
          (hext1.seq (hext2.seq hext3)).mono (by simp [rZNorm_reg_steps, RTerm.steps]) le_rfl le_rfl,
          fun stNext hmN hiN hoN hr15N hagN => ?_⟩
        refine ⟨hmN.trans (hmt3.trans (hmt2.trans (hmt1.trans hmst))),
          hiN.trans (hit3.trans (hit2.trans (hit1.trans hist))),
          hoN.trans (hot3.trans (hot2.trans (hot1.trans host))),
          hr15N, by rw [hagN 16 (by decide), ht3_O 16 (by decide) (by decide), hst16], ?_,
          fun r h14 h15' h16' h17 => by rw [hagN r h15', ht3_O r h14 h17, hstO r h14 h15' h16' h17]⟩
        rw [hagN 14 (by decide), hrt3_14, ht2_14, hst14]
        simp only [RTerm.eval, hrt2', ht2_13]
        have hiff : (∀ k' < k + 1, zNormNat (arr k') ≠ target) ↔
            ((∀ k' < k, zNormNat (arr k') ≠ target) ∧ zNormNat (arr k) ≠ target) := by
          constructor
          · intro h; exact ⟨fun k' hk' => h k' (by omega), h k (by omega)⟩
          · rintro ⟨h1, h2⟩ k' hk'
            by_cases hlt : k' < k
            · exact h1 k' hlt
            · have : k' = k := by omega
              subst this; exact h2
        rw [if_congr hiff rfl rfl]
        by_cases h1 : ∀ k' < k, zNormNat (arr k') ≠ target <;>
        by_cases h2 : zNormNat (arr k) = target <;> simp [h1, h2])
  exact ⟨sEnd, hbdEnd, hmE, hiE, hoE, hr14E, hO, (hex1.seq hexFor).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

private lemma rStageAHasSucc_execV {off nS target : ℕ} {arr : ℕ → ℕ} {s : RAMState 32} {V M : ℕ}
    (hs : ValBounded s V M) (h4V : 4 + off + 2 * nS + 4 ≤ V)
    (hr3 : s.regs (uReg 3) = nS) (hr17 : s.regs (uReg 17) = target)
    (harr : ∀ k < nS, memRead s.mem (4 + off + 2 * k) = arr k) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 14) = (if ∃ k < nS, zNormNat (arr k) = target then 1 else 0) ∧
      (∀ r : UReg, r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 20 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (rStageAHasSucc off) s s' (25 * nS + 10) V M := by
  obtain ⟨s1, hbd1, hm1, hi1, ho1, hr14_1, hag1, hex1⟩ :=
    rAssign_execV (dst := 14) (e := .const 0) hs (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
  rw [RTerm.eval] at hr14_1
  obtain ⟨sEnd, hbdEnd, ⟨hmE, hiE, hoE, _, _, hr14E, hO⟩, hexFor⟩ :=
    rFor_execV (i := 15) (limReg := 16) (lim := .reg 3) (N := nS) (K := 20)
      (by decide) hbd1 (by omega) (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hbd1.1 _)
      (by rw [RTerm.eval, hag1 3 (by decide), hr3])
      (inv := fun k st =>
        st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
        st.regs (uReg 15) = k ∧ st.regs (uReg 16) = nS ∧
        st.regs (uReg 14) = (if ∃ k' < k, zNormNat (arr k') = target then 1 else 0) ∧
        (∀ r : UReg, r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 20 → st.regs (uReg r) = s.regs (uReg r)))
      (fun s0 _ hm0 hi0 ho0 h16 h15 hrest0 =>
        ⟨hm0.trans hm1, hi0.trans hi1, ho0.trans ho1, h15, h16,
         by rw [hrest0 14 (by decide) (by decide), hr14_1]; simp,
         fun r h14 h15' h16' _ => by rw [hrest0 r h15' h16', hag1 r h14]⟩)
      (fun k st hk hbdst ⟨hmst, hist, host, hst15, hst16, hst14, hstO⟩ => by
        refine ⟨hst15, hst16, ?_⟩
        have hst17 : st.regs (uReg 17) = target := by
          rw [hstO 17 (by decide) (by decide) (by decide) (by decide), hr17]
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hrt1, hagt1, hext1⟩ :=
          rAssign_execV (dst := 20) (e := .load (.add (.const (4 + off)) (.mul (.const 2) (.reg 15))))
            hbdst (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst15, max_le_iff]
                exact ⟨⟨⟨by omega, ⟨⟨by omega, by omega⟩, by omega⟩⟩, by omega⟩, hbdst.memRead_le _⟩)
        have hrt1' : t1.regs (uReg 20) = arr k := by
          rw [hrt1]; simp only [RTerm.eval, hst15, hmst]; exact harr k hk
        obtain ⟨t2, hbt2, hmt2, hit2, hot2, hrt2, hagt2, hext2⟩ :=
          rAssign_execV (dst := 20) (e := rZNorm (.reg 20)) hbt1
            (by rw [rZNorm_reg_depth]; omega) (rZNorm_reg_maxVal (by omega) (hbt1.1 _))
        have hrt2' : t2.regs (uReg 20) = zNormNat (arr k) := by rw [hrt2, rZNorm_eval, RTerm.eval, hrt1']
        have ht2_17 : t2.regs (uReg 17) = target := by rw [hagt2 17 (by decide), hagt1 17 (by decide), hst17]
        have ht2_14 : t2.regs (uReg 14) = st.regs (uReg 14) := by rw [hagt2 14 (by decide), hagt1 14 (by decide)]
        obtain ⟨t3, hbt3, ⟨hmt3, hit3, hot3, hrt3_14, hagt3⟩, hext3⟩ :=
          rIfNz_execV (cond := .eq (.reg 20) (.reg 17)) (K := 1) hbt2 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hbt2.1 _, hbt2.1 _⟩, ?_⟩; split_ifs <;> omega)
            (P := fun tb => tb.mem = t2.mem ∧ tb.inp = t2.inp ∧ tb.out = t2.out ∧
              tb.regs (uReg 14) = (if zNormNat (arr k) = target then 1 else t2.regs (uReg 14)) ∧
              (∀ r : UReg, r ≠ 14 → tb.regs (uReg r) = t2.regs (uReg r)))
            (fun hnz ta hbta hma hia hoa haga => by
              have heq : zNormNat (arr k) = target := by
                simp only [RTerm.eval, hrt2', ht2_17] at hnz; split_ifs at hnz with h <;> [exact h; contradiction]
              obtain ⟨tb, hbtb, hmb, hib, hob, hrb, hagb, hexb⟩ :=
                rAssign_execV (dst := 14) (e := .const 1) hbta (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
              exact ⟨tb, hbtb, ⟨hmb.trans hma, hib.trans hia, hob.trans hoa,
                by simp [heq, hrb, RTerm.eval], fun r hr => by rw [hagb r hr, haga (uReg r) r.isLt]⟩, hexb⟩)
            (fun hz ta hbta hma hia hoa haga => by
              have hne : zNormNat (arr k) ≠ target := by
                simp only [RTerm.eval, hrt2', ht2_17] at hz; intro h; simp [h] at hz
              exact ⟨ta, hbta, ⟨hma, hia, hoa, by simp [hne, haga (uReg 14) (by decide)],
                fun r _ => haga (uReg r) r.isLt⟩, ExecV.skip hbta⟩)
        have ht3_O : ∀ r : UReg, r ≠ 14 → r ≠ 20 → t3.regs (uReg r) = st.regs (uReg r) := fun r h14 h20 => by
          rw [hagt3 r h14, hagt2 r h20, hagt1 r h20]
        refine ⟨t3, hbt3, by rw [ht3_O 15 (by decide) (by decide), hst15],
          by rw [ht3_O 16 (by decide) (by decide), hst16],
          (hext1.seq (hext2.seq hext3)).mono (by simp [rZNorm_reg_steps, RTerm.steps]) le_rfl le_rfl,
          fun stNext hmN hiN hoN hr15N hagN => ?_⟩
        refine ⟨hmN.trans (hmt3.trans (hmt2.trans (hmt1.trans hmst))),
          hiN.trans (hit3.trans (hit2.trans (hit1.trans hist))),
          hoN.trans (hot3.trans (hot2.trans (hot1.trans host))),
          hr15N, by rw [hagN 16 (by decide), ht3_O 16 (by decide) (by decide), hst16], ?_,
          fun r h14 h15' h16' h20 => by rw [hagN r h15', ht3_O r h14 h20, hstO r h14 h15' h16' h20]⟩
        rw [hagN 14 (by decide), hrt3_14, ht2_14, hst14]
        have hiff : (∃ k' < k + 1, zNormNat (arr k') = target) ↔
            ((∃ k' < k, zNormNat (arr k') = target) ∨ zNormNat (arr k) = target) := by
          constructor
          · rintro ⟨k', hk', heq⟩
            by_cases hlt : k' < k
            · exact Or.inl ⟨k', hlt, heq⟩
            · have : k' = k := by omega
              subst this; exact Or.inr heq
          · rintro (⟨k', hk', heq⟩ | heq)
            · exact ⟨k', by omega, heq⟩
            · exact ⟨k, by omega, heq⟩
        rw [if_congr hiff rfl rfl]
        by_cases h1 : ∃ k' < k, zNormNat (arr k') = target <;>
        by_cases h2 : zNormNat (arr k) = target <;> simp [h1, h2])
  exact ⟨sEnd, hbdEnd, hmE, hiE, hoE, hr14E, hO, (hex1.seq hexFor).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

private lemma rStageAMidStep_execV {off nS i j V M : ℕ} {arr : ℕ → ℕ} {u : RAMState 32}
    (hbdu : ValBounded u V M) (hi : i < nS) (hj : j < nS)
    (hV1 : 4 + off + 2 * nS + 10 ≤ V) (hV2 : arr j + 2 ≤ V) (_hV3 : 2 * nS + 4 ≤ V)
    (hu3 : u.regs (uReg 3) = nS) (hu9 : u.regs (uReg 9) = zNormNat (arr i))
    (hu10 : u.regs (uReg 10) = dwCompress1DPrefix ((List.range nS).map fun k => zDec (arr k)) (zDec (arr i)) j)
    (hu11 : u.regs (uReg 11) = j)
    (harr : ∀ k < nS, memRead u.mem (4 + off + 2 * k) = arr k) :
    let zs : List ℤ := (List.range nS).map fun k => zDec (arr k)
    ∃ u' : RAMState 32, ValBounded u' V M ∧
      u'.mem = u.mem ∧ u'.inp = u.inp ∧ u'.out = u.out ∧
      u'.regs (uReg 10) = dwCompress1DPrefix zs (zDec (arr i)) (j + 1) ∧
      (∀ r : UReg, r ≠ 10 → r ≠ 13 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 → r ≠ 20 →
        u'.regs (uReg r) = u.regs (uReg r)) ∧
      ExecV (rStageAMidStep off) u u' (60 * nS + 100) V M := by
  intro zs
  change u.regs (uReg 10) = dwCompress1DPrefix zs (zDec (arr i)) j at hu10
  have hzs_len : zs.length = nS := by simp [zs]
  have hzs_getD : ∀ k < nS, zs.getD k 0 = zDec (arr k) := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by rw [hzs_len]; exact hk)]; simp [zs]
  have hmem_succ_iff : ∀ a : ℕ, zDec a + 1 ∈ zs ↔ ∃ k < nS, zNormNat (arr k) = zAddOneNat a := fun a => by
    simp only [zs, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, hk, heq⟩; refine ⟨k, hk, ?_⟩
      rw [← zNormNat_zAddOneNat a, ← zDec_eq_iff_zNormNat, zDec_zAddOneNat]; exact heq
    · rintro ⟨k, hk, heq⟩; refine ⟨k, hk, ?_⟩
      rw [← zDec_zAddOneNat a, zDec_eq_iff_zNormNat, zNormNat_zAddOneNat]; exact heq
  obtain ⟨u1, hbu1, hmu1, hiu1, hou1, hru1, hagu1, hexu1⟩ :=
    rAssign_execV (dst := 13) (e := .load (.add (.const (4 + off)) (.mul (.const 2) (.reg 11))))
      hbdu (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hu11, max_le_iff]
          exact ⟨⟨⟨by omega, ⟨⟨by omega, by omega⟩, by omega⟩⟩, by omega⟩, hbdu.memRead_le _⟩)
  have hru1' : u1.regs (uReg 13) = arr j := by rw [hru1]; simp only [RTerm.eval, hu11]; exact harr j hj
  obtain ⟨u2, hbu2, hmu2, hiu2, hou2, hru2, hagu2, hexu2⟩ :=
    rAssign_execV (dst := 13) (e := rZNorm (.reg 13)) hbu1
      (by rw [rZNorm_reg_depth]; omega) (rZNorm_reg_maxVal (by omega) (hbu1.1 _))
  have hru2' : u2.regs (uReg 13) = zNormNat (arr j) := by rw [hru2, rZNorm_eval, RTerm.eval, hru1']
  have hu2_9 : u2.regs (uReg 9) = zNormNat (arr i) := by rw [hagu2 9 (by decide), hagu1 9 (by decide), hu9]
  obtain ⟨u3, hbu3, hmu3, hiu3, hou3, hru3, hagu3, hexu3⟩ :=
    rZLtNorm_execV (rA0 := 13) (rB0 := 9) (rOut := 14) (a := arr j) (b := arr i) hbu2 (by omega) hru2' hu2_9
  have hu3_mem : u3.mem = u.mem := hmu3.trans (hmu2.trans hmu1)
  have hu3_inp : u3.inp = u.inp := hiu3.trans (hiu2.trans hiu1)
  have hu3_out : u3.out = u.out := hou3.trans (hou2.trans hou1)
  have hu3_other : ∀ r : UReg, r ≠ 13 → r ≠ 14 → u3.regs (uReg r) = u.regs (uReg r) := fun r h13 h14 => by
    rw [hagu3 r h14, hagu2 r h13, hagu1 r h13]
  have hu3_13 : u3.regs (uReg 13) = zNormNat (arr j) := by rw [hagu3 13 (by decide), hru2']
  let Q : RAMState 32 → Prop := fun v =>
    v.mem = u.mem ∧ v.inp = u.inp ∧ v.out = u.out ∧
    v.regs (uReg 10) = dwCompress1DPrefix zs (zDec (arr i)) (j + 1) ∧
    (∀ r : UReg, r ≠ 10 → r ≠ 13 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 → r ≠ 20 →
      v.regs (uReg r) = u.regs (uReg r))
  obtain ⟨u4, hbu4, ⟨hmu4, hiu4, hou4, hu4_10, hu4_O⟩, hexu4⟩ :=
    rIfNz_execV (cond := .reg 14) (K := 55 * nS + 55) hbu3 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hbu3.1 _) (P := Q)
      (fun hlt_nz v1 hbv1 hmv1 hiv1 hov1 hagv1 => by
        have hlt : zDec (arr j) < zDec (arr i) := by
          rw [← zLtNat_iff]; simp only [RTerm.eval, hru3] at hlt_nz
          cases h : zLtNat (arr j) (arr i)
          · simp [h] at hlt_nz
          · rfl
        have hv1_mem : v1.mem = u.mem := hmv1.trans hu3_mem
        have hv1_11 : v1.regs (uReg 11) = j := by
          rw [hagv1 (uReg 11) (by decide), hu3_other 11 (by decide) (by decide), hu11]
        have hv1_13 : v1.regs (uReg 13) = zNormNat (arr j) := by rw [hagv1 (uReg 13) (by decide), hu3_13]
        obtain ⟨v2, hbv2, hmv2, hiv2, hov2, hrv2, hagv2, hexv2⟩ :=
          rStageAFirstOcc_execV (off := off) (arr := arr) hbv1 (by omega) (by omega : j ≤ nS) hv1_11 hv1_13
            (fun k hk => by rw [hv1_mem]; exact harr k hk)
        have hv2_mem : v2.mem = u.mem := hmv2.trans hv1_mem
        have hv2_other : ∀ r : UReg, r ≠ 13 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 →
            v2.regs (uReg r) = u.regs (uReg r) := fun r h13 h14 h15 h16 h17 => by
          rw [hagv2 r h14 h15 h16 h17, hagv1 (uReg r) r.isLt, hu3_other r h13 h14]
        have hv2_13 : v2.regs (uReg 13) = zNormNat (arr j) := by
          rw [hagv2 13 (by decide) (by decide) (by decide) (by decide), hv1_13]
        obtain ⟨v3, hbv3, hQv3, hexv3⟩ :=
          rIfNz_execV (cond := .reg 14) (K := 25 * nS + 40) hbv2 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hbv2.1 _) (P := Q)
            (fun hfo_nz w1 hbw1 hmw1 hiw1 how1 hagw1 => by
              have hfo : ∀ k < j, zs.getD k 0 ≠ zDec (arr j) := by
                simp only [RTerm.eval, hrv2] at hfo_nz; intro k hk
                rw [hzs_getD k (by omega)]; intro heq; rw [zDec_eq_iff_zNormNat] at heq
                split_ifs at hfo_nz with h <;> [exact h k hk heq; contradiction]
              have hw1_13 : w1.regs (uReg 13) = zNormNat (arr j) := by rw [hagw1 (uReg 13) (by decide), hv2_13]
              obtain ⟨w2, hbw2, hmw2, hiw2, how2, hrw2, hagw2, hexw2⟩ :=
                rZAddOneNorm_execV (rA0 := 13) (rOut := 17) (a := arr j) hbw1 (by omega) hw1_13
                  ((Nat.add_le_add_right (zNormNat_le _) 2).trans hV2)
              have hw2_mem : w2.mem = u.mem := hmw2.trans (hmw1.trans hv2_mem)
              have hw2_3 : w2.regs (uReg 3) = nS := by
                rw [hagw2 3 (by decide), hagw1 (uReg 3) (by decide),
                  hv2_other 3 (by decide) (by decide) (by decide) (by decide) (by decide), hu3]
              obtain ⟨w3, hbw3, hmw3, hiw3, how3, hrw3, hagw3, hexw3⟩ :=
                rStageAHasSucc_execV (off := off) (arr := arr) hbw2 (by omega) hw2_3 hrw2
                  (fun k hk => by rw [hw2_mem]; exact harr k hk)
              have hw3_10 : w3.regs (uReg 10) = dwCompress1DPrefix zs (zDec (arr i)) j := by
                rw [hagw3 10 (by decide) (by decide) (by decide) (by decide), hagw2 10 (by decide),
                  hagw1 (uReg 10) (by decide),
                  hv2_other 10 (by decide) (by decide) (by decide) (by decide) (by decide), hu10]
              have hacc_le : dwCompress1DPrefix zs (zDec (arr i)) j + 2 ≤ V := by
                have := dwCompress1DPrefix_le zs (zDec (arr i)) j; omega
              have hw3_O : ∀ r : UReg, r ≠ 10 → r ≠ 13 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 → r ≠ 20 →
                  w3.regs (uReg r) = u.regs (uReg r) := fun r _ h13 h14 h15 h16 h17 h20 => by
                rw [hagw3 r h14 h15 h16 h20, hagw2 r h17, hagw1 (uReg r) r.isLt, hv2_other r h13 h14 h15 h16 h17]
              obtain ⟨w4, hbw4, hQw4, hexw4⟩ :=
                rIfNz_execV (cond := .reg 14) (K := 3) hbw3 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hbw3.1 _) (P := Q)
                  (fun hhs_nz z1 hbz1 hmz1 hiz1 hoz1 hagz1 => by
                    have hmem_z : zDec (arr j) + 1 ∈ zs := by
                      rw [hmem_succ_iff]; simp only [RTerm.eval, hrw3] at hhs_nz
                      split_ifs at hhs_nz with h <;> [exact h; contradiction]
                    have hz1_10 : z1.regs (uReg 10) = dwCompress1DPrefix zs (zDec (arr i)) j := by
                      rw [hagz1 (uReg 10) (by decide), hw3_10]
                    obtain ⟨z2, hbz2, hmz2, hiz2, hoz2, hrz2, hagz2, hexz2⟩ :=
                      rAssign_execV (dst := 10) (e := .add (.reg 10) (.const 1)) hbz1 (by simp [RTerm.depth])
                        (by simp only [RTerm.maxVal, RTerm.eval, hz1_10, max_le_iff]; exact ⟨⟨by omega, by omega⟩, by omega⟩)
                    refine ⟨z2, hbz2, ⟨hmz2.trans (hmz1.trans (hmw3.trans hw2_mem)),
                      hiz2.trans (hiz1.trans (hiw3.trans (hiw2.trans (hiw1.trans (hiv2.trans (hiv1.trans hu3_inp)))))),
                      hoz2.trans (hoz1.trans (how3.trans (how2.trans (how1.trans (hov2.trans (hov1.trans hu3_out)))))),
                      ?_, fun r h10 h13 h14 h15 h16 h17 h20 => by
                        rw [hagz2 r h10, hagz1 (uReg r) r.isLt, hw3_O r h10 h13 h14 h15 h16 h17 h20]⟩,
                      hexz2.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
                    rw [hrz2, RTerm.eval, RTerm.eval, RTerm.eval, hz1_10, dwCompress1DPrefix_succ, hzs_getD j hj]
                    have hc : zDec (arr j) < zDec (arr i) ∧ ∀ k < j, zs.getD k 0 ≠ zDec (arr j) := ⟨hlt, hfo⟩
                    rw [ite_eq_left hc, ite_eq_left hmem_z])
                  (fun hhs_z z1 hbz1 hmz1 hiz1 hoz1 hagz1 => by
                    have hnmem_z : zDec (arr j) + 1 ∉ zs := by
                      rw [hmem_succ_iff]; simp only [RTerm.eval, hrw3] at hhs_z
                      intro h; simp only [h, ↓reduceIte] at hhs_z; exact one_ne_zero hhs_z
                    have hz1_10 : z1.regs (uReg 10) = dwCompress1DPrefix zs (zDec (arr i)) j := by
                      rw [hagz1 (uReg 10) (by decide), hw3_10]
                    obtain ⟨z2, hbz2, hmz2, hiz2, hoz2, hrz2, hagz2, hexz2⟩ :=
                      rAssign_execV (dst := 10) (e := .add (.reg 10) (.const 2)) hbz1 (by simp [RTerm.depth])
                        (by simp only [RTerm.maxVal, RTerm.eval, hz1_10, max_le_iff]; exact ⟨⟨by omega, by omega⟩, by omega⟩)
                    refine ⟨z2, hbz2, ⟨hmz2.trans (hmz1.trans (hmw3.trans hw2_mem)),
                      hiz2.trans (hiz1.trans (hiw3.trans (hiw2.trans (hiw1.trans (hiv2.trans (hiv1.trans hu3_inp)))))),
                      hoz2.trans (hoz1.trans (how3.trans (how2.trans (how1.trans (hov2.trans (hov1.trans hu3_out)))))),
                      ?_, fun r h10 h13 h14 h15 h16 h17 h20 => by
                        rw [hagz2 r h10, hagz1 (uReg r) r.isLt, hw3_O r h10 h13 h14 h15 h16 h17 h20]⟩,
                      hexz2.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
                    rw [hrz2, RTerm.eval, RTerm.eval, RTerm.eval, hz1_10, dwCompress1DPrefix_succ, hzs_getD j hj]
                    have hc : zDec (arr j) < zDec (arr i) ∧ ∀ k < j, zs.getD k 0 ≠ zDec (arr j) := ⟨hlt, hfo⟩
                    rw [ite_eq_left hc, ite_eq_right hnmem_z])
              exact ⟨w4, hbw4, hQw4, (hexw2.seq (hexw3.seq hexw4)).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩)
            (fun hfo_z w1 hbw1 hmw1 hiw1 how1 hagw1 => by
              have hnfo : ¬ ∀ k < j, zs.getD k 0 ≠ zs.getD j 0 := by
                simp only [RTerm.eval, hrv2] at hfo_z; intro h
                have h' : ∀ k < j, zNormNat (arr k) ≠ zNormNat (arr j) := fun k hk heq => by
                  have := h k hk; rw [hzs_getD k (by omega), hzs_getD j hj] at this
                  exact this ((zDec_eq_iff_zNormNat _ _).mpr heq)
                rw [ite_eq_left h'] at hfo_z; exact one_ne_zero hfo_z
              refine ⟨w1, hbw1, ⟨hmw1.trans hv2_mem, hiw1.trans (hiv2.trans (hiv1.trans hu3_inp)),
                how1.trans (hov2.trans (hov1.trans hu3_out)), ?_,
                fun r _ h13 h14 h15 h16 h17 _ => by rw [hagw1 (uReg r) r.isLt, hv2_other r h13 h14 h15 h16 h17]⟩,
                (ExecV.skip hbw1).mono (by omega) le_rfl le_rfl⟩
              rw [hagw1 (uReg 10) (by decide),
                hv2_other 10 (by decide) (by decide) (by decide) (by decide) (by decide),
                hu10, dwCompress1DPrefix_succ]
              have hnc : ¬ (zs.getD j 0 < zDec (arr i) ∧ ∀ k < j, zs.getD k 0 ≠ zs.getD j 0) := fun hc => hnfo hc.2
              simp only [hnc, ↓reduceIte, add_zero])
        exact ⟨v3, hbv3, hQv3, (hexv2.seq hexv3).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩)
      (fun hlt_z v1 hbv1 hmv1 hiv1 hov1 hagv1 => by
        have hnlt : ¬ zDec (arr j) < zDec (arr i) := by
          rw [← zLtNat_iff]; simp only [RTerm.eval, hru3] at hlt_z; intro h; simp [h] at hlt_z
        refine ⟨v1, hbv1, ⟨hmv1.trans hu3_mem, hiv1.trans hu3_inp, hov1.trans hu3_out, ?_,
          fun r _ h13 h14 _ _ _ _ => by rw [hagv1 (uReg r) r.isLt, hu3_other r h13 h14]⟩,
          (ExecV.skip hbv1).mono (by omega) le_rfl le_rfl⟩
        rw [hagv1 (uReg 10) (by decide), hu3_other 10 (by decide) (by decide),
          hu10, dwCompress1DPrefix_succ, hzs_getD j hj]
        have hnc : ¬ (zDec (arr j) < zDec (arr i) ∧ ∀ k < j, zs.getD k 0 ≠ zDec (arr j)) := fun hc => hnlt hc.1
        simp only [hnc, ↓reduceIte, add_zero])
  exact ⟨u4, hbu4, hmu4, hiu4, hou4, hu4_10, hu4_O,
    (hexu1.seq (hexu2.seq (hexu3.seq hexu4))).mono (by simp [rZNorm_reg_steps, RTerm.steps]; omega) le_rfl le_rfl⟩

private lemma rStageACompress1D_execV {off nS outBase V M : ℕ} {arr : ℕ → ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (hoff : off ≤ 1)
    (hdisj : 4 + 2 * nS ≤ outBase) (hM : outBase + 11 + 2 * nS < M)
    (hV1 : outBase + 11 + 4 * nS + 10 ≤ V) (hV2 : ∀ k < nS, arr k + 2 ≤ V)
    (hr3 : s.regs (uReg 3) = nS) (hr19 : s.regs (uReg 19) = outBase)
    (harr : ∀ k < nS, memRead s.mem (4 + off + 2 * k) = arr k) :
    let zs : List ℤ := (List.range nS).map fun i => zDec (arr i)
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val ≤ 6 ∨ r = 19 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      (∀ i < nS, memRead s'.mem (outBase + 11 + off + 2 * i) = sec8Compress1DVal zs (zDec (arr i))) ∧
      (∀ addr, (∀ i < nS, addr ≠ outBase + 11 + off + 2 * i) → memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV (rStageACompress1D off) s s' (60 * nS ^ 3 + 120 * nS ^ 2 + 60 * nS + 10) V M := by
  intro zs
  have hzs_len : zs.length = nS := by simp [zs]
  obtain ⟨sEnd, hbdEnd, ⟨hiE, hoE, _, _, hPE, hWE, hME⟩, hexEnd⟩ :=
    rFor_execV (i := 7) (limReg := 8) (lim := .reg 3) (N := nS)
      (K := 60 * nS ^ 2 + 110 * nS + 40)
      (by decide) hs (by omega) (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hs.1 _)
      (by rw [RTerm.eval, hr3])
      (inv := fun i st =>
        st.inp = s.inp ∧ st.out = s.out ∧ st.regs (uReg 7) = i ∧ st.regs (uReg 8) = nS ∧
        (∀ r : UReg, r.val ≤ 6 ∨ r = 19 → st.regs (uReg r) = s.regs (uReg r)) ∧
        (∀ i' < i, memRead st.mem (outBase + 11 + off + 2 * i') = sec8Compress1DVal zs (zDec (arr i'))) ∧
        (∀ addr, (∀ i' < i, addr ≠ outBase + 11 + off + 2 * i') → memRead st.mem addr = memRead s.mem addr))
      (fun s0 _ hm0 hi0 ho0 h8 h7 hrest0 =>
        ⟨hi0, ho0, h7, h8,
         fun r hr => hrest0 r (uReg_ne_of_val_ne (by rcases hr with h | rfl <;> (dsimp; omega)))
                              (uReg_ne_of_val_ne (by rcases hr with h | rfl <;> (dsimp; omega))),
         fun _ h => by omega, fun addr _ => by rw [hm0]⟩)
      (fun i st hi hbdst ⟨hist, host, hst7, hst8, hstP, hstW, hstM⟩ => by
        refine ⟨hst7, hst8, ?_⟩
        have hst3 : st.regs (uReg 3) = nS := by rw [hstP 3 (Or.inl (by decide)), hr3]
        have hst19 : st.regs (uReg 19) = outBase := by rw [hstP 19 (Or.inr rfl), hr19]
        have harr_st : ∀ k < nS, memRead st.mem (4 + off + 2 * k) = arr k := fun k hk => by
          rw [hstM _ (fun i' _ => by omega), harr k hk]
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hrt1, hagt1, hext1⟩ :=
          rAssign_execV (dst := 9) (e := .load (.add (.const (4 + off)) (.mul (.const 2) (.reg 7))))
            hbdst (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst7, max_le_iff]
                exact ⟨⟨⟨by omega, ⟨⟨by omega, by omega⟩, by omega⟩⟩, by omega⟩, hbdst.memRead_le _⟩)
        have hrt1' : t1.regs (uReg 9) = arr i := by rw [hrt1]; simp only [RTerm.eval, hst7]; exact harr_st i hi
        obtain ⟨t2, hbt2, hmt2, hit2, hot2, hrt2, hagt2, hext2⟩ :=
          rAssign_execV (dst := 9) (e := rZNorm (.reg 9)) hbt1
            (by rw [rZNorm_reg_depth]; omega) (rZNorm_reg_maxVal (by omega) (hbt1.1 _))
        have hrt2' : t2.regs (uReg 9) = zNormNat (arr i) := by rw [hrt2, rZNorm_eval, RTerm.eval, hrt1']
        obtain ⟨t3, hbt3, hmt3, hit3, hot3, hrt3, hagt3, hext3⟩ :=
          rAssign_execV (dst := 10) (e := .const 0) hbt2 (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
        rw [RTerm.eval] at hrt3
        have ht3_mem : t3.mem = st.mem := hmt3.trans (hmt2.trans hmt1)
        have ht3_inp : t3.inp = st.inp := hit3.trans (hit2.trans hit1)
        have ht3_out : t3.out = st.out := hot3.trans (hot2.trans hot1)
        have ht3_other : ∀ r : UReg, r ≠ 9 → r ≠ 10 → t3.regs (uReg r) = st.regs (uReg r) := fun r h9 h10 => by
          rw [hagt3 r h10, hagt2 r h9, hagt1 r h9]
        have ht3_9 : t3.regs (uReg 9) = zNormNat (arr i) := by rw [hagt3 9 (by decide), hrt2']
        obtain ⟨t4, hbt4, ⟨hmt4, hit4, hot4, _, _, _, hrt4_10, ht4P⟩, hext4⟩ :=
          rFor_execV (i := 11) (limReg := 12) (lim := .reg 3) (N := nS) (K := 60 * nS + 100)
            (by decide) hbt3 (by omega) (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hbt3.1 _)
            (by rw [RTerm.eval, ht3_other 3 (by decide) (by decide), hst3])
            (inv := fun j u =>
              u.mem = st.mem ∧ u.inp = st.inp ∧ u.out = st.out ∧
              u.regs (uReg 11) = j ∧ u.regs (uReg 12) = nS ∧
              u.regs (uReg 9) = zNormNat (arr i) ∧
              u.regs (uReg 10) = dwCompress1DPrefix zs (zDec (arr i)) j ∧
              (∀ r : UReg, r.val ≤ 8 ∨ r = 19 → u.regs (uReg r) = st.regs (uReg r)))
            (fun u0 _ hmu0 hiu0 hou0 h12 h11 hrest0 =>
              ⟨hmu0.trans ht3_mem, hiu0.trans ht3_inp, hou0.trans ht3_out, h11, h12,
               by rw [hrest0 9 (by decide) (by decide), ht3_9],
               by rw [hrest0 10 (by decide) (by decide), hrt3]; rfl,
               fun r hr => by
                 rw [hrest0 r (uReg_ne_of_val_ne (by rcases hr with h | rfl <;> (dsimp; omega)))
                              (uReg_ne_of_val_ne (by rcases hr with h | rfl <;> (dsimp; omega))),
                   ht3_other r (uReg_ne_of_val_ne (by rcases hr with h | rfl <;> (dsimp; omega)))
                               (uReg_ne_of_val_ne (by rcases hr with h | rfl <;> (dsimp; omega)))]⟩)
            (fun j u hj hbdu ⟨hmu, hiu, hou, hu11, hu12, hu9, hu10, huP⟩ => by
              refine ⟨hu11, hu12, ?_⟩
              have hu3 : u.regs (uReg 3) = nS := by rw [huP 3 (Or.inl (by decide)), hst3]
              obtain ⟨u4, hbu4, hmu4, hiu4, hou4, hu4_10, hu4_O, hexu4⟩ :=
                rStageAMidStep_execV (off := off) (arr := arr) hbdu hi hj
                  (by omega) (hV2 j hj) (by omega) hu3 hu9 hu10 hu11
                  (fun k hk => by rw [hmu]; exact harr_st k hk)
              refine ⟨u4, hbu4,
                by rw [hu4_O 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hu11],
                by rw [hu4_O 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hu12],
                hexu4,
                fun uNext hmN hiN hoN hr11N hagN =>
                  ⟨hmN.trans (hmu4.trans hmu), hiN.trans (hiu4.trans hiu), hoN.trans (hou4.trans hou), hr11N,
                   by rw [hagN 12 (by decide), hu4_O 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hu12],
                   by rw [hagN 9 (by decide), hu4_O 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hu9],
                   by rw [hagN 10 (by decide), hu4_10],
                   fun r hr => by
                     rw [hagN r (uReg_ne_of_val_ne (by rcases hr with h8 | rfl <;> (dsimp; omega))),
                       hu4_O r (uReg_ne_of_val_ne (by rcases hr with h8 | rfl <;> (dsimp; omega)))
                         (uReg_ne_of_val_ne (by rcases hr with h8 | rfl <;> (dsimp; omega)))
                         (uReg_ne_of_val_ne (by rcases hr with h8 | rfl <;> (dsimp; omega)))
                         (uReg_ne_of_val_ne (by rcases hr with h8 | rfl <;> (dsimp; omega)))
                         (uReg_ne_of_val_ne (by rcases hr with h8 | rfl <;> (dsimp; omega)))
                         (uReg_ne_of_val_ne (by rcases hr with h8 | rfl <;> (dsimp; omega)))
                         (uReg_ne_of_val_ne (by rcases hr with h8 | rfl <;> (dsimp; omega))),
                       huP r hr]⟩⟩)
        have hrt4_10' : t4.regs (uReg 10) = sec8Compress1DVal zs (zDec (arr i)) := by
          rw [hrt4_10, ← hzs_len, dwCompress1DPrefix_length]
        have ht4_7 : t4.regs (uReg 7) = i := by rw [ht4P 7 (Or.inl (by decide)), hst7]
        have ht4_19 : t4.regs (uReg 19) = outBase := by rw [ht4P 19 (Or.inr rfl), hst19]
        let eAddr := RTerm.add (.reg 19) (.add (.const (11 + off)) (.mul (.const 2) (.reg 7)))
        have heAddr_eval : eAddr.eval t4.regs t4.mem = outBase + (11 + off + 2 * i) := by
          simp only [eAddr, RTerm.eval, ht4_19, ht4_7]
        obtain ⟨t5, hbt5, hmt5, hit5, hot5, hag5, hext5⟩ :=
          rStore_execV (addr := eAddr) (val := .reg 10) hbt4 (by simp [eAddr, RTerm.depth])
            (by simp [RTerm.depth])
            (by simp only [eAddr, RTerm.maxVal, RTerm.eval, ht4_19, ht4_7, max_le_iff]; and_intros <;> omega)
            (by simp [RTerm.maxVal]; exact hbt4.1 _)
            (by rw [heAddr_eval]; omega)
        refine ⟨t5, hbt5,
          by rw [hag5 (uReg 7) (by decide), ht4_7],
          by rw [hag5 (uReg 8) (by decide), ht4P 8 (Or.inl (by decide)), hst8],
          (hext1.seq (hext2.seq (hext3.seq (hext4.seq hext5)))).mono
            (by simp [rZNorm_reg_steps, eAddr, RTerm.steps]; nlinarith) le_rfl le_rfl,
          fun stNext hmN hiN hoN hr7N hagN => ?_⟩
        refine ⟨hiN.trans (hit5.trans (hit4.trans hist)), hoN.trans (hot5.trans (hot4.trans host)),
          hr7N, by rw [hagN 8 (by decide), hag5 (uReg 8) (by decide), ht4P 8 (Or.inl (by decide)), hst8],
          fun r hr => by
            have hr7 : r ≠ 7 := uReg_ne_of_val_ne (by rcases hr with h6 | rfl <;> (dsimp; omega))
            have hr8 : r.val ≤ 8 ∨ r = 19 := by rcases hr with h6 | rfl; exact Or.inl (by omega); exact Or.inr rfl
            rw [hagN r hr7, hag5 (uReg r) r.isLt, ht4P r hr8, hstP r hr],
          fun i' hi' => ?_, fun addr hne => ?_⟩
        · rw [hmN, hmt5, heAddr_eval]
          by_cases heq : i' = i
          · subst heq
            have ha_eq : outBase + 11 + off + 2 * i' = outBase + (11 + off + 2 * i') := by omega
            rw [ha_eq, memRead_memWrite_self]; simp [RTerm.eval, hrt4_10']
          · rw [memRead_memWrite_ne _ _ _ _ (by omega), hmt4]; exact hstW i' (by omega)
        · rw [hmN, hmt5, heAddr_eval]
          have := hne i (by omega)
          rw [memRead_memWrite_ne _ _ _ _ (by omega), hmt4]; exact hstM addr (fun i' hi' => hne i' (by omega)))
  refine ⟨sEnd, hbdEnd, hiE, hoE, hPE, hWE, hME, hexEnd.mono ?_ le_rfl le_rfl⟩
  simp only [RTerm.steps]
  have hsq : nS * (60 * nS ^ 2 + 110 * nS + 40 + 4) = 60 * nS ^ 3 + 110 * nS ^ 2 + 44 * nS := by ring
  omega

/-! #### Phase A3: Undirected Edge-Weight Coalescing tracking `(m, w_max0, K_tot)` (`rStageACoalesce`) -/

private def dwCoalesceEdgeW (rawEdges : List (ℕ × ℕ × ℕ)) (u v k : ℕ) : ℕ :=
  ((rawEdges.take k).filter fun e => decide ((e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u))).foldl
    (fun acc e => acc + e.2.2) 0

private lemma dwCoalesceEdgeW_succ (rawEdges : List (ℕ × ℕ × ℕ)) (u v k : ℕ) (hk : k < rawEdges.length) :
    dwCoalesceEdgeW rawEdges u v (k + 1) =
      dwCoalesceEdgeW rawEdges u v k +
        if ((rawEdges[k]'hk).1 = u ∧ (rawEdges[k]'hk).2.1 = v) ∨
           ((rawEdges[k]'hk).1 = v ∧ (rawEdges[k]'hk).2.1 = u) then (rawEdges[k]'hk).2.2 else 0 := by
  unfold dwCoalesceEdgeW
  rw [List.take_succ_eq_append_getElem hk, List.filter_append, List.foldl_append]
  simp only [List.filter_cons, List.filter_nil]; split_ifs <;> simp_all

private lemma dwCoalesceEdgeW_le (rawEdges : List (ℕ × ℕ × ℕ)) (u v B : ℕ)
    (hB : ∀ e ∈ rawEdges, e.2.2 ≤ B) : ∀ k ≤ rawEdges.length, dwCoalesceEdgeW rawEdges u v k ≤ k * B
  | 0, _ => by simp [dwCoalesceEdgeW]
  | k + 1, hk => by
    rw [dwCoalesceEdgeW_succ rawEdges u v k (by omega)]
    have ih := dwCoalesceEdgeW_le rawEdges u v B hB k (by omega)
    have he := hB (rawEdges[k]'(by omega)) (List.getElem_mem (by omega))
    split_ifs <;> nlinarith

private def dwCoalesceRow (rawEdges : List (ℕ × ℕ × ℕ)) (u vCnt : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range vCnt).filter fun v => decide (u < v)).filterMap fun v =>
    let w := (rawEdges.filter fun e => decide ((e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u))).foldl
      (fun acc e => acc + e.2.2) 0
    if 0 < w then some (u, v, w) else none

private def dwCoalescePrefix (nS : ℕ) (rawEdges : List (ℕ × ℕ × ℕ)) (uCnt : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range uCnt).flatMap fun u => dwCoalesceRow rawEdges u nS

private lemma dwCoalesceRow_succ (rawEdges : List (ℕ × ℕ × ℕ)) (u v : ℕ) :
    dwCoalesceRow rawEdges u (v + 1) =
      dwCoalesceRow rawEdges u v ++
        if u < v ∧ 0 < (rawEdges.filter fun e => decide ((e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u))).foldl
            (fun acc e => acc + e.2.2) 0
        then [(u, v, (rawEdges.filter fun e => decide ((e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u))).foldl
            (fun acc e => acc + e.2.2) 0)]
        else [] := by
  unfold dwCoalesceRow
  rw [List.range_succ, List.filter_append, List.filterMap_append]
  simp only [List.filter_cons, List.filter_nil]
  by_cases huv : u < v
  · simp only [huv, decide_true]; split_ifs <;> simp_all
  · simp [huv]

private lemma dwCoalesceRow_length_le (rawEdges : List (ℕ × ℕ × ℕ)) (u : ℕ) :
    ∀ v, (dwCoalesceRow rawEdges u v).length ≤ v
  | 0 => by simp [dwCoalesceRow]
  | v + 1 => by
    rw [dwCoalesceRow_succ, List.length_append]
    have ih := dwCoalesceRow_length_le rawEdges u v; split_ifs <;> simp <;> omega

private lemma dwCoalescePrefix_succ (nS : ℕ) (rawEdges : List (ℕ × ℕ × ℕ)) (u : ℕ) :
    dwCoalescePrefix nS rawEdges (u + 1) =
      dwCoalescePrefix nS rawEdges u ++ dwCoalesceRow rawEdges u nS := by
  unfold dwCoalescePrefix; rw [List.range_succ, List.flatMap_append]; simp

private lemma dwCoalescePrefix_length_le (nS : ℕ) (rawEdges : List (ℕ × ℕ × ℕ)) :
    ∀ u, (dwCoalescePrefix nS rawEdges u).length ≤ u * nS
  | 0 => by simp [dwCoalescePrefix]
  | u + 1 => by
    rw [dwCoalescePrefix_succ, List.length_append]
    have ih := dwCoalescePrefix_length_le nS rawEdges u
    have hr := dwCoalesceRow_length_le rawEdges u nS; nlinarith

private lemma dwCoalesceRow_weight_le (rawEdges : List (ℕ × ℕ × ℕ)) (u B : ℕ)
    (hB : ∀ e ∈ rawEdges, e.2.2 ≤ B) :
    ∀ v, ∀ e ∈ dwCoalesceRow rawEdges u v, e.2.2 ≤ rawEdges.length * B
  | 0, _, h => by simp [dwCoalesceRow] at h
  | v + 1, e, h => by
    rw [dwCoalesceRow_succ, List.mem_append] at h
    rcases h with h1 | h2
    · exact dwCoalesceRow_weight_le rawEdges u B hB v e h1
    · split_ifs at h2 with hc
      · simp only [List.mem_singleton] at h2; subst h2
        simpa [dwCoalesceEdgeW] using dwCoalesceEdgeW_le rawEdges u v B hB rawEdges.length le_rfl
      · simp at h2

private lemma dwCoalescePrefix_weight_le (nS B : ℕ) (rawEdges : List (ℕ × ℕ × ℕ))
    (hB : ∀ e ∈ rawEdges, e.2.2 ≤ B) :
    ∀ u, ∀ e ∈ dwCoalescePrefix nS rawEdges u, e.2.2 ≤ rawEdges.length * B
  | 0, _, h => by simp [dwCoalescePrefix] at h
  | u + 1, e, h => by
    rw [dwCoalescePrefix_succ, List.mem_append] at h
    rcases h with h1 | h2
    · exact dwCoalescePrefix_weight_le nS B rawEdges hB u e h1
    · exact dwCoalesceRow_weight_le rawEdges u B hB nS e h2

private lemma list_sum_weight_le (l : List (ℕ × ℕ × ℕ)) (W : ℕ) (hW : ∀ e ∈ l, e.2.2 ≤ W) :
    (l.map fun e => e.2.2).sum ≤ l.length * W := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have h1 := hW a List.mem_cons_self
    have h2 := ih (fun e he => hW e (List.mem_cons_of_mem _ he))
    simp only [List.map_cons, List.sum_cons, List.length_cons]; nlinarith

private lemma foldl_max_mem_le (l : List (ℕ × ℕ × ℕ)) (init : ℕ) {e : ℕ × ℕ × ℕ} (he : e ∈ l) :
    e.2.2 ≤ l.foldl (fun acc x => max acc x.2.2) init := by
  induction l generalizing init with
  | nil => simp at he
  | cons x xs ih =>
    rcases List.mem_cons.mp he with rfl | hmem
    · exact (le_max_right init e.2.2).trans (by
        clear ih
        have hge : ∀ (ys : List (ℕ × ℕ × ℕ)) (a : ℕ), a ≤ ys.foldl (fun acc y => max acc y.2.2) a := by
          intro ys; induction ys with
          | nil => intro _; exact le_rfl
          | cons z zs ihz => intro a; exact (le_max_left a z.2.2).trans (ihz _)
        exact hge xs _)
    · exact ih _ hmem

private def rStageACoalesceSumW : RAMProg 32 :=
  rSeq [
    rAssign 11 (.const 0),
    rFor 12 13 (.reg 4) (rSeq [
      rAssign 14 (.add (.const 4) (.add (.mul (.const 2) (.reg 3)) (.mul (.const 3) (.reg 12)))),
      rAssign 15 (.load (.reg 14)),
      rAssign 16 (.load (.add (.reg 14) (.const 1))),
      rAssign 17 (.load (.add (.reg 14) (.const 2))),
      rIfNz (.mul (.eq (.reg 15) (.reg 7)) (.eq (.reg 16) (.reg 9)))
        (rAssign 11 (.add (.reg 11) (.reg 17)))
        (rIfNz (.mul (.eq (.reg 15) (.reg 9)) (.eq (.reg 16) (.reg 7)))
          (rAssign 11 (.add (.reg 11) (.reg 17)))
          .skip)
    ])
  ]

private def rStageACoalescePairStep : RAMProg 32 :=
  rIfNz (.lt (.reg 7) (.reg 9)) (rSeq [
    rStageACoalesceSumW,
    rIfNz (.lt (.const 0) (.reg 11)) (rSeq [
      rAssign 14 (.add (.reg 19) (.add (.const 11) (.add (.mul (.const 2) (.reg 3)) (.mul (.const 3) (.reg 5))))),
      rStore (.reg 14) (.reg 7),
      rStore (.add (.reg 14) (.const 1)) (.reg 9),
      rStore (.add (.reg 14) (.const 2)) (.reg 11),
      rAssign 5 (.add (.reg 5) (.const 1)),
      rMax 6 (.reg 11),
      rAssign 18 (.add (.reg 18) (.reg 11))
    ]) .skip
  ]) .skip

/-- Coalesce weights into `mem[outBase + 11 + 2*nS + 3*k + {0,1,2}]`; sets `r5 = m`, `r6 = w_max0`, `r18 = K_tot`. -/
private def rStageACoalesce : RAMProg 32 :=
  rSeq [
    rAssign 5 (.const 0),
    rAssign 6 (.const 0),
    rAssign 18 (.const 0),
    rFor 7 8 (.reg 3) (rFor 9 10 (.reg 3) rStageACoalescePairStep)
  ]

private lemma rStageACoalesceSumW_execV {nS nW u v B V M : ℕ} {rawEdges : List (ℕ × ℕ × ℕ)} {s : RAMState 32}
    (hs : ValBounded s V M) (hlen : rawEdges.length = nW)
    (hB : ∀ e ∈ rawEdges, e.2.2 ≤ B)
    (hV1 : 4 + 2 * nS + 3 * nW + 10 ≤ V) (hV2 : nW * B + 10 ≤ V)
    (hr3 : s.regs (uReg 3) = nS) (hr4 : s.regs (uReg 4) = nW)
    (hr7 : s.regs (uReg 7) = u) (hr9 : s.regs (uReg 9) = v)
    (hedges : ∀ j (hj : j < nW),
      memRead s.mem (4 + (2 * nS + 3 * j)) = (rawEdges[j]'(by omega)).1 ∧
      memRead s.mem (4 + (2 * nS + 3 * j) + 1) = (rawEdges[j]'(by omega)).2.1 ∧
      memRead s.mem (4 + (2 * nS + 3 * j) + 2) = (rawEdges[j]'(by omega)).2.2) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 11) =
        (rawEdges.filter fun e => decide ((e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u))).foldl
          (fun acc e => acc + e.2.2) 0 ∧
      (∀ r : UReg, r.val ≤ 10 ∨ r = 18 ∨ r = 19 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV rStageACoalesceSumW s s' (45 * nW + 10) V M := by
  obtain ⟨s1, hbd1, hm1, hi1, ho1, hr11_1, hag1, hex1⟩ :=
    rAssign_execV (dst := 11) (e := .const 0) hs (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
  rw [RTerm.eval] at hr11_1
  obtain ⟨sEnd, hbdEnd, ⟨hmE, hiE, hoE, _, _, hr11E, hPE⟩, hexFor⟩ :=
    rFor_execV (i := 12) (limReg := 13) (lim := .reg 4) (N := nW) (K := 40)
      (by decide) hbd1 (by omega) (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hbd1.1 _)
      (by rw [RTerm.eval, hag1 4 (by decide), hr4])
      (inv := fun k st =>
        st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
        st.regs (uReg 12) = k ∧ st.regs (uReg 13) = nW ∧
        st.regs (uReg 11) = dwCoalesceEdgeW rawEdges u v k ∧
        (∀ r : UReg, r.val ≤ 10 ∨ r = 18 ∨ r = 19 → st.regs (uReg r) = s.regs (uReg r)))
      (fun s0 _ hm0 hi0 ho0 h13 h12 hrest0 =>
        ⟨hm0.trans hm1, hi0.trans hi1, ho0.trans ho1, h12, h13,
         by rw [hrest0 11 (by decide) (by decide), hr11_1]; rfl,
         fun r hr => by
           have h11 : r ≠ 11 := uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega))
           have h12' : r ≠ 12 := uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega))
           have h13' : r ≠ 13 := uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega))
           rw [hrest0 r h12' h13', hag1 r h11]⟩)
      (fun j st hj hbdst ⟨hmst, hist, host, hst12, hst13, hst11, hstP⟩ => by
        refine ⟨hst12, hst13, ?_⟩
        have hj' : j < rawEdges.length := by omega
        have hst3 : st.regs (uReg 3) = nS := by rw [hstP 3 (Or.inl (by decide)), hr3]
        have hst7 : st.regs (uReg 7) = u := by rw [hstP 7 (Or.inl (by decide)), hr7]
        have hst9 : st.regs (uReg 9) = v := by rw [hstP 9 (Or.inl (by decide)), hr9]
        have he_w : (rawEdges[j]'hj').2.2 ≤ B := hB _ (List.getElem_mem hj')
        have hsum_bd : dwCoalesceEdgeW rawEdges u v j + (rawEdges[j]'hj').2.2 ≤ V := by
          have hle := dwCoalesceEdgeW_le rawEdges u v B hB j (by omega); nlinarith
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hrt1, hagt1, hext1⟩ :=
          rAssign_execV (dst := 14) (e := .add (.const 4) (.add (.mul (.const 2) (.reg 3)) (.mul (.const 3) (.reg 12))))
            hbdst (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst3, hst12, max_le_iff]; and_intros <;> omega)
        simp only [RTerm.eval, hst3, hst12] at hrt1
        obtain ⟨t2, hbt2, hmt2, hit2, hot2, hrt2, hagt2, hext2⟩ :=
          rAssign_execV (dst := 15) (e := .load (.reg 14)) hbt1 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨hbt1.1 _, hbt1.memRead_le _⟩)
        have hrt2' : t2.regs (uReg 15) = (rawEdges[j]'hj').1 := by
          rw [hrt2, RTerm.eval, RTerm.eval, hmt1, hmst, hrt1]; exact (hedges j hj).1
        have ht2_14 : t2.regs (uReg 14) = 4 + (2 * nS + 3 * j) := by rw [hagt2 14 (by decide), hrt1]
        obtain ⟨t3, hbt3, hmt3, hit3, hot3, hrt3, hagt3, hext3⟩ :=
          rAssign_execV (dst := 16) (e := .load (.add (.reg 14) (.const 1))) hbt2 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht2_14, max_le_iff]
                exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hbt2.memRead_le _⟩)
        have hrt3' : t3.regs (uReg 16) = (rawEdges[j]'hj').2.1 := by
          rw [hrt3, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, hmt2, hmt1, hmst, ht2_14]; exact (hedges j hj).2.1
        have ht3_14 : t3.regs (uReg 14) = 4 + (2 * nS + 3 * j) := by rw [hagt3 14 (by decide), ht2_14]
        obtain ⟨t4, hbt4, hmt4, hit4, hot4, hrt4, hagt4, hext4⟩ :=
          rAssign_execV (dst := 17) (e := .load (.add (.reg 14) (.const 2))) hbt3 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht3_14, max_le_iff]
                exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hbt3.memRead_le _⟩)
        have hrt4' : t4.regs (uReg 17) = (rawEdges[j]'hj').2.2 := by
          rw [hrt4, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, hmt3, hmt2, hmt1, hmst, ht3_14]; exact (hedges j hj).2.2
        have ht4_O : ∀ r : UReg, r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 → t4.regs (uReg r) = st.regs (uReg r) :=
          fun r h14 h15 h16 h17 => by rw [hagt4 r h17, hagt3 r h16, hagt2 r h15, hagt1 r h14]
        have ht4_15 : t4.regs (uReg 15) = (rawEdges[j]'hj').1 := by rw [hagt4 15 (by decide), hagt3 15 (by decide), hrt2']
        have ht4_16 : t4.regs (uReg 16) = (rawEdges[j]'hj').2.1 := by rw [hagt4 16 (by decide), hrt3']
        have ht4_7 : t4.regs (uReg 7) = u := by rw [ht4_O 7 (by decide) (by decide) (by decide) (by decide), hst7]
        have ht4_9 : t4.regs (uReg 9) = v := by rw [ht4_O 9 (by decide) (by decide) (by decide) (by decide), hst9]
        have ht4_11 : t4.regs (uReg 11) = dwCoalesceEdgeW rawEdges u v j := by
          rw [ht4_O 11 (by decide) (by decide) (by decide) (by decide), hst11]
        have hmem4 : t4.mem = s.mem := hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hmst)))
        have hinp4 : t4.inp = s.inp := hit4.trans (hit3.trans (hit2.trans (hit1.trans hist)))
        have hout4 : t4.out = s.out := hot4.trans (hot3.trans (hot2.trans (hot1.trans host)))
        let Q : RAMState 32 → Prop := fun tb =>
          tb.mem = s.mem ∧ tb.inp = s.inp ∧ tb.out = s.out ∧
          tb.regs (uReg 11) = dwCoalesceEdgeW rawEdges u v (j + 1) ∧
          (∀ r : UReg, r ≠ 11 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 → tb.regs (uReg r) = st.regs (uReg r))
        have hmul_mv : ∀ (a b c d' : UReg) (ta : RAMState 32), ValBounded ta V M →
            (RTerm.mul (.eq (.reg a) (.reg b)) (.eq (.reg c) (.reg d'))).maxVal ta.regs ta.mem ≤ V :=
          fun a b c d' ta hta => by
            simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
            refine ⟨⟨⟨⟨hta.1 _, hta.1 _⟩, ?_⟩, ⟨⟨hta.1 _, hta.1 _⟩, ?_⟩⟩, ?_⟩ <;> split_ifs <;> omega
        obtain ⟨t5, hbt5, ⟨hmt5, hit5, hot5, hrt5_11, hagt5⟩, hext5⟩ :=
          rIfNz_execV (K := 12) hbt4 (by simp [RTerm.depth]) (hmul_mv 15 7 16 9 t4 hbt4) (P := Q)
            (fun h1 ta hbta hma hia hoa haga => by
              have hmatch : (rawEdges[j]'hj').1 = u ∧ (rawEdges[j]'hj').2.1 = v := by
                simp only [RTerm.eval, ht4_15, ht4_16, ht4_7, ht4_9] at h1
                by_cases ha : (rawEdges[j]'hj').1 = u <;> by_cases hb : (rawEdges[j]'hj').2.1 = v <;> simp_all
              have hta11 : ta.regs (uReg 11) = dwCoalesceEdgeW rawEdges u v j := by rw [haga (uReg 11) (by decide), ht4_11]
              have hta17 : ta.regs (uReg 17) = (rawEdges[j]'hj').2.2 := by rw [haga (uReg 17) (by decide), hrt4']
              obtain ⟨tb, hbtb, hmb, hib, hob, hrb, hagb, hexb⟩ :=
                rAssign_execV (dst := 11) (e := .add (.reg 11) (.reg 17)) hbta (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, hta11, hta17, max_le_iff]; exact ⟨⟨by omega, by omega⟩, hsum_bd⟩)
              refine ⟨tb, hbtb, ⟨hmb.trans (hma.trans hmem4), hib.trans (hia.trans hinp4), hob.trans (hoa.trans hout4), ?_,
                fun r h11 h14 h15 h16 h17 => by rw [hagb r h11, haga (uReg r) r.isLt, ht4_O r h14 h15 h16 h17]⟩,
                hexb.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
              rw [hrb, RTerm.eval, RTerm.eval, RTerm.eval, hta11, hta17, dwCoalesceEdgeW_succ rawEdges u v j hj']
              simp only [hmatch.1, hmatch.2, and_self, true_or, ↓reduceIte])
            (fun hn1 ta hbta hma hia hoa haga => by
              have hnm1 : ¬ ((rawEdges[j]'hj').1 = u ∧ (rawEdges[j]'hj').2.1 = v) := by
                intro hc; simp only [RTerm.eval, ht4_15, ht4_16, ht4_7, ht4_9, hc.1, hc.2, ↓reduceIte] at hn1; omega
              have hta15 : ta.regs (uReg 15) = (rawEdges[j]'hj').1 := by rw [haga (uReg 15) (by decide), ht4_15]
              have hta16 : ta.regs (uReg 16) = (rawEdges[j]'hj').2.1 := by rw [haga (uReg 16) (by decide), ht4_16]
              have hta7 : ta.regs (uReg 7) = u := by rw [haga (uReg 7) (by decide), ht4_7]
              have hta9 : ta.regs (uReg 9) = v := by rw [haga (uReg 9) (by decide), ht4_9]
              have hta11 : ta.regs (uReg 11) = dwCoalesceEdgeW rawEdges u v j := by rw [haga (uReg 11) (by decide), ht4_11]
              have hta17 : ta.regs (uReg 17) = (rawEdges[j]'hj').2.2 := by rw [haga (uReg 17) (by decide), hrt4']
              obtain ⟨tb, hbtb, hQb, hexb⟩ :=
                rIfNz_execV (K := 3) hbta (by simp [RTerm.depth]) (hmul_mv 15 9 16 7 ta hbta) (P := Q)
                  (fun h2 tc hbtc hmc hic hoc hagc => by
                    have hmatch : (rawEdges[j]'hj').1 = v ∧ (rawEdges[j]'hj').2.1 = u := by
                      simp only [RTerm.eval, hta15, hta16, hta7, hta9] at h2
                      by_cases ha : (rawEdges[j]'hj').1 = v <;> by_cases hb : (rawEdges[j]'hj').2.1 = u <;> simp_all
                    have htc11 : tc.regs (uReg 11) = dwCoalesceEdgeW rawEdges u v j := by rw [hagc (uReg 11) (by decide), hta11]
                    have htc17 : tc.regs (uReg 17) = (rawEdges[j]'hj').2.2 := by rw [hagc (uReg 17) (by decide), hta17]
                    obtain ⟨td, hbtd, hmd, hid, hod, hrd, hagd, hexd⟩ :=
                      rAssign_execV (dst := 11) (e := .add (.reg 11) (.reg 17)) hbtc (by simp [RTerm.depth])
                        (by simp only [RTerm.maxVal, RTerm.eval, htc11, htc17, max_le_iff]; exact ⟨⟨by omega, by omega⟩, hsum_bd⟩)
                    refine ⟨td, hbtd, ⟨hmd.trans (hmc.trans (hma.trans hmem4)), hid.trans (hic.trans (hia.trans hinp4)),
                      hod.trans (hoc.trans (hoa.trans hout4)), ?_,
                      fun r h11 h14 h15 h16 h17 => by
                        rw [hagd r h11, hagc (uReg r) r.isLt, haga (uReg r) r.isLt, ht4_O r h14 h15 h16 h17]⟩,
                      hexd.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
                    rw [hrd, RTerm.eval, RTerm.eval, RTerm.eval, htc11, htc17, dwCoalesceEdgeW_succ rawEdges u v j hj']
                    simp only [hmatch.1, hmatch.2, and_self, or_true, ↓reduceIte])
                  (fun hn2 tc hbtc hmc hic hoc hagc => by
                    have hnm2 : ¬ ((rawEdges[j]'hj').1 = v ∧ (rawEdges[j]'hj').2.1 = u) := by
                      intro hc; simp only [RTerm.eval, hta15, hta16, hta7, hta9, hc.1, hc.2, ↓reduceIte] at hn2; omega
                    refine ⟨tc, hbtc, ⟨hmc.trans (hma.trans hmem4), hic.trans (hia.trans hinp4), hoc.trans (hoa.trans hout4), ?_,
                      fun r _ h14 h15 h16 h17 => by rw [hagc (uReg r) r.isLt, haga (uReg r) r.isLt, ht4_O r h14 h15 h16 h17]⟩,
                      (ExecV.skip hbtc).mono (by omega) le_rfl le_rfl⟩
                    rw [hagc (uReg 11) (by decide), hta11, dwCoalesceEdgeW_succ rawEdges u v j hj']
                    simp only [hnm1, hnm2, or_self, ↓reduceIte, add_zero])
              exact ⟨tb, hbtb, hQb, hexb.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
        refine ⟨t5, hbt5,
          by rw [hagt5 12 (by decide) (by decide) (by decide) (by decide) (by decide), hst12],
          by rw [hagt5 13 (by decide) (by decide) (by decide) (by decide) (by decide), hst13],
          (hext1.seq (hext2.seq (hext3.seq (hext4.seq hext5)))).mono (by simp [RTerm.steps]) le_rfl le_rfl,
          fun stNext hmN hiN hoN hr12N hagN =>
            ⟨hmN.trans hmt5, hiN.trans hit5, hoN.trans hot5, hr12N,
             by rw [hagN 13 (by decide), hagt5 13 (by decide) (by decide) (by decide) (by decide) (by decide), hst13],
             by rw [hagN 11 (by decide), hrt5_11],
             fun r hr => by
               have h11 : r ≠ 11 := uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega))
               have h12 : r ≠ 12 := uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega))
               have h14 : r ≠ 14 := uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega))
               have h15 : r ≠ 15 := uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega))
               have h16 : r ≠ 16 := uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega))
               have h17 : r ≠ 17 := uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega))
               rw [hagN r h12, hagt5 r h11 h14 h15 h16 h17, hstP r hr]⟩⟩)
  exact ⟨sEnd, hbdEnd, hmE, hiE, hoE, by rw [hr11E, ← hlen]; simp [dwCoalesceEdgeW], hPE,
    (hex1.seq hexFor).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

private lemma rStageACoalescePairStep_execV {nS nW outBase u v B V M : ℕ}
    {rawEdges acc : List (ℕ × ℕ × ℕ)} {stv : RAMState 32}
    (hbdv : ValBounded stv V M) (hlen : rawEdges.length = nW)
    (hB : ∀ e ∈ rawEdges, e.2.2 ≤ B)
    (hacc_w : ∀ e ∈ acc, e.2.2 ≤ nW * B)
    (hdisj : 4 + 2 * nS + 3 * nW ≤ outBase) (hacc_len : acc.length < nS * nS)
    (hM : outBase + 11 + 2 * nS + 3 * nS * nS < M)
    (hV1 : outBase + 11 + 2 * nS + 3 * nS * nS + 10 ≤ V)
    (hV2 : (nS * nS + 1) * (nW * B) + 10 ≤ V)
    (hv3 : stv.regs (uReg 3) = nS) (hv4 : stv.regs (uReg 4) = nW) (hv19 : stv.regs (uReg 19) = outBase)
    (hv5 : stv.regs (uReg 5) = acc.length)
    (hv6 : stv.regs (uReg 6) = acc.foldl (fun a e => max a e.2.2) 0)
    (hv18 : stv.regs (uReg 18) = (acc.map fun e => e.2.2).sum)
    (hv7 : stv.regs (uReg 7) = u) (hv8 : stv.regs (uReg 8) = nS)
    (hv9 : stv.regs (uReg 9) = v) (hv10 : stv.regs (uReg 10) = nS)
    (hedges : ∀ j (hj : j < nW),
      memRead stv.mem (4 + (2 * nS + 3 * j)) = (rawEdges[j]'(by omega)).1 ∧
      memRead stv.mem (4 + (2 * nS + 3 * j) + 1) = (rawEdges[j]'(by omega)).2.1 ∧
      memRead stv.mem (4 + (2 * nS + 3 * j) + 2) = (rawEdges[j]'(by omega)).2.2)
    (hacc_mem : ∀ k (hk : k < acc.length),
      memRead stv.mem (outBase + 11 + 2 * nS + 3 * k) = (acc[k]'hk).1 ∧
      memRead stv.mem (outBase + 11 + 2 * nS + 3 * k + 1) = (acc[k]'hk).2.1 ∧
      memRead stv.mem (outBase + 11 + 2 * nS + 3 * k + 2) = (acc[k]'hk).2.2) :
    let w := (rawEdges.filter fun e => decide ((e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u))).foldl
      (fun a e => a + e.2.2) 0
    let acc' := acc ++ if u < v ∧ 0 < w then [(u, v, w)] else []
    ∃ zEnd : RAMState 32, ValBounded zEnd V M ∧
      zEnd.inp = stv.inp ∧ zEnd.out = stv.out ∧
      (∀ r : UReg, r.val ≤ 4 ∨ r = 19 → zEnd.regs (uReg r) = stv.regs (uReg r)) ∧
      zEnd.regs (uReg 7) = u ∧ zEnd.regs (uReg 8) = nS ∧
      zEnd.regs (uReg 9) = v ∧ zEnd.regs (uReg 10) = nS ∧
      zEnd.regs (uReg 5) = acc'.length ∧
      zEnd.regs (uReg 6) = acc'.foldl (fun a e => max a e.2.2) 0 ∧
      zEnd.regs (uReg 18) = (acc'.map fun e => e.2.2).sum ∧
      (∀ k (hk : k < acc'.length),
        memRead zEnd.mem (outBase + 11 + 2 * nS + 3 * k) = (acc'[k]'hk).1 ∧
        memRead zEnd.mem (outBase + 11 + 2 * nS + 3 * k + 1) = (acc'[k]'hk).2.1 ∧
        memRead zEnd.mem (outBase + 11 + 2 * nS + 3 * k + 2) = (acc'[k]'hk).2.2) ∧
      (∀ addr < outBase + 11 + 2 * nS, memRead zEnd.mem addr = memRead stv.mem addr) ∧
      ExecV rStageACoalescePairStep stv zEnd (45 * nW + 70) V M := by
  intro w acc'
  have h3sq : 3 * nS * nS = 3 * (nS * nS) := by ring
  have hw_le : w ≤ nW * B := by
    rw [← hlen]; simpa [w, dwCoalesceEdgeW] using dwCoalesceEdgeW_le rawEdges u v B hB rawEdges.length le_rfl
  have hsum_acc_le : (acc.map fun e => e.2.2).sum ≤ acc.length * (nW * B) := list_sum_weight_le acc (nW * B) hacc_w
  have hsum_add_V : (acc.map fun e => e.2.2).sum + w ≤ V := by
    have h1 : (acc.length + 1) * (nW * B) ≤ (nS * nS + 1) * (nW * B) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hnWB_V : nW * B + 10 ≤ V := by
    have h1 : 1 * (nW * B) ≤ (nS * nS + 1) * (nW * B) := Nat.mul_le_mul_right _ (by omega)
    omega
  let Q : RAMState 32 → Prop := fun z =>
    z.inp = stv.inp ∧ z.out = stv.out ∧
    (∀ r : UReg, r.val ≤ 4 ∨ r = 19 → z.regs (uReg r) = stv.regs (uReg r)) ∧
    z.regs (uReg 7) = u ∧ z.regs (uReg 8) = nS ∧ z.regs (uReg 9) = v ∧ z.regs (uReg 10) = nS ∧
    z.regs (uReg 5) = acc'.length ∧ z.regs (uReg 6) = acc'.foldl (fun a e => max a e.2.2) 0 ∧
    z.regs (uReg 18) = (acc'.map fun e => e.2.2).sum ∧
    (∀ k (hk : k < acc'.length),
      memRead z.mem (outBase + 11 + 2 * nS + 3 * k) = (acc'[k]'hk).1 ∧
      memRead z.mem (outBase + 11 + 2 * nS + 3 * k + 1) = (acc'[k]'hk).2.1 ∧
      memRead z.mem (outBase + 11 + 2 * nS + 3 * k + 2) = (acc'[k]'hk).2.2) ∧
    (∀ addr < outBase + 11 + 2 * nS, memRead z.mem addr = memRead stv.mem addr)
  obtain ⟨zEnd, hbdz, hQz, hexz⟩ :=
    rIfNz_execV (cond := .lt (.reg 7) (.reg 9)) (K := 45 * nW + 64) hbdv (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hbdv.1 _, hbdv.1 _⟩, ?_⟩; split_ifs <;> omega) (P := Q)
      (fun huv_nz t1 hbt1 hmt1 hit1 hot1 hagt1 => by
        have huv : u < v := by simp only [RTerm.eval, hv7, hv9] at huv_nz; split_ifs at huv_nz with h <;> [exact h; contradiction]
        obtain ⟨t2, hbt2, hmt2, hit2, hot2, hrt2_11, hagt2, hext2⟩ :=
          rStageACoalesceSumW_execV (nS := nS) hbt1 hlen hB (by omega) hnWB_V
            (by rw [hagt1 (uReg 3) (by decide), hv3]) (by rw [hagt1 (uReg 4) (by decide), hv4])
            (by rw [hagt1 (uReg 7) (by decide), hv7]) (by rw [hagt1 (uReg 9) (by decide), hv9])
            (fun j hj => by rw [hmt1]; exact hedges j hj)
        have ht2_mem : t2.mem = stv.mem := hmt2.trans hmt1
        have ht2_inp : t2.inp = stv.inp := hit2.trans hit1
        have ht2_out : t2.out = stv.out := hot2.trans hot1
        have ht2_P : ∀ r : UReg, r.val ≤ 10 ∨ r = 18 ∨ r = 19 → t2.regs (uReg r) = stv.regs (uReg r) :=
          fun r hr => by rw [hagt2 r hr, hagt1 (uReg r) r.isLt]
        obtain ⟨t3, hbt3, hQt3, hext3⟩ :=
          rIfNz_execV (cond := .lt (.const 0) (.reg 11)) (K := 48) hbt2 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨by omega, hbt2.1 _⟩, ?_⟩; split_ifs <;> omega) (P := Q)
            (fun hw_nz z1 hbz1 hmz1 hiz1 hoz1 hagz1 => by
              have hw_pos : 0 < w := by simp only [RTerm.eval, hrt2_11] at hw_nz; split_ifs at hw_nz with h <;> [exact h; contradiction]
              have hz1_P : ∀ r : UReg, r.val ≤ 10 ∨ r = 18 ∨ r = 19 → z1.regs (uReg r) = stv.regs (uReg r) :=
                fun r hr => by rw [hagz1 (uReg r) r.isLt, ht2_P r hr]
              have hz1_3 : z1.regs (uReg 3) = nS := by rw [hz1_P 3 (Or.inl (by decide)), hv3]
              have hz1_5 : z1.regs (uReg 5) = acc.length := by rw [hz1_P 5 (Or.inl (by decide)), hv5]
              have hz1_6 : z1.regs (uReg 6) = acc.foldl (fun a e => max a e.2.2) 0 := by rw [hz1_P 6 (Or.inl (by decide)), hv6]
              have hz1_7 : z1.regs (uReg 7) = u := by rw [hz1_P 7 (Or.inl (by decide)), hv7]
              have hz1_9 : z1.regs (uReg 9) = v := by rw [hz1_P 9 (Or.inl (by decide)), hv9]
              have hz1_11 : z1.regs (uReg 11) = w := by rw [hagz1 (uReg 11) (by decide), hrt2_11]
              have hz1_18 : z1.regs (uReg 18) = (acc.map fun e => e.2.2).sum := by rw [hz1_P 18 (Or.inr (Or.inl rfl)), hv18]
              have hz1_19 : z1.regs (uReg 19) = outBase := by rw [hz1_P 19 (Or.inr (Or.inr rfl)), hv19]
              let eBase := RTerm.add (.reg 19) (.add (.const 11) (.add (.mul (.const 2) (.reg 3)) (.mul (.const 3) (.reg 5))))
              obtain ⟨z2, hbz2, hmz2, hiz2, hoz2, hrz2, hagz2, hexz2⟩ :=
                rAssign_execV (dst := 14) (e := eBase) hbz1 (by simp [eBase, RTerm.depth])
                  (by simp only [eBase, RTerm.maxVal, RTerm.eval, hz1_19, hz1_3, hz1_5, max_le_iff]; and_intros <;> omega)
              have hrz2' : z2.regs (uReg 14) = outBase + 11 + 2 * nS + 3 * acc.length := by
                rw [hrz2]; simp only [eBase, RTerm.eval, hz1_19, hz1_3, hz1_5]; omega
              have hz2_7 : z2.regs (uReg 7) = u := by rw [hagz2 7 (by decide), hz1_7]
              have hz2_9 : z2.regs (uReg 9) = v := by rw [hagz2 9 (by decide), hz1_9]
              have hz2_11 : z2.regs (uReg 11) = w := by rw [hagz2 11 (by decide), hz1_11]
              obtain ⟨z3, hbz3, hmz3, hiz3, hoz3, hagz3, hexz3⟩ :=
                rStore_execV (addr := .reg 14) (val := .reg 7) hbz2 (by simp [RTerm.depth]) (by simp [RTerm.depth])
                  (by simp [RTerm.maxVal]; exact hbz2.1 _) (by simp [RTerm.maxVal]; exact hbz2.1 _)
                  (by rw [RTerm.eval, hrz2']; omega)
              have hz3_14 : z3.regs (uReg 14) = outBase + 11 + 2 * nS + 3 * acc.length := by rw [hagz3 (uReg 14) (by decide), hrz2']
              obtain ⟨z4, hbz4, hmz4, hiz4, hoz4, hagz4, hexz4⟩ :=
                rStore_execV (addr := .add (.reg 14) (.const 1)) (val := .reg 9) hbz3
                  (by simp [RTerm.depth]) (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, hz3_14, max_le_iff]; and_intros <;> omega)
                  (by simp [RTerm.maxVal]; exact hbz3.1 _) (by simp only [RTerm.eval, hz3_14]; omega)
              have hz4_14 : z4.regs (uReg 14) = outBase + 11 + 2 * nS + 3 * acc.length := by rw [hagz4 (uReg 14) (by decide), hz3_14]
              obtain ⟨z5, hbz5, hmz5, hiz5, hoz5, hagz5, hexz5⟩ :=
                rStore_execV (addr := .add (.reg 14) (.const 2)) (val := .reg 11) hbz4
                  (by simp [RTerm.depth]) (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, hz4_14, max_le_iff]; and_intros <;> omega)
                  (by simp [RTerm.maxVal]; exact hbz4.1 _) (by simp only [RTerm.eval, hz4_14]; omega)
              have hz5_P : ∀ r : UReg, r.val ≤ 10 ∨ r = 18 ∨ r = 19 → z5.regs (uReg r) = stv.regs (uReg r) :=
                fun r hr => by
                  have h14 : r ≠ 14 := uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega))
                  rw [hagz5 (uReg r) r.isLt, hagz4 (uReg r) r.isLt, hagz3 (uReg r) r.isLt, hagz2 r h14, hz1_P r hr]
              have hz5_5 : z5.regs (uReg 5) = acc.length := by rw [hz5_P 5 (Or.inl (by decide)), hv5]
              have hz5_6 : z5.regs (uReg 6) = acc.foldl (fun a e => max a e.2.2) 0 := by rw [hz5_P 6 (Or.inl (by decide)), hv6]
              have hz5_11 : z5.regs (uReg 11) = w := by
                rw [hagz5 (uReg 11) (by decide), hagz4 (uReg 11) (by decide), hagz3 (uReg 11) (by decide), hz2_11]
              obtain ⟨z6, hbz6, hmz6, hiz6, hoz6, hrz6, hagz6, hexz6⟩ :=
                rAssign_execV (dst := 5) (e := .add (.reg 5) (.const 1)) hbz5 (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, hz5_5, max_le_iff]; and_intros <;> omega)
              have hrz6' : z6.regs (uReg 5) = acc.length + 1 := by rw [hrz6]; simp [RTerm.eval, hz5_5]
              have hz6_6 : z6.regs (uReg 6) = acc.foldl (fun a e => max a e.2.2) 0 := by rw [hagz6 6 (by decide), hz5_6]
              have hz6_11 : z6.regs (uReg 11) = w := by rw [hagz6 11 (by decide), hz5_11]
              obtain ⟨z7, hbz7, hmz7, hiz7, hoz7, hrz7, hagz7, hexz7⟩ :=
                rMax_execV (dst := 6) (e := .reg 11) hbz6 (by omega) (by simp [RTerm.depth])
                  (by simp [RTerm.maxVal]; exact hbz6.1 _)
              have hz7_11 : z7.regs (uReg 11) = w := by rw [hagz7 11 (by decide), hz6_11]
              have hz7_18 : z7.regs (uReg 18) = (acc.map fun e => e.2.2).sum := by
                rw [hagz7 18 (by decide), hagz6 18 (by decide), hz5_P 18 (Or.inr (Or.inl rfl)), hv18]
              obtain ⟨z8, hbz8, hmz8, hiz8, hoz8, hrz8, hagz8, hexz8⟩ :=
                rAssign_execV (dst := 18) (e := .add (.reg 18) (.reg 11)) hbz7 (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, hz7_18, hz7_11, max_le_iff]; exact ⟨⟨by omega, by omega⟩, hsum_add_V⟩)
              have hacc'_eq : acc' = acc ++ [(u, v, w)] := by dsimp only [acc']; simp [huv, hw_pos]
              have hmem_z8 : z8.mem =
                  memWrite (memWrite (memWrite stv.mem (outBase + 11 + 2 * nS + 3 * acc.length) u)
                    (outBase + 11 + 2 * nS + 3 * acc.length + 1) v)
                    (outBase + 11 + 2 * nS + 3 * acc.length + 2) w := by
                rw [hmz8, hmz7, hmz6, hmz5, hmz4, hmz3, hmz2, hmz1, ht2_mem]
                simp only [RTerm.eval, hz4_14, hz3_14, hrz2', hagz4 (uReg 11) (by decide),
                  hagz3 (uReg 11) (by decide), hagz3 (uReg 9) (by decide), hz2_7, hz2_9, hz2_11]
              refine ⟨z8, hbz8,
                ⟨hiz8.trans (hiz7.trans (hiz6.trans (hiz5.trans (hiz4.trans (hiz3.trans (hiz2.trans (hiz1.trans ht2_inp))))))),
                 hoz8.trans (hoz7.trans (hoz6.trans (hoz5.trans (hoz4.trans (hoz3.trans (hoz2.trans (hoz1.trans ht2_out))))))),
                 fun r hr => by
                   have h5 : r ≠ 5 := uReg_ne_of_val_ne (by rcases hr with h | rfl <;> (dsimp; omega))
                   have h6 : r ≠ 6 := uReg_ne_of_val_ne (by rcases hr with h | rfl <;> (dsimp; omega))
                   have h18 : r ≠ 18 := uReg_ne_of_val_ne (by rcases hr with h | rfl <;> (dsimp; omega))
                   have h10' : r.val ≤ 10 ∨ r = 18 ∨ r = 19 := by rcases hr with h | rfl; exact Or.inl (by omega); exact Or.inr (Or.inr rfl)
                   rw [hagz8 r h18, hagz7 r h6, hagz6 r h5, hz5_P r h10'],
                 by rw [hagz8 7 (by decide), hagz7 7 (by decide), hagz6 7 (by decide), hz5_P 7 (Or.inl (by decide)), hv7],
                 by rw [hagz8 8 (by decide), hagz7 8 (by decide), hagz6 8 (by decide), hz5_P 8 (Or.inl (by decide)), hv8],
                 by rw [hagz8 9 (by decide), hagz7 9 (by decide), hagz6 9 (by decide), hz5_P 9 (Or.inl (by decide)), hv9],
                 by rw [hagz8 10 (by decide), hagz7 10 (by decide), hagz6 10 (by decide), hz5_P 10 (Or.inl (by decide)), hv10],
                 by rw [hagz8 5 (by decide), hagz7 5 (by decide), hrz6', hacc'_eq]; simp,
                 by rw [hagz8 6 (by decide), hrz7, hz6_6, RTerm.eval, hz6_11, hacc'_eq]; simp [List.foldl_append],
                 by rw [hrz8, RTerm.eval, RTerm.eval, RTerm.eval, hz7_18, hz7_11, hacc'_eq]; simp,
                 fun k hk => ?_, fun addr haddr => ?_⟩,
                (hexz2.seq (hexz3.seq (hexz4.seq (hexz5.seq (hexz6.seq (hexz7.seq hexz8)))))).mono
                  (by simp [eBase, RTerm.steps]) le_rfl le_rfl⟩
              · rw [hmem_z8]
                by_cases hklt : k < acc.length
                · have hget_eq : acc'[k]'hk = acc[k]'hklt := by simp only [hacc'_eq]; rw [List.getElem_append_left hklt]
                  rw [hget_eq]
                  exact ⟨by rw [memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega),
                            memRead_memWrite_ne _ _ _ _ (by omega)]; exact (hacc_mem k hklt).1,
                         by rw [memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega),
                            memRead_memWrite_ne _ _ _ _ (by omega)]; exact (hacc_mem k hklt).2.1,
                         by rw [memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega),
                            memRead_memWrite_ne _ _ _ _ (by omega)]; exact (hacc_mem k hklt).2.2⟩
                · have hkeq : k = acc.length := by rw [hacc'_eq, List.length_append] at hk; simp at hk; omega
                  subst hkeq
                  have hget_eq : acc'[acc.length]'hk = (u, v, w) := by simp only [hacc'_eq]; rw [List.getElem_append_right le_rfl]; simp
                  rw [hget_eq]
                  exact ⟨by rw [memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_self],
                         by rw [memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_self],
                         by rw [memRead_memWrite_self]⟩
              · rw [hmem_z8, memRead_memWrite_ne _ _ _ _ (by omega),
                  memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega)])
            (fun hw_z z1 hbz1 hmz1 hiz1 hoz1 hagz1 => by
              have hw_eq0 : ¬ 0 < w := by
                simp only [RTerm.eval, hrt2_11] at hw_z; intro h
                change (if 0 < w then 1 else 0) = 0 at hw_z
                rw [ite_eq_left h] at hw_z; exact one_ne_zero hw_z
              have hacc'_eq : acc' = acc := by dsimp only [acc']; simp [hw_eq0]
              have hz1_P : ∀ r : UReg, r.val ≤ 10 ∨ r = 18 ∨ r = 19 → z1.regs (uReg r) = stv.regs (uReg r) :=
                fun r hr => by rw [hagz1 (uReg r) r.isLt, ht2_P r hr]
              refine ⟨z1, hbz1,
                ⟨hiz1.trans ht2_inp, hoz1.trans ht2_out,
                 fun r hr => hz1_P r (by rcases hr with h | rfl; exact Or.inl (by omega); exact Or.inr (Or.inr rfl)),
                 by rw [hz1_P 7 (Or.inl (by decide)), hv7], by rw [hz1_P 8 (Or.inl (by decide)), hv8],
                 by rw [hz1_P 9 (Or.inl (by decide)), hv9], by rw [hz1_P 10 (Or.inl (by decide)), hv10],
                 by rw [hz1_P 5 (Or.inl (by decide)), hacc'_eq, hv5],
                 by rw [hz1_P 6 (Or.inl (by decide)), hacc'_eq, hv6],
                 by rw [hz1_P 18 (Or.inr (Or.inl rfl)), hacc'_eq, hv18],
                 fun k hk => by rw [hmz1, ht2_mem]; simp only [hacc'_eq] at hk ⊢; exact hacc_mem k hk,
                 fun addr _ => by rw [hmz1, ht2_mem]⟩,
                (ExecV.skip hbz1).mono (by omega) le_rfl le_rfl⟩)
        exact ⟨t3, hbt3, hQt3, (hext2.seq hext3).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
      (fun huv_z t1 hbt1 hmt1 hit1 hot1 hagt1 => by
        have hnuv : ¬ u < v := by simp only [RTerm.eval, hv7, hv9] at huv_z; intro h; simp [h] at huv_z
        have hacc'_eq : acc' = acc := by dsimp only [acc']; simp [hnuv]
        refine ⟨t1, hbt1,
          ⟨hit1, hot1, fun r _ => hagt1 (uReg r) r.isLt,
           by rw [hagt1 (uReg 7) (by decide), hv7], by rw [hagt1 (uReg 8) (by decide), hv8],
           by rw [hagt1 (uReg 9) (by decide), hv9], by rw [hagt1 (uReg 10) (by decide), hv10],
           by rw [hagt1 (uReg 5) (by decide), hacc'_eq, hv5],
           by rw [hagt1 (uReg 6) (by decide), hacc'_eq, hv6],
           by rw [hagt1 (uReg 18) (by decide), hacc'_eq, hv18],
           fun k hk => by rw [hmt1]; simp only [hacc'_eq] at hk ⊢; exact hacc_mem k hk,
           fun addr _ => by rw [hmt1]⟩,
          (ExecV.skip hbt1).mono (by omega) le_rfl le_rfl⟩)
  exact ⟨zEnd, hbdz, hQz.1, hQz.2.1, hQz.2.2.1, hQz.2.2.2.1, hQz.2.2.2.2.1, hQz.2.2.2.2.2.1,
    hQz.2.2.2.2.2.2.1, hQz.2.2.2.2.2.2.2.1, hQz.2.2.2.2.2.2.2.2.1, hQz.2.2.2.2.2.2.2.2.2.1,
    hQz.2.2.2.2.2.2.2.2.2.2.1, hQz.2.2.2.2.2.2.2.2.2.2.2,
    hexz.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

private lemma rStageACoalesce_execV {nS nW outBase B V M : ℕ} {rawEdges : List (ℕ × ℕ × ℕ)} {s : RAMState 32}
    (hs : ValBounded s V M) (hlen : rawEdges.length = nW)
    (hB : ∀ e ∈ rawEdges, e.2.2 ≤ B)
    (hdisj : 4 + 2 * nS + 3 * nW ≤ outBase)
    (hM : outBase + 11 + 2 * nS + 3 * nS * nS < M)
    (hV1 : outBase + 11 + 2 * nS + 3 * nS * nS + 10 ≤ V)
    (hV2 : (nS * nS + 1) * (nW * B) + 10 ≤ V)
    (hr3 : s.regs (uReg 3) = nS) (hr4 : s.regs (uReg 4) = nW) (hr19 : s.regs (uReg 19) = outBase)
    (hedges : ∀ j (hj : j < nW),
      memRead s.mem (4 + (2 * nS + 3 * j)) = (rawEdges[j]'(by omega)).1 ∧
      memRead s.mem (4 + (2 * nS + 3 * j) + 1) = (rawEdges[j]'(by omega)).2.1 ∧
      memRead s.mem (4 + (2 * nS + 3 * j) + 2) = (rawEdges[j]'(by omega)).2.2) :
    let cw := sec8CoalesceWeights nS rawEdges
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val ≤ 4 ∨ r = 19 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      s'.regs (uReg 5) = cw.length ∧
      s'.regs (uReg 6) = cw.foldl (fun acc e => max acc e.2.2) 0 ∧
      s'.regs (uReg 18) = (cw.map fun e => e.2.2).sum ∧
      (∀ k (hk : k < cw.length),
        memRead s'.mem (outBase + 11 + 2 * nS + 3 * k) = (cw[k]'hk).1 ∧
        memRead s'.mem (outBase + 11 + 2 * nS + 3 * k + 1) = (cw[k]'hk).2.1 ∧
        memRead s'.mem (outBase + 11 + 2 * nS + 3 * k + 2) = (cw[k]'hk).2.2) ∧
      (∀ addr < outBase + 11 + 2 * nS, memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV rStageACoalesce s s' (50 * nS ^ 2 * nW + 90 * nS ^ 2 + 20 * nS + 20) V M := by
  intro cw
  obtain ⟨s1, hbd1, hm1, hi1, ho1, hr5_1, hag1, hex1⟩ :=
    rAssign_execV (dst := 5) (e := .const 0) hs (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
  rw [RTerm.eval] at hr5_1
  obtain ⟨s2, hbd2, hm2, hi2, ho2, hr6_2, hag2, hex2⟩ :=
    rAssign_execV (dst := 6) (e := .const 0) hbd1 (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
  rw [RTerm.eval] at hr6_2
  obtain ⟨s3, hbd3, hm3, hi3, ho3, hr18_3, hag3, hex3⟩ :=
    rAssign_execV (dst := 18) (e := .const 0) hbd2 (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
  rw [RTerm.eval] at hr18_3
  have hs3_5 : s3.regs (uReg 5) = 0 := by rw [hag3 5 (by decide), hag2 5 (by decide), hr5_1]
  have hs3_6 : s3.regs (uReg 6) = 0 := by rw [hag3 6 (by decide), hr6_2]
  have hs3_mem : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have hs3_inp : s3.inp = s.inp := hi3.trans (hi2.trans hi1)
  have hs3_out : s3.out = s.out := ho3.trans (ho2.trans ho1)
  have hs3_P : ∀ r : UReg, r.val ≤ 4 ∨ r = 19 → s3.regs (uReg r) = s.regs (uReg r) := fun r hr => by
    have h5 : r ≠ 5 := uReg_ne_of_val_ne (by rcases hr with h | rfl <;> (dsimp; omega))
    have h6 : r ≠ 6 := uReg_ne_of_val_ne (by rcases hr with h | rfl <;> (dsimp; omega))
    have h18 : r ≠ 18 := uReg_ne_of_val_ne (by rcases hr with h | rfl <;> (dsimp; omega))
    rw [hag3 r h18, hag2 r h6, hag1 r h5]
  let matchAcc (acc : List (ℕ × ℕ × ℕ)) (st : RAMState 32) : Prop :=
    st.inp = s.inp ∧ st.out = s.out ∧
    (∀ r : UReg, r.val ≤ 4 ∨ r = 19 → st.regs (uReg r) = s.regs (uReg r)) ∧
    st.regs (uReg 5) = acc.length ∧
    st.regs (uReg 6) = acc.foldl (fun a e => max a e.2.2) 0 ∧
    st.regs (uReg 18) = (acc.map fun e => e.2.2).sum ∧
    (∀ k (hk : k < acc.length),
      memRead st.mem (outBase + 11 + 2 * nS + 3 * k) = (acc[k]'hk).1 ∧
      memRead st.mem (outBase + 11 + 2 * nS + 3 * k + 1) = (acc[k]'hk).2.1 ∧
      memRead st.mem (outBase + 11 + 2 * nS + 3 * k + 2) = (acc[k]'hk).2.2) ∧
    (∀ addr < outBase + 11 + 2 * nS, memRead st.mem addr = memRead s.mem addr)
  obtain ⟨sEnd, hbdEnd, ⟨_, _, hiE, hoE, hPE, h5E, h6E, h18E, hWE, hME⟩, hexEnd⟩ :=
    rFor_execV (i := 7) (limReg := 8) (lim := .reg 3) (N := nS) (K := nS * (45 * nW + 75) + 10)
      (by decide) hbd3 (by omega) (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hbd3.1 _)
      (by rw [RTerm.eval, hs3_P 3 (Or.inl (by decide)), hr3])
      (inv := fun u st => st.regs (uReg 7) = u ∧ st.regs (uReg 8) = nS ∧ matchAcc (dwCoalescePrefix nS rawEdges u) st)
      (fun s0 _ hm0 hi0 ho0 h8 h7 hrest0 =>
        ⟨h7, h8, hi0.trans hs3_inp, ho0.trans hs3_out,
         fun r hr => by
           have h7' : r ≠ 7 := uReg_ne_of_val_ne (by rcases hr with h | rfl <;> (dsimp; omega))
           have h8' : r ≠ 8 := uReg_ne_of_val_ne (by rcases hr with h | rfl <;> (dsimp; omega))
           rw [hrest0 r h7' h8', hs3_P r hr],
         by rw [hrest0 5 (by decide) (by decide), hs3_5]; rfl,
         by rw [hrest0 6 (by decide) (by decide), hs3_6]; rfl,
         by rw [hrest0 18 (by decide) (by decide), hr18_3]; rfl,
         fun _ hk => by simp [dwCoalescePrefix] at hk,
         fun addr _ => by rw [hm0, hs3_mem]⟩)
      (fun u st hu hbdst ⟨hst7, hst8, hacc_u⟩ => by
        refine ⟨hst7, hst8, ?_⟩
        obtain ⟨stvEnd, hbdvEnd, ⟨hvE7, hvE8, _, _, hacc_vEnd⟩, hexvEnd⟩ :=
          rFor_execV (i := 9) (limReg := 10) (lim := .reg 3) (N := nS) (K := 45 * nW + 70)
            (by decide) hbdst (by omega) (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hbdst.1 _)
            (by rw [RTerm.eval, hacc_u.2.2.1 3 (Or.inl (by decide)), hr3])
            (inv := fun v stv =>
              stv.regs (uReg 7) = u ∧ stv.regs (uReg 8) = nS ∧ stv.regs (uReg 9) = v ∧ stv.regs (uReg 10) = nS ∧
              matchAcc (dwCoalescePrefix nS rawEdges u ++ dwCoalesceRow rawEdges u v) stv)
            (fun s0 _ hm0 hi0 ho0 h10 h9 hrest0 =>
              ⟨by rw [hrest0 7 (by decide) (by decide), hst7], by rw [hrest0 8 (by decide) (by decide), hst8], h9, h10,
               hi0.trans hacc_u.1, ho0.trans hacc_u.2.1,
               fun r hr => by
                 have h9' : r ≠ 9 := uReg_ne_of_val_ne (by rcases hr with h | rfl <;> (dsimp; omega))
                 have h10' : r ≠ 10 := uReg_ne_of_val_ne (by rcases hr with h | rfl <;> (dsimp; omega))
                 rw [hrest0 r h9' h10', hacc_u.2.2.1 r hr],
               by rw [hrest0 5 (by decide) (by decide), hacc_u.2.2.2.1]; simp [dwCoalesceRow],
               by rw [hrest0 6 (by decide) (by decide), hacc_u.2.2.2.2.1]; simp [dwCoalesceRow],
               by rw [hrest0 18 (by decide) (by decide), hacc_u.2.2.2.2.2.1]; simp [dwCoalesceRow],
               fun k hk => by simp only [dwCoalesceRow, List.range_zero, List.filter_nil, List.filterMap_nil, List.append_nil] at hk ⊢
                              rw [hm0]; exact hacc_u.2.2.2.2.2.2.1 k hk,
               fun addr haddr => by rw [hm0]; exact hacc_u.2.2.2.2.2.2.2 addr haddr⟩)
            (fun v stv hv hbdv ⟨hv7, hv8, hv9, hv10, hacc_v⟩ => by
              refine ⟨hv9, hv10, ?_⟩
              let accV := dwCoalescePrefix nS rawEdges u ++ dwCoalesceRow rawEdges u v
              have haccV_len : accV.length < nS * nS := by
                have h1 := dwCoalescePrefix_length_le nS rawEdges u
                have h2 := dwCoalesceRow_length_le rawEdges u v
                have h3 : accV.length ≤ u * nS + v := by dsimp only [accV]; rw [List.length_append]; omega
                have h4 : u * nS + v < (u + 1) * nS := by nlinarith
                have h5 : (u + 1) * nS ≤ nS * nS := Nat.mul_le_mul_right nS (by omega); omega
              have haccV_w : ∀ e ∈ accV, e.2.2 ≤ nW * B := fun e he => by
                rw [List.mem_append] at he; rcases he with h1 | h2
                · simpa [hlen] using dwCoalescePrefix_weight_le nS B rawEdges hB u e h1
                · simpa [hlen] using dwCoalesceRow_weight_le rawEdges u B hB v e h2
              obtain ⟨zEnd, hbdz, hzi, hzo, hzP, hz7, hz8, hz9, hz10, hz5, hz6, hz18, hzW, hzM, hexz⟩ :=
                rStageACoalescePairStep_execV hbdv hlen hB haccV_w hdisj haccV_len hM hV1 hV2
                  (by rw [hacc_v.2.2.1 3 (Or.inl (by decide)), hr3])
                  (by rw [hacc_v.2.2.1 4 (Or.inl (by decide)), hr4])
                  (by rw [hacc_v.2.2.1 19 (Or.inr rfl), hr19])
                  hacc_v.2.2.2.1 hacc_v.2.2.2.2.1 hacc_v.2.2.2.2.2.1 hv7 hv8 hv9 hv10
                  (fun j hj => by
                    rw [hacc_v.2.2.2.2.2.2.2 _ (by omega), hacc_v.2.2.2.2.2.2.2 _ (by omega),
                      hacc_v.2.2.2.2.2.2.2 _ (by omega)]
                    exact hedges j hj)
                  hacc_v.2.2.2.2.2.2.1
              have hacc_eq : dwCoalescePrefix nS rawEdges u ++ dwCoalesceRow rawEdges u (v + 1) =
                  accV ++ if u < v ∧ 0 < (rawEdges.filter fun e => decide ((e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u))).foldl
                      (fun a e => a + e.2.2) 0
                    then [(u, v, (rawEdges.filter fun e => decide ((e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u))).foldl
                      (fun a e => a + e.2.2) 0)]
                    else [] := by dsimp only [accV]; rw [dwCoalesceRow_succ, List.append_assoc]
              refine ⟨zEnd, hbdz, hz9, hz10, hexz, fun stNext hmN hiN hoN hr9N hagN => ?_⟩
              refine ⟨by rw [hagN 7 (by decide), hz7], by rw [hagN 8 (by decide), hz8], hr9N,
                by rw [hagN 10 (by decide), hz10], hiN.trans (hzi.trans hacc_v.1), hoN.trans (hzo.trans hacc_v.2.1),
                fun r hr => by
                  have h9' : r ≠ 9 := uReg_ne_of_val_ne (by rcases hr with h | rfl <;> (dsimp; omega))
                  rw [hagN r h9', hzP r hr, hacc_v.2.2.1 r hr],
                by rw [hagN 5 (by decide), hacc_eq]; exact hz5,
                by rw [hagN 6 (by decide), hacc_eq]; exact hz6,
                by rw [hagN 18 (by decide), hacc_eq]; exact hz18,
                fun k hk => by rw [hmN]; simp only [hacc_eq] at hk ⊢; exact hzW k hk,
                fun addr haddr => by rw [hmN, hzM addr haddr]; exact hacc_v.2.2.2.2.2.2.2 addr haddr⟩)
        refine ⟨stvEnd, hbdvEnd, hvE7, hvE8, hexvEnd.mono (by
          simp only [RTerm.steps]
          have : nS * (45 * nW + 70 + 4) ≤ nS * (45 * nW + 75) := Nat.mul_le_mul_left nS (by omega)
          omega) le_rfl le_rfl,
          fun stNext hmN hiN hoN hr7N hagN => ?_⟩
        refine ⟨hr7N, by rw [hagN 8 (by decide), hvE8], hiN.trans hacc_vEnd.1, hoN.trans hacc_vEnd.2.1,
          fun r hr => by
            have h7' : r ≠ 7 := uReg_ne_of_val_ne (by rcases hr with h | rfl <;> (dsimp; omega))
            rw [hagN r h7', hacc_vEnd.2.2.1 r hr],
          by rw [hagN 5 (by decide), dwCoalescePrefix_succ]; exact hacc_vEnd.2.2.2.1,
          by rw [hagN 6 (by decide), dwCoalescePrefix_succ]; exact hacc_vEnd.2.2.2.2.1,
          by rw [hagN 18 (by decide), dwCoalescePrefix_succ]; exact hacc_vEnd.2.2.2.2.2.1,
          fun k hk => by rw [hmN]; simp only [dwCoalescePrefix_succ] at hk ⊢; exact hacc_vEnd.2.2.2.2.2.2.1 k hk,
          fun addr haddr => by rw [hmN]; exact hacc_vEnd.2.2.2.2.2.2.2 addr haddr⟩)
  refine ⟨sEnd, hbdEnd, hiE, hoE, hPE, h5E, h6E, h18E, hWE, hME,
    (hex1.seq (hex2.seq (hex3.seq hexEnd))).mono ?_ le_rfl le_rfl⟩
  simp only [RTerm.steps]
  have hmul : nS * (nS * (45 * nW + 75) + 10 + 4) = 45 * (nS ^ 2 * nW) + 75 * nS ^ 2 + 14 * nS := by ring
  have h50 : 50 * nS ^ 2 * nW = 50 * (nS ^ 2 * nW) := by ring
  omega

/-! #### Phase A4: Polynomial Cap Checks (`rStageACapsCheck`) -/

private lemma assertZero_lt_three (a b c d e f : ℕ) :
    (if (if c < f then 1 else 0) = 0 then
      (if (if b < e then 1 else 0) = 0 then (if (if a < d then 1 else 0) = 0 then 1 else 0) else 0)
     else 0) = if d ≤ a ∧ e ≤ b ∧ f ≤ c then 1 else 0 := by
  by_cases h1 : d ≤ a <;> by_cases h2 : e ≤ b <;> by_cases h3 : f ≤ c <;>
  simp only [h1, h2, h3, and_self, and_true, and_false, ↓reduceIte] <;>
  split_ifs <;> omega

private def rStageACapsCheck (C_w D_w C_ab D_ab : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign 7 (.add (.add (.reg 3) (.reg 4)) (.const 1)),
    rPowMul 7 8 9 10 C_w D_w,
    rAssign 11 (.reg 6),
    rMax 11 (.const 1),
    rAssertZero 2 (.lt (.reg 8) (.reg 11)),
    rAssign 7 (.add (.reg 3) (.const 1)),
    rPowMul 7 8 9 10 C_ab D_ab,
    rAssign 11 (.load (.const 2)),
    rAssertZero 2 (.lt (.reg 8) (.reg 11)),
    rAssign 12 (.load (.const 3)),
    rAssertZero 2 (.lt (.reg 8) (.reg 12))
  ]

private lemma rStageACapsCheck_execV {C_w D_w C_ab D_ab nS nW w_max0 aZ bZ V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (hV1 : nS + nW + D_w + D_ab + 10 ≤ V)
    (hV2 : C_w * (nS + nW + 1) ^ D_w + 1 ≤ V)
    (hV3 : C_ab * (nS + 1) ^ D_ab + 1 ≤ V)
    (hr2 : s.regs (uReg 2) = 1) (hr3 : s.regs (uReg 3) = nS)
    (hr4 : s.regs (uReg 4) = nW) (hr6 : s.regs (uReg 6) = w_max0)
    (haZ : memRead s.mem 2 = aZ) (hbZ : memRead s.mem 3 = bZ) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 18 ∨ r = 19 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      s'.regs (uReg 2) =
        (if max 1 w_max0 ≤ C_w * (nS + nW + 1) ^ D_w ∧
            aZ ≤ C_ab * (nS + 1) ^ D_ab ∧
            bZ ≤ C_ab * (nS + 1) ^ D_ab then 1 else 0) ∧
      ExecV (rStageACapsCheck C_w D_w C_ab D_ab) s s' (10 * D_w + 10 * D_ab + 80) V M := by
  have hkeep : ∀ r : UReg, r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 18 ∨ r = 19 →
      r ≠ 2 ∧ r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 := fun r hr => by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr7_1, hag1, hx1⟩ :=
    rAssign_execV (dst := 7) (e := .add (.add (.reg 3) (.reg 4)) (.const 1)) hs (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hr3, hr4, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, hr3, hr4] at hr7_1
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr8_2, hag2, hx2⟩ :=
    rPowMul_execV (rBase := 7) (rAcc := 8) (rIdx := 9) (rLim := 10) (C := C_w) (D := D_w)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hb1 (by omega) (by omega) (by omega) hr7_1
  have hs2_6 : s2.regs (uReg 6) = w_max0 := by rw [hag2 6 (by decide) (by decide) (by decide), hag1 6 (by decide), hr6]
  obtain ⟨s3, hb3, hm3, hi3, ho3, hr11_3, hag3, hx3⟩ :=
    rAssign_execV (dst := 11) (e := .reg 6) hb2 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hb2.1 _)
  simp only [RTerm.eval, hs2_6] at hr11_3
  obtain ⟨s4, hb4, hm4, hi4, ho4, hr11_4, hag4, hx4⟩ :=
    rMax_execV (dst := 11) (e := .const 1) hb3 (by omega) (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
  simp only [RTerm.eval, hr11_3, Nat.max_comm w_max0 1] at hr11_4
  have hs4_2 : s4.regs (uReg 2) = 1 := by
    rw [hag4 2 (by decide), hag3 2 (by decide), hag2 2 (by decide) (by decide) (by decide), hag1 2 (by decide), hr2]
  have hs4_8 : s4.regs (uReg 8) = C_w * (nS + nW + 1) ^ D_w := by
    rw [hag4 8 (by decide), hag3 8 (by decide), hr8_2]
  obtain ⟨s5, hb5, hm5, hi5, ho5, hr2_5, hag5, hx5⟩ :=
    rAssertZero_execV (rOk := 2) (cond := .lt (.reg 8) (.reg 11)) hb4 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hb4.1 _, hb4.1 _⟩, ?_⟩; split_ifs <;> omega)
  have hs5_3 : s5.regs (uReg 3) = nS := by
    rw [hag5 3 (by decide), hag4 3 (by decide), hag3 3 (by decide), hag2 3 (by decide) (by decide) (by decide), hag1 3 (by decide), hr3]
  obtain ⟨s6, hb6, hm6, hi6, ho6, hr7_6, hag6, hx6⟩ :=
    rAssign_execV (dst := 7) (e := .add (.reg 3) (.const 1)) hb5 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs5_3, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, hs5_3] at hr7_6
  obtain ⟨s7, hb7, hm7, hi7, ho7, hr8_7, hag7, hx7⟩ :=
    rPowMul_execV (rBase := 7) (rAcc := 8) (rIdx := 9) (rLim := 10) (C := C_ab) (D := D_ab)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hb6 (by omega) (by omega) (by omega) hr7_6
  have hmem7 : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  obtain ⟨s8, hb8, hm8, hi8, ho8, hr11_8, hag8, hx8⟩ :=
    rAssign_execV (dst := 11) (e := .load (.const 2)) hb7 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hb7.memRead_le _⟩)
  have hr11_8' : s8.regs (uReg 11) = aZ := by rw [hr11_8, RTerm.eval, RTerm.eval, hmem7, haZ]
  have hs8_8 : s8.regs (uReg 8) = C_ab * (nS + 1) ^ D_ab := by rw [hag8 8 (by decide), hr8_7]
  have hs8_2 : s8.regs (uReg 2) = s5.regs (uReg 2) := by
    rw [hag8 2 (by decide), hag7 2 (by decide) (by decide) (by decide), hag6 2 (by decide)]
  obtain ⟨s9, hb9, hm9, hi9, ho9, hr2_9, hag9, hx9⟩ :=
    rAssertZero_execV (rOk := 2) (cond := .lt (.reg 8) (.reg 11)) hb8 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hb8.1 _, hb8.1 _⟩, ?_⟩; split_ifs <;> omega)
  have hmem9 : s9.mem = s.mem := hm9.trans (hm8.trans hmem7)
  obtain ⟨s10, hb10, hm10, hi10, ho10, hr12_10, hag10, hx10⟩ :=
    rAssign_execV (dst := 12) (e := .load (.const 3)) hb9 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hb9.memRead_le _⟩)
  have hr12_10' : s10.regs (uReg 12) = bZ := by rw [hr12_10, RTerm.eval, RTerm.eval, hmem9, hbZ]
  have hs10_8 : s10.regs (uReg 8) = C_ab * (nS + 1) ^ D_ab := by rw [hag10 8 (by decide), hag9 8 (by decide), hs8_8]
  have hs10_2 : s10.regs (uReg 2) = s9.regs (uReg 2) := by rw [hag10 2 (by decide)]
  obtain ⟨s11, hb11, hm11, hi11, ho11, hr2_11, hag11, hx11⟩ :=
    rAssertZero_execV (rOk := 2) (cond := .lt (.reg 8) (.reg 12)) hb10 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hb10.1 _, hb10.1 _⟩, ?_⟩; split_ifs <;> omega)
  refine ⟨s11, hb11, hm11.trans (hm10.trans hmem9),
    hi11.trans (hi10.trans (hi9.trans (hi8.trans (hi7.trans (hi6.trans (hi5.trans (hi4.trans (hi3.trans (hi2.trans hi1))))))))),
    ho11.trans (ho10.trans (ho9.trans (ho8.trans (ho7.trans (ho6.trans (ho5.trans (ho4.trans (ho3.trans (ho2.trans ho1))))))))),
    fun r hr => by
      obtain ⟨h2, h7, h8, h9, h10, h11, h12⟩ := hkeep r hr
      rw [hag11 r h2, hag10 r h12, hag9 r h2, hag8 r h11, hag7 r h8 h9 h10, hag6 r h7,
        hag5 r h2, hag4 r h11, hag3 r h11, hag2 r h8 h9 h10, hag1 r h7],
    ?_,
    (hx1.seq (hx2.seq (hx3.seq (hx4.seq (hx5.seq (hx6.seq (hx7.seq (hx8.seq (hx9.seq (hx10.seq hx11)))))))))).mono
      (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩
  rw [hr2_11, hs10_2, hr2_9, hs8_2, hr2_5, hs4_2]
  simp only [RTerm.eval, hs10_8, hr12_10', hs8_8, hr11_8', hs4_8, hr11_4]
  exact assertZero_lt_three _ _ _ _ _ _

/-! #### Phase A5: Parameters & 11-Word Header Writer (`rStageAParamsAndHeader`) -/

private def rStageAComputeQTH (params : DWCompileParams) : RAMProg 32 :=
  rSeq [
    rAssign 7 (.add (.const 12) (.reg 6)),
    rAssign 8 (.mul (.reg 3) (.sub (.mul (.const 12) (.reg 7)) (.const 11))),
    rAssign 9 (.add (.add (.reg 8) (.reg 18)) (.const 2)),
    rLog2 9 10 11,
    rAssign 9 (.add (.mul (.const params.c_t) (.add (.reg 11) (.const 1))) (.const params.c_t0)),
    rMax 9 (.const 12),
    rAssign 10 (.mul (.const 2) (.div (.mul (.const params.c_h_num) (.add (.mul (.const 8) (.reg 9)) (.const 2)))
      (.const (2 * params.c_h_den))))
  ]

private def rStageAComputeCounts : RAMProg 32 :=
  rSeq [
    rAssign 11 (.add (.mul (.reg 3) (.sub (.mul (.const 12) (.reg 7)) (.const 12))) (.reg 18)),
    rAssign 12 (.add (.mul (.sub (.mul (.const 12) (.reg 7)) (.const 13)) (.add (.mul (.const 8) (.reg 9)) (.const 3)))
      (.add (.add (.mul (.const 8) (.reg 9)) (.const 2)) (.mul (.const 2) (.reg 10)))),
    rAssign 13 (.add (.add (.mul (.const 8) (.reg 9)) (.const 2)) (.mul (.const 3) (.reg 10))),
    rAssign 12 (.add (.mul (.reg 3) (.reg 12)) (.mul (.reg 18) (.reg 13))),
    rAssign 13 (.add (.reg 8) (.mul (.const 4) (.reg 12))),
    rAssign 14 (.load (.const 2)),
    rAssign 15 (.load (.const 3)),
    rAssign 16 (.add (.mul (.add (.mul (.const 3) (.reg 7)) (.const 1)) (.mul (.const 2) (.reg 3))) (.reg 7)),
    rAssign 16 (.add (.reg 13) (.mul (.add (.mul (.const 20) (.reg 9)) (.const 1)) (.reg 16))),
    rAssign 16 (.add (.add (.add (.reg 16) (.const 7)) (.reg 14)) (.reg 15))
  ]

private def rStageAWriteHeader : RAMProg 32 :=
  rSeq [
    rStore (.reg 19) (.reg 3),
    rStore (.add (.reg 19) (.const 1)) (.reg 5),
    rStore (.add (.reg 19) (.const 2)) (.reg 7),
    rStore (.add (.reg 19) (.const 3)) (.reg 9),
    rStore (.add (.reg 19) (.const 4)) (.reg 10),
    rStore (.add (.reg 19) (.const 5)) (.reg 14),
    rStore (.add (.reg 19) (.const 6)) (.reg 15),
    rStore (.add (.reg 19) (.const 7)) (.reg 8),
    rStore (.add (.reg 19) (.const 8)) (.reg 18),
    rStore (.add (.reg 19) (.const 9)) (.reg 11),
    rStore (.add (.reg 19) (.const 10)) (.reg 13),
    rAssign 18 (.reg 16),
    rAssign 20 (.add (.const 11) (.add (.mul (.const 2) (.reg 3)) (.mul (.const 3) (.reg 5))))
  ]

private def rStageAParamsAndHeader (params : DWCompileParams) : RAMProg 32 :=
  rSeq [rStageAComputeQTH params, rStageAComputeCounts, rStageAWriteHeader]

private lemma rStageAComputeQTH_execV {params : DWCompileParams}
    {nS w_max0 K_tot V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (h1nS : 1 ≤ nS)
    (hr3 : s.regs (uReg 3) = nS) (hr6 : s.regs (uReg 6) = w_max0) (hr18 : s.regs (uReg 18) = K_tot)
    (hV :
      let q := 12 + w_max0
      let N := nS * tileSize q
      let t := dwParamT params N K_tot
      N + K_tot + 8 * t + params.c_t + params.c_t0 + params.c_h_num * (8 * t + 2) + 2 * params.c_h_den + 20 ≤ V) :
    let q := 12 + w_max0
    let N := nS * tileSize q
    let t := dwParamT params N K_tot
    let h := dwParamH params t
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 7) = q ∧ s'.regs (uReg 8) = N ∧ s'.regs (uReg 9) = t ∧ s'.regs (uReg 10) = h ∧
      (∀ r : UReg, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV (rStageAComputeQTH params) s s' (12 * (Nat.log2 (N + K_tot + 2) + 1) + 55) V M := by
  intro q N t h
  change N + K_tot + 8 * t + params.c_t + params.c_t0 + params.c_h_num * (8 * t + 2) + 2 * params.c_h_den + 20 ≤ V at hV
  have hq12 : 12 ≤ q := by dsimp [q]; omega
  have ht12 : 12 ≤ t := dwParamT_ge_twelve params N K_tot
  have hh_le : 3 * h ≤ t - 2 := three_mul_dwParamH_le params ht12
  have hnS_N : nS ≤ N := by
    have : nS * 1 ≤ nS * (12 * q - 11) := Nat.mul_le_mul_left _ (by omega)
    dsimp [N, tileSize] at *; omega
  have h12q_N : 12 * q ≤ N + 11 := by
    have : 1 * (12 * q - 11) ≤ nS * (12 * q - 11) := Nat.mul_le_mul_right _ h1nS
    dsimp [N, tileSize] at *; omega
  have hlog_le : Nat.log2 (N + K_tot + 2) ≤ N + K_tot + 2 := nat_log2_le_self _
  have hct_t : params.c_t * (Nat.log2 (N + K_tot + 2) + 1) + params.c_t0 ≤ t := le_max_right 12 _
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr7_1, hag1, hx1⟩ :=
    rAssign_execV (dst := 7) (e := .add (.const 12) (.reg 6)) hs (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hr6, max_le_iff]; and_intros <;> omega)
  have hr7_1' : s1.regs (uReg 7) = q := by rw [hr7_1]; simp [RTerm.eval, hr6, q]
  have hs1_3 : s1.regs (uReg 3) = nS := by rw [hag1 3 (by decide), hr3]
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr8_2, hag2, hx2⟩ :=
    rAssign_execV (dst := 8) (e := .mul (.reg 3) (.sub (.mul (.const 12) (.reg 7)) (.const 11))) hb1 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs1_3, hr7_1', max_le_iff]; and_intros <;> (dsimp [N, tileSize] at *; omega))
  have hr8_2' : s2.regs (uReg 8) = N := by rw [hr8_2]; simp [RTerm.eval, hs1_3, hr7_1', N, tileSize]
  have hs2_18 : s2.regs (uReg 18) = K_tot := by rw [hag2 18 (by decide), hag1 18 (by decide), hr18]
  obtain ⟨s3, hb3, hm3, hi3, ho3, hr9_3, hag3, hx3⟩ :=
    rAssign_execV (dst := 9) (e := .add (.add (.reg 8) (.reg 18)) (.const 2)) hb2 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hr8_2', hs2_18, max_le_iff]; and_intros <;> omega)
  have hr9_3' : s3.regs (uReg 9) = N + K_tot + 2 := by rw [hr9_3]; simp [RTerm.eval, hr8_2', hs2_18]
  obtain ⟨s4, hb4, hm4, hi4, ho4, hr11_4, hag4, hx4⟩ :=
    rLog2_execV (rIn := 9) (rTmp := 10) (rOut := 11) (by decide) hb3 (by omega) hr9_3'
  obtain ⟨s5, hb5, hm5, hi5, ho5, hr9_5, hag5, hx5⟩ :=
    rAssign_execV (dst := 9) (e := .add (.mul (.const params.c_t) (.add (.reg 11) (.const 1))) (.const params.c_t0))
      hb4 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hr11_4, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, hr11_4] at hr9_5
  obtain ⟨s6, hb6, hm6, hi6, ho6, hr9_6, hag6, hx6⟩ :=
    rMax_execV (dst := 9) (e := .const 12) hb5 (by omega) (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
  have hr9_6' : s6.regs (uReg 9) = t := by rw [hr9_6, RTerm.eval, hr9_5, Nat.max_comm]; rfl
  have hdivH_le : params.c_h_num * (8 * t + 2) / (2 * params.c_h_den) ≤ h := by dsimp [h, dwParamH]; omega
  obtain ⟨s7, hb7, hm7, hi7, ho7, hr10_7, hag7, hx7⟩ :=
    rAssign_execV (dst := 10)
      (e := .mul (.const 2) (.div (.mul (.const params.c_h_num) (.add (.mul (.const 8) (.reg 9)) (.const 2))) (.const (2 * params.c_h_den))))
      hb6 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hr9_6', max_le_iff]
          have hchn : params.c_h_num ≤ params.c_h_num * (8 * t + 2) := Nat.le_mul_of_pos_right _ (by omega)
          and_intros <;> (try exact (Nat.div_le_self _ _).trans (by omega)) <;> omega)
  have hr10_7' : s7.regs (uReg 10) = h := by rw [hr10_7]; simp [RTerm.eval, hr9_6', h, dwParamH]
  refine ⟨s7, hb7,
    by rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1],
    by rw [hi7, hi6, hi5, hi4, hi3, hi2, hi1],
    by rw [ho7, ho6, ho5, ho4, ho3, ho2, ho1],
    by rw [hag7 7 (by decide), hag6 7 (by decide), hag5 7 (by decide), hag4 7 (by decide) (by decide), hag3 7 (by decide), hag2 7 (by decide), hr7_1'],
    by rw [hag7 8 (by decide), hag6 8 (by decide), hag5 8 (by decide), hag4 8 (by decide) (by decide), hag3 8 (by decide), hr8_2'],
    by rw [hag7 9 (by decide), hr9_6'],
    hr10_7',
    fun r h7 h8 h9 h10 h11 => by
      rw [hag7 r h10, hag6 r h9, hag5 r h9, hag4 r h10 h11, hag3 r h9, hag2 r h8, hag1 r h7],
    (hx1.seq (hx2.seq (hx3.seq (hx4.seq (hx5.seq (hx6.seq hx7)))))).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

private lemma rStageAComputeCounts_execV {nS q N t h K_tot aZ bZ V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (h1nS : 1 ≤ nS) (hq12 : 12 ≤ q) (ht12 : 12 ≤ t) (_hh_le : 3 * h ≤ t - 2)
    (hN_eq : N = nS * tileSize q)
    (hr3 : s.regs (uReg 3) = nS) (hr7 : s.regs (uReg 7) = q) (hr8 : s.regs (uReg 8) = N)
    (hr9 : s.regs (uReg 9) = t) (hr10 : s.regs (uReg 10) = h) (hr18 : s.regs (uReg 18) = K_tot)
    (haZ : memRead s.mem 2 = aZ) (hbZ : memRead s.mem 3 = bZ)
    (hV :
      let td := nS * ((12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h)) + K_tot * (8 * t + 2 + 3 * h)
      let numSites := N + 4 * td
      let bOut := dwEmbedBudget nS q t numSites aZ bZ
      bOut + N + K_tot + 20 ≤ V) :
    let numWires := nS * (12 * q - 12) + K_tot
    let td := nS * ((12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h)) + K_tot * (8 * t + 2 + 3 * h)
    let numSites := N + 4 * td
    let bOut := dwEmbedBudget nS q t numSites aZ bZ
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 11) = numWires ∧ s'.regs (uReg 13) = numSites ∧
      s'.regs (uReg 14) = aZ ∧ s'.regs (uReg 15) = bZ ∧ s'.regs (uReg 16) = bOut ∧
      (∀ r : UReg, r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 → r ≠ 16 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV rStageAComputeCounts s s' 95 V M := by
  intro numWires td numSites bOut
  change bOut + N + K_tot + 20 ≤ V at hV
  have hnumSites_bOut : numSites ≤ bOut := by dsimp [bOut, dwEmbedBudget]; omega
  have hN_numSites : N ≤ numSites := by dsimp [numSites]; omega
  have hnS_N : nS ≤ N := by
    have : nS * 1 ≤ nS * (12 * q - 11) := Nat.mul_le_mul_left _ (by omega)
    rw [hN_eq]; unfold tileSize; omega
  have h2nS_c : 2 * nS ≤ (3 * q + 1) * (2 * nS) := Nat.le_mul_of_pos_left _ (by omega)
  have h3q1_c : 3 * q + 1 ≤ (3 * q + 1) * (2 * nS) := Nat.le_mul_of_pos_right _ (by omega)
  have h12q_N : 12 * q ≤ N + 11 := by
    have : 1 * (12 * q - 11) ≤ nS * (12 * q - 11) := Nat.mul_le_mul_right _ h1nS
    rw [hN_eq]; unfold tileSize; omega
  have htd_numSites : 4 * td ≤ numSites := by dsimp [numSites]; omega
  have hnumWires_td : numWires ≤ td := by
    have h1 : 12 * q - 12 ≤ (12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h) := by
      have : (12 * q - 13) * 1 ≤ (12 * q - 13) * (8 * t + 3) := Nat.mul_le_mul_left _ (by omega); omega
    have h2 : nS * (12 * q - 12) ≤ nS * ((12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h)) := Nat.mul_le_mul_left _ h1
    have h3 : K_tot * 1 ≤ K_tot * (8 * t + 2 + 3 * h) := Nat.mul_le_mul_left _ (by omega)
    dsimp [numWires, td]; omega
  have ha1_le_td : (12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h) ≤ td := by
    have : 1 * ((12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h)) ≤ nS * _ := Nat.mul_le_mul_right _ h1nS
    dsimp [td]; omega
  have ht_bOut : 20 * t + 1 ≤ bOut := by
    have h1 : 1 ≤ (3 * q + 1) * (2 * nS) + q := by omega
    have h2 : (20 * t + 1) * 1 ≤ (20 * t + 1) * ((3 * q + 1) * (2 * nS) + q) := Nat.mul_le_mul_left _ h1
    dsimp [bOut, dwEmbedBudget]; omega
  have hcoarse_bOut : (3 * q + 1) * (2 * nS) + q ≤ bOut := by
    have h1 : 1 * ((3 * q + 1) * (2 * nS) + q) ≤ (20 * t + 1) * ((3 * q + 1) * (2 * nS) + q) := Nat.mul_le_mul_right _ (by omega)
    dsimp [bOut, dwEmbedBudget]; omega
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr11_1, hag1, hx1⟩ :=
    rAssign_execV (dst := 11) (e := .add (.mul (.reg 3) (.sub (.mul (.const 12) (.reg 7)) (.const 12))) (.reg 18))
      hs (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hr3, hr7, hr18, max_le_iff]; and_intros <;> (dsimp [numWires] at *; omega))
  have hr11_1' : s1.regs (uReg 11) = numWires := by rw [hr11_1]; simp [RTerm.eval, hr3, hr7, hr18, numWires]
  have hs1_7 : s1.regs (uReg 7) = q := by rw [hag1 7 (by decide), hr7]
  have hs1_9 : s1.regs (uReg 9) = t := by rw [hag1 9 (by decide), hr9]
  have hs1_10 : s1.regs (uReg 10) = h := by rw [hag1 10 (by decide), hr10]
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr12_2, hag2, hx2⟩ :=
    rAssign_execV (dst := 12)
      (e := .add (.mul (.sub (.mul (.const 12) (.reg 7)) (.const 13)) (.add (.mul (.const 8) (.reg 9)) (.const 3)))
        (.add (.add (.mul (.const 8) (.reg 9)) (.const 2)) (.mul (.const 2) (.reg 10))))
      hb1 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs1_7, hs1_9, hs1_10, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, hs1_7, hs1_9, hs1_10] at hr12_2
  have hs2_9 : s2.regs (uReg 9) = t := by rw [hag2 9 (by decide), hs1_9]
  have hs2_10 : s2.regs (uReg 10) = h := by rw [hag2 10 (by decide), hs1_10]
  obtain ⟨s3, hb3, hm3, hi3, ho3, hr13_3, hag3, hx3⟩ :=
    rAssign_execV (dst := 13) (e := .add (.add (.mul (.const 8) (.reg 9)) (.const 2)) (.mul (.const 3) (.reg 10)))
      hb2 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs2_9, hs2_10, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, hs2_9, hs2_10] at hr13_3
  have hs3_3 : s3.regs (uReg 3) = nS := by rw [hag3 3 (by decide), hag2 3 (by decide), hag1 3 (by decide), hr3]
  have hs3_12 : s3.regs (uReg 12) = (12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h) := by rw [hag3 12 (by decide), hr12_2]
  have hs3_18 : s3.regs (uReg 18) = K_tot := by rw [hag3 18 (by decide), hag2 18 (by decide), hag1 18 (by decide), hr18]
  obtain ⟨s4, hb4, hm4, hi4, ho4, hr12_4, hag4, hx4⟩ :=
    rAssign_execV (dst := 12) (e := .add (.mul (.reg 3) (.reg 12)) (.mul (.reg 18) (.reg 13)))
      hb3 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs3_3, hs3_12, hs3_18, hr13_3, max_le_iff]
          and_intros <;> (dsimp [td] at *; omega))
  have hr12_4' : s4.regs (uReg 12) = td := by rw [hr12_4]; simp [RTerm.eval, hs3_3, hs3_12, hs3_18, hr13_3, td]
  have hs4_8 : s4.regs (uReg 8) = N := by
    rw [hag4 8 (by decide), hag3 8 (by decide), hag2 8 (by decide), hag1 8 (by decide), hr8]
  obtain ⟨s5, hb5, hm5, hi5, ho5, hr13_5, hag5, hx5⟩ :=
    rAssign_execV (dst := 13) (e := .add (.reg 8) (.mul (.const 4) (.reg 12))) hb4 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs4_8, hr12_4', max_le_iff]; and_intros <;> (dsimp [numSites] at *; omega))
  have hr13_5' : s5.regs (uReg 13) = numSites := by rw [hr13_5]; simp [RTerm.eval, hs4_8, hr12_4', numSites]
  have hmem5 : s5.mem = s.mem := by rw [hm5, hm4, hm3, hm2, hm1]
  obtain ⟨s6, hb6, hm6, hi6, ho6, hr14_6, hag6, hx6⟩ :=
    rAssign_execV (dst := 14) (e := .load (.const 2)) hb5 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hb5.memRead_le _⟩)
  have hr14_6' : s6.regs (uReg 14) = aZ := by rw [hr14_6, RTerm.eval, RTerm.eval, hmem5, haZ]
  obtain ⟨s7, hb7, hm7, hi7, ho7, hr15_7, hag7, hx7⟩ :=
    rAssign_execV (dst := 15) (e := .load (.const 3)) hb6 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hb6.memRead_le _⟩)
  have hr15_7' : s7.regs (uReg 15) = bZ := by rw [hr15_7, RTerm.eval, RTerm.eval, hm6, hmem5, hbZ]
  have hs7_keep : ∀ r : UReg, r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 → s7.regs (uReg r) = s.regs (uReg r) :=
    fun r h11 h12 h13 h14 h15 => by
      rw [hag7 r h15, hag6 r h14, hag5 r h13, hag4 r h12, hag3 r h13, hag2 r h12, hag1 r h11]
  have hs7_3 : s7.regs (uReg 3) = nS := by rw [hs7_keep 3 (by decide) (by decide) (by decide) (by decide) (by decide), hr3]
  have hs7_7 : s7.regs (uReg 7) = q := by rw [hs7_keep 7 (by decide) (by decide) (by decide) (by decide) (by decide), hr7]
  have hs7_9 : s7.regs (uReg 9) = t := by rw [hs7_keep 9 (by decide) (by decide) (by decide) (by decide) (by decide), hr9]
  have hs7_13 : s7.regs (uReg 13) = numSites := by rw [hag7 13 (by decide), hag6 13 (by decide), hr13_5']
  have hs7_14 : s7.regs (uReg 14) = aZ := by rw [hag7 14 (by decide), hr14_6']
  obtain ⟨s8, hb8, hm8, hi8, ho8, hr16_8, hag8, hx8⟩ :=
    rAssign_execV (dst := 16) (e := .add (.mul (.add (.mul (.const 3) (.reg 7)) (.const 1)) (.mul (.const 2) (.reg 3))) (.reg 7))
      hb7 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs7_7, hs7_3, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, hs7_7, hs7_3] at hr16_8
  have hs8_9 : s8.regs (uReg 9) = t := by rw [hag8 9 (by decide), hs7_9]
  have hs8_13 : s8.regs (uReg 13) = numSites := by rw [hag8 13 (by decide), hs7_13]
  obtain ⟨s9, hb9, hm9, hi9, ho9, hr16_9, hag9, hx9⟩ :=
    rAssign_execV (dst := 16) (e := .add (.reg 13) (.mul (.add (.mul (.const 20) (.reg 9)) (.const 1)) (.reg 16)))
      hb8 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs8_13, hs8_9, hr16_8, max_le_iff]
          and_intros <;> (dsimp [bOut, dwEmbedBudget] at *; omega))
  simp only [RTerm.eval, hs8_13, hs8_9, hr16_8] at hr16_9
  have hs9_14 : s9.regs (uReg 14) = aZ := by rw [hag9 14 (by decide), hag8 14 (by decide), hs7_14]
  have hs9_15 : s9.regs (uReg 15) = bZ := by rw [hag9 15 (by decide), hag8 15 (by decide), hr15_7']
  obtain ⟨s10, hb10, hm10, hi10, ho10, hr16_10, hag10, hx10⟩ :=
    rAssign_execV (dst := 16) (e := .add (.add (.add (.reg 16) (.const 7)) (.reg 14)) (.reg 15))
      hb9 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hr16_9, hs9_14, hs9_15, max_le_iff]
          and_intros <;> (dsimp [bOut, dwEmbedBudget] at *; omega))
  have hr16_10' : s10.regs (uReg 16) = bOut := by
    rw [hr16_10]; simp [RTerm.eval, hr16_9, hs9_14, hs9_15, bOut, dwEmbedBudget]
  refine ⟨s10, hb10,
    by rw [hm10, hm9, hm8, hm7, hm6, hmem5],
    by rw [hi10, hi9, hi8, hi7, hi6, hi5, hi4, hi3, hi2, hi1],
    by rw [ho10, ho9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1],
    by rw [hag10 11 (by decide), hag9 11 (by decide), hag8 11 (by decide), hag7 11 (by decide),
           hag6 11 (by decide), hag5 11 (by decide), hag4 11 (by decide), hag3 11 (by decide), hag2 11 (by decide), hr11_1'],
    by rw [hag10 13 (by decide), hag9 13 (by decide), hag8 13 (by decide), hs7_13],
    by rw [hag10 14 (by decide), hs9_14],
    by rw [hag10 15 (by decide), hs9_15],
    hr16_10',
    fun r h11 h12 h13 h14 h15 h16 => by rw [hag10 r h16, hag9 r h16, hag8 r h16, hs7_keep r h11 h12 h13 h14 h15],
    (hx1.seq (hx2.seq (hx3.seq (hx4.seq (hx5.seq (hx6.seq (hx7.seq (hx8.seq (hx9.seq hx10))))))))).mono
      (by simp [RTerm.steps]) le_rfl le_rfl⟩

private lemma rStageAWriteHeader_execV {nS m q t h aZ bZ N K_tot numWires numSites bOut outBase V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (hr2 : s.regs (uReg 2) = 1) (hr3 : s.regs (uReg 3) = nS) (hr5 : s.regs (uReg 5) = m)
    (hr7 : s.regs (uReg 7) = q) (hr8 : s.regs (uReg 8) = N) (hr9 : s.regs (uReg 9) = t)
    (hr10 : s.regs (uReg 10) = h) (hr11 : s.regs (uReg 11) = numWires) (hr13 : s.regs (uReg 13) = numSites)
    (hr14 : s.regs (uReg 14) = aZ) (hr15 : s.regs (uReg 15) = bZ) (hr16 : s.regs (uReg 16) = bOut)
    (hr18 : s.regs (uReg 18) = K_tot) (hr19 : s.regs (uReg 19) = outBase)
    (hM : outBase + 11 < M) (hV : outBase + 11 + 2 * nS + 3 * m + 10 ≤ V) :
    let hdr : List ℕ := [nS, m, q, t, h, aZ, bZ, N, K_tot, numWires, numSites]
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 2) = 1 ∧ s'.regs (uReg 18) = bOut ∧
      s'.regs (uReg 19) = outBase ∧ s'.regs (uReg 20) = 11 + 2 * nS + 3 * m ∧
      (∀ j (hj : j < 11), memRead s'.mem (outBase + j) = hdr[j]'hj) ∧
      (∀ addr, (addr < outBase ∨ outBase + 11 ≤ addr) → memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV rStageAWriteHeader s s' 75 V M := by
  intro hdr
  have hstK : ∀ (k : ℕ) (rVal : UReg) (st : RAMState 32),
      ValBounded st V M → k < 11 → st.regs (uReg 19) = outBase →
      ∃ st' : RAMState 32, ValBounded st' V M ∧
        st'.mem = memWrite st.mem (outBase + k) (st.regs (uReg rVal)) ∧
        st'.inp = st.inp ∧ st'.out = st.out ∧ AgreeBelow 24 st'.regs st.regs ∧
        ExecV (rStore (.add (.reg 19) (.const k)) (.reg rVal)) st st' 5 V M := by
    intro k rVal st hst hk h19
    obtain ⟨st', hbd', hm', hi', ho', hag', hx'⟩ :=
      rStore_execV (addr := .add (.reg 19) (.const k)) (val := .reg rVal) hst (by simp [RTerm.depth]) (by simp [RTerm.depth])
        (by simp only [RTerm.maxVal, RTerm.eval, h19, max_le_iff]; and_intros <;> omega)
        (by simp [RTerm.maxVal]; exact hst.1 _) (by simp [RTerm.eval, h19]; omega)
    exact ⟨st', hbd', by simpa [RTerm.eval, h19] using hm', hi', ho', hag', hx'.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
  obtain ⟨w0, hbw0, hmw0, hiw0, how0, hagw0, hxw0⟩ :=
    rStore_execV (addr := .reg 19) (val := .reg 3) hs (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]; exact hs.1 _) (by simp [RTerm.maxVal]; exact hs.1 _) (by simp [RTerm.eval, hr19]; omega)
  have hmw0' : w0.mem = memWrite s.mem (outBase + 0) nS := by simpa [RTerm.eval, hr19, hr3] using hmw0
  obtain ⟨w1, hbw1, hmw1, hiw1, how1, hagw1, hxw1⟩ := hstK 1 5 w0 hbw0 (by omega) (by rw [hagw0 (uReg 19) (by decide), hr19])
  obtain ⟨w2, hbw2, hmw2, hiw2, how2, hagw2, hxw2⟩ := hstK 2 7 w1 hbw1 (by omega) (by rw [hagw1 (uReg 19) (by decide), hagw0 (uReg 19) (by decide), hr19])
  obtain ⟨w3, hbw3, hmw3, hiw3, how3, hagw3, hxw3⟩ := hstK 3 9 w2 hbw2 (by omega) (by rw [hagw2 (uReg 19) (by decide), hagw1 (uReg 19) (by decide), hagw0 (uReg 19) (by decide), hr19])
  obtain ⟨w4, hbw4, hmw4, hiw4, how4, hagw4, hxw4⟩ := hstK 4 10 w3 hbw3 (by omega) (by rw [hagw3 (uReg 19) (by decide), hagw2 (uReg 19) (by decide), hagw1 (uReg 19) (by decide), hagw0 (uReg 19) (by decide), hr19])
  obtain ⟨w5, hbw5, hmw5, hiw5, how5, hagw5, hxw5⟩ := hstK 5 14 w4 hbw4 (by omega) (by rw [hagw4 (uReg 19) (by decide), hagw3 (uReg 19) (by decide), hagw2 (uReg 19) (by decide), hagw1 (uReg 19) (by decide), hagw0 (uReg 19) (by decide), hr19])
  obtain ⟨w6, hbw6, hmw6, hiw6, how6, hagw6, hxw6⟩ := hstK 6 15 w5 hbw5 (by omega) (by rw [hagw5 (uReg 19) (by decide), hagw4 (uReg 19) (by decide), hagw3 (uReg 19) (by decide), hagw2 (uReg 19) (by decide), hagw1 (uReg 19) (by decide), hagw0 (uReg 19) (by decide), hr19])
  obtain ⟨w7, hbw7, hmw7, hiw7, how7, hagw7, hxw7⟩ := hstK 7 8 w6 hbw6 (by omega) (by rw [hagw6 (uReg 19) (by decide), hagw5 (uReg 19) (by decide), hagw4 (uReg 19) (by decide), hagw3 (uReg 19) (by decide), hagw2 (uReg 19) (by decide), hagw1 (uReg 19) (by decide), hagw0 (uReg 19) (by decide), hr19])
  obtain ⟨w8, hbw8, hmw8, hiw8, how8, hagw8, hxw8⟩ := hstK 8 18 w7 hbw7 (by omega) (by rw [hagw7 (uReg 19) (by decide), hagw6 (uReg 19) (by decide), hagw5 (uReg 19) (by decide), hagw4 (uReg 19) (by decide), hagw3 (uReg 19) (by decide), hagw2 (uReg 19) (by decide), hagw1 (uReg 19) (by decide), hagw0 (uReg 19) (by decide), hr19])
  obtain ⟨w9, hbw9, hmw9, hiw9, how9, hagw9, hxw9⟩ := hstK 9 11 w8 hbw8 (by omega) (by rw [hagw8 (uReg 19) (by decide), hagw7 (uReg 19) (by decide), hagw6 (uReg 19) (by decide), hagw5 (uReg 19) (by decide), hagw4 (uReg 19) (by decide), hagw3 (uReg 19) (by decide), hagw2 (uReg 19) (by decide), hagw1 (uReg 19) (by decide), hagw0 (uReg 19) (by decide), hr19])
  obtain ⟨w10, hbw10, hmw10, hiw10, how10, hagw10, hxw10⟩ := hstK 10 13 w9 hbw9 (by omega) (by rw [hagw9 (uReg 19) (by decide), hagw8 (uReg 19) (by decide), hagw7 (uReg 19) (by decide), hagw6 (uReg 19) (by decide), hagw5 (uReg 19) (by decide), hagw4 (uReg 19) (by decide), hagw3 (uReg 19) (by decide), hagw2 (uReg 19) (by decide), hagw1 (uReg 19) (by decide), hagw0 (uReg 19) (by decide), hr19])
  have hagAll : ∀ i : Fin 32, i.val < 24 → w10.regs i = s.regs i := fun i hi => by
    rw [hagw10 i hi, hagw9 i hi, hagw8 i hi, hagw7 i hi, hagw6 i hi, hagw5 i hi,
      hagw4 i hi, hagw3 i hi, hagw2 i hi, hagw1 i hi, hagw0 i hi]
  obtain ⟨f1, hbf1, hmf1, hif1, hof1, hrf1, hagf1, hxf1⟩ :=
    rAssign_execV (dst := 18) (e := .reg 16) hbw10 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hbw10.1 _)
  have hrf1' : f1.regs (uReg 18) = bOut := by rw [hrf1, RTerm.eval, hagAll (uReg 16) (by decide), hr16]
  have hf1_3 : f1.regs (uReg 3) = nS := by rw [hagf1 3 (by decide), hagAll (uReg 3) (by decide), hr3]
  have hf1_5 : f1.regs (uReg 5) = m := by rw [hagf1 5 (by decide), hagAll (uReg 5) (by decide), hr5]
  obtain ⟨f2, hbf2, hmf2, hif2, hof2, hrf2, hagf2, hxf2⟩ :=
    rAssign_execV (dst := 20) (e := .add (.const 11) (.add (.mul (.const 2) (.reg 3)) (.mul (.const 3) (.reg 5))))
      hbf1 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hf1_3, hf1_5, max_le_iff]; and_intros <;> omega)
  have hrf2' : f2.regs (uReg 20) = 11 + 2 * nS + 3 * m := by rw [hrf2]; simp only [RTerm.eval, hf1_3, hf1_5]; omega
  have hmemF : f2.mem =
      memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite
        s.mem (outBase + 0) nS) (outBase + 1) m) (outBase + 2) q) (outBase + 3) t) (outBase + 4) h)
        (outBase + 5) aZ) (outBase + 6) bZ) (outBase + 7) N) (outBase + 8) K_tot) (outBase + 9) numWires) (outBase + 10) numSites := by
    rw [hmf2, hmf1, hmw10, hmw9, hmw8, hmw7, hmw6, hmw5, hmw4, hmw3, hmw2, hmw1, hmw0']
    simp only [hagw9 (uReg 13) (by decide), hagw8 (uReg 13) (by decide), hagw7 (uReg 13) (by decide),
      hagw6 (uReg 13) (by decide), hagw5 (uReg 13) (by decide), hagw4 (uReg 13) (by decide),
      hagw3 (uReg 13) (by decide), hagw2 (uReg 13) (by decide), hagw1 (uReg 13) (by decide), hagw0 (uReg 13) (by decide),
      hagw8 (uReg 11) (by decide), hagw7 (uReg 11) (by decide), hagw6 (uReg 11) (by decide),
      hagw5 (uReg 11) (by decide), hagw4 (uReg 11) (by decide), hagw3 (uReg 11) (by decide),
      hagw2 (uReg 11) (by decide), hagw1 (uReg 11) (by decide), hagw0 (uReg 11) (by decide),
      hagw7 (uReg 18) (by decide), hagw6 (uReg 18) (by decide), hagw5 (uReg 18) (by decide),
      hagw4 (uReg 18) (by decide), hagw3 (uReg 18) (by decide), hagw2 (uReg 18) (by decide),
      hagw1 (uReg 18) (by decide), hagw0 (uReg 18) (by decide),
      hagw6 (uReg 8) (by decide), hagw5 (uReg 8) (by decide), hagw4 (uReg 8) (by decide),
      hagw3 (uReg 8) (by decide), hagw2 (uReg 8) (by decide), hagw1 (uReg 8) (by decide), hagw0 (uReg 8) (by decide),
      hagw5 (uReg 15) (by decide), hagw4 (uReg 15) (by decide), hagw3 (uReg 15) (by decide),
      hagw2 (uReg 15) (by decide), hagw1 (uReg 15) (by decide), hagw0 (uReg 15) (by decide),
      hagw4 (uReg 14) (by decide), hagw3 (uReg 14) (by decide), hagw2 (uReg 14) (by decide),
      hagw1 (uReg 14) (by decide), hagw0 (uReg 14) (by decide),
      hagw3 (uReg 10) (by decide), hagw2 (uReg 10) (by decide), hagw1 (uReg 10) (by decide), hagw0 (uReg 10) (by decide),
      hagw2 (uReg 9) (by decide), hagw1 (uReg 9) (by decide), hagw0 (uReg 9) (by decide),
      hagw1 (uReg 7) (by decide), hagw0 (uReg 7) (by decide), hagw0 (uReg 5) (by decide),
      hr5, hr7, hr9, hr10, hr14, hr15, hr8, hr18, hr11, hr13]
  refine ⟨f2, hbf2,
    by rw [hif2, hif1, hiw10, hiw9, hiw8, hiw7, hiw6, hiw5, hiw4, hiw3, hiw2, hiw1, hiw0],
    by rw [hof2, hof1, how10, how9, how8, how7, how6, how5, how4, how3, how2, how1, how0],
    by rw [hagf2 2 (by decide), hagf1 2 (by decide), hagAll (uReg 2) (by decide), hr2],
    by rw [hagf2 18 (by decide), hrf1'],
    by rw [hagf2 19 (by decide), hagf1 19 (by decide), hagAll (uReg 19) (by decide), hr19],
    hrf2', ?_, ?_,
    (hxw0.seq (hxw1.seq (hxw2.seq (hxw3.seq (hxw4.seq (hxw5.seq (hxw6.seq (hxw7.seq (hxw8.seq (hxw9.seq (hxw10.seq (hxf1.seq hxf2)))))))))))).mono
      (by simp [RTerm.steps]) le_rfl le_rfl⟩
  · intro j hj
    rw [hmemF]
    interval_cases j <;>
    simp only [hdr, List.getElem_cons_zero, List.getElem_cons_succ] <;>
    repeat (first | rw [memRead_memWrite_self] | rw [memRead_memWrite_ne _ _ _ _ (by omega)])
  · intro addr haddr
    rw [hmemF]
    repeat (rw [memRead_memWrite_ne _ _ _ _ (by omega)])

private lemma rStageAParamsAndHeader_execV {params : DWCompileParams}
    {nS m w_max0 K_tot outBase aZ bZ V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (h1nS : 1 ≤ nS)
    (hr2 : s.regs (uReg 2) = 1) (hr3 : s.regs (uReg 3) = nS)
    (hr5 : s.regs (uReg 5) = m) (hr6 : s.regs (uReg 6) = w_max0)
    (hr18 : s.regs (uReg 18) = K_tot) (hr19 : s.regs (uReg 19) = outBase)
    (haZ : memRead s.mem 2 = aZ) (hbZ : memRead s.mem 3 = bZ)
    (hM : outBase + 11 < M)
    (hV_hdr : outBase + 11 + 2 * nS + 3 * m + 100 ≤ V)
    (hV_params :
      let q := 12 + w_max0
      let N := nS * tileSize q
      let t := dwParamT params N K_tot
      let h := dwParamH params t
      let td := nS * ((12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h)) + K_tot * (8 * t + 2 + 3 * h)
      let numSites := N + 4 * td
      let bOut := dwEmbedBudget nS q t numSites aZ bZ
      bOut + N + K_tot + params.c_t + params.c_t0 + params.c_h_num * (8 * t + 2) + 2 * params.c_h_den + 100 ≤ V) :
    let q := 12 + w_max0
    let N := nS * tileSize q
    let t := dwParamT params N K_tot
    let h := dwParamH params t
    let numWires := nS * (12 * q - 12) + K_tot
    let td := nS * ((12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h)) + K_tot * (8 * t + 2 + 3 * h)
    let numSites := N + 4 * td
    let bOut := dwEmbedBudget nS q t numSites aZ bZ
    let hdr : List ℕ := [nS, m, q, t, h, aZ, bZ, N, K_tot, numWires, numSites]
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 2) = 1 ∧ s'.regs (uReg 18) = bOut ∧
      s'.regs (uReg 19) = outBase ∧ s'.regs (uReg 20) = 11 + 2 * nS + 3 * m ∧
      (∀ j (hj : j < 11), memRead s'.mem (outBase + j) = hdr[j]'hj) ∧
      (∀ addr, (addr < outBase ∨ outBase + 11 ≤ addr) → memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV (rStageAParamsAndHeader params) s s' (12 * (Nat.log2 (N + K_tot + 2) + 1) + 260) V M := by
  intro q N t h numWires td numSites bOut hdr
  change bOut + N + K_tot + params.c_t + params.c_t0 + params.c_h_num * (8 * t + 2) + 2 * params.c_h_den + 100 ≤ V at hV_params
  have hq12 : 12 ≤ q := by dsimp [q]; omega
  have ht12 : 12 ≤ t := dwParamT_ge_twelve params N K_tot
  have hh_le : 3 * h ≤ t - 2 := three_mul_dwParamH_le params ht12
  have ht_bOut : 20 * t + 1 ≤ bOut := by
    have h1 : 1 ≤ (3 * q + 1) * (2 * nS) + q := by omega
    have h2 : (20 * t + 1) * 1 ≤ (20 * t + 1) * ((3 * q + 1) * (2 * nS) + q) := Nat.mul_le_mul_left _ h1
    dsimp [bOut, dwEmbedBudget]; omega
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr7_1, hr8_1, hr9_1, hr10_1, hag1, hx1⟩ :=
    rStageAComputeQTH_execV (params := params) hs h1nS hr3 hr6 hr18
      (by change N + K_tot + 8 * t + params.c_t + params.c_t0 + params.c_h_num * (8 * t + 2) + 2 * params.c_h_den + 20 ≤ V; omega)
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr11_2, hr13_2, hr14_2, hr15_2, hr16_2, hag2, hx2⟩ :=
    rStageAComputeCounts_execV hb1 h1nS hq12 ht12 hh_le rfl
      (by rw [hag1 3 (by decide) (by decide) (by decide) (by decide) (by decide), hr3])
      hr7_1 hr8_1 hr9_1 hr10_1
      (by rw [hag1 18 (by decide) (by decide) (by decide) (by decide) (by decide), hr18])
      (by rw [hm1, haZ]) (by rw [hm1, hbZ]) (by change bOut + N + K_tot + 20 ≤ V; omega)
  obtain ⟨s3, hb3, hi3, ho3, hr2_3, hr18_3, hr19_3, hr20_3, hhdr3, hpres3, hx3⟩ :=
    rStageAWriteHeader_execV hb2
      (by rw [hag2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hag1 2 (by decide) (by decide) (by decide) (by decide) (by decide), hr2])
      (by rw [hag2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hag1 3 (by decide) (by decide) (by decide) (by decide) (by decide), hr3])
      (by rw [hag2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hag1 5 (by decide) (by decide) (by decide) (by decide) (by decide), hr5])
      (by rw [hag2 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr7_1])
      (by rw [hag2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr8_1])
      (by rw [hag2 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr9_1])
      (by rw [hag2 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr10_1])
      hr11_2 hr13_2 hr14_2 hr15_2 hr16_2
      (by rw [hag2 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hag1 18 (by decide) (by decide) (by decide) (by decide) (by decide), hr18])
      (by rw [hag2 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hag1 19 (by decide) (by decide) (by decide) (by decide) (by decide), hr19])
      hM (by omega)
  exact ⟨s3, hb3, hi3.trans (hi2.trans hi1), ho3.trans (ho2.trans ho1),
    hr2_3, hr18_3, hr19_3, hr20_3, hhdr3,
    fun addr haddr => by rw [hpres3 addr haddr, hm2, hm1],
    (hx1.seq (hx2.seq hx3)).mono (by dsimp only [N, q]; omega) le_rfl le_rfl⟩

/-! #### Full Stage A Body, Polynomial Bounds, and `dwStageAFn_polyTimeComputable` -/

private def rDWStageABody (params : DWCompileParams) (C_w D_w C_ab D_ab : ℕ) : RAMProg 32 :=
  rSeq [
    rStageAValidate,
    rIfNz (.reg 2) (rSeq [
      rStageACompress1D 0,
      rStageACompress1D 1,
      rStageACoalesce,
      rStageACapsCheck C_w D_w C_ab D_ab,
      rIfNz (.reg 2) (rStageAParamsAndHeader params) .skip
    ]) .skip
  ]

private noncomputable def dwCapWPoly (C_w D_w : ℕ) : Polynomial ℕ :=
  Polynomial.C 1 + Polynomial.C C_w * (Polynomial.C 2 * Polynomial.X + 1) ^ D_w

private noncomputable def dwCapABPoly (C_ab D_ab : ℕ) : Polynomial ℕ :=
  Polynomial.C 1 + Polynomial.C C_ab * (Polynomial.X + 1) ^ D_ab

private noncomputable def dwQPoly (C_w D_w : ℕ) : Polynomial ℕ :=
  Polynomial.C 12 + dwCapWPoly C_w D_w

private noncomputable def dwNPoly (C_w D_w : ℕ) : Polynomial ℕ :=
  Polynomial.C 12 * Polynomial.X * dwQPoly C_w D_w + Polynomial.C 1

private noncomputable def dwKtotPoly (C_w D_w : ℕ) : Polynomial ℕ :=
  Polynomial.X ^ 2 * dwCapWPoly C_w D_w + Polynomial.C 1

private noncomputable def dwTPoly (params : DWCompileParams) (C_w D_w : ℕ) : Polynomial ℕ :=
  Polynomial.C 12 + Polynomial.C params.c_t * (dwNPoly C_w D_w + dwKtotPoly C_w D_w + Polynomial.C 3) +
    Polynomial.C params.c_t0

private noncomputable def dwNumSitesPoly (params : DWCompileParams) (C_w D_w : ℕ) : Polynomial ℕ :=
  dwNPoly C_w D_w +
  Polynomial.C 4 * (
    Polynomial.X * (Polynomial.C 12 * dwQPoly C_w D_w * (Polynomial.C 8 * dwTPoly params C_w D_w + Polynomial.C 3) +
      Polynomial.C 10 * dwTPoly params C_w D_w + Polynomial.C 2) +
    dwKtotPoly C_w D_w * (Polynomial.C 11 * dwTPoly params C_w D_w + Polynomial.C 2))

private noncomputable def dwBudgetPoly (params : DWCompileParams) (C_w D_w C_ab D_ab : ℕ) : Polynomial ℕ :=
  dwNumSitesPoly params C_w D_w +
  (Polynomial.C 20 * dwTPoly params C_w D_w + Polynomial.C 1) *
    ((Polynomial.C 3 * dwQPoly C_w D_w + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X) + dwQPoly C_w D_w) +
  Polynomial.C 2 * dwCapABPoly C_ab D_ab + Polynomial.C 100

private noncomputable def dwABoundPoly (params : DWCompileParams) (C_w D_w C_ab D_ab : ℕ) : Polynomial ℕ :=
  dwBudgetPoly params C_w D_w C_ab D_ab +
  dwNPoly C_w D_w + dwKtotPoly C_w D_w +
  Polynomial.C params.c_h_num * (Polynomial.C 8 * dwTPoly params C_w D_w + Polynomial.C 2) +
  Polynomial.C (2 * params.c_h_den + params.c_t + params.c_t0 + D_w + D_ab + 500) +
  dwCapWPoly C_w D_w + dwCapABPoly C_ab D_ab +
  Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X

private noncomputable def dwAValBound (params : DWCompileParams) (C_w D_w C_ab D_ab : ℕ) (L : ℕ) : ℕ :=
  2 ^ (4 * L + 10) + (dwABoundPoly params C_w D_w C_ab D_ab).eval L

private noncomputable def dwABitsPoly (params : DWCompileParams) (C_w D_w C_ab D_ab : ℕ) : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 12 + dwABoundPoly params C_w D_w C_ab D_ab

private noncomputable def dwAMemPoly : Polynomial ℕ :=
  Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X + Polynomial.C 30

private noncomputable def dwAStepsPoly (params : DWCompileParams) (C_w D_w C_ab D_ab : ℕ) : Polynomial ℕ :=
  Polynomial.C 200 * Polynomial.X ^ 3 + Polynomial.C 400 * Polynomial.X ^ 2 +
  Polynomial.C 300 * Polynomial.X + Polynomial.C (20 * D_w + 20 * D_ab + 800) +
  Polynomial.C 12 * (dwNPoly C_w D_w + dwKtotPoly C_w D_w + Polynomial.C 3) +
  dwBudgetPoly params C_w D_w C_ab D_ab

private lemma pow_four_L_dominates (L : ℕ) : (L * L + 1) * (L * 2 ^ (L / 2)) + 10 ≤ 2 ^ (4 * L + 10) := by
  have hL : L < 2 ^ L := Nat.lt_two_pow_self
  have hL2 : L * L ≤ 2 ^ (2 * L) := by
    calc L * L ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul (Nat.le_of_lt hL) (Nat.le_of_lt hL)
      _ = 2 ^ (2 * L) := by rw [← pow_add]; ring_nf
  have hL21 : L * L + 1 ≤ 2 ^ (2 * L + 1) := by
    have hp : 1 ≤ 2 ^ (2 * L) := Nat.one_le_pow _ 2 (by decide)
    have h2 : 2 ^ (2 * L + 1) = 2 ^ (2 * L) * 2 := by rw [pow_succ]
    omega
  have hLh : L * 2 ^ (L / 2) ≤ 2 ^ (2 * L) := by
    have h1 : 2 ^ (L / 2) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (Nat.div_le_self L 2)
    calc L * 2 ^ (L / 2) ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul (Nat.le_of_lt hL) h1
      _ = 2 ^ (2 * L) := by rw [← pow_add]; ring_nf
  have hprod : (L * L + 1) * (L * 2 ^ (L / 2)) ≤ 2 ^ (4 * L + 1) := by
    calc (L * L + 1) * (L * 2 ^ (L / 2))
        ≤ 2 ^ (2 * L + 1) * 2 ^ (2 * L) := Nat.mul_le_mul hL21 hLh
      _ = 2 ^ (4 * L + 1) := by rw [← pow_add]; ring_nf
  have hge : 2 ^ (4 * L + 10) = 512 * 2 ^ (4 * L + 1) := by rw [show 4 * L + 10 = (4 * L + 1) + 9 by omega, pow_add]; ring
  have hp : 1 ≤ 2 ^ (4 * L + 1) := Nat.one_le_pow _ 2 (by decide)
  omega

private lemma stageA_valBound_bits (params : DWCompileParams) (C_w D_w C_ab D_ab L v : ℕ)
    (hv : v ≤ dwAValBound params C_w D_w C_ab D_ab L) :
    (bitsOfNat v).length ≤ (dwABitsPoly params C_w D_w C_ab D_ab).eval L := by
  apply bitsOfNat_length_le_of_le_pow
  set P := (dwABoundPoly params C_w D_w C_ab D_ab).eval L
  have hP : P < 2 ^ P := Nat.lt_two_pow_self
  have h1 : 2 ^ (4 * L + 10) ≤ 2 ^ (4 * L + 10 + P) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ P ≤ 2 ^ (4 * L + 10 + P) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 ^ (4 * L + 10 + P) + 2 ^ (4 * L + 10 + P) = 2 ^ (4 * L + 11 + P) := by
    rw [show 4 * L + 11 + P = (4 * L + 10 + P) + 1 by omega, pow_succ]; ring
  have h4 : 2 ^ (4 * L + 11 + P) ≤ 2 ^ ((dwABitsPoly params C_w D_w C_ab D_ab).eval L) := by
    apply Nat.pow_le_pow_right (by decide)
    simp only [dwABitsPoly, P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
  dsimp [dwAValBound, P] at hv; omega

private lemma dwStageAFn_polyTimeComputable (params : DWCompileParams) (C_w D_w C_ab D_ab : ℕ) :
    PolyTimeComputable (dwStageAFn params C_w D_w C_ab D_ab) := by
  unfold dwStageAFn
  refine rBudgetListStage_polyTimeComputable 0 (fun _ xs => dwStageARaw params C_w D_w C_ab D_ab xs)
    (rDWStageABody params C_w D_w C_ab D_ab)
    (dwAStepsPoly params C_w D_w C_ab D_ab) (dwABitsPoly params C_w D_w C_ab D_ab)
    dwAMemPoly (dwAValBound params C_w D_w C_ab D_ab) ?_ ?_ (stageA_valBound_bits params C_w D_w C_ab D_ab) ?_
  · intro L
    have hL : L < 2 ^ L := Nat.lt_two_pow_self
    have hp1 : 2 ^ (L + 1) ≤ 2 ^ (4 * L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hp2 : 2 ^ L ≤ 2 ^ (4 * L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hge : 2 ^ (4 * L + 10) = 512 * 2 ^ (4 * L + 1) := by rw [show 4 * L + 10 = (4 * L + 1) + 9 by omega, pow_add]; ring
    have hpos : 1 ≤ 2 ^ (4 * L + 1) := Nat.one_le_pow _ 2 (by decide)
    dsimp [dwAValBound]; omega
  · intro L
    simp only [dwAMemPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]; omega
  · intro L budget xs st _hbud_L hxs_L hxs_lt _hr0 hr1 hr2 hout hmem hbd
    set V := dwAValBound params C_w D_w C_ab D_ab L
    set M := dwAMemPoly.eval L
    have hmem0 : ∀ j (hj : j < xs.length), memRead st.mem j = xs[j] := fun j hj => by simpa using hmem j hj
    have hV_p1 : 4 + 5 * 2 ^ (L / 2) + L + 10 ≤ V := by
      have hL : L < 2 ^ L := Nat.lt_two_pow_self
      have hp1 : 2 ^ (L / 2) ≤ 2 ^ (4 * L) := Nat.pow_le_pow_right (by decide) (by omega)
      have hp2 : 2 ^ L ≤ 2 ^ (4 * L) := Nat.pow_le_pow_right (by decide) (by omega)
      have hge : 2 ^ (4 * L + 10) = 1024 * 2 ^ (4 * L) := by rw [show 4 * L + 10 = 4 * L + 10 by rfl, pow_add]; ring
      have hpos : 1 ≤ 2 ^ (4 * L) := Nat.one_le_pow _ 2 (by decide)
      dsimp [V, dwAValBound]; omega
    obtain ⟨s1, hb1, hm1, hi1, ho1, hr1_1, hok1, hx1⟩ :=
      rStageAValidate_execV hbd hxs_L hxs_lt hV_p1 hr1 hr2 hmem0
    rw [hout] at ho1
    let Post : RAMState 32 → Prop := fun st' =>
      st'.out = [] ∧
      match dwStageARaw params C_w D_w C_ab D_ab xs with
      | none => st'.regs (uReg 2) = 0
      | some (bOut, outXs) =>
          st'.regs (uReg 2) = 1 ∧ st'.regs (uReg 18) = bOut ∧
          ∃ B_out : ℕ, st'.regs (uReg 19) = B_out ∧ st'.regs (uReg 20) = outXs.length ∧
            bOut ≤ (dwAStepsPoly params C_w D_w C_ab D_ab).eval L ∧
            outXs.length ≤ (dwAStepsPoly params C_w D_w C_ab D_ab).eval L ∧
            B_out + outXs.length ≤ V ∧
            (∀ j (hj : j < outXs.length), memRead st'.mem (B_out + j) = outXs[j])
    set K_body := 180 * L ^ 3 + 350 * L ^ 2 + 200 * L + 15 * D_w + 15 * D_ab + 500 +
      12 * ((dwNPoly C_w D_w).eval L + (dwKtotPoly C_w D_w).eval L + 3)
    have hK_le : 40 * L + 60 + (K_body + 2) ≤ (dwAStepsPoly params C_w D_w C_ab D_ab).eval L := by
      simp only [dwAStepsPoly, K_body, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]; omega
    obtain ⟨sEnd, hbEnd, hPost, hxIf⟩ :=
      rIfNz_execV (cond := .reg 2) (K := K_body) hb1 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hb1.1 _) (P := Post)
        (fun hok_nz t0 hbt0 hmt0 hit0 hot0 hagt0 => by
          have hp1_true : stageAOkBool xs = true := by
            cases h : stageAOkBool xs
            · simp only [h, Bool.false_eq_true, ↓reduceIte] at hok1; simp [RTerm.eval, hok1] at hok_nz
            · rfl
          simp only [hp1_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨hs1_2, hs1_3, hs1_4, hs1_19⟩
          obtain ⟨nS, nW, aZ, bZ, rest, hxs_eq, h1nS, hrest_len, hall_edges⟩ := (stageAOkBool_eq_true_iff xs).mp hp1_true
          subst hxs_eq
          set outBase := (nS :: nW :: aZ :: bZ :: rest).length
          have houtBase_eq : outBase = 4 + 2 * nS + 3 * nW := by simp [outBase, hrest_len]; omega
          have houtBase_L : outBase ≤ L := hxs_L
          have hnS_L : nS ≤ L := by omega
          have hnW_L : nW ≤ L := by omega
          have ht0_2 : t0.regs (uReg 2) = 1 := by rw [hagt0 (uReg 2) (by decide), hs1_2]
          have ht0_3 : t0.regs (uReg 3) = nS := by rw [hagt0 (uReg 3) (by decide), hs1_3]; rfl
          have ht0_4 : t0.regs (uReg 4) = nW := by rw [hagt0 (uReg 4) (by decide), hs1_4]; rfl
          have ht0_19 : t0.regs (uReg 19) = outBase := by rw [hagt0 (uReg 19) (by decide), hs1_19]
          have ht0_mem : ∀ j (hj : j < outBase), memRead t0.mem j = (nS :: nW :: aZ :: bZ :: rest)[j]'hj := fun j hj => by
            rw [hmt0, hm1]; exact hmem0 j hj
          have hmem_rest : ∀ k (hk : k < rest.length), memRead t0.mem (4 + k) = rest.getD k 0 := fun k hk => by
            rw [ht0_mem (4 + k) (by simp [outBase]; omega), List.getD_eq_getElem _ _ hk]
            have : 4 + k = k + 4 := by omega
            simp [this]
          have hrest_lt : ∀ k < rest.length, rest.getD k 0 < 2 ^ (L / 2) := fun k hk => by
            rw [List.getD_eq_getElem _ _ hk]
            exact hxs_lt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getElem_mem hk)))))
          have hP_le_V : (dwABoundPoly params C_w D_w C_ab D_ab).eval L ≤ V := Nat.le_add_left _ _
          have hM_coal : outBase + 11 + 2 * nS + 3 * nS * nS < M := by
            have h3sq : 3 * nS * nS = 3 * (nS * nS) := by ring
            have hsq : 3 * (nS * nS) ≤ 3 * L ^ 2 := Nat.mul_le_mul_left 3 (by rw [sq]; exact Nat.mul_le_mul hnS_L hnS_L)
            simp only [M, dwAMemPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_C, Polynomial.eval_X]; omega
          have hV_coal1 : outBase + 11 + 2 * nS + 3 * nS * nS + 100 ≤ V := by
            have h3sq : 3 * nS * nS = 3 * (nS * nS) := by ring
            have hsq : 3 * (nS * nS) ≤ 3 * L ^ 2 := Nat.mul_le_mul_left 3 (by rw [sq]; exact Nat.mul_le_mul hnS_L hnS_L)
            have hP_ge : 4 * L ^ 2 + 4 * L + 500 ≤ (dwABoundPoly params C_w D_w C_ab D_ab).eval L := by
              simp only [dwABoundPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
                Polynomial.eval_C, Polynomial.eval_X]; omega
            omega
          have h2nS_le_3sq : 2 * nS ≤ 3 * nS * nS := by
            have h1 : 1 * nS ≤ nS * nS := Nat.mul_le_mul_right _ h1nS
            have h3sq : 3 * nS * nS = 3 * (nS * nS) := by ring
            omega
          have hV_coal2 : (nS * nS + 1) * (nW * 2 ^ (L / 2)) + 10 ≤ V := by
            have h1 : nS * nS + 1 ≤ L * L + 1 := Nat.add_le_add_right (Nat.mul_le_mul hnS_L hnS_L) 1
            have h2 : nW * 2 ^ (L / 2) ≤ L * 2 ^ (L / 2) := Nat.mul_le_mul_right _ hnW_L
            have h3 := Nat.mul_le_mul h1 h2
            have h4 := pow_four_L_dominates L
            have h5 : 2 ^ (4 * L + 10) ≤ V := Nat.le_add_right _ _
            omega
          -- Phase A2x: compress X
          let arrX : ℕ → ℕ := fun i => rest.getD (2 * i) 0
          let arrY : ℕ → ℕ := fun i => rest.getD (2 * i + 1) 0
          obtain ⟨t1, hbt1, hit1, hot1, hgt1, hWX, hMX, hext1⟩ :=
            rStageACompress1D_execV (off := 0) (nS := nS) (outBase := outBase) (arr := arrX) hbt0 (by omega) (by omega) (by omega)
              (by omega) (fun k hk => by dsimp only [arrX]; have := hrest_lt (2 * k) (by omega); omega)
              ht0_3 ht0_19 (fun k hk => by simpa [arrX] using hmem_rest (2 * k) (by omega))
          -- Phase A2y: compress Y
          obtain ⟨t2, hbt2, hit2, hot2, hgt2, hWY, hMY, hext2⟩ :=
            rStageACompress1D_execV (off := 1) (nS := nS) (outBase := outBase) (arr := arrY) hbt1 (by omega) (by omega) (by omega)
              (by omega) (fun k hk => by dsimp only [arrY]; have := hrest_lt (2 * k + 1) (by omega); omega)
              (by rw [hgt1 3 (Or.inl (by decide)), ht0_3]) (by rw [hgt1 19 (Or.inr rfl), ht0_19])
              (fun k hk => by
                rw [hMX _ (fun i' _ => by omega)]
                have ha : 4 + 1 + 2 * k = 4 + (2 * k + 1) := by omega
                rw [ha]; exact hmem_rest (2 * k + 1) (by omega))
          have ht2_mem_lt : ∀ addr < outBase, memRead t2.mem addr = memRead t0.mem addr := fun addr ha => by
            rw [hMY addr (fun i' _ => by omega), hMX addr (fun i' _ => by omega)]
          -- Phase A3: coalesce weights
          let rawEdges : List (ℕ × ℕ × ℕ) := (List.range nW).map fun j =>
            (rest.getD (2 * nS + 3 * j) 0, rest.getD (2 * nS + 3 * j + 1) 0, rest.getD (2 * nS + 3 * j + 2) 0)
          obtain ⟨t3, hbt3, hit3, hot3, hgt3, hr5_3, hr6_3, hr18_3, hcw3, hM3, hext3⟩ :=
            rStageACoalesce_execV (B := 2 ^ (L / 2)) (rawEdges := rawEdges) hbt2 (by simp [rawEdges])
              (fun e he => by
                simp only [rawEdges, List.mem_map, List.mem_range] at he
                rcases he with ⟨j, hj, rfl⟩; exact Nat.le_of_lt (hrest_lt (2 * nS + 3 * j + 2) (by omega)))
              (by omega) hM_coal (by omega) hV_coal2
              (by rw [hgt2 3 (Or.inl (by decide)), hgt1 3 (Or.inl (by decide)), ht0_3])
              (by rw [hgt2 4 (Or.inl (by decide)), hgt1 4 (Or.inl (by decide)), ht0_4])
              (by rw [hgt2 19 (Or.inr rfl), hgt1 19 (Or.inr rfl), ht0_19])
              (fun j hj => by
                have hget : rawEdges[j]'(by simp [rawEdges]; exact hj) =
                    (rest.getD (2 * nS + 3 * j) 0, rest.getD (2 * nS + 3 * j + 1) 0, rest.getD (2 * nS + 3 * j + 2) 0) := by
                  simp [rawEdges]
                rw [hget]
                exact ⟨by rw [ht2_mem_lt _ (by omega)]; exact hmem_rest (2 * nS + 3 * j) (by omega),
                       by rw [ht2_mem_lt _ (by omega)]; rw [show 4 + (2 * nS + 3 * j) + 1 = 4 + (2 * nS + 3 * j + 1) by omega]
                          exact hmem_rest (2 * nS + 3 * j + 1) (by omega),
                       by rw [ht2_mem_lt _ (by omega)]; rw [show 4 + (2 * nS + 3 * j) + 2 = 4 + (2 * nS + 3 * j + 2) by omega]
                          exact hmem_rest (2 * nS + 3 * j + 2) (by omega)⟩)
          set cw := sec8CoalesceWeights nS rawEdges
          set m := cw.length
          set w_max0 := cw.foldl (fun acc e => max acc e.2.2) 0
          set K_tot := (cw.map fun e => e.2.2).sum
          have hm_nS2 : 3 * m ≤ 3 * nS * nS := by
            have h1 : m ≤ nS * nS := dwCoalescePrefix_length_le nS rawEdges nS
            have h3sq : 3 * nS * nS = 3 * (nS * nS) := by ring
            omega
          have hm_le_L2 : m ≤ L ^ 2 := by
            have h1 : m ≤ nS * nS := dwCoalescePrefix_length_le nS rawEdges nS
            have h2 : nS * nS ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul hnS_L hnS_L
            omega
          -- Phase A4: polynomial cap checks
          have hcapW_le : C_w * (nS + nW + 1) ^ D_w + 1 ≤ (dwCapWPoly C_w D_w).eval L := by
            simp only [dwCapWPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
            have := Nat.mul_le_mul_left C_w (Nat.pow_le_pow_left (show nS + nW + 1 ≤ 2 * L + 1 by omega) D_w); omega
          have hcapAB_le : C_ab * (nS + 1) ^ D_ab + 1 ≤ (dwCapABPoly C_ab D_ab).eval L := by
            simp only [dwCapABPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
            have := Nat.mul_le_mul_left C_ab (Nat.pow_le_pow_left (show nS + 1 ≤ L + 1 by omega) D_ab); omega
          have hP_caps : (dwCapWPoly C_w D_w).eval L + (dwCapABPoly C_ab D_ab).eval L + D_w + D_ab + 2 * L + 100 ≤ V := by
            have : (dwCapWPoly C_w D_w).eval L + (dwCapABPoly C_ab D_ab).eval L + D_w + D_ab + 2 * L + 100 ≤
                (dwABoundPoly params C_w D_w C_ab D_ab).eval L := by
              simp only [dwABoundPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
                Polynomial.eval_C, Polynomial.eval_X]; omega
            omega
          have ht3_aZ : memRead t3.mem 2 = aZ := by rw [hM3 2 (by omega), ht2_mem_lt 2 (by omega)]; simpa using ht0_mem 2 (by simp [outBase])
          have ht3_bZ : memRead t3.mem 3 = bZ := by rw [hM3 3 (by omega), ht2_mem_lt 3 (by omega)]; simpa using ht0_mem 3 (by simp [outBase])
          obtain ⟨t4, hbt4, hmt4, hit4, hot4, hgt4, hr2_4, hext4⟩ :=
            rStageACapsCheck_execV (C_w := C_w) (D_w := D_w) (C_ab := C_ab) (D_ab := D_ab)
              (nS := nS) (nW := nW) (w_max0 := w_max0) (aZ := aZ) (bZ := bZ)
              hbt3 (by omega) (by omega) (by omega)
              (by rw [hgt3 2 (Or.inl (by decide)), hgt2 2 (Or.inl (by decide)), hgt1 2 (Or.inl (by decide)), ht0_2])
              (by rw [hgt3 3 (Or.inl (by decide)), hgt2 3 (Or.inl (by decide)), hgt1 3 (Or.inl (by decide)), ht0_3])
              (by rw [hgt3 4 (Or.inl (by decide)), hgt2 4 (Or.inl (by decide)), hgt1 4 (Or.inl (by decide)), ht0_4])
              hr6_3 ht3_aZ ht3_bZ
          have hall_rawEdges : rawEdges.all (fun e => decide (e.1 < nS ∧ e.2.1 < nS ∧ 0 < e.2.2)) = true := by
            simp only [rawEdges, List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply, decide_eq_true_eq]
            exact hall_edges
          -- Phase A5 conditional on `reg 2`
          obtain ⟨t5, hbt5, hPost5, hext5⟩ :=
            rIfNz_execV (cond := .reg 2) (K := 12 * ((dwNPoly C_w D_w).eval L + (dwKtotPoly C_w D_w).eval L + 3) + 260) hbt4
              (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hbt4.1 _) (P := Post)
              (fun hcap_nz u0 hbu0 hmu0 hiu0 hou0 hagu0 => by
                have hcaps : max 1 w_max0 ≤ C_w * (nS + nW + 1) ^ D_w ∧
                    aZ ≤ C_ab * (nS + 1) ^ D_ab ∧ bZ ≤ C_ab * (nS + 1) ^ D_ab := by
                  simp only [RTerm.eval, hr2_4] at hcap_nz; split_ifs at hcap_nz with h <;> [exact h; contradiction]
                have hw0_p : w_max0 ≤ (dwCapWPoly C_w D_w).eval L := by omega
                have haZ_p : aZ ≤ (dwCapABPoly C_ab D_ab).eval L := by omega
                have hbZ_p : bZ ≤ (dwCapABPoly C_ab D_ab).eval L := by omega
                set q := 12 + w_max0
                set N := nS * tileSize q
                set t := dwParamT params N K_tot
                set h := dwParamH params t
                set numWires := nS * (12 * q - 12) + K_tot
                set td := nS * ((12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h)) + K_tot * (8 * t + 2 + 3 * h)
                set numSites := N + 4 * td
                set bOut := dwEmbedBudget nS q t numSites aZ bZ
                have hq_p : q ≤ (dwQPoly C_w D_w).eval L := by
                  simp only [dwQPoly, Polynomial.eval_add, Polynomial.eval_C]; dsimp [q]; omega
                have hN_p : N ≤ (dwNPoly C_w D_w).eval L := by
                  simp only [dwNPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
                  have h1 : nS * (12 * q - 11) ≤ L * (12 * (dwQPoly C_w D_w).eval L) := Nat.mul_le_mul hnS_L (by omega)
                  have h2 : L * (12 * (dwQPoly C_w D_w).eval L) = 12 * L * (dwQPoly C_w D_w).eval L := by ring
                  dsimp [N, tileSize]; omega
                have hK_p : K_tot ≤ (dwKtotPoly C_w D_w).eval L := by
                  simp only [dwKtotPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
                    Polynomial.eval_C, Polynomial.eval_X]
                  have h1 : K_tot ≤ m * w_max0 := list_sum_weight_le cw w_max0 (fun e he => foldl_max_mem_le cw 0 he)
                  have h2 : m * w_max0 ≤ L ^ 2 * (dwCapWPoly C_w D_w).eval L := Nat.mul_le_mul hm_le_L2 hw0_p
                  omega
                have ht_p : t ≤ (dwTPoly params C_w D_w).eval L := by
                  simp only [dwTPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
                  have hlog := nat_log2_le_self (N + K_tot + 2)
                  have hmul : params.c_t * (Nat.log2 (N + K_tot + 2) + 1) ≤
                      params.c_t * ((dwNPoly C_w D_w).eval L + (dwKtotPoly C_w D_w).eval L + 3) :=
                    Nat.mul_le_mul_left _ (by omega)
                  dsimp [t, dwParamT]; omega
                have hh_le : 3 * h ≤ t - 2 := three_mul_dwParamH_le params (dwParamT_ge_twelve params N K_tot)
                have hnumSites_p : numSites ≤ (dwNumSitesPoly params C_w D_w).eval L := by
                  simp only [dwNumSitesPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
                  have h1 : (12 * q - 13) * (8 * t + 3) ≤ 12 * (dwQPoly C_w D_w).eval L * (8 * (dwTPoly params C_w D_w).eval L + 3) :=
                    Nat.mul_le_mul (by omega) (by omega)
                  have h2 : nS * ((12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h)) ≤
                      L * (12 * (dwQPoly C_w D_w).eval L * (8 * (dwTPoly params C_w D_w).eval L + 3) +
                        10 * (dwTPoly params C_w D_w).eval L + 2) := Nat.mul_le_mul hnS_L (by omega)
                  have h3 : K_tot * (8 * t + 2 + 3 * h) ≤ (dwKtotPoly C_w D_w).eval L * (11 * (dwTPoly params C_w D_w).eval L + 2) :=
                    Nat.mul_le_mul hK_p (by omega)
                  dsimp [numSites, td]; omega
                have hbOut_p : bOut ≤ (dwBudgetPoly params C_w D_w C_ab D_ab).eval L := by
                  simp only [dwBudgetPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
                  have h1 : (3 * q + 1) * (2 * nS) + q ≤
                      (3 * (dwQPoly C_w D_w).eval L + 1) * (2 * L) + (dwQPoly C_w D_w).eval L := by
                    have := Nat.mul_le_mul (show 3 * q + 1 ≤ 3 * (dwQPoly C_w D_w).eval L + 1 by omega)
                      (show 2 * nS ≤ 2 * L by omega); omega
                  have h2 := Nat.mul_le_mul (show 20 * t + 1 ≤ 20 * (dwTPoly params C_w D_w).eval L + 1 by omega) h1
                  dsimp [bOut, dwEmbedBudget]; omega
                have hV_p5 : bOut + N + K_tot + params.c_t + params.c_t0 + params.c_h_num * (8 * t + 2) +
                    2 * params.c_h_den + 100 ≤ V := by
                  have hch : params.c_h_num * (8 * t + 2) ≤ params.c_h_num * (8 * (dwTPoly params C_w D_w).eval L + 2) :=
                    Nat.mul_le_mul_left _ (by omega)
                  have hB_ev : (dwBudgetPoly params C_w D_w C_ab D_ab).eval L + (dwNPoly C_w D_w).eval L +
                      (dwKtotPoly C_w D_w).eval L + params.c_h_num * (8 * (dwTPoly params C_w D_w).eval L + 2) +
                      (2 * params.c_h_den + params.c_t + params.c_t0 + 100) ≤
                      (dwABoundPoly params C_w D_w C_ab D_ab).eval L := by
                    simp only [dwABoundPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
                      Polynomial.eval_C, Polynomial.eval_X]; omega
                  omega
                have hu0_mem : u0.mem = t3.mem := hmu0.trans hmt4
                obtain ⟨u1, hbu1, hiu1, hou1, hu1_2, hu1_18, hu1_19, hu1_20, hu1_hdr, hu1_pres, hexu1⟩ :=
                  rStageAParamsAndHeader_execV (params := params) (nS := nS) (m := m) (w_max0 := w_max0)
                    (K_tot := K_tot) (outBase := outBase) (aZ := aZ) (bZ := bZ) hbu0 h1nS
                    (by rw [hagu0 (uReg 2) (by decide), hr2_4]; simp [hcaps])
                    (by rw [hagu0 (uReg 3) (by decide), hgt4 3 (Or.inr (Or.inl rfl)),
                          hgt3 3 (Or.inl (by decide)), hgt2 3 (Or.inl (by decide)), hgt1 3 (Or.inl (by decide)), ht0_3])
                    (by rw [hagu0 (uReg 5) (by decide), hgt4 5 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hr5_3])
                    (by rw [hagu0 (uReg 6) (by decide), hgt4 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hr6_3])
                    (by rw [hagu0 (uReg 18) (by decide), hgt4 18 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), hr18_3])
                    (by rw [hagu0 (uReg 19) (by decide), hgt4 19 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))),
                          hgt3 19 (Or.inr rfl), hgt2 19 (Or.inr rfl), hgt1 19 (Or.inr rfl), ht0_19])
                    (by rw [hu0_mem]; exact ht3_aZ) (by rw [hu0_mem]; exact ht3_bZ)
                    (by omega) (by omega) hV_p5
                let xsZ := ((List.range nS).map fun i => rest.getD (2 * i) 0).map zDec
                let ysZ := ((List.range nS).map fun i => rest.getD (2 * i + 1) 0).map zDec
                let compXs := xsZ.map (sec8Compress1DVal xsZ)
                let compYs := ysZ.map (sec8Compress1DVal ysZ)
                let compSitesFlat := (List.range nS).flatMap fun i => [compXs.getD i 0, compYs.getD i 0]
                let cwFlat := cw.flatMap fun e => [e.1, e.2.1, e.2.2]
                let outXs := [nS, m, q, t, h, aZ, bZ, N, K_tot, numWires, numSites] ++ compSitesFlat ++ cwFlat
                have hraw_eq : dwStageARaw params C_w D_w C_ab D_ab (nS :: nW :: aZ :: bZ :: rest) = some (bOut, outXs) := by
                  unfold dwStageARaw; dsimp only
                  simp only [h1nS, hrest_len, and_self, ↓reduceIte]
                  change (if rawEdges.all (fun e => decide (e.1 < nS ∧ e.2.1 < nS ∧ 0 < e.2.2)) = true then _ else none) = _
                  simp only [hall_rawEdges, ↓reduceIte]
                  change (if max 1 w_max0 ≤ C_w * (nS + nW + 1) ^ D_w ∧
                      aZ ≤ C_ab * (nS + 1) ^ D_ab ∧ bZ ≤ C_ab * (nS + 1) ^ D_ab then _ else none) = _
                  simp only [hcaps, and_self, ↓reduceIte]; rfl
                have hcs_len : compSitesFlat.length = 2 * nS := by
                  simpa [compSitesFlat] using flatMap_pair_len (List.range nS) (fun i => compXs.getD i 0) (fun i => compYs.getD i 0)
                have hcw_len : cwFlat.length = 3 * m := flatMap_triple_len cw _ _ _
                have houtXs_len : outXs.length = 11 + 2 * nS + 3 * m := by
                  simp only [outXs, List.length_append, List.length_cons, List.length_nil, hcs_len, hcw_len]
                have hxsZ_eq : xsZ = (List.range nS).map fun i => zDec (arrX i) := by simp [xsZ, arrX, List.map_map]
                have hysZ_eq : ysZ = (List.range nS).map fun i => zDec (arrY i) := by simp [ysZ, arrY, List.map_map]
                have hmem_out : ∀ j (hj : j < outXs.length), memRead u1.mem (outBase + j) = outXs[j]'hj := by
                  intro j hj
                  by_cases hj11 : j < 11
                  · rw [hu1_hdr j hj11]
                    have h1 : ([nS, m, q, t, h, aZ, bZ, N, K_tot, numWires, numSites] : List ℕ).length = 11 := rfl
                    simp only [outXs, List.append_assoc]
                    rw [List.getElem_append_left (by rw [h1]; exact hj11)]
                  · by_cases hj2 : j < 11 + 2 * nS
                    · set idx := j - 11
                      have hidx : idx < 2 * nS := by omega
                      have hi : idx / 2 < nS := by omega
                      have hcx : compXs.getD (idx / 2) 0 = sec8Compress1DVal xsZ (zDec (arrX (idx / 2))) := by
                        rw [List.getD_eq_getElem _ _ (by simp [compXs, xsZ]; exact hi)]; simp [compXs, xsZ, arrX]
                      have hcy : compYs.getD (idx / 2) 0 = sec8Compress1DVal ysZ (zDec (arrY (idx / 2))) := by
                        rw [List.getD_eq_getElem _ _ (by simp [compYs, ysZ]; exact hi)]; simp [compYs, ysZ, arrY]
                      have hpair := flatMap_pair_getD (List.range nS) (fun i => compXs.getD i 0) (fun i => compYs.getD i 0) (by simp; exact hi)
                      simp only [List.getElem_range] at hpair
                      have hget_out : outXs[j]'hj = compSitesFlat.getD idx 0 := by
                        have h1 : ([nS, m, q, t, h, aZ, bZ, N, K_tot, numWires, numSites] : List ℕ).length = 11 := rfl
                        rw [← List.getD_eq_getElem outXs 0 hj]
                        simp only [outXs, List.append_assoc]
                        rw [getD_append_right _ _ _ (by rw [h1]; omega), h1, getD_append_left _ _ _ (by omega)]
                      rw [hget_out, hu1_pres _ (Or.inr (by omega)), hu0_mem, hM3 _ (by omega)]
                      rcases Nat.mod_two_eq_zero_or_one idx with hm2 | hm2
                      · have hid : idx = 2 * (idx / 2) := by omega
                        have had : outBase + j = outBase + 11 + 0 + 2 * (idx / 2) := by omega
                        rw [hid, had, hMY _ (fun i' _ => by omega), hWX (idx / 2) hi, hpair.1, hcx, hxsZ_eq]
                      · have hid : idx = 2 * (idx / 2) + 1 := by omega
                        have had : outBase + j = outBase + 11 + 1 + 2 * (idx / 2) := by omega
                        rw [hid, had, hWY (idx / 2) hi, hpair.2, hcy, hysZ_eq]
                    · set idx := j - (11 + 2 * nS)
                      have hidx : idx < 3 * m := by omega
                      have hk : idx / 3 < m := by omega
                      have htr := flatMap_triple_getD cw (fun e => e.1) (fun e => e.2.1) (fun e => e.2.2) hk
                      have hget_out : outXs[j]'hj = cwFlat.getD idx 0 := by
                        have h1 : ([nS, m, q, t, h, aZ, bZ, N, K_tot, numWires, numSites] ++ compSitesFlat).length = 11 + 2 * nS := by
                          simp only [List.length_append, List.length_cons, List.length_nil, hcs_len]
                        rw [← List.getD_eq_getElem outXs 0 hj]
                        dsimp only [outXs]
                        rw [getD_append_right _ _ _ (by rw [h1]; omega), h1]
                      rw [hget_out, hu1_pres _ (Or.inr (by omega)), hu0_mem]
                      have hrem : idx % 3 = 0 ∨ idx % 3 = 1 ∨ idx % 3 = 2 := by omega
                      rcases hrem with hr | hr | hr
                      · have hid : idx = 3 * (idx / 3) := by omega
                        have had : outBase + j = outBase + 11 + 2 * nS + 3 * (idx / 3) := by omega
                        rw [hid, had, (hcw3 (idx / 3) hk).1, htr.1]
                      · have hid : idx = 3 * (idx / 3) + 1 := by omega
                        have had : outBase + j = outBase + 11 + 2 * nS + 3 * (idx / 3) + 1 := by omega
                        rw [hid, had, (hcw3 (idx / 3) hk).2.1, htr.2.1]
                      · have hid : idx = 3 * (idx / 3) + 2 := by omega
                        have had : outBase + j = outBase + 11 + 2 * nS + 3 * (idx / 3) + 2 := by omega
                        rw [hid, had, (hcw3 (idx / 3) hk).2.2, htr.2.2]
                refine ⟨u1, hbu1, ⟨hou1.trans (hou0.trans (hot4.trans (hot3.trans (hot2.trans (hot1.trans (hot0.trans ho1)))))), ?_⟩,
                  hexu1.mono (by have := nat_log2_le_self (N + K_tot + 2); dsimp only [N, q] at *; omega) le_rfl le_rfl⟩
                rw [hraw_eq]; dsimp only
                refine ⟨hu1_2, hu1_18, outBase, hu1_19, by rw [hu1_20, houtXs_len], ?_, ?_, ?_, hmem_out⟩
                · simp only [dwAStepsPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
                    Polynomial.eval_C, Polynomial.eval_X]; omega
                · rw [houtXs_len]
                  simp only [dwAStepsPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
                    Polynomial.eval_C, Polynomial.eval_X]; omega
                · rw [houtXs_len]; omega)
              (fun hcap_z u0 hbu0 hmu0 hiu0 hou0 hagu0 => by
                have hncaps : ¬ (max 1 w_max0 ≤ C_w * (nS + nW + 1) ^ D_w ∧
                    aZ ≤ C_ab * (nS + 1) ^ D_ab ∧ bZ ≤ C_ab * (nS + 1) ^ D_ab) := by
                  simp only [RTerm.eval, hr2_4] at hcap_z; intro h; simp [h] at hcap_z
                have hraw_none : dwStageARaw params C_w D_w C_ab D_ab (nS :: nW :: aZ :: bZ :: rest) = none := by
                  unfold dwStageARaw; dsimp only
                  simp only [h1nS, hrest_len, and_self, ↓reduceIte]
                  change (if rawEdges.all (fun e => decide (e.1 < nS ∧ e.2.1 < nS ∧ 0 < e.2.2)) = true then _ else none) = _
                  simp only [hall_rawEdges, ↓reduceIte]
                  change (if max 1 w_max0 ≤ C_w * (nS + nW + 1) ^ D_w ∧
                      aZ ≤ C_ab * (nS + 1) ^ D_ab ∧ bZ ≤ C_ab * (nS + 1) ^ D_ab then _ else none) = _
                  simp only [hncaps, ↓reduceIte]
                refine ⟨u0, hbu0, ⟨hou0.trans (hot4.trans (hot3.trans (hot2.trans (hot1.trans (hot0.trans ho1))))), ?_⟩,
                  (ExecV.skip hbu0).mono (by omega) le_rfl le_rfl⟩
                rw [hraw_none]; dsimp only
                rw [hagu0 (uReg 2) (by decide), hr2_4, ite_eq_right hncaps])
          refine ⟨t5, hbt5, hPost5, (hext1.seq (hext2.seq (hext3.seq (hext4.seq hext5)))).mono ?_ le_rfl le_rfl⟩
          simp only [RTerm.steps, K_body]
          have h1 : nS ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left hnS_L 3
          have h2 : nS ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hnS_L 2
          have h3 : nS ^ 2 * nW ≤ L ^ 3 := by rw [show L ^ 3 = L ^ 2 * L by ring]; exact Nat.mul_le_mul h2 hnW_L
          have h50 : 50 * nS ^ 2 * nW = 50 * (nS ^ 2 * nW) := by ring
          omega)
        (fun hok_z t0 hbt0 hmt0 hit0 hot0 hagt0 => by
          have hp1_false : stageAOkBool xs = false := by
            cases h : stageAOkBool xs
            · rfl
            · simp only [h, ↓reduceIte] at hok1; simp [RTerm.eval, hok1.1] at hok_z
          have hraw_none : dwStageARaw params C_w D_w C_ab D_ab xs = none := dwStageARaw_eq_none_of_not_ok hp1_false
          refine ⟨t0, hbt0, ⟨hot0.trans ho1, ?_⟩, (ExecV.skip hbt0).mono (by omega) le_rfl le_rfl⟩
          rw [hraw_none]; dsimp only
          rw [hagt0 (uReg 2) (by decide)]; simpa [hp1_false] using hok1)
    exact ⟨sEnd, hbEnd, hPost.1, hPost.2, (hx1.seq hxIf).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

/-! ============================================================================
    SECTION 5: STAGE B RAM COMPILER (`dwStageBFn_polyTimeComputable`)
    ============================================================================ -/

private lemma rAssertBool_chain (p : Prop) [Decidable p] {r2 : ℕ} {q : Prop} [Decidable q]
    (hr2 : r2 = if q then 1 else 0) :
    (if (if p then 1 else 0) ≠ 0 then r2 else 0) = if q ∧ p then 1 else 0 := by
  rw [hr2]; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private lemma rAssertZeroLt_chain (a b : ℕ) {r2 : ℕ} {q : Prop} [Decidable q]
    (hr2 : r2 = if q then 1 else 0) :
    (if (if a < b then 1 else 0) = 0 then r2 else 0) = if q ∧ b ≤ a then 1 else 0 := by
  rw [hr2]; by_cases h : b ≤ a <;> by_cases hq : q <;> simp [hq, show a < b ↔ ¬ b ≤ a by omega, h]

private lemma nat_le_cube (L : ℕ) : L ≤ L ^ 3 ∧ L ^ 2 ≤ L ^ 3 := by
  rcases L with _ | L'
  · simp
  · constructor
    · calc L' + 1 = (L' + 1) * 1 := by ring
        _ ≤ (L' + 1) * ((L' + 1) * (L' + 1)) := Nat.mul_le_mul_left _ (Nat.mul_pos (by omega) (by omega))
        _ = (L' + 1) ^ 3 := by ring
    · calc (L' + 1) ^ 2 = (L' + 1) ^ 2 * 1 := by ring
        _ ≤ (L' + 1) ^ 2 * (L' + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = (L' + 1) ^ 3 := by ring

private lemma memRead_append_slice {m : List ℕ} {p0 : ℕ} {L1 L2 : List ℕ}
    (h1 : ∀ a (ha : a < L1.length), memRead m (p0 + a) = L1[a]'ha)
    (h2 : ∀ b (hb : b < L2.length), memRead m (p0 + L1.length + b) = L2[b]'hb) :
    ∀ c (hc : c < (L1 ++ L2).length), memRead m (p0 + c) = (L1 ++ L2)[c]'hc := by
  intro c hc
  by_cases hlt : c < L1.length
  · rw [List.getElem_append_left hlt]; exact h1 c hlt
  · rw [List.getElem_append_right (by omega)]
    have heq : p0 + c = p0 + L1.length + (c - L1.length) := by omega
    rw [heq]; exact h2 (c - L1.length) (by rw [List.length_append] at hc; omega)

private lemma memRead_pair_write {m : List ℕ} {p0 a b : ℕ} :
    ∀ k (hk : k < ([a, b] : List ℕ).length),
      memRead (memWrite (memWrite m p0 a) (p0 + 1) b) (p0 + k) = ([a, b] : List ℕ)[k]'hk := by
  intro k hk
  have hk2 : k < 2 := hk
  interval_cases k
  · rw [add_zero, memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_self]; rfl
  · rw [memRead_memWrite_self]; rfl

private lemma memRead_triple_write {m : List ℕ} {p0 a b c : ℕ} :
    ∀ k (hk : k < ([a, b, c] : List ℕ).length),
      memRead (memWrite (memWrite (memWrite m p0 a) (p0 + 1) b) (p0 + 2) c) (p0 + k) = ([a, b, c] : List ℕ)[k]'hk := by
  intro k hk
  have hk3 : k < 3 := hk
  interval_cases k
  · rw [add_zero, memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_self]; rfl
  · rw [memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_self]; rfl
  · rw [memRead_memWrite_self]; rfl

private def stageBOkProp (budget : ℕ) (xs : List ℕ) : Prop :=
  11 ≤ xs.length ∧
  let nS := xs.getD 0 0
  let m := xs.getD 1 0
  let q := xs.getD 2 0
  let t := xs.getD 3 0
  let h := xs.getD 4 0
  let N := xs.getD 7 0
  let K_tot := xs.getD 8 0
  let numWires := xs.getD 9 0
  let numSites := xs.getD 10 0
  1 ≤ nS ∧ 12 ≤ q ∧ 12 ≤ t ∧ 3 * h + 2 ≤ t ∧
  xs.length = 11 + 2 * nS + 3 * m ∧
  N = nS * (12 * q - 11) ∧
  numWires = nS * (12 * q - 12) + K_tot ∧
  nS ≤ budget ∧ m ≤ budget ∧ q ≤ budget ∧ t ≤ budget ∧
  N ≤ budget ∧ K_tot ≤ budget ∧ numWires ≤ budget ∧ numSites ≤ budget ∧
  (20 * t + 1) * ((3 * q + 1) * (2 * nS) + q) + 7 ≤ budget ∧
  (∀ i < nS, xs.getD (11 + 2 * i) 0 ≤ 2 * nS ∧ xs.getD (11 + 2 * i + 1) 0 ≤ 2 * nS) ∧
  (∀ j < m, xs.getD (11 + 2 * nS + 3 * j) 0 < nS ∧
            xs.getD (11 + 2 * nS + 3 * j + 1) 0 < nS ∧
            1 ≤ xs.getD (11 + 2 * nS + 3 * j + 2) 0 ∧
            12 + xs.getD (11 + 2 * nS + 3 * j + 2) 0 ≤ q) ∧
  ((List.range m).map fun j => xs.getD (11 + 2 * nS + 3 * j + 2) 0).sum = K_tot

private instance (budget : ℕ) (xs : List ℕ) : Decidable (stageBOkProp budget xs) := by
  unfold stageBOkProp; infer_instance

private lemma dwStageBRaw_eq_some_iff (budget : ℕ) (xs : List ℕ) :
    (stageBOkProp budget xs →
      dwStageBRaw budget xs = some (budget,
        [xs.getD 0 0, xs.getD 2 0, xs.getD 3 0, xs.getD 4 0, xs.getD 5 0, xs.getD 6 0,
         xs.getD 7 0, xs.getD 9 0, xs.getD 10 0] ++
        stageBCoarseCenters budget (xs.getD 2 0) xs (xs.getD 0 0) ++
        stageBInternalEdges (xs.getD 2 0) (xs.getD 0 0) ++
        stageBContactEdges (xs.getD 2 0) xs (xs.getD 0 0) (xs.getD 1 0))) ∧
    (¬ stageBOkProp budget xs → dwStageBRaw budget xs = none) := by
  have h1 : ∀ (nS : ℕ),
      ((List.range nS).all fun i => decide (xs.getD (11 + 2 * i) 0 ≤ 2 * nS ∧ xs.getD (11 + 2 * i + 1) 0 ≤ 2 * nS)) = true ↔
      (∀ i < nS, xs.getD (11 + 2 * i) 0 ≤ 2 * nS ∧ xs.getD (11 + 2 * i + 1) 0 ≤ 2 * nS) := by
    intro nS; simp [List.all_eq_true]
  have h2 : ∀ (nS m q : ℕ),
      ((List.range m).all fun j => decide (xs.getD (11 + 2 * nS + 3 * j) 0 < nS ∧
        xs.getD (11 + 2 * nS + 3 * j + 1) 0 < nS ∧
        1 ≤ xs.getD (11 + 2 * nS + 3 * j + 2) 0 ∧
        12 + xs.getD (11 + 2 * nS + 3 * j + 2) 0 ≤ q)) = true ↔
      (∀ j < m, xs.getD (11 + 2 * nS + 3 * j) 0 < nS ∧
        xs.getD (11 + 2 * nS + 3 * j + 1) 0 < nS ∧
        1 ≤ xs.getD (11 + 2 * nS + 3 * j + 2) 0 ∧
        12 + xs.getD (11 + 2 * nS + 3 * j + 2) 0 ≤ q) := by
    intro nS m q; simp [List.all_eq_true]
  constructor
  · intro hok
    rcases hok with ⟨h11, hnS, hq, ht, hh, hlen, hN, hW, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hbd, hs1, hs2, hsum⟩
    unfold dwStageBRaw
    rw [ite_eq_left h11]; dsimp only
    rw [ite_eq_left ⟨hnS, hq, ht, hh, hlen, hN, hW, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hbd,
      (h1 _).mpr hs1, (h2 _ _ _).mpr hs2, hsum⟩]
  · intro hnok
    unfold dwStageBRaw
    by_cases h11 : 11 ≤ xs.length
    · rw [ite_eq_left h11]; dsimp only
      rw [ite_eq_right]
      intro hc; apply hnok
      rcases hc with ⟨hnS, hq, ht, hh, hlen, hN, hW, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hbd, hs1, hs2, hsum⟩
      exact ⟨h11, hnS, hq, ht, hh, hlen, hN, hW, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hbd,
        (h1 _).mp hs1, (h2 _ _ _).mp hs2, hsum⟩
    · rw [ite_eq_right h11]

/-! #### Phase B1: Stage B Validation (`rStageBValidate`) -/

private def rStageBCheckBounds : RAMProg 32 :=
  rSeq [
    rAssign 3 (.load (.const 0)),
    rAssign 4 (.load (.const 1)),
    rAssign 5 (.load (.const 2)),
    rAssign 6 (.load (.const 3)),
    rAssign 7 (.load (.const 4)),
    rAssign 8 (.load (.const 7)),
    rAssign 9 (.load (.const 8)),
    rAssign 10 (.load (.const 9)),
    rAssign 11 (.load (.const 10)),
    rAssign 19 (.reg 1),
    rAssertNz 2 (.lt (.const 0) (.reg 3)),
    rAssertNz 2 (.lt (.const 11) (.reg 5)),
    rAssertNz 2 (.lt (.const 11) (.reg 6)),
    rAssertZero 2 (.lt (.reg 0) (.reg 3)),
    rAssertZero 2 (.lt (.reg 0) (.reg 4)),
    rAssertZero 2 (.lt (.reg 0) (.reg 5)),
    rAssertZero 2 (.lt (.reg 0) (.reg 6)),
    rAssertZero 2 (.lt (.reg 0) (.reg 8)),
    rAssertZero 2 (.lt (.reg 0) (.reg 9)),
    rAssertZero 2 (.lt (.reg 0) (.reg 10)),
    rAssertZero 2 (.lt (.reg 0) (.reg 11))
  ]

private def rStageBCheckEqs : RAMProg 32 :=
  rSeq [
    rAssertZero 2 (.lt (.reg 6) (.add (.mul (.const 3) (.reg 7)) (.const 2))),
    rAssertNz 2 (.eq (.reg 1) (.add (.const 11) (.add (.mul (.const 2) (.reg 3)) (.mul (.const 3) (.reg 4))))),
    rAssertNz 2 (.eq (.reg 8) (.mul (.reg 3) (.sub (.mul (.const 12) (.reg 5)) (.const 11)))),
    rAssertNz 2 (.eq (.reg 10) (.add (.mul (.reg 3) (.sub (.mul (.const 12) (.reg 5)) (.const 12))) (.reg 9))),
    rAssign 12 (.add (.mul (.add (.mul (.const 3) (.reg 5)) (.const 1)) (.mul (.const 2) (.reg 3))) (.reg 5)),
    rAssign 12 (.add (.mul (.add (.mul (.const 20) (.reg 6)) (.const 1)) (.reg 12)) (.const 7)),
    rAssertZero 2 (.lt (.reg 0) (.reg 12))
  ]

private def rStageBCheckArrays : RAMProg 32 :=
  rSeq [
    rFor 12 13 (.reg 3) (rSeq [
      rAssign 14 (.add (.const 11) (.mul (.const 2) (.reg 12))),
      rAssign 15 (.load (.reg 14)),
      rAssign 16 (.load (.add (.reg 14) (.const 1))),
      rAssertZero 2 (.lt (.mul (.const 2) (.reg 3)) (.reg 15)),
      rAssertZero 2 (.lt (.mul (.const 2) (.reg 3)) (.reg 16))
    ]),
    rAssign 17 (.const 0),
    rFor 12 13 (.reg 4) (rSeq [
      rAssign 14 (.add (.const 11) (.add (.mul (.const 2) (.reg 3)) (.mul (.const 3) (.reg 12)))),
      rAssign 15 (.load (.reg 14)),
      rAssign 16 (.load (.add (.reg 14) (.const 1))),
      rAssign 18 (.load (.add (.reg 14) (.const 2))),
      rAssertNz 2 (.lt (.reg 15) (.reg 3)),
      rAssertNz 2 (.lt (.reg 16) (.reg 3)),
      rAssertNz 2 (.lt (.const 0) (.reg 18)),
      rAssertZero 2 (.lt (.reg 5) (.add (.const 12) (.reg 18))),
      rIfNz (.reg 2) (rAssign 17 (.add (.reg 17) (.reg 18))) .skip
    ]),
    rAssertNz 2 (.eq (.reg 17) (.reg 9))
  ]

private def rStageBValidate : RAMProg 32 :=
  rIfNz (.lt (.const 10) (.reg 1))
    (rSeq [
      rStageBCheckBounds,
      rIfNz (.reg 2) (rSeq [
        rStageBCheckEqs,
        rIfNz (.reg 2) rStageBCheckArrays .skip
      ]) .skip
    ])
    (rAssign 2 (.const 0))

private lemma rStageBCheckBounds_execV {budget V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (h11 : 11 ≤ xs.length) (hV : 20 ≤ V)
    (hr0 : s.regs (uReg 0) = budget) (hr1 : s.regs (uReg 1) = xs.length) (hr2 : s.regs (uReg 2) = 1)
    (hmem : ∀ j (hj : j < xs.length), memRead s.mem j = xs[j]'hj) :
    let nS := xs.getD 0 0; let m := xs.getD 1 0; let q := xs.getD 2 0; let t := xs.getD 3 0
    let h := xs.getD 4 0; let N := xs.getD 7 0; let K_tot := xs.getD 8 0
    let numWires := xs.getD 9 0; let numSites := xs.getD 10 0
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 0) = budget ∧ s'.regs (uReg 1) = xs.length ∧ s'.regs (uReg 19) = xs.length ∧
      s'.regs (uReg 3) = nS ∧ s'.regs (uReg 4) = m ∧ s'.regs (uReg 5) = q ∧
      s'.regs (uReg 6) = t ∧ s'.regs (uReg 7) = h ∧ s'.regs (uReg 8) = N ∧
      s'.regs (uReg 9) = K_tot ∧ s'.regs (uReg 10) = numWires ∧ s'.regs (uReg 11) = numSites ∧
      s'.regs (uReg 2) = (if (1 ≤ nS ∧ 12 ≤ q ∧ 12 ≤ t ∧
          nS ≤ budget ∧ m ≤ budget ∧ q ≤ budget ∧ t ≤ budget ∧
          N ≤ budget ∧ K_tot ≤ budget ∧ numWires ≤ budget ∧ numSites ≤ budget) then 1 else 0) ∧
      ExecV rStageBCheckBounds s s' 120 V M := by
  intro nS m q t h N K_tot numWires numSites
  have hload : ∀ (dst : UReg) (idx : ℕ) (st : RAMState 32),
      ValBounded st V M → st.mem = s.mem → idx < 11 →
      ∃ st' : RAMState 32, ValBounded st' V M ∧
        st'.mem = s.mem ∧ st'.inp = st.inp ∧ st'.out = st.out ∧
        st'.regs (uReg dst) = xs.getD idx 0 ∧
        (∀ r : UReg, r ≠ dst → st'.regs (uReg r) = st.regs (uReg r)) ∧
        ExecV (rAssign dst (.load (.const idx))) st st' 4 V M := by
    intro dst idx st hst hm hidx
    obtain ⟨st', hbd', hm', hi', ho', hrd, hag', hx'⟩ :=
      rAssign_execV (dst := dst) (e := .load (.const idx)) hst (by simp [RTerm.depth])
        (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hst.memRead_le _⟩)
    refine ⟨st', hbd', hm'.trans hm, hi', ho', ?_, hag', hx'.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
    rw [hrd, RTerm.eval, RTerm.eval, hm, hmem idx (by omega), List.getD_eq_getElem _ _ (by omega)]
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr3_1, hag1, hx1⟩ := hload 3 0 s hs rfl (by omega)
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr4_2, hag2, hx2⟩ := hload 4 1 s1 hb1 hm1 (by omega)
  obtain ⟨s3, hb3, hm3, hi3, ho3, hr5_3, hag3, hx3⟩ := hload 5 2 s2 hb2 hm2 (by omega)
  obtain ⟨s4, hb4, hm4, hi4, ho4, hr6_4, hag4, hx4⟩ := hload 6 3 s3 hb3 hm3 (by omega)
  obtain ⟨s5, hb5, hm5, hi5, ho5, hr7_5, hag5, hx5⟩ := hload 7 4 s4 hb4 hm4 (by omega)
  obtain ⟨s6, hb6, hm6, hi6, ho6, hr8_6, hag6, hx6⟩ := hload 8 7 s5 hb5 hm5 (by omega)
  obtain ⟨s7, hb7, hm7, hi7, ho7, hr9_7, hag7, hx7⟩ := hload 9 8 s6 hb6 hm6 (by omega)
  obtain ⟨s8, hb8, hm8, hi8, ho8, hr10_8, hag8, hx8⟩ := hload 10 9 s7 hb7 hm7 (by omega)
  obtain ⟨s9, hb9, hm9, hi9, ho9, hr11_9, hag9, hx9⟩ := hload 11 10 s8 hb8 hm8 (by omega)
  obtain ⟨s10, hb10, hm10, hi10, ho10, hr19_10, hag10, hx10⟩ :=
    rAssign_execV (dst := 19) (e := .reg 1) hb9 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hb9.1 _)
  have h10_0 : s10.regs (uReg 0) = budget := by
    rw [hag10 0 (by decide), hag9 0 (by decide), hag8 0 (by decide), hag7 0 (by decide), hag6 0 (by decide),
      hag5 0 (by decide), hag4 0 (by decide), hag3 0 (by decide), hag2 0 (by decide), hag1 0 (by decide), hr0]
  have h10_1 : s10.regs (uReg 1) = xs.length := by
    rw [hag10 1 (by decide), hag9 1 (by decide), hag8 1 (by decide), hag7 1 (by decide), hag6 1 (by decide),
      hag5 1 (by decide), hag4 1 (by decide), hag3 1 (by decide), hag2 1 (by decide), hag1 1 (by decide), hr1]
  have h10_2 : s10.regs (uReg 2) = if True then 1 else 0 := by
    rw [hag10 2 (by decide), hag9 2 (by decide), hag8 2 (by decide), hag7 2 (by decide), hag6 2 (by decide),
      hag5 2 (by decide), hag4 2 (by decide), hag3 2 (by decide), hag2 2 (by decide), hag1 2 (by decide), hr2]; rfl
  have h10_3 : s10.regs (uReg 3) = nS := by
    rw [hag10 3 (by decide), hag9 3 (by decide), hag8 3 (by decide), hag7 3 (by decide), hag6 3 (by decide),
      hag5 3 (by decide), hag4 3 (by decide), hag3 3 (by decide), hag2 3 (by decide), hr3_1]
  have h10_4 : s10.regs (uReg 4) = m := by
    rw [hag10 4 (by decide), hag9 4 (by decide), hag8 4 (by decide), hag7 4 (by decide), hag6 4 (by decide),
      hag5 4 (by decide), hag4 4 (by decide), hag3 4 (by decide), hr4_2]
  have h10_5 : s10.regs (uReg 5) = q := by
    rw [hag10 5 (by decide), hag9 5 (by decide), hag8 5 (by decide), hag7 5 (by decide), hag6 5 (by decide),
      hag5 5 (by decide), hag4 5 (by decide), hr5_3]
  have h10_6 : s10.regs (uReg 6) = t := by
    rw [hag10 6 (by decide), hag9 6 (by decide), hag8 6 (by decide), hag7 6 (by decide), hag6 6 (by decide),
      hag5 6 (by decide), hr6_4]
  have h10_7 : s10.regs (uReg 7) = h := by
    rw [hag10 7 (by decide), hag9 7 (by decide), hag8 7 (by decide), hag7 7 (by decide), hag6 7 (by decide), hr7_5]
  have h10_8 : s10.regs (uReg 8) = N := by
    rw [hag10 8 (by decide), hag9 8 (by decide), hag8 8 (by decide), hag7 8 (by decide), hr8_6]
  have h10_9 : s10.regs (uReg 9) = K_tot := by
    rw [hag10 9 (by decide), hag9 9 (by decide), hag8 9 (by decide), hr9_7]
  have h10_10 : s10.regs (uReg 10) = numWires := by
    rw [hag10 10 (by decide), hag9 10 (by decide), hr10_8]
  have h10_11 : s10.regs (uReg 11) = numSites := by rw [hag10 11 (by decide), hr11_9]
  have h10_19 : s10.regs (uReg 19) = xs.length := by
    rw [hr19_10, RTerm.eval, hag9 1 (by decide), hag8 1 (by decide), hag7 1 (by decide), hag6 1 (by decide),
      hag5 1 (by decide), hag4 1 (by decide), hag3 1 (by decide), hag2 1 (by decide), hag1 1 (by decide), hr1]
  have hnz_const : ∀ (c v : ℕ) (rVal : UReg) (P : Prop) [Decidable P] (st : RAMState 32),
      ValBounded st V M → c ≤ V → st.regs (uReg rVal) = v → st.regs (uReg 2) = (if P then 1 else 0) →
      ∃ st' : RAMState 32, ValBounded st' V M ∧
        st'.mem = st.mem ∧ st'.inp = st.inp ∧ st'.out = st.out ∧
        st'.regs (uReg 2) = (if P ∧ c < v then 1 else 0) ∧
        (∀ r : UReg, r ≠ 2 → st'.regs (uReg r) = st.regs (uReg r)) ∧
        ExecV (rAssertNz 2 (.lt (.const c) (.reg rVal))) st st' 6 V M := by
    intro c v rVal P _ st hst hc hrv hr2s
    obtain ⟨st', hb', hm', hi', ho', hr2', hag', hx'⟩ :=
      rAssertNz_execV (rOk := 2) (cond := .lt (.const c) (.reg rVal)) hst (by simp [RTerm.depth])
        (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hc, hst.1 _⟩, ?_⟩; split_ifs <;> omega)
    refine ⟨st', hb', hm', hi', ho', ?_, hag', hx'.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
    rw [hr2']; simp only [RTerm.eval, hrv]; exact rAssertBool_chain _ hr2s
  have hz_reg : ∀ (v : ℕ) (rVal : UReg) (P : Prop) [Decidable P] (st : RAMState 32),
      ValBounded st V M → st.regs (uReg 0) = budget → st.regs (uReg rVal) = v →
      st.regs (uReg 2) = (if P then 1 else 0) →
      ∃ st' : RAMState 32, ValBounded st' V M ∧
        st'.mem = st.mem ∧ st'.inp = st.inp ∧ st'.out = st.out ∧
        st'.regs (uReg 2) = (if P ∧ v ≤ budget then 1 else 0) ∧
        (∀ r : UReg, r ≠ 2 → st'.regs (uReg r) = st.regs (uReg r)) ∧
        ExecV (rAssertZero 2 (.lt (.reg 0) (.reg rVal))) st st' 6 V M := by
    intro v rVal P _ st hst h0 hrv hr2s
    obtain ⟨st', hb', hm', hi', ho', hr2', hag', hx'⟩ :=
      rAssertZero_execV (rOk := 2) (cond := .lt (.reg 0) (.reg rVal)) hst (by simp [RTerm.depth])
        (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hst.1 _, hst.1 _⟩, ?_⟩; split_ifs <;> omega)
    refine ⟨st', hb', hm', hi', ho', ?_, hag', hx'.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
    rw [hr2']; simp only [RTerm.eval, h0, hrv]; exact rAssertZeroLt_chain _ _ hr2s
  obtain ⟨a1, hba1, hma1, hia1, hoa1, ha1_2, haga1, hxa1⟩ := hnz_const 0 nS 3 _ s10 hb10 (by omega) h10_3 h10_2
  obtain ⟨a2, hba2, hma2, hia2, hoa2, ha2_2, haga2, hxa2⟩ := hnz_const 11 q 5 _ a1 hba1 (by omega) (by rw [haga1 5 (by decide), h10_5]) ha1_2
  obtain ⟨a3, hba3, hma3, hia3, hoa3, ha3_2, haga3, hxa3⟩ := hnz_const 11 t 6 _ a2 hba2 (by omega) (by rw [haga2 6 (by decide), haga1 6 (by decide), h10_6]) ha2_2
  have ha3_k : ∀ r : UReg, r ≠ 2 → a3.regs (uReg r) = s10.regs (uReg r) := fun r hr => by rw [haga3 r hr, haga2 r hr, haga1 r hr]
  obtain ⟨a4, hba4, hma4, hia4, hoa4, ha4_2, haga4, hxa4⟩ := hz_reg nS 3 _ a3 hba3 (by rw [ha3_k 0 (by decide), h10_0]) (by rw [ha3_k 3 (by decide), h10_3]) ha3_2
  obtain ⟨a5, hba5, hma5, hia5, hoa5, ha5_2, haga5, hxa5⟩ := hz_reg m 4 _ a4 hba4 (by rw [haga4 0 (by decide), ha3_k 0 (by decide), h10_0]) (by rw [haga4 4 (by decide), ha3_k 4 (by decide), h10_4]) ha4_2
  obtain ⟨a6, hba6, hma6, hia6, hoa6, ha6_2, haga6, hxa6⟩ := hz_reg q 5 _ a5 hba5 (by rw [haga5 0 (by decide), haga4 0 (by decide), ha3_k 0 (by decide), h10_0]) (by rw [haga5 5 (by decide), haga4 5 (by decide), ha3_k 5 (by decide), h10_5]) ha5_2
  have ha6_k : ∀ r : UReg, r ≠ 2 → a6.regs (uReg r) = s10.regs (uReg r) := fun r hr => by rw [haga6 r hr, haga5 r hr, haga4 r hr, ha3_k r hr]
  obtain ⟨a7, hba7, hma7, hia7, hoa7, ha7_2, haga7, hxa7⟩ := hz_reg t 6 _ a6 hba6 (by rw [ha6_k 0 (by decide), h10_0]) (by rw [ha6_k 6 (by decide), h10_6]) ha6_2
  obtain ⟨a8, hba8, hma8, hia8, hoa8, ha8_2, haga8, hxa8⟩ := hz_reg N 8 _ a7 hba7 (by rw [haga7 0 (by decide), ha6_k 0 (by decide), h10_0]) (by rw [haga7 8 (by decide), ha6_k 8 (by decide), h10_8]) ha7_2
  obtain ⟨a9, hba9, hma9, hia9, hoa9, ha9_2, haga9, hxa9⟩ := hz_reg K_tot 9 _ a8 hba8 (by rw [haga8 0 (by decide), haga7 0 (by decide), ha6_k 0 (by decide), h10_0]) (by rw [haga8 9 (by decide), haga7 9 (by decide), ha6_k 9 (by decide), h10_9]) ha8_2
  have ha9_k : ∀ r : UReg, r ≠ 2 → a9.regs (uReg r) = s10.regs (uReg r) := fun r hr => by rw [haga9 r hr, haga8 r hr, haga7 r hr, ha6_k r hr]
  obtain ⟨a10, hba10, hma10, hia10, hoa10, ha10_2, haga10, hxa10⟩ := hz_reg numWires 10 _ a9 hba9 (by rw [ha9_k 0 (by decide), h10_0]) (by rw [ha9_k 10 (by decide), h10_10]) ha9_2
  obtain ⟨a11, hba11, hma11, hia11, hoa11, ha11_2, haga11, hxa11⟩ := hz_reg numSites 11 _ a10 hba10 (by rw [haga10 0 (by decide), ha9_k 0 (by decide), h10_0]) (by rw [haga10 11 (by decide), ha9_k 11 (by decide), h10_11]) ha10_2
  have ha_keep : ∀ (r : UReg), r ≠ 2 → a11.regs (uReg r) = s10.regs (uReg r) := fun r hr => by
    rw [haga11 r hr, haga10 r hr, ha9_k r hr]
  refine ⟨a11, hba11,
    by rw [hma11, hma10, hma9, hma8, hma7, hma6, hma5, hma4, hma3, hma2, hma1, hm10, hm9],
    by rw [hia11, hia10, hia9, hia8, hia7, hia6, hia5, hia4, hia3, hia2, hia1, hi10, hi9, hi8, hi7, hi6, hi5, hi4, hi3, hi2, hi1],
    by rw [hoa11, hoa10, hoa9, hoa8, hoa7, hoa6, hoa5, hoa4, hoa3, hoa2, hoa1, ho10, ho9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1],
    by rw [ha_keep 0 (by decide), h10_0],
    by rw [ha_keep 1 (by decide), h10_1],
    by rw [ha_keep 19 (by decide), h10_19],
    by rw [ha_keep 3 (by decide), h10_3],
    by rw [ha_keep 4 (by decide), h10_4],
    by rw [ha_keep 5 (by decide), h10_5],
    by rw [ha_keep 6 (by decide), h10_6],
    by rw [ha_keep 7 (by decide), h10_7],
    by rw [ha_keep 8 (by decide), h10_8],
    by rw [ha_keep 9 (by decide), h10_9],
    by rw [ha_keep 10 (by decide), h10_10],
    by rw [ha_keep 11 (by decide), h10_11],
    ?_,
    (hx1.seq (hx2.seq (hx3.seq (hx4.seq (hx5.seq (hx6.seq (hx7.seq (hx8.seq (hx9.seq (hx10.seq
      (hxa1.seq (hxa2.seq (hxa3.seq (hxa4.seq (hxa5.seq (hxa6.seq (hxa7.seq (hxa8.seq (hxa9.seq (hxa10.seq hxa11)))))))))))))))))))).mono
      (by simp [RTerm.steps]) le_rfl le_rfl⟩
  rw [ha11_2]; refine if_congr ?_ rfl rfl
  simp only [true_and, and_assoc]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ => ⟨by omega, by omega, by omega, h4, h5, h6, h7, h8, h9, h10, h11⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ => ⟨by omega, by omega, by omega, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

private lemma rStageBCheckEqs_execV {budget len nS m q t h N K_tot numWires V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (h1nS : 1 ≤ nS) (hq12 : 12 ≤ q) (ht12 : 12 ≤ t)
    (hr0 : s.regs (uReg 0) = budget) (hr1 : s.regs (uReg 1) = len) (hr2 : s.regs (uReg 2) = 1)
    (hr3 : s.regs (uReg 3) = nS) (hr4 : s.regs (uReg 4) = m) (hr5 : s.regs (uReg 5) = q)
    (hr6 : s.regs (uReg 6) = t) (hr7 : s.regs (uReg 7) = h) (hr8 : s.regs (uReg 8) = N)
    (hr9 : s.regs (uReg 9) = K_tot) (hr10 : s.regs (uReg 10) = numWires)
    (hV1 : 3 * h + 2 + 11 + 2 * nS + 3 * m + nS * (12 * q) + K_tot ≤ V)
    (hV2 : (20 * t + 1) * ((3 * q + 1) * (2 * nS) + q) + 7 ≤ V) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r ≠ 2 → r ≠ 12 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      s'.regs (uReg 2) = (if (3 * h + 2 ≤ t ∧ len = 11 + 2 * nS + 3 * m ∧
          N = nS * (12 * q - 11) ∧ numWires = nS * (12 * q - 12) + K_tot ∧
          (20 * t + 1) * ((3 * q + 1) * (2 * nS) + q) + 7 ≤ budget) then 1 else 0) ∧
      ExecV rStageBCheckEqs s s' 90 V M := by
  have h2_0 : s.regs (uReg 2) = if True then 1 else 0 := by rw [hr2]; rfl
  have hq_le : 12 * q ≤ nS * (12 * q) := Nat.le_mul_of_pos_left _ h1nS
  have hnS_le : nS ≤ nS * (12 * q) := Nat.le_mul_of_pos_right _ (by omega)
  have h11_le : nS * (12 * q - 11) ≤ nS * (12 * q) := Nat.mul_le_mul_left _ (by omega)
  have h12_le : nS * (12 * q - 12) ≤ nS * (12 * q) := Nat.mul_le_mul_left _ (by omega)
  have h2nS_c : 2 * nS ≤ (3 * q + 1) * (2 * nS) := Nat.le_mul_of_pos_left _ (by omega)
  have h3q1_c : 3 * q + 1 ≤ (3 * q + 1) * (2 * nS) := Nat.le_mul_of_pos_right _ (by omega)
  have hc_le : (3 * q + 1) * (2 * nS) + q ≤ (20 * t + 1) * ((3 * q + 1) * (2 * nS) + q) := Nat.le_mul_of_pos_left _ (by omega)
  have ht_le : 20 * t + 1 ≤ (20 * t + 1) * ((3 * q + 1) * (2 * nS) + q) := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr2_1, hag1, hx1⟩ :=
    rAssertZero_execV (rOk := 2) (cond := .lt (.reg 6) (.add (.mul (.const 3) (.reg 7)) (.const 2))) hs
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hr6, hr7, max_le_iff]
          refine ⟨⟨by omega, ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, ?_⟩; split_ifs <;> omega)
  have h2_1 : s1.regs (uReg 2) = if True ∧ 3 * h + 2 ≤ t then 1 else 0 := by
    rw [hr2_1]; simp only [RTerm.eval, hr6, hr7]; exact rAssertZeroLt_chain _ _ h2_0
  have hs1_r : ∀ r : UReg, r ≠ 2 → s1.regs (uReg r) = s.regs (uReg r) := hag1
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr2_2, hag2, hx2⟩ :=
    rAssertNz_execV (rOk := 2)
      (cond := .eq (.reg 1) (.add (.const 11) (.add (.mul (.const 2) (.reg 3)) (.mul (.const 3) (.reg 4))))) hb1
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs1_r 1 (by decide), hs1_r 3 (by decide), hs1_r 4 (by decide), hr1, hr3, hr4, max_le_iff]
          refine ⟨⟨by rw [← hr1]; exact hs.1 _, by and_intros <;> omega⟩, ?_⟩; split_ifs <;> omega)
  have h2_2 : s2.regs (uReg 2) = if (True ∧ 3 * h + 2 ≤ t) ∧ len = 11 + (2 * nS + 3 * m) then 1 else 0 := by
    rw [hr2_2]; simp only [RTerm.eval, hs1_r 1 (by decide), hs1_r 3 (by decide), hs1_r 4 (by decide), hr1, hr3, hr4]
    exact rAssertBool_chain _ h2_1
  have hs2_r : ∀ r : UReg, r ≠ 2 → s2.regs (uReg r) = s.regs (uReg r) := fun r hr => by rw [hag2 r hr, hs1_r r hr]
  obtain ⟨s3, hb3, hm3, hi3, ho3, hr2_3, hag3, hx3⟩ :=
    rAssertNz_execV (rOk := 2) (cond := .eq (.reg 8) (.mul (.reg 3) (.sub (.mul (.const 12) (.reg 5)) (.const 11)))) hb2
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs2_r 8 (by decide), hs2_r 3 (by decide), hs2_r 5 (by decide), hr8, hr3, hr5, max_le_iff]
          refine ⟨⟨by rw [← hr8]; exact hs.1 _, by and_intros <;> omega⟩, ?_⟩; split_ifs <;> omega)
  have h2_3 : s3.regs (uReg 2) = if ((True ∧ 3 * h + 2 ≤ t) ∧ len = 11 + (2 * nS + 3 * m)) ∧
      N = nS * (12 * q - 11) then 1 else 0 := by
    rw [hr2_3]; simp only [RTerm.eval, hs2_r 8 (by decide), hs2_r 3 (by decide), hs2_r 5 (by decide), hr8, hr3, hr5]
    exact rAssertBool_chain _ h2_2
  have hs3_r : ∀ r : UReg, r ≠ 2 → s3.regs (uReg r) = s.regs (uReg r) := fun r hr => by rw [hag3 r hr, hs2_r r hr]
  obtain ⟨s4, hb4, hm4, hi4, ho4, hr2_4, hag4, hx4⟩ :=
    rAssertNz_execV (rOk := 2)
      (cond := .eq (.reg 10) (.add (.mul (.reg 3) (.sub (.mul (.const 12) (.reg 5)) (.const 12))) (.reg 9))) hb3
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs3_r 10 (by decide), hs3_r 3 (by decide), hs3_r 5 (by decide), hs3_r 9 (by decide), hr10, hr3, hr5, hr9, max_le_iff]
          refine ⟨⟨by rw [← hr10]; exact hs.1 _, by and_intros <;> omega⟩, ?_⟩; split_ifs <;> omega)
  have h2_4 : s4.regs (uReg 2) = if (((True ∧ 3 * h + 2 ≤ t) ∧ len = 11 + (2 * nS + 3 * m)) ∧
      N = nS * (12 * q - 11)) ∧ numWires = nS * (12 * q - 12) + K_tot then 1 else 0 := by
    rw [hr2_4]; simp only [RTerm.eval, hs3_r 10 (by decide), hs3_r 3 (by decide), hs3_r 5 (by decide), hs3_r 9 (by decide), hr10, hr3, hr5, hr9]
    exact rAssertBool_chain _ h2_3
  have hs4_r : ∀ r : UReg, r ≠ 2 → s4.regs (uReg r) = s.regs (uReg r) := fun r hr => by rw [hag4 r hr, hs3_r r hr]
  obtain ⟨s5, hb5, hm5, hi5, ho5, hr12_5, hag5, hx5⟩ :=
    rAssign_execV (dst := 12) (e := .add (.mul (.add (.mul (.const 3) (.reg 5)) (.const 1)) (.mul (.const 2) (.reg 3))) (.reg 5))
      hb4 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs4_r 5 (by decide), hs4_r 3 (by decide), hr5, hr3, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, hs4_r 5 (by decide), hs4_r 3 (by decide), hr5, hr3] at hr12_5
  have hs5_6 : s5.regs (uReg 6) = t := by rw [hag5 6 (by decide), hs4_r 6 (by decide), hr6]
  obtain ⟨s6, hb6, hm6, hi6, ho6, hr12_6, hag6, hx6⟩ :=
    rAssign_execV (dst := 12) (e := .add (.mul (.add (.mul (.const 20) (.reg 6)) (.const 1)) (.reg 12)) (.const 7))
      hb5 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs5_6, hr12_5, max_le_iff]; and_intros <;> omega)
  simp only [RTerm.eval, hs5_6, hr12_5] at hr12_6
  have hs6_0 : s6.regs (uReg 0) = budget := by rw [hag6 0 (by decide), hag5 0 (by decide), hs4_r 0 (by decide), hr0]
  have hs6_2 : s6.regs (uReg 2) = s4.regs (uReg 2) := by rw [hag6 2 (by decide), hag5 2 (by decide)]
  obtain ⟨s7, hb7, hm7, hi7, ho7, hr2_7, hag7, hx7⟩ :=
    rAssertZero_execV (rOk := 2) (cond := .lt (.reg 0) (.reg 12)) hb6 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hb6.1 _, hb6.1 _⟩, ?_⟩; split_ifs <;> omega)
  refine ⟨s7, hb7,
    by rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1],
    by rw [hi7, hi6, hi5, hi4, hi3, hi2, hi1],
    by rw [ho7, ho6, ho5, ho4, ho3, ho2, ho1],
    fun r h2 h12 => by rw [hag7 r h2, hag6 r h12, hag5 r h12, hs4_r r h2],
    ?_,
    (hx1.seq (hx2.seq (hx3.seq (hx4.seq (hx5.seq (hx6.seq hx7)))))).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
  rw [hr2_7]; simp only [RTerm.eval, hs6_0, hr12_6]
  rw [rAssertZeroLt_chain _ _ (hs6_2.trans h2_4)]
  refine if_congr ?_ rfl rfl
  simp only [true_and, and_assoc]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, by omega, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, by omega, h3, h4, h5⟩⟩

private lemma rStageBCheckArrays_execV {nS m q K_tot V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (h1nS : 1 ≤ nS) (hq12 : 12 ≤ q) (hlen : xs.length = 11 + 2 * nS + 3 * m)
    (hr2 : s.regs (uReg 2) = 1) (hr3 : s.regs (uReg 3) = nS) (hr4 : s.regs (uReg 4) = m)
    (hr5 : s.regs (uReg 5) = q) (hr9 : s.regs (uReg 9) = K_tot)
    (hV1 : 11 + 2 * nS + 3 * m + m * q + q + 20 ≤ V)
    (hV2 : ∀ j < xs.length, xs.getD j 0 + 12 ≤ V)
    (hmem : ∀ j (hj : j < xs.length), memRead s.mem j = xs[j]'hj) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 19 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      s'.regs (uReg 2) = (if (
        (∀ i < nS, xs.getD (11 + 2 * i) 0 ≤ 2 * nS ∧ xs.getD (11 + 2 * i + 1) 0 ≤ 2 * nS) ∧
        (∀ j < m, xs.getD (11 + 2 * nS + 3 * j) 0 < nS ∧
                  xs.getD (11 + 2 * nS + 3 * j + 1) 0 < nS ∧
                  1 ≤ xs.getD (11 + 2 * nS + 3 * j + 2) 0 ∧
                  12 + xs.getD (11 + 2 * nS + 3 * j + 2) 0 ≤ q) ∧
        ((List.range m).map fun j => xs.getD (11 + 2 * nS + 3 * j + 2) 0).sum = K_tot) then 1 else 0) ∧
      ExecV rStageBCheckArrays s s' (40 * nS + 70 * m + 30) V M := by
  let siteOkP : ℕ → Prop := fun k => ∀ i < k, xs.getD (11 + 2 * i) 0 ≤ 2 * nS ∧ xs.getD (11 + 2 * i + 1) 0 ≤ 2 * nS
  let edgeOkP : ℕ → Prop := fun k => ∀ j < k,
    xs.getD (11 + 2 * nS + 3 * j) 0 < nS ∧ xs.getD (11 + 2 * nS + 3 * j + 1) 0 < nS ∧
    1 ≤ xs.getD (11 + 2 * nS + 3 * j + 2) 0 ∧ 12 + xs.getD (11 + 2 * nS + 3 * j + 2) 0 ≤ q
  have hkeep_ne : ∀ r : UReg, (r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 9 ∨ r = 19) →
      r ≠ 2 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 17 ∧ r ≠ 18 := fun r hr => by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  -- Loop 1: site coordinate bounds
  obtain ⟨s1, hb1, ⟨hm1, hi1, ho1, _, _, hr2_1, hP1⟩, hx1⟩ :=
    rFor_execV (i := 12) (limReg := 13) (lim := .reg 3) (N := nS) (K := 35) (by decide) hs (by omega)
      (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hs.1 _) (by rw [RTerm.eval, hr3])
      (inv := fun k st =>
        st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧ st.regs (uReg 12) = k ∧ st.regs (uReg 13) = nS ∧
        st.regs (uReg 2) = (if siteOkP k then 1 else 0) ∧
        (∀ r : UReg, (r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 9 ∨ r = 19) → st.regs (uReg r) = s.regs (uReg r)))
      (fun s0 _ hm0 hi0 ho0 h13 h12 hrest0 =>
        ⟨hm0, hi0, ho0, h12, h13, by rw [hrest0 2 (by decide) (by decide), hr2]; simp [siteOkP],
         fun r hr => hrest0 r (hkeep_ne r hr).2.1 (hkeep_ne r hr).2.2.1⟩)
      (fun i st hi hst ⟨hmst, hist, host, hst12, hst13, hst2, hstP⟩ => by
        refine ⟨hst12, hst13, ?_⟩
        have hst3 : st.regs (uReg 3) = nS := by rw [hstP 3 (by simp), hr3]
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hr14_1, hagt1, hext1⟩ :=
          rAssign_execV (dst := 14) (e := .add (.const 11) (.mul (.const 2) (.reg 12))) hst (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst12, max_le_iff]; and_intros <;> omega)
        simp only [RTerm.eval, hst12] at hr14_1
        obtain ⟨t2, hbt2, hmt2, hit2, hot2, hr15_2, hagt2, hext2⟩ :=
          rAssign_execV (dst := 15) (e := .load (.reg 14)) hbt1 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨hbt1.1 _, hbt1.memRead_le _⟩)
        have hr15_2' : t2.regs (uReg 15) = xs.getD (11 + 2 * i) 0 := by
          rw [hr15_2, RTerm.eval, RTerm.eval, hmt1, hmst, hr14_1, hmem _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        have ht2_14 : t2.regs (uReg 14) = 11 + 2 * i := by rw [hagt2 14 (by decide), hr14_1]
        obtain ⟨t3, hbt3, hmt3, hit3, hot3, hr16_3, hagt3, hext3⟩ :=
          rAssign_execV (dst := 16) (e := .load (.add (.reg 14) (.const 1))) hbt2 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht2_14, max_le_iff]; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hbt2.memRead_le _⟩)
        have hr16_3' : t3.regs (uReg 16) = xs.getD (11 + 2 * i + 1) 0 := by
          rw [hr16_3, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, hmt2, hmt1, hmst, ht2_14,
            hmem _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        have ht3_other : ∀ r : UReg, r ≠ 14 → r ≠ 15 → r ≠ 16 → t3.regs (uReg r) = st.regs (uReg r) := fun r h14 h15 h16 => by
          rw [hagt3 r h16, hagt2 r h15, hagt1 r h14]
        have ht3_3 : t3.regs (uReg 3) = nS := by rw [ht3_other 3 (by decide) (by decide) (by decide), hst3]
        have ht3_15 : t3.regs (uReg 15) = xs.getD (11 + 2 * i) 0 := by rw [hagt3 15 (by decide), hr15_2']
        obtain ⟨t4, hbt4, hmt4, hit4, hot4, hr2_4, hagt4, hext4⟩ :=
          rAssertZero_execV (rOk := 2) (cond := .lt (.mul (.const 2) (.reg 3)) (.reg 15)) hbt3 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht3_3, max_le_iff]
                refine ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, hbt3.1 _⟩, ?_⟩; split_ifs <;> omega)
        have h2_4 : t4.regs (uReg 2) = if siteOkP i ∧ xs.getD (11 + 2 * i) 0 ≤ 2 * nS then 1 else 0 := by
          rw [hr2_4]; simp only [RTerm.eval, ht3_3, ht3_15]
          exact rAssertZeroLt_chain _ _ (by rw [ht3_other 2 (by decide) (by decide) (by decide), hst2])
        have ht4_3 : t4.regs (uReg 3) = nS := by rw [hagt4 3 (by decide), ht3_3]
        have ht4_16 : t4.regs (uReg 16) = xs.getD (11 + 2 * i + 1) 0 := by rw [hagt4 16 (by decide), hr16_3']
        obtain ⟨t5, hbt5, hmt5, hit5, hot5, hr2_5, hagt5, hext5⟩ :=
          rAssertZero_execV (rOk := 2) (cond := .lt (.mul (.const 2) (.reg 3)) (.reg 16)) hbt4 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht4_3, max_le_iff]
                refine ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, hbt4.1 _⟩, ?_⟩; split_ifs <;> omega)
        have h2_5 : t5.regs (uReg 2) = if siteOkP (i + 1) then 1 else 0 := by
          rw [hr2_5]; simp only [RTerm.eval, ht4_3, ht4_16]; rw [rAssertZeroLt_chain _ _ h2_4]
          refine if_congr ⟨fun ⟨⟨h1, h2⟩, h3⟩ k hk =>
              if hlt : k < i then h1 k hlt else by have : k = i := (by omega); subst this; exact ⟨h2, h3⟩,
            fun h => ⟨⟨fun k hk => h k (by omega), (h i (by omega)).1⟩, (h i (by omega)).2⟩⟩ rfl rfl
        have ht5_other : ∀ r : UReg, r ≠ 2 → r ≠ 14 → r ≠ 15 → r ≠ 16 → t5.regs (uReg r) = st.regs (uReg r) :=
          fun r h2 h14 h15 h16 => by rw [hagt5 r h2, hagt4 r h2, ht3_other r h14 h15 h16]
        refine ⟨t5, hbt5,
          by rw [ht5_other 12 (by decide) (by decide) (by decide) (by decide), hst12],
          by rw [ht5_other 13 (by decide) (by decide) (by decide) (by decide), hst13],
          (hext1.seq (hext2.seq (hext3.seq (hext4.seq hext5)))).mono (by simp [RTerm.steps]) le_rfl le_rfl,
          fun stN hmN hiN hoN hr12N hagN =>
            ⟨hmN.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hmst))))),
             hiN.trans (hit5.trans (hit4.trans (hit3.trans (hit2.trans (hit1.trans hist))))),
             hoN.trans (hot5.trans (hot4.trans (hot3.trans (hot2.trans (hot1.trans host))))),
             hr12N,
             by rw [hagN 13 (by decide), ht5_other 13 (by decide) (by decide) (by decide) (by decide), hst13],
             by rw [hagN 2 (by decide), h2_5],
             fun r hr => by
               have hn := hkeep_ne r hr
               rw [hagN r hn.2.1, ht5_other r hn.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2.1, hstP r hr]⟩⟩)
  -- Init sumK := 0
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr17_2, hag2, hx2⟩ :=
    rAssign_execV (dst := 17) (e := .const 0) hb1 (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
  -- Loop 2: edge bounds and weight sum
  obtain ⟨s3, hb3, ⟨hm3, hi3, ho3, _, _, hr2_3, hr17_3, hsum3, hP3⟩, hx3⟩ :=
    rFor_execV (i := 12) (limReg := 13) (lim := .reg 4) (N := m) (K := 65) (by decide) hb2 (by omega)
      (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hb2.1 _)
      (by rw [RTerm.eval, hag2 4 (by decide), hP1 4 (by simp), hr4])
      (inv := fun k st =>
        st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧ st.regs (uReg 12) = k ∧ st.regs (uReg 13) = m ∧
        st.regs (uReg 2) = (if siteOkP nS ∧ edgeOkP k then 1 else 0) ∧
        st.regs (uReg 17) ≤ k * q ∧
        (siteOkP nS ∧ edgeOkP k →
          st.regs (uReg 17) = ((List.range k).map fun j => xs.getD (11 + 2 * nS + 3 * j + 2) 0).sum) ∧
        (∀ r : UReg, (r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 9 ∨ r = 19) → st.regs (uReg r) = s.regs (uReg r)))
      (fun s0 _ hm0 hi0 ho0 h13 h12 hrest0 =>
        ⟨hm0.trans (hm2.trans hm1), hi0.trans (hi2.trans hi1), ho0.trans (ho2.trans ho1), h12, h13,
         by rw [hrest0 2 (by decide) (by decide), hag2 2 (by decide), hr2_1]; simp [edgeOkP],
         by rw [hrest0 17 (by decide) (by decide), hr17_2, RTerm.eval]; omega,
         fun _ => by rw [hrest0 17 (by decide) (by decide), hr17_2, RTerm.eval]; simp,
         fun r hr => by have hn := hkeep_ne r hr; rw [hrest0 r hn.2.1 hn.2.2.1, hag2 r hn.2.2.2.2.2.2.1, hP1 r hr]⟩)
      (fun j st hj hst ⟨hmst, hist, host, hst12, hst13, hst2, hst17_le, hst17_eq, hstP⟩ => by
        refine ⟨hst12, hst13, ?_⟩
        have hst3 : st.regs (uReg 3) = nS := by rw [hstP 3 (by simp), hr3]
        have hst5 : st.regs (uReg 5) = q := by rw [hstP 5 (by simp), hr5]
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hr14_1, hagt1, hext1⟩ :=
          rAssign_execV (dst := 14) (e := .add (.const 11) (.add (.mul (.const 2) (.reg 3)) (.mul (.const 3) (.reg 12))))
            hst (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst3, hst12, max_le_iff]; and_intros <;> omega)
        have hr14_1' : t1.regs (uReg 14) = 11 + 2 * nS + 3 * j := by rw [hr14_1]; simp only [RTerm.eval, hst3, hst12]; omega
        obtain ⟨t2, hbt2, hmt2, hit2, hot2, hr15_2, hagt2, hext2⟩ :=
          rAssign_execV (dst := 15) (e := .load (.reg 14)) hbt1 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨hbt1.1 _, hbt1.memRead_le _⟩)
        have hr15_2' : t2.regs (uReg 15) = xs.getD (11 + 2 * nS + 3 * j) 0 := by
          rw [hr15_2, RTerm.eval, RTerm.eval, hmt1, hmst, hr14_1', hmem _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        have ht2_14 : t2.regs (uReg 14) = 11 + 2 * nS + 3 * j := by rw [hagt2 14 (by decide), hr14_1']
        obtain ⟨t3, hbt3, hmt3, hit3, hot3, hr16_3, hagt3, hext3⟩ :=
          rAssign_execV (dst := 16) (e := .load (.add (.reg 14) (.const 1))) hbt2 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht2_14, max_le_iff]; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hbt2.memRead_le _⟩)
        have hr16_3' : t3.regs (uReg 16) = xs.getD (11 + 2 * nS + 3 * j + 1) 0 := by
          rw [hr16_3, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, hmt2, hmt1, hmst, ht2_14,
            hmem _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        have ht3_14 : t3.regs (uReg 14) = 11 + 2 * nS + 3 * j := by rw [hagt3 14 (by decide), ht2_14]
        obtain ⟨t4, hbt4, hmt4, hit4, hot4, hr18_4, hagt4, hext4⟩ :=
          rAssign_execV (dst := 18) (e := .load (.add (.reg 14) (.const 2))) hbt3 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht3_14, max_le_iff]; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hbt3.memRead_le _⟩)
        have hr18_4' : t4.regs (uReg 18) = xs.getD (11 + 2 * nS + 3 * j + 2) 0 := by
          rw [hr18_4, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, hmt3, hmt2, hmt1, hmst, ht3_14,
            hmem _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        have ht4_O : ∀ r : UReg, r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 18 → t4.regs (uReg r) = st.regs (uReg r) :=
          fun r h14 h15 h16 h18 => by rw [hagt4 r h18, hagt3 r h16, hagt2 r h15, hagt1 r h14]
        have ht4_15 : t4.regs (uReg 15) = xs.getD (11 + 2 * nS + 3 * j) 0 := by rw [hagt4 15 (by decide), hagt3 15 (by decide), hr15_2']
        have ht4_16 : t4.regs (uReg 16) = xs.getD (11 + 2 * nS + 3 * j + 1) 0 := by rw [hagt4 16 (by decide), hr16_3']
        have ht4_3 : t4.regs (uReg 3) = nS := by rw [ht4_O 3 (by decide) (by decide) (by decide) (by decide), hst3]
        have ht4_5 : t4.regs (uReg 5) = q := by rw [ht4_O 5 (by decide) (by decide) (by decide) (by decide), hst5]
        obtain ⟨t5, hbt5, hmt5, hit5, hot5, hr2_5, hagt5, hext5⟩ :=
          rAssertNz_execV (rOk := 2) (cond := .lt (.reg 15) (.reg 3)) hbt4 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hbt4.1 _, hbt4.1 _⟩, ?_⟩; split_ifs <;> omega)
        have h2_5 : t5.regs (uReg 2) = if (siteOkP nS ∧ edgeOkP j) ∧ xs.getD (11 + 2 * nS + 3 * j) 0 < nS then 1 else 0 := by
          rw [hr2_5]; simp only [RTerm.eval, ht4_15, ht4_3]
          exact rAssertBool_chain _ (by rw [ht4_O 2 (by decide) (by decide) (by decide) (by decide), hst2])
        obtain ⟨t6, hbt6, hmt6, hit6, hot6, hr2_6, hagt6, hext6⟩ :=
          rAssertNz_execV (rOk := 2) (cond := .lt (.reg 16) (.reg 3)) hbt5 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hbt5.1 _, hbt5.1 _⟩, ?_⟩; split_ifs <;> omega)
        have h2_6 : t6.regs (uReg 2) = if ((siteOkP nS ∧ edgeOkP j) ∧ xs.getD (11 + 2 * nS + 3 * j) 0 < nS) ∧
            xs.getD (11 + 2 * nS + 3 * j + 1) 0 < nS then 1 else 0 := by
          rw [hr2_6]; simp only [RTerm.eval, hagt5 16 (by decide), hagt5 3 (by decide), ht4_16, ht4_3]
          exact rAssertBool_chain _ h2_5
        obtain ⟨t7, hbt7, hmt7, hit7, hot7, hr2_7, hagt7, hext7⟩ :=
          rAssertNz_execV (rOk := 2) (cond := .lt (.const 0) (.reg 18)) hbt6 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨by omega, hbt6.1 _⟩, ?_⟩; split_ifs <;> omega)
        have h2_7 : t7.regs (uReg 2) = if (((siteOkP nS ∧ edgeOkP j) ∧ xs.getD (11 + 2 * nS + 3 * j) 0 < nS) ∧
            xs.getD (11 + 2 * nS + 3 * j + 1) 0 < nS) ∧ 0 < xs.getD (11 + 2 * nS + 3 * j + 2) 0 then 1 else 0 := by
          rw [hr2_7]; simp only [RTerm.eval, hagt6 18 (by decide), hagt5 18 (by decide), hr18_4']
          exact rAssertBool_chain _ h2_6
        have hkV : xs.getD (11 + 2 * nS + 3 * j + 2) 0 + 12 ≤ V := hV2 _ (by omega)
        have ht7_5 : t7.regs (uReg 5) = q := by rw [hagt7 5 (by decide), hagt6 5 (by decide), hagt5 5 (by decide), ht4_5]
        have ht7_18 : t7.regs (uReg 18) = xs.getD (11 + 2 * nS + 3 * j + 2) 0 := by
          rw [hagt7 18 (by decide), hagt6 18 (by decide), hagt5 18 (by decide), hr18_4']
        obtain ⟨t8, hbt8, hmt8, hit8, hot8, hr2_8, hagt8, hext8⟩ :=
          rAssertZero_execV (rOk := 2) (cond := .lt (.reg 5) (.add (.const 12) (.reg 18))) hbt7 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht7_5, ht7_18, max_le_iff]
                refine ⟨⟨by omega, ⟨⟨by omega, by omega⟩, by omega⟩⟩, ?_⟩; split_ifs <;> omega)
        have h2_8 : t8.regs (uReg 2) = if siteOkP nS ∧ edgeOkP (j + 1) then 1 else 0 := by
          rw [hr2_8]; simp only [RTerm.eval, ht7_5, ht7_18]; rw [rAssertZeroLt_chain _ _ h2_7]
          refine if_congr ⟨fun ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ => ⟨h1, fun j' hj' =>
              if hlt : j' < j then h2 j' hlt else by have : j' = j := (by omega); subst this; exact ⟨h3, h4, by omega, h6⟩⟩,
            fun ⟨h1, h2⟩ => ⟨⟨⟨⟨⟨h1, fun j' hj' => h2 j' (by omega)⟩, (h2 j (by omega)).1⟩,
              (h2 j (by omega)).2.1⟩, by have := (h2 j (by omega)).2.2.1; omega⟩, (h2 j (by omega)).2.2.2⟩⟩ rfl rfl
        have ht8_O : ∀ r : UReg, r ≠ 2 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 18 → t8.regs (uReg r) = st.regs (uReg r) :=
          fun r h2 h14 h15 h16 h18 => by rw [hagt8 r h2, hagt7 r h2, hagt6 r h2, hagt5 r h2, ht4_O r h14 h15 h16 h18]
        have ht8_18 : t8.regs (uReg 18) = xs.getD (11 + 2 * nS + 3 * j + 2) 0 := by rw [hagt8 18 (by decide), ht7_18]
        let Q9 : RAMState 32 → Prop := fun z =>
          z.mem = s.mem ∧ z.inp = t8.inp ∧ z.out = t8.out ∧
          z.regs (uReg 2) = (if siteOkP nS ∧ edgeOkP (j + 1) then 1 else 0) ∧
          z.regs (uReg 17) ≤ (j + 1) * q ∧
          (siteOkP nS ∧ edgeOkP (j + 1) →
            z.regs (uReg 17) = ((List.range (j + 1)).map fun j' => xs.getD (11 + 2 * nS + 3 * j' + 2) 0).sum) ∧
          (∀ r : UReg, r ≠ 2 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 → r ≠ 18 → z.regs (uReg r) = st.regs (uReg r))
        have ht8_mem : t8.mem = s.mem := by rw [hmt8, hmt7, hmt6, hmt5, hmt4, hmt3, hmt2, hmt1, hmst]
        obtain ⟨t9, hbt9, hQ9, hext9⟩ :=
          rIfNz_execV (cond := .reg 2) (K := 4) hbt8 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hbt8.1 _) (P := Q9)
            (fun hnz u1 hbu1 hmu1 hiu1 hou1 hagu1 => by
              have hok_j1 : siteOkP nS ∧ edgeOkP (j + 1) := by
                simp only [RTerm.eval, h2_8] at hnz; split_ifs at hnz with h <;> [exact h; contradiction]
              have hk_le_q : xs.getD (11 + 2 * nS + 3 * j + 2) 0 ≤ q := by have := (hok_j1.2 j (by omega)).2.2.2; omega
              have hle_mq : (j + 1) * q ≤ m * q := Nat.mul_le_mul_right q (by omega)
              have hu1_17 : u1.regs (uReg 17) = st.regs (uReg 17) := by
                rw [hagu1 (uReg 17) (by decide), ht8_O 17 (by decide) (by decide) (by decide) (by decide) (by decide)]
              have hu1_18 : u1.regs (uReg 18) = xs.getD (11 + 2 * nS + 3 * j + 2) 0 := by rw [hagu1 (uReg 18) (by decide), ht8_18]
              have hadd_le : st.regs (uReg 17) + xs.getD (11 + 2 * nS + 3 * j + 2) 0 ≤ (j + 1) * q := by
                rw [Nat.add_mul, one_mul]; omega
              obtain ⟨u2, hbu2, hmu2, hiu2, hou2, hr17_u2, hagu2, hexu2⟩ :=
                rAssign_execV (dst := 17) (e := .add (.reg 17) (.reg 18)) hbu1 (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, hu1_17, hu1_18, max_le_iff]; and_intros <;> omega)
              refine ⟨u2, hbu2, ⟨hmu2.trans (hmu1.trans ht8_mem), hiu2.trans hiu1, hou2.trans hou1,
                by rw [hagu2 2 (by decide), hagu1 (uReg 2) (by decide), h2_8],
                by rw [hr17_u2, RTerm.eval, RTerm.eval, RTerm.eval, hu1_17, hu1_18]; exact hadd_le,
                fun _ => by
                  rw [hr17_u2, RTerm.eval, RTerm.eval, RTerm.eval, hu1_17, hu1_18,
                    hst17_eq ⟨hok_j1.1, fun j' hj' => hok_j1.2 j' (by omega)⟩, List.range_succ, List.map_append, List.sum_append]
                  simp,
                fun r h2 h14 h15 h16 h17 h18 => by rw [hagu2 r h17, hagu1 (uReg r) r.isLt, ht8_O r h2 h14 h15 h16 h18]⟩,
                hexu2.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
            (fun hz u1 hbu1 hmu1 hiu1 hou1 hagu1 => by
              have hnok_j1 : ¬ (siteOkP nS ∧ edgeOkP (j + 1)) := by
                simp only [RTerm.eval, h2_8] at hz; intro h; rw [ite_eq_left h] at hz; exact one_ne_zero hz
              refine ⟨u1, hbu1, ⟨hmu1.trans ht8_mem, hiu1, hou1,
                by rw [hagu1 (uReg 2) (by decide), h2_8],
                by rw [hagu1 (uReg 17) (by decide), ht8_O 17 (by decide) (by decide) (by decide) (by decide) (by decide)]
                   exact le_trans hst17_le (Nat.mul_le_mul_right q (by omega)),
                fun h => absurd h hnok_j1,
                fun r h2 h14 h15 h16 _ h18 => by rw [hagu1 (uReg r) r.isLt, ht8_O r h2 h14 h15 h16 h18]⟩,
                (ExecV.skip hbu1).mono (by omega) le_rfl le_rfl⟩)
        rcases hQ9 with ⟨hmt9, hit9, hot9, hr2_9, hr17_9, hsum_9, ht9_O⟩
        refine ⟨t9, hbt9,
          by rw [ht9_O 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hst12],
          by rw [ht9_O 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hst13],
          (hext1.seq (hext2.seq (hext3.seq (hext4.seq (hext5.seq (hext6.seq (hext7.seq (hext8.seq hext9)))))))).mono
            (by simp [RTerm.steps]) le_rfl le_rfl,
          fun stN hmN hiN hoN hr12N hagN =>
            ⟨hmN.trans hmt9,
             hiN.trans (hit9.trans (hit8.trans (hit7.trans (hit6.trans (hit5.trans (hit4.trans (hit3.trans (hit2.trans (hit1.trans hist))))))))),
             hoN.trans (hot9.trans (hot8.trans (hot7.trans (hot6.trans (hot5.trans (hot4.trans (hot3.trans (hot2.trans (hot1.trans host))))))))),
             hr12N,
             by rw [hagN 13 (by decide), ht9_O 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hst13],
             by rw [hagN 2 (by decide), hr2_9],
             by rw [hagN 17 (by decide)]; exact hr17_9,
             fun h => by rw [hagN 17 (by decide)]; exact hsum_9 h,
             fun r hr => by
               have hn := hkeep_ne r hr
               rw [hagN r hn.2.1, ht9_O r hn.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2.1 hn.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2, hstP r hr]⟩⟩)
  -- Final sum check: `r17 = r9`
  obtain ⟨s4, hb4, hm4, hi4, ho4, hr2_4, hag4, hx4⟩ :=
    rAssertNz_execV (rOk := 2) (cond := .eq (.reg 17) (.reg 9)) hb3 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hb3.1 _, hb3.1 _⟩, ?_⟩; split_ifs <;> omega)
  refine ⟨s4, hb4, hm4.trans hm3, hi4.trans hi3, ho4.trans ho3,
    fun r hr => by
      have h2 : r ≠ 2 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hr' : r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 9 ∨ r = 19 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [hag4 r h2, hP3 r hr'],
    ?_,
    (hx1.seq (hx2.seq (hx3.seq hx4))).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩
  rw [hr2_4]; simp only [RTerm.eval, hP3 9 (by simp), hr9]
  rw [rAssertBool_chain _ hr2_3]
  by_cases hse : siteOkP nS ∧ edgeOkP m
  · have h17 := hsum3 hse
    rw [h17]
    refine if_congr ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩ rfl rfl
  · have hnf1 : ¬ ((siteOkP nS ∧ edgeOkP m) ∧ s3.regs (uReg 17) = K_tot) := fun h => hse h.1
    have hnf2 : ¬ (siteOkP nS ∧ edgeOkP m ∧ ((List.range m).map fun j => xs.getD (11 + 2 * nS + 3 * j + 2) 0).sum = K_tot) :=
      fun h => hse ⟨h.1, h.2.1⟩
    rw [ite_eq_right hnf1, ite_eq_right hnf2]

private lemma rStageBValidate_execV {L budget V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (hbud : budget ≤ L) (hxs_L : xs.length ≤ L)
    (hxs_lt : ∀ x ∈ xs, x < 2 ^ (L / 2))
    (hV : 2 ^ (L + 1) + 200 * L ^ 3 + 200 ≤ V)
    (hr0 : s.regs (uReg 0) = budget) (hr1 : s.regs (uReg 1) = xs.length) (hr2 : s.regs (uReg 2) = 1)
    (hmem : ∀ j (hj : j < xs.length), memRead s.mem j = xs[j]'hj) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      (if stageBOkProp budget xs then
        s'.regs (uReg 2) = 1 ∧ s'.regs (uReg 0) = budget ∧ s'.regs (uReg 1) = xs.length ∧
        s'.regs (uReg 19) = xs.length ∧
        s'.regs (uReg 3) = xs.getD 0 0 ∧ s'.regs (uReg 4) = xs.getD 1 0 ∧ s'.regs (uReg 5) = xs.getD 2 0
       else s'.regs (uReg 2) = 0) ∧
      ExecV rStageBValidate s s' (120 * L + 280) V M := by
  let P : RAMState 32 → Prop := fun st =>
    st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
    if stageBOkProp budget xs then
      st.regs (uReg 2) = 1 ∧ st.regs (uReg 0) = budget ∧ st.regs (uReg 1) = xs.length ∧
      st.regs (uReg 19) = xs.length ∧
      st.regs (uReg 3) = xs.getD 0 0 ∧ st.regs (uReg 4) = xs.getD 1 0 ∧ st.regs (uReg 5) = xs.getD 2 0
    else st.regs (uReg 2) = 0
  have hV_poly : 200 * L ^ 3 + 200 ≤ V := le_trans (by rw [Nat.add_assoc]; exact Nat.le_add_left _ _) hV
  have hV_pow : 2 ^ (L + 1) ≤ V := le_trans (by rw [Nat.add_assoc]; exact Nat.le_add_right _ _) hV
  have hL_cube := nat_le_cube L
  have hlt10_mv : (RTerm.lt (.const 10) (.reg 1)).maxVal s.regs s.mem ≤ V := by
    simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨by omega, hs.1 _⟩, ?_⟩; split_ifs <;> omega
  obtain ⟨sEnd, hbEnd, hPEnd, hxEnd⟩ :=
    rIfNz_execV (cond := .lt (.const 10) (.reg 1)) (K := 120 * L + 270) hs (by simp [RTerm.depth]) hlt10_mv (P := P)
      (fun h11_nz s1 hb1 hm1 hi1 ho1 hag1 => by
        have h11 : 11 ≤ xs.length := by
          simp only [RTerm.eval, hr1] at h11_nz; split_ifs at h11_nz with h <;> [omega; contradiction]
        obtain ⟨s2, hb2, hm2, hi2, ho2, hs2_0, hs2_1, hs2_19, hs2_3, hs2_4, hs2_5, hs2_6, hs2_7, hs2_8, hs2_9, hs2_10, hs2_11, hs2_2, hx2⟩ :=
          rStageBCheckBounds_execV hb1 h11 (by omega)
            (by rw [hag1 (uReg 0) (by decide), hr0]) (by rw [hag1 (uReg 1) (by decide), hr1])
            (by rw [hag1 (uReg 2) (by decide), hr2]) (fun j hj => by rw [hm1]; exact hmem j hj)
        set nS := xs.getD 0 0; set m := xs.getD 1 0; set q := xs.getD 2 0; set t := xs.getD 3 0
        set h := xs.getD 4 0; set N := xs.getD 7 0; set K_tot := xs.getD 8 0
        set numWires := xs.getD 9 0; set numSites := xs.getD 10 0
        have hm2' : s2.mem = s.mem := hm2.trans hm1
        obtain ⟨s3, hb3, hP3, hx3⟩ :=
          rIfNz_execV (cond := .reg 2) (K := 120 * L + 140) hb2 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hb2.1 _) (P := P)
            (fun hb_nz t0 hbt0 hmt0 hit0 hot0 hagt0 => by
              have hB : 1 ≤ nS ∧ 12 ≤ q ∧ 12 ≤ t ∧
                  nS ≤ budget ∧ m ≤ budget ∧ q ≤ budget ∧ t ≤ budget ∧
                  N ≤ budget ∧ K_tot ≤ budget ∧ numWires ≤ budget ∧ numSites ≤ budget := by
                simp only [RTerm.eval, hs2_2] at hb_nz; split_ifs at hb_nz with hb <;> [exact hb; contradiction]
              have hh_lt : h < 2 ^ (L / 2) := by
                dsimp only [h]; rw [List.getD_eq_getElem _ _ (by omega)]; exact hxs_lt _ (List.getElem_mem _)
              have hpow_le : 4 * 2 ^ (L / 2) ≤ 2 ^ (L + 1) := by
                have h2 : 4 * 2 ^ (L / 2) = 2 ^ (L / 2 + 2) := by rw [pow_add]; ring
                have h4 : 2 ^ (L / 2 + 2) ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              have hL2 : nS * q ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
              have hL3 : (20 * t + 1) * ((3 * q + 1) * (2 * nS) + q) + 7 ≤ 200 * L ^ 3 + 100 := by
                have h1 : (3 * q + 1) * (2 * nS) ≤ (3 * L + 1) * (2 * L) := Nat.mul_le_mul (by omega) (by omega)
                have h2 : (20 * t + 1) * ((3 * q + 1) * (2 * nS) + q) ≤ (20 * L + 1) * ((3 * L + 1) * (2 * L) + L) :=
                  Nat.mul_le_mul (by omega) (by omega)
                have h3 : (20 * L + 1) * ((3 * L + 1) * (2 * L) + L) = 120 * L ^ 3 + 66 * L ^ 2 + 3 * L := by ring
                omega
              have hV_eq1 : 3 * h + 2 + 11 + 2 * nS + 3 * m + nS * (12 * q) + K_tot ≤ V := by
                have h12 : nS * (12 * q) = 12 * (nS * q) := by ring
                have h3h : 3 * h + 2 ≤ 2 ^ (L + 1) := by omega
                have hrest : 11 + 2 * nS + 3 * m + 12 * (nS * q) + K_tot ≤ 200 * L ^ 3 + 200 := by omega
                have := Nat.add_le_add h3h hrest
                omega
              have ht0_r : ∀ r : UReg, t0.regs (uReg r) = s2.regs (uReg r) := fun r => hagt0 (uReg r) r.isLt
              obtain ⟨t1, hbt1, hmt1, hit1, hot1, ht1_O, ht1_2, hext1⟩ :=
                rStageBCheckEqs_execV hbt0 hB.1 hB.2.1 hB.2.2.1
                  (by rw [ht0_r 0, hs2_0]) (by rw [ht0_r 1, hs2_1])
                  (by rw [ht0_r 2, hs2_2, ite_eq_left hB])
                  (by rw [ht0_r 3, hs2_3]) (by rw [ht0_r 4, hs2_4]) (by rw [ht0_r 5, hs2_5])
                  (by rw [ht0_r 6, hs2_6]) (by rw [ht0_r 7, hs2_7]) (by rw [ht0_r 8, hs2_8])
                  (by rw [ht0_r 9, hs2_9]) (by rw [ht0_r 10, hs2_10])
                  hV_eq1 (by omega)
              have hmt1' : t1.mem = s.mem := hmt1.trans (hmt0.trans hm2')
              obtain ⟨t2, hbt2, hPt2, hext2⟩ :=
                rIfNz_execV (cond := .reg 2) (K := 120 * L + 40) hbt1 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hbt1.1 _) (P := P)
                  (fun heq_nz u0 hbu0 hmu0 hiu0 hou0 hagu0 => by
                    have hEq : 3 * h + 2 ≤ t ∧ xs.length = 11 + 2 * nS + 3 * m ∧
                        N = nS * (12 * q - 11) ∧ numWires = nS * (12 * q - 12) + K_tot ∧
                        (20 * t + 1) * ((3 * q + 1) * (2 * nS) + q) + 7 ≤ budget := by
                      simp only [RTerm.eval, ht1_2] at heq_nz; split_ifs at heq_nz with h <;> [exact h; contradiction]
                    have hu0_r : ∀ r : UReg, r ≠ 2 → r ≠ 12 → u0.regs (uReg r) = s2.regs (uReg r) := fun r h2 h12 => by
                      rw [hagu0 (uReg r) r.isLt, ht1_O r h2 h12, ht0_r r]
                    have hmq : m * q ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
                    obtain ⟨u1, hbu1, hmu1, hiu1, hou1, hu1_O, hu1_2, hexu1⟩ :=
                      rStageBCheckArrays_execV hbu0 hB.1 hB.2.1 hEq.2.1
                        (by rw [hagu0 (uReg 2) (by decide), ht1_2, ite_eq_left hEq])
                        (by rw [hu0_r 3 (by decide) (by decide), hs2_3])
                        (by rw [hu0_r 4 (by decide) (by decide), hs2_4])
                        (by rw [hu0_r 5 (by decide) (by decide), hs2_5])
                        (by rw [hu0_r 9 (by decide) (by decide), hs2_9])
                        (by omega)
                        (fun j hj => by rw [List.getD_eq_getElem _ _ hj]; have := hxs_lt _ (List.getElem_mem hj); omega)
                        (fun j hj => by rw [hmu0, hmt1']; exact hmem j hj)
                    refine ⟨u1, hbu1, ⟨hmu1.trans (hmu0.trans hmt1'),
                      hiu1.trans (hiu0.trans (hit1.trans (hit0.trans (hi2.trans hi1)))),
                      hou1.trans (hou0.trans (hot1.trans (hot0.trans (ho2.trans ho1)))), ?_⟩,
                      hexu1.mono (by omega) le_rfl le_rfl⟩
                    have hiff : stageBOkProp budget xs ↔
                        ((∀ i < nS, xs.getD (11 + 2 * i) 0 ≤ 2 * nS ∧ xs.getD (11 + 2 * i + 1) 0 ≤ 2 * nS) ∧
                         (∀ j < m, xs.getD (11 + 2 * nS + 3 * j) 0 < nS ∧ xs.getD (11 + 2 * nS + 3 * j + 1) 0 < nS ∧
                           1 ≤ xs.getD (11 + 2 * nS + 3 * j + 2) 0 ∧ 12 + xs.getD (11 + 2 * nS + 3 * j + 2) 0 ≤ q) ∧
                         ((List.range m).map fun j => xs.getD (11 + 2 * nS + 3 * j + 2) 0).sum = K_tot) := by
                      constructor
                      · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ha, hb, hc⟩; exact ⟨ha, hb, hc⟩
                      · intro ⟨ha, hb, hc⟩
                        exact ⟨h11, hB.1, hB.2.1, hB.2.2.1, hEq.1, hEq.2.1, hEq.2.2.1, hEq.2.2.2.1,
                          hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1,
                          hB.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2, hEq.2.2.2.2, ha, hb, hc⟩
                    by_cases hok : stageBOkProp budget xs
                    · rw [ite_eq_left hok]
                      refine ⟨by rw [hu1_2, ite_eq_left (hiff.mp hok)],
                        by rw [hu1_O 0 (by simp), hu0_r 0 (by decide) (by decide), hs2_0],
                        by rw [hu1_O 1 (by simp), hu0_r 1 (by decide) (by decide), hs2_1],
                        by rw [hu1_O 19 (by simp), hu0_r 19 (by decide) (by decide), hs2_19],
                        by rw [hu1_O 3 (by simp), hu0_r 3 (by decide) (by decide), hs2_3],
                        by rw [hu1_O 4 (by simp), hu0_r 4 (by decide) (by decide), hs2_4],
                        by rw [hu1_O 5 (by simp), hu0_r 5 (by decide) (by decide), hs2_5]⟩
                    · rw [ite_eq_right hok, hu1_2, ite_eq_right (mt hiff.mpr hok)])
                  (fun heq_z u0 hbu0 hmu0 hiu0 hou0 hagu0 => by
                    have hneq : ¬ (3 * h + 2 ≤ t ∧ xs.length = 11 + 2 * nS + 3 * m ∧
                        N = nS * (12 * q - 11) ∧ numWires = nS * (12 * q - 12) + K_tot ∧
                        (20 * t + 1) * ((3 * q + 1) * (2 * nS) + q) + 7 ≤ budget) := by
                      simp only [RTerm.eval, ht1_2] at heq_z; intro hc; rw [ite_eq_left hc] at heq_z; exact one_ne_zero heq_z
                    have hnok : ¬ stageBOkProp budget xs := by
                      rintro ⟨_, _, _, _, hh, hlen, hN, hW, _, _, _, _, _, _, _, _, hbd, _, _, _⟩
                      exact hneq ⟨hh, hlen, hN, hW, hbd⟩
                    refine ⟨u0, hbu0, ⟨hmu0.trans hmt1', hiu0.trans (hit1.trans (hit0.trans (hi2.trans hi1))),
                      hou0.trans (hot1.trans (hot0.trans (ho2.trans ho1))),
                      by rw [ite_eq_right hnok, hagu0 (uReg 2) (by decide), ht1_2, ite_eq_right hneq]⟩,
                      (ExecV.skip hbu0).mono (by omega) le_rfl le_rfl⟩)
              exact ⟨t2, hbt2, hPt2, (hext1.seq hext2).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩)
            (fun hb_z t0 hbt0 hmt0 hit0 hot0 hagt0 => by
              have hnB : ¬ (1 ≤ nS ∧ 12 ≤ q ∧ 12 ≤ t ∧
                  nS ≤ budget ∧ m ≤ budget ∧ q ≤ budget ∧ t ≤ budget ∧
                  N ≤ budget ∧ K_tot ≤ budget ∧ numWires ≤ budget ∧ numSites ≤ budget) := by
                simp only [RTerm.eval, hs2_2] at hb_z; intro hc; rw [ite_eq_left hc] at hb_z; exact one_ne_zero hb_z
              have hnok : ¬ stageBOkProp budget xs := by
                rintro ⟨_, h1, h2, h3, _, _, _, _, b1, b2, b3, b4, b5, b6, b7, b8, _, _, _, _⟩
                exact hnB ⟨h1, h2, h3, b1, b2, b3, b4, b5, b6, b7, b8⟩
              refine ⟨t0, hbt0, ⟨hmt0.trans hm2', hit0.trans (hi2.trans hi1), hot0.trans (ho2.trans ho1),
                by rw [ite_eq_right hnok, hagt0 (uReg 2) (by decide), hs2_2, ite_eq_right hnB]⟩,
                (ExecV.skip hbt0).mono (by omega) le_rfl le_rfl⟩)
        exact ⟨s3, hb3, hP3, (hx2.seq hx3).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩)
      (fun h11_z s1 hb1 hm1 hi1 ho1 hag1 => by
        have hlt11 : ¬ 11 ≤ xs.length := by
          simp only [RTerm.eval, hr1] at h11_z; split_ifs at h11_z with h; omega
        have hnok : ¬ stageBOkProp budget xs := fun hok => hlt11 hok.1
        obtain ⟨s2, hb2, hm2, hi2, ho2, hr2_2, _, hx2⟩ :=
          rAssign_execV (dst := 2) (e := .const 0) hb1 (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
        exact ⟨s2, hb2, ⟨hm2.trans hm1, hi2.trans hi1, ho2.trans ho1,
          by rw [ite_eq_right hnok, hr2_2, RTerm.eval]⟩, hx2.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
  exact ⟨sEnd, hbEnd, hPEnd.1, hPEnd.2.1, hPEnd.2.2.1, hPEnd.2.2.2,
    hxEnd.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

/-! #### Phase B2: Write 9-Word Header (`rStageBWriteHeader`) -/

private def rStageBWriteHeader : RAMProg 32 :=
  rSeq [
    rStore (.reg 19) (.load (.const 0)),
    rStore (.add (.reg 19) (.const 1)) (.load (.const 2)),
    rStore (.add (.reg 19) (.const 2)) (.load (.const 3)),
    rStore (.add (.reg 19) (.const 3)) (.load (.const 4)),
    rStore (.add (.reg 19) (.const 4)) (.load (.const 5)),
    rStore (.add (.reg 19) (.const 5)) (.load (.const 6)),
    rStore (.add (.reg 19) (.const 6)) (.load (.const 7)),
    rStore (.add (.reg 19) (.const 7)) (.load (.const 9)),
    rStore (.add (.reg 19) (.const 8)) (.load (.const 10)),
    rAssign 6 (.sub (.mul (.const 12) (.reg 5)) (.const 11)),
    rAssign 21 (.add (.reg 19) (.const 9))
  ]

private lemma rStageBWriteHeader_execV {outBase q V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (h11 : 11 ≤ xs.length) (hdisj : xs.length ≤ outBase) (hq12 : 12 ≤ q)
    (hM : outBase + 9 < M) (hV : outBase + 12 * q + 20 ≤ V)
    (hr5 : s.regs (uReg 5) = q) (hr19 : s.regs (uReg 19) = outBase)
    (hmem : ∀ j (hj : j < xs.length), memRead s.mem j = xs[j]'hj) :
    let hdr := [xs.getD 0 0, xs.getD 2 0, xs.getD 3 0, xs.getD 4 0, xs.getD 5 0, xs.getD 6 0,
                xs.getD 7 0, xs.getD 9 0, xs.getD 10 0]
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 6) = 12 * q - 11 ∧ s'.regs (uReg 21) = outBase + 9 ∧
      (∀ r : UReg, r ≠ 6 → r ≠ 21 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      (∀ j (hj : j < hdr.length), memRead s'.mem (outBase + j) = hdr[j]'hj) ∧
      (∀ addr < outBase, memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV rStageBWriteHeader s s' 90 V M := by
  intro hdr
  have hcopy : ∀ (k src : ℕ) (st : RAMState 32),
      ValBounded st V M → k < 9 → src < 11 → st.regs (uReg 19) = outBase →
      (∀ addr < outBase, memRead st.mem addr = memRead s.mem addr) →
      ∃ st' : RAMState 32, ValBounded st' V M ∧
        st'.mem = memWrite st.mem (outBase + k) (xs.getD src 0) ∧
        st'.inp = st.inp ∧ st'.out = st.out ∧ AgreeBelow 24 st'.regs st.regs ∧
        ExecV (rStore (.add (.reg 19) (.const k)) (.load (.const src))) st st' 7 V M := by
    intro k src st hst hk hsrc h19 hpres
    obtain ⟨st', hb', hm', hi', ho', hag', hx'⟩ :=
      rStore_execV (addr := .add (.reg 19) (.const k)) (val := .load (.const src)) hst
        (by simp [RTerm.depth]) (by simp [RTerm.depth])
        (by simp only [RTerm.maxVal, RTerm.eval, h19, max_le_iff]; and_intros <;> omega)
        (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hst.memRead_le _⟩)
        (by simp [RTerm.eval, h19]; omega)
    refine ⟨st', hb', ?_, hi', ho', hag', hx'.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
    rw [hm']; simp only [RTerm.eval, h19, hpres src (by omega), hmem src (by omega)]
    rw [List.getD_eq_getElem xs 0 (show src < xs.length by omega)]
  obtain ⟨w0, hbw0, hmw0, hiw0, how0, hagw0, hxw0⟩ :=
    rStore_execV (addr := .reg 19) (val := .load (.const 0)) hs (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]; exact hs.1 _)
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hs.memRead_le _⟩)
      (by simp [RTerm.eval, hr19]; omega)
  have hmw0' : w0.mem = memWrite s.mem (outBase + 0) (xs.getD 0 0) := by
    rw [hmw0]; simp only [RTerm.eval, hr19, add_zero, hmem 0 (by omega)]
    rw [List.getD_eq_getElem xs 0 (show 0 < xs.length by omega)]
  have hp0 : ∀ a < outBase, memRead w0.mem a = memRead s.mem a := fun a ha => by
    rw [hmw0', memRead_memWrite_ne _ _ _ _ (by omega)]
  obtain ⟨w1, hbw1, hmw1, hiw1, how1, hagw1, hxw1⟩ := hcopy 1 2 w0 hbw0 (by omega) (by omega) (by rw [hagw0 (uReg 19) (by decide), hr19]) hp0
  have hp1 : ∀ a < outBase, memRead w1.mem a = memRead s.mem a := fun a ha => by rw [hmw1, memRead_memWrite_ne _ _ _ _ (by omega), hp0 a ha]
  obtain ⟨w2, hbw2, hmw2, hiw2, how2, hagw2, hxw2⟩ := hcopy 2 3 w1 hbw1 (by omega) (by omega) (by rw [hagw1 (uReg 19) (by decide), hagw0 (uReg 19) (by decide), hr19]) hp1
  have hp2 : ∀ a < outBase, memRead w2.mem a = memRead s.mem a := fun a ha => by rw [hmw2, memRead_memWrite_ne _ _ _ _ (by omega), hp1 a ha]
  obtain ⟨w3, hbw3, hmw3, hiw3, how3, hagw3, hxw3⟩ := hcopy 3 4 w2 hbw2 (by omega) (by omega) (by rw [hagw2 (uReg 19) (by decide), hagw1 (uReg 19) (by decide), hagw0 (uReg 19) (by decide), hr19]) hp2
  have hp3 : ∀ a < outBase, memRead w3.mem a = memRead s.mem a := fun a ha => by rw [hmw3, memRead_memWrite_ne _ _ _ _ (by omega), hp2 a ha]
  obtain ⟨w4, hbw4, hmw4, hiw4, how4, hagw4, hxw4⟩ := hcopy 4 5 w3 hbw3 (by omega) (by omega) (by rw [hagw3 (uReg 19) (by decide), hagw2 (uReg 19) (by decide), hagw1 (uReg 19) (by decide), hagw0 (uReg 19) (by decide), hr19]) hp3
  have hp4 : ∀ a < outBase, memRead w4.mem a = memRead s.mem a := fun a ha => by rw [hmw4, memRead_memWrite_ne _ _ _ _ (by omega), hp3 a ha]
  obtain ⟨w5, hbw5, hmw5, hiw5, how5, hagw5, hxw5⟩ := hcopy 5 6 w4 hbw4 (by omega) (by omega) (by rw [hagw4 (uReg 19) (by decide), hagw3 (uReg 19) (by decide), hagw2 (uReg 19) (by decide), hagw1 (uReg 19) (by decide), hagw0 (uReg 19) (by decide), hr19]) hp4
  have hp5 : ∀ a < outBase, memRead w5.mem a = memRead s.mem a := fun a ha => by rw [hmw5, memRead_memWrite_ne _ _ _ _ (by omega), hp4 a ha]
  obtain ⟨w6, hbw6, hmw6, hiw6, how6, hagw6, hxw6⟩ := hcopy 6 7 w5 hbw5 (by omega) (by omega) (by rw [hagw5 (uReg 19) (by decide), hagw4 (uReg 19) (by decide), hagw3 (uReg 19) (by decide), hagw2 (uReg 19) (by decide), hagw1 (uReg 19) (by decide), hagw0 (uReg 19) (by decide), hr19]) hp5
  have hp6 : ∀ a < outBase, memRead w6.mem a = memRead s.mem a := fun a ha => by rw [hmw6, memRead_memWrite_ne _ _ _ _ (by omega), hp5 a ha]
  obtain ⟨w7, hbw7, hmw7, hiw7, how7, hagw7, hxw7⟩ := hcopy 7 9 w6 hbw6 (by omega) (by omega) (by rw [hagw6 (uReg 19) (by decide), hagw5 (uReg 19) (by decide), hagw4 (uReg 19) (by decide), hagw3 (uReg 19) (by decide), hagw2 (uReg 19) (by decide), hagw1 (uReg 19) (by decide), hagw0 (uReg 19) (by decide), hr19]) hp6
  have hp7 : ∀ a < outBase, memRead w7.mem a = memRead s.mem a := fun a ha => by rw [hmw7, memRead_memWrite_ne _ _ _ _ (by omega), hp6 a ha]
  obtain ⟨w8, hbw8, hmw8, hiw8, how8, hagw8, hxw8⟩ := hcopy 8 10 w7 hbw7 (by omega) (by omega) (by rw [hagw7 (uReg 19) (by decide), hagw6 (uReg 19) (by decide), hagw5 (uReg 19) (by decide), hagw4 (uReg 19) (by decide), hagw3 (uReg 19) (by decide), hagw2 (uReg 19) (by decide), hagw1 (uReg 19) (by decide), hagw0 (uReg 19) (by decide), hr19]) hp7
  have hagAll : ∀ r : UReg, w8.regs (uReg r) = s.regs (uReg r) := fun r => by
    rw [hagw8 (uReg r) r.isLt, hagw7 (uReg r) r.isLt, hagw6 (uReg r) r.isLt, hagw5 (uReg r) r.isLt,
      hagw4 (uReg r) r.isLt, hagw3 (uReg r) r.isLt, hagw2 (uReg r) r.isLt, hagw1 (uReg r) r.isLt, hagw0 (uReg r) r.isLt]
  obtain ⟨f1, hbf1, hmf1, hif1, hof1, hrf1, hagf1, hxf1⟩ :=
    rAssign_execV (dst := 6) (e := .sub (.mul (.const 12) (.reg 5)) (.const 11)) hbw8 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hagAll 5, hr5, max_le_iff]; and_intros <;> omega)
  have hf1_19 : f1.regs (uReg 19) = outBase := by rw [hagf1 19 (by decide), hagAll 19, hr19]
  obtain ⟨f2, hbf2, hmf2, hif2, hof2, hrf2, hagf2, hxf2⟩ :=
    rAssign_execV (dst := 21) (e := .add (.reg 19) (.const 9)) hbf1 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hf1_19, max_le_iff]; and_intros <;> omega)
  have hmemF : f2.mem =
      memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite
        s.mem (outBase + 0) (xs.getD 0 0)) (outBase + 1) (xs.getD 2 0)) (outBase + 2) (xs.getD 3 0))
        (outBase + 3) (xs.getD 4 0)) (outBase + 4) (xs.getD 5 0)) (outBase + 5) (xs.getD 6 0))
        (outBase + 6) (xs.getD 7 0)) (outBase + 7) (xs.getD 9 0)) (outBase + 8) (xs.getD 10 0) := by
    rw [hmf2, hmf1, hmw8, hmw7, hmw6, hmw5, hmw4, hmw3, hmw2, hmw1, hmw0']
  refine ⟨f2, hbf2,
    by rw [hif2, hif1, hiw8, hiw7, hiw6, hiw5, hiw4, hiw3, hiw2, hiw1, hiw0],
    by rw [hof2, hof1, how8, how7, how6, how5, how4, how3, how2, how1, how0],
    by rw [hagf2 6 (by decide), hrf1, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, hagAll 5, hr5],
    by rw [hrf2, RTerm.eval, RTerm.eval, RTerm.eval, hf1_19],
    fun r h6 h21 => by rw [hagf2 r h21, hagf1 r h6, hagAll r],
    ?_, ?_,
    (hxw0.seq (hxw1.seq (hxw2.seq (hxw3.seq (hxw4.seq (hxw5.seq (hxw6.seq (hxw7.seq (hxw8.seq (hxf1.seq hxf2)))))))))).mono
      (by simp [RTerm.steps]) le_rfl le_rfl⟩
  · intro j hj
    have hj9 : j < 9 := hj
    rw [hmemF]
    interval_cases j <;>
    simp only [hdr, List.getElem_cons_zero, List.getElem_cons_succ] <;>
    repeat (first | rw [memRead_memWrite_self] | rw [memRead_memWrite_ne _ _ _ _ (by omega)])
  · intro addr haddr
    rw [hmemF]
    repeat (rw [memRead_memWrite_ne _ _ _ _ (by omega)])

/-! #### Phase B3: Coarse Centers Emitter (`rStageBCoarseCenters`) -/

private def rStageBTileOffset : RAMProg 32 :=
  rSeq [
    rAssign 15 (.sub (.mul (.const 6) (.reg 5)) (.const 5)),
    rIfNz (.lt (.reg 9) (.reg 15))
      (rSeq [
        rAssign 16 (.add (.const 5) (.reg 9)),
        rAssign 17 (.mod (.div (.reg 16) (.reg 5)) (.const 6)),
        rAssign 18 (.mod (.reg 16) (.reg 5)),
        rAssign 16 (.add (.reg 5) (.sub (.reg 5) (.reg 18))),
        rAssign 18 (.add (.reg 5) (.reg 18))
      ])
      (rSeq [
        rAssign 23 (.sub (.reg 5) (.const 1)),
        rAssign 16 (.mod (.add (.const 5) (.sub (.reg 9) (.reg 15))) (.mul (.const 6) (.reg 23))),
        rAssign 17 (.mod (.div (.reg 16) (.reg 23)) (.const 6)),
        rAssign 18 (.mod (.reg 16) (.reg 23)),
        rAssign 16 (.add (.reg 5) (.sub (.reg 23) (.reg 18))),
        rAssign 18 (.add (.reg 5) (.reg 18))
      ]),
    rRotNShift 5 17 16 18 20 22 23
  ]

private lemma rStageBTileOffset_execV {q loc V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (hq12 : 12 ≤ q) (hloc : loc < 12 * q - 11) (hV : 12 * q + 20 ≤ V)
    (hr5 : s.regs (uReg 5) = q) (hr9 : s.regs (uReg 9) = loc) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 20) = (tileLocalOffsetShift q loc).1 ∧
      s'.regs (uReg 22) = (tileLocalOffsetShift q loc).2 ∧
      (∀ r : UReg, r.val ≤ 14 ∨ r = 19 ∨ r = 21 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      ExecV rStageBTileOffset s s' 105 V M := by
  set oLen := 6 * q - 5
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr15_1, hag1, hx1⟩ :=
    rAssign_execV (dst := 15) (e := .sub (.mul (.const 6) (.reg 5)) (.const 5)) hs (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hr5, max_le_iff]; and_intros <;> omega)
  have hr15_1' : s1.regs (uReg 15) = oLen := by rw [hr15_1]; simp [RTerm.eval, hr5, oLen]
  have hs1_5 : s1.regs (uReg 5) = q := by rw [hag1 5 (by decide), hr5]
  have hs1_9 : s1.regs (uReg 9) = loc := by rw [hag1 9 (by decide), hr9]
  let sideV := if loc < oLen then ((5 + loc) / q) % 6 else (((5 + (loc - oLen)) % (6 * (q - 1))) / (q - 1)) % 6
  let xV := if loc < oLen then q + (q - (5 + loc) % q) else q + ((q - 1) - ((5 + (loc - oLen)) % (6 * (q - 1))) % (q - 1))
  let yV := if loc < oLen then q + (5 + loc) % q else q + ((5 + (loc - oLen)) % (6 * (q - 1))) % (q - 1)
  have hxy_le : xV + yV ≤ 3 * q := by
    dsimp only [xV, yV]
    split_ifs
    · have : (5 + loc) % q < q := Nat.mod_lt _ (by omega); omega
    · have : ((5 + (loc - oLen)) % (6 * (q - 1))) % (q - 1) < q - 1 := Nat.mod_lt _ (by omega); omega
  let Q : RAMState 32 → Prop := fun st =>
    st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
    st.regs (uReg 17) = sideV ∧ st.regs (uReg 16) = xV ∧ st.regs (uReg 18) = yV ∧
    (∀ r : UReg, r.val ≤ 14 ∨ r = 19 ∨ r = 21 → st.regs (uReg r) = s.regs (uReg r))
  obtain ⟨s2, hb2, hQ2, hx2⟩ :=
    rIfNz_execV (cond := .lt (.reg 9) (.reg 15)) (K := 35) hb1 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hb1.1 _, hb1.1 _⟩, ?_⟩; split_ifs <;> omega) (P := Q)
      (fun hlt_nz t0 hbt0 hmt0 hit0 hot0 hagt0 => by
        have hlt : loc < oLen := by simp only [RTerm.eval, hs1_9, hr15_1'] at hlt_nz; split_ifs at hlt_nz with h <;> [exact h; contradiction]
        have ht0_r : ∀ r : UReg, t0.regs (uReg r) = s1.regs (uReg r) := fun r => hagt0 (uReg r) r.isLt
        have ht0_5 : t0.regs (uReg 5) = q := by rw [ht0_r 5, hs1_5]
        have ht0_9 : t0.regs (uReg 9) = loc := by rw [ht0_r 9, hs1_9]
        set k := 5 + loc
        have hr_lt : k % q < q := Nat.mod_lt _ (by omega)
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hr16_1, hagt1, hext1⟩ :=
          rAssign_execV (dst := 16) (e := .add (.const 5) (.reg 9)) hbt0 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht0_9, max_le_iff]; and_intros <;> omega)
        have hr16_1' : t1.regs (uReg 16) = k := by rw [hr16_1]; simp [RTerm.eval, ht0_9, k]
        have ht1_5 : t1.regs (uReg 5) = q := by rw [hagt1 5 (by decide), ht0_5]
        obtain ⟨t2, hbt2, hmt2, hit2, hot2, hr17_2, hagt2, hext2⟩ :=
          rAssign_execV (dst := 17) (e := .mod (.div (.reg 16) (.reg 5)) (.const 6)) hbt1 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hr16_1', ht1_5, max_le_iff]
                have hdv : k / q ≤ k := Nat.div_le_self _ _; have hmd : (k / q) % 6 ≤ 6 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
                and_intros <;> omega)
        have hr17_2' : t2.regs (uReg 17) = (k / q) % 6 := by rw [hr17_2]; simp [RTerm.eval, hr16_1', ht1_5]
        have ht2_16 : t2.regs (uReg 16) = k := by rw [hagt2 16 (by decide), hr16_1']
        have ht2_5 : t2.regs (uReg 5) = q := by rw [hagt2 5 (by decide), ht1_5]
        obtain ⟨t3, hbt3, hmt3, hit3, hot3, hr18_3, hagt3, hext3⟩ :=
          rAssign_execV (dst := 18) (e := .mod (.reg 16) (.reg 5)) hbt2 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht2_16, ht2_5, max_le_iff]; and_intros <;> omega)
        have hr18_3' : t3.regs (uReg 18) = k % q := by rw [hr18_3]; simp [RTerm.eval, ht2_16, ht2_5]
        have ht3_5 : t3.regs (uReg 5) = q := by rw [hagt3 5 (by decide), ht2_5]
        obtain ⟨t4, hbt4, hmt4, hit4, hot4, hr16_4, hagt4, hext4⟩ :=
          rAssign_execV (dst := 16) (e := .add (.reg 5) (.sub (.reg 5) (.reg 18))) hbt3 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht3_5, hr18_3', max_le_iff]; and_intros <;> omega)
        have hr16_4' : t4.regs (uReg 16) = q + (q - k % q) := by rw [hr16_4]; simp [RTerm.eval, ht3_5, hr18_3']
        have ht4_5 : t4.regs (uReg 5) = q := by rw [hagt4 5 (by decide), ht3_5]
        have ht4_18 : t4.regs (uReg 18) = k % q := by rw [hagt4 18 (by decide), hr18_3']
        obtain ⟨t5, hbt5, hmt5, hit5, hot5, hr18_5, hagt5, hext5⟩ :=
          rAssign_execV (dst := 18) (e := .add (.reg 5) (.reg 18)) hbt4 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht4_5, ht4_18, max_le_iff]; and_intros <;> omega)
        refine ⟨t5, hbt5,
          ⟨by rw [hmt5, hmt4, hmt3, hmt2, hmt1, hmt0, hm1],
           by rw [hit5, hit4, hit3, hit2, hit1, hit0, hi1],
           by rw [hot5, hot4, hot3, hot2, hot1, hot0, ho1],
           by rw [hagt5 17 (by decide), hagt4 17 (by decide), hagt3 17 (by decide), hr17_2']; simp [sideV, hlt, k],
           by rw [hagt5 16 (by decide), hr16_4']; simp [xV, hlt, k],
           by rw [hr18_5]; simp [RTerm.eval, ht4_5, ht4_18, yV, hlt, k],
           fun r hr => by
             have hne : r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 17 ∧ r ≠ 18 := by
               rcases hr with h | rfl | rfl; exact ⟨uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega)⟩
               · decide
               · decide
             rw [hagt5 r hne.2.2.2, hagt4 r hne.2.1, hagt3 r hne.2.2.2, hagt2 r hne.2.2.1, hagt1 r hne.2.1, ht0_r r, hag1 r hne.1]⟩,
          (hext1.seq (hext2.seq (hext3.seq (hext4.seq hext5)))).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
      (fun hge_z t0 hbt0 hmt0 hit0 hot0 hagt0 => by
        have hnlt : ¬ loc < oLen := by
          simp only [RTerm.eval, hs1_9, hr15_1'] at hge_z; intro h; rw [ite_eq_left h] at hge_z; exact one_ne_zero hge_z
        have ht0_r : ∀ r : UReg, t0.regs (uReg r) = s1.regs (uReg r) := fun r => hagt0 (uReg r) r.isLt
        have ht0_5 : t0.regs (uReg 5) = q := by rw [ht0_r 5, hs1_5]
        have ht0_9 : t0.regs (uReg 9) = loc := by rw [ht0_r 9, hs1_9]
        have ht0_15 : t0.regs (uReg 15) = oLen := by rw [ht0_r 15, hr15_1']
        set q' := q - 1
        set k := (5 + (loc - oLen)) % (6 * q')
        have hk_lt : k < 6 * q' := Nat.mod_lt _ (by omega)
        have hr_lt : k % q' < q' := Nat.mod_lt _ (by omega)
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hr23_1, hagt1, hext1⟩ :=
          rAssign_execV (dst := 23) (e := .sub (.reg 5) (.const 1)) hbt0 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht0_5, max_le_iff]; and_intros <;> omega)
        have hr23_1' : t1.regs (uReg 23) = q' := by rw [hr23_1]; simp [RTerm.eval, ht0_5, q']
        have ht1_9 : t1.regs (uReg 9) = loc := by rw [hagt1 9 (by decide), ht0_9]
        have ht1_15 : t1.regs (uReg 15) = oLen := by rw [hagt1 15 (by decide), ht0_15]
        obtain ⟨t2, hbt2, hmt2, hit2, hot2, hr16_2, hagt2, hext2⟩ :=
          rAssign_execV (dst := 16) (e := .mod (.add (.const 5) (.sub (.reg 9) (.reg 15))) (.mul (.const 6) (.reg 23)))
            hbt1 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht1_9, ht1_15, hr23_1', max_le_iff]; and_intros <;> omega)
        have hr16_2' : t2.regs (uReg 16) = k := by rw [hr16_2]; simp [RTerm.eval, ht1_9, ht1_15, hr23_1', k]
        have ht2_23 : t2.regs (uReg 23) = q' := by rw [hagt2 23 (by decide), hr23_1']
        obtain ⟨t3, hbt3, hmt3, hit3, hot3, hr17_3, hagt3, hext3⟩ :=
          rAssign_execV (dst := 17) (e := .mod (.div (.reg 16) (.reg 23)) (.const 6)) hbt2 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hr16_2', ht2_23, max_le_iff]
                have hdv : k / q' ≤ k := Nat.div_le_self _ _; have hmd : (k / q') % 6 ≤ 6 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
                and_intros <;> omega)
        have hr17_3' : t3.regs (uReg 17) = (k / q') % 6 := by rw [hr17_3]; simp [RTerm.eval, hr16_2', ht2_23]
        have ht3_16 : t3.regs (uReg 16) = k := by rw [hagt3 16 (by decide), hr16_2']
        have ht3_23 : t3.regs (uReg 23) = q' := by rw [hagt3 23 (by decide), ht2_23]
        obtain ⟨t4, hbt4, hmt4, hit4, hot4, hr18_4, hagt4, hext4⟩ :=
          rAssign_execV (dst := 18) (e := .mod (.reg 16) (.reg 23)) hbt3 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht3_16, ht3_23, max_le_iff]; and_intros <;> omega)
        have hr18_4' : t4.regs (uReg 18) = k % q' := by rw [hr18_4]; simp [RTerm.eval, ht3_16, ht3_23]
        have ht4_5 : t4.regs (uReg 5) = q := by rw [hagt4 5 (by decide), hagt3 5 (by decide), hagt2 5 (by decide), hagt1 5 (by decide), ht0_5]
        have ht4_23 : t4.regs (uReg 23) = q' := by rw [hagt4 23 (by decide), ht3_23]
        obtain ⟨t5, hbt5, hmt5, hit5, hot5, hr16_5, hagt5, hext5⟩ :=
          rAssign_execV (dst := 16) (e := .add (.reg 5) (.sub (.reg 23) (.reg 18))) hbt4 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht4_5, ht4_23, hr18_4', max_le_iff]; and_intros <;> omega)
        have hr16_5' : t5.regs (uReg 16) = q + (q' - k % q') := by rw [hr16_5]; simp [RTerm.eval, ht4_5, ht4_23, hr18_4']
        have ht5_5 : t5.regs (uReg 5) = q := by rw [hagt5 5 (by decide), ht4_5]
        have ht5_18 : t5.regs (uReg 18) = k % q' := by rw [hagt5 18 (by decide), hr18_4']
        obtain ⟨t6, hbt6, hmt6, hit6, hot6, hr18_6, hagt6, hext6⟩ :=
          rAssign_execV (dst := 18) (e := .add (.reg 5) (.reg 18)) hbt5 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht5_5, ht5_18, max_le_iff]; and_intros <;> omega)
        refine ⟨t6, hbt6,
          ⟨by rw [hmt6, hmt5, hmt4, hmt3, hmt2, hmt1, hmt0, hm1],
           by rw [hit6, hit5, hit4, hit3, hit2, hit1, hit0, hi1],
           by rw [hot6, hot5, hot4, hot3, hot2, hot1, hot0, ho1],
           by rw [hagt6 17 (by decide), hagt5 17 (by decide), hagt4 17 (by decide), hr17_3']; simp [sideV, hnlt, k, q'],
           by rw [hagt6 16 (by decide), hr16_5']; simp [xV, hnlt, k, q'],
           by rw [hr18_6]; simp [RTerm.eval, ht5_5, ht5_18, yV, hnlt, k, q'],
           fun r hr => by
             have hne : r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 17 ∧ r ≠ 18 ∧ r ≠ 23 := by
               rcases hr with h | rfl | rfl
               · exact ⟨uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
                   uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega)⟩
               · decide
               · decide
             rw [hagt6 r hne.2.2.2.1, hagt5 r hne.2.1, hagt4 r hne.2.2.2.1, hagt3 r hne.2.2.1, hagt2 r hne.2.1,
               hagt1 r hne.2.2.2.2, ht0_r r, hag1 r hne.1]⟩,
          (hext1.seq (hext2.seq (hext3.seq (hext4.seq (hext5.seq hext6))))).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
  rcases hQ2 with ⟨hm2, hi2, ho2, hr17_2, hr16_2, hr18_2, hP2⟩
  obtain ⟨s3, hb3, hm3, hi3, ho3, hr20_3, hr22_3, hag3, hx3⟩ :=
    rRotNShift_execV (rS := 5) (rD := 17) (rX := 16) (rY := 18) (rOutX := 20) (rOutY := 22) (rTmp := 23)
      (S := q) (d := sideV) (x := xV) (y := yV)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hb2 (by omega) (by omega) (by omega)
      (by rw [hP2 5 (Or.inl (by decide)), hr5]) hr17_2 hr16_2 hr18_2
  have hrot_eq : rotNShift q sideV xV yV = tileLocalOffsetShift q loc := by
    unfold tileLocalOffsetShift; dsimp only [oLen, sideV, xV, yV]; split_ifs <;> rfl
  refine ⟨s3, hb3, hm3.trans hm2, hi3.trans hi2, ho3.trans ho2,
    by rw [hr20_3, hrot_eq], by rw [hr22_3, hrot_eq],
    fun r hr => by
      have hne : r ≠ 20 ∧ r ≠ 22 ∧ r ≠ 23 := by
        rcases hr with h | rfl | rfl
        · exact ⟨uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega)⟩
        · decide
        · decide
      rw [hag3 r hne.1 hne.2.1 hne.2.2, hP2 r hr],
    (hx1.seq (hx2.seq hx3)).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩

private def rStageBCoarseCenters : RAMProg 32 :=
  rFor 7 8 (.reg 3) (rSeq [
    rAssign 11 (.load (.add (.const 11) (.mul (.const 2) (.reg 7)))),
    rAssign 12 (.load (.add (.const 12) (.mul (.const 2) (.reg 7)))),
    rAssign 13 (.sub (.add (.reg 0) (.mul (.add (.reg 5) (.const 1)) (.reg 11))) (.mul (.reg 5) (.reg 12))),
    rAssign 14 (.add (.add (.reg 0) (.mul (.reg 5) (.reg 11))) (.mul (.add (.mul (.const 2) (.reg 5)) (.const 1)) (.reg 12))),
    rFor 9 10 (.reg 6) (rSeq [
      rStageBTileOffset,
      rStore (.reg 21) (.sub (.add (.reg 13) (.reg 20)) (.reg 5)),
      rStore (.add (.reg 21) (.const 1)) (.sub (.add (.reg 14) (.reg 22)) (.reg 5)),
      rAssign 21 (.add (.reg 21) (.const 2))
    ])
  ])

private lemma rStageBCoarseCenters_execV {budget nS q p0 V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (h1nS : 1 ≤ nS) (hq12 : 12 ≤ q) (hdisj : 11 + 2 * nS ≤ p0)
    (hbud : (3 * q + 1) * (2 * nS) + q ≤ budget)
    (hsites : ∀ i < nS, xs.getD (11 + 2 * i) 0 ≤ 2 * nS ∧ xs.getD (11 + 2 * i + 1) 0 ≤ 2 * nS)
    (hM : p0 + 2 * (nS * (12 * q - 11)) < M)
    (hV : p0 + 2 * (nS * (12 * q - 11)) + 4 * budget + 12 * q + 20 ≤ V)
    (hr0 : s.regs (uReg 0) = budget) (hr3 : s.regs (uReg 3) = nS) (hr5 : s.regs (uReg 5) = q)
    (hr6 : s.regs (uReg 6) = 12 * q - 11) (hr21 : s.regs (uReg 21) = p0)
    (hmem : ∀ j < 11 + 2 * nS, memRead s.mem j = xs.getD j 0) :
    let out := stageBCoarseCenters budget q xs nS
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 21) = p0 + out.length ∧
      (∀ r : UReg, r.val ≤ 6 ∨ r = 19 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      (∀ k (hk : k < out.length), memRead s'.mem (p0 + k) = out[k]'hk) ∧
      (∀ addr < p0, memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV rStageBCoarseCenters s s' (nS * (135 * (12 * q - 11) + 45) + 10) V M := by
  intro out
  set ts := 12 * q - 11
  let tileOut : ℕ → List ℕ := fun vIdx =>
    let px := xs.getD (11 + 2 * vIdx) 0
    let py := xs.getD (11 + 2 * vIdx + 1) 0
    (List.range ts).flatMap fun loc => [(coarseCenterShift budget q px py loc).1, (coarseCenterShift budget q px py loc).2]
  let prefOut : ℕ → List ℕ := fun vCnt => (List.range vCnt).flatMap tileOut
  have htileLen : ∀ vIdx, (tileOut vIdx).length = 2 * ts := fun vIdx => by
    dsimp only [tileOut]; rw [flatMap_pair_len, List.length_range]
  have hprefLen : ∀ vCnt, (prefOut vCnt).length = 2 * (vCnt * ts) := fun vCnt => by
    induction vCnt with
    | zero => simp [prefOut]
    | succ k ih =>
      dsimp only [prefOut] at ih ⊢
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, htileLen]
      ring
  have hkeep_ne : ∀ r : UReg, r.val ≤ 6 ∨ r = 19 →
      r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 21 := fun r hr => by
    rcases hr with h | rfl
    · exact ⟨uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
        uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
        uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega)⟩
    · decide
  obtain ⟨sEnd, hbEnd, ⟨hiE, hoE, _, _, hr21E, hPE, hWE, hME⟩, hxEnd⟩ :=
    rFor_execV (i := 7) (limReg := 8) (lim := .reg 3) (N := nS) (K := 135 * ts + 40) (by decide) hs (by omega)
      (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hs.1 _) (by rw [RTerm.eval, hr3])
      (inv := fun vCnt st =>
        st.inp = s.inp ∧ st.out = s.out ∧ st.regs (uReg 7) = vCnt ∧ st.regs (uReg 8) = nS ∧
        st.regs (uReg 21) = p0 + (prefOut vCnt).length ∧
        (∀ r : UReg, r.val ≤ 6 ∨ r = 19 → st.regs (uReg r) = s.regs (uReg r)) ∧
        (∀ k (hk : k < (prefOut vCnt).length), memRead st.mem (p0 + k) = (prefOut vCnt)[k]'hk) ∧
        (∀ addr < p0, memRead st.mem addr = memRead s.mem addr))
      (fun s0 _ hm0 hi0 ho0 h8 h7 hrest0 =>
        ⟨hi0, ho0, h7, h8, by rw [hrest0 21 (by decide) (by decide), hr21]; simp [prefOut],
         fun r hr => hrest0 r (hkeep_ne r hr).1 (hkeep_ne r hr).2.1,
         fun _ hk => by simp [prefOut] at hk, fun addr _ => by rw [hm0]⟩)
      (fun vIdx st hv hst ⟨hist, host, hst7, hst8, hst21, hstP, hstW, hstM⟩ => by
        refine ⟨hst7, hst8, ?_⟩
        set px := xs.getD (11 + 2 * vIdx) 0
        set py := xs.getD (11 + 2 * vIdx + 1) 0
        have hpx : px ≤ 2 * nS := (hsites vIdx hv).1
        have hpy : py ≤ 2 * nS := (hsites vIdx hv).2
        have hqpx : (q + 1) * px ≤ budget := by
          have : (q + 1) * px ≤ (3 * q + 1) * (2 * nS) := Nat.mul_le_mul (by omega) hpx; omega
        have hqpy : q * py ≤ budget := by
          have : q * py ≤ (3 * q + 1) * (2 * nS) := Nat.mul_le_mul (by omega) hpy; omega
        have h2qpy : (2 * q + 1) * py ≤ budget := by
          have : (2 * q + 1) * py ≤ (3 * q + 1) * (2 * nS) := Nat.mul_le_mul (by omega) hpy; omega
        have hsum_y : q * px + (2 * q + 1) * py ≤ budget := by
          have h1 : q * px ≤ q * (2 * nS) := Nat.mul_le_mul_left q hpx
          have h2 : (2 * q + 1) * py ≤ (2 * q + 1) * (2 * nS) := Nat.mul_le_mul_left _ hpy
          have h3 : q * (2 * nS) + (2 * q + 1) * (2 * nS) = (3 * q + 1) * (2 * nS) := by ring
          omega
        have hst0 : st.regs (uReg 0) = budget := by rw [hstP 0 (Or.inl (by decide)), hr0]
        have hst5 : st.regs (uReg 5) = q := by rw [hstP 5 (Or.inl (by decide)), hr5]
        have hst6 : st.regs (uReg 6) = ts := by rw [hstP 6 (Or.inl (by decide)), hr6]
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hr11_1, hagt1, hext1⟩ :=
          rAssign_execV (dst := 11) (e := .load (.add (.const 11) (.mul (.const 2) (.reg 7)))) hst (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst7, max_le_iff]; exact ⟨by and_intros <;> omega, hst.memRead_le _⟩)
        have hr11_1' : t1.regs (uReg 11) = px := by
          rw [hr11_1, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, hst7,
            hstM _ (by omega), hmem _ (by omega)]
        have ht1_7 : t1.regs (uReg 7) = vIdx := by rw [hagt1 7 (by decide), hst7]
        obtain ⟨t2, hbt2, hmt2, hit2, hot2, hr12_2, hagt2, hext2⟩ :=
          rAssign_execV (dst := 12) (e := .load (.add (.const 12) (.mul (.const 2) (.reg 7)))) hbt1 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht1_7, max_le_iff]; exact ⟨by and_intros <;> omega, hbt1.memRead_le _⟩)
        have hr12_2' : t2.regs (uReg 12) = py := by
          rw [hr12_2, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, ht1_7, hmt1,
            hstM _ (by omega), hmem _ (by omega)]; congr 1; omega
        have ht2_0 : t2.regs (uReg 0) = budget := by rw [hagt2 0 (by decide), hagt1 0 (by decide), hst0]
        have ht2_5 : t2.regs (uReg 5) = q := by rw [hagt2 5 (by decide), hagt1 5 (by decide), hst5]
        have ht2_11 : t2.regs (uReg 11) = px := by rw [hagt2 11 (by decide), hr11_1']
        obtain ⟨t3, hbt3, hmt3, hit3, hot3, hr13_3, hagt3, hext3⟩ :=
          rAssign_execV (dst := 13) (e := .sub (.add (.reg 0) (.mul (.add (.reg 5) (.const 1)) (.reg 11))) (.mul (.reg 5) (.reg 12)))
            hbt2 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht2_0, ht2_5, ht2_11, hr12_2', max_le_iff]; and_intros <;> omega)
        have hr13_3' : t3.regs (uReg 13) = budget + (q + 1) * px - q * py := by
          rw [hr13_3]; simp [RTerm.eval, ht2_0, ht2_5, ht2_11, hr12_2']
        have ht3_0 : t3.regs (uReg 0) = budget := by rw [hagt3 0 (by decide), ht2_0]
        have ht3_5 : t3.regs (uReg 5) = q := by rw [hagt3 5 (by decide), ht2_5]
        have ht3_11 : t3.regs (uReg 11) = px := by rw [hagt3 11 (by decide), ht2_11]
        have ht3_12 : t3.regs (uReg 12) = py := by rw [hagt3 12 (by decide), hr12_2']
        obtain ⟨t4, hbt4, hmt4, hit4, hot4, hr14_4, hagt4, hext4⟩ :=
          rAssign_execV (dst := 14)
            (e := .add (.add (.reg 0) (.mul (.reg 5) (.reg 11))) (.mul (.add (.mul (.const 2) (.reg 5)) (.const 1)) (.reg 12)))
            hbt3 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht3_0, ht3_5, ht3_11, ht3_12, max_le_iff]; and_intros <;> omega)
        have hr14_4' : t4.regs (uReg 14) = budget + q * px + (2 * q + 1) * py := by
          rw [hr14_4]; simp [RTerm.eval, ht3_0, ht3_5, ht3_11, ht3_12]
        have ht4_mem : t4.mem = st.mem := by rw [hmt4, hmt3, hmt2, hmt1]
        have ht4_O : ∀ r : UReg, r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → t4.regs (uReg r) = st.regs (uReg r) :=
          fun r h11 h12 h13 h14 => by rw [hagt4 r h14, hagt3 r h13, hagt2 r h12, hagt1 r h11]
        have ht4_13 : t4.regs (uReg 13) = budget + (q + 1) * px - q * py := by rw [hagt4 13 (by decide), hr13_3']
        set p1 := p0 + (prefOut vIdx).length
        let locPref : ℕ → List ℕ := fun lCnt =>
          (List.range lCnt).flatMap fun loc => [(coarseCenterShift budget q px py loc).1, (coarseCenterShift budget q px py loc).2]
        have hlocLen : ∀ lCnt, (locPref lCnt).length = 2 * lCnt := fun lCnt => by
          dsimp only [locPref]; rw [flatMap_pair_len, List.length_range]
        obtain ⟨t5, hbt5, ⟨hit5, hot5, _, _, hr21_5, ht5_O, ht5_W, ht5_M⟩, hext5⟩ :=
          rFor_execV (i := 9) (limReg := 10) (lim := .reg 6) (N := ts) (K := 125) (by decide) hbt4 (by omega)
            (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hbt4.1 _)
            (by rw [RTerm.eval, ht4_O 6 (by decide) (by decide) (by decide) (by decide), hst6])
            (inv := fun lCnt u =>
              u.inp = t4.inp ∧ u.out = t4.out ∧ u.regs (uReg 9) = lCnt ∧ u.regs (uReg 10) = ts ∧
              u.regs (uReg 21) = p1 + 2 * lCnt ∧
              (∀ r : UReg, r.val ≤ 8 ∨ r = 13 ∨ r = 14 ∨ r = 19 → u.regs (uReg r) = t4.regs (uReg r)) ∧
              (∀ k (hk : k < (locPref lCnt).length), memRead u.mem (p1 + k) = (locPref lCnt)[k]'hk) ∧
              (∀ addr < p1, memRead u.mem addr = memRead st.mem addr))
            (fun u0 _ hmu0 hiu0 hou0 h10 h9 hrest0 =>
              ⟨hiu0, hou0, h9, h10,
               by rw [hrest0 21 (by decide) (by decide), ht4_O 21 (by decide) (by decide) (by decide) (by decide), hst21]; omega,
               fun r hr => hrest0 r (uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl | rfl <;> (dsimp; omega)))
                 (uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl | rfl <;> (dsimp; omega))),
               fun _ hk => by simp [locPref] at hk,
               fun addr _ => by rw [hmu0, ht4_mem]⟩)
            (fun loc u hloc hbu ⟨hiu, hou, hu9, hu10, hu21, huP, huW, huM⟩ => by
              refine ⟨hu9, hu10, ?_⟩
              have hu5 : u.regs (uReg 5) = q := by rw [huP 5 (Or.inl (by decide)), ht4_O 5 (by decide) (by decide) (by decide) (by decide), hst5]
              obtain ⟨u1, hbu1, hmu1, hiu1, hou1, hu20_1, hu22_1, hagu1, hexu1⟩ :=
                rStageBTileOffset_execV hbu hq12 hloc (by omega) hu5 hu9
              have hoff_bd : (tileLocalOffsetShift q loc).1 ≤ 2 * q ∧ (tileLocalOffsetShift q loc).2 ≤ 2 * q := by
                have hsp := tileLocalOffsetShift_spec hq12 loc
                have htd := tileLocalOffset_triDist_le hq12 loc
                have hx : |(tileLocalOffset q loc).1| ≤ (q : ℤ) := by
                  have h := le_max_left |(tileLocalOffset q loc).1 - 0| (max |(tileLocalOffset q loc).2 - 0| |((tileLocalOffset q loc).1 - 0) + ((tileLocalOffset q loc).2 - 0)|)
                  simpa [triDist] using le_trans h htd
                have hy : |(tileLocalOffset q loc).2| ≤ (q : ℤ) := by
                  have h := le_trans (le_max_left |(tileLocalOffset q loc).2 - 0| |((tileLocalOffset q loc).1 - 0) + ((tileLocalOffset q loc).2 - 0)|) (le_max_right |(tileLocalOffset q loc).1 - 0| _)
                  simpa [triDist] using le_trans h htd
                have hxb := abs_le.mp hx; have hyb := abs_le.mp hy; omega
              have hu1_5 : u1.regs (uReg 5) = q := by rw [hagu1 5 (Or.inl (by decide)), hu5]
              have hu1_13 : u1.regs (uReg 13) = budget + (q + 1) * px - q * py := by
                rw [hagu1 13 (Or.inl (by decide)), huP 13 (Or.inr (Or.inl rfl)), ht4_13]
              have hu1_14 : u1.regs (uReg 14) = budget + q * px + (2 * q + 1) * py := by
                rw [hagu1 14 (Or.inl (by decide)), huP 14 (Or.inr (Or.inr (Or.inl rfl))), hr14_4']
              have hu1_21 : u1.regs (uReg 21) = p1 + 2 * loc := by rw [hagu1 21 (Or.inr (Or.inr rfl)), hu21]
              have hidx_lt_M : p1 + 2 * loc + 1 < M := by
                have hmul : (vIdx + 1) * ts ≤ nS * ts := Nat.mul_le_mul_right ts (by omega)
                rw [Nat.add_mul, one_mul] at hmul
                have hpl := hprefLen vIdx; dsimp only [p1]; omega
              have hidx_le_V : p1 + 2 * loc + 2 ≤ V := by
                have hmul : (vIdx + 1) * ts ≤ nS * ts := Nat.mul_le_mul_right ts (by omega)
                rw [Nat.add_mul, one_mul] at hmul
                have hpl := hprefLen vIdx; dsimp only [p1]; omega
              obtain ⟨u2, hbu2, hmu2, hiu2, hou2, hagu2, hexu2⟩ :=
                rStore_execV (addr := .reg 21) (val := .sub (.add (.reg 13) (.reg 20)) (.reg 5)) hbu1
                  (by simp [RTerm.depth]) (by simp [RTerm.depth])
                  (by simp [RTerm.maxVal]; exact hbu1.1 _)
                  (by simp only [RTerm.maxVal, RTerm.eval, hu1_13, hu20_1, hu1_5, max_le_iff]; and_intros <;> omega)
                  (by rw [RTerm.eval, hu1_21]; omega)
              have hu2_21 : u2.regs (uReg 21) = p1 + 2 * loc := by rw [hagu2 (uReg 21) (by decide), hu1_21]
              have hu2_14 : u2.regs (uReg 14) = budget + q * px + (2 * q + 1) * py := by rw [hagu2 (uReg 14) (by decide), hu1_14]
              have hu2_22 : u2.regs (uReg 22) = (tileLocalOffsetShift q loc).2 := by rw [hagu2 (uReg 22) (by decide), hu22_1]
              have hu2_5 : u2.regs (uReg 5) = q := by rw [hagu2 (uReg 5) (by decide), hu1_5]
              obtain ⟨u3, hbu3, hmu3, hiu3, hou3, hagu3, hexu3⟩ :=
                rStore_execV (addr := .add (.reg 21) (.const 1)) (val := .sub (.add (.reg 14) (.reg 22)) (.reg 5)) hbu2
                  (by simp [RTerm.depth]) (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, hu2_21, max_le_iff]; and_intros <;> omega)
                  (by simp only [RTerm.maxVal, RTerm.eval, hu2_14, hu2_22, hu2_5, max_le_iff]; and_intros <;> omega)
                  (by simp only [RTerm.eval, hu2_21]; omega)
              have hu3_21 : u3.regs (uReg 21) = p1 + 2 * loc := by rw [hagu3 (uReg 21) (by decide), hu2_21]
              obtain ⟨u4, hbu4, hmu4, hiu4, hou4, hr21_4, hagu4, hexu4⟩ :=
                rAssign_execV (dst := 21) (e := .add (.reg 21) (.const 2)) hbu3 (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, hu3_21, max_le_iff]; and_intros <;> omega)
              have hu4_mem : u4.mem = memWrite (memWrite u.mem (p1 + 2 * loc) (coarseCenterShift budget q px py loc).1)
                  (p1 + 2 * loc + 1) (coarseCenterShift budget q px py loc).2 := by
                rw [hmu4, hmu3, hmu2, hmu1]
                simp only [RTerm.eval, hu2_21, hu1_21, hu1_13, hu20_1, hu1_5, hu2_14, hu2_22, hu2_5, coarseCenterShift]
              refine ⟨u4, hbu4,
                by rw [hagu4 9 (by decide), hagu3 (uReg 9) (by decide), hagu2 (uReg 9) (by decide), hagu1 9 (Or.inl (by decide)), hu9],
                by rw [hagu4 10 (by decide), hagu3 (uReg 10) (by decide), hagu2 (uReg 10) (by decide), hagu1 10 (Or.inl (by decide)), hu10],
                (hexu1.seq (hexu2.seq (hexu3.seq hexu4))).mono (by simp [RTerm.steps]) le_rfl le_rfl,
                fun uN hmN hiN hoN hr9N hagN => ?_⟩
              have huN_mem : uN.mem = memWrite (memWrite u.mem (p1 + 2 * loc) (coarseCenterShift budget q px py loc).1)
                  (p1 + 2 * loc + 1) (coarseCenterShift budget q px py loc).2 := hmN.trans hu4_mem
              refine ⟨hiN.trans (hiu4.trans (hiu3.trans (hiu2.trans (hiu1.trans hiu)))),
                hoN.trans (hou4.trans (hou3.trans (hou2.trans (hou1.trans hou)))),
                hr9N,
                by rw [hagN 10 (by decide), hagu4 10 (by decide), hagu3 (uReg 10) (by decide), hagu2 (uReg 10) (by decide),
                  hagu1 10 (Or.inl (by decide)), hu10],
                by rw [hagN 21 (by decide), hr21_4, RTerm.eval, RTerm.eval, RTerm.eval, hu3_21]; omega,
                fun r hr => by
                  have h9 : r ≠ 9 := uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl | rfl <;> (dsimp; omega))
                  have h21 : r ≠ 21 := uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl | rfl <;> (dsimp; omega))
                  have h14 : r.val ≤ 14 ∨ r = 19 ∨ r = 21 := by
                    rcases hr with h | rfl | rfl | rfl; exact Or.inl (by omega); exact Or.inl (by decide); exact Or.inl (by decide); exact Or.inr (Or.inl rfl)
                  rw [hagN r h9, hagu4 r h21, hagu3 (uReg r) r.isLt, hagu2 (uReg r) r.isLt, hagu1 r h14, huP r hr],
                ?_, fun addr haddr => by
                  rw [huN_mem, memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega), huM addr haddr]⟩
              have hloc_succ : locPref (loc + 1) = locPref loc ++ [(coarseCenterShift budget q px py loc).1, (coarseCenterShift budget q px py loc).2] := by
                dsimp only [locPref]; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
              intro k hk
              simp only [hloc_succ] at hk ⊢
              exact memRead_append_slice
                (fun a ha => by
                  have := hlocLen loc
                  rw [huN_mem, memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega), huW a ha])
                (fun b hb => by rw [huN_mem, hlocLen loc]; exact memRead_pair_write b hb) k hk)
        have hpref_succ : prefOut (vIdx + 1) = prefOut vIdx ++ tileOut vIdx := by
          dsimp only [prefOut]; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        refine ⟨t5, hbt5,
          by rw [ht5_O 7 (Or.inl (by decide)), ht4_O 7 (by decide) (by decide) (by decide) (by decide), hst7],
          by rw [ht5_O 8 (Or.inl (by decide)), ht4_O 8 (by decide) (by decide) (by decide) (by decide), hst8],
          (hext1.seq (hext2.seq (hext3.seq (hext4.seq hext5)))).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl,
          fun stN hmN hiN hoN hr7N hagN => ?_⟩
        refine ⟨hiN.trans (hit5.trans (hit4.trans (hit3.trans (hit2.trans (hit1.trans hist))))),
          hoN.trans (hot5.trans (hot4.trans (hot3.trans (hot2.trans (hot1.trans host))))),
          hr7N,
          by rw [hagN 8 (by decide), ht5_O 8 (Or.inl (by decide)), ht4_O 8 (by decide) (by decide) (by decide) (by decide), hst8],
          by rw [hagN 21 (by decide), hr21_5, hpref_succ, List.length_append, htileLen]; dsimp only [p1]; omega,
          fun r hr => by
            have hn := hkeep_ne r hr
            have hr' : r.val ≤ 8 ∨ r = 13 ∨ r = 14 ∨ r = 19 := by
              rcases hr with h | rfl; exact Or.inl (by omega); exact Or.inr (Or.inr (Or.inr rfl))
            rw [hagN r hn.1, ht5_O r hr', ht4_O r hn.2.2.2.2.1 hn.2.2.2.2.2.1 hn.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.1, hstP r hr],
          ?_,
          fun addr haddr => by rw [hmN, ht5_M addr (by dsimp only [p1]; omega), hstM addr haddr]⟩
        intro k hk
        simp only [hpref_succ] at hk ⊢
        exact memRead_append_slice
          (fun a ha => by rw [hmN, ht5_M (p0 + a) (by dsimp only [p1]; omega), hstW a ha])
          (fun b hb => by rw [hmN]; exact ht5_W b hb) k hk)
  have hstep_le : nS * (135 * ts + 40 + 4) ≤ nS * (135 * ts + 45) := Nat.mul_le_mul_left nS (by omega)
  refine ⟨sEnd, hbEnd, hiE, hoE, hr21E, hPE, hWE, hME, hxEnd.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

/-! #### Phase B4: Internal Edges Emitter (`rStageBInternalEdges`) -/

private def rStageBPathLoop : RAMProg 32 :=
  rFor 9 10 (.reg 14) (rSeq [
    rStore (.reg 21) (.add (.reg 15) (.reg 9)),
    rStore (.add (.reg 21) (.const 1)) (.add (.add (.reg 15) (.reg 9)) (.const 1)),
    rStore (.add (.reg 21) (.const 2)) (.const 0),
    rAssign 21 (.add (.reg 21) (.const 3))
  ])

private lemma rStageBPathLoop_execV {startIdx len p1 V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M)
    (hM : p1 + 3 * len < M) (hV : p1 + 3 * len + startIdx + len + 10 ≤ V)
    (hr14 : s.regs (uReg 14) = len) (hr15 : s.regs (uReg 15) = startIdx) (hr21 : s.regs (uReg 21) = p1) :
    let out := (List.range len).flatMap fun i => [startIdx + i, startIdx + i + 1, 0]
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 21) = p1 + 3 * len ∧
      (∀ r : UReg, r ≠ 9 → r ≠ 10 → r ≠ 21 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      (∀ a (ha : a < out.length), memRead s'.mem (p1 + a) = out[a]'ha) ∧
      (∀ addr < p1, memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV rStageBPathLoop s s' (30 * len + 10) V M := by
  intro out
  let pref : ℕ → List ℕ := fun k => (List.range k).flatMap fun i => [startIdx + i, startIdx + i + 1, 0]
  have hlenP : ∀ k, (pref k).length = 3 * k := fun k => by dsimp only [pref]; rw [flatMap_triple_len, List.length_range]
  obtain ⟨sEnd, hbEnd, ⟨hiE, hoE, _, _, hr21E, hPE, hWE, hME⟩, hxEnd⟩ :=
    rFor_execV (i := 9) (limReg := 10) (lim := .reg 14) (N := len) (K := 25) (by decide) hs (by omega)
      (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hs.1 _) (by rw [RTerm.eval, hr14])
      (inv := fun k u =>
        u.inp = s.inp ∧ u.out = s.out ∧ u.regs (uReg 9) = k ∧ u.regs (uReg 10) = len ∧
        u.regs (uReg 21) = p1 + 3 * k ∧
        (∀ r : UReg, r ≠ 9 → r ≠ 10 → r ≠ 21 → u.regs (uReg r) = s.regs (uReg r)) ∧
        (∀ a (ha : a < (pref k).length), memRead u.mem (p1 + a) = (pref k)[a]'ha) ∧
        (∀ addr < p1, memRead u.mem addr = memRead s.mem addr))
      (fun u0 _ hmu0 hiu0 hou0 h10 h9 hrest0 =>
        ⟨hiu0, hou0, h9, h10, by rw [hrest0 21 (by decide) (by decide), hr21]; omega,
         fun r h9' h10' _ => hrest0 r h9' h10', fun _ ha => by simp [pref] at ha, fun addr _ => by rw [hmu0]⟩)
      (fun i u hi hbu ⟨hiu, hou, hu9, hu10, hu21, huP, huW, huM⟩ => by
        refine ⟨hu9, hu10, ?_⟩
        have hu15 : u.regs (uReg 15) = startIdx := by rw [huP 15 (by decide) (by decide) (by decide), hr15]
        obtain ⟨u1, hbu1, hmu1, hiu1, hou1, hagu1, hexu1⟩ :=
          rStore_execV (addr := .reg 21) (val := .add (.reg 15) (.reg 9)) hbu (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp [RTerm.maxVal]; exact hbu.1 _)
            (by simp only [RTerm.maxVal, RTerm.eval, hu15, hu9, max_le_iff]; and_intros <;> omega)
            (by rw [RTerm.eval, hu21]; omega)
        have hu1_21 : u1.regs (uReg 21) = p1 + 3 * i := by rw [hagu1 (uReg 21) (by decide), hu21]
        have hu1_15 : u1.regs (uReg 15) = startIdx := by rw [hagu1 (uReg 15) (by decide), hu15]
        have hu1_9 : u1.regs (uReg 9) = i := by rw [hagu1 (uReg 9) (by decide), hu9]
        obtain ⟨u2, hbu2, hmu2, hiu2, hou2, hagu2, hexu2⟩ :=
          rStore_execV (addr := .add (.reg 21) (.const 1)) (val := .add (.add (.reg 15) (.reg 9)) (.const 1)) hbu1
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu1_21, max_le_iff]; and_intros <;> omega)
            (by simp only [RTerm.maxVal, RTerm.eval, hu1_15, hu1_9, max_le_iff]; and_intros <;> omega)
            (by simp only [RTerm.eval, hu1_21]; omega)
        have hu2_21 : u2.regs (uReg 21) = p1 + 3 * i := by rw [hagu2 (uReg 21) (by decide), hu1_21]
        obtain ⟨u3, hbu3, hmu3, hiu3, hou3, hagu3, hexu3⟩ :=
          rStore_execV (addr := .add (.reg 21) (.const 2)) (val := .const 0) hbu2
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu2_21, max_le_iff]; and_intros <;> omega)
            (by simp [RTerm.maxVal]) (by simp only [RTerm.eval, hu2_21]; omega)
        have hu3_21 : u3.regs (uReg 21) = p1 + 3 * i := by rw [hagu3 (uReg 21) (by decide), hu2_21]
        obtain ⟨u4, hbu4, hmu4, hiu4, hou4, hr21_u4, hagu4, hexu4⟩ :=
          rAssign_execV (dst := 21) (e := .add (.reg 21) (.const 3)) hbu3 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu3_21, max_le_iff]; and_intros <;> omega)
        have hu4_mem : u4.mem = memWrite (memWrite (memWrite u.mem (p1 + 3 * i) (startIdx + i))
            (p1 + 3 * i + 1) (startIdx + i + 1)) (p1 + 3 * i + 2) 0 := by
          rw [hmu4, hmu3, hmu2, hmu1]; simp only [RTerm.eval, hu2_21, hu1_21, hu21, hu15, hu9, hu1_15, hu1_9]
        refine ⟨u4, hbu4,
          by rw [hagu4 9 (by decide), hagu3 (uReg 9) (by decide), hagu2 (uReg 9) (by decide), hu1_9],
          by rw [hagu4 10 (by decide), hagu3 (uReg 10) (by decide), hagu2 (uReg 10) (by decide), hagu1 (uReg 10) (by decide), hu10],
          (hexu1.seq (hexu2.seq (hexu3.seq hexu4))).mono (by simp [RTerm.steps]) le_rfl le_rfl,
          fun uN hmN hiN hoN hr9N hagN => ?_⟩
        have huN_mem : uN.mem = memWrite (memWrite (memWrite u.mem (p1 + 3 * i) (startIdx + i))
            (p1 + 3 * i + 1) (startIdx + i + 1)) (p1 + 3 * i + 2) 0 := hmN.trans hu4_mem
        refine ⟨hiN.trans (hiu4.trans (hiu3.trans (hiu2.trans (hiu1.trans hiu)))),
          hoN.trans (hou4.trans (hou3.trans (hou2.trans (hou1.trans hou)))),
          hr9N,
          by rw [hagN 10 (by decide), hagu4 10 (by decide), hagu3 (uReg 10) (by decide), hagu2 (uReg 10) (by decide), hagu1 (uReg 10) (by decide), hu10],
          by rw [hagN 21 (by decide), hr21_u4, RTerm.eval, RTerm.eval, RTerm.eval, hu3_21]; omega,
          fun r h9' h10' h21' => by
            rw [hagN r h9', hagu4 r h21', hagu3 (uReg r) r.isLt, hagu2 (uReg r) r.isLt, hagu1 (uReg r) r.isLt, huP r h9' h10' h21'],
          ?_, fun addr haddr => by
            rw [huN_mem, memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega),
              memRead_memWrite_ne _ _ _ _ (by omega), huM addr haddr]⟩
        have hsucc : pref (i + 1) = pref i ++ [startIdx + i, startIdx + i + 1, 0] := by
          dsimp only [pref]; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        intro a ha; simp only [hsucc] at ha ⊢
        exact memRead_append_slice
          (fun c hc => by
            have := hlenP i
            rw [huN_mem, memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega),
              memRead_memWrite_ne _ _ _ _ (by omega), huW c hc])
          (fun b hb => by rw [huN_mem, hlenP i]; exact memRead_triple_write b hb) a ha)
  exact ⟨sEnd, hbEnd, hiE, hoE, hr21E, hPE, hWE, hME, hxEnd.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

private def rStageBInternalEdges : RAMProg 32 :=
  rFor 7 8 (.reg 3) (rSeq [
    rAssign 11 (.mul (.reg 7) (.reg 6)),
    rAssign 12 (.sub (.mul (.const 6) (.reg 5)) (.const 5)),
    rAssign 15 (.reg 11),
    rAssign 14 (.sub (.reg 12) (.const 1)),
    rStageBPathLoop,
    rAssign 15 (.add (.reg 11) (.reg 12)),
    rAssign 14 (.sub (.mul (.const 6) (.reg 5)) (.const 7)),
    rStageBPathLoop,
    rStore (.reg 21) (.add (.reg 11) (.reg 12)),
    rStore (.add (.reg 21) (.const 1)) (.reg 11),
    rStore (.add (.reg 21) (.const 2)) (.const 1),
    rAssign 21 (.add (.reg 21) (.const 3))
  ])

private lemma rStageBInternalEdges_execV {nS q p0 V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (hq12 : 12 ≤ q)
    (hM : p0 + 3 * (nS * (12 * q - 12)) < M)
    (hV : p0 + 3 * (nS * (12 * q - 12)) + nS * (12 * q - 11) + 12 * q + 20 ≤ V)
    (hr3 : s.regs (uReg 3) = nS) (hr5 : s.regs (uReg 5) = q)
    (hr6 : s.regs (uReg 6) = 12 * q - 11) (hr21 : s.regs (uReg 21) = p0) :
    let out := stageBInternalEdges q nS
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 21) = p0 + out.length ∧
      (∀ r : UReg, r.val ≤ 6 ∨ r = 19 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      (∀ k (hk : k < out.length), memRead s'.mem (p0 + k) = out[k]'hk) ∧
      (∀ addr < p0, memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV rStageBInternalEdges s s' (nS * (35 * (12 * q - 12) + 80) + 10) V M := by
  intro out
  set ts := 12 * q - 11
  set oLen := 6 * q - 5
  set iLen := 6 * q - 6
  have hnS_le : nS ≤ nS * ts := by
    have : nS * 1 ≤ nS * ts := Nat.mul_le_mul_left nS (by omega); omega
  let tileE : ℕ → List ℕ := fun vIdx =>
    let base := vIdx * ts
    ((List.range (oLen - 1)).flatMap fun i => [base + i, base + i + 1, 0]) ++
    ((List.range (iLen - 1)).flatMap fun j => [base + oLen + j, base + oLen + j + 1, 0]) ++
    [base + oLen, base, 1]
  let prefE : ℕ → List ℕ := fun vCnt => (List.range vCnt).flatMap tileE
  have htileLen : ∀ vIdx, (tileE vIdx).length = 3 * (12 * q - 12) := fun vIdx => by
    dsimp only [tileE]
    rw [List.length_append, List.length_append, flatMap_triple_len, flatMap_triple_len, List.length_range, List.length_range]
    simp only [List.length_cons, List.length_nil, oLen, iLen]; omega
  have hprefLen : ∀ vCnt, (prefE vCnt).length = 3 * (vCnt * (12 * q - 12)) := fun vCnt => by
    induction vCnt with
    | zero => simp [prefE]
    | succ k ih =>
      dsimp only [prefE] at ih ⊢
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, htileLen]; ring
  have hkeep_ne : ∀ r : UReg, r.val ≤ 6 ∨ r = 19 →
      r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 21 := fun r hr => by
    rcases hr with h | rfl
    · exact ⟨uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
        uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
        uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega)⟩
    · decide
  obtain ⟨sEnd, hbEnd, ⟨hiE, hoE, _, _, hr21E, hPE, hWE, hME⟩, hxEnd⟩ :=
    rFor_execV (i := 7) (limReg := 8) (lim := .reg 3) (N := nS) (K := 35 * (12 * q - 12) + 75) (by decide) hs (by omega)
      (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hs.1 _) (by rw [RTerm.eval, hr3])
      (inv := fun vCnt st =>
        st.inp = s.inp ∧ st.out = s.out ∧ st.regs (uReg 7) = vCnt ∧ st.regs (uReg 8) = nS ∧
        st.regs (uReg 21) = p0 + (prefE vCnt).length ∧
        (∀ r : UReg, r.val ≤ 6 ∨ r = 19 → st.regs (uReg r) = s.regs (uReg r)) ∧
        (∀ k (hk : k < (prefE vCnt).length), memRead st.mem (p0 + k) = (prefE vCnt)[k]'hk) ∧
        (∀ addr < p0, memRead st.mem addr = memRead s.mem addr))
      (fun s0 _ hm0 hi0 ho0 h8 h7 hrest0 =>
        ⟨hi0, ho0, h7, h8, by rw [hrest0 21 (by decide) (by decide), hr21]; simp [prefE],
         fun r hr => hrest0 r (hkeep_ne r hr).1 (hkeep_ne r hr).2.1,
         fun _ hk => by simp [prefE] at hk, fun addr _ => by rw [hm0]⟩)
      (fun vIdx st hv hst ⟨hist, host, hst7, hst8, hst21, hstP, hstW, hstM⟩ => by
        refine ⟨hst7, hst8, ?_⟩
        set base := vIdx * ts
        have hbase_bd : base + ts ≤ nS * ts := by
          have : (vIdx + 1) * ts ≤ nS * ts := Nat.mul_le_mul_right ts (by omega); rw [Nat.add_mul, one_mul] at this; exact this
        have hp_bd : p0 + (prefE vIdx).length + 3 * (12 * q - 12) ≤ p0 + 3 * (nS * (12 * q - 12)) := by
          have : (vIdx + 1) * (12 * q - 12) ≤ nS * (12 * q - 12) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; rw [hprefLen vIdx]; omega
        have hst5 : st.regs (uReg 5) = q := by rw [hstP 5 (Or.inl (by decide)), hr5]
        have hst6 : st.regs (uReg 6) = ts := by rw [hstP 6 (Or.inl (by decide)), hr6]
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hr11_1, hagt1, hext1⟩ :=
          rAssign_execV (dst := 11) (e := .mul (.reg 7) (.reg 6)) hst (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst7, hst6, max_le_iff]; and_intros <;> omega)
        have hr11_1' : t1.regs (uReg 11) = base := by rw [hr11_1]; simp [RTerm.eval, hst7, hst6, base]
        have ht1_5 : t1.regs (uReg 5) = q := by rw [hagt1 5 (by decide), hst5]
        obtain ⟨t2, hbt2, hmt2, hit2, hot2, hr12_2, hagt2, hext2⟩ :=
          rAssign_execV (dst := 12) (e := .sub (.mul (.const 6) (.reg 5)) (.const 5)) hbt1 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht1_5, max_le_iff]; and_intros <;> omega)
        have hr12_2' : t2.regs (uReg 12) = oLen := by rw [hr12_2]; simp [RTerm.eval, ht1_5, oLen]
        obtain ⟨t3, hbt3, hmt3, hit3, hot3, hr15_3, hagt3, hext3⟩ :=
          rAssign_execV (dst := 15) (e := .reg 11) hbt2 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hbt2.1 _)
        have hr15_3' : t3.regs (uReg 15) = base := by rw [hr15_3, RTerm.eval, hagt2 11 (by decide), hr11_1']
        have ht3_12 : t3.regs (uReg 12) = oLen := by rw [hagt3 12 (by decide), hr12_2']
        obtain ⟨t4, hbt4, hmt4, hit4, hot4, hr14_4, hagt4, hext4⟩ :=
          rAssign_execV (dst := 14) (e := .sub (.reg 12) (.const 1)) hbt3 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht3_12, max_le_iff]; and_intros <;> omega)
        have hr14_4' : t4.regs (uReg 14) = oLen - 1 := by rw [hr14_4]; simp [RTerm.eval, ht3_12]
        have ht4_O : ∀ r : UReg, r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → t4.regs (uReg r) = st.regs (uReg r) :=
          fun r h11 h12 h14 h15 => by rw [hagt4 r h14, hagt3 r h15, hagt2 r h12, hagt1 r h11]
        have ht4_mem : t4.mem = st.mem := by rw [hmt4, hmt3, hmt2, hmt1]
        set p1 := p0 + (prefE vIdx).length
        obtain ⟨t5, hbt5, hit5, hot5, hr21_5, ht5_O, ht5_W, ht5_M, hext5⟩ :=
          rStageBPathLoop_execV (startIdx := base) (len := oLen - 1) (p1 := p1) hbt4 (by omega) (by omega)
            hr14_4' (by rw [hagt4 15 (by decide), hr15_3'])
            (by rw [ht4_O 21 (by decide) (by decide) (by decide) (by decide), hst21])
        have ht5_11 : t5.regs (uReg 11) = base := by
          rw [ht5_O 11 (by decide) (by decide) (by decide), hagt4 11 (by decide), hagt3 11 (by decide), hagt2 11 (by decide), hr11_1']
        have ht5_12 : t5.regs (uReg 12) = oLen := by
          rw [ht5_O 12 (by decide) (by decide) (by decide), hagt4 12 (by decide), ht3_12]
        obtain ⟨t6, hbt6, hmt6, hit6, hot6, hr15_6, hagt6, hext6⟩ :=
          rAssign_execV (dst := 15) (e := .add (.reg 11) (.reg 12)) hbt5 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht5_11, ht5_12, max_le_iff]; and_intros <;> omega)
        have hr15_6' : t6.regs (uReg 15) = base + oLen := by rw [hr15_6]; simp [RTerm.eval, ht5_11, ht5_12]
        have ht6_5 : t6.regs (uReg 5) = q := by
          rw [hagt6 5 (by decide), ht5_O 5 (by decide) (by decide) (by decide), ht4_O 5 (by decide) (by decide) (by decide) (by decide), hst5]
        obtain ⟨t7, hbt7, hmt7, hit7, hot7, hr14_7, hagt7, hext7⟩ :=
          rAssign_execV (dst := 14) (e := .sub (.mul (.const 6) (.reg 5)) (.const 7)) hbt6 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht6_5, max_le_iff]; and_intros <;> omega)
        have hr14_7' : t7.regs (uReg 14) = iLen - 1 := by rw [hr14_7]; simp only [RTerm.eval, ht6_5, iLen]; omega
        set p2 := p1 + 3 * (oLen - 1)
        obtain ⟨t8, hbt8, hit8, hot8, hr21_8, ht8_O, ht8_W, ht8_M, hext8⟩ :=
          rStageBPathLoop_execV (startIdx := base + oLen) (len := iLen - 1) (p1 := p2) hbt7
            (by dsimp only [p2]; omega) (by dsimp only [p2]; omega)
            hr14_7' (by rw [hagt7 15 (by decide), hr15_6'])
            (by rw [hagt7 21 (by decide), hagt6 21 (by decide), hr21_5])
        have ht8_11 : t8.regs (uReg 11) = base := by
          rw [ht8_O 11 (by decide) (by decide) (by decide), hagt7 11 (by decide), hagt6 11 (by decide), ht5_11]
        have ht8_12 : t8.regs (uReg 12) = oLen := by
          rw [ht8_O 12 (by decide) (by decide) (by decide), hagt7 12 (by decide), hagt6 12 (by decide), ht5_12]
        set p3 := p2 + 3 * (iLen - 1)
        obtain ⟨l1, hbl1, hml1, hil1, hol1, hagl1, hexl1⟩ :=
          rStore_execV (addr := .reg 21) (val := .add (.reg 11) (.reg 12)) hbt8 (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp [RTerm.maxVal]; exact hbt8.1 _)
            (by simp only [RTerm.maxVal, RTerm.eval, ht8_11, ht8_12, max_le_iff]; and_intros <;> omega)
            (by rw [RTerm.eval, hr21_8]; dsimp only [p3, p2, p1]; omega)
        have hl1_21 : l1.regs (uReg 21) = p3 := by rw [hagl1 (uReg 21) (by decide), hr21_8]
        have hl1_11 : l1.regs (uReg 11) = base := by rw [hagl1 (uReg 11) (by decide), ht8_11]
        obtain ⟨l2, hbl2, hml2, hil2, hol2, hagl2, hexl2⟩ :=
          rStore_execV (addr := .add (.reg 21) (.const 1)) (val := .reg 11) hbl1 (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hl1_21, max_le_iff]; and_intros <;> omega)
            (by simp [RTerm.maxVal]; exact hbl1.1 _) (by simp only [RTerm.eval, hl1_21]; dsimp only [p3, p2]; omega)
        have hl2_21 : l2.regs (uReg 21) = p3 := by rw [hagl2 (uReg 21) (by decide), hl1_21]
        obtain ⟨l3, hbl3, hml3, hil3, hol3, hagl3, hexl3⟩ :=
          rStore_execV (addr := .add (.reg 21) (.const 2)) (val := .const 1) hbl2 (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hl2_21, max_le_iff]; and_intros <;> omega)
            (by simp [RTerm.maxVal]; omega) (by simp only [RTerm.eval, hl2_21]; dsimp only [p3, p2]; omega)
        have hl3_21 : l3.regs (uReg 21) = p3 := by rw [hagl3 (uReg 21) (by decide), hl2_21]
        obtain ⟨l4, hbl4, hml4, hil4, hol4, hrl4_21, hagl4, hexl4⟩ :=
          rAssign_execV (dst := 21) (e := .add (.reg 21) (.const 3)) hbl3 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hl3_21, max_le_iff]; and_intros <;> omega)
        have hl4_mem : l4.mem = memWrite (memWrite (memWrite t8.mem p3 (base + oLen)) (p3 + 1) base) (p3 + 2) 1 := by
          rw [hml4, hml3, hml2, hml1]; simp only [RTerm.eval, hl2_21, hl1_21, hr21_8, ht8_11, ht8_12, hl1_11, p3]
        have hpref_succ : prefE (vIdx + 1) = prefE vIdx ++ tileE vIdx := by
          dsimp only [prefE]; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have hl4_O : ∀ r : UReg, r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → r ≠ 21 →
            l4.regs (uReg r) = st.regs (uReg r) := fun r h9 h10 h11 h12 h14 h15 h21 => by
          rw [hagl4 r h21, hagl3 (uReg r) r.isLt, hagl2 (uReg r) r.isLt, hagl1 (uReg r) r.isLt,
            ht8_O r h9 h10 h21, hagt7 r h14, hagt6 r h15, ht5_O r h9 h10 h21, ht4_O r h11 h12 h14 h15]
        have hext_all := hext1.seq (hext2.seq (hext3.seq (hext4.seq (hext5.seq (hext6.seq (hext7.seq (hext8.seq (hexl1.seq (hexl2.seq (hexl3.seq hexl4))))))))))
        refine ⟨l4, hbl4,
          by rw [hl4_O 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hst7],
          by rw [hl4_O 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hst8],
          hext_all.mono (by simp [RTerm.steps]; dsimp only [oLen, iLen]; omega) le_rfl le_rfl,
          fun stN hmN hiN hoN hr7N hagN => ?_⟩
        have hstN_mem : stN.mem = memWrite (memWrite (memWrite t8.mem p3 (base + oLen)) (p3 + 1) base) (p3 + 2) 1 := hmN.trans hl4_mem
        refine ⟨hiN.trans (hil4.trans (hil3.trans (hil2.trans (hil1.trans (hit8.trans (hit7.trans (hit6.trans (hit5.trans (hit4.trans (hit3.trans (hit2.trans (hit1.trans hist)))))))))))),
          hoN.trans (hol4.trans (hol3.trans (hol2.trans (hol1.trans (hot8.trans (hot7.trans (hot6.trans (hot5.trans (hot4.trans (hot3.trans (hot2.trans (hot1.trans host)))))))))))),
          hr7N,
          by rw [hagN 8 (by decide), hl4_O 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hst8],
          by rw [hagN 21 (by decide), hrl4_21, RTerm.eval, RTerm.eval, RTerm.eval, hl3_21, hpref_succ, List.length_append, htileLen]
             dsimp only [p3, p2, p1, oLen, iLen]; omega,
          fun r hr => by
            have hn := hkeep_ne r hr
            rw [hagN r hn.1, hl4_O r hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2.1 hn.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.2, hstP r hr],
          ?_, fun addr haddr => by
            rw [hstN_mem, memRead_memWrite_ne _ _ _ _ (by dsimp only [p3, p2, p1]; omega),
              memRead_memWrite_ne _ _ _ _ (by dsimp only [p3, p2, p1]; omega),
              memRead_memWrite_ne _ _ _ _ (by dsimp only [p3, p2, p1]; omega),
              ht8_M addr (by dsimp only [p2, p1]; omega), hmt7, hmt6, ht5_M addr (by dsimp only [p1]; omega), ht4_mem, hstM addr haddr]⟩
        have houtPLen : ((List.range (oLen - 1)).flatMap fun i => [base + i, base + i + 1, 0]).length = 3 * (oLen - 1) := by
          rw [flatMap_triple_len, List.length_range]
        have hinPLen : ((List.range (iLen - 1)).flatMap fun j => [base + oLen + j, base + oLen + j + 1, 0]).length = 3 * (iLen - 1) := by
          rw [flatMap_triple_len, List.length_range]
        intro k hk
        simp only [hpref_succ] at hk ⊢
        exact memRead_append_slice
          (fun a ha => by
            rw [hstN_mem, memRead_memWrite_ne _ _ _ _ (by dsimp only [p3, p2, p1]; omega),
              memRead_memWrite_ne _ _ _ _ (by dsimp only [p3, p2, p1]; omega),
              memRead_memWrite_ne _ _ _ _ (by dsimp only [p3, p2, p1]; omega),
              ht8_M (p0 + a) (by dsimp only [p2, p1]; omega), hmt7, hmt6, ht5_M (p0 + a) (by dsimp only [p1]; omega), ht4_mem, hstW a ha])
          (fun b hb => by
            exact memRead_append_slice
              (fun c hc => memRead_append_slice
                (fun d hd => by
                  rw [hstN_mem, memRead_memWrite_ne _ _ _ _ (by dsimp only [p3, p2, p1]; rw [houtPLen] at hd; omega),
                    memRead_memWrite_ne _ _ _ _ (by dsimp only [p3, p2, p1]; rw [houtPLen] at hd; omega),
                    memRead_memWrite_ne _ _ _ _ (by dsimp only [p3, p2, p1]; rw [houtPLen] at hd; omega),
                    ht8_M _ (by dsimp only [p2, p1]; rw [houtPLen] at hd; omega), hmt7, hmt6]
                  exact ht5_W d hd)
                (fun e he => by
                  rw [houtPLen]
                  have heq : p0 + (prefE vIdx).length + 3 * (oLen - 1) + e = p2 + e := rfl
                  rw [heq, hstN_mem, memRead_memWrite_ne _ _ _ _ (by dsimp only [p3]; rw [hinPLen] at he; omega),
                    memRead_memWrite_ne _ _ _ _ (by dsimp only [p3]; rw [hinPLen] at he; omega),
                    memRead_memWrite_ne _ _ _ _ (by dsimp only [p3]; rw [hinPLen] at he; omega)]
                  exact ht8_W e he) c hc)
              (fun f hf => by
                rw [List.length_append, houtPLen, hinPLen]
                have heq : p0 + (prefE vIdx).length + (3 * (oLen - 1) + 3 * (iLen - 1)) + f = p3 + f := by dsimp only [p3, p2, p1]; omega
                rw [heq, hstN_mem]; exact memRead_triple_write f hf) b hb) k hk)
  have hstep_le : nS * (35 * (12 * q - 12) + 75 + 4) ≤ nS * (35 * (12 * q - 12) + 80) := Nat.mul_le_mul_left nS (by omega)
  refine ⟨sEnd, hbEnd, hiE, hoE, hr21E, hPE, hWE, hME, hxEnd.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

/-! #### Phase B5: Contact Edges Emitter (`rStageBContactEdges`) -/

private def rStageBContactInnerLoop : RAMProg 32 :=
  rFor 9 10 (.reg 14) (rSeq [
    rAssign 17 (.add (.const 6) (.reg 9)),
    rAssign 18 (.sub (.add (.mul (.reg 20) (.reg 5)) (.reg 17)) (.const 5)),
    rAssign 23 (.sub (.add (.mul (.reg 22) (.reg 5)) (.sub (.reg 5) (.reg 17))) (.const 5)),
    rStore (.reg 21) (.add (.reg 15) (.reg 18)),
    rStore (.add (.reg 21) (.const 1)) (.add (.reg 16) (.reg 23)),
    rStore (.add (.reg 21) (.const 2)) (.const 2),
    rAssign 21 (.add (.reg 21) (.const 3))
  ])

private lemma rStageBContactInnerLoop_execV {q kV baseU baseV dV dOppV p1 V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (hq12 : 12 ≤ q) (hkV : kV ≤ q - 12) (hdV : dV < 6) (hdOppV : dOppV < 6)
    (hM : p1 + 3 * kV < M)
    (hV : p1 + 3 * kV + 12 * q + 20 ≤ V)
    (hVU : baseU + 6 * q ≤ V) (hVV : baseV + 6 * q ≤ V)
    (hr5 : s.regs (uReg 5) = q) (hr14 : s.regs (uReg 14) = kV)
    (hr15 : s.regs (uReg 15) = baseU) (hr16 : s.regs (uReg 16) = baseV)
    (hr20 : s.regs (uReg 20) = dV) (hr21 : s.regs (uReg 21) = p1) (hr22 : s.regs (uReg 22) = dOppV) :
    let out := (List.range kV).flatMap fun idx =>
      [baseU + (dV * q + (6 + idx) - 5), baseV + (dOppV * q + (q - (6 + idx)) - 5), 2]
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 21) = p1 + 3 * kV ∧
      (∀ r : UReg, r.val ≤ 8 ∨ r = 15 ∨ r = 16 ∨ r = 19 ∨ r = 20 ∨ r = 22 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      (∀ a (ha : a < out.length), memRead s'.mem (p1 + a) = out[a]'ha) ∧
      (∀ addr < p1, memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV rStageBContactInnerLoop s s' (50 * kV + 10) V M := by
  intro out
  let cPref : ℕ → List ℕ := fun cnt =>
    (List.range cnt).flatMap fun idx =>
      [baseU + (dV * q + (6 + idx) - 5), baseV + (dOppV * q + (q - (6 + idx)) - 5), 2]
  have hcPrefLen : ∀ cnt, (cPref cnt).length = 3 * cnt := fun cnt => by dsimp only [cPref]; rw [flatMap_triple_len, List.length_range]
  have hdq : dV * q ≤ 5 * q := Nat.mul_le_mul_right q (by omega)
  have hdOq : dOppV * q ≤ 5 * q := Nat.mul_le_mul_right q (by omega)
  obtain ⟨sEnd, hbEnd, ⟨hiE, hoE, _, _, hr21E, hPE, hWE, hME⟩, hxEnd⟩ :=
    rFor_execV (i := 9) (limReg := 10) (lim := .reg 14) (N := kV) (K := 45) (by decide) hs (by omega)
      (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hs.1 _) (by rw [RTerm.eval, hr14])
      (inv := fun cnt u =>
        u.inp = s.inp ∧ u.out = s.out ∧ u.regs (uReg 9) = cnt ∧ u.regs (uReg 10) = kV ∧
        u.regs (uReg 21) = p1 + 3 * cnt ∧
        (∀ r : UReg, r.val ≤ 8 ∨ r = 15 ∨ r = 16 ∨ r = 19 ∨ r = 20 ∨ r = 22 → u.regs (uReg r) = s.regs (uReg r)) ∧
        (∀ a (ha : a < (cPref cnt).length), memRead u.mem (p1 + a) = (cPref cnt)[a]'ha) ∧
        (∀ addr < p1, memRead u.mem addr = memRead s.mem addr))
      (fun u0 _ hmu0 hiu0 hou0 h10 h9 hrest0 =>
        ⟨hiu0, hou0, h9, h10, by rw [hrest0 21 (by decide) (by decide), hr21]; omega,
         fun r hr => hrest0 r (uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl | rfl | rfl | rfl <;> (dsimp; omega)))
           (uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl | rfl | rfl | rfl <;> (dsimp; omega))),
         fun _ ha => by simp [cPref] at ha, fun addr _ => by rw [hmu0]⟩)
      (fun idx u hidx hbu ⟨hiu, hou, hu9, hu10, hu21, huP, huW, huM⟩ => by
        refine ⟨hu9, hu10, ?_⟩
        have hu5 : u.regs (uReg 5) = q := by rw [huP 5 (Or.inl (by decide)), hr5]
        have hu15 : u.regs (uReg 15) = baseU := by rw [huP 15 (Or.inr (Or.inl rfl)), hr15]
        have hu16 : u.regs (uReg 16) = baseV := by rw [huP 16 (Or.inr (Or.inr (Or.inl rfl))), hr16]
        have hu20 : u.regs (uReg 20) = dV := by rw [huP 20 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hr20]
        have hu22 : u.regs (uReg 22) = dOppV := by rw [huP 22 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), hr22]
        obtain ⟨u1, hbu1, hmu1, hiu1, hou1, hr17_1, hagu1, hexu1⟩ :=
          rAssign_execV (dst := 17) (e := .add (.const 6) (.reg 9)) hbu (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu9, max_le_iff]; and_intros <;> omega)
        have hr17_1' : u1.regs (uReg 17) = 6 + idx := by rw [hr17_1]; simp [RTerm.eval, hu9]
        have hu1_5 : u1.regs (uReg 5) = q := by rw [hagu1 5 (by decide), hu5]
        have hu1_20 : u1.regs (uReg 20) = dV := by rw [hagu1 20 (by decide), hu20]
        obtain ⟨u2, hbu2, hmu2, hiu2, hou2, hr18_2, hagu2, hexu2⟩ :=
          rAssign_execV (dst := 18) (e := .sub (.add (.mul (.reg 20) (.reg 5)) (.reg 17)) (.const 5)) hbu1 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu1_20, hu1_5, hr17_1', max_le_iff]; and_intros <;> omega)
        have hr18_2' : u2.regs (uReg 18) = dV * q + (6 + idx) - 5 := by rw [hr18_2]; simp [RTerm.eval, hu1_20, hu1_5, hr17_1']
        have hu2_22 : u2.regs (uReg 22) = dOppV := by rw [hagu2 22 (by decide), hagu1 22 (by decide), hu22]
        have hu2_5 : u2.regs (uReg 5) = q := by rw [hagu2 5 (by decide), hu1_5]
        have hu2_17 : u2.regs (uReg 17) = 6 + idx := by rw [hagu2 17 (by decide), hr17_1']
        obtain ⟨u3, hbu3, hmu3, hiu3, hou3, hr23_3, hagu3, hexu3⟩ :=
          rAssign_execV (dst := 23) (e := .sub (.add (.mul (.reg 22) (.reg 5)) (.sub (.reg 5) (.reg 17))) (.const 5)) hbu2
            (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu2_22, hu2_5, hu2_17, max_le_iff]; and_intros <;> omega)
        have hr23_3' : u3.regs (uReg 23) = dOppV * q + (q - (6 + idx)) - 5 := by rw [hr23_3]; simp [RTerm.eval, hu2_22, hu2_5, hu2_17]
        have hu3_O : ∀ r : UReg, r ≠ 17 → r ≠ 18 → r ≠ 23 → u3.regs (uReg r) = u.regs (uReg r) :=
          fun r h17 h18 h23 => by rw [hagu3 r h23, hagu2 r h18, hagu1 r h17]
        have hu3_15 : u3.regs (uReg 15) = baseU := by rw [hu3_O 15 (by decide) (by decide) (by decide), hu15]
        have hu3_16 : u3.regs (uReg 16) = baseV := by rw [hu3_O 16 (by decide) (by decide) (by decide), hu16]
        have hu3_18 : u3.regs (uReg 18) = dV * q + (6 + idx) - 5 := by rw [hagu3 18 (by decide), hr18_2']
        have hu3_21 : u3.regs (uReg 21) = p1 + 3 * idx := by rw [hu3_O 21 (by decide) (by decide) (by decide), hu21]
        obtain ⟨u4, hbu4, hmu4, hiu4, hou4, hagu4, hexu4⟩ :=
          rStore_execV (addr := .reg 21) (val := .add (.reg 15) (.reg 18)) hbu3 (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp [RTerm.maxVal]; exact hbu3.1 _)
            (by simp only [RTerm.maxVal, RTerm.eval, hu3_15, hu3_18, max_le_iff]; and_intros <;> omega)
            (by rw [RTerm.eval, hu3_21]; omega)
        have hu4_21 : u4.regs (uReg 21) = p1 + 3 * idx := by rw [hagu4 (uReg 21) (by decide), hu3_21]
        have hu4_16 : u4.regs (uReg 16) = baseV := by rw [hagu4 (uReg 16) (by decide), hu3_16]
        have hu4_23 : u4.regs (uReg 23) = dOppV * q + (q - (6 + idx)) - 5 := by rw [hagu4 (uReg 23) (by decide), hr23_3']
        obtain ⟨u5, hbu5, hmu5, hiu5, hou5, hagu5, hexu5⟩ :=
          rStore_execV (addr := .add (.reg 21) (.const 1)) (val := .add (.reg 16) (.reg 23)) hbu4
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu4_21, max_le_iff]; and_intros <;> omega)
            (by simp only [RTerm.maxVal, RTerm.eval, hu4_16, hu4_23, max_le_iff]; and_intros <;> omega)
            (by simp only [RTerm.eval, hu4_21]; omega)
        have hu5_21 : u5.regs (uReg 21) = p1 + 3 * idx := by rw [hagu5 (uReg 21) (by decide), hu4_21]
        obtain ⟨u6, hbu6, hmu6, hiu6, hou6, hagu6, hexu6⟩ :=
          rStore_execV (addr := .add (.reg 21) (.const 2)) (val := .const 2) hbu5
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu5_21, max_le_iff]; and_intros <;> omega)
            (by simp [RTerm.maxVal]; omega) (by simp only [RTerm.eval, hu5_21]; omega)
        have hu6_21 : u6.regs (uReg 21) = p1 + 3 * idx := by rw [hagu6 (uReg 21) (by decide), hu5_21]
        obtain ⟨u7, hbu7, hmu7, hiu7, hou7, hr21_7, hagu7, hexu7⟩ :=
          rAssign_execV (dst := 21) (e := .add (.reg 21) (.const 3)) hbu6 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hu6_21, max_le_iff]; and_intros <;> omega)
        have hu7_mem : u7.mem = memWrite (memWrite (memWrite u.mem (p1 + 3 * idx) (baseU + (dV * q + (6 + idx) - 5)))
            (p1 + 3 * idx + 1) (baseV + (dOppV * q + (q - (6 + idx)) - 5))) (p1 + 3 * idx + 2) 2 := by
          rw [hmu7, hmu6, hmu5, hmu4, hmu3, hmu2, hmu1]
          simp only [RTerm.eval, hu5_21, hu4_21, hu3_21, hu3_15, hu3_18, hu4_16, hu4_23]
        refine ⟨u7, hbu7,
          by rw [hagu7 9 (by decide), hagu6 (uReg 9) (by decide), hagu5 (uReg 9) (by decide), hagu4 (uReg 9) (by decide),
            hu3_O 9 (by decide) (by decide) (by decide), hu9],
          by rw [hagu7 10 (by decide), hagu6 (uReg 10) (by decide), hagu5 (uReg 10) (by decide), hagu4 (uReg 10) (by decide),
            hu3_O 10 (by decide) (by decide) (by decide), hu10],
          (hexu1.seq (hexu2.seq (hexu3.seq (hexu4.seq (hexu5.seq (hexu6.seq hexu7)))))).mono (by simp [RTerm.steps]) le_rfl le_rfl,
          fun uN hmN hiN hoN hr9N hagN => ?_⟩
        have huN_mem : uN.mem = memWrite (memWrite (memWrite u.mem (p1 + 3 * idx) (baseU + (dV * q + (6 + idx) - 5)))
            (p1 + 3 * idx + 1) (baseV + (dOppV * q + (q - (6 + idx)) - 5))) (p1 + 3 * idx + 2) 2 := hmN.trans hu7_mem
        refine ⟨hiN.trans (hiu7.trans (hiu6.trans (hiu5.trans (hiu4.trans (hiu3.trans (hiu2.trans (hiu1.trans hiu))))))),
          hoN.trans (hou7.trans (hou6.trans (hou5.trans (hou4.trans (hou3.trans (hou2.trans (hou1.trans hou))))))),
          hr9N,
          by rw [hagN 10 (by decide), hagu7 10 (by decide), hagu6 (uReg 10) (by decide), hagu5 (uReg 10) (by decide),
            hagu4 (uReg 10) (by decide), hu3_O 10 (by decide) (by decide) (by decide), hu10],
          by rw [hagN 21 (by decide), hr21_7, RTerm.eval, RTerm.eval, RTerm.eval, hu6_21]; omega,
          fun r hr => by
            have hne : r ≠ 9 ∧ r ≠ 17 ∧ r ≠ 18 ∧ r ≠ 21 ∧ r ≠ 23 := by
              rcases hr with h | rfl | rfl | rfl | rfl | rfl
              · exact ⟨uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
                  uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega)⟩
              · decide
              · decide
              · decide
              · decide
              · decide
            rw [hagN r hne.1, hagu7 r hne.2.2.2.1, hagu6 (uReg r) r.isLt, hagu5 (uReg r) r.isLt,
              hagu4 (uReg r) r.isLt, hu3_O r hne.2.1 hne.2.2.1 hne.2.2.2.2, huP r hr],
          ?_, fun addr haddr => by
            rw [huN_mem, memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega),
              memRead_memWrite_ne _ _ _ _ (by omega), huM addr haddr]⟩
        have hsucc : cPref (idx + 1) = cPref idx ++
            [baseU + (dV * q + (6 + idx) - 5), baseV + (dOppV * q + (q - (6 + idx)) - 5), 2] := by
          dsimp only [cPref]; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        intro a ha; simp only [hsucc] at ha ⊢
        exact memRead_append_slice
          (fun c hc => by
            have := hcPrefLen idx
            rw [huN_mem, memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega),
              memRead_memWrite_ne _ _ _ _ (by omega), huW c hc])
          (fun b hb => by rw [huN_mem, hcPrefLen idx]; exact memRead_triple_write b hb) a ha)
  exact ⟨sEnd, hbEnd, hiE, hoE, hr21E, hPE, hWE, hME, hxEnd.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

private def rStageBContactEdges : RAMProg 32 :=
  rFor 7 8 (.reg 4) (rSeq [
    rAssign 11 (.add (.const 11) (.add (.mul (.const 2) (.reg 3)) (.mul (.const 3) (.reg 7)))),
    rAssign 12 (.load (.reg 11)),
    rAssign 13 (.load (.add (.reg 11) (.const 1))),
    rAssign 14 (.load (.add (.reg 11) (.const 2))),
    rAssign 15 (.load (.add (.const 11) (.mul (.const 2) (.reg 12)))),
    rAssign 16 (.load (.add (.const 12) (.mul (.const 2) (.reg 12)))),
    rAssign 17 (.load (.add (.const 11) (.mul (.const 2) (.reg 13)))),
    rAssign 18 (.load (.add (.const 12) (.mul (.const 2) (.reg 13)))),
    rTriDirOf 15 16 17 18 20,
    rAssign 22 (.mod (.add (.reg 20) (.const 3)) (.const 6)),
    rAssign 15 (.mul (.reg 12) (.reg 6)),
    rAssign 16 (.mul (.reg 13) (.reg 6)),
    rStageBContactInnerLoop
  ])

private lemma rStageBContactEdges_execV {nS m q K_tot p0 V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (hq12 : 12 ≤ q) (hdisj : 11 + 2 * nS + 3 * m ≤ p0)
    (hsites : ∀ i < nS, xs.getD (11 + 2 * i) 0 ≤ 2 * nS ∧ xs.getD (11 + 2 * i + 1) 0 ≤ 2 * nS)
    (hedges : ∀ j < m, xs.getD (11 + 2 * nS + 3 * j) 0 < nS ∧
      xs.getD (11 + 2 * nS + 3 * j + 1) 0 < nS ∧
      1 ≤ xs.getD (11 + 2 * nS + 3 * j + 2) 0 ∧ 12 + xs.getD (11 + 2 * nS + 3 * j + 2) 0 ≤ q)
    (hsumK : ((List.range m).map fun j => xs.getD (11 + 2 * nS + 3 * j + 2) 0).sum = K_tot)
    (hM : p0 + 3 * K_tot < M)
    (hV : p0 + 3 * K_tot + nS * (12 * q - 11) + 12 * q + 2 * nS + 30 ≤ V)
    (hr3 : s.regs (uReg 3) = nS) (hr4 : s.regs (uReg 4) = m) (hr5 : s.regs (uReg 5) = q)
    (hr6 : s.regs (uReg 6) = 12 * q - 11) (hr21 : s.regs (uReg 21) = p0)
    (hmem : ∀ j < 11 + 2 * nS + 3 * m, memRead s.mem j = xs.getD j 0) :
    let out := stageBContactEdges q xs nS m
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 21) = p0 + out.length ∧
      (∀ r : UReg, r.val ≤ 6 ∨ r = 19 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      (∀ k (hk : k < out.length), memRead s'.mem (p0 + k) = out[k]'hk) ∧
      (∀ addr < p0, memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV rStageBContactEdges s s' (m * (50 * q + 170) + 10) V M := by
  intro out
  set ts := 12 * q - 11
  let edgeC : ℕ → List ℕ := fun eIdx =>
    let u := xs.getD (11 + 2 * nS + 3 * eIdx) 0
    let v := xs.getD (11 + 2 * nS + 3 * eIdx + 1) 0
    let k := xs.getD (11 + 2 * nS + 3 * eIdx + 2) 0
    let d := triDirOfNat (xs.getD (11 + 2 * u) 0) (xs.getD (11 + 2 * u + 1) 0)
                         (xs.getD (11 + 2 * v) 0) (xs.getD (11 + 2 * v + 1) 0)
    let dOpp := (d + 3) % 6
    (List.range k).flatMap fun idx => [u * ts + (d * q + (6 + idx) - 5), v * ts + (dOpp * q + (q - (6 + idx)) - 5), 2]
  let prefC : ℕ → List ℕ := fun eCnt => (List.range eCnt).flatMap edgeC
  have hedgeCLen : ∀ eIdx, (edgeC eIdx).length = 3 * xs.getD (11 + 2 * nS + 3 * eIdx + 2) 0 := fun eIdx => by
    dsimp only [edgeC]; rw [flatMap_triple_len, List.length_range]
  have hprefCLen : ∀ eCnt, (prefC eCnt).length = 3 * ((List.range eCnt).map fun j => xs.getD (11 + 2 * nS + 3 * j + 2) 0).sum := fun eCnt => by
    induction eCnt with
    | zero => simp [prefC]
    | succ e ih =>
      dsimp only [prefC] at ih ⊢
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, hedgeCLen,
        List.map_append, List.sum_append]
      simp; ring
  have hsum_mono : ∀ a b, a ≤ b →
      ((List.range a).map fun j => xs.getD (11 + 2 * nS + 3 * j + 2) 0).sum ≤
      ((List.range b).map fun j => xs.getD (11 + 2 * nS + 3 * j + 2) 0).sum := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih => rw [List.range_succ, List.map_append, List.sum_append]; omega
  have hkeep_ne : ∀ r : UReg, r.val ≤ 6 ∨ r = 19 →
      r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧
      r ≠ 17 ∧ r ≠ 18 ∧ r ≠ 20 ∧ r ≠ 21 ∧ r ≠ 22 ∧ r ≠ 23 := fun r hr => by
    rcases hr with h | rfl
    · exact ⟨uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
        uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
        uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
        uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
        uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
        uReg_ne_of_val_ne (by omega)⟩
    · decide
  obtain ⟨sEnd, hbEnd, ⟨hiE, hoE, _, _, hr21E, hPE, hWE, hME⟩, hxEnd⟩ :=
    rFor_execV (i := 7) (limReg := 8) (lim := .reg 4) (N := m) (K := 50 * q + 165) (by decide) hs (by omega)
      (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hs.1 _) (by rw [RTerm.eval, hr4])
      (inv := fun eCnt st =>
        st.inp = s.inp ∧ st.out = s.out ∧ st.regs (uReg 7) = eCnt ∧ st.regs (uReg 8) = m ∧
        st.regs (uReg 21) = p0 + (prefC eCnt).length ∧
        (∀ r : UReg, r.val ≤ 6 ∨ r = 19 → st.regs (uReg r) = s.regs (uReg r)) ∧
        (∀ a (ha : a < (prefC eCnt).length), memRead st.mem (p0 + a) = (prefC eCnt)[a]'ha) ∧
        (∀ addr < p0, memRead st.mem addr = memRead s.mem addr))
      (fun s0 _ hm0 hi0 ho0 h8 h7 hrest0 =>
        ⟨hi0, ho0, h7, h8, by rw [hrest0 21 (by decide) (by decide), hr21]; simp [prefC],
         fun r hr => hrest0 r (hkeep_ne r hr).1 (hkeep_ne r hr).2.1,
         fun _ ha => by simp [prefC] at ha, fun addr _ => by rw [hm0]⟩)
      (fun eIdx st he hst ⟨hist, host, hst7, hst8, hst21, hstP, hstW, hstM⟩ => by
        refine ⟨hst7, hst8, ?_⟩
        set uV := xs.getD (11 + 2 * nS + 3 * eIdx) 0
        set vV := xs.getD (11 + 2 * nS + 3 * eIdx + 1) 0
        set kV := xs.getD (11 + 2 * nS + 3 * eIdx + 2) 0
        have he_ok := hedges eIdx he
        have hu_lt : uV < nS := he_ok.1
        have hv_lt : vV < nS := he_ok.2.1
        have hk_le : kV ≤ q - 12 := by omega
        have hu_xy := hsites uV hu_lt
        have hv_xy := hsites vV hv_lt
        have hu_ts : uV * ts + ts ≤ nS * ts := by
          have : (uV + 1) * ts ≤ nS * ts := Nat.mul_le_mul_right ts (by omega); rw [Nat.add_mul, one_mul] at this; exact this
        have hv_ts : vV * ts + ts ≤ nS * ts := by
          have : (vV + 1) * ts ≤ nS * ts := Nat.mul_le_mul_right ts (by omega); rw [Nat.add_mul, one_mul] at this; exact this
        have hpref_next_le : (prefC eIdx).length + 3 * kV ≤ 3 * K_tot := by
          have h1 : (prefC (eIdx + 1)).length = (prefC eIdx).length + 3 * kV := by
            dsimp only [prefC]; rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton, hedgeCLen]
          rw [← h1, hprefCLen, ← hsumK]; exact Nat.mul_le_mul_left 3 (hsum_mono (eIdx + 1) m (by omega))
        have hst3 : st.regs (uReg 3) = nS := by rw [hstP 3 (Or.inl (by decide)), hr3]
        have hst5 : st.regs (uReg 5) = q := by rw [hstP 5 (Or.inl (by decide)), hr5]
        have hst6 : st.regs (uReg 6) = ts := by rw [hstP 6 (Or.inl (by decide)), hr6]
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hr11_1, hagt1, hext1⟩ :=
          rAssign_execV (dst := 11) (e := .add (.const 11) (.add (.mul (.const 2) (.reg 3)) (.mul (.const 3) (.reg 7))))
            hst (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst3, hst7, max_le_iff]; and_intros <;> omega)
        have hr11_1' : t1.regs (uReg 11) = 11 + 2 * nS + 3 * eIdx := by rw [hr11_1]; simp only [RTerm.eval, hst3, hst7]; omega
        obtain ⟨t2, hbt2, hmt2, hit2, hot2, hr12_2, hagt2, hext2⟩ :=
          rAssign_execV (dst := 12) (e := .load (.reg 11)) hbt1 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨hbt1.1 _, hbt1.memRead_le _⟩)
        have hr12_2' : t2.regs (uReg 12) = uV := by
          rw [hr12_2, RTerm.eval, RTerm.eval, hmt1, hr11_1', hstM _ (by omega), hmem _ (by omega)]
        have ht2_11 : t2.regs (uReg 11) = 11 + 2 * nS + 3 * eIdx := by rw [hagt2 11 (by decide), hr11_1']
        obtain ⟨t3, hbt3, hmt3, hit3, hot3, hr13_3, hagt3, hext3⟩ :=
          rAssign_execV (dst := 13) (e := .load (.add (.reg 11) (.const 1))) hbt2 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht2_11, max_le_iff]; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hbt2.memRead_le _⟩)
        have hr13_3' : t3.regs (uReg 13) = vV := by
          rw [hr13_3, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, hmt2, hmt1, ht2_11, hstM _ (by omega), hmem _ (by omega)]
        have ht3_11 : t3.regs (uReg 11) = 11 + 2 * nS + 3 * eIdx := by rw [hagt3 11 (by decide), ht2_11]
        obtain ⟨t4, hbt4, hmt4, hit4, hot4, hr14_4, hagt4, hext4⟩ :=
          rAssign_execV (dst := 14) (e := .load (.add (.reg 11) (.const 2))) hbt3 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht3_11, max_le_iff]; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hbt3.memRead_le _⟩)
        have hr14_4' : t4.regs (uReg 14) = kV := by
          rw [hr14_4, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, hmt3, hmt2, hmt1, ht3_11, hstM _ (by omega), hmem _ (by omega)]
        have ht4_12 : t4.regs (uReg 12) = uV := by rw [hagt4 12 (by decide), hagt3 12 (by decide), hr12_2']
        have ht4_13 : t4.regs (uReg 13) = vV := by rw [hagt4 13 (by decide), hr13_3']
        have ht4_mem : t4.mem = st.mem := by rw [hmt4, hmt3, hmt2, hmt1]
        obtain ⟨t5, hbt5, hmt5, hit5, hot5, hr15_5, hagt5, hext5⟩ :=
          rAssign_execV (dst := 15) (e := .load (.add (.const 11) (.mul (.const 2) (.reg 12)))) hbt4 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht4_12, max_le_iff]; exact ⟨by and_intros <;> omega, hbt4.memRead_le _⟩)
        have hr15_5' : t5.regs (uReg 15) = xs.getD (11 + 2 * uV) 0 := by
          rw [hr15_5, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, ht4_12, ht4_mem,
            hstM _ (by omega), hmem _ (by omega)]
        have ht5_12 : t5.regs (uReg 12) = uV := by rw [hagt5 12 (by decide), ht4_12]
        obtain ⟨t6, hbt6, hmt6, hit6, hot6, hr16_6, hagt6, hext6⟩ :=
          rAssign_execV (dst := 16) (e := .load (.add (.const 12) (.mul (.const 2) (.reg 12)))) hbt5 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht5_12, max_le_iff]; exact ⟨by and_intros <;> omega, hbt5.memRead_le _⟩)
        have hr16_6' : t6.regs (uReg 16) = xs.getD (11 + 2 * uV + 1) 0 := by
          rw [hr16_6, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, ht5_12, hmt5, ht4_mem,
            hstM _ (by omega), hmem _ (by omega)]; congr 1; omega
        have ht6_13 : t6.regs (uReg 13) = vV := by rw [hagt6 13 (by decide), hagt5 13 (by decide), ht4_13]
        obtain ⟨t7, hbt7, hmt7, hit7, hot7, hr17_7, hagt7, hext7⟩ :=
          rAssign_execV (dst := 17) (e := .load (.add (.const 11) (.mul (.const 2) (.reg 13)))) hbt6 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht6_13, max_le_iff]; exact ⟨by and_intros <;> omega, hbt6.memRead_le _⟩)
        have hr17_7' : t7.regs (uReg 17) = xs.getD (11 + 2 * vV) 0 := by
          rw [hr17_7, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, ht6_13, hmt6, hmt5, ht4_mem,
            hstM _ (by omega), hmem _ (by omega)]
        have ht7_13 : t7.regs (uReg 13) = vV := by rw [hagt7 13 (by decide), ht6_13]
        obtain ⟨t8, hbt8, hmt8, hit8, hot8, hr18_8, hagt8, hext8⟩ :=
          rAssign_execV (dst := 18) (e := .load (.add (.const 12) (.mul (.const 2) (.reg 13)))) hbt7 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht7_13, max_le_iff]; exact ⟨by and_intros <;> omega, hbt7.memRead_le _⟩)
        have hr18_8' : t8.regs (uReg 18) = xs.getD (11 + 2 * vV + 1) 0 := by
          rw [hr18_8, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, ht7_13, hmt7, hmt6, hmt5, ht4_mem,
            hstM _ (by omega), hmem _ (by omega)]; congr 1; omega
        have ht8_15 : t8.regs (uReg 15) = xs.getD (11 + 2 * uV) 0 := by rw [hagt8 15 (by decide), hagt7 15 (by decide), hagt6 15 (by decide), hr15_5']
        have ht8_16 : t8.regs (uReg 16) = xs.getD (11 + 2 * uV + 1) 0 := by rw [hagt8 16 (by decide), hagt7 16 (by decide), hr16_6']
        have ht8_17 : t8.regs (uReg 17) = xs.getD (11 + 2 * vV) 0 := by rw [hagt8 17 (by decide), hr17_7']
        obtain ⟨t9, hbt9, hmt9, hit9, hot9, hr20_9, hagt9, hext9⟩ :=
          rTriDirOf_execV (rUX := 15) (rUY := 16) (rVX := 17) (rVY := 18) (rOut := 20)
            (uX := xs.getD (11 + 2 * uV) 0) (uY := xs.getD (11 + 2 * uV + 1) 0)
            (vX := xs.getD (11 + 2 * vV) 0) (vY := xs.getD (11 + 2 * vV + 1) 0)
            (by decide) (by decide) (by decide) (by decide) hbt8 (by omega)
            (by omega) (by omega) (by omega) (by omega) ht8_15 ht8_16 ht8_17 hr18_8'
        set dV := triDirOfNat (xs.getD (11 + 2 * uV) 0) (xs.getD (11 + 2 * uV + 1) 0)
                              (xs.getD (11 + 2 * vV) 0) (xs.getD (11 + 2 * vV + 1) 0)
        have hdV_lt : dV < 6 := by dsimp only [dV, triDirOfNat]; split_ifs <;> omega
        obtain ⟨t10, hbt10, hmt10, hit10, hot10, hr22_10, hagt10, hext10⟩ :=
          rAssign_execV (dst := 22) (e := .mod (.add (.reg 20) (.const 3)) (.const 6)) hbt9 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hr20_9, max_le_iff]
                have : (dV + 3) % 6 < 6 := Nat.mod_lt _ (by decide); and_intros <;> omega)
        set dOppV := (dV + 3) % 6
        have hdOpp_lt : dOppV < 6 := Nat.mod_lt _ (by decide)
        have hr22_10' : t10.regs (uReg 22) = dOppV := by rw [hr22_10]; simp [RTerm.eval, hr20_9, dOppV, dV]
        have ht10_O : ∀ r : UReg, (r.val ≤ 10 ∨ r = 19 ∨ r = 21) → t10.regs (uReg r) = st.regs (uReg r) := fun r hr => by
          have hne : r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 17 ∧ r ≠ 18 ∧ r ≠ 20 ∧ r ≠ 22 := by
            rcases hr with h | rfl | rfl
            · exact ⟨uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
                uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
                uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega)⟩
            · decide
            · decide
          rw [hagt10 r hne.2.2.2.2.2.2.2.2.2, hagt9 r hne.2.2.2.2.2.2.2.2.1, hagt8 r hne.2.2.2.2.2.2.2.1,
            hagt7 r hne.2.2.2.2.2.2.1, hagt6 r hne.2.2.2.2.2.1, hagt5 r hne.2.2.2.2.1, hagt4 r hne.2.2.2.1,
            hagt3 r hne.2.2.1, hagt2 r hne.2.1, hagt1 r hne.1]
        have ht10_12 : t10.regs (uReg 12) = uV := by
          rw [hagt10 12 (by decide), hagt9 12 (by decide), hagt8 12 (by decide), hagt7 12 (by decide), hagt6 12 (by decide), ht5_12]
        have ht10_13 : t10.regs (uReg 13) = vV := by
          rw [hagt10 13 (by decide), hagt9 13 (by decide), hagt8 13 (by decide), ht7_13]
        have ht10_14 : t10.regs (uReg 14) = kV := by
          rw [hagt10 14 (by decide), hagt9 14 (by decide), hagt8 14 (by decide), hagt7 14 (by decide), hagt6 14 (by decide), hagt5 14 (by decide), hr14_4']
        have ht10_6 : t10.regs (uReg 6) = ts := by rw [ht10_O 6 (Or.inl (by decide)), hst6]
        obtain ⟨t11, hbt11, hmt11, hit11, hot11, hr15_11, hagt11, hext11⟩ :=
          rAssign_execV (dst := 15) (e := .mul (.reg 12) (.reg 6)) hbt10 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht10_12, ht10_6, max_le_iff]; and_intros <;> omega)
        have hr15_11' : t11.regs (uReg 15) = uV * ts := by rw [hr15_11]; simp [RTerm.eval, ht10_12, ht10_6]
        have ht11_13 : t11.regs (uReg 13) = vV := by rw [hagt11 13 (by decide), ht10_13]
        have ht11_6 : t11.regs (uReg 6) = ts := by rw [hagt11 6 (by decide), ht10_6]
        obtain ⟨t12, hbt12, hmt12, hit12, hot12, hr16_12, hagt12, hext12⟩ :=
          rAssign_execV (dst := 16) (e := .mul (.reg 13) (.reg 6)) hbt11 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht11_13, ht11_6, max_le_iff]; and_intros <;> omega)
        have hr16_12' : t12.regs (uReg 16) = vV * ts := by rw [hr16_12]; simp [RTerm.eval, ht11_13, ht11_6]
        have ht12_mem : t12.mem = st.mem := by rw [hmt12, hmt11, hmt10, hmt9, hmt8, hmt7, hmt6, hmt5, ht4_mem]
        have ht12_O : ∀ r : UReg, (r.val ≤ 10 ∨ r = 19 ∨ r = 21) → t12.regs (uReg r) = st.regs (uReg r) := fun r hr => by
          have h15 : r ≠ 15 := uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega))
          have h16 : r ≠ 16 := uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega))
          rw [hagt12 r h16, hagt11 r h15, ht10_O r hr]
        set p1 := p0 + (prefC eIdx).length
        obtain ⟨t13, hbt13, hit13, hot13, hr21_13, ht13_P, ht13_W, ht13_M, hext13⟩ :=
          rStageBContactInnerLoop_execV (q := q) (kV := kV) (baseU := uV * ts) (baseV := vV * ts)
            (dV := dV) (dOppV := dOppV) (p1 := p1) hbt12 hq12 hk_le hdV_lt hdOpp_lt
            (by dsimp only [p1]; omega) (by dsimp only [p1]; omega) (by omega) (by omega)
            (by rw [ht12_O 5 (Or.inl (by decide)), hst5])
            (by rw [hagt12 14 (by decide), hagt11 14 (by decide), ht10_14])
            (by rw [hagt12 15 (by decide), hr15_11']) hr16_12'
            (by rw [hagt12 20 (by decide), hagt11 20 (by decide), hagt10 20 (by decide), hr20_9])
            (by rw [ht12_O 21 (Or.inr (Or.inr rfl)), hst21])
            (by rw [hagt12 22 (by decide), hagt11 22 (by decide), hr22_10'])
        have hpref_succ : prefC (eIdx + 1) = prefC eIdx ++ edgeC eIdx := by
          dsimp only [prefC]; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have hext_all := hext1.seq (hext2.seq (hext3.seq (hext4.seq (hext5.seq (hext6.seq (hext7.seq (hext8.seq (hext9.seq (hext10.seq (hext11.seq (hext12.seq hext13)))))))))))
        refine ⟨t13, hbt13,
          by rw [ht13_P 7 (Or.inl (by decide)), ht12_O 7 (Or.inl (by decide)), hst7],
          by rw [ht13_P 8 (Or.inl (by decide)), ht12_O 8 (Or.inl (by decide)), hst8],
          hext_all.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl,
          fun stN hmN hiN hoN hr7N hagN => ?_⟩
        refine ⟨hiN.trans (hit13.trans (hit12.trans (hit11.trans (hit10.trans (hit9.trans (hit8.trans (hit7.trans (hit6.trans (hit5.trans (hit4.trans (hit3.trans (hit2.trans (hit1.trans hist))))))))))))),
          hoN.trans (hot13.trans (hot12.trans (hot11.trans (hot10.trans (hot9.trans (hot8.trans (hot7.trans (hot6.trans (hot5.trans (hot4.trans (hot3.trans (hot2.trans (hot1.trans host))))))))))))),
          hr7N,
          by rw [hagN 8 (by decide), ht13_P 8 (Or.inl (by decide)), ht12_O 8 (Or.inl (by decide)), hst8],
          by rw [hagN 21 (by decide), hr21_13, hpref_succ, List.length_append, hedgeCLen]; dsimp only [p1, kV]; omega,
          fun r hr => by
            have hn := hkeep_ne r hr
            have hr1 : r.val ≤ 8 ∨ r = 15 ∨ r = 16 ∨ r = 19 ∨ r = 20 ∨ r = 22 := by
              rcases hr with h | rfl; exact Or.inl (by omega); exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            have hr2 : r.val ≤ 10 ∨ r = 19 ∨ r = 21 := by
              rcases hr with h | rfl; exact Or.inl (by omega); exact Or.inr (Or.inl rfl)
            rw [hagN r hn.1, ht13_P r hr1, ht12_O r hr2, hstP r hr],
          ?_, fun addr haddr => by rw [hmN, ht13_M addr (by dsimp only [p1]; omega), ht12_mem, hstM addr haddr]⟩
        intro a ha
        simp only [hpref_succ] at ha ⊢
        exact memRead_append_slice
          (fun c hc => by rw [hmN, ht13_M (p0 + c) (by dsimp only [p1]; omega), ht12_mem, hstW c hc])
          (fun b hb => by rw [hmN]; exact ht13_W b hb) a ha)
  have hstep_le : m * (50 * q + 165 + 4) ≤ m * (50 * q + 170) := Nat.mul_le_mul_left m (by omega)
  refine ⟨sEnd, hbEnd, hiE, hoE, hr21E, hPE, hWE, hME, hxEnd.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

/-! #### Full Stage B Body & `dwStageBFn_polyTimeComputable` -/

private def rDWStageBBody : RAMProg 32 :=
  rSeq [
    rStageBValidate,
    rIfNz (.reg 2) (rSeq [
      rStageBWriteHeader,
      rStageBCoarseCenters,
      rStageBInternalEdges,
      rStageBContactEdges,
      rAssign 18 (.reg 0),
      rAssign 20 (.sub (.reg 21) (.reg 19))
    ]) .skip
  ]

private noncomputable def dwBValBound (L : ℕ) : ℕ :=
  2 ^ (L + 2) + 500 * L ^ 3 + 2000

private noncomputable def dwBBitsPoly : Polynomial ℕ :=
  Polynomial.X + Polynomial.C 10 + Polynomial.C 500 * Polynomial.X ^ 3 + Polynomial.C 2000

private noncomputable def dwBMemPoly : Polynomial ℕ :=
  Polynomial.C 7 * Polynomial.X + Polynomial.C 50

private noncomputable def dwBStepsPoly : Polynomial ℕ :=
  Polynomial.C 100 * Polynomial.X ^ 2 + Polynomial.C 1000 * Polynomial.X + Polynomial.C 1000

private lemma stageB_valBound_bits (L v : ℕ) (hv : v ≤ dwBValBound L) :
    (bitsOfNat v).length ≤ dwBBitsPoly.eval L := by
  apply bitsOfNat_length_le_of_le_pow
  set P := 500 * L ^ 3 + 2000
  have h4_exp : L + 3 + P < dwBBitsPoly.eval L := by
    simp only [dwBBitsPoly, P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]; omega
  have hP : P < 2 ^ P := Nat.lt_two_pow_self
  have h1 : 2 ^ (L + 2) ≤ 2 ^ (L + 2 + P) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ P ≤ 2 ^ (L + 2 + P) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 ^ (L + 2 + P) + 2 ^ (L + 2 + P) = 2 ^ (L + 3 + P) := by
    rw [show L + 3 + P = (L + 2 + P) + 1 by omega, pow_succ, mul_two]
  have h4 : 2 ^ (L + 3 + P) < 2 ^ (dwBBitsPoly.eval L) := Nat.pow_lt_pow_right (by decide) h4_exp
  have h5 : v ≤ 2 ^ (L + 2) + P := by dsimp only [dwBValBound] at hv; rw [Nat.add_assoc] at hv; exact hv
  have h6 : 2 ^ (L + 2) + P ≤ 2 ^ (L + 3 + P) := by
    rw [← h3]; exact Nat.add_le_add h1 (le_trans (Nat.le_of_lt hP) h2)
  have h7 : v < 2 ^ (dwBBitsPoly.eval L) := lt_of_le_of_lt (le_trans h5 h6) h4
  omega

private lemma dwStageBFn_polyTimeComputable : PolyTimeComputable dwStageBFn := by
  unfold dwStageBFn
  refine rBudgetListStage_polyTimeComputable 0 dwStageBRaw rDWStageBBody
    dwBStepsPoly dwBBitsPoly dwBMemPoly dwBValBound ?_ ?_ stageB_valBound_bits ?_
  · intro L
    have hL : L < 2 ^ L := Nat.lt_two_pow_self
    have h2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [pow_succ]; ring
    have h1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
    have hpos : 1 ≤ 2 ^ L := Nat.one_le_pow _ 2 (by decide)
    dsimp [dwBValBound]; omega
  · intro L
    simp only [dwBMemPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
  · intro L budget xs st hbud_L hxs_L hxs_lt hr0 hr1 hr2 hout hmem hbd
    set V := dwBValBound L
    set M := dwBMemPoly.eval L
    have hmem0 : ∀ j (hj : j < xs.length), memRead st.mem j = xs[j] := fun j hj => by simpa using hmem j hj
    have hV_val : 2 ^ (L + 1) + 200 * L ^ 3 + 200 ≤ V := by
      have hp : 2 ^ (L + 1) ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp [V, dwBValBound]; omega
    obtain ⟨s1, hb1, hm1, hi1, ho1, hok1, hx1⟩ :=
      rStageBValidate_execV hbd hbud_L hxs_L hxs_lt hV_val hr0 hr1 hr2 hmem0
    rw [hout] at ho1
    let Post : RAMState 32 → Prop := fun st' =>
      st'.out = [] ∧
      match dwStageBRaw budget xs with
      | none => st'.regs (uReg 2) = 0
      | some (bOut, outXs) =>
          st'.regs (uReg 2) = 1 ∧ st'.regs (uReg 18) = bOut ∧
          ∃ B_out : ℕ, st'.regs (uReg 19) = B_out ∧ st'.regs (uReg 20) = outXs.length ∧
            bOut ≤ dwBStepsPoly.eval L ∧ outXs.length ≤ dwBStepsPoly.eval L ∧
            B_out + outXs.length ≤ V ∧
            (∀ j (hj : j < outXs.length), memRead st'.mem (B_out + j) = outXs[j])
    obtain ⟨sEnd, hbEnd, hPost, hxIf⟩ :=
      rIfNz_execV (cond := .reg 2) (K := 60 * L ^ 2 + 500 * L + 500) hb1 (by simp [RTerm.depth])
        (by simp [RTerm.maxVal]; exact hb1.1 _) (P := Post)
        (fun hok_nz t0 hbt0 hmt0 hit0 hot0 hagt0 => by
          have hok : stageBOkProp budget xs := by
            by_contra hnok; rw [ite_eq_right hnok] at hok1; simp [RTerm.eval, hok1] at hok_nz
          rw [ite_eq_left hok] at hok1
          rcases hok1 with ⟨hs1_2, hs1_0, hs1_1, hs1_19, hs1_3, hs1_4, hs1_5⟩
          rcases hok with ⟨h11, hnS, hq12, ht12, hh, hlen, hN_eq, hW_eq, hb_nS, hb_m, hb_q, hb_t, hb_N, hb_K, hb_W, hb_S, hbd_bud, hsites, hedges, hsumK⟩
          set nS := xs.getD 0 0; set m := xs.getD 1 0; set q := xs.getD 2 0
          set N := xs.getD 7 0; set K_tot := xs.getD 8 0; set numWires := xs.getD 9 0
          set outBase := xs.length
          have ht0_r : ∀ r : UReg, t0.regs (uReg r) = s1.regs (uReg r) := fun r => hagt0 (uReg r) r.isLt
          have ht0_mem : ∀ j (hj : j < xs.length), memRead t0.mem j = xs[j]'hj := fun j hj => by rw [hmt0, hm1]; exact hmem0 j hj
          have hM_val : M = 7 * L + 50 := by simp [M, dwBMemPoly]
          have hL_V : 500 * L ^ 3 + 2000 ≤ V := by dsimp [V, dwBValBound]; rw [Nat.add_assoc]; exact Nat.le_add_left _ _
          have hL_le_L3 : L ≤ L ^ 3 := (nat_le_cube L).1
          have hcoarse_bud : (3 * q + 1) * (2 * nS) + q ≤ budget := by
            have : 1 * ((3 * q + 1) * (2 * nS) + q) ≤ (20 * xs.getD 3 0 + 1) * ((3 * q + 1) * (2 * nS) + q) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          -- Phase B2: write 9-word header
          obtain ⟨t1, hbt1, hit1, hot1, ht1_6, ht1_21, ht1_O, ht1_hdr, ht1_pres, hext1⟩ :=
            rStageBWriteHeader_execV hbt0 h11 le_rfl hq12 (by omega) (by omega)
              (by rw [ht0_r 5, hs1_5]) (by rw [ht0_r 19, hs1_19]) ht0_mem
          -- Phase B3: coarse centers
          set hdr := [xs.getD 0 0, xs.getD 2 0, xs.getD 3 0, xs.getD 4 0, xs.getD 5 0, xs.getD 6 0,
                      xs.getD 7 0, xs.getD 9 0, xs.getD 10 0]
          have hhdr_len : hdr.length = 9 := rfl
          have hcc_len : (stageBCoarseCenters budget q xs nS).length = 2 * N := by
            unfold stageBCoarseCenters
            have h1 : ∀ v, ((List.range (12 * q - 11)).flatMap fun loc =>
                [(coarseCenterShift budget q (xs.getD (11 + 2 * v) 0) (xs.getD (11 + 2 * v + 1) 0) loc).1,
                 (coarseCenterShift budget q (xs.getD (11 + 2 * v) 0) (xs.getD (11 + 2 * v + 1) 0) loc).2]).length = 2 * (12 * q - 11) :=
              fun v => by rw [flatMap_pair_len, List.length_range]
            rw [List.length_flatMap, List.map_congr_left (fun v _ => h1 v), List.map_const', List.sum_replicate,
              List.length_range, smul_eq_mul, hN_eq]; ring
          obtain ⟨t2, hbt2, hit2, hot2, ht2_21, ht2_O, ht2_W, ht2_pres, hext2⟩ :=
            rStageBCoarseCenters_execV hbt1 hnS hq12 (by omega) hcoarse_bud hsites (by omega) (by omega)
              (by rw [ht1_O 0 (by decide) (by decide), ht0_r 0, hs1_0])
              (by rw [ht1_O 3 (by decide) (by decide), ht0_r 3, hs1_3])
              (by rw [ht1_O 5 (by decide) (by decide), ht0_r 5, hs1_5])
              ht1_6 ht1_21
              (fun j hj => by rw [ht1_pres j (by omega), ht0_mem j (by omega), List.getD_eq_getElem _ _ (by omega)])
          -- Phase B4: internal edges
          have hie_len : (stageBInternalEdges q nS).length = 3 * (nS * (12 * q - 12)) := by
            unfold stageBInternalEdges
            have h1 : ∀ v, (((List.range (6 * q - 5 - 1)).flatMap fun i => [v * (12 * q - 11) + i, v * (12 * q - 11) + i + 1, 0]) ++
                ((List.range (6 * q - 6 - 1)).flatMap fun j => [v * (12 * q - 11) + (6 * q - 5) + j, v * (12 * q - 11) + (6 * q - 5) + j + 1, 0]) ++
                [v * (12 * q - 11) + (6 * q - 5), v * (12 * q - 11), 1]).length = 3 * (12 * q - 12) := by
              intro v; rw [List.length_append, List.length_append, flatMap_triple_len, flatMap_triple_len, List.length_range, List.length_range]
              simp only [List.length_cons, List.length_nil]; omega
            rw [List.length_flatMap, List.map_congr_left (fun v _ => h1 v), List.map_const', List.sum_replicate,
              List.length_range, smul_eq_mul]; ring
          obtain ⟨t3, hbt3, hit3, hot3, ht3_21, ht3_O, ht3_W, ht3_pres, hext3⟩ :=
            rStageBInternalEdges_execV (nS := nS) hbt2 hq12 (by omega) (by omega)
              (by rw [ht2_O 3 (Or.inl (by decide)), ht1_O 3 (by decide) (by decide), ht0_r 3, hs1_3])
              (by rw [ht2_O 5 (Or.inl (by decide)), ht1_O 5 (by decide) (by decide), ht0_r 5, hs1_5])
              (by rw [ht2_O 6 (Or.inl (by decide)), ht1_6]) ht2_21
          -- Phase B5: contact edges
          have hce_len : (stageBContactEdges q xs nS m).length = 3 * K_tot := by
            unfold stageBContactEdges
            rw [List.length_flatMap]
            have h1 : ∀ e, ((List.range (xs.getD (11 + 2 * nS + 3 * e + 2) 0)).flatMap fun idx =>
                [xs.getD (11 + 2 * nS + 3 * e) 0 * (12 * q - 11) +
                  (triDirOfNat (xs.getD (11 + 2 * xs.getD (11 + 2 * nS + 3 * e) 0) 0)
                    (xs.getD (11 + 2 * xs.getD (11 + 2 * nS + 3 * e) 0 + 1) 0)
                    (xs.getD (11 + 2 * xs.getD (11 + 2 * nS + 3 * e + 1) 0) 0)
                    (xs.getD (11 + 2 * xs.getD (11 + 2 * nS + 3 * e + 1) 0 + 1) 0) * q + (6 + idx) - 5),
                 xs.getD (11 + 2 * nS + 3 * e + 1) 0 * (12 * q - 11) +
                  ((triDirOfNat (xs.getD (11 + 2 * xs.getD (11 + 2 * nS + 3 * e) 0) 0)
                    (xs.getD (11 + 2 * xs.getD (11 + 2 * nS + 3 * e) 0 + 1) 0)
                    (xs.getD (11 + 2 * xs.getD (11 + 2 * nS + 3 * e + 1) 0) 0)
                    (xs.getD (11 + 2 * xs.getD (11 + 2 * nS + 3 * e + 1) 0 + 1) 0) + 3) % 6 * q + (q - (6 + idx)) - 5), 2]).length =
                3 * xs.getD (11 + 2 * nS + 3 * e + 2) 0 := fun e => by rw [flatMap_triple_len, List.length_range]
            rw [List.map_congr_left (fun e _ => h1 e), List.sum_map_mul_left, hsumK]
          obtain ⟨t4, hbt4, hit4, hot4, ht4_21, ht4_O, ht4_W, ht4_pres, hext4⟩ :=
            rStageBContactEdges_execV hbt3 hq12 (by omega) hsites hedges hsumK (by omega) (by omega)
              (by rw [ht3_O 3 (Or.inl (by decide)), ht2_O 3 (Or.inl (by decide)), ht1_O 3 (by decide) (by decide), ht0_r 3, hs1_3])
              (by rw [ht3_O 4 (Or.inl (by decide)), ht2_O 4 (Or.inl (by decide)), ht1_O 4 (by decide) (by decide), ht0_r 4, hs1_4])
              (by rw [ht3_O 5 (Or.inl (by decide)), ht2_O 5 (Or.inl (by decide)), ht1_O 5 (by decide) (by decide), ht0_r 5, hs1_5])
              (by rw [ht3_O 6 (Or.inl (by decide)), ht2_O 6 (Or.inl (by decide)), ht1_6]) ht3_21
              (fun j hj => by
                rw [ht3_pres j (by omega), ht2_pres j (by omega), ht1_pres j (by omega), ht0_mem j (by omega),
                  List.getD_eq_getElem _ _ (by omega)])
          -- Finalize r18 := budget, r20 := r21 - r19
          obtain ⟨t5, hbt5, hmt5, hit5, hot5, hr18_5, hagt5, hext5⟩ :=
            rAssign_execV (dst := 18) (e := .reg 0) hbt4 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hbt4.1 _)
          have ht5_21 : t5.regs (uReg 21) = outBase + 9 + (stageBCoarseCenters budget q xs nS).length +
              (stageBInternalEdges q nS).length + (stageBContactEdges q xs nS m).length := by
            rw [hagt5 21 (by decide), ht4_21]
          have ht5_19 : t5.regs (uReg 19) = outBase := by
            rw [hagt5 19 (by decide), ht4_O 19 (Or.inr rfl), ht3_O 19 (Or.inr rfl), ht2_O 19 (Or.inr rfl),
              ht1_O 19 (by decide) (by decide), ht0_r 19, hs1_19]
          obtain ⟨t6, hbt6, hmt6, hit6, hot6, hr20_6, hagt6, hext6⟩ :=
            rAssign_execV (dst := 20) (e := .sub (.reg 21) (.reg 19)) hbt5 (by simp [RTerm.depth])
              (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hbt5.1 _, hbt5.1 _⟩, by omega⟩)
          set outXs := hdr ++ stageBCoarseCenters budget q xs nS ++ stageBInternalEdges q nS ++ stageBContactEdges q xs nS m
          have houtXs_len : outXs.length = 9 + 2 * N + 3 * numWires := by
            simp only [outXs, List.length_append, hhdr_len, hcc_len, hie_len, hce_len, hW_eq]; ring
          have hraw_eq : dwStageBRaw budget xs = some (budget, outXs) :=
            (dwStageBRaw_eq_some_iff budget xs).1 ⟨h11, hnS, hq12, ht12, hh, hlen, hN_eq, hW_eq,
              hb_nS, hb_m, hb_q, hb_t, hb_N, hb_K, hb_W, hb_S, hbd_bud, hsites, hedges, hsumK⟩
          have hmem_t6 : t6.mem = t4.mem := hmt6.trans hmt5
          have hmem_out : ∀ j (hj : j < outXs.length), memRead t6.mem (outBase + j) = outXs[j]'hj := by
            rw [hmem_t6]
            refine memRead_append_slice ?_ (fun b hb => by
              rw [List.length_append, List.length_append, hhdr_len]
              have heq : outBase + (9 + (stageBCoarseCenters budget q xs nS).length + (stageBInternalEdges q nS).length) + b =
                  outBase + 9 + (stageBCoarseCenters budget q xs nS).length + (stageBInternalEdges q nS).length + b := by omega
              rw [heq]; exact ht4_W b hb)
            refine memRead_append_slice ?_ (fun b hb => by
              rw [List.length_append, hhdr_len]
              have heq : outBase + (9 + (stageBCoarseCenters budget q xs nS).length) + b =
                  outBase + 9 + (stageBCoarseCenters budget q xs nS).length + b := by omega
              rw [heq, ht4_pres _ (by omega)]; exact ht3_W b hb)
            refine memRead_append_slice
              (fun a ha => by
                rw [ht4_pres _ (by omega), ht3_pres _ (by omega), ht2_pres _ (by omega)]
                exact ht1_hdr a ha)
              (fun b hb => by
                rw [hhdr_len, ht4_pres _ (by omega), ht3_pres _ (by omega)]
                exact ht2_W b hb)
          have hmq_L2 : m * q ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
          have hmul_B3 : nS * (135 * (12 * q - 11) + 45) = 135 * N + 45 * nS := by rw [hN_eq]; ring
          have hmul_B4 : nS * (35 * (12 * q - 12) + 80) ≤ 35 * numWires + 80 * nS := by
            have : nS * (35 * (12 * q - 12) + 80) = 35 * (nS * (12 * q - 12)) + 80 * nS := by ring
            omega
          have hmul_B5 : m * (50 * q + 170) = 50 * (m * q) + 170 * m := by ring
          refine ⟨t6, hbt6,
            ⟨hot6.trans (hot5.trans (hot4.trans (hot3.trans (hot2.trans (hot1.trans (hot0.trans ho1)))))), ?_⟩,
            (hext1.seq (hext2.seq (hext3.seq (hext4.seq (hext5.seq hext6))))).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩
          rw [hraw_eq]; dsimp only
          refine ⟨by rw [hagt6 2 (by decide), hagt5 2 (by decide), ht4_O 2 (Or.inl (by decide)), ht3_O 2 (Or.inl (by decide)),
              ht2_O 2 (Or.inl (by decide)), ht1_O 2 (by decide) (by decide), ht0_r 2, hs1_2],
            by rw [hagt6 18 (by decide), hr18_5, RTerm.eval, ht4_O 0 (Or.inl (by decide)), ht3_O 0 (Or.inl (by decide)),
              ht2_O 0 (Or.inl (by decide)), ht1_O 0 (by decide) (by decide), ht0_r 0, hs1_0],
            outBase,
            by rw [hagt6 19 (by decide), ht5_19],
            by rw [hr20_6, RTerm.eval, RTerm.eval, RTerm.eval, ht5_21, ht5_19]; simp only [outXs, List.length_append, hhdr_len]; omega,
            by simp only [dwBStepsPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; omega,
            by rw [houtXs_len]; simp only [dwBStepsPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; omega,
            by rw [houtXs_len]; omega,
            hmem_out⟩)
        (fun hok_z t0 hbt0 hmt0 hit0 hot0 hagt0 => by
          have hnok : ¬ stageBOkProp budget xs := by
            intro hok; rw [ite_eq_left hok] at hok1; simp [RTerm.eval, hok1.1] at hok_z
          have hraw_none : dwStageBRaw budget xs = none := (dwStageBRaw_eq_some_iff budget xs).2 hnok
          refine ⟨t0, hbt0, ⟨hot0.trans ho1, ?_⟩, (ExecV.skip hbt0).mono (by omega) le_rfl le_rfl⟩
          rw [hraw_none]; dsimp only
          rw [ite_eq_right hnok] at hok1; rw [hagt0 (uReg 2) (by decide)]; exact hok1)
    exact ⟨sEnd, hbEnd, hPost.1, hPost.2, (hx1.seq hxIf).mono (by
      simp only [RTerm.steps, dwBStepsPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]; omega) le_rfl le_rfl⟩

/-! ============================================================================
    SECTION 6: STAGE C RAM COMPILER (`dwStageCFn_polyTimeComputable`) &
    MASTER THEOREM (`dwEmbedFn_polyTimeComputable`)
    ============================================================================ -/

private def stageCOkProp (budget : ℕ) (xs : List ℕ) : Prop :=
  9 ≤ xs.length ∧
  let nS := xs.getD 0 0; let q := xs.getD 1 0; let t := xs.getD 2 0; let h := xs.getD 3 0
  let N := xs.getD 6 0; let numWires := xs.getD 7 0; let numSites := xs.getD 8 0
  1 ≤ nS ∧ 12 ≤ q ∧ 12 ≤ t ∧ 3 * h + 2 ≤ t ∧
  N = nS * (12 * q - 11) ∧
  xs.length = 9 + 2 * N + 3 * numWires ∧
  nS ≤ budget ∧ q ≤ budget ∧ t ≤ budget ∧ N ≤ budget ∧ numWires ≤ budget ∧ numSites ≤ budget ∧
  (∀ j < 2 * N, xs.getD (9 + j) 0 ≤ 2 * budget) ∧
  (∀ w < numWires, xs.getD (9 + 2 * N + 3 * w) 0 < N ∧
                   xs.getD (9 + 2 * N + 3 * w + 1) 0 < N ∧
                   xs.getD (9 + 2 * N + 3 * w + 2) 0 ≤ 2) ∧
  N + ((List.range numWires).map fun w =>
    4 * (8 * t + 2 + wireExtraOfCode h (xs.getD (9 + 2 * N + 3 * w + 2) 0))).sum = numSites

private instance (budget : ℕ) (xs : List ℕ) : Decidable (stageCOkProp budget xs) := by
  unfold stageCOkProp; infer_instance

private lemma dwStageCRaw_eq_some_iff (budget : ℕ) (xs : List ℕ) :
    (stageCOkProp budget xs →
      dwStageCRaw budget xs = some (budget,
        [xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0, xs.getD 4 0, xs.getD 5 0,
         xs.getD 6 0, xs.getD 7 0, xs.getD 8 0] ++
        ((List.range (3 * xs.getD 7 0)).map fun j => xs.getD (9 + 2 * xs.getD 6 0 + j) 0) ++
        (emitCenterSitesNat budget (xs.getD 2 0) xs (xs.getD 6 0) ++
         (List.range (xs.getD 7 0)).flatMap (emitWireSitesNat budget (xs.getD 1 0) (xs.getD 2 0) (xs.getD 3 0) xs (xs.getD 6 0))))) ∧
    (¬ stageCOkProp budget xs → dwStageCRaw budget xs = none) := by
  have h1 : ∀ (N : ℕ),
      ((List.range (2 * N)).all fun j => decide (xs.getD (9 + j) 0 ≤ 2 * budget)) = true ↔
      (∀ j < 2 * N, xs.getD (9 + j) 0 ≤ 2 * budget) := by intro N; simp [List.all_eq_true]
  have h2 : ∀ (N numWires : ℕ),
      ((List.range numWires).all fun w => decide (xs.getD (9 + 2 * N + 3 * w) 0 < N ∧
        xs.getD (9 + 2 * N + 3 * w + 1) 0 < N ∧ xs.getD (9 + 2 * N + 3 * w + 2) 0 ≤ 2)) = true ↔
      (∀ w < numWires, xs.getD (9 + 2 * N + 3 * w) 0 < N ∧
        xs.getD (9 + 2 * N + 3 * w + 1) 0 < N ∧ xs.getD (9 + 2 * N + 3 * w + 2) 0 ≤ 2) := by
    intro N numWires; simp [List.all_eq_true]
  constructor
  · intro hok
    rcases hok with ⟨h9, hnS, hq, ht, hh, hN, hlen, b1, b2, b3, b4, b5, b6, hs1, hs2, hsum⟩
    unfold dwStageCRaw
    rw [ite_eq_left h9]; dsimp only
    rw [ite_eq_left ⟨hnS, hq, ht, hh, hN, hlen, b1, b2, b3, b4, b5, b6, (h1 _).mpr hs1, (h2 _ _).mpr hs2, hsum⟩]
  · intro hnok
    unfold dwStageCRaw
    by_cases h9 : 9 ≤ xs.length
    · rw [ite_eq_left h9]; dsimp only
      rw [ite_eq_right]
      intro hc; apply hnok
      rcases hc with ⟨hnS, hq, ht, hh, hN, hlen, b1, b2, b3, b4, b5, b6, hs1, hs2, hsum⟩
      exact ⟨h9, hnS, hq, ht, hh, hN, hlen, b1, b2, b3, b4, b5, b6, (h1 _).mp hs1, (h2 _ _).mp hs2, hsum⟩
    · rw [ite_eq_right h9]

private lemma emitFwdBlockNat_len (S_loc S_big d origX origY blkBase nD xShift : ℕ) :
    (emitFwdBlockNat S_loc S_big d origX origY blkBase nD xShift).length = 8 * nD := by
  unfold emitFwdBlockNat emitRotatedSiteNat
  have h1 : ∀ di, ((List.range 4).flatMap fun slot =>
      [shiftToZEnc S_big (origX + (rotNShift S_loc d (S_loc + xShift + dwBlockRom.getD (blkBase + 8 * di + 2 * slot) 0)
        (S_loc + dwBlockRom.getD (blkBase + 8 * di + 2 * slot + 1) 0 - 10)).1 - S_loc),
       shiftToZEnc S_big (origY + (rotNShift S_loc d (S_loc + xShift + dwBlockRom.getD (blkBase + 8 * di + 2 * slot) 0)
        (S_loc + dwBlockRom.getD (blkBase + 8 * di + 2 * slot + 1) 0 - 10)).2 - S_loc)]).length = 8 := by
    intro di; rw [flatMap_pair_len, List.length_range]
  rw [List.length_flatMap, List.map_congr_left (fun di _ => h1 di), List.map_const', List.sum_replicate,
    List.length_range, smul_eq_mul]; ring

private lemma emitFarBlockNat_len (S_phys S_loc S_big d origX origY blkBase : ℕ) :
    (emitFarBlockNat S_phys S_loc S_big d origX origY blkBase).length = 72 := by
  unfold emitFarBlockNat emitRotatedSiteNat
  have h1 : ∀ di, ((List.range 4).flatMap fun slot =>
      let rSlot := 3 * (if slot = 0 then 1 else 0) + (if slot = 1 then 1 else 0) + 2 * (if slot = 2 then 1 else 0)
      [shiftToZEnc S_big (origX + (rotNShift S_loc d (S_loc + S_phys - dwBlockRom.getD (blkBase + 8 * (8 - di) + 2 * rSlot) 0)
        (S_loc + 10 - dwBlockRom.getD (blkBase + 8 * (8 - di) + 2 * rSlot + 1) 0)).1 - S_loc),
       shiftToZEnc S_big (origY + (rotNShift S_loc d (S_loc + S_phys - dwBlockRom.getD (blkBase + 8 * (8 - di) + 2 * rSlot) 0)
        (S_loc + 10 - dwBlockRom.getD (blkBase + 8 * (8 - di) + 2 * rSlot + 1) 0)).2 - S_loc)]).length = 8 := by
    intro di; rw [flatMap_pair_len, List.length_range]
  rw [List.length_flatMap, List.map_congr_left (fun di _ => h1 di), List.map_const', List.sum_replicate,
    List.length_range, smul_eq_mul]

private lemma wireMidSum_eq {m j : ℕ} (hjm : j ≤ m) :
    ((List.range m).map fun idx => if idx < j then 9 else 8).sum = 8 * m + j := by
  induction m generalizing j with
  | zero => have : j = 0 := (by omega); subst this; simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases hlt : j ≤ m
    · rw [ih hlt]; simp [show ¬ m < j by omega]; omega
    · have hj : j = m + 1 := (by omega)
      subst hj
      have heq : ((List.range m).map fun idx => if idx < m + 1 then 9 else 8) =
          ((List.range m).map fun idx => if idx < m then 9 else 8) :=
        List.map_congr_left fun idx hidx => by have := List.mem_range.mp hidx; simp [this, show idx < m + 1 by omega]
      rw [heq, ih le_rfl]; simp; omega

private lemma emitWireSitesNat_len {budget q t h N w : ℕ} {xs : List ℕ}
    (ht12 : 12 ≤ t) (hh : 3 * h + 2 ≤ t) :
    (emitWireSitesNat budget q t h xs N w).length =
      2 * (4 * (8 * t + 2 + wireExtraOfCode h (xs.getD (9 + 2 * N + 3 * w + 2) 0))) := by
  unfold emitWireSitesNat
  dsimp only
  rw [List.length_append, List.length_append, emitFwdBlockNat_len, emitFarBlockNat_len, List.length_flatMap]
  set jExtra := wireExtraOfCode h (xs.getD (9 + 2 * N + 3 * w + 2) 0)
  have hj_le : jExtra ≤ t - 2 := by
    dsimp only [jExtra, wireExtraOfCode]; split_ifs <;> omega
  have hmap : ((List.range (t - 2)).map fun idx =>
      (emitFwdBlockNat (20 * t + 50) (4 * (20 * t + 1) * budget + 200)
        (triDirOfNat (xs.getD (9 + 2 * xs.getD (9 + 2 * N + 3 * w) 0) 0) (xs.getD (9 + 2 * xs.getD (9 + 2 * N + 3 * w) 0 + 1) 0)
                     (xs.getD (9 + 2 * xs.getD (9 + 2 * N + 3 * w + 1) 0) 0) (xs.getD (9 + 2 * xs.getD (9 + 2 * N + 3 * w + 1) 0 + 1) 0))
        ((20 * t + 1) * xs.getD (9 + 2 * xs.getD (9 + 2 * N + 3 * w) 0) 0 + (4 * (20 * t + 1) * budget + 200 - (20 * t + 1) * budget))
        ((20 * t + 1) * xs.getD (9 + 2 * xs.getD (9 + 2 * N + 3 * w) 0 + 1) 0 + (4 * (20 * t + 1) * budget + 200 - (20 * t + 1) * budget))
        (if idx < jExtra then 64 else 0) (if idx < jExtra then 9 else 8) (20 * (idx + 1))).length) =
      (List.range (t - 2)).map fun idx => 8 * (if idx < jExtra then 9 else 8) :=
    List.map_congr_left fun idx _ => emitFwdBlockNat_len _ _ _ _ _ _ _ _
  rw [hmap, List.sum_map_mul_left, wireMidSum_eq hj_le]; omega

/-! #### Phase C1: Stage C Validation (`rStageCValidate`) -/

private def rStageCCheckBounds : RAMProg 32 :=
  rSeq [
    rAssign 8 (.load (.const 224)),
    rAssign 3 (.load (.const 225)),
    rAssign 4 (.load (.const 226)),
    rAssign 5 (.load (.const 227)),
    rAssign 6 (.load (.const 230)),
    rAssign 7 (.load (.const 231)),
    rAssign 9 (.load (.const 232)),
    rAssign 19 (.add (.const 224) (.reg 1)),
    rAssertNz 2 (.lt (.const 0) (.reg 8)),
    rAssertNz 2 (.lt (.const 11) (.reg 3)),
    rAssertNz 2 (.lt (.const 11) (.reg 4)),
    rAssertZero 2 (.lt (.reg 0) (.reg 8)),
    rAssertZero 2 (.lt (.reg 0) (.reg 3)),
    rAssertZero 2 (.lt (.reg 0) (.reg 4)),
    rAssertZero 2 (.lt (.reg 0) (.reg 6)),
    rAssertZero 2 (.lt (.reg 0) (.reg 7)),
    rAssertZero 2 (.lt (.reg 0) (.reg 9))
  ]

private def rStageCCheckEqs : RAMProg 32 :=
  rSeq [
    rAssertZero 2 (.lt (.reg 4) (.add (.mul (.const 3) (.reg 5)) (.const 2))),
    rAssertNz 2 (.eq (.reg 6) (.mul (.reg 8) (.sub (.mul (.const 12) (.reg 3)) (.const 11)))),
    rAssertNz 2 (.eq (.reg 1) (.add (.const 9) (.add (.mul (.const 2) (.reg 6)) (.mul (.const 3) (.reg 7)))))
  ]

private def rStageCCheckArrays : RAMProg 32 :=
  rSeq [
    rFor 10 11 (.mul (.const 2) (.reg 6)) (rSeq [
      rAssign 12 (.load (.add (.const 233) (.reg 10))),
      rAssertZero 2 (.lt (.mul (.const 2) (.reg 0)) (.reg 12))
    ]),
    rAssign 12 (.reg 6),
    rFor 10 11 (.reg 7) (rSeq [
      rAssign 13 (.add (.const 233) (.add (.mul (.const 2) (.reg 6)) (.mul (.const 3) (.reg 10)))),
      rAssign 14 (.load (.reg 13)),
      rAssign 15 (.load (.add (.reg 13) (.const 1))),
      rAssign 16 (.load (.add (.reg 13) (.const 2))),
      rAssertNz 2 (.lt (.reg 14) (.reg 6)),
      rAssertNz 2 (.lt (.reg 15) (.reg 6)),
      rAssertZero 2 (.lt (.const 2) (.reg 16)),
      rIfNz (.eq (.reg 16) (.const 0)) (rAssign 17 (.const 1))
        (rIfNz (.eq (.reg 16) (.const 1)) (rAssign 17 (.mul (.const 2) (.reg 5))) (rAssign 17 (.mul (.const 3) (.reg 5)))),
      rAssign 12 (.add (.reg 12) (.mul (.const 4) (.add (.add (.mul (.const 8) (.reg 4)) (.const 2)) (.reg 17))))
    ]),
    rAssertNz 2 (.eq (.reg 12) (.reg 9))
  ]

private def rStageCValidate : RAMProg 32 :=
  rIfNz (.lt (.const 8) (.reg 1))
    (rSeq [
      rStageCCheckBounds,
      rIfNz (.reg 2) (rSeq [
        rStageCCheckEqs,
        rIfNz (.reg 2) rStageCCheckArrays .skip
      ]) .skip
    ])
    (rAssign 2 (.const 0))

private lemma rStageCCheckBounds_execV {budget V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (h9 : 9 ≤ xs.length) (hV : 224 + xs.length + 20 ≤ V)
    (hr0 : s.regs (uReg 0) = budget) (hr1 : s.regs (uReg 1) = xs.length) (hr2 : s.regs (uReg 2) = 1)
    (hmem : ∀ j (hj : j < xs.length), memRead s.mem (224 + j) = xs[j]'hj) :
    let nS := xs.getD 0 0; let q := xs.getD 1 0; let t := xs.getD 2 0; let h := xs.getD 3 0
    let N := xs.getD 6 0; let numWires := xs.getD 7 0; let numSites := xs.getD 8 0
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 0) = budget ∧ s'.regs (uReg 1) = xs.length ∧ s'.regs (uReg 19) = 224 + xs.length ∧
      s'.regs (uReg 8) = nS ∧ s'.regs (uReg 3) = q ∧ s'.regs (uReg 4) = t ∧ s'.regs (uReg 5) = h ∧
      s'.regs (uReg 6) = N ∧ s'.regs (uReg 7) = numWires ∧ s'.regs (uReg 9) = numSites ∧
      s'.regs (uReg 2) = (if (1 ≤ nS ∧ 12 ≤ q ∧ 12 ≤ t ∧
          nS ≤ budget ∧ q ≤ budget ∧ t ≤ budget ∧ N ≤ budget ∧ numWires ≤ budget ∧ numSites ≤ budget) then 1 else 0) ∧
      ExecV rStageCCheckBounds s s' 100 V M := by
  intro nS q t h N numWires numSites
  have hload : ∀ (dst : UReg) (idx : ℕ) (st : RAMState 32),
      ValBounded st V M → st.mem = s.mem → idx < 9 →
      ∃ st' : RAMState 32, ValBounded st' V M ∧
        st'.mem = s.mem ∧ st'.inp = st.inp ∧ st'.out = st.out ∧
        st'.regs (uReg dst) = xs.getD idx 0 ∧
        (∀ r : UReg, r ≠ dst → st'.regs (uReg r) = st.regs (uReg r)) ∧
        ExecV (rAssign dst (.load (.const (224 + idx)))) st st' 4 V M := by
    intro dst idx st hst hm hidx
    obtain ⟨st', hb', hm', hi', ho', hrd, hag', hx'⟩ :=
      rAssign_execV (dst := dst) (e := .load (.const (224 + idx))) hst (by simp [RTerm.depth])
        (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hst.memRead_le _⟩)
    refine ⟨st', hb', hm'.trans hm, hi', ho', ?_, hag', hx'.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
    rw [hrd, RTerm.eval, RTerm.eval, hm, hmem idx (by omega), List.getD_eq_getElem xs 0 (by omega)]
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr8_1, hag1, hx1⟩ := hload 8 0 s hs rfl (by omega)
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr3_2, hag2, hx2⟩ := hload 3 1 s1 hb1 hm1 (by omega)
  obtain ⟨s3, hb3, hm3, hi3, ho3, hr4_3, hag3, hx3⟩ := hload 4 2 s2 hb2 hm2 (by omega)
  obtain ⟨s4, hb4, hm4, hi4, ho4, hr5_4, hag4, hx4⟩ := hload 5 3 s3 hb3 hm3 (by omega)
  obtain ⟨s5, hb5, hm5, hi5, ho5, hr6_5, hag5, hx5⟩ := hload 6 6 s4 hb4 hm4 (by omega)
  obtain ⟨s6, hb6, hm6, hi6, ho6, hr7_6, hag6, hx6⟩ := hload 7 7 s5 hb5 hm5 (by omega)
  obtain ⟨s7, hb7, hm7, hi7, ho7, hr9_7, hag7, hx7⟩ := hload 9 8 s6 hb6 hm6 (by omega)
  have hs7_1 : s7.regs (uReg 1) = xs.length := by
    rw [hag7 1 (by decide), hag6 1 (by decide), hag5 1 (by decide), hag4 1 (by decide),
      hag3 1 (by decide), hag2 1 (by decide), hag1 1 (by decide), hr1]
  obtain ⟨s8, hb8, hm8, hi8, ho8, hr19_8, hag8, hx8⟩ :=
    rAssign_execV (dst := 19) (e := .add (.const 224) (.reg 1)) hb7 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs7_1, max_le_iff]; and_intros <;> omega)
  have h8_0 : s8.regs (uReg 0) = budget := by
    rw [hag8 0 (by decide), hag7 0 (by decide), hag6 0 (by decide), hag5 0 (by decide),
      hag4 0 (by decide), hag3 0 (by decide), hag2 0 (by decide), hag1 0 (by decide), hr0]
  have h8_1 : s8.regs (uReg 1) = xs.length := by rw [hag8 1 (by decide), hs7_1]
  have h8_2 : s8.regs (uReg 2) = if True then 1 else 0 := by
    rw [hag8 2 (by decide), hag7 2 (by decide), hag6 2 (by decide), hag5 2 (by decide),
      hag4 2 (by decide), hag3 2 (by decide), hag2 2 (by decide), hag1 2 (by decide), hr2]; rfl
  have h8_8 : s8.regs (uReg 8) = nS := by
    rw [hag8 8 (by decide), hag7 8 (by decide), hag6 8 (by decide), hag5 8 (by decide),
      hag4 8 (by decide), hag3 8 (by decide), hag2 8 (by decide), hr8_1]
  have h8_3 : s8.regs (uReg 3) = q := by
    rw [hag8 3 (by decide), hag7 3 (by decide), hag6 3 (by decide), hag5 3 (by decide),
      hag4 3 (by decide), hag3 3 (by decide), hr3_2]
  have h8_4 : s8.regs (uReg 4) = t := by
    rw [hag8 4 (by decide), hag7 4 (by decide), hag6 4 (by decide), hag5 4 (by decide), hag4 4 (by decide), hr4_3]
  have h8_5 : s8.regs (uReg 5) = h := by
    rw [hag8 5 (by decide), hag7 5 (by decide), hag6 5 (by decide), hag5 5 (by decide), hr5_4]
  have h8_6 : s8.regs (uReg 6) = N := by rw [hag8 6 (by decide), hag7 6 (by decide), hag6 6 (by decide), hr6_5]
  have h8_7 : s8.regs (uReg 7) = numWires := by rw [hag8 7 (by decide), hag7 7 (by decide), hr7_6]
  have h8_9 : s8.regs (uReg 9) = numSites := by rw [hag8 9 (by decide), hr9_7]
  have h8_19 : s8.regs (uReg 19) = 224 + xs.length := by rw [hr19_8, RTerm.eval, RTerm.eval, RTerm.eval, hs7_1]
  have hnz_const : ∀ (c v : ℕ) (rVal : UReg) (P : Prop) [Decidable P] (st : RAMState 32),
      ValBounded st V M → c ≤ V → st.regs (uReg rVal) = v → st.regs (uReg 2) = (if P then 1 else 0) →
      ∃ st' : RAMState 32, ValBounded st' V M ∧
        st'.mem = st.mem ∧ st'.inp = st.inp ∧ st'.out = st.out ∧
        st'.regs (uReg 2) = (if P ∧ c < v then 1 else 0) ∧
        (∀ r : UReg, r ≠ 2 → st'.regs (uReg r) = st.regs (uReg r)) ∧
        ExecV (rAssertNz 2 (.lt (.const c) (.reg rVal))) st st' 6 V M := by
    intro c v rVal P _ st hst hc hrv hr2s
    obtain ⟨st', hb', hm', hi', ho', hr2', hag', hx'⟩ :=
      rAssertNz_execV (rOk := 2) (cond := .lt (.const c) (.reg rVal)) hst (by simp [RTerm.depth])
        (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hc, hst.1 _⟩, ?_⟩; split_ifs <;> omega)
    refine ⟨st', hb', hm', hi', ho', ?_, hag', hx'.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
    rw [hr2']; simp only [RTerm.eval, hrv]; exact rAssertBool_chain _ hr2s
  have hz_reg : ∀ (v : ℕ) (rVal : UReg) (P : Prop) [Decidable P] (st : RAMState 32),
      ValBounded st V M → st.regs (uReg 0) = budget → st.regs (uReg rVal) = v →
      st.regs (uReg 2) = (if P then 1 else 0) →
      ∃ st' : RAMState 32, ValBounded st' V M ∧
        st'.mem = st.mem ∧ st'.inp = st.inp ∧ st'.out = st.out ∧
        st'.regs (uReg 2) = (if P ∧ v ≤ budget then 1 else 0) ∧
        (∀ r : UReg, r ≠ 2 → st'.regs (uReg r) = st.regs (uReg r)) ∧
        ExecV (rAssertZero 2 (.lt (.reg 0) (.reg rVal))) st st' 6 V M := by
    intro v rVal P _ st hst h0 hrv hr2s
    obtain ⟨st', hb', hm', hi', ho', hr2', hag', hx'⟩ :=
      rAssertZero_execV (rOk := 2) (cond := .lt (.reg 0) (.reg rVal)) hst (by simp [RTerm.depth])
        (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hst.1 _, hst.1 _⟩, ?_⟩; split_ifs <;> omega)
    refine ⟨st', hb', hm', hi', ho', ?_, hag', hx'.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
    rw [hr2']; simp only [RTerm.eval, h0, hrv]; exact rAssertZeroLt_chain _ _ hr2s
  obtain ⟨a1, hba1, hma1, hia1, hoa1, ha1_2, haga1, hxa1⟩ := hnz_const 0 nS 8 _ s8 hb8 (by omega) h8_8 h8_2
  obtain ⟨a2, hba2, hma2, hia2, hoa2, ha2_2, haga2, hxa2⟩ := hnz_const 11 q 3 _ a1 hba1 (by omega) (by rw [haga1 3 (by decide), h8_3]) ha1_2
  obtain ⟨a3, hba3, hma3, hia3, hoa3, ha3_2, haga3, hxa3⟩ := hnz_const 11 t 4 _ a2 hba2 (by omega) (by rw [haga2 4 (by decide), haga1 4 (by decide), h8_4]) ha2_2
  have ha3_k : ∀ r : UReg, r ≠ 2 → a3.regs (uReg r) = s8.regs (uReg r) := fun r hr => by rw [haga3 r hr, haga2 r hr, haga1 r hr]
  obtain ⟨a4, hba4, hma4, hia4, hoa4, ha4_2, haga4, hxa4⟩ := hz_reg nS 8 _ a3 hba3 (by rw [ha3_k 0 (by decide), h8_0]) (by rw [ha3_k 8 (by decide), h8_8]) ha3_2
  obtain ⟨a5, hba5, hma5, hia5, hoa5, ha5_2, haga5, hxa5⟩ := hz_reg q 3 _ a4 hba4 (by rw [haga4 0 (by decide), ha3_k 0 (by decide), h8_0]) (by rw [haga4 3 (by decide), ha3_k 3 (by decide), h8_3]) ha4_2
  obtain ⟨a6, hba6, hma6, hia6, hoa6, ha6_2, haga6, hxa6⟩ := hz_reg t 4 _ a5 hba5 (by rw [haga5 0 (by decide), haga4 0 (by decide), ha3_k 0 (by decide), h8_0]) (by rw [haga5 4 (by decide), haga4 4 (by decide), ha3_k 4 (by decide), h8_4]) ha5_2
  have ha6_k : ∀ r : UReg, r ≠ 2 → a6.regs (uReg r) = s8.regs (uReg r) := fun r hr => by rw [haga6 r hr, haga5 r hr, haga4 r hr, ha3_k r hr]
  obtain ⟨a7, hba7, hma7, hia7, hoa7, ha7_2, haga7, hxa7⟩ := hz_reg N 6 _ a6 hba6 (by rw [ha6_k 0 (by decide), h8_0]) (by rw [ha6_k 6 (by decide), h8_6]) ha6_2
  obtain ⟨a8, hba8, hma8, hia8, hoa8, ha8_2, haga8, hxa8⟩ := hz_reg numWires 7 _ a7 hba7 (by rw [haga7 0 (by decide), ha6_k 0 (by decide), h8_0]) (by rw [haga7 7 (by decide), ha6_k 7 (by decide), h8_7]) ha7_2
  obtain ⟨a9, hba9, hma9, hia9, hoa9, ha9_2, haga9, hxa9⟩ := hz_reg numSites 9 _ a8 hba8 (by rw [haga8 0 (by decide), haga7 0 (by decide), ha6_k 0 (by decide), h8_0]) (by rw [haga8 9 (by decide), haga7 9 (by decide), ha6_k 9 (by decide), h8_9]) ha8_2
  have ha_keep : ∀ r : UReg, r ≠ 2 → a9.regs (uReg r) = s8.regs (uReg r) := fun r hr => by rw [haga9 r hr, haga8 r hr, haga7 r hr, ha6_k r hr]
  refine ⟨a9, hba9,
    by rw [hma9, hma8, hma7, hma6, hma5, hma4, hma3, hma2, hma1, hm8, hm7],
    by rw [hia9, hia8, hia7, hia6, hia5, hia4, hia3, hia2, hia1, hi8, hi7, hi6, hi5, hi4, hi3, hi2, hi1],
    by rw [hoa9, hoa8, hoa7, hoa6, hoa5, hoa4, hoa3, hoa2, hoa1, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1],
    by rw [ha_keep 0 (by decide), h8_0],
    by rw [ha_keep 1 (by decide), h8_1],
    by rw [ha_keep 19 (by decide), h8_19],
    by rw [ha_keep 8 (by decide), h8_8],
    by rw [ha_keep 3 (by decide), h8_3],
    by rw [ha_keep 4 (by decide), h8_4],
    by rw [ha_keep 5 (by decide), h8_5],
    by rw [ha_keep 6 (by decide), h8_6],
    by rw [ha_keep 7 (by decide), h8_7],
    by rw [ha_keep 9 (by decide), h8_9],
    ?_,
    (hx1.seq (hx2.seq (hx3.seq (hx4.seq (hx5.seq (hx6.seq (hx7.seq (hx8.seq
      (hxa1.seq (hxa2.seq (hxa3.seq (hxa4.seq (hxa5.seq (hxa6.seq (hxa7.seq (hxa8.seq hxa9)))))))))))))))).mono
      (by simp [RTerm.steps]) le_rfl le_rfl⟩
  rw [ha9_2]; refine if_congr ?_ rfl rfl
  simp only [true_and, and_assoc]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨by omega, by omega, by omega, h4, h5, h6, h7, h8, h9⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨by omega, by omega, by omega, h4, h5, h6, h7, h8, h9⟩⟩

private lemma rStageCCheckEqs_execV {len nS q t h N numWires V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (h1nS : 1 ≤ nS) (hq12 : 12 ≤ q) (ht12 : 12 ≤ t)
    (hr1 : s.regs (uReg 1) = len) (hr2 : s.regs (uReg 2) = 1)
    (hr3 : s.regs (uReg 3) = q) (hr4 : s.regs (uReg 4) = t) (hr5 : s.regs (uReg 5) = h)
    (hr6 : s.regs (uReg 6) = N) (hr7 : s.regs (uReg 7) = numWires) (hr8 : s.regs (uReg 8) = nS)
    (hV : 3 * h + 2 + 9 + 2 * N + 3 * numWires + nS * (12 * q) + 20 ≤ V) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r ≠ 2 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      s'.regs (uReg 2) = (if (3 * h + 2 ≤ t ∧ N = nS * (12 * q - 11) ∧ len = 9 + 2 * N + 3 * numWires) then 1 else 0) ∧
      ExecV rStageCCheckEqs s s' 45 V M := by
  have h2_0 : s.regs (uReg 2) = if True then 1 else 0 := by rw [hr2]; rfl
  have hq_le : 12 * q ≤ nS * (12 * q) := Nat.le_mul_of_pos_left _ h1nS
  have hnS_le : nS ≤ nS * (12 * q) := Nat.le_mul_of_pos_right _ (by omega)
  have h11_le : nS * (12 * q - 11) ≤ nS * (12 * q) := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr2_1, hag1, hx1⟩ :=
    rAssertZero_execV (rOk := 2) (cond := .lt (.reg 4) (.add (.mul (.const 3) (.reg 5)) (.const 2))) hs
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hr4, hr5, max_le_iff]
          refine ⟨⟨by rw [← hr4]; exact hs.1 _, by and_intros <;> omega⟩, ?_⟩; split_ifs <;> omega)
  have h2_1 : s1.regs (uReg 2) = if True ∧ 3 * h + 2 ≤ t then 1 else 0 := by
    rw [hr2_1]; simp only [RTerm.eval, hr4, hr5]; exact rAssertZeroLt_chain _ _ h2_0
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr2_2, hag2, hx2⟩ :=
    rAssertNz_execV (rOk := 2) (cond := .eq (.reg 6) (.mul (.reg 8) (.sub (.mul (.const 12) (.reg 3)) (.const 11)))) hb1
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hag1 6 (by decide), hag1 8 (by decide), hag1 3 (by decide), hr6, hr8, hr3, max_le_iff]
          refine ⟨⟨by rw [← hr6]; exact hs.1 _, by and_intros <;> omega⟩, ?_⟩; split_ifs <;> omega)
  have h2_2 : s2.regs (uReg 2) = if (True ∧ 3 * h + 2 ≤ t) ∧ N = nS * (12 * q - 11) then 1 else 0 := by
    rw [hr2_2]; simp only [RTerm.eval, hag1 6 (by decide), hag1 8 (by decide), hag1 3 (by decide), hr6, hr8, hr3]
    exact rAssertBool_chain _ h2_1
  have hs2_r : ∀ r : UReg, r ≠ 2 → s2.regs (uReg r) = s.regs (uReg r) := fun r hr => by rw [hag2 r hr, hag1 r hr]
  obtain ⟨s3, hb3, hm3, hi3, ho3, hr2_3, hag3, hx3⟩ :=
    rAssertNz_execV (rOk := 2) (cond := .eq (.reg 1) (.add (.const 9) (.add (.mul (.const 2) (.reg 6)) (.mul (.const 3) (.reg 7))))) hb2
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs2_r 1 (by decide), hs2_r 6 (by decide), hs2_r 7 (by decide), hr1, hr6, hr7, max_le_iff]
          refine ⟨⟨by rw [← hr1]; exact hs.1 _, by and_intros <;> omega⟩, ?_⟩; split_ifs <;> omega)
  refine ⟨s3, hb3, hm3.trans (hm2.trans hm1), hi3.trans (hi2.trans hi1), ho3.trans (ho2.trans ho1),
    fun r hr => by rw [hag3 r hr, hs2_r r hr], ?_,
    (hx1.seq (hx2.seq hx3)).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩
  rw [hr2_3]; simp only [RTerm.eval, hs2_r 1 (by decide), hs2_r 6 (by decide), hs2_r 7 (by decide), hr1, hr6, hr7]
  rw [rAssertBool_chain _ h2_2]
  refine if_congr ?_ rfl rfl
  simp only [true_and, and_assoc]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, by omega⟩, fun ⟨a, b, c⟩ => ⟨a, b, by omega⟩⟩

private lemma rStageCCheckArrays_execV {budget t h N numWires numSites V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (ht12 : 12 ≤ t) (hh : 3 * h + 2 ≤ t) (hlen : xs.length = 9 + 2 * N + 3 * numWires)
    (hr0 : s.regs (uReg 0) = budget) (hr2 : s.regs (uReg 2) = 1)
    (hr4 : s.regs (uReg 4) = t) (hr5 : s.regs (uReg 5) = h)
    (hr6 : s.regs (uReg 6) = N) (hr7 : s.regs (uReg 7) = numWires) (hr9 : s.regs (uReg 9) = numSites)
    (hV : 233 + 2 * N + 3 * numWires + 2 * budget + N + numWires * (36 * t + 12) + 36 * t + 20 ≤ V)
    (hmem : ∀ j (hj : j < xs.length), memRead s.mem (224 + j) = xs[j]'hj) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 19 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      s'.regs (uReg 2) = (if (
        (∀ j < 2 * N, xs.getD (9 + j) 0 ≤ 2 * budget) ∧
        (∀ w < numWires, xs.getD (9 + 2 * N + 3 * w) 0 < N ∧
                         xs.getD (9 + 2 * N + 3 * w + 1) 0 < N ∧
                         xs.getD (9 + 2 * N + 3 * w + 2) 0 ≤ 2) ∧
        N + ((List.range numWires).map fun w =>
          4 * (8 * t + 2 + wireExtraOfCode h (xs.getD (9 + 2 * N + 3 * w + 2) 0))).sum = numSites) then 1 else 0) ∧
      ExecV rStageCCheckArrays s s' (40 * N + 90 * numWires + 30) V M := by
  let csOk : ℕ → Prop := fun k => ∀ j < k, xs.getD (9 + j) 0 ≤ 2 * budget
  let esOk : ℕ → Prop := fun k => ∀ w < k,
    xs.getD (9 + 2 * N + 3 * w) 0 < N ∧ xs.getD (9 + 2 * N + 3 * w + 1) 0 < N ∧ xs.getD (9 + 2 * N + 3 * w + 2) 0 ≤ 2
  let expS : ℕ → ℕ := fun k => N + ((List.range k).map fun w =>
    4 * (8 * t + 2 + wireExtraOfCode h (xs.getD (9 + 2 * N + 3 * w + 2) 0))).sum
  have hexpS_le : ∀ k ≤ numWires, expS k ≤ N + k * (36 * t + 12) := by
    intro k hk
    induction k with
    | zero => simp [expS]
    | succ k ih =>
      have hk' := ih (by omega)
      dsimp only [expS] at hk' ⊢
      rw [List.range_succ, List.map_append, List.sum_append]
      have hw : wireExtraOfCode h (xs.getD (9 + 2 * N + 3 * k + 2) 0) ≤ t := by
        unfold wireExtraOfCode; split_ifs <;> omega
      rw [Nat.add_mul, one_mul]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have hkeep_ne : ∀ r : UReg, (r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 9 ∨ r = 19) →
      r ≠ 2 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 17 := fun r hr => by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  -- Loop 1: center coordinate bounds
  obtain ⟨s1, hb1, ⟨hm1, hi1, ho1, _, _, hr2_1, hP1⟩, hx1⟩ :=
    rFor_execV (i := 10) (limReg := 11) (lim := .mul (.const 2) (.reg 6)) (N := 2 * N) (K := 16) (by decide) hs (by omega)
      (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, RTerm.eval, hr6, max_le_iff]; and_intros <;> omega)
      (by simp [RTerm.eval, hr6])
      (inv := fun k st =>
        st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧ st.regs (uReg 10) = k ∧ st.regs (uReg 11) = 2 * N ∧
        st.regs (uReg 2) = (if csOk k then 1 else 0) ∧
        (∀ r : UReg, (r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 9 ∨ r = 19) → st.regs (uReg r) = s.regs (uReg r)))
      (fun s0 _ hm0 hi0 ho0 h11 h10 hrest0 =>
        ⟨hm0, hi0, ho0, h10, h11, by rw [hrest0 2 (by decide) (by decide), hr2]; simp [csOk],
         fun r hr => hrest0 r (hkeep_ne r hr).2.1 (hkeep_ne r hr).2.2.1⟩)
      (fun j st hj hst ⟨hmst, hist, host, hst10, hst11, hst2, hstP⟩ => by
        refine ⟨hst10, hst11, ?_⟩
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hr12_1, hagt1, hext1⟩ :=
          rAssign_execV (dst := 12) (e := .load (.add (.const 233) (.reg 10))) hst (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst10, max_le_iff]; exact ⟨by and_intros <;> omega, hst.memRead_le _⟩)
        have hr12_1' : t1.regs (uReg 12) = xs.getD (9 + j) 0 := by
          rw [hr12_1, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, hst10, hmst]
          rw [show 233 + j = 224 + (9 + j) by omega, hmem (9 + j) (by omega), List.getD_eq_getElem xs 0 (by omega)]
        have ht1_0 : t1.regs (uReg 0) = budget := by rw [hagt1 0 (by decide), hstP 0 (by simp), hr0]
        obtain ⟨t2, hbt2, hmt2, hit2, hot2, hr2_2, hagt2, hext2⟩ :=
          rAssertZero_execV (rOk := 2) (cond := .lt (.mul (.const 2) (.reg 0)) (.reg 12)) hbt1 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht1_0, max_le_iff]
                refine ⟨⟨by and_intros <;> omega, hbt1.1 _⟩, ?_⟩; split_ifs <;> omega)
        have h2_2 : t2.regs (uReg 2) = if csOk (j + 1) then 1 else 0 := by
          rw [hr2_2]; simp only [RTerm.eval, ht1_0, hr12_1']
          rw [rAssertZeroLt_chain _ _ (by rw [hagt1 2 (by decide), hst2])]
          refine if_congr ⟨fun ⟨h1, h2⟩ k hk =>
              if hlt : k < j then h1 k hlt else by have : k = j := (by omega); subst this; exact h2,
            fun h => ⟨fun k hk => h k (by omega), h j (by omega)⟩⟩ rfl rfl
        refine ⟨t2, hbt2,
          by rw [hagt2 10 (by decide), hagt1 10 (by decide), hst10],
          by rw [hagt2 11 (by decide), hagt1 11 (by decide), hst11],
          (hext1.seq hext2).mono (by simp [RTerm.steps]) le_rfl le_rfl,
          fun stN hmN hiN hoN hr10N hagN =>
            ⟨hmN.trans (hmt2.trans (hmt1.trans hmst)), hiN.trans (hit2.trans (hit1.trans hist)),
             hoN.trans (hot2.trans (hot1.trans host)), hr10N,
             by rw [hagN 11 (by decide), hagt2 11 (by decide), hagt1 11 (by decide), hst11],
             by rw [hagN 2 (by decide), h2_2],
             fun r hr => by
               have hn := hkeep_ne r hr
               rw [hagN r hn.2.1, hagt2 r hn.1, hagt1 r hn.2.2.2.1, hstP r hr]⟩⟩)
  -- Init expSites := N
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr12_2, hag2, hx2⟩ :=
    rAssign_execV (dst := 12) (e := .reg 6) hb1 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hb1.1 _)
  have hr12_2' : s2.regs (uReg 12) = expS 0 := by rw [hr12_2, RTerm.eval, hP1 6 (by simp), hr6]; simp [expS]
  -- Loop 2: edge bounds & expected site sum
  obtain ⟨s3, hb3, ⟨hm3, hi3, ho3, _, _, hr2_3, hr12_3, hP3⟩, hx3⟩ :=
    rFor_execV (i := 10) (limReg := 11) (lim := .reg 7) (N := numWires) (K := 85) (by decide) hb2 (by omega)
      (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hb2.1 _)
      (by rw [RTerm.eval, hag2 7 (by decide), hP1 7 (by simp), hr7])
      (inv := fun k st =>
        st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧ st.regs (uReg 10) = k ∧ st.regs (uReg 11) = numWires ∧
        st.regs (uReg 2) = (if csOk (2 * N) ∧ esOk k then 1 else 0) ∧
        st.regs (uReg 12) = expS k ∧
        (∀ r : UReg, (r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 9 ∨ r = 19) → st.regs (uReg r) = s.regs (uReg r)))
      (fun s0 _ hm0 hi0 ho0 h11 h10 hrest0 =>
        ⟨hm0.trans (hm2.trans hm1), hi0.trans (hi2.trans hi1), ho0.trans (ho2.trans ho1), h10, h11,
         by rw [hrest0 2 (by decide) (by decide), hag2 2 (by decide), hr2_1]; simp [esOk],
         by rw [hrest0 12 (by decide) (by decide), hr12_2'],
         fun r hr => by have hn := hkeep_ne r hr; rw [hrest0 r hn.2.1 hn.2.2.1, hag2 r hn.2.2.2.1, hP1 r hr]⟩)
      (fun w st hw hst ⟨hmst, hist, host, hst10, hst11, hst2, hst12, hstP⟩ => by
        refine ⟨hst10, hst11, ?_⟩
        have hst4 : st.regs (uReg 4) = t := by rw [hstP 4 (by simp), hr4]
        have hst5 : st.regs (uReg 5) = h := by rw [hstP 5 (by simp), hr5]
        have hst6 : st.regs (uReg 6) = N := by rw [hstP 6 (by simp), hr6]
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hr13_1, hagt1, hext1⟩ :=
          rAssign_execV (dst := 13) (e := .add (.const 233) (.add (.mul (.const 2) (.reg 6)) (.mul (.const 3) (.reg 10))))
            hst (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst6, hst10, max_le_iff]; and_intros <;> omega)
        have hr13_1' : t1.regs (uReg 13) = 233 + 2 * N + 3 * w := by rw [hr13_1]; simp only [RTerm.eval, hst6, hst10]; omega
        obtain ⟨t2, hbt2, hmt2, hit2, hot2, hr14_2, hagt2, hext2⟩ :=
          rAssign_execV (dst := 14) (e := .load (.reg 13)) hbt1 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨hbt1.1 _, hbt1.memRead_le _⟩)
        have hr14_2' : t2.regs (uReg 14) = xs.getD (9 + 2 * N + 3 * w) 0 := by
          rw [hr14_2, RTerm.eval, RTerm.eval, hmt1, hmst, hr13_1']
          rw [show 233 + 2 * N + 3 * w = 224 + (9 + 2 * N + 3 * w) by omega, hmem _ (by omega), List.getD_eq_getElem xs 0 (by omega)]
        have ht2_13 : t2.regs (uReg 13) = 233 + 2 * N + 3 * w := by rw [hagt2 13 (by decide), hr13_1']
        obtain ⟨t3, hbt3, hmt3, hit3, hot3, hr15_3, hagt3, hext3⟩ :=
          rAssign_execV (dst := 15) (e := .load (.add (.reg 13) (.const 1))) hbt2 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht2_13, max_le_iff]; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hbt2.memRead_le _⟩)
        have hr15_3' : t3.regs (uReg 15) = xs.getD (9 + 2 * N + 3 * w + 1) 0 := by
          rw [hr15_3, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, hmt2, hmt1, hmst, ht2_13]
          rw [show 233 + 2 * N + 3 * w + 1 = 224 + (9 + 2 * N + 3 * w + 1) by omega, hmem _ (by omega), List.getD_eq_getElem xs 0 (by omega)]
        have ht3_13 : t3.regs (uReg 13) = 233 + 2 * N + 3 * w := by rw [hagt3 13 (by decide), ht2_13]
        obtain ⟨t4, hbt4, hmt4, hit4, hot4, hr16_4, hagt4, hext4⟩ :=
          rAssign_execV (dst := 16) (e := .load (.add (.reg 13) (.const 2))) hbt3 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht3_13, max_le_iff]; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hbt3.memRead_le _⟩)
        have hr16_4' : t4.regs (uReg 16) = xs.getD (9 + 2 * N + 3 * w + 2) 0 := by
          rw [hr16_4, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, hmt3, hmt2, hmt1, hmst, ht3_13]
          rw [show 233 + 2 * N + 3 * w + 2 = 224 + (9 + 2 * N + 3 * w + 2) by omega, hmem _ (by omega), List.getD_eq_getElem xs 0 (by omega)]
        have ht4_O : ∀ r : UReg, r ≠ 13 → r ≠ 14 → r ≠ 15 → r ≠ 16 → t4.regs (uReg r) = st.regs (uReg r) :=
          fun r h13 h14 h15 h16 => by rw [hagt4 r h16, hagt3 r h15, hagt2 r h14, hagt1 r h13]
        have ht4_6 : t4.regs (uReg 6) = N := by rw [ht4_O 6 (by decide) (by decide) (by decide) (by decide), hst6]
        have ht4_14 : t4.regs (uReg 14) = xs.getD (9 + 2 * N + 3 * w) 0 := by rw [hagt4 14 (by decide), hagt3 14 (by decide), hr14_2']
        have ht4_15 : t4.regs (uReg 15) = xs.getD (9 + 2 * N + 3 * w + 1) 0 := by rw [hagt4 15 (by decide), hr15_3']
        obtain ⟨t5, hbt5, hmt5, hit5, hot5, hr2_5, hagt5, hext5⟩ :=
          rAssertNz_execV (rOk := 2) (cond := .lt (.reg 14) (.reg 6)) hbt4 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hbt4.1 _, hbt4.1 _⟩, ?_⟩; split_ifs <;> omega)
        have h2_5 : t5.regs (uReg 2) = if (csOk (2 * N) ∧ esOk w) ∧ xs.getD (9 + 2 * N + 3 * w) 0 < N then 1 else 0 := by
          rw [hr2_5]; simp only [RTerm.eval, ht4_14, ht4_6]
          exact rAssertBool_chain _ (by rw [ht4_O 2 (by decide) (by decide) (by decide) (by decide), hst2])
        obtain ⟨t6, hbt6, hmt6, hit6, hot6, hr2_6, hagt6, hext6⟩ :=
          rAssertNz_execV (rOk := 2) (cond := .lt (.reg 15) (.reg 6)) hbt5 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hbt5.1 _, hbt5.1 _⟩, ?_⟩; split_ifs <;> omega)
        have h2_6 : t6.regs (uReg 2) = if ((csOk (2 * N) ∧ esOk w) ∧ xs.getD (9 + 2 * N + 3 * w) 0 < N) ∧
            xs.getD (9 + 2 * N + 3 * w + 1) 0 < N then 1 else 0 := by
          rw [hr2_6]; simp only [RTerm.eval, hagt5 15 (by decide), hagt5 6 (by decide), ht4_15, ht4_6]
          exact rAssertBool_chain _ h2_5
        obtain ⟨t7, hbt7, hmt7, hit7, hot7, hr2_7, hagt7, hext7⟩ :=
          rAssertZero_execV (rOk := 2) (cond := .lt (.const 2) (.reg 16)) hbt6 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨by omega, hbt6.1 _⟩, ?_⟩; split_ifs <;> omega)
        have h2_7 : t7.regs (uReg 2) = if csOk (2 * N) ∧ esOk (w + 1) then 1 else 0 := by
          rw [hr2_7]; simp only [RTerm.eval, hagt6 16 (by decide), hagt5 16 (by decide), hr16_4']
          rw [rAssertZeroLt_chain _ _ h2_6]
          refine if_congr ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨h1, fun w' hw' =>
              if hlt : w' < w then h2 w' hlt else by have : w' = w := (by omega); subst this; exact ⟨h3, h4, h5⟩⟩,
            fun ⟨h1, h2⟩ => ⟨⟨⟨⟨h1, fun w' hw' => h2 w' (by omega)⟩, (h2 w (by omega)).1⟩, (h2 w (by omega)).2.1⟩, (h2 w (by omega)).2.2⟩⟩ rfl rfl
        have ht7_O : ∀ r : UReg, r ≠ 2 → r ≠ 13 → r ≠ 14 → r ≠ 15 → r ≠ 16 → t7.regs (uReg r) = st.regs (uReg r) :=
          fun r h2 h13 h14 h15 h16 => by rw [hagt7 r h2, hagt6 r h2, hagt5 r h2, ht4_O r h13 h14 h15 h16]
        have ht7_16 : t7.regs (uReg 16) = xs.getD (9 + 2 * N + 3 * w + 2) 0 := by
          rw [hagt7 16 (by decide), hagt6 16 (by decide), hagt5 16 (by decide), hr16_4']
        have ht7_5 : t7.regs (uReg 5) = h := by rw [ht7_O 5 (by decide) (by decide) (by decide) (by decide) (by decide), hst5]
        -- Compute `r17 := wireExtraOfCode h (reg 16)`
        let Q8 : RAMState 32 → Prop := fun z =>
          z.mem = t7.mem ∧ z.inp = t7.inp ∧ z.out = t7.out ∧
          z.regs (uReg 17) = wireExtraOfCode h (xs.getD (9 + 2 * N + 3 * w + 2) 0) ∧
          (∀ r : UReg, r ≠ 17 → z.regs (uReg r) = t7.regs (uReg r))
        obtain ⟨t8, hbt8, hQ8, hext8⟩ :=
          rIfNz_execV (cond := .eq (.reg 16) (.const 0)) (K := 16) hbt7 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hbt7.1 _, by omega⟩, ?_⟩; split_ifs <;> omega) (P := Q8)
            (fun h0_nz u0 hbu0 hmu0 hiu0 hou0 hagu0 => by
              have h0 : xs.getD (9 + 2 * N + 3 * w + 2) 0 = 0 := by
                simp only [RTerm.eval, ht7_16] at h0_nz; split_ifs at h0_nz with h <;> [exact h; contradiction]
              obtain ⟨u1, hbu1, hmu1, hiu1, hou1, hr17_1, hagu1, hexu1⟩ :=
                rAssign_execV (dst := 17) (e := .const 1) hbu0 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega)
              exact ⟨u1, hbu1, ⟨hmu1.trans hmu0, hiu1.trans hiu0, hou1.trans hou0,
                by rw [hr17_1, RTerm.eval, h0]; rfl,
                fun r hr => by rw [hagu1 r hr, hagu0 (uReg r) r.isLt]⟩, hexu1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
            (fun h0_z u0 hbu0 hmu0 hiu0 hou0 hagu0 => by
              have hn0 : xs.getD (9 + 2 * N + 3 * w + 2) 0 ≠ 0 := by
                simp only [RTerm.eval, ht7_16] at h0_z; intro hc; rw [ite_eq_left hc] at h0_z; exact one_ne_zero h0_z
              have hu0_16 : u0.regs (uReg 16) = xs.getD (9 + 2 * N + 3 * w + 2) 0 := by rw [hagu0 (uReg 16) (by decide), ht7_16]
              obtain ⟨u1, hbu1, hQ1, hexu1⟩ :=
                rIfNz_execV (cond := .eq (.reg 16) (.const 1)) (K := 7) hbu0 (by simp [RTerm.depth])
                  (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hbu0.1 _, by omega⟩, ?_⟩; split_ifs <;> omega) (P := Q8)
                  (fun h1_nz v0 hbv0 hmv0 hiv0 hov0 hagv0 => by
                    have h1 : xs.getD (9 + 2 * N + 3 * w + 2) 0 = 1 := by
                      simp only [RTerm.eval, hu0_16] at h1_nz; split_ifs at h1_nz with h <;> [exact h; contradiction]
                    have hv0_5 : v0.regs (uReg 5) = h := by rw [hagv0 (uReg 5) (by decide), hagu0 (uReg 5) (by decide), ht7_5]
                    obtain ⟨v1, hbv1, hmv1, hiv1, hov1, hr17_1, hagv1, hexv1⟩ :=
                      rAssign_execV (dst := 17) (e := .mul (.const 2) (.reg 5)) hbv0 (by simp [RTerm.depth])
                        (by simp only [RTerm.maxVal, RTerm.eval, hv0_5, max_le_iff]; and_intros <;> omega)
                    exact ⟨v1, hbv1, ⟨hmv1.trans (hmv0.trans hmu0), hiv1.trans (hiv0.trans hiu0), hov1.trans (hov0.trans hou0),
                      by rw [hr17_1, RTerm.eval, RTerm.eval, RTerm.eval, hv0_5, h1]; rfl,
                      fun r hr => by rw [hagv1 r hr, hagv0 (uReg r) r.isLt, hagu0 (uReg r) r.isLt]⟩,
                      hexv1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
                  (fun h1_z v0 hbv0 hmv0 hiv0 hov0 hagv0 => by
                    have hn1 : xs.getD (9 + 2 * N + 3 * w + 2) 0 ≠ 1 := by
                      simp only [RTerm.eval, hu0_16] at h1_z; intro hc; rw [ite_eq_left hc] at h1_z; exact one_ne_zero h1_z
                    have hv0_5 : v0.regs (uReg 5) = h := by rw [hagv0 (uReg 5) (by decide), hagu0 (uReg 5) (by decide), ht7_5]
                    obtain ⟨v1, hbv1, hmv1, hiv1, hov1, hr17_1, hagv1, hexv1⟩ :=
                      rAssign_execV (dst := 17) (e := .mul (.const 3) (.reg 5)) hbv0 (by simp [RTerm.depth])
                        (by simp only [RTerm.maxVal, RTerm.eval, hv0_5, max_le_iff]; and_intros <;> omega)
                    exact ⟨v1, hbv1, ⟨hmv1.trans (hmv0.trans hmu0), hiv1.trans (hiv0.trans hiu0), hov1.trans (hov0.trans hou0),
                      by rw [hr17_1, RTerm.eval, RTerm.eval, RTerm.eval, hv0_5]; simp only [wireExtraOfCode, hn0, hn1, ↓reduceIte],
                      fun r hr => by rw [hagv1 r hr, hagv0 (uReg r) r.isLt, hagu0 (uReg r) r.isLt]⟩,
                      hexv1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
              exact ⟨u1, hbu1, hQ1, hexu1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
        rcases hQ8 with ⟨hmt8, hit8, hot8, hr17_8, ht8_O⟩
        have ht8_4 : t8.regs (uReg 4) = t := by rw [ht8_O 4 (by decide), ht7_O 4 (by decide) (by decide) (by decide) (by decide) (by decide), hst4]
        have ht8_12 : t8.regs (uReg 12) = expS w := by rw [ht8_O 12 (by decide), ht7_O 12 (by decide) (by decide) (by decide) (by decide) (by decide), hst12]
        have hexp_next : expS (w + 1) ≤ V := by
          have h1 := hexpS_le (w + 1) (by omega)
          have h2 : (w + 1) * (36 * t + 12) ≤ numWires * (36 * t + 12) := Nat.mul_le_mul_right _ (by omega)
          omega
        have hexp_eq : expS w + 4 * (8 * t + 2 + wireExtraOfCode h (xs.getD (9 + 2 * N + 3 * w + 2) 0)) = expS (w + 1) := by
          dsimp only [expS]; rw [List.range_succ, List.map_append, List.sum_append]; simp; omega
        have hwe_le : wireExtraOfCode h (xs.getD (9 + 2 * N + 3 * w + 2) 0) ≤ t := by
          unfold wireExtraOfCode; split_ifs <;> omega
        obtain ⟨t9, hbt9, hmt9, hit9, hot9, hr12_9, hagt9, hext9⟩ :=
          rAssign_execV (dst := 12) (e := .add (.reg 12) (.mul (.const 4) (.add (.add (.mul (.const 8) (.reg 4)) (.const 2)) (.reg 17))))
            hbt8 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht8_12, ht8_4, hr17_8, max_le_iff]; and_intros <;> omega)
        have ht9_O : ∀ r : UReg, r ≠ 2 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 → t9.regs (uReg r) = st.regs (uReg r) :=
          fun r h2 h12 h13 h14 h15 h16 h17 => by rw [hagt9 r h12, ht8_O r h17, ht7_O r h2 h13 h14 h15 h16]
        refine ⟨t9, hbt9,
          by rw [ht9_O 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hst10],
          by rw [ht9_O 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hst11],
          (hext1.seq (hext2.seq (hext3.seq (hext4.seq (hext5.seq (hext6.seq (hext7.seq (hext8.seq hext9)))))))).mono
            (by simp [RTerm.steps]) le_rfl le_rfl,
          fun stN hmN hiN hoN hr10N hagN =>
            ⟨hmN.trans (hmt9.trans (hmt8.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hmst))))))))),
             hiN.trans (hit9.trans (hit8.trans (hit7.trans (hit6.trans (hit5.trans (hit4.trans (hit3.trans (hit2.trans (hit1.trans hist))))))))),
             hoN.trans (hot9.trans (hot8.trans (hot7.trans (hot6.trans (hot5.trans (hot4.trans (hot3.trans (hot2.trans (hot1.trans host))))))))),
             hr10N,
             by rw [hagN 11 (by decide), ht9_O 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hst11],
             by rw [hagN 2 (by decide), hagt9 2 (by decide), ht8_O 2 (by decide), h2_7],
             by rw [hagN 12 (by decide), hr12_9]; simp only [RTerm.eval, ht8_12, ht8_4, hr17_8]; exact hexp_eq,
             fun r hr => by
               have hn := hkeep_ne r hr
               rw [hagN r hn.2.1, ht9_O r hn.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2.1 hn.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.2, hstP r hr]⟩⟩)
  -- Final check: `expSites = numSites`
  obtain ⟨s4, hb4, hm4, hi4, ho4, hr2_4, hag4, hx4⟩ :=
    rAssertNz_execV (rOk := 2) (cond := .eq (.reg 12) (.reg 9)) hb3 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hb3.1 _, hb3.1 _⟩, ?_⟩; split_ifs <;> omega)
  refine ⟨s4, hb4, hm4.trans hm3, hi4.trans hi3, ho4.trans ho3,
    fun r hr => by
      have h2 : r ≠ 2 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hr' : r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 9 ∨ r = 19 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [hag4 r h2, hP3 r hr'],
    ?_,
    (hx1.seq (hx2.seq (hx3.seq hx4))).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩
  rw [hr2_4]; simp only [RTerm.eval, hr12_3, hP3 9 (by simp), hr9]
  rw [rAssertBool_chain _ hr2_3]
  refine if_congr ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩ rfl rfl

private lemma nat_le_sq (n : ℕ) : n ≤ n ^ 2 := by
  rcases n with _ | n'
  · simp
  · calc n' + 1 = (n' + 1) * 1 := by ring
      _ ≤ (n' + 1) * (n' + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (n' + 1) ^ 2 := by ring

private lemma rStageCValidate_execV {L budget V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (hbud : budget ≤ L) (hxs_L : xs.length ≤ L)
    (hxs_lt : ∀ x ∈ xs, x < 2 ^ (L / 2))
    (hV : 2 ^ (L + 1) + 100 * L ^ 2 + 500 ≤ V)
    (hr0 : s.regs (uReg 0) = budget) (hr1 : s.regs (uReg 1) = xs.length) (hr2 : s.regs (uReg 2) = 1)
    (hmem : ∀ j (hj : j < xs.length), memRead s.mem (224 + j) = xs[j]'hj) :
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out ∧
      (if stageCOkProp budget xs then
        s'.regs (uReg 2) = 1 ∧ s'.regs (uReg 0) = budget ∧ s'.regs (uReg 1) = xs.length ∧
        s'.regs (uReg 19) = 224 + xs.length ∧
        s'.regs (uReg 3) = xs.getD 1 0 ∧ s'.regs (uReg 4) = xs.getD 2 0 ∧
        s'.regs (uReg 5) = xs.getD 3 0 ∧ s'.regs (uReg 6) = xs.getD 6 0 ∧ s'.regs (uReg 7) = xs.getD 7 0
       else s'.regs (uReg 2) = 0) ∧
      ExecV rStageCValidate s s' (140 * L + 220) V M := by
  let P : RAMState 32 → Prop := fun st =>
    st.mem = s.mem ∧ st.inp = s.inp ∧ st.out = s.out ∧
    if stageCOkProp budget xs then
      st.regs (uReg 2) = 1 ∧ st.regs (uReg 0) = budget ∧ st.regs (uReg 1) = xs.length ∧
      st.regs (uReg 19) = 224 + xs.length ∧
      st.regs (uReg 3) = xs.getD 1 0 ∧ st.regs (uReg 4) = xs.getD 2 0 ∧
      st.regs (uReg 5) = xs.getD 3 0 ∧ st.regs (uReg 6) = xs.getD 6 0 ∧ st.regs (uReg 7) = xs.getD 7 0
    else st.regs (uReg 2) = 0
  have hV_poly : 100 * L ^ 2 + 500 ≤ V := le_trans (by rw [Nat.add_assoc]; exact Nat.le_add_left _ _) hV
  have hV_pow : 2 ^ (L + 1) ≤ V := le_trans (by rw [Nat.add_assoc]; exact Nat.le_add_right _ _) hV
  have hL_sq : L ≤ L ^ 2 := nat_le_sq L
  have hlt8_mv : (RTerm.lt (.const 8) (.reg 1)).maxVal s.regs s.mem ≤ V := by
    simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨by omega, hs.1 _⟩, ?_⟩; split_ifs <;> omega
  obtain ⟨sEnd, hbEnd, hPEnd, hxEnd⟩ :=
    rIfNz_execV (cond := .lt (.const 8) (.reg 1)) (K := 140 * L + 210) hs (by simp [RTerm.depth]) hlt8_mv (P := P)
      (fun h9_nz s1 hb1 hm1 hi1 ho1 hag1 => by
        have h9 : 9 ≤ xs.length := by
          simp only [RTerm.eval, hr1] at h9_nz; split_ifs at h9_nz with h <;> [omega; contradiction]
        obtain ⟨s2, hb2, hm2, hi2, ho2, hs2_0, hs2_1, hs2_19, hs2_8, hs2_3, hs2_4, hs2_5, hs2_6, hs2_7, hs2_9, hs2_2, hx2⟩ :=
          rStageCCheckBounds_execV hb1 h9 (by omega)
            (by rw [hag1 (uReg 0) (by decide), hr0]) (by rw [hag1 (uReg 1) (by decide), hr1])
            (by rw [hag1 (uReg 2) (by decide), hr2]) (fun j hj => by rw [hm1]; exact hmem j hj)
        set nS := xs.getD 0 0; set q := xs.getD 1 0; set t := xs.getD 2 0; set h := xs.getD 3 0
        set N := xs.getD 6 0; set numWires := xs.getD 7 0; set numSites := xs.getD 8 0
        have hm2' : s2.mem = s.mem := hm2.trans hm1
        obtain ⟨s3, hb3, hP3, hx3⟩ :=
          rIfNz_execV (cond := .reg 2) (K := 140 * L + 100) hb2 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hb2.1 _) (P := P)
            (fun hb_nz t0 hbt0 hmt0 hit0 hot0 hagt0 => by
              have hB : 1 ≤ nS ∧ 12 ≤ q ∧ 12 ≤ t ∧
                  nS ≤ budget ∧ q ≤ budget ∧ t ≤ budget ∧ N ≤ budget ∧ numWires ≤ budget ∧ numSites ≤ budget := by
                simp only [RTerm.eval, hs2_2] at hb_nz; split_ifs at hb_nz with hb <;> [exact hb; contradiction]
              have hh_lt : h < 2 ^ (L / 2) := by
                dsimp only [h]; rw [List.getD_eq_getElem xs 0 (by omega)]; exact hxs_lt _ (List.getElem_mem _)
              have hpow_le : 4 * 2 ^ (L / 2) ≤ 2 ^ (L + 1) := by
                have h2 : 4 * 2 ^ (L / 2) = 2 ^ (L / 2 + 2) := by rw [pow_add]; ring
                have h4 : 2 ^ (L / 2 + 2) ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              have hL2 : nS * q ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
              have hV_eq : 3 * h + 2 + 9 + 2 * N + 3 * numWires + nS * (12 * q) + 20 ≤ V := by
                have h12 : nS * (12 * q) = 12 * (nS * q) := by ring
                have h3h : 3 * h + 2 ≤ 2 ^ (L + 1) := by omega
                have hrest : 9 + 2 * N + 3 * numWires + 12 * (nS * q) + 20 ≤ 100 * L ^ 2 + 500 := by omega
                have := Nat.add_le_add h3h hrest; omega
              have ht0_r : ∀ r : UReg, t0.regs (uReg r) = s2.regs (uReg r) := fun r => hagt0 (uReg r) r.isLt
              obtain ⟨t1, hbt1, hmt1, hit1, hot1, ht1_O, ht1_2, hext1⟩ :=
                rStageCCheckEqs_execV hbt0 hB.1 hB.2.1 hB.2.2.1
                  (by rw [ht0_r 1, hs2_1]) (by rw [ht0_r 2, hs2_2, ite_eq_left hB])
                  (by rw [ht0_r 3, hs2_3]) (by rw [ht0_r 4, hs2_4]) (by rw [ht0_r 5, hs2_5])
                  (by rw [ht0_r 6, hs2_6]) (by rw [ht0_r 7, hs2_7]) (by rw [ht0_r 8, hs2_8]) hV_eq
              have hmt1' : t1.mem = s.mem := hmt1.trans (hmt0.trans hm2')
              obtain ⟨t2, hbt2, hPt2, hext2⟩ :=
                rIfNz_execV (cond := .reg 2) (K := 140 * L + 45) hbt1 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hbt1.1 _) (P := P)
                  (fun heq_nz u0 hbu0 hmu0 hiu0 hou0 hagu0 => by
                    have hEq : 3 * h + 2 ≤ t ∧ N = nS * (12 * q - 11) ∧ xs.length = 9 + 2 * N + 3 * numWires := by
                      simp only [RTerm.eval, ht1_2] at heq_nz; split_ifs at heq_nz with hc <;> [exact hc; contradiction]
                    have hu0_r : ∀ r : UReg, r ≠ 2 → u0.regs (uReg r) = s2.regs (uReg r) := fun r h2 => by
                      rw [hagu0 (uReg r) r.isLt, ht1_O r h2, ht0_r r]
                    have hwt : numWires * (36 * t + 12) ≤ 36 * L ^ 2 + 12 * L := by
                      have h1 : numWires * t ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
                      have h2 : numWires * (36 * t + 12) = 36 * (numWires * t) + 12 * numWires := by ring
                      omega
                    obtain ⟨u1, hbu1, hmu1, hiu1, hou1, hu1_O, hu1_2, hexu1⟩ :=
                      rStageCCheckArrays_execV hbu0 hB.2.2.1 hEq.1 hEq.2.2
                        (by rw [hu0_r 0 (by decide), hs2_0]) (by rw [hagu0 (uReg 2) (by decide), ht1_2, ite_eq_left hEq])
                        (by rw [hu0_r 4 (by decide), hs2_4]) (by rw [hu0_r 5 (by decide), hs2_5])
                        (by rw [hu0_r 6 (by decide), hs2_6]) (by rw [hu0_r 7 (by decide), hs2_7])
                        (by rw [hu0_r 9 (by decide), hs2_9]) (by omega)
                        (fun j hj => by rw [hmu0, hmt1']; exact hmem j hj)
                    refine ⟨u1, hbu1, ⟨hmu1.trans (hmu0.trans hmt1'),
                      hiu1.trans (hiu0.trans (hit1.trans (hit0.trans (hi2.trans hi1)))),
                      hou1.trans (hou0.trans (hot1.trans (hot0.trans (ho2.trans ho1)))), ?_⟩,
                      hexu1.mono (by omega) le_rfl le_rfl⟩
                    have hiff : stageCOkProp budget xs ↔
                        ((∀ j < 2 * N, xs.getD (9 + j) 0 ≤ 2 * budget) ∧
                         (∀ w < numWires, xs.getD (9 + 2 * N + 3 * w) 0 < N ∧
                           xs.getD (9 + 2 * N + 3 * w + 1) 0 < N ∧ xs.getD (9 + 2 * N + 3 * w + 2) 0 ≤ 2) ∧
                         N + ((List.range numWires).map fun w =>
                           4 * (8 * t + 2 + wireExtraOfCode h (xs.getD (9 + 2 * N + 3 * w + 2) 0))).sum = numSites) := by
                      constructor
                      · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ha, hb, hc⟩; exact ⟨ha, hb, hc⟩
                      · intro ⟨ha, hb, hc⟩
                        exact ⟨h9, hB.1, hB.2.1, hB.2.2.1, hEq.1, hEq.2.1, hEq.2.2,
                          hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2, ha, hb, hc⟩
                    by_cases hok : stageCOkProp budget xs
                    · rw [ite_eq_left hok]
                      refine ⟨by rw [hu1_2, ite_eq_left (hiff.mp hok)],
                        by rw [hu1_O 0 (by simp), hu0_r 0 (by decide), hs2_0],
                        by rw [hu1_O 1 (by simp), hu0_r 1 (by decide), hs2_1],
                        by rw [hu1_O 19 (by simp), hu0_r 19 (by decide), hs2_19],
                        by rw [hu1_O 3 (by simp), hu0_r 3 (by decide), hs2_3],
                        by rw [hu1_O 4 (by simp), hu0_r 4 (by decide), hs2_4],
                        by rw [hu1_O 5 (by simp), hu0_r 5 (by decide), hs2_5],
                        by rw [hu1_O 6 (by simp), hu0_r 6 (by decide), hs2_6],
                        by rw [hu1_O 7 (by simp), hu0_r 7 (by decide), hs2_7]⟩
                    · rw [ite_eq_right hok, hu1_2, ite_eq_right (mt hiff.mpr hok)])
                  (fun heq_z u0 hbu0 hmu0 hiu0 hou0 hagu0 => by
                    have hneq : ¬ (3 * h + 2 ≤ t ∧ N = nS * (12 * q - 11) ∧ xs.length = 9 + 2 * N + 3 * numWires) := by
                      simp only [RTerm.eval, ht1_2] at heq_z; intro hc; rw [ite_eq_left hc] at heq_z; exact one_ne_zero heq_z
                    have hnok : ¬ stageCOkProp budget xs := by
                      rintro ⟨_, _, _, _, hh, hN, hlen, _, _, _, _, _, _, _, _, _⟩; exact hneq ⟨hh, hN, hlen⟩
                    refine ⟨u0, hbu0, ⟨hmu0.trans hmt1', hiu0.trans (hit1.trans (hit0.trans (hi2.trans hi1))),
                      hou0.trans (hot1.trans (hot0.trans (ho2.trans ho1))),
                      by rw [ite_eq_right hnok, hagu0 (uReg 2) (by decide), ht1_2, ite_eq_right hneq]⟩,
                      (ExecV.skip hbu0).mono (by omega) le_rfl le_rfl⟩)
              exact ⟨t2, hbt2, hPt2, (hext1.seq hext2).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩)
            (fun hb_z t0 hbt0 hmt0 hit0 hot0 hagt0 => by
              have hnB : ¬ (1 ≤ nS ∧ 12 ≤ q ∧ 12 ≤ t ∧
                  nS ≤ budget ∧ q ≤ budget ∧ t ≤ budget ∧ N ≤ budget ∧ numWires ≤ budget ∧ numSites ≤ budget) := by
                simp only [RTerm.eval, hs2_2] at hb_z; intro hc; rw [ite_eq_left hc] at hb_z; exact one_ne_zero hb_z
              have hnok : ¬ stageCOkProp budget xs := by
                rintro ⟨_, h1, h2, h3, _, _, _, b1, b2, b3, b4, b5, b6, _, _, _⟩; exact hnB ⟨h1, h2, h3, b1, b2, b3, b4, b5, b6⟩
              refine ⟨t0, hbt0, ⟨hmt0.trans hm2', hit0.trans (hi2.trans hi1), hot0.trans (ho2.trans ho1),
                by rw [ite_eq_right hnok, hagt0 (uReg 2) (by decide), hs2_2, ite_eq_right hnB]⟩,
                (ExecV.skip hbt0).mono (by omega) le_rfl le_rfl⟩)
        exact ⟨s3, hb3, hP3, (hx2.seq hx3).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩)
      (fun h9_z s1 hb1 hm1 hi1 ho1 hag1 => by
        have hlt9 : ¬ 9 ≤ xs.length := by
          simp only [RTerm.eval, hr1] at h9_z; split_ifs at h9_z with h; omega
        have hnok : ¬ stageCOkProp budget xs := fun hok => hlt9 hok.1
        obtain ⟨s2, hb2, hm2, hi2, ho2, hr2_2, _, hx2⟩ :=
          rAssign_execV (dst := 2) (e := .const 0) hb1 (by simp [RTerm.depth]) (by simp [RTerm.maxVal])
        exact ⟨s2, hb2, ⟨hm2.trans hm1, hi2.trans hi1, ho2.trans ho1,
          by rw [ite_eq_right hnok, hr2_2, RTerm.eval]⟩, hx2.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
  exact ⟨sEnd, hbEnd, hPEnd.1, hPEnd.2.1, hPEnd.2.2.1, hPEnd.2.2.2,
    hxEnd.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

/-! #### Phase C2: Copy Header & Flat Edges + Initialize `mem[208..211]` (`rStageCHeaderAndEdges`) -/

private def rStageCHeaderAndEdges : RAMProg 32 :=
  rSeq [
    rFor 8 9 (.const 9) (rStore (.add (.reg 19) (.reg 8)) (.load (.add (.const 224) (.reg 8)))),
    rFor 8 9 (.mul (.const 3) (.reg 7))
      (rStore (.add (.add (.reg 19) (.const 9)) (.reg 8))
              (.load (.add (.add (.const 233) (.mul (.const 2) (.reg 6))) (.reg 8)))),
    rAssign 21 (.add (.add (.reg 19) (.const 9)) (.mul (.const 3) (.reg 7))),
    rAssign 10 (.add (.mul (.const 20) (.reg 4)) (.const 1)),
    rStore (.const 208) (.reg 10),
    rAssign 11 (.add (.mul (.mul (.const 4) (.reg 10)) (.reg 0)) (.const 200)),
    rStore (.const 209) (.reg 11),
    rAssign 12 (.add (.mul (.const 20) (.reg 4)) (.const 50)),
    rStore (.const 210) (.reg 12),
    rStore (.const 211) (.sub (.reg 11) (.mul (.reg 10) (.reg 0)))
  ]

private lemma rStageCHeaderAndEdges_execV {budget t N numWires outBase V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (hlen : xs.length = 9 + 2 * N + 3 * numWires) (hdisj : 224 + xs.length ≤ outBase)
    (hM : outBase + 9 + 3 * numWires < M)
    (hV : outBase + 9 + 3 * numWires + 4 * (20 * t + 1) * budget + 100 * t + 300 ≤ V)
    (hr0 : s.regs (uReg 0) = budget) (hr4 : s.regs (uReg 4) = t)
    (hr6 : s.regs (uReg 6) = N) (hr7 : s.regs (uReg 7) = numWires) (hr19 : s.regs (uReg 19) = outBase)
    (hmem : ∀ j (hj : j < xs.length), memRead s.mem (224 + j) = xs[j]'hj) :
    let hdr := [xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0, xs.getD 4 0, xs.getD 5 0,
                xs.getD 6 0, xs.getD 7 0, xs.getD 8 0]
    let flatE := (List.range (3 * numWires)).map fun j => xs.getD (9 + 2 * N + j) 0
    let S_phys := 20 * t + 1
    let S_big := 4 * S_phys * budget + 200
    let S_loc := 20 * t + 50
    let S_off := S_big - S_phys * budget
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 21) = outBase + 9 + 3 * numWires ∧
      (∀ r : UReg, r.val ≤ 7 ∨ r = 19 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      memRead s'.mem 208 = S_phys ∧ memRead s'.mem 209 = S_big ∧
      memRead s'.mem 210 = S_loc ∧ memRead s'.mem 211 = S_off ∧
      (∀ a (ha : a < (hdr ++ flatE).length), memRead s'.mem (outBase + a) = (hdr ++ flatE)[a]'ha) ∧
      (∀ addr, addr < 208 ∨ (224 ≤ addr ∧ addr < outBase) → memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV rStageCHeaderAndEdges s s' (60 * numWires + 200) V M := by
  intro hdr flatE S_phys S_big S_loc S_off
  have hkeep : ∀ r : UReg, r.val ≤ 7 ∨ r = 19 → r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 21 := fun r hr => by
    rcases hr with h | rfl
    · exact ⟨uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
        uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega)⟩
    · decide
  -- Loop 1: copy 9 header words
  obtain ⟨s1, hb1, ⟨hi1, ho1, _, _, hP1, hH1, hM1⟩, hx1⟩ :=
    rFor_execV (i := 8) (limReg := 9) (lim := .const 9) (N := 9) (K := 10) (by decide) hs (by omega)
      (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega) rfl
      (inv := fun k st =>
        st.inp = s.inp ∧ st.out = s.out ∧ st.regs (uReg 8) = k ∧ st.regs (uReg 9) = 9 ∧
        (∀ r : UReg, r.val ≤ 7 ∨ r = 19 → st.regs (uReg r) = s.regs (uReg r)) ∧
        (∀ j < k, memRead st.mem (outBase + j) = xs.getD j 0) ∧
        (∀ addr < outBase, memRead st.mem addr = memRead s.mem addr))
      (fun s0 _ hm0 hi0 ho0 h9 h8 hrest0 =>
        ⟨hi0, ho0, h8, h9, fun r hr => hrest0 r (hkeep r hr).1 (hkeep r hr).2.1, fun _ h => by omega, fun a _ => by rw [hm0]⟩)
      (fun k st hk hst ⟨hist, host, hst8, hst9, hstP, hstH, hstM⟩ => by
        refine ⟨hst8, hst9, ?_⟩
        have hst19 : st.regs (uReg 19) = outBase := by rw [hstP 19 (Or.inr rfl), hr19]
        obtain ⟨u1, hbu1, hmu1, hiu1, hou1, hagu1, hexu1⟩ :=
          rStore_execV (addr := .add (.reg 19) (.reg 8)) (val := .load (.add (.const 224) (.reg 8))) hst
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst19, hst8, max_le_iff]; and_intros <;> omega)
            (by simp only [RTerm.maxVal, RTerm.eval, hst8, max_le_iff]; exact ⟨by and_intros <;> omega, hst.memRead_le _⟩)
            (by simp only [RTerm.eval, hst19, hst8]; omega)
        have hmu1' : u1.mem = memWrite st.mem (outBase + k) (xs.getD k 0) := by
          rw [hmu1]; simp only [RTerm.eval, hst19, hst8, hstM (224 + k) (by omega), hmem k (by omega)]
          rw [List.getD_eq_getElem xs 0 (show k < xs.length by omega)]
        refine ⟨u1, hbu1, by rw [hagu1 (uReg 8) (by decide), hst8], by rw [hagu1 (uReg 9) (by decide), hst9],
          hexu1.mono (by simp [RTerm.steps]) le_rfl le_rfl,
          fun stN hmN hiN hoN hr8N hagN =>
            ⟨hiN.trans (hiu1.trans hist), hoN.trans (hou1.trans host), hr8N,
             by rw [hagN 9 (by decide), hagu1 (uReg 9) (by decide), hst9],
             fun r hr => by rw [hagN r (hkeep r hr).1, hagu1 (uReg r) r.isLt, hstP r hr],
             fun j hj => by
               rw [hmN, hmu1']
               by_cases hlt : j < k
               · rw [memRead_memWrite_ne _ _ _ _ (by omega)]; exact hstH j hlt
               · have : j = k := (by omega); subst this; rw [memRead_memWrite_self],
             fun a ha => by rw [hmN, hmu1', memRead_memWrite_ne _ _ _ _ (by omega), hstM a ha]⟩⟩)
  -- Loop 2: copy `3 * numWires` flat edge words
  obtain ⟨s2, hb2, ⟨hi2, ho2, _, _, hP2, hE2, hM2⟩, hx2⟩ :=
    rFor_execV (i := 8) (limReg := 9) (lim := .mul (.const 3) (.reg 7)) (N := 3 * numWires) (K := 14) (by decide) hb1 (by omega)
      (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, RTerm.eval, hP1 7 (Or.inl (by decide)), hr7, max_le_iff]; and_intros <;> omega)
      (by simp [RTerm.eval, hP1 7 (Or.inl (by decide)), hr7])
      (inv := fun k st =>
        st.inp = s1.inp ∧ st.out = s1.out ∧ st.regs (uReg 8) = k ∧ st.regs (uReg 9) = 3 * numWires ∧
        (∀ r : UReg, r.val ≤ 7 ∨ r = 19 → st.regs (uReg r) = s.regs (uReg r)) ∧
        (∀ j < k, memRead st.mem (outBase + 9 + j) = xs.getD (9 + 2 * N + j) 0) ∧
        (∀ addr < outBase + 9, memRead st.mem addr = memRead s1.mem addr))
      (fun s0 _ hm0 hi0 ho0 h9 h8 hrest0 =>
        ⟨hi0, ho0, h8, h9, fun r hr => by rw [hrest0 r (hkeep r hr).1 (hkeep r hr).2.1, hP1 r hr],
         fun _ h => by omega, fun a _ => by rw [hm0]⟩)
      (fun k st hk hst ⟨hist, host, hst8, hst9, hstP, hstE, hstM⟩ => by
        refine ⟨hst8, hst9, ?_⟩
        have hst6 : st.regs (uReg 6) = N := by rw [hstP 6 (Or.inl (by decide)), hr6]
        have hst19 : st.regs (uReg 19) = outBase := by rw [hstP 19 (Or.inr rfl), hr19]
        obtain ⟨u1, hbu1, hmu1, hiu1, hou1, hagu1, hexu1⟩ :=
          rStore_execV (addr := .add (.add (.reg 19) (.const 9)) (.reg 8))
            (val := .load (.add (.add (.const 233) (.mul (.const 2) (.reg 6))) (.reg 8))) hst
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst19, hst8, max_le_iff]; and_intros <;> omega)
            (by simp only [RTerm.maxVal, RTerm.eval, hst6, hst8, max_le_iff]; exact ⟨by and_intros <;> omega, hst.memRead_le _⟩)
            (by simp only [RTerm.eval, hst19, hst8]; omega)
        have hmu1' : u1.mem = memWrite st.mem (outBase + 9 + k) (xs.getD (9 + 2 * N + k) 0) := by
          rw [hmu1]; simp only [RTerm.eval, hst19, hst6, hst8]
          rw [hstM (233 + 2 * N + k) (by omega), hM1 (233 + 2 * N + k) (by omega)]
          rw [show 233 + 2 * N + k = 224 + (9 + 2 * N + k) by omega, hmem _ (by omega), List.getD_eq_getElem xs 0 (by omega)]
        refine ⟨u1, hbu1, by rw [hagu1 (uReg 8) (by decide), hst8], by rw [hagu1 (uReg 9) (by decide), hst9],
          hexu1.mono (by simp [RTerm.steps]) le_rfl le_rfl,
          fun stN hmN hiN hoN hr8N hagN =>
            ⟨hiN.trans (hiu1.trans hist), hoN.trans (hou1.trans host), hr8N,
             by rw [hagN 9 (by decide), hagu1 (uReg 9) (by decide), hst9],
             fun r hr => by rw [hagN r (hkeep r hr).1, hagu1 (uReg r) r.isLt, hstP r hr],
             fun j hj => by
               rw [hmN, hmu1']
               by_cases hlt : j < k
               · rw [memRead_memWrite_ne _ _ _ _ (by omega)]; exact hstE j hlt
               · have : j = k := (by omega); subst this; rw [memRead_memWrite_self],
             fun a ha => by rw [hmN, hmu1', memRead_memWrite_ne _ _ _ _ (by omega), hstM a ha]⟩⟩)
  -- Set r21 and store S_phys, S_big, S_loc, S_off in mem[208..211]
  have hs2_19 : s2.regs (uReg 19) = outBase := by rw [hP2 19 (Or.inr rfl), hr19]
  have hs2_7 : s2.regs (uReg 7) = numWires := by rw [hP2 7 (Or.inl (by decide)), hr7]
  obtain ⟨c1, hbc1, hmc1, hic1, hoc1, hrc1_21, hagc1, hexc1⟩ :=
    rAssign_execV (dst := 21) (e := .add (.add (.reg 19) (.const 9)) (.mul (.const 3) (.reg 7))) hb2 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs2_19, hs2_7, max_le_iff]; and_intros <;> omega)
  have hrc1_21' : c1.regs (uReg 21) = outBase + 9 + 3 * numWires := by rw [hrc1_21]; simp [RTerm.eval, hs2_19, hs2_7]
  have hc1_4 : c1.regs (uReg 4) = t := by rw [hagc1 4 (by decide), hP2 4 (Or.inl (by decide)), hr4]
  obtain ⟨c2, hbc2, hmc2, hic2, hoc2, hrc2_10, hagc2, hexc2⟩ :=
    rAssign_execV (dst := 10) (e := .add (.mul (.const 20) (.reg 4)) (.const 1)) hbc1 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hc1_4, max_le_iff]; and_intros <;> omega)
  have hrc2_10' : c2.regs (uReg 10) = S_phys := by rw [hrc2_10]; simp [RTerm.eval, hc1_4, S_phys]
  obtain ⟨c3, hbc3, hmc3, hic3, hoc3, hagc3, hexc3⟩ :=
    rStore_execV (addr := .const 208) (val := .reg 10) hbc2 (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]; omega) (by simp [RTerm.maxVal]; exact hbc2.1 _) (by simp [RTerm.eval]; omega)
  have hc3_10 : c3.regs (uReg 10) = S_phys := by rw [hagc3 (uReg 10) (by decide), hrc2_10']
  have hc3_0 : c3.regs (uReg 0) = budget := by rw [hagc3 (uReg 0) (by decide), hagc2 0 (by decide), hagc1 0 (by decide), hP2 0 (Or.inl (by decide)), hr0]
  have hbud_V : budget ≤ V := by rw [← hc3_0]; exact hbc3.1 _
  have h4S_le : 4 * S_phys ≤ 4 * (20 * t + 1) * budget + 100 * t + 300 := by
    dsimp only [S_phys]; omega
  obtain ⟨c4, hbc4, hmc4, hic4, hoc4, hrc4_11, hagc4, hexc4⟩ :=
    rAssign_execV (dst := 11) (e := .add (.mul (.mul (.const 4) (.reg 10)) (.reg 0)) (.const 200)) hbc3 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hc3_10, hc3_0, max_le_iff]
          and_intros <;> (dsimp only [S_phys] at *; omega))
  have hrc4_11' : c4.regs (uReg 11) = S_big := by rw [hrc4_11]; simp [RTerm.eval, hc3_10, hc3_0, S_big]
  obtain ⟨c5, hbc5, hmc5, hic5, hoc5, hagc5, hexc5⟩ :=
    rStore_execV (addr := .const 209) (val := .reg 11) hbc4 (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]; omega) (by simp [RTerm.maxVal]; exact hbc4.1 _) (by simp [RTerm.eval]; omega)
  have hc5_4 : c5.regs (uReg 4) = t := by
    rw [hagc5 (uReg 4) (by decide), hagc4 4 (by decide), hagc3 (uReg 4) (by decide), hagc2 4 (by decide), hc1_4]
  obtain ⟨c6, hbc6, hmc6, hic6, hoc6, hrc6_12, hagc6, hexc6⟩ :=
    rAssign_execV (dst := 12) (e := .add (.mul (.const 20) (.reg 4)) (.const 50)) hbc5 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hc5_4, max_le_iff]; and_intros <;> omega)
  have hrc6_12' : c6.regs (uReg 12) = S_loc := by rw [hrc6_12]; simp [RTerm.eval, hc5_4, S_loc]
  obtain ⟨c7, hbc7, hmc7, hic7, hoc7, hagc7, hexc7⟩ :=
    rStore_execV (addr := .const 210) (val := .reg 12) hbc6 (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]; omega) (by simp [RTerm.maxVal]; exact hbc6.1 _) (by simp [RTerm.eval]; omega)
  have hc7_11 : c7.regs (uReg 11) = S_big := by
    rw [hagc7 (uReg 11) (by decide), hagc6 11 (by decide), hagc5 (uReg 11) (by decide), hrc4_11']
  have hc7_10 : c7.regs (uReg 10) = S_phys := by
    rw [hagc7 (uReg 10) (by decide), hagc6 10 (by decide), hagc5 (uReg 10) (by decide), hagc4 10 (by decide), hc3_10]
  have hc7_0 : c7.regs (uReg 0) = budget := by
    rw [hagc7 (uReg 0) (by decide), hagc6 0 (by decide), hagc5 (uReg 0) (by decide), hagc4 0 (by decide), hc3_0]
  have hSb_le : S_phys * budget ≤ S_big := by
    dsimp only [S_big]; have : 1 * (S_phys * budget) ≤ 4 * (S_phys * budget) := Nat.mul_le_mul_right _ (by omega)
    have : 4 * S_phys * budget = 4 * (S_phys * budget) := (by ring); omega
  obtain ⟨c8, hbc8, hmc8, hic8, hoc8, hagc8, hexc8⟩ :=
    rStore_execV (addr := .const 211) (val := .sub (.reg 11) (.mul (.reg 10) (.reg 0))) hbc7
      (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]; omega)
      (by simp only [RTerm.maxVal, RTerm.eval, hc7_11, hc7_10, hc7_0, max_le_iff]; and_intros <;> (dsimp only [S_big, S_phys] at *; omega))
      (by simp [RTerm.eval]; omega)
  have hmemF : c8.mem = memWrite (memWrite (memWrite (memWrite s2.mem 208 S_phys) 209 S_big) 210 S_loc) 211 S_off := by
    rw [hmc8, hmc7, hmc6, hmc5, hmc4, hmc3, hmc2, hmc1]
    simp only [RTerm.eval, hrc2_10', hrc4_11', hrc6_12', hc7_11, hc7_10, hc7_0, S_off]
  have hexc_all := hx1.seq (hx2.seq (hexc1.seq (hexc2.seq (hexc3.seq (hexc4.seq (hexc5.seq (hexc6.seq (hexc7.seq hexc8))))))))
  refine ⟨c8, hbc8,
    by rw [hic8, hic7, hic6, hic5, hic4, hic3, hic2, hic1, hi2, hi1],
    by rw [hoc8, hoc7, hoc6, hoc5, hoc4, hoc3, hoc2, hoc1, ho2, ho1],
    by rw [hagc8 (uReg 21) (by decide), hagc7 (uReg 21) (by decide), hagc6 21 (by decide), hagc5 (uReg 21) (by decide),
           hagc4 21 (by decide), hagc3 (uReg 21) (by decide), hagc2 21 (by decide), hrc1_21'],
    fun r hr => by
      have hn := hkeep r hr
      rw [hagc8 (uReg r) r.isLt, hagc7 (uReg r) r.isLt, hagc6 r hn.2.2.2.2.1, hagc5 (uReg r) r.isLt,
        hagc4 r hn.2.2.2.1, hagc3 (uReg r) r.isLt, hagc2 r hn.2.2.1, hagc1 r hn.2.2.2.2.2, hP2 r hr],
    by rw [hmemF, memRead_memWrite_ne _ _ _ _ (by decide), memRead_memWrite_ne _ _ _ _ (by decide),
           memRead_memWrite_ne _ _ _ _ (by decide), memRead_memWrite_self],
    by rw [hmemF, memRead_memWrite_ne _ _ _ _ (by decide), memRead_memWrite_ne _ _ _ _ (by decide), memRead_memWrite_self],
    by rw [hmemF, memRead_memWrite_ne _ _ _ _ (by decide), memRead_memWrite_self],
    by rw [hmemF, memRead_memWrite_self],
    ?_, ?_,
    hexc_all.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩
  · refine memRead_append_slice (fun a ha => ?_) (fun b hb => ?_)
    · have ha9 : a < 9 := ha
      rw [hmemF, memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega),
        memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega),
        hM2 (outBase + a) (by omega), hH1 a ha9]
      interval_cases a <;> rfl
    · have hhl : hdr.length = 9 := rfl
      rw [hhl, hmemF, memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega),
        memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega),
        hE2 b (by simpa [flatE] using hb)]
      simp [flatE]
  · intro addr haddr
    rw [hmemF, memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega),
      memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega),
      hM2 addr (by omega), hM1 addr (by omega)]

/-! #### Phase C3: Center Sites Emitter (`rStageCCenterSites`) -/

private def rStageCCenterSites : RAMProg 32 :=
  rSeq [
    rAssign 10 (.load (.const 208)),
    rAssign 11 (.load (.const 209)),
    rAssign 12 (.load (.const 211)),
    rFor 8 9 (.reg 6) (rSeq [
      rAssign 13 (.load (.add (.const 233) (.mul (.const 2) (.reg 8)))),
      rAssign 14 (.load (.add (.const 234) (.mul (.const 2) (.reg 8)))),
      rAssign 13 (.add (.mul (.reg 10) (.reg 13)) (.reg 12)),
      rAssign 14 (.add (.mul (.reg 10) (.reg 14)) (.reg 12)),
      rShiftToZEnc 11 13 15,
      rShiftToZEnc 11 14 16,
      rStore (.reg 21) (.reg 15),
      rStore (.add (.reg 21) (.const 1)) (.reg 16),
      rAssign 21 (.add (.reg 21) (.const 2))
    ])
  ]

private lemma rStageCCenterSites_execV {budget t N p0 V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (hdisj : 233 + 2 * N ≤ p0)
    (hcs : ∀ j < 2 * N, xs.getD (9 + j) 0 ≤ 2 * budget)
    (hM : p0 + 2 * N < M)
    (hV : p0 + 2 * N + 10 * (20 * t + 1) * budget + 500 ≤ V)
    (hr6 : s.regs (uReg 6) = N) (hr21 : s.regs (uReg 21) = p0)
    (h208 : memRead s.mem 208 = 20 * t + 1)
    (h209 : memRead s.mem 209 = 4 * (20 * t + 1) * budget + 200)
    (h211 : memRead s.mem 211 = 4 * (20 * t + 1) * budget + 200 - (20 * t + 1) * budget)
    (hmem : ∀ j < 2 * N, memRead s.mem (233 + j) = xs.getD (9 + j) 0) :
    let out := emitCenterSitesNat budget t xs N
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 21) = p0 + 2 * N ∧
      (∀ r : UReg, r.val ≤ 7 ∨ r = 19 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      (∀ a (ha : a < out.length), memRead s'.mem (p0 + a) = out[a]'ha) ∧
      (∀ addr < p0, memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV rStageCCenterSites s s' (75 * N + 25) V M := by
  intro out
  set S_phys := 20 * t + 1
  set S_big := 4 * S_phys * budget + 200
  set S_off := S_big - S_phys * budget
  have hkeep : ∀ r : UReg, r.val ≤ 7 ∨ r = 19 →
      r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 21 := fun r hr => by
    rcases hr with h | rfl
    · exact ⟨uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
        uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
        uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega)⟩
    · decide
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr10_1, hag1, hx1⟩ :=
    rAssign_execV (dst := 10) (e := .load (.const 208)) hs (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hs.memRead_le _⟩)
  have hr10_1' : s1.regs (uReg 10) = S_phys := by rw [hr10_1, RTerm.eval, RTerm.eval, h208]
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr11_2, hag2, hx2⟩ :=
    rAssign_execV (dst := 11) (e := .load (.const 209)) hb1 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hb1.memRead_le _⟩)
  have hr11_2' : s2.regs (uReg 11) = S_big := by rw [hr11_2, RTerm.eval, RTerm.eval, hm1, h209]
  obtain ⟨s3, hb3, hm3, hi3, ho3, hr12_3, hag3, hx3⟩ :=
    rAssign_execV (dst := 12) (e := .load (.const 211)) hb2 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hb2.memRead_le _⟩)
  have hr12_3' : s3.regs (uReg 12) = S_off := by rw [hr12_3, RTerm.eval, RTerm.eval, hm2, hm1, h211]
  have hs3_mem : s3.mem = s.mem := by rw [hm3, hm2, hm1]
  have hs3_10 : s3.regs (uReg 10) = S_phys := by rw [hag3 10 (by decide), hag2 10 (by decide), hr10_1']
  have hs3_11 : s3.regs (uReg 11) = S_big := by rw [hag3 11 (by decide), hr11_2']
  have hs3_O : ∀ r : UReg, r ≠ 10 → r ≠ 11 → r ≠ 12 → s3.regs (uReg r) = s.regs (uReg r) :=
    fun r h10 h11 h12 => by rw [hag3 r h12, hag2 r h11, hag1 r h10]
  let cPref : ℕ → List ℕ := fun k => (List.range k).flatMap fun c =>
    [shiftToZEnc S_big (S_phys * xs.getD (9 + 2 * c) 0 + S_off), shiftToZEnc S_big (S_phys * xs.getD (9 + 2 * c + 1) 0 + S_off)]
  have hcLen : ∀ k, (cPref k).length = 2 * k := fun k => by dsimp only [cPref]; rw [flatMap_pair_len, List.length_range]
  obtain ⟨sEnd, hbEnd, ⟨hiE, hoE, _, _, hr21E, hPE, hWE, hME⟩, hxEnd⟩ :=
    rFor_execV (i := 8) (limReg := 9) (lim := .reg 6) (N := N) (K := 70) (by decide) hb3 (by omega)
      (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hb3.1 _)
      (by rw [RTerm.eval, hs3_O 6 (by decide) (by decide) (by decide), hr6])
      (inv := fun k st =>
        st.inp = s3.inp ∧ st.out = s3.out ∧ st.regs (uReg 8) = k ∧ st.regs (uReg 9) = N ∧
        st.regs (uReg 21) = p0 + 2 * k ∧
        (∀ r : UReg, r.val ≤ 7 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 19 → st.regs (uReg r) = s3.regs (uReg r)) ∧
        (∀ a (ha : a < (cPref k).length), memRead st.mem (p0 + a) = (cPref k)[a]'ha) ∧
        (∀ addr < p0, memRead st.mem addr = memRead s.mem addr))
      (fun s0 _ hm0 hi0 ho0 h9 h8 hrest0 =>
        ⟨hi0, ho0, h8, h9, by rw [hrest0 21 (by decide) (by decide), hs3_O 21 (by decide) (by decide) (by decide), hr21]; omega,
         fun r hr => hrest0 r (uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl | rfl | rfl <;> (dsimp; omega)))
           (uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl | rfl | rfl <;> (dsimp; omega))),
         fun _ ha => by simp [cPref] at ha, fun addr _ => by rw [hm0, hs3_mem]⟩)
      (fun c st hc hst ⟨hist, host, hst8, hst9, hst21, hstP, hstW, hstM⟩ => by
        refine ⟨hst8, hst9, ?_⟩
        set cX := xs.getD (9 + 2 * c) 0
        set cY := xs.getD (9 + 2 * c + 1) 0
        have hcX : cX ≤ 2 * budget := hcs (2 * c) (by omega)
        have hcY : cY ≤ 2 * budget := by
          have := hcs (2 * c + 1) (by omega); dsimp only [cY]; rwa [show 9 + (2 * c + 1) = 9 + 2 * c + 1 by omega] at this
        have hmulX : S_phys * cX ≤ 2 * (S_phys * budget) := by
          have := Nat.mul_le_mul_left S_phys hcX; rw [show S_phys * (2 * budget) = 2 * (S_phys * budget) by ring] at this; exact this
        have hmulY : S_phys * cY ≤ 2 * (S_phys * budget) := by
          have := Nat.mul_le_mul_left S_phys hcY; rw [show S_phys * (2 * budget) = 2 * (S_phys * budget) by ring] at this; exact this
        have h4S : 4 * S_phys * budget = 4 * (S_phys * budget) := by ring
        have h10S : 10 * S_phys * budget = 10 * (S_phys * budget) := by ring
        have hst10 : st.regs (uReg 10) = S_phys := by rw [hstP 10 (Or.inr (Or.inl rfl)), hs3_10]
        have hst11 : st.regs (uReg 11) = S_big := by rw [hstP 11 (Or.inr (Or.inr (Or.inl rfl))), hs3_11]
        have hst12 : st.regs (uReg 12) = S_off := by rw [hstP 12 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hr12_3']
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hr13_1, hagt1, hext1⟩ :=
          rAssign_execV (dst := 13) (e := .load (.add (.const 233) (.mul (.const 2) (.reg 8)))) hst (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, hst8, max_le_iff]; exact ⟨by and_intros <;> omega, hst.memRead_le _⟩)
        have hr13_1' : t1.regs (uReg 13) = cX := by
          rw [hr13_1, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, hst8,
            hstM _ (by omega), hmem (2 * c) (by omega)]
        have ht1_8 : t1.regs (uReg 8) = c := by rw [hagt1 8 (by decide), hst8]
        obtain ⟨t2, hbt2, hmt2, hit2, hot2, hr14_2, hagt2, hext2⟩ :=
          rAssign_execV (dst := 14) (e := .load (.add (.const 234) (.mul (.const 2) (.reg 8)))) hbt1 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht1_8, max_le_iff]; exact ⟨by and_intros <;> omega, hbt1.memRead_le _⟩)
        have hr14_2' : t2.regs (uReg 14) = cY := by
          rw [hr14_2, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, ht1_8, hmt1,
            hstM _ (by omega), show 234 + 2 * c = 233 + (2 * c + 1) by omega, hmem (2 * c + 1) (by omega)]
          dsimp only [cY]; congr 1
        have ht2_10 : t2.regs (uReg 10) = S_phys := by rw [hagt2 10 (by decide), hagt1 10 (by decide), hst10]
        have ht2_12 : t2.regs (uReg 12) = S_off := by rw [hagt2 12 (by decide), hagt1 12 (by decide), hst12]
        have ht2_13 : t2.regs (uReg 13) = cX := by rw [hagt2 13 (by decide), hr13_1']
        have hSp_V : S_phys ≤ V := by rw [← ht2_10]; exact hbt2.1 _
        have hcX_V : cX ≤ V := by rw [← ht2_13]; exact hbt2.1 _
        obtain ⟨t3, hbt3, hmt3, hit3, hot3, hr13_3, hagt3, hext3⟩ :=
          rAssign_execV (dst := 13) (e := .add (.mul (.reg 10) (.reg 13)) (.reg 12)) hbt2 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht2_10, ht2_13, ht2_12, max_le_iff]
                and_intros <;> (dsimp only [S_off, S_big] at *; omega))
        have hr13_3' : t3.regs (uReg 13) = S_phys * cX + S_off := by rw [hr13_3]; simp [RTerm.eval, ht2_10, ht2_13, ht2_12]
        have ht3_10 : t3.regs (uReg 10) = S_phys := by rw [hagt3 10 (by decide), ht2_10]
        have ht3_12 : t3.regs (uReg 12) = S_off := by rw [hagt3 12 (by decide), ht2_12]
        have ht3_14 : t3.regs (uReg 14) = cY := by rw [hagt3 14 (by decide), hr14_2']
        have hcY_V : cY ≤ V := by rw [← ht3_14]; exact hbt3.1 _
        obtain ⟨t4, hbt4, hmt4, hit4, hot4, hr14_4, hagt4, hext4⟩ :=
          rAssign_execV (dst := 14) (e := .add (.mul (.reg 10) (.reg 14)) (.reg 12)) hbt3 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht3_10, ht3_14, ht3_12, max_le_iff]
                and_intros <;> (dsimp only [S_off, S_big] at *; omega))
        have hr14_4' : t4.regs (uReg 14) = S_phys * cY + S_off := by rw [hr14_4]; simp [RTerm.eval, ht3_10, ht3_14, ht3_12]
        have ht4_O : ∀ r : UReg, r ≠ 13 → r ≠ 14 → t4.regs (uReg r) = st.regs (uReg r) :=
          fun r h13 h14 => by rw [hagt4 r h14, hagt3 r h13, hagt2 r h14, hagt1 r h13]
        have ht4_11 : t4.regs (uReg 11) = S_big := by rw [ht4_O 11 (by decide) (by decide), hst11]
        have ht4_13 : t4.regs (uReg 13) = S_phys * cX + S_off := by rw [hagt4 13 (by decide), hr13_3']
        obtain ⟨t5, hbt5, hmt5, hit5, hot5, hr15_5, hagt5, hext5⟩ :=
          rShiftToZEnc_execV (rS := 11) (rX := 13) (rOut := 15) (S := S_big) (x := S_phys * cX + S_off) hbt4
            (by dsimp only [S_off, S_big]; omega) ht4_11 ht4_13
        obtain ⟨t6, hbt6, hmt6, hit6, hot6, hr16_6, hagt6, hext6⟩ :=
          rShiftToZEnc_execV (rS := 11) (rX := 14) (rOut := 16) (S := S_big) (x := S_phys * cY + S_off) hbt5
            (by dsimp only [S_off, S_big]; omega) (by rw [hagt5 11 (by decide), ht4_11]) (by rw [hagt5 14 (by decide), hr14_4'])
        have ht6_21 : t6.regs (uReg 21) = p0 + 2 * c := by rw [hagt6 21 (by decide), hagt5 21 (by decide), ht4_O 21 (by decide) (by decide), hst21]
        have ht6_15 : t6.regs (uReg 15) = shiftToZEnc S_big (S_phys * cX + S_off) := by rw [hagt6 15 (by decide), hr15_5]
        obtain ⟨t7, hbt7, hmt7, hit7, hot7, hagt7, hext7⟩ :=
          rStore_execV (addr := .reg 21) (val := .reg 15) hbt6 (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp [RTerm.maxVal]; exact hbt6.1 _) (by simp [RTerm.maxVal]; exact hbt6.1 _) (by rw [RTerm.eval, ht6_21]; omega)
        have ht7_21 : t7.regs (uReg 21) = p0 + 2 * c := by rw [hagt7 (uReg 21) (by decide), ht6_21]
        have ht7_16 : t7.regs (uReg 16) = shiftToZEnc S_big (S_phys * cY + S_off) := by rw [hagt7 (uReg 16) (by decide), hr16_6]
        obtain ⟨t8, hbt8, hmt8, hit8, hot8, hagt8, hext8⟩ :=
          rStore_execV (addr := .add (.reg 21) (.const 1)) (val := .reg 16) hbt7 (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht7_21, max_le_iff]; and_intros <;> omega)
            (by simp [RTerm.maxVal]; exact hbt7.1 _) (by simp only [RTerm.eval, ht7_21]; omega)
        have ht8_21 : t8.regs (uReg 21) = p0 + 2 * c := by rw [hagt8 (uReg 21) (by decide), ht7_21]
        obtain ⟨t9, hbt9, hmt9, hit9, hot9, hr21_9, hagt9, hext9⟩ :=
          rAssign_execV (dst := 21) (e := .add (.reg 21) (.const 2)) hbt8 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, ht8_21, max_le_iff]; and_intros <;> omega)
        have ht9_mem : t9.mem = memWrite (memWrite st.mem (p0 + 2 * c) (shiftToZEnc S_big (S_phys * cX + S_off)))
            (p0 + 2 * c + 1) (shiftToZEnc S_big (S_phys * cY + S_off)) := by
          rw [hmt9, hmt8, hmt7, hmt6, hmt5, hmt4, hmt3, hmt2, hmt1]
          simp only [RTerm.eval, ht7_21, ht6_21, ht6_15, ht7_16]
        have ht9_O : ∀ r : UReg, r ≠ 13 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 21 → t9.regs (uReg r) = st.regs (uReg r) :=
          fun r h13 h14 h15 h16 h21 => by
            rw [hagt9 r h21, hagt8 (uReg r) r.isLt, hagt7 (uReg r) r.isLt, hagt6 r h16, hagt5 r h15, ht4_O r h13 h14]
        refine ⟨t9, hbt9,
          by rw [ht9_O 8 (by decide) (by decide) (by decide) (by decide) (by decide), hst8],
          by rw [ht9_O 9 (by decide) (by decide) (by decide) (by decide) (by decide), hst9],
          (hext1.seq (hext2.seq (hext3.seq (hext4.seq (hext5.seq (hext6.seq (hext7.seq (hext8.seq hext9)))))))).mono
            (by simp [RTerm.steps]) le_rfl le_rfl,
          fun stN hmN hiN hoN hr8N hagN => ?_⟩
        have hstN_mem : stN.mem = memWrite (memWrite st.mem (p0 + 2 * c) (shiftToZEnc S_big (S_phys * cX + S_off)))
            (p0 + 2 * c + 1) (shiftToZEnc S_big (S_phys * cY + S_off)) := hmN.trans ht9_mem
        refine ⟨hiN.trans (hit9.trans (hit8.trans (hit7.trans (hit6.trans (hit5.trans (hit4.trans (hit3.trans (hit2.trans (hit1.trans hist))))))))),
          hoN.trans (hot9.trans (hot8.trans (hot7.trans (hot6.trans (hot5.trans (hot4.trans (hot3.trans (hot2.trans (hot1.trans host))))))))),
          hr8N,
          by rw [hagN 9 (by decide), ht9_O 9 (by decide) (by decide) (by decide) (by decide) (by decide), hst9],
          by rw [hagN 21 (by decide), hr21_9, RTerm.eval, RTerm.eval, RTerm.eval, ht8_21]; omega,
          fun r hr => by
            have hne : r ≠ 8 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 21 := by
              rcases hr with h | rfl | rfl | rfl | rfl
              · exact ⟨uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
                  uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega)⟩
              · decide
              · decide
              · decide
              · decide
            rw [hagN r hne.1, ht9_O r hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2, hstP r hr],
          ?_, fun addr haddr => by
            rw [hstN_mem, memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega), hstM addr haddr]⟩
        have hsucc : cPref (c + 1) = cPref c ++ [shiftToZEnc S_big (S_phys * cX + S_off), shiftToZEnc S_big (S_phys * cY + S_off)] := by
          dsimp only [cPref]; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        intro a ha; simp only [hsucc] at ha ⊢
        exact memRead_append_slice
          (fun b hb => by
            have := hcLen c
            rw [hstN_mem, memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega), hstW b hb])
          (fun b hb => by rw [hstN_mem, hcLen c]; exact memRead_pair_write b hb) a ha)
  refine ⟨sEnd, hbEnd, hiE.trans (hi3.trans (hi2.trans hi1)), hoE.trans (ho3.trans (ho2.trans ho1)), hr21E,
    fun r hr => by
      have hn := hkeep r hr
      have hr' : r.val ≤ 7 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 19 := by rcases hr with h | rfl; exact Or.inl h; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      rw [hPE r hr', hs3_O r hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1],
    hWE, hME, (hx1.seq (hx2.seq (hx3.seq hxEnd))).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

/-! #### Phase C4: Rotated Site, Forward Block, and Far Block Emitters -/

private def rStageCEmitRotatedSite : RAMProg 32 :=
  rSeq [
    rAssign 14 (.load (.const 210)),
    rAssign 15 (.load (.const 212)),
    rRotNShift 14 15 16 17 18 20 22,
    rAssign 15 (.load (.const 213)),
    rAssign 16 (.sub (.add (.reg 15) (.reg 18)) (.reg 14)),
    rAssign 15 (.load (.const 214)),
    rAssign 17 (.sub (.add (.reg 15) (.reg 20)) (.reg 14)),
    rAssign 14 (.load (.const 209)),
    rShiftToZEnc 14 16 18,
    rShiftToZEnc 14 17 20,
    rStore (.reg 21) (.reg 18),
    rStore (.add (.reg 21) (.const 1)) (.reg 20),
    rAssign 21 (.add (.reg 21) (.const 2))
  ]

private lemma rStageCEmitRotatedSite_execV {S_loc S_big d origX origY pX pY pOut V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (hM : pOut + 2 < M)
    (hV1 : pOut + 3 * S_loc + 220 ≤ V) (hV2 : pX + pY ≤ V)
    (hV3 : 2 * max S_big (origX + 3 * S_loc) + 2 ≤ V) (hV4 : 2 * max S_big (origY + 3 * S_loc) + 2 ≤ V)
    (hr16 : s.regs (uReg 16) = pX) (hr17 : s.regs (uReg 17) = pY) (hr21 : s.regs (uReg 21) = pOut)
    (h209 : memRead s.mem 209 = S_big) (h210 : memRead s.mem 210 = S_loc)
    (h212 : memRead s.mem 212 = d) (h213 : memRead s.mem 213 = origX) (h214 : memRead s.mem 214 = origY)
    (hr_bd : (rotNShift S_loc d pX pY).1 ≤ 3 * S_loc ∧ (rotNShift S_loc d pX pY).2 ≤ 3 * S_loc) :
    let out := emitRotatedSiteNat S_loc S_big d origX origY pX pY
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 21) = pOut + 2 ∧
      (∀ r : UReg, r.val ≤ 13 ∨ r = 19 ∨ r = 23 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      (∀ a (ha : a < out.length), memRead s'.mem (pOut + a) = out[a]'ha) ∧
      (∀ addr < pOut, memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV rStageCEmitRotatedSite s s' 140 V M := by
  intro out
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr14_1, hag1, hx1⟩ :=
    rAssign_execV (dst := 14) (e := .load (.const 210)) hs (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hs.memRead_le _⟩)
  have hr14_1' : s1.regs (uReg 14) = S_loc := by rw [hr14_1, RTerm.eval, RTerm.eval, h210]
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr15_2, hag2, hx2⟩ :=
    rAssign_execV (dst := 15) (e := .load (.const 212)) hb1 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hb1.memRead_le _⟩)
  have hr15_2' : s2.regs (uReg 15) = d := by rw [hr15_2, RTerm.eval, RTerm.eval, hm1, h212]
  have hs2_14 : s2.regs (uReg 14) = S_loc := by rw [hag2 14 (by decide), hr14_1']
  have hs2_16 : s2.regs (uReg 16) = pX := by rw [hag2 16 (by decide), hag1 16 (by decide), hr16]
  have hs2_17 : s2.regs (uReg 17) = pY := by rw [hag2 17 (by decide), hag1 17 (by decide), hr17]
  obtain ⟨s3, hb3, hm3, hi3, ho3, hr18_3, hr20_3, hag3, hx3⟩ :=
    rRotNShift_execV (rS := 14) (rD := 15) (rX := 16) (rY := 17) (rOutX := 18) (rOutY := 20) (rTmp := 22)
      (S := S_loc) (d := d) (x := pX) (y := pY)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hb2 (by omega) (by omega) hV2 hs2_14 hr15_2' hs2_16 hs2_17
  have hm3' : s3.mem = s.mem := by rw [hm3, hm2, hm1]
  obtain ⟨s4, hb4, hm4, hi4, ho4, hr15_4, hag4, hx4⟩ :=
    rAssign_execV (dst := 15) (e := .load (.const 213)) hb3 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hb3.memRead_le _⟩)
  have hr15_4' : s4.regs (uReg 15) = origX := by rw [hr15_4, RTerm.eval, RTerm.eval, hm3', h213]
  have hs4_14 : s4.regs (uReg 14) = S_loc := by rw [hag4 14 (by decide), hag3 14 (by decide) (by decide) (by decide), hs2_14]
  have hs4_18 : s4.regs (uReg 18) = (rotNShift S_loc d pX pY).1 := by rw [hag4 18 (by decide), hr18_3]
  obtain ⟨s5, hb5, hm5, hi5, ho5, hr16_5, hag5, hx5⟩ :=
    rAssign_execV (dst := 16) (e := .sub (.add (.reg 15) (.reg 18)) (.reg 14)) hb4 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hr15_4', hs4_18, hs4_14, max_le_iff]; and_intros <;> omega)
  have hr16_5' : s5.regs (uReg 16) = origX + (rotNShift S_loc d pX pY).1 - S_loc := by
    rw [hr16_5]; simp [RTerm.eval, hr15_4', hs4_18, hs4_14]
  obtain ⟨s6, hb6, hm6, hi6, ho6, hr15_6, hag6, hx6⟩ :=
    rAssign_execV (dst := 15) (e := .load (.const 214)) hb5 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hb5.memRead_le _⟩)
  have hr15_6' : s6.regs (uReg 15) = origY := by rw [hr15_6, RTerm.eval, RTerm.eval, hm5, hm4, hm3', h214]
  have hs6_14 : s6.regs (uReg 14) = S_loc := by rw [hag6 14 (by decide), hag5 14 (by decide), hs4_14]
  have hs6_20 : s6.regs (uReg 20) = (rotNShift S_loc d pX pY).2 := by
    rw [hag6 20 (by decide), hag5 20 (by decide), hag4 20 (by decide), hr20_3]
  obtain ⟨s7, hb7, hm7, hi7, ho7, hr17_7, hag7, hx7⟩ :=
    rAssign_execV (dst := 17) (e := .sub (.add (.reg 15) (.reg 20)) (.reg 14)) hb6 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hr15_6', hs6_20, hs6_14, max_le_iff]; and_intros <;> omega)
  have hr17_7' : s7.regs (uReg 17) = origY + (rotNShift S_loc d pX pY).2 - S_loc := by
    rw [hr17_7]; simp [RTerm.eval, hr15_6', hs6_20, hs6_14]
  obtain ⟨s8, hb8, hm8, hi8, ho8, hr14_8, hag8, hx8⟩ :=
    rAssign_execV (dst := 14) (e := .load (.const 209)) hb7 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hb7.memRead_le _⟩)
  have hr14_8' : s8.regs (uReg 14) = S_big := by rw [hr14_8, RTerm.eval, RTerm.eval, hm7, hm6, hm5, hm4, hm3', h209]
  have hs8_16 : s8.regs (uReg 16) = origX + (rotNShift S_loc d pX pY).1 - S_loc := by
    rw [hag8 16 (by decide), hag7 16 (by decide), hag6 16 (by decide), hr16_5']
  have hs8_17 : s8.regs (uReg 17) = origY + (rotNShift S_loc d pX pY).2 - S_loc := by rw [hag8 17 (by decide), hr17_7']
  obtain ⟨s9, hb9, hm9, hi9, ho9, hr18_9, hag9, hx9⟩ :=
    rShiftToZEnc_execV (rS := 14) (rX := 16) (rOut := 18) (S := S_big) (x := origX + (rotNShift S_loc d pX pY).1 - S_loc)
      hb8 (by omega) hr14_8' hs8_16
  obtain ⟨s10, hb10, hm10, hi10, ho10, hr20_10, hag10, hx10⟩ :=
    rShiftToZEnc_execV (rS := 14) (rX := 17) (rOut := 20) (S := S_big) (x := origY + (rotNShift S_loc d pX pY).2 - S_loc)
      hb9 (by omega) (by rw [hag9 14 (by decide), hr14_8']) (by rw [hag9 17 (by decide), hs8_17])
  have hs10_O : ∀ r : UReg, r.val ≤ 13 ∨ r = 19 ∨ r = 21 ∨ r = 23 → s10.regs (uReg r) = s.regs (uReg r) := fun r hr => by
    have hne : r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 17 ∧ r ≠ 18 ∧ r ≠ 20 ∧ r ≠ 22 := by
      rcases hr with h | rfl | rfl | rfl
      · exact ⟨uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
          uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega)⟩
      · decide
      · decide
      · decide
    rw [hag10 r hne.2.2.2.2.2.1, hag9 r hne.2.2.2.2.1, hag8 r hne.1, hag7 r hne.2.2.2.1, hag6 r hne.2.1,
      hag5 r hne.2.2.1, hag4 r hne.2.1, hag3 r hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2, hag2 r hne.2.1, hag1 r hne.1]
  have hs10_21 : s10.regs (uReg 21) = pOut := by rw [hs10_O 21 (Or.inr (Or.inr (Or.inl rfl))), hr21]
  have hs10_18 : s10.regs (uReg 18) = shiftToZEnc S_big (origX + (rotNShift S_loc d pX pY).1 - S_loc) := by
    rw [hag10 18 (by decide), hr18_9]
  obtain ⟨s11, hb11, hm11, hi11, ho11, hag11, hx11⟩ :=
    rStore_execV (addr := .reg 21) (val := .reg 18) hb10 (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]; exact hb10.1 _) (by simp [RTerm.maxVal]; exact hb10.1 _) (by rw [RTerm.eval, hs10_21]; omega)
  have hs11_21 : s11.regs (uReg 21) = pOut := by rw [hag11 (uReg 21) (by decide), hs10_21]
  have hs11_20 : s11.regs (uReg 20) = shiftToZEnc S_big (origY + (rotNShift S_loc d pX pY).2 - S_loc) := by
    rw [hag11 (uReg 20) (by decide), hr20_10]
  obtain ⟨s12, hb12, hm12, hi12, ho12, hag12, hx12⟩ :=
    rStore_execV (addr := .add (.reg 21) (.const 1)) (val := .reg 20) hb11 (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs11_21, max_le_iff]; and_intros <;> omega)
      (by simp [RTerm.maxVal]; exact hb11.1 _) (by simp only [RTerm.eval, hs11_21]; omega)
  have hs12_21 : s12.regs (uReg 21) = pOut := by rw [hag12 (uReg 21) (by decide), hs11_21]
  obtain ⟨s13, hb13, hm13, hi13, ho13, hr21_13, hag13, hx13⟩ :=
    rAssign_execV (dst := 21) (e := .add (.reg 21) (.const 2)) hb12 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs12_21, max_le_iff]; and_intros <;> omega)
  have hmemF : s13.mem = memWrite (memWrite s.mem pOut (shiftToZEnc S_big (origX + (rotNShift S_loc d pX pY).1 - S_loc)))
      (pOut + 1) (shiftToZEnc S_big (origY + (rotNShift S_loc d pX pY).2 - S_loc)) := by
    rw [hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3']
    simp only [RTerm.eval, hs11_21, hs10_21, hs10_18, hs11_20]
  have hx_all := hx1.seq (hx2.seq (hx3.seq (hx4.seq (hx5.seq (hx6.seq (hx7.seq (hx8.seq (hx9.seq (hx10.seq (hx11.seq (hx12.seq hx13)))))))))))
  refine ⟨s13, hb13,
    by rw [hi13, hi12, hi11, hi10, hi9, hi8, hi7, hi6, hi5, hi4, hi3, hi2, hi1],
    by rw [ho13, ho12, ho11, ho10, ho9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1],
    by rw [hr21_13, RTerm.eval, RTerm.eval, RTerm.eval, hs12_21],
    fun r hr => by
      have h21 : r ≠ 21 := uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega))
      have hr' : r.val ≤ 13 ∨ r = 19 ∨ r = 21 ∨ r = 23 := by
        rcases hr with h | rfl | rfl; exact Or.inl h; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl))
      rw [hag13 r h21, hag12 (uReg r) r.isLt, hag11 (uReg r) r.isLt, hs10_O r hr'],
    fun a ha => by rw [hmemF]; exact memRead_pair_write a ha,
    fun addr haddr => by rw [hmemF, memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega)],
    hx_all.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩

private lemma rotNShift_le_three_S {S d x y : ℕ} (hx : x ≤ 2 * S) (hy : y ≤ 2 * S) :
    (rotNShift S d x y).1 ≤ 3 * S ∧ (rotNShift S d x y).2 ≤ 3 * S := by
  unfold rotNShift
  have hmod : d % 6 = 0 ∨ d % 6 = 1 ∨ d % 6 = 2 ∨ d % 6 = 3 ∨ d % 6 = 4 ∨ d % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h <;> simp only [h] <;> omega

private def rStageCEmitFwdSlot (slot : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign 14 (.add (.add (.load (.const 217)) (.mul (.const 8) (.reg 12))) (.const (2 * slot))),
    rAssign 15 (.load (.reg 14)),
    rAssign 18 (.load (.add (.reg 14) (.const 1))),
    rAssign 14 (.load (.const 210)),
    rAssign 16 (.add (.add (.reg 14) (.load (.const 219))) (.reg 15)),
    rAssign 17 (.sub (.add (.reg 14) (.reg 18)) (.const 10)),
    rStageCEmitRotatedSite
  ]

private lemma rStageCEmitFwdSlot_execV {slot di S_loc S_big d origX origY blkBase xShift pOut V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (hslot : slot < 4) (hdi : blkBase + 8 * di + 8 ≤ 208)
    (hxSh : xShift + 20 ≤ S_loc) (hSloc10 : 10 ≤ S_loc) (hpOut_ge : 224 ≤ pOut)
    (hM : pOut + 2 < M)
    (hV1 : pOut + 4 * S_loc + 220 ≤ V)
    (hV3 : 2 * max S_big (origX + 3 * S_loc) + 2 ≤ V) (hV4 : 2 * max S_big (origY + 3 * S_loc) + 2 ≤ V)
    (hr12 : s.regs (uReg 12) = di) (hr21 : s.regs (uReg 21) = pOut)
    (hrom : ∀ j < 208, memRead s.mem j = dwBlockRom.getD j 0)
    (h209 : memRead s.mem 209 = S_big) (h210 : memRead s.mem 210 = S_loc)
    (h212 : memRead s.mem 212 = d) (h213 : memRead s.mem 213 = origX) (h214 : memRead s.mem 214 = origY)
    (h217 : memRead s.mem 217 = blkBase) (h219 : memRead s.mem 219 = xShift) :
    let rx := dwBlockRom.getD (blkBase + 8 * di + 2 * slot) 0
    let ry10 := dwBlockRom.getD (blkBase + 8 * di + 2 * slot + 1) 0
    let out := emitRotatedSiteNat S_loc S_big d origX origY (S_loc + xShift + rx) (S_loc + ry10 - 10)
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 21) = pOut + 2 ∧
      (∀ r : UReg, r.val ≤ 13 ∨ r = 19 ∨ r = 23 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      (∀ a (ha : a < out.length), memRead s'.mem (pOut + a) = out[a]'ha) ∧
      (∀ addr < pOut, memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV (rStageCEmitFwdSlot slot) s s' 175 V M := by
  intro rx ry10 out
  have hrx_le : rx ≤ 20 := by
    dsimp only [rx]; rw [List.getD_eq_getElem dwBlockRom 0 (by rw [dwBlockRom_length]; omega)]
    exact dwBlockRom_le _ (List.getElem_mem _)
  have hry_le : ry10 ≤ 20 := by
    dsimp only [ry10]; rw [List.getD_eq_getElem dwBlockRom 0 (by rw [dwBlockRom_length]; omega)]
    exact dwBlockRom_le _ (List.getElem_mem _)
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr14_1, hag1, hx1⟩ :=
    rAssign_execV (dst := 14) (e := .add (.add (.load (.const 217)) (.mul (.const 8) (.reg 12))) (.const (2 * slot))) hs
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, h217, hr12, max_le_iff]; and_intros <;> omega)
  have hr14_1' : s1.regs (uReg 14) = blkBase + 8 * di + 2 * slot := by rw [hr14_1]; simp [RTerm.eval, h217, hr12]
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr15_2, hag2, hx2⟩ :=
    rAssign_execV (dst := 15) (e := .load (.reg 14)) hb1 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨hb1.1 _, hb1.memRead_le _⟩)
  have hr15_2' : s2.regs (uReg 15) = rx := by rw [hr15_2, RTerm.eval, RTerm.eval, hm1, hr14_1', hrom _ (by omega)]
  have hs2_14 : s2.regs (uReg 14) = blkBase + 8 * di + 2 * slot := by rw [hag2 14 (by decide), hr14_1']
  obtain ⟨s3, hb3, hm3, hi3, ho3, hr18_3, hag3, hx3⟩ :=
    rAssign_execV (dst := 18) (e := .load (.add (.reg 14) (.const 1))) hb2 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs2_14, max_le_iff]; exact ⟨by and_intros <;> omega, hb2.memRead_le _⟩)
  have hr18_3' : s3.regs (uReg 18) = ry10 := by
    rw [hr18_3, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, hm2, hm1, hs2_14, hrom _ (by omega)]
  obtain ⟨s4, hb4, hm4, hi4, ho4, hr14_4, hag4, hx4⟩ :=
    rAssign_execV (dst := 14) (e := .load (.const 210)) hb3 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hb3.memRead_le _⟩)
  have hr14_4' : s4.regs (uReg 14) = S_loc := by rw [hr14_4, RTerm.eval, RTerm.eval, hm3, hm2, hm1, h210]
  have hs4_15 : s4.regs (uReg 15) = rx := by rw [hag4 15 (by decide), hag3 15 (by decide), hr15_2']
  have hs4_mem : s4.mem = s.mem := by rw [hm4, hm3, hm2, hm1]
  obtain ⟨s5, hb5, hm5, hi5, ho5, hr16_5, hag5, hx5⟩ :=
    rAssign_execV (dst := 16) (e := .add (.add (.reg 14) (.load (.const 219))) (.reg 15)) hb4 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs4_mem, h219, hr14_4', hs4_15, max_le_iff]; and_intros <;> omega)
  have hr16_5' : s5.regs (uReg 16) = S_loc + xShift + rx := by rw [hr16_5]; simp [RTerm.eval, hs4_mem, h219, hr14_4', hs4_15]
  have hs5_14 : s5.regs (uReg 14) = S_loc := by rw [hag5 14 (by decide), hr14_4']
  have hs5_18 : s5.regs (uReg 18) = ry10 := by rw [hag5 18 (by decide), hag4 18 (by decide), hr18_3']
  obtain ⟨s6, hb6, hm6, hi6, ho6, hr17_6, hag6, hx6⟩ :=
    rAssign_execV (dst := 17) (e := .sub (.add (.reg 14) (.reg 18)) (.const 10)) hb5 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs5_14, hs5_18, max_le_iff]; and_intros <;> omega)
  have hr17_6' : s6.regs (uReg 17) = S_loc + ry10 - 10 := by rw [hr17_6]; simp [RTerm.eval, hs5_14, hs5_18]
  have hs6_mem : s6.mem = s.mem := by rw [hm6, hm5, hs4_mem]
  have hs6_O : ∀ r : UReg, r.val ≤ 13 ∨ r = 19 ∨ r = 21 ∨ r = 23 → s6.regs (uReg r) = s.regs (uReg r) := fun r hr => by
    have hne : r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 17 ∧ r ≠ 18 := by
      rcases hr with h | rfl | rfl | rfl
      · exact ⟨uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
          uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega)⟩
      · decide
      · decide
      · decide
    rw [hag6 r hne.2.2.2.1, hag5 r hne.2.2.1, hag4 r hne.1, hag3 r hne.2.2.2.2, hag2 r hne.2.1, hag1 r hne.1]
  obtain ⟨s7, hb7, hi7, ho7, hr21_7, hag7, hW7, hM7, hx7⟩ :=
    rStageCEmitRotatedSite_execV (S_loc := S_loc) (S_big := S_big) (d := d) (origX := origX) (origY := origY)
      (pX := S_loc + xShift + rx) (pY := S_loc + ry10 - 10) (pOut := pOut) hb6 hM (by omega) (by omega) hV3 hV4
      (by rw [hag6 16 (by decide), hr16_5']) hr17_6' (by rw [hs6_O 21 (Or.inr (Or.inr (Or.inl rfl))), hr21])
      (by rw [hs6_mem, h209]) (by rw [hs6_mem, h210]) (by rw [hs6_mem, h212]) (by rw [hs6_mem, h213]) (by rw [hs6_mem, h214])
      (rotNShift_le_three_S (by omega) (by omega))
  refine ⟨s7, hb7,
    by rw [hi7, hi6, hi5, hi4, hi3, hi2, hi1],
    by rw [ho7, ho6, ho5, ho4, ho3, ho2, ho1],
    hr21_7,
    fun r hr => by
      have hr' : r.val ≤ 13 ∨ r = 19 ∨ r = 21 ∨ r = 23 := by
        rcases hr with h | rfl | rfl; exact Or.inl h; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl))
      rw [hag7 r hr, hs6_O r hr'],
    hW7, fun addr haddr => by rw [hM7 addr haddr, hs6_mem],
    (hx1.seq (hx2.seq (hx3.seq (hx4.seq (hx5.seq (hx6.seq hx7)))))).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩

private def rStageCEmitFwdBlock : RAMProg 32 :=
  rFor 12 13 (.load (.const 218)) (rSeq [
    rStageCEmitFwdSlot 0,
    rStageCEmitFwdSlot 1,
    rStageCEmitFwdSlot 2,
    rStageCEmitFwdSlot 3
  ])

private lemma rStageCEmitFwdBlock_execV {S_loc S_big d origX origY blkBase nD xShift p0 V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (hblk : blkBase + 8 * nD ≤ 208)
    (hxSh : xShift + 20 ≤ S_loc) (hSloc10 : 10 ≤ S_loc) (hp0_ge : 224 ≤ p0)
    (hM : p0 + 8 * nD < M)
    (hV1 : p0 + 8 * nD + 4 * S_loc + 220 ≤ V)
    (hV3 : 2 * max S_big (origX + 3 * S_loc) + 2 ≤ V) (hV4 : 2 * max S_big (origY + 3 * S_loc) + 2 ≤ V)
    (hr21 : s.regs (uReg 21) = p0)
    (hrom : ∀ j < 208, memRead s.mem j = dwBlockRom.getD j 0)
    (h209 : memRead s.mem 209 = S_big) (h210 : memRead s.mem 210 = S_loc)
    (h212 : memRead s.mem 212 = d) (h213 : memRead s.mem 213 = origX) (h214 : memRead s.mem 214 = origY)
    (h217 : memRead s.mem 217 = blkBase) (h218 : memRead s.mem 218 = nD) (h219 : memRead s.mem 219 = xShift) :
    let out := emitFwdBlockNat S_loc S_big d origX origY blkBase nD xShift
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 21) = p0 + 8 * nD ∧
      (∀ r : UReg, r.val ≤ 11 ∨ r = 19 ∨ r = 23 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      (∀ a (ha : a < out.length), memRead s'.mem (p0 + a) = out[a]'ha) ∧
      (∀ addr < p0, memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV rStageCEmitFwdBlock s s' (710 * nD + 20) V M := by
  intro out
  let slotOut : ℕ → ℕ → List ℕ := fun di slot =>
    emitRotatedSiteNat S_loc S_big d origX origY
      (S_loc + xShift + dwBlockRom.getD (blkBase + 8 * di + 2 * slot) 0)
      (S_loc + dwBlockRom.getD (blkBase + 8 * di + 2 * slot + 1) 0 - 10)
  have hslotLen : ∀ di slot, (slotOut di slot).length = 2 := fun _ _ => rfl
  let diOut : ℕ → List ℕ := fun di => (List.range 4).flatMap (slotOut di)
  have hdiOut_eq : ∀ di, diOut di = ((slotOut di 0 ++ slotOut di 1) ++ slotOut di 2) ++ slotOut di 3 := fun di => by
    simp [diOut, List.range_succ]
  have hdiLen : ∀ di, (diOut di).length = 8 := fun di => by rw [hdiOut_eq]; simp [hslotLen]
  let pref : ℕ → List ℕ := fun k => (List.range k).flatMap diOut
  have hprefLen : ∀ k, (pref k).length = 8 * k := fun k => by
    induction k with
    | zero => simp [pref]
    | succ k ih => dsimp only [pref] at ih ⊢; rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, hdiLen]; omega
  obtain ⟨sEnd, hbEnd, ⟨hiE, hoE, _, _, hr21E, hPE, hWE, hME⟩, hxEnd⟩ :=
    rFor_execV (i := 12) (limReg := 13) (lim := .load (.const 218)) (N := nD) (K := 700) (by decide) hs (by omega)
      (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hs.memRead_le _⟩)
      (by rw [RTerm.eval, RTerm.eval, h218])
      (inv := fun k st =>
        st.inp = s.inp ∧ st.out = s.out ∧ st.regs (uReg 12) = k ∧ st.regs (uReg 13) = nD ∧
        st.regs (uReg 21) = p0 + 8 * k ∧
        (∀ r : UReg, r.val ≤ 11 ∨ r = 19 ∨ r = 23 → st.regs (uReg r) = s.regs (uReg r)) ∧
        (∀ a (ha : a < (pref k).length), memRead st.mem (p0 + a) = (pref k)[a]'ha) ∧
        (∀ addr < p0, memRead st.mem addr = memRead s.mem addr))
      (fun s0 _ hm0 hi0 ho0 h13 h12 hrest0 =>
        ⟨hi0, ho0, h12, h13, by rw [hrest0 21 (by decide) (by decide), hr21]; omega,
         fun r hr => hrest0 r (uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega)))
           (uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega))),
         fun _ ha => by simp [pref] at ha, fun addr _ => by rw [hm0]⟩)
      (fun di st hdi hst ⟨hist, host, hst12, hst13, hst21, hstP, hstW, hstM⟩ => by
        refine ⟨hst12, hst13, ?_⟩
        set p1 := p0 + 8 * di
        have hstepS : ∀ (sl : ℕ) (p : ℕ) (u : RAMState 32),
            ValBounded u V M → sl < 4 → p0 ≤ p → p + 2 ≤ p0 + 8 * nD →
            u.regs (uReg 12) = di → u.regs (uReg 21) = p →
            (∀ addr < p0, memRead u.mem addr = memRead s.mem addr) →
            ∃ u' : RAMState 32, ValBounded u' V M ∧
              u'.inp = u.inp ∧ u'.out = u.out ∧ u'.regs (uReg 21) = p + 2 ∧
              (∀ r : UReg, r.val ≤ 13 ∨ r = 19 ∨ r = 23 → u'.regs (uReg r) = u.regs (uReg r)) ∧
              (∀ a (ha : a < (slotOut di sl).length), memRead u'.mem (p + a) = (slotOut di sl)[a]'ha) ∧
              (∀ addr < p, memRead u'.mem addr = memRead u.mem addr) ∧
              ExecV (rStageCEmitFwdSlot sl) u u' 175 V M := by
          intro sl p u hbu hsl hp_lo hp_hi hu12 hu21 huM
          exact rStageCEmitFwdSlot_execV hbu hsl (by omega) hxSh hSloc10 (by omega) (by omega) (by omega) hV3 hV4 hu12 hu21
            (fun j hj => by rw [huM j (by omega), hrom j hj])
            (by rw [huM 209 (by omega), h209]) (by rw [huM 210 (by omega), h210]) (by rw [huM 212 (by omega), h212])
            (by rw [huM 213 (by omega), h213]) (by rw [huM 214 (by omega), h214])
            (by rw [huM 217 (by omega), h217]) (by rw [huM 219 (by omega), h219])
        obtain ⟨u1, hbu1, hiu1, hou1, hu1_21, hagu1, hu1_W, hu1_M, hexu1⟩ := hstepS 0 p1 st hst (by omega) (by omega) (by omega) hst12 hst21 hstM
        have hu1_M0 : ∀ a < p0, memRead u1.mem a = memRead s.mem a := fun a ha => by rw [hu1_M a (by omega), hstM a ha]
        obtain ⟨u2, hbu2, hiu2, hou2, hu2_21, hagu2, hu2_W, hu2_M, hexu2⟩ :=
          hstepS 1 (p1 + 2) u1 hbu1 (by omega) (by omega) (by omega) (by rw [hagu1 12 (Or.inl (by decide)), hst12]) hu1_21 hu1_M0
        have hu2_M0 : ∀ a < p0, memRead u2.mem a = memRead s.mem a := fun a ha => by rw [hu2_M a (by omega), hu1_M0 a ha]
        obtain ⟨u3, hbu3, hiu3, hou3, hu3_21, hagu3, hu3_W, hu3_M, hexu3⟩ :=
          hstepS 2 (p1 + 4) u2 hbu2 (by omega) (by omega) (by omega) (by rw [hagu2 12 (Or.inl (by decide)), hagu1 12 (Or.inl (by decide)), hst12]) hu2_21 hu2_M0
        have hu3_M0 : ∀ a < p0, memRead u3.mem a = memRead s.mem a := fun a ha => by rw [hu3_M a (by omega), hu2_M0 a ha]
        obtain ⟨u4, hbu4, hiu4, hou4, hu4_21, hagu4, hu4_W, hu4_M, hexu4⟩ :=
          hstepS 3 (p1 + 6) u3 hbu3 (by omega) (by omega) (by omega)
            (by rw [hagu3 12 (Or.inl (by decide)), hagu2 12 (Or.inl (by decide)), hagu1 12 (Or.inl (by decide)), hst12]) hu3_21 hu3_M0
        have hu4_O : ∀ r : UReg, r.val ≤ 13 ∨ r = 19 ∨ r = 23 → u4.regs (uReg r) = st.regs (uReg r) := fun r hr => by
          rw [hagu4 r hr, hagu3 r hr, hagu2 r hr, hagu1 r hr]
        refine ⟨u4, hbu4, by rw [hu4_O 12 (Or.inl (by decide)), hst12], by rw [hu4_O 13 (Or.inl (by decide)), hst13],
          (hexu1.seq (hexu2.seq (hexu3.seq hexu4))).mono (by omega) le_rfl le_rfl,
          fun stN hmN hiN hoN hr12N hagN => ?_⟩
        refine ⟨hiN.trans (hiu4.trans (hiu3.trans (hiu2.trans (hiu1.trans hist)))),
          hoN.trans (hou4.trans (hou3.trans (hou2.trans (hou1.trans host)))),
          hr12N, by rw [hagN 13 (by decide), hu4_O 13 (Or.inl (by decide)), hst13],
          by rw [hagN 21 (by decide), hu4_21]; dsimp only [p1]; omega,
          fun r hr => by
            have h12 : r ≠ 12 := uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega))
            have hr' : r.val ≤ 13 ∨ r = 19 ∨ r = 23 := by rcases hr with h | rfl | rfl; exact Or.inl (by omega); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
            rw [hagN r h12, hu4_O r hr', hstP r hr],
          ?_, fun a ha => by rw [hmN, hu4_M a (by omega), hu3_M0 a ha]⟩
        have hsucc : pref (di + 1) = pref di ++ diOut di := by
          dsimp only [pref]; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        intro a ha; simp only [hsucc] at ha ⊢
        refine memRead_append_slice
          (fun b hb => by rw [hmN, hu4_M _ (by rw [hprefLen] at hb; omega), hu3_M _ (by rw [hprefLen] at hb; omega),
            hu2_M _ (by rw [hprefLen] at hb; omega), hu1_M _ (by rw [hprefLen] at hb; omega), hstW b hb])
          (fun b hb => by
            rw [hprefLen, hmN]
            simp only [hdiOut_eq] at hb ⊢
            refine memRead_append_slice ?_ (fun c hc => by
              rw [List.length_append, List.length_append, hslotLen, hslotLen, hslotLen]
              have heq : p0 + 8 * di + (2 + 2 + 2) + c = p1 + 6 + c := rfl
              rw [heq]; exact hu4_W c hc) b hb
            refine memRead_append_slice ?_ (fun c hc => by
              rw [List.length_append, hslotLen, hslotLen]
              have heq : p0 + 8 * di + (2 + 2) + c = p1 + 4 + c := rfl
              rw [heq, hu4_M _ (by rw [hslotLen] at hc; omega)]; exact hu3_W c hc)
            refine memRead_append_slice
              (fun c hc => by
                have heq : p0 + 8 * di + c = p1 + c := rfl
                rw [heq, hu4_M _ (by rw [hslotLen] at hc; omega), hu3_M _ (by rw [hslotLen] at hc; omega),
                  hu2_M _ (by rw [hslotLen] at hc; omega)]; exact hu1_W c hc)
              (fun c hc => by
                rw [hslotLen]
                have heq : p0 + 8 * di + 2 + c = p1 + 2 + c := rfl
                rw [heq, hu4_M _ (by rw [hslotLen] at hc; omega), hu3_M _ (by rw [hslotLen] at hc; omega)]; exact hu2_W c hc)) a ha)
  have hout_eq : pref nD = out := by unfold out emitFwdBlockNat; rfl
  have hstep_le : nD * (700 + 4) ≤ 710 * nD := by omega
  refine ⟨sEnd, hbEnd, hiE, hoE, hr21E, hPE, by simpa [hout_eq] using hWE, hME,
    hxEnd.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

private def rStageCEmitFarSlot (rSlot : ℕ) : RAMProg 32 :=
  rSeq [
    rAssign 14 (.add (.add (.load (.const 216)) (.mul (.const 8) (.sub (.const 8) (.reg 12)))) (.const (2 * rSlot))),
    rAssign 15 (.load (.reg 14)),
    rAssign 18 (.load (.add (.reg 14) (.const 1))),
    rAssign 14 (.load (.const 210)),
    rAssign 16 (.sub (.add (.reg 14) (.load (.const 208))) (.reg 15)),
    rAssign 17 (.sub (.add (.reg 14) (.const 10)) (.reg 18)),
    rStageCEmitRotatedSite
  ]

private lemma rStageCEmitFarSlot_execV {rSlot di S_phys S_loc S_big d origX origY teBlk pOut V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (hrSlot : rSlot < 4) (hdi : di < 9) (hblk : teBlk + 72 ≤ 208)
    (hSphys : S_phys ≤ S_loc) (hSloc20 : 20 ≤ S_loc) (hpOut_ge : 224 ≤ pOut)
    (hM : pOut + 2 < M)
    (hV1 : pOut + 4 * S_loc + 220 ≤ V)
    (hV3 : 2 * max S_big (origX + 3 * S_loc) + 2 ≤ V) (hV4 : 2 * max S_big (origY + 3 * S_loc) + 2 ≤ V)
    (hr12 : s.regs (uReg 12) = di) (hr21 : s.regs (uReg 21) = pOut)
    (hrom : ∀ j < 208, memRead s.mem j = dwBlockRom.getD j 0)
    (h208 : memRead s.mem 208 = S_phys) (h209 : memRead s.mem 209 = S_big) (h210 : memRead s.mem 210 = S_loc)
    (h212 : memRead s.mem 212 = d) (h213 : memRead s.mem 213 = origX) (h214 : memRead s.mem 214 = origY)
    (h216 : memRead s.mem 216 = teBlk) :
    let rx := dwBlockRom.getD (teBlk + 8 * (8 - di) + 2 * rSlot) 0
    let ry10 := dwBlockRom.getD (teBlk + 8 * (8 - di) + 2 * rSlot + 1) 0
    let out := emitRotatedSiteNat S_loc S_big d origX origY (S_loc + S_phys - rx) (S_loc + 10 - ry10)
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 21) = pOut + 2 ∧
      (∀ r : UReg, r.val ≤ 13 ∨ r = 19 ∨ r = 23 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      (∀ a (ha : a < out.length), memRead s'.mem (pOut + a) = out[a]'ha) ∧
      (∀ addr < pOut, memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV (rStageCEmitFarSlot rSlot) s s' 175 V M := by
  intro rx ry10 out
  have hrx_le : rx ≤ 20 := by
    dsimp only [rx]; rw [List.getD_eq_getElem dwBlockRom 0 (by rw [dwBlockRom_length]; omega)]
    exact dwBlockRom_le _ (List.getElem_mem _)
  have hry_le : ry10 ≤ 20 := by
    dsimp only [ry10]; rw [List.getD_eq_getElem dwBlockRom 0 (by rw [dwBlockRom_length]; omega)]
    exact dwBlockRom_le _ (List.getElem_mem _)
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr14_1, hag1, hx1⟩ :=
    rAssign_execV (dst := 14) (e := .add (.add (.load (.const 216)) (.mul (.const 8) (.sub (.const 8) (.reg 12)))) (.const (2 * rSlot))) hs
      (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, h216, hr12, max_le_iff]; and_intros <;> omega)
  have hr14_1' : s1.regs (uReg 14) = teBlk + 8 * (8 - di) + 2 * rSlot := by rw [hr14_1]; simp [RTerm.eval, h216, hr12]
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr15_2, hag2, hx2⟩ :=
    rAssign_execV (dst := 15) (e := .load (.reg 14)) hb1 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨hb1.1 _, hb1.memRead_le _⟩)
  have hr15_2' : s2.regs (uReg 15) = rx := by rw [hr15_2, RTerm.eval, RTerm.eval, hm1, hr14_1', hrom _ (by omega)]
  have hs2_14 : s2.regs (uReg 14) = teBlk + 8 * (8 - di) + 2 * rSlot := by rw [hag2 14 (by decide), hr14_1']
  obtain ⟨s3, hb3, hm3, hi3, ho3, hr18_3, hag3, hx3⟩ :=
    rAssign_execV (dst := 18) (e := .load (.add (.reg 14) (.const 1))) hb2 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs2_14, max_le_iff]; exact ⟨by and_intros <;> omega, hb2.memRead_le _⟩)
  have hr18_3' : s3.regs (uReg 18) = ry10 := by
    rw [hr18_3, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, hm2, hm1, hs2_14, hrom _ (by omega)]
  obtain ⟨s4, hb4, hm4, hi4, ho4, hr14_4, hag4, hx4⟩ :=
    rAssign_execV (dst := 14) (e := .load (.const 210)) hb3 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hb3.memRead_le _⟩)
  have hr14_4' : s4.regs (uReg 14) = S_loc := by rw [hr14_4, RTerm.eval, RTerm.eval, hm3, hm2, hm1, h210]
  have hs4_15 : s4.regs (uReg 15) = rx := by rw [hag4 15 (by decide), hag3 15 (by decide), hr15_2']
  have hs4_mem : s4.mem = s.mem := by rw [hm4, hm3, hm2, hm1]
  obtain ⟨s5, hb5, hm5, hi5, ho5, hr16_5, hag5, hx5⟩ :=
    rAssign_execV (dst := 16) (e := .sub (.add (.reg 14) (.load (.const 208))) (.reg 15)) hb4 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs4_mem, h208, hr14_4', hs4_15, max_le_iff]; and_intros <;> omega)
  have hr16_5' : s5.regs (uReg 16) = S_loc + S_phys - rx := by rw [hr16_5]; simp [RTerm.eval, hs4_mem, h208, hr14_4', hs4_15]
  have hs5_14 : s5.regs (uReg 14) = S_loc := by rw [hag5 14 (by decide), hr14_4']
  have hs5_18 : s5.regs (uReg 18) = ry10 := by rw [hag5 18 (by decide), hag4 18 (by decide), hr18_3']
  obtain ⟨s6, hb6, hm6, hi6, ho6, hr17_6, hag6, hx6⟩ :=
    rAssign_execV (dst := 17) (e := .sub (.add (.reg 14) (.const 10)) (.reg 18)) hb5 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs5_14, hs5_18, max_le_iff]; and_intros <;> omega)
  have hr17_6' : s6.regs (uReg 17) = S_loc + 10 - ry10 := by rw [hr17_6]; simp [RTerm.eval, hs5_14, hs5_18]
  have hs6_mem : s6.mem = s.mem := by rw [hm6, hm5, hs4_mem]
  have hs6_O : ∀ r : UReg, r.val ≤ 13 ∨ r = 19 ∨ r = 21 ∨ r = 23 → s6.regs (uReg r) = s.regs (uReg r) := fun r hr => by
    have hne : r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 17 ∧ r ≠ 18 := by
      rcases hr with h | rfl | rfl | rfl
      · exact ⟨uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
          uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega)⟩
      · decide
      · decide
      · decide
    rw [hag6 r hne.2.2.2.1, hag5 r hne.2.2.1, hag4 r hne.1, hag3 r hne.2.2.2.2, hag2 r hne.2.1, hag1 r hne.1]
  obtain ⟨s7, hb7, hi7, ho7, hr21_7, hag7, hW7, hM7, hx7⟩ :=
    rStageCEmitRotatedSite_execV (S_loc := S_loc) (S_big := S_big) (d := d) (origX := origX) (origY := origY)
      (pX := S_loc + S_phys - rx) (pY := S_loc + 10 - ry10) (pOut := pOut) hb6 hM (by omega) (by omega) hV3 hV4
      (by rw [hag6 16 (by decide), hr16_5']) hr17_6' (by rw [hs6_O 21 (Or.inr (Or.inr (Or.inl rfl))), hr21])
      (by rw [hs6_mem, h209]) (by rw [hs6_mem, h210]) (by rw [hs6_mem, h212]) (by rw [hs6_mem, h213]) (by rw [hs6_mem, h214])
      (rotNShift_le_three_S (by omega) (by omega))
  refine ⟨s7, hb7,
    by rw [hi7, hi6, hi5, hi4, hi3, hi2, hi1],
    by rw [ho7, ho6, ho5, ho4, ho3, ho2, ho1],
    hr21_7,
    fun r hr => by
      have hr' : r.val ≤ 13 ∨ r = 19 ∨ r = 21 ∨ r = 23 := by
        rcases hr with h | rfl | rfl; exact Or.inl h; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl))
      rw [hag7 r hr, hs6_O r hr'],
    hW7, fun addr haddr => by rw [hM7 addr haddr, hs6_mem],
    (hx1.seq (hx2.seq (hx3.seq (hx4.seq (hx5.seq (hx6.seq hx7)))))).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩

private def rStageCEmitFarBlock : RAMProg 32 :=
  rFor 12 13 (.const 9) (rSeq [
    rStageCEmitFarSlot 3,
    rStageCEmitFarSlot 1,
    rStageCEmitFarSlot 2,
    rStageCEmitFarSlot 0
  ])

private lemma rStageCEmitFarBlock_execV {S_phys S_loc S_big d origX origY teBlk p0 V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (hblk : teBlk + 72 ≤ 208)
    (hSphys : S_phys ≤ S_loc) (hSloc20 : 20 ≤ S_loc) (hp0_ge : 224 ≤ p0)
    (hM : p0 + 72 < M)
    (hV1 : p0 + 72 + 4 * S_loc + 220 ≤ V)
    (hV3 : 2 * max S_big (origX + 3 * S_loc) + 2 ≤ V) (hV4 : 2 * max S_big (origY + 3 * S_loc) + 2 ≤ V)
    (hr21 : s.regs (uReg 21) = p0)
    (hrom : ∀ j < 208, memRead s.mem j = dwBlockRom.getD j 0)
    (h208 : memRead s.mem 208 = S_phys) (h209 : memRead s.mem 209 = S_big) (h210 : memRead s.mem 210 = S_loc)
    (h212 : memRead s.mem 212 = d) (h213 : memRead s.mem 213 = origX) (h214 : memRead s.mem 214 = origY)
    (h216 : memRead s.mem 216 = teBlk) :
    let out := emitFarBlockNat S_phys S_loc S_big d origX origY teBlk
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 21) = p0 + 72 ∧
      (∀ r : UReg, r.val ≤ 11 ∨ r = 19 ∨ r = 23 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      (∀ a (ha : a < out.length), memRead s'.mem (p0 + a) = out[a]'ha) ∧
      (∀ addr < p0, memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV rStageCEmitFarBlock s s' 6400 V M := by
  intro out
  let fSlot : ℕ → ℕ → List ℕ := fun di rSl =>
    emitRotatedSiteNat S_loc S_big d origX origY
      (S_loc + S_phys - dwBlockRom.getD (teBlk + 8 * (8 - di) + 2 * rSl) 0)
      (S_loc + 10 - dwBlockRom.getD (teBlk + 8 * (8 - di) + 2 * rSl + 1) 0)
  have hfSlotLen : ∀ di rSl, (fSlot di rSl).length = 2 := fun _ _ => rfl
  let diOut : ℕ → List ℕ := fun di =>
    (List.range 4).flatMap fun slot =>
      fSlot di (3 * (if slot = 0 then 1 else 0) + (if slot = 1 then 1 else 0) + 2 * (if slot = 2 then 1 else 0))
  have hdiOut_eq : ∀ di, diOut di = ((fSlot di 3 ++ fSlot di 1) ++ fSlot di 2) ++ fSlot di 0 := fun di => by
    simp [diOut, List.range_succ]
  have hdiLen : ∀ di, (diOut di).length = 8 := fun di => by rw [hdiOut_eq]; simp [hfSlotLen]
  let pref : ℕ → List ℕ := fun k => (List.range k).flatMap diOut
  have hprefLen : ∀ k, (pref k).length = 8 * k := fun k => by
    induction k with
    | zero => simp [pref]
    | succ k ih => dsimp only [pref] at ih ⊢; rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, hdiLen]; omega
  obtain ⟨sEnd, hbEnd, ⟨hiE, hoE, _, _, hr21E, hPE, hWE, hME⟩, hxEnd⟩ :=
    rFor_execV (i := 12) (limReg := 13) (lim := .const 9) (N := 9) (K := 700) (by decide) hs (by omega)
      (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; omega) rfl
      (inv := fun k st =>
        st.inp = s.inp ∧ st.out = s.out ∧ st.regs (uReg 12) = k ∧ st.regs (uReg 13) = 9 ∧
        st.regs (uReg 21) = p0 + 8 * k ∧
        (∀ r : UReg, r.val ≤ 11 ∨ r = 19 ∨ r = 23 → st.regs (uReg r) = s.regs (uReg r)) ∧
        (∀ a (ha : a < (pref k).length), memRead st.mem (p0 + a) = (pref k)[a]'ha) ∧
        (∀ addr < p0, memRead st.mem addr = memRead s.mem addr))
      (fun s0 _ hm0 hi0 ho0 h13 h12 hrest0 =>
        ⟨hi0, ho0, h12, h13, by rw [hrest0 21 (by decide) (by decide), hr21]; omega,
         fun r hr => hrest0 r (uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega)))
           (uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega))),
         fun _ ha => by simp [pref] at ha, fun addr _ => by rw [hm0]⟩)
      (fun di st hdi hst ⟨hist, host, hst12, hst13, hst21, hstP, hstW, hstM⟩ => by
        refine ⟨hst12, hst13, ?_⟩
        set p1 := p0 + 8 * di
        have hstepS : ∀ (rSl : ℕ) (p : ℕ) (u : RAMState 32),
            ValBounded u V M → rSl < 4 → p0 ≤ p → p + 2 ≤ p0 + 72 →
            u.regs (uReg 12) = di → u.regs (uReg 21) = p →
            (∀ addr < p0, memRead u.mem addr = memRead s.mem addr) →
            ∃ u' : RAMState 32, ValBounded u' V M ∧
              u'.inp = u.inp ∧ u'.out = u.out ∧ u'.regs (uReg 21) = p + 2 ∧
              (∀ r : UReg, r.val ≤ 13 ∨ r = 19 ∨ r = 23 → u'.regs (uReg r) = u.regs (uReg r)) ∧
              (∀ a (ha : a < (fSlot di rSl).length), memRead u'.mem (p + a) = (fSlot di rSl)[a]'ha) ∧
              (∀ addr < p, memRead u'.mem addr = memRead u.mem addr) ∧
              ExecV (rStageCEmitFarSlot rSl) u u' 175 V M := by
          intro rSl p u hbu hrSl hp_lo hp_hi hu12 hu21 huM
          exact rStageCEmitFarSlot_execV hbu hrSl hdi hblk hSphys hSloc20 (by omega) (by omega) (by omega) hV3 hV4 hu12 hu21
            (fun j hj => by rw [huM j (by omega), hrom j hj])
            (by rw [huM 208 (by omega), h208]) (by rw [huM 209 (by omega), h209]) (by rw [huM 210 (by omega), h210])
            (by rw [huM 212 (by omega), h212]) (by rw [huM 213 (by omega), h213]) (by rw [huM 214 (by omega), h214])
            (by rw [huM 216 (by omega), h216])
        obtain ⟨u1, hbu1, hiu1, hou1, hu1_21, hagu1, hu1_W, hu1_M, hexu1⟩ := hstepS 3 p1 st hst (by omega) (by omega) (by omega) hst12 hst21 hstM
        have hu1_M0 : ∀ a < p0, memRead u1.mem a = memRead s.mem a := fun a ha => by rw [hu1_M a (by omega), hstM a ha]
        obtain ⟨u2, hbu2, hiu2, hou2, hu2_21, hagu2, hu2_W, hu2_M, hexu2⟩ :=
          hstepS 1 (p1 + 2) u1 hbu1 (by omega) (by omega) (by omega) (by rw [hagu1 12 (Or.inl (by decide)), hst12]) hu1_21 hu1_M0
        have hu2_M0 : ∀ a < p0, memRead u2.mem a = memRead s.mem a := fun a ha => by rw [hu2_M a (by omega), hu1_M0 a ha]
        obtain ⟨u3, hbu3, hiu3, hou3, hu3_21, hagu3, hu3_W, hu3_M, hexu3⟩ :=
          hstepS 2 (p1 + 4) u2 hbu2 (by omega) (by omega) (by omega) (by rw [hagu2 12 (Or.inl (by decide)), hagu1 12 (Or.inl (by decide)), hst12]) hu2_21 hu2_M0
        have hu3_M0 : ∀ a < p0, memRead u3.mem a = memRead s.mem a := fun a ha => by rw [hu3_M a (by omega), hu2_M0 a ha]
        obtain ⟨u4, hbu4, hiu4, hou4, hu4_21, hagu4, hu4_W, hu4_M, hexu4⟩ :=
          hstepS 0 (p1 + 6) u3 hbu3 (by omega) (by omega) (by omega)
            (by rw [hagu3 12 (Or.inl (by decide)), hagu2 12 (Or.inl (by decide)), hagu1 12 (Or.inl (by decide)), hst12]) hu3_21 hu3_M0
        have hu4_O : ∀ r : UReg, r.val ≤ 13 ∨ r = 19 ∨ r = 23 → u4.regs (uReg r) = st.regs (uReg r) := fun r hr => by
          rw [hagu4 r hr, hagu3 r hr, hagu2 r hr, hagu1 r hr]
        refine ⟨u4, hbu4, by rw [hu4_O 12 (Or.inl (by decide)), hst12], by rw [hu4_O 13 (Or.inl (by decide)), hst13],
          (hexu1.seq (hexu2.seq (hexu3.seq hexu4))).mono (by omega) le_rfl le_rfl,
          fun stN hmN hiN hoN hr12N hagN => ?_⟩
        refine ⟨hiN.trans (hiu4.trans (hiu3.trans (hiu2.trans (hiu1.trans hist)))),
          hoN.trans (hou4.trans (hou3.trans (hou2.trans (hou1.trans host)))),
          hr12N, by rw [hagN 13 (by decide), hu4_O 13 (Or.inl (by decide)), hst13],
          by rw [hagN 21 (by decide), hu4_21]; dsimp only [p1]; omega,
          fun r hr => by
            have h12 : r ≠ 12 := uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega))
            have hr' : r.val ≤ 13 ∨ r = 19 ∨ r = 23 := by rcases hr with h | rfl | rfl; exact Or.inl (by omega); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
            rw [hagN r h12, hu4_O r hr', hstP r hr],
          ?_, fun a ha => by rw [hmN, hu4_M a (by omega), hu3_M0 a ha]⟩
        have hsucc : pref (di + 1) = pref di ++ diOut di := by
          dsimp only [pref]; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        intro a ha; simp only [hsucc] at ha ⊢
        refine memRead_append_slice
          (fun b hb => by rw [hmN, hu4_M _ (by rw [hprefLen] at hb; omega), hu3_M _ (by rw [hprefLen] at hb; omega),
            hu2_M _ (by rw [hprefLen] at hb; omega), hu1_M _ (by rw [hprefLen] at hb; omega), hstW b hb])
          (fun b hb => by
            rw [hprefLen, hmN]
            simp only [hdiOut_eq] at hb ⊢
            refine memRead_append_slice ?_ (fun c hc => by
              rw [List.length_append, List.length_append, hfSlotLen, hfSlotLen, hfSlotLen]
              have heq : p0 + 8 * di + (2 + 2 + 2) + c = p1 + 6 + c := rfl
              rw [heq]; exact hu4_W c hc) b hb
            refine memRead_append_slice ?_ (fun c hc => by
              rw [List.length_append, hfSlotLen, hfSlotLen]
              have heq : p0 + 8 * di + (2 + 2) + c = p1 + 4 + c := rfl
              rw [heq, hu4_M _ (by rw [hfSlotLen] at hc; omega)]; exact hu3_W c hc)
            refine memRead_append_slice
              (fun c hc => by
                have heq : p0 + 8 * di + c = p1 + c := rfl
                rw [heq, hu4_M _ (by rw [hfSlotLen] at hc; omega), hu3_M _ (by rw [hfSlotLen] at hc; omega),
                  hu2_M _ (by rw [hfSlotLen] at hc; omega)]; exact hu1_W c hc)
              (fun c hc => by
                rw [hfSlotLen]
                have heq : p0 + 8 * di + 2 + c = p1 + 2 + c := rfl
                rw [heq, hu4_M _ (by rw [hfSlotLen] at hc; omega), hu3_M _ (by rw [hfSlotLen] at hc; omega)]; exact hu2_W c hc)) a ha)
  have hout_eq : pref 9 = out := by unfold out emitFarBlockNat; rfl
  refine ⟨sEnd, hbEnd, hiE, hoE, hr21E, hPE, by simpa [hout_eq] using hWE, hME,
    hxEnd.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩

/-! #### Phase C5: Wire Setup, Middle-Block Loop, and Wire Sites Loop (`rStageCWireSites`) -/

private lemma triDirOfNat_le (a b c d : ℕ) : triDirOfNat a b c d ≤ 15 := by
  unfold triDirOfNat; split_ifs <;> omega

private def rStageCWireSetup1 : RAMProg 32 :=
  rSeq [
    rAssign 10 (.add (.add (.const 233) (.mul (.const 2) (.reg 6))) (.mul (.const 3) (.reg 8))),
    rAssign 11 (.load (.reg 10)),
    rAssign 12 (.load (.add (.reg 10) (.const 1))),
    rAssign 10 (.load (.add (.reg 10) (.const 2))),
    rIfNz (.eq (.reg 10) (.const 0)) (rStore (.const 215) (.const 1))
      (rIfNz (.eq (.reg 10) (.const 1)) (rStore (.const 215) (.mul (.const 2) (.reg 5)))
        (rStore (.const 215) (.mul (.const 3) (.reg 5)))),
    rAssign 13 (.load (.add (.const 233) (.mul (.const 2) (.reg 11)))),
    rAssign 14 (.load (.add (.const 234) (.mul (.const 2) (.reg 11)))),
    rAssign 15 (.load (.add (.const 233) (.mul (.const 2) (.reg 12)))),
    rAssign 16 (.load (.add (.const 234) (.mul (.const 2) (.reg 12)))),
    rTriDirOf 13 14 15 16 17,
    rStore (.const 212) (.reg 17),
    rAssign 15 (.load (.const 208)),
    rAssign 16 (.load (.const 211)),
    rStore (.const 213) (.add (.mul (.reg 15) (.reg 13)) (.reg 16)),
    rStore (.const 214) (.add (.mul (.reg 15) (.reg 14)) (.reg 16))
  ]

private lemma rStageCWireSetup1_execV {budget t h N numWires w V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (hw : w < numWires) (hM : 220 < M)
    (hcs : ∀ j < 2 * N, xs.getD (9 + j) 0 ≤ 2 * budget)
    (huN : xs.getD (9 + 2 * N + 3 * w) 0 < N)
    (hvN : xs.getD (9 + 2 * N + 3 * w + 1) 0 < N)
    (hh : 3 * h + 2 ≤ t)
    (hV : 233 + 2 * N + 3 * numWires + 10 * (20 * t + 1) * budget + 20 * t + 500 ≤ V)
    (hr5 : s.regs (uReg 5) = h) (hr6 : s.regs (uReg 6) = N) (hr8 : s.regs (uReg 8) = w)
    (h208 : memRead s.mem 208 = 20 * t + 1)
    (h211 : memRead s.mem 211 = 4 * (20 * t + 1) * budget + 200 - (20 * t + 1) * budget)
    (hmem : ∀ j < 2 * N + 3 * numWires, memRead s.mem (233 + j) = xs.getD (9 + j) 0) :
    let u := xs.getD (9 + 2 * N + 3 * w) 0
    let v := xs.getD (9 + 2 * N + 3 * w + 1) 0
    let kCode := xs.getD (9 + 2 * N + 3 * w + 2) 0
    let uX := xs.getD (9 + 2 * u) 0
    let uY := xs.getD (9 + 2 * u + 1) 0
    let vX := xs.getD (9 + 2 * v) 0
    let vY := xs.getD (9 + 2 * v + 1) 0
    let d := triDirOfNat uX uY vX vY
    let S_phys := 20 * t + 1
    let S_off := 4 * S_phys * budget + 200 - S_phys * budget
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 11) = u ∧ s'.regs (uReg 12) = v ∧ s'.regs (uReg 17) = d ∧
      (∀ r : UReg, r.val ≤ 9 ∨ r = 19 ∨ r = 21 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      memRead s'.mem 212 = d ∧
      memRead s'.mem 213 = S_phys * uX + S_off ∧
      memRead s'.mem 214 = S_phys * uY + S_off ∧
      memRead s'.mem 215 = wireExtraOfCode h kCode ∧
      (∀ addr, addr < 212 ∨ 216 ≤ addr → memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV rStageCWireSetup1 s s' 190 V M := by
  intro u v kCode uX uY vX vY d S_phys S_off
  have huX : uX ≤ 2 * budget := hcs (2 * u) (by omega)
  have huY : uY ≤ 2 * budget := by
    have := hcs (2 * u + 1) (by omega); dsimp only [uY]; rwa [show 9 + (2 * u + 1) = 9 + 2 * u + 1 by omega] at this
  have hvX : vX ≤ 2 * budget := hcs (2 * v) (by omega)
  have hvY : vY ≤ 2 * budget := by
    have := hcs (2 * v + 1) (by omega); dsimp only [vY]; rwa [show 9 + (2 * v + 1) = 9 + 2 * v + 1 by omega] at this
  have hmulX : S_phys * uX ≤ 2 * (S_phys * budget) := by
    have := Nat.mul_le_mul_left S_phys huX; rw [show S_phys * (2 * budget) = 2 * (S_phys * budget) by ring] at this; exact this
  have hmulY : S_phys * uY ≤ 2 * (S_phys * budget) := by
    have := Nat.mul_le_mul_left S_phys huY; rw [show S_phys * (2 * budget) = 2 * (S_phys * budget) by ring] at this; exact this
  have h4S : 4 * S_phys * budget = 4 * (S_phys * budget) := by ring
  have h10S : 10 * (20 * t + 1) * budget = 10 * (S_phys * budget) := by dsimp only [S_phys]; ring
  have h2b_le : 2 * budget ≤ 10 * (S_phys * budget) := by
    have : 2 * budget ≤ 2 * (S_phys * budget) := by
      have : 1 * budget ≤ S_phys * budget := Nat.mul_le_mul_right _ (by dsimp only [S_phys]; omega)
      omega
    omega
  -- Load edge base, u, v, kCode
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr10_1, hag1, hx1⟩ :=
    rAssign_execV (dst := 10) (e := .add (.add (.const 233) (.mul (.const 2) (.reg 6))) (.mul (.const 3) (.reg 8))) hs
      (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, RTerm.eval, hr6, hr8, max_le_iff]; and_intros <;> omega)
  have hr10_1' : s1.regs (uReg 10) = 233 + 2 * N + 3 * w := by rw [hr10_1]; simp [RTerm.eval, hr6, hr8]
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr11_2, hag2, hx2⟩ :=
    rAssign_execV (dst := 11) (e := .load (.reg 10)) hb1 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨hb1.1 _, hb1.memRead_le _⟩)
  have hr11_2' : s2.regs (uReg 11) = u := by
    rw [hr11_2, RTerm.eval, RTerm.eval, hm1, hr10_1', show 233 + 2 * N + 3 * w = 233 + (2 * N + 3 * w) by omega, hmem _ (by omega)]
    dsimp only [u]; congr 1; omega
  have hs2_10 : s2.regs (uReg 10) = 233 + 2 * N + 3 * w := by rw [hag2 10 (by decide), hr10_1']
  obtain ⟨s3, hb3, hm3, hi3, ho3, hr12_3, hag3, hx3⟩ :=
    rAssign_execV (dst := 12) (e := .load (.add (.reg 10) (.const 1))) hb2 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs2_10, max_le_iff]; exact ⟨by and_intros <;> omega, hb2.memRead_le _⟩)
  have hr12_3' : s3.regs (uReg 12) = v := by
    rw [hr12_3, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, hm2, hm1, hs2_10,
      show 233 + 2 * N + 3 * w + 1 = 233 + (2 * N + 3 * w + 1) by omega, hmem _ (by omega)]
    dsimp only [v]; congr 1; omega
  have hs3_10 : s3.regs (uReg 10) = 233 + 2 * N + 3 * w := by rw [hag3 10 (by decide), hs2_10]
  obtain ⟨s4, hb4, hm4, hi4, ho4, hr10_4, hag4, hx4⟩ :=
    rAssign_execV (dst := 10) (e := .load (.add (.reg 10) (.const 2))) hb3 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs3_10, max_le_iff]; exact ⟨by and_intros <;> omega, hb3.memRead_le _⟩)
  have hr10_4' : s4.regs (uReg 10) = kCode := by
    rw [hr10_4, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, hm3, hm2, hm1, hs3_10,
      show 233 + 2 * N + 3 * w + 2 = 233 + (2 * N + 3 * w + 2) by omega, hmem _ (by omega)]
    dsimp only [kCode]; congr 1; omega
  have hs4_mem : s4.mem = s.mem := by rw [hm4, hm3, hm2, hm1]
  have hs4_O : ∀ r : UReg, r ≠ 10 → r ≠ 11 → r ≠ 12 → s4.regs (uReg r) = s.regs (uReg r) :=
    fun r h10 h11 h12 => by rw [hag4 r h10, hag3 r h12, hag2 r h11, hag1 r h10]
  have hs4_5 : s4.regs (uReg 5) = h := by rw [hs4_O 5 (by decide) (by decide) (by decide), hr5]
  -- Store jExtra into mem[215]
  let Q5 : RAMState 32 → Prop := fun z =>
    z.mem = memWrite s.mem 215 (wireExtraOfCode h kCode) ∧ z.inp = s4.inp ∧ z.out = s4.out ∧
    (∀ r : UReg, z.regs (uReg r) = s4.regs (uReg r))
  obtain ⟨s5, hb5, hQ5, hx5⟩ :=
    rIfNz_execV (cond := .eq (.reg 10) (.const 0)) (K := 18) hb4 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hb4.1 _, by omega⟩, ?_⟩; split_ifs <;> omega) (P := Q5)
      (fun h0_nz t0 hbt0 hmt0 hit0 hot0 hagt0 => by
        have h0 : kCode = 0 := by simp only [RTerm.eval, hr10_4'] at h0_nz; split_ifs at h0_nz with hc <;> [exact hc; contradiction]
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hagt1, hext1⟩ :=
          rStore_execV (addr := .const 215) (val := .const 1) hbt0 (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp [RTerm.maxVal]; omega) (by simp [RTerm.maxVal]; omega) (by simp [RTerm.eval]; omega)
        exact ⟨t1, hbt1, ⟨by rw [hmt1, hmt0, hs4_mem, h0]; rfl, hit1.trans hit0, hot1.trans hot0,
          fun r => by rw [hagt1 (uReg r) r.isLt, hagt0 (uReg r) r.isLt]⟩, hext1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
      (fun h0_z t0 hbt0 hmt0 hit0 hot0 hagt0 => by
        have hn0 : kCode ≠ 0 := by simp only [RTerm.eval, hr10_4'] at h0_z; intro hc; rw [ite_eq_left hc] at h0_z; exact one_ne_zero h0_z
        have ht0_10 : t0.regs (uReg 10) = kCode := by rw [hagt0 (uReg 10) (by decide), hr10_4']
        obtain ⟨t1, hbt1, hQ1, hext1⟩ :=
          rIfNz_execV (cond := .eq (.reg 10) (.const 1)) (K := 8) hbt0 (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hbt0.1 _, by omega⟩, ?_⟩; split_ifs <;> omega) (P := Q5)
            (fun h1_nz u0 hbu0 hmu0 hiu0 hou0 hagu0 => by
              have h1 : kCode = 1 := by simp only [RTerm.eval, ht0_10] at h1_nz; split_ifs at h1_nz with hc <;> [exact hc; contradiction]
              have hu0_5 : u0.regs (uReg 5) = h := by rw [hagu0 (uReg 5) (by decide), hagt0 (uReg 5) (by decide), hs4_5]
              obtain ⟨u1, hbu1, hmu1, hiu1, hou1, hagu1, hexu1⟩ :=
                rStore_execV (addr := .const 215) (val := .mul (.const 2) (.reg 5)) hbu0 (by simp [RTerm.depth]) (by simp [RTerm.depth])
                  (by simp [RTerm.maxVal]; omega) (by simp only [RTerm.maxVal, RTerm.eval, hu0_5, max_le_iff]; and_intros <;> omega)
                  (by simp [RTerm.eval]; omega)
              exact ⟨u1, hbu1, ⟨by rw [hmu1, hmu0, hmt0, hs4_mem]; simp [RTerm.eval, hu0_5, wireExtraOfCode, h1],
                hiu1.trans (hiu0.trans hit0), hou1.trans (hou0.trans hot0),
                fun r => by rw [hagu1 (uReg r) r.isLt, hagu0 (uReg r) r.isLt, hagt0 (uReg r) r.isLt]⟩,
                hexu1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
            (fun h1_z u0 hbu0 hmu0 hiu0 hou0 hagu0 => by
              have hn1 : kCode ≠ 1 := by simp only [RTerm.eval, ht0_10] at h1_z; intro hc; rw [ite_eq_left hc] at h1_z; exact one_ne_zero h1_z
              have hu0_5 : u0.regs (uReg 5) = h := by rw [hagu0 (uReg 5) (by decide), hagt0 (uReg 5) (by decide), hs4_5]
              obtain ⟨u1, hbu1, hmu1, hiu1, hou1, hagu1, hexu1⟩ :=
                rStore_execV (addr := .const 215) (val := .mul (.const 3) (.reg 5)) hbu0 (by simp [RTerm.depth]) (by simp [RTerm.depth])
                  (by simp [RTerm.maxVal]; omega) (by simp only [RTerm.maxVal, RTerm.eval, hu0_5, max_le_iff]; and_intros <;> omega)
                  (by simp [RTerm.eval]; omega)
              exact ⟨u1, hbu1, ⟨by rw [hmu1, hmu0, hmt0, hs4_mem]; simp [RTerm.eval, hu0_5, wireExtraOfCode, hn0, hn1],
                hiu1.trans (hiu0.trans hit0), hou1.trans (hou0.trans hot0),
                fun r => by rw [hagu1 (uReg r) r.isLt, hagu0 (uReg r) r.isLt, hagt0 (uReg r) r.isLt]⟩,
                hexu1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
        exact ⟨t1, hbt1, hQ1, hext1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
  rcases hQ5 with ⟨hm5, hi5, ho5, hs5_r⟩
  have hs5_11 : s5.regs (uReg 11) = u := by rw [hs5_r 11, hag4 11 (by decide), hag3 11 (by decide), hr11_2']
  have hs5_12 : s5.regs (uReg 12) = v := by rw [hs5_r 12, hag4 12 (by decide), hr12_3']
  -- Load uX, uY, vX, vY
  obtain ⟨s6, hb6, hm6, hi6, ho6, hr13_6, hag6, hx6⟩ :=
    rAssign_execV (dst := 13) (e := .load (.add (.const 233) (.mul (.const 2) (.reg 11)))) hb5 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs5_11, max_le_iff]; exact ⟨by and_intros <;> omega, hb5.memRead_le _⟩)
  have hr13_6' : s6.regs (uReg 13) = uX := by
    rw [hr13_6, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, hs5_11, hm5,
      memRead_memWrite_ne _ _ _ _ (by omega), hmem (2 * u) (by omega)]
  have hs6_11 : s6.regs (uReg 11) = u := by rw [hag6 11 (by decide), hs5_11]
  obtain ⟨s7, hb7, hm7, hi7, ho7, hr14_7, hag7, hx7⟩ :=
    rAssign_execV (dst := 14) (e := .load (.add (.const 234) (.mul (.const 2) (.reg 11)))) hb6 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs6_11, max_le_iff]; exact ⟨by and_intros <;> omega, hb6.memRead_le _⟩)
  have hr14_7' : s7.regs (uReg 14) = uY := by
    rw [hr14_7, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, hs6_11, hm6, hm5,
      memRead_memWrite_ne _ _ _ _ (by omega), show 234 + 2 * u = 233 + (2 * u + 1) by omega, hmem (2 * u + 1) (by omega)]
    dsimp only [uY]; congr 1
  have hs7_12 : s7.regs (uReg 12) = v := by rw [hag7 12 (by decide), hag6 12 (by decide), hs5_12]
  obtain ⟨s8, hb8, hm8, hi8, ho8, hr15_8, hag8, hx8⟩ :=
    rAssign_execV (dst := 15) (e := .load (.add (.const 233) (.mul (.const 2) (.reg 12)))) hb7 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs7_12, max_le_iff]; exact ⟨by and_intros <;> omega, hb7.memRead_le _⟩)
  have hr15_8' : s8.regs (uReg 15) = vX := by
    rw [hr15_8, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, hs7_12, hm7, hm6, hm5,
      memRead_memWrite_ne _ _ _ _ (by omega), hmem (2 * v) (by omega)]
  have hs8_12 : s8.regs (uReg 12) = v := by rw [hag8 12 (by decide), hs7_12]
  obtain ⟨s9, hb9, hm9, hi9, ho9, hr16_9, hag9, hx9⟩ :=
    rAssign_execV (dst := 16) (e := .load (.add (.const 234) (.mul (.const 2) (.reg 12)))) hb8 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs8_12, max_le_iff]; exact ⟨by and_intros <;> omega, hb8.memRead_le _⟩)
  have hr16_9' : s9.regs (uReg 16) = vY := by
    rw [hr16_9, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, RTerm.eval, hs8_12, hm8, hm7, hm6, hm5,
      memRead_memWrite_ne _ _ _ _ (by omega), show 234 + 2 * v = 233 + (2 * v + 1) by omega, hmem (2 * v + 1) (by omega)]
    dsimp only [vY]; congr 1
  have hs9_13 : s9.regs (uReg 13) = uX := by rw [hag9 13 (by decide), hag8 13 (by decide), hag7 13 (by decide), hr13_6']
  have hs9_14 : s9.regs (uReg 14) = uY := by rw [hag9 14 (by decide), hag8 14 (by decide), hr14_7']
  have hs9_15 : s9.regs (uReg 15) = vX := by rw [hag9 15 (by decide), hr15_8']
  -- Compute d := triDirOfNat uX uY vX vY and store at 212
  obtain ⟨s10, hb10, hm10, hi10, ho10, hr17_10, hag10, hx10⟩ :=
    rTriDirOf_execV (rUX := 13) (rUY := 14) (rVX := 15) (rVY := 16) (rOut := 17)
      (by decide) (by decide) (by decide) (by decide) hb9 (by omega)
      (by omega) (by omega) (by omega) (by omega) hs9_13 hs9_14 hs9_15 hr16_9'
  obtain ⟨s11, hb11, hm11, hi11, ho11, hag11, hx11⟩ :=
    rStore_execV (addr := .const 212) (val := .reg 17) hb10 (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]; omega) (by simp [RTerm.maxVal]; exact hb10.1 _) (by simp [RTerm.eval]; omega)
  have hm11' : s11.mem = memWrite (memWrite s.mem 215 (wireExtraOfCode h kCode)) 212 d := by
    rw [hm11, hm10, hm9, hm8, hm7, hm6, hm5]; simp [RTerm.eval, hr17_10, d]
  -- Load S_phys, S_off and store origX, origY at 213, 214
  obtain ⟨s12, hb12, hm12, hi12, ho12, hr15_12, hag12, hx12⟩ :=
    rAssign_execV (dst := 15) (e := .load (.const 208)) hb11 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hb11.memRead_le _⟩)
  have hr15_12' : s12.regs (uReg 15) = S_phys := by
    rw [hr15_12, RTerm.eval, RTerm.eval, hm11', memRead_memWrite_ne _ _ _ _ (by decide),
      memRead_memWrite_ne _ _ _ _ (by decide), h208]
  obtain ⟨s13, hb13, hm13, hi13, ho13, hr16_13, hag13, hx13⟩ :=
    rAssign_execV (dst := 16) (e := .load (.const 211)) hb12 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; exact ⟨by omega, hb12.memRead_le _⟩)
  have hr16_13' : s13.regs (uReg 16) = S_off := by
    rw [hr16_13, RTerm.eval, RTerm.eval, hm12, hm11', memRead_memWrite_ne _ _ _ _ (by decide),
      memRead_memWrite_ne _ _ _ _ (by decide), h211]
  have hs13_15 : s13.regs (uReg 15) = S_phys := by rw [hag13 15 (by decide), hr15_12']
  have hs13_13 : s13.regs (uReg 13) = uX := by
    rw [hag13 13 (by decide), hag12 13 (by decide), hag11 (uReg 13) (by decide), hag10 13 (by decide), hs9_13]
  have hs13_14 : s13.regs (uReg 14) = uY := by
    rw [hag13 14 (by decide), hag12 14 (by decide), hag11 (uReg 14) (by decide), hag10 14 (by decide), hs9_14]
  obtain ⟨s14, hb14, hm14, hi14, ho14, hag14, hx14⟩ :=
    rStore_execV (addr := .const 213) (val := .add (.mul (.reg 15) (.reg 13)) (.reg 16)) hb13
      (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]; omega)
      (by simp only [RTerm.maxVal, RTerm.eval, hs13_15, hs13_13, hr16_13', max_le_iff]
          and_intros <;> (dsimp only [S_off] at *; omega))
      (by simp [RTerm.eval]; omega)
  have hs14_15 : s14.regs (uReg 15) = S_phys := by rw [hag14 (uReg 15) (by decide), hs13_15]
  have hs14_14 : s14.regs (uReg 14) = uY := by rw [hag14 (uReg 14) (by decide), hs13_14]
  have hs14_16 : s14.regs (uReg 16) = S_off := by rw [hag14 (uReg 16) (by decide), hr16_13']
  obtain ⟨s15, hb15, hm15, hi15, ho15, hag15, hx15⟩ :=
    rStore_execV (addr := .const 214) (val := .add (.mul (.reg 15) (.reg 14)) (.reg 16)) hb14
      (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]; omega)
      (by simp only [RTerm.maxVal, RTerm.eval, hs14_15, hs14_14, hs14_16, max_le_iff]
          and_intros <;> (dsimp only [S_off] at *; omega))
      (by simp [RTerm.eval]; omega)
  have hmemF : s15.mem = memWrite (memWrite (memWrite (memWrite s.mem 215 (wireExtraOfCode h kCode)) 212 d)
      213 (S_phys * uX + S_off)) 214 (S_phys * uY + S_off) := by
    rw [hm15, hm14, hm13, hm12, hm11']; simp [RTerm.eval, hs13_15, hs13_13, hr16_13', hs14_15, hs14_14, hs14_16]
  have hs15_O : ∀ r : UReg, r ≠ 13 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 → s15.regs (uReg r) = s5.regs (uReg r) :=
    fun r h13 h14 h15 h16 h17 => by
      rw [hag15 (uReg r) r.isLt, hag14 (uReg r) r.isLt, hag13 r h16, hag12 r h15, hag11 (uReg r) r.isLt,
        hag10 r h17, hag9 r h16, hag8 r h15, hag7 r h14, hag6 r h13]
  have hx_all := hx1.seq (hx2.seq (hx3.seq (hx4.seq (hx5.seq (hx6.seq (hx7.seq (hx8.seq (hx9.seq
    (hx10.seq (hx11.seq (hx12.seq (hx13.seq (hx14.seq hx15)))))))))))))
  refine ⟨s15, hb15,
    by rw [hi15, hi14, hi13, hi12, hi11, hi10, hi9, hi8, hi7, hi6, hi5, hi4, hi3, hi2, hi1],
    by rw [ho15, ho14, ho13, ho12, ho11, ho10, ho9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1],
    by rw [hs15_O 11 (by decide) (by decide) (by decide) (by decide) (by decide), hs5_11],
    by rw [hs15_O 12 (by decide) (by decide) (by decide) (by decide) (by decide), hs5_12],
    by rw [hag15 (uReg 17) (by decide), hag14 (uReg 17) (by decide), hag13 17 (by decide), hag12 17 (by decide),
           hag11 (uReg 17) (by decide), hr17_10],
    fun r hr => by
      have hne : r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 17 := by
        rcases hr with h | rfl | rfl
        · exact ⟨uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
            uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega),
            uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega)⟩
        · decide
        · decide
      rw [hs15_O r hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2,
        hs5_r r, hs4_O r hne.1 hne.2.1 hne.2.2.1],
    by rw [hmemF, memRead_memWrite_ne _ _ _ _ (by decide), memRead_memWrite_ne _ _ _ _ (by decide), memRead_memWrite_self],
    by rw [hmemF, memRead_memWrite_ne _ _ _ _ (by decide), memRead_memWrite_self],
    by rw [hmemF, memRead_memWrite_self],
    by rw [hmemF, memRead_memWrite_ne _ _ _ _ (by decide), memRead_memWrite_ne _ _ _ _ (by decide),
           memRead_memWrite_ne _ _ _ _ (by decide), memRead_memWrite_self],
    fun addr haddr => by
      rw [hmemF, memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega),
        memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega)],
    hx_all.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩

private def rStageCWireSetup2 : RAMProg 32 :=
  rSeq [
    rCenterRot 3 11 13 14,
    rCenterRot 3 12 14 15,
    rIfNz (.eq (.mod (.add (.reg 17) (.const 3)) (.const 6)) (.reg 14))
      (rStore (.const 216) (.const 136)) (rStore (.const 216) (.const 64)),
    rIfNz (.eq (.reg 17) (.reg 13))
      (rStore (.const 217) (.const 136)) (rStore (.const 217) (.const 64)),
    rStore (.const 218) (.const 9),
    rStore (.const 219) (.const 0)
  ]

private lemma rStageCWireSetup2_execV {q u v d V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (hq12 : 12 ≤ q) (hd : d ≤ 15) (hM : 220 < M)
    (hV : 12 * q + 250 ≤ V)
    (hr3 : s.regs (uReg 3) = q) (hr11 : s.regs (uReg 11) = u) (hr12 : s.regs (uReg 12) = v) (hr17 : s.regs (uReg 17) = d) :
    let rotU := centerRotNat q u
    let rotV := centerRotNat q v
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ r : UReg, r.val ≤ 9 ∨ r = 19 ∨ r = 21 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      memRead s'.mem 216 = (if (d + 3) % 6 = rotV then 136 else 64) ∧
      memRead s'.mem 217 = (if d = rotU then 136 else 64) ∧
      memRead s'.mem 218 = 9 ∧
      memRead s'.mem 219 = 0 ∧
      (∀ addr, addr < 216 ∨ 220 ≤ addr → memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV rStageCWireSetup2 s s' 190 V M := by
  intro rotU rotV
  obtain ⟨s1, hb1, hm1, hi1, ho1, hr13_1, hag1, hx1⟩ :=
    rCenterRot_execV (rQ := 3) (rIdx := 11) (rOut := 13) (rTmp := 14)
      (by decide) (by decide) (by decide) hs hq12 (by omega) hr3 hr11
  obtain ⟨s2, hb2, hm2, hi2, ho2, hr14_2, hag2, hx2⟩ :=
    rCenterRot_execV (rQ := 3) (rIdx := 12) (rOut := 14) (rTmp := 15)
      (by decide) (by decide) (by decide) hb1 hq12 (by omega)
      (by rw [hag1 3 (by decide) (by decide), hr3]) (by rw [hag1 12 (by decide) (by decide), hr12])
  have hs2_mem : s2.mem = s.mem := hm2.trans hm1
  have hs2_13 : s2.regs (uReg 13) = rotU := by rw [hag2 13 (by decide) (by decide), hr13_1]
  have hs2_17 : s2.regs (uReg 17) = d := by rw [hag2 17 (by decide) (by decide), hag1 17 (by decide) (by decide), hr17]
  have hrotV_V : rotV ≤ V := by dsimp only [rotV]; rw [← hr14_2]; exact hb2.1 _
  -- Store teBlk at 216
  let Q3 : RAMState 32 → Prop := fun z =>
    z.mem = memWrite s.mem 216 (if (d + 3) % 6 = rotV then 136 else 64) ∧ z.inp = s2.inp ∧ z.out = s2.out ∧
    (∀ r : UReg, z.regs (uReg r) = s2.regs (uReg r))
  obtain ⟨s3, hb3, hQ3, hx3⟩ :=
    rIfNz_execV (cond := .eq (.mod (.add (.reg 17) (.const 3)) (.const 6)) (.reg 14)) (K := 6) hb2 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, hs2_17, hr14_2, max_le_iff]
          and_intros <;> (try split_ifs) <;> omega) (P := Q3)
      (fun hnz t0 hbt0 hmt0 hit0 hot0 hagt0 => by
        have heq : (d + 3) % 6 = rotV := by
          simp only [RTerm.eval, hs2_17, hr14_2] at hnz; split_ifs at hnz with h <;> [exact h; contradiction]
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hagt1, hext1⟩ :=
          rStore_execV (addr := .const 216) (val := .const 136) hbt0 (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp [RTerm.maxVal]; omega) (by simp [RTerm.maxVal]; omega) (by simp [RTerm.eval]; omega)
        exact ⟨t1, hbt1, ⟨by rw [hmt1, hmt0, hs2_mem, ite_eq_left heq]; rfl, hit1.trans hit0, hot1.trans hot0,
          fun r => by rw [hagt1 (uReg r) r.isLt, hagt0 (uReg r) r.isLt]⟩, hext1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
      (fun hz t0 hbt0 hmt0 hit0 hot0 hagt0 => by
        have hne : (d + 3) % 6 ≠ rotV := by
          simp only [RTerm.eval, hs2_17, hr14_2] at hz; intro hc; rw [ite_eq_left hc] at hz; exact one_ne_zero hz
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hagt1, hext1⟩ :=
          rStore_execV (addr := .const 216) (val := .const 64) hbt0 (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp [RTerm.maxVal]; omega) (by simp [RTerm.maxVal]; omega) (by simp [RTerm.eval]; omega)
        exact ⟨t1, hbt1, ⟨by rw [hmt1, hmt0, hs2_mem, ite_eq_right hne]; rfl, hit1.trans hit0, hot1.trans hot0,
          fun r => by rw [hagt1 (uReg r) r.isLt, hagt0 (uReg r) r.isLt]⟩, hext1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
  rcases hQ3 with ⟨hm3, hi3, ho3, hs3_r⟩
  have hs3_13 : s3.regs (uReg 13) = rotU := by rw [hs3_r 13, hs2_13]
  have hs3_17 : s3.regs (uReg 17) = d := by rw [hs3_r 17, hs2_17]
  -- Store tsBlk at 217
  let Q4 : RAMState 32 → Prop := fun z =>
    z.mem = memWrite s3.mem 217 (if d = rotU then 136 else 64) ∧ z.inp = s3.inp ∧ z.out = s3.out ∧
    (∀ r : UReg, z.regs (uReg r) = s3.regs (uReg r))
  obtain ⟨s4, hb4, hQ4, hx4⟩ :=
    rIfNz_execV (cond := .eq (.reg 17) (.reg 13)) (K := 6) hb3 (by simp [RTerm.depth])
      (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hb3.1 _, hb3.1 _⟩, ?_⟩; split_ifs <;> omega) (P := Q4)
      (fun hnz t0 hbt0 hmt0 hit0 hot0 hagt0 => by
        have heq : d = rotU := by simp only [RTerm.eval, hs3_17, hs3_13] at hnz; split_ifs at hnz with h <;> [exact h; contradiction]
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hagt1, hext1⟩ :=
          rStore_execV (addr := .const 217) (val := .const 136) hbt0 (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp [RTerm.maxVal]; omega) (by simp [RTerm.maxVal]; omega) (by simp [RTerm.eval]; omega)
        exact ⟨t1, hbt1, ⟨by rw [hmt1, hmt0, ite_eq_left heq]; rfl, hit1.trans hit0, hot1.trans hot0,
          fun r => by rw [hagt1 (uReg r) r.isLt, hagt0 (uReg r) r.isLt]⟩, hext1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
      (fun hz t0 hbt0 hmt0 hit0 hot0 hagt0 => by
        have hne : d ≠ rotU := by simp only [RTerm.eval, hs3_17, hs3_13] at hz; intro hc; rw [ite_eq_left hc] at hz; exact one_ne_zero hz
        obtain ⟨t1, hbt1, hmt1, hit1, hot1, hagt1, hext1⟩ :=
          rStore_execV (addr := .const 217) (val := .const 64) hbt0 (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp [RTerm.maxVal]; omega) (by simp [RTerm.maxVal]; omega) (by simp [RTerm.eval]; omega)
        exact ⟨t1, hbt1, ⟨by rw [hmt1, hmt0, ite_eq_right hne]; rfl, hit1.trans hit0, hot1.trans hot0,
          fun r => by rw [hagt1 (uReg r) r.isLt, hagt0 (uReg r) r.isLt]⟩, hext1.mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
  rcases hQ4 with ⟨hm4, hi4, ho4, hs4_r⟩
  -- Store 9 at 218 and 0 at 219
  obtain ⟨s5, hb5, hm5, hi5, ho5, hag5, hx5⟩ :=
    rStore_execV (addr := .const 218) (val := .const 9) hb4 (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]; omega) (by simp [RTerm.maxVal]; omega) (by simp [RTerm.eval]; omega)
  obtain ⟨s6, hb6, hm6, hi6, ho6, hag6, hx6⟩ :=
    rStore_execV (addr := .const 219) (val := .const 0) hb5 (by simp [RTerm.depth]) (by simp [RTerm.depth])
      (by simp [RTerm.maxVal]; omega) (by simp [RTerm.maxVal]) (by simp [RTerm.eval]; omega)
  have hmemF : s6.mem = memWrite (memWrite (memWrite (memWrite s.mem 216 (if (d + 3) % 6 = rotV then 136 else 64))
      217 (if d = rotU then 136 else 64)) 218 9) 219 0 := by
    rw [hm6, hm5, hm4, hm3]; rfl
  refine ⟨s6, hb6,
    by rw [hi6, hi5, hi4, hi3, hi2, hi1],
    by rw [ho6, ho5, ho4, ho3, ho2, ho1],
    fun r hr => by
      have hne : r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 15 := by
        rcases hr with h | rfl | rfl
        · exact ⟨uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega), uReg_ne_of_val_ne (by omega)⟩
        · decide
        · decide
      rw [hag6 (uReg r) r.isLt, hag5 (uReg r) r.isLt, hs4_r r, hs3_r r, hag2 r hne.2.1 hne.2.2, hag1 r hne.1 hne.2.1],
    by rw [hmemF, memRead_memWrite_ne _ _ _ _ (by decide), memRead_memWrite_ne _ _ _ _ (by decide),
           memRead_memWrite_ne _ _ _ _ (by decide), memRead_memWrite_self],
    by rw [hmemF, memRead_memWrite_ne _ _ _ _ (by decide), memRead_memWrite_ne _ _ _ _ (by decide), memRead_memWrite_self],
    by rw [hmemF, memRead_memWrite_ne _ _ _ _ (by decide), memRead_memWrite_self],
    by rw [hmemF, memRead_memWrite_self],
    fun addr haddr => by
      rw [hmemF, memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega),
        memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega)],
    (hx1.seq (hx2.seq (hx3.seq (hx4.seq (hx5.seq hx6))))).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩

private def rStageCWireMidLoop : RAMProg 32 :=
  rFor 10 11 (.sub (.reg 4) (.const 2)) (rSeq [
    rIfNz (.lt (.reg 10) (.load (.const 215)))
      (rSeq [rStore (.const 217) (.const 64), rStore (.const 218) (.const 9)])
      (rSeq [rStore (.const 217) (.const 0), rStore (.const 218) (.const 8)]),
    rStore (.const 219) (.mul (.const 20) (.add (.reg 10) (.const 1))),
    rStageCEmitFwdBlock
  ])

private lemma rStageCWireMidLoop_execV {t S_loc S_big d origX origY jExtra p0 V M : ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (ht12 : 12 ≤ t) (hSloc : S_loc = 20 * t + 50) (hp0_ge : 224 ≤ p0)
    (hM : p0 + ((List.range (t - 2)).flatMap fun idx =>
        emitFwdBlockNat S_loc S_big d origX origY (if idx < jExtra then 64 else 0) (if idx < jExtra then 9 else 8) (20 * (idx + 1))).length < M)
    (hV1 : p0 + ((List.range (t - 2)).flatMap fun idx =>
        emitFwdBlockNat S_loc S_big d origX origY (if idx < jExtra then 64 else 0) (if idx < jExtra then 9 else 8) (20 * (idx + 1))).length + 4 * S_loc + 220 ≤ V)
    (hV3 : 2 * max S_big (origX + 3 * S_loc) + 2 ≤ V) (hV4 : 2 * max S_big (origY + 3 * S_loc) + 2 ≤ V)
    (hr4 : s.regs (uReg 4) = t) (hr21 : s.regs (uReg 21) = p0)
    (hrom : ∀ j < 208, memRead s.mem j = dwBlockRom.getD j 0)
    (h209 : memRead s.mem 209 = S_big) (h210 : memRead s.mem 210 = S_loc)
    (h212 : memRead s.mem 212 = d) (h213 : memRead s.mem 213 = origX) (h214 : memRead s.mem 214 = origY)
    (h215 : memRead s.mem 215 = jExtra) :
    let out := (List.range (t - 2)).flatMap fun idx =>
      emitFwdBlockNat S_loc S_big d origX origY (if idx < jExtra then 64 else 0) (if idx < jExtra then 9 else 8) (20 * (idx + 1))
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 21) = p0 + out.length ∧
      (∀ r : UReg, r.val ≤ 9 ∨ r = 19 ∨ r = 23 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      (∀ a (ha : a < out.length), memRead s'.mem (p0 + a) = out[a]'ha) ∧
      (∀ addr, addr < 217 ∨ (220 ≤ addr ∧ addr < p0) → memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV rStageCWireMidLoop s s' (6500 * t + 20) V M := by
  intro out
  let blkOut : ℕ → List ℕ := fun idx =>
    emitFwdBlockNat S_loc S_big d origX origY (if idx < jExtra then 64 else 0) (if idx < jExtra then 9 else 8) (20 * (idx + 1))
  let pref : ℕ → List ℕ := fun k => (List.range k).flatMap blkOut
  have hpref_mono : ∀ a b, a ≤ b → (pref a).length ≤ (pref b).length := by
    intro a b hab
    induction b with
    | zero => have : a = 0 := (by omega); subst this; exact le_rfl
    | succ b ih =>
      by_cases hle : a ≤ b
      · refine le_trans (ih hle) ?_
        dsimp only [pref]; rw [List.range_succ, List.flatMap_append, List.length_append]; omega
      · have : a = b + 1 := (by omega); subst this; exact le_rfl
  obtain ⟨sEnd, hbEnd, ⟨hiE, hoE, _, _, hr21E, hPE, hWE, hME⟩, hxEnd⟩ :=
    rFor_execV (i := 10) (limReg := 11) (lim := .sub (.reg 4) (.const 2)) (N := t - 2) (K := 6450) (by decide) hs (by omega)
      (by simp [RTerm.depth]) (by simp only [RTerm.maxVal, RTerm.eval, hr4, max_le_iff]; and_intros <;> omega)
      (by simp [RTerm.eval, hr4])
      (inv := fun k st =>
        st.inp = s.inp ∧ st.out = s.out ∧ st.regs (uReg 10) = k ∧ st.regs (uReg 11) = t - 2 ∧
        st.regs (uReg 21) = p0 + (pref k).length ∧
        (∀ r : UReg, r.val ≤ 9 ∨ r = 19 ∨ r = 23 → st.regs (uReg r) = s.regs (uReg r)) ∧
        (∀ a (ha : a < (pref k).length), memRead st.mem (p0 + a) = (pref k)[a]'ha) ∧
        (∀ addr, addr < 217 ∨ (220 ≤ addr ∧ addr < p0) → memRead st.mem addr = memRead s.mem addr))
      (fun s0 _ hm0 hi0 ho0 h11 h10 hrest0 =>
        ⟨hi0, ho0, h10, h11, by rw [hrest0 21 (by decide) (by decide), hr21]; simp [pref],
         fun r hr => hrest0 r (uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega)))
           (uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega))),
         fun _ ha => by simp [pref] at ha, fun addr _ => by rw [hm0]⟩)
      (fun idx st hidx hst ⟨hist, host, hst10, hst11, hst21, hstP, hstW, hstM⟩ => by
        refine ⟨hst10, hst11, ?_⟩
        set blkB := if idx < jExtra then 64 else 0
        set nD := if idx < jExtra then 9 else 8
        have hblkB_le : blkB + 8 * nD ≤ 208 := by dsimp only [blkB, nD]; split_ifs <;> omega
        have hnD_le : nD ≤ 9 := by dsimp only [nD]; split_ifs <;> omega
        have hxSh : 20 * (idx + 1) + 20 ≤ S_loc := by omega
        have hlen_next : (pref idx).length + 8 * nD = (pref (idx + 1)).length := by
          dsimp only [pref]; rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
          dsimp only [blkOut]; rw [emitFwdBlockNat_len]
        have hlen_le_out : (pref idx).length + 8 * nD ≤ out.length := by
          rw [hlen_next]; exact hpref_mono (idx + 1) (t - 2) (by omega)
        dsimp only [out] at hlen_le_out
        have hst215 : memRead st.mem 215 = jExtra := by rw [hstM 215 (Or.inl (by omega)), h215]
        -- Step 1: set mem[217] = blkB, mem[218] = nD
        let Q1 : RAMState 32 → Prop := fun z =>
          z.mem = memWrite (memWrite st.mem 217 blkB) 218 nD ∧ z.inp = st.inp ∧ z.out = st.out ∧
          (∀ r : UReg, z.regs (uReg r) = st.regs (uReg r))
        obtain ⟨u1, hbu1, hQ1, hexu1⟩ :=
          rIfNz_execV (cond := .lt (.reg 10) (.load (.const 215))) (K := 10) hst (by simp [RTerm.depth])
            (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]
                refine ⟨⟨hst.1 _, ⟨by omega, hst.memRead_le _⟩⟩, ?_⟩; split_ifs <;> omega) (P := Q1)
            (fun hnz a0 hba0 hma0 hia0 hoa0 haga0 => by
              have hlt : idx < jExtra := by
                simp only [RTerm.eval, hst10, hst215] at hnz; split_ifs at hnz with h <;> [exact h; contradiction]
              obtain ⟨a1, hba1, hma1, hia1, hoa1, haga1, hexa1⟩ :=
                rStore_execV (addr := .const 217) (val := .const 64) hba0 (by simp [RTerm.depth]) (by simp [RTerm.depth])
                  (by simp [RTerm.maxVal]; omega) (by simp [RTerm.maxVal]; omega) (by simp [RTerm.eval]; omega)
              obtain ⟨a2, hba2, hma2, hia2, hoa2, haga2, hexa2⟩ :=
                rStore_execV (addr := .const 218) (val := .const 9) hba1 (by simp [RTerm.depth]) (by simp [RTerm.depth])
                  (by simp [RTerm.maxVal]; omega) (by simp [RTerm.maxVal]; omega) (by simp [RTerm.eval]; omega)
              exact ⟨a2, hba2, ⟨by rw [hma2, hma1, hma0]; simp [RTerm.eval, blkB, nD, hlt],
                hia2.trans (hia1.trans hia0), hoa2.trans (hoa1.trans hoa0),
                fun r => by rw [haga2 (uReg r) r.isLt, haga1 (uReg r) r.isLt, haga0 (uReg r) r.isLt]⟩,
                (hexa1.seq hexa2).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
            (fun hz a0 hba0 hma0 hia0 hoa0 haga0 => by
              have hnlt : ¬ idx < jExtra := by
                simp only [RTerm.eval, hst10, hst215] at hz; intro hc; rw [ite_eq_left hc] at hz; exact one_ne_zero hz
              obtain ⟨a1, hba1, hma1, hia1, hoa1, haga1, hexa1⟩ :=
                rStore_execV (addr := .const 217) (val := .const 0) hba0 (by simp [RTerm.depth]) (by simp [RTerm.depth])
                  (by simp [RTerm.maxVal]; omega) (by simp [RTerm.maxVal]) (by simp [RTerm.eval]; omega)
              obtain ⟨a2, hba2, hma2, hia2, hoa2, haga2, hexa2⟩ :=
                rStore_execV (addr := .const 218) (val := .const 8) hba1 (by simp [RTerm.depth]) (by simp [RTerm.depth])
                  (by simp [RTerm.maxVal]; omega) (by simp [RTerm.maxVal]; omega) (by simp [RTerm.eval]; omega)
              exact ⟨a2, hba2, ⟨by rw [hma2, hma1, hma0]; simp [RTerm.eval, blkB, nD, hnlt],
                hia2.trans (hia1.trans hia0), hoa2.trans (hoa1.trans hoa0),
                fun r => by rw [haga2 (uReg r) r.isLt, haga1 (uReg r) r.isLt, haga0 (uReg r) r.isLt]⟩,
                (hexa1.seq hexa2).mono (by simp [RTerm.steps]) le_rfl le_rfl⟩)
        rcases hQ1 with ⟨hmu1, hiu1, hou1, hu1_r⟩
        have hu1_10 : u1.regs (uReg 10) = idx := by rw [hu1_r 10, hst10]
        -- Step 2: set mem[219] = 20 * (idx + 1)
        obtain ⟨u2, hbu2, hmu2, hiu2, hou2, hagu2, hexu2⟩ :=
          rStore_execV (addr := .const 219) (val := .mul (.const 20) (.add (.reg 10) (.const 1))) hbu1
            (by simp [RTerm.depth]) (by simp [RTerm.depth])
            (by simp [RTerm.maxVal]; omega)
            (by simp only [RTerm.maxVal, RTerm.eval, hu1_10, max_le_iff]; and_intros <;> omega)
            (by simp [RTerm.eval]; omega)
        have hmu2' : u2.mem = memWrite (memWrite (memWrite st.mem 217 blkB) 218 nD) 219 (20 * (idx + 1)) := by
          rw [hmu2, hmu1]; simp [RTerm.eval, hu1_10]
        have hu2_M_other : ∀ addr, addr < 217 ∨ 220 ≤ addr → memRead u2.mem addr = memRead st.mem addr := fun addr ha => by
          rw [hmu2', memRead_memWrite_ne _ _ _ _ (by omega), memRead_memWrite_ne _ _ _ _ (by omega),
            memRead_memWrite_ne _ _ _ _ (by omega)]
        -- Step 3: emit forward block
        obtain ⟨u3, hbu3, hiu3, hou3, hu3_21, hagu3, hu3_W, hu3_M, hexu3⟩ :=
          rStageCEmitFwdBlock_execV (S_loc := S_loc) (S_big := S_big) (d := d) (origX := origX) (origY := origY)
            (blkBase := blkB) (nD := nD) (xShift := 20 * (idx + 1)) (p0 := p0 + (pref idx).length)
            hbu2 hblkB_le hxSh (by omega) (by omega) (by omega) (by omega) hV3 hV4
            (by rw [hagu2 (uReg 21) (by decide), hu1_r 21, hst21])
            (fun j hj => by rw [hu2_M_other j (Or.inl (by omega)), hstM j (Or.inl (by omega)), hrom j hj])
            (by rw [hu2_M_other 209 (Or.inl (by omega)), hstM 209 (Or.inl (by omega)), h209])
            (by rw [hu2_M_other 210 (Or.inl (by omega)), hstM 210 (Or.inl (by omega)), h210])
            (by rw [hu2_M_other 212 (Or.inl (by omega)), hstM 212 (Or.inl (by omega)), h212])
            (by rw [hu2_M_other 213 (Or.inl (by omega)), hstM 213 (Or.inl (by omega)), h213])
            (by rw [hu2_M_other 214 (Or.inl (by omega)), hstM 214 (Or.inl (by omega)), h214])
            (by rw [hmu2', memRead_memWrite_ne _ _ _ _ (by decide), memRead_memWrite_ne _ _ _ _ (by decide), memRead_memWrite_self])
            (by rw [hmu2', memRead_memWrite_ne _ _ _ _ (by decide), memRead_memWrite_self])
            (by rw [hmu2', memRead_memWrite_self])
        have hu3_O : ∀ r : UReg, r.val ≤ 11 ∨ r = 19 ∨ r = 23 → u3.regs (uReg r) = st.regs (uReg r) := fun r hr => by
          rw [hagu3 r hr, hagu2 (uReg r) r.isLt, hu1_r r]
        refine ⟨u3, hbu3, by rw [hu3_O 10 (Or.inl (by decide)), hst10], by rw [hu3_O 11 (Or.inl (by decide)), hst11],
          (hexu1.seq (hexu2.seq hexu3)).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl,
          fun stN hmN hiN hoN hr10N hagN => ?_⟩
        refine ⟨hiN.trans (hiu3.trans (hiu2.trans (hiu1.trans hist))),
          hoN.trans (hou3.trans (hou2.trans (hou1.trans host))),
          hr10N, by rw [hagN 11 (by decide), hu3_O 11 (Or.inl (by decide)), hst11],
          by rw [hagN 21 (by decide), hu3_21, ← hlen_next]; omega,
          fun r hr => by
            have h10 : r ≠ 10 := uReg_ne_of_val_ne (by rcases hr with h | rfl | rfl <;> (dsimp; omega))
            have hr' : r.val ≤ 11 ∨ r = 19 ∨ r = 23 := by
              rcases hr with h | rfl | rfl; exact Or.inl (by omega); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
            rw [hagN r h10, hu3_O r hr', hstP r hr],
          ?_, fun addr haddr => by
            rw [hmN, hu3_M addr (by rcases haddr with h | ⟨_, h⟩ <;> omega),
              hu2_M_other addr (by rcases haddr with h | ⟨h, _⟩; exact Or.inl h; exact Or.inr (by omega)), hstM addr haddr]⟩
        have hsucc : pref (idx + 1) = pref idx ++ blkOut idx := by
          dsimp only [pref]; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        intro a ha; simp only [hsucc] at ha ⊢
        exact memRead_append_slice
          (fun b hb => by
            rw [hmN, hu3_M _ (by omega), hu2_M_other _ (Or.inr (by omega)), hstW b hb])
          (fun b hb => by rw [hmN]; exact hu3_W b hb) a ha)
  have hstep_le : (t - 2) * (6450 + 4) ≤ 6500 * t := by omega
  refine ⟨sEnd, hbEnd, hiE, hoE, hr21E, hPE, hWE, hME,
    hxEnd.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

private def rStageCWireSites : RAMProg 32 :=
  rFor 8 9 (.reg 7) (rSeq [
    rStageCWireSetup1,
    rStageCWireSetup2,
    rStageCEmitFwdBlock,
    rStageCWireMidLoop,
    rStageCEmitFarBlock
  ])

private lemma stageC_wire_step_le (t : ℕ) :
    190 + (190 + (710 * 9 + 20 + (6500 * t + 20 + 6400))) ≤ 6500 * t + 13300 := by omega

private lemma rStageCWireSites_execV {budget q t h N numWires p0 V M : ℕ} {xs : List ℕ} {s : RAMState 32}
    (hs : ValBounded s V M) (hq12 : 12 ≤ q) (ht12 : 12 ≤ t) (hh : 3 * h + 2 ≤ t)
    (hp0_ge : 233 + 2 * N + 3 * numWires ≤ p0)
    (hcs : ∀ j < 2 * N, xs.getD (9 + j) 0 ≤ 2 * budget)
    (hes : ∀ w < numWires, xs.getD (9 + 2 * N + 3 * w) 0 < N ∧
                           xs.getD (9 + 2 * N + 3 * w + 1) 0 < N ∧
                           xs.getD (9 + 2 * N + 3 * w + 2) 0 ≤ 2)
    (hM : p0 + ((List.range numWires).flatMap (emitWireSitesNat budget q t h xs N)).length < M)
    (hV : p0 + ((List.range numWires).flatMap (emitWireSitesNat budget q t h xs N)).length +
          10 * (20 * t + 1) * budget + 200 * t + 12 * q + 800 ≤ V)
    (hr3 : s.regs (uReg 3) = q) (hr4 : s.regs (uReg 4) = t) (hr5 : s.regs (uReg 5) = h)
    (hr6 : s.regs (uReg 6) = N) (hr7 : s.regs (uReg 7) = numWires) (hr21 : s.regs (uReg 21) = p0)
    (hrom : ∀ j < 208, memRead s.mem j = dwBlockRom.getD j 0)
    (h208 : memRead s.mem 208 = 20 * t + 1)
    (h209 : memRead s.mem 209 = 4 * (20 * t + 1) * budget + 200)
    (h210 : memRead s.mem 210 = 20 * t + 50)
    (h211 : memRead s.mem 211 = 4 * (20 * t + 1) * budget + 200 - (20 * t + 1) * budget)
    (hmem : ∀ j < 2 * N + 3 * numWires, memRead s.mem (233 + j) = xs.getD (9 + j) 0) :
    let out := (List.range numWires).flatMap (emitWireSitesNat budget q t h xs N)
    ∃ s' : RAMState 32, ValBounded s' V M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      s'.regs (uReg 21) = p0 + out.length ∧
      (∀ r : UReg, r.val ≤ 7 ∨ r = 19 → s'.regs (uReg r) = s.regs (uReg r)) ∧
      (∀ a (ha : a < out.length), memRead s'.mem (p0 + a) = out[a]'ha) ∧
      (∀ addr, 224 ≤ addr ∧ addr < p0 → memRead s'.mem addr = memRead s.mem addr) ∧
      ExecV rStageCWireSites s s' (numWires * (6500 * t + 13310) + 10) V M := by
  intro out
  set S_phys := 20 * t + 1
  set S_big := 4 * S_phys * budget + 200
  set S_loc := 20 * t + 50
  set S_off := S_big - S_phys * budget
  let wOut := emitWireSitesNat budget q t h xs N
  let pref : ℕ → List ℕ := fun k => (List.range k).flatMap wOut
  have hpref_mono : ∀ a b, a ≤ b → (pref a).length ≤ (pref b).length := by
    intro a b hab
    induction b with
    | zero => have : a = 0 := (by omega); subst this; exact le_rfl
    | succ b ih =>
      by_cases hle : a ≤ b
      · refine le_trans (ih hle) ?_
        dsimp only [pref]; rw [List.range_succ, List.flatMap_append, List.length_append]; omega
      · have : a = b + 1 := (by omega); subst this; exact le_rfl
  obtain ⟨sEnd, hbEnd, ⟨hiE, hoE, _, _, hr21E, hPE, _, _, _, _, _, hWE, hME⟩, hxEnd⟩ :=
    rFor_execV (i := 8) (limReg := 9) (lim := .reg 7) (N := numWires) (K := 6500 * t + 13300) (by decide) hs (by omega)
      (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hs.1 _) (by rw [RTerm.eval, hr7])
      (inv := fun k st =>
        st.inp = s.inp ∧ st.out = s.out ∧ st.regs (uReg 8) = k ∧ st.regs (uReg 9) = numWires ∧
        st.regs (uReg 21) = p0 + (pref k).length ∧
        (∀ r : UReg, r.val ≤ 7 ∨ r = 19 → st.regs (uReg r) = s.regs (uReg r)) ∧
        (∀ j < 208, memRead st.mem j = dwBlockRom.getD j 0) ∧
        memRead st.mem 208 = S_phys ∧ memRead st.mem 209 = S_big ∧
        memRead st.mem 210 = S_loc ∧ memRead st.mem 211 = S_off ∧
        (∀ a (ha : a < (pref k).length), memRead st.mem (p0 + a) = (pref k)[a]'ha) ∧
        (∀ addr, 224 ≤ addr ∧ addr < p0 → memRead st.mem addr = memRead s.mem addr))
      (fun s0 _ hm0 hi0 ho0 h9 h8 hrest0 =>
        ⟨hi0, ho0, h8, h9, by rw [hrest0 21 (by decide) (by decide), hr21]; simp [pref],
         fun r hr => hrest0 r (uReg_ne_of_val_ne (by rcases hr with h | rfl <;> (dsimp; omega)))
           (uReg_ne_of_val_ne (by rcases hr with h | rfl <;> (dsimp; omega))),
         fun j hj => by rw [hm0]; exact hrom j hj,
         by rw [hm0, h208], by rw [hm0, h209], by rw [hm0, h210], by rw [hm0, h211],
         fun _ ha => by simp [pref] at ha, fun addr _ => by rw [hm0]⟩)
      (fun w st hw hst ⟨hist, host, hst8, hst9, hst21, hstP, hstRom, hst208, hst209, hst210, hst211, hstW, hstM⟩ => by
        refine ⟨hst8, hst9, ?_⟩
        set u := xs.getD (9 + 2 * N + 3 * w) 0
        set v := xs.getD (9 + 2 * N + 3 * w + 1) 0
        set kCode := xs.getD (9 + 2 * N + 3 * w + 2) 0
        set uX := xs.getD (9 + 2 * u) 0
        set uY := xs.getD (9 + 2 * u + 1) 0
        set vX := xs.getD (9 + 2 * v) 0
        set vY := xs.getD (9 + 2 * v + 1) 0
        set d := triDirOfNat uX uY vX vY
        set origX := S_phys * uX + S_off
        set origY := S_phys * uY + S_off
        set jExtra := wireExtraOfCode h kCode
        set rotU := centerRotNat q u
        set rotV := centerRotNat q v
        set tsBlk := if d = rotU then 136 else 64
        set teBlk := if (d + 3) % 6 = rotV then 136 else 64
        set p1 := p0 + (pref w).length
        set nearOut := emitFwdBlockNat S_loc S_big d origX origY tsBlk 9 0
        set midOut := (List.range (t - 2)).flatMap fun idx =>
          emitFwdBlockNat S_loc S_big d origX origY (if idx < jExtra then 64 else 0) (if idx < jExtra then 9 else 8) (20 * (idx + 1))
        set farOut := emitFarBlockNat S_phys S_loc S_big d origX origY teBlk
        have hwOut_eq : wOut w = nearOut ++ midOut ++ farOut := rfl
        have hnearLen : nearOut.length = 72 := emitFwdBlockNat_len _ _ _ _ _ _ _ _
        have hfarLen : farOut.length = 72 := emitFarBlockNat_len _ _ _ _ _ _ _
        have hlen_next : (pref w).length + (72 + midOut.length + 72) = (pref (w + 1)).length := by
          dsimp only [pref]; rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton, hwOut_eq]
          rw [List.length_append, List.length_append, hnearLen, hfarLen]
        have hlen_le_out : (pref w).length + (72 + midOut.length + 72) ≤ out.length := by
          rw [hlen_next]; exact hpref_mono (w + 1) numWires (by omega)
        dsimp only [out] at hlen_le_out
        have hes_w := hes w hw
        have huX : uX ≤ 2 * budget := hcs (2 * u) (by omega)
        have huY : uY ≤ 2 * budget := by
          have := hcs (2 * u + 1) (by omega); dsimp only [uY]; rwa [show 9 + (2 * u + 1) = 9 + 2 * u + 1 by omega] at this
        have hmulX : S_phys * uX ≤ 2 * (S_phys * budget) := by
          have := Nat.mul_le_mul_left S_phys huX; rw [show S_phys * (2 * budget) = 2 * (S_phys * budget) by ring] at this; exact this
        have hmulY : S_phys * uY ≤ 2 * (S_phys * budget) := by
          have := Nat.mul_le_mul_left S_phys huY; rw [show S_phys * (2 * budget) = 2 * (S_phys * budget) by ring] at this; exact this
        have h4S : 4 * S_phys * budget = 4 * (S_phys * budget) := by ring
        have h10S : 10 * S_phys * budget = 10 * (S_phys * budget) := by ring
        have hV3 : 2 * max S_big (origX + 3 * S_loc) + 2 ≤ V := by
          dsimp only [origX, S_off, S_big, S_loc] at *; omega
        have hV4 : 2 * max S_big (origY + 3 * S_loc) + 2 ≤ V := by
          dsimp only [origY, S_off, S_big, S_loc] at *; omega
        -- Step 1: rStageCWireSetup1
        obtain ⟨u1, hbu1, hiu1, hou1, hu1_11, hu1_12, hu1_17, hagu1, hu1_212, hu1_213, hu1_214, hu1_215, hu1_M, hexu1⟩ :=
          rStageCWireSetup1_execV hst hw (by omega) hcs hes_w.1 hes_w.2.1 hh
            (by change 233 + 2 * N + 3 * numWires + 10 * S_phys * budget + 20 * t + 500 ≤ V; omega)
            (by rw [hstP 5 (Or.inl (by decide)), hr5]) (by rw [hstP 6 (Or.inl (by decide)), hr6]) hst8
            hst208 hst211 (fun j hj => by rw [hstM (233 + j) (by omega)]; exact hmem j hj)
        -- Step 2: rStageCWireSetup2
        obtain ⟨u2, hbu2, hiu2, hou2, hagu2, hu2_216, hu2_217, hu2_218, hu2_219, hu2_M, hexu2⟩ :=
          rStageCWireSetup2_execV hbu1 hq12 (triDirOfNat_le _ _ _ _) (by omega) (by omega)
            (by rw [hagu1 3 (Or.inl (by decide)), hstP 3 (Or.inl (by decide)), hr3]) hu1_11 hu1_12 hu1_17
        have hu2_M_lt212 : ∀ a < 212, memRead u2.mem a = memRead st.mem a := fun a ha => by
          rw [hu2_M a (Or.inl (by omega)), hu1_M a (Or.inl ha)]
        have hu2_M_ge220 : ∀ a, 220 ≤ a → memRead u2.mem a = memRead st.mem a := fun a ha => by
          rw [hu2_M a (Or.inr ha), hu1_M a (Or.inr (by omega))]
        -- Step 3: Near block (`rStageCEmitFwdBlock`)
        obtain ⟨u3, hbu3, hiu3, hou3, hu3_21, hagu3, hu3_W, hu3_M, hexu3⟩ :=
          rStageCEmitFwdBlock_execV (S_loc := S_loc) (S_big := S_big) (d := d) (origX := origX) (origY := origY)
            (blkBase := tsBlk) (nD := 9) (xShift := 0) (p0 := p1) hbu2
            (by dsimp only [tsBlk]; split_ifs <;> omega) (by dsimp only [S_loc]; omega) (by dsimp only [S_loc]; omega)
            (by omega) (by dsimp only [p1]; omega) (by dsimp only [p1, S_loc]; omega) hV3 hV4
            (by rw [hagu2 21 (Or.inr (Or.inr rfl)), hagu1 21 (Or.inr (Or.inr rfl)), hst21])
            (fun j hj => by rw [hu2_M_lt212 j (by omega), hstRom j hj])
            (by rw [hu2_M_lt212 209 (by omega), hst209]) (by rw [hu2_M_lt212 210 (by omega), hst210])
            (by rw [hu2_M 212 (Or.inl (by omega)), hu1_212]) (by rw [hu2_M 213 (Or.inl (by omega)), hu1_213])
            (by rw [hu2_M 214 (Or.inl (by omega)), hu1_214]) hu2_217 hu2_218 hu2_219
        -- Step 4: Middle blocks (`rStageCWireMidLoop`)
        obtain ⟨u4, hbu4, hiu4, hou4, hu4_21, hagu4, hu4_W, hu4_M, hexu4⟩ :=
          rStageCWireMidLoop_execV (t := t) (S_loc := S_loc) (S_big := S_big) (d := d) (origX := origX) (origY := origY)
            (jExtra := jExtra) (p0 := p1 + 72) hbu3 ht12 rfl (by omega)
            (by dsimp only [p1, midOut] at hlen_le_out ⊢; omega) (by dsimp only [p1, midOut, S_loc] at hlen_le_out ⊢; omega) hV3 hV4
            (by rw [hagu3 4 (Or.inl (by decide)), hagu2 4 (Or.inl (by decide)), hagu1 4 (Or.inl (by decide)), hstP 4 (Or.inl (by decide)), hr4])
            hu3_21
            (fun j hj => by rw [hu3_M j (by omega), hu2_M_lt212 j (by omega), hstRom j hj])
            (by rw [hu3_M 209 (by omega), hu2_M_lt212 209 (by omega), hst209])
            (by rw [hu3_M 210 (by omega), hu2_M_lt212 210 (by omega), hst210])
            (by rw [hu3_M 212 (by omega), hu2_M 212 (Or.inl (by omega)), hu1_212])
            (by rw [hu3_M 213 (by omega), hu2_M 213 (Or.inl (by omega)), hu1_213])
            (by rw [hu3_M 214 (by omega), hu2_M 214 (Or.inl (by omega)), hu1_214])
            (by rw [hu3_M 215 (by omega), hu2_M 215 (Or.inl (by omega)), hu1_215])
        -- Step 5: Far block (`rStageCEmitFarBlock`)
        obtain ⟨u5, hbu5, hiu5, hou5, hu5_21, hagu5, hu5_W, hu5_M, hexu5⟩ :=
          rStageCEmitFarBlock_execV (S_phys := S_phys) (S_loc := S_loc) (S_big := S_big) (d := d) (origX := origX) (origY := origY)
            (teBlk := teBlk) (p0 := p1 + 72 + midOut.length) hbu4
            (by dsimp only [teBlk]; split_ifs <;> omega) (by dsimp only [S_phys, S_loc]; omega) (by dsimp only [S_loc]; omega)
            (by omega) (by dsimp only [p1]; omega) (by dsimp only [p1, S_loc]; omega) hV3 hV4
            (by rw [hu4_21])
            (fun j hj => by rw [hu4_M j (Or.inl (by omega)), hu3_M j (by omega), hu2_M_lt212 j (by omega), hstRom j hj])
            (by rw [hu4_M 208 (Or.inl (by omega)), hu3_M 208 (by omega), hu2_M_lt212 208 (by omega), hst208])
            (by rw [hu4_M 209 (Or.inl (by omega)), hu3_M 209 (by omega), hu2_M_lt212 209 (by omega), hst209])
            (by rw [hu4_M 210 (Or.inl (by omega)), hu3_M 210 (by omega), hu2_M_lt212 210 (by omega), hst210])
            (by rw [hu4_M 212 (Or.inl (by omega)), hu3_M 212 (by omega), hu2_M 212 (Or.inl (by omega)), hu1_212])
            (by rw [hu4_M 213 (Or.inl (by omega)), hu3_M 213 (by omega), hu2_M 213 (Or.inl (by omega)), hu1_213])
            (by rw [hu4_M 214 (Or.inl (by omega)), hu3_M 214 (by omega), hu2_M 214 (Or.inl (by omega)), hu1_214])
            (by rw [hu4_M 216 (Or.inl (by omega)), hu3_M 216 (by omega), hu2_216])
        have hu5_O : ∀ r : UReg, r.val ≤ 9 ∨ r = 19 → u5.regs (uReg r) = st.regs (uReg r) := fun r hr => by
          have hr11 : r.val ≤ 11 ∨ r = 19 ∨ r = 23 := by rcases hr with h | rfl; exact Or.inl (by omega); exact Or.inr (Or.inl rfl)
          have hr9_23 : r.val ≤ 9 ∨ r = 19 ∨ r = 23 := by rcases hr with h | rfl; exact Or.inl h; exact Or.inr (Or.inl rfl)
          have hr9_21 : r.val ≤ 9 ∨ r = 19 ∨ r = 21 := by rcases hr with h | rfl; exact Or.inl h; exact Or.inr (Or.inl rfl)
          rw [hagu5 r hr11, hagu4 r hr9_23, hagu3 r hr11, hagu2 r hr9_21, hagu1 r hr9_21]
        have hu5_lt212 : ∀ a < 212, memRead u5.mem a = memRead st.mem a := fun a ha => by
          rw [hu5_M a (by omega), hu4_M a (Or.inl (by omega)), hu3_M a (by omega), hu2_M_lt212 a ha]
        refine ⟨u5, hbu5, by rw [hu5_O 8 (Or.inl (by decide)), hst8], by rw [hu5_O 9 (Or.inl (by decide)), hst9],
          (hexu1.seq (hexu2.seq (hexu3.seq (hexu4.seq hexu5)))).mono (stageC_wire_step_le t) le_rfl le_rfl,
          fun stN hmN hiN hoN hr8N hagN => ?_⟩
        refine ⟨hiN.trans (hiu5.trans (hiu4.trans (hiu3.trans (hiu2.trans (hiu1.trans hist))))),
          hoN.trans (hou5.trans (hou4.trans (hou3.trans (hou2.trans (hou1.trans host))))),
          hr8N, by rw [hagN 9 (by decide), hu5_O 9 (Or.inl (by decide)), hst9],
          by rw [hagN 21 (by decide), hu5_21, ← hlen_next]; dsimp only [p1]; omega,
          fun r hr => by
            have h8 : r ≠ 8 := uReg_ne_of_val_ne (by rcases hr with h | rfl <;> (dsimp; omega))
            have hr9 : r.val ≤ 9 ∨ r = 19 := by rcases hr with h | rfl; exact Or.inl (by omega); exact Or.inr rfl
            rw [hagN r h8, hu5_O r hr9, hstP r hr],
          fun j hj => by rw [hmN, hu5_lt212 j (by omega), hstRom j hj],
          by rw [hmN, hu5_lt212 208 (by omega), hst208],
          by rw [hmN, hu5_lt212 209 (by omega), hst209],
          by rw [hmN, hu5_lt212 210 (by omega), hst210],
          by rw [hmN, hu5_lt212 211 (by omega), hst211],
          ?_, fun addr haddr => by
            rw [hmN, hu5_M addr (by omega), hu4_M addr (Or.inr ⟨by omega, by omega⟩),
              hu3_M addr (by omega), hu2_M_ge220 addr (by omega), hstM addr haddr]⟩
        have hsucc : pref (w + 1) = pref w ++ wOut w := by
          dsimp only [pref]; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        intro a ha; simp only [hsucc] at ha ⊢
        refine memRead_append_slice
          (fun b hb => by
            rw [hmN, hu5_M _ (by omega), hu4_M _ (Or.inr ⟨by omega, by omega⟩),
              hu3_M _ (by omega), hu2_M_ge220 _ (by omega), hstW b hb])
          (fun b hb => by
            rw [hmN]; simp only [hwOut_eq] at hb ⊢
            refine memRead_append_slice ?_ (fun c hc => by
              rw [List.length_append, hnearLen]
              have heq : p0 + (pref w).length + (72 + midOut.length) + c = p1 + 72 + midOut.length + c := by dsimp only [p1]; omega
              rw [heq]; exact hu5_W c hc) b hb
            refine memRead_append_slice
              (fun c hc => by
                have heq : p0 + (pref w).length + c = p1 + c := rfl
                rw [heq, hu5_M _ (by rw [hnearLen] at hc; omega),
                  hu4_M _ (Or.inr ⟨by omega, by rw [hnearLen] at hc; omega⟩)]
                exact hu3_W c hc)
              (fun c hc => by
                rw [hnearLen]
                have heq : p0 + (pref w).length + 72 + c = p1 + 72 + c := rfl
                rw [heq, hu5_M _ (by omega)]; exact hu4_W c hc)) a ha)
  have hstep_le : numWires * (6500 * t + 13300 + 4) ≤ numWires * (6500 * t + 13310) :=
    Nat.mul_le_mul_left _ (by omega)
  refine ⟨sEnd, hbEnd, hiE, hoE, hr21E, hPE, hWE, hME,
    hxEnd.mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩

/-! #### Full Stage C Body & Polynomial-Time Computability (`dwStageCFn_polyTimeComputable`) -/

private def rDWStageCBody : RAMProg 32 :=
  rSeq [
    rInitRom 0 dwBlockRom,
    rStageCValidate,
    rIfNz (.reg 2) (rSeq [
      rStageCHeaderAndEdges,
      rStageCCenterSites,
      rStageCWireSites,
      rAssign 18 (.reg 0),
      rAssign 20 (.sub (.reg 21) (.reg 19))
    ]) .skip
  ]

private noncomputable def dwCValBound (L : ℕ) : ℕ :=
  2 ^ (L + 2) + 1000 * L ^ 2 + 5000

private noncomputable def dwCBitsPoly : Polynomial ℕ :=
  Polynomial.X + Polynomial.C 10 + Polynomial.C 1000 * Polynomial.X ^ 2 + Polynomial.C 5000

private noncomputable def dwCMemPoly : Polynomial ℕ :=
  Polynomial.C 7 * Polynomial.X + Polynomial.C 300

private noncomputable def dwCStepsPoly : Polynomial ℕ :=
  Polynomial.C 10000 * Polynomial.X ^ 2 + Polynomial.C 20000 * Polynomial.X + Polynomial.C 5000

private lemma stageC_valBound_bits (L v : ℕ) (hv : v ≤ dwCValBound L) :
    (bitsOfNat v).length ≤ dwCBitsPoly.eval L := by
  apply bitsOfNat_length_le_of_le_pow
  set P := 1000 * L ^ 2 + 5000
  have h4_exp : L + 3 + P < dwCBitsPoly.eval L := by
    simp only [dwCBitsPoly, P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]; omega
  have hP : P < 2 ^ P := Nat.lt_two_pow_self
  have h1 : 2 ^ (L + 2) ≤ 2 ^ (L + 2 + P) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ P ≤ 2 ^ (L + 2 + P) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 ^ (L + 2 + P) + 2 ^ (L + 2 + P) = 2 ^ (L + 3 + P) := by
    rw [show L + 3 + P = (L + 2 + P) + 1 by omega, pow_succ, mul_two]
  have h4 : 2 ^ (L + 3 + P) < 2 ^ (dwCBitsPoly.eval L) := Nat.pow_lt_pow_right (by decide) h4_exp
  have h5 : v ≤ 2 ^ (L + 2) + P := by dsimp only [dwCValBound] at hv; rw [Nat.add_assoc] at hv; exact hv
  have h6 : 2 ^ (L + 2) + P ≤ 2 ^ (L + 3 + P) := by
    rw [← h3]; exact Nat.add_le_add h1 (le_trans (Nat.le_of_lt hP) h2)
  have h7 : v < 2 ^ (dwCBitsPoly.eval L) := lt_of_le_of_lt (le_trans h5 h6) h4
  omega

private lemma stageC_total_step_le (L : ℕ) :
    3 * 208 + 1 + (140 * L + 220 + (1 + (6500 * L ^ 2 + 15000 * L + 500) + 1)) ≤
      10000 * L ^ 2 + 20000 * L + 5000 := by omega

private lemma dwStageCFn_polyTimeComputable : PolyTimeComputable dwStageCFn := by
  unfold dwStageCFn
  refine rBudgetListStage_polyTimeComputable 224 dwStageCRaw rDWStageCBody
    dwCStepsPoly dwCBitsPoly dwCMemPoly dwCValBound ?_ ?_ stageC_valBound_bits ?_
  · intro L
    have hL : L < 2 ^ L := Nat.lt_two_pow_self
    have h2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [pow_succ]; ring
    have h1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
    have hpos : 1 ≤ 2 ^ L := Nat.one_le_pow _ 2 (by decide)
    dsimp [dwCValBound]; omega
  · intro L
    simp only [dwCMemPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
  · intro L budget xs st hbud_L hxs_L hxs_lt hr0 hr1 hr2 hout hmem hbd
    set V := dwCValBound L
    set M := dwCMemPoly.eval L
    have hM_val : M = 7 * L + 300 := by simp [M, dwCMemPoly]
    have hV_poly : 1000 * L ^ 2 + 5000 ≤ V := by dsimp [V, dwCValBound]; rw [Nat.add_assoc]; exact Nat.le_add_left _ _
    have hL_sq : L ≤ L ^ 2 := nat_le_sq L
    -- Step 0: initialize `dwBlockRom` at `mem[0..207]`
    obtain ⟨s0, hb0, hi0, ho0, hag0, hrom0, hpres0, hx0⟩ :=
      rInitRom_execV (base := 0) (vals := dwBlockRom) hbd
        (by rw [dwBlockRom_length]; omega) (by rw [dwBlockRom_length]; omega)
        (fun v hv => le_trans (dwBlockRom_le v hv) (by omega))
    rw [hout] at ho0
    have hmem0 : ∀ j (hj : j < xs.length), memRead s0.mem (224 + j) = xs[j]'hj := fun j hj => by
      rw [hpres0 (224 + j) (Or.inr (by rw [dwBlockRom_length]; omega))]; exact hmem j hj
    -- Step 1: validate input
    have hV_val : 2 ^ (L + 1) + 100 * L ^ 2 + 500 ≤ V := by
      have hp : 2 ^ (L + 1) ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp [V, dwCValBound]; omega
    obtain ⟨s1, hb1, hm1, hi1, ho1, hok1, hx1⟩ :=
      rStageCValidate_execV hb0 hbud_L hxs_L hxs_lt hV_val
        (by rw [hag0 (uReg 0) (by decide), hr0]) (by rw [hag0 (uReg 1) (by decide), hr1])
        (by rw [hag0 (uReg 2) (by decide), hr2]) hmem0
    rw [ho0] at ho1
    let Post : RAMState 32 → Prop := fun st' =>
      st'.out = [] ∧
      match dwStageCRaw budget xs with
      | none => st'.regs (uReg 2) = 0
      | some (bOut, outXs) =>
          st'.regs (uReg 2) = 1 ∧ st'.regs (uReg 18) = bOut ∧
          ∃ B_out : ℕ, st'.regs (uReg 19) = B_out ∧ st'.regs (uReg 20) = outXs.length ∧
            bOut ≤ dwCStepsPoly.eval L ∧ outXs.length ≤ dwCStepsPoly.eval L ∧
            B_out + outXs.length ≤ V ∧
            (∀ j (hj : j < outXs.length), memRead st'.mem (B_out + j) = outXs[j])
    obtain ⟨sEnd, hbEnd, hPost, hxIf⟩ :=
      rIfNz_execV (cond := .reg 2) (K := 6500 * L ^ 2 + 15000 * L + 500) hb1 (by simp [RTerm.depth])
        (by simp [RTerm.maxVal]; exact hb1.1 _) (P := Post)
        (fun hok_nz t0 hbt0 hmt0 hit0 hot0 hagt0 => by
          have hok : stageCOkProp budget xs := by
            by_contra hnok; rw [ite_eq_right hnok] at hok1; simp [RTerm.eval, hok1] at hok_nz
          rw [ite_eq_left hok] at hok1
          rcases hok1 with ⟨hs1_2, hs1_0, hs1_1, hs1_19, hs1_3, hs1_4, hs1_5, hs1_6, hs1_7⟩
          rcases hok with ⟨h9, hnS, hq12, ht12, hh, hN_eq, hlen, hb_nS, hb_q, hb_t, hb_N, hb_W, hb_S, hcs, hes, hsumS⟩
          set q := xs.getD 1 0; set t := xs.getD 2 0; set h := xs.getD 3 0
          set N := xs.getD 6 0; set numWires := xs.getD 7 0; set numSites := xs.getD 8 0
          set outBase := 224 + xs.length
          set hdr := [xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0, xs.getD 4 0, xs.getD 5 0,
                      xs.getD 6 0, xs.getD 7 0, xs.getD 8 0]
          set flatE := (List.range (3 * numWires)).map fun j => xs.getD (9 + 2 * N + j) 0
          set cSites := emitCenterSitesNat budget t xs N
          set wSites := (List.range numWires).flatMap (emitWireSitesNat budget q t h xs N)
          have hhdr_len : hdr.length = 9 := rfl
          have hflatE_len : flatE.length = 3 * numWires := by simp [flatE]
          have hcSites_len : cSites.length = 2 * N := by unfold cSites emitCenterSitesNat; rw [flatMap_pair_len, List.length_range]
          have hwSites_len : 2 * N + wSites.length = 2 * numSites := by
            dsimp only [wSites]; rw [List.length_flatMap]
            have h1 : ∀ w ∈ List.range numWires,
                (emitWireSitesNat budget q t h xs N w).length =
                  2 * (4 * (8 * t + 2 + wireExtraOfCode h (xs.getD (9 + 2 * N + 3 * w + 2) 0))) :=
              fun w _ => emitWireSitesNat_len ht12 hh
            rw [List.map_congr_left h1, List.sum_map_mul_left]; omega
          have htb_L2 : t * budget ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
          have hSphys_bud : (20 * t + 1) * budget ≤ 20 * L ^ 2 + L := by
            have : (20 * t + 1) * budget = 20 * (t * budget) + budget := by ring
            omega
          have h4Sb : 4 * (20 * t + 1) * budget = 4 * ((20 * t + 1) * budget) := by ring
          have h10Sb : 10 * (20 * t + 1) * budget = 10 * ((20 * t + 1) * budget) := by ring
          have hwt_L2 : numWires * t ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
          have ht0_r : ∀ r : UReg, t0.regs (uReg r) = s1.regs (uReg r) := fun r => hagt0 (uReg r) r.isLt
          have ht0_mem : ∀ j (hj : j < xs.length), memRead t0.mem (224 + j) = xs[j]'hj := fun j hj => by
            rw [hmt0, hm1]; exact hmem0 j hj
          have ht0_rom : ∀ j < 208, memRead t0.mem j = dwBlockRom.getD j 0 := fun j hj => by
            rw [hmt0, hm1]; simpa using hrom0 j (by rw [dwBlockRom_length]; exact hj)
          -- Phase C2: header + flat edges + mem[208..211]
          obtain ⟨t1, hbt1, hit1, hot1, ht1_21, ht1_O, ht1_208, ht1_209, ht1_210, ht1_211, ht1_W, ht1_pres, hext1⟩ :=
            rStageCHeaderAndEdges_execV (budget := budget) (t := t) hbt0 hlen le_rfl (by omega) (by omega)
              (by rw [ht0_r 0, hs1_0]) (by rw [ht0_r 4, hs1_4])
              (by rw [ht0_r 6, hs1_6]) (by rw [ht0_r 7, hs1_7]) (by rw [ht0_r 19, hs1_19]) ht0_mem
          -- Phase C3: center sites
          obtain ⟨t2, hbt2, hit2, hot2, ht2_21, ht2_O, ht2_W, ht2_pres, hext2⟩ :=
            rStageCCenterSites_execV (budget := budget) (t := t) hbt1 (by omega) hcs (by omega) (by omega)
              (by rw [ht1_O 6 (Or.inl (by decide)), ht0_r 6, hs1_6]) ht1_21
              ht1_208 ht1_209 ht1_211
              (fun j hj => by
                rw [ht1_pres (233 + j) (Or.inr ⟨by omega, by omega⟩),
                  show 233 + j = 224 + (9 + j) by omega, ht0_mem (9 + j) (by omega), List.getD_eq_getElem xs 0 (by omega)])
          -- Phase C4-C5: wire sites
          obtain ⟨t3, hbt3, hit3, hot3, ht3_21, ht3_O, ht3_W, ht3_pres, hext3⟩ :=
            rStageCWireSites_execV (budget := budget) (q := q) (t := t) (h := h) hbt2 hq12 ht12 hh (by omega) hcs hes
              (by dsimp only [wSites] at hwSites_len; omega) (by dsimp only [wSites] at hwSites_len; omega)
              (by rw [ht2_O 3 (Or.inl (by decide)), ht1_O 3 (Or.inl (by decide)), ht0_r 3, hs1_3])
              (by rw [ht2_O 4 (Or.inl (by decide)), ht1_O 4 (Or.inl (by decide)), ht0_r 4, hs1_4])
              (by rw [ht2_O 5 (Or.inl (by decide)), ht1_O 5 (Or.inl (by decide)), ht0_r 5, hs1_5])
              (by rw [ht2_O 6 (Or.inl (by decide)), ht1_O 6 (Or.inl (by decide)), ht0_r 6, hs1_6])
              (by rw [ht2_O 7 (Or.inl (by decide)), ht1_O 7 (Or.inl (by decide)), ht0_r 7, hs1_7]) ht2_21
              (fun j hj => by rw [ht2_pres j (by omega), ht1_pres j (Or.inl hj), ht0_rom j hj])
              (by rw [ht2_pres 208 (by omega), ht1_208]) (by rw [ht2_pres 209 (by omega), ht1_209])
              (by rw [ht2_pres 210 (by omega), ht1_210]) (by rw [ht2_pres 211 (by omega), ht1_211])
              (fun j hj => by
                rw [ht2_pres (233 + j) (by omega), ht1_pres (233 + j) (Or.inr ⟨by omega, by omega⟩),
                  show 233 + j = 224 + (9 + j) by omega, ht0_mem (9 + j) (by omega), List.getD_eq_getElem xs 0 (by omega)])
          -- Finalize r18 := budget, r20 := r21 - r19
          obtain ⟨t4, hbt4, hmt4, hit4, hot4, hr18_4, hagt4, hext4⟩ :=
            rAssign_execV (dst := 18) (e := .reg 0) hbt3 (by simp [RTerm.depth]) (by simp [RTerm.maxVal]; exact hbt3.1 _)
          have ht4_21 : t4.regs (uReg 21) = outBase + 9 + 3 * numWires + 2 * N + wSites.length := by
            rw [hagt4 21 (by decide), ht3_21]
          have ht4_19 : t4.regs (uReg 19) = outBase := by
            rw [hagt4 19 (by decide), ht3_O 19 (Or.inr rfl), ht2_O 19 (Or.inr rfl), ht1_O 19 (Or.inr rfl), ht0_r 19, hs1_19]
          obtain ⟨t5, hbt5, hmt5, hit5, hot5, hr20_5, hagt5, hext5⟩ :=
            rAssign_execV (dst := 20) (e := .sub (.reg 21) (.reg 19)) hbt4 (by simp [RTerm.depth])
              (by simp only [RTerm.maxVal, RTerm.eval, max_le_iff]; refine ⟨⟨hbt4.1 _, hbt4.1 _⟩, by omega⟩)
          set outXs := hdr ++ flatE ++ (cSites ++ wSites)
          have houtXs_len : outXs.length = 9 + 3 * numWires + 2 * numSites := by
            simp only [outXs, List.length_append, hhdr_len, hflatE_len, hcSites_len]; omega
          have hraw_eq : dwStageCRaw budget xs = some (budget, outXs) :=
            (dwStageCRaw_eq_some_iff budget xs).1 ⟨h9, hnS, hq12, ht12, hh, hN_eq, hlen,
              hb_nS, hb_q, hb_t, hb_N, hb_W, hb_S, hcs, hes, hsumS⟩
          have hmem_t5 : t5.mem = t3.mem := hmt5.trans hmt4
          have hmem_out : ∀ j (hj : j < outXs.length), memRead t5.mem (outBase + j) = outXs[j]'hj := by
            rw [hmem_t5]
            refine memRead_append_slice
              (fun a ha => by
                rw [ht3_pres _ ⟨by omega, by rw [List.length_append, hhdr_len, hflatE_len] at ha; omega⟩,
                  ht2_pres _ (by rw [List.length_append, hhdr_len, hflatE_len] at ha; omega)]
                exact ht1_W a ha)
              (fun b hb => by
                rw [List.length_append, hhdr_len, hflatE_len]
                exact memRead_append_slice
                  (fun c hc => by
                    have heq : outBase + (9 + 3 * numWires) + c = outBase + 9 + 3 * numWires + c := by omega
                    rw [heq, ht3_pres _ ⟨by omega, by rw [hcSites_len] at hc; omega⟩]
                    exact ht2_W c hc)
                  (fun c hc => by
                    rw [hcSites_len]
                    have heq : outBase + (9 + 3 * numWires) + 2 * N + c = outBase + 9 + 3 * numWires + 2 * N + c := by omega
                    rw [heq]; exact ht3_W c hc) b hb)
          have hsteps_wire : numWires * (6500 * t + 13310) ≤ 6500 * L ^ 2 + 13310 * L := by
            have : numWires * (6500 * t + 13310) = 6500 * (numWires * t) + 13310 * numWires := by ring
            omega
          refine ⟨t5, hbt5,
            ⟨hot5.trans (hot4.trans (hot3.trans (hot2.trans (hot1.trans (hot0.trans ho1))))), ?_⟩,
            (hext1.seq (hext2.seq (hext3.seq (hext4.seq hext5)))).mono (by simp [RTerm.steps]; omega) le_rfl le_rfl⟩
          rw [hraw_eq]; dsimp only
          refine ⟨by rw [hagt5 2 (by decide), hagt4 2 (by decide), ht3_O 2 (Or.inl (by decide)),
              ht2_O 2 (Or.inl (by decide)), ht1_O 2 (Or.inl (by decide)), ht0_r 2, hs1_2],
            by rw [hagt5 18 (by decide), hr18_4, RTerm.eval, ht3_O 0 (Or.inl (by decide)),
              ht2_O 0 (Or.inl (by decide)), ht1_O 0 (Or.inl (by decide)), ht0_r 0, hs1_0],
            outBase,
            by rw [hagt5 19 (by decide), ht4_19],
            by rw [hr20_5, RTerm.eval, RTerm.eval, RTerm.eval, ht4_21, ht4_19, houtXs_len]; omega,
            by simp only [dwCStepsPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; omega,
            by rw [houtXs_len]; simp only [dwCStepsPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; omega,
            by rw [houtXs_len]; omega,
            hmem_out⟩)
        (fun hok_z t0 hbt0 hmt0 hit0 hot0 hagt0 => by
          have hnok : ¬ stageCOkProp budget xs := by
            intro hok; rw [ite_eq_left hok] at hok1; simp [RTerm.eval, hok1.1] at hok_z
          have hraw_none : dwStageCRaw budget xs = none := (dwStageCRaw_eq_some_iff budget xs).2 hnok
          refine ⟨t0, hbt0, ⟨hot0.trans ho1, ?_⟩, (ExecV.skip hbt0).mono (by omega) le_rfl le_rfl⟩
          rw [hraw_none]; dsimp only
          rw [ite_eq_right hnok] at hok1; rw [hagt0 (uReg 2) (by decide)]; exact hok1)
    exact ⟨sEnd, hbEnd, hPost.1, hPost.2, (hx0.seq (hx1.seq hxIf)).mono (by
      rw [dwBlockRom_length]
      simp only [RTerm.steps, dwCStepsPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      exact stageC_total_step_le L) le_rfl le_rfl⟩

/-- **Main Polynomial-Time Computability Theorem** (`dwEmbedFn_polyTimeComputable`):
    The end-to-end diamond-wires physical lattice embedding compiler `dwEmbedFn`
    is polynomial-time computable in the TM2 model (`QAlgorithms.Complexity.PolyTimeComputable`). -/
theorem dwEmbedFn_polyTimeComputable (params : DWCompileParams) (C_w D_w C_ab D_ab : ℕ) :
    PolyTimeComputable (dwEmbedFn params C_w D_w C_ab D_ab) := by
  have heq : dwEmbedFn params C_w D_w C_ab D_ab =
      dwStageCFn ∘ (dwStageBFn ∘ (dwStageAFn params C_w D_w C_ab D_ab ∘ prependFalse)) := rfl
  rw [heq]
  exact polyTimeComputable_comp
    (polyTimeComputable_comp
      (polyTimeComputable_comp prependFalse_polyTimeComputable
        (dwStageAFn_polyTimeComputable params C_w D_w C_ab D_ab))
      dwStageBFn_polyTimeComputable)
    dwStageCFn_polyTimeComputable

end QMC.DiamondWires.DWEmbedRAM
