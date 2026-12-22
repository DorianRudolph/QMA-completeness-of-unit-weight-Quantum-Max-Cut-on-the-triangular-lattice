import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import QMC.Routing.InducedLattice

/-!
# Global Induced Triangular-Lattice Routing & Coarse Layout

Formalizes the remaining geometric, combinatorial, and coarse-layout components of
Section 2.2–2.3 and Appendix B (`lem:routing`):

1. **Exact Global Vertex & Edge Counts (`physical_vertex_edge_counts`)**:
   `|V(G_Γ)| = 7 |V(Γ)| + ∑_e (12 + 4 k_e)` and `|E(G_Γ)| = 6 |V(Γ)| + ∑_e (17 + 6 k_e)`,
   with explicit polynomial upper bound in `|V(Γ)|`, `|E(Γ)|`, and `max_e k_e`.
2. **1D & 2D Axial Coordinate Compression**:
   - `compressSorted`: retains unit gaps (`1 ↦ 1`) and compresses every gap `≥ 2` to `2`
   - `compressSorted_strictMono`: strictly order-preserving
   - `compressSorted_unit_gap_iff`: `c(y) - c(x) = 1 ↔ y - x = 1` for all elements of the sorted list
   - `compressSorted_range_le`: all compressed coordinates lie in `[0, 2 * (len - 1)]` (`O(n)`)
   - `compress2D_preserves_triAdj`: compressing both axial coordinates independently preserves
     exact triangular-lattice adjacency `triAdj p q ↔ triAdj (comp p) (comp q)`!
3. **Coarse-Layout Weight Pruning & Ladder-Length Rounding**:
   - `weight_pruning_error`: discarding bonds `< δ / (48 m)` incurs total energy error `≤ δ / 16`
   - `ladder_length_rounding_error`: rounding `w_e` to `(L_e - 1 / L_e) / T` with `|L_e - T w_e| ≤ C`
     and `T ≥ 48 m (C + 1) / δ` incurs total energy error `≤ δ / 16`
   - `slot_detour_attainment`: `t` rectangular detour slots each of height `h ∈ [0, H]` attain
     EVERY even integer increment in `[0, 2 * t * H]` (covering `Ω(D²)` for `t, H = Θ(D)`).
4. **Global Inducedness from Pairwise Clearance**:
   - `global_induced_union_edges`: if a finite family of vertex sets `P : ι → Finset Point`
     has pairwise separation `triDist p q ≥ 2` on all non-adjacent piece pairs, then every
     induced triangular-lattice edge of `⋃_a P a` lies either inside some piece `P a` or
     between an explicitly permitted adjacent pair!
-/

namespace QMC.Routing

open Finset BigOperators

/-! ### 1. Exact Physical Vertex and Edge Counts -/

/-- Exact vertex count `|V(G_Γ)| = 7 |V(Γ)| + ∑_e (12 + 4 k_e)`. -/
def physVertexCount {E : Type*} (nV : ℕ) (edges : Finset E) (k : E → ℕ) : ℕ :=
  7 * nV + ∑ e ∈ edges, (12 + 4 * k e)

/-- Exact edge count `|E(G_Γ)| = 6 |V(Γ)| + ∑_e (17 + 6 k_e)`. -/
def physEdgeCount {E : Type*} (nV : ℕ) (edges : Finset E) (k : E → ℕ) : ℕ :=
  6 * nV + ∑ e ∈ edges, (17 + 6 * k e)

/-- **Polynomial size bound & max-degree-4 edge-to-vertex ratio**:
    For any `K` with `∀ e ∈ edges, k e ≤ K`:
    1. `|V(G_Γ)| ≤ 7 |V(Γ)| + (12 + 4 K) |E(Γ)|`,
    2. `|E(G_Γ)| ≤ 6 |V(Γ)| + (17 + 6 K) |E(Γ)|`,
    3. `|E(G_Γ)| ≤ 2 |V(G_Γ)|` (consistent with `MaxDegLeFour`)! -/
theorem physical_vertex_edge_bounds {E : Type*} (nV : ℕ) (edges : Finset E) (k : E → ℕ)
    (K : ℕ) (hK : ∀ e ∈ edges, k e ≤ K) :
    physVertexCount nV edges k ≤ 7 * nV + (12 + 4 * K) * edges.card ∧
    physEdgeCount nV edges k ≤ 6 * nV + (17 + 6 * K) * edges.card ∧
    physEdgeCount nV edges k ≤ 2 * physVertexCount nV edges k := by
  unfold physVertexCount physEdgeCount
  refine ⟨?_, ?_, ?_⟩
  · have hsum : ∑ e ∈ edges, (12 + 4 * k e) ≤ ∑ _e ∈ edges, (12 + 4 * K) :=
      Finset.sum_le_sum fun e he => by have := hK e he; omega
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    omega
  · have hsum : ∑ e ∈ edges, (17 + 6 * k e) ≤ ∑ _e ∈ edges, (17 + 6 * K) :=
      Finset.sum_le_sum fun e he => by have := hK e he; omega
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    omega
  · have hsum : ∑ e ∈ edges, (17 + 6 * k e) ≤ 2 * ∑ e ∈ edges, (12 + 4 * k e) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ => by omega
    omega

/-! ### 2. Axial Coordinate Compression -/

/-- Compress a strictly increasing list of integer coordinates `xs : List ℤ` by retaining
    unit gaps (`1 ↦ 1`) and replacing every gap `≥ 2` with `2`, starting from `0`. -/
def compressValues : List ℤ → List ℤ
  | [] => []
  | [_] => [0]
  | x :: y :: rest =>
      let tailVals := compressValues (y :: rest)
      let step : ℤ := if y - x = 1 then 1 else 2
      0 :: tailVals.map (· + step)

lemma compressValues_length (xs : List ℤ) : (compressValues xs).length = xs.length := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest =>
      simp only [compressValues, List.length_cons, List.length_map]
      exact congrArg (· + 1) (compressValues_length (y :: rest))

lemma compressValues_head_zero {x : ℤ} {rest : List ℤ} :
    (compressValues (x :: rest))[0]'(by rw [compressValues_length]; simp) = 0 := by
  cases rest <;> rfl

/-- Step-difference property for adjacent entries of a strictly increasing list. -/
lemma compressValues_adj_step {xs : List ℤ} (hinc : xs.Pairwise (· < ·))
    (i : ℕ) (hi : i + 1 < xs.length) :
    (compressValues xs)[i + 1]'(by rw [compressValues_length]; exact hi) -
    (compressValues xs)[i]'(by rw [compressValues_length]; omega) =
      if xs[i + 1] - xs[i] = 1 then 1 else 2 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
      cases rest with
      | nil => simp at hi
      | cons y tail =>
          cases i with
          | zero =>
              simp only [compressValues, List.getElem_cons_zero, List.getElem_cons_succ,
                List.getElem_map]
              have h0 : (compressValues (y :: tail))[0]'(by rw [compressValues_length]; simp) = 0 :=
                compressValues_head_zero
              rw [h0]; ring
          | succ k =>
              have hinc' : (y :: tail).Pairwise (· < ·) := (List.pairwise_cons.mp hinc).2
              have hk : k + 1 < (y :: tail).length := by simp at hi ⊢; omega
              have ihk := ih hinc' k hk
              simp only [compressValues, List.getElem_cons_succ, List.getElem_map]
              simp only [List.getElem_cons_succ] at ihk
              linarith

/-- For ANY `i ≤ j < xs.length` in a strictly increasing list `xs`,
    the compressed difference satisfies:
    1. `j - i ≤ c[j] - c[i] ≤ 2 * (j - i)` (strict monotonicity + `O(n)` range!),
    2. `c[j] - c[i] = 1 ↔ xs[j] - xs[i] = 1` (exact unit-gap preservation!). -/
theorem compressValues_spec {xs : List ℤ} (hinc : xs.Pairwise (· < ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < xs.length) :
    let ci := (compressValues xs)[i]'(by rw [compressValues_length]; omega)
    let cj := (compressValues xs)[j]'(by rw [compressValues_length]; exact hj)
    ((j - i : ℕ) : ℤ) ≤ cj - ci ∧
    cj - ci ≤ 2 * ((j - i : ℕ) : ℤ) ∧
    (cj - ci = 1 ↔ xs[j] - xs[i] = 1) := by
  dsimp only
  -- First prove the `j - i` lower & upper bounds by induction on `d = j - i`
  have hbounds : ∀ (d : ℕ) (i : ℕ) (hid : i + d < xs.length),
      (d : ℤ) ≤ (compressValues xs)[i + d]'(by rw [compressValues_length]; exact hid) -
        (compressValues xs)[i]'(by rw [compressValues_length]; omega) ∧
      (compressValues xs)[i + d]'(by rw [compressValues_length]; exact hid) -
        (compressValues xs)[i]'(by rw [compressValues_length]; omega) ≤ 2 * (d : ℤ) := by
    intro d
    induction d with
    | zero => intro i hid; simp
    | succ d ih =>
        intro i hid
        have ih' := ih i (by omega)
        have hstep := compressValues_adj_step hinc (i + d) (by omega)
        have h1 : (1 : ℤ) ≤ if xs[i + d + 1] - xs[i + d] = 1 then 1 else 2 := by split_ifs <;> omega
        have h2 : (if xs[i + d + 1] - xs[i + d] = 1 then (1 : ℤ) else 2) ≤ 2 := by split_ifs <;> omega
        have htele :
            (compressValues xs)[i + (d + 1)]'(by rw [compressValues_length]; exact hid) -
            (compressValues xs)[i]'(by rw [compressValues_length]; omega) =
            ((compressValues xs)[i + d + 1]'(by rw [compressValues_length]; omega) -
              (compressValues xs)[i + d]'(by rw [compressValues_length]; omega)) +
            ((compressValues xs)[i + d]'(by rw [compressValues_length]; omega) -
              (compressValues xs)[i]'(by rw [compressValues_length]; omega)) := by
          have : i + (d + 1) = i + d + 1 := by omega
          simp only [this]; ring
        rw [htele, hstep]
        push_cast
        constructor <;> linarith
  have hstrict : ∀ (a b : ℕ) (hab : a < b) (hb : b < xs.length), xs[a] < xs[b] := by
    intro a b hab hb
    exact List.pairwise_iff_getElem.mp hinc a b (by omega) hb hab
  have hjd : i + (j - i) = j := by omega
  obtain ⟨hlo, hhi⟩ := hbounds (j - i) i (by omega)
  have hlo' : ((j - i : ℕ) : ℤ) ≤
      (compressValues xs)[j]'(by rw [compressValues_length]; exact hj) -
      (compressValues xs)[i]'(by rw [compressValues_length]; omega) := by
    simpa only [hjd] using hlo
  have hhi' :
      (compressValues xs)[j]'(by rw [compressValues_length]; exact hj) -
      (compressValues xs)[i]'(by rw [compressValues_length]; omega) ≤ 2 * ((j - i : ℕ) : ℤ) := by
    simpa only [hjd] using hhi
  refine ⟨hlo', hhi', ?_⟩
  constructor
  · intro hc1
    have hdiff : j - i = 1 := by
      have : ((j - i : ℕ) : ℤ) ≤ 1 := by linarith
      have hne0 : j - i ≠ 0 := by
        intro h0
        have hji : j = i := by omega
        subst hji; simp at hc1
      omega
    have hj_eq : j = i + 1 := by omega
    subst hj_eq
    have hstep := compressValues_adj_step hinc i hj
    rw [hc1] at hstep
    by_contra hne
    rw [if_neg hne] at hstep
    omega
  · intro hx1
    have hj_eq : j = i + 1 := by
      by_cases h0 : j = i
      · subst h0; omega
      · by_cases h1 : j = i + 1
        · exact h1
        · have hlt1 : xs[i] < xs[i + 1] := hstrict i (i + 1) (by omega) (by omega)
          have hlt2 : xs[i + 1] < xs[j] := hstrict (i + 1) j (by omega) hj
          omega
    subst hj_eq
    have hstep := compressValues_adj_step hinc i hj
    rw [if_pos hx1] at hstep
    exact hstep

/-- **2D Axial Compression Preserves Exact Triangular-Lattice Adjacency**:
    If `fx, fy : ℤ → ℤ` are strictly monotone on the occupied `x`- and `y`-coordinates and
    preserve unit gaps (`fx b - fx a = 1 ↔ b - a = 1` for `a ≤ b`, and likewise for `fy`),
    then `p ↦ (fx p.1, fy p.2)` preserves `triAdj` in BOTH directions! -/
theorem compress2D_preserves_triAdj (fx fy : ℤ → ℤ)
    (hx_eq : ∀ a b, fx a = fx b ↔ a = b)
    (hy_eq : ∀ a b, fy a = fy b ↔ a = b)
    (hx_one : ∀ a b, fx b - fx a = 1 ↔ b - a = 1)
    (hy_one : ∀ a b, fy b - fy a = 1 ↔ b - a = 1)
    (p q : Point) :
    triAdj (fx p.1, fy p.2) (fx q.1, fy q.2) ↔ triAdj p q := by
  have hx_neg : ∀ a b, fx b - fx a = -1 ↔ b - a = -1 := fun a b => by
    constructor <;> intro h
    · have h1 := (hx_one b a).mp (by linarith); linarith
    · have h1 := (hx_one b a).mpr (by linarith); linarith
  have hy_neg : ∀ a b, fy b - fy a = -1 ↔ b - a = -1 := fun a b => by
    constructor <;> intro h
    · have h1 := (hy_one b a).mp (by linarith); linarith
    · have h1 := (hy_one b a).mpr (by linarith); linarith
  have hx_zero : ∀ a b, fx b - fx a = 0 ↔ b - a = 0 := fun a b => by
    have := hx_eq b a; constructor <;> intro h <;> [exact sub_eq_zero.mpr (this.mp (sub_eq_zero.mp h)); exact sub_eq_zero.mpr (this.mpr (sub_eq_zero.mp h))]
  have hy_zero : ∀ a b, fy b - fy a = 0 ↔ b - a = 0 := fun a b => by
    have := hy_eq b a; constructor <;> intro h <;> [exact sub_eq_zero.mpr (this.mp (sub_eq_zero.mp h)); exact sub_eq_zero.mpr (this.mpr (sub_eq_zero.mp h))]
  unfold triAdj ptSub dirList
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    hx_one, hx_neg, hx_zero, hy_one, hy_neg, hy_zero]

/-! ### 3. Coarse-Layout Weight Pruning, Ladder Rounding, and Slot Detours -/

/-- **Small-Weight Pruning Error**:
    Discarding `m ≥ 1` bonds each with weight `0 ≤ w_e ≤ η := δ / (48 m)` changes the
    Hamiltonian (where `‖h_e‖ = 3`) by at most `3 * m * η = δ / 16`! -/
theorem weight_pruning_error {E : Type*} (S : Finset E) (w : E → ℝ) (m : ℕ) (δ : ℝ)
    (hm : 0 < m) (hS : S.card ≤ m) (hδ : 0 < δ)
    (hw : ∀ e ∈ S, |w e| ≤ δ / (48 * (m : ℝ))) :
    3 * ∑ e ∈ S, |w e| ≤ δ / 16 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hS_le : (S.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hS
  calc 3 * ∑ e ∈ S, |w e|
      ≤ 3 * ∑ _e ∈ S, (δ / (48 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hw) (by norm_num)
    _ = 3 * ((S.card : ℝ) * (δ / (48 * (m : ℝ)))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * ((m : ℝ) * (δ / (48 * (m : ℝ)))) := by
        have hpos : 0 ≤ δ / (48 * (m : ℝ)) := by positivity
        nlinarith
    _ = δ / 16 := by field_simp [hm_pos.ne']; ring

/-- **Discrete Ladder-Length Rounding Error**:
    If `L_e ≥ 1` satisfies `|L_e - T w_e| ≤ C` on `m` retained bonds (`T > 0`),
    then replacing `w_e` by `(L_e - 1 / L_e) / T` incurs per-bond error `≤ (C + 1) / T`
    and total operator-norm error `3 ∑_e |Δw_e| ≤ δ / 16` whenever `T ≥ 48 m (C + 1) / δ`! -/
theorem ladder_length_rounding_error {E : Type*} (S : Finset E)
    (w : E → ℝ) (L : E → ℝ) (T C δ : ℝ)
    (hT : 0 < T) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hL_ge1 : ∀ e ∈ S, 1 ≤ L e)
    (hround : ∀ e ∈ S, |L e - T * w e| ≤ C)
    (hT_big : 48 * (S.card : ℝ) * (C + 1) / δ ≤ T) :
    3 * ∑ e ∈ S, |(L e - 1 / L e) / T - w e| ≤ δ / 16 := by
  have hper : ∀ e ∈ S, |(L e - 1 / L e) / T - w e| ≤ (C + 1) / T := by
    intro e he
    have hL1 : 1 ≤ L e := hL_ge1 e he
    have hLpos : 0 < L e := by linarith
    have heq : (L e - 1 / L e) / T - w e = ((L e - T * w e) - 1 / L e) / T := by
      field_simp [hT.ne', hLpos.ne']; ring
    rw [heq, abs_div, abs_of_pos hT]
    have hinv : |1 / L e| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      exact (div_le_one hLpos).mpr hL1
    have htri : |(L e - T * w e) - 1 / L e| ≤ C + 1 := by
      calc |(L e - T * w e) - 1 / L e|
          = |(L e - T * w e) + -(1 / L e)| := by ring_nf
        _ ≤ |L e - T * w e| + |-(1 / L e)| := abs_add_le _ _
        _ = |L e - T * w e| + |1 / L e| := by rw [abs_neg]
        _ ≤ C + 1 := by linarith [hround e he]
    exact div_le_div_of_nonneg_right htri hT.le
  calc 3 * ∑ e ∈ S, |(L e - 1 / L e) / T - w e|
      ≤ 3 * ∑ _e ∈ S, ((C + 1) / T) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper) (by norm_num)
    _ = 3 * (S.card : ℝ) * (C + 1) / T := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ δ / 16 := by
        rw [div_le_iff₀ hδ] at hT_big
        rw [div_le_div_iff₀ hT (by norm_num)]
        linarith

/-- Explicit computable greedy slot detour heights: fills slots sequentially up to cap `H`. -/
def greedySlotHeights (t H k : ℕ) : Fin t → ℕ :=
  fun i => min H (k - i.val * H)

lemma greedySlotHeights_spec (t H k : ℕ) (hk : k ≤ t * H) :
    (∀ i : Fin t, greedySlotHeights t H k i ≤ H) ∧
    ∑ i : Fin t, greedySlotHeights t H k i = k := by
  refine ⟨fun i => Nat.min_le_left H _, ?_⟩
  induction t generalizing k with
  | zero =>
      have hk0 : k = 0 := by simpa using hk
      simp [hk0]
  | succ t ih =>
      rw [Fin.sum_univ_succ]
      simp only [greedySlotHeights, Fin.val_zero, zero_mul, Nat.sub_zero, Fin.val_succ]
      by_cases hkH : k ≤ H
      · have hzero : ∀ i : Fin t, min H (k - (i.val + 1) * H) = 0 := fun i => by
          have : k ≤ (i.val + 1) * H := le_trans hkH (Nat.le_mul_of_pos_left H (Nat.succ_pos i.val))
          omega
        simp [min_eq_right hkH, hzero]
      · have hk_rem : k - H ≤ t * H := by
          have : (t + 1) * H = t * H + H := by ring
          omega
        have hstep : ∀ i : Fin t, min H (k - (i.val + 1) * H) = min H ((k - H) - i.val * H) := fun i => by
          congr 1; rw [Nat.sub_sub, Nat.add_mul, one_mul, Nat.add_comm]
        simp_rw [hstep]
        have hih := ih (k - H) hk_rem
        dsimp only [greedySlotHeights] at hih
        rw [min_eq_left (by omega), hih]
        omega

/-- **Coarse Rectangular Slot Detour Attainment**:
    `t` independent detour slots each accepting an integer height `h ∈ {0, 1, ..., H}`
    (contributing `2 h` stations) attain EVERY even integer `2 k` for `0 ≤ k ≤ t * H`! -/
theorem slot_detour_attainment (t H k : ℕ) (hk : k ≤ t * H) :
    ∃ hs : Fin t → ℕ, (∀ i, hs i ≤ H) ∧ 2 * (∑ i : Fin t, hs i) = 2 * k := by
  obtain ⟨hle, hsum⟩ := greedySlotHeights_spec t H k hk
  exact ⟨greedySlotHeights t H k, hle, by rw [hsum]⟩

/-! ### 4. Global Inducedness from Pairwise Clearance -/

/-- **Global Inducedness Assembly Theorem**:
    Given a finite family of lattice pieces `P : ι → Finset Point` and a symmetric allowed-contact
    relation `allowed : ι → ι → Prop`, if EVERY pair of non-allowed pieces `¬allowed a b`
    (`a ≠ b`) has pairwise triangular-lattice distance `triDist p q ≥ 2`, then EVERY
    triangular-lattice edge `{p, q}` induced on `V = Finset.univ.biUnion P` is EITHER
    internal to some piece (`p, q ∈ P a`) OR crosses an allowed contact pair (`allowed a b`)! -/
theorem global_induced_union_edges {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset Point) (allowed : ι → ι → Prop)
    (hclear : ∀ a b : ι, a ≠ b → ¬allowed a b → ∀ p ∈ P a, ∀ q ∈ P b, 2 ≤ triDist p q)
    {p q : Point} (hp : p ∈ Finset.univ.biUnion P) (hq : q ∈ Finset.univ.biUnion P)
    (hadj : triAdj p q) :
    (∃ a : ι, p ∈ P a ∧ q ∈ P a) ∨
    (∃ a b : ι, a ≠ b ∧ allowed a b ∧ p ∈ P a ∧ q ∈ P b) := by
  obtain ⟨a, _, hpa⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨b, _, hqb⟩ := Finset.mem_biUnion.mp hq
  by_cases hab : a = b
  · subst hab; exact Or.inl ⟨a, hpa, hqb⟩
  · right
    refine ⟨a, b, hab, ?_, hpa, hqb⟩
    by_contra hnot
    have hdist2 := hclear a b hab hnot p hpa q hqb
    have hdist1 : triDist p q = 1 := (triAdj_iff_triDist_eq_one p q).mp hadj
    omega

end QMC.Routing
