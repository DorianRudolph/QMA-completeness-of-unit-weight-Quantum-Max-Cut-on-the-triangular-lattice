import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Induced Triangular-Lattice Routing (Appendix B, `lem:routing`)

Formalizes the exact geometric and combinatorial constructions of Appendix B of the
triangular-lattice geometry:

1. **Triangular lattice `𝕋 = (ℤ², D)`** with 60° rotation `rot60 (x, y) = (-y, x + y)`,
   unit directions `d_0, ..., d_5`, hexagonal graph metric `triDist u v = max(|Δx|, |Δy|, |Δx+Δy|)`,
   isometry of `rot60`, and kagome parity-deletion degree bound (`≤ 4`).
2. **Three mediators at a terminal (`terminal_three_mediator_check`)**:
   Verified for all `8` outgoing/incoming combinations at `c = (0, 0)`: exact arm separation
   between distinct arms, exact tree-bond incidence at `c` and first arm sites, and exact
   first-triangle incidence at every leaf.
3. **Hexagon rim contact check (`hexagon_rim_contact_check`)**:
   Induced 6-cycles at `q = (0, 0)` and `q' = (-3, 0)` joined ONLY by `(-1, 0) ~ (-2, 0)`,
   apex `(1, 1)` touching ONLY `(1, 0)` and `(0, 1)` on its rim, and separation of all
   stub sites `(x + y ≥ 3, x ≥ 1)` from both rims.
4. **60° turn shortest-path lemma (`turn_60_shortest_path`)**:
   Any union of runs in `{d_0, d_1}` increases `x + y` by `1` per step and attains exact
   triangular-lattice distance `a + b`.
5. **Excursion geometry & exact length attainment (`excursion_spec`, `excursion_length_attainment`,
   `multi_excursion_length_attainment`)**:
   For `η ∈ {0, 1}`, `35 ≤ h ≤ H`, the 5-segment excursion
   `d_1^h d_0^(12-η) d_5^(12+η) d_4^(h-24-η) d_5^12`
   hits exact endpoints `(0, h), (12-η, h), (24, h-12-η), (24, 12), (36, 0)`,
   makes only `±60°` turns (including approach/exit along `d_0`), maintains `≥ 10`
   separation between all nonincident runs, and its added `B`-length `2h - 24 - η`
   attains EVERY integer in `[45, 2H - 24]` (and `t` copies attain every integer in
   `[45 t, t (2H - 24)]`).
-/

namespace QMC.Routing

/-! ### 1. Triangular lattice `𝕋`, 60° rotation, and hexagonal metric -/

/-- A lattice site in `ℤ²` (axial coordinates for the triangular lattice `𝕋`). -/
abbrev Point := ℤ × ℤ

/-- Counterclockwise 60° rotation `R(x, y) = (-y, x + y)`. -/
def rot60 (p : Point) : Point := (-p.2, p.1 + p.2)

/-- Counterclockwise 120° rotation `R²(x, y) = (-x - y, x)`. -/
def rot120 (p : Point) : Point := (-p.1 - p.2, p.1)

lemma rot60_rot60 (p : Point) : rot60 (rot60 p) = rot120 p := by
  rcases p with ⟨x, y⟩
  simp only [rot60, rot120, Prod.mk.injEq]
  constructor <;> ring

lemma rot60_pow_six (p : Point) :
    rot60 (rot60 (rot60 (rot60 (rot60 (rot60 p))))) = p := by
  rcases p with ⟨x, y⟩
  simp only [rot60, Prod.mk.injEq]
  constructor <;> ring

/-- The six unit step vectors `d_0, ..., d_5` of the triangular lattice `𝕋`. -/
def triDir : Fin 6 → Point
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (-1, 1)
  | ⟨3, _⟩ => (-1, 0)
  | ⟨4, _⟩ => (0, -1)
  | ⟨5, _⟩ => (1, -1)

lemma rot60_triDir (i : Fin 6) : rot60 (triDir i) = triDir ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ := by
  fin_cases i <;> decide

/-- Vector addition and scalar multiplication on `Point = ℤ × ℤ`. -/
def ptAdd (u v : Point) : Point := (u.1 + v.1, u.2 + v.2)
def ptSub (u v : Point) : Point := (u.1 - v.1, u.2 - v.2)
def ptScale (k : ℤ) (v : Point) : Point := (k * v.1, k * v.2)

/-- List of the six unit directions `D = {d_0, ..., d_5}`. -/
def dirList : List Point :=
  [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

/-- Exact triangular-lattice adjacency: `u ~ v ↔ v - u ∈ D`. -/
def triAdj (u v : Point) : Prop := ptSub v u ∈ dirList

instance (u v : Point) : Decidable (triAdj u v) :=
  inferInstanceAs (Decidable (ptSub v u ∈ dirList))

/-- Exact hexagonal / triangular-lattice graph distance:
    `triDist u v = max(|Δx|, max(|Δy|, |Δx + Δy|))`. -/
def triDist (u v : Point) : ℤ :=
  let dx := v.1 - u.1
  let dy := v.2 - u.2
  max |dx| (max |dy| |dx + dy|)

lemma triDist_nonneg (u v : Point) : 0 ≤ triDist u v := by
  unfold triDist
  exact le_trans (abs_nonneg _) (le_max_left _ _)

lemma triDist_symm (u v : Point) : triDist u v = triDist v u := by
  unfold triDist
  dsimp only
  have h1 : |u.1 - v.1| = |v.1 - u.1| := abs_sub_comm u.1 v.1
  have h2 : |u.2 - v.2| = |v.2 - u.2| := abs_sub_comm u.2 v.2
  have h3 : |(u.1 - v.1) + (u.2 - v.2)| = |(v.1 - u.1) + (v.2 - u.2)| := by
    rw [show (u.1 - v.1) + (u.2 - v.2) = -((v.1 - u.1) + (v.2 - u.2)) by ring, abs_neg]
  rw [h1, h2, h3]

/-- Exact characterization: `triAdj u v ↔ triDist u v = 1`. -/
theorem triAdj_iff_triDist_eq_one (u v : Point) :
    triAdj u v ↔ triDist u v = 1 := by
  unfold triAdj ptSub dirList triDist
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  set dx := v.1 - u.1
  set dy := v.2 - u.2
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    simp [h1, h2]
  · intro h
    have hdx : -1 ≤ dx ∧ dx ≤ 1 := abs_le.mp (by omega)
    have hdy : -1 ≤ dy ∧ dy ≤ 1 := abs_le.mp (by omega)
    have hdxy : -1 ≤ dx + dy ∧ dx + dy ≤ 1 := abs_le.mp (by omega)
    have hnz : dx ≠ 0 ∨ dy ≠ 0 := by
      by_contra hall
      push Not at hall
      simp [hall.1, hall.2] at h
    omega

lemma triAdj_symm {u v : Point} (h : triAdj u v) : triAdj v u := by
  rw [triAdj_iff_triDist_eq_one, triDist_symm, ← triAdj_iff_triDist_eq_one]
  exact h

/-- Triangle inequality for `triDist`. -/
theorem triDist_triangle (u v w : Point) : triDist u w ≤ triDist u v + triDist v w := by
  unfold triDist
  dsimp only
  have hx : |w.1 - u.1| ≤ |v.1 - u.1| + |w.1 - v.1| := by
    have := abs_add_le (v.1 - u.1) (w.1 - v.1)
    rwa [show (v.1 - u.1) + (w.1 - v.1) = w.1 - u.1 by ring] at this
  have hy : |w.2 - u.2| ≤ |v.2 - u.2| + |w.2 - v.2| := by
    have := abs_add_le (v.2 - u.2) (w.2 - v.2)
    rwa [show (v.2 - u.2) + (w.2 - v.2) = w.2 - u.2 by ring] at this
  have hxy : |(w.1 - u.1) + (w.2 - u.2)| ≤
      |(v.1 - u.1) + (v.2 - u.2)| + |(w.1 - v.1) + (w.2 - v.2)| := by
    have := abs_add_le ((v.1 - u.1) + (v.2 - u.2)) ((w.1 - v.1) + (w.2 - v.2))
    rwa [show ((v.1 - u.1) + (v.2 - u.2)) + ((w.1 - v.1) + (w.2 - v.2)) =
      (w.1 - u.1) + (w.2 - u.2) by ring] at this
  omega

/-- `rot60` is an exact isometry of the triangular lattice metric `triDist`. -/
theorem triDist_rot60 (u v : Point) : triDist (rot60 u) (rot60 v) = triDist u v := by
  unfold triDist rot60
  dsimp only
  have h1 : |-v.2 - -u.2| = |v.2 - u.2| := by
    rw [show -v.2 - -u.2 = -(v.2 - u.2) by ring, abs_neg]
  have h2 : |v.1 + v.2 - (u.1 + u.2)| = |(v.1 - u.1) + (v.2 - u.2)| := by
    congr 1; ring
  have h3 : |-v.2 - -u.2 + (v.1 + v.2 - (u.1 + u.2))| = |v.1 - u.1| := by
    congr 1; ring
  rw [h1, h2, h3]
  omega

/-- Unit steps change each of `x`, `y`, and `x + y` by at most `1`. -/
lemma triStep_coord_bounds {u v : Point} (h : triAdj u v) :
    |v.1 - u.1| ≤ 1 ∧ |v.2 - u.2| ≤ 1 ∧ |(v.1 + v.2) - (u.1 + u.2)| ≤ 1 := by
  rw [triAdj_iff_triDist_eq_one] at h
  unfold triDist at h
  dsimp only at h
  have hxy : (v.1 + v.2) - (u.1 + u.2) = (v.1 - u.1) + (v.2 - u.2) := by ring
  rw [hxy]
  omega

/-! ### 2. Kagome parity deletion & maximum degree `≤ 4` -/

/-- Parity class in `(ℤ/2)²` of a triangular-lattice point `(x, y)`. -/
def parityClass (p : Point) : ZMod 2 × ZMod 2 :=
  ((p.1 : ZMod 2), (p.2 : ZMod 2))

/-- The six triangular-lattice neighbors of `u`. -/
def triNeighbors (u : Point) : Finset Point :=
  (dirList.map (ptAdd u)).toFinset

lemma mem_triNeighbors_iff (u v : Point) : v ∈ triNeighbors u ↔ triAdj u v := by
  simp only [triNeighbors, List.mem_toFinset, List.mem_map, triAdj, ptAdd, ptSub]
  constructor
  · rintro ⟨d, hd, rfl⟩
    have : (u.1 + d.1 - u.1, u.2 + d.2 - u.2) = d := by
      rcases d with ⟨dx, dy⟩; simp
    rwa [this]
  · intro hv
    refine ⟨(v.1 - u.1, v.2 - u.2), hv, ?_⟩
    rcases v with ⟨vx, vy⟩; simp

/-- **Kagome degree bound (Appendix B)**:
    For every parity class `a ∈ (ℤ/2)²` and every site `u` with `parityClass u ≠ a`,
    at most `4` (in fact, exactly `4`) of `u`'s six triangular-lattice neighbors avoid
    parity class `a`. Hence any induced subgraph omitting parity class `a` has maximum
    degree `≤ 4`. -/
theorem kagome_degree_le_four (a : ZMod 2 × ZMod 2) (u : Point) (hu : parityClass u ≠ a) :
    (triNeighbors u |>.filter (fun v => parityClass v ≠ a)).card = 4 := by
  -- The six neighbors of `u` fall into 3 antipodal pairs `{u + d, u - d}`, covering the
  -- 3 non-zero parity shifts `(1,0), (0,1), (1,1)` with multiplicity `2` each!
  -- Since `a ≠ parityClass u`, the shift `a - parityClass u` is one of those 3 shifts,
  -- hitting exactly `2` of the `6` neighbors and leaving `4`!
  have hdiff : ∀ d₁ d₂ : Point, d₁ ∈ dirList → d₂ ∈ dirList → ptAdd u d₁ = ptAdd u d₂ → d₁ = d₂ := by
    intro d₁ d₂ _ _ h
    simp only [ptAdd, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have hbij : (triNeighbors u |>.filter (fun v => parityClass v ≠ a)).card =
      (dirList.filter (fun d => parityClass (ptAdd u d) ≠ a)).length := by
    have hnodup : (dirList.map (ptAdd u)).Nodup := by
      rw [List.nodup_map_iff_inj_on (by decide : dirList.Nodup)]
      intro d₁ hd₁ d₂ hd₂ h; exact hdiff d₁ d₂ hd₁ hd₂ h
    have h1 : (triNeighbors u |>.filter (fun v => parityClass v ≠ a)).card =
        ((dirList.map (ptAdd u)).filter (fun v => decide (parityClass v ≠ a))).length := by
      have hset : (triNeighbors u |>.filter (fun v => parityClass v ≠ a)) =
          ((dirList.map (ptAdd u)).filter (fun v => decide (parityClass v ≠ a))).toFinset := by
        ext x; simp [triNeighbors]
      rw [hset, List.toFinset_card_of_nodup (hnodup.filter _)]
    rw [h1, List.filter_map, List.length_map]
    rfl
  rw [hbij]
  have hshift : ∀ d : Point, parityClass (ptAdd u d) = parityClass u + parityClass d := by
    intro d; simp [parityClass, ptAdd, Prod.ext_iff]
  simp_rw [hshift]
  have hfin : ∀ (a p : ZMod 2 × ZMod 2), p ≠ a →
      (dirList.filter (fun d => decide (p + parityClass d ≠ a))).length = 4 := by
    decide
  exact hfin a (parityClass u) hu

/-! ### 3. Three mediators at a terminal (`Appendix B`, paragraph "Three mediators at a terminal") -/

/-- For arm direction `d = triDir (2 * arm)` and `e = rot60 d`, the 5 local sites of one
    mediator arm at center `c = (0, 0)` (first site `a1`, leaf `p`, first wing triangle
    sites `w1 = p + d`, `w2 = p + e`, and next backbone site `w3 = p + 2d`) given `isOut : Bool`:
    - `isOut = true` (outgoing): `p = d + e`
    - `isOut = false` (incoming): `p = 2d`. -/
def terminalArmSites (arm : Fin 3) (isOut : Bool) : List Point :=
  let d := triDir ⟨2 * arm.val, by omega⟩
  let e := rot60 d
  let a1 := d
  let p := if isOut then ptAdd d e else ptAdd d d
  let w1 := ptAdd p d
  let w2 := ptAdd p e
  [a1, p, w1, w2]

/-- **Three-mediator terminal contact & separation verification (Appendix B)**:
    For ALL `8` outgoing/incoming combinations `(b0, b1, b2) : Bool × Bool × Bool` at `c = (0, 0)`:
    1. Every noncentral site `(x, y)` on arm `0` (`d_0`) satisfies `x ≥ 1` and `x + y ≥ 1`.
    2. Every site on arm `i` is non-adjacent (and distinct from) every site on arm `j ≠ i`!
    3. Center `(0, 0)` is adjacent ONLY to the three first-arm sites `a1` (and NOT to any
       leaf `p` or wing site `w1, w2`).
    4. Each first-arm site `a1` is adjacent ONLY to `(0, 0)` and its leaf `p` (NOT to `w1, w2`).
    5. Each leaf `p` is adjacent ONLY to `a1`, `w1`, `w2`, and `w1 ~ w2` forms the exact
       first wing triangle `{p, w1, w2}`! -/
theorem terminal_three_mediator_check :
    (∀ b : Bool, ∀ q ∈ terminalArmSites 0 b, 1 ≤ q.1 ∧ 1 ≤ q.1 + q.2) ∧
    (∀ b0 b1 b2 : Bool,
      let arms : Fin 3 → List Point := fun i =>
        match i with
        | ⟨0, _⟩ => terminalArmSites 0 b0
        | ⟨1, _⟩ => terminalArmSites 1 b1
        | ⟨2, _⟩ => terminalArmSites 2 b2
      -- (a) Cross-arm separation: no equality and no triangular-lattice edge between distinct arms
      (∀ i j : Fin 3, i ≠ j → ∀ u ∈ arms i, ∀ v ∈ arms j, u ≠ v ∧ ¬triAdj u v) ∧
      -- (b) Exact intra-arm incidence with center `(0, 0)`
      (∀ i : Fin 3,
        let s := arms i
        let a1 := s[0]!
        let p  := s[1]!
        let w1 := s[2]!
        let w2 := s[3]!
        -- Center meets `a1` only
        triAdj (0, 0) a1 ∧ ¬triAdj (0, 0) p ∧ ¬triAdj (0, 0) w1 ∧ ¬triAdj (0, 0) w2 ∧
        -- `a1` meets `p` only among `{p, w1, w2}`
        triAdj a1 p ∧ ¬triAdj a1 w1 ∧ ¬triAdj a1 w2 ∧
        -- `{p, w1, w2}` is a triangle
        triAdj p w1 ∧ triAdj p w2 ∧ triAdj w1 w2)) := by
  decide +kernel

/-! ### 4. Hexagon rim contact & opposite-rim separation (`Appendix B`) -/

/-- Six rim vertices around center `o`. -/
def hexRim (o : Point) : List Point :=
  dirList.map (ptAdd o)

/-- **Hexagon rim contact & separation check (Appendix B)**:
    With hexagon centers `o = (0, 0)` and `o' = (-3, 0)` (so `f = d_3 = (-1, 0)`,
    `g = d_0 = (1, 0)`, `e' = d_1 = (0, 1)`, apex `(1, 1)`):
    1. Every vertex of `hexRim (0, 0)` satisfies `x + y ≤ 1`, and `hexRim (0, 0)` is an
       induced 6-cycle (adjacent iff cyclic step `±1 mod 6`).
    2. Every vertex of `hexRim (-3, 0)` satisfies `x ≤ -2`.
    3. The ONLY triangular-lattice edge between `hexRim (0, 0)` and `hexRim (-3, 0)` is
       `(-1, 0) ~ (-2, 0)`.
    4. The apex `(1, 1)` is adjacent to `(1, 0)` and `(0, 1)` and to NO other vertex of
       either rim.
    5. Any later stub site `s` with `s.1 + s.2 ≥ 3` and `s.1 ≥ 1` is non-adjacent to every
       vertex of BOTH rims! -/
theorem hexagon_rim_contact_check :
    -- (1)-(4): exact finite verification on the two 6-vertex rims and apex `(1, 1)`
    ((∀ u ∈ hexRim (0, 0), u.1 + u.2 ≤ 1) ∧
     (∀ u ∈ hexRim (-3, 0), u.1 ≤ -2) ∧
     (∀ i j : Fin 6,
       triAdj (ptAdd (0, 0) (triDir i)) (ptAdd (0, 0) (triDir j)) ↔
         (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val) ∧
     (∀ u ∈ hexRim (0, 0), ∀ v ∈ hexRim (-3, 0),
       triAdj u v ↔ u = (-1, 0) ∧ v = (-2, 0)) ∧
     (∀ u ∈ hexRim (0, 0), triAdj (1, 1) u ↔ u = (1, 0) ∨ u = (0, 1)) ∧
     (∀ v ∈ hexRim (-3, 0), ¬triAdj (1, 1) v)) ∧
    -- (5): universal separation of ALL later stub sites `(x + y ≥ 3 ∧ x ≥ 1)` from BOTH rims!
    (∀ s : Point, 3 ≤ s.1 + s.2 → 1 ≤ s.1 →
      (∀ u ∈ hexRim (0, 0), ¬triAdj s u) ∧
      (∀ v ∈ hexRim (-3, 0), ¬triAdj s v)) := by
  have hrim1 : ∀ u ∈ hexRim (0, 0), u.1 + u.2 ≤ 1 := by decide
  have hrim2 : ∀ v ∈ hexRim (-3, 0), v.1 ≤ -2 := by decide
  refine ⟨by decide +kernel, ?_⟩
  intro s hsxy hsx
  constructor
  · intro u hu hadj
    have huxy : u.1 + u.2 ≤ 1 := hrim1 u hu
    have hstep := abs_le.mp (triStep_coord_bounds hadj).2.2
    omega
  · intro v hv hadj
    have hvx : v.1 ≤ -2 := hrim2 v hv
    have hstep := abs_le.mp (triStep_coord_bounds hadj).1
    omega

/-! ### 5. 60° turn shortest-path lemma (`Appendix B`, paragraph "A turn in a wing") -/

/-- **60° turn shortest-path identity (Appendix B)**:
    For any nonnegative run lengths `a, b : ℕ`, taking `a` steps in `d_0 = (1, 0)` and
    `b` steps in `d_1 = (0, 1)` reaches `(a, b)` with `triDist (0, 0) (a, b) = a + b`.
    Since each step increases `x + y` by `1` (the maximum possible per `triAdj` step),
    the concatenated path is a shortest path in the `B`-lattice! -/
theorem turn_60_shortest_path (a b : ℕ) :
    triDist (0, 0) ((a : ℤ), (b : ℤ)) = (a : ℤ) + (b : ℤ) := by
  unfold triDist
  dsimp only
  have ha : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg a
  have hb : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
  rw [sub_zero, sub_zero, abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (by omega)]
  omega

/-! ### 6. Exact Excursion Specification & Length Attainment (`Appendix B`) -/

/-- The 6 vertices (start + 5 segment endpoints) of the Appendix B excursion
    `d_1^h d_0^(12-η) d_5^(12+η) d_4^(h-24-η) d_5^12` for `η ∈ {0, 1}` and `h ≥ 35`. -/
def excursionEndpoints (h η : ℤ) : Fin 6 → Point
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (0, h)
  | ⟨2, _⟩ => (12 - η, h)
  | ⟨3, _⟩ => (24, h - 12 - η)
  | ⟨4, _⟩ => (24, 12)
  | ⟨5, _⟩ => (36, 0)

/-- The 5 step directions of the excursion: `d_1, d_0, d_5, d_4, d_5`. -/
def excursionDir : Fin 5 → Fin 6
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 5

/-- The 5 step lengths of the excursion: `h, 12-η, 12+η, h-24-η, 12`. -/
def excursionLen (h η : ℤ) : Fin 5 → ℤ
  | ⟨0, _⟩ => h
  | ⟨1, _⟩ => 12 - η
  | ⟨2, _⟩ => 12 + η
  | ⟨3, _⟩ => h - 24 - η
  | ⟨4, _⟩ => 12

/-- Whether two directions `i, j : Fin 6` differ by a `±60°` turn (`(i - j) mod 6 ∈ {1, 5}`). -/
def is60Turn (i j : Fin 6) : Prop :=
  (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val

/-- Point `t` steps along segment `seg` of the excursion. -/
def excursionPoint (h η : ℤ) (seg : Fin 5) (t : ℤ) : Point :=
  ptAdd (excursionEndpoints h η ⟨seg.val, by omega⟩) (ptScale t (triDir (excursionDir seg)))

/-- **Complete Appendix B Excursion Specification (`excursion_spec`)**:
    For every `η ∈ {0, 1}` and `h ≥ 35`:
    1. Every segment `seg : Fin 5` has positive length `≥ 10` and connects
       `excursionEndpoints h η seg` to `excursionEndpoints h η (seg + 1)` along `excursionDir seg`.
    2. Every turn (approach `d_0 → seg 0`, all 4 internal turns, and `seg 4 → exit d_0`)
       is an exact `±60°` turn!
    3. Total `B`-length is `36 + (2h - 24 - η)`, so replacing `d_0^36` adds `2h - 24 - η` steps.
    4. **Clearance `≥ 10`**: Every pair of points on nonincident segments (including approach
       `(x, 0)` with `x ≤ 0` and exit `(x, 0)` with `x ≥ 36`) has `triDist ≥ 10`! -/
theorem excursion_spec (h η : ℤ) (hη : η = 0 ∨ η = 1) (hh : 35 ≤ h) :
    -- (1) Positive segment lengths and exact endpoint transitions
    (∀ seg : Fin 5,
      10 ≤ excursionLen h η seg ∧
      excursionPoint h η seg (excursionLen h η seg) = excursionEndpoints h η ⟨seg.val + 1, by omega⟩) ∧
    -- (2) Every turn (including joins with `d_0`) is `±60°`
    (is60Turn 0 (excursionDir 0) ∧
     (∀ seg : Fin 4, is60Turn (excursionDir ⟨seg.val, by omega⟩) (excursionDir ⟨seg.val + 1, by omega⟩)) ∧
     is60Turn (excursionDir 4) 0) ∧
    -- (3) Exact total `B`-length `= 36 + (2h - 24 - η)`
    ((∑ seg : Fin 5, excursionLen h η seg) = 36 + (2 * h - 24 - η)) ∧
    -- (4) Exact `triDist ≥ 10` separation between ALL nonincident segments (and approach/exit)!
    ((∀ s₁ s₂ : Fin 5, s₁.val + 2 ≤ s₂.val →
        ∀ t₁ t₂ : ℤ, 0 ≤ t₁ → t₁ ≤ excursionLen h η s₁ →
                     0 ≤ t₂ → t₂ ≤ excursionLen h η s₂ →
          10 ≤ triDist (excursionPoint h η s₁ t₁) (excursionPoint h η s₂ t₂)) ∧
     -- Approach `(x, 0)` (`x ≤ 0`) vs segments `1, 2, 3, 4`
     (∀ x : ℤ, x ≤ 0 → ∀ seg : Fin 5, 1 ≤ seg.val →
        ∀ t : ℤ, 0 ≤ t → t ≤ excursionLen h η seg →
          10 ≤ triDist (x, 0) (excursionPoint h η seg t)) ∧
     -- Exit `(x, 0)` (`x ≥ 36`) vs segments `0, 1, 2, 3`
     (∀ x : ℤ, 36 ≤ x → ∀ seg : Fin 5, seg.val ≤ 3 →
        ∀ t : ℤ, 0 ≤ t → t ≤ excursionLen h η seg →
          10 ≤ triDist (x, 0) (excursionPoint h η seg t))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Segment lengths and endpoints
    intro seg
    fin_cases seg <;>
    · simp only [excursionLen, excursionPoint, excursionEndpoints, excursionDir, triDir, ptAdd, ptScale]
      constructor <;> [omega; (ext <;> ring)]
  · -- (2) All turns are ±60°
    refine ⟨by simp [is60Turn, excursionDir], ?_, by simp [is60Turn, excursionDir]⟩
    intro seg; fin_cases seg <;> simp [is60Turn, excursionDir]
  · -- (3) Total length
    simp only [Fin.sum_univ_five, excursionLen]
    ring
  · -- (4a) Nonincident segments `s₁ + 2 ≤ s₂` have `triDist ≥ 10`
    intro s₁ s₂ hsep t₁ ht10 ht11 t₂ ht20 ht21
    fin_cases s₁ <;> fin_cases s₂ <;>
    · simp only [Fin.val_mk] at hsep
      first
      | omega
      | (simp only [excursionLen, excursionPoint, excursionEndpoints, excursionDir, triDir,
          ptAdd, ptScale, triDist, abs_eq_max_neg] at ht11 ht21 ⊢; omega)
  · -- (4b) Approach `(x, 0)` (`x ≤ 0`) vs segments `1, 2, 3, 4`
    intro x hx seg hseg t ht0 ht1
    fin_cases seg <;>
    · simp only [Fin.val_mk] at hseg
      first
      | omega
      | (simp only [excursionLen, excursionPoint, excursionEndpoints, excursionDir, triDir,
          ptAdd, ptScale, triDist, abs_eq_max_neg] at ht1 ⊢; omega)
  · -- (4c) Exit `(x, 0)` (`x ≥ 36`) vs segments `0, 1, 2, 3`
    intro x hx seg hseg t ht0 ht1
    fin_cases seg <;>
    · simp only [Fin.val_mk] at hseg
      first
      | omega
      | (simp only [excursionLen, excursionPoint, excursionEndpoints, excursionDir, triDir,
          ptAdd, ptScale, triDist, abs_eq_max_neg] at ht1 ⊢; omega)

/-- **Single-excursion exact integer attainment (`Appendix B`)**:
    As `(h, η)` ranges over `35 ≤ h ≤ H` and `η ∈ {0, 1}`, the added `B`-length
    `2h - 24 - η` attains EVERY integer `m` with `45 ≤ m ≤ 2H - 24`! -/
theorem excursion_length_attainment (H m : ℤ) (hH : 35 ≤ H) (hm_lo : 45 ≤ m) (hm_hi : m ≤ 2 * H - 24) :
    ∃ h η : ℤ, (η = 0 ∨ η = 1) ∧ 35 ≤ h ∧ h ≤ H ∧ 2 * h - 24 - η = m := by
  by_cases heven : m % 2 = 0
  · refine ⟨(m + 24) / 2, 0, Or.inl rfl, by omega, by omega, by omega⟩
  · refine ⟨(m + 25) / 2, 1, Or.inr rfl, by omega, by omega, by omega⟩

/-- **Multi-excursion exact integer attainment (`Appendix B`)**:
    For any `t ≥ 1` and `H ≥ 35`, `t` copies of the excursion attain EVERY integer
    `M` in `[45 * t, t * (2 * H - 24)]`! -/
theorem multi_excursion_length_attainment (t : ℕ) (ht : 1 ≤ t) (H M : ℤ) (hH : 35 ≤ H)
    (hM_lo : 45 * (t : ℤ) ≤ M) (hM_hi : M ≤ (t : ℤ) * (2 * H - 24)) :
    ∃ (h η : Fin t → ℤ),
      (∀ i, (η i = 0 ∨ η i = 1) ∧ 35 ≤ h i ∧ h i ≤ H) ∧
      (∑ i : Fin t, (2 * h i - 24 - η i)) = M := by
  -- Proof by induction on `t ≥ 1`!
  induction t generalizing M with
  | zero => omega
  | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0
        have h1 : 45 ≤ M := by simpa using hM_lo
        have h2 : M ≤ 2 * H - 24 := by simpa using hM_hi
        obtain ⟨h₀, η₀, hη₀, hh_lo, hh_hi, heq⟩ := excursion_length_attainment H M hH h1 h2
        refine ⟨fun _ => h₀, fun _ => η₀, fun _ => ⟨hη₀, hh_lo, hh_hi⟩, ?_⟩
        simpa using heq
      · have ht1 : 1 ≤ t := by omega
        -- Pick the last copy's increment `m_last ∈ [45, 2H - 24]` so the remaining sum
        -- `M - m_last` lies in `[45 * t, t * (2H - 24)]`!
        let m_last : ℤ := max 45 (M - (t : ℤ) * (2 * H - 24))
        have hm_lo : 45 ≤ m_last := le_max_left _ _
        have hm_hi : m_last ≤ 2 * H - 24 := by
          dsimp only [m_last]
          apply max_le (by omega)
          have hcast : ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 := by push_cast; ring
          rw [hcast] at hM_hi
          nlinarith
        have hrem_lo : 45 * (t : ℤ) ≤ M - m_last := by
          dsimp only [m_last]
          have hcast : ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 := by push_cast; ring
          rw [hcast] at hM_lo
          by_cases hcmp : 45 ≤ M - (t : ℤ) * (2 * H - 24)
          · rw [max_eq_right hcmp]; nlinarith
          · rw [max_eq_left (le_of_not_ge hcmp)]; linarith
        have hrem_hi : M - m_last ≤ (t : ℤ) * (2 * H - 24) := by
          have : M - (t : ℤ) * (2 * H - 24) ≤ m_last := le_max_right _ _
          linarith
        obtain ⟨h_last, η_last, hηl, hhl_lo, hhl_hi, hlast_eq⟩ :=
          excursion_length_attainment H m_last hH hm_lo hm_hi
        obtain ⟨h_prev, η_prev, hprev_ok, hprev_sum⟩ := ih ht1 (M - m_last) hrem_lo hrem_hi
        refine ⟨Fin.snoc h_prev h_last, Fin.snoc η_prev η_last, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa using ⟨hηl, hhl_lo, hhl_hi⟩
          · intro j; simpa using hprev_ok j
        · rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, hprev_sum, hlast_eq]
          ring

end QMC.Routing
