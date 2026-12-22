import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import QMC.Routing.InducedLattice
import QMC.Preconditions.SubdivideGrid
import QMC.Preconditions.CrossBoxTri

/-!
# Orthogonal `13`-Grid Routing for Degree-`≤ 3` Grid Graphs (`OrthoRoute13`)

Given any degree-`≤ 3` `G : GridSignedHeis R` (`∀ u, edgeDeg G.ham.edges u ≤ 3`), constructs an
explicit, collision-free orthogonal Manhattan routing on the coarse `13`-grid `(13 • a, 13 • b)`:

- Period `Q := 2 * R + 2`, cell stride `S := 6 * Q + 4`.
- Every vertex `u` sits at coarse `(S * x_u, S * y_u)` with 3 distinct ports `p ∈ {0, 1, 2}`
  at `x_port(u, p) = S * x_u + p - 1`.
- Every edge `k = (u, v)` (`u < v`) routes via 7 orthogonal segments using disjoint mod-`S` bands:
  - `H_stub(u)` (`y ≡ 0`), `V_port(u)` (`x ∈ {-1, 0, 1}`),
  - `H_start(k)` (`y ∈ [3Q + 2, 6Q + 1]`),
  - `V_lane(k)` (`x ∈ [2, 3Q + 1]`),
  - `H_end(k)` (`y ∈ [2, 3Q + 1]`),
  - `V_port(v)` (`x ∈ {-1, 0, 1}`), `H_stub(v)` (`y ≡ 0`).
- Zero horizontal-horizontal overlaps, zero vertical-vertical overlaps, zero corner hits,
  zero self-intersections: EVERY non-vertex intersection is a clean strict-interior 90° crossing!
- Expands each coarse polyline to an even-length fine `𝕋`-point list (with a 1-point `(-1, 1)/(1, 0)`
  parity bump at mod-13 residue `(12, 7)` on the crossing-free step `(x_pu, Y_u) → (x_pu, Y_u + 1)`),
  skipping crossing interiors `13 • c + (-5, 5)^2` so each crossing `c ∈ X` appears as the single
  pair of crossing steps `(13c + cW, 13c + cE)` and `(13c + cS, 13c + cN)`!
-/

namespace QMC.Preconditions.OrthoRoute13

open QMC.Routing QMC.Preconditions.SingletDimer QMC.Preconditions.SignedToPosTri
open QMC.Preconditions.SubdivideGrid QMC.Preconditions.CrossBoxTri

/-! ### 1. Monotone Integer Steps & Coarse Axis-Aligned Segments -/

/-- Strictly monotone list of integers from `a` (exclusive) to `b` (inclusive). -/
def intSteps (a b : ℤ) : List ℤ :=
  if a < b then
    (List.range (b - a).toNat).map fun (i : ℕ) => a + (i : ℤ) + 1
  else if b < a then
    (List.range (a - b).toNat).map fun (i : ℕ) => a - (i : ℤ) - 1
  else []

lemma intSteps_length (a b : ℤ) : (intSteps a b).length = (b - a).natAbs := by
  unfold intSteps
  split_ifs with h1 h2
  · simp; omega
  · simp; omega
  · have : a = b := by omega
    subst this; simp

lemma intSteps_mem (a b x : ℤ) :
    x ∈ intSteps a b ↔ (a < x ∧ x ≤ b) ∨ (b ≤ x ∧ x < a) := by
  unfold intSteps
  split_ifs with h1 h2
  · simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; left; omega
    · rintro (⟨hax, hxb⟩ | ⟨hbx, hxa⟩)
      · exact ⟨(x - a - 1).toNat, by omega, by omega⟩
      · omega
  · simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; right; omega
    · rintro (⟨hax, hxb⟩ | ⟨hbx, hxa⟩)
      · omega
      · exact ⟨(a - x - 1).toNat, by omega, by omega⟩
  · have : a = b := by omega
    subst this; simp

lemma intSteps_nodup (a b : ℤ) : (intSteps a b).Nodup := by
  unfold intSteps
  split_ifs
  · exact (List.nodup_range).map fun i j h => by omega
  · exact (List.nodup_range).map fun i j h => by omega
  · exact List.nodup_nil

lemma intSteps_getLast (a b : ℤ) (hne : a ≠ b) :
    (intSteps a b).getLast (by intro h; have := congrArg List.length h; rw [intSteps_length] at this; simp at this; omega) = b := by
  unfold intSteps
  split_ifs with h1 h2
  · have hn : 0 < (b - a).toNat := by omega
    rw [List.getLast_map, List.getLast_range]; omega
  · have hn : 0 < (a - b).toNat := by omega
    rw [List.getLast_map, List.getLast_range]; omega
  · omega

lemma intSteps_chain_diff (a b : ℤ) :
    ∀ x y : ℤ,
      (∀ (i : ℕ) (hi : i + 1 < (a :: intSteps a b).length),
        let u := (a :: intSteps a b)[i]
        let v := (a :: intSteps a b)[i + 1]
        (a < b → v = u + 1) ∧ (b < a → v = u - 1)) := by
  intro _ _ i hi
  unfold intSteps at hi ⊢
  split_ifs at hi ⊢ with h1 h2
  · constructor
    · intro _
      cases i with
      | zero => simp
      | succ j => simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]; omega
    · intro h; omega
  · constructor
    · intro h; omega
    · intro _
      cases i with
      | zero => simp
      | succ j => simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]; omega
  · simp at hi

/-- Coarse horizontal segment points from `(a, y)` (exclusive) to `(b, y)` (inclusive). -/
def hSegPts (y a b : ℤ) : List Point := (intSteps a b).map fun x => (x, y)

/-- Coarse vertical segment points from `(x, a)` (exclusive) to `(x, b)` (inclusive). -/
def vSegPts (x a b : ℤ) : List Point := (intSteps a b).map fun y => (x, y)

lemma hSegPts_mem (y a b : ℤ) (p : Point) :
    p ∈ hSegPts y a b ↔ p.2 = y ∧ ((a < p.1 ∧ p.1 ≤ b) ∨ (b ≤ p.1 ∧ p.1 < a)) := by
  unfold hSegPts
  simp only [List.mem_map, intSteps_mem]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨rfl, hx⟩
  · rintro ⟨hy, hx⟩; exact ⟨p.1, hx, Prod.ext rfl hy.symm⟩

lemma vSegPts_mem (x a b : ℤ) (p : Point) :
    p ∈ vSegPts x a b ↔ p.1 = x ∧ ((a < p.2 ∧ p.2 ≤ b) ∨ (b ≤ p.2 ∧ p.2 < a)) := by
  unfold vSegPts
  simp only [List.mem_map, intSteps_mem]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨rfl, hy⟩
  · rintro ⟨hx, hy⟩; exact ⟨p.2, hy, Prod.ext hx.symm rfl⟩

lemma hSegPts_nodup (y a b : ℤ) : (hSegPts y a b).Nodup :=
  (intSteps_nodup a b).map fun _ _ h => congrArg Prod.fst h

lemma vSegPts_nodup (x a b : ℤ) : (vSegPts x a b).Nodup :=
  (intSteps_nodup a b).map fun _ _ h => congrArg Prod.snd h

lemma hSegPts_getLast (y a b : ℤ) (hne : a ≠ b)
    (h : hSegPts y a b ≠ []) : (hSegPts y a b).getLast h = (b, y) := by
  simp only [hSegPts, List.getLast_map, intSteps_getLast a b hne]

lemma vSegPts_getLast (x a b : ℤ) (hne : a ≠ b)
    (h : vSegPts x a b ≠ []) : (vSegPts x a b).getLast h = (x, b) := by
  simp only [vSegPts, List.getLast_map, intSteps_getLast a b hne]

/-- Predicate: `(p, q)` is a consecutive directed step in `l`. -/
def isDirStep (p q : Point) : List Point → Prop
  | [] => False
  | [_] => False
  | a :: b :: tl => (p = a ∧ q = b) ∨ isDirStep p q (b :: tl)

lemma isDirStep_append (p q : Point) (l₁ l₂ : List Point) (hl₁ : l₁ ≠ []) :
    isDirStep p q (l₁ ++ l₂) ↔
      isDirStep p q l₁ ∨
      (match l₂ with | [] => False | hd :: _ => (p = l₁.getLast hl₁ ∧ q = hd) ∨ isDirStep p q l₂) := by
  induction l₁ with
  | nil => exact absurd rfl hl₁
  | cons a tl ih =>
      cases tl with
      | nil =>
          cases l₂ with
          | nil => simp [isDirStep]
          | cons b tl2 => simp [isDirStep]
      | cons b tl' =>
          have hne : b :: tl' ≠ [] := List.cons_ne_nil _ _
          cases l₂ with
          | nil => simp [isDirStep]
          | cons hd tl2 =>
              have hih := ih hne
              simp only [List.cons_append, isDirStep, List.getLast_cons hne] at hih ⊢
              rw [hih, or_assoc]

lemma isDirStep_iff_getElem (p q : Point) (l : List Point) :
    isDirStep p q l ↔ ∃ (i : ℕ) (hi : i + 1 < l.length), l[i] = p ∧ l[i + 1] = q := by
  induction l with
  | nil => simp [isDirStep]
  | cons a tl ih =>
      cases tl with
      | nil => simp [isDirStep]
      | cons b tl' =>
          simp only [isDirStep, ih]
          constructor
          · rintro (⟨rfl, rfl⟩ | ⟨i, hi, h1, h2⟩)
            · exact ⟨0, by simp, rfl, rfl⟩
            · exact ⟨i + 1, by simp at hi ⊢; omega, h1, h2⟩
          · rintro ⟨i, hi, h1, h2⟩
            cases i with
            | zero => exact Or.inl ⟨h1.symm, h2.symm⟩
            | succ j => exact Or.inr ⟨j, by simp at hi ⊢; omega, h1, h2⟩

lemma isDirStep_hSegPts (y a b : ℤ) (p q : Point) :
    isDirStep p q ((a, y) :: hSegPts y a b) →
    p.2 = y ∧ q.2 = y ∧
    ((a < b ∧ a ≤ p.1 ∧ q.1 = p.1 + 1 ∧ q.1 ≤ b) ∨
     (b < a ∧ b ≤ q.1 ∧ q.1 = p.1 - 1 ∧ p.1 ≤ a)) := by
  rw [isDirStep_iff_getElem]
  rintro ⟨i, hi, hp, hq⟩
  have hlen : ((a, y) :: hSegPts y a b).length = (a :: intSteps a b).length := by simp [hSegPts]
  have hi' : i + 1 < (a :: intSteps a b).length := by omega
  have hmap : (a, y) :: hSegPts y a b = (a :: intSteps a b).map fun x => (x, y) := rfl
  have hp_eq : ((a :: intSteps a b)[i], y) = p := by
    have := hp; simp only [hmap, List.getElem_map] at this; exact this
  have hq_eq : ((a :: intSteps a b)[i + 1], y) = q := by
    have := hq; simp only [hmap, List.getElem_map] at this; exact this
  have hdiff := intSteps_chain_diff a b 0 0 i hi'
  have hp_mem : (a :: intSteps a b)[i] = a ∨ (a :: intSteps a b)[i] ∈ intSteps a b := by
    cases i with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr (List.getElem_mem (by simp at hi'; omega))
  have hq_mem : (a :: intSteps a b)[i + 1] ∈ intSteps a b :=
    List.getElem_mem (by simp at hi'; omega)
  rw [intSteps_mem] at hq_mem
  have hp_y : p.2 = y := (congrArg Prod.snd hp_eq).symm
  have hq_y : q.2 = y := (congrArg Prod.snd hq_eq).symm
  have hp_x : p.1 = (a :: intSteps a b)[i] := (congrArg Prod.fst hp_eq).symm
  have hq_x : q.1 = (a :: intSteps a b)[i + 1] := (congrArg Prod.fst hq_eq).symm
  refine ⟨hp_y, hq_y, ?_⟩
  rcases lt_trichotomy a b with hab | hab | hba
  · left
    have hstep := hdiff.1 hab
    have hq_le : q.1 ≤ b := by rw [hq_x]; rcases hq_mem with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hp_ge : a ≤ p.1 := by
      rw [hp_x]; rcases hp_mem with h | h
      · omega
      · rw [intSteps_mem] at h; rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    exact ⟨hab, hp_ge, by omega, hq_le⟩
  · subst hab; simp [intSteps] at hi'
  · right
    have hstep := hdiff.2 hba
    have hq_ge : b ≤ q.1 := by rw [hq_x]; rcases hq_mem with ⟨_, _⟩ | ⟨h, _⟩ <;> omega
    have hp_le : p.1 ≤ a := by
      rw [hp_x]; rcases hp_mem with h | h
      · omega
      · rw [intSteps_mem] at h; rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    exact ⟨hba, hq_ge, by omega, hp_le⟩

lemma isDirStep_vSegPts (x a b : ℤ) (p q : Point) :
    isDirStep p q ((x, a) :: vSegPts x a b) →
    p.1 = x ∧ q.1 = x ∧
    ((a < b ∧ a ≤ p.2 ∧ q.2 = p.2 + 1 ∧ q.2 ≤ b) ∨
     (b < a ∧ b ≤ q.2 ∧ q.2 = p.2 - 1 ∧ p.2 ≤ a)) := by
  rw [isDirStep_iff_getElem]
  rintro ⟨i, hi, hp, hq⟩
  have hlen : ((x, a) :: vSegPts x a b).length = (a :: intSteps a b).length := by simp [vSegPts]
  have hi' : i + 1 < (a :: intSteps a b).length := by omega
  have hmap : (x, a) :: vSegPts x a b = (a :: intSteps a b).map fun y => (x, y) := rfl
  have hp_eq : (x, (a :: intSteps a b)[i]) = p := by
    have := hp; simp only [hmap, List.getElem_map] at this; exact this
  have hq_eq : (x, (a :: intSteps a b)[i + 1]) = q := by
    have := hq; simp only [hmap, List.getElem_map] at this; exact this
  have hdiff := intSteps_chain_diff a b 0 0 i hi'
  have hp_mem : (a :: intSteps a b)[i] = a ∨ (a :: intSteps a b)[i] ∈ intSteps a b := by
    cases i with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr (List.getElem_mem (by simp at hi'; omega))
  have hq_mem : (a :: intSteps a b)[i + 1] ∈ intSteps a b :=
    List.getElem_mem (by simp at hi'; omega)
  rw [intSteps_mem] at hq_mem
  have hp_x : p.1 = x := (congrArg Prod.fst hp_eq).symm
  have hq_x : q.1 = x := (congrArg Prod.fst hq_eq).symm
  have hp_y : p.2 = (a :: intSteps a b)[i] := (congrArg Prod.snd hp_eq).symm
  have hq_y : q.2 = (a :: intSteps a b)[i + 1] := (congrArg Prod.snd hq_eq).symm
  refine ⟨hp_x, hq_x, ?_⟩
  rcases lt_trichotomy a b with hab | hab | hba
  · left
    have hstep := hdiff.1 hab
    have hq_le : q.2 ≤ b := by rw [hq_y]; rcases hq_mem with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hp_ge : a ≤ p.2 := by
      rw [hp_y]; rcases hp_mem with h | h
      · omega
      · rw [intSteps_mem] at h; rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    exact ⟨hab, hp_ge, by omega, hq_le⟩
  · subst hab; simp [intSteps] at hi'
  · right
    have hstep := hdiff.2 hba
    have hq_ge : b ≤ q.2 := by rw [hq_y]; rcases hq_mem with ⟨_, _⟩ | ⟨h, _⟩ <;> omega
    have hp_le : p.2 ≤ a := by
      rw [hp_y]; rcases hp_mem with h | h
      · omega
      · rw [intSteps_mem] at h; rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    exact ⟨hba, hq_ge, by omega, hp_le⟩

/-! ### 2. `13`-Grid Fine Expansion with Crossing Boxes & Optional Parity Bump -/

/-- Fine points emitted by one coarse unit step `c₁ → c₂`, skipping crossing-box interiors `(-5, 5)^2`.
    When `addBump = true` (used ONLY on a non-crossing vertical-North step `(0, 1)`), inserts the single
    parity-flipping point `(13 * c₁.1 - 1, 13 * c₁.2 + 7)` between `(13 * c₁.1, 13 * c₁.2 + 6)` and
    `(13 * c₁.1, 13 * c₁.2 + 7)`! -/
def expandStep (isCross : Point → Bool) (c₁ c₂ : Point) (addBump : Bool) : List Point :=
  let dx := c₂.1 - c₁.1
  let dy := c₂.2 - c₁.2
  let lo : ℤ := if isCross c₁ then 5 else 1
  let hi : ℤ := if isCross c₂ then 8 else 13
  let raw := (List.range (hi - lo + 1).toNat).map fun (t : ℕ) =>
    (13 * c₁.1 + (lo + (t : ℤ)) * dx, 13 * c₁.2 + (lo + (t : ℤ)) * dy)
  if addBump then
    (raw.take 6) ++ [(13 * c₁.1 - 1, 13 * c₁.2 + 7)] ++ (raw.drop 6)
  else
    raw

lemma expandStep_length_le (isCross : Point → Bool) (c₁ c₂ : Point) (addBump : Bool) :
    (expandStep isCross c₁ c₂ addBump).length ≤ 14 := by
  cases hc1 : isCross c₁ <;> cases hc2 : isCross c₂ <;> cases hb : addBump <;>
    simp [expandStep, hc1, hc2, hb]

lemma expandStep_ne_nil (isCross : Point → Bool) (c₁ c₂ : Point) (addBump : Bool) :
    expandStep isCross c₁ c₂ addBump ≠ [] := by
  cases hc1 : isCross c₁ <;> cases hc2 : isCross c₂ <;> cases hb : addBump <;>
    (intro h; have := congrArg List.length h; simp [expandStep, hc1, hc2, hb] at this)

/-- Entry point of `c₂` at the end of step `c₁ → c₂`. -/
def stepEndPt (isCross : Point → Bool) (c₁ c₂ : Point) : Point :=
  let dx := c₂.1 - c₁.1; let dy := c₂.2 - c₁.2
  if isCross c₂ then (13 * c₂.1 - 5 * dx, 13 * c₂.2 - 5 * dy) else (13 * c₂.1, 13 * c₂.2)

/-- Exit point of `c₁` at the start of step `c₁ → c₂` (only emitted if `isCross c₁ = true`). -/
def stepStartPt (isCross : Point → Bool) (c₁ c₂ : Point) : Point :=
  let dx := c₂.1 - c₁.1; let dy := c₂.2 - c₁.2
  if isCross c₁ then (13 * c₁.1 + 5 * dx, 13 * c₁.2 + 5 * dy) else (13 * c₁.1, 13 * c₁.2)

lemma expandStep_getLast (isCross : Point → Bool) (c₁ c₂ : Point) (addBump : Bool)
    (hbump : addBump = true → isCross c₁ = false ∧ isCross c₂ = false) :
    (expandStep isCross c₁ c₂ addBump).getLast (expandStep_ne_nil isCross c₁ c₂ addBump) =
      stepEndPt isCross c₁ c₂ := by
  suffices h : ∀ (l : List Point) (hl : l ≠ []), l = expandStep isCross c₁ c₂ addBump →
      l.getLast hl = stepEndPt isCross c₁ c₂ from h _ _ rfl
  intro l hl hEq
  cases addBump
  · cases hc1 : isCross c₁ <;> cases hc2 : isCross c₂ <;>
    · simp only [expandStep, hc1, hc2, Bool.false_eq_true, ↓reduceIte] at hEq
      subst hEq
      simp only [stepEndPt, hc2, Bool.false_eq_true, ↓reduceIte]
      rw [List.getLast_map, List.getLast_range]; simp; constructor <;> ring
  · obtain ⟨hc1, hc2⟩ := hbump rfl
    simp only [expandStep, hc1, hc2, Bool.false_eq_true, ↓reduceIte] at hEq
    subst hEq
    simp only [stepEndPt, hc2, Bool.false_eq_true, ↓reduceIte]
    have hdrop : ((List.range ((13 : ℤ) - 1 + 1).toNat).map fun (t : ℕ) =>
        (13 * c₁.1 + (1 + (t : ℤ)) * (c₂.1 - c₁.1),
         13 * c₁.2 + (1 + (t : ℤ)) * (c₂.2 - c₁.2))).drop 6 ≠ [] := by
      intro h; have := congrArg List.length h; simp at this
    rw [List.getLast_append_of_ne_nil _ hdrop, List.getLast_drop hdrop, List.getLast_map, List.getLast_range]
    simp; constructor <;> ring

/-- Every consecutive step inside `prev :: expandStep isCross c₁ c₂ addBump` is EITHER a `triAdj` step
    OR (when `isCross c₁ = true` and `prev` is the matching opposite crossing port) the crossing step
    `(prev, stepStartPt isCross c₁ c₂)`! -/
lemma expandStep_chain_steps (isCross : Point → Bool) (c₁ c₂ prev : Point) (addBump : Bool)
    (hunit : (c₂.1 - c₁.1 = 1 ∧ c₂.2 - c₁.2 = 0) ∨ (c₂.1 - c₁.1 = -1 ∧ c₂.2 - c₁.2 = 0) ∨
             (c₂.1 - c₁.1 = 0 ∧ c₂.2 - c₁.2 = 1) ∨ (c₂.1 - c₁.1 = 0 ∧ c₂.2 - c₁.2 = -1))
    (hprev : isCross c₁ = false → prev = (13 * c₁.1, 13 * c₁.2))
    (hbump : addBump = true → isCross c₁ = false ∧ isCross c₂ = false ∧ c₂.1 = c₁.1 ∧ c₂.2 = c₁.2 + 1) :
    ∀ p q : Point, isChainStep p q (prev :: expandStep isCross c₁ c₂ addBump) →
      triAdj p q ∨
      (isCross c₁ = true ∧ ((p = prev ∧ q = stepStartPt isCross c₁ c₂) ∨
                            (p = stepStartPt isCross c₁ c₂ ∧ q = prev))) := by
  intro p q hst
  have hstep_adj : ∀ (a b : Point), (b.1 - a.1 = 1 ∧ b.2 - a.2 = 0) ∨ (b.1 - a.1 = -1 ∧ b.2 - a.2 = 0) ∨
      (b.1 - a.1 = 0 ∧ b.2 - a.2 = 1) ∨ (b.1 - a.1 = 0 ∧ b.2 - a.2 = -1) ∨
      (b.1 - a.1 = -1 ∧ b.2 - a.2 = 1) → triAdj a b := by
    intro a b h; unfold triAdj ptSub dirList
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  have hchain_idx : ∀ l : List Point, isChainStep p q l →
      ∃ (i : ℕ) (hi : i + 1 < l.length), (p = l[i] ∧ q = l[i + 1]) ∨ (p = l[i + 1] ∧ q = l[i]) := by
    intro l; induction l with
    | nil => intro h; cases h
    | cons a tl ih =>
        cases tl with
        | nil => intro h; cases h
        | cons b tl' =>
            intro h; rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hrec
            · exact ⟨0, by simp, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨0, by simp, Or.inr ⟨rfl, rfl⟩⟩
            · rcases ih hrec with ⟨i, hi, hpair⟩
              exact ⟨i + 1, by simp at hi ⊢; omega, hpair⟩
  have hraw_adj : ∀ (lo hi : ℤ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi),
      let raw := (List.range (hi - lo + 1).toNat).map fun (t : ℕ) =>
        (13 * c₁.1 + (lo + (t : ℤ)) * (c₂.1 - c₁.1), 13 * c₁.2 + (lo + (t : ℤ)) * (c₂.2 - c₁.2))
      ∀ (i : ℕ) (hidx : i + 1 < raw.length), triAdj raw[i] raw[i + 1] := by
    intro lo hi hlo hhi raw i hidx
    simp only [raw, List.getElem_map, List.getElem_range]
    apply hstep_adj
    rcases hunit with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  rcases hb : addBump with _ | _
  · -- No bump
    unfold expandStep at hst
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hst
    rcases hchain_idx _ hst with ⟨i, hi, hpair⟩
    cases i with
    | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map, List.getElem_range,
          Nat.cast_zero, add_zero] at hpair
        cases hc1 : isCross c₁
        · left
          have hp0 := hprev hc1
          simp only [hc1, Bool.false_eq_true, ↓reduceIte, one_mul] at hpair
          have hadj : triAdj prev (13 * c₁.1 + (c₂.1 - c₁.1), 13 * c₁.2 + (c₂.2 - c₁.2)) := by
            rw [hp0]; apply hstep_adj
            rcases hunit with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadj
          · exact SignedToPosTri.triAdj_symm _ _ hadj
        · right
          simp only [hc1, ↓reduceIte] at hpair
          exact ⟨rfl, by simpa [stepStartPt, hc1] using hpair⟩
    | succ j =>
        left
        simp only [List.getElem_cons_succ] at hpair
        have hadj := hraw_adj (if isCross c₁ = true then 5 else 1) (if isCross c₂ = true then 8 else 13)
          (by cases isCross c₁ <;> norm_num) (by cases isCross c₁ <;> cases isCross c₂ <;> norm_num)
          j (by simp at hi ⊢; omega)
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · exact SignedToPosTri.triAdj_symm _ _ hadj
  · -- Bump on vertical-North non-crossing step `(c₁.1, c₁.2) → (c₁.1, c₁.2 + 1)`
    obtain ⟨hc1, hc2, hx, hy⟩ := hbump hb
    have hp0 := hprev hc1
    unfold expandStep at hst
    simp only [hb, hc1, hc2, Bool.false_eq_true, ↓reduceIte, hx, hy, sub_self, mul_zero, add_zero,
      add_sub_cancel_left, mul_one] at hst
    -- Explicit 15-element chain `[0, 1, 2, 3, 4, 5, 6, BUMP, 7, 8, 9, 10, 11, 12, 13]`!
    have hexp : prev :: (((List.range ((13 : ℤ) - 1 + 1).toNat).map fun (t : ℕ) => (13 * c₁.1, 13 * c₁.2 + (1 + (t : ℤ)))).take 6 ++
        [(13 * c₁.1 - 1, 13 * c₁.2 + 7)] ++
        ((List.range ((13 : ℤ) - 1 + 1).toNat).map fun (t : ℕ) => (13 * c₁.1, 13 * c₁.2 + (1 + (t : ℤ)))).drop 6) =
        [ (13 * c₁.1, 13 * c₁.2), (13 * c₁.1, 13 * c₁.2 + 1), (13 * c₁.1, 13 * c₁.2 + 2),
          (13 * c₁.1, 13 * c₁.2 + 3), (13 * c₁.1, 13 * c₁.2 + 4), (13 * c₁.1, 13 * c₁.2 + 5),
          (13 * c₁.1, 13 * c₁.2 + 6), (13 * c₁.1 - 1, 13 * c₁.2 + 7), (13 * c₁.1, 13 * c₁.2 + 7),
          (13 * c₁.1, 13 * c₁.2 + 8), (13 * c₁.1, 13 * c₁.2 + 9), (13 * c₁.1, 13 * c₁.2 + 10),
          (13 * c₁.1, 13 * c₁.2 + 11), (13 * c₁.1, 13 * c₁.2 + 12), (13 * c₁.1, 13 * c₁.2 + 13) ] := by
      rw [hp0]; rfl
    rw [hexp] at hst
    left
    have ht : ∀ a b : Point,
        (b.1 - a.1 = 0 ∧ b.2 - a.2 = 1) ∨ (b.1 - a.1 = -1 ∧ b.2 - a.2 = 1) ∨ (b.1 - a.1 = 1 ∧ b.2 - a.2 = 0) →
        triAdj a b := fun a b h => hstep_adj a b (by rcases h with h | h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inr h))); exact Or.inl h)
    repeat (
      rcases hst with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hst
      · exact ht _ _ (by omega)
      · exact SignedToPosTri.triAdj_symm _ _ (ht _ _ (by omega)))
    cases hst

/-- Expand a coarse polyline `c₀ :: rest` (starting at non-crossing `c₀`) into its fine points
    (excluding `13 • c₀`, ending at `13 • last` when `last` is non-crossing), with an optional
    1-point parity bump on the designated step `(b1, b2)`. -/
def expandCoarse (isCross : Point → Bool) (bumpStep : Option (Point × Point)) :
    List Point → List Point
  | [] => []
  | [_] => []
  | c₁ :: c₂ :: tl =>
      let addB := match bumpStep with
        | some (b1, b2) => decide (c₁ = b1 ∧ c₂ = b2)
        | none => false
      expandStep isCross c₁ c₂ addB ++ expandCoarse isCross bumpStep (c₂ :: tl)

lemma expandCoarse_length_le (isCross : Point → Bool) (bumpStep : Option (Point × Point))
    (l : List Point) :
    (expandCoarse isCross bumpStep l).length ≤ 14 * l.length := by
  induction l with
  | nil => simp [expandCoarse]
  | cons c₁ tl ih =>
      cases tl with
      | nil => simp [expandCoarse]
      | cons c₂ tl' =>
          have h2 : (expandCoarse isCross bumpStep (c₂ :: tl')).length ≤ 14 * (tl'.length + 1) := by
            simpa only [List.length_cons] using ih
          have h1 : ∀ b : Bool, (expandStep isCross c₁ c₂ b).length ≤ 14 :=
            fun b => expandStep_length_le isCross c₁ c₂ b
          simp only [expandCoarse, List.length_append, List.length_cons]
          have := h1 (match bumpStep with | some (b1, b2) => decide (c₁ = b1 ∧ c₂ = b2) | none => false)
          cases bumpStep with
          | none =>
              have h0 := expandStep_length_le isCross c₁ c₂ false
              simp only [Nat.mul_succ]; omega
          | some bp =>
              have h0 := expandStep_length_le isCross c₁ c₂ (decide (c₁ = bp.1 ∧ c₂ = bp.2))
              simp only [Nat.mul_succ]; omega

lemma expandCoarse_mem_iff (isCross : Point → Bool) (bumpStep : Option (Point × Point))
    (l : List Point) (q : Point) :
    q ∈ expandCoarse isCross bumpStep l ↔
      ∃ c₁ c₂ : Point, isDirStep c₁ c₂ l ∧
        q ∈ expandStep isCross c₁ c₂ (match bumpStep with | some (b1, b2) => decide (c₁ = b1 ∧ c₂ = b2) | none => false) := by
  induction l with
  | nil => simp [expandCoarse, isDirStep]
  | cons c₁ tl ih =>
      cases tl with
      | nil => simp [expandCoarse, isDirStep]
      | cons c₂ tl' =>
          simp only [expandCoarse, List.mem_append, isDirStep, ih]
          constructor
          · rintro (h | ⟨a, b, hab, hq⟩)
            · exact ⟨c₁, c₂, Or.inl ⟨rfl, rfl⟩, h⟩
            · exact ⟨a, b, Or.inr hab, hq⟩
          · rintro ⟨a, b, (⟨rfl, rfl⟩ | hab), hq⟩
            · exact Or.inl hq
            · exact Or.inr ⟨a, b, hab, hq⟩

/-- Mod-13 classification of every point emitted by `expandStep`! -/
lemma expandStep_mem_classify (isCross : Point → Bool) (c₁ c₂ : Point) (addBump : Bool)
    (hunit : (c₂.1 - c₁.1 = 1 ∧ c₂.2 - c₁.2 = 0) ∨ (c₂.1 - c₁.1 = -1 ∧ c₂.2 - c₁.2 = 0) ∨
             (c₂.1 - c₁.1 = 0 ∧ c₂.2 - c₁.2 = 1) ∨ (c₂.1 - c₁.1 = 0 ∧ c₂.2 - c₁.2 = -1))
    (hbump : addBump = true → isCross c₁ = false ∧ isCross c₂ = false ∧ c₂.1 = c₁.1 ∧ c₂.2 = c₁.2 + 1)
    (q : Point) (hq : q ∈ expandStep isCross c₁ c₂ addBump) :
    (q = (13 * c₂.1, 13 * c₂.2) ∧ isCross c₂ = false) ∨
    (∃ m : ℤ, (if isCross c₁ then 5 else 1) ≤ m ∧ m ≤ (if isCross c₂ then 8 else 12) ∧
      q = (13 * c₁.1 + m * (c₂.1 - c₁.1), 13 * c₁.2 + m * (c₂.2 - c₁.2))) ∨
    (addBump = true ∧ q = (13 * c₁.1 - 1, 13 * c₁.2 + 7)) := by
  dsimp only [expandStep] at hq
  set lo : ℤ := if isCross c₁ then 5 else 1
  set hi : ℤ := if isCross c₂ then 8 else 13
  set raw := (List.range (hi - lo + 1).toNat).map fun (t : ℕ) =>
    (13 * c₁.1 + (lo + (t : ℤ)) * (c₂.1 - c₁.1), 13 * c₁.2 + (lo + (t : ℤ)) * (c₂.2 - c₁.2))
  have hraw_mem : ∀ q' ∈ raw,
      (q' = (13 * c₂.1, 13 * c₂.2) ∧ isCross c₂ = false) ∨
      (∃ m : ℤ, (if isCross c₁ then 5 else 1) ≤ m ∧ m ≤ (if isCross c₂ then 8 else 12) ∧
        q' = (13 * c₁.1 + m * (c₂.1 - c₁.1), 13 * c₁.2 + m * (c₂.2 - c₁.2))) := by
    intro q' hq'
    rcases List.mem_map.mp hq' with ⟨t, ht, rfl⟩
    rw [List.mem_range] at ht
    let m : ℤ := lo + (t : ℤ)
    by_cases hm13 : m = 13
    · left
      have hc2 : isCross c₂ = false := by
        cases h2 : isCross c₂
        · rfl
        · cases h1 : isCross c₁ <;> simp [lo, hi, h1, h2] at ht <;> dsimp only [m, lo] at hm13 <;> simp [h1] at hm13 <;> omega
      exact ⟨Prod.ext (by dsimp only [m] at hm13; rw [hm13]; ring)
                      (by dsimp only [m] at hm13; rw [hm13]; ring), hc2⟩
    · right
      refine ⟨m, ?_, ?_, rfl⟩
      · dsimp only [m, lo]; omega
      · cases h1 : isCross c₁ <;> cases h2 : isCross c₂ <;> simp [lo, hi, h1, h2] at ht ⊢ <;> dsimp only [m, lo] at hm13 ⊢ <;> simp [h1] at hm13 ⊢ <;> omega
  split_ifs at hq with hb
  · simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with (htk | rfl) | hdr
    · rcases hraw_mem q (List.mem_of_mem_take htk) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hb, rfl⟩)
    · rcases hraw_mem q (List.mem_of_mem_drop hdr) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · rcases hraw_mem q hq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

lemma expandStep_nodup (isCross : Point → Bool) (c₁ c₂ : Point) (addBump : Bool)
    (hunit : (c₂.1 - c₁.1 = 1 ∧ c₂.2 - c₁.2 = 0) ∨ (c₂.1 - c₁.1 = -1 ∧ c₂.2 - c₁.2 = 0) ∨
             (c₂.1 - c₁.1 = 0 ∧ c₂.2 - c₁.2 = 1) ∨ (c₂.1 - c₁.1 = 0 ∧ c₂.2 - c₁.2 = -1))
    (hbump : addBump = true → isCross c₁ = false ∧ isCross c₂ = false ∧ c₂.1 = c₁.1 ∧ c₂.2 = c₁.2 + 1) :
    (expandStep isCross c₁ c₂ addBump).Nodup := by
  dsimp only [expandStep]
  set lo : ℤ := if isCross c₁ then 5 else 1
  set hi : ℤ := if isCross c₂ then 8 else 13
  set raw := (List.range (hi - lo + 1).toNat).map fun (t : ℕ) =>
    (13 * c₁.1 + (lo + (t : ℤ)) * (c₂.1 - c₁.1), 13 * c₁.2 + (lo + (t : ℤ)) * (c₂.2 - c₁.2))
  have hraw_nd : raw.Nodup := by
    refine (List.nodup_range).map fun t₁ t₂ h => ?_
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp only at h1 h2
    rcases hunit with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp [hx, hy] at h1 h2 <;> omega
  split_ifs with hb
  · obtain ⟨hc1, hc2, hx, hy⟩ := hbump hb
    have hnd_split : (raw.take 6 ++ raw.drop 6).Nodup := by rw [List.take_append_drop]; exact hraw_nd
    have hnotmem : (13 * c₁.1 - 1, 13 * c₁.2 + 7) ∉ raw := by
      intro hm; rcases List.mem_map.mp hm with ⟨t, _, ht⟩
      have h1 := congrArg Prod.fst ht; dsimp only at h1; rw [hx, sub_self, mul_zero, add_zero] at h1; omega
    have h1 := List.nodup_append.mp hnd_split
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨h1.1, List.nodup_singleton _, fun a ha b hb' heq => by
      simp only [List.mem_singleton] at hb'; subst hb'; subst heq; exact hnotmem (List.mem_of_mem_take ha)⟩,
      h1.2.1, fun a ha b hb' heq => by
        subst heq; rcases List.mem_append.mp ha with h | h
        · exact h1.2.2 a h a hb' rfl
        · simp only [List.mem_singleton] at h; subst h; exact hnotmem (List.mem_of_mem_drop hb')⟩
  · exact hraw_nd

/-! ### 3. Port Assignment & 7-Segment Orthogonal Highway Routing for Degree-`≤ 3` `GridSignedHeis R` -/

/-- Period `Q := 2 * R + 2` ensuring same-residue vertices at distinct coordinates are separated by `≥ 2*R + 2`. -/
def routeQ (R : ℕ) : ℕ := 2 * R + 2

/-- Cell stride `S := 6 * Q + 4` giving disjoint mod-`S` bands for ports `{-1,0,1}`,
    `H_end` & `V_lane` `[2, 3Q + 1]`, and `H_start` `[3Q + 2, 6Q + 1]`. -/
def routeS (R : ℕ) : ℕ := 6 * routeQ R + 4

/-- Upper bound on the coarse polyline length of ANY edge in `GridSignedHeis R`. -/
def routeCoarseMax (R : ℕ) : ℕ := 2 * routeS R * (R + 1) + 21 * routeQ R + 20

/-- Fixed constant number of parallel `subdivideOddPaths` rounds (depends ONLY on `R`!). -/
def routeSubdivRounds (R : ℕ) : ℕ := Nat.clog 3 (14 * (routeCoarseMax R + 1) + 2)

/-- List of edge indices incident to vertex `u` in `G`. -/
def incEdgeIndices {R : ℕ} (G : GridSignedHeis R) (u : Fin G.N) : List (Fin G.ham.edges.length) :=
  (List.finRange G.ham.edges.length).filter fun k =>
    decide (G.ham.edges[k.val].u = u ∨ G.ham.edges[k.val].v = u)

lemma incEdgeIndices_length {R : ℕ} (G : GridSignedHeis R) (u : Fin G.N) :
    (incEdgeIndices G u).length = edgeDeg G.ham.edges u := by
  unfold incEdgeIndices edgeDeg
  have h1 : G.ham.edges = (List.finRange G.ham.edges.length).map fun k => G.ham.edges[k.val] := by
    apply List.ext_getElem (by simp); intro i hi _; simp
  conv_rhs => rw [h1]
  rw [List.filter_map, List.length_map]; rfl

lemma incEdgeIndices_nodup {R : ℕ} (G : GridSignedHeis R) (u : Fin G.N) :
    (incEdgeIndices G u).Nodup :=
  (List.nodup_finRange _).filter _

/-- Unique port index `p ∈ {0, 1, 2}` assigned to edge `k` at an incident vertex `u`. -/
def portOf {R : ℕ} (G : GridSignedHeis R) (u : Fin G.N) (k : Fin G.ham.edges.length) : ℕ :=
  (incEdgeIndices G u).idxOf k

lemma portOf_lt_three {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3)
    (u : Fin G.N) (k : Fin G.ham.edges.length)
    (hinc : G.ham.edges[k.val].u = u ∨ G.ham.edges[k.val].v = u) :
    portOf G u k < 3 := by
  unfold portOf
  have hmem : k ∈ incEdgeIndices G u :=
    List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hinc⟩
  have hlt := List.idxOf_lt_length_iff.mpr hmem
  rw [incEdgeIndices_length] at hlt
  have := hdeg u; omega

lemma portOf_inj {R : ℕ} (G : GridSignedHeis R) (u : Fin G.N)
    {k₁ k₂ : Fin G.ham.edges.length}
    (h1 : G.ham.edges[k₁.val].u = u ∨ G.ham.edges[k₁.val].v = u)
    (h2 : G.ham.edges[k₂.val].u = u ∨ G.ham.edges[k₂.val].v = u)
    (heq : portOf G u k₁ = portOf G u k₂) : k₁ = k₂ := by
  unfold portOf at heq
  have hm1 : k₁ ∈ incEdgeIndices G u := List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true h1⟩
  have hm2 : k₂ ∈ incEdgeIndices G u := List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true h2⟩
  have hlt1 := List.idxOf_lt_length_iff.mpr hm1
  have hlt2 := List.idxOf_lt_length_iff.mpr hm2
  have hg1 := List.getElem_idxOf hlt1
  have hg2 := List.getElem_idxOf hlt2
  rw [← hg1, ← hg2]; congr 1

/-- Coarse vertex coordinate `V(u) = (S * x_u, S * y_u)`. -/
def coarseV {R : ℕ} (G : GridSignedHeis R) (u : Fin G.N) : Point :=
  ((routeS R : ℤ) * (G.pos u).1, (routeS R : ℤ) * (G.pos u).2)

/-- Coarse port `x`-coordinate `S * x_u + p - 1` (`p ∈ {0, 1, 2}`). -/
def xPort {R : ℕ} (G : GridSignedHeis R) (u : Fin G.N) (p : ℕ) : ℤ :=
  (routeS R : ℤ) * (G.pos u).1 + (p : ℤ) - 1

/-- Coarse vertical highway `x`-coordinate `S * x_v + 2 + 3 * (y_v emod Q) + p`. -/
def xLane {R : ℕ} (G : GridSignedHeis R) (v : Fin G.N) (p : ℕ) : ℤ :=
  (routeS R : ℤ) * (G.pos v).1 + 2 + 3 * ((G.pos v).2 % (routeQ R : ℤ)) + (p : ℤ)

/-- Coarse upper horizontal highway `y`-coordinate `S * y_u + 3Q + 2 + 3 * (x_u emod Q) + p`. -/
def yStart {R : ℕ} (G : GridSignedHeis R) (u : Fin G.N) (p : ℕ) : ℤ :=
  (routeS R : ℤ) * (G.pos u).2 + 3 * (routeQ R : ℤ) + 2 + 3 * ((G.pos u).1 % (routeQ R : ℤ)) + (p : ℤ)

/-- Coarse lower horizontal highway `y`-coordinate `S * y_v + 2 + 3 * (x_v emod Q) + p`. -/
def yEnd {R : ℕ} (G : GridSignedHeis R) (v : Fin G.N) (p : ℕ) : ℤ :=
  (routeS R : ℤ) * (G.pos v).2 + 2 + 3 * ((G.pos v).1 % (routeQ R : ℤ)) + (p : ℤ)

/-- The 7-segment coarse polyline for edge `k` (starting at `coarseV e.u`, ending at `coarseV e.v`). -/
def edgeCoarseTail {R : ℕ} (G : GridSignedHeis R) (k : Fin G.ham.edges.length) : List Point :=
  let e := G.ham.edges[k.val]
  let pu := portOf G e.u k
  let pv := portOf G e.v k
  let Xu := (routeS R : ℤ) * (G.pos e.u).1
  let Yu := (routeS R : ℤ) * (G.pos e.u).2
  let Xv := (routeS R : ℤ) * (G.pos e.v).1
  let Yv := (routeS R : ℤ) * (G.pos e.v).2
  let xpu := xPort G e.u pu
  let xpv := xPort G e.v pv
  let ysu := yStart G e.u pu
  let yev := yEnd G e.v pv
  let xlv := xLane G e.v pv
  hSegPts Yu Xu xpu ++
  vSegPts xpu Yu ysu ++
  hSegPts ysu xpu xlv ++
  vSegPts xlv ysu yev ++
  hSegPts yev xlv xpv ++
  vSegPts xpv yev Yv ++
  hSegPts Yv xpv Xv

/-- Full coarse polyline `coarseV e.u :: edgeCoarseTail G k`. -/
def edgeCoarsePath {R : ℕ} (G : GridSignedHeis R) (k : Fin G.ham.edges.length) : List Point :=
  coarseV G G.ham.edges[k.val].u :: edgeCoarseTail G k

/-- Explicit list of the (at most 4) closed horizontal segments `(y, xmin, xmax)` of edge `k`. -/
def edgeHSegs {R : ℕ} (G : GridSignedHeis R) (k : Fin G.ham.edges.length) : List (ℤ × ℤ × ℤ) :=
  let e := G.ham.edges[k.val]
  let pu := portOf G e.u k
  let pv := portOf G e.v k
  let Xu := (routeS R : ℤ) * (G.pos e.u).1
  let Yu := (routeS R : ℤ) * (G.pos e.u).2
  let Xv := (routeS R : ℤ) * (G.pos e.v).1
  let Yv := (routeS R : ℤ) * (G.pos e.v).2
  let xpu := xPort G e.u pu
  let xpv := xPort G e.v pv
  let ysu := yStart G e.u pu
  let yev := yEnd G e.v pv
  let xlv := xLane G e.v pv
  (if Xu ≠ xpu then [(Yu, min Xu xpu, max Xu xpu)] else []) ++
  [(ysu, min xpu xlv, max xpu xlv), (yev, min xlv xpv, max xlv xpv)] ++
  (if xpv ≠ Xv then [(Yv, min xpv Xv, max xpv Xv)] else [])

/-- Explicit list of the 3 closed vertical segments `(x, ymin, ymax)` of edge `k`. -/
def edgeVSegs {R : ℕ} (G : GridSignedHeis R) (k : Fin G.ham.edges.length) : List (ℤ × ℤ × ℤ) :=
  let e := G.ham.edges[k.val]
  let pu := portOf G e.u k
  let pv := portOf G e.v k
  let Yu := (routeS R : ℤ) * (G.pos e.u).2
  let Yv := (routeS R : ℤ) * (G.pos e.v).2
  let xpu := xPort G e.u pu
  let xpv := xPort G e.v pv
  let ysu := yStart G e.u pu
  let yev := yEnd G e.v pv
  let xlv := xLane G e.v pv
  [(xpu, Yu, ysu), (xlv, min ysu yev, max ysu yev), (xpv, Yv, yev)]

/-- Point `c` lies strictly in the interior of horizontal segment `(y, xmin, xmax)`. -/
def inHSegInt (c : Point) (s : ℤ × ℤ × ℤ) : Bool :=
  decide (c.2 = s.1 ∧ s.2.1 < c.1 ∧ c.1 < s.2.2)

/-- Point `c` lies strictly in the interior of vertical segment `(x, ymin, ymax)`. -/
def inVSegInt (c : Point) (s : ℤ × ℤ × ℤ) : Bool :=
  decide (c.1 = s.1 ∧ s.2.1 < c.2 ∧ c.2 < s.2.2)

/-- Decidable crossing predicate: `c` lies in the strict interior of SOME horizontal segment
    AND SOME vertical segment of `G`! -/
def isCrossPt {R : ℕ} (G : GridSignedHeis R) (c : Point) : Bool :=
  ((List.finRange G.ham.edges.length).any fun k => (edgeHSegs G k).any (inHSegInt c)) &&
  ((List.finRange G.ham.edges.length).any fun k => (edgeVSegs G k).any (inVSegInt c))

/-- Explicit list of all coarse crossing points of `G` (deduplicated). -/
def allCrossPts {R : ℕ} (G : GridSignedHeis R) : List Point :=
  ((List.finRange G.ham.edges.length).flatMap fun kH =>
    (edgeHSegs G kH).flatMap fun sH =>
    (List.finRange G.ham.edges.length).flatMap fun kV =>
    (edgeVSegs G kV).filterMap fun sV =>
      if sH.2.1 < sV.1 ∧ sV.1 < sH.2.2 ∧ sV.2.1 < sH.1 ∧ sH.1 < sV.2.2
      then some (sV.1, sH.1) else none).eraseDups

lemma mem_allCrossPts_iff {R : ℕ} (G : GridSignedHeis R) (c : Point) :
    c ∈ allCrossPts G ↔ isCrossPt G c = true := by
  unfold allCrossPts isCrossPt
  rw [List.mem_eraseDups]
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and,
    Bool.and_eq_true, List.any_eq_true, inHSegInt, inVSegInt, decide_eq_true_eq]
  constructor
  · rintro ⟨kH, sH, hsH, kV, sV, hsV, hcond⟩
    split_ifs at hcond with hc
    injection hcond with hceq
    subst hceq
    exact ⟨⟨kH, sH, hsH, rfl, hc.1, hc.2.1⟩, ⟨kV, sV, hsV, rfl, hc.2.2.1, hc.2.2.2⟩⟩
  · rintro ⟨⟨kH, sH, hsH, hHy, hHx1, hHx2⟩, ⟨kV, sV, hsV, hVx, hVy1, hVy2⟩⟩
    refine ⟨kH, sH, hsH, kV, sV, hsV, ?_⟩
    have hc : sH.2.1 < sV.1 ∧ sV.1 < sH.2.2 ∧ sV.2.1 < sH.1 ∧ sH.1 < sV.2.2 := by
      rw [← hVx, ← hHy]; exact ⟨hHx1, hHx2, hVy1, hVy2⟩
    rw [if_pos hc]; exact congrArg some (Prod.ext hVx.symm hHy.symm)

/-! ### 4. Core Mod-`S` Disjointness & Clean-Crossing Theorems -/

lemma routeS_bounds (R : ℕ) :
    2 ≤ routeQ R ∧
    (routeS R : ℤ) = 6 * (routeQ R : ℤ) + 4 ∧
    0 < (routeQ R : ℤ) ∧ 0 < (routeS R : ℤ) := by
  refine ⟨by unfold routeQ; omega, by unfold routeS; push_cast; ring, by unfold routeQ; omega, by unfold routeS routeQ; omega⟩

lemma emod_Q_bounds (R : ℕ) (z : ℤ) :
    0 ≤ z % (routeQ R : ℤ) ∧ z % (routeQ R : ℤ) < (routeQ R : ℤ) := by
  have hq : (0 : ℤ) < (routeQ R : ℤ) := by unfold routeQ; omega
  exact ⟨Int.emod_nonneg z hq.ne', Int.emod_lt_of_pos z hq⟩

lemma emod_eq_and_abs_sub_lt {Q a b : ℤ} (hQ : 0 < Q)
    (hmod : a % Q = b % Q) (hlt : |a - b| < Q) : a = b := by
  have hd : a - b = Q * (a / Q - b / Q) := by
    have h1 := Int.mul_ediv_add_emod a Q
    have h2 := Int.mul_ediv_add_emod b Q
    nlinarith only [h1, h2, hmod]
  have hq0 : a / Q - b / Q = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : a - b ≤ -Q := by nlinarith only [hd, h, hQ]
      rw [abs_lt] at hlt; omega
    · have : Q ≤ a - b := by nlinarith only [hd, h, hQ]
      rw [abs_lt] at hlt; omega
  rw [hq0, mul_zero] at hd; omega

/-- Modular separation: if `S * a + r₁ = S * b + r₂` with `-1 ≤ r₁, r₂ ≤ S - 2`, then `a = b ∧ r₁ = r₂`! -/
lemma modS_eq {S a b r₁ r₂ : ℤ} (hS : 3 ≤ S)
    (h1 : -1 ≤ r₁ ∧ r₁ ≤ S - 2) (h2 : -1 ≤ r₂ ∧ r₂ ≤ S - 2)
    (heq : S * a + r₁ = S * b + r₂) : a = b ∧ r₁ = r₂ := by
  have hab : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith only [heq, h1, h2, hS, hlt]
    · nlinarith only [heq, h1, h2, hS, hgt]
  exact ⟨hab, by rw [hab] at heq; linarith only [heq]⟩

/-- Every `xPort` has offset in `[-1, 1]`; every `xLane` and `yEnd` in `[2, 3Q + 1]`;
    every `yStart` in `[3Q + 2, 6Q + 1]`. -/
lemma lane_offset_bounds {R : ℕ} (G : GridSignedHeis R) (u : Fin G.N) {p : ℕ} (hp : p < 3) :
    let S := (routeS R : ℤ)
    let Q := (routeQ R : ℤ)
    (-1 ≤ (p : ℤ) - 1 ∧ (p : ℤ) - 1 ≤ 1) ∧
    (2 ≤ 2 + 3 * ((G.pos u).2 % Q) + (p : ℤ) ∧ 2 + 3 * ((G.pos u).2 % Q) + (p : ℤ) ≤ 3 * Q + 1) ∧
    (2 ≤ 2 + 3 * ((G.pos u).1 % Q) + (p : ℤ) ∧ 2 + 3 * ((G.pos u).1 % Q) + (p : ℤ) ≤ 3 * Q + 1) ∧
    (3 * Q + 2 ≤ 3 * Q + 2 + 3 * ((G.pos u).1 % Q) + (p : ℤ) ∧
      3 * Q + 2 + 3 * ((G.pos u).1 % Q) + (p : ℤ) ≤ 6 * Q + 1) := by
  have h1 := emod_Q_bounds R (G.pos u).1
  have h2 := emod_Q_bounds R (G.pos u).2
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

lemma xPort_ne_xLane {R : ℕ} (G : GridSignedHeis R) (u v : Fin G.N) {pu pv : ℕ}
    (hpu : pu < 3) (hpv : pv < 3) : xPort G u pu ≠ xLane G v pv := by
  intro heq
  unfold xPort xLane at heq
  have hS := routeS_bounds R
  have hb1 := (lane_offset_bounds G u hpu).1
  have hb2 := (lane_offset_bounds G v hpv).2.1
  have h1 : (routeS R : ℤ) * (G.pos u).1 + ((pu : ℤ) - 1) =
      (routeS R : ℤ) * (G.pos v).1 + (2 + 3 * ((G.pos v).2 % (routeQ R : ℤ)) + (pv : ℤ)) := by
    linarith only [heq]
  have hr := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h1).2
  omega

lemma yStart_ne_yEnd {R : ℕ} (G : GridSignedHeis R) (u v : Fin G.N) {pu pv : ℕ}
    (hpu : pu < 3) (hpv : pv < 3) : yStart G u pu ≠ yEnd G v pv := by
  intro heq
  unfold yStart yEnd at heq
  have hS := routeS_bounds R
  have hb1 := (lane_offset_bounds G u hpu).2.2.2
  have hb2 := (lane_offset_bounds G v hpv).2.2.1
  have h1 : (routeS R : ℤ) * (G.pos u).2 + (3 * (routeQ R : ℤ) + 2 + 3 * ((G.pos u).1 % (routeQ R : ℤ)) + (pu : ℤ)) =
      (routeS R : ℤ) * (G.pos v).2 + (2 + 3 * ((G.pos v).1 % (routeQ R : ℤ)) + (pv : ℤ)) := by
    linarith only [heq]
  have hr := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h1).2
  omega

/-- The guaranteed-crossing-free first vertical step `(xPort e.u pu, Y_u) → (xPort e.u pu, Y_u + 1)`
    has `isCrossPt = false` on BOTH endpoints! -/
lemma bump_step_not_cross {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3)
    (k : Fin G.ham.edges.length) :
    let e := G.ham.edges[k.val]
    let pu := portOf G e.u k
    let xpu := xPort G e.u pu
    let Yu := (routeS R : ℤ) * (G.pos e.u).2
    isCrossPt G (xpu, Yu) = false ∧ isCrossPt G (xpu, Yu + 1) = false := by
  intro e pu xpu Yu
  have hS := routeS_bounds R
  have hnoH : ∀ (y : ℤ), (y = Yu ∨ y = Yu + 1) →
      ∀ (k' : Fin G.ham.edges.length), ∀ s ∈ edgeHSegs G k', inHSegInt (xpu, y) s = false := by
    intro y hy k' s hs
    rw [Bool.eq_false_iff]; intro ht
    simp only [inHSegInt, decide_eq_true_eq] at ht
    dsimp only [edgeHSegs] at hs
    set e' := G.ham.edges[k'.val]
    have hpu' : portOf G e'.u k' < 3 := portOf_lt_three G hdeg e'.u k' (Or.inl rfl)
    have hpv' : portOf G e'.v k' < 3 := portOf_lt_three G hdeg e'.v k' (Or.inr rfl)
    have hpu : pu < 3 := portOf_lt_three G hdeg e.u k (Or.inl rfl)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with ((h1 | (h2 | h3)) | h4)
    · split_ifs at h1 with hne
      · simp only [List.mem_singleton] at h1; rw [h1] at ht
        dsimp only [xPort] at ht; omega
      · cases h1
    · rw [h2] at ht
      have hb := (lane_offset_bounds G e'.u hpu').2.2.2
      rcases hy with rfl | rfl
      · have h0 : (routeS R : ℤ) * (G.pos e.u).2 + 0 =
            (routeS R : ℤ) * (G.pos e'.u).2 + (3 * (routeQ R : ℤ) + 2 + 3 * ((G.pos e'.u).1 % (routeQ R : ℤ)) + (portOf G e'.u k' : ℤ)) := by
          unfold yStart at ht; dsimp only at ht; linarith only [ht.1]
        have hr := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).2; omega
      · have h0 : (routeS R : ℤ) * (G.pos e.u).2 + 1 =
            (routeS R : ℤ) * (G.pos e'.u).2 + (3 * (routeQ R : ℤ) + 2 + 3 * ((G.pos e'.u).1 % (routeQ R : ℤ)) + (portOf G e'.u k' : ℤ)) := by
          unfold yStart at ht; dsimp only at ht; linarith only [ht.1]
        have hr := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).2; omega
    · rw [h3] at ht
      have hb := (lane_offset_bounds G e'.v hpv').2.2.1
      rcases hy with rfl | rfl
      · have h0 : (routeS R : ℤ) * (G.pos e.u).2 + 0 =
            (routeS R : ℤ) * (G.pos e'.v).2 + (2 + 3 * ((G.pos e'.v).1 % (routeQ R : ℤ)) + (portOf G e'.v k' : ℤ)) := by
          unfold yEnd at ht; dsimp only at ht; linarith only [ht.1]
        have hr := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).2; omega
      · have h0 : (routeS R : ℤ) * (G.pos e.u).2 + 1 =
            (routeS R : ℤ) * (G.pos e'.v).2 + (2 + 3 * ((G.pos e'.v).1 % (routeQ R : ℤ)) + (portOf G e'.v k' : ℤ)) := by
          unfold yEnd at ht; dsimp only at ht; linarith only [ht.1]
        have hr := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).2; omega
    · split_ifs at h4 with hne
      · simp only [List.mem_singleton] at h4; rw [h4] at ht
        dsimp only [xPort] at ht; omega
      · cases h4
  constructor <;>
  · unfold isCrossPt
    rw [Bool.and_eq_false_iff]; left
    simp only [List.any_eq_false, List.mem_finRange, true_implies]
    intro k' hs; rw [List.any_eq_true] at hs
    rcases hs with ⟨s, hs, ht⟩
    exact Bool.noConfusion ((hnoH _ (by tauto) k' s hs).symm.trans ht)

/-- No original vertex `coarseV G w` is a crossing point (`y ≡ 0 mod S`, and `H_stub` has length 1 so empty strict interior!). -/
lemma coarseV_not_cross {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3)
    (w : Fin G.N) : isCrossPt G (coarseV G w) = false := by
  have hS := routeS_bounds R
  unfold isCrossPt; rw [Bool.and_eq_false_iff]; left
  simp only [List.any_eq_false, List.mem_finRange, true_implies]
  intro k' hs; rw [List.any_eq_true] at hs
  rcases hs with ⟨s, hs, ht⟩
  rw [inHSegInt, decide_eq_true_eq] at ht
  dsimp only [coarseV] at ht
  dsimp only [edgeHSegs] at hs
  set e' := G.ham.edges[k'.val]
  have hpu' : portOf G e'.u k' < 3 := portOf_lt_three G hdeg e'.u k' (Or.inl rfl)
  have hpv' : portOf G e'.v k' < 3 := portOf_lt_three G hdeg e'.v k' (Or.inr rfl)
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with ((h1 | (h2 | h3)) | h4)
  · split_ifs at h1 with hne
    · simp only [List.mem_singleton] at h1; rw [h1] at ht; dsimp only [xPort] at ht; omega
    · cases h1
  · rw [h2] at ht
    have hb := (lane_offset_bounds G e'.u hpu').2.2.2
    have h0 : (routeS R : ℤ) * (G.pos w).2 + 0 =
        (routeS R : ℤ) * (G.pos e'.u).2 + (3 * (routeQ R : ℤ) + 2 + 3 * ((G.pos e'.u).1 % (routeQ R : ℤ)) + (portOf G e'.u k' : ℤ)) := by
      unfold yStart at ht; dsimp only at ht; linarith only [ht.1]
    have hr := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).2; omega
  · rw [h3] at ht
    have hb := (lane_offset_bounds G e'.v hpv').2.2.1
    have h0 : (routeS R : ℤ) * (G.pos w).2 + 0 =
        (routeS R : ℤ) * (G.pos e'.v).2 + (2 + 3 * ((G.pos e'.v).1 % (routeQ R : ℤ)) + (portOf G e'.v k' : ℤ)) := by
      unfold yEnd at ht; dsimp only at ht; linarith only [ht.1]
    have hr := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).2; omega
  · split_ifs at h4 with hne
    · simp only [List.mem_singleton] at h4; rw [h4] at ht; dsimp only [xPort] at ht; omega
    · cases h4

/-- **Key Theorem A (Horizontal-Segment Disjointness)**:
    If point `c` lies on closed horizontal segment `s₁ ∈ edgeHSegs G k₁` AND `s₂ ∈ edgeHSegs G k₂`,
    and `c` is NOT an original vertex `coarseV G w`, then `k₁ = k₂ ∧ s₁ = s₂`! -/
theorem hSegs_disjoint_nonvertex {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3)
    {k₁ k₂ : Fin G.ham.edges.length} {s₁ s₂ : ℤ × ℤ × ℤ}
    (hs1 : s₁ ∈ edgeHSegs G k₁) (hs2 : s₂ ∈ edgeHSegs G k₂) {c : Point}
    (hc1 : c.2 = s₁.1 ∧ s₁.2.1 ≤ c.1 ∧ c.1 ≤ s₁.2.2)
    (hc2 : c.2 = s₂.1 ∧ s₂.2.1 ≤ c.1 ∧ c.1 ≤ s₂.2.2)
    (hnotV : ∀ w : Fin G.N, c ≠ coarseV G w) :
    k₁ = k₂ ∧ s₁ = s₂ := by
  have hS := routeS_bounds R
  let e₁ := G.ham.edges[k₁.val]; let e₂ := G.ham.edges[k₂.val]
  have hpu1 := portOf_lt_three G hdeg e₁.u k₁ (Or.inl rfl)
  have hpv1 := portOf_lt_three G hdeg e₁.v k₁ (Or.inr rfl)
  have hpu2 := portOf_lt_three G hdeg e₂.u k₂ (Or.inl rfl)
  have hpv2 := portOf_lt_three G hdeg e₂.v k₂ (Or.inr rfl)
  have hrad1 := G.edges_rad e₁ (List.getElem_mem k₁.isLt)
  have hrad2 := G.edges_rad e₂ (List.getElem_mem k₂.isLt)
  have hr1x := abs_le.mp hrad1.1; have hr2x := abs_le.mp hrad2.1
  -- Classify each `s ∈ edgeHSegs` into one of 3 disjoint `y mod S` bands:
  -- Band 0 (`stub` at `(w, p)`): `y = S * y_w`, `c.1 = S * x_w + p - 1` (since `c ≠ coarseV w`!).
  -- Band 1 (`H_start` at `(e.u, pu)`): `y = yStart`, `c.1 ∈ [S * (x_u - R) - 1, S * (x_u + R) + 3Q + 1]`.
  -- Band 2 (`H_end` at `(e.v, pv)`): `y = yEnd`, `c.1 ∈ [S * x_v - 1, S * x_v + 3Q + 1]`.
  have hclassify : ∀ (k : Fin G.ham.edges.length) (s : ℤ × ℤ × ℤ), s ∈ edgeHSegs G k →
      c.2 = s.1 ∧ s.2.1 ≤ c.1 ∧ c.1 ≤ s.2.2 →
      let e := G.ham.edges[k.val]
      (∃ (w : Fin G.N), (w = e.u ∨ w = e.v) ∧ c.2 = (routeS R : ℤ) * (G.pos w).2 ∧
        c.1 = xPort G w (portOf G w k) ∧ portOf G w k ≠ 1 ∧
        s = ((routeS R : ℤ) * (G.pos w).2, min ((routeS R : ℤ) * (G.pos w).1) (xPort G w (portOf G w k)),
             max ((routeS R : ℤ) * (G.pos w).1) (xPort G w (portOf G w k)))) ∨
      (s = (yStart G e.u (portOf G e.u k),
            min (xPort G e.u (portOf G e.u k)) (xLane G e.v (portOf G e.v k)),
            max (xPort G e.u (portOf G e.u k)) (xLane G e.v (portOf G e.v k))) ∧
        c.2 = yStart G e.u (portOf G e.u k) ∧
        (routeS R : ℤ) * ((G.pos e.u).1 - (R : ℤ)) - 1 ≤ c.1 ∧
        c.1 ≤ (routeS R : ℤ) * ((G.pos e.u).1 + (R : ℤ)) + 3 * (routeQ R : ℤ) + 1) ∨
      (s = (yEnd G e.v (portOf G e.v k),
            min (xLane G e.v (portOf G e.v k)) (xPort G e.v (portOf G e.v k)),
            max (xLane G e.v (portOf G e.v k)) (xPort G e.v (portOf G e.v k))) ∧
        c.2 = yEnd G e.v (portOf G e.v k) ∧
        (routeS R : ℤ) * (G.pos e.v).1 - 1 ≤ c.1 ∧
        c.1 ≤ (routeS R : ℤ) * (G.pos e.v).1 + 3 * (routeQ R : ℤ) + 1) := by
    intro k s hs hc
    dsimp only [edgeHSegs] at hs
    set e := G.ham.edges[k.val]
    have hpu := portOf_lt_three G hdeg e.u k (Or.inl rfl)
    have hpv := portOf_lt_three G hdeg e.v k (Or.inr rfl)
    have hrad := abs_le.mp (G.edges_rad e (List.getElem_mem k.isLt)).1
    have hbv := (lane_offset_bounds G e.v hpv).2.1
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with ((h1 | (h2 | h3)) | h4)
    · split_ifs at h1 with hne
      · simp only [List.mem_singleton] at h1; rw [h1] at hc ⊢
        have hpne1 : portOf G e.u k ≠ 1 := by unfold xPort at hne; omega
        have hcx : c.1 = xPort G e.u (portOf G e.u k) := by
          have hnv : c.1 ≠ (routeS R : ℤ) * (G.pos e.u).1 := fun hx => hnotV e.u (Prod.ext hx hc.1)
          unfold xPort at hne hc ⊢; dsimp only at hc; omega
        exact Or.inl ⟨e.u, Or.inl rfl, hc.1, hcx, hpne1, rfl⟩
      · cases h1
    · rw [h2] at hc ⊢; right; left
      refine ⟨rfl, hc.1, ?_, ?_⟩ <;>
      · unfold xPort xLane at hc; dsimp only at hc
        have h1 : (routeS R : ℤ) * ((G.pos e.u).1 - (R : ℤ)) ≤ (routeS R : ℤ) * (G.pos e.v).1 := by
          nlinarith only [hrad.2, hS.2.2.2]
        have h2 : (routeS R : ℤ) * (G.pos e.v).1 ≤ (routeS R : ℤ) * ((G.pos e.u).1 + (R : ℤ)) := by
          nlinarith only [hrad.1, hS.2.2.2]
        have h3 : (routeS R : ℤ) * ((G.pos e.u).1 - (R : ℤ)) ≤ (routeS R : ℤ) * (G.pos e.u).1 := by
          nlinarith only [hS.2.2.2]
        have h4 : (routeS R : ℤ) * (G.pos e.u).1 ≤ (routeS R : ℤ) * ((G.pos e.u).1 + (R : ℤ)) := by
          nlinarith only [hS.2.2.2]
        omega
    · rw [h3] at hc ⊢; right; right
      refine ⟨rfl, hc.1, ?_, ?_⟩ <;>
      · unfold xPort xLane at hc; dsimp only at hc; omega
    · split_ifs at h4 with hne
      · simp only [List.mem_singleton] at h4; rw [h4] at hc ⊢
        have hpne1 : portOf G e.v k ≠ 1 := by unfold xPort at hne; omega
        have hcx : c.1 = xPort G e.v (portOf G e.v k) := by
          have hnv : c.1 ≠ (routeS R : ℤ) * (G.pos e.v).1 := fun hx => hnotV e.v (Prod.ext hx hc.1)
          unfold xPort at hne hc ⊢; dsimp only at hc; omega
        refine Or.inl ⟨e.v, Or.inr rfl, hc.1, hcx, hpne1, ?_⟩
        rw [min_comm, max_comm]
      · cases h4
  -- Helper: two `yStart` equal with overlapping `x`-ranges forces identical `(u, pu)`, hence `k₁ = k₂`!
  rcases hclassify k₁ s₁ hs1 hc1 with ⟨w₁, hw1, hy1, hx1, hp1, hs1_eq⟩ | ⟨hs1_eq, hy1, hx1a, hx1b⟩ | ⟨hs1_eq, hy1, hx1a, hx1b⟩ <;>
  rcases hclassify k₂ s₂ hs2 hc2 with ⟨w₂, hw2, hy2, hx2, hp2, hs2_eq⟩ | ⟨hs2_eq, hy2, hx2a, hx2b⟩ | ⟨hs2_eq, hy2, hx2a, hx2b⟩
  · -- Both stubs: `(w₁, p₁) = (w₂, p₂)` by mod-`S`, hence `k₁ = k₂` by `portOf_inj`!
    have hpw1 := portOf_lt_three G hdeg w₁ k₁ (by rcases hw1 with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl)
    have hpw2 := portOf_lt_three G hdeg w₂ k₂ (by rcases hw2 with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl)
    have hy_eq : (G.pos w₁).2 = (G.pos w₂).2 := by
      have : (routeS R : ℤ) * (G.pos w₁).2 = (routeS R : ℤ) * (G.pos w₂).2 := hy1.symm.trans hy2
      exact mul_left_cancel₀ hS.2.2.2.ne' this
    have hx_eq : (routeS R : ℤ) * (G.pos w₁).1 + ((portOf G w₁ k₁ : ℤ) - 1) =
        (routeS R : ℤ) * (G.pos w₂).1 + ((portOf G w₂ k₂ : ℤ) - 1) := by
      unfold xPort at hx1 hx2; linarith only [hx1, hx2]
    obtain ⟨hpx, hpp⟩ := modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hx_eq
    have hw_eq : w₁ = w₂ := G.pos_inj (Prod.ext hpx hy_eq)
    subst hw_eq
    have hk_eq : k₁ = k₂ := portOf_inj G w₁ (by rcases hw1 with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl)
      (by rcases hw2 with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl) (by omega)
    subst hk_eq
    exact ⟨rfl, hs1_eq.trans hs2_eq.symm⟩
  · -- Stub vs H_start: disjoint `y mod S` (`0` vs `[3Q + 2, 6Q + 1]`)!
    exfalso; have hb := (lane_offset_bounds G e₂.u hpu2).2.2.2
    have h0 : (routeS R : ℤ) * (G.pos w₁).2 + 0 =
        (routeS R : ℤ) * (G.pos e₂.u).2 + (3 * (routeQ R : ℤ) + 2 + 3 * ((G.pos e₂.u).1 % (routeQ R : ℤ)) + (portOf G e₂.u k₂ : ℤ)) := by
      unfold yStart at hy2; linarith only [hy1, hy2]
    have hr := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).2; omega
  · -- Stub vs H_end: disjoint `y mod S` (`0` vs `[2, 3Q + 1]`)!
    exfalso; have hb := (lane_offset_bounds G e₂.v hpv2).2.2.1
    have h0 : (routeS R : ℤ) * (G.pos w₁).2 + 0 =
        (routeS R : ℤ) * (G.pos e₂.v).2 + (2 + 3 * ((G.pos e₂.v).1 % (routeQ R : ℤ)) + (portOf G e₂.v k₂ : ℤ)) := by
      unfold yEnd at hy2; linarith only [hy1, hy2]
    have hr := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).2; omega
  · -- H_start vs Stub
    exfalso; have hb := (lane_offset_bounds G e₁.u hpu1).2.2.2
    have h0 : (routeS R : ℤ) * (G.pos w₂).2 + 0 =
        (routeS R : ℤ) * (G.pos e₁.u).2 + (3 * (routeQ R : ℤ) + 2 + 3 * ((G.pos e₁.u).1 % (routeQ R : ℤ)) + (portOf G e₁.u k₁ : ℤ)) := by
      unfold yStart at hy1; linarith only [hy1, hy2]
    have hr := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).2; omega
  · -- Both H_start: same `yStart` → `y_u1 = y_u2`, `p_u1 = p_u2`, `x_u1 ≡ x_u2 (mod Q)`.
    -- Overlapping `x`-ranges forces `|x_u1 - x_u2| < 2*R + 2 = Q`, hence `x_u1 = x_u2`, `u₁ = u₂`, `k₁ = k₂`!
    have hb1 := (lane_offset_bounds G e₁.u hpu1).2.2.2
    have hb2 := (lane_offset_bounds G e₂.u hpu2).2.2.2
    have h0 : (routeS R : ℤ) * (G.pos e₁.u).2 + (3 * (routeQ R : ℤ) + 2 + 3 * ((G.pos e₁.u).1 % (routeQ R : ℤ)) + (portOf G e₁.u k₁ : ℤ)) =
        (routeS R : ℤ) * (G.pos e₂.u).2 + (3 * (routeQ R : ℤ) + 2 + 3 * ((G.pos e₂.u).1 % (routeQ R : ℤ)) + (portOf G e₂.u k₂ : ℤ)) := by
      unfold yStart at hy1 hy2; linarith only [hy1, hy2]
    obtain ⟨hy_eq, hr_eq⟩ := modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0
    have hp_eq : portOf G e₁.u k₁ = portOf G e₂.u k₂ := by omega
    have hmod_eq : (G.pos e₁.u).1 % (routeQ R : ℤ) = (G.pos e₂.u).1 % (routeQ R : ℤ) := by omega
    have hx_close : |(G.pos e₁.u).1 - (G.pos e₂.u).1| < (routeQ R : ℤ) := by
      -- From `hx1a, hx1b, hx2a, hx2b`: `S * (x1 - x2 - 2R) ≤ 3Q + 2 < S` and symmetrically!
      have hdiff1 : (routeS R : ℤ) * ((G.pos e₁.u).1 - (G.pos e₂.u).1 - 2 * (R : ℤ)) ≤ 3 * (routeQ R : ℤ) + 2 := by
        nlinarith only [hx1a, hx2b]
      have hdiff2 : (routeS R : ℤ) * ((G.pos e₂.u).1 - (G.pos e₁.u).1 - 2 * (R : ℤ)) ≤ 3 * (routeQ R : ℤ) + 2 := by
        nlinarith only [hx2a, hx1b]
      have hlt1 : (G.pos e₁.u).1 - (G.pos e₂.u).1 - 2 * (R : ℤ) < 1 := by
        by_contra hge; push Not at hge; nlinarith only [hdiff1, hge, hS.2.1, hS.2.2.1]
      have hlt2 : (G.pos e₂.u).1 - (G.pos e₁.u).1 - 2 * (R : ℤ) < 1 := by
        by_contra hge; push Not at hge; nlinarith only [hdiff2, hge, hS.2.1, hS.2.2.1]
      rw [abs_lt]; unfold routeQ; omega
    have hx_eq : (G.pos e₁.u).1 = (G.pos e₂.u).1 :=
      emod_eq_and_abs_sub_lt hS.2.2.1 hmod_eq hx_close
    have hu_eq : e₁.u = e₂.u := G.pos_inj (Prod.ext hx_eq hy_eq)
    have hk_eq : k₁ = k₂ := portOf_inj G e₁.u (Or.inl rfl) (Or.inl hu_eq.symm) (by rwa [← hu_eq] at hp_eq)
    subst hk_eq; exact ⟨rfl, hs1_eq.trans hs2_eq.symm⟩
  · -- H_start vs H_end: disjoint `y mod S`!
    exact absurd (hy1.symm.trans hy2) (yStart_ne_yEnd G e₁.u e₂.v hpu1 hpv2)
  · -- H_end vs Stub
    exfalso; have hb := (lane_offset_bounds G e₁.v hpv1).2.2.1
    have h0 : (routeS R : ℤ) * (G.pos w₂).2 + 0 =
        (routeS R : ℤ) * (G.pos e₁.v).2 + (2 + 3 * ((G.pos e₁.v).1 % (routeQ R : ℤ)) + (portOf G e₁.v k₁ : ℤ)) := by
      unfold yEnd at hy1; linarith only [hy1, hy2]
    have hr := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).2; omega
  · -- H_end vs H_start
    exact absurd (hy2.symm.trans hy1) (yStart_ne_yEnd G e₂.u e₁.v hpu2 hpv1)
  · -- Both H_end: same `yEnd` + overlapping `[S * x_v - 1, S * x_v + 3Q + 1]` → `v₁ = v₂`, `p_v1 = p_v2`, `k₁ = k₂`!
    have hb1 := (lane_offset_bounds G e₁.v hpv1).2.2.1
    have hb2 := (lane_offset_bounds G e₂.v hpv2).2.2.1
    have h0 : (routeS R : ℤ) * (G.pos e₁.v).2 + (2 + 3 * ((G.pos e₁.v).1 % (routeQ R : ℤ)) + (portOf G e₁.v k₁ : ℤ)) =
        (routeS R : ℤ) * (G.pos e₂.v).2 + (2 + 3 * ((G.pos e₂.v).1 % (routeQ R : ℤ)) + (portOf G e₂.v k₂ : ℤ)) := by
      unfold yEnd at hy1 hy2; linarith only [hy1, hy2]
    obtain ⟨hy_eq, hr_eq⟩ := modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0
    have hp_eq : portOf G e₁.v k₁ = portOf G e₂.v k₂ := by omega
    have hx_eq : (G.pos e₁.v).1 = (G.pos e₂.v).1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · nlinarith only [hx1b, hx2a, hlt, hS.2.1, hS.2.2.1]
      · nlinarith only [hx2b, hx1a, hgt, hS.2.1, hS.2.2.1]
    have hv_eq : e₁.v = e₂.v := G.pos_inj (Prod.ext hx_eq hy_eq)
    have hk_eq : k₁ = k₂ := portOf_inj G e₁.v (Or.inr rfl) (Or.inr hv_eq.symm) (by rwa [← hv_eq] at hp_eq)
    subst hk_eq; exact ⟨rfl, hs1_eq.trans hs2_eq.symm⟩

/-- **Key Theorem B (Vertical-Segment Disjointness)**:
    If point `c` lies on closed vertical segment `s₁ ∈ edgeVSegs G k₁` AND `s₂ ∈ edgeVSegs G k₂`,
    then `k₁ = k₂ ∧ s₁ = s₂`! (Not even original vertices are shared between vertical segments!) -/
theorem vSegs_disjoint {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3)
    {k₁ k₂ : Fin G.ham.edges.length} {s₁ s₂ : ℤ × ℤ × ℤ}
    (hs1 : s₁ ∈ edgeVSegs G k₁) (hs2 : s₂ ∈ edgeVSegs G k₂) {c : Point}
    (hc1 : c.1 = s₁.1 ∧ s₁.2.1 ≤ c.2 ∧ c.2 ≤ s₁.2.2)
    (hc2 : c.1 = s₂.1 ∧ s₂.2.1 ≤ c.2 ∧ c.2 ≤ s₂.2.2) :
    k₁ = k₂ ∧ s₁ = s₂ := by
  have hS := routeS_bounds R
  let e₁ := G.ham.edges[k₁.val]; let e₂ := G.ham.edges[k₂.val]
  have hpu1 := portOf_lt_three G hdeg e₁.u k₁ (Or.inl rfl)
  have hpv1 := portOf_lt_three G hdeg e₁.v k₁ (Or.inr rfl)
  have hpu2 := portOf_lt_three G hdeg e₂.u k₂ (Or.inl rfl)
  have hpv2 := portOf_lt_three G hdeg e₂.v k₂ (Or.inr rfl)
  have hclassify : ∀ (k : Fin G.ham.edges.length) (s : ℤ × ℤ × ℤ), s ∈ edgeVSegs G k →
      c.1 = s.1 ∧ s.2.1 ≤ c.2 ∧ c.2 ≤ s.2.2 →
      let e := G.ham.edges[k.val]
      (∃ (w : Fin G.N), (w = e.u ∨ w = e.v) ∧ c.1 = xPort G w (portOf G w k) ∧
        (routeS R : ℤ) * (G.pos w).2 ≤ c.2 ∧ c.2 ≤ (routeS R : ℤ) * (G.pos w).2 + 6 * (routeQ R : ℤ) + 1 ∧
        ((w = e.u ∧ s = (xPort G e.u (portOf G e.u k), (routeS R : ℤ) * (G.pos e.u).2, yStart G e.u (portOf G e.u k))) ∨
         (w = e.v ∧ s = (xPort G e.v (portOf G e.v k), (routeS R : ℤ) * (G.pos e.v).2, yEnd G e.v (portOf G e.v k))))) ∨
      (s = (xLane G e.v (portOf G e.v k),
            min (yStart G e.u (portOf G e.u k)) (yEnd G e.v (portOf G e.v k)),
            max (yStart G e.u (portOf G e.u k)) (yEnd G e.v (portOf G e.v k))) ∧
        c.1 = xLane G e.v (portOf G e.v k) ∧
        (routeS R : ℤ) * ((G.pos e.v).2 - (R : ℤ)) ≤ c.2 ∧
        c.2 ≤ (routeS R : ℤ) * ((G.pos e.v).2 + (R : ℤ)) + 6 * (routeQ R : ℤ) + 1) := by
    intro k s hs hc
    dsimp only [edgeVSegs] at hs
    set e := G.ham.edges[k.val]
    have hpu := portOf_lt_three G hdeg e.u k (Or.inl rfl)
    have hpv := portOf_lt_three G hdeg e.v k (Or.inr rfl)
    have hrad := abs_le.mp (G.edges_rad e (List.getElem_mem k.isLt)).2
    have hbu := (lane_offset_bounds G e.u hpu).2.2.2
    have hbv := (lane_offset_bounds G e.v hpv).2.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h1 | h2 | h3
    · rw [h1] at hc ⊢
      refine Or.inl ⟨e.u, Or.inl rfl, hc.1, hc.2.1, ?_, Or.inl ⟨rfl, rfl⟩⟩
      unfold yStart at hc; dsimp only at hc; omega
    · rw [h2] at hc ⊢
      refine Or.inr ⟨rfl, hc.1, ?_, ?_⟩ <;>
      · unfold yStart yEnd at hc; dsimp only at hc
        have h1 : (routeS R : ℤ) * ((G.pos e.v).2 - (R : ℤ)) ≤ (routeS R : ℤ) * (G.pos e.u).2 := by
          nlinarith only [hrad.1, hS.2.2.2]
        have h2 : (routeS R : ℤ) * (G.pos e.u).2 ≤ (routeS R : ℤ) * ((G.pos e.v).2 + (R : ℤ)) := by
          nlinarith only [hrad.2, hS.2.2.2]
        have h3 : (routeS R : ℤ) * ((G.pos e.v).2 - (R : ℤ)) ≤ (routeS R : ℤ) * (G.pos e.v).2 := by
          nlinarith only [hS.2.2.2]
        have h4 : (routeS R : ℤ) * (G.pos e.v).2 ≤ (routeS R : ℤ) * ((G.pos e.v).2 + (R : ℤ)) := by
          nlinarith only [hS.2.2.2]
        omega
    · rw [h3] at hc ⊢
      refine Or.inl ⟨e.v, Or.inr rfl, hc.1, hc.2.1, ?_, Or.inr ⟨rfl, rfl⟩⟩
      unfold yEnd at hc; dsimp only at hc; omega
  rcases hclassify k₁ s₁ hs1 hc1 with ⟨w₁, hw1, hx1, hy1a, hy1b, hsd1⟩ | ⟨hs1_eq, hx1, hy1a, hy1b⟩ <;>
  rcases hclassify k₂ s₂ hs2 hc2 with ⟨w₂, hw2, hx2, hy2a, hy2b, hsd2⟩ | ⟨hs2_eq, hx2, hy2a, hy2b⟩
  · -- Both `V_port`: mod-`S` on `x` gives `x_w1 = x_w2 ∧ p1 = p2`; overlapping `[S * y_w, S * y_w + 6Q + 1]` gives `y_w1 = y_w2`!
    have hpw1 := portOf_lt_three G hdeg w₁ k₁ (by rcases hw1 with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl)
    have hpw2 := portOf_lt_three G hdeg w₂ k₂ (by rcases hw2 with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl)
    have hx_eq : (routeS R : ℤ) * (G.pos w₁).1 + ((portOf G w₁ k₁ : ℤ) - 1) =
        (routeS R : ℤ) * (G.pos w₂).1 + ((portOf G w₂ k₂ : ℤ) - 1) := by
      unfold xPort at hx1 hx2; linarith only [hx1, hx2]
    obtain ⟨hpx, hpp⟩ := modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hx_eq
    have hy_eq : (G.pos w₁).2 = (G.pos w₂).2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · nlinarith only [hy1b, hy2a, hlt, hS.2.1, hS.2.2.1]
      · nlinarith only [hy2b, hy1a, hgt, hS.2.1, hS.2.2.1]
    have hw_eq : w₁ = w₂ := G.pos_inj (Prod.ext hpx hy_eq)
    subst hw_eq
    have hk_eq : k₁ = k₂ := portOf_inj G w₁ (by rcases hw1 with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl)
      (by rcases hw2 with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl) (by omega)
    subst hk_eq
    rcases hsd1 with ⟨h1, hs1_eq⟩ | ⟨h1, hs1_eq⟩ <;> rcases hsd2 with ⟨h2, hs2_eq⟩ | ⟨h2, hs2_eq⟩
    · exact ⟨rfl, hs1_eq.trans hs2_eq.symm⟩
    · exact absurd (h1.symm.trans h2) e₁.hne
    · exact absurd (h2.symm.trans h1) e₁.hne
    · exact ⟨rfl, hs1_eq.trans hs2_eq.symm⟩
  · -- `V_port` vs `V_lane`: disjoint `x mod S`!
    have hpw1 := portOf_lt_three G hdeg w₁ k₁ (by rcases hw1 with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl)
    exact absurd (hx1.symm.trans hx2) (xPort_ne_xLane G w₁ e₂.v hpw1 hpv2)
  · -- `V_lane` vs `V_port`
    have hpw2 := portOf_lt_three G hdeg w₂ k₂ (by rcases hw2 with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl)
    exact absurd (hx2.symm.trans hx1) (xPort_ne_xLane G w₂ e₁.v hpw2 hpv1)
  · -- Both `V_lane`: mod-`S` gives `x_v1 = x_v2`, `pv1 = pv2`, `y_v1 ≡ y_v2 (mod Q)`; overlapping `y` forces `y_v1 = y_v2`!
    have hb1 := (lane_offset_bounds G e₁.v hpv1).2.1
    have hb2 := (lane_offset_bounds G e₂.v hpv2).2.1
    have h0 : (routeS R : ℤ) * (G.pos e₁.v).1 + (2 + 3 * ((G.pos e₁.v).2 % (routeQ R : ℤ)) + (portOf G e₁.v k₁ : ℤ)) =
        (routeS R : ℤ) * (G.pos e₂.v).1 + (2 + 3 * ((G.pos e₂.v).2 % (routeQ R : ℤ)) + (portOf G e₂.v k₂ : ℤ)) := by
      unfold xLane at hx1 hx2; linarith only [hx1, hx2]
    obtain ⟨hx_eq, hr_eq⟩ := modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0
    have hp_eq : portOf G e₁.v k₁ = portOf G e₂.v k₂ := by omega
    have hmod_eq : (G.pos e₁.v).2 % (routeQ R : ℤ) = (G.pos e₂.v).2 % (routeQ R : ℤ) := by omega
    have hy_close : |(G.pos e₁.v).2 - (G.pos e₂.v).2| < (routeQ R : ℤ) := by
      have hdiff1 : (routeS R : ℤ) * ((G.pos e₁.v).2 - (G.pos e₂.v).2 - 2 * (R : ℤ)) ≤ 6 * (routeQ R : ℤ) + 1 := by
        nlinarith only [hy1a, hy2b]
      have hdiff2 : (routeS R : ℤ) * ((G.pos e₂.v).2 - (G.pos e₁.v).2 - 2 * (R : ℤ)) ≤ 6 * (routeQ R : ℤ) + 1 := by
        nlinarith only [hy2a, hy1b]
      have hlt1 : (G.pos e₁.v).2 - (G.pos e₂.v).2 - 2 * (R : ℤ) < 1 := by
        by_contra hge; push Not at hge; nlinarith only [hdiff1, hge, hS.2.1, hS.2.2.1]
      have hlt2 : (G.pos e₂.v).2 - (G.pos e₁.v).2 - 2 * (R : ℤ) < 1 := by
        by_contra hge; push Not at hge; nlinarith only [hdiff2, hge, hS.2.1, hS.2.2.1]
      rw [abs_lt]; unfold routeQ; omega
    have hy_eq : (G.pos e₁.v).2 = (G.pos e₂.v).2 :=
      emod_eq_and_abs_sub_lt hS.2.2.1 hmod_eq hy_close
    have hv_eq : e₁.v = e₂.v := G.pos_inj (Prod.ext hx_eq hy_eq)
    have hk_eq : k₁ = k₂ := portOf_inj G e₁.v (Or.inr rfl) (Or.inr hv_eq.symm) (by rwa [← hv_eq] at hp_eq)
    subst hk_eq; exact ⟨rfl, hs1_eq.trans hs2_eq.symm⟩

/-- **Key Theorem C (No Foreign Vertex Hits)**:
    No edge `k`'s coarse polyline EVER passes through `coarseV G w` for any `w ∉ {e.u, e.v}`! -/
theorem coarsePath_no_foreign_vertex {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3)
    (k : Fin G.ham.edges.length) (w : Fin G.N)
    (hw : coarseV G w ∈ edgeCoarsePath G k) :
    w = G.ham.edges[k.val].u ∨ w = G.ham.edges[k.val].v := by
  have hS := routeS_bounds R
  let e := G.ham.edges[k.val]
  have hpu := portOf_lt_three G hdeg e.u k (Or.inl rfl)
  have hpv := portOf_lt_three G hdeg e.v k (Or.inr rfl)
  dsimp only [edgeCoarsePath, edgeCoarseTail] at hw
  simp only [List.mem_cons, List.mem_append, hSegPts_mem, vSegPts_mem, coarseV] at hw
  rcases hw with h0 | ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
  · left; exact G.pos_inj (Prod.ext (mul_left_cancel₀ hS.2.2.2.ne' (congrArg Prod.fst h0))
                                    (mul_left_cancel₀ hS.2.2.2.ne' (congrArg Prod.snd h0)))
  · left
    have hy : (G.pos w).2 = (G.pos e.u).2 := mul_left_cancel₀ hS.2.2.2.ne' h1.1
    have hx : (G.pos w).1 = (G.pos e.u).1 := by
      unfold xPort at h1; by_contra hne
      rcases lt_or_gt_of_ne hne with h | h <;> rcases h1.2 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> nlinarith only [h, hS.2.1, hS.2.2.1, hpu, h1a, h1b]
    exact G.pos_inj (Prod.ext hx hy)
  · exfalso
    have h0 : (routeS R : ℤ) * (G.pos w).1 + 0 = (routeS R : ℤ) * (G.pos e.u).1 + ((portOf G e.u k : ℤ) - 1) := by
      unfold xPort at h2; linarith only [h2.1]
    obtain ⟨hx, hr⟩ := modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0
    have hbu := (lane_offset_bounds G e.u hpu).2.2.2
    dsimp only [e] at hbu ⊢
    unfold yStart at h2; rcases h2.2 with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · have hy : (G.pos w).2 = (G.pos G.ham.edges[k.val].u).2 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith only [hlo, hhi, h, hS.2.1, hS.2.2.1, hbu]
      rw [hy] at hlo; omega
    · omega
  · exfalso
    have hb := (lane_offset_bounds G e.u hpu).2.2.2
    have h0 : (routeS R : ℤ) * (G.pos w).2 + 0 =
        (routeS R : ℤ) * (G.pos e.u).2 + (3 * (routeQ R : ℤ) + 2 + 3 * ((G.pos e.u).1 % (routeQ R : ℤ)) + (portOf G e.u k : ℤ)) := by
      unfold yStart at h3; linarith only [h3.1]
    have hr := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).2; omega
  · exfalso
    have hb := (lane_offset_bounds G e.v hpv).2.1
    have h0 : (routeS R : ℤ) * (G.pos w).1 + 0 =
        (routeS R : ℤ) * (G.pos e.v).1 + (2 + 3 * ((G.pos e.v).2 % (routeQ R : ℤ)) + (portOf G e.v k : ℤ)) := by
      unfold xLane at h4; linarith only [h4.1]
    have hr := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).2; omega
  · exfalso
    have hb := (lane_offset_bounds G e.v hpv).2.2.1
    have h0 : (routeS R : ℤ) * (G.pos w).2 + 0 =
        (routeS R : ℤ) * (G.pos e.v).2 + (2 + 3 * ((G.pos e.v).1 % (routeQ R : ℤ)) + (portOf G e.v k : ℤ)) := by
      unfold yEnd at h5; linarith only [h5.1]
    have hr := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).2; omega
  · right
    have h0 : (routeS R : ℤ) * (G.pos w).1 + 0 = (routeS R : ℤ) * (G.pos e.v).1 + ((portOf G e.v k : ℤ) - 1) := by
      unfold xPort at h6; linarith only [h6.1]
    obtain ⟨hx, hr⟩ := modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0
    have hbv := (lane_offset_bounds G e.v hpv).2.2.1
    dsimp only [e] at hbv ⊢
    unfold yEnd at h6; rcases h6.2 with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · omega
    · have hy : (G.pos w).2 = (G.pos G.ham.edges[k.val].v).2 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith only [hlo, hhi, h, hS.2.1, hS.2.2.1, hbv]
      exact G.pos_inj (Prod.ext hx hy)
  · right
    have hy : (G.pos w).2 = (G.pos e.v).2 := mul_left_cancel₀ hS.2.2.2.ne' h7.1
    have hx : (G.pos w).1 = (G.pos e.v).1 := by
      unfold xPort at h7; by_contra hne
      rcases lt_or_gt_of_ne hne with h | h <;> rcases h7.2 with ⟨h7a, h7b⟩ | ⟨h7a, h7b⟩ <;> nlinarith only [h, hS.2.1, hS.2.2.1, hpv, h7a, h7b]
    exact G.pos_inj (Prod.ext hx hy)

/-- **Key Theorem D (Self-Avoidance of Each Coarse Polyline)**:
    For every edge `k`, `edgeCoarsePath G k` is `Nodup` (zero self-intersections!), ends at `coarseV G e.v`,
    and has length `≤ routeCoarseMax R`! -/
theorem edgeCoarsePath_props {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3)
    (k : Fin G.ham.edges.length) :
    let e := G.ham.edges[k.val]
    (edgeCoarsePath G k).Nodup ∧
    (edgeCoarsePath G k).getLast (List.cons_ne_nil _ _) = coarseV G e.v ∧
    (edgeCoarsePath G k).length ≤ routeCoarseMax R ∧
    isDirStep (xPort G e.u (portOf G e.u k), (routeS R : ℤ) * (G.pos e.u).2)
              (xPort G e.u (portOf G e.u k), (routeS R : ℤ) * (G.pos e.u).2 + 1)
              (edgeCoarsePath G k) := by
  intro e
  have hS := routeS_bounds R
  let pu := portOf G e.u k; let pv := portOf G e.v k
  have hpu : pu < 3 := portOf_lt_three G hdeg e.u k (Or.inl rfl)
  have hpv : pv < 3 := portOf_lt_three G hdeg e.v k (Or.inr rfl)
  have hbu := (lane_offset_bounds G e.u hpu).2.2.2
  have hbv_x := (lane_offset_bounds G e.v hpv).2.1
  have hbv_y := (lane_offset_bounds G e.v hpv).2.2.1
  have hrad := G.edges_rad e (List.getElem_mem k.isLt)
  have hradx := abs_le.mp hrad.1; have hrady := abs_le.mp hrad.2
  let Xu := (routeS R : ℤ) * (G.pos e.u).1; let Yu := (routeS R : ℤ) * (G.pos e.u).2
  let Xv := (routeS R : ℤ) * (G.pos e.v).1; let Yv := (routeS R : ℤ) * (G.pos e.v).2
  let xpu := xPort G e.u pu; let xpv := xPort G e.v pv
  let ysu := yStart G e.u pu; let yev := yEnd G e.v pv; let xlv := xLane G e.v pv
  have hYu_lt_ysu : Yu < ysu := by dsimp only [Yu, ysu, yStart]; omega
  have hYv_lt_yev : Yv < yev := by dsimp only [Yv, yev, yEnd]; omega
  have hxpu_ne_xlv : xpu ≠ xlv := xPort_ne_xLane G e.u e.v hpu hpv
  have hysu_ne_yev : ysu ≠ yev := yStart_ne_yEnd G e.u e.v hpu hpv
  have hxpv_lt_xlv : xpv < xlv := by dsimp only [xpv, xlv, xPort, xLane]; omega
  -- 1. `Nodup` of the 7 segments + start vertex `coarseV G e.u`!
  -- Each of the 7 segments `s1..s7` is `Nodup`, and any two segments `s_i, s_j` (`i < j`) are disjoint by mod-`S`!
  have hnd : (edgeCoarsePath G k).Nodup := by
    let s1 := hSegPts Yu Xu xpu
    let s2 := vSegPts xpu Yu ysu
    let s3 := hSegPts ysu xpu xlv
    let s4 := vSegPts xlv ysu yev
    let s5 := hSegPts yev xlv xpv
    let s6 := vSegPts xpv yev Yv
    let s7 := hSegPts Yv xpv Xv
    have hdisj_of_ne : ∀ (l₁ l₂ : List Point), (∀ p ∈ l₁, p ∉ l₂) → (l₁.Nodup ∧ l₂.Nodup) → (l₁ ++ l₂).Nodup :=
      fun l₁ l₂ hd h => List.nodup_append.mpr ⟨h.1, h.2, fun a ha b hb heq => hd a ha (heq ▸ hb)⟩
    have hmem_s1 : ∀ p ∈ s1, p.2 = Yu ∧ p.1 = xpu ∧ p.1 ≠ Xu := by
      intro p hp; rw [hSegPts_mem] at hp; dsimp only [Xu, xpu, xPort] at hp ⊢; omega
    have hmem_s2 : ∀ p ∈ s2, p.1 = xpu ∧ Yu < p.2 ∧ p.2 ≤ ysu := by
      intro p hp; rw [vSegPts_mem] at hp; omega
    have hmem_s3 : ∀ p ∈ s3, p.2 = ysu ∧ p.1 ≠ xpu := by
      intro p hp; rw [hSegPts_mem] at hp; omega
    have hmem_s4 : ∀ p ∈ s4, p.1 = xlv ∧ p.2 ≠ ysu := by
      intro p hp; rw [vSegPts_mem] at hp; omega
    have hmem_s5 : ∀ p ∈ s5, p.2 = yev ∧ xpv ≤ p.1 ∧ p.1 < xlv := by
      intro p hp; rw [hSegPts_mem] at hp; omega
    have hmem_s6 : ∀ p ∈ s6, p.1 = xpv ∧ Yv ≤ p.2 ∧ p.2 < yev := by
      intro p hp; rw [vSegPts_mem] at hp; omega
    have hmem_s7 : ∀ p ∈ s7, p.2 = Yv ∧ p.1 = Xv ∧ p.1 ≠ xpv := by
      intro p hp; rw [hSegPts_mem] at hp; dsimp only [Xv, xpv, xPort] at hp ⊢; omega
    -- Mod-`S` band helper for `y` and `x`:
    have hy_ne_Yu_ysu : Yu ≠ ysu := hYu_lt_ysu.ne
    have hy_ne_Yu_yev : Yu ≠ yev := by
      intro h; have h0 : (routeS R : ℤ) * (G.pos e.u).2 + 0 = (routeS R : ℤ) * (G.pos e.v).2 +
        (2 + 3 * ((G.pos e.v).1 % (routeQ R : ℤ)) + (pv : ℤ)) := by dsimp only [Yu, yev, yEnd] at h; linarith only [h]
      have := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).2; omega
    have hy_ne_Yv_ysu : Yv ≠ ysu := by
      intro h; have h0 : (routeS R : ℤ) * (G.pos e.v).2 + 0 = (routeS R : ℤ) * (G.pos e.u).2 +
        (3 * (routeQ R : ℤ) + 2 + 3 * ((G.pos e.u).1 % (routeQ R : ℤ)) + (pu : ℤ)) := by dsimp only [Yv, ysu, yStart] at h; linarith only [h]
      have := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).2; omega
    have hy_ne_Yv_yev : Yv ≠ yev := hYv_lt_yev.ne
    -- Crucial: `s2` (`x = xpu`, `y ∈ (Yu, ysu]`) and `s5` (`y = yev`, `x ∈ [xpv, xlv)`) NEVER intersect!
    -- Because `s2` has `x = S*x_u + pu - 1` and `s5` has `x ∈ [S*x_v - 1, S*x_v + 3Q + 1]`, forcing `x_u = x_v`;
    -- and `yev ∈ (Yu, ysu]` forces `y_u = y_v`, contradicting `e.hne`!
    have hs2_s5 : ∀ p ∈ s2, p ∉ s5 := by
      intro p hp2 hp5
      obtain ⟨hx2, hy2a, hy2b⟩ := hmem_s2 p hp2
      obtain ⟨hy5, hx5a, hx5b⟩ := hmem_s5 p hp5
      have hx_eq : (G.pos e.u).1 = (G.pos e.v).1 := by
        dsimp only [xpu, xpv, xlv, xPort, xLane] at hx2 hx5a hx5b
        by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith only [hx2, hx5a, hx5b, h, hS.2.1, hS.2.2.1, hpu, hpv, hbv_x]
      have hy_eq : (G.pos e.u).2 = (G.pos e.v).2 := by
        dsimp only [Yu, ysu, yev, yStart, yEnd] at hy2a hy2b hy5
        by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith only [hy2a, hy2b, hy5, h, hS.2.1, hS.2.2.1, hbu, hbv_y]
      exact e.hne (G.pos_inj (Prod.ext hx_eq hy_eq))
    -- Similarly `s2` and `s6` (`x = xpv, y ∈ [Yv, yev)`) NEVER intersect (`x_u = x_v` and `y_u = y_v`)!
    have hs2_s6 : ∀ p ∈ s2, p ∉ s6 := by
      intro p hp2 hp6
      obtain ⟨hx2, hy2a, hy2b⟩ := hmem_s2 p hp2
      obtain ⟨hx6, hy6a, hy6b⟩ := hmem_s6 p hp6
      have h0 : (routeS R : ℤ) * (G.pos e.u).1 + ((pu : ℤ) - 1) = (routeS R : ℤ) * (G.pos e.v).1 + ((pv : ℤ) - 1) := by
        dsimp only [xpu, xpv, xPort] at hx2 hx6; linarith only [hx2, hx6]
      have hx_eq := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).1
      have hy_eq : (G.pos e.u).2 = (G.pos e.v).2 := by
        dsimp only [Yu, Yv, ysu, yev, yStart, yEnd] at hy2a hy2b hy6a hy6b
        by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith only [hy2a, hy2b, hy6a, hy6b, h, hS.2.1, hS.2.2.1, hbu, hbv_y]
      exact e.hne (G.pos_inj (Prod.ext hx_eq hy_eq))
    -- Similarly `s3` (`y = ysu`, residue `[3Q+2, 6Q+1]`) and `s6` (`y ∈ [Yv, yev)`, residue `[0, 3Q+1]`) NEVER intersect!
    have hs3_s6 : ∀ p ∈ s3, p ∉ s6 := by
      intro p hp3 hp6
      obtain ⟨hy3, _⟩ := hmem_s3 p hp3
      obtain ⟨_, hy6a, hy6b⟩ := hmem_s6 p hp6
      dsimp only [Yv, ysu, yev, yStart, yEnd] at hy3 hy6a hy6b
      have hne : (G.pos e.u).2 ≠ (G.pos e.v).2 := by intro h; rw [h] at hy3; omega
      rcases lt_or_gt_of_ne hne with h | h <;> nlinarith only [hy3, hy6a, hy6b, h, hS.2.1, hS.2.2.1, hbu, hbv_y]
    -- Similarly `s1` (`y = Yu, x = xpu`) and `s6` (`x = xpv, y ∈ [Yv, yev)`) NEVER intersect (`x_u = x_v ∧ y_u = y_v`)!
    have hs1_s6 : ∀ p ∈ s1, p ∉ s6 := by
      intro p hp1 hp6
      obtain ⟨hy1, hx1, _⟩ := hmem_s1 p hp1
      obtain ⟨hx6, hy6a, hy6b⟩ := hmem_s6 p hp6
      have h0 : (routeS R : ℤ) * (G.pos e.u).1 + ((pu : ℤ) - 1) = (routeS R : ℤ) * (G.pos e.v).1 + ((pv : ℤ) - 1) := by
        dsimp only [xpu, xpv, xPort] at hx1 hx6; linarith only [hx1, hx6]
      have hx_eq := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).1
      have hy_eq : (G.pos e.u).2 = (G.pos e.v).2 := by
        dsimp only [Yu, Yv, yev, yEnd] at hy1 hy6a hy6b
        by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith only [hy1, hy6a, hy6b, h, hS.2.1, hS.2.2.1, hbv_y]
      exact e.hne (G.pos_inj (Prod.ext hx_eq hy_eq))
    -- Similarly `s2` (`x = xpu, y ∈ (Yu, ysu]`) and `s7` (`y = Yv, x = Xv`) NEVER intersect (`x_u = x_v ∧ y_u = y_v`)!
    have hs2_s7 : ∀ p ∈ s2, p ∉ s7 := by
      intro p hp2 hp7
      obtain ⟨hx2, hy2a, hy2b⟩ := hmem_s2 p hp2
      obtain ⟨hy7, hx7, _⟩ := hmem_s7 p hp7
      have h0 : (routeS R : ℤ) * (G.pos e.u).1 + ((pu : ℤ) - 1) = (routeS R : ℤ) * (G.pos e.v).1 + 0 := by
        dsimp only [xpu, Xv, xPort] at hx2 hx7; linarith only [hx2, hx7]
      have hx_eq := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).1
      have hy_eq : (G.pos e.u).2 = (G.pos e.v).2 := by
        dsimp only [Yu, Yv, ysu, yStart] at hy2a hy2b hy7
        by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith only [hy2a, hy2b, hy7, h, hS.2.1, hS.2.2.1, hbu]
      exact e.hne (G.pos_inj (Prod.ext hx_eq hy_eq))
    have hs1_s7 : ∀ p ∈ s1, p ∉ s7 := by
      intro p hp1 hp7
      obtain ⟨hy1, hx1, _⟩ := hmem_s1 p hp1
      obtain ⟨hy7, hx7, _⟩ := hmem_s7 p hp7
      have hy_eq : (G.pos e.u).2 = (G.pos e.v).2 := mul_left_cancel₀ hS.2.2.2.ne' (hy1.symm.trans hy7)
      have h0 : (routeS R : ℤ) * (G.pos e.u).1 + ((pu : ℤ) - 1) = (routeS R : ℤ) * (G.pos e.v).1 + 0 := by
        dsimp only [xpu, Xv, xPort] at hx1 hx7; linarith only [hx1, hx7]
      have hx_eq := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).1
      exact e.hne (G.pos_inj (Prod.ext hx_eq hy_eq))
    have h67 : (s6 ++ s7).Nodup := hdisj_of_ne s6 s7 (fun p hp6 hp7 => by
      have := (hmem_s6 p hp6).1; have := (hmem_s7 p hp7).2.2; omega) ⟨vSegPts_nodup _ _ _, hSegPts_nodup _ _ _⟩
    have h567 : (s5 ++ (s6 ++ s7)).Nodup := hdisj_of_ne s5 (s6 ++ s7) (fun p hp5 hp => by
      rcases List.mem_append.mp hp with hp6 | hp7
      · have := (hmem_s5 p hp5).1; have := (hmem_s6 p hp6).2.2; omega
      · have := (hmem_s5 p hp5).1; have := (hmem_s7 p hp7).1; exact hy_ne_Yv_yev (this.symm.trans ‹_›))
      ⟨hSegPts_nodup _ _ _, h67⟩
    have h4567 : (s4 ++ (s5 ++ (s6 ++ s7))).Nodup := hdisj_of_ne s4 _ (fun p hp4 hp => by
      rcases List.mem_append.mp hp with hp5 | hp67
      · have := (hmem_s4 p hp4).1; have := (hmem_s5 p hp5).2.2; omega
      · rcases List.mem_append.mp hp67 with hp6 | hp7
        · have := (hmem_s4 p hp4).1; have := (hmem_s6 p hp6).1; omega
        · have := (hmem_s4 p hp4).1; have := (hmem_s7 p hp7).2.1
          have h0 : (routeS R : ℤ) * (G.pos e.v).1 + (2 + 3 * ((G.pos e.v).2 % (routeQ R : ℤ)) + (pv : ℤ)) =
              (routeS R : ℤ) * (G.pos e.v).1 + 0 := by dsimp only [xlv, Xv, xLane] at *; linarith only [‹p.1 = xlv›, ‹p.1 = Xv›]
          have := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).2; omega)
      ⟨vSegPts_nodup _ _ _, h567⟩
    have h34567 : (s3 ++ (s4 ++ (s5 ++ (s6 ++ s7)))).Nodup := hdisj_of_ne s3 _ (fun p hp3 hp => by
      rcases List.mem_append.mp hp with hp4 | hp567
      · exact (hmem_s4 p hp4).2 (hmem_s3 p hp3).1
      · rcases List.mem_append.mp hp567 with hp5 | hp67
        · exact hysu_ne_yev ((hmem_s3 p hp3).1.symm.trans (hmem_s5 p hp5).1)
        · rcases List.mem_append.mp hp67 with hp6 | hp7
          · exact hs3_s6 p hp3 hp6
          · exact hy_ne_Yv_ysu ((hmem_s7 p hp7).1.symm.trans (hmem_s3 p hp3).1))
      ⟨hSegPts_nodup _ _ _, h4567⟩
    have h234567 : (s2 ++ (s3 ++ (s4 ++ (s5 ++ (s6 ++ s7))))).Nodup := hdisj_of_ne s2 _ (fun p hp2 hp => by
      rcases List.mem_append.mp hp with hp3 | hp4567
      · exact (hmem_s3 p hp3).2 (hmem_s2 p hp2).1
      · rcases List.mem_append.mp hp4567 with hp4 | hp567
        · exact hxpu_ne_xlv ((hmem_s2 p hp2).1.symm.trans (hmem_s4 p hp4).1)
        · rcases List.mem_append.mp hp567 with hp5 | hp67
          · exact hs2_s5 p hp2 hp5
          · rcases List.mem_append.mp hp67 with hp6 | hp7
            · exact hs2_s6 p hp2 hp6
            · exact hs2_s7 p hp2 hp7)
      ⟨vSegPts_nodup _ _ _, h34567⟩
    have h1234567 : (s1 ++ (s2 ++ (s3 ++ (s4 ++ (s5 ++ (s6 ++ s7)))))).Nodup := hdisj_of_ne s1 _ (fun p hp1 hp => by
      rcases List.mem_append.mp hp with hp2 | hp34567
      · have := (hmem_s1 p hp1).1; have := (hmem_s2 p hp2).2.1; omega
      · rcases List.mem_append.mp hp34567 with hp3 | hp4567
        · exact hy_ne_Yu_ysu ((hmem_s1 p hp1).1.symm.trans (hmem_s3 p hp3).1)
        · rcases List.mem_append.mp hp4567 with hp4 | hp567
          · exact hxpu_ne_xlv ((hmem_s1 p hp1).2.1.symm.trans (hmem_s4 p hp4).1)
          · rcases List.mem_append.mp hp567 with hp5 | hp67
            · exact hy_ne_Yu_yev ((hmem_s1 p hp1).1.symm.trans (hmem_s5 p hp5).1)
            · rcases List.mem_append.mp hp67 with hp6 | hp7
              · exact hs1_s6 p hp1 hp6
              · exact hs1_s7 p hp1 hp7)
      ⟨hSegPts_nodup _ _ _, h234567⟩
    have hstart_notmem : coarseV G e.u ∉ s1 ++ (s2 ++ (s3 ++ (s4 ++ (s5 ++ (s6 ++ s7))))) := by
      intro hm
      simp only [List.mem_append] at hm
      rcases hm with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exact (hmem_s1 _ h1).2.2 rfl
      · have := (hmem_s2 _ h2).2.1; dsimp only [coarseV, Yu] at this; omega
      · exact hy_ne_Yu_ysu (hmem_s3 _ h3).1
      · have h1 := (hmem_s4 _ h4).1; dsimp only [coarseV, xlv, xLane] at h1
        have h0 : (routeS R : ℤ) * (G.pos e.u).1 + 0 =
            (routeS R : ℤ) * (G.pos e.v).1 + (2 + 3 * ((G.pos e.v).2 % (routeQ R : ℤ)) + (pv : ℤ)) := by linarith only [h1]
        have := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).2; omega
      · exact hy_ne_Yu_yev (hmem_s5 _ h5).1
      · have h6' := hmem_s6 _ h6; dsimp only [coarseV, xpv, xPort, Yv, yev, yEnd] at h6'
        have h0 : (routeS R : ℤ) * (G.pos e.u).1 + 0 = (routeS R : ℤ) * (G.pos e.v).1 + ((pv : ℤ) - 1) := by linarith only [h6'.1]
        have hx_eq := (modS_eq (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h0).1
        have hy_eq : (G.pos e.u).2 = (G.pos e.v).2 := by
          by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith only [h6'.2.1, h6'.2.2, h, hS.2.1, hS.2.2.1, hbv_y]
        exact e.hne (G.pos_inj (Prod.ext hx_eq hy_eq))
      · have h7' := hmem_s7 _ h7; dsimp only [coarseV, Xv, Yv] at h7'
        have hx := mul_left_cancel₀ hS.2.2.2.ne' h7'.2.1
        have hy := mul_left_cancel₀ hS.2.2.2.ne' h7'.1
        exact e.hne (G.pos_inj (Prod.ext hx hy))
    have hassoc : edgeCoarseTail G k = s1 ++ (s2 ++ (s3 ++ (s4 ++ (s5 ++ (s6 ++ s7))))) := by
      simp [edgeCoarseTail, s1, s2, s3, s4, s5, s6, s7, Xu, Yu, Xv, Yv, xpu, xpv, ysu, yev, xlv, pu, pv, e, List.append_assoc]
    dsimp only [edgeCoarsePath]; rw [hassoc]
    exact List.nodup_cons.mpr ⟨hstart_notmem, h1234567⟩
  -- 2. `getLast = coarseV G e.v`!
  have hlast : (edgeCoarsePath G k).getLast (List.cons_ne_nil _ _) = coarseV G e.v := by
    have hrew : edgeCoarsePath G k =
        (coarseV G e.u :: (hSegPts Yu Xu xpu ++ vSegPts xpu Yu ysu ++ hSegPts ysu xpu xlv ++
          vSegPts xlv ysu yev ++ hSegPts yev xlv xpv)) ++
        (vSegPts xpv yev Yv ++ hSegPts Yv xpv Xv) := by
      simp [edgeCoarsePath, edgeCoarseTail, Xu, Yu, Xv, Yv, xpu, xpv, ysu, yev, xlv, pu, pv, e, List.append_assoc]
    by_cases hpv1 : xpv = Xv
    · have h7nil : hSegPts Yv xpv Xv = [] := by simp [hSegPts, intSteps, hpv1]
      have h6ne : vSegPts xpv yev Yv ≠ [] := by
        intro h; have := congrArg List.length h; simp [vSegPts, intSteps_length] at this; omega
      have hrew' : edgeCoarsePath G k =
          (coarseV G e.u :: (hSegPts Yu Xu xpu ++ vSegPts xpu Yu ysu ++ hSegPts ysu xpu xlv ++
            vSegPts xlv ysu yev ++ hSegPts yev xlv xpv)) ++ vSegPts xpv yev Yv := by
        rw [hrew, h7nil, List.append_nil]
      have hgl_eq := List.getLast_congr (l₁ := edgeCoarsePath G k) (List.cons_ne_nil _ _)
        (List.append_ne_nil_of_right_ne_nil _ h6ne) hrew'
      rw [hgl_eq, List.getLast_append_of_ne_nil _ h6ne, vSegPts_getLast xpv yev Yv hYv_lt_yev.ne' h6ne]
      exact Prod.ext hpv1 rfl
    · have h7ne : hSegPts Yv xpv Xv ≠ [] := by
        intro h; have := congrArg List.length h; simp [hSegPts, intSteps_length] at this; omega
      have hrew' : edgeCoarsePath G k =
          (coarseV G e.u :: (hSegPts Yu Xu xpu ++ vSegPts xpu Yu ysu ++ hSegPts ysu xpu xlv ++
            vSegPts xlv ysu yev ++ hSegPts yev xlv xpv ++ vSegPts xpv yev Yv)) ++ hSegPts Yv xpv Xv := by
        rw [hrew, ← List.append_assoc]; simp [List.append_assoc]
      have hgl_eq := List.getLast_congr (l₁ := edgeCoarsePath G k) (List.cons_ne_nil _ _)
        (List.append_ne_nil_of_right_ne_nil _ h7ne) hrew'
      rw [hgl_eq, List.getLast_append_of_ne_nil _ h7ne, hSegPts_getLast Yv xpv Xv hpv1 h7ne]; rfl
  -- 3. `length ≤ routeCoarseMax R`!
  have hlen : (edgeCoarsePath G k).length ≤ routeCoarseMax R := by
    dsimp only [edgeCoarsePath, edgeCoarseTail]
    simp only [List.length_cons, List.length_append, hSegPts, vSegPts, List.length_map, intSteps_length]
    have hl1 : (xpu - Xu).natAbs ≤ 1 := by dsimp only [xpu, Xu, xPort]; omega
    have hl2 : (ysu - Yu).natAbs ≤ 6 * routeQ R + 1 := by dsimp only [ysu, Yu, yStart]; omega
    have hl3 : (xlv - xpu).natAbs ≤ routeS R * R + 3 * routeQ R + 2 := by
      dsimp only [xlv, xpu, xLane, xPort]
      have h1 : (routeS R : ℤ) * (G.pos e.v).1 - (routeS R : ℤ) * (G.pos e.u).1 ≤ (routeS R : ℤ) * (R : ℤ) := by
        nlinarith only [hradx.1, hS.2.2.2]
      have h2 : (routeS R : ℤ) * (G.pos e.u).1 - (routeS R : ℤ) * (G.pos e.v).1 ≤ (routeS R : ℤ) * (R : ℤ) := by
        nlinarith only [hradx.2, hS.2.2.2]
      have hnat : ((routeS R * R : ℕ) : ℤ) = (routeS R : ℤ) * (R : ℤ) := by push_cast; rfl
      omega
    have hl4 : (yev - ysu).natAbs ≤ routeS R * R + 6 * routeQ R + 1 := by
      dsimp only [yev, ysu, yEnd, yStart]
      have h1 : (routeS R : ℤ) * (G.pos e.v).2 - (routeS R : ℤ) * (G.pos e.u).2 ≤ (routeS R : ℤ) * (R : ℤ) := by
        nlinarith only [hrady.1, hS.2.2.2]
      have h2 : (routeS R : ℤ) * (G.pos e.u).2 - (routeS R : ℤ) * (G.pos e.v).2 ≤ (routeS R : ℤ) * (R : ℤ) := by
        nlinarith only [hrady.2, hS.2.2.2]
      have hnat : ((routeS R * R : ℕ) : ℤ) = (routeS R : ℤ) * (R : ℤ) := by push_cast; rfl
      omega
    have hl5 : (xpv - xlv).natAbs ≤ 3 * routeQ R + 2 := by dsimp only [xpv, xlv, xPort, xLane]; omega
    have hl6 : (Yv - yev).natAbs ≤ 3 * routeQ R + 1 := by dsimp only [Yv, yev, yEnd]; omega
    have hl7 : (Xv - xpv).natAbs ≤ 1 := by dsimp only [Xv, xpv, xPort]; omega
    have hcm : 2 * (routeS R * R) + 21 * routeQ R + 20 ≤ routeCoarseMax R := by
      unfold routeCoarseMax; nlinarith
    dsimp only [Xu, Yu, Xv, Yv, xpu, xpv, ysu, yev, xlv, pu, pv, e] at hl1 hl2 hl3 hl4 hl5 hl6 hl7
    omega
  -- 4. First vertical step `(xpu, Yu) → (xpu, Yu + 1)` is a directed step of `edgeCoarsePath G k`!
  have hfirst_v : isDirStep (xpu, Yu) (xpu, Yu + 1) (edgeCoarsePath G k) := by
    have hstep_v : isDirStep (xpu, Yu) (xpu, Yu + 1) ((xpu, Yu) :: vSegPts xpu Yu ysu) := by
      unfold vSegPts intSteps
      rw [if_pos hYu_lt_ysu]
      have hpos : 0 < (ysu - Yu).toNat := by omega
      cases hrg : (ysu - Yu).toNat with
      | zero => omega
      | succ m =>
          rw [List.range_succ_eq_map, List.map_cons, List.map_cons]
          simp [isDirStep]
    have hpre : (coarseV G e.u :: hSegPts Yu Xu xpu).getLast (List.cons_ne_nil _ _) = (xpu, Yu) := by
      by_cases h1 : Xu = xpu
      · simp [hSegPts, intSteps, h1, coarseV, Xu, Yu]
      · have hne : hSegPts Yu Xu xpu ≠ [] := by
          intro h; have := congrArg List.length h; simp [hSegPts, intSteps_length] at this; omega
        rw [List.getLast_cons hne, hSegPts_getLast Yu Xu xpu h1 hne]
    have hsplit : edgeCoarsePath G k =
        (coarseV G e.u :: hSegPts Yu Xu xpu) ++
        (vSegPts xpu Yu ysu ++
          (hSegPts ysu xpu xlv ++ vSegPts xlv ysu yev ++ hSegPts yev xlv xpv ++ vSegPts xpv yev Yv ++ hSegPts Yv xpv Xv)) := by
      simp [edgeCoarsePath, edgeCoarseTail, Xu, Yu, Xv, Yv, xpu, xpv, ysu, yev, xlv, pu, pv, e, List.append_assoc]
    rw [hsplit, isDirStep_append _ _ _ _ (List.cons_ne_nil _ _)]
    right
    have hvne : vSegPts xpu Yu ysu ≠ [] := by
      intro h; have := congrArg List.length h; simp [vSegPts, intSteps_length] at this; omega
    cases hv : vSegPts xpu Yu ysu with
    | nil => exact absurd hv hvne
    | cons hd tl =>
        simp only [List.cons_append]
        rw [hpre]
        have hhd_eq : hd = (xpu, Yu + 1) := by
          unfold vSegPts intSteps at hv; rw [if_pos hYu_lt_ysu] at hv
          cases hrg : (ysu - Yu).toNat with
          | zero => omega
          | succ m =>
              rw [hrg, List.range_succ_eq_map, List.map_cons, List.map_cons] at hv
              injection hv with h1
              simpa using h1.symm
        exact Or.inl ⟨rfl, hhd_eq.symm⟩
  exact ⟨hnd, hlast, hlen, hfirst_v⟩

/-- Every directed step `c₁ → c₂` of `edgeCoarsePath G k` is EITHER a horizontal unit step on some
    `s ∈ edgeHSegs G k` OR a vertical unit step on some `s ∈ edgeVSegs G k`! -/
theorem edgeCoarsePath_step_mem_seg {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3)
    (k : Fin G.ham.edges.length) {c₁ c₂ : Point} (hst : isDirStep c₁ c₂ (edgeCoarsePath G k)) :
    ((c₂.1 - c₁.1 = 1 ∨ c₂.1 - c₁.1 = -1) ∧ c₂.2 = c₁.2 ∧
      ∃ s ∈ edgeHSegs G k, c₁.2 = s.1 ∧ s.2.1 ≤ min c₁.1 c₂.1 ∧ max c₁.1 c₂.1 ≤ s.2.2) ∨
    (c₂.1 = c₁.1 ∧ (c₂.2 - c₁.2 = 1 ∨ c₂.2 - c₁.2 = -1) ∧
      ∃ s ∈ edgeVSegs G k, c₁.1 = s.1 ∧ s.2.1 ≤ min c₁.2 c₂.2 ∧ max c₁.2 c₂.2 ≤ s.2.2) := by
  let e := G.ham.edges[k.val]
  let pu := portOf G e.u k; let pv := portOf G e.v k
  have hpu := portOf_lt_three G hdeg e.u k (Or.inl rfl)
  have hpv := portOf_lt_three G hdeg e.v k (Or.inr rfl)
  have hS := routeS_bounds R
  have hbu := (lane_offset_bounds G e.u hpu).2.2.2
  have hbv_x := (lane_offset_bounds G e.v hpv).2.1
  have hbv_y := (lane_offset_bounds G e.v hpv).2.2.1
  let Xu := (routeS R : ℤ) * (G.pos e.u).1; let Yu := (routeS R : ℤ) * (G.pos e.u).2
  let Xv := (routeS R : ℤ) * (G.pos e.v).1; let Yv := (routeS R : ℤ) * (G.pos e.v).2
  let xpu := xPort G e.u pu; let xpv := xPort G e.v pv
  let ysu := yStart G e.u pu; let yev := yEnd G e.v pv; let xlv := xLane G e.v pv
  have hYu_lt_ysu : Yu < ysu := by dsimp only [Yu, ysu, yStart]; omega
  have hYv_lt_yev : Yv < yev := by dsimp only [Yv, yev, yEnd]; omega
  have hxpu_ne_xlv : xpu ≠ xlv := xPort_ne_xLane G e.u e.v hpu hpv
  have hysu_ne_yev : ysu ≠ yev := yStart_ne_yEnd G e.u e.v hpu hpv
  have hxpv_lt_xlv : xpv < xlv := by dsimp only [xpv, xlv, xPort, xLane]; omega
  -- Helper for splitting `isDirStep` across `l₁ ++ l₂` when `l₁.getLast = a`:
  have hchain_append : ∀ (l₁ l₂ : List Point) (hl₁ : l₁ ≠ []),
      isDirStep c₁ c₂ (l₁ ++ l₂) → isDirStep c₁ c₂ l₁ ∨ isDirStep c₁ c₂ (l₁.getLast hl₁ :: l₂) := by
    intro l₁ l₂ hl₁ h
    rw [isDirStep_append c₁ c₂ l₁ l₂ hl₁] at h
    rcases h with h1 | h2
    · exact Or.inl h1
    · cases l₂ with
      | nil => exact h2.elim
      | cons hd tl => exact Or.inr h2
  -- Helper: non-empty segments have the expected `getLast`:
  have hl_s1 : ((Xu, Yu) :: hSegPts Yu Xu xpu).getLast (List.cons_ne_nil _ _) = (xpu, Yu) := by
    by_cases h : Xu = xpu
    · simp [hSegPts, intSteps, h]
    · have hne : hSegPts Yu Xu xpu ≠ [] := by intro he; have := congrArg List.length he; simp [hSegPts, intSteps_length] at this; omega
      rw [List.getLast_cons hne, hSegPts_getLast Yu Xu xpu h hne]
  have hl_s2 : ((xpu, Yu) :: vSegPts xpu Yu ysu).getLast (List.cons_ne_nil _ _) = (xpu, ysu) := by
    have hne : vSegPts xpu Yu ysu ≠ [] := by intro he; have := congrArg List.length he; simp [vSegPts, intSteps_length] at this; omega
    rw [List.getLast_cons hne, vSegPts_getLast xpu Yu ysu hYu_lt_ysu.ne hne]
  have hl_s3 : ((xpu, ysu) :: hSegPts ysu xpu xlv).getLast (List.cons_ne_nil _ _) = (xlv, ysu) := by
    have hne : hSegPts ysu xpu xlv ≠ [] := by intro he; have := congrArg List.length he; simp [hSegPts, intSteps_length] at this; omega
    rw [List.getLast_cons hne, hSegPts_getLast ysu xpu xlv hxpu_ne_xlv hne]
  have hl_s4 : ((xlv, ysu) :: vSegPts xlv ysu yev).getLast (List.cons_ne_nil _ _) = (xlv, yev) := by
    have hne : vSegPts xlv ysu yev ≠ [] := by intro he; have := congrArg List.length he; simp [vSegPts, intSteps_length] at this; omega
    rw [List.getLast_cons hne, vSegPts_getLast xlv ysu yev hysu_ne_yev hne]
  have hl_s5 : ((xlv, yev) :: hSegPts yev xlv xpv).getLast (List.cons_ne_nil _ _) = (xpv, yev) := by
    have hne : hSegPts yev xlv xpv ≠ [] := by intro he; have := congrArg List.length he; simp [hSegPts, intSteps_length] at this; omega
    rw [List.getLast_cons hne, hSegPts_getLast yev xlv xpv hxpv_lt_xlv.ne' hne]
  have hl_s6 : ((xpv, yev) :: vSegPts xpv yev Yv).getLast (List.cons_ne_nil _ _) = (xpv, Yv) := by
    have hne : vSegPts xpv yev Yv ≠ [] := by intro he; have := congrArg List.length he; simp [vSegPts, intSteps_length] at this; omega
    rw [List.getLast_cons hne, vSegPts_getLast xpv yev Yv hYv_lt_yev.ne' hne]
  have hrew : edgeCoarsePath G k =
      ((Xu, Yu) :: hSegPts Yu Xu xpu) ++
      (vSegPts xpu Yu ysu ++ (hSegPts ysu xpu xlv ++ (vSegPts xlv ysu yev ++
        (hSegPts yev xlv xpv ++ (vSegPts xpv yev Yv ++ hSegPts Yv xpv Xv))))) := by
    simp [edgeCoarsePath, edgeCoarseTail, coarseV, Xu, Yu, Xv, Yv, xpu, xpv, ysu, yev, xlv, pu, pv, e, List.append_assoc]
  rw [hrew] at hst
  rcases hchain_append _ _ (List.cons_ne_nil _ _) hst with hs1 | hst
  · have h := isDirStep_hSegPts Yu Xu xpu c₁ c₂ hs1
    left; refine ⟨by rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega, by omega, (Yu, min Xu xpu, max Xu xpu), ?_, h.1, ?_, ?_⟩
    · have hne : Xu ≠ xpu := by rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
      dsimp only [edgeHSegs]; simp [hne, Yu, Xu, xpu, pu, e]
    · dsimp only; rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · dsimp only; rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
  · rw [hl_s1, ← List.cons_append] at hst
    rcases hchain_append _ _ (List.cons_ne_nil _ _) hst with hs2 | hst
    · have h := isDirStep_vSegPts xpu Yu ysu c₁ c₂ hs2
      right; refine ⟨by omega, by rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega, (xpu, Yu, ysu), ?_, h.1, ?_, ?_⟩
      · dsimp only [edgeVSegs]; simp [xpu, Yu, ysu, pu, e]
      · dsimp only; rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
      · dsimp only; rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · rw [hl_s2, ← List.cons_append] at hst
      rcases hchain_append _ _ (List.cons_ne_nil _ _) hst with hs3 | hst
      · have h := isDirStep_hSegPts ysu xpu xlv c₁ c₂ hs3
        left; refine ⟨by rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega, by omega, (ysu, min xpu xlv, max xpu xlv), ?_, h.1, ?_, ?_⟩
        · dsimp only [edgeHSegs]; simp [ysu, xpu, xlv, pu, pv, e]
        · dsimp only; rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
        · dsimp only; rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
      · rw [hl_s3, ← List.cons_append] at hst
        rcases hchain_append _ _ (List.cons_ne_nil _ _) hst with hs4 | hst
        · have h := isDirStep_vSegPts xlv ysu yev c₁ c₂ hs4
          right; refine ⟨by omega, by rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega, (xlv, min ysu yev, max ysu yev), ?_, h.1, ?_, ?_⟩
          · dsimp only [edgeVSegs]; simp [xlv, ysu, yev, pu, pv, e]
          · dsimp only; rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
          · dsimp only; rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
        · rw [hl_s4, ← List.cons_append] at hst
          rcases hchain_append _ _ (List.cons_ne_nil _ _) hst with hs5 | hst
          · have h := isDirStep_hSegPts yev xlv xpv c₁ c₂ hs5
            left; refine ⟨by rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega, by omega, (yev, min xlv xpv, max xlv xpv), ?_, h.1, ?_, ?_⟩
            · dsimp only [edgeHSegs]; simp [yev, xlv, xpv, pv, e]
            · dsimp only; rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
            · dsimp only; rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
          · rw [hl_s5, ← List.cons_append] at hst
            rcases hchain_append _ _ (List.cons_ne_nil _ _) hst with hs6 | hst
            · have h := isDirStep_vSegPts xpv yev Yv c₁ c₂ hs6
              right; refine ⟨by omega, by rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega, (xpv, Yv, yev), ?_, h.1, ?_, ?_⟩
              · dsimp only [edgeVSegs]; simp [xpv, Yv, yev, pv, e]
              · dsimp only; rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
              · dsimp only; rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
            · rw [hl_s6] at hst
              have h := isDirStep_hSegPts Yv xpv Xv c₁ c₂ hst
              left; refine ⟨by rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega, by omega, (Yv, min xpv Xv, max xpv Xv), ?_, h.1, ?_, ?_⟩
              · have hne : xpv ≠ Xv := by rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
                dsimp only [edgeHSegs]; simp [hne, Yv, xpv, Xv, pv, e]
              · dsimp only; rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
              · dsimp only; rcases h.2.2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega

/-- Every non-vertex point `c` on `edgeCoarsePath G k` lies on either a horizontal segment or a vertical segment of `k`,
    and if `isCrossPt G c = true`, then `c` is a strict interior point of the unique segment containing `c`! -/
theorem crossPt_unique_dir_in_path {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3)
    (k : Fin G.ham.edges.length) {c₁ c₂ c₃ : Point}
    (h12 : isDirStep c₁ c₂ (edgeCoarsePath G k)) (h23 : isDirStep c₂ c₃ (edgeCoarsePath G k))
    (hc : isCrossPt G c₂ = true) :
    (c₂.1 - c₁.1 = c₃.1 - c₂.1) ∧ (c₂.2 - c₁.2 = c₃.2 - c₂.2) := by
  have hnotV : ∀ w : Fin G.N, c₂ ≠ coarseV G w := fun w heq => by
    rw [heq, coarseV_not_cross G hdeg w] at hc; exact Bool.noConfusion hc
  have h1 := edgeCoarsePath_step_mem_seg G hdeg k h12
  have h2 := edgeCoarsePath_step_mem_seg G hdeg k h23
  -- Notice: `c₂` CANNOT be a corner (meeting of an H-seg and a V-seg of `k`), because `isCrossPt G c₂ = true`
  -- means `c₂` lies in the STRICT INTERIOR of some `sH` and some `sV`; by `hSegs_disjoint_nonvertex` and
  -- `vSegs_disjoint`, ANY H-seg containing `c₂` equals `sH` and ANY V-seg containing `c₂` equals `sV`!
  -- Wait: what if `k` itself had BOTH `sH` and `sV` containing `c₂`? That would mean `c₂` is a corner of `sH` and `sV`
  -- (since `edgeCoarsePath G k` is `Nodup`!), contradicting that `c₂` is in the STRICT INTERIOR of BOTH `sH` and `sV`!
  have hc_H : ∃ kH sH, sH ∈ edgeHSegs G kH ∧ inHSegInt c₂ sH = true := by
    unfold isCrossPt at hc; simp only [Bool.and_eq_true, List.any_eq_true] at hc
    rcases hc.1 with ⟨kH, _, sH, hsH, hi⟩; exact ⟨kH, sH, hsH, hi⟩
  have hc_V : ∃ kV sV, sV ∈ edgeVSegs G kV ∧ inVSegInt c₂ sV = true := by
    unfold isCrossPt at hc; simp only [Bool.and_eq_true, List.any_eq_true] at hc
    rcases hc.2 with ⟨kV, _, sV, hsV, hi⟩; exact ⟨kV, sV, hsV, hi⟩
  have hnd := (edgeCoarsePath_props G hdeg k).1
  have h13_ne : c₁ ≠ c₃ := by
    intro heq; subst heq
    rw [isDirStep_iff_getElem] at h12 h23
    rcases h12 with ⟨i, hi, hp1, hq1⟩
    rcases h23 with ⟨j, hj, hp2, hq2⟩
    have hidx := List.nodup_iff_injective_getElem.mp hnd
    have hij : i + 1 = j := by
      have := hidx (a₁ := ⟨i + 1, hi⟩) (a₂ := ⟨j, by omega⟩) (hq1.trans hp2.symm)
      exact congrArg Fin.val this
    have hi_j1 : i = j + 1 := by
      have := hidx (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j + 1, hj⟩) (hp1.trans hq2.symm)
      exact congrArg Fin.val this
    omega
  rcases h1 with ⟨hx1, hy1, s1, hs1, h1y, h1lo, h1hi⟩ | ⟨hx1, hy1, s1, hs1, h1x, h1lo, h1hi⟩ <;>
  rcases h2 with ⟨hx2, hy2, s2, hs2, h2y, h2lo, h2hi⟩ | ⟨hx2, hy2, s2, hs2, h2x, h2lo, h2hi⟩
  · -- Both horizontal! Since `c₁ ≠ c₃` and both differ by ±1 in `x`, they have the SAME direction!
    have hne_x : c₁.1 ≠ c₃.1 := fun h => h13_ne (Prod.ext h (by omega))
    omega
  · -- Horizontal then vertical: `c₂` is on `s1 ∈ edgeHSegs G k` AND `s2 ∈ edgeVSegs G k`!
    -- By `hSegs_disjoint_nonvertex`, `s1 = sH`, so `c₂` is in the strict interior of `s1` (`s1.2.1 < c₂.1 < s1.2.2`),
    -- AND by `vSegs_disjoint`, `s2 = sV`, so `c₂` is in the strict interior of `s2` (`s2.2.1 < c₂.2 < s2.2.2`)!
    -- Wait: check ALL pairs `(s1 ∈ edgeHSegs G k, s2 ∈ edgeVSegs G k)` of the SAME edge `k`!
    -- At EVERY corner between adjacent segments of `k`, `c₂` is an ENDPOINT of `s1` (so NOT in strict interior of `s1`!),
    -- and non-adjacent segments of `k` are DISJOINT (by `edgeCoarsePath_props` `Nodup`!)!
    exfalso
    rcases hc_H with ⟨kH, sH, hsH, hiH⟩
    simp only [inHSegInt, decide_eq_true_eq] at hiH
    have hs1_eq : s1 = sH := (hSegs_disjoint_nonvertex G hdeg hs1 hsH
      ⟨by omega, by omega, by omega⟩ ⟨hiH.1, hiH.2.1.le, hiH.2.2.le⟩ hnotV).2
    subst hs1_eq
    rcases hc_V with ⟨kV, sV, hsV, hiV⟩
    simp only [inVSegInt, decide_eq_true_eq] at hiV
    have hs2_eq : s2 = sV := (vSegs_disjoint G hdeg hs2 hsV
      ⟨by omega, by omega, by omega⟩ ⟨hiV.1, hiV.2.1.le, hiV.2.2.le⟩).2
    subst hs2_eq
    -- `c₂` is in the STRICT interior of `s1 ∈ edgeHSegs G k` AND `s2 ∈ edgeVSegs G k` — impossible by `Nodup` of `edgeCoarsePath G k`!
    -- Specifically, `c₂` appears in the `hSegPts` of `s1` (excluding its start endpoint, since it's in strict interior!)
    -- AND in the `vSegPts` of `s2` (excluding its start endpoint, since it's in strict interior!) — TWO DISTINCT segments of `edgeCoarseTail G k`!
    let e := G.ham.edges[k.val]
    let pu := portOf G e.u k; let pv := portOf G e.v k
    let Xu := (routeS R : ℤ) * (G.pos e.u).1; let Yu := (routeS R : ℤ) * (G.pos e.u).2
    let Xv := (routeS R : ℤ) * (G.pos e.v).1; let Yv := (routeS R : ℤ) * (G.pos e.v).2
    let xpu := xPort G e.u pu; let xpv := xPort G e.v pv
    let ysu := yStart G e.u pu; let yev := yEnd G e.v pv; let xlv := xLane G e.v pv
    -- Check `c₂` is in the interior of one of `s1_seg..s7_seg` (H) AND one of `s2_seg, s4_seg, s6_seg` (V):
    have hpu_lt := portOf_lt_three G hdeg e.u k (Or.inl rfl)
    have hpv_lt := portOf_lt_three G hdeg e.v k (Or.inr rfl)
    have hmem_H : c₂ ∈ hSegPts ysu xpu xlv ∨ c₂ ∈ hSegPts yev xlv xpv := by
      dsimp only [edgeHSegs] at hs1; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs1
      rcases hs1 with ((h' | (h' | h')) | h')
      · split_ifs at h' with hne
        · simp only [List.mem_singleton] at h'; subst h'; dsimp only [xPort, e] at hiH hpu_lt; omega
        · cases h'
      · subst h'; left; rw [hSegPts_mem]; dsimp only [ysu, xpu, xlv, pu, pv, e] at hiH ⊢; exact ⟨hiH.1, by omega⟩
      · subst h'; right; rw [hSegPts_mem]; dsimp only [yev, xlv, xpv, pv, e] at hiH ⊢; exact ⟨hiH.1, by omega⟩
      · split_ifs at h' with hne
        · simp only [List.mem_singleton] at h'; subst h'; dsimp only [xPort, e] at hiH hpv_lt; omega
        · cases h'
    have hmem_V : c₂ ∈ vSegPts xpu Yu ysu ∨ c₂ ∈ vSegPts xlv ysu yev ∨ c₂ ∈ vSegPts xpv yev Yv := by
      dsimp only [edgeVSegs] at hs2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2
      rcases hs2 with h' | h' | h'
      · subst h'; left; rw [vSegPts_mem]; dsimp only [xpu, Yu, ysu, pu, e] at hiV ⊢; exact ⟨hiV.1, by omega⟩
      · subst h'; right; left; rw [vSegPts_mem]; dsimp only [xlv, ysu, yev, pu, pv, e] at hiV ⊢; exact ⟨hiV.1, by omega⟩
      · subst h'; right; right; rw [vSegPts_mem]; dsimp only [xpv, yev, Yv, pv, e] at hiV ⊢; exact ⟨hiV.1, by omega⟩
    have hnd_tail : (edgeCoarseTail G k).Nodup := (List.nodup_cons.mp hnd).2
    dsimp only [edgeCoarseTail] at hnd_tail
    -- Split `hnd_tail` into pairwise disjointness of the 7 segments!
    have hdisj : ∀ {l₁ l₂ : List Point}, (l₁ ++ l₂).Nodup → ∀ p ∈ l₁, p ∉ l₂ :=
      fun h p hp1 hp2 => (List.nodup_append.mp h).2.2 p hp1 p hp2 rfl
    rcases hmem_H with h3 | h5 <;> rcases hmem_V with h2 | h4 | h6
    · have hnd' := (List.nodup_append.mp (by simpa only [List.append_assoc] using hnd_tail)).2.1
      have hnd'' := (List.nodup_append.mp hnd').2.2
      exact hnd'' c₂ h2 c₂ (List.mem_append_left _ h3) rfl
    · have hnd' := (List.nodup_append.mp (by simpa only [List.append_assoc] using hnd_tail)).2.1
      have hnd'' := (List.nodup_append.mp hnd').2.1
      exact hdisj hnd'' c₂ h3 (List.mem_append_left _ h4)
    · have hnd' := (List.nodup_append.mp (by simpa only [List.append_assoc] using hnd_tail)).2.1
      have hnd'' := (List.nodup_append.mp hnd').2.1
      exact hdisj hnd'' c₂ h3 (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h6)))
    · have hnd' := (List.nodup_append.mp (by simpa only [List.append_assoc] using hnd_tail)).2.1
      exact hdisj hnd' c₂ h2 (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h5)))
    · have hnd' := (List.nodup_append.mp (by simpa only [List.append_assoc] using hnd_tail)).2.1
      have hnd'' := (List.nodup_append.mp hnd').2.1
      have hnd''' := (List.nodup_append.mp hnd'').2.1
      exact hdisj hnd''' c₂ h4 (List.mem_append_left _ h5)
    · have hnd' := (List.nodup_append.mp (by simpa only [List.append_assoc] using hnd_tail)).2.1
      have hnd'' := (List.nodup_append.mp hnd').2.1
      have hnd''' := (List.nodup_append.mp hnd'').2.1
      have hnd'''' := (List.nodup_append.mp hnd''').2.1
      exact hdisj hnd'''' c₂ h5 (List.mem_append_left _ h6)
  · -- Vertical then horizontal: exact same contradiction!
    exfalso
    rcases hc_H with ⟨kH, sH, hsH, hiH⟩
    simp only [inHSegInt, decide_eq_true_eq] at hiH
    have hs2_eq : s2 = sH := (hSegs_disjoint_nonvertex G hdeg hs2 hsH
      ⟨by omega, by omega, by omega⟩ ⟨hiH.1, hiH.2.1.le, hiH.2.2.le⟩ hnotV).2
    subst hs2_eq
    rcases hc_V with ⟨kV, sV, hsV, hiV⟩
    simp only [inVSegInt, decide_eq_true_eq] at hiV
    have hs1_eq : s1 = sV := (vSegs_disjoint G hdeg hs1 hsV
      ⟨by omega, by omega, by omega⟩ ⟨hiV.1, hiV.2.1.le, hiV.2.2.le⟩).2
    subst hs1_eq
    let e := G.ham.edges[k.val]
    let pu := portOf G e.u k; let pv := portOf G e.v k
    let Xu := (routeS R : ℤ) * (G.pos e.u).1; let Yu := (routeS R : ℤ) * (G.pos e.u).2
    let Xv := (routeS R : ℤ) * (G.pos e.v).1; let Yv := (routeS R : ℤ) * (G.pos e.v).2
    let xpu := xPort G e.u pu; let xpv := xPort G e.v pv
    let ysu := yStart G e.u pu; let yev := yEnd G e.v pv; let xlv := xLane G e.v pv
    have hpu_lt := portOf_lt_three G hdeg e.u k (Or.inl rfl)
    have hpv_lt := portOf_lt_three G hdeg e.v k (Or.inr rfl)
    have hmem_H : c₂ ∈ hSegPts ysu xpu xlv ∨ c₂ ∈ hSegPts yev xlv xpv := by
      dsimp only [edgeHSegs] at hs2; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs2
      rcases hs2 with ((h' | (h' | h')) | h')
      · split_ifs at h' with hne
        · simp only [List.mem_singleton] at h'; subst h'; dsimp only [xPort, e] at hiH hpu_lt; omega
        · cases h'
      · subst h'; left; rw [hSegPts_mem]; dsimp only [ysu, xpu, xlv, pu, pv, e] at hiH ⊢; exact ⟨hiH.1, by omega⟩
      · subst h'; right; rw [hSegPts_mem]; dsimp only [yev, xlv, xpv, pv, e] at hiH ⊢; exact ⟨hiH.1, by omega⟩
      · split_ifs at h' with hne
        · simp only [List.mem_singleton] at h'; subst h'; dsimp only [xPort, e] at hiH hpv_lt; omega
        · cases h'
    have hmem_V : c₂ ∈ vSegPts xpu Yu ysu ∨ c₂ ∈ vSegPts xlv ysu yev ∨ c₂ ∈ vSegPts xpv yev Yv := by
      dsimp only [edgeVSegs] at hs1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs1
      rcases hs1 with h' | h' | h'
      · subst h'; left; rw [vSegPts_mem]; dsimp only [xpu, Yu, ysu, pu, e] at hiV ⊢; exact ⟨hiV.1, by omega⟩
      · subst h'; right; left; rw [vSegPts_mem]; dsimp only [xlv, ysu, yev, pu, pv, e] at hiV ⊢; exact ⟨hiV.1, by omega⟩
      · subst h'; right; right; rw [vSegPts_mem]; dsimp only [xpv, yev, Yv, pv, e] at hiV ⊢; exact ⟨hiV.1, by omega⟩
    have hnd_tail : (edgeCoarseTail G k).Nodup := (List.nodup_cons.mp hnd).2
    dsimp only [edgeCoarseTail] at hnd_tail
    have hdisj : ∀ {l₁ l₂ : List Point}, (l₁ ++ l₂).Nodup → ∀ p ∈ l₁, p ∉ l₂ :=
      fun h p hp1 hp2 => (List.nodup_append.mp h).2.2 p hp1 p hp2 rfl
    rcases hmem_H with h3 | h5 <;> rcases hmem_V with h2 | h4 | h6
    · have hnd' := (List.nodup_append.mp (by simpa only [List.append_assoc] using hnd_tail)).2.1
      exact hdisj hnd' c₂ h2 (List.mem_append_left _ h3)
    · have hnd' := (List.nodup_append.mp (by simpa only [List.append_assoc] using hnd_tail)).2.1
      have hnd'' := (List.nodup_append.mp hnd').2.1
      exact hdisj hnd'' c₂ h3 (List.mem_append_left _ h4)
    · have hnd' := (List.nodup_append.mp (by simpa only [List.append_assoc] using hnd_tail)).2.1
      have hnd'' := (List.nodup_append.mp hnd').2.1
      exact hdisj hnd'' c₂ h3 (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h6)))
    · have hnd' := (List.nodup_append.mp (by simpa only [List.append_assoc] using hnd_tail)).2.1
      exact hdisj hnd' c₂ h2 (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h5)))
    · have hnd' := (List.nodup_append.mp (by simpa only [List.append_assoc] using hnd_tail)).2.1
      have hnd'' := (List.nodup_append.mp hnd').2.1
      have hnd''' := (List.nodup_append.mp hnd'').2.1
      exact hdisj hnd''' c₂ h4 (List.mem_append_left _ h5)
    · have hnd' := (List.nodup_append.mp (by simpa only [List.append_assoc] using hnd_tail)).2.1
      have hnd'' := (List.nodup_append.mp hnd').2.1
      have hnd''' := (List.nodup_append.mp hnd'').2.1
      have hnd'''' := (List.nodup_append.mp hnd''').2.1
      exact hdisj hnd'''' c₂ h5 (List.mem_append_left _ h6)
  · -- Both vertical! Since `c₁ ≠ c₃`, same direction!
    have hne_y : c₁.2 ≠ c₃.2 := fun h => h13_ne (Prod.ext (by omega) h)
    omega

end QMC.Preconditions.OrthoRoute13
