import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic
import QMC.Routing.InducedLattice

/-!
# Induced Triangular-Lattice Embedding of Diamond-Wire Networks (Appendix B, `sec:routing`)

Formalizes Appendix B of the paper in full, completely computably:

1. **Triangular-lattice quadratic form & metric geometry**:
   - `quadForm (p : Point) : ℤ := p.1 * p.1 + p.1 * p.2 + p.2 * p.2`
   - Rotation isometries (`rot60`, `rotN`), exact characterization
     `triAdj u v ↔ quadForm (ptSub v u) = 1`, gap `u ≠ v ∧ ¬triAdj u v → 3 ≤ quadForm (ptSub v u)`,
     sharp metric bounds `3 * (triDist u v)^2 ≤ 4 * quadForm (ptSub v u) ≤ 4 * (triDist u v)^2`,
     and pure-integer separation lemmas for disjoint unit segments and incident rays.
2. **Coarse tile layout (Appendix B.1)**:
   - `SourceGraph`, tile origin map `tileOrigin q`, exact quadratic scaling
     `quadForm (tileOrigin q u - tileOrigin q v) = (3q² + 3q + 1) * quadForm (u - v)`,
     outer path (`6q - 5`), inner path (`6q - 6`), orange link, and `k_e` contacts.
   - Pairwise distinctness of all `|V| * (12q - 11)` coarse centers, unit-step edges,
     coarse degree `≤ 3`, canonical rotated `{0, 1, 3}` orientation at every center,
     and wire lengths `{L + 1, L + 2h, L + 3h}` with `L = 8t + 2`.
3. **Diamond wire blocks & junction verification (Appendix B.2 & B.3)**:
   - Explicit axial coordinates of `block8`, `block9s`, `block9t` (displacement `21 e_0`).
   - Kernel-decided verification of induced 5-edge diamonds, intra-block and inter-block
     connector-only adjacency, `triDist ≤ 7` segment envelope, and exact cross-arm
     disjointness/non-adjacency at the canonical 3-arm junction
     `(ray 0 tilted, ray 1 straight, ray 3 straight)`.
4. **Full physical lattice embedding & Main Embedding Theorem (`embedNetwork_spec`)**:
   - Computable `embedNetwork G q t h` producing `centers`, `wires`, and `allSites`.
   - Zero-sorry proofs of `allSites.Nodup`, exact induced-edge isomorphism with the abstract
     diamond-wire network, maximum degree `≤ 3`, exact site/diamond counts, and explicit
     polynomial coordinate bounds.
-/

namespace QMC.DiamondWires.LatticeEmbedding

open QMC.Routing

/-! ## Section 0: Small Arithmetic Helpers -/

private lemma mul_add_div_right {a b m : ℕ} (hb : b < m) : (a * m + b) / m = a := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero]

private lemma mul_add_mod_right {a b m : ℕ} (hb : b < m) : (a * m + b) % m = b := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private lemma eq_of_div_mod_eq {a b m : ℕ} (hd : a / m = b / m) (hm : a % m = b % m) : a = b := by
  have h1 := Nat.div_add_mod a m
  have h2 := Nat.div_add_mod b m
  rw [hd, hm] at h1
  omega

private lemma mul_add_lt_mul {a b c m : ℕ} (ha : a < c) (hb : b < m) : a * m + b < c * m :=
  calc a * m + b < a * m + m := by omega
    _ = (a + 1) * m := by ring
    _ ≤ c * m := Nat.mul_le_mul_right m (by omega)

private lemma div_succ_of_mod_succ_eq_zero {k m : ℕ} (hm : 0 < m) (h : (k + 1) % m = 0) :
    (k + 1) / m = k / m + 1 := by
  have h1 := Nat.div_add_mod k m
  have h2 := Nat.div_add_mod (k + 1) m
  have hlt := Nat.mod_lt k hm
  rcases lt_trichotomy ((k + 1) / m) (k / m + 1) with hlt' | heq | hgt'
  · have hle : m * ((k + 1) / m) ≤ m * (k / m) := Nat.mul_le_mul_left m (by omega)
    omega
  · exact heq
  · have hge : m * (k / m + 2) ≤ m * ((k + 1) / m) := Nat.mul_le_mul_left m (by omega)
    have hmul : m * (k / m + 2) = m * (k / m) + m + m := by ring
    omega

private lemma div_succ_of_mod_succ_ne_zero {k m : ℕ} (hm : 0 < m) (h : (k + 1) % m ≠ 0) :
    (k + 1) / m = k / m := by
  have h1 := Nat.div_add_mod k m
  have h2 := Nat.div_add_mod (k + 1) m
  have hlt1 := Nat.mod_lt k hm
  have hlt2 := Nat.mod_lt (k + 1) hm
  rcases lt_trichotomy ((k + 1) / m) (k / m) with hlt' | heq | hgt'
  · have hle : m * ((k + 1) / m + 1) ≤ m * (k / m) := Nat.mul_le_mul_left m (by omega)
    have hmul : m * ((k + 1) / m + 1) = m * ((k + 1) / m) + m := by ring
    omega
  · exact heq
  · have hge : m * (k / m + 1) ≤ m * ((k + 1) / m) := Nat.mul_le_mul_left m (by omega)
    have hmul : m * (k / m + 1) = m * (k / m) + m := by ring
    omega

/-! ## Section 1: Triangular-Lattice Quadratic Form, Rotations & Separation Geometry -/

/-- Exact squared Euclidean norm on the triangular lattice in axial coordinates:
    `‖x e_0 + y e_1‖₂² = x² + x y + y²`. -/
def quadForm (p : Point) : ℤ :=
  p.1 * p.1 + p.1 * p.2 + p.2 * p.2

/-- Twice the Euclidean inner product on the triangular lattice:
    `2 ⟨u, v⟩ = 2 u₁ v₁ + u₁ v₂ + u₂ v₁ + 2 u₂ v₂`. -/
def inner2 (u v : Point) : ℤ :=
  2 * u.1 * v.1 + u.1 * v.2 + u.2 * v.1 + 2 * u.2 * v.2

/-- Twice the horizontal projection `u = x + y/2` in the `e_0` frame: `hVal (x, y) = 2x + y`. -/
def hVal (p : Point) : ℤ :=
  2 * p.1 + p.2

/-- Next direction `(d + 1) mod 6`. -/
def nextDir (d : Fin 6) : Fin 6 :=
  ⟨(d.val + 1) % 6, Nat.mod_lt _ (by omega)⟩

/-- Opposite direction `(d + 3) mod 6`. -/
def oppDir (d : Fin 6) : Fin 6 :=
  ⟨(d.val + 3) % 6, Nat.mod_lt _ (by omega)⟩

/-- Counterclockwise rotation by `60 * k` degrees in axial coordinates. -/
def rotN (k : ℕ) (p : Point) : Point :=
  match k % 6 with
  | 0 => (p.1, p.2)
  | 1 => (-p.2, p.1 + p.2)
  | 2 => (-p.1 - p.2, p.1)
  | 3 => (-p.1, -p.2)
  | 4 => (p.2, -p.1 - p.2)
  | _ => (p.1 + p.2, -p.1)

/-- Direction index of `v - u` when `triAdj u v`, else `none`. -/
def triDirOf? (u v : Point) : Option (Fin 6) :=
  match ptSub v u with
  | (1, 0)  => some ⟨0, by omega⟩
  | (0, 1)  => some ⟨1, by omega⟩
  | (-1, 1) => some ⟨2, by omega⟩
  | (-1, 0) => some ⟨3, by omega⟩
  | (0, -1) => some ⟨4, by omega⟩
  | (1, -1) => some ⟨5, by omega⟩
  | _       => none

/-- Total direction extractor (defaults to `0` when non-adjacent). -/
def triDirOf (u v : Point) : Fin 6 :=
  (triDirOf? u v).getD ⟨0, by omega⟩

/-! ### Basic algebra for `ptAdd`, `ptSub`, `ptScale`, `rotN` -/

@[simp] lemma ptAdd_zero_right (p : Point) : ptAdd p (0, 0) = p := by
  rcases p with ⟨x, y⟩; simp [ptAdd]

@[simp] lemma ptAdd_zero_left (p : Point) : ptAdd (0, 0) p = p := by
  rcases p with ⟨x, y⟩; simp [ptAdd]

lemma ptAdd_comm (u v : Point) : ptAdd u v = ptAdd v u := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  simp [ptAdd, add_comm]

lemma ptAdd_assoc (u v w : Point) : ptAdd (ptAdd u v) w = ptAdd u (ptAdd v w) := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩; rcases w with ⟨wx, wy⟩
  simp [ptAdd, add_assoc]

@[simp] lemma ptSub_self (p : Point) : ptSub p p = (0, 0) := by
  rcases p with ⟨x, y⟩; simp [ptSub]

lemma ptSub_zero_right (p : Point) : ptSub p (0, 0) = p := by
  rcases p with ⟨x, y⟩; simp [ptSub]

lemma ptAdd_ptSub (u v : Point) : ptAdd u (ptSub v u) = v := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  simp only [ptAdd, ptSub, Prod.mk.injEq]; constructor <;> ring

lemma ptSub_ptAdd_left (u v : Point) : ptSub (ptAdd u v) u = v := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  simp only [ptAdd, ptSub, Prod.mk.injEq]; constructor <;> ring

lemma ptSub_ptAdd_cancel_left (a u v : Point) :
    ptSub (ptAdd a u) (ptAdd a v) = ptSub u v := by
  rcases a with ⟨ax, ay⟩; rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  simp only [ptAdd, ptSub, Prod.mk.injEq]; constructor <;> ring

lemma ptAdd_left_inj (a u v : Point) : ptAdd a u = ptAdd a v ↔ u = v := by
  rcases a with ⟨ax, ay⟩; rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  simp only [ptAdd, Prod.mk.injEq]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

lemma ptSub_eq_zero_iff (u v : Point) : ptSub u v = (0, 0) ↔ u = v := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  simp only [ptSub, Prod.mk.injEq]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

lemma ptScale_add (k : ℤ) (u v : Point) :
    ptScale k (ptAdd u v) = ptAdd (ptScale k u) (ptScale k v) := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  simp only [ptScale, ptAdd, Prod.mk.injEq]; constructor <;> ring

lemma ptScale_sub (k : ℤ) (u v : Point) :
    ptScale k (ptSub u v) = ptSub (ptScale k u) (ptScale k v) := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  simp only [ptScale, ptSub, Prod.mk.injEq]; constructor <;> ring

lemma ptScale_add_left (a b : ℤ) (p : Point) :
    ptScale (a + b) p = ptAdd (ptScale a p) (ptScale b p) := by
  rcases p with ⟨x, y⟩
  simp only [ptScale, ptAdd, Prod.mk.injEq]; constructor <;> ring

lemma ptScale_zero (p : Point) : ptScale 0 p = (0, 0) := by
  rcases p with ⟨x, y⟩; simp [ptScale]

lemma ptScale_one (p : Point) : ptScale 1 p = p := by
  rcases p with ⟨x, y⟩; simp [ptScale]

lemma rotN_mod (k : ℕ) (p : Point) : rotN (k % 6) p = rotN k p := by
  unfold rotN; simp

lemma rotN_zero (p : Point) : rotN 0 p = p := by
  rcases p with ⟨x, y⟩; simp [rotN]

lemma rotN_one (p : Point) : rotN 1 p = rot60 p := by
  rcases p with ⟨x, y⟩; simp [rotN, rot60]

lemma rotN_zero_pt (k : ℕ) : rotN k (0, 0) = (0, 0) := by
  unfold rotN
  have hm : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases hm with hm | hm | hm | hm | hm | hm <;> simp [hm]

lemma rotN_succ (k : ℕ) (p : Point) : rotN (k + 1) p = rot60 (rotN k p) := by
  rcases p with ⟨x, y⟩
  have hmod : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h
  · have h1 : (k + 1) % 6 = 1 := by omega
    simp only [rotN, rot60, h, h1]
  · have h1 : (k + 1) % 6 = 2 := by omega
    simp only [rotN, rot60, h, h1]; exact Prod.ext (by ring) (by ring)
  · have h1 : (k + 1) % 6 = 3 := by omega
    simp only [rotN, rot60, h, h1]; exact Prod.ext (by ring) (by ring)
  · have h1 : (k + 1) % 6 = 4 := by omega
    simp only [rotN, rot60, h, h1]; exact Prod.ext (by ring) (by ring)
  · have h1 : (k + 1) % 6 = 5 := by omega
    simp only [rotN, rot60, h, h1]; exact Prod.ext (by ring) (by ring)
  · have h1 : (k + 1) % 6 = 0 := by omega
    simp only [rotN, rot60, h, h1]; exact Prod.ext (by ring) (by ring)

lemma rotN_add (a b : ℕ) (p : Point) : rotN (a + b) p = rotN a (rotN b p) := by
  induction a with
  | zero => simp [rotN_zero]
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 by omega, rotN_succ, rotN_succ, ih]

lemma rotN_six (p : Point) : rotN 6 p = p := by
  rcases p with ⟨x, y⟩; simp [rotN]

lemma rotN_inv (k : ℕ) (p : Point) : rotN (6 - k % 6) (rotN k p) = p := by
  rw [← rotN_add, ← rotN_mod]
  have h : (6 - k % 6 + k) % 6 = 0 := by omega
  rw [h, rotN_zero]

lemma rotN_inv_right (k : ℕ) (p : Point) : rotN k (rotN (6 - k % 6) p) = p := by
  rw [← rotN_add, ← rotN_mod]
  have h : (k + (6 - k % 6)) % 6 = 0 := by omega
  rw [h, rotN_zero]

lemma rotN_inj (k : ℕ) {u v : Point} (h : rotN k u = rotN k v) : u = v := by
  have := congrArg (rotN (6 - k % 6)) h
  rwa [rotN_inv, rotN_inv] at this

lemma rotN_ptAdd (k : ℕ) (u v : Point) :
    rotN k (ptAdd u v) = ptAdd (rotN k u) (rotN k v) := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  have hmod : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h
  · simp only [rotN, ptAdd, h]
  · simp only [rotN, ptAdd, h]; exact Prod.ext (by ring) (by ring)
  · simp only [rotN, ptAdd, h]; exact Prod.ext (by ring) (by ring)
  · simp only [rotN, ptAdd, h]; exact Prod.ext (by ring) (by ring)
  · simp only [rotN, ptAdd, h]; exact Prod.ext (by ring) (by ring)
  · simp only [rotN, ptAdd, h]; exact Prod.ext (by ring) (by ring)

lemma rotN_ptSub (k : ℕ) (u v : Point) :
    rotN k (ptSub u v) = ptSub (rotN k u) (rotN k v) := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  have hmod : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h
  · simp only [rotN, ptSub, h]
  · simp only [rotN, ptSub, h]; exact Prod.ext (by ring) (by ring)
  · simp only [rotN, ptSub, h]; exact Prod.ext (by ring) (by ring)
  · simp only [rotN, ptSub, h]; exact Prod.ext (by ring) (by ring)
  · simp only [rotN, ptSub, h]; exact Prod.ext (by ring) (by ring)
  · simp only [rotN, ptSub, h]; exact Prod.ext (by ring) (by ring)

lemma rotN_ptScale (k : ℕ) (c : ℤ) (p : Point) :
    rotN k (ptScale c p) = ptScale c (rotN k p) := by
  rcases p with ⟨x, y⟩
  have hmod : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h
  · simp only [rotN, ptScale, h]
  · simp only [rotN, ptScale, h]; exact Prod.ext (by ring) (by ring)
  · simp only [rotN, ptScale, h]; exact Prod.ext (by ring) (by ring)
  · simp only [rotN, ptScale, h]; exact Prod.ext (by ring) (by ring)
  · simp only [rotN, ptScale, h]; exact Prod.ext (by ring) (by ring)
  · simp only [rotN, ptScale, h]; exact Prod.ext (by ring) (by ring)

lemma rotN_triDir (k : ℕ) (d : Fin 6) :
    rotN k (triDir d) = triDir ⟨(k + d.val) % 6, Nat.mod_lt _ (by omega)⟩ := by
  rw [← rotN_mod]
  have hfin : (⟨(k + d.val) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) =
      ⟨(k % 6 + d.val) % 6, Nat.mod_lt _ (by omega)⟩ := by
    ext; dsimp; omega
  rw [hfin]
  have hmod : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h <;>
  · rw [h]; fin_cases d <;> decide

lemma rotN_e0 (k : ℕ) : rotN k (1, 0) = triDir ⟨k % 6, Nat.mod_lt _ (by omega)⟩ := by
  have h := rotN_triDir k ⟨0, by omega⟩
  simpa [triDir] using h

lemma rotN_basis (d : Fin 6) (a b : ℤ) :
    rotN d.val (a, b) = ptAdd (ptScale a (triDir d)) (ptScale b (triDir (nextDir d))) := by
  have h : (a, b) = ptAdd (ptScale a (triDir ⟨0, by omega⟩)) (ptScale b (triDir ⟨1, by omega⟩)) := by
    simp [ptAdd, ptScale, triDir]
  conv_lhs => rw [h]
  rw [rotN_ptAdd, rotN_ptScale, rotN_ptScale, rotN_triDir, rotN_triDir]
  simp only [Nat.add_zero, nextDir]
  have hd : (⟨d.val % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = d := by
    ext; exact Nat.mod_eq_of_lt d.isLt
  rw [hd]

lemma rotN_three (p : Point) : rotN 3 p = ptScale (-1) p := by
  rcases p with ⟨x, y⟩; simp [rotN, ptScale]

lemma triDir_oppDir (d : Fin 6) : triDir (oppDir d) = ptScale (-1) (triDir d) := by
  fin_cases d <;> decide

lemma triDir_inj {d₁ d₂ : Fin 6} (h : triDir d₁ = triDir d₂) : d₁ = d₂ := by
  fin_cases d₁ <;> fin_cases d₂ <;> first | rfl | (simp [triDir] at h)

lemma triDir_mem_dirList (d : Fin 6) : triDir d ∈ dirList := by
  fin_cases d <;> decide

lemma triAdj_triDirOf {u v : Point} (h : triAdj u v) :
    ptSub v u = triDir (triDirOf u v) := by
  unfold triAdj dirList at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;>
  · unfold triDirOf triDirOf?
    rw [h]; decide

lemma triAdj_ptAdd_triDirOf {u v : Point} (h : triAdj u v) :
    ptAdd u (triDir (triDirOf u v)) = v := by
  rw [← triAdj_triDirOf h, ptAdd_ptSub]

lemma triAdj_ptAdd_triDir (u : Point) (d : Fin 6) :
    triAdj u (ptAdd u (triDir d)) := by
  unfold triAdj
  rw [ptSub_ptAdd_left]
  exact triDir_mem_dirList d

lemma triDirOf_ptAdd (u : Point) (d : Fin 6) :
    triDirOf u (ptAdd u (triDir d)) = d := by
  apply triDir_inj
  rw [← triAdj_triDirOf (triAdj_ptAdd_triDir u d), ptSub_ptAdd_left]

lemma triDirOf_symm {u v : Point} (h : triAdj u v) :
    triDirOf v u = oppDir (triDirOf u v) := by
  apply triDir_inj
  rw [← triAdj_triDirOf (triAdj_symm h), triDir_oppDir, ← triAdj_triDirOf h]
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  simp only [ptSub, ptScale, Prod.mk.injEq]; constructor <;> ring

lemma triDist_rotN (k : ℕ) (u v : Point) :
    triDist (rotN k u) (rotN k v) = triDist u v := by
  induction k with
  | zero => simp [rotN_zero]
  | succ k ih => rw [rotN_succ, rotN_succ, triDist_rot60, ih]

lemma triAdj_rotN (k : ℕ) (u v : Point) :
    triAdj (rotN k u) (rotN k v) ↔ triAdj u v := by
  rw [triAdj_iff_triDist_eq_one, triAdj_iff_triDist_eq_one, triDist_rotN]

lemma triDist_ptAdd (a u v : Point) :
    triDist (ptAdd a u) (ptAdd a v) = triDist u v := by
  unfold triDist ptAdd
  dsimp only
  congr 1 <;> [congr 1; congr 1 <;> congr 1] <;> ring

lemma triAdj_ptAdd (a u v : Point) :
    triAdj (ptAdd a u) (ptAdd a v) ↔ triAdj u v := by
  rw [triAdj_iff_triDist_eq_one, triAdj_iff_triDist_eq_one, triDist_ptAdd]

lemma triDist_ptSub_zero (u v : Point) :
    triDist (0, 0) (ptSub v u) = triDist u v := by
  unfold triDist ptSub; simp

lemma triDist_eq_zero_iff (u v : Point) : triDist u v = 0 ↔ u = v := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  unfold triDist
  simp only [Prod.mk.injEq, abs_eq_max_neg]
  constructor
  · intro h; omega
  · rintro ⟨rfl, rfl⟩; simp

lemma triDist_ptScale (c : ℤ) (hc : 0 ≤ c) (u v : Point) :
    triDist (ptScale c u) (ptScale c v) = c * triDist u v := by
  unfold triDist ptScale
  dsimp only
  have h1 : |c * v.1 - c * u.1| = c * |v.1 - u.1| := by
    rw [show c * v.1 - c * u.1 = c * (v.1 - u.1) by ring, abs_mul, abs_of_nonneg hc]
  have h2 : |c * v.2 - c * u.2| = c * |v.2 - u.2| := by
    rw [show c * v.2 - c * u.2 = c * (v.2 - u.2) by ring, abs_mul, abs_of_nonneg hc]
  have h3 : |(c * v.1 - c * u.1) + (c * v.2 - c * u.2)| = c * |(v.1 - u.1) + (v.2 - u.2)| := by
    rw [show (c * v.1 - c * u.1) + (c * v.2 - c * u.2) = c * ((v.1 - u.1) + (v.2 - u.2)) by ring,
      abs_mul, abs_of_nonneg hc]
  rw [h1, h2, h3, mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc]

private lemma triDist_ge_abs_x (u v : Point) : |v.1 - u.1| ≤ triDist u v :=
  le_max_left _ _

private lemma triDist_ge_abs_y (u v : Point) : |v.2 - u.2| ≤ triDist u v :=
  le_trans (le_max_left _ _) (le_max_right _ _)

private lemma triDist_ge_abs_xy (u v : Point) : |(v.1 - u.1) + (v.2 - u.2)| ≤ triDist u v :=
  le_trans (le_max_right _ _) (le_max_right _ _)

private lemma triDist_ge_x (u v : Point) : v.1 - u.1 ≤ triDist u v :=
  le_trans (le_abs_self _) (triDist_ge_abs_x u v)

private lemma triDist_ge_neg_x (u v : Point) : -(v.1 - u.1) ≤ triDist u v :=
  le_trans (neg_le_abs _) (triDist_ge_abs_x u v)

private lemma triDist_ge_y (u v : Point) : v.2 - u.2 ≤ triDist u v :=
  le_trans (le_abs_self _) (triDist_ge_abs_y u v)

private lemma triDist_ge_neg_y (u v : Point) : -(v.2 - u.2) ≤ triDist u v :=
  le_trans (neg_le_abs _) (triDist_ge_abs_y u v)

private lemma triDist_ge_xy (u v : Point) : (v.1 - u.1) + (v.2 - u.2) ≤ triDist u v :=
  le_trans (le_abs_self _) (triDist_ge_abs_xy u v)

private lemma triDist_ge_neg_xy (u v : Point) : -((v.1 - u.1) + (v.2 - u.2)) ≤ triDist u v :=
  le_trans (neg_le_abs _) (triDist_ge_abs_xy u v)

/-! ### Quadratic Form Properties -/

lemma four_mul_quadForm (p : Point) :
    4 * quadForm p = (2 * p.1 + p.2) ^ 2 + 3 * p.2 ^ 2 := by
  unfold quadForm; ring

theorem quadForm_nonneg (p : Point) : 0 ≤ quadForm p := by
  have h := four_mul_quadForm p
  nlinarith [sq_nonneg (2 * p.1 + p.2), sq_nonneg p.2]

theorem quadForm_eq_zero_iff (p : Point) : quadForm p = 0 ↔ p = (0, 0) := by
  rcases p with ⟨x, y⟩
  constructor
  · intro h
    have h4 : (2 * x + y) ^ 2 + 3 * y ^ 2 = 0 := by unfold quadForm at h; linarith
    have hy : y = 0 := by nlinarith [sq_nonneg (2 * x + y)]
    have hx : x = 0 := by subst hy; nlinarith
    simp [hx, hy]
  · intro h; rw [h]; simp [quadForm]

theorem quadForm_rot60 (p : Point) : quadForm (rot60 p) = quadForm p := by
  unfold quadForm rot60; ring

theorem quadForm_rotN (k : ℕ) (p : Point) : quadForm (rotN k p) = quadForm p := by
  induction k with
  | zero => simp [rotN_zero]
  | succ k ih => rw [rotN_succ, quadForm_rot60, ih]

lemma quadForm_scale (c : ℤ) (p : Point) : quadForm (ptScale c p) = c * c * quadForm p := by
  unfold quadForm ptScale; ring

lemma quadForm_add (u v : Point) :
    quadForm (ptAdd u v) = quadForm u + inner2 u v + quadForm v := by
  unfold quadForm inner2 ptAdd; ring

/-- Exact Lagrange identity for the triangular-lattice quadratic form:
    `4 Q(u) Q(v) = (2⟨u, v⟩)² + 3 (u₁ v₂ - u₂ v₁)²`. -/
theorem lagrange_quadForm (u v : Point) :
    4 * quadForm u * quadForm v = inner2 u v ^ 2 + 3 * (u.1 * v.2 - u.2 * v.1) ^ 2 := by
  unfold quadForm inner2; ring

theorem inner2_sq_le (u v : Point) : inner2 u v ^ 2 ≤ 4 * quadForm u * quadForm v := by
  have h := lagrange_quadForm u v
  nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]

theorem quadForm_add_le {u v : Point} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : quadForm u ≤ a ^ 2) (hv : quadForm v ≤ b ^ 2) :
    quadForm (ptAdd u v) ≤ (a + b) ^ 2 := by
  have hcs := inner2_sq_le u v
  have hqu := quadForm_nonneg u
  have hqv := quadForm_nonneg v
  have hprod : inner2 u v ^ 2 ≤ (2 * a * b) ^ 2 := by
    have : quadForm u * quadForm v ≤ a ^ 2 * b ^ 2 := by nlinarith
    linarith
  have hin : inner2 u v ≤ 2 * a * b := by
    by_contra hlt
    have hgt : 2 * a * b < inner2 u v := lt_of_not_ge hlt
    have hab : 0 ≤ 2 * a * b := by nlinarith
    nlinarith
  rw [quadForm_add]
  nlinarith

/-- Exact characterization: `triAdj u v ↔ quadForm (ptSub v u) = 1`. -/
theorem triAdj_iff_quadForm_eq_one (u v : Point) :
    triAdj u v ↔ quadForm (ptSub v u) = 1 := by
  unfold triAdj ptSub dirList quadForm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  set dx := v.1 - u.1
  set dy := v.2 - u.2
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    simp [h1, h2]
  · intro h
    have h4 : (2 * dx + dy) ^ 2 + 3 * dy ^ 2 = 4 := by linarith
    have hdy_sq : dy ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * dx + dy)]
    have hdy_lo : -1 ≤ dy := by nlinarith
    have hdy_hi : dy ≤ 1 := by nlinarith
    have hdy_cases : dy = -1 ∨ dy = 0 ∨ dy = 1 := by omega
    rcases hdy_cases with hdy | hdy | hdy
    · have hdx_sq : (2 * dx - 1) ^ 2 = 1 := by rw [hdy] at h4; linarith
      have hlo : 0 ≤ dx := by nlinarith
      have hhi : dx ≤ 1 := by nlinarith
      rcases (show dx = 0 ∨ dx = 1 by omega) with hdx | hdx <;> simp [hdx, hdy]
    · have hdx_sq : dx ^ 2 = 1 := by rw [hdy] at h4; linarith
      have hlo : -1 ≤ dx := by nlinarith
      have hhi : dx ≤ 1 := by nlinarith
      have hdx_ne : dx ≠ 0 := by intro hz; rw [hz] at hdx_sq; norm_num at hdx_sq
      rcases (show dx = -1 ∨ dx = 1 by omega) with hdx | hdx <;> simp [hdx, hdy]
    · have hdx_sq : (2 * dx + 1) ^ 2 = 1 := by rw [hdy] at h4; linarith
      have hlo : -1 ≤ dx := by nlinarith
      have hhi : dx ≤ 0 := by nlinarith
      rcases (show dx = -1 ∨ dx = 0 by omega) with hdx | hdx <;> simp [hdx, hdy]

/-- `quadForm p` can never equal `2` on `ℤ²`. -/
theorem quadForm_ne_two (p : Point) : quadForm p ≠ 2 := by
  intro h
  have h4 : (2 * p.1 + p.2) ^ 2 + 3 * p.2 ^ 2 = 8 := by
    have := four_mul_quadForm p; linarith
  have hy_sq : p.2 ^ 2 ≤ 2 := by nlinarith [sq_nonneg (2 * p.1 + p.2)]
  have hylo : -1 ≤ p.2 := by nlinarith
  have hyhi : p.2 ≤ 1 := by nlinarith
  have hy_cases : p.2 = -1 ∨ p.2 = 0 ∨ p.2 = 1 := by omega
  rcases hy_cases with hy | hy | hy
  · have hsq : (2 * p.1 - 1) ^ 2 = 5 := by rw [hy] at h4; linarith
    have hlo : -1 ≤ p.1 := by nlinarith
    have hhi : p.1 ≤ 2 := by nlinarith
    rcases (show p.1 = -1 ∨ p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 by omega) with hx | hx | hx | hx <;>
    · rw [hx] at hsq; norm_num at hsq
  · have hsq : p.1 ^ 2 = 2 := by rw [hy] at h4; linarith
    have hlo : -1 ≤ p.1 := by nlinarith
    have hhi : p.1 ≤ 1 := by nlinarith
    rcases (show p.1 = -1 ∨ p.1 = 0 ∨ p.1 = 1 by omega) with hx | hx | hx <;>
    · rw [hx] at hsq; norm_num at hsq
  · have hsq : (2 * p.1 + 1) ^ 2 = 5 := by rw [hy] at h4; linarith
    have hlo : -2 ≤ p.1 := by nlinarith
    have hhi : p.1 ≤ 1 := by nlinarith
    rcases (show p.1 = -2 ∨ p.1 = -1 ∨ p.1 = 0 ∨ p.1 = 1 by omega) with hx | hx | hx | hx <;>
    · rw [hx] at hsq; norm_num at hsq

/-- Any two distinct non-adjacent lattice points satisfy `3 ≤ quadForm (v - u)`. -/
theorem quadForm_ge_three_of_ne_not_adj {u v : Point} (hne : u ≠ v) (hnadj : ¬triAdj u v) :
    3 ≤ quadForm (ptSub v u) := by
  have hnn := quadForm_nonneg (ptSub v u)
  have h0 : quadForm (ptSub v u) ≠ 0 := by
    intro hz
    have hsub := (quadForm_eq_zero_iff (ptSub v u)).mp hz
    exact hne ((ptSub_eq_zero_iff v u).mp hsub).symm
  have h1 : quadForm (ptSub v u) ≠ 1 := by
    intro ho
    exact hnadj ((triAdj_iff_quadForm_eq_one u v).mpr ho)
  have h2 : quadForm (ptSub v u) ≠ 2 := quadForm_ne_two (ptSub v u)
  omega

/-- Sharp two-sided bounds relating `triDist` and `quadForm`:
    `3 * (triDist u v)² ≤ 4 * quadForm (v - u) ≤ 4 * (triDist u v)²`. -/
theorem triDist_sq_bounds_quadForm (u v : Point) :
    3 * triDist u v ^ 2 ≤ 4 * quadForm (ptSub v u) ∧
    quadForm (ptSub v u) ≤ triDist u v ^ 2 := by
  set dx := v.1 - u.1
  set dy := v.2 - u.2
  have hdef : quadForm (ptSub v u) = dx * dx + dx * dy + dy * dy := rfl
  have hd : triDist u v = max |dx| (max |dy| |dx + dy|) := rfl
  have hdx_le : |dx| ≤ triDist u v := by rw [hd]; exact le_max_left _ _
  have hdy_le : |dy| ≤ triDist u v := by rw [hd]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hdxy_le : |dx + dy| ≤ triDist u v := by
    rw [hd]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hdx_sq : dx ^ 2 ≤ triDist u v ^ 2 := by
    rw [← sq_abs dx]; exact pow_le_pow_left₀ (abs_nonneg _) hdx_le 2
  have hdy_sq : dy ^ 2 ≤ triDist u v ^ 2 := by
    rw [← sq_abs dy]; exact pow_le_pow_left₀ (abs_nonneg _) hdy_le 2
  have hdxy_sq : (dx + dy) ^ 2 ≤ triDist u v ^ 2 := by
    rw [← sq_abs (dx + dy)]; exact pow_le_pow_left₀ (abs_nonneg _) hdxy_le 2
  rw [hdef]
  constructor
  · have hq1 : 3 * dx ^ 2 ≤ 4 * (dx * dx + dx * dy + dy * dy) := by
      nlinarith [sq_nonneg (dx + 2 * dy)]
    have hq2 : 3 * dy ^ 2 ≤ 4 * (dx * dx + dx * dy + dy * dy) := by
      nlinarith [sq_nonneg (2 * dx + dy)]
    have hq3 : 3 * (dx + dy) ^ 2 ≤ 4 * (dx * dx + dx * dy + dy * dy) := by
      nlinarith [sq_nonneg (dx - dy)]
    have hmax : triDist u v = |dx| ∨ triDist u v = |dy| ∨ triDist u v = |dx + dy| := by
      rw [hd]
      rcases max_choice |dx| (max |dy| |dx + dy|) with h | h
      · exact Or.inl h
      · rcases max_choice |dy| |dx + dy| with h' | h'
        · exact Or.inr (Or.inl (h.trans h'))
        · exact Or.inr (Or.inr (h.trans h'))
    rcases hmax with h | h | h
    · rw [h, sq_abs]; exact hq1
    · rw [h, sq_abs]; exact hq2
    · rw [h, sq_abs]; exact hq3
  · by_cases hxy : 0 ≤ dx * dy
    · nlinarith
    · by_cases hx : dx * (dx + dy) ≤ 0
      · nlinarith
      · have hy : dy * (dx + dy) ≤ 0 := by nlinarith [sq_nonneg (dx + dy)]
        nlinarith

/-! ### Separation Lemmas (Horizontal Projection, Incident Rays & Disjoint Unit Segments) -/

/-- Any unit triangular-lattice step changes `hVal (x, y) = 2x + y` by at most `2`. -/
lemma triAdj_hVal_bound {p q : Point} (h : triAdj p q) :
    |hVal q - hVal p| ≤ 2 := by
  unfold triAdj ptSub dirList at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  unfold hVal
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · rw [show 2 * q.1 + q.2 - (2 * p.1 + p.2) = 2 * (q.1 - p.1) + (q.2 - p.2) by ring, h1, h2]
    decide

lemma triAdj_of_hVal_gap {p q : Point} (h : 3 ≤ hVal q - hVal p) :
    p ≠ q ∧ ¬triAdj p q := by
  constructor
  · rintro rfl; omega
  · intro hadj
    have hb := abs_le.mp (triAdj_hVal_bound hadj)
    omega

/-- Two distinct rays from `(0, 0)` satisfy `triDist (s₁ e_{d₁}) (s₂ e_{d₂}) ≥ max s₁ s₂`. -/
theorem incident_rays_triDist {d₁ d₂ : Fin 6} (hne : d₁ ≠ d₂)
    {s₁ s₂ : ℤ} (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂) :
    max s₁ s₂ ≤ triDist (ptScale s₁ (triDir d₁)) (ptScale s₂ (triDir d₂)) := by
  have hrot : triDist (ptScale s₁ (triDir d₁)) (ptScale s₂ (triDir d₂)) =
      triDist (ptScale s₁ (triDir ⟨0, by omega⟩))
        (ptScale s₂ (triDir ⟨(6 - d₁.val + d₂.val) % 6, Nat.mod_lt _ (by omega)⟩)) := by
    rw [← triDist_rotN (6 - d₁.val), rotN_ptScale, rotN_ptScale, rotN_triDir, rotN_triDir]
    have h0 : (⟨(6 - d₁.val + d₁.val) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = ⟨0, by omega⟩ := by
      ext; dsimp; omega
    rw [h0]
  rw [hrot]
  have hk0 : (⟨(6 - d₁.val + d₂.val) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) ≠ ⟨0, by omega⟩ := by
    intro h
    have hv : (6 - d₁.val + d₂.val) % 6 = 0 := congrArg Fin.val h
    apply hne; ext; omega
  generalize hk_eq : (⟨(6 - d₁.val + d₂.val) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = k at hk0 ⊢
  fin_cases k
  · exact absurd rfl hk0
  · simp only [triDir, ptScale, triDist, abs_eq_max_neg]; omega
  · simp only [triDir, ptScale, triDist, abs_eq_max_neg]; omega
  · simp only [triDir, ptScale, triDist, abs_eq_max_neg]; omega
  · simp only [triDir, ptScale, triDist, abs_eq_max_neg]; omega
  · simp only [triDir, ptScale, triDist, abs_eq_max_neg]; omega

/-- Any coarse lattice point `w ∉ {a, b}` is at `triDist ≥ S` from every point on the scaled
    unit segment `[S a, S b]` (where `triAdj a b`). -/
theorem point_off_unit_segment_triDist {a b w : Point} (hab : triAdj a b)
    (hwa : w ≠ a) (hwb : w ≠ b) {S s : ℤ} (hS : 0 ≤ S) (hs0 : 0 ≤ s) (hsS : s ≤ S) :
    S ≤ triDist (ptScale S w) (ptAdd (ptScale S a) (ptScale s (ptSub b a))) := by
  let d := triDirOf a b
  have hba : ptSub b a = triDir d := triAdj_triDirOf hab
  let r := 6 - d.val
  let w' := rotN r (ptSub w a)
  have hrot_d : rotN r (triDir d) = (1, 0) := by
    rw [rotN_triDir]
    have hz : (⟨(6 - d.val + d.val) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = ⟨0, by omega⟩ := by
      ext; dsimp; omega
    rw [hz]; rfl
  have hw0 : w' ≠ (0, 0) := by
    intro h
    have hsub := rotN_inj r (h.trans (rotN_zero_pt r).symm)
    exact hwa ((ptSub_eq_zero_iff w a).mp hsub)
  have hw1 : w' ≠ (1, 0) := by
    intro h
    have hsub := rotN_inj r (h.trans hrot_d.symm)
    rw [← hba] at hsub
    exact hwb (by rw [← ptAdd_ptSub a w, hsub, ptAdd_ptSub])
  have hdist : triDist (ptScale S w) (ptAdd (ptScale S a) (ptScale s (ptSub b a))) =
      triDist (ptScale S w') (s, 0) := by
    rw [← triDist_ptAdd (ptScale (-S) a)]
    have hL : ptAdd (ptScale (-S) a) (ptScale S w) = ptScale S (ptSub w a) := by
      rcases a with ⟨ax, ay⟩; rcases w with ⟨wx, wy⟩
      simp only [ptAdd, ptScale, ptSub, Prod.mk.injEq]; constructor <;> ring
    have hR : ptAdd (ptScale (-S) a) (ptAdd (ptScale S a) (ptScale s (ptSub b a))) =
        ptScale s (triDir d) := by
      rw [hba]; rcases a with ⟨ax, ay⟩; rcases triDir d with ⟨dx, dy⟩
      simp only [ptAdd, ptScale, Prod.mk.injEq]; constructor <;> ring
    rw [hL, hR, ← triDist_rotN r, rotN_ptScale, rotN_ptScale, hrot_d]
    simp [ptScale, w']
  rw [hdist]
  rcases w' with ⟨wx, wy⟩
  have hne0 : wx ≠ 0 ∨ wy ≠ 0 := by
    by_contra h; push Not at h; exact hw0 (Prod.ext h.1 h.2)
  have hne1 : wx ≠ 1 ∨ wy ≠ 0 := by
    by_contra h; push Not at h; exact hw1 (Prod.ext h.1 h.2)
  by_cases hwy : wy = 0
  · subst hwy
    rcases (show wx ≤ -1 ∨ 2 ≤ wx by omega) with hx | hx
    · exact le_trans (by dsimp [ptScale]; nlinarith) (triDist_ge_x (ptScale S (wx, 0)) (s, 0))
    · exact le_trans (by dsimp [ptScale]; nlinarith) (triDist_ge_neg_x (ptScale S (wx, 0)) (s, 0))
  · rcases (show wy ≤ -1 ∨ 1 ≤ wy by omega) with hy | hy
    · exact le_trans (by dsimp [ptScale]; nlinarith) (triDist_ge_y (ptScale S (wx, wy)) (s, 0))
    · exact le_trans (by dsimp [ptScale]; nlinarith) (triDist_ge_neg_y (ptScale S (wx, wy)) (s, 0))

/-- Any two vertex-disjoint unit segments `(a, b)` and `(c, d)` of the triangular lattice,
    scaled by `S ≥ 0`, stay at `triDist ≥ S` everywhere! -/
theorem disjoint_unit_segments_triDist {a b c d : Point}
    (hab : triAdj a b) (hcd : triAdj c d)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b)
    {S s₁ s₂ : ℤ} (hS : 0 ≤ S) (h10 : 0 ≤ s₁) (h1S : s₁ ≤ S) (h20 : 0 ≤ s₂) (h2S : s₂ ≤ S) :
    S ≤ triDist (ptAdd (ptScale S a) (ptScale s₁ (ptSub b a)))
                (ptAdd (ptScale S c) (ptScale s₂ (ptSub d c))) := by
  let dir1 := triDirOf a b
  have hba : ptSub b a = triDir dir1 := triAdj_triDirOf hab
  let r := 6 - dir1.val
  let c' := rotN r (ptSub c a)
  let d' := rotN r (ptSub d a)
  have hrot_dir1 : rotN r (triDir dir1) = (1, 0) := by
    rw [rotN_triDir]
    have hz : (⟨(6 - dir1.val + dir1.val) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = ⟨0, by omega⟩ := by
      ext; dsimp; omega
    rw [hz]; rfl
  have hc0 : c' ≠ (0, 0) := by
    intro h
    have hsub := rotN_inj r (h.trans (rotN_zero_pt r).symm)
    exact hca ((ptSub_eq_zero_iff c a).mp hsub)
  have hc1 : c' ≠ (1, 0) := by
    intro h
    have hsub := rotN_inj r (h.trans hrot_dir1.symm)
    rw [← hba] at hsub
    exact hcb (by rw [← ptAdd_ptSub a c, hsub, ptAdd_ptSub])
  have hd0 : d' ≠ (0, 0) := by
    intro h
    have hsub := rotN_inj r (h.trans (rotN_zero_pt r).symm)
    exact hda ((ptSub_eq_zero_iff d a).mp hsub)
  have hd1 : d' ≠ (1, 0) := by
    intro h
    have hsub := rotN_inj r (h.trans hrot_dir1.symm)
    rw [← hba] at hsub
    exact hdb (by rw [← ptAdd_ptSub a d, hsub, ptAdd_ptSub])
  have hcd' : triAdj c' d' := by
    dsimp only [c', d']
    rw [triAdj_rotN, triAdj_iff_triDist_eq_one, ← triDist_ptSub_zero]
    have hsub : ptSub (ptSub d a) (ptSub c a) = ptSub d c := by
      rcases a with ⟨ax, ay⟩; rcases c with ⟨cx, cy⟩; rcases d with ⟨dx, dy⟩
      simp only [ptSub, Prod.mk.injEq]; constructor <;> ring
    rw [hsub, triDist_ptSub_zero, ← triAdj_iff_triDist_eq_one]
    exact hcd
  have hdist : triDist (ptAdd (ptScale S a) (ptScale s₁ (ptSub b a)))
                       (ptAdd (ptScale S c) (ptScale s₂ (ptSub d c))) =
      triDist (s₁, 0) (ptAdd (ptScale S c') (ptScale s₂ (ptSub d' c'))) := by
    rw [← triDist_ptAdd (ptScale (-S) a)]
    have hL : ptAdd (ptScale (-S) a) (ptAdd (ptScale S a) (ptScale s₁ (ptSub b a))) =
        ptScale s₁ (triDir dir1) := by
      rw [hba]; rcases a with ⟨ax, ay⟩; rcases triDir dir1 with ⟨dx, dy⟩
      simp only [ptAdd, ptScale, Prod.mk.injEq]; constructor <;> ring
    have hR : ptAdd (ptScale (-S) a) (ptAdd (ptScale S c) (ptScale s₂ (ptSub d c))) =
        ptAdd (ptScale S (ptSub c a)) (ptScale s₂ (ptSub (ptSub d a) (ptSub c a))) := by
      rcases a with ⟨ax, ay⟩; rcases c with ⟨cx, cy⟩; rcases d with ⟨dx, dy⟩
      simp only [ptAdd, ptScale, ptSub, Prod.mk.injEq]; constructor <;> ring
    rw [hL, hR, ← triDist_rotN r]
    have hL' : rotN r (ptScale s₁ (triDir dir1)) = (s₁, 0) := by
      rw [rotN_ptScale, hrot_dir1]; simp [ptScale]
    have hR' : rotN r (ptAdd (ptScale S (ptSub c a)) (ptScale s₂ (ptSub (ptSub d a) (ptSub c a)))) =
        ptAdd (ptScale S c') (ptScale s₂ (ptSub d' c')) := by
      rw [rotN_ptAdd, rotN_ptScale, rotN_ptScale]
      congr 2
      exact rotN_ptSub r (ptSub d a) (ptSub c a)
    rw [hL', hR']
  rw [hdist]
  rcases c' with ⟨cx, cy⟩
  rcases d' with ⟨dx, dy⟩
  have hstep : ptSub (dx, dy) (cx, cy) ∈ dirList := hcd'
  unfold dirList ptSub at hstep
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hstep
  have hcne0 : cx ≠ 0 ∨ cy ≠ 0 := by by_contra h; push Not at h; exact hc0 (Prod.ext h.1 h.2)
  have hcne1 : cx ≠ 1 ∨ cy ≠ 0 := by by_contra h; push Not at h; exact hc1 (Prod.ext h.1 h.2)
  have hdne0 : dx ≠ 0 ∨ dy ≠ 0 := by by_contra h; push Not at h; exact hd0 (Prod.ext h.1 h.2)
  have hdne1 : dx ≠ 1 ∨ dy ≠ 0 := by by_contra h; push Not at h; exact hd1 (Prod.ext h.1 h.2)
  rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- (1, 0)
    have hdx : dx = cx + 1 := by omega
    have hdy : dy = cy := by omega
    rw [hdx, hdy]
    rcases (show cy ≤ -1 ∨ 1 ≤ cy ∨ (cy = 0 ∧ (cx ≤ -2 ∨ 2 ≤ cx)) by omega) with
      h | h | ⟨rfl, h | h⟩
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_neg_y _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_y _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_neg_x _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_x _ _)
  · -- (0, 1)
    have hdx : dx = cx := by omega
    have hdy : dy = cy + 1 := by omega
    rw [hdx, hdy]
    rcases (show cy ≤ -2 ∨ 1 ≤ cy ∨ ((cy = 0 ∨ cy = -1) ∧ (cx ≤ -1 ∨ 2 ≤ cx)) by omega) with
      h | h | ⟨_, h | h⟩
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_neg_y _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_y _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_neg_x _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_x _ _)
  · -- (-1, 1)
    have hdx : dx = cx - 1 := by omega
    have hdy : dy = cy + 1 := by omega
    rw [hdx, hdy]
    rcases (show cy ≤ -2 ∨ 1 ≤ cy ∨ (cy = 0 ∧ (cx ≤ -1 ∨ 2 ≤ cx)) ∨
        (cy = -1 ∧ (cx ≤ 0 ∨ 3 ≤ cx)) by omega) with
      h | h | ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_neg_y _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_y _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_neg_x _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_xy _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_neg_xy _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_x _ _)
  · -- (-1, 0)
    have hdx : dx = cx - 1 := by omega
    have hdy : dy = cy := by omega
    rw [hdx, hdy]
    rcases (show cy ≤ -1 ∨ 1 ≤ cy ∨ (cy = 0 ∧ (cx ≤ -1 ∨ 3 ≤ cx)) by omega) with
      h | h | ⟨rfl, h | h⟩
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_neg_y _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_y _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_neg_x _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_x _ _)
  · -- (0, -1)
    have hdx : dx = cx := by omega
    have hdy : dy = cy - 1 := by omega
    rw [hdx, hdy]
    rcases (show cy ≤ -1 ∨ 2 ≤ cy ∨ ((cy = 0 ∨ cy = 1) ∧ (cx ≤ -1 ∨ 2 ≤ cx)) by omega) with
      h | h | ⟨_, h | h⟩
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_neg_y _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_y _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_neg_x _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_x _ _)
  · -- (1, -1)
    have hdx : dx = cx + 1 := by omega
    have hdy : dy = cy - 1 := by omega
    rw [hdx, hdy]
    rcases (show cy ≤ -1 ∨ 2 ≤ cy ∨ (cy = 0 ∧ (cx ≤ -1 ∨ 2 ≤ cx)) ∨
        (cy = 1 ∧ (cx ≤ -2 ∨ 1 ≤ cx)) by omega) with
      h | h | ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_neg_y _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_y _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_neg_xy _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_x _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_neg_x _ _)
    · exact le_trans (by dsimp [ptAdd, ptScale, ptSub]; nlinarith) (triDist_ge_xy _ _)

/-! ## Section 2: Coarse Tile Layout (Appendix B.1) -/

/-- Weighted source graph on the triangular lattice (input to Appendix B). -/
structure SourceGraph where
  /-- Distinct triangular-lattice source vertices. -/
  sites : List Point
  nodup : sites.Nodup
  /-- Weighted edges `(u, v, k)` with `u < v < sites.length`, `1 ≤ k`, `triAdj sites[u] sites[v]`,
      and no duplicate unordered pairs `(u, v)`. -/
  edges : List (ℕ × ℕ × ℕ)
  edges_valid : ∀ e ∈ edges,
    e.1 < e.2.1 ∧ e.2.1 < sites.length ∧ 1 ≤ e.2.2 ∧
    ∀ (hu : e.1 < sites.length) (hv : e.2.1 < sites.length),
      triAdj sites[e.1] sites[e.2.1]
  edges_nodup : (edges.map (fun e => (e.1, e.2.1))).Nodup

/-- Maximum integer edge weight `max ({0} ∪ {k_e})`. -/
def SourceGraph.maxWeight (G : SourceGraph) : ℕ :=
  G.edges.foldl (fun acc e => max acc e.2.2) 0

/-- Sum of all integer edge weights `∑ k_e`. -/
def SourceGraph.totalWeight (G : SourceGraph) : ℕ :=
  (G.edges.map (fun e => e.2.2)).sum

/-- Maximum coordinate magnitude `max |p.1|, |p.2|` among source sites. -/
def SourceGraph.coordBound (G : SourceGraph) : ℕ :=
  G.sites.foldl (fun acc p => max acc (max p.1.natAbs p.2.natAbs)) 0

private lemma foldl_max_ge {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ),
      init ≤ l.foldl (fun acc x => max acc (f x)) init ∧
      ∀ x ∈ l, f x ≤ l.foldl (fun acc x => max acc (f x)) init
  | [], init => ⟨le_rfl, fun _ h => nomatch h⟩
  | a :: t, init => by
      simp only [List.foldl_cons, List.mem_cons]
      have ⟨hinit, hmem⟩ := foldl_max_ge f t (max init (f a))
      exact ⟨le_trans (le_max_left _ _) hinit, fun x hx => by
        rcases hx with rfl | hx
        · exact le_trans (le_max_right _ _) hinit
        · exact hmem x hx⟩

lemma SourceGraph.le_maxWeight (G : SourceGraph) {e : ℕ × ℕ × ℕ} (he : e ∈ G.edges) :
    e.2.2 ≤ G.maxWeight :=
  (foldl_max_ge (fun e : ℕ × ℕ × ℕ => e.2.2) G.edges 0).2 e he

lemma SourceGraph.le_coordBound (G : SourceGraph) {p : Point} (hp : p ∈ G.sites) :
    |p.1| ≤ (G.coordBound : ℤ) ∧ |p.2| ≤ (G.coordBound : ℤ) := by
  have h := (foldl_max_ge (fun p : Point => max p.1.natAbs p.2.natAbs) G.sites 0).2 p hp
  have h1 : p.1.natAbs ≤ G.coordBound := le_trans (le_max_left _ _) h
  have h2 : p.2.natAbs ≤ G.coordBound := le_trans (le_max_right _ _) h
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-! ### Tile Origin Map `c_i = (q + 1) e_i + q e_{i+1}` -/

/-- Linear tile-origin map `p = (x, y) ↦ x c_0 + y c_1` where `c_0 = (q + 1, q)` and
    `c_1 = (-q, 2q + 1)`. -/
def tileOrigin (q : ℕ) (p : Point) : Point :=
  (((q : ℤ) + 1) * p.1 - (q : ℤ) * p.2,
   (q : ℤ) * p.1 + (2 * (q : ℤ) + 1) * p.2)

lemma tileOrigin_ptAdd (q : ℕ) (u v : Point) :
    tileOrigin q (ptAdd u v) = ptAdd (tileOrigin q u) (tileOrigin q v) := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  simp only [tileOrigin, ptAdd, Prod.mk.injEq]; constructor <;> ring

lemma tileOrigin_ptSub (q : ℕ) (u v : Point) :
    tileOrigin q (ptSub u v) = ptSub (tileOrigin q u) (tileOrigin q v) := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  simp only [tileOrigin, ptSub, Prod.mk.injEq]; constructor <;> ring

lemma tileOrigin_rot60 (q : ℕ) (p : Point) :
    tileOrigin q (rot60 p) = rot60 (tileOrigin q p) := by
  rcases p with ⟨x, y⟩
  simp only [tileOrigin, rot60, Prod.mk.injEq]; constructor <;> ring

lemma tileOrigin_rotN (q k : ℕ) (p : Point) :
    tileOrigin q (rotN k p) = rotN k (tileOrigin q p) := by
  induction k with
  | zero => simp [rotN_zero]
  | succ k ih => rw [rotN_succ, rotN_succ, tileOrigin_rot60, ih]

lemma tileOrigin_triDir (q : ℕ) (d : Fin 6) :
    tileOrigin q (triDir d) = rotN d.val ((q : ℤ) + 1, (q : ℤ)) := by
  have hd : triDir d = rotN d.val (1, 0) := by
    rw [rotN_e0]; congr 1; ext; exact (Nat.mod_eq_of_lt d.isLt).symm
  rw [hd, tileOrigin_rotN]
  simp [tileOrigin]

/-- Exact quadratic-form scaling of `tileOrigin q`:
    `quadForm (tileOrigin q u - tileOrigin q v) = (3q² + 3q + 1) * quadForm (u - v)`. -/
theorem quadForm_tileOrigin (q : ℕ) (u v : Point) :
    quadForm (ptSub (tileOrigin q u) (tileOrigin q v)) =
      (3 * (q : ℤ) ^ 2 + 3 * (q : ℤ) + 1) * quadForm (ptSub u v) := by
  unfold quadForm tileOrigin ptSub; ring

/-- Neighboring tile origins are at exact triangular-lattice distance `2q + 1`. -/
theorem tileOrigin_triDist_adj (q : ℕ) {u v : Point} (h : triAdj u v) :
    triDist (tileOrigin q u) (tileOrigin q v) = 2 * (q : ℤ) + 1 := by
  rw [← triDist_ptSub_zero, ← tileOrigin_ptSub, triAdj_triDirOf h, tileOrigin_triDir]
  conv_lhs => rw [← rotN_zero_pt (triDirOf u v).val]
  rw [triDist_rotN]
  unfold triDist
  have hq : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  simp only [sub_zero, abs_eq_max_neg]
  omega

/-- Non-neighboring distinct tile origins are separated by `triDist ≥ 3q + 2` (for `q ≥ 1`). -/
theorem tileOrigin_triDist_nonadj {q : ℕ} (hq : 1 ≤ q) {u v : Point}
    (hne : u ≠ v) (hnadj : ¬triAdj u v) :
    3 * (q : ℤ) + 2 ≤ triDist (tileOrigin q u) (tileOrigin q v) := by
  have hq3 : 3 ≤ quadForm (ptSub v u) := quadForm_ge_three_of_ne_not_adj hne hnadj
  have hsc : quadForm (ptSub (tileOrigin q v) (tileOrigin q u)) =
      (3 * (q : ℤ) ^ 2 + 3 * (q : ℤ) + 1) * quadForm (ptSub v u) := quadForm_tileOrigin q v u
  have hle : quadForm (ptSub (tileOrigin q v) (tileOrigin q u)) ≤
      triDist (tileOrigin q u) (tileOrigin q v) ^ 2 :=
    (triDist_sq_bounds_quadForm (tileOrigin q u) (tileOrigin q v)).2
  have hnn : 0 ≤ triDist (tileOrigin q u) (tileOrigin q v) := triDist_nonneg _ _
  have hqZ : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hsq : (3 * (q : ℤ) + 1) ^ 2 < triDist (tileOrigin q u) (tileOrigin q v) ^ 2 := by
    nlinarith
  nlinarith

/-! ### Hexagons of Radius `q` (Outer) and `q - 1` (Inner) -/

/-- Point `r` on side `side` of the radius-`rad` hexagon: `(rad - r) e_side + r e_{side+1}`. -/
def hexSidePt (rad : ℕ) (side : Fin 6) (r : ℕ) : Point :=
  ptAdd (ptScale ((rad : ℤ) - (r : ℤ)) (triDir side))
        (ptScale (r : ℤ) (triDir (nextDir side)))

/-- Indexed vertex `k ∈ [0, 6 * rad)` around the radius-`rad` hexagon counterclockwise. -/
def hexPt (rad : ℕ) (k : ℕ) : Point :=
  if rad = 0 then (0, 0)
  else
    let side : Fin 6 := ⟨(k / rad) % 6, Nat.mod_lt _ (by omega)⟩
    hexSidePt rad side (k % rad)

lemma hexSidePt_eq_rotN (rad : ℕ) (side : Fin 6) (r : ℕ) :
    hexSidePt rad side r = rotN side.val ((rad : ℤ) - (r : ℤ), (r : ℤ)) := by
  unfold hexSidePt
  exact (rotN_basis side ((rad : ℤ) - (r : ℤ)) (r : ℤ)).symm

lemma hexSidePt_triDist (rad : ℕ) (side : Fin 6) {r : ℕ} (hr : r ≤ rad) :
    triDist (0, 0) (hexSidePt rad side r) = (rad : ℤ) := by
  rw [hexSidePt_eq_rotN]
  conv_lhs => rw [← rotN_zero_pt side.val]
  rw [triDist_rotN]
  unfold triDist
  simp only [sub_zero, abs_eq_max_neg]
  omega

lemma hexPt_triDist {rad : ℕ} (hrad : 1 ≤ rad) (k : ℕ) :
    triDist (0, 0) (hexPt rad k) = (rad : ℤ) := by
  unfold hexPt
  have hne : rad ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  exact hexSidePt_triDist rad _ (le_of_lt (Nat.mod_lt k (by omega)))

lemma hexSidePt_inj {rad : ℕ} {s₁ s₂ : Fin 6} {r₁ r₂ : ℕ}
    (hr₁ : r₁ < rad) (hr₂ : r₂ < rad)
    (h : hexSidePt rad s₁ r₁ = hexSidePt rad s₂ r₂) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  rw [hexSidePt_eq_rotN, hexSidePt_eq_rotN] at h
  have hrot := congrArg (rotN (6 - s₁.val)) h
  rw [← rotN_add, ← rotN_add, ← rotN_mod (6 - s₁.val + s₁.val)] at hrot
  have hz : (6 - s₁.val + s₁.val) % 6 = 0 := by omega
  rw [hz, rotN_zero] at hrot
  set d := (6 - s₁.val + s₂.val) % 6
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rw [← rotN_mod] at hrot
  change ((rad : ℤ) - (r₁ : ℤ), (r₁ : ℤ)) = rotN d ((rad : ℤ) - (r₂ : ℤ), (r₂ : ℤ)) at hrot
  rcases hd with hd | hd | hd | hd | hd | hd
  · rw [hd, rotN_zero, Prod.mk.injEq] at hrot
    have hs : s₁ = s₂ := by ext; omega
    exact ⟨hs, by omega⟩
  · rw [hd] at hrot; simp only [rotN, Prod.mk.injEq] at hrot; omega
  · rw [hd] at hrot; simp only [rotN, Prod.mk.injEq] at hrot; omega
  · rw [hd] at hrot; simp only [rotN, Prod.mk.injEq] at hrot; omega
  · rw [hd] at hrot; simp only [rotN, Prod.mk.injEq] at hrot; omega
  · rw [hd] at hrot; simp only [rotN, Prod.mk.injEq] at hrot; omega

lemma hexPt_inj {rad : ℕ} (hrad : 1 ≤ rad) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < 6 * rad) (hk₂ : k₂ < 6 * rad) (h : hexPt rad k₁ = hexPt rad k₂) :
    k₁ = k₂ := by
  unfold hexPt at h
  have hne : rad ≠ 0 := by omega
  simp only [hne, ↓reduceIte] at h
  have ⟨hs, hr⟩ := hexSidePt_inj (Nat.mod_lt k₁ (by omega)) (Nat.mod_lt k₂ (by omega)) h
  have hs' : (k₁ / rad) % 6 = (k₂ / rad) % 6 := congrArg Fin.val hs
  have hq1 : k₁ / rad < 6 := Nat.div_lt_of_lt_mul (by omega)
  have hq2 : k₂ / rad < 6 := Nat.div_lt_of_lt_mul (by omega)
  have hdiv : k₁ / rad = k₂ / rad := by
    rw [Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt hq2] at hs'; exact hs'
  exact eq_of_div_mod_eq hdiv hr

lemma hexSidePt_end (rad : ℕ) (side : Fin 6) :
    hexSidePt rad side rad = hexSidePt rad (nextDir side) 0 := by
  rw [hexSidePt_eq_rotN, hexSidePt_eq_rotN]
  have h0 : ((rad : ℤ) - (rad : ℤ), (rad : ℤ)) = rotN 1 ((rad : ℤ) - (0 : ℤ), (0 : ℤ)) := by
    simp [rotN]
  rw [h0, ← rotN_add]
  unfold nextDir
  simp only [Nat.cast_zero]
  rw [← rotN_mod (side.val + 1)]

lemma hexPt_step {rad : ℕ} (hrad : 1 ≤ rad) {k : ℕ} (hk : k < 6 * rad) :
    ptSub (hexPt rad ((k + 1) % (6 * rad))) (hexPt rad k) =
      triDir ⟨((k / rad) + 2) % 6, Nat.mod_lt _ (by omega)⟩ := by
  have hne : rad ≠ 0 := by omega
  have hq : k / rad < 6 := Nat.div_lt_of_lt_mul (by omega)
  have hr : k % rad < rad := Nat.mod_lt k (by omega)
  let side : Fin 6 := ⟨k / rad, hq⟩
  have hk_eq : hexPt rad k = hexSidePt rad side (k % rad) := by
    unfold hexPt; simp only [hne, ↓reduceIte]
    congr 1; ext; exact Nat.mod_eq_of_lt hq
  have hk1_eq : hexPt rad ((k + 1) % (6 * rad)) = hexSidePt rad side (k % rad + 1) := by
    by_cases hlast : k % rad + 1 < rad
    · have hk1lt : k + 1 < 6 * rad := by
        have hdm := Nat.div_add_mod k rad
        have hmul := mul_add_lt_mul hq hlast
        linarith
      have hk1 : k + 1 = (k / rad) * rad + (k % rad + 1) := by
        have hdm := Nat.div_add_mod k rad; linarith
      have hdiv1 : (k + 1) / rad = k / rad := by rw [hk1]; exact mul_add_div_right hlast
      have hmod1 : (k + 1) % rad = k % rad + 1 := by rw [hk1]; exact mul_add_mod_right hlast
      unfold hexPt; simp only [hne, ↓reduceIte, Nat.mod_eq_of_lt hk1lt, hdiv1, hmod1]
      congr 1; ext; exact Nat.mod_eq_of_lt hq
    · have hreq : k % rad + 1 = rad := by omega
      rw [hreq, hexSidePt_end]
      have hk1 : k + 1 = (k / rad + 1) * rad := by
        have hdm := Nat.div_add_mod k rad
        calc k + 1 = rad * (k / rad) + (k % rad + 1) := by omega
          _ = rad * (k / rad) + rad := by rw [hreq]
          _ = (k / rad + 1) * rad := by ring
      unfold hexPt; simp only [hne, ↓reduceIte]
      by_cases hwrap : k + 1 = 6 * rad
      · have hq5 : k / rad = 5 := by
          have : (k / rad + 1) * rad = 6 * rad := hk1.symm.trans hwrap
          have : k / rad + 1 = 6 := Nat.eq_of_mul_eq_mul_right (by omega) this
          omega
        simp only [hwrap, Nat.mod_self, Nat.zero_div, Nat.zero_mod]
        congr 1; ext; simp [nextDir, side, hq5]
      · have hk1lt : k + 1 < 6 * rad := by omega
        have hdiv1 : (k + 1) / rad = k / rad + 1 := by
          rw [hk1]; exact Nat.mul_div_cancel _ (by omega)
        have hmod1 : (k + 1) % rad = 0 := by
          rw [hk1]; exact Nat.mul_mod_left _ _
        simp only [Nat.mod_eq_of_lt hk1lt, hdiv1, hmod1]
        congr 1
  rw [hk_eq, hk1_eq, hexSidePt_eq_rotN, hexSidePt_eq_rotN, ← rotN_ptSub]
  have hdiff : ptSub ((rad : ℤ) - ((k % rad + 1 : ℕ) : ℤ), ((k % rad + 1 : ℕ) : ℤ))
                     ((rad : ℤ) - ((k % rad : ℕ) : ℤ), ((k % rad : ℕ) : ℤ)) = triDir ⟨2, by omega⟩ := by
    simp only [ptSub, triDir, Nat.cast_add, Nat.cast_one, Prod.mk.injEq]
    constructor <;> ring
  rw [hdiff, rotN_triDir]

lemma hexPt_orange_link {q : ℕ} (hq : 12 ≤ q) :
    ptSub (hexPt q 5) (hexPt (q - 1) 5) = triDir ⟨0, by omega⟩ := by
  have hq0 : q ≠ 0 := by omega
  have hq1 : q - 1 ≠ 0 := by omega
  unfold hexPt
  simp only [hq0, hq1, ↓reduceIte, Nat.div_eq_of_lt (show 5 < q by omega),
    Nat.div_eq_of_lt (show 5 < q - 1 by omega), Nat.mod_eq_of_lt (show 5 < q by omega),
    Nat.mod_eq_of_lt (show 5 < q - 1 by omega)]
  simp only [hexSidePt_eq_rotN, Nat.zero_mod, rotN_zero, ptSub, triDir, Prod.mk.injEq]
  omega

/-- Contact identity (Appendix B.1):
    `c_d + p'(d + 3, q - r) = p(d, r) + e_d`, i.e., moving from site `r` on side `d` of tile `u`
    to site `q - r` on side `d + 3` of adjacent tile `v = u + e_d` is a single unit step `e_d`. -/
theorem contact_step_identity {q : ℕ} {u v : Point} (hab : triAdj u v) {r : ℕ} (hr : r ≤ q) :
    let d := triDirOf u v
    ptSub (ptAdd (tileOrigin q v) (hexSidePt q (oppDir d) (q - r)))
          (ptAdd (tileOrigin q u) (hexSidePt q d r)) = triDir d := by
  intro d
  have hv : ptSub v u = triDir d := triAdj_triDirOf hab
  have horg : ptSub (tileOrigin q v) (tileOrigin q u) = rotN d.val ((q : ℤ) + 1, (q : ℤ)) := by
    rw [← tileOrigin_ptSub, hv, tileOrigin_triDir]
  have h1 : hexSidePt q d r = rotN d.val ((q : ℤ) - (r : ℤ), (r : ℤ)) :=
    hexSidePt_eq_rotN q d r
  have h2 : hexSidePt q (oppDir d) (q - r) = rotN d.val (-(r : ℤ), -((q : ℤ) - (r : ℤ))) := by
    rw [hexSidePt_eq_rotN]
    have hopp : (oppDir d).val = (d.val + 3) % 6 := rfl
    rw [hopp, rotN_mod, rotN_add, rotN_three]
    have hcast : ((q - r : ℕ) : ℤ) = (q : ℤ) - (r : ℤ) := by omega
    rw [hcast]
    congr 1; simp only [ptScale, Prod.mk.injEq]; constructor <;> ring
  have hsplit : ptSub (ptAdd (tileOrigin q v) (hexSidePt q (oppDir d) (q - r)))
                      (ptAdd (tileOrigin q u) (hexSidePt q d r)) =
      ptAdd (ptSub (tileOrigin q v) (tileOrigin q u))
            (ptSub (hexSidePt q (oppDir d) (q - r)) (hexSidePt q d r)) := by
    rcases tileOrigin q v with ⟨vx, vy⟩; rcases tileOrigin q u with ⟨ux, uy⟩
    rcases hexSidePt q (oppDir d) (q - r) with ⟨ax, ay⟩; rcases hexSidePt q d r with ⟨bx, by'⟩
    simp only [ptSub, ptAdd, Prod.mk.injEq]; constructor <;> ring
  rw [hsplit, horg, h2, h1, ← rotN_ptSub, ← rotN_ptAdd]
  have hsum : ptAdd ((q : ℤ) + 1, (q : ℤ))
      (ptSub (-(r : ℤ), -((q : ℤ) - (r : ℤ))) ((q : ℤ) - (r : ℤ), (r : ℤ))) = (1, 0) := by
    simp only [ptAdd, ptSub, Prod.mk.injEq]; constructor <;> ring
  rw [hsum, rotN_e0]
  congr 1; ext; exact Nat.mod_eq_of_lt d.isLt

/-! ### Coarse Center List, Coarse Edge List & Canonical `{0, 1, 3}` Junction Frames -/

/-- The three classes of wires in the diamond-wire construction. -/
inductive WireKind
  | path     -- successive sites along an outer or inner path (length `L + 1`)
  | link     -- orange link between the two paths of a tile (length `L + 2h`)
  | contact  -- purple contact between facing outer sides of adjacent tiles (length `L + 3h`)
deriving DecidableEq, Repr

/-- Wire length `m` (number of diamonds) assigned to each wire kind, with `L = 8t + 2`. -/
def wireLen (t h : ℕ) : WireKind → ℕ
  | .path    => (8 * t + 2) + 1
  | .link    => (8 * t + 2) + 2 * h
  | .contact => (8 * t + 2) + 3 * h

/-- Number of extra 9-diamond blocks `j = m - L` in the middle of a wire. -/
def wireExtraBlocks (h : ℕ) : WireKind → ℕ
  | .path    => 1
  | .link    => 2 * h
  | .contact => 3 * h

lemma wireLen_eq (t h : ℕ) (k : WireKind) :
    wireLen t h k = (8 * t + 2) + wireExtraBlocks h k := by
  cases k <;> rfl

lemma wireExtraBlocks_le {t h : ℕ} (ht : 12 ≤ t) (hh : 3 * h ≤ t - 2) (k : WireKind) :
    wireExtraBlocks h k ≤ t - 2 := by
  cases k <;> simp [wireExtraBlocks] <;> omega

/-- A coarse edge between two center indices `u, v` with wire type `kind`. -/
structure CoarseEdge where
  u : ℕ
  v : ℕ
  kind : WireKind
deriving DecidableEq, Repr

/-- Outer path length `s = 6q - 5`. -/
def outerLen (q : ℕ) : ℕ := 6 * q - 5

/-- Inner path length `s - 1 = 6q - 6`. -/
def innerLen (q : ℕ) : ℕ := 6 * q - 6

/-- Total centers per tile `s + (s - 1) = 12q - 11`. -/
def tileSize (q : ℕ) : ℕ := 12 * q - 11

/-- Global index of outer-path vertex `i` (`i < 6q - 5`) in tile `vIdx`. -/
def outerIdx (q vIdx i : ℕ) : ℕ := vIdx * tileSize q + i

/-- Global index of inner-path vertex `j` (`j < 6q - 6`) in tile `vIdx`. -/
def innerIdx (q vIdx j : ℕ) : ℕ := vIdx * tileSize q + outerLen q + j

/-- Local coarse offset relative to the tile origin for local index `loc < tileSize q`. -/
def tileLocalOffset (q loc : ℕ) : Point :=
  if loc < outerLen q then
    hexPt q (5 + loc)
  else
    let j := loc - outerLen q
    hexPt (q - 1) ((5 + j) % (6 * (q - 1)))

/-- All `tileSize q` coarse centers of a tile centered at `org`. -/
def tileCenters (q : ℕ) (org : Point) : List Point :=
  (List.range (tileSize q)).map (fun loc => ptAdd org (tileLocalOffset q loc))

/-- All `|V| * (12q - 11)` coarse centers for source graph `G`. -/
def coarseCenters (G : SourceGraph) (q : ℕ) : List Point :=
  G.sites.flatMap (fun p => tileCenters q (tileOrigin q p))

/-- Internal coarse edges of tile `vIdx`: `6q - 6` outer path edges, `6q - 7` inner path edges,
    and `1` orange link. -/
def tileInternalEdges (q vIdx : ℕ) : List CoarseEdge :=
  ((List.range (outerLen q - 1)).map fun i =>
    ⟨outerIdx q vIdx i, outerIdx q vIdx (i + 1), .path⟩) ++
  ((List.range (innerLen q - 1)).map fun j =>
    ⟨innerIdx q vIdx j, innerIdx q vIdx (j + 1), .path⟩) ++
  [⟨innerIdx q vIdx 0, outerIdx q vIdx 0, .link⟩]

/-- The `k` contact coarse edges for source edge `(uIdx, vIdx, k)` with direction `d = triDirOf u v`. -/
def sourceEdgeContacts (G : SourceGraph) (q : ℕ) (e : ℕ × ℕ × ℕ) : List CoarseEdge :=
  let uPt := G.sites.getD e.1 (0, 0)
  let vPt := G.sites.getD e.2.1 (0, 0)
  let d := triDirOf uPt vPt
  let dOpp := oppDir d
  (List.range e.2.2).map fun idx =>
    let r := 6 + idx
    let iU := d.val * q + r - 5
    let iV := dOpp.val * q + (q - r) - 5
    ⟨outerIdx q e.1 iU, outerIdx q e.2.1 iV, .contact⟩

/-- Complete list of coarse edges (all tile-internal edges followed by all contact edges). -/
def coarseEdges (G : SourceGraph) (q : ℕ) : List CoarseEdge :=
  ((List.range G.sites.length).flatMap (tileInternalEdges q)) ++
  (G.edges.flatMap (sourceEdgeContacts G q))

/-- The canonical rotated `{0, 1, 3}` triple of directions at frame `r : Fin 6`:
    `[r, (r + 1) % 6, (r + 3) % 6]`. Ray `r` gets the tilted start; the other two get straight starts. -/
def tripleAt (r : Fin 6) : List (Fin 6) :=
  [r, nextDir r, oppDir r]

/-- Closed-form canonical junction orientation `r : Fin 6` for a center at local index `loc`
    in a tile of parameter `q ≥ 12`. Every incident coarse edge direction lies in `tripleAt r`. -/
def centerLocalRot (q loc : ℕ) : Fin 6 :=
  if loc < outerLen q then
    if loc = 0 then
      ⟨2, by omega⟩
    else
      let k := 5 + loc
      let side := (k / q) % 6
      if k % q = 0 then
        ⟨(side + 1) % 6, Nat.mod_lt _ (by omega)⟩
      else
        ⟨(side + 5) % 6, Nat.mod_lt _ (by omega)⟩
  else
    let j := loc - outerLen q
    if j = 0 then
      ⟨5, by omega⟩
    else
      let q' := q - 1
      let k := (5 + j) % (6 * q')
      let side := (k / q') % 6
      if k % q' = 0 then
        ⟨(side + 1) % 6, Nat.mod_lt _ (by omega)⟩
      else
        ⟨(side + 5) % 6, Nat.mod_lt _ (by omega)⟩

/-- Canonical junction orientation for global coarse center index `c`. -/
def centerRot (q c : ℕ) : Fin 6 :=
  centerLocalRot q (c % tileSize q)

/-! ### Coarse Layout Correctness Proofs (Appendix B.1) -/

lemma tileCenters_length (q : ℕ) (org : Point) :
    (tileCenters q org).length = tileSize q := by
  simp [tileCenters]

theorem coarseCenters_length (G : SourceGraph) (q : ℕ) :
    (coarseCenters G q).length = G.sites.length * (12 * q - 11) := by
  unfold coarseCenters
  rw [List.length_flatMap]
  have hmap : (G.sites.map fun p => (tileCenters q (tileOrigin q p)).length) =
      List.replicate G.sites.length (tileSize q) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp [tileCenters_length]
  rw [hmap, List.sum_replicate, smul_eq_mul, tileSize]

private lemma outerIdx_lt_centers (G : SourceGraph) {q vIdx i : ℕ}
    (hv : vIdx < G.sites.length) (hi : i < tileSize q) :
    outerIdx q vIdx i < (coarseCenters G q).length := by
  rw [coarseCenters_length]
  exact mul_add_lt_mul hv hi

private lemma innerIdx_lt_centers (G : SourceGraph) {q vIdx j : ℕ}
    (hv : vIdx < G.sites.length) (hj : outerLen q + j < tileSize q) :
    innerIdx q vIdx j < (coarseCenters G q).length := by
  rw [coarseCenters_length]
  unfold innerIdx
  rw [show vIdx * tileSize q + outerLen q + j = vIdx * tileSize q + (outerLen q + j) by omega]
  exact mul_add_lt_mul hv hj

private lemma outerIdx_le_of_lt {q uIdx vIdx iU iV : ℕ}
    (huv : uIdx < vIdx) (hiU : iU < tileSize q) :
    outerIdx q uIdx iU ≤ outerIdx q vIdx iV :=
  le_trans (le_of_lt (mul_add_lt_mul huv hiU)) (Nat.le_add_right _ _)

lemma tileLocalOffset_triDist {q : ℕ} (hq : 12 ≤ q) {loc : ℕ} :
    triDist (0, 0) (tileLocalOffset q loc) =
      if loc < outerLen q then (q : ℤ) else ((q - 1 : ℕ) : ℤ) := by
  unfold tileLocalOffset
  split_ifs with h
  · exact hexPt_triDist (by omega) _
  · exact hexPt_triDist (by omega) _

lemma tileLocalOffset_triDist_le {q : ℕ} (hq : 12 ≤ q) (loc : ℕ) :
    triDist (0, 0) (tileLocalOffset q loc) ≤ (q : ℤ) := by
  rw [tileLocalOffset_triDist hq]
  split_ifs <;> omega

lemma tileLocalOffset_inj {q : ℕ} (hq : 12 ≤ q) {l₁ l₂ : ℕ}
    (hl₁ : l₁ < tileSize q) (hl₂ : l₂ < tileSize q)
    (h : tileLocalOffset q l₁ = tileLocalOffset q l₂) : l₁ = l₂ := by
  have hd1 := tileLocalOffset_triDist hq (loc := l₁)
  have hd2 := tileLocalOffset_triDist hq (loc := l₂)
  rw [h] at hd1
  by_cases h1 : l₁ < outerLen q <;> by_cases h2 : l₂ < outerLen q
  · unfold tileLocalOffset at h
    simp only [h1, h2, ↓reduceIte] at h
    have hinj := hexPt_inj (by omega) (show 5 + l₁ < 6 * q by unfold outerLen at h1; omega)
      (show 5 + l₂ < 6 * q by unfold outerLen at h2; omega) h
    omega
  · simp only [h1, h2, ↓reduceIte] at hd1 hd2; omega
  · simp only [h1, h2, ↓reduceIte] at hd1 hd2; omega
  · unfold tileLocalOffset at h
    simp only [h1, h2, ↓reduceIte] at h
    have hm := hexPt_inj (show 1 ≤ q - 1 by omega)
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h
    have hj1 : l₁ - outerLen q < 6 * (q - 1) := by unfold tileSize outerLen at *; omega
    have hj2 : l₂ - outerLen q < 6 * (q - 1) := by unfold tileSize outerLen at *; omega
    have hmod_step : ∀ a m : ℕ, 5 < m → a < m →
        (5 + a) % m = if 5 + a < m then 5 + a else 5 + a - m := by
      intro a m h5 ha
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have hsub : 5 + a = 1 * m + (5 + a - m) := by omega
        conv_lhs => rw [hsub]
        exact mul_add_mod_right (by omega)
    have h1' := hmod_step (l₁ - outerLen q) (6 * (q - 1)) (by omega) hj1
    have h2' := hmod_step (l₂ - outerLen q) (6 * (q - 1)) (by omega) hj2
    rw [h1', h2'] at hm
    split_ifs at hm <;> omega

/-- Explicit formula for `coarseCenters[idx]` by tile index and local index. -/
lemma coarseCenters_getElem {G : SourceGraph} {q : ℕ} (hq : 12 ≤ q)
    {idx : ℕ} (hidx : idx < (coarseCenters G q).length) :
    have hv : idx / tileSize q < G.sites.length := by
      rw [coarseCenters_length] at hidx
      exact Nat.div_lt_of_lt_mul (by unfold tileSize; rw [Nat.mul_comm]; exact hidx)
    (coarseCenters G q)[idx] =
      ptAdd (tileOrigin q G.sites[idx / tileSize q]) (tileLocalOffset q (idx % tileSize q)) := by
  intro hv
  have hts : 0 < tileSize q := by unfold tileSize; omega
  have hgen : ∀ (sites : List Point) (k : ℕ)
      (hk : k < (sites.flatMap (fun p => tileCenters q (tileOrigin q p))).length)
      (hkv : k / tileSize q < sites.length),
      (sites.flatMap (fun p => tileCenters q (tileOrigin q p)))[k] =
        ptAdd (tileOrigin q sites[k / tileSize q]) (tileLocalOffset q (k % tileSize q)) := by
    intro sites
    induction sites with
    | nil => intro k _ hkv; simp at hkv
    | cons a t ih =>
        intro k hk hkv
        simp only [List.flatMap_cons]
        by_cases hlt : k < tileSize q
        · have hlt' : k < (tileCenters q (tileOrigin q a)).length := by
            simpa [tileCenters_length] using hlt
          rw [List.getElem_append_left hlt']
          have hdiv : k / tileSize q = 0 := Nat.div_eq_of_lt hlt
          have hmod : k % tileSize q = k := Nat.mod_eq_of_lt hlt
          simp [tileCenters, hdiv, hmod]
        · have hge : (tileCenters q (tileOrigin q a)).length ≤ k := by
            simpa [tileCenters_length] using Nat.le_of_not_lt hlt
          rw [List.getElem_append_right hge]
          simp only [tileCenters_length]
          have hk' : k - tileSize q < (t.flatMap (fun p => tileCenters q (tileOrigin q p))).length := by
            simp only [List.flatMap_cons, List.length_append, tileCenters_length] at hk
            omega
          have hdiv : k / tileSize q = (k - tileSize q) / tileSize q + 1 := by
            have h1 : k = (k - tileSize q) + tileSize q := by omega
            conv_lhs => rw [h1]
            rw [Nat.add_div_right _ hts]
          have hmod : k % tileSize q = (k - tileSize q) % tileSize q := by
            have h1 : k = (k - tileSize q) + tileSize q := by omega
            conv_lhs => rw [h1]
            rw [Nat.add_mod_right]
          have hkv' : (k - tileSize q) / tileSize q < t.length := by
            simp only [List.length_cons] at hkv; omega
          rw [ih (k - tileSize q) hk' hkv']
          simp only [hdiv, hmod, List.getElem_cons_succ]
  exact hgen G.sites idx hidx hv

/-- All `|V| * (12q - 11)` coarse centers across all tiles are pairwise distinct (`Nodup`). -/
theorem coarseCenters_nodup (G : SourceGraph) {q : ℕ} (hq : 12 ≤ q) :
    (coarseCenters G q).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
  simp only [Fin.mk.injEq]
  dsimp only at heq
  have hts : 0 < tileSize q := by unfold tileSize; omega
  have h1 := coarseCenters_getElem hq hi₁
  have h2 := coarseCenters_getElem hq hi₂
  dsimp only at h1 h2
  rw [h1, h2] at heq
  set v₁ := i₁ / tileSize q
  set v₂ := i₂ / tileSize q
  set l₁ := i₁ % tileSize q
  set l₂ := i₂ % tileSize q
  have hv₁ : v₁ < G.sites.length := by
    rw [coarseCenters_length] at hi₁
    exact Nat.div_lt_of_lt_mul (by unfold tileSize; rw [Nat.mul_comm]; exact hi₁)
  have hv₂ : v₂ < G.sites.length := by
    rw [coarseCenters_length] at hi₂
    exact Nat.div_lt_of_lt_mul (by unfold tileSize; rw [Nat.mul_comm]; exact hi₂)
  by_cases hv : v₁ = v₂
  · have horg : tileOrigin q G.sites[v₁] = tileOrigin q G.sites[v₂] := by simp [hv]
    rw [horg, ptAdd_left_inj] at heq
    have hl := tileLocalOffset_inj hq (Nat.mod_lt i₁ hts) (Nat.mod_lt i₂ hts) heq
    exact eq_of_div_mod_eq hv hl
  · have hpne : G.sites[v₁] ≠ G.sites[v₂] := by
      intro h
      have hinj := List.nodup_iff_injective_getElem.mp G.nodup
      have hfin : (⟨v₁, hv₁⟩ : Fin G.sites.length) = ⟨v₂, hv₂⟩ := hinj h
      exact hv (congrArg Fin.val hfin)
    have hO : 2 * (q : ℤ) + 1 ≤ triDist (tileOrigin q G.sites[v₁]) (tileOrigin q G.sites[v₂]) := by
      by_cases hadj : triAdj G.sites[v₁] G.sites[v₂]
      · rw [tileOrigin_triDist_adj q hadj]
      · have hna := tileOrigin_triDist_nonadj (show 1 ≤ q by omega) hpne hadj
        have hqZ : (12 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
        omega
    have hd1 : triDist (tileOrigin q G.sites[v₁])
        (ptAdd (tileOrigin q G.sites[v₁]) (tileLocalOffset q l₁)) ≤ (q : ℤ) := by
      have : triDist (tileOrigin q G.sites[v₁])
          (ptAdd (tileOrigin q G.sites[v₁]) (tileLocalOffset q l₁)) =
          triDist (0, 0) (tileLocalOffset q l₁) := by
        simpa using triDist_ptAdd (tileOrigin q G.sites[v₁]) (0, 0) (tileLocalOffset q l₁)
      rw [this]; exact tileLocalOffset_triDist_le hq l₁
    have hd2 : triDist (ptAdd (tileOrigin q G.sites[v₂]) (tileLocalOffset q l₂))
        (tileOrigin q G.sites[v₂]) ≤ (q : ℤ) := by
      rw [triDist_symm]
      have : triDist (tileOrigin q G.sites[v₂])
          (ptAdd (tileOrigin q G.sites[v₂]) (tileLocalOffset q l₂)) =
          triDist (0, 0) (tileLocalOffset q l₂) := by
        simpa using triDist_ptAdd (tileOrigin q G.sites[v₂]) (0, 0) (tileLocalOffset q l₂)
      rw [this]; exact tileLocalOffset_triDist_le hq l₂
    rw [← heq] at hd2
    have htri := triDist_triangle (tileOrigin q G.sites[v₁])
      (ptAdd (tileOrigin q G.sites[v₁]) (tileLocalOffset q l₁)) (tileOrigin q G.sites[v₂])
    linarith

lemma tileInternalEdges_length {q : ℕ} (hq : 12 ≤ q) (vIdx : ℕ) :
    (tileInternalEdges q vIdx).length = 12 * q - 12 := by
  unfold tileInternalEdges outerLen innerLen
  simp; omega

theorem coarseEdges_length (G : SourceGraph) {q : ℕ} (hq : 12 ≤ q) :
    (coarseEdges G q).length = G.sites.length * (12 * q - 12) + G.totalWeight := by
  unfold coarseEdges SourceGraph.totalWeight
  rw [List.length_append, List.length_flatMap, List.length_flatMap]
  congr 1
  · have hmap : ((List.range G.sites.length).map fun v => (tileInternalEdges q v).length) =
        List.replicate G.sites.length (12 * q - 12) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp [tileInternalEdges_length hq]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  · congr 1
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp [sourceEdgeContacts]

/-! ### Helper lemmas for `coarseEdges` validity, canonical orientations, simplicity & degree `≤ 3` -/

lemma mem_tripleAt_iff (r d : Fin 6) :
    d ∈ tripleAt r ↔ d.val = r.val ∨ d.val = (r.val + 1) % 6 ∨ d.val = (r.val + 3) % 6 := by
  unfold tripleAt nextDir oppDir
  simp [Fin.ext_iff]

/-- Every coarse edge connects valid distinct centers by a unit step of the triangular lattice,
    and its forward and backward directions fit the canonical `{0, 1, 3}` frames at both ends! -/
theorem coarseEdges_valid (G : SourceGraph) {q : ℕ} (hq : 12 + G.maxWeight ≤ q) :
    ∀ e ∈ coarseEdges G q,
      ∃ (hu : e.u < (coarseCenters G q).length) (hv : e.v < (coarseCenters G q).length),
        e.u ≠ e.v ∧
        triAdj (coarseCenters G q)[e.u] (coarseCenters G q)[e.v] ∧
        triDirOf (coarseCenters G q)[e.u] (coarseCenters G q)[e.v] ∈ tripleAt (centerRot q e.u) ∧
        oppDir (triDirOf (coarseCenters G q)[e.u] (coarseCenters G q)[e.v]) ∈
          tripleAt (centerRot q e.v) := by
  have hq12 : 12 ≤ q := by omega
  have hts : 0 < tileSize q := by unfold tileSize; omega
  intro e he
  unfold coarseEdges at he
  rw [List.mem_append] at he
  rcases he with he | he
  · -- Tile-internal edge
    rw [List.mem_flatMap] at he
    rcases he with ⟨vIdx, hvMem, he⟩
    rw [List.mem_range] at hvMem
    unfold tileInternalEdges at he
    rw [List.mem_append, List.mem_append] at he
    rcases he with (he | he) | he
    · -- Outer path edge `(outerIdx q vIdx i, outerIdx q vIdx (i + 1))`
      rw [List.mem_map] at he
      rcases he with ⟨i, hiMem, rfl⟩
      rw [List.mem_range] at hiMem
      have hi1 : i < outerLen q := by unfold outerLen at *; omega
      have hi2 : i + 1 < outerLen q := by unfold outerLen at *; omega
      have hloc1 : i < tileSize q := by unfold tileSize outerLen at *; omega
      have hloc2 : i + 1 < tileSize q := by unfold tileSize outerLen at *; omega
      have hu : outerIdx q vIdx i < (coarseCenters G q).length := outerIdx_lt_centers G hvMem hloc1
      have hv : outerIdx q vIdx (i + 1) < (coarseCenters G q).length := outerIdx_lt_centers G hvMem hloc2
      refine ⟨hu, hv, by dsimp only; unfold outerIdx; omega, ?_⟩
      dsimp only
      have hdiv1 : outerIdx q vIdx i / tileSize q = vIdx := mul_add_div_right hloc1
      have hmod1 : outerIdx q vIdx i % tileSize q = i := mul_add_mod_right hloc1
      have hdiv2 : outerIdx q vIdx (i + 1) / tileSize q = vIdx := mul_add_div_right hloc2
      have hmod2 : outerIdx q vIdx (i + 1) % tileSize q = i + 1 := mul_add_mod_right hloc2
      rw [coarseCenters_getElem hq12 hu, coarseCenters_getElem hq12 hv]
      simp only [hdiv1, hmod1, hdiv2, hmod2, tileLocalOffset, hi1, hi2, ↓reduceIte]
      have hstep := hexPt_step (by omega : 1 ≤ q) (show 5 + i < 6 * q by unfold outerLen at hi2; omega)
      have hmod_lt : (5 + i + 1) % (6 * q) = 5 + (i + 1) := by
        rw [Nat.mod_eq_of_lt (by unfold outerLen at hi2; omega)]; omega
      rw [hmod_lt] at hstep
      set dir : Fin 6 := ⟨((5 + i) / q + 2) % 6, Nat.mod_lt _ (by omega)⟩
      have hpt : ptAdd (tileOrigin q G.sites[vIdx]) (hexPt q (5 + (i + 1))) =
          ptAdd (ptAdd (tileOrigin q G.sites[vIdx]) (hexPt q (5 + i))) (triDir dir) := by
        rw [← hstep, ptAdd_assoc, ptAdd_ptSub]
      rw [hpt]
      refine ⟨triAdj_ptAdd_triDir _ _, ?_, ?_⟩
      · rw [triDirOf_ptAdd, centerRot, hmod1, mem_tripleAt_iff]
        unfold centerLocalRot; simp only [hi1, ↓reduceIte]
        have hqdiv : (5 + i) / q < 6 := Nat.div_lt_of_lt_mul (by unfold outerLen at hi2; omega)
        split_ifs with hi0 hrem
        · subst hi0
          have : (5 + 0) / q = 0 := Nat.div_eq_of_lt (by omega)
          simp [dir, this]
        · dsimp only [dir]; omega
        · dsimp only [dir]; omega
      · rw [triDirOf_ptAdd, centerRot, hmod2, mem_tripleAt_iff]
        unfold centerLocalRot; simp only [hi2, ↓reduceIte]
        have hne0 : ¬(i + 1 = 0) := by omega
        simp only [hne0, ↓reduceIte]
        have hqdiv : (5 + i) / q < 6 := Nat.div_lt_of_lt_mul (by unfold outerLen at hi2; omega)
        have h5eq : 5 + (i + 1) = (5 + i) + 1 := by omega
        split_ifs with hrem
        · have hd : (5 + (i + 1)) / q = (5 + i) / q + 1 := by
            rw [h5eq] at hrem ⊢
            exact div_succ_of_mod_succ_eq_zero (by omega) hrem
          dsimp only [oppDir, dir]; rw [hd]; omega
        · have hd : (5 + (i + 1)) / q = (5 + i) / q := by
            rw [h5eq] at hrem ⊢
            exact div_succ_of_mod_succ_ne_zero (by omega) hrem
          dsimp only [oppDir, dir]; rw [hd]; omega
    · -- Inner path edge `(innerIdx q vIdx j, innerIdx q vIdx (j + 1))`
      rw [List.mem_map] at he
      rcases he with ⟨j, hjMem, rfl⟩
      rw [List.mem_range] at hjMem
      have hj1 : j < innerLen q := by unfold innerLen at *; omega
      have hj2 : j + 1 < innerLen q := by unfold innerLen at *; omega
      have hloc1 : outerLen q + j < tileSize q := by unfold tileSize outerLen innerLen at *; omega
      have hloc2 : outerLen q + (j + 1) < tileSize q := by unfold tileSize outerLen innerLen at *; omega
      have hu : innerIdx q vIdx j < (coarseCenters G q).length := innerIdx_lt_centers G hvMem hloc1
      have hv : innerIdx q vIdx (j + 1) < (coarseCenters G q).length := innerIdx_lt_centers G hvMem hloc2
      refine ⟨hu, hv, by dsimp only; unfold innerIdx; omega, ?_⟩
      dsimp only
      have hdiv1 : innerIdx q vIdx j / tileSize q = vIdx := by
        unfold innerIdx
        rw [show vIdx * tileSize q + outerLen q + j = vIdx * tileSize q + (outerLen q + j) by omega]
        exact mul_add_div_right hloc1
      have hmod1 : innerIdx q vIdx j % tileSize q = outerLen q + j := by
        unfold innerIdx
        rw [show vIdx * tileSize q + outerLen q + j = vIdx * tileSize q + (outerLen q + j) by omega]
        exact mul_add_mod_right hloc1
      have hdiv2 : innerIdx q vIdx (j + 1) / tileSize q = vIdx := by
        unfold innerIdx
        rw [show vIdx * tileSize q + outerLen q + (j + 1) = vIdx * tileSize q + (outerLen q + (j + 1)) by omega]
        exact mul_add_div_right hloc2
      have hmod2 : innerIdx q vIdx (j + 1) % tileSize q = outerLen q + (j + 1) := by
        unfold innerIdx
        rw [show vIdx * tileSize q + outerLen q + (j + 1) = vIdx * tileSize q + (outerLen q + (j + 1)) by omega]
        exact mul_add_mod_right hloc2
      have hnot1 : ¬(outerLen q + j < outerLen q) := by omega
      have hnot2 : ¬(outerLen q + (j + 1) < outerLen q) := by omega
      rw [coarseCenters_getElem hq12 hu, coarseCenters_getElem hq12 hv]
      simp only [hdiv1, hmod1, hdiv2, hmod2, tileLocalOffset, hnot1, hnot2, ↓reduceIte,
        Nat.add_sub_cancel_left]
      set q' := q - 1
      set k1 := (5 + j) % (6 * q')
      have hk1lt : k1 < 6 * q' := Nat.mod_lt _ (by omega)
      have hstep := hexPt_step (show 1 ≤ q' by omega) hk1lt
      have hk2_eq : (k1 + 1) % (6 * q') = (5 + (j + 1)) % (6 * q') := by
        dsimp only [k1]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [hk2_eq] at hstep
      set dir : Fin 6 := ⟨(k1 / q' + 2) % 6, Nat.mod_lt _ (by omega)⟩
      have hpt : ptAdd (tileOrigin q G.sites[vIdx]) (hexPt q' ((5 + (j + 1)) % (6 * q'))) =
          ptAdd (ptAdd (tileOrigin q G.sites[vIdx]) (hexPt q' k1)) (triDir dir) := by
        rw [← hstep, ptAdd_assoc, ptAdd_ptSub]
      rw [hpt]
      refine ⟨triAdj_ptAdd_triDir _ _, ?_, ?_⟩
      · rw [triDirOf_ptAdd, centerRot, hmod1, mem_tripleAt_iff]
        unfold centerLocalRot; simp only [hnot1, ↓reduceIte, Nat.add_sub_cancel_left]
        have hqdiv : k1 / q' < 6 := Nat.div_lt_of_lt_mul (by omega)
        split_ifs with hj0 hrem
        · subst hj0
          have hk15 : k1 = 5 := Nat.mod_eq_of_lt (by omega)
          have h5d : 5 / q' = 0 := Nat.div_eq_of_lt (by omega)
          dsimp only [dir]; rw [hk15, h5d]; omega
        · change dir.val = ((k1 / q') % 6 + 1) % 6 ∨
                 dir.val = (((k1 / q') % 6 + 1) % 6 + 1) % 6 ∨
                 dir.val = (((k1 / q') % 6 + 1) % 6 + 3) % 6
          dsimp only [dir]; omega
        · change dir.val = ((k1 / q') % 6 + 5) % 6 ∨
                 dir.val = (((k1 / q') % 6 + 5) % 6 + 1) % 6 ∨
                 dir.val = (((k1 / q') % 6 + 5) % 6 + 3) % 6
          dsimp only [dir]; omega
      · rw [triDirOf_ptAdd, centerRot, hmod2, mem_tripleAt_iff]
        unfold centerLocalRot; simp only [hnot2, ↓reduceIte, Nat.add_sub_cancel_left]
        have hne0 : ¬(j + 1 = 0) := by omega
        simp only [hne0, ↓reduceIte]
        set k2 := (5 + (j + 1)) % (6 * q')
        have hk2_rel : k2 = (k1 + 1) % (6 * q') := hk2_eq.symm
        split_ifs with hrem
        · have hd : (k2 / q') % 6 = (k1 / q' + 1) % 6 := by
            by_cases hwrap : k1 + 1 = 6 * q'
            · have hk20 : k2 = 0 := by rw [hk2_rel, hwrap, Nat.mod_self]
              have hk1d : k1 / q' = 5 := by
                have hdm := Nat.div_add_mod k1 q'
                have hlt := Nat.mod_lt k1 (show 0 < q' by omega)
                have hqlt : k1 / q' < 6 := Nat.div_lt_of_lt_mul (by omega)
                have hge5 : ¬(k1 / q' < 5) := by
                  intro hlt5
                  have hmul := mul_add_lt_mul hlt5 hlt
                  have h1 : k1 < 5 * q' := by linarith
                  omega
                omega
              rw [hk20, hk1d, Nat.zero_div]
            · have hk2eq : k2 = k1 + 1 := by rw [hk2_rel, Nat.mod_eq_of_lt (by omega)]
              have hrem' : (k1 + 1) % q' = 0 := by rw [← hk2eq]; exact hrem
              have hd' : (k1 + 1) / q' = k1 / q' + 1 :=
                div_succ_of_mod_succ_eq_zero (by omega) hrem'
              rw [hk2eq, hd']
          change (oppDir dir).val = ((k2 / q') % 6 + 1) % 6 ∨
                 (oppDir dir).val = (((k2 / q') % 6 + 1) % 6 + 1) % 6 ∨
                 (oppDir dir).val = (((k2 / q') % 6 + 1) % 6 + 3) % 6
          rw [hd]; dsimp only [oppDir, dir]; omega
        · have hnowrap : k1 + 1 < 6 * q' := by
            by_contra hc
            have hwrap : k1 + 1 = 6 * q' := by omega
            have hk20 : k2 = 0 := by rw [hk2_rel, hwrap, Nat.mod_self]
            exact hrem (by change k2 % q' = 0; rw [hk20, Nat.zero_mod])
          have hk2eq : k2 = k1 + 1 := by rw [hk2_rel, Nat.mod_eq_of_lt hnowrap]
          have hrem' : (k1 + 1) % q' ≠ 0 := by rw [← hk2eq]; exact hrem
          have hd : k2 / q' = k1 / q' := by
            rw [hk2eq]; exact div_succ_of_mod_succ_ne_zero (by omega) hrem'
          change (oppDir dir).val = ((k2 / q') % 6 + 5) % 6 ∨
                 (oppDir dir).val = (((k2 / q') % 6 + 5) % 6 + 1) % 6 ∨
                 (oppDir dir).val = (((k2 / q') % 6 + 5) % 6 + 3) % 6
          rw [hd]; dsimp only [oppDir, dir]; omega
    · -- Orange link `(innerIdx q vIdx 0, outerIdx q vIdx 0)`
      simp only [List.mem_singleton] at he
      subst he
      have hloc_in : outerLen q < tileSize q := by unfold tileSize outerLen; omega
      have hu : innerIdx q vIdx 0 < (coarseCenters G q).length :=
        innerIdx_lt_centers G hvMem (by omega)
      have hv : outerIdx q vIdx 0 < (coarseCenters G q).length :=
        outerIdx_lt_centers G hvMem hts
      refine ⟨hu, hv, by dsimp only; unfold innerIdx outerIdx outerLen; omega, ?_⟩
      dsimp only
      have hdiv1 : innerIdx q vIdx 0 / tileSize q = vIdx := by
        unfold innerIdx; simp only [Nat.add_zero]; exact mul_add_div_right hloc_in
      have hmod1 : innerIdx q vIdx 0 % tileSize q = outerLen q := by
        unfold innerIdx; simp only [Nat.add_zero]; exact mul_add_mod_right hloc_in
      have hdiv2 : outerIdx q vIdx 0 / tileSize q = vIdx := mul_add_div_right hts
      have hmod2 : outerIdx q vIdx 0 % tileSize q = 0 := mul_add_mod_right hts
      rw [coarseCenters_getElem hq12 hu, coarseCenters_getElem hq12 hv]
      have hout0 : 0 < outerLen q := by unfold outerLen; omega
      have hnot_in : ¬(outerLen q < outerLen q) := by omega
      simp only [hdiv1, hmod1, hdiv2, hmod2, tileLocalOffset, hout0, hnot_in, ↓reduceIte,
        Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt (show 5 < 6 * (q - 1) by omega)]
      have hlink := hexPt_orange_link hq12
      have hpt : ptAdd (tileOrigin q G.sites[vIdx]) (hexPt q 5) =
          ptAdd (ptAdd (tileOrigin q G.sites[vIdx]) (hexPt (q - 1) 5)) (triDir ⟨0, by omega⟩) := by
        rw [← hlink, ptAdd_assoc, ptAdd_ptSub]
      rw [hpt]
      refine ⟨triAdj_ptAdd_triDir _ _, ?_, ?_⟩
      · rw [triDirOf_ptAdd, centerRot, hmod1, mem_tripleAt_iff]
        unfold centerLocalRot; simp
      · rw [triDirOf_ptAdd, centerRot, hmod2, mem_tripleAt_iff]
        unfold centerLocalRot; simp [hout0, oppDir]
  · -- Contact edge from `G.edges`
    rw [List.mem_flatMap] at he
    rcases he with ⟨se, hseMem, he⟩
    rcases se with ⟨uIdx, vIdx, k⟩
    have ⟨huv, hvLen, hk1, hadj_uv⟩ := G.edges_valid (uIdx, vIdx, k) hseMem
    dsimp only at huv hvLen hk1 hadj_uv
    have huLen : uIdx < G.sites.length := by omega
    have hadj : triAdj G.sites[uIdx] G.sites[vIdx] := hadj_uv huLen hvLen
    have hkMax : k ≤ G.maxWeight := G.le_maxWeight hseMem
    unfold sourceEdgeContacts at he
    rw [List.mem_map] at he
    rcases he with ⟨t, htMem, rfl⟩
    rw [List.mem_range] at htMem
    dsimp only at htMem ⊢
    have hgetU : G.sites.getD uIdx (0, 0) = G.sites[uIdx] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem huLen]
    have hgetV : G.sites.getD vIdx (0, 0) = G.sites[vIdx] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvLen]
    simp only [hgetU, hgetV]
    set d := triDirOf G.sites[uIdx] G.sites[vIdx]
    set dOpp := oppDir d
    set r := 6 + t
    have hr_lo : 6 ≤ r := by omega
    have hr_hi : r ≤ q - 6 := by omega
    have h_dq_r : d.val * q + r < 6 * q := mul_add_lt_mul d.isLt (by omega)
    have h_doq_qr : dOpp.val * q + (q - r) < 6 * q := mul_add_lt_mul dOpp.isLt (by omega)
    set iU := d.val * q + r - 5
    set iV := dOpp.val * q + (q - r) - 5
    have hiU_out : iU < outerLen q := by unfold outerLen; omega
    have hiV_out : iV < outerLen q := by unfold outerLen; omega
    have hiU_ts : iU < tileSize q := by unfold tileSize outerLen at *; omega
    have hiV_ts : iV < tileSize q := by unfold tileSize outerLen at *; omega
    have hu : outerIdx q uIdx iU < (coarseCenters G q).length := outerIdx_lt_centers G huLen hiU_ts
    have hv : outerIdx q vIdx iV < (coarseCenters G q).length := outerIdx_lt_centers G hvLen hiV_ts
    have hdivU : outerIdx q uIdx iU / tileSize q = uIdx := mul_add_div_right hiU_ts
    have hmodU : outerIdx q uIdx iU % tileSize q = iU := mul_add_mod_right hiU_ts
    have hdivV : outerIdx q vIdx iV / tileSize q = vIdx := mul_add_div_right hiV_ts
    have hmodV : outerIdx q vIdx iV % tileSize q = iV := mul_add_mod_right hiV_ts
    have hne : outerIdx q uIdx iU ≠ outerIdx q vIdx iV := by
      intro heq
      have := congrArg (· / tileSize q) heq
      rw [hdivU, hdivV] at this
      omega
    refine ⟨hu, hv, hne, ?_⟩
    rw [coarseCenters_getElem hq12 hu, coarseCenters_getElem hq12 hv]
    simp only [hdivU, hmodU, hdivV, hmodV, tileLocalOffset, hiU_out, hiV_out, ↓reduceIte]
    have h5U : 5 + iU = d.val * q + r := by omega
    have h5V : 5 + iV = dOpp.val * q + (q - r) := by omega
    have hhexU : hexPt q (5 + iU) = hexSidePt q d r := by
      rw [h5U]; unfold hexPt
      have hqne : q ≠ 0 := by omega
      simp only [hqne, ↓reduceIte, mul_add_div_right (show r < q by omega),
        mul_add_mod_right (show r < q by omega)]
      congr 1; ext; exact Nat.mod_eq_of_lt d.isLt
    have hhexV : hexPt q (5 + iV) = hexSidePt q dOpp (q - r) := by
      rw [h5V]; unfold hexPt
      have hqne : q ≠ 0 := by omega
      simp only [hqne, ↓reduceIte, mul_add_div_right (show q - r < q by omega),
        mul_add_mod_right (show q - r < q by omega)]
      congr 1; ext; exact Nat.mod_eq_of_lt dOpp.isLt
    rw [hhexU, hhexV]
    have hstep := contact_step_identity hadj (show r ≤ q by omega)
    dsimp only at hstep
    have hpt : ptAdd (tileOrigin q G.sites[vIdx]) (hexSidePt q dOpp (q - r)) =
        ptAdd (ptAdd (tileOrigin q G.sites[uIdx]) (hexSidePt q d r)) (triDir d) := by
      rw [← hstep, ptAdd_ptSub]
    rw [hpt]
    refine ⟨triAdj_ptAdd_triDir _ _, ?_, ?_⟩
    · rw [triDirOf_ptAdd, centerRot, hmodU, mem_tripleAt_iff]
      unfold centerLocalRot
      have hiUne0 : iU ≠ 0 := by omega
      simp only [hiU_out, hiUne0, ↓reduceIte, h5U, mul_add_div_right (show r < q by omega),
        mul_add_mod_right (show r < q by omega)]
      have hrne0 : r ≠ 0 := by omega
      simp only [hrne0, ↓reduceIte]
      have hdlt := d.isLt
      have hdm : d.val % 6 = d.val := Nat.mod_eq_of_lt hdlt
      change d.val = (d.val % 6 + 5) % 6 ∨ d.val = ((d.val % 6 + 5) % 6 + 1) % 6 ∨
             d.val = ((d.val % 6 + 5) % 6 + 3) % 6
      rw [hdm]; omega
    · rw [triDirOf_ptAdd, centerRot, hmodV, mem_tripleAt_iff]
      unfold centerLocalRot
      have hiVne0 : iV ≠ 0 := by omega
      simp only [hiV_out, hiVne0, ↓reduceIte, h5V, mul_add_div_right (show q - r < q by omega),
        mul_add_mod_right (show q - r < q by omega)]
      have hqrne0 : q - r ≠ 0 := by omega
      simp only [hqrne0, ↓reduceIte]
      have hdolt := dOpp.isLt
      have hdom : dOpp.val % 6 = dOpp.val := Nat.mod_eq_of_lt hdolt
      change dOpp.val = (dOpp.val % 6 + 5) % 6 ∨ dOpp.val = ((dOpp.val % 6 + 5) % 6 + 1) % 6 ∨
             dOpp.val = ((dOpp.val % 6 + 5) % 6 + 3) % 6
      rw [hdom]; omega

/-- Canonical unordered pair `{min u v, max u v}` of a coarse edge. -/
def CoarseEdge.unorderedPair (e : CoarseEdge) : ℕ × ℕ :=
  (min e.u e.v, max e.u e.v)

/-- No two distinct entries of `coarseEdges G q` share the same unordered endpoint pair `{u, v}`. -/
theorem coarseEdges_unordered_nodup (G : SourceGraph) {q : ℕ} (hq : 12 + G.maxWeight ≤ q) :
    ((coarseEdges G q).map CoarseEdge.unorderedPair).Nodup := by
  have hq12 : 12 ≤ q := by omega
  have hts : 0 < tileSize q := by unfold tileSize; omega
  have h_in_div : ∀ v j, outerLen q + j < tileSize q → innerIdx q v j / tileSize q = v := by
    intro v j hj; unfold innerIdx
    rw [show v * tileSize q + outerLen q + j = v * tileSize q + (outerLen q + j) by omega]
    exact mul_add_div_right hj
  have h_internal_same : ∀ vIdx, vIdx < G.sites.length →
      ∀ p ∈ (tileInternalEdges q vIdx).map CoarseEdge.unorderedPair,
        p.1 / tileSize q = vIdx ∧ p.2 / tileSize q = vIdx := by
    intro vIdx _ p hp
    rw [List.mem_map] at hp; rcases hp with ⟨e, he, rfl⟩
    unfold tileInternalEdges at he
    rw [List.mem_append, List.mem_append] at he
    rcases he with (he | he) | he
    · rw [List.mem_map] at he; rcases he with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      have h1 : i < tileSize q := by unfold tileSize outerLen at *; omega
      have h2 : i + 1 < tileSize q := by unfold tileSize outerLen at *; omega
      have hle : outerIdx q vIdx i ≤ outerIdx q vIdx (i + 1) := by unfold outerIdx; omega
      simp only [CoarseEdge.unorderedPair, min_eq_left hle, max_eq_right hle]
      exact ⟨mul_add_div_right h1, mul_add_div_right h2⟩
    · rw [List.mem_map] at he; rcases he with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      have h1 : outerLen q + j < tileSize q := by unfold tileSize outerLen innerLen at *; omega
      have h2 : outerLen q + (j + 1) < tileSize q := by unfold tileSize outerLen innerLen at *; omega
      have hle : innerIdx q vIdx j ≤ innerIdx q vIdx (j + 1) := by unfold innerIdx; omega
      simp only [CoarseEdge.unorderedPair, min_eq_left hle, max_eq_right hle]
      exact ⟨h_in_div vIdx j h1, h_in_div vIdx (j + 1) h2⟩
    · simp only [List.mem_singleton] at he; subst he
      have hle : outerIdx q vIdx 0 ≤ innerIdx q vIdx 0 := by unfold outerIdx innerIdx; omega
      simp only [CoarseEdge.unorderedPair, min_eq_right hle, max_eq_left hle]
      exact ⟨mul_add_div_right hts, h_in_div vIdx 0 (by unfold tileSize outerLen; omega)⟩
  have h_contact_tiles : ∀ se ∈ G.edges, ∀ p ∈ (sourceEdgeContacts G q se).map CoarseEdge.unorderedPair,
      p.1 / tileSize q = se.1 ∧ p.2 / tileSize q = se.2.1 ∧ se.1 < se.2.1 := by
    intro se hse p hp
    rcases se with ⟨uIdx, vIdx, k⟩
    have ⟨huv, hvLen, _, _⟩ := G.edges_valid (uIdx, vIdx, k) hse
    dsimp only at huv hvLen
    have hkMax : k ≤ G.maxWeight := G.le_maxWeight hse
    rw [List.mem_map] at hp; rcases hp with ⟨e, he, rfl⟩
    unfold sourceEdgeContacts at he
    rw [List.mem_map] at he; rcases he with ⟨t, ht, rfl⟩
    rw [List.mem_range] at ht
    dsimp only at ht ⊢
    set d := triDirOf (G.sites.getD uIdx (0, 0)) (G.sites.getD vIdx (0, 0))
    set dOpp := oppDir d
    set iU := d.val * q + (6 + t) - 5
    set iV := dOpp.val * q + (q - (6 + t)) - 5
    have hiU_6 : d.val * q + (6 + t) < 6 * q := mul_add_lt_mul d.isLt (by omega)
    have hiV_6 : dOpp.val * q + (q - (6 + t)) < 6 * q := mul_add_lt_mul dOpp.isLt (by omega)
    have hiU : iU < tileSize q := by unfold tileSize; omega
    have hiV : iV < tileSize q := by unfold tileSize; omega
    have hle : outerIdx q uIdx iU ≤ outerIdx q vIdx iV := outerIdx_le_of_lt huv hiU
    simp only [CoarseEdge.unorderedPair, min_eq_left hle, max_eq_right hle]
    exact ⟨mul_add_div_right hiU, mul_add_div_right hiV, huv⟩
  unfold coarseEdges
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Internal edges across tiles are `Nodup`.
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro vIdx hvIdx
      rw [List.mem_range] at hvIdx
      unfold tileInternalEdges
      rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append]
      have h_outer_nd : (((List.range (outerLen q - 1)).map fun i =>
          (⟨outerIdx q vIdx i, outerIdx q vIdx (i + 1), .path⟩ : CoarseEdge)).map
          CoarseEdge.unorderedPair).Nodup := by
        rw [List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
        intro i₁ hi₁ i₂ hi₂ heq
        have hfst := congrArg Prod.fst heq
        simp only [Function.comp_apply, CoarseEdge.unorderedPair, outerIdx] at hfst
        omega
      have h_inner_nd : (((List.range (innerLen q - 1)).map fun j =>
          (⟨innerIdx q vIdx j, innerIdx q vIdx (j + 1), .path⟩ : CoarseEdge)).map
          CoarseEdge.unorderedPair).Nodup := by
        rw [List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
        intro j₁ hj₁ j₂ hj₂ heq
        have hfst := congrArg Prod.fst heq
        simp only [Function.comp_apply, CoarseEdge.unorderedPair, innerIdx] at hfst
        omega
      refine ⟨⟨h_outer_nd, h_inner_nd, ?_⟩, List.nodup_singleton _, ?_⟩
      · intro p₁ hp1 p₂ hp2 heq
        subst heq
        simp only [List.mem_map, List.mem_range] at hp1 hp2
        rcases hp1 with ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        rcases hp2 with ⟨_, ⟨j, hj, rfl⟩, heq⟩
        simp only [CoarseEdge.unorderedPair, Prod.mk.injEq, outerIdx, innerIdx] at heq
        omega
      · intro p₁ hp1 p₂ hp2 heq
        subst heq
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hp2
        subst hp2
        rw [List.mem_append] at hp1
        rcases hp1 with hp1 | hp1
        · simp only [List.mem_map, List.mem_range] at hp1
          rcases hp1 with ⟨_, ⟨i, hi, rfl⟩, heq⟩
          simp only [CoarseEdge.unorderedPair, Prod.mk.injEq, outerIdx, innerIdx, outerLen] at heq
          omega
        · simp only [List.mem_map, List.mem_range] at hp1
          rcases hp1 with ⟨_, ⟨j, hj, rfl⟩, heq⟩
          simp only [CoarseEdge.unorderedPair, Prod.mk.injEq, outerIdx, innerIdx, outerLen] at heq
          omega
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro v₁ v₂ hv₁ hv₂ hne
      rw [List.mem_range] at hv₁ hv₂
      intro p hp₁ hp₂
      have h1 := (h_internal_same v₁ hv₁ p hp₁).1
      have h2 := (h_internal_same v₂ hv₂ p hp₂).1
      exact hne (h1.symm.trans h2)
  · -- (2) Contact edges across source edges are `Nodup`.
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro se hse
      rcases se with ⟨uIdx, vIdx, k⟩
      have ⟨huv, _, _, _⟩ := G.edges_valid (uIdx, vIdx, k) hse
      dsimp only at huv
      have hkMax : k ≤ G.maxWeight := G.le_maxWeight hse
      unfold sourceEdgeContacts
      rw [List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
      intro t₁ ht₁ t₂ ht₂ heq
      rw [List.mem_range] at ht₁ ht₂
      dsimp only at ht₁ ht₂ heq
      set d := triDirOf (G.sites.getD uIdx (0, 0)) (G.sites.getD vIdx (0, 0))
      set dOpp := oppDir d
      have hiU1 : d.val * q + (6 + t₁) - 5 < tileSize q := by
        have := mul_add_lt_mul d.isLt (show 6 + t₁ < q by omega); unfold tileSize; omega
      have hiU2 : d.val * q + (6 + t₂) - 5 < tileSize q := by
        have := mul_add_lt_mul d.isLt (show 6 + t₂ < q by omega); unfold tileSize; omega
      have hle1 : outerIdx q uIdx (d.val * q + (6 + t₁) - 5) ≤
          outerIdx q vIdx (dOpp.val * q + (q - (6 + t₁)) - 5) := outerIdx_le_of_lt huv hiU1
      have hle2 : outerIdx q uIdx (d.val * q + (6 + t₂) - 5) ≤
          outerIdx q vIdx (dOpp.val * q + (q - (6 + t₂)) - 5) := outerIdx_le_of_lt huv hiU2
      have h1 : outerIdx q uIdx (d.val * q + (6 + t₁) - 5) =
          outerIdx q uIdx (d.val * q + (6 + t₂) - 5) := by
        have hfst := congrArg Prod.fst heq
        simpa [CoarseEdge.unorderedPair, min_eq_left hle1, min_eq_left hle2] using hfst
      unfold outerIdx at h1
      omega
    · have hpw : G.edges.Pairwise (fun e₁ e₂ => (e₁.1, e₁.2.1) ≠ (e₂.1, e₂.2.1)) :=
        List.pairwise_map.mp G.edges_nodup
      refine List.Pairwise.imp_of_mem ?_ hpw
      intro e₁ e₂ he₁ he₂ hne p hp₁ hp₂
      have h1 := h_contact_tiles e₁ he₁ p hp₁
      have h2 := h_contact_tiles e₂ he₂ p hp₂
      apply hne
      exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.1.symm.trans h2.2.1)
  · -- (3) Disjointness between internal edges and contact edges!
    intro p₁ hp1 p₂ hp2 heq
    subst heq
    rw [List.map_flatMap, List.mem_flatMap] at hp1 hp2
    rcases hp1 with ⟨vIdx, hvMem, hp1⟩
    rcases hp2 with ⟨se, hseMem, hp2⟩
    rw [List.mem_range] at hvMem
    have h1 := h_internal_same vIdx hvMem p₁ hp1
    have h2 := h_contact_tiles se hseMem p₁ hp2
    omega

/-- Coarse degree bound: every center `c` is incident to at most `3` edges in `coarseEdges G q`,
    and all incident coarse directions lie in the rotated `{0, 1, 3}` triple `tripleAt (centerRot q c)`. -/
theorem coarse_degree_le_three (G : SourceGraph) {q : ℕ} (hq : 12 + G.maxWeight ≤ q)
    (c : ℕ) :
    (Finset.univ.filter fun eIdx : Fin (coarseEdges G q).length =>
      (coarseEdges G q)[eIdx].u = c ∨ (coarseEdges G q)[eIdx].v = c).card ≤ 3 := by
  have hq12 : 12 ≤ q := by omega
  let dirOf : Fin (coarseEdges G q).length → Fin 6 := fun eIdx =>
    let e := (coarseEdges G q)[eIdx]
    if h : e.u < (coarseCenters G q).length ∧ e.v < (coarseCenters G q).length then
      if e.u = c then triDirOf (coarseCenters G q)[e.u] (coarseCenters G q)[e.v]
      else oppDir (triDirOf (coarseCenters G q)[e.u] (coarseCenters G q)[e.v])
    else ⟨0, by omega⟩
  let S := Finset.univ.filter fun eIdx : Fin (coarseEdges G q).length =>
    (coarseEdges G q)[eIdx].u = c ∨ (coarseEdges G q)[eIdx].v = c
  have hmaps : ∀ eIdx ∈ S, dirOf eIdx ∈ (tripleAt (centerRot q c)).toFinset := by
    intro eIdx heIdx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at heIdx
    have ⟨hu, hv, hne, _, hdU, hdV⟩ :=
      coarseEdges_valid G hq (coarseEdges G q)[eIdx] (List.getElem_mem _)
    rw [List.mem_toFinset]
    dsimp only [dirOf]
    simp only [hu, hv, and_self, ↓reduceDIte]
    rcases heIdx with hcu | hcv
    · simp only [hcu, ↓reduceIte]; exact hcu ▸ hdU
    · have hne' : (coarseEdges G q)[eIdx].u ≠ c := by omega
      simp only [hne', ↓reduceIte]; exact hcv ▸ hdV
  have hinj : Set.InjOn dirOf S := by
    intro i hi j hj heq
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have ⟨hu1, hv1, hne1, hadj1, _, _⟩ :=
      coarseEdges_valid G hq (coarseEdges G q)[i] (List.getElem_mem _)
    have ⟨hu2, hv2, hne2, hadj2, _, _⟩ :=
      coarseEdges_valid G hq (coarseEdges G q)[j] (List.getElem_mem _)
    have hother : ∀ (k : Fin (coarseEdges G q).length)
        (hu : (coarseEdges G q)[k].u < (coarseCenters G q).length)
        (hv : (coarseEdges G q)[k].v < (coarseCenters G q).length),
        (coarseEdges G q)[k].u ≠ (coarseEdges G q)[k].v →
        triAdj (coarseCenters G q)[(coarseEdges G q)[k].u] (coarseCenters G q)[(coarseEdges G q)[k].v] →
        ((coarseEdges G q)[k].u = c ∨ (coarseEdges G q)[k].v = c) →
        ∃ w : ℕ, ∃ hw : w < (coarseCenters G q).length,
          (coarseEdges G q)[k].unorderedPair = (min c w, max c w) ∧
          (coarseCenters G q)[w] = ptAdd ((coarseCenters G q).getD c (0, 0)) (triDir (dirOf k)) := by
      intro k hu hv hne hadj hinc
      have hdir : dirOf k = if (coarseEdges G q)[k].u = c then
          triDirOf (coarseCenters G q)[(coarseEdges G q)[k].u] (coarseCenters G q)[(coarseEdges G q)[k].v]
          else oppDir (triDirOf (coarseCenters G q)[(coarseEdges G q)[k].u] (coarseCenters G q)[(coarseEdges G q)[k].v]) := by
        dsimp only [dirOf]
        simp only [hu, hv, and_self, ↓reduceDIte]
      rw [hdir]
      rcases hinc with hcu | hcv
      · refine ⟨(coarseEdges G q)[k].v, hv, ?_, ?_⟩
        · unfold CoarseEdge.unorderedPair; rw [hcu]
        · have hif : (if (coarseEdges G q)[k].u = c then
              triDirOf (coarseCenters G q)[(coarseEdges G q)[k].u] (coarseCenters G q)[(coarseEdges G q)[k].v]
              else oppDir (triDirOf (coarseCenters G q)[(coarseEdges G q)[k].u] (coarseCenters G q)[(coarseEdges G q)[k].v])) =
              triDirOf (coarseCenters G q)[(coarseEdges G q)[k].u] (coarseCenters G q)[(coarseEdges G q)[k].v] := by
            split_ifs with h'; rfl; exact absurd hcu h'
          rw [hif]
          have hc_lt : c < (coarseCenters G q).length := hcu ▸ hu
          have hget : (coarseCenters G q).getD c (0, 0) = (coarseCenters G q)[(coarseEdges G q)[k].u] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_lt, Option.getD_some]
            congr 1; exact hcu.symm
          rw [hget]
          exact (triAdj_ptAdd_triDirOf hadj).symm
      · refine ⟨(coarseEdges G q)[k].u, hu, ?_, ?_⟩
        · unfold CoarseEdge.unorderedPair; rw [hcv, min_comm, max_comm]
        · have hne' : (coarseEdges G q)[k].u ≠ c := by omega
          simp only [hne', ↓reduceIte]
          have hc_lt : c < (coarseCenters G q).length := hcv ▸ hv
          have hget : (coarseCenters G q).getD c (0, 0) = (coarseCenters G q)[(coarseEdges G q)[k].v] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_lt, Option.getD_some]
            congr 1; exact hcv.symm
          rw [hget, ← triDirOf_symm hadj]
          exact (triAdj_ptAdd_triDirOf (triAdj_symm hadj)).symm
    obtain ⟨w₁, hw₁, hp₁, hpt₁⟩ := hother i hu1 hv1 hne1 hadj1 hi
    obtain ⟨w₂, hw₂, hp₂, hpt₂⟩ := hother j hu2 hv2 hne2 hadj2 hj
    rw [heq] at hpt₁
    have hcs_eq : (coarseCenters G q)[w₁] = (coarseCenters G q)[w₂] := hpt₁.trans hpt₂.symm
    have hw_eq : w₁ = w₂ := by
      have hinjC := List.nodup_iff_injective_getElem.mp (coarseCenters_nodup G hq12)
      exact congrArg Fin.val (hinjC (a₁ := ⟨w₁, hw₁⟩) (a₂ := ⟨w₂, hw₂⟩) hcs_eq)
    have hpair_eq : (coarseEdges G q)[i].unorderedPair = (coarseEdges G q)[j].unorderedPair := by
      rw [hp₁, hp₂, hw_eq]
    have hnd := List.nodup_iff_injective_getElem.mp (coarseEdges_unordered_nodup G hq)
    have hlen_i : i.val < ((coarseEdges G q).map CoarseEdge.unorderedPair).length := by simp
    have hlen_j : j.val < ((coarseEdges G q).map CoarseEdge.unorderedPair).length := by simp
    have hmap_eq : ((coarseEdges G q).map CoarseEdge.unorderedPair)[i.val] =
        ((coarseEdges G q).map CoarseEdge.unorderedPair)[j.val] := by
      rw [List.getElem_map, List.getElem_map]; exact hpair_eq
    have hfin_eq : (⟨i.val, hlen_i⟩ : Fin ((coarseEdges G q).map CoarseEdge.unorderedPair).length) =
        ⟨j.val, hlen_j⟩ := hnd hmap_eq
    exact Fin.ext (Fin.mk.inj hfin_eq)
  calc S.card
      ≤ (tripleAt (centerRot q c)).toFinset.card := Finset.card_le_card_of_injOn dirOf hmaps hinj
    _ ≤ (tripleAt (centerRot q c)).length := List.toFinset_card_le _
    _ = 3 := by simp [tripleAt]

/-! ## Section 3: Diamond Wire Blocks & Local Verification (Appendix B.2 & B.3) -/

/-- A single 4-site diamond `(leftTip, diagA, diagB, rightTip)` on the triangular lattice.
    Intended induced edges: `leftTip ~ diagA`, `leftTip ~ diagB`, `diagA ~ diagB`,
    `diagA ~ rightTip`, `diagB ~ rightTip` (5 edges; `leftTip` and `rightTip` are non-adjacent). -/
structure LatticeDiamond where
  leftTip : Point
  diagA : Point
  diagB : Point
  rightTip : Point
deriving DecidableEq, Repr

/-- Indexed access to the 4 sites of a diamond:
    `0 ↦ leftTip`, `1 ↦ diagA`, `2 ↦ diagB`, `3 ↦ rightTip`. -/
def LatticeDiamond.site (d : LatticeDiamond) : Fin 4 → Point
  | ⟨0, _⟩ => d.leftTip
  | ⟨1, _⟩ => d.diagA
  | ⟨2, _⟩ => d.diagB
  | ⟨3, _⟩ => d.rightTip

/-- Explicit 4-element list of sites of a diamond. -/
def LatticeDiamond.sites (d : LatticeDiamond) : List Point :=
  [d.leftTip, d.diagA, d.diagB, d.rightTip]

/-- Map a lattice transformation over all 4 sites of a diamond. -/
def LatticeDiamond.mapPt (f : Point → Point) (d : LatticeDiamond) : LatticeDiamond :=
  ⟨f d.leftTip, f d.diagA, f d.diagB, f d.rightTip⟩

/-- Swap `leftTip` and `rightTip` (for traversing a far block backwards). -/
def LatticeDiamond.reverse (d : LatticeDiamond) : LatticeDiamond :=
  ⟨d.rightTip, d.diagA, d.diagB, d.leftTip⟩

/-- Reversal permutation on `Fin 4`: swaps `0 ↔ 3` and fixes `1, 2`. -/
def revSlot : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨3, by omega⟩
  | ⟨1, _⟩ => ⟨1, by omega⟩
  | ⟨2, _⟩ => ⟨2, by omega⟩
  | ⟨3, _⟩ => ⟨0, by omega⟩

/-- Intended intra-diamond adjacency on the 4 slots `{0, 1, 2, 3}`:
    all distinct pairs except `{0, 3}` (`leftTip` vs `rightTip`). -/
def diamondSlotAdj (a b : Fin 4) : Bool :=
  a != b && !((a.val == 0 && b.val == 3) || (a.val == 3 && b.val == 0))

lemma LatticeDiamond.site_mapPt (f : Point → Point) (d : LatticeDiamond) (s : Fin 4) :
    (d.mapPt f).site s = f (d.site s) := by
  fin_cases s <;> rfl

lemma LatticeDiamond.site_reverse (d : LatticeDiamond) (s : Fin 4) :
    d.reverse.site s = d.site (revSlot s) := by
  fin_cases s <;> rfl

lemma revSlot_revSlot (s : Fin 4) : revSlot (revSlot s) = s := by
  fin_cases s <;> rfl

lemma revSlot_inj {a b : Fin 4} (h : revSlot a = revSlot b) : a = b := by
  have := congrArg revSlot h
  rwa [revSlot_revSlot, revSlot_revSlot] at this

lemma diamondSlotAdj_symm (a b : Fin 4) : diamondSlotAdj a b = diamondSlotAdj b a := by
  fin_cases a <;> fin_cases b <;> decide

lemma diamondSlotAdj_revSlot (a b : Fin 4) :
    diamondSlotAdj (revSlot a) (revSlot b) = diamondSlotAdj a b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Descending diamond starting at `leftTip = p` (steps `e_0 = (1, 0)` and `e_5 = (1, -1)`). -/
def descDiamond (p : Point) : LatticeDiamond :=
  ⟨p, ptAdd p (1, -1), ptAdd p (1, 0), ptAdd p (2, -1)⟩

/-- Ascending diamond starting at `leftTip = p` (steps `e_0 = (1, 0)` and `e_1 = (0, 1)`). -/
def ascDiamond (p : Point) : LatticeDiamond :=
  ⟨p, ptAdd p (1, 0), ptAdd p (0, 1), ptAdd p (1, 1)⟩

/-- Eight-diamond east-pointing block (displacement `21 e_0`, 9 straight connectors). -/
def block8 : List LatticeDiamond :=
  [ descDiamond (1, 0),   descDiamond (4, -1),  descDiamond (7, -2),  descDiamond (10, -3),
    ascDiamond  (13, -4), ascDiamond  (15, -3), ascDiamond  (17, -2), ascDiamond  (19, -1) ]

/-- Nine-diamond east-pointing block with straight start (displacement `21 e_0`,
    tilted connectors after diamonds 1, 2, 3, 5, 6). -/
def block9s : List LatticeDiamond :=
  [ descDiamond (1, 0),   descDiamond (4, -2),  descDiamond (7, -4),  descDiamond (10, -6),
    ascDiamond  (13, -7), ascDiamond  (14, -5), ascDiamond  (15, -3), ascDiamond  (17, -2),
    ascDiamond  (19, -1) ]

/-- Nine-diamond east-pointing block with tilted start (displacement `21 e_0`,
    first two connectors exchanged, diamonds 2..9 identical to `block9s`). -/
def block9t : List LatticeDiamond :=
  [ descDiamond (1, -1),  descDiamond (4, -2),  descDiamond (7, -4),  descDiamond (10, -6),
    ascDiamond  (13, -7), ascDiamond  (14, -5), ascDiamond  (15, -3), ascDiamond  (17, -2),
    ascDiamond  (19, -1) ]

lemma block_lengths :
    block8.length = 8 ∧ block9s.length = 9 ∧ block9t.length = 9 := by
  decide

/-- Complete decidable specification for an east-pointing diamond wire block of displacement `21 e_0`. -/
def blockSpec (B : List LatticeDiamond) : Prop :=
  (0 < B.length) ∧
  (∀ h : 0 < B.length, B[B.length - 1]'(by omega) = ascDiamond (19, -1)) ∧
  -- Exact pairwise distinctness & intra-block induced adjacency
  (∀ (i j : Fin B.length) (a b : Fin 4),
    (B[i].site a = B[j].site b ↔ i = j ∧ a = b) ∧
    (triAdj (B[i].site a) (B[j].site b) ↔
      (i = j ∧ diamondSlotAdj a b = true) ∨
      (j.val = i.val + 1 ∧ a.val = 3 ∧ b.val = 0) ∨
      (i.val = j.val + 1 ∧ a.val = 0 ∧ b.val = 3))) ∧
  -- Exact adjacency with block endpoints `(0, 0)` and `(21, 0)`
  (∀ (i : Fin B.length) (a : Fin 4),
    B[i].site a ≠ (0, 0) ∧ B[i].site a ≠ (21, 0) ∧
    (triAdj (0, 0) (B[i].site a) ↔ i.val = 0 ∧ a.val = 0) ∧
    (triAdj (21, 0) (B[i].site a) ↔ i.val = B.length - 1 ∧ a.val = 3)) ∧
  -- Horizontal projection `hVal (x, y) = 2x + y` bounds & strict monotonicity
  (∀ (i : Fin B.length) (a : Fin 4),
    1 ≤ hVal B[i].leftTip ∧
    hVal B[i].rightTip = hVal B[i].leftTip + 3 ∧
    hVal B[i].leftTip ≤ hVal (B[i].site a) ∧
    hVal (B[i].site a) ≤ hVal B[i].rightTip ∧
    hVal B[i].rightTip ≤ 40) ∧
  (∀ (i : Fin B.length), (hi : i.val + 1 < B.length) →
    hVal B[i].rightTip + 1 ≤ hVal (B[i.val + 1]'hi).leftTip) ∧
  -- Bounding envelope: every site lies within `triDist ≤ 7` (hence `quadForm ≤ 49`) of `[1, 20] e_0`
  (∀ (i : Fin B.length) (a : Fin 4),
    ∃ k : Fin 20, triDist (B[i].site a) (((k.val + 1 : ℕ) : ℤ), 0) ≤ 7)

theorem block8_spec : blockSpec block8 := by unfold blockSpec; decide
theorem block9s_spec : blockSpec block9s := by unfold blockSpec; decide
theorem block9t_spec : blockSpec block9t := by unfold blockSpec; decide

/-- Consecutive-block join check (forward-to-forward and forward-to-reversed, shifted so the
    shared horizontal connector is `(0, 0) — (1, 0)`). -/
def lastFwdDiamond : LatticeDiamond := ascDiamond (-1, -1)
def firstFwdDiamond : LatticeDiamond := descDiamond (1, 0)
def firstRevDiamond : LatticeDiamond :=
  ((ascDiamond (19, -1)).mapPt (ptSub (21, 0))).reverse

theorem block_boundary_fwd_spec :
    hVal lastFwdDiamond.rightTip + 1 ≤ hVal firstFwdDiamond.leftTip ∧
    ∀ a b : Fin 4,
      lastFwdDiamond.site a ≠ firstFwdDiamond.site b ∧
      (triAdj (lastFwdDiamond.site a) (firstFwdDiamond.site b) ↔ a.val = 3 ∧ b.val = 0) := by
  decide

theorem block_boundary_rev_spec :
    hVal lastFwdDiamond.rightTip + 1 ≤ hVal firstRevDiamond.leftTip ∧
    ∀ a b : Fin 4,
      lastFwdDiamond.site a ≠ firstRevDiamond.site b ∧
      (triAdj (lastFwdDiamond.site a) (firstRevDiamond.site b) ↔ a.val = 3 ∧ b.val = 0) := by
  decide

/-- The canonical 3-arm junction at `(0, 0)`:
    - Arm 0 (`e_0`): `block9t` (tilted start, first tip `e_5 = (1, -1)`)
    - Arm 1 (`e_1`): `rot60 block9s` (straight start, first tip `e_1 = (0, 1)`)
    - Arm 2 (`e_3`): `rot180 block9s` (straight start, first tip `e_3 = (-1, 0)`). -/
def junctionArm0 : List LatticeDiamond := block9t
def junctionArm1 : List LatticeDiamond := block9s.map (LatticeDiamond.mapPt (rotN 1))
def junctionArm2 : List LatticeDiamond := block9s.map (LatticeDiamond.mapPt (rotN 3))

/-- **Canonical 3-arm junction verification (Appendix B.3, "At a junction")**:
    All `3 * 36` sites across the three rotated first blocks are pairwise distinct between arms,
    and have ZERO cross-arm edges! (Disjointness from `(0, 0)` and tip-only incidence with `(0, 0)`
    follow immediately from `block9s_spec`, `block9t_spec`, and `rotN` isometry.) -/
theorem junction_arm01_sep :
    ∀ (i : Fin junctionArm0.length) (j : Fin junctionArm1.length) (a b : Fin 4),
      junctionArm0[i].site a ≠ junctionArm1[j].site b ∧
      ¬triAdj (junctionArm0[i].site a) (junctionArm1[j].site b) := by
  decide

theorem junction_arm02_sep :
    ∀ (i : Fin junctionArm0.length) (j : Fin junctionArm2.length) (a b : Fin 4),
      junctionArm0[i].site a ≠ junctionArm2[j].site b ∧
      ¬triAdj (junctionArm0[i].site a) (junctionArm2[j].site b) := by
  decide

theorem junction_arm12_sep :
    ∀ (i : Fin junctionArm1.length) (j : Fin junctionArm2.length) (a b : Fin 4),
      junctionArm1[i].site a ≠ junctionArm2[j].site b ∧
      ¬triAdj (junctionArm1[i].site a) (junctionArm2[j].site b) := by
  decide

/-- Helper: every site of `block8`, `block9s`, `block9t` also satisfies `quadForm ≤ 49` to `[1, 20] e_0`. -/
lemma block_quadForm_envelope {B : List LatticeDiamond} (hB : blockSpec B)
    (i : Fin B.length) (a : Fin 4) :
    ∃ k : Fin 20, quadForm (ptSub (B[i].site a) (((k.val + 1 : ℕ) : ℤ), 0)) ≤ 49 := by
  obtain ⟨k, hk⟩ := hB.2.2.2.2.2.2 i a
  refine ⟨k, ?_⟩
  have hle := (triDist_sq_bounds_quadForm (((k.val + 1 : ℕ) : ℤ), 0) (B[i].site a)).2
  rw [triDist_symm] at hle
  have hnn := triDist_nonneg (B[i].site a) (((k.val + 1 : ℕ) : ℤ), 0)
  nlinarith

/-! ## Section 4: Full Physical Lattice Embedding & Main Theorem (Appendix B.3) -/

/-- Physical scale factor `S = 20 * t + 1` per coarse lattice step. -/
def physScale (t : ℕ) : ℤ := 20 * (t : ℤ) + 1

/-- Helper selecting `block9t` (tilted start) or `block9s` (straight start). -/
def block9OfBool (tilted : Bool) : List LatticeDiamond :=
  if tilted then block9t else block9s

lemma block9OfBool_length (tilted : Bool) : (block9OfBool tilted).length = 9 := by
  cases tilted <;> decide

lemma block9OfBool_spec (tilted : Bool) : blockSpec (block9OfBool tilted) := by
  cases tilted
  · exact block9s_spec
  · exact block9t_spec

private lemma sum_flatMap {α : Type*} (f : α → List ℕ) (l : List α) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

/-! ### 4.1 Universal Diamond-Chain Induced-Edge Theorem -/

/-- A single diamond is an induced 5-edge diamond with `hVal` span `3`. -/
def diamondValid (d : LatticeDiamond) : Prop :=
  (∀ a b : Fin 4,
    (d.site a = d.site b ↔ a = b) ∧
    (triAdj (d.site a) (d.site b) ↔ diamondSlotAdj a b = true)) ∧
  hVal d.rightTip = hVal d.leftTip + 3 ∧
  (∀ a : Fin 4, hVal d.leftTip ≤ hVal (d.site a) ∧ hVal (d.site a) ≤ hVal d.rightTip)

/-- Two consecutive diamonds in a wire advance `hVal` by at least `1` and touch ONLY at `(rightTip, leftTip)`. -/
def consecutivePair (d₁ d₂ : LatticeDiamond) : Prop :=
  hVal d₁.rightTip + 1 ≤ hVal d₂.leftTip ∧
  (∀ a b : Fin 4,
    d₁.site a ≠ d₂.site b ∧
    (triAdj (d₁.site a) (d₂.site b) ↔ a.val = 3 ∧ b.val = 0))

/-- A list of diamonds whose every diamond is valid and every adjacent pair is a clean connector join. -/
def isDiamondChain (ds : List LatticeDiamond) : Prop :=
  (∀ (i : ℕ) (hi : i < ds.length), diamondValid (ds[i]'hi)) ∧
  (∀ (i : ℕ) (hi : i + 1 < ds.length), consecutivePair (ds[i]'(by omega)) (ds[i + 1]'hi))

private lemma hVal_ptAdd_x (c : ℤ) (p : Point) : hVal (ptAdd (c, 0) p) = hVal p + 2 * c := by
  unfold hVal ptAdd; ring

private lemma hVal_ptSub_x (c : ℤ) (p : Point) : hVal (ptSub (c, 0) p) = 2 * c - hVal p := by
  unfold hVal ptSub; ring

private lemma triDist_ptSub_const (c u v : Point) :
    triDist (ptSub c u) (ptSub c v) = triDist u v := by
  have h : ∀ p, ptSub c p = ptAdd c (rotN 3 p) := by
    intro ⟨x, y⟩; simp only [ptSub, ptAdd, rotN, Prod.mk.injEq]; constructor <;> ring
  rw [h u, h v, triDist_ptAdd, triDist_rotN]

private lemma triAdj_ptSub_const (c u v : Point) :
    triAdj (ptSub c u) (ptSub c v) ↔ triAdj u v := by
  rw [triAdj_iff_triDist_eq_one, triAdj_iff_triDist_eq_one, triDist_ptSub_const]

private lemma ptSub_const_inj (c : Point) {u v : Point} (h : ptSub c u = ptSub c v) : u = v := by
  rcases c with ⟨cx, cy⟩; rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  simp only [ptSub, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

lemma isDiamondChain_hVal_mono {ds : List LatticeDiamond} (hc : isDiamondChain ds) :
    ∀ {i j : ℕ} (hi : i < ds.length) (hj : j < ds.length), i ≤ j →
      hVal (ds[i]'hi).leftTip + 4 * ((j - i : ℕ) : ℤ) ≤ hVal (ds[j]'hj).leftTip := by
  intro i j hi hj hle
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
      have hk : i + k < ds.length := by omega
      have h1 := ih hk (by omega)
      have hv := (hc.1 (i + k) hk).2.1
      have h2 := (hc.2 (i + k) (by omega)).1
      have heq : ds[i + k + 1]'(by omega) = ds[i + (k + 1)]'hj := by congr 1
      rw [heq] at h2
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hcast]
      linarith

/-- **Universal diamond-chain induced-edge theorem**:
    Any list satisfying `isDiamondChain` automatically has pairwise distinct sites across all
    diamonds and exact induced adjacency (5 intra-diamond edges + consecutive tip connectors ONLY). -/
theorem isDiamondChain_spec {ds : List LatticeDiamond} (hc : isDiamondChain ds)
    {i j : ℕ} (hi : i < ds.length) (hj : j < ds.length) (a b : Fin 4) :
    ((ds[i]'hi).site a = (ds[j]'hj).site b ↔ i = j ∧ a = b) ∧
    (triAdj ((ds[i]'hi).site a) ((ds[j]'hj).site b) ↔
      (i = j ∧ diamondSlotAdj a b = true) ∨
      (j = i + 1 ∧ a.val = 3 ∧ b.val = 0) ∨
      (i = j + 1 ∧ a.val = 0 ∧ b.val = 3)) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · by_cases hconsec : j = i + 1
    · subst hconsec
      have ⟨hne, hadj⟩ := (hc.2 i hj).2 a b
      refine ⟨⟨fun h => absurd h hne, fun ⟨h, _⟩ => by omega⟩, ?_⟩
      rw [hadj]
      constructor
      · intro ⟨ha, hb⟩; exact Or.inr (Or.inl ⟨rfl, ha, hb⟩)
      · rintro (⟨h, _⟩ | ⟨_, ha, hb⟩ | ⟨h, _, _⟩) <;> [omega; exact ⟨ha, hb⟩; omega]
    · have hmono := isDiamondChain_hVal_mono hc hi hj (by omega)
      have hvi := (hc.1 i hi).2
      have hvj := (hc.1 j hj).2
      have hdiff : 3 ≤ hVal ((ds[j]'hj).site b) - hVal ((ds[i]'hi).site a) := by
        have h1 := (hvi.2 a).2
        have h2 := (hvj.2 b).1
        have hji : (2 : ℤ) ≤ ((j - i : ℕ) : ℤ) := by exact_mod_cast (show 2 ≤ j - i by omega)
        linarith
      have ⟨hne, hnadj⟩ := triAdj_of_hVal_gap hdiff
      refine ⟨⟨fun h => absurd h hne, fun ⟨h, _⟩ => by omega⟩,
              ⟨fun h => absurd h hnadj, ?_⟩⟩
      rintro (⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩) <;> omega
  · have ⟨hsite, hadj⟩ := (hc.1 i hi).1 a b
    refine ⟨⟨fun h => ⟨rfl, hsite.mp h⟩, fun ⟨_, h⟩ => hsite.mpr h⟩, ?_⟩
    rw [hadj]
    constructor
    · intro h; exact Or.inl ⟨rfl, h⟩
    · rintro (⟨_, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩) <;> [exact h; omega; omega]
  · by_cases hconsec : i = j + 1
    · subst hconsec
      have ⟨hne, hadj⟩ := (hc.2 j hi).2 b a
      refine ⟨⟨fun h => absurd h.symm hne, fun ⟨h, _⟩ => by omega⟩, ?_⟩
      constructor
      · intro h
        have ⟨hb, ha⟩ := hadj.mp (triAdj_symm h)
        exact Or.inr (Or.inr ⟨rfl, ha, hb⟩)
      · rintro (⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, ha, hb⟩) <;> [omega; omega; exact triAdj_symm (hadj.mpr ⟨hb, ha⟩)]
    · have hmono := isDiamondChain_hVal_mono hc hj hi (by omega)
      have hvi := (hc.1 i hi).2
      have hvj := (hc.1 j hj).2
      have hdiff : 3 ≤ hVal ((ds[i]'hi).site a) - hVal ((ds[j]'hj).site b) := by
        have h1 := (hvj.2 b).2
        have h2 := (hvi.2 a).1
        have hij : (2 : ℤ) ≤ ((i - j : ℕ) : ℤ) := by exact_mod_cast (show 2 ≤ i - j by omega)
        linarith
      have ⟨hne, hnadj⟩ := triAdj_of_hVal_gap hdiff
      refine ⟨⟨fun h => absurd h.symm hne, fun ⟨h, _⟩ => by omega⟩,
              ⟨fun h => absurd (triAdj_symm h) hnadj, ?_⟩⟩
      rintro (⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩) <;> omega

lemma isDiamondChain_append {A B : List LatticeDiamond}
    (hA : isDiamondChain A) (hB : isDiamondChain B)
    (hjoin : ∀ (ha : 0 < A.length) (hb : 0 < B.length),
      consecutivePair (A[A.length - 1]'(by omega)) (B[0]'hb)) :
    isDiamondChain (A ++ B) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    by_cases hlt : i < A.length
    · rw [List.getElem_append_left hlt]; exact hA.1 i hlt
    · have hge : A.length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge]
      exact hB.1 (i - A.length) (by rw [List.length_append] at hi; omega)
  · intro i hi
    rw [List.length_append] at hi
    by_cases h1 : i + 1 < A.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact hA.2 i h1
    · by_cases h2 : i < A.length
      · have hge : A.length ≤ i + 1 := by omega
        rw [List.getElem_append_left h2, List.getElem_append_right hge]
        have hApos : 0 < A.length := by omega
        have hBpos : 0 < B.length := by omega
        have hL : A[i]'h2 = A[A.length - 1]'(by omega) := by congr 1; omega
        have hR : B[i + 1 - A.length]'(by omega) = B[0]'hBpos := by congr 1; omega
        rw [hL, hR]
        exact hjoin hApos hBpos
      · have hge : A.length ≤ i := Nat.le_of_not_lt h2
        rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
        have hR : B[i + 1 - A.length]'(by omega) = B[(i - A.length) + 1]'(by omega) := by
          congr 1; omega
        rw [hR]
        exact hB.2 (i - A.length) (by omega)

lemma isDiamondChain_of_blockSpec {B : List LatticeDiamond} (hB : blockSpec B) :
    isDiamondChain B := by
  refine ⟨?_, ?_⟩
  · intro i hi
    refine ⟨fun a b => ?_, (hB.2.2.2.2.1 ⟨i, hi⟩ ⟨0, by omega⟩).2.1, fun a => ?_⟩
    · have ⟨h1, h2⟩ := hB.2.2.1 ⟨i, hi⟩ ⟨i, hi⟩ a b
      dsimp only [Fin.getElem_fin] at h1 h2
      refine ⟨by simpa using h1, ?_⟩
      rw [h2]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩) <;> [exact h; omega; omega]
      · intro h; exact Or.inl ⟨rfl, h⟩
    · exact ⟨(hB.2.2.2.2.1 ⟨i, hi⟩ a).2.2.1, (hB.2.2.2.2.1 ⟨i, hi⟩ a).2.2.2.1⟩
  · intro i hi
    refine ⟨hB.2.2.2.2.2.1 ⟨i, by omega⟩ hi, fun a b => ?_⟩
    have ⟨h1, h2⟩ := hB.2.2.1 ⟨i, by omega⟩ ⟨i + 1, hi⟩ a b
    dsimp only [Fin.getElem_fin] at h1 h2
    refine ⟨fun h => ?_, ?_⟩
    · have hne : (⟨i, by omega⟩ : Fin B.length) ≠ ⟨i + 1, hi⟩ := by
        intro heq; have := Fin.mk.inj heq; omega
      exact hne (h1.mp h).1
    · rw [h2]
      constructor
      · rintro (⟨heq, _⟩ | ⟨_, ha, hb⟩ | ⟨h, _, _⟩)
        · have := Fin.mk.inj heq; omega
        · exact ⟨ha, hb⟩
        · omega
      · intro ⟨ha, hb⟩; exact Or.inr (Or.inl ⟨rfl, ha, hb⟩)

lemma isDiamondChain_shift_x (c : ℤ) {ds : List LatticeDiamond} (hc : isDiamondChain ds) :
    isDiamondChain (ds.map (LatticeDiamond.mapPt (ptAdd (c, 0)))) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have hi' : i < ds.length := by simpa using hi
    rw [List.getElem_map]
    have hv := hc.1 i hi'
    refine ⟨fun a b => ?_, ?_, fun a => ?_⟩
    · simp only [LatticeDiamond.site_mapPt, ptAdd_left_inj, triAdj_ptAdd]
      exact hv.1 a b
    · change hVal (ptAdd (c, 0) (ds[i]'hi').rightTip) = hVal (ptAdd (c, 0) (ds[i]'hi').leftTip) + 3
      rw [hVal_ptAdd_x, hVal_ptAdd_x, hv.2.1]; ring
    · simp only [LatticeDiamond.site_mapPt]
      change hVal (ptAdd (c, 0) (ds[i]'hi').leftTip) ≤ hVal (ptAdd (c, 0) ((ds[i]'hi').site a)) ∧
             hVal (ptAdd (c, 0) ((ds[i]'hi').site a)) ≤ hVal (ptAdd (c, 0) (ds[i]'hi').rightTip)
      rw [hVal_ptAdd_x, hVal_ptAdd_x, hVal_ptAdd_x]
      have ⟨h1, h2⟩ := hv.2.2 a
      exact ⟨by linarith, by linarith⟩
  · intro i hi
    have hi' : i + 1 < ds.length := by simpa using hi
    rw [List.getElem_map, List.getElem_map]
    have hp := hc.2 i hi'
    refine ⟨?_, fun a b => ?_⟩
    · change hVal (ptAdd (c, 0) (ds[i]'(by omega)).rightTip) + 1 ≤
             hVal (ptAdd (c, 0) (ds[i + 1]'hi').leftTip)
      rw [hVal_ptAdd_x, hVal_ptAdd_x]; linarith [hp.1]
    · simp only [LatticeDiamond.site_mapPt, ne_eq, ptAdd_left_inj, triAdj_ptAdd]
      exact hp.2 a b

lemma consecutivePair_shift_x (c : ℤ) {d₁ d₂ : LatticeDiamond} (hp : consecutivePair d₁ d₂) :
    consecutivePair (d₁.mapPt (ptAdd (c, 0))) (d₂.mapPt (ptAdd (c, 0))) := by
  refine ⟨?_, fun a b => ?_⟩
  · change hVal (ptAdd (c, 0) d₁.rightTip) + 1 ≤ hVal (ptAdd (c, 0) d₂.leftTip)
    rw [hVal_ptAdd_x, hVal_ptAdd_x]; linarith [hp.1]
  · simp only [LatticeDiamond.site_mapPt, ne_eq, ptAdd_left_inj, triAdj_ptAdd]
    exact hp.2 a b

/-! ### 4.2 East-Pointing Wire Construction (`wireBlocks`) -/

/-- The `idx`-th middle block (`0 ≤ idx < t - 2`), placed at offset `20 * (idx + 1) e_0`. -/
def midBlock (j idx : ℕ) : List LatticeDiamond :=
  (if idx < j then block9s else block8).map
    (LatticeDiamond.mapPt (ptAdd (((20 * (idx + 1) : ℕ) : ℤ), 0)))

/-- Concatenation of `m` middle blocks (`0 ≤ idx < m`). -/
def midBlocks (j m : ℕ) : List LatticeDiamond :=
  (List.range m).flatMap (midBlock j)

/-- Far-end 9-diamond block built outward from `(20 * t + 1, 0)` in direction `e_3 = (-1, 0)`
    and reversed for left-to-right wire traversal. -/
def farBlock (t : ℕ) (tiltedEnd : Bool) : List LatticeDiamond :=
  ((block9OfBool tiltedEnd).reverse).map
    (fun d => (d.mapPt (ptSub (physScale t, 0))).reverse)

/-- Complete list of `8 * t + 2 + j` diamonds for an east-pointing wire from `(0, 0)` to
    `(20 * t + 1, 0)` with `j` extra 9-diamond blocks in the middle (`t ≥ 12`, `j ≤ t - 2`). -/
def wireBlocks (t j : ℕ) (tiltedStart tiltedEnd : Bool) : List LatticeDiamond :=
  block9OfBool tiltedStart ++
  midBlocks j (t - 2) ++
  farBlock t tiltedEnd

private lemma midBlock_length (j idx : ℕ) :
    (midBlock j idx).length = if idx < j then 9 else 8 := by
  unfold midBlock
  split_ifs <;> simp [block9s, block8]

private lemma midBlock_spec (j idx : ℕ) :
    isDiamondChain (midBlock j idx) ∧
    0 < (midBlock j idx).length ∧
    (∀ h : 0 < (midBlock j idx).length,
      (midBlock j idx)[0]'h = firstFwdDiamond.mapPt (ptAdd (((20 * (idx + 1) : ℕ) : ℤ), 0))) ∧
    (∀ h : 0 < (midBlock j idx).length,
      (midBlock j idx)[(midBlock j idx).length - 1]'(by omega) =
        lastFwdDiamond.mapPt (ptAdd (((20 * (idx + 2) : ℕ) : ℤ), 0))) ∧
    (∀ (i : ℕ) (hi : i < (midBlock j idx).length) (a : Fin 4),
      ∃ s : ℤ, 20 * ((idx + 1 : ℕ) : ℤ) + 1 ≤ s ∧ s ≤ 20 * ((idx + 1 : ℕ) : ℤ) + 20 ∧
        triDist ((midBlock j idx)[i]'hi |>.site a) (s, 0) ≤ 7) := by
  have hshift_last : (ascDiamond (19, -1)).mapPt (ptAdd (((20 * (idx + 1) : ℕ) : ℤ), 0)) =
      lastFwdDiamond.mapPt (ptAdd (((20 * (idx + 2) : ℕ) : ℤ), 0)) := by
    simp only [ascDiamond, lastFwdDiamond, LatticeDiamond.mapPt, ptAdd, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, LatticeDiamond.mk.injEq, Prod.mk.injEq, and_true]
    exact ⟨by ring, by ring, by ring, by ring⟩
  unfold midBlock
  split_ifs with hlt
  · refine ⟨isDiamondChain_shift_x _ (isDiamondChain_of_blockSpec block9s_spec),
      by simp [block9s], fun _ => rfl, fun _ => ?_, fun i hi a => ?_⟩
    · rw [List.getElem_map]
      have h8 : (List.map (LatticeDiamond.mapPt (ptAdd (((20 * (idx + 1) : ℕ) : ℤ), 0))) block9s).length - 1 = 8 := by
        simp [block9s]
      have hlast : block9s[(List.map (LatticeDiamond.mapPt (ptAdd (((20 * (idx + 1) : ℕ) : ℤ), 0))) block9s).length - 1]'(by
          simp [block9s]) = ascDiamond (19, -1) := by
        simp only [h8]; rfl
      rw [hlast]; exact hshift_last
    · rw [List.getElem_map, LatticeDiamond.site_mapPt]
      obtain ⟨k, hk⟩ := block9s_spec.2.2.2.2.2.2 ⟨i, by simpa using hi⟩ a
      refine ⟨((20 * (idx + 1) : ℕ) : ℤ) + ((k.val + 1 : ℕ) : ℤ), by push_cast; omega,
        by push_cast; omega, ?_⟩
      have hpt : (((20 * (idx + 1) : ℕ) : ℤ) + ((k.val + 1 : ℕ) : ℤ), (0 : ℤ)) =
          ptAdd (((20 * (idx + 1) : ℕ) : ℤ), 0) (((k.val + 1 : ℕ) : ℤ), 0) := by
        simp [ptAdd]
      rw [hpt, triDist_ptAdd]
      exact hk
  · refine ⟨isDiamondChain_shift_x _ (isDiamondChain_of_blockSpec block8_spec),
      by simp [block8], fun _ => rfl, fun _ => ?_, fun i hi a => ?_⟩
    · rw [List.getElem_map]
      have h7 : (List.map (LatticeDiamond.mapPt (ptAdd (((20 * (idx + 1) : ℕ) : ℤ), 0))) block8).length - 1 = 7 := by
        simp [block8]
      have hlast : block8[(List.map (LatticeDiamond.mapPt (ptAdd (((20 * (idx + 1) : ℕ) : ℤ), 0))) block8).length - 1]'(by
          simp [block8]) = ascDiamond (19, -1) := by
        simp only [h7]; rfl
      rw [hlast]; exact hshift_last
    · rw [List.getElem_map, LatticeDiamond.site_mapPt]
      obtain ⟨k, hk⟩ := block8_spec.2.2.2.2.2.2 ⟨i, by simpa using hi⟩ a
      refine ⟨((20 * (idx + 1) : ℕ) : ℤ) + ((k.val + 1 : ℕ) : ℤ), by push_cast; omega,
        by push_cast; omega, ?_⟩
      have hpt : (((20 * (idx + 1) : ℕ) : ℤ) + ((k.val + 1 : ℕ) : ℤ), (0 : ℤ)) =
          ptAdd (((20 * (idx + 1) : ℕ) : ℤ), 0) (((k.val + 1 : ℕ) : ℤ), 0) := by
        simp [ptAdd]
      rw [hpt, triDist_ptAdd]
      exact hk

private lemma midBlocks_spec (j m : ℕ) :
    (midBlocks j m).length = 8 * m + min j m ∧
    isDiamondChain (midBlocks j m) ∧
    (∀ _hm : 1 ≤ m, 0 < (midBlocks j m).length ∧
      (∀ h : 0 < (midBlocks j m).length,
        (midBlocks j m)[0]'h = firstFwdDiamond.mapPt (ptAdd (20, 0))) ∧
      (∀ h : 0 < (midBlocks j m).length,
        (midBlocks j m)[(midBlocks j m).length - 1]'(by omega) =
          lastFwdDiamond.mapPt (ptAdd (((20 * (m + 1) : ℕ) : ℤ), 0)))) ∧
    (∀ (i : ℕ) (hi : i < (midBlocks j m).length) (a : Fin 4),
      ∃ s : ℤ, 21 ≤ s ∧ s ≤ 20 * ((m + 1 : ℕ) : ℤ) ∧
        triDist ((midBlocks j m)[i]'hi |>.site a) (s, 0) ≤ 7) := by
  induction m with
  | zero =>
      refine ⟨by simp [midBlocks],
        ⟨fun i hi => by simp [midBlocks] at hi, fun i hi => by simp [midBlocks] at hi⟩,
        fun hm => by omega, fun i hi => by simp [midBlocks] at hi⟩
  | succ m ih =>
      have happ : midBlocks j (m + 1) = midBlocks j m ++ midBlock j m := by
        unfold midBlocks
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      obtain ⟨hlen_m, hch_m, hend_m, henv_m⟩ := ih
      obtain ⟨hch_b, hpos_b, hhead_b, hlast_b, henv_b⟩ := midBlock_spec j m
      have hlen_b := midBlock_length j m
      have hlen_succ : (midBlocks j (m + 1)).length = 8 * (m + 1) + min j (m + 1) := by
        rw [happ, List.length_append, hlen_m, hlen_b]
        split_ifs <;> omega
      have hch_succ : isDiamondChain (midBlocks j (m + 1)) := by
        rw [happ]
        apply isDiamondChain_append hch_m hch_b
        intro hAm hBm
        have hm1 : 1 ≤ m := by
          by_contra hc
          have hm0 : m = 0 := by omega
          subst hm0; simp [midBlocks] at hAm
        rw [(hend_m hm1).2.2 hAm, hhead_b hBm]
        exact consecutivePair_shift_x _ block_boundary_fwd_spec
      refine ⟨hlen_succ, hch_succ, ?_, ?_⟩
      · intro _
        refine ⟨by omega, ?_, ?_⟩
        · intro hpos
          by_cases hm0 : m = 0
          · subst hm0
            have hnil : midBlocks j 0 = [] := rfl
            simp only [happ, hnil, List.nil_append]
            simpa using hhead_b hpos_b
          · have hm1 : 1 ≤ m := by omega
            have hApos := (hend_m hm1).1
            have hget : (midBlocks j (m + 1))[0]'hpos = (midBlocks j m)[0]'hApos := by
              simp only [happ]; exact List.getElem_append_left hApos
            rw [hget]
            exact (hend_m hm1).2.1 hApos
        · intro hpos
          have hget : (midBlocks j (m + 1))[(midBlocks j (m + 1)).length - 1]'(by omega) =
              (midBlock j m)[(midBlock j m).length - 1]'(by omega) := by
            simp only [happ, List.length_append]
            rw [List.getElem_append_right (by omega)]
            congr 1; omega
          rw [hget]
          exact hlast_b hpos_b
      · intro i hi a
        have hi' : i < (midBlocks j m ++ midBlock j m).length := by rwa [← happ]
        by_cases hlt : i < (midBlocks j m).length
        · have hget : (midBlocks j (m + 1))[i]'hi = (midBlocks j m)[i]'hlt := by
            simp only [happ]; exact List.getElem_append_left hlt
          rw [hget]
          obtain ⟨s, hs1, hs2, htd⟩ := henv_m i hlt a
          exact ⟨s, hs1, by push_cast at hs2 ⊢; omega, htd⟩
        · have hge : (midBlocks j m).length ≤ i := Nat.le_of_not_lt hlt
          have hbi : i - (midBlocks j m).length < (midBlock j m).length := by
            rw [List.length_append] at hi'; omega
          have hget : (midBlocks j (m + 1))[i]'hi = (midBlock j m)[i - (midBlocks j m).length]'hbi := by
            simp only [happ]; exact List.getElem_append_right hge
          rw [hget]
          obtain ⟨s, hs1, hs2, htd⟩ := henv_b (i - (midBlocks j m).length) hbi a
          exact ⟨s, by push_cast at hs1 ⊢; omega, by push_cast at hs2 ⊢; omega, htd⟩

private lemma farBlock_length (t : ℕ) (tiltedEnd : Bool) :
    (farBlock t tiltedEnd).length = 9 := by
  unfold farBlock
  rw [List.length_map, List.length_reverse, block9OfBool_length]

private lemma farBlock_getElem (t : ℕ) (tiltedEnd : Bool) {i : ℕ}
    (hi : i < (farBlock t tiltedEnd).length) :
    (farBlock t tiltedEnd)[i]'hi =
      (((block9OfBool tiltedEnd)[8 - i]'(by
        rw [block9OfBool_length]; have := farBlock_length t tiltedEnd; omega)).mapPt
        (ptSub (physScale t, 0))).reverse := by
  have hi9 : i < 9 := by have := farBlock_length t tiltedEnd; omega
  have hBlen : (block9OfBool tiltedEnd).length = 9 := block9OfBool_length tiltedEnd
  have hi' : i < (((block9OfBool tiltedEnd).reverse).map
      (fun d => (d.mapPt (ptSub (physScale t, 0))).reverse)).length := hi
  change (((block9OfBool tiltedEnd).reverse).map
      (fun d => (d.mapPt (ptSub (physScale t, 0))).reverse))[i]'hi' = _
  rw [List.getElem_map, List.getElem_reverse]
  refine congrArg (fun d : LatticeDiamond => (d.mapPt (ptSub (physScale t, 0))).reverse) ?_
  congr 1
  omega

private lemma farBlock_spec {t : ℕ} (ht : 12 ≤ t) (tiltedEnd : Bool) :
    isDiamondChain (farBlock t tiltedEnd) ∧
    (∀ h : 0 < (farBlock t tiltedEnd).length,
      (farBlock t tiltedEnd)[0]'h = firstRevDiamond.mapPt (ptAdd (((20 * (t - 1) : ℕ) : ℤ), 0))) ∧
    (∀ (i : ℕ) (hi : i < (farBlock t tiltedEnd).length) (a : Fin 4),
      ((farBlock t tiltedEnd)[i]'hi).site a ≠ (physScale t, 0) ∧
      (triAdj (physScale t, 0) (((farBlock t tiltedEnd)[i]'hi).site a) ↔ i = 8 ∧ a.val = 3) ∧
      hVal (((farBlock t tiltedEnd)[i]'hi).site a) ≤ 2 * physScale t - 1 ∧
      ∃ s : ℤ, 21 ≤ s ∧ s ≤ 20 * (t : ℤ) ∧
        triDist (((farBlock t tiltedEnd)[i]'hi).site a) (s, 0) ≤ 7) := by
  have hBspec : blockSpec (block9OfBool tiltedEnd) := block9OfBool_spec tiltedEnd
  have hBlen : (block9OfBool tiltedEnd).length = 9 := block9OfBool_length tiltedEnd
  have hFlen := farBlock_length t tiltedEnd
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · -- diamondValid for each diamond in farBlock
    intro i hi
    rw [farBlock_getElem t tiltedEnd hi]
    have h8i : 8 - i < (block9OfBool tiltedEnd).length := by omega
    have hdv := (isDiamondChain_of_blockSpec hBspec).1 (8 - i) h8i
    refine ⟨fun a b => ?_, ?_, fun a => ?_⟩
    · simp only [LatticeDiamond.site_reverse, LatticeDiamond.site_mapPt, triAdj_ptSub_const]
      constructor
      · constructor
        · intro h; exact revSlot_inj ((hdv.1 (revSlot a) (revSlot b)).1.mp (ptSub_const_inj _ h))
        · intro h; subst h; rfl
      · rw [(hdv.1 (revSlot a) (revSlot b)).2, diamondSlotAdj_revSlot]
    · change hVal (ptSub (physScale t, 0) ((block9OfBool tiltedEnd)[8 - i]'h8i).leftTip) =
             hVal (ptSub (physScale t, 0) ((block9OfBool tiltedEnd)[8 - i]'h8i).rightTip) + 3
      rw [hVal_ptSub_x, hVal_ptSub_x, hdv.2.1]; ring
    · simp only [LatticeDiamond.site_reverse, LatticeDiamond.site_mapPt]
      change hVal (ptSub (physScale t, 0) ((block9OfBool tiltedEnd)[8 - i]'h8i).rightTip) ≤
             hVal (ptSub (physScale t, 0) (((block9OfBool tiltedEnd)[8 - i]'h8i).site (revSlot a))) ∧
             hVal (ptSub (physScale t, 0) (((block9OfBool tiltedEnd)[8 - i]'h8i).site (revSlot a))) ≤
             hVal (ptSub (physScale t, 0) ((block9OfBool tiltedEnd)[8 - i]'h8i).leftTip)
      rw [hVal_ptSub_x, hVal_ptSub_x, hVal_ptSub_x]
      have ⟨h1, h2⟩ := hdv.2.2 (revSlot a)
      exact ⟨by linarith, by linarith⟩
  · -- consecutivePair in farBlock
    intro i hi
    rw [farBlock_getElem t tiltedEnd (by omega), farBlock_getElem t tiltedEnd hi]
    have hcon := (isDiamondChain_of_blockSpec hBspec).2 (8 - (i + 1)) (by omega)
    have hBeq : (block9OfBool tiltedEnd)[8 - (i + 1) + 1]'(by omega) =
        (block9OfBool tiltedEnd)[8 - i]'(by omega) := by congr 1; omega
    rw [hBeq] at hcon
    refine ⟨?_, fun a b => ?_⟩
    · change hVal (ptSub (physScale t, 0) ((block9OfBool tiltedEnd)[8 - i]'(by omega)).leftTip) + 1 ≤
             hVal (ptSub (physScale t, 0) ((block9OfBool tiltedEnd)[8 - (i + 1)]'(by omega)).rightTip)
      rw [hVal_ptSub_x, hVal_ptSub_x]; linarith [hcon.1]
    · simp only [LatticeDiamond.site_reverse, LatticeDiamond.site_mapPt, triAdj_ptSub_const]
      have ⟨hne, hadj⟩ := hcon.2 (revSlot b) (revSlot a)
      refine ⟨fun h => hne (ptSub_const_inj _ h).symm, ?_⟩
      constructor
      · intro h
        have ⟨hb, ha⟩ := hadj.mp (triAdj_symm h)
        fin_cases a <;> fin_cases b <;> simp [revSlot] at ha hb ⊢
      · intro ⟨ha, hb⟩
        have hra : (revSlot a).val = 0 := by fin_cases a <;> simp [revSlot] at ha ⊢
        have hrb : (revSlot b).val = 3 := by fin_cases b <;> simp [revSlot] at hb ⊢
        exact triAdj_symm (hadj.mpr ⟨hrb, hra⟩)
  · -- head of farBlock equals shifted `firstRevDiamond`
    intro hpos
    rw [farBlock_getElem t tiltedEnd hpos]
    have hlast : (block9OfBool tiltedEnd)[8 - 0]'(by omega) = ascDiamond (19, -1) := by
      have h := hBspec.2.1 (by omega)
      have heq : (block9OfBool tiltedEnd)[8 - 0]'(by omega) =
          (block9OfBool tiltedEnd)[(block9OfBool tiltedEnd).length - 1]'(by omega) := by
        congr 1; omega
      rw [heq]; exact h
    rw [hlast]
    have hpt : ∀ p : Point, ptSub (physScale t, 0) p =
        ptAdd (((20 * (t - 1) : ℕ) : ℤ), 0) (ptSub (21, 0) p) := by
      intro ⟨x, y⟩
      have htcast : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
      simp only [ptSub, ptAdd, physScale, Nat.cast_mul, Nat.cast_ofNat, htcast, Prod.mk.injEq]
      constructor <;> ring
    simp only [firstRevDiamond, LatticeDiamond.mapPt, LatticeDiamond.reverse, hpt]
  · -- endpoint & envelope checks
    intro i hi a
    rw [farBlock_getElem t tiltedEnd hi]
    simp only [LatticeDiamond.site_reverse, LatticeDiamond.site_mapPt]
    set j : Fin (block9OfBool tiltedEnd).length := ⟨8 - i, by omega⟩
    have hend := hBspec.2.2.2.1 j (revSlot a)
    have hh := hBspec.2.2.2.2.1 j (revSlot a)
    obtain ⟨k, hk⟩ := hBspec.2.2.2.2.2.2 j (revSlot a)
    dsimp only [j, Fin.getElem_fin] at hend hh hk
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have : ptSub (physScale t, 0) (((block9OfBool tiltedEnd)[8 - i]'(by omega)).site (revSlot a)) =
          ptSub (physScale t, 0) (0, 0) := by
        simpa [ptSub] using h
      exact hend.1 (ptSub_const_inj _ this)
    · have hadj_eq : triAdj (physScale t, 0)
          (ptSub (physScale t, 0) (((block9OfBool tiltedEnd)[8 - i]'(by omega)).site (revSlot a))) ↔
          triAdj (0, 0) (((block9OfBool tiltedEnd)[8 - i]'(by omega)).site (revSlot a)) := by
        have h0 : (physScale t, 0) = ptSub (physScale t, 0) (0, 0) := by simp [ptSub]
        rw [← triAdj_ptSub_const (physScale t, 0) (0, 0), ← h0]
      rw [hadj_eq, hend.2.2.1]
      constructor
      · intro ⟨hj0, hra0⟩
        have hi8 : i = 8 := by omega
        have ha3 : a.val = 3 := by fin_cases a <;> simp [revSlot] at hra0 ⊢
        exact ⟨hi8, ha3⟩
      · intro ⟨hi8, ha3⟩
        refine ⟨by omega, ?_⟩
        fin_cases a <;> simp [revSlot] at ha3 ⊢
    · rw [hVal_ptSub_x]
      linarith [hh.1, hh.2.2.1]
    · refine ⟨physScale t - ((k.val + 1 : ℕ) : ℤ), by unfold physScale; omega,
        by unfold physScale; omega, ?_⟩
      have hpt : (physScale t - ((k.val + 1 : ℕ) : ℤ), (0 : ℤ)) =
          ptSub (physScale t, 0) (((k.val + 1 : ℕ) : ℤ), 0) := by simp [ptSub]
      rw [hpt, triDist_ptSub_const]
      exact hk

theorem wireBlocks_length {t j : ℕ} (ht : 12 ≤ t) (hj : j ≤ t - 2) (ts te : Bool) :
    (wireBlocks t j ts te).length = 8 * t + 2 + j := by
  unfold wireBlocks
  rw [List.length_append, List.length_append, block9OfBool_length,
      (midBlocks_spec j (t - 2)).1, farBlock_length]
  have hmin : min j (t - 2) = j := min_eq_left hj
  rw [hmin]; omega

theorem wireBlocks_isDiamondChain {t j : ℕ} (ht : 12 ≤ t) (hj : j ≤ t - 2) (ts te : Bool) :
    isDiamondChain (wireBlocks t j ts te) := by
  have hNspec := block9OfBool_spec ts
  have hNlen := block9OfBool_length ts
  obtain ⟨_, hMch, hMend, _⟩ := midBlocks_spec j (t - 2)
  obtain ⟨hFch, hFhead, _⟩ := farBlock_spec ht te
  have hNM : isDiamondChain (block9OfBool ts ++ midBlocks j (t - 2)) := by
    apply isDiamondChain_append (isDiamondChain_of_blockSpec hNspec) hMch
    intro hA hB
    have hlast : (block9OfBool ts)[(block9OfBool ts).length - 1]'(by omega) =
        lastFwdDiamond.mapPt (ptAdd (20, 0)) := by
      rw [hNspec.2.1 hA]
      simp [ascDiamond, lastFwdDiamond, LatticeDiamond.mapPt, ptAdd]
    rw [hlast, (hMend (by omega)).2.1 hB]
    exact consecutivePair_shift_x 20 block_boundary_fwd_spec
  unfold wireBlocks
  apply isDiamondChain_append hNM hFch
  intro hA hB
  have hMpos : 0 < (midBlocks j (t - 2)).length := (hMend (by omega)).1
  have hlast : (block9OfBool ts ++ midBlocks j (t - 2))[(block9OfBool ts ++ midBlocks j (t - 2)).length - 1]'(by omega) =
      (midBlocks j (t - 2))[(midBlocks j (t - 2)).length - 1]'(by omega) := by
    rw [List.getElem_append_right (by rw [List.length_append]; omega)]
    congr 1; rw [List.length_append]; omega
  rw [hlast, (hMend (by omega)).2.2 hMpos, hFhead hB]
  have heq : t - 2 + 1 = t - 1 := by omega
  rw [heq]
  exact consecutivePair_shift_x _ block_boundary_rev_spec

theorem wireBlocks_endpoints {t j : ℕ} (ht : 12 ≤ t) (hj : j ≤ t - 2) (ts te : Bool)
    {i : ℕ} (hi : i < (wireBlocks t j ts te).length) (a : Fin 4) :
    ((wireBlocks t j ts te)[i]'hi).site a ≠ (0, 0) ∧
    ((wireBlocks t j ts te)[i]'hi).site a ≠ (physScale t, 0) ∧
    (triAdj (0, 0) (((wireBlocks t j ts te)[i]'hi).site a) ↔ i = 0 ∧ a.val = 0) ∧
    (triAdj (physScale t, 0) (((wireBlocks t j ts te)[i]'hi).site a) ↔
      i + 1 = (wireBlocks t j ts te).length ∧ a.val = 3) := by
  have hNspec := block9OfBool_spec ts
  have hNlen := block9OfBool_length ts
  have hFlen := farBlock_length t te
  have hch := wireBlocks_isDiamondChain ht hj ts te
  have hdslen := wireBlocks_length ht hj ts te
  have h0_lt : 0 < (wireBlocks t j ts te).length := by omega
  have hlast_lt : (wireBlocks t j ts te).length - 1 < (wireBlocks t j ts te).length := by omega
  have hlen_nm : (block9OfBool ts ++ midBlocks j (t - 2)).length = (wireBlocks t j ts te).length - 9 := by
    have : (wireBlocks t j ts te).length =
        (block9OfBool ts ++ midBlocks j (t - 2)).length + (farBlock t te).length := List.length_append
    omega
  have h0_eq : (wireBlocks t j ts te)[0]'h0_lt = (block9OfBool ts)[0]'(by omega) := by
    have h0' : 0 < ((block9OfBool ts ++ midBlocks j (t - 2)) ++ farBlock t te).length := h0_lt
    change ((block9OfBool ts ++ midBlocks j (t - 2)) ++ farBlock t te)[0]'h0' = _
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
  have hlast_eq : (wireBlocks t j ts te)[(wireBlocks t j ts te).length - 1]'hlast_lt =
      (farBlock t te)[8]'(by omega) := by
    have hl' : (wireBlocks t j ts te).length - 1 <
        ((block9OfBool ts ++ midBlocks j (t - 2)) ++ farBlock t te).length := hlast_lt
    change ((block9OfBool ts ++ midBlocks j (t - 2)) ++ farBlock t te)[(wireBlocks t j ts te).length - 1]'hl' = _
    rw [List.getElem_append_right (by omega)]
    congr 1; omega
  have h0_left : 1 ≤ hVal ((wireBlocks t j ts te)[0]'h0_lt).leftTip := by
    rw [h0_eq]; exact (hNspec.2.2.2.2.1 ⟨0, by omega⟩ ⟨0, by omega⟩).1
  have hlast_right : hVal ((wireBlocks t j ts te)[(wireBlocks t j ts te).length - 1]'hlast_lt).rightTip ≤
      2 * physScale t - 1 := by
    rw [hlast_eq]
    exact ((farBlock_spec ht te).2.2 8 (by omega) ⟨3, by omega⟩).2.2.1
  -- (a) Near center `(0, 0)`
  have hnear_chk : ((wireBlocks t j ts te)[i]'hi).site a ≠ (0, 0) ∧
      (triAdj (0, 0) (((wireBlocks t j ts te)[i]'hi).site a) ↔ i = 0 ∧ a.val = 0) := by
    by_cases hi0 : i = 0
    · subst hi0
      rw [h0_eq]
      have hend := hNspec.2.2.2.1 ⟨0, by omega⟩ a
      dsimp only [Fin.getElem_fin] at hend
      exact ⟨hend.1, hend.2.2.1⟩
    · have hmono := isDiamondChain_hVal_mono hch h0_lt hi (by omega)
      have hge1 : (1 : ℤ) ≤ ((i - 0 : ℕ) : ℤ) := by exact_mod_cast (show 1 ≤ i by omega)
      have hgap : 3 ≤ hVal (((wireBlocks t j ts te)[i]'hi).site a) - hVal (0, 0) := by
        have hsite := ((hch.1 i hi).2.2 a).1
        have h0 : hVal (0, 0) = 0 := rfl
        linarith
      have ⟨hne, hnadj⟩ := triAdj_of_hVal_gap hgap
      exact ⟨hne.symm, ⟨fun h => absurd h hnadj, fun ⟨h, _⟩ => absurd h hi0⟩⟩
  -- (b) Far center `(physScale t, 0)`
  have hfar_chk : ((wireBlocks t j ts te)[i]'hi).site a ≠ (physScale t, 0) ∧
      (triAdj (physScale t, 0) (((wireBlocks t j ts te)[i]'hi).site a) ↔
        i + 1 = (wireBlocks t j ts te).length ∧ a.val = 3) := by
    by_cases hilast : i + 1 = (wireBlocks t j ts te).length
    · have hieq : (wireBlocks t j ts te)[i]'hi = (farBlock t te)[8]'(by omega) := by
        rw [← hlast_eq]; congr 1; omega
      rw [hieq]
      have hend := (farBlock_spec ht te).2.2 8 (by omega) a
      exact ⟨hend.1, by rw [hend.2.1]; simp [hilast]⟩
    · have hmono := isDiamondChain_hVal_mono hch hi hlast_lt (by omega)
      have hge1 : (1 : ℤ) ≤ (((wireBlocks t j ts te).length - 1 - i : ℕ) : ℤ) := by
        exact_mod_cast (show 1 ≤ (wireBlocks t j ts te).length - 1 - i by omega)
      have hvi := (hch.1 i hi).2
      have hvl := (hch.1 ((wireBlocks t j ts te).length - 1) hlast_lt).2
      have hgap : 3 ≤ hVal (physScale t, 0) - hVal (((wireBlocks t j ts te)[i]'hi).site a) := by
        have hsite := (hvi.2 a).2
        have hph : hVal (physScale t, 0) = 2 * physScale t := by unfold hVal; ring
        linarith
      have ⟨hne, hnadj⟩ := triAdj_of_hVal_gap hgap
      exact ⟨hne, ⟨fun h => absurd (triAdj_symm h) hnadj, fun ⟨h, _⟩ => absurd h hilast⟩⟩
  exact ⟨hnear_chk.1, hfar_chk.1, hnear_chk.2, hfar_chk.2⟩

theorem wireBlocks_envelope {t j : ℕ} (ht : 12 ≤ t) (hj : j ≤ t - 2) (ts te : Bool)
    {i : ℕ} (hi : i < (wireBlocks t j ts te).length) (a : Fin 4) :
    -- (1) Full-wire envelope `[1, 20 * t]`
    (∃ s : ℤ, 1 ≤ s ∧ s ≤ 20 * (t : ℤ) ∧
      triDist (((wireBlocks t j ts te)[i]'hi).site a) (s, 0) ≤ 7) ∧
    -- (2) Near-end split at `i < 9` vs `9 ≤ i`
    (∀ h : i < 9, (wireBlocks t j ts te)[i]'hi =
      (block9OfBool ts)[i]'(by rw [block9OfBool_length]; exact h)) ∧
    (9 ≤ i → ∃ s : ℤ, 21 ≤ s ∧ s ≤ 20 * (t : ℤ) ∧
      triDist (((wireBlocks t j ts te)[i]'hi).site a) (s, 0) ≤ 7) ∧
    -- (3) Far-end split at `len - 9 ≤ i` vs `i < len - 9`
    ((wireBlocks t j ts te).length - 9 ≤ i →
      ∃ r : Fin 9, ((wireBlocks t j ts te)[i]'hi).site a =
        ptSub (physScale t, 0)
          (((block9OfBool te)[r.val]'(by rw [block9OfBool_length]; exact r.isLt)).site (revSlot a))) ∧
    (i < (wireBlocks t j ts te).length - 9 →
      ∃ s : ℤ, 1 ≤ s ∧ s ≤ 20 * ((t : ℤ) - 1) ∧
        triDist (((wireBlocks t j ts te)[i]'hi).site a) (s, 0) ≤ 7) := by
  have hNspec := block9OfBool_spec ts
  have hNlen := block9OfBool_length ts
  have hFlen := farBlock_length t te
  obtain ⟨_, _, _, hMenv⟩ := midBlocks_spec j (t - 2)
  obtain ⟨_, _, hFenv⟩ := farBlock_spec ht te
  have hlen_nm : (block9OfBool ts ++ midBlocks j (t - 2)).length = (wireBlocks t j ts te).length - 9 := by
    have : (wireBlocks t j ts te).length =
        (block9OfBool ts ++ midBlocks j (t - 2)).length + (farBlock t te).length := List.length_append
    omega
  have hi_app : i < ((block9OfBool ts ++ midBlocks j (t - 2)) ++ farBlock t te).length := hi
  have hnear_eq : ∀ h : i < 9, (wireBlocks t j ts te)[i]'hi =
      (block9OfBool ts)[i]'(by omega) := by
    intro h
    change ((block9OfBool ts ++ midBlocks j (t - 2)) ++ farBlock t te)[i]'hi_app = _
    rw [List.getElem_append_left (by rw [List.length_append, hNlen]; omega),
        List.getElem_append_left (by omega)]
  have hfar_eq : ∀ h : (wireBlocks t j ts te).length - 9 ≤ i,
      (wireBlocks t j ts te)[i]'hi =
        (farBlock t te)[i - (block9OfBool ts ++ midBlocks j (t - 2)).length]'(by omega) := by
    intro h
    change ((block9OfBool ts ++ midBlocks j (t - 2)) ++ farBlock t te)[i]'hi_app = _
    rw [List.getElem_append_right (by omega)]
  have hmid_eq : ∀ (h1 : 9 ≤ i) (h2 : i < (wireBlocks t j ts te).length - 9),
      (wireBlocks t j ts te)[i]'hi =
        (midBlocks j (t - 2))[i - 9]'(by rw [List.length_append, hNlen] at hlen_nm; omega) := by
    intro h1 h2
    change ((block9OfBool ts ++ midBlocks j (t - 2)) ++ farBlock t te)[i]'hi_app = _
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
    congr 1; omega
  have ht2 : ((t - 2 + 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
  have h_ge9 : 9 ≤ i → ∃ s : ℤ, 21 ≤ s ∧ s ≤ 20 * (t : ℤ) ∧
      triDist (((wireBlocks t j ts te)[i]'hi).site a) (s, 0) ≤ 7 := by
    intro h9
    by_cases hlt : i < (wireBlocks t j ts te).length - 9
    · rw [hmid_eq h9 hlt]
      obtain ⟨s, hs1, hs2, htd⟩ := hMenv (i - 9) (by rw [List.length_append, hNlen] at hlen_nm; omega) a
      exact ⟨s, hs1, by rw [ht2] at hs2; linarith, htd⟩
    · rw [hfar_eq (by omega)]
      have ⟨_, _, _, s, hs1, hs2, htd⟩ :=
        hFenv (i - (block9OfBool ts ++ midBlocks j (t - 2)).length) (by omega) a
      exact ⟨s, hs1, hs2, htd⟩
  have h_lt_far : i < (wireBlocks t j ts te).length - 9 →
      ∃ s : ℤ, 1 ≤ s ∧ s ≤ 20 * ((t : ℤ) - 1) ∧
        triDist (((wireBlocks t j ts te)[i]'hi).site a) (s, 0) ≤ 7 := by
    intro hlt
    by_cases h9 : i < 9
    · rw [hnear_eq h9]
      obtain ⟨k, hk⟩ := hNspec.2.2.2.2.2.2 ⟨i, by omega⟩ a
      exact ⟨((k.val + 1 : ℕ) : ℤ), by omega, by omega, hk⟩
    · rw [hmid_eq (by omega) hlt]
      obtain ⟨s, hs1, hs2, htd⟩ := hMenv (i - 9) (by rw [List.length_append, hNlen] at hlen_nm; omega) a
      exact ⟨s, by omega, by rw [ht2] at hs2; linarith, htd⟩
  have hlen_wb := wireBlocks_length ht hj ts te
  refine ⟨?_, hnear_eq, h_ge9, ?_, h_lt_far⟩
  · by_cases h9 : 9 ≤ i
    · obtain ⟨s, hs1, hs2, htd⟩ := h_ge9 h9
      exact ⟨s, by omega, hs2, htd⟩
    · have hlt_f : i < (wireBlocks t j ts te).length - 9 := by
        clear h_ge9 h_lt_far hMenv hFenv; omega
      obtain ⟨s, hs1, hs2, htd⟩ := h_lt_far hlt_f
      exact ⟨s, hs1, by linarith, htd⟩
  · intro hge
    rw [hfar_eq hge]
    set idx := i - (block9OfBool ts ++ midBlocks j (t - 2)).length
    have hidx : idx < (farBlock t te).length := by
      clear h_ge9 h_lt_far hMenv hFenv; omega
    have hidx9 : idx < 9 := by
      clear h_ge9 h_lt_far hMenv hFenv; omega
    rw [farBlock_getElem t te hidx]
    simp only [LatticeDiamond.site_reverse, LatticeDiamond.site_mapPt]
    exact ⟨⟨8 - idx, by omega⟩, rfl⟩

/-! ### 4.3 Full Physical Embedding (`embedNetwork`) & Abstract Network Isomorphism -/

/-- A single physical diamond wire between centers `u` and `v`. -/
structure EmbeddedWire where
  u : ℕ
  v : ℕ
  kind : WireKind
  diamonds : List LatticeDiamond
deriving DecidableEq, Repr

/-- Flat list of all `4 * diamonds.length` occupied sites of a wire. -/
def EmbeddedWire.sites (w : EmbeddedWire) : List Point :=
  w.diamonds.flatMap LatticeDiamond.sites

/-- Full physical triangular-lattice embedding of a diamond-wire network. -/
structure EmbeddedNetwork where
  centers : List Point
  wires : List EmbeddedWire
deriving DecidableEq, Repr

/-- Complete list of all occupied lattice sites: centers followed by all wire diamond sites. -/
def EmbeddedNetwork.allSites (net : EmbeddedNetwork) : List Point :=
  net.centers ++ net.wires.flatMap EmbeddedWire.sites

/-- Total number of diamonds across all wires. -/
def EmbeddedNetwork.totalDiamonds (net : EmbeddedNetwork) : ℕ :=
  (net.wires.map fun w => w.diamonds.length).sum

/-- Computable embedding of one coarse edge `e = (u, v, kind)` as a rotated & translated diamond wire. -/
def embedCoarseEdge (cs : List Point) (q t h : ℕ) (e : CoarseEdge) : EmbeddedWire :=
  let cu := cs.getD e.u (0, 0)
  let cv := cs.getD e.v (0, 0)
  let d := triDirOf cu cv
  let dOpp := oppDir d
  let tiltedStart := decide (d = centerRot q e.u)
  let tiltedEnd := decide (dOpp = centerRot q e.v)
  let raw := wireBlocks t (wireExtraBlocks h e.kind) tiltedStart tiltedEnd
  let origin := ptScale (physScale t) cu
  let placed := raw.map (LatticeDiamond.mapPt (fun p => ptAdd origin (rotN d.val p)))
  ⟨e.u, e.v, e.kind, placed⟩

/-- Complete computable Appendix B embedding of weighted triangular-lattice graph `G`. -/
def embedNetwork (G : SourceGraph) (q t h : ℕ) : EmbeddedNetwork :=
  let cs := coarseCenters G q
  let es := coarseEdges G q
  let centers := cs.map (ptScale (physScale t))
  let wires := es.map (embedCoarseEdge cs q t h)
  ⟨centers, wires⟩

/-- Structured address of an occupied site in an `EmbeddedNetwork`. -/
inductive SiteAddr
  | center (c : ℕ)
  | wire (w d : ℕ) (slot : Fin 4)
deriving DecidableEq, Repr

/-- Validity predicate for a `SiteAddr` in `net`. -/
def ValidAddr (net : EmbeddedNetwork) : SiteAddr → Prop
  | .center c => c < net.centers.length
  | .wire w d _ => ∃ (hw : w < net.wires.length), d < net.wires[w].diamonds.length

/-- Physical lattice coordinate at a `SiteAddr`. -/
def siteOfAddr (net : EmbeddedNetwork) : SiteAddr → Point
  | .center c => net.centers.getD c (0, 0)
  | .wire w d slot =>
      match net.wires[w]? with
      | some wr =>
          match wr.diamonds[d]? with
          | some dm => dm.site slot
          | none => (0, 0)
      | none => (0, 0)

/-- Abstract adjacency relation of the diamond-wire network:
    5 edges per diamond + `m + 1` connectors per wire (`m - 1` inter-diamond + `2` center-tip). -/
def abstractAdj (net : EmbeddedNetwork) (a b : SiteAddr) : Prop :=
  match a, b with
  | .wire w₁ d₁ s₁, .wire w₂ d₂ s₂ =>
      w₁ = w₂ ∧
      ((d₁ = d₂ ∧ diamondSlotAdj s₁ s₂ = true) ∨
       (d₂ = d₁ + 1 ∧ s₁.val = 3 ∧ s₂.val = 0) ∨
       (d₁ = d₂ + 1 ∧ s₁.val = 0 ∧ s₂.val = 3))
  | .center c, .wire w d s =>
      ∃ hw : w < net.wires.length,
        (c = net.wires[w].u ∧ d = 0 ∧ s.val = 0) ∨
        (c = net.wires[w].v ∧ d + 1 = net.wires[w].diamonds.length ∧ s.val = 3)
  | .wire w d s, .center c =>
      ∃ hw : w < net.wires.length,
        (c = net.wires[w].u ∧ d = 0 ∧ s.val = 0) ∨
        (c = net.wires[w].v ∧ d + 1 = net.wires[w].diamonds.length ∧ s.val = 3)
  | .center _, .center _ => False

/-- Ordered list of `4 * len` addresses for wire `w`. -/
def wireAddrs (w len : ℕ) : List SiteAddr :=
  (List.range len).flatMap fun d =>
    [.wire w d ⟨0, by omega⟩, .wire w d ⟨1, by omega⟩,
     .wire w d ⟨2, by omega⟩, .wire w d ⟨3, by omega⟩]

/-- Complete ordered list of all valid addresses, in exact 1-to-1 alignment with `net.allSites`. -/
def EmbeddedNetwork.allAddrs (net : EmbeddedNetwork) : List SiteAddr :=
  ((List.range net.centers.length).map SiteAddr.center) ++
  ((List.range net.wires.length).flatMap fun w =>
    wireAddrs w (net.wires.getD w ⟨0, 0, .path, []⟩).diamonds.length)

/-- Intended adjacency between flat site indices `i, j` of `net.allSites`. -/
def EmbeddedNetwork.intendedAdj (net : EmbeddedNetwork) (i j : ℕ) : Prop :=
  match net.allAddrs[i]?, net.allAddrs[j]? with
  | some a, some b => abstractAdj net a b
  | _, _ => False

/-! ### 4.4 Structural Alignment of `allAddrs` and `allSites` -/

lemma EmbeddedNetwork.allSites_eq_map_allAddrs (net : EmbeddedNetwork) :
    net.allSites = net.allAddrs.map (siteOfAddr net) := by
  unfold EmbeddedNetwork.allSites EmbeddedNetwork.allAddrs
  rw [List.map_append]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, siteOfAddr]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
  · rw [List.map_flatMap]
    have hflat : ∀ (ws : List EmbeddedWire) (offset : ℕ)
        (hmatch : ∀ k (hk : k < ws.length), net.wires[offset + k]? = some ws[k]),
        ws.flatMap EmbeddedWire.sites =
          ((List.range ws.length).flatMap fun k =>
            (wireAddrs (offset + k)
              (net.wires.getD (offset + k) ⟨0, 0, .path, []⟩).diamonds.length).map (siteOfAddr net)) := by
      intro ws
      induction ws with
      | nil => intro _ _; simp
      | cons w t ih =>
          intro offset hmatch
          rw [List.flatMap_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
            List.flatMap_map]
          congr 1
          · have hw0 : net.wires[offset]? = some w := by
              have h := hmatch 0 (by simp)
              simpa [List.getElem_cons_zero] using h
            have hget : net.wires.getD offset ⟨0, 0, .path, []⟩ = w := by
              rw [List.getD_eq_getElem?_getD, hw0, Option.getD_some]
            rw [Nat.add_zero, hget]
            unfold EmbeddedWire.sites wireAddrs
            rw [List.map_flatMap]
            have hdflat : ∀ (ds : List LatticeDiamond) (doff : ℕ)
                (hdmatch : ∀ d (hd : d < ds.length), w.diamonds[doff + d]? = some ds[d]),
                ds.flatMap LatticeDiamond.sites =
                  ((List.range ds.length).flatMap fun d =>
                    ([SiteAddr.wire offset (doff + d) ⟨0, by omega⟩,
                      SiteAddr.wire offset (doff + d) ⟨1, by omega⟩,
                      SiteAddr.wire offset (doff + d) ⟨2, by omega⟩,
                      SiteAddr.wire offset (doff + d) ⟨3, by omega⟩]).map (siteOfAddr net)) := by
              intro ds
              induction ds with
              | nil => intro _ _; simp
              | cons dm dt ihd =>
                  intro doff hdmatch
                  rw [List.flatMap_cons, List.length_cons, List.range_succ_eq_map,
                    List.flatMap_cons, List.flatMap_map]
                  congr 1
                  · have hdm : w.diamonds[doff]? = some dm := by
                      have h := hdmatch 0 (by simp)
                      simpa [List.getElem_cons_zero] using h
                    simp [LatticeDiamond.sites, siteOfAddr, hw0, hdm, LatticeDiamond.site]
                  · have hih := ihd (doff + 1) (fun d hd => by
                      have := hdmatch (d + 1) (by simp; omega)
                      simpa [Nat.add_assoc, Nat.add_comm 1 d] using this)
                    rw [hih]
                    congr 1; ext d; simp [Nat.add_assoc, Nat.add_comm 1 d]
            simpa using hdflat w.diamonds 0 (fun d hd => by
              simp [List.getElem?_eq_getElem hd])
          · have hih := ih (offset + 1) (fun k hk => by
              have := hmatch (k + 1) (by simp; omega)
              simpa [Nat.add_assoc, Nat.add_comm 1 k] using this)
            rw [hih]
            congr 1; ext k; simp [Nat.add_assoc, Nat.add_comm 1 k]
    simpa using hflat net.wires 0 (fun k hk => by simp [List.getElem?_eq_getElem hk])

lemma EmbeddedNetwork.allAddrs_nodup (net : EmbeddedNetwork) :
    net.allAddrs.Nodup := by
  unfold EmbeddedNetwork.allAddrs
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a _ b _ h; exact SiteAddr.center.inj h
  · rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro w _
      unfold wireAddrs
      rw [List.nodup_flatMap]
      refine ⟨fun d _ => by simp [List.nodup_cons, Fin.ext_iff], ?_⟩
      refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro d₁ d₂ _ _ hne a ha1 ha2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1 ha2
      rcases ha1 with rfl | rfl | rfl | rfl <;>
        rcases ha2 with h | h | h | h <;>
        exact hne (SiteAddr.wire.inj h).2.1
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro w₁ w₂ _ _ hne a ha1 ha2
      unfold wireAddrs at ha1 ha2
      rw [List.mem_flatMap] at ha1 ha2
      rcases ha1 with ⟨d₁, _, ha1⟩
      rcases ha2 with ⟨d₂, _, ha2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1 ha2
      rcases ha1 with rfl | rfl | rfl | rfl <;>
        rcases ha2 with h | h | h | h <;>
        exact hne (SiteAddr.wire.inj h).1
  · intro a ha b hb heq
    subst heq
    rw [List.mem_map] at ha
    rw [List.mem_flatMap] at hb
    rcases ha with ⟨c, _, rfl⟩
    rcases hb with ⟨w, _, hb⟩
    unfold wireAddrs at hb
    rw [List.mem_flatMap] at hb
    rcases hb with ⟨d, _, hb⟩
    simp at hb

lemma EmbeddedNetwork.mem_allAddrs_iff (net : EmbeddedNetwork) (a : SiteAddr) :
    a ∈ net.allAddrs ↔ ValidAddr net a := by
  cases a with
  | center c =>
      unfold EmbeddedNetwork.allAddrs ValidAddr
      rw [List.mem_append]
      constructor
      · rintro (h | h)
        · rw [List.mem_map] at h
          rcases h with ⟨c', hc', hEq⟩
          rw [List.mem_range] at hc'
          exact (SiteAddr.center.inj hEq) ▸ hc'
        · rw [List.mem_flatMap] at h
          rcases h with ⟨w, _, hw⟩
          unfold wireAddrs at hw
          rw [List.mem_flatMap] at hw
          rcases hw with ⟨d, _, hd⟩
          simp at hd
      · intro hc
        exact Or.inl (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)
  | wire w d slot =>
      unfold EmbeddedNetwork.allAddrs ValidAddr
      rw [List.mem_append]
      constructor
      · rintro (h | h)
        · rw [List.mem_map] at h; rcases h with ⟨c, _, hc⟩; cases hc
        · rw [List.mem_flatMap] at h
          rcases h with ⟨w', hw', hmem⟩
          rw [List.mem_range] at hw'
          unfold wireAddrs at hmem
          rw [List.mem_flatMap] at hmem
          rcases hmem with ⟨d', hd', hs⟩
          rw [List.mem_range] at hd'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          have hwd : w' = w ∧ d' = d := by
            rcases hs with h | h | h | h <;>
              exact ⟨(SiteAddr.wire.inj h).1.symm, (SiteAddr.wire.inj h).2.1.symm⟩
          have hw_eq : w' = w := hwd.1
          have hd_eq : d' = d := hwd.2
          subst hw_eq; subst hd_eq
          have hget : net.wires.getD w' ⟨0, 0, .path, []⟩ = net.wires[w'] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw', Option.getD_some]
          rw [hget] at hd'
          exact ⟨hw', hd'⟩
      · rintro ⟨hw, hd⟩
        refine Or.inr (List.mem_flatMap.mpr ⟨w, List.mem_range.mpr hw, ?_⟩)
        have hget : net.wires.getD w ⟨0, 0, .path, []⟩ = net.wires[w] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw, Option.getD_some]
        rw [hget]
        unfold wireAddrs
        refine List.mem_flatMap.mpr ⟨d, List.mem_range.mpr hd, ?_⟩
        fin_cases slot <;> simp

lemma EmbeddedNetwork.allSites_length_eq (net : EmbeddedNetwork) :
    net.allSites.length = net.centers.length + 4 * net.totalDiamonds := by
  unfold EmbeddedNetwork.allSites EmbeddedNetwork.totalDiamonds
  rw [List.length_append, List.length_flatMap]
  congr 1
  have hlen : ∀ ws : List EmbeddedWire,
      (ws.map fun w => w.sites.length).sum = 4 * (ws.map fun w => w.diamonds.length).sum := by
    intro ws
    induction ws with
    | nil => simp
    | cons w t ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        have hws : w.sites.length = 4 * w.diamonds.length := by
          unfold EmbeddedWire.sites
          rw [List.length_flatMap]
          have h4 : (w.diamonds.map fun d => d.sites.length) =
              List.replicate w.diamonds.length 4 := by
            apply List.ext_getElem
            · simp
            · intro i _ _; simp [LatticeDiamond.sites]
          rw [h4, List.sum_replicate, smul_eq_mul, mul_comm]
        omega
  exact hlen net.wires

/-! ### 4.5 Unified Arm Decomposition & Global Non-Interference Proof -/

/-- Algebraic identity equating the far-end local placement `S * u + rotN d ((S, 0) - p)`
    with the outward placement `S * v + rotN (oppDir d) p` from `v = u + triDir d`. -/
private lemma far_arm_placement_eq {cu cv : Point} (hadj : triAdj cu cv) (S : ℤ) (p : Point) :
    let d := triDirOf cu cv
    ptAdd (ptScale S cu) (rotN d.val (ptSub (S, 0) p)) =
      ptAdd (ptScale S cv) (rotN (oppDir d).val p) := by
  intro d
  have hcv : cv = ptAdd cu (triDir d) := (triAdj_ptAdd_triDirOf hadj).symm
  have hS : rotN d.val (S, 0) = ptScale S (triDir d) := by
    have : (S, 0) = ptScale S (1, 0) := by simp [ptScale]
    rw [this, rotN_ptScale, rotN_e0]
    congr 2; ext; exact Nat.mod_eq_of_lt d.isLt
  have hopp : rotN (oppDir d).val p = rotN d.val (ptScale (-1) p) := by
    have : (oppDir d).val = (d.val + 3) % 6 := rfl
    rw [this, rotN_mod, rotN_add, rotN_three]
  rw [hcv, ptScale_add, ptAdd_assoc, ← hS, hopp, ← rotN_ptAdd]
  congr 2
  rcases p with ⟨x, y⟩
  simp only [ptSub, ptAdd, ptScale, Prod.mk.injEq]; constructor <;> ring

private lemma rotN_e0_scale (d : Fin 6) (s : ℤ) :
    rotN d.val (s, 0) = ptScale s (triDir d) := by
  have h1 : (s, (0 : ℤ)) = ptScale s (1, 0) := by simp [ptScale]
  rw [h1, rotN_ptScale, rotN_e0]
  congr 2; ext; exact Nat.mod_eq_of_lt d.isLt

/-- **Unified Arm Decomposition (`wire_arm_decomp`)**:
    Given an embedded wire `w` (for coarse edge `e = (u, v, kind)`) and an endpoint `c ∈ {u, v}`
    with outgoing coarse direction `d_out` from `c`, EVERY site `p` of wire `w` satisfies:
    1. `triDist p (S * cs[c] + s * triDir d_out) ≤ 7` for some `1 ≤ s ≤ 20 * t`, AND
    2. EITHER `p` lies in the end-block attached to `c`,
       OR `p` is past the first block from `c`, with `21 ≤ s ≤ 20 * t`! -/
private lemma wire_arm_decomp (G : SourceGraph) {q t h : ℕ}
    (hq : 12 + G.maxWeight ≤ q) (ht : 12 ≤ t) (hh : 3 * h ≤ t - 2)
    {wIdx : ℕ} (hw : wIdx < (embedNetwork G q t h).wires.length)
    {dIdx : ℕ} (hd : dIdx < (embedNetwork G q t h).wires[wIdx].diamonds.length)
    (slot : Fin 4) {c : ℕ}
    (hinc : c = ((coarseEdges G q)[wIdx]'(by simpa [embedNetwork] using hw)).u ∨
            c = ((coarseEdges G q)[wIdx]'(by simpa [embedNetwork] using hw)).v) :
    let cs := coarseCenters G q
    let es := coarseEdges G q
    let e := es[wIdx]'(by simpa [embedNetwork] using hw)
    have hval := coarseEdges_valid G hq e (List.getElem_mem _)
    let d_orig := triDirOf (cs[e.u]'hval.1) (cs[e.v]'hval.2.1)
    let d_out := if c = e.u then d_orig else oppDir d_orig
    let hc : c < cs.length := by rcases hinc with rfl | rfl; exact hval.1; exact hval.2.1
    let p := ((embedNetwork G q t h).wires[wIdx].diamonds[dIdx]'hd).site slot
    (∃ s : ℤ, 1 ≤ s ∧ s ≤ 20 * (t : ℤ) ∧
      triDist p (ptAdd (ptScale (physScale t) (cs[c]'hc)) (ptScale s (triDir d_out))) ≤ 7) ∧
    ((∃ (r : Fin 9) (slot' : Fin 4),
        p = ptAdd (ptScale (physScale t) (cs[c]'hc))
          (rotN d_out.val
            (((block9OfBool (decide (d_out = centerRot q c)))[r.val]'(by
              rw [block9OfBool_length]; exact r.isLt)).site slot'))) ∨
     (∃ s : ℤ, 21 ≤ s ∧ s ≤ 20 * (t : ℤ) ∧
      triDist p (ptAdd (ptScale (physScale t) (cs[c]'hc)) (ptScale s (triDir d_out))) ≤ 7)) := by
  intro cs es e hval d_orig d_out hc p
  have ⟨hu, hv, hne, hadj, _, _⟩ := hval
  have hj : wireExtraBlocks h e.kind ≤ t - 2 := wireExtraBlocks_le ht hh e.kind
  have hgetU : cs.getD e.u (0, 0) = cs[e.u]'hu := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
  have hgetV : cs.getD e.v (0, 0) = cs[e.v]'hv := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
  set ts := decide (d_orig = centerRot q e.u)
  set te := decide (oppDir d_orig = centerRot q e.v)
  set raw := wireBlocks t (wireExtraBlocks h e.kind) ts te
  have hw_eq : (embedNetwork G q t h).wires[wIdx] = embedCoarseEdge cs q t h e := by
    simp [embedNetwork, cs, es, e]
  have hraw_len : (embedNetwork G q t h).wires[wIdx].diamonds.length = raw.length := by
    rw [hw_eq]; simp only [embedCoarseEdge, hgetU, hgetV, List.length_map]; rfl
  have hd_raw : dIdx < raw.length := hraw_len ▸ hd
  have hp_eq : p = ptAdd (ptScale (physScale t) (cs[e.u]'hu))
      (rotN d_orig.val ((raw[dIdx]'hd_raw).site slot)) := by
    dsimp only [p]
    have hdm : ((embedNetwork G q t h).wires[wIdx].diamonds[dIdx]'hd) =
        (raw[dIdx]'hd_raw).mapPt (fun q' => ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (rotN d_orig.val q')) := by
      simp only [hw_eq, embedCoarseEdge, hgetU, hgetV, List.getElem_map]; rfl
    rw [hdm, LatticeDiamond.site_mapPt]
  have henv := wireBlocks_envelope ht hj ts te hd_raw slot
  have hseg_u : ∀ s : ℤ,
      ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (rotN d_orig.val (s, 0)) =
      ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (ptScale s (triDir d_orig)) := by
    intro s; rw [rotN_e0_scale]
  have hseg_v : ∀ s : ℤ,
      ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (rotN d_orig.val (s, 0)) =
      ptAdd (ptScale (physScale t) (cs[e.v]'hv)) (ptScale (physScale t - s) (triDir (oppDir d_orig))) := by
    intro s
    have h1 : (s, (0 : ℤ)) = ptSub (physScale t, 0) (physScale t - s, 0) := by simp [ptSub]
    rw [h1, far_arm_placement_eq hadj (physScale t) (physScale t - s, 0), rotN_e0_scale]
  rcases hinc with hcu | hcv
  · -- Near endpoint `c = e.u`
    subst hcu
    have hdout : d_out = d_orig := by simp [d_out, e, es]
    simp only [hdout]
    constructor
    · obtain ⟨s, hs1, hs2, htd⟩ := henv.1
      refine ⟨s, hs1, hs2, ?_⟩
      rw [hp_eq, ← hseg_u s, triDist_ptAdd, triDist_rotN]
      exact htd
    · by_cases h9 : dIdx < 9
      · refine Or.inl ⟨⟨dIdx, h9⟩, slot, ?_⟩
        rw [hp_eq, henv.2.1 h9]
      · refine Or.inr ?_
        obtain ⟨s, hs1, hs2, htd⟩ := henv.2.2.1 (by omega)
        refine ⟨s, hs1, hs2, ?_⟩
        rw [hp_eq, ← hseg_u s, triDist_ptAdd, triDist_rotN]
        exact htd
  · -- Far endpoint `c = e.v`
    subst hcv
    have hdout : d_out = oppDir d_orig := by
      have hne' : ((coarseEdges G q)[wIdx]'(by simpa [embedNetwork] using hw)).v ≠ e.u := hne.symm
      simp [d_out, hne']
    simp only [hdout]
    constructor
    · obtain ⟨s, hs1, hs2, htd⟩ := henv.1
      refine ⟨physScale t - s, by unfold physScale; omega, by unfold physScale; omega, ?_⟩
      rw [hp_eq, ← hseg_v s, triDist_ptAdd, triDist_rotN]
      exact htd
    · by_cases hfar : raw.length - 9 ≤ dIdx
      · obtain ⟨r, hr⟩ := henv.2.2.2.1 hfar
        refine Or.inl ⟨r, revSlot slot, ?_⟩
        rw [hp_eq, hr, far_arm_placement_eq hadj]
      · refine Or.inr ?_
        have hlt_raw : dIdx < (wireBlocks t (wireExtraBlocks h e.kind) ts te).length - 9 := by
          change dIdx < raw.length - 9; omega
        obtain ⟨s, hs1, hs2, htd⟩ := henv.2.2.2.2 hlt_raw
        refine ⟨physScale t - s, by unfold physScale; omega, by unfold physScale; omega, ?_⟩
        rw [hp_eq, ← hseg_v s, triDist_ptAdd, triDist_rotN]
        exact htd

/-- Helper: cross-arm separation at a canonical junction after rotating by `6 - r`. -/
private lemma junction_rotated_arms_sep (r d₁ d₂ : Fin 6)
    (hd₁ : d₁ ∈ tripleAt r) (hd₂ : d₂ ∈ tripleAt r) (hne : d₁ ≠ d₂)
    (r₁ r₂ : Fin 9) (s₁ s₂ : Fin 4) (org : Point) :
    let p₁ := ptAdd org (rotN d₁.val
      (((block9OfBool (decide (d₁ = r)))[r₁.val]'(by rw [block9OfBool_length]; exact r₁.isLt)).site s₁))
    let p₂ := ptAdd org (rotN d₂.val
      (((block9OfBool (decide (d₂ = r)))[r₂.val]'(by rw [block9OfBool_length]; exact r₂.isLt)).site s₂))
    p₁ ≠ p₂ ∧ ¬triAdj p₁ p₂ := by
  intro p₁ p₂
  let rot := 6 - r.val
  have hshift : ∀ a b : Point,
      (ptAdd org a ≠ ptAdd org b ∧ ¬triAdj (ptAdd org a) (ptAdd org b)) ↔
      (rotN rot a ≠ rotN rot b ∧ ¬triAdj (rotN rot a) (rotN rot b)) := by
    intro a b
    rw [ne_eq, ptAdd_left_inj, triAdj_ptAdd, triAdj_rotN]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 (rotN_inj rot h), h2⟩,
           fun ⟨h1, h2⟩ => ⟨fun h => h1 (congrArg (rotN rot) h), h2⟩⟩
  rw [hshift]
  rw [← rotN_add, ← rotN_add, ← rotN_mod (rot + d₁.val), ← rotN_mod (rot + d₂.val)]
  rw [mem_tripleAt_iff] at hd₁ hd₂
  have hiff1 : d₁ = r ↔ (rot + d₁.val) % 6 = 0 := by
    constructor
    · intro h; subst h; omega
    · intro h; ext; omega
  have hiff2 : d₂ = r ↔ (rot + d₂.val) % 6 = 0 := by
    constructor
    · intro h; subst h; omega
    · intro h; ext; omega
  have hk1 : (rot + d₁.val) % 6 = 0 ∨ (rot + d₁.val) % 6 = 1 ∨ (rot + d₁.val) % 6 = 3 := by omega
  have hk2 : (rot + d₂.val) % 6 = 0 ∨ (rot + d₂.val) % 6 = 1 ∨ (rot + d₂.val) % 6 = 3 := by omega
  have hkne : (rot + d₁.val) % 6 ≠ (rot + d₂.val) % 6 := by
    intro h; apply hne; ext; omega
  have h01 := junction_arm01_sep ⟨r₁.val, by simp [junctionArm0, block9t]⟩
    ⟨r₂.val, by simp [junctionArm1, block9s]⟩ s₁ s₂
  have h02 := junction_arm02_sep ⟨r₁.val, by simp [junctionArm0, block9t]⟩
    ⟨r₂.val, by simp [junctionArm2, block9s]⟩ s₁ s₂
  have h12 := junction_arm12_sep ⟨r₁.val, by simp [junctionArm1, block9s]⟩
    ⟨r₂.val, by simp [junctionArm2, block9s]⟩ s₁ s₂
  have h10 := junction_arm01_sep ⟨r₂.val, by simp [junctionArm0, block9t]⟩
    ⟨r₁.val, by simp [junctionArm1, block9s]⟩ s₂ s₁
  have h20 := junction_arm02_sep ⟨r₂.val, by simp [junctionArm0, block9t]⟩
    ⟨r₁.val, by simp [junctionArm2, block9s]⟩ s₂ s₁
  have h21 := junction_arm12_sep ⟨r₂.val, by simp [junctionArm1, block9s]⟩
    ⟨r₁.val, by simp [junctionArm2, block9s]⟩ s₂ s₁
  dsimp only [Fin.getElem_fin] at h01 h02 h12 h10 h20 h21
  simp only [junctionArm0, junctionArm1, junctionArm2, List.getElem_map,
    LatticeDiamond.site_mapPt] at h01 h02 h12 h10 h20 h21
  rcases hk1 with h1 | h1 | h1 <;> rcases hk2 with h2 | h2 | h2
  · exact absurd (h1.trans h2.symm) hkne
  · rw [h1, h2]
    have hd1r : d₁ = r := hiff1.mpr h1
    have hd2r : d₂ ≠ r := fun h => by rw [hiff2.mp h] at h2; omega
    simp only [hd1r, hd2r, decide_true, decide_false, block9OfBool, ↓reduceIte, rotN_zero]; exact h01
  · rw [h1, h2]
    have hd1r : d₁ = r := hiff1.mpr h1
    have hd2r : d₂ ≠ r := fun h => by rw [hiff2.mp h] at h2; omega
    simp only [hd1r, hd2r, decide_true, decide_false, block9OfBool, ↓reduceIte, rotN_zero]; exact h02
  · rw [h1, h2]
    have hd2r : d₂ = r := hiff2.mpr h2
    have hd1r : d₁ ≠ r := fun h => by rw [hiff1.mp h] at h1; omega
    simp only [hd1r, hd2r, decide_true, decide_false, block9OfBool, ↓reduceIte, rotN_zero]
    exact ⟨h10.1.symm, fun h => h10.2 (triAdj_symm h)⟩
  · exact absurd (h1.trans h2.symm) hkne
  · rw [h1, h2]
    have hd1r : d₁ ≠ r := fun h => by rw [hiff1.mp h] at h1; omega
    have hd2r : d₂ ≠ r := fun h => by rw [hiff2.mp h] at h2; omega
    simp only [hd1r, hd2r, decide_false, block9OfBool]; exact h12
  · rw [h1, h2]
    have hd2r : d₂ = r := hiff2.mpr h2
    have hd1r : d₁ ≠ r := fun h => by rw [hiff1.mp h] at h1; omega
    simp only [hd1r, hd2r, decide_true, decide_false, block9OfBool, ↓reduceIte, rotN_zero]
    exact ⟨h20.1.symm, fun h => h20.2 (triAdj_symm h)⟩
  · rw [h1, h2]
    have hd1r : d₁ ≠ r := fun h => by rw [hiff1.mp h] at h1; omega
    have hd2r : d₂ ≠ r := fun h => by rw [hiff2.mp h] at h2; omega
    simp only [hd1r, hd2r, decide_false, block9OfBool]
    exact ⟨h21.1.symm, fun h => h21.2 (triAdj_symm h)⟩
  · exact absurd (h1.trans h2.symm) hkne

/-- **Core Embedding Theorem on `SiteAddr`**:
    For ALL valid addresses `a, b` of `net := embedNetwork G q t h`:
    1. `siteOfAddr net a = siteOfAddr net b ↔ a = b` (global injectivity / no overlapping sites!)
    2. `triAdj (siteOfAddr net a) (siteOfAddr net b) ↔ abstractAdj net a b` (exact induced-edge isomorphism!). -/
theorem embedNetwork_addr_spec (G : SourceGraph) {q t h : ℕ}
    (hq : 12 + G.maxWeight ≤ q) (ht : 12 ≤ t) (hh : 3 * h ≤ t - 2)
    {a b : SiteAddr} (ha : ValidAddr (embedNetwork G q t h) a)
    (hb : ValidAddr (embedNetwork G q t h) b) :
    (siteOfAddr (embedNetwork G q t h) a = siteOfAddr (embedNetwork G q t h) b ↔ a = b) ∧
    (triAdj (siteOfAddr (embedNetwork G q t h) a) (siteOfAddr (embedNetwork G q t h) b) ↔
      abstractAdj (embedNetwork G q t h) a b) := by
  let net := embedNetwork G q t h
  let cs := coarseCenters G q
  let es := coarseEdges G q
  have hq12 : 12 ≤ q := by omega
  have hS : 241 ≤ physScale t := by unfold physScale; omega
  have hSnn : 0 ≤ physScale t := by omega
  have hsite_c : ∀ {c : ℕ} (hc : c < net.centers.length),
      siteOfAddr net (.center c) = ptScale (physScale t) (cs[c]'(by simpa [net, embedNetwork] using hc)) := by
    intro c hc
    simp only [siteOfAddr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
    simp [net, embedNetwork, cs]
  have hsite_w : ∀ {w d : ℕ} {slot : Fin 4} (hw : w < net.wires.length)
      (hd : d < net.wires[w].diamonds.length),
      siteOfAddr net (.wire w d slot) = (net.wires[w].diamonds[d]'hd).site slot := by
    intro w d slot hw hd
    simp only [siteOfAddr, List.getElem?_eq_getElem hw, List.getElem?_eq_getElem hd]
  -- Helper: center vs wire separation & exact tip incidence
  have hcenter_wire : ∀ {c w d : ℕ} {slot : Fin 4}
      (hc : c < net.centers.length) (hw : w < net.wires.length)
      (hd : d < net.wires[w].diamonds.length),
      siteOfAddr net (.center c) ≠ siteOfAddr net (.wire w d slot) ∧
      (triAdj (siteOfAddr net (.center c)) (siteOfAddr net (.wire w d slot)) ↔
        (c = net.wires[w].u ∧ d = 0 ∧ slot.val = 0) ∨
        (c = net.wires[w].v ∧ d + 1 = net.wires[w].diamonds.length ∧ slot.val = 3)) := by
    intro c w d slot hc hw hd
    have hc_cs : c < cs.length := by simpa [net, embedNetwork] using hc
    have hw_es : w < es.length := by simpa [net, embedNetwork] using hw
    set e := es[w]'hw_es
    have hval := coarseEdges_valid G hq e (List.getElem_mem _)
    obtain ⟨hu, hv, hne_uv, hadj_uv, _, _⟩ := hval
    have hw_eq : net.wires[w] = embedCoarseEdge cs q t h e := by
      simp [net, embedNetwork, cs, es, e]
    have hwu : net.wires[w].u = e.u := by simp [hw_eq, embedCoarseEdge]
    have hwv : net.wires[w].v = e.v := by simp [hw_eq, embedCoarseEdge]
    have hgetU : cs.getD e.u (0, 0) = cs[e.u]'hu := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
    have hgetV : cs.getD e.v (0, 0) = cs[e.v]'hv := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
    set dir := triDirOf (cs[e.u]'hu) (cs[e.v]'hv)
    set ts := decide (dir = centerRot q e.u)
    set te := decide (oppDir dir = centerRot q e.v)
    set raw := wireBlocks t (wireExtraBlocks h e.kind) ts te
    have hj : wireExtraBlocks h e.kind ≤ t - 2 := wireExtraBlocks_le ht hh e.kind
    have hraw_len : net.wires[w].diamonds.length = raw.length := by
      rw [hw_eq]; simp only [embedCoarseEdge, hgetU, hgetV, List.length_map]; rfl
    have hd_raw : d < raw.length := hraw_len ▸ hd
    have hp_eq : siteOfAddr net (.wire w d slot) =
        ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (rotN dir.val ((raw[d]'hd_raw).site slot)) := by
      rw [hsite_w hw hd]
      have hdm : net.wires[w].diamonds[d]'hd =
          (raw[d]'hd_raw).mapPt (fun q' => ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (rotN dir.val q')) := by
        simp only [hw_eq, embedCoarseEdge, hgetU, hgetV, List.getElem_map]; rfl
      rw [hdm, LatticeDiamond.site_mapPt]
    rw [hsite_c hc, hp_eq, hwu, hwv, hraw_len]
    by_cases hcu : c = e.u
    · subst hcu
      have hne_c : e.u ≠ e.v := hne_uv
      have h0 : ptScale (physScale t) (cs[e.u]'hu) =
          ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (rotN dir.val (0, 0)) := by
        rw [rotN_zero_pt, ptAdd_zero_right]
      have hend := wireBlocks_endpoints ht hj ts te hd_raw slot
      refine ⟨?_, ?_⟩
      · intro heq
        have heq' : ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (rotN dir.val (0, 0)) =
            ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (rotN dir.val ((raw[d]'hd_raw).site slot)) :=
          h0.symm.trans heq
        exact hend.1 (rotN_inj dir.val ((ptAdd_left_inj _ _ _).mp heq').symm)
      · have hadj_eq : triAdj (ptScale (physScale t) (cs[e.u]'hu))
            (ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (rotN dir.val ((raw[d]'hd_raw).site slot))) ↔
            triAdj (0, 0) ((raw[d]'hd_raw).site slot) := by
          conv_rhs =>
            rw [← triAdj_rotN dir.val, ← triAdj_ptAdd (ptScale (physScale t) (cs[e.u]'hu)),
                rotN_zero_pt, ptAdd_zero_right]
        rw [hadj_eq, hend.2.2.1]
        simp [hne_c]
    · by_cases hcv : c = e.v
      · subst hcv
        have hS_pt : ptScale (physScale t) (cs[e.v]'hv) =
            ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (rotN dir.val (physScale t, 0)) := by
          have hcv_eq : cs[e.v]'hv = ptAdd (cs[e.u]'hu) (triDir dir) :=
            (triAdj_ptAdd_triDirOf hadj_uv).symm
          rw [hcv_eq, ptScale_add, rotN_e0_scale]
        have hend := wireBlocks_endpoints ht hj ts te hd_raw slot
        refine ⟨?_, ?_⟩
        · rw [hS_pt]
          intro heq
          exact hend.2.1 (rotN_inj dir.val ((ptAdd_left_inj _ _ _).mp heq).symm)
        · rw [hS_pt, triAdj_ptAdd, triAdj_rotN, hend.2.2.2]
          simp [hcu, raw]
      · -- Center `c` is NOT incident to wire `w`! `triDist ≥ S - 7 ≥ 234 ≥ 2`!
        have hinjC := List.nodup_iff_injective_getElem.mp (coarseCenters_nodup G hq12)
        have hne_ca : cs[c]'hc_cs ≠ cs[e.u]'hu := fun h =>
          hcu (Fin.mk.inj (hinjC (a₁ := ⟨c, hc_cs⟩) (a₂ := ⟨e.u, hu⟩) h))
        have hne_cb : cs[c]'hc_cs ≠ cs[e.v]'hv := fun h =>
          hcv (Fin.mk.inj (hinjC (a₁ := ⟨c, hc_cs⟩) (a₂ := ⟨e.v, hv⟩) h))
        obtain ⟨s, hs1, hs2, htd⟩ := (wireBlocks_envelope ht hj ts te hd_raw slot).1
        have hseg : ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (rotN dir.val (s, 0)) =
            ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (ptScale s (ptSub (cs[e.v]'hv) (cs[e.u]'hu))) := by
          rw [triAdj_triDirOf hadj_uv, rotN_e0_scale]
        have hsep_seg := point_off_unit_segment_triDist hadj_uv hne_ca hne_cb hSnn
          (show 0 ≤ s by omega) (show s ≤ physScale t by unfold physScale; omega)
        have htd' : triDist (ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (rotN dir.val ((raw[d]'hd_raw).site slot)))
            (ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (ptScale s (ptSub (cs[e.v]'hv) (cs[e.u]'hu)))) ≤ 7 := by
          rw [← hseg, triDist_ptAdd, triDist_rotN]; exact htd
        have htri := triDist_triangle
          (ptScale (physScale t) (cs[c]'hc_cs))
          (ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (rotN dir.val ((raw[d]'hd_raw).site slot)))
          (ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (ptScale s (ptSub (cs[e.v]'hv) (cs[e.u]'hu))))
        have hdist2 : 2 ≤ triDist (ptScale (physScale t) (cs[c]'hc_cs))
            (ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (rotN dir.val ((raw[d]'hd_raw).site slot))) := by
          linarith
        refine ⟨?_, ?_⟩
        · intro heq
          have : triDist (ptScale (physScale t) (cs[c]'hc_cs))
              (ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (rotN dir.val ((raw[d]'hd_raw).site slot))) = 0 :=
            (triDist_eq_zero_iff _ _).mpr heq
          omega
        · simp only [hcu, hcv, false_and, or_self, iff_false]
          rw [triAdj_iff_triDist_eq_one]; omega
  -- Now dispatch all 4 combinations of `(a, b)`!
  cases a with
  | center c₁ =>
      cases b with
      | center c₂ =>
          have ha' : c₁ < net.centers.length := ha
          have hb' : c₂ < net.centers.length := hb
          rw [hsite_c ha', hsite_c hb']
          have hc₁ : c₁ < cs.length := by simpa [net, embedNetwork] using ha'
          have hc₂ : c₂ < cs.length := by simpa [net, embedNetwork] using hb'
          refine ⟨?_, ?_⟩
          · constructor
            · intro heq
              have h0 : triDist (ptScale (physScale t) (cs[c₁]'hc₁)) (ptScale (physScale t) (cs[c₂]'hc₂)) = 0 :=
                (triDist_eq_zero_iff _ _).mpr heq
              rw [triDist_ptScale _ hSnn] at h0
              have hd0 : triDist (cs[c₁]'hc₁) (cs[c₂]'hc₂) = 0 := by nlinarith
              have hcs_eq := (triDist_eq_zero_iff _ _).mp hd0
              have hinjC := List.nodup_iff_injective_getElem.mp (coarseCenters_nodup G hq12)
              have hc_eq : c₁ = c₂ := Fin.mk.inj (hinjC (a₁ := ⟨c₁, hc₁⟩) (a₂ := ⟨c₂, hc₂⟩) hcs_eq)
              rw [hc_eq]
            · intro h; cases h; rfl
          · simp only [abstractAdj, iff_false]
            rw [triAdj_iff_triDist_eq_one, triDist_ptScale _ hSnn]
            have hnn := triDist_nonneg (cs[c₁]'hc₁) (cs[c₂]'hc₂)
            have : triDist (cs[c₁]'hc₁) (cs[c₂]'hc₂) = 0 ∨ 1 ≤ triDist (cs[c₁]'hc₁) (cs[c₂]'hc₂) := by omega
            rcases this with h0 | h1 <;> nlinarith
      | wire w d slot =>
          obtain ⟨hw, hd⟩ := hb
          have ⟨hne, hadj⟩ := hcenter_wire (slot := slot) ha hw hd
          refine ⟨⟨fun h => absurd h hne, fun h => nomatch h⟩, ?_⟩
          rw [hadj]
          exact ⟨fun h => ⟨hw, h⟩, fun ⟨_, h⟩ => h⟩
  | wire w₁ d₁ s₁ =>
      cases b with
      | center c =>
          obtain ⟨hw, hd⟩ := ha
          have ⟨hne, hadj⟩ := hcenter_wire (slot := s₁) hb hw hd
          refine ⟨⟨fun h => absurd h.symm hne, fun h => nomatch h⟩, ?_⟩
          constructor
          · intro h; exact ⟨hw, hadj.mp (triAdj_symm h)⟩
          · intro ⟨_, h⟩; exact triAdj_symm (hadj.mpr h)
      | wire w₂ d₂ s₂ =>
          obtain ⟨hw₁, hd₁⟩ := ha
          obtain ⟨hw₂, hd₂⟩ := hb
          by_cases hw_eq : w₁ = w₂
          · -- Same wire: direct corollary of `wireBlocks_isDiamondChain` + `isDiamondChain_spec`!
            subst hw_eq
            have hw_es : w₁ < es.length := by simpa [net, embedNetwork] using hw₁
            set e := es[w₁]'hw_es
            have ⟨hu, hv, _, _, _, _⟩ := coarseEdges_valid G hq e (List.getElem_mem _)
            have hw_def : net.wires[w₁] = embedCoarseEdge cs q t h e := by
              simp [net, embedNetwork, cs, es, e]
            have hgetU : cs.getD e.u (0, 0) = cs[e.u]'hu := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
            have hgetV : cs.getD e.v (0, 0) = cs[e.v]'hv := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
            set dir := triDirOf (cs[e.u]'hu) (cs[e.v]'hv)
            set ts := decide (dir = centerRot q e.u)
            set te := decide (oppDir dir = centerRot q e.v)
            set raw := wireBlocks t (wireExtraBlocks h e.kind) ts te
            have hj : wireExtraBlocks h e.kind ≤ t - 2 := wireExtraBlocks_le ht hh e.kind
            have hraw_len : net.wires[w₁].diamonds.length = raw.length := by
              rw [hw_def]; simp only [embedCoarseEdge, hgetU, hgetV, List.length_map]; rfl
            have hd₁' : d₁ < raw.length := hraw_len ▸ hd₁
            have hd₂' : d₂ < raw.length := hraw_len ▸ hd₂
            have hp₁ : siteOfAddr net (.wire w₁ d₁ s₁) =
                ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (rotN dir.val ((raw[d₁]'hd₁').site s₁)) := by
              rw [hsite_w hw₁ hd₁]
              have hdm : net.wires[w₁].diamonds[d₁]'hd₁ =
                  (raw[d₁]'hd₁').mapPt (fun q' => ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (rotN dir.val q')) := by
                simp only [hw_def, embedCoarseEdge, hgetU, hgetV, List.getElem_map]; rfl
              rw [hdm, LatticeDiamond.site_mapPt]
            have hp₂ : siteOfAddr net (.wire w₁ d₂ s₂) =
                ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (rotN dir.val ((raw[d₂]'hd₂').site s₂)) := by
              rw [hsite_w hw₁ hd₂]
              have hdm : net.wires[w₁].diamonds[d₂]'hd₂ =
                  (raw[d₂]'hd₂').mapPt (fun q' => ptAdd (ptScale (physScale t) (cs[e.u]'hu)) (rotN dir.val q')) := by
                simp only [hw_def, embedCoarseEdge, hgetU, hgetV, List.getElem_map]; rfl
              rw [hdm, LatticeDiamond.site_mapPt]
            rw [hp₁, hp₂, ptAdd_left_inj, triAdj_ptAdd, triAdj_rotN]
            have ⟨hsite, hadj⟩ := isDiamondChain_spec (wireBlocks_isDiamondChain ht hj ts te)
              hd₁' hd₂' s₁ s₂
            refine ⟨?_, ?_⟩
            · constructor
              · intro heq
                have ⟨hd_eq, hs_eq⟩ := hsite.mp (rotN_inj dir.val heq)
                rw [hd_eq, hs_eq]
              · intro heq; rcases SiteAddr.wire.inj heq with ⟨_, rfl, rfl⟩; rfl
            · rw [hadj]; simp [abstractAdj]
          · -- Different wires `w₁ ≠ w₂`! Show `site₁ ≠ site₂ ∧ ¬triAdj site₁ site₂`.
            have hw₁_es : w₁ < es.length := by simpa [net, embedNetwork] using hw₁
            have hw₂_es : w₂ < es.length := by simpa [net, embedNetwork] using hw₂
            set e₁ := es[w₁]'hw₁_es
            set e₂ := es[w₂]'hw₂_es
            have hval₁ := coarseEdges_valid G hq e₁ (List.getElem_mem _)
            have hval₂ := coarseEdges_valid G hq e₂ (List.getElem_mem _)
            obtain ⟨hu₁, hv₁, hne₁, hadj₁, hdU₁, hdV₁⟩ := hval₁
            obtain ⟨hu₂, hv₂, hne₂, hadj₂, hdU₂, hdV₂⟩ := hval₂
            have hsep_pair : siteOfAddr net (.wire w₁ d₁ s₁) ≠ siteOfAddr net (.wire w₂ d₂ s₂) ∧
                ¬triAdj (siteOfAddr net (.wire w₁ d₁ s₁)) (siteOfAddr net (.wire w₂ d₂ s₂)) := by
              by_cases hshare : (e₁.u = e₂.u ∨ e₁.u = e₂.v) ∨ (e₁.v = e₂.u ∨ e₁.v = e₂.v)
              · -- Shared center `c`!
                have hex_c : ∃ c : ℕ, (c = e₁.u ∨ c = e₁.v) ∧ (c = e₂.u ∨ c = e₂.v) := by
                  rcases hshare with (h | h) | (h | h)
                  · exact ⟨e₁.u, Or.inl rfl, Or.inl h⟩
                  · exact ⟨e₁.u, Or.inl rfl, Or.inr h⟩
                  · exact ⟨e₁.v, Or.inr rfl, Or.inl h⟩
                  · exact ⟨e₁.v, Or.inr rfl, Or.inr h⟩
                obtain ⟨c, hc₁, hc₂⟩ := hex_c
                have hdec₁ := wire_arm_decomp G hq ht hh hw₁ hd₁ s₁ hc₁
                have hdec₂ := wire_arm_decomp G hq ht hh hw₂ hd₂ s₂ hc₂
                dsimp only at hdec₁ hdec₂
                set hc_cs : c < cs.length := by rcases hc₁ with rfl | rfl; exact hu₁; exact hv₁
                set d₁_orig := triDirOf (cs[e₁.u]'hu₁) (cs[e₁.v]'hv₁)
                set d₂_orig := triDirOf (cs[e₂.u]'hu₂) (cs[e₂.v]'hv₂)
                set d₁_out := if c = e₁.u then d₁_orig else oppDir d₁_orig
                set d₂_out := if c = e₂.u then d₂_orig else oppDir d₂_orig
                have hd₁_mem : d₁_out ∈ tripleAt (centerRot q c) := by
                  dsimp only [d₁_out]
                  rcases hc₁ with rfl | rfl
                  · simp only [↓reduceIte]; exact hdU₁
                  · simp only [hne₁.symm, ↓reduceIte]; exact hdV₁
                have hd₂_mem : d₂_out ∈ tripleAt (centerRot q c) := by
                  dsimp only [d₂_out]
                  rcases hc₂ with rfl | rfl
                  · simp only [↓reduceIte]; exact hdU₂
                  · simp only [hne₂.symm, ↓reduceIte]; exact hdV₂
                have hd_ne : d₁_out ≠ d₂_out := by
                  intro hdeq
                  have hother : ∀ (e : CoarseEdge) (hu : e.u < cs.length) (hv : e.v < cs.length),
                      e.u ≠ e.v → triAdj (cs[e.u]'hu) (cs[e.v]'hv) →
                      (c = e.u ∨ c = e.v) →
                      ∃ w : ℕ, ∃ hw : w < cs.length,
                        e.unorderedPair = (min c w, max c w) ∧
                        cs[w]'hw = ptAdd (cs[c]'hc_cs)
                          (triDir (if c = e.u then triDirOf (cs[e.u]'hu) (cs[e.v]'hv)
                                   else oppDir (triDirOf (cs[e.u]'hu) (cs[e.v]'hv)))) := by
                    intro e hu hv hne hadj hinc
                    rcases hinc with rfl | rfl
                    · refine ⟨e.v, hv, by unfold CoarseEdge.unorderedPair; rfl, ?_⟩
                      simp only [↓reduceIte]; exact (triAdj_ptAdd_triDirOf hadj).symm
                    · refine ⟨e.u, hu, by unfold CoarseEdge.unorderedPair; simp [min_comm, max_comm], ?_⟩
                      simp only [hne.symm, ↓reduceIte, ← triDirOf_symm hadj]
                      exact (triAdj_ptAdd_triDirOf (triAdj_symm hadj)).symm
                  obtain ⟨o₁, ho₁, hp₁, hpt₁⟩ := hother e₁ hu₁ hv₁ hne₁ hadj₁ hc₁
                  obtain ⟨o₂, ho₂, hp₂, hpt₂⟩ := hother e₂ hu₂ hv₂ hne₂ hadj₂ hc₂
                  have hcs_eq : cs[o₁]'ho₁ = cs[o₂]'ho₂ := by rw [hpt₁, hpt₂]; congr 2
                  have hinjC := List.nodup_iff_injective_getElem.mp (coarseCenters_nodup G hq12)
                  have ho_eq : o₁ = o₂ := Fin.mk.inj (hinjC (a₁ := ⟨o₁, ho₁⟩) (a₂ := ⟨o₂, ho₂⟩) hcs_eq)
                  have hpair_eq : e₁.unorderedPair = e₂.unorderedPair := by rw [hp₁, hp₂, ho_eq]
                  have hnd := List.nodup_iff_injective_getElem.mp (coarseEdges_unordered_nodup G hq)
                  have hl₁ : w₁ < (es.map CoarseEdge.unorderedPair).length := by simp [hw₁_es]
                  have hl₂ : w₂ < (es.map CoarseEdge.unorderedPair).length := by simp [hw₂_es]
                  have hm_eq : (es.map CoarseEdge.unorderedPair)[w₁]'hl₁ =
                      (es.map CoarseEdge.unorderedPair)[w₂]'hl₂ := by
                    rw [List.getElem_map, List.getElem_map]; exact hpair_eq
                  exact hw_eq (Fin.mk.inj (hnd (a₁ := ⟨w₁, hl₁⟩) (a₂ := ⟨w₂, hl₂⟩) hm_eq))
                rw [hsite_w hw₁ hd₁, hsite_w hw₂ hd₂]
                rcases hdec₁.2 with ⟨r₁, sl₁, hp₁⟩ | ⟨s₁', hs₁_lo, _, htd₁⟩
                · rcases hdec₂.2 with ⟨r₂, sl₂, hp₂⟩ | ⟨s₂', hs₂_lo, _, htd₂⟩
                  · rw [hp₁, hp₂]
                    exact junction_rotated_arms_sep (centerRot q c) d₁_out d₂_out
                      hd₁_mem hd₂_mem hd_ne r₁ r₂ sl₁ sl₂ (ptScale (physScale t) (cs[c]'hc_cs))
                  · obtain ⟨s₁', hs₁_lo, _, htd₁⟩ := hdec₁.1
                    have hray := incident_rays_triDist hd_ne (show 0 ≤ s₁' by omega) (show 0 ≤ s₂' by omega)
                    have hray' : 21 ≤ triDist
                        (ptAdd (ptScale (physScale t) (cs[c]'hc_cs)) (ptScale s₁' (triDir d₁_out)))
                        (ptAdd (ptScale (physScale t) (cs[c]'hc_cs)) (ptScale s₂' (triDir d₂_out))) := by
                      rw [triDist_ptAdd]; exact le_trans (by omega) hray
                    have htri1 := triDist_triangle
                      (ptAdd (ptScale (physScale t) (cs[c]'hc_cs)) (ptScale s₁' (triDir d₁_out)))
                      ((net.wires[w₁].diamonds[d₁]'hd₁).site s₁)
                      ((net.wires[w₂].diamonds[d₂]'hd₂).site s₂)
                    have htri2 := triDist_triangle
                      (ptAdd (ptScale (physScale t) (cs[c]'hc_cs)) (ptScale s₁' (triDir d₁_out)))
                      ((net.wires[w₂].diamonds[d₂]'hd₂).site s₂)
                      (ptAdd (ptScale (physScale t) (cs[c]'hc_cs)) (ptScale s₂' (triDir d₂_out)))
                    rw [triDist_symm] at htd₁
                    have hd2 : 2 ≤ triDist ((net.wires[w₁].diamonds[d₁]'hd₁).site s₁)
                        ((net.wires[w₂].diamonds[d₂]'hd₂).site s₂) := by linarith
                    exact ⟨fun h => by have := (triDist_eq_zero_iff _ _).mpr h; omega,
                           fun h => by rw [triAdj_iff_triDist_eq_one] at h; omega⟩
                · obtain ⟨s₂', hs₂_lo, _, htd₂⟩ := hdec₂.1
                  have hray := incident_rays_triDist hd_ne (show 0 ≤ s₁' by omega) (show 0 ≤ s₂' by omega)
                  have hray' : 21 ≤ triDist
                      (ptAdd (ptScale (physScale t) (cs[c]'hc_cs)) (ptScale s₁' (triDir d₁_out)))
                      (ptAdd (ptScale (physScale t) (cs[c]'hc_cs)) (ptScale s₂' (triDir d₂_out))) := by
                    rw [triDist_ptAdd]; exact le_trans (by omega) hray
                  have htri1 := triDist_triangle
                    (ptAdd (ptScale (physScale t) (cs[c]'hc_cs)) (ptScale s₁' (triDir d₁_out)))
                    ((net.wires[w₁].diamonds[d₁]'hd₁).site s₁)
                    ((net.wires[w₂].diamonds[d₂]'hd₂).site s₂)
                  have htri2 := triDist_triangle
                    (ptAdd (ptScale (physScale t) (cs[c]'hc_cs)) (ptScale s₁' (triDir d₁_out)))
                    ((net.wires[w₂].diamonds[d₂]'hd₂).site s₂)
                    (ptAdd (ptScale (physScale t) (cs[c]'hc_cs)) (ptScale s₂' (triDir d₂_out)))
                  rw [triDist_symm] at htd₁
                  have hd2 : 2 ≤ triDist ((net.wires[w₁].diamonds[d₁]'hd₁).site s₁)
                      ((net.wires[w₂].diamonds[d₂]'hd₂).site s₂) := by linarith
                  exact ⟨fun h => by have := (triDist_eq_zero_iff _ _).mpr h; omega,
                         fun h => by rw [triAdj_iff_triDist_eq_one] at h; omega⟩
              · -- Vertex-disjoint coarse edges: `triDist ≥ S - 14 ≥ 227 ≥ 2`!
                push Not at hshare
                obtain ⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩ := hshare
                have hinjC := List.nodup_iff_injective_getElem.mp (coarseCenters_nodup G hq12)
                have hca : cs[e₂.u]'hu₂ ≠ cs[e₁.u]'hu₁ := fun h =>
                  h11 (Fin.mk.inj (hinjC (a₁ := ⟨e₂.u, hu₂⟩) (a₂ := ⟨e₁.u, hu₁⟩) h)).symm
                have hcb : cs[e₂.u]'hu₂ ≠ cs[e₁.v]'hv₁ := fun h =>
                  h21 (Fin.mk.inj (hinjC (a₁ := ⟨e₂.u, hu₂⟩) (a₂ := ⟨e₁.v, hv₁⟩) h)).symm
                have hda : cs[e₂.v]'hv₂ ≠ cs[e₁.u]'hu₁ := fun h =>
                  h12 (Fin.mk.inj (hinjC (a₁ := ⟨e₂.v, hv₂⟩) (a₂ := ⟨e₁.u, hu₁⟩) h)).symm
                have hdb : cs[e₂.v]'hv₂ ≠ cs[e₁.v]'hv₁ := fun h =>
                  h22 (Fin.mk.inj (hinjC (a₁ := ⟨e₂.v, hv₂⟩) (a₂ := ⟨e₁.v, hv₁⟩) h)).symm
                have hdec₁ := (wire_arm_decomp G hq ht hh hw₁ hd₁ s₁ (Or.inl rfl)).1
                have hdec₂ := (wire_arm_decomp G hq ht hh hw₂ hd₂ s₂ (Or.inl rfl)).1
                simp only [↓reduceIte] at hdec₁ hdec₂
                obtain ⟨s₁', hs₁_lo, hs₁_hi, htd₁⟩ := hdec₁
                obtain ⟨s₂', hs₂_lo, hs₂_hi, htd₂⟩ := hdec₂
                rw [← triAdj_triDirOf hadj₁] at htd₁
                rw [← triAdj_triDirOf hadj₂] at htd₂
                have hdisj := disjoint_unit_segments_triDist hadj₁ hadj₂ hca hcb hda hdb hSnn
                  (show 0 ≤ s₁' by omega) (show s₁' ≤ physScale t by unfold physScale; omega)
                  (show 0 ≤ s₂' by omega) (show s₂' ≤ physScale t by unfold physScale; omega)
                rw [hsite_w hw₁ hd₁, hsite_w hw₂ hd₂]
                have htri1 := triDist_triangle
                  (ptAdd (ptScale (physScale t) (cs[e₁.u]'hu₁)) (ptScale s₁' (ptSub (cs[e₁.v]'hv₁) (cs[e₁.u]'hu₁))))
                  ((net.wires[w₁].diamonds[d₁]'hd₁).site s₁)
                  ((net.wires[w₂].diamonds[d₂]'hd₂).site s₂)
                have htri2 := triDist_triangle
                  (ptAdd (ptScale (physScale t) (cs[e₁.u]'hu₁)) (ptScale s₁' (ptSub (cs[e₁.v]'hv₁) (cs[e₁.u]'hu₁))))
                  ((net.wires[w₂].diamonds[d₂]'hd₂).site s₂)
                  (ptAdd (ptScale (physScale t) (cs[e₂.u]'hu₂)) (ptScale s₂' (ptSub (cs[e₂.v]'hv₂) (cs[e₂.u]'hu₂))))
                rw [triDist_symm] at htd₁
                have hd2 : 2 ≤ triDist ((net.wires[w₁].diamonds[d₁]'hd₁).site s₁)
                    ((net.wires[w₂].diamonds[d₂]'hd₂).site s₂) := by linarith
                exact ⟨fun h => by have := (triDist_eq_zero_iff _ _).mpr h; omega,
                       fun h => by rw [triAdj_iff_triDist_eq_one] at h; omega⟩
            exact ⟨⟨fun h => absurd h hsep_pair.1, fun h => absurd (SiteAddr.wire.inj h).1 hw_eq⟩,
                   ⟨fun h => absurd h hsep_pair.2, fun h => absurd h.1 hw_eq⟩⟩

/-! ### 4.6 Exact Counts, Coordinate Bounds, Maximum Degree `≤ 3` & Main Theorem -/

lemma tileInternalEdges_totalDiamonds {q t h : ℕ} (hq : 12 ≤ q) (ht : 12 ≤ t) (hh : 3 * h ≤ t - 2)
    (cs : List Point) (vIdx : ℕ) :
    ((tileInternalEdges q vIdx).map fun e => (embedCoarseEdge cs q t h e).diamonds.length).sum =
      (12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h) := by
  have hlen : ∀ e : CoarseEdge,
      (embedCoarseEdge cs q t h e).diamonds.length = wireLen t h e.kind := by
    intro e
    unfold embedCoarseEdge
    rw [List.length_map, wireBlocks_length ht (wireExtraBlocks_le ht hh e.kind), wireLen_eq]
  simp only [hlen]
  unfold tileInternalEdges
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append]
  have hrep : ∀ (n : ℕ) (f : ℕ → CoarseEdge), (∀ x, (f x).kind = .path) →
      (((List.range n).map f).map fun e => wireLen t h e.kind).sum = n * (8 * t + 3) := by
    intro n f hf
    have hmap : (((List.range n).map f).map fun e => wireLen t h e.kind) =
        List.replicate n (8 * t + 3) := by
      apply List.ext_getElem
      · simp
      · intro i _ _; simp [hf, wireLen]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [hrep (outerLen q - 1) _ (fun _ => rfl), hrep (innerLen q - 1) _ (fun _ => rfl)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, wireLen]
  unfold outerLen innerLen
  have : (6 * q - 5 - 1) + (6 * q - 6 - 1) = 12 * q - 13 := by omega
  calc (6 * q - 5 - 1) * (8 * t + 3) + (6 * q - 6 - 1) * (8 * t + 3) + (8 * t + 2 + 2 * h)
      = ((6 * q - 5 - 1) + (6 * q - 6 - 1)) * (8 * t + 3) + (8 * t + 2 + 2 * h) := by ring
    _ = (12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h) := by rw [this]

theorem embedNetwork_totalDiamonds (G : SourceGraph) {q t h : ℕ}
    (hq : 12 + G.maxWeight ≤ q) (ht : 12 ≤ t) (hh : 3 * h ≤ t - 2) :
    (embedNetwork G q t h).totalDiamonds =
      G.sites.length * ((12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h)) +
      G.totalWeight * (8 * t + 2 + 3 * h) := by
  have hq12 : 12 ≤ q := by omega
  unfold EmbeddedNetwork.totalDiamonds embedNetwork coarseEdges SourceGraph.totalWeight
  dsimp only
  rw [List.map_map, List.map_append, List.sum_append, List.map_flatMap, List.map_flatMap,
      sum_flatMap, sum_flatMap]
  congr 1
  · have hmap : ((List.range G.sites.length).map fun v =>
        ((tileInternalEdges q v).map
          ((fun w => w.diamonds.length) ∘ embedCoarseEdge (coarseCenters G q) q t h)).sum) =
        List.replicate G.sites.length ((12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h)) := by
      apply List.ext_getElem
      · simp
      · intro i _ _
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        exact tileInternalEdges_totalDiamonds hq12 ht hh (coarseCenters G q) i
    rw [hmap, List.sum_replicate, smul_eq_mul]
  · have hcon : ∀ l : List (ℕ × ℕ × ℕ),
        (l.map fun se =>
          ((sourceEdgeContacts G q se).map
            ((fun w => w.diamonds.length) ∘ embedCoarseEdge (coarseCenters G q) q t h)).sum).sum =
        (l.map fun se => se.2.2).sum * (8 * t + 2 + 3 * h) := by
      intro l
      induction l with
      | nil => simp
      | cons se tail ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          have hse : ((sourceEdgeContacts G q se).map
              ((fun w => w.diamonds.length) ∘ embedCoarseEdge (coarseCenters G q) q t h)).sum =
              se.2.2 * (8 * t + 2 + 3 * h) := by
            have hrep : ((sourceEdgeContacts G q se).map
                ((fun w => w.diamonds.length) ∘ embedCoarseEdge (coarseCenters G q) q t h)) =
                List.replicate se.2.2 (8 * t + 2 + 3 * h) := by
              apply List.ext_getElem
              · simp [sourceEdgeContacts]
              · intro i _ _
                simp only [sourceEdgeContacts, List.getElem_map, List.getElem_range,
                  List.getElem_replicate, Function.comp_apply, embedCoarseEdge, List.length_map]
                rw [wireBlocks_length ht (wireExtraBlocks_le ht hh .contact)]
                rfl
            rw [hrep, List.sum_replicate, smul_eq_mul]
          rw [hse]; ring
    exact hcon G.edges

theorem embedNetwork_coord_bounds (G : SourceGraph) {q t h : ℕ}
    (hq : 12 + G.maxWeight ≤ q) (ht : 12 ≤ t) (hh : 3 * h ≤ t - 2) :
    ∀ p ∈ (embedNetwork G q t h).allSites,
      |p.1| ≤ (20 * (t : ℤ) + 1) * ((3 * (q : ℤ) + 1) * (G.coordBound : ℤ) + (q : ℤ)) + 7 ∧
      |p.2| ≤ (20 * (t : ℤ) + 1) * ((3 * (q : ℤ) + 1) * (G.coordBound : ℤ) + (q : ℤ)) + 7 := by
  have hq12 : 12 ≤ q := by omega
  set B : ℤ := (G.coordBound : ℤ)
  set C : ℤ := (3 * (q : ℤ) + 1) * B + (q : ℤ)
  set S : ℤ := physScale t
  have hB : 0 ≤ B := Int.natCast_nonneg _
  have hqZ : (12 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq12
  have hS : 0 ≤ S := by unfold S physScale; omega
  have hSeq : S = 20 * (t : ℤ) + 1 := rfl
  have hcs_bnd : ∀ (c : ℕ) (hc : c < (coarseCenters G q).length),
      |((coarseCenters G q)[c]'hc).1| ≤ C ∧ |((coarseCenters G q)[c]'hc).2| ≤ C := by
    intro c hc
    rw [coarseCenters_getElem hq12 hc]
    have hv : c / tileSize q < G.sites.length := by
      rw [coarseCenters_length] at hc
      exact Nat.div_lt_of_lt_mul (by unfold tileSize; rw [Nat.mul_comm]; exact hc)
    have ⟨hpx, hpy⟩ := G.le_coordBound (List.getElem_mem hv)
    have hoff := tileLocalOffset_triDist_le hq12 (c % tileSize q)
    have hoffx : |(tileLocalOffset q (c % tileSize q)).1| ≤ (q : ℤ) := by
      have := triDist_ge_abs_x (0, 0) (tileLocalOffset q (c % tileSize q)); simpa using le_trans this hoff
    have hoffy : |(tileLocalOffset q (c % tileSize q)).2| ≤ (q : ℤ) := by
      have := triDist_ge_abs_y (0, 0) (tileLocalOffset q (c % tileSize q)); simpa using le_trans this hoff
    have horg1 : |(tileOrigin q G.sites[c / tileSize q]).1| ≤ (2 * (q : ℤ) + 1) * B := by
      unfold tileOrigin; dsimp only
      have htri := abs_sub ((q + 1 : ℤ) * (G.sites[c / tileSize q]).1) ((q : ℤ) * (G.sites[c / tileSize q]).2)
      rw [abs_mul, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (q : ℤ) + 1),
          abs_of_nonneg (by omega : (0 : ℤ) ≤ (q : ℤ))] at htri
      nlinarith
    have horg2 : |(tileOrigin q G.sites[c / tileSize q]).2| ≤ (3 * (q : ℤ) + 1) * B := by
      unfold tileOrigin; dsimp only
      have htri := abs_add_le ((q : ℤ) * (G.sites[c / tileSize q]).1) ((2 * (q : ℤ) + 1) * (G.sites[c / tileSize q]).2)
      rw [abs_mul, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (q : ℤ)),
          abs_of_nonneg (by omega : (0 : ℤ) ≤ 2 * (q : ℤ) + 1)] at htri
      nlinarith
    unfold ptAdd; dsimp only
    constructor
    · have := abs_add_le (tileOrigin q G.sites[c / tileSize q]).1 (tileLocalOffset q (c % tileSize q)).1
      nlinarith
    · have := abs_add_le (tileOrigin q G.sites[c / tileSize q]).2 (tileLocalOffset q (c % tileSize q)).2
      nlinarith
  intro p hp
  rw [EmbeddedNetwork.allSites_eq_map_allAddrs, List.mem_map] at hp
  rcases hp with ⟨a, ha_mem, rfl⟩
  have ha := (EmbeddedNetwork.mem_allAddrs_iff _ a).mp ha_mem
  cases a with
  | center c =>
      have ha' : c < (embedNetwork G q t h).centers.length := ha
      have hc_cs : c < (coarseCenters G q).length := by simpa [embedNetwork] using ha'
      have hsite : siteOfAddr (embedNetwork G q t h) (.center c) =
          ptScale S ((coarseCenters G q)[c]'hc_cs) := by
        simp only [siteOfAddr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha',
          Option.getD_some]
        simp [embedNetwork, S]
      rw [hsite]
      have ⟨hx, hy⟩ := hcs_bnd c hc_cs
      unfold ptScale; dsimp only
      rw [abs_mul, abs_mul, abs_of_nonneg hS, hSeq]
      have h1 : (20 * (t : ℤ) + 1) * |((coarseCenters G q)[c]'hc_cs).1| ≤ (20 * (t : ℤ) + 1) * C :=
        mul_le_mul_of_nonneg_left hx (hSeq ▸ hS)
      have h2 : (20 * (t : ℤ) + 1) * |((coarseCenters G q)[c]'hc_cs).2| ≤ (20 * (t : ℤ) + 1) * C :=
        mul_le_mul_of_nonneg_left hy (hSeq ▸ hS)
      exact ⟨by linarith, by linarith⟩
  | wire w d slot =>
      obtain ⟨hw, hd⟩ := ha
      have hw_es : w < (coarseEdges G q).length := by simpa [embedNetwork] using hw
      set e := (coarseEdges G q)[w]'hw_es
      have ⟨hu, hv, _, hadj, _, _⟩ := coarseEdges_valid G hq e (List.getElem_mem _)
      have hdec := (wire_arm_decomp G hq ht hh hw hd slot (Or.inl rfl)).1
      simp only [↓reduceIte] at hdec
      obtain ⟨s, hs1, hs2, htd⟩ := hdec
      have hsite : siteOfAddr (embedNetwork G q t h) (.wire w d slot) =
          (((embedNetwork G q t h).wires[w]'hw).diamonds[d]'hd).site slot := by
        simp only [siteOfAddr, List.getElem?_eq_getElem hw, List.getElem?_eq_getElem hd]
      rw [hsite]
      set qSeg := ptAdd (ptScale S ((coarseCenters G q)[e.u]'hu))
          (ptScale s (triDir (triDirOf ((coarseCenters G q)[e.u]'hu) ((coarseCenters G q)[e.v]'hv))))
      have hseg_conv : qSeg = ptAdd (ptScale (S - s) ((coarseCenters G q)[e.u]'hu))
          (ptScale s ((coarseCenters G q)[e.v]'hv)) := by
        dsimp only [qSeg]
        rw [← triAdj_triDirOf hadj]
        rcases (coarseCenters G q)[e.u]'hu with ⟨ux, uy⟩
        rcases (coarseCenters G q)[e.v]'hv with ⟨vx, vy⟩
        simp only [ptAdd, ptScale, ptSub, Prod.mk.injEq]; constructor <;> ring
      have ⟨hux, huy⟩ := hcs_bnd e.u hu
      have ⟨hvx, hvy⟩ := hcs_bnd e.v hv
      have hs0 : 0 ≤ s := by omega
      have hSs : 0 ≤ S - s := by unfold S physScale; omega
      have hqx : |qSeg.1| ≤ S * C := by
        rw [hseg_conv]; unfold ptAdd ptScale; dsimp only
        have htri := abs_add_le ((S - s) * ((coarseCenters G q)[e.u]'hu).1) (s * ((coarseCenters G q)[e.v]'hv).1)
        rw [abs_mul, abs_mul, abs_of_nonneg hSs, abs_of_nonneg hs0] at htri
        nlinarith
      have hqy : |qSeg.2| ≤ S * C := by
        rw [hseg_conv]; unfold ptAdd ptScale; dsimp only
        have htri := abs_add_le ((S - s) * ((coarseCenters G q)[e.u]'hu).2) (s * ((coarseCenters G q)[e.v]'hv).2)
        rw [abs_mul, abs_mul, abs_of_nonneg hSs, abs_of_nonneg hs0] at htri
        nlinarith
      have hdx : |qSeg.1 - ((((embedNetwork G q t h).wires[w]'hw).diamonds[d]'hd).site slot).1| ≤ 7 :=
        le_trans (triDist_ge_abs_x _ _) htd
      have hdy : |qSeg.2 - ((((embedNetwork G q t h).wires[w]'hw).diamonds[d]'hd).site slot).2| ≤ 7 :=
        le_trans (triDist_ge_abs_y _ _) htd
      have hpx := abs_le.mp hdx
      have hpy := abs_le.mp hdy
      have hqx' := abs_le.mp hqx
      have hqy' := abs_le.mp hqy
      rw [hSeq] at hqx' hqy'
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- **Main Appendix B Embedding Theorem (`embedNetwork_spec`)**:
    Given any weighted source graph `G` on the triangular lattice, `q ≥ 12 + G.maxWeight`,
    `t ≥ 12`, and `3 * h ≤ t - 2`, `net := embedNetwork G q t h` satisfies:
    1. **No overlaps**: `net.allSites.Nodup`.
    2. **Exact induced-edge isomorphism**: for every `i, j < net.allSites.length`,
       `triAdj net.allSites[i] net.allSites[j] ↔ net.intendedAdj i j`
       (5 edges per diamond + `m + 1` connectors per wire, zero unintended edges).
    3. **Maximum degree `≤ 3`**: every occupied site has at most `3` triangular-lattice neighbors
       in `net.allSites`.
    4. **Exact counts & polynomial coordinate bounds**:
       - `net.centers.length = G.sites.length * (12 * q - 11)`
       - `net.wires.length = G.sites.length * (12 * q - 12) + G.totalWeight`
       - `net.allSites.length = G.sites.length * (12 * q - 11) + 4 * net.totalDiamonds`
       - `net.totalDiamonds = G.sites.length * ((12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h)) + G.totalWeight * (8 * t + 2 + 3 * h)`
       - `∀ p ∈ net.allSites, |p.1|, |p.2| ≤ (20 * t + 1) * ((3 * q + 1) * G.coordBound + q) + 7`. -/
theorem embedNetwork_spec (G : SourceGraph) {q t h : ℕ}
    (hq : 12 + G.maxWeight ≤ q) (ht : 12 ≤ t) (hh : 3 * h ≤ t - 2) :
    let net := embedNetwork G q t h
    net.allSites.Nodup ∧
    (∀ (i j : ℕ) (hi : i < net.allSites.length) (hj : j < net.allSites.length),
      triAdj (net.allSites[i]'hi) (net.allSites[j]'hj) ↔ net.intendedAdj i j) ∧
    (∀ i : Fin net.allSites.length,
      (Finset.univ.filter fun j : Fin net.allSites.length =>
        triAdj net.allSites[i] net.allSites[j]).card ≤ 3) ∧
    net.centers.length = G.sites.length * (12 * q - 11) ∧
    net.wires.length = G.sites.length * (12 * q - 12) + G.totalWeight ∧
    net.allSites.length = G.sites.length * (12 * q - 11) + 4 * net.totalDiamonds ∧
    net.totalDiamonds =
      G.sites.length * ((12 * q - 13) * (8 * t + 3) + (8 * t + 2 + 2 * h)) +
      G.totalWeight * (8 * t + 2 + 3 * h) ∧
    (∀ p ∈ net.allSites,
      |p.1| ≤ (20 * (t : ℤ) + 1) * ((3 * (q : ℤ) + 1) * (G.coordBound : ℤ) + (q : ℤ)) + 7 ∧
      |p.2| ≤ (20 * (t : ℤ) + 1) * ((3 * (q : ℤ) + 1) * (G.coordBound : ℤ) + (q : ℤ)) + 7) := by
  intro net
  have hq12 : 12 ≤ q := by omega
  have hmap : net.allSites = net.allAddrs.map (siteOfAddr net) :=
    net.allSites_eq_map_allAddrs
  have hlen_addrs : net.allAddrs.length = net.allSites.length := by
    rw [hmap, List.length_map]
  -- (1) `allSites.Nodup`
  have hnodup : net.allSites.Nodup := by
    rw [hmap, List.nodup_map_iff_inj_on net.allAddrs_nodup]
    intro a ha b hb heq
    exact (embedNetwork_addr_spec G hq ht hh
      ((net.mem_allAddrs_iff a).mp ha) ((net.mem_allAddrs_iff b).mp hb)).1.mp heq
  -- (2) Exact induced-edge isomorphism
  have hiso : ∀ (i j : ℕ) (hi : i < net.allSites.length) (hj : j < net.allSites.length),
      triAdj (net.allSites[i]'hi) (net.allSites[j]'hj) ↔ net.intendedAdj i j := by
    intro i j hi hj
    have hi' : i < net.allAddrs.length := hlen_addrs.symm ▸ hi
    have hj' : j < net.allAddrs.length := hlen_addrs.symm ▸ hj
    have hsi : net.allSites[i]'hi = siteOfAddr net (net.allAddrs[i]'hi') := by
      simp only [hmap, List.getElem_map]
    have hsj : net.allSites[j]'hj = siteOfAddr net (net.allAddrs[j]'hj') := by
      simp only [hmap, List.getElem_map]
    rw [hsi, hsj]
    have hspec := (embedNetwork_addr_spec G hq ht hh
      ((net.mem_allAddrs_iff _).mp (List.getElem_mem hi'))
      ((net.mem_allAddrs_iff _).mp (List.getElem_mem hj'))).2
    rw [hspec]
    unfold EmbeddedNetwork.intendedAdj
    rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj']
  -- (3) Maximum degree `≤ 3`
  have hdeg : ∀ i : Fin net.allSites.length,
      (Finset.univ.filter fun j : Fin net.allSites.length =>
        triAdj net.allSites[i] net.allSites[j]).card ≤ 3 := by
    intro i
    have hi' : i.val < net.allAddrs.length := hlen_addrs.symm ▸ i.isLt
    set a := net.allAddrs[i.val]'hi'
    have ha_val : ValidAddr net a := (net.mem_allAddrs_iff a).mp (List.getElem_mem hi')
    let nbrs := Finset.univ.filter fun j : Fin net.allSites.length =>
      triAdj net.allSites[i] net.allSites[j]
    have hinj_site : Set.InjOn (fun j : Fin net.allSites.length => net.allSites[j]) nbrs := by
      intro j₁ _ j₂ _ heq
      exact (List.nodup_iff_injective_getElem.mp hnodup) heq
    cases ha_case : a with
    | center c =>
        -- Map each neighbor of center `c` injectively to its incident coarse edge index!
        by_cases hes_empty : (coarseEdges G q).length = 0
        · have hzero : nbrs = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro j hj
            simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hj' : j.val < net.allAddrs.length := hlen_addrs.symm ▸ j.isLt
            have hadj := (hiso i.val j.val i.isLt j.isLt).mp hj
            unfold EmbeddedNetwork.intendedAdj at hadj
            rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj'] at hadj
            change abstractAdj net a (net.allAddrs[j.val]'hj') at hadj
            rw [ha_case] at hadj
            cases hb_case : net.allAddrs[j.val]'hj' with
            | center c' => rw [hb_case] at hadj; exact hadj
            | wire w d slot =>
                rw [hb_case] at hadj
                obtain ⟨hw, _⟩ := hadj
                have hw' : w < (coarseEdges G q).length := by simpa [net, embedNetwork] using hw
                omega
          change nbrs.card ≤ 3
          rw [hzero]; simp
        · have hes_pos : 0 < (coarseEdges G q).length := Nat.pos_of_ne_zero hes_empty
          let edgeOf : Fin net.allSites.length → Fin (coarseEdges G q).length := fun j =>
            match net.allAddrs[j.val]'(hlen_addrs.symm ▸ j.isLt) with
            | .wire w _ _ => if hw : w < (coarseEdges G q).length then ⟨w, hw⟩ else ⟨0, hes_pos⟩
            | .center _ => ⟨0, hes_pos⟩
          let incEdges := Finset.univ.filter fun eIdx : Fin (coarseEdges G q).length =>
            (coarseEdges G q)[eIdx].u = c ∨ (coarseEdges G q)[eIdx].v = c
          have hwire_info : ∀ j ∈ nbrs,
              ∃ (w d : ℕ) (slot : Fin 4) (hw : w < (coarseEdges G q).length),
                net.allAddrs[j.val]'(hlen_addrs.symm ▸ j.isLt) = .wire w d slot ∧
                edgeOf j = ⟨w, hw⟩ ∧
                ((c = (coarseEdges G q)[w].u ∧ d = 0 ∧ slot.val = 0) ∨
                 (c = (coarseEdges G q)[w].v ∧
                  d + 1 = (net.wires[w]'(by simpa [net, embedNetwork] using hw)).diamonds.length ∧
                  slot.val = 3)) := by
            intro j hj
            simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hj' : j.val < net.allAddrs.length := hlen_addrs.symm ▸ j.isLt
            have hadj := (hiso i.val j.val i.isLt j.isLt).mp hj
            unfold EmbeddedNetwork.intendedAdj at hadj
            rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj'] at hadj
            change abstractAdj net a (net.allAddrs[j.val]'hj') at hadj
            rw [ha_case] at hadj
            cases hb_case : net.allAddrs[j.val]'hj' with
            | center c' => rw [hb_case] at hadj; exact absurd hadj id
            | wire w d slot =>
                rw [hb_case] at hadj
                obtain ⟨hw, hbr⟩ := hadj
                have hw' : w < (coarseEdges G q).length := by simpa [net, embedNetwork] using hw
                have hwu : net.wires[w].u = (coarseEdges G q)[w].u := by
                  simp [net, embedNetwork, embedCoarseEdge]
                have hwv : net.wires[w].v = (coarseEdges G q)[w].v := by
                  simp [net, embedNetwork, embedCoarseEdge]
                rw [hwu, hwv] at hbr
                refine ⟨w, d, slot, hw', rfl, ?_, hbr⟩
                dsimp only [edgeOf]
                rw [hb_case]
                simp [hw']
          have hmaps : ∀ j ∈ nbrs, edgeOf j ∈ incEdges := by
            intro j hj
            obtain ⟨w, d, slot, hw, _, hedge, hbr⟩ := hwire_info j hj
            simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, hedge]
            rcases hbr with ⟨hcu, _, _⟩ | ⟨hcv, _, _⟩
            · exact Or.inl hcu.symm
            · exact Or.inr hcv.symm
          have hinj_e : Set.InjOn edgeOf nbrs := by
            intro j₁ hj₁ j₂ hj₂ heq
            obtain ⟨w₁, d₁, s₁, hw₁, ha₁, he₁, hbr₁⟩ := hwire_info j₁ hj₁
            obtain ⟨w₂, d₂, s₂, hw₂, ha₂, he₂, hbr₂⟩ := hwire_info j₂ hj₂
            rw [he₁, he₂] at heq
            have hw_eq : w₁ = w₂ := Fin.mk.inj heq
            subst hw_eq
            have ⟨_, _, hne_uv, _, _, _⟩ := coarseEdges_valid G hq (coarseEdges G q)[w₁] (List.getElem_mem _)
            have haddr_eq : net.allAddrs[j₁.val]'(hlen_addrs.symm ▸ j₁.isLt) =
                net.allAddrs[j₂.val]'(hlen_addrs.symm ▸ j₂.isLt) := by
              rw [ha₁, ha₂]
              rcases hbr₁ with ⟨hcu₁, hd₁, hs₁⟩ | ⟨hcv₁, hd₁, hs₁⟩ <;>
                rcases hbr₂ with ⟨hcu₂, hd₂, hs₂⟩ | ⟨hcv₂, hd₂, hs₂⟩
              · rw [hd₁, hd₂, show s₁ = s₂ from Fin.ext (by omega)]
              · omega
              · omega
              · rw [show d₁ = d₂ by omega, show s₁ = s₂ from Fin.ext (by omega)]
            have hndA := List.nodup_iff_injective_getElem.mp net.allAddrs_nodup
            have hfin := hndA (a₁ := ⟨j₁.val, hlen_addrs.symm ▸ j₁.isLt⟩)
              (a₂ := ⟨j₂.val, hlen_addrs.symm ▸ j₂.isLt⟩) haddr_eq
            exact Fin.ext (Fin.mk.inj hfin)
          calc nbrs.card
              ≤ incEdges.card := Finset.card_le_card_of_injOn edgeOf hmaps hinj_e
            _ ≤ 3 := coarse_degree_le_three G hq c
    | wire w d slot =>
        -- Every wire site has AT MOST 3 (in fact exactly 3) explicit abstract neighbors!
        rw [ha_case] at ha_val
        obtain ⟨hw, hd⟩ := ha_val
        let candOf : Fin 4 → List SiteAddr := fun sl =>
          match sl with
          | ⟨0, _⟩ => [.wire w d ⟨1, by omega⟩, .wire w d ⟨2, by omega⟩,
                       if d = 0 then .center net.wires[w].u else .wire w (d - 1) ⟨3, by omega⟩]
          | ⟨1, _⟩ => [.wire w d ⟨0, by omega⟩, .wire w d ⟨2, by omega⟩, .wire w d ⟨3, by omega⟩]
          | ⟨2, _⟩ => [.wire w d ⟨0, by omega⟩, .wire w d ⟨1, by omega⟩, .wire w d ⟨3, by omega⟩]
          | ⟨3, _⟩ => [.wire w d ⟨1, by omega⟩, .wire w d ⟨2, by omega⟩,
                       if d + 1 = net.wires[w].diamonds.length then .center net.wires[w].v
                       else .wire w (d + 1) ⟨0, by omega⟩]
        have hcand_len : (candOf slot).length = 3 := by fin_cases slot <;> rfl
        have hsub : ∀ j ∈ nbrs, net.allSites[j] ∈ ((candOf slot).map (siteOfAddr net)).toFinset := by
          intro j hj
          simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hj' : j.val < net.allAddrs.length := hlen_addrs.symm ▸ j.isLt
          have hadj := (hiso i.val j.val i.isLt j.isLt).mp hj
          unfold EmbeddedNetwork.intendedAdj at hadj
          rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj'] at hadj
          change abstractAdj net a (net.allAddrs[j.val]'hj') at hadj
          rw [ha_case] at hadj
          have hsj : net.allSites[j] = siteOfAddr net (net.allAddrs[j.val]'hj') := by
            have : net.allSites[j] = net.allSites[j.val]'j.isLt := rfl
            rw [this]; simp only [hmap, List.getElem_map]
          rw [hsj, List.mem_toFinset]
          apply List.mem_map_of_mem
          cases hb_case : net.allAddrs[j.val]'hj' with
          | center c =>
              rw [hb_case] at hadj
              obtain ⟨_, (⟨rfl, rfl, hs0⟩ | ⟨rfl, hdlast, hs3⟩)⟩ := hadj
              · have hslot : slot = ⟨0, by omega⟩ := Fin.ext hs0
                rw [hslot]; simp [candOf]
              · have hslot : slot = ⟨3, by omega⟩ := Fin.ext hs3
                rw [hslot]; simp [candOf, hdlast]
          | wire w₂ d₂ s₂ =>
              rw [hb_case] at hadj
              obtain ⟨rfl, (⟨rfl, hda⟩ | ⟨hd2, hs1, hs2⟩ | ⟨hd1, hs1, hs2⟩)⟩ := hadj
              · fin_cases slot <;> fin_cases s₂ <;> simp [diamondSlotAdj, candOf] at hda ⊢
              · have hslot : slot = ⟨3, by omega⟩ := Fin.ext hs1
                have hs2' : s₂ = ⟨0, by omega⟩ := Fin.ext hs2
                have hne : d + 1 ≠ net.wires[w].diamonds.length := by
                  have hval_b := (net.mem_allAddrs_iff _).mp (List.getElem_mem hj')
                  rw [hb_case] at hval_b
                  obtain ⟨_, hd₂⟩ := hval_b
                  omega
                rw [hslot, hs2']; simp [candOf, hne, hd2]
              · have hslot : slot = ⟨0, by omega⟩ := Fin.ext hs1
                have hs2' : s₂ = ⟨3, by omega⟩ := Fin.ext hs2
                have hne : d ≠ 0 := by omega
                have hsub1 : d - 1 = d₂ := by omega
                rw [hslot, hs2']; simp [candOf, hne, hsub1]
        calc nbrs.card
            ≤ ((candOf slot).map (siteOfAddr net)).toFinset.card :=
                Finset.card_le_card_of_injOn _ hsub hinj_site
          _ ≤ ((candOf slot).map (siteOfAddr net)).length := List.toFinset_card_le _
          _ = 3 := by rw [List.length_map, hcand_len]
  -- (4) Assemble all clauses!
  have hclen : net.centers.length = G.sites.length * (12 * q - 11) := by
    simp [net, embedNetwork, coarseCenters_length]
  have hwlen : net.wires.length = G.sites.length * (12 * q - 12) + G.totalWeight := by
    simp [net, embedNetwork, coarseEdges_length G hq12]
  have hslen : net.allSites.length = G.sites.length * (12 * q - 11) + 4 * net.totalDiamonds := by
    rw [net.allSites_length_eq, hclen]
  exact ⟨hnodup, hiso, hdeg, hclen, hwlen, hslen,
         embedNetwork_totalDiamonds G hq ht hh,
         embedNetwork_coord_bounds G hq ht hh⟩

end QMC.DiamondWires.LatticeEmbedding
