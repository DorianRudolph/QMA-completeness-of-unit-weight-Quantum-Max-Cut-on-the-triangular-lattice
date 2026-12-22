import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import QMC.Routing.InducedLattice
import QMC.Routing.LatticeEmbedding
import QMC.Reduction.MainTheorem

/-!
# Coalescing & Axial Compression of Weighted Triangular-Lattice Instances (`FullCompiler.lean`)

Compresses `y.sites` into `[0, 2|V|] × [0, 2|V|]` via `compressPoints` (preserving `triAdj`),
coalesces duplicate/reversed weighted bonds on each canonical unordered adjacent pair `u < v`
(`coalesceInstance`), and proves exact Hamiltonian preservation (`coalesceInstance_groundEnergy`)
and structural invariants (`coalesceInstance_spec`).
-/

namespace QMC.Routing.FullCompiler

open Finset BigOperators Matrix QMC.Spin QMC.Routing QMC.Reduction

/-! ### 1. Coalescing & Compressing `TriangularWeightedHeisenbergInstance` -/

/-- Exact symmetry of the two-qubit Heisenberg interaction: `heisenberg n u v = heisenberg n v u`. -/
lemma heisenberg_symm (n : ℕ) (u v : Fin n) : heisenberg n u v = heisenberg n v u := by
  by_cases huv : u = v
  · subst huv; rfl
  · rw [heisenberg_eq_two_swap_sub_one n huv, heisenberg_eq_two_swap_sub_one n (Ne.symm huv)]
    congr 2
    ext r c
    simp only [swapOp, Matrix.of_apply]
    have hbs : bitSwap n u v c = bitSwap n v u c := by
      unfold bitSwap
      apply Fin.ext
      by_cases hu : c.val.testBit u.val <;> by_cases hv : c.val.testBit v.val <;>
        simp only [hu, hv, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, not_true_eq_false,
          not_false_eq_true, and_self, and_false, false_and, or_false, false_or, or_self]
      all_goals
        simp only [bitFlip]
        rw [Nat.xor_assoc, Nat.xor_comm (1 <<< v.val), ← Nat.xor_assoc]
    rw [hbs]

/-- Unique direction index `dir : Fin 6` for a unit triangular-lattice step `ptSub q p ∈ dirList`. -/
def triDirIdx (p q : Point) : Fin 6 :=
  let d := ptSub q p
  if d = (1, 0) then 0
  else if d = (0, 1) then 1
  else if d = (-1, 1) then 2
  else if d = (-1, 0) then 3
  else if d = (0, -1) then 4
  else 5

lemma triDir_triDirIdx {p q : Point} (h : triAdj p q) :
    triDir (triDirIdx p q) = ptSub q p := by
  unfold triAdj dirList at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  unfold triDirIdx
  rcases h with h | h | h | h | h | h <;> simp [h, triDir]

/-- Opposite direction `(d + 3) % 6`. -/
def oppDir (d : Fin 6) : Fin 6 := ⟨(d.val + 3) % 6, Nat.mod_lt _ (by omega)⟩

lemma triDir_oppDir (d : Fin 6) :
    triDir (oppDir d) = (-(triDir d).1, -(triDir d).2) := by
  fin_cases d <;> decide

lemma triDirIdx_symm {p q : Point} (h : triAdj p q) :
    triDirIdx q p = oppDir (triDirIdx p q) := by
  have h1 := triDir_triDirIdx h
  have h2 := triDir_triDirIdx (triAdj_symm h)
  have hneg : ptSub p q = (-(ptSub q p).1, -(ptSub q p).2) := by
    unfold ptSub; ext <;> ring
  rw [← h1, ← triDir_oppDir] at hneg
  rw [hneg] at h2
  have hinj : Function.Injective triDir := by
    intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | cases hab
  exact hinj h2

/-- Sum of weights in `ws` matching unordered pair `{u, v}`. -/
def pairWeightSum {n : ℕ} (ws : List (Fin n × Fin n × ℚ)) (u v : Fin n) : ℚ :=
  (ws.filter fun e => decide ((e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u))).foldr
    (fun e acc => e.2.2 + acc) 0

/-- Canonical list of all ordered pairs `(u, v)` with `u < v`. -/
def orderedPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => decide (u.val < v.val)).map fun v => (u, v)

lemma mem_orderedPairs {n : ℕ} {p : Fin n × Fin n} :
    p ∈ orderedPairs n ↔ p.1.val < p.2.val := by
  rcases p with ⟨a, b⟩
  unfold orderedPairs
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨u, v, huv, rfl, rfl⟩; exact huv
  · intro h; exact ⟨a, b, h, rfl, rfl⟩

lemma orderedPairs_nodup (n : ℕ) : (orderedPairs n).Nodup := by
  unfold orderedPairs
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · refine ((List.nodup_finRange n).filter _).map ?_
    intro a b h; exact (Prod.mk.inj h).2
  · refine (List.nodup_finRange n).imp_of_mem ?_
    intro u _ v _ huv x hx1 hx2
    rcases List.mem_map.mp hx1 with ⟨a, _, rfl⟩
    rcases List.mem_map.mp hx2 with ⟨b, _, heq⟩
    exact huv (Prod.mk.inj heq).1.symm

lemma pairWeightSum_nonneg {n : ℕ} (ws : List (Fin n × Fin n × ℚ))
    (hpos : ∀ e ∈ ws, 0 < e.2.2) (u v : Fin n) : 0 ≤ pairWeightSum ws u v := by
  unfold pairWeightSum
  induction ws with
  | nil => simp
  | cons e rest ih =>
      have hpr : ∀ e' ∈ rest, 0 < e'.2.2 := fun e' h => hpos e' (List.mem_cons_of_mem _ h)
      have ihr := ih hpr
      simp only [List.filter_cons]
      split_ifs
      · simp only [List.foldr_cons]
        have he := hpos e List.mem_cons_self
        linarith
      · exact ihr

lemma pairWeightSum_cons {n : ℕ} (e : Fin n × Fin n × ℚ) (rest : List (Fin n × Fin n × ℚ))
    (u v : Fin n) :
    pairWeightSum (e :: rest) u v =
      (if (e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u) then e.2.2 else 0) +
      pairWeightSum rest u v := by
  unfold pairWeightSum
  simp only [List.filter_cons]
  by_cases h : (e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u)
  · simp [h]
  · simp [h]

lemma pairWeightSum_pos_exists {n : ℕ} (ws : List (Fin n × Fin n × ℚ)) (u v : Fin n)
    (h : 0 < pairWeightSum ws u v) :
    ∃ e ∈ ws, (e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u) := by
  induction ws with
  | nil => simp [pairWeightSum] at h
  | cons e rest ih =>
      rw [pairWeightSum_cons] at h
      by_cases hm : (e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u)
      · exact ⟨e, List.mem_cons_self, hm⟩
      · rw [if_neg hm, zero_add] at h
        obtain ⟨e', he', hm'⟩ := ih h
        exact ⟨e', List.mem_cons_of_mem _ he', hm'⟩

/-- Coalesced and axially compressed `TriangularWeightedHeisenbergInstance`! -/
def coalesceInstance (y : TriangularWeightedHeisenbergInstance) :
    TriangularWeightedHeisenbergInstance :=
  let csites := compressPoints y.sites
  have hlen : csites.length = y.sites.length := (compressPoints_spec y.sites).1
  let rawPairs : List (Fin csites.length × Fin csites.length × ℚ) :=
    (orderedPairs y.sites.length).filterMap fun p =>
      let w := pairWeightSum y.weights p.1 p.2
      if 0 < w then some (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩, w) else none
  { sites := csites
    nodup := (compressPoints_spec y.sites).2.1 y.nodup
    weights := rawPairs
    weights_pos := by
      intro e he
      rcases List.mem_filterMap.mp he with ⟨p, _, hp⟩
      dsimp only at hp
      split_ifs at hp with hw
      · cases hp; exact hw
    weights_adj := by
      intro e he
      rcases List.mem_filterMap.mp he with ⟨p, _, hp⟩
      dsimp only at hp
      split_ifs at hp with hw
      · cases hp
        obtain ⟨e0, he0, hm⟩ := pairWeightSum_pos_exists y.weights p.1 p.2 hw
        have hadj0 : triAdj y.sites[p.1.val] y.sites[p.2.val] := by
          rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have ha := y.weights_adj e0 he0
            simp only [h1, h2] at ha; exact ha
          · have ha := triAdj_symm (y.weights_adj e0 he0)
            simp only [h1, h2] at ha; exact ha
        dsimp only
        exact ((compressPoints_spec y.sites).2.2.1 p.1 p.2).mpr hadj0
    α := y.α
    β := y.β
    gap_pos := y.gap_pos }

/-- Coalesced instance preserves site count, thresholds, and exact `2^|V| × 2^|V|` Hamiltonian! -/
theorem coalesceInstance_spec (y : TriangularWeightedHeisenbergInstance) :
    let yc := coalesceInstance y
    (yc.sites.length = y.sites.length) ∧
    (∀ p ∈ yc.sites, 0 ≤ p.1 ∧ p.1 ≤ 2 * (y.sites.length : ℤ) ∧
      0 ≤ p.2 ∧ p.2 ≤ 2 * (y.sites.length : ℤ)) ∧
    (∀ e ∈ yc.weights, e.1.val < e.2.1.val) ∧
    ((yc.weights.map fun e => (e.1, e.2.1)).Nodup) ∧
    (yc.weights.length ≤ 3 * y.sites.length) ∧
    (∀ w : Fin y.sites.length, ∀ e₁ e₂ : Fin yc.weights.length,
      let u1 := yc.weights[e₁.val].1; let v1 := yc.weights[e₁.val].2.1
      let u2 := yc.weights[e₂.val].1; let v2 := yc.weights[e₂.val].2.1
      let p1 := if u1.val = w.val then triDirIdx yc.sites[u1.val] yc.sites[v1.val]
                else triDirIdx yc.sites[v1.val] yc.sites[u1.val]
      let p2 := if u2.val = w.val then triDirIdx yc.sites[u2.val] yc.sites[v2.val]
                else triDirIdx yc.sites[v2.val] yc.sites[u2.val]
      (u1.val = w.val ∨ v1.val = w.val) → (u2.val = w.val ∨ v2.val = w.val) →
      p1 = p2 → e₁ = e₂) := by
  intro yc
  have hlen : yc.sites.length = y.sites.length := (compressPoints_spec y.sites).1
  have hlt : ∀ e ∈ yc.weights, e.1.val < e.2.1.val := by
    intro e he
    rcases List.mem_filterMap.mp he with ⟨p, hp, hsome⟩
    dsimp only at hsome
    split_ifs at hsome with hw
    · cases hsome; exact mem_orderedPairs.mp hp
  have hnd_pairs : (yc.weights.map fun e => (e.1, e.2.1)).Nodup := by
    have hfm : ∀ {α β γ : Type} (l : List α) (P : α → Prop) [DecidablePred P]
        (f : α → β) (g : β → γ),
        (l.filterMap fun x => if P x then some (f x) else none).map g =
        (l.filter fun x => decide (P x)).map (fun x => g (f x)) := by
      intro α β γ l P _ f g
      induction l with
      | nil => rfl
      | cons x rest ih =>
          simp only [List.filterMap_cons, List.filter_cons]
          by_cases hx : P x
          · simp [hx, ih]
          · simp [hx, ih]
    have hmap : yc.weights.map (fun e => (e.1.val, e.2.1.val)) =
        ((orderedPairs y.sites.length).filter fun p => decide (0 < pairWeightSum y.weights p.1 p.2)).map
          (fun p => (p.1.val, p.2.val)) :=
      hfm (orderedPairs y.sites.length) (fun p => 0 < pairWeightSum y.weights p.1 p.2)
        (fun p : Fin y.sites.length × Fin y.sites.length =>
          ((⟨p.1.val, by omega⟩ : Fin yc.sites.length),
           (⟨p.2.val, by omega⟩ : Fin yc.sites.length),
           pairWeightSum y.weights p.1 p.2))
        (fun e => (e.1.val, e.2.1.val))
    have hnd_nat : (yc.weights.map fun e => (e.1.val, e.2.1.val)).Nodup := by
      rw [hmap]
      refine ((orderedPairs_nodup y.sites.length).filter _).map ?_
      intro a b hab
      rcases Prod.mk.inj hab with ⟨h1, h2⟩
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    have hcomp : (yc.weights.map fun e => (e.1.val, e.2.1.val)) =
        (yc.weights.map fun e => (e.1, e.2.1)).map (fun p => (p.1.val, p.2.val)) := by
      simp [List.map_map]
    rw [hcomp] at hnd_nat
    exact List.Nodup.of_map _ hnd_nat
  have hdir_inj : ∀ w : Fin y.sites.length, ∀ e₁ e₂ : Fin yc.weights.length,
      let u1 := yc.weights[e₁.val].1; let v1 := yc.weights[e₁.val].2.1
      let u2 := yc.weights[e₂.val].1; let v2 := yc.weights[e₂.val].2.1
      let p1 := if u1.val = w.val then triDirIdx yc.sites[u1.val] yc.sites[v1.val]
                else triDirIdx yc.sites[v1.val] yc.sites[u1.val]
      let p2 := if u2.val = w.val then triDirIdx yc.sites[u2.val] yc.sites[v2.val]
                else triDirIdx yc.sites[v2.val] yc.sites[u2.val]
      (u1.val = w.val ∨ v1.val = w.val) → (u2.val = w.val ∨ v2.val = w.val) →
      p1 = p2 → e₁ = e₂ := by
    intro w e₁ e₂ u1 v1 u2 v2 p1 p2 hinc1 hinc2 hp_eq
    have hadj1 : triAdj yc.sites[u1.val] yc.sites[v1.val] := yc.weights_adj _ (List.getElem_mem _)
    have hadj2 : triAdj yc.sites[u2.val] yc.sites[v2.val] := yc.weights_adj _ (List.getElem_mem _)
    have hlt1 : u1.val < v1.val := hlt _ (List.getElem_mem _)
    have hlt2 : u2.val < v2.val := hlt _ (List.getElem_mem _)
    -- The other endpoint `o1` of `e₁` satisfies `yc.sites[o1] = ptAdd yc.sites[w] (triDir p1)`!
    let o1 : Fin yc.sites.length := if u1.val = w.val then v1 else u1
    let o2 : Fin yc.sites.length := if u2.val = w.val then v2 else u2
    have hsub1 : ptSub yc.sites[o1.val] yc.sites[w.val] = triDir p1 := by
      dsimp only [o1, p1]
      split_ifs with h1
      · have hidx : yc.sites[u1.val] = yc.sites[w.val] := by simp [h1]
        rw [← hidx]; exact (triDir_triDirIdx hadj1).symm
      · have hv1 : v1.val = w.val := hinc1.resolve_left h1
        have hidx : yc.sites[v1.val] = yc.sites[w.val] := by simp [hv1]
        rw [← hidx]; exact (triDir_triDirIdx (triAdj_symm hadj1)).symm
    have hsub2 : ptSub yc.sites[o2.val] yc.sites[w.val] = triDir p2 := by
      dsimp only [o2, p2]
      split_ifs with h2
      · have hidx : yc.sites[u2.val] = yc.sites[w.val] := by simp [h2]
        rw [← hidx]; exact (triDir_triDirIdx hadj2).symm
      · have hv2 : v2.val = w.val := hinc2.resolve_left h2
        have hidx : yc.sites[v2.val] = yc.sites[w.val] := by simp [hv2]
        rw [← hidx]; exact (triDir_triDirIdx (triAdj_symm hadj2)).symm
    have hsite_eq : yc.sites[o1.val] = yc.sites[o2.val] := by
      have h := hsub1.trans (congrArg triDir hp_eq) |>.trans hsub2.symm
      unfold ptSub at h
      rcases Prod.mk.inj h with ⟨hx, hy⟩
      exact Prod.ext (by omega) (by omega)
    have ho_eq : o1 = o2 := Fin.ext ((List.Nodup.getElem_inj_iff yc.nodup).mp hsite_eq)
    -- Therefore `{u1, v1} = {w, o1} = {w, o2} = {u2, v2}`, and since `u1 < v1` and `u2 < v2`, `(u1, v1) = (u2, v2)`!
    have hpair_eq : (u1, v1) = (u2, v2) := by
      dsimp only [o1, o2] at ho_eq
      split_ifs at ho_eq with h1 h2 h2
      · exact Prod.ext (Fin.ext (h1.trans h2.symm)) ho_eq
      · have hv2 : v2.val = w.val := hinc2.resolve_left h2
        have : v1.val = u2.val := congrArg Fin.val ho_eq
        omega
      · have hv1 : v1.val = w.val := hinc1.resolve_left h1
        have : u1.val = v2.val := congrArg Fin.val ho_eq
        omega
      · have hv1 : v1.val = w.val := hinc1.resolve_left h1
        have hv2 : v2.val = w.val := hinc2.resolve_left h2
        exact Prod.ext ho_eq (Fin.ext (hv1.trans hv2.symm))
    have hmap_eq : (yc.weights.map fun e => (e.1, e.2.1))[e₁.val]'(by simp) =
        (yc.weights.map fun e => (e.1, e.2.1))[e₂.val]'(by simp) := by
      simpa only [List.getElem_map] using hpair_eq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_pairs).mp hmap_eq)
  -- Handshaking degree bound: each vertex has at most 6 incident edges, so `2 * yc.weights.length ≤ 6 * nV`!
  have hcard_le : yc.weights.length ≤ 3 * y.sites.length := by
    have h2m : 2 * yc.weights.length =
        ∑ w : Fin y.sites.length,
          (Finset.univ.filter fun e : Fin yc.weights.length =>
            yc.weights[e.val].1.val = w.val ∨ yc.weights[e.val].2.1.val = w.val).card := by
      have hswap : ∑ w : Fin y.sites.length,
          (Finset.univ.filter fun e : Fin yc.weights.length =>
            yc.weights[e.val].1.val = w.val ∨ yc.weights[e.val].2.1.val = w.val).card =
          ∑ e : Fin yc.weights.length,
            (Finset.univ.filter fun w : Fin y.sites.length =>
              yc.weights[e.val].1.val = w.val ∨ yc.weights[e.val].2.1.val = w.val).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      have h2 : ∀ e : Fin yc.weights.length,
          (Finset.univ.filter fun w : Fin y.sites.length =>
            yc.weights[e.val].1.val = w.val ∨ yc.weights[e.val].2.1.val = w.val).card = 2 := fun e => by
        let w1 : Fin y.sites.length := ⟨yc.weights[e.val].1.val, by have := yc.weights[e.val].1.isLt; omega⟩
        let w2 : Fin y.sites.length := ⟨yc.weights[e.val].2.1.val, by have := yc.weights[e.val].2.1.isLt; omega⟩
        have hne : w1 ≠ w2 := by
          intro h; have := congrArg Fin.val h; dsimp [w1, w2] at this
          have := hlt _ (List.getElem_mem e.isLt); omega
        have hset : (Finset.univ.filter fun w : Fin y.sites.length =>
            yc.weights[e.val].1.val = w.val ∨ yc.weights[e.val].2.1.val = w.val) = {w1, w2} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, w1, w2]; tauto
        rw [hset, Finset.card_pair hne]
      simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hdeg6 : ∀ w : Fin y.sites.length,
        (Finset.univ.filter fun e : Fin yc.weights.length =>
          yc.weights[e.val].1.val = w.val ∨ yc.weights[e.val].2.1.val = w.val).card ≤ 6 := fun w => by
      let f : Fin yc.weights.length → Fin 6 := fun e =>
        if yc.weights[e.val].1.val = w.val then
          triDirIdx yc.sites[yc.weights[e.val].1.val] yc.sites[yc.weights[e.val].2.1.val]
        else
          triDirIdx yc.sites[yc.weights[e.val].2.1.val] yc.sites[yc.weights[e.val].1.val]
      let S := Finset.univ.filter fun e : Fin yc.weights.length =>
        yc.weights[e.val].1.val = w.val ∨ yc.weights[e.val].2.1.val = w.val
      have hinj : Set.InjOn f S := fun e₁ h1 e₂ h2 hfeq =>
        hdir_inj w e₁ e₂ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 hfeq
      calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin 6)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 6 := by simp
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hdeg6 w
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  exact ⟨hlen, (compressPoints_spec y.sites).2.2.2, hlt, hnd_pairs, hcard_le, hdir_inj⟩

/-- **Exact Hamiltonian Preservation under `coalesceInstance`**:
    `(coalesceInstance y).ham` has identical ground-state energy to `y.ham`
    (in fact identical matrix up to the canonical length equality `(coalesceInstance y).sites.length = y.sites.length`)! -/
theorem coalesceInstance_groundEnergy (y : TriangularWeightedHeisenbergInstance) :
    groundEnergy (coalesceInstance y).ham = groundEnergy y.ham := by
  have hlen : (coalesceInstance y).sites.length = y.sites.length := (coalesceInstance_spec y).1
  -- Show the two matrices are equal after casting `Fin (2^yc.sites.length)` to `Fin (2^y.sites.length)`!
  suffices hmat : ∀ (ws : List (Fin y.sites.length × Fin y.sites.length × ℚ)),
      (∀ e ∈ ws, 0 < e.2.2) →
      (∀ e ∈ ws, e.1 ≠ e.2.1) →
      (((orderedPairs y.sites.length).filterMap fun p =>
        let w := pairWeightSum ws p.1 p.2
        if 0 < w then some (((w : ℝ) : ℂ) • heisenberg y.sites.length p.1 p.2) else none).sum) =
      (ws.map fun e => ((e.2.2 : ℝ) : ℂ) • heisenberg y.sites.length e.1 e.2.1).sum by
    have hne : ∀ e ∈ y.weights, e.1 ≠ e.2.1 := by
      intro e he hEq
      have ha := y.weights_adj e he
      have hidx : y.sites[e.1.val] = y.sites[e.2.1.val] := by simp [hEq]
      rw [hidx, triAdj_iff_triDist_eq_one] at ha; simp [triDist] at ha
    have hsum_eq := hmat y.weights y.weights_pos hne
    -- Connect `(coalesceInstance y).ham` to `y.ham` entrywise via `hlen`!
    have hge_cast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂)
        (A : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ n₁)) ℂ)
        (B : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ n₂)) ℂ),
        (∀ (i j : Fin (2 ^ n₁)), A i j = B ⟨i.val, by rw [← h]; exact i.isLt⟩ ⟨j.val, by rw [← h]; exact j.isLt⟩) →
        groundEnergy A = groundEnergy B := by
      intro n₁ n₂ h A B hab
      subst h
      congr 1; ext i j; exact hab i j
    refine hge_cast hlen (coalesceInstance y).ham y.ham fun i j => ?_
    unfold TriangularWeightedHeisenbergInstance.ham
    rw [← hsum_eq]
    unfold coalesceInstance
    dsimp only
    have hlen' : (compressPoints y.sites).length = y.sites.length := (compressPoints_spec y.sites).1
    have hheis : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (u v : Fin n₁) (r c : Fin (2 ^ n₁)),
        heisenberg n₁ u v r c =
        heisenberg n₂ ⟨u.val, by omega⟩ ⟨v.val, by omega⟩
          ⟨r.val, by rw [← h]; exact r.isLt⟩ ⟨c.val, by rw [← h]; exact c.isLt⟩ := by
      intro n₁ n₂ h; subst h; intro u v r c; rfl
    have hlist_eq : ∀ (l : List (Fin y.sites.length × Fin y.sites.length))
        (i' j' : Fin (2 ^ (compressPoints y.sites).length)),
        ((l.filterMap fun p =>
            let w := pairWeightSum y.weights p.1 p.2
            if 0 < w then some ((⟨p.1.val, by omega⟩ : Fin (compressPoints y.sites).length),
                                (⟨p.2.val, by omega⟩ : Fin (compressPoints y.sites).length), w)
            else none).map fun e =>
              ((e.2.2 : ℝ) : ℂ) • heisenberg (compressPoints y.sites).length e.1 e.2.1).sum i' j' =
        (l.filterMap fun p =>
            let w := pairWeightSum y.weights p.1 p.2
            if 0 < w then some (((w : ℝ) : ℂ) • heisenberg y.sites.length p.1 p.2) else none).sum
          ⟨i'.val, by rw [← hlen']; exact i'.isLt⟩ ⟨j'.val, by rw [← hlen']; exact j'.isLt⟩ := by
      intro l i' j'
      induction l with
      | nil => simp only [List.filterMap_nil, List.map_nil, List.sum_nil, Matrix.zero_apply]
      | cons p rest ih =>
          simp only [List.filterMap_cons]
          by_cases hw : 0 < pairWeightSum y.weights p.1 p.2
          · simp only [hw, ↓reduceIte, List.map_cons, List.sum_cons, Matrix.add_apply]
            rw [ih]; congr 1
            simp only [Matrix.smul_apply, smul_eq_mul]
            congr 1
            exact hheis hlen' ⟨p.1.val, by omega⟩ ⟨p.2.val, by omega⟩ i' j'
          · simp only [hw, ↓reduceIte, ih]
    exact hlist_eq (orderedPairs y.sites.length) i j
  intro ws hpos hne
  -- Replace `filterMap (if 0 < w then ...)` by full sum over `orderedPairs` (since `w = 0` contributes `0`)!
  have hfull : ∀ (l : List (Fin y.sites.length × Fin y.sites.length)),
      (l.filterMap fun p =>
        let w := pairWeightSum ws p.1 p.2
        if 0 < w then some (((w : ℝ) : ℂ) • heisenberg y.sites.length p.1 p.2) else none).sum =
      (l.map fun p =>
        ((pairWeightSum ws p.1 p.2 : ℝ) : ℂ) • heisenberg y.sites.length p.1 p.2).sum := by
    have hnn := pairWeightSum_nonneg ws hpos
    intro l
    induction l with
    | nil => simp
    | cons p rest ih =>
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        by_cases hw : 0 < pairWeightSum ws p.1 p.2
        · simp only [hw, ↓reduceIte, List.sum_cons, ih]
        · have hw0 : pairWeightSum ws p.1 p.2 = 0 := le_antisymm (le_of_not_gt hw) (hnn p.1 p.2)
          rw [if_neg hw, hw0, Rat.cast_zero, Complex.ofReal_zero, zero_smul, zero_add]
          exact ih
  rw [hfull (orderedPairs y.sites.length)]
  -- Now prove by induction on `ws`!
  clear hpos hfull
  induction ws with
  | nil =>
      simp [pairWeightSum]
  | cons e rest ih =>
      have hne_r : ∀ e' ∈ rest, e'.1 ≠ e'.2.1 := fun e' h => hne e' (List.mem_cons_of_mem _ h)
      have he_ne : e.1 ≠ e.2.1 := hne e List.mem_cons_self
      simp only [List.map_cons, List.sum_cons]
      rw [← ih hne_r]
      have hsplit : ∀ l : List (Fin y.sites.length × Fin y.sites.length),
          (l.map fun p => ((pairWeightSum (e :: rest) p.1 p.2 : ℝ) : ℂ) • heisenberg y.sites.length p.1 p.2).sum =
          (l.map fun p => ((if (e.1 = p.1 ∧ e.2.1 = p.2) ∨ (e.1 = p.2 ∧ e.2.1 = p.1)
              then ((e.2.2 : ℝ) : ℂ) • heisenberg y.sites.length p.1 p.2 else 0))).sum +
          (l.map fun p => ((pairWeightSum rest p.1 p.2 : ℝ) : ℂ) • heisenberg y.sites.length p.1 p.2).sum := by
        intro l; induction l with
        | nil => simp
        | cons p tl iht =>
            simp only [List.map_cons, List.sum_cons]
            rw [iht, pairWeightSum_cons, Rat.cast_add, Complex.ofReal_add, add_smul]
            by_cases hm : (e.1 = p.1 ∧ e.2.1 = p.2) ∨ (e.1 = p.2 ∧ e.2.1 = p.1)
            · simp only [hm, ↓reduceIte]; abel
            · simp only [hm, ↓reduceIte, Rat.cast_zero, Complex.ofReal_zero, zero_smul, zero_add]; abel
      rw [hsplit (orderedPairs y.sites.length)]
      congr 1
      -- Exactly ONE pair `p* = (min e.1 e.2.1, max e.1 e.2.1)` in `orderedPairs` matches `e`!
      let pstar : Fin y.sites.length × Fin y.sites.length :=
        if e.1.val < e.2.1.val then (e.1, e.2.1) else (e.2.1, e.1)
      have hpstar_mem : pstar ∈ orderedPairs y.sites.length := by
        rw [mem_orderedPairs]
        have hne' : e.1.val ≠ e.2.1.val := fun hv => he_ne (Fin.ext hv)
        by_cases h : e.1.val < e.2.1.val
        · simp [pstar, h]
        · simp only [pstar, h, ↓reduceIte]; omega
      have hpstar_eq : ((e.2.2 : ℝ) : ℂ) • heisenberg y.sites.length pstar.1 pstar.2 =
          ((e.2.2 : ℝ) : ℂ) • heisenberg y.sites.length e.1 e.2.1 := by
        dsimp [pstar]; split_ifs
        · rfl
        · rw [heisenberg_symm]
      have huniq : ∀ p ∈ orderedPairs y.sites.length,
          ((e.1 = p.1 ∧ e.2.1 = p.2) ∨ (e.1 = p.2 ∧ e.2.1 = p.1)) ↔ p = pstar := by
        intro p hp
        have hltp := mem_orderedPairs.mp hp
        dsimp only [pstar]
        split_ifs with h1
        · constructor
          · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
            · exact Prod.ext h1'.symm h2'.symm
            · have := congrArg Fin.val h1'; have := congrArg Fin.val h2'; omega
          · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
        · constructor
          · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
            · have := congrArg Fin.val h1'; have := congrArg Fin.val h2'; omega
            · exact Prod.ext h2'.symm h1'.symm
          · rintro rfl; exact Or.inr ⟨rfl, rfl⟩
      have hsum_single : ∀ {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
          (a : α) (ha : a ∈ l) (f : α → Matrix (Fin (2 ^ y.sites.length)) (Fin (2 ^ y.sites.length)) ℂ),
          (l.map fun x => if x = a then f x else 0).sum = f a := by
        intro α _ l hnd a ha f
        have hsum_zero : ∀ (r : List α) (g : α → Matrix (Fin (2 ^ y.sites.length)) (Fin (2 ^ y.sites.length)) ℂ),
            (∀ x ∈ r, g x = 0) → (r.map g).sum = 0 := by
          intro r g hg
          induction r with
          | nil => simp
          | cons z zs ihz =>
              simp only [List.map_cons, List.sum_cons, hg z List.mem_cons_self, zero_add]
              exact ihz fun x hx => hg x (List.mem_cons_of_mem _ hx)
        induction l with
        | nil => simp at ha
        | cons hd tl iht =>
            rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_tl⟩
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp ha with rfl | htl
            · rw [if_pos rfl, hsum_zero tl _ (fun x hx => if_neg fun h => hnot (by subst h; exact hx)), add_zero]
            · rw [if_neg (fun h => hnot (by subst h; exact htl)), zero_add]
              exact iht hnd_tl htl
      have hrew : ((orderedPairs y.sites.length).map fun p =>
            if (e.1 = p.1 ∧ e.2.1 = p.2) ∨ (e.1 = p.2 ∧ e.2.1 = p.1)
            then ((e.2.2 : ℝ) : ℂ) • heisenberg y.sites.length p.1 p.2 else 0) =
          ((orderedPairs y.sites.length).map fun p =>
            if p = pstar then ((e.2.2 : ℝ) : ℂ) • heisenberg y.sites.length p.1 p.2 else 0) := by
        refine List.map_congr_left fun p hp => ?_
        by_cases h : p = pstar
        · rw [if_pos ((huniq p hp).mpr h), if_pos h]
        · rw [if_neg (mt (huniq p hp).mp h), if_neg h]
      rw [hrew, hsum_single (orderedPairs y.sites.length) (orderedPairs_nodup y.sites.length)
        pstar hpstar_mem (fun p : Fin y.sites.length × Fin y.sites.length =>
          ((e.2.2 : ℝ) : ℂ) • heisenberg y.sites.length p.1 p.2), hpstar_eq]

end QMC.Routing.FullCompiler
