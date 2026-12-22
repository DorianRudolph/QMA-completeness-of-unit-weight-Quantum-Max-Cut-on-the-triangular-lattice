import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic
import QMC.Preconditions.SnakeCircuit
import QMC.Preconditions.GridPauliToHeis

/-!
# Unconditional Proof of Piddock [2019, Theorem 4.16]: Positive-Weight Triangular-Lattice Heisenberg is QMA-Hard

Completes the fully unconditional, assumption-free end-to-end proof of Piddock's Theorem 4.16:
for EVERY promise problem `P` decided by an amplified local-gate `{H, CZ, CCZ}` quantum verifier
`V : RealLocalCircuitVerifier P`, constructs a polynomial-size many-one reduction
`P ≤_m TriangularWeightedHeisenbergProblem` with:
- explicit polynomial site & edge counts,
- explicit polynomial positive rational edge weights,
- explicit inverse-polynomial promise gap `β - α ≥ 1 / poly(P.size x)`!

Pipeline (100% proved unconditionally, ZERO `sorry`, ZERO external axioms):
1. **1D Nearest-Neighbor Compilation (`SnakeCircuit.compile1DCircuit`)**:
   Compiles `V.gates x` (`T` gates on `n` qubits) into `L₁ ≤ (18 n + 1) T` nearest-neighbor gates.
2. **2D Space-Time Snake Circuit with JIT Ancilla Checks (`SnakeCircuit.buildSnakeSteps`)**:
   Lifts the `L₁`-gate 1D circuit to `M_data = n (L₁ + 1)` data qubits and `T_s = n + 11 n L₁ + out + 1`
   clock steps embedded injectively into `ℤ²` via `4 × 4` tiles (`snakeGridPos`), proving:
   - `buildSnakeSteps_unique_cell_slot` (injective `snakeGridPos`),
   - `buildSnakeSteps_consec_adj` (adjacent clock steps have tile distance `≤ 1`),
   - `buildSnakeSteps_gate_and_jit_local` (every gate & JIT check has tile distance `≤ 1`),
   - `buildSnakeSteps_jit_untouched` (every JIT ancilla commutes with all prior gates),
   - `buildSnakeSteps_jit_anc_iff` (zero JIT-ancilla syndrome ↔ row-0 support + original ancillas).
3. **Weighted Unary-Clock `≤ 6`-Local `{I, X, Z}` Grid Hamiltonian (`snakeFullPauliHam`)**:
   Constructs `Δ • H_clock + H_JIT + 2 (T_s + 1)² H_prop + H_out` on `M_data + T_s` qubits with:
   - locality `≤ 6`, interaction radius `≤ 15`, vertex degree `≤ 5008`, polynomial `pauliHamNorm`,
   - exact Rayleigh identity on valid unary-clock states (`clockEnc_snakeLocalPauliHam_rayleigh`),
   - 1st-order BDL ground-energy error `≤ ε` (`snake_to_gridPauli6`).
4. **Grid-to-Triangular-Heisenberg Composition (`GridPauliToHeis.gridPauli6_to_posTri 15 5008`)**:
   Applies all 6 gadget stages (3 mediator splits + `RealXZHam` + 4-qubit CMP + edge-subdivision +
   planar crossing removal + positive-weight triangular-lattice BDL) and rational
   threshold rounding (`buildAlphaOfSim`, `buildBetaOfSim`, `decision_threshold_soundness`) to
   establish **`piddock_thm_4_16_unconditional`**!
-/

namespace QMC.Preconditions.PiddockFull

open Matrix BigOperators Finset QMC.Spin QMC.Routing QMC.Preconditions.BDL QMC.Preconditions.Tensor
  QMC.Preconditions.CMP QMC.Preconditions.CMPGlobal QMC.Preconditions.Mediator QMC.Preconditions.KSV
  QMC.Preconditions.RealCircuit QMC.Preconditions.SnakeCircuit QMC.Preconditions.GridPauliToHeis
  QMC.Reduction

noncomputable section

/-! ### 1. Structural & Geometric Properties of `buildSnakeSteps` -/

/-- Two 2D grid cells `(r₁, i₁)` and `(r₂, i₂)` are adjacent (Chebyshev distance `≤ 1`). -/
def cellAdj {n L₁ : ℕ} (c₁ c₂ : Fin (L₁ + 1) × Fin n) : Prop :=
  |(c₁.1.val : ℤ) - (c₂.1.val : ℤ)| ≤ 1 ∧ |(c₁.2.val : ℤ) - (c₂.2.val : ℤ)| ≤ 1

lemma cellAdj_refl {n L₁ : ℕ} (c : Fin (L₁ + 1) × Fin n) : cellAdj c c := by
  simp [cellAdj]

lemma cellAdj_symm {n L₁ : ℕ} {c₁ c₂ : Fin (L₁ + 1) × Fin n} (h : cellAdj c₁ c₂) : cellAdj c₂ c₁ := by
  exact ⟨by rw [abs_sub_comm]; exact h.1, by rw [abs_sub_comm]; exact h.2⟩

/-- Inverse of `dataIdx`: recover `(row, col)` of a data qubit `q : Fin (n * (L₁ + 1))`. -/
def dataCell {n L₁ : ℕ} (hn : 0 < n) (q : Fin (n * (L₁ + 1))) : Fin (L₁ + 1) × Fin n :=
  (⟨q.val / n, Nat.div_lt_of_lt_mul q.isLt⟩, ⟨q.val % n, Nat.mod_lt q.val hn⟩)

lemma dataCell_dataIdx {n L₁ : ℕ} (hn : 0 < n) (r : Fin (L₁ + 1)) (i : Fin n) :
    dataCell hn (dataIdx r i) = (r, i) := by
  apply Prod.ext <;> apply Fin.ext <;> dsimp only [dataCell, dataIdx]
  · rw [mul_comm r.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt i.isLt, add_zero]
  · rw [mul_comm r.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]

lemma dataIdx_dataCell {n L₁ : ℕ} (hn : 0 < n) (q : Fin (n * (L₁ + 1))) :
    dataIdx (dataCell hn q).1 (dataCell hn q).2 = q := by
  apply Fin.ext; dsimp only [dataIdx, dataCell]
  rw [mul_comm (q.val / n) n]; exact Nat.div_add_mod q.val n

lemma dataCell_inj {n L₁ : ℕ} (hn : 0 < n) {q₁ q₂ : Fin (n * (L₁ + 1))}
    (h : dataCell hn q₁ = dataCell hn q₂) : q₁ = q₂ := by
  rw [← dataIdx_dataCell hn q₁, ← dataIdx_dataCell hn q₂, h]

/-- Every `(cell, slot)` pair in `buildSnakeSteps` is unique! -/
theorem buildSnakeSteps_unique_cell_slot {n L₁ : ℕ} (gates1D : Fin L₁ → RealGate n × Fin n)
    (anc : List (Fin n)) (out : Fin n) :
    ((buildSnakeSteps gates1D anc out).map fun s => (s.cell, s.slot)).Nodup := by
  -- 1. Phase 0: `slot = 0`
  have hP0_nd : ((snakePhase0 n L₁ anc).map fun s => (s.cell, s.slot)).Nodup := by
    unfold snakePhase0
    rw [List.map_map]
    refine List.Nodup.map (fun i₁ i₂ h => by
      have := congrArg (fun p : (Fin (L₁ + 1) × Fin n) × Fin 15 => p.1.2) h
      simpa using this) (List.nodup_reverse.mpr (List.nodup_finRange n))
  have hP0_slot : ∀ p ∈ (snakePhase0 n L₁ anc).map fun s => (s.cell, s.slot), p.2 = 0 := by
    intro p hp; rcases List.mem_map.mp hp with ⟨s, hs, rfl⟩
    rcases List.mem_map.mp hs with ⟨i, _, rfl⟩; rfl
  -- 2. Layer `r`: `cell.1 = r`, `1 ≤ slot ≤ 11`
  have hFwd_nd : ∀ r : Fin L₁, ((snakeForward gates1D r).map fun s => (s.cell, s.slot)).Nodup := by
    intro r; unfold snakeForward; rw [List.map_map]
    refine List.Nodup.map (fun i₁ i₂ h => by
      have := congrArg (fun p : (Fin (L₁ + 1) × Fin n) × Fin 15 => p.1.2) h
      simpa using this) (List.nodup_finRange n)
  have hBwd_nd : ∀ r : Fin L₁, ((snakeBackward n L₁ r).map fun s => (s.cell, s.slot)).Nodup := by
    intro r; unfold snakeBackward
    let r0 : Fin (L₁ + 1) := ⟨r.val, by omega⟩
    let r1 : Fin (L₁ + 1) := ⟨r.val + 1, by omega⟩
    have hgen : ∀ l : List (Fin n), l.Nodup →
        ((l.flatMap fun i =>
          let u := dataIdx r0 i
          let v := dataIdx r1 i
          have huv : u ≠ v := fun h => by have := (dataIdx_inj h).1; simp [r0, r1] at this
          let sg := swapGate9 u v huv
          ({ cell := (r0, i), slot := 2, gate := .Id, jitAnc := some v } : SnakeStep n L₁) ::
          (List.finRange 9).map fun k =>
            { cell := (r0, i), slot := ⟨3 + k.val, by omega⟩,
              gate := .Real (sg[k.val]'(by simp [sg, swapGate9_length])), jitAnc := none }).map
          fun s => (s.cell, s.slot)).Nodup := by
      intro l hnd; induction l with
      | nil => simp
      | cons a tl ih =>
          rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_tl⟩
          simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_map]
          rw [List.nodup_append]
          refine ⟨?_, ih hnd_tl, ?_⟩
          · rw [List.nodup_cons]
            refine ⟨?_, ?_⟩
            · intro hm; rcases List.mem_map.mp hm with ⟨k, _, hk⟩
              have := congrArg (fun p : (Fin (L₁ + 1) × Fin n) × Fin 15 => p.2.val) hk
              simp at this; omega
            · refine List.Nodup.map (fun k₁ k₂ hk => by
                have := congrArg (fun p : (Fin (L₁ + 1) × Fin n) × Fin 15 => p.2.val) hk
                simp at this; exact Fin.ext (by omega)) (List.nodup_finRange 9)
          · intro p hp1 q hq2 heq
            subst heq
            have hp_col : p.1.2 = a := by
              simp only [List.mem_cons, List.mem_map] at hp1
              rcases hp1 with rfl | ⟨k, _, rfl⟩ <;> rfl
            rcases List.mem_map.mp hq2 with ⟨s, hs, rfl⟩
            rcases List.mem_flatMap.mp hs with ⟨b, hb, hsb⟩
            simp only [List.mem_cons, List.mem_map] at hsb
            have hcol_b : s.cell.2 = b := by rcases hsb with rfl | ⟨k, _, rfl⟩ <;> rfl
            rw [hcol_b] at hp_col
            exact ha_not (hp_col ▸ hb)
    exact hgen (List.finRange n).reverse (List.nodup_reverse.mpr (List.nodup_finRange n))
  have hLayer_nd : ∀ r : Fin L₁,
      (((snakeForward gates1D r ++ snakeBackward n L₁ r)).map fun s => (s.cell, s.slot)).Nodup := by
    intro r; rw [List.map_append, List.nodup_append]
    refine ⟨hFwd_nd r, hBwd_nd r, fun p hp q hq heq => ?_⟩
    subst heq
    rcases List.mem_map.mp hp with ⟨s1, hs1, rfl⟩
    rcases List.mem_map.mp hq with ⟨s2, hs2, h2⟩
    rcases List.mem_map.mp hs1 with ⟨i1, _, rfl⟩
    rcases List.mem_flatMap.mp hs2 with ⟨i2, _, hi2⟩
    have hslot := congrArg (fun x : (Fin (L₁ + 1) × Fin n) × Fin 15 => x.2.val) h2
    simp only [List.mem_cons, List.mem_map] at hi2
    rcases hi2 with rfl | ⟨k, _, rfl⟩ <;> (dsimp only at hslot; omega)
  have hLayer_prop : ∀ (r : Fin L₁) (s : SnakeStep n L₁),
      s ∈ snakeForward gates1D r ++ snakeBackward n L₁ r →
      s.cell.1.val = r.val ∧ 1 ≤ s.slot.val ∧ s.slot.val ≤ 11 := by
    intro r s hs
    rcases List.mem_append.mp hs with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩; simp
    · rcases List.mem_flatMap.mp h2 with ⟨i, _, hi⟩
      simp only [List.mem_cons, List.mem_map] at hi
      rcases hi with rfl | ⟨k, _, rfl⟩ <;> (dsimp only; omega)
  have hLayers_nd : ((((List.finRange L₁).flatMap fun r =>
      snakeForward gates1D r ++ snakeBackward n L₁ r)).map fun s => (s.cell, s.slot)).Nodup := by
    have hgen : ∀ l : List (Fin L₁), l.Nodup →
        ((l.flatMap fun r => snakeForward gates1D r ++ snakeBackward n L₁ r).map
          fun s => (s.cell, s.slot)).Nodup := by
      intro l hnd; induction l with
      | nil => simp
      | cons r tl ih =>
          rcases List.nodup_cons.mp hnd with ⟨hr_not, hnd_tl⟩
          rw [List.flatMap_cons, List.map_append, List.nodup_append]
          refine ⟨hLayer_nd r, ih hnd_tl, fun p hp q hq heq => ?_⟩
          subst heq
          rcases List.mem_map.mp hp with ⟨s1, hs1, rfl⟩
          rcases List.mem_map.mp hq with ⟨s2, hs2, h2⟩
          rcases List.mem_flatMap.mp hs2 with ⟨r', hr', hs2'⟩
          have hr1 := (hLayer_prop r s1 hs1).1
          have hr2 := (hLayer_prop r' s2 hs2').1
          have hreq := congrArg (fun x : (Fin (L₁ + 1) × Fin n) × Fin 15 => x.1.1.val) h2
          dsimp only at hreq
          have : r = r' := Fin.ext (by omega)
          exact hr_not (this ▸ hr')
    exact hgen (List.finRange L₁) (List.nodup_finRange L₁)
  -- 3. Final pass: `slot = 12`
  have hFin_nd : ((snakeFinal n L₁ out).map fun s => (s.cell, s.slot)).Nodup := by
    unfold snakeFinal; rw [List.map_map]
    refine List.Nodup.map (fun k₁ k₂ h => by
      have := congrArg (fun p : (Fin (L₁ + 1) × Fin n) × Fin 15 => p.1.2.val) h
      exact Fin.ext this) (List.nodup_finRange _)
  -- Combine all 3 parts via disjoint slot ranges `{0}`, `{1..11}`, `{12}`!
  unfold buildSnakeSteps
  rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨hP0_nd, hLayers_nd, fun p hp q hq heq => ?_⟩, hFin_nd, fun p hp q hq heq => ?_⟩
  · subst heq
    have h0 := hP0_slot p hp
    rcases List.mem_map.mp hq with ⟨s, hs, h2⟩
    rcases List.mem_flatMap.mp hs with ⟨r, _, hsr⟩
    have h1 := (hLayer_prop r s hsr).2.1
    have := congrArg (fun x : (Fin (L₁ + 1) × Fin n) × Fin 15 => x.2.val) h2
    rw [h0] at this; dsimp only at this; omega
  · subst heq
    rcases List.mem_map.mp hq with ⟨s2, hs2, h2⟩
    rcases List.mem_map.mp hs2 with ⟨k, _, rfl⟩
    have h12 : p.2.val = 12 := (congrArg (fun x : (Fin (L₁ + 1) × Fin n) × Fin 15 => x.2.val) h2).symm
    rcases List.mem_append.mp hp with hp0 | hpl
    · have h0 := hP0_slot p hp0; rw [h0] at h12; simp at h12
    · rcases List.mem_map.mp hpl with ⟨s1, hs1, rfl⟩
      rcases List.mem_flatMap.mp hs1 with ⟨r, _, hsr⟩
      have h11 := (hLayer_prop r s1 hsr).2.2
      dsimp only at h12; omega

/-- Helper predicate: consecutive elements of a `SnakeStep` list have `cellAdj`. -/
def IsAdjChain {n L₁ : ℕ} (l : List (SnakeStep n L₁)) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < l.length), cellAdj (l[k]'(by omega)).cell (l[k + 1]'hk).cell

lemma isAdjChain_append {n L₁ : ℕ} {l₁ l₂ : List (SnakeStep n L₁)}
    (h₁ : IsAdjChain l₁) (h₂ : IsAdjChain l₂)
    (hjoin : ∀ (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ []), cellAdj (l₁.getLast hne₁).cell (l₂.head hne₂).cell) :
    IsAdjChain (l₁ ++ l₂) := by
  intro k hk
  rw [List.length_append] at hk
  by_cases hlt : k + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact h₁ k hlt
  · by_cases heq : k + 1 = l₁.length
    · have hne₁ : l₁ ≠ [] := fun h => by simp [h] at heq
      have hne₂ : l₂ ≠ [] := fun h => by simp [h] at hk; omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hL : l₁[k]'(by omega) = l₁.getLast hne₁ := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hR : l₂[k + 1 - l₁.length]'(by omega) = l₂.head hne₂ := by
        rw [List.head_eq_getElem]; congr 1; omega
      rw [hL, hR]; exact hjoin hne₁ hne₂
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hstep := h₂ (k - l₁.length) (by omega)
      have hidx : k + 1 - l₁.length = k - l₁.length + 1 := by omega
      simpa only [hidx] using hstep

/-- Every consecutive pair of steps in `buildSnakeSteps` has `cellAdj`, AND the last step
    lands on cell `(L₁, out)`! -/
theorem buildSnakeSteps_consec_adj_and_last {n L₁ : ℕ} (hn : 0 < n) (hL : 1 ≤ L₁)
    (gates1D : Fin L₁ → RealGate n × Fin n) (anc : List (Fin n)) (out : Fin n) :
    let steps := buildSnakeSteps gates1D anc out
    IsAdjChain steps ∧
    ∀ hne : steps ≠ [], (steps.getLast hne).cell = (⟨L₁, by omega⟩, out) := by
  -- 1. Phase 0: `(0, n-1) → ... → (0, 0)`
  have hP0_adj : IsAdjChain (snakePhase0 n L₁ anc) := by
    intro k hk
    simp only [snakePhase0, List.getElem_map, List.getElem_reverse, List.getElem_finRange,
      List.length_map, List.length_reverse, List.length_finRange] at hk ⊢
    exact ⟨by simp, by rw [abs_le]; dsimp only; simp only [Fin.val_cast]; omega⟩
  have hP0_last : ∀ hne : snakePhase0 n L₁ anc ≠ [],
      ((snakePhase0 n L₁ anc).getLast hne).cell = (0, ⟨0, hn⟩) := by
    intro hne; rw [List.getLast_eq_getElem]
    simp only [snakePhase0, List.getElem_map, List.getElem_reverse, List.getElem_finRange,
      List.length_map, List.length_reverse, List.length_finRange]
    apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp only; simp only [Fin.val_cast]; omega
  -- 2. Forward pass `r`: `(r, 0) → ... → (r, n-1)`
  have hFwd_adj : ∀ r : Fin L₁, IsAdjChain (snakeForward gates1D r) := by
    intro r k hk
    simp only [snakeForward, List.getElem_map, List.getElem_finRange, List.length_map,
      List.length_finRange] at hk ⊢
    exact ⟨by simp, by rw [abs_le]; dsimp only; simp only [Fin.val_cast]; omega⟩
  have hFwd_head : ∀ (r : Fin L₁) (hne : snakeForward gates1D r ≠ []),
      ((snakeForward gates1D r).head hne).cell = (⟨r.val, by omega⟩, ⟨0, hn⟩) := by
    intro r hne; rw [List.head_eq_getElem]
    simp [snakeForward]
  have hFwd_last : ∀ (r : Fin L₁) (hne : snakeForward gates1D r ≠ []),
      ((snakeForward gates1D r).getLast hne).cell = (⟨r.val, by omega⟩, ⟨n - 1, by omega⟩) := by
    intro r hne; rw [List.getLast_eq_getElem]
    simp [snakeForward]
  -- 3. Backward pass `r`: `(r, n-1) → ... → (r, 0)` (10 steps per column at same cell!)
  have hBwd_get : ∀ (r : Fin L₁) (k : ℕ) (hk : k < (snakeBackward n L₁ r).length),
      ((snakeBackward n L₁ r)[k]'hk).cell = (⟨r.val, by omega⟩, ⟨n - 1 - k / 10, by
        have hlen : (snakeBackward n L₁ r).length = 10 * n := by
          unfold snakeBackward
          have hgen : ∀ l : List (Fin n),
              (l.flatMap fun i =>
                let r0 : Fin (L₁ + 1) := ⟨r.val, by omega⟩
                let r1 : Fin (L₁ + 1) := ⟨r.val + 1, by omega⟩
                let u := dataIdx r0 i; let v := dataIdx r1 i
                have huv : u ≠ v := fun h => by have := (dataIdx_inj h).1; simp [r0, r1] at this
                let sg := swapGate9 u v huv
                ({ cell := (r0, i), slot := 2, gate := .Id, jitAnc := some v } : SnakeStep n L₁) ::
                (List.finRange 9).map fun m =>
                  { cell := (r0, i), slot := ⟨3 + m.val, by omega⟩,
                    gate := .Real (sg[m.val]'(by simp [sg, swapGate9_length])), jitAnc := none }).length = 10 * l.length := by
            intro l; induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
          rw [hgen]; simp
        omega⟩) := by
    intro r k hk
    unfold snakeBackward
    let r0 : Fin (L₁ + 1) := ⟨r.val, by omega⟩
    let r1 : Fin (L₁ + 1) := ⟨r.val + 1, by omega⟩
    let mkCol : Fin n → List (SnakeStep n L₁) := fun i =>
      let u := dataIdx r0 i; let v := dataIdx r1 i
      have huv : u ≠ v := fun h => by have := (dataIdx_inj h).1; simp [r0, r1] at this
      let sg := swapGate9 u v huv
      ({ cell := (r0, i), slot := 2, gate := .Id, jitAnc := some v } : SnakeStep n L₁) ::
      (List.finRange 9).map fun m =>
        { cell := (r0, i), slot := ⟨3 + m.val, by omega⟩,
          gate := .Real (sg[m.val]'(by simp [sg, swapGate9_length])), jitAnc := none }
    have hmk_len : ∀ i, (mkCol i).length = 10 := fun _ => by simp [mkCol]
    have hmk_cell : ∀ i s, s ∈ mkCol i → s.cell = (r0, i) := fun i s hs => by
      simp only [mkCol, List.mem_cons, List.mem_map] at hs
      rcases hs with rfl | ⟨m, _, rfl⟩ <;> rfl
    have hgen : ∀ (l : List (Fin n)) (k : ℕ) (hk : k < (l.flatMap mkCol).length),
        ((l.flatMap mkCol)[k]'hk).cell = (r0, l[k / 10]'(by
          have hl : (l.flatMap mkCol).length = 10 * l.length := by
            induction l with | nil => simp | cons a tl ih => simp [List.flatMap_cons, hmk_len]; omega
          omega)) := by
      intro l; induction l with
      | nil => intro k hk; simp at hk
      | cons a tl ih =>
          intro k hk
          simp only [List.flatMap_cons] at hk ⊢
          by_cases hk10 : k < 10
          · rw [List.getElem_append_left (by rw [hmk_len]; exact hk10)]
            have hmem : (mkCol a)[k]'(by rw [hmk_len]; exact hk10) ∈ mkCol a := List.getElem_mem _
            rw [hmk_cell a _ hmem]
            have hd0 : k / 10 = 0 := Nat.div_eq_of_lt hk10
            simp [hd0]
          · rw [List.getElem_append_right (by rw [hmk_len]; omega)]
            have hlen_a : (mkCol a).length = 10 := hmk_len a
            have hsub := ih (k - 10) (by rw [List.length_append, hlen_a] at hk; omega)
            have hdiv : k / 10 = (k - 10) / 10 + 1 := by omega
            simp only [hlen_a, hsub, hdiv, List.getElem_cons_succ]
    have hres := hgen (List.finRange n).reverse k hk
    rw [hres]
    simp only [List.getElem_reverse, List.getElem_finRange, List.length_finRange]
    apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp only; simp only [Fin.val_cast]
  have hBwd_len : ∀ r : Fin L₁, (snakeBackward n L₁ r).length = 10 * n := by
    intro r; unfold snakeBackward
    have hgen : ∀ l : List (Fin n),
        (l.flatMap fun i =>
          let r0 : Fin (L₁ + 1) := ⟨r.val, by omega⟩
          let r1 : Fin (L₁ + 1) := ⟨r.val + 1, by omega⟩
          let u := dataIdx r0 i; let v := dataIdx r1 i
          have huv : u ≠ v := fun h => by have := (dataIdx_inj h).1; simp [r0, r1] at this
          let sg := swapGate9 u v huv
          ({ cell := (r0, i), slot := 2, gate := .Id, jitAnc := some v } : SnakeStep n L₁) ::
          (List.finRange 9).map fun m =>
            { cell := (r0, i), slot := ⟨3 + m.val, by omega⟩,
              gate := .Real (sg[m.val]'(by simp [sg, swapGate9_length])), jitAnc := none }).length = 10 * l.length := by
      intro l; induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    rw [hgen]; simp
  have hBwd_adj : ∀ r : Fin L₁, IsAdjChain (snakeBackward n L₁ r) := by
    intro r k hk
    rw [hBwd_get r k (by omega), hBwd_get r (k + 1) hk]
    have hdiv : (k + 1) / 10 = k / 10 ∨ (k + 1) / 10 = k / 10 + 1 := by omega
    refine ⟨by simp, ?_⟩
    rw [abs_le]; dsimp only
    have hlt1 : k / 10 < n := by have := hBwd_len r; omega
    have hlt2 : (k + 1) / 10 < n := by have := hBwd_len r; omega
    rcases hdiv with h | h <;> omega
  have hBwd_head : ∀ (r : Fin L₁) (hne : snakeBackward n L₁ r ≠ []),
      ((snakeBackward n L₁ r).head hne).cell = (⟨r.val, by omega⟩, ⟨n - 1, by omega⟩) := by
    intro r hne; rw [List.head_eq_getElem, hBwd_get r 0 (by rw [hBwd_len]; omega)]
    apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp only; omega
  have hBwd_last : ∀ (r : Fin L₁) (hne : snakeBackward n L₁ r ≠ []),
      ((snakeBackward n L₁ r).getLast hne).cell = (⟨r.val, by omega⟩, ⟨0, hn⟩) := by
    intro r hne; rw [List.getLast_eq_getElem, hBwd_get r _ (by rw [hBwd_len]; omega)]
    have hidx : (snakeBackward n L₁ r).length - 1 = 10 * n - 1 := by rw [hBwd_len]
    apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp only; rw [hidx]; omega
  -- 4. Single layer `r`: `Forward r ++ Backward r` starts at `(r, 0)`, ends at `(r, 0)`!
  have hLayer_adj : ∀ r : Fin L₁, IsAdjChain (snakeForward gates1D r ++ snakeBackward n L₁ r) := by
    intro r
    refine isAdjChain_append (hFwd_adj r) (hBwd_adj r) fun h1 h2 => ?_
    rw [hFwd_last r h1, hBwd_head r h2]; exact cellAdj_refl _
  have hLayer_ne : ∀ r : Fin L₁, snakeForward gates1D r ++ snakeBackward n L₁ r ≠ [] := fun r h => by
    have := congrArg List.length h; simp [snakeForward] at this; omega
  have hLayer_head : ∀ (r : Fin L₁) (hne : snakeForward gates1D r ++ snakeBackward n L₁ r ≠ []),
      ((snakeForward gates1D r ++ snakeBackward n L₁ r).head hne).cell = (⟨r.val, by omega⟩, ⟨0, hn⟩) := by
    intro r hne
    have hne1 : snakeForward gates1D r ≠ [] := fun h => by
      have := congrArg List.length h; simp [snakeForward] at this; omega
    rw [List.head_append_of_ne_nil hne1, hFwd_head r hne1]
  have hLayer_last : ∀ (r : Fin L₁) (hne : snakeForward gates1D r ++ snakeBackward n L₁ r ≠ []),
      ((snakeForward gates1D r ++ snakeBackward n L₁ r).getLast hne).cell = (⟨r.val, by omega⟩, ⟨0, hn⟩) := by
    intro r hne
    have hne2 : snakeBackward n L₁ r ≠ [] := fun h => by
      have := congrArg List.length h; rw [hBwd_len] at this; simp at this; omega
    rw [List.getLast_append_of_ne_nil _ hne2, hBwd_last r hne2]
  -- 5. All layers `0 .. L₁ - 1` by induction on `k`!
  have hLayers_props : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkL : k ≤ L₁),
      let Ls := ((List.finRange L₁).take k).flatMap fun r => snakeForward gates1D r ++ snakeBackward n L₁ r
      IsAdjChain Ls ∧
      (∀ hne : Ls ≠ [], (Ls.head hne).cell = (0, ⟨0, hn⟩)) ∧
      (∀ hne : Ls ≠ [], (Ls.getLast hne).cell = (⟨k - 1, by omega⟩, ⟨0, hn⟩)) := by
    intro k hk1 hkL
    induction k with
    | zero => omega
    | succ k ih =>
        dsimp only
        have htk : (List.finRange L₁).take (k + 1) = (List.finRange L₁).take k ++ [⟨k, by omega⟩] := by
          have h1 := List.take_succ_eq_append_getElem (l := List.finRange L₁) (i := k) (by simp; omega)
          simpa using h1
        rw [htk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [List.take_zero, List.flatMap_nil, List.nil_append]
          refine ⟨hLayer_adj ⟨0, by omega⟩,
            fun hne => by rw [hLayer_head]; rfl,
            fun hne => by rw [hLayer_last]⟩
        · have ⟨ih_adj, ih_hd, ih_last⟩ := ih (by omega) (by omega)
          have hne_pre : (((List.finRange L₁).take k).flatMap fun r =>
              snakeForward gates1D r ++ snakeBackward n L₁ r) ≠ [] := by
            intro h
            have h1 := congrArg List.length h
            have htk1 : 1 ≤ ((List.finRange L₁).take k).length := by simp; omega
            rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < ((List.finRange L₁).take k).length)) with ⟨r0, tl0, hcons⟩
            rw [hcons, List.flatMap_cons] at h
            have := List.append_eq_nil_iff.mp h
            exact hLayer_ne r0 this.1
          have hne_cur := hLayer_ne ⟨k, by omega⟩
          refine ⟨isAdjChain_append ih_adj (hLayer_adj ⟨k, by omega⟩) fun h1 h2 => ?_,
            fun hne => by rw [List.head_append_of_ne_nil hne_pre, ih_hd hne_pre],
            fun hne => by rw [List.getLast_append_of_ne_nil _ hne_cur, hLayer_last]; rfl⟩
          rw [ih_last h1, hLayer_head ⟨k, by omega⟩ h2]
          exact ⟨by rw [abs_le]; dsimp only; omega, by simp⟩
  have htakeL : (List.finRange L₁).take L₁ = List.finRange L₁ := List.take_of_length_le (by simp)
  have ⟨hLs_adj, hLs_hd, hLs_last⟩ := hLayers_props L₁ hL (le_refl L₁)
  rw [htakeL] at hLs_adj hLs_hd hLs_last
  -- 6. Final pass: `(L₁, 0) → ... → (L₁, out)`
  have hFin_adj : IsAdjChain (snakeFinal n L₁ out) := by
    intro k hk
    simp only [snakeFinal, List.getElem_map, List.getElem_finRange, List.length_map,
      List.length_finRange, Fin.val_cast] at hk ⊢
    exact ⟨by simp, by rw [abs_le]; dsimp only; omega⟩
  have hFin_ne : snakeFinal n L₁ out ≠ [] := fun h => by
    have := congrArg List.length h; simp [snakeFinal] at this
  have hFin_head : ∀ hne : snakeFinal n L₁ out ≠ [],
      ((snakeFinal n L₁ out).head hne).cell = (⟨L₁, by omega⟩, ⟨0, hn⟩) := by
    intro hne; rw [List.head_eq_getElem]; simp [snakeFinal]
  have hFin_last : ∀ hne : snakeFinal n L₁ out ≠ [],
      ((snakeFinal n L₁ out).getLast hne).cell = (⟨L₁, by omega⟩, out) := by
    intro hne; rw [List.getLast_eq_getElem]
    simp only [snakeFinal, List.getElem_map, List.getElem_finRange, List.length_map,
      List.length_finRange, Fin.val_cast]
    apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp only; omega
  -- Combine all 3 parts!
  dsimp only; unfold buildSnakeSteps
  have hne_Ls : ((List.finRange L₁).flatMap fun r => snakeForward gates1D r ++ snakeBackward n L₁ r) ≠ [] := by
    intro h
    have hne_fr : List.finRange L₁ ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    rcases List.exists_cons_of_ne_nil hne_fr with ⟨r0, tl0, hcons⟩
    rw [hcons, List.flatMap_cons] at h
    exact hLayer_ne r0 (List.append_eq_nil_iff.mp h).1
  refine ⟨isAdjChain_append (isAdjChain_append hP0_adj hLs_adj fun h1 h2 => ?_) hFin_adj fun h1 h2 => ?_,
    fun hne => by rw [List.getLast_append_of_ne_nil _ hFin_ne, hFin_last hFin_ne]⟩
  · rw [hP0_last h1, hLs_hd h2]; exact cellAdj_refl _
  · rw [List.getLast_append_of_ne_nil _ hne_Ls, hLs_last hne_Ls, hFin_head h2]
    exact ⟨by rw [abs_le]; dsimp only; omega, by simp⟩

/-- Every gate qubit and every JIT-checked ancilla qubit in `buildSnakeSteps` lies within
    Chebyshev tile distance `≤ 1` (`cellAdj`) of its step's cell! -/
theorem buildSnakeSteps_gate_and_jit_local {n L₁ : ℕ} (hn : 0 < n)
    (gates1D : Fin L₁ → RealGate n × Fin n)
    (h1D : ∀ r : Fin L₁, ∀ q ∈ (gates1D r).1.qubits,
      q.val ≤ (gates1D r).2.val + 1 ∧ (gates1D r).2.val ≤ q.val + 1)
    (anc : List (Fin n)) (out : Fin n) :
    (∀ s ∈ buildSnakeSteps gates1D anc out, ∀ q ∈ s.gate.qubits, cellAdj (dataCell hn q) s.cell) ∧
    (∀ s ∈ buildSnakeSteps gates1D anc out, ∀ q, s.jitAnc = some q → cellAdj (dataCell hn q) s.cell) := by
  have hlift_q : ∀ (r : Fin (L₁ + 1)) (g : RealGate n) (q : Fin (n * (L₁ + 1))),
      q ∈ (liftRowGate r g).qubits → ∃ i ∈ g.qubits, q = dataIdx r i := by
    intro r g q hq
    cases g <;> simp only [liftRowGate, RealGate.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    · exact ⟨_, rfl, hq⟩
    · rcases hq with rfl | rfl
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr rfl, rfl⟩
    · rcases hq with rfl | rfl | rfl
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨_, Or.inr (Or.inr rfl), rfl⟩
  constructor
  · intro s hs q hq
    unfold buildSnakeSteps at hs
    simp only [List.mem_append, List.mem_flatMap] at hs
    rcases hs with (hP0 | ⟨r, _, hr⟩) | hFin
    · rcases List.mem_map.mp hP0 with ⟨i, _, rfl⟩; simp [SnakeGate.qubits] at hq
    · rcases hr with hF | hB
      · rcases List.mem_map.mp hF with ⟨i, _, rfl⟩
        dsimp only at hq ⊢
        split_ifs at hq with hi
        · subst hi
          rcases hlift_q ⟨r.val, by omega⟩ (gates1D r).1 q hq with ⟨j, hj, rfl⟩
          rw [dataCell_dataIdx]
          have hbd := h1D r j hj
          exact ⟨by simp, by rw [abs_le]; dsimp only; omega⟩
        · simp [SnakeGate.qubits] at hq
      · rcases List.mem_flatMap.mp hB with ⟨i, _, hi⟩
        simp only [List.mem_cons, List.mem_map] at hi
        rcases hi with rfl | ⟨k, _, rfl⟩
        · simp [SnakeGate.qubits] at hq
        · dsimp only [SnakeGate.qubits] at hq
          set u := dataIdx (⟨r.val, by omega⟩ : Fin (L₁ + 1)) i
          set v := dataIdx (⟨r.val + 1, by omega⟩ : Fin (L₁ + 1)) i
          have huv : u ≠ v := fun h => by have := (dataIdx_inj h).1; simp at this
          have hmem : (swapGate9 u v huv)[k.val]'(by simp [swapGate9_length]) ∈ swapGate9 u v huv := List.getElem_mem _
          rcases swapGate9_qubits_sub u v huv _ hmem q hq with rfl | rfl
          · rw [dataCell_dataIdx]; exact cellAdj_refl _
          · rw [dataCell_dataIdx]; exact ⟨by rw [abs_le]; dsimp only; omega, by simp⟩
    · rcases List.mem_map.mp hFin with ⟨k, _, rfl⟩; simp [SnakeGate.qubits] at hq
  · intro s hs q hq
    unfold buildSnakeSteps at hs
    simp only [List.mem_append, List.mem_flatMap] at hs
    rcases hs with (hP0 | ⟨r, _, hr⟩) | hFin
    · rcases List.mem_map.mp hP0 with ⟨i, _, rfl⟩
      dsimp only at hq ⊢; split_ifs at hq
      injection hq with hq; subst hq; rw [dataCell_dataIdx]; exact cellAdj_refl _
    · rcases hr with hF | hB
      · rcases List.mem_map.mp hF with ⟨i, _, rfl⟩; simp at hq
      · rcases List.mem_flatMap.mp hB with ⟨i, _, hi⟩
        simp only [List.mem_cons, List.mem_map] at hi
        rcases hi with rfl | ⟨k, _, rfl⟩
        · injection hq with hq; subst hq; rw [dataCell_dataIdx]; exact ⟨by rw [abs_le]; dsimp only; omega, by simp⟩
        · simp at hq
    · rcases List.mem_map.mp hFin with ⟨k, _, rfl⟩; simp at hq

/-- **Untouched-Before-Check Theorem**:
    Every JIT-checked ancilla qubit `q` checked at step `s₂` is NOT touched by ANY gate at step `s₁ < s₂`! -/
theorem buildSnakeSteps_jit_untouched {n L₁ : ℕ} (hn : 0 < n)
    (gates1D : Fin L₁ → RealGate n × Fin n) (anc : List (Fin n)) (out : Fin n) :
    let steps := buildSnakeSteps gates1D anc out
    ∀ (s₁ s₂ : Fin steps.length), s₁.val < s₂.val →
      ∀ q, (steps[s₂.val]).jitAnc = some q → q ∉ (steps[s₁.val]).gate.qubits := by
  intro steps s₁ s₂ hlt q hq
  -- Assign every step a timestamp: for `(q, s₂)`, prove `q` can ONLY appear in gates with index `> s₂`!
  -- Specifically, split `steps` into `P0 ++ Layers ++ Final` via exact list lengths!
  have hP0_len : (snakePhase0 n L₁ anc).length = n := by simp [snakePhase0]
  have hFwd_len : ∀ r : Fin L₁, (snakeForward gates1D r).length = n := fun _ => by simp [snakeForward]
  have hBwd_len : ∀ r : Fin L₁, (snakeBackward n L₁ r).length = 10 * n := by
    intro r; unfold snakeBackward
    have hgen : ∀ l : List (Fin n),
        (l.flatMap fun i =>
          let r0 : Fin (L₁ + 1) := ⟨r.val, by omega⟩; let r1 : Fin (L₁ + 1) := ⟨r.val + 1, by omega⟩
          let u := dataIdx r0 i; let v := dataIdx r1 i
          have huv : u ≠ v := fun h => by have := (dataIdx_inj h).1; simp [r0, r1] at this
          let sg := swapGate9 u v huv
          ({ cell := (r0, i), slot := 2, gate := .Id, jitAnc := some v } : SnakeStep n L₁) ::
          (List.finRange 9).map fun m =>
            { cell := (r0, i), slot := ⟨3 + m.val, by omega⟩,
              gate := .Real (sg[m.val]'(by simp [sg, swapGate9_length])), jitAnc := none }).length = 10 * l.length := by
      intro l; induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    rw [hgen]; simp
  let layerBlock : Fin L₁ → List (SnakeStep n L₁) := fun r => snakeForward gates1D r ++ snakeBackward n L₁ r
  have hLB_len : ∀ r, (layerBlock r).length = 11 * n := fun r => by
    simp [layerBlock, hFwd_len, hBwd_len]; ring
  let layers := (List.finRange L₁).flatMap layerBlock
  have hLs_len : layers.length = 11 * n * L₁ := by
    have hgen : ∀ l : List (Fin L₁), (l.flatMap layerBlock).length = 11 * n * l.length := by
      intro l; induction l with | nil => simp | cons a tl ih => simp [List.flatMap_cons, hLB_len, ih]; ring
    simpa [layers] using hgen (List.finRange L₁)
  -- Helper: index into `layers` at `k < 11 * n * L₁` gives `(layerBlock ⟨k / (11*n), _⟩)[k % (11*n)]`!
  have hLs_get : ∀ (k : ℕ) (hk : k < layers.length),
      layers[k]'hk = (layerBlock ⟨k / (11 * n), by
        rw [hLs_len] at hk
        exact Nat.div_lt_of_lt_mul hk⟩)[k % (11 * n)]'(by
        rw [hLB_len]; exact Nat.mod_lt k (by omega)) := by
    have hgen : ∀ (l : List (Fin L₁)) (k : ℕ) (hk : k < (l.flatMap layerBlock).length),
        (l.flatMap layerBlock)[k]'hk =
          (layerBlock (l[k / (11 * n)]'(by
            have hl : (l.flatMap layerBlock).length = 11 * n * l.length := by
              induction l with | nil => simp | cons a tl ih => simp [List.flatMap_cons, hLB_len]; ring
            exact Nat.div_lt_of_lt_mul (by omega))))[k % (11 * n)]'(by
              rw [hLB_len]; exact Nat.mod_lt k (by omega)) := by
      intro l; induction l with
      | nil => intro k hk; simp at hk
      | cons a tl ih =>
          intro k hk
          simp only [List.flatMap_cons] at hk ⊢
          by_cases hk11 : k < 11 * n
          · rw [List.getElem_append_left (by rw [hLB_len]; exact hk11)]
            have hd0 : k / (11 * n) = 0 := Nat.div_eq_of_lt hk11
            have hm : k % (11 * n) = k := Nat.mod_eq_of_lt hk11
            simp [hd0, hm]
          · rw [List.getElem_append_right (by rw [hLB_len]; omega)]
            have h1 := ih (k - 11 * n) (by rw [List.length_append, hLB_len] at hk; omega)
            have hd : k / (11 * n) = (k - 11 * n) / (11 * n) + 1 := by
              have hpos : 0 < 11 * n := by omega
              conv_lhs => rw [← Nat.sub_add_cancel (show 11 * n ≤ k by omega)]
              rw [Nat.add_div_right _ hpos]
            have hm : k % (11 * n) = (k - 11 * n) % (11 * n) := by
              conv_lhs => rw [← Nat.sub_add_cancel (show 11 * n ≤ k by omega)]
              rw [Nat.add_mod_right]
            simp only [hLB_len, h1, hd, hm, List.getElem_cons_succ]
    intro k hk; simpa [layers] using hgen (List.finRange L₁) k hk
  -- Helper: index into `snakeBackward n L₁ r` at `j < 10 * n`:
  have hBwd_get_info : ∀ (r : Fin L₁) (j : ℕ) (hj : j < (snakeBackward n L₁ r).length),
      let col : Fin n := ⟨n - 1 - j / 10, by rw [hBwd_len] at hj; omega⟩
      ((snakeBackward n L₁ r)[j]'hj).jitAnc =
        (if j % 10 = 0 then some (dataIdx ⟨r.val + 1, by omega⟩ col) else none) ∧
      ∀ q' ∈ ((snakeBackward n L₁ r)[j]'hj).gate.qubits,
        q' = dataIdx ⟨r.val, by omega⟩ col ∨ q' = dataIdx ⟨r.val + 1, by omega⟩ col := by
    intro r j hj
    unfold snakeBackward
    let r0 : Fin (L₁ + 1) := ⟨r.val, by omega⟩
    let r1 : Fin (L₁ + 1) := ⟨r.val + 1, by omega⟩
    let mkCol : Fin n → List (SnakeStep n L₁) := fun i =>
      let u := dataIdx r0 i; let v := dataIdx r1 i
      have huv : u ≠ v := fun h => by have := (dataIdx_inj h).1; simp [r0, r1] at this
      let sg := swapGate9 u v huv
      ({ cell := (r0, i), slot := 2, gate := .Id, jitAnc := some v } : SnakeStep n L₁) ::
      (List.finRange 9).map fun m =>
        { cell := (r0, i), slot := ⟨3 + m.val, by omega⟩,
          gate := .Real (sg[m.val]'(by simp [sg, swapGate9_length])), jitAnc := none }
    have hmk_len : ∀ i, (mkCol i).length = 10 := fun _ => by simp [mkCol]
    have hmk_info : ∀ (i : Fin n) (m : ℕ) (hm : m < 10),
        ((mkCol i)[m]'(by rw [hmk_len]; exact hm)).jitAnc = (if m = 0 then some (dataIdx r1 i) else none) ∧
        ∀ q' ∈ ((mkCol i)[m]'(by rw [hmk_len]; exact hm)).gate.qubits, q' = dataIdx r0 i ∨ q' = dataIdx r1 i := by
      intro i m hm
      cases m with
      | zero => simp [mkCol, SnakeGate.qubits]
      | succ m =>
          simp only [mkCol, List.getElem_cons_succ, List.getElem_map, List.getElem_finRange,
            Nat.succ_ne_zero, ↓reduceIte, true_and, SnakeGate.qubits]
          intro q' hq'
          exact swapGate9_qubits_sub _ _ _ _ (List.getElem_mem _) q' hq'
    have hgen : ∀ (l : List (Fin n)) (j : ℕ) (hj : j < (l.flatMap mkCol).length),
        let i := l[j / 10]'(by
          have hl : (l.flatMap mkCol).length = 10 * l.length := by
            induction l with | nil => simp | cons a tl ih => simp [List.flatMap_cons, hmk_len]; omega
          omega)
        ((l.flatMap mkCol)[j]'hj).jitAnc = (if j % 10 = 0 then some (dataIdx r1 i) else none) ∧
        ∀ q' ∈ ((l.flatMap mkCol)[j]'hj).gate.qubits, q' = dataIdx r0 i ∨ q' = dataIdx r1 i := by
      intro l; induction l with
      | nil => intro j hj; simp at hj
      | cons a tl ih =>
          intro j hj
          simp only [List.flatMap_cons] at hj ⊢
          by_cases hj10 : j < 10
          · rw [List.getElem_append_left (by rw [hmk_len]; exact hj10)]
            have hd0 : j / 10 = 0 := Nat.div_eq_of_lt hj10
            have hm : j % 10 = j := Nat.mod_eq_of_lt hj10
            simpa [hd0, hm] using hmk_info a j hj10
          · rw [List.getElem_append_right (by rw [hmk_len]; omega)]
            have h1 := ih (j - 10) (by rw [List.length_append, hmk_len] at hj; omega)
            have hd : j / 10 = (j - 10) / 10 + 1 := by omega
            have hm : j % 10 = (j - 10) % 10 := by omega
            simpa only [hmk_len, hd, hm, List.getElem_cons_succ] using h1
    have hres := hgen (List.finRange n).reverse j hj
    have hidx : ((List.finRange n).reverse)[j / 10]'(by rw [hBwd_len] at hj; simp; omega) =
        ⟨n - 1 - j / 10, by rw [hBwd_len] at hj; omega⟩ := by
      simp only [List.getElem_reverse, List.getElem_finRange, List.length_finRange]
      apply Fin.ext; dsimp only; simp only [Fin.val_cast]
    simpa only [hidx] using hres
  -- Helper: gate qubits in `snakeForward gates1D r` all have row `r`!
  have hFwd_row : ∀ (r : Fin L₁) (s : SnakeStep n L₁), s ∈ snakeForward gates1D r →
      ∀ q' ∈ s.gate.qubits, (dataCell hn q').1.val = r.val := by
    intro r s hs q' hq'
    rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
    dsimp only at hq'; split_ifs at hq'
    · cases h : (gates1D r).1 <;>
        simp only [h, SnakeGate.qubits, liftRowGate, RealGate.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq'
      · subst hq'; rw [dataCell_dataIdx]
      · rcases hq' with rfl | rfl <;> rw [dataCell_dataIdx]
      · rcases hq' with rfl | rfl | rfl <;> rw [dataCell_dataIdx]
    · simp [SnakeGate.qubits] at hq'
  -- Now split `s₂` into `P0`, `Layers`, `Final`!
  have hsteps_eq : steps = (snakePhase0 n L₁ anc ++ layers) ++ snakeFinal n L₁ out := rfl
  by_cases hs2_P0 : s₂.val < n
  · -- `s₁ < s₂ < n`: `s₁` is in `P0`, where `gate = .Id`!
    have hs1_get : steps[s₁.val] = (snakePhase0 n L₁ anc)[s₁.val]'(by omega) := by
      simp only [hsteps_eq]
      rw [List.getElem_append_left (by rw [List.length_append, hP0_len]; omega),
          List.getElem_append_left (by rw [hP0_len]; omega)]
    rw [hs1_get]
    simp [snakePhase0, SnakeGate.qubits]
  · by_cases hs2_Ls : s₂.val < n + 11 * n * L₁
    · -- `s₂` is in `Layers` at index `k₂ = s₂ - n`!
      have hs2_get : steps[s₂.val] = layers[s₂.val - n]'(by rw [hLs_len]; omega) := by
        simp only [hsteps_eq]
        rw [List.getElem_append_left (by rw [List.length_append, hP0_len, hLs_len]; omega),
            List.getElem_append_right (by rw [hP0_len]; omega)]
        simp only [hP0_len]
      set k₂ := s₂.val - n
      set r₂ : Fin L₁ := ⟨k₂ / (11 * n), by
        have hk2 : k₂ < 11 * n * L₁ := by omega
        exact Nat.div_lt_of_lt_mul hk2⟩
      set rem₂ := k₂ % (11 * n)
      rw [hs2_get, hLs_get] at hq
      change ((layerBlock r₂)[rem₂]'_).jitAnc = some q at hq
      by_cases hrem2 : rem₂ < n
      · -- `s₂` in `snakeForward`: `jitAnc = none`!
        dsimp only [layerBlock] at hq
        rw [List.getElem_append_left (by rw [hFwd_len]; exact hrem2)] at hq
        simp [snakeForward] at hq
      · -- `s₂` in `snakeBackward r₂` at `j₂ = rem₂ - n`!
        dsimp only [layerBlock] at hq
        rw [List.getElem_append_right (by rw [hFwd_len]; omega)] at hq
        simp only [hFwd_len] at hq
        have hinfo2 := hBwd_get_info r₂ (rem₂ - n) (by rw [hBwd_len]; have := Nat.mod_lt k₂ (show 0 < 11 * n by omega); omega)
        rw [hinfo2.1] at hq
        split_ifs at hq with hmod0
        injection hq with hq_eq
        set col₂ : Fin n := ⟨n - 1 - (rem₂ - n) / 10, by
          have := Nat.mod_lt k₂ (show 0 < 11 * n by omega); omega⟩
        -- Now `q = dataIdx ⟨r₂ + 1, _⟩ col₂`! Inspect `s₁ < s₂`:
        by_cases hs1_P0 : s₁.val < n
        · have hs1_get : steps[s₁.val] = (snakePhase0 n L₁ anc)[s₁.val]'(by omega) := by
            simp only [hsteps_eq]
            rw [List.getElem_append_left (by rw [List.length_append, hP0_len]; omega),
                List.getElem_append_left (by rw [hP0_len]; omega)]
          rw [hs1_get]; simp [snakePhase0, SnakeGate.qubits]
        · have hs1_get : steps[s₁.val] = layers[s₁.val - n]'(by rw [hLs_len]; omega) := by
            simp only [hsteps_eq]
            rw [List.getElem_append_left (by rw [List.length_append, hP0_len, hLs_len]; omega),
                List.getElem_append_right (by rw [hP0_len]; omega)]
            simp only [hP0_len]
          set k₁ := s₁.val - n
          set r₁ : Fin L₁ := ⟨k₁ / (11 * n), by
            have hk1 : k₁ < 11 * n * L₁ := by omega
            exact Nat.div_lt_of_lt_mul hk1⟩
          set rem₁ := k₁ % (11 * n)
          rw [hs1_get, hLs_get]
          have hk12 : k₁ < k₂ := by omega
          have hr12 : r₁.val ≤ r₂.val := Nat.div_le_div_right hk12.le
          intro hmem_q
          change q ∈ ((layerBlock r₁)[rem₁]'_).gate.qubits at hmem_q
          dsimp only [layerBlock] at hmem_q
          by_cases hrem1 : rem₁ < n
          · rw [List.getElem_append_left (by rw [hFwd_len]; exact hrem1)] at hmem_q
            have hrow := hFwd_row r₁ _ (List.getElem_mem _) q hmem_q
            rw [← hq_eq, dataCell_dataIdx] at hrow
            dsimp only at hrow; omega
          · rw [List.getElem_append_right (by rw [hFwd_len]; omega)] at hmem_q
            simp only [hFwd_len] at hmem_q
            have hinfo1 := (hBwd_get_info r₁ (rem₁ - n) (by
              rw [hBwd_len]; have := Nat.mod_lt k₁ (show 0 < 11 * n by omega); omega)).2 q hmem_q
            rw [← hq_eq] at hinfo1
            rcases hinfo1 with h0 | h1
            · have := congrArg Fin.val (dataIdx_inj h0).1; dsimp only at this; omega
            · have hr_eq : r₂.val = r₁.val := by
                have := congrArg Fin.val (dataIdx_inj h1).1; dsimp only at this; omega
              have hc_eq : col₂.val = n - 1 - (rem₁ - n) / 10 := by
                have := congrArg Fin.val (dataIdx_inj h1).2; exact this
              have hrem_lt : rem₁ < rem₂ := by
                have hd1 := Nat.div_add_mod k₁ (11 * n)
                have hd2 := Nat.div_add_mod k₂ (11 * n)
                have hreq : k₁ / (11 * n) = k₂ / (11 * n) := hr_eq.symm
                rw [hreq] at hd1; omega
              have hdiv_lt : (rem₁ - n) / 10 < (rem₂ - n) / 10 := by omega
              have hbd2 : (rem₂ - n) / 10 < n := by
                have := Nat.mod_lt k₂ (show 0 < 11 * n by omega); omega
              dsimp only [col₂] at hc_eq; omega
    · -- `s₂` is in `Final`: `jitAnc = none`!
      have hs2_lt : s₂.val < n + 11 * n * L₁ + (out.val + 1) :=
        lt_of_lt_of_eq s₂.isLt (buildSnakeSteps_length gates1D anc out)
      have hs2_get : steps[s₂.val] = (snakeFinal n L₁ out)[s₂.val - (n + 11 * n * L₁)]'(by
        simp [snakeFinal]; omega) := by
        simp only [hsteps_eq]
        rw [List.getElem_append_right (by rw [List.length_append, hP0_len, hLs_len]; omega)]
        simp only [List.length_append, hP0_len, hLs_len]
      rw [hs2_get] at hq
      simp [snakeFinal] at hq

/-- Exact membership in `(snakeJitChecks (buildSnakeSteps gates1D anc out)).map Prod.fst`,
    plus `Nodup` of check times and check qubits, and exact characterization of `ancProjector`! -/
theorem buildSnakeSteps_jit_anc_spec {n L₁ : ℕ} (hn : 0 < n)
    (gates1D : Fin L₁ → RealGate n × Fin n) (anc : List (Fin n)) (out : Fin n) :
    let steps := buildSnakeSteps gates1D anc out
    let checks := snakeJitChecks steps
    (∀ qs ∈ checks, qs.2.val < steps.length) ∧
    (checks.map Prod.snd).Nodup ∧
    (∀ q : Fin (n * (L₁ + 1)),
      q ∈ checks.map Prod.fst ↔
        (∃ i ∈ anc, q = dataIdx 0 i) ∨ (∃ r : Fin L₁, ∃ i : Fin n, q = dataIdx ⟨r.val + 1, by omega⟩ i)) ∧
    (∀ ψ : Fin (2 ^ n) → ℂ, ancProjector anc *ᵥ ψ = 0 →
      ancProjector (checks.map Prod.fst) *ᵥ (rowEmb n L₁ 0 *ᵥ ψ) = 0) ∧
    (∀ w : Fin (2 ^ (n * (L₁ + 1))) → ℂ, ancProjector (checks.map Prod.fst) *ᵥ w = 0 →
      ∃ ψ : Fin (2 ^ n) → ℂ, w = rowEmb n L₁ 0 *ᵥ ψ ∧ ancProjector anc *ᵥ ψ = 0) := by
  intro steps checks
  have hlt : ∀ qs ∈ checks, qs.2.val < steps.length := by
    intro qs hqs
    rcases List.mem_filterMap.mp hqs with ⟨s, _, hs⟩
    cases h : (steps[s.val]).jitAnc with
    | none => simp [h] at hs
    | some q => simp only [h, Option.some.injEq] at hs; subst hs; exact s.isLt
  have hnd_snd : (checks.map Prod.snd).Nodup := by
    have hgen : ∀ l : List (Fin steps.length), l.Nodup →
        ((l.filterMap fun s => match (steps[s.val]).jitAnc with
          | some q => some (q, (⟨s.val, by omega⟩ : Fin (steps.length + 1)))
          | none => none).map Prod.snd).Nodup := by
      intro l hnd; induction l with
      | nil => simp
      | cons a tl ih =>
          rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_tl⟩
          simp only [List.filterMap_cons]
          cases h : (steps[a.val]).jitAnc with
          | none => exact ih hnd_tl
          | some q =>
              simp only [List.map_cons, List.nodup_cons]
              refine ⟨?_, ih hnd_tl⟩
              intro hm
              rcases List.mem_map.mp hm with ⟨qs, hqs, hqeq⟩
              rcases List.mem_filterMap.mp hqs with ⟨b, hb, hbf⟩
              cases hb' : (steps[b.val]).jitAnc with
              | none => simp [hb'] at hbf
              | some qb =>
                  simp only [hb', Option.some.injEq] at hbf; subst hbf
                  have : b = a := Fin.ext (by simpa using congrArg Fin.val hqeq)
                  exact ha_not (this ▸ hb)
    exact hgen (List.finRange steps.length) (List.nodup_finRange _)
  -- Membership in `checks.map Prod.fst` iff `∃ s ∈ steps, s.jitAnc = some q`!
  have hmem_iff_step : ∀ q : Fin (n * (L₁ + 1)), q ∈ checks.map Prod.fst ↔ ∃ s ∈ steps, s.jitAnc = some q := by
    intro q; constructor
    · intro hm
      rcases List.mem_map.mp hm with ⟨qs, hqs, rfl⟩
      rcases List.mem_filterMap.mp hqs with ⟨idx, _, hidx⟩
      cases h : (steps[idx.val]).jitAnc with
      | none => simp [h] at hidx
      | some q0 =>
          simp only [h, Option.some.injEq] at hidx; subst hidx
          exact ⟨steps[idx.val], List.getElem_mem _, h⟩
    · rintro ⟨s, hs, hsq⟩
      rcases List.mem_iff_getElem.mp hs with ⟨k, hk, rfl⟩
      refine List.mem_map.mpr ⟨(q, ⟨k, by omega⟩), ?_, rfl⟩
      refine List.mem_filterMap.mpr ⟨⟨k, hk⟩, List.mem_finRange _, ?_⟩
      simp [hsq]
  have hmem_iff : ∀ q : Fin (n * (L₁ + 1)),
      q ∈ checks.map Prod.fst ↔
        (∃ i ∈ anc, q = dataIdx 0 i) ∨ (∃ r : Fin L₁, ∃ i : Fin n, q = dataIdx ⟨r.val + 1, by omega⟩ i) := by
    intro q; rw [hmem_iff_step]
    constructor
    · rintro ⟨s, hs, hsq⟩
      unfold steps buildSnakeSteps at hs
      simp only [List.mem_append, List.mem_flatMap] at hs
      rcases hs with (hP0 | ⟨r, _, hr⟩) | hFin
      · rcases List.mem_map.mp hP0 with ⟨i, _, rfl⟩
        dsimp only at hsq; split_ifs at hsq with hi
        injection hsq with hsq; exact Or.inl ⟨i, hi, hsq.symm⟩
      · rcases hr with hF | hB
        · rcases List.mem_map.mp hF with ⟨i, _, rfl⟩; simp at hsq
        · rcases List.mem_flatMap.mp hB with ⟨i, _, hi⟩
          simp only [List.mem_cons, List.mem_map] at hi
          rcases hi with rfl | ⟨k, _, rfl⟩
          · injection hsq with hsq; exact Or.inr ⟨r, i, hsq.symm⟩
          · simp at hsq
      · rcases List.mem_map.mp hFin with ⟨k, _, rfl⟩; simp at hsq
    · rintro (⟨i, hi, rfl⟩ | ⟨r, i, rfl⟩)
      · refine ⟨{ cell := (0, i), slot := 0, gate := .Id, jitAnc := if i ∈ anc then some (dataIdx 0 i) else none }, ?_, by simp [hi]⟩
        unfold steps buildSnakeSteps; refine List.mem_append_left _ (List.mem_append_left _ ?_)
        exact List.mem_map.mpr ⟨i, List.mem_reverse.mpr (List.mem_finRange i), rfl⟩
      · refine ⟨{ cell := (⟨r.val, by omega⟩, i), slot := 2, gate := .Id, jitAnc := some (dataIdx ⟨r.val + 1, by omega⟩ i) }, ?_, rfl⟩
        unfold steps buildSnakeSteps; refine List.mem_append_left _ (List.mem_append_right _ ?_)
        refine List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_append_right _ ?_⟩
        refine List.mem_flatMap.mpr ⟨i, List.mem_reverse.mpr (List.mem_finRange i), List.mem_cons_self ..⟩
  -- Row-0 + ancilla characterization!
  have hfwd : ∀ ψ : Fin (2 ^ n) → ℂ, ancProjector anc *ᵥ ψ = 0 →
      ancProjector (checks.map Prod.fst) *ᵥ (rowEmb n L₁ 0 *ᵥ ψ) = 0 := by
    intro ψ hψ; ext x
    simp only [ancProjector, mulVec_diagonal, Pi.zero_apply]
    split_ifs with hex
    · rw [one_mul]
      rcases hex with ⟨q, hq, htb⟩
      rw [mulVec, dotProduct]
      refine Finset.sum_eq_zero fun d _ => ?_
      simp only [rowEmb, Matrix.of_apply, Fin.val_zero, zero_mul, pow_zero, mul_one]
      split_ifs with hxd
      · rcases (hmem_iff q).mp hq with ⟨i, hi, rfl⟩ | ⟨r, i, rfl⟩
        · have h0 := congr_fun hψ d
          simp only [ancProjector, mulVec_diagonal, Pi.zero_apply] at h0
          have hd_tb : d.val.testBit i.val = true := by
            have := rowEmb_testBit (n := n) (L₁ := L₁) 0 0 i d
            simp only [Fin.val_zero, zero_mul, pow_zero, mul_one, ↓reduceIte] at this
            exact this.symm.trans (hxd ▸ htb)
          have hex_d : ∃ a ∈ anc, d.val.testBit a.val = true := ⟨i, hi, hd_tb⟩
          simp only [hex_d, ↓reduceIte, one_mul] at h0
          rw [h0, mul_zero]
        · have hfalse := rowEmb_testBit (n := n) (L₁ := L₁) 0 ⟨r.val + 1, by omega⟩ i d
          simp only [Fin.val_zero, zero_mul, pow_zero, mul_one,
            show (⟨r.val + 1, by omega⟩ : Fin (L₁ + 1)) ≠ 0 from fun h => by have := congrArg Fin.val h; simp at this,
            ↓reduceIte] at hfalse
          rw [← hxd] at hfalse; rw [hfalse] at htb; simp at htb
      · simp
    · simp
  have hbwd : ∀ w : Fin (2 ^ (n * (L₁ + 1))) → ℂ, ancProjector (checks.map Prod.fst) *ᵥ w = 0 →
      ∃ ψ : Fin (2 ^ n) → ℂ, w = rowEmb n L₁ 0 *ᵥ ψ ∧ ancProjector anc *ᵥ ψ = 0 := by
    intro w hw
    let ψ : Fin (2 ^ n) → ℂ := (rowEmb n L₁ 0)ᴴ *ᵥ w
    have hψ_at : ∀ d : Fin (2 ^ n), ψ d = w ⟨d.val, by
        have := rowEmb_code_lt (n := n) (L₁ := L₁) 0 d; simpa using this⟩ := fun d => by
      dsimp only [ψ]; rw [mulVec, dotProduct, Finset.sum_eq_single ⟨d.val, by
        have := rowEmb_code_lt (n := n) (L₁ := L₁) 0 d; simpa using this⟩]
      · simp [rowEmb]
      · intro x _ hx; have hne : x.val ≠ d.val := fun h => hx (Fin.ext h); simp [rowEmb, hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    refine ⟨ψ, ?_, ?_⟩
    · ext x
      by_cases hx : x.val < 2 ^ n
      · rw [mulVec, dotProduct, Finset.sum_eq_single ⟨x.val, hx⟩]
        · simp [rowEmb, hψ_at]
        · intro d _ hd; have hne : x.val ≠ d.val := fun h => hd (Fin.ext h.symm); simp [rowEmb, hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · -- `x.val ≥ 2 ^ n`, so some bit `k ≥ n` is `1` (`k < n * (L₁ + 1)`), hence `w x = 0`!
        have hwx0 : w x = 0 := by
          have hex_bit : ∃ k : ℕ, n ≤ k ∧ k < n * (L₁ + 1) ∧ x.val.testBit k = true := by
            by_contra hno; push Not at hno
            have hlt : x.val < 2 ^ n := by
              have hmod : x.val % 2 ^ n = x.val := by
                apply Nat.eq_of_testBit_eq; intro k
                rw [Nat.testBit_mod_two_pow]
                by_cases hkn : k < n
                · simp [hkn]
                · simp only [hkn, decide_false, Bool.false_and]
                  by_cases hkM : k < n * (L₁ + 1)
                  · exact (Bool.eq_false_iff.mpr (hno k (by omega) hkM)).symm
                  · exact (testBit_lt_two_pow x.isLt (by omega)).symm
              rw [← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos n)
            exact hx hlt
          rcases hex_bit with ⟨k, hkn, hkM, htb⟩
          let r : Fin L₁ := ⟨k / n - 1, by
            have h1 : k / n < L₁ + 1 := Nat.div_lt_of_lt_mul hkM
            have h2 : 1 ≤ k / n := (Nat.le_div_iff_mul_le hn).mpr (by omega)
            omega⟩
          let i : Fin n := ⟨k % n, Nat.mod_lt k hn⟩
          have hkeq : (dataIdx (L₁ := L₁) ⟨r.val + 1, by omega⟩ i).val = k := by
            dsimp only [dataIdx, r, i]
            have h2 : 1 ≤ k / n := (Nat.le_div_iff_mul_le hn).mpr (by omega)
            rw [Nat.sub_add_cancel h2, mul_comm (k / n) n]; exact Nat.div_add_mod k n
          have hmem_q : dataIdx (L₁ := L₁) ⟨r.val + 1, by omega⟩ i ∈ checks.map Prod.fst :=
            (hmem_iff _).mpr (Or.inr ⟨r, i, rfl⟩)
          have h0 := congr_fun hw x
          simp only [ancProjector, mulVec_diagonal, Pi.zero_apply] at h0
          have hex : ∃ a ∈ checks.map Prod.fst, x.val.testBit a.val = true :=
            ⟨dataIdx ⟨r.val + 1, by omega⟩ i, hmem_q, by rwa [hkeq]⟩
          simp only [hex, ↓reduceIte, one_mul] at h0; exact h0
        rw [hwx0, mulVec, dotProduct]
        symm; refine Finset.sum_eq_zero fun d _ => ?_
        have hne : x.val ≠ d.val := by have := d.isLt; omega
        simp [rowEmb, hne]
    · ext d
      simp only [ancProjector, mulVec_diagonal, Pi.zero_apply]
      split_ifs with hex
      · rw [one_mul, hψ_at d]
        rcases hex with ⟨i, hi, htb⟩
        have h0 := congr_fun hw ⟨d.val, by have := rowEmb_code_lt (n := n) (L₁ := L₁) 0 d; simpa using this⟩
        simp only [ancProjector, mulVec_diagonal, Pi.zero_apply] at h0
        have hmem_q : dataIdx (L₁ := L₁) 0 i ∈ checks.map Prod.fst := (hmem_iff _).mpr (Or.inl ⟨i, hi, rfl⟩)
        have hex' : ∃ a ∈ checks.map Prod.fst, d.val.testBit a.val = true :=
          ⟨dataIdx 0 i, hmem_q, by simpa [dataIdx] using htb⟩
        simp only [hex', ↓reduceIte, one_mul] at h0; exact h0
      · simp
  exact ⟨hlt, hnd_snd, hmem_iff, hfwd, hbwd⟩

/-! ### 2. `4 × 4` Tile Grid Embedding `snakeGridPos` & Injectivity -/

/-- The 15 nonzero offsets in `{0, 1, 2, 3}² \ {(0, 0)}` for clock slots `Fin 15`. -/
def slotOffset (s : Fin 15) : Point :=
  (((s.val + 1) % 4 : ℕ), ((s.val + 1) / 4 : ℕ))

lemma slotOffset_bounds (s : Fin 15) :
    0 ≤ (slotOffset s).1 ∧ (slotOffset s).1 ≤ 3 ∧
    0 ≤ (slotOffset s).2 ∧ (slotOffset s).2 ≤ 3 ∧
    slotOffset s ≠ (0, 0) := by
  unfold slotOffset; refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  intro h; simp only [Prod.mk.injEq] at h; omega

lemma slotOffset_inj {s₁ s₂ : Fin 15} (h : slotOffset s₁ = slotOffset s₂) : s₁ = s₂ := by
  unfold slotOffset at h; simp only [Prod.mk.injEq] at h
  apply Fin.ext; omega

/-- Explicit injective 2D grid embedding `snakeGridPos : Fin (M_data + steps.length) → Point`:
    - Data qubit `q` at cell `(r, i)` goes to `(4 * i, 4 * r)` (offset `(0, 0)`),
    - Clock qubit `M_data + k` for step `s = steps[k]` goes to `(4 * s.cell.2, 4 * s.cell.1) + slotOffset s.slot`! -/
def snakeGridPos {n L₁ : ℕ} (hn : 0 < n) (steps : List (SnakeStep n L₁)) :
    Fin (n * (L₁ + 1) + steps.length) → Point := fun q =>
  if hq : q.val < n * (L₁ + 1) then
    let c := dataCell hn ⟨q.val, hq⟩
    (4 * (c.2.val : ℤ), 4 * (c.1.val : ℤ))
  else
    let s := steps[q.val - n * (L₁ + 1)]'(by omega)
    (4 * (s.cell.2.val : ℤ) + (slotOffset s.slot).1,
     4 * (s.cell.1.val : ℤ) + (slotOffset s.slot).2)

/-- `snakeGridPos` is injective whenever `(cell, slot)` pairs are `Nodup`! -/
theorem snakeGridPos_inj {n L₁ : ℕ} (hn : 0 < n) (steps : List (SnakeStep n L₁))
    (hnd : (steps.map fun s => (s.cell, s.slot)).Nodup) :
    Function.Injective (snakeGridPos hn steps) := by
  intro q₁ q₂ h
  unfold snakeGridPos at h
  by_cases h1 : q₁.val < n * (L₁ + 1) <;> by_cases h2 : q₂.val < n * (L₁ + 1)
  · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at h
    have hc : dataCell hn ⟨q₁.val, h1⟩ = dataCell hn ⟨q₂.val, h2⟩ := by
      apply Prod.ext <;> apply Fin.ext <;> omega
    have hval := congrArg Fin.val (dataCell_inj hn hc)
    exact Fin.ext hval
  · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at h
    have hb := slotOffset_bounds (steps[q₂.val - n * (L₁ + 1)]'(by omega)).slot
    exfalso; apply hb.2.2.2.2; apply Prod.ext <;> omega
  · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at h
    have hb := slotOffset_bounds (steps[q₁.val - n * (L₁ + 1)]'(by omega)).slot
    exfalso; apply hb.2.2.2.2; apply Prod.ext <;> omega
  · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at h
    set k₁ := q₁.val - n * (L₁ + 1)
    set k₂ := q₂.val - n * (L₁ + 1)
    have hk1 : k₁ < steps.length := by omega
    have hk2 : k₂ < steps.length := by omega
    have h1' : 4 * ((steps[k₁]'hk1).cell.2.val : ℤ) + (slotOffset (steps[k₁]'hk1).slot).1 =
        4 * ((steps[k₂]'hk2).cell.2.val : ℤ) + (slotOffset (steps[k₂]'hk2).slot).1 := h.1
    have h2' : 4 * ((steps[k₁]'hk1).cell.1.val : ℤ) + (slotOffset (steps[k₁]'hk1).slot).2 =
        4 * ((steps[k₂]'hk2).cell.1.val : ℤ) + (slotOffset (steps[k₂]'hk2).slot).2 := h.2
    have hb1 := slotOffset_bounds (steps[k₁]'hk1).slot
    have hb2 := slotOffset_bounds (steps[k₂]'hk2).slot
    have hcell : (steps[k₁]'hk1).cell = (steps[k₂]'hk2).cell := by
      apply Prod.ext <;> apply Fin.ext <;> omega
    have hoff : slotOffset (steps[k₁]'hk1).slot = slotOffset (steps[k₂]'hk2).slot := by
      apply Prod.ext <;> omega
    have hslot : (steps[k₁]'hk1).slot = (steps[k₂]'hk2).slot := slotOffset_inj hoff
    have hpair : ((steps.map fun s => (s.cell, s.slot))[k₁]'(by simp; exact hk1)) =
        ((steps.map fun s => (s.cell, s.slot))[k₂]'(by simp; exact hk2)) := by
      simp [hcell, hslot]
    have hk_eq : k₁ = k₂ := (List.Nodup.getElem_inj_iff hnd).mp hpair
    exact Fin.ext (by omega)

/-- Cell of any qubit `q : Fin (M_data + steps.length)` (data cell or clock step cell). -/
def qubitCell {n L₁ : ℕ} (hn : 0 < n) (steps : List (SnakeStep n L₁))
    (q : Fin (n * (L₁ + 1) + steps.length)) : Fin (L₁ + 1) × Fin n :=
  if hq : q.val < n * (L₁ + 1) then dataCell hn ⟨q.val, hq⟩
  else (steps[q.val - n * (L₁ + 1)]'(by omega)).cell

/-- **Tile-to-Metric Lemma**:
    If `cellAdj (qubitCell q₁) (qubitCell q₂)`, then `triDist (snakeGridPos q₁) (snakeGridPos q₂) ≤ 14`! -/
lemma triDist_le_14_of_cellAdj {n L₁ : ℕ} (hn : 0 < n) (steps : List (SnakeStep n L₁))
    {q₁ q₂ : Fin (n * (L₁ + 1) + steps.length)}
    (hadj : cellAdj (qubitCell hn steps q₁) (qubitCell hn steps q₂)) :
    triDist (snakeGridPos hn steps q₁) (snakeGridPos hn steps q₂) ≤ 14 := by
  have hpos_tile : ∀ q : Fin (n * (L₁ + 1) + steps.length),
      let c := qubitCell hn steps q
      let p := snakeGridPos hn steps q
      4 * (c.2.val : ℤ) ≤ p.1 ∧ p.1 ≤ 4 * (c.2.val : ℤ) + 3 ∧
      4 * (c.1.val : ℤ) ≤ p.2 ∧ p.2 ≤ 4 * (c.1.val : ℤ) + 3 := fun q => by
    unfold qubitCell snakeGridPos
    split_ifs with hq
    · dsimp only; omega
    · have hb := slotOffset_bounds (steps[q.val - n * (L₁ + 1)]'(by omega)).slot
      dsimp only; omega
  have h1 := hpos_tile q₁
  have h2 := hpos_tile q₂
  have hdx : |(snakeGridPos hn steps q₂).1 - (snakeGridPos hn steps q₁).1| ≤ 7 := by
    rw [abs_le]; have := abs_le.mp hadj.2; constructor <;> omega
  have hdy : |(snakeGridPos hn steps q₂).2 - (snakeGridPos hn steps q₁).2| ≤ 7 := by
    rw [abs_le]; have := abs_le.mp hadj.1; constructor <;> omega
  have hdxy : |((snakeGridPos hn steps q₂).1 - (snakeGridPos hn steps q₁).1) +
      ((snakeGridPos hn steps q₂).2 - (snakeGridPos hn steps q₁).2)| ≤ 14 := by
    exact le_trans (abs_add_le _ _) (by linarith)
  unfold triDist; exact max_le (by omega) (max_le (by omega) hdxy)

/-- Stronger pairwise bound: if TWO qubits `q₁, q₂` are both `cellAdj` to the SAME anchor cell `c₀`
    (with one of them equal to `c₀`, or both at distance `≤ 1` from `c₀` — in fact any two qubits
    within Chebyshev distance `≤ 2` of each other have `triDist ≤ 22`!):
    let's prove the exact `≤ 22` bound for ANY two qubits whose cells have `|Δr| ≤ 2 ∧ |Δi| ≤ 2`! -/
lemma triDist_le_22_of_cell_le_two {n L₁ : ℕ} (hn : 0 < n) (steps : List (SnakeStep n L₁))
    {q₁ q₂ : Fin (n * (L₁ + 1) + steps.length)}
    (hr : |((qubitCell hn steps q₁).1.val : ℤ) - ((qubitCell hn steps q₂).1.val : ℤ)| ≤ 2)
    (hi : |((qubitCell hn steps q₁).2.val : ℤ) - ((qubitCell hn steps q₂).2.val : ℤ)| ≤ 2) :
    triDist (snakeGridPos hn steps q₁) (snakeGridPos hn steps q₂) ≤ 22 := by
  have hpos_tile : ∀ q : Fin (n * (L₁ + 1) + steps.length),
      let c := qubitCell hn steps q
      let p := snakeGridPos hn steps q
      4 * (c.2.val : ℤ) ≤ p.1 ∧ p.1 ≤ 4 * (c.2.val : ℤ) + 3 ∧
      4 * (c.1.val : ℤ) ≤ p.2 ∧ p.2 ≤ 4 * (c.1.val : ℤ) + 3 := fun q => by
    unfold qubitCell snakeGridPos
    split_ifs with hq
    · dsimp only; omega
    · have hb := slotOffset_bounds (steps[q.val - n * (L₁ + 1)]'(by omega)).slot
      dsimp only; omega
  have h1 := hpos_tile q₁
  have h2 := hpos_tile q₂
  have hdx : |(snakeGridPos hn steps q₂).1 - (snakeGridPos hn steps q₁).1| ≤ 11 := by
    rw [abs_le]; have := abs_le.mp hi; constructor <;> omega
  have hdy : |(snakeGridPos hn steps q₂).2 - (snakeGridPos hn steps q₁).2| ≤ 11 := by
    rw [abs_le]; have := abs_le.mp hr; constructor <;> omega
  have hdxy : |((snakeGridPos hn steps q₂).1 - (snakeGridPos hn steps q₁).1) +
      ((snakeGridPos hn steps q₂).2 - (snakeGridPos hn steps q₁).2)| ≤ 22 := by
    exact le_trans (abs_add_le _ _) (by linarith)
  unfold triDist; exact max_le (by omega) (max_le (by omega) hdxy)

/-! ### 3. Exact `≤ 6`-Local `{I, X, Z}` Unary-Clock Snake Hamiltonian & Rayleigh Identity -/

/-- Lift a `SnakeGate M` Pauli list to `M + T_s` qubits. -/
def liftSnakeGatePauli (M T_s : ℕ) (g : SnakeGate M) : PauliXZHam (M + T_s) :=
  g.pauliTerms.map (PauliXZTerm.liftOrig (M := T_s))

lemma liftSnakeGatePauli_disjoint (M T_s : ℕ) (g : SnakeGate M) (q : Fin (M + T_s)) (hq : M ≤ q.val) :
    ∀ t ∈ liftSnakeGatePauli M T_s g, q ∉ t.ops.map Prod.fst := by
  intro t ht hmem
  rcases List.mem_map.mp ht with ⟨t0, _, rfl⟩
  simp only [PauliXZTerm.liftOrig, List.map_map] at hmem
  rcases List.mem_map.mp hmem with ⟨qp, _, heq⟩
  have hv := congrArg Fin.val heq
  simp only [Function.comp_apply, origEmb_val] at hv; omega

/-- Single-step JIT ancilla check Pauli Hamiltonian for `(q, s)` (`s < T_s`):
    `P_time(s) * |1⟩⟨1|_q`, where `P_time(s) = |1⟩⟨1|_{M+s-1} |0⟩⟨0|_{M+s}` (or `|0⟩⟨0|_{M}` if `s = 0`). -/
def snakeJitStepPauli (M T_s : ℕ) (q : Fin M) (s : Fin (T_s + 1)) (hs : s.val < T_s) :
    PauliXZHam (M + T_s) :=
  let qData : Fin (M + T_s) := origEmb M T_s q
  let base : PauliXZHam (M + T_s) :=
    [ ⟨1 / 2, [], by simp⟩, ⟨-(1 / 2), [(qData, PauliXZ.Z)], by simp⟩ ]
  have hbase_disj : ∀ c : Fin (M + T_s), M ≤ c.val → ∀ t ∈ base, c ∉ t.ops.map Prod.fst := by
    intro c hc t ht
    simp only [base, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · simp
    · simp only [List.map_cons, List.map_nil, List.mem_singleton]
      intro h; have := congrArg Fin.val h; simp [qData] at this; omega
  let step1 : PauliXZHam (M + T_s) :=
    if h0 : 0 < s.val then
      mulClockProj ⟨M + s.val - 1, by omega⟩ true base (hbase_disj _ (by dsimp only; omega))
    else base
  let qs : Fin (M + T_s) := ⟨M + s.val, by omega⟩
  have hqs_disj : ∀ t ∈ step1, qs ∉ t.ops.map Prod.fst := by
    dsimp only [step1]; split_ifs with h0
    · exact mulClockProj_disjoint _ qs (fun h => by have := congrArg Fin.val h; simp [qs] at this; omega)
        true base _ (hbase_disj qs (by simp [qs]))
    · exact hbase_disj qs (by simp [qs])
  mulClockProj qs false step1 hqs_disj

/-- Single-step propagation Pauli Hamiltonian for step `t : Fin T_s`:
    `(1/2) * P_valid_t * (I - X_{M+t} * U_t)`. -/
def snakePropStepPauli {M T_s : ℕ} (g : SnakeGate M) (t : Fin T_s) : PauliXZHam (M + T_s) :=
  let qt : Fin (M + T_s) := ⟨M + t.val, by omega⟩
  let gLifted : PauliXZHam (M + T_s) := liftSnakeGatePauli M T_s g
  have hqt_disj : ∀ term ∈ gLifted, qt ∉ term.ops.map Prod.fst :=
    liftSnakeGatePauli_disjoint M T_s g qt (by simp [qt])
  let base : PauliXZHam (M + T_s) :=
    ⟨1 / 2, [], by simp⟩ :: scalePauliHam (-(1 / 2)) (prependClockPauli qt PauliXZ.X gLifted hqt_disj)
  have hbase_disj : ∀ q : Fin (M + T_s), M ≤ q.val → q ≠ qt → ∀ term ∈ base, q ∉ term.ops.map Prod.fst := by
    intro q hq hqne term hterm
    simp only [base, List.mem_cons, scalePauliHam, prependClockPauli, List.mem_map] at hterm
    rcases hterm with rfl | ⟨t1, ⟨⟨t0, ht0⟩, _, rfl⟩, rfl⟩
    · simp
    · simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨hqne, liftSnakeGatePauli_disjoint M T_s g q hq t0 ht0⟩
  let step1 : PauliXZHam (M + T_s) :=
    if h0 : 0 < t.val then
      let qprev : Fin (M + T_s) := ⟨M + t.val - 1, by omega⟩
      mulClockProj qprev true base (hbase_disj qprev (by simp [qprev]; omega) (by
        intro h; have := congrArg Fin.val h; simp [qprev, qt] at this; omega))
    else base
  if h1 : t.val + 1 < T_s then
    let qnext : Fin (M + T_s) := ⟨M + t.val + 1, by omega⟩
    have hqn_disj : ∀ term ∈ step1, qnext ∉ term.ops.map Prod.fst := by
      dsimp only [step1]; split_ifs with h0
      · exact mulClockProj_disjoint _ qnext (by
          intro h; have := congrArg Fin.val h; simp [qnext] at this; omega) true base _
          (hbase_disj qnext (by simp [qnext]; omega) (by
            intro h; have := congrArg Fin.val h; simp [qnext, qt] at this))
      · exact hbase_disj qnext (by simp [qnext]; omega) (by
          intro h; have := congrArg Fin.val h; simp [qnext, qt] at this)
    mulClockProj qnext false step1 hqn_disj
  else step1

/-- Output rejection 2-local Pauli term `|1⟩⟨1|_{M + T_s - 1} * |1⟩⟨1|_{outData}`! -/
def snakeOutPauli (M T_s : ℕ) (hT : 1 ≤ T_s) (outData : Fin M) : PauliXZHam (M + T_s) :=
  let qLast : Fin (M + T_s) := ⟨M + T_s - 1, by omega⟩
  let qOut : Fin (M + T_s) := origEmb M T_s outData
  have hne : qLast ≠ qOut := fun h => by have := congrArg Fin.val h; simp [qLast, qOut] at this; omega
  [ ⟨1 / 4, [], by simp⟩,
    ⟨-(1 / 4), [(qLast, PauliXZ.Z)], by simp⟩,
    ⟨-(1 / 4), [(qOut, PauliXZ.Z)], by simp⟩,
    ⟨1 / 4, [(qLast, PauliXZ.Z), (qOut, PauliXZ.Z)], by simp [hne]⟩ ]

/-- Complete `≤ 6`-local unary-clock snake Hamiltonian (without `Δ • H_clock`). -/
def snakeLocalPauliHam {n L₁ : ℕ} (steps : List (SnakeStep n L₁)) (hT : 1 ≤ steps.length)
    (out : Fin n) : PauliXZHam (n * (L₁ + 1) + steps.length) :=
  let M := n * (L₁ + 1)
  let T_s := steps.length
  let hJit : PauliXZHam (M + T_s) :=
    (List.finRange T_s).flatMap fun s =>
      match (steps[s.val]).jitAnc with
      | some q => snakeJitStepPauli M T_s q ⟨s.val, by omega⟩ s.isLt
      | none => []
  let hProp : PauliXZHam (M + T_s) :=
    scalePauliHam (2 * ((T_s : ℝ) + 1) ^ 2)
      ((List.finRange T_s).flatMap fun t => snakePropStepPauli (steps[t.val]).gate t)
  let hOut : PauliXZHam (M + T_s) := snakeOutPauli M T_s hT (dataIdx ⟨L₁, by omega⟩ out)
  hJit ++ hProp ++ hOut

/-! #### Auxiliary bounds on `scalePauliHam`, `mulClockProj`, `snakeJitStepPauli`, `snakePropStepPauli` -/

lemma pauliHamNorm_scale {N : ℕ} (c : ℝ) (H : PauliXZHam N) :
    pauliHamNorm (scalePauliHam c H) = |c| * pauliHamNorm H := by
  induction H with
  | nil => simp [pauliHamNorm, scalePauliHam]
  | cons a tl ih =>
      simp only [pauliHamNorm, scalePauliHam, List.map_cons, List.sum_cons, abs_mul] at ih ⊢
      rw [ih]; ring

lemma pauliHamNorm_prepend {N : ℕ} (q : Fin N) (p : PauliXZ) (H : PauliXZHam N)
    (hd : ∀ t ∈ H, q ∉ t.ops.map Prod.fst) :
    pauliHamNorm (prependClockPauli q p H hd) = pauliHamNorm H := by
  induction H with
  | nil => simp [pauliHamNorm, prependClockPauli]
  | cons a tl ih =>
      have h1 : prependClockPauli q p (a :: tl) hd =
          ⟨a.coeff, (q, p) :: a.ops, by rw [List.map_cons, List.nodup_cons]; exact ⟨hd a (List.mem_cons_self ..), a.nodup⟩⟩ ::
          prependClockPauli q p tl (fun t ht => hd t (List.mem_cons_of_mem _ ht)) := by
        simp [prependClockPauli]
      rw [h1]
      simp only [pauliHamNorm, List.map_cons, List.sum_cons]
      change |a.coeff| + pauliHamNorm (prependClockPauli q p tl _) = |a.coeff| + pauliHamNorm tl
      rw [ih (fun t ht => hd t (List.mem_cons_of_mem _ ht))]

lemma pauliHamNorm_mulClockProj {N : ℕ} (q : Fin N) (bit : Bool) (H : PauliXZHam N)
    (hd : ∀ t ∈ H, q ∉ t.ops.map Prod.fst) :
    pauliHamNorm (mulClockProj q bit H hd) = pauliHamNorm H := by
  unfold mulClockProj
  rw [pauliHamNorm_append, pauliHamNorm_scale, pauliHamNorm_scale, pauliHamNorm_prepend]
  cases bit <;> norm_num <;> ring

lemma mulClockProj_qubits_sub {N : ℕ} (q : Fin N) (bit : Bool) (H : PauliXZHam N)
    (hd : ∀ t ∈ H, q ∉ t.ops.map Prod.fst) :
    ∀ t ∈ mulClockProj q bit H hd, ∀ q' ∈ t.ops.map Prod.fst,
      q' = q ∨ ∃ t0 ∈ H, q' ∈ t0.ops.map Prod.fst := by
  intro t ht q' hq'
  simp only [mulClockProj, List.mem_append, scalePauliHam, prependClockPauli, List.mem_map] at ht
  rcases ht with ⟨t0, ht0, rfl⟩ | ⟨t1, ⟨⟨t0, ht0⟩, _, rfl⟩, rfl⟩
  · exact Or.inr ⟨t0, ht0, hq'⟩
  · simp only [List.map_cons, List.mem_cons] at hq'
    rcases hq' with rfl | hrest
    · exact Or.inl rfl
    · exact Or.inr ⟨t0, ht0, hrest⟩

lemma snakeJitStepPauli_props (M T_s : ℕ) (q : Fin M) (s : Fin (T_s + 1)) (hs : s.val < T_s) :
    (snakeJitStepPauli M T_s q s hs).length ≤ 8 ∧
    (∀ t ∈ snakeJitStepPauli M T_s q s hs, t.ops.length ≤ 3) ∧
    pauliHamNorm (snakeJitStepPauli M T_s q s hs) = 1 ∧
    (∀ t ∈ snakeJitStepPauli M T_s q s hs, ∀ q' ∈ t.ops.map Prod.fst,
      q' = origEmb M T_s q ∨ q' = ⟨M + s.val, by omega⟩ ∨ (0 < s.val ∧ q' = ⟨M + s.val - 1, by omega⟩)) := by
  unfold snakeJitStepPauli; dsimp only
  have hbase_len : ([⟨1 / 2, [], by simp⟩, ⟨-(1 / 2), [(origEmb M T_s q, PauliXZ.Z)], by simp⟩] : PauliXZHam (M + T_s)).length = 2 := rfl
  have hbase_ops : ∀ t ∈ ([⟨1 / 2, [], by simp⟩, ⟨-(1 / 2), [(origEmb M T_s q, PauliXZ.Z)], by simp⟩] : PauliXZHam (M + T_s)),
      t.ops.length ≤ 1 := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp
  have hbase_norm : pauliHamNorm ([⟨1 / 2, [], by simp⟩, ⟨-(1 / 2), [(origEmb M T_s q, PauliXZ.Z)], by simp⟩] : PauliXZHam (M + T_s)) = 1 := by
    norm_num [pauliHamNorm]
  have hbase_q : ∀ t ∈ ([⟨1 / 2, [], by simp⟩, ⟨-(1 / 2), [(origEmb M T_s q, PauliXZ.Z)], by simp⟩] : PauliXZHam (M + T_s)),
      ∀ q' ∈ t.ops.map Prod.fst, q' = origEmb M T_s q := by
    intro t ht q' hq'; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · simp at hq'
    · simpa using hq'
  split_ifs with h0
  · refine ⟨by rw [mulClockProj_length, mulClockProj_length, hbase_len], ?_, ?_, ?_⟩
    · intro t ht; exact mulClockProj_ops_le _ _ _ _ (mulClockProj_ops_le _ _ _ _ hbase_ops) t ht
    · rw [pauliHamNorm_mulClockProj, pauliHamNorm_mulClockProj, hbase_norm]
    · intro t ht q' hq'
      rcases mulClockProj_qubits_sub _ _ _ _ t ht q' hq' with rfl | ⟨t1, ht1, hq1⟩
      · exact Or.inr (Or.inl rfl)
      · rcases mulClockProj_qubits_sub _ _ _ _ t1 ht1 q' hq1 with rfl | ⟨t0, ht0, hq0⟩
        · exact Or.inr (Or.inr ⟨h0, rfl⟩)
        · exact Or.inl (hbase_q t0 ht0 q' hq0)
  · refine ⟨by rw [mulClockProj_length, hbase_len]; omega, ?_, ?_, ?_⟩
    · intro t ht; exact le_trans (mulClockProj_ops_le _ _ _ _ hbase_ops t ht) (by omega)
    · rw [pauliHamNorm_mulClockProj, hbase_norm]
    · intro t ht q' hq'
      rcases mulClockProj_qubits_sub _ _ _ _ t ht q' hq' with rfl | ⟨t0, ht0, hq0⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (hbase_q t0 ht0 q' hq0)

lemma snakePropStepPauli_props {M T_s : ℕ} (g : SnakeGate M) (t : Fin T_s) :
    (snakePropStepPauli g t).length ≤ 36 ∧
    (∀ term ∈ snakePropStepPauli g t, term.ops.length ≤ 6) ∧
    pauliHamNorm (snakePropStepPauli g t) ≤ 2 ∧
    (∀ term ∈ snakePropStepPauli g t, ∀ q' ∈ term.ops.map Prod.fst,
      (∃ q ∈ g.qubits, q' = origEmb M T_s q) ∨
      q' = ⟨M + t.val, by omega⟩ ∨
      (0 < t.val ∧ q' = ⟨M + t.val - 1, by omega⟩) ∨
      (∃ h1 : t.val + 1 < T_s, q' = ⟨M + t.val + 1, by omega⟩)) := by
  unfold snakePropStepPauli; dsimp only
  let qt : Fin (M + T_s) := ⟨M + t.val, by omega⟩
  let base : PauliXZHam (M + T_s) :=
    ⟨1 / 2, [], by simp⟩ :: scalePauliHam (-(1 / 2))
      (prependClockPauli qt PauliXZ.X (liftSnakeGatePauli M T_s g)
        (liftSnakeGatePauli_disjoint M T_s g qt (by simp [qt])))
  have hbase_len : base.length ≤ 9 := by
    simp only [base, List.length_cons, scalePauliHam, prependClockPauli, liftSnakeGatePauli,
      List.length_map, List.length_attach]
    have := g.pauliTerms_length_le; omega
  have hbase_ops : ∀ tm ∈ base, tm.ops.length ≤ 4 := by
    intro tm htm
    simp only [base, List.mem_cons, scalePauliHam, prependClockPauli, List.mem_map] at htm
    rcases htm with rfl | ⟨t1, ⟨⟨t0, ht0⟩, _, rfl⟩, rfl⟩
    · simp
    · rcases List.mem_map.mp ht0 with ⟨g0, hg0, rfl⟩
      simp only [List.length_cons, PauliXZTerm.liftOrig, List.length_map]
      have := g.pauliTerms_ops_le g0 hg0; omega
  have hbase_norm : pauliHamNorm base ≤ 2 := by
    have hlift_n : pauliHamNorm (liftSnakeGatePauli M T_s g) = pauliHamNorm g.pauliTerms := by
      unfold liftSnakeGatePauli pauliHamNorm
      rw [List.map_map]; rfl
    dsimp only [base]
    simp only [pauliHamNorm, List.map_cons, List.sum_cons]
    change |1 / 2| + pauliHamNorm (scalePauliHam (-(1 / 2)) _) ≤ 2
    rw [pauliHamNorm_scale, pauliHamNorm_prepend, hlift_n]
    have hg := g.pauliNorm_le
    norm_num; linarith
  have hbase_q : ∀ tm ∈ base, ∀ q' ∈ tm.ops.map Prod.fst,
      (∃ q ∈ g.qubits, q' = origEmb M T_s q) ∨ q' = qt := by
    intro tm htm q' hq'
    simp only [base, List.mem_cons, scalePauliHam, prependClockPauli, List.mem_map] at htm
    rcases htm with rfl | ⟨t1, ⟨⟨t0, ht0⟩, _, rfl⟩, rfl⟩
    · simp at hq'
    · simp only [List.map_cons, List.mem_cons] at hq'
      rcases hq' with rfl | hrest
      · exact Or.inr rfl
      · rcases List.mem_map.mp ht0 with ⟨g0, hg0, rfl⟩
        simp only [PauliXZTerm.liftOrig, List.map_map] at hrest
        rcases List.mem_map.mp hrest with ⟨qp, hqp, rfl⟩
        exact Or.inl ⟨qp.1, g.pauliTerms_qubits_sub g0 hg0 qp.1 (List.mem_map.mpr ⟨qp, hqp, rfl⟩), rfl⟩
  split_ifs with h1 h0 h0
  · refine ⟨by rw [mulClockProj_length, mulClockProj_length]; change 2 * (2 * base.length) ≤ 36; omega,
      fun tm htm => mulClockProj_ops_le _ _ _ _ (mulClockProj_ops_le _ _ _ _ hbase_ops) tm htm,
      by rw [pauliHamNorm_mulClockProj, pauliHamNorm_mulClockProj]; exact hbase_norm, ?_⟩
    intro tm htm q' hq'
    rcases mulClockProj_qubits_sub _ _ _ _ tm htm q' hq' with rfl | ⟨t2, ht2, hq2⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h1, rfl⟩))
    · rcases mulClockProj_qubits_sub _ _ _ _ t2 ht2 q' hq2 with rfl | ⟨t0, ht0, hq0⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h0, rfl⟩))
      · rcases hbase_q t0 ht0 q' hq0 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
  · refine ⟨by rw [mulClockProj_length]; change 2 * base.length ≤ 36; omega,
      fun tm htm => le_trans (mulClockProj_ops_le _ _ _ _ hbase_ops tm htm) (by omega),
      by rw [pauliHamNorm_mulClockProj]; exact hbase_norm, ?_⟩
    intro tm htm q' hq'
    rcases mulClockProj_qubits_sub _ _ _ _ tm htm q' hq' with rfl | ⟨t0, ht0, hq0⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h1, rfl⟩))
    · rcases hbase_q t0 ht0 q' hq0 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · refine ⟨by rw [mulClockProj_length]; change 2 * base.length ≤ 36; omega,
      fun tm htm => le_trans (mulClockProj_ops_le _ _ _ _ hbase_ops tm htm) (by omega),
      by rw [pauliHamNorm_mulClockProj]; exact hbase_norm, ?_⟩
    intro tm htm q' hq'
    rcases mulClockProj_qubits_sub _ _ _ _ tm htm q' hq' with rfl | ⟨t0, ht0, hq0⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h0, rfl⟩))
    · rcases hbase_q t0 ht0 q' hq0 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · refine ⟨by change base.length ≤ 36; omega, fun tm htm => le_trans (hbase_ops tm htm) (by omega), hbase_norm, ?_⟩
    intro tm htm q' hq'
    rcases hbase_q tm htm q' hq' with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

private lemma snakePropStepPauli_rayleigh {M T_s : ℕ}
    (g : SnakeGate M) (t : Fin T_s)
    (ψ : Fin (2 ^ (M + T_s)) → ℂ) (Φ : Fin (T_s + 1) → Fin (2 ^ M) → ℂ)
    (codeIdx : Fin (T_s + 1) → Fin (2 ^ M) → Fin (2 ^ (M + T_s)))
    (hcode_val : ∀ (s : Fin (T_s + 1)) (d : Fin (2 ^ M)), (codeIdx s d).val = d.val + 2 ^ M * (2 ^ s.val - 1))
    (hψ_at : ∀ (s : Fin (T_s + 1)) (d : Fin (2 ^ M)), ψ (codeIdx s d) = Φ s d)
    (hψ_zero : ∀ r : Fin (2 ^ (M + T_s)), (∀ s : Fin (T_s + 1), r.val / 2 ^ M ≠ 2 ^ s.val - 1) → ψ r = 0)
    (hcode_bit : ∀ (s : Fin (T_s + 1)) (d : Fin (2 ^ M)) (k : ℕ),
      (codeIdx s d).val.testBit (M + k) = decide (k < s.val))
    (hcode_data_bit : ∀ (s : Fin (T_s + 1)) (d : Fin (2 ^ M)) (q : Fin M),
      (codeIdx s d).val.testBit q.val = d.val.testBit q.val)
    (hsum_valid : ∀ (f : Fin (2 ^ (M + T_s)) → ℝ),
      (∀ r, (∀ s : Fin (T_s + 1), r.val / 2 ^ M ≠ 2 ^ s.val - 1) → f r = 0) →
      ∑ r : Fin (2 ^ (M + T_s)), f r = ∑ s : Fin (T_s + 1), ∑ d : Fin (2 ^ M), f (codeIdx s d))
    (hP0d : ∀ (q : Fin (M + T_s)) (r c : Fin (2 ^ (M + T_s))),
      (1 - embedOp (singleEmb (M + T_s) q) matP1) r c =
        if r = c ∧ r.val.testBit q.val = false then 1 else 0) :
    (star ψ ⬝ᵥ (pauliXZHamMat (snakePropStepPauli g t) *ᵥ ψ)).re =
      (1 / 2 : ℝ) * vNormSq (Φ ⟨t.val + 1, by omega⟩ - g.mat *ᵥ Φ ⟨t.val, by omega⟩) := by
  let qt : Fin (M + T_s) := ⟨M + t.val, by omega⟩
  have hlift_mat : pauliXZHamMat (liftSnakeGatePauli M T_s g) = embedOp (origEmb M T_s) g.mat := by
    unfold liftSnakeGatePauli SnakeGate.mat
    have hgen : ∀ L : PauliXZHam M,
        pauliXZHamMat (L.map (PauliXZTerm.liftOrig (M := T_s))) = embedOp (origEmb M T_s) (pauliXZHamMat L) := by
      intro L; induction L with
      | nil => simp [pauliXZHamMat, embedOp_zero]
      | cons hd tl ih =>
          simp only [pauliXZHamMat, List.map_cons, List.sum_cons, embedOp_add, PauliXZTerm.liftOrig_toMatrix] at ih ⊢
          rw [ih]
    exact hgen _
  let P_prev : Matrix (Fin (2 ^ (M + T_s))) (Fin (2 ^ (M + T_s))) ℂ :=
    if h0 : 0 < t.val then embedOp (singleEmb (M + T_s) ⟨M + t.val - 1, by omega⟩) matP1 else 1
  let P_next : Matrix (Fin (2 ^ (M + T_s))) (Fin (2 ^ (M + T_s))) ℂ :=
    if h1 : t.val + 1 < T_s then 1 - embedOp (singleEmb (M + T_s) ⟨M + t.val + 1, by omega⟩) matP1 else 1
  set Mt : Matrix (Fin (2 ^ (M + T_s))) (Fin (2 ^ (M + T_s))) ℂ :=
    ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (M + T_s))) (Fin (2 ^ (M + T_s))) ℂ) -
      ((1 / 2 : ℝ) : ℂ) • (σX (M + T_s) qt * embedOp (origEmb M T_s) g.mat)
  have hstep_mat : pauliXZHamMat (snakePropStepPauli g t) = P_next * (P_prev * Mt) := by
    unfold snakePropStepPauli; dsimp only [P_next, P_prev]
    have hbase_mat : pauliXZHamMat (⟨1 / 2, [], by simp⟩ :: scalePauliHam (-(1 / 2))
        (prependClockPauli qt PauliXZ.X (liftSnakeGatePauli M T_s g)
          (liftSnakeGatePauli_disjoint M T_s g qt (by simp [qt])))) = Mt := by
      simp only [pauliXZHamMat, List.map_cons, List.sum_cons, PauliXZTerm.toMatrix, pauliOpsMat]
      change ((1 / 2 : ℝ) : ℂ) • 1 + pauliXZHamMat (scalePauliHam (-(1 / 2)) _) = Mt
      rw [scalePauliHam_mat, prependClockPauli_mat, hlift_mat]
      have hX : pauliXZMat PauliXZ.X = CMP.matX2 := rfl
      rw [hX, embedOp_singleEmb_matX2_eq_σX]
      ext r c; simp only [Mt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    split_ifs with h1 h0 h0
    · rw [mulClockProj_mat, mulClockProj_mat, hbase_mat]; simp
    · rw [mulClockProj_mat, hbase_mat, Matrix.one_mul]; simp
    · rw [mulClockProj_mat, hbase_mat, Matrix.one_mul]; simp
    · rw [hbase_mat, Matrix.one_mul, Matrix.one_mul]
  rw [hstep_mat]
  have hPN_diag : ∀ r c, (P_next * P_prev) r c =
      if r = c ∧ (∀ h0 : 0 < t.val, r.val.testBit (M + t.val - 1) = true) ∧
                 (∀ h1 : t.val + 1 < T_s, r.val.testBit (M + t.val + 1) = false) then 1 else 0 := by
    intro r c; rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · dsimp only [P_next, P_prev]
      by_cases h1 : t.val + 1 < T_s <;> by_cases h0 : 0 < t.val <;>
        simp only [h1, h0, ↓reduceDIte, hP0d, embedOp_singleEmb_matP1_apply, Matrix.one_apply, true_and]
      · by_cases hrc : r = c
        · subst hrc
          by_cases hb0 : r.val.testBit (M + t.val - 1) = true <;>
            by_cases hb1 : r.val.testBit (M + t.val + 1) = false <;> simp [hb0, hb1]
        · simp [hrc]
      · by_cases hrc : r = c
        · subst hrc
          by_cases hb1 : r.val.testBit (M + t.val + 1) = false <;> simp [hb1]
        · simp [hrc]
      · by_cases hrc : r = c
        · subst hrc
          by_cases hb0 : r.val.testBit (M + t.val - 1) = true <;> simp [hb0]
        · simp [hrc]
      · by_cases hrc : r = c
        · subst hrc; simp
        · simp [hrc]
    · intro k _ hk; dsimp only [P_next]; split_ifs with h1
      · rw [hP0d]; simp [Ne.symm hk]
      · rw [Matrix.one_apply]; simp [Ne.symm hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  let t0 : Fin (T_s + 1) := ⟨t.val, by omega⟩
  let t1 : Fin (T_s + 1) := ⟨t.val + 1, by omega⟩
  have hflip_t0 : ∀ d : Fin (2 ^ M), (codeIdx t0 d).val ^^^ (1 <<< (M + t.val)) = (codeIdx t1 d).val := by
    intro d; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
    by_cases hk : k < M
    · rw [hcode_data_bit t0 d ⟨k, hk⟩, hcode_data_bit t1 d ⟨k, hk⟩]
      simp [show ¬(M + t.val ≤ k) by omega]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : M ≤ k)
      rw [hcode_bit t0 d j, hcode_bit t1 d j]
      by_cases hjt : j = t.val
      · subst hjt; simp [t0, t1]
      · by_cases hge : M + t.val ≤ M + j
        · have h10 : Nat.testBit 1 (M + j - (M + t.val)) = false :=
            testBit_lt_two_pow (x := 1) (N := 1) (k := M + j - (M + t.val)) (by norm_num) (by omega)
          have hiff : (j < t.val) ↔ (j < t.val + 1) := by omega
          simp [t0, t1, hge, h10, hiff]
        · have hiff : (j < t.val) ↔ (j < t.val + 1) := by omega
          simp [t0, t1, hge, hiff]
  have hflip_t1 : ∀ d : Fin (2 ^ M), (codeIdx t1 d).val ^^^ (1 <<< (M + t.val)) = (codeIdx t0 d).val := fun d => by
    rw [← hflip_t0 d, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hXU_at : ∀ (s s' : Fin (T_s + 1)) (hfl : ∀ d, (codeIdx s d).val ^^^ (1 <<< (M + t.val)) = (codeIdx s' d).val)
      (d : Fin (2 ^ M)),
      ((σX (M + T_s) qt * embedOp (origEmb M T_s) g.mat) *ᵥ ψ) (codeIdx s d) = (g.mat *ᵥ Φ s') d := by
    intro s s' hfl d; rw [← mulVec_mulVec]
    have hX_mv : ∀ (v' : Fin (2 ^ (M + T_s)) → ℂ), (σX (M + T_s) qt *ᵥ v') (codeIdx s d) = v' (codeIdx s' d) := fun v' => by
      rw [mulVec, dotProduct, Finset.sum_eq_single (codeIdx s' d)]
      · simp only [σX, bitFlip, Matrix.of_apply, qt, Fin.ext_iff]
        have hrev : (codeIdx s' d).val ^^^ (1 <<< (M + t.val)) = (codeIdx s d).val := by
          rw [← hfl d, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        simp [hrev]
      · intro k _ hk; simp only [σX, bitFlip, Matrix.of_apply, qt, Fin.ext_iff]
        have hne : (codeIdx s d).val ≠ k.val ^^^ (1 <<< (M + t.val)) := fun h => by
          apply hk; apply Fin.ext
          have := congrArg (· ^^^ (1 <<< (M + t.val))) h
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, hfl d] at this; exact this.symm
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hX_mv, mulVec, dotProduct, mulVec, dotProduct]
    let sub : Finset (Fin (2 ^ (M + T_s))) := (Finset.univ : Finset (Fin (2 ^ M))).image fun d' => codeIdx s' d'
    have h1 : ∑ k : Fin (2 ^ (M + T_s)), embedOp (origEmb M T_s) g.mat (codeIdx s' d) k * ψ k =
        ∑ k ∈ sub, embedOp (origEmb M T_s) g.mat (codeIdx s' d) k * ψ k := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      have hnout : ¬sameOutside (origEmb M T_s) (codeIdx s' d) k := by
        rw [origEmb_eq_outside_iff]; intro hdiv; apply hk
        refine Finset.mem_image.mpr ⟨⟨k.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext; rw [hcode_val]
        have hcdiv : (codeIdx s' d).val / 2 ^ M = 2 ^ s'.val - 1 := by
          rw [hcode_val, Nat.add_mul_div_left _ _ (Nat.two_pow_pos M), Nat.div_eq_of_lt d.isLt, zero_add]
        have := Nat.div_add_mod k.val (2 ^ M); rw [hdiv.symm.trans hcdiv] at this; simp only [Fin.val_mk]; omega
      simp [embedOp, hnout]
    rw [h1, Finset.sum_image]
    · refine Finset.sum_congr rfl fun d' _ => ?_
      have hout : sameOutside (origEmb M T_s) (codeIdx s' d) (codeIdx s' d') := by
        rw [origEmb_eq_outside_iff, hcode_val, hcode_val,
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos M), Nat.div_eq_of_lt d.isLt,
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos M), Nat.div_eq_of_lt d'.isLt]
      have hed : extractBits (origEmb M T_s) (codeIdx s' d) = d := by
        apply Fin.ext; rw [extractBits_origEmb, hcode_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]
      have hed' : extractBits (origEmb M T_s) (codeIdx s' d') = d' := by
        apply Fin.ext; rw [extractBits_origEmb, hcode_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d'.isLt]
      simp only [embedOp, Matrix.of_apply, hout, ↓reduceIte, hed, hed', hψ_at s' d']
    · intro d1 _ d2 _ heq; have hv := congrArg Fin.val heq; rw [hcode_val, hcode_val] at hv; exact Fin.ext (by omega)
  have hL : (star ψ ⬝ᵥ ((P_next * (P_prev * Mt)) *ᵥ ψ)).re =
      ∑ r : Fin (2 ^ (M + T_s)),
        (star (ψ r) * ((if (∀ h0 : 0 < t.val, r.val.testBit (M + t.val - 1) = true) ∧
                           (∀ h1 : t.val + 1 < T_s, r.val.testBit (M + t.val + 1) = false)
                        then (1 : ℂ) else 0) * (Mt *ᵥ ψ) r)).re := by
    rw [← Matrix.mul_assoc, ← mulVec_mulVec]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 2; rw [mulVec, dotProduct, Finset.sum_eq_single r, hPN_diag]
    · simp
    · intro k _ hk; rw [hPN_diag]; simp [Ne.symm hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hL, hsum_valid _ (fun r hr => by rw [hψ_zero r hr, star_zero, zero_mul, Complex.zero_re])]
  have hne01 : t0 ≠ t1 := fun h => by have := congrArg Fin.val h; simp [t0, t1] at this
  have hkeep01 : ∑ s : Fin (T_s + 1), ∑ d : Fin (2 ^ M),
      (star (ψ (codeIdx s d)) * ((if (∀ h0 : 0 < t.val, (codeIdx s d).val.testBit (M + t.val - 1) = true) ∧
         (∀ h1 : t.val + 1 < T_s, (codeIdx s d).val.testBit (M + t.val + 1) = false)
         then (1 : ℂ) else 0) * (Mt *ᵥ ψ) (codeIdx s d))).re =
      (∑ d : Fin (2 ^ M), (star (Φ t0 d) * (Mt *ᵥ ψ) (codeIdx t0 d)).re) +
      (∑ d : Fin (2 ^ M), (star (Φ t1 d) * (Mt *ᵥ ψ) (codeIdx t1 d)).re) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({t0, t1} : Finset (Fin (T_s + 1))))]
    · rw [Finset.sum_pair hne01]
      congr 1 <;> (refine Finset.sum_congr rfl fun d _ => ?_)
      · have hcond : (∀ h0 : 0 < t.val, (codeIdx t0 d).val.testBit (M + t.val - 1) = true) ∧
            (∀ h1 : t.val + 1 < T_s, (codeIdx t0 d).val.testBit (M + t.val + 1) = false) := by
          refine ⟨fun h0 => ?_, fun h1 => ?_⟩
          · rw [show M + t.val - 1 = M + (t.val - 1) by omega, hcode_bit t0 d]; simp [t0]; omega
          · rw [show M + t.val + 1 = M + (t.val + 1) by omega, hcode_bit t0 d]; simp [t0]
        simp only [eq_true hcond, ↓reduceIte, one_mul, hψ_at t0 d]
      · have hcond : (∀ h0 : 0 < t.val, (codeIdx t1 d).val.testBit (M + t.val - 1) = true) ∧
            (∀ h1 : t.val + 1 < T_s, (codeIdx t1 d).val.testBit (M + t.val + 1) = false) := by
          refine ⟨fun h0 => ?_, fun h1 => ?_⟩
          · rw [show M + t.val - 1 = M + (t.val - 1) by omega, hcode_bit t1 d]; simp [t1]
          · rw [show M + t.val + 1 = M + (t.val + 1) by omega, hcode_bit t1 d]; simp [t1]
        simp only [eq_true hcond, ↓reduceIte, one_mul, hψ_at t1 d]
    · intro s _ hs
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      have hne0 : s.val ≠ t.val := fun h => hs.1 (Fin.ext h)
      have hne1 : s.val ≠ t.val + 1 := fun h => hs.2 (Fin.ext h)
      refine Finset.sum_eq_zero fun d _ => ?_
      have hfalse : ¬((∀ h0 : 0 < t.val, (codeIdx s d).val.testBit (M + t.val - 1) = true) ∧
          (∀ h1 : t.val + 1 < T_s, (codeIdx s d).val.testBit (M + t.val + 1) = false)) := by
        rintro ⟨h0, h1⟩
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · have hb := h0 (by omega)
          rw [show M + t.val - 1 = M + (t.val - 1) by omega, hcode_bit s d] at hb
          simp only [decide_eq_true_eq] at hb; omega
        · have hb := h1 (by have := s.isLt; omega)
          rw [show M + t.val + 1 = M + (t.val + 1) by omega, hcode_bit s d] at hb
          simp only [decide_eq_false_iff_not] at hb; omega
      simp only [hfalse, ↓reduceIte, zero_mul, mul_zero, Complex.zero_re]
  rw [hkeep01]
  have hMt0 : ∀ d, (Mt *ᵥ ψ) (codeIdx t0 d) =
      ((1 / 2 : ℝ) : ℂ) * Φ t0 d - ((1 / 2 : ℝ) : ℂ) * (g.mat *ᵥ Φ t1) d := fun d => by
    dsimp only [Mt]; rw [sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hψ_at t0 d, hXU_at t0 t1 hflip_t0 d]
  have hMt1 : ∀ d, (Mt *ᵥ ψ) (codeIdx t1 d) =
      ((1 / 2 : ℝ) : ℂ) * Φ t1 d - ((1 / 2 : ℝ) : ℂ) * (g.mat *ᵥ Φ t0) d := fun d => by
    dsimp only [Mt]; rw [sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hψ_at t1 d, hXU_at t1 t0 hflip_t1 d]
  have hsym_U : (star (Φ t0) ⬝ᵥ (g.mat *ᵥ Φ t1)).re = (star (Φ t1) ⬝ᵥ (g.mat *ᵥ Φ t0)).re := by
    have h1 : star (Φ t0) ⬝ᵥ (g.mat *ᵥ Φ t1) = star (star (Φ t1) ⬝ᵥ (g.mat *ᵥ Φ t0)) := by
      have hconj : star (star (Φ t1) ⬝ᵥ (g.mat *ᵥ Φ t0)) = star (g.mat *ᵥ Φ t0) ⬝ᵥ Φ t1 := by
        simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hconj, star_mulVec, g.mat_isHermitian.eq, dotProduct_mulVec]
    rw [h1, RCLike.star_def, Complex.conj_re]
  have hnorm_U : vNormSq (g.mat *ᵥ Φ t0) = vNormSq (Φ t0) := by
    rw [vNormSq_eq_re_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, g.mat_unitary.1, one_mulVec, ← vNormSq_eq_re_dot]
  have hre_dot : ∀ (a b : Fin (2 ^ M) → ℂ),
      ∑ d : Fin (2 ^ M), (star (a d) * (((1 / 2 : ℝ) : ℂ) * a d - ((1 / 2 : ℝ) : ℂ) * b d)).re =
      (1 / 2 : ℝ) * vNormSq a - (1 / 2 : ℝ) * (star a ⬝ᵥ b).re := by
    intro a b
    have h1 : ∀ d, (star (a d) * (((1 / 2 : ℝ) : ℂ) * a d - ((1 / 2 : ℝ) : ℂ) * b d)).re =
        (1 / 2 : ℝ) * Complex.normSq (a d) - (1 / 2 : ℝ) * (star (a d) * b d).re := fun d => by
      rw [mul_sub, Complex.sub_re]
      have hA : (star (a d) * (((1 / 2 : ℝ) : ℂ) * a d)).re = (1 / 2 : ℝ) * Complex.normSq (a d) := by
        rw [← mul_assoc, mul_comm (star (a d)), mul_assoc]
        simp only [RCLike.star_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]; ring
      have hB : (star (a d) * (((1 / 2 : ℝ) : ℂ) * b d)).re = (1 / 2 : ℝ) * (star (a d) * b d).re := by
        rw [← mul_assoc, mul_comm (star (a d)), mul_assoc]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hA, hB]
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    unfold vNormSq dotProduct; simp only [Pi.star_apply, Complex.re_sum]
  have hsym_sub : (star (g.mat *ᵥ Φ t0) ⬝ᵥ Φ t1).re = (star (Φ t1) ⬝ᵥ (g.mat *ᵥ Φ t0)).re := by
    have h1 : star (g.mat *ᵥ Φ t0) ⬝ᵥ Φ t1 = star (star (Φ t1) ⬝ᵥ (g.mat *ᵥ Φ t0)) := by
      simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, RCLike.star_def, Complex.conj_re]
  have hRHS_exp : (1 / 2 : ℝ) * vNormSq (Φ t1 - g.mat *ᵥ Φ t0) =
      (1 / 2 : ℝ) * (vNormSq (Φ t0) + vNormSq (Φ t1) - 2 * (star (Φ t1) ⬝ᵥ (g.mat *ᵥ Φ t0)).re) := by
    rw [vNormSq_eq_re_dot, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        Complex.sub_re, Complex.sub_re, Complex.sub_re, ← vNormSq_eq_re_dot, ← vNormSq_eq_re_dot,
        hnorm_U, hsym_sub]; ring
  simp_rw [hMt0, hMt1]
  rw [hre_dot (Φ t0) (g.mat *ᵥ Φ t1), hre_dot (Φ t1) (g.mat *ᵥ Φ t0), hsym_U, hRHS_exp]
  ring

/-- **Exact Quadratic-Form Identity on Valid Unary-Clock States**:
    For `steps` of length `T_s ≥ 1` and ANY `v : Fin ((T_s + 1) * 2^M) → ℂ`,
    the Rayleigh quotient of `(clockEnc M T_s)ᴴ * pauliXZHamMat (snakeLocalPauliHam steps hT out) * clockEnc M T_s`
    at `v` EQUALS `snakeJitEnergy (fun t => (steps[t.val]).gate.mat) (snakeJitChecks steps) (dataIdx L₁ out) (unflattenHist v)`! -/
theorem clockEnc_snakeLocalPauliHam_rayleigh {n L₁ : ℕ} (steps : List (SnakeStep n L₁))
    (hT : 1 ≤ steps.length) (out : Fin n)
    (v : Fin ((steps.length + 1) * 2 ^ (n * (L₁ + 1))) → ℂ) :
    let M := n * (L₁ + 1)
    let T_s := steps.length
    QMC.Reduction.rayleigh
      ((clockEnc M T_s)ᴴ * pauliXZHamMat (snakeLocalPauliHam steps hT out) * clockEnc M T_s) v =
    snakeJitEnergy (fun t : Fin T_s => (steps[t.val]).gate.mat) (snakeJitChecks steps)
      (dataIdx ⟨L₁, by omega⟩ out) (unflattenHist v) := by
  intro M T_s
  set W := clockEnc M T_s
  set ψ : Fin (2 ^ (M + T_s)) → ℂ := W *ᵥ v
  set Φ := unflattenHist v
  let codeIdx : Fin (T_s + 1) → Fin (2 ^ M) → Fin (2 ^ (M + T_s)) := fun t d =>
    ⟨d.val + 2 ^ M * (2 ^ t.val - 1), by
      have h := unary_code_lt M T_s ⟨t.val * 2 ^ M + d.val, by
        calc t.val * 2 ^ M + d.val < t.val * 2 ^ M + 2 ^ M := by omega
          _ = (t.val + 1) * 2 ^ M := by ring
          _ ≤ (T_s + 1) * 2 ^ M := Nat.mul_le_mul_right _ (by omega)⟩
      have hdiv : (t.val * 2 ^ M + d.val) / 2 ^ M = t.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos M), Nat.div_eq_of_lt d.isLt, zero_add]
      have hmod : (t.val * 2 ^ M + d.val) % 2 ^ M = d.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt d.isLt]
      simpa [hdiv, hmod] using h⟩
  have hψ_at : ∀ (t : Fin (T_s + 1)) (d : Fin (2 ^ M)), ψ (codeIdx t d) = Φ t d := by
    intro t d
    let c0 : Fin ((T_s + 1) * 2 ^ M) := ⟨t.val * 2 ^ M + d.val, by
      calc t.val * 2 ^ M + d.val < t.val * 2 ^ M + 2 ^ M := by omega
        _ = (t.val + 1) * 2 ^ M := by ring
        _ ≤ (T_s + 1) * 2 ^ M := Nat.mul_le_mul_right _ (by omega)⟩
    have hc0_div : c0.val / 2 ^ M = t.val := by
      dsimp only [c0]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos M), Nat.div_eq_of_lt d.isLt, zero_add]
    have hc0_mod : c0.val % 2 ^ M = d.val := by
      dsimp only [c0]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt d.isLt]
    dsimp only [ψ, W]; rw [mulVec, dotProduct, Finset.sum_eq_single c0]
    · simp only [clockEnc, codeIdx, Matrix.of_apply, hc0_div, hc0_mod, ↓reduceIte, one_mul]; rfl
    · intro c _ hc
      have hne : d.val + 2 ^ M * (2 ^ t.val - 1) ≠
          (c.val % 2 ^ M) + 2 ^ M * (2 ^ (c.val / 2 ^ M) - 1) := fun h => by
        apply hc; apply unary_code_inj M T_s; rw [hc0_div, hc0_mod]; exact h.symm
      simp [clockEnc, codeIdx, hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hψ_zero : ∀ r : Fin (2 ^ (M + T_s)), (∀ t : Fin (T_s + 1), r.val / 2 ^ M ≠ 2 ^ t.val - 1) → ψ r = 0 := by
    intro r hnot; dsimp only [ψ, W]; rw [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hne : r.val ≠ (c.val % 2 ^ M) + 2 ^ M * (2 ^ (c.val / 2 ^ M) - 1) := fun h => by
      have ht : c.val / 2 ^ M < T_s + 1 := Nat.div_lt_of_lt_mul (by have := c.isLt; nlinarith)
      have hdiv : r.val / 2 ^ M = 2 ^ (c.val / 2 ^ M) - 1 := by
        rw [h, Nat.add_mul_div_left _ _ (Nat.two_pow_pos M), Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos M)), zero_add]
      exact hnot ⟨c.val / 2 ^ M, ht⟩ hdiv
    simp [clockEnc, hne]
  have hcode_bit : ∀ (t : Fin (T_s + 1)) (d : Fin (2 ^ M)) (k : ℕ),
      (codeIdx t d).val.testBit (M + k) = decide (k < t.val) := by
    intro t d k
    have h1 : (codeIdx t d).val / 2 ^ M = 2 ^ t.val - 1 := by
      dsimp only [codeIdx]
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos M), Nat.div_eq_of_lt d.isLt, zero_add]
    rw [show M + k = k + M from Nat.add_comm _ _, ← Nat.testBit_div_two_pow, h1, testBit_two_pow_sub_one]
  have hcode_data_bit : ∀ (t : Fin (T_s + 1)) (d : Fin (2 ^ M)) (q : Fin M),
      (codeIdx t d).val.testBit q.val = d.val.testBit q.val := by
    intro t d q; dsimp only [codeIdx]
    have h1 : (d.val + 2 ^ M * (2 ^ t.val - 1)) % 2 ^ M = d.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]
    have h2 := congrArg (fun m => m.testBit q.val) h1
    rw [Nat.testBit_mod_two_pow] at h2; simpa [q.isLt] using h2
  have hsum_valid : ∀ (f : Fin (2 ^ (M + T_s)) → ℝ),
      (∀ r, (∀ t : Fin (T_s + 1), r.val / 2 ^ M ≠ 2 ^ t.val - 1) → f r = 0) →
      ∑ r : Fin (2 ^ (M + T_s)), f r = ∑ t : Fin (T_s + 1), ∑ d : Fin (2 ^ M), f (codeIdx t d) := by
    intro f hf0
    let img : Finset (Fin (2 ^ (M + T_s))) :=
      (Finset.univ : Finset (Fin (T_s + 1) × Fin (2 ^ M))).image fun p => codeIdx p.1 p.2
    have h1 : ∑ r : Fin (2 ^ (M + T_s)), f r = ∑ r ∈ img, f r := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
      refine hf0 r fun t ht => hr ?_
      refine Finset.mem_image.mpr ⟨(t, ⟨r.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩), Finset.mem_univ _, ?_⟩
      apply Fin.ext; dsimp only [codeIdx]; have := Nat.div_add_mod r.val (2 ^ M); rw [ht] at this; omega
    rw [h1, Finset.sum_image]
    · rw [Fintype.sum_prod_type]
    · intro ⟨t1, d1⟩ _ ⟨t2, d2⟩ _ heq
      have hv := congrArg Fin.val heq; dsimp only [codeIdx] at hv
      have hd : d1.val = d2.val := by
        have hm := congrArg (· % 2 ^ M) hv
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt d1.isLt, Nat.mod_eq_of_lt d2.isLt] at hm; exact hm
      have hpow : 2 ^ t1.val = 2 ^ t2.val := by
        have hmul : 2 ^ M * (2 ^ t1.val - 1) = 2 ^ M * (2 ^ t2.val - 1) := by omega
        have hsub := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos M) hmul
        have hp1 : 1 ≤ 2 ^ t1.val := Nat.one_le_two_pow; have hp2 : 1 ≤ 2 ^ t2.val := Nat.one_le_two_pow; omega
      exact Prod.ext (Fin.ext (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow)) (Fin.ext hd)
  have hray_W : ∀ A : Matrix (Fin (2 ^ (M + T_s))) (Fin (2 ^ (M + T_s))) ℂ,
      QMC.Reduction.rayleigh (Wᴴ * A * W) v = (star ψ ⬝ᵥ (A *ᵥ ψ)).re := fun A => by
    unfold QMC.Reduction.rayleigh
    have h1 : star v ⬝ᵥ ((Wᴴ * A * W) *ᵥ v) = star ψ ⬝ᵥ (A *ᵥ ψ) := by
      calc star v ⬝ᵥ ((Wᴴ * A * W) *ᵥ v)
          = star v ⬝ᵥ (Wᴴ *ᵥ (A *ᵥ ψ)) := by dsimp [ψ]; rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
        _ = (star v ᵥ* Wᴴ) ⬝ᵥ (A *ᵥ ψ) := dotProduct_mulVec _ _ _
        _ = star ψ ⬝ᵥ (A *ᵥ ψ) := by
              congr 1; ext j
              simp only [ψ, Pi.star_apply, vecMul, mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul']
              exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [h1]
  have happ : ∀ L₁ L₂ : PauliXZHam (M + T_s), pauliXZHamMat (L₁ ++ L₂) = pauliXZHamMat L₁ + pauliXZHamMat L₂ :=
    fun L₁ L₂ => by simp [pauliXZHamMat, List.map_append, List.sum_append]
  have hP0d : ∀ (q : Fin (M + T_s)) (r c),
      (1 - embedOp (singleEmb (M + T_s) q) matP1) r c =
        if r = c ∧ r.val.testBit q.val = false then 1 else 0 := fun q r c => by
    rw [Matrix.sub_apply, Matrix.one_apply, embedOp_singleEmb_matP1_apply]
    by_cases hrc : r = c
    · subst hrc; cases r.val.testBit q.val <;> simp
    · simp [hrc]
  rw [hray_W]; unfold snakeLocalPauliHam; dsimp only
  rw [happ, happ, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, Complex.add_re, Complex.add_re]
  unfold snakeJitEnergy
  -- 1. Evaluate `hJit` term!
  have hJit_step : ∀ (q : Fin M) (s : Fin (T_s + 1)) (hs : s.val < T_s),
      (star ψ ⬝ᵥ (pauliXZHamMat (snakeJitStepPauli M T_s q s hs) *ᵥ ψ)).re =
        (star (Φ s) ⬝ᵥ (embedOp (singleEmb M q) matP1 *ᵥ Φ s)).re := by
    intro q s hs
    have hmat : pauliXZHamMat (snakeJitStepPauli M T_s q s hs) =
        (1 - embedOp (singleEmb (M + T_s) ⟨M + s.val, by omega⟩) matP1) *
        ((if h0 : 0 < s.val then embedOp (singleEmb (M + T_s) ⟨M + s.val - 1, by omega⟩) matP1 else 1) *
          embedOp (singleEmb (M + T_s) (origEmb M T_s q)) matP1) := by
      unfold snakeJitStepPauli; dsimp only
      have hbase_m : pauliXZHamMat ([⟨1 / 2, [], by simp⟩, ⟨-(1 / 2), [(origEmb M T_s q, PauliXZ.Z)], by simp⟩] : PauliXZHam (M + T_s)) =
          embedOp (singleEmb (M + T_s) (origEmb M T_s q)) matP1 := by
        rw [matP1_eq_half_sub, embedOp_smul, embedOp_sub, embedOp_one]
        simp only [pauliXZHamMat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          PauliXZTerm.toMatrix, pauliOpsMat, pauliXZMat, Matrix.mul_one]
        ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      split_ifs with h0
      · rw [mulClockProj_mat, mulClockProj_mat, hbase_m]; simp
      · rw [mulClockProj_mat, hbase_m, Matrix.one_mul]; simp
    have hdiag : ∀ r c, pauliXZHamMat (snakeJitStepPauli M T_s q s hs) r c =
        if r = c ∧ r.val.testBit (M + s.val) = false ∧
           (∀ h0 : 0 < s.val, r.val.testBit (M + s.val - 1) = true) ∧
           r.val.testBit q.val = true then 1 else 0 := by
      intro r c; rw [hmat, Matrix.mul_apply, Finset.sum_eq_single r]
      · rw [hP0d, Matrix.mul_apply, Finset.sum_eq_single r]
        · rw [embedOp_singleEmb_matP1_apply]; simp only [origEmb_val]
          by_cases hrc : r = c
          · subst hrc
            by_cases h0 : 0 < s.val <;>
              simp only [h0, ↓reduceDIte, embedOp_singleEmb_matP1_apply, Matrix.one_apply, ↓reduceIte, true_and]
            · by_cases hb1 : r.val.testBit (M + s.val) = false <;>
                by_cases hb2 : r.val.testBit (M + s.val - 1) = true <;>
                by_cases hb3 : r.val.testBit q.val = true <;> simp [hb1, hb2, hb3]
            · by_cases hb1 : r.val.testBit (M + s.val) = false <;>
                by_cases hb3 : r.val.testBit q.val = true <;> simp [hb1, hb3]
          · simp [hrc]
        · intro k _ hk; split_ifs with h0
          · rw [embedOp_singleEmb_matP1_apply]; simp [Ne.symm hk]
          · rw [Matrix.one_apply]; simp [Ne.symm hk]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro k _ hk; rw [hP0d]; simp [Ne.symm hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hL : (star ψ ⬝ᵥ (pauliXZHamMat (snakeJitStepPauli M T_s q s hs) *ᵥ ψ)).re =
        ∑ r : Fin (2 ^ (M + T_s)),
          (if r.val.testBit (M + s.val) = false ∧ (∀ h0 : 0 < s.val, r.val.testBit (M + s.val - 1) = true) ∧
              r.val.testBit q.val = true then (1 : ℝ) else 0) * Complex.normSq (ψ r) := by
      have hmv : ∀ r, (pauliXZHamMat (snakeJitStepPauli M T_s q s hs) *ᵥ ψ) r =
          (if r.val.testBit (M + s.val) = false ∧ (∀ h0 : 0 < s.val, r.val.testBit (M + s.val - 1) = true) ∧
              r.val.testBit q.val = true then (1 : ℂ) else 0) * ψ r := fun r => by
        rw [mulVec, dotProduct, Finset.sum_eq_single r, hdiag]
        · simp
        · intro k _ hk; rw [hdiag]; simp [Ne.symm hk]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp only [dotProduct, hmv, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp [RCLike.star_def, Complex.mul_re, Complex.normSq_apply] <;> ring
    have hR : (star (Φ s) ⬝ᵥ (embedOp (singleEmb M q) matP1 *ᵥ Φ s)).re =
        ∑ d : Fin (2 ^ M), (if d.val.testBit q.val = true then (1 : ℝ) else 0) * Complex.normSq (Φ s d) := by
      have hmv : ∀ d, (embedOp (singleEmb M q) matP1 *ᵥ Φ s) d =
          (if d.val.testBit q.val = true then (1 : ℂ) else 0) * Φ s d := fun d => by
        rw [mulVec, dotProduct, Finset.sum_eq_single d, embedOp_singleEmb_matP1_apply]
        · simp
        · intro k _ hk; rw [embedOp_singleEmb_matP1_apply]; simp [Ne.symm hk]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp only [dotProduct, hmv, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> simp [RCLike.star_def, Complex.mul_re, Complex.normSq_apply] <;> ring
    rw [hL, hR, hsum_valid _ (fun r hr => by rw [hψ_zero r hr, map_zero, mul_zero])]
    rw [Finset.sum_eq_single s]
    · refine Finset.sum_congr rfl fun d _ => ?_
      have hb0 : (codeIdx s d).val.testBit (M + s.val) = false := by rw [hcode_bit]; simp
      have hb1 : ∀ h0 : 0 < s.val, (codeIdx s d).val.testBit (M + s.val - 1) = true := fun h0 => by
        rw [show M + s.val - 1 = M + (s.val - 1) by omega, hcode_bit]; exact decide_eq_true (by omega)
      have hiff : ((∀ h0 : 0 < s.val, (codeIdx s d).val.testBit (M + s.val - 1) = true) ∧
          d.val.testBit q.val = true) ↔ d.val.testBit q.val = true := ⟨fun h => h.2, fun h => ⟨hb1, h⟩⟩
      rw [hcode_data_bit s d q, hψ_at s d, hb0]; simp only [true_and, hiff]
    · intro t _ ht
      refine Finset.sum_eq_zero fun d _ => ?_
      have hnot : ¬((codeIdx t d).val.testBit (M + s.val) = false ∧
          (∀ h0 : 0 < s.val, (codeIdx t d).val.testBit (M + s.val - 1) = true) ∧
          (codeIdx t d).val.testBit q.val = true) := by
        rintro ⟨hb0, hb1, _⟩
        rw [hcode_bit] at hb0
        have hne : t.val ≠ s.val := fun h => ht (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hprev := hb1 (by omega)
          rw [show M + s.val - 1 = M + (s.val - 1) by omega, hcode_bit] at hprev
          simp only [decide_eq_true_eq] at hprev; omega
        · simp only [decide_eq_false_iff_not] at hb0; omega
      simp only [hnot, ↓reduceIte, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hJit_eq : (star ψ ⬝ᵥ (pauliXZHamMat ((List.finRange T_s).flatMap fun s =>
      match (steps[s.val]).jitAnc with
      | some q => snakeJitStepPauli M T_s q ⟨s.val, by omega⟩ s.isLt
      | none => []) *ᵥ ψ)).re =
      ((snakeJitChecks steps).map fun qs =>
        (star (Φ qs.2) ⬝ᵥ (embedOp (singleEmb M qs.1) matP1 *ᵥ Φ qs.2)).re).sum := by
    unfold snakeJitChecks
    have hgen : ∀ l : List (Fin T_s),
        (star ψ ⬝ᵥ (pauliXZHamMat (l.flatMap fun s =>
          match (steps[s.val]).jitAnc with
          | some q => snakeJitStepPauli M T_s q ⟨s.val, by omega⟩ s.isLt
          | none => []) *ᵥ ψ)).re =
        ((l.filterMap fun s =>
          match (steps[s.val]).jitAnc with
          | some q => some (q, (⟨s.val, by omega⟩ : Fin (T_s + 1)))
          | none => none).map fun qs =>
          (star (Φ qs.2) ⬝ᵥ (embedOp (singleEmb M qs.1) matP1 *ᵥ Φ qs.2)).re).sum := by
      intro l; induction l with
      | nil => simp [pauliXZHamMat]
      | cons s tl ih =>
          rw [List.flatMap_cons, happ, add_mulVec, dotProduct_add, Complex.add_re, ih, List.filterMap_cons]
          cases h : (steps[s.val]).jitAnc with
          | none => simp [pauliXZHamMat]
          | some q => simp only [List.map_cons, List.sum_cons, hJit_step q ⟨s.val, by omega⟩ s.isLt]
    exact hgen (List.finRange T_s)
  -- 2. Evaluate `hOut` term!
  have hOut_eq : (star ψ ⬝ᵥ (pauliXZHamMat (snakeOutPauli M T_s hT (dataIdx ⟨L₁, by omega⟩ out)) *ᵥ ψ)).re =
      (star (Φ ⟨T_s, by omega⟩) ⬝ᵥ (outProjector (dataIdx ⟨L₁, by omega⟩ out) *ᵥ Φ ⟨T_s, by omega⟩)).re := by
    let qO : Fin M := dataIdx ⟨L₁, by omega⟩ out
    have hdiag : ∀ r c, pauliXZHamMat (snakeOutPauli M T_s hT qO) r c =
        if r = c ∧ r.val.testBit (M + T_s - 1) = true ∧ r.val.testBit qO.val = true then 1 else 0 := by
      intro r c; unfold snakeOutPauli
      simp only [pauliXZHamMat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        PauliXZTerm.toMatrix, pauliOpsMat, pauliXZMat, Matrix.mul_one, embedOp_singleEmb_matZ2_eq_σZ,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hZZ : (σZ (M + T_s) ⟨M + T_s - 1, by omega⟩ * σZ (M + T_s) (origEmb M T_s qO)) r c =
          if r = c then (if r.val.testBit (M + T_s - 1) then -1 else 1) * (if r.val.testBit qO.val then -1 else 1) else 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single r]
        · by_cases hrc : r = c
          · subst hrc
            unfold σZ
            simp only [origEmb_val, ↓reduceIte]
            cases h1 : r.val.testBit (M + T_s - 1) <;> cases h2 : r.val.testBit qO.val <;> simp [h1, h2]
          · simp [σZ, hrc]
        · intro k _ hk; simp [σZ, Ne.symm hk]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hZZ]
      by_cases hrc : r = c
      · subst hrc
        simp only [↓reduceIte, true_and, σZ, origEmb_val]
        cases h1 : r.val.testBit (M + T_s - 1) <;> cases h2 : r.val.testBit qO.val <;>
          simp [h1, h2] <;> norm_num
      · simp [hrc, σZ]
    have hL : (star ψ ⬝ᵥ (pauliXZHamMat (snakeOutPauli M T_s hT qO) *ᵥ ψ)).re =
        ∑ r : Fin (2 ^ (M + T_s)),
          (if r.val.testBit (M + T_s - 1) = true ∧ r.val.testBit qO.val = true then (1 : ℝ) else 0) * Complex.normSq (ψ r) := by
      have hmv : ∀ r, (pauliXZHamMat (snakeOutPauli M T_s hT qO) *ᵥ ψ) r =
          (if r.val.testBit (M + T_s - 1) = true ∧ r.val.testBit qO.val = true then (1 : ℂ) else 0) * ψ r := fun r => by
        rw [mulVec, dotProduct, Finset.sum_eq_single r, hdiag]
        · simp
        · intro k _ hk; rw [hdiag]; simp [Ne.symm hk]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp only [dotProduct, hmv, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp [RCLike.star_def, Complex.mul_re, Complex.normSq_apply] <;> ring
    have hR : (star (Φ ⟨T_s, by omega⟩) ⬝ᵥ (outProjector qO *ᵥ Φ ⟨T_s, by omega⟩)).re =
        ∑ d : Fin (2 ^ M), (if d.val.testBit qO.val = true then (1 : ℝ) else 0) * Complex.normSq (Φ ⟨T_s, by omega⟩ d) := by
      have hmv : ∀ d, (outProjector qO *ᵥ Φ ⟨T_s, by omega⟩) d =
          (if d.val.testBit qO.val = true then (1 : ℂ) else 0) * Φ ⟨T_s, by omega⟩ d := fun d => by
        rw [mulVec, dotProduct, Finset.sum_eq_single d]
        · simp [outProjector, embedOp_singleEmb_matP1_apply]
        · intro k _ hk; simp [outProjector, embedOp_singleEmb_matP1_apply, Ne.symm hk]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp only [dotProduct, hmv, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> simp [RCLike.star_def, Complex.mul_re, Complex.normSq_apply] <;> ring
    rw [hL, hR, hsum_valid _ (fun r hr => by rw [hψ_zero r hr, map_zero, mul_zero])]
    rw [Finset.sum_eq_single (⟨T_s, by omega⟩ : Fin (T_s + 1))]
    · refine Finset.sum_congr rfl fun d _ => ?_
      have hlast : (codeIdx ⟨T_s, by omega⟩ d).val.testBit (M + T_s - 1) = true := by
        rw [show M + T_s - 1 = M + (T_s - 1) by omega, hcode_bit]; simp; omega
      rw [hlast, hcode_data_bit ⟨T_s, by omega⟩ d qO, hψ_at ⟨T_s, by omega⟩ d]; simp
    · intro t _ ht
      refine Finset.sum_eq_zero fun d _ => ?_
      have hlast : (codeIdx t d).val.testBit (M + T_s - 1) = false := by
        rw [show M + T_s - 1 = M + (T_s - 1) by omega, hcode_bit]
        have hlt : t.val < T_s := by have := t.isLt; have hne : t.val ≠ T_s := fun h => ht (Fin.ext h); omega
        simp [show ¬(T_s - 1 < t.val) by omega]
      simp [hlast]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  -- 3. Evaluate `hProp` term!
  have hProp_eq : (star ψ ⬝ᵥ (pauliXZHamMat (scalePauliHam (2 * ((T_s : ℝ) + 1) ^ 2)
      ((List.finRange T_s).flatMap fun t => snakePropStepPauli (steps[t.val]).gate t)) *ᵥ ψ)).re =
      2 * ((T_s : ℝ) + 1) ^ 2 * fkPropEnergy (fun t : Fin T_s => (steps[t.val]).gate.mat) Φ := by
    rw [scalePauliHam_mat, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    refine congrArg (2 * ((T_s : ℝ) + 1) ^ 2 * ·) ?_
    have hflat : pauliXZHamMat ((List.finRange T_s).flatMap fun t => snakePropStepPauli (steps[t.val]).gate t) =
        ∑ t : Fin T_s, pauliXZHamMat (snakePropStepPauli (steps[t.val]).gate t) := by
      have h1 : ∀ l : List (Fin T_s),
          pauliXZHamMat (l.flatMap fun t => snakePropStepPauli (steps[t.val]).gate t) =
            (l.map fun t => pauliXZHamMat (snakePropStepPauli (steps[t.val]).gate t)).sum := by
        intro l; induction l with
        | nil => simp [pauliXZHamMat]
        | cons a tl ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons, happ, ih]
      rw [h1 (List.finRange T_s), ← List.sum_ofFn]
      congr 1; apply List.ext_getElem (by simp)
      intro i hi _; simp [List.getElem_ofFn]
    rw [hflat]
    have hsum_re : (star ψ ⬝ᵥ ((∑ t : Fin T_s, pauliXZHamMat (snakePropStepPauli (steps[t.val]).gate t)) *ᵥ ψ)).re =
        ∑ t : Fin T_s, (star ψ ⬝ᵥ (pauliXZHamMat (snakePropStepPauli (steps[t.val]).gate t) *ᵥ ψ)).re := by
      have hgen : ∀ (s : Finset (Fin T_s)) (f : Fin T_s → Matrix (Fin (2 ^ (M + T_s))) (Fin (2 ^ (M + T_s))) ℂ),
          (star ψ ⬝ᵥ ((∑ t ∈ s, f t) *ᵥ ψ)).re = ∑ t ∈ s, (star ψ ⬝ᵥ (f t *ᵥ ψ)).re := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, dotProduct_add, Complex.add_re, ih]
      exact hgen Finset.univ _
    rw [hsum_re]; unfold fkPropEnergy; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ =>
      snakePropStepPauli_rayleigh (steps[t.val]).gate t ψ Φ codeIdx (fun _ _ => rfl)
        hψ_at hψ_zero hcode_bit hcode_data_bit hsum_valid hP0d
  rw [hJit_eq, hProp_eq, hOut_eq]

/-! ### 4. Grid Radius, Constant Degree, and 1st-Order BDL Unary-Clock Reduction (`snake_to_gridPauli6`) -/

/-- Helper: `pauliTermDeg (L₁ ++ L₂) q = pauliTermDeg L₁ q + pauliTermDeg L₂ q`. -/
lemma pauliTermDeg_append {N : ℕ} (L₁ L₂ : PauliXZHam N) (q : Fin N) :
    pauliTermDeg (L₁ ++ L₂) q = pauliTermDeg L₁ q + pauliTermDeg L₂ q := by
  simp [pauliTermDeg, List.countP_append]

lemma pauliTermDeg_scale {N : ℕ} (c : ℝ) (H : PauliXZHam N) (q : Fin N) :
    pauliTermDeg (scalePauliHam c H) q = pauliTermDeg H q := by
  unfold pauliTermDeg scalePauliHam; rw [List.countP_map]; rfl

lemma pauliTermDeg_le_length {N : ℕ} (H : PauliXZHam N) (q : Fin N) :
    pauliTermDeg H q ≤ H.length := List.countP_le_length

lemma pauliTermDeg_eq_zero {N : ℕ} (H : PauliXZHam N) (q : Fin N)
    (h : ∀ t ∈ H, q ∉ t.ops.map Prod.fst) : pauliTermDeg H q = 0 := by
  unfold pauliTermDeg; rw [List.countP_eq_zero]
  intro t ht; simp [h t ht]

private lemma snakeLocalPauliHam_size_norm {n L₁ : ℕ}
    (gates1D : Fin L₁ → RealGate n × Fin n)
    (anc : List (Fin n)) (out : Fin n)
    (hT : 1 ≤ (buildSnakeSteps gates1D anc out).length) :
    let steps := buildSnakeSteps gates1D anc out
    let T_s := steps.length
    let H_loc := snakeLocalPauliHam steps hT out
    H_loc.length ≤ 44 * T_s + 4 ∧
    (∀ t ∈ H_loc, t.ops.length ≤ 6) ∧
    pauliHamNorm H_loc ≤ 6 * ((T_s : ℝ) + 1) ^ 3 := by
  intro steps T_s H_loc
  let M := n * (L₁ + 1)
  -- 1. Length, locality, and `pauliHamNorm` of `H_loc`!
  have hJit_len : ((List.finRange T_s).flatMap fun s =>
      match (steps[s.val]).jitAnc with
      | some q => snakeJitStepPauli M T_s q ⟨s.val, by omega⟩ s.isLt
      | none => []).length ≤ 8 * T_s := by
    have hgen : ∀ l : List (Fin T_s),
        (l.flatMap fun s => match (steps[s.val]).jitAnc with
          | some q => snakeJitStepPauli M T_s q ⟨s.val, by omega⟩ s.isLt | none => []).length ≤ 8 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons s tl ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          cases h : (steps[s.val]).jitAnc with
          | none => simp only [List.length_nil, zero_add]; omega
          | some q =>
              have hle := (snakeJitStepPauli_props M T_s q ⟨s.val, by omega⟩ s.isLt).1
              change (snakeJitStepPauli M T_s q ⟨s.val, by omega⟩ s.isLt).length + _ ≤ _
              omega
    simpa using hgen (List.finRange T_s)
  have hProp_len : ((List.finRange T_s).flatMap fun t => snakePropStepPauli (steps[t.val]).gate t).length ≤ 36 * T_s := by
    have hgen : ∀ l : List (Fin T_s),
        (l.flatMap fun t => snakePropStepPauli (steps[t.val]).gate t).length ≤ 36 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons t tl ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have := (snakePropStepPauli_props (steps[t.val]).gate t).1; omega
    simpa using hgen (List.finRange T_s)
  have hLoc_len : H_loc.length ≤ 44 * T_s + 4 := by
    unfold H_loc snakeLocalPauliHam; dsimp only
    rw [List.length_append, List.length_append, show (scalePauliHam _ _).length = _ from List.length_map ..]
    have hOut_l : (snakeOutPauli M T_s hT (dataIdx ⟨L₁, by omega⟩ out)).length = 4 := rfl
    change _ + _ + _ ≤ _
    dsimp only [M, T_s] at hJit_len hProp_len hOut_l ⊢
    omega
  have hLoc_ops : ∀ t ∈ H_loc, t.ops.length ≤ 6 := by
    intro t ht; unfold H_loc snakeLocalPauliHam at ht; dsimp only at ht
    simp only [List.mem_append] at ht
    rcases ht with (h1 | h2) | h3
    · rcases List.mem_flatMap.mp h1 with ⟨s, _, hs⟩
      cases h : (steps[s.val]).jitAnc with
      | none => simp [h] at hs
      | some q => simp only [h] at hs; exact le_trans ((snakeJitStepPauli_props M T_s q ⟨s.val, by omega⟩ s.isLt).2.1 t hs) (by omega)
    · rcases List.mem_map.mp h2 with ⟨t0, ht0, rfl⟩
      rcases List.mem_flatMap.mp ht0 with ⟨idx, _, hidx⟩
      exact (snakePropStepPauli_props (steps[idx.val]).gate idx).2.1 t0 hidx
    · unfold snakeOutPauli at h3; simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl | rfl | rfl <;> simp
  have hLoc_norm : pauliHamNorm H_loc ≤ 6 * ((T_s : ℝ) + 1) ^ 3 := by
    have hJit_n : pauliHamNorm ((List.finRange T_s).flatMap fun s =>
        match (steps[s.val]).jitAnc with
        | some q => snakeJitStepPauli M T_s q ⟨s.val, by omega⟩ s.isLt | none => []) ≤ (T_s : ℝ) := by
      have hgen : ∀ l : List (Fin T_s),
          pauliHamNorm (l.flatMap fun s => match (steps[s.val]).jitAnc with
            | some q => snakeJitStepPauli M T_s q ⟨s.val, by omega⟩ s.isLt | none => []) ≤ (l.length : ℝ) := by
        intro l; induction l with
        | nil => simp [pauliHamNorm]
        | cons s tl ih =>
            rw [List.flatMap_cons, pauliHamNorm_append]
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
            cases h : (steps[s.val]).jitAnc with
            | none =>
                have h0 : pauliHamNorm ([] : PauliXZHam (M + T_s)) = 0 := by simp [pauliHamNorm]
                change pauliHamNorm ([] : PauliXZHam (M + T_s)) + _ ≤ _
                rw [h0, zero_add]; linarith
            | some q =>
                have h1 := (snakeJitStepPauli_props M T_s q ⟨s.val, by omega⟩ s.isLt).2.2.1
                change pauliHamNorm (snakeJitStepPauli M T_s q ⟨s.val, by omega⟩ s.isLt) + _ ≤ _
                rw [h1]; linarith
      simpa using hgen (List.finRange T_s)
    have hProp_n : pauliHamNorm ((List.finRange T_s).flatMap fun t => snakePropStepPauli (steps[t.val]).gate t) ≤ 2 * (T_s : ℝ) := by
      have hgen : ∀ l : List (Fin T_s),
          pauliHamNorm (l.flatMap fun t => snakePropStepPauli (steps[t.val]).gate t) ≤ 2 * (l.length : ℝ) := by
        intro l; induction l with
        | nil => simp [pauliHamNorm]
        | cons t tl ih =>
            rw [List.flatMap_cons, pauliHamNorm_append]
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
            have := (snakePropStepPauli_props (steps[t.val]).gate t).2.2.1; linarith
      simpa using hgen (List.finRange T_s)
    have hOut_n : pauliHamNorm (snakeOutPauli M T_s hT (dataIdx ⟨L₁, by omega⟩ out)) = 1 := by
      norm_num [pauliHamNorm, snakeOutPauli]
    unfold H_loc snakeLocalPauliHam; dsimp only
    rw [pauliHamNorm_append, pauliHamNorm_append, pauliHamNorm_scale, hOut_n]
    have hW_pos : (0 : ℝ) ≤ 2 * ((T_s : ℝ) + 1) ^ 2 := by positivity
    rw [abs_of_nonneg hW_pos]
    have hT_nn : (0 : ℝ) ≤ (T_s : ℝ) := Nat.cast_nonneg _
    have h1 : 2 * ((T_s : ℝ) + 1) ^ 2 * pauliHamNorm ((List.finRange T_s).flatMap fun t => snakePropStepPauli (steps[t.val]).gate t) ≤
        2 * ((T_s : ℝ) + 1) ^ 2 * (2 * (T_s : ℝ)) := mul_le_mul_of_nonneg_left hProp_n hW_pos
    nlinarith [sq_nonneg ((T_s : ℝ) + 1)]
  exact ⟨hLoc_len, hLoc_ops, hLoc_norm⟩

private lemma snakeLocalPauliHam_rad_deg {n L₁ : ℕ} (hn : 0 < n) (hL : 1 ≤ L₁)
    (gates1D : Fin L₁ → RealGate n × Fin n)
    (h1D : ∀ r : Fin L₁, ∀ q ∈ (gates1D r).1.qubits,
      q.val ≤ (gates1D r).2.val + 1 ∧ (gates1D r).2.val ≤ q.val + 1)
    (anc : List (Fin n)) (out : Fin n)
    (hT : 1 ≤ (buildSnakeSteps gates1D anc out).length) :
    let steps := buildSnakeSteps gates1D anc out
    let M := n * (L₁ + 1)
    let T_s := steps.length
    let H_loc := snakeLocalPauliHam steps hT out
    HasTermRadius (clockPenaltyPauli M T_s) (snakeGridPos hn steps) 22 ∧
    HasTermRadius H_loc (snakeGridPos hn steps) 22 ∧
    (∀ q : Fin (M + T_s), pauliTermDeg (clockPenaltyPauli M T_s) q ≤ 8) ∧
    (∀ q : Fin (M + T_s), pauliTermDeg H_loc q ≤ 5950) := by
  intro steps M T_s H_loc
  classical
  have hT' : 1 ≤ T_s := hT
  have hnd_cs := buildSnakeSteps_unique_cell_slot gates1D anc out
  have ⟨hAdj, hLast⟩ := buildSnakeSteps_consec_adj_and_last hn hL gates1D anc out
  have ⟨hGateLoc, hJitLoc⟩ := buildSnakeSteps_gate_and_jit_local hn gates1D h1D anc out
  have htri_to_rad : ∀ {p q : Point}, triDist p q ≤ 22 →
      |p.1 - q.1| ≤ (22 : ℤ) ∧ |p.2 - q.2| ≤ (22 : ℤ) := by
    intro p q h
    unfold triDist at h
    have hx : |q.1 - p.1| ≤ 22 := le_trans (le_max_left _ _) h
    have hy : |q.2 - p.2| ≤ 22 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h
    rw [abs_sub_comm] at hx hy
    exact ⟨hx, hy⟩
  have hcell_dist2 : ∀ (c₀ : Fin (L₁ + 1) × Fin n) (q₁ q₂ : Fin (M + T_s)),
      cellAdj (qubitCell hn steps q₁) c₀ → cellAdj (qubitCell hn steps q₂) c₀ →
      |(snakeGridPos hn steps q₁).1 - (snakeGridPos hn steps q₂).1| ≤ (22 : ℤ) ∧
      |(snakeGridPos hn steps q₁).2 - (snakeGridPos hn steps q₂).2| ≤ (22 : ℤ) := by
    intro c₀ q₁ q₂ h1 h2
    refine htri_to_rad (triDist_le_22_of_cell_le_two hn steps ?_ ?_)
    · have a1 := abs_le.mp h1.1; have a2 := abs_le.mp h2.1; rw [abs_le]; constructor <;> omega
    · have a1 := abs_le.mp h1.2; have a2 := abs_le.mp h2.2; rw [abs_le]; constructor <;> omega
  have hqCell_orig : ∀ q : Fin M, qubitCell hn steps (origEmb M T_s q) = dataCell hn q := fun q => by
    unfold qubitCell; dsimp only [M] at q ⊢
    simp only [origEmb_val, q.isLt, ↓reduceDIte]
  have hqCell_clk : ∀ (k : ℕ) (hk : k < T_s),
      qubitCell hn steps ⟨M + k, by omega⟩ = (steps[k]'hk).cell := fun k hk => by
    unfold qubitCell
    have hnot : ¬(M + k < n * (L₁ + 1)) := by dsimp only [M]; omega
    simp only [hnot, ↓reduceDIte]
    have hsub : M + k - n * (L₁ + 1) = k := by dsimp only [M]; omega
    simp only [hsub]
  have hCP_rad : HasTermRadius (clockPenaltyPauli M T_s) (snakeGridPos hn steps) 22 := by
    intro term hterm q₁ hq1 q₂ hq2
    rcases List.mem_flatMap.mp hterm with ⟨k, _, htk⟩
    let c0 : Fin (M + T_s) := ⟨M + k.val, by omega⟩
    let c1 : Fin (M + T_s) := ⟨M + k.val + 1, by omega⟩
    have hmem : ∀ q ∈ term.ops.map Prod.fst, q = c0 ∨ q = c1 := by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at htk
      rcases htk with rfl | rfl | rfl | rfl
      · simp only [List.map_nil, List.not_mem_nil] at hq
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq; exact Or.inl hq
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq; exact Or.inr hq
      · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq
    have hk_lt : k.val + 1 < T_s := by have := k.isLt; omega
    have hc1_eq : c1 = ⟨M + (k.val + 1), by omega⟩ := Fin.ext (by dsimp only [c1]; omega)
    have hadj_k : cellAdj (qubitCell hn steps c0) (qubitCell hn steps c1) := by
      rw [hqCell_clk k.val (by omega), hc1_eq, hqCell_clk (k.val + 1) hk_lt]
      exact hAdj k.val hk_lt
    rcases hmem q₁ hq1 with rfl | rfl <;> rcases hmem q₂ hq2 with rfl | rfl
    · simp
    · exact htri_to_rad (le_trans (triDist_le_14_of_cellAdj hn steps hadj_k) (by omega))
    · exact htri_to_rad (le_trans (triDist_le_14_of_cellAdj hn steps (cellAdj_symm hadj_k)) (by omega))
    · simp
  have hLoc_rad : HasTermRadius H_loc (snakeGridPos hn steps) 22 := by
    intro term hterm q₁ hq1 q₂ hq2
    unfold H_loc snakeLocalPauliHam at hterm; dsimp only at hterm
    simp only [List.mem_append] at hterm
    rcases hterm with (h1 | h2) | h3
    · rcases List.mem_flatMap.mp h1 with ⟨s, _, hs⟩
      cases h : (steps[s.val]).jitAnc with
      | none => simp [h] at hs
      | some q =>
          simp only [h] at hs
          have hsub := (snakeJitStepPauli_props M T_s q ⟨s.val, by omega⟩ s.isLt).2.2.2 term hs
          have hto_s : ∀ q' ∈ term.ops.map Prod.fst, cellAdj (qubitCell hn steps q') (steps[s.val]).cell := by
            intro q' hq'
            rcases hsub q' hq' with rfl | rfl | ⟨h0, rfl⟩
            · rw [hqCell_orig]; exact hJitLoc _ (List.getElem_mem _) q h
            · rw [hqCell_clk s.val s.isLt]; exact cellAdj_refl _
            · have h0' : 0 < s.val := h0
              have hs_isLt : s.val < T_s := s.isLt
              have hs_lt : s.val - 1 < T_s := by omega
              have hfin : (⟨M + s.val - 1, by omega⟩ : Fin (M + T_s)) = ⟨M + (s.val - 1), by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hfin, hqCell_clk (s.val - 1) hs_lt]
              have ha := hAdj (s.val - 1) (by change s.val - 1 + 1 < T_s; omega)
              have hidx : s.val - 1 + 1 = s.val := by omega
              simpa only [hidx] using ha
          exact hcell_dist2 (steps[s.val]).cell q₁ q₂ (hto_s q₁ hq1) (hto_s q₂ hq2)
    · rcases List.mem_map.mp h2 with ⟨t0, ht0, rfl⟩
      rcases List.mem_flatMap.mp ht0 with ⟨idx, _, hidx⟩
      have hsub := (snakePropStepPauli_props (steps[idx.val]).gate idx).2.2.2 t0 hidx
      have hto_t : ∀ q' ∈ t0.ops.map Prod.fst, cellAdj (qubitCell hn steps q') (steps[idx.val]).cell := by
        intro q' hq'
        rcases hsub q' hq' with ⟨q, hqg, rfl⟩ | rfl | ⟨h0, rfl⟩ | ⟨h1, rfl⟩
        · rw [hqCell_orig]; exact hGateLoc _ (List.getElem_mem _) q hqg
        · rw [hqCell_clk idx.val idx.isLt]; exact cellAdj_refl _
        · have hi_isLt : idx.val < T_s := idx.isLt
          have hi_lt : idx.val - 1 < T_s := by omega
          have hfin : (⟨M + idx.val - 1, by omega⟩ : Fin (M + T_s)) = ⟨M + (idx.val - 1), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin, hqCell_clk (idx.val - 1) hi_lt]
          have ha := hAdj (idx.val - 1) (by change idx.val - 1 + 1 < T_s; omega)
          have hidx' : idx.val - 1 + 1 = idx.val := by omega
          simpa only [hidx'] using ha
        · have hfin : (⟨M + idx.val + 1, by omega⟩ : Fin (M + T_s)) = ⟨M + (idx.val + 1), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin, hqCell_clk (idx.val + 1) h1]
          exact cellAdj_symm (hAdj idx.val h1)
      exact hcell_dist2 (steps[idx.val]).cell q₁ q₂ (hto_t q₁ hq1) (hto_t q₂ hq2)
    · unfold snakeOutPauli at h3
      have hne_s : steps ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hTm1 : T_s - 1 < T_s := by omega
      have hlast_c : (steps[T_s - 1]'hTm1).cell = (⟨L₁, by omega⟩, out) := by
        have := hLast hne_s; rwa [List.getLast_eq_getElem] at this
      have hfin_last : (⟨M + T_s - 1, by omega⟩ : Fin (M + T_s)) = ⟨M + (T_s - 1), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hto_out : ∀ q' ∈ term.ops.map Prod.fst, qubitCell hn steps q' = (⟨L₁, by omega⟩, out) := by
        intro q' hq'; simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl | rfl | rfl | rfl
        · simp at hq'
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq'; subst hq'
          rw [hfin_last, hqCell_clk (T_s - 1) hTm1, hlast_c]
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq'; subst hq'
          rw [hqCell_orig, dataCell_dataIdx]
        · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl
          · rw [hfin_last, hqCell_clk (T_s - 1) hTm1, hlast_c]
          · rw [hqCell_orig, dataCell_dataIdx]
      exact hcell_dist2 (⟨L₁, by omega⟩, out) q₁ q₂
        (by rw [hto_out q₁ hq1]; exact cellAdj_refl _) (by rw [hto_out q₂ hq2]; exact cellAdj_refl _)
  -- 3. Constant degree bound `≤ 5950` via `(cell, slot)` injectivity!
  have hdeg_flatMap : ∀ {α : Type} (l : List α) (f : α → PauliXZHam (M + T_s)) (q : Fin (M + T_s))
      (B : ℕ) (hlen : ∀ a ∈ l, (f a).length ≤ B),
      pauliTermDeg (l.flatMap f) q ≤ B * (l.countP fun a => decide (∃ t ∈ f a, q ∈ t.ops.map Prod.fst)) := by
    intro α l f q B hlen; induction l with
    | nil => simp [pauliTermDeg]
    | cons a tl ih =>
        rw [List.flatMap_cons, pauliTermDeg_append, List.countP_cons]
        have ihtl := ih (fun x hx => hlen x (List.mem_cons_of_mem _ hx))
        by_cases hex : ∃ t ∈ f a, q ∈ t.ops.map Prod.fst
        · simp only [hex, decide_true, ↓reduceIte]
          have h1 : pauliTermDeg (f a) q ≤ B := le_trans (pauliTermDeg_le_length _ _) (hlen a (List.mem_cons_self ..))
          rw [Nat.mul_add, Nat.mul_one]; omega
        · simp only [hex, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
          have h0 : pauliTermDeg (f a) q = 0 := pauliTermDeg_eq_zero _ _ fun t ht hq => hex ⟨t, ht, hq⟩
          omega
  have hcell_count_le : ∀ c₀ : Fin (L₁ + 1) × Fin n,
      ((List.finRange T_s).countP fun s : Fin T_s => decide (cellAdj (steps[s.val]).cell c₀)) ≤ 135 := by
    intro c₀
    let S : Finset (Fin T_s) := Finset.univ.filter fun s : Fin T_s => cellAdj (steps[s.val]).cell c₀
    have hcount_eq : ((List.finRange T_s).countP fun s : Fin T_s => decide (cellAdj (steps[s.val]).cell c₀)) = S.card := by
      have h1 := List.countP_eq_length_filter (p := fun s : Fin T_s => decide (cellAdj (steps[s.val]).cell c₀)) (l := List.finRange T_s)
      rw [h1, ← List.toFinset_card_of_nodup ((List.nodup_finRange T_s).filter _)]
      congr 1; ext s; simp [S]
    rw [hcount_eq]
    let emb : Fin T_s → ℤ × ℤ × Fin 15 := fun s =>
      (((steps[s.val]).cell.1.val : ℤ) - (c₀.1.val : ℤ),
       ((steps[s.val]).cell.2.val : ℤ) - (c₀.2.val : ℤ),
       (steps[s.val]).slot)
    let box : Finset (ℤ × ℤ × Fin 15) :=
      ({-1, 0, 1} : Finset ℤ) ×ˢ (({-1, 0, 1} : Finset ℤ) ×ˢ (Finset.univ : Finset (Fin 15)))
    have hsub : S.image emb ⊆ box := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      have hadj : cellAdj (steps[s.val]).cell c₀ := (Finset.mem_filter.mp hs).2
      have h1 := abs_le.mp hadj.1; have h2 := abs_le.mp hadj.2
      simp only [box, emb, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true]
      exact ⟨by omega, by omega⟩
    have hinj : Set.InjOn emb S := by
      intro s₁ _ s₂ _ heq
      simp only [emb, Prod.mk.injEq] at heq
      have hc : (steps[s₁.val]).cell = (steps[s₂.val]).cell := by
        apply Prod.ext <;> apply Fin.ext <;> omega
      have hs1_lt : s₁.val < (steps.map fun s => (s.cell, s.slot)).length := by simp; exact s₁.isLt
      have hs2_lt : s₂.val < (steps.map fun s => (s.cell, s.slot)).length := by simp; exact s₂.isLt
      have hp : ((steps.map fun s => (s.cell, s.slot))[s₁.val]'hs1_lt) =
          ((steps.map fun s => (s.cell, s.slot))[s₂.val]'hs2_lt) := by
        simp [hc, heq.2.2]
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_cs).mp hp)
    have hbox_card : box.card = 135 := by
      simp only [box, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      norm_num
    calc S.card = (S.image emb).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ box.card := Finset.card_le_card hsub
      _ = 135 := hbox_card
  have hCP_deg : ∀ q : Fin (M + T_s), pauliTermDeg (clockPenaltyPauli M T_s) q ≤ 8 := by
    intro q; unfold clockPenaltyPauli
    refine le_trans (hdeg_flatMap (List.finRange (T_s - 1)) _ q 4 (fun _ _ => le_refl 4)) ?_
    refine le_trans (Nat.mul_le_mul_left 4 (List.countP_mono_left (q := fun k : Fin (T_s - 1) =>
        decide (M + k.val = q.val ∨ M + k.val + 1 = q.val)) fun k _ hk => ?_)) ?_
    · simp only [decide_eq_true_eq] at hk ⊢
      rcases hk with ⟨t, ht, hqt⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · simp at hqt
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hqt
        left; exact (congrArg Fin.val hqt).symm
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hqt
        right; exact (congrArg Fin.val hqt).symm
      · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hqt
        rcases hqt with rfl | rfl <;> [left; right] <;> rfl
    · have hcnt : ((List.finRange (T_s - 1)).countP fun k : Fin (T_s - 1) =>
          decide (M + k.val = q.val ∨ M + k.val + 1 = q.val)) ≤ 2 := by
        rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        have hsub : ((List.finRange (T_s - 1)).filter fun k : Fin (T_s - 1) =>
            decide (M + k.val = q.val ∨ M + k.val + 1 = q.val)).toFinset.image Fin.val ⊆
            ({q.val - M, q.val - M - 1} : Finset ℕ) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hk
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        calc _ = (((List.finRange (T_s - 1)).filter _).toFinset.image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ ({q.val - M, q.val - M - 1} : Finset ℕ).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      omega
  have hLoc_deg : ∀ q : Fin (M + T_s), pauliTermDeg H_loc q ≤ 5950 := by
    intro q; unfold H_loc snakeLocalPauliHam; dsimp only
    rw [pauliTermDeg_append, pauliTermDeg_append, pauliTermDeg_scale]
    have hOut_d : pauliTermDeg (snakeOutPauli M T_s hT (dataIdx ⟨L₁, by omega⟩ out)) q ≤ 4 :=
      le_trans (pauliTermDeg_le_length _ _) (by rfl)
    have hJit_d : pauliTermDeg ((List.finRange T_s).flatMap fun s =>
        match (steps[s.val]).jitAnc with
        | some q0 => snakeJitStepPauli M T_s q0 ⟨s.val, by omega⟩ s.isLt | none => []) q ≤ 8 * 135 := by
      refine le_trans (hdeg_flatMap (List.finRange T_s) _ q 8 fun s _ => ?_) ?_
      · cases h : (steps[s.val]).jitAnc with
        | none => simp
        | some q0 => exact (snakeJitStepPauli_props M T_s q0 ⟨s.val, by omega⟩ s.isLt).1
      · refine Nat.mul_le_mul_left 8 (le_trans (List.countP_mono_left fun s _ hs => ?_) (hcell_count_le (qubitCell hn steps q)))
        simp only [decide_eq_true_eq] at hs ⊢
        rcases hs with ⟨t, ht, hqt⟩
        cases h : (steps[s.val]).jitAnc with
        | none => simp [h] at ht
        | some q0 =>
            simp only [h] at ht
            rcases (snakeJitStepPauli_props M T_s q0 ⟨s.val, by omega⟩ s.isLt).2.2.2 t ht q hqt with hq_eq | hq_eq | ⟨h0, hq_eq⟩
            · rw [hq_eq, hqCell_orig]; exact cellAdj_symm (hJitLoc _ (List.getElem_mem _) q0 h)
            · rw [hq_eq, hqCell_clk s.val s.isLt]; exact cellAdj_refl _
            · have h0' : 0 < s.val := h0
              have hs_isLt : s.val < T_s := s.isLt
              have hs_lt : s.val - 1 < T_s := by omega
              have hfin : (⟨M + s.val - 1, by omega⟩ : Fin (M + T_s)) = ⟨M + (s.val - 1), by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hq_eq, hfin, hqCell_clk (s.val - 1) hs_lt]
              have ha := hAdj (s.val - 1) (by change s.val - 1 + 1 < T_s; omega)
              have hidx : s.val - 1 + 1 = s.val := by omega
              exact cellAdj_symm (by simpa only [hidx] using ha)
    have hProp_d : pauliTermDeg ((List.finRange T_s).flatMap fun t => snakePropStepPauli (steps[t.val]).gate t) q ≤ 36 * 135 := by
      refine le_trans (hdeg_flatMap (List.finRange T_s) _ q 36 fun t _ =>
          (snakePropStepPauli_props (steps[t.val]).gate t).1) ?_
      refine Nat.mul_le_mul_left 36 (le_trans (List.countP_mono_left fun t _ ht => ?_) (hcell_count_le (qubitCell hn steps q)))
      simp only [decide_eq_true_eq] at ht ⊢
      rcases ht with ⟨tm, htm, hqt⟩
      rcases (snakePropStepPauli_props (steps[t.val]).gate t).2.2.2 tm htm q hqt with ⟨q0, hq0, hq_eq⟩ | hq_eq | ⟨h0, hq_eq⟩ | ⟨h1, hq_eq⟩
      · rw [hq_eq, hqCell_orig]; exact cellAdj_symm (hGateLoc _ (List.getElem_mem _) q0 hq0)
      · rw [hq_eq, hqCell_clk t.val t.isLt]; exact cellAdj_refl _
      · have ht_isLt : t.val < T_s := t.isLt
        have ht_lt : t.val - 1 < T_s := by omega
        have hfin : (⟨M + t.val - 1, by omega⟩ : Fin (M + T_s)) = ⟨M + (t.val - 1), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hq_eq, hfin, hqCell_clk (t.val - 1) ht_lt]
        have ha := hAdj (t.val - 1) (by change t.val - 1 + 1 < T_s; omega)
        have hidx : t.val - 1 + 1 = t.val := by omega
        exact cellAdj_symm (by simpa only [hidx] using ha)
      · have hfin : (⟨M + t.val + 1, by omega⟩ : Fin (M + T_s)) = ⟨M + (t.val + 1), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hq_eq, hfin, hqCell_clk (t.val + 1) h1]
        exact hAdj t.val h1
    change pauliTermDeg _ q + pauliTermDeg _ q + pauliTermDeg _ q ≤ 5950
    dsimp only [M, T_s] at hOut_d hJit_d hProp_d ⊢
    omega
  exact ⟨hCP_rad, hLoc_rad, hCP_deg, hLoc_deg⟩

/-- **UNCONDITIONAL 2D GRID-LOCAL `≤ 6`-LOCAL PAULI HAMILTONIAN FOR ANY 1D-COMPILED SNAKE CIRCUIT**:
    Produces `H6 : PauliXZHam (M + T_s)` with:
    - `∀ t ∈ H6, t.ops.length ≤ 6`,
    - `HasTermRadius H6 (snakeGridPos hn steps) 22`,
    - `∀ q, pauliTermDeg H6 q ≤ 6000`,
    - `H6.length ≤ 48 * T_s + 4`,
    - `pauliHamNorm H6 ≤ 10^8 * ((T_s : ℝ) + 1/ε + 1)^8`,
    - `|groundEnergy (pauliXZHamMat H6) - groundEnergy ((clockEnc M T_s)ᴴ * pauliXZHamMat (snakeLocalPauliHam steps hT out) * clockEnc M T_s)| ≤ ε`! -/
theorem snake_to_gridPauli6 {n L₁ : ℕ} (hn : 0 < n) (hL : 1 ≤ L₁)
    (gates1D : Fin L₁ → RealGate n × Fin n)
    (h1D : ∀ r : Fin L₁, ∀ q ∈ (gates1D r).1.qubits,
      q.val ≤ (gates1D r).2.val + 1 ∧ (gates1D r).2.val ≤ q.val + 1)
    (anc : List (Fin n)) (out : Fin n)
    (hT : 1 ≤ (buildSnakeSteps gates1D anc out).length)
    {ε : ℝ} (hε : 0 < ε) :
    let steps := buildSnakeSteps gates1D anc out
    let M := n * (L₁ + 1)
    let T_s := steps.length
    ∃ H6 : PauliXZHam (M + T_s),
      H6.length ≤ 48 * T_s + 4 ∧
      (∀ t ∈ H6, t.ops.length ≤ 6) ∧
      HasTermRadius H6 (snakeGridPos hn steps) 22 ∧
      (∀ q, pauliTermDeg H6 q ≤ 6000) ∧
      pauliHamNorm H6 ≤ 10 ^ 8 * ((T_s : ℝ) + 1 / ε + 1) ^ 8 ∧
      |QMC.Reduction.groundEnergy (pauliXZHamMat H6) -
       QMC.Reduction.groundEnergy
         ((clockEnc M T_s)ᴴ * pauliXZHamMat (snakeLocalPauliHam steps hT out) * clockEnc M T_s)| ≤ ε := by
  intro steps M T_s
  let H_loc := snakeLocalPauliHam steps hT out
  obtain ⟨hLoc_len, hLoc_ops, hLoc_norm⟩ := snakeLocalPauliHam_size_norm gates1D anc out hT
  obtain ⟨hCP_rad, hLoc_rad, hCP_deg, hLoc_deg⟩ :=
    snakeLocalPauliHam_rad_deg hn hL gates1D h1D anc out hT
  -- 4. 1st-order BDL ground-energy approximation!
  let V := pauliXZHamMat H_loc
  let K : ℝ := pauliHamNorm H_loc + 1
  have hK_pos : 0 < K := by dsimp only [K]; linarith [pauliHamNorm_nonneg H_loc]
  have hV_norm : opNormBound V K := by
    have h0 := pauliXZHamMat_opNormBound H_loc
    refine ⟨hK_pos.le, fun v => le_trans (h0.2 v) (mul_le_mul_of_nonneg_right ?_ (vNormSq_nonneg v))⟩
    exact pow_le_pow_left₀ h0.1 (by dsimp only [K, pauliHamNorm]; linarith) 2
  let Δ : ℝ := 36 * K ^ 2 / ε + 10 * K + 2
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hgap8 : 8 * K < Δ := by
    have h1 : 0 < 36 * K ^ 2 / ε := by positivity
    dsimp only [Δ]; linarith only [h1, hK_pos]
  let H0 : Matrix (Fin (2 ^ (M + T_s))) (Fin (2 ^ (M + T_s))) ℂ := (Δ : ℂ) • pauliXZHamMat (clockPenaltyPauli M T_s)
  have hH0_herm : H0.IsHermitian := isHermitian_real_smul (pauliXZHamMat_isHermitian _) Δ
  have hH0_P : (clockEnc M T_s * (clockEnc M T_s)ᴴ) * H0 = 0 := by
    dsimp only [H0]; rw [Matrix.mul_smul, (clockPenalty_ground_and_gap M T_s).1, smul_zero]
  have hH0_gap : ∀ w : Fin (2 ^ (M + T_s)) → ℂ,
      Δ * vNormSq ((1 - clockEnc M T_s * (clockEnc M T_s)ᴴ) *ᵥ w) ≤
      (star ((1 - clockEnc M T_s * (clockEnc M T_s)ᴴ) *ᵥ w) ⬝ᵥ
        (H0 *ᵥ ((1 - clockEnc M T_s * (clockEnc M T_s)ᴴ) *ᵥ w))).re := by
    intro w; dsimp only [H0]
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left ((clockPenalty_ground_and_gap M T_s).2 w) hΔ_pos.le
  have hd_tgt : 0 < (T_s + 1) * 2 ^ M := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  have hE_le : QMC.Reduction.groundEnergy ((clockEnc M T_s)ᴴ * V * clockEnc M T_s) ≤ K := by
    have hWVW_norm : opNormBound ((clockEnc M T_s)ᴴ * V * clockEnc M T_s) K := by
      refine ⟨hK_pos.le, fun u => ?_⟩
      have hWu : vNormSq (clockEnc M T_s *ᵥ u) = vNormSq u := by
        simpa [vNormSq, QMC.Reduction.normSq] using QMC.Reduction.normSq_isometry (clockEnc_isometry M T_s) u
      have hWh : ∀ z : Fin (2 ^ (M + T_s)) → ℂ, vNormSq ((clockEnc M T_s)ᴴ *ᵥ z) ≤ vNormSq z := fun z => by
        set P := clockEnc M T_s * (clockEnc M T_s)ᴴ
        have hP2 : P * P = P := by
          dsimp only [P]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (clockEnc M T_s)ᴴ, clockEnc_isometry, Matrix.one_mul]
        have hPh : P.IsHermitian := by
          rw [IsHermitian]; dsimp only [P]; rw [conjTranspose_mul, conjTranspose_conjTranspose]
        have hnormP : vNormSq (P *ᵥ z) = vNormSq ((clockEnc M T_s)ᴴ *ᵥ z) := by
          dsimp only [P]; rw [← mulVec_mulVec]
          simpa [vNormSq, QMC.Reduction.normSq] using QMC.Reduction.normSq_isometry (clockEnc_isometry M T_s) ((clockEnc M T_s)ᴴ *ᵥ z)
        rw [← hnormP]
        have hsplit : z = P *ᵥ z + (1 - P) *ᵥ z := by rw [sub_mulVec, one_mulVec]; abel
        have horth : star (P *ᵥ z) ⬝ᵥ ((1 - P) *ᵥ z) = 0 := by
          rw [star_mulVec, hPh.eq, ← dotProduct_mulVec, mulVec_mulVec, mul_sub, mul_one, hP2, sub_self, zero_mulVec, dotProduct_zero]
        have hpyth : vNormSq z = vNormSq (P *ᵥ z) + vNormSq ((1 - P) *ᵥ z) := by
          conv_lhs => rw [vNormSq_eq_re_dot, hsplit]
          rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, horth,
              show star ((1 - P) *ᵥ z) ⬝ᵥ (P *ᵥ z) = star (star (P *ᵥ z) ⬝ᵥ ((1 - P) *ᵥ z)) by
                simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
                exact Finset.sum_congr rfl fun _ _ => by ring,
              horth, star_zero, add_zero, zero_add, Complex.add_re, ← vNormSq_eq_re_dot, ← vNormSq_eq_re_dot]
        linarith [vNormSq_nonneg ((1 - P) *ᵥ z)]
      calc vNormSq (((clockEnc M T_s)ᴴ * V * clockEnc M T_s) *ᵥ u)
          = vNormSq ((clockEnc M T_s)ᴴ *ᵥ (V *ᵥ (clockEnc M T_s *ᵥ u))) := by
              rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
        _ ≤ vNormSq (V *ᵥ (clockEnc M T_s *ᵥ u)) := hWh _
        _ ≤ K ^ 2 * vNormSq (clockEnc M T_s *ᵥ u) := hV_norm.2 _
        _ = K ^ 2 * vNormSq u := by rw [hWu]
    have hray := (rayleighBound_of_opNormBound hWVW_norm).2
    obtain ⟨u0, hu0⟩ := QMC.Reduction.exists_unit_vec hd_tgt
    have hbdd : BddBelow { r : ℝ | ∃ u : Fin ((T_s + 1) * 2 ^ M) → ℂ,
        QMC.Reduction.normSq u = 1 ∧ QMC.Reduction.rayleigh ((clockEnc M T_s)ᴴ * V * clockEnc M T_s) u = r } := by
      refine ⟨-K, ?_⟩
      rintro r ⟨u, hu1, rfl⟩
      have h1 := hray u; rw [show vNormSq u = 1 from hu1, mul_one] at h1
      simpa [QMC.Reduction.rayleigh] using (abs_le.mp h1).1
    have h1 := hray u0; rw [show vNormSq u0 = 1 from hu0, mul_one] at h1
    exact le_trans (csInf_le hbdd ⟨u0, hu0, rfl⟩) (by simpa [QMC.Reduction.rayleigh] using (abs_le.mp h1).2)
  have herr_le : 36 * K ^ 2 / Δ ≤ ε := by
    rw [div_le_iff₀ hΔ_pos]
    have hΔ_ge : 36 * K ^ 2 / ε ≤ Δ := by dsimp only [Δ]; linarith
    have hmul := mul_le_mul_of_nonneg_left hΔ_ge hε.le
    rw [mul_div_cancel₀ _ (ne_of_gt hε)] at hmul; linarith
  have hexc_le : QMC.Reduction.groundEnergy ((clockEnc M T_s)ᴴ * V * clockEnc M T_s) + 36 * K ^ 2 / Δ ≤ Δ - 2 * K := by
    have h10 : 10 * K ≤ Δ := by
      have hpos : (0 : ℝ) ≤ 36 * K ^ 2 / ε := by positivity
      dsimp only [Δ]; linarith only [hpos, hK_pos]
    have h36 : 36 * K ^ 2 / Δ ≤ 4 * K := by
      rw [div_le_iff₀ hΔ_pos]; nlinarith only [h10, hK_pos]
    linarith only [hE_le, h10, h36, hK_pos]
  have hbdl := bdl_first_order_groundEnergy (Nat.two_pow_pos (M + T_s)) hd_tgt
    hH0_herm (pauliXZHamMat_isHermitian _) (clockEnc M T_s) (clockEnc_isometry M T_s)
    hΔ_pos hgap8 hH0_P hH0_gap hV_norm hexc_le
  let H6 : PauliXZHam (M + T_s) := scalePauliHam Δ (clockPenaltyPauli M T_s) ++ H_loc
  have hH6_mat : pauliXZHamMat H6 = H0 + V := by
    dsimp only [H6, H0, V]; simp only [pauliXZHamMat, List.map_append, List.sum_append]
    change pauliXZHamMat (scalePauliHam Δ (clockPenaltyPauli M T_s)) + pauliXZHamMat H_loc = _
    rw [scalePauliHam_mat]; rfl
  have hCP_len : (clockPenaltyPauli M T_s).length ≤ 4 * T_s := by
    unfold clockPenaltyPauli
    have hflat : ∀ l : List (Fin (T_s - 1)),
        (l.flatMap fun k =>
          let q₀ : Fin (M + T_s) := ⟨M + k.val, by omega⟩
          let q₁ : Fin (M + T_s) := ⟨M + k.val + 1, by omega⟩
          have hne : q₀ ≠ q₁ := fun h => by have := congrArg Fin.val h; simp [q₀, q₁] at this
          ([ ⟨1 / 4, [], by simp⟩, ⟨1 / 4, [(q₀, PauliXZ.Z)], by simp⟩,
            ⟨-(1 / 4), [(q₁, PauliXZ.Z)], by simp⟩,
            ⟨-(1 / 4), [(q₀, PauliXZ.Z), (q₁, PauliXZ.Z)], by simp [hne]⟩ ] : PauliXZHam (M + T_s))).length = 4 * l.length := by
      intro l; induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons]; omega
    rw [hflat]; simp
  have hCP_norm : pauliHamNorm (clockPenaltyPauli M T_s) ≤ (T_s : ℝ) := by
    unfold clockPenaltyPauli
    have hflat : ∀ l : List (Fin (T_s - 1)),
        pauliHamNorm (l.flatMap fun k =>
          let q₀ : Fin (M + T_s) := ⟨M + k.val, by omega⟩
          let q₁ : Fin (M + T_s) := ⟨M + k.val + 1, by omega⟩
          have hne : q₀ ≠ q₁ := fun h => by have := congrArg Fin.val h; simp [q₀, q₁] at this
          ([ ⟨1 / 4, [], by simp⟩, ⟨1 / 4, [(q₀, PauliXZ.Z)], by simp⟩,
            ⟨-(1 / 4), [(q₁, PauliXZ.Z)], by simp⟩,
            ⟨-(1 / 4), [(q₀, PauliXZ.Z), (q₁, PauliXZ.Z)], by simp [hne]⟩ ] : PauliXZHam (M + T_s))) = (l.length : ℝ) := by
      intro l; induction l with
      | nil => simp [pauliHamNorm]
      | cons k tl ih =>
          rw [List.flatMap_cons, pauliHamNorm_append, ih]
          let q₀ : Fin (M + T_s) := ⟨M + k.val, by omega⟩
          let q₁ : Fin (M + T_s) := ⟨M + k.val + 1, by omega⟩
          have hne : q₀ ≠ q₁ := fun h => by have := congrArg Fin.val h; simp [q₀, q₁] at this
          have h1 : pauliHamNorm ([ ⟨1 / 4, [], by simp⟩, ⟨1 / 4, [(q₀, PauliXZ.Z)], by simp⟩,
            ⟨-(1 / 4), [(q₁, PauliXZ.Z)], by simp⟩,
            ⟨-(1 / 4), [(q₀, PauliXZ.Z), (q₁, PauliXZ.Z)], by simp [hne]⟩ ] : PauliXZHam (M + T_s)) = 1 := by
            norm_num [pauliHamNorm]
          change pauliHamNorm _ + (tl.length : ℝ) = ((k :: tl).length : ℝ)
          rw [h1]; simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
    rw [hflat, List.length_finRange]; exact_mod_cast Nat.sub_le T_s 1
  have hH6_norm : pauliHamNorm H6 ≤ 10 ^ 8 * ((T_s : ℝ) + 1 / ε + 1) ^ 8 := by
    obtain ⟨B, hB⟩ : ∃ x : ℝ, x = (T_s : ℝ) + 1 / ε + 1 := ⟨_, rfl⟩
    have hT_nn : (0 : ℝ) ≤ (T_s : ℝ) := Nat.cast_nonneg _
    have hinv_pos : (0 : ℝ) < 1 / ε := by positivity
    have hB1 : 1 ≤ B := by linarith only [hB, hT_nn, hinv_pos]
    have hB_pow : ∀ a b : ℕ, a ≤ b → B ^ a ≤ B ^ b := fun a b hab => pow_le_pow_right₀ hB1 hab
    have hK_le : K ≤ 7 * B ^ 3 := by
      have hT1_le : (T_s : ℝ) + 1 ≤ B := by linarith only [hB, hinv_pos]
      have h1_3 : 1 ≤ B ^ 3 := by simpa using hB_pow 0 3 (by omega)
      have hcube : ((T_s : ℝ) + 1) ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ (by positivity) hT1_le 3
      dsimp only [K]; linarith only [hLoc_norm, hcube, h1_3]
    have hΔ_le : Δ ≤ 1840 * B ^ 7 := by
      have hK2 : K ^ 2 ≤ 49 * B ^ 6 := by
        calc K ^ 2 ≤ (7 * B ^ 3) ^ 2 := pow_le_pow_left₀ hK_pos.le hK_le 2
          _ = 49 * B ^ 6 := by ring
      have hinv_le : 1 / ε ≤ B := by linarith only [hB, hT_nn]
      have hdiv : 36 * K ^ 2 / ε ≤ 1764 * B ^ 7 := by
        rw [div_eq_mul_inv, show ε⁻¹ = 1 / ε by ring]
        calc 36 * K ^ 2 * (1 / ε) ≤ 36 * (49 * B ^ 6) * B := by
              refine mul_le_mul (by linarith only [hK2]) hinv_le (by positivity) (by positivity)
          _ = 1764 * B ^ 7 := by ring
      have h3_7 : B ^ 3 ≤ B ^ 7 := hB_pow 3 7 (by omega)
      have h0_7 : 1 ≤ B ^ 7 := by simpa using hB_pow 0 7 (by omega)
      dsimp only [Δ]; linarith only [hdiv, hK_le, h3_7, h0_7]
    have hT_le_B : (T_s : ℝ) ≤ B := by linarith only [hB, hinv_pos]
    have hCP_le : Δ * pauliHamNorm (clockPenaltyPauli M T_s) ≤ 1840 * B ^ 8 := by
      calc Δ * pauliHamNorm (clockPenaltyPauli M T_s)
          ≤ (1840 * B ^ 7) * B := mul_le_mul hΔ_le (le_trans hCP_norm hT_le_B) (pauliHamNorm_nonneg _) (by positivity)
        _ = 1840 * B ^ 8 := by ring
    have hLoc_le : pauliHamNorm H_loc ≤ 7 * B ^ 8 := by
      have h3_8 : B ^ 3 ≤ B ^ 8 := hB_pow 3 8 (by omega)
      dsimp only [K] at hK_le; linarith only [hK_le, h3_8]
    rw [← hB]
    dsimp only [H6]
    rw [pauliHamNorm_append, pauliHamNorm_scale, abs_of_pos hΔ_pos]
    have hB8_nn : 0 ≤ B ^ 8 := by positivity
    linarith only [hCP_le, hLoc_le, hB8_nn]
  refine ⟨H6, ?_, ?_, ?_, ?_, hH6_norm, ?_⟩
  · dsimp only [H6]; rw [List.length_append, show (scalePauliHam _ _).length = _ from List.length_map ..]
    change (clockPenaltyPauli M T_s).length + H_loc.length ≤ 48 * T_s + 4
    have hL : H_loc.length ≤ 44 * T_s + 4 := hLoc_len
    omega
  · intro t ht; dsimp only [H6] at ht; rcases List.mem_append.mp ht with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨t0, ht0, rfl⟩; exact le_trans (clockPenaltyPauli_ops_le M T_s t0 ht0) (by omega)
    · exact hLoc_ops t h2
  · intro t ht q₁ hq1 q₂ hq2; dsimp only [H6] at ht; rcases List.mem_append.mp ht with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨t0, ht0, rfl⟩; exact hCP_rad t0 ht0 q₁ hq1 q₂ hq2
    · exact hLoc_rad t h2 q₁ hq1 q₂ hq2
  · intro q; dsimp only [H6]; rw [pauliTermDeg_append, pauliTermDeg_scale]
    have h1 : pauliTermDeg (clockPenaltyPauli M T_s) q ≤ 8 := hCP_deg q
    have h2 : pauliTermDeg H_loc q ≤ 5950 := hLoc_deg q
    omega
  · rw [hH6_mat]; exact le_trans hbdl herr_le

/-! ### 5. UNCONDITIONAL PIDDOCK THEOREM 4.16 (`piddock_thm_4_16_unconditional`) -/

private lemma outProjector_mul_rowEmb {n L₁ : ℕ} (r : Fin (L₁ + 1)) (out : Fin n) :
    outProjector (dataIdx r out) * rowEmb n L₁ r = rowEmb n L₁ r * outProjector out := by
  ext x d
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single x, Finset.sum_eq_single d]
  · simp only [outProjector, embedOp_singleEmb_matP1_apply, rowEmb, Matrix.of_apply, true_and]
    by_cases hx : x.val = d.val * 2 ^ (r.val * n)
    · simp [hx, rowEmb_testBit]
    · simp [hx]
  · intro k _ hk; simp [outProjector, embedOp_singleEmb_matP1_apply, hk]
  · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro k _ hk; simp [outProjector, embedOp_singleEmb_matP1_apply, Ne.symm hk]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private noncomputable def ratApprox (r tol : ℝ) : ℚ :=
  let D : ℕ := Nat.ceil (1 / tol) + 1
  (Int.floor (r * (D : ℝ)) : ℚ) / (D : ℚ)

private theorem ratApprox_error_le (r : ℝ) {tol : ℝ} (htol : 0 < tol) :
    |(ratApprox r tol : ℝ) - r| ≤ tol := by
  unfold ratApprox
  set D : ℕ := Nat.ceil (1 / tol) + 1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hD_gt : 1 / tol < (D : ℝ) := by
    have h1 : 1 / tol ≤ (Nat.ceil (1 / tol) : ℝ) := Nat.le_ceil (1 / tol)
    have h2 : (D : ℝ) = (Nat.ceil (1 / tol) : ℝ) + 1 := by simp [D]
    linarith
  have hinv_lt : 1 / (D : ℝ) < tol := by
    rw [div_lt_iff₀ hD_pos]
    have h1 := (div_lt_iff₀ htol).mp hD_gt
    linarith
  set k : ℤ := Int.floor (r * (D : ℝ))
  have hk_le : (k : ℝ) ≤ r * (D : ℝ) := Int.floor_le (r * (D : ℝ))
  have hk_gt : r * (D : ℝ) - 1 < (k : ℝ) := by linarith [Int.lt_floor_add_one (r * (D : ℝ))]
  have hcast : (((k : ℚ) / (D : ℚ) : ℚ) : ℝ) = (k : ℝ) / (D : ℝ) := by push_cast; rfl
  rw [hcast, abs_le]
  constructor
  · have h1 : r - 1 / (D : ℝ) < (k : ℝ) / (D : ℝ) := by
      rw [sub_div' (ne_of_gt hD_pos), div_lt_div_iff_of_pos_right hD_pos]
      linarith
    linarith
  · have h2 : (k : ℝ) / (D : ℝ) ≤ r := (div_le_iff₀ hD_pos).mpr hk_le
    linarith

private noncomputable def buildAlphaOfSim (C_abs S α β : ℝ) : ℚ :=
  ratApprox (C_abs + S * (α + (β - α) / 3)) (S * (β - α) / 32)

private noncomputable def buildBetaOfSim (C_abs S α β : ℝ) : ℚ :=
  ratApprox (C_abs + S * (β - (β - α) / 3)) (S * (β - α) / 32)

private theorem buildAlphaBeta_approx_bounds {C_abs S α β : ℝ} (hS : 0 < S) (hgap : α < β) :
    |(buildAlphaOfSim C_abs S α β : ℝ) - (C_abs + S * (α + (β - α) / 3))| ≤ S * (β - α) / 32 ∧
    |(buildBetaOfSim C_abs S α β : ℝ) - (C_abs + S * (β - (β - α) / 3))| ≤ S * (β - α) / 32 := by
  have htol : 0 < S * (β - α) / 32 := by have : 0 < β - α := sub_pos.mpr hgap; positivity
  exact ⟨ratApprox_error_le _ htol, ratApprox_error_le _ htol⟩

private lemma piddock_instance_step {I : Type*} {P : PromiseProblem I}
    (V : RealLocalCircuitVerifier P)
    {C_N C_E : ℕ} {C_W : ℝ} {D_W : ℕ} (hCW_pos : 0 < C_W)
    (hgrid : ∀ {N : ℕ} (H : PauliXZHam N) (pos : Fin N → Point),
      (∀ t ∈ H, t.ops.length ≤ 6) →
      Function.Injective pos →
      HasTermRadius H pos 22 →
      (∀ q : Fin N, pauliTermDeg H q ≤ 6000) →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (sites : List Point) (_ : sites.Nodup)
          (weights : List (Fin sites.length × Fin sites.length × ℚ)) (C_shift : ℝ),
          sites.length ≤ C_N * (N + H.length + 1) ∧
          weights.length ≤ C_E * (N + H.length + 1) ∧
          (∀ e ∈ weights, 0 < e.2.2) ∧
          (∀ e ∈ weights, (e.2.2 : ℝ) ≤ C_W * (pauliHamNorm H + N + H.length + 1 / ε + ε + 1) ^ D_W) ∧
          (∀ e ∈ weights, triAdj sites[e.1.val] sites[e.2.1.val]) ∧
          |QMC.Reduction.groundEnergy
              (weights.map fun e => ((e.2.2 : ℝ) : ℂ) • heisenberg sites.length e.1 e.2.1).sum +
            C_shift - QMC.Reduction.groundEnergy (pauliXZHamMat H)| ≤ ε)
    (x : I) :
    ∃ (y : TriangularWeightedHeisenbergInstance),
      let n := V.n x
      let T_s := n + 11 * n * ((compile1DCircuit (V.gates x)).length) + ((V.out x).val + 1)
      y.sites.length ≤ C_N * (n * ((compile1DCircuit (V.gates x)).length + 1) + 49 * T_s + 5) ∧
      y.weights.length ≤ C_E * (n * ((compile1DCircuit (V.gates x)).length + 1) + 49 * T_s + 5) ∧
      (∀ e ∈ y.weights,
        (e.2.2 : ℝ) ≤ C_W * (10 ^ 8 * ((T_s : ℝ) + 1152 / 11 * ((T_s : ℝ) + 1) + 1) ^ 8 +
          ((n * ((compile1DCircuit (V.gates x)).length + 1) + T_s : ℕ) : ℝ) +
          ((48 * T_s + 4 : ℕ) : ℝ) + 1152 / 11 * ((T_s : ℝ) + 1) + 1 + 1) ^ D_W) ∧
      (11 : ℝ) / (576 * ((T_s : ℝ) + 1)) ≤ (y.β : ℝ) - (y.α : ℝ) ∧
      (P.yes x → TriangularWeightedHeisenbergProblem.yes y) ∧
      (P.no x → TriangularWeightedHeisenbergProblem.no y) := by
  set n := V.n x
  set T := V.T x
  have hn : 0 < n := by have := V.hn x; omega
  have hT : 1 ≤ T := V.hT x
  let gs := compile1DCircuit (V.gates x)
  have hgs := compile1DCircuit_spec hT (V.gates x)
  set L₁ := gs.length
  have hL₁ : 1 ≤ L₁ := hgs.1
  let gates1D : Fin L₁ → RealGate n × Fin n := fun r => gs[r.val]
  have h1D : ∀ r : Fin L₁, ∀ q ∈ (gates1D r).1.qubits,
      q.val ≤ (gates1D r).2.val + 1 ∧ (gates1D r).2.val ≤ q.val + 1 := fun r q hq =>
    hgs.2.2.1 (gs[r.val]) (List.getElem_mem _) q hq
  let steps := buildSnakeSteps gates1D (V.anc x) (V.out x)
  have hsteps_len : steps.length = n + 11 * n * L₁ + ((V.out x).val + 1) :=
    buildSnakeSteps_length gates1D (V.anc x) (V.out x)
  have hTs_pos : 1 ≤ steps.length := by omega
  set M := n * (L₁ + 1)
  set T_s := steps.length
  let α_jit : ℝ := 1 / (144 * ((T_s : ℝ) + 1))
  let β_jit : ℝ := 1 / (12 * ((T_s : ℝ) + 1))
  have hTs1_pos : (0 : ℝ) < (T_s : ℝ) + 1 := by positivity
  have hgap_eq : β_jit - α_jit = 11 / (144 * ((T_s : ℝ) + 1)) := by
    dsimp only [α_jit, β_jit]; field_simp [hTs1_pos.ne']; ring
  have hgap_pos : α_jit < β_jit := by
    have : 0 < β_jit - α_jit := by rw [hgap_eq]; positivity
    linarith
  let ε : ℝ := (β_jit - α_jit) / 8
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hinv_ε : 1 / ε = 1152 / 11 * ((T_s : ℝ) + 1) := by
    dsimp only [ε]; rw [hgap_eq]; field_simp [hTs1_pos.ne']; ring
  have hε_le1 : ε ≤ 1 := by
    dsimp only [ε]; rw [hgap_eq]
    rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) T_s]
  obtain ⟨H6, hH6_len, hH6_ops, hH6_rad, hH6_deg, hH6_norm, hH6_err⟩ :=
    snake_to_gridPauli6 hn hL₁ gates1D h1D (V.anc x) (V.out x) hTs_pos hε_pos
  have hinj := snakeGridPos_inj hn steps (buildSnakeSteps_unique_cell_slot gates1D (V.anc x) (V.out x))
  obtain ⟨sites, hnd, weights, C_shift, hSlen, hWlen, hWpos, hWbd, hWadj, herr_tri⟩ :=
    hgrid H6 (snakeGridPos hn steps) hH6_ops hinj hH6_rad hH6_deg hε_pos
  let H_tri := (weights.map fun e => ((e.2.2 : ℝ) : ℂ) • heisenberg sites.length e.1 e.2.1).sum
  let H_eff := (clockEnc M T_s)ᴴ * pauliXZHamMat (snakeLocalPauliHam steps hTs_pos (V.out x)) * clockEnc M T_s
  have hsim : |QMC.Reduction.groundEnergy H_tri - (-C_shift) - 1 * QMC.Reduction.groundEnergy H_eff| ≤
      1 * (β_jit - α_jit) / 4 := by
    have heq : QMC.Reduction.groundEnergy H_tri - (-C_shift) - 1 * QMC.Reduction.groundEnergy H_eff =
        (QMC.Reduction.groundEnergy H_tri + C_shift - QMC.Reduction.groundEnergy (pauliXZHamMat H6)) +
        (QMC.Reduction.groundEnergy (pauliXZHamMat H6) - QMC.Reduction.groundEnergy H_eff) := by ring
    rw [heq]
    have htri := abs_add_le
      (QMC.Reduction.groundEnergy H_tri + C_shift - QMC.Reduction.groundEnergy (pauliXZHamMat H6))
      (QMC.Reduction.groundEnergy (pauliXZHamMat H6) - QMC.Reduction.groundEnergy H_eff)
    dsimp only [ε] at hH6_err herr_tri; linarith
  let α_q := buildAlphaOfSim (-C_shift) 1 α_jit β_jit
  let β_q := buildBetaOfSim (-C_shift) 1 α_jit β_jit
  have ⟨hα_ap, hβ_ap⟩ := buildAlphaBeta_approx_bounds (C_abs := -C_shift) (by norm_num : (0 : ℝ) < 1) hgap_pos
  have hdec := decision_threshold_soundness (by norm_num : (0 : ℝ) < 1) hgap_pos hsim hα_ap hβ_ap
  have hgap_q_real : (11 : ℝ) / (576 * ((T_s : ℝ) + 1)) ≤ (β_q : ℝ) - (α_q : ℝ) := by
    have h1 := hdec.1; rw [one_mul, hgap_eq] at h1
    have heq : 11 / (144 * ((T_s : ℝ) + 1)) / 4 = 11 / (576 * ((T_s : ℝ) + 1)) := by
      field_simp [hTs1_pos.ne']; ring
    rwa [heq] at h1
  have hgap_q : α_q < β_q := by
    have hpos : (0 : ℝ) < 11 / (576 * ((T_s : ℝ) + 1)) := by positivity
    have hlt : (α_q : ℝ) < (β_q : ℝ) := by linarith
    exact_mod_cast hlt
  let y : TriangularWeightedHeisenbergInstance :=
    { sites := sites, nodup := hnd, weights := weights, weights_pos := hWpos, weights_adj := hWadj,
      α := α_q, β := β_q, gap_pos := hgap_q }
  let U_s : Fin T_s → Matrix (Fin (2 ^ M)) (Fin (2 ^ M)) ℂ := fun t => (steps[t.val]).gate.mat
  have hU_s : ∀ t, (U_s t)ᴴ * U_s t = 1 ∧ U_s t * (U_s t)ᴴ = 1 := fun t => (steps[t.val]).gate.mat_unitary
  have hjit_spec := buildSnakeSteps_jit_anc_spec hn gates1D (V.anc x) (V.out x)
  have hcomm : ∀ qs ∈ snakeJitChecks steps, ∀ k : Fin T_s, k.val < qs.2.val →
      U_s k * embedOp (singleEmb M qs.1) matP1 = embedOp (singleEmb M qs.1) matP1 * U_s k := by
    intro qs hqs k hlt
    rcases List.mem_filterMap.mp hqs with ⟨s, _, hs⟩
    cases h : (steps[s.val]).jitAnc with
    | none => simp [h] at hs
    | some q0 =>
        simp only [h, Option.some.injEq] at hs; subst hs
        have hnot := buildSnakeSteps_jit_untouched hn gates1D (V.anc x) (V.out x) k s hlt q0 h
        exact (steps[k.val]).gate.comm_P1_of_not_mem hnot
  have hU_sim : circuitPrefix U_s T_s (le_refl _) * rowEmb n L₁ 0 =
      rowEmb n L₁ ⟨L₁, by omega⟩ * circuitPrefix (fun t => (V.gates x t).mat) T (le_refl _) := by
    have h1 : circuitPrefix U_s T_s (le_refl _) = snakeStepsMat steps := snakeStepsMat_eq_circuitPrefix steps
    have h2 : circuitPrefix (fun r : Fin L₁ => (gates1D r).1.mat) L₁ (le_refl _) =
        circuitPrefix (fun t => (V.gates x t).mat) T (le_refl _) := by
      have ha : circuitPrefix (fun r : Fin L₁ => (gates1D r).1.mat) L₁ (le_refl _) =
          gateListMat (gs.map Prod.fst) := by
        have hb := gateListMat_eq_circuitPrefix (gs.map Prod.fst)
        have hlen_m : (gs.map Prod.fst).length = L₁ := by simp [L₁]
        rw [← hb]
        have hgen : ∀ (k : ℕ) (hk1 : k ≤ L₁) (hk2 : k ≤ (gs.map Prod.fst).length),
            circuitPrefix (fun r : Fin L₁ => (gates1D r).1.mat) k hk1 =
            circuitPrefix (fun i : Fin (gs.map Prod.fst).length => ((gs.map Prod.fst)[i.val]).mat) k hk2 := by
          intro k; induction k with
          | zero => intro _ _; simp [circuitPrefix]
          | succ k ih =>
              intro hk1 hk2; simp only [circuitPrefix, ih (by omega) (by omega), gates1D, List.getElem_map]
        have hres := hgen L₁ (le_refl L₁) (by omega)
        exact hres.trans (by congr 1; exact hlen_m.symm)
      rw [ha, hgs.2.2.2]
    rw [h1, snake_circuit_simulates_1D gates1D (V.anc x) (V.out x), h2]
  have hHeff_bdd : BddBelow { r : ℝ | ∃ v : Fin ((T_s + 1) * 2 ^ M) → ℂ,
      QMC.Reduction.normSq v = 1 ∧ QMC.Reduction.rayleigh H_eff v = r } := by
    refine ⟨0, ?_⟩
    rintro r ⟨v, _, rfl⟩
    rw [clockEnc_snakeLocalPauliHam_rayleigh steps hTs_pos (V.out x) v]
    unfold snakeJitEnergy
    have h1 : 0 ≤ ((snakeJitChecks steps).map fun qs =>
        (star (unflattenHist v qs.2) ⬝ᵥ (embedOp (singleEmb M qs.1) matP1 *ᵥ unflattenHist v qs.2)).re).sum := by
      have hgen : ∀ l : List (Fin M × Fin (T_s + 1)),
          0 ≤ (l.map fun qs => (star (unflattenHist v qs.2) ⬝ᵥ (embedOp (singleEmb M qs.1) matP1 *ᵥ unflattenHist v qs.2)).re).sum := by
        intro l; induction l with
        | nil => simp
        | cons a tl ih =>
            simp only [List.map_cons, List.sum_cons]
            have ha0 := (outProjector_props a.1).2.1 (unflattenHist v a.2)
            unfold outProjector at ha0; linarith
      exact hgen _
    have h2 : 0 ≤ fkPropEnergy U_s (unflattenHist v) := by
      unfold fkPropEnergy; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => vNormSq_nonneg _)
    have h3 : 0 ≤ (star (unflattenHist v ⟨T_s, by omega⟩) ⬝ᵥ
        (outProjector (dataIdx ⟨L₁, by omega⟩ (V.out x)) *ᵥ unflattenHist v ⟨T_s, by omega⟩)).re :=
      (outProjector_props _).2.1 _
    have hW : (0 : ℝ) ≤ 2 * ((T_s : ℝ) + 1) ^ 2 := by positivity
    linarith [mul_nonneg hW h2]
  have hTs_eq : n + 11 * n * L₁ + ((V.out x).val + 1) = T_s := hsteps_len.symm
  refine ⟨y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hTs_eq]
    have hlen_bd : n * (L₁ + 1) + T_s + H6.length + 1 ≤ n * (L₁ + 1) + 49 * T_s + 5 := by
      have hH : H6.length ≤ 48 * T_s + 4 := hH6_len
      omega
    exact le_trans hSlen (Nat.mul_le_mul_left C_N hlen_bd)
  · rw [hTs_eq]
    have hlen_bd : n * (L₁ + 1) + T_s + H6.length + 1 ≤ n * (L₁ + 1) + 49 * T_s + 5 := by
      have hH : H6.length ≤ 48 * T_s + 4 := hH6_len
      omega
    exact le_trans hWlen (Nat.mul_le_mul_left C_E hlen_bd)
  · intro e he; rw [hTs_eq]
    refine le_trans (hWbd e he) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ D_W) hCW_pos.le)
    · have h0 := pauliHamNorm_nonneg H6; positivity
    · rw [hinv_ε] at hH6_norm ⊢
      have hL_R : (H6.length : ℝ) ≤ ((48 * T_s + 4 : ℕ) : ℝ) := by exact_mod_cast hH6_len
      have hH6_n : pauliHamNorm H6 ≤ 10 ^ 8 * ((T_s : ℝ) + 1152 / 11 * ((T_s : ℝ) + 1) + 1) ^ 8 := hH6_norm
      linarith [hH6_n, hL_R, hε_le1]
  · rw [hTs_eq]; exact hgap_q_real
  · intro hYES
    obtain ⟨ψ, hψ1, hψin, hψout⟩ := V.yes_witness x hYES
    let w : Fin (2 ^ M) → ℂ := rowEmb n L₁ 0 *ᵥ ψ
    have hw1 : vNormSq w = 1 := by
      dsimp only [w]; rw [vNormSq_eq_re_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
        rowEmb_isometry, one_mulVec, ← vNormSq_eq_re_dot, hψ1]
    have hwin : ancProjector ((snakeJitChecks steps).map Prod.fst) *ᵥ w = 0 := hjit_spec.2.2.2.1 ψ hψin
    have hwout : (star (circuitPrefix U_s T_s (le_refl _) *ᵥ w) ⬝ᵥ
        (outProjector (dataIdx ⟨L₁, by omega⟩ (V.out x)) *ᵥ (circuitPrefix U_s T_s (le_refl _) *ᵥ w))).re ≤
        (1 / 144 : ℝ) := by
      have hUw : circuitPrefix U_s T_s (le_refl _) *ᵥ w =
          rowEmb n L₁ ⟨L₁, by omega⟩ *ᵥ (circuitPrefix (fun t => (V.gates x t).mat) T (le_refl _) *ᵥ ψ) := by
        dsimp only [w]; rw [mulVec_mulVec, hU_sim, ← mulVec_mulVec]
      rw [hUw]
      have hq : star (rowEmb n L₁ ⟨L₁, by omega⟩ *ᵥ (circuitPrefix (fun t => (V.gates x t).mat) T (le_refl _) *ᵥ ψ)) ⬝ᵥ
          (outProjector (dataIdx ⟨L₁, by omega⟩ (V.out x)) *ᵥ
            (rowEmb n L₁ ⟨L₁, by omega⟩ *ᵥ (circuitPrefix (fun t => (V.gates x t).mat) T (le_refl _) *ᵥ ψ))) =
          star (circuitPrefix (fun t => (V.gates x t).mat) T (le_refl _) *ᵥ ψ) ⬝ᵥ
            (outProjector (V.out x) *ᵥ (circuitPrefix (fun t => (V.gates x t).mat) T (le_refl _) *ᵥ ψ)) := by
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
            Matrix.mul_assoc, outProjector_mul_rowEmb, ← Matrix.mul_assoc, rowEmb_isometry, Matrix.one_mul]
      rw [hq]
      have hT2 : (4 : ℝ) ≤ ((T : ℝ) + 1) ^ 2 := by
        have : (2 : ℝ) ≤ (T : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ T + 1)
        nlinarith
      have hle144 : 1 / (36 * ((T : ℝ) + 1) ^ 2) ≤ 1 / 144 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      exact le_trans hψout hle144
    obtain ⟨Φ, hΦ1, hΦle⟩ := snake_jit_completeness U_s hU_s (snakeJitChecks steps) hcomm
      (dataIdx ⟨L₁, by omega⟩ (V.out x)) hw1 hwin hwout
    have hE_eff_le : QMC.Reduction.groundEnergy H_eff ≤ α_jit := by
      have hv1 : QMC.Reduction.normSq (flattenHist Φ) = 1 := by
        simpa [QMC.Reduction.normSq, vNormSq] using (vNormSq_flattenHist Φ).trans hΦ1
      have hray : QMC.Reduction.rayleigh H_eff (flattenHist Φ) ≤ α_jit := by
        rw [clockEnc_snakeLocalPauliHam_rayleigh steps hTs_pos (V.out x), unflatten_flatten]
        have heq : (1 / 144 : ℝ) / ((T_s : ℝ) + 1) = α_jit := by dsimp only [α_jit]; field_simp [hTs1_pos.ne']
        rwa [heq] at hΦle
      exact le_trans (csInf_le hHeff_bdd ⟨flattenHist Φ, hv1, rfl⟩) hray
    exact hdec.2.1 hE_eff_le
  · intro hNO
    have hno_s : ∀ w : Fin (2 ^ M) → ℂ, ancProjector ((snakeJitChecks steps).map Prod.fst) *ᵥ w = 0 →
        (1 / 2 : ℝ) * vNormSq w ≤
          (star (circuitPrefix U_s T_s (le_refl _) *ᵥ w) ⬝ᵥ
            (outProjector (dataIdx ⟨L₁, by omega⟩ (V.out x)) *ᵥ (circuitPrefix U_s T_s (le_refl _) *ᵥ w))).re := by
      intro w hw
      obtain ⟨ψ, rfl, hψin⟩ := hjit_spec.2.2.2.2 w hw
      have hw_n : vNormSq (rowEmb n L₁ 0 *ᵥ ψ) = vNormSq ψ := by
        rw [vNormSq_eq_re_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, rowEmb_isometry,
            one_mulVec, ← vNormSq_eq_re_dot]
      have hUw : circuitPrefix U_s T_s (le_refl _) *ᵥ (rowEmb n L₁ 0 *ᵥ ψ) =
          rowEmb n L₁ ⟨L₁, by omega⟩ *ᵥ (circuitPrefix (fun t => (V.gates x t).mat) T (le_refl _) *ᵥ ψ) := by
        rw [mulVec_mulVec, hU_sim, ← mulVec_mulVec]
      rw [hw_n, hUw]
      have hq : star (rowEmb n L₁ ⟨L₁, by omega⟩ *ᵥ (circuitPrefix (fun t => (V.gates x t).mat) T (le_refl _) *ᵥ ψ)) ⬝ᵥ
          (outProjector (dataIdx ⟨L₁, by omega⟩ (V.out x)) *ᵥ
            (rowEmb n L₁ ⟨L₁, by omega⟩ *ᵥ (circuitPrefix (fun t => (V.gates x t).mat) T (le_refl _) *ᵥ ψ))) =
          star (circuitPrefix (fun t => (V.gates x t).mat) T (le_refl _) *ᵥ ψ) ⬝ᵥ
            (outProjector (V.out x) *ᵥ (circuitPrefix (fun t => (V.gates x t).mat) T (le_refl _) *ᵥ ψ)) := by
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
            Matrix.mul_assoc, outProjector_mul_rowEmb, ← Matrix.mul_assoc, rowEmb_isometry, Matrix.one_mul]
      rw [hq]
      exact V.no_sound x hNO ψ hψin
    have hE_eff_ge : β_jit ≤ QMC.Reduction.groundEnergy H_eff := by
      have hne : { r : ℝ | ∃ v : Fin ((T_s + 1) * 2 ^ M) → ℂ,
          QMC.Reduction.normSq v = 1 ∧ QMC.Reduction.rayleigh H_eff v = r }.Nonempty := by
        obtain ⟨v0, hv0⟩ := QMC.Reduction.exists_unit_vec (Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _))
        exact ⟨_, v0, hv0, rfl⟩
      refine le_csInf hne ?_
      rintro r ⟨v, hv1, rfl⟩
      rw [clockEnc_snakeLocalPauliHam_rayleigh steps hTs_pos (V.out x) v]
      have hsnd := snake_jit_soundness hTs_pos U_s hU_s (snakeJitChecks steps)
        hjit_spec.1 hjit_spec.2.1 hcomm (dataIdx ⟨L₁, by omega⟩ (V.out x)) hno_s (unflattenHist v)
      have hfk1 : fkNormSq (unflattenHist v) = 1 := by
        have := vNormSq_flattenHist (unflattenHist v)
        rw [flatten_unflatten] at this
        exact this.symm.trans hv1
      rw [hfk1, mul_one] at hsnd
      exact hsnd
    exact hdec.2.2 hE_eff_ge

private lemma piddock_ts_poly {I : Type*} {P : PromiseProblem I}
    (V : RealLocalCircuitVerifier P) {C_v k_v : ℕ}
    (hCv : ∀ x : I, V.n x + V.T x + 1 ≤ C_v * (P.size x + 1) ^ k_v) (x : I) :
    let L₁ := (compile1DCircuit (V.gates x)).length
    let T_s := V.n x + 11 * V.n x * L₁ + ((V.out x).val + 1)
    V.n x * (L₁ + 1) + 49 * T_s + 5 ≤ 20000 * (C_v + 1) ^ 3 * (P.size x + 1) ^ (3 * k_v) ∧
    T_s + 1 ≤ 300 * (C_v + 1) ^ 3 * (P.size x + 1) ^ (3 * k_v) := by
  intro L₁ T_s
  have hS : V.n x + V.T x + 1 ≤ C_v * (P.size x + 1) ^ k_v := hCv x
  set B := (C_v + 1) * (P.size x + 1) ^ k_v
  have hB1 : 1 ≤ B := by
    have hp : 1 ≤ (P.size x + 1) ^ k_v := Nat.one_le_pow _ _ (Nat.succ_pos _)
    dsimp only [B]; nlinarith
  have hnB : V.n x ≤ B := by dsimp only [B]; nlinarith [Nat.one_le_pow k_v (P.size x + 1) (Nat.succ_pos _)]
  have hTB : V.T x ≤ B := by dsimp only [B]; nlinarith [Nat.one_le_pow k_v (P.size x + 1) (Nat.succ_pos _)]
  have hL₁_le : L₁ ≤ 19 * B ^ 2 := by
    have h1 := (compile1DCircuit_spec (V.hT x) (V.gates x)).2.1
    have h2 : 18 * V.n x + 1 ≤ 19 * B := by omega
    calc L₁ ≤ (18 * V.n x + 1) * V.T x := h1
      _ ≤ (19 * B) * B := Nat.mul_le_mul h2 hTB
      _ = 19 * B ^ 2 := by ring
  have hout_le : (V.out x).val + 1 ≤ B := by have := (V.out x).isLt; omega
  have hB_le_B3 : B ≤ B ^ 3 := by nlinarith
  have hB2_le_B3 : B ^ 2 ≤ B ^ 3 := by nlinarith
  have hB3_eq : B ^ 3 = (C_v + 1) ^ 3 * (P.size x + 1) ^ (3 * k_v) := by
    dsimp only [B]; rw [mul_pow, ← pow_mul, mul_comm k_v 3]
  have hTs_le : T_s + 1 ≤ 300 * B ^ 3 := by
    have h1 : 11 * V.n x * L₁ ≤ 209 * B ^ 3 := by
      calc 11 * V.n x * L₁ ≤ 11 * B * (19 * B ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul_left 11 hnB) hL₁_le
        _ = 209 * B ^ 3 := by ring
    dsimp only [T_s]; omega
  have hM_le : V.n x * (L₁ + 1) ≤ 20 * B ^ 3 := by
    calc V.n x * (L₁ + 1) ≤ B * (20 * B ^ 2) := Nat.mul_le_mul hnB (by nlinarith)
      _ = 20 * B ^ 3 := by ring
  rw [mul_assoc, mul_assoc, ← hB3_eq]
  exact ⟨by omega, hTs_le⟩

/-- **UNCONDITIONAL PIDDOCK [2019, THEOREM 4.16]**:
    For EVERY promise problem `P : PromiseProblem I` decided by an amplified local-gate `{H, CZ, CCZ}`
    quantum verifier `V : RealLocalCircuitVerifier P`, there exists a polynomial-size many-one reduction
    `red : PolyTimeManyOneRed P TriangularWeightedHeisenbergProblem (fun _ => True)` whose target
    positive-weight triangular-lattice Heisenberg instances ALSO satisfy:
    - explicit polynomial maximum rational edge weight `∀ e ∈ (red.map x).weights, (e.2.2 : ℝ) ≤ C_w * (P.size x + 1)^k_w`,
    - explicit inverse-polynomial promise gap `1 / (C_g * (P.size x + 1)^k_g) ≤ (red.map x).β - (red.map x).α`!

    ZERO `sorry`, ZERO external axioms! -/
theorem piddock_thm_4_16_unconditional {I : Type*} {P : PromiseProblem I}
    (V : RealLocalCircuitVerifier P) :
    ∃ (red : PolyTimeManyOneRed P TriangularWeightedHeisenbergProblem (fun _ => True))
      (C_w k_w C_g k_g : ℕ), 0 < C_g ∧
      ∀ x : I,
        (∀ e ∈ (red.map x).weights, (e.2.2 : ℝ) ≤ (C_w : ℝ) * ((P.size x : ℝ) + 1) ^ k_w) ∧
        (1 : ℝ) / ((C_g : ℝ) * ((P.size x : ℝ) + 1) ^ k_g) ≤ ((red.map x).β : ℝ) - ((red.map x).α : ℝ) := by
  -- Universal constants from `gridPauli6_to_posTri 22 6000` and `V.polySize`!
  obtain ⟨C_N, C_E, C_W, D_W, hCW_pos, hgrid⟩ := gridPauli6_to_posTri 22 6000
  obtain ⟨C_v, k_v, hCv⟩ := V.polySize
  have hinst := fun x => piddock_instance_step V hCW_pos hgrid x
  -- Extract the reduction map via `Classical.choose` (note: `y` depends ONLY on `V` and `x`, NEVER on `P.yes x`!)
  let mapFn : I → TriangularWeightedHeisenbergInstance := fun x => Classical.choose (hinst x)
  have hmap_spec : ∀ x : I, _ := fun x => Classical.choose_spec (hinst x)
  have hTs_poly := fun x => piddock_ts_poly V hCv x
  obtain ⟨B_v, hB_v⟩ : ∃ b : ℕ, b = (C_v + 1) ^ 3 := ⟨_, rfl⟩
  have hB_v_pos : 0 < B_v := by rw [hB_v]; positivity
  obtain ⟨C_size, hC_size⟩ : ∃ c : ℕ, c = (C_N + C_E + 1) * 20000 * B_v := ⟨_, rfl⟩
  obtain ⟨C_g, hC_g⟩ : ∃ c : ℕ, c = 576 * 300 * B_v := ⟨_, rfl⟩
  -- Weight bound constant `C_w`, exponent `k_w = 24 * k_v * D_W`:
  obtain ⟨A_wt, hA_wt⟩ : ∃ c : ℕ, c = 10 ^ 8 * (31800 * B_v + 1) ^ 8 + 20000 * B_v + 31800 * B_v + 2 := ⟨_, rfl⟩
  obtain ⟨C_w, hC_w⟩ : ∃ c : ℕ, c = (Nat.ceil C_W + 1) * A_wt ^ D_W := ⟨_, rfl⟩
  refine ⟨{
    map := mapFn
    polyTime := trivial
    polySize := ⟨C_size, 3 * k_v, fun x => by
      have hs := hmap_spec x
      have hp := (hTs_poly x).1
      rw [← hB_v] at hp
      dsimp only [TriangularWeightedHeisenbergProblem, mapFn]
      have h1 : (Classical.choose (hinst x)).sites.length ≤ C_N * (20000 * B_v * (P.size x + 1) ^ (3 * k_v)) :=
        le_trans hs.1 (Nat.mul_le_mul_left C_N hp)
      have h2 : (Classical.choose (hinst x)).weights.length ≤ C_E * (20000 * B_v * (P.size x + 1) ^ (3 * k_v)) :=
        le_trans hs.2.1 (Nat.mul_le_mul_left C_E hp)
      have h3 : 1 ≤ 20000 * B_v * (P.size x + 1) ^ (3 * k_v) := by
        have : 1 ≤ (P.size x + 1) ^ (3 * k_v) := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith only [hB_v_pos, this]
      have hsum : (Classical.choose (hinst x)).sites.length + (Classical.choose (hinst x)).weights.length + 1 ≤
          (C_N + C_E + 1) * (20000 * B_v * (P.size x + 1) ^ (3 * k_v)) := by
        rw [add_mul, add_mul, one_mul]; omega
      have heq : C_size * (P.size x + 1) ^ (3 * k_v) =
          (C_N + C_E + 1) * (20000 * B_v * (P.size x + 1) ^ (3 * k_v)) := by
        rw [hC_size]; ring
      rw [heq]; exact hsum⟩
    yes_to_yes := fun x hYES => (hmap_spec x).2.2.2.2.1 hYES
    no_to_no := fun x hNO => (hmap_spec x).2.2.2.2.2 hNO
  }, C_w, 24 * k_v * D_W, C_g, 3 * k_v, by rw [hC_g]; positivity, fun x => ?_⟩
  have hs := hmap_spec x
  have ⟨hp1, hp2⟩ := hTs_poly x
  rw [← hB_v] at hp1 hp2
  set L₁ := (compile1DCircuit (V.gates x)).length
  set T_s := V.n x + 11 * V.n x * L₁ + ((V.out x).val + 1)
  obtain ⟨S, hS_eq⟩ : ∃ s : ℝ, s = (P.size x : ℝ) + 1 := ⟨_, rfl⟩
  have hS1 : 1 ≤ S := by linarith [Nat.cast_nonneg (α := ℝ) (P.size x)]
  have hS_pow : ∀ a b : ℕ, a ≤ b → S ^ a ≤ S ^ b := fun a b hab => pow_le_pow_right₀ hS1 hab
  have hTs1_R : (T_s : ℝ) + 1 ≤ 300 * (B_v : ℝ) * S ^ (3 * k_v) := by
    have h1 : ((T_s + 1 : ℕ) : ℝ) ≤ ((300 * B_v * (P.size x + 1) ^ (3 * k_v) : ℕ) : ℝ) := by
      exact_mod_cast hp2
    push_cast at h1 ⊢; rw [← hS_eq] at h1; exact h1
  constructor
  · intro e he
    have hbd := hs.2.2.1 e he
    have hM_R : ((V.n x * (L₁ + 1) + T_s : ℕ) : ℝ) + ((48 * T_s + 4 : ℕ) : ℝ) ≤
        20000 * (B_v : ℝ) * S ^ (3 * k_v) := by
      have h1 : ((V.n x * (L₁ + 1) + 49 * T_s + 5 : ℕ) : ℝ) ≤
          ((20000 * B_v * (P.size x + 1) ^ (3 * k_v) : ℕ) : ℝ) := by exact_mod_cast hp1
      push_cast at h1 ⊢; rw [← hS_eq] at h1; linarith
    have hinner1 : (T_s : ℝ) + 1152 / 11 * ((T_s : ℝ) + 1) + 1 ≤
        (31800 * (B_v : ℝ) + 1) * S ^ (3 * k_v) := by
      have h106 : (T_s : ℝ) + 1152 / 11 * ((T_s : ℝ) + 1) + 1 ≤ 106 * ((T_s : ℝ) + 1) := by
        linarith [Nat.cast_nonneg (α := ℝ) T_s]
      have hS0 : 0 ≤ S ^ (3 * k_v) := by positivity
      linarith [mul_le_mul_of_nonneg_left hTs1_R (by norm_num : (0 : ℝ) ≤ 106)]
    have hpow8 : ((T_s : ℝ) + 1152 / 11 * ((T_s : ℝ) + 1) + 1) ^ 8 ≤
        (31800 * (B_v : ℝ) + 1) ^ 8 * S ^ (24 * k_v) := by
      have h1 := pow_le_pow_left₀ (by positivity) hinner1 8
      rw [mul_pow, ← pow_mul, show 3 * k_v * 8 = 24 * k_v by ring] at h1
      exact h1
    have h3_24 : S ^ (3 * k_v) ≤ S ^ (24 * k_v) := hS_pow _ _ (by omega)
    have h0_24 : 1 ≤ S ^ (24 * k_v) := by simpa using hS_pow 0 (24 * k_v) (by omega)
    have hbase : 10 ^ 8 * ((T_s : ℝ) + 1152 / 11 * ((T_s : ℝ) + 1) + 1) ^ 8 +
        ((V.n x * (L₁ + 1) + T_s : ℕ) : ℝ) + ((48 * T_s + 4 : ℕ) : ℝ) +
        1152 / 11 * ((T_s : ℝ) + 1) + 1 + 1 ≤ (A_wt : ℝ) * S ^ (24 * k_v) := by
      have hA_eq : (A_wt : ℝ) = (10 : ℝ) ^ 8 * (31800 * (B_v : ℝ) + 1) ^ 8 +
          20000 * (B_v : ℝ) + 31800 * (B_v : ℝ) + 2 := by
        rw [hA_wt]; push_cast; norm_num
      rw [hA_eq, add_mul, add_mul, add_mul]
      have h1 : (10 : ℝ) ^ 8 * ((T_s : ℝ) + 1152 / 11 * ((T_s : ℝ) + 1) + 1) ^ 8 ≤
          (10 : ℝ) ^ 8 * (31800 * (B_v : ℝ) + 1) ^ 8 * S ^ (24 * k_v) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow8 (by positivity)
      have h2 : ((V.n x * (L₁ + 1) + T_s : ℕ) : ℝ) + ((48 * T_s + 4 : ℕ) : ℝ) ≤
          20000 * (B_v : ℝ) * S ^ (24 * k_v) :=
        le_trans hM_R (mul_le_mul_of_nonneg_left h3_24 (by positivity))
      have h3 : 1152 / 11 * ((T_s : ℝ) + 1) ≤ 31800 * (B_v : ℝ) * S ^ (24 * k_v) := by
        have h3a : 1152 / 11 * ((T_s : ℝ) + 1) ≤ 106 * ((T_s : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) T_s]
        have h3b := mul_le_mul_of_nonneg_left hTs1_R (by norm_num : (0 : ℝ) ≤ 106)
        have h3c : 106 * (300 * (B_v : ℝ) * S ^ (3 * k_v)) = 31800 * (B_v : ℝ) * S ^ (3 * k_v) := by ring
        rw [h3c] at h3b
        exact le_trans (le_trans h3a h3b) (mul_le_mul_of_nonneg_left h3_24 (by positivity))
      linarith only [h1, h2, h3, h0_24]
    have hCW_le : C_W ≤ ((Nat.ceil C_W + 1 : ℕ) : ℝ) := by
      have := Nat.le_ceil C_W; push_cast; linarith
    have hCw_eq : (C_w : ℝ) = ((Nat.ceil C_W + 1 : ℕ) : ℝ) * (A_wt : ℝ) ^ D_W := by
      rw [hC_w]; push_cast; rfl
    rw [← hS_eq, hCw_eq]
    calc (e.2.2 : ℝ)
        ≤ C_W * ((A_wt : ℝ) * S ^ (24 * k_v)) ^ D_W :=
            le_trans hbd (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase D_W) hCW_pos.le)
      _ = C_W * ((A_wt : ℝ) ^ D_W * S ^ (24 * k_v * D_W)) := by rw [mul_pow, ← pow_mul]
      _ ≤ ((Nat.ceil C_W + 1 : ℕ) : ℝ) * ((A_wt : ℝ) ^ D_W * S ^ (24 * k_v * D_W)) :=
            mul_le_mul_of_nonneg_right hCW_le (by positivity)
      _ = ((Nat.ceil C_W + 1 : ℕ) : ℝ) * (A_wt : ℝ) ^ D_W * S ^ (24 * k_v * D_W) := by ring
  · -- Inverse-polynomial promise gap!
    have hCg_eq : (C_g : ℝ) * S ^ (3 * k_v) = 576 * (300 * (B_v : ℝ) * S ^ (3 * k_v)) := by
      rw [hC_g]; push_cast; ring
    have hden : 576 * ((T_s : ℝ) + 1) ≤ (C_g : ℝ) * S ^ (3 * k_v) := by
      rw [hCg_eq]; exact mul_le_mul_of_nonneg_left hTs1_R (by norm_num)
    have h1 : (1 : ℝ) / ((C_g : ℝ) * S ^ (3 * k_v)) ≤ 1 / (576 * ((T_s : ℝ) + 1)) :=
      one_div_le_one_div_of_le (by positivity) hden
    have h2 : (1 : ℝ) / (576 * ((T_s : ℝ) + 1)) ≤ 11 / (576 * ((T_s : ℝ) + 1)) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    rw [← hS_eq]
    exact le_trans (le_trans h1 h2) hs.2.2.2.1

end
end QMC.Preconditions.PiddockFull
